-- Compact Shape-B verifier (`VSBcompact`) over pruned 32-byte Merkle multiproofs.
-- Splits a compact proof `π` of size `pzBC = frontBytes + payloadBytes` into `front`
-- (the 5 non-opening segments of `P17B`) and `payload` (the pruned multiproof stream),
-- decodes and verifies the 4 WHIR opening batches via `openCompressed`, weaves back the
-- canonical unpacked `raw` proof of size `pzB`, and runs `FBcB`.
-- Proves: `VSBcompact_off`, `queries_VSBcompact`, and `VSBcompact_replays`.
import CompactBCodec
import Lvm6VTwBDep
import Lvm6VBFin

set_option autoImplicit false

namespace Lvm6.CompactB

open RecursionFast Lvm Lvm.T Lvm6 Lvm6.V

/-! ## Compact layout constants for `P17B` (`lv = [0, 1, 0, 0]`) -/

/-- Exact concatenated byte length of the 5 non-opening segments of `P17B`. -/
def frontBytes : Nat := 38280

/-- Fixed compact payload capacity for the 4 pruned WHIR opening batches (multiple of 8). -/
def payloadBytes : Nat := 76360

/-- Fixed compact proof size `|π_compact| = frontBytes + payloadBytes`. -/
def pzBC : Nat := frontBytes + payloadBytes

/-- The 5 non-opening segments `(rawStart, rawStop, frontDest)` of `P17B`. -/
def regions : List (Nat × Nat × Nat) :=
  [(0, 35824, 0),
   (73664, 74080, 35824),
   (100064, 100480, 36240),
   (119040, 120424, 36656),
   (135656, 135896, 38040)]

/-- The 4 opening frames `(rawStart, rawBytes)` of `P17B`. -/
def frames : Array (Nat × Nat) :=
  #[(35824, 37840), (74080, 25984), (100480, 18560), (120424, 15232)]

def frameSizes : List Nat := [37840, 25984, 18560, 15232]

/-- Read `[off, off + size)` of the virtual raw proof from `front`. -/
def readField (front : ByteArray) (off size : Nat) : Option ByteArray :=
  match regions.find? fun (start, stop, _) => decide (start ≤ off ∧ off + size ≤ stop) with
  | none => none
  | some (start, _, dest) =>
    let pos := dest + (off - start)
    if pos + size ≤ front.size then some (front.extract pos (pos + size)) else none

/-- Check that `top` matches the cap entry in `front` at `(co, ht, lv, p)`. -/
def capHitFront (front : ByteArray) (co ht lv p : Nat) (top : Digest) : Bool :=
  let idx := p % 2 ^ ht / 2 ^ (ht - lv)
  if idx < 2 ^ lv then
    match readField front (co + 32 * idx) 32 with
    | none => false
    | some bytes => decide (bytes = Lvm.digestBytes top)
  else false

/-- Re-encode one opening (`row ++ siblings` in leaf-to-cap order). -/
def encodeOpening (p : Prefix) : ByteArray :=
  p.siblingsRev.reverse.foldl (fun acc d => acc ++ Lvm.digestBytes d) p.row

/-- Re-encode a batch of openings back-to-back. -/
def encodeOpenings (ps : List Prefix) : ByteArray :=
  ps.foldl (fun acc p => acc ++ encodeOpening p) ByteArray.empty

/-- Weave `front` and the 4 reconstructed opening blobs into the canonical `pzB`-byte `raw` proof. -/
def weave (front : ByteArray) (op : Array ByteArray) : ByteArray :=
  front.extract 0 35824 ++ op.getD 0 ByteArray.empty ++
  front.extract 35824 36240 ++ op.getD 1 ByteArray.empty ++
  front.extract 36240 36656 ++ op.getD 2 ByteArray.empty ++
  front.extract 36656 38040 ++ op.getD 3 ByteArray.empty ++
  front.extract 38040 38280

/-! ## Compact driver -/

structure Driver where
  cursor : NS
  read : Reader
  openings : Array ByteArray

abbrev Decoded := Proof × Array ByteArray × List NV
abbrev StepC := Driver → (Driver → OProg (Option Decoded)) → OProg (Option Decoded)

/-- Split a novel-basis polynomial into the halves with the top bit clear and set.
    Their evaluations differ by the normalized subspace polynomial at that bit. -/
private def evalBlock (coeff : Array FE2) (weights : Array FK) (start : Nat) : Nat → FE2
  | 0 => coeff.getD start 0
  | depth + 1 =>
    evalBlock coeff weights start depth +
      (evalBlock coeff weights (start + 2^depth) depth).mulK (weights.getD depth 0)

/-- Each of the four affine folds gives its odd input coefficient one. With lane 15
    set to zero, the difference from the disclosed polynomial is exactly that lane. -/
private def parityOffsets : Array Nat :=
  #[1568, 1576, 1584, 1592, 1600, 1608, 1616, 1624, 1632, 1640, 1648, 1656,
    1664, 1672, 2080, 2896, 2936, 2976, 3016, 3056, 3096, 3136, 3176, 3216,
    3256, 3296, 3352, 3408, 3464, 3520, 3576, 3632, 3688, 3744, 3800, 3856,
    3912, 3968, 4768, 4808, 4848, 4888, 4928, 4968, 5008, 5048, 5088, 5128,
    5168, 5224, 5280, 5336, 5392, 5448, 5504, 5560, 5616, 5672, 5728, 5784,
    5840, 6640, 6680, 6720, 6760, 6800, 6840, 6880, 6920, 6960, 7000, 7040,
    7096, 7152, 7208, 7264, 7320, 7376, 7432, 7488, 7544, 7600, 7656, 7712,
    8512, 8552, 8592, 8632, 8672, 8712, 8752, 8792, 8832, 8872, 8912, 8968,
    9024, 9080, 9136, 9192, 9248, 9304, 9360, 9416, 9472, 9528, 9584, 10384,
    10424, 10464, 10504, 10544, 10584, 10624, 10664, 10704, 10744, 10784, 10840, 10896,
    10952, 11008, 11064, 11120, 11176, 11232, 11288, 11344, 11400, 11456, 12256, 12296,
    12336, 12376, 12416, 12456, 12496, 12536, 12576, 12616, 12656, 12712, 12768, 12824,
    12880, 12936, 12992, 13048, 13104, 13160, 13216, 13272, 13328, 14128, 14168, 14208,
    14248, 14288, 14328, 14368, 14408, 14448, 14488, 14528, 14584, 14640, 14696, 14752,
    14808, 14864, 14920, 14976, 15032, 15088, 15144, 15200, 16000, 16040, 16080, 16120,
    16160, 16200, 16240, 16280, 16320, 16360, 16400, 16456, 16512, 16568, 16624, 16680,
    16736, 16792, 16848, 16904, 16960, 17016, 17072, 17872, 17912, 17952, 17992, 18032,
    18072, 18112, 18152, 18192, 18232, 18272, 18328, 18384, 18440, 18496, 18552, 18608,
    18664, 18720, 18776, 18832, 18888, 18944, 19744, 19784, 19824, 19864, 19904, 19944,
    19984, 20024, 20064, 20104, 20144, 20200, 20256, 20312, 20368, 20424, 20480, 20536,
    20592, 20648, 20704, 20760, 20816, 21616, 21656, 21696, 21736, 21776, 21816, 21856,
    21896, 21936, 21976, 22016, 22072, 22128, 22184, 22240, 22296, 22352, 22408, 22464,
    22520, 22576, 22632, 22688, 23488, 23528, 23568, 23608, 23648, 23688, 23728, 23768,
    23808, 23848, 23888, 23944, 24000, 24056, 24112, 24168, 24224, 24280, 24336, 24392,
    24448, 24504, 24560, 24600, 24640, 24680, 24720, 24760, 24800, 24856, 24896, 24936,
    24976, 25016, 25056, 25096, 25136, 25176, 25216, 26248, 26256, 26264, 26272, 26280,
    26288, 26296, 26304, 26312, 26320, 26328, 26336, 26344, 26352, 26360, 26368, 26376,
    26384, 26392, 26432, 26472, 26512, 26552, 26592, 26632, 26672, 26712, 26752, 26792,
    26832, 26872, 26912, 26952, 27024, 27032, 27040, 27048, 27056, 27064, 27072, 27080,
    27088, 27096, 27104, 27112, 27120, 27128, 27136, 27144, 27152, 27160, 27168, 27176,
    27184, 27224, 27264, 27304, 27344, 27384, 27424, 27464, 27504, 27544, 27584, 27624,
    27664, 27704, 27744, 27784, 27824, 27864, 27904, 27944, 27984, 28024, 28080, 28120,
    28160, 28200, 28240, 28280, 28320, 28360, 28400, 28440, 28480, 28520, 28560, 28600,
    28640, 28680, 28720, 28760, 28800, 28840, 28880, 28920, 28960, 29128, 29168, 29208,
    29248, 29288, 29328, 29368, 29408, 29448, 29488, 29528, 29568, 29608, 29648, 29688,
    29728, 29768, 29808, 29848, 29856, 31328, 31432, 31440, 31512, 31712, 31720, 31792,
    31864, 31936, 32136, 32144, 32216, 32288, 32360, 32432, 32504, 32704, 32712, 32784,
    32856, 32928, 33000, 33072, 33144, 33216, 33416, 33424, 33496, 33568, 33640, 33712,
    33784, 33856, 33928, 34000, 34072, 34272, 34280, 34352, 34424, 34496, 34568, 34640,
    34712, 34784, 34856]

private def readParities (front : ByteArray) : Array Digest := Id.run do
  let mut data := ByteArray.emptyWithCapacity 3297
  for off in parityOffsets do
    data := data ++ front.extract (off + 1) (off + 8)
  return (Array.range 103).map (fun i => Lvm.digestAt data (32*i))

private def openingReader (i : Nat) (front : ByteArray) (s : Driver) : Reader :=
  if i = 0 && s.read.input.data[0]? == some 1 then { s.read with parities := readParities front }
  else if i ≠ 3 then { s.read with parities := #[] } else
    let draws := ((s.cursor.acc.take 160).filterMap fun
      | .draw ans => some (fe2OfAns ans)
      | _ => none).drop 3
    let ordered := (draws.take 8).reverse.toArray
    let rounds := (List.range 4).map fun j =>
      { (default : RndF) with α := ordered.getD (2*j) 0, β := ordered.getD (2*j+1) 0 }
    let coefficients := ((List.range 68).map fun j => fe2At front (36944 + 16*j)).toArray
    { s.read with parities := #[], restoreLast := some fun p partialRow =>
      let x := kOfNat p
      let partialFold := foldRowF (FE2.ofK x) 4 rounds
        (fun j => if j < 15 then fe2At partialRow (16*j) else 0) 0
      let weights := (List.zipWith (· * ·) (vanL (rootsN.take 6) x) (invRootsN.take 7)).toArray
      let value := evalBlock coefficients weights 0 6 +
        (evalBlock coefficients weights 64 2).mulK (weights.getD 6 0)
      let missing := value + partialFold
      ByteArray.mk ((Lvm6.le64 missing.re.val ++ Lvm6.le64 missing.im.val).toArray) }

def primsC (front : ByteArray) (levs : List Lev) : Prims StepC where
  skip := fun s k => k s
  seq := fun a b s k => a s fun s' => b s' k
  rd := fun w s k =>
    let old := s.cursor
    match readField front old.off w with
    | none => .ret none
    | some bytes =>
      let cursor := { old with
        off := old.off + w
        nr := old.nr + 1
        buf := old.buf ++ bytes
        acc := .rd old.off w :: old.acc }
      k { s with cursor := cursor }
  draw := fun chk upd s k =>
    let old := s.cursor
    if 32 + old.buf.size ≤ queryCap then
      .query (Lvm.digestBytes old.st ++ old.buf) fun a =>
        let N := Lvm.answerBits a
        if chk N then
          let cursor := { old with
            st := a
            buf := ByteArray.empty
            ps := upd old.ps N
            acc := .draw a :: old.acc }
          k { s with cursor := cursor }
        else .ret none
    else .ret none
  cap := fun ht w s k =>
    let old := s.cursor
    let size := 32 * 2 ^ capOfL levs ht w
    match readField front old.off size with
    | none => .ret none
    | some bytes =>
      let cursor := { old with
        off := old.off + size
        buf := old.buf ++ bytes
        caps := old.caps ++ [(old.off, ht, w)]
        acc := .cap ht w :: old.acc }
      k { s with cursor := cursor }
  reset := fun s k => k { s with cursor := { s.cursor with ps := [] } }
  opn := fun i s k =>
    let old := s.cursor
    match old.caps[i]?, frames[i]? with
    | some (co, ht, wd), some f =>
      let lv := capOfL levs ht wd
      let oc := occL levs ht wd
      let lb := 8 * min oc wd
      let path := ht - lv
      let record := lb + 32 * path
      if s.openings.size ≠ i ∨ old.off ≠ f.1 ∨ old.ps.length > 64 ∨ path > 24 then .ret none
      else
        (openCompressed path lb old.ps (openingReader i front s)).bind fun result =>
          match result with
          | none => .ret none
          | some (opened, next) =>
            if opened.all (fun o => decide (o.row.size = lb ∧ o.position < 2 ^ ht) &&
                capHitFront front co ht lv o.position o.current) then
              let output := encodeOpenings opened
              if output.size ≠ f.2 ∨ output.size ≠ old.ps.length * record then .ret none
              else
                let os := (List.range old.ps.length).map fun idx => old.off + idx * record
                let updated := { old with
                  off := old.off + output.size
                  acc := .rows i old.ps wd oc lb os :: old.acc }
                k { cursor := updated, read := next, openings := s.openings.push output }
            else .ret none
    | _, _ => .ret none

def finishC (front : ByteArray) (F : ByteArray → List NV → Bool) (s : Driver) : OProg (Option Decoded) :=
  if s.openings.toList.map ByteArray.size ≠ frameSizes ∨ s.cursor.off ≠ XB.pzB then .ret none
  else
    let raw := weave front s.openings
    .ret (if F raw s.cursor.acc then some (raw, s.openings, s.cursor.acc) else none)

def verifyCompactWith (sh : VShape) (F : ByteArray → List NV → Bool)
    (vk c : Digest) (front payload : Proof) : OProg (Option Decoded) :=
  if front.size = frontBytes ∧ V.hdrLen sh ≤ frontBytes then
    let header := front.extract 0 (V.hdrLen sh)
    if hdrOkWithM Cert.magicB leafStmtF nodeStmtF sh.nStar vk c header &&
        decide (32 + V.hdrLen sh ≤ queryCap) then
      .query q0Q fun a₀ =>
        .query (Lvm.digestBytes a₀ ++ header) fun st =>
          let cursor : NS := ⟨V.hdrLen sh, ByteArray.empty, st, [], [], [], 0⟩
          let initial : Driver := ⟨cursor, ⟨payload, 1, none, #[]⟩, #[]⟩
          (primsC front sh.levs).walk sh.levs sh.sched initial (finishC front F)
    else .ret none
  else .ret none

/-- Compact Shape-B runner (before `b = 1` wrapper). -/
def VSBcompactRaw : Lvm.T.SProg := fun vk c π =>
  if flagB = true then
    if π.size = pzBC then
      let front := π.extract 0 frontBytes
      let payload := π.extract frontBytes pzBC
      (verifyCompactWith (toVB P17B) (FBcB iBfast base6.P.eval8 tyFfastB pwSdep) vk c front payload).bind
        fun res => .ret res.isSome
    else .ret false
  else .ret false

/-- **The deployed compact Shape-B verifier** (`b = 1` wrapper around `VSBcompactRaw`). -/
def VSBcompact : Lvm.T.SProg := VB.bOneB VSBcompactRaw

/-! ## 1. Guard-off rejection -/

theorem VSBcompact_off (h : ¬ V.guard6 = true) : VSBcompact = W.VSoff := by
  funext vk c π
  have hfl : flagB = false := by
    unfold flagB
    cases hg : V.guard6
    · rfl
    · exact (h hg).elim
  unfold VSBcompact VB.bOneB VSBcompactRaw W.VSoff
  split
  · simp [hfl]
  · rfl

/-! ## 2. Query count bound (`≤ qVlvm`) -/

def qItemC (levs : List Lev) : Item → Nat
  | .E _ | .K _ | .cap _ => 0
  | .G _ | .B => 1
  | .D k => k
  | .pos i _ => 1 + (levs.getD i default).cnts.tail.length
  | .«open» _ => 1600

def qSchedC (levs : List Lev) (s : List Item) : Nat :=
  (s.map (qItemC levs)).sum

theorem qSchedC_P17B : 2 + qSchedC (levsB P17B) (sched6B P17B) ≤ qVlvm := by
  decide +kernel

private theorem queries_rep_le (H : ByteArray → Digest) (P : Prims StepC)
    (hseq : P.seq = fun a b s k => a s fun s' => b s' k)
    (hskip : P.skip = fun s k => k s)
    (f : StepC) (c : Nat) (hf : ∀ s k B, (∀ s', ((k s').queries H).length ≤ B) → ((f s k).queries H).length ≤ c + B) :
    ∀ m s k B, (∀ s', ((k s').queries H).length ≤ B) → ((P.rep f m s k).queries H).length ≤ m * c + B
  | 0, s, k, B, hk => by
    simp only [Prims.rep, hskip, Nat.zero_mul, Nat.zero_add]; exact hk s
  | m + 1, s, k, B, hk => by
    simp only [Prims.rep, hseq]
    have h1 := hf s (fun s' => P.rep f m s' k) (m * c + B) (fun s' => queries_rep_le H P hseq hskip f c hf m s' k B hk)
    have h2 : c + (m * c + B) = (m + 1) * c + B := by ring
    omega

private theorem queries_draw_le (H : ByteArray → Digest) (front : ByteArray) (levs : List Lev)
    (chk : Nat → Bool) (upd : List Nat → Nat → List Nat) (s : Driver) (k : Driver → OProg (Option Decoded)) (B : Nat)
    (hk : ∀ s', ((k s').queries H).length ≤ B) :
    (((primsC front levs).draw chk upd s k).queries H).length ≤ 1 + B := by
  simp only [primsC]
  split
  · simp only [OProg.queries, List.length_cons]
    by_cases hc : chk (Lvm.answerBits (H (Lvm.digestBytes s.cursor.st ++ s.cursor.buf))) = true
    · rw [if_pos hc]; rw [Nat.add_comm 1 B]; exact Nat.succ_le_succ (hk _)
    · rw [if_neg hc]; simp [OProg.queries]
  · simp [OProg.queries]

private theorem queries_rd_le (H : ByteArray → Digest) (front : ByteArray) (levs : List Lev)
    (w : Nat) (s : Driver) (k : Driver → OProg (Option Decoded)) (B : Nat)
    (hk : ∀ s', ((k s').queries H).length ≤ B) :
    (((primsC front levs).rd w s k).queries H).length ≤ 0 + B := by
  simp only [primsC, Nat.zero_add]
  cases readField front s.cursor.off w with
  | none => simp [OProg.queries]
  | some bs => exact hk _

private theorem queries_posRest_le (H : ByteArray → Digest) (front : ByteArray) (levs : List Lev) (ht : Nat) :
    ∀ (cs : List Nat) (s : Driver) (k : Driver → OProg (Option Decoded)) (B : Nat),
      (∀ s', ((k s').queries H).length ≤ B) →
      (((primsC front levs).posRest ht cs s k).queries H).length ≤ cs.length + B
  | [], s, k, B, hk => by simp only [Prims.posRest, primsC, List.length_nil, Nat.zero_add]; exact hk s
  | c :: cs, s, k, B, hk => by
    simp only [Prims.posRest, List.length_cons]
    have h1 := queries_draw_le H front levs tt (addPs ht c) s
      (fun s' => (primsC front levs).posRest ht cs s' k) (cs.length + B)
      (fun s' => queries_posRest_le H front levs ht cs s' k B hk)
    exact h1.trans (by omega)

theorem queries_itemC_le (H : ByteArray → Digest) (front : ByteArray) (levs : List Lev)
    (item : Item) (s : Driver) (k : Driver → OProg (Option Decoded)) (B : Nat)
    (hk : ∀ s', ((k s').queries H).length ≤ B) :
    (((primsC front levs).item levs item s k).queries H).length ≤ qItemC levs item + B := by
  cases item with
  | E n =>
    simpa [Prims.item, qItemC] using
      queries_rep_le H (primsC front levs) rfl rfl ((primsC front levs).rd 16) 0
        (queries_rd_le H front levs 16) n s k B hk
  | K n =>
    simpa [Prims.item, qItemC] using
      queries_rep_le H (primsC front levs) rfl rfl ((primsC front levs).rd 8) 0
        (queries_rd_le H front levs 8) n s k B hk
  | cap i =>
    simp only [Prims.item, primsC, qItemC, Nat.zero_add]
    cases readField front s.cursor.off (32 * 2 ^ capOfL levs (levs.getD i default).ht (levs.getD i default).wd) with
    | none => simp [OProg.queries]
    | some bs => exact hk _
  | B =>
    simpa [Prims.item, qItemC] using queries_draw_le H front levs tt keepPs s k B hk
  | G g =>
    simpa [Prims.item, primsC, qItemC] using
      queries_rd_le H front levs 8 s (fun s' => (primsC front levs).draw (pw g) keepPs s' k) (1 + B)
        (fun s' => queries_draw_le H front levs (pw g) keepPs s' k B hk)
  | D n =>
    simpa [Prims.item, qItemC] using
      queries_rep_le H (primsC front levs) rfl rfl ((primsC front levs).draw tt keepPs) 1
        (queries_draw_le H front levs tt keepPs) n s k B hk
  | pos i g =>
    simp only [Prims.item, qItemC]
    have h1 := queries_rd_le H front levs 8 { s with cursor := { s.cursor with ps := [] } }
      (fun s' => (primsC front levs).draw (pw g) (addPs (levs.getD i default).ht ((levs.getD i default).cnts.headD 0)) s'
        (fun s'' => (primsC front levs).posRest (levs.getD i default).ht (levs.getD i default).cnts.tail s'' k))
      (1 + ((levs.getD i default).cnts.tail.length + B))
      (fun s' => queries_draw_le H front levs (pw g) _ s' _ _
        (fun s'' => queries_posRest_le H front levs _ _ s'' k B hk))
    exact h1.trans (by omega)
  | «open» i =>
    simp only [Prims.item, primsC, qItemC]
    cases hc : s.cursor.caps[i]? with
    | none => simp [OProg.queries]
    | some capInfo =>
      obtain ⟨co, ht, wd⟩ := capInfo
      cases hf : frames[i]? with
      | none => simp [OProg.queries]
      | some f =>
        dsimp only
        split
        · simp [OProg.queries]
        · rename_i hok
          have hps : s.cursor.ps.length ≤ 64 := by omega
          have hpath : ht - capOfL levs ht wd ≤ 24 := by omega
          rw [OProg.queries_bind]
          have hq := openCompressed_queries_le H (ht - capOfL levs ht wd) (8 * min (occL levs ht wd) wd) s.cursor.ps (openingReader i front s)
          have hmul : s.cursor.ps.length * (1 + (ht - capOfL levs ht wd)) ≤ 1600 := by nlinarith
          have hq1600 : (OProg.queries H (openCompressed (ht - capOfL levs ht wd)
              (8 * min (occL levs ht wd) wd) s.cursor.ps (openingReader i front s))).length ≤ 1600 := hq.trans hmul
          apply Nat.add_le_add hq1600
          cases evalOracle H (openCompressed (ht - capOfL levs ht wd) (8 * min (occL levs ht wd) wd) s.cursor.ps (openingReader i front s)) with
          | none => simp [OProg.queries]
          | some pair =>
            dsimp only
            split
            · split
              · simp [OProg.queries]
              · exact hk _
            · simp [OProg.queries]

theorem queries_walkC_le (H : ByteArray → Digest) (front : ByteArray) (levs : List Lev) :
    ∀ (sched : List Item) (s : Driver) (k : Driver → OProg (Option Decoded)) (B : Nat),
      (∀ s', ((k s').queries H).length ≤ B) →
      (((primsC front levs).walk levs sched s k).queries H).length ≤ qSchedC levs sched + B
  | [], s, k, B, hk => by
    simp only [Prims.walk, primsC, qSchedC, List.map_nil, List.sum_nil, Nat.zero_add]; exact hk s
  | it :: rest, s, k, B, hk => by
    simp only [Prims.walk, qSchedC, List.map_cons, List.sum_cons]
    have h1 := queries_itemC_le H front levs it s
      (fun s' => (primsC front levs).walk levs rest s' k) (qSchedC levs rest + B)
      (fun s' => queries_walkC_le H front levs rest s' k B hk)
    exact Nat.le_trans h1 (by simp [qSchedC, Nat.add_assoc])

theorem queries_VSBcompact (H : ByteArray → Digest) (vk c : Digest) (π : Proof) :
    ((VSBcompact vk c π).queries H).length ≤ qVlvm := by
  unfold VSBcompact VB.bOneB VSBcompactRaw
  generalize (FBcB iBfast base6.P.eval8 tyFfastB pwSdep) = F
  split
  · split
    · split
      · rw [OProg.queries_bind]
        simp only [OProg.queries, List.length_nil, Nat.add_zero]
        unfold verifyCompactWith
        split
        · dsimp only
          split
          · simp only [OProg.queries, List.length_cons]
            have h1 := queries_walkC_le H (π.extract 0 frontBytes) (toVB P17B).levs (toVB P17B).sched
              ⟨⟨V.hdrLen (toVB P17B), ByteArray.empty,
                H (Lvm.digestBytes (H q0Q) ++ (π.extract 0 frontBytes).extract 0 (V.hdrLen (toVB P17B))), [], [], [], 0⟩,
               ⟨π.extract frontBytes pzBC, 1, none, #[]⟩, #[]⟩
              (finishC (π.extract 0 frontBytes) F) 0
              (fun s' => by unfold finishC; split <;> simp [OProg.queries])
            have h2 := qSchedC_P17B
            change ((primsC (π.extract 0 frontBytes) (levsB P17B)).walk (levsB P17B) (sched6B P17B) _ _ |>.queries H).length + 1 + 1 ≤ qVlvm
            have h1' : ((primsC (π.extract 0 frontBytes) (levsB P17B)).walk (levsB P17B) (sched6B P17B) _ _ |>.queries H).length ≤
                qSchedC (levsB P17B) (sched6B P17B) + 0 := h1
            omega
          · simp [OProg.queries]
        · simp [OProg.queries]
      · simp [OProg.queries]
    · simp [OProg.queries]
  · simp [OProg.queries]

/-! ## 3. Replay theorem (`VSBcompact_replays`) -/

/-- `raw` agrees with `front` on all 5 non-opening segments. -/
def FrontMatches (front raw : ByteArray) : Prop :=
  front.size = frontBytes ∧ raw.size = XB.pzB ∧
    ∀ r ∈ regions, raw.extract r.1 r.2.1 = front.extract r.2.2 (r.2.2 + (r.2.1 - r.1))

/-- `raw` agrees with `ops` on all 4 opening frames. -/
def FramesMatch (ops : Array ByteArray) (raw : ByteArray) : Prop :=
  ops.toList.map ByteArray.size = frameSizes ∧
    ∀ i < 4, ∀ f, frames[i]? = some f → raw.extract f.1 (f.1 + f.2) = ops[i]!

/-! ### ByteArray `extract` helpers -/

theorem digestBytes_size' (d : Digest) : (Lvm.digestBytes d).size = 32 := d.size_toArray

theorem ByteArray.extract_extract (b : ByteArray) (a c d e : Nat) (h : c + e ≤ d - a) (h2 : d ≤ b.size) :
    (b.extract a d).extract c (c + e) = b.extract (a + c) (a + c + e) := by
  apply ByteArray.ext
  apply Array.ext'
  simp only [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]
  rw [List.drop_take, List.take_take]
  have hm : min (c + e - c) (d - a - c) = e := by omega
  rw [hm, List.drop_drop]
  have ha : a + c + e - (a + c) = e := by omega
  rw [ha]

theorem ByteArray.extract_append_left_exact (a b : ByteArray) (s e : Nat) (he : e ≤ a.size) :
    (a ++ b).extract s e = a.extract s e := by
  apply ByteArray.ext
  apply Array.ext'
  simp only [ByteArray.data_extract, ByteArray.data_append, Array.toList_extract, Array.toList_append,
    List.extract_eq_take_drop]
  have hal : a.data.toList.length = a.size := Array.length_toList
  rcases le_or_gt s a.data.toList.length with hle | hgt
  · rw [List.drop_append_of_le_length hle, List.take_append_of_le_length (by rw [List.length_drop]; omega)]
  · have hze : e - s = 0 := by omega
    rw [hze, List.take_zero, List.take_zero]

theorem ByteArray.extract_append_right_exact (a b : ByteArray) (s e : Nat) (hs : a.size ≤ s) :
    (a ++ b).extract s e = b.extract (s - a.size) (e - a.size) := by
  apply ByteArray.ext
  apply Array.ext'
  simp only [ByteArray.data_extract, ByteArray.data_append, Array.toList_extract, Array.toList_append,
    List.extract_eq_take_drop]
  have hal : a.data.toList.length = a.size := Array.length_toList
  rw [List.drop_append]
  have hnil : a.data.toList.drop s = [] := List.drop_eq_nil_of_le (by omega)
  rw [hnil, List.nil_append, hal]
  have hd : e - s = (e - a.size) - (s - a.size) := by omega
  rw [hd]

theorem ByteArray.extract_self (a : ByteArray) : a.extract 0 a.size = a := by
  apply ByteArray.ext
  apply Array.ext'
  simp [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]

theorem ByteArray.append_assoc' (a b c : ByteArray) : (a ++ b) ++ c = a ++ (b ++ c) := by
  apply ByteArray.ext; apply Array.ext'
  simp [ByteArray.data_append, Array.toList_append, List.append_assoc]

theorem ByteArray.extract_mid (pre mid suf : ByteArray) :
    (pre ++ mid ++ suf).extract pre.size (pre.size + mid.size) = mid := by
  rw [ByteArray.extract_append_left_exact (pre ++ mid) suf _ _ (by simp [ByteArray.size_append])]
  rw [ByteArray.extract_append_right_exact pre mid _ _ (le_refl _)]
  simp [ByteArray.extract_self]

theorem ByteArray.extract_prefix (pre suf : ByteArray) :
    (pre ++ suf).extract 0 pre.size = pre := by
  rw [ByteArray.extract_append_left_exact pre suf 0 pre.size (le_refl _), ByteArray.extract_self]

theorem ByteArray.extract_suffix (pre suf : ByteArray) :
    (pre ++ suf).extract pre.size (pre.size + suf.size) = suf := by
  rw [ByteArray.extract_append_right_exact pre suf _ _ (le_refl _)]
  simp [ByteArray.extract_self]

theorem weave_matches (front : ByteArray) (ops : Array ByteArray)
    (hf : front.size = frontBytes) (ho : ops.toList.map ByteArray.size = frameSizes) :
    FrontMatches front (weave front ops) ∧ FramesMatch ops (weave front ops) := by
  have hlen : ops.size = 4 := by
    have := congrArg List.length ho
    simpa [frameSizes] using this
  have hsz : ∀ i (hi : i < 4), (ops.getD i ByteArray.empty).size = frameSizes.getD i 0 := fun i hi => by
    have hi' := congrArg (fun l => l[i]?) ho
    have he : ops[i]? = some (ops.getD i ByteArray.empty) := by
      simp [Array.getD, hi, hlen]
    rw [List.getElem?_map, Array.getElem?_toList, he] at hi'
    have hf' : frameSizes[i]? = some (frameSizes.getD i 0) := by
      interval_cases i <;> rfl
    rw [hf'] at hi'
    simpa using hi'
  set f0 := front.extract 0 35824
  set f1 := front.extract 35824 36240
  set f2 := front.extract 36240 36656
  set f3 := front.extract 36656 38040
  set f4 := front.extract 38040 38280
  set o0 := ops.getD 0 ByteArray.empty
  set o1 := ops.getD 1 ByteArray.empty
  set o2 := ops.getD 2 ByteArray.empty
  set o3 := ops.getD 3 ByteArray.empty
  have sf0 : f0.size = 35824 := by simp [f0, ByteArray.size_extract, hf, frontBytes]
  have sf1 : f1.size = 416 := by simp [f1, ByteArray.size_extract, hf, frontBytes]
  have sf2 : f2.size = 416 := by simp [f2, ByteArray.size_extract, hf, frontBytes]
  have sf3 : f3.size = 1384 := by simp [f3, ByteArray.size_extract, hf, frontBytes]
  have sf4 : f4.size = 240 := by simp [f4, ByteArray.size_extract, hf, frontBytes]
  have so0 : o0.size = 37840 := hsz 0 (by decide)
  have so1 : o1.size = 25984 := hsz 1 (by decide)
  have so2 : o2.size = 18560 := hsz 2 (by decide)
  have so3 : o3.size = 15232 := hsz 3 (by decide)
  have hw : weave front ops = f0 ++ o0 ++ f1 ++ o1 ++ f2 ++ o2 ++ f3 ++ o3 ++ f4 := rfl
  have hwsz : (weave front ops).size = XB.pzB := by
    rw [hw]
    simp only [ByteArray.size_append, sf0, sf1, sf2, sf3, sf4, so0, so1, so2, so3]
    rfl
  have hget : ∀ i < 4, ops[i]! = ops.getD i ByteArray.empty := fun i hi => by
    have hi' : i < ops.size := by omega
    simp [getElem!_pos ops i hi', Array.getD, hi']
  refine ⟨⟨hf, hwsz, fun r hr => ?_⟩, ⟨ho, fun i hi f hf' => ?_⟩⟩
  · simp only [regions, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · have ha : weave front ops = f0 ++ (o0 ++ f1 ++ o1 ++ f2 ++ o2 ++ f3 ++ o3 ++ f4) := by
        rw [hw]; simp only [ByteArray.append_assoc']
      conv_lhs => rw [ha, show (35824 : Nat) = f0.size from sf0.symm, ByteArray.extract_prefix]
      rfl
    · have ha : weave front ops = (f0 ++ o0) ++ f1 ++ (o1 ++ f2 ++ o2 ++ f3 ++ o3 ++ f4) := by
        rw [hw]; simp only [ByteArray.append_assoc']
      have hp : (f0 ++ o0).size = 73664 := by simp only [ByteArray.size_append, sf0, so0]
      have hm : (f0 ++ o0).size + f1.size = 74080 := by omega
      conv_lhs => rw [ha, ← hp, ← hm, ByteArray.extract_mid]
      rfl
    · have ha : weave front ops = (f0 ++ o0 ++ f1 ++ o1) ++ f2 ++ (o2 ++ f3 ++ o3 ++ f4) := by
        rw [hw]; simp only [ByteArray.append_assoc']
      have hp : (f0 ++ o0 ++ f1 ++ o1).size = 100064 := by simp only [ByteArray.size_append, sf0, so0, sf1, so1]
      have hm : (f0 ++ o0 ++ f1 ++ o1).size + f2.size = 100480 := by omega
      conv_lhs => rw [ha, ← hp, ← hm, ByteArray.extract_mid]
      rfl
    · have ha : weave front ops = (f0 ++ o0 ++ f1 ++ o1 ++ f2 ++ o2) ++ f3 ++ (o3 ++ f4) := by
        rw [hw]; simp only [ByteArray.append_assoc']
      have hp : (f0 ++ o0 ++ f1 ++ o1 ++ f2 ++ o2).size = 119040 := by
        simp only [ByteArray.size_append, sf0, so0, sf1, so1, sf2, so2]
      have hm : (f0 ++ o0 ++ f1 ++ o1 ++ f2 ++ o2).size + f3.size = 120424 := by omega
      conv_lhs => rw [ha, ← hp, ← hm, ByteArray.extract_mid]
      rfl
    · have hp : (f0 ++ o0 ++ f1 ++ o1 ++ f2 ++ o2 ++ f3 ++ o3).size = 135656 := by
        simp only [ByteArray.size_append, sf0, so0, sf1, so1, sf2, so2, sf3, so3]
      have hm : (f0 ++ o0 ++ f1 ++ o1 ++ f2 ++ o2 ++ f3 ++ o3).size + f4.size = 135896 := by omega
      conv_lhs => rw [hw, ← hp, ← hm, ByteArray.extract_suffix]
      rfl
  · rw [hget i hi]
    interval_cases i
    · simp [frames] at hf'; subst hf'
      have ha : weave front ops = f0 ++ o0 ++ (f1 ++ o1 ++ f2 ++ o2 ++ f3 ++ o3 ++ f4) := by
        rw [hw]; simp only [ByteArray.append_assoc']
      rw [ha, show (35824 : Nat) = f0.size from sf0.symm, show (37840 : Nat) = o0.size from so0.symm,
          ByteArray.extract_mid]
    · simp [frames] at hf'; subst hf'
      have ha : weave front ops = (f0 ++ o0 ++ f1) ++ o1 ++ (f2 ++ o2 ++ f3 ++ o3 ++ f4) := by
        rw [hw]; simp only [ByteArray.append_assoc']
      have hp : (f0 ++ o0 ++ f1).size = 74080 := by simp only [ByteArray.size_append, sf0, so0, sf1]
      rw [ha, ← hp, show (25984 : Nat) = o1.size from so1.symm, ByteArray.extract_mid]
    · simp [frames] at hf'; subst hf'
      have ha : weave front ops = (f0 ++ o0 ++ f1 ++ o1 ++ f2) ++ o2 ++ (f3 ++ o3 ++ f4) := by
        rw [hw]; simp only [ByteArray.append_assoc']
      have hp : (f0 ++ o0 ++ f1 ++ o1 ++ f2).size = 100480 := by
        simp only [ByteArray.size_append, sf0, so0, sf1, so1, sf2]
      rw [ha, ← hp, show (18560 : Nat) = o2.size from so2.symm, ByteArray.extract_mid]
    · simp [frames] at hf'; subst hf'
      have hp : (f0 ++ o0 ++ f1 ++ o1 ++ f2 ++ o2 ++ f3).size = 120424 := by
        simp only [ByteArray.size_append, sf0, so0, sf1, so1, sf2, so2, sf3]
      rw [hw, ← hp, show (15232 : Nat) = o3.size from so3.symm, ByteArray.extract_mid]

theorem readField_eq_raw {front raw : ByteArray} (hM : FrontMatches front raw) {off size : Nat} {bs : ByteArray}
    (hr : readField front off size = some bs) :
    off + size ≤ raw.size ∧ raw.extract off (off + size) = bs := by
  unfold readField at hr
  cases hfind : regions.find? (fun (start, stop, _) => decide (start ≤ off ∧ off + size ≤ stop)) with
  | none => rw [hfind] at hr; cases hr
  | some reg =>
    obtain ⟨start, stop, dest⟩ := reg
    rw [hfind] at hr
    dsimp only at hr
    split at hr
    · rename_i hpos
      cases hr
      have hmem : (start, stop, dest) ∈ regions := List.mem_of_find?_eq_some hfind
      have hpred := List.find?_some hfind
      simp only [decide_eq_true_eq] at hpred
      have hstop : stop ≤ XB.pzB := by
        simp only [regions, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h | h | h | h | h <;> cases h <;> decide
      have heq := hM.2.2 (start, stop, dest) hmem
      have hex1 : (raw.extract start stop).extract (off - start) (off - start + size) = raw.extract off (off + size) := by
        have := ByteArray.extract_extract raw start (off - start) stop size (by omega) (by rw [hM.2.1]; exact hstop)
        simpa [Nat.add_sub_of_le hpred.1] using this
      have hdest : dest + (stop - start) ≤ frontBytes := by
        simp only [regions, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h | h | h | h | h <;> cases h <;> decide
      have hex2 : (front.extract dest (dest + (stop - start))).extract (off - start) (off - start + size) =
          front.extract (dest + (off - start)) (dest + (off - start) + size) := by
        have := ByteArray.extract_extract front dest (off - start) (dest + (stop - start)) size
          (by omega) (by rw [hM.1]; exact hdest)
        simpa [Nat.add_assoc] using this
      exact ⟨by rw [hM.2.1]; omega, by rw [← hex1, heq, hex2]⟩
    · cases hr

theorem digestAt_eq_of_extract {b : ByteArray} {off : Nat} {d : Digest}
    (hsz : off + 32 ≤ b.size) (heq : b.extract off (off + 32) = Lvm.digestBytes d) :
    Lvm.digestAt b off = d := by
  apply Vector.ext
  intro i hi
  have h1 : (b.extract off (off + 32)).data.toList[i]! = (Lvm.digestBytes d).data.toList[i]! := by
    rw [heq]
  have h2 : (b.extract off (off + 32)).data.toList[i]! = b.get! (off + i) := by
    simp only [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop, ByteArray.get!]
    rw [getElem!_pos _ i (by simp; omega), List.getElem_take, List.getElem_drop,
        getElem!_pos b.data (off + i) (by rw [ByteArray.size] at hsz; omega)]
    rfl
  have h3 : (Lvm.digestBytes d).data.toList[i]! = d[i] := by
    show d.toArray.toList[i]! = d[i]
    rw [getElem!_pos d.toArray.toList i (by simp [d.size_toArray]; omega)]
    rfl
  rw [Lvm.digestAt, Vector.getElem_ofFn, ← h2, h1, h3]

theorem capHit_of_capHitFront {front raw : ByteArray} (hM : FrontMatches front raw)
    {co ht lv p : Nat} {top : Digest} (hc : capHitFront front co ht lv p top = true) :
    Lvm6.V.capHit raw co ht lv p top = true := by
  unfold capHitFront at hc
  dsimp only at hc
  split at hc
  · rename_i hlt
    cases hr : readField front (co + 32 * (p % 2 ^ ht / 2 ^ (ht - lv))) 32 with
    | none => simp [hr] at hc
    | some bs =>
      rw [hr] at hc
      simp only [decide_eq_true_eq] at hc
      obtain ⟨hsz, hex⟩ := readField_eq_raw hM hr
      rw [hc] at hex
      have hd := digestAt_eq_of_extract hsz hex
      unfold Lvm6.V.capHit
      simp [hlt, hd]
  · cases hc

/-! ### `encodeOpening` / `encodeOpenings` extraction helpers -/

theorem foldl_append_size (acc : ByteArray) (ds : List Digest) :
    (ds.foldl (fun a d => a ++ Lvm.digestBytes d) acc).size = acc.size + 32 * ds.length := by
  induction ds generalizing acc with
  | nil => simp
  | cons d ds ih =>
    simp only [List.foldl_cons, ih, ByteArray.size_append, digestBytes_size', List.length_cons]
    omega

theorem foldl_append_prefix (acc : ByteArray) (ds : List Digest) :
    (ds.foldl (fun a d => a ++ Lvm.digestBytes d) acc).extract 0 acc.size = acc := by
  induction ds generalizing acc with
  | nil => exact ByteArray.extract_self acc
  | cons d ds ih =>
    simp only [List.foldl_cons]
    have h1 := ih (acc ++ Lvm.digestBytes d)
    have hsz : acc.size ≤ (acc ++ Lvm.digestBytes d).size := by simp [ByteArray.size_append]
    have h2 : ((ds.foldl (fun a d => a ++ Lvm.digestBytes d) (acc ++ Lvm.digestBytes d)).extract 0 (acc ++ Lvm.digestBytes d).size).extract 0 acc.size =
        (ds.foldl (fun a d => a ++ Lvm.digestBytes d) (acc ++ Lvm.digestBytes d)).extract 0 acc.size := by
      have := ByteArray.extract_extract (ds.foldl (fun a d => a ++ Lvm.digestBytes d) (acc ++ Lvm.digestBytes d))
        0 0 (acc ++ Lvm.digestBytes d).size acc.size (by omega)
        (by rw [foldl_append_size]; omega)
      simpa using this
    rw [← h2, h1, ByteArray.extract_append_left_exact _ _ _ _ (le_refl _), ByteArray.extract_self]

theorem foldl_append_at (acc : ByteArray) (ds : List Digest) :
    ∀ j < ds.length,
      (ds.foldl (fun a d => a ++ Lvm.digestBytes d) acc).extract (acc.size + 32 * j) (acc.size + 32 * j + 32) =
        Lvm.digestBytes (ds.getD j Lvm.zeroDigest) := by
  induction ds generalizing acc with
  | nil => intro j hj; cases hj
  | cons d ds ih =>
    intro j hj
    simp only [List.foldl_cons]
    cases j with
    | zero =>
      have h1 := foldl_append_prefix (acc ++ Lvm.digestBytes d) ds
      have hsz : (acc ++ Lvm.digestBytes d).size = acc.size + 32 := by
        simp [ByteArray.size_append, digestBytes_size']
      have h2 : ((ds.foldl (fun a d' => a ++ Lvm.digestBytes d') (acc ++ Lvm.digestBytes d)).extract 0 (acc ++ Lvm.digestBytes d).size).extract acc.size (acc.size + 32) =
          (ds.foldl (fun a d' => a ++ Lvm.digestBytes d') (acc ++ Lvm.digestBytes d)).extract acc.size (acc.size + 32) := by
        have := ByteArray.extract_extract (ds.foldl (fun a d' => a ++ Lvm.digestBytes d') (acc ++ Lvm.digestBytes d))
          0 acc.size (acc ++ Lvm.digestBytes d).size 32 (by omega) (by rw [foldl_append_size]; omega)
        simpa using this
      simp only [Nat.mul_zero, Nat.add_zero]
      rw [← h2, h1, ByteArray.extract_append_right_exact _ _ _ _ (le_refl _),
          Nat.sub_self, Nat.add_sub_cancel_left, ← digestBytes_size' d, ByteArray.extract_self]
      rfl
    | succ j =>
      have h1 := ih (acc ++ Lvm.digestBytes d) j (Nat.lt_of_succ_lt_succ hj)
      have hsz : (acc ++ Lvm.digestBytes d).size = acc.size + 32 := by
        simp [ByteArray.size_append, digestBytes_size']
      rw [hsz] at h1
      have ha : acc.size + 32 + 32 * j = acc.size + 32 * (j + 1) := by omega
      rw [ha] at h1
      simpa using h1

theorem encodeOpening_size (p : Prefix) :
    (encodeOpening p).size = p.row.size + 32 * p.siblingsRev.length := by
  unfold encodeOpening
  rw [foldl_append_size, List.length_reverse]

theorem ByteArray.append_empty_left (a : ByteArray) : ByteArray.empty ++ a = a := by
  apply ByteArray.ext; apply Array.ext'
  simp [Array.toList_append]

theorem ByteArray.append_empty_right (a : ByteArray) : a ++ ByteArray.empty = a := by
  apply ByteArray.ext; apply Array.ext'
  simp [Array.toList_append]

theorem foldl_openings_append (acc : ByteArray) (ps : List Prefix) :
    ps.foldl (fun a q => a ++ encodeOpening q) acc =
      acc ++ encodeOpenings ps := by
  unfold encodeOpenings
  induction ps generalizing acc with
  | nil => exact (ByteArray.append_empty_right acc).symm
  | cons p ps ih =>
    simp only [List.foldl_cons]
    rw [ih (acc ++ encodeOpening p), ih (ByteArray.empty ++ encodeOpening p),
        ByteArray.append_empty_left, ByteArray.append_assoc']

theorem openN_of_prefixes (L : Log) (front raw : ByteArray) (hM : FrontMatches front raw)
    (co ht lv lb : Nat) :
    ∀ (ps : List Prefix) (off : Nat) (k : Nat → List Nat → OProg Bool),
      (∀ o ∈ ps, PrefixOk L lb (ht - lv) o ∧ o.position < 2 ^ ht ∧ capHitFront front co ht lv o.position o.current = true) →
      off + (encodeOpenings ps).size ≤ raw.size →
      raw.extract off (off + (encodeOpenings ps).size) = encodeOpenings ps →
      (Lvm6.V.openN raw co ht lv lb (ps.map Prefix.position) off k).runLog L =
        (k (off + ps.length * (lb + 32 * (ht - lv)))
          ((List.range ps.length).map fun idx => off + idx * (lb + 32 * (ht - lv)))).runLog L
  | [], off, k, _, _, _ => by
    simp [Lvm6.V.openN]
  | o :: os, off, k, hall, hsz, hex => by
    have ho := hall o (by simp)
    obtain ⟨⟨hrsz, hslen, e₀, he₀, hcl⟩, hlt, hcap⟩ := ho
    have hrec : (encodeOpening o).size = lb + 32 * (ht - lv) := by
      rw [encodeOpening_size, hrsz, hslen]
    have hcons : encodeOpenings (o :: os) = encodeOpening o ++ encodeOpenings os := by
      unfold encodeOpenings
      simp only [List.foldl_cons]
      rw [ByteArray.append_empty_left, foldl_openings_append]
      rfl
    rw [hcons, ByteArray.size_append, hrec] at hsz hex
    have hexO : raw.extract off (off + (lb + 32 * (ht - lv))) = encodeOpening o := by
      have h1 := ByteArray.extract_extract raw off 0 (off + (lb + 32 * (ht - lv) + (encodeOpenings os).size))
        (lb + 32 * (ht - lv)) (by omega) hsz
      simp only [Nat.add_zero, Nat.zero_add] at h1
      rw [← h1, hex, ByteArray.extract_append_left_exact _ _ _ _ (by omega), ← hrec, ByteArray.extract_self]
    have hexRest : raw.extract (off + (lb + 32 * (ht - lv)))
        (off + (lb + 32 * (ht - lv)) + (encodeOpenings os).size) = encodeOpenings os := by
      have h1 := ByteArray.extract_extract raw off (lb + 32 * (ht - lv))
        (off + (lb + 32 * (ht - lv) + (encodeOpenings os).size)) (encodeOpenings os).size (by omega) hsz
      rw [← h1, hex, ByteArray.extract_append_right_exact _ _ _ _ (by omega)]
      have h2 : lb + 32 * (ht - lv) + (encodeOpenings os).size - (encodeOpening o).size = (encodeOpenings os).size := by omega
      have h3 : lb + 32 * (ht - lv) - (encodeOpening o).size = 0 := by omega
      rw [h2, h3, ByteArray.extract_self]
    have hexRow : raw.extract off (off + lb) = o.row := by
      have h1 := ByteArray.extract_extract raw off 0 (off + (lb + 32 * (ht - lv))) lb (by omega) (by omega)
      simp only [Nat.add_zero, Nat.zero_add] at h1
      rw [← h1, hexO, encodeOpening, ← hrsz, foldl_append_prefix]
    have hexSib : ∀ j < ht - lv,
        raw.extract (off + lb + 32 * j) (off + lb + 32 * j + 32) =
          Lvm.digestBytes (o.siblingsRev.reverse.getD j Lvm.zeroDigest) := by
      intro j hj
      have h1 := ByteArray.extract_extract raw off (lb + 32 * j) (off + (lb + 32 * (ht - lv))) 32
        (by omega) (by omega)
      have ha : off + (lb + 32 * j) = off + lb + 32 * j := by omega
      rw [ha] at h1
      rw [← h1, hexO, encodeOpening]
      have h2 := foldl_append_at o.row o.siblingsRev.reverse j (by rw [List.length_reverse]; omega)
      simpa [hrsz, Nat.add_assoc] using h2
    simp only [List.map_cons, Lvm6.V.openN]
    rw [if_neg (by omega), hexRow]
    simp only [OProg.runLog, he₀, Option.bind_some]
    have hmod : o.position % 2 ^ ht = o.position := Nat.mod_eq_of_lt hlt
    rw [hmod]
    have hclRun := climbN_of_ClimbLog L raw (ht - lv) 0 o.position e₀.2 o.current o.siblingsRev.reverse (off + lb)
      (fun top off' => if Lvm6.V.capHit raw co ht lv o.position top then
        Lvm6.V.openN raw co ht lv lb (os.map Prefix.position) off' fun off'' oss => k off'' (off :: oss)
        else .ret false)
      hcl (by omega) hexSib
    simp only [Nat.pow_zero, Nat.div_one] at hclRun
    rw [hclRun, if_pos (capHit_of_capHitFront hM hcap)]
    have hoff : off + lb + 32 * (ht - lv) = off + (lb + 32 * (ht - lv)) := by omega
    rw [hoff]
    have ih := openN_of_prefixes L front raw hM co ht lv lb os (off + (lb + 32 * (ht - lv)))
      (fun off'' oss => k off'' (off :: oss)) (fun q hq => hall q (List.mem_cons_of_mem _ hq))
      (by omega) hexRest
    rw [ih]
    have hlen : off + (lb + 32 * (ht - lv)) + os.length * (lb + 32 * (ht - lv)) =
        off + (os.length + 1) * (lb + 32 * (ht - lv)) := by ring
    have hrange : off :: ((List.range os.length).map fun idx => off + (lb + 32 * (ht - lv)) + idx * (lb + 32 * (ht - lv))) =
        (List.range (os.length + 1)).map fun idx => off + idx * (lb + 32 * (ht - lv)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [Nat.zero_mul, Nat.add_zero]
      congr 1
      apply List.map_congr_left
      intro idx _
      simp only [Function.comp_apply, Nat.succ_eq_add_one]
      ring
    rw [hlen, hrange]; rfl

/-! ### Step-by-step walk replay from `primsC` to `PN` -/

/-- `ops` is a prefix of `opsAll`. -/
def IsPrefixArr (ops opsAll : Array ByteArray) : Prop :=
  ops.size ≤ opsAll.size ∧ ∀ i < ops.size, ops[i]! = opsAll[i]!

theorem IsPrefixArr.push_eq {ops opsAll : Array ByteArray} {x : ByteArray}
    (hp : IsPrefixArr (ops.push x) opsAll) :
    IsPrefixArr ops opsAll ∧ ops.size < opsAll.size ∧ opsAll[ops.size]! = x := by
  have hlt : ops.size < opsAll.size := by
    have := hp.1; simp [Array.size_push] at this; omega
  have heq : opsAll[ops.size]! = x := by
    have h1 := hp.2 ops.size (by simp [Array.size_push])
    have h2 : (ops.push x)[ops.size]! = x := by
      rw [getElem!_pos (ops.push x) ops.size (by simp [Array.size_push]), Array.getElem_push_eq]
    rw [h2] at h1; exact h1.symm
  refine ⟨⟨by omega, fun i hi => ?_⟩, hlt, heq⟩
  have h1 := hp.2 i (by simp [Array.size_push]; omega)
  have h2 : (ops.push x)[i]! = ops[i]! := by
    rw [getElem!_pos (ops.push x) i (by simp [Array.size_push]; omega),
        getElem!_pos ops i hi, Array.getElem_push_lt hi]
  rw [← h2]; exact h1

/-- Continuation invariant: whenever the compact continuation accepts some `(raw, opsAll, acc)`,
it satisfies `FrontMatches`, `FramesMatch`, `IsPrefixArr`, and the unpacked continuation accepts on `raw`. -/
def ContSim (L : Log) (front : ByteArray) (kc : Driver → OProg (Option Decoded))
    (kn : ByteArray → NS → OProg Bool) : Prop :=
  ∀ s raw opsAll acc,
    (kc s).runLog L = some (some (raw, opsAll, acc)) →
    FrontMatches front raw ∧ FramesMatch opsAll raw ∧ IsPrefixArr s.openings opsAll ∧
      (kn raw s.cursor).runLog L = some true

private theorem sim_rep (L : Log) (front : ByteArray) (P : Prims StepC) (Q : ByteArray → Prims NStep)
    (hseqP : P.seq = fun a b s k => a s fun s' => b s' k)
    (hskipP : P.skip = fun s k => k s)
    (hseqQ : ∀ raw, (Q raw).seq = fun a b ns k => a ns fun ns' => b ns' k)
    (hskipQ : ∀ raw, (Q raw).skip = fun ns k => k ns)
    (fc : StepC) (fn : ByteArray → NStep)
    (hstep : ∀ kc kn, ContSim L front kc kn → ContSim L front (fun s => fc s kc) (fun raw ns => fn raw ns (kn raw))) :
    ∀ m kc kn, ContSim L front kc kn →
      ContSim L front (fun s => P.rep fc m s kc) (fun raw ns => (Q raw).rep (fn raw) m ns (kn raw))
  | 0, kc, kn, h => by simpa [Prims.rep, hskipP, hskipQ] using h
  | m + 1, kc, kn, h => by
    simp only [Prims.rep, hseqP, hseqQ]
    exact hstep _ _ (sim_rep L front P Q hseqP hskipP hseqQ hskipQ fc fn hstep m kc kn h)

private theorem sim_rd (L : Log) (front : ByteArray) (levs : List Lev) (w : Nat)
    (kc : Driver → OProg (Option Decoded)) (kn : ByteArray → NS → OProg Bool)
    (hk : ContSim L front kc kn) :
    ContSim L front (fun s => (primsC front levs).rd w s kc)
      (fun raw ns => (PN raw levs).rd w ns (kn raw)) := by
  intro s raw opsAll acc hrun
  simp only [primsC] at hrun
  cases hr : readField front s.cursor.off w with
  | none => rw [hr] at hrun; simp [OProg.runLog] at hrun
  | some bs =>
    rw [hr] at hrun
    obtain ⟨hFM, hFr, hPref, hkn⟩ := hk _ raw opsAll acc hrun
    obtain ⟨hsz, hex⟩ := readField_eq_raw hFM hr
    refine ⟨hFM, hFr, hPref, ?_⟩
    simp only [PN]
    rw [if_neg (by omega), hex]
    exact hkn

private theorem sim_draw (L : Log) (front : ByteArray) (levs : List Lev)
    (chk : Nat → Bool) (upd : List Nat → Nat → List Nat)
    (kc : Driver → OProg (Option Decoded)) (kn : ByteArray → NS → OProg Bool)
    (hk : ContSim L front kc kn) :
    ContSim L front (fun s => (primsC front levs).draw chk upd s kc)
      (fun raw ns => (PN raw levs).draw chk upd ns (kn raw)) := by
  intro s raw opsAll acc hrun
  simp only [primsC] at hrun
  split at hrun
  · rename_i hcap
    simp only [OProg.runLog, Option.bind_eq_some_iff] at hrun
    obtain ⟨e, he, hrest⟩ := hrun
    split at hrest
    · rename_i hchk
      obtain ⟨hFM, hFr, hPref, hkn⟩ := hk _ raw opsAll acc hrest
      refine ⟨hFM, hFr, hPref, ?_⟩
      simp only [PN, if_pos hcap, OProg.runLog, he, Option.bind_some]
      rw [if_pos hchk]
      exact hkn
    · simp [OProg.runLog] at hrest
  · simp [OProg.runLog] at hrun

private theorem sim_posRest (L : Log) (front : ByteArray) (levs : List Lev) (ht : Nat) :
    ∀ cs kc kn, ContSim L front kc kn →
      ContSim L front (fun s => (primsC front levs).posRest ht cs s kc)
        (fun raw ns => (PN raw levs).posRest ht cs ns (kn raw))
  | [], kc, kn, h => by simpa [Prims.posRest, primsC, PN] using h
  | c :: cs, kc, kn, h => by
    simp only [Prims.posRest, primsC, PN]
    exact sim_draw L front levs tt (addPs ht c) _ _ (sim_posRest L front levs ht cs kc kn h)

private theorem sim_item (L : Log) (front : ByteArray) (levs : List Lev) (it : Item)
    (kc : Driver → OProg (Option Decoded)) (kn : ByteArray → NS → OProg Bool)
    (hk : ContSim L front kc kn) :
    ContSim L front (fun s => (primsC front levs).item levs it s kc)
      (fun raw ns => (PN raw levs).item levs it ns (kn raw)) := by
  cases it with
  | E n =>
    exact sim_rep L front (primsC front levs) (fun raw => PN raw levs) rfl rfl (fun _ => rfl) (fun _ => rfl)
      ((primsC front levs).rd 16) (fun raw => (PN raw levs).rd 16)
      (sim_rd L front levs 16) n kc kn hk
  | K n =>
    exact sim_rep L front (primsC front levs) (fun raw => PN raw levs) rfl rfl (fun _ => rfl) (fun _ => rfl)
      ((primsC front levs).rd 8) (fun raw => (PN raw levs).rd 8)
      (sim_rd L front levs 8) n kc kn hk
  | cap i =>
    intro s raw opsAll acc hrun
    simp only [Prims.item, primsC] at hrun
    cases hr : readField front s.cursor.off (32 * 2 ^ capOfL levs (levs.getD i default).ht (levs.getD i default).wd) with
    | none => rw [hr] at hrun; simp [OProg.runLog] at hrun
    | some bs =>
      rw [hr] at hrun
      obtain ⟨hFM, hFr, hPref, hkn⟩ := hk _ raw opsAll acc hrun
      obtain ⟨hsz, hex⟩ := readField_eq_raw hFM hr
      refine ⟨hFM, hFr, hPref, ?_⟩
      simp only [Prims.item, PN]
      rw [if_neg (by omega), hex]
      exact hkn
  | B => exact sim_draw L front levs tt keepPs kc kn hk
  | G g => exact sim_rd L front levs 8 _ _ (sim_draw L front levs (pw g) keepPs kc kn hk)
  | D n =>
    exact sim_rep L front (primsC front levs) (fun raw => PN raw levs) rfl rfl (fun _ => rfl) (fun _ => rfl)
      ((primsC front levs).draw tt keepPs) (fun raw => (PN raw levs).draw tt keepPs)
      (sim_draw L front levs tt keepPs) n kc kn hk
  | pos i g =>
    simp only [Prims.item, primsC, PN]
    intro s raw opsAll acc hrun
    exact (sim_rd L front levs 8 _ _ (sim_draw L front levs (pw g) _ _ _ (sim_posRest L front levs _ _ kc kn hk)))
      { s with cursor := { s.cursor with ps := [] } } raw opsAll acc hrun
  | «open» i =>
    intro s raw opsAll acc hrun
    simp only [Prims.item, primsC] at hrun
    cases hc : s.cursor.caps[i]? with
    | none => rw [hc] at hrun; simp [OProg.runLog] at hrun
    | some capInfo =>
      obtain ⟨co, ht, wd⟩ := capInfo
      cases hf : frames[i]? with
      | none => rw [hc, hf] at hrun; simp [OProg.runLog] at hrun
      | some f =>
        rw [hc, hf] at hrun
        dsimp only at hrun
        split at hrun
        · simp [OProg.runLog] at hrun
        · rename_i hcond
          have hiEq : s.openings.size = i := by omega
          have hoffEq : s.cursor.off = f.1 := by omega
          rw [OProg.runLog_bind] at hrun
          obtain ⟨res, hopen, hcont⟩ := Option.bind_eq_some_iff.mp hrun
          cases res with
          | none => simp [OProg.runLog] at hcont
          | some pair =>
            obtain ⟨opened, next⟩ := pair
            dsimp only at hcont
            split at hcont
            · rename_i hallB
              split at hcont
              · simp [OProg.runLog] at hcont
              · rename_i hszCond
                have hOutF : (encodeOpenings opened).size = f.2 := by omega
                have hOutRec : (encodeOpenings opened).size =
                    s.cursor.ps.length * (8 * min (occL levs ht wd) wd + 32 * (ht - capOfL levs ht wd)) := by omega
                obtain ⟨hFM, hFr, hPrefPush, hkn⟩ := hk _ raw opsAll acc hcont
                obtain ⟨hPref, hltAll, hOpsEq⟩ := IsPrefixArr.push_eq hPrefPush
                obtain ⟨hposEq, hOk⟩ := openCompressed_runLog_ok L (ht - capOfL levs ht wd)
                  (8 * min (occL levs ht wd) wd) s.cursor.ps (openingReader i front s) opened next hopen
                have hlt4 : i < 4 := by
                  have : opsAll.size = 4 := by
                    have := congrArg List.length hFr.1
                    simpa [frameSizes] using this
                  omega
                have hFrameRaw : raw.extract f.1 (f.1 + f.2) = encodeOpenings opened := by
                  rw [hFr.2 i hlt4 f hf, ← hiEq, hOpsEq]
                have hfBound : f.1 + f.2 ≤ raw.size := by
                  rw [hFM.2.1]
                  have : i < 4 := hlt4
                  interval_cases i <;> simp [frames] at hf <;> subst hf <;> decide
                have hall : ∀ o ∈ opened,
                    PrefixOk L (8 * min (occL levs ht wd) wd) (ht - capOfL levs ht wd) o ∧
                    o.position < 2 ^ ht ∧
                    capHitFront front co ht (capOfL levs ht wd) o.position o.current = true := by
                  intro o ho
                  have h1 := List.all_eq_true.mp hallB o ho
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
                  exact ⟨hOk o ho, h1.1.2, h1.2⟩
                refine ⟨hFM, hFr, hPref, ?_⟩
                simp only [Prims.item, PN, hc]
                have hopenRun := openN_of_prefixes L front raw hFM co ht (capOfL levs ht wd)
                  (8 * min (occL levs ht wd) wd) opened f.1
                  (fun off' os => kn raw { s.cursor with
                    off := off'
                    acc := .rows i s.cursor.ps wd (occL levs ht wd) (8 * min (occL levs ht wd) wd) os :: s.cursor.acc })
                  hall (by rw [hOutF]; exact hfBound) (by rw [hOutF]; exact hFrameRaw)
                rw [hposEq, ← hoffEq] at hopenRun
                rw [hopenRun]
                have hlenEq : opened.length = s.cursor.ps.length := by
                  have := congrArg List.length hposEq; simpa using this
                rw [hlenEq, ← hOutRec]
                exact hkn
            · simp [OProg.runLog] at hcont

theorem sim_walk (L : Log) (front : ByteArray) (levs : List Lev) :
    ∀ sched kc kn, ContSim L front kc kn →
      ContSim L front (fun s => (primsC front levs).walk levs sched s kc)
        (fun raw ns => (PN raw levs).walk levs sched ns (kn raw))
  | [], kc, kn, h => by simpa [Prims.walk, primsC, PN] using h
  | it :: rest, kc, kn, h => by
    simp only [Prims.walk, primsC, PN]
    exact sim_item L front levs it _ _ (sim_walk L front levs rest kc kn h)

/-- Helper: replay `verifyCompactWith` for an abstract decision function `F` (avoids unfolding `FBcB`). -/
theorem verifyCompactWith_replays (L : Log) (F : ByteArray → List NV → Bool) (vk c : Digest) (π : Proof)
    (dec : Decoded) (hszπ : π.size = pzBC) (hb1 : (Lvm.u64At π 8 == 1) = true)
    (hver : (verifyCompactWith (toVB P17B) F vk c (π.extract 0 frontBytes) (π.extract frontBytes pzBC)).runLog L =
      some (some dec)) :
    let raw := dec.1
    isS raw = true ∧ Cert.isB raw = true ∧ raw.size = XB.pzB ∧
      FrontMatches (π.extract 0 frontBytes) raw ∧
      (VB.bOneB (VS6M Cert.magicB (toVB P17B) F) vk c raw).runLog L = some true := by
  obtain ⟨raw, opsAll, acc⟩ := dec
  set front := π.extract 0 frontBytes
  set payload := π.extract frontBytes pzBC
  unfold verifyCompactWith at hver
  split at hver
  · rename_i hfront
    dsimp only at hver
    split at hver
    · rename_i hhdr
      simp only [OProg.runLog, Option.bind_eq_some_iff] at hver
      obtain ⟨e₀, he₀, e₁, he₁, hwalk⟩ := hver
      have hfin : ContSim L front (finishC front F)
          (fun raw' ns => .ret (F raw' ns.acc && decide (raw'.size ≤ ns.off))) := by
        intro s raw' ops' acc' hrun
        unfold finishC at hrun
        split at hrun
        · simp [OProg.runLog] at hrun
        · rename_i hokF
          dsimp only at hrun
          simp only [OProg.runLog, Option.some.injEq] at hrun
          split at hrun
          · rename_i hFB
            have hEq : (weave front s.openings, s.openings, s.cursor.acc) = (raw', ops', acc') :=
              Option.some.inj hrun
            have hrw : raw' = weave front s.openings := (congrArg Prod.fst hEq).symm
            have hops : ops' = s.openings := (congrArg (fun x => x.2.1) hEq).symm
            have haccEq : acc' = s.cursor.acc := (congrArg (fun x => x.2.2) hEq).symm
            subst hops
            have hsizes : s.openings.toList.map ByteArray.size = frameSizes := by
              by_contra hne; exact hokF (Or.inl hne)
            have hoff : s.cursor.off = XB.pzB := by
              by_contra hne; exact hokF (Or.inr hne)
            obtain ⟨hFM, hFr⟩ := weave_matches front s.openings hfront.1 hsizes
            rw [hrw]
            refine ⟨hFM, hFr, ⟨le_refl _, fun _ _ => rfl⟩, ?_⟩
            simp [OProg.runLog, hFB, hFM.2.1, hoff]
          · cases hrun
      obtain ⟨hFM, -, -, hdrive⟩ := sim_walk L front (toVB P17B).levs (toVB P17B).sched _ _ hfin
        _ raw opsAll acc hwalk
      have hreg0 : raw.extract 0 35824 = front.extract 0 35824 :=
        hFM.2.2 (0, 35824, 0) (by simp [regions])
      have hhl : V.hdrLen (toVB P17B) = 824 := rfl
      have hhdrRaw : raw.extract 0 (V.hdrLen (toVB P17B)) = front.extract 0 (V.hdrLen (toVB P17B)) := by
        have h1 := ByteArray.extract_extract raw 0 0 35824 824 (by decide) (by rw [hFM.2.1]; decide)
        have h2 := ByteArray.extract_extract front 0 0 35824 824 (by decide) (by rw [hFM.1]; decide)
        simp only [Nat.add_zero, Nat.zero_add] at h1 h2
        rw [hhl, ← h1, hreg0, h2]
      have hhdrPi : front.extract 0 (V.hdrLen (toVB P17B)) = π.extract 0 (V.hdrLen (toVB P17B)) := by
        have h1 := ByteArray.extract_extract π 0 0 frontBytes 824 (by decide) (by rw [hszπ]; decide)
        simp only [Nat.add_zero, Nat.zero_add] at h1
        rw [hhl]; exact h1
      have hrawPi824 : raw.extract 0 824 = π.extract 0 824 := hhdrRaw.trans hhdrPi
      have hbyte : ∀ k < 824, raw.get! k = π.get! k := fun k hk => by
        have h1 : (raw.extract 0 824).data.toList[k]! = (π.extract 0 824).data.toList[k]! := by
          rw [hrawPi824]
        simp only [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop,
          List.drop_zero, ByteArray.get!] at h1 ⊢
        have hrSz : raw.data.size = 135896 := hFM.2.1
        have hpSz : π.data.size = 114640 := hszπ
        rw [getElem!_pos _ k (by simp [hrSz]; omega),
            getElem!_pos _ k (by simp [hpSz]; omega)] at h1
        rw [getElem!_pos raw.data k (by omega), getElem!_pos π.data k (by omega)]
        simpa using h1
      have hb1Raw : (Lvm.u64At raw 8 == 1) = true := by
        have hu : Lvm.u64At raw 8 = Lvm.u64At π 8 := by
          unfold Lvm.u64At
          simp [hbyte 8 (by omega), hbyte 9 (by omega), hbyte 10 (by omega), hbyte 11 (by omega),
                hbyte 12 (by omega), hbyte 13 (by omega), hbyte 14 (by omega), hbyte 15 (by omega)]
        rw [hu]; exact hb1
      have h7raw : raw.data.getD 7 0 = 0x03 := by
        have hok := (Bool.and_eq_true _ _ |>.mp hhdr).1
        have hokRaw : hdrOkWithM Cert.magicB leafStmtF nodeStmtF (toVB P17B).nStar vk c (raw.extract 0 824) = true := by
          rw [← hhl, hhdrRaw]; exact hok
        unfold hdrOkWithM at hokRaw
        simp only [Bool.and_eq_true] at hokRaw
        have h7 := List.all_eq_true.mp hokRaw.1.1.1.1.1 7 (by decide)
        simp only [beq_iff_eq] at h7
        have hg := V.get7_extract raw 824 (by decide) (by rw [hFM.2.1]; decide)
        rw [hg] at h7
        simpa [Cert.magicB] using h7
      have h0raw : raw.data.getD 0 0 = 0x53 := by
        have hok := (Bool.and_eq_true _ _ |>.mp hhdr).1
        have hokRaw : hdrOkWithM Cert.magicB leafStmtF nodeStmtF (toVB P17B).nStar vk c (raw.extract 0 824) = true := by
          rw [← hhl, hhdrRaw]; exact hok
        unfold hdrOkWithM at hokRaw
        simp only [Bool.and_eq_true] at hokRaw
        have h0 := List.all_eq_true.mp hokRaw.1.1.1.1.1 0 (by decide)
        simp only [beq_iff_eq] at h0
        have hg0 : (raw.extract 0 824).get! 0 = raw.data.getD 0 0 := by
          have hszR : raw.data.size = 135896 := hFM.2.1
          show (raw.extract 0 824).data[0]! = raw.data.getD 0 0
          rw [ByteArray.data_extract, getElem!_pos _ 0 (by simp [hszR]), Array.getElem_extract,
              Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega)]
          rfl
        rw [hg0] at h0
        simpa [Cert.magicB] using h0
      have hSraw : isS raw = true := by unfold isS; rw [h0raw]; decide
      have hBraw : Cert.isB raw = true := by unfold Cert.isB; rw [h7raw]; decide
      refine ⟨hSraw, hBraw, hFM.2.1, hFM, ?_⟩
      unfold VB.bOneB VS6M
      rw [if_pos hb1Raw, if_pos (by rw [hFM.2.1, hhl]; decide), hhdrRaw, if_pos hhdr]
      simp only [OProg.runLog, he₀, Option.bind_some, he₁]
      rw [walkH_eq]
      exact hdrive
    · simp [OProg.runLog] at hver
  · simp [OProg.runLog] at hver

/-- **Main replay theorem for `VSBcompact`**: every proof accepted by `VSBcompact` on log `L`
has exact size `pzBC` and yields a canonical unpacked `raw` proof of size `pzB` sharing the
exact same 5 front segments and accepted by `VSBdeployed` on the same log `L`. -/
theorem VSBcompact_replays (L : Log) (vk c : Digest) (π : Proof)
    (hacc : (VSBcompact vk c π).runLog L = some true) :
    π.size = pzBC ∧
      ∃ raw : Proof,
        isS raw = true ∧ Cert.isB raw = true ∧ raw.size = XB.pzB ∧
        FrontMatches (π.extract 0 frontBytes) raw ∧
        (V.VSBdeployed vk c raw).runLog L = some true := by
  unfold VSBcompact VB.bOneB at hacc
  split at hacc
  · rename_i hb1
    unfold VSBcompactRaw at hacc
    split at hacc
    · rename_i hfl
      split at hacc
      · rename_i hszπ
        rw [OProg.runLog_bind] at hacc
        obtain ⟨res, hver, hret⟩ := Option.bind_eq_some_iff.mp hacc
        simp only [OProg.runLog, Option.some.injEq] at hret
        cases res with
        | none => cases hret
        | some dec =>
          have h := verifyCompactWith_replays L (FBcB iBfast base6.P.eval8 tyFfastB pwSdep) vk c π dec hszπ hb1 hver
          refine ⟨hszπ, dec.1, h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
          have hdep : (V.VSBdeployed vk c dec.1) =
              VB.bOneB (VS6M Cert.magicB (toVB P17B) (FBcB iBfast base6.P.eval8 tyFfastB pwSdep)) vk c dec.1 := by
            unfold V.VSBdeployed VB.bOneB V.VSBfastB
            split <;> rfl
          rw [hdep]
          exact h.2.2.2.2
      · simp [OProg.runLog] at hacc
    · simp [OProg.runLog] at hacc
  · simp [OProg.runLog] at hacc

end Lvm6.CompactB
