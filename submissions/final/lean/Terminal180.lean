import CombinedCert
import AddressFront

/- Development verifier for the 180-bit addressed profile.
   Reuse Packed 56's transcript driver, row expansion and algebraic checks. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
namespace Lvm6.Terminal180
open RecursionFast Lvm Lvm.T Lvm6 Lvm6.V Lvm6.CompactB
open Multiproof.TruncatedMerkle (trimDigest)

private def readAt (input : ByteArray) (bit : Nat) : UInt8 :=
  let index := bit / 8
  let shift := UInt8.ofNat (bit % 8)
  let low := input.get! index
  if shift = 0 then low else
    let high := if index + 1 < input.size then input.get! (index + 1) else 0
    (low >>> shift) ||| (high <<< (8 - shift))

def readLabel (r : CompactB.Reader) : Option (Digest × CompactB.Reader) :=
  if r.next + 180 ≤ 8 * r.input.size then
    let o := r.next
    let a := r.input
    let arr : Array UInt8 := #[
      readAt a o, readAt a (o + 8), readAt a (o + 16), readAt a (o + 24),
      readAt a (o + 32), readAt a (o + 40), readAt a (o + 48), readAt a (o + 56),
      readAt a (o + 64), readAt a (o + 72), readAt a (o + 80), readAt a (o + 88),
      readAt a (o + 96), readAt a (o + 104), readAt a (o + 112), readAt a (o + 120),
      readAt a (o + 128), readAt a (o + 136), readAt a (o + 144), readAt a (o + 152),
      readAt a (o + 160), readAt a (o + 168), readAt a (o + 176) &&& 15,
      0, 0, 0, 0, 0, 0, 0, 0, 0]
    some (⟨arr, by simp [arr]⟩, {r with next := o + 180})
  else none

def address (tree h p : Nat) : ByteArray :=
  ⟨#[180,tree.toUInt8,h.toUInt8,p.toUInt8,(p >>> 8).toUInt8,
      (p >>> 16).toUInt8,(p >>> 24).toUInt8]⟩

def label (d : Digest) : ByteArray :=
  ((Lvm.digestBytes d).extract 0 22).push (d[22] &&& 15)

def projectWords (row out : ByteArray) (i : Nat) : Nat → ByteArray
  | 0 => out
  | k+1 =>
    let j := 48 + 8*i
    let out := out.push (row.get! j ^^^ row.get! (j+4))
    let out := out.push (row.get! (j+1) ^^^ row.get! (j+5))
    let out := out.push (row.get! (j+2) ^^^ row.get! (j+6))
    let out := out.push (row.get! (j+3) ^^^ row.get! (j+7))
    projectWords row out (i+1) k

def leafQuery (tree pos : Nat) (row : ByteArray) : ByteArray :=
  let a := address tree 0 pos
  if tree = 0 then projectWords row a 0 12 ++ row.extract 144 row.size else a ++ row

def parentQuery (tree level : Nat) (x : Prefix) (sib : Digest) : ByteArray :=
  let a := address tree (level+1) (x.position >>> (level+1))
  let u := label x.current
  let v := label sib
  if x.position.testBit level then a ++ v ++ u else a ++ u ++ v

private def oneSibling (level : Nat) (p : Prefix) (known : List (Nat × Digest))
    (r : CompactB.Reader) : Option (Digest × List (Nat × Digest) × CompactB.Reader) :=
  let key := p.key level ^^^ 1
  match assocGet? key known with
  | some d => some (d, known, r)
  | none => do
    let (d, next) ← readLabel r
    pure (d, (key, d) :: known, next)

def assignBatch (level : Nat) :
    List Prefix → List (Nat × Digest) → CompactB.Reader → Option (List (Prefix × Digest) × CompactB.Reader)
  | [], _, r => some ([], r)
  | p :: ps, table, r => do
    let (sibling, known, next) ← oneSibling level p table r
    let (out, reader) ← assignBatch level ps known next
    pure ((p, sibling) :: out, reader)

def siblingBatch (level : Nat) (ps : List Prefix) (r : CompactB.Reader) :
    Option (List (Prefix × Digest) × CompactB.Reader) := do
  let known ← rememberCurrent level ps
  assignBatch level ps known r

def leafHash (tree : Nat) (p : Nat × ByteArray) : OProg Prefix :=
  .query (leafQuery tree p.1 p.2) fun digest => .ret ⟨p.1, p.2, digest, []⟩

def parentHash (tree level : Nat) (p : Prefix × Digest) : OProg Prefix :=
  .query (parentQuery tree level p.1 p.2) fun digest =>
    .ret { p.1 with current := digest, siblingsRev := p.2 :: p.1.siblingsRev }

def walkUp (tree : Nat) : Nat → Nat → List Prefix → CompactB.Reader →
    OProg (Option (List Prefix × CompactB.Reader))
  | 0, _, ps, r => .ret (some (ps, r))
  | left + 1, level, ps, r =>
    match siblingBatch level ps r with
    | none => .ret none
    | some (next, reader) =>
      (mapOF (parentHash tree level) next).bind fun hashed =>
        walkUp tree left (level + 1) hashed reader

def openBatch (tree depth rowBytes zeros omitted : Nat) (restoreRow : Nat → ByteArray → ByteArray)
    (ps : List Nat) (r : CompactB.Reader) : OProg (Option (List Prefix × CompactB.Reader)) :=
  match readRows rowBytes zeros omitted restoreRow ps r with
  | none => .ret none
  | some (rows, next) =>
    (mapOF (leafHash tree) rows).bind fun heads => walkUp tree depth 0 heads next

def tight (r : CompactB.Reader) : Bool :=
  decide ((r.next + 7) / 8 ≤ r.input.size) &&
    AddressFront.cutsBC.all fun d =>
      decide (r.input.size ≤ AddressFront.payloadBytes - d ∨
        AddressFront.payloadBytes - d < (r.next + 7) / 8)

def operations (front : ByteArray) (levs : List Lev) : Prims StepC where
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
      if s.openings.size ≠ i ∨ old.off ≠ f.1 ∨ old.ps.length > 64 ∨ path > 26 then .ret none
      else
        let tail := rowRecoveryOf front s.read.input old.acc i
        (openBatch i path lb 0 tail.bytes tail.fill old.ps s.read).bind fun result =>
          match result with
          | none => .ret none
          | some (opened, next) =>
            if opened.all (fun o => decide (o.row.size = lb ∧ o.position < 2 ^ ht) &&
                capHitFront front co ht lv o.position o.current) then
              let output := encodeOpeningsFast f.2 opened
              if output.size ≠ f.2 ∨ output.size ≠ old.ps.length * record then .ret none
              else
                let os := (List.range old.ps.length).map fun idx => old.off + idx * record
                let updated := { old with
                  off := old.off + output.size
                  acc := .rows i old.ps wd oc lb os :: old.acc }
                k { cursor := updated, read := next, openings := s.openings.push output }
            else .ret none
    | _, _ => .ret none

def finishBatch (front : ByteArray) (F : ByteArray → List NV → Bool) (s : Driver) : OProg (Option Decoded) :=
  if s.openings.toList.map ByteArray.size ≠ frameSizes ∨ s.cursor.off ≠ XB.pzB ∨
      s.read.restZero = false ∨ tight s.read = false then .ret none
  else
    let raw := weaveFast front s.openings
    .ret (if F raw s.cursor.acc then some (raw, s.openings, s.cursor.acc) else none)

def decodeBatch (sh : VShape) (F : ByteArray → List NV → Bool)
    (vk c : Digest) (front payload : Proof) : OProg (Option Decoded) :=
  if front.size = frontBytes ∧ V.hdrLen sh ≤ frontBytes then
    let header := front.extract 0 (V.hdrLen sh)
    if hdrOkWithM Cert.magicB leafStmtF nodeStmtF sh.nStar vk c header &&
        decide (32 + V.hdrLen sh ≤ queryCap) then
      .query q0Q fun a₀ =>
        .query (Lvm.digestBytes a₀ ++ header) fun st =>
          let cursor : NS := ⟨V.hdrLen sh, ByteArray.empty, st, [], [], [], 0⟩
          let initial : Driver := ⟨cursor, ⟨payload, 0⟩, #[]⟩
          (operations front sh.levs).walk sh.levs sh.sched initial (finishBatch front F)
    else .ret none
  else .ret none

def gatedShape : Shape :=
  { P17B with levels := P17B.levels.map fun l => { l with gOod := 23 } }

def terminal : Lvm.T.SProg := fun vk c π =>
  if V.flagB = true then
    if π.size ∈ AddressFront.legalLengths then
      match AddressFront.expandFront π with
      | none => .ret false
      | some front =>
        let payload := π.extract AddressFront.shortFrontBytes π.size
        (decodeBatch (toVB gatedShape)
          (Lvm6.Subfield32.Fast.FBcB iBfast phiFast6 tyFfastB pwSdep) vk c front payload).bind
          fun res => .ret res.isSome
    else .ret false
  else .ret false

theorem strict_limit (vk c : Digest) (π : Proof) (h : 50 * 1024 ≤ π.size) :
    terminal vk c π = .ret false := by
  have hn : π.size ∉ AddressFront.legalLengths :=
    fun hm => (Nat.not_lt.mpr h) (AddressFront.below50 π.size hm)
  simp only [terminal, hn, ↓reduceIte, ite_self]

#print axioms strict_limit

/-! ## Addressed query accounting, adapted from the Packed 56 codec. -/
theorem assignBatch_firsts (level : Nat) (ps : List Prefix) (tbl : List (Nat × Digest))
    (r : CompactB.Reader) (out : List (Prefix × Digest)) (next : CompactB.Reader)
    (ok : assignBatch level ps tbl r = some (out, next)) :
    out.map Prod.fst = ps := by
  induction ps generalizing tbl r out next with
  | nil => cases ok; rfl
  | cons p ps ih =>
    cases hsib : oneSibling level p tbl r with
    | none => simp [assignBatch, hsib] at ok
    | some entry =>
      obtain ⟨sibling, known, reader⟩ := entry
      cases htail : assignBatch level ps known reader with
      | none => simp [assignBatch, hsib, htail] at ok
      | some entry =>
        obtain ⟨os, r'⟩ := entry
        simp [assignBatch, hsib, htail] at ok
        obtain ⟨rfl, rfl⟩ := ok
        simp [ih known reader os r' htail]

theorem siblingBatch_firsts (level : Nat) (ps : List Prefix) (r : CompactB.Reader)
    (out : List (Prefix × Digest)) (next : CompactB.Reader)
    (ok : siblingBatch level ps r = some (out, next)) :
    out.map Prod.fst = ps := by
  obtain ⟨known, _, h⟩ := Option.bind_eq_some_iff.mp ok
  exact assignBatch_firsts level ps known r out next h

/-! ## Query count bound -/

theorem walkUp_queries_le (tree : Nat) (H : ByteArray → Digest) :
    ∀ (left level : Nat) (ps : List Prefix) (r : CompactB.Reader),
      ((walkUp tree left level ps r).queries H).length ≤ ps.length * left
  | 0, _, _, _ => by simp [walkUp, OProg.queries]
  | left + 1, level, ps, r => by
    unfold walkUp
    rw [mapOF_eq]
    cases hs : siblingBatch level ps r with
    | none => simp [OProg.queries]
    | some pair =>
      obtain ⟨next, reader⟩ := pair
      have hlen : next.length = ps.length := by
        have := congrArg List.length (siblingBatch_firsts level ps r next reader hs)
        simpa using this
      rw [Lvm6.CompactB.OProg.queries_bind]
      have hm := evalOracle_mapO H (parentHash tree level) next (fun _ => by simp [parentHash, OProg.queries])
      have ih := walkUp_queries_le tree H left (level + 1)
        (evalOracle H (mapO (parentHash tree level) next)) reader
      rw [hm.2, hlen] at ih
      rw [hm.1, hlen]
      have : ps.length + ps.length * left = ps.length * (left + 1) := by ring
      omega

theorem openBatch_queries_le (tree : Nat) (H : ByteArray → Digest) (depth rowBytes zeros omitted : Nat)
    (restoreRow : Nat → ByteArray → ByteArray) (ps : List Nat) (r : CompactB.Reader) :
    ((openBatch tree depth rowBytes zeros omitted restoreRow ps r).queries H).length ≤ ps.length * (1 + depth) := by
  unfold openBatch
  rw [mapOF_eq]
  cases hr : readRows rowBytes zeros omitted restoreRow ps r with
  | none => simp [OProg.queries]
  | some pair =>
    obtain ⟨rows, next⟩ := pair
    have hlen : rows.length = ps.length := by
      have := congrArg List.length (readRowsAux_props rowBytes zeros omitted restoreRow ps [] r rows next hr).1
      simpa using this
    rw [Lvm6.CompactB.OProg.queries_bind]
    have hm := evalOracle_mapO H (leafHash tree) rows (fun _ => by simp [leafHash, OProg.queries])
    have hc := walkUp_queries_le tree H depth 0 (evalOracle H (mapO (leafHash tree) rows)) next
    rw [hm.2, hlen] at hc
    rw [hm.1, hlen]
    have : ps.length + ps.length * depth = ps.length * (1 + depth) := by ring
    omega

theorem qSchedC_gatedShape : 2 + qSchedC (levsB gatedShape) (sched6B gatedShape) ≤ qVlvm := by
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
    (((operations front levs).draw chk upd s k).queries H).length ≤ 1 + B := by
  simp only [operations]
  split
  · simp only [OProg.queries, List.length_cons]
    by_cases hc : chk (Lvm.answerBits (H (Lvm.digestBytes s.cursor.st ++ s.cursor.buf))) = true
    · rw [if_pos hc]; rw [Nat.add_comm 1 B]; exact Nat.succ_le_succ (hk _)
    · rw [if_neg hc]; simp [OProg.queries]
  · simp [OProg.queries]

private theorem queries_rd_le (H : ByteArray → Digest) (front : ByteArray) (levs : List Lev)
    (w : Nat) (s : Driver) (k : Driver → OProg (Option Decoded)) (B : Nat)
    (hk : ∀ s', ((k s').queries H).length ≤ B) :
    (((operations front levs).rd w s k).queries H).length ≤ 0 + B := by
  simp only [operations, Nat.zero_add]
  cases readField front s.cursor.off w with
  | none => simp [OProg.queries]
  | some bs => exact hk _

private theorem queries_posRest_le (H : ByteArray → Digest) (front : ByteArray) (levs : List Lev) (ht : Nat) :
    ∀ (cs : List Nat) (s : Driver) (k : Driver → OProg (Option Decoded)) (B : Nat),
      (∀ s', ((k s').queries H).length ≤ B) →
      (((operations front levs).posRest ht cs s k).queries H).length ≤ cs.length + B
  | [], s, k, B, hk => by simp only [Prims.posRest, operations, List.length_nil, Nat.zero_add]; exact hk s
  | c :: cs, s, k, B, hk => by
    simp only [Prims.posRest, List.length_cons]
    have h1 := queries_draw_le H front levs tt (addPs ht c) s
      (fun s' => (operations front levs).posRest ht cs s' k) (cs.length + B)
      (fun s' => queries_posRest_le H front levs ht cs s' k B hk)
    exact h1.trans (by omega)

theorem queries_gateItem_le (H : ByteArray → Digest) (front : ByteArray) (levs : List Lev)
    (item : Item) (s : Driver) (k : Driver → OProg (Option Decoded)) (B : Nat)
    (hk : ∀ s', ((k s').queries H).length ≤ B) :
    (((operations front levs).item levs item s k).queries H).length ≤ qItemC levs item + B := by
  cases item with
  | E n =>
    simpa [Prims.item, qItemC] using
      queries_rep_le H (operations front levs) rfl rfl ((operations front levs).rd 16) 0
        (queries_rd_le H front levs 16) n s k B hk
  | K n =>
    simpa [Prims.item, qItemC] using
      queries_rep_le H (operations front levs) rfl rfl ((operations front levs).rd 8) 0
        (queries_rd_le H front levs 8) n s k B hk
  | cap i =>
    simp only [Prims.item, operations, qItemC, Nat.zero_add]
    cases readField front s.cursor.off (32 * 2 ^ capOfL levs (levs.getD i default).ht (levs.getD i default).wd) with
    | none => simp [OProg.queries]
    | some bs => exact hk _
  | B =>
    simpa [Prims.item, qItemC] using queries_draw_le H front levs tt keepPs s k B hk
  | G g =>
    simpa [Prims.item, operations, qItemC] using
      queries_rd_le H front levs 8 s (fun s' => (operations front levs).draw (pw g) keepPs s' k) (1 + B)
        (fun s' => queries_draw_le H front levs (pw g) keepPs s' k B hk)
  | D n =>
    simpa [Prims.item, qItemC] using
      queries_rep_le H (operations front levs) rfl rfl ((operations front levs).draw tt keepPs) 1
        (queries_draw_le H front levs tt keepPs) n s k B hk
  | pos i g =>
    simp only [Prims.item, qItemC]
    have h1 := queries_rd_le H front levs 8 { s with cursor := { s.cursor with ps := [] } }
      (fun s' => (operations front levs).draw (pw g) (addPs (levs.getD i default).ht ((levs.getD i default).cnts.headD 0)) s'
        (fun s'' => (operations front levs).posRest (levs.getD i default).ht (levs.getD i default).cnts.tail s'' k))
      (1 + ((levs.getD i default).cnts.tail.length + B))
      (fun s' => queries_draw_le H front levs (pw g) _ s' _ _
        (fun s'' => queries_posRest_le H front levs _ _ s'' k B hk))
    exact h1.trans (by omega)
  | «open» i =>
    simp only [Prims.item, operations, qItemC]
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
          have hpath : ht - capOfL levs ht wd ≤ 26 := by omega
          rw [Lvm6.CompactB.OProg.queries_bind]
          let tail := rowRecoveryOf front s.read.input s.cursor.acc i
          have hq := openBatch_queries_le i H (ht - capOfL levs ht wd) (8 * min (occL levs ht wd) wd)
            0 tail.bytes tail.fill s.cursor.ps s.read
          have hmul : s.cursor.ps.length * (1 + (ht - capOfL levs ht wd)) ≤ 1728 := by nlinarith
          have hq1664 : (OProg.queries H (openBatch i (ht - capOfL levs ht wd)
              (8 * min (occL levs ht wd) wd) 0 tail.bytes tail.fill s.cursor.ps s.read)).length ≤ 1728 := hq.trans hmul
          apply Nat.add_le_add hq1664
          cases evalOracle H (openBatch i (ht - capOfL levs ht wd) (8 * min (occL levs ht wd) wd)
              0 tail.bytes tail.fill s.cursor.ps s.read) with
          | none => simp [OProg.queries]
          | some pair =>
            dsimp only
            split
            · split
              · simp [OProg.queries]
              · exact hk _
            · simp [OProg.queries]

theorem queries_gateWalk_le (H : ByteArray → Digest) (front : ByteArray) (levs : List Lev) :
    ∀ (sched : List Item) (s : Driver) (k : Driver → OProg (Option Decoded)) (B : Nat),
      (∀ s', ((k s').queries H).length ≤ B) →
      (((operations front levs).walk levs sched s k).queries H).length ≤ qSchedC levs sched + B
  | [], s, k, B, hk => by
    simp only [Prims.walk, operations, qSchedC, List.map_nil, List.sum_nil, Nat.zero_add]; exact hk s
  | it :: rest, s, k, B, hk => by
    simp only [Prims.walk, qSchedC, List.map_cons, List.sum_cons]
    have h1 := queries_gateItem_le H front levs it s
      (fun s' => (operations front levs).walk levs rest s' k) (qSchedC levs rest + B)
      (fun s' => queries_gateWalk_le H front levs rest s' k B hk)
    exact Nat.le_trans h1 (by simp [qSchedC, Nat.add_assoc])

theorem queries_terminal (H : ByteArray → Digest) (vk c : Digest) (π : Proof) :
    ((terminal vk c π).queries H).length ≤ qVlvm := by
  unfold terminal
  generalize (Lvm6.Subfield32.Fast.FBcB iBfast phiFast6 tyFfastB pwSdep) = F
  split
  · split
    · cases hexp : AddressFront.expandFront π with
      | none => simp [OProg.queries]
      | some front =>
        dsimp only
        rw [Lvm6.CompactB.OProg.queries_bind]
        simp only [OProg.queries, List.length_nil, Nat.add_zero]
        unfold decodeBatch
        split
        · dsimp only
          split
          · simp only [OProg.queries, List.length_cons]
            have h1 := queries_gateWalk_le H front (toVB gatedShape).levs (toVB gatedShape).sched
              ⟨⟨V.hdrLen (toVB gatedShape), ByteArray.empty,
                H (Lvm.digestBytes (H q0Q) ++ front.extract 0 (V.hdrLen (toVB gatedShape))), [], [], [], 0⟩,
               ⟨π.extract AddressFront.shortFrontBytes π.size, 0⟩, #[]⟩
              (finishBatch front F) 0
              (fun s' => by unfold finishBatch; split <;> simp [OProg.queries])
            have h2 := qSchedC_gatedShape
            change ((operations front (levsB gatedShape)).walk (levsB gatedShape) (sched6B gatedShape) _ _ |>.queries H).length + 1 + 1 ≤ qVlvm
            have h1' : ((operations front (levsB gatedShape)).walk (levsB gatedShape) (sched6B gatedShape) _ _ |>.queries H).length ≤
                qSchedC (levsB gatedShape) (sched6B gatedShape) + 0 := h1
            omega
          · simp [OProg.queries]
        · simp [OProg.queries]
    · simp [OProg.queries]
  · simp [OProg.queries]


#print axioms queries_terminal
end Lvm6.Terminal180
