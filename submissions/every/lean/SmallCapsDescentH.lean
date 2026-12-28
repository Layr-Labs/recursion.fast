-- New for every H(0) (Δ6 step 6): the H(0) extraction law's glue (← `edenLayered_of_ex`): the dispatch at the
-- sizes `pz`/`fb` (`dispatchSizesAt`, `parser_flagSAt`), the run split of `layeredIRWith` (`sem_layeredWith_selected`),
-- the descent from a filled state at the opening's start `N` (`descend_from_filledH`), the H(0) header tape
-- (`hdrTape6H`), and `layeredEdenLawH_of`: the law of `layeredIRWith` on the H(0) fronts from a fill (`FillLawAt`)
-- and an output (`OutLawH`). Copies the generic lemmas of the gate-tainted `SmallCapsDescent*`/`SmallCapsResumeReady`.
-- Δ6 swap: the leader modules named here as sources (`SmallCapsDescent`, `SmallCapsResumeReady`) were removed in the
-- swap.
import SmallCapsFrontH
import SmallCapsLeaf30
import SmallCapsCertH
import Lvm6XIndOpen18
import Lvm6XCorrect
import SmallCapsResourceFrontSize
import SmallCapsRunBounds
import SmallCapsHeaderTape
import Lvm6XFront
import Lvm6WOnly

set_option autoImplicit false
set_option maxRecDepth 20000

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm.T Lvm.FS Lvm6 Lvm6.X Lvm6.Whir Lvm6.Cert
open LeanVM.Protocol.Compile (Ev)

/-! ## The dispatch at the sizes `pz`, `fb` -/

/-- The parse at `pz` leaves the tape's length word in `rLen` (`parsed_length` at `pz`). -/
theorem parsed_lengthAt (pz : Nat) (I : Array Word) (s : St) (inv : Inv s.M) :
    rd (semXIR I (parseIR pz) s).M rLen = I.getD 4 0 := by
  have size := inv.1
  simp only [regs] at size
  simp only [parseIR, readAt, kindPs, semXIR, runPrims, List.foldl, Prim.run, rA, rLen, rK, rB0, rIsK, rIsSz]
  simp (disch := first | decide | (simp only [size_set]; omega)) only [rd_set_self, rd_set_ne]
  rw [rd_set_self (by omega : 64 < s.M.size)]
  rfl

/-- The fallback-size test is well formed (`wf_checkSize` at `fb`). -/
theorem wf_checkSizeAt (fb : Nat) : WF (checkSizeAt fb) := by
  simp [checkSizeAt, WF, Prim.dst, rK, rB0]

/-- The fallback-size test's flags and output (`checkSize_sem` at `fb`). -/
theorem checkSizeAt_sem (fb : Nat) (I : Array Word) (s : St) (inv : Inv s.M) :
    rd (semXIR I (checkSizeAt fb) s).M rB0 = rd s.M rIsSz ||| (if rd s.M rLen = toWord fb then 1 else 0) ∧
    rd (semXIR I (checkSizeAt fb) s).M rIsSz = rd s.M rIsSz ∧ (semXIR I (checkSizeAt fb) s).o = s.o := by
  have size := inv.1
  simp only [regs] at size
  simp only [checkSizeAt, semXIR, runPrims, List.foldl, Prim.run, rLen, rK, rB0, rIsSz]
  simp (disch := first | decide | (simp only [size_set]; omega)) only [rd_set_self, rd_set_ne, XOp.eval]
  rw [rd_set_self (by omega : 66 < s.M.size)]
  exact ⟨rfl, trivial, trivial⟩

/-- `toWord` is injective below `2^64`. -/
theorem toWord_eq_iff {a b : Nat} (ha : a < 2^64) (hb : b < 2^64) : toWord a = toWord b ↔ a = b := by
  constructor
  · intro h
    have z := congrArg BitVec.toNat h
    simpa only [toNat_toWord ha, toNat_toWord hb] using z
  · intro h; rw [h]

/-- **The dispatch at `pz`, `fb`** (`dispatchSizes` at the sizes): after the parse and the size test, `rIsSz` flags
proofs of `pz` bytes and `rB0` proofs of `pz` or `fb` bytes. -/
theorem dispatchSizesAt (pz fb : Nat) (hpz : pz < 2^64) (hfb : fb < 2^64) (c : Digest) (π : Proof) (L : Log)
    (s : St) (inv : Inv s.M) (size : π.size < 2^64) :
    let I := (extractorInput c π L).toArray
    let t := semXIR I (parseIR pz) s
    let u := semXIR I (checkSizeAt fb) t
    (rd u.M rIsSz ≠ 0 ↔ π.size = pz) ∧ (rd u.M rB0 ≠ 0 ↔ π.size = pz ∨ π.size = fb) := by
  dsimp only
  let I := (extractorInput c π L).toArray
  let t := semXIR I (parseIR pz) s
  have invt : Inv t.M := inv_sem I (wf_extIRWith (pz := pz) (dec := .blk []) (by simp [WF])).1 inv
  have length : I.getD 4 0 = toWord π.size := by rw [getD_toArray, tape_getD4]
  have pack := toWord_eq_iff size hpz
  have fall := toWord_eq_iff size hfb
  have ⟨flag, kept, _⟩ := checkSizeAt_sem fb I t invt
  rw [flag, kept, parse_regs pz I s inv, parsed_lengthAt pz I s inv, length]
  change ((if toWord π.size = toWord pz then (1:Word) else 0) ≠ 0 ↔ _) ∧ _
  rw [show BitVec.ofNat 64 pz = toWord pz from rfl]
  by_cases a : π.size = pz <;> by_cases b : π.size = fb
  · rw [if_pos (pack.mpr a), if_pos (fall.mpr b)]
    exact ⟨iff_of_true (by decide) a, iff_of_true (by decide) (Or.inl a)⟩
  · rw [if_pos (pack.mpr a), if_neg (fun h => b (fall.mp h))]
    exact ⟨iff_of_true (by decide) a, iff_of_true (by decide) (Or.inl a)⟩
  · rw [if_neg (fun h => a (pack.mp h)), if_pos (fall.mpr b)]
    exact ⟨iff_of_false (by decide) a, iff_of_true (by decide) (Or.inr b)⟩
  · rw [if_neg (fun h => a (pack.mp h)), if_neg (fun h => b (fall.mp h))]
    exact ⟨iff_of_false (by decide) a, iff_of_false (by decide) (fun h => h.elim a b)⟩

/-- **The parse at `pz` flags an `S` proof** (`parser_flagS` at `pz`). -/
theorem parser_flagSAt (pz : Nat) (c : Digest) (p : Proof) (L : Log) (hS : isS p = true) (s : St) (inv : Inv s.M) :
    rd (semXIR (extractorInput c p L).toArray (parseIR pz) s).M rIsK ≠ 0 := by
  have b : p.data.getD 0 0 = sByte := beq_iff_eq.mp hS
  have h0 : p.data[0]? = some sByte := by
    rw [Array.getD_eq_getD_getElem?] at b
    cases h : p.data[0]? with
    | none => rw [h] at b; contradiction
    | some x => rw [h] at b; simpa using b
  have e : (extractorInput c p L).toArray.getD 5 0 &&& 0xFF = kindS := by
    apply BitVec.eq_of_toNat_eq
    rw [W.lowByte, getD_toArray, W.tape_byte0 c p L h0]
    rfl
  rw [W.parse_isK _ _ _ inv, if_pos e]
  decide

/-! ## The run of `layeredIRWith` -/

/-- The extractor's initial state has the log's index room (`initializer_room`, a copy). -/
theorem initializer_roomH (c : Digest) (π : Proof) (L : Log) :
    bX6+L.length+L.length ≤ (initSt (mem6+mpwX*(extractorInput c π L).length)).M.size := by
  have logs := log_le_input c π L
  simp only [initSt_M, size_runPrims, Array.size_replicate, bX6, mem6, mpwX]
  omega

attribute [local irreducible] semXIR

/-- **The run of `layeredIRWith d desc` on a selected `S` proof** (`sem_layered_selected` at `d`): parse, size
test, the front the size selects, the fill, the descent and the output. -/
theorem sem_layeredWith_selected (I : Array Word) (S : St) (d : XData) (D : XIR)
    (kind : rd (semXIR I (parseIR d.packed) S).M rIsK ≠ 0)
    (selected : rd (semXIR I (checkSizeRangeAt d.packed d.fallbackBytes) (semXIR I (parseIR d.packed) S)).M rB0 ≠ 0) :
    semXIR I (layeredIRWith d D) S = semXIR I d.out (semXIR I D (semXIR I d.fill
      (semXIR I (.ite rIsSz d.compactFront d.fallbackFront)
        (semXIR I (checkSizeRangeAt d.packed d.fallbackBytes) (semXIR I (parseIR d.packed) S))))) := by
  rw [layeredIRWith, dispatched_sem, if_neg kind, if_neg selected]
  simp only [semXIR_seq]

/-! ## The descent from a filled state -/

/-- **The state after the H(0) descent** (the leader's `Descended` at `Whir.I6 P17H`): `Inv`, no output, the heap
holds the history's pinned stack from `colB6`, and the memory has `mem6` words. -/
structure DescendedH (s : St) (h : List Ev) : Prop where
  /-- The memory invariant. -/
  inv : Inv s.M
  /-- No output yet. -/
  empty : s.o = #[]
  /-- The heap holds the pinned stack. -/
  witness : HeapHolds s.M (pick6 (Whir.I6 P17H) h)
  /-- The memory has `mem6` words. -/
  room : mem6 ≤ s.M.size

/-- **The front's cells at the opening's start `N`** and the rows are the descent's `FrontHeap` (`frontHeap` at
`N`). -/
theorem frontHeapAt {M : Mem} {h : List Ev} (N : ℕ) (hR : RowsD M h)
    (hS : ∀ rs0 o0 l1 rs1 o1 l2 rs2 sc, RunMidE mid0 (h.drop N) rs0 o0 l1 → RunMidE mid1 l1 rs1 o1 l2 →
      RunFinE finD l2 rs2 sc → ChF M 0 rs0 ∧ ChF M 1 rs1 ∧ ChF M 2 rs2 ∧ HiF M 0 o0.hi ∧ HiF M 1 o1.hi ∧ SF M sc) :
    ∀ rs0 o0 l1 rs1 o1 l2 rs2 sc,
      RunMid mid0 (h.drop N) rs0 o0 l1 → RunMid mid1 l1 rs1 o1 l2 →
      RunFin finD l2 rs2 sc →
      FrontHeap FDep M (LeanVM.Protocol.Compile.commits h) rs0 o0 rs1 o1 rs2 sc := by
  intro rs0 o0 l1 rs1 o1 l2 rs2 sc r0 r1 r2
  obtain ⟨c0, c1, c2, i0, i1, s0⟩ := hS rs0 o0 l1 rs1 o1 l2 rs2 sc r0 r1 r2
  obtain ⟨hlen, hrows⟩ := hR
  obtain ⟨a1, -, a3, a4⟩ := hrows 0 (by norm_num)
  obtain ⟨b1, -, -, b4⟩ := hrows 1 (by norm_num)
  obtain ⟨d1, -, -, d4⟩ := hrows 2 (by norm_num)
  exact ⟨rows0_bridge (by omega) a1 a3 a4,
    holdsW_rows (i := 1) (h := 24) (by omega) b1 rfl rfl b4,
    holdsW_rows (i := 2) (h := 23) (by omega) d1 rfl rfl d4,
    c0, c1, c2, i0, i1, s0⟩

/-- **The H(0) descent from a filled state** (`descend_from_filled` at H(0), the opening at `N`): on the H(0)
extractor's conjuncts, a state with `Inv`, no output, the rows and the front's cells at `N`, whose history's opening
starts at `N`, descends to the pinned stack. -/
theorem descend_from_filledH {SGood TGood : Hdr → Stack → Prop} {x : List UInt8} {h : List Ev}
    (good : ExtAll Whir.I6 SGood TGood P17H x h ∧ RG Whir.I6 Whir.GWDc P17H h)
    (I : Array Word) (N : ℕ) (filled : St) (invF : Inv filled.M) (outF : filled.o = #[])
    (rows : RowsD filled.M h)
    (seg : ∀ rs0 o0 l1 rs1 o1 l2 rs2 sc, RunMidE mid0 (h.drop N) rs0 o0 l1 → RunMidE mid1 l1 rs1 o1 l2 →
      RunFinE finD l2 rs2 sc → ChF filled.M 0 rs0 ∧ ChF filled.M 1 rs1 ∧ ChF filled.M 2 rs2 ∧
        HiF filled.M 0 o0.hi ∧ HiF filled.M 1 o1.hi ∧ SF filled.M sc)
    (n0 : ∀ (cl : StackClaim6) (n : Nat) (b : Bool), (whirP cl).after (h.drop n) = some (.ret b) → n = N)
    (hsz : 2^35 ≤ filled.M.size) :
    DescendedH (semXIR I descentBody filled) h := by
  obtain ⟨hx, hr⟩ := good
  obtain ⟨cl, ma, gw, tie⟩ := RG.mem_cands hr
  obtain ⟨n, _, h1, hs⟩ := gw openKey_P17H
  have first := n0 cl n true h1
  rw [first] at hs
  have mach := mach_of I FDep cellsOK filled invF hsz _ _ (frontHeapAt N rows seg)
  obtain ⟨U, hU, hA, hW, hRep, hI, hO⟩ := chainD I (LvD FDep) 64 bDep _ cl ma _ _ hs mach
  obtain ⟨y1, y2, y3⟩ := finOut FDep I _ U hRep hI (hO.trans outF) (by rw [lvRun_size]; exact hsz)
  have program : semXIR I descentBody filled = semXIR I finX (lvRun I (LvD FDep) filled 3) :=
    semXIR_descX6 I (LvD FDep) finX filled
  have witness : pick6 (Whir.I6 P17H) h = decD U := pick6_eq_decD hx.1 tie ⟨hU, hA, hW⟩
  have same : (semXIR I finX (lvRun I (LvD FDep) filled 3)).M.size = filled.M.size :=
    (size_sem I finX _).trans (lvRun_size ..)
  rw [program]
  exact ⟨y1, y2, witness.symm ▸ y3, by rw [same]; exact hsz⟩

/-! ## The H(0) header and opening -/

/-- **`hdrTape6` at H(0)**: an extraction of the H(0) scheme leaves the H(0) header view's fields on the tape. -/
theorem hdrTape6H {prog : Shape → Digest → List UInt8 → LeanVM.Protocol.Compile.VerifierProgram Bool} {vk : Digest}
    (c : Digest) (π : Proof) (L : Log) (x : List UInt8) (h : List Ev)
    (hE : (schemeOfAt sched6H prog P17H vk).Ex (fun _ x h => (x, h)) c π L = some (x, h)) :
    HdrTape (extractorInput c π L).toArray (hdrView P17H x) := by
  obtain ⟨rfl, hH⟩ := Ex_hdrP (shape := toVAt sched6H P17H) hE
  have h136 : 136 ≤ V.hdrLen (toVAt sched6H P17H) := by simp only [V.hdrLen]; omega
  refine ⟨?_, ?_, fun i hi => ?_, ?_⟩
  · exact tape_u64 (o := 8) (by norm_num) (by omega) hH
  · exact tape_u64 (o := 16) (by norm_num) (by omega) hH
  · exact tape_digest (o := 24) (by norm_num) (by omega) hH hi
  · have hl : (packBytes (hdrView P17H (π.data.toList.take (V.hdrLen (toVAt sched6H P17H)))).c'.toList).length = 4 := by
      rw [packBytes_length, Vector.length_toList]
    refine List.ext_getElem (by rw [List.length_map, List.length_range, hl]) fun i h1 h2 => ?_
    rw [List.getElem_map, List.getElem_range, ← List.getD_eq_getElem _ 0 h2]
    exact tape_digest (o := 56) (by norm_num) (by omega) hH (by simpa using h1)

/-- **The deployed opening opens `tPD i` positions at `P17H`** (`qlen_whirAt` at H(0)). -/
theorem qlen_whirAtH {Φ : Phases} (hw : Φ.whir = whirAt Whir.whirP) : ∀ cl, QLen tPD (Φ.whir P17H cl) :=
  fun cl ↦ by
    rw [hw]
    show QLen tPD (if openKey P17H = true then Whir.whirP cl else .fail)
    rw [openKey_P17H]
    exact Whir.qlen_whirP cl

/-! ## The extraction law from a fill and an output -/

/-- **What a fill gives the descent**, the opening at event `N` (the conclusion of `fillFromReady` at H(0)): from a
ready H(0) front of the raw proof of an H(0) extraction, the state after `fill` keeps `Inv`, has no output, keeps the
heap outside `[2^25, 2^26)`, holds the committed rows (`RowsD`) and the front's cells on every decomposition of
`h.drop N`, and the opening starts at `N`. -/
def FillLawAt (N : ℕ) (fill : XIR) : Prop :=
  ∀ {Φ : Phases} (_hF : PhasesFollowH Φ P17H) (_hW : ∀ cl, QLen tPD (Φ.whir P17H cl))
    {vk c : Digest} {π raw : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (_hE : (schemeOfAt sched6H (prog6 Φ) P17H vk).Ex (fun _ x h => (x, h)) c raw L = some (x, h))
    (_hs : raw.size = layoutH.rawBytes) (front : St) (_m1 : Inv front.M) (_m2 : front.o = #[])
    (_ready : FrontReadyH front.M raw L) (_hsz : 67108864 ≤ front.M.size),
    let final := semXIR (extractorInput c π L).toArray fill front
    Inv final.M ∧ final.o = #[] ∧
    (∀ y, regs ≤ y → (y < 33554432 ∨ 67108864 ≤ y) → rd final.M y = rd front.M y) ∧
    RowsD final.M h ∧
    (∀ rs0 o0 l1 rs1 o1 l2 rs2 sc, RunMidE mid0 (h.drop N) rs0 o0 l1 → RunMidE mid1 l1 rs1 o1 l2 →
      RunFinE finD l2 rs2 sc → ChF final.M 0 rs0 ∧ ChF final.M 1 rs1 ∧ ChF final.M 2 rs2 ∧
        HiF final.M 0 o0.hi ∧ HiF final.M 1 o1.hi ∧ SF final.M sc) ∧
    ∀ (cl : StackClaim6) (n : Nat) (b : Bool), (whirP cl).after (h.drop n) = some (.ret b) → n = N

/-- The physical tape still contains all original header words except the first three.
The output consumes the corrected kind and n. It does not consume the magic. -/
def HdrTape30 (I : Array Word) (x : Hdr) : Prop :=
  value30 I true = toWord x.b.toNat ∧ value30 I false = toWord x.n.toNat ∧
    (∀ i < 4, I.getD (8 + i) 0 = (packBytes x.h.toList).getD i 0) ∧
    (List.range 4).map (fun j => I.getD (12 + j) 0) = packBytes x.c'.toList

theorem tapeWord30 (c : Digest) (p : Proof) (L : Log) (j : Nat) (hj : j < 15) (hp : 120 ≤ p.size) :
    (extractorInput c p L).toArray.getD (5+j) 0 = Inplace30.readWord p (8*j) := by
  rw [getD_toArray, tape_getD_proof c p L (by omega), ← List.getD_eq_getElem _ 0,
    alignedWord p (by omega)]
  rfl

theorem correctedValues30 (c : Digest) (p : Proof) (L : Log)
    (hp : isCompactSizeH layoutH p.size ∨ p.size = layoutH.fallbackBytes) :
    let I := (extractorInput c p L).toArray
    let J := (extractorInput c (canonHead p) L).toArray
    value30 I true = J.getD 6 0 ∧ value30 I false = J.getD 7 0 := by
  have length : (extractorInput c p L).toArray.getD 4 0 = toWord p.size := by
    rw [getD_toArray, tape_getD4]
  dsimp only
  rcases hp with h | h
  · have long : 1072 ≤ p.size := (show 1072 ≤ minPackedH by decide).trans h.1
    have high : p.size ≤ 96928 := h.2
    have short : toWord p.size < (96929 : Word) := by
      change (toWord p.size).toNat < (96929 : Word).toNat
      exact lt_of_le_of_lt ((toNat_toWord_le p.size).trans high) (by decide)
    have yes : useHeader30 (extractorInput c p L).toArray ↔ Inplace30.tag p < 2 := by
      rw [useHeader30, length, PackedHead.flag_read c p L h, and_iff_right short]
    have h120 : 120 ≤ (canonHead p).size := by rw [canonHead_size long]; omega
    rw [tapeWord30 c (canonHead p) L 1 (by decide) h120,
        tapeWord30 c (canonHead p) L 2 (by decide) h120, canonHead_compact h,
        Inplace30.restoreHead_word p long (8*1) (by decide),
        Inplace30.restoreHead_word p long (8*2) (by decide)]
    by_cases tag : Inplace30.tag p < 2
    · simp only [value30, ite_eq_left (yes.mpr tag), ite_eq_left tag, PackedHead.flag_read c p L h]
      exact ⟨rfl,rfl⟩
    · simp only [value30, ite_eq_right (mt yes.mp tag), ite_eq_right tag]
      exact ⟨tapeWord30 c p L 1 (by decide) (by omega),tapeWord30 c p L 2 (by decide) (by omega)⟩
  · have no : ¬useHeader30 (extractorInput c p L).toArray := by
      intro h0
      have bad := h0.1
      rw [length, h] at bad
      exact (by decide : ¬ toWord layoutH.fallbackBytes < (96929 : Word)) bad
    simp only [value30, ite_eq_right no, canonHead, ite_eq_left h]
    exact ⟨rfl,rfl⟩

theorem headerTape30_transfer (c : Digest) {p raw : Proof} (L : Log) {x : Hdr}
    (hp : RawOfAt layoutH p raw) (h : HdrTape (extractorInput c raw L).toArray x) :
    HdrTape30 (extractorInput c p L).toArray x := by
  have head : HdrTape (extractorInput c (canonHead p) L).toArray x :=
    headerTape_transfer h (fun j hj => rawOfAtH_header hp c L hj)
  have long := rawOfAtH_long hp
  have both := correctedValues30 c p L (rawOfAtH_sizes hp)
  have same (j : Nat) (hj : j < 15) (lo : 3 ≤ j) :
      (extractorInput c p L).toArray.getD (5+j) 0 =
      (extractorInput c (canonHead p) L).toArray.getD (5+j) 0 := by
    rw [tapeWord30 c p L j hj (by omega),tapeWord30 c _ L j hj (rawOfAtH_head_min hp)]
    unfold canonHead
    split
    · rfl
    · unfold Inplace30.readWord
      rw [Inplace30.restoreHead_extract p long (by omega)]
  obtain ⟨a,b,hh,hc⟩ := head
  refine ⟨both.1.trans a, both.2.trans b, ?_, ?_⟩
  · intro i hi
    rw [← hh i hi, show 8+i = 5+(3+i) by omega]
    exact same _ (by omega) (by omega)
  · rw [← hc]
    apply List.map_congr_left
    intro i hi
    have hi' := List.mem_range.mp hi
    rw [show 12+i = 5+(7+i) by omega]
    exact same _ (by omega) (by omega)

/-- **What an output gives the extraction law** at H(0): on a descended state (`DescendedH`) over a tape holding the
H(0) header view of `x`, the decoded output of `out` is the H(0) witness. -/
def OutLawH (out : XIR) : Prop :=
  ∀ (I : Array Word) (s : St) (c : Digest) (x : List UInt8) (h : List Ev), DescendedH s h →
    HdrTape30 I (hdrView P17H x) → decodeWit (semXIR I out s).o.toList = some (layeredWitnessH (Whir.I6 P17H) c x h)

/-- **The H(0) extraction law from a fill and an output** (`edenLayered_of_ex` at H(0)): `layeredIRWith` on the
H(0) sizes and fronts, a fill meeting `FillLawAt N`, the descent `descentBody` and an output meeting `OutLawH`
satisfies `LayeredEdenLawH`. -/
theorem layeredEdenLawH_of (N : ℕ) (fill out : XIR) (hfill : FillLawAt N fill) (hout : OutLawH out) :
    LayeredEdenLawH (layeredIRWith ⟨layoutH.packed, layoutH.fallbackBytes, compactFrontH, fallbackFrontH, fill, out⟩
      descentBody) := by
  intro Φ hPF hw SGood TGood vk c π raw L x h ex input is dom noBad good
  let d : XData := ⟨layoutH.packed, layoutH.fallbackBytes, compactFrontH, fallbackFrontH, fill, out⟩
  obtain ⟨hp, hq, ht⟩ := dom
  have hp64 : π.size < 2^64 := by simp only [outCap] at hp; omega
  let inp := extractorInput c π L
  let I := inp.toArray
  let initial := initSt (mem6+mpwX*inp.length)
  let parsed := semXIR I (parseIR layoutH.packed) initial
  let selected := semXIR I (checkSizeRangeAt layoutH.packed layoutH.fallbackBytes) parsed
  have inv0 : Inv initial.M := inv_initSt (Nat.le_add_right_of_le (show regs ≤ mem6 by decide))
  have inv1 : Inv parsed.M :=
    inv_sem I (wf_extIRWith (pz := layoutH.packed) (dec := .blk []) (by simp [WF])).1 inv0
  have inv2 : Inv selected.M := inv_sem I wf_checkSizeRangeH inv1
  have noOutput : selected.o = #[] := by
    rw [show selected.o = parsed.o from (checkSizeRangeH_sem I parsed inv1).2.2.2.2]
    exact (parse_o ..).trans (initSt_o _)
  have room : bX6+L.length+L.length ≤ selected.M.size := by
    simp only [selected, parsed, size_sem]
    exact initializer_roomH c π L
  have ⟨choice, sized, hpos⟩ := dispatchSizesRangeH c π L initial inv0 hp64
  have kind := parser_flagSAt layoutH.packed c π L is initial inv0
  have fr := frontOfRawH input c L selected hq ht (notStateHit_of_notBad6 noBad)
    (Lvm.FS.Scheme.nodup_logical_of_not_bad noBad) inv2 room choice hpos
  let front := semXIR I (.ite rIsSz compactFrontH fallbackFrontH) selected
  have mem6_le : mem6 ≤ bX6+L.length+L.length := by
    change 34359738368 ≤ 34359738368 + L.length + L.length
    omega
  have roomF : mem6 ≤ front.M.size := by
    change mem6 ≤ (semXIR I _ selected).M.size
    rw [size_sem]
    exact mem6_le.trans room
  have fl := hfill hPF (qlen_whirAtH hw) (π := π) ex (rawOfAtH_size input) front fr.1 (fr.2.1.trans noOutput)
    fr.2.2 ((show 67108864 ≤ mem6 by decide).trans roomF)
  let filled := semXIR I fill front
  have hsz : 2^35 ≤ filled.M.size := by
    change mem6 ≤ (semXIR I fill front).M.size
    rw [size_sem]
    exact roomF
  have descended := descend_from_filledH good I N filled fl.1 fl.2.1 fl.2.2.2.1 fl.2.2.2.2.1 fl.2.2.2.2.2 hsz
  have hHeader := headerTape30_transfer c L input (hdrTape6H c raw L x h ex)
  have eval := sem_layeredWith_selected I initial d descentBody kind (sized.mpr (rawOfAtH_sizes input))
  exact (congrArg (fun v : St => decodeWit v.o.toList) eval).trans (hout I _ c x h descended hHeader)

end Multiproof.SmallCaps
