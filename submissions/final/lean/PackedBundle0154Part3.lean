import PackedBundle0154
import PackedBundle0134
import MultiproofStrides
import PackedBundle0137Part1

section ScopeProjectedLinkBits



set_option autoImplicit false

namespace Multiproof.Plan

open Lvm Lvm.Loop Lvm.Bits Lvm.BitsTab Lvm6.Q

/-- The projected fourth word of each Merkle predecessor has a dedicated
committed cell. A range based on the opening's entry index keeps the
three rectangles disjoint. -/
def projectionBase (lay : Layout6) (o : Open6Q) : Nat :=
  lay.sb + 2^19 + 2^12 + o.i0

def projectionCell (lay : Layout6) (o : Open6Q) (row layer : Nat) : Nat :=
  projectionBase lay o + layer * o.t + row

def pathParentLane (P : List PE6) (lay : Layout6) (o : Open6Q) (row level lane : Nat) : Nat :=
  if lane = 3 then projectionCell lay o row level
  else entryAnswer (lay.sb + eLane6 P o.i0) o row level + lane

def projectionInput (P : List PE6) (lay : Layout6) (o : Open6Q) (x : Nat) : Nat :=
  entryAnswer (lay.sb + eLane6 P o.i0) o (x % o.t) (x / o.t) + 3

/-- Bits `trimShift..63` of the previous answer remain at their original lane offsets (`28..63` at `2^96`, `0..63` at `2^120`). -/
def projectedWord (v : FK) : FK :=
  ⟨(BOut.fld Multiproof.TruncatedMerkle.trimShift (64 - Multiproof.TruncatedMerkle.trimShift)
    Multiproof.TruncatedMerkle.trimShift).word v.val⟩

def projectionSpec (P : List PE6) (lay : Layout6) (o : Open6Q) : BSpec :=
  ⟨Nat.log2 (o.t * o.path) + 1, o.t * o.path,
    [.fld Multiproof.TruncatedMerkle.trimShift (64 - Multiproof.TruncatedMerkle.trimShift)
      Multiproof.TruncatedMerkle.trimShift], true,
    projectionInput P lay o, fun _ x => projectionBase lay o + x,
    fun _ => (false, 0), 0, by intros; omega⟩

def ProjectedLinks (P : List PE6) (lay : Layout6) (os : List Open6Q) (M : Mem) : Prop :=
  ∀ o ∈ os, ∀ row < o.t, ∀ level < o.path,
    M.k (projectionCell lay o row level) =
      projectedWord (M.k (entryAnswer (lay.sb + eLane6 P o.i0) o row level + 3))

theorem projectionInput_index (P : List PE6) (lay : Layout6) (o : Open6Q) {row level : Nat} (hr : row < o.t) :
    projectionInput P lay o (level*o.t + row) =
      entryAnswer (lay.sb + eLane6 P o.i0) o row level + 3 := by
  have h : 0 < o.t := by omega
  simp [projectionInput, Nat.mul_comm level o.t, Nat.mul_add_div h, Nat.mul_add_mod, Nat.div_eq_of_lt hr, Nat.mod_eq_of_lt hr]

theorem projectedLinks_of_bits {P : List PE6} {lay : Layout6} {os : List Open6Q} {M : Mem}
    (h : ∀ o ∈ os, ∀ x < o.t * o.path,
      M.k ((projectionSpec P lay o).oc 0 x) =
        projectedWord (M.k ((projectionSpec P lay o).wc x))) :
    ProjectedLinks P lay os M := by
  intro o ho row hr level hl
  have bound : level*o.t+row < o.t*o.path := by
    have e := Nat.mul_le_mul_right o.t (show level+1 ≤ o.path by omega)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm o.path] at e
    omega
  have w := h o ho (level*o.t+row) bound
  change M.k (projectionBase lay o + (level*o.t+row)) =
    projectedWord (M.k (projectionInput P lay o (level*o.t+row))) at w
  simpa [projectionCell, Nat.add_assoc, projectionInput_index P lay o hr] using w

end Multiproof.Plan

end ScopeProjectedLinkBits

section ScopeMultiproofLoops



namespace Multiproof.Plan

open Lvm.Loop Lvm.Loop.Build Lvm.QLink Lvm6.Q

/-- The cap check and first node link use the row length stride on their leaf
operand. Every subsequent node and its predecessor are both in node layers. -/
def openingLoops (plan : List PE6) (lay : Layout6) (gate bits : Nat) (o : Open6Q) : BM Unit := do
  let base := lay.sb + eLane6 plan o.i0
  let firstNode := base + o.t * (5 + o.row / 8)
  let step := o.t * 13
  let cap := lay.sb + eLane6 plan o.ce + 1 + o.co / 8
  let _ ← seqAll ((pchunks o.t).map fun chunk => do
    let on := gate + 2 ^ lay.K - realCount o.t chunk.1 chunk.2
    let b := bits + o.h * chunk.1
    let leaf := base + (5 + o.row / 8) * chunk.1
    let first := firstNode + 13 * chunk.1
    capLoopStrided [chunk.2] leaf o.row
      (first + (o.path - 1) * step + 9) cap lay.sb lay.m [5 + o.row / 8] [13]
      (b + o.path) [o.h] (o.h - o.path) on [1]
    nodeLoopStrided [chunk.2] first (first + 1) (first + 5)
      (leaf + 1 + o.row / 8) (projectionCell lay o chunk.1 0)
      [13] [5 + o.row / 8] [1] b [o.h] on [1]
    let _ ← seqAll ((Lvm.Loop.Build.chunks (o.path - 1)).map fun layers => do
      let previous := first + layers.1 * step
      let curr := previous + step
      nodeLoopStrided [layers.2, chunk.2] curr (curr + 1) (curr + 5)
        (previous + 9) (projectionCell lay o chunk.1 (layers.1 + 1))
        [step, 13] [step, 13] [o.t, 1] (b + layers.1 + 1) [1, o.h] on [0, 1])
    pure ())
  pure ()

/-- The first stage checks the row query, the first node's parent link, and
the terminal digest against the committed cap. -/
theorem openingFirstFacts {plan : List PE6} {lay : Layout6} {gate bits : Nat} {o : Open6Q}
    {cx : Ctx} {M : Mem} {p : Ptr}
    (h : SegsHold cx M p (openingLoops plan lay gate bits o p).2)
    (hA : SegsAssert M p (openingLoops plan lay gate bits o p).2)
    (hpath : 1 ≤ o.path) (hheight : o.path < o.h)
    (hk : ∀ c ∈ pchunks o.t, c.2 ≤ lay.K)
    (hg : ∀ i < 2 ^ lay.K, M.k (gate + i) = 1)
    (hb : ∀ j < o.t, ∀ z < o.h,
      M.k (bits + o.h * j + z) = 0 ∨ M.k (bits + o.h * j + z) = 1)
    {N : Nat} (hinj : GInj N) (hn : cx.cells .K ≤ N)
    (hcap : lay.sb + eLane6 plan o.ce + 1 + o.co / 8 + 4 * 2 ^ (o.h - o.path) ≤ N)
    {j : Nat} (hj : j < o.t) :
    let base := lay.sb + eLane6 plan o.i0
    let leaf := entryStart base o j 0
    let first := entryStart base o j 1
    let top := entryAnswer base o j o.path
    let cap := lay.sb + eLane6 plan o.ce + 1 + o.co / 8
    M.k leaf = kOf o.row ∧
    (∀ l < 4, M.k (top + l) =
      M.k (cap + 4 * bitSum M (bits + o.h * j + o.path) [] [] (o.h - o.path) + l)) ∧
    M.k first = kOf 64 ∧
    (∀ l < 4, M.k (pathParentLane plan lay o j 0 l) =
      if M.k (bits + o.h * j) = 1 then M.k (first + 5 + l) else M.k (first + 1 + l)) := by
  obtain ⟨c, hc, hc1, hc2, hc3⟩ := pchunks_cover hj
  simp only [openingLoops] at h hA
  rw [hold_bind] at h
  rw [assert_bind] at hA
  obtain ⟨q, hq, hqA⟩ := seqAll_both _ _ h.1 hA.1 _ (List.mem_map_of_mem hc)
  rw [hold_bind] at hq
  rw [assert_bind] at hqA
  have d : j - c.1 < 2 ^ [c.2].sum := by simpa using hc3
  have unify := unflat_one' d
  have hGate : M.k (gate + 2 ^ lay.K - realCount o.t c.1 c.2 + (j - c.1)) = 1 := by
    have hsize := realCount_le o.t c.1 c.2
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (hk c hc)
    rw [show gate + 2 ^ lay.K - realCount o.t c.1 c.2 + (j - c.1) =
      gate + (2 ^ lay.K - realCount o.t c.1 c.2 + (j - c.1)) by omega]
    exact hg _ (by omega)
  have rows (stride : Nat) : stride * c.1 + stride * (j - c.1) = stride * j := by
    rw [← Nat.mul_add, Nat.add_sub_of_le hc1]
  have hTop := capLoop_specStrided hq.1 hqA.1 d (by omega)
    (by simpa [unify, Lvm.Loop.dot] using hGate)
    (fun y hy => by
      rw [unify]
      simp only [Lvm.Loop.dot, Nat.add_zero]
      convert hb j hj (o.path + y) (by omega) using 3 <;> have := rows o.h <;> omega)
    hinj hn hcap
  have hNodes := hq.2
  have hNodesA := hqA.2
  rw [hold_bind] at hNodes
  rw [assert_bind] at hNodesA
  have hFirst := nodeLoop_specStrided hNodes.1 hNodesA.1 d
    (by simpa [unify, Lvm.Loop.dot] using hGate)
    (by
      rw [unify]
      simp only [Lvm.Loop.dot, Nat.add_zero]
      have e := rows o.h
      simpa [show bits + o.h * c.1 + o.h * (j - c.1) = bits + o.h * j by omega] using hb j hj 0 (by omega))
  simp only [unify, Lvm.Loop.dot, Nat.add_zero] at hTop hFirst
  have hN := rows 13
  have hR := rows (5 + o.row / 8)
  have hB := rows o.h
  dsimp only
  have etop := prevAnswer_later (lay.sb + eLane6 plan o.i0) o j (o.path - 1)
  rw [Nat.sub_add_cancel hpath] at etop
  rw [etop]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [entryStart, Geometry.layerWord_leaf]
    have hr := hTop.1
    rw [show (5 + o.row / 8) * j = j * (5 + o.row / 8) by ring] at hR
    exact (show M.k (lay.sb + eLane6 plan o.i0 + j * (5 + o.row / 8)) = kOf o.row by
      convert hr using 2 <;> omega)
  · intro l hl
    have htop := hTop.2 l hl
    have hbits := bitSum_congr M
      (bits + o.h * c.1 + o.path) (bits + o.h * j + o.path) [o.h] [] [j - c.1] []
      (o.h - o.path) (fun y _ => by simp only [Lvm.Loop.dot]; omega)
    rw [hbits] at htop
    convert htop using 2 <;> nlinarith only [hN]
  · rw [entryStart, show (1 : Nat) = 0 + 1 by rfl, Geometry.layerWord_node]
    simp only [Nat.zero_mul, Nat.add_zero]
    convert hFirst.1 using 2 <;> nlinarith only [hN]
  · intro l hl
    rw [entryStart, show (1 : Nat) = 0 + 1 by rfl, Geometry.layerWord_node]
    have hr := hFirst.2 l hl
    have eb : bits + o.h * c.1 + o.h * (j - c.1) = bits + o.h * j := by omega
    rw [eb] at hr
    simp only [Nat.zero_mul, Nat.add_zero] at hr ⊢
    have ef : lay.sb + eLane6 plan o.i0 + o.t * (5 + o.row / 8) + 13 * c.1 + 13 * (j - c.1) =
        lay.sb + eLane6 plan o.i0 + (o.t * (5 + o.row / 8) + j * 13) := by
      rw [Nat.mul_comm j 13]; omega
    have ep : lay.sb + eLane6 plan o.i0 + (5 + o.row / 8) * c.1 + 1 + o.row / 8 + l +
        (5 + o.row / 8) * (j - c.1) =
        lay.sb + eLane6 plan o.i0 + j * (5 + o.row / 8) + 1 + o.row / 8 + l := by
      rw [Nat.mul_comm j (5 + o.row / 8)]; omega
    have swap (n : Nat) :
        lay.sb + eLane6 plan o.i0 + o.t * (5 + o.row / 8) + 13 * c.1 + n + l + 13 * (j - c.1) =
          lay.sb + eLane6 plan o.i0 + (o.t * (5 + o.row / 8) + j * 13) + n + l := by
      have ee := congrArg (· + n + l) ef
      omega
    by_cases projected : l = 3
    · simp only [priorBase, priorStride, pathParentLane, projected, ite_true, projectionCell,
        Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.one_mul, Lvm.Loop.dot] at hr ⊢
      simp only [projected] at swap
      rw [show projectionBase lay o + c.1 + (j-c.1) = projectionBase lay o + j by omega] at hr
      rw [swap 5, swap 1] at hr
      exact hr
    · simp only [priorBase, priorStride, pathParentLane, projected, ite_false,
        Lvm.Loop.dot, Nat.add_zero, Nat.zero_add] at hr ⊢
      rw [prevAnswer_first]
      rw [ep] at hr
      rw [swap 5, swap 1] at hr
      exact hr

end Multiproof.Plan

end ScopeMultiproofLoops

section ScopeMultiproofLater


namespace Multiproof.Plan

open Lvm.Loop Lvm.Loop.Build Lvm.QLink Lvm6.Q

theorem openingLaterFacts {plan : List PE6} {lay : Layout6} {gate bits : Nat} {o : Open6Q}
    {cx : Ctx} {M : Mem} {p : Ptr}
    (h : SegsHold cx M p (openingLoops plan lay gate bits o p).2)
    (hA : SegsAssert M p (openingLoops plan lay gate bits o p).2)
    (hheight : o.path < o.h)
    (hk : ∀ c ∈ pchunks o.t, c.2 ≤ lay.K)
    (hg : ∀ i < 2 ^ lay.K, M.k (gate + i) = 1)
    (hb : ∀ j < o.t, ∀ z < o.h,
      M.k (bits + o.h * j + z) = 0 ∨ M.k (bits + o.h * j + z) = 1)
    {j layer : Nat} (hj : j < o.t) (hlayer : layer + 1 < o.path) :
    let base := lay.sb + eLane6 plan o.i0
    let curr := entryStart base o j (layer + 1 + 1)
    let previous := entryAnswer base o j (layer + 1)
    M.k curr = kOf 64 ∧
      ∀ l < 4, M.k (pathParentLane plan lay o j (layer + 1) l) =
        if M.k (bits + o.h * j + (layer + 1)) = 1
        then M.k (curr + 5 + l) else M.k (curr + 1 + l) := by
  obtain ⟨c, hc, hc1, hc2, hc3⟩ := pchunks_cover hj
  obtain ⟨d, hd, hd1, hd2⟩ := chunks_cover (n := o.path - 1) (k := layer) (by omega)
  simp only [openingLoops] at h hA
  rw [hold_bind] at h
  rw [assert_bind] at hA
  obtain ⟨q, hq, hqA⟩ := seqAll_both _ _ h.1 hA.1 _ (List.mem_map_of_mem hc)
  rw [hold_bind] at hq
  rw [assert_bind] at hqA
  have hq2 := hq.2
  have hq2A := hqA.2
  rw [hold_bind] at hq2
  rw [assert_bind] at hq2A
  have hq3 := hq2.2
  have hq3A := hq2A.2
  rw [hold_bind] at hq3
  rw [assert_bind] at hq3A
  obtain ⟨r, hr, hrA⟩ := seqAll_both _ _ hq3.1 hq3A.1 _ (List.mem_map_of_mem hd)
  have pow := Nat.pow_le_pow_right (by decide : 0 < 2) (hk c hc)
  have dlt : layer - d.1 < 2 ^ d.2 := by omega
  have jf : layer - d.1 + 2 ^ d.2 * (j - c.1) < 2 ^ [d.2, c.2].sum := by
    simp only [List.sum_cons, List.sum_nil, Nat.add_zero, Nat.pow_add]
    have e := Nat.mul_le_mul_left (2 ^ d.2) (show j - c.1 + 1 ≤ 2 ^ c.2 by omega)
    rw [Nat.mul_add, Nat.mul_one] at e
    omega
  have flatten := unflat_two' (dc := d.2) (dx := c.2) (c := layer - d.1) (y := j - c.1) dlt hc3
  have hGate : M.k (gate + 2 ^ lay.K - realCount o.t c.1 c.2 + (j - c.1)) = 1 := by
    have hsize := realCount_le o.t c.1 c.2
    rw [show gate + 2 ^ lay.K - realCount o.t c.1 c.2 + (j - c.1) =
      gate + (2 ^ lay.K - realCount o.t c.1 c.2 + (j - c.1)) by omega]
    exact hg _ (by omega)
  have rows (stride : Nat) : stride * c.1 + stride * (j - c.1) = stride * j := by
    rw [← Nat.mul_add, Nat.add_sub_of_le hc1]
  have layers (stride : Nat) : stride * d.1 + stride * (layer - d.1) = stride * layer := by
    rw [← Nat.mul_add, Nat.add_sub_of_le hd1]
  have bitAddr : bits + o.h * c.1 + d.1 + 1 + (layer - d.1 + o.h * (j - c.1)) =
    bits + o.h * j + (layer + 1) := by have := rows o.h; omega
  have hNode := nodeLoop_specStrided hr hrA jf
    (by simpa [flatten, Lvm.Loop.dot] using hGate)
    (by
      rw [flatten]
      simp only [Lvm.Loop.dot, Nat.add_zero, Nat.one_mul]
      rw [bitAddr]
      exact hb j hj (layer + 1) (by omega))
  simp only [flatten, Lvm.Loop.dot, Nat.add_zero] at hNode
  dsimp only
  have rowAddresses := rows 13
  have levelAddresses := layers (o.t * 13)
  simp only [entryStart, Geometry.layerWord_node, prevAnswer_later]
  refine ⟨?_, ?_⟩
  · convert hNode.1 using 2 <;> nlinarith only [rowAddresses, levelAddresses]
  · intro l hl
    have result := hNode.2 l hl
    simp only [Nat.one_mul] at result
    rw [bitAddr] at result
    have swap (n : Nat) :
        lay.sb + eLane6 plan o.i0 + o.t * (5 + o.row / 8) + 13 * c.1 + d.1 * (o.t * 13) + o.t * 13 + n + l +
          (o.t * 13 * (layer - d.1) + 13 * (j - c.1)) =
        lay.sb + eLane6 plan o.i0 + (o.t * (5 + o.row / 8) + (layer + 1) * o.t * 13 + j * 13) + n + l := by
      nlinarith only [rowAddresses, levelAddresses]
    rw [swap 5, swap 1] at result
    by_cases projected : l = 3
    · simp only [priorBase, priorStride, pathParentLane, projected, ite_true, projectionCell,
        Nat.one_mul, Lvm.Loop.dot, Nat.add_zero] at result ⊢
      have offsets := layers o.t
      convert result using 2 <;> nlinarith only [rowAddresses, levelAddresses, offsets]
    · simp only [priorBase, priorStride, pathParentLane, projected, ite_false, prevAnswer_later,
        Lvm.Loop.dot, Nat.add_zero] at result ⊢
      convert result using 2 <;> nlinarith only [rowAddresses, levelAddresses]

end Multiproof.Plan

end ScopeMultiproofLater

section ScopeMultiproofCircuitLink



set_option autoImplicit false

namespace Multiproof.Plan

open RecursionFast Lvm Lvm.Replay Lvm.QLink Lvm.Loop Lvm.Loop.Build Lvm6.Q Multiproof.TruncatedMerkle

def projectField (l : Nat) (w : FK) : FK :=
  if l = 3 then projectedWord w else w

theorem projectedWord_bits (w : Word) :
    (projectedWord ⟨UInt64.ofBitVec w⟩).val.toBitVec = wordLabel w := by
  unfold projectedWord wordLabel trimShift
  split_ifs with h96
  · change (((UInt64.ofBitVec w >>> 28) <<< 28) >>> 0).toBitVec = (w >>> 28) <<< 28
    rw [UInt64.shiftRight_zero]
    simp only [UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight]
    change (w >>> ((28 : Word) % 64)) <<< ((28 : Word) % 64) = (w >>> 28) <<< 28
    rw [show (28 : Word) % 64 = 28 by decide]
    rfl
  · change (((UInt64.ofBitVec w >>> 0) <<< 0) >>> 0).toBitVec = (w >>> 0) <<< 0
    simp

theorem projectField_lane (ws : List Word) (l a b : Nat)
    (h : laneK ws a = projectField l (laneK ws b)) :
    lw ws a = projectNat l (lw ws b) := by
  have value := congrArg (fun f : FK => f.val.toBitVec) h
  change ws.getD a 0 = _ at value
  have result : (projectField l (laneK ws b)).val.toBitVec = projectLane l (ws.getD b 0) := by
    by_cases last : l = 3
    · simpa only [projectField,projectLane,ite_eq_left last,laneK] using
        projectedWord_bits (ws.getD b 0)
    · simp [projectField,projectLane,last,laneK]
  rw [result] at value
  simpa only [lw, projectLane_toNat] using congrArg BitVec.toNat value

def openingKind (o : Open6Q) (row slot : Nat) : PE6 :=
  if slot = 0 then ⟨.leaf, o.row⟩
  else ⟨.node (o.pd0 + row / o.per) (row % o.per * o.h) o.h (slot - 1)
    (if slot = o.path then some (o.ce, o.co, o.path) else none), 64⟩

/-- Physical offsets of opening entries and their predecessor answers. -/
def OpeningSites (P : List PE6) (os : List Open6Q) (parent : Nat → Nat) : Prop :=
  ∀ i < P.length, (P.getD i default).k.isOpen = true →
    ∃ k o row slot, k < os.length ∧ os.getD k default = o ∧ row < o.t ∧ slot ≤ o.path ∧ 1 ≤ i ∧
      P.getD i default = openingKind o row slot ∧
      eLane6 P i = entryStart (eLane6 P o.i0) o row slot ∧
      (slot ≠ 0 → parent i < i ∧
        ansLane6 P (parent i) = entryAnswer (eLane6 P o.i0) o row (slot - 1))

def linkProgram (P : List PE6) (os : List Open6Q) (lay : Layout6) : BM Unit := do
  let zo ← stepArr lay.K (kc lay.fg)
  qltLoop lay.aQ lay.qt lay.sb lay.m (kc lay.fg)
  let _ ← seqAll ((List.range os.length).map fun k =>
    openingLoops P lay zo (bitBase6 os lay k) (os.getD k default))
  seedChk P lay

theorem entryStart_addBase (base offset : Nat) (o : Open6Q) (row slot : Nat) :
    entryStart (base + offset) o row slot = base + entryStart offset o row slot := by
  simp [entryStart, Nat.add_assoc]

theorem entryAnswer_addBase (base offset : Nat) (o : Open6Q) (row slot : Nat) :
    entryAnswer (base + offset) o row slot = base + entryAnswer offset o row slot := by
  simp [entryAnswer, entryStart_addBase, Nat.add_assoc]

theorem entryAnswer_last (base : Nat) (o : Open6Q) (row : Nat) (h : o.path ≠ 0) :
    entryAnswer base o row o.path = entryStart base o row o.path + 9 := by
  simp [entryAnswer, h, Nat.add_assoc]

section
variable {P : List PE6} {os : List Open6Q} {lay : Layout6} {ws : List Word}
  {c : Ctx} {M : Mem} {parent : Nat → Nat}

theorem openingLaneFacts (hS : streamOkL6 P = true) (sites : OpeningSites P os parent)
    (hQ : QOk6 P os lay) (hin : QIn6 P os lay ws M) (hProj : ProjectedLinks P lay os M) (hws : 2 ^ lay.m ≤ ws.length)
    {N : Nat} (hinj : GInj N) (hN : c.cells .K ≤ N) (hNs : lay.sb + 2 ^ lay.m ≤ N)
    {gate : Nat} (hz : ∀ x < 2 ^ lay.K, M.k (gate + x) = 1)
    (programs : ∀ k, k < os.length → ∀ o, os.getD k default = o →
      ∃ q, SegsHold c M q (openingLoops P lay gate (bitBase6 os lay k) o q).2 ∧
        SegsAssert M q (openingLoops P lay gate (bitBase6 os lay k) o q).2)
    {i : Nat} (hi : i < P.length) (he : (P.getD i default).k.isOpen = true) :
    ∃ o row slot, P.getD i default = openingKind o row slot ∧
      lw ws (eLane6 P i) = (P.getD i default).len ∧
      (slot ≠ 0 → ∀ l < 4, lw ws ((if ansBit6 P ws (o.pd0 + row / o.per)
        (row % o.per * o.h + (slot - 1)) then eLane6 P i + 5 else eLane6 P i + 1) + l) =
        projectNat l (lw ws (ansLane6 P (parent i) + l))) ∧
      (slot = o.path → ∀ l < 4, lw ws (eLane6 P i + 9 + l) =
        lw ws (eLane6 P o.ce + 1 + o.co / 8 + 4 *
          posL6 P ws (o.pd0 + row / o.per) (row % o.per * o.h + o.path) (o.h - o.path) + l)) := by
  obtain ⟨k, o, row, slot, hk, hko, hr, hs, hi1, hkind, heLane, hprev⟩ := sites i hi he
  have ho : o ∈ os := by
    rw [← hko, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    exact List.getElem_mem hk
  obtain ⟨hp1, hph, hK, hcap, hrow⟩ := hQ.opens o ho
  obtain ⟨q, hq, hqA⟩ := programs k hk o hko
  have hbits : ∀ r < o.t, ∀ z < o.h, M.k (bitBase6 os lay k + o.h * r + z) =
      if ansBit6 P ws (o.pd0 + r / o.per) (r % o.per * o.h + z) then 1 else 0 := by
    intro r hrr z hz'
    have h := hin.bits k hk r (by rwa [hko]) z (by rwa [hko])
    rwa [hko] at h
  have hb : ∀ r < o.t, ∀ z < o.h, M.k (bitBase6 os lay k + o.h * r + z) = 0 ∨
      M.k (bitBase6 os lay k + o.h * r + z) = 1 := by
    intro r hrr z hz'
    rw [hbits r hrr z hz']
    split <;> simp
  have facts := openingFirstFacts hq hqA hp1 hph hK hz hb hinj hN (by omega) hr
  have hlane := lanes_in6 hS hi1 hi
  have hmax := hQ.hT
  have hwords : hashedLen6 P ≤ 8 * ws.length := by omega
  have LV : ∀ a v, a < 2 ^ lay.m → v < 2 ^ 64 → M.k (lay.sb + a) = kOf v → lw ws a = v :=
    fun a v ha hv e => lw_of_kOf hv (by rw [← hin.stream a ha, e])
  have LE : ∀ a b, a < 2 ^ lay.m → b < 2 ^ lay.m → M.k (lay.sb + a) = M.k (lay.sb + b) → lw ws a = lw ws b :=
    fun a b ha hb' e => lw_of_laneK (by rw [← hin.stream a ha, ← hin.stream b hb', e])
  have addr : entryStart (lay.sb + eLane6 P o.i0) o row slot = lay.sb + eLane6 P i := by
    rw [entryStart_addBase, ← heLane]
  have nodes : slot ≠ 0 → M.k (lay.sb + eLane6 P i) = kOf 64 ∧
      ∀ l < 4, projectField l (M.k (lay.sb + ansLane6 P (parent i) + l)) =
        if M.k (bitBase6 os lay k + o.h * row + (slot - 1)) = 1
        then M.k (lay.sb + eLane6 P i + 5 + l) else M.k (lay.sb + eLane6 P i + 1 + l) := by
    intro hn
    have prev : entryAnswer (lay.sb + eLane6 P o.i0) o row (slot - 1) =
        lay.sb + ansLane6 P (parent i) := by
      rw [entryAnswer_addBase, (hprev hn).2]
    have applyProjection (l : Nat) :
        M.k (pathParentLane P lay o row (slot-1) l) =
          projectField l (M.k (lay.sb + ansLane6 P (parent i) + l)) := by
      by_cases pos : l = 3
      · subst l
        simp only [pathParentLane, projectField, ite_eq_left (rfl : 3 = 3), ite_true]
        rw [hProj o ho row hr (slot-1) (by omega), prev]
      · simp only [pathParentLane, projectField, pos, ite_false, prev]
    rcases slot with _ | _ | u
    · contradiction
    · dsimp only at facts
      rw [addr] at facts
      exact ⟨facts.2.2.1, fun l hl => (applyProjection l).symm.trans (facts.2.2.2 l hl)⟩
    · have later := openingLaterFacts hq hqA hph hK hz hb hr (layer := u) (by omega)
      dsimp only at later
      rw [addr] at later
      refine ⟨later.1, fun l hl => ?_⟩
      have eq := applyProjection l
      rw [show u + 1 + 1 - 1 = u + 1 by omega] at eq
      exact eq.symm.trans (later.2 l hl)
  refine ⟨o, row, slot, hkind, ?_, ?_, ?_⟩
  · by_cases hs0 : slot = 0
    · subst slot
      rw [hkind, openingKind, if_pos rfl]
      have leaf := facts.1
      rw [addr] at leaf
      exact LV _ _ (by omega) hrow leaf
    · rw [hkind, openingKind, if_neg hs0]
      exact LV _ _ (by omega) (by change 64 < 2 ^ 64; decide) (nodes hs0).1
  · intro hn l hl
    have priorLt := (hprev hn).1
    have previousBound : ansLane6 P (parent i) + 4 < 2 ^ lay.m := by
      by_cases hz : parent i = 0
      · simp only [ansLane6, hz, ite_true]; omega
      · have hp := lanes_in6 hS (i := parent i) (by omega) (by omega)
        simp only [ansLane6, hz, ite_false]
        omega
    have result := (nodes hn).2 l hl
    have bit := hbits row hr (slot - 1) (by omega)
    rw [bit] at result
    have len64 : (P.getD i default).len = 64 := by rw [hkind, openingKind, if_neg hn]
    rw [len64] at hlane
    have lift (sourceLane : Nat) (limit : sourceLane + l < 2 ^ lay.m)
        (eq : projectField l (M.k (lay.sb + (ansLane6 P (parent i) + l))) =
          M.k (lay.sb + (sourceLane+l))) :
        lw ws (sourceLane+l) = projectNat l (lw ws (ansLane6 P (parent i)+l)) := by
      rw [hin.stream _ (by omega),hin.stream _ limit] at eq
      exact projectField_lane ws l _ _ eq.symm
    by_cases hbit : ansBit6 P ws (o.pd0 + row / o.per) (row % o.per * o.h + (slot - 1)) = true
    · simp only [hbit, ite_true, Nat.add_assoc] at result ⊢
      simpa only [Nat.add_assoc] using
        lift (eLane6 P i + 5) (by omega) (by simpa only [Nat.add_assoc] using result)
    · simp only [if_neg hbit] at result ⊢
      simp only [if_neg fk01, Nat.add_assoc] at result ⊢
      simpa only [Nat.add_assoc] using
        lift (eLane6 P i + 1) (by omega) (by simpa only [Nat.add_assoc] using result)
  · intro eq l hl
    have hpn : o.path ≠ 0 := by omega
    subst slot
    have top := facts.2.1 l hl
    rw [entryAnswer_last _ _ _ hpn, addr] at top
    have hbs : bitSum M (bitBase6 os lay k + o.h * row + o.path) [] [] (o.h - o.path) =
        posL6 P ws (o.pd0 + row / o.per) (row % o.per * o.h + o.path) (o.h - o.path) :=
      bitSum_posL6 fun z hz' => by
        simpa only [Nat.add_assoc] using hbits row hr (o.path + z) (by omega)
    rw [hbs] at top
    have hpl := posL6_lt P ws (o.pd0 + row / o.per) (row % o.per * o.h + o.path) (o.h - o.path)
    have len64 : (P.getD i default).len = 64 := by rw [hkind, openingKind, if_neg hpn]
    rw [len64] at hlane
    exact LE _ _ (by omega) (by omega) (by simpa only [Nat.add_assoc] using top)

theorem linkProgram_lanes (hS : streamOkL6 P = true) (hP2 : 2 ≤ P.length) (sites : OpeningSites P os parent)
    (hQ : QOk6 P os lay) (hin : QIn6 P os lay ws M) (hProj : ProjectedLinks P lay os M) (hws : 2 ^ lay.m ≤ ws.length)
    {N : Nat} (hinj : GInj N) (hN : c.cells .K ≤ N) (hNs : lay.sb + 2 ^ lay.m ≤ N) {pt : Ptr}
    (h : SegsHold c M pt (linkProgram P os lay pt).2) (hA : SegsAssert M pt (linkProgram P os lay pt).2) :
    LaneLinkMapped parent P (Lvm.QSig.digAt M.k lay.cp) ws ∧ PadOkB (wordsBytes ws) (hashedLen6 P) := by
  simp only [linkProgram] at h hA
  rw [hold_bind] at h; rw [assert_bind] at hA
  obtain ⟨hz1, -⟩ := stepArr_spec h.1
  have hz : ∀ x < 2 ^ lay.K, M.k (pt.k + x) = 1 := fun x hx => by rw [hz1 x hx, hin.flag]
  have h2 := h.2; have hA2 := hA.2
  rw [stepArr_apply] at h2 hA2
  rw [hold_bind] at h2; rw [assert_bind] at hA2
  have QE : ∀ a b v, (a, b, v) ∈ qltEntries6 P lay → M.k a = kOf v ∧ ∀ l < 4, M.k (a + 1 + l) = M.k (b + l) :=
    fun a b v he => qlt_entry6 hQ hin hinj hN hNs h2.1 hA2.1 he
  have QB : ∀ a b v, (a, b, v) ∈ qltEntries6 P lay → lay.sb ≤ a ∧ lay.sb ≤ b ∧ a + 5 ≤ lay.sb + 2 ^ lay.m ∧
      b + 4 ≤ lay.sb + 2 ^ lay.m ∧ v < 2 ^ 64 := fun a b v he => hQ.qbound _ he
  have h3 := h2.2; have hA3 := hA2.2
  rw [hold_bind] at h3; rw [assert_bind] at hA3
  have h4 := h3.2; have hA4 := hA3.2
  have hopk : ∀ k, k < os.length → ∀ o, os.getD k default = o →
      ∃ q, SegsHold c M q (openingLoops P lay pt.k (bitBase6 os lay k) o q).2 ∧
        SegsAssert M q (openingLoops P lay pt.k (bitBase6 os lay k) o q).2 := by
    intro k hk o hko
    obtain ⟨q, hq1, hq2⟩ := seqAll_both _ _ h3.1 hA3.1 _ (List.mem_map_of_mem (List.mem_range.mpr hk))
    subst hko
    exact ⟨q, hq1, hq2⟩
  -- stream lanes
  have hT := hQ.hT
  have hL8 : hashedLen6 P % 8 = 0 := hashedLen6_mod hS (by omega)
  have LE : ∀ a b, a < 2 ^ lay.m → b < 2 ^ lay.m → M.k (lay.sb + a) = M.k (lay.sb + b) → lw ws a = lw ws b :=
    fun a b ha hb e => lw_of_laneK (by rw [← hin.stream a ha, ← hin.stream b hb, e])
  have LV : ∀ a v, a < 2 ^ lay.m → v < 2 ^ 64 → M.k (lay.sb + a) = kOf v → lw ws a = v :=
    fun a v ha hv e => lw_of_kOf hv (by rw [← hin.stream a ha, e])
  -- FS entries are QLT entries
  have FSM : ∀ i, i < P.length → ∀ st g, (P.getD i default).k = .fs st g →
      (lay.sb + eLane6 P i, lay.sb + ansLane6 P st, (P.getD i default).len) ∈ qltEntries6 P lay := by
    intro i hi st g hk
    have hgi : P.getD i default = P[i] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rw [hgi] at hk ⊢
    apply List.mem_append_left; apply List.mem_append_right
    rw [List.mem_filterMap]
    exact ⟨(P[i], i), List.mem_zipIdx_iff_getElem?.mpr (by simp [List.getElem?_eq_getElem hi]),
      by simp only [hk]⟩
  have SDM : ∀ i, i < P.length → (P.getD i default).k = .seed →
      (lay.sb + eLane6 P i, lay.sb + ansLane6 P 0, (P.getD i default).len) ∈ qltEntries6 P lay := by
    intro i hi hk
    have hgi : P.getD i default = P[i] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rw [hgi] at hk ⊢
    apply List.mem_append_left; apply List.mem_append_right
    rw [List.mem_filterMap]
    exact ⟨(P[i], i), List.mem_zipIdx_iff_getElem?.mpr (by simp [List.getElem?_eq_getElem hi]),
      by simp only [hk]⟩
  have OE := fun (i : Nat) => @openingLaneFacts P os lay ws c M parent hS sites hQ hin hProj hws N hinj hN hNs pt.k hz hopk i
  -- the constant lanes
  have m0 : (lay.sb, lay.sb + 1, lane0C) ∈ qltEntries6 P lay :=
    List.mem_append_left _ (List.mem_append_left _ (by simp))
  have m1 : (lay.sb + 1, lay.sb + 2, lane1C6) ∈ qltEntries6 P lay :=
    List.mem_append_left _ (List.mem_append_left _ (by simp))
  -- the seed's statement words
  have SC : (P.getD 1 default).k = .seed → ∀ l < 4, M.k (lay.sb + eLane6 P 1 + 5 + l) = M.k (lay.cp + l) := by
    intro hk1 l hl
    have hs := h4; have hsA := hA4
    simp only [seedChk, if_pos hk1] at hs hsA
    rw [hold_bind] at hs; rw [assert_bind] at hsA
    obtain ⟨q, hq1, hq2⟩ := seqAll_both _ _ hs.1 hsA.1 _ (List.mem_map_of_mem (List.mem_range.mpr hl))
    exact assertEqKK_spec hq1 hq2 hin.flag
  refine ⟨⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨-, -, b3, -, b5⟩ := QB _ _ _ m0
    exact LV 0 _ (by omega) b5 (by simpa using (QE _ _ _ m0).1)
  · obtain ⟨-, -, b3, -, b5⟩ := QB _ _ _ m1
    exact LV 1 _ (by omega) b5 (QE _ _ _ m1).1
  · intro i h1 hi
    cases hk : (P.getD i default).k with
    | q0 =>
      have := streamOk6_entry hS hi
      simp only [entryOk6, hk] at this
      simp at this; omega
    | seed =>
      have hm := SDM i hi hk
      obtain ⟨-, -, b3, -, b5⟩ := QB _ _ _ hm
      exact LV _ _ (by omega) b5 (QE _ _ _ hm).1
    | fs st g =>
      have hm := FSM i hi st g hk
      obtain ⟨-, -, b3, -, b5⟩ := QB _ _ _ hm
      exact LV _ _ (by omega) b5 (QE _ _ _ hm).1
    | leaf =>
      obtain ⟨-, -, -, -, he, -⟩ := OE i hi (by rw [hk]; rfl); exact he
    | node pe h j lvl cap =>
      obtain ⟨-, -, -, -, he, -⟩ := OE i hi (by rw [hk]; rfl); exact he
  · intro i hi st g hk l hl
    have hm := FSM i hi st g hk
    obtain ⟨-, -, b3, b4, -⟩ := QB _ _ _ hm
    have e := (QE _ _ _ hm).2 l hl
    refine LE _ _ (by omega) (by omega) ?_
    rw [show lay.sb + (eLane6 P i + 1 + l) = lay.sb + eLane6 P i + 1 + l by omega,
      show lay.sb + (ansLane6 P st + l) = lay.sb + ansLane6 P st + l by omega]
    exact e
  · intro i hi hk
    have hm := SDM i hi hk
    obtain ⟨-, -, b3, b4, -⟩ := QB _ _ _ hm
    have hE := streamOk6_entry hS hi
    simp only [entryOk6, hk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hE
    obtain ⟨rfl, h64⟩ := hE
    refine ⟨fun l hl => ?_, ?_⟩
    · have e := (QE _ _ _ hm).2 l hl
      refine LE _ _ (by omega) (by omega) ?_
      rw [show lay.sb + (eLane6 P 1 + 1 + l) = lay.sb + eLane6 P 1 + 1 + l by omega,
        show lay.sb + (ansLane6 P 0 + l) = lay.sb + ansLane6 P 0 + l by omega]
      exact e
    · have hin1 := lanes_in6 hS le_rfl hi
      refine wordsBytes_digAt (by omega) fun l hl => ?_
      rw [← SC hk l hl, show lay.sb + eLane6 P 1 + 5 + l = lay.sb + (eLane6 P 1 + 5 + l) by omega]
      exact hin.stream _ (by omega)
  · intro i hi pe sh h lvl cap hk l hl
    obtain ⟨o, jj, y, hpe, -, hnode, -⟩ := OE i hi (by rw [hk]; rfl)
    rw [hpe, openingKind] at hk
    by_cases hy0 : y = 0
    · rw [if_pos hy0] at hk; cases hk
    · rw [if_neg hy0] at hk
      simp only [EK6.node.injEq] at hk
      obtain ⟨rfl, rfl, rfl, rfl, -⟩ := hk
      exact hnode hy0 l hl
  · intro i hi pe sh h lvl ce co path hk l hl
    obtain ⟨o, jj, y, hpe, -, -, hcap⟩ := OE i hi (by rw [hk]; rfl)
    rw [hpe, openingKind] at hk
    by_cases hy0 : y = 0
    · rw [if_pos hy0] at hk; cases hk
    · rw [if_neg hy0] at hk
      simp only [EK6.node.injEq] at hk
      obtain ⟨rfl, rfl, rfl, rfl, hc⟩ := hk
      by_cases hyp : y = o.path
      · rw [if_pos hyp] at hc
        simp only [Option.some.injEq, Prod.mk.injEq] at hc
        obtain ⟨rfl, rfl, rfl⟩ := hc
        exact hcap hyp l hl
      · rw [if_neg hyp] at hc; cases hc
  · -- the padding
    intro q hq1 hq2
    have hk : q / 8 - hashedLen6 P / 8 < 17 * nBlk (hashedLen6 P) - hashedLen6 P / 8 := by (clear * - hL8 hq1 hq2; omega)
    have hm : (lay.sb + q / 8, lay.sb + q / 8 + 1, padLane (hashedLen6 P) (q / 8)) ∈ qltEntries6 P lay := by
      apply List.mem_append_right
      rw [List.mem_map]
      exact ⟨q / 8 - hashedLen6 P / 8, List.mem_range.mpr hk, by
        simp only [show hashedLen6 P / 8 + (q / 8 - hashedLen6 P / 8) = q / 8 by (clear * - hL8 hq1; omega)]⟩
    obtain ⟨-, -, b3, -, b5⟩ := QB _ _ _ hm
    have hv := LV _ _ (by (clear * - b3; omega)) b5 (QE _ _ _ hm).1
    have hb := byte_of_lane ws (q / 8) (q % 8) (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - q; omega)))
    rw [show 8 * (q / 8) + q % 8 = q by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - q; omega)), hv, padLane_byte _ _ _ (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - q; omega))),
      show 8 * (q / 8) + q % 8 = q by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - q; omega))] at hb
    exact hb

end
end Multiproof.Plan

end ScopeMultiproofCircuitLink
