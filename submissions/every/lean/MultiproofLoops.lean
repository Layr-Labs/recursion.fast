import MultiproofStrides
import ProjectedLinkBits

namespace Multiproof.Plan

open Lvm.Loop Lvm.Loop.Build Lvm.QLink Lvm6.Q

/-- At 256-bit labels the fourth lane of a parent is read like the other three: `priorBase` at
`projected = P + 3` is `P + l` on every lane, and `priorStride` with equal strides is that stride. -/
theorem priorBase_full (P l : Nat) : priorBase P (P + 3) l = P + l := by
  unfold priorBase; split <;> omega

theorem priorStride_full (s : List Nat) (l : Nat) : priorStride s s l = s := by
  unfold priorStride; split <;> rfl

/-- The cap check and first node link use the row length stride on their leaf
operand. Every subsequent node and its predecessor are both in node layers. All four lanes of the
parent answer are compared in full (256-bit labels). -/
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
      (leaf + 1 + o.row / 8) (leaf + 1 + o.row / 8 + 3)
      [13] [5 + o.row / 8] [5 + o.row / 8] b [o.h] on [1]
    let _ ← seqAll ((Lvm.Loop.Build.chunks (o.path - 1)).map fun layers => do
      let previous := first + layers.1 * step
      let curr := previous + step
      nodeLoopStrided [layers.2, chunk.2] curr (curr + 1) (curr + 5)
        (previous + 9) (previous + 9 + 3)
        [step, 13] [step, 13] [step, 13] (b + layers.1 + 1) [1, o.h] on [0, 1])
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
    simp only [priorBase_full, priorStride_full, pathParentLane,
      Lvm.Loop.dot, Nat.add_zero, Nat.zero_add] at hr ⊢
    rw [prevAnswer_first]
    rw [ep] at hr
    rw [swap 5, swap 1] at hr
    exact hr

end Multiproof.Plan
