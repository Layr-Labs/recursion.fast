import FourCheckpointSponge
import SixCheckpointClaims

set_option autoImplicit false

namespace Lvm6.KBB.Four

open LeanVM.Parameters LeanVM.Protocol.Verifier Lvm.E2V Lvm6.SPB Lvm6.K Lvm6.FrobK Finset

/-- Boolean coordinates selecting one of the five columns and five rows. -/
def laneXY (l : ℕ) : List E2 := bitsF (l%5) 3 ++ bitsF (l/5) 3

theorem lane_selected {l j : ℕ} (hl : l < 25) (hj : j < 25) :
    lwB (laneXY l) j = if j = l then 1 else 0 := by
  have h : (bitsF (l%5) 3 : List E2).length = 3 := bitsF_length ..
  unfold laneXY lwB
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  simp only [List.drop_append, h, List.drop_eq_nil_of_le h.le, Nat.sub_self,
    List.drop_zero, List.nil_append]
  rw [eqAtF_bitsF_lt (m := 3) (by omega) (by omega), eqAtF_bitsF_lt (m := 3) (by omega) (by omega)]
  split_ifs <;> first | omega | simp_all

theorem lane_select_sum {l : ℕ} (hl : l < 25) (v : ℕ → E2) :
    ∑ j ∈ range 25, lwB (laneXY l) j * v j = v l := by
  rw [sum_eq_single l]
  · simp [lane_selected hl hl]
  · intro j hj hne
    rw [lane_selected hl (mem_range.mp hj), if_neg hne, zero_mul]
  · exact fun h ↦ False.elim (h (mem_range.mpr hl))

/-- Each column is either a stored checkpoint or a possibly virtual output. -/
def endWord (q : Stack) (s l : ℕ) : ℕ → LeanVM.Parameters.K :=
  if s = 4 then yOfB q l else fun x ↦ q (x + 8192 * (25*s+l))

def laneWeight (r : List E2) (s l : ℕ) : List E2 → E2 :=
  if s = 4 then Six.outputWeight r (List.replicate 3 0 ++ laneXY l)
  else wLaneB (laneXY l) r (25*s)

theorem laneWeight_dot (r : List E2) (hr : r.length = 13) {s l : ℕ}
    (hs : s < 5) (hl : l < 25) (q : Stack) :
    dotM 22 (laneWeight r s l) q = stepMleK 13 r (endWord q s l) := by
  change dotS _ q = _
  unfold laneWeight
  by_cases h : s = 4
  · rw [if_pos h, Six.outputWeight_value _ _ hr]
    simp only [List.drop_append, List.length_replicate, List.drop_replicate, Nat.sub_self,
      List.replicate_zero, List.drop_zero, List.nil_append, lane_select_sum hl, endWord, h, ↓reduceIte]
  · rw [if_neg h, dotS_wLaneB _ _ _ hr (by omega), lane_select_sum hl]
    rw [endWord, if_neg h]
    rfl

/-- One lane's word at a conjugate row point is its Frobenius slice functional. -/
theorem lane_slices (r : List E2) (hr : r.length = 13) (w : ℕ → E2)
    {s l : ℕ} (hs : s < 5) (hl : l < 25) (q : Stack) :
    ∑ k ∈ range 64, invFrobE2 k (ups w k * dotM 22 (laneWeight (r.map (frobE2 k)) s l) q) =
      ∑ z ∈ range 64, w z * ∑ x ∈ range 8192, eqAtF r x * bitE (endWord q s l x) z := by
  let f := endWord q s l
  have eqpoint (p : List E2) (hp : p.length = 13) (i : ℕ) : eqPt p (boolPt 13 i) = eqAtF p i := by
    simpa only [hp] using eqPt_boolPt p i
  have at_row (k : ℕ) : dotM 13 ((sliceB r w 0).C k) f =
      ups w k * dotM 22 (laneWeight (r.map (frobE2 k)) s l) q := by
    have hm : (r.map (frobE2 k)).length = 13 := by simp [hr]
    rw [laneWeight_dot _ hm hs hl]
    unfold sliceB dotM
    simp only [eqpoint _ hm, stepMleK, kF, mul_sum, mul_assoc, f]
    exact Fin.sum_univ_eq_sum_range (fun i ↦ ups w k *
      (eqAtF (r.map (frobE2 k)) i * kF (endWord q s l i))) _
  have e := sliceB_sumOn 13 r w 0 f
  change ∑ k ∈ range 64, invFrobE2 k (dotM 13 ((sliceB r w 0).C k) f) = _ at e
  simp only [at_row, eqpoint _ hr] at e
  rw [e]
  refine sum_congr rfl fun z _ ↦ congrArg (w z * ·) ?_
  exact Fin.sum_univ_eq_sum_range (fun i ↦ eqAtF r i * bitE (f i) z) _

/-- The third segment bit repeats the first four checkpoints. -/
theorem sum_four (p : List E2) (hp : p.length = 3) (v : ℕ → E2) :
    ∑ i ∈ range 8, eqAtF p i * v (i%4) =
      ∑ m ∈ range 4, eqAtF (p.take 2) m * v m := by
  let a := p.take 2
  let b := p.drop 2
  have ha : a.length = 2 := by simp [a,hp]
  have hb : b.length = 1 := by simp [b,hp]
  have split := col_splitF (s := b) ha (fun i ↦ v (i%4))
  rw [hb, show a ++ b = p from List.take_append_drop .., show (2:ℕ)^(2+1) = 8 from rfl] at split
  rw [split]
  have hn : ∀ n, ∑ x ∈ range 4, eqAtF a x * v ((x+4*n)%4) = ∑ x ∈ range 4, eqAtF a x * v x := by
    intro n
    exact sum_congr rfl fun x hx ↦ by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (mem_range.mp hx)]
  simp only [show (2:ℕ)^2 = 4 from rfl, hn, ← sum_mul]
  have one := sum_eqAtF b
  rw [hb] at one
  rw [one,one_mul]

/-- Row MLEs of the forward or successor state at a common segment point. -/
theorem endpoint_col (p : List E2) (hp : p.length = 16) (g : ℕ → ℕ → E2) :
    (∑ u ∈ range (2^16), eqAtF p u * g ((u/8192)%4) (u%8192)) =
      ∑ m ∈ range 4, eqAtF ((p.drop 13).take 2) m *
        ∑ x ∈ range 8192, eqAtF (p.take 13) x * g m x := by
  have hr : (p.take 13).length = 13 := by simp [hp]
  have hs : (p.drop 13).length = 3 := by simp [hp]
  have split := col_splitF (s := p.drop 13) hr (fun u ↦ g ((u/8192)%4) (u%8192))
  rw [hs,List.take_append_drop] at split
  rw [split, ← sum_four _ hs]
  apply sum_congr rfl
  intro m _
  apply congrArg (_ * ·)
  apply sum_congr rfl
  intro x hx
  have hx' : x < 8192 := mem_range.mp hx
  simp only [show (2:ℕ)^13 = 8192 from rfl, Nat.add_mul_div_left _ _ (by decide : 0 < 8192),
    Nat.div_eq_of_lt hx', zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx']

open LeanVM.Protocol.KeccakGkr

theorem checkpoint_bit (q : Stack) {s j : ℕ} (hs : s ≤ 4) (hj : j < 1600) (x : ℕ) :
    (bitF (sbit (checkpoint 13 q (yOfB q) s x) j) : E2) =
      bitE (endWord q s (j/64) x) (j%64) := by
  have hl : j/64 < 25 := by omega
  rw [bitE_eq, sbit, checkpoint, endWord]
  by_cases h : s < 4
  · rw [if_pos h, if_neg (by omega : s ≠ 4), lane_inState _ _ _ _ hl]
    rfl
  · rw [if_neg h, if_pos (by omega : s = 4), lane_eq _ hl, Vector.getElem_ofFn]
    rfl

/-- Weight of one bit contributed by the start or the successor of segment m. -/
def sideWeights (p w : List E2) (m l z : ℕ) : E2 :=
  eqAtF ((p.drop 13).take 2) m * w.getD (64*l+z) 0

def sideSlices (off : ℕ) (p w : List E2) (q : Stack) : E2 :=
  ∑ m ∈ range 4, ∑ l ∈ range 25, ∑ z ∈ range 64, sideWeights p w m l z *
    ∑ x ∈ range 8192, eqAtF (p.take 13) x * bitE (endWord q (m+off) l x) z

theorem side_endpoint (off : ℕ) (hoff : off ≤ 1) (p w : List E2) (hp : p.length = 16) (q : Stack) :
    weightedDirect (fun j ↦ w.getD j 0) (column 16
      (fun u j ↦ bitF (sbit (checkpoint 13 q (yOfB q) ((u/8192)%4+off) (u%8192)) j)) p) =
      sideSlices off p w q := by
  have col (j : ℕ) (hj : j < 1600) : column 16
        (fun u i ↦ bitF (sbit (checkpoint 13 q (yOfB q) ((u/8192)%4+off) (u%8192)) i)) p j =
      ∑ m ∈ range 4, eqAtF ((p.drop 13).take 2) m *
        ∑ x ∈ range 8192, eqAtF (p.take 13) x * bitE (endWord q (m+off) (j/64) x) (j%64) := by
    unfold column
    rw [endpoint_col p hp (fun m x ↦ bitF (sbit (checkpoint 13 q (yOfB q) (m+off) x) j))]
    exact sum_congr rfl fun m hm ↦ congrArg (_ * ·) (sum_congr rfl fun x _ ↦
      congrArg (_ * ·) (checkpoint_bit q (by have := mem_range.mp hm; omega) hj x))
  unfold weightedDirect sideSlices
  rw [sum_congr rfl (fun j hj ↦ congrArg (w.getD j 0 * ·) (col j (mem_range.mp hj)))]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro m _
  rw [show 1600 = 25*64 from rfl, sum_range_mulK]
  refine sum_congr rfl fun l _ ↦ sum_congr rfl fun z hz ↦ ?_
  have hz' := mem_range.mp hz
  simp only [sideWeights, show (64*l+z)/64 = l by omega, show (64*l+z)%64 = z by omega]
  ring

theorem cycle_endpoint (b : Boundary) (hp : b.point.length = 16) (q : Stack) :
    b.CycleHolds true 0 q ↔ b.value = sideSlices 0 b.point b.weights.forward q +
      sideSlices 1 b.point b.weights.backward q := by
  rw [← side_endpoint 0 (by decide) _ _ hp q, ← side_endpoint 1 (by decide) _ _ hp q]
  have f : bitsOf (stateBits q 0) = fun u j ↦
      bitF (sbit (checkpoint 13 q (yOfB q) ((u/8192)%4) (u%8192)) j) := by
    funext u j
    rfl
  have a : bitsOf (fun u ↦ sbit (backEndpoint true q u)) = fun u j ↦
      bitF (sbit (checkpoint 13 q (yOfB q) ((u/8192)%4+1) (u%8192)) j) := by
    funext u j
    rfl
  simp only [Boundary.CycleHolds, f, a, Nat.add_zero]

/-- The extra message lookup never changes an input checkpoint, a stored
output lane, or a word in the next-row message stream. -/
theorem endWord_logical (q : Stack) {s l x : ℕ} (hs : s < 5) (hl : l < 25) (hx : x < 8192) :
    endWord (logicalStack q) s l x = endWord (Dup.dupS q) s l x := by
  have keep (a : ℕ) (ha : a<37*65536) (h : a < 2048*928 ∨ 2048*945 ≤ a) : logicalStack q a = Dup.dupS q a := by
    unfold logicalStack Function.comp childAddr messageSource
    rw [if_neg (by omega)]
    rw [if_neg (by omega)]
  have message : mOfB (logicalStack q) (x/4096) (x%4096+1) l =
      mOfB (Dup.dupS q) (x/4096) (x%4096+1) l := by
    unfold mOfB
    apply keep
    all_goals unfold streamSlotB; split <;> omega
  unfold endWord
  split_ifs with h
  · unfold yOfB
    rw [keep (x + 1 + 2^13*l) (by omega) (Or.inl (by omega)), keep (x+2^13*(200+l)) (by omega) (Or.inl (by omega)),message]
  · exact keep _ (by omega) (Or.inl (by omega))

theorem side_logical (off : ℕ) (hoff : off ≤ 1) (p w : List E2) (q : Stack) :
    sideSlices off p w (logicalStack q) = sideSlices off p w (Dup.dupS q) := by
  unfold sideSlices
  apply sum_congr rfl
  intro m hm
  have hmo : m+off < 5 := by have := mem_range.mp hm; omega
  apply sum_congr rfl
  intro l hl
  apply sum_congr rfl
  intro z _
  apply congrArg (sideWeights p w m l z * ·)
  apply sum_congr rfl
  intro x hx
  rw [endWord_logical q hmo (mem_range.mp hl) (mem_range.mp hx)]

noncomputable def sideConjugate (off : ℕ) (p w : List E2) (k : ℕ) (pt : List E2) : E2 :=
  ∑ m ∈ range 4, ∑ l ∈ range 25, ups (sideWeights p w m l) k *
    laneWeight ((p.take 13).map (frobE2 k)) (m+off) l pt

theorem sideConjugate_sum (off : ℕ) (hoff : off ≤ 1) (p w : List E2) (hp : p.length = 16) (q : Stack) :
    ∑ k ∈ range 64, invFrobE2 k (dotM 22 (sideConjugate off p w k) q) = sideSlices off p w q := by
  have hr : (p.take 13).length = 13 := by simp [hp]
  unfold sideConjugate sideSlices
  simp only [dotM_sum, dotM_smul, invFrobE2_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro m hm
  rw [sum_comm]
  exact sum_congr rfl fun l hl ↦ lane_slices _ hr _ (by have := mem_range.mp hm; omega) (mem_range.mp hl) q

noncomputable def endpointBundle (b : Boundary) : FrobB :=
  ⟨64,fun k pt ↦ sideConjugate 0 b.point b.weights.forward k pt +
    sideConjugate 1 b.point b.weights.backward k pt,b.value⟩

theorem endpointBundle_holds (b : Boundary) (hp : b.point.length = 16) (q : Stack) :
    (endpointBundle b).push.Holds 22 q ↔ b.CycleHolds true 0 (logicalStack q) := by
  rw [FrobB.push_holds, cycle_endpoint _ hp, side_logical 0 (by decide), side_logical 1 (by decide)]
  unfold FrobB.Holds endpointBundle
  dsimp only
  rw [sum_congr rfl (fun k _ ↦ congrArg (invFrobE2 k) (dotM_add ..))]
  simp only [invFrobE2_add,sum_add_distrib,sideConjugate_sum 0 (by decide) _ _ hp,
    sideConjugate_sum 1 (by decide) _ _ hp]
  exact eq_comm

private theorem storedLane_ma (xy p : List E2) (base μ : ℕ) : IsMA μ (wLaneB xy p base) :=
  isMA_finsetSum _ _ fun _ _ ↦ (isMA_eqPt _ _).smul _

private theorem outputLane_ma (r sl : List E2) (μ : ℕ) : IsMA μ (Six.outputWeight r sl) := by
  have hn : IsMA μ (wNextB r sl) := isMA_finsetSum _ _ fun _ _ ↦ (isMA_eqPt _ _).smul _
  have hm : IsMA μ (wMsgB r sl) := isMA_finsetSum _ _ fun _ _ ↦ (isMA_eqPt _ _).smul _
  have hst : IsMA μ (Six.storedWeight r sl) := by
    apply isMA_finsetSum
    intro t _
    exact ((storedLane_ma _ _ _ _).smul _).add ((storedLane_ma _ _ _ _).smul _)
  unfold Six.outputWeight
  exact (hst.add hn).add hm

theorem laneWeight_ma (r : List E2) (s l μ : ℕ) : IsMA μ (laneWeight r s l) := by
  unfold laneWeight
  split
  · exact outputLane_ma _ _ _
  · exact storedLane_ma _ _ _ _

theorem sideConjugate_ma (off : ℕ) (p w : List E2) (k μ : ℕ) : IsMA μ (sideConjugate off p w k) := by
  apply isMA_finsetSum
  intro m _
  apply isMA_finsetSum
  intro l _
  exact (laneWeight_ma _ _ _ _).smul _

theorem endpointBundle_ma (b : Boundary) : (endpointBundle b).MA 22 :=
  fun k ↦ (sideConjugate_ma 0 _ _ k 22).add (sideConjugate_ma 1 _ _ k 22)

end Lvm6.KBB.Four
