import FourCheckpointState
import FourCheckpointOpening

set_option autoImplicit false

namespace Lvm6.KBB.Four
open LeanVM.Parameters Lvm.E2V Lvm6.SPB Lvm6.K Lvm6.Ride Lvm6.FrobK Finset
open Fast (StatePart stateWeight)

def messageLane {F : Type} [Field F] (r : List F) (l : ℕ) (X : List F) : F :=
  ∑ t ∈ range 2, ∑ x ∈ range 3008, (eqAtF [r.getD 12 0] t * eqAtF (r.take 12) x) *
    eqAtF X (17*(x+1)+l+65536*streamSlotB t)

def physicalLane {F : Type} [Field F] (r : List F) (s l : ℕ) (X : List F) : F :=
  if s=4 then stateWeight .output (200+l) r X + stateWeight .shifted l r X +
    (if l<17 then messageLane r l X else 0)
  else stateWeight .checkpoint (25*s+l) r X

private theorem dotCell {a : ℕ} (ha : a<2^22) (q : Stack) :
    dotM 22 (fun X => eqAtF X a) q = kF (q a) := by
  unfold dotM
  simp only [Ty.boolPt_eq_bitsF]
  rw [Fin.sum_univ_eq_sum_range (fun x => eqAtF (bitsF x 22 : List E2) a * algebraMap K E2 (q x))]
  exact PhB.sum_bits_eqAtF ha _

private theorem dotState (part : StatePart) (slot : ℕ) (hs : slot<225) (r : List E2) (q : Stack) :
    dotM 22 (stateWeight part slot r) q =
      ∑ x ∈ range 8192, (if part.includes x then eqAtF r x else 0) *
        kF ((Dup.dupS q) (8192*slot+x+part.offset)) := by
  unfold stateWeight
  rw [dotM_sum]
  apply sum_congr rfl
  intro x hx
  have hx' := mem_range.mp hx
  have hb : part.offset ≤ 1 := by cases part <;> decide
  rw [dotM_smul, dotCell (lt_of_le_of_lt (Dup.dupAddr_le _) (by omega))]
  rfl

private theorem dotMessage (r : List E2) (hr : r.length=13) (l : ℕ) (hl : l<17) (q : Stack) :
    dotM 22 (messageLane r l) q =
      ∑ x ∈ range 8192, (if x%4096<3008 then eqAtF r x else 0) *
        kF (mOfB (Dup.dupS q) (x/4096) (x%4096+1) l) := by
  unfold messageLane
  simp only [dotM_sum,dotM_smul]
  rw [show 8192 = 2*4096 from rfl,sum_range_mulK 2 4096]
  apply sum_congr rfl
  intro t ht
  have ht' := mem_range.mp ht
  rw [show 4096 = 3008+1088 from rfl, sum_range_add]
  have zeroTail : (∑ z ∈ range 1088,
      (if (4096*t+(3008+z))%4096<3008 then eqAtF r (4096*t+(3008+z)) else 0) *
        kF (mOfB (Dup.dupS q) ((4096*t+(3008+z))/4096) ((4096*t+(3008+z))%4096+1) l) : E2) = 0 := by
    refine sum_eq_zero fun z hz => ?_
    have hz' := mem_range.mp hz
    rw [if_neg (by omega),zero_mul]
  rw [zeroTail,add_zero]
  apply sum_congr rfl
  intro x hx
  have hx' := mem_range.mp hx
  have hs : streamSlotB t = 30 ∨ streamSlotB t = 31 := by unfold streamSlotB; split <;> simp
  rw [dotCell (by omega),if_pos (by omega),eqAtF_half r hr t x (by omega)]
  simp only [mOfB,show (4096*t+x)/4096=t by omega, show (4096*t+x)%4096=x by omega]
  rw [Dup.dupS_of_ge q (by omega)]
  ring

theorem physicalLane_dot (r : List E2) (hr : r.length=13) {s l : ℕ} (hs : s<5) (hl : l<25) (q : Stack) :
    dotM 22 (physicalLane r s l) q = dotM 22 (laneWeight r s l) (Dup.dupS q) := by
  rw [laneWeight_dot r hr hs hl]
  unfold physicalLane endWord
  by_cases hv : s=4
  swap
  · simp only [hv,ite_false]
    rw [dotState _ _ (by omega)]
    unfold stepMleK
    simp only [StatePart.includes,ite_true,StatePart.offset,Nat.add_zero]
    exact sum_congr rfl fun x _ => by rw [Nat.add_comm (8192*(25*s+l))]
  simp only [hv,ite_true]
  rw [dotM_add,dotM_add,dotState _ _ (by omega),dotState _ _ (by omega)]
  unfold stepMleK
  by_cases hm : l<17
  · simp only [hm,ite_true]
    rw [dotMessage _ hr _ hm, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    simp only [StatePart.includes,StatePart.offset,decide_eq_true_eq,kF_yOfB,hm,ite_true,
      Nat.add_zero, Nat.add_comm (8192*(200+l)) x, show 8192*l+x+1=x+1+8192*l by omega]
    by_cases h : x%4096<3008 <;> simp [h,show (3008≤x%4096) ↔ ¬x%4096<3008 by omega,mul_add]
  · simp only [hm,ite_false]
    have hz : dotM 22 (fun _ => 0) q = 0 := by simp [dotM]
    rw [hz,add_zero,← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    simp only [StatePart.includes,StatePart.offset,decide_eq_true_eq,kF_yOfB,hm,ite_false,
      add_zero,Nat.add_zero,Nat.add_comm (8192*(200+l)) x,show 8192*l+x+1=x+1+8192*l by omega]
    by_cases h : x%4096<3008 <;> simp [h,show (3008≤x%4096) ↔ ¬x%4096<3008 by omega]

/-- The segment factor is independent of the bit position and leaves the
lane transform after taking its conjugate. -/
noncomputable def laneFactor (p w : List E2) (m l k : ℕ) : E2 :=
  frobE2 k (eqAtF ((p.drop 13).take 2) m) * ups (fun z => w.getD (64*l+z) 0) k

theorem laneFactor_eq (p w : List E2) (m l k : ℕ) :
    laneFactor p w m l k = ups (sideWeights p w m l) k := by
  unfold laneFactor sideWeights ups upsT
  rw [mul_sum]
  exact sum_congr rfl fun z _ => by rw [frobE2_mul]; ring

noncomputable def physicalSide (off : ℕ) (p w : List E2) (k : ℕ) (X : List E2) : E2 :=
  ∑ m ∈ range 4, ∑ l ∈ range 25, laneFactor p w m l k *
    physicalLane ((p.take 13).map (frobE2 k)) (m+off) l X

theorem physicalSide_dot (off : ℕ) (ho : off≤1) (p w : List E2) (hp : p.length=16)
    (k : ℕ) (q : Stack) :
    dotM 22 (physicalSide off p w k) q = dotM 22 (sideConjugate off p w k) (Dup.dupS q) := by
  unfold physicalSide sideConjugate
  simp only [dotM_sum,dotM_smul,laneFactor_eq]
  refine sum_congr rfl fun m hm => sum_congr rfl fun l hl => congrArg (_ * ·) ?_
  exact physicalLane_dot _ (by simp [hp]) (by have := mem_range.mp hm; omega) (mem_range.mp hl) q

noncomputable def physicalBundle (b : Boundary) : FrobB :=
  ⟨64,fun k X => physicalSide 0 b.point b.weights.forward k X +
    physicalSide 1 b.point b.weights.backward k X,b.value⟩

theorem physicalBundle_holds (b : Boundary) (hp : b.point.length=16) (q : Stack) :
    (physicalBundle b).Holds 22 q ↔ b.CycleHolds true 0 (logicalStack q) := by
  rw [← endpointBundle_holds b hp, FrobB.push_holds]
  simp only [FrobB.Holds,physicalBundle,endpointBundle,dotM_add,
    physicalSide_dot 0 (by decide) _ _ hp,physicalSide_dot 1 (by decide) _ _ hp]

theorem physicalLane_ma (r : List E2) (s l μ : ℕ) : IsMA μ (physicalLane r s l) := by
  have st (p : StatePart) (b : ℕ) : IsMA μ (stateWeight p b r) :=
    isMA_finsetSum _ _ fun _ _ => (isMA_eqAtF _ _).smul _
  have msg : IsMA μ (messageLane r l) :=
    isMA_finsetSum _ _ fun _ _ => isMA_finsetSum _ _ fun _ _ => (isMA_eqAtF _ _).smul _
  unfold physicalLane
  by_cases hv : s=4
  · simp only [hv,ite_true]
    by_cases hm : l<17
    · simp only [hm,ite_true]; exact ((st ..).add (st ..)).add msg
    · simp only [hm,ite_false,add_zero]; exact (st ..).add (st ..)
  · simp only [hv,ite_false]; exact st ..

theorem physicalBundle_ma (b : Boundary) : (physicalBundle b).MA 22 := by
  have side (off : ℕ) (w : List E2) (k : ℕ) : IsMA 22 (physicalSide off b.point w k) :=
    isMA_finsetSum _ _ fun _ _ => isMA_finsetSum _ _ fun _ _ => (physicalLane_ma ..).smul _
  exact fun k => (side 0 _ k).add (side 1 _ k)

end Lvm6.KBB.Four
