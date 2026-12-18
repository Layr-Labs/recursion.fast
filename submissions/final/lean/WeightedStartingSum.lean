import WeightedFamily
import WeightedRoot

set_option autoImplicit false

namespace WeightedFamily

open LeanVM.Parameters Lvm.E2V Lvm.E2T Lvm6.Ride

/-- Boolean endpoint values of the homogeneous transform are the equality-weighted
original evaluations. This also covers zero endpoint weights. -/
theorem tensor_bits {F : Type} [Field F] (root : F → F × F)
    (hzero : ∀ z, (root z).1 ^ 2 = 1 + z) (hone : ∀ z, (root z).2 ^ 2 = z)
    (c : F) (hc : c ≠ 0) (hc1 : c ≠ 1) (z : List F) (f : List F → F) (i : ℕ) :
    tensor c (z.map root) f (bitsF i z.length) = eqAtF z i * f (bitsF i z.length) := by
  induction z generalizing i f with
  | nil => simp [tensor, bitsF, eqAtF]
  | cons x xs ih =>
    simp only [List.length_cons, bitsF, List.map_cons, eqAtF]
    by_cases h : i % 2 = 1
    · simp only [if_pos h, tensor, interp_one _ _ _ _ _ _ hc1, hone]
      rw [ih, mul_assoc]
    · simp only [if_neg h, tensor, interp_zero _ _ _ _ _ _ hc, hzero]
      rw [ih, mul_assoc]

/-- The endpoint factors `(√(1 + z), √z)` of an equality weight `z`. -/
def rootPair (z : E2) : E2 × E2 := (sqrtE2 (1 + z), sqrtE2 z)

theorem rootPair_left (z : E2) : (rootPair z).1 ^ 2 = 1 + z :=
  sqrtE2_sq (1 + z)

theorem rootPair_right (z : E2) : (rootPair z).2 ^ 2 = z :=
  sqrtE2_sq z

def weightedSum (c : E2) (z : List E2) (f : List E2 → E2) (acc : List E2) : E2 :=
  tCubeSumF z.length (tensor c (z.map rootPair) f) acc

theorem weightedSum_nil (c : E2) (hc : c ≠ 0) (hc1 : c ≠ 1)
    (z : List E2) (f : List E2 → E2) :
    weightedSum c z f [] = tCubeSumF z.length (fun p ↦ eqEvalF z p * f p) [] := by
  rw [weightedSum, tCubeSumF_nil, tCubeSumF_nil]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [eqEvalF_bitsF, tensor_bits rootPair rootPair_left rootPair_right c hc hc1]

theorem weightedSum_family {β : Type} (c : E2) (z : List E2) (f : β → List E2 → E2) :
    PlainFamilyF (fun q acc ↦ weightedSum c z (f q) acc) 2 z.length := by
  simpa only [weightedSum, List.length_map] using tensor_family c (z.map rootPair) f

theorem zero_start {β : Type} (rd : Rider β) (c : E2) (hc : c ≠ 0) (hc1 : c ≠ 1)
    (p z x : List E2) (hp : p.length = 16) (hz : z.length = 5) (hx : x.length = 16) (q : β) :
    rd.zEq (p ++ z) q x = weightedSum c z (fun u ↦ rd.G q (x ++ u)) [] := by
  rw [weightedSum_nil c hc hc1, hz, rd.zEq_bridge p z x hp hz hx]
  rfl

theorem tree_start {β : Type} (leaf : β → ℕ → E2) (c : E2) (hc : c ≠ 0) (hc1 : c ≠ 1)
    (z : List E2) (hz : z.length < 7) (q : β) :
    weightedSum c z (fun p ↦ Tree.mle (leaf q) (z.length+1) (p ++ [0]) *
      Tree.mle (leaf q) (z.length+1) (p ++ [1])) [] = Tree.mle (leaf q) z.length z := by
  rw [weightedSum_nil c hc hc1]
  exact Tree.pl_nil leaf hz rfl q

/-- A third interpolation node in the quadratic extension. -/
def third : E2 := ⟨0, 1⟩

theorem third_ne_zero : third ≠ 0 := fun h ↦
  one_ne_zero (show (1 : K) = 0 from congrArg (fun x : E2 ↦ x.im) h)

theorem third_ne_one : third ≠ 1 := fun h ↦
  one_ne_zero (show (1 : K) = 0 from congrArg (fun x : E2 ↦ x.im) h)

abbrev warp (z s : List E2) := coordinates (z.map rootPair) s

theorem coordinates_lengths {F : Type} [DecidableEq F] [Field F] (ps : List (F × F)) (ts u : List F)
    (k : F) (hr : coordinates ps ts = some (k,u)) :
    ts.length = ps.length ∧ u.length = ps.length := by
  induction ps generalizing ts k u with
  | nil =>
    cases ts <;> simp [coordinates] at hr
    obtain ⟨rfl,rfl⟩ := hr
    simp
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    cases ts with
    | nil => simp [coordinates] at hr
    | cons t ts =>
      simp only [coordinates] at hr
      split at hr
      · contradiction
      cases hrest : coordinates ps ts with
      | none => simp [hrest] at hr
      | some val =>
        obtain ⟨k',u'⟩ := val
        simp [hrest] at hr
        obtain ⟨rfl,rfl⟩ := hr
        obtain ⟨h1,h2⟩ := ih ts u' k' hrest
        simp [h1,h2]

theorem warp_lengths {z s u : List E2} {k : E2} (h : warp z s = some (k,u)) :
    s.length = z.length ∧ u.length = z.length := by
  simpa only [List.length_map] using coordinates_lengths (z.map rootPair) s u k h

def zRound {β : Type} (rd : Rider β) (z x : List E2) (q : β) :=
  weightedSum third z (fun u ↦ rd.G q (x ++ u))

theorem zRound_full {β : Type} (rd : Rider β) (z x s u : List E2) (k : E2) (q : β)
    (hx : x.length = 16) (hz : z.length = 5) (h : warp z s = some (k,u)) :
    zRound rd z x q s = k * Lvm6.Ty.zfinE (rd.vals q (x ++ u)) := by
  have hl := warp_lengths h
  unfold zRound weightedSum
  rw [tCubeSumF_full _ _ hl.1,
      tensor_eval third third_ne_zero third_ne_one (z.map rootPair) _ _ s u k h,
      rd.fin q (x ++ u) (by simp [hx,hl.2,hz])]
  intro pre post
  exact (rd.hG q (x ++ pre) post).congr fun t ↦ by rw [List.append_assoc]

def treeRound {β : Type} (leaf : β → ℕ → E2) (d : ℕ) (z : List E2) (q : β) :=
  weightedSum third z (fun p ↦ Tree.mle (leaf q) (d+1) (p ++ [0]) *
    Tree.mle (leaf q) (d+1) (p ++ [1]))

theorem treeRound_full {β : Type} (leaf : β → ℕ → E2) (d : ℕ) (z s u : List E2)
    (k : E2) (q : β) (h : warp z s = some (k,u)) :
    treeRound leaf d z q s =
      k * (Tree.mle (leaf q) (d+1) (u ++ [0]) * Tree.mle (leaf q) (d+1) (u ++ [1])) := by
  unfold treeRound weightedSum
  rw [tCubeSumF_full _ _ (warp_lengths h).1]
  apply tensor_eval third third_ne_zero third_ne_one _ _ _ s u k h
  intro pre post
  exact ((Tree.mle_affine (leaf q) (d+1) pre (post ++ [0])).mul
    (Tree.mle_affine (leaf q) (d+1) pre (post ++ [1]))).congr fun t ↦ by
      simp only [List.append_assoc, List.cons_append]

end WeightedFamily
