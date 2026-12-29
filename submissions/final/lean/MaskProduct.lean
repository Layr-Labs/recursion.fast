import SubsetOrder

namespace Packed674.Columns14.Internal.Algebra
open LeanVM.Parameters Lvm.E2V Lvm.E2T
set_option autoImplicit false
noncomputable section

def rest (m : Nat) := m &&& (m-1)

set_option maxHeartbeats 2400000 in
theorem rest_bound : ∀ i : Fin 256, 0 < i.val → rest i.val < i.val := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem rest_high : ∀ k : Fin 8, ∀ i : Fin (2^k.val),
    rest (2^k.val+i.val) = if i.val = 0 then 0 else 2^k.val+rest i.val := by decide +kernel

def atMask (xs : List Coord) (m : Nat) := (products xs).getD m 0

theorem lower (xs : List Coord) (p : Coord) (m : Nat) (h : m < 2^xs.length) :
    atMask (xs++[p]) m = atMask xs m := by
  have n := (count xs).2
  have e : products (xs++[p]) = products xs ++ (products xs).map (· * p.2.2) := by
    simp [products]
  simp [atMask,e,List.getD, List.getElem?_append_left (show m < (products xs).length by omega)]

theorem upper (xs : List Coord) (p : Coord) (m : Nat) (h : m < 2^xs.length) :
    atMask (xs++[p]) (2^xs.length+m) = atMask xs m * p.2.2 := by
  have n := (count xs).2
  have e : products (xs++[p]) = products xs ++ (products xs).map (· * p.2.2) := by
    simp [products]
  simp only [atMask,e,List.getD,List.getElem?_append_right (by omega :
    (products xs).length ≤ 2^xs.length+m), n, Nat.add_sub_cancel_left,List.getElem?_map,
    List.getElem?_eq_getElem (by omega : m < (products xs).length)]
  rfl

theorem empty_mask (xs : List Coord) : atMask xs 0 = 1 := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs p ih => rw [lower xs p 0 (by positivity),ih]

theorem singleton (xs : List Coord) (i : Nat) (h : i < xs.length) :
    atMask xs (2^i) = (xs[i]).2.2 := by
  induction xs using List.reverseRecOn with
  | nil => simp at h
  | append_singleton xs p ih =>
    simp only [List.length_append,List.length_singleton] at h
    by_cases hi : i < xs.length
    · rw [lower xs p _ (Nat.pow_lt_pow_right (by decide) hi),ih hi,List.getElem_append_left hi]
    · have eq : i = xs.length := by omega
      subst i
      simpa [empty_mask] using upper xs p 0 (by positivity)

theorem rest_lt (m : Nat) (hm : 0 < m) (h : m < 256) : rest m < m :=
  rest_bound ⟨m,h⟩ hm

theorem mask_step (xs : List Coord) (hx : xs.length ≤ 8) (m : Nat)
    (hm : 0 < m) (h : m < 2^xs.length) :
    atMask xs m = atMask xs (m-rest m) * atMask xs (rest m) := by
  induction xs using List.reverseRecOn generalizing m with
  | nil => simp at h; omega
  | append_singleton xs p ih =>
    simp only [List.length_append,List.length_singleton,pow_succ] at hx h
    have cap : 2^xs.length ≤ 256 :=
      Nat.pow_le_pow_right (by decide) (by omega : xs.length ≤ 8)
    by_cases small : m < 2^xs.length
    · have lt := rest_lt m hm (by omega)
      rw [lower xs p _ small,lower xs p _ (by omega),lower xs p _ (by omega)]
      exact ih (by omega) m hm small
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt small)
      have lo : j < 2^xs.length := by omega
      have e : rest (2^xs.length+j) = if j = 0 then 0 else 2^xs.length+rest j :=
        rest_high ⟨xs.length,by omega⟩ ⟨j,lo⟩
      by_cases hj : j = 0
      · rw [e,ite_eq_left hj,Nat.sub_zero,empty_mask,mul_one]
      · have lt := rest_lt j (by omega) (by omega)
        rw [e,ite_eq_right hj,Nat.add_sub_add_left,upper xs p j lo,
          lower xs p _ (by omega),upper xs p (rest j) (by omega),
          ih (by omega) j (by omega) lo,mul_assoc]

/-- Every multiplication row references only an earlier product and a
    singleton. The empty mask contributes the constant one. -/
theorem committed (xs : List Coord) (hx : xs.length ≤ 8) (w : Nat → E2)
    (unit : w 0 = 1)
    (leaf : ∀ i, 0 < i → i < 2^xs.length → rest i = 0 → w i = atMask xs i)
    (row : ∀ i, 0 < i → i < 2^xs.length → rest i ≠ 0 → w i = w (i-rest i) * w (rest i))
    (m : Nat) (h : m < 2^xs.length) : w m = atMask xs m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm : m = 0
    · rw [hm,unit,empty_mask]
    have cap : 2^xs.length ≤ 256 := Nat.pow_le_pow_right (by decide) hx
    have lt := rest_lt m (by omega) (by omega)
    by_cases single : rest m = 0
    · exact leaf m (by omega) h single
    rw [row m (by omega) h single,ih _ (by omega) (by omega),ih (rest m) lt (by omega)]
    exact (mask_step xs hx m (by omega) h).symm

theorem low_bit : ∀ i : Fin 256, 0 < i.val → rest i.val = 0 →
    i.val = 2^(i.val &&& (i.val ^^^ (i.val-1))).log2 := by decide +kernel

theorem committed_group (xs : List Coord) (hx : xs.length ≤ 8) (w : Nat → E2)
    (unit : w 0 = 1)
    (leaf : ∀ i, i < xs.length → w (2^i) = ((xs[i]?).getD (0,0,0)).2.2)
    (row : ∀ i, 0 < i → i < 2^xs.length → rest i ≠ 0 → w i = w (i-rest i) * w (rest i)) :
    ((coefficients xs).zipWith (· * ·) ((List.range (2^xs.length)).map w)).sum =
      groupEval xs := by
  have cap : 2^xs.length ≤ 256 := Nat.pow_le_pow_right (by decide) hx
  have e : (List.range (2^xs.length)).map w = products xs := by
    apply List.ext_getElem
    · simp [count]
    intro i hi hj
    have h : i < 2^xs.length := by simpa using hi
    rw [List.getElem_map,List.getElem_range]
    refine (committed xs hx w unit ?_ row i h).trans ?_
    · intro m hm lim single
      let k := (m &&& (m ^^^ (m-1))).log2
      have eq : m = 2^k := low_bit ⟨m,by omega⟩ hm single
      have hk : k < xs.length := by
        by_contra! hle
        have := Nat.pow_le_pow_right (by decide : 0 < 2) hle
        omega
      rw [eq,leaf k hk,singleton xs k hk,List.getElem?_eq_getElem hk]
      rfl
    · simp [atMask,List.getD,hj]
  rw [e,dot_group]

end
end Packed674.Columns14.Internal.Algebra
