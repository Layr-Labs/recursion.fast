-- H19 executable tile restriction, valid on the full extension field.
import R15Stack
import R16Phases
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1100000
namespace Lvm6.H19
open LeanVM.Parameters Lvm.E2V R13 R13.Packing R13.Selector Finset Lvm Lvm6.V

def tileWeight {F : Type} [Field F] (f : List F → F) (x : List F) (u : Tile) : F :=
  f (x.take u.logWidth ++ bitsF (u.src / width u) (24-u.logWidth)) *
    eqAtF (x.drop u.logWidth) (u.dst / width u)

def weight {F : Type} [Field F] (f : List F → F) (x : List F) : F :=
  tiles.foldr (fun u s => tileWeight f x u + s) 0

def cut (c : StackClaim6) : StackClaim6 := (weight c.1,c.2)
def cutF (c : FClaim) : FClaim := ⟨weight c.f,c.v⟩

theorem cut_dec (c : FClaim) : (cutF c).dec = cut c.dec := by
  refine Prod.ext (funext fun x => ?_) rfl
  change FE2.toE2 (weight c.f (x.map FE2.ofE2)) = weight c.dec.1 x
  unfold weight
  generalize tiles = us
  induction us with
  | nil => exact FE2.toE2_zero
  | cons u us ih =>
    rw [List.foldr_cons, List.foldr_cons, toE2_add', ih]
    congr 1
    simp only [tileWeight, toE2_mul', toE2_eqAtF, FClaim.dec,
      List.map_append, List.map_take, List.map_drop, map_toE2_ofE2]
    have hb := map_bitsF tE (u.src / width u) (24-u.logWidth)
    rw [coe_tE] at hb
    rw [← hb, List.map_map]
    simp only [Function.comp_def, FE2.ofE2_toE2, List.map_id']

theorem at_block {m k a : ℕ} (hk : k ≤ m) (ha : a < 2^(m-k))
    (c : StackClaim6) (hc : c.Multiaffine m) (p : List E2) (hp : p.length = k) :
    c.1 (p ++ bitsF a (m-k)) =
      ∑ i ∈ range (2^k), c.1 (boolPt m (i + 2^k*a)) * eqAtF p i := by
  have hz : k + (m-k) = m := by omega
  have hs : (p ++ bitsF a (m-k) : List E2).length = m := by simp [hp,hz]
  rw [hc _ hs, Fin.sum_univ_eq_sum_range
    (fun i => c.1 (boolPt m i) * eqPt (boolPt m i) (p ++ bitsF a (m-k)))]
  have he := SP.sum_block hp ha (fun i => c.1 (boolPt m i))
  rw [hz] at he
  refine Eq.trans ?_ (he.trans ?_)
  · exact Finset.sum_congr rfl fun i _ => by rw [eqPt_comm, SP.eqPtN hs, mul_comm]
  · exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem at_chi (s : List E2) (d i : Nat) :
    chi fieldOps binary (fun j => s.getD j 0) (s.length-d) d i = eqAtF (s.drop d) i := by
  rw [← chi_eq]
  rw [List.length_drop]
  suffices h : ∀ n a b i (x y : ℕ → E2), (∀ j, x (a+j) = y (b+j)) →
      chi fieldOps binary x n a i = chi fieldOps binary y n b i by
    apply h
    intro j
    simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro a b i x y hxy
    have h := hxy 0
    rw [Nat.add_zero, Nat.add_zero] at h
    rw [chi, chi, h, ih (a+1) (b+1) _ x y (fun j => by simpa only [Nat.add_assoc] using hxy (1+j))]

theorem one_tile (c : StackClaim6) (hc : c.Multiaffine 24) (p : List E2) (hp : p.length = 24)
    (u : Tile) (hu : u ∈ tiles) :
    tileWeight c.1 p u = restriction fieldOps binary (fun j => c.1 (boolPt 24 j))
      (fun k => p.getD k 0) 24 u := by
  have hw : u.logWidth ≤ 24 ∧ u.src / width u < 2^(24-u.logWidth) :=
    (show ∀ t ∈ tiles, t.logWidth ≤ 24 ∧ t.src / width t < 2^(24-t.logWidth) by decide) u hu
  have hd : 2^u.logWidth * (u.src / width u) = u.src :=
    Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (alignment u hu).1)
  have ht : (p.take u.logWidth).length = u.logWidth := by rw [List.length_take, hp, min_eq_left hw.1]
  have hh := at_chi p u.logWidth (u.dst/width u)
  rw [hp] at hh
  unfold tileWeight restriction
  rw [hh, at_block hw.1 hw.2 c hc _ ht, hd, total_fin]
  change _ * _ = _ * _
  congr 1
  refine Eq.trans ?_ (Fin.sum_univ_eq_sum_range (fun i => c.1 (boolPt 24 (u.src+i)) *
    chi fieldOps binary (fun k => p.getD k 0) u.logWidth 0 i) (2^u.logWidth)).symm
  refine Finset.sum_congr rfl fun i _ => ?_
  have he := chi_eq (p.take u.logWidth) i
  rw [ht] at he
  rw [Nat.add_comm u.src, ← he]
  have aux : ∀ (n d j : ℕ) (x y : ℕ → E2), (∀ t < n, x (d+t) = y (d+t)) →
      chi fieldOps binary x n d j = chi fieldOps binary y n d j := by
    intro n
    induction n with
    | zero => intros; rfl
    | succ n ih =>
      intro d j x y h
      have hj := h 0 (Nat.succ_pos n)
      rw [Nat.add_zero] at hj
      rw [chi, chi, hj, ih (d+1) _ x y (fun t ht => by simpa only [Nat.add_assoc] using h (1+t) (by omega))]
  exact congrArg (fun z => c.1 (boolPt 24 (i+u.src)) * z)
    (aux _ 0 _ _ _ fun t h => by simp [List.getD_eq_getElem?_getD,List.getElem?_take,h])

theorem tiles_congr (f g : Tile → E2) (us : List Tile) (ht : ∀ u ∈ us, f u = g u) :
    total fieldOps us f = total fieldOps us g := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    change fieldOps.add (f u) (total fieldOps us f) = fieldOps.add (g u) (total fieldOps us g)
    rw [ht u List.mem_cons_self,ih (fun t h => ht t (List.mem_cons_of_mem _ h))]

theorem cut_eval (c : StackClaim6) (hc : c.Multiaffine 24) (p : List E2) (hp : p.length = 24) :
    (cut c).1 p = (physical 24 c).1 p := by
  rw [physical_dense _ (by decide) _ _ hp]
  change total fieldOps tiles (tileWeight c.1 p) = _
  exact tiles_congr _ _ _ (one_tile c hc p hp)

theorem cut_holds (c : StackClaim6) (hc : c.Multiaffine 24) (p : Stack) :
    (cut c).Holds 24 p ↔ c.Holds 24 (logical p) := by
  rw [← holds]
  unfold StackClaim6.Holds
  simp only [cut_eval c hc _ (by simp [boolPt] : (boolPt 24 _).length = 24)]
  rfl

theorem cut_ma (c : StackClaim6) (hc : c.Multiaffine 24) : (cut c).Multiaffine 24 := by
  intro p hp
  rw [cut_eval c hc p hp, physical_ma 24 c p hp]
  exact Finset.sum_congr rfl fun i _ => by rw [cut_eval c hc _ (by simp [boolPt])]

#print axioms cut_ma
#print axioms cut_dec
#print axioms cut_eval
#print axioms cut_holds
end Lvm6.H19
