import Subfield32Spec
import Subfield32TwinVTwO
import Subfield32Good
import Lvm6VTwO2
set_option maxRecDepth 6000
set_option autoImplicit false
namespace Lvm6.Subfield32.Fast
open Lvm6.V
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Subfield32.Whir (bitsToNat)

theorem wFolds_eq : ∀ (j : ℕ) {m : ℕ} (rs : List (Lvm6.Whir.Rnd E2)) (w : Lvm6.Subfield32.Deployed.WtE.Wt (m + j)),
    Lvm6.Whir.MA j w.2 → (Lvm6.Whir.wFolds (m := m) Lvm6.Subfield32.Deployed.WtE j rs w).2 = fun y => w.2 (alphasE j rs ++ y)
  | 0, _, _, _, _ => rfl
  | j + 1, m, rs, w, h =>
    (wFolds_eq j (m := m) rs.tail (Lvm6.Subfield32.Deployed.WtE.wFold w (rs.headD default).α) (Lvm6.Whir.MA.fold h _)).trans
      (funext fun _ => (h.1 _ _).symm)

abbrev WR (κ m : ℕ) (w : Lvm6.Subfield32.Deployed.WtE.Wt (0 + m)) (φ : List FE2 → FE2) : Prop :=
  Lvm6.Subfield32.Deployed.wokE κ m w ∧ ∀ x : List FE2, w.2 (x.map FE2.toE2) = FE2.toE2 (φ x)

theorem wFolds_val (j : ℕ) {m : ℕ} (rs : List RndF) (w : Lvm6.Subfield32.Deployed.WtE.Wt (m + j)) (φ : List FE2 → FE2)
    (hma : Lvm6.Whir.MA j w.2) (hφ : ∀ x : List FE2, w.2 (x.map FE2.toE2) = FE2.toE2 (φ x)) (x : List FE2) :
    (Lvm6.Whir.wFolds (m := m) Lvm6.Subfield32.Deployed.WtE j (rs.map RndF.dec) w).2 (x.map FE2.toE2) =
      FE2.toE2 (φ (alphasF j rs ++ x)) := by
  rw [wFolds_eq j _ w hma]
  show w.2 (alphasE j (rs.map RndF.dec) ++ x.map FE2.toE2) = _
  rw [alphasE_map, ← List.map_append, hφ]

theorem toE2_prodLF : ∀ (n : ℕ) (a : ℕ → FE2 → FE2) (a' : ℕ → E2 → E2),
    (∀ i, i < n → ∀ X, FE2.toE2 (a i X) = a' i (FE2.toE2 X)) → ∀ y,
      FE2.toE2 (prodLF a n y) = Lvm6.Subfield32.Deployed.prodL a' n (y.map FE2.toE2)
  | 0, _, _, _, _ => toE2_one'
  | n + 1, a, a', h, y => by
    have ih := toE2_prodLF n (fun i => a (i + 1)) (fun i => a' (i + 1))
      (fun i hi X => h (i + 1) (by omega) X)
    cases y with
    | nil =>
      show FE2.toE2 (a 0 0 * prodLF _ n []) = a' 0 0 * Lvm6.Subfield32.Deployed.prodL _ n []
      rw [toE2_mul', h 0 (by omega), ih []]
      rfl
    | cons x y =>
      show FE2.toE2 (a 0 x * prodLF _ n y) = a' 0 (FE2.toE2 x) * Lvm6.Subfield32.Deployed.prodL _ n (y.map FE2.toE2)
      rw [toE2_mul', h 0 (by omega), ih y]

theorem toE2_eqLF (ν : ℕ) (z y : List FE2) :
    FE2.toE2 (eqLF ν z y) = Lvm6.Subfield32.Deployed.eqL (ν := ν) (Lvm6.Whir.gv (z.map FE2.toE2)) (y.map FE2.toE2) :=
  toE2_prodLF ν _ _ (fun i hi X => by
    rw [dif_pos hi, toE2_add', toE2_mul', toE2_mul', toE2_sub', toE2_sub', toE2_one', toE2_getD]
    rfl) y

theorem toE2_colLF (κ p : ℕ) (hκ : κ ≤ 20) (y : List FE2) :
    FE2.toE2 (colLF κ (nwF (kOfNat p)) y) = Lvm6.Subfield32.Deployed.colL κ p (y.map FE2.toE2) :=
  toE2_prodLF κ _ _ (fun i hi X => by
    rw [toE2_add', toE2_sub', toE2_one', FE2.toE2_mulK, nwF_spec _ i (by omega), toBF64_kOfNat]
    rfl) y

theorem toE2_mleLF (κ : ℕ) (s y : List FE2) :
    FE2.toE2 (mleLF κ s y) = Lvm6.Subfield32.Deployed.mleL (Lvm6.Subfield32.Deployed.msgOf κ (s.map FE2.toE2)) (y.map FE2.toE2) := by
  simp only [mleLF, Lvm6.Subfield32.Deployed.mleL, Lvm6.Subfield32.Deployed.msgOf]
  rw [toE2_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [toE2_mul', toE2_getD, toE2_prodLF κ _
    (fun i X => if h : i < κ then (if c ⟨i, h⟩ then X else 1 - X) else 1) (fun i hi X => ?_) y] <;> try rfl
  rw [dif_pos hi, dif_pos hi]
  by_cases hc : c ⟨i, hi⟩ = true
  · rw [if_pos hc, if_pos hc]
  · rw [if_neg hc, if_neg hc, toE2_sub', toE2_one']

def glueF (ko t : ℕ) (φ : List FE2 → FE2) (zv : List FE2) (lam : FE2) (pk : ℕ → ℕ) (y : List FE2) : FE2 :=
  φ y + lam * eqLF (ko + 1) zv y + (psum lam (fun k => colLF (ko + 1) (nwF (kOfNat (pk k))) y) t).1

theorem wGlueE_eq (κ' ℓ' ko t h : ℕ) (hko : ko + 1 ≤ 20) (w : Lvm6.Subfield32.Deployed.WtE.Wt 0) (φ : List FE2 → FE2)
    (hφ : ∀ x : List FE2, w.2 (x.map FE2.toE2) = FE2.toE2 (φ x)) (o : Lvm6.Whir.TailOut E2 ko t (2 ^ h))
    (zv : List FE2) (hz : o.z = Lvm6.Whir.gv (zv.map FE2.toE2)) (lam : FE2) (hlam : o.lam = FE2.toE2 lam)
    (pk : ℕ → ℕ) (hpk : ∀ k : Fin t, (o.ps k : ℕ) = pk k) (x : List FE2) :
    (Lvm6.Subfield32.Deployed.wGlueE κ' ℓ' ko t h w o).2 (x.map FE2.toE2) = FE2.toE2 (glueF ko t φ zv lam pk x) := by
  show w.2 (x.map FE2.toE2) + o.lam * Lvm6.Subfield32.Deployed.eqL o.z (x.map FE2.toE2) +
    ∑ k : Fin t, o.lam ^ ((k : ℕ) + 2) * Lvm6.Subfield32.Deployed.colL (ko + 1) (o.ps k) (x.map FE2.toE2) = _
  have hcol : ∀ k : Fin t, Lvm6.Subfield32.Deployed.colL (ko + 1) (o.ps k) (x.map FE2.toE2) =
      FE2.toE2 (colLF (ko + 1) (nwF (kOfNat (pk k))) x) := fun k => by
    rw [hpk k, toE2_colLF (ko + 1) (pk k) hko x]
  simp only [hcol]
  rw [hφ, hz, hlam, ← toE2_eqLF (ko + 1) zv x,
    Fin.sum_univ_eq_sum_range (fun k => FE2.toE2 lam ^ (k + 2) * FE2.toE2 (colLF (ko + 1) (nwF (kOfNat (pk k))) x)) t,
    ← (toE2_psum lam (fun k => colLF (ko + 1) (nwF (kOfNat (pk k))) x) t).1, glueF, toE2_add', toE2_add',
    toE2_mul']

def valsMidF (z : Bool) (κ ℓ h c t : ℕ) (rs : List RndF) (π : ByteArray) (hi qv : List FE2) (r : RowsF) :
    List FE2 :=
  List.ofFn fun k : Fin t => valAtF κ ℓ rs hi (posNF h c qv k) (laneF32 z π r r.os[(k : ℕ)]?)

end Lvm6.Subfield32.Fast
