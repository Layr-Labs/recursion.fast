import PackedBundle0268
import Subfield32TwinVTwO
import PackedBundle0216
import PackedBundle0183Part1
import PackedBundle0185Part1
import Lvm6VM2W

section ScopeSubfield32TwinVTwO2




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

end ScopeSubfield32TwinVTwO2

section ScopeSubfield32TwinFVTwin



set_option maxRecDepth 6000
set_option autoImplicit false
namespace Lvm6.Subfield32.Fast
open Lvm6.V
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Subfield32.Whir (bitsToNat)

theorem fpolyEvalF_eq (κ ℓ : ℕ) (hκ : κ < 20) (hℓ : ℓ ≤ 8) (s : List FE2) (a : FK) :
    (Lvm6.Subfield32.Deployed.fpolyE κ ℓ (s.map FE2.toE2) Lvm6.Whir.lane0).eval (FE2.toE2 (FE2.ofK a)) =
      FE2.toE2 (fpolyEvalF κ ℓ s (nwF a)) := by
  show (Lvm6.Subfield32.Deployed.msgPolyF κ (fun u => (s.map FE2.toE2).getD (bitsToNat u) 0) +
    Lvm6.Subfield32.Deployed.highF κ ℓ ((s.map FE2.toE2).drop (2 ^ κ))).eval _ = _
  rw [Polynomial.eval_add, ← List.map_drop, highEval_eq κ ℓ (by omega) hℓ, fpolyEvalF, toE2_add',
    toE2_sumR]
  congr 1
  have hre : ∀ F : ℕ → E2, ∑ u : Fin κ → Bool, F (bitsToNat u) = ∑ j ∈ Finset.range (2 ^ κ), F j := by
    intro F
    calc ∑ u : Fin κ → Bool, F (bitsToNat u) = ∑ j : Fin (2 ^ κ), F j :=
          Fintype.sum_equiv (Lvm6.Subfield32.Whir.bitsEquiv κ) _ _
            (fun u => by rw [Lvm6.Subfield32.Whir.bitsEquiv_val])
      _ = _ := Fin.sum_univ_eq_sum_range F _
  show (∑ u : Fin κ → Bool, (s.map FE2.toE2).getD (bitsToNat u) 0 • Lvm6.Subfield32.Deployed.novelF (F := E2) (bitsToNat u)).eval _ = _
  rw [Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_smul, smul_eq_mul]
  rw [hre (fun j => (s.map FE2.toE2).getD j 0 * (Lvm6.Subfield32.Deployed.novelF (F := E2) j).eval (FE2.toE2 (FE2.ofK a)))]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j < 2 ^ κ := Finset.mem_range.mp hj
  rw [toE2_mul', toE2_ofK', ← toE2_getD, toE2_ofK', eval_mapK, Lvm6.Subfield32.Whir.eval_novel,
    novN_eq a j κ hκ.le hjk]

end Lvm6.Subfield32.Fast

end ScopeSubfield32TwinFVTwin

section ScopeSubfield32TwinVS1Wh




set_option maxRecDepth 6000
set_option autoImplicit false
namespace Lvm6.Subfield32.Fast
open Lvm6.V
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V

theorem nwFH_eq : nwFH = nwF := by
  funext a
  have hl : rootsN.length = 20 := (rootsUpTo_spec 20).1
  have hv : (vanL rootsN a).length = 21 := by rw [vanL_length, hl]
  have hi : invRootsN.length = 20 := by rw [invRootsN, List.length_map, hl]
  apply List.ext_getElem
  · simp only [nwFH, nwF, List.length_zipWith, hv, hi, List.length_ofFn]
    rfl
  · intro i h1 h2
    simp only [nwFH, List.length_zipWith, hv, hi] at h1
    simp only [nwFH, nwF, List.getElem_zipWith, List.getElem_ofFn, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show i < (vanL rootsN a).length by omega),
      List.getElem?_eq_getElem (show i < invRootsN.length by omega), Option.getD_some, fkMulB_eq]

def valAtFH (κ ℓ : ℕ) (rs : List RndF) (hi : List FE2) (p : ℕ) (lane : ℕ → FE2) : FE2 :=
  let a := kOfNat p
  foldRowF (FE2.ofK a) ℓ rs lane 0 - highEvalF κ ℓ hi (nwFH a)

theorem valAtFH_eq : valAtFH = valAtF := by
  funext κ ℓ rs hi p lane
  simp only [valAtFH, valAtF, nwFH_eq]

def valsMidFH (z : Bool) (κ ℓ h c t : ℕ) (rs : List RndF) (π : ByteArray) (hi qv : List FE2) (r : RowsF) :
    List FE2 :=
  List.ofFn fun k : Fin t => valAtFH κ ℓ rs hi (posNF h c qv k) (laneF32 z π r r.os[(k : ℕ)]?)

theorem valsMidFH_eq : valsMidFH = valsMidF := by
  funext z κ ℓ h c t rs π hi qv r
  simp only [valsMidFH, valsMidF, valAtFH_eq]

def glueFH (ko t : ℕ) (φ : List FE2 → FE2) (zv : List FE2) (lam : FE2) (pk : ℕ → ℕ) (y : List FE2) : FE2 :=
  φ y + lam * eqLF (ko + 1) zv y + (psum lam (fun k => colGo (ko + 1) (nwFH (kOfNat (pk k))) y) t).1

theorem glueFH_eq : glueFH = glueF := by
  funext ko t φ zv lam pk y
  simp only [glueFH, glueF, nwFH_eq, colGo_eq]

end Lvm6.Subfield32.Fast

end ScopeSubfield32TwinVS1Wh

section ScopeSubfield32TwinVM2W




set_option maxRecDepth 6000
set_option autoImplicit false
namespace Lvm6.Subfield32.Fast
open Lvm6.V
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ring
open Lvm.M3
open Lvm6.Ty (TInst6 TyInst6)

theorem valAtFB_eq : valAtFB = valAtFH := by
  funext κ ℓ rs hi p lane
  simp only [valAtFB, valAtFH, foldRowFB_eq]

def valsMidFB32 (z : Bool) (κ ℓ h c t : ℕ) (rs : List RndF) (π : ByteArray) (hi qv : List FE2) (r : RowsF) :
    List FE2 :=
  List.ofFn fun k : Fin t => valAtFB κ ℓ rs hi (posNF h c qv k) (laneF32 z π r r.os[(k : ℕ)]?)

theorem valsMidFB32_eq : valsMidFB32 = valsMidFH := by
  funext z κ ℓ h c t rs π hi qv r
  simp only [valsMidFB32, valsMidFH, valAtFB_eq]

theorem glueFB_eq : glueFB = glueFH := by
  funext ko t φ zv lam pk y
  simp only [glueFB, glueFH, colGoB_eq]

end Lvm6.Subfield32.Fast

end ScopeSubfield32TwinVM2W
