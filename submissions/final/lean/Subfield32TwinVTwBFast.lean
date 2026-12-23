-- Fast specialized Step-16 `1-SP` verifier (`FBcB` and factored terminal inner product `FBcBD`,
-- `T0-3L-S6D4-Mid`: `M_32 = 21` / `M_K = 20`, `[25, 24, 24]`, `q = [22, 17, 13]`, `256 B` L0,
-- `resLog = 7` (`128` cube points), `3,712`-row `29/32` `080` `D = 4, S = 6` `MITM-TOP` `SP-NO-SEG0` sponge,
-- `Phi_two` (`tiPure4` + `tiLeaf4Copy1`), `W` 24 planes at `127 * 2^14`, `4 × 8` `Ring32`, `J₀ = 4`).
import Lvm6VTwBFast
import PackedBundle0286

set_option autoImplicit false

namespace Lvm6.Subfield32.Fast
open Lvm6.V
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V Lvm.Typed Lvm.Loop Lvm.M3
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ty (TInst6 gTau gZero gGamma gWire gKappa)
open Lvm6.Tower32 (FrobBundleF32 liftTowerF frobCombineF betaFE2 invOnePlusGFE2 frobFE2 invFrobFE2 tau32FE2 sigma32FK)
open Lvm6.Inner4Ary.Asm (tiPure4 tiLeaf4Copy1)
open Finset

/-! ## Unfactored `m2B` fast twin (`FBcB`) -/

def glueFB2 (ko t : ℕ) (φ : List FE2 → FE2) (zv : List FE2) (lam : FE2) (pk : ℕ → ℕ) (y : List FE2) : FE2 :=
  φ y + lam * eqLF (ko + 1) zv y + lam * lam * eqLF (ko + 1) (zv.drop (ko + 1)) y +
    lam * (psum lam (fun k => colGoB (ko + 1) (nwFH (kOfNat (pk k))) y) t).1

theorem glueFB2_eq : glueFB2 = glueF2 := by
  funext ko t φ zv lam pk y
  simp only [glueFB2, glueF2, colGoB_eq, colGo_eq, nwFH_eq]

def fMidBWS (TF TO TQ TLam wd' i ko ℓ h h' kq t c : ℕ) (z : Bool) (frest : (List FE2 → FE2) → FE2 → VF Bool)
    (φ : List FE2 → FE2) (σ : FE2) : VF Bool :=
  VF.bind (fRoundsT TF ℓ) fun rs =>
  VF.bind (fTail2 ℓ h' wd' i TO ko TQ kq t TLam (posListF h c t) (valsMidFB32 z (ko + 1) ℓ h c t rs)) fun o =>
  frest (glueFB2 ko t (fun y => φ (alphasF ℓ rs ++ y)) o.zv o.lam (posNF h c o.qv))
    (gluedCF2 (foldsCF ℓ rs σ) o.y o.y' o.lam o.cSum)

theorem fMidBWS_eq : fMidBWS = fMidWS := by
  funext TF TO TQ TLam wd' i ko ℓ h h' kq t c z frest φ σ
  simp only [fMidBWS, fMidWS, valsMidFB32_eq, valsMidFH_eq, glueFB2_eq]

def finRowsOKBW (ℓ h c t τ : ℕ) (π : ByteArray) (rs : List RndF) (s qv : List FE2) (r : RowsF) : Bool :=
  decide (∀ k : Fin t, foldRowFB (FE2.ofK (kOfNat (posNF h c qv k))) ℓ rs (laneF32 false π r r.os[(k : ℕ)]?) 0 =
    fpolyEvalB τ ℓ s (nwFH (kOfNat (posNF h c qv k))))

theorem finRowsOKBW_eq : finRowsOKBW = finRowsOKW := by
  funext ℓ h c t τ π rs s qv r
  simp only [finRowsOKBW, finRowsOKW, foldRowFB_eq, nwFH_eq, fpolyEvalB_eq]

def directDotB (φ : List FE2 → FE2) (s : List FE2) (τ : ℕ) : FE2 :=
  sumR (fun j => m2B (φ (cubePtF τ j)) (s.getD j 0)) (2 ^ τ)

theorem directDotB_eq : directDotB = directDotF := by
  funext φ s τ
  simp only [directDotB, directDotF, m2B_mul]

def fFinBBWS (TF TQ i ℓ h c t kq τ : ℕ) (φ : List FE2 → FE2) (σ : FE2) : VF Bool :=
  VF.bind (fRoundsT TF ℓ) fun rs => VF.bind (fE2Reads (2 ^ τ + ℓ)) fun s =>
  VF.bind fSep fun _ => VF.bind (fGrpT TQ kq) fun qv =>
  VF.bind (fQuery i (posListF h c t qv)) fun r => fun π tr =>
    if finRowsOKBW ℓ h c t τ π rs s qv r then
      some (decide (directDotB (fun y => φ (alphasF ℓ rs ++ y)) s τ = foldsCF ℓ rs σ), tr)
    else none

theorem fFinBBWS_eq : fFinBBWS = fFinBWS := by
  funext TF TQ i ℓ h c t kq τ φ σ
  simp only [fFinBBWS, fFinBWS, finRowsOKBW_eq, directDotB_eq]

def fWhirPBB (f : List FE2 → FE2) (v : FE2) : VF Bool :=
  fMidBWS (Params17BS.foldT.getD 0 0) (2 ^ 64) (Params17BS.queryT.getD 0 0) (Params17BS.lamT.getD 0 0)
    32 0 14 6 25 24 4 22 5 true
    (fMidBWS (Params17BS.foldT.getD 1 0) (2 ^ 64) (Params17BS.queryT.getD 1 0) (Params17BS.lamT.getD 1 0)
      32 1 10 4 24 24 3 17 5 false
      (fFinBBWS (Params17BS.foldT.getD 2 0) (Params17BS.queryT.getD 2 0) 2 4 24 5 13 2 7))
    (fun y => f ((padFB y).drop 6 ++ (padFB y).take 6)) v

theorem fWhirPBB_eq : fWhirPBB = fWhirPB := by
  funext f v
  simp only [fWhirPBB, fWhirPB, fLB1, fMidBWS_eq, fFinBBWS_eq]

def fRestBB (i : ProgB.InstB) (ev0 ev1 : List FE2 → FE2) (tyF : OutBF → List FClaim)
    (c0 c1 : FClaim) : VF Bool :=
  VF.bind fSpongeBodyBB fun sp =>
  VF.bind (fTypedProgBB i.Ti0 i.Ti1 ev0 ev1 i.pwA i.pwB (i.acc.1.map FE2.ofE2, FE2.ofE2 i.acc.2)) fun o =>
  VF.bind (fFrobEndB sp o) fun fb =>
  VF.guard (decide (1 + (c0 :: c1 :: tyF o).length ≤ P17B.J₀))
    (VF.bind (fRingPhaseBB P17B fb (c0 :: c1 :: tyF o)) fun cl => fWhirPBB cl.f cl.v)

def fProgBB (iB : Hdr → ProgB.InstB) (ev0 ev1 : List FE2 → FE2) (tyF : Hdr → OutBF → List FClaim)
    (x : Hdr) : VF Bool :=
  VF.bind fCommitBB fun c => fRestBB (iB x) ev0 ev1 (tyF x) c.1 c.2

theorem fProgBB_eq (iB : Hdr → ProgB.InstB) (ev0 ev1 : List FE2 → FE2) (tyF : Hdr → OutBF → List FClaim) :
    fProgBB iB ev0 ev1 tyF = fProgB iB ev0 ev1 tyF := by
  funext x
  unfold fProgBB fProgB fRestBB fRestB
  simp only [fCommitBB_eq, fSpongeBodyBB_eq, fTypedProgBB_eq, fRingPhaseBB_eq, fWhirPBB_eq]

def FBcB (iB : Hdr → ProgB.InstB) (ev0 ev1 : List FE2 → FE2) (tyF : Hdr → OutBF → List FClaim)
    (π : ByteArray) (acc : List NV) : Bool :=
  match fProgBB iB ev0 ev1 tyF (hdrView P17B (hdrBytesB π)) π acc.reverse with
  | some (b, []) => b
  | _ => false

theorem FBcB_eq (iB : Hdr → ProgB.InstB) (ev0 ev1 : List FE2 → FE2) (tyF : Hdr → OutBF → List FClaim) :
    FBcB iB ev0 ev1 tyF = FBc iB ev0 ev1 tyF := by
  funext π acc
  unfold FBcB FBc
  rw [fProgBB_eq]
  rfl

/-! ## Fast factored terminal inner product `DirectDot7` (`128` points, `M_32 = 21`, `V_16 << 58 ms`) -/

section DirectDot7

private theorem fk_add_self' (a : FK) : a + a = 0 := by
  cases a with
  | mk v => show FK.mk (v ^^^ v) = FK.mk 0; rw [UInt64.xor_self]

private theorem fe2_add_self' (a : FE2) : a + a = 0 := by
  cases a with
  | mk re im => show FE2.mk (re + re) (im + im) = FE2.mk 0 0; rw [fk_add_self', fk_add_self']

private theorem fe2_sub_eq_add' (a b : FE2) : a - b = a + b := by
  linear_combination -fe2_add_self' b

private theorem fe2_one_add_one (x : FE2) : (1 : FE2) + x + 1 = x := by
  rw [add_right_comm, fe2_add_self', zero_add]

/-- Specification of the terminal 128-point dot product on `lo ++ cubePtF 7 j ++ hi` (`21` vars). -/
def dot7 (f : List FE2 → FE2) (lo hi s : List FE2) : FE2 :=
  sumR (fun j => f (lo ++ cubePtF 7 j ++ hi) * s.getD j 0) 128

/-- Terminal 128-point dot product on `lo7 ++ cubePtF 7 j ++ hi` (`20` `K`-vars, after factoring `liftTowerF`). -/
def dot7_20 (f : List FE2 → FE2) (lo7 hi s : List FE2) : FE2 :=
  sumR (fun j => f (lo7 ++ cubePtF 7 j ++ hi) * s.getD j 0) 128

private theorem sumR_add_fn (f g : ℕ → FE2) : ∀ n, sumR (fun j => f j + g j) n = sumR f n + sumR g n
  | 0 => by simp [sumR]
  | n + 1 => by rw [sumR, sumR, sumR, sumR_add_fn f g n]; ring

private theorem sumR_mul_left (c : FE2) (f : ℕ → FE2) : ∀ n, sumR (fun j => c * f j) n = c * sumR f n
  | 0 => by simp [sumR]
  | n + 1 => by rw [sumR, sumR, sumR_mul_left c f n, mul_add]

private theorem sumR_zero' : ∀ n, sumR (fun _ => (0 : FE2)) n = 0
  | 0 => rfl
  | n + 1 => by rw [sumR, sumR_zero' n, add_zero]

private theorem dot7_add (f g : List FE2 → FE2) (lo hi s : List FE2) :
    dot7 (fun x => f x + g x) lo hi s = dot7 f lo hi s + dot7 g lo hi s := by
  unfold dot7
  have h : (fun j => (f (lo ++ cubePtF 7 j ++ hi) + g (lo ++ cubePtF 7 j ++ hi)) * s.getD j 0) =
      fun j => f (lo ++ cubePtF 7 j ++ hi) * s.getD j 0 + g (lo ++ cubePtF 7 j ++ hi) * s.getD j 0 :=
    funext fun j => add_mul _ _ _
  rw [h, sumR_add_fn]

private theorem dot7_mul_left (c : FE2) (f : List FE2 → FE2) (lo hi s : List FE2) :
    dot7 (fun x => c * f x) lo hi s = c * dot7 f lo hi s := by
  unfold dot7
  have h : (fun j => c * f (lo ++ cubePtF 7 j ++ hi) * s.getD j 0) =
      fun j => c * (f (lo ++ cubePtF 7 j ++ hi) * s.getD j 0) :=
    funext fun j => mul_assoc _ _ _
  rw [h, sumR_mul_left]

private theorem dot7_congr {f g : List FE2 → FE2} {lo hi s : List FE2}
    (h : ∀ j < 128, f (lo ++ cubePtF 7 j ++ hi) = g (lo ++ cubePtF 7 j ++ hi)) :
    dot7 f lo hi s = dot7 g lo hi s :=
  sumR_congr' _ _ 128 fun j hj => by rw [h j hj]

private theorem dot7_20_add (f g : List FE2 → FE2) (lo7 hi s : List FE2) :
    dot7_20 (fun x => f x + g x) lo7 hi s = dot7_20 f lo7 hi s + dot7_20 g lo7 hi s := by
  unfold dot7_20
  have h : (fun j => (f (lo7 ++ cubePtF 7 j ++ hi) + g (lo7 ++ cubePtF 7 j ++ hi)) * s.getD j 0) =
      fun j => f (lo7 ++ cubePtF 7 j ++ hi) * s.getD j 0 + g (lo7 ++ cubePtF 7 j ++ hi) * s.getD j 0 :=
    funext fun j => add_mul _ _ _
  rw [h, sumR_add_fn]

private theorem dot7_20_mul_left (c : FE2) (f : List FE2 → FE2) (lo7 hi s : List FE2) :
    dot7_20 (fun x => c * f x) lo7 hi s = c * dot7_20 f lo7 hi s := by
  unfold dot7_20
  have h : (fun j => c * f (lo7 ++ cubePtF 7 j ++ hi) * s.getD j 0) =
      fun j => c * (f (lo7 ++ cubePtF 7 j ++ hi) * s.getD j 0) :=
    funext fun j => mul_assoc _ _ _
  rw [h, sumR_mul_left]

private theorem dot7_20_congr {f g : List FE2 → FE2} {lo7 hi s : List FE2}
    (h : ∀ j < 128, f (lo7 ++ cubePtF 7 j ++ hi) = g (lo7 ++ cubePtF 7 j ++ hi)) :
    dot7_20 f lo7 hi s = dot7_20 g lo7 hi s :=
  sumR_congr' _ _ 128 fun j hj => by rw [h j hj]

private theorem dot7_20_list_sum {α : Type} (xs : List α) (F : α → List FE2 → FE2) (lo7 hi s : List FE2) :
    dot7_20 (fun x => (xs.map fun a => F a x).sum) lo7 hi s = (xs.map fun a => dot7_20 (F a) lo7 hi s).sum := by
  induction xs with
  | nil =>
    simp only [List.map_nil, List.sum_nil, dot7_20, zero_mul]
    exact sumR_zero' 128
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [dot7_20_add, ih]

private theorem dot7_liftTowerF (c : FClaim) (lo hi s : List FE2) (hlo : lo.length = 8) :
    dot7 (liftTowerF c).f lo hi s = m2B (1 + betaFE2 + lo.headD 0) (dot7_20 c.f lo.tail hi s) := by
  cases lo with
  | nil => simp at hlo
  | cons x0 lo7 =>
    simp only [liftTowerF, dot7, dot7_20, List.cons_append, List.headD_cons, List.tail_cons, m2B_mul]
    rw [← sumR_mul_left]
    refine sumR_congr' _ _ 128 fun j _ => by ring

private theorem alphasF_length : ∀ (n : ℕ) (rs : List RndF), (alphasF n rs).length = n
  | 0, _ => rfl
  | n + 1, rs => by simp [alphasF, alphasF_length n rs.tail]

private theorem cubePtF_length (k j : ℕ) : (cubePtF k j).length = k := by
  simp [cubePtF]

private theorem cubePtF_eq_bitsF : ∀ (k j : ℕ), cubePtF k j = (bitsF j k : List FE2)
  | 0, _ => rfl
  | k + 1, j => by
    rw [cubePtF, List.ofFn_succ, bitsF]
    congr 1
    · simp only [Fin.val_zero, Nat.testBit_zero]
      by_cases h : j % 2 = 1 <;> simp [h]
    · rw [← cubePtF_eq_bitsF k (j / 2), cubePtF]
      refine congrArg List.ofFn (funext fun i => ?_)
      simp only [Fin.val_succ, Nat.testBit_succ]

private theorem cubePtF_split (a b hi lo : ℕ) (hlo : lo < 2 ^ a) :
    cubePtF (a + b) (2 ^ a * hi + lo) = cubePtF a lo ++ cubePtF b hi := by
  induction a generalizing lo with
  | zero =>
    have h0 : lo = 0 := by omega
    subst h0
    simp [cubePtF_eq_bitsF, bitsF]
  | succ a ih =>
    rw [Nat.succ_add, cubePtF_eq_bitsF, bitsF, cubePtF_eq_bitsF, bitsF, List.cons_append]
    have hpow : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [pow_succ, mul_comm]
    have hmod : (2 ^ (a + 1) * hi + lo) % 2 = lo % 2 := by rw [hpow, mul_assoc]; omega
    have hdiv : (2 ^ (a + 1) * hi + lo) / 2 = 2 ^ a * hi + lo / 2 := by rw [hpow, mul_assoc]; omega
    rw [hmod, hdiv]
    congr 1
    rw [← cubePtF_eq_bitsF, ← cubePtF_eq_bitsF]
    exact ih (lo / 2) (by rw [hpow] at hlo; omega)

private theorem padFB_of_len21 (y : List FE2) (hy : y.length = 21) : padFB y = y := by
  apply List.ext_getElem (by simp [padFB, hy])
  intro i hi _
  simp only [padFB, List.getElem_ofFn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  rfl

private theorem getD_toArray (s : List FE2) (i : ℕ) : s.toArray.getD i 0 = s.getD i 0 := by
  rw [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, ← Array.getElem?_toList]

private theorem getD_ofFn {α : Type} (n : ℕ) (f : Fin n → α) (d : α) (i : ℕ) (hi : i < n) :
    (Array.ofFn (n := n) f).getD i d = f ⟨i, hi⟩ := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp [hi]), Array.getElem_ofFn]; rfl

private theorem list_range_sum_eq_finset {f : ℕ → FE2} : ∀ n, ((List.range n).map f).sum = ∑ z ∈ range n, f z
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      list_range_sum_eq_finset n, Finset.sum_range_succ]

/-! ### Register-only 7-variable Array MLE/Nov folds (`mleFold7`, `novFold7`) & `foldHalve` -/

@[inline] def mleStep (y a b : FE2) : FE2 := a + m2B y (b + a)

def mleFold4 (y0 y1 y2 y3 : FE2) (off : ℕ) (sA : Array FE2) : FE2 :=
  let a0 := mleStep y0 (sA.getD off 0) (sA.getD (off + 1) 0)
  let a1 := mleStep y0 (sA.getD (off + 2) 0) (sA.getD (off + 3) 0)
  let b0 := mleStep y1 a0 a1
  let a2 := mleStep y0 (sA.getD (off + 4) 0) (sA.getD (off + 5) 0)
  let a3 := mleStep y0 (sA.getD (off + 6) 0) (sA.getD (off + 7) 0)
  let b1 := mleStep y1 a2 a3
  let c0 := mleStep y2 b0 b1
  let a4 := mleStep y0 (sA.getD (off + 8) 0) (sA.getD (off + 9) 0)
  let a5 := mleStep y0 (sA.getD (off + 10) 0) (sA.getD (off + 11) 0)
  let b2 := mleStep y1 a4 a5
  let a6 := mleStep y0 (sA.getD (off + 12) 0) (sA.getD (off + 13) 0)
  let a7 := mleStep y0 (sA.getD (off + 14) 0) (sA.getD (off + 15) 0)
  let b3 := mleStep y1 a6 a7
  let c1 := mleStep y2 b2 b3
  mleStep y3 c0 c1

-- The seventh coordinate of the W point is one. Delay evaluation of
-- the lower half so that projections at this endpoint only fold 64 values.
@[inline] private def mleLast (y : FE2) (lower : Unit → FE2) (upper : FE2) : FE2 :=
  if y = 1 then upper else mleStep y (lower ()) upper

private theorem mleLast_eq (y : FE2) (lower : Unit → FE2) (upper : FE2) :
    mleLast y lower upper = mleStep y (lower ()) upper := by
  unfold mleLast
  split
  · subst y
    rw [mleStep, m2B_mul, one_mul, add_comm upper, ← add_assoc,
      ← fe2_sub_eq_add' (lower ()) (lower ()), sub_self, zero_add]
  · rfl

def mleFold7 (y : List FE2) (sA : Array FE2) : FE2 :=
  let (y0, r1) := match y with | a :: t => (a, t) | [] => (0, [])
  let (y1, r2) := match r1 with | a :: t => (a, t) | [] => (0, [])
  let (y2, r3) := match r2 with | a :: t => (a, t) | [] => (0, [])
  let (y3, r4) := match r3 with | a :: t => (a, t) | [] => (0, [])
  let (y4, r5) := match r4 with | a :: t => (a, t) | [] => (0, [])
  let (y5, r6) := match r5 with | a :: t => (a, t) | [] => (0, [])
  let y6 := match r6 with | a :: _ => a | [] => 0
  let p2 := mleStep y4 (mleFold4 y0 y1 y2 y3 64 sA) (mleFold4 y0 y1 y2 y3 80 sA)
  let p3 := mleStep y4 (mleFold4 y0 y1 y2 y3 96 sA) (mleFold4 y0 y1 y2 y3 112 sA)
  let q1 := mleStep y5 p2 p3
  mleLast y6 (fun _ =>
    let p0 := mleStep y4 (mleFold4 y0 y1 y2 y3 0 sA) (mleFold4 y0 y1 y2 y3 16 sA)
    let p1 := mleStep y4 (mleFold4 y0 y1 y2 y3 32 sA) (mleFold4 y0 y1 y2 y3 48 sA)
    mleStep y5 p0 p1) q1

def mleFoldA (y : List FE2) : ℕ → ℕ → Array FE2 → FE2
  | 0, off, sA => sA.getD off 0
  | k + 1, off, sA =>
    let a := mleFoldA y k off sA
    let b := mleFoldA y k (off + (1 <<< k)) sA
    a + m2B (y.getD k 0) (b - a)

private theorem mleFold4_eq (y : List FE2) (off : ℕ) (sA : Array FE2) :
    mleFold4 (y.getD 0 0) (y.getD 1 0) (y.getD 2 0) (y.getD 3 0) off sA = mleFoldA y 4 off sA := by
  simp only [mleFold4, mleFoldA, mleStep, fe2_sub_eq_add',
    show (1 <<< 0 : ℕ) = 1 from rfl, show (1 <<< 1 : ℕ) = 2 from rfl,
    show (1 <<< 2 : ℕ) = 4 from rfl, show (1 <<< 3 : ℕ) = 8 from rfl, Nat.add_assoc]

private theorem mleFold7_eq (y : List FE2) (sA : Array FE2) :
    mleFold7 y sA = mleFoldA y 7 0 sA := by
  have htail : ∀ (l : List FE2) (k : ℕ), l.tail.getD k 0 = l.getD (k + 1) 0 := fun l k => by
    cases l <;> rfl
  have hstep : ∀ k off, mleFoldA y (k + 1) off sA =
      mleStep (y.getD k 0) (mleFoldA y k off sA) (mleFoldA y k (off + (1 <<< k)) sA) :=
    fun _ _ => by simp only [mleFoldA, mleStep, fe2_sub_eq_add']
  unfold mleFold7
  dsimp only
  rw [mleLast_eq]
  simp only [show ∀ l : List FE2, (match l with | a :: t => (a, t) | [] => ((0 : FE2), [])).1 = l.getD 0 0 from
      fun l => by cases l <;> rfl,
    show ∀ l : List FE2, (match l with | a :: t => (a, t) | [] => ((0 : FE2), [])).2 = l.tail from
      fun l => by cases l <;> rfl,
    show ∀ l : List FE2, (match l with | a :: _ => a | [] => (0 : FE2)) = l.getD 0 0 from
      fun l => by cases l <;> rfl,
    htail, Nat.reduceAdd, mleFold4_eq,
    hstep 6, hstep 5, hstep 4,
    show (1 <<< 4 : ℕ) = 16 from rfl, show (1 <<< 5 : ℕ) = 32 from rfl,
    show (1 <<< 6 : ℕ) = 64 from rfl, Nat.zero_add]

def foldHalve (y : FE2) (half : ℕ) (a : Array FE2) : Array FE2 :=
  Array.ofFn (n := half) fun u =>
    let v0 := a.getD (2 * u.1) 0
    let v1 := a.getD (2 * u.1 + 1) 0
    v0 + m2B y (v1 + v0)

private theorem getD_foldHalve (y : FE2) (half u : ℕ) (a : Array FE2) (hu : u < half) :
    (foldHalve y half a).getD u 0 = a.getD (2 * u) 0 + y * (a.getD (2 * u + 1) 0 + a.getD (2 * u) 0) := by
  unfold foldHalve
  rw [getD_ofFn half _ 0 u hu]
  dsimp only
  rw [m2B_mul]

private theorem sumR_foldHalve (y : FE2) (k : ℕ) (ys : List FE2) (a : Array FE2) :
    sumR (fun j => a.getD j 0 * eqBitsF (k + 1) j (y :: ys)) (2 ^ (k + 1)) =
      sumR (fun u => (foldHalve y (2 ^ k) a).getD u 0 * eqBitsF k u ys) (2 ^ k) := by
  have heq_even : ∀ u, eqBitsF (k + 1) (2 * u) (y :: ys) = (1 - y) * eqBitsF k u ys := by
    intro u; unfold eqBitsF; rw [prodLF]
    have hb0 : (2 * u).testBit 0 = false := by simp [Nat.testBit_zero]
    simp only [hb0, Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons]
    refine congrArg (_ * ·) (prodLF_congr' k _ _ (fun i _ X => ?_) ys)
    rw [Nat.testBit_succ, Nat.mul_div_cancel_left u (by norm_num)]
  have heq_odd : ∀ u, eqBitsF (k + 1) (2 * u + 1) (y :: ys) = y * eqBitsF k u ys := by
    intro u; unfold eqBitsF; rw [prodLF]
    have hb0 : (2 * u + 1).testBit 0 = true := by simp [Nat.testBit_zero]
    simp only [hb0, ↓reduceIte, List.headD_cons, List.tail_cons]
    refine congrArg (_ * ·) (prodLF_congr' k _ _ (fun i _ X => ?_) ys)
    rw [Nat.testBit_succ, show (2 * u + 1) / 2 = u by omega]
  have hstep : ∀ (g : ℕ → FE2) (n : ℕ), sumR g (2 * n) = sumR (fun u => g (2 * u) + g (2 * u + 1)) n := by
    intro g n
    induction n with
    | zero => rfl
    | succ n ih => rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, sumR, sumR, sumR, ih]; ring
  rw [pow_succ, mul_comm (2 ^ k) 2, hstep]
  refine sumR_congr' _ _ (2 ^ k) fun u hu => ?_
  rw [heq_even u, heq_odd u, getD_foldHalve y (2 ^ k) u a hu, fe2_sub_eq_add']
  ring

private theorem eqAtF_eq_eqPtFB_bitsF' : ∀ (xs : List FE2) (n : ℕ),
    eqAtF xs n = eqPtFB (bitsF n xs.length) xs
  | [], _ => rfl
  | x :: xs, n => by
    rw [List.length_cons, eqAtF_succ, bitsF, eqPtFB, m2B_mul, eqAtF_eq_eqPtFB_bitsF' xs (n / 2)]
    congr 1
    by_cases h : n % 2 = 1
    · simp only [h, ↓reduceIte]; rw [fe2_add_self', zero_add]
    · simp only [h, ↓reduceIte]; ring

private theorem eqPtFB_cubePtF (k j : ℕ) (q : List FE2) (hq : q.length = k) :
    eqPtFB q (cubePtF k j) = eqBitsF k j q := by
  have go : ∀ (n off : ℕ) (l : List FE2), l.length = n →
      eqPtFB l (List.ofFn fun i : Fin n => if j.testBit (off + i.1) then (1 : FE2) else 0) =
      prodLF (fun i X => if j.testBit (off + i) then X else 1 - X) n l := by
    intro n
    induction n with
    | zero => intro off l hl; cases l with | nil => rfl | cons _ _ => simp at hl
    | succ n ih =>
      intro off l hl
      cases l with
      | nil => simp at hl
      | cons x xs =>
        rw [List.ofFn_succ, eqPtFB, m2B_mul, prodLF]
        simp only [Fin.val_zero, Fin.val_succ, Nat.add_zero, List.headD_cons, List.tail_cons]
        have h1 : (1 + x + if j.testBit off then (1 : FE2) else 0) = if j.testBit off then x else 1 - x := by
          cases j.testBit off
          · simp [fe2_sub_eq_add']
          · simp only [↓reduceIte]; exact fe2_one_add_one x
        refine congrArg₂ (· * ·) h1 ?_
        have hfn1 : (List.ofFn fun i : Fin n => if j.testBit (off + (i.1 + 1)) then (1 : FE2) else 0) =
            (List.ofFn fun i : Fin n => if j.testBit (off + 1 + i.1) then (1 : FE2) else 0) :=
          congrArg List.ofFn (funext fun i => by rw [show off + (i.1 + 1) = off + 1 + i.1 by omega])
        rw [hfn1, ih (off + 1) xs (by simpa using hl)]
        exact prodLF_congr' n _ _ (fun i _ X => by rw [show off + 1 + i = off + (i + 1) by omega]) _
  simpa only [Nat.zero_add, cubePtF, eqBitsF] using go k 0 q hq

private theorem sumR_eqBitsF_bitsF (k m : ℕ) (a : Array FE2) :
    sumR (fun u => a.getD u 0 * eqBitsF k u (bitsF m k)) (2 ^ k) = a.getD (m % 2 ^ k) 0 := by
  have h1 : ∀ u < 2 ^ k, eqBitsF k u (bitsF m k) = if u = m % 2 ^ k then 1 else 0 := by
    intro u hu
    have heq : eqAtF (cubePtF k u) m = eqPtFB (bitsF m k) (cubePtF k u) := by
      simpa only [cubePtF_length] using eqAtF_eq_eqPtFB_bitsF' (cubePtF k u) m
    rw [← eqPtFB_cubePtF k u (bitsF m k) (bitsF_length m k), ← heq,
      cubePtF_eq_bitsF, eqAtF_mod (bitsF u k) m, bitsF_length,
      eqAtF_bitsF_lt hu (Nat.mod_lt m (by positivity))]
    simp only [eq_comm]
  rw [sumR_congr' _ (fun u => a.getD u 0 * if u = m % 2 ^ k then 1 else 0) (2 ^ k) (fun u hu => by rw [h1 u hu]),
    sumR_eq_sum', Finset.sum_eq_single (m % 2 ^ k)]
  · simp
  · intro u _ hne; simp [hne]
  · intro hmem; exfalso; exact hmem (Finset.mem_range.mpr (Nat.mod_lt m (by positivity)))

def foldHalveN : List FE2 → ℕ → Array FE2 → Array FE2
  | [], _, a => a
  | y :: ys, half, a => foldHalveN ys (half / 2) (foldHalve y half a)

private theorem sumR_foldHalveN : ∀ (ys : List FE2) (k : ℕ) (zs : List FE2) (a : Array FE2),
    sumR (fun j => a.getD j 0 * eqBitsF (ys.length + k) j (ys ++ zs)) (2 ^ (ys.length + k)) =
      sumR (fun u => (foldHalveN ys (2 ^ (ys.length + k - 1)) a).getD u 0 * eqBitsF k u zs) (2 ^ k)
  | [], k, zs, a => by simp [foldHalveN]
  | y :: ys, k, zs, a => by
    simp only [List.length_cons, List.cons_append, foldHalveN]
    have hpow : ys.length + 1 + k - 1 = ys.length + k := by omega
    rw [hpow, show ys.length + 1 + k = (ys.length + k) + 1 by omega, sumR_foldHalve]
    cases ys with
    | nil => simp [foldHalveN]
    | cons y2 ys2 =>
      have hdiv : 2 ^ ((y2 :: ys2).length + k) / 2 = 2 ^ ((y2 :: ys2).length + k - 1) := by
        simp only [List.length_cons]
        rw [show ys2.length + 1 + k = (ys2.length + k) + 1 by omega, pow_succ,
          Nat.mul_div_cancel _ (by norm_num)]
        simp
      rw [hdiv]
      exact sumR_foldHalveN (y2 :: ys2) k zs (foldHalve y (2 ^ ((y2 :: ys2).length + k)) a)

private theorem getD_toArray_eq_headD_drop (s : List FE2) (off : ℕ) :
    s.toArray.getD off 0 = (s.drop off).headD 0 := by
  rw [getD_toArray, List.getD_eq_getElem?_getD]
  cases h : s[off]? with
  | none =>
    have hle : s.length ≤ off := List.getElem?_eq_none_iff.mp h
    rw [List.drop_eq_nil_of_le hle]; rfl
  | some v =>
    have hlt : off < s.length := by
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at h; cases h
    have hv : s[off] = v := by rw [List.getElem?_eq_getElem hlt] at h; exact Option.some.inj h
    rw [List.drop_eq_getElem_cons hlt, hv]; rfl

theorem mleFoldA_eq (y : List FE2) : ∀ (k off : ℕ) (s : List FE2),
    mleFoldA y k off s.toArray = mleFoldB y k (s.drop off)
  | 0, off, s => getD_toArray_eq_headD_drop s off
  | k + 1, off, s => by
    rw [mleFoldA, mleFoldB, mleFoldA_eq y k off s, mleFoldA_eq y k (off + (1 <<< k)) s,
      List.drop_drop, Nat.add_comm]

@[inline] def fe2MulKR (a : FE2) (k rk : UInt64) : FE2 :=
  let ar := a.re.val
  let ai := a.im.val
  ⟨⟨FK.reduce (bmul64 ar k) (rev64 (bmul64 (rev64 ar) rk) >>> 1)⟩,
   ⟨FK.reduce (bmul64 ai k) (rev64 (bmul64 (rev64 ai) rk) >>> 1)⟩⟩

theorem fe2MulKR_eq (a : FE2) (k : FK) : fe2MulKR a k.val (rev64 k.val) = FE2.mulK a k := by
  unfold fe2MulKR FE2.mulK
  simp only [HMul.hMul, Mul.mul, Lvm.FK.mul, bmul64_eq_lo, clmul64_hi_eq]

def novFold4 (w0 w1 w2 w3 rw0 rw1 rw2 rw3 : UInt64) (off : ℕ) (sA : Array FE2) : FE2 :=
  let a0 := sA.getD off 0 + fe2MulKR (sA.getD (off + 1) 0) w0 rw0
  let a1 := sA.getD (off + 2) 0 + fe2MulKR (sA.getD (off + 3) 0) w0 rw0
  let b0 := a0 + fe2MulKR a1 w1 rw1
  let a2 := sA.getD (off + 4) 0 + fe2MulKR (sA.getD (off + 5) 0) w0 rw0
  let a3 := sA.getD (off + 6) 0 + fe2MulKR (sA.getD (off + 7) 0) w0 rw0
  let b1 := a2 + fe2MulKR a3 w1 rw1
  let c0 := b0 + fe2MulKR b1 w2 rw2
  let a4 := sA.getD (off + 8) 0 + fe2MulKR (sA.getD (off + 9) 0) w0 rw0
  let a5 := sA.getD (off + 10) 0 + fe2MulKR (sA.getD (off + 11) 0) w0 rw0
  let b2 := a4 + fe2MulKR a5 w1 rw1
  let a6 := sA.getD (off + 12) 0 + fe2MulKR (sA.getD (off + 13) 0) w0 rw0
  let a7 := sA.getD (off + 14) 0 + fe2MulKR (sA.getD (off + 15) 0) w0 rw0
  let b3 := a6 + fe2MulKR a7 w1 rw1
  let c1 := b2 + fe2MulKR b3 w2 rw2
  c0 + fe2MulKR c1 w3 rw3

def novFold7 (W : List FK) (sA : Array FE2) : FE2 :=
  let (w0, r1) := match W with | a :: t => (a, t) | [] => (0, [])
  let (w1, r2) := match r1 with | a :: t => (a, t) | [] => (0, [])
  let (w2, r3) := match r2 with | a :: t => (a, t) | [] => (0, [])
  let (w3, r4) := match r3 with | a :: t => (a, t) | [] => (0, [])
  let (w4, r5) := match r4 with | a :: t => (a, t) | [] => (0, [])
  let (w5, r6) := match r5 with | a :: t => (a, t) | [] => (0, [])
  let w6 := match r6 with | a :: _ => a | [] => 0
  let k0 := w0.val; let k1 := w1.val; let k2 := w2.val; let k3 := w3.val
  let k4 := w4.val; let k5 := w5.val; let k6 := w6.val
  let rw0 := rev64 k0; let rw1 := rev64 k1; let rw2 := rev64 k2; let rw3 := rev64 k3
  let rw4 := rev64 k4; let rw5 := rev64 k5; let rw6 := rev64 k6
  let p0 := novFold4 k0 k1 k2 k3 rw0 rw1 rw2 rw3 0 sA + fe2MulKR (novFold4 k0 k1 k2 k3 rw0 rw1 rw2 rw3 16 sA) k4 rw4
  let p1 := novFold4 k0 k1 k2 k3 rw0 rw1 rw2 rw3 32 sA + fe2MulKR (novFold4 k0 k1 k2 k3 rw0 rw1 rw2 rw3 48 sA) k4 rw4
  let q0 := p0 + fe2MulKR p1 k5 rw5
  let p2 := novFold4 k0 k1 k2 k3 rw0 rw1 rw2 rw3 64 sA + fe2MulKR (novFold4 k0 k1 k2 k3 rw0 rw1 rw2 rw3 80 sA) k4 rw4
  let p3 := novFold4 k0 k1 k2 k3 rw0 rw1 rw2 rw3 96 sA + fe2MulKR (novFold4 k0 k1 k2 k3 rw0 rw1 rw2 rw3 112 sA) k4 rw4
  let q1 := p2 + fe2MulKR p3 k5 rw5
  q0 + fe2MulKR q1 k6 rw6

def novFoldA (W : List FK) : ℕ → ℕ → Array FE2 → FE2
  | 0, off, sA => sA.getD off 0
  | k + 1, off, sA =>
    novFoldA W k off sA + FE2.mulK (novFoldA W k (off + (1 <<< k)) sA) (W.getD k 0)

private theorem novFold4_eq (W : List FK) (off : ℕ) (sA : Array FE2) :
    novFold4 (W.getD 0 0).val (W.getD 1 0).val (W.getD 2 0).val (W.getD 3 0).val
        (rev64 (W.getD 0 0).val) (rev64 (W.getD 1 0).val) (rev64 (W.getD 2 0).val) (rev64 (W.getD 3 0).val)
        off sA = novFoldA W 4 off sA := by
  simp only [novFold4, novFoldA, fe2MulKR_eq,
    show (1 <<< 0 : ℕ) = 1 from rfl, show (1 <<< 1 : ℕ) = 2 from rfl,
    show (1 <<< 2 : ℕ) = 4 from rfl, show (1 <<< 3 : ℕ) = 8 from rfl, Nat.add_assoc]

private theorem novFold7_eq (W : List FK) (sA : Array FE2) :
    novFold7 W sA = novFoldA W 7 0 sA := by
  have htail : ∀ (l : List FK) (k : ℕ), l.tail.getD k 0 = l.getD (k + 1) 0 := fun l k => by
    cases l <;> rfl
  have hstep : ∀ k off, novFoldA W (k + 1) off sA =
      novFoldA W k off sA + FE2.mulK (novFoldA W k (off + (1 <<< k)) sA) (W.getD k 0) :=
    fun _ _ => rfl
  unfold novFold7
  dsimp only
  simp only [fe2MulKR_eq,
    show ∀ l : List FK, (match l with | a :: t => (a, t) | [] => ((0 : FK), [])).1 = l.getD 0 0 from
      fun l => by cases l <;> rfl,
    show ∀ l : List FK, (match l with | a :: t => (a, t) | [] => ((0 : FK), [])).2 = l.tail from
      fun l => by cases l <;> rfl,
    show ∀ l : List FK, (match l with | a :: _ => a | [] => (0 : FK)) = l.getD 0 0 from
      fun l => by cases l <;> rfl,
    htail, Nat.reduceAdd, novFold4_eq,
    hstep 6, hstep 5, hstep 4,
    show (1 <<< 4 : ℕ) = 16 from rfl, show (1 <<< 5 : ℕ) = 32 from rfl,
    show (1 <<< 6 : ℕ) = 64 from rfl, Nat.zero_add]

theorem novFoldA_eq (W : List FK) : ∀ (k off : ℕ) (s : List FE2),
    novFoldA W k off s.toArray = novFoldB W k (s.drop off)
  | 0, off, s => getD_toArray_eq_headD_drop s off
  | k + 1, off, s => by
    rw [novFoldA, novFoldB, novFoldA_eq W k off s, novFoldA_eq W k (off + (1 <<< k)) s,
      List.drop_drop, Nat.add_comm]

/-! ### Glue dot products (`glueDot7`) -/

private theorem prodLF_add (a : ℕ → FE2 → FE2) : ∀ (m n : ℕ) (y : List FE2),
    prodLF a (m + n) y = prodLF a m y * prodLF (fun i => a (m + i)) n (y.drop m)
  | 0, n, y => by simp [prodLF]
  | m + 1, n, y => by
    rw [Nat.succ_add, prodLF, prodLF, prodLF_add (fun i => a (i + 1)) m n y.tail, mul_assoc]
    congr 1
    have hdrop : y.tail.drop m = y.drop (m + 1) := by cases y <;> simp [List.drop_succ_cons]
    have hfn : (fun i => a (m + i + 1)) = (fun i => a (m + 1 + i)) := funext fun i => by congr 1; omega
    rw [hdrop, hfn]

private theorem prodLF_append_left (a : ℕ → FE2 → FE2) : ∀ (m : ℕ) (p q : List FE2),
    p.length = m → prodLF a m (p ++ q) = prodLF a m p
  | 0, [], _, _ => rfl
  | m + 1, x :: p, q, hp => by
    simp only [List.cons_append, prodLF, List.headD_cons, List.tail_cons]
    rw [prodLF_append_left _ m p q (by simpa using hp)]

private theorem eqLF_append (a b : ℕ) (z p q : List FE2) (hp : p.length = a) :
    eqLF (a + b) z (p ++ q) = eqLF a z p * eqLF b (z.drop a) q := by
  unfold eqLF
  rw [prodLF_add, prodLF_append_left _ a p q hp, List.drop_left' hp]
  congr 1
  refine prodLF_congr' b _ _ (fun i _ X => ?_) q
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

private theorem eqLF_cubePtF (k j : ℕ) (z : List FE2) :
    eqLF k z (cubePtF k j) = eqBitsF k j z := by
  unfold eqLF eqBitsF
  have go : ∀ (n off : ℕ),
      prodLF (fun i X => z.getD (off + i) 0 * X + (1 - z.getD (off + i) 0) * (1 - X)) n
        (List.ofFn fun i : Fin n => if j.testBit (off + i.1) then (1 : FE2) else 0) =
      prodLF (fun i X => if j.testBit (off + i) then X else 1 - X) n (z.drop off) := by
    intro n
    induction n with
    | zero => intro off; rfl
    | succ n ih =>
      intro off
      rw [List.ofFn_succ, prodLF, prodLF]
      have hhd : (z.drop off).headD 0 = z.getD off 0 := by
        rw [← getD_toArray_eq_headD_drop, getD_toArray]
      have htl : (z.drop off).tail = z.drop (off + 1) := by rw [List.tail_drop]
      simp only [List.headD_cons, List.tail_cons, Nat.add_zero, Fin.val_zero, Fin.val_succ, hhd, htl]
      have h1 : (z.getD off 0 * (if j.testBit off then (1 : FE2) else 0) +
          (1 - z.getD off 0) * (1 - if j.testBit off then (1 : FE2) else 0)) =
          if j.testBit off then z.getD off 0 else 1 - z.getD off 0 := by
        cases j.testBit off <;> simp
      refine congrArg₂ (· * ·) h1 ?_
      have hfn3 : (List.ofFn fun i : Fin n => if j.testBit (off + (i.1 + 1)) then (1 : FE2) else 0) =
          (List.ofFn fun i : Fin n => if j.testBit (off + 1 + i.1) then (1 : FE2) else 0) :=
        congrArg List.ofFn (funext fun i => by rw [show off + (i.1 + 1) = off + 1 + i.1 by omega])
      rw [hfn3]
      refine (prodLF_congr' n _ _ (fun i _ X => by rw [show off + (i + 1) = off + 1 + i by omega]) _).trans ?_
      rw [ih (off + 1)]
      exact prodLF_congr' n _ _ (fun i _ X => by rw [show off + 1 + i = off + (i + 1) by omega]) _
  simpa only [Nat.zero_add, List.drop_zero, cubePtF] using go k 0

private theorem colGoB_append : ∀ (a b : ℕ) (W : List FK) (p q : List FE2),
    p.length = a → colGoB (a + b) W (p ++ q) = colGoB a W p * colGoB b (W.drop a) q
  | 0, b, W, [], q, _ => by simp [colGoB]
  | a + 1, b, W, x :: p, q, hp => by
    rw [Nat.succ_add, List.cons_append, colGoB, colGoB, m2B_mul, m2B_mul]
    simp only [List.headD_cons, List.tail_cons]
    rw [colGoB_append a b W.tail p q (by simpa using hp), mul_assoc]
    have hdrop : W.tail.drop a = W.drop (a + 1) := by cases W <;> simp [List.drop_succ_cons]
    rw [hdrop]

private theorem colGoB_cubePtF (k j : ℕ) (W : List FK) :
    colGoB k W (cubePtF k j) = FE2.ofK (novN W j k) := by
  rw [colGoB_eq, colGo_eq]
  unfold V.colLF
  have go : ∀ (n : ℕ),
      prodLF (fun i X => (1 - X) + FE2.mulK X (W.getD i 0)) n (cubePtF n j) = FE2.ofK (novN W j n) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [prodLF_snoc', novN]
      have hpre : prodLF (fun i X => (1 - X) + FE2.mulK X (W.getD i 0)) n (cubePtF (n + 1) j) =
          prodLF (fun i X => (1 - X) + FE2.mulK X (W.getD i 0)) n (cubePtF n j) := by
        have hlen : (cubePtF n j).length = n := cubePtF_length n j
        have htake : (cubePtF (n + 1) j).take n = cubePtF n j := by
          apply List.ext_getElem (by simp [cubePtF])
          intro i hi _; simp only [cubePtF, List.getElem_take, List.getElem_ofFn]
        have hsplit : cubePtF (n + 1) j = cubePtF n j ++ (cubePtF (n + 1) j).drop n := by
          rw [← htake, List.take_append_drop]
        rw [hsplit, prodLF_append_left _ n _ _ hlen]
      rw [hpre, ih]
      have hlast : (cubePtF (n + 1) j).getD n 0 = if j.testBit n then 1 else 0 := by
        rw [cubePtF, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp), List.getElem_ofFn]; rfl
      rw [hlast]
      cases j.testBit n
      · simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, fe2MulK_eq, zero_mul, add_zero, mul_one]
      · simp only [↓reduceIte, sub_self, zero_add, fe2MulK_eq, one_mul, ← FE2.algebraMap_eq_ofK, map_mul]
  exact go k

private theorem psum_linear (lam : FE2) (F : ℕ → ℕ → FE2) (s : List FE2) (N : ℕ) : ∀ t,
    sumR (fun j => (psum lam (fun k => F k j) t).1 * s.getD j 0) N =
      (psum lam (fun k => sumR (fun j => F k j * s.getD j 0) N) t).1 ∧
    ∀ j, (psum lam (fun k => F k j) t).2 = (psum lam (fun k => sumR (fun j => F k j * s.getD j 0) N) t).2
  | 0 => ⟨by simp [psum, sumR_zero'], fun _ => rfl⟩
  | t + 1 => by
    obtain ⟨h1, h2⟩ := psum_linear lam F s N t
    refine ⟨?_, fun j => by simp only [psum, h2 j]⟩
    simp only [psum, add_mul, sumR_add_fn, h1]
    refine congrArg (_ + ·) ?_
    have hpow : (fun j => (psum lam (fun k => F k j) t).2 * F t j * s.getD j 0) =
        fun j => (psum lam (fun k => sumR (fun j => F k j * s.getD j 0) N) t).2 * (F t j * s.getD j 0) :=
      funext fun j => by rw [h2 j, mul_assoc]
    rw [hpow, sumR_mul_left]

def psumB (lam : FE2) (f : ℕ → FE2) : ℕ → FE2 × FE2
  | 0 => (0, m2B lam lam)
  | n + 1 => let r := psumB lam f n; (r.1 + m2B r.2 (f n), m2B r.2 lam)

private theorem psumB_eq (lam : FE2) (f : ℕ → FE2) : ∀ n, psumB lam f n = psum lam f n
  | 0 => by simp [psumB, psum, m2B_mul]
  | n + 1 => by simp [psumB, psum, psumB_eq lam f n, m2B_mul]

def eqLFB : ℕ → List FE2 → List FE2 → FE2
  | 0, _, _ => 1
  | n + 1, z, y => m2B (1 + z.headD 0 + y.headD 0) (eqLFB n z.tail y.tail)

private theorem eqLFB_eq : ∀ (n : ℕ) (z y : List FE2), eqLFB n z y = eqLF n z y
  | 0, _, _ => rfl
  | n + 1, z, y => by
    unfold eqLFB eqLF
    rw [prodLF, m2B_mul, eqLFB_eq n z.tail y.tail]
    have hhd : z.headD 0 = z.getD 0 0 := by cases z <;> rfl
    have htl : ∀ i, z.tail.getD i 0 = z.getD (i + 1) 0 := fun i => by cases z <;> rfl
    have hterm : 1 + z.headD 0 + y.headD 0 = z.getD 0 0 * y.headD 0 + (1 - z.getD 0 0) * (1 - y.headD 0) := by
      rw [hhd, fe2_sub_eq_add', fe2_sub_eq_add']
      exact (eqPt_term (z.getD 0 0) (y.headD 0)).symm
    refine congrArg₂ (· * ·) hterm ?_
    unfold eqLF
    exact prodLF_congr' n _ _ (fun i _ X => by rw [htl i]) y.tail

/-- Factored `glueFB2` terminal dot product (L0: `a = 8, t = 22`; L1: `a = 4, t = 17`). -/
def glueDot7 (a t : ℕ) (zv : List FE2) (lam : FE2) (pk : ℕ → ℕ) (pre : List FE2) (sA : Array FE2) : FE2 :=
  let e1 := m2B (eqLFB a zv pre) (mleFold7 (zv.drop a) sA)
  let e2 := m2B (eqLFB a (zv.drop (a + 7)) pre) (mleFold7 ((zv.drop (a + 7)).drop a) sA)
  let cols := (psumB lam (fun k =>
    let W := nwFH (kOfNat (pk k))
    m2B (colGoB a W pre) (novFold7 (W.drop a) sA)) t).1
  m2B lam e1 + m2B (m2B lam lam) e2 + m2B lam cols

theorem glueDot7_eq (a t : ℕ) (φ : List FE2 → FE2) (zv : List FE2) (lam : FE2) (pk : ℕ → ℕ)
    (pre s : List FE2) (hpre : pre.length = a) :
    directDotB (fun y => glueFB2 (a + 6) t φ zv lam pk (pre ++ y)) s 7 =
      directDotB (fun y => φ (pre ++ y)) s 7 + glueDot7 a t zv lam pk pre s.toArray := by
  have ha7 : a + 6 + 1 = a + 7 := by omega
  simp only [directDotB, m2B_mul, glueFB2, ha7]
  have hsplit : (fun j => (φ (pre ++ cubePtF 7 j) + lam * eqLF (a + 7) zv (pre ++ cubePtF 7 j) +
      lam * lam * eqLF (a + 7) (zv.drop (a + 7)) (pre ++ cubePtF 7 j) +
      lam * (psum lam (fun k => colGoB (a + 7) (nwFH (kOfNat (pk k))) (pre ++ cubePtF 7 j)) t).1) * s.getD j 0) =
      fun j => (φ (pre ++ cubePtF 7 j) * s.getD j 0 +
        lam * (eqLF (a + 7) zv (pre ++ cubePtF 7 j) * s.getD j 0)) +
        (lam * lam * (eqLF (a + 7) (zv.drop (a + 7)) (pre ++ cubePtF 7 j) * s.getD j 0) +
        lam * ((psum lam (fun k => colGoB (a + 7) (nwFH (kOfNat (pk k))) (pre ++ cubePtF 7 j)) t).1 * s.getD j 0)) :=
    funext fun j => by ring
  rw [hsplit, sumR_add_fn, sumR_add_fn, sumR_add_fn, sumR_mul_left, sumR_mul_left, sumR_mul_left]
  have heq1 : sumR (fun j => eqLF (a + 7) zv (pre ++ cubePtF 7 j) * s.getD j 0) (2 ^ 7) =
      eqLF a zv pre * mleFold7 (zv.drop a) s.toArray := by
    rw [mleFold7_eq, mleFoldA_eq, List.drop_zero, mleFoldB_eq]
    have h1 : (fun j => eqLF (a + 7) zv (pre ++ cubePtF 7 j) * s.getD j 0) =
        fun j => eqLF a zv pre * (s.getD j 0 * eqBitsF 7 j (zv.drop a)) :=
      funext fun j => by rw [eqLF_append a 7 zv pre _ hpre, eqLF_cubePtF]; ring
    rw [h1, sumR_mul_left]
  have heq2 : sumR (fun j => eqLF (a + 7) (zv.drop (a + 7)) (pre ++ cubePtF 7 j) * s.getD j 0) (2 ^ 7) =
      eqLF a (zv.drop (a + 7)) pre * mleFold7 ((zv.drop (a + 7)).drop a) s.toArray := by
    rw [mleFold7_eq, mleFoldA_eq, List.drop_zero, mleFoldB_eq]
    have h2 : (fun j => eqLF (a + 7) (zv.drop (a + 7)) (pre ++ cubePtF 7 j) * s.getD j 0) =
        fun j => eqLF a (zv.drop (a + 7)) pre * (s.getD j 0 * eqBitsF 7 j ((zv.drop (a + 7)).drop a)) :=
      funext fun j => by rw [eqLF_append a 7 (zv.drop (a + 7)) pre _ hpre, eqLF_cubePtF]; ring
    rw [h2, sumR_mul_left]
  have hcol : sumR (fun j => (psum lam (fun k => colGoB (a + 7) (nwFH (kOfNat (pk k))) (pre ++ cubePtF 7 j)) t).1 * s.getD j 0) (2 ^ 7) =
      (psumB lam (fun k => m2B (colGoB a (nwFH (kOfNat (pk k))) pre) (novFold7 ((nwFH (kOfNat (pk k))).drop a) s.toArray)) t).1 := by
    rw [psumB_eq, (psum_linear lam (fun k j => colGoB (a + 7) (nwFH (kOfNat (pk k))) (pre ++ cubePtF 7 j)) s (2 ^ 7) t).1]
    refine congrArg (fun f => (psum lam f t).1) (funext fun k => ?_)
    rw [m2B_mul, novFold7_eq, novFoldA_eq, List.drop_zero, novFoldB_eq]
    have hk : (fun j => colGoB (a + 7) (nwFH (kOfNat (pk k))) (pre ++ cubePtF 7 j) * s.getD j 0) =
        fun j => colGoB a (nwFH (kOfNat (pk k))) pre * (s.getD j 0 * FE2.ofK (novN ((nwFH (kOfNat (pk k))).drop a) j 7)) :=
      funext fun j => by rw [colGoB_append a 7 _ pre _ hpre, colGoB_cubePtF]; ring
    rw [hk, sumR_mul_left]
  rw [heq1, heq2, hcol]
  simp only [glueDot7, eqLFB_eq, m2B_mul]
  ring

/-! ### `pcDot7` (21 vars) and `pcDot7_20` (20 vars) -/

private theorem eqPtFB_append : ∀ (p x y : List FE2), p.length ≥ x.length →
    eqPtFB p (x ++ y) = eqPtFB (p.take x.length) x * eqPtFB (p.drop x.length) y
  | _, [], _, _ => by simp [eqPtFB]
  | [], _ :: _, _, h => by simp at h
  | a :: p, b :: x, y, h => by
    simp only [List.cons_append, eqPtFB, m2B_mul, List.length_cons, List.take_succ_cons, List.drop_succ_cons]
    rw [eqPtFB_append p x y (by simpa using h), mul_assoc]

def pcDot7 (p lo hi : List FE2) (sA : Array FE2) : FE2 :=
  m2B (m2B (eqPtFB (p.take 8) lo) (eqPtFB (p.drop 15) hi)) (mleFold7 ((p.drop 8).take 7) sA)

theorem pcDot7_eq (p lo hi s : List FE2) (hp : p.length = 21) (hlo : lo.length = 8) (_hhi : hi.length = 6) :
    pcDot7 p lo hi s.toArray = dot7 (fun x => eqPtFB p x) lo hi s := by
  unfold pcDot7 dot7
  rw [m2B_mul, m2B_mul, mleFold7_eq, mleFoldA_eq, List.drop_zero, mleFoldB_eq, ← sumR_mul_left]
  refine sumR_congr' _ _ 128 fun j _ => ?_
  dsimp only
  have h1 : eqPtFB p (lo ++ (cubePtF 7 j ++ hi)) =
      eqPtFB (p.take 8) lo * eqPtFB ((p.drop 8).take 7) (cubePtF 7 j) * eqPtFB (p.drop 15) hi := by
    rw [eqPtFB_append p lo _ (by omega), hlo,
      eqPtFB_append (p.drop 8) (cubePtF 7 j) hi (by simp [cubePtF_length, hp]),
      cubePtF_length, List.drop_drop, mul_assoc]
  rw [List.append_assoc, h1, eqPtFB_cubePtF 7 j ((p.drop 8).take 7) (by simp [hp])]
  ring

def pcDot7Safe (p lo hi s : List FE2) (sA : Array FE2) : FE2 :=
  if p.length = 21 then pcDot7 p lo hi sA else dot7 (fun x => eqPtFB p x) lo hi s

theorem pcDot7Safe_eq (p lo hi s : List FE2) (hlo : lo.length = 8) (hhi : hi.length = 6) :
    pcDot7Safe p lo hi s s.toArray = dot7 (fun x => eqPtFB p x) lo hi s := by
  unfold pcDot7Safe
  split_ifs with hp
  · exact pcDot7_eq p lo hi s hp hlo hhi
  · rfl

def pcDot7_20 (p lo7 hi : List FE2) (sA : Array FE2) : FE2 :=
  m2B (m2B (eqPtFB (p.take 7) lo7) (eqPtFB (p.drop 14) hi)) (mleFold7 ((p.drop 7).take 7) sA)

theorem pcDot7_20_eq (p lo7 hi s : List FE2) (hp : p.length = 20) (hlo : lo7.length = 7) (_hhi : hi.length = 6) :
    pcDot7_20 p lo7 hi s.toArray = dot7_20 (fun x => eqPtFB p x) lo7 hi s := by
  unfold pcDot7_20 dot7_20
  rw [m2B_mul, m2B_mul, mleFold7_eq, mleFoldA_eq, List.drop_zero, mleFoldB_eq, ← sumR_mul_left]
  refine sumR_congr' _ _ 128 fun j _ => ?_
  dsimp only
  have h1 : eqPtFB p (lo7 ++ (cubePtF 7 j ++ hi)) =
      eqPtFB (p.take 7) lo7 * eqPtFB ((p.drop 7).take 7) (cubePtF 7 j) * eqPtFB (p.drop 14) hi := by
    rw [eqPtFB_append p lo7 _ (by omega), hlo,
      eqPtFB_append (p.drop 7) (cubePtF 7 j) hi (by simp [cubePtF_length, hp]),
      cubePtF_length, List.drop_drop, mul_assoc]
  rw [List.append_assoc, h1, eqPtFB_cubePtF 7 j ((p.drop 7).take 7) (by simp [hp])]
  ring

/-! ### Frobenius & `eqKernelAFB` algebraic lemmas -/

private theorem frobFE2_zero (k : ℕ) : frobFE2 k 0 = 0 :=
  FE2.toE2_injective (by rw [Lvm6.Tower32.toE2_frobFE2, toE2_zero', Lvm6.Tower32.frobE2_zero])

private theorem frobFE2_one (k : ℕ) : frobFE2 k 1 = 1 :=
  FE2.toE2_injective (by rw [Lvm6.Tower32.toE2_frobFE2, toE2_one', Lvm6.Tower32.frobE2_one])

private theorem frobFE2_add (k : ℕ) (a b : FE2) : frobFE2 k (a + b) = frobFE2 k a + frobFE2 k b :=
  FE2.toE2_injective (by
    rw [Lvm6.Tower32.toE2_frobFE2, toE2_add', toE2_add', Lvm6.Tower32.toE2_frobFE2,
      Lvm6.Tower32.toE2_frobFE2, Lvm6.Tower32.frobE2_add])

private theorem frobFE2_mul (k : ℕ) (a b : FE2) : frobFE2 k (a * b) = frobFE2 k a * frobFE2 k b :=
  FE2.toE2_injective (by
    rw [Lvm6.Tower32.toE2_frobFE2, toE2_mul', toE2_mul', Lvm6.Tower32.toE2_frobFE2,
      Lvm6.Tower32.toE2_frobFE2, Lvm6.Tower32.frobE2_mul])

private theorem frobFE2_invFrobFE2 (k : ℕ) (x : FE2) : frobFE2 k (invFrobFE2 k x) = x :=
  FE2.toE2_injective (by rw [Lvm6.Tower32.toE2_frobFE2, Lvm6.Tower32.toE2_invFrobFE2, Lvm6.Tower32.frobE2_invFrobE2])

private theorem invFrobFE2_frobFE2 (k : ℕ) (x : FE2) : invFrobFE2 k (frobFE2 k x) = x :=
  FE2.toE2_injective (by rw [Lvm6.Tower32.toE2_invFrobFE2, Lvm6.Tower32.toE2_frobFE2, Lvm6.Tower32.invFrobE2_frobE2])

private theorem frobFE2_succ_right (k : ℕ) (x : FE2) : frobFE2 (k + 1) x = FE2.sq (frobFE2 k x) :=
  FE2.toE2_injective (by
    rw [Lvm6.Tower32.toE2_frobFE2, FE2.toE2_sq, Lvm6.Tower32.toE2_frobFE2, Lvm6.Tower32.frobE2,
      Lvm6.Tower32.frobE2, pow_succ, pow_mul, sq])

private theorem frobFE2_comp (a b : ℕ) (x : FE2) : frobFE2 a (frobFE2 b x) = frobFE2 (a + b) x := by
  induction a with
  | zero => simp [frobFE2]
  | succ a ih =>
    rw [frobFE2_succ_right, ih, show a + 1 + b = (a + b) + 1 by omega, frobFE2_succ_right]

private theorem frobFE2_128 (x : FE2) : frobFE2 128 x = x := by
  have h := frobFE2_invFrobFE2 1 x
  unfold invFrobFE2 at h
  rw [frobFE2_comp] at h
  exact h

private theorem frobFE2_97_horner_inv {k : ℕ} (hk : k < 32) (x : FE2) :
    frobFE2 97 (frobFE2 (31 - k) x) = invFrobFE2 k x := by
  rw [frobFE2_comp]
  by_cases hk0 : k = 0
  · subst hk0; rw [invFrobFE2]; simpa [frobFE2] using frobFE2_128 x
  · unfold invFrobFE2
    have heq : 97 + (31 - k) = (128 - k % 128) % 128 := by omega
    rw [heq]

private theorem frobFE2_sum {ι : Type} (k : ℕ) (s : Finset ι) (f : ι → FE2) :
    frobFE2 k (∑ i ∈ s, f i) = ∑ i ∈ s, frobFE2 k (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact frobFE2_zero k
  | insert a s ha ih => rw [Finset.sum_insert ha, frobFE2_add, ih, Finset.sum_insert ha]

private theorem frobFE2_sumR (k : ℕ) (f : ℕ → FE2) : ∀ n,
    frobFE2 k (sumR f n) = sumR (fun j => frobFE2 k (f j)) n
  | 0 => frobFE2_zero k
  | n + 1 => by rw [sumR, sumR, frobFE2_add, frobFE2_sumR k f n]

private theorem frobFE2_getD (k : ℕ) (l : List FE2) (i : ℕ) :
    frobFE2 k (l.getD i 0) = (l.map (frobFE2 k)).getD i 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? with
  | none => exact frobFE2_zero k
  | some a => rfl

private theorem frobFE2_arrGetD (k : ℕ) (a : Array FE2) (i : ℕ) :
    frobFE2 k (a.getD i 0) = (a.map (frobFE2 k)).getD i 0 := by
  simp only [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, Array.toList_map, List.getElem?_map]
  cases a.toList[i]? with
  | none => exact frobFE2_zero k
  | some x => rfl

private theorem frobFE2_eqPtF (k : ℕ) : ∀ (a b : List FE2),
    frobFE2 k (eqPtF a b) = eqPtF (a.map (frobFE2 k)) (b.map (frobFE2 k))
  | [], _ => frobFE2_one k
  | _ :: _, [] => frobFE2_one k
  | a :: as, b :: bs => by
    simp only [List.map_cons, eqPtF, List.zipWith_cons_cons, List.prod_cons]
    rw [frobFE2_mul, frobFE2_add, frobFE2_mul, frobFE2_mul, frobFE2_add, frobFE2_add, frobFE2_one]
    exact congrArg (HMul.hMul _) (frobFE2_eqPtF k as bs)

private theorem frobFE2_eqAtF (k : ℕ) : ∀ (xs : List FE2) (n : ℕ),
    frobFE2 k (eqAtF xs n) = eqAtF (xs.map (frobFE2 k)) n
  | [], _ => frobFE2_one k
  | x :: xs, n => by
    rw [List.map_cons, eqAtF_succ, eqAtF_succ, frobFE2_mul, frobFE2_eqAtF k xs (n / 2)]
    split_ifs
    · rfl
    · rw [frobFE2_add, frobFE2_one]

private theorem frobFE2_eqMask29 (k : ℕ) (a b : List FE2) :
    frobFE2 k (eqMask29 a b) = eqMask29 (a.map (frobFE2 k)) (b.map (frobFE2 k)) := by
  unfold eqMask29
  rw [frobFE2_sum]
  exact Finset.sum_congr rfl fun u _ => by rw [frobFE2_mul, frobFE2_eqAtF, frobFE2_eqAtF]

private theorem frobFE2_bitsF (k : ℕ) : ∀ (n w : ℕ),
    (bitsF n w : List FE2).map (frobFE2 k) = bitsF n w
  | _, 0 => rfl
  | n, w + 1 => by
    rw [bitsF, List.map_cons, frobFE2_bitsF k (n / 2) w]
    split_ifs <;> simp [frobFE2_one, frobFE2_zero]

private theorem frobFE2_cubePtF (k w j : ℕ) : (cubePtF w j).map (frobFE2 k) = cubePtF w j := by
  rw [cubePtF_eq_bitsF, frobFE2_bitsF]

private theorem map_frob_invFrob (k : ℕ) (l : List FE2) :
    (l.map (invFrobFE2 k)).map (frobFE2 k) = l := by
  rw [List.map_map]
  exact List.map_id'' (fun x => frobFE2_invFrobFE2 k x) l

private theorem frobFE2_xChunkFactor (k : ℕ) (r12 y9 : List FE2) (baseChunk : ℕ) :
    frobFE2 k (xChunkFactor r12 y9 baseChunk) =
      xChunkFactor (r12.map (frobFE2 k)) (y9.map (frobFE2 k)) baseChunk := by
  unfold xChunkFactor
  simp only [List.length_map]
  split_ifs
  · have hep : ∀ a b : List FE2, frobFE2 k (KBB.eqPtPoly a b) = KBB.eqPtPoly (a.map (frobFE2 k)) (b.map (frobFE2 k)) :=
      fun a b => frobFE2_eqPtF k a b
    simp only [frobFE2_add, frobFE2_mul, frobFE2_eqAtF, hep, List.map_take, List.map_drop]
  · rw [frobFE2_sum]
    refine Finset.sum_congr rfl fun j' _ => ?_
    split_ifs
    · rw [frobFE2_mul, frobFE2_eqAtF, frobFE2_eqAtF]
    · exact frobFE2_zero k

private theorem frobFE2_contShiftF (k : ℕ) (rows : List ℕ) (ρ ρ' : List FE2) :
    frobFE2 k (contShiftF rows ρ ρ') = contShiftF rows (ρ.map (frobFE2 k)) (ρ'.map (frobFE2 k)) := by
  unfold contShiftF
  have hsum : ∀ (l : List FE2), frobFE2 k (sumF l) = sumF (l.map (frobFE2 k)) := by
    intro l
    rw [sumF_eq_sum, sumF_eq_sum]
    induction l with
    | nil => exact frobFE2_zero k
    | cons a t ih => simp only [List.map_cons, List.sum_cons, frobFE2_add, ih]
  rw [hsum, List.map_map]
  refine congrArg sumF (List.map_congr_left fun i _ => ?_)
  simp only [Function.comp_apply, frobFE2_mul, frobFE2_eqAtF]

private theorem eqKernelAFB_size (hi : List FE2) : (eqKernelAFB hi).size = 2 ^ hi.length := by
  rw [eqKernelAFB_eq, eqKernelAF]
  suffices h : ∀ (p : List FE2) (init : Array FE2),
      (p.foldl (fun out r => out.map (· * (1 + r)) ++ out.map (· * r)) init).size =
        init.size * 2 ^ p.length by
    simpa using h hi #[1]
  intro p
  induction p with
  | nil => intro init; simp
  | cons r p ih =>
    intro init
    simp only [List.foldl_cons, ih, Array.size_append, Array.size_map, List.length_cons, pow_succ]
    ring

private theorem eqKernelAFB_getD_lt0 (p : List FE2) (i : ℕ) (hi : i < 2 ^ p.length) :
    (eqKernelAFB p).getD i 0 = eqAtF p i := by
  rw [eqKernelAFB_eq, eqKernelAF_getD, ite_eq_left hi]

private theorem frobFE2_eqKernelAFB (k : ℕ) (hi : List FE2) :
    (eqKernelAFB hi).map (frobFE2 k) = eqKernelAFB (hi.map (frobFE2 k)) := by
  apply Array.ext
  · simp [eqKernelAFB_size]
  · intro i h1 h2
    have hiLt : i < 2 ^ hi.length := by simpa [eqKernelAFB_size] using h1
    have h1' : ((eqKernelAFB hi).map (frobFE2 k)).getD i 0 = frobFE2 k ((eqKernelAFB hi).getD i 0) :=
      (frobFE2_arrGetD k (eqKernelAFB hi) i).symm
    have hL : ((eqKernelAFB hi).map (frobFE2 k))[i] = ((eqKernelAFB hi).map (frobFE2 k)).getD i 0 := by
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h1, Option.getD_some]
    have hR : (eqKernelAFB (hi.map (frobFE2 k)))[i] = (eqKernelAFB (hi.map (frobFE2 k))).getD i 0 := by
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h2, Option.getD_some]
    rw [hL, hR, h1', eqKernelAFB_getD_lt0 hi i hiLt,
      eqKernelAFB_getD_lt0 (hi.map (frobFE2 k)) i (by simpa using hiLt), frobFE2_eqAtF]

private theorem eqMask29_cubePtF5 (r5 : List FE2) (u : ℕ) (hu : u < 32) :
    eqMask29 r5 (cubePtF 5 u) = if u < 29 then eqAtF r5 u else 0 := by
  unfold eqMask29
  have hterm : ∀ v ∈ range 29, eqAtF r5 v * eqAtF (cubePtF 5 u) v =
      if v = u then eqAtF r5 v else 0 := fun v hv => by
    have hv' : v < 32 := lt_trans (Finset.mem_range.mp hv) (by norm_num)
    rw [cubePtF_eq_bitsF, eqAtF_bitsF_lt hu hv']
    by_cases h : v = u
    · subst h; simp
    · simp [h]
  rw [Finset.sum_congr rfl hterm]
  split_ifs with h29
  · rw [Finset.sum_eq_single u]
    · simp
    · intro v _ hne; simp [hne]
    · intro hnot; exact absurd (Finset.mem_range.mpr h29) hnot
  · refine Finset.sum_eq_zero fun v hv => ?_
    have hv' : v < 29 := Finset.mem_range.mp hv
    simp [show v ≠ u by omega]

private theorem eqPtF_bitsF8_split (o s2 : ℕ) (hiK : List FE2) (hs2 : s2 < 4) (hhi : hiK.length = 6) :
    eqPtF (bitsF o 8) (cubePtF 2 s2 ++ hiK) =
      (if s2 = o % 4 then 1 else 0) * eqAtF hiK (o / 4) := by
  rw [← eqPtFB_eq, show (8 : ℕ) = 2 + 6 from rfl]
  have hsp := eqPtFB_append (bitsF o (2 + 6)) (cubePtF 2 s2) hiK (by rw [bitsF_length, cubePtF_length]; norm_num)
  have ht : (bitsF o (2 + 6) : List FE2).take 2 = bitsF o 2 := rfl
  have hd : (bitsF o (2 + 6) : List FE2).drop 2 = bitsF (o / 4) 6 := by
    simp only [bitsF, List.drop_succ_cons, List.drop_zero, show o / 2 / 2 = o / 4 by omega]
  rw [hsp, cubePtF_length, ht, hd, ← hhi, ← eqAtF_eq_eqPtFB_bitsF' hiK (o / 4)]
  refine congrArg (· * eqAtF hiK (o / 4)) ?_
  rw [eqPtFB_cubePtF 2 s2 (bitsF o 2) (bitsF_length o 2)]
  have heq : eqAtF (cubePtF 2 s2) o = eqPtFB (bitsF o 2) (cubePtF 2 s2) := by
    simpa only [cubePtF_length] using eqAtF_eq_eqPtFB_bitsF' (cubePtF 2 s2) o
  rw [← eqPtFB_cubePtF 2 s2 (bitsF o 2) (bitsF_length o 2), ← heq, cubePtF_eq_bitsF,
    eqAtF_mod (bitsF s2 2) o, bitsF_length, show (2 ^ 2 : ℕ) = 4 from rfl,
    eqAtF_bitsF_lt (m := 2) (show s2 < 2 ^ 2 by omega) (show o % 4 < 2 ^ 2 by omega)]
  simp only [eq_comm]

private theorem eqPtF_bitsF10_split (o jHi4 : ℕ) (hiK : List FE2) (hj : jHi4 < 16) (hhi : hiK.length = 6) :
    eqPtF (bitsF o 10) (cubePtF 4 jHi4 ++ hiK) =
      (if jHi4 = o % 16 then 1 else 0) * eqAtF hiK (o / 16) := by
  rw [← eqPtFB_eq, show (10 : ℕ) = 4 + 6 from rfl]
  have hsp := eqPtFB_append (bitsF o (4 + 6)) (cubePtF 4 jHi4) hiK (by rw [bitsF_length, cubePtF_length]; norm_num)
  have ht : (bitsF o (4 + 6) : List FE2).take 4 = bitsF o 4 := rfl
  have hd : (bitsF o (4 + 6) : List FE2).drop 4 = bitsF (o / 16) 6 := by
    simp only [bitsF, List.drop_succ_cons, List.drop_zero, show o / 2 / 2 / 2 / 2 = o / 16 by omega]
  rw [hsp, cubePtF_length, ht, hd, ← hhi, ← eqAtF_eq_eqPtFB_bitsF' hiK (o / 16)]
  refine congrArg (· * eqAtF hiK (o / 16)) ?_
  rw [eqPtFB_cubePtF 4 jHi4 (bitsF o 4) (bitsF_length o 4)]
  have heq : eqAtF (cubePtF 4 jHi4) o = eqPtFB (bitsF o 4) (cubePtF 4 jHi4) := by
    simpa only [cubePtF_length] using eqAtF_eq_eqPtFB_bitsF' (cubePtF 4 jHi4) o
  rw [← eqPtFB_cubePtF 4 jHi4 (bitsF o 4) (bitsF_length o 4), ← heq, cubePtF_eq_bitsF,
    eqAtF_mod (bitsF jHi4 4) o, bitsF_length, show (2 ^ 4 : ℕ) = 16 from rfl,
    eqAtF_bitsF_lt (m := 4) (show jHi4 < 2 ^ 4 by omega) (show o % 16 < 2 ^ 4 by omega)]
  simp only [eq_comm]

/-! ### `frobDot7Fact`: `SP-NO-SEG0` `spBot + μ·spTop + μ²·W` 32-conjugate Horner dot product -/

def sigArr0 (lo0 : FE2) : Array FE2 :=
  Array.ofFn (n := 64) fun z =>
    fe2MulKB (1 + lo0) (sigma32FK 0 z.1) + fe2MulKB lo0 (sigma32FK 1 z.1)

def tau24Arr0 : Array FE2 :=
  Array.ofFn (n := 24) fun b => tau32FE2 ⟨b.1, by omega⟩

private theorem sigArr0_frob_eq (lo : List FE2) (k : ℕ) (z : ℕ) (hz : z < 64) :
    ((sigArr0 (lo.headD 0)).map (frobFE2 k)).getD z 0 =
      (1 + (lo.map (frobFE2 k)).headD 0) * frobFE2 k (FE2.ofK (sigma32FK 0 z)) +
      (lo.map (frobFE2 k)).headD 0 * frobFE2 k (FE2.ofK (sigma32FK 1 z)) := by
  have hlo0 : (lo.map (frobFE2 k)).headD 0 = frobFE2 k (lo.headD 0) := by cases lo <;> simp [frobFE2_zero]
  rw [← frobFE2_arrGetD, sigArr0, getD_ofFn 64 _ 0 z hz]
  dsimp only
  rw [fe2MulKB_eq, fe2MulKB_eq, fe2MulK_eq, fe2MulK_eq, frobFE2_add, frobFE2_mul, frobFE2_mul, frobFE2_add, frobFE2_one, hlo0]

private theorem encK_frob_comb (wt : Array FE2) (lo : List FE2) (hlo : lo.length = 8) (k : ℕ) (l : ℕ) :
    frobFE2 k (eqPtF (bitsF 0 1) (lo.take 1) * encKF (wt.toList.map (invFrobFE2 k)) l 0 +
               eqPtF (bitsF 1 1) (lo.take 1) * encKF (wt.toList.map (invFrobFE2 k)) l 1) =
      ∑ z ∈ range 64, wt.getD (64 * l + z) 0 * ((sigArr0 (lo.headD 0)).map (frobFE2 k)).getD z 0 := by
  have htake1 : (lo.map (frobFE2 k)).take 1 = [(lo.map (frobFE2 k)).headD 0] := by
    cases lo with | nil => simp at hlo | cons a _ => rfl
  have hbc : ∀ c < 2, eqPtF (bitsF c 1) [(lo.map (frobFE2 k)).headD 0] =
      if c = 0 then 1 + (lo.map (frobFE2 k)).headD 0 else (lo.map (frobFE2 k)).headD 0 := fun c hc => by
    rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
    · simp [bitsF, eqPtF]
    · simp only [bitsF, eqPtF, List.zipWith_cons_cons, List.zipWith_nil_left, List.prod_cons,
        List.prod_nil, mul_one, one_mul, one_ne_zero, ↓reduceIte]
      rw [CharTwo.add_self_eq_zero (1 : FE2), zero_mul, add_zero]
  have henc : ∀ c < 2, frobFE2 k (encKF (wt.toList.map (invFrobFE2 k)) l c) =
      ∑ z ∈ range 64, wt.getD (64 * l + z) 0 * frobFE2 k (FE2.ofK (sigma32FK c z)) := fun c hc => by
    unfold encKF
    rw [Lvm6.Tower32.sum_tau32_encodeTW_FE2 _ c hc, frobFE2_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [fe2MulK_eq, frobFE2_mul, frobFE2_getD, map_frob_invFrob]
    congr 1
    rw [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, Array.getElem?_toList]
  rw [frobFE2_add, frobFE2_mul, frobFE2_mul, frobFE2_eqPtF, frobFE2_eqPtF, frobFE2_bitsF, frobFE2_bitsF,
    List.map_take, htake1, hbc 0 (by decide), hbc 1 (by decide),
    henc 0 (by decide), henc 1 (by decide)]
  simp only [↓reduceIte, one_ne_zero, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [sigArr0_frob_eq lo k z (Finset.mem_range.mp hz)]; ring

-- Share the final field reduction across a whole sum of products.
@[inline] private def dotLazy (n : ℕ) (f : ℕ → U6) : FE2 := sumU f 0 n

private theorem dotLazy_eq (n : ℕ) (f : ℕ → U6) :
    dotLazy n f = sumRangeFE2 n (fun i => (f i).fin) := by
  rw [dotLazy, sumU_eq, Nat.sub_zero, ← List.range_eq_range', list_range_sum_eq_finset,
    sumRangeFE2_eq]

-- Keep the array construction outside both loops. A function-valued
-- cache gets eta-expanded and builds a new array on every lookup.
@[noinline] private def yTable (f : ℕ → FE2) : Array FE2 :=
  Array.ofFn (n := 25) (fun u => f u.val)

@[inline] private def yRead (tab : Array FE2) (f : ℕ → FE2) (i : ℕ) : FE2 :=
  if h : i < tab.size then tab[i] else f i

private theorem yRead_eq (f : ℕ → FE2) (i : ℕ) : yRead (yTable f) f i = f i := by
  unfold yRead yTable
  split <;> simp
/-- Rank-1 factored `spTop` (`spFrobWtBF 0 sp2`, `h = 12`, `29/32` rows) conjugate dot product. -/
def spTopDot7Fact (ptLo7 : List FE2) (eqXHi eqSeg : Array FE2) (eqZP lAP : Array GatherFactor)
    (loK : List FE2) (hiTabKP : Array GatherFactor) (sKA : Array FE2) (sigKP : Array GatherFactor) : FE2 :=
  let eLo7 := eqPtFB ptLo7 loK.tail
  let sFold := Array.ofFn (n := 4) fun s2 =>
    dotLazy 29 fun u => m2U (eqXHi.getD u 0) (sKA.getD (32 * s2.1 + u) 0)
  let esP := Array.ofFn (n := 24) fun idx =>
    prepareGatherFactor (m2B (eqSeg.getD (idx.1 / 4) 0) (sFold.getD (idx.1 % 4) 0))
  let zDot := dotGFArr eqZP sigKP 0 0 64
  let lDot := sumU (fun l =>
    let mVal := sumU (fun m =>
      let o := 25 * m + l
      multiplyGatherFactors (esP.getD (4 * m + o % 4) defaultGF) (hiTabKP.getD (o / 4) defaultGF)) 0 6
    multiplyGatherFactors (prepareGatherFactor mVal) (lAP.getD l defaultGF)) 0 25
  m2B eLo7 (m2B lDot zDot)

private theorem gf0_eq_defaultGF : gf0 = defaultGF := rfl

private theorem prepareGather_getD (n : ℕ) (f : ℕ → FE2) (i : ℕ) (hi : i < n) :
    (prepareGather n f).getD i defaultGF = prepareGatherFactor (f i) := by
  have hlt : i < (prepareGather n f).size := by rw [prepareGather_eq_ofFn]; simp [hi]
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt, Option.getD_some]
  simp only [prepareGather_eq_ofFn, Array.getElem_ofFn]

private theorem spTopDot7Fact_eq (sp : KClaimF) (eqZ lA : Array FE2) (hw : sp.weights = VBMulti.outerUGFArrB eqZ lA)
    (k : ℕ) (hk : k < 32) (lo hi s : List FE2) (hsp : sp.point.length = 15)
    (hlo : lo.length = 8) (hhi : hi.length = 6) :
    spTopDot7Fact (sp.point.take 7) (eqKernelAFB ((sp.point.take 12).drop 7)) (eqKernelAFB (sp.point.drop 12))
        (prepareGather 64 fun z => eqZ.getD z 0) (prepareGather 25 fun l => lA.getD l 0)
        (lo.map (frobFE2 k)) (prepareGather 64 fun q => (eqKernelAFB (hi.map (frobFE2 k))).getD q 0)
        (s.map (frobFE2 k)).toArray (prepareGather 64 fun z => ((sigArr0 (lo.headD 0)).map (frobFE2 k)).getD z 0) =
      frobFE2 k (dot7 (spFrobWtBF 0 sp ⟨k, hk⟩) lo hi s) := by
  set loK := lo.map (frobFE2 k)
  set hiK := hi.map (frobFE2 k)
  set sKA := (s.map (frobFE2 k)).toArray
  set sigK := (sigArr0 (lo.headD 0)).map (frobFE2 k)
  have hloK : loK.length = 8 := by simp [loK, hlo]
  have hhiK : hiK.length = 6 := by simp [hiK, hhi]
  have h128 : (128 : ℕ) = 4 * 32 := rfl
  -- Step 1: rewrite RHS via `frobFE2_sumR` and per-`j` factorization
  have hjEq : ∀ j < 128,
      frobFE2 k (spFrobWtBF 0 sp ⟨k, hk⟩ (lo ++ cubePtF 7 j ++ hi) * s.getD j 0) =
        eqPtFB (sp.point.take 7) loK.tail *
          (if j % 32 < 29 then eqAtF ((sp.point.take 12).drop 7) (j % 32) else 0) *
          (∑ m ∈ range 6, eqAtF (sp.point.drop 12) m *
            ∑ l ∈ range 25,
              ((if j / 32 = (25 * m + l) % 4 then (1 : FE2) else 0) * eqAtF hiK ((25 * m + l) / 4)) *
              (lA.getD l 0 * ∑ z ∈ range 64, eqZ.getD z 0 * sigK.getD z 0)) *
          sKA.getD j 0 := by
    intro j hj
    have hsplit7 : cubePtF 7 j = cubePtF 5 (j % 32) ++ cubePtF 2 (j / 32) := by
      have hdiv : 2 ^ 5 * (j / 32) + j % 32 = j := by omega
      simpa only [hdiv] using cubePtF_split 5 2 (j / 32) (j % 32) (by omega)
    rw [frobFE2_mul, frobFE2_getD, ← getD_toArray]
    refine congrArg (· * sKA.getD j 0) ?_
    unfold spFrobWtBF
    dsimp only
    have hnLo : ((sp.point.map (invFrobFE2 k)).take 7).length = 7 := by simp [hsp]
    simp_rw [hnLo, show (1 + 7 : ℕ) = 8 from rfl, show (6 + 7 : ℕ) = 13 from rfl]
    rw [frobFE2_mul, frobFE2_mul, frobFE2_eqPtF, frobFE2_eqMask29, frobFE2_sum]
    simp only [List.map_take, List.map_drop, map_frob_invFrob, List.map_append, frobFE2_cubePtF]
    have hloDrop1 : ((loK ++ cubePtF 7 j ++ hiK).drop 1).take 7 = loK.tail := by
      rw [List.append_assoc, List.drop_append_of_le_length (by omega),
        List.take_append_of_le_length (by simp [hloK]), List.drop_one,
        List.take_of_length_le (by simp [hloK])]
    have hmid5 : ((loK ++ cubePtF 7 j ++ hiK).drop 8).take 5 = cubePtF 5 (j % 32) := by
      rw [List.append_assoc, show (8 : ℕ) = loK.length from hloK.symm, List.drop_left,
        hsplit7, List.append_assoc, List.take_append_of_le_length (by simp [cubePtF_length]),
        List.take_of_length_le (by simp [cubePtF_length])]
    have hhi8 : (loK ++ cubePtF 7 j ++ hiK).drop 13 = cubePtF 2 (j / 32) ++ hiK := by
      rw [List.append_assoc, List.drop_append, hloK, List.drop_eq_nil_of_le (by omega), List.nil_append,
        hsplit7, List.append_assoc, show (13 - 8 : ℕ) = (cubePtF 5 (j % 32)).length from by rw [cubePtF_length],
        List.drop_left]
    rw [hloDrop1, hmid5, eqPtFB_eq, eqMask29_cubePtF5 _ (j % 32) (by omega)]
    refine congrArg₂ (· * ·) rfl ?_
    -- Pull `∑ c ∈ range 2` inside `∑ m` and `∑ l`
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    have hcomb2 : ∀ m ∈ range 6, ∀ l ∈ range 25,
        frobFE2 k (eqPtF (bitsF 0 1) ((lo ++ cubePtF 7 j ++ hi).take 1) *
            eqAtF ((sp.point.map (invFrobFE2 k)).drop 12) m *
            eqPtF (bitsF (25 * m + l) 8) ((lo ++ cubePtF 7 j ++ hi).drop 13) *
            encKF (sp.weights.toList.map (invFrobFE2 k)) l 0) +
        frobFE2 k (eqPtF (bitsF 1 1) ((lo ++ cubePtF 7 j ++ hi).take 1) *
            eqAtF ((sp.point.map (invFrobFE2 k)).drop 12) m *
            eqPtF (bitsF (25 * m + l) 8) ((lo ++ cubePtF 7 j ++ hi).drop 13) *
            encKF (sp.weights.toList.map (invFrobFE2 k)) l 1) =
        eqAtF (sp.point.drop 12) m *
          ((if j / 32 = (25 * m + l) % 4 then (1 : FE2) else 0) * eqAtF hiK ((25 * m + l) / 4)) *
          (lA.getD l 0 * ∑ z ∈ range 64, eqZ.getD z 0 * sigK.getD z 0) := by
      intro m hm l hl
      have hl' : l < 25 := Finset.mem_range.mp hl
      have ht1 : (lo ++ cubePtF 7 j ++ hi).take 1 = lo.take 1 := by
        rw [List.append_assoc, List.take_append_of_le_length (by omega)]
      have hfactor : frobFE2 k (eqPtF (bitsF 0 1) ((lo ++ cubePtF 7 j ++ hi).take 1) *
            eqAtF ((sp.point.map (invFrobFE2 k)).drop 12) m *
            eqPtF (bitsF (25 * m + l) 8) ((lo ++ cubePtF 7 j ++ hi).drop 13) *
            encKF (sp.weights.toList.map (invFrobFE2 k)) l 0) +
          frobFE2 k (eqPtF (bitsF 1 1) ((lo ++ cubePtF 7 j ++ hi).take 1) *
            eqAtF ((sp.point.map (invFrobFE2 k)).drop 12) m *
            eqPtF (bitsF (25 * m + l) 8) ((lo ++ cubePtF 7 j ++ hi).drop 13) *
            encKF (sp.weights.toList.map (invFrobFE2 k)) l 1) =
          frobFE2 k (eqAtF ((sp.point.map (invFrobFE2 k)).drop 12) m) *
          frobFE2 k (eqPtF (bitsF (25 * m + l) 8) ((lo ++ cubePtF 7 j ++ hi).drop 13)) *
          frobFE2 k (eqPtF (bitsF 0 1) (lo.take 1) * encKF (sp.weights.toList.map (invFrobFE2 k)) l 0 +
                     eqPtF (bitsF 1 1) (lo.take 1) * encKF (sp.weights.toList.map (invFrobFE2 k)) l 1) := by
        rw [ht1, frobFE2_add]; simp only [frobFE2_mul]; ring
      rw [hfactor, frobFE2_eqAtF, List.map_drop, map_frob_invFrob, frobFE2_eqPtF, frobFE2_bitsF,
        List.map_drop, List.map_append, List.map_append, frobFE2_cubePtF, hhi8,
        eqPtF_bitsF8_split (25 * m + l) (j / 32) hiK (by omega) hhiK, encK_frob_comb sp.weights lo hlo k l]
      refine congrArg₂ (· * ·) rfl ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z hz => ?_
      have hz' : z < 64 := Finset.mem_range.mp hz
      have hlt : 64 * l + z < 1600 := by omega
      have hw' : sp.weights.getD (64 * l + z) 0 = eqZ.getD z 0 * lA.getD l 0 := by
        rw [hw]; unfold VBMulti.outerUGFArrB
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range,
          ite_eq_left (by simpa [keccakBits] using hlt), Option.map_some, Option.getD_some, m2B_mul,
          show (64 * l + z) % 64 = z by omega, show (64 * l + z) / 64 = l by omega]
      rw [hw']; ring
    simp only [Nat.zero_add, Finset.mul_sum, frobFE2_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun l hl => ?_
    have hmul0 := hcomb2 m hm l hl
    simpa only [mul_assoc, Finset.mul_sum] using hmul0
  -- Step 2: evaluate LHS (`spTopDot7Fact`) and match sums
  rw [dot7, frobFE2_sumR, sumR_congr' _ _ 128 hjEq, sumR_eq_sum']
  unfold spTopDot7Fact
  simp only [dotLazy_eq, fin_m2U]
  simp only [m2B_mul]
  rw [dotGFArr_eq, sumU_eq, sumU_eq, Nat.sub_zero, Nat.sub_zero,
    ← List.range_eq_range', ← List.range_eq_range',
    list_range_sum_eq_finset, list_range_sum_eq_finset]
  have hzDot : ∑ z ∈ range 64, (multiplyGatherFactors
      ((prepareGather 64 fun z => eqZ.getD z 0).getD (0 + z) gf0)
      ((prepareGather 64 fun z => sigK.getD z 0).getD (0 + z) gf0)).fin =
      ∑ z ∈ range 64, eqZ.getD z 0 * sigK.getD z 0 :=
    Finset.sum_congr rfl fun z hz => by
      have hz' := Finset.mem_range.mp hz
      rw [gf0_eq_defaultGF, Nat.zero_add, prepareGather_getD 64 _ z hz', prepareGather_getD 64 _ z hz',
        multiplyGatherFactors_eq, fin_m2U_eq]
  rw [hzDot]
  set zDot := ∑ z ∈ range 64, eqZ.getD z 0 * sigK.getD z 0
  set sFold := Array.ofFn (n := 4) fun s2 : Fin 4 =>
    sumRangeFE2 29 fun u => (eqKernelAFB ((sp.point.take 12).drop 7)).getD u 0 * sKA.getD (32 * s2.1 + u) 0
  set esP := Array.ofFn (n := 24) fun idx : Fin 24 =>
    prepareGatherFactor ((eqKernelAFB (sp.point.drop 12)).getD (idx.1 / 4) 0 * sFold.getD (idx.1 % 4) 0)
  have hlDot : (∑ l ∈ range 25, (multiplyGatherFactors
      (prepareGatherFactor (sumU (fun m => multiplyGatherFactors
        (esP.getD (4 * m + (25 * m + l) % 4) defaultGF)
        ((prepareGather 64 fun q => (eqKernelAFB hiK).getD q 0).getD ((25 * m + l) / 4) defaultGF)) 0 6))
      ((prepareGather 25 fun l => lA.getD l 0).getD l defaultGF)).fin) * zDot =
      ∑ m ∈ range 6, eqAtF (sp.point.drop 12) m *
        ∑ l ∈ range 25, eqAtF hiK ((25 * m + l) / 4) * (lA.getD l 0 * zDot) *
          (∑ u ∈ range 29, eqAtF ((sp.point.take 12).drop 7) u * sKA.getD (32 * ((25 * m + l) % 4) + u) 0) := by
    rw [Finset.sum_mul]
    have hl1 : ∀ l ∈ range 25, (multiplyGatherFactors
        (prepareGatherFactor (sumU (fun m => multiplyGatherFactors
          (esP.getD (4 * m + (25 * m + l) % 4) defaultGF)
          ((prepareGather 64 fun q => (eqKernelAFB hiK).getD q 0).getD ((25 * m + l) / 4) defaultGF)) 0 6))
        ((prepareGather 25 fun l => lA.getD l 0).getD l defaultGF)).fin * zDot =
        ∑ m ∈ range 6, eqAtF (sp.point.drop 12) m *
          (eqAtF hiK ((25 * m + l) / 4) * (lA.getD l 0 * zDot) *
            ∑ u ∈ range 29, eqAtF ((sp.point.take 12).drop 7) u * sKA.getD (32 * ((25 * m + l) % 4) + u) 0) := by
      intro l hl
      have hl' := Finset.mem_range.mp hl
      rw [prepareGather_getD 25 _ l hl', multiplyGatherFactors_eq, fin_m2U_eq, sumU_eq, Nat.sub_zero,
        ← List.range_eq_range', list_range_sum_eq_finset, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm' := Finset.mem_range.mp hm
      have hidx : 4 * m + (25 * m + l) % 4 < 24 := by omega
      have hq : (25 * m + l) / 4 < 64 := by omega
      rw [getD_ofFn 24 _ defaultGF _ hidx, prepareGather_getD 64 _ _ hq, multiplyGatherFactors_eq, fin_m2U_eq]
      dsimp only
      rw [show (4 * m + (25 * m + l) % 4) / 4 = m by omega, show (4 * m + (25 * m + l) % 4) % 4 = (25 * m + l) % 4 by omega,
        getD_ofFn 4 _ 0 _ (by omega), eqKernelAFB_getD_lt0 (sp.point.drop 12) m (by simp [hsp]; omega),
        eqKernelAFB_getD_lt0 hiK _ (by rw [hhiK]; exact hq), sumRangeFE2_eq]
      dsimp only
      have hsF : ∑ u ∈ range 29, (eqKernelAFB ((sp.point.take 12).drop 7)).getD u 0 *
            sKA.getD (32 * ((25 * m + l) % 4) + u) 0 =
          ∑ u ∈ range 29, eqAtF ((sp.point.take 12).drop 7) u * sKA.getD (32 * ((25 * m + l) % 4) + u) 0 :=
        Finset.sum_congr rfl fun u hu => by
          have hu' := Finset.mem_range.mp hu
          rw [eqKernelAFB_getD_lt0 ((sp.point.take 12).drop 7) u (by simp [hsp]; omega)]
      rw [hsF]; ring
    rw [Finset.sum_congr rfl hl1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => by rw [Finset.mul_sum]
  rw [hlDot]
  -- Collapse `∑ j ∈ range 128` on RHS into `∑ s2 < 4, ∑ u < 32`
  symm
  rw [h128, sum_range_mulK 4 32]
  have hswap : ∑ s2 ∈ range 4, ∑ u ∈ range 32,
      eqPtFB (sp.point.take 7) loK.tail *
        (if (32 * s2 + u) % 32 < 29 then eqAtF ((sp.point.take 12).drop 7) ((32 * s2 + u) % 32) else 0) *
        (∑ m ∈ range 6, eqAtF (sp.point.drop 12) m *
          ∑ l ∈ range 25,
            ((if (32 * s2 + u) / 32 = (25 * m + l) % 4 then (1 : FE2) else 0) * eqAtF hiK ((25 * m + l) / 4)) *
            (lA.getD l 0 * zDot)) * sKA.getD (32 * s2 + u) 0 =
      eqPtFB (sp.point.take 7) loK.tail *
        ∑ m ∈ range 6, eqAtF (sp.point.drop 12) m *
          ∑ l ∈ range 25, eqAtF hiK ((25 * m + l) / 4) * (lA.getD l 0 * zDot) *
            ∑ u ∈ range 29, eqAtF ((sp.point.take 12).drop 7) u * sKA.getD (32 * ((25 * m + l) % 4) + u) 0 := by
    have hinner : ∀ s2 ∈ range 4, ∀ u ∈ range 32,
        eqPtFB (sp.point.take 7) loK.tail *
          (if (32 * s2 + u) % 32 < 29 then eqAtF ((sp.point.take 12).drop 7) ((32 * s2 + u) % 32) else 0) *
          (∑ m ∈ range 6, eqAtF (sp.point.drop 12) m *
            ∑ l ∈ range 25,
              ((if (32 * s2 + u) / 32 = (25 * m + l) % 4 then (1 : FE2) else 0) * eqAtF hiK ((25 * m + l) / 4)) *
              (lA.getD l 0 * zDot)) * sKA.getD (32 * s2 + u) 0 =
        ∑ m ∈ range 6, ∑ l ∈ range 25,
          eqPtFB (sp.point.take 7) loK.tail * eqAtF (sp.point.drop 12) m *
            (eqAtF hiK ((25 * m + l) / 4) * (lA.getD l 0 * zDot)) *
            (if s2 = (25 * m + l) % 4 then (if u < 29 then eqAtF ((sp.point.take 12).drop 7) u * sKA.getD (32 * s2 + u) 0 else 0) else 0) := by
      intro s2 hs2 u hu
      have hu' := Finset.mem_range.mp hu
      rw [show (32 * s2 + u) % 32 = u by omega, show (32 * s2 + u) / 32 = s2 by omega]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun s2 hs2 => Finset.sum_congr rfl fun u hu => hinner s2 hs2 u hu]
    rw [Finset.sum_comm]
    have hcomm2 : ∀ m ∈ range 6,
        ∑ s2 ∈ range 4, ∑ u ∈ range 32, ∑ l ∈ range 25,
          eqPtFB (sp.point.take 7) loK.tail * eqAtF (sp.point.drop 12) m *
            (eqAtF hiK ((25 * m + l) / 4) * (lA.getD l 0 * zDot)) *
            (if s2 = (25 * m + l) % 4 then (if u < 29 then eqAtF ((sp.point.take 12).drop 7) u * sKA.getD (32 * s2 + u) 0 else 0) else 0) =
        eqPtFB (sp.point.take 7) loK.tail * (eqAtF (sp.point.drop 12) m *
          ∑ l ∈ range 25, eqAtF hiK ((25 * m + l) / 4) * (lA.getD l 0 * zDot) *
            ∑ u ∈ range 29, eqAtF ((sp.point.take 12).drop 7) u * sKA.getD (32 * ((25 * m + l) % 4) + u) 0) := by
      intro m _
      trans (∑ l ∈ range 25, ∑ s2 ∈ range 4, ∑ u ∈ range 32,
          eqPtFB (sp.point.take 7) loK.tail * eqAtF (sp.point.drop 12) m *
            (eqAtF hiK ((25 * m + l) / 4) * (lA.getD l 0 * zDot)) *
            (if s2 = (25 * m + l) % 4 then (if u < 29 then eqAtF ((sp.point.take 12).drop 7) u * sKA.getD (32 * s2 + u) 0 else 0) else 0))
      · trans (∑ s2 ∈ range 4, ∑ l ∈ range 25, ∑ u ∈ range 32,
          eqPtFB (sp.point.take 7) loK.tail * eqAtF (sp.point.drop 12) m *
            (eqAtF hiK ((25 * m + l) / 4) * (lA.getD l 0 * zDot)) *
            (if s2 = (25 * m + l) % 4 then (if u < 29 then eqAtF ((sp.point.take 12).drop 7) u * sKA.getD (32 * s2 + u) 0 else 0) else 0))
        · refine Finset.sum_congr rfl fun s2 _ => Finset.sum_comm
        · exact Finset.sum_comm
      · rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_eq_single ((25 * m + l) % 4)]
        · simp only [↓reduceIte, ← Finset.mul_sum]
          rw [show (32 : ℕ) = 29 + 3 from rfl, Finset.sum_range_add]
          have hlo29 : ∑ u ∈ range 29, (if u < 29 then eqAtF ((sp.point.take 12).drop 7) u * sKA.getD (32 * ((25 * m + l) % 4) + u) 0 else 0) =
              ∑ u ∈ range 29, eqAtF ((sp.point.take 12).drop 7) u * sKA.getD (32 * ((25 * m + l) % 4) + u) 0 :=
            Finset.sum_congr rfl fun u hu => by rw [ite_eq_left (Finset.mem_range.mp hu)]
          have hhi3 : ∑ u ∈ range 3, (if 29 + u < 29 then eqAtF ((sp.point.take 12).drop 7) (29 + u) * sKA.getD (32 * ((25 * m + l) % 4) + (29 + u)) 0 else 0) = 0 :=
            Finset.sum_eq_zero fun u _ => by rw [ite_eq_right (by omega)]
          rw [hlo29, hhi3, add_zero]; ring
        · intro s2 _ hne; exact Finset.sum_eq_zero fun u _ => by simp [hne]
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num))) hnot
    rw [show (∑ u ∈ range 32, ∑ s2 ∈ range 4, ∑ m ∈ range 6, ∑ l ∈ range 25,
          eqPtFB (sp.point.take 7) loK.tail * eqAtF (sp.point.drop 12) m *
            (eqAtF hiK ((25 * m + l) / 4) * (lA.getD l 0 * zDot)) *
            (if s2 = (25 * m + l) % 4 then (if u < 29 then eqAtF ((sp.point.take 12).drop 7) u * sKA.getD (32 * s2 + u) 0 else 0) else 0)) =
        ∑ m ∈ range 6, ∑ s2 ∈ range 4, ∑ u ∈ range 32, ∑ l ∈ range 25,
          eqPtFB (sp.point.take 7) loK.tail * eqAtF (sp.point.drop 12) m *
            (eqAtF hiK ((25 * m + l) / 4) * (lA.getD l 0 * zDot)) *
            (if s2 = (25 * m + l) % 4 then (if u < 29 then eqAtF ((sp.point.take 12).drop 7) u * sKA.getD (32 * s2 + u) 0 else 0) else 0) from by
        rw [Finset.sum_comm]
        trans (∑ s2 ∈ range 4, ∑ m ∈ range 6, ∑ u ∈ range 32, ∑ l ∈ range 25,
          eqPtFB (sp.point.take 7) loK.tail * eqAtF (sp.point.drop 12) m *
            (eqAtF hiK ((25 * m + l) / 4) * (lA.getD l 0 * zDot)) *
            (if s2 = (25 * m + l) % 4 then (if u < 29 then eqAtF ((sp.point.take 12).drop 7) u * sKA.getD (32 * s2 + u) 0 else 0) else 0))
        · refine Finset.sum_congr rfl fun s2 _ => Finset.sum_comm
        · rw [Finset.sum_comm]]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl hcomm2
  exact hswap

private def spBotHi5 (ptLo7 : List FE2) (eqXHi eqSeg : Array FE2)
    (loK : List FE2) (hiTabK sKA encArr : Array FE2) : FE2 :=
  let eLo7 := eqPtFB ptLo7 loK.tail
  let sFold := Array.ofFn (n := 4) fun s2 =>
    dotLazy 29 fun u => m2U (eqXHi.getD u 0) (sKA.getD (32 * s2.1 + u) 0)
  m2B eLo7 (dotLazy 25 fun l =>
    let mVal := dotLazy 5 fun m =>
      let o := 25 * m + l
      m2U (eqSeg.getD (m + 1) 0) (m2B (hiTabK.getD (o / 4) 0) (sFold.getD (o % 4) 0))
    m2U mVal (encArr.getD l 0))

private def spBotYCont (m0 : FE2) (rLo7P : Array GatherFactor) (rHi5 : Array FE2)
    (eqLo7P : Array GatherFactor) (hiTabK sKA encArr : Array FE2) : FE2 :=
  let shLo127 := dotGFArr rLo7P eqLo7P 1 0 127
  let wrapLo := (multiplyGatherFactors (rLo7P.getD 0 defaultGF) (eqLo7P.getD 127 defaultGF)).fin
  let evalY := fun u => m2B (rHi5.getD u 0) shLo127 + m2B (rHi5.getD (u + 1) 0) wrapLo
  let tabY := yTable evalY
  let uVal := yRead tabY evalY
  let u12 := m2B (rHi5.getD 12 0) (dotGFArr rLo7P eqLo7P 1 0 53)
  let s75 := dotGFArr rLo7P eqLo7P 76 75 31
  let u15 := m2B (rHi5.getD 15 0) s75
  let u25 := m2B (rHi5.getD 25 0) (dotGFArr rLo7P eqLo7P 1 0 10)
  let u28 := m2B (rHi5.getD 28 0) s75
  let yFold := Array.ofFn (n := 4) fun s2 =>
    let base := 32 * s2.1
    (dotLazy 12 fun u => m2U (uVal u) (sKA.getD (base + u) 0)) +
    m2B u12 (sKA.getD (base + 12) 0) +
    m2B u15 (sKA.getD (base + 15) 0) +
    (dotLazy 9 fun d => m2U (uVal (16 + d)) (sKA.getD (base + 16 + d) 0)) +
    m2B u25 (sKA.getD (base + 25) 0) +
    m2B u28 (sKA.getD (base + 28) 0)
  m2B m0 (dotLazy 25 fun l =>
    let o := 125 + l
    m2U (m2B (hiTabK.getD (o / 4) 0) (yFold.getD (o % 4) 0)) (encArr.getD l 0))

private def spBotStreamsGo (rLo7 : Array FE2) (rLo7P hAP hBP hCP : Array GatherFactor) (hA hB hC : Array FE2)
    (eqLo7P encP : Array GatherFactor) (xl : ℕ) (acc : FE2) : FE2 :=
  if xl < 128 then
    let base := 17 * xl
    let q0 := base >>> 7
    let r0 := base &&& 127
    let row :=
      if r0 + 17 ≤ 128 then
        let HP := if xl < 11 then hCP else if xl < 54 then hBP else hAP
        m2B ((multiplyGatherFactors (rLo7P.getD xl defaultGF) (HP.getD q0 defaultGF)).fin)
          (dotGFArr encP eqLo7P 0 r0 17)
      else
        let H := if xl < 11 then hC else if xl < 54 then hB else hA
        let cut := 128 - r0
        m2B (rLo7.getD xl 0)
          (m2B (H.getD q0 0) (dotGFArr encP eqLo7P 0 r0 cut) +
           m2B (H.getD (q0 + 1) 0) (dotGFArr encP eqLo7P cut 0 (17 - cut)))
    spBotStreamsGo rLo7 rLo7P hAP hBP hCP hA hB hC eqLo7P encP (xl + 1) (acc + row)
  else acc
termination_by 128 - xl

private def spBotStreams (m0 r12b0 r12b1 : FE2) (rLo7 rHi4 : Array FE2)
    (rLo7P eqLo7P encP : Array GatherFactor) (sKA : Array FE2) (hiK : List FE2) : FE2 :=
  let hi0 := hiK.headD 0
  let hi0P := prepareField hi0
  let hi0S := Array.ofFn (n := 128) fun c => m2Prepared hi0P (sKA.getD c.1 0)
  let sFull := Array.ofFn (n := 256) fun c =>
    if c.1 < 128 then sKA.getD c.1 0 + hi0S.getD c.1 0 else hi0S.getD (c.1 - 128) 0
  let cS1 := m2B (m2B m0 r12b0) (eqPtFB (bitsF 30 5) hiK.tail)
  let cS0 := m2B (m2B m0 r12b1) (eqPtFB (bitsF 29 5) hiK.tail)
  let cS1S0 := cS1 + cS0
  let wHiP := prepareGather 12 fun xh =>
    m2B (if xh < 9 then cS1S0 else cS1) (rHi4.getD xh 0)
  let sFullP := prepareGather 222 fun c => sFull.getD c 0
  let hA := Array.ofFn (n := 18) fun q =>
    sumU (fun xh => multiplyGatherFactors (wHiP.getD xh defaultGF) (sFullP.getD (17 * xh + q.1) defaultGF)) 0 12
  let c12 := m2B cS1 (rHi4.getD 12 0)
  let c9 := m2B cS0 (rHi4.getD 9 0)
  let hB := Array.ofFn (n := 18) fun q => hA.getD q.1 0 + m2B c12 (sFull.getD (204 + q.1) 0)
  let hC := Array.ofFn (n := 18) fun q => hB.getD q.1 0 + m2B c9 (sFull.getD (153 + q.1) 0)
  let hAP := prepareGather 18 fun q => hA.getD q 0
  let hBP := prepareGather 18 fun q => hB.getD q 0
  let hCP := prepareGather 18 fun q => hC.getD q 0
  spBotStreamsGo rLo7 rLo7P hAP hBP hCP hA hB hC eqLo7P encP 0 0

private def xChunkFactorB (r12 y9 : List FE2) (baseChunk : ℕ) : FE2 :=
  if r12.length = 12 ∧ y9.length = 9 then
    m2B (m2B (eqPtFB (r12.take 2) (y9.take 2)) (eqAtFB (r12.drop 2) (32 * baseChunk + 15))) (eqAtFB (y9.drop 2) 15) +
    m2B (m2B (eqPtFB (r12.take 6) (y9.take 6)) (eqAtFB (r12.drop 6) (2 * baseChunk + 1))) (eqAtFB (y9.drop 6) 1) +
    m2B (eqPtFB (r12.take 7) (y9.take 7)) (
      m2B (eqAtFB (r12.drop 7) (baseChunk + 1)) (eqAtFB (y9.drop 7) 1) +
      m2B (eqAtFB (r12.drop 7) (baseChunk + 2)) (eqAtFB (y9.drop 7) 2) +
      m2B (eqAtFB (r12.drop 7) (baseChunk + 3)) (eqAtFB (y9.drop 7) 3))
  else
    xChunkFactor r12 y9 baseChunk

private theorem eqPtPoly_eq_eqPtF (a b : List FE2) : KBB.eqPtPoly a b = eqPtF a b := rfl

private theorem xChunkFactorB_eq (r12 y9 : List FE2) (baseChunk : ℕ) :
    xChunkFactorB r12 y9 baseChunk = xChunkFactor r12 y9 baseChunk := by
  unfold xChunkFactorB
  split_ifs with hlen
  · conv_rhs => unfold xChunkFactor; rw [if_pos hlen]
    simp only [m2B_mul, eqAtFB_eq, eqPtFB_eq, eqPtPoly_eq_eqPtF]
  · rfl

-- In the X10 block the last two bits are Boolean coordinates. Only
-- the zero corner contributes the first two terms. Each other corner
-- selects exactly one term from the last three.
private def xCorner (r lo : List FE2) (j b : ℕ) : FE2 :=
  if lo.length = 7 ∧ r.length = 12 ∧ j < 4 then
    if j = 0 then
      m2B (m2B (eqPtFB (r.take 2) (lo.take 2)) (eqAtFB (r.drop 2) (32*b+15))) (eqAtFB (lo.drop 2) 15) +
      m2B (m2B (eqPtFB (r.take 6) (lo.take 6)) (eqAtFB (r.drop 6) (2*b+1))) (eqAtFB (lo.drop 6) 1)
    else m2B (eqPtFB (r.take 7) lo) (eqAtFB (r.drop 7) (b+j))
  else xChunkFactorB r (lo ++ bitsF j 2) b

private theorem xCorner_eq (r lo : List FE2) (j b : ℕ) :
    xCorner r lo j b = xChunkFactorB r (lo ++ bitsF j 2) b := by
  unfold xCorner
  split_ifs with h hj
  all_goals try rfl
  all_goals
    obtain ⟨hl,hr,hlt⟩ := h
    rw [xChunkFactorB, if_pos (by simp [hl,hr,bitsF_length])]
    rw [List.take_append_of_le_length (show 2 ≤ lo.length by omega),
        List.take_append_of_le_length (show 6 ≤ lo.length by omega),
        List.take_append_of_le_length (show 7 ≤ lo.length by omega),
        List.drop_append_of_le_length (show 2 ≤ lo.length by omega),
        List.drop_append_of_le_length (show 6 ≤ lo.length by omega),
        List.drop_append_of_le_length (show 7 ≤ lo.length by omega)]
    simp only [show lo.take 7 = lo by simp [← hl], show lo.drop 7 = [] by simp [← hl],
      List.nil_append, eqAtFB_eq, eqAtF_append, List.length_drop, hl, m2B_mul]
    have he (w : ℕ) (hw : w < 4) : eqAtF (bitsF j 2 : List FE2) w = if w = j then 1 else 0 := eqAtF_bitsF_lt (m := 2) hlt hw
    simp only [show (2 : ℕ) ^ (7 - 2) = 32 from rfl, show (2 : ℕ) ^ (7 - 6) = 2 from rfl, show (15 : ℕ) / 32 = 0 from rfl, show (1 : ℕ) / 2 = 0 from rfl, he 0 (by decide), he 1 (by decide), he 2 (by decide), he 3 (by decide)]
    interval_cases j <;> simp_all

-- Each projection uses the same ten high weights for all 32 conjugates.
-- Keep the low evaluations local to one conjugate and share them across j.
-- Retain both the point and the evaluator. A single-function wrapper
-- erases to a curried function and repeats all five low evaluations.
private structure CornerRow where
  point : List FE2
  read : ℕ → ℕ → FE2

private structure Corners where
  row : List FE2 → CornerRow

private def uncachedCorners (r : List FE2) : Corners := ⟨fun lo => ⟨lo, xCorner r lo⟩⟩

@[noinline] private def cornerPlan (r : List FE2) : Corners :=
  let fixed := fun b => (eqAtFB (r.drop 2) (32*b+15), eqAtFB (r.drop 6) (2*b+1),
    eqAtFB (r.drop 7) (b+1), eqAtFB (r.drop 7) (b+2), eqAtFB (r.drop 7) (b+3))
  let a := fixed 12
  let c := fixed 25
  ⟨fun lo =>
    let e2 := eqPtFB (r.take 2) (lo.take 2)
    let e6 := eqPtFB (r.take 6) (lo.take 6)
    let e7 := eqPtFB (r.take 7) lo
    let l2 := eqAtFB (lo.drop 2) 15
    let l6 := eqAtFB (lo.drop 6) 1
    ⟨lo, fun j b =>
      if lo.length = 7 ∧ r.length = 12 ∧ j < 4 ∧ (b = 12 ∨ b = 25) then
        let t := if b = 12 then a else c
        if j = 0 then m2B (m2B e2 t.1) l2 + m2B (m2B e6 t.2.1) l6
        else m2B e7 (if j = 1 then t.2.2.1 else if j = 2 then t.2.2.2.1 else t.2.2.2.2)
      else xCorner r lo j b⟩⟩

private theorem cornerPlan_eq (r : List FE2) : cornerPlan r = uncachedCorners r := by
  unfold cornerPlan uncachedCorners
  dsimp only
  apply congrArg Corners.mk
  funext lo
  apply congrArg (CornerRow.mk lo)
  funext j b
  split
  · rename_i h
    obtain ⟨hl,hr,hj,hb⟩ := h
    conv_rhs => rw [xCorner, if_pos ⟨hl,hr,hj⟩]
    rcases hb with rfl | rfl <;> interval_cases j <;> simp +decide only [↓reduceIte]
  · rfl

private def spBotX10Go (corner : ℕ → ℕ → FE2) (lxP sKAP : Array GatherFactor) (jLo2 : ℕ) (acc : FE2) : FE2 :=
  if jLo2 < 4 then
    let sX1 := sumU (fun jHi4 =>
      multiplyGatherFactors (lxP.getD jHi4 defaultGF) (sKAP.getD (8 * jHi4 + 4 + jLo2) defaultGF)) 0 16
    let sX0 := sumU (fun jHi4 =>
      multiplyGatherFactors (lxP.getD jHi4 defaultGF) (sKAP.getD (8 * jHi4 + jLo2) defaultGF)) 0 16
    let term := m2B (corner jLo2 12) sX1 + m2B (corner jLo2 25) sX0
    spBotX10Go corner lxP sKAP (jLo2 + 1) (acc + term)
  else acc
termination_by 4 - jLo2

private def spBotX10 (plan : Corners) (m0 : FE2) (loK : List FE2) (hiTabK : Array FE2)
    (sKAP : Array GatherFactor) (encArr : Array FE2) : FE2 :=
  let h62 := hiTabK.getD 62 0
  let h62P := prepareField h62
  let lxP := prepareGather 16 fun u =>
    if u = 0 then m2Prepared h62P (encArr.getD 0 0) + m2B (encArr.getD 16 0) (hiTabK.getD 63 0)
    else m2Prepared h62P (encArr.getD u 0)
  m2B m0 (spBotX10Go (plan.row loK.tail).read lxP sKAP 0 0)

private def mkEncArrGo (wt1P sigKP : @& Array GatherFactor) (l : ℕ) (acc : Array FE2) : Array FE2 :=
  if l < 25 then mkEncArrGo wt1P sigKP (l + 1) (acc.push (dotGFArr wt1P sigKP (64 * l) 0 64))
  else acc
termination_by 25 - l

private theorem mkEncArrGo_eq (wt1P sigKP : Array GatherFactor) :
    ∀ (d l : ℕ) (acc : Array FE2), 25 - l = d → l ≤ 25 →
      (mkEncArrGo wt1P sigKP l acc).toList =
        acc.toList ++ ((List.range' l (25 - l)).map fun j => dotGFArr wt1P sigKP (64 * j) 0 64)
  | 0, l, acc, hd, hle => by
    rw [mkEncArrGo, ite_eq_right (by omega), hd, List.range'_zero]; simp
  | d + 1, l, acc, hd, hle => by
    have hlt : l < 25 := by omega
    rw [mkEncArrGo, ite_eq_left hlt, mkEncArrGo_eq wt1P sigKP d (l + 1) _ (by omega) (by omega),
      show 25 - l = (25 - (l + 1)) + 1 by omega, List.range'_succ]
    simp [Array.toList_push, List.append_assoc]

private theorem mkEncArrGo_eq_ofFn (wt1P sigKP : Array GatherFactor) :
    mkEncArrGo wt1P sigKP 0 (Array.mkEmpty 25) =
      Array.ofFn (n := 25) fun l => dotGFArr wt1P sigKP (64 * l.1) 0 64 := by
  apply Array.ext'
  rw [mkEncArrGo_eq wt1P sigKP 25 0 _ rfl (by omega)]
  simp only [Array.mkEmpty_eq, Array.toList_empty, List.nil_append, Nat.sub_zero, Array.toList_ofFn]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range', Nat.zero_add, Nat.one_mul, List.getElem_ofFn]

/-- Fast `O(1)` factored `spBot` (`spFrobWtB_botF`, all 6 `SP-NO-SEG0` components sharing `encArr`, `eqLo7P`, `encP`, `sKAP`). -/
def spBotDot7U6 (r12 ptLo7 : List FE2) (m0 r12b0 r12b1 : FE2)
    (eqXHi eqSeg rLo7 rHi4 rHi5 : Array FE2) (rLo7P wt1P : Array GatherFactor)
    (loK hiK : List FE2) (eqLo7K hiTabK sKA : Array FE2) (sigKP : Array GatherFactor) : FE2 :=
  let encArr := mkEncArrGo wt1P sigKP 0 (Array.mkEmpty 25)
  let eqLo7P := prepareGather 128 fun a => eqLo7K.getD a 0
  let encP := prepareGather 17 fun l => encArr.getD l 0
  let sKAP := prepareGather 128 fun i => sKA.getD i 0
  spBotHi5 ptLo7 eqXHi eqSeg loK hiTabK sKA encArr +
  spBotYCont m0 rLo7P rHi5 eqLo7P hiTabK sKA encArr +
  spBotStreams m0 r12b0 r12b1 rLo7 rHi4 rLo7P eqLo7P encP sKA hiK +
  spBotX10 (uncachedCorners r12) m0 loK hiTabK sKAP encArr

/-- Helper: `eqAtF (lo7 ++ cubePtF 7 j ++ [hi0]) y = eqAtF lo7 (y%128) * (if j = (y/128)%128 then 1 else 0) * eqAtF [hi0] (y/16384)`. -/
private theorem eqAtF_stream15_split (lo7 : List FE2) (hlo7 : lo7.length = 7) (j : ℕ) (hj : j < 128)
    (hi0 : FE2) (y : ℕ) (hy : y < 2 ^ 15) :
    eqAtF (lo7 ++ cubePtF 7 j ++ [hi0]) y =
      eqAtF lo7 (y % 128) * (if j = (y / 128) % 128 then 1 else 0) *
        (if y / 128 < 128 then 1 + hi0 else hi0) := by
  rw [eqAtF_append, eqAtF_append, hlo7, List.length_append, hlo7, cubePtF_length,
    eqAtF_mod lo7 y, hlo7, show (2 : ℕ) ^ 7 = 128 from rfl,
    show (2 : ℕ) ^ (7 + 7) = 16384 from rfl, cubePtF_eq_bitsF, eqAtF_mod (bitsF j 7), bitsF_length,
    show (2 : ℕ) ^ 7 = 128 from rfl,
    eqAtF_bitsF_lt (m := 7) (show j < 2 ^ 7 by omega) (show y / 128 % 128 < 2 ^ 7 by omega)]
  have hbit : eqAtF [hi0] (y / 16384) = if y / 128 < 128 then 1 + hi0 else hi0 := by
    have hq : y / 16384 = 0 ∨ y / 16384 = 1 := by omega
    rcases hq with h0 | h1
    · rw [h0, ite_eq_left (by omega), eqAtF_succ]; simp [E2V.eqAtF]
    · rw [h1, ite_eq_right (by omega), eqAtF_succ]; simp [E2V.eqAtF]
  rw [hbit]; simp only [eq_comm]

/-- Helper: `eqAtF r12 (128 * u + a) = eqAtF (r12.take 7) a * eqAtF (r12.drop 7) u` for `r12.length = 12, a < 128`. -/
private theorem eqAtF_r12_75 (r12 : List FE2) (hr : r12.length = 12) (u a : ℕ) (ha : a < 128) :
    eqAtF r12 (128 * u + a) = eqAtF (r12.take 7) a * eqAtF (r12.drop 7) u := by
  conv_lhs => rw [← List.take_append_drop 7 r12]
  have ht : (r12.take 7).length = 7 := by simp [hr]
  rw [eqAtF_append, ht, eqAtF_mod (r12.take 7), ht, show (2 : ℕ) ^ 7 = 128 from rfl,
    Nat.mul_add_mod, Nat.mod_eq_of_lt ha, Nat.mul_add_div (by norm_num : 0 < 128), Nat.div_eq_of_lt ha, add_zero]

/-- Helper: `eqAtF r11 (128 * xh + xl) = eqAtF (r11.take 7) xl * eqAtF (r11.drop 7) xh` for `r11.length = 11, xl < 128`. -/
private theorem eqAtF_r11_74 (r11 : List FE2) (hr : r11.length = 11) (xh xl : ℕ) (hxl : xl < 128) :
    eqAtF r11 (128 * xh + xl) = eqAtF (r11.take 7) xl * eqAtF (r11.drop 7) xh := by
  conv_lhs => rw [← List.take_append_drop 7 r11]
  have ht : (r11.take 7).length = 7 := by simp [hr]
  rw [eqAtF_append, ht, eqAtF_mod (r11.take 7), ht, show (2 : ℕ) ^ 7 = 128 from rfl,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hxl, Nat.mul_add_div (by norm_num : 0 < 128), Nat.div_eq_of_lt hxl, add_zero]

private theorem sum_contBlock (r12 lo7 : List FE2) (hr : r12.length = 12) (_hlo7 : lo7.length = 7)
    (sKA : Array FE2) (s2 : ℕ) (u : ℕ) (_hu : u < 31) :
    ∑ a ∈ range 128, eqAtF r12 (128 * u + a + 1) * eqAtF lo7 a * sKA.getD (32 * s2 + u) 0 =
      (eqAtF (r12.drop 7) u * (∑ a ∈ range 127, eqAtF (r12.take 7) (a + 1) * eqAtF lo7 a) +
       eqAtF (r12.drop 7) (u + 1) * (eqAtF (r12.take 7) 0 * eqAtF lo7 127)) * sKA.getD (32 * s2 + u) 0 := by
  rw [Finset.sum_range_succ, add_mul, Finset.mul_sum, Finset.sum_mul]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun a ha => ?_
    have ha' := Finset.mem_range.mp ha
    rw [show 128 * u + a + 1 = 128 * u + (a + 1) by omega, eqAtF_r12_75 r12 hr u (a + 1) (by omega)]; ring
  · rw [show 128 * u + 127 + 1 = 128 * (u + 1) + 0 by omega, eqAtF_r12_75 r12 hr (u + 1) 0 (by omega)]; ring

private theorem cmTabF_4l_eq (r11 Y : List FE2) (N l : ℕ) (hl : l < 17) :
    (cmTabF r11 [] Y N 1).getD (4 * l) 0 = ∑ x ∈ range N, eqAtF r11 x * eqAtF Y (17 * x + l) := by
  apply FE2.toE2_injective
  rw [cmTabF_spec Y r11 [] N 1 (4 * l) (by omega), ← coe_tE, map_sum]
  unfold C44.cmTab C44.cmF
  rw [show 4 * l / 4 = l by omega, show 4 * l / 2 % 2 = 0 by omega, show 4 * l % 2 = 0 by omega,
    Nat.add_zero, Nat.add_zero]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Finset.sum_range_one, List.map_nil, Nat.add_zero, show E2V.eqAtF ([] : List E2) 0 = 1 from rfl,
    mul_one, map_mul, map_eqAtF, coe_tE]

private theorem list_range'_eq_map (a : ℕ) : ∀ n : ℕ, List.range' a n = (List.range n).map (a + ·)
  | 0 => rfl
  | n + 1 => by
    rw [List.range'_succ, List.range_succ_eq_map, List.map_cons, List.map_map, list_range'_eq_map (a + 1) n]
    congr 1
    refine List.map_congr_left fun x _ => ?_
    simp [Function.comp_apply]; omega

private theorem sumU_range_finset (f : ℕ → U6) (a b : ℕ) :
    sumU f a b = ∑ i ∈ range (b - a), (f (a + i)).fin := by
  rw [sumU_eq, list_range'_eq_map, List.map_map, ← list_range_sum_eq_finset]
  rfl

private theorem spBotStreams_row_eq (rLo7 encArr eqLo7K H : Array FE2) (xl : ℕ) (_hxl : xl < 128) :
    let eqLo7P := prepareGather 128 fun a => eqLo7K.getD a 0
    let encP := prepareGather 17 fun l => encArr.getD l 0
    (let base := 17 * xl
     let q0 := base >>> 7
     let r0 := base &&& 127
     if r0 + 17 ≤ 128 then
       m2B (m2B (rLo7.getD xl 0) (H.getD q0 0)) (dotGFArr encP eqLo7P 0 r0 17)
     else
       let cut := 128 - r0
       m2B (rLo7.getD xl 0)
         (m2B (H.getD q0 0) (dotGFArr encP eqLo7P 0 r0 cut) +
          m2B (H.getD (q0 + 1) 0) (dotGFArr encP eqLo7P cut 0 (17 - cut)))) =
    rLo7.getD xl 0 * ∑ l ∈ range 17, encArr.getD l 0 *
      (eqLo7K.getD ((17 * xl + l) % 128) 0 * H.getD ((17 * xl + l) / 128) 0) := by
  dsimp only
  have hq0 : (17 * xl) >>> 7 = (17 * xl) / 128 := by simpa using Nat.shiftRight_eq_div_pow (17 * xl) 7
  have hr0 : (17 * xl) &&& 127 = (17 * xl) % 128 := by simpa using Nat.and_two_pow_sub_one_eq_mod (17 * xl) 7
  rw [hq0, hr0]
  set q0 := (17 * xl) / 128
  set r0 := (17 * xl) % 128
  have hr0lt : r0 < 128 := Nat.mod_lt _ (by norm_num)
  have hbase : 17 * xl = 128 * q0 + r0 := (Nat.div_add_mod (17 * xl) 128).symm
  split_ifs with hle
  · rw [dotGFArr_eq, sumU_range_finset, Nat.sub_zero, m2B_mul, m2B_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl' := Finset.mem_range.mp hl
    rw [gf0_eq_defaultGF, Nat.zero_add, Nat.zero_add, prepareGather_getD 17 _ l hl', prepareGather_getD 128 _ (r0 + l) (by omega),
      multiplyGatherFactors_eq, fin_m2U_eq,
      show (17 * xl + l) % 128 = r0 + l by omega,
      show (17 * xl + l) / 128 = q0 by omega]
    ring
  · set cut := 128 - r0
    have hcut : cut < 17 := by omega
    have h17 : (17 : ℕ) = cut + (17 - cut) := by omega
    have hr17 : range 17 = range (cut + (17 - cut)) := congrArg range h17
    rw [m2B_mul, m2B_mul, m2B_mul, dotGFArr_eq, dotGFArr_eq, sumU_range_finset, sumU_range_finset,
      Nat.sub_zero, Nat.sub_zero]
    conv_lhs => simp only [mul_add, Finset.mul_sum]
    conv_rhs => rw [hr17, Finset.sum_range_add]; simp only [mul_add, Finset.mul_sum]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun l hl => ?_
      have hl' := Finset.mem_range.mp hl
      rw [gf0_eq_defaultGF, Nat.zero_add, Nat.zero_add, prepareGather_getD 17 _ l (by omega), prepareGather_getD 128 _ (r0 + l) (by omega),
        multiplyGatherFactors_eq, fin_m2U_eq,
        show (17 * xl + l) % 128 = r0 + l by omega,
        show (17 * xl + l) / 128 = q0 by omega]
      ring
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      rw [gf0_eq_defaultGF, Nat.zero_add, Nat.zero_add, prepareGather_getD 17 _ (cut + i) (by omega),
        prepareGather_getD 128 _ i (by omega),
        multiplyGatherFactors_eq, fin_m2U_eq,
        show (17 * xl + (cut + i)) % 128 = i by omega,
        show (17 * xl + (cut + i)) / 128 = q0 + 1 by omega]
      ring

private theorem spBotStreamsGo_step (rLo7 : Array FE2) (rLo7P hAP hBP hCP : Array GatherFactor) (hA hB hC : Array FE2)
    (eqLo7P encP : Array GatherFactor) (xl : ℕ) (acc : FE2) :
    spBotStreamsGo rLo7 rLo7P hAP hBP hCP hA hB hC eqLo7P encP xl acc =
      if xl < 128 then
        let base := 17 * xl
        let q0 := base >>> 7
        let r0 := base &&& 127
        let row :=
          if r0 + 17 ≤ 128 then
            let HP := if xl < 11 then hCP else if xl < 54 then hBP else hAP
            m2B ((multiplyGatherFactors (rLo7P.getD xl defaultGF) (HP.getD q0 defaultGF)).fin)
              (dotGFArr encP eqLo7P 0 r0 17)
          else
            let H := if xl < 11 then hC else if xl < 54 then hB else hA
            let cut := 128 - r0
            m2B (rLo7.getD xl 0)
              (m2B (H.getD q0 0) (dotGFArr encP eqLo7P 0 r0 cut) +
               m2B (H.getD (q0 + 1) 0) (dotGFArr encP eqLo7P cut 0 (17 - cut)))
        spBotStreamsGo rLo7 rLo7P hAP hBP hCP hA hB hC eqLo7P encP (xl + 1) (acc + row)
      else acc := by
  conv_lhs => unfold spBotStreamsGo

private theorem spBotStreamsGo_eq (rLo7 : Array FE2) (hA hB hC : Array FE2) (eqLo7K encArr : Array FE2) :
    ∀ (d xl : ℕ) (acc : FE2), 128 - xl = d → xl ≤ 128 →
      let rLo7P := prepareGather 128 fun a => rLo7.getD a 0
      let hAP := prepareGather 18 fun q => hA.getD q 0
      let hBP := prepareGather 18 fun q => hB.getD q 0
      let hCP := prepareGather 18 fun q => hC.getD q 0
      let eqLo7P := prepareGather 128 fun a => eqLo7K.getD a 0
      let encP := prepareGather 17 fun l => encArr.getD l 0
      spBotStreamsGo rLo7 rLo7P hAP hBP hCP hA hB hC eqLo7P encP xl acc =
        acc + ∑ i ∈ range (128 - xl), rLo7.getD (xl + i) 0 * ∑ l ∈ range 17,
          encArr.getD l 0 * (eqLo7K.getD ((17 * (xl + i) + l) % 128) 0 *
            (if xl + i < 11 then hC else if xl + i < 54 then hB else hA).getD ((17 * (xl + i) + l) / 128) 0)
  | 0, xl, acc, hd, hle => by
    dsimp only
    rw [spBotStreamsGo_step, ite_eq_right (by omega), hd, Finset.range_zero, Finset.sum_empty, add_zero]
  | d + 1, xl, acc, hd, hle => by
    dsimp only
    have hxl : xl < 128 := by omega
    rw [spBotStreamsGo_step, ite_eq_left hxl]; dsimp only
    rw [spBotStreamsGo_eq rLo7 hA hB hC eqLo7K encArr d (xl + 1) _ (by omega) (by omega)]
    have hq0lt : (17 * xl) >>> 7 < 18 := by
      rw [Nat.shiftRight_eq_div_pow]; norm_num; omega
    have hrow :
        (let base := 17 * xl; let q0 := base >>> 7; let r0 := base &&& 127
         if r0 + 17 ≤ 128 then
           let HP := if xl < 11 then (prepareGather 18 fun q => hC.getD q 0) else if xl < 54 then (prepareGather 18 fun q => hB.getD q 0) else (prepareGather 18 fun q => hA.getD q 0)
           m2B (multiplyGatherFactors ((prepareGather 128 fun a => rLo7.getD a 0).getD xl defaultGF) (HP.getD q0 defaultGF)).fin
             (dotGFArr (prepareGather 17 fun l => encArr.getD l 0) (prepareGather 128 fun a => eqLo7K.getD a 0) 0 r0 17)
         else
           let H := if xl < 11 then hC else if xl < 54 then hB else hA
           let cut := 128 - r0
           m2B (rLo7.getD xl 0)
             (m2B (H.getD q0 0) (dotGFArr (prepareGather 17 fun l => encArr.getD l 0) (prepareGather 128 fun a => eqLo7K.getD a 0) 0 r0 cut) +
              m2B (H.getD (q0 + 1) 0) (dotGFArr (prepareGather 17 fun l => encArr.getD l 0) (prepareGather 128 fun a => eqLo7K.getD a 0) cut 0 (17 - cut)))) =
        rLo7.getD xl 0 * ∑ l ∈ range 17, encArr.getD l 0 * (eqLo7K.getD ((17 * xl + l) % 128) 0 *
          (if xl < 11 then hC else if xl < 54 then hB else hA).getD ((17 * xl + l) / 128) 0) := by
      have hmulP :
          (multiplyGatherFactors ((prepareGather 128 fun a => rLo7.getD a 0).getD xl defaultGF)
            ((if xl < 11 then prepareGather 18 fun q => hC.getD q 0
              else if xl < 54 then prepareGather 18 fun q => hB.getD q 0
              else prepareGather 18 fun q => hA.getD q 0).getD ((17 * xl) >>> 7) defaultGF)).fin =
          m2B (rLo7.getD xl 0) ((if xl < 11 then hC else if xl < 54 then hB else hA).getD ((17 * xl) >>> 7) 0) := by
        rw [prepareGather_getD 128 _ xl hxl]
        by_cases h11 : xl < 11
        · simp only [h11, ↓reduceIte]; rw [prepareGather_getD 18 _ _ hq0lt, multiplyGatherFactors_eq, fin_m2U_eq, m2B_mul]
        · by_cases h54 : xl < 54
          · simp only [h11, h54, ↓reduceIte]; rw [prepareGather_getD 18 _ _ hq0lt, multiplyGatherFactors_eq, fin_m2U_eq, m2B_mul]
          · simp only [h11, h54, ↓reduceIte]; rw [prepareGather_getD 18 _ _ hq0lt, multiplyGatherFactors_eq, fin_m2U_eq, m2B_mul]
      dsimp only
      by_cases hle' : ((17 * xl) &&& 127) + 17 ≤ 128
      · rw [ite_eq_left hle', hmulP]
        have := spBotStreams_row_eq rLo7 encArr eqLo7K (if xl < 11 then hC else if xl < 54 then hB else hA) xl hxl
        dsimp only at this; rw [ite_eq_left hle'] at this; exact this
      · rw [ite_eq_right hle']
        have := spBotStreams_row_eq rLo7 encArr eqLo7K (if xl < 11 then hC else if xl < 54 then hB else hA) xl hxl
        dsimp only at this; rw [ite_eq_right hle'] at this; exact this
    rw [hrow]
    conv_rhs =>
      rw [show 128 - xl = 1 + (128 - (xl + 1)) by omega, Finset.sum_range_add, Finset.sum_range_one]
    simp only [add_zero, add_assoc]

private theorem spBotX10Go_step (r12 loK : List FE2) (lxP sKAP : Array GatherFactor) (jLo2 : ℕ) (acc : FE2) :
    spBotX10Go (xCorner r12 loK.tail) lxP sKAP jLo2 acc =
      if jLo2 < 4 then
        let sX1 := sumU (fun jHi4 =>
          multiplyGatherFactors (lxP.getD jHi4 defaultGF) (sKAP.getD (8 * jHi4 + 4 + jLo2) defaultGF)) 0 16
        let sX0 := sumU (fun jHi4 =>
          multiplyGatherFactors (lxP.getD jHi4 defaultGF) (sKAP.getD (8 * jHi4 + jLo2) defaultGF)) 0 16
        let term := m2B (xCorner r12 loK.tail jLo2 12) sX1 + m2B (xCorner r12 loK.tail jLo2 25) sX0
        spBotX10Go (xCorner r12 loK.tail) lxP sKAP (jLo2 + 1) (acc + term)
      else acc := by
  conv_lhs => unfold spBotX10Go

private theorem spBotX10Go_eq (r12 loK : List FE2) (lxVec sKA : Array FE2) :
    ∀ (d jLo2 : ℕ) (acc : FE2), 4 - jLo2 = d → jLo2 ≤ 4 →
      let lxP := prepareGather 16 fun u => lxVec.getD u 0
      let sKAP := prepareGather 128 fun i => sKA.getD i 0
      spBotX10Go (xCorner r12 loK.tail) lxP sKAP jLo2 acc =
        acc + ∑ i ∈ range (4 - jLo2),
          let y9 := loK.tail ++ bitsF (jLo2 + i) 2
          (xChunkFactor r12 y9 12 * (∑ jHi4 ∈ range 16, lxVec.getD jHi4 0 * sKA.getD (8 * jHi4 + 4 + (jLo2 + i)) 0) +
           xChunkFactor r12 y9 25 * (∑ jHi4 ∈ range 16, lxVec.getD jHi4 0 * sKA.getD (8 * jHi4 + (jLo2 + i)) 0))
  | 0, jLo2, acc, hd, hle => by
    dsimp only
    rw [spBotX10Go_step, ite_eq_right (by omega), hd, Finset.range_zero, Finset.sum_empty, add_zero]
  | d + 1, jLo2, acc, hd, hle => by
    dsimp only
    have hj : jLo2 < 4 := by omega
    rw [spBotX10Go_step, ite_eq_left hj]; dsimp only
    rw [spBotX10Go_eq r12 loK lxVec sKA d (jLo2 + 1) _ (by omega) (by omega)]
    have hsX1 : sumU (fun jHi4 => multiplyGatherFactors ((prepareGather 16 fun u => lxVec.getD u 0).getD jHi4 defaultGF)
        ((prepareGather 128 fun i => sKA.getD i 0).getD (8 * jHi4 + 4 + jLo2) defaultGF)) 0 16 =
        ∑ jHi4 ∈ range 16, lxVec.getD jHi4 0 * sKA.getD (8 * jHi4 + 4 + jLo2) 0 := by
      rw [sumU_range_finset, Nat.sub_zero]
      refine Finset.sum_congr rfl fun jHi4 hjHi4 => ?_
      have hjHi4' := Finset.mem_range.mp hjHi4
      rw [Nat.zero_add, prepareGather_getD 16 _ jHi4 hjHi4',
        prepareGather_getD 128 _ (8 * jHi4 + 4 + jLo2) (by omega), multiplyGatherFactors_eq, fin_m2U_eq]
    have hsX0 : sumU (fun jHi4 => multiplyGatherFactors ((prepareGather 16 fun u => lxVec.getD u 0).getD jHi4 defaultGF)
        ((prepareGather 128 fun i => sKA.getD i 0).getD (8 * jHi4 + jLo2) defaultGF)) 0 16 =
        ∑ jHi4 ∈ range 16, lxVec.getD jHi4 0 * sKA.getD (8 * jHi4 + jLo2) 0 := by
      rw [sumU_range_finset, Nat.sub_zero]
      refine Finset.sum_congr rfl fun jHi4 hjHi4 => ?_
      have hjHi4' := Finset.mem_range.mp hjHi4
      rw [Nat.zero_add, prepareGather_getD 16 _ jHi4 hjHi4',
        prepareGather_getD 128 _ (8 * jHi4 + jLo2) (by omega), multiplyGatherFactors_eq, fin_m2U_eq]
    rw [hsX1, hsX0, m2B_mul, m2B_mul, xCorner_eq, xCorner_eq, xChunkFactorB_eq, xChunkFactorB_eq, show 4 - jLo2 = 1 + (4 - (jLo2 + 1)) by omega,
      Finset.sum_range_add, Finset.sum_range_one]
    have hshift : ∑ i ∈ range (4 - (jLo2 + 1)),
          (xChunkFactor r12 (loK.tail ++ bitsF (jLo2 + 1 + i) 2) 12 *
            (∑ jHi4 ∈ range 16, lxVec.getD jHi4 0 * sKA.getD (8 * jHi4 + 4 + (jLo2 + 1 + i)) 0) +
           xChunkFactor r12 (loK.tail ++ bitsF (jLo2 + 1 + i) 2) 25 *
            (∑ jHi4 ∈ range 16, lxVec.getD jHi4 0 * sKA.getD (8 * jHi4 + (jLo2 + 1 + i)) 0)) =
        ∑ i ∈ range (4 - (jLo2 + 1)),
          (xChunkFactor r12 (loK.tail ++ bitsF (jLo2 + (1 + i)) 2) 12 *
            (∑ jHi4 ∈ range 16, lxVec.getD jHi4 0 * sKA.getD (8 * jHi4 + 4 + (jLo2 + (1 + i))) 0) +
           xChunkFactor r12 (loK.tail ++ bitsF (jLo2 + (1 + i)) 2) 25 *
            (∑ jHi4 ∈ range 16, lxVec.getD jHi4 0 * sKA.getD (8 * jHi4 + (jLo2 + (1 + i))) 0)) :=
      Finset.sum_congr rfl fun i _ => by simp only [add_assoc]
    rw [hshift]; simp only [add_zero]; ring

private theorem spBotDot7U6_eq (sp : KClaimF) (k : ℕ) (hk : k < 32) (lo hi s : List FE2)
    (hsp : sp.point.length = 15) (hlo : lo.length = 8) (hhi : hi.length = 6) :
    let r12 := sp.point.take 12
    spBotDot7U6 r12 (sp.point.take 7) (eqAtFB (sp.point.drop 12) 0)
        (eqAtFB (r12.drop 11) 0) (eqAtFB (r12.drop 11) 1)
        (eqKernelAFB (r12.drop 7)) (eqKernelAFB (sp.point.drop 12))
        (eqKernelAFB (r12.take 7)) (eqKernelAFB ((r12.take 11).drop 7)) (eqKernelAFB (r12.drop 7))
        (prepareGather 128 fun a => (eqKernelAFB (r12.take 7)).getD a 0)
        (prepareGather 1600 fun i => sp.weights.getD i 0)
        (lo.map (frobFE2 k)) (hi.map (frobFE2 k))
        (eqKernelAFB (lo.map (frobFE2 k)).tail) (eqKernelAFB (hi.map (frobFE2 k)))
        (s.map (frobFE2 k)).toArray (prepareGather 64 fun z => ((sigArr0 (lo.headD 0)).map (frobFE2 k)).getD z 0) =
      frobFE2 k (dot7 (spFrobWtB_botF sp ⟨k, hk⟩) lo hi s) := by
  dsimp only
  set r12 := sp.point.take 12
  set loK := lo.map (frobFE2 k)
  set hiK := hi.map (frobFE2 k)
  set sKA := (s.map (frobFE2 k)).toArray
  set sigK := (sigArr0 (lo.headD 0)).map (frobFE2 k)
  set hiTabK := eqKernelAFB hiK
  set eqLo7K := eqKernelAFB loK.tail
  have hr12 : r12.length = 12 := by simp [r12, hsp]
  have hloK : loK.length = 8 := by simp [loK, hlo]
  have hlo7K : loK.tail.length = 7 := by simp [hloK]
  have hhiK : hiK.length = 6 := by simp [hiK, hhi]
  set encArr := Array.ofFn (n := 25) fun l : Fin 25 =>
    dotGFArr (prepareGather 1600 fun i => sp.weights.getD i 0) (prepareGather 64 fun z => sigK.getD z 0) (64 * l.1) 0 64
  have hencArr : ∀ l < 25, encArr.getD l 0 =
      ∑ z ∈ range 64, sp.weights.getD (64 * l + z) 0 * sigK.getD z 0 := fun l hl => by
    rw [getD_ofFn 25 _ 0 l hl]; dsimp only
    rw [dotGFArr_eq, sumU_eq, Nat.sub_zero, ← List.range_eq_range', list_range_sum_eq_finset]
    refine Finset.sum_congr rfl fun z hz => ?_
    have hz' := Finset.mem_range.mp hz
    rw [gf0_eq_defaultGF, Nat.zero_add, prepareGather_getD 1600 _ (64 * l + z) (by omega), prepareGather_getD 64 _ z hz',
      multiplyGatherFactors_eq, fin_m2U_eq]
  have hencFrob : ∀ l < 25,
      frobFE2 k (eqPtF (bitsF 0 1) (lo.take 1) * encKF (sp.weights.toList.map (invFrobFE2 k)) l 0 +
                 eqPtF (bitsF 1 1) (lo.take 1) * encKF (sp.weights.toList.map (invFrobFE2 k)) l 1) =
        encArr.getD l 0 := fun l hl => (encK_frob_comb sp.weights lo hlo k l).trans (hencArr l hl).symm
  -- Split RHS `dot7` into the 6 additive components of `spFrobWtB_botF`
  have hbotSplit : ∀ j < 128,
      frobFE2 k (spFrobWtB_botF sp ⟨k, hk⟩ (lo ++ cubePtF 7 j ++ hi) * s.getD j 0) =
        frobFE2 k (
          (let ptK := sp.point.map (invFrobFE2 k); let wtK := sp.weights.toList.map (invFrobFE2 k); let r12K := ptK.take 12
           let pt := lo ++ cubePtF 7 j ++ hi
           eqPtF (ptK.take 7) ((pt.drop 1).take 7) * eqMask29 (r12K.drop 7) ((pt.drop 8).take 5) *
             ∑ c ∈ range 2, eqPtF (bitsF c 1) (pt.take 1) * ∑ m ∈ range 5, eqAtF (ptK.drop 12) (m + 1) *
               ∑ l ∈ range 25, eqPtF (bitsF (25 * m + l) 8) (pt.drop 13) * encKF wtK l c) * s.getD j 0) +
        frobFE2 k (
          (let ptK := sp.point.map (invFrobFE2 k); let wtK := sp.weights.toList.map (invFrobFE2 k); let r12K := ptK.take 12
           let pt := lo ++ cubePtF 7 j ++ hi
           eqAtF (ptK.drop 12) 0 * contShiftFast SPB.contRowsB r12K ((pt.drop 1).take 12) *
             ∑ c ∈ range 2, eqPtF (bitsF c 1) (pt.take 1) *
               ∑ l ∈ range 25, eqPtF (bitsF (125 + l) 8) (pt.drop 13) * encKF wtK l c) * s.getD j 0) +
        frobFE2 k (
          (let ptK := sp.point.map (invFrobFE2 k); let wtK := sp.weights.toList.map (invFrobFE2 k); let r12K := ptK.take 12
           let pt := lo ++ cubePtF 7 j ++ hi
           let tab1 := cmTabF (r12K.take 11) [] ((pt.drop 1).take 15) 1590 1
           let tab0 := cmTabF (r12K.take 11) [] ((pt.drop 1).take 15) 1163 1
           (eqAtF (ptK.drop 12) 0 * eqAtF (r12K.drop 11) 0 * eqPtF (bitsF 30 5) (pt.drop 16) *
             (eqPtF (bitsF 0 1) (pt.take 1) * (∑ l ∈ range 17, tab1.getD (4 * l) 0 * encKF wtK l 0) +
              eqPtF (bitsF 1 1) (pt.take 1) * (∑ l ∈ range 17, tab1.getD (4 * l) 0 * encKF wtK l 1)) +
            eqAtF (ptK.drop 12) 0 * eqAtF (r12K.drop 11) 1 * eqPtF (bitsF 29 5) (pt.drop 16) *
             (eqPtF (bitsF 0 1) (pt.take 1) * (∑ l ∈ range 17, tab0.getD (4 * l) 0 * encKF wtK l 0) +
              eqPtF (bitsF 1 1) (pt.take 1) * (∑ l ∈ range 17, tab0.getD (4 * l) 0 * encKF wtK l 1)))) * s.getD j 0) +
        frobFE2 k (
          (let ptK := sp.point.map (invFrobFE2 k); let wtK := sp.weights.toList.map (invFrobFE2 k); let r12K := ptK.take 12
           let pt := lo ++ cubePtF 7 j ++ hi
           let lX := eqPtF (bitsF 0 1) (pt.take 1) * (∑ l ∈ range 17, eqPtF (bitsF (992 + l) 10) (pt.drop 11) * encKF wtK l 0) +
                     eqPtF (bitsF 1 1) (pt.take 1) * (∑ l ∈ range 17, eqPtF (bitsF (992 + l) 10) (pt.drop 11) * encKF wtK l 1)
           (eqAtF (ptK.drop 12) 0 * xChunkFactor r12K ((pt.drop 1).take 9) 12 * eqPtF (bitsF 1 1) ((pt.drop 10).take 1) * lX +
            eqAtF (ptK.drop 12) 0 * xChunkFactor r12K ((pt.drop 1).take 9) 25 * eqPtF (bitsF 0 1) ((pt.drop 10).take 1) * lX)) * s.getD j 0) := by
    intro j _
    unfold spFrobWtB_botF
    have hn7 : ((sp.point.map (invFrobFE2 k)).take 7).length = 7 := by simp [hsp]
    dsimp only
    simp_rw [hn7]
    simp only [add_mul, frobFE2_add]; ring
  rw [dot7, frobFE2_sumR, sumR_congr' _ _ 128 hbotSplit, sumR_add_fn, sumR_add_fn, sumR_add_fn]
  unfold spBotDot7U6; dsimp only
  rw [mkEncArrGo_eq_ofFn]
  -- Match the 4 groups: Hi5, YCont, Stream1+Stream0, X1+X0
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
  · -- Component 1: Hi5
    unfold spBotHi5; simp only [dotLazy_eq, fin_m2U]
    rw [sumR_eq_sum', show (128 : ℕ) = 4 * 32 from rfl, sum_range_mulK 4 32]
    simp only [m2B_mul, sumRangeFE2_eq]
    have hhi5j : ∀ s2 ∈ range 4, ∀ u ∈ range 32,
        frobFE2 k ((eqPtF ((sp.point.map (invFrobFE2 k)).take 7) (((lo ++ cubePtF 7 (32 * s2 + u) ++ hi).drop 1).take 7) *
          eqMask29 (((sp.point.map (invFrobFE2 k)).take 12).drop 7) (((lo ++ cubePtF 7 (32 * s2 + u) ++ hi).drop 8).take 5) *
          ∑ c ∈ range 2, eqPtF (bitsF c 1) ((lo ++ cubePtF 7 (32 * s2 + u) ++ hi).take 1) *
            ∑ m ∈ range 5, eqAtF ((sp.point.map (invFrobFE2 k)).drop 12) (m + 1) *
              ∑ l ∈ range 25, eqPtF (bitsF (25 * m + l) 8) ((lo ++ cubePtF 7 (32 * s2 + u) ++ hi).drop 13) *
                encKF (sp.weights.toList.map (invFrobFE2 k)) l c) * s.getD (32 * s2 + u) 0) =
        ∑ l ∈ range 25, ∑ m ∈ range 5,
          eqPtFB (sp.point.take 7) loK.tail *
            (eqAtF (sp.point.drop 12) (m + 1) * eqAtF hiK ((25 * m + l) / 4) * encArr.getD l 0) *
            (if s2 = (25 * m + l) % 4 then (if u < 29 then eqAtF (r12.drop 7) u * sKA.getD (32 * s2 + u) 0 else 0) else 0) := by
      intro s2 hs2 u hu
      have hs2' := Finset.mem_range.mp hs2; have hu' := Finset.mem_range.mp hu
      have hsplit7 : cubePtF 7 (32 * s2 + u) = cubePtF 5 u ++ cubePtF 2 s2 := cubePtF_split 5 2 s2 u (by omega)
      have hloDrop1 : ((loK ++ cubePtF 7 (32 * s2 + u) ++ hiK).drop 1).take 7 = loK.tail := by
        rw [List.append_assoc, List.drop_append_of_le_length (by omega),
          List.take_append_of_le_length (by simp [hloK]), List.drop_one, List.take_of_length_le (by simp [hloK])]
      have hmid5 : ((loK ++ cubePtF 7 (32 * s2 + u) ++ hiK).drop 8).take 5 = cubePtF 5 u := by
        rw [List.append_assoc, show (8 : ℕ) = loK.length from hloK.symm, List.drop_left,
          hsplit7, List.append_assoc, List.take_append_of_le_length (by simp [cubePtF_length]),
          List.take_of_length_le (by simp [cubePtF_length])]
      have hhi8 : (loK ++ cubePtF 7 (32 * s2 + u) ++ hiK).drop 13 = cubePtF 2 s2 ++ hiK := by
        rw [List.append_assoc, List.drop_append, hloK, List.drop_eq_nil_of_le (by omega), List.nil_append,
          hsplit7, List.append_assoc, show (13 - 8 : ℕ) = (cubePtF 5 u).length from by rw [cubePtF_length],
          List.drop_left]
      have ht1 : (lo ++ cubePtF 7 (32 * s2 + u) ++ hi).take 1 = lo.take 1 := by
        rw [List.append_assoc, List.take_append_of_le_length (by omega)]
      rw [frobFE2_mul, frobFE2_getD, ← getD_toArray, frobFE2_mul, frobFE2_mul, frobFE2_eqPtF, frobFE2_eqMask29,
        frobFE2_sum]
      simp only [List.map_take, List.map_drop, map_frob_invFrob, List.map_append, frobFE2_cubePtF]
      rw [hloDrop1, hmid5, eqPtFB_eq, eqMask29_cubePtF5 _ u hu', Finset.sum_range_succ, Finset.sum_range_one]
      have hsumML : frobFE2 k (eqPtF (bitsF 0 1) (lo.take 1) * ∑ m ∈ range 5, eqAtF ((sp.point.map (invFrobFE2 k)).drop 12) (m + 1) *
            ∑ l ∈ range 25, eqPtF (bitsF (25 * m + l) 8) ((lo ++ cubePtF 7 (32 * s2 + u) ++ hi).drop 13) * encKF (sp.weights.toList.map (invFrobFE2 k)) l 0) +
          frobFE2 k (eqPtF (bitsF 1 1) (lo.take 1) * ∑ m ∈ range 5, eqAtF ((sp.point.map (invFrobFE2 k)).drop 12) (m + 1) *
            ∑ l ∈ range 25, eqPtF (bitsF (25 * m + l) 8) ((lo ++ cubePtF 7 (32 * s2 + u) ++ hi).drop 13) * encKF (sp.weights.toList.map (invFrobFE2 k)) l 1) =
          ∑ l ∈ range 25, ∑ m ∈ range 5, eqAtF (sp.point.drop 12) (m + 1) *
            ((if s2 = (25 * m + l) % 4 then 1 else 0) * eqAtF hiK ((25 * m + l) / 4)) * encArr.getD l 0 := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum, frobFE2_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l hl => ?_
        have hfac : frobFE2 k (eqPtF (bitsF 0 1) (lo.take 1) * (eqAtF ((sp.point.map (invFrobFE2 k)).drop 12) (m + 1) *
            (eqPtF (bitsF (25 * m + l) 8) ((lo ++ cubePtF 7 (32 * s2 + u) ++ hi).drop 13) * encKF (sp.weights.toList.map (invFrobFE2 k)) l 0))) +
          frobFE2 k (eqPtF (bitsF 1 1) (lo.take 1) * (eqAtF ((sp.point.map (invFrobFE2 k)).drop 12) (m + 1) *
            (eqPtF (bitsF (25 * m + l) 8) ((lo ++ cubePtF 7 (32 * s2 + u) ++ hi).drop 13) * encKF (sp.weights.toList.map (invFrobFE2 k)) l 1))) =
          frobFE2 k (eqAtF ((sp.point.map (invFrobFE2 k)).drop 12) (m + 1)) *
          frobFE2 k (eqPtF (bitsF (25 * m + l) 8) ((lo ++ cubePtF 7 (32 * s2 + u) ++ hi).drop 13)) *
          frobFE2 k (eqPtF (bitsF 0 1) (lo.take 1) * encKF (sp.weights.toList.map (invFrobFE2 k)) l 0 +
                     eqPtF (bitsF 1 1) (lo.take 1) * encKF (sp.weights.toList.map (invFrobFE2 k)) l 1) := by
          rw [frobFE2_add]; simp only [frobFE2_mul]; ring
        rw [hfac, frobFE2_eqAtF, List.map_drop, map_frob_invFrob, frobFE2_eqPtF, frobFE2_bitsF,
          List.map_drop, List.map_append, List.map_append, frobFE2_cubePtF, hhi8,
          eqPtF_bitsF8_split (25 * m + l) s2 hiK hs2' hhiK, hencFrob l (Finset.mem_range.mp hl)]
      rw [ht1, hsumML, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun s2 hs2 => Finset.sum_congr rfl fun u hu => hhi5j s2 hs2 u hu]
    rw [Finset.mul_sum]
    symm
    trans (∑ l ∈ range 25, ∑ m ∈ range 5, ∑ s2 ∈ range 4, ∑ u ∈ range 32,
      eqPtFB (sp.point.take 7) loK.tail *
        (eqAtF (sp.point.drop 12) (m + 1) * eqAtF hiK ((25 * m + l) / 4) * encArr.getD l 0) *
        (if s2 = (25 * m + l) % 4 then (if u < 29 then eqAtF (r12.drop 7) u * sKA.getD (32 * s2 + u) 0 else 0) else 0))
    · trans (∑ s2 ∈ range 4, ∑ l ∈ range 25, ∑ m ∈ range 5, ∑ u ∈ range 32,
        eqPtFB (sp.point.take 7) loK.tail *
          (eqAtF (sp.point.drop 12) (m + 1) * eqAtF hiK ((25 * m + l) / 4) * encArr.getD l 0) *
          (if s2 = (25 * m + l) % 4 then (if u < 29 then eqAtF (r12.drop 7) u * sKA.getD (32 * s2 + u) 0 else 0) else 0))
      · refine Finset.sum_congr rfl fun s2 _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_comm
    · refine Finset.sum_congr rfl fun l hl => ?_
      have hl' := Finset.mem_range.mp hl
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm' := Finset.mem_range.mp hm
      rw [Finset.sum_eq_single ((25 * m + l) % 4)]
      · simp only [↓reduceIte, ← Finset.mul_sum]
        rw [show (32 : ℕ) = 29 + 3 from rfl, Finset.sum_range_add]
        have hlo29 : ∑ u ∈ range 29, (if u < 29 then eqAtF (r12.drop 7) u * sKA.getD (32 * ((25 * m + l) % 4) + u) 0 else 0) =
            ∑ u ∈ range 29, eqAtF (r12.drop 7) u * sKA.getD (32 * ((25 * m + l) % 4) + u) 0 :=
          Finset.sum_congr rfl fun u hu => by rw [ite_eq_left (Finset.mem_range.mp hu)]
        have hhi3 : ∑ u ∈ range 3, (if 29 + u < 29 then eqAtF (r12.drop 7) (29 + u) * sKA.getD (32 * ((25 * m + l) % 4) + (29 + u)) 0 else 0) = 0 :=
          Finset.sum_eq_zero fun u _ => by rw [ite_eq_right (by omega)]
        rw [hlo29, hhi3, add_zero, getD_ofFn 4 _ 0 _ (by omega)]
        dsimp only
        rw [eqKernelAFB_getD_lt0 (sp.point.drop 12) (m + 1) (by simp [hsp]; omega),
          eqKernelAFB_getD_lt0 hiK ((25 * m + l) / 4) (by rw [hhiK]; omega)]
        have hsF : ∑ u ∈ range 29, (eqKernelAFB (r12.drop 7)).getD u 0 * sKA.getD (32 * ((25 * m + l) % 4) + u) 0 =
            ∑ u ∈ range 29, eqAtF (r12.drop 7) u * sKA.getD (32 * ((25 * m + l) % 4) + u) 0 :=
          Finset.sum_congr rfl fun u hu => by
            rw [eqKernelAFB_getD_lt0 (r12.drop 7) u (by rw [List.length_drop, hr12]; exact lt_trans (Finset.mem_range.mp hu) (by norm_num))]
        rw [hsF]; ring
      · intro s2 _ hne; exact Finset.sum_eq_zero fun u _ => by simp [hne]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num))) hnot
  · -- Component 2: YCont (`contRowsB`)
    unfold spBotYCont; simp only [dotLazy_eq, fin_m2U, yRead_eq]
    rw [sumR_eq_sum', show (128 : ℕ) = 4 * 32 from rfl, sum_range_mulK 4 32]
    simp only [m2B_mul, eqAtFB_eq, sumRangeFE2_eq]
    have hyj : ∀ s2 ∈ range 4, ∀ u ∈ range 32,
        frobFE2 k ((eqAtF ((sp.point.map (invFrobFE2 k)).drop 12) 0 *
          contShiftFast SPB.contRowsB ((sp.point.map (invFrobFE2 k)).take 12) (((lo ++ cubePtF 7 (32 * s2 + u) ++ hi).drop 1).take 12) *
          ∑ c ∈ range 2, eqPtF (bitsF c 1) ((lo ++ cubePtF 7 (32 * s2 + u) ++ hi).take 1) *
            ∑ l ∈ range 25, eqPtF (bitsF (125 + l) 8) ((lo ++ cubePtF 7 (32 * s2 + u) ++ hi).drop 13) *
              encKF (sp.weights.toList.map (invFrobFE2 k)) l c) * s.getD (32 * s2 + u) 0) =
        ∑ l ∈ range 25,
          eqAtF (sp.point.drop 12) 0 * (eqAtF hiK ((125 + l) / 4) * encArr.getD l 0) *
          (if s2 = (125 + l) % 4 then contShiftF SPB.contRowsB r12 (loK.tail ++ cubePtF 5 u) * sKA.getD (32 * s2 + u) 0 else 0) := by
      intro s2 hs2 u hu
      have hs2' := Finset.mem_range.mp hs2; have hu' := Finset.mem_range.mp hu
      have hsplit7 : cubePtF 7 (32 * s2 + u) = cubePtF 5 u ++ cubePtF 2 s2 := cubePtF_split 5 2 s2 u (by omega)
      have h12 : ((loK ++ cubePtF 7 (32 * s2 + u) ++ hiK).drop 1).take 12 = loK.tail ++ cubePtF 5 u := by
        rw [List.append_assoc, List.drop_append_of_le_length (by omega), List.drop_one,
          List.take_append, hlo7K, List.take_of_length_le (by omega),
          hsplit7, List.append_assoc, List.take_append_of_le_length (by simp [cubePtF_length]),
          show 12 - 7 = 5 by omega, List.take_of_length_le (by simp [cubePtF_length])]
      have hhi8 : (loK ++ cubePtF 7 (32 * s2 + u) ++ hiK).drop 13 = cubePtF 2 s2 ++ hiK := by
        rw [List.append_assoc, List.drop_append, hloK, List.drop_eq_nil_of_le (by omega), List.nil_append,
          hsplit7, List.append_assoc, show (13 - 8 : ℕ) = (cubePtF 5 u).length from by rw [cubePtF_length],
          List.drop_left]
      have ht1 : (lo ++ cubePtF 7 (32 * s2 + u) ++ hi).take 1 = lo.take 1 := by
        rw [List.append_assoc, List.take_append_of_le_length (by omega)]
      rw [contShiftFast_eq, frobFE2_mul, frobFE2_getD, ← getD_toArray, frobFE2_mul, frobFE2_mul,
        frobFE2_eqAtF, frobFE2_contShiftF, frobFE2_sum]
      simp only [List.map_take, List.map_drop, map_frob_invFrob, List.map_append, frobFE2_cubePtF]
      rw [h12, ht1, Finset.sum_range_succ, Finset.sum_range_one]
      have hsumL : frobFE2 k (eqPtF (bitsF 0 1) (lo.take 1) * ∑ l ∈ range 25, eqPtF (bitsF (125 + l) 8) ((lo ++ cubePtF 7 (32 * s2 + u) ++ hi).drop 13) * encKF (sp.weights.toList.map (invFrobFE2 k)) l 0) +
          frobFE2 k (eqPtF (bitsF 1 1) (lo.take 1) * ∑ l ∈ range 25, eqPtF (bitsF (125 + l) 8) ((lo ++ cubePtF 7 (32 * s2 + u) ++ hi).drop 13) * encKF (sp.weights.toList.map (invFrobFE2 k)) l 1) =
          ∑ l ∈ range 25, ((if s2 = (125 + l) % 4 then 1 else 0) * eqAtF hiK ((125 + l) / 4)) * encArr.getD l 0 := by
        simp only [Finset.mul_sum, frobFE2_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l hl => ?_
        have hfac : frobFE2 k (eqPtF (bitsF 0 1) (lo.take 1) * (eqPtF (bitsF (125 + l) 8) ((lo ++ cubePtF 7 (32 * s2 + u) ++ hi).drop 13) * encKF (sp.weights.toList.map (invFrobFE2 k)) l 0)) +
            frobFE2 k (eqPtF (bitsF 1 1) (lo.take 1) * (eqPtF (bitsF (125 + l) 8) ((lo ++ cubePtF 7 (32 * s2 + u) ++ hi).drop 13) * encKF (sp.weights.toList.map (invFrobFE2 k)) l 1)) =
            frobFE2 k (eqPtF (bitsF (125 + l) 8) ((lo ++ cubePtF 7 (32 * s2 + u) ++ hi).drop 13)) *
            frobFE2 k (eqPtF (bitsF 0 1) (lo.take 1) * encKF (sp.weights.toList.map (invFrobFE2 k)) l 0 +
                       eqPtF (bitsF 1 1) (lo.take 1) * encKF (sp.weights.toList.map (invFrobFE2 k)) l 1) := by
          rw [frobFE2_add]; simp only [frobFE2_mul]; ring
        rw [hfac, frobFE2_eqPtF, frobFE2_bitsF, List.map_drop, List.map_append, List.map_append,
          frobFE2_cubePtF, hhi8, eqPtF_bitsF8_split (125 + l) s2 hiK hs2' hhiK, hencFrob l (Finset.mem_range.mp hl)]
      rw [hsumL, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun s2 hs2 => Finset.sum_congr rfl fun u hu => hyj s2 hs2 u hu]
    have hcontSum : ∀ s2 < 4,
        ∑ u ∈ range 32, contShiftF SPB.contRowsB r12 (loK.tail ++ cubePtF 5 u) * sKA.getD (32 * s2 + u) 0 =
        (∑ u ∈ range 12, (eqAtF (r12.drop 7) u * (∑ a ∈ range 127, eqAtF (r12.take 7) (a + 1) * eqAtF loK.tail a) +
          eqAtF (r12.drop 7) (u + 1) * (eqAtF (r12.take 7) 0 * eqAtF loK.tail 127)) * sKA.getD (32 * s2 + u) 0) +
        (eqAtF (r12.drop 7) 12 * ∑ a ∈ range 53, eqAtF (r12.take 7) (a + 1) * eqAtF loK.tail a) * sKA.getD (32 * s2 + 12) 0 +
        (eqAtF (r12.drop 7) 15 * ∑ a ∈ range 31, eqAtF (r12.take 7) (76 + a) * eqAtF loK.tail (75 + a)) * sKA.getD (32 * s2 + 15) 0 +
        (∑ d ∈ range 9, (eqAtF (r12.drop 7) (16 + d) * (∑ a ∈ range 127, eqAtF (r12.take 7) (a + 1) * eqAtF loK.tail a) +
          eqAtF (r12.drop 7) (16 + d + 1) * (eqAtF (r12.take 7) 0 * eqAtF loK.tail 127)) * sKA.getD (32 * s2 + 16 + d) 0) +
        (eqAtF (r12.drop 7) 25 * ∑ a ∈ range 10, eqAtF (r12.take 7) (a + 1) * eqAtF loK.tail a) * sKA.getD (32 * s2 + 25) 0 +
        (eqAtF (r12.drop 7) 28 * ∑ a ∈ range 31, eqAtF (r12.take 7) (76 + a) * eqAtF loK.tail (75 + a)) * sKA.getD (32 * s2 + 28) 0 := by
      intro s2 _
      have hterm : ∀ (i : ℕ), 1 ≤ i → i < 3712 →
          ∑ u ∈ range 32, eqAtF r12 i * eqAtF (loK.tail ++ cubePtF 5 u) (i - 1) * sKA.getD (32 * s2 + u) 0 =
            eqAtF r12 i * eqAtF loK.tail ((i - 1) % 128) * sKA.getD (32 * s2 + (i - 1) / 128) 0 := by
        intro i hi1 hi2
        have hdiv : (i - 1) / 128 < 32 := by omega
        have heqU : ∀ u ∈ range 32, eqAtF (loK.tail ++ cubePtF 5 u) (i - 1) =
            eqAtF loK.tail ((i - 1) % 128) * if u = (i - 1) / 128 then 1 else 0 := fun u hu => by
          have hu' := Finset.mem_range.mp hu
          rw [eqAtF_append, hlo7K, eqAtF_mod loK.tail, hlo7K, show (2 : ℕ) ^ 7 = 128 from rfl,
            cubePtF_eq_bitsF, eqAtF_bitsF_lt (m := 5) (show u < 2 ^ 5 by omega) (show (i - 1) / 128 < 2 ^ 5 by omega)]
          simp only [eq_comm]
        rw [Finset.sum_eq_single ((i - 1) / 128)]
        · rw [heqU _ (Finset.mem_range.mpr hdiv)]; simp
        · intro u hu hne; rw [heqU u hu]; simp [hne]
        · intro hnot; exact absurd (Finset.mem_range.mpr hdiv) hnot
      have hswapCS : ∀ rows : List ℕ, (∀ i ∈ rows, 1 ≤ i ∧ i < 3712) →
          ∑ u ∈ range 32, contShiftF rows r12 (loK.tail ++ cubePtF 5 u) * sKA.getD (32 * s2 + u) 0 =
            (rows.map fun i => eqAtF r12 i * eqAtF loK.tail ((i - 1) % 128) * sKA.getD (32 * s2 + (i - 1) / 128) 0).sum := by
        intro rows hrows
        induction rows with
        | nil => simp [contShiftF, sumF]
        | cons i rs ih =>
          have hi := hrows i List.mem_cons_self
          have hrs : ∀ j ∈ rs, 1 ≤ j ∧ j < 3712 := fun j hj => hrows j (List.mem_cons_of_mem _ hj)
          have hcons : ∀ u, contShiftF (i :: rs) r12 (loK.tail ++ cubePtF 5 u) =
              eqAtF r12 i * eqAtF (loK.tail ++ cubePtF 5 u) (i - 1) + contShiftF rs r12 (loK.tail ++ cubePtF 5 u) := by
            intro u; simp only [contShiftF, List.map_cons, sumF_eq_sum, List.sum_cons]
          simp_rw [hcons, add_mul, Finset.sum_add_distrib, hterm i hi.1 hi.2, ih hrs]
          simp
      rw [hswapCS SPB.contRowsB SPB.contRowsB_bounds29]
      unfold SPB.contRowsB
      simp only [List.map_append, List.sum_append, List.map_map, list_range_sum_eq_finset, Function.comp_apply]
      -- Split 1589 = 12 * 128 + 53 and 1162 = 9 * 128 + 10
      have h1589 : ∑ x ∈ range 1589, eqAtF r12 (x + 1) * eqAtF loK.tail (x % 128) * sKA.getD (32 * s2 + x / 128) 0 =
          (∑ u ∈ range 12, (eqAtF (r12.drop 7) u * (∑ a ∈ range 127, eqAtF (r12.take 7) (a + 1) * eqAtF loK.tail a) +
            eqAtF (r12.drop 7) (u + 1) * (eqAtF (r12.take 7) 0 * eqAtF loK.tail 127)) * sKA.getD (32 * s2 + u) 0) +
          (eqAtF (r12.drop 7) 12 * ∑ a ∈ range 53, eqAtF (r12.take 7) (a + 1) * eqAtF loK.tail a) * sKA.getD (32 * s2 + 12) 0 := by
        rw [show (1589 : ℕ) = 12 * 128 + 53 from rfl, Finset.sum_range_add, sum_range_mulK 12 128]
        refine congrArg₂ (· + ·) ?_ ?_
        · refine Finset.sum_congr rfl fun u hu => ?_
          have hu' := Finset.mem_range.mp hu
          rw [← sum_contBlock r12 loK.tail hr12 hlo7K sKA s2 u (by omega)]
          refine Finset.sum_congr rfl fun a ha => ?_
          have ha' := Finset.mem_range.mp ha
          rw [show (128 * u + a) % 128 = a by omega, show (128 * u + a) / 128 = u by omega]
        · rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a ha => ?_
          have ha' := Finset.mem_range.mp ha
          rw [show (12 * 128 + a) % 128 = a by omega, show (12 * 128 + a) / 128 = 12 by omega,
            show 12 * 128 + a + 1 = 128 * 12 + (a + 1) by omega, eqAtF_r12_75 r12 hr12 12 (a + 1) (by omega)]; ring
      have h1162 : ∑ x ∈ range 1162, eqAtF r12 (2049 + x) * eqAtF loK.tail ((2049 + x - 1) % 128) * sKA.getD (32 * s2 + (2049 + x - 1) / 128) 0 =
          (∑ d ∈ range 9, (eqAtF (r12.drop 7) (16 + d) * (∑ a ∈ range 127, eqAtF (r12.take 7) (a + 1) * eqAtF loK.tail a) +
            eqAtF (r12.drop 7) (16 + d + 1) * (eqAtF (r12.take 7) 0 * eqAtF loK.tail 127)) * sKA.getD (32 * s2 + 16 + d) 0) +
          (eqAtF (r12.drop 7) 25 * ∑ a ∈ range 10, eqAtF (r12.take 7) (a + 1) * eqAtF loK.tail a) * sKA.getD (32 * s2 + 25) 0 := by
        rw [show (1162 : ℕ) = 9 * 128 + 10 from rfl, Finset.sum_range_add, sum_range_mulK 9 128]
        refine congrArg₂ (· + ·) ?_ ?_
        · refine Finset.sum_congr rfl fun d hd => ?_
          have hd' := Finset.mem_range.mp hd
          rw [show 32 * s2 + 16 + d = 32 * s2 + (16 + d) by omega, ← sum_contBlock r12 loK.tail hr12 hlo7K sKA s2 (16 + d) (by omega)]
          refine Finset.sum_congr rfl fun a ha => ?_
          have ha' := Finset.mem_range.mp ha
          rw [show 2049 + (128 * d + a) = 128 * (16 + d) + a + 1 by omega,
            show (128 * (16 + d) + a + 1 - 1) % 128 = a by omega,
            show (128 * (16 + d) + a + 1 - 1) / 128 = 16 + d by omega]
        · rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a ha => ?_
          have ha' := Finset.mem_range.mp ha
          rw [show 2049 + (9 * 128 + a) = 128 * 25 + (a + 1) by omega,
            show (128 * 25 + (a + 1) - 1) % 128 = a by omega,
            show (128 * 25 + (a + 1) - 1) / 128 = 25 by omega, eqAtF_r12_75 r12 hr12 25 (a + 1) (by omega)]; ring
      have h1996 : ∑ a ∈ range 31, eqAtF r12 (1996 + a) * eqAtF loK.tail ((1996 + a - 1) % 128) * sKA.getD (32 * s2 + (1996 + a - 1) / 128) 0 =
          (eqAtF (r12.drop 7) 15 * ∑ a ∈ range 31, eqAtF (r12.take 7) (76 + a) * eqAtF loK.tail (75 + a)) * sKA.getD (32 * s2 + 15) 0 := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a ha => ?_
        have ha' := Finset.mem_range.mp ha
        rw [show 1996 + a = 128 * 15 + (76 + a) by omega,
          show (128 * 15 + (76 + a) - 1) % 128 = 75 + a by omega,
          show (128 * 15 + (76 + a) - 1) / 128 = 15 by omega, eqAtF_r12_75 r12 hr12 15 (76 + a) (by omega)]; ring
      have h3660 : ∑ a ∈ range 31, eqAtF r12 (3660 + a) * eqAtF loK.tail ((3660 + a - 1) % 128) * sKA.getD (32 * s2 + (3660 + a - 1) / 128) 0 =
          (eqAtF (r12.drop 7) 28 * ∑ a ∈ range 31, eqAtF (r12.take 7) (76 + a) * eqAtF loK.tail (75 + a)) * sKA.getD (32 * s2 + 28) 0 := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a ha => ?_
        have ha' := Finset.mem_range.mp ha
        rw [show 3660 + a = 128 * 28 + (76 + a) by omega,
          show (128 * 28 + (76 + a) - 1) % 128 = 75 + a by omega,
          show (128 * 28 + (76 + a) - 1) / 128 = 28 by omega, eqAtF_r12_75 r12 hr12 28 (76 + a) (by omega)]; ring
      simp only [Nat.add_sub_cancel] at h1589 ⊢
      rw [h1589, h1996, h1162, h3660]; ring
    -- Commute `∑ s2, ∑ u, ∑ l` on RHS to `∑ l, ...`
    symm
    trans (∑ l ∈ range 25, ∑ s2 ∈ range 4, ∑ u ∈ range 32,
      eqAtF (sp.point.drop 12) 0 * (eqAtF hiK ((125 + l) / 4) * encArr.getD l 0) *
      (if s2 = (125 + l) % 4 then contShiftF SPB.contRowsB r12 (loK.tail ++ cubePtF 5 u) * sKA.getD (32 * s2 + u) 0 else 0))
    · rw [Finset.sum_comm]
      trans (∑ u ∈ range 32, ∑ l ∈ range 25, ∑ s2 ∈ range 4,
        eqAtF (sp.point.drop 12) 0 * (eqAtF hiK ((125 + l) / 4) * encArr.getD l 0) *
        (if s2 = (125 + l) % 4 then contShiftF SPB.contRowsB r12 (loK.tail ++ cubePtF 5 u) * sKA.getD (32 * s2 + u) 0 else 0))
      · refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_comm
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hl' := Finset.mem_range.mp hl
      rw [Finset.sum_eq_single ((125 + l) % 4)]
      · simp only [↓reduceIte, ← Finset.mul_sum]
        rw [hcontSum ((125 + l) % 4) (by omega), getD_ofFn 4 _ 0 _ (by omega)]
        dsimp only
        rw [eqKernelAFB_getD_lt0 hiK ((125 + l) / 4) (by rw [hhiK]; omega)]
        have hrLo : ∀ a < 128, (eqKernelAFB (r12.take 7)).getD a 0 = eqAtF (r12.take 7) a := fun a ha =>
          eqKernelAFB_getD_lt0 (r12.take 7) a (by simp [hr12]; omega)
        have heLo : ∀ a < 128, eqLo7K.getD a 0 = eqAtF loK.tail a := fun a ha =>
          eqKernelAFB_getD_lt0 loK.tail a (by rw [hlo7K]; exact ha)
        have hrHi : ∀ u < 32, (eqKernelAFB (r12.drop 7)).getD u 0 = eqAtF (r12.drop 7) u := fun u hu =>
          eqKernelAFB_getD_lt0 (r12.drop 7) u (by simp [hr12]; omega)
        have hsumA : ∀ N ≤ 127,
            dotGFArr (prepareGather 128 fun a => (eqKernelAFB (r12.take 7)).getD a 0)
              (prepareGather 128 fun a => eqLo7K.getD a 0) 1 0 N =
            ∑ a ∈ range N, eqAtF (r12.take 7) (a + 1) * eqAtF loK.tail a := fun N hN => by
          rw [dotGFArr_eq, sumU_range_finset, Nat.sub_zero]
          refine Finset.sum_congr rfl fun a ha => ?_
          have ha' := Finset.mem_range.mp ha
          rw [gf0_eq_defaultGF, Nat.zero_add, Nat.zero_add, prepareGather_getD 128 _ (1 + a) (by omega),
            prepareGather_getD 128 _ a (by omega), multiplyGatherFactors_eq, fin_m2U_eq,
            hrLo (1 + a) (by omega), heLo a (by omega), Nat.add_comm 1 a]
        have hwrap : (multiplyGatherFactors
              ((prepareGather 128 fun a => (eqKernelAFB (r12.take 7)).getD a 0).getD 0 defaultGF)
              ((prepareGather 128 fun a => eqLo7K.getD a 0).getD 127 defaultGF)).fin =
            eqAtF (r12.take 7) 0 * eqAtF loK.tail 127 := by
          rw [prepareGather_getD 128 _ 0 (by omega), prepareGather_getD 128 _ 127 (by omega),
            multiplyGatherFactors_eq, fin_m2U_eq, hrLo 0 (by omega), heLo 127 (by omega)]
        have h127 := hsumA 127 (by omega)
        have h53 := hsumA 53 (by omega)
        have h10 := hsumA 10 (by omega)
        have h31 : dotGFArr (prepareGather 128 fun a => (eqKernelAFB (r12.take 7)).getD a 0)
              (prepareGather 128 fun a => eqLo7K.getD a 0) 76 75 31 =
            ∑ a ∈ range 31, eqAtF (r12.take 7) (76 + a) * eqAtF loK.tail (75 + a) := by
          rw [dotGFArr_eq, sumU_range_finset, Nat.sub_zero]
          refine Finset.sum_congr rfl fun a ha => ?_
          have ha' := Finset.mem_range.mp ha
          rw [gf0_eq_defaultGF, Nat.zero_add, prepareGather_getD 128 _ (76 + a) (by omega),
            prepareGather_getD 128 _ (75 + a) (by omega), multiplyGatherFactors_eq, fin_m2U_eq,
            hrLo (76 + a) (by omega), heLo (75 + a) (by omega)]
        have h12 : ∑ u ∈ range 12, ((eqKernelAFB (r12.drop 7)).getD u 0 *
            dotGFArr (prepareGather 128 fun a => (eqKernelAFB (r12.take 7)).getD a 0)
              (prepareGather 128 fun a => eqLo7K.getD a 0) 1 0 127 +
            (eqKernelAFB (r12.drop 7)).getD (u + 1) 0 * (multiplyGatherFactors
              ((prepareGather 128 fun a => (eqKernelAFB (r12.take 7)).getD a 0).getD 0 defaultGF)
              ((prepareGather 128 fun a => eqLo7K.getD a 0).getD 127 defaultGF)).fin) *
            sKA.getD (32 * ((125 + l) % 4) + u) 0 =
          ∑ u ∈ range 12, (eqAtF (r12.drop 7) u * (∑ a ∈ range 127, eqAtF (r12.take 7) (a + 1) * eqAtF loK.tail a) +
            eqAtF (r12.drop 7) (u + 1) * (eqAtF (r12.take 7) 0 * eqAtF loK.tail 127)) * sKA.getD (32 * ((125 + l) % 4) + u) 0 :=
          Finset.sum_congr rfl fun u hu => by
            have := Finset.mem_range.mp hu
            rw [h127, hwrap, hrHi u (by omega), hrHi (u + 1) (by omega)]
        have h9 : ∑ d ∈ range 9, ((eqKernelAFB (r12.drop 7)).getD (16 + d) 0 *
            dotGFArr (prepareGather 128 fun a => (eqKernelAFB (r12.take 7)).getD a 0)
              (prepareGather 128 fun a => eqLo7K.getD a 0) 1 0 127 +
            (eqKernelAFB (r12.drop 7)).getD (16 + d + 1) 0 * (multiplyGatherFactors
              ((prepareGather 128 fun a => (eqKernelAFB (r12.take 7)).getD a 0).getD 0 defaultGF)
              ((prepareGather 128 fun a => eqLo7K.getD a 0).getD 127 defaultGF)).fin) *
            sKA.getD (32 * ((125 + l) % 4) + 16 + d) 0 =
          ∑ d ∈ range 9, (eqAtF (r12.drop 7) (16 + d) * (∑ a ∈ range 127, eqAtF (r12.take 7) (a + 1) * eqAtF loK.tail a) +
            eqAtF (r12.drop 7) (16 + d + 1) * (eqAtF (r12.take 7) 0 * eqAtF loK.tail 127)) * sKA.getD (32 * ((125 + l) % 4) + 16 + d) 0 :=
          Finset.sum_congr rfl fun d hd => by
            have := Finset.mem_range.mp hd
            rw [h127, hwrap, hrHi (16 + d) (by omega), hrHi (16 + d + 1) (by omega)]
        rw [h12, h9, h53, h31, h10, hrHi 12 (by omega), hrHi 15 (by omega), hrHi 25 (by omega), hrHi 28 (by omega)]
        ring
      · intro s2 _ hne; exact Finset.sum_eq_zero fun u _ => by simp [hne]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num))) hnot
  · -- Components 3 & 4: Stream1 (`1590`) + Stream0 (`1163`)
    unfold spBotStreams; dsimp only
    have hstreamEval : ∀ (slot b N : ℕ), N ≤ 1590 →
        sumR (fun j => frobFE2 k (
          (let ptK := sp.point.map (invFrobFE2 k); let wtK := sp.weights.toList.map (invFrobFE2 k); let r12K := ptK.take 12
           let pt := lo ++ cubePtF 7 j ++ hi
           let tab := cmTabF (r12K.take 11) [] ((pt.drop 1).take 15) N 1
           eqAtF (ptK.drop 12) 0 * eqAtF (r12K.drop 11) b * eqPtF (bitsF slot 5) (pt.drop 16) *
             (eqPtF (bitsF 0 1) (pt.take 1) * (∑ l ∈ range 17, tab.getD (4 * l) 0 * encKF wtK l 0) +
              eqPtF (bitsF 1 1) (pt.take 1) * (∑ l ∈ range 17, tab.getD (4 * l) 0 * encKF wtK l 1))) * s.getD j 0)) 128 =
        eqAtF (sp.point.drop 12) 0 * eqAtF (r12.drop 11) b * eqPtFB (bitsF slot 5) hiK.tail *
          ∑ x ∈ range N, eqAtF (r12.take 11) x *
            ∑ l ∈ range 17, encArr.getD l 0 * eqAtF loK.tail ((17 * x + l) % 128) *
              ((if (17 * x + l) / 128 < 128 then 1 + hiK.headD 0 else hiK.headD 0) * sKA.getD (((17 * x + l) / 128) % 128) 0) := by
      intro slot b N hN
      rw [sumR_eq_sum']
      have hjS : ∀ j ∈ range 128,
          frobFE2 k ((eqAtF ((sp.point.map (invFrobFE2 k)).drop 12) 0 * eqAtF (((sp.point.map (invFrobFE2 k)).take 12).drop 11) b *
            eqPtF (bitsF slot 5) ((lo ++ cubePtF 7 j ++ hi).drop 16) *
            (eqPtF (bitsF 0 1) ((lo ++ cubePtF 7 j ++ hi).take 1) * (∑ l ∈ range 17, (cmTabF (((sp.point.map (invFrobFE2 k)).take 12).take 11) [] (((lo ++ cubePtF 7 j ++ hi).drop 1).take 15) N 1).getD (4 * l) 0 * encKF (sp.weights.toList.map (invFrobFE2 k)) l 0) +
             eqPtF (bitsF 1 1) ((lo ++ cubePtF 7 j ++ hi).take 1) * (∑ l ∈ range 17, (cmTabF (((sp.point.map (invFrobFE2 k)).take 12).take 11) [] (((lo ++ cubePtF 7 j ++ hi).drop 1).take 15) N 1).getD (4 * l) 0 * encKF (sp.weights.toList.map (invFrobFE2 k)) l 1))) * s.getD j 0) =
          ∑ x ∈ range N, ∑ l ∈ range 17,
            eqAtF (sp.point.drop 12) 0 * eqAtF (r12.drop 11) b * eqPtFB (bitsF slot 5) hiK.tail *
              (eqAtF (r12.take 11) x * encArr.getD l 0 * eqAtF loK.tail ((17 * x + l) % 128) *
                (if j = ((17 * x + l) / 128) % 128 then (if (17 * x + l) / 128 < 128 then 1 + hiK.headD 0 else hiK.headD 0) * sKA.getD j 0 else 0)) := by
        intro j hj
        have hj' := Finset.mem_range.mp hj
        have hdrop16 : (loK ++ cubePtF 7 j ++ hiK).drop 16 = hiK.tail := by
          rw [List.append_assoc, List.drop_append, hloK, List.drop_eq_nil_of_le (by omega), List.nil_append,
            List.drop_append, List.drop_eq_nil_of_le (by rw [cubePtF_length]; omega), List.nil_append,
            cubePtF_length, show 16 - 8 - 7 = 1 by omega, List.drop_one]
        have htake15 : ((loK ++ cubePtF 7 j ++ hiK).drop 1).take 15 = loK.tail ++ cubePtF 7 j ++ [hiK.headD 0] := by
          rw [List.append_assoc, List.drop_append_of_le_length (by omega), List.drop_one,
            List.take_append, hlo7K, List.take_of_length_le (by omega), List.take_append,
            List.take_of_length_le (by rw [cubePtF_length]; omega), cubePtF_length,
            show 15 - 7 - 7 = 1 by omega, List.append_assoc]
          congr 2
          rcases h : hiK with _ | ⟨a, _⟩
          · rw [h] at hhiK; simp at hhiK
          · rfl
        have ht1 : (lo ++ cubePtF 7 j ++ hi).take 1 = lo.take 1 := by
          rw [List.append_assoc, List.take_append_of_le_length (by omega)]
        rw [frobFE2_mul, frobFE2_getD, ← getD_toArray, frobFE2_mul, frobFE2_mul, frobFE2_mul,
          frobFE2_eqAtF, frobFE2_eqAtF, frobFE2_eqPtF, frobFE2_bitsF]
        simp only [List.map_take, List.map_drop, map_frob_invFrob, List.map_append, frobFE2_cubePtF]
        rw [hdrop16, eqPtFB_eq, ht1, frobFE2_add, Finset.mul_sum, Finset.mul_sum, frobFE2_sum, frobFE2_sum,
          ← Finset.sum_add_distrib]
        have hsum17 : ∑ l ∈ range 17, (frobFE2 k (eqPtF (bitsF 0 1) (lo.take 1) * ((cmTabF (((sp.point.map (invFrobFE2 k)).take 12).take 11) [] (((lo ++ cubePtF 7 j ++ hi).drop 1).take 15) N 1).getD (4 * l) 0 * encKF (sp.weights.toList.map (invFrobFE2 k)) l 0)) +
            frobFE2 k (eqPtF (bitsF 1 1) (lo.take 1) * ((cmTabF (((sp.point.map (invFrobFE2 k)).take 12).take 11) [] (((lo ++ cubePtF 7 j ++ hi).drop 1).take 15) N 1).getD (4 * l) 0 * encKF (sp.weights.toList.map (invFrobFE2 k)) l 1))) =
            ∑ x ∈ range N, ∑ l ∈ range 17, eqAtF (r12.take 11) x * encArr.getD l 0 * eqAtF loK.tail ((17 * x + l) % 128) *
              (if j = ((17 * x + l) / 128) % 128 then (if (17 * x + l) / 128 < 128 then 1 + hiK.headD 0 else hiK.headD 0) else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l hl => ?_
          have hl' := Finset.mem_range.mp hl
          have hfac : frobFE2 k (eqPtF (bitsF 0 1) (lo.take 1) * ((cmTabF (((sp.point.map (invFrobFE2 k)).take 12).take 11) [] (((lo ++ cubePtF 7 j ++ hi).drop 1).take 15) N 1).getD (4 * l) 0 * encKF (sp.weights.toList.map (invFrobFE2 k)) l 0)) +
              frobFE2 k (eqPtF (bitsF 1 1) (lo.take 1) * ((cmTabF (((sp.point.map (invFrobFE2 k)).take 12).take 11) [] (((lo ++ cubePtF 7 j ++ hi).drop 1).take 15) N 1).getD (4 * l) 0 * encKF (sp.weights.toList.map (invFrobFE2 k)) l 1)) =
              frobFE2 k ((cmTabF (((sp.point.map (invFrobFE2 k)).take 12).take 11) [] (((lo ++ cubePtF 7 j ++ hi).drop 1).take 15) N 1).getD (4 * l) 0) *
              frobFE2 k (eqPtF (bitsF 0 1) (lo.take 1) * encKF (sp.weights.toList.map (invFrobFE2 k)) l 0 +
                         eqPtF (bitsF 1 1) (lo.take 1) * encKF (sp.weights.toList.map (invFrobFE2 k)) l 1) := by
            rw [frobFE2_add]; simp only [frobFE2_mul]; ring
          rw [hfac, hencFrob l (by omega), cmTabF_4l_eq _ _ N l hl', frobFE2_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x hx => ?_
          have hx' := Finset.mem_range.mp hx
          rw [frobFE2_mul, frobFE2_eqAtF, frobFE2_eqAtF]
          simp only [List.map_take, List.map_drop, map_frob_invFrob, List.map_append, frobFE2_cubePtF]
          rw [htake15, eqAtF_stream15_split loK.tail hlo7K j hj' (hiK.headD 0) (17 * x + l) (by omega)]
          split_ifs <;> ring
        rw [hsum17, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => ?_
        split_ifs <;> ring
      rw [Finset.sum_congr rfl hjS, Finset.sum_comm]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [Finset.sum_eq_single (((17 * x + l) / 128) % 128)]
      · simp only [↓reduceIte]; ring
      · intro j _ hne; simp [hne]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num))) hnot
    -- Split `add_mul` of Stream1 and Stream0 on RHS and apply `hstreamEval`
    have hsplit34 : sumR (fun j => frobFE2 k (
        (let ptK := sp.point.map (invFrobFE2 k); let wtK := sp.weights.toList.map (invFrobFE2 k); let r12K := ptK.take 12
         let pt := lo ++ cubePtF 7 j ++ hi
         let tab1 := cmTabF (r12K.take 11) [] ((pt.drop 1).take 15) 1590 1
         let tab0 := cmTabF (r12K.take 11) [] ((pt.drop 1).take 15) 1163 1
         (eqAtF (ptK.drop 12) 0 * eqAtF (r12K.drop 11) 0 * eqPtF (bitsF 30 5) (pt.drop 16) *
           (eqPtF (bitsF 0 1) (pt.take 1) * (∑ l ∈ range 17, tab1.getD (4 * l) 0 * encKF wtK l 0) +
            eqPtF (bitsF 1 1) (pt.take 1) * (∑ l ∈ range 17, tab1.getD (4 * l) 0 * encKF wtK l 1)) +
          eqAtF (ptK.drop 12) 0 * eqAtF (r12K.drop 11) 1 * eqPtF (bitsF 29 5) (pt.drop 16) *
           (eqPtF (bitsF 0 1) (pt.take 1) * (∑ l ∈ range 17, tab0.getD (4 * l) 0 * encKF wtK l 0) +
            eqPtF (bitsF 1 1) (pt.take 1) * (∑ l ∈ range 17, tab0.getD (4 * l) 0 * encKF wtK l 1)))) * s.getD j 0)) 128 =
        eqAtF (sp.point.drop 12) 0 * eqAtF (r12.drop 11) 0 * eqPtFB (bitsF 30 5) hiK.tail *
          (∑ x ∈ range 1590, eqAtF (r12.take 11) x * ∑ l ∈ range 17, encArr.getD l 0 * eqAtF loK.tail ((17 * x + l) % 128) *
            ((if (17 * x + l) / 128 < 128 then 1 + hiK.headD 0 else hiK.headD 0) * sKA.getD (((17 * x + l) / 128) % 128) 0)) +
        eqAtF (sp.point.drop 12) 0 * eqAtF (r12.drop 11) 1 * eqPtFB (bitsF 29 5) hiK.tail *
          (∑ x ∈ range 1163, eqAtF (r12.take 11) x * ∑ l ∈ range 17, encArr.getD l 0 * eqAtF loK.tail ((17 * x + l) % 128) *
            ((if (17 * x + l) / 128 < 128 then 1 + hiK.headD 0 else hiK.headD 0) * sKA.getD (((17 * x + l) / 128) % 128) 0)) := by
      rw [← hstreamEval 30 0 1590 (by norm_num), ← hstreamEval 29 1 1163 (by norm_num), ← sumR_add_fn]
      exact sumR_congr' _ _ 128 fun j _ => by dsimp only; rw [add_mul, frobFE2_add]
    rw [hsplit34]
    -- Now factor `1590 = 12 * 128 + 54` and `1163 = 9 * 128 + 11` and match `sMain + sTail1 + sTail0`
    have hsplitN : ∀ (qB rem : ℕ) (hq : qB ≤ 12) (hrem : rem ≤ 54),
        ∑ x ∈ range (qB * 128 + rem), eqAtF (r12.take 11) x *
          ∑ l ∈ range 17, encArr.getD l 0 * eqAtF loK.tail ((17 * x + l) % 128) *
            ((if (17 * x + l) / 128 < 128 then 1 + hiK.headD 0 else hiK.headD 0) * sKA.getD (((17 * x + l) / 128) % 128) 0) =
        (∑ xl ∈ range 128, eqAtF (r12.take 7) xl * ∑ l ∈ range 17, encArr.getD l 0 * eqAtF loK.tail ((17 * xl + l) % 128) *
          ∑ xh ∈ range qB, eqAtF ((r12.take 11).drop 7) xh *
            ((if 17 * xh + (17 * xl + l) / 128 < 128 then 1 + hiK.headD 0 else hiK.headD 0) * sKA.getD ((17 * xh + (17 * xl + l) / 128) % 128) 0)) +
        eqAtF ((r12.take 11).drop 7) qB * ∑ xl ∈ range rem, eqAtF (r12.take 7) xl *
          ∑ l ∈ range 17, encArr.getD l 0 * eqAtF loK.tail ((17 * xl + l) % 128) *
            ((if 17 * qB + (17 * xl + l) / 128 < 128 then 1 + hiK.headD 0 else hiK.headD 0) * sKA.getD ((17 * qB + (17 * xl + l) / 128) % 128) 0) := by
      intro qB rem hq hrem
      have hr11 : (r12.take 11).length = 11 := by simp [hr12]
      have ht7 : (r12.take 11).take 7 = r12.take 7 := by rw [List.take_take]; rfl
      rw [Finset.sum_range_add, sum_range_mulK qB 128]
      refine congrArg₂ (· + ·) ?_ ?_
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun xl hxl => ?_
        have hxl' := Finset.mem_range.mp hxl
        rw [Finset.mul_sum]
        trans (∑ xh ∈ range qB, ∑ l ∈ range 17,
          eqAtF (r12.take 7) xl * (encArr.getD l 0 * eqAtF loK.tail ((17 * xl + l) % 128)) *
          (eqAtF ((r12.take 11).drop 7) xh *
            ((if 17 * xh + (17 * xl + l) / 128 < 128 then 1 + hiK.headD 0 else hiK.headD 0) * sKA.getD ((17 * xh + (17 * xl + l) / 128) % 128) 0)))
        · refine Finset.sum_congr rfl fun xh _ => ?_
          rw [eqAtF_r11_74 (r12.take 11) hr11 xh xl hxl', ht7, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [show (17 * (128 * xh + xl) + l) % 128 = (17 * xl + l) % 128 by omega,
            show (17 * (128 * xh + xl) + l) / 128 = 17 * xh + (17 * xl + l) / 128 by omega]; ring
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => by rw [← Finset.mul_sum]; ring
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun xl hxl => ?_
        have hxl' : xl < 128 := by have := Finset.mem_range.mp hxl; omega
        rw [show qB * 128 + xl = 128 * qB + xl by omega, eqAtF_r11_74 (r12.take 11) hr11 qB xl hxl', ht7,
          Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [show (17 * (128 * qB + xl) + l) % 128 = (17 * xl + l) % 128 by omega,
          show (17 * (128 * qB + xl) + l) / 128 = 17 * qB + (17 * xl + l) / 128 by omega]; ring
    rw [show (1590 : ℕ) = 12 * 128 + 54 from rfl, hsplitN 12 54 (by norm_num) (by norm_num),
      show (1163 : ℕ) = 9 * 128 + 11 from rfl, hsplitN 9 11 (by norm_num) (by norm_num)]
    set cS1 := eqAtF (sp.point.drop 12) 0 * eqAtF (r12.drop 11) 0 * eqPtFB (bitsF 30 5) hiK.tail
    set cS0 := eqAtF (sp.point.drop 12) 0 * eqAtF (r12.drop 11) 1 * eqPtFB (bitsF 29 5) hiK.tail
    have hrHi4 : ∀ xh < 16, (eqKernelAFB ((r12.take 11).drop 7)).getD xh 0 = eqAtF ((r12.take 11).drop 7) xh := fun xh hxh =>
      eqKernelAFB_getD_lt0 _ xh (by simp [hr12]; exact hxh)
    have hrLo7 : ∀ xl < 128, (eqKernelAFB (r12.take 7)).getD xl 0 = eqAtF (r12.take 7) xl := fun xl hxl =>
      eqKernelAFB_getD_lt0 _ xl (by simp [hr12]; exact hxl)
    have heLo7 : ∀ a < 128, eqLo7K.getD a 0 = eqAtF loK.tail a := fun a ha =>
      eqKernelAFB_getD_lt0 loK.tail a (by rw [hlo7K]; exact ha)
    simp only [m2B_mul, eqAtFB_eq]
    set hi0S := Array.ofFn (n := 128) fun c : Fin 128 => m2Prepared (prepareField (hiK.headD 0)) (sKA.getD c.1 0)
    set sFull := Array.ofFn (n := 256) fun c : Fin 256 =>
      if c.1 < 128 then sKA.getD c.1 0 + hi0S.getD c.1 0 else hi0S.getD (c.1 - 128) 0
    have hsfGet : ∀ c < 256, sFull.getD c 0 =
        (if c < 128 then 1 + hiK.headD 0 else hiK.headD 0) * sKA.getD (c % 128) 0 := fun c hc => by
      rw [getD_ofFn 256 _ 0 c hc]; dsimp only
      by_cases h128 : c < 128
      · simp only [h128, ↓reduceIte, hi0S]
        rw [getD_ofFn 128 _ 0 c h128, m2Prepared_eq, m2B_mul, Nat.mod_eq_of_lt h128]; ring
      · have hge128 : 128 ≤ c := Nat.le_of_not_lt h128
        have hcSub : c - 128 < 128 := Nat.sub_lt_left_of_lt_add hge128 hc
        have hcMod : c - 128 = c % 128 := by
          rw [Nat.mod_eq_sub_mod hge128, Nat.mod_eq_of_lt hcSub]
        simp only [h128, ↓reduceIte, hi0S]
        rw [getD_ofFn 128 _ 0 (c - 128) hcSub]; dsimp only
        rw [m2Prepared_eq, m2B_mul, hcMod]
    set wHiP := prepareGather 12 fun xh =>
      (if xh < 9 then cS1 + cS0 else cS1) * (eqKernelAFB ((r12.take 11).drop 7)).getD xh 0
    set sFullP := prepareGather 222 fun c => sFull.getD c 0
    set hA := Array.ofFn (n := 18) fun q : Fin 18 =>
      sumU (fun xh => multiplyGatherFactors (wHiP.getD xh defaultGF) (sFullP.getD (17 * xh + q.1) defaultGF)) 0 12
    have hhAGet : ∀ q < 18, hA.getD q 0 =
        cS1 * ∑ xh ∈ range 12, (eqKernelAFB ((r12.take 11).drop 7)).getD xh 0 * sFull.getD (17 * xh + q) 0 +
        cS0 * ∑ xh ∈ range 9, (eqKernelAFB ((r12.take 11).drop 7)).getD xh 0 * sFull.getD (17 * xh + q) 0 := fun q hq => by
      rw [getD_ofFn 18 _ 0 q hq]; dsimp only
      rw [sumU_range_finset, Nat.sub_zero]
      have h12 : ∑ i ∈ range 12, (multiplyGatherFactors (wHiP.getD (0 + i) defaultGF) (sFullP.getD (17 * (0 + i) + q) defaultGF)).fin =
          ∑ xh ∈ range 12, (if xh < 9 then (cS1 + cS0) else cS1) *
            ((eqKernelAFB ((r12.take 11).drop 7)).getD xh 0 * sFull.getD (17 * xh + q) 0) := by
        refine Finset.sum_congr rfl fun xh hxh => ?_
        have hxh' := Finset.mem_range.mp hxh
        rw [Nat.zero_add, prepareGather_getD 12 _ xh hxh', prepareGather_getD 222 _ (17 * xh + q) (by omega),
          multiplyGatherFactors_eq, fin_m2U_eq, mul_assoc]
      rw [h12, show (12 : ℕ) = 9 + 3 from rfl, Finset.sum_range_add, Finset.sum_range_add]
      conv_rhs => rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      have h9a : ∑ x ∈ range 9, (if x < 9 then cS1 + cS0 else cS1) *
            ((eqKernelAFB ((r12.take 11).drop 7)).getD x 0 * sFull.getD (17 * x + q) 0) =
          ∑ x ∈ range 9, cS1 * ((eqKernelAFB ((r12.take 11).drop 7)).getD x 0 * sFull.getD (17 * x + q) 0) +
          ∑ x ∈ range 9, cS0 * ((eqKernelAFB ((r12.take 11).drop 7)).getD x 0 * sFull.getD (17 * x + q) 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [ite_eq_left (Finset.mem_range.mp hx)]; ring
      have h3a : ∑ x ∈ range 3, (if 9 + x < 9 then cS1 + cS0 else cS1) *
            ((eqKernelAFB ((r12.take 11).drop 7)).getD (9 + x) 0 * sFull.getD (17 * (9 + x) + q) 0) =
          ∑ x ∈ range 3, cS1 * ((eqKernelAFB ((r12.take 11).drop 7)).getD (9 + x) 0 * sFull.getD (17 * (9 + x) + q) 0) := by
        refine Finset.sum_congr rfl fun x _ => by rw [ite_eq_right (by omega)]
      rw [h9a, h3a]; ring
    set c12 := cS1 * (eqKernelAFB ((r12.take 11).drop 7)).getD 12 0
    set c9 := cS0 * (eqKernelAFB ((r12.take 11).drop 7)).getD 9 0
    set hB := Array.ofFn (n := 18) fun q : Fin 18 => hA.getD q.1 0 + c12 * sFull.getD (204 + q.1) 0
    set hC := Array.ofFn (n := 18) fun q : Fin 18 => hB.getD q.1 0 + c9 * sFull.getD (153 + q.1) 0
    have hGo := spBotStreamsGo_eq (eqKernelAFB (r12.take 7)) hA hB hC eqLo7K encArr 128 0 0 rfl (by omega)
    dsimp only at hGo
    simp only [Nat.sub_zero, zero_add] at hGo
    rw [hGo]
    have hSplitRow : ∀ xl ∈ range 128,
        (eqKernelAFB (r12.take 7)).getD xl 0 * ∑ l ∈ range 17, encArr.getD l 0 *
          (eqLo7K.getD ((17 * xl + l) % 128) 0 *
            (if xl < 11 then hC else if xl < 54 then hB else hA).getD ((17 * xl + l) / 128) 0) =
        (eqKernelAFB (r12.take 7)).getD xl 0 * ∑ l ∈ range 17, encArr.getD l 0 *
          (eqLo7K.getD ((17 * xl + l) % 128) 0 * hA.getD ((17 * xl + l) / 128) 0) +
        (if xl < 54 then
          cS1 * (eqKernelAFB ((r12.take 11).drop 7)).getD 12 0 *
            ((eqKernelAFB (r12.take 7)).getD xl 0 * ∑ l ∈ range 17, encArr.getD l 0 *
              (eqLo7K.getD ((17 * xl + l) % 128) 0 * sFull.getD (204 + (17 * xl + l) / 128) 0)) else 0) +
        (if xl < 11 then
          cS0 * (eqKernelAFB ((r12.take 11).drop 7)).getD 9 0 *
            ((eqKernelAFB (r12.take 7)).getD xl 0 * ∑ l ∈ range 17, encArr.getD l 0 *
              (eqLo7K.getD ((17 * xl + l) % 128) 0 * sFull.getD (153 + (17 * xl + l) / 128) 0)) else 0) := by
      intro xl hxl
      have hxl' := Finset.mem_range.mp hxl
      have hHget : ∀ l ∈ range 17,
          (if xl < 11 then hC else if xl < 54 then hB else hA).getD ((17 * xl + l) / 128) 0 =
          hA.getD ((17 * xl + l) / 128) 0 +
            (if xl < 54 then c12 * sFull.getD (204 + (17 * xl + l) / 128) 0 else 0) +
            (if xl < 11 then c9 * sFull.getD (153 + (17 * xl + l) / 128) 0 else 0) := by
        intro l hl
        have hl' := Finset.mem_range.mp hl
        have hq18 : (17 * xl + l) / 128 < 18 := by omega
        by_cases h11 : xl < 11
        · have h54 : xl < 54 := by omega
          simp only [h11, h54, ↓reduceIte, hC, hB]
          rw [getD_ofFn 18 _ 0 _ hq18, getD_ofFn 18 _ 0 _ hq18]
        · by_cases h54 : xl < 54
          · simp only [h11, h54, ↓reduceIte, hB, add_zero]
            rw [getD_ofFn 18 _ 0 _ hq18]
          · simp only [h11, h54, ↓reduceIte, add_zero]
      have hL : ∑ l ∈ range 17, encArr.getD l 0 *
            (eqLo7K.getD ((17 * xl + l) % 128) 0 *
              (if xl < 11 then hC else if xl < 54 then hB else hA).getD ((17 * xl + l) / 128) 0) =
          (∑ l ∈ range 17, encArr.getD l 0 * (eqLo7K.getD ((17 * xl + l) % 128) 0 * hA.getD ((17 * xl + l) / 128) 0)) +
          (if xl < 54 then c12 * ∑ l ∈ range 17, encArr.getD l 0 *
            (eqLo7K.getD ((17 * xl + l) % 128) 0 * sFull.getD (204 + (17 * xl + l) / 128) 0) else 0) +
          (if xl < 11 then c9 * ∑ l ∈ range 17, encArr.getD l 0 *
            (eqLo7K.getD ((17 * xl + l) % 128) 0 * sFull.getD (153 + (17 * xl + l) / 128) 0) else 0) := by
        have hcongr : ∑ l ∈ range 17, encArr.getD l 0 *
              (eqLo7K.getD ((17 * xl + l) % 128) 0 *
                (if xl < 11 then hC else if xl < 54 then hB else hA).getD ((17 * xl + l) / 128) 0) =
            ∑ l ∈ range 17, (encArr.getD l 0 * (eqLo7K.getD ((17 * xl + l) % 128) 0 * hA.getD ((17 * xl + l) / 128) 0) +
              (if xl < 54 then c12 * (encArr.getD l 0 * (eqLo7K.getD ((17 * xl + l) % 128) 0 * sFull.getD (204 + (17 * xl + l) / 128) 0)) else 0) +
              (if xl < 11 then c9 * (encArr.getD l 0 * (eqLo7K.getD ((17 * xl + l) % 128) 0 * sFull.getD (153 + (17 * xl + l) / 128) 0)) else 0)) :=
          Finset.sum_congr rfl fun l hl => by
            rw [hHget l hl]
            by_cases h11 : xl < 11 <;> by_cases h54 : xl < 54 <;>
              simp only [h11, h54, ↓reduceIte, add_zero] <;> ring
        rw [hcongr, Finset.sum_add_distrib, Finset.sum_add_distrib]
        by_cases h11 : xl < 11 <;> by_cases h54 : xl < 54 <;>
          simp only [h11, h54, ↓reduceIte, Finset.sum_const_zero, add_zero, Finset.mul_sum]
      rw [hL, mul_add, mul_add]
      by_cases h11 : xl < 11 <;> by_cases h54 : xl < 54 <;>
        simp only [h11, h54, ↓reduceIte, mul_zero, add_zero, c12, c9] <;> ring
    rw [Finset.sum_congr rfl hSplitRow, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hsum54 : ∑ xl ∈ range 128, (if xl < 54 then
          cS1 * (eqKernelAFB ((r12.take 11).drop 7)).getD 12 0 *
            ((eqKernelAFB (r12.take 7)).getD xl 0 * ∑ l ∈ range 17, encArr.getD l 0 *
              (eqLo7K.getD ((17 * xl + l) % 128) 0 * sFull.getD (204 + (17 * xl + l) / 128) 0)) else 0) =
        cS1 * (eqKernelAFB ((r12.take 11).drop 7)).getD 12 0 *
          ∑ xl ∈ range 54, (eqKernelAFB (r12.take 7)).getD xl 0 * ∑ l ∈ range 17, encArr.getD l 0 *
            (eqLo7K.getD ((17 * xl + l) % 128) 0 * sFull.getD (204 + (17 * xl + l) / 128) 0) := by
      rw [show (128 : ℕ) = 54 + 74 from rfl, Finset.sum_range_add]
      have hA54 : ∑ xl ∈ range 54, (if xl < 54 then
            cS1 * (eqKernelAFB ((r12.take 11).drop 7)).getD 12 0 *
              ((eqKernelAFB (r12.take 7)).getD xl 0 * ∑ l ∈ range 17, encArr.getD l 0 *
                (eqLo7K.getD ((17 * xl + l) % 128) 0 * sFull.getD (204 + (17 * xl + l) / 128) 0)) else 0) =
          cS1 * (eqKernelAFB ((r12.take 11).drop 7)).getD 12 0 *
            ∑ xl ∈ range 54, (eqKernelAFB (r12.take 7)).getD xl 0 * ∑ l ∈ range 17, encArr.getD l 0 *
              (eqLo7K.getD ((17 * xl + l) % 128) 0 * sFull.getD (204 + (17 * xl + l) / 128) 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun xl hxl => by rw [if_pos (Finset.mem_range.mp hxl)]
      have hB54 : ∑ x ∈ range 74, (if 54 + x < 54 then
            cS1 * (eqKernelAFB ((r12.take 11).drop 7)).getD 12 0 *
              ((eqKernelAFB (r12.take 7)).getD (54 + x) 0 * ∑ l ∈ range 17, encArr.getD l 0 *
                (eqLo7K.getD ((17 * (54 + x) + l) % 128) 0 * sFull.getD (204 + (17 * (54 + x) + l) / 128) 0)) else 0) = 0 :=
        Finset.sum_eq_zero fun x _ => by rw [if_neg (by omega)]
      rw [hA54, hB54, add_zero]
    have hsum11 : ∑ xl ∈ range 128, (if xl < 11 then
          cS0 * (eqKernelAFB ((r12.take 11).drop 7)).getD 9 0 *
            ((eqKernelAFB (r12.take 7)).getD xl 0 * ∑ l ∈ range 17, encArr.getD l 0 *
              (eqLo7K.getD ((17 * xl + l) % 128) 0 * sFull.getD (153 + (17 * xl + l) / 128) 0)) else 0) =
        cS0 * (eqKernelAFB ((r12.take 11).drop 7)).getD 9 0 *
          ∑ xl ∈ range 11, (eqKernelAFB (r12.take 7)).getD xl 0 * ∑ l ∈ range 17, encArr.getD l 0 *
            (eqLo7K.getD ((17 * xl + l) % 128) 0 * sFull.getD (153 + (17 * xl + l) / 128) 0) := by
      rw [show (128 : ℕ) = 11 + 117 from rfl, Finset.sum_range_add]
      have hA11 : ∑ xl ∈ range 11, (if xl < 11 then
            cS0 * (eqKernelAFB ((r12.take 11).drop 7)).getD 9 0 *
              ((eqKernelAFB (r12.take 7)).getD xl 0 * ∑ l ∈ range 17, encArr.getD l 0 *
                (eqLo7K.getD ((17 * xl + l) % 128) 0 * sFull.getD (153 + (17 * xl + l) / 128) 0)) else 0) =
          cS0 * (eqKernelAFB ((r12.take 11).drop 7)).getD 9 0 *
            ∑ xl ∈ range 11, (eqKernelAFB (r12.take 7)).getD xl 0 * ∑ l ∈ range 17, encArr.getD l 0 *
              (eqLo7K.getD ((17 * xl + l) % 128) 0 * sFull.getD (153 + (17 * xl + l) / 128) 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun xl hxl => by rw [if_pos (Finset.mem_range.mp hxl)]
      have hB11 : ∑ x ∈ range 117, (if 11 + x < 11 then
            cS0 * (eqKernelAFB ((r12.take 11).drop 7)).getD 9 0 *
              ((eqKernelAFB (r12.take 7)).getD (11 + x) 0 * ∑ l ∈ range 17, encArr.getD l 0 *
                (eqLo7K.getD ((17 * (11 + x) + l) % 128) 0 * sFull.getD (153 + (17 * (11 + x) + l) / 128) 0)) else 0) = 0 :=
        Finset.sum_eq_zero fun x _ => by rw [if_neg (by omega)]
      rw [hA11, hB11, add_zero]
    rw [hsum54, hsum11]
    have hMain : ∑ xl ∈ range 128, (eqKernelAFB (r12.take 7)).getD xl 0 *
        ∑ l ∈ range 17, encArr.getD l 0 * (eqLo7K.getD ((17 * xl + l) % 128) 0 *
          hA.getD ((17 * xl + l) / 128) 0) =
        cS1 * (∑ xl ∈ range 128, eqAtF (r12.take 7) xl * ∑ l ∈ range 17, encArr.getD l 0 * eqAtF loK.tail ((17 * xl + l) % 128) *
          ∑ xh ∈ range 12, eqAtF ((r12.take 11).drop 7) xh * ((if 17 * xh + (17 * xl + l) / 128 < 128 then 1 + hiK.headD 0 else hiK.headD 0) * sKA.getD ((17 * xh + (17 * xl + l) / 128) % 128) 0)) +
        cS0 * (∑ xl ∈ range 128, eqAtF (r12.take 7) xl * ∑ l ∈ range 17, encArr.getD l 0 * eqAtF loK.tail ((17 * xl + l) % 128) *
          ∑ xh ∈ range 9, eqAtF ((r12.take 11).drop 7) xh * ((if 17 * xh + (17 * xl + l) / 128 < 128 then 1 + hiK.headD 0 else hiK.headD 0) * sKA.getD ((17 * xh + (17 * xl + l) / 128) % 128) 0)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun xl hxl => ?_
      have hxl' := Finset.mem_range.mp hxl
      rw [hrLo7 xl hxl', Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hl' := Finset.mem_range.mp hl
      have hq18 : (17 * xl + l) / 128 < 18 := by omega
      rw [heLo7 _ (Nat.mod_lt _ (by norm_num)), hhAGet ((17 * xl + l) / 128) hq18]
      have h12' : ∑ xh ∈ range 12, (eqKernelAFB ((r12.take 11).drop 7)).getD xh 0 *
            sFull.getD (17 * xh + (17 * xl + l) / 128) 0 =
          ∑ xh ∈ range 12, eqAtF ((r12.take 11).drop 7) xh * ((if 17 * xh + (17 * xl + l) / 128 < 128 then 1 + hiK.headD 0 else hiK.headD 0) * sKA.getD ((17 * xh + (17 * xl + l) / 128) % 128) 0) :=
        Finset.sum_congr rfl fun xh hxh => by
          have := Finset.mem_range.mp hxh; rw [hrHi4 xh (by omega), hsfGet _ (by omega)]
      have h9' : ∑ xh ∈ range 9, (eqKernelAFB ((r12.take 11).drop 7)).getD xh 0 *
            sFull.getD (17 * xh + (17 * xl + l) / 128) 0 =
          ∑ xh ∈ range 9, eqAtF ((r12.take 11).drop 7) xh * ((if 17 * xh + (17 * xl + l) / 128 < 128 then 1 + hiK.headD 0 else hiK.headD 0) * sKA.getD ((17 * xh + (17 * xl + l) / 128) % 128) 0) :=
        Finset.sum_congr rfl fun xh hxh => by
          have := Finset.mem_range.mp hxh; rw [hrHi4 xh (by omega), hsfGet _ (by omega)]
      rw [h12', h9']; ring
    have hT1 : cS1 * (eqKernelAFB ((r12.take 11).drop 7)).getD 12 0 *
        ∑ xl ∈ range 54, (eqKernelAFB (r12.take 7)).getD xl 0 * ∑ l ∈ range 17, encArr.getD l 0 *
          (eqLo7K.getD ((17 * xl + l) % 128) 0 * sFull.getD (204 + (17 * xl + l) / 128) 0) =
        cS1 * (eqAtF ((r12.take 11).drop 7) 12 * ∑ xl ∈ range 54, eqAtF (r12.take 7) xl * ∑ l ∈ range 17, encArr.getD l 0 * eqAtF loK.tail ((17 * xl + l) % 128) *
          ((if 17 * 12 + (17 * xl + l) / 128 < 128 then 1 + hiK.headD 0 else hiK.headD 0) * sKA.getD ((17 * 12 + (17 * xl + l) / 128) % 128) 0)) := by
      rw [hrHi4 12 (by omega), mul_assoc]
      refine congrArg (cS1 * ·) (congrArg₂ (· * ·) rfl (Finset.sum_congr rfl fun xl hxl => ?_))
      have hxl' := Finset.mem_range.mp hxl
      rw [hrLo7 xl (by omega)]
      refine congrArg₂ (· * ·) rfl (Finset.sum_congr rfl fun l hl => ?_)
      have hl' := Finset.mem_range.mp hl
      rw [heLo7 _ (Nat.mod_lt _ (by norm_num)), hsfGet (204 + (17 * xl + l) / 128) (by omega),
        show 17 * 12 = 204 from rfl]; ring
    have hT0 : cS0 * (eqKernelAFB ((r12.take 11).drop 7)).getD 9 0 *
        ∑ xl ∈ range 11, (eqKernelAFB (r12.take 7)).getD xl 0 * ∑ l ∈ range 17, encArr.getD l 0 *
          (eqLo7K.getD ((17 * xl + l) % 128) 0 * sFull.getD (153 + (17 * xl + l) / 128) 0) =
        cS0 * (eqAtF ((r12.take 11).drop 7) 9 * ∑ xl ∈ range 11, eqAtF (r12.take 7) xl * ∑ l ∈ range 17, encArr.getD l 0 * eqAtF loK.tail ((17 * xl + l) % 128) *
          ((if 17 * 9 + (17 * xl + l) / 128 < 128 then 1 + hiK.headD 0 else hiK.headD 0) * sKA.getD ((17 * 9 + (17 * xl + l) / 128) % 128) 0)) := by
      rw [hrHi4 9 (by omega), mul_assoc]
      refine congrArg (cS0 * ·) (congrArg₂ (· * ·) rfl (Finset.sum_congr rfl fun xl hxl => ?_))
      have hxl' := Finset.mem_range.mp hxl
      rw [hrLo7 xl (by omega)]
      refine congrArg₂ (· * ·) rfl (Finset.sum_congr rfl fun l hl => ?_)
      have hl' := Finset.mem_range.mp hl
      rw [heLo7 _ (Nat.mod_lt _ (by norm_num)), hsfGet (153 + (17 * xl + l) / 128) (by omega),
        show 17 * 9 = 153 from rfl]; ring
    rw [hMain, hT1, hT0]; ring
  · -- Components 5 & 6: X1 (`baseChunk = 12, cb = 1`) + X0 (`baseChunk = 25, cb = 0`)
    unfold spBotX10 uncachedCorners; dsimp only
    rw [sumR_eq_sum', show (128 : ℕ) = 16 * 8 from rfl, sum_range_mulK 16 8]
    simp only [m2B_mul, eqAtFB_eq]
    have hxj : ∀ jHi4 ∈ range 16, ∀ jLo3 ∈ range 8,
        frobFE2 k ((let ptK := sp.point.map (invFrobFE2 k); let wtK := sp.weights.toList.map (invFrobFE2 k); let r12K := ptK.take 12
          let pt := lo ++ cubePtF 7 (8 * jHi4 + jLo3) ++ hi
          let lX := eqPtF (bitsF 0 1) (pt.take 1) * (∑ l ∈ range 17, eqPtF (bitsF (992 + l) 10) (pt.drop 11) * encKF wtK l 0) +
                    eqPtF (bitsF 1 1) (pt.take 1) * (∑ l ∈ range 17, eqPtF (bitsF (992 + l) 10) (pt.drop 11) * encKF wtK l 1)
          (eqAtF (ptK.drop 12) 0 * xChunkFactor r12K ((pt.drop 1).take 9) 12 * eqPtF (bitsF 1 1) ((pt.drop 10).take 1) * lX +
           eqAtF (ptK.drop 12) 0 * xChunkFactor r12K ((pt.drop 1).take 9) 25 * eqPtF (bitsF 0 1) ((pt.drop 10).take 1) * lX)) * s.getD (8 * jHi4 + jLo3) 0) =
        eqAtF (sp.point.drop 12) 0 *
          ((if jHi4 = 0 then encArr.getD 0 0 * eqAtF hiK 62 + encArr.getD 16 0 * eqAtF hiK 63 else encArr.getD jHi4 0 * eqAtF hiK 62) *
          (if jLo3 / 4 = 1 then xChunkFactor r12 (loK.tail ++ bitsF (jLo3 % 4) 2) 12 else xChunkFactor r12 (loK.tail ++ bitsF (jLo3 % 4) 2) 25) *
          sKA.getD (8 * jHi4 + jLo3) 0) := by
      intro jHi4 hjHi4 jLo3 hjLo3
      have hjHi4' := Finset.mem_range.mp hjHi4; have hjLo3' := Finset.mem_range.mp hjLo3
      have hsp7 : cubePtF 7 (8 * jHi4 + jLo3) = cubePtF 2 (jLo3 % 4) ++ cubePtF 1 (jLo3 / 4) ++ cubePtF 4 jHi4 := by
        have h1 := cubePtF_split 3 4 jHi4 jLo3 (by omega)
        have h2 := cubePtF_split 2 1 (jLo3 / 4) (jLo3 % 4) (by omega)
        rw [show 2 ^ 2 * (jLo3 / 4) + jLo3 % 4 = jLo3 by omega] at h2
        simpa only [show 2 ^ 3 = 8 from rfl, h2] using h1
      have hy9 : ((loK ++ cubePtF 7 (8 * jHi4 + jLo3) ++ hiK).drop 1).take 9 = loK.tail ++ bitsF (jLo3 % 4) 2 := by
        rw [List.append_assoc, List.drop_append_of_le_length (by omega), List.drop_one,
          List.take_append, hlo7K, List.take_of_length_le (by omega), hsp7, List.append_assoc, List.append_assoc,
          List.take_append_of_le_length (by simp [cubePtF_length]),
          show 9 - 7 = 2 from rfl, List.take_of_length_le (by simp [cubePtF_length]), cubePtF_eq_bitsF]
      have hcb : ((loK ++ cubePtF 7 (8 * jHi4 + jLo3) ++ hiK).drop 10).take 1 = cubePtF 1 (jLo3 / 4) := by
        rw [List.append_assoc, List.drop_append, hloK, List.drop_eq_nil_of_le (by omega), List.nil_append,
          hsp7, List.append_assoc, List.append_assoc,
          show (10 - 8 : ℕ) = (cubePtF 2 (jLo3 % 4)).length from by rw [cubePtF_length], List.drop_left,
          List.take_append_of_le_length (by simp [cubePtF_length]), List.take_of_length_le (by simp [cubePtF_length])]
      have hdrop11 : (loK ++ cubePtF 7 (8 * jHi4 + jLo3) ++ hiK).drop 11 = cubePtF 4 jHi4 ++ hiK := by
        rw [List.append_assoc, List.drop_append, hloK, List.drop_eq_nil_of_le (by omega), List.nil_append,
          hsp7, List.append_assoc, List.append_assoc, List.drop_append,
          List.drop_eq_nil_of_le (by rw [cubePtF_length]; omega), List.nil_append, cubePtF_length,
          show (11 - 8 - 2 : ℕ) = (cubePtF 1 (jLo3 / 4)).length from by rw [cubePtF_length], List.drop_left]
      have ht1 : (lo ++ cubePtF 7 (8 * jHi4 + jLo3) ++ hi).take 1 = lo.take 1 := by
        rw [List.append_assoc, List.take_append_of_le_length (by omega)]
      have hbitCb : ∀ cb < 2, eqPtF (bitsF cb 1) (cubePtF 1 (jLo3 / 4)) = if jLo3 / 4 = cb then 1 else 0 := fun cb hcb' => by
        rw [cubePtF_eq_bitsF]
        rcases (show jLo3 / 4 = 0 ∨ jLo3 / 4 = 1 by omega) with h | h <;>
        rcases (show cb = 0 ∨ cb = 1 by omega) with rfl | rfl <;>
        simp [h, bitsF, eqPtF, CharTwo.add_self_eq_zero]
      have hlX : frobFE2 k (eqPtF (bitsF 0 1) (lo.take 1) * (∑ l ∈ range 17, eqPtF (bitsF (992 + l) 10) ((lo ++ cubePtF 7 (8 * jHi4 + jLo3) ++ hi).drop 11) * encKF (sp.weights.toList.map (invFrobFE2 k)) l 0) +
          eqPtF (bitsF 1 1) (lo.take 1) * (∑ l ∈ range 17, eqPtF (bitsF (992 + l) 10) ((lo ++ cubePtF 7 (8 * jHi4 + jLo3) ++ hi).drop 11) * encKF (sp.weights.toList.map (invFrobFE2 k)) l 1)) =
          if jHi4 = 0 then encArr.getD 0 0 * eqAtF hiK 62 + encArr.getD 16 0 * eqAtF hiK 63 else encArr.getD jHi4 0 * eqAtF hiK 62 := by
        rw [frobFE2_add, Finset.mul_sum, Finset.mul_sum, frobFE2_sum, frobFE2_sum, ← Finset.sum_add_distrib]
        have hl17 : ∀ l ∈ range 17,
            frobFE2 k (eqPtF (bitsF 0 1) (lo.take 1) * (eqPtF (bitsF (992 + l) 10) ((lo ++ cubePtF 7 (8 * jHi4 + jLo3) ++ hi).drop 11) * encKF (sp.weights.toList.map (invFrobFE2 k)) l 0)) +
            frobFE2 k (eqPtF (bitsF 1 1) (lo.take 1) * (eqPtF (bitsF (992 + l) 10) ((lo ++ cubePtF 7 (8 * jHi4 + jLo3) ++ hi).drop 11) * encKF (sp.weights.toList.map (invFrobFE2 k)) l 1)) =
            (if jHi4 = (992 + l) % 16 then 1 else 0) * eqAtF hiK ((992 + l) / 16) * encArr.getD l 0 := by
          intro l hl
          have hl' := Finset.mem_range.mp hl
          have hfac : frobFE2 k (eqPtF (bitsF 0 1) (lo.take 1) * (eqPtF (bitsF (992 + l) 10) ((lo ++ cubePtF 7 (8 * jHi4 + jLo3) ++ hi).drop 11) * encKF (sp.weights.toList.map (invFrobFE2 k)) l 0)) +
              frobFE2 k (eqPtF (bitsF 1 1) (lo.take 1) * (eqPtF (bitsF (992 + l) 10) ((lo ++ cubePtF 7 (8 * jHi4 + jLo3) ++ hi).drop 11) * encKF (sp.weights.toList.map (invFrobFE2 k)) l 1)) =
              frobFE2 k (eqPtF (bitsF (992 + l) 10) ((lo ++ cubePtF 7 (8 * jHi4 + jLo3) ++ hi).drop 11)) *
              frobFE2 k (eqPtF (bitsF 0 1) (lo.take 1) * encKF (sp.weights.toList.map (invFrobFE2 k)) l 0 +
                         eqPtF (bitsF 1 1) (lo.take 1) * encKF (sp.weights.toList.map (invFrobFE2 k)) l 1) := by
            rw [frobFE2_add]; simp only [frobFE2_mul]; ring
          rw [hfac, frobFE2_eqPtF, frobFE2_bitsF, List.map_drop, List.map_append, List.map_append,
            frobFE2_cubePtF, hdrop11, eqPtF_bitsF10_split (992 + l) jHi4 hiK hjHi4' hhiK, hencFrob l (by omega)]
        rw [Finset.sum_congr rfl hl17, Finset.sum_range_succ]
        have hsum16 : ∑ l ∈ range 16, (if jHi4 = (992 + l) % 16 then (1 : FE2) else 0) * eqAtF hiK ((992 + l) / 16) * encArr.getD l 0 =
            encArr.getD jHi4 0 * eqAtF hiK 62 := by
          rw [Finset.sum_eq_single jHi4]
          · rw [show (992 + jHi4) % 16 = jHi4 by omega, show (992 + jHi4) / 16 = 62 by omega]; simp; ring
          · intro l hl hne; have := Finset.mem_range.mp hl
            rw [show (992 + l) % 16 = l by omega, ite_eq_right (Ne.symm hne)]; simp
          · intro hnot; exact absurd (Finset.mem_range.mpr hjHi4') hnot
        rw [hsum16, show (992 + 16) % 16 = 0 from rfl, show (992 + 16) / 16 = 63 from rfl]
        by_cases hj0 : jHi4 = 0
        · subst hj0; simp; ring
        · simp [hj0]
      dsimp only
      rw [frobFE2_mul, frobFE2_getD, ← getD_toArray, frobFE2_add]
      simp only [frobFE2_mul, frobFE2_eqAtF, frobFE2_xChunkFactor, frobFE2_eqPtF, frobFE2_bitsF,
        List.map_take, List.map_drop, map_frob_invFrob, List.map_append, frobFE2_cubePtF]
      rw [hy9, hcb, ht1, hlX, hbitCb 1 (by decide), hbitCb 0 (by decide)]
      dsimp only [r12, sKA, loK, hiK]
      rcases (show jLo3 / 4 = 0 ∨ jLo3 / 4 = 1 by omega) with h0 | h1
      · simp only [h0, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte, mul_zero, zero_mul, mul_one, zero_add]; ring
      · simp only [h1, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, mul_zero, zero_mul, mul_one, add_zero]; ring
    rw [Finset.sum_congr rfl fun jHi4 hjHi4 => Finset.sum_congr rfl fun jLo3 hjLo3 => hxj jHi4 hjHi4 jLo3 hjLo3]
    -- Split `jLo3 ∈ range 8` into `jLo3 < 4` (X0) and `4 ≤ jLo3` (X1), commute with `jHi4`
    have h8split : ∀ jHi4 ∈ range 16,
        ∑ jLo3 ∈ range 8, eqAtF (sp.point.drop 12) 0 *
          ((if jHi4 = 0 then encArr.getD 0 0 * eqAtF hiK 62 + encArr.getD 16 0 * eqAtF hiK 63 else encArr.getD jHi4 0 * eqAtF hiK 62) *
          (if jLo3 / 4 = 1 then xChunkFactor r12 (loK.tail ++ bitsF (jLo3 % 4) 2) 12 else xChunkFactor r12 (loK.tail ++ bitsF (jLo3 % 4) 2) 25) *
          sKA.getD (8 * jHi4 + jLo3) 0) =
        ∑ jLo2 ∈ range 4, eqAtF (sp.point.drop 12) 0 *
          (xChunkFactor r12 (loK.tail ++ bitsF jLo2 2) 12 *
            ((if jHi4 = 0 then encArr.getD 0 0 * eqAtF hiK 62 + encArr.getD 16 0 * eqAtF hiK 63 else encArr.getD jHi4 0 * eqAtF hiK 62) * sKA.getD (8 * jHi4 + 4 + jLo2) 0) +
           xChunkFactor r12 (loK.tail ++ bitsF jLo2 2) 25 *
            ((if jHi4 = 0 then encArr.getD 0 0 * eqAtF hiK 62 + encArr.getD 16 0 * eqAtF hiK 63 else encArr.getD jHi4 0 * eqAtF hiK 62) * sKA.getD (8 * jHi4 + jLo2) 0)) := by
      intro jHi4 _
      rw [show (8 : ℕ) = 4 + 4 from rfl, Finset.sum_range_add, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun jLo2 hjLo2 => ?_
      have hjLo2' := Finset.mem_range.mp hjLo2
      rw [show jLo2 / 4 = 0 by omega, show jLo2 % 4 = jLo2 by omega,
        show (4 + jLo2) / 4 = 1 by omega, show (4 + jLo2) % 4 = jLo2 by omega,
        show 8 * jHi4 + (4 + jLo2) = 8 * jHi4 + 4 + jLo2 by omega]
      simp only [show (0 : ℕ) ≠ 1 by decide, ↓reduceIte]; ring
    rw [Finset.sum_congr rfl h8split, Finset.sum_comm]
    set lxVec := Array.ofFn (n := 16) fun u : Fin 16 =>
      if u.1 = 0 then encArr.getD 0 0 * hiTabK.getD 62 0 + encArr.getD 16 0 * hiTabK.getD 63 0
      else encArr.getD u.1 0 * hiTabK.getD 62 0
    have hlxP : (prepareGather 16 fun u =>
        if u = 0 then m2Prepared (prepareField (hiTabK.getD 62 0)) (encArr.getD 0 0) + encArr.getD 16 0 * hiTabK.getD 63 0
        else m2Prepared (prepareField (hiTabK.getD 62 0)) (encArr.getD u 0)) =
        prepareGather 16 fun u => lxVec.getD u 0 := by
      rw [prepareGather_eq_ofFn, prepareGather_eq_ofFn]
      refine congrArg (Array.ofFn (n := 16)) (funext fun u => congrArg prepareGatherFactor ?_)
      rw [getD_ofFn 16 _ 0 u.1 u.2]
      dsimp only
      by_cases hu : u.1 = 0
      · simp only [hu, ↓reduceIte, m2Prepared_eq, m2B_mul]; ring
      · simp only [hu, ↓reduceIte, m2Prepared_eq, m2B_mul]; ring
    rw [hlxP, spBotX10Go_eq r12 loK lxVec sKA 4 0 0 rfl (by omega), Nat.sub_zero, zero_add,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun jLo2 _ => ?_
    simp only [Nat.zero_add]
    rw [← Finset.mul_sum]
    refine congrArg₂ (· * ·) rfl ?_
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun jHi4 hjHi4 => ?_
      have hjHi4' := Finset.mem_range.mp hjHi4
      rw [getD_ofFn 16 _ 0 jHi4 hjHi4']; dsimp only
      simp only [hiTabK, eqKernelAFB_getD_lt0 hiK 62 (by rw [hhiK]; decide),
        eqKernelAFB_getD_lt0 hiK 63 (by rw [hhiK]; decide)]
    · refine Finset.sum_congr rfl fun jHi4 hjHi4 => ?_
      have hjHi4' := Finset.mem_range.mp hjHi4
      rw [getD_ofFn 16 _ 0 jHi4 hjHi4']; dsimp only
      simp only [hiTabK, eqKernelAFB_getD_lt0 hiK 62 (by rw [hhiK]; decide),
        eqKernelAFB_getD_lt0 hiK 63 (by rw [hhiK]; decide)]

private theorem wStepDot7_eq (o : OutBF) (k : ℕ) (hk : k < 32) (lo hi s : List FE2)
    (hlo : lo.length = 8) (hhi : hi.length = 6) :
    let wPt := List.ofFn (fun i : Fin 14 => o.ry.getD i.1 0) ++ bitsF 127 7
    let wWtArr := Array.ofFn (n := 24) fun b => PhB.wPlaneWt o.ry o.c0 o.c1 b.1
    m2B (sumRangeFE2 24 fun b => m2B ((tau24Arr0.map (frobFE2 k)).getD b 0) (wWtArr.getD b 0))
        (pcDot7 wPt (lo.map (frobFE2 k)) (hi.map (frobFE2 k)) (s.map (frobFE2 k)).toArray) =
      frobFE2 k (dot7 (wFrobWtBF o ⟨k, hk⟩) lo hi s) := by
  dsimp only
  set wPt := List.ofFn (fun i : Fin 14 => o.ry.getD i.1 0) ++ bitsF 127 7
  have hwPtLen : wPt.length = 21 := by simp [wPt, bitsF_length]
  have hpc := pcDot7_eq wPt (lo.map (frobFE2 k)) (hi.map (frobFE2 k)) (s.map (frobFE2 k))
    hwPtLen (by simp [hlo]) (by simp [hhi])
  rw [m2B_mul, hpc]
  have halpha : (sumRangeFE2 24 fun b =>
        m2B ((tau24Arr0.map (frobFE2 k)).getD b 0)
            ((Array.ofFn (n := 24) fun b : Fin 24 => PhB.wPlaneWt o.ry o.c0 o.c1 b.1).getD b 0)) =
      frobFE2 k (∑ b : Fin 32, tau32FE2 b * invFrobFE2 k (PhB.wPlaneWt o.ry o.c0 o.c1 b.1)) := by
    rw [sumRangeFE2_eq, frobFE2_sum]
    have hfin : (∑ b : Fin 32, frobFE2 k (tau32FE2 b * invFrobFE2 k (PhB.wPlaneWt o.ry o.c0 o.c1 b.1))) =
        ∑ b ∈ range 32, if h : b < 32 then frobFE2 k (tau32FE2 ⟨b, h⟩ * invFrobFE2 k (PhB.wPlaneWt o.ry o.c0 o.c1 b)) else 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun b _ => by simp [b.2]
    rw [hfin]
    symm
    rw [← Finset.sum_subset (s₁ := range 24) (s₂ := range 32) (by intro x hx; simp at hx ⊢; omega)]
    · refine Finset.sum_congr rfl fun b hb => ?_
      have hb' : b < 24 := Finset.mem_range.mp hb
      have hb32 : b < 32 := by omega
      simp only [hb32, ↓reduceDIte, frobFE2_mul, frobFE2_invFrobFE2, m2B_mul]
      rw [← frobFE2_arrGetD, tau24Arr0, getD_ofFn 24 _ 0 b hb', getD_ofFn 24 _ 0 b hb']
    · intro b hb hnot
      have hb24 : ¬ b < 24 := by simpa using hnot
      have h0 : PhB.wPlaneWt o.ry o.c0 o.c1 b = 0 := by
        unfold PhB.wPlaneWt; split_ifs <;> first | omega | rfl
      split_ifs
      · rw [h0, frobFE2_mul, frobFE2_invFrobFE2, mul_zero]
      · rfl
  rw [halpha, dot7, dot7, frobFE2_sumR, ← sumR_mul_left]
  refine sumR_congr' _ _ 128 fun j _ => ?_
  unfold wFrobWtBF
  rw [frobFE2_mul, frobFE2_mul, frobFE2_eqPtF, frobFE2_getD]
  have hwMap : (List.ofFn (fun i : Fin 14 => invFrobFE2 k (o.ry.getD i.1 0)) ++ bitsF 127 7).map
      (frobFE2 k) = wPt := by
    simp only [wPt, List.map_append, List.map_ofFn, frobFE2_bitsF]
    congr 1
    refine congrArg List.ofFn (funext fun i => ?_)
    exact frobFE2_invFrobFE2 k _
  have hXMap : (lo ++ cubePtF 7 j ++ hi).map (frobFE2 k) =
      lo.map (frobFE2 k) ++ cubePtF 7 j ++ hi.map (frobFE2 k) := by
    simp [List.map_append, frobFE2_cubePtF]
  rw [hwMap, hXMap, eqPtFB_eq]
  ring

/- Split the 7-bit equality kernel at bit 3. For each of eight possible
   starting offsets, the 17 consecutive coefficients meet three blocks.
   The same 24 low-bit sums serve every one of the 128 rows. -/
private def streamCell (low enc : Array FE2) (i : ℕ) : FE2 :=
  let r := i / 3
  let t := i % 3
  sumU (fun j => m2U (enc.getD j 0) (low.getD ((r + j) % 8) 0))
    (8*t - r) (min 17 (8*(t+1) - r))

private theorem streamCell_eq (low enc : Array FE2) (i : ℕ) :
    streamCell low enc i =
      ∑ j ∈ range 17, if (i/3+j)/8 = i%3 then
        enc.getD j 0 * low.getD ((i/3+j)%8) 0 else 0 := by
  unfold streamCell
  dsimp only
  rw [sumU_range_finset, ← Finset.sum_filter]
  have h : (range 17).filter (fun j => (i/3+j)/8 = i%3) =
      Ico (8*(i%3) - i/3) (min 17 (8*(i%3+1) - i/3)) := by
    ext j
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [h, Finset.sum_Ico_eq_sum_range]
  simp only [fin_m2U_eq]

private def streamDot (cells high : Array GatherFactor) (H : Array FE2) (base : ℕ) : FE2 :=
  let a := 3 * (base % 8)
  let b := base / 8
  let q := b / 16
  let r := b % 16
  if r + 3 ≤ 16 then
    m2B (H.getD q 0) (dotGFArr cells high a r 3)
  else
    let cut := 16 - r
    m2B (H.getD q 0) (dotGFArr cells high a r cut) +
      m2B (H.getD (q + 1) 0) (dotGFArr cells high (a + cut) 0 (3 - cut))

private theorem streamDot_eq (low enc hi H : Array FE2) (base : ℕ) :
    streamDot (prepareGather 24 (streamCell low enc))
      (prepareGather 16 fun i => hi.getD i 0) H base =
    ∑ t ∈ range 3, streamCell low enc (3 * (base % 8) + t) *
      (hi.getD ((base / 8 + t) % 16) 0 * H.getD ((base / 8 + t) / 16) 0) := by
  unfold streamDot
  dsimp only
  set a := 3 * (base % 8)
  set b := base / 8
  set q := b / 16
  set r := b % 16
  split_ifs with h
  · rw [m2B_mul, dotGFArr_eq, sumU_range_finset, Nat.sub_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht' := Finset.mem_range.mp ht
    rw [gf0_eq_defaultGF, Nat.zero_add, prepareGather_getD 24 _ (a+t) (by omega),
      prepareGather_getD 16 _ (r+t) (by omega), multiplyGatherFactors_eq, fin_m2U_eq,
      show (b+t) % 16 = r+t by omega, show (b+t) / 16 = q by omega]
    ring
  · set cut := 16 - r
    have hc : range 3 = range (cut + (3 - cut)) := congrArg range (by omega)
    rw [m2B_mul, m2B_mul, dotGFArr_eq, dotGFArr_eq, sumU_range_finset,
      sumU_range_finset, Nat.sub_zero, Nat.sub_zero, Finset.mul_sum, Finset.mul_sum]
    conv_rhs => rw [hc, Finset.sum_range_add]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun t ht => ?_
      have ht' := Finset.mem_range.mp ht
      rw [gf0_eq_defaultGF, Nat.zero_add, prepareGather_getD 24 _ (a+t) (by omega),
        prepareGather_getD 16 _ (r+t) (by omega), multiplyGatherFactors_eq, fin_m2U_eq,
        show (b+t) % 16 = r+t by omega, show (b+t) / 16 = q by omega]
      ring
    · refine Finset.sum_congr rfl fun t ht => ?_
      have ht' := Finset.mem_range.mp ht
      rw [gf0_eq_defaultGF, Nat.zero_add, Nat.zero_add, prepareGather_getD 24 _ (a+cut+t) (by omega),
        prepareGather_getD 16 _ t (by omega), multiplyGatherFactors_eq, fin_m2U_eq,
        show (b+(cut+t)) % 16 = t by omega, show (b+(cut+t)) / 16 = q+1 by omega,
        Nat.add_assoc a cut t]
      ring

private theorem streamKernel_eq (lo : List FE2) (hlen : lo.length = 7) (base j : ℕ) :
    (eqKernelAFB lo).getD ((base+j) % 128) 0 =
      (eqKernelAFB (lo.take 3)).getD ((base%8+j)%8) 0 *
      (eqKernelAFB (lo.drop 3)).getD ((base/8 + (base%8+j)/8)%16) 0 := by
  have ht : (lo.take 3).length = 3 := by simp [hlen]
  have hd : (lo.drop 3).length = 4 := by simp [hlen]
  rw [eqKernelAFB_getD_lt0 _ _ (by rw [hlen]; exact Nat.mod_lt _ (by decide : 0 < 128)),
    eqKernelAFB_getD_lt0 _ _ (by rw [ht]; exact Nat.mod_lt _ (by decide : 0 < 8)),
    eqKernelAFB_getD_lt0 _ _ (by rw [hd]; exact Nat.mod_lt _ (by decide : 0 < 16))]
  have e := eqAtF_append (lo.take 3) (lo.drop 3) ((base+j)%128)
  rw [List.take_append_drop, ht, eqAtF_mod (lo.take 3), ht, show (2:ℕ)^3 = 8 by rfl] at e
  rw [e, show (base+j)%128%8 = (base%8+j)%8 by omega,
    show (base+j)%128/8 = (base/8+(base%8+j)/8)%16 by omega]

private theorem streamRow_eq (lo : List FE2) (hlen : lo.length = 7)
    (enc H : Array FE2) (base : ℕ) :
    streamDot (prepareGather 24 (streamCell (eqKernelAFB (lo.take 3)) enc))
      (prepareGather 16 fun i => (eqKernelAFB (lo.drop 3)).getD i 0) H base =
    ∑ j ∈ range 17, enc.getD j 0 *
      ((eqKernelAFB lo).getD ((base+j)%128) 0 * H.getD ((base+j)/128) 0) := by
  rw [streamDot_eq]
  have cell (t : ℕ) (ht : t < 3) :
      streamCell (eqKernelAFB (lo.take 3)) enc (3*(base%8)+t) =
        ∑ j ∈ range 17, if (base%8+j)/8 = t then
          enc.getD j 0 * (eqKernelAFB (lo.take 3)).getD ((base%8+j)%8) 0 else 0 := by
    rw [streamCell_eq, show (3*(base%8)+t)/3 = base%8 by omega, show (3*(base%8)+t)%3 = t by omega]
  calc
    _ = ∑ t ∈ range 3, ∑ j ∈ range 17,
        (if (base%8+j)/8 = t then
          enc.getD j 0 * (eqKernelAFB (lo.take 3)).getD ((base%8+j)%8) 0 else 0) *
        ((eqKernelAFB (lo.drop 3)).getD ((base/8+t)%16) 0 * H.getD ((base/8+t)/16) 0) := by
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [cell t (mem_range.mp ht), Finset.sum_mul]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := mem_range.mp hj
      rw [Finset.sum_eq_single_of_mem ((base%8+j)/8) (mem_range.mpr (by omega))
        (by intro t _ ht; rw [ite_eq_right (Ne.symm ht), zero_mul]), ite_eq_left rfl,
        streamKernel_eq lo hlen, show (base+j)/128 = (base/8+(base%8+j)/8)/16 by omega]
      simp only [mul_assoc]

-- Combine adjacent cells with the first bit of the high kernel. The
-- starting parity decides which two of the three cells form a pair.
private def pairedCells (y : FE2) (low enc : Array FE2) : Array (GatherFactor × GatherFactor) :=
  let c := Array.ofFn (n := 24) fun i => streamCell low enc i.val
  Array.ofFn (n := 16) fun i =>
    let a := 3 * (i.val / 2)
    let l := c.getD a 0
    let m := c.getD (a+1) 0
    let r := c.getD (a+2) 0
    if i.val % 2 = 0 then
      (prepareGatherFactor (mleStep y l m), prepareGatherFactor (m2B (1+y) r))
    else
      (prepareGatherFactor (m2B y l), prepareGatherFactor (mleStep y m r))

private def cellDot (pair : GatherFactor × GatherFactor) (top : Array GatherFactor)
    (H : Array FE2) (j : ℕ) : FE2 :=
  let p := multiplyGatherFactors pair.1 (top.getD (j%8) defaultGF)
  let q := multiplyGatherFactors pair.2 (top.getD ((j+1)%8) defaultGF)
  if j%8 < 7 then m2B (H.getD (j/8) 0) (p.add q).fin
  else m2B (H.getD (j/8) 0) p.fin + m2B (H.getD ((j+1)/8) 0) q.fin

private theorem cellDot_eq (l r : FE2) (top H : Array FE2) (j : ℕ) :
    cellDot (prepareGatherFactor l, prepareGatherFactor r)
      (prepareGather 8 fun i => top.getD i 0) H j =
      l * (top.getD (j%8) 0 * H.getD (j/8) 0) +
      r * (top.getD ((j+1)%8) 0 * H.getD ((j+1)/8) 0) := by
  unfold cellDot
  dsimp only
  rw [prepareGather_getD 8 _ _ (by omega), prepareGather_getD 8 _ _ (by omega),
    multiplyGatherFactors_eq, multiplyGatherFactors_eq]
  split
  · rw [m2B_mul, fin_add, fin_m2U_eq, fin_m2U_eq, show (j+1)/8 = j/8 by omega]
    ring
  · rw [m2B_mul, m2B_mul, fin_m2U_eq, fin_m2U_eq]
    ring

private theorem highRead (y : FE2) (ys : List FE2) (hlen : ys.length = 3) (i : ℕ) :
    (eqKernelAFB (y :: ys)).getD (i%16) 0 =
      (if i%2 = 1 then y else 1+y) * (eqKernelAFB ys).getD (i/2%8) 0 := by
  rw [eqKernelAFB_getD_lt0 _ _ (by simp only [List.length_cons, hlen]; omega),
    eqKernelAFB_getD_lt0 _ _ (by rw [hlen]; omega), E2V.eqAtF,
    show i%16%2 = i%2 by omega, show i%16/2 = i/2%8 by omega]

set_option maxHeartbeats 800000 in
private theorem pairedCells_eq (y : FE2) (ys : List FE2) (hlen : ys.length = 3)
    (low enc H : Array FE2) (base : ℕ) :
    cellDot ((pairedCells y low enc).getD (2*(base%8) + base/8%2) (defaultGF, defaultGF))
      (prepareGather 8 fun i => (eqKernelAFB ys).getD i 0) H (base/8/2) =
    streamDot (prepareGather 24 (streamCell low enc))
      (prepareGather 16 fun i => (eqKernelAFB (y::ys)).getD i 0) H base := by
  rw [streamDot_eq, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  unfold pairedCells
  dsimp only
  rw [getD_ofFn _ _ _ _ (by omega)]
  dsimp only
  rw [show (2*(base%8)+(base/8)%2)/2 = base%8 by omega,
    show (2*(base%8)+(base/8)%2)%2 = (base/8)%2 by omega]
  simp only [getD_ofFn 24 (fun i => streamCell low enc i.val) 0 _ (show 3*(base%8) < 24 by omega),
    getD_ofFn 24 (fun i => streamCell low enc i.val) 0 _ (show 3*(base%8)+1 < 24 by omega),
    getD_ofFn 24 (fun i => streamCell low enc i.val) 0 _ (show 3*(base%8)+2 < 24 by omega), Nat.add_zero,
    highRead y ys hlen, show (base/8)/16 = (base/8)/2/8 by omega, show ((base/8)+2)/2 = (base/8)/2+1 by omega,
    show ((base/8)+2)/16 = ((base/8)/2+1)/8 by omega, show ((base/8)+2)%2 = (base/8)%2 by omega]
  by_cases hb : (base/8)%2 = 0
  · rw [ite_eq_left hb, cellDot_eq, mleStep, m2B_mul, m2B_mul,
      show ((base/8)+1)/2 = (base/8)/2 by omega, show ((base/8)+1)/16 = (base/8)/2/8 by omega]
    simp only [hb, show ((base/8)+1)%2 = 1 by omega, ↓reduceIte, Nat.zero_ne_one]
    ring
  · rw [ite_eq_right hb, cellDot_eq, mleStep, m2B_mul, m2B_mul,
      show ((base/8)+1)/2 = (base/8)/2+1 by omega, show ((base/8)+1)/16 = ((base/8)/2+1)/8 by omega]
    simp only [show (base/8)%2 = 1 by omega, show ((base/8)+1)%2 = 0 by omega, ↓reduceIte, Nat.zero_ne_one]
    ring

private def streamRows (rLo7 hA hB hC : Array FE2) (lo : List FE2) (enc : Array FE2) : FE2 :=
  let high := lo.drop 3
  let cells := pairedCells (high.headD 0) (eqKernelAFB (lo.take 3)) enc
  let hi := eqKernelAFB high.tail
  let top := prepareGather 8 fun i => hi.getD i 0
  dotLazy 128 fun xl =>
    let H := if xl < 11 then hC else if xl < 54 then hB else hA
    let base := 17 * xl
    let pair := cells.getD (2*(base%8) + base/8%2) (defaultGF, defaultGF)
    m2U (rLo7.getD xl 0) (cellDot pair top H (base/8/2))

private theorem streamRows_eq (rLo7 hA hB hC : Array FE2) (lo : List FE2)
    (enc : Array FE2) (hlen : lo.length = 7) :
    streamRows rLo7 hA hB hC lo enc =
      spBotStreamsGo rLo7 (prepareGather 128 fun a => rLo7.getD a 0)
        (prepareGather 18 fun q => hA.getD q 0) (prepareGather 18 fun q => hB.getD q 0)
        (prepareGather 18 fun q => hC.getD q 0) hA hB hC
        (prepareGather 128 fun a => (eqKernelAFB lo).getD a 0)
        (prepareGather 17 fun l => enc.getD l 0) 0 0 := by
  have h := spBotStreamsGo_eq rLo7 hA hB hC (eqKernelAFB lo) enc 128 0 0 rfl (by decide)
  simp only [zero_add, Nat.sub_zero] at h
  unfold streamRows
  simp only [dotLazy_eq, fin_m2U]
  rw [h, sumRangeFE2_eq]
  refine Finset.sum_congr rfl fun xl _ => ?_
  rw [m2B_mul, ← streamRow_eq lo hlen]
  have hhigh : (lo.drop 3).length = 4 := by simp [hlen]
  generalize lo.drop 3 = high at *
  cases high with
  | nil => simp at hhigh
  | cons y ys =>
    simp only [List.length_cons] at hhigh
    dsimp only [List.headD, List.tail]
    rw [pairedCells_eq y ys (by omega)]

-- Read the two halves directly when preparing the gather factors.
@[inline] private def extendedRead (s w : Array FE2) (c : ℕ) : FE2 :=
  if c < 128 then s.getD c 0 + w.getD c 0
  else if c < 256 then w.getD (c-128) 0 else 0

private theorem extendedRead_eq (s w : Array FE2) (c : ℕ) :
    extendedRead s w c = (Array.ofFn (n := 256) fun i =>
      if i.val < 128 then s.getD i.val 0 + w.getD i.val 0 else w.getD (i.val - 128) 0).getD c 0 := by
  unfold extendedRead
  by_cases hc : c < 256
  · rw [getD_ofFn _ _ _ _ hc, if_pos hc]
  · rw [if_neg (show ¬c < 128 by omega), if_neg hc, Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_none (by simp; omega)]
    rfl

private def spBotStreamsSplit (m0 r12b0 r12b1 : FE2) (rLo7 rHi4 : Array FE2)
    (lo : List FE2) (enc : Array FE2) (sKA : Array FE2) (hiK : List FE2) : FE2 :=
  let hi0 := hiK.headD 0
  let hi0P := prepareField hi0
  let hi0S := Array.ofFn (n := 128) fun c => m2Prepared hi0P (sKA.getD c.1 0)
  let cS1 := m2B (m2B m0 r12b0) (eqPtFB (bitsF 30 5) hiK.tail)
  let cS0 := m2B (m2B m0 r12b1) (eqPtFB (bitsF 29 5) hiK.tail)
  let cS1S0 := cS1 + cS0
  let wHiP := prepareGather 12 fun xh =>
    m2B (if xh < 9 then cS1S0 else cS1) (rHi4.getD xh 0)
  let sFullP := prepareGather 222 fun c => extendedRead sKA hi0S c
  let hA := Array.ofFn (n := 18) fun q =>
    sumU (fun xh => multiplyGatherFactors (wHiP.getD xh defaultGF) (sFullP.getD (17 * xh + q.1) defaultGF)) 0 12
  let c12 := m2B cS1 (rHi4.getD 12 0)
  let c9 := m2B cS0 (rHi4.getD 9 0)
  let hB := Array.ofFn (n := 18) fun q => hA.getD q.1 0 + m2B c12 (extendedRead sKA hi0S (204 + q.1))
  let hC := Array.ofFn (n := 18) fun q => hB.getD q.1 0 + m2B c9 (extendedRead sKA hi0S (153 + q.1))
  streamRows rLo7 hA hB hC lo enc

private theorem spBotStreamsSplit_eq (m0 r12b0 r12b1 : FE2) (rLo7 rHi4 : Array FE2)
    (lo : List FE2) (enc sKA : Array FE2) (hiK : List FE2) (hlen : lo.length = 7) :
    spBotStreamsSplit m0 r12b0 r12b1 rLo7 rHi4 lo enc sKA hiK =
      spBotStreams m0 r12b0 r12b1 rLo7 rHi4 (prepareGather 128 fun a => rLo7.getD a 0)
        (prepareGather 128 fun a => (eqKernelAFB lo).getD a 0)
        (prepareGather 17 fun l => enc.getD l 0) sKA hiK := by
  unfold spBotStreamsSplit spBotStreams
  simp only [extendedRead_eq]
  exact streamRows_eq _ _ _ _ _ _ hlen

-- Each projection uses the same sponge weights. Prepare the 32 columns
-- for a recurring first coordinate, once for each distinct coordinate.
private def sigColumn (a : FE2) (k : ℕ) : Array GatherFactor :=
  let sig := (sigArr0 a).map (frobFE2 k)
  prepareGather 64 fun z => sig.getD z 0

private def encWeights (sp : VBMulti.SpPairBF) :=
  prepareGather 1600 fun i => sp.sp1.weights.getD i 0

structure EncPlan (sp : VBMulti.SpPairBF) where
  read : FE2 → ℕ → Array GatherFactor → Array FE2
  correct : ∀ a k, read a k (sigColumn a k) =
    mkEncArrGo (encWeights sp) (sigColumn a k) 0 (Array.mkEmpty 25)

private def directPlan (sp : VBMulti.SpPairBF) : EncPlan sp :=
  let w := encWeights sp
  ⟨fun _ _ sig => mkEncArrGo w sig 0 (Array.mkEmpty 25), fun _ _ => rfl⟩

structure EncColumns (a : FE2) where
  cols : Array (Array GatherFactor)
  spec : ∀ i : Fin 32, cols.getD i.val #[] = sigColumn a i.val

def makeColumns (a : FE2) : EncColumns a :=
  ⟨Array.ofFn fun i : Fin 32 => sigColumn a i.val, by
    intro i
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem, i.isLt]⟩

private def encTable (w : Array GatherFactor) {a : FE2} (u : EncColumns a) : Array (Array FE2) :=
  Array.ofFn fun i : Fin 32 => mkEncArrGo w (u.cols.getD i.val #[]) 0 (Array.mkEmpty 25)

@[noinline] def packedPlan (sp : VBMulti.SpPairBF) {a b : FE2} (u : EncColumns a) (v : EncColumns b) : EncPlan sp :=
  let w := encWeights sp
  let left := encTable w u
  let right := encTable w v
  ⟨fun x k sig =>
    if h : k < 32 then
      if x = a then left.getD k #[]
      else if x = b then right.getD k #[]
      else mkEncArrGo w sig 0 (Array.mkEmpty 25)
    else mkEncArrGo w sig 0 (Array.mkEmpty 25), by
    intro x k
    by_cases h : k < 32
    · simp only [dite_eq_left h]
      split
      · subst x
        have hu : u.cols[k]?.getD #[] = sigColumn a k := by simpa only [Array.getD_eq_getD_getElem?] using u.spec ⟨k,h⟩
        simp [hu, left, encTable, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem, h, w]
      · split
        · subst x
          have hv : v.cols[k]?.getD #[] = sigColumn b k := by simpa only [Array.getD_eq_getD_getElem?] using v.spec ⟨k,h⟩
          simp [hv, right, encTable, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem, h, w]
        · rfl
    · simp [h, w]⟩

private def spBotHiCached (ptLo7 : List FE2) (eqXHi eqSeg : Array FE2)
    (loK : List FE2) (hiTabK sKA encArr : Array FE2) : FE2 :=
  let eLo7 := eqPtFB ptLo7 loK.tail
  let sFold := Array.ofFn (n := 4) fun s2 =>
    dotLazy 29 fun u => m2U (eqXHi.getD u 0) (sKA.getD (32 * s2.1 + u) 0)
  let es := Array.ofFn (n := 20) fun i =>
    m2B (eqSeg.getD (i.val / 4 + 1) 0) (sFold.getD (i.val % 4) 0)
  m2B eLo7 (dotLazy 25 fun l =>
    let mVal := dotLazy 5 fun m =>
      let o := 25 * m + l
      m2U (es.getD (4 * m + o % 4) 0) (hiTabK.getD (o / 4) 0)
    m2U mVal (encArr.getD l 0))

set_option maxHeartbeats 600000 in
private theorem spBotHiCached_eq (ptLo7 : List FE2) (eqXHi eqSeg : Array FE2)
    (loK : List FE2) (hiTabK sKA encArr : Array FE2) :
    spBotHiCached ptLo7 eqXHi eqSeg loK hiTabK sKA encArr =
    spBotHi5 ptLo7 eqXHi eqSeg loK hiTabK sKA encArr := by
  unfold spBotHiCached spBotHi5
  simp only [dotLazy_eq, fin_m2U, sumRangeFE2_eq, m2B_mul]
  refine congrArg (fun z : FE2 => _ * z) ?_
  apply Finset.sum_congr rfl
  intro l hl
  refine congrArg (fun z : FE2 => z * _) ?_
  apply Finset.sum_congr rfl
  intro m hm
  have hm' := Finset.mem_range.mp hm
  have hidx : 4*m + (25*m+l)%4 < 20 := by omega
  rw [getD_ofFn 20 _ 0 _ hidx]
  simp only [show (4*m + (25*m+l)%4) / 4 = m by omega,
    show (4*m + (25*m+l)%4) % 4 = (25*m+l)%4 by omega, m2B_mul]
  exact mul_right_comm _ _ _ |>.trans (mul_assoc _ _ _)

-- Partition the shifted dot product at the four correction boundaries.
private theorem shiftAppend (A B : Array GatherFactor) (n m : ℕ) :
    dotGFArr A B 1 0 n + dotGFArr A B (1+n) n m = dotGFArr A B 1 0 (n+m) := by
  simp only [dotGFArr_eq, sumU_range_finset, Nat.sub_zero, Nat.zero_add, Finset.sum_range_add,
    Nat.add_assoc]

private theorem yInterval (f : ℕ → FE2) (s : Array FE2) (base start n : ℕ)
    (hf : start+n ≤ 25) (hs : base+start+n ≤ 128) :
    dotGFArr (prepareGather 25 f) (prepareGather 128 fun i => s.getD i 0) start (base+start) n =
      dotLazy n fun u => m2U (f (start+u)) (s.getD (base+start+u) 0) := by
  unfold dotLazy
  rw [dotGFArr_eq, sumU_range_finset, sumU_range_finset]
  simp only [Nat.sub_zero, Nat.zero_add, gf0_eq_defaultGF]
  refine Finset.sum_congr rfl fun u hu => ?_
  have h := Finset.mem_range.mp hu
  rw [prepareGather_getD 25 _ _ (by omega), prepareGather_getD 128 _ _ (by omega),
      multiplyGatherFactors_eq]

private def ySlices (f : ℕ → FE2) (s : Array FE2) (sp : Array GatherFactor)
    (u12 u15 u25 u28 : FE2) :=
  let fp := prepareGather 25 f
  Array.ofFn (n := 4) fun i =>
    let base := 32*i.val
    dotGFArr fp sp 0 base 12 +
    m2B u12 (s.getD (base+12) 0) +
    m2B u15 (s.getD (base+15) 0) +
    dotGFArr fp sp 16 (base+16) 9 +
    m2B u25 (s.getD (base+25) 0) +
    m2B u28 (s.getD (base+28) 0)

private theorem ySlices_eq (f : ℕ → FE2) (s : Array FE2) (u12 u15 u25 u28 : FE2) :
    ySlices f s (prepareGather 128 fun i => s.getD i 0) u12 u15 u25 u28 =
    Array.ofFn (n := 4) (fun i =>
      let base := 32*i.val
      (dotLazy 12 fun u => m2U (f u) (s.getD (base+u) 0)) +
      m2B u12 (s.getD (base+12) 0) +
      m2B u15 (s.getD (base+15) 0) +
      (dotLazy 9 fun d => m2U (f (16+d)) (s.getD (base+16+d) 0)) +
      m2B u25 (s.getD (base+25) 0) +
      m2B u28 (s.getD (base+28) 0)) := by
  unfold ySlices
  dsimp only
  apply congrArg (Array.ofFn (n := 4) (α := FE2))
  funext i
  have hi := i.isLt
  have h := yInterval f s (32*i.val) 0 12 (by decide) (by omega)
  simp only [Nat.add_zero, Nat.zero_add] at h
  rw [h, yInterval f s (32*i.val) 16 9 (by decide) (by omega)]

private def spBotYShared (m0 : FE2) (rLo7P : Array GatherFactor) (rHi5 : Array FE2)
    (eqLo7P : Array GatherFactor) (hiTabK sKA encArr : Array FE2) (sp : Array GatherFactor) : FE2 :=
  let s10 := dotGFArr rLo7P eqLo7P 1 0 10
  let s53 := s10 + dotGFArr rLo7P eqLo7P 11 10 43
  let s75 := dotGFArr rLo7P eqLo7P 76 75 31
  let shLo127 := s53 + dotGFArr rLo7P eqLo7P 54 53 22 + s75 +
    dotGFArr rLo7P eqLo7P 107 106 21
  let wrapLo := (multiplyGatherFactors (rLo7P.getD 0 defaultGF) (eqLo7P.getD 127 defaultGF)).fin
  let evalY := fun u => m2B (rHi5.getD u 0) shLo127 + m2B (rHi5.getD (u + 1) 0) wrapLo
  let tabY := yTable evalY
  let uVal := yRead tabY evalY
  let u12 := m2B (rHi5.getD 12 0) s53
  let u15 := m2B (rHi5.getD 15 0) s75
  let u25 := m2B (rHi5.getD 25 0) s10
  let u28 := m2B (rHi5.getD 28 0) s75
  let yFold := ySlices uVal sKA sp u12 u15 u25 u28
  m2B m0 (dotLazy 25 fun l =>
    let o := 125 + l
    m2U (m2B (hiTabK.getD (o / 4) 0) (yFold.getD (o % 4) 0)) (encArr.getD l 0))

private theorem spBotYShared_eq (m0 : FE2) (A : Array GatherFactor) (rHi5 : Array FE2)
    (B : Array GatherFactor) (hiTabK sKA encArr : Array FE2) :
    spBotYShared m0 A rHi5 B hiTabK sKA encArr (prepareGather 128 fun i => sKA.getD i 0) = spBotYCont m0 A rHi5 B hiTabK sKA encArr := by
  have h53 : dotGFArr A B 1 0 10 + dotGFArr A B 11 10 43 =
      dotGFArr A B 1 0 53 := shiftAppend A B 10 43
  have h75 : dotGFArr A B 1 0 53 + dotGFArr A B 54 53 22 =
      dotGFArr A B 1 0 75 := shiftAppend A B 53 22
  have h106 : dotGFArr A B 1 0 75 + dotGFArr A B 76 75 31 =
      dotGFArr A B 1 0 106 := shiftAppend A B 75 31
  have h127 : dotGFArr A B 1 0 106 + dotGFArr A B 107 106 21 =
      dotGFArr A B 1 0 127 := shiftAppend A B 106 21
  unfold spBotYShared spBotYCont
  dsimp only
  rw [ySlices_eq, h53, h75, h106, h127]

-- Only row 7 straddles the boundary between the two 128-element halves.
-- Absorb the extra coordinate into the 13 row weights, leaving the
-- original 128 prepared column values available for all three sums.
private def streamWeights (h : FE2) (w : ℕ → FE2) : Array GatherFactor :=
  prepareGather 13 fun i =>
    if i < 8 then m2B (w i) (1+h) else m2B (w (i-1)) h

private def streamHead (h : FE2) (w : ℕ → FE2) (sp : Array GatherFactor) : Array FE2 :=
  let wp := streamWeights h w
  Array.ofFn (n := 18) fun q => sumU (fun x =>
    let z := 17*x + q.val
    if z < 128 then multiplyGatherFactors (wp.getD x defaultGF) (sp.getD z defaultGF)
    else multiplyGatherFactors (wp.getD (x+1) defaultGF) (sp.getD (z-128) defaultGF)) 0 12

private def streamTail (h c : FE2) (s prev : Array FE2) (base : ℕ) : Array FE2 :=
  let k := m2B c h
  Array.ofFn (n := 18) fun q => prev.getD q.val 0 + m2B k (s.getD (base+q.val-128) 0)

private def extendedWeights (h : FE2) (s : Array FE2) : Array FE2 :=
  Array.ofFn (n := 128) fun i => m2Prepared (prepareField h) (s.getD i.val 0)

private theorem extendedWeight_lo (h : FE2) (s : Array FE2) (i : ℕ) (hi : i < 128) :
    extendedRead s (extendedWeights h s) i = (1+h) * s.getD i 0 := by
  rw [extendedRead, ite_eq_left hi, extendedWeights, getD_ofFn _ _ _ _ hi,
    m2Prepared_eq, m2B_mul, add_mul, one_mul]

private theorem extendedWeight_hi (h : FE2) (s : Array FE2) (i : ℕ) (hi : 128 ≤ i) (hlt : i < 256) :
    extendedRead s (extendedWeights h s) i = h * s.getD (i-128) 0 := by
  rw [extendedRead, ite_eq_right (by omega), ite_eq_left hlt, extendedWeights,
    getD_ofFn _ _ _ _ (by omega), m2Prepared_eq, m2B_mul]

private theorem streamHead_eq (h : FE2) (w : ℕ → FE2) (s : Array FE2) :
    streamHead h w (prepareGather 128 fun i => s.getD i 0) =
    (let wp := prepareGather 12 w
     let sp := prepareGather 222 fun c => extendedRead s (extendedWeights h s) c
     Array.ofFn (n := 18) fun q => sumU (fun x =>
       multiplyGatherFactors (wp.getD x defaultGF) (sp.getD (17*x + q.val) defaultGF)) 0 12) := by
  unfold streamHead streamWeights
  dsimp only
  apply congrArg (Array.ofFn (n := 18) (α := FE2))
  funext q
  rw [sumU_range_finset, sumU_range_finset]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' : x < 12 := Finset.mem_range.mp hx
  have hq := q.isLt
  simp only [Nat.zero_add]
  rw [prepareGather_getD 12 _ x hx', prepareGather_getD 222 _ _ (by omega),
    multiplyGatherFactors_eq, fin_m2U_eq]
  by_cases hz : 17*x + q.val < 128
  · rw [ite_eq_left hz, prepareGather_getD 13 _ _ (by omega), ite_eq_left (by omega),
      prepareGather_getD 128 _ _ hz, multiplyGatherFactors_eq, fin_m2U_eq,
      m2B_mul, extendedWeight_lo h s _ hz, mul_assoc]
  · rw [ite_eq_right hz, prepareGather_getD 13 _ _ (by omega), ite_eq_right (by omega),
      Nat.add_sub_cancel, prepareGather_getD 128 _ _ (by omega), multiplyGatherFactors_eq,
      fin_m2U_eq, m2B_mul, extendedWeight_hi h s _ (by omega) (by omega), mul_assoc]

private theorem streamTail_eq (h c : FE2) (s prev : Array FE2) (base : ℕ)
    (h1 : 128 ≤ base) (h2 : base ≤ 238) :
    streamTail h c s prev base =
    Array.ofFn (n := 18) fun q => prev.getD q.val 0 +
      m2B c (extendedRead s (extendedWeights h s) (base+q.val)) := by
  unfold streamTail
  dsimp only
  apply congrArg (Array.ofFn (n := 18) (α := FE2))
  funext q
  have hq := q.isLt
  rw [extendedWeight_hi h s _ (by omega) (by omega), m2B_mul, m2B_mul, m2B_mul, mul_assoc]

-- Write the row number as 16*q + r. The two cells of row r use
-- positions 17*q + r and 17*q + r + 1. Combine the two contributions
-- at each shared position before multiplying by its high kernel.
private def unpackCell (a : GatherFactor) : FE2 := ⟨⟨a.re⟩, ⟨a.im⟩⟩

private def cellAt (cells : Array (GatherFactor × GatherFactor)) (r : ℕ) :=
  cells.getD (2*(r%8)+r/8) (defaultGF,defaultGF)

private def scaleCells (x : Array FE2) (cells : Array (GatherFactor × GatherFactor)) :=
  Array.ofFn (n := 16) fun i =>
    let pair := cellAt cells i.val
    let a := x.getD i.val 0
    (m2B a (unpackCell pair.1), m2B a (unpackCell pair.2))

private def rowWeights (a b c : Array FE2) (i : ℕ) :=
  if i < 11 then c else if i < 54 then b else a

private def mergeCell (a b c : Array FE2) (i j : ℕ) (l r : FE2) : FE2 :=
  let v := (rowWeights a b c i).getD (j/8) 0
  if i = 11 ∨ i = 54 then
    m2B l v + m2B r ((rowWeights a b c (i-1)).getD (j/8) 0)
  else m2B (l+r) v

private theorem mergeCell_eq (a b c : Array FE2) (i j : ℕ) (l r : FE2) :
    mergeCell a b c i j l r =
      l * (rowWeights a b c i).getD (j/8) 0 +
      r * (rowWeights a b c (i-1)).getD (j/8) 0 := by
  unfold mergeCell
  dsimp only
  split
  · rw [m2B_mul, m2B_mul]
  · have hh : rowWeights a b c (i-1) = rowWeights a b c i := by
      unfold rowWeights
      split_ifs <;> first | rfl | omega
    rw [m2B_mul, hh, add_mul]

private def mergedBand (v : Array (FE2 × FE2)) (top a b c : Array FE2) (q : ℕ) :=
  dotLazy 17 fun t =>
    let j := 17*q+t
    let l := if t < 16 then (v.getD t (0,0)).1 else 0
    let r := if t = 0 then 0 else (v.getD (t-1) (0,0)).2
    m2U (top.getD (j%8) 0) (mergeCell a b c (16*q+t) j l r)

private def bandWeight (top a b c : Array FE2) (q i j : ℕ) :=
  top.getD (j%8) 0 * (rowWeights a b c (16*q+i)).getD (j/8) 0

private theorem mergedBand_eq (v : Array (FE2 × FE2)) (top a b c : Array FE2) (q : ℕ) :
    mergedBand v top a b c q =
      ∑ i ∈ range 16, ((v.getD i (0,0)).1 * bandWeight top a b c q i (17*q+i) +
        (v.getD i (0,0)).2 * bandWeight top a b c q i (17*q+i+1)) := by
  unfold mergedBand
  simp only [dotLazy_eq, sumRangeFE2_eq, fin_m2U_eq, mergeCell_eq, mul_add, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [Finset.sum_range_succ]
    simp only [lt_self_iff_false, ↓reduceIte, zero_mul, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [ite_eq_left (Finset.mem_range.mp hi), bandWeight]
    ring
  · rw [Finset.sum_range_succ']
    simp only [↓reduceIte, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel,
      Nat.succ_ne_zero, Nat.add_succ, Nat.succ_sub_one]
    refine Finset.sum_congr rfl fun i hi => ?_
    unfold bandWeight
    ring

-- Within an eight-column block all cells have the same high weight.
-- Rows 0 and 3 also cross a stream boundary and use the general sum.
private def bandCoeff (v : Array (FE2 × FE2)) (t : ℕ) :=
  (if t < 16 then (v.getD t (0,0)).1 else 0) +
  (if t = 0 then 0 else (v.getD (t-1) (0,0)).2)

private def bandSlice (vp tp : Array GatherFactor) (h : Array FE2) (q start n : ℕ) :=
  let j := 17*q+start
  m2B (h.getD (j/8) 0) (dotGFArr vp tp start (j%8) n)

private theorem bandSlice_eq (v : Array (FE2 × FE2)) (top h : Array FE2) (q start n : ℕ)
    (ht : start+n ≤ 17) (hw : (17*q+start)%8+n ≤ 8) :
    bandSlice (prepareGather 17 (bandCoeff v)) (prepareGather 8 fun i => top.getD i 0) h q start n =
      ∑ i ∈ range n, top.getD ((17*q+(start+i))%8) 0 *
        (bandCoeff v (start+i) * h.getD ((17*q+(start+i))/8) 0) := by
  unfold bandSlice
  dsimp only
  rw [m2B_mul, dotGFArr_eq, sumU_range_finset, Nat.sub_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  rw [Nat.zero_add, gf0_eq_defaultGF, prepareGather_getD 17 _ _ (by omega),
    prepareGather_getD 8 _ _ (by omega), multiplyGatherFactors_eq, fin_m2U_eq,
    show (17*q+(start+i))%8 = (17*q+start)%8+i by omega,
    show (17*q+(start+i))/8 = (17*q+start)/8 by omega]
  ring

private def slicedBand (v : Array (FE2 × FE2)) (top a b c : Array FE2)
    (vp tp : Array GatherFactor) (q : ℕ) :=
  if q = 0 ∨ q = 3 then mergedBand v top a b c q
  else
    let h := if q < 3 then b else a
    bandSlice vp tp h q 0 (8-q) +
      (bandSlice vp tp h q (8-q) 8 + bandSlice vp tp h q (8-q+8) (q+1))

private theorem slicedBand_eq (v : Array (FE2 × FE2)) (top a b c : Array FE2)
    (q : ℕ) (hq : q < 8) :
    slicedBand v top a b c (prepareGather 17 (bandCoeff v))
      (prepareGather 8 fun i => top.getD i 0) q = mergedBand v top a b c q := by
  unfold slicedBand
  split
  · rfl
  · rename_i hq'
    dsimp only
    have h0 : (17*q+0)%8 = q := by omega
    have h1 : (17*q+(8-q))%8 = 0 := by omega
    have h2 : (17*q+(8-q+8))%8 = 0 := by omega
    rw [bandSlice_eq _ _ _ _ _ _ (by omega) (by omega),
      bandSlice_eq _ _ _ _ _ _ (by omega) (by omega),
      bandSlice_eq _ _ _ _ _ _ (by omega) (by omega)]
    unfold mergedBand
    rw [dotLazy_eq, sumRangeFE2_eq]
    have split17 (f : ℕ → FE2) :
        ∑ t ∈ range 17, f t =
          (∑ i ∈ range (8-q), f i) +
          ((∑ i ∈ range 8, f (8-q+i)) + ∑ i ∈ range (q+1), f (8-q+(8+i))) := by
      rw [show (17 : ℕ) = (8-q)+(8+(q+1)) by omega, Finset.sum_range_add,
        Finset.sum_range_add (fun i => f (8-q+i)) 8 (q+1)]
    conv_rhs => rw [split17]
    have aux (t : ℕ) (ht : t < 17) (l r : FE2) :
        mergeCell a b c (16*q+t) (17*q+t) l r =
        (l+r) * (if q < 3 then b else a).getD ((17*q+t)/8) 0 := by
      unfold mergeCell rowWeights
      dsimp only
      rw [ite_eq_right (by omega), m2B_mul]
      split_ifs <;> first | rfl | omega
    refine congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) ?_ ?_) <;>
      refine Finset.sum_congr rfl fun i hi => ?_ <;>
      have hi' := Finset.mem_range.mp hi <;>
      rw [fin_m2U_eq, aux _ (by omega)] <;>
      simp only [bandCoeff, Nat.zero_add, Nat.add_assoc]

-- Duplicate the eight low weights across three consecutive periods.
-- Each diagonal interval can then use the contiguous dot kernel.
private def streamAtoms (low enc : Array FE2) :=
  let xp := prepareGather 17 fun j => enc.getD j 0
  let yp := prepareGather 24 fun j => low.getD (j%8) 0
  Array.ofFn (n := 24) fun i =>
    let r := i.val / 3
    let t := i.val % 3
    let start := 8*t - r
    let stop := min 17 (8*(t+1) - r)
    dotGFArr xp yp start (r+start) (stop-start)

private theorem streamAtoms_eq (low enc : Array FE2) :
    streamAtoms low enc = Array.ofFn (n := 24) (fun i => streamCell low enc i.val) := by
  unfold streamAtoms streamCell
  dsimp only
  apply congrArg (Array.ofFn (n := 24) (α := FE2))
  funext i
  rw [dotGFArr_eq, sumU_range_finset, sumU_range_finset]
  simp only [Nat.sub_zero, Nat.zero_add, gf0_eq_defaultGF]
  refine Finset.sum_congr rfl fun u hu => ?_
  have h := Finset.mem_range.mp hu
  have hi := i.isLt
  rw [prepareGather_getD 17 _ _ (by omega), prepareGather_getD 24 _ _ (by omega),
      multiplyGatherFactors_eq, Nat.add_assoc (i.val/3)]

-- Form the weighted pair directly, without allocating an intermediate
-- array of prepared products and then reading back their field words.
private def weightedCells (x : Array FE2) (y : FE2) (low enc : Array FE2) :=
  let c := streamAtoms low enc
  Array.ofFn (n := 16) fun i =>
    let a := 3 * (i.val % 8)
    let w := x.getD i.val 0
    let l := c.getD a 0
    let m := c.getD (a+1) 0
    let r := c.getD (a+2) 0
    if i.val < 8 then
      (m2B w (mleStep y l m), m2B w (m2B (1+y) r))
    else
      (m2B w (m2B y l), m2B w (mleStep y m r))

private theorem weightedCells_eq (x : Array FE2) (y : FE2) (low enc : Array FE2) :
    weightedCells x y low enc = scaleCells x (pairedCells y low enc) := by
  unfold weightedCells scaleCells
  rw [streamAtoms_eq]
  dsimp only
  apply congrArg (Array.ofFn (n := 16) (α := FE2 × FE2))
  funext i
  have hi := i.isLt
  unfold cellAt pairedCells
  dsimp only
  rw [getD_ofFn 16 _ _ _ (by omega)]
  dsimp only
  rw [show (2*(i.val%8)+i.val/8)/2 = i.val%8 by omega]
  split
  · rw [ite_eq_left (by omega)]
    rfl
  · rw [ite_eq_right (by omega)]
    rfl

private def mergedRows (r12 : List FE2) (a b c : Array FE2) (lo : List FE2) (enc : Array FE2) : FE2 :=
  let high := lo.drop 3
  let top := eqKernelAFB high.tail
  let v := weightedCells (eqKernelAFB (r12.take 4)) (high.headD 0) (eqKernelAFB (lo.take 3)) enc
  let y := eqKernelAFB ((r12.take 7).drop 4)
  let vp := prepareGather 17 (bandCoeff v)
  let tp := prepareGather 8 fun i => top.getD i 0
  dotLazy 8 fun q => m2U (y.getD q 0) (slicedBand v top a b c vp tp q)

private theorem rowFactor (r12 : List FE2) (hr : r12.length = 12)
    (q i : ℕ) (hq : q < 8) (hi : i < 16) :
    (eqKernelAFB (r12.take 7)).getD (16*q+i) 0 =
      (eqKernelAFB (r12.take 4)).getD i 0 * (eqKernelAFB ((r12.take 7).drop 4)).getD q 0 := by
  have h7 : (r12.take 7).length = 7 := by simp [hr]
  have h4 : (r12.take 4).length = 4 := by simp [hr]
  have h3 : ((r12.take 7).drop 4).length = 3 := by simp [h7]
  rw [eqKernelAFB_getD_lt0 _ _ (by rw [h7]; omega), eqKernelAFB_getD_lt0 _ _ (by rw [h4]; omega),
    eqKernelAFB_getD_lt0 _ _ (by rw [h3]; omega)]
  have he := eqAtF_append ((r12.take 7).take 4) ((r12.take 7).drop 4) (16*q+i)
  rw [List.take_append_drop, List.take_take, show min 4 7 = 4 by decide, h4,
    eqAtF_mod (r12.take 4), h4, show (16*q+i)%2^4 = i by omega,
    show (16*q+i)/2^4 = q by omega] at he
  exact he

private theorem cellAt_eq (y : FE2) (low enc top H : Array FE2) (i j : ℕ) (hi : i < 16) :
    let pair := cellAt (pairedCells y low enc) i
    cellDot pair (prepareGather 8 fun k => top.getD k 0) H j =
      unpackCell pair.1 * (top.getD (j%8) 0 * H.getD (j/8) 0) +
      unpackCell pair.2 * (top.getD ((j+1)%8) 0 * H.getD ((j+1)/8) 0) := by
  dsimp only [cellAt, pairedCells]
  rw [getD_ofFn _ _ _ _ (by omega)]
  split <;> exact cellDot_eq _ _ _ _ _

set_option maxHeartbeats 800000 in
private theorem mergedRows_eq (r12 : List FE2) (hr : r12.length = 12)
    (a b c : Array FE2) (lo : List FE2) (enc : Array FE2) :
    mergedRows r12 a b c lo enc = streamRows (eqKernelAFB (r12.take 7)) a b c lo enc := by
  unfold mergedRows streamRows
  simp only [weightedCells_eq]
  simp only [dotLazy_eq, sumRangeFE2_eq, fin_m2U_eq]
  conv_rhs => rw [show (128 : ℕ) = 8*16 by rfl, sum_range_mulK 8 16]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [slicedBand_eq _ _ _ _ _ _ (Finset.mem_range.mp hq), mergedBand_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  have hb : 17*(16*q+i)/8 = 2*(17*q+i)+i/8 := by
    rw [show 17*(16*q+i) = i + 8*(2*(17*q+i)) by ring, Nat.add_mul_div_left _ _ (by decide : 0 < 8), add_comm]
  rw [rowFactor r12 hr q i (Finset.mem_range.mp hq) hi',
    show 2*(17*(16*q+i)%8) + 17*(16*q+i)/8%2 = 2*(i%8)+i/8 by rw [hb]; omega,
    show 17*(16*q+i)/8/2 = 17*q+i by rw [hb]; omega]
  unfold scaleCells
  rw [getD_ofFn _ _ _ _ hi']
  simp only [bandWeight, rowWeights, m2B_mul]
  rw [show ∀ z l e, (pairedCells z l e).getD (2*(i%8)+i/8) (defaultGF,defaultGF) =
    cellAt (pairedCells z l e) i from fun _ _ _ => rfl, cellAt_eq _ _ _ _ _ i _ hi']
  ring

private def weightedStreams (r12 : List FE2) (m0 r12b0 r12b1 : FE2) (rHi4 : Array FE2)
    (lo : List FE2) (enc : Array FE2) (sKA : Array FE2) (hiK : List FE2)
    (sp : Array GatherFactor) : FE2 :=
  let hi0 := hiK.headD 0
  let cS1 := m2B (m2B m0 r12b0) (eqPtFB (bitsF 30 5) hiK.tail)
  let cS0 := m2B (m2B m0 r12b1) (eqPtFB (bitsF 29 5) hiK.tail)
  let cS1S0 := cS1 + cS0
  let hA := streamHead hi0 (fun x => m2B (if x < 9 then cS1S0 else cS1) (rHi4.getD x 0)) sp
  let hB := streamTail hi0 (m2B cS1 (rHi4.getD 12 0)) sKA hA 204
  let hC := streamTail hi0 (m2B cS0 (rHi4.getD 9 0)) sKA hB 153
  mergedRows r12 hA hB hC lo enc

private theorem weightedStreams_eq (r12 : List FE2) (hr : r12.length = 12) (m0 r12b0 r12b1 : FE2) (rLo7 rHi4 : Array FE2)
    (lo : List FE2) (enc sKA : Array FE2) (hiK : List FE2) (he : rLo7 = eqKernelAFB (r12.take 7)) :
    weightedStreams r12 m0 r12b0 r12b1 rHi4 lo enc sKA hiK (prepareGather 128 fun i => sKA.getD i 0) =
      spBotStreamsSplit m0 r12b0 r12b1 rLo7 rHi4 lo enc sKA hiK := by
  unfold weightedStreams
  dsimp only
  rw [mergedRows_eq r12 hr, ← he, streamHead_eq, streamTail_eq _ _ _ _ 204 (by decide) (by decide),
    streamTail_eq _ _ _ _ 153 (by decide) (by decide)]
  rfl

-- Both sponge terms contract the same four slices of the column table.
private def sliceDots (x : Array FE2) (sp : Array GatherFactor) : Array FE2 :=
  let xp := prepareGather 29 fun u => x.getD u 0
  Array.ofFn (n := 4) fun i => dotGFArr xp sp 0 (32*i.val) 29

private theorem sliceDots_eq (x s : Array FE2) :
    sliceDots x (prepareGather 128 fun i => s.getD i 0) =
      Array.ofFn (n := 4) fun i => dotLazy 29 fun u =>
        m2U (x.getD u 0) (s.getD (32*i.val+u) 0) := by
  unfold sliceDots dotLazy
  dsimp only
  apply congrArg (Array.ofFn (n := 4) (α := FE2))
  funext i
  rw [dotGFArr_eq, sumU_range_finset, sumU_range_finset]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hu' : u < 29 := Finset.mem_range.mp hu
  have hi := i.isLt
  simp only [Nat.zero_add, gf0_eq_defaultGF]
  rw [prepareGather_getD 29 _ _ hu', prepareGather_getD 128 _ _ (by omega), multiplyGatherFactors_eq]

def topPrepared (ptLo7 : List FE2) (eqXHi eqSeg : Array FE2) (eqZP lAP : Array GatherFactor)
    (loK : List FE2) (hiTabKP : Array GatherFactor) (sp : Array GatherFactor) (sigKP : Array GatherFactor) : FE2 :=
  let eLo7 := eqPtFB ptLo7 loK.tail
  let sFold := sliceDots eqXHi sp
  let esP := Array.ofFn (n := 24) fun idx =>
    prepareGatherFactor (m2B (eqSeg.getD (idx.1 / 4) 0) (sFold.getD (idx.1 % 4) 0))
  let zDot := dotGFArr eqZP sigKP 0 0 64
  let lDot := sumU (fun l =>
    let mVal := sumU (fun m =>
      let o := 25 * m + l
      multiplyGatherFactors (esP.getD (4 * m + o % 4) defaultGF) (hiTabKP.getD (o / 4) defaultGF)) 0 6
    multiplyGatherFactors (prepareGatherFactor mVal) (lAP.getD l defaultGF)) 0 25
  m2B eLo7 (m2B lDot zDot)

private def bottomPrepared (ptLo7 : List FE2) (eqXHi eqSeg : Array FE2)
    (loK : List FE2) (hiTabK : Array FE2) (sp : Array GatherFactor) (encArr : Array FE2) : FE2 :=
  let eLo7 := eqPtFB ptLo7 loK.tail
  let sFold := sliceDots eqXHi sp
  let es := Array.ofFn (n := 20) fun i =>
    m2B (eqSeg.getD (i.val / 4 + 1) 0) (sFold.getD (i.val % 4) 0)
  m2B eLo7 (dotLazy 25 fun l =>
    let mVal := dotLazy 5 fun m =>
      let o := 25 * m + l
      m2U (es.getD (4 * m + o % 4) 0) (hiTabK.getD (o / 4) 0)
    m2U mVal (encArr.getD l 0))

private theorem topPrepared_eq (pt : List FE2) (x seg : Array FE2) (zp ap : Array GatherFactor)
    (lo : List FE2) (hp : Array GatherFactor) (s : Array FE2) (sig : Array GatherFactor) :
    topPrepared pt x seg zp ap lo hp (prepareGather 128 fun i => s.getD i 0) sig =
      spTopDot7Fact pt x seg zp ap lo hp s sig := by
  unfold topPrepared
  rw [sliceDots_eq]
  rfl

private theorem bottomPrepared_eq (pt : List FE2) (x seg : Array FE2) (lo : List FE2)
    (ht s enc : Array FE2) :
    bottomPrepared pt x seg lo ht (prepareGather 128 fun i => s.getD i 0) enc =
      spBotHiCached pt x seg lo ht s enc := by
  unfold bottomPrepared
  rw [sliceDots_eq]
  rfl

private def spBotDot7Split (corners : Corners) (r12 ptLo7 : List FE2) (m0 r12b0 r12b1 : FE2)
    (eqXHi eqSeg rLo7 rHi4 rHi5 : Array FE2) (rLo7P : Array GatherFactor)
    (loK hiK : List FE2) (eqLo7K hiTabK sKA : Array FE2) (encArr : Array FE2) (sKAP : Array GatherFactor) : FE2 :=
  let eqLo7P := prepareGather 128 fun a => eqLo7K.getD a 0
  bottomPrepared ptLo7 eqXHi eqSeg loK hiTabK sKAP encArr +
  spBotYShared m0 rLo7P rHi5 eqLo7P hiTabK sKA encArr sKAP +
  weightedStreams r12 m0 r12b0 r12b1 rHi4 loK.tail encArr sKA hiK sKAP +
  spBotX10 corners m0 loK hiTabK sKAP encArr

private theorem spBotDot7Split_eq (r12 ptLo7 : List FE2) (m0 r12b0 r12b1 : FE2)
    (eqXHi eqSeg rLo7 rHi4 rHi5 : Array FE2) (wt1P : Array GatherFactor)
    (loK hiK : List FE2) (hiTabK sKA : Array FE2) (sigKP : Array GatherFactor)
    (hlen : loK.length = 8) (hr : r12.length = 12) (he : rLo7 = eqKernelAFB (r12.take 7)) :
    spBotDot7Split (cornerPlan r12) r12 ptLo7 m0 r12b0 r12b1 eqXHi eqSeg rLo7 rHi4 rHi5
        (prepareGather 128 fun a => rLo7.getD a 0) loK hiK (eqKernelAFB loK.tail) hiTabK sKA (mkEncArrGo wt1P sigKP 0 (Array.mkEmpty 25)) (prepareGather 128 fun i => sKA.getD i 0) =
      spBotDot7U6 r12 ptLo7 m0 r12b0 r12b1 eqXHi eqSeg rLo7 rHi4 rHi5
        (prepareGather 128 fun a => rLo7.getD a 0) wt1P loK hiK (eqKernelAFB loK.tail) hiTabK sKA sigKP := by
  unfold spBotDot7Split spBotDot7U6
  dsimp only
  rw [cornerPlan_eq, bottomPrepared_eq, weightedStreams_eq r12 hr _ _ _ _ _ _ _ _ _ he, spBotYShared_eq, spBotHiCached_eq, spBotStreamsSplit_eq _ _ _ _ _ _ _ _ _ (show loK.tail.length = 7 by simp [hlen])]

/-- Horner-accumulated 32-conjugate `frobDot7GoFact`: squares `loK, hiK, eqLo7K, hiTabK, sKA, sigK, tauK, fK, gK, acc`
once per conjugate and applies a single `frobFE2 97` at the end. -/
def frobDot7GoFact (corners : Corners) (r12 pt1Lo7 pt2Lo7 wPt : List FE2) (m0 r12b0 r12b1 μ μSq : FE2)
    (eqXHi1 eqSeg1 rLo7 rHi4 rHi5 : Array FE2) (rLo7P : Array GatherFactor) (enc : ℕ → Array GatherFactor → Array FE2)
    (eqXHi2 eqSeg2 : Array FE2) (eqZ2P lA2P : Array GatherFactor) (wWtArr : Array FE2) :
    ℕ → ℕ → List FE2 → List FE2 → Array FE2 → Array FE2 → Array FE2 → Array FE2 → Array FE2 → Array FE2 → Array FE2 → FE2 → FE2
  | 0, _, _, _, _, _, _, _, _, _, _, acc => acc
  | fuel + 1, k, loK, hiK, eqLo7K, hiTabK, sKA, sigK, tauK, fK, gK, acc =>
    let hiTabKP := prepareGather 64 fun q => hiTabK.getD q 0
    let sigKP := prepareGather 64 fun z => sigK.getD z 0
    let sp := prepareGather 128 fun i => sKA.getD i 0
    let spBotK := spBotDot7Split corners r12 pt1Lo7 m0 r12b0 r12b1 eqXHi1 eqSeg1 rLo7 rHi4 rHi5 rLo7P loK hiK eqLo7K hiTabK sKA (enc k sigKP) sp
    let spTopK := topPrepared pt2Lo7 eqXHi2 eqSeg2 eqZ2P lA2P loK hiTabKP sp sigKP
    let wAlphaK := sumRangeFE2 24 fun b => m2B (tauK.getD b 0) (wWtArr.getD b 0)
    let wK := m2B wAlphaK (pcDot7 wPt loK hiK sKA)
    let combK := spBotK + m2B μ spTopK + m2B μSq wK
    let ck := m2B (fK.getD (k / 8) 0) (gK.getD (k % 8) 0)
    let acc' := FE2.sq acc + m2B ck combK
    if fuel = 0 then acc'
    else
      frobDot7GoFact corners r12 pt1Lo7 pt2Lo7 wPt m0 r12b0 r12b1 μ μSq eqXHi1 eqSeg1 rLo7 rHi4 rHi5 rLo7P enc
        eqXHi2 eqSeg2 eqZ2P lA2P wWtArr fuel (k + 1)
        (loK.map FE2.sq) (hiK.map FE2.sq) (eqLo7K.map FE2.sq) (hiTabK.map FE2.sq) (sKA.map FE2.sq)
        (sigK.map FE2.sq) (tauK.map FE2.sq) (fK.map FE2.sq) (gK.map FE2.sq) acc'

private theorem frobDot7GoFact_eq (spF : VBMulti.SpPairBF) (plan : EncPlan spF) (o : OutBF) (μ : FE2) (f g lo hi s : List FE2)
    (hsp1 : spF.sp1.point.length = 15) (hsp2 : spF.sp2.point.length = 15)
    (hlo : lo.length = 8) (hhi : hi.length = 6) :
    let r12 := spF.sp1.point.take 12
    ∀ (fuel k : ℕ) (_hkf : k + fuel = 32) (accH : FE2),
      frobFE2 97 (frobDot7GoFact (cornerPlan r12) r12 (spF.sp1.point.take 7) (spF.sp2.point.take 7)
          (List.ofFn (fun i : Fin 14 => o.ry.getD i.1 0) ++ bitsF 127 7)
          (eqAtFB (spF.sp1.point.drop 12) 0) (eqAtFB (r12.drop 11) 0) (eqAtFB (r12.drop 11) 1) μ (m2B μ μ)
          (eqKernelAFB (r12.drop 7)) (eqKernelAFB (spF.sp1.point.drop 12))
          (eqKernelAFB (r12.take 7)) (eqKernelAFB ((r12.take 11).drop 7)) (eqKernelAFB (r12.drop 7))
          (prepareGather 128 fun a => (eqKernelAFB (r12.take 7)).getD a 0)
          (plan.read (lo.headD 0))
          (eqKernelAFB ((spF.sp2.point.take 12).drop 7)) (eqKernelAFB (spF.sp2.point.drop 12))
          (prepareGather 64 fun z => spF.eqZ2.getD z 0) (prepareGather 25 fun l => spF.lA2.getD l 0)
          (Array.ofFn (n := 24) fun b => PhB.wPlaneWt o.ry o.c0 o.c1 b.1)
          fuel k (lo.map (frobFE2 k)) (hi.map (frobFE2 k)) (eqKernelAFB (lo.map (frobFE2 k)).tail)
          (eqKernelAFB (hi.map (frobFE2 k))) (s.map (frobFE2 k)).toArray
          ((sigArr0 (lo.headD 0)).map (frobFE2 k)) (tau24Arr0.map (frobFE2 k))
          (f.map (frobFE2 k)).toArray (g.map (frobFE2 k)).toArray accH) =
        frobFE2 97 (frobFE2 fuel accH) +
          ∑ i : Fin fuel, m2B (f.getD ((k + i.1) / 8) 0) (g.getD ((k + i.1) % 8) 0) *
            (dot7 (spFrobWtB_botF spF.sp1 ⟨k + i.1, by omega⟩) lo hi s +
              invFrobFE2 (k + i.1) μ * dot7 (spFrobWtBF 0 spF.sp2 ⟨k + i.1, by omega⟩) lo hi s +
              invFrobFE2 (k + i.1) (μ * μ) * dot7 (wFrobWtBF o ⟨k + i.1, by omega⟩) lo hi s)
  | 0, k, _, accH => by simp [frobDot7GoFact, frobFE2]
  | fuel + 1, k, hkf, accH => by
    unfold frobDot7GoFact
    dsimp only
    have hk32 : k < 32 := by omega
    have hbot := spBotDot7U6_eq spF.sp1 k hk32 lo hi s hsp1 hlo hhi
    have htop := spTopDot7Fact_eq spF.sp2 spF.eqZ2 spF.lA2 spF.h2 k hk32 lo hi s hsp2 hlo hhi
    have hw := wStepDot7_eq o k hk32 lo hi s hlo hhi
    dsimp only at hbot hw
    have henc := plan.correct (lo.headD 0) k
    unfold sigColumn encWeights at henc
    dsimp only at henc
    rw [henc, spBotDot7Split_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (show (lo.map (frobFE2 k)).length = 8 by simpa using hlo) (by simp [hsp1]) rfl, hbot, topPrepared_eq, htop, hw]
    set combK := frobFE2 k (dot7 (spFrobWtB_botF spF.sp1 ⟨k, hk32⟩) lo hi s) +
      m2B μ (frobFE2 k (dot7 (spFrobWtBF 0 spF.sp2 ⟨k, hk32⟩) lo hi s)) +
      m2B (m2B μ μ) (frobFE2 k (dot7 (wFrobWtBF o ⟨k, hk32⟩) lo hi s))
    have hcombInv : invFrobFE2 k combK =
        dot7 (spFrobWtB_botF spF.sp1 ⟨k, hk32⟩) lo hi s +
        invFrobFE2 k μ * dot7 (spFrobWtBF 0 spF.sp2 ⟨k, hk32⟩) lo hi s +
        invFrobFE2 k (μ * μ) * dot7 (wFrobWtBF o ⟨k, hk32⟩) lo hi s := by
      simp only [combK, m2B_mul]
      have h2 := frobFE2_invFrobFE2 k (μ * μ)
      have h1 := frobFE2_invFrobFE2 k μ
      conv_lhs => arg 2; rw [← h2]; arg 1; arg 2; rw [← h1]
      rw [← frobFE2_mul, ← frobFE2_mul, ← frobFE2_add, ← frobFE2_add, invFrobFE2_frobFE2]
    have hck : m2B ((f.map (frobFE2 k)).toArray.getD (k / 8) 0) ((g.map (frobFE2 k)).toArray.getD (k % 8) 0) =
        frobFE2 k (m2B (f.getD (k / 8) 0) (g.getD (k % 8) 0)) := by
      rw [getD_toArray, getD_toArray, ← frobFE2_getD, ← frobFE2_getD, m2B_mul, m2B_mul, frobFE2_mul]
    have hterm : frobFE2 97 (frobFE2 fuel (m2B (frobFE2 k (m2B (f.getD (k / 8) 0) (g.getD (k % 8) 0))) combK)) =
        m2B (f.getD (k / 8) 0) (g.getD (k % 8) 0) * invFrobFE2 k combK := by
      rw [m2B_mul, frobFE2_mul, frobFE2_mul, frobFE2_comp, frobFE2_comp,
        show 97 + fuel + k = 128 by omega, frobFE2_128,
        show fuel = 31 - k by omega, frobFE2_97_horner_inv hk32]
    rw [hck]
    by_cases hf0 : fuel = 0
    · subst hf0
      simp only [↓reduceIte]
      have hsq1 : accH.sq = frobFE2 1 accH := rfl
      have h0 : frobFE2 97 (m2B (frobFE2 k (m2B (f.getD (k / 8) 0) (g.getD (k % 8) 0))) combK) =
          m2B (f.getD (k / 8) 0) (g.getD (k % 8) 0) * invFrobFE2 k combK := by
        simpa [frobFE2] using hterm
      rw [frobFE2_add, hsq1, h0, hcombInv]; simp
    · simp only [hf0, ↓reduceIte]
      have hmapL : ∀ l : List FE2, (l.map (frobFE2 k)).map FE2.sq = l.map (frobFE2 (k + 1)) := fun l => by
        rw [List.map_map]; exact List.map_congr_left fun x _ => (frobFE2_succ_right k x).symm
      have hmapA : ∀ a : Array FE2, (a.map (frobFE2 k)).map FE2.sq = a.map (frobFE2 (k + 1)) := fun a => by
        apply Array.ext'; simp only [Array.toList_map, hmapL]
      have hmapLA : ∀ l : List FE2, (l.map (frobFE2 k)).toArray.map FE2.sq = (l.map (frobFE2 (k + 1))).toArray := fun l => by
        apply Array.ext'; simp [hmapL]
      have hmapEqLo7 : (eqKernelAFB (lo.map (frobFE2 k)).tail).map FE2.sq =
          eqKernelAFB (lo.map (frobFE2 (k + 1))).tail := by
        rw [show (eqKernelAFB (lo.map (frobFE2 k)).tail).map FE2.sq =
            eqKernelAFB ((lo.map (frobFE2 k)).tail.map FE2.sq) from by
          simpa [frobFE2] using frobFE2_eqKernelAFB 1 (lo.map (frobFE2 k)).tail,
          List.map_tail, hmapL]
      have hmapHi : (eqKernelAFB (hi.map (frobFE2 k))).map FE2.sq = eqKernelAFB (hi.map (frobFE2 (k + 1))) := by
        rw [show (eqKernelAFB (hi.map (frobFE2 k))).map FE2.sq = eqKernelAFB ((hi.map (frobFE2 k)).map FE2.sq) from by
          simpa [frobFE2] using frobFE2_eqKernelAFB 1 (hi.map (frobFE2 k)), hmapL]
      rw [hmapL lo, hmapL hi, hmapEqLo7, hmapHi, hmapLA s, hmapA, hmapA, hmapLA f, hmapLA g]
      have ih := frobDot7GoFact_eq spF plan o μ f g lo hi s hsp1 hsp2 hlo hhi fuel (k + 1) (by omega)
        (FE2.sq accH + m2B (frobFE2 k (m2B (f.getD (k / 8) 0) (g.getD (k % 8) 0))) combK)
      rw [ih, frobFE2_add, frobFE2_add, hterm, hcombInv,
        show frobFE2 fuel accH.sq = frobFE2 (fuel + 1) accH from frobFE2_comp fuel 1 accH,
        Fin.sum_univ_succ, add_assoc]
      refine congrArg (HAdd.hAdd _) (congrArg (HAdd.hAdd _) (Finset.sum_congr rfl fun i _ => ?_))
      have hiEq : k + 1 + i.1 = k + (i.1 + 1) := by omega
      simp only [Fin.val_succ, hiEq]

def frobDot7Using (spF : VBMulti.SpPairBF) (plan : EncPlan spF) (o : OutBF) (μ : FE2) (f g lo hi s : List FE2) (sA : Array FE2) : FE2 :=
  if spF.sp1.point.length = 15 ∧ spF.sp2.point.length = 15 then
    let r12 := spF.sp1.point.take 12
    let rLo7 := eqKernelAFB (r12.take 7)
    let rLo7P := prepareGather 128 fun a => rLo7.getD a 0
    let wPt := List.ofFn (fun i : Fin 14 => o.ry.getD i.1 0) ++ bitsF 127 7
    let wWtArr := Array.ofFn (n := 24) fun b => PhB.wPlaneWt o.ry o.c0 o.c1 b.1
    frobFE2 97 (frobDot7GoFact (cornerPlan r12) r12 (spF.sp1.point.take 7) (spF.sp2.point.take 7) wPt
      (eqAtFB (spF.sp1.point.drop 12) 0) (eqAtFB (r12.drop 11) 0) (eqAtFB (r12.drop 11) 1) μ (m2B μ μ)
      (eqKernelAFB (r12.drop 7)) (eqKernelAFB (spF.sp1.point.drop 12))
      rLo7 (eqKernelAFB ((r12.take 11).drop 7)) (eqKernelAFB (r12.drop 7))
      rLo7P (plan.read (lo.headD 0))
      (eqKernelAFB ((spF.sp2.point.take 12).drop 7)) (eqKernelAFB (spF.sp2.point.drop 12))
      (prepareGather 64 fun z => spF.eqZ2.getD z 0) (prepareGather 25 fun l => spF.lA2.getD l 0)
      wWtArr 32 0 lo hi (eqKernelAFB lo.tail) (eqKernelAFB hi) sA
      (sigArr0 (lo.headD 0)) tau24Arr0 f.toArray g.toArray 0)
  else
    dot7 (frobCombineF (frobBundleOfF (spF.sp1, spF.sp2) o μ []) f g).f lo hi s

theorem frobDot7Using_eq (spF : VBMulti.SpPairBF) (plan : EncPlan spF) (o : OutBF) (μ : FE2) (ts f g lo hi s : List FE2)
    (hlo : lo.length = 8) (hhi : hi.length = 6) :
    frobDot7Using spF plan o μ f g lo hi s s.toArray =
      dot7 (frobCombineF (frobBundleOfF (spF.sp1, spF.sp2) o μ ts) f g).f lo hi s := by
  have hts : (frobCombineF (frobBundleOfF (spF.sp1, spF.sp2) o μ []) f g).f =
      (frobCombineF (frobBundleOfF (spF.sp1, spF.sp2) o μ ts) f g).f := by
    unfold frobCombineF frobBundleOfF; rfl
  unfold frobDot7Using
  split_ifs with hsp
  · obtain ⟨hsp1, hsp2⟩ := hsp
    have h0 := frobDot7GoFact_eq spF plan o μ f g lo hi s hsp1 hsp2 hlo hhi 32 0 rfl 0
    have hmap0 : ∀ l : List FE2, l.map (frobFE2 0) = l := fun l => by simp [frobFE2]
    have hmapA0 : ∀ a : Array FE2, a.map (frobFE2 0) = a := fun a => by apply Array.ext'; simp [frobFE2]
    simp only [hmap0, hmapA0, frobFE2_zero, zero_add] at h0
    rw [h0]
    unfold frobCombineF frobBundleOfF dot7
    simp only [sumR_eq_sum', Finset.sum_mul]
    rw [Finset.sum_comm]
    have h32 : ∑ p : Fin 4, ∑ q : Fin 8, (∑ x ∈ range 128,
        f.getD p.1 0 * g.getD q.1 0 *
          (spFrobWtB_botF spF.sp1 ⟨8 * p.1 + q.1, by omega⟩ (lo ++ cubePtF 7 x ++ hi) +
            invFrobFE2 (8 * p.1 + q.1) μ * spFrobWtBF 0 spF.sp2 ⟨8 * p.1 + q.1, by omega⟩ (lo ++ cubePtF 7 x ++ hi) +
            invFrobFE2 (8 * p.1 + q.1) (μ * μ) * wFrobWtBF o ⟨8 * p.1 + q.1, by omega⟩ (lo ++ cubePtF 7 x ++ hi)) * s.getD x 0) =
        ∑ k : Fin 32, m2B (f.getD (k.1 / 8) 0) (g.getD (k.1 % 8) 0) *
          ((∑ x ∈ range 128, spFrobWtB_botF spF.sp1 k (lo ++ cubePtF 7 x ++ hi) * s.getD x 0) +
            invFrobFE2 k.1 μ * (∑ x ∈ range 128, spFrobWtBF 0 spF.sp2 k (lo ++ cubePtF 7 x ++ hi) * s.getD x 0) +
            invFrobFE2 k.1 (μ * μ) * (∑ x ∈ range 128, wFrobWtBF o k (lo ++ cubePtF 7 x ++ hi) * s.getD x 0)) := by
      rw [← Fintype.sum_prod_type']
      let e32 : Fin 4 × Fin 8 ≃ Fin 32 :=
        { toFun := fun pq => ⟨8 * pq.1.1 + pq.2.1, by have := pq.1.2; have := pq.2.2; omega⟩
          invFun := fun k => (⟨k.1 / 8, by have := k.2; omega⟩, ⟨k.1 % 8, by omega⟩)
          left_inv := fun pq => by
            have := pq.1.2; have := pq.2.2
            exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
          right_inv := fun k => Fin.ext (by dsimp only; omega) }
      refine Fintype.sum_equiv e32 _ _ fun pq => ?_
      have hp1 := pq.1.2; have hp2 := pq.2.2
      have he : e32 pq = ⟨8 * pq.1.1 + pq.2.1, by omega⟩ := rfl
      rw [he]
      dsimp only
      rw [show (8 * pq.1.1 + pq.2.1) / 8 = pq.1.1 by omega, show (8 * pq.1.1 + pq.2.1) % 8 = pq.2.1 by omega,
        m2B_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    symm
    trans (∑ p : Fin 4, ∑ q : Fin 8, ∑ x ∈ range 128,
        f.getD p.1 0 * g.getD q.1 0 *
          (spFrobWtB_botF spF.sp1 ⟨8 * p.1 + q.1, by omega⟩ (lo ++ cubePtF 7 x ++ hi) +
            invFrobFE2 (8 * p.1 + q.1) μ * spFrobWtBF 0 spF.sp2 ⟨8 * p.1 + q.1, by omega⟩ (lo ++ cubePtF 7 x ++ hi) +
            invFrobFE2 (8 * p.1 + q.1) (μ * μ) * wFrobWtBF o ⟨8 * p.1 + q.1, by omega⟩ (lo ++ cubePtF 7 x ++ hi)) * s.getD x 0)
    · refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
    · exact h32
  · rw [hts]


def frobDot7Fact (spF : VBMulti.SpPairBF) (o : OutBF) (μ : FE2) (f g lo hi s : List FE2) (sA : Array FE2) : FE2 :=
  frobDot7Using spF (directPlan spF) o μ f g lo hi s sA

theorem frobDot7Fact_eq (spF : VBMulti.SpPairBF) (o : OutBF) (μ : FE2) (ts f g lo hi s : List FE2)
    (hlo : lo.length = 8) (hhi : hi.length = 6) :
    frobDot7Fact spF o μ f g lo hi s s.toArray =
      dot7 (frobCombineF (frobBundleOfF (spF.sp1, spF.sp2) o μ ts) f g).f lo hi s :=
  frobDot7Using_eq spF (directPlan spF) o μ ts f g lo hi s hlo hhi

/-! ### `regTotalDot7_20`: `O(1)` per-piece evaluation of `tiPure4` + `tiLeaf4Copy1` on `20` `K`-vars -/

def regPieceListB (Ti : TInst6) (s : YSrc) (t : ℕ) : List (YSrc × YReg × ℕ) :=
  Ti.lay.yregs.flatMap fun reg =>
    if (reg.src == s) = true then
      (regSplitB Ti s t reg).filterMap fun p =>
        ((PhB.pW Ti s p.base).bind NodeB.vB).map fun wb => (s, p, wb)
    else []

def regAllPiecesB (Ti : TInst6) (t : ℕ) : List (YSrc × YReg × ℕ) :=
  regPieceListB Ti .com t ++ regPieceListB Ti .sflat t ++
  regPieceListB Ti .sigma t ++ regPieceListB Ti .ks t

/-- Precomputed static piece lists for Copy 0 (`tiPure4`) and Copy 1 (`tiLeaf4Copy1`). -/
def pure4AllPiecesB0 : List (YSrc × YReg × ℕ) := regAllPiecesB tiPure4 0
def leaf4AllPiecesB1 : List (YSrc × YReg × ℕ) := regAllPiecesB tiLeaf4Copy1 1

private theorem foldl_add_sumF {α : Type} (f : α → FE2) :
    ∀ (xs : List α) (acc : FE2), xs.foldl (fun a e => a + f e) acc = acc + (xs.map f).sum
  | [], acc => by simp
  | x :: xs, acc => by simp only [List.foldl_cons, List.map_cons, List.sum_cons, foldl_add_sumF f xs, add_assoc]

private theorem sum_filterMap_piece (Ti : TInst6) (s : YSrc) (r X : List FE2) :
    ∀ ps : List YReg,
      ((ps.filterMap fun p => ((PhB.pW Ti s p.base).bind NodeB.vB).map fun wb => (s, p, wb)).map
          fun e => regTermF r X (wB Ti e.1) e.2.1).sum =
        (ps.map (pieceTermB Ti s r X)).sum
  | [] => rfl
  | p :: ps => by
    simp only [List.filterMap_cons, List.map_cons, List.sum_cons, pieceTermB]
    cases h : (PhB.pW Ti s p.base).bind NodeB.vB with
    | none => simp only [Option.map_none, zero_add]; exact sum_filterMap_piece Ti s r X ps
    | some wb => simp only [Option.map_some, List.map_cons, List.sum_cons, sum_filterMap_piece]

private theorem regPieceListB_sum (Ti : TInst6) (s : YSrc) (t : ℕ) (r X : List FE2) :
    ((regPieceListB Ti s t).map fun e => regTermF r X (wB Ti e.1) e.2.1).sum =
      regSumFB Ti s t r X := by
  unfold regPieceListB regSumFB
  induction Ti.lay.yregs with
  | nil => rfl
  | cons reg regs ih =>
    simp only [List.flatMap_cons, List.map_cons, List.map_append, List.sum_cons, List.sum_append]
    split_ifs
    · rw [sum_filterMap_piece, ih]
    · simp only [List.map_nil, List.sum_nil, zero_add]; exact ih

private theorem regPieceListB_wb (Ti : TInst6) (s : YSrc) (t : ℕ) :
    ∀ e ∈ regPieceListB Ti s t, wB Ti e.1 e.2.1.base = e.2.2 := by
  intro e he
  unfold regPieceListB at he
  rw [List.mem_flatMap] at he
  obtain ⟨reg, _, hp⟩ := he
  split_ifs at hp
  · rw [List.mem_filterMap] at hp
    obtain ⟨p, _, hopt⟩ := hp
    cases hv : (PhB.pW Ti s p.base).bind NodeB.vB with
    | none => rw [hv] at hopt; cases hopt
    | some wb =>
      rw [hv] at hopt
      have heq := Option.some.inj hopt
      subst heq
      simp [wB, hv]
  · cases hp

private theorem regAllPiecesB_wb (Ti : TInst6) (t : ℕ) :
    ∀ e ∈ regAllPiecesB Ti t, wB Ti e.1 e.2.1.base = e.2.2 := by
  intro e he
  unfold regAllPiecesB at he
  simp only [List.mem_append] at he
  rcases he with ((h | h) | h) | h
  · exact regPieceListB_wb Ti .com t e h
  · exact regPieceListB_wb Ti .sflat t e h
  · exact regPieceListB_wb Ti .sigma t e h
  · exact regPieceListB_wb Ti .ks t e h

private theorem regAllPiecesB_sum (Ti : TInst6) (t : ℕ) (r X : List FE2) :
    ((regAllPiecesB Ti t).map fun e => regTermF r X (wB Ti e.1) e.2.1).sum =
      regSumFB Ti .com t r X + regSumFB Ti .sflat t r X +
        regSumFB Ti .sigma t r X + regSumFB Ti .ks t r X := by
  unfold regAllPiecesB
  simp only [List.map_append, List.sum_append, regPieceListB_sum]

private theorem wPre_pow2_eqPtFB : ∀ (a b : List FE2), a.length = b.length →
    (wPre a b (2 ^ a.length)).1 = eqPtFB a b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: a, y :: b, h => by
    have hl : a.length = b.length := by simpa using h
    have hpow : 2 ^ (a.length + 1) = 2 * 2 ^ a.length := by rw [pow_succ, mul_comm]
    simp only [List.length_cons, hpow, wPre, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2),
      Nat.mul_mod_right, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte, add_zero, eqPtFB, m2B_mul]
    rw [wPre_pow2_eqPtFB a b hl]
    congr 1
    linear_combination eqPt_term x y

private theorem wPre_pow2_eqPtFB' (l : ℕ) (a b : List FE2) (ha : a.length = l) (hb : b.length = l) :
    (wPre a b (2 ^ l)).1 = eqPtFB a b := by
  subst ha; exact wPre_pow2_eqPtFB a b hb.symm

def foldLadderGo : List FE2 → ℕ → Array FE2 → List (Array FE2)
  | [], _, a => [a]
  | y :: ys, half, a => a :: foldLadderGo ys (half / 2) (foldHalve y half a)

private theorem getD_foldLadderGo : ∀ (ys : List FE2) (half k : ℕ) (a : Array FE2),
    k ≤ ys.length → (foldLadderGo ys half a).getD k #[] = foldHalveN (ys.take k) half a
  | ys, _, 0, _, _ => by cases ys <;> rfl
  | [], _, _ + 1, _, hk => by simp at hk
  | y :: ys, half, k + 1, a, hk => by
    simp only [foldLadderGo, List.getD_cons_succ, List.take_succ_cons, foldHalveN]
    exact getD_foldLadderGo ys (half / 2) k (foldHalve y half a) (by simpa using hk)

def eqPreGo : List FE2 → List FE2 → FE2 → List FE2
  | a :: as, b :: bs, acc => acc :: eqPreGo as bs (m2B acc (1 + a + b))
  | _, _, acc => [acc]

private theorem getD_eqPreGo : ∀ (as bs : List FE2) (acc : FE2) (l : ℕ),
    l ≤ as.length → l ≤ bs.length → (eqPreGo as bs acc).getD l 0 = acc * eqPtFB (as.take l) (bs.take l)
  | as, bs, acc, 0, _, _ => by cases as <;> cases bs <;> simp [eqPreGo, eqPtFB]
  | [], _, _, _ + 1, ha, _ => by simp at ha
  | _ :: _, [], _, _ + 1, _, hb => by simp at hb
  | a :: as, b :: bs, acc, l + 1, ha, hb => by
    simp only [eqPreGo, List.getD_cons_succ, List.take_succ_cons, eqPtFB, m2B_mul]
    rw [getD_eqPreGo as bs (acc * (1 + a + b)) l (by simpa using ha) (by simpa using hb), mul_assoc]

private theorem pieceDot7_20_pc_eq (Ti : TInst6) (ry lo7 hi s : List FE2)
    (hlo : lo7.length = 7) (hhi : hi.length = 6)
    (e : YSrc × YReg × ℕ) (hwb : wB Ti e.1 e.2.1.base = e.2.2)
    (hal : e.2.1.log ≤ ry.length ∧ e.2.1.log ≤ 20 ∧ e.2.1.base % 2 ^ e.2.1.log = 0 ∧ e.2.2 % 2 ^ e.2.1.log = 0) :
    m2B (eqAtFB (ry.drop e.2.1.log) (e.2.1.base / 2 ^ e.2.1.log))
      (pcDot7_20 (ry.take e.2.1.log ++ bitsF (e.2.2 / 2 ^ e.2.1.log) (20 - e.2.1.log)) lo7 hi s.toArray) =
      dot7_20 (fun X => regTermF ry X (wB Ti e.1) e.2.1) lo7 hi s := by
  obtain ⟨hry, hl20, hbmod, hwbmod⟩ := hal
  have hlen : (ry.take e.2.1.log ++ bitsF (e.2.2 / 2 ^ e.2.1.log) (20 - e.2.1.log)).length = 20 := by
    simp [bitsF_length, hry, hl20]
  rw [m2B_mul, eqAtFB_eq, pcDot7_20_eq _ lo7 hi s hlen hlo hhi, ← dot7_20_mul_left]
  refine dot7_20_congr fun j _ => ?_
  have hXlen : (lo7 ++ cubePtF 7 j ++ hi).length = 20 := by simp [hlo, hhi, cubePtF_length]
  unfold regTermF
  have hcond : e.2.1.log ≤ ry.length ∧ e.2.1.log ≤ (lo7 ++ cubePtF 7 j ++ hi).length ∧
      e.2.1.base % 2 ^ e.2.1.log = 0 ∧ e.2.2 % 2 ^ e.2.1.log = 0 :=
    ⟨hry, by rw [hXlen]; exact hl20, hbmod, hwbmod⟩
  simp only [hwb, hcond, and_self, ↓reduceIte]
  have htake : (ry.take e.2.1.log).length = e.2.1.log := by simp [hry]
  have hXtake : ((lo7 ++ cubePtF 7 j ++ hi).take e.2.1.log).length = e.2.1.log := by
    rw [List.length_take, hXlen]; omega
  have hXdrop : ((lo7 ++ cubePtF 7 j ++ hi).drop e.2.1.log).length = 20 - e.2.1.log := by
    rw [List.length_drop, hXlen]
  have hwpre : (wPre (ry.take e.2.1.log) ((lo7 ++ cubePtF 7 j ++ hi).take e.2.1.log) (2 ^ e.2.1.log)).1 =
      eqPtFB (ry.take e.2.1.log) ((lo7 ++ cubePtF 7 j ++ hi).take e.2.1.log) :=
    wPre_pow2_eqPtFB' e.2.1.log _ _ htake hXtake
  rw [hwpre, eqAtF_eq_eqPtFB_bitsF' ((lo7 ++ cubePtF 7 j ++ hi).drop e.2.1.log), hXdrop]
  have hcat : eqPtFB (ry.take e.2.1.log ++ bitsF (e.2.2 / 2 ^ e.2.1.log) (20 - e.2.1.log))
      (lo7 ++ cubePtF 7 j ++ hi) =
      eqPtFB (ry.take e.2.1.log) ((lo7 ++ cubePtF 7 j ++ hi).take e.2.1.log) *
      eqPtFB (bitsF (e.2.2 / 2 ^ e.2.1.log) (20 - e.2.1.log)) ((lo7 ++ cubePtF 7 j ++ hi).drop e.2.1.log) := by
    have hsp := eqPtFB_append (ry.take e.2.1.log ++ bitsF (e.2.2 / 2 ^ e.2.1.log) (20 - e.2.1.log))
      ((lo7 ++ cubePtF 7 j ++ hi).take e.2.1.log) ((lo7 ++ cubePtF 7 j ++ hi).drop e.2.1.log)
      (by rw [hlen, hXtake]; exact hl20)
    rw [List.take_append_drop, hXtake, List.take_left' htake, List.drop_left' htake] at hsp
    exact hsp
  rw [hcat]; ring

def pieceDot7_20 (Ti : TInst6) (ry lo7 hi : List FE2) (hiTab eqPre : Array FE2) (lad : Array (Array FE2))
    (s : List FE2) (sA : Array FE2) (e : YSrc × YReg × ℕ) : FE2 :=
  let src := e.1; let p := e.2.1; let wb := e.2.2; let l := p.log
  if l ≤ ry.length ∧ l ≤ 20 ∧ p.base % 2 ^ l = 0 ∧ wb % 2 ^ l = 0 then
    if l ≤ 7 then
      let q := wb / 16384
      let eHi := if q < 64 then hiTab.getD q 0 else eqAtFB hi q
      m2B (m2B (eqAtFB (ry.drop l) (p.base / 2 ^ l))
               (m2B (eqPre.getD l 0) (eqAtFB (lo7.drop l) (wb / 2 ^ l))))
          (m2B eHi (sA.getD ((wb / 128) % 128) 0))
    else if l ≤ 14 then
      let q := wb / 16384
      let eHi := if q < 64 then hiTab.getD q 0 else eqAtFB hi q
      let fl := lad.getD (l - 7) #[]
      m2B (m2B (eqAtFB (ry.drop l) (p.base / 2 ^ l)) (eqPre.getD 7 0))
          (m2B eHi (fl.getD ((wb / 2 ^ l) % 2 ^ (14 - l)) 0))
    else
      m2B (eqAtFB (ry.drop l) (p.base / 2 ^ l))
        (pcDot7_20 (ry.take l ++ bitsF (wb / 2 ^ l) (20 - l)) lo7 hi sA)
  else
    dot7_20 (fun X => regTermF ry X (wB Ti src) p) lo7 hi s

private theorem bitsF_take (m : ℕ) : ∀ (a b : ℕ), (bitsF m (a + b) : List FE2).take a = bitsF m a
  | 0, _ => rfl
  | a + 1, b => by
    rw [show a + 1 + b = (a + b) + 1 by omega, bitsF, bitsF, List.take_succ_cons, bitsF_take (m / 2) a b]

private theorem bitsF_drop : ∀ (a b m : ℕ), (bitsF m (a + b) : List FE2).drop a = bitsF (m / 2 ^ a) b
  | 0, b, m => by simp
  | a + 1, b, m => by
    rw [show a + 1 + b = (a + b) + 1 by omega, bitsF, List.drop_succ_cons, bitsF_drop a b (m / 2),
      Nat.div_div_eq_div_mul, ← pow_succ']

theorem pieceDot7_20_eq (Ti : TInst6) (ry lo7 hi : List FE2) (hiTab eqPre : Array FE2) (lad : Array (Array FE2))
    (s : List FE2) (hlo : lo7.length = 7) (hhi : hi.length = 6)
    (hhiTab : hiTab = eqKernelAFB hi)
    (heqPre : eqPre = (eqPreGo ry lo7 1).toArray)
    (hlad : lad = (foldLadderGo ((ry.drop 7).take 7) 64 s.toArray).toArray)
    (e : YSrc × YReg × ℕ) (hwb : wB Ti e.1 e.2.1.base = e.2.2) :
    pieceDot7_20 Ti ry lo7 hi hiTab eqPre lad s s.toArray e =
      dot7_20 (fun X => regTermF ry X (wB Ti e.1) e.2.1) lo7 hi s := by
  unfold pieceDot7_20
  dsimp only
  by_cases hal : e.2.1.log ≤ ry.length ∧ e.2.1.log ≤ 20 ∧ e.2.1.base % 2 ^ e.2.1.log = 0 ∧ e.2.2 % 2 ^ e.2.1.log = 0
  · simp only [hal, and_self, ↓reduceIte]
    by_cases hl7 : e.2.1.log ≤ 7
    · simp only [hl7, ↓reduceIte]
      obtain ⟨hry, hl20, hbmod, hwbmod⟩ := hal
      have hXlen : ∀ j, (lo7 ++ cubePtF 7 j ++ hi).length = 20 := fun j => by simp [hlo, hhi, cubePtF_length]
      have hterm : ∀ j < 128,
          regTermF ry (lo7 ++ cubePtF 7 j ++ hi) (wB Ti e.1) e.2.1 =
            eqAtF (ry.drop e.2.1.log) (e.2.1.base / 2 ^ e.2.1.log) *
            (eqPtFB (ry.take e.2.1.log) (lo7.take e.2.1.log) * eqAtF (lo7.drop e.2.1.log) (e.2.2 / 2 ^ e.2.1.log)) *
            (eqAtF hi (e.2.2 / 16384) * (if j = (e.2.2 / 128) % 128 then (1 : FE2) else 0)) := by
        intro j hj
        unfold regTermF
        have hcond : e.2.1.log ≤ ry.length ∧ e.2.1.log ≤ (lo7 ++ cubePtF 7 j ++ hi).length ∧
            e.2.1.base % 2 ^ e.2.1.log = 0 ∧ e.2.2 % 2 ^ e.2.1.log = 0 :=
          ⟨hry, by rw [hXlen j]; exact hl20, hbmod, hwbmod⟩
        simp only [hwb, hcond, and_self, ↓reduceIte]
        have htake : (lo7 ++ cubePtF 7 j ++ hi).take e.2.1.log = lo7.take e.2.1.log := by
          rw [List.append_assoc, List.take_append_of_le_length (by omega)]
        have hdrop : (lo7 ++ cubePtF 7 j ++ hi).drop e.2.1.log = lo7.drop e.2.1.log ++ cubePtF 7 j ++ hi := by
          rw [List.append_assoc, List.drop_append_of_le_length (by omega), List.append_assoc]
        rw [htake, hdrop]
        have hwpre : (wPre (ry.take e.2.1.log) (lo7.take e.2.1.log) (2 ^ e.2.1.log)).1 =
            eqPtFB (ry.take e.2.1.log) (lo7.take e.2.1.log) :=
          wPre_pow2_eqPtFB' e.2.1.log _ _ (by simp [hry]) (by simp [hlo, hl7])
        rw [hwpre, eqAtF_append, eqAtF_append]
        have hldrop : (lo7.drop e.2.1.log).length = 7 - e.2.1.log := by simp [hlo]
        have hdiv7 : e.2.2 / 2 ^ e.2.1.log / 2 ^ (lo7.drop e.2.1.log).length = e.2.2 / 128 := by
          rw [hldrop, Nat.div_div_eq_div_mul, ← pow_add, show e.2.1.log + (7 - e.2.1.log) = 7 by omega]; rfl
        have hdiv14 : e.2.2 / 2 ^ e.2.1.log / 2 ^ (lo7.drop e.2.1.log ++ cubePtF 7 j).length = e.2.2 / 16384 := by
          rw [List.length_append, hldrop, cubePtF_length, Nat.div_div_eq_div_mul, ← pow_add,
            show e.2.1.log + (7 - e.2.1.log + 7) = 14 by omega]; rfl
        rw [hdiv7, hdiv14, cubePtF_eq_bitsF]
        have hbit : eqAtF (bitsF j 7 : List FE2) (e.2.2 / 128) =
            if j = (e.2.2 / 128) % 128 then 1 else 0 := by
          rw [eqAtF_mod (bitsF j 7) (e.2.2 / 128), bitsF_length,
            eqAtF_bitsF_lt hj (Nat.mod_lt _ (by norm_num))]
          simp only [show (2 ^ 7 : ℕ) = 128 by norm_num, eq_comm]
        rw [hbit]; ring
      have hePre : eqPre.getD e.2.1.log 0 = eqPtFB (ry.take e.2.1.log) (lo7.take e.2.1.log) := by
        rw [heqPre, getD_toArray, getD_eqPreGo ry lo7 1 e.2.1.log hry (by omega), one_mul]
      have heHi : (if e.2.2 / 16384 < 64 then hiTab.getD (e.2.2 / 16384) 0 else eqAtFB hi (e.2.2 / 16384)) =
          eqAtF hi (e.2.2 / 16384) := by
        split_ifs with hq
        · rw [hhiTab, eqKernelAFB_getD_lt0 hi _ (by rw [hhi]; exact hq)]
        · exact eqAtFB_eq hi _
      unfold dot7_20
      rw [sumR_congr' _ (fun j =>
        eqAtF (ry.drop e.2.1.log) (e.2.1.base / 2 ^ e.2.1.log) *
          (eqPtFB (ry.take e.2.1.log) (lo7.take e.2.1.log) * eqAtF (lo7.drop e.2.1.log) (e.2.2 / 2 ^ e.2.1.log)) *
          (eqAtF hi (e.2.2 / 16384) * (if j = (e.2.2 / 128) % 128 then (1 : FE2) else 0)) * s.getD j 0) 128
        fun j hj => by dsimp only; rw [hterm j hj]]
      rw [heHi]
      simp only [m2B_mul, eqAtFB_eq, sumR_eq_sum', getD_toArray, hePre]
      symm
      rw [Finset.sum_eq_single ((e.2.2 / 128) % 128)]
      · simp only [↓reduceIte, mul_one]; ring
      · intro j _ hne; simp [hne]
      · intro hmem; exfalso; exact hmem (Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num)))
    · simp only [hl7, ↓reduceIte]
      by_cases hl14 : e.2.1.log ≤ 14
      · simp only [hl14, ↓reduceIte]
        rw [← pieceDot7_20_pc_eq Ti ry lo7 hi s hlo hhi e hwb hal]
        obtain ⟨hry, hl20, _, _⟩ := hal
        set l := e.2.1.log
        set m := e.2.2 / 2 ^ l
        set k := l - 7
        set r := 14 - l
        have h20l : 20 - l = r + 6 := by omega
        have htake7 : (ry.take l ++ bitsF m (20 - l)).take 7 = ry.take 7 := by
          rw [List.take_append_of_le_length (by simp; omega), List.take_take, show min 7 l = 7 by omega]
        have hdrop14 : (ry.take l ++ bitsF m (20 - l)).drop 14 = bitsF (e.2.2 / 16384) 6 := by
          rw [List.drop_append, List.drop_eq_nil_of_le (by simp; omega), List.nil_append]
          have hlen_t : 14 - (ry.take l).length = r := by simp [hry]; omega
          rw [hlen_t, h20l, bitsF_drop, show m / 2 ^ r = e.2.2 / 16384 by
            rw [Nat.div_div_eq_div_mul, ← pow_add, show l + r = 14 by omega]; rfl]
        have hmid7 : ((ry.take l ++ bitsF m (20 - l)).drop 7).take 7 = (ry.drop 7).take k ++ bitsF m r := by
          rw [List.drop_append_of_le_length (by simp; omega), List.take_append,
            List.take_of_length_le (by simp; omega), List.drop_take]
          have hlen_d : 7 - ((ry.drop 7).take (l - 7)).length = r := by simp; omega
          rw [hlen_d, h20l, bitsF_take]
        have hePre7 : eqPre.getD 7 0 = eqPtFB (ry.take 7) lo7 := by
          rw [heqPre, getD_toArray, getD_eqPreGo ry lo7 1 7 (by omega) (by omega), one_mul,
            List.take_of_length_le (l := lo7) (by omega)]
        have heHi : (if e.2.2 / 16384 < 64 then hiTab.getD (e.2.2 / 16384) 0 else eqAtFB hi (e.2.2 / 16384)) =
            eqPtFB (bitsF (e.2.2 / 16384) 6) hi := by
          rw [← hhi, ← eqAtF_eq_eqPtFB_bitsF' hi (e.2.2 / 16384)]
          split_ifs with hq
          · rw [hhiTab, eqKernelAFB_getD_lt0 hi _ (by rw [hhi]; exact hq)]
          · exact eqAtFB_eq hi _
        have hlad_get : lad.getD k #[] = foldHalveN ((ry.drop 7).take k) 64 s.toArray := by
          rw [hlad, Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, ← List.getD_eq_getElem?_getD,
            getD_foldLadderGo ((ry.drop 7).take 7) 64 k s.toArray (by simp; omega),
            List.take_take, show min k 7 = k by omega]
        have hfold : mleFold7 ((ry.drop 7).take k ++ bitsF m r) s.toArray =
            (lad.getD k #[]).getD (m % 2 ^ r) 0 := by
          rw [hlad_get, mleFold7_eq, mleFoldA_eq, List.drop_zero, mleFoldB_eq]
          have hlen7 : ((ry.drop 7).take k).length + r = 7 := by simp; omega
          have hsum1 : sumR (fun j => s.getD j 0 * eqBitsF 7 j ((ry.drop 7).take k ++ bitsF m r)) (2 ^ 7) =
              sumR (fun j => s.toArray.getD j 0 * eqBitsF (((ry.drop 7).take k).length + r) j
                ((ry.drop 7).take k ++ bitsF m r)) (2 ^ (((ry.drop 7).take k).length + r)) := by
            rw [hlen7]
            exact sumR_congr' _ _ (2 ^ 7) fun j _ => by rw [getD_toArray]
          rw [hsum1, sumR_foldHalveN ((ry.drop 7).take k) r (bitsF m r) s.toArray, sumR_eqBitsF_bitsF]
          rw [show 2 ^ (((ry.drop 7).take k).length + r - 1) = 64 by rw [hlen7]; norm_num]
        unfold pcDot7_20
        simp only [m2B_mul]
        rw [htake7, hdrop14, hmid7, hePre7, heHi, hfold]; ring
      · simp only [hl14, ↓reduceIte]
        exact pieceDot7_20_pc_eq Ti ry lo7 hi s hlo hhi e hwb hal
  · simp only [hal, ↓reduceIte]

def regTotalDot7_20 (ry : List FE2) (c0 c1 : FE2) (lo7 hi : List FE2) (hiTab : Array FE2) (s : List FE2) (sA : Array FE2) : FE2 :=
  let eqPre := (eqPreGo ry lo7 1).toArray
  let lad := (foldLadderGo ((ry.drop 7).take 7) 64 sA).toArray
  let s0 := pure4AllPiecesB0.foldl (fun acc e => acc + pieceDot7_20 tiPure4 ry lo7 hi hiTab eqPre lad s sA e) 0
  let s1 := leaf4AllPiecesB1.foldl (fun acc e => acc + pieceDot7_20 tiLeaf4Copy1 ry lo7 hi hiTab eqPre lad s sA e) 0
  m2B c0 s0 + m2B c1 s1

theorem regTotalDot7_20_eq (ry : List FE2) (c0 c1 : FE2) (lo7 hi : List FE2) (hiTab : Array FE2) (s : List FE2) (v : FE2)
    (hlo : lo7.length = 7) (hhi : hi.length = 6) (hhiTab : hiTab = eqKernelAFB hi) :
    regTotalDot7_20 ry c0 c1 lo7 hi hiTab s s.toArray =
      dot7_20 (regionTotalF (regClaimBFF tiPure4 tiLeaf4Copy1) ry c0 c1 v).f lo7 hi s := by
  unfold regTotalDot7_20 regionTotalF regClaimBFF
  dsimp only
  simp only [m2B_mul, foldl_add_sumF, zero_add]
  have hsum0 : (pure4AllPiecesB0.map (pieceDot7_20 tiPure4 ry lo7 hi hiTab
      (eqPreGo ry lo7 1).toArray (foldLadderGo ((ry.drop 7).take 7) 64 s.toArray).toArray
      s s.toArray)).sum =
      dot7_20 (fun X => regSumFB tiPure4 .com 0 ry X + regSumFB tiPure4 .sflat 0 ry X +
        regSumFB tiPure4 .sigma 0 ry X + regSumFB tiPure4 .ks 0 ry X) lo7 hi s := by
    have hmap : pure4AllPiecesB0.map (pieceDot7_20 tiPure4 ry lo7 hi hiTab
        (eqPreGo ry lo7 1).toArray (foldLadderGo ((ry.drop 7).take 7) 64 s.toArray).toArray
        s s.toArray) =
        pure4AllPiecesB0.map (fun e => dot7_20 (fun X => regTermF ry X (wB tiPure4 e.1) e.2.1) lo7 hi s) :=
      List.map_congr_left fun e he => pieceDot7_20_eq tiPure4 ry lo7 hi hiTab _ _ s hlo hhi hhiTab
        rfl rfl e (regAllPiecesB_wb tiPure4 0 e he)
    rw [hmap, ← dot7_20_list_sum]
    exact dot7_20_congr fun j _ => regAllPiecesB_sum tiPure4 0 ry _
  have hsum1 : (leaf4AllPiecesB1.map (pieceDot7_20 tiLeaf4Copy1 ry lo7 hi hiTab
      (eqPreGo ry lo7 1).toArray (foldLadderGo ((ry.drop 7).take 7) 64 s.toArray).toArray
      s s.toArray)).sum =
      dot7_20 (fun X => regSumFB tiLeaf4Copy1 .com 1 ry X + regSumFB tiLeaf4Copy1 .sflat 1 ry X +
        regSumFB tiLeaf4Copy1 .sigma 1 ry X + regSumFB tiLeaf4Copy1 .ks 1 ry X) lo7 hi s := by
    have hmap : leaf4AllPiecesB1.map (pieceDot7_20 tiLeaf4Copy1 ry lo7 hi hiTab
        (eqPreGo ry lo7 1).toArray (foldLadderGo ((ry.drop 7).take 7) 64 s.toArray).toArray
        s s.toArray) =
        leaf4AllPiecesB1.map (fun e => dot7_20 (fun X => regTermF ry X (wB tiLeaf4Copy1 e.1) e.2.1) lo7 hi s) :=
      List.map_congr_left fun e he => pieceDot7_20_eq tiLeaf4Copy1 ry lo7 hi hiTab _ _ s hlo hhi hhiTab
        rfl rfl e (regAllPiecesB_wb tiLeaf4Copy1 1 e he)
    rw [hmap, ← dot7_20_list_sum]
    exact dot7_20_congr fun j _ => regAllPiecesB_sum tiLeaf4Copy1 1 ry _
  rw [hsum0, hsum1, ← dot7_20_mul_left, ← dot7_20_mul_left, ← dot7_20_add]
  exact dot7_20_congr fun j _ => by ring

/-! ### Fast `fWhirPBD`, `fRestBD`, `fProgBD`, `FBcBD` -/

private theorem vf_bind_congr {α β : Type} (m : VF α) {f g : α → VF β} (h : ∀ a, f a = g a) :
    VF.bind m f = VF.bind m g := congrArg (VF.bind m) (funext h)

private theorem vf_guard_congr {α : Type} (b : Bool) {f g : VF α} (h : f = g) :
    VF.guard b f = VF.guard b g := congrArg (VF.guard b) h

def fWhirPBD (clDot7 : List FE2 → List FE2 → List FE2 → Array FE2 → FE2) (v : FE2) : VF Bool :=
  VF.bind (fRoundsT (Params17BS.foldT.getD 0 0) 6) fun rs0 =>
  VF.bind (fTail2 6 24 32 0 (2 ^ 64) 14 (Params17BS.queryT.getD 0 0) 4 22 (Params17BS.lamT.getD 0 0)
    (posListF 25 5 22) (valsMidFB32 true 15 6 25 5 22 rs0)) fun o0 =>
  let α0 := alphasF 6 rs0
  let lam0 := o0.lam
  let σ1 := gluedCF2 (foldsCF 6 rs0 v) o0.y o0.y' lam0 o0.cSum
  VF.bind (fRoundsT (Params17BS.foldT.getD 1 0) 4) fun rs1 =>
  VF.bind (fTail2 4 24 32 1 (2 ^ 64) 10 (Params17BS.queryT.getD 1 0) 3 17 (Params17BS.lamT.getD 1 0)
    (posListF 24 5 17) (valsMidFB32 false 11 4 24 5 17 rs1)) fun o1 =>
  let α1 := alphasF 4 rs1
  let lam1 := o1.lam
  let σ2 := gluedCF2 (foldsCF 4 rs1 σ1) o1.y o1.y' lam1 o1.cSum
  VF.bind (fRoundsT (Params17BS.foldT.getD 2 0) 4) fun rs2 =>
  VF.bind (fE2Reads 132) fun s =>
  VF.bind fSep fun _ =>
  VF.bind (fGrpT (Params17BS.queryT.getD 2 0) 2) fun qv2 =>
  VF.bind (fQuery 2 (posListF 24 5 13 qv2)) fun r2 => fun π tr =>
    if finRowsOKBW 4 24 5 13 7 π rs2 s qv2 r2 then
      let α2 := alphasF 4 rs2
      let lo := α1 ++ α2
      let sA := s.toArray
      let g1 := glueDot7 4 17 o1.zv lam1 (posNF 24 5 o1.qv) α2 sA
      let g0 := glueDot7 8 22 o0.zv lam0 (posNF 25 5 o0.qv) lo sA
      let base := clDot7 lo α0 s sA
      some (decide (base + g0 + g1 = foldsCF 4 rs2 σ2), tr)
    else none

theorem fWhirPBD_eq (f : List FE2 → FE2) (clDot7 : List FE2 → List FE2 → List FE2 → Array FE2 → FE2) (v : FE2)
    (hdot : ∀ lo hi s, lo.length = 8 → hi.length = 6 → clDot7 lo hi s s.toArray = dot7 f lo hi s) :
    fWhirPBD clDot7 v = fWhirPBB f v := by
  unfold fWhirPBD fWhirPBB fMidBWS fFinBBWS
  dsimp only
  refine vf_bind_congr _ fun rs0 => vf_bind_congr _ fun o0 =>
    vf_bind_congr _ fun rs1 => vf_bind_congr _ fun o1 =>
    vf_bind_congr _ fun rs2 => vf_bind_congr _ fun s =>
    vf_bind_congr _ fun _ => vf_bind_congr _ fun qv2 =>
    vf_bind_congr _ fun r2 => funext fun π => funext fun tr => ?_
  split_ifs with hok
  · have hα0 : (alphasF 6 rs0).length = 6 := alphasF_length 6 rs0
    have hα1 : (alphasF 4 rs1).length = 4 := alphasF_length 4 rs1
    have hα2 : (alphasF 4 rs2).length = 4 := alphasF_length 4 rs2
    have hlo : (alphasF 4 rs1 ++ alphasF 4 rs2).length = 8 := by simp [hα1, hα2]
    have hg1 := glueDot7_eq 4 17
      (fun y => glueFB2 14 22 (fun y' => f ((padFB (alphasF 6 rs0 ++ y')).drop 6 ++ (padFB (alphasF 6 rs0 ++ y')).take 6))
        o0.zv o0.lam (posNF 25 5 o0.qv) (alphasF 4 rs1 ++ y))
      o1.zv o1.lam (posNF 24 5 o1.qv) (alphasF 4 rs2) s hα2
    have hg0 := glueDot7_eq 8 22
      (fun y' => f ((padFB (alphasF 6 rs0 ++ y')).drop 6 ++ (padFB (alphasF 6 rs0 ++ y')).take 6))
      o0.zv o0.lam (posNF 25 5 o0.qv) (alphasF 4 rs1 ++ alphasF 4 rs2) s hlo
    have hbase : directDotB (fun y => f ((padFB (alphasF 6 rs0 ++ (alphasF 4 rs1 ++ alphasF 4 rs2 ++ y))).drop 6 ++
        (padFB (alphasF 6 rs0 ++ (alphasF 4 rs1 ++ alphasF 4 rs2 ++ y))).take 6)) s 7 =
        dot7 f (alphasF 4 rs1 ++ alphasF 4 rs2) (alphasF 6 rs0) s := by
      unfold directDotB dot7
      refine sumR_congr' _ _ 128 fun j _ => ?_
      dsimp only
      have hlen21 : (alphasF 6 rs0 ++ (alphasF 4 rs1 ++ alphasF 4 rs2 ++ cubePtF 7 j)).length = 21 := by
        simp [hα0, hα1, hα2, cubePtF_length]
      rw [m2B_mul, padFB_of_len21 _ hlen21, List.drop_left' hα0, List.take_left' hα0]
    have hassoc : (fun y => glueFB2 14 22
        (fun y' => f ((padFB (alphasF 6 rs0 ++ y')).drop 6 ++ (padFB (alphasF 6 rs0 ++ y')).take 6))
        o0.zv o0.lam (posNF 25 5 o0.qv) (alphasF 4 rs1 ++ (alphasF 4 rs2 ++ y))) =
        (fun y => glueFB2 14 22
        (fun y' => f ((padFB (alphasF 6 rs0 ++ y')).drop 6 ++ (padFB (alphasF 6 rs0 ++ y')).take 6))
        o0.zv o0.lam (posNF 25 5 o0.qv) ((alphasF 4 rs1 ++ alphasF 4 rs2) ++ y)) :=
      funext fun y => by rw [List.append_assoc]
    have htot :
        clDot7 (alphasF 4 rs1 ++ alphasF 4 rs2) (alphasF 6 rs0) s s.toArray +
          glueDot7 8 22 o0.zv o0.lam (posNF 25 5 o0.qv) (alphasF 4 rs1 ++ alphasF 4 rs2) s.toArray +
          glueDot7 4 17 o1.zv o1.lam (posNF 24 5 o1.qv) (alphasF 4 rs2) s.toArray =
        directDotB (fun y => glueFB2 10 17
          (fun y1 => glueFB2 14 22
            (fun y0 => f ((padFB (alphasF 6 rs0 ++ y0)).drop 6 ++ (padFB (alphasF 6 rs0 ++ y0)).take 6))
            o0.zv o0.lam (posNF 25 5 o0.qv) (alphasF 4 rs1 ++ y1))
          o1.zv o1.lam (posNF 24 5 o1.qv) (alphasF 4 rs2 ++ y)) s 7 := by
      rw [hg1, hassoc, hg0, hbase, hdot _ _ _ hlo hα0]
    rw [htot]
  · rfl

private theorem dot7_dotF_go (lo hi s : List FE2) :
    ∀ (ws : List FE2) (cs : List FClaim) (accD : FE2) (accF : List FE2 → FE2),
      accD = dot7 accF lo hi s →
      dot7 (fun x => (List.zipWith (· * ·) ws (cs.map fun c => c.f x)).foldl (· + ·) (accF x)) lo hi s =
        (List.zipWith (· * ·) ws (cs.map fun c => dot7 c.f lo hi s)).foldl (· + ·) accD := by
  intro ws
  induction ws with
  | nil => intro cs accD accF hacc; exact hacc.symm
  | cons w ws ih =>
    intro cs accD accF hacc
    cases cs with
    | nil => exact hacc.symm
    | cons c cs =>
      simp only [List.map_cons, List.zipWith_cons_cons, List.foldl_cons]
      refine ih cs (accD + w * dot7 c.f lo hi s) (fun x => accF x + w * c.f x) ?_
      rw [dot7_add, dot7_mul_left, hacc]

private theorem batch4_dot7 (γ : FE2) (c0 c1 c2 c3 : FClaim) (lo hi s : List FE2) :
    dot7 (batchF γ [c0, c1, c2, c3]).f lo hi s =
      dotF (powersF γ 4) [dot7 c0.f lo hi s, dot7 c1.f lo hi s, dot7 c2.f lo hi s, dot7 c3.f lo hi s] := by
  have h0 : (0 : FE2) = dot7 (fun _ => 0) lo hi s := by unfold dot7; simp [sumR_zero']
  exact dot7_dotF_go lo hi s (powersF γ 4) [c0, c1, c2, c3] 0 (fun _ => 0) h0

def fCommitBD : VF ((List FE2 × FE2) × (List FE2 × FE2)) :=
  VF.bind (fCommit ((levsB P17B).getD 0 default).ht ((levsB P17B).getD 0 default).wd) fun _ =>
  VF.bind (fGrp (P17B.lvl 0).gOod (2 * P17B.M - 1)) fun z =>
  VF.bind fReadF fun y => VF.bind fReadF fun y' => VF.pure ((z.take P17B.M, y), (z.drop P17B.M, y'))

def fRestBD (i : ProgB.InstB) (ev0 ev1 : List FE2 → FE2) (ev0G ev1G : FE2 → List FE2 → FE2)
    (c0 c1 : List FE2 × FE2) : VF Bool :=
  VF.bind (VBMulti.fSpCaller6MultiBF 12) fun spF =>
  VF.bind (fTypedProgBBD i.Ti0 i.Ti1 ev0 ev1 ev0G ev1G i.pwA i.pwB (i.acc.1.map FE2.ofE2, FE2.ofE2 i.acc.2)) fun o =>
  VF.bind (fE2Sample 2) fun μ =>
  VF.bind (fE2Reads 31) fun ts =>
  VF.guard (decide (1 + 3 ≤ P17B.J₀)) <|
  VF.guard (decide (Params17BS.admitsT ((P17B.J₀ + 1) * P17B.L₀) Params17BS.batchT = true ∧
      Params17BS.batchT ≤ 2 ^ 64)) <|
  VF.bind (VF.bind fSample fun _ => VF.pure ()) fun _ =>
  VF.bind fRead fun _ =>
  VF.bind (fSamples 13) fun as =>
  VF.guard (powHeadT Params17BS.batchT as) <|
  let ro := ringOutB1F as
  let t0 := spF.sp1.value + m2B μ spF.sp2.value + m2B (m2B μ μ) o.wEval + ∑ j : Fin 31, frobFE2 (j.1 + 1) (ts.getD j.1 0)
  let vFrob := ∑ p : Fin 4, ∑ q : Fin 8, ro.1.1.getD p.1 0 * ro.1.2.getD q.1 0 *
    (if 8 * p.1 + q.1 = 0 then t0 else ts.getD (8 * p.1 + q.1 - 1) 0)
  let clV := dotF (powersF ro.2 4)
    [c0.2, c1.2, vFrob, invOnePlusGFE2 * sumF o.rv]
  let clDot7 : List FE2 → List FE2 → List FE2 → Array FE2 → FE2 := fun lo hi s sA =>
    let lo7 := lo.tail
    let tf := 1 + betaFE2 + lo.headD 0
    let hiTab := eqKernelAFB hi
    let d0 := pcDot7Safe c0.1 lo hi s sA
    let d1 := pcDot7Safe c1.1 lo hi s sA
    let dFrob := frobDot7Fact spF o μ ro.1.1 ro.1.2 lo hi s sA
    let dReg := m2B tf (regTotalDot7_20 o.ry o.c0 o.c1 lo7 hi hiTab s sA)
    dotF (powersF ro.2 4) [d0, d1, dFrob, dReg]
  fWhirPBD clDot7 clV

def fProgBD (iB : Hdr → ProgB.InstB) (ev0 ev1 : List FE2 → FE2) (ev0G ev1G : FE2 → List FE2 → FE2)
    (x : Hdr) : VF Bool :=
  VF.bind fCommitBD fun c => fRestBD (iB x) ev0 ev1 ev0G ev1G c.1 c.2

private theorem vf_bind_pure_left {α β : Type} (a : α) (f : α → VF β) :
    VF.bind (VF.pure a) f = f a := rfl

private theorem vf_bind_assoc {α β γ : Type} (m : VF α) (f : α → VF β) (g : β → VF γ) :
    VF.bind (VF.bind m f) g = VF.bind m (fun a => VF.bind (f a) g) := by
  funext π tr; unfold VF.bind; cases m π tr <;> rfl

private theorem vf_bind_guard_left {α β : Type} (b : Bool) (m : VF α) (f : α → VF β) :
    VF.bind (VF.guard b m) f = VF.guard b (VF.bind m f) := by
  funext π tr; unfold VF.guard VF.bind; cases b <;> rfl

theorem fProgBD_eq (iB : Hdr → ProgB.InstB) (ev0 ev1 : List FE2 → FE2)
    (ev0G ev1G : FE2 → List FE2 → FE2)
    (hG0 : ∀ γ rxy, ev0G γ rxy = phiG4F ev0 γ rxy)
    (hG1 : ∀ γ rxy, ev1G γ rxy = phiG4F ev1 γ rxy) :
    fProgBD iB ev0 ev1 ev0G ev1G = fProgBB iB ev0 ev1 tyFfastB := by
  funext x
  unfold fProgBD fProgBB fCommitBD fCommitBB fRestBD fRestBB fSpongeBodyBB
    fFrobEndB fRingPhaseBB fRingPhaseB claimOfBHF tyFfastB claimsBFF
  simp only [fTypedProgBBD_eq _ _ ev0 ev1 ev0G ev1G hG0 hG1, vf_bind_assoc, vf_bind_pure_left, vf_bind_guard_left]
  refine vf_bind_congr _ fun _ =>
    vf_bind_congr _ fun z =>
    vf_bind_congr _ fun y =>
    vf_bind_congr _ fun y' =>
    VBMulti.fSpCaller6MultiBF_bind 12 _ _ fun spF => ?_
  refine vf_bind_congr _ fun o =>
    vf_bind_congr _ fun μ =>
    vf_bind_congr _ fun ts => ?_
  dsimp only [List.length_cons, List.length_nil, List.take_succ_cons, List.drop_succ_cons,
    List.drop_zero, List.take_zero, List.cons_append, List.nil_append]
  refine vf_guard_congr _ <| vf_guard_congr _ <|
    vf_bind_congr _ fun _ =>
    vf_bind_congr _ fun _ =>
    vf_bind_congr _ fun as =>
    vf_guard_congr _ ?_
  have hval :
      dotF (powersF (ringOutB1F as).2 4)
        [y, y',
          ∑ p : Fin 4, ∑ q : Fin 8, (ringOutB1F as).1.1.getD p.1 0 * (ringOutB1F as).1.2.getD q.1 0 *
            (if 8 * p.1 + q.1 = 0 then
              spF.sp1.value + m2B μ spF.sp2.value + m2B (m2B μ μ) o.wEval + ∑ j : Fin 31, frobFE2 (j.1 + 1) (ts.getD j.1 0)
            else ts.getD (8 * p.1 + q.1 - 1) 0),
          invOnePlusGFE2 * sumF o.rv] =
      dotF (powersF (ringOutB1F as).2 4)
        [y, y',
          ∑ p : Fin 4, ∑ q : Fin 8, (ringOutB1F as).1.1.getD p.1 0 * (ringOutB1F as).1.2.getD q.1 0 *
            (if 8 * p.1 + q.1 = 0 then
              spF.sp1.value + μ * spF.sp2.value + (μ * μ) * o.wEval + ∑ j : Fin 31, frobFE2 (j.1 + 1) (ts.getD j.1 0)
            else ts.getD (8 * p.1 + q.1 - 1) 0),
          invOnePlusGFE2 * sumF o.rv] := by
    simp only [m2B_mul]
  rw [hval]
  refine fWhirPBD_eq _ _ _ fun lo hi s hlo hhi => ?_
  have hlo7 : lo.tail.length = 7 := by simp [hlo]
  dsimp only [List.drop]
  rw [batch4_dot7]
  refine congrArg (dotF (powersF (ringOutB1F as).2 4)) ?_
  simp only [List.cons.injEq, and_true]
  exact ⟨pcDot7Safe_eq _ lo hi s hlo hhi,
    pcDot7Safe_eq _ lo hi s hlo hhi,
    frobDot7Fact_eq spF o μ ts (ringOutB1F as).1.1 (ringOutB1F as).1.2 lo hi s hlo hhi,
    by rw [dot7_liftTowerF _ lo hi s hlo, regTotalDot7_20_eq o.ry o.c0 o.c1 lo.tail hi (eqKernelAFB hi) s (sumF o.rv) hlo7 hhi rfl]⟩

/-- Fast Step-16 `1-SP` verifier with factored terminal inner product (`DirectDot7`, `T0-3L-S6D4-Mid`)
and single-pass `phiFastPure4G` / `phiFastLeaf4G`. -/
def FBcBD (iB : Hdr → ProgB.InstB) (ev0 ev1 : List FE2 → FE2) (ev0G ev1G : FE2 → List FE2 → FE2)
    (π : ByteArray) (acc : List NV) : Bool :=
  match fProgBD iB ev0 ev1 ev0G ev1G (hdrView P17B (hdrBytesB π)) π acc.reverse with
  | some (b, []) => b
  | _ => false

theorem FBcBD_eq (iB : Hdr → ProgB.InstB) (ev0 ev1 : List FE2 → FE2)
    (ev0G ev1G : FE2 → List FE2 → FE2)
    (hG0 : ∀ γ rxy, ev0G γ rxy = phiG4F ev0 γ rxy)
    (hG1 : ∀ γ rxy, ev1G γ rxy = phiG4F ev1 γ rxy) :
    FBcBD iB ev0 ev1 ev0G ev1G = FBc iB ev0 ev1 tyFfastB := by
  funext π acc
  unfold FBcBD FBc
  rw [fProgBD_eq iB ev0 ev1 ev0G ev1G hG0 hG1, fProgBB_eq]
  rfl

/-- Paired + precomputed-layout `fRestBD`: uses `fTypedProgBBDHdr` with `pbPure4`/`pbLeaf4`/`onesPure4`/`onesLeaf4`/
`ksConstPiecesPure4`/`ksConstPiecesLeaf4`, sparse `pubDotHdr0`/`pubDotHdr1`, and paired `(Pure4, Leaf4)` evaluators. -/
def fRestBDPair (x : Hdr) (evPair : List FE2 → FE2 × FE2) (evPairG : FE2 → List FE2 → FE2 × FE2)
    (c0 c1 : List FE2 × FE2) : VF Bool :=
  VF.bind (VBMulti.fSpCaller6MultiBF 12) fun spF =>
  VF.bind (fTypedProgBBDHdr pbPure4 pbLeaf4 onesPure4 onesLeaf4 ksConstPiecesPure4 ksConstPiecesLeaf4
    evPair evPairG x) fun o =>
  VF.bind (fE2Sample 2) fun μ =>
  VF.bind (fE2Reads 31) fun ts =>
  VF.guard (decide (1 + 3 ≤ P17B.J₀)) <|
  VF.guard (decide (Params17BS.admitsT ((P17B.J₀ + 1) * P17B.L₀) Params17BS.batchT = true ∧
      Params17BS.batchT ≤ 2 ^ 64)) <|
  VF.bind (VF.bind fSample fun _ => VF.pure ()) fun _ =>
  VF.bind fRead fun _ =>
  VF.bind (fSamples 13) fun as =>
  VF.guard (powHeadT Params17BS.batchT as) <|
  let ro := ringOutB1F as
  let t0 := spF.sp1.value + m2B μ spF.sp2.value + m2B (m2B μ μ) o.wEval + ∑ j : Fin 31, frobFE2 (j.1 + 1) (ts.getD j.1 0)
  let vFrob := ∑ p : Fin 4, ∑ q : Fin 8, ro.1.1.getD p.1 0 * ro.1.2.getD q.1 0 *
    (if 8 * p.1 + q.1 = 0 then t0 else ts.getD (8 * p.1 + q.1 - 1) 0)
  let clV := dotF (powersF ro.2 4)
    [c0.2, c1.2, vFrob, invOnePlusGFE2 * sumF o.rv]
  let clDot7 : List FE2 → List FE2 → List FE2 → Array FE2 → FE2 := fun lo hi s sA =>
    let lo7 := lo.tail
    let tf := 1 + betaFE2 + lo.headD 0
    let hiTab := eqKernelAFB hi
    let d0 := pcDot7Safe c0.1 lo hi s sA
    let d1 := pcDot7Safe c1.1 lo hi s sA
    let dFrob := frobDot7Fact spF o μ ro.1.1 ro.1.2 lo hi s sA
    let dReg := m2B tf (regTotalDot7_20 o.ry o.c0 o.c1 lo7 hi hiTab s sA)
    dotF (powersF ro.2 4) [d0, d1, dFrob, dReg]
  fWhirPBD clDot7 clV

def fProgBDPair (evPair : List FE2 → FE2 × FE2) (evPairG : FE2 → List FE2 → FE2 × FE2)
    (x : Hdr) : VF Bool :=
  VF.bind fCommitBD fun c => fRestBDPair x evPair evPairG c.1 c.2

theorem fProgBDPair_eq (iB : Hdr → ProgB.InstB) (ev0 ev1 : List FE2 → FE2)
    (evPair : List FE2 → FE2 × FE2) (evPairG : FE2 → List FE2 → FE2 × FE2)
    (hTi0 : ∀ x, (iB x).Ti0 = Lvm6.Inner4Ary.Asm.tiPure4)
    (hTi1 : ∀ x, (iB x).Ti1 = Lvm6.Inner4Ary.Asm.tiLeaf4Copy1)
    (hpwA : ∀ x, (iB x).pwA = Lvm6.PhB.pwAOf Lvm6.Inner4Ary.Asm.tiPure4 x)
    (hpwB : ∀ x, (iB x).pwB = Lvm6.PhB.pwBOf Lvm6.Inner4Ary.Asm.tiLeaf4Copy1 x)
    (hacc : ∀ x, (iB x).acc = x.accIn)
    (hP : ∀ r, evPair r = (ev0 r, ev1 r))
    (hG : ∀ γ rxy, evPairG γ rxy = (phiG4F ev0 γ rxy, phiG4F ev1 γ rxy)) :
    fProgBDPair evPair evPairG = fProgBB iB ev0 ev1 tyFfastB := by
  funext x
  have hTyped :
      fTypedProgBBDHdr pbPure4 pbLeaf4 onesPure4 onesLeaf4 ksConstPiecesPure4 ksConstPiecesLeaf4
        evPair evPairG x =
      fTypedProgBB (iB x).Ti0 (iB x).Ti1 ev0 ev1 (iB x).pwA (iB x).pwB
        ((iB x).acc.1.map FE2.ofE2, FE2.ofE2 (iB x).acc.2) := by
    rw [hTi0 x, hTi1 x, hpwA x, hpwB x, hacc x]
    exact fTypedProgBBDHdr_eq Lvm6.Inner4Ary.Asm.tiPure4 Lvm6.Inner4Ary.Asm.tiLeaf4Copy1
      ev0 ev1 evPair evPairG hP hG x
  unfold fProgBDPair fProgBB fCommitBD fCommitBB fRestBDPair fRestBB fSpongeBodyBB
    fFrobEndB fRingPhaseBB fRingPhaseB claimOfBHF tyFfastB claimsBFF
  simp only [hTyped, vf_bind_assoc, vf_bind_pure_left, vf_bind_guard_left]
  refine vf_bind_congr _ fun _ =>
    vf_bind_congr _ fun z =>
    vf_bind_congr _ fun y =>
    vf_bind_congr _ fun y' =>
    VBMulti.fSpCaller6MultiBF_bind 12 _ _ fun spF => ?_
  refine vf_bind_congr _ fun o =>
    vf_bind_congr _ fun μ =>
    vf_bind_congr _ fun ts => ?_
  dsimp only [List.length_cons, List.length_nil, List.take_succ_cons, List.drop_succ_cons,
    List.drop_zero, List.take_zero, List.cons_append, List.nil_append]
  refine vf_guard_congr _ <| vf_guard_congr _ <|
    vf_bind_congr _ fun _ =>
    vf_bind_congr _ fun _ =>
    vf_bind_congr _ fun as =>
    vf_guard_congr _ ?_
  have hval :
      dotF (powersF (ringOutB1F as).2 4)
        [y, y',
          ∑ p : Fin 4, ∑ q : Fin 8, (ringOutB1F as).1.1.getD p.1 0 * (ringOutB1F as).1.2.getD q.1 0 *
            (if 8 * p.1 + q.1 = 0 then
              spF.sp1.value + m2B μ spF.sp2.value + m2B (m2B μ μ) o.wEval + ∑ j : Fin 31, frobFE2 (j.1 + 1) (ts.getD j.1 0)
            else ts.getD (8 * p.1 + q.1 - 1) 0),
          invOnePlusGFE2 * sumF o.rv] =
      dotF (powersF (ringOutB1F as).2 4)
        [y, y',
          ∑ p : Fin 4, ∑ q : Fin 8, (ringOutB1F as).1.1.getD p.1 0 * (ringOutB1F as).1.2.getD q.1 0 *
            (if 8 * p.1 + q.1 = 0 then
              spF.sp1.value + μ * spF.sp2.value + (μ * μ) * o.wEval + ∑ j : Fin 31, frobFE2 (j.1 + 1) (ts.getD j.1 0)
            else ts.getD (8 * p.1 + q.1 - 1) 0),
          invOnePlusGFE2 * sumF o.rv] := by
    simp only [m2B_mul]
  rw [hval]
  refine fWhirPBD_eq _ _ _ fun lo hi s hlo hhi => ?_
  have hlo7 : lo.tail.length = 7 := by simp [hlo]
  dsimp only [List.drop]
  rw [batch4_dot7]
  refine congrArg (dotF (powersF (ringOutB1F as).2 4)) ?_
  simp only [List.cons.injEq, and_true]
  exact ⟨pcDot7Safe_eq _ lo hi s hlo hhi,
    pcDot7Safe_eq _ lo hi s hlo hhi,
    frobDot7Fact_eq spF o μ ts (ringOutB1F as).1.1 (ringOutB1F as).1.2 lo hi s hlo hhi,
    by rw [dot7_liftTowerF _ lo hi s hlo, regTotalDot7_20_eq o.ry o.c0 o.c1 lo.tail hi (eqKernelAFB hi) s (sumF o.rv) hlo7 hhi rfl]⟩

/-- Fast Step-16 `1-SP` verifier with precomputed layout constants (`virtBFSBHdr`), sparse `pubDotHdr0`/`pubDotHdr1`,
and paired `Pure4 + Leaf4` evaluators (`phiFastInner4Pair`, `phiFastInner4PairG`). -/
def FBcBDPair (evPair : List FE2 → FE2 × FE2) (evPairG : FE2 → List FE2 → FE2 × FE2)
    (π : ByteArray) (acc : List NV) : Bool :=
  match fProgBDPair evPair evPairG (hdrView P17B (hdrBytesB π)) π acc.reverse with
  | some (b, []) => b
  | _ => false

theorem FBcBDPair_eq (iB : Hdr → ProgB.InstB) (ev0 ev1 : List FE2 → FE2)
    (evPair : List FE2 → FE2 × FE2) (evPairG : FE2 → List FE2 → FE2 × FE2)
    (hTi0 : ∀ x, (iB x).Ti0 = Lvm6.Inner4Ary.Asm.tiPure4)
    (hTi1 : ∀ x, (iB x).Ti1 = Lvm6.Inner4Ary.Asm.tiLeaf4Copy1)
    (hpwA : ∀ x, (iB x).pwA = Lvm6.PhB.pwAOf Lvm6.Inner4Ary.Asm.tiPure4 x)
    (hpwB : ∀ x, (iB x).pwB = Lvm6.PhB.pwBOf Lvm6.Inner4Ary.Asm.tiLeaf4Copy1 x)
    (hacc : ∀ x, (iB x).acc = x.accIn)
    (hP : ∀ r, evPair r = (ev0 r, ev1 r))
    (hG : ∀ γ rxy, evPairG γ rxy = (phiG4F ev0 γ rxy, phiG4F ev1 γ rxy)) :
    FBcBDPair evPair evPairG = FBc iB ev0 ev1 tyFfastB := by
  funext π acc
  unfold FBcBDPair FBc
  rw [fProgBDPair_eq iB ev0 ev1 evPair evPairG hTi0 hTi1 hpwA hpwB hacc hP hG, fProgBB_eq]
  rfl

end DirectDot7

end Lvm6.Subfield32.Fast
