-- Fast specialized shape-B verifier (`FBcB` and factored terminal inner product `FBcBD`,
-- `A3b`: `M_32 = 22` / `M = 21`, `[26, 26, 25]`, `q = [21, 15, 13]`, `256 B` `2p` L0,
-- `7,168`-row `080` `D = 4, S = 6` sponge, `Phi_two` (`Ti0` + `Ti1`), `W = h31` `E(13)`,
-- `4 × 8` `Ring32`, zero `p_B`, zero `y_B`).
import Lvm6VTwBFast
import Subfield32TwinVTwBF

set_option autoImplicit false

namespace Lvm6.Subfield32.Fast
open Lvm6.V
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V Lvm.Typed Lvm.Loop Lvm.M3
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ty (TInst6 phiVarsE gTau gZero gGamma gWire gKappa selBitsE)
open Lvm6.Tower32 (FrobBundleF32 liftTowerF frobCombineF betaFE2 invOnePlusGFE2 frobFE2 invFrobFE2 tau32FE2 sigma32FK)
open Finset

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
  fMidBWS 360020506274909 (2 ^ 64) 1016884870461 248372323717621 32 0 15 6 26 25 5 21 4 true
    (fMidBWS 360231628976896 (2 ^ 64) 593511542529 393163008025943 32 1 11 4 25 24 3 16 5 false
      (fFinBBWS 365410141677077 30665986917526 2 4 24 5 14 2 8))
    (fun y => f ((padFB y).drop 6 ++ (padFB y).take 6)) v

theorem fWhirPBB_eq : fWhirPBB = fWhirPB := by
  funext f v
  simp only [fWhirPBB, fWhirPB, fLB1, fMidBWS_eq, fFinBBWS_eq]

def fRestBB (i : ProgB.InstB) (ev0 ev1 : List FE2 → FE2) (tyF : OutBF → List FClaim)
    (c0 c1 : FClaim) : VF Bool :=
  VF.bind fSpongeBodyBB fun s =>
  VF.bind (fTypedProgBB i.Ti0 i.Ti1 ev0 ev1 i.pwA i.pwB (i.acc.1.map FE2.ofE2, FE2.ofE2 i.acc.2)) fun o =>
  VF.bind (fFrobEndB s.1 o) fun fb =>
  VF.guard (decide (1 + (c0 :: c1 :: (s.2 ++ tyF o)).length ≤ P17B.J₀))
    (VF.bind (fRingPhaseBB P17B fb (c0 :: c1 :: (s.2 ++ tyF o))) fun cl => fWhirPBB cl.f cl.v)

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

/-! ## Fast factored terminal inner product `directDot8` (`V_16 << 64 ms`) -/

section DirectDot8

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

/-- Specification of the terminal 256-point dot product on `lo ++ cubePtF 8 j ++ hi` (`22` vars). -/
def dot8 (f : List FE2 → FE2) (lo hi s : List FE2) : FE2 :=
  sumR (fun j => f (lo ++ cubePtF 8 j ++ hi) * s.getD j 0) 256

/-- Terminal 256-point dot product on `lo7 ++ cubePtF 8 j ++ hi` (`21` `K`-vars, after factoring `liftTowerF`). -/
def dot8_21 (f : List FE2 → FE2) (lo7 hi s : List FE2) : FE2 :=
  sumR (fun j => f (lo7 ++ cubePtF 8 j ++ hi) * s.getD j 0) 256

private theorem sumR_add_fn (f g : ℕ → FE2) : ∀ n, sumR (fun j => f j + g j) n = sumR f n + sumR g n
  | 0 => by simp [sumR]
  | n + 1 => by rw [sumR, sumR, sumR, sumR_add_fn f g n]; ring

private theorem sumR_mul_left (c : FE2) (f : ℕ → FE2) : ∀ n, sumR (fun j => c * f j) n = c * sumR f n
  | 0 => by simp [sumR]
  | n + 1 => by rw [sumR, sumR, sumR_mul_left c f n, mul_add]

private theorem sumR_zero' : ∀ n, sumR (fun _ => (0 : FE2)) n = 0
  | 0 => rfl
  | n + 1 => by rw [sumR, sumR_zero' n, add_zero]

private theorem dot8_add (f g : List FE2 → FE2) (lo hi s : List FE2) :
    dot8 (fun x => f x + g x) lo hi s = dot8 f lo hi s + dot8 g lo hi s := by
  unfold dot8
  have h : (fun j => (f (lo ++ cubePtF 8 j ++ hi) + g (lo ++ cubePtF 8 j ++ hi)) * s.getD j 0) =
      fun j => f (lo ++ cubePtF 8 j ++ hi) * s.getD j 0 + g (lo ++ cubePtF 8 j ++ hi) * s.getD j 0 :=
    funext fun j => add_mul _ _ _
  rw [h, sumR_add_fn]

private theorem dot8_mul_left (c : FE2) (f : List FE2 → FE2) (lo hi s : List FE2) :
    dot8 (fun x => c * f x) lo hi s = c * dot8 f lo hi s := by
  unfold dot8
  have h : (fun j => c * f (lo ++ cubePtF 8 j ++ hi) * s.getD j 0) =
      fun j => c * (f (lo ++ cubePtF 8 j ++ hi) * s.getD j 0) :=
    funext fun j => mul_assoc _ _ _
  rw [h, sumR_mul_left]

private theorem dot8_congr {f g : List FE2 → FE2} {lo hi s : List FE2}
    (h : ∀ j < 256, f (lo ++ cubePtF 8 j ++ hi) = g (lo ++ cubePtF 8 j ++ hi)) :
    dot8 f lo hi s = dot8 g lo hi s :=
  sumR_congr' _ _ 256 fun j hj => by rw [h j hj]

private theorem dot8_21_add (f g : List FE2 → FE2) (lo7 hi s : List FE2) :
    dot8_21 (fun x => f x + g x) lo7 hi s = dot8_21 f lo7 hi s + dot8_21 g lo7 hi s := by
  unfold dot8_21
  have h : (fun j => (f (lo7 ++ cubePtF 8 j ++ hi) + g (lo7 ++ cubePtF 8 j ++ hi)) * s.getD j 0) =
      fun j => f (lo7 ++ cubePtF 8 j ++ hi) * s.getD j 0 + g (lo7 ++ cubePtF 8 j ++ hi) * s.getD j 0 :=
    funext fun j => add_mul _ _ _
  rw [h, sumR_add_fn]

private theorem dot8_21_mul_left (c : FE2) (f : List FE2 → FE2) (lo7 hi s : List FE2) :
    dot8_21 (fun x => c * f x) lo7 hi s = c * dot8_21 f lo7 hi s := by
  unfold dot8_21
  have h : (fun j => c * f (lo7 ++ cubePtF 8 j ++ hi) * s.getD j 0) =
      fun j => c * (f (lo7 ++ cubePtF 8 j ++ hi) * s.getD j 0) :=
    funext fun j => mul_assoc _ _ _
  rw [h, sumR_mul_left]

private theorem dot8_21_congr {f g : List FE2 → FE2} {lo7 hi s : List FE2}
    (h : ∀ j < 256, f (lo7 ++ cubePtF 8 j ++ hi) = g (lo7 ++ cubePtF 8 j ++ hi)) :
    dot8_21 f lo7 hi s = dot8_21 g lo7 hi s :=
  sumR_congr' _ _ 256 fun j hj => by rw [h j hj]

private theorem dot8_21_sumRangeFE2 (n : ℕ) (F : ℕ → List FE2 → FE2) (lo7 hi s : List FE2) :
    dot8_21 (fun x => sumRangeFE2 n fun i => F i x) lo7 hi s = sumRangeFE2 n fun i => dot8_21 (F i) lo7 hi s := by
  simp only [sumRangeFE2_eq, dot8_21, sumR_eq_sum']
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]

private theorem dot8_21_list_sum {α : Type} (xs : List α) (F : α → List FE2 → FE2) (lo7 hi s : List FE2) :
    dot8_21 (fun x => (xs.map fun a => F a x).sum) lo7 hi s = (xs.map fun a => dot8_21 (F a) lo7 hi s).sum := by
  induction xs with
  | nil =>
    simp only [List.map_nil, List.sum_nil, dot8_21, zero_mul]
    exact sumR_zero' 256
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [dot8_21_add, ih]

private theorem dot8_liftTowerF (c : FClaim) (lo hi s : List FE2) (hlo : lo.length = 8) :
    dot8 (liftTowerF c).f lo hi s = m2B (1 + betaFE2 + lo.headD 0) (dot8_21 c.f lo.tail hi s) := by
  cases lo with
  | nil => simp at hlo
  | cons x0 lo7 =>
    simp only [liftTowerF, dot8, dot8_21, List.cons_append, List.headD_cons, List.tail_cons, m2B_mul]
    rw [← sumR_mul_left]
    refine sumR_congr' _ _ 256 fun j _ => by ring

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

private theorem padFB_of_len22 (y : List FE2) (hy : y.length = 22) : padFB y = y := by
  apply List.ext_getElem (by simp [padFB, hy])
  intro i hi _
  simp only [padFB, List.getElem_ofFn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  rfl

private theorem getD_toArray (s : List FE2) (i : ℕ) : s.toArray.getD i 0 = s.getD i 0 := by
  rw [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, ← Array.getElem?_toList]

private theorem getD_ofFn {α : Type} (n : ℕ) (f : Fin n → α) (d : α) (i : ℕ) (hi : i < n) :
    (Array.ofFn (n := n) f).getD i d = f ⟨i, hi⟩ := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp [hi]), Array.getElem_ofFn]; rfl

/-! ### Zero-allocation register-only Array MLE/Nov folds & `foldHalve` -/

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

def mleFold8 (y : List FE2) (sA : Array FE2) : FE2 :=
  let (y0, r1) := match y with | a :: t => (a, t) | [] => (0, [])
  let (y1, r2) := match r1 with | a :: t => (a, t) | [] => (0, [])
  let (y2, r3) := match r2 with | a :: t => (a, t) | [] => (0, [])
  let (y3, r4) := match r3 with | a :: t => (a, t) | [] => (0, [])
  let (y4, r5) := match r4 with | a :: t => (a, t) | [] => (0, [])
  let (y5, r6) := match r5 with | a :: t => (a, t) | [] => (0, [])
  let (y6, r7) := match r6 with | a :: t => (a, t) | [] => (0, [])
  let y7 := match r7 with | a :: _ => a | [] => 0
  let p0 := mleStep y4 (mleFold4 y0 y1 y2 y3 0 sA) (mleFold4 y0 y1 y2 y3 16 sA)
  let p1 := mleStep y4 (mleFold4 y0 y1 y2 y3 32 sA) (mleFold4 y0 y1 y2 y3 48 sA)
  let q0 := mleStep y5 p0 p1
  let p2 := mleStep y4 (mleFold4 y0 y1 y2 y3 64 sA) (mleFold4 y0 y1 y2 y3 80 sA)
  let p3 := mleStep y4 (mleFold4 y0 y1 y2 y3 96 sA) (mleFold4 y0 y1 y2 y3 112 sA)
  let q1 := mleStep y5 p2 p3
  let r0 := mleStep y6 q0 q1
  let p4 := mleStep y4 (mleFold4 y0 y1 y2 y3 128 sA) (mleFold4 y0 y1 y2 y3 144 sA)
  let p5 := mleStep y4 (mleFold4 y0 y1 y2 y3 160 sA) (mleFold4 y0 y1 y2 y3 176 sA)
  let q2 := mleStep y5 p4 p5
  let p6 := mleStep y4 (mleFold4 y0 y1 y2 y3 192 sA) (mleFold4 y0 y1 y2 y3 208 sA)
  let p7 := mleStep y4 (mleFold4 y0 y1 y2 y3 224 sA) (mleFold4 y0 y1 y2 y3 240 sA)
  let q3 := mleStep y5 p6 p7
  let r1 := mleStep y6 q2 q3
  mleStep y7 r0 r1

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

private theorem mleFold8_eq (y : List FE2) (sA : Array FE2) :
    mleFold8 y sA = mleFoldA y 8 0 sA := by
  have htail : ∀ (l : List FE2) (k : ℕ), l.tail.getD k 0 = l.getD (k + 1) 0 := fun l k => by
    cases l <;> rfl
  have hstep : ∀ k off, mleFoldA y (k + 1) off sA =
      mleStep (y.getD k 0) (mleFoldA y k off sA) (mleFoldA y k (off + (1 <<< k)) sA) :=
    fun _ _ => by simp only [mleFoldA, mleStep, fe2_sub_eq_add']
  unfold mleFold8
  dsimp only
  simp only [show ∀ l : List FE2, (match l with | a :: t => (a, t) | [] => ((0 : FE2), [])).1 = l.getD 0 0 from
      fun l => by cases l <;> rfl,
    show ∀ l : List FE2, (match l with | a :: t => (a, t) | [] => ((0 : FE2), [])).2 = l.tail from
      fun l => by cases l <;> rfl,
    show ∀ l : List FE2, (match l with | a :: _ => a | [] => (0 : FE2)) = l.getD 0 0 from
      fun l => by cases l <;> rfl,
    htail, Nat.reduceAdd, mleFold4_eq,
    hstep 7, hstep 6, hstep 5, hstep 4,
    show (1 <<< 4 : ℕ) = 16 from rfl, show (1 <<< 5 : ℕ) = 32 from rfl,
    show (1 <<< 6 : ℕ) = 64 from rfl, show (1 <<< 7 : ℕ) = 128 from rfl,
    Nat.zero_add]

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

def novFold4 (w0 w1 w2 w3 : FK) (off : ℕ) (sA : Array FE2) : FE2 :=
  let a0 := sA.getD off 0 + FE2.mulK (sA.getD (off + 1) 0) w0
  let a1 := sA.getD (off + 2) 0 + FE2.mulK (sA.getD (off + 3) 0) w0
  let b0 := a0 + FE2.mulK a1 w1
  let a2 := sA.getD (off + 4) 0 + FE2.mulK (sA.getD (off + 5) 0) w0
  let a3 := sA.getD (off + 6) 0 + FE2.mulK (sA.getD (off + 7) 0) w0
  let b1 := a2 + FE2.mulK a3 w1
  let c0 := b0 + FE2.mulK b1 w2
  let a4 := sA.getD (off + 8) 0 + FE2.mulK (sA.getD (off + 9) 0) w0
  let a5 := sA.getD (off + 10) 0 + FE2.mulK (sA.getD (off + 11) 0) w0
  let b2 := a4 + FE2.mulK a5 w1
  let a6 := sA.getD (off + 12) 0 + FE2.mulK (sA.getD (off + 13) 0) w0
  let a7 := sA.getD (off + 14) 0 + FE2.mulK (sA.getD (off + 15) 0) w0
  let b3 := a6 + FE2.mulK a7 w1
  let c1 := b2 + FE2.mulK b3 w2
  c0 + FE2.mulK c1 w3

def novFold8 (W : List FK) (sA : Array FE2) : FE2 :=
  let (w0, r1) := match W with | a :: t => (a, t) | [] => (0, [])
  let (w1, r2) := match r1 with | a :: t => (a, t) | [] => (0, [])
  let (w2, r3) := match r2 with | a :: t => (a, t) | [] => (0, [])
  let (w3, r4) := match r3 with | a :: t => (a, t) | [] => (0, [])
  let (w4, r5) := match r4 with | a :: t => (a, t) | [] => (0, [])
  let (w5, r6) := match r5 with | a :: t => (a, t) | [] => (0, [])
  let (w6, r7) := match r6 with | a :: t => (a, t) | [] => (0, [])
  let w7 := match r7 with | a :: _ => a | [] => 0
  let p0 := novFold4 w0 w1 w2 w3 0 sA + FE2.mulK (novFold4 w0 w1 w2 w3 16 sA) w4
  let p1 := novFold4 w0 w1 w2 w3 32 sA + FE2.mulK (novFold4 w0 w1 w2 w3 48 sA) w4
  let q0 := p0 + FE2.mulK p1 w5
  let p2 := novFold4 w0 w1 w2 w3 64 sA + FE2.mulK (novFold4 w0 w1 w2 w3 80 sA) w4
  let p3 := novFold4 w0 w1 w2 w3 96 sA + FE2.mulK (novFold4 w0 w1 w2 w3 112 sA) w4
  let q1 := p2 + FE2.mulK p3 w5
  let r0 := q0 + FE2.mulK q1 w6
  let p4 := novFold4 w0 w1 w2 w3 128 sA + FE2.mulK (novFold4 w0 w1 w2 w3 144 sA) w4
  let p5 := novFold4 w0 w1 w2 w3 160 sA + FE2.mulK (novFold4 w0 w1 w2 w3 176 sA) w4
  let q2 := p4 + FE2.mulK p5 w5
  let p6 := novFold4 w0 w1 w2 w3 192 sA + FE2.mulK (novFold4 w0 w1 w2 w3 208 sA) w4
  let p7 := novFold4 w0 w1 w2 w3 224 sA + FE2.mulK (novFold4 w0 w1 w2 w3 240 sA) w4
  let q3 := p6 + FE2.mulK p7 w5
  let r1 := q2 + FE2.mulK q3 w6
  r0 + FE2.mulK r1 w7

def novFoldA (W : List FK) : ℕ → ℕ → Array FE2 → FE2
  | 0, off, sA => sA.getD off 0
  | k + 1, off, sA =>
    novFoldA W k off sA + FE2.mulK (novFoldA W k (off + (1 <<< k)) sA) (W.getD k 0)

private theorem novFold4_eq (W : List FK) (off : ℕ) (sA : Array FE2) :
    novFold4 (W.getD 0 0) (W.getD 1 0) (W.getD 2 0) (W.getD 3 0) off sA = novFoldA W 4 off sA := by
  simp only [novFold4, novFoldA,
    show (1 <<< 0 : ℕ) = 1 from rfl, show (1 <<< 1 : ℕ) = 2 from rfl,
    show (1 <<< 2 : ℕ) = 4 from rfl, show (1 <<< 3 : ℕ) = 8 from rfl, Nat.add_assoc]

private theorem novFold8_eq (W : List FK) (sA : Array FE2) :
    novFold8 W sA = novFoldA W 8 0 sA := by
  have htail : ∀ (l : List FK) (k : ℕ), l.tail.getD k 0 = l.getD (k + 1) 0 := fun l k => by
    cases l <;> rfl
  have hstep : ∀ k off, novFoldA W (k + 1) off sA =
      novFoldA W k off sA + FE2.mulK (novFoldA W k (off + (1 <<< k)) sA) (W.getD k 0) :=
    fun _ _ => rfl
  unfold novFold8
  dsimp only
  simp only [show ∀ l : List FK, (match l with | a :: t => (a, t) | [] => ((0 : FK), [])).1 = l.getD 0 0 from
      fun l => by cases l <;> rfl,
    show ∀ l : List FK, (match l with | a :: t => (a, t) | [] => ((0 : FK), [])).2 = l.tail from
      fun l => by cases l <;> rfl,
    show ∀ l : List FK, (match l with | a :: _ => a | [] => (0 : FK)) = l.getD 0 0 from
      fun l => by cases l <;> rfl,
    htail, Nat.reduceAdd, novFold4_eq,
    hstep 7, hstep 6, hstep 5, hstep 4,
    show (1 <<< 4 : ℕ) = 16 from rfl, show (1 <<< 5 : ℕ) = 32 from rfl,
    show (1 <<< 6 : ℕ) = 64 from rfl, show (1 <<< 7 : ℕ) = 128 from rfl,
    Nat.zero_add]

theorem novFoldA_eq (W : List FK) : ∀ (k off : ℕ) (s : List FE2),
    novFoldA W k off s.toArray = novFoldB W k (s.drop off)
  | 0, off, s => getD_toArray_eq_headD_drop s off
  | k + 1, off, s => by
    rw [novFoldA, novFoldB, novFoldA_eq W k off s, novFoldA_eq W k (off + (1 <<< k)) s,
      List.drop_drop, Nat.add_comm]

/-! ### Glue dot products (`eqLF` and `colGoB` over `pre ++ cubePtF 8 j`) -/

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

/-- Factored `glueFB2` terminal dot product (L0: `a = 8, t = 21`; L1: `a = 4, t = 15`). -/
def glueDot8 (a t : ℕ) (zv : List FE2) (lam : FE2) (pk : ℕ → ℕ) (pre : List FE2) (sA : Array FE2) : FE2 :=
  let e1 := m2B (eqLFB a zv pre) (mleFold8 (zv.drop a) sA)
  let e2 := m2B (eqLFB a (zv.drop (a + 8)) pre) (mleFold8 ((zv.drop (a + 8)).drop a) sA)
  let cols := (psumB lam (fun k =>
    let W := nwFH (kOfNat (pk k))
    m2B (colGoB a W pre) (novFold8 (W.drop a) sA)) t).1
  m2B lam e1 + m2B (m2B lam lam) e2 + m2B lam cols

theorem glueDot8_eq (a t : ℕ) (φ : List FE2 → FE2) (zv : List FE2) (lam : FE2) (pk : ℕ → ℕ)
    (pre s : List FE2) (hpre : pre.length = a) :
    directDotB (fun y => glueFB2 (a + 7) t φ zv lam pk (pre ++ y)) s 8 =
      directDotB (fun y => φ (pre ++ y)) s 8 + glueDot8 a t zv lam pk pre s.toArray := by
  have ha8 : a + 7 + 1 = a + 8 := by omega
  simp only [directDotB, m2B_mul, glueFB2, ha8]
  have hsplit : (fun j => (φ (pre ++ cubePtF 8 j) + lam * eqLF (a + 8) zv (pre ++ cubePtF 8 j) +
      lam * lam * eqLF (a + 8) (zv.drop (a + 8)) (pre ++ cubePtF 8 j) +
      lam * (psum lam (fun k => colGoB (a + 8) (nwFH (kOfNat (pk k))) (pre ++ cubePtF 8 j)) t).1) * s.getD j 0) =
      fun j => (φ (pre ++ cubePtF 8 j) * s.getD j 0 +
        lam * (eqLF (a + 8) zv (pre ++ cubePtF 8 j) * s.getD j 0)) +
        (lam * lam * (eqLF (a + 8) (zv.drop (a + 8)) (pre ++ cubePtF 8 j) * s.getD j 0) +
        lam * ((psum lam (fun k => colGoB (a + 8) (nwFH (kOfNat (pk k))) (pre ++ cubePtF 8 j)) t).1 * s.getD j 0)) :=
    funext fun j => by ring
  rw [hsplit, sumR_add_fn, sumR_add_fn, sumR_add_fn, sumR_mul_left, sumR_mul_left, sumR_mul_left]
  have heq1 : sumR (fun j => eqLF (a + 8) zv (pre ++ cubePtF 8 j) * s.getD j 0) (2 ^ 8) =
      eqLF a zv pre * mleFold8 (zv.drop a) s.toArray := by
    rw [mleFold8_eq, mleFoldA_eq, List.drop_zero, mleFoldB_eq]
    have h1 : (fun j => eqLF (a + 8) zv (pre ++ cubePtF 8 j) * s.getD j 0) =
        fun j => eqLF a zv pre * (s.getD j 0 * eqBitsF 8 j (zv.drop a)) :=
      funext fun j => by rw [eqLF_append a 8 zv pre _ hpre, eqLF_cubePtF]; ring
    rw [h1, sumR_mul_left]
  have heq2 : sumR (fun j => eqLF (a + 8) (zv.drop (a + 8)) (pre ++ cubePtF 8 j) * s.getD j 0) (2 ^ 8) =
      eqLF a (zv.drop (a + 8)) pre * mleFold8 ((zv.drop (a + 8)).drop a) s.toArray := by
    rw [mleFold8_eq, mleFoldA_eq, List.drop_zero, mleFoldB_eq]
    have h2 : (fun j => eqLF (a + 8) (zv.drop (a + 8)) (pre ++ cubePtF 8 j) * s.getD j 0) =
        fun j => eqLF a (zv.drop (a + 8)) pre * (s.getD j 0 * eqBitsF 8 j ((zv.drop (a + 8)).drop a)) :=
      funext fun j => by rw [eqLF_append a 8 (zv.drop (a + 8)) pre _ hpre, eqLF_cubePtF]; ring
    rw [h2, sumR_mul_left]
  have hcol : sumR (fun j => (psum lam (fun k => colGoB (a + 8) (nwFH (kOfNat (pk k))) (pre ++ cubePtF 8 j)) t).1 * s.getD j 0) (2 ^ 8) =
      (psumB lam (fun k => m2B (colGoB a (nwFH (kOfNat (pk k))) pre) (novFold8 ((nwFH (kOfNat (pk k))).drop a) s.toArray)) t).1 := by
    rw [psumB_eq, (psum_linear lam (fun k j => colGoB (a + 8) (nwFH (kOfNat (pk k))) (pre ++ cubePtF 8 j)) s (2 ^ 8) t).1]
    refine congrArg (fun f => (psum lam f t).1) (funext fun k => ?_)
    rw [m2B_mul, novFold8_eq, novFoldA_eq, List.drop_zero, novFoldB_eq]
    have hk : (fun j => colGoB (a + 8) (nwFH (kOfNat (pk k))) (pre ++ cubePtF 8 j) * s.getD j 0) =
        fun j => colGoB a (nwFH (kOfNat (pk k))) pre * (s.getD j 0 * FE2.ofK (novN ((nwFH (kOfNat (pk k))).drop a) j 8)) :=
      funext fun j => by rw [colGoB_append a 8 _ pre _ hpre, colGoB_cubePtF]; ring
    rw [hk, sumR_mul_left]
  rw [heq1, heq2, hcol]
  simp only [glueDot8, eqLFB_eq, m2B_mul]
  ring

/-! ### `pcDot8` (22 vars) and `pcDot8_21` (21 vars) -/

private theorem eqPtFB_append : ∀ (p x y : List FE2), p.length ≥ x.length →
    eqPtFB p (x ++ y) = eqPtFB (p.take x.length) x * eqPtFB (p.drop x.length) y
  | _, [], _, _ => by simp [eqPtFB]
  | [], _ :: _, _, h => by simp at h
  | a :: p, b :: x, y, h => by
    simp only [List.cons_append, eqPtFB, m2B_mul, List.length_cons, List.take_succ_cons, List.drop_succ_cons]
    rw [eqPtFB_append p x y (by simpa using h), mul_assoc]

def pcDot8 (p lo hi : List FE2) (sA : Array FE2) : FE2 :=
  m2B (m2B (eqPtFB (p.take 8) lo) (eqPtFB (p.drop 16) hi)) (mleFold8 ((p.drop 8).take 8) sA)

theorem pcDot8_eq (p lo hi s : List FE2) (hp : p.length = 22) (hlo : lo.length = 8) (_hhi : hi.length = 6) :
    pcDot8 p lo hi s.toArray = dot8 (fun x => eqPtFB p x) lo hi s := by
  unfold pcDot8 dot8
  rw [m2B_mul, m2B_mul, mleFold8_eq, mleFoldA_eq, List.drop_zero, mleFoldB_eq, ← sumR_mul_left]
  refine sumR_congr' _ _ 256 fun j _ => ?_
  dsimp only
  have h1 : eqPtFB p (lo ++ (cubePtF 8 j ++ hi)) =
      eqPtFB (p.take 8) lo * eqPtFB ((p.drop 8).take 8) (cubePtF 8 j) * eqPtFB (p.drop 16) hi := by
    rw [eqPtFB_append p lo _ (by omega), hlo,
      eqPtFB_append (p.drop 8) (cubePtF 8 j) hi (by simp [cubePtF_length, hp]),
      cubePtF_length, List.drop_drop, mul_assoc]
  rw [List.append_assoc, h1, eqPtFB_cubePtF 8 j ((p.drop 8).take 8) (by simp [hp])]
  ring

def pcDot8Safe (p lo hi s : List FE2) (sA : Array FE2) : FE2 :=
  if p.length = 22 then pcDot8 p lo hi sA else dot8 (fun x => eqPtFB p x) lo hi s

theorem pcDot8Safe_eq (p lo hi s : List FE2) (hlo : lo.length = 8) (hhi : hi.length = 6) :
    pcDot8Safe p lo hi s s.toArray = dot8 (fun x => eqPtFB p x) lo hi s := by
  unfold pcDot8Safe
  split_ifs with hp
  · exact pcDot8_eq p lo hi s hp hlo hhi
  · rfl

def pcDot8_21 (p lo7 hi : List FE2) (sA : Array FE2) : FE2 :=
  m2B (m2B (eqPtFB (p.take 7) lo7) (eqPtFB (p.drop 15) hi)) (mleFold8 ((p.drop 7).take 8) sA)

theorem pcDot8_21_eq (p lo7 hi s : List FE2) (hp : p.length = 21) (hlo : lo7.length = 7) (_hhi : hi.length = 6) :
    pcDot8_21 p lo7 hi s.toArray = dot8_21 (fun x => eqPtFB p x) lo7 hi s := by
  unfold pcDot8_21 dot8_21
  rw [m2B_mul, m2B_mul, mleFold8_eq, mleFoldA_eq, List.drop_zero, mleFoldB_eq, ← sumR_mul_left]
  refine sumR_congr' _ _ 256 fun j _ => ?_
  dsimp only
  have h1 : eqPtFB p (lo7 ++ (cubePtF 8 j ++ hi)) =
      eqPtFB (p.take 7) lo7 * eqPtFB ((p.drop 7).take 8) (cubePtF 8 j) * eqPtFB (p.drop 15) hi := by
    rw [eqPtFB_append p lo7 _ (by omega), hlo,
      eqPtFB_append (p.drop 7) (cubePtF 8 j) hi (by simp [cubePtF_length, hp]),
      cubePtF_length, List.drop_drop, mul_assoc]
  rw [List.append_assoc, h1, eqPtFB_cubePtF 8 j ((p.drop 7).take 8) (by simp [hp])]
  ring

/-! ### `frobDot8`: Direct-Frobenius `SP + μ·W` 32-conjugate `4×8` bundle dot product -/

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

private theorem frobFE2_eqMask7 (k : ℕ) (a b : List FE2) :
    frobFE2 k (eqMask7 a b) = eqMask7 (a.map (frobFE2 k)) (b.map (frobFE2 k)) := by
  unfold eqMask7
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

private theorem arrMap_frob_invFrob (k : ℕ) (a : Array FE2) :
    (a.map (invFrobFE2 k)).map (frobFE2 k) = a := by
  apply Array.ext'
  simp only [Array.toList_map, map_frob_invFrob]

@[inline] def mleFold3 (y0 y1 y2 : FE2) (off : ℕ) (sA : Array FE2) : FE2 :=
  let a0 := mleStep y0 (sA.getD off 0) (sA.getD (off + 1) 0)
  let a1 := mleStep y0 (sA.getD (off + 2) 0) (sA.getD (off + 3) 0)
  let b0 := mleStep y1 a0 a1
  let a2 := mleStep y0 (sA.getD (off + 4) 0) (sA.getD (off + 5) 0)
  let a3 := mleStep y0 (sA.getD (off + 6) 0) (sA.getD (off + 7) 0)
  let b1 := mleStep y1 a2 a3
  mleStep y2 b0 b1

private theorem mleFold3_eq (y : List FE2) (off : ℕ) (sA : Array FE2) :
    mleFold3 (y.getD 0 0) (y.getD 1 0) (y.getD 2 0) off sA = mleFoldA y 3 off sA := by
  simp only [mleFold3, mleFoldA, mleStep, fe2_sub_eq_add',
    show (1 <<< 0 : ℕ) = 1 from rfl, show (1 <<< 1 : ℕ) = 2 from rfl,
    show (1 <<< 2 : ℕ) = 4 from rfl, Nat.add_assoc]

def sigArr0 (lo0 : FE2) : Array FE2 :=
  Array.ofFn (n := 64) fun z =>
    FE2.mulK (1 + lo0) (sigma32FK 0 z.1) + FE2.mulK lo0 (sigma32FK 1 z.1)

def tau13Arr0 : Array FE2 :=
  Array.ofFn (n := 13) fun b => tau32FE2 ⟨b.1, by omega⟩

def spStepDot8 (slotOff : ℕ) (ptLo7 : List FE2) (y0 y1 y2 : FE2) (eqXHi eqSeg wtArr : Array FE2)
    (loK : List FE2) (hiTabK sKA sigK : Array FE2) : FE2 :=
  let eLo7 := eqPtFB ptLo7 loK.tail
  let sFold := Array.ofFn (n := 4) fun s2 =>
    sumRangeFE2 7 fun xHi =>
      m2B (eqXHi.getD xHi 0) (mleFold3 y0 y1 y2 (64 * s2.1 + 8 * xHi) sKA)
  let mArr := Array.ofFn (n := 25) fun l =>
    sumRangeFE2 6 fun m =>
      let o := slotOff + 25 * m + l.1
      m2B (eqSeg.getD m 0) (m2B (hiTabK.getD (o / 4) 0) (sFold.getD (o % 4) 0))
  m2B eLo7 (sumRangeFE2 25 fun l =>
    m2B (mArr.getD l 0) (sumRangeFE2 64 fun z =>
      m2B (wtArr.getD (64 * l + z) 0) (sigK.getD z 0)))

/-- Unreduced-`U6` `spStepDot8` using pre-prepared `wtP` (`1600`), `hiTabKP` (`64`), `sigKP` (`64`), and factored
`24`-entry `esP[4*m + s2] = eqSeg[m] * sFold[s2]` (cuts `mArr` from `300` `m2B`s to `24` `m2B`s + `150` `U6` muls). -/
def spStepDot8U6 (slotOff : ℕ) (ptLo7 : List FE2) (y0 y1 y2 : FE2) (eqXHi eqSeg : Array FE2)
    (wtP : Array GatherFactor) (loK : List FE2) (hiTabKP : Array GatherFactor) (sKA : Array FE2)
    (sigKP : Array GatherFactor) : FE2 :=
  let eLo7 := eqPtFB ptLo7 loK.tail
  let sFold := Array.ofFn (n := 4) fun s2 =>
    sumRangeFE2 7 fun xHi =>
      m2B (eqXHi.getD xHi 0) (mleFold3 y0 y1 y2 (64 * s2.1 + 8 * xHi) sKA)
  let esP := Array.ofFn (n := 24) fun idx =>
    prepareGatherFactor (m2B (eqSeg.getD (idx.1 / 4) 0) (sFold.getD (idx.1 % 4) 0))
  m2B eLo7 (sumU (fun l =>
    let mVal := sumU (fun m =>
      let o := slotOff + 25 * m + l
      multiplyGatherFactors (esP.getD (4 * m + o % 4) defaultGF) (hiTabKP.getD (o / 4) defaultGF)) 0 6
    let base := 64 * l
    m2U mVal (sumU (fun z =>
      multiplyGatherFactors (wtP.getD (base + z) defaultGF) (sigKP.getD z defaultGF)) 0 64)) 0 25)

private theorem list_range_sum_eq_finset {f : ℕ → FE2} : ∀ n, ((List.range n).map f).sum = ∑ z ∈ range n, f z
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      list_range_sum_eq_finset n, Finset.sum_range_succ]

private theorem spStepDot8U6_eq (slotOff : ℕ) (hoff : slotOff + 150 ≤ 256) (ptLo7 : List FE2) (y0 y1 y2 : FE2)
    (eqXHi eqSeg wtArr : Array FE2) (loK : List FE2) (hiTabK sKA sigK : Array FE2) :
    spStepDot8U6 slotOff ptLo7 y0 y1 y2 eqXHi eqSeg (prepareGather 1600 fun i => wtArr.getD i 0)
        loK (prepareGather 64 fun q => hiTabK.getD q 0) sKA (prepareGather 64 fun z => sigK.getD z 0) =
      spStepDot8 slotOff ptLo7 y0 y1 y2 eqXHi eqSeg wtArr loK hiTabK sKA sigK := by
  have hw : ∀ l < 25, ∀ z < 64,
      (prepareGather 1600 fun i => wtArr.getD i 0).getD (64 * l + z) defaultGF =
        prepareGatherFactor (wtArr.getD (64 * l + z) 0) := fun l hl z hz => by
    have hlt : 64 * l + z < (prepareGather 1600 fun i => wtArr.getD i 0).size := by simp [prepareGather]; omega
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt, Option.getD_some]
    simp only [prepareGather, Array.getElem_ofFn]
  have hs : ∀ z < 64,
      (prepareGather 64 fun z => sigK.getD z 0).getD z defaultGF =
        prepareGatherFactor (sigK.getD z 0) := fun z hz => by
    have hlt : z < (prepareGather 64 fun z => sigK.getD z 0).size := by simp [prepareGather]; omega
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt, Option.getD_some]
    simp only [prepareGather, Array.getElem_ofFn]
  have hh : ∀ q < 64,
      (prepareGather 64 fun q => hiTabK.getD q 0).getD q defaultGF =
        prepareGatherFactor (hiTabK.getD q 0) := fun q hq => by
    have hlt : q < (prepareGather 64 fun q => hiTabK.getD q 0).size := by simp [prepareGather]; omega
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt, Option.getD_some]
    simp only [prepareGather, Array.getElem_ofFn]
  unfold spStepDot8U6 spStepDot8
  dsimp only
  set sFold := Array.ofFn (n := 4) fun s2 : Fin 4 =>
    sumRangeFE2 7 fun xHi => m2B (eqXHi.getD xHi 0) (mleFold3 y0 y1 y2 (64 * s2.1 + 8 * xHi) sKA)
  set esP := Array.ofFn (n := 24) fun idx : Fin 24 =>
    prepareGatherFactor (m2B (eqSeg.getD (idx.1 / 4) 0) (sFold.getD (idx.1 % 4) 0))
  refine congrArg (m2B _) ?_
  rw [sumU_eq, Nat.sub_zero, ← List.range_eq_range', list_range_sum_eq_finset, sumRangeFE2_eq]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' : l < 25 := Finset.mem_range.mp hl
  rw [fin_m2U_eq, m2B_mul, getD_ofFn 25 _ 0 l hl']
  congr 1
  · rw [sumU_eq, Nat.sub_zero, ← List.range_eq_range', list_range_sum_eq_finset, sumRangeFE2_eq]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' : m < 6 := Finset.mem_range.mp hm
    have ho : slotOff + 25 * m + l < 256 := by omega
    have hidx : 4 * m + (slotOff + 25 * m + l) % 4 < 24 := by omega
    have hes : esP.getD (4 * m + (slotOff + 25 * m + l) % 4) defaultGF =
        prepareGatherFactor (m2B (eqSeg.getD m 0) (sFold.getD ((slotOff + 25 * m + l) % 4) 0)) := by
      rw [show esP.getD (4 * m + (slotOff + 25 * m + l) % 4) defaultGF =
          prepareGatherFactor (m2B (eqSeg.getD ((4 * m + (slotOff + 25 * m + l) % 4) / 4) 0)
            (sFold.getD ((4 * m + (slotOff + 25 * m + l) % 4) % 4) 0)) from getD_ofFn 24 _ defaultGF _ hidx]
      rw [show (4 * m + (slotOff + 25 * m + l) % 4) / 4 = m by omega,
        show (4 * m + (slotOff + 25 * m + l) % 4) % 4 = (slotOff + 25 * m + l) % 4 by omega]
    rw [hes, hh _ (by omega), multiplyGatherFactors_eq, fin_m2U_eq]
    simp only [m2B_mul]; ring
  · rw [sumU_eq, Nat.sub_zero, ← List.range_eq_range', list_range_sum_eq_finset, sumRangeFE2_eq]
    refine Finset.sum_congr rfl fun z hz => ?_
    have hz' : z < 64 := Finset.mem_range.mp hz
    rw [hw l hl' z hz', hs z hz', multiplyGatherFactors_eq, fin_m2U_eq, m2B_mul]

/-- Rank-1 factored `spStepDot8` for `wtArr = outerUGFArrB eqZ lA` using factored `esP` (`24` entries) and `U6` sums. -/
def spStepDot8Fact (slotOff : ℕ) (ptLo7 : List FE2) (y0 y1 y2 : FE2) (eqXHi eqSeg : Array FE2)
    (eqZP lAP : Array GatherFactor) (loK : List FE2) (hiTabKP : Array GatherFactor) (sKA : Array FE2)
    (sigKP : Array GatherFactor) : FE2 :=
  let eLo7 := eqPtFB ptLo7 loK.tail
  let sFold := Array.ofFn (n := 4) fun s2 =>
    sumRangeFE2 7 fun xHi =>
      m2B (eqXHi.getD xHi 0) (mleFold3 y0 y1 y2 (64 * s2.1 + 8 * xHi) sKA)
  let esP := Array.ofFn (n := 24) fun idx =>
    prepareGatherFactor (m2B (eqSeg.getD (idx.1 / 4) 0) (sFold.getD (idx.1 % 4) 0))
  let zDot := sumU (fun z => multiplyGatherFactors (eqZP.getD z defaultGF) (sigKP.getD z defaultGF)) 0 64
  let lDot := sumU (fun l =>
    let mVal := sumU (fun m =>
      let o := slotOff + 25 * m + l
      multiplyGatherFactors (esP.getD (4 * m + o % 4) defaultGF) (hiTabKP.getD (o / 4) defaultGF)) 0 6
    multiplyGatherFactors (prepareGatherFactor mVal) (lAP.getD l defaultGF)) 0 25
  m2B eLo7 (m2B lDot zDot)

private theorem spStepDot8Fact_eq (slotOff : ℕ) (hoff : slotOff + 150 ≤ 256) (ptLo7 : List FE2) (y0 y1 y2 : FE2)
    (eqXHi eqSeg eqZ lA : Array FE2) (loK : List FE2) (hiTabK sKA sigK : Array FE2) :
    spStepDot8Fact slotOff ptLo7 y0 y1 y2 eqXHi eqSeg
        (prepareGather 64 fun z => eqZ.getD z 0) (prepareGather 25 fun l => lA.getD l 0)
        loK (prepareGather 64 fun q => hiTabK.getD q 0) sKA (prepareGather 64 fun z => sigK.getD z 0) =
      spStepDot8 slotOff ptLo7 y0 y1 y2 eqXHi eqSeg (VBMulti.outerUGFArrB eqZ lA) loK hiTabK sKA sigK := by
  have hez : ∀ z < 64, (prepareGather 64 fun z => eqZ.getD z 0).getD z defaultGF = prepareGatherFactor (eqZ.getD z 0) :=
    fun z hz => by
      have hlt : z < (prepareGather 64 fun z => eqZ.getD z 0).size := by simp [prepareGather]; omega
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt, Option.getD_some]; simp [prepareGather]
  have hla : ∀ l < 25, (prepareGather 25 fun l => lA.getD l 0).getD l defaultGF = prepareGatherFactor (lA.getD l 0) :=
    fun l hl => by
      have hlt : l < (prepareGather 25 fun l => lA.getD l 0).size := by simp [prepareGather]; omega
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt, Option.getD_some]; simp [prepareGather]
  have hs : ∀ z < 64, (prepareGather 64 fun z => sigK.getD z 0).getD z defaultGF = prepareGatherFactor (sigK.getD z 0) :=
    fun z hz => by
      have hlt : z < (prepareGather 64 fun z => sigK.getD z 0).size := by simp [prepareGather]; omega
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt, Option.getD_some]; simp [prepareGather]
  have hh : ∀ q < 64, (prepareGather 64 fun q => hiTabK.getD q 0).getD q defaultGF = prepareGatherFactor (hiTabK.getD q 0) :=
    fun q hq => by
      have hlt : q < (prepareGather 64 fun q => hiTabK.getD q 0).size := by simp [prepareGather]; omega
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt, Option.getD_some]; simp [prepareGather]
  unfold spStepDot8Fact spStepDot8
  dsimp only
  set sFold := Array.ofFn (n := 4) fun s2 : Fin 4 =>
    sumRangeFE2 7 fun xHi => m2B (eqXHi.getD xHi 0) (mleFold3 y0 y1 y2 (64 * s2.1 + 8 * xHi) sKA)
  set esP := Array.ofFn (n := 24) fun idx : Fin 24 =>
    prepareGatherFactor (m2B (eqSeg.getD (idx.1 / 4) 0) (sFold.getD (idx.1 % 4) 0))
  refine congrArg (m2B _) ?_
  rw [m2B_mul, sumU_eq, sumU_eq, Nat.sub_zero, Nat.sub_zero, ← List.range_eq_range', ← List.range_eq_range',
    list_range_sum_eq_finset, list_range_sum_eq_finset, sumRangeFE2_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' : l < 25 := Finset.mem_range.mp hl
  rw [hla l hl', multiplyGatherFactors_eq, fin_m2U_eq, getD_ofFn 25 _ 0 l hl', m2B_mul, mul_assoc]
  have hmEq : sumU (fun m => multiplyGatherFactors (esP.getD (4 * m + (slotOff + 25 * m + l) % 4) defaultGF)
        ((prepareGather 64 fun q => hiTabK.getD q 0).getD ((slotOff + 25 * m + l) / 4) defaultGF)) 0 6 =
      sumRangeFE2 6 fun m => m2B (eqSeg.getD m 0) (m2B (hiTabK.getD ((slotOff + 25 * m + l) / 4) 0)
        (sFold.getD ((slotOff + 25 * m + l) % 4) 0)) := by
    rw [sumU_eq, Nat.sub_zero, ← List.range_eq_range', list_range_sum_eq_finset, sumRangeFE2_eq]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' : m < 6 := Finset.mem_range.mp hm
    have ho : slotOff + 25 * m + l < 256 := by omega
    have hidx : 4 * m + (slotOff + 25 * m + l) % 4 < 24 := by omega
    have hes : esP.getD (4 * m + (slotOff + 25 * m + l) % 4) defaultGF =
        prepareGatherFactor (m2B (eqSeg.getD m 0) (sFold.getD ((slotOff + 25 * m + l) % 4) 0)) := by
      rw [show esP.getD (4 * m + (slotOff + 25 * m + l) % 4) defaultGF =
          prepareGatherFactor (m2B (eqSeg.getD ((4 * m + (slotOff + 25 * m + l) % 4) / 4) 0)
            (sFold.getD ((4 * m + (slotOff + 25 * m + l) % 4) % 4) 0)) from getD_ofFn 24 _ defaultGF _ hidx]
      rw [show (4 * m + (slotOff + 25 * m + l) % 4) / 4 = m by omega,
        show (4 * m + (slotOff + 25 * m + l) % 4) % 4 = (slotOff + 25 * m + l) % 4 by omega]
    rw [hes, hh _ (by omega), multiplyGatherFactors_eq, fin_m2U_eq]
    simp only [m2B_mul]; ring
  rw [hmEq]
  refine congrArg (HMul.hMul _) ?_
  rw [Finset.mul_sum, sumRangeFE2_eq]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hz' : z < 64 := Finset.mem_range.mp hz
  have hlt : 64 * l + z < 1600 := by omega
  have hw : (VBMulti.outerUGFArrB eqZ lA).getD (64 * l + z) 0 = eqZ.getD z 0 * lA.getD l 0 := by
    unfold VBMulti.outerUGFArrB
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range,
      ite_eq_left (by simpa [keccakBits] using hlt), Option.map_some, Option.getD_some, m2B_mul,
      show (64 * l + z) % 64 = z by omega, show (64 * l + z) / 64 = l by omega]
  rw [hez z hz', hs z hz', multiplyGatherFactors_eq, fin_m2U_eq, m2B_mul, hw]; ring

private theorem eqMask7_cubePtF3 (r3 : List FE2) (xHi : ℕ) (hxHi : xHi < 8) :
    eqMask7 r3 (cubePtF 3 xHi) = if xHi < 7 then eqAtF r3 xHi else 0 := by
  unfold eqMask7
  have hterm : ∀ u ∈ range 7, eqAtF r3 u * eqAtF (cubePtF 3 xHi) u =
      if u = xHi then eqAtF r3 u else 0 := fun u hu => by
    have hu' : u < 8 := lt_trans (Finset.mem_range.mp hu) (by norm_num)
    rw [cubePtF_eq_bitsF, eqAtF_bitsF_lt hxHi hu']
    by_cases h : u = xHi
    · subst h; simp
    · simp [h]
  rw [Finset.sum_congr rfl hterm]
  split_ifs with h7
  · rw [Finset.sum_eq_single xHi]
    · simp
    · intro u _ hne; simp [hne]
    · intro hnot; exact absurd (Finset.mem_range.mpr h7) hnot
  · refine Finset.sum_eq_zero fun u hu => ?_
    have hu' : u < 7 := Finset.mem_range.mp hu
    simp [show u ≠ xHi by omega]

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
  have h1 : eqBitsF 2 s2 (bitsF o 2) = if s2 = o % 4 then 1 else 0 := by
    have heq : eqAtF (cubePtF 2 s2) o = eqPtFB (bitsF o 2) (cubePtF 2 s2) := by
      simpa only [cubePtF_length] using eqAtF_eq_eqPtFB_bitsF' (cubePtF 2 s2) o
    rw [← eqPtFB_cubePtF 2 s2 (bitsF o 2) (bitsF_length o 2), ← heq, cubePtF_eq_bitsF,
      eqAtF_mod (bitsF s2 2) o, bitsF_length, show (2 ^ 2 : ℕ) = 4 from rfl,
      eqAtF_bitsF_lt (m := 2) (show s2 < 2 ^ 2 by omega) (show o % 4 < 2 ^ 2 by omega)]
    simp only [eq_comm]
  exact h1

private theorem spFrobWtBF_frob_eq (slotOff : ℕ) (sp : KClaimF) (k : ℕ) (hk : k < 32) (lo hi : List FE2)
    (hsp : sp.point.length = 16) (hlo : lo.length = 8) (hhi : hi.length = 6) (j : ℕ) (hj : j < 256) :
    frobFE2 k (spFrobWtBF slotOff sp ⟨k, hk⟩ (lo ++ cubePtF 8 j ++ hi)) =
      eqPtFB (sp.point.take 7) (lo.map (frobFE2 k)).tail *
      eqBitsF 3 (j % 8) ((sp.point.drop 7).take 3) *
      (if (j / 8) % 8 < 7 then eqAtF ((sp.point.take 13).drop 10) ((j / 8) % 8) else 0) *
      ∑ m ∈ range 6, eqAtF (sp.point.drop 13) m *
        ∑ l ∈ range 25,
          ((if j / 64 = (slotOff + 25 * m + l) % 4 then (1 : FE2) else 0) * eqAtF (hi.map (frobFE2 k)) ((slotOff + 25 * m + l) / 4)) *
          ∑ z ∈ range 64, sp.weights.getD (64 * l + z) 0 * ((sigArr0 (lo.headD 0)).map (frobFE2 k)).getD z 0 := by
  set loK := lo.map (frobFE2 k)
  set hiK := hi.map (frobFE2 k)
  have hloK : loK.length = 8 := by simp [loK, hlo]
  have hhiK : hiK.length = 6 := by simp [hiK, hhi]
  have hlo0 : loK.headD 0 = frobFE2 k (lo.headD 0) := by cases lo <;> simp [loK, frobFE2_zero]
  have hsig : ∀ z < 64, ((sigArr0 (lo.headD 0)).map (frobFE2 k)).getD z 0 =
      (1 + loK.headD 0) * frobFE2 k (FE2.ofK (sigma32FK 0 z)) +
      loK.headD 0 * frobFE2 k (FE2.ofK (sigma32FK 1 z)) := fun z hz => by
    rw [← frobFE2_arrGetD, sigArr0, getD_ofFn 64 _ 0 z hz]
    dsimp only
    rw [fe2MulK_eq, fe2MulK_eq, frobFE2_add, frobFE2_mul, frobFE2_mul, frobFE2_add, frobFE2_one, hlo0]
  unfold spFrobWtBF
  dsimp only
  have hnLo : ((sp.point.map (invFrobFE2 k)).take 10).length = 10 := by simp [hsp]
  have hinner : ∀ c ∈ range 2, ∀ l ∈ range 25,
      ∑ b : Fin 32, tau32FE2 b *
        Lvm6.Tower32.encodeTW (fun z => (sp.weights.map (invFrobFE2 k)).getD (64 * l + z) 0) c b.1 =
      ∑ z ∈ range 64, (sp.weights.map (invFrobFE2 k)).getD (64 * l + z) 0 * FE2.ofK (sigma32FK c z) := by
    intro c hc l _
    rw [Lvm6.Tower32.sum_tau32_encodeTW_FE2 _ c (Finset.mem_range.mp hc)]
    exact Finset.sum_congr rfl fun z _ => fe2MulK_eq _ _
  simp_rw [hnLo]
  rw [frobFE2_mul, frobFE2_mul, frobFE2_eqPtF, frobFE2_eqMask7, frobFE2_sum]
  simp only [List.map_take, List.map_drop, map_frob_invFrob, List.map_append, frobFE2_cubePtF]
  have hsumC : (∑ c ∈ range 2, frobFE2 k (eqPtF (bitsF c 1) ((lo ++ cubePtF 8 j ++ hi).take 1) *
        ∑ m ∈ range 6, eqAtF ((sp.point.map (invFrobFE2 k)).drop 13) m *
          ∑ l ∈ range 25, eqPtF (bitsF (slotOff + 25 * m + l) 8) ((lo ++ cubePtF 8 j ++ hi).drop 14) *
            ∑ b : Fin 32, tau32FE2 b *
              Lvm6.Tower32.encodeTW (fun z => (sp.weights.map (invFrobFE2 k)).getD (64 * l + z) 0) c b.1)) =
      ∑ m ∈ range 6, eqAtF (sp.point.drop 13) m *
        ∑ l ∈ range 25, eqPtF (bitsF (slotOff + 25 * m + l) 8) ((loK ++ cubePtF 8 j ++ hiK).drop 14) *
          ∑ z ∈ range 64, sp.weights.getD (64 * l + z) 0 *
            ((sigArr0 (lo.headD 0)).map (frobFE2 k)).getD z 0 := by
    have htermC : ∀ c ∈ range 2,
        frobFE2 k (eqPtF (bitsF c 1) ((lo ++ cubePtF 8 j ++ hi).take 1) *
          ∑ m ∈ range 6, eqAtF ((sp.point.map (invFrobFE2 k)).drop 13) m *
            ∑ l ∈ range 25, eqPtF (bitsF (slotOff + 25 * m + l) 8) ((lo ++ cubePtF 8 j ++ hi).drop 14) *
              ∑ b : Fin 32, tau32FE2 b *
                Lvm6.Tower32.encodeTW (fun z => (sp.weights.map (invFrobFE2 k)).getD (64 * l + z) 0) c b.1) =
        (if c = 0 then 1 + loK.headD 0 else loK.headD 0) *
          ∑ m ∈ range 6, eqAtF (sp.point.drop 13) m *
            ∑ l ∈ range 25, eqPtF (bitsF (slotOff + 25 * m + l) 8) ((loK ++ cubePtF 8 j ++ hiK).drop 14) *
              ∑ z ∈ range 64, sp.weights.getD (64 * l + z) 0 * frobFE2 k (FE2.ofK (sigma32FK c z)) := by
      intro c hc
      rw [frobFE2_mul, frobFE2_eqPtF, frobFE2_bitsF, List.map_take, List.map_append, List.map_append, frobFE2_cubePtF]
      have htake1 : (loK ++ cubePtF 8 j ++ hiK).take 1 = [loK.headD 0] := by
        cases hloE : loK with
        | nil => rw [hloE] at hloK; simp at hloK
        | cons a _ => rfl
      have hbc : eqPtF (bitsF c 1) [loK.headD 0] = if c = 0 then 1 + loK.headD 0 else loK.headD 0 := by
        have hc' : c < 2 := Finset.mem_range.mp hc
        rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
        · simp [bitsF, eqPtF]
        · simp only [bitsF, eqPtF, List.zipWith_cons_cons, List.zipWith_nil_left, List.prod_cons,
            List.prod_nil, mul_one, one_mul, one_ne_zero, ↓reduceIte]
          rw [CharTwo.add_self_eq_zero (1 : FE2), zero_mul, add_zero]
      rw [htake1, hbc]
      refine congrArg (HMul.hMul _) ?_
      rw [frobFE2_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [frobFE2_mul, frobFE2_eqAtF, List.map_drop, map_frob_invFrob, frobFE2_sum]
      refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun l hl => ?_)
      rw [frobFE2_mul, frobFE2_eqPtF, frobFE2_bitsF, List.map_drop, List.map_append, List.map_append,
        frobFE2_cubePtF, hinner c hc l hl, frobFE2_sum]
      refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun z _ => ?_)
      rw [frobFE2_mul, frobFE2_arrGetD, arrMap_frob_invFrob]
    rw [Finset.sum_congr rfl htermC, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [↓reduceIte, one_ne_zero, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun z hz => ?_
    rw [hsig z (Finset.mem_range.mp hz)]; ring
  have hcube8 : cubePtF 8 j = cubePtF 3 (j % 8) ++ cubePtF 3 ((j / 8) % 8) ++ cubePtF 2 (j / 64) := by
    have h1 := cubePtF_split 6 2 (j / 64) (j % 64) (Nat.mod_lt j (by norm_num))
    have h2 := cubePtF_split 3 3 ((j % 64) / 8) ((j % 64) % 8) (Nat.mod_lt _ (by norm_num))
    rw [show 2 ^ 6 * (j / 64) + j % 64 = j by omega] at h1
    rw [show 2 ^ 3 * ((j % 64) / 8) + (j % 64) % 8 = j % 64 by omega] at h2
    rw [h1, h2, show (j % 64) % 8 = j % 8 by omega, show (j % 64) / 8 = (j / 8) % 8 by omega]
  have hdrop1 : ((loK ++ cubePtF 8 j ++ hiK).drop 1).take 10 = loK.tail ++ cubePtF 3 (j % 8) := by
    cases hloE : loK with
    | nil => rw [hloE] at hloK; simp at hloK
    | cons a tl =>
      have htl : tl.length = 7 := by rw [hloE] at hloK; simp at hloK; omega
      simp only [List.cons_append, List.drop_succ_cons, List.drop_zero, List.tail_cons, hcube8]
      rw [show tl ++ (cubePtF 3 (j % 8) ++ cubePtF 3 ((j / 8) % 8) ++ cubePtF 2 (j / 64)) ++ hiK =
        (tl ++ cubePtF 3 (j % 8)) ++ (cubePtF 3 ((j / 8) % 8) ++ cubePtF 2 (j / 64) ++ hiK) by
          simp [List.append_assoc]]
      rw [List.take_left' (by simp [htl, cubePtF_length])]
  have hdrop11 : ((loK ++ cubePtF 8 j ++ hiK).drop 11).take 3 = cubePtF 3 ((j / 8) % 8) := by
    rw [hcube8, show loK ++ (cubePtF 3 (j % 8) ++ cubePtF 3 ((j / 8) % 8) ++ cubePtF 2 (j / 64)) ++ hiK =
      (loK ++ cubePtF 3 (j % 8)) ++ (cubePtF 3 ((j / 8) % 8) ++ (cubePtF 2 (j / 64) ++ hiK)) by
        simp [List.append_assoc]]
    rw [List.drop_left' (by simp [hloK, cubePtF_length]), List.take_left' (by simp [cubePtF_length])]
  have hdrop14 : (loK ++ cubePtF 8 j ++ hiK).drop 14 = cubePtF 2 (j / 64) ++ hiK := by
    rw [hcube8, show loK ++ (cubePtF 3 (j % 8) ++ cubePtF 3 ((j / 8) % 8) ++ cubePtF 2 (j / 64)) ++ hiK =
      (loK ++ cubePtF 3 (j % 8) ++ cubePtF 3 ((j / 8) % 8)) ++ (cubePtF 2 (j / 64) ++ hiK) by
        simp [List.append_assoc]]
    rw [List.drop_left' (by simp [hloK, cubePtF_length])]
  have hpt10 : eqPtF (sp.point.take 10) (loK.tail ++ cubePtF 3 (j % 8)) =
      eqPtFB (sp.point.take 7) loK.tail * eqBitsF 3 (j % 8) ((sp.point.drop 7).take 3) := by
    rw [← eqPtFB_eq, eqPtFB_append (sp.point.take 10) loK.tail (cubePtF 3 (j % 8)) (by simp [hsp, hloK])]
    have htl : loK.tail.length = 7 := by simp [hloK]
    rw [htl, List.take_take, show min 7 10 = 7 from rfl, List.drop_take, show 10 - 7 = 3 from rfl,
      eqPtFB_cubePtF 3 (j % 8) ((sp.point.drop 7).take 3) (by simp [hsp])]
  rw [hsumC, hdrop1, hdrop11, hdrop14, hpt10, eqMask7_cubePtF3 _ _ (Nat.mod_lt _ (by norm_num))]
  simp_rw [eqPtF_bitsF8_split _ (j / 64) hiK (by omega) hhiK]

private theorem eqKernelAFB_getD_lt0 (ρ : List FE2) (i : ℕ) (hi : i < 2 ^ ρ.length) :
    (eqKernelAFB ρ).getD i 0 = eqAtF ρ i := by
  rw [eqKernelAFB_eq, eqKernelAF_getD, ite_eq_left hi]

private theorem spStepDot8_eq (slotOff : ℕ) (hoff : slotOff + 150 ≤ 256) (sp : KClaimF) (k : ℕ) (hk : k < 32)
    (lo hi s : List FE2) (hsp : sp.point.length = 16) (hlo : lo.length = 8) (hhi : hi.length = 6) :
    spStepDot8 slotOff (sp.point.take 7) (sp.point.getD 7 0) (sp.point.getD 8 0) (sp.point.getD 9 0)
        (eqKernelAFB ((sp.point.take 13).drop 10)) (eqKernelAFB (sp.point.drop 13))
        sp.weights (lo.map (frobFE2 k)) (eqKernelAFB (hi.map (frobFE2 k)))
        (s.map (frobFE2 k)).toArray ((sigArr0 (lo.headD 0)).map (frobFE2 k)) =
      frobFE2 k (dot8 (spFrobWtBF slotOff sp ⟨k, hk⟩) lo hi s) := by
  set loK := lo.map (frobFE2 k)
  set hiK := hi.map (frobFE2 k)
  set sK := s.map (frobFE2 k)
  have hhiK : hiK.length = 6 := by simp [hiK, hhi]
  have hsp_frob := spFrobWtBF_frob_eq slotOff sp k hk lo hi hsp hlo hhi
  rw [dot8, frobFE2_sumR]
  have hbody : sumR (fun j => frobFE2 k (spFrobWtBF slotOff sp ⟨k, hk⟩ (lo ++ cubePtF 8 j ++ hi) * s.getD j 0)) 256 =
      eqPtFB (sp.point.take 7) loK.tail *
      ∑ l ∈ range 25,
        (∑ m ∈ range 6, eqAtF (sp.point.drop 13) m *
          (eqAtF hiK ((slotOff + 25 * m + l) / 4) *
            ∑ xHi ∈ range 7, eqAtF ((sp.point.take 13).drop 10) xHi *
              mleFold3 (sp.point.getD 7 0) (sp.point.getD 8 0) (sp.point.getD 9 0)
                (64 * ((slotOff + 25 * m + l) % 4) + 8 * xHi) sK.toArray)) *
        ∑ z ∈ range 64, sp.weights.getD (64 * l + z) 0 * ((sigArr0 (lo.headD 0)).map (frobFE2 k)).getD z 0 := by
    rw [sumR_congr' _ (fun j =>
      eqPtFB (sp.point.take 7) loK.tail *
      (eqBitsF 3 (j % 8) ((sp.point.drop 7).take 3) *
        (if (j / 8) % 8 < 7 then eqAtF ((sp.point.take 13).drop 10) ((j / 8) % 8) else 0) *
        sK.getD j 0 *
        ∑ m ∈ range 6, eqAtF (sp.point.drop 13) m *
          ∑ l ∈ range 25,
            ((if j / 64 = (slotOff + 25 * m + l) % 4 then (1 : FE2) else 0) * eqAtF hiK ((slotOff + 25 * m + l) / 4)) *
            ∑ z ∈ range 64, sp.weights.getD (64 * l + z) 0 * ((sigArr0 (lo.headD 0)).map (frobFE2 k)).getD z 0)) 256
      fun j hj => by rw [frobFE2_mul, hsp_frob j hj, frobFE2_getD]; ring]
    rw [sumR_mul_left]
    refine congrArg (HMul.hMul _) ?_
    rw [sumR_eq_sum']
    have hpull : ∀ j ∈ range 256,
        eqBitsF 3 (j % 8) ((sp.point.drop 7).take 3) *
          (if (j / 8) % 8 < 7 then eqAtF ((sp.point.take 13).drop 10) ((j / 8) % 8) else 0) * sK.getD j 0 *
          ∑ m ∈ range 6, eqAtF (sp.point.drop 13) m *
            ∑ l ∈ range 25,
              ((if j / 64 = (slotOff + 25 * m + l) % 4 then (1 : FE2) else 0) * eqAtF hiK ((slotOff + 25 * m + l) / 4)) *
              ∑ z ∈ range 64, sp.weights.getD (64 * l + z) 0 * ((sigArr0 (lo.headD 0)).map (frobFE2 k)).getD z 0 =
        ∑ l ∈ range 25, ∑ m ∈ range 6,
          (eqAtF (sp.point.drop 13) m * eqAtF hiK ((slotOff + 25 * m + l) / 4) *
            (if j / 64 = (slotOff + 25 * m + l) % 4 then (1 : FE2) else 0) *
            (if (j / 8) % 8 < 7 then eqAtF ((sp.point.take 13).drop 10) ((j / 8) % 8) else 0) *
            (sK.getD j 0 * eqBitsF 3 (j % 8) ((sp.point.drop 7).take 3))) *
          ∑ z ∈ range 64, sp.weights.getD (64 * l + z) 0 * ((sigArr0 (lo.headD 0)).map (frobFE2 k)).getD z 0 := by
      intro j _
      rw [Finset.mul_sum]
      refine (Finset.sum_congr rfl fun m _ => by rw [Finset.mul_sum, Finset.mul_sum]).trans ?_
      rw [Finset.sum_comm (s := range 6) (t := range 25)]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by ring
    rw [Finset.sum_congr rfl hpull, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_mul]
    congr 1
    have hsplit256 : ∀ g : ℕ → FE2, ∑ j ∈ range 256, g j =
        ∑ s2 ∈ range 4, ∑ xHi ∈ range 8, ∑ xLo ∈ range 8, g (64 * s2 + 8 * xHi + xLo) := by
      intro g
      have go64 : ∀ n, ∑ j ∈ range (n * 64), g j = ∑ s2 ∈ range n, ∑ r ∈ range 64, g (64 * s2 + r) := by
        intro n; induction n with
        | zero => simp
        | succ n ih =>
          rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ (n := n)]
          refine congrArg (HAdd.hAdd _) (Finset.sum_congr rfl fun r _ => congrArg g (by ring))
      have go8 : ∀ (b n : ℕ), ∑ r ∈ range (n * 8), g (b + r) =
          ∑ xHi ∈ range n, ∑ xLo ∈ range 8, g (b + 8 * xHi + xLo) := by
        intro b n; induction n with
        | zero => simp
        | succ n ih =>
          rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ (n := n)]
          refine congrArg (HAdd.hAdd _) (Finset.sum_congr rfl fun xLo _ => congrArg g (by ring))
      rw [show (256 : ℕ) = 4 * 64 from rfl, go64 4]
      refine Finset.sum_congr rfl fun s2 _ => by rw [show (64 : ℕ) = 8 * 8 from rfl, go8 (64 * s2) 8]
    rw [hsplit256]
    have hs2_pick : ∀ s2 ∈ range 4,
        (∑ xHi ∈ range 8, ∑ xLo ∈ range 8,
          eqAtF (sp.point.drop 13) m * eqAtF hiK ((slotOff + 25 * m + l) / 4) *
            (if (64 * s2 + 8 * xHi + xLo) / 64 = (slotOff + 25 * m + l) % 4 then (1 : FE2) else 0) *
            (if ((64 * s2 + 8 * xHi + xLo) / 8) % 8 < 7 then
              eqAtF ((sp.point.take 13).drop 10) (((64 * s2 + 8 * xHi + xLo) / 8) % 8) else 0) *
            (sK.getD (64 * s2 + 8 * xHi + xLo) 0 *
              eqBitsF 3 ((64 * s2 + 8 * xHi + xLo) % 8) ((sp.point.drop 7).take 3))) =
        if s2 = (slotOff + 25 * m + l) % 4 then
          eqAtF (sp.point.drop 13) m * (eqAtF hiK ((slotOff + 25 * m + l) / 4) *
            ∑ xHi ∈ range 7, eqAtF ((sp.point.take 13).drop 10) xHi *
              mleFold3 (sp.point.getD 7 0) (sp.point.getD 8 0) (sp.point.getD 9 0)
                (64 * s2 + 8 * xHi) sK.toArray)
        else 0 := by
      intro s2 hs2
      have hs2' : s2 < 4 := Finset.mem_range.mp hs2
      split_ifs with heq
      · rw [Finset.sum_range_succ (n := 7)]
        have h7 : ∑ xLo ∈ range 8,
            eqAtF (sp.point.drop 13) m * eqAtF hiK ((slotOff + 25 * m + l) / 4) *
              (if (64 * s2 + 8 * 7 + xLo) / 64 = (slotOff + 25 * m + l) % 4 then (1 : FE2) else 0) *
              (if ((64 * s2 + 8 * 7 + xLo) / 8) % 8 < 7 then
                eqAtF ((sp.point.take 13).drop 10) (((64 * s2 + 8 * 7 + xLo) / 8) % 8) else 0) *
              (sK.getD (64 * s2 + 8 * 7 + xLo) 0 *
                eqBitsF 3 ((64 * s2 + 8 * 7 + xLo) % 8) ((sp.point.drop 7).take 3)) = 0 :=
          Finset.sum_eq_zero fun xLo hxLo => by
            have hxLo' : xLo < 8 := Finset.mem_range.mp hxLo
            have : ((64 * s2 + 8 * 7 + xLo) / 8) % 8 = 7 := by omega
            simp [this]
        rw [h7, add_zero, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun xHi hxHi => ?_
        have hxHi' : xHi < 7 := Finset.mem_range.mp hxHi
        have hmle : mleFold3 (sp.point.getD 7 0) (sp.point.getD 8 0) (sp.point.getD 9 0)
            (64 * s2 + 8 * xHi) sK.toArray =
            ∑ xLo ∈ range 8, sK.getD (64 * s2 + 8 * xHi + xLo) 0 *
              eqBitsF 3 xLo ((sp.point.drop 7).take 3) := by
          have hg0 : ((sp.point.drop 7).take 3).getD 0 0 = sp.point.getD 7 0 := by
            simp [List.getD_eq_getElem?_getD]
          have hg1 : ((sp.point.drop 7).take 3).getD 1 0 = sp.point.getD 8 0 := by
            simp [List.getD_eq_getElem?_getD]
          have hg2 : ((sp.point.drop 7).take 3).getD 2 0 = sp.point.getD 9 0 := by
            simp [List.getD_eq_getElem?_getD]
          rw [← hg0, ← hg1, ← hg2, mleFold3_eq, mleFoldA_eq, mleFoldB_eq, sumR_eq_sum']
          refine Finset.sum_congr rfl fun xLo _ => by simp [List.getD_eq_getElem?_getD]
        rw [hmle, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun xLo hxLo => ?_
        have hxLo' : xLo < 8 := Finset.mem_range.mp hxLo
        rw [show (64 * s2 + 8 * xHi + xLo) / 64 = s2 by omega,
          show ((64 * s2 + 8 * xHi + xLo) / 8) % 8 = xHi by omega,
          show (64 * s2 + 8 * xHi + xLo) % 8 = xLo by omega]
        simp only [heq, hxHi', ↓reduceIte]; ring
      · refine Finset.sum_eq_zero fun xHi hxHi => Finset.sum_eq_zero fun xLo hxLo => ?_
        have hxHi' : xHi < 8 := Finset.mem_range.mp hxHi
        have hxLo' : xLo < 8 := Finset.mem_range.mp hxLo
        rw [show (64 * s2 + 8 * xHi + xLo) / 64 = s2 by omega]
        simp [heq]
    rw [Finset.sum_congr rfl hs2_pick, Finset.sum_eq_single ((slotOff + 25 * m + l) % 4)]
    · simp
    · intro s2 _ hne; simp [hne]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num))) hnot
  rw [hbody]
  unfold spStepDot8
  dsimp only
  simp only [m2B_mul, sumRangeFE2_eq]
  refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun l hl => ?_)
  have hl' : l < 25 := Finset.mem_range.mp hl
  refine congrArg (fun t => t * ∑ z ∈ range 64, sp.weights.getD (64 * l + z) 0 *
    ((sigArr0 (lo.headD 0)).map (frobFE2 k)).getD z 0) ?_
  rw [getD_ofFn 25 _ 0 l hl']
  dsimp only
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' : m < 6 := Finset.mem_range.mp hm
  have ho : slotOff + 25 * m + l < 256 := by omega
  rw [eqKernelAFB_getD_lt0 (sp.point.drop 13) m (by simp [hsp]; omega),
    eqKernelAFB_getD_lt0 hiK ((slotOff + 25 * m + l) / 4) (by rw [hhiK]; omega),
    getD_ofFn 4 _ 0 ((slotOff + 25 * m + l) % 4) (Nat.mod_lt _ (by norm_num))]
  dsimp only
  refine congrArg (HMul.hMul _) (congrArg (HMul.hMul _) (Finset.sum_congr rfl fun xHi hxHi => ?_))
  have hxHi' : xHi < 7 := Finset.mem_range.mp hxHi
  rw [eqKernelAFB_getD_lt0 ((sp.point.take 13).drop 10) xHi (by simp [hsp]; omega)]

private theorem wStepDot8_eq (o : OutBF) (k : ℕ) (hk : k < 32) (lo hi s : List FE2)
    (hlo : lo.length = 8) (hhi : hi.length = 6) :
    let wPt := (0 : FE2) :: (List.ofFn (fun i : Fin 16 => o.ry.getD i.1 0) ++ bitsF 31 5)
    let wWtArr := Array.ofFn (n := 13) fun b => PhB.wPlaneWt o.ry o.c0 o.c1 b.1
    m2B (sumRangeFE2 13 fun b => m2B ((tau13Arr0.map (frobFE2 k)).getD b 0) (wWtArr.getD b 0))
        (pcDot8 wPt (lo.map (frobFE2 k)) (hi.map (frobFE2 k)) (s.map (frobFE2 k)).toArray) =
      frobFE2 k (dot8 (wFrobWtBF o ⟨k, hk⟩) lo hi s) := by
  dsimp only
  set wPt := (0 : FE2) :: (List.ofFn (fun i : Fin 16 => o.ry.getD i.1 0) ++ bitsF 31 5)
  have hwPtLen : wPt.length = 22 := by simp [wPt, bitsF_length]
  have hpc := pcDot8_eq wPt (lo.map (frobFE2 k)) (hi.map (frobFE2 k)) (s.map (frobFE2 k))
    hwPtLen (by simp [hlo]) (by simp [hhi])
  rw [m2B_mul, hpc]
  have halpha : (sumRangeFE2 13 fun b =>
        m2B ((tau13Arr0.map (frobFE2 k)).getD b 0)
            ((Array.ofFn (n := 13) fun b : Fin 13 => PhB.wPlaneWt o.ry o.c0 o.c1 b.1).getD b 0)) =
      frobFE2 k (∑ b : Fin 32, tau32FE2 b * invFrobFE2 k (PhB.wPlaneWt o.ry o.c0 o.c1 b.1)) := by
    rw [sumRangeFE2_eq, frobFE2_sum]
    have hfin : (∑ b : Fin 32, frobFE2 k (tau32FE2 b * invFrobFE2 k (PhB.wPlaneWt o.ry o.c0 o.c1 b.1))) =
        ∑ b ∈ range 32, if h : b < 32 then frobFE2 k (tau32FE2 ⟨b, h⟩ * invFrobFE2 k (PhB.wPlaneWt o.ry o.c0 o.c1 b)) else 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun b _ => by simp [b.2]
    rw [hfin]
    symm
    rw [← Finset.sum_subset (s₁ := range 13) (s₂ := range 32) (by intro x hx; simp at hx ⊢; omega)]
    · refine Finset.sum_congr rfl fun b hb => ?_
      have hb' : b < 13 := Finset.mem_range.mp hb
      have hb32 : b < 32 := by omega
      simp only [hb32, ↓reduceDIte, frobFE2_mul, frobFE2_invFrobFE2, m2B_mul]
      rw [← frobFE2_arrGetD, tau13Arr0, getD_ofFn 13 _ 0 b hb', getD_ofFn 13 _ 0 b hb']
    · intro b hb hnot
      have hb13 : ¬ b < 13 := by simpa using hnot
      have h0 : PhB.wPlaneWt o.ry o.c0 o.c1 b = 0 := by
        unfold PhB.wPlaneWt; split_ifs <;> first | omega | rfl
      split_ifs
      · rw [h0, frobFE2_mul, frobFE2_invFrobFE2, mul_zero]
      · rfl
  rw [halpha, dot8, dot8, frobFE2_sumR, ← sumR_mul_left]
  refine sumR_congr' _ _ 256 fun j _ => ?_
  unfold wFrobWtBF
  rw [frobFE2_mul, frobFE2_mul, frobFE2_eqPtF, frobFE2_getD]
  have hwMap : ((0 : FE2) :: (List.ofFn (fun i : Fin 16 => invFrobFE2 k (o.ry.getD i.1 0)) ++ bitsF 31 5)).map
      (frobFE2 k) = wPt := by
    simp only [wPt, List.map_cons, frobFE2_zero, List.map_append, List.map_ofFn, frobFE2_bitsF]
    congr 2
    refine congrArg List.ofFn (funext fun i => ?_)
    exact frobFE2_invFrobFE2 k _
  have hXMap : (lo ++ cubePtF 8 j ++ hi).map (frobFE2 k) =
      lo.map (frobFE2 k) ++ cubePtF 8 j ++ hi.map (frobFE2 k) := by
    simp [List.map_append, frobFE2_cubePtF]
  rw [hwMap, hXMap, eqPtFB_eq]
  ring

def frobDot8Go (pt1Lo7 pt2Lo7 wPt : List FE2) (y1_0 y1_1 y1_2 y2_0 y2_1 y2_2 μ μSq : FE2)
    (eqXHi1 eqSeg1 wtArr1 eqXHi2 eqSeg2 wtArr2 wWtArr cArr : Array FE2) :
    ℕ → ℕ → List FE2 → List FE2 → Array FE2 → Array FE2 → Array FE2 → FE2 → FE2
  | 0, _, _, _, _, _, _, acc => acc
  | fuel + 1, k, loK, hiK, sKA, sigK, tauK, acc =>
    let hiTabK := eqKernelAFB hiK
    let sp1K := spStepDot8 0 pt1Lo7 y1_0 y1_1 y1_2 eqXHi1 eqSeg1 wtArr1 loK hiTabK sKA sigK
    let sp2K := spStepDot8 25 pt2Lo7 y2_0 y2_1 y2_2 eqXHi2 eqSeg2 wtArr2 loK hiTabK sKA sigK
    let wAlphaK := sumRangeFE2 13 fun b => m2B (tauK.getD b 0) (wWtArr.getD b 0)
    let wK := m2B wAlphaK (pcDot8 wPt loK hiK sKA)
    let combK := sp1K + m2B μ sp2K + m2B μSq wK
    let acc' := acc + m2B (cArr.getD k 0) (invFrobFE2 k combK)
    if fuel = 0 then acc'
    else
      frobDot8Go pt1Lo7 pt2Lo7 wPt y1_0 y1_1 y1_2 y2_0 y2_1 y2_2 μ μSq
        eqXHi1 eqSeg1 wtArr1 eqXHi2 eqSeg2 wtArr2 wWtArr cArr fuel (k + 1)
        (loK.map FE2.sq) (hiK.map FE2.sq) (sKA.map FE2.sq) (sigK.map FE2.sq) (tauK.map FE2.sq) acc'

private theorem frobDot8Go_eq (sp : KClaimF × KClaimF) (o : OutBF) (μ : FE2) (cArr : Array FE2)
    (lo hi s : List FE2) (hsp1 : sp.1.point.length = 16) (hsp2 : sp.2.point.length = 16)
    (hlo : lo.length = 8) (hhi : hi.length = 6) :
    ∀ (fuel k : ℕ) (hkf : k + fuel ≤ 32) (acc : FE2),
      frobDot8Go (sp.1.point.take 7) (sp.2.point.take 7)
          ((0 : FE2) :: (List.ofFn (fun i : Fin 16 => o.ry.getD i.1 0) ++ bitsF 31 5))
          (sp.1.point.getD 7 0) (sp.1.point.getD 8 0) (sp.1.point.getD 9 0)
          (sp.2.point.getD 7 0) (sp.2.point.getD 8 0) (sp.2.point.getD 9 0) μ (m2B μ μ)
          (eqKernelAFB ((sp.1.point.take 13).drop 10)) (eqKernelAFB (sp.1.point.drop 13)) sp.1.weights
          (eqKernelAFB ((sp.2.point.take 13).drop 10)) (eqKernelAFB (sp.2.point.drop 13)) sp.2.weights
          (Array.ofFn (n := 13) fun b => PhB.wPlaneWt o.ry o.c0 o.c1 b.1) cArr
          fuel k (lo.map (frobFE2 k)) (hi.map (frobFE2 k)) (s.map (frobFE2 k)).toArray
          ((sigArr0 (lo.headD 0)).map (frobFE2 k)) (tau13Arr0.map (frobFE2 k)) acc =
        acc + ∑ i : Fin fuel, cArr.getD (k + i.1) 0 *
          (dot8 (spFrobWtBF 0 sp.1 ⟨k + i.1, by omega⟩) lo hi s +
            invFrobFE2 (k + i.1) μ * dot8 (spFrobWtBF 25 sp.2 ⟨k + i.1, by omega⟩) lo hi s +
            invFrobFE2 (k + i.1) (μ * μ) * dot8 (wFrobWtBF o ⟨k + i.1, by omega⟩) lo hi s)
  | 0, _, _, acc => by simp [frobDot8Go]
  | fuel + 1, k, hkf, acc => by
    unfold frobDot8Go
    dsimp only
    have hk32 : k < 32 := by omega
    have hspStep1 := spStepDot8_eq 0 (by norm_num) sp.1 k hk32 lo hi s hsp1 hlo hhi
    have hspStep2 := spStepDot8_eq 25 (by norm_num) sp.2 k hk32 lo hi s hsp2 hlo hhi
    have hwStep := wStepDot8_eq o k hk32 lo hi s hlo hhi
    dsimp only at hwStep
    have hcomb : invFrobFE2 k (frobFE2 k (dot8 (spFrobWtBF 0 sp.1 ⟨k, hk32⟩) lo hi s) +
          m2B μ (frobFE2 k (dot8 (spFrobWtBF 25 sp.2 ⟨k, hk32⟩) lo hi s)) +
          m2B (m2B μ μ) (frobFE2 k (dot8 (wFrobWtBF o ⟨k, hk32⟩) lo hi s))) =
        dot8 (spFrobWtBF 0 sp.1 ⟨k, hk32⟩) lo hi s +
          invFrobFE2 k μ * dot8 (spFrobWtBF 25 sp.2 ⟨k, hk32⟩) lo hi s +
          invFrobFE2 k (μ * μ) * dot8 (wFrobWtBF o ⟨k, hk32⟩) lo hi s := by
      rw [m2B_mul, m2B_mul, m2B_mul]
      have h2 := frobFE2_invFrobFE2 k (μ * μ)
      have h1 := frobFE2_invFrobFE2 k μ
      conv_lhs => arg 2; rw [← h2]; arg 1; arg 2; rw [← h1]
      rw [← frobFE2_mul, ← frobFE2_mul, ← frobFE2_add, ← frobFE2_add, invFrobFE2_frobFE2]
    rw [hspStep1, hspStep2, hwStep, hcomb, m2B_mul]
    by_cases hf0 : fuel = 0
    · subst hf0; simp
    · simp only [hf0, ↓reduceIte]
      have hmapL : ∀ l : List FE2, (l.map (frobFE2 k)).map FE2.sq = l.map (frobFE2 (k + 1)) := fun l => by
        rw [List.map_map]; exact List.map_congr_left fun x _ => (frobFE2_succ_right k x).symm
      have hmapA : ∀ a : Array FE2, (a.map (frobFE2 k)).map FE2.sq = a.map (frobFE2 (k + 1)) := fun a => by
        apply Array.ext'; simp only [Array.toList_map, hmapL]
      have hmapSA : (s.map (frobFE2 k)).toArray.map FE2.sq = (s.map (frobFE2 (k + 1))).toArray := by
        apply Array.ext'; simp [hmapL]
      rw [hmapL lo, hmapL hi, hmapSA, hmapA, hmapA,
        frobDot8Go_eq sp o μ cArr lo hi s hsp1 hsp2 hlo hhi fuel (k + 1) (by omega)]
      rw [Fin.sum_univ_succ, add_assoc]
      refine congrArg (HAdd.hAdd acc) (congrArg (HAdd.hAdd _) (Finset.sum_congr rfl fun i _ => ?_))
      have hiEq : k + 1 + i.1 = k + (i.1 + 1) := by omega
      simp only [Fin.val_succ, hiEq]

def frobDot8 (sp : KClaimF × KClaimF) (o : OutBF) (μ : FE2) (f g lo hi s : List FE2) (sA : Array FE2) : FE2 :=
  if sp.1.point.length = 16 ∧ sp.2.point.length = 16 then
    let wPt := (0 : FE2) :: (List.ofFn (fun i : Fin 16 => o.ry.getD i.1 0) ++ bitsF 31 5)
    let wWtArr := Array.ofFn (n := 13) fun b => PhB.wPlaneWt o.ry o.c0 o.c1 b.1
    let cArr := Array.ofFn (n := 32) fun k => m2B (f.getD (k.1 / 8) 0) (g.getD (k.1 % 8) 0)
    frobDot8Go (sp.1.point.take 7) (sp.2.point.take 7) wPt
      (sp.1.point.getD 7 0) (sp.1.point.getD 8 0) (sp.1.point.getD 9 0)
      (sp.2.point.getD 7 0) (sp.2.point.getD 8 0) (sp.2.point.getD 9 0) μ (m2B μ μ)
      (eqKernelAFB ((sp.1.point.take 13).drop 10)) (eqKernelAFB (sp.1.point.drop 13)) sp.1.weights
      (eqKernelAFB ((sp.2.point.take 13).drop 10)) (eqKernelAFB (sp.2.point.drop 13)) sp.2.weights
      wWtArr cArr 32 0 lo hi sA (sigArr0 (lo.headD 0)) tau13Arr0 0
  else
    dot8 (frobCombineF (frobBundleOfF sp o μ []) f g).f lo hi s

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

private theorem frobFE2_97_horner_inv {k : ℕ} (hk : k < 32) (x : FE2) :
    frobFE2 97 (frobFE2 (31 - k) x) = invFrobFE2 k x := by
  rw [frobFE2_comp]
  by_cases hk0 : k = 0
  · subst hk0; rw [invFrobFE2]; simpa [frobFE2] using frobFE2_128 x
  · unfold invFrobFE2
    have heq : 97 + (31 - k) = (128 - k % 128) % 128 := by omega
    rw [heq]

/-- Horner-accumulated `frobDot8GoFact`: squares `hiTabK`, `fK`, `gK`, and `acc` once per conjugate (replacing
`32 × eqKernelAFB` + `32 × invFrobFE2 k` = `3,584` squarings with 1 final `frobFE2 97`!) and shares `hiTabKP` & `sigKP`. -/
def frobDot8GoFact (pt1Lo7 pt2Lo7 wPt : List FE2) (y1_0 y1_1 y1_2 y2_0 y2_1 y2_2 μ μSq : FE2)
    (eqXHi1 eqSeg1 : Array FE2) (wt1P : Array GatherFactor) (eqXHi2 eqSeg2 : Array FE2)
    (eqZ2P lA2P : Array GatherFactor) (wWtArr : Array FE2) :
    ℕ → ℕ → List FE2 → List FE2 → Array FE2 → Array FE2 → Array FE2 → Array FE2 → Array FE2 → Array FE2 → FE2 → FE2
  | 0, _, _, _, _, _, _, _, _, _, acc => acc
  | fuel + 1, k, loK, hiK, hiTabK, sKA, sigK, tauK, fK, gK, acc =>
    let hiTabKP := prepareGather 64 fun q => hiTabK.getD q 0
    let sigKP := prepareGather 64 fun z => sigK.getD z 0
    let sp1K := spStepDot8U6 0 pt1Lo7 y1_0 y1_1 y1_2 eqXHi1 eqSeg1 wt1P loK hiTabKP sKA sigKP
    let sp2K := spStepDot8Fact 25 pt2Lo7 y2_0 y2_1 y2_2 eqXHi2 eqSeg2 eqZ2P lA2P loK hiTabKP sKA sigKP
    let wAlphaK := sumRangeFE2 13 fun b => m2B (tauK.getD b 0) (wWtArr.getD b 0)
    let wK := m2B wAlphaK (pcDot8 wPt loK hiK sKA)
    let combK := sp1K + m2B μ sp2K + m2B μSq wK
    let ck := m2B (fK.getD (k / 8) 0) (gK.getD (k % 8) 0)
    let acc' := FE2.sq acc + m2B ck combK
    if fuel = 0 then acc'
    else
      frobDot8GoFact pt1Lo7 pt2Lo7 wPt y1_0 y1_1 y1_2 y2_0 y2_1 y2_2 μ μSq
        eqXHi1 eqSeg1 wt1P eqXHi2 eqSeg2 eqZ2P lA2P wWtArr fuel (k + 1)
        (loK.map FE2.sq) (hiK.map FE2.sq) (hiTabK.map FE2.sq) (sKA.map FE2.sq)
        (sigK.map FE2.sq) (tauK.map FE2.sq) (fK.map FE2.sq) (gK.map FE2.sq) acc'

private theorem frobDot8GoFact_eq (pt1Lo7 pt2Lo7 wPt : List FE2) (y1_0 y1_1 y1_2 y2_0 y2_1 y2_2 μ μSq : FE2)
    (eqXHi1 eqSeg1 wtArr1 eqXHi2 eqSeg2 eqZ2 lA2 wWtArr : Array FE2) (f g : List FE2) :
    ∀ (fuel k : ℕ) (_hkf : k + fuel = 32) (loK hiK : List FE2) (sKA sigK tauK : Array FE2) (accH accO : FE2),
      frobFE2 97 (frobDot8GoFact pt1Lo7 pt2Lo7 wPt y1_0 y1_1 y1_2 y2_0 y2_1 y2_2 μ μSq
          eqXHi1 eqSeg1 (prepareGather 1600 fun i => wtArr1.getD i 0) eqXHi2 eqSeg2
          (prepareGather 64 fun z => eqZ2.getD z 0) (prepareGather 25 fun l => lA2.getD l 0) wWtArr
          fuel k loK hiK (eqKernelAFB hiK) sKA sigK tauK
          (f.map (frobFE2 k)).toArray (g.map (frobFE2 k)).toArray accH) + accO =
        frobFE2 97 (frobFE2 fuel accH) +
          frobDot8Go pt1Lo7 pt2Lo7 wPt y1_0 y1_1 y1_2 y2_0 y2_1 y2_2 μ μSq
            eqXHi1 eqSeg1 wtArr1 eqXHi2 eqSeg2 (VBMulti.outerUGFArrB eqZ2 lA2) wWtArr
            (Array.ofFn (n := 32) fun j => m2B (f.getD (j.1 / 8) 0) (g.getD (j.1 % 8) 0))
            fuel k loK hiK sKA sigK tauK accO
  | 0, k, _, loK, hiK, sKA, sigK, tauK, accH, accO => by
    simp [frobDot8GoFact, frobDot8Go, frobFE2]
  | fuel + 1, k, hkf, loK, hiK, sKA, sigK, tauK, accH, accO => by
    unfold frobDot8GoFact frobDot8Go
    dsimp only
    rw [spStepDot8U6_eq 0 (by norm_num), spStepDot8Fact_eq 25 (by norm_num)]
    set sp1K := spStepDot8 0 pt1Lo7 y1_0 y1_1 y1_2 eqXHi1 eqSeg1 wtArr1 loK (eqKernelAFB hiK) sKA sigK
    set sp2K := spStepDot8 25 pt2Lo7 y2_0 y2_1 y2_2 eqXHi2 eqSeg2 (VBMulti.outerUGFArrB eqZ2 lA2) loK (eqKernelAFB hiK) sKA sigK
    set wK := m2B (sumRangeFE2 13 fun b => m2B (tauK.getD b 0) (wWtArr.getD b 0)) (pcDot8 wPt loK hiK sKA)
    set combK := sp1K + m2B μ sp2K + m2B μSq wK
    have hk32 : k < 32 := by omega
    have hck : m2B ((f.map (frobFE2 k)).toArray.getD (k / 8) 0) ((g.map (frobFE2 k)).toArray.getD (k % 8) 0) =
        frobFE2 k (m2B (f.getD (k / 8) 0) (g.getD (k % 8) 0)) := by
      rw [getD_toArray, getD_toArray, ← frobFE2_getD, ← frobFE2_getD, m2B_mul, m2B_mul, frobFE2_mul]
    have hcArr : (Array.ofFn (n := 32) fun j : Fin 32 => m2B (f.getD (j.1 / 8) 0) (g.getD (j.1 % 8) 0)).getD k 0 =
        m2B (f.getD (k / 8) 0) (g.getD (k % 8) 0) := getD_ofFn 32 _ 0 k hk32
    have hterm : frobFE2 97 (frobFE2 fuel (m2B (frobFE2 k (m2B (f.getD (k / 8) 0) (g.getD (k % 8) 0))) combK)) =
        m2B (m2B (f.getD (k / 8) 0) (g.getD (k % 8) 0)) (invFrobFE2 k combK) := by
      rw [m2B_mul, m2B_mul, m2B_mul, frobFE2_mul, frobFE2_mul, frobFE2_comp, frobFE2_comp,
        show 97 + fuel + k = 128 by omega, frobFE2_128,
        show fuel = 31 - k by omega, frobFE2_97_horner_inv hk32]
    rw [hck, hcArr]
    by_cases hf0 : fuel = 0
    · subst hf0
      simp only [↓reduceIte]
      have hsq1 : accH.sq = frobFE2 1 accH := rfl
      have h0 : frobFE2 97 (m2B (frobFE2 k (m2B (f.getD (k / 8) 0) (g.getD (k % 8) 0))) combK) =
          m2B (m2B (f.getD (k / 8) 0) (g.getD (k % 8) 0)) (invFrobFE2 k combK) := by
        simpa [frobFE2] using hterm
      rw [frobFE2_add, hsq1, h0]
      abel
    · simp only [hf0, ↓reduceIte]
      have hmapHi : (eqKernelAFB hiK).map FE2.sq = eqKernelAFB (hiK.map FE2.sq) := by
        simpa [frobFE2] using frobFE2_eqKernelAFB 1 hiK
      have hmapF : (f.map (frobFE2 k)).toArray.map FE2.sq = (f.map (frobFE2 (k + 1))).toArray := by
        apply Array.ext'; simp only [Array.toList_map, List.map_map]
        exact List.map_congr_left fun x _ => (frobFE2_succ_right k x).symm
      have hmapG : (g.map (frobFE2 k)).toArray.map FE2.sq = (g.map (frobFE2 (k + 1))).toArray := by
        apply Array.ext'; simp only [Array.toList_map, List.map_map]
        exact List.map_congr_left fun x _ => (frobFE2_succ_right k x).symm
      rw [hmapHi, hmapF, hmapG]
      have ih := frobDot8GoFact_eq pt1Lo7 pt2Lo7 wPt y1_0 y1_1 y1_2 y2_0 y2_1 y2_2 μ μSq
        eqXHi1 eqSeg1 wtArr1 eqXHi2 eqSeg2 eqZ2 lA2 wWtArr f g fuel (k + 1) (by omega)
        (loK.map FE2.sq) (hiK.map FE2.sq) (sKA.map FE2.sq) (sigK.map FE2.sq) (tauK.map FE2.sq)
        (FE2.sq accH + m2B (frobFE2 k (m2B (f.getD (k / 8) 0) (g.getD (k % 8) 0))) combK)
        (accO + m2B (m2B (f.getD (k / 8) 0) (g.getD (k % 8) 0)) (invFrobFE2 k combK))
      have hsqFuel : frobFE2 fuel accH.sq = frobFE2 (fuel + 1) accH := by
        change frobFE2 fuel (frobFE2 1 accH) = frobFE2 (fuel + 1) accH
        exact frobFE2_comp fuel 1 accH
      have hgoal := ih
      rw [frobFE2_add, frobFE2_add, hterm, hsqFuel] at hgoal
      have hstep : frobFE2 97 (frobDot8GoFact pt1Lo7 pt2Lo7 wPt y1_0 y1_1 y1_2 y2_0 y2_1 y2_2 μ μSq
          eqXHi1 eqSeg1 (prepareGather 1600 fun i => wtArr1.getD i 0) eqXHi2 eqSeg2
          (prepareGather 64 fun z => eqZ2.getD z 0) (prepareGather 25 fun l => lA2.getD l 0) wWtArr
          fuel (k + 1) (loK.map FE2.sq) (hiK.map FE2.sq) (eqKernelAFB (hiK.map FE2.sq))
          (sKA.map FE2.sq) (sigK.map FE2.sq) (tauK.map FE2.sq)
          (f.map (frobFE2 (k + 1))).toArray (g.map (frobFE2 (k + 1))).toArray
          (FE2.sq accH + m2B (frobFE2 k (m2B (f.getD (k / 8) 0) (g.getD (k % 8) 0))) combK)) +
          accO + m2B (m2B (f.getD (k / 8) 0) (g.getD (k % 8) 0)) (invFrobFE2 k combK) =
        frobFE2 97 (frobFE2 (fuel + 1) accH) +
          m2B (m2B (f.getD (k / 8) 0) (g.getD (k % 8) 0)) (invFrobFE2 k combK) +
          frobDot8Go pt1Lo7 pt2Lo7 wPt y1_0 y1_1 y1_2 y2_0 y2_1 y2_2 μ μSq
            eqXHi1 eqSeg1 wtArr1 eqXHi2 eqSeg2 (VBMulti.outerUGFArrB eqZ2 lA2) wWtArr
            (Array.ofFn (n := 32) fun j => m2B (f.getD (j.1 / 8) 0) (g.getD (j.1 % 8) 0))
            fuel (k + 1) (loK.map FE2.sq) (hiK.map FE2.sq) (sKA.map FE2.sq) (sigK.map FE2.sq) (tauK.map FE2.sq)
            (accO + m2B (m2B (f.getD (k / 8) 0) (g.getD (k % 8) 0)) (invFrobFE2 k combK)) := by
        calc _ = frobFE2 97 (frobDot8GoFact pt1Lo7 pt2Lo7 wPt y1_0 y1_1 y1_2 y2_0 y2_1 y2_2 μ μSq
              eqXHi1 eqSeg1 (prepareGather 1600 fun i => wtArr1.getD i 0) eqXHi2 eqSeg2
              (prepareGather 64 fun z => eqZ2.getD z 0) (prepareGather 25 fun l => lA2.getD l 0) wWtArr
              fuel (k + 1) (loK.map FE2.sq) (hiK.map FE2.sq) (eqKernelAFB (hiK.map FE2.sq))
              (sKA.map FE2.sq) (sigK.map FE2.sq) (tauK.map FE2.sq)
              (f.map (frobFE2 (k + 1))).toArray (g.map (frobFE2 (k + 1))).toArray
              (FE2.sq accH + m2B (frobFE2 k (m2B (f.getD (k / 8) 0) (g.getD (k % 8) 0))) combK)) +
            (accO + m2B (m2B (f.getD (k / 8) 0) (g.getD (k % 8) 0)) (invFrobFE2 k combK)) := by abel
          _ = _ := by rw [hgoal]
      have hcancel : ∀ a b c : FE2, a + c = b + c → a = b := fun a b c h => by
        have := congrArg (· + c) h
        simpa [add_assoc, CharTwo.add_self_eq_zero] using this
      exact hcancel _ _ (m2B (m2B (f.getD (k / 8) 0) (g.getD (k % 8) 0)) (invFrobFE2 k combK))
        (by rw [hstep]; abel)

def frobDot8Fact (sp : VBMulti.SpPairBF) (o : OutBF) (μ : FE2) (f g lo hi s : List FE2) (sA : Array FE2) : FE2 :=
  if sp.sp1.point.length = 16 ∧ sp.sp2.point.length = 16 then
    let wPt := (0 : FE2) :: (List.ofFn (fun i : Fin 16 => o.ry.getD i.1 0) ++ bitsF 31 5)
    let wWtArr := Array.ofFn (n := 13) fun b => PhB.wPlaneWt o.ry o.c0 o.c1 b.1
    let wt1P := prepareGather 1600 fun i => sp.sp1.weights.getD i 0
    let eqZ2P := prepareGather 64 fun z => sp.eqZ2.getD z 0
    let lA2P := prepareGather 25 fun l => sp.lA2.getD l 0
    frobFE2 97 (frobDot8GoFact (sp.sp1.point.take 7) (sp.sp2.point.take 7) wPt
      (sp.sp1.point.getD 7 0) (sp.sp1.point.getD 8 0) (sp.sp1.point.getD 9 0)
      (sp.sp2.point.getD 7 0) (sp.sp2.point.getD 8 0) (sp.sp2.point.getD 9 0) μ (m2B μ μ)
      (eqKernelAFB ((sp.sp1.point.take 13).drop 10)) (eqKernelAFB (sp.sp1.point.drop 13)) wt1P
      (eqKernelAFB ((sp.sp2.point.take 13).drop 10)) (eqKernelAFB (sp.sp2.point.drop 13)) eqZ2P lA2P
      wWtArr 32 0 lo hi (eqKernelAFB hi) sA (sigArr0 (lo.headD 0)) tau13Arr0 f.toArray g.toArray 0)
  else
    dot8 (frobCombineF (frobBundleOfF (sp.sp1, sp.sp2) o μ []) f g).f lo hi s

theorem frobDot8Fact_eq (sp : VBMulti.SpPairBF) (o : OutBF) (μ : FE2) (f g lo hi s : List FE2) (sA : Array FE2) :
    frobDot8Fact sp o μ f g lo hi s sA = frobDot8 (sp.sp1, sp.sp2) o μ f g lo hi s sA := by
  unfold frobDot8Fact frobDot8
  dsimp only
  split_ifs
  · have hf0 : (f.map (frobFE2 0)).toArray = f.toArray := by
      congr 1; exact List.map_id'' (fun _ => rfl) f
    have hg0 : (g.map (frobFE2 0)).toArray = g.toArray := by
      congr 1; exact List.map_id'' (fun _ => rfl) g
    have h := frobDot8GoFact_eq (sp.sp1.point.take 7) (sp.sp2.point.take 7)
      ((0 : FE2) :: (List.ofFn (fun i : Fin 16 => o.ry.getD i.1 0) ++ bitsF 31 5))
      (sp.sp1.point.getD 7 0) (sp.sp1.point.getD 8 0) (sp.sp1.point.getD 9 0)
      (sp.sp2.point.getD 7 0) (sp.sp2.point.getD 8 0) (sp.sp2.point.getD 9 0) μ (m2B μ μ)
      (eqKernelAFB ((sp.sp1.point.take 13).drop 10)) (eqKernelAFB (sp.sp1.point.drop 13)) sp.sp1.weights
      (eqKernelAFB ((sp.sp2.point.take 13).drop 10)) (eqKernelAFB (sp.sp2.point.drop 13)) sp.eqZ2 sp.lA2
      (Array.ofFn (n := 13) fun b => PhB.wPlaneWt o.ry o.c0 o.c1 b.1) f g
      32 0 rfl lo hi sA (sigArr0 (lo.headD 0)) tau13Arr0 0 0
    rw [hf0, hg0, frobFE2_zero, frobFE2_zero, add_zero, zero_add, ← sp.h2] at h
    exact h
  · rfl

theorem frobDot8_eq (sp : KClaimF × KClaimF) (o : OutBF) (μ : FE2) (ts f g lo hi s : List FE2)
    (hlo : lo.length = 8) (hhi : hi.length = 6) :
    frobDot8 sp o μ f g lo hi s s.toArray =
      dot8 (frobCombineF (frobBundleOfF sp o μ ts) f g).f lo hi s := by
  unfold frobDot8
  dsimp only
  split_ifs with hsp
  · have hmap0L : ∀ l : List FE2, l.map (frobFE2 0) = l := fun l => List.map_id'' (fun _ => rfl) l
    have hmap0A : ∀ a : Array FE2, a.map (frobFE2 0) = a := fun a => by
      apply Array.ext'; simp [Array.toList_map, hmap0L]
    set cArr := Array.ofFn (n := 32) fun k : Fin 32 => m2B (f.getD (k.1 / 8) 0) (g.getD (k.1 % 8) 0)
    have hgo := frobDot8Go_eq sp o μ cArr lo hi s hsp.1 hsp.2 hlo hhi 32 0 (by norm_num) 0
    rw [hmap0L lo, hmap0L hi, hmap0L s, hmap0A, hmap0A, zero_add] at hgo
    rw [hgo]
    unfold frobCombineF frobBundleOfF dot8
    dsimp only
    simp_rw [sumR_eq_sum', Finset.sum_mul]
    rw [Finset.sum_comm (s := range 256) (t := (univ : Finset (Fin 4)))]
    have hsplit32 : ∀ F : Fin 32 → FE2, ∑ i : Fin 32, F i =
        ∑ p : Fin 4, ∑ q : Fin 8, F ⟨8 * p.1 + q.1, by omega⟩ := by
      intro F
      let G : ℕ → FE2 := fun n => if h : n < 32 then F ⟨n, h⟩ else 0
      have hL : (∑ i : Fin 32, F i) = ∑ n ∈ range 32, G n := by
        rw [← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun i _ => by simp [G, i.2]
      have hR : (∑ p : Fin 4, ∑ q : Fin 8, F ⟨8 * p.1 + q.1, by omega⟩) =
          ∑ p ∈ range 4, ∑ q ∈ range 8, G (8 * p + q) := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun q _ => by
          have hk : 8 * p.1 + q.1 < 32 := by omega
          simp [G, hk]
      rw [hL, hR]
      have go : ∀ n, ∑ i ∈ range (n * 8), G i = ∑ p ∈ range n, ∑ q ∈ range 8, G (8 * p + q) := by
        intro n; induction n with
        | zero => simp
        | succ n ih =>
          rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ (n := n)]
          refine congrArg (HAdd.hAdd _) (Finset.sum_congr rfl fun q _ => congrArg G (by ring))
      exact go 4
    rw [hsplit32]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm (s := range 256) (t := (univ : Finset (Fin 8)))]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hk : 8 * p.1 + q.1 < 32 := by omega
    simp only [Nat.zero_add]
    rw [getD_ofFn 32 _ 0 (8 * p.1 + q.1) hk]
    dsimp only
    rw [show (8 * p.1 + q.1) / 8 = p.1 by omega, show (8 * p.1 + q.1) % 8 = q.1 by omega, m2B_mul]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  · unfold frobCombineF frobBundleOfF dot8; rfl

/-! ### `split62Dot8`: 13+8 split on `21` `K`-vars (`lo7 ++ cubePtF 6 jLo`, `cubePtF 2 jHi ++ hi`) -/

def split62Dot8 (fA fB : List FE2 → FE2) (lo7 hi : List FE2) (sA : Array FE2) : FE2 :=
  let aArr := Array.ofFn (n := 64) fun jLo => fA (lo7 ++ cubePtF 6 jLo.1)
  sumRangeFE2 4 fun jHi =>
    let bVal := fB (cubePtF 2 jHi ++ hi)
    m2B bVal (sumRangeFE2 64 fun jLo => m2B (aArr.getD jLo 0) (sA.getD (64 * jHi + jLo) 0))

theorem split62Dot8_eq (fA fB : List FE2 → FE2) (lo7 hi s : List FE2)
    (hlo : lo7.length = 7) (_hhi : hi.length = 6) :
    split62Dot8 fA fB lo7 hi s.toArray = dot8_21 (fun x => m2B (fA (x.take 13)) (fB (x.drop 13))) lo7 hi s := by
  unfold split62Dot8 dot8_21
  dsimp only
  simp only [sumRangeFE2_eq, m2B_mul, sumR_eq_sum']
  have h256 : (256 : ℕ) = 4 * 64 := rfl
  rw [h256]
  have hsum_mul : ∀ (g : ℕ → FE2), ∑ j ∈ Finset.range (4 * 64), g j =
      ∑ jHi ∈ Finset.range 4, ∑ jLo ∈ Finset.range 64, g (64 * jHi + jLo) := by
    intro g
    have go : ∀ k, ∑ j ∈ Finset.range (k * 64), g j =
        ∑ jHi ∈ Finset.range k, ∑ jLo ∈ Finset.range 64, g (64 * jHi + jLo) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.succ_mul, Finset.sum_range_add, ih,
          Finset.sum_range_succ (fun jHi => ∑ jLo ∈ Finset.range 64, g (64 * jHi + jLo))]
        refine congrArg (_ + ·) (Finset.sum_congr rfl fun jLo _ => by congr 1; ring)
    exact go 4
  rw [hsum_mul]
  refine Finset.sum_congr rfl fun jHi _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun jLo hjLo => ?_
  have hjLo' : jLo < 64 := Finset.mem_range.mp hjLo
  have hcube : cubePtF 8 (64 * jHi + jLo) = cubePtF 6 jLo ++ cubePtF 2 jHi :=
    cubePtF_split 6 2 jHi jLo hjLo'
  have htake : (lo7 ++ cubePtF 8 (64 * jHi + jLo) ++ hi).take 13 = lo7 ++ cubePtF 6 jLo := by
    rw [hcube, show lo7 ++ (cubePtF 6 jLo ++ cubePtF 2 jHi) ++ hi =
      (lo7 ++ cubePtF 6 jLo) ++ (cubePtF 2 jHi ++ hi) by simp [List.append_assoc]]
    rw [List.take_left' (by simp [hlo, cubePtF_length])]
  have hdrop : (lo7 ++ cubePtF 8 (64 * jHi + jLo) ++ hi).drop 13 = cubePtF 2 jHi ++ hi := by
    rw [hcube, show lo7 ++ (cubePtF 6 jLo ++ cubePtF 2 jHi) ++ hi =
      (lo7 ++ cubePtF 6 jLo) ++ (cubePtF 2 jHi ++ hi) by simp [List.append_assoc]]
    rw [List.drop_left' (by simp [hlo, cubePtF_length])]
  have ha : (Array.ofFn (n := 64) fun i => fA (lo7 ++ cubePtF 6 i.1)).getD jLo 0 = fA (lo7 ++ cubePtF 6 jLo) :=
    getD_ofFn 64 _ 0 jLo hjLo'
  rw [htake, hdrop, ha, getD_toArray]
  ring

def cInDot8_21 (kc lo7 hi s : List FE2) (sA : Array FE2) : FE2 :=
  if (kc.take 10).length = 10 then
    split62Dot8 (fun u => m2B (eqPtFB (kc.take 10) (u.take 10)) (eqMask7B ((kc.take 13).drop 10) (u.drop 10)))
      (fun v => (laneSFB (kc.drop 13) [] 0 25 8 0).f v) lo7 hi sA
  else dot8_21 (cInBFB kc).f lo7 hi s

theorem cInDot8_21_eq (kc lo7 hi s : List FE2) (hlo : lo7.length = 7) (hhi : hi.length = 6) :
    cInDot8_21 kc lo7 hi s s.toArray = dot8_21 (cInBFB kc).f lo7 hi s := by
  unfold cInDot8_21 cInBFB
  dsimp only
  split_ifs with hr
  · rw [split62Dot8_eq _ _ lo7 hi s hlo hhi]
    refine dot8_21_congr fun j _ => ?_
    simp only [hr, List.take_take, show min 10 13 = 10 by norm_num, List.drop_take,
      show 13 - 10 = 3 by norm_num, List.drop_drop, show 10 + 3 = 13 by norm_num]
  · rfl

/-! ### `laneDot8Safe21`: lane-sum dot product on `21` `K`-vars -/

private theorem bitsF_drop : ∀ (a b m : ℕ), ((bitsF m (a + b) : List FE2).drop a) = bitsF (m / 2 ^ a) b
  | 0, b, m => by simp
  | a + 1, b, m => by
    rw [Nat.succ_add, bitsF, List.drop_succ_cons, bitsF_drop a b (m / 2),
      Nat.div_div_eq_div_mul, pow_succ, mul_comm]

private theorem bitsF_take : ∀ (a b m : ℕ), ((bitsF m (a + b) : List FE2).take a) = bitsF m a
  | 0, b, m => by simp [bitsF]
  | a + 1, b, m => by
    rw [Nat.succ_add, bitsF, List.take_succ_cons, bitsF_take a b (m / 2), bitsF]

private theorem eqKernelAFB_getD_lt (p : List FE2) (i : ℕ) (hi : i < 2 ^ p.length) :
    (eqKernelAFB p).getD i 0 = eqAtF p i := by
  rw [eqKernelAFB_eq, eqKernelAF_getD]; simp only [hi, ↓reduceIte]

def laneDot8Safe21 (lam p : List FE2) (base n w : ℕ) (lo7 hi : List FE2) (hiTab : Array FE2)
    (s : List FE2) (sA : Array FE2) : FE2 :=
  if 7 ≤ p.length ∧ p.length ≤ 15 ∧ p.length + w = 21 then
    let r := 15 - p.length
    let p2r := 2 ^ r
    let eLo := eqPtFB (p.take 7) lo7
    let folded := foldHalveN (p.drop 7) 128 sA
    m2B eLo (sumRangeFE2 n fun l =>
      let m := base + l
      let q := m / p2r
      let eHi := if q < 64 then hiTab.getD q 0 else eqAtFB hi q
      m2B (eqAtFB lam l) (m2B eHi (folded.getD (m % p2r) 0)))
  else if p.length + w = 21 then
    sumRangeFE2 n fun l => m2B (eqAtFB lam l) (pcDot8_21 (p ++ bitsF (base + l) w) lo7 hi sA)
  else dot8_21 (laneSFB lam p base n w 0).f lo7 hi s

theorem laneDot8Safe21_eq (lam p : List FE2) (base n w : ℕ) (v : FE2) (lo7 hi : List FE2) (hiTab : Array FE2)
    (s : List FE2) (hlo : lo7.length = 7) (hhi : hi.length = 6) (hhiTab : hiTab = eqKernelAFB hi) :
    laneDot8Safe21 lam p base n w lo7 hi hiTab s s.toArray = dot8_21 (laneSFB lam p base n w v).f lo7 hi s := by
  unfold laneDot8Safe21 laneSFB
  dsimp only
  split_ifs with hmid hlen
  · obtain ⟨hp7, hp15, hpw⟩ := hmid
    rw [dot8_21_sumRangeFE2]
    simp only [sumRangeFE2_eq, m2B_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    set m := base + l
    set r := 15 - p.length
    have hw : w = r + 6 := by omega
    have hpc := pcDot8_21_eq (p ++ bitsF m w) lo7 hi s (by simp [bitsF_length, hpw]) hlo hhi
    have hdot : dot8_21 (fun x => eqAtFB lam l * eqPtFB (p ++ bitsF m w) x) lo7 hi s =
        eqAtFB lam l * pcDot8_21 (p ++ bitsF m w) lo7 hi s.toArray := by
      rw [dot8_21_mul_left, ← hpc]
    rw [hdot]
    unfold pcDot8_21
    rw [m2B_mul, m2B_mul]
    have htake7 : (p ++ bitsF m w).take 7 = p.take 7 := List.take_append_of_le_length hp7
    have hdrop15 : (p ++ bitsF m w).drop 15 = bitsF (m / 2 ^ r) 6 := by
      rw [List.drop_append, List.drop_eq_nil_of_le hp15, List.nil_append, hw, bitsF_drop]
    have hmid8 : ((p ++ bitsF m w).drop 7).take 8 = p.drop 7 ++ bitsF m r := by
      rw [List.drop_append_of_le_length hp7, List.take_append, List.take_of_length_le (by simp; omega)]
      have hlen_d : 8 - (p.drop 7).length = r := by simp; omega
      rw [hlen_d, hw, bitsF_take]
    have heHi : (if m / 2 ^ r < 64 then hiTab.getD (m / 2 ^ r) 0 else eqAtFB hi (m / 2 ^ r)) =
        eqPtFB (bitsF (m / 2 ^ r) 6) hi := by
      rw [← hhi, ← eqAtF_eq_eqPtFB_bitsF' hi (m / 2 ^ r)]
      split_ifs with hq
      · rw [hhiTab, eqKernelAFB_getD_lt hi _ (by rw [hhi]; exact hq)]
      · exact eqAtFB_eq hi (m / 2 ^ r)
    have hfold : mleFold8 (p.drop 7 ++ bitsF m r) s.toArray =
        (foldHalveN (p.drop 7) 128 s.toArray).getD (m % 2 ^ r) 0 := by
      rw [mleFold8_eq, mleFoldA_eq, List.drop_zero, mleFoldB_eq]
      have hlen8 : (p.drop 7).length + r = 8 := by simp; omega
      have hsum1 : sumR (fun j => s.getD j 0 * eqBitsF 8 j (p.drop 7 ++ bitsF m r)) (2 ^ 8) =
          sumR (fun j => s.toArray.getD j 0 * eqBitsF ((p.drop 7).length + r) j (p.drop 7 ++ bitsF m r))
            (2 ^ ((p.drop 7).length + r)) := by
        rw [hlen8]
        exact sumR_congr' _ _ (2 ^ 8) fun j _ => by rw [getD_toArray]
      rw [hsum1, sumR_foldHalveN (p.drop 7) r (bitsF m r) s.toArray, sumR_eqBitsF_bitsF]
      rw [show 2 ^ ((p.drop 7).length + r - 1) = 128 by rw [hlen8]; norm_num]
    rw [htake7, hdrop15, hmid8, heHi, hfold]
    ring
  · rw [dot8_21_sumRangeFE2]
    simp only [sumRangeFE2_eq]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [m2B_mul, pcDot8_21_eq _ lo7 hi s (by simp [bitsF_length, hlen]) hlo hhi, ← dot8_21_mul_left]
    exact dot8_21_congr fun j _ => (m2B_mul _ _).symm
  · rfl

/-! ### `cMBDot8_21`: meet-in-the-middle `cmTabFB` dot product on `lo7 ++ cubePtF 8 j ++ [h0]` -/

@[inline] def m2Bnz (w x : FE2) : FE2 :=
  if w == 0 || x == 0 then 0 else m2B w x

private theorem m2Bnz_eq (w x : FE2) : m2Bnz w x = w * x := by
  unfold m2Bnz
  by_cases hw : w = 0
  · simp [hw]
  · by_cases hx : x = 0 <;> simp [hw, hx, m2B_mul]

def cmStepFB (ρ lam : List FE2) (y : FE2) (X L : ℕ) (nxt : Array FE2) : Array FE2 :=
  let w00 := cmWF ρ lam y 0 0 0
  let w01 := cmWF ρ lam y 0 0 1
  let w02 := cmWF ρ lam y 0 1 0
  let w03 := cmWF ρ lam y 0 1 1
  let w10 := cmWF ρ lam y 1 0 0
  let w11 := cmWF ρ lam y 1 0 1
  let w12 := cmWF ρ lam y 1 1 0
  let w13 := cmWF ρ lam y 1 1 1
  Array.ofFn (n := 72) fun i =>
    let q := i.1 / 4
    let X' := X + i.1 / 2 % 2
    let L' := L + i.1 % 2
    if q % 2 == 0 then
      (if w00 == 0 then 0 else m2Bnz w00 (nxt.getD (C44.cmIdx 0 0 q X' L' X L) 0)) +
      (if w01 == 0 then 0 else m2Bnz w01 (nxt.getD (C44.cmIdx 0 1 q X' L' X L) 0)) +
      ((if w02 == 0 then 0 else m2Bnz w02 (nxt.getD (C44.cmIdx 1 0 q X' L' X L) 0)) +
       (if w03 == 0 then 0 else m2Bnz w03 (nxt.getD (C44.cmIdx 1 1 q X' L' X L) 0)))
    else
      (if w10 == 0 then 0 else m2Bnz w10 (nxt.getD (C44.cmIdx 0 0 q X' L' X L) 0)) +
      (if w11 == 0 then 0 else m2Bnz w11 (nxt.getD (C44.cmIdx 0 1 q X' L' X L) 0)) +
      ((if w12 == 0 then 0 else m2Bnz w12 (nxt.getD (C44.cmIdx 1 0 q X' L' X L) 0)) +
       (if w13 == 0 then 0 else m2Bnz w13 (nxt.getD (C44.cmIdx 1 1 q X' L' X L) 0)))

private theorem ite_zero_m2Bnz (w x : FE2) : (if (w == 0) = true then 0 else m2Bnz w x) = w * x := by
  by_cases hw : w = 0
  · simp [hw]
  · simp [hw, m2Bnz_eq]

def cmApplyFB (ρ lam : List FE2) : List FE2 → ℕ → ℕ → Array FE2 → Array FE2
  | [], _, _, acc => acc
  | y :: Y, X, L, acc => cmStepFB ρ lam y X L (cmApplyFB ρ.tail lam.tail Y (X / 2) (L / 2) acc)

private theorem cmIdx_lt_72 (a b idx X L : ℕ) (ha : a < 2) (hb : b < 2) (hidx : idx < 72) :
    C44.cmIdx a b (idx / 4) (X + idx / 2 % 2) (L + idx % 2) X L < 72 := by
  unfold C44.cmIdx C44.cmHalf
  rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;>
    rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl <;> omega

private theorem cmStepFB_eq_cmTabFB_cons (ρ lam : List FE2) (y : FE2) (Y : List FE2) (X L : ℕ) :
    cmTabFB ρ lam (y :: Y) X L = cmStepFB ρ lam y X L (cmTabFB ρ.tail lam.tail Y (X / 2) (L / 2)) := by
  rw [cmTabFB]; unfold cmStepFB; dsimp only; congr 1; funext i
  have hws : ∀ k < 8,
      (Array.ofFn (n := 8) fun k : Fin 8 => cmWF ρ lam y (k.1 / 4) (k.1 / 2 % 2) (k.1 % 2)).getD k 0 =
        cmWF ρ lam y (k / 4) (k / 2 % 2) (k % 2) := fun k hk => getD_ofFn 8 _ 0 k hk
  have hp : i.1 / 4 % 2 = 0 ∨ i.1 / 4 % 2 = 1 := by omega
  rcases hp with h0 | h1
  · simp only [h0, beq_self_eq_true, ↓reduceIte, m2B_mul, ite_zero_m2Bnz]
    rw [hws 0 (by norm_num), hws 1 (by norm_num), hws 2 (by norm_num), hws 3 (by norm_num)]
  · simp only [h1, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, m2B_mul, ite_zero_m2Bnz]
    rw [hws 4 (by norm_num), hws 5 (by norm_num), hws 6 (by norm_num), hws 7 (by norm_num)]

private theorem cmTabFB_append : ∀ (Y1 Y2 ρ lam : List FE2) (X L : ℕ),
    cmTabFB ρ lam (Y1 ++ Y2) X L =
      cmApplyFB ρ lam Y1 X L (cmTabFB (ρ.drop Y1.length) (lam.drop Y1.length) Y2 (X / 2 ^ Y1.length) (L / 2 ^ Y1.length))
  | [], Y2, ρ, lam, X, L => by simp [cmApplyFB]
  | y :: Y1, Y2, ρ, lam, X, L => by
    simp only [List.cons_append, cmApplyFB, List.length_cons]
    rw [cmStepFB_eq_cmTabFB_cons]
    have h1 := cmTabFB_append Y1 Y2 ρ.tail lam.tail (X / 2) (L / 2)
    have hρ : ρ.tail.drop Y1.length = ρ.drop (Y1.length + 1) := by cases ρ <;> simp [List.drop_succ_cons]
    have hlam : lam.tail.drop Y1.length = lam.drop (Y1.length + 1) := by cases lam <;> simp [List.drop_succ_cons]
    have hX : X / 2 / 2 ^ Y1.length = X / 2 ^ (Y1.length + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ, mul_comm]
    have hL : L / 2 / 2 ^ Y1.length = L / 2 ^ (Y1.length + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ, mul_comm]
    rw [hρ, hlam, hX, hL] at h1
    rw [h1]

private theorem getD_ofFn72 (f : Fin 72 → FE2) (idx : ℕ) (h : idx < 72) :
    (Array.ofFn (n := 72) f).getD idx 0 = f ⟨idx, h⟩ := getD_ofFn 72 f 0 idx h

private theorem cmStepFB_linear (ρ lam : List FE2) (y : FE2) (X L : ℕ)
    (n : ℕ) (A : ℕ → Array FE2) (acc : Array FE2)
    (hacc : ∀ idx < 72, acc.getD idx 0 = sumR (fun j => (A j).getD idx 0) n) :
    ∀ idx < 72, (cmStepFB ρ lam y X L acc).getD idx 0 =
      sumR (fun j => (cmStepFB ρ lam y X L (A j)).getD idx 0) n := by
  intro idx hidx
  simp only [cmStepFB, getD_ofFn72 _ idx hidx, ite_zero_m2Bnz]
  split_ifs <;>
  · rw [hacc _ (cmIdx_lt_72 0 0 idx X L (by norm_num) (by norm_num) hidx),
        hacc _ (cmIdx_lt_72 0 1 idx X L (by norm_num) (by norm_num) hidx),
        hacc _ (cmIdx_lt_72 1 0 idx X L (by norm_num) (by norm_num) hidx),
        hacc _ (cmIdx_lt_72 1 1 idx X L (by norm_num) (by norm_num) hidx)]
    simp_rw [← sumR_mul_left, ← sumR_add_fn]

private theorem cmApplyFB_linear : ∀ (Y ρ lam : List FE2) (X L n : ℕ) (A : ℕ → Array FE2) (acc : Array FE2),
    (∀ idx < 72, acc.getD idx 0 = sumR (fun j => (A j).getD idx 0) n) →
    ∀ idx < 72, (cmApplyFB ρ lam Y X L acc).getD idx 0 =
      sumR (fun j => (cmApplyFB ρ lam Y X L (A j)).getD idx 0) n
  | [], _, _, _, _, _, _, _, hacc, idx, hidx => hacc idx hidx
  | y :: Y, ρ, lam, X, L, n, A, acc, hacc, idx, hidx => by
    simp only [cmApplyFB]
    exact cmStepFB_linear ρ lam y X L n (fun j => cmApplyFB ρ.tail lam.tail Y (X / 2) (L / 2) (A j))
      (cmApplyFB ρ.tail lam.tail Y (X / 2) (L / 2) acc)
      (cmApplyFB_linear Y ρ.tail lam.tail (X / 2) (L / 2) n A acc hacc) idx hidx

private theorem cmApplyFB_congr : ∀ (Y ρ lam : List FE2) (X L : ℕ) (A B : Array FE2),
    (∀ idx < 72, A.getD idx 0 = B.getD idx 0) →
    ∀ idx < 72, (cmApplyFB ρ lam Y X L A).getD idx 0 = (cmApplyFB ρ lam Y X L B).getD idx 0
  | [], _, _, _, _, _, _, h, idx, hidx => h idx hidx
  | y :: Y, ρ, lam, X, L, A, B, h, idx, hidx => by
    simp only [cmApplyFB, cmStepFB, getD_ofFn72 _ idx hidx, ite_zero_m2Bnz]
    split_ifs <;>
    · rw [cmApplyFB_congr Y ρ.tail lam.tail (X / 2) (L / 2) A B h _ (cmIdx_lt_72 0 0 idx X L (by norm_num) (by norm_num) hidx),
          cmApplyFB_congr Y ρ.tail lam.tail (X / 2) (L / 2) A B h _ (cmIdx_lt_72 0 1 idx X L (by norm_num) (by norm_num) hidx),
          cmApplyFB_congr Y ρ.tail lam.tail (X / 2) (L / 2) A B h _ (cmIdx_lt_72 1 0 idx X L (by norm_num) (by norm_num) hidx),
          cmApplyFB_congr Y ρ.tail lam.tail (X / 2) (L / 2) A B h _ (cmIdx_lt_72 1 1 idx X L (by norm_num) (by norm_num) hidx)]

private theorem cmApplyFB_scale : ∀ (Y ρ lam : List FE2) (X L : ℕ) (c : FE2) (A : Array FE2),
    ∀ idx < 72, (cmApplyFB ρ lam Y X L (Array.ofFn (n := 72) fun i => A.getD i.1 0 * c)).getD idx 0 =
      (cmApplyFB ρ lam Y X L A).getD idx 0 * c
  | [], _, _, _, _, c, A, idx, hidx => by simp [cmApplyFB, getD_ofFn72 _ idx hidx]
  | y :: Y, ρ, lam, X, L, c, A, idx, hidx => by
    simp only [cmApplyFB, cmStepFB, getD_ofFn72 _ idx hidx, ite_zero_m2Bnz]
    split_ifs <;>
    · rw [cmApplyFB_scale Y ρ.tail lam.tail (X / 2) (L / 2) c A _ (cmIdx_lt_72 0 0 idx X L (by norm_num) (by norm_num) hidx),
          cmApplyFB_scale Y ρ.tail lam.tail (X / 2) (L / 2) c A _ (cmIdx_lt_72 0 1 idx X L (by norm_num) (by norm_num) hidx),
          cmApplyFB_scale Y ρ.tail lam.tail (X / 2) (L / 2) c A _ (cmIdx_lt_72 1 0 idx X L (by norm_num) (by norm_num) hidx),
          cmApplyFB_scale Y ρ.tail lam.tail (X / 2) (L / 2) c A _ (cmIdx_lt_72 1 1 idx X L (by norm_num) (by norm_num) hidx)]
      ring

def arrAdd72 (a b : Array FE2) : Array FE2 :=
  Array.ofFn (n := 72) fun i => a.getD i.1 0 + b.getD i.1 0

def cmFoldBits (ρ lam : List FE2) : ℕ → ℕ → ℕ → (ℕ → Array FE2) → Array FE2
  | 0, _, _, f => f 0
  | k + 1, X, L, f =>
    arrAdd72
      (cmStepFB ρ lam 0 X L (cmFoldBits ρ.tail lam.tail k (X / 2) (L / 2) (fun u => f (2 * u))))
      (cmStepFB ρ lam 1 X L (cmFoldBits ρ.tail lam.tail k (X / 2) (L / 2) (fun u => f (2 * u + 1))))

private theorem sumR_even_odd (g : ℕ → FE2) : ∀ n,
    sumR g (2 * n) = sumR (fun u => g (2 * u)) n + sumR (fun u => g (2 * u + 1)) n
  | 0 => by simp [sumR]
  | n + 1 => by
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, sumR, sumR, sumR, sumR, sumR_even_odd g n]; ring

private theorem cmFoldBits_eq : ∀ (k : ℕ) (ρ lam : List FE2) (X L : ℕ) (f : ℕ → Array FE2),
    ∀ idx < 72, (cmFoldBits ρ lam k X L f).getD idx 0 =
      sumR (fun j => (cmApplyFB ρ lam (cubePtF k j) X L (f j)).getD idx 0) (2 ^ k)
  | 0, ρ, lam, X, L, f, idx, _ => by simp [cmFoldBits, cmApplyFB, cubePtF, sumR]
  | k + 1, ρ, lam, X, L, f, idx, hidx => by
    rw [cmFoldBits, arrAdd72, getD_ofFn72 _ idx hidx]
    rw [cmStepFB_linear ρ lam 0 X L (2 ^ k)
          (fun u => cmApplyFB ρ.tail lam.tail (cubePtF k u) (X / 2) (L / 2) (f (2 * u))) _
          (cmFoldBits_eq k ρ.tail lam.tail (X / 2) (L / 2) (fun u => f (2 * u))) idx hidx,
        cmStepFB_linear ρ lam 1 X L (2 ^ k)
          (fun u => cmApplyFB ρ.tail lam.tail (cubePtF k u) (X / 2) (L / 2) (f (2 * u + 1))) _
          (cmFoldBits_eq k ρ.tail lam.tail (X / 2) (L / 2) (fun u => f (2 * u + 1))) idx hidx]
    rw [pow_succ, mul_comm (2 ^ k) 2, sumR_even_odd]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine sumR_congr' _ _ (2 ^ k) fun u _ => ?_
      rw [cubePtF_eq_bitsF (k + 1) (2 * u), bitsF_two_mul, ← cubePtF_eq_bitsF]; rfl
    · refine sumR_congr' _ _ (2 ^ k) fun u _ => ?_
      rw [cubePtF_eq_bitsF (k + 1) (2 * u + 1), bitsF_two_mul_add_one, ← cubePtF_eq_bitsF]; rfl

def cmTabDot8_21 (ρ lam lo7 : List FE2) (h0 : FE2) (X L : ℕ) (sA : Array FE2) : FE2 :=
  let rHi : Array (Array FE2) := Array.ofFn (n := 16) fun jHi =>
    cmTabFB (ρ.drop 11) (lam.drop 11) (cubePtF 4 jHi.1 ++ [h0]) (X / 2048) (L / 2048)
  let leaf : ℕ → Array FE2 := fun jLo => Array.ofFn (n := 72) fun i =>
    sumRangeFE2 16 fun jHi =>
      m2Bnz ((rHi.getD jHi #[]).getD i.1 0) (sA.getD (16 * jHi + jLo) 0)
  let mid := cmFoldBits (ρ.drop 7) (lam.drop 7) 4 (X / 128) (L / 128) leaf
  (cmApplyFB ρ lam lo7 X L mid).getD 0 0

theorem cmTabDot8_21_eq (ρ lam lo7 hi s : List FE2) (X L : ℕ) (hlo : lo7.length = 7) (hhi : hi.length = 6) :
    cmTabDot8_21 ρ lam lo7 (hi.headD 0) X L s.toArray =
      dot8_21 (fun x => (cmTabFB ρ lam ((x.take 21).take 16) X L).getD 0 0) lo7 hi s := by
  unfold cmTabDot8_21 dot8_21
  dsimp only
  set h0 := hi.headD 0
  set rHi : Array (Array FE2) := Array.ofFn (n := 16) fun jHi =>
    cmTabFB (ρ.drop 11) (lam.drop 11) (cubePtF 4 jHi.1 ++ [h0]) (X / 2048) (L / 2048) with hrHi
  set leaf : ℕ → Array FE2 := fun jLo => Array.ofFn (n := 72) fun i =>
    sumRangeFE2 16 fun jHi =>
      m2Bnz ((rHi.getD jHi #[]).getD i.1 0) (s.toArray.getD (16 * jHi + jLo) 0) with hleaf
  have hmid : ∀ idx < 72,
      (cmFoldBits (ρ.drop 7) (lam.drop 7) 4 (X / 128) (L / 128) leaf).getD idx 0 =
        sumR (fun jLo => (cmApplyFB (ρ.drop 7) (lam.drop 7) (cubePtF 4 jLo) (X / 128) (L / 128) (leaf jLo)).getD idx 0) 16 :=
    fun idx hidx => cmFoldBits_eq 4 (ρ.drop 7) (lam.drop 7) (X / 128) (L / 128) leaf idx hidx
  rw [cmApplyFB_linear lo7 ρ lam X L 16
    (fun jLo => cmApplyFB (ρ.drop 7) (lam.drop 7) (cubePtF 4 jLo) (X / 128) (L / 128) (leaf jLo)) _ hmid 0 (by norm_num)]
  have hinner : ∀ jLo < 16,
      (cmApplyFB ρ lam lo7 X L (cmApplyFB (ρ.drop 7) (lam.drop 7) (cubePtF 4 jLo) (X / 128) (L / 128) (leaf jLo))).getD 0 0 =
        sumR (fun jHi => (cmTabFB ρ lam (lo7 ++ cubePtF 8 (16 * jHi + jLo) ++ [h0]) X L).getD 0 0 * s.getD (16 * jHi + jLo) 0) 16 := by
    intro jLo hjLo
    have hleaf_eq : ∀ idx < 72, (leaf jLo).getD idx 0 =
        sumR (fun jHi => (Array.ofFn (n := 72) fun i =>
          (cmTabFB (ρ.drop 11) (lam.drop 11) (cubePtF 4 jHi ++ [h0]) (X / 2048) (L / 2048)).getD i.1 0 *
            s.getD (16 * jHi + jLo) 0).getD idx 0) 16 := by
      intro idx hidx
      rw [hleaf]
      simp only [getD_ofFn72 _ idx hidx, sumRangeFE2_eq, sumR_eq_sum', m2Bnz_eq]
      refine Finset.sum_congr rfl fun jHi hjHi => ?_
      have hjHi' : jHi < 16 := Finset.mem_range.mp hjHi
      have hr : rHi.getD jHi #[] = cmTabFB (ρ.drop 11) (lam.drop 11) (cubePtF 4 jHi ++ [h0]) (X / 2048) (L / 2048) :=
        getD_ofFn 16 _ #[] jHi hjHi'
      rw [hr]
      exact congrArg (_ * ·) (getD_toArray s (16 * jHi + jLo))
    have hstep1 := cmApplyFB_linear (cubePtF 4 jLo) (ρ.drop 7) (lam.drop 7) (X / 128) (L / 128) 16 _ _ hleaf_eq
    rw [cmApplyFB_linear lo7 ρ lam X L 16 _ _ hstep1 0 (by norm_num)]
    refine sumR_congr' _ _ 16 fun jHi _ => ?_
    set A0 := cmTabFB (ρ.drop 11) (lam.drop 11) (cubePtF 4 jHi ++ [h0]) (X / 2048) (L / 2048)
    set c0 := s.getD (16 * jHi + jLo) 0
    have hsc1 : ∀ idx < 72,
        (cmApplyFB (ρ.drop 7) (lam.drop 7) (cubePtF 4 jLo) (X / 128) (L / 128)
          (Array.ofFn (n := 72) fun i => A0.getD i.1 0 * c0)).getD idx 0 =
        (Array.ofFn (n := 72) fun i =>
          (cmApplyFB (ρ.drop 7) (lam.drop 7) (cubePtF 4 jLo) (X / 128) (L / 128) A0).getD i.1 0 * c0).getD idx 0 := by
      intro idx hidx
      rw [getD_ofFn72 _ idx hidx]
      exact cmApplyFB_scale (cubePtF 4 jLo) (ρ.drop 7) (lam.drop 7) (X / 128) (L / 128) c0 A0 idx hidx
    rw [cmApplyFB_congr lo7 ρ lam X L _ _ hsc1 0 (by norm_num),
        cmApplyFB_scale lo7 ρ lam X L c0 _ 0 (by norm_num)]
    refine congrArg (· * c0) ?_
    have hcube := cubePtF_split 4 4 jHi jLo hjLo
    have htab : cmTabFB ρ lam (lo7 ++ (cubePtF 4 jLo ++ cubePtF 4 jHi) ++ [h0]) X L =
        cmApplyFB ρ lam lo7 X L (cmApplyFB (ρ.drop 7) (lam.drop 7) (cubePtF 4 jLo) (X / 128) (L / 128) A0) := by
      rw [show lo7 ++ (cubePtF 4 jLo ++ cubePtF 4 jHi) ++ [h0] =
        lo7 ++ (cubePtF 4 jLo ++ (cubePtF 4 jHi ++ [h0])) by simp [List.append_assoc]]
      rw [cmTabFB_append lo7 _ ρ lam X L, hlo]
      rw [cmTabFB_append (cubePtF 4 jLo) (cubePtF 4 jHi ++ [h0]) (ρ.drop 7) (lam.drop 7) (X / 2 ^ 7) (L / 2 ^ 7)]
      simp only [cubePtF_length, List.drop_drop, Nat.div_div_eq_div_mul]
      rfl
    rw [show (16 : ℕ) = 2 ^ 4 by norm_num, hcube, htab]
  rw [sumR_congr' _ _ 16 hinner]
  simp only [sumR_eq_sum']
  rw [Finset.sum_comm]
  have h256 : (256 : ℕ) = 16 * 16 := rfl
  rw [h256]
  have hsplit16 : ∀ (g : ℕ → FE2), ∑ j ∈ Finset.range (16 * 16), g j =
      ∑ jHi ∈ Finset.range 16, ∑ jLo ∈ Finset.range 16, g (16 * jHi + jLo) := by
    intro g
    have go : ∀ k, ∑ j ∈ Finset.range (k * 16), g j =
        ∑ jHi ∈ Finset.range k, ∑ jLo ∈ Finset.range 16, g (16 * jHi + jLo) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.succ_mul, Finset.sum_range_add, ih,
          Finset.sum_range_succ (fun jHi => ∑ jLo ∈ Finset.range 16, g (16 * jHi + jLo))]
        refine congrArg (_ + ·) (Finset.sum_congr rfl fun jLo _ => by congr 1; ring)
    exact go 16
  rw [hsplit16]
  refine Finset.sum_congr rfl fun jHi _ => Finset.sum_congr rfl fun jLo _ => ?_
  cases hi with
  | nil => simp at hhi
  | cons a hi' =>
    have ht16 : ((lo7 ++ cubePtF 8 (16 * jHi + jLo) ++ (a :: hi')).take 21).take 16 =
        lo7 ++ cubePtF 8 (16 * jHi + jLo) ++ [a] := by
      rw [List.take_take, show min 16 21 = 16 by norm_num, List.take_append]
      have hl15 : (lo7 ++ cubePtF 8 (16 * jHi + jLo)).length = 15 := by simp [hlo, cubePtF_length]
      rw [List.take_of_length_le (by omega), hl15]
      rfl
    rw [ht16]; rfl

/-- Zero-skipping `cmTabFB` via `cmApplyFB` (skips zero `cmWF` weights and zero `nxt` entries). -/
def cmTabFBnz (ρ lam Y : List FE2) (X L : ℕ) : Array FE2 :=
  cmApplyFB ρ lam Y X L (cmTabFB (ρ.drop Y.length) (lam.drop Y.length) [] (X / 2 ^ Y.length) (L / 2 ^ Y.length))

private theorem cmTabFBnz_eq (ρ lam Y : List FE2) (X L : ℕ) : cmTabFBnz ρ lam Y X L = cmTabFB ρ lam Y X L := by
  unfold cmTabFBnz
  have h := cmTabFB_append Y [] ρ lam X L
  simp only [List.append_nil] at h
  exact h.symm

/-- Binary-tree evaluation of `cmApplyFB ρ lam (cubePtF k j) X L v` for all `j < 2^k` in `2^(k+1) - 2` steps
(`30` calls instead of `64` for `k = 4`). -/
def cmTree (ρ lam : List FE2) : ℕ → ℕ → ℕ → Array FE2 → Array (Array FE2)
  | 0, _, _, v => #[v]
  | k + 1, X, L, v =>
    let t := cmTree ρ.tail lam.tail k (X / 2) (L / 2) v
    let a0 := t.map (cmStepFB ρ lam 0 X L)
    let a1 := t.map (cmStepFB ρ lam 1 X L)
    Array.ofFn (n := 2 * t.size) fun i =>
      if i.1 % 2 = 0 then a0.getD (i.1 / 2) #[] else a1.getD (i.1 / 2) #[]

private theorem cmTree_size (ρ lam : List FE2) : ∀ k X L v, (cmTree ρ lam k X L v).size = 2 ^ k
  | 0, _, _, _ => rfl
  | k + 1, X, L, v => by
    simp only [cmTree, Array.size_ofFn, cmTree_size ρ.tail lam.tail k (X / 2) (L / 2) v, pow_succ, mul_comm]

private theorem cmTree_getD (ρ lam : List FE2) : ∀ k X L v j, j < 2 ^ k →
    (cmTree ρ lam k X L v).getD j #[] = cmApplyFB ρ lam (cubePtF k j) X L v
  | 0, _, _, v, j, hj => by
    have hj0 : j = 0 := by omega
    subst hj0; rfl
  | k + 1, X, L, v, j, hj => by
    unfold cmTree
    dsimp only
    set t := cmTree ρ.tail lam.tail k (X / 2) (L / 2) v
    have hts : t.size = 2 ^ k := cmTree_size ρ.tail lam.tail k (X / 2) (L / 2) v
    have hjlt : j < 2 * t.size := by rw [hts]; rw [pow_succ, mul_comm] at hj; exact hj
    rw [getD_ofFn (2 * t.size) _ #[] j hjlt]
    dsimp only
    have hdiv : j / 2 < 2 ^ k := by rw [pow_succ, mul_comm] at hj; omega
    have hdt : t.getD (j / 2) #[] = cmApplyFB ρ.tail lam.tail (cubePtF k (j / 2)) (X / 2) (L / 2) v :=
      cmTree_getD ρ.tail lam.tail k (X / 2) (L / 2) v (j / 2) hdiv
    have hmap : ∀ (f : Array FE2 → Array FE2), (t.map f).getD (j / 2) #[] = f (t.getD (j / 2) #[]) := fun f => by
      have hlt : j / 2 < t.size := by omega
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_eq_getElem hlt,
        Option.map_some, Option.getD_some]
    by_cases hev : j % 2 = 0
    · simp only [hev, ↓reduceIte, hmap, hdt]
      have hc : cubePtF (k + 1) j = 0 :: cubePtF k (j / 2) := by
        conv_lhs => rw [show j = 2 * (j / 2) by omega]
        rw [cubePtF_eq_bitsF, bitsF_two_mul, ← cubePtF_eq_bitsF]
      rw [hc]; rfl
    · simp only [hev, ↓reduceIte, hmap, hdt]
      have hc : cubePtF (k + 1) j = 1 :: cubePtF k (j / 2) := by
        conv_lhs => rw [show j = 2 * (j / 2) + 1 by omega]
        rw [cubePtF_eq_bitsF, bitsF_two_mul_add_one, ← cubePtF_eq_bitsF]
      rw [hc]; rfl

/-- Shared `16`-leaf `cMBDot8_21` table for `(Xhi, Lhi) = (X / 2048, L / 2048)`, using binary-tree `cmTree`
(`30` steps instead of `64`) and pre-filtering the `~65/72` identically-zero state rows. -/
def cmBuildLeaf (ρ lam : List FE2) (h0 : FE2) (Xhi Lhi : ℕ) (sA : Array FE2) : Array (Array FE2) :=
  let v0 := cmTabFBnz (ρ.drop 15) (lam.drop 15) [h0] (Xhi / 16) (Lhi / 16)
  let rHi : Array (Array FE2) := cmTree (ρ.drop 11) (lam.drop 11) 4 Xhi Lhi v0
  let anyNz : Array Bool := Array.ofFn (n := 72) fun i =>
    (List.range 16).any fun jHi => (rHi.getD jHi #[]).getD i.1 0 != 0
  Array.ofFn (n := 16) fun jLo =>
    Array.ofFn (n := 72) fun i =>
      if anyNz.getD i.1 false then
        sumRangeFE2 16 fun jHi =>
          m2Bnz ((rHi.getD jHi #[]).getD i.1 0) (sA.getD (16 * jHi + jLo.1) 0)
      else 0

private theorem cmBuildLeaf_getD (ρ lam : List FE2) (h0 : FE2) (X L : ℕ) (sA : Array FE2)
    (jLo : ℕ) (hjLo : jLo < 16) :
    (cmBuildLeaf ρ lam h0 (X / 2048) (L / 2048) sA).getD jLo #[] =
      Array.ofFn (n := 72) fun i =>
        sumRangeFE2 16 fun jHi =>
          m2Bnz ((cmTabFB (ρ.drop 11) (lam.drop 11) (cubePtF 4 jHi ++ [h0]) (X / 2048) (L / 2048)).getD i.1 0)
            (sA.getD (16 * jHi + jLo) 0) := by
  unfold cmBuildLeaf
  dsimp only
  set v0 := cmTabFBnz (ρ.drop 15) (lam.drop 15) [h0] (X / 2048 / 16) (L / 2048 / 16) with hv0_def
  set rHi : Array (Array FE2) := cmTree (ρ.drop 11) (lam.drop 11) 4 (X / 2048) (L / 2048) v0 with hrHi_def
  have hv0 : v0 = cmTabFB (ρ.drop 15) (lam.drop 15) [h0] (X / 2048 / 16) (L / 2048 / 16) :=
    cmTabFBnz_eq ..
  have hrHi : ∀ jHi < 16,
      rHi.getD jHi #[] = cmTabFB (ρ.drop 11) (lam.drop 11) (cubePtF 4 jHi ++ [h0]) (X / 2048) (L / 2048) := by
    intro jHi hjHi
    rw [hrHi_def, cmTree_getD _ _ 4 _ _ _ jHi hjHi, hv0]
    have hap := cmTabFB_append (cubePtF 4 jHi) [h0] (ρ.drop 11) (lam.drop 11) (X / 2048) (L / 2048)
    simp only [cubePtF_length, List.drop_drop] at hap
    exact hap.symm
  rw [getD_ofFn 16 _ #[] jLo hjLo]
  refine congrArg (Array.ofFn (n := 72)) (funext fun i => ?_)
  rw [getD_ofFn 72 _ false i.1 i.2]
  split_ifs with hnz
  · simp only [sumRangeFE2_eq]
    refine Finset.sum_congr rfl fun jHi hjHi => ?_
    rw [hrHi jHi (Finset.mem_range.mp hjHi)]
  · rw [sumRangeFE2_eq]
    symm
    refine Finset.sum_eq_zero fun jHi hjHi => ?_
    have hjHi' : jHi < 16 := Finset.mem_range.mp hjHi
    have hz : (rHi.getD jHi #[]).getD i.1 0 = 0 := by
      by_contra hne
      have : ((List.range 16).any fun j => (rHi.getD j #[]).getD i.1 0 != 0) = true :=
        List.any_eq_true.mpr ⟨jHi, List.mem_range.mpr hjHi', by simpa [bne_iff_ne] using hne⟩
      exact hnz this
    rw [hrHi jHi hjHi'] at hz
    simp [hz, m2Bnz]

def cmTabDot8_21_fromLeaf (ρ lam lo7 : List FE2) (X L : ℕ) (leafArr : Array (Array FE2)) : FE2 :=
  let mid := cmFoldBits (ρ.drop 7) (lam.drop 7) 4 (X / 128) (L / 128) (fun jLo => leafArr.getD jLo #[])
  (cmApplyFB ρ lam lo7 X L mid).getD 0 0

private theorem cmTabDot8_21_fromLeaf_eq (ρ lam lo7 : List FE2) (h0 : FE2) (X L : ℕ) (sA : Array FE2) :
    cmTabDot8_21_fromLeaf ρ lam lo7 X L (cmBuildLeaf ρ lam h0 (X / 2048) (L / 2048) sA) =
      cmTabDot8_21 ρ lam lo7 h0 X L sA := by
  unfold cmTabDot8_21_fromLeaf cmTabDot8_21
  dsimp only
  set rHi0 : Array (Array FE2) := Array.ofFn (n := 16) fun jHi =>
    cmTabFB (ρ.drop 11) (lam.drop 11) (cubePtF 4 jHi.1 ++ [h0]) (X / 2048) (L / 2048) with hrHi0_def
  set leafArr := cmBuildLeaf ρ lam h0 (X / 2048) (L / 2048) sA with hleaf_def
  have hlf : ∀ jLo < 16,
      leafArr.getD jLo #[] = Array.ofFn (n := 72) fun i =>
        sumRangeFE2 16 fun jHi => m2Bnz ((rHi0.getD jHi #[]).getD i.1 0) (sA.getD (16 * jHi + jLo) 0) := by
    intro jLo hjLo
    rw [hleaf_def, cmBuildLeaf_getD ρ lam h0 X L sA jLo hjLo]
    refine congrArg (Array.ofFn (n := 72)) (funext fun i => ?_)
    simp only [sumRangeFE2_eq]
    refine Finset.sum_congr rfl fun jHi hjHi => ?_
    rw [hrHi0_def, getD_ofFn 16 _ #[] jHi (Finset.mem_range.mp hjHi)]
  have hmid : ∀ idx < 72,
      (cmFoldBits (ρ.drop 7) (lam.drop 7) 4 (X / 128) (L / 128) (fun jLo => leafArr.getD jLo #[])).getD idx 0 =
      (cmFoldBits (ρ.drop 7) (lam.drop 7) 4 (X / 128) (L / 128)
        (fun jLo => Array.ofFn (n := 72) fun i =>
          sumRangeFE2 16 fun jHi => m2Bnz ((rHi0.getD jHi #[]).getD i.1 0) (sA.getD (16 * jHi + jLo) 0))).getD idx 0 := by
    intro idx hidx
    rw [cmFoldBits_eq 4 _ _ _ _ _ idx hidx, cmFoldBits_eq 4 _ _ _ _ _ idx hidx]
    refine sumR_congr' _ _ 16 fun jLo hjLo => ?_
    rw [hlf jLo hjLo]
  exact cmApplyFB_congr lo7 ρ lam X L _ _ hmid 0 (by norm_num)

def cMBDot8_21 (ρ' lam lo7 hi : List FE2) (sA : Array FE2) : FE2 :=
  let r12 := [ρ'.getD 12 0]
  let rlo := ρ'.take 12
  let xhi := hi.drop 1
  let h0 := hi.headD 0
  let c0 := m2B (eqAtFB r12 0) (eqAtFB xhi (SPB.streamSlotB 0))
  let c1 := m2B (eqAtFB r12 1) (eqAtFB xhi (SPB.streamSlotB 1))
  let leafArr := cmBuildLeaf rlo lam h0 1 0 sA
  m2B c0 (cmTabDot8_21_fromLeaf rlo lam lo7 3072 17 leafArr) +
  m2B c1 (cmTabDot8_21_fromLeaf rlo lam lo7 2560 17 leafArr)

theorem cMBDot8_21_eq (ρ' lam lo7 hi s : List FE2) (v : FE2) (hlo : lo7.length = 7) (hhi : hi.length = 6) :
    cMBDot8_21 ρ' lam lo7 hi s.toArray = dot8_21 (cMBFB ρ' lam v).f lo7 hi s := by
  unfold cMBDot8_21 cMBFB
  dsimp only
  rw [show (1 : ℕ) = 3072 / 2048 from rfl, show (0 : ℕ) = 17 / 2048 from rfl,
    cmTabDot8_21_fromLeaf_eq (ρ'.take 12) lam lo7 (hi.headD 0) 3072 17 s.toArray,
    show 3072 / 2048 = 2560 / 2048 from rfl,
    cmTabDot8_21_fromLeaf_eq (ρ'.take 12) lam lo7 (hi.headD 0) 2560 17 s.toArray]
  simp only [m2B_mul]
  rw [cmTabDot8_21_eq (ρ'.take 12) lam lo7 hi s 3072 17 hlo hhi,
    cmTabDot8_21_eq (ρ'.take 12) lam lo7 hi s 2560 17 hlo hhi,
    ← dot8_21_mul_left, ← dot8_21_mul_left, ← dot8_21_add]
  refine dot8_21_congr fun j _ => ?_
  have hxhi : ((lo7 ++ cubePtF 8 j ++ hi).take 21).drop 16 = hi.drop 1 := by
    rw [List.take_of_length_le (by simp [hlo, hhi, cubePtF_length]), List.drop_append]
    have hl15 : (lo7 ++ cubePtF 8 j).length = 15 := by simp [hlo, cubePtF_length]
    rw [List.drop_eq_nil_of_le (by omega), List.nil_append, hl15]
  rw [hxhi]

/-! ### Single-pass `contShiftDot62` for `cLinkDot8_21` Term A -/

private theorem mem_ivRows_contIvsB_lt (i : ℕ) (hi : i ∈ ivRows contIvsB) : 0 < i ∧ i < 8192 := by
  unfold ivRows contIvsB at hi
  simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, List.mem_range'_1] at hi
  rcases hi with ⟨p, hp, h1, h2⟩
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> omega

private theorem list_sum_finset_comm (n : ℕ) (G : ℕ → ℕ → FE2) :
    ∀ rows : List ℕ, (rows.map fun i => ∑ j ∈ Finset.range n, G i j).sum =
      ∑ j ∈ Finset.range n, (rows.map fun i => G i j).sum
  | [] => by simp
  | i :: rows => by
    simp only [List.map_cons, List.sum_cons, list_sum_finset_comm n G rows, Finset.sum_add_distrib]

private theorem list_range_sum_eq_sumR (f : ℕ → FE2) : ∀ n, ((List.range n).map f).sum = sumR f n
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      list_range_sum_eq_sumR f n, sumR]

def contShiftDot62 (ρ : List FE2) (fB : List FE2 → FE2) (lo7 hi : List FE2) (sA : Array FE2) : FE2 :=
  let bArr := Array.ofFn (n := 4) fun jHi => fB (cubePtF 2 jHi.1 ++ hi)
  let w64 := Array.ofFn (n := 64) fun jLo =>
    sumRangeFE2 4 fun jHi => m2B (bArr.getD jHi 0) (sA.getD (64 * jHi + jLo.1) 0)
  let loR := eqKernelAFB (ρ.take 6)
  let hiR := eqKernelAFB (ρ.drop 6)
  let lo6 := eqKernelAFB (lo7.take 6)
  let e1 := eqKernelAFB (lo7.drop 6)
  let hiTot := Array.ofFn (n := 128) fun q => m2B (e1.getD (q.1 % 2) 0) (w64.getD (q.1 / 2) 0)
  let A := sumRangeFE2 63 fun r => m2B (loR.getD (r + 1) 0) (lo6.getD r 0)
  let B := m2B (loR.getD 0 0) (lo6.getD 63 0)
  let F : ℕ → FE2 := fun i =>
    m2B (m2B (loR.getD (i % 64) 0) (hiR.getD (i / 64) 0))
        (m2B (lo6.getD ((i - 1) % 64) 0) (hiTot.getD ((i - 1) / 64) 0))
  let blk : ℕ → FE2 := fun q =>
    m2B (hiR.getD q 0) (m2B (hiTot.getD q 0) A + m2B (hiTot.getD (q - 1) 0) B)
  let fast : ℕ → Bool := fun s => decide (0 < s ∧ s + 64 ≤ 8192)
  contIvsB.foldl (fun acc p => acc + ivGo F blk fast p.2 p.1 p.2) 0

theorem contShiftDot62_eq (ρ : List FE2) (fB : List FE2 → FE2) (lo7 hi s : List FE2)
    (hρ : ρ.length = 13) (hlo : lo7.length = 7) :
    contShiftDot62 ρ fB lo7 hi s.toArray =
      split62Dot8 (fun u => contShiftIvB contIvsB ρ u) fB lo7 hi s.toArray := by
  unfold contShiftDot62
  dsimp only
  set bArr := Array.ofFn (n := 4) fun jHi => fB (cubePtF 2 jHi.1 ++ hi) with hbArr
  set w64 := Array.ofFn (n := 64) fun jLo =>
    sumRangeFE2 4 fun jHi => m2B (bArr.getD jHi 0) (s.toArray.getD (64 * jHi + jLo.1) 0) with hw64
  set loR := eqKernelAFB (ρ.take 6) with hloR
  set hiR := eqKernelAFB (ρ.drop 6) with hhiR
  set lo6 := eqKernelAFB (lo7.take 6) with hlo6
  set e1 := eqKernelAFB (lo7.drop 6) with he1
  set hiTot := Array.ofFn (n := 128) fun q => m2B (e1.getD (q.1 % 2) 0) (w64.getD (q.1 / 2) 0) with hhiTot
  set A := sumRangeFE2 63 fun r => m2B (loR.getD (r + 1) 0) (lo6.getD r 0) with hA
  set B := m2B (loR.getD 0 0) (lo6.getD 63 0) with hB
  set F : ℕ → FE2 := fun i =>
    m2B (m2B (loR.getD (i % 64) 0) (hiR.getD (i / 64) 0))
        (m2B (lo6.getD ((i - 1) % 64) 0) (hiTot.getD ((i - 1) / 64) 0)) with hF
  set blk : ℕ → FE2 := fun q =>
    m2B (hiR.getD q 0) (m2B (hiTot.getD q 0) A + m2B (hiTot.getD (q - 1) 0) B) with hblk
  set fast : ℕ → Bool := fun s => decide (0 < s ∧ s + 64 ≤ 8192) with hfast
  have hiv : contIvsB.foldl (fun acc p => acc + ivGo F blk fast p.2 p.1 p.2) 0 =
      ((ivRows contIvsB).map F).sum := by
    rw [foldl_add_sumF (fun p : ℕ × ℕ => ivGo F blk fast p.2 p.1 p.2), zero_add,
      ivRows, List.flatMap, List.map_flatten, List.sum_flatten, List.map_map, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
    refine ivGo_eq F blk fast (fun st hst hf => ?_) p.2 p.1 p.2 le_rfl
    simp only [hfast, decide_eq_true_eq] at hf
    obtain ⟨q, rfl⟩ : ∃ q, st = 64 * q := ⟨st / 64, by omega⟩
    have hq : 1 ≤ q := by omega
    rw [Nat.mul_div_cancel_left q (by norm_num),
      show List.range' (64 * q) 64 = [64 * q] ++ List.range' (64 * q + 1) 63 by
        rw [List.range'_succ]; rfl,
      List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have e0 : F (64 * q) = loR.getD 0 0 * hiR.getD q 0 * (lo6.getD 63 0 * hiTot.getD (q - 1) 0) := by
      simp only [hF, m2B_mul]
      rw [show (64 * q) % 64 = 0 by omega, show (64 * q) / 64 = q by omega,
        show (64 * q - 1) % 64 = 63 by omega, show (64 * q - 1) / 64 = q - 1 by omega]
    have e1s : ((List.range' (64 * q + 1) 63).map F).sum = hiR.getD q 0 * (hiTot.getD q 0 * A) := by
      rw [List.range'_eq_map_range, List.map_map, list_range_sum_eq_sumR, sumR_eq_sum',
        hA, sumRangeFE2_eq, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr' : r < 63 := Finset.mem_range.mp hr
      simp only [Function.comp, hF, m2B_mul]
      rw [show (64 * q + 1 + r) % 64 = r + 1 by omega, show (64 * q + 1 + r) / 64 = q by omega,
        show (64 * q + 1 + r - 1) % 64 = r by omega, show (64 * q + 1 + r - 1) / 64 = q by omega]
      ring
    rw [e0, e1s, hblk, hB]; simp only [m2B_mul]; ring
  rw [hiv]
  have hF_eq : ∀ i ∈ ivRows contIvsB,
      F i = ∑ jLo ∈ Finset.range 64,
        w64.getD jLo 0 * (eqAtF ρ i * eqAtF (lo7 ++ cubePtF 6 jLo) (i - 1)) := by
    intro i hiMem
    obtain ⟨hi0, hiLt⟩ := mem_ivRows_contIvsB_lt i hiMem
    have hρi : loR.getD (i % 64) 0 * hiR.getD (i / 64) 0 = eqAtF ρ i := by
      have hsp := eqSp_eq ρ i
      unfold eqSp at hsp
      have hcond : 6 ≤ ρ.length ∧ i < 2 ^ ρ.length := ⟨by omega, by rw [hρ]; exact hiLt⟩
      simp only [hcond, and_self, ↓reduceIte] at hsp
      rw [hloR, hhiR, eqKernelAFB_eq, eqKernelAFB_eq, hsp]
    set m := i - 1
    have hmLt : m < 8192 := by omega
    have hqLt : m / 64 < 128 := by omega
    have hjLt : m / 128 < 64 := by omega
    have hterm : ∀ jLo < 64,
        eqAtF (lo7 ++ cubePtF 6 jLo) m =
          lo6.getD (m % 64) 0 * e1.getD ((m / 64) % 2) 0 * (if jLo = m / 128 then 1 else 0) := by
      intro jLo hjLo
      rw [eqAtF_append, hlo, show (2 ^ 7 : ℕ) = 128 by norm_num, cubePtF_eq_bitsF,
        eqAtF_bitsF_lt hjLo hjLt]
      conv_lhs => arg 1; rw [← List.take_append_drop 6 lo7]
      rw [eqAtF_append, show (lo7.take 6).length = 6 by simp [hlo], show (2 ^ 6 : ℕ) = 64 by norm_num]
      rw [eqAtF_mod (lo7.take 6) m, show (lo7.take 6).length = 6 by simp [hlo], show (2 ^ 6 : ℕ) = 64 by norm_num,
        eqAtF_mod (lo7.drop 6) (m / 64), show (lo7.drop 6).length = 1 by simp [hlo], show (2 ^ 1 : ℕ) = 2 by norm_num]
      rw [hlo6, he1,
        eqKernelAFB_getD_lt (lo7.take 6) (m % 64) (by simp [hlo]; omega),
        eqKernelAFB_getD_lt (lo7.drop 6) ((m / 64) % 2) (by simp [hlo]; omega)]
      simp only [eq_comm]
    have hsum : (∑ jLo ∈ Finset.range 64,
        w64.getD jLo 0 * (eqAtF ρ i * eqAtF (lo7 ++ cubePtF 6 jLo) m)) =
        eqAtF ρ i * (lo6.getD (m % 64) 0 * (e1.getD ((m / 64) % 2) 0 * w64.getD (m / 128) 0)) := by
      rw [Finset.sum_eq_single (m / 128)]
      · rw [hterm (m / 128) hjLt]; simp only [↓reduceIte, mul_one]; ring
      · intro jLo hjMem hne
        rw [hterm jLo (Finset.mem_range.mp hjMem)]; simp only [hne, ↓reduceIte, mul_zero]
      · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr hjLt)
    rw [hsum]
    have hhiTot_get : hiTot.getD (m / 64) 0 = e1.getD ((m / 64) % 2) 0 * w64.getD (m / 128) 0 := by
      rw [hhiTot, getD_ofFn 128 _ 0 (m / 64) hqLt]; dsimp only
      rw [m2B_mul, show m / 64 / 2 = m / 128 by omega]
    simp only [hF, m2B_mul]
    rw [hρi, hhiTot_get]
  rw [List.map_congr_left hF_eq, list_sum_finset_comm]
  unfold split62Dot8
  dsimp only
  simp only [sumRangeFE2_eq, m2B_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun jLo hjLo => ?_
  have hjLo' : jLo < 64 := Finset.mem_range.mp hjLo
  have hcont : ((ivRows contIvsB).map fun i => w64.getD jLo 0 * (eqAtF ρ i * eqAtF (lo7 ++ cubePtF 6 jLo) (i - 1))).sum =
      w64.getD jLo 0 * contShiftIvB contIvsB ρ (lo7 ++ cubePtF 6 jLo) := by
    rw [List.sum_map_mul_left]
    refine congrArg (w64.getD jLo 0 * ·) ?_
    rw [contShiftIvB_eq, contShiftHB_eq, contShiftH_eq, contShiftFast_eq]
    unfold contShiftF sumF
    rw [foldl_add_sumF (fun x : FE2 => x), zero_add, List.map_id']
  rw [hcont]
  have hw_get : w64.getD jLo 0 =
      ∑ jHi ∈ Finset.range 4, fB (cubePtF 2 jHi ++ hi) * s.toArray.getD (64 * jHi + jLo) 0 := by
    rw [hw64, getD_ofFn 64 _ 0 jLo hjLo']; dsimp only; rw [sumRangeFE2_eq]
    refine Finset.sum_congr rfl fun jHi hjHi => ?_
    have hjHi' : jHi < 4 := Finset.mem_range.mp hjHi
    rw [m2B_mul, hbArr, getD_ofFn 4 _ 0 jHi hjHi']
  have ha_get : (Array.ofFn (n := 64) fun j : Fin 64 => contShiftIvB contIvsB ρ (lo7 ++ cubePtF 6 j.1)).getD jLo 0 =
      contShiftIvB contIvsB ρ (lo7 ++ cubePtF 6 jLo) :=
    getD_ofFn 64 _ 0 jLo hjLo'
  rw [hw_get, Finset.sum_mul]
  refine Finset.sum_congr rfl fun jHi _ => ?_
  rw [ha_get]; ring

def cLinkDot8_21 (kc lo7 hi : List FE2) (hiTab : Array FE2) (s : List FE2) (sA : Array FE2) : FE2 :=
  let ρ := kc.take 13
  let lam := kc.drop 13
  let tA := if ρ.length = 13 then
      contShiftDot62 ρ (fun v => (laneSFB lam [] 150 25 8 0).f v) lo7 hi sA
    else
      split62Dot8 (fun u => contShiftIvB contIvsB ρ u)
        (fun v => (laneSFB lam [] 150 25 8 0).f v) lo7 hi sA
  let tB := cInDot8_21 kc lo7 hi s sA
  let tC := cMBDot8_21 ρ lam lo7 hi sA
  let tD0 := m2B (SPB.selX0B ρ) (laneDot8Safe21 lam (ρ.take 10 ++ [0]) 704 17 10 lo7 hi hiTab s sA)
  let tD1 := m2B (SPB.selX1B ρ) (laneDot8Safe21 lam (ρ.take 9 ++ [0, 1]) 704 17 10 lo7 hi hiTab s sA)
  tA + tB + tC + tD0 + tD1

theorem cLinkDot8_21_eq (kc lo7 hi : List FE2) (hiTab : Array FE2) (s : List FE2)
    (hlo : lo7.length = 7) (hhi : hi.length = 6) (hhiTab : hiTab = eqKernelAFB hi) :
    cLinkDot8_21 kc lo7 hi hiTab s s.toArray = dot8_21 (cLinkBFB kc).f lo7 hi s := by
  unfold cLinkDot8_21 cLinkBFB
  dsimp only
  have hA : (if (kc.take 13).length = 13 then
        contShiftDot62 (kc.take 13) (fun v => (laneSFB (kc.drop 13) [] 150 25 8 0).f v) lo7 hi s.toArray
      else
        split62Dot8 (fun u => contShiftIvB contIvsB (kc.take 13) u)
          (fun v => (laneSFB (kc.drop 13) [] 150 25 8 0).f v) lo7 hi s.toArray) =
      dot8_21 (fun x => m2B (contShiftIvB contIvsB (kc.take 13) (x.take 13))
        ((laneSFB (kc.drop 13) [] 150 25 8 0).f (x.drop 13))) lo7 hi s := by
    split_ifs with h13
    · rw [contShiftDot62_eq _ _ lo7 hi s h13 hlo, split62Dot8_eq _ _ lo7 hi s hlo hhi]
    · exact split62Dot8_eq _ _ lo7 hi s hlo hhi
  have hB := cInDot8_21_eq kc lo7 hi s hlo hhi
  have hC := cMBDot8_21_eq (kc.take 13) (kc.drop 13) lo7 hi s 0 hlo hhi
  have hD0 : m2B (SPB.selX0B (kc.take 13))
      (laneDot8Safe21 (kc.drop 13) ((kc.take 13).take 10 ++ [0]) 704 17 10 lo7 hi hiTab s s.toArray) =
      dot8_21 (fun x => m2B (SPB.selX0B (kc.take 13))
        ((laneSFB (kc.drop 13) ((kc.take 13).take 10 ++ [0]) 704 17 10 0).f x)) lo7 hi s := by
    rw [m2B_mul, laneDot8Safe21_eq _ _ _ _ _ _ lo7 hi hiTab s hlo hhi hhiTab, ← dot8_21_mul_left]
    exact dot8_21_congr fun j _ => (m2B_mul _ _).symm
  have hD1 : m2B (SPB.selX1B (kc.take 13))
      (laneDot8Safe21 (kc.drop 13) ((kc.take 13).take 9 ++ [0, 1]) 704 17 10 lo7 hi hiTab s s.toArray) =
      dot8_21 (fun x => m2B (SPB.selX1B (kc.take 13))
        ((laneSFB (kc.drop 13) ((kc.take 13).take 9 ++ [0, 1]) 704 17 10 0).f x)) lo7 hi s := by
    rw [m2B_mul, laneDot8Safe21_eq _ _ _ _ _ _ lo7 hi hiTab s hlo hhi hhiTab, ← dot8_21_mul_left]
    exact dot8_21_congr fun j _ => (m2B_mul _ _).symm
  rw [hA, hB, hC, hD0, hD1, ← dot8_21_add, ← dot8_21_add, ← dot8_21_add, ← dot8_21_add]

/-! ### `regTotalDot8_21`: two-circuit static pre-split region list + O(1) `l ≤ 7` / `l ≤ 15` fast path -/

def regPieceListB (Ti : TInst6) (s : YSrc) (t : ℕ) : List (YSrc × YReg × ℕ) :=
  (Ti.lay.yregs.filter fun reg => reg.src == s).flatMap fun reg =>
    (regSplitB s t reg).filterMap fun p =>
      match NodeB.vB t (PhB.pW Ti s p.base) with
      | none => none
      | some wb => some (s, p, wb)

def regAllPiecesB (Ti : TInst6) (t : ℕ) : List (YSrc × YReg × ℕ) :=
  regPieceListB Ti .com t ++ regPieceListB Ti .sflat t ++
    regPieceListB Ti .sigma t ++ regPieceListB Ti .ks t

/-- Deployed Shape-B active region pieces for Copy 0 (`base6.Ti`) and Copy 1 (`tiLeaf`), computed once at start-up. -/
def baseAllPiecesB0 : List (YSrc × YReg × ℕ) := regAllPiecesB base6.Ti 0
def leafAllPiecesB1 : List (YSrc × YReg × ℕ) := regAllPiecesB Lvm6.Leaf.Asm.tiLeaf 1

private theorem sum_filterMap_piece (Ti : TInst6) (s : YSrc) (t : ℕ) (r X : List FE2) :
    ∀ ps : List YReg,
      ((ps.filterMap fun p => match NodeB.vB t (PhB.pW Ti s p.base) with
        | none => none | some wb => some (s, p, wb)).map
          fun e => regTermF r X (wB Ti e.1 t) e.2.1).sum =
      (ps.map (pieceTermB Ti s t r X)).sum
  | [] => rfl
  | p :: ps => by
    simp only [List.filterMap_cons, List.map_cons, List.sum_cons, pieceTermB]
    cases h : NodeB.vB t (PhB.pW Ti s p.base) with
    | none => simp [sum_filterMap_piece Ti s t r X ps]
    | some wb => simp [sum_filterMap_piece Ti s t r X ps]

private theorem regPieceListB_sum (Ti : TInst6) (s : YSrc) (t : ℕ) (r X : List FE2) :
    ((regPieceListB Ti s t).map fun e => regTermF r X (wB Ti e.1 t) e.2.1).sum = regSumFB Ti s t r X := by
  unfold regPieceListB regSumFB
  rw [List.flatMap, List.map_flatten, List.sum_flatten, List.map_map]
  induction Ti.lay.yregs with
  | nil => rfl
  | cons reg regs ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases hs : (reg.src == s) with
    | false => simpa using ih
    | true =>
      simp only [List.map_cons, List.sum_cons, Function.comp_apply, ↓reduceIte]
      rw [sum_filterMap_piece, ih]

private theorem regPieceListB_wb (Ti : TInst6) (s : YSrc) (t : ℕ) :
    ∀ e ∈ regPieceListB Ti s t, wB Ti e.1 t e.2.1.base = e.2.2 := by
  intro e he
  unfold regPieceListB at he
  rw [List.mem_flatMap] at he
  obtain ⟨reg, _, hp⟩ := he
  rw [List.mem_filterMap] at hp
  obtain ⟨p, _, hopt⟩ := hp
  cases hv : NodeB.vB t (PhB.pW Ti s p.base) with
  | none => rw [hv] at hopt; cases hopt
  | some wb =>
    rw [hv] at hopt
    have heq := Option.some.inj hopt
    subst heq
    simp [wB, hv]

private theorem regAllPiecesB_wb (Ti : TInst6) (t : ℕ) :
    ∀ e ∈ regAllPiecesB Ti t, wB Ti e.1 t e.2.1.base = e.2.2 := by
  intro e he
  unfold regAllPiecesB at he
  simp only [List.mem_append] at he
  rcases he with ((h | h) | h) | h
  · exact regPieceListB_wb Ti .com t e h
  · exact regPieceListB_wb Ti .sflat t e h
  · exact regPieceListB_wb Ti .sigma t e h
  · exact regPieceListB_wb Ti .ks t e h

private theorem regAllPiecesB_sum (Ti : TInst6) (t : ℕ) (r X : List FE2) :
    ((regAllPiecesB Ti t).map fun e => regTermF r X (wB Ti e.1 t) e.2.1).sum =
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

private theorem pieceDot8_21_pc_eq (Ti : TInst6) (t : ℕ) (ry lo7 hi s : List FE2)
    (hlo : lo7.length = 7) (hhi : hi.length = 6)
    (e : YSrc × YReg × ℕ) (hwb : wB Ti e.1 t e.2.1.base = e.2.2)
    (hal : e.2.1.log ≤ ry.length ∧ e.2.1.log ≤ 21 ∧ e.2.1.base % 2 ^ e.2.1.log = 0 ∧ e.2.2 % 2 ^ e.2.1.log = 0) :
    m2B (eqAtFB (ry.drop e.2.1.log) (e.2.1.base / 2 ^ e.2.1.log))
      (pcDot8_21 (ry.take e.2.1.log ++ bitsF (e.2.2 / 2 ^ e.2.1.log) (21 - e.2.1.log)) lo7 hi s.toArray) =
      dot8_21 (fun X => regTermF ry X (wB Ti e.1 t) e.2.1) lo7 hi s := by
  obtain ⟨hry, hl21, hbmod, hwbmod⟩ := hal
  have hlen : (ry.take e.2.1.log ++ bitsF (e.2.2 / 2 ^ e.2.1.log) (21 - e.2.1.log)).length = 21 := by
    simp [bitsF_length, hry, hl21]
  rw [m2B_mul, eqAtFB_eq, pcDot8_21_eq _ lo7 hi s hlen hlo hhi, ← dot8_21_mul_left]
  refine dot8_21_congr fun j _ => ?_
  have hXlen : (lo7 ++ cubePtF 8 j ++ hi).length = 21 := by simp [hlo, hhi, cubePtF_length]
  unfold regTermF
  have hcond : e.2.1.log ≤ ry.length ∧ e.2.1.log ≤ (lo7 ++ cubePtF 8 j ++ hi).length ∧
      e.2.1.base % 2 ^ e.2.1.log = 0 ∧ e.2.2 % 2 ^ e.2.1.log = 0 :=
    ⟨hry, by rw [hXlen]; exact hl21, hbmod, hwbmod⟩
  simp only [hwb, hcond, and_self, ↓reduceIte]
  have htake : (ry.take e.2.1.log).length = e.2.1.log := by simp [hry]
  have hXtake : ((lo7 ++ cubePtF 8 j ++ hi).take e.2.1.log).length = e.2.1.log := by
    rw [List.length_take, hXlen]; omega
  have hXdrop : ((lo7 ++ cubePtF 8 j ++ hi).drop e.2.1.log).length = 21 - e.2.1.log := by
    rw [List.length_drop, hXlen]
  have hwpre : (wPre (ry.take e.2.1.log) ((lo7 ++ cubePtF 8 j ++ hi).take e.2.1.log) (2 ^ e.2.1.log)).1 =
      eqPtFB (ry.take e.2.1.log) ((lo7 ++ cubePtF 8 j ++ hi).take e.2.1.log) :=
    wPre_pow2_eqPtFB' e.2.1.log _ _ htake hXtake
  rw [hwpre, eqAtF_eq_eqPtFB_bitsF' ((lo7 ++ cubePtF 8 j ++ hi).drop e.2.1.log), hXdrop]
  have hcat : eqPtFB (ry.take e.2.1.log ++ bitsF (e.2.2 / 2 ^ e.2.1.log) (21 - e.2.1.log))
      (lo7 ++ cubePtF 8 j ++ hi) =
      eqPtFB (ry.take e.2.1.log) ((lo7 ++ cubePtF 8 j ++ hi).take e.2.1.log) *
      eqPtFB (bitsF (e.2.2 / 2 ^ e.2.1.log) (21 - e.2.1.log)) ((lo7 ++ cubePtF 8 j ++ hi).drop e.2.1.log) := by
    have hsp := eqPtFB_append (ry.take e.2.1.log ++ bitsF (e.2.2 / 2 ^ e.2.1.log) (21 - e.2.1.log))
      ((lo7 ++ cubePtF 8 j ++ hi).take e.2.1.log) ((lo7 ++ cubePtF 8 j ++ hi).drop e.2.1.log)
      (by rw [hlen, hXtake]; exact hl21)
    rw [List.take_append_drop, hXtake, List.take_left' htake, List.drop_left' htake] at hsp
    exact hsp
  rw [hcat]; ring

def pieceDot8_21 (Ti : TInst6) (t : ℕ) (ry lo7 hi : List FE2) (hiTab eqPre : Array FE2) (lad : Array (Array FE2))
    (s : List FE2) (sA : Array FE2) (e : YSrc × YReg × ℕ) : FE2 :=
  let src := e.1; let p := e.2.1; let wb := e.2.2; let l := p.log
  if l ≤ ry.length ∧ l ≤ 21 ∧ p.base % 2 ^ l = 0 ∧ wb % 2 ^ l = 0 then
    if l ≤ 7 then
      let q := wb / 32768
      let eHi := if q < 64 then hiTab.getD q 0 else eqAtFB hi q
      m2B (m2B (eqAtFB (ry.drop l) (p.base / 2 ^ l))
               (m2B (eqPre.getD l 0) (eqAtFB (lo7.drop l) (wb / 2 ^ l))))
          (m2B eHi (sA.getD ((wb / 128) % 256) 0))
    else if l ≤ 15 then
      let q := wb / 32768
      let eHi := if q < 64 then hiTab.getD q 0 else eqAtFB hi q
      let fl := lad.getD (l - 7) #[]
      m2B (m2B (eqAtFB (ry.drop l) (p.base / 2 ^ l)) (eqPre.getD 7 0))
          (m2B eHi (fl.getD ((wb / 2 ^ l) % 2 ^ (15 - l)) 0))
    else
      m2B (eqAtFB (ry.drop l) (p.base / 2 ^ l))
        (pcDot8_21 (ry.take l ++ bitsF (wb / 2 ^ l) (21 - l)) lo7 hi sA)
  else
    dot8_21 (fun X => regTermF ry X (wB Ti src t) p) lo7 hi s

theorem pieceDot8_21_eq (Ti : TInst6) (t : ℕ) (ry lo7 hi : List FE2) (hiTab eqPre : Array FE2) (lad : Array (Array FE2))
    (s : List FE2) (hlo : lo7.length = 7) (hhi : hi.length = 6)
    (hhiTab : hiTab = eqKernelAFB hi)
    (heqPre : eqPre = (eqPreGo ry lo7 1).toArray)
    (hlad : lad = (foldLadderGo ((ry.drop 7).take 8) 128 s.toArray).toArray)
    (e : YSrc × YReg × ℕ) (hwb : wB Ti e.1 t e.2.1.base = e.2.2) :
    pieceDot8_21 Ti t ry lo7 hi hiTab eqPre lad s s.toArray e =
      dot8_21 (fun X => regTermF ry X (wB Ti e.1 t) e.2.1) lo7 hi s := by
  unfold pieceDot8_21
  dsimp only
  by_cases hal : e.2.1.log ≤ ry.length ∧ e.2.1.log ≤ 21 ∧ e.2.1.base % 2 ^ e.2.1.log = 0 ∧ e.2.2 % 2 ^ e.2.1.log = 0
  · simp only [hal, and_self, ↓reduceIte]
    by_cases hl7 : e.2.1.log ≤ 7
    · simp only [hl7, ↓reduceIte]
      obtain ⟨hry, hl21, hbmod, hwbmod⟩ := hal
      have hXlen : ∀ j, (lo7 ++ cubePtF 8 j ++ hi).length = 21 := fun j => by simp [hlo, hhi, cubePtF_length]
      have hterm : ∀ j < 256,
          regTermF ry (lo7 ++ cubePtF 8 j ++ hi) (wB Ti e.1 t) e.2.1 =
            eqAtF (ry.drop e.2.1.log) (e.2.1.base / 2 ^ e.2.1.log) *
            (eqPtFB (ry.take e.2.1.log) (lo7.take e.2.1.log) * eqAtF (lo7.drop e.2.1.log) (e.2.2 / 2 ^ e.2.1.log)) *
            (eqAtF hi (e.2.2 / 32768) * (if j = (e.2.2 / 128) % 256 then (1 : FE2) else 0)) := by
        intro j hj
        unfold regTermF
        have hcond : e.2.1.log ≤ ry.length ∧ e.2.1.log ≤ (lo7 ++ cubePtF 8 j ++ hi).length ∧
            e.2.1.base % 2 ^ e.2.1.log = 0 ∧ e.2.2 % 2 ^ e.2.1.log = 0 :=
          ⟨hry, by rw [hXlen j]; exact hl21, hbmod, hwbmod⟩
        simp only [hwb, hcond, and_self, ↓reduceIte]
        have htake : (lo7 ++ cubePtF 8 j ++ hi).take e.2.1.log = lo7.take e.2.1.log := by
          rw [List.append_assoc, List.take_append_of_le_length (by omega)]
        have hdrop : (lo7 ++ cubePtF 8 j ++ hi).drop e.2.1.log = lo7.drop e.2.1.log ++ cubePtF 8 j ++ hi := by
          rw [List.append_assoc, List.drop_append_of_le_length (by omega), List.append_assoc]
        rw [htake, hdrop]
        have hwpre : (wPre (ry.take e.2.1.log) (lo7.take e.2.1.log) (2 ^ e.2.1.log)).1 =
            eqPtFB (ry.take e.2.1.log) (lo7.take e.2.1.log) :=
          wPre_pow2_eqPtFB' e.2.1.log _ _ (by simp [hry]) (by simp [hlo, hl7])
        rw [hwpre, eqAtF_append, eqAtF_append]
        have hldrop : (lo7.drop e.2.1.log).length = 7 - e.2.1.log := by simp [hlo]
        have hdiv7 : e.2.2 / 2 ^ e.2.1.log / 2 ^ (lo7.drop e.2.1.log).length = e.2.2 / 128 := by
          rw [hldrop, Nat.div_div_eq_div_mul, ← pow_add, show e.2.1.log + (7 - e.2.1.log) = 7 by omega]; rfl
        have hdiv15 : e.2.2 / 2 ^ e.2.1.log / 2 ^ (lo7.drop e.2.1.log ++ cubePtF 8 j).length = e.2.2 / 32768 := by
          rw [List.length_append, hldrop, cubePtF_length, Nat.div_div_eq_div_mul, ← pow_add,
            show e.2.1.log + (7 - e.2.1.log + 8) = 15 by omega]; rfl
        rw [hdiv7, hdiv15, cubePtF_eq_bitsF]
        have hbit : eqAtF (bitsF j 8 : List FE2) (e.2.2 / 128) =
            if j = (e.2.2 / 128) % 256 then 1 else 0 := by
          rw [eqAtF_mod (bitsF j 8) (e.2.2 / 128), bitsF_length,
            eqAtF_bitsF_lt hj (Nat.mod_lt _ (by norm_num))]
          simp only [show (2 ^ 8 : ℕ) = 256 by norm_num, eq_comm]
        rw [hbit]; ring
      have hePre : eqPre.getD e.2.1.log 0 = eqPtFB (ry.take e.2.1.log) (lo7.take e.2.1.log) := by
        rw [heqPre, getD_toArray, getD_eqPreGo ry lo7 1 e.2.1.log hry (by omega), one_mul]
      have heHi : (if e.2.2 / 32768 < 64 then hiTab.getD (e.2.2 / 32768) 0 else eqAtFB hi (e.2.2 / 32768)) =
          eqAtF hi (e.2.2 / 32768) := by
        split_ifs with hq
        · rw [hhiTab, eqKernelAFB_getD_lt hi _ (by rw [hhi]; exact hq)]
        · exact eqAtFB_eq hi _
      unfold dot8_21
      rw [sumR_congr' _ (fun j =>
        eqAtF (ry.drop e.2.1.log) (e.2.1.base / 2 ^ e.2.1.log) *
          (eqPtFB (ry.take e.2.1.log) (lo7.take e.2.1.log) * eqAtF (lo7.drop e.2.1.log) (e.2.2 / 2 ^ e.2.1.log)) *
          (eqAtF hi (e.2.2 / 32768) * (if j = (e.2.2 / 128) % 256 then (1 : FE2) else 0)) * s.getD j 0) 256
        fun j hj => by dsimp only; rw [hterm j hj]]
      rw [heHi]
      simp only [m2B_mul, eqAtFB_eq, sumR_eq_sum', getD_toArray, hePre]
      symm
      rw [Finset.sum_eq_single ((e.2.2 / 128) % 256)]
      · simp only [↓reduceIte, mul_one]; ring
      · intro j _ hne; simp [hne]
      · intro hmem; exfalso; exact hmem (Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num)))
    · simp only [hl7, ↓reduceIte]
      by_cases hl15 : e.2.1.log ≤ 15
      · simp only [hl15, ↓reduceIte]
        rw [← pieceDot8_21_pc_eq Ti t ry lo7 hi s hlo hhi e hwb hal]
        obtain ⟨hry, hl21, _, _⟩ := hal
        set l := e.2.1.log
        set m := e.2.2 / 2 ^ l
        set k := l - 7
        set r := 15 - l
        have h21l : 21 - l = r + 6 := by omega
        have htake7 : (ry.take l ++ bitsF m (21 - l)).take 7 = ry.take 7 := by
          rw [List.take_append_of_le_length (by simp; omega), List.take_take, show min 7 l = 7 by omega]
        have hdrop15 : (ry.take l ++ bitsF m (21 - l)).drop 15 = bitsF (e.2.2 / 32768) 6 := by
          rw [List.drop_append, List.drop_eq_nil_of_le (by simp; omega), List.nil_append]
          have hlen_t : 15 - (ry.take l).length = r := by simp [hry]; omega
          rw [hlen_t, h21l, bitsF_drop, show m / 2 ^ r = e.2.2 / 32768 by
            rw [Nat.div_div_eq_div_mul, ← pow_add, show l + r = 15 by omega]; rfl]
        have hmid8 : ((ry.take l ++ bitsF m (21 - l)).drop 7).take 8 = (ry.drop 7).take k ++ bitsF m r := by
          rw [List.drop_append_of_le_length (by simp; omega), List.take_append,
            List.take_of_length_le (by simp; omega), List.drop_take]
          have hlen_d : 8 - ((ry.drop 7).take (l - 7)).length = r := by simp; omega
          rw [hlen_d, h21l, bitsF_take]
        have hePre7 : eqPre.getD 7 0 = eqPtFB (ry.take 7) lo7 := by
          rw [heqPre, getD_toArray, getD_eqPreGo ry lo7 1 7 (by omega) (by omega), one_mul,
            List.take_of_length_le (l := lo7) (by omega)]
        have heHi : (if e.2.2 / 32768 < 64 then hiTab.getD (e.2.2 / 32768) 0 else eqAtFB hi (e.2.2 / 32768)) =
            eqPtFB (bitsF (e.2.2 / 32768) 6) hi := by
          rw [← hhi, ← eqAtF_eq_eqPtFB_bitsF' hi (e.2.2 / 32768)]
          split_ifs with hq
          · rw [hhiTab, eqKernelAFB_getD_lt hi _ (by rw [hhi]; exact hq)]
          · exact eqAtFB_eq hi _
        have hlad_get : lad.getD k #[] = foldHalveN ((ry.drop 7).take k) 128 s.toArray := by
          rw [hlad, Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, ← List.getD_eq_getElem?_getD,
            getD_foldLadderGo ((ry.drop 7).take 8) 128 k s.toArray (by simp; omega),
            List.take_take, show min k 8 = k by omega]
        have hfold : mleFold8 ((ry.drop 7).take k ++ bitsF m r) s.toArray =
            (lad.getD k #[]).getD (m % 2 ^ r) 0 := by
          rw [hlad_get, mleFold8_eq, mleFoldA_eq, List.drop_zero, mleFoldB_eq]
          have hlen8 : ((ry.drop 7).take k).length + r = 8 := by simp; omega
          have hsum1 : sumR (fun j => s.getD j 0 * eqBitsF 8 j ((ry.drop 7).take k ++ bitsF m r)) (2 ^ 8) =
              sumR (fun j => s.toArray.getD j 0 * eqBitsF (((ry.drop 7).take k).length + r) j
                ((ry.drop 7).take k ++ bitsF m r)) (2 ^ (((ry.drop 7).take k).length + r)) := by
            rw [hlen8]
            exact sumR_congr' _ _ (2 ^ 8) fun j _ => by rw [getD_toArray]
          rw [hsum1, sumR_foldHalveN ((ry.drop 7).take k) r (bitsF m r) s.toArray, sumR_eqBitsF_bitsF]
          rw [show 2 ^ (((ry.drop 7).take k).length + r - 1) = 128 by rw [hlen8]; norm_num]
        unfold pcDot8_21
        simp only [m2B_mul]
        rw [htake7, hdrop15, hmid8, hePre7, heHi, hfold]; ring
      · simp only [hl15, ↓reduceIte]
        exact pieceDot8_21_pc_eq Ti t ry lo7 hi s hlo hhi e hwb hal
  · simp only [hal, ↓reduceIte]

def regTotalDot8_21 (ry : List FE2) (c0 c1 : FE2) (lo7 hi : List FE2) (hiTab : Array FE2) (s : List FE2) (sA : Array FE2) : FE2 :=
  let eqPre := (eqPreGo ry lo7 1).toArray
  let lad := (foldLadderGo ((ry.drop 7).take 8) 128 sA).toArray
  let s0 := baseAllPiecesB0.foldl (fun acc e => acc + pieceDot8_21 base6.Ti 0 ry lo7 hi hiTab eqPre lad s sA e) 0
  let s1 := leafAllPiecesB1.foldl
    (fun acc e => acc + pieceDot8_21 Lvm6.Leaf.Asm.tiLeaf 1 ry lo7 hi hiTab eqPre lad s sA e) 0
  m2B c0 s0 + m2B c1 s1

theorem regTotalDot8_21_eq (ry : List FE2) (c0 c1 : FE2) (lo7 hi : List FE2) (hiTab : Array FE2) (s : List FE2) (v : FE2)
    (hlo : lo7.length = 7) (hhi : hi.length = 6) (hhiTab : hiTab = eqKernelAFB hi) :
    regTotalDot8_21 ry c0 c1 lo7 hi hiTab s s.toArray =
      dot8_21 (regionTotalF (regClaimBFF base6.Ti Lvm6.Leaf.Asm.tiLeaf) ry c0 c1 v).f lo7 hi s := by
  unfold regTotalDot8_21 regionTotalF regClaimBFF
  dsimp only
  simp only [m2B_mul, foldl_add_sumF, zero_add]
  have hsum0 : (baseAllPiecesB0.map (pieceDot8_21 base6.Ti 0 ry lo7 hi hiTab
      (eqPreGo ry lo7 1).toArray (foldLadderGo ((ry.drop 7).take 8) 128 s.toArray).toArray
      s s.toArray)).sum =
      dot8_21 (fun X => regSumFB base6.Ti .com 0 ry X +
        regSumFB base6.Ti .sflat 0 ry X +
        regSumFB base6.Ti .sigma 0 ry X +
        regSumFB base6.Ti .ks 0 ry X) lo7 hi s := by
    have hmap : baseAllPiecesB0.map (pieceDot8_21 base6.Ti 0 ry lo7 hi hiTab
        (eqPreGo ry lo7 1).toArray (foldLadderGo ((ry.drop 7).take 8) 128 s.toArray).toArray
        s s.toArray) =
        baseAllPiecesB0.map (fun e => dot8_21 (fun X => regTermF ry X (wB base6.Ti e.1 0) e.2.1) lo7 hi s) :=
      List.map_congr_left fun e he => pieceDot8_21_eq base6.Ti 0 ry lo7 hi hiTab _ _ s hlo hhi hhiTab
        rfl rfl e (regAllPiecesB_wb base6.Ti 0 e he)
    rw [hmap, ← dot8_21_list_sum]
    exact dot8_21_congr fun j _ => regAllPiecesB_sum base6.Ti 0 ry _
  have hsum1 : (leafAllPiecesB1.map (pieceDot8_21 Lvm6.Leaf.Asm.tiLeaf 1 ry lo7 hi hiTab
      (eqPreGo ry lo7 1).toArray (foldLadderGo ((ry.drop 7).take 8) 128 s.toArray).toArray
      s s.toArray)).sum =
      dot8_21 (fun X => regSumFB Lvm6.Leaf.Asm.tiLeaf .com 1 ry X +
        regSumFB Lvm6.Leaf.Asm.tiLeaf .sflat 1 ry X +
        regSumFB Lvm6.Leaf.Asm.tiLeaf .sigma 1 ry X +
        regSumFB Lvm6.Leaf.Asm.tiLeaf .ks 1 ry X) lo7 hi s := by
    have hmap : leafAllPiecesB1.map (pieceDot8_21 Lvm6.Leaf.Asm.tiLeaf 1 ry lo7 hi hiTab
        (eqPreGo ry lo7 1).toArray (foldLadderGo ((ry.drop 7).take 8) 128 s.toArray).toArray
        s s.toArray) =
        leafAllPiecesB1.map
          (fun e => dot8_21 (fun X => regTermF ry X (wB Lvm6.Leaf.Asm.tiLeaf e.1 1) e.2.1) lo7 hi s) :=
      List.map_congr_left fun e he => pieceDot8_21_eq Lvm6.Leaf.Asm.tiLeaf 1 ry lo7 hi hiTab _ _ s hlo
        hhi hhiTab rfl rfl e (regAllPiecesB_wb Lvm6.Leaf.Asm.tiLeaf 1 e he)
    rw [hmap, ← dot8_21_list_sum]
    exact dot8_21_congr fun j _ => regAllPiecesB_sum Lvm6.Leaf.Asm.tiLeaf 1 ry _
  rw [hsum0, hsum1, ← dot8_21_mul_left, ← dot8_21_mul_left, ← dot8_21_add]
  exact dot8_21_congr fun j _ => by ring

/-! ### Fast `fWhirPBD`, `fRestBD`, `fProgBD`, `FBcBD` -/

private theorem vf_bind_congr {α β : Type} (m : VF α) {f g : α → VF β} (h : ∀ a, f a = g a) :
    VF.bind m f = VF.bind m g := congrArg (VF.bind m) (funext h)

private theorem vf_guard_congr {α : Type} (b : Bool) {f g : VF α} (h : f = g) :
    VF.guard b f = VF.guard b g := congrArg (VF.guard b) h

def fWhirPBD (clDot8 : List FE2 → List FE2 → List FE2 → Array FE2 → FE2) (v : FE2) : VF Bool :=
  VF.bind (fRoundsT 360020506274909 6) fun rs0 =>
  VF.bind (fTail2 6 25 32 0 (2 ^ 64) 15 1016884870461 5 21 248372323717621 (posListF 26 4 21) (valsMidFB32 true 16 6 26 4 21 rs0)) fun o0 =>
  let α0 := alphasF 6 rs0
  let lam0 := o0.lam
  let σ1 := gluedCF2 (foldsCF 6 rs0 v) o0.y o0.y' lam0 o0.cSum
  VF.bind (fRoundsT 360231628976896 4) fun rs1 =>
  VF.bind (fTail2 4 24 32 1 (2 ^ 64) 11 593511542529 3 16 393163008025943 (posListF 25 5 16) (valsMidFB32 false 12 4 25 5 16 rs1)) fun o1 =>
  let α1 := alphasF 4 rs1
  let lam1 := o1.lam
  let σ2 := gluedCF2 (foldsCF 4 rs1 σ1) o1.y o1.y' lam1 o1.cSum
  VF.bind (fRoundsT 365410141677077 4) fun rs2 =>
  VF.bind (fE2Reads 260) fun s =>
  VF.bind fSep fun _ =>
  VF.bind (fGrpT 30665986917526 2) fun qv2 =>
  VF.bind (fQuery 2 (posListF 24 5 14 qv2)) fun r2 => fun π tr =>
    if finRowsOKBW 4 24 5 14 8 π rs2 s qv2 r2 then
      let α2 := alphasF 4 rs2
      let lo := α1 ++ α2
      let sA := s.toArray
      let g1 := glueDot8 4 16 o1.zv lam1 (posNF 25 5 o1.qv) α2 sA
      let g0 := glueDot8 8 21 o0.zv lam0 (posNF 26 4 o0.qv) lo sA
      let base := clDot8 lo α0 s sA
      some (decide (base + g0 + g1 = foldsCF 4 rs2 σ2), tr)
    else none

theorem fWhirPBD_eq (f : List FE2 → FE2) (clDot8 : List FE2 → List FE2 → List FE2 → Array FE2 → FE2) (v : FE2)
    (hdot : ∀ lo hi s, lo.length = 8 → hi.length = 6 → clDot8 lo hi s s.toArray = dot8 f lo hi s) :
    fWhirPBD clDot8 v = fWhirPBB f v := by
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
    have hg1 := glueDot8_eq 4 16
      (fun y => glueFB2 15 21 (fun y' => f ((padFB (alphasF 6 rs0 ++ y')).drop 6 ++ (padFB (alphasF 6 rs0 ++ y')).take 6))
        o0.zv o0.lam (posNF 26 4 o0.qv) (alphasF 4 rs1 ++ y))
      o1.zv o1.lam (posNF 25 5 o1.qv) (alphasF 4 rs2) s hα2
    have hg0 := glueDot8_eq 8 21
      (fun y' => f ((padFB (alphasF 6 rs0 ++ y')).drop 6 ++ (padFB (alphasF 6 rs0 ++ y')).take 6))
      o0.zv o0.lam (posNF 26 4 o0.qv) (alphasF 4 rs1 ++ alphasF 4 rs2) s hlo
    have hbase : directDotB (fun y => f ((padFB (alphasF 6 rs0 ++ (alphasF 4 rs1 ++ alphasF 4 rs2 ++ y))).drop 6 ++
        (padFB (alphasF 6 rs0 ++ (alphasF 4 rs1 ++ alphasF 4 rs2 ++ y))).take 6)) s 8 =
        dot8 f (alphasF 4 rs1 ++ alphasF 4 rs2) (alphasF 6 rs0) s := by
      unfold directDotB dot8
      refine sumR_congr' _ _ 256 fun j _ => ?_
      dsimp only
      have hlen22 : (alphasF 6 rs0 ++ (alphasF 4 rs1 ++ alphasF 4 rs2 ++ cubePtF 8 j)).length = 22 := by
        simp [hα0, hα1, hα2, cubePtF_length]
      rw [m2B_mul, padFB_of_len22 _ hlen22, List.drop_left' hα0, List.take_left' hα0]
    have hassoc : (fun y => glueFB2 15 21
        (fun y' => f ((padFB (alphasF 6 rs0 ++ y')).drop 6 ++ (padFB (alphasF 6 rs0 ++ y')).take 6))
        o0.zv o0.lam (posNF 26 4 o0.qv) (alphasF 4 rs1 ++ (alphasF 4 rs2 ++ y))) =
        (fun y => glueFB2 15 21
        (fun y' => f ((padFB (alphasF 6 rs0 ++ y')).drop 6 ++ (padFB (alphasF 6 rs0 ++ y')).take 6))
        o0.zv o0.lam (posNF 26 4 o0.qv) ((alphasF 4 rs1 ++ alphasF 4 rs2) ++ y)) :=
      funext fun y => by rw [List.append_assoc]
    have htot :
        clDot8 (alphasF 4 rs1 ++ alphasF 4 rs2) (alphasF 6 rs0) s s.toArray +
          glueDot8 8 21 o0.zv o0.lam (posNF 26 4 o0.qv) (alphasF 4 rs1 ++ alphasF 4 rs2) s.toArray +
          glueDot8 4 16 o1.zv o1.lam (posNF 25 5 o1.qv) (alphasF 4 rs2) s.toArray =
        directDotB (fun y => glueFB2 11 16
          (fun y1 => glueFB2 15 21
            (fun y0 => f ((padFB (alphasF 6 rs0 ++ y0)).drop 6 ++ (padFB (alphasF 6 rs0 ++ y0)).take 6))
            o0.zv o0.lam (posNF 26 4 o0.qv) (alphasF 4 rs1 ++ y1))
          o1.zv o1.lam (posNF 25 5 o1.qv) (alphasF 4 rs2 ++ y)) s 8 := by
      rw [hg1, hassoc, hg0, hbase, hdot _ _ _ hlo hα0]
    rw [htot]
  · rfl

private theorem dot8_dotF_go (lo hi s : List FE2) :
    ∀ (ws : List FE2) (cs : List FClaim) (accD : FE2) (accF : List FE2 → FE2),
      accD = dot8 accF lo hi s →
      dot8 (fun x => (List.zipWith (· * ·) ws (cs.map fun c => c.f x)).foldl (· + ·) (accF x)) lo hi s =
        (List.zipWith (· * ·) ws (cs.map fun c => dot8 c.f lo hi s)).foldl (· + ·) accD := by
  intro ws
  induction ws with
  | nil => intro cs accD accF hacc; exact hacc.symm
  | cons w ws ih =>
    intro cs accD accF hacc
    cases cs with
    | nil => exact hacc.symm
    | cons c cs =>
      simp only [List.map_cons, List.zipWith_cons_cons, List.foldl_cons]
      refine ih cs (accD + w * dot8 c.f lo hi s) (fun x => accF x + w * c.f x) ?_
      rw [dot8_add, dot8_mul_left, hacc]

private theorem batch5_dot8 (γ : FE2) (c0 c1 c2 c3 c4 : FClaim) (lo hi s : List FE2) :
    dot8 (batchF γ [c0, c1, c2, c3, c4]).f lo hi s =
      dotF (powersF γ 5) [dot8 c0.f lo hi s, dot8 c1.f lo hi s, dot8 c2.f lo hi s, dot8 c3.f lo hi s,
        dot8 c4.f lo hi s] := by
  have h0 : (0 : FE2) = dot8 (fun _ => 0) lo hi s := by unfold dot8; simp [sumR_zero']
  exact dot8_dotF_go lo hi s (powersF γ 5) [c0, c1, c2, c3, c4] 0 (fun _ => 0) h0

def fCommitBD : VF ((List FE2 × FE2) × (List FE2 × FE2)) :=
  VF.bind (fCommit ((levsB P17B).getD 0 default).ht ((levsB P17B).getD 0 default).wd) fun _ =>
  VF.bind (fGrp (P17B.lvl 0).gOod (2 * P17B.M - 1)) fun z =>
  VF.bind fReadF fun y => VF.bind fReadF fun y' => VF.pure ((z.take P17B.M, y), (z.drop P17B.M, y'))

def fRestBD (i : ProgB.InstB) (ev0 : List FE2 → FE2) (evPairG : FE2 → List FE2 → FE2 × FE2)
    (c0 c1 : List FE2 × FE2) : VF Bool :=
  VF.bind (VBMulti.fSpCaller6MultiBF 13) fun spF =>
  VF.bind (fE2Samples gC1 (12 + 1 + 5)) fun kc =>
  VF.bind (fTypedProgBBD i.Ti0 i.Ti1 ev0 evPairG i.pwA i.pwB (i.acc.1.map FE2.ofE2, FE2.ofE2 i.acc.2)) fun o =>
  VF.bind (fE2Sample 2) fun μ =>
  VF.bind (fE2Reads 31) fun ts =>
  VF.guard (decide (1 + 4 ≤ P17B.J₀)) <|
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
  let clV := dotF (powersF ro.2 5)
    [c0.2, c1.2, vFrob,
      invOnePlusGFE2 * 0,
      invOnePlusGFE2 * sumF o.rv]
  let clDot8 : List FE2 → List FE2 → List FE2 → Array FE2 → FE2 := fun lo hi s sA =>
    let lo7 := lo.tail
    let tf := 1 + betaFE2 + lo.headD 0
    let hiTab := eqKernelAFB hi
    let d0 := pcDot8Safe c0.1 lo hi s sA
    let d1 := pcDot8Safe c1.1 lo hi s sA
    let dFrob := frobDot8Fact spF o μ ro.1.1 ro.1.2 lo hi s sA
    let dLink := m2B tf (cLinkDot8_21 kc lo7 hi hiTab s sA)
    let dReg := m2B tf (regTotalDot8_21 o.ry o.c0 o.c1 lo7 hi hiTab s sA)
    dotF (powersF ro.2 5) [d0, d1, dFrob, dLink, dReg]
  fWhirPBD clDot8 clV

def fProgBD (iB : Hdr → ProgB.InstB) (ev0 : List FE2 → FE2) (evPairG : FE2 → List FE2 → FE2 × FE2) (x : Hdr) : VF Bool :=
  VF.bind fCommitBD fun c => fRestBD (iB x) ev0 evPairG c.1 c.2

private theorem vf_bind_pure_left {α β : Type} (a : α) (f : α → VF β) :
    VF.bind (VF.pure a) f = f a := rfl

private theorem vf_bind_assoc {α β γ : Type} (m : VF α) (f : α → VF β) (g : β → VF γ) :
    VF.bind (VF.bind m f) g = VF.bind m (fun a => VF.bind (f a) g) := by
  funext π tr; unfold VF.bind; cases m π tr <;> rfl

private theorem vf_bind_guard_left {α β : Type} (b : Bool) (m : VF α) (f : α → VF β) :
    VF.bind (VF.guard b m) f = VF.guard b (VF.bind m f) := by
  funext π tr; unfold VF.guard VF.bind; cases b <;> rfl

theorem fProgBD_eq (iB : Hdr → ProgB.InstB) (ev0 ev1 : List FE2 → FE2)
    (evPairG : FE2 → List FE2 → FE2 × FE2)
    (hPair : ∀ γ rxy, evPairG γ rxy = (phiG4F ev0 γ rxy, phiG4F ev1 γ rxy)) :
    fProgBD iB ev0 evPairG = fProgBB iB ev0 ev1 tyFfastB := by
  funext x
  unfold fProgBD fProgBB fCommitBD fCommitBB fRestBD fRestBB fSpongeBodyBB spSBFB
    fFrobEndB fRingPhaseBB claimOfBHFB tyFfastB claimsBFF
  simp only [fTypedProgBBD_eq _ _ ev0 ev1 evPairG hPair, vf_bind_assoc, vf_bind_pure_left, vf_bind_guard_left]
  refine vf_bind_congr _ fun _ =>
    vf_bind_congr _ fun z =>
    vf_bind_congr _ fun y =>
    vf_bind_congr _ fun y' =>
    VBMulti.fSpCaller6MultiBF_bind 13 _ _ fun spF => ?_
  set spO : KClaimF × KClaimF := (spF.sp1, spF.sp2)
  refine vf_bind_congr _ fun kc =>
    vf_bind_congr _ fun o =>
    vf_bind_congr _ fun μ =>
    vf_bind_congr _ fun ts => ?_
  dsimp only [List.length_cons, List.length_append, List.length_nil, List.take_succ_cons,
    List.drop_succ_cons, List.drop_zero, List.take_zero, List.cons_append, List.nil_append]
  refine vf_guard_congr _ <| vf_guard_congr _ <|
    vf_bind_congr _ fun _ =>
    vf_bind_congr _ fun _ =>
    vf_bind_congr _ fun as =>
    vf_guard_congr _ ?_
  have hval :
      dotF (powersF (ringOutB1F as).2 5)
        [y, y',
          ∑ p : Fin 4, ∑ q : Fin 8, (ringOutB1F as).1.1.getD p.1 0 * (ringOutB1F as).1.2.getD q.1 0 *
            (if 8 * p.1 + q.1 = 0 then
              spO.1.value + m2B μ spO.2.value + m2B (m2B μ μ) o.wEval + ∑ j : Fin 31, frobFE2 (j.1 + 1) (ts.getD j.1 0)
            else ts.getD (8 * p.1 + q.1 - 1) 0),
          invOnePlusGFE2 * 0, invOnePlusGFE2 * sumF o.rv] =
      dotF (powersF (ringOutB1F as).2 5)
        [y, y',
          ∑ p : Fin 4, ∑ q : Fin 8, (ringOutB1F as).1.1.getD p.1 0 * (ringOutB1F as).1.2.getD q.1 0 *
            (if 8 * p.1 + q.1 = 0 then
              spO.1.value + μ * spO.2.value + (μ * μ) * o.wEval + ∑ j : Fin 31, frobFE2 (j.1 + 1) (ts.getD j.1 0)
            else ts.getD (8 * p.1 + q.1 - 1) 0),
          invOnePlusGFE2 * 0, invOnePlusGFE2 * sumF o.rv] := by
    simp only [m2B_mul]
  rw [hval]
  refine fWhirPBD_eq _ _ _ fun lo hi s hlo hhi => ?_
  have hlo7 : lo.tail.length = 7 := by simp [hlo]
  dsimp only [List.drop]
  rw [batch5_dot8]
  refine congrArg (dotF (powersF (ringOutB1F as).2 5)) ?_
  simp only [List.cons.injEq, and_true]
  exact ⟨pcDot8Safe_eq _ lo hi s hlo hhi,
    pcDot8Safe_eq _ lo hi s hlo hhi,
    (frobDot8Fact_eq spF o μ (ringOutB1F as).1.1 (ringOutB1F as).1.2 lo hi s s.toArray).trans
      (frobDot8_eq spO o μ ts (ringOutB1F as).1.1 (ringOutB1F as).1.2 lo hi s hlo hhi),
    by rw [dot8_liftTowerF _ lo hi s hlo, cLinkDot8_21_eq kc lo.tail hi (eqKernelAFB hi) s hlo7 hhi rfl],
    by rw [dot8_liftTowerF _ lo hi s hlo, regTotalDot8_21_eq o.ry o.c0 o.c1 lo.tail hi (eqKernelAFB hi) s (sumF o.rv) hlo7 hhi rfl]⟩

/-- Fast shape-B verifier with factored terminal inner product (`directDot8`, `A3b`) and shared-context `phiFastPairG`. -/
def FBcBD (iB : Hdr → ProgB.InstB) (ev0 : List FE2 → FE2) (evPairG : FE2 → List FE2 → FE2 × FE2)
    (π : ByteArray) (acc : List NV) : Bool :=
  match fProgBD iB ev0 evPairG (hdrView P17B (hdrBytesB π)) π acc.reverse with
  | some (b, []) => b
  | _ => false

theorem FBcBD_eq (iB : Hdr → ProgB.InstB) (ev0 ev1 : List FE2 → FE2)
    (evPairG : FE2 → List FE2 → FE2 × FE2)
    (hPair : ∀ γ rxy, evPairG γ rxy = (phiG4F ev0 γ rxy, phiG4F ev1 γ rxy)) :
    FBcBD iB ev0 evPairG = FBc iB ev0 ev1 tyFfastB := by
  funext π acc
  unfold FBcBD FBc
  rw [fProgBD_eq iB ev0 ev1 evPairG hPair, fProgBB_eq]
  rfl

end DirectDot8

end Lvm6.Subfield32.Fast

#print axioms Lvm6.Subfield32.Fast.FBcBD_eq
