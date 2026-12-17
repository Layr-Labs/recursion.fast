import SixCheckpointFastSlot
-- Fast specialized shape-B verifier (`FBcB`, `M = 22`, `26x26x24-TIGHT-b224`, zero transpose, zero mini-bus).
-- `d2`: the sponge claims are on the committed stack (`pushSA`, `ringDot8D`, `cOutDot8D`, `cLinkDot8D`);
-- `rf6`: the Frobenius switch's claim is the two ring kernels under coefficient lists (`frobDot8_eq`).
import Lvm6VTwBFast
import Subfield32TwinVTwBF

set_option autoImplicit false

namespace Lvm6.Subfield32.Fast
open Lvm6.V
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V Lvm.Typed Lvm.Loop Lvm.M3
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ty (TInst6 phiVarsE gTau gZero gGamma gWire gKappa selBitsE)
open Finset

def glueFB2 (ko t : ℕ) (φ : List FE2 → FE2) (zv : List FE2) (lam : FE2) (pk : ℕ → ℕ) (y : List FE2) : FE2 :=
  φ y + lam * eqLF (ko + 1) zv y + lam * lam * eqLF (ko + 1) (zv.drop (ko + 1)) y +
    lam * (psum lam (fun k => colGoB (ko + 1) (nwFH (kOfNat (pk k))) y) t).1

theorem glueFB2_eq : glueFB2 = glueF2 := by
  funext ko t φ zv lam pk y
  simp only [glueFB2, glueF2, colGoB_eq, colGo_eq, nwFH_eq]

def fMidBWS (TF TO TQ wd' i ko ℓ h h' kq t c : ℕ) (z : Bool) (frest : (List FE2 → FE2) → FE2 → VF Bool)
    (φ : List FE2 → FE2) (σ : FE2) : VF Bool :=
  VF.bind (fRoundsT TF ℓ) fun rs =>
  VF.bind (fTail2 ℓ h' wd' i TO ko TQ kq t (posListF h c t) (valsMidFB z (ko + 1) ℓ h c t rs)) fun o =>
  frest (glueFB2 ko t (fun y => φ (alphasF ℓ rs ++ y)) o.zv (o.qv.getD (kq + 1) 0) (posNF h c o.qv))
    (gluedCF2 (foldsCF ℓ rs σ) o.y o.y' (o.qv.getD (kq + 1) 0) o.cSum)

theorem fMidBWS_eq : fMidBWS = fMidWS := by
  funext TF TO TQ wd' i ko ℓ h h' kq t c z frest φ σ
  simp only [fMidBWS, fMidWS, valsMidFB_eq, valsMidFH_eq, glueFB2_eq]

def finRowsOKBW (ℓ h c t τ : ℕ) (π : ByteArray) (rs : List RndF) (s qv : List FE2) (r : RowsF) : Bool :=
  decide (∀ k : Fin t, foldRowFB (FE2.ofK (kOfNat (posNF h c qv k))) ℓ rs (laneF64 false π r r.os[(k : ℕ)]?) 0 =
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
  fMidBWS 5771603405950538 (2 ^ 64) 1482313335263 32 0 15 6 23 22 5 30 5 true
    (fMidBWS 5766185755694640 (2 ^ 64) 17786047535697 32 1 11 4 22 21 4 22 5 false
      (fFinBBWS 6008715251124900 15811251098380 2 4 21 6 17 2 8))
    (fun y => f ((padFB y).drop 6 ++ (padFB y).take 6)) v

theorem fWhirPBB_eq : fWhirPBB = fWhirPB := by
  funext f v
  simp only [fWhirPBB, fWhirPB, fLB1, fMidBWS_eq, fFinBBWS_eq]

def fRestBB (i : ProgB.InstB) (ev : List FE2 → FE2) (tyF : OutBF → List FClaim) (pwBS : FE2 → PwFn)
    (pB : List FE2) (c0 c1 : FClaim) : VF Bool :=
  VF.bind fSpongeBodyRB fun s =>
  VF.bind (fTypedEndBBS i.Ti ev i.pwA pwBS (i.acc.1.map FE2.ofE2, FE2.ofE2 i.acc.2) pB s.2) fun o =>
  VF.bind (fFrobEndBB s.1.1 (wBitOfFB o)) fun fin =>
  VF.guard (decide ((c0 :: c1 :: (s.1.2 ++ tyF o)).length + 1 ≤ P17B.J₀))
    (VF.bind (fRingPhaseBB P17B fin (c0 :: c1 :: (s.1.2 ++ tyF o))) fun cl => fWhirPBB cl.f cl.v)

def fProgBB (iB : Hdr → ProgB.InstB) (ev : List FE2 → FE2) (tyF : Hdr → OutBF → List FClaim)
    (pwS : Hdr → List FE2 → FE2 → PwFn) (x : Hdr) : VF Bool :=
  VF.bind (fE2Reads phiVarsE) fun pB => VF.bind fCommitBB fun c => fRestBB (iB x) ev (tyF x) (pwS x pB) pB c.1 c.2

theorem fProgBB_eq (iB : Hdr → ProgB.InstB) (ev : List FE2 → FE2) (tyF : Hdr → OutBF → List FClaim)
    (pwS : Hdr → List FE2 → FE2 → PwFn)
    (h : ∀ x pB y, (pwS x pB y).f = (iB x).pwB (pB.map FE2.toE2) (FE2.toE2 y)) :
    fProgBB iB ev tyF pwS = fProgB iB ev tyF := by
  funext x
  unfold fProgBB fProgB fRestBB fRestB
  have e : ∀ pB, (fun y => (pwS x pB y).f) = (fun y => (iB x).pwB (pB.map FE2.toE2) (FE2.toE2 y)) :=
    fun pB => funext fun y => h x pB y
  simp only [fTypedEndBBS_eq, e, fCommitBB_eq, fSpongeBodyRB_eq, fFrobEndBB_eq, wBitOfFB_eq,
    fRingPhaseBB_eq, fWhirPBB_eq]

def FBcB (iB : Hdr → ProgB.InstB) (ev : List FE2 → FE2) (tyF : Hdr → OutBF → List FClaim)
    (pwS : Hdr → List FE2 → FE2 → PwFn) (π : ByteArray) (acc : List NV) : Bool :=
  match fProgBB iB ev tyF pwS (hdrView P17B (hdrBytesB π)) π acc.reverse with
  | some (b, []) => b
  | _ => false

theorem FBcB_eq (iB : Hdr → ProgB.InstB) (ev : List FE2 → FE2) (tyF : Hdr → OutBF → List FClaim)
    (pwS : Hdr → List FE2 → FE2 → PwFn)
    (h : ∀ x pB y, (pwS x pB y).f = (iB x).pwB (pB.map FE2.toE2) (FE2.toE2 y)) :
    FBcB iB ev tyF pwS = FBc iB ev tyF := by
  funext π acc
  simp only [FBcB, FBc, fProgBB_eq iB ev tyF pwS h]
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

/-- Specification of the terminal 256-point dot product on `lo ++ cubePtF 8 j ++ hi`. -/
def dot8 (f : List FE2 → FE2) (lo hi s : List FE2) : FE2 :=
  sumR (fun j => f (lo ++ cubePtF 8 j ++ hi) * s.getD j 0) 256

private theorem sumR_add_fn (f g : ℕ → FE2) : ∀ n, sumR (fun j => f j + g j) n = sumR f n + sumR g n
  | 0 => by simp [sumR]
  | n + 1 => by rw [sumR, sumR, sumR, sumR_add_fn f g n]; ring

private theorem sumR_mul_left (c : FE2) (f : ℕ → FE2) : ∀ n, sumR (fun j => c * f j) n = c * sumR f n
  | 0 => by simp [sumR]
  | n + 1 => by rw [sumR, sumR, sumR_mul_left c f n, mul_add]

theorem sumR_zero' : ∀ n, sumR (fun _ => (0 : FE2)) n = 0
  | 0 => rfl
  | n + 1 => by rw [sumR, sumR_zero' n, add_zero]

theorem dot8_add (f g : List FE2 → FE2) (lo hi s : List FE2) :
    dot8 (fun x => f x + g x) lo hi s = dot8 f lo hi s + dot8 g lo hi s := by
  unfold dot8
  have h : (fun j => (f (lo ++ cubePtF 8 j ++ hi) + g (lo ++ cubePtF 8 j ++ hi)) * s.getD j 0) =
      fun j => f (lo ++ cubePtF 8 j ++ hi) * s.getD j 0 + g (lo ++ cubePtF 8 j ++ hi) * s.getD j 0 :=
    funext fun j => add_mul _ _ _
  rw [h, sumR_add_fn]

theorem dot8_mul_left (c : FE2) (f : List FE2 → FE2) (lo hi s : List FE2) :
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

private theorem dot8_sumRangeFE2 (n : ℕ) (F : ℕ → List FE2 → FE2) (lo hi s : List FE2) :
    dot8 (fun x => sumRangeFE2 n fun i => F i x) lo hi s = sumRangeFE2 n fun i => dot8 (F i) lo hi s := by
  simp only [sumRangeFE2_eq, dot8, sumR_eq_sum']
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]

private theorem dot8_list_sum {α : Type} (xs : List α) (F : α → List FE2 → FE2) (lo hi s : List FE2) :
    dot8 (fun x => (xs.map fun a => F a x).sum) lo hi s = (xs.map fun a => dot8 (F a) lo hi s).sum := by
  induction xs with
  | nil =>
    simp only [List.map_nil, List.sum_nil, dot8, zero_mul]
    exact sumR_zero' 256
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [dot8_add, ih]

private theorem alphasF_length : ∀ (n : ℕ) (rs : List RndF), (alphasF n rs).length = n
  | 0, _ => rfl
  | n + 1, rs => by simp [alphasF, alphasF_length n rs.tail]

theorem cubePtF_length (k j : ℕ) : (cubePtF k j).length = k := by
  simp [cubePtF]

theorem cubePtF_eq_bitsF : ∀ (k j : ℕ), cubePtF k j = (bitsF j k : List FE2)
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

/-- Halve an array of size `2 * half` by folding coordinate `0` at challenge `y`. -/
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
    intro u
    unfold eqBitsF
    rw [prodLF]
    have hb0 : (2 * u).testBit 0 = false := by simp [Nat.testBit_zero]
    simp only [hb0, Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons]
    refine congrArg (_ * ·) (prodLF_congr' k _ _ (fun i _ X => ?_) ys)
    rw [Nat.testBit_succ, Nat.mul_div_cancel_left u (by norm_num)]
  have heq_odd : ∀ u, eqBitsF (k + 1) (2 * u + 1) (y :: ys) = y * eqBitsF k u ys := by
    intro u
    unfold eqBitsF
    rw [prodLF]
    have hb0 : (2 * u + 1).testBit 0 = true := by simp [Nat.testBit_zero]
    simp only [hb0, ↓reduceIte, List.headD_cons, List.tail_cons]
    refine congrArg (_ * ·) (prodLF_congr' k _ _ (fun i _ X => ?_) ys)
    rw [Nat.testBit_succ, show (2 * u + 1) / 2 = u by omega]
  have hstep : ∀ (g : ℕ → FE2) (n : ℕ), sumR g (2 * n) = sumR (fun u => g (2 * u) + g (2 * u + 1)) n := by
    intro g n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, sumR, sumR, sumR, ih]; ring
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
      have htl : (z.drop off).tail = z.drop (off + 1) := by
        rw [List.tail_drop]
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
          intro i hi _
          simp only [cubePtF, List.getElem_take, List.getElem_ofFn]
        have hsplit : cubePtF (n + 1) j = cubePtF n j ++ (cubePtF (n + 1) j).drop n := by
          rw [← htake, List.take_append_drop]
        rw [hsplit, prodLF_append_left _ n _ _ hlen]
      rw [hpre, ih]
      have hlast : (cubePtF (n + 1) j).getD n 0 = if j.testBit n then 1 else 0 := by
        rw [cubePtF, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp), List.getElem_ofFn]
        rfl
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

/-- `psum` on `m2B` (eliminates slow `FE2.mul`). -/
def psumB (lam : FE2) (f : ℕ → FE2) : ℕ → FE2 × FE2
  | 0 => (0, m2B lam lam)
  | n + 1 => let r := psumB lam f n; (r.1 + m2B r.2 (f n), m2B r.2 lam)

private theorem psumB_eq (lam : FE2) (f : ℕ → FE2) : ∀ n, psumB lam f n = psum lam f n
  | 0 => by simp [psumB, psum, m2B_mul]
  | n + 1 => by simp [psumB, psum, psumB_eq lam f n, m2B_mul]

/-- Fast `eqLF` on `m2B` (`1 + z_i + y_i` in char 2). -/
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

/-- Factored `glueFB2` terminal dot product (L0: `a = 8, t = 21`; L1: `a = 4, t = 16`). -/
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

/-! ### `pcDot8`: point-claim dot product -/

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
  rw [m2B_mul, m2B_mul, mleFold8_eq, mleFoldA_eq, List.drop_zero, mleFoldB_eq]
  rw [← sumR_mul_left]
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

/-! ### `ringDot8`: ring-switch claim dot product -/

private theorem zip_foldl_eqPtFB : ∀ (a b : List FE2) (c : FE2),
    (List.zip a b).foldl (fun prod (p : FE2 × FE2) => m2B prod (1 + p.1 + p.2)) c = c * eqPtFB a b
  | [], _, c => by simp [eqPtFB]
  | _ :: _, [], c => by simp [eqPtFB]
  | x :: a, y :: b, c => by
    simp only [List.zip_cons_cons, List.foldl_cons, eqPtFB]
    rw [zip_foldl_eqPtFB a b, m2B_mul, m2B_mul, mul_assoc]

def ringWeightDot8 (r cf lo hi : List FE2) (sA : Array FE2) : FE2 :=
  (cf.foldl (fun (acc : FE2 × List FE2) c =>
    (acc.1 + m2B c (pcDot8 acc.2 lo hi sA), acc.2.map FE2.sq)) (0, r)).1

private theorem ringWeightDot8_go (lo hi s : List FE2) (hlo : lo.length = 8) (hhi : hi.length = 6) :
    ∀ (cf : List FE2) (accD : FE2) (accF : List FE2 → FE2) (r : List FE2),
      r.length = 22 → accD = dot8 accF lo hi s →
      (cf.foldl (fun (acc : FE2 × List FE2) c =>
        (acc.1 + m2B c (pcDot8 acc.2 lo hi s.toArray), acc.2.map FE2.sq)) (accD, r)).1 =
      dot8 (fun x => (cf.foldl (fun (acc : FE2 × List FE2) c =>
        (acc.1 + (List.zip acc.2 x).foldl (fun prod p => m2B prod (1 + p.1 + p.2)) c,
          acc.2.map FE2.sq)) (accF x, r)).1) lo hi s
  | [], accD, accF, _, _, hacc => hacc
  | c :: cf, accD, accF, r, hr, hacc => by
    simp only [List.foldl_cons]
    refine ringWeightDot8_go lo hi s hlo hhi cf
      (accD + m2B c (pcDot8 r lo hi s.toArray))
      (fun x => accF x + (List.zip r x).foldl (fun prod p => m2B prod (1 + p.1 + p.2)) c)
      (r.map FE2.sq) (by simp [hr]) ?_
    rw [dot8_add, ← hacc, m2B_mul, pcDot8_eq r lo hi s hr hlo hhi, ← dot8_mul_left]
    refine congrArg (_ + ·) ?_
    exact dot8_congr fun j _ => (zip_foldl_eqPtFB r _ c).symm

def ringDot8 (pt cf lo hi s : List FE2) (sA : Array FE2) : FE2 :=
  if pt.length = 22 then ringWeightDot8 pt cf lo hi sA
  else dot8 (fun x => m2B (eqEvalF [] (x.drop pt.length)) (ringWeightB pt (x.take pt.length) cf)) lo hi s

/-- **The ring weight of a point under an arbitrary coefficient list** (on `m2B`; `rf6`'s bundle
weights): `x ↦ Σ_k cf_k·eq(pt^(2^k), x)`, the whole-stack selector included. -/
def ringWF (pt cf : List FE2) : List FE2 → FE2 :=
  fun x => m2B (eqEvalF [] (x.drop pt.length)) (ringWeightB pt (x.take pt.length) cf)

/-- **`ringDot8` for an arbitrary coefficient list.** -/
theorem ringDot8_eqG (pt cf lo hi s : List FE2) (hlo : lo.length = 8) (hhi : hi.length = 6) :
    ringDot8 pt cf lo hi s s.toArray = dot8 (ringWF pt cf) lo hi s := by
  unfold ringDot8 ringWF
  split_ifs with hpt
  · unfold ringWeightDot8
    have h0 : (0 : FE2) = dot8 (fun _ => 0) lo hi s := by
      unfold dot8; simp [sumR_zero']
    rw [ringWeightDot8_go lo hi s hlo hhi cf 0 (fun _ => 0) pt hpt h0]
    refine dot8_congr fun j _ => ?_
    have hxlen : (lo ++ cubePtF 8 j ++ hi).length = 22 := by simp [hlo, hhi, cubePtF_length]
    rw [hpt, List.drop_eq_nil_of_le (by omega), List.take_of_length_le (by omega), m2B_mul]
    simp [eqEvalF, ringWeightB]
  · rfl

/-! ### `d2`: weights of the logical stack at the terminal dot product

`pushF W` and `pushRF W` (`Lvm6VTwBSp`) are `W` read through `Dup.dupAddr`. On a terminal point
`lo ++ cube(j) ++ hi` the coordinates `9 … 12` are bits `1 … 4` of `j`, so a pushed weight's dot product with the
final polynomial `s` is the weight's own with `pushSA s` (`dot8_pushF`): the entries with bits `1 … 4` set are
replaced by those 16 below. For `pushRF` (the ring claim) two sparse terms come on top (`dot8_pushRF`). -/

private theorem toArr_toList (a : Array FE2) : a.toList.toArray = a := rfl

private theorem getD_toList (a : Array FE2) (i : ℕ) : a.toList.getD i 0 = a.getD i 0 :=
  (getD_toArray a.toList i).symm

private theorem getD_ofFnN (n : ℕ) (f : ℕ → FE2) (i : ℕ) :
    (Array.ofFn (n := n) fun j => f j.1).getD i 0 = if i < n then f i else 0 := by
  by_cases h : i < n
  · rw [if_pos h, getD_ofFn n _ 0 i h]
  · rw [if_neg h, Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by simp; omega)]
    rfl

/-- The final polynomial as a pushed weight sees it: an index with bits `1 … 4` set reads the one 16 below. -/
def pushSA (sA : Array FE2) : Array FE2 :=
  Array.ofFn (n := 256) fun j => if 30 ≤ j.1 % 32 then sA.getD (j.1 - 16) 0 else sA.getD j.1 0

/-- A compact array of sixteen entries spread over the indices with bits `1 … 4` set: entry `i` at index
`32·(i / 2) + 30 + i % 2`, `0` elsewhere. -/
def spreadT (c : Array FE2) : Array FE2 :=
  Array.ofFn (n := 256) fun j => if 30 ≤ j.1 % 32 then c.getD (2 * (j.1 / 32) + j.1 % 2) 0 else 0

/-- `s[j] + s[j - 16]` at the sixteen indices `j` with bits `1 … 4` set, compact: entry `i` is index
`32·(i / 2) + 30 + i % 2`. -/
def tCA (sA : Array FE2) : Array FE2 :=
  Array.ofFn (n := 16) fun i =>
    sA.getD (32 * (i.1 / 2) + 30 + i.1 % 2) 0 + sA.getD (32 * (i.1 / 2) + 14 + i.1 % 2) 0

/-- `tCA` on the indices `30`, `31` only (entries `0`, `1`). -/
def tC2A (sA : Array FE2) : Array FE2 :=
  Array.ofFn (n := 16) fun i => if i.1 < 2 then sA.getD (30 + i.1) 0 + sA.getD (14 + i.1) 0 else 0

/-- `s[j] + s[j - 16]` at the indices `j` with bits `1 … 4` set, `0` elsewhere (specification side: the verifier
uses `tCA`). -/
def tSA (sA : Array FE2) : Array FE2 := spreadT (tCA sA)

/-- `tSA` on the indices `30`, `31` only (specification side: the verifier uses `tC2A`). -/
def tS2A (sA : Array FE2) : Array FE2 := spreadT (tC2A sA)

private theorem getD_pushSA (sA : Array FE2) (j : ℕ) :
    (pushSA sA).getD j 0 = if j < 256 then (if 30 ≤ j % 32 then sA.getD (j - 16) 0 else sA.getD j 0) else 0 :=
  getD_ofFnN 256 (fun j => if 30 ≤ j % 32 then sA.getD (j - 16) 0 else sA.getD j 0) j

private theorem getD_spreadT (c : Array FE2) (j : ℕ) :
    (spreadT c).getD j 0 =
      if j < 256 then (if 30 ≤ j % 32 then c.getD (2 * (j / 32) + j % 2) 0 else 0) else 0 :=
  getD_ofFnN 256 (fun j => if 30 ≤ j % 32 then c.getD (2 * (j / 32) + j % 2) 0 else 0) j

private theorem getD_tCA (sA : Array FE2) (i : ℕ) :
    (tCA sA).getD i 0 = if i < 16 then
      sA.getD (32 * (i / 2) + 30 + i % 2) 0 + sA.getD (32 * (i / 2) + 14 + i % 2) 0 else 0 :=
  getD_ofFnN 16 (fun i => sA.getD (32 * (i / 2) + 30 + i % 2) 0 + sA.getD (32 * (i / 2) + 14 + i % 2) 0) i

private theorem getD_tC2A (sA : Array FE2) (i : ℕ) :
    (tC2A sA).getD i 0 = if i < 16 then (if i < 2 then sA.getD (30 + i) 0 + sA.getD (14 + i) 0 else 0) else 0 :=
  getD_ofFnN 16 (fun i => if i < 2 then sA.getD (30 + i) 0 + sA.getD (14 + i) 0 else 0) i

private theorem getD_tSA (sA : Array FE2) (j : ℕ) :
    (tSA sA).getD j 0 = if j < 256 then (if 30 ≤ j % 32 then sA.getD j 0 + sA.getD (j - 16) 0 else 0) else 0 := by
  unfold tSA
  rw [getD_spreadT]
  by_cases hj : j < 256
  · rw [if_pos hj, if_pos hj]
    by_cases h : 30 ≤ j % 32
    · rw [if_pos h, if_pos h, getD_tCA, if_pos (by omega)]
      have e1 : 32 * ((2 * (j / 32) + j % 2) / 2) + 30 + (2 * (j / 32) + j % 2) % 2 = j := by omega
      have e2 : 32 * ((2 * (j / 32) + j % 2) / 2) + 14 + (2 * (j / 32) + j % 2) % 2 = j - 16 := by omega
      rw [e1, e2]
    · rw [if_neg h, if_neg h]
  · rw [if_neg hj, if_neg hj]

private theorem getD_tS2A (sA : Array FE2) (j : ℕ) :
    (tS2A sA).getD j 0 =
      if j < 256 then (if j = 30 ∨ j = 31 then sA.getD j 0 + sA.getD (j - 16) 0 else 0) else 0 := by
  unfold tS2A
  rw [getD_spreadT]
  by_cases hj : j < 256
  · rw [if_pos hj, if_pos hj]
    by_cases h : 30 ≤ j % 32
    · rw [if_pos h, getD_tC2A, if_pos (by omega)]
      by_cases h2 : j = 30 ∨ j = 31
      · rw [if_pos (by omega), if_pos h2]
        have e1 : 30 + (2 * (j / 32) + j % 2) = j := by omega
        have e2 : 14 + (2 * (j / 32) + j % 2) = j - 16 := by omega
        rw [e1, e2]
      · rw [if_neg (by omega), if_neg h2]
    · rw [if_neg h, if_neg (by omega)]
  · rw [if_neg hj, if_neg hj]

/-- A list of eight coordinates, written out. -/
private theorem list8 (l : List FE2) (hl : l.length = 8) :
    ∃ a0 a1 a2 a3 a4 a5 a6 a7, l = [a0, a1, a2, a3, a4, a5, a6, a7] := by
  rcases l with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | ⟨a8, l⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals first
    | exact ⟨_, _, _, _, _, _, _, _, rfl⟩
    | (simp only [List.length_cons, List.length_nil] at hl; omega)

/-- A list of six coordinates, written out. -/
private theorem list6 (l : List FE2) (hl : l.length = 6) :
    ∃ a0 a1 a2 a3 a4 a5, l = [a0, a1, a2, a3, a4, a5] := by
  rcases l with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, l⟩⟩⟩⟩⟩⟩⟩
  all_goals first
    | exact ⟨_, _, _, _, _, _, rfl⟩
    | (simp only [List.length_cons, List.length_nil] at hl; omega)

/-- Bit `i` of `j` as a field element (a coordinate of `cubePtF`). -/
private def cb (j i : ℕ) : FE2 := if j.testBit i then 1 else 0

private theorem cube8 (j : ℕ) :
    cubePtF 8 j = [cb j 0, cb j 1, cb j 2, cb j 3, cb j 4, cb j 5, cb j 6, cb j 7] := rfl

set_option maxRecDepth 100000 in
/-- The bit facts of the indices below 256 that the pushed weights use. -/
private theorem bits256 : ∀ j, j < 256 →
    ((j.testBit 1 && j.testBit 2 && j.testBit 3) = decide (14 ≤ j % 16)) ∧
    (14 ≤ j % 16 →
      ((if 30 ≤ j % 32 then j else j + 16).testBit 0 = j.testBit 0 ∧
       (if 30 ≤ j % 32 then j else j + 16).testBit 1 = true ∧
       (if 30 ≤ j % 32 then j else j + 16).testBit 2 = true ∧
       (if 30 ≤ j % 32 then j else j + 16).testBit 3 = true ∧
       (if 30 ≤ j % 32 then j else j + 16).testBit 4 = true ∧
       (if 30 ≤ j % 32 then j else j + 16).testBit 5 = j.testBit 5 ∧
       (if 30 ≤ j % 32 then j else j + 16).testBit 6 = j.testBit 6 ∧
       (if 30 ≤ j % 32 then j else j + 16).testBit 7 = j.testBit 7)) ∧
    ((j.testBit 5 || j.testBit 6 || j.testBit 7) = decide (32 ≤ j)) := by
  decide

private theorem push_pt (g : List FE2 → FE2) (L hi : List FE2) (j : ℕ) (hj : j < 256) :
    cb j 1 * cb j 2 * cb j 3 * g (L ++ [cb j 0, 1, 1, 1, 1, cb j 5, cb j 6, cb j 7] ++ hi) =
      if 14 ≤ j % 16 then g (L ++ cubePtF 8 (if 30 ≤ j % 32 then j else j + 16) ++ hi) else 0 := by
  obtain ⟨h123, hT, -⟩ := bits256 j hj
  by_cases h : 14 ≤ j % 16
  · obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := hT h
    have h1 : j.testBit 1 = true ∧ j.testBit 2 = true ∧ j.testBit 3 = true := by
      simpa [h, and_assoc] using h123
    rw [if_pos h, cube8]
    simp only [cb, e0, e1, e2, e3, e4, e5, e6, e7, h1.1, h1.2.1, h1.2.2, ↓reduceIte, one_mul]
  · rw [if_neg h]
    have h1 : (j.testBit 1 && j.testBit 2 && j.testBit 3) = false := by simpa [h] using h123
    simp only [cb]
    cases hb1 : j.testBit 1 <;> cases hb2 : j.testBit 2 <;> cases hb3 : j.testBit 3 <;>
      simp_all

private theorem sumR_blocks32 (f g : ℕ → FE2)
    (h : ∀ b, sumR (fun i => f (32 * b + i)) 32 = sumR (fun i => g (32 * b + i)) 32) :
    ∀ n, sumR f (32 * n) = sumR g (32 * n)
  | 0 => rfl
  | n + 1 => by
    rw [Nat.mul_succ, sumR_add' f (32 * n) 32, sumR_add' g (32 * n) 32, sumR_blocks32 f g h n, h n]

/-- The reindexing behind a pushed weight: the indices with bits `1 … 3` set, sent to bits `1 … 4` set. -/
private theorem sumR_push256 (G S : ℕ → FE2) :
    sumR (fun j => if 14 ≤ j % 16 then G (if 30 ≤ j % 32 then j else j + 16) * S j else 0) 256 =
      sumR (fun j => G j * (if 30 ≤ j % 32 then S j + S (j - 16) else 0)) 256 := by
  refine sumR_blocks32 _ _ (fun b => ?_) 8
  refine (sumR_congr' _ (fun i => if 14 ≤ i % 16 then
      G (if 30 ≤ i then 32 * b + i else 32 * b + (i + 16)) * S (32 * b + i) else 0) 32 fun i hi => ?_).trans
    (Eq.trans ?_ (sumR_congr' _ (fun i => G (32 * b + i) *
      (if 30 ≤ i then S (32 * b + i) + S (32 * b + (i - 16)) else 0)) 32 fun i hi => ?_).symm)
  · have e1 : (32 * b + i) % 16 = i % 16 := by omega
    have e2 : (32 * b + i) % 32 = i := by omega
    simp only [e1, e2, Nat.add_assoc]
  · simp only [sumR, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLeDiff, ↓reduceIte, mul_zero,
      add_zero, zero_add]
    ring
  · have e2 : (32 * b + i) % 32 = i := by omega
    simp only [e2]
    split_ifs with h
    · rw [show 32 * b + i - 16 = 32 * b + (i - 16) by omega]
    · rfl

/-- **A pushed term at the terminal dot product**: `x₉·x₁₀·x₁₁·g(set1F x)` against `s` is `g` against `tSA s`. -/
private theorem dot8_pushG (f g : List FE2 → FE2) (lo hi s : List FE2) (hlo : lo.length = 8) :
    dot8 (fun x => f x + x.getD 9 0 * x.getD 10 0 * x.getD 11 0 * g (set1F x)) lo hi s =
      dot8 f lo hi s + dot8 g lo hi (tSA s.toArray).toList := by
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, rfl⟩ := list8 lo hlo
  rw [dot8_add]
  refine congrArg (dot8 f _ hi s + ·) ?_
  have e' : ∀ (c0 c1 c2 c3 c4 c5 c6 c7 : FE2),
      ([l0, l1, l2, l3, l4, l5, l6, l7] ++ [c0, c1, c2, c3, c4, c5, c6, c7] ++ hi).getD 9 0 * ([l0, l1, l2, l3, l4, l5, l6, l7] ++ [c0, c1, c2, c3, c4, c5, c6, c7] ++ hi).getD 10 0 *
        ([l0, l1, l2, l3, l4, l5, l6, l7] ++ [c0, c1, c2, c3, c4, c5, c6, c7] ++ hi).getD 11 0 * g (set1F ([l0, l1, l2, l3, l4, l5, l6, l7] ++ [c0, c1, c2, c3, c4, c5, c6, c7] ++ hi)) =
      c1 * c2 * c3 * g ([l0, l1, l2, l3, l4, l5, l6, l7] ++ [c0, 1, 1, 1, 1, c5, c6, c7] ++ hi) :=
    fun _ _ _ _ _ _ _ _ => rfl
  have hL : ∀ j, j < 256 →
      ([l0, l1, l2, l3, l4, l5, l6, l7] ++ cubePtF 8 j ++ hi).getD 9 0 * ([l0, l1, l2, l3, l4, l5, l6, l7] ++ cubePtF 8 j ++ hi).getD 10 0 *
          ([l0, l1, l2, l3, l4, l5, l6, l7] ++ cubePtF 8 j ++ hi).getD 11 0 * g (set1F ([l0, l1, l2, l3, l4, l5, l6, l7] ++ cubePtF 8 j ++ hi)) * s.getD j 0 =
        if 14 ≤ j % 16 then
          g ([l0, l1, l2, l3, l4, l5, l6, l7] ++ cubePtF 8 (if 30 ≤ j % 32 then j else j + 16) ++ hi) * s.getD j 0
        else 0 := by
    intro j hj
    have e := push_pt g [l0, l1, l2, l3, l4, l5, l6, l7] hi j hj
    rw [cube8 j, e', e]
    split_ifs <;> first | rfl | rw [zero_mul]
  have hR : ∀ j, j < 256 →
      g ([l0, l1, l2, l3, l4, l5, l6, l7] ++ cubePtF 8 j ++ hi) * (tSA s.toArray).toList.getD j 0 =
        g ([l0, l1, l2, l3, l4, l5, l6, l7] ++ cubePtF 8 j ++ hi) * (if 30 ≤ j % 32 then s.getD j 0 + s.getD (j - 16) 0 else 0) := by
    intro j hj
    rw [getD_toList (tSA s.toArray) j, getD_tSA, if_pos hj, getD_toArray, getD_toArray]
  exact (sumR_congr' _ _ 256 hL).trans
    ((sumR_push256 (fun k => g ([l0, l1, l2, l3, l4, l5, l6, l7] ++ cubePtF 8 k ++ hi)) (fun k => s.getD k 0)).trans
      (sumR_congr' _ _ 256 hR).symm)

private theorem dot8_s_add (f : List FE2 → FE2) (lo hi s t u : List FE2)
    (h : ∀ j < 256, u.getD j 0 = s.getD j 0 + t.getD j 0) :
    dot8 f lo hi u = dot8 f lo hi s + dot8 f lo hi t := by
  unfold dot8
  rw [← sumR_add_fn]
  exact sumR_congr' _ _ 256 fun j hj => by rw [h j hj, mul_add]

private theorem pushSA_split (s : List FE2) : ∀ j < 256, (pushSA s.toArray).toList.getD j 0 =
    s.getD j 0 + (tSA s.toArray).toList.getD j 0 := by
  intro j hj
  rw [getD_toList (pushSA s.toArray) j, getD_toList (tSA s.toArray) j, getD_pushSA, getD_tSA, if_pos hj,
    if_pos hj, getD_toArray, getD_toArray]
  split_ifs
  · rw [← add_assoc, fe2_add_self', zero_add]
  · rw [add_zero]

/-- **A pushed weight at the terminal dot product** is the weight against `pushSA s`. -/
theorem dot8_pushF (f : List FE2 → FE2) (lo hi s : List FE2) (hlo : lo.length = 8) :
    dot8 (pushF f) lo hi s = dot8 f lo hi (pushSA s.toArray).toList := by
  rw [dot8_s_add f lo hi s (tSA s.toArray).toList (pushSA s.toArray).toList (pushSA_split s)]
  exact dot8_pushG f f lo hi s hlo

/-! #### The ring claim: `pushRF` of a weight with the factor `1 + x₂₁` -/

private theorem bits224 : (bitsF 224 8 : List FE2) = [0, 0, 0, 0, 0, 1, 1, 1] := by
  simp [bitsF]

private theorem eqPt224 (a b c d e x y z : FE2) :
    eqPtF [0, 0, 0, 0, 0, 1, 1, 1] [a, b, c, d, e, x, y, z] =
      (1 + a) * (1 + b) * (1 + c) * ((1 + d) * (1 + e) * (x * y * z)) := by
  have h11 : (1 : FE2) + 1 = 0 := fe2_add_self' 1
  simp only [eqPtF, List.zipWith_cons_cons, List.zipWith_nil_left, List.prod_cons, List.prod_nil, h11]
  ring

/-- `cutF f` at an explicit 22-point, for a weight with the factor `1 + x₂₁`. -/
private theorem cut_pt (f : List FE2 → FE2)
    (hf : ∀ (x' : List FE2) (a : FE2), x'.length = 21 → f (x' ++ [a]) = (1 + a) * f (x' ++ [0]))
    (l0 l1 l2 l3 l4 l5 l6 l7 c0 c1 c2 c3 c4 c5 c6 c7 h0 h1 h2 h3 h4 h5 : FE2) :
    cutF f ([l0, l1, l2, l3, l4, l5, l6, l7] ++ [c0, c1, c2, c3, c4, c5, c6, c7] ++ [h0, h1, h2, h3, h4, h5]) =
      f [l0, l1, l2, l3, l4, l5, l6, l7, c0, c1, c2, c3, c4, c5, c6, c7, h0, h1, h2, h3, h4, h5] +
      h2 * h3 * h4 * f [l0, l1, l2, l3, l4, l5, l6, l7, c0, c1, c2, c3, c4, c5, c6, c7, h0, h1, 1, 1, 1, h5] +
      (1 + c5) * (1 + c6) * (1 + c7) * ((1 + h0) * (1 + h1) * (h2 * h3 * h4)) *
        f [l0, l1, l2, l3, l4, l5, l6, l7, c0, c1, c2, c3, c4, 0, 0, 0, 0, 0, 1, 1, 1, h5] := by
  have hc : cutF f ([l0, l1, l2, l3, l4, l5, l6, l7] ++ [c0, c1, c2, c3, c4, c5, c6, c7] ++ [h0, h1, h2, h3, h4, h5]) =
      f [l0, l1, l2, l3, l4, l5, l6, l7, c0, c1, c2, c3, c4, c5, c6, c7, h0, h1, h2, h3, h4, h5] + h5 * f [l0, l1, l2, l3, l4, l5, l6, l7, c0, c1, c2, c3, c4, c5, c6, c7, h0, h1, h2, h3, h4, 1] +
        (1 + h5) * (h2 * h3 * h4 * f [l0, l1, l2, l3, l4, l5, l6, l7, c0, c1, c2, c3, c4, c5, c6, c7, h0, h1, 1, 1, 1, 0] +
          eqPtF [0, 0, 0, 0, 0, 1, 1, 1] [c5, c6, c7, h0, h1, h2, h3, h4] *
            f [l0, l1, l2, l3, l4, l5, l6, l7, c0, c1, c2, c3, c4, 0, 0, 0, 0, 0, 1, 1, 1, 0]) := by
    simp only [cutF, bits224, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero,
      List.set_cons_succ, List.set_cons_zero, List.drop_succ_cons, List.drop_zero, List.take_succ_cons,
      List.take_zero]
  have H1 : f [l0, l1, l2, l3, l4, l5, l6, l7, c0, c1, c2, c3, c4, c5, c6, c7, h0, h1, h2, h3, h4, 1] = (1 + 1) * f [l0, l1, l2, l3, l4, l5, l6, l7, c0, c1, c2, c3, c4, c5, c6, c7, h0, h1, h2, h3, h4, 0] :=
    hf [l0, l1, l2, l3, l4, l5, l6, l7, c0, c1, c2, c3, c4, c5, c6, c7, h0, h1, h2, h3, h4] 1 rfl
  have H2 : f [l0, l1, l2, l3, l4, l5, l6, l7, c0, c1, c2, c3, c4, c5, c6, c7, h0, h1, 1, 1, 1, h5] = (1 + h5) * f [l0, l1, l2, l3, l4, l5, l6, l7, c0, c1, c2, c3, c4, c5, c6, c7, h0, h1, 1, 1, 1, 0] :=
    hf [l0, l1, l2, l3, l4, l5, l6, l7, c0, c1, c2, c3, c4, c5, c6, c7, h0, h1, 1, 1, 1] h5 rfl
  have H3 : f [l0, l1, l2, l3, l4, l5, l6, l7, c0, c1, c2, c3, c4, 0, 0, 0, 0, 0, 1, 1, 1, h5] = (1 + h5) * f [l0, l1, l2, l3, l4, l5, l6, l7, c0, c1, c2, c3, c4, 0, 0, 0, 0, 0, 1, 1, 1, 0] :=
    hf [l0, l1, l2, l3, l4, l5, l6, l7, c0, c1, c2, c3, c4, 0, 0, 0, 0, 0, 1, 1, 1] h5 rfl
  have h11 : (1 : FE2) + 1 = 0 := fe2_add_self' 1
  rw [hc, eqPt224, H1, H2, H3, h11]
  ring

private theorem cut_j (f : List FE2 → FE2)
    (hf : ∀ (x' : List FE2) (a : FE2), x'.length = 21 → f (x' ++ [a]) = (1 + a) * f (x' ++ [0]))
    (l0 l1 l2 l3 l4 l5 l6 l7 h0 h1 h2 h3 h4 h5 T T2 : FE2) (j : ℕ) (hj : j < 256) (hT2 : T2 = if j < 32 then T else 0) :
    cutF f ([l0, l1, l2, l3, l4, l5, l6, l7] ++ cubePtF 8 j ++ [h0, h1, h2, h3, h4, h5]) * T =
      f ([l0, l1, l2, l3, l4, l5, l6, l7] ++ cubePtF 8 j ++ [h0, h1, h2, h3, h4, h5]) * T +
      h2 * h3 * h4 * (f ([l0, l1, l2, l3, l4, l5, l6, l7] ++ cubePtF 8 j ++ [h0, h1, 1, 1, 1, h5]) * T) +
      (1 + h0) * (1 + h1) * (h2 * h3 * h4) * (f ([l0, l1, l2, l3, l4, l5, l6, l7] ++ cubePtF 8 j ++ [0, 0, 1, 1, 1, h5]) * T2) := by
  obtain ⟨-, -, h567⟩ := bits256 j hj
  rw [cube8, cut_pt f hf]
  simp only [List.cons_append, List.nil_append]
  by_cases h32 : j < 32
  · have hb : (j.testBit 5 || j.testBit 6 || j.testBit 7) = false := by
      rw [h567]; exact decide_eq_false (by omega)
    simp only [Bool.or_eq_false_iff] at hb
    obtain ⟨⟨b5, b6⟩, b7⟩ := hb
    have e5 : cb j 5 = 0 := by simp only [cb, b5, Bool.false_eq_true, ↓reduceIte]
    have e6 : cb j 6 = 0 := by simp only [cb, b6, Bool.false_eq_true, ↓reduceIte]
    have e7 : cb j 7 = 0 := by simp only [cb, b7, Bool.false_eq_true, ↓reduceIte]
    rw [hT2, if_pos h32, e5, e6, e7]
    ring
  · have hb : (j.testBit 5 || j.testBit 6 || j.testBit 7) = true := by
      rw [h567]; exact decide_eq_true (by omega)
    have h11 : (1 : FE2) + 1 = 0 := fe2_add_self' 1
    have hz : (1 + cb j 5) * (1 + cb j 6) * (1 + cb j 7) = 0 := by
      simp only [Bool.or_eq_true] at hb
      rcases hb with (h | h) | h <;> simp only [cb, h, ↓reduceIte, h11, zero_mul, mul_zero]
    rw [hT2, if_neg h32, hz]
    ring

private theorem dot8_cutF (f : List FE2 → FE2) (lo hi s : List FE2) (hlo : lo.length = 8) (hhi : hi.length = 6)
    (hf : ∀ (x' : List FE2) (a : FE2), x'.length = 21 → f (x' ++ [a]) = (1 + a) * f (x' ++ [0])) :
    dot8 (cutF f) lo hi (tSA s.toArray).toList =
      dot8 f lo hi (tSA s.toArray).toList +
      m2B (m2B (m2B (hi.getD 2 0) (hi.getD 3 0)) (hi.getD 4 0))
        (dot8 f lo [hi.getD 0 0, hi.getD 1 0, 1, 1, 1, hi.getD 5 0] (tSA s.toArray).toList) +
      m2B (m2B (m2B (1 + hi.getD 0 0) (1 + hi.getD 1 0)) (m2B (m2B (hi.getD 2 0) (hi.getD 3 0)) (hi.getD 4 0)))
        (dot8 f lo [0, 0, 1, 1, 1, hi.getD 5 0] (tS2A s.toArray).toList) := by
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, rfl⟩ := list8 lo hlo
  obtain ⟨h0, h1, h2, h3, h4, h5, rfl⟩ := list6 hi hhi
  show dot8 (cutF f) [l0, l1, l2, l3, l4, l5, l6, l7] [h0, h1, h2, h3, h4, h5] (tSA s.toArray).toList =
      dot8 f [l0, l1, l2, l3, l4, l5, l6, l7] [h0, h1, h2, h3, h4, h5] (tSA s.toArray).toList +
      m2B (m2B (m2B h2 h3) h4) (dot8 f [l0, l1, l2, l3, l4, l5, l6, l7] [h0, h1, 1, 1, 1, h5] (tSA s.toArray).toList) +
      m2B (m2B (m2B (1 + h0) (1 + h1)) (m2B (m2B h2 h3) h4))
        (dot8 f [l0, l1, l2, l3, l4, l5, l6, l7] [0, 0, 1, 1, 1, h5] (tS2A s.toArray).toList)
  simp only [m2B_mul]
  unfold dot8
  rw [← sumR_mul_left, ← sumR_mul_left, ← sumR_add_fn, ← sumR_add_fn]
  refine sumR_congr' _ _ 256 fun j hj => ?_
  refine cut_j f hf l0 l1 l2 l3 l4 l5 l6 l7 h0 h1 h2 h3 h4 h5 _ _ j hj ?_
  rw [getD_toList (tS2A s.toArray) j, getD_toList (tSA s.toArray) j, getD_tS2A, getD_tSA, if_pos hj, if_pos hj]
  by_cases h32 : j < 32
  · rw [if_pos h32]
    have hiff : (j = 30 ∨ j = 31) ↔ 30 ≤ j % 32 := by omega
    simp only [hiff]
  · rw [if_neg h32, if_neg (by omega)]

/-- **A weight with the factor `1 + x₂₁`, pushed and cut (`pushRF`), at the terminal dot product**: the weight
against `pushSA s`, and two terms on the entries with bits `1 … 4` set. -/
theorem dot8_pushRF (f : List FE2 → FE2) (lo hi s : List FE2) (hlo : lo.length = 8) (hhi : hi.length = 6)
    (hf : ∀ (x' : List FE2) (a : FE2), x'.length = 21 → f (x' ++ [a]) = (1 + a) * f (x' ++ [0])) :
    dot8 (pushRF f) lo hi s =
      dot8 f lo hi (pushSA s.toArray).toList +
      m2B (m2B (m2B (hi.getD 2 0) (hi.getD 3 0)) (hi.getD 4 0))
        (dot8 f lo [hi.getD 0 0, hi.getD 1 0, 1, 1, 1, hi.getD 5 0] (tSA s.toArray).toList) +
      m2B (m2B (m2B (1 + hi.getD 0 0) (1 + hi.getD 1 0)) (m2B (m2B (hi.getD 2 0) (hi.getD 3 0)) (hi.getD 4 0)))
        (dot8 f lo [0, 0, 1, 1, 1, hi.getD 5 0] (tS2A s.toArray).toList) := by
  have e1 : dot8 (pushRF f) lo hi s = dot8 f lo hi s + dot8 (cutF f) lo hi (tSA s.toArray).toList :=
    dot8_pushG f (cutF f) lo hi s hlo
  rw [e1, dot8_cutF f lo hi s hlo hhi hf,
    dot8_s_add f lo hi s (tSA s.toArray).toList (pushSA s.toArray).toList (pushSA_split s)]
  ring

private theorem sq_mul' (v : FE2) : FE2.sq v = v * v :=
  FE2.toE2_injective (by rw [FE2.toE2_sq, FE2.fe2_mul_eq])

/-- The ring weight's last coordinate, for a point ending in `0`: the factor `1 + a`. -/
private theorem ringWeightB_last (a : FE2) (x' : List FE2) :
    ∀ (cf q : List FE2) (acc acc' : FE2), q.length = x'.length → acc = (1 + a) * acc' →
      (cf.foldl (fun (acc : FE2 × List FE2) c =>
        (acc.1 + (List.zip acc.2 (x' ++ [a])).foldl
            (fun product (p : FE2 × FE2) => m2B product (1 + p.1 + p.2)) c,
          acc.2.map fun value => FE2.sq value)) (acc, q ++ [0])).1 =
      (1 + a) * (cf.foldl (fun (acc : FE2 × List FE2) c =>
        (acc.1 + (List.zip acc.2 x').foldl
            (fun product (p : FE2 × FE2) => m2B product (1 + p.1 + p.2)) c,
          acc.2.map fun value => FE2.sq value)) (acc', q)).1
  | [], _, _, _, _, hacc => hacc
  | c :: cf, q, acc, acc', hq, hacc => by
    simp only [List.foldl_cons]
    have hm : (q ++ [(0 : FE2)]).map (fun value => FE2.sq value) = q.map (fun value => FE2.sq value) ++ [0] := by
      rw [List.map_append, List.map_cons, List.map_nil, sq_mul', mul_zero]
    rw [hm]
    refine ringWeightB_last a x' cf (q.map fun value => FE2.sq value) _ _ (by rw [List.length_map]; exact hq) ?_
    rw [zip_foldl_eqPtFB, zip_foldl_eqPtFB, eqPtFB_append (q ++ [0]) x' [a] (by simp [hq]),
      List.take_left' hq, List.drop_left' hq, hacc]
    simp only [eqPtFB, m2B_mul]
    ring

private theorem ringWeightB_snoc (q x' cf : List FE2) (a : FE2) (hq : q.length = x'.length) :
    ringWeightB (q ++ [0]) (x' ++ [a]) cf = (1 + a) * ringWeightB q x' cf :=
  ringWeightB_last a x' cf q 0 0 hq (by rw [mul_zero])

/-- The ring claim's weight has the factor `1 + x₂₁` when its point ends in `0`. -/
private theorem ringF_last (pt cf : List FE2) (hpt : pt.length = 22) (h0 : pt.getD 21 1 = 0)
    (x' : List FE2) (a : FE2) (hx : x'.length = 21) :
    m2B (eqEvalF [] ((x' ++ [a]).drop pt.length)) (ringWeightB pt ((x' ++ [a]).take pt.length) cf) =
      (1 + a) * m2B (eqEvalF [] ((x' ++ [0]).drop pt.length)) (ringWeightB pt ((x' ++ [0]).take pt.length) cf) := by
  have hq : pt = pt.take 21 ++ [0] := by
    have h21 : 21 < pt.length := by omega
    conv_lhs => rw [← List.take_append_drop 21 pt]
    rw [List.drop_eq_getElem_cons h21, List.drop_eq_nil_of_le (by omega), ← List.getD_eq_getElem pt 1 h21, h0]
  have hl : ∀ b : FE2, (x' ++ [b]).length = 22 := fun b => by simp [hx]
  have hql : (pt.take 21).length = x'.length := by simp [hpt, hx]
  rw [hpt, List.drop_eq_nil_of_le (le_of_eq (hl a)), List.drop_eq_nil_of_le (le_of_eq (hl 0)),
    List.take_of_length_le (le_of_eq (hl a)), List.take_of_length_le (le_of_eq (hl 0)), hq,
    ringWeightB_snoc _ _ _ a hql, ringWeightB_snoc _ _ _ 0 hql]
  simp only [eqEvalF, List.zipWith_nil_left, List.foldl_nil, m2B_mul]
  ring

/-- `mleFold8 y (spreadT c)`: the four coordinates of bits `1 … 4` as a product, a fold of sixteen entries. -/
def mleFoldT (y : List FE2) (c : Array FE2) : FE2 :=
  m2B (m2B (m2B (y.getD 1 0) (y.getD 2 0)) (m2B (y.getD 3 0) (y.getD 4 0)))
    (mleFold4 (y.getD 0 0) (y.getD 5 0) (y.getD 6 0) (y.getD 7 0) 0 c)

theorem mleFoldT_eq (y : List FE2) (hy : y.length = 8) (c : Array FE2) :
    mleFoldT y c = mleFold8 y (spreadT c) := by
  obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7, rfl⟩ := list8 y hy
  simp only [mleFold8, mleFoldT, mleFold4, mleStep, getD_spreadT, m2B_mul, List.getD_cons_succ,
    List.getD_cons_zero, Nat.reduceAdd, Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.reduceLT,
    Nat.reduceLeDiff, ↓reduceIte]
  ring

/-- `pcDot8` on a spread compact array. -/
def pcDot8T (p lo hi : List FE2) (c : Array FE2) : FE2 :=
  m2B (m2B (eqPtFB (p.take 8) lo) (eqPtFB (p.drop 16) hi)) (mleFoldT ((p.drop 8).take 8) c)

theorem pcDot8T_eq (p lo hi : List FE2) (c : Array FE2) (hp : p.length = 22) :
    pcDot8T p lo hi c = pcDot8 p lo hi (spreadT c) := by
  unfold pcDot8T pcDot8
  rw [mleFoldT_eq _ (by simp [hp])]

/-- `ringWeightDot8` on a spread compact array. -/
def ringWeightDot8T (r cf lo hi : List FE2) (c : Array FE2) : FE2 :=
  (cf.foldl (fun (acc : FE2 × List FE2) cc =>
    (acc.1 + m2B cc (pcDot8T acc.2 lo hi c), acc.2.map FE2.sq)) (0, r)).1

private theorem ringWeightDot8T_go (lo hi : List FE2) (c : Array FE2) :
    ∀ (cf : List FE2) (acc : FE2) (r : List FE2), r.length = 22 →
      (cf.foldl (fun (acc : FE2 × List FE2) cc =>
        (acc.1 + m2B cc (pcDot8T acc.2 lo hi c), acc.2.map FE2.sq)) (acc, r)).1 =
      (cf.foldl (fun (acc : FE2 × List FE2) cc =>
        (acc.1 + m2B cc (pcDot8 acc.2 lo hi (spreadT c)), acc.2.map FE2.sq)) (acc, r)).1
  | [], acc, r, _ => show (acc, r).1 = (acc, r).1 from rfl
  | cc :: cf, acc, r, hr => by
    simp only [List.foldl_cons]
    rw [pcDot8T_eq r lo hi c hr]
    exact ringWeightDot8T_go lo hi c cf _ _ (by simp [hr])

theorem ringWeightDot8T_eq (r cf lo hi : List FE2) (c : Array FE2) (hr : r.length = 22) :
    ringWeightDot8T r cf lo hi c = ringWeightDot8 r cf lo hi (spreadT c) :=
  ringWeightDot8T_go lo hi c cf 0 r hr

/-- One step of the three ring passes of `ringDot8D` on a shared Frobenius power `r` of the slice point: the eq
product of `r`'s first eight coordinates with `lo` and the squaring of `r` are computed once for the three. -/
@[inline] def ring3Step (lo hi hi2 hi3 : List FE2) (sPA tC tC2 : Array FE2)
    (acc : FE2 × FE2 × FE2 × List FE2) (cc : FE2) : FE2 × FE2 × FE2 × List FE2 :=
  let r := acc.2.2.2
  let a := eqPtFB (r.take 8) lo
  let hiP := r.drop 16
  let mid := (r.drop 8).take 8
  (acc.1 + m2B cc (m2B (m2B a (eqPtFB hiP hi)) (mleFold8 mid sPA)),
    acc.2.1 + m2B cc (m2B (m2B a (eqPtFB hiP hi2)) (mleFoldT mid tC)),
    acc.2.2.1 + m2B cc (m2B (m2B a (eqPtFB hiP hi3)) (mleFoldT mid tC2)),
    r.map FE2.sq)

/-- The ring kernel on `sPA` at `hi` and the two sparse ring passes on `tC` at `hi2` and on `tC2` at `hi3`, in one
pass over the ring coefficients. -/
def ringWeightDot8x3 (r cf lo hi hi2 hi3 : List FE2) (sPA tC tC2 : Array FE2) : FE2 × FE2 × FE2 :=
  let res := cf.foldl (ring3Step lo hi hi2 hi3 sPA tC tC2) (0, 0, 0, r)
  (res.1, res.2.1, res.2.2.1)

private theorem ring3_go (lo hi hi2 hi3 : List FE2) (sPA tC tC2 : Array FE2) :
    ∀ (cf : List FE2) (a1 a2 a3 : FE2) (r : List FE2),
      (cf.foldl (ring3Step lo hi hi2 hi3 sPA tC tC2) (a1, a2, a3, r)).1 =
        (cf.foldl (fun (acc : FE2 × List FE2) c =>
          (acc.1 + m2B c (pcDot8 acc.2 lo hi sPA), acc.2.map FE2.sq)) (a1, r)).1 ∧
      (cf.foldl (ring3Step lo hi hi2 hi3 sPA tC tC2) (a1, a2, a3, r)).2.1 =
        (cf.foldl (fun (acc : FE2 × List FE2) cc =>
          (acc.1 + m2B cc (pcDot8T acc.2 lo hi2 tC), acc.2.map FE2.sq)) (a2, r)).1 ∧
      (cf.foldl (ring3Step lo hi hi2 hi3 sPA tC tC2) (a1, a2, a3, r)).2.2.1 =
        (cf.foldl (fun (acc : FE2 × List FE2) cc =>
          (acc.1 + m2B cc (pcDot8T acc.2 lo hi3 tC2), acc.2.map FE2.sq)) (a3, r)).1
  | [], a1, a2, a3, r => by
    simp only [List.foldl_nil]
    exact ⟨trivial, trivial, trivial⟩
  | cc :: cf, a1, a2, a3, r => by
    simp only [List.foldl_cons]
    exact ring3_go lo hi hi2 hi3 sPA tC tC2 cf (a1 + m2B cc (pcDot8 r lo hi sPA))
      (a2 + m2B cc (pcDot8T r lo hi2 tC)) (a3 + m2B cc (pcDot8T r lo hi3 tC2)) (r.map FE2.sq)

theorem ringWeightDot8x3_eq (r cf lo hi hi2 hi3 : List FE2) (sPA tC tC2 : Array FE2) :
    ringWeightDot8x3 r cf lo hi hi2 hi3 sPA tC tC2 =
      (ringWeightDot8 r cf lo hi sPA, ringWeightDot8T r cf lo hi2 tC, ringWeightDot8T r cf lo hi3 tC2) := by
  obtain ⟨h1, h2, h3⟩ := ring3_go lo hi hi2 hi3 sPA tC tC2 cf 0 0 0 r
  exact Prod.ext h1 (Prod.ext h2 h3)

/-- **A pushed ring weight at the terminal dot product** (the sponge's part of the Frobenius switch's claim): for a
point of 22 coordinates ending in `0` (the deployed one: 21 coordinates and the selector bit `0`), the ring kernel on
`pushSA s` and two passes over the sixteen (two) entries with bits `1 … 4` set (`tCA`, `tC2A`), the three in one
pass over the ring coefficients (`ringWeightDot8x3`). -/
def ringDot8D (pt cf lo hi s : List FE2) (sPA tC tC2 : Array FE2) : FE2 :=
  if pt.length = 22 ∧ pt.getD 21 1 = 0 then
    let h0 := hi.getD 0 0
    let h1 := hi.getD 1 0
    let h5 := hi.getD 5 0
    let k := m2B (m2B (hi.getD 2 0) (hi.getD 3 0)) (hi.getD 4 0)
    let w := ringWeightDot8x3 pt cf lo hi [h0, h1, 1, 1, 1, h5] [0, 0, 1, 1, 1, h5] sPA tC tC2
    w.1 + m2B k w.2.1 + m2B (m2B (m2B (1 + h0) (1 + h1)) k) w.2.2
  else dot8 (pushRF fun x => m2B (eqEvalF [] (x.drop pt.length)) (ringWeightB pt (x.take pt.length) cf)) lo hi s

/-- **`ringDot8D` for an arbitrary coefficient list**: the pushed and cut ring weight of a point (22 coordinates
ending in `0`, else the fallback) against the final polynomial. -/
theorem ringDot8D_eqG (pt cf lo hi s : List FE2) (hlo : lo.length = 8) (hhi : hi.length = 6) :
    ringDot8D pt cf lo hi s (pushSA s.toArray) (tCA s.toArray) (tC2A s.toArray) =
      dot8 (pushRF (ringWF pt cf)) lo hi s := by
  unfold ringDot8D
  split_ifs with hp
  · have hf : ∀ (x' : List FE2) (a : FE2), x'.length = 21 →
        ringWF pt cf (x' ++ [a]) = (1 + a) * ringWF pt cf (x' ++ [0]) :=
      fun x' a hx => ringF_last pt cf hp.1 hp.2 x' a hx
    have hr : ∀ (hi' : List FE2) (a : Array FE2), hi'.length = 6 →
        ringWeightDot8 pt cf lo hi' a = dot8 (ringWF pt cf) lo hi' a.toList := by
      intro hi' a hh
      have h := ringDot8_eqG pt cf lo hi' a.toList hlo hh
      rw [toArr_toList a] at h
      unfold ringDot8 at h
      rw [if_pos hp.1] at h
      exact h
    have e := dot8_pushRF (ringWF pt cf) lo hi s hlo hhi hf
    rw [← hr hi (pushSA s.toArray) hhi,
      ← hr [hi.getD 0 0, hi.getD 1 0, 1, 1, 1, hi.getD 5 0] (tSA s.toArray) rfl,
      ← hr [0, 0, 1, 1, 1, hi.getD 5 0] (tS2A s.toArray) rfl] at e
    dsimp only
    simp only [ringWeightDot8x3_eq]
    rw [ringWeightDot8T_eq _ _ _ _ _ hp.1, ringWeightDot8T_eq _ _ _ _ _ hp.1]
    exact e.symm
  · rfl

theorem ringWF_eq : ringWF = ringWFn := by
  funext pt cf x
  simp only [ringWF, ringWFn, ringWeightB_eq, m2B_mul]

/-- **The Frobenius switch's claim at the terminal dot product** (`rf6`): the sponge's ring kernel on the pushed
final polynomial (with `pushR`'s two sparse passes) under the coefficients `cf_k·υ_k`, plus the planes' ring kernel
under `cf_k·μ^(2^k)·ϑ_k`: the two 64-conjugate passes of the old ring switch, with other coefficient lists. -/
theorem frobDot8_eq (sp w : BitClaimF) (μ : FE2) (rl : List (FE2 × FE2)) (lo hi s : List FE2)
    (hlo : lo.length = 8) (hhi : hi.length = 6) :
    ringDot8D sp.pt (frobCoefsB sp.om w.om μ rl).1 lo hi s (pushSA s.toArray) (tCA s.toArray) (tC2A s.toArray) +
        ringDot8 w.pt (frobCoefsB sp.om w.om μ rl).2 lo hi s s.toArray =
      dot8 (frobClaimBFB sp w μ rl).f lo hi s := by
  rw [ringDot8D_eqG _ _ lo hi s hlo hhi, ringDot8_eqG _ _ lo hi s hlo hhi, ringWF_eq, ← dot8_add]
  rfl

/-! ### `noslot`: the slot bundle at the terminal dot product -/

private theorem bitsF_drop' : ∀ (a b m : ℕ), ((bitsF m (a + b) : List FE2).drop a) = bitsF (m / 2 ^ a) b
  | 0, b, m => by simp
  | a + 1, b, m => by
    rw [Nat.succ_add, bitsF, List.drop_succ_cons, bitsF_drop' a b (m / 2),
      Nat.div_div_eq_div_mul, pow_succ, mul_comm]

private theorem bitsF_take' : ∀ (a b m : ℕ), ((bitsF m (a + b) : List FE2).take a) = bitsF m a
  | 0, b, m => by simp [bitsF]
  | a + 1, b, m => by
    rw [Nat.succ_add, bitsF, List.take_succ_cons, bitsF_take' a b (m / 2), bitsF]

private theorem eqKernelAFB_getD_lt' (p : List FE2) (i : ℕ) (hi : i < 2 ^ p.length) :
    (eqKernelAFB p).getD i 0 = eqAtF p i := by
  rw [eqKernelAFB_eq, eqKernelAF_getD]; simp only [hi, ↓reduceIte]

/-- Squaring in the quadratic extension uses two base-field squares and a shift and reduction by x. -/
@[inline] def squareF (a : FE2) : FE2 :=
  let t := FK.sq a.im
  ⟨FK.sq a.re + t, ⟨KT.mulXw t.val⟩⟩

theorem squareF_eq (a : FE2) : squareF a = FE2.sq a := by
  have hx (t : FK) : (⟨KT.mulXw t.val⟩ : FK) = FK.x * t :=
    KT.kt_FK_eq ((KT.mulXw_eq t.val).trans (FK.Q_mul FK.x t).symm)
  simp only [squareF, FE2.sq, hx]

/-- `φ^k` by bit-spread squarings. -/
def frobB : ℕ → FE2 → FE2
  | 0, x => x
  | k + 1, x => frobB k (squareF x)

theorem frobB_eq : ∀ (k : ℕ) (x : FE2), frobB k x = FrobK.frobFE2 k x
  | 0, _ => rfl
  | k + 1, x => by rw [frobB, FrobK.frobFE2, frobB_eq k, squareF_eq]

/-- `x, φ(x), …, φ^(n−1)(x)` by bit-spread squarings. -/
def powsB : ℕ → FE2 → List FE2
  | 0, _ => []
  | n + 1, x => x :: powsB n (squareF x)

theorem powsB_eq : ∀ (n : ℕ) (x : FE2), powsB n x = FrobK.frobPowsF n x
  | 0, _ => rfl
  | n + 1, x => by rw [powsB, FrobK.frobPowsF, powsB_eq n, squareF_eq]

/-- A five-coordinate fold of 32 entries at `off` (`mleFoldA y 5`, unrolled on `mleFold4`). -/
def fold5 (y : List FE2) (off : ℕ) (sA : Array FE2) : FE2 :=
  mleStep (y.getD 4 0) (mleFold4 (y.getD 0 0) (y.getD 1 0) (y.getD 2 0) (y.getD 3 0) off sA)
    (mleFold4 (y.getD 0 0) (y.getD 1 0) (y.getD 2 0) (y.getD 3 0) (off + 16) sA)

theorem fold5_eq (y : List FE2) (off : ℕ) (sA : Array FE2) : fold5 y off sA = mleFoldA y 5 off sA := by
  unfold fold5
  rw [mleFold4_eq, mleFold4_eq]
  simp only [mleFoldA, mleStep, fe2_sub_eq_add', show (1 <<< 4 : ℕ) = 16 from rfl]

/-- `ψ^k(τ_z)` at `64·k + z` (`k, z < 64`): `φ^(64 − k)(τ_z)` in `K`, a closed term (computed once, at start-up). -/
def psiTauTab : Array FE2 :=
  Array.ofFn (n := 4096) fun i => FrobK.frobFE2 (64 - i.1 / 64) (FrobK.tau64FE2 (i.1 % 64))

/-- `U_{l,k} = φ^k(Σ_z ψ^k(τ_z)·w_{64l+z}) = υ_k(w_l)`: 64 products by a `K` word, one reduction, `k` squarings. -/
def laneUps (w : Array FE2) (l k : ℕ) : FE2 :=
  frobB k (sumU (fun z => mKU (psiTauTab.getD (64 * k + z) 0).re.val (w.getD (64 * l + z) 0)) 0 64)

/-- `U_{l,k} = υ_k(w_l)`: the 25 lanes' conjugate coefficients (`υ_k` of lane `l`'s 64 weights). -/
def slotLaneTab (w : Array FE2) : Array (Array FE2) :=
  (List.range 25).toArray.map fun l => (List.range 64).toArray.map fun k => laneUps w l k

/-- The conjugates `φ^k(v)`, `k < 64`, of each entry. -/
def conjTab (vs : List FE2) : Array (Array FE2) := vs.toArray.map fun v => (powsB 64 v).toArray

/-- `hiTab[o / 8]·B[o mod 8]` for the 150 sub-slots. -/
def slotHB (hiTab B : Array FE2) : Array FE2 :=
  Array.ofFn (n := 150) fun o => m2B (hiTab.getD (o.1 / 8) 0) (B.getD (o.1 % 8) 0)

/-- `Σ_m φ^k(eq(r_seg, m))·Σ_l U_{l,k}·HB[25m + l]` (unreduced over the lanes). -/
def slotGk (U cE : Array (Array FE2)) (HB : Array FE2) (k : ℕ) : FE2 :=
  sumRangeFE2 6 fun m => m2B ((cE.getD m #[]).getD k 0)
    (sumU (fun l => m2U ((U.getD l #[]).getD k 0) (HB.getD (25 * m + l) 0)) 0 25)

/-- Conjugate `k`'s term: `cf_k·eq(φ^k(a)[0:8], lo)·G_k`, the five middle coordinates folded into `B`. -/
def slotTermK (U cA cE : Array (Array FE2)) (cf lo : List FE2) (hiTab sPA : Array FE2) (k : ℕ) : FE2 :=
  let Pk := (List.range 13).map fun i => (cA.getD i #[]).getD k 0
  let B := Array.ofFn (n := 8) fun c => fold5 (Pk.drop 8) (32 * c.1) sPA
  m2B (m2B (cf.getD k 0) (eqPtFB (Pk.take 8) lo)) (slotGk U cE (slotHB hiTab B) k)

/-- **The slot bundle's weight under `cf`, pushed, at the terminal dot product** (`noslot`; `hiTab = eq(hi, ·)`,
`sPA = pushSA s`). -/
def slotDot8 (sp : SlotClaimF) (cf lo : List FE2) (hiTab sPA : Array FE2) : FE2 :=
  let U := slotLaneTab sp.w
  let cA := conjTab (padAF sp.a)
  let cE := conjTab ((List.range 6).map fun m => segmentWeightF sp.rs m)
  sumRangeFE2 64 (slotTermK U cA cE cf lo hiTab sPA)

private theorem frobPowsF_getD' (n : ℕ) (x : FE2) {k : ℕ} (hk : k < n) : (FrobK.frobPowsF n x).getD k 0 = FrobK.frobFE2 k x :=
  FE2.toE2_injective (by rw [toE2_frobPowsF_getD n x k hk, FrobK.toE2_frobFE2])

private theorem conjTab_getD (vs : List FE2) {i k : ℕ} (hi : i < vs.length) (hk : k < 64) :
    ((conjTab vs).getD i #[]).getD k 0 = FrobK.frobFE2 k (vs.getD i 0) := by
  have e : (conjTab vs).getD i #[] = (FrobK.frobPowsF 64 (vs.getD i 0)).toArray := by
    unfold conjTab
    simp [Array.getD_eq_getD_getElem?, hi, List.getD_eq_getElem?_getD, powsB_eq]
  rw [e, getD_toArray, frobPowsF_getD' 64 _ hk]

private theorem frobFE2_im : ∀ (n : ℕ) (a : FE2), a.im = 0 → (FrobK.frobFE2 n a).im = 0
  | 0, _, h => h
  | n + 1, a, h => frobFE2_im n (FE2.sq a) (by
      show FK.x * FK.sq a.im = 0
      rw [h, FK.sq_eq_mul, zero_mul, mul_zero])

private theorem psiTauTab_getD {k z : ℕ} (hk : k < 64) (hz : z < 64) :
    psiTauTab.getD (64 * k + z) 0 = FrobK.frobFE2 (64 - k) (FrobK.tau64FE2 z) := by
  unfold psiTauTab
  rw [getD_ofFn 4096 _ 0 _ (by omega)]
  dsimp only
  rw [show (64 * k + z) / 64 = k by omega, show (64 * k + z) % 64 = z by omega]

private theorem psiTau_word {k z : ℕ} (hk : k < 64) (hz : z < 64) :
    (⟨⟨(psiTauTab.getD (64 * k + z) 0).re.val⟩, ⟨0⟩⟩ : FE2) = psiTauTab.getD (64 * k + z) 0 := by
  have him : (psiTauTab.getD (64 * k + z) 0).im = 0 := by
    rw [psiTauTab_getD hk hz]
    exact frobFE2_im _ _ rfl
  cases e : psiTauTab.getD (64 * k + z) 0 with
  | mk re im =>
    rw [e] at him
    simp only at him
    subst him
    rfl

/-- **`U_{l,k}` is `υ_k` of lane `l`'s weights.** -/
private theorem laneUps_eq (w : Array FE2) (l : ℕ) {k : ℕ} (hk : k < 64) :
    laneUps w l k = (FrobK.upsF ((List.range 64).map fun z => w.getD (64 * l + z) 0)).getD k 0 := by
  apply FE2.toE2_injective
  rw [toE2_upsF_getD _ k hk, laneUps, frobB_eq, FrobK.toE2_frobFE2]
  simp only [sumU_eq, Nat.sub_zero, ← List.range_eq_range', fin_mKU]
  rw [← sumF_eq_sum, sumF_map_range, ← coe_tE, map_sum, coe_tE, FrobK.frobE2_sum]
  unfold FrobK.ups FrobK.upsT
  refine Finset.sum_congr rfl fun z hz => ?_
  have hz' := Finset.mem_range.1 hz
  rw [psiTau_word hk hz', toE2_mul', FrobK.frobE2_mul, psiTauTab_getD hk hz', FrobK.toE2_frobFE2,
    FrobK.toE2_tau64FE2, FrobK.frobE2_frobE2, show 64 - k + k = 64 by omega]
  have h64 : FrobK.frobE2 64 (FrobK.tau64E2 z) = FrobK.tau64E2 z := FrobK.frobE2_64_ofK2 _
  rw [h64]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hz', Option.map_some,
    Option.getD_some]

private theorem slotLaneTab_getD (w : Array FE2) {l k : ℕ} (hl : l < 25) (hk : k < 64) :
    ((slotLaneTab w).getD l #[]).getD k 0 = (FrobK.upsF ((List.range 64).map fun z => w.getD (64 * l + z) 0)).getD k 0 := by
  have e : ((slotLaneTab w).getD l #[]).getD k 0 = laneUps w l k := by
    unfold slotLaneTab
    simp [Array.getD_eq_getD_getElem?, hl, hk]
  rw [e, laneUps_eq w l hk]

/-- **`υ_k(o)` factors**: `υ_k(25m + l) = φ^k(eq(r_seg, m))·U_{l,k}`. -/
private theorem slotUpsF_fac (sp : SlotClaimF) {m l k : ℕ} (hm : m < 6) (hl : l < 25) (hk : k < 64) :
    slotUpsF sp (25 * m + l) k =
      FrobK.frobFE2 k (segmentWeightF sp.rs m) * (FrobK.upsF ((List.range 64).map fun z => sp.w.getD (64 * l + z) 0)).getD k 0 := by
  apply FE2.toE2_injective
  rw [toE2_slotUpsF sp _ hk, toE2_mul', FrobK.toE2_frobFE2, toE2_upsF_getD _ k hk, FrobK.slotUps]
  unfold FrobK.ups FrobK.upsT
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hz' := Finset.mem_range.1 hz
  have ho : 25 * m + l < 150 := by omega
  simp only [SlotClaim.om, SlotClaimF.dec, if_pos (And.intro ho hz'), show (25 * m + l) / 25 = m by omega,
    show (25 * m + l) % 25 = l by omega, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hz',
    Option.map_some, Option.getD_some, segmentWeightF_dec, toE2_arr_getD, FrobK.frobE2_mul]
  ring

private theorem mleFoldA_congrY : ∀ (k off : ℕ) (Y Y' : List FE2) (sA : Array FE2),
    (∀ i < k, Y.getD i 0 = Y'.getD i 0) → mleFoldA Y k off sA = mleFoldA Y' k off sA
  | 0, _, _, _, _, _ => rfl
  | k + 1, off, Y, Y', sA, h => by
    simp only [mleFoldA]
    rw [mleFoldA_congrY k off Y Y' sA (fun i hi => h i (by omega)),
      mleFoldA_congrY k (off + (1 <<< k)) Y Y' sA (fun i hi => h i (by omega)), h k (by omega)]

private theorem mleFoldA_bool (Y : List FE2) (k off : ℕ) (sA : Array FE2) (c : Prop) [Decidable c]
    (h : Y.getD k 0 = if c then 1 else 0) :
    mleFoldA Y (k + 1) off sA = mleFoldA Y k (off + if c then 2 ^ k else 0) sA := by
  simp only [mleFoldA, h, Nat.one_shiftLeft]
  split_ifs
  · rw [m2B_mul, one_mul]; ring
  · rw [m2B_mul, zero_mul, add_zero, add_zero]

/-- **A fold whose last three coordinates are bits picks a sub-array.** -/
private theorem mleFold8_bits (y : List FE2) (hy : y.length = 5) (o : ℕ) (sA : Array FE2) :
    mleFold8 (y ++ bitsF o 3) sA = mleFoldA y 5 (32 * (o % 8)) sA := by
  have hb : ∀ j, j < 3 → (y ++ (bitsF o 3 : List FE2)).getD (5 + j) 0 = if o / 2 ^ j % 2 = 1 then 1 else 0 := by
    intro j hj
    rw [List.getD_append_right _ _ _ _ (by omega), hy, show 5 + j - 5 = j by omega]
    interval_cases j <;> simp [bitsF, Nat.div_div_eq_div_mul]
  rw [mleFold8_eq, mleFoldA_bool _ 7 0 sA _ (hb 2 (by norm_num)), mleFoldA_bool _ 6 _ sA _ (hb 1 (by norm_num)),
    mleFoldA_bool _ 5 _ sA _ (hb 0 (by norm_num))]
  have hoff : (0 + (if o / 2 ^ 2 % 2 = 1 then 2 ^ 7 else 0) + (if o / 2 ^ 1 % 2 = 1 then 2 ^ 6 else 0) +
      (if o / 2 ^ 0 % 2 = 1 then 2 ^ 5 else 0)) = 32 * (o % 8) := by
    split_ifs <;> omega
  rw [hoff]
  exact mleFoldA_congrY 5 _ _ _ sA fun i hi => by rw [List.getD_append _ _ _ _ (by omega)]

private theorem eqPtFB_bitsF_hi (t : ℕ) (hi : List FE2) (hhi : hi.length = 6) :
    eqPtFB (bitsF t 6) hi = eqAtF hi t := by
  rw [eqAtF_eq_eqPtFB_bitsF' hi t, hhi]

/-- **A conjugate point weight at the terminal dot product**: `eq(φ^k(a)[0:8], lo)·eq(hi, o / 8)·B(o mod 8)`. -/
private theorem pcDot8_slot (P : List FE2) (hP : P.length = 13) (o : ℕ) (lo hi : List FE2) (hhi : hi.length = 6)
    (sA : Array FE2) :
    pcDot8 (P ++ bitsF o 9) lo hi sA =
      eqPtFB (P.take 8) lo * eqAtF hi (o / 8) * mleFoldA (P.drop 8) 5 (32 * (o % 8)) sA := by
  unfold pcDot8
  have h1 : (P ++ bitsF o 9).take 8 = P.take 8 := List.take_append_of_le_length (by omega)
  have h2 : (P ++ (bitsF o 9 : List FE2)).drop 16 = bitsF (o / 8) 6 := by
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hP,
      show (16 - 13 : ℕ) = 3 from rfl, show (9 : ℕ) = 3 + 6 from rfl, bitsF_drop' 3 6 o]
    rfl
  have h3 : ((P ++ (bitsF o 9 : List FE2)).drop 8).take 8 = P.drop 8 ++ bitsF o 3 := by
    rw [List.drop_append_of_le_length (by omega), List.take_append, List.length_drop, hP,
      List.take_of_length_le (by simp [hP]),
      show (8 - (13 - 8) : ℕ) = 3 from rfl, show (9 : ℕ) = 3 + 6 from rfl, bitsF_take' 3 6 o]
  rw [h1, h2, h3, mleFold8_bits _ (by simp [hP]) o sA, eqPtFB_bitsF_hi _ hi hhi, m2B_mul, m2B_mul]

/-- A sum of weights at the terminal dot product. -/
theorem dot8_finsum (n : ℕ) (F : ℕ → List FE2 → FE2) (lo hi s : List FE2) :
    dot8 (fun x => ∑ i ∈ Finset.range n, F i x) lo hi s = ∑ i ∈ Finset.range n, dot8 (F i) lo hi s := by
  simp only [dot8, sumR_eq_sum', Finset.sum_mul]
  rw [Finset.sum_comm]

private theorem dot8_mul_left' (c : FE2) (f : List FE2 → FE2) (lo hi s : List FE2) :
    dot8 (fun x => c * f x) lo hi s = c * dot8 f lo hi s := dot8_mul_left c f lo hi s

/-- **The slot bundle's weight at the terminal dot product, conjugate by conjugate.** -/
private theorem dot8_slotWFn (sp : SlotClaimF) (cf lo hi s : List FE2) (hlo : lo.length = 8) (hhi : hi.length = 6) :
    dot8 (slotWFn sp cf) lo hi s =
      ∑ k ∈ Finset.range 64, cf.getD k 0 * ∑ o ∈ Finset.range 150, slotUpsF sp o k *
        (eqPtFB (((padAF sp.a).map (FrobK.frobFE2 k)).take 8) lo * eqAtF hi (o / 8) *
          mleFoldA (((padAF sp.a).map (FrobK.frobFE2 k)).drop 8) 5 (32 * (o % 8)) s.toArray) := by
  have hP : ∀ k, ((padAF sp.a).map (FrobK.frobFE2 k)).length = 13 := fun k => by simp [padAF]
  unfold slotWFn
  rw [dot8_finsum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [dot8_mul_left', dot8_finsum]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun o _ => ?_)
  rw [dot8_mul_left']
  refine congrArg (slotUpsF sp o k * ·) ?_
  have hp : ((padAF sp.a).map (FrobK.frobFE2 k) ++ bitsF o 9 : List FE2).length = 22 := by simp [hP k]
  rw [← pcDot8_slot _ (hP k) o lo hi hhi, pcDot8_eq _ lo hi s hp hlo hhi]
  exact dot8_congr fun j _ => (eqPtFB_eq _ _).symm

/-- The slot bundle's weight has the factor `1 + x₂₁`. -/
private theorem slotWFn_last (sp : SlotClaimF) (cf : List FE2) (x' : List FE2) (a : FE2) (hx : x'.length = 21) :
    slotWFn sp cf (x' ++ [a]) = (1 + a) * slotWFn sp cf (x' ++ [0]) := by
  unfold slotWFn
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun o ho => ?_
  have ho' := Finset.mem_range.1 ho
  have hL : ((padAF sp.a).map (FrobK.frobFE2 k) ++ bitsF o 9 : List FE2) =
      ((padAF sp.a).map (FrobK.frobFE2 k) ++ bitsF o 8) ++ [0] := by
    rw [List.append_assoc]
    congr 1
    rw [show (9 : ℕ) = 8 + 1 from rfl, ← List.take_append_drop 8 (bitsF o (8 + 1) : List FE2), bitsF_take' 8 1 o,
      bitsF_drop' 8 1 o, show o / 2 ^ 8 = 0 by omega]
    rfl
  have hl : ((padAF sp.a).map (FrobK.frobFE2 k) ++ bitsF o 8 : List FE2).length = x'.length := by
    simp [padAF, hx]
  have he : ∀ b : FE2, eqPtF (((padAF sp.a).map (FrobK.frobFE2 k) ++ bitsF o 8) ++ [0]) (x' ++ [b]) =
      eqPtF ((padAF sp.a).map (FrobK.frobFE2 k) ++ bitsF o 8) x' * (1 + b) := by
    intro b
    rw [← eqPtFB_eq, eqPtFB_append _ _ _ (by simp [padAF, hx]), ← hl, List.take_left' rfl, List.drop_left' rfl,
      eqPtFB_eq]
    simp only [eqPtFB, m2B_mul, add_zero, mul_one]
  rw [hL, he a, he 0, add_zero, mul_one]
  ring

/-- **`noslot`: the switch's claim at the terminal dot product**: the slot bundle's kernel on the pushed final
polynomial (`pushRF`'s two sparse passes vanish: the slot weights live below sub-slot 150) plus the planes' ring
kernel. -/
theorem slotFrobDot8_eq (sp : SlotClaimF) (w : BitClaimF) (μ : FE2) (rl : List (FE2 × FE2)) (lo hi s : List FE2)
    (hlo : lo.length = 8) (hhi : hi.length = 6) :
    slotDot8 sp (cfListB (rl.map Prod.snd)) lo (eqKernelAFB hi) (pushSA s.toArray) +
        ringDot8 w.pt (List.zipWith m2B (List.zipWith m2B (cfListB (rl.map Prod.snd)) (FrobK.frobPowsF 64 μ)) (upsFB w.om))
          lo hi s s.toArray =
      dot8 (frobClaimSF sp w μ rl).f lo hi s := by
  have hcf : cfListB (rl.map Prod.snd) = FrobK.cfListF (rl.map Prod.snd) := cfListB_eq _
  have hW : List.zipWith m2B (List.zipWith m2B (cfListB (rl.map Prod.snd)) (FrobK.frobPowsF 64 μ)) (upsFB w.om) =
      planeCoefsF w.om μ (FrobK.cfListF (rl.map Prod.snd)) := by
    rw [planeCoefsF, hcf, upsFB_eq, zipWith_m2B]
  rw [hW, ringDot8_eqG _ _ lo hi s hlo hhi, ringWF_eq]
  show _ = dot8 (fun x => pushRF (slotWFn sp (FrobK.cfListF (rl.map Prod.snd))) x +
    ringWFn w.pt (planeCoefsF w.om μ (FrobK.cfListF (rl.map Prod.snd))) x) lo hi s
  rw [dot8_add]
  refine congrArg (· + _) ?_
  rw [dot8_pushRF _ lo hi s hlo hhi (fun x' a hx => slotWFn_last sp _ x' a hx)]
  -- the two sparse passes: `eq(hi', o / 8) = 0` for `o < 150` when `hi'` has ones at coordinates 2, 3, 4
  have hz : ∀ (h0 h1 h5 : FE2) (t : ℕ), t < 25 → E2V.eqAtF [h0, h1, 1, 1, 1, h5] t = 0 := by
    intro h0 h1 h5 t ht
    interval_cases t <;> simp [E2V.eqAtF, fe2_add_self']
  have hv : ∀ (h0 h1 h5 : FE2) (u : List FE2),
      dot8 (slotWFn sp (FrobK.cfListF (rl.map Prod.snd))) lo [h0, h1, 1, 1, 1, h5] u = 0 := by
    intro h0 h1 h5 u
    rw [dot8_slotWFn _ _ _ _ _ hlo rfl]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Finset.sum_eq_zero fun o ho => by
      rw [hz h0 h1 h5 (o / 8) (by have := Finset.mem_range.1 ho; omega)]; ring, mul_zero]
  rw [hv, hv]
  simp only [m2B_mul, mul_zero, add_zero]
  -- the main pass, factored
  rw [dot8_slotWFn _ _ _ _ _ hlo hhi, toArr_toList, ← hcf]
  unfold slotDot8
  dsimp only
  rw [sumRangeFE2_eq]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.1 hk
  have hPk : ((List.range 13).map fun i => ((conjTab (padAF sp.a)).getD i #[]).getD k 0) =
      (padAF sp.a).map (FrobK.frobFE2 k) := by
    have hpl : (padAF sp.a).length = 13 := by simp [padAF]
    apply List.ext_getElem (by simp [hpl])
    intro i h1 h2
    have hi13 : i < 13 := by simpa using h1
    simp only [List.getElem_map, List.getElem_range]
    rw [conjTab_getD _ (by rw [hpl]; exact hi13) hk', List.getD_eq_getElem _ _ (by rw [hpl]; exact hi13)]
  unfold slotTermK
  dsimp only
  simp only [fold5_eq]
  rw [hPk, m2B_mul, m2B_mul, mul_assoc]
  simp only [toArr_toList]
  refine congrArg ((cfListB (rl.map Prod.snd)).getD k 0 * ·) ?_
  have hHB : ∀ o, o < 150 → (slotHB (eqKernelAFB hi) (Array.ofFn (n := 8) fun c =>
      mleFoldA (((padAF sp.a).map (FrobK.frobFE2 k)).drop 8) 5 (32 * c.1) (pushSA s.toArray))).getD o 0 =
      eqAtF hi (o / 8) * mleFoldA (((padAF sp.a).map (FrobK.frobFE2 k)).drop 8) 5 (32 * (o % 8)) (pushSA s.toArray) := by
    intro o ho
    unfold slotHB
    rw [getD_ofFn 150 _ 0 o ho]
    dsimp only
    rw [m2B_mul, eqKernelAFB_getD_lt' hi _ (by rw [hhi]; omega), getD_ofFn 8 _ 0 _ (Nat.mod_lt _ (by norm_num))]
  unfold slotGk
  rw [sumRangeFE2_eq, Finset.mul_sum, show (150 : ℕ) = 6 * 25 from rfl, sum_range_mulK]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' := Finset.mem_range.1 hm
  rw [conjTab_getD _ (by simp; omega) hk', m2B_mul]
  simp only [sumU_eq, Nat.sub_zero, ← List.range_eq_range', fin_m2U_eq]
  rw [← sumF_eq_sum, sumF_map_range, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' := Finset.mem_range.1 hl
  rw [slotLaneTab_getD _ hl' hk', hHB _ (by omega), slotUpsF_fac sp hm' hl' hk',
    show ((List.range 6).map fun m => segmentWeightF sp.rs m).getD m 0 = segmentWeightF sp.rs m by
      simp [List.getD_eq_getElem?_getD, List.getElem?_range hm'],
    show 25 * m + l = 25 * m + l from rfl]
  ring

/-! ### `split53Dot8`: 13+9 split for `cOutPFB` and `cLinkPFB` Term A -/

def split53Dot8 (fA fB : List FE2 → FE2) (lo hi : List FE2) (sA : Array FE2) : FE2 :=
  let aArr := Array.ofFn (n := 32) fun jLo => fA (lo ++ cubePtF 5 jLo.1)
  sumRangeFE2 8 fun jHi =>
    let bVal := fB (cubePtF 3 jHi ++ hi)
    m2B bVal (sumRangeFE2 32 fun jLo => m2B (aArr.getD jLo 0) (sA.getD (32 * jHi + jLo) 0))

theorem split53Dot8_eq (fA fB : List FE2 → FE2) (lo hi s : List FE2)
    (hlo : lo.length = 8) (_hhi : hi.length = 6) :
    split53Dot8 fA fB lo hi s.toArray = dot8 (fun x => m2B (fA (x.take 13)) (fB (x.drop 13))) lo hi s := by
  unfold split53Dot8 dot8
  dsimp only
  simp only [sumRangeFE2_eq, m2B_mul, sumR_eq_sum']
  have h256 : (256 : ℕ) = 8 * 32 := rfl
  rw [h256]
  have hsum_mul : ∀ (g : ℕ → FE2), ∑ j ∈ Finset.range (8 * 32), g j =
      ∑ jHi ∈ Finset.range 8, ∑ jLo ∈ Finset.range 32, g (32 * jHi + jLo) := by
    intro g
    have go : ∀ k, ∑ j ∈ Finset.range (k * 32), g j =
        ∑ jHi ∈ Finset.range k, ∑ jLo ∈ Finset.range 32, g (32 * jHi + jLo) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ (fun jHi => ∑ jLo ∈ Finset.range 32, g (32 * jHi + jLo))]
        refine congrArg (_ + ·) (Finset.sum_congr rfl fun jLo _ => by congr 1; ring)
    exact go 8
  rw [hsum_mul]
  refine Finset.sum_congr rfl fun jHi hjHi => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun jLo hjLo => ?_
  have hjLo' : jLo < 32 := Finset.mem_range.mp hjLo
  have hcube : cubePtF 8 (32 * jHi + jLo) = cubePtF 5 jLo ++ cubePtF 3 jHi :=
    cubePtF_split 5 3 jHi jLo hjLo'
  have htake : (lo ++ cubePtF 8 (32 * jHi + jLo) ++ hi).take 13 = lo ++ cubePtF 5 jLo := by
    rw [hcube, show lo ++ (cubePtF 5 jLo ++ cubePtF 3 jHi) ++ hi =
      (lo ++ cubePtF 5 jLo) ++ (cubePtF 3 jHi ++ hi) by simp [List.append_assoc]]
    rw [List.take_left' (by simp [hlo, cubePtF_length])]
  have hdrop : (lo ++ cubePtF 8 (32 * jHi + jLo) ++ hi).drop 13 = cubePtF 3 jHi ++ hi := by
    rw [hcube, show lo ++ (cubePtF 5 jLo ++ cubePtF 3 jHi) ++ hi =
      (lo ++ cubePtF 5 jLo) ++ (cubePtF 3 jHi ++ hi) by simp [List.append_assoc]]
    rw [List.drop_left' (by simp [hlo, cubePtF_length])]
  have ha : (Array.ofFn (n := 32) fun i => fA (lo ++ cubePtF 5 i.1)).getD jLo 0 = fA (lo ++ cubePtF 5 jLo) := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp [hjLo']), Array.getElem_ofFn]; rfl
  rw [htake, hdrop, ha, getD_toArray]
  ring

/-! ### `laneDot8Safe`: lane-sum dot product via `foldHalveN` + `hiTab` -/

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

def laneDot8Safe (lam p : List FE2) (base n w : ℕ) (lo hi : List FE2) (hiTab : Array FE2)
    (s : List FE2) (sA : Array FE2) : FE2 :=
  if 8 ≤ p.length ∧ p.length ≤ 16 ∧ p.length + w = 22 then
    let r := 16 - p.length
    let p2r := 2 ^ r
    let eLo := eqPtFB (p.take 8) lo
    let folded := foldHalveN (p.drop 8) 128 sA
    m2B eLo (sumRangeFE2 n fun l =>
      let m := base + l
      let q := m / p2r
      let eHi := if q < 64 then hiTab.getD q 0 else eqAtFB hi q
      m2B (eqAtFB lam l) (m2B eHi (folded.getD (m % p2r) 0)))
  else if p.length + w = 22 then
    sumRangeFE2 n fun l => m2B (eqAtFB lam l) (pcDot8 (p ++ bitsF (base + l) w) lo hi sA)
  else dot8 (laneSFB lam p base n w 0).f lo hi s

theorem laneDot8Safe_eq (lam p : List FE2) (base n w : ℕ) (v : FE2) (lo hi : List FE2) (hiTab : Array FE2)
    (s : List FE2) (hlo : lo.length = 8) (hhi : hi.length = 6) (hhiTab : hiTab = eqKernelAFB hi) :
    laneDot8Safe lam p base n w lo hi hiTab s s.toArray = dot8 (laneSFB lam p base n w v).f lo hi s := by
  unfold laneDot8Safe laneSFB
  dsimp only
  split_ifs with hmid hlen
  · obtain ⟨hp8, hp16, hpw⟩ := hmid
    rw [dot8_sumRangeFE2]
    simp only [sumRangeFE2_eq, m2B_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    set m := base + l
    set r := 16 - p.length
    have hw : w = r + 6 := by omega
    have hpc := pcDot8_eq (p ++ bitsF m w) lo hi s (by simp [bitsF_length, hpw]) hlo hhi
    have hdot : dot8 (fun x => eqAtFB lam l * eqPtFB (p ++ bitsF m w) x) lo hi s =
        eqAtFB lam l * pcDot8 (p ++ bitsF m w) lo hi s.toArray := by
      rw [dot8_mul_left, ← hpc]
    rw [hdot]
    unfold pcDot8
    rw [m2B_mul, m2B_mul]
    have htake8 : (p ++ bitsF m w).take 8 = p.take 8 :=
      List.take_append_of_le_length hp8
    have hdrop16 : (p ++ bitsF m w).drop 16 = bitsF (m / 2 ^ r) 6 := by
      rw [List.drop_append, List.drop_eq_nil_of_le hp16, List.nil_append, hw, bitsF_drop]
    have hmid8 : ((p ++ bitsF m w).drop 8).take 8 = p.drop 8 ++ bitsF m r := by
      rw [List.drop_append_of_le_length hp8, List.take_append,
        List.take_of_length_le (by simp; omega)]
      have hlen_d : 8 - (p.drop 8).length = r := by simp; omega
      rw [hlen_d, hw, bitsF_take]
    have heHi : (if m / 2 ^ r < 64 then hiTab.getD (m / 2 ^ r) 0 else eqAtFB hi (m / 2 ^ r)) =
        eqPtFB (bitsF (m / 2 ^ r) 6) hi := by
      rw [← hhi, ← eqAtF_eq_eqPtFB_bitsF' hi (m / 2 ^ r)]
      split_ifs with hq
      · rw [hhiTab, eqKernelAFB_getD_lt hi _ (by rw [hhi]; exact hq)]
      · exact eqAtFB_eq hi (m / 2 ^ r)
    have hfold : mleFold8 (p.drop 8 ++ bitsF m r) s.toArray =
        (foldHalveN (p.drop 8) 128 s.toArray).getD (m % 2 ^ r) 0 := by
      rw [mleFold8_eq, mleFoldA_eq, List.drop_zero, mleFoldB_eq]
      have hlen8 : (p.drop 8).length + r = 8 := by simp; omega
      have hsum1 : sumR (fun j => s.getD j 0 * eqBitsF 8 j (p.drop 8 ++ bitsF m r)) (2 ^ 8) =
          sumR (fun j => s.toArray.getD j 0 * eqBitsF ((p.drop 8).length + r) j (p.drop 8 ++ bitsF m r))
            (2 ^ ((p.drop 8).length + r)) := by
        rw [hlen8]
        exact sumR_congr' _ _ (2 ^ 8) fun j _ => by rw [getD_toArray]
      rw [hsum1, sumR_foldHalveN (p.drop 8) r (bitsF m r) s.toArray, sumR_eqBitsF_bitsF]
      rw [show 2 ^ ((p.drop 8).length + r - 1) = 128 by rw [hlen8]; norm_num]
    rw [htake8, hdrop16, hmid8, heHi, hfold]
    ring
  · rw [dot8_sumRangeFE2]
    simp only [sumRangeFE2_eq]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [m2B_mul, pcDot8_eq _ lo hi s (by simp [bitsF_length, hlen]) hlo hhi, ← dot8_mul_left]
    exact dot8_congr fun j _ => (m2B_mul _ _).symm
  · rfl

/-! ### `laneWDot8`: `laneDot8Safe` with any lane weights (Y1: the `(x, y)` weights of claim 2) -/

def laneWDot8 (wt : ℕ → FE2) (p : List FE2) (base n w : ℕ) (lo hi : List FE2) (hiTab : Array FE2)
    (s : List FE2) (sA : Array FE2) : FE2 :=
  if 8 ≤ p.length ∧ p.length ≤ 16 ∧ p.length + w = 22 then
    let r := 16 - p.length
    let p2r := 2 ^ r
    let eLo := eqPtFB (p.take 8) lo
    let folded := foldHalveN (p.drop 8) 128 sA
    m2B eLo (sumRangeFE2 n fun l =>
      let m := base + l
      let q := m / p2r
      let eHi := if q < 64 then hiTab.getD q 0 else eqAtFB hi q
      m2B (wt l) (m2B eHi (folded.getD (m % p2r) 0)))
  else dot8 (fun x => sumRangeFE2 n fun l => m2B (wt l) (eqPtFB (p ++ bitsF (base + l) w) x)) lo hi s

theorem laneWDot8_eq (wt wt' : ℕ → FE2) (p : List FE2) (base n w : ℕ) (lo hi : List FE2) (hiTab : Array FE2)
    (s : List FE2) (hlo : lo.length = 8) (hhi : hi.length = 6) (hhiTab : hiTab = eqKernelAFB hi)
    (hwt : ∀ l < n, wt l = wt' l) :
    laneWDot8 wt p base n w lo hi hiTab s s.toArray =
      dot8 (fun x => sumRangeFE2 n fun l => m2B (wt' l) (eqPtFB (p ++ bitsF (base + l) w) x)) lo hi s := by
  have hfun : (fun x : List FE2 => sumRangeFE2 n fun l => m2B (wt' l) (eqPtFB (p ++ bitsF (base + l) w) x)) =
      fun x => sumRangeFE2 n fun l => m2B (wt l) (eqPtFB (p ++ bitsF (base + l) w) x) := by
    funext x
    simp only [sumRangeFE2_eq]
    exact Finset.sum_congr rfl fun l hl => by rw [hwt l (Finset.mem_range.mp hl)]
  rw [hfun]
  unfold laneWDot8
  dsimp only
  split_ifs with hmid
  · obtain ⟨hp8, hp16, hpw⟩ := hmid
    rw [dot8_sumRangeFE2]
    simp only [sumRangeFE2_eq, m2B_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    set m := base + l
    set r := 16 - p.length
    have hw : w = r + 6 := by omega
    have hpc := pcDot8_eq (p ++ bitsF m w) lo hi s (by simp [bitsF_length, hpw]) hlo hhi
    have hdot : dot8 (fun x => wt l * eqPtFB (p ++ bitsF m w) x) lo hi s =
        wt l * pcDot8 (p ++ bitsF m w) lo hi s.toArray := by
      rw [dot8_mul_left, ← hpc]
    rw [hdot]
    unfold pcDot8
    rw [m2B_mul, m2B_mul]
    have htake8 : (p ++ bitsF m w).take 8 = p.take 8 :=
      List.take_append_of_le_length hp8
    have hdrop16 : (p ++ bitsF m w).drop 16 = bitsF (m / 2 ^ r) 6 := by
      rw [List.drop_append, List.drop_eq_nil_of_le hp16, List.nil_append, hw, bitsF_drop]
    have hmid8 : ((p ++ bitsF m w).drop 8).take 8 = p.drop 8 ++ bitsF m r := by
      rw [List.drop_append_of_le_length hp8, List.take_append,
        List.take_of_length_le (by simp; omega)]
      have hlen_d : 8 - (p.drop 8).length = r := by simp; omega
      rw [hlen_d, hw, bitsF_take]
    have heHi : (if m / 2 ^ r < 64 then hiTab.getD (m / 2 ^ r) 0 else eqAtFB hi (m / 2 ^ r)) =
        eqPtFB (bitsF (m / 2 ^ r) 6) hi := by
      rw [← hhi, ← eqAtF_eq_eqPtFB_bitsF' hi (m / 2 ^ r)]
      split_ifs with hq
      · rw [hhiTab, eqKernelAFB_getD_lt hi _ (by rw [hhi]; exact hq)]
      · exact eqAtFB_eq hi (m / 2 ^ r)
    have hfold : mleFold8 (p.drop 8 ++ bitsF m r) s.toArray =
        (foldHalveN (p.drop 8) 128 s.toArray).getD (m % 2 ^ r) 0 := by
      rw [mleFold8_eq, mleFoldA_eq, List.drop_zero, mleFoldB_eq]
      have hlen8 : (p.drop 8).length + r = 8 := by simp; omega
      have hsum1 : sumR (fun j => s.getD j 0 * eqBitsF 8 j (p.drop 8 ++ bitsF m r)) (2 ^ 8) =
          sumR (fun j => s.toArray.getD j 0 * eqBitsF ((p.drop 8).length + r) j (p.drop 8 ++ bitsF m r))
            (2 ^ ((p.drop 8).length + r)) := by
        rw [hlen8]
        exact sumR_congr' _ _ (2 ^ 8) fun j _ => by rw [getD_toArray]
      rw [hsum1, sumR_foldHalveN (p.drop 8) r (bitsF m r) s.toArray, sumR_eqBitsF_bitsF]
      rw [show 2 ^ ((p.drop 8).length + r - 1) = 128 by rw [hlen8]; norm_num]
    rw [htake8, hdrop16, hmid8, heHi, hfold]
    ring
  · rfl

/-! ### `cMBDot8`: meet-in-the-middle 68-step `cmTabFB` dot product with static sparse `cmRHiConst` -/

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
    let i00 := C44.cmIdx 0 0 q X' L' X L
    let i01 := C44.cmIdx 0 1 q X' L' X L
    let i10 := C44.cmIdx 1 0 q X' L' X L
    let i11 := C44.cmIdx 1 1 q X' L' X L
    if q % 2 == 0 then
      m2Bnz w00 (nxt.getD i00 0) + m2Bnz w01 (nxt.getD i01 0) +
        (m2Bnz w02 (nxt.getD i10 0) + m2Bnz w03 (nxt.getD i11 0))
    else
      m2Bnz w10 (nxt.getD i00 0) + m2Bnz w11 (nxt.getD i01 0) +
        (m2Bnz w12 (nxt.getD i10 0) + m2Bnz w13 (nxt.getD i11 0))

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
  rw [cmTabFB]
  unfold cmStepFB
  dsimp only
  congr 1
  funext i
  have hws : ∀ k < 8,
      (Array.ofFn (n := 8) fun k : Fin 8 => cmWF ρ lam y (k.1 / 4) (k.1 / 2 % 2) (k.1 % 2)).getD k 0 =
        cmWF ρ lam y (k / 4) (k / 2 % 2) (k % 2) := fun k hk =>
    getD_ofFn 8 _ 0 k hk
  have hp : i.1 / 4 % 2 = 0 ∨ i.1 / 4 % 2 = 1 := by omega
  rcases hp with h0 | h1
  · simp only [h0, beq_self_eq_true, ↓reduceIte, m2B_mul, m2Bnz_eq]
    rw [hws 0 (by norm_num), hws 1 (by norm_num), hws 2 (by norm_num), hws 3 (by norm_num)]
  · simp only [h1, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, m2B_mul, m2Bnz_eq]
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
    have hX : X / 2 / 2 ^ Y1.length = X / 2 ^ (Y1.length + 1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ, mul_comm]
    have hL : L / 2 / 2 ^ Y1.length = L / 2 ^ (Y1.length + 1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ, mul_comm]
    rw [hρ, hlam, hX, hL] at h1
    rw [h1]

private theorem getD_ofFn72 (f : Fin 72 → FE2) (idx : ℕ) (h : idx < 72) :
    (Array.ofFn (n := 72) f).getD idx 0 = f ⟨idx, h⟩ := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp [h]), Array.getElem_ofFn]; rfl

private theorem cmStepFB_linear (ρ lam : List FE2) (y : FE2) (X L : ℕ)
    (n : ℕ) (A : ℕ → Array FE2) (acc : Array FE2)
    (hacc : ∀ idx < 72, acc.getD idx 0 = sumR (fun j => (A j).getD idx 0) n) :
    ∀ idx < 72, (cmStepFB ρ lam y X L acc).getD idx 0 =
      sumR (fun j => (cmStepFB ρ lam y X L (A j)).getD idx 0) n := by
  intro idx hidx
  simp only [cmStepFB, getD_ofFn72 _ idx hidx, m2Bnz_eq]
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
    simp only [cmApplyFB, cmStepFB, getD_ofFn72 _ idx hidx]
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
    simp only [cmApplyFB, cmStepFB, getD_ofFn72 _ idx hidx, m2Bnz_eq]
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
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, sumR, sumR, sumR, sumR, sumR_even_odd g n]
    ring

private theorem cmFoldBits_eq : ∀ (k : ℕ) (ρ lam : List FE2) (X L : ℕ) (f : ℕ → Array FE2),
    ∀ idx < 72, (cmFoldBits ρ lam k X L f).getD idx 0 =
      sumR (fun j => (cmApplyFB ρ lam (cubePtF k j) X L (f j)).getD idx 0) (2 ^ k)
  | 0, ρ, lam, X, L, f, idx, _ => by
    simp [cmFoldBits, cmApplyFB, cubePtF, sumR]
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

/-- Constant high-4-bit `cmTabFB` table for `ρ.drop 12 = []`, `lam.drop 12 = []`, `X/4096 = 0`, `L/4096 = 0`. -/
def cmRHiConst : Array (Array FE2) :=
  Array.ofFn (n := 16) fun jHi => cmTabFB [] [] (cubePtF 4 jHi.1) 0 0

/-- Sparse nonzero entries per state index `0..71` of `cmRHiConst`, computed once at start-up. -/
def cmRHiSparse : Array (List (ℕ × FE2)) :=
  Array.ofFn (n := 72) fun i =>
    (List.range 16).filterMap fun jHi =>
      let v := (cmRHiConst.getD jHi #[]).getD i.1 0
      if v == 0 then none else some (jHi, v)

def cmLeafSparse (sp : Array (List (ℕ × FE2))) (sA : Array FE2) (jLo : ℕ) : Array FE2 :=
  Array.ofFn (n := 72) fun i =>
    (sp.getD i.1 []).foldl (fun acc kv =>
      if kv.2 == 1 then acc + sA.getD (16 * kv.1 + jLo) 0
      else acc + m2B kv.2 (sA.getD (16 * kv.1 + jLo) 0)) 0

private theorem list_range_sum_eq_sumR (f : ℕ → FE2) : ∀ n, ((List.range n).map f).sum = sumR f n
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      list_range_sum_eq_sumR f n, sumR]

private theorem foldl_sparse_sum (f g : ℕ → FE2) : ∀ (xs : List ℕ) (acc : FE2),
    ((xs.filterMap fun j => if f j == 0 then none else some (j, f j)).foldl
      (fun a kv => if kv.2 == 1 then a + g kv.1 else a + m2B kv.2 (g kv.1)) acc) =
    acc + (xs.map fun j => f j * g j).sum
  | [], acc => by simp
  | j :: xs, acc => by
    simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
    by_cases h0 : f j = 0
    · simp only [h0, beq_self_eq_true, ↓reduceIte, zero_mul, zero_add]
      exact foldl_sparse_sum f g xs acc
    · have hne : (f j == 0) = false := beq_false_of_ne h0
      simp only [hne, Bool.false_eq_true, ↓reduceIte, List.foldl_cons]
      rw [foldl_sparse_sum f g xs]
      have hterm : (if f j == 1 then acc + g j else acc + m2B (f j) (g j)) = acc + f j * g j := by
        by_cases h1 : f j = 1
        · simp [h1]
        · simp [beq_false_of_ne h1, m2B_mul]
      rw [hterm, add_assoc]

def cmTabDot8 (ρ lam lo : List FE2) (X L : ℕ) (sA : Array FE2) : FE2 :=
  let leaf : ℕ → Array FE2 :=
    if (ρ.drop 12).isEmpty && (lam.drop 12).isEmpty && X / 4096 == 0 && L / 4096 == 0 then
      cmLeafSparse cmRHiSparse sA
    else
      let rHi : Array (Array FE2) := Array.ofFn (n := 16) fun jHi =>
        cmTabFB (ρ.drop 12) (lam.drop 12) (cubePtF 4 jHi.1) (X / 4096) (L / 4096)
      fun jLo => Array.ofFn (n := 72) fun i =>
        sumRangeFE2 16 fun jHi =>
          m2B ((rHi.getD jHi #[]).getD i.1 0) (sA.getD (16 * jHi + jLo) 0)
  let mid := cmFoldBits (ρ.drop 8) (lam.drop 8) 4 (X / 256) (L / 256) leaf
  (cmApplyFB ρ lam lo X L mid).getD 0 0

theorem cmTabDot8_eq (ρ lam lo hi s : List FE2) (X L : ℕ) (hlo : lo.length = 8) (_hhi : hi.length = 6) :
    cmTabDot8 ρ lam lo X L s.toArray =
      dot8 (fun x => (cmTabFB ρ lam ((x.take 22).take 16) X L).getD 0 0) lo hi s := by
  unfold cmTabDot8 dot8
  dsimp only
  set leaf : ℕ → Array FE2 :=
    if (ρ.drop 12).isEmpty && (lam.drop 12).isEmpty && X / 4096 == 0 && L / 4096 == 0 then
      cmLeafSparse cmRHiSparse s.toArray
    else
      let rHi : Array (Array FE2) := Array.ofFn (n := 16) fun jHi =>
        cmTabFB (ρ.drop 12) (lam.drop 12) (cubePtF 4 jHi.1) (X / 4096) (L / 4096)
      fun jLo => Array.ofFn (n := 72) fun i =>
        sumRangeFE2 16 fun jHi =>
          m2B ((rHi.getD jHi #[]).getD i.1 0) (s.toArray.getD (16 * jHi + jLo) 0) with hleaf
  have hmid : ∀ idx < 72,
      (cmFoldBits (ρ.drop 8) (lam.drop 8) 4 (X / 256) (L / 256) leaf).getD idx 0 =
        sumR (fun jLo => (cmApplyFB (ρ.drop 8) (lam.drop 8) (cubePtF 4 jLo) (X / 256) (L / 256) (leaf jLo)).getD idx 0) 16 :=
    fun idx hidx => cmFoldBits_eq 4 (ρ.drop 8) (lam.drop 8) (X / 256) (L / 256) leaf idx hidx
  rw [cmApplyFB_linear lo ρ lam X L 16
    (fun jLo => cmApplyFB (ρ.drop 8) (lam.drop 8) (cubePtF 4 jLo) (X / 256) (L / 256) (leaf jLo)) _ hmid 0 (by norm_num)]
  have hinner : ∀ jLo < 16,
      (cmApplyFB ρ lam lo X L (cmApplyFB (ρ.drop 8) (lam.drop 8) (cubePtF 4 jLo) (X / 256) (L / 256) (leaf jLo))).getD 0 0 =
        sumR (fun jHi => (cmTabFB ρ lam (lo ++ cubePtF 8 (16 * jHi + jLo)) X L).getD 0 0 * s.getD (16 * jHi + jLo) 0) 16 := by
    intro jLo hjLo
    have hleaf_eq : ∀ idx < 72, (leaf jLo).getD idx 0 =
        sumR (fun jHi => (Array.ofFn (n := 72) fun i =>
          (cmTabFB (ρ.drop 12) (lam.drop 12) (cubePtF 4 jHi) (X / 4096) (L / 4096)).getD i.1 0 *
            s.getD (16 * jHi + jLo) 0).getD idx 0) 16 := by
      intro idx hidx
      rw [hleaf]
      split_ifs with hconst
      · simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hconst
        obtain ⟨⟨⟨hρ0, hlam0⟩, hX0⟩, hL0⟩ := hconst
        rw [hρ0, hlam0, hX0, hL0]
        unfold cmLeafSparse
        rw [getD_ofFn72 _ idx hidx]
        have hsp : cmRHiSparse.getD idx [] =
            (List.range 16).filterMap fun jHi =>
              let v := (cmRHiConst.getD jHi #[]).getD idx 0
              if v == 0 then none else some (jHi, v) :=
          getD_ofFn 72 _ [] idx hidx
        rw [hsp, foldl_sparse_sum (fun jHi => (cmRHiConst.getD jHi #[]).getD idx 0)
            (fun jHi => s.toArray.getD (16 * jHi + jLo) 0) (List.range 16) 0, zero_add,
          list_range_sum_eq_sumR]
        refine sumR_congr' _ _ 16 fun jHi hjHi => ?_
        have hr : cmRHiConst.getD jHi #[] = cmTabFB [] [] (cubePtF 4 jHi) 0 0 :=
          getD_ofFn 16 _ #[] jHi hjHi
        rw [getD_ofFn72 _ idx hidx]
        change (cmRHiConst.getD jHi #[]).getD idx 0 * s.toArray.getD (16 * jHi + jLo) 0 = _
        rw [hr]
        exact congrArg (_ * ·) (getD_toArray s (16 * jHi + jLo))
      · simp only [getD_ofFn72 _ idx hidx, sumRangeFE2_eq, sumR_eq_sum', m2B_mul]
        refine Finset.sum_congr rfl fun jHi hjHi => ?_
        have hjHi' : jHi < 16 := Finset.mem_range.mp hjHi
        have hr : (Array.ofFn (n := 16) fun j : Fin 16 =>
            cmTabFB (ρ.drop 12) (lam.drop 12) (cubePtF 4 j.1) (X / 4096) (L / 4096)).getD jHi #[] =
            cmTabFB (ρ.drop 12) (lam.drop 12) (cubePtF 4 jHi) (X / 4096) (L / 4096) :=
          getD_ofFn 16 _ #[] jHi hjHi'
        rw [hr]
        exact congrArg (_ * ·) (getD_toArray s (16 * jHi + jLo))
    have hstep1 := cmApplyFB_linear (cubePtF 4 jLo) (ρ.drop 8) (lam.drop 8) (X / 256) (L / 256) 16 _ _ hleaf_eq
    rw [cmApplyFB_linear lo ρ lam X L 16 _ _ hstep1 0 (by norm_num)]
    refine sumR_congr' _ _ 16 fun jHi _ => ?_
    set A0 := cmTabFB (ρ.drop 12) (lam.drop 12) (cubePtF 4 jHi) (X / 4096) (L / 4096)
    set c0 := s.getD (16 * jHi + jLo) 0
    have hsc1 : ∀ idx < 72,
        (cmApplyFB (ρ.drop 8) (lam.drop 8) (cubePtF 4 jLo) (X / 256) (L / 256)
          (Array.ofFn (n := 72) fun i => A0.getD i.1 0 * c0)).getD idx 0 =
        (Array.ofFn (n := 72) fun i =>
          (cmApplyFB (ρ.drop 8) (lam.drop 8) (cubePtF 4 jLo) (X / 256) (L / 256) A0).getD i.1 0 * c0).getD idx 0 := by
      intro idx hidx
      rw [getD_ofFn72 _ idx hidx]
      exact cmApplyFB_scale (cubePtF 4 jLo) (ρ.drop 8) (lam.drop 8) (X / 256) (L / 256) c0 A0 idx hidx
    rw [cmApplyFB_congr lo ρ lam X L _ _ hsc1 0 (by norm_num),
        cmApplyFB_scale lo ρ lam X L c0 _ 0 (by norm_num)]
    refine congrArg (· * c0) ?_
    have hcube := cubePtF_split 4 4 jHi jLo hjLo
    have htab : cmTabFB ρ lam (lo ++ (cubePtF 4 jLo ++ cubePtF 4 jHi)) X L =
        cmApplyFB ρ lam lo X L (cmApplyFB (ρ.drop 8) (lam.drop 8) (cubePtF 4 jLo) (X / 256) (L / 256) A0) := by
      rw [cmTabFB_append lo (cubePtF 4 jLo ++ cubePtF 4 jHi) ρ lam X L, hlo]
      rw [cmTabFB_append (cubePtF 4 jLo) (cubePtF 4 jHi) (ρ.drop 8) (lam.drop 8) (X / 2 ^ 8) (L / 2 ^ 8)]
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
        rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ (fun jHi => ∑ jLo ∈ Finset.range 16, g (16 * jHi + jLo))]
        refine congrArg (_ + ·) (Finset.sum_congr rfl fun jLo _ => by congr 1; ring)
    exact go 16
  rw [hsplit16]
  refine Finset.sum_congr rfl fun jHi _ => Finset.sum_congr rfl fun jLo _ => ?_
  have ht22 : ((lo ++ cubePtF 8 (16 * jHi + jLo) ++ hi).take 22).take 16 = lo ++ cubePtF 8 (16 * jHi + jLo) := by
    rw [List.take_take, show min 16 22 = 16 by norm_num,
      List.take_left' (by simp [hlo, cubePtF_length])]
  rw [ht22]

def cMBDot8 (ρ' lam lo hi : List FE2) (sA : Array FE2) : FE2 :=
  let r12 := [ρ'.getD 12 0]
  let coef := m2B (eqAtFB r12 0) (eqAtFB hi (SPB.streamSlotB 0)) +
    m2B (eqAtFB r12 1) (eqAtFB hi (SPB.streamSlotB 1))
  m2B coef (cmTabDot8 (ρ'.take 12) lam lo 3072 17 sA)

theorem cMBDot8_eq (ρ' lam lo hi s : List FE2) (v : FE2) (hlo : lo.length = 8) (hhi : hi.length = 6) :
    cMBDot8 ρ' lam lo hi s.toArray = dot8 (cMBFB ρ' lam v).f lo hi s := by
  unfold cMBDot8 cMBFB
  dsimp only
  rw [m2B_mul, cmTabDot8_eq (ρ'.take 12) lam lo hi s 3072 17 hlo hhi, ← dot8_mul_left]
  refine dot8_congr fun j _ => ?_
  have hxhi : ((lo ++ cubePtF 8 j ++ hi).take 22).drop 16 = hi := by
    rw [List.take_of_length_le (by simp [hlo, hhi, cubePtF_length]),
      List.drop_left' (by simp [hlo, cubePtF_length])]
  rw [hxhi]; simp only [m2B_mul]

private theorem sumRangeFE2_congr (n : ℕ) (f g : ℕ → FE2) (h : ∀ l < n, f l = g l) :
    sumRangeFE2 n f = sumRangeFE2 n g := by
  rw [sumRangeFE2_eq, sumRangeFE2_eq]
  exact Finset.sum_congr rfl fun l hl => h l (Finset.mem_range.mp hl)

/-! ### Y1 claim 2, T4: seventeen Boolean lane points over one middle table and a trie of steps -/

/-- `cmTabDot8`'s table over the eight summed coordinates: `cmTabDot8 ρ lam lo X L sA` is entry 0 of
`cmApplyFB ρ lam lo X L` on it (`cmTabDot8_mid`), and it does not read `lam` when `lam` has at most eight
coordinates (`cmMid8_short`). -/
def cmMid8 (ρ lam : List FE2) (X L : ℕ) (sA : Array FE2) : Array FE2 :=
  let leaf : ℕ → Array FE2 :=
    if (ρ.drop 12).isEmpty && (lam.drop 12).isEmpty && X / 4096 == 0 && L / 4096 == 0 then
      cmLeafSparse cmRHiSparse sA
    else
      let rHi : Array (Array FE2) := Array.ofFn (n := 16) fun jHi =>
        cmTabFB (ρ.drop 12) (lam.drop 12) (cubePtF 4 jHi.1) (X / 4096) (L / 4096)
      fun jLo => Array.ofFn (n := 72) fun i =>
        sumRangeFE2 16 fun jHi =>
          m2B ((rHi.getD jHi #[]).getD i.1 0) (sA.getD (16 * jHi + jLo) 0)
  cmFoldBits (ρ.drop 8) (lam.drop 8) 4 (X / 256) (L / 256) leaf

theorem cmTabDot8_mid (ρ lam lo : List FE2) (X L : ℕ) (sA : Array FE2) :
    cmTabDot8 ρ lam lo X L sA = (cmApplyFB ρ lam lo X L (cmMid8 ρ lam X L sA)).getD 0 0 := rfl

theorem cmMid8_short (ρ lam : List FE2) (X L : ℕ) (sA : Array FE2) (h : lam.length ≤ 8) :
    cmMid8 ρ lam X L sA = cmMid8 ρ [] X L sA := by
  unfold cmMid8
  rw [List.drop_eq_nil_of_le h, List.drop_eq_nil_of_le (show lam.length ≤ 12 by omega)]
  simp only [List.drop_nil]

/-- The tables `cmApplyFB ρ (bitsF v n) lo X L mid` for `a ≤ v ≤ b` (entry `v - a`): the steps of the points
with the same high bits are shared. -/
def cmTrie (mid : Array FE2) : ℕ → List FE2 → List FE2 → ℕ → ℕ → ℕ → ℕ → Array (Array FE2)
  | 0, ρ, lo, X, L, a, b =>
    let t := cmApplyFB ρ [] lo X L mid
    Array.ofFn (n := b - a + 1) fun _ => t
  | _ + 1, _, [], _, _, a, b => Array.ofFn (n := b - a + 1) fun _ => mid
  | n + 1, ρ, y :: Y, X, L, a, b =>
    let prev := cmTrie mid n ρ.tail Y (X / 2) (L / 2) (a / 2) (b / 2)
    Array.ofFn (n := b - a + 1) fun i =>
      cmStepFB ρ (bitsF (a + i.1) (n + 1)) y X L (prev.getD ((a + i.1) / 2 - a / 2) #[])

theorem cmTrie_getD (mid : Array FE2) : ∀ (n : ℕ) (ρ lo : List FE2) (X L a b v : ℕ), a ≤ v → v ≤ b →
    (cmTrie mid n ρ lo X L a b).getD (v - a) #[] = cmApplyFB ρ (bitsF v n) lo X L mid
  | 0, ρ, lo, X, L, a, b, v, ha, hb => by
    rw [cmTrie, getD_ofFn _ _ _ _ (by omega)]
    rfl
  | n + 1, ρ, [], X, L, a, b, v, ha, hb => by
    rw [cmTrie, getD_ofFn _ _ _ _ (by omega)]
    rfl
  | n + 1, ρ, y :: Y, X, L, a, b, v, ha, hb => by
    rw [cmTrie, getD_ofFn _ _ _ _ (by omega)]
    dsimp only
    rw [show a + (v - a) = v by omega,
      cmTrie_getD mid n ρ.tail Y (X / 2) (L / 2) (a / 2) (b / 2) (v / 2) (Nat.div_le_div_right ha)
        (Nat.div_le_div_right hb)]
    rfl

/-- `Σ_{l<17} wt(l)·cmTabDot8 ρ (bits(17 + l, 6)) lo 3008 64`: the message words of the rows after the virtual
rows of `Y`, lane `l` at stream offset `17 + l` of the row before. -/
def cOutT4Dot8 (ρ : List FE2) (wt : ℕ → FE2) (lo : List FE2) (sA : Array FE2) : FE2 :=
  let mid := cmMid8 ρ [] 3008 64 sA
  let tr := cmTrie mid 6 ρ lo 3008 64 17 33
  sumRangeFE2 17 fun l => m2B (wt l) ((tr.getD l #[]).getD 0 0)

theorem cOutT4Dot8_eq (ρ : List FE2) (wt : ℕ → FE2) (lo : List FE2) (sA : Array FE2) :
    cOutT4Dot8 ρ wt lo sA =
      sumRangeFE2 17 fun l => m2B (wt l) (cmTabDot8 ρ (bitsF (17 + l) 6) lo 3008 64 sA) := by
  unfold cOutT4Dot8
  dsimp only
  refine sumRangeFE2_congr 17 _ _ fun l hl => ?_
  rw [cmTabDot8_mid, cmMid8_short ρ (bitsF (17 + l) 6) 3008 64 sA (by simp),
    ← cmTrie_getD _ 6 ρ lo 3008 64 17 33 (17 + l) (by omega) (by omega), show 17 + l - 17 = l by omega]

/-! ### Single-pass `contShiftDot53` for `cLinkDot8` Term A -/

private theorem mem_ivRows_yStoreIvs_lt (i : ℕ) (hi : i ∈ ivRows yStoreIvs) : 0 < i ∧ i < 8192 := by
  unfold ivRows yStoreIvs at hi
  simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, List.mem_range'_1] at hi
  rcases hi with ⟨p, hp, h1, h2⟩
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private theorem mem_ivRows_yVirtIvs_lt (i : ℕ) (hi : i ∈ ivRows yVirtIvs) : 0 < i ∧ i < 8192 := by
  unfold ivRows yVirtIvs at hi
  simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, List.mem_range'_1] at hi
  rcases hi with ⟨p, hp, h1, h2⟩
  rcases hp with rfl | rfl <;> omega

private theorem list_sum_finset_comm (n : ℕ) (G : ℕ → ℕ → FE2) :
    ∀ rows : List ℕ, (rows.map fun i => ∑ j ∈ Finset.range n, G i j).sum =
      ∑ j ∈ Finset.range n, (rows.map fun i => G i j).sum
  | [] => by simp
  | i :: rows => by
    simp only [List.map_cons, List.sum_cons, list_sum_finset_comm n G rows, Finset.sum_add_distrib]

def contShiftDot53 (ivs : List (ℕ × ℕ)) (ρ : List FE2) (fB : List FE2 → FE2) (lo hi : List FE2) (sA : Array FE2) :
    FE2 :=
  let bArr := Array.ofFn (n := 8) fun jHi => fB (cubePtF 3 jHi.1 ++ hi)
  let w32 := Array.ofFn (n := 32) fun jLo =>
    sumRangeFE2 8 fun jHi => m2B (bArr.getD jHi 0) (sA.getD (32 * jHi + jLo.1) 0)
  let loR := eqKernelAFB (ρ.take 6)
  let hiR := eqKernelAFB (ρ.drop 6)
  let lo6 := eqKernelAFB (lo.take 6)
  let e2 := eqKernelAFB (lo.drop 6)
  let hiTot := Array.ofFn (n := 128) fun q => m2B (e2.getD (q.1 % 4) 0) (w32.getD (q.1 / 4) 0)
  let A := sumRangeFE2 63 fun r => m2B (loR.getD (r + 1) 0) (lo6.getD r 0)
  let B := m2B (loR.getD 0 0) (lo6.getD 63 0)
  let F : ℕ → FE2 := fun i =>
    m2B (m2B (loR.getD (i % 64) 0) (hiR.getD (i / 64) 0))
        (m2B (lo6.getD ((i - 1) % 64) 0) (hiTot.getD ((i - 1) / 64) 0))
  let blk : ℕ → FE2 := fun q =>
    m2B (hiR.getD q 0) (m2B (hiTot.getD q 0) A + m2B (hiTot.getD (q - 1) 0) B)
  let fast : ℕ → Bool := fun s => decide (0 < s ∧ s + 64 ≤ 8192)
  ivs.foldl (fun acc p => acc + ivGo F blk fast p.2 p.1 p.2) 0

theorem contShiftDot53_eq (ivs : List (ℕ × ℕ)) (hivs : ∀ i ∈ ivRows ivs, 0 < i ∧ i < 8192) (ρ : List FE2)
    (fB : List FE2 → FE2) (lo hi s : List FE2) (hρ : ρ.length = 13) (hlo : lo.length = 8) :
    contShiftDot53 ivs ρ fB lo hi s.toArray =
      split53Dot8 (fun u => contShiftIvB ivs ρ u) fB lo hi s.toArray := by
  unfold contShiftDot53
  dsimp only
  set bArr := Array.ofFn (n := 8) fun jHi => fB (cubePtF 3 jHi.1 ++ hi) with hbArr
  set w32 := Array.ofFn (n := 32) fun jLo =>
    sumRangeFE2 8 fun jHi => m2B (bArr.getD jHi 0) (s.toArray.getD (32 * jHi + jLo.1) 0) with hw32
  set loR := eqKernelAFB (ρ.take 6) with hloR
  set hiR := eqKernelAFB (ρ.drop 6) with hhiR
  set lo6 := eqKernelAFB (lo.take 6) with hlo6
  set e2 := eqKernelAFB (lo.drop 6) with he2
  set hiTot := Array.ofFn (n := 128) fun q => m2B (e2.getD (q.1 % 4) 0) (w32.getD (q.1 / 4) 0) with hhiTot
  set A := sumRangeFE2 63 fun r => m2B (loR.getD (r + 1) 0) (lo6.getD r 0) with hA
  set B := m2B (loR.getD 0 0) (lo6.getD 63 0) with hB
  set F : ℕ → FE2 := fun i =>
    m2B (m2B (loR.getD (i % 64) 0) (hiR.getD (i / 64) 0))
        (m2B (lo6.getD ((i - 1) % 64) 0) (hiTot.getD ((i - 1) / 64) 0)) with hF
  set blk : ℕ → FE2 := fun q =>
    m2B (hiR.getD q 0) (m2B (hiTot.getD q 0) A + m2B (hiTot.getD (q - 1) 0) B) with hblk
  set fast : ℕ → Bool := fun s => decide (0 < s ∧ s + 64 ≤ 8192) with hfast
  have hiv : ivs.foldl (fun acc p => acc + ivGo F blk fast p.2 p.1 p.2) 0 =
      ((ivRows ivs).map F).sum := by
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
      have h1 : (64 * q) % 64 = 0 := by omega
      have h2 : (64 * q) / 64 = q := by omega
      have h3 : (64 * q - 1) % 64 = 63 := by omega
      have h4 : (64 * q - 1) / 64 = q - 1 := by omega
      rw [h1, h2, h3, h4]
    have e1 : ((List.range' (64 * q + 1) 63).map F).sum = hiR.getD q 0 * (hiTot.getD q 0 * A) := by
      rw [List.range'_eq_map_range, List.map_map, list_range_sum_eq_sumR, sumR_eq_sum',
        hA, sumRangeFE2_eq, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr' : r < 63 := Finset.mem_range.mp hr
      simp only [Function.comp, hF, m2B_mul]
      have h1 : (64 * q + 1 + r) % 64 = r + 1 := by omega
      have h2 : (64 * q + 1 + r) / 64 = q := by omega
      have h3 : (64 * q + 1 + r - 1) % 64 = r := by omega
      have h4 : (64 * q + 1 + r - 1) / 64 = q := by omega
      rw [h1, h2, h3, h4]
      ring
    rw [e0, e1, hblk, hB]
    simp only [m2B_mul]
    ring
  rw [hiv]
  have hF_eq : ∀ i ∈ ivRows ivs,
      F i = ∑ jLo ∈ Finset.range 32,
        w32.getD jLo 0 * (eqAtF ρ i * eqAtF (lo ++ cubePtF 5 jLo) (i - 1)) := by
    intro i hiMem
    obtain ⟨hi0, hiLt⟩ := hivs i hiMem
    have hρi : loR.getD (i % 64) 0 * hiR.getD (i / 64) 0 = eqAtF ρ i := by
      have hsp := eqSp_eq ρ i
      unfold eqSp at hsp
      have hcond : 6 ≤ ρ.length ∧ i < 2 ^ ρ.length := ⟨by omega, by rw [hρ]; exact hiLt⟩
      simp only [hcond, and_self, ↓reduceIte] at hsp
      rw [hloR, hhiR, eqKernelAFB_eq, eqKernelAFB_eq, hsp]
    set m := i - 1
    have hmLt : m < 8192 := by omega
    have hqLt : m / 64 < 128 := by omega
    have hjLt : m / 256 < 32 := by omega
    have hterm : ∀ jLo < 32,
        eqAtF (lo ++ cubePtF 5 jLo) m =
          lo6.getD (m % 64) 0 * e2.getD ((m / 64) % 4) 0 * (if jLo = m / 256 then 1 else 0) := by
      intro jLo hjLo
      rw [eqAtF_append, hlo, show (2 ^ 8 : ℕ) = 256 by norm_num, cubePtF_eq_bitsF,
        eqAtF_bitsF_lt hjLo hjLt]
      conv_lhs => arg 1; rw [← List.take_append_drop 6 lo]
      rw [eqAtF_append, show (lo.take 6).length = 6 by simp [hlo], show (2 ^ 6 : ℕ) = 64 by norm_num]
      rw [eqAtF_mod (lo.take 6) m, show (lo.take 6).length = 6 by simp [hlo], show (2 ^ 6 : ℕ) = 64 by norm_num,
        eqAtF_mod (lo.drop 6) (m / 64), show (lo.drop 6).length = 2 by simp [hlo], show (2 ^ 2 : ℕ) = 4 by norm_num]
      rw [hlo6, he2,
        eqKernelAFB_getD_lt (lo.take 6) (m % 64) (by simp [hlo]; omega),
        eqKernelAFB_getD_lt (lo.drop 6) ((m / 64) % 4) (by simp [hlo]; omega)]
      simp only [eq_comm]
    have hsum : (∑ jLo ∈ Finset.range 32,
        w32.getD jLo 0 * (eqAtF ρ i * eqAtF (lo ++ cubePtF 5 jLo) m)) =
        eqAtF ρ i * (lo6.getD (m % 64) 0 * (e2.getD ((m / 64) % 4) 0 * w32.getD (m / 256) 0)) := by
      rw [Finset.sum_eq_single (m / 256)]
      · rw [hterm (m / 256) hjLt]; simp only [↓reduceIte, mul_one]; ring
      · intro jLo hjMem hne
        rw [hterm jLo (Finset.mem_range.mp hjMem)]
        simp only [hne, ↓reduceIte, mul_zero]
      · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr hjLt)
    rw [hsum]
    have hhiTot_get : hiTot.getD (m / 64) 0 = e2.getD ((m / 64) % 4) 0 * w32.getD (m / 256) 0 := by
      rw [hhiTot, getD_ofFn 128 _ 0 (m / 64) hqLt]
      dsimp only
      rw [m2B_mul, show m / 64 / 4 = m / 256 by omega]
    simp only [hF, m2B_mul]
    rw [hρi, hhiTot_get]
  rw [List.map_congr_left hF_eq, list_sum_finset_comm]
  unfold split53Dot8
  dsimp only
  simp only [sumRangeFE2_eq, m2B_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun jLo hjLo => ?_
  have hjLo' : jLo < 32 := Finset.mem_range.mp hjLo
  have hcont : ((ivRows ivs).map fun i => w32.getD jLo 0 * (eqAtF ρ i * eqAtF (lo ++ cubePtF 5 jLo) (i - 1))).sum =
      w32.getD jLo 0 * contShiftIvB ivs ρ (lo ++ cubePtF 5 jLo) := by
    rw [List.sum_map_mul_left]
    refine congrArg (w32.getD jLo 0 * ·) ?_
    rw [contShiftIvB_eq, contShiftHB_eq, contShiftH_eq, contShiftFast_eq]
    unfold contShiftF sumF
    rw [foldl_add_sumF (fun x : FE2 => x), zero_add, List.map_id']
  rw [hcont]
  have hw_get : w32.getD jLo 0 =
      ∑ jHi ∈ Finset.range 8, fB (cubePtF 3 jHi ++ hi) * s.toArray.getD (32 * jHi + jLo) 0 := by
    rw [hw32, getD_ofFn 32 _ 0 jLo hjLo']
    dsimp only
    rw [sumRangeFE2_eq]
    refine Finset.sum_congr rfl fun jHi hjHi => ?_
    have hjHi' : jHi < 8 := Finset.mem_range.mp hjHi
    rw [m2B_mul, hbArr, getD_ofFn 8 _ 0 jHi hjHi']
  have ha_get : (Array.ofFn (n := 32) fun j : Fin 32 => contShiftIvB ivs ρ (lo ++ cubePtF 5 j.1)).getD jLo 0 =
      contShiftIvB ivs ρ (lo ++ cubePtF 5 jLo) :=
    getD_ofFn 32 _ 0 jLo hjLo'
  rw [hw_get, Finset.sum_mul]
  refine Finset.sum_congr rfl fun jHi _ => ?_
  rw [ha_get]; ring

/-! ### `contShiftDot53R`: the single pass with the stack point first (Y1 claim 2, T3) -/

/-- `Σ_i eq(u, i)·eq(ρ, i - 1)` over the rows of `ivs`, dotted with the terminal values: `contShiftDot53` with
the roles of the two points exchanged (the stack point `u = lo ++ cube` carries the row, `ρ` the row before). -/
def contShiftDot53R (ivs : List (ℕ × ℕ)) (ρ : List FE2) (fB : List FE2 → FE2) (lo hi : List FE2)
    (sA : Array FE2) : FE2 :=
  let bArr := Array.ofFn (n := 8) fun jHi => fB (cubePtF 3 jHi.1 ++ hi)
  let w32 := Array.ofFn (n := 32) fun jLo =>
    sumRangeFE2 8 fun jHi => m2B (bArr.getD jHi 0) (sA.getD (32 * jHi + jLo.1) 0)
  let loR := eqKernelAFB (ρ.take 6)
  let hiR := eqKernelAFB (ρ.drop 6)
  let lo6 := eqKernelAFB (lo.take 6)
  let e2 := eqKernelAFB (lo.drop 6)
  let hiTot := Array.ofFn (n := 128) fun q => m2B (e2.getD (q.1 % 4) 0) (w32.getD (q.1 / 4) 0)
  let A := sumRangeFE2 63 fun r => m2B (lo6.getD (r + 1) 0) (loR.getD r 0)
  let B := m2B (lo6.getD 0 0) (loR.getD 63 0)
  let F : ℕ → FE2 := fun i =>
    m2B (m2B (lo6.getD (i % 64) 0) (hiTot.getD (i / 64) 0))
        (m2B (loR.getD ((i - 1) % 64) 0) (hiR.getD ((i - 1) / 64) 0))
  let blk : ℕ → FE2 := fun q =>
    m2B (hiTot.getD q 0) (m2B (hiR.getD q 0) A + m2B (hiR.getD (q - 1) 0) B)
  let fast : ℕ → Bool := fun s => decide (0 < s ∧ s + 64 ≤ 8192)
  ivs.foldl (fun acc p => acc + ivGo F blk fast p.2 p.1 p.2) 0

theorem contShiftDot53R_eq (ivs : List (ℕ × ℕ)) (hivs : ∀ i ∈ ivRows ivs, 0 < i ∧ i < 8192) (ρ : List FE2)
    (fB : List FE2 → FE2) (lo hi s : List FE2) (hρ : ρ.length = 13) (hlo : lo.length = 8) :
    contShiftDot53R ivs ρ fB lo hi s.toArray =
      split53Dot8 (fun u => contShiftIvB ivs u ρ) fB lo hi s.toArray := by
  unfold contShiftDot53R
  dsimp only
  set bArr := Array.ofFn (n := 8) fun jHi => fB (cubePtF 3 jHi.1 ++ hi) with hbArr
  set w32 := Array.ofFn (n := 32) fun jLo =>
    sumRangeFE2 8 fun jHi => m2B (bArr.getD jHi 0) (s.toArray.getD (32 * jHi + jLo.1) 0) with hw32
  set loR := eqKernelAFB (ρ.take 6) with hloR
  set hiR := eqKernelAFB (ρ.drop 6) with hhiR
  set lo6 := eqKernelAFB (lo.take 6) with hlo6
  set e2 := eqKernelAFB (lo.drop 6) with he2
  set hiTot := Array.ofFn (n := 128) fun q => m2B (e2.getD (q.1 % 4) 0) (w32.getD (q.1 / 4) 0) with hhiTot
  set A := sumRangeFE2 63 fun r => m2B (lo6.getD (r + 1) 0) (loR.getD r 0) with hA
  set B := m2B (lo6.getD 0 0) (loR.getD 63 0) with hB
  set F : ℕ → FE2 := fun i =>
    m2B (m2B (lo6.getD (i % 64) 0) (hiTot.getD (i / 64) 0))
        (m2B (loR.getD ((i - 1) % 64) 0) (hiR.getD ((i - 1) / 64) 0)) with hF
  set blk : ℕ → FE2 := fun q =>
    m2B (hiTot.getD q 0) (m2B (hiR.getD q 0) A + m2B (hiR.getD (q - 1) 0) B) with hblk
  set fast : ℕ → Bool := fun s => decide (0 < s ∧ s + 64 ≤ 8192) with hfast
  have hiv : ivs.foldl (fun acc p => acc + ivGo F blk fast p.2 p.1 p.2) 0 =
      ((ivRows ivs).map F).sum := by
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
    have e0 : F (64 * q) = lo6.getD 0 0 * hiTot.getD q 0 * (loR.getD 63 0 * hiR.getD (q - 1) 0) := by
      simp only [hF, m2B_mul]
      have h1 : (64 * q) % 64 = 0 := by omega
      have h2 : (64 * q) / 64 = q := by omega
      have h3 : (64 * q - 1) % 64 = 63 := by omega
      have h4 : (64 * q - 1) / 64 = q - 1 := by omega
      rw [h1, h2, h3, h4]
    have e1 : ((List.range' (64 * q + 1) 63).map F).sum = hiTot.getD q 0 * (hiR.getD q 0 * A) := by
      rw [List.range'_eq_map_range, List.map_map, list_range_sum_eq_sumR, sumR_eq_sum',
        hA, sumRangeFE2_eq, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr' : r < 63 := Finset.mem_range.mp hr
      simp only [Function.comp, hF, m2B_mul]
      have h1 : (64 * q + 1 + r) % 64 = r + 1 := by omega
      have h2 : (64 * q + 1 + r) / 64 = q := by omega
      have h3 : (64 * q + 1 + r - 1) % 64 = r := by omega
      have h4 : (64 * q + 1 + r - 1) / 64 = q := by omega
      rw [h1, h2, h3, h4]
      ring
    rw [e0, e1, hblk, hB]
    simp only [m2B_mul]
    ring
  rw [hiv]
  have hF_eq : ∀ i ∈ ivRows ivs,
      F i = ∑ jLo ∈ Finset.range 32,
        w32.getD jLo 0 * (eqAtF (lo ++ cubePtF 5 jLo) i * eqAtF ρ (i - 1)) := by
    intro i hiMem
    obtain ⟨hi0, hiLt⟩ := hivs i hiMem
    have hρi : loR.getD ((i - 1) % 64) 0 * hiR.getD ((i - 1) / 64) 0 = eqAtF ρ (i - 1) := by
      have hsp := eqSp_eq ρ (i - 1)
      unfold eqSp at hsp
      have hcond : 6 ≤ ρ.length ∧ i - 1 < 2 ^ ρ.length := ⟨by omega, by rw [hρ]; omega⟩
      simp only [hcond, and_self, ↓reduceIte] at hsp
      rw [hloR, hhiR, eqKernelAFB_eq, eqKernelAFB_eq, hsp]
    have hqLt : i / 64 < 128 := by omega
    have hjLt : i / 256 < 32 := by omega
    have hterm : ∀ jLo < 32,
        eqAtF (lo ++ cubePtF 5 jLo) i =
          lo6.getD (i % 64) 0 * e2.getD ((i / 64) % 4) 0 * (if jLo = i / 256 then 1 else 0) := by
      intro jLo hjLo
      rw [eqAtF_append, hlo, show (2 ^ 8 : ℕ) = 256 by norm_num, cubePtF_eq_bitsF,
        eqAtF_bitsF_lt hjLo hjLt]
      conv_lhs => arg 1; rw [← List.take_append_drop 6 lo]
      rw [eqAtF_append, show (lo.take 6).length = 6 by simp [hlo], show (2 ^ 6 : ℕ) = 64 by norm_num]
      rw [eqAtF_mod (lo.take 6) i, show (lo.take 6).length = 6 by simp [hlo], show (2 ^ 6 : ℕ) = 64 by norm_num,
        eqAtF_mod (lo.drop 6) (i / 64), show (lo.drop 6).length = 2 by simp [hlo], show (2 ^ 2 : ℕ) = 4 by norm_num]
      rw [hlo6, he2,
        eqKernelAFB_getD_lt (lo.take 6) (i % 64) (by simp [hlo]; omega),
        eqKernelAFB_getD_lt (lo.drop 6) ((i / 64) % 4) (by simp [hlo]; omega)]
      simp only [eq_comm]
    have hsum : (∑ jLo ∈ Finset.range 32,
        w32.getD jLo 0 * (eqAtF (lo ++ cubePtF 5 jLo) i * eqAtF ρ (i - 1))) =
        eqAtF ρ (i - 1) * (lo6.getD (i % 64) 0 * (e2.getD ((i / 64) % 4) 0 * w32.getD (i / 256) 0)) := by
      rw [Finset.sum_eq_single (i / 256)]
      · rw [hterm (i / 256) hjLt]; simp only [↓reduceIte, mul_one]; ring
      · intro jLo hjMem hne
        rw [hterm jLo (Finset.mem_range.mp hjMem)]
        simp only [hne, ↓reduceIte, mul_zero, zero_mul]
      · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr hjLt)
    rw [hsum]
    have hhiTot_get : hiTot.getD (i / 64) 0 = e2.getD ((i / 64) % 4) 0 * w32.getD (i / 256) 0 := by
      rw [hhiTot, getD_ofFn 128 _ 0 (i / 64) hqLt]
      dsimp only
      rw [m2B_mul, show i / 64 / 4 = i / 256 by omega]
    simp only [hF, m2B_mul]
    rw [hρi, hhiTot_get]
    ring
  rw [List.map_congr_left hF_eq, list_sum_finset_comm]
  unfold split53Dot8
  dsimp only
  simp only [sumRangeFE2_eq, m2B_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun jLo hjLo => ?_
  have hjLo' : jLo < 32 := Finset.mem_range.mp hjLo
  have hcont : ((ivRows ivs).map fun i => w32.getD jLo 0 * (eqAtF (lo ++ cubePtF 5 jLo) i * eqAtF ρ (i - 1))).sum =
      w32.getD jLo 0 * contShiftIvB ivs (lo ++ cubePtF 5 jLo) ρ := by
    rw [List.sum_map_mul_left]
    refine congrArg (w32.getD jLo 0 * ·) ?_
    rw [contShiftIvB_eq, contShiftHB_eq, contShiftH_eq, contShiftFast_eq]
    unfold contShiftF sumF
    rw [foldl_add_sumF (fun x : FE2 => x), zero_add, List.map_id']
  rw [hcont]
  have hw_get : w32.getD jLo 0 =
      ∑ jHi ∈ Finset.range 8, fB (cubePtF 3 jHi ++ hi) * s.toArray.getD (32 * jHi + jLo) 0 := by
    rw [hw32, getD_ofFn 32 _ 0 jLo hjLo']
    dsimp only
    rw [sumRangeFE2_eq]
    refine Finset.sum_congr rfl fun jHi hjHi => ?_
    have hjHi' : jHi < 8 := Finset.mem_range.mp hjHi
    rw [m2B_mul, hbArr, getD_ofFn 8 _ 0 jHi hjHi']
  have ha_get : (Array.ofFn (n := 32) fun j : Fin 32 => contShiftIvB ivs (lo ++ cubePtF 5 j.1) ρ).getD jLo 0 =
      contShiftIvB ivs (lo ++ cubePtF 5 jLo) ρ :=
    getD_ofFn 32 _ 0 jLo hjLo'
  rw [hw_get, Finset.sum_mul]
  refine Finset.sum_congr rfl fun jHi _ => ?_
  rw [ha_get]; ring

/-! ### Y1 helpers: constants out of `dot8`, the stream half selector on a terminal point -/

private theorem dot8_m2B_left (c : FE2) (f : List FE2 → FE2) (lo hi s : List FE2) :
    dot8 (fun x => m2B c (f x)) lo hi s = m2B c (dot8 f lo hi s) := by
  rw [m2B_mul, ← dot8_mul_left]
  exact dot8_congr fun j _ => m2B_mul _ _

/-- `halfSelFB a x` on a terminal point `x = lo ++ cube ++ hi`: only `hi` enters. -/
def halfSelHi (a hi : List FE2) : FE2 :=
  let r12 := [a.getD 12 0]
  m2B (eqAtFB r12 0) (eqAtFB hi (SPB.streamSlotB 0)) + m2B (eqAtFB r12 1) (eqAtFB hi (SPB.streamSlotB 1))

private theorem dot8_halfSel (a : List FE2) (g : List FE2 → FE2) (lo hi s : List FE2)
    (hlo : lo.length = 8) (hhi : hi.length = 6) :
    dot8 (fun x => m2B (halfSelFB a x) (g x)) lo hi s = m2B (halfSelHi a hi) (dot8 g lo hi s) := by
  rw [m2B_mul, ← dot8_mul_left]
  refine dot8_congr fun j _ => ?_
  have hxhi : ((lo ++ cubePtF 8 j ++ hi).take 22).drop 16 = hi := by
    rw [List.take_of_length_le (by simp [hlo, hhi, cubePtF_length]),
      List.drop_left' (by simp [hlo, cubePtF_length])]
  simp only [halfSelFB, halfSelHi, hxhi, m2B_mul]

/-! ### `cLinkCDot8` (Y1 claim 4, C'): the message words of the rows `{0} ∪ [3009, 3072)`, cell by cell -/

/-- Entry 0 of the strided table is its double sum (`cmTabF_spec` read in the word field). -/
private theorem cmTabFB_zero (ρ lam Y : List FE2) (X L : ℕ) :
    (cmTabFB ρ lam Y X L).getD 0 0 =
      ∑ x ∈ Finset.range X, ∑ l ∈ Finset.range L, eqAtF ρ x * eqAtF lam l * eqAtF Y (17 * x + l) := by
  rw [cmTabFB_eq]
  apply FE2.toE2_injective
  rw [cmTabF_spec Y ρ lam X L 0 (by norm_num)]
  unfold C44.cmTab C44.cmF
  rw [← coe_tE]
  simp only [map_sum, map_mul, map_eqAtF, Nat.zero_div, Nat.zero_mod, Nat.add_zero]

/-- The sum of the three strided tables of C' (`X = 3072, 3009, 1`, 17 lanes) against the terminal values: in
characteristic 2 the rows `0` and `3009 … 3071` are left, 64 rows of 17 cells, each one product of two table
entries and a terminal value. -/
def cLinkCDot8 (ρ lam lo : List FE2) (sA : Array FE2) : FE2 :=
  let lamT := Array.ofFn (n := 17) fun l => eqAtFB lam l.1
  let loT := eqKernelAFB lo
  let rlo := eqKernelAFB (ρ.take 6)
  let rhi := eqKernelAFB (ρ.drop 6)
  let row : ℕ → FE2 := fun x =>
    m2B (m2B (rlo.getD (x % 64) 0) (rhi.getD (x / 64) 0)) (sumRangeFE2 17 fun l =>
      m2B (lamT.getD l 0) (m2B (loT.getD ((17 * x + l) % 256) 0) (sA.getD ((17 * x + l) / 256) 0)))
  row 0 + sumRangeFE2 63 fun k => row (3009 + k)

theorem cLinkCDot8_eq (ρ lam lo hi s : List FE2) (hρ : ρ.length = 12) (hlo : lo.length = 8)
    (_hhi : hi.length = 6) :
    cLinkCDot8 ρ lam lo s.toArray =
      dot8 (fun x => (cmTabFB ρ lam ((x.take 22).take 16) 3072 17).getD 0 0 +
        (cmTabFB ρ lam ((x.take 22).take 16) 3009 17).getD 0 0 +
        (cmTabFB ρ lam ((x.take 22).take 16) 1 17).getD 0 0) lo hi s := by
  set G : ℕ → FE2 := fun x => ∑ l ∈ Finset.range 17,
    eqAtF ρ x * eqAtF lam l * (eqAtF lo ((17 * x + l) % 256) * s.getD ((17 * x + l) / 256) 0) with hG
  have hS : ∀ X ≤ 3072, dot8 (fun x => (cmTabFB ρ lam ((x.take 22).take 16) X 17).getD 0 0) lo hi s =
      ∑ x ∈ Finset.range X, G x := by
    intro X hX
    unfold dot8
    rw [sumR_eq_sum']
    have h1 : ∀ j ∈ Finset.range 256,
        (cmTabFB ρ lam (((lo ++ cubePtF 8 j ++ hi).take 22).take 16) X 17).getD 0 0 * s.getD j 0 =
        ∑ x ∈ Finset.range X, ∑ l ∈ Finset.range 17, eqAtF ρ x * eqAtF lam l *
          (eqAtF lo ((17 * x + l) % 256) * ((if (17 * x + l) / 256 = j then 1 else 0) * s.getD j 0)) := by
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have ht22 : ((lo ++ cubePtF 8 j ++ hi).take 22).take 16 = lo ++ cubePtF 8 j := by
        rw [List.take_take, show min 16 22 = 16 by norm_num,
          List.take_left' (by simp [hlo, cubePtF_length])]
      rw [ht22, cmTabFB_zero, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hx' := Finset.mem_range.mp hx
      have hl' := Finset.mem_range.mp hl
      rw [eqAtF_append, hlo, show (2 ^ 8 : ℕ) = 256 by norm_num, cubePtF_eq_bitsF,
        eqAtF_bitsF_lt hj' (show (17 * x + l) / 256 < 2 ^ 8 by omega), eqAtF_mod lo (17 * x + l), hlo,
        show (2 ^ 8 : ℕ) = 256 by norm_num]
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hx' := Finset.mem_range.mp hx
    have hl' := Finset.mem_range.mp hl
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_range]
    rw [ite_eq_left (show (17 * x + l) / 256 < 256 by omega)]
  rw [dot8_add, dot8_add, hS 3072 le_rfl, hS 3009 (by norm_num), hS 1 (by norm_num),
    ← Finset.sum_range_add_sum_Ico G (show 3009 ≤ 3072 by norm_num)]
  have hcanc : ∀ a b : FE2, a + b + a = b := fun a b => by
    rw [add_comm a b, add_assoc, fe2_add_self', add_zero]
  rw [hcanc, Finset.sum_range_one, Finset.sum_Ico_eq_sum_range, show (3072 - 3009 : ℕ) = 63 by norm_num,
    add_comm]
  unfold cLinkCDot8
  dsimp only
  have hrow : ∀ x < 4096,
      m2B (m2B ((eqKernelAFB (ρ.take 6)).getD (x % 64) 0) ((eqKernelAFB (ρ.drop 6)).getD (x / 64) 0))
        (sumRangeFE2 17 fun l => m2B ((Array.ofFn (n := 17) fun l : Fin 17 => eqAtFB lam l.1).getD l 0)
          (m2B ((eqKernelAFB lo).getD ((17 * x + l) % 256) 0) (s.toArray.getD ((17 * x + l) / 256) 0))) = G x := by
    intro x hx
    have hρx : (eqKernelAFB (ρ.take 6)).getD (x % 64) 0 * (eqKernelAFB (ρ.drop 6)).getD (x / 64) 0 = eqAtF ρ x := by
      have hsp := eqSp_eq ρ x
      unfold eqSp at hsp
      have hcond : 6 ≤ ρ.length ∧ x < 2 ^ ρ.length := ⟨by omega, by rw [hρ]; omega⟩
      simp only [hcond, and_self, ↓reduceIte] at hsp
      rw [eqKernelAFB_eq, eqKernelAFB_eq, hsp]
    rw [m2B_mul, m2B_mul, hρx, sumRangeFE2_eq, hG]
    dsimp only
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl' := Finset.mem_range.mp hl
    rw [m2B_mul, m2B_mul, getD_ofFn 17 _ 0 l hl', eqAtFB_eq,
      eqKernelAFB_getD_lt lo ((17 * x + l) % 256) (by rw [hlo]; omega), getD_toArray]
    ring
  rw [hrow 0 (by norm_num), sumRangeFE2_eq]
  refine congrArg (G 0 + ·) (Finset.sum_congr rfl fun k hk => ?_)
  exact hrow (3009 + k) (by have := Finset.mem_range.mp hk; omega)

/-! ### `cLinkPDot8`, `cLinkMDot8` (Y1, `d2`): A' single pass over `yStoreIvs`, B' the eight row blocks (both on
`SP`/`Y` cells: the pushed part); C' cell by cell, D (stream and `X` cells) -/

def cLinkPDot8 (kc lo hi : List FE2) (hiTab : Array FE2) (s : List FE2) (sA : Array FE2) : FE2 :=
  let tA := if (kc.take 13).length = 13 then
      contShiftDot53 yStoreIvs (kc.take 13) (fun v => (laneSFB (kc.drop 13) [] 200 25 9 0).f v) lo hi sA
    else
      split53Dot8 (fun u => contShiftIvB yStoreIvs (kc.take 13) u)
        (fun v => (laneSFB (kc.drop 13) [] 200 25 9 0).f v) lo hi sA
  let tB := (linkBlocks.map fun b => m2B (eqAtFB ((kc.take 13).drop b.2) b.1)
    (laneDot8Safe (kc.drop 13) (blkPtF (kc.take 13) b.1 b.2) 0 25 9 lo hi hiTab s sA)).sum
  tA + tB

theorem cLinkPDot8_eq (kc lo hi : List FE2) (hiTab : Array FE2) (s : List FE2)
    (hlo : lo.length = 8) (hhi : hi.length = 6) (hhiTab : hiTab = eqKernelAFB hi) :
    cLinkPDot8 kc lo hi hiTab s s.toArray = dot8 (cLinkPFB kc) lo hi s := by
  unfold cLinkPDot8 cLinkPFB
  dsimp only
  have hA : (if (kc.take 13).length = 13 then
        contShiftDot53 yStoreIvs (kc.take 13) (fun v => (laneSFB (kc.drop 13) [] 200 25 9 0).f v) lo hi s.toArray
      else
        split53Dot8 (fun u => contShiftIvB yStoreIvs (kc.take 13) u)
          (fun v => (laneSFB (kc.drop 13) [] 200 25 9 0).f v) lo hi s.toArray) =
      dot8 (fun x => m2B (contShiftIvB yStoreIvs (kc.take 13) (x.take 13))
        ((laneSFB (kc.drop 13) [] 200 25 9 0).f (x.drop 13))) lo hi s := by
    split_ifs with h13
    · rw [contShiftDot53_eq yStoreIvs mem_ivRows_yStoreIvs_lt _ _ lo hi s h13 hlo,
        split53Dot8_eq _ _ lo hi s hlo hhi]
    · exact split53Dot8_eq _ _ lo hi s hlo hhi
  have hB : (linkBlocks.map fun b => m2B (eqAtFB ((kc.take 13).drop b.2) b.1)
        (laneDot8Safe (kc.drop 13) (blkPtF (kc.take 13) b.1 b.2) 0 25 9 lo hi hiTab s s.toArray)).sum =
      dot8 (fun x => (linkBlocks.map fun b => m2B (eqAtFB ((kc.take 13).drop b.2) b.1)
        ((laneSFB (kc.drop 13) (blkPtF (kc.take 13) b.1 b.2) 0 25 9 0).f x)).sum) lo hi s := by
    rw [dot8_list_sum]
    refine congrArg List.sum (List.map_congr_left fun b _ => ?_)
    rw [dot8_m2B_left, laneDot8Safe_eq _ _ _ _ _ 0 lo hi hiTab s hlo hhi hhiTab]
  rw [hA, hB, ← dot8_add]

def cLinkMDot8 (kc lo hi : List FE2) (hiTab : Array FE2) (s : List FE2) (sA : Array FE2) : FE2 :=
  let tC := m2B (halfSelHi (kc.take 13) hi)
    (if (kc.take 13).length = 13 then cLinkCDot8 ((kc.take 13).take 12) (kc.drop 13) lo sA
      else cmTabDot8 ((kc.take 13).take 12) (kc.drop 13) lo 3072 17 sA +
        cmTabDot8 ((kc.take 13).take 12) (kc.drop 13) lo 3009 17 sA +
        cmTabDot8 ((kc.take 13).take 12) (kc.drop 13) lo 1 17 sA)
  let tD := m2B (selXF 10 ((kc.take 13).take 12))
    (laneDot8Safe (kc.drop 13) ((kc.take 13).take 10 ++ [(kc.take 13).getD 12 0]) 928 17 11 lo hi hiTab s sA)
  tC + tD

theorem cLinkMDot8_eq (kc lo hi : List FE2) (hiTab : Array FE2) (s : List FE2)
    (hlo : lo.length = 8) (hhi : hi.length = 6) (hhiTab : hiTab = eqKernelAFB hi) :
    cLinkMDot8 kc lo hi hiTab s s.toArray = dot8 (cLinkMFB kc) lo hi s := by
  unfold cLinkMDot8 cLinkMFB
  dsimp only
  have hC : m2B (halfSelHi (kc.take 13) hi)
        (if (kc.take 13).length = 13 then cLinkCDot8 ((kc.take 13).take 12) (kc.drop 13) lo s.toArray
          else cmTabDot8 ((kc.take 13).take 12) (kc.drop 13) lo 3072 17 s.toArray +
            cmTabDot8 ((kc.take 13).take 12) (kc.drop 13) lo 3009 17 s.toArray +
            cmTabDot8 ((kc.take 13).take 12) (kc.drop 13) lo 1 17 s.toArray) =
      dot8 (fun x => m2B (halfSelFB (kc.take 13) x)
        ((cmTabFB ((kc.take 13).take 12) (kc.drop 13) ((x.take 22).take 16) 3072 17).getD 0 0 +
          (cmTabFB ((kc.take 13).take 12) (kc.drop 13) ((x.take 22).take 16) 3009 17).getD 0 0 +
          (cmTabFB ((kc.take 13).take 12) (kc.drop 13) ((x.take 22).take 16) 1 17).getD 0 0)) lo hi s := by
    rw [dot8_halfSel _ _ lo hi s hlo hhi]
    refine congrArg (m2B (halfSelHi (kc.take 13) hi)) ?_
    split_ifs with h13
    · exact cLinkCDot8_eq _ _ lo hi s (by simp [h13]) hlo hhi
    · rw [dot8_add, dot8_add, cmTabDot8_eq _ _ lo hi s 3072 17 hlo hhi,
        cmTabDot8_eq _ _ lo hi s 3009 17 hlo hhi, cmTabDot8_eq _ _ lo hi s 1 17 hlo hhi]
  have hD : m2B (selXF 10 ((kc.take 13).take 12))
      (laneDot8Safe (kc.drop 13) ((kc.take 13).take 10 ++ [(kc.take 13).getD 12 0]) 928 17 11 lo hi hiTab s s.toArray) =
      dot8 (fun x => m2B (selXF 10 ((kc.take 13).take 12))
        ((laneSFB (kc.drop 13) ((kc.take 13).take 10 ++ [(kc.take 13).getD 12 0]) 928 17 11 0).f x)) lo hi s := by
    rw [dot8_m2B_left, laneDot8Safe_eq _ _ _ _ _ 0 lo hi hiTab s hlo hhi hhiTab]
  rw [hC, hD, ← dot8_add]

/-- **Claim 4 on the committed stack at the terminal dot product** (`cLinkDFB`): the `SP`/`Y` kernels on the pushed
final polynomial (`sP`, `sPA` = `pushSA sA`), the stream and `X` kernels on the polynomial itself. -/
def cLinkDot8D (kc lo hi : List FE2) (hiTab : Array FE2) (s sP : List FE2) (sA sPA : Array FE2) : FE2 :=
  cLinkPDot8 kc lo hi hiTab sP sPA + cLinkMDot8 kc lo hi hiTab s sA

theorem cLinkDot8D_eq (kc lo hi : List FE2) (hiTab : Array FE2) (s : List FE2)
    (hlo : lo.length = 8) (hhi : hi.length = 6) (hhiTab : hiTab = eqKernelAFB hi) :
    cLinkDot8D kc lo hi hiTab s (pushSA s.toArray).toList s.toArray (pushSA s.toArray) =
      dot8 (cLinkDFB kc).f lo hi s := by
  have hP := cLinkPDot8_eq kc lo hi hiTab (pushSA s.toArray).toList hlo hhi hhiTab
  rw [toArr_toList (pushSA s.toArray)] at hP
  have hsum : dot8 (cLinkDFB kc).f lo hi s =
      dot8 (pushF (cLinkPFB kc)) lo hi s + dot8 (cLinkMFB kc) lo hi s :=
    dot8_add (pushF (cLinkPFB kc)) (cLinkMFB kc) lo hi s
  rw [hsum, dot8_pushF _ lo hi s hlo, ← hP, ← cLinkMDot8_eq kc lo hi hiTab s hlo hhi hhiTab]
  rfl

/-! ### `cOutPDot8`, `cOutMDot8` (Y1, `d2`): T1 the old 13 + 9 split, T2 five row blocks of `Y`, T3 the shifted `S0`
(all on `SP`/`Y` cells: the pushed part); T4 the messages (stream cells) -/

def cOutPDot8 (r sl lo hi : List FE2) (hiTab lwTab : Array FE2) (s : List FE2) (sA : Array FE2) : FE2 :=
  if r.length = 13 then
    let wt : ℕ → FE2 := fun l => lwTab.getD l 0
    let e7 := eqAtFB (sl.take 3) 7
    let t1 := split53Dot8 (fun u => eqPtFB r u)
      (fun v => VBMulti.midWt9FB (sl.take 3) (sl.drop 3) (v.take 9)) lo hi sA
    let t2 := laneWDot8 wt r 200 25 9 lo hi hiTab s sA +
      (m2B (eqAtFB (r.drop 6) 47) (laneWDot8 wt (blkPtF r 47 6) 200 25 9 lo hi hiTab s sA) +
        m2B (eqAtFB (r.drop 10) 3) (laneWDot8 wt (blkPtF r 3 10) 200 25 9 lo hi hiTab s sA) +
       (m2B (eqAtFB (r.drop 6) 111) (laneWDot8 wt (blkPtF r 111 6) 200 25 9 lo hi hiTab s sA) +
        m2B (eqAtFB (r.drop 10) 7) (laneWDot8 wt (blkPtF r 7 10) 200 25 9 lo hi hiTab s sA)))
    let t3 := contShiftDot53R yVirtIvs r (fun v => laneXYFB (sl.drop 3) [] 0 25 9 v) lo hi sA
    t1 + m2B e7 t2 + m2B e7 t3
  else dot8 (cOutPFB r sl) lo hi s

theorem cOutPDot8_eq (r sl lo hi : List FE2) (hiTab lwTab : Array FE2) (s : List FE2)
    (hlo : lo.length = 8) (hhi : hi.length = 6) (hhiTab : hiTab = eqKernelAFB hi)
    (hlw : lwTab = Array.ofFn (n := 25) fun l : Fin 25 => lwFB (sl.drop 3) l.1) :
    cOutPDot8 r sl lo hi hiTab lwTab s s.toArray = dot8 (cOutPFB r sl) lo hi s := by
  subst hlw
  unfold cOutPDot8
  split_ifs with hr
  · unfold cOutPFB
    dsimp only
    have hwt : ∀ l < 25, (Array.ofFn (n := 25) fun l : Fin 25 => lwFB (sl.drop 3) l.1).getD l 0 =
        lwFB (sl.drop 3) l := fun l hl => getD_ofFn 25 _ 0 l hl
    have hlane : ∀ p : List FE2,
        laneWDot8 (fun l => (Array.ofFn (n := 25) fun l : Fin 25 => lwFB (sl.drop 3) l.1).getD l 0) p 200 25 9
          lo hi hiTab s s.toArray = dot8 (fun x => laneXYFB (sl.drop 3) p 200 25 9 x) lo hi s := fun p =>
      laneWDot8_eq _ (lwFB (sl.drop 3)) p 200 25 9 lo hi hiTab s hlo hhi hhiTab hwt
    have h1 : split53Dot8 (fun u => eqPtFB r u)
          (fun v => VBMulti.midWt9FB (sl.take 3) (sl.drop 3) (v.take 9)) lo hi s.toArray =
        dot8 (fun x => m2B (eqPtFB r (x.take r.length))
          (VBMulti.midWt9FB (sl.take 3) (sl.drop 3) ((x.drop r.length).take 9))) lo hi s := by
      rw [split53Dot8_eq _ _ lo hi s hlo hhi, hr]
    have h3 : contShiftDot53R yVirtIvs r (fun v => laneXYFB (sl.drop 3) [] 0 25 9 v) lo hi s.toArray =
        dot8 (fun x => m2B (contShiftIvB yVirtIvs (x.take 13) r) (laneXYFB (sl.drop 3) [] 0 25 9 (x.drop 13)))
          lo hi s := by
      rw [contShiftDot53R_eq yVirtIvs mem_ivRows_yVirtIvs_lt r _ lo hi s hr hlo]
      exact split53Dot8_eq _ _ lo hi s hlo hhi
    rw [dot8_add, dot8_add, dot8_m2B_left, dot8_m2B_left, ← h1, ← h3,
      dot8_add, dot8_add, dot8_add, dot8_add, dot8_m2B_left, dot8_m2B_left, dot8_m2B_left, dot8_m2B_left,
      ← hlane r, ← hlane (blkPtF r 47 6), ← hlane (blkPtF r 3 10), ← hlane (blkPtF r 111 6),
      ← hlane (blkPtF r 7 10)]
  · rfl

def cOutMDot8 (r sl lo hi : List FE2) (lwTab : Array FE2) (sA : Array FE2) : FE2 :=
  m2B (eqAtFB (sl.take 3) 7)
    (m2B (halfSelHi r hi) (cOutT4Dot8 (r.take 12) (fun l => lwTab.getD l 0) lo sA))

theorem cOutMDot8_eq (r sl lo hi : List FE2) (lwTab : Array FE2) (s : List FE2)
    (hlo : lo.length = 8) (hhi : hi.length = 6)
    (hlw : lwTab = Array.ofFn (n := 25) fun l : Fin 25 => lwFB (sl.drop 3) l.1) :
    cOutMDot8 r sl lo hi lwTab s.toArray = dot8 (cOutMFB r sl) lo hi s := by
  subst hlw
  unfold cOutMDot8 cOutMFB
  have hwt : ∀ l < 25, (Array.ofFn (n := 25) fun l : Fin 25 => lwFB (sl.drop 3) l.1).getD l 0 =
      lwFB (sl.drop 3) l := fun l hl => getD_ofFn 25 _ 0 l hl
  have h4 : m2B (halfSelHi r hi) (cOutT4Dot8 (r.take 12)
        (fun l => (Array.ofFn (n := 25) fun l : Fin 25 => lwFB (sl.drop 3) l.1).getD l 0) lo s.toArray) =
      dot8 (fun x => m2B (halfSelFB r x) (sumRangeFE2 17 fun l => m2B (lwFB (sl.drop 3) l)
        ((cmTabFB (r.take 12) (bitsF (17 + l) 6) ((x.take 22).take 16) 3008 64).getD 0 0))) lo hi s := by
    rw [dot8_halfSel _ _ lo hi s hlo hhi, dot8_sumRangeFE2, cOutT4Dot8_eq]
    refine congrArg (m2B (halfSelHi r hi)) (sumRangeFE2_congr 17 _ _ fun l hl => ?_)
    rw [dot8_m2B_left, hwt l (by omega), cmTabDot8_eq _ _ lo hi s 3008 64 hlo hhi]
  rw [dot8_m2B_left, ← h4]

/-- **Claim 2 on the committed stack at the terminal dot product** (`cOutDFB`): the `SP`/`Y` kernels on the pushed
final polynomial (`sP`, `sPA` = `pushSA sA`), the message kernel on the polynomial itself. -/
def cOutDot8D (r sl lo hi : List FE2) (hiTab : Array FE2) (sP : List FE2) (sA sPA : Array FE2) : FE2 :=
  let lwTab := Array.ofFn (n := 25) fun l : Fin 25 => lwFB (sl.drop 3) l.1
  cOutPDot8 r sl lo hi hiTab lwTab sP sPA + cOutMDot8 r sl lo hi lwTab sA

theorem cOutDot8D_eq (r sl lo hi : List FE2) (hiTab : Array FE2) (s : List FE2) (v : FE2)
    (hlo : lo.length = 8) (hhi : hi.length = 6) (hhiTab : hiTab = eqKernelAFB hi) :
    cOutDot8D r sl lo hi hiTab (pushSA s.toArray).toList s.toArray (pushSA s.toArray) =
      dot8 (cOutDFB r sl v).f lo hi s := by
  have hP := cOutPDot8_eq r sl lo hi hiTab _ (pushSA s.toArray).toList hlo hhi hhiTab rfl
  rw [toArr_toList (pushSA s.toArray)] at hP
  have hsum : dot8 (cOutDFB r sl v).f lo hi s =
      dot8 (pushF (cOutPFB r sl)) lo hi s + dot8 (cOutMFB r sl) lo hi s :=
    dot8_add (pushF (cOutPFB r sl)) (cOutMFB r sl) lo hi s
  rw [hsum, dot8_pushF _ lo hi s hlo, ← hP, ← cOutMDot8_eq r sl lo hi _ s hlo hhi rfl]
  rfl

/-! ### `regTotalDot8`: static pre-split region list + O(1) `l ≤ 8` fast path -/

def regPieceListB (Ti : TInst6) (s : YSrc) (t : ℕ) : List (YSrc × YReg × ℕ) :=
  (Ti.lay.yregs.filter fun reg => reg.src == s).flatMap fun reg =>
    (regSplitB s t reg).filterMap fun p =>
      match NodeB.vB t (PhB.pW Ti s p.base) with
      | none => none
      | some wb => some (s, p, wb)

def regAllPiecesB (Ti : TInst6) (t : ℕ) : List (YSrc × YReg × ℕ) :=
  regPieceListB Ti .com t ++ regPieceListB Ti .sflat t ++
    regPieceListB Ti .sigma t ++ regPieceListB Ti .ks t

/-- Deployed Shape-B active region pieces for copy 0 and copy 1, computed once at start-up. -/
def baseAllPiecesB0 : List (YSrc × YReg × ℕ) := regAllPiecesB base6.Ti 0
def baseAllPiecesB1 : List (YSrc × YReg × ℕ) := regAllPiecesB base6.Ti 1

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
  subst ha
  exact wPre_pow2_eqPtFB a b hb.symm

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

private theorem pieceDot8_pc_eq (t : ℕ) (ry lo hi s : List FE2) (hlo : lo.length = 8) (hhi : hi.length = 6)
    (e : YSrc × YReg × ℕ) (hwb : wB base6.Ti e.1 t e.2.1.base = e.2.2)
    (hal : e.2.1.log ≤ ry.length ∧ e.2.1.log ≤ 22 ∧ e.2.1.base % 2 ^ e.2.1.log = 0 ∧ e.2.2 % 2 ^ e.2.1.log = 0) :
    m2B (eqAtFB (ry.drop e.2.1.log) (e.2.1.base / 2 ^ e.2.1.log))
      (pcDot8 (ry.take e.2.1.log ++ bitsF (e.2.2 / 2 ^ e.2.1.log) (22 - e.2.1.log)) lo hi s.toArray) =
      dot8 (fun X => regTermF ry X (wB base6.Ti e.1 t) e.2.1) lo hi s := by
  obtain ⟨hry, hl22, hbmod, hwbmod⟩ := hal
  have hlen : (ry.take e.2.1.log ++ bitsF (e.2.2 / 2 ^ e.2.1.log) (22 - e.2.1.log)).length = 22 := by
    simp [bitsF_length, hry, hl22]
  rw [m2B_mul, eqAtFB_eq, pcDot8_eq _ lo hi s hlen hlo hhi, ← dot8_mul_left]
  refine dot8_congr fun j _ => ?_
  have hXlen : (lo ++ cubePtF 8 j ++ hi).length = 22 := by simp [hlo, hhi, cubePtF_length]
  unfold regTermF
  have hcond : e.2.1.log ≤ ry.length ∧ e.2.1.log ≤ (lo ++ cubePtF 8 j ++ hi).length ∧
      e.2.1.base % 2 ^ e.2.1.log = 0 ∧ e.2.2 % 2 ^ e.2.1.log = 0 :=
    ⟨hry, by rw [hXlen]; exact hl22, hbmod, hwbmod⟩
  simp only [hwb, hcond, and_self, ↓reduceIte]
  have htake : (ry.take e.2.1.log).length = e.2.1.log := by simp [hry]
  have hXtake : ((lo ++ cubePtF 8 j ++ hi).take e.2.1.log).length = e.2.1.log := by
    rw [List.length_take, hXlen]; omega
  have hXdrop : ((lo ++ cubePtF 8 j ++ hi).drop e.2.1.log).length = 22 - e.2.1.log := by
    rw [List.length_drop, hXlen]
  have hwpre : (wPre (ry.take e.2.1.log) ((lo ++ cubePtF 8 j ++ hi).take e.2.1.log) (2 ^ e.2.1.log)).1 =
      eqPtFB (ry.take e.2.1.log) ((lo ++ cubePtF 8 j ++ hi).take e.2.1.log) :=
    wPre_pow2_eqPtFB' e.2.1.log _ _ htake hXtake
  rw [hwpre, eqAtF_eq_eqPtFB_bitsF' ((lo ++ cubePtF 8 j ++ hi).drop e.2.1.log), hXdrop]
  have hcat : eqPtFB (ry.take e.2.1.log ++ bitsF (e.2.2 / 2 ^ e.2.1.log) (22 - e.2.1.log))
      (lo ++ cubePtF 8 j ++ hi) =
      eqPtFB (ry.take e.2.1.log) ((lo ++ cubePtF 8 j ++ hi).take e.2.1.log) *
      eqPtFB (bitsF (e.2.2 / 2 ^ e.2.1.log) (22 - e.2.1.log)) ((lo ++ cubePtF 8 j ++ hi).drop e.2.1.log) := by
    have hsp := eqPtFB_append (ry.take e.2.1.log ++ bitsF (e.2.2 / 2 ^ e.2.1.log) (22 - e.2.1.log))
      ((lo ++ cubePtF 8 j ++ hi).take e.2.1.log) ((lo ++ cubePtF 8 j ++ hi).drop e.2.1.log)
      (by rw [hlen, hXtake]; exact hl22)
    rw [List.take_append_drop, hXtake, List.take_left' htake, List.drop_left' htake] at hsp
    exact hsp
  rw [hcat]
  ring

/-! ### Eq kernels for the region pieces, built once per proof -/

/-- The eq kernels a region piece reads (`regTabsOf`): `ok` says that `ry` has 21 coordinates and `lo` has 8;
`ryMid[l - 6]` is the kernel of `ry`'s coordinates `l … 13` (`l = 6 … 13`), `ryHi` that of its coordinates `14 … 20`,
`loT[l - 6]` that of `lo`'s coordinates `l … 7` (`l = 6, 7, 8`). -/
structure RegTabs where
  ok : Bool
  ryMid : Array (Array FE2)
  ryHi : Array FE2
  loT : Array (Array FE2)

/-- The tables of the region point `ry` and of the low coordinates `lo`, built once per proof. -/
def regTabsOf (ry lo : List FE2) : RegTabs :=
  { ok := ry.length == 21 && lo.length == 8
    ryMid := ((List.range 8).map fun k => eqKernelAFB ((ry.drop (6 + k)).take (8 - k))).toArray
    ryHi := eqKernelAFB (ry.drop 14)
    loT := ((List.range 3).map fun k => eqKernelAFB (lo.drop (6 + k))).toArray }

private theorem getD_range_map_toArray {α : Type} (n : ℕ) (f : ℕ → α) (d : α) (k : ℕ) (hk : k < n) :
    (((List.range n).map f).toArray).getD k d = f k := by
  rw [Array.getD_eq_getD_getElem?]
  simp [hk]

private theorem eqKernelAFB_getD_mod (p : List FE2) (n k : ℕ) (hk : p.length = k) :
    (eqKernelAFB p).getD (n % 2 ^ k) 0 = eqAtF p n := by
  subst hk
  rw [eqKernelAFB_eq, eqKernelAF_getD, if_pos (Nat.mod_lt _ (Nat.two_pow_pos _)), ← eqAtF_mod]

/-- `eqAtFB (ry.drop l) (base / 2 ^ l)` for a piece of `2 ^ l` words at `base`: for `6 ≤ l ≤ 13` (and 21 coordinates)
one product of two table entries (bits `l … 13` and `14 … 20` of `base`), else the direct product. -/
@[inline] def ryEqT (T : RegTabs) (ry : List FE2) (l base : ℕ) : FE2 :=
  if T.ok && (decide (6 ≤ l) && decide (l ≤ 13)) then
    m2B ((T.ryMid.getD (l - 6) #[]).getD (base % 16384 / 2 ^ l) 0) (T.ryHi.getD (base / 16384 % 128) 0)
  else eqAtFB (ry.drop l) (base / 2 ^ l)

/-- `eqAtFB (lo.drop l) (wb / 2 ^ l)`: for `l = 6, 7, 8` (and 8 coordinates) a table entry (bits `l … 7` of `wb`). -/
@[inline] def loEqT (T : RegTabs) (lo : List FE2) (l wb : ℕ) : FE2 :=
  if T.ok && (decide (6 ≤ l) && decide (l ≤ 8)) then (T.loT.getD (l - 6) #[]).getD (wb % 256 / 2 ^ l) 0
  else eqAtFB (lo.drop l) (wb / 2 ^ l)

theorem ryEqT_eq (ry lo : List FE2) (T : RegTabs) (hT : T = regTabsOf ry lo) (l base : ℕ) :
    ryEqT T ry l base = eqAtFB (ry.drop l) (base / 2 ^ l) := by
  subst hT
  unfold ryEqT
  split_ifs with h
  · simp only [regTabsOf, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨hry, _⟩, h6, h13⟩ := h
    have hk : l - 6 < 8 := by omega
    have hmid : (regTabsOf ry lo).ryMid.getD (l - 6) #[] = eqKernelAFB ((ry.drop l).take (14 - l)) := by
      show (((List.range 8).map fun k => eqKernelAFB ((ry.drop (6 + k)).take (8 - k))).toArray).getD (l - 6) #[] = _
      rw [getD_range_map_toArray 8 _ _ _ hk, show 6 + (l - 6) = l by omega, show 8 - (l - 6) = 14 - l by omega]
    have hA : ((ry.drop l).take (14 - l)).length = 14 - l := by
      rw [List.length_take, List.length_drop, hry]; omega
    have hB : (ry.drop 14).length = 7 := by rw [List.length_drop, hry]
    have hsplit : ry.drop l = (ry.drop l).take (14 - l) ++ ry.drop 14 := by
      have h1 : (ry.drop l).drop (14 - l) = ry.drop 14 := by
        rw [List.drop_drop]; congr 1; omega
      rw [← h1, List.take_append_drop]
    have h16 : (16384 : ℕ) = 2 ^ l * 2 ^ (14 - l) := by
      rw [← pow_add, show l + (14 - l) = 14 by omega]; norm_num
    have hi1 : base % 16384 / 2 ^ l = base / 2 ^ l % 2 ^ (14 - l) := by
      rw [h16, Nat.mod_mul_right_div_self]
    have hi2 : base / 16384 = base / 2 ^ l / 2 ^ (14 - l) := by
      rw [h16, Nat.div_div_eq_div_mul]
    rw [m2B_mul, eqAtFB_eq]
    conv_rhs => rw [hsplit, eqAtF_append, hA]
    rw [hmid, hi1, eqKernelAFB_getD_mod _ _ _ hA]
    congr 1
    show (eqKernelAFB (ry.drop 14)).getD (base / 16384 % 128) 0 = _
    rw [hi2, show (128 : ℕ) = 2 ^ 7 by norm_num, eqKernelAFB_getD_mod _ _ _ hB]
  · rfl

theorem loEqT_eq (ry lo : List FE2) (T : RegTabs) (hT : T = regTabsOf ry lo) (l wb : ℕ) :
    loEqT T lo l wb = eqAtFB (lo.drop l) (wb / 2 ^ l) := by
  subst hT
  unfold loEqT
  split_ifs with h
  · simp only [regTabsOf, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨_, hlo⟩, h6, h8⟩ := h
    have hk : l - 6 < 3 := by omega
    have htab : (regTabsOf ry lo).loT.getD (l - 6) #[] = eqKernelAFB (lo.drop l) := by
      show (((List.range 3).map fun k => eqKernelAFB (lo.drop (6 + k))).toArray).getD (l - 6) #[] = _
      rw [getD_range_map_toArray 3 _ _ _ hk, show 6 + (l - 6) = l by omega]
    have hA : (lo.drop l).length = 8 - l := by rw [List.length_drop, hlo]
    have h256 : (256 : ℕ) = 2 ^ l * 2 ^ (8 - l) := by
      rw [← pow_add, show l + (8 - l) = 8 by omega]; norm_num
    have hi1 : wb % 256 / 2 ^ l = wb / 2 ^ l % 2 ^ (8 - l) := by
      rw [h256, Nat.mod_mul_right_div_self]
    rw [htab, hi1, eqKernelAFB_getD_mod _ _ _ hA, eqAtFB_eq]
  · rfl

def pieceDot8 (t : ℕ) (ry lo hi : List FE2) (hiTab eqPre : Array FE2) (lad : Array (Array FE2)) (T : RegTabs)
    (s : List FE2) (sA : Array FE2) (e : YSrc × YReg × ℕ) : FE2 :=
  let src := e.1; let p := e.2.1; let wb := e.2.2; let l := p.log
  if l ≤ ry.length ∧ l ≤ 22 ∧ p.base % 2 ^ l = 0 ∧ wb % 2 ^ l = 0 then
    if l ≤ 8 then
      let q := wb / 65536
      let eHi := if q < 64 then hiTab.getD q 0 else eqAtFB hi q
      m2B (m2B (ryEqT T ry l p.base)
               (m2B (eqPre.getD l 0) (loEqT T lo l wb)))
          (m2B eHi (sA.getD ((wb / 256) % 256) 0))
    else if l ≤ 16 then
      let q := wb / 65536
      let eHi := if q < 64 then hiTab.getD q 0 else eqAtFB hi q
      let fl := lad.getD (l - 8) #[]
      m2B (m2B (ryEqT T ry l p.base) (eqPre.getD 8 0))
          (m2B eHi (fl.getD ((wb / 2 ^ l) % 2 ^ (16 - l)) 0))
    else
      m2B (eqAtFB (ry.drop l) (p.base / 2 ^ l))
        (pcDot8 (ry.take l ++ bitsF (wb / 2 ^ l) (22 - l)) lo hi sA)
  else
    dot8 (fun X => regTermF ry X (wB base6.Ti src t) p) lo hi s

theorem pieceDot8_eq (t : ℕ) (ry lo hi : List FE2) (hiTab eqPre : Array FE2) (lad : Array (Array FE2))
    (T : RegTabs) (s : List FE2) (hlo : lo.length = 8) (hhi : hi.length = 6)
    (hhiTab : hiTab = eqKernelAFB hi)
    (heqPre : eqPre = (eqPreGo ry lo 1).toArray)
    (hlad : lad = (foldLadderGo ((ry.drop 8).take 8) 128 s.toArray).toArray)
    (hT : T = regTabsOf ry lo)
    (e : YSrc × YReg × ℕ) (hwb : wB base6.Ti e.1 t e.2.1.base = e.2.2) :
    pieceDot8 t ry lo hi hiTab eqPre lad T s s.toArray e =
      dot8 (fun X => regTermF ry X (wB base6.Ti e.1 t) e.2.1) lo hi s := by
  unfold pieceDot8
  dsimp only
  simp only [ryEqT_eq ry lo T hT, loEqT_eq ry lo T hT]
  by_cases hal : e.2.1.log ≤ ry.length ∧ e.2.1.log ≤ 22 ∧ e.2.1.base % 2 ^ e.2.1.log = 0 ∧ e.2.2 % 2 ^ e.2.1.log = 0
  · simp only [hal, and_self, ↓reduceIte]
    by_cases hl8 : e.2.1.log ≤ 8
    · simp only [hl8, ↓reduceIte]
      obtain ⟨hry, hl22, hbmod, hwbmod⟩ := hal
      have hXlen : ∀ j, (lo ++ cubePtF 8 j ++ hi).length = 22 := fun j => by simp [hlo, hhi, cubePtF_length]
      have hterm : ∀ j < 256,
          regTermF ry (lo ++ cubePtF 8 j ++ hi) (wB base6.Ti e.1 t) e.2.1 =
            eqAtF (ry.drop e.2.1.log) (e.2.1.base / 2 ^ e.2.1.log) *
            (eqPtFB (ry.take e.2.1.log) (lo.take e.2.1.log) * eqAtF (lo.drop e.2.1.log) (e.2.2 / 2 ^ e.2.1.log)) *
            (eqAtF hi (e.2.2 / 65536) * (if j = (e.2.2 / 256) % 256 then (1 : FE2) else 0)) := by
        intro j hj
        unfold regTermF
        have hcond : e.2.1.log ≤ ry.length ∧ e.2.1.log ≤ (lo ++ cubePtF 8 j ++ hi).length ∧
            e.2.1.base % 2 ^ e.2.1.log = 0 ∧ e.2.2 % 2 ^ e.2.1.log = 0 :=
          ⟨hry, by rw [hXlen j]; exact hl22, hbmod, hwbmod⟩
        simp only [hwb, hcond, and_self, ↓reduceIte]
        have htake : (lo ++ cubePtF 8 j ++ hi).take e.2.1.log = lo.take e.2.1.log := by
          rw [List.append_assoc, List.take_append_of_le_length (by omega)]
        have hdrop : (lo ++ cubePtF 8 j ++ hi).drop e.2.1.log = lo.drop e.2.1.log ++ cubePtF 8 j ++ hi := by
          rw [List.append_assoc, List.drop_append_of_le_length (by omega), List.append_assoc]
        rw [htake, hdrop]
        have hwpre : (wPre (ry.take e.2.1.log) (lo.take e.2.1.log) (2 ^ e.2.1.log)).1 =
            eqPtFB (ry.take e.2.1.log) (lo.take e.2.1.log) :=
          wPre_pow2_eqPtFB' e.2.1.log _ _ (by simp [hry]) (by simp [hlo, hl8])
        rw [hwpre, eqAtF_append, eqAtF_append]
        have hldrop : (lo.drop e.2.1.log).length = 8 - e.2.1.log := by simp [hlo]
        have hdiv8 : e.2.2 / 2 ^ e.2.1.log / 2 ^ (lo.drop e.2.1.log).length = e.2.2 / 256 := by
          rw [hldrop, Nat.div_div_eq_div_mul, ← pow_add, show e.2.1.log + (8 - e.2.1.log) = 8 by omega]; rfl
        have hdiv16 : e.2.2 / 2 ^ e.2.1.log / 2 ^ (lo.drop e.2.1.log ++ cubePtF 8 j).length = e.2.2 / 65536 := by
          rw [List.length_append, hldrop, cubePtF_length, Nat.div_div_eq_div_mul, ← pow_add,
            show e.2.1.log + (8 - e.2.1.log + 8) = 16 by omega]; rfl
        rw [hdiv8, hdiv16, cubePtF_eq_bitsF]
        have hbit : eqAtF (bitsF j 8 : List FE2) (e.2.2 / 256) =
            if j = (e.2.2 / 256) % 256 then 1 else 0 := by
          rw [eqAtF_mod (bitsF j 8) (e.2.2 / 256), bitsF_length,
            eqAtF_bitsF_lt hj (Nat.mod_lt _ (by norm_num))]
          simp only [show (2 ^ 8 : ℕ) = 256 by norm_num, eq_comm]
        rw [hbit]
        ring
      have hePre : eqPre.getD e.2.1.log 0 = eqPtFB (ry.take e.2.1.log) (lo.take e.2.1.log) := by
        rw [heqPre, getD_toArray, getD_eqPreGo ry lo 1 e.2.1.log hry (by omega), one_mul]
      have heHi : (if e.2.2 / 65536 < 64 then hiTab.getD (e.2.2 / 65536) 0 else eqAtFB hi (e.2.2 / 65536)) =
          eqAtF hi (e.2.2 / 65536) := by
        split_ifs with hq
        · rw [hhiTab, eqKernelAFB_getD_lt hi _ (by rw [hhi]; exact hq)]
        · exact eqAtFB_eq hi _
      unfold dot8
      rw [sumR_congr' _ (fun j =>
        eqAtF (ry.drop e.2.1.log) (e.2.1.base / 2 ^ e.2.1.log) *
          (eqPtFB (ry.take e.2.1.log) (lo.take e.2.1.log) * eqAtF (lo.drop e.2.1.log) (e.2.2 / 2 ^ e.2.1.log)) *
          (eqAtF hi (e.2.2 / 65536) * (if j = (e.2.2 / 256) % 256 then (1 : FE2) else 0)) * s.getD j 0) 256
        fun j hj => by dsimp only; rw [hterm j hj]]
      rw [heHi]
      simp only [m2B_mul, eqAtFB_eq, sumR_eq_sum', getD_toArray, hePre]
      symm
      rw [Finset.sum_eq_single ((e.2.2 / 256) % 256)]
      · simp only [↓reduceIte, mul_one]; ring
      · intro j _ hne; simp [hne]
      · intro hmem; exfalso; exact hmem (Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num)))
    · simp only [hl8, ↓reduceIte]
      by_cases hl16 : e.2.1.log ≤ 16
      · simp only [hl16, ↓reduceIte]
        rw [← pieceDot8_pc_eq t ry lo hi s hlo hhi e hwb hal]
        obtain ⟨hry, hl22, _, _⟩ := hal
        set l := e.2.1.log
        set m := e.2.2 / 2 ^ l
        set k := l - 8
        set r := 16 - l
        have h22l : 22 - l = r + 6 := by omega
        have htake8 : (ry.take l ++ bitsF m (22 - l)).take 8 = ry.take 8 := by
          rw [List.take_append_of_le_length (by simp; omega), List.take_take, show min 8 l = 8 by omega]
        have hdrop16 : (ry.take l ++ bitsF m (22 - l)).drop 16 = bitsF (e.2.2 / 65536) 6 := by
          rw [List.drop_append, List.drop_eq_nil_of_le (by simp; omega), List.nil_append]
          have hlen_t : 16 - (ry.take l).length = r := by simp [hry]; omega
          rw [hlen_t, h22l, bitsF_drop, show m / 2 ^ r = e.2.2 / 65536 by
            rw [Nat.div_div_eq_div_mul, ← pow_add, show l + r = 16 by omega]; rfl]
        have hmid8 : ((ry.take l ++ bitsF m (22 - l)).drop 8).take 8 = (ry.drop 8).take k ++ bitsF m r := by
          rw [List.drop_append_of_le_length (by simp; omega), List.take_append,
            List.take_of_length_le (by simp; omega), List.drop_take]
          have hlen_d : 8 - ((ry.drop 8).take (l - 8)).length = r := by simp; omega
          rw [hlen_d, h22l, bitsF_take]
        have hePre8 : eqPre.getD 8 0 = eqPtFB (ry.take 8) lo := by
          rw [heqPre, getD_toArray, getD_eqPreGo ry lo 1 8 (by omega) (by omega), one_mul,
            List.take_of_length_le (l := lo) (by omega)]
        have heHi : (if e.2.2 / 65536 < 64 then hiTab.getD (e.2.2 / 65536) 0 else eqAtFB hi (e.2.2 / 65536)) =
            eqPtFB (bitsF (e.2.2 / 65536) 6) hi := by
          rw [← hhi, ← eqAtF_eq_eqPtFB_bitsF' hi (e.2.2 / 65536)]
          split_ifs with hq
          · rw [hhiTab, eqKernelAFB_getD_lt hi _ (by rw [hhi]; exact hq)]
          · exact eqAtFB_eq hi _
        have hlad_get : lad.getD k #[] = foldHalveN ((ry.drop 8).take k) 128 s.toArray := by
          rw [hlad, Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, ← List.getD_eq_getElem?_getD,
            getD_foldLadderGo ((ry.drop 8).take 8) 128 k s.toArray (by simp; omega),
            List.take_take, show min k 8 = k by omega]
        have hfold : mleFold8 ((ry.drop 8).take k ++ bitsF m r) s.toArray =
            (lad.getD k #[]).getD (m % 2 ^ r) 0 := by
          rw [hlad_get, mleFold8_eq, mleFoldA_eq, List.drop_zero, mleFoldB_eq]
          have hlen8 : ((ry.drop 8).take k).length + r = 8 := by simp; omega
          have hsum1 : sumR (fun j => s.getD j 0 * eqBitsF 8 j ((ry.drop 8).take k ++ bitsF m r)) (2 ^ 8) =
              sumR (fun j => s.toArray.getD j 0 * eqBitsF (((ry.drop 8).take k).length + r) j
                ((ry.drop 8).take k ++ bitsF m r)) (2 ^ (((ry.drop 8).take k).length + r)) := by
            rw [hlen8]
            exact sumR_congr' _ _ (2 ^ 8) fun j _ => by rw [getD_toArray]
          rw [hsum1, sumR_foldHalveN ((ry.drop 8).take k) r (bitsF m r) s.toArray, sumR_eqBitsF_bitsF]
          rw [show 2 ^ (((ry.drop 8).take k).length + r - 1) = 128 by rw [hlen8]; norm_num]
        unfold pcDot8
        simp only [m2B_mul]
        rw [htake8, hdrop16, hmid8, hePre8, heHi, hfold]
        ring
      · simp only [hl16, ↓reduceIte]
        exact pieceDot8_pc_eq t ry lo hi s hlo hhi e hwb hal
  · simp only [hal, ↓reduceIte]

def regTotalDot8 (ry2 lo hi : List FE2) (hiTab : Array FE2) (s : List FE2) (sA : Array FE2) : FE2 :=
  let rty := [ry2.getD yVars 0]
  let ry := ry2.take yVars
  let eqPre := (eqPreGo ry lo 1).toArray
  let lad := (foldLadderGo ((ry.drop 8).take 8) 128 sA).toArray
  let T := regTabsOf ry lo
  let s0 := baseAllPiecesB0.foldl (fun acc e => acc + pieceDot8 0 ry lo hi hiTab eqPre lad T s sA e) 0
  let s1 := baseAllPiecesB1.foldl (fun acc e => acc + pieceDot8 1 ry lo hi hiTab eqPre lad T s sA e) 0
  m2B (eqAtFB rty 0) s0 + m2B (eqAtFB rty 1) s1

theorem regTotalDot8_eq (ry2 lo hi : List FE2) (hiTab : Array FE2) (s : List FE2) (v : FE2)
    (hlo : lo.length = 8) (hhi : hi.length = 6) (hhiTab : hiTab = eqKernelAFB hi) :
    regTotalDot8 ry2 lo hi hiTab s s.toArray = dot8 (regionTotalF (regClaimBFF base6.Ti) ry2 v).f lo hi s := by
  unfold regTotalDot8 regionTotalF regClaimBFF
  dsimp only
  simp only [m2B_mul, eqAtFB_eq, foldl_add_sumF, zero_add]
  have hsum0 : (baseAllPiecesB0.map (pieceDot8 0 (ry2.take yVars) lo hi hiTab
      (eqPreGo (ry2.take yVars) lo 1).toArray (foldLadderGo (((ry2.take yVars).drop 8).take 8) 128 s.toArray).toArray
      (regTabsOf (ry2.take yVars) lo)
      s s.toArray)).sum =
      dot8 (fun X => regSumFB base6.Ti .com 0 (ry2.take yVars) X +
        regSumFB base6.Ti .sflat 0 (ry2.take yVars) X +
        regSumFB base6.Ti .sigma 0 (ry2.take yVars) X +
        regSumFB base6.Ti .ks 0 (ry2.take yVars) X) lo hi s := by
    have hmap : baseAllPiecesB0.map (pieceDot8 0 (ry2.take yVars) lo hi hiTab
        (eqPreGo (ry2.take yVars) lo 1).toArray (foldLadderGo (((ry2.take yVars).drop 8).take 8) 128 s.toArray).toArray
      (regTabsOf (ry2.take yVars) lo)
        s s.toArray) =
        baseAllPiecesB0.map (fun e => dot8 (fun X => regTermF (ry2.take yVars) X (wB base6.Ti e.1 0) e.2.1) lo hi s) :=
      List.map_congr_left fun e he => pieceDot8_eq 0 (ry2.take yVars) lo hi hiTab _ _ _ s hlo hhi hhiTab rfl rfl rfl e
        (regAllPiecesB_wb base6.Ti 0 e he)
    rw [hmap, ← dot8_list_sum]
    exact dot8_congr fun j _ => regAllPiecesB_sum base6.Ti 0 (ry2.take yVars) _
  have hsum1 : (baseAllPiecesB1.map (pieceDot8 1 (ry2.take yVars) lo hi hiTab
      (eqPreGo (ry2.take yVars) lo 1).toArray (foldLadderGo (((ry2.take yVars).drop 8).take 8) 128 s.toArray).toArray
      (regTabsOf (ry2.take yVars) lo)
      s s.toArray)).sum =
      dot8 (fun X => regSumFB base6.Ti .com 1 (ry2.take yVars) X +
        regSumFB base6.Ti .sflat 1 (ry2.take yVars) X +
        regSumFB base6.Ti .sigma 1 (ry2.take yVars) X +
        regSumFB base6.Ti .ks 1 (ry2.take yVars) X) lo hi s := by
    have hmap : baseAllPiecesB1.map (pieceDot8 1 (ry2.take yVars) lo hi hiTab
        (eqPreGo (ry2.take yVars) lo 1).toArray (foldLadderGo (((ry2.take yVars).drop 8).take 8) 128 s.toArray).toArray
      (regTabsOf (ry2.take yVars) lo)
        s s.toArray) =
        baseAllPiecesB1.map (fun e => dot8 (fun X => regTermF (ry2.take yVars) X (wB base6.Ti e.1 1) e.2.1) lo hi s) :=
      List.map_congr_left fun e he => pieceDot8_eq 1 (ry2.take yVars) lo hi hiTab _ _ _ s hlo hhi hhiTab rfl rfl rfl e
        (regAllPiecesB_wb base6.Ti 1 e he)
    rw [hmap, ← dot8_list_sum]
    exact dot8_congr fun j _ => regAllPiecesB_sum base6.Ti 1 (ry2.take yVars) _
  rw [hsum0, hsum1, ← dot8_mul_left, ← dot8_mul_left, ← dot8_add]
  exact dot8_congr fun j _ => by ring

/-! ### Fast `fWhirPBD`, `fRestBD`, `fProgBD`, `FBcBD` -/

theorem vf_bind_congr {α β : Type} (m : VF α) {f g : α → VF β} (h : ∀ a, f a = g a) :
    VF.bind m f = VF.bind m g := congrArg (VF.bind m) (funext h)

theorem vf_guard_congr {α : Type} (b : Bool) {f g : VF α} (h : f = g) :
    VF.guard b f = VF.guard b g := congrArg (VF.guard b) h

def fWhirPBD (clDot8 : List FE2 → List FE2 → List FE2 → Array FE2 → FE2) (v : FE2) : VF Bool :=
  VF.bind (fRoundsT 5771603405950538 6) fun rs0 =>
  VF.bind (fTail2 6 22 32 0 (2 ^ 64) 15 1482313335263 5 30 (posListF 23 5 30) (valsMidFB true 16 6 23 5 30 rs0)) fun o0 =>
  let α0 := alphasF 6 rs0
  let lam0 := o0.qv.getD 6 0
  let σ1 := gluedCF2 (foldsCF 6 rs0 v) o0.y o0.y' lam0 o0.cSum
  VF.bind (fRoundsT 5766185755694640 4) fun rs1 =>
  VF.bind (fTail2 4 21 32 1 (2 ^ 64) 11 17786047535697 4 22 (posListF 22 5 22) (valsMidFB false 12 4 22 5 22 rs1)) fun o1 =>
  let α1 := alphasF 4 rs1
  let lam1 := o1.qv.getD 5 0
  let σ2 := gluedCF2 (foldsCF 4 rs1 σ1) o1.y o1.y' lam1 o1.cSum
  VF.bind (fRoundsT 6008715251124900 4) fun rs2 =>
  VF.bind (fE2Reads 260) fun s =>
  VF.bind fSep fun _ =>
  VF.bind (fGrpT 15811251098380 2) fun qv2 =>
  VF.bind (fQuery 2 (posListF 21 6 17 qv2)) fun r2 => fun π tr =>
    if finRowsOKBW 4 21 6 17 8 π rs2 s qv2 r2 then
      let α2 := alphasF 4 rs2
      let lo := α1 ++ α2
      let sA := s.toArray
      let g1 := glueDot8 4 22 o1.zv lam1 (posNF 22 5 o1.qv) α2 sA
      let g0 := glueDot8 8 30 o0.zv lam0 (posNF 23 5 o0.qv) lo sA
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
    have hg1 := glueDot8_eq 4 22
      (fun y => glueFB2 15 30 (fun y' => f ((padFB (alphasF 6 rs0 ++ y')).drop 6 ++ (padFB (alphasF 6 rs0 ++ y')).take 6))
        o0.zv (o0.qv.getD 6 0) (posNF 23 5 o0.qv) (alphasF 4 rs1 ++ y))
      o1.zv (o1.qv.getD 5 0) (posNF 22 5 o1.qv) (alphasF 4 rs2) s hα2
    have hg0 := glueDot8_eq 8 30
      (fun y' => f ((padFB (alphasF 6 rs0 ++ y')).drop 6 ++ (padFB (alphasF 6 rs0 ++ y')).take 6))
      o0.zv (o0.qv.getD 6 0) (posNF 23 5 o0.qv) (alphasF 4 rs1 ++ alphasF 4 rs2) s hlo
    have hbase : directDotB (fun y => f ((padFB (alphasF 6 rs0 ++ (alphasF 4 rs1 ++ alphasF 4 rs2 ++ y))).drop 6 ++
        (padFB (alphasF 6 rs0 ++ (alphasF 4 rs1 ++ alphasF 4 rs2 ++ y))).take 6)) s 8 =
        dot8 f (alphasF 4 rs1 ++ alphasF 4 rs2) (alphasF 6 rs0) s := by
      unfold directDotB dot8
      refine sumR_congr' _ _ 256 fun j _ => ?_
      dsimp only
      have hlen22 : (alphasF 6 rs0 ++ (alphasF 4 rs1 ++ alphasF 4 rs2 ++ cubePtF 8 j)).length = 22 := by
        simp [hα0, hα1, hα2, cubePtF_length]
      rw [m2B_mul, padFB_of_len22 _ hlen22, List.drop_left' hα0, List.take_left' hα0]
    have hassoc : (fun y => glueFB2 15 30
        (fun y' => f ((padFB (alphasF 6 rs0 ++ y')).drop 6 ++ (padFB (alphasF 6 rs0 ++ y')).take 6))
        o0.zv (o0.qv.getD 6 0) (posNF 23 5 o0.qv) (alphasF 4 rs1 ++ (alphasF 4 rs2 ++ y))) =
        (fun y => glueFB2 15 30
        (fun y' => f ((padFB (alphasF 6 rs0 ++ y')).drop 6 ++ (padFB (alphasF 6 rs0 ++ y')).take 6))
        o0.zv (o0.qv.getD 6 0) (posNF 23 5 o0.qv) ((alphasF 4 rs1 ++ alphasF 4 rs2) ++ y)) :=
      funext fun y => by rw [List.append_assoc]
    have htot :
        clDot8 (alphasF 4 rs1 ++ alphasF 4 rs2) (alphasF 6 rs0) s s.toArray +
          glueDot8 8 30 o0.zv (o0.qv.getD 6 0) (posNF 23 5 o0.qv) (alphasF 4 rs1 ++ alphasF 4 rs2) s.toArray +
          glueDot8 4 22 o1.zv (o1.qv.getD 5 0) (posNF 22 5 o1.qv) (alphasF 4 rs2) s.toArray =
        directDotB (fun y => glueFB2 11 22
          (fun y1 => glueFB2 15 30
            (fun y0 => f ((padFB (alphasF 6 rs0 ++ y0)).drop 6 ++ (padFB (alphasF 6 rs0 ++ y0)).take 6))
            o0.zv (o0.qv.getD 6 0) (posNF 23 5 o0.qv) (alphasF 4 rs1 ++ y1))
          o1.zv (o1.qv.getD 5 0) (posNF 22 5 o1.qv) (alphasF 4 rs2 ++ y)) s 8 := by
      rw [hg1, hassoc, hg0, hbase, hdot _ _ _ hlo hα0]
    rw [htot]
  · rfl

theorem dot8_dotF_go (lo hi s : List FE2) :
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

private theorem batch6_dot8 (γ : FE2) (c0 c1 c2 c3 c4 c5 : FClaim) (lo hi s : List FE2) :
    dot8 (batchF γ [c0, c1, c2, c3, c4, c5]).f lo hi s =
      dotF (powersF γ 6) [dot8 c0.f lo hi s, dot8 c1.f lo hi s, dot8 c2.f lo hi s, dot8 c3.f lo hi s,
        dot8 c4.f lo hi s, dot8 c5.f lo hi s] := by
  have h0 : (0 : FE2) = dot8 (fun _ => 0) lo hi s := by unfold dot8; simp [sumR_zero']
  exact dot8_dotF_go lo hi s (powersF γ 6) [c0, c1, c2, c3, c4, c5] 0 (fun _ => 0) h0

def fCommitBD : VF ((List FE2 × FE2) × (List FE2 × FE2)) :=
  VF.bind (fCommit ((levsB P17B).getD 0 default).ht ((levsB P17B).getD 0 default).wd) fun _ =>
  VF.bind (VF.bind fSample fun _ => VF.pure ()) fun _ =>
  VF.bind (fGrp (P17B.lvl 0).gOod (2 * P17B.M - 1)) fun z =>
  VF.bind fReadF fun y => VF.bind fReadF fun y' => VF.pure ((z.take P17B.M, y), (z.drop P17B.M, y'))

def fRestBD (i : ProgB.InstB) (ev : List FE2 → FE2) (evG : FE2 → List FE2 → FE2) (pwBS : FE2 → PwFn)
    (pB : List FE2) (c0 c1 : List FE2 × FE2) : VF Bool :=
  VF.bind (VBMulti.fSpCaller6MultiRB 13) fun spR =>
  VF.bind (fE2Samples gC1 (12 + 1 + 5)) fun kc =>
  VF.bind (fTypedEndBBD i.Ti ev evG i.pwA pwBS (i.acc.1.map FE2.ofE2, FE2.ofE2 i.acc.2) pB spR.2) fun o =>
  VF.bind (fE2Sample gC1) fun μ =>
  VF.bind (fFrobRounds 6) fun rl =>
  VF.guard (decide (5 + 1 ≤ P17B.J₀)) <|
  VF.guard (decide (Params17BS.admitsT ((P17B.J₀ - 1) * P17B.L₀) Params17BS.batchT = true ∧
      Params17BS.batchT ≤ 2 ^ 64)) <|
  VF.bind (fGrpT Params17BS.batchT 0) fun v =>
  let spO := spR.1
  let sp := spBitF spO
  let w := wBitOfFB o
  let lam0 := v.getD 0 0
  let cf := frobCoefsB sp.om w.om μ rl
  let vFin := FrobK.valFoldF 64 rl (sp.v + μ * w.v)
  let clV := dotF (powersF lam0 6) [c0.2, c1.2, vFin, spO.2.2.1.cout, 0, sumF o.rv]
  let clDot8 : List FE2 → List FE2 → List FE2 → Array FE2 → FE2 := fun lo hi s sA =>
    let hiTab := eqKernelAFB hi
    let sPA := pushSA sA
    let sP := sPA.toList
    let d0 := pcDot8Safe c0.1 lo hi s sA
    let d1 := pcDot8Safe c1.1 lo hi s sA
    let dF := ringDot8D sp.pt cf.1 lo hi s sPA (tCA sA) (tC2A sA) + ringDot8 w.pt cf.2 lo hi s sA
    let dOut := cOutDot8D spO.1 spO.2.2.1.sl lo hi hiTab sP sA sPA
    let dLink := cLinkDot8D kc lo hi hiTab s sP sA sPA
    let dReg := regTotalDot8 o.ry2 lo hi hiTab s sA
    dotF (powersF lam0 6) [d0, d1, dF, dOut, dLink, dReg]
  fWhirPBD clDot8 clV

def fProgBD (iB : Hdr → ProgB.InstB) (ev : List FE2 → FE2) (evG : FE2 → List FE2 → FE2)
    (pwS : Hdr → List FE2 → FE2 → PwFn) (x : Hdr) : VF Bool :=
  VF.bind (fE2Reads phiVarsE) fun pB => VF.bind fCommitBD fun c => fRestBD (iB x) ev evG (pwS x pB) pB c.1 c.2

theorem vf_bind_pure_left {α β : Type} (a : α) (f : α → VF β) :
    VF.bind (VF.pure a) f = f a := rfl

theorem vf_bind_assoc {α β γ : Type} (m : VF α) (f : α → VF β) (g : β → VF γ) :
    VF.bind (VF.bind m f) g = VF.bind m (fun a => VF.bind (f a) g) := by
  funext π tr; unfold VF.bind; cases m π tr <;> rfl

theorem vf_bind_guard_left {α β : Type} (b : Bool) (m : VF α) (f : α → VF β) :
    VF.bind (VF.guard b m) f = VF.guard b (VF.bind m f) := by
  funext π tr; unfold VF.guard VF.bind; cases b <;> rfl

theorem fProgBD_eq (iB : Hdr → ProgB.InstB) (ev : List FE2 → FE2) (evG : FE2 → List FE2 → FE2)
    (hG : ∀ γ rxy, evG γ rxy = phiG4F ev γ rxy)
    (pwS : Hdr → List FE2 → FE2 → PwFn) :
    fProgBD iB ev evG pwS = fProgBB iB ev tyFfastB pwS := by
  funext x
  unfold fProgBD fProgBB fCommitBD fCommitBB fRestBD fRestBB fSpongeBodyRB spSDFB fFrobEndBB
    fRingPhaseBB fRingPhaseB claimOfBHF tyFfastB claimsBFF
  simp only [fTypedEndBBD_eq _ ev evG hG, vf_bind_assoc, vf_bind_pure_left, vf_bind_guard_left]
  refine vf_bind_congr _ fun pB =>
    vf_bind_congr _ fun _ =>
    vf_bind_congr _ fun _ =>
    vf_bind_congr _ fun z =>
    vf_bind_congr _ fun y =>
    vf_bind_congr _ fun y' =>
    vf_bind_congr _ fun spO =>
    vf_bind_congr _ fun kc =>
    vf_bind_congr _ fun o =>
    vf_bind_congr _ fun μ =>
    vf_bind_congr _ fun rl => ?_
  dsimp only [List.length_cons, List.length_append, List.length_nil, List.take_succ_cons,
    List.drop_succ_cons, List.drop_zero, List.take_zero, List.cons_append, List.nil_append]
  refine vf_guard_congr _ <| vf_guard_congr _ <|
    vf_bind_congr _ fun v => ?_
  refine fWhirPBD_eq _ _ _ fun lo hi s hlo hhi => ?_
  dsimp only [List.drop]
  rw [batch6_dot8]
  refine congrArg (dotF (powersF (v.getD 0 0) 6)) ?_
  simp only [List.cons.injEq, and_true]
  exact ⟨pcDot8Safe_eq _ lo hi s hlo hhi,
    pcDot8Safe_eq _ lo hi s hlo hhi,
    frobDot8_eq (spBitF spO.1) (wBitOfFB o) μ rl lo hi s hlo hhi,
    cOutDot8D_eq spO.1.1 spO.1.2.2.1.sl lo hi (eqKernelAFB hi) s spO.1.2.2.1.cout hlo hhi rfl,
    cLinkDot8D_eq kc lo hi (eqKernelAFB hi) s hlo hhi rfl,
    regTotalDot8_eq o.ry2 lo hi (eqKernelAFB hi) s (sumF o.rv) hlo hhi rfl⟩

/-- Fast shape-B verifier with factored terminal inner product (`directDot8`) and single-pass `phiFast6G`. -/
def FBcBD (iB : Hdr → ProgB.InstB) (ev : List FE2 → FE2) (evG : FE2 → List FE2 → FE2)
    (pwS : Hdr → List FE2 → FE2 → PwFn) (π : ByteArray) (acc : List NV) : Bool :=
  match fProgBD iB ev evG pwS (hdrView P17B (hdrBytesB π)) π acc.reverse with
  | some (b, []) => b
  | _ => false

theorem FBcBD_eq (iB : Hdr → ProgB.InstB) (ev : List FE2 → FE2) (evG : FE2 → List FE2 → FE2)
    (hG : ∀ γ rxy, evG γ rxy = phiG4F ev γ rxy)
    (pwS : Hdr → List FE2 → FE2 → PwFn)
    (h : ∀ x pB y, (pwS x pB y).f = (iB x).pwB (pB.map FE2.toE2) (FE2.toE2 y)) :
    FBcBD iB ev evG pwS = FBc iB ev tyFfastB := by
  funext π acc
  simp only [FBcBD, FBc, fProgBD_eq iB ev evG hG pwS, fProgBB_eq iB ev tyFfastB pwS h]
  rfl

end DirectDot8

end Lvm6.Subfield32.Fast
