import Lvm6KMultiTwB
import PackedBundle0212
import CompactEval
section
namespace Lvm6.VBMulti.Shared
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.V Lvm6.KBB Lvm6.Tower32
abbrev BlockOut := FE2 × List FE2 × List FE2 × FE2
def fastBlock (r : List FE2) (d g e m : ℕ) (u v : FE2) : VF BlockOut :=
  VF.bind (fE2Sample 1) fun b =>
  VF.bind (fSumcheckB 2 (u+b*v) (d+1) (r.map some)) fun x =>
  VF.bind (fSumcheckB g x.2 (e+1) (List.replicate m none)) fun t =>
  VF.pure (b,x.1,t.1,t.2)
structure Top where
  layer : LClaim
  endpoint : KClaimF
  rx : List FE2
  abc : List FE2
def top (r tau : List FE2) : VF Top :=
  let rxm := r.take 15
  let rzy := (r.drop 15).take 9
  let rc := r.drop 24
  let eqZ := eqKernelAFB (z6 rzy)
  let eqY := eqKernelAFB (rzy.drop 6)
  let w : WRep := .tro (z6 rzy) eqZ (laneWMitmB eqY (eqKernelAFB rc))
    (z6_length _) (eqKernelAFB_eq _)
  let init := iotaGB 12 1 rxm w.rc
  VF.bind (fastBlock rxm 3 3 4 5 init 0) fun b =>
  let α := b.1
  let u := b.2.2
  VF.guard (decide (α ≠ 0)) <|
  VF.bind (fE2Reads 3) fun abc =>
  let gate := abc.getD 0 0 * abc.getD 1 0 + abc.getD 2 0
  let rem := u.2 + α * eqPtPolyB tau u.1 * gate
  VF.bind (fSumcheckB gC4B rem 5 (List.replicate 4 none)) fun v =>
  let zy := u.1 ++ v.1
  let eqZ' := eqKernelAFB (z6 zy)
  let eqY' := eqKernelAFB (zy.drop 6)
  let wf : Array FE2 := (Array.range 5).map fun x => w.dotB (z6 zy) eqZ' (eqLx9 eqY' x)
  let eqRzy := eqPtPolyB rzy zy
  VF.bind (fMitmTailBB 12 (fun x => wf.getD x 0) (fun x => eqRzy * eqAtFB rc x)
    b.2.1 (zy,v.2)) fun p =>
  VF.pure ⟨p.1,p.2,b.2.1 ++ u.1,abc⟩
def scale (a : List FE2) := a.foldl (fun c x => c * x * (1+x)) 1
def shift : List FE2 → List FE2 → FE2 × List FE2
  | [], ys => (1,ys)
  | a::as, y::ys =>
    let d := a+y
    let p := shift as ys
    (d*p.1,(y*(1+a)*d⁻¹)::p.2)
  | _::_, [] => (0,[])
abbrev MatrixEval := FE2 → List FE2 → FE2
structure Mid where
  layer : LClaim
  ry : List FE2
  full : FE2
def middle (matrix : MatrixEval) (t : Top) (γ : FE2) : VF Mid :=
  let c := t.layer
  let s := scale c.point
  let init := c.value + iotaGB 12 2 c.point c.W.rc
  VF.bind (fastBlock c.point 2 2 3 6 init (s*wBatchF γ t.abc)) fun b =>
  let η := b.1
  let u := b.2.2
  VF.guard (decide (s ≠ 0 ∧ η ≠ 0)) <|
  VF.bind fReadF fun full =>
  let ry := b.2.1 ++ u.1
  let p := shift c.point ry
  VF.guard (decide (p.1 ≠ 0)) <|
  let rem := u.2 + η*p.1*matrix γ (t.rx ++ p.2)*full
  VF.bind (fSumcheckB gC3 rem 4 (List.replicate 3 none)) fun v =>
  let zy := u.1 ++ v.1
  let eqZ := eqKernelAFB (z6 zy)
  let eqY := eqKernelAFB (zy.drop 6)
  let W : Array FE2 := (Array.range 5).map fun x => c.W.dotB (z6 zy) eqZ (eqLx9 eqY x)
  VF.bind (fLayerTailMultiWB (fun x => W.getD x 0) b.2.1 (zy,v.2)) fun p =>
  VF.pure ⟨p,ry,full⟩
structure Output where
  sp : KClaimF × KClaimF
  ry : List FE2
  wEval : FE2
  full : FE2
def verify (matrix : MatrixEval) : VF Output :=
  VF.bind (fGPoint gMitmStartB 26) fun r =>
  VF.bind (fE2Samples 1 5) fun tau =>
  VF.bind (top r tau) fun t =>
  VF.bind (fE2Sample 2) fun γ =>
  VF.bind (middle matrix t γ) fun m =>
  VF.bind (fLayerMultiB 12 3 m.layer) fun bot =>
  VF.bind fReadF fun wEval =>
  VF.pure ⟨(toKFB bot,t.endpoint),m.ry,wEval,m.full⟩
end Lvm6.VBMulti.Shared
end
section
namespace Packed674.Shared
open LeanVM.Parameters Lvm.E2V Lvm.E2T Lvm6.Ty Lvm6.V
open Lvm.Typed Lvm.Loop Finset
open Lvm (FE2 FK)
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
def flipWeight (a : List E2) (i : ℕ) := eqAtF (a.map (1+·)) i
def wireScale (a : List E2) := (a.map (fun x => x*(1+x))).prod
theorem flip_cancel (a : List E2) (i : ℕ) :
    eqAtF a i * flipWeight a i = wireScale a := by
  induction a generalizing i with
  | nil => simp [flipWeight,eqAtF,wireScale]
  | cons x a ih =>
    specialize ih (i/2)
    simp only [wireScale, List.map_cons, List.prod_cons, flipWeight, eqAtF] at ih ⊢
    rw [← ih]
    split
    · ring
    · simp only [← add_assoc,CharTwo.add_self_eq_zero,zero_add]; ring
def changePoint : List E2 → List E2 → E2 × List E2
  | [], y => (1,y)
  | a::r, s::y =>
    let p := changePoint r y
    ((a+s)*p.1,(s*(1+a)*(a+s)⁻¹)::p.2)
  | _::_, [] => (0,[])
theorem shift_decode (a y : List FE2) :
    let p := Lvm6.VBMulti.Shared.shift a y
    (p.1.toE2,p.2.map FE2.toE2) = changePoint (a.map FE2.toE2) (y.map FE2.toE2) := by
  induction a generalizing y with
  | nil => simp [Lvm6.VBMulti.Shared.shift, changePoint]
  | cons x a ih =>
    cases y with
    | nil => simp [Lvm6.VBMulti.Shared.shift,changePoint]
    | cons s y =>
      simp only [List.map_cons,Lvm6.VBMulti.Shared.shift,changePoint,← ih y,
        toE2_add',toE2_mul',toE2_one',FE2.toE2_inv]
theorem shift_eq (a y : List E2) (i : ℕ) (nz : (changePoint a y).1 ≠ 0) :
    flipWeight a i * eqAtF y i =
      (changePoint a y).1 * eqAtF (changePoint a y).2 i := by
  induction a generalizing y i with
  | nil => simp [flipWeight,changePoint]
  | cons x a ih =>
    cases y with
    | nil => simp [changePoint] at nz
    | cons s y =>
      simp only [changePoint,ne_eq,mul_eq_zero,not_or] at nz
      specialize ih y (i/2) nz.2
      have h : (x+s)*(s*(1+x)*(x+s)⁻¹) = s*(1+x) := by
        rw [mul_comm, mul_assoc,inv_mul_cancel₀ nz.1,mul_one]
      have h' : (x+s)*(1+s*(1+x)*(x+s)⁻¹) = x*(1+s) := by
        rw [mul_add,mul_one,h,mul_add,mul_one,← add_assoc,add_assoc x s s,
          CharTwo.add_self_eq_zero,add_zero]
        ring
      simp only [flipWeight, changePoint, List.map_cons, eqAtF] at ih ⊢
      split
      · linear_combination (s*(1+x))*ih -
          (changePoint a y).1 * eqAtF (changePoint a y).2 (i/2) * h
      · rw [← add_assoc,CharTwo.add_self_eq_zero,zero_add]
        linear_combination (x*(1+s))*ih -
          (changePoint a y).1 * eqAtF (changePoint a y).2 (i/2) * h'
theorem row_split (rx : List E2) (x y : ℕ) (p : List E2) (hr : rx.length = xVars) (hx : x < 2 ^ xVars) :
    eqAtF (rx ++ p) (x + 2 ^ xVars * y) = eqAtF rx x * eqAtF p y := by
  rw [eqAtF_append,eqAtF_mod rx,hr,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx,
    Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt hx,zero_add]
open Packed674.Unified.Terminal Packed674.Compact
def weightedMatrix (es : List EntT) (g : E2) (rx a y : List E2) : E2 :=
  (es.map fun e => flipWeight a e.y *
    (g ^ kE e.o * (Lvm6.PhB.cE e * eqAtF (rx ++ y) (e.x + 2 ^ xVars * e.y)))).sum
theorem weighted_eq (es : List EntT) (fit : ∀ e ∈ es, e.x < 2^xVars)
    (g : E2) (rx a y : List E2) (hr : rx.length = xVars) (nz : (changePoint a y).1 ≠ 0) :
    weightedMatrix es g rx a y = (changePoint a y).1 *
      Lvm6.PhB.wireMES es xVars g rx (changePoint a y).2 := by
  rw [weightedMatrix,Lvm6.PhB.wireMES,← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun e he => ?_)
  have hx := fit e he
  rw [row_split rx _ _ _ hr hx,row_split rx _ _ _ hr hx]
  linear_combination (g ^ kE e.o * Lvm6.PhB.cE e * eqAtF rx e.x) * shift_eq a y e.y nz
theorem compact_shift (h : liveOk = true) (g : FE2) (rx a y : List FE2)
    (hr : rx.length = xVars) (nz : (Lvm6.VBMulti.Shared.shift a y).1.toE2 ≠ 0) :
    weightedMatrix (Packed674.Compact.Matrix.substitute columns (entsE program liveLay))
      g.toE2 (rx.map FE2.toE2) (a.map FE2.toE2) (y.map FE2.toE2) =
    (Lvm6.VBMulti.Shared.shift a y).1.toE2 *
      (Packed674.Compact.eval g (rx ++ (Lvm6.VBMulti.Shared.shift a y).2)).toE2 := by
  have fit := Packed674.Compact.Matrix.substitute_fit columns columns_fit program liveLay
    (live_sound h).1
  rw [eval_ok h g rx _, weighted_eq _ (fun e he => (fit e he).2.1) _ _ _ _
    (by simpa using hr) (by rw [← shift_decode]; exact nz), ← shift_decode]
end
end Packed674.Shared
end
section
namespace Packed674.Shared
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front Lvm.E2V Lvm6.KPack Lvm6.KBB Lvm.ASM
open Lvm.E2T
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
variable {β : Type}
abbrev Family (β : Type) := β → List E2 → E2
def combine (k f : Family β) (b : E2) : Family β :=
  fun q p => k q p + b*f q p
theorem eqCombine {k f : Family β} {r : List E2} {d e : ℕ}
    (hk : EqFamilyF k r d) (hf : EqFamilyF f r e) (le : e ≤ d) (b : E2) :
    EqFamilyF (combine k f b) r d := by
  intro q p hp
  obtain ⟨kd,ks⟩ := hk q p hp
  obtain ⟨fd,fs⟩ := hf q p hp
  constructor
  · exact kd.add (((PolyLEF.const 0 b).mul fd).mono (by omega))
  · unfold combine
    rw [ks,fs]
    ring
theorem plainCombine {k f : Family β} {d e n m : ℕ}
    (hk : PlainFamilyF k d n) (hf : PlainFamilyF f e m)
    (le : e ≤ d) (len : m ≤ n) (b : E2) :
    PlainFamilyF (combine k f b) d m := by
  intro q p hp
  obtain ⟨kd,ks⟩ := hk q p (hp.trans_le len)
  obtain ⟨fd,fs⟩ := hf q p hp
  constructor
  · exact kd.add (((PolyLEF.const 0 b).mul fd).mono (by omega))
  · unfold combine
    rw [ks,fs]
    ring
theorem takePrefix {f : Family β} {r s : List E2} {d : ℕ}
    (h : EqFamilyF f (r ++ s) d) : EqFamilyF f r d := by
  intro q p hp
  obtain ⟨hd,hs⟩ := h q p (by simp; omega)
  exact ⟨hd,by rw [List.getElem_append_left hp] at hs; exact hs⟩
theorem eq_step (r p : List E2) (t : E2) (h : p.length < r.length) :
    eqPtPoly r (p ++ [t]) = eqPtPoly r p * (r[p.length]*t + (1+r[p.length])*(1+t)) := by
  induction p generalizing r with
  | nil => cases r with
    | nil => simp at h
    | cons a r => simp [eqPtPoly]
  | cons a p ih =>
    cases r with
    | nil => simp at h
    | cons b r =>
      have hp : p.length < r.length := by simpa using h
      specialize ih r hp
      simp only [eqPtPoly, List.cons_append, List.zipWith_cons_cons, List.prod_cons,
        List.length_cons,List.getElem_cons_succ] at ih ⊢
      rw [ih,mul_assoc]
def suffix (f : Family β) (r x : List E2) : Family β :=
  fun q p => eqPtPoly r p * f q (x ++ p)
theorem ordinarySuffix {f : Family β} {a r x : List E2} {d : ℕ}
    (h : EqFamilyF f (a ++ r) d) (hx : x.length = a.length) :
    PlainFamilyF (suffix f r x) (1+d) r.length := by
  intro q p hp
  obtain ⟨deg,split⟩ := h q (x++p) (by simp [hx,hp])
  have hi : (a ++ r)[(x++p).length]'(by simp [hx,hp]) = r[p.length] := by
    rw [List.getElem_append_right (by simp [hx])]
    simp [hx]
  rw [hi] at split
  simp only [List.append_assoc] at split deg
  unfold suffix
  constructor
  · simp only [eq_step r p _ hp]
    have lin := ((PolyLEF.const 0 r[p.length]).mul (PolyLEF.id (F := E2))).add
      ((PolyLEF.const 0 (1+r[p.length])).mul ((PolyLEF.const 1 1).add PolyLEF.id))
    exact ((PolyLEF.const 0 (eqPtPoly r p)).mul lin).mul deg
  · rw [split,eq_step r p _ hp,eq_step r p _ hp]
    simp only [mul_zero,zero_add,add_zero,mul_one,CharTwo.add_self_eq_zero]
    ring
variable [Finite β] {C : List Ev → Set β}
variable (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1)
include hst hcard
def mixSpec (k f : β → E2) (x y : E2) :
    Spec (e2Sample 1) (Doomed C fun q => x = k q ∧ y = f q)
      (fun b => Doomed C fun q => x+b*y = k q + b*f q) εS 0 0 := by
  refine doomE2SampleSpec hst hcard _ _ (errG 1 1) ?_ errG_c1
  intro q bad
  refine Lvm6.K.affine_escape (g := 1) (by decide) (a := x-k q) (b := y-f q-(x-k q)) ?_ (fun u => x+u*y = k q+u*f q) ?_
  · rintro ⟨h₁,h₂⟩
    rw [h₁,sub_zero] at h₂
    exact bad ⟨sub_eq_zero.mp h₁,sub_eq_zero.mp h₂⟩
  · intro u hu
    change x+u*y = k q + u*f q at hu
    linear_combination hu
def eqRounds {k f : Family β} {r : List E2} {d : ℕ}
    (hk : EqFamilyF k r d) (hf : EqFamilyF f r 2) (lo : 2 ≤ d)
    (price : ((1:ℕ) : ℝ≥0∞) * errG 2 d + 0 ≤ εS)
    (b claim : E2) (R : β → Prop) :
    Spec (sumcheckE2 2 claim (d+1) (r.map some))
      (Doomed C fun q => claim = combine k f b q [] ∧ R q)
      (fun res h => res.1.length = r.length ∧
        Doomed C (fun q => res.2 = combine k f b q res.1 ∧ R q) h) εS 0 0 :=
  eqSumcheckGSpec hst hcard R (eqCombine hk hf lo b) (by omega) (by omega)
    (by decide) price r [] claim rfl
def gateRounds {k f : Family β} {a tau x : List E2}
    (hk : PlainFamilyF k 4 9) (hf : EqFamilyF f (a++tau) 2)
    (hx : x.length = a.length) (ht : tau.length = 5)
    (b claim : E2) (R : β → Prop) :
    Spec (sumcheckE2 3 claim 5 (List.replicate 5 none))
      (Doomed C fun q => claim = combine k (suffix f tau x) b q [] ∧ R q)
      (fun res h => res.1.length = 5 ∧
        Doomed C (fun q => res.2 = combine k (suffix f tau x) b q res.1 ∧ R q) h) εS 0 0 :=
  sumcheckGSpec hst hcard R
    (plainCombine hk (ordinarySuffix hf hx) (by decide) (by omega) b)
    (by decide) (by decide) (by decide) errG_c4B 5 [] claim (by simp [ht])
def wireRounds {k f : Family β}
    (hk : PlainFamilyF k 3 9) (hf : PlainFamilyF f 2 6)
    (b claim : E2) (R : β → Prop) :
    Spec (sumcheckE2 2 claim 4 (List.replicate 6 none))
      (Doomed C fun q => claim = combine k f b q [] ∧ R q)
      (fun res h => res.1.length = 6 ∧
        Doomed C (fun q => res.2 = combine k f b q res.1 ∧ R q) h) εS 0 0 :=
  sumcheckGSpec hst hcard R (plainCombine hk hf (by decide) (by decide) b)
    (by decide) (by decide) (by decide) errG_c3 6 [] claim (by decide)
end
end Packed674.Shared
end
section
namespace Packed674.Shared
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front Lvm.E2V Lvm6.KPack Lvm6.KBB Lvm.ASM
open Lvm.E2T Lvm6.K
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
variable {β : Type}
variable (K G : β → ℕ → E2) (R : β → Prop)
def joint (p : List E2) (q : β) :=
  ZeroAliveF K R 27 p q ∧ ZeroAliveF G R 20 (p.take 15) q
theorem jointEscape (p : List E2) (q : β) (h : ¬ joint K G R p q) :
    avgE (fun c => indE (powOK 0 c ∧ joint K G R (p ++ [e2OfE c]) q)) ≤ errG 0 1 := by
  by_cases k : ZeroAliveF K R 27 p q
  · have g : ¬ ZeroAliveF G R 20 (p.take 15) q := fun hg => h ⟨k,hg⟩
    by_cases small : p.length < 15
    · refine (avgE_mono fun c => indE_mono fun hc => ⟨hc.1,?_⟩).trans
        (zeroAliveG_escape (g := 0) (by decide) G R 20 (p.take 15) q g)
      simpa only [List.take_of_length_le (show (p++[e2OfE c]).length ≤ 15 by simp; omega),
        List.take_of_length_le small.le] using hc.2.2
    · refine (avgE_mono fun c => indE_mono (q := False) fun hc => g ?_).trans
        ((avgE_le_of_le fun _ => (indE_of_not not_false).le).trans zero_le)
      simpa only [List.take_append_of_le_length (Nat.le_of_not_gt small)] using hc.2.2
  · exact (avgE_mono fun c => indE_mono fun hc => ⟨hc.1,hc.2.1⟩).trans
      (zeroAliveG_escape (g := 0) (by decide) K R 27 p q k)
variable [Finite β] {C : List Ev → Set β}
variable (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1)
include hst hcard
def startSpec :
    Spec (gPoint 6 26)
      (Doomed C (joint K G R []))
      (fun r h => r.length = 27 ∧ Doomed C (joint K G R r) h) εS 0 0 :=
  gPointSpec hst hcard (by decide) 26 (joint K G R) (errG 0 1)
    (jointEscape K G R) εS_lt_one
    (grp_le (c := 27) (g := 6) (by unfold grpEps epsS; norm_num))
def fiveSpec (p : List E2) :
    Spec (e2Samples 1 5)
      (Doomed C (joint K G R p))
      (fun tau h => tau.length = 5 ∧ Doomed C
        (ZeroAliveF G (ZeroAliveF K R 27 p) 20 (p.take 15 ++ tau)) h) εS 0 0 := by
  refine (coordGSpec (T := 0) hst hcard (g := 1)
    (ZeroAliveF G (ZeroAliveF K R 27 p) 20) (errG 1 1)
    (zeroAliveG_escape (g := 1) (by decide) G (ZeroAliveF K R 27 p) 20)
    errG_c1 4 (p.take 15)).mono ?_ (fun _ _ hp => hp) le_rfl le_rfl le_rfl
  intro _ hd
  exact Doomed.mono hd fun q h => ⟨h.2.2,h.1,h.2.1,h.2.2.2.2⟩
def gammaSpec (v : List E2) (w : β → List E2)
    (hv : v.length = 3) (hw : ∀ q, (w q).length = 3) :
    Spec (e2Sample 2) (Doomed C fun q => v = w q)
      (fun g => Doomed C fun q => Lvm6.Ty.wBatchE g v = Lvm6.Ty.wBatchE g (w q)) εS 0 0 :=
  doomE2SampleSpec hst hcard _ _ (errG 2 2)
    (fun q h => Lvm6.Ty.gamma_escapeE (g := 2) (by decide) hv (hw q) h) errG_c2
omit hst hcard in
def block (r : List E2) (d g e m : ℕ) (u v : E2) :
    VerifierProgram (E2 × List E2 × List E2 × E2) :=
  e2Sample 1 >>= fun b =>
  sumcheckE2 2 (u+b*v) (d+1) (r.map some) >>= fun x =>
  sumcheckE2 g x.2 (e+1) (List.replicate m none) >>= fun t =>
  pure (b,x.1,t.1,t.2)
def blockSpec {r : List E2} {d g e m : ℕ} (u v : E2)
    {k f : Family β} {l j : List E2 → Family β}
    (hk : EqFamilyF k r d) (hf : EqFamilyF f r 2)
    (hl : ∀ x, x.length = r.length → PlainFamilyF (l x) e m)
    (hj : ∀ x, x.length = r.length → PlainFamilyF (j x) e m)
    (sw : ∀ x, x.length = r.length → ∀ q, k q x = l x q [] ∧ f q x = j x q [])
    (hd : 2 ≤ d) (he : 1 ≤ e) (hg : g ≤ 64)
    (p : ((1:ℕ) : ℝ≥0∞) * errG 2 d + 0 ≤ εS)
    (s : ((1:ℕ) : ℝ≥0∞) * errG g e + 0 ≤ εS) :
    Spec (block r d g e m u v)
      (Doomed C fun q => u = k q [] ∧ v = f q [])
      (fun z h => z.2.1.length = r.length ∧ z.2.2.1.length = m ∧
        Doomed C (fun q => z.2.2.2 = combine (l z.2.1) (j z.2.1) z.1 q z.2.2.1) h) εS 0 0 := by
  unfold block
  refine (mixSpec hst hcard (fun q => k q []) (fun q => f q []) u v).bind' fun b => ?_
  refine ((eqRounds hst hcard hk hf hd p b (u+b*v) (fun _ => True)).mono
    (fun _ hh => Doomed.mono hh fun _ hh => hh.1)
    (fun _ _ hh => hh) le_rfl le_rfl le_rfl).bind' fun x => ?_
  by_cases hx : x.1.length = r.length
  · refine ((sumcheckGSpec (T := 0) hst hcard (fun _ => True)
      (plainCombine (hl x.1 hx) (hj x.1 hx) le_rfl le_rfl b)
      (count := e+1) (by omega) (by omega) hg s m [] x.2 (by simp)).mono
      ?_ (fun _ _ hh => hh) le_rfl le_rfl le_rfl).bind' fun t => ?_
    · intro _ h
      exact Doomed.mono h.2 fun q hu => ⟨by
        unfold combine
        rw [(sw x.1 hx q).1,(sw x.1 hx q).2]
        exact hu.1, trivial⟩
    · refine (Spec.ret (b,x.1,t.1,t.2)).mono ?_ (fun _ _ hh => hh) le_rfl le_rfl le_rfl
      intro _ h
      exact ⟨hx,h.1,Doomed.mono h.2 fun _ hh => ⟨hh,trivial⟩⟩
  · exact Spec.dead.mono (fun _ hh => hx hh.1) (fun _ _ hh => hh) le_rfl le_rfl le_rfl
end
end Packed674.Shared
end
section
namespace Packed674.Shared
open LeanVM.Parameters Lvm.E2V Lvm.E2T Lvm6.Ty Lvm6.V
open Lvm.Typed Lvm.Loop Finset
open Lvm (FE2 FK)
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
open Packed674.Compact.Matrix Lvm6.PhB
variable (es : List EntT) (g : E2) (rx a : List E2)
theorem weighted_degree (pre post : List E2) :
    PolyLEF 1 fun x => weightedMatrix es g rx a (pre ++ x::post) := by
  refine polyLEF_listSumE 1 _ _ fun e _ =>
    PolyLEF.const_mul (PolyLEF.const_mul (PolyLEF.const_mul ?_ _) _) _
  simpa only [List.append_assoc] using polyLEF_eqAtF (rx ++ pre) post (e.x + 2 ^ xVars * e.y)
theorem weighted_cube (fit : ∀ e ∈ es, e.o < 4 ∧ e.x < 2^xVars ∧ e.y < 2^yVars)
    (hr : rx.length = xVars) {u : ℕ} (hu : u < 2 ^ yVars) :
    weightedMatrix es g rx a (bitsF u yVars) =
      flipWeight a u * wireMES es xVars g rx (bitsF u yVars) := by
  rw [weightedMatrix,wireMES,← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun e he => ?_)
  obtain ⟨_,hx,hy⟩ := fit e he
  rw [row_split rx _ _ _ hr hx,eqAtF_bitsF_lt hu hy]
  split <;> simp_all only [mul_zero]
def wireTerm (z : ℕ → LeanVM.Parameters.K) (y : List E2) :=
  weightedMatrix es g rx a y * mleYE y (embed z)
theorem term_degree (z : ℕ → LeanVM.Parameters.K) (pre post : List E2) :
    PolyLEF 2 fun x => wireTerm es g rx a z (pre ++ x::post) :=
  (weighted_degree es g rx a pre post).mul (polyLEF_mleYE pre post (embed z))
theorem wire_start (cols : Columns) (bound : ∀ i < 2^yVars, ∀ j ∈ cols i, j < 2^yVars)
    (Q : Program) (ly : Lay) (hly : ly.Ok Q) (hr : rx.length = xVars) (z : ℕ → LeanVM.Parameters.K) :
    eqCubeSumF a yVars (wireTerm (substitute cols (entsE Q ly)) g rx a z) [] =
      wireScale a * wBatchE g (vals3 Q ly (Packed674.Compact.Matrix.restore cols z) rx) := by
  rw [← Packed674.Compact.Matrix.wire_start cols bound Q ly hly z g rx hr,
    tCubeSumF_nil,eqCubeSumF_nil,Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [wireTerm, wireGES,weighted_cube _ g rx a (substitute_fit cols bound Q ly hly)
    hr (Finset.mem_range.mp hu), ← mul_assoc, ← mul_assoc,flip_cancel,mul_assoc]
theorem shortFamily {F : Type} [Field F] {β : Type} (r : List F) (n d : ℕ) (hr : r.length ≤ n) (G : β → List F → F)
    (hG : ∀ q pre post, PolyLEF d fun x ↦ G q (pre ++ x :: post)) :
    EqFamilyF (fun q acc ↦ eqCubeSumF r n (G q) acc) r d := by
  intro q acc hacc
  have hm : n - acc.length = (n - (acc.length + 1)) + 1 := by (clear * - n F acc r hr hacc; omega)
  have hdrop : r.drop acc.length = r[acc.length] :: r.drop (acc.length + 1) :=
    List.drop_eq_getElem_cons hacc
  refine ⟨?_, ?_⟩
  · refine PolyLEF.congr (f := fun x ↦ ∑ u ∈ range (2 ^ (n - (acc.length + 1))),
      eqAtF (r.drop (acc.length + 1)) u * G q (acc ++ x :: bitsF u (n - (acc.length + 1)))) ?_ fun x ↦ ?_
    · exact PolyLEF.sum _ fun u _ ↦ PolyLEF.const_mul (hG q acc _) _
    · simp only [eqCubeSumF, List.length_append, List.length_singleton, List.append_assoc,
        List.singleton_append]
  · simp only [eqCubeSumF, List.length_append, List.length_singleton]
    rw [hm, sum_cube_succW, hdrop, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [eqAtF_succ, eqAtF_succ, bitsF_two_mul, bitsF_two_mul_add_one]
    have h1 : 2 * u % 2 = 0 := by (clear * - u F r n acc; omega)
    have h2 : (2 * u + 1) % 2 = 1 := by (clear * - u F r n acc h1; omega)
    have h3 : 2 * u / 2 = u := by (clear * - u F r n acc h1; omega)
    have h4 : (2 * u + 1) / 2 = u := by (clear * - u F r n acc h1 h2; omega)
    simp only [h1, h2, h3, h4, ite_true, zero_ne_one, ite_false, List.append_assoc,
      List.singleton_append]
    ring
theorem wire_prefix {β : Type} (z : β → ℕ → LeanVM.Parameters.K) (ha : a.length = 15) :
    EqFamilyF (fun q => eqCubeSumF a yVars (wireTerm es g rx a (z q))) a 2 :=
  shortFamily a yVars 2 (by rw [ha]; decide) _ (fun q => term_degree es g rx a (z q))
theorem wire_switch (z : ℕ → LeanVM.Parameters.K) (x : List E2) (ha : a.length = 15) (hx : x.length = 15) :
    eqCubeSumF a yVars (wireTerm es g rx a z) x =
    tCubeSumF 6 (fun y => wireTerm es g rx a z (x++y)) [] := by
  rw [eqCubeSumF,tCubeSumF_nil,hx,show yVars - 15 = 6 by decide,
    List.drop_eq_nil_of_le (by omega : a.length ≤ 15)]
  simp [eqAtF]
theorem wire_suffix {β : Type} (z : β → ℕ → LeanVM.Parameters.K) (x : List E2) :
    PlainFamilyF (fun q => tCubeSumF 6 (fun y => wireTerm es g rx a (z q) (x++y))) 2 6 := by
  refine tCubeSumF_plainFamily 6 2 _ fun q pre post => ?_
  simpa only [List.append_assoc] using term_degree es g rx a (z q) (x++pre) post
end
end Packed674.Shared
end
section
namespace Packed674.Shared
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (States)
open Lvm.E2V Lvm6.KPack Lvm6.KBB Lvm.ASM Lvm.E2T Lvm6.Ty Lvm.Typed Lvm.Loop
open Lvm (FE2 FK)
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
variable {β : Type}
variable (Q : Program) (ly : Lay) (z : β → ℕ → FK) (r tau : List E2)
def gates : Family β :=
  fun q => eqCubeSumF (r++tau) xVars (zeroGE Q ly (z q))
theorem gate_family (hr : r.length = 15) (ht : tau.length = 5) :
    EqFamilyF (gates Q ly z r tau) (r++tau) 2 :=
  eqCubeSumF_eqFamily _ _ _ (by rw [List.length_append,hr,ht])
    _ (fun q => polyLEF_zeroGE Q ly (z q))
theorem gate_finish (hr : r.length = 15) (ht : tau.length = 5) (q : β) (x u : List E2)
    (hx : x.length = 15) (hu : u.length = 5) :
    suffix (gates Q ly z r tau) tau x q u =
      eqPtPoly tau u * zfinE (vals3 Q ly (z q) (x++u)) := by
  unfold suffix gates
  rw [eqCubeSumF_full _ _ _ (by rw [List.length_append,hx,hu])
    (by rw [List.length_append,hr,ht])]
  rfl
open Packed674.Compact.Matrix Lvm6.PhB
theorem wire_finish (es : List EntT) (fit : ∀ e ∈ es, e.x < 2^xVars)
    (z : β → ℕ → LeanVM.Parameters.K) (g : E2)
    (rx : List E2) (hrx : rx.length = xVars) (q : β)
    (x u : List E2) (hu : u.length = 6) (nz : (changePoint r (x++u)).1 ≠ 0) :
    tCubeSumF 6 (fun y => wireTerm es g rx r (z q) (x++y)) u =
      (changePoint r (x++u)).1 * wireMES es xVars g rx (changePoint r (x++u)).2 *
        mleYE (x++u) (embed (z q)) := by
  rw [tCubeSumF_full _ _ hu,wireTerm,weighted_eq es fit _ _ _ _ hrx nz]
theorem restrictPlain {f : Family β} {d e n m : ℕ} (h : PlainFamilyF f d n)
    (degree : d ≤ e) (len : m ≤ n) : PlainFamilyF f e m :=
  fun q p hp => let a := h q p (hp.trans_le len)
                ⟨a.1.mono degree,a.2⟩
abbrev BlockOut := E2 × List E2 × List E2 × E2
variable [Finite β] {C : List Ev → Set β}
variable (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1)
include hst hcard
def topSpec (T S : β → States) (w rzy rc : List E2) (hr : r.length = 15)
    (ht : tau.length = 5) (hy : rzy.length = 9) (init : E2) :
    Spec (block r 3 3 4 5 init 0)
      (Doomed C fun q => init = FPMitm (T q) (S q) 12 w rzy rc r [] ∧
        0 = gates Q ly z r tau q [])
      (fun (b : BlockOut) h => b.2.1.length = r.length ∧ b.2.2.1.length = 5 ∧
        Doomed C (fun q => b.2.2.2 = FXMitm (T q) (S q) 12 w rzy rc b.2.1 b.2.2.1 +
          b.1 * suffix (gates Q ly z r tau) tau b.2.1 q b.2.2.1) h) εS 0 0 := by
  have hf := gate_family Q ly z r tau hr ht
  refine blockSpec hst hcard init 0 (FPMitm_eqFamily T S 12 w rzy rc r hr)
    (takePrefix hf)
    (l := fun x q => FXMitm (T q) (S q) 12 w rzy rc x)
    (j := suffix (gates Q ly z r tau) tau)
    (fun x _ => restrictPlain (FXMitm_plainFamily T S 12 w rzy rc x) le_rfl (by decide))
    (fun x hx => restrictPlain (ordinarySuffix hf hx) (by decide) (by omega))
    ?_ (by decide) (by decide) (by decide) errG_c3 errG_c4B
  intro x hx q
  rw [FPMitm_full _ _ _ _ _ _ _ _ hr (hx.trans hr),FXMitm_nil _ _ _ _ _ _ _ hy]
  simp [suffix,eqPtPoly]
def midSpec (es : List EntT) (z : β → ℕ → LeanVM.Parameters.K) (T : β → States) (w : List E2) (hr : r.length = 15)
    (g : E2) (rx : List E2) (init value : E2) :
    Spec (block r 2 2 3 6 init value)
      (Doomed C fun q => init = FPB (T q) 12 w r [] ∧
        value = eqCubeSumF r yVars (wireTerm es g rx r (z q)) [])
      (fun (b : BlockOut) h => b.2.1.length = r.length ∧ b.2.2.1.length = 6 ∧
        Doomed C (fun q => b.2.2.2 = FXB9 (T q) 12 w b.2.1 1 b.2.2.1 +
          b.1 * tCubeSumF 6 (fun y => wireTerm es g rx r (z q) (b.2.1++y)) b.2.2.1) h)
      εS 0 0 := by
  refine blockSpec hst hcard init value (FPB_eqFamily 12 w T r hr)
    (wire_prefix es g rx r z hr)
    (l := fun x q => FXB9 (T q) 12 w x 1)
    (j := fun x q => tCubeSumF 6 (fun y => wireTerm es g rx r (z q) (x++y)))
    (fun x _ => restrictPlain (FXB9_plainFamily 12 w T x 1) le_rfl (by decide))
    (fun x _ => restrictPlain (wire_suffix es g rx r z x) (by decide) le_rfl)
    ?_ (by decide) (by decide) (by decide) errG_c2 errG_c3
  intro x hx q
  rw [FPB_full _ _ _ _ _ hr (hx.trans hr),FXB9_nil,one_mul]
  exact ⟨rfl,wire_switch es g rx r (z q) x hr (hx.trans hr)⟩
end
end Packed674.Shared
end
section
namespace Packed674.Shared
open LeanVM.Parameters Lvm.E2V Lvm.E2T Lvm6.Ty Lvm.Typed Lvm.Loop Lvm6.KPack Lvm6.KBB Lvm.ASM Lvm6.K LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
set_option autoImplicit false
noncomputable section
abbrev RawColumns := Nat → Nat → E2
def rawValues (v : RawColumns) (pt : List E2) :=
  [mleXE pt (v 0),mleXE pt (v 1),mleXE pt (v 2)]
def rawDelta (v : RawColumns) (i : Nat) := v 0 i * v 1 i + v 2 i
def rawGate (v : RawColumns) (pt : List E2) := zfinE (rawValues v pt)
theorem rawDegree (v : RawColumns) (pre post : List E2) :
    PolyLEF 2 fun x => rawGate v (pre ++ x::post) :=
  PolyLEF.add (PolyLEF.mul (polyLEF_mleXE pre post _) (polyLEF_mleXE pre post _))
    ((polyLEF_mleXE pre post _).mono (by norm_num))
theorem rawCube (v : RawColumns) {τ : List E2} (hτ : τ.length = xVars) :
    eqCubeSumF τ xVars (rawGate v) [] = foldTF (rawDelta v) τ 0 := by
  rw [eqCubeSumF_nil,foldTF,hτ]
  refine Finset.sum_congr rfl fun u hu => ?_
  simp only [rawGate,zfinE,rawValues,List.getD_cons_zero,List.getD_cons_succ,
    mleXE_bits (Finset.mem_range.mp hu),rawDelta,mul_zero,add_zero]
variable {β : Type} (v : β → RawColumns) (r tau : List E2)
def rawGates : Family β := fun q => eqCubeSumF (r++tau) xVars (rawGate (v q))
theorem rawFamily (hr : r.length = 15) (ht : tau.length = 5) :
    EqFamilyF (rawGates v r tau) (r++tau) 2 :=
  eqCubeSumF_eqFamily _ _ _ (by rw [List.length_append,hr,ht]) _ (fun q => rawDegree (v q))
theorem rawFinish (hr : r.length = 15) (ht : tau.length = 5) (q : β) (x u : List E2)
    (hx : x.length = 15) (hu : u.length = 5) :
    suffix (rawGates v r tau) tau x q u = eqPtPoly tau u * zfinE (rawValues (v q) (x++u)) := by
  unfold suffix rawGates
  rw [eqCubeSumF_full _ _ _ (by rw [List.length_append,hx,hu])
    (by rw [List.length_append,hr,ht])]
  rfl
end
end Packed674.Shared
end
