import Rate3PhiCorrection
import Lvm6VPhi2L
import PairInner4LeafPlainData0
import PairInner4LeafPlainData1
import PairInner4LeafPlainData2
import PairInner4LeafEvenData0
import PairInner4LeafEvenData1
import PairInner4PurePlainData0
import PairInner4PurePlainData1
import PairInner4PureEvenData0
import PairInner4PureEvenData1
import PairInner4OddData0
import Lvm6PhBTyCheck
import Lvm6FSCert
import PackedBundle0205
import Lvm6MbProg
import Lvm6KMultiShapeB
import PackedBundle0250
import PackedBundle0245Part1
import Lvm6Chk
section
set_option autoImplicit false
namespace Lvm6.V
open Lvm Lvm.E2V Lvm.Typed Lvm.Loop
def phiPlainTableLeaf4 : PT :=
  let packed := hexToBytes (String.join [pairInner4LeafPlainHex0, pairInner4LeafPlainHex1, pairInner4LeafPlainHex2])
  match expandRate3Block packed 2617545 with
  | some table => PT.ofLines (phbLines table) 2
  | none => PT.ofClsF #[] #[] 0
def phiEvenTableLeaf4 : PT :=
  let packed := hexToBytes (String.join [pairInner4LeafEvenHex0, pairInner4LeafEvenHex1])
  match expandRate3Block packed 1877475 with
  | some table => PT.ofLines (phbLines table) 0
  | none => PT.ofClsF #[] #[] 0
def phiOddTableLeaf4 : PT :=
  let packed := hexToBytes pairInner4LeafOddHex0
  match expandRate3Block packed 241830 with
  | some table => PT.ofLines (phbLines table) 0
  | none => PT.ofClsF #[] #[] 0
def phiEvenLeaf4 : GK := phiEvenTableLeaf4.gk.getD 0 default
def phiOddLeaf4  : GK := phiOddTableLeaf4.gk.getD 0 default
def phiPLeaf4    : PT := pairedTable phiPlainTableLeaf4 phiEvenLeaf4 phiOddLeaf4
def pairedOkLeaf4 : Bool := twinOK false phiEvenLeaf4 && twinOK true phiOddLeaf4
def phiPlainNoGKLeaf4 : PT   := { phiPlainTableLeaf4 with gk := #[] }
def phiPlainGKLeaf4   : GK   := phiPlainTableLeaf4.gk.getD 0 default
def plainPlan2LLeaf4  : GK2L := buildGK2L phiPlainGKLeaf4
def evenPlan2LLeaf4   : GK2L := buildGK2L phiEvenLeaf4
def fast2LOkLeaf4 : Bool :=
  pairedOkLeaf4 && phiPlainTableLeaf4.okB && (phiPlainTableLeaf4.gk.size == 1) && (phiPlainGKLeaf4.l == 11) &&
    gk2lOk phiPlainGKLeaf4 plainPlan2LLeaf4 && gk2lOk phiEvenLeaf4 evenPlan2LLeaf4
def ksPlainNoGKLeaf4 : PTKs := PT.ksOf phiPlainNoGKLeaf4
def phiFastLeaf4 (pt : List Lvm.FE2) : Lvm.FE2 :=
  if pt.length == 43 && fast2LOkLeaf4 then
    evalPaired2LSharedWithKs phiPlainNoGKLeaf4 phiPlainGKLeaf4 plainPlan2LLeaf4
      phiEvenLeaf4 evenPlan2LLeaf4 phiOddLeaf4 [] ksPlainNoGKLeaf4 pt
  else if pt.length == 43 && pairedOkLeaf4 then
    evalPaired phiPlainTableLeaf4 phiEvenLeaf4 phiOddLeaf4 pt
  else phiPLeaf4.eval8 pt
theorem phiFastLeaf4_eq : phiFastLeaf4 = phiPLeaf4.eval := by
  funext pt
  unfold phiFastLeaf4
  split
  · rename_i h
    simp only [fast2LOkLeaf4, pairedOkLeaf4, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hlen, ⟨⟨⟨⟨⟨hEvOk, hOdOk⟩, hPok⟩, hPgk⟩, hPgl⟩, hP2L⟩, hEv2L⟩ := h
    rw [phiPlainNoGKLeaf4, phiPlainGKLeaf4,
      evalPaired2LSharedWithKs_eq phiPlainTableLeaf4 plainPlan2LLeaf4 phiEvenLeaf4 evenPlan2LLeaf4 phiOddLeaf4 [] ksPlainNoGKLeaf4 pt
        hlen hPok hPgk hPgl hP2L hEvOk hEv2L hOdOk (fun _ h => by simp at h),
      evalPaired_eq _ _ _ hEvOk hOdOk]
    simp [phiPLeaf4]
  · split
    · rename_i _ h
      have hp : pt.length = 43 ∧ twinOK false phiEvenLeaf4 = true ∧ twinOK true phiOddLeaf4 = true := by
        simpa [pairedOkLeaf4] using h
      rw [evalPaired_eq _ _ _ hp.2.1 hp.2.2]
      rfl
    · exact PT.eval8_eq _ _
def phiFastLeaf4G (γ : Lvm.FE2) (rxy : List Lvm.FE2) : Lvm.FE2 :=
  if rxy.length == 41 && fast2LOkLeaf4 then
    let g2 := mulE γ γ
    let at4 : Array Lvm.FE2 := #[1, γ, g2, g2]
    evalPaired2LFaSharedWithKs phiPlainNoGKLeaf4 phiPlainGKLeaf4 plainPlan2LLeaf4
      phiEvenLeaf4 evenPlan2LLeaf4 phiOddLeaf4 [] ksPlainNoGKLeaf4
      (fun o => if h : o < 4 then at4[o] else at4.getD (o % 4) 0) rxy
  else
    phiFastLeaf4 ([0, 0] ++ rxy) + γ * phiFastLeaf4 ([1, 0] ++ rxy) +
      (γ * γ) * (phiFastLeaf4 ([0, 1] ++ rxy) + phiFastLeaf4 ([1, 1] ++ rxy))
def phiPlainTablePure4 : PT :=
  let packed := hexToBytes (String.join [pairInner4PurePlainHex0, pairInner4PurePlainHex1])
  match expandRate3Block packed 1678695 with
  | some table => PT.ofLines (phbLines table) 2
  | none => PT.ofClsF #[] #[] 0
def phiEvenTablePure4 : PT :=
  let packed := hexToBytes (String.join [pairInner4PureEvenHex0, pairInner4PureEvenHex1])
  match expandRate3Block packed 1370308 with
  | some table => PT.ofLines (phbLines table) 0
  | none => PT.ofClsF #[] #[] 0
def phiOddTablePure4 : PT :=
  let packed := hexToBytes pairInner4PureOddHex0
  match expandRate3Block packed 199854 with
  | some table => PT.ofLines (phbLines table) 0
  | none => PT.ofClsF #[] #[] 0
def phiEvenPure4 : GK := phiEvenTablePure4.gk.getD 0 default
def phiOddPure4  : GK := phiOddTablePure4.gk.getD 0 default
def phiPPure4    : PT := pairedTable phiPlainTablePure4 phiEvenPure4 phiOddPure4
def pairedOkPure4 : Bool := twinOK false phiEvenPure4 && twinOK true phiOddPure4
def phiPlainNoGKPure4 : PT   := { phiPlainTablePure4 with gk := #[] }
def phiPlainGKPure4   : GK   := phiPlainTablePure4.gk.getD 0 default
def plainPlan2LPure4  : GK2L := buildGK2L phiPlainGKPure4
def evenPlan2LPure4   : GK2L := buildGK2L phiEvenPure4
def fast2LOkPure4 : Bool :=
  pairedOkPure4 && phiPlainTablePure4.okB && (phiPlainTablePure4.gk.size == 1) && (phiPlainGKPure4.l == 11) &&
    gk2lOk phiPlainGKPure4 plainPlan2LPure4 && gk2lOk phiEvenPure4 evenPlan2LPure4
def ksPlainNoGKPure4 : PTKs := PT.ksOf phiPlainNoGKPure4
def phiFastPure4 (pt : List Lvm.FE2) : Lvm.FE2 :=
  if pt.length == 43 && fast2LOkPure4 then
    evalPaired2LSharedWithKs phiPlainNoGKPure4 phiPlainGKPure4 plainPlan2LPure4
      phiEvenPure4 evenPlan2LPure4 phiOddPure4 [] ksPlainNoGKPure4 pt
  else if pt.length == 43 && pairedOkPure4 then
    evalPaired phiPlainTablePure4 phiEvenPure4 phiOddPure4 pt
  else phiPPure4.eval8 pt
theorem phiFastPure4_eq : phiFastPure4 = phiPPure4.eval := by
  funext pt
  unfold phiFastPure4
  split
  · rename_i h
    simp only [fast2LOkPure4, pairedOkPure4, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hlen, ⟨⟨⟨⟨⟨hEvOk, hOdOk⟩, hPok⟩, hPgk⟩, hPgl⟩, hP2L⟩, hEv2L⟩ := h
    rw [phiPlainNoGKPure4, phiPlainGKPure4,
      evalPaired2LSharedWithKs_eq phiPlainTablePure4 plainPlan2LPure4 phiEvenPure4 evenPlan2LPure4 phiOddPure4 [] ksPlainNoGKPure4 pt
        hlen hPok hPgk hPgl hP2L hEvOk hEv2L hOdOk (fun _ h => by simp at h),
      evalPaired_eq _ _ _ hEvOk hOdOk]
    simp [phiPPure4]
  · split
    · rename_i _ h
      have hp : pt.length = 43 ∧ twinOK false phiEvenPure4 = true ∧ twinOK true phiOddPure4 = true := by
        simpa [pairedOkPure4] using h
      rw [evalPaired_eq _ _ _ hp.2.1 hp.2.2]
      rfl
    · exact PT.eval8_eq _ _
def phiFastPure4G (γ : Lvm.FE2) (rxy : List Lvm.FE2) : Lvm.FE2 :=
  if rxy.length == 41 && fast2LOkPure4 then
    let g2 := mulE γ γ
    let at4 : Array Lvm.FE2 := #[1, γ, g2, g2]
    evalPaired2LFaSharedWithKs phiPlainNoGKPure4 phiPlainGKPure4 plainPlan2LPure4
      phiEvenPure4 evenPlan2LPure4 phiOddPure4 [] ksPlainNoGKPure4
      (fun o => if h : o < 4 then at4[o] else at4.getD (o % 4) 0) rxy
  else
    phiFastPure4 ([0, 0] ++ rxy) + γ * phiFastPure4 ([1, 0] ++ rxy) +
      (γ * γ) * (phiFastPure4 ([0, 1] ++ rxy) + phiFastPure4 ([1, 1] ++ rxy))
def ksPlainNoGKBoth4 : PTKs := PTKs.merge ksPlainNoGKPure4 ksPlainNoGKLeaf4
def plainReuse4 : Array ℕ := buildReuseMap plainPlan2LPure4.loPats plainPlan2LLeaf4.loPats
def evenReuse4  : Array ℕ := buildReuseMap evenPlan2LPure4.loPats evenPlan2LLeaf4.loPats
def pairFast2LOk4 : Bool :=
  fast2LOkPure4 && fast2LOkLeaf4 &&
    reuseMapOk plainPlan2LPure4.loPats plainPlan2LLeaf4.loPats plainReuse4 &&
    reuseMapOk evenPlan2LPure4.loPats evenPlan2LLeaf4.loPats evenReuse4
def phiFastInner4Pair (pt : List Lvm.FE2) : Lvm.FE2 × Lvm.FE2 :=
  if pt.length == 43 && pairFast2LOk4 then
    let a := pt.take 2
    let at4 := ((List.range 4).map fun o => eqAtF a o).toArray
    let fa : ℕ → Lvm.FE2 := fun o => if h : o < at4.size then at4[o] else eqAtF a o
    let ctx := mkPaired2LFaCtx (pt.drop 2)
    let tabs := mkPTTabs ksPlainNoGKBoth4 ctx.m ctx.b ctx.sm.lo ctx.st.lo ctx.sb.lo ctx.sm.hi ctx.sb.hi
    let loPlainPure := buildLoVals ctx.wLoPlain plainPlan2LPure4.loPats
    let loPlainLeaf := buildLoValsReuse ctx.wLoPlain plainPlan2LLeaf4.loPats plainReuse4 loPlainPure
    let loEvenPure := buildLoVals ctx.wLoEven evenPlan2LPure4.loPats
    let loEvenLeaf := buildLoValsReuse ctx.wLoEven evenPlan2LLeaf4.loPats evenReuse4 loEvenPure
    (evalPaired2LFaCtxSharedWithLoBothTabs phiPlainNoGKPure4 phiPlainGKPure4 plainPlan2LPure4
       phiEvenPure4 evenPlan2LPure4 phiOddPure4 [] fa ctx tabs loPlainPure loEvenPure,
     evalPaired2LFaCtxSharedWithLoBothTabs phiPlainNoGKLeaf4 phiPlainGKLeaf4 plainPlan2LLeaf4
       phiEvenLeaf4 evenPlan2LLeaf4 phiOddLeaf4 [] fa ctx tabs loPlainLeaf loEvenLeaf)
  else (phiFastPure4 pt, phiFastLeaf4 pt)
theorem phiFastInner4Pair_eq (pt : List Lvm.FE2) :
    phiFastInner4Pair pt = (phiFastPure4 pt, phiFastLeaf4 pt) := by
  unfold phiFastInner4Pair
  split
  · rename_i h
    simp only [pairFast2LOk4, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hlen, ⟨⟨hFastP, hFastL⟩, hRmPlain⟩, hRmEven⟩ := h
    have hPokP : phiPlainTablePure4.okB = true := by
      simp only [fast2LOkPure4, Bool.and_eq_true] at hFastP; exact hFastP.1.1.1.1.2
    have hPokL : phiPlainTableLeaf4.okB = true := by
      simp only [fast2LOkLeaf4, Bool.and_eq_true] at hFastL; exact hFastL.1.1.1.1.2
    have hNoGKP : phiPlainNoGKPure4.okB = true := by
      simp only [phiPlainNoGKPure4, PT.okB, PT.kok, Bool.and_eq_true] at hPokP ⊢
      exact ⟨hPokP.1, ⟨⟨⟨hPokP.2.1.1.1, hPokP.2.1.1.2⟩, by simp⟩, hPokP.2.2⟩⟩
    have hNoGKL : phiPlainNoGKLeaf4.okB = true := by
      simp only [phiPlainNoGKLeaf4, PT.okB, PT.kok, Bool.and_eq_true] at hPokL ⊢
      exact ⟨hPokL.1, ⟨⟨⟨hPokL.2.1.1.1, hPokL.2.1.1.2⟩, by simp⟩, hPokL.2.2⟩⟩
    have hlen41 : (pt.drop 2).length = 41 := by simp [hlen]
    have hcondP : (pt.length == 43 && fast2LOkPure4) = true := by simp [hlen, hFastP]
    have hcondL : (pt.length == 43 && fast2LOkLeaf4) = true := by simp [hlen, hFastL]
    dsimp only
    rw [buildLoVals_eq, buildLoVals_eq, buildLoValsReuse_eq _ _ _ _ hRmPlain, buildLoValsReuse_eq _ _ _ _ hRmEven]
    rw [evalPaired2LFaCtxSharedWithLoBothTabs_eq, evalPaired2LFaCtxSharedWithLoBothTabs_eq]
    rw [evalPaired2LFaCtxSharedWithLoTabs_eq _ hNoGKP ksPlainNoGKBoth4 _ _ _ _ _ _ _ (pt.drop 2) hlen41]
    rw [evalPaired2LFaCtxSharedWithLoTabs_eq _ hNoGKL ksPlainNoGKBoth4 _ _ _ _ _ _ _ (pt.drop 2) hlen41]
    conv_rhs =>
      unfold phiFastPure4 phiFastLeaf4
      rw [ite_eq_left hcondP, ite_eq_left hcondL]
      unfold evalPaired2LSharedWithKs
      rw [evalPaired2LFaCtxSharedWithLoTabs_eq _ hNoGKP ksPlainNoGKPure4 _ _ _ _ _ _ _ (pt.drop 2) hlen41]
      rw [evalPaired2LFaCtxSharedWithLoTabs_eq _ hNoGKL ksPlainNoGKLeaf4 _ _ _ _ _ _ _ (pt.drop 2) hlen41]
  · rfl
def phiFastInner4PairG (γ : Lvm.FE2) (rxy : List Lvm.FE2) : Lvm.FE2 × Lvm.FE2 :=
  if rxy.length == 41 && pairFast2LOk4 then
    let g2 := mulE γ γ
    let at4 : Array Lvm.FE2 := #[1, γ, g2, g2]
    let fa : ℕ → Lvm.FE2 := fun o => if h : o < 4 then at4[o] else at4.getD (o % 4) 0
    let ctx := mkPaired2LFaCtx rxy
    let tabs := mkPTTabs ksPlainNoGKBoth4 ctx.m ctx.b ctx.sm.lo ctx.st.lo ctx.sb.lo ctx.sm.hi ctx.sb.hi
    let loPlainPure := buildLoVals ctx.wLoPlain plainPlan2LPure4.loPats
    let loPlainLeaf := buildLoValsReuse ctx.wLoPlain plainPlan2LLeaf4.loPats plainReuse4 loPlainPure
    let loEvenPure := buildLoVals ctx.wLoEven evenPlan2LPure4.loPats
    let loEvenLeaf := buildLoValsReuse ctx.wLoEven evenPlan2LLeaf4.loPats evenReuse4 loEvenPure
    (evalPaired2LFaCtxSharedWithLoBothTabs phiPlainNoGKPure4 phiPlainGKPure4 plainPlan2LPure4
       phiEvenPure4 evenPlan2LPure4 phiOddPure4 [] fa ctx tabs loPlainPure loEvenPure,
     evalPaired2LFaCtxSharedWithLoBothTabs phiPlainNoGKLeaf4 phiPlainGKLeaf4 plainPlan2LLeaf4
       phiEvenLeaf4 evenPlan2LLeaf4 phiOddLeaf4 [] fa ctx tabs loPlainLeaf loEvenLeaf)
  else (phiFastPure4G γ rxy, phiFastLeaf4G γ rxy)
end Lvm6.V
end
section
set_option autoImplicit false
namespace Lvm6.SP
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front (Doomed Stable)
open LeanVM.Protocol.KeccakGkr (RegionValid)
open Lvm.E2V Lvm6.K
open Lvm.ASM (εS)
open Finset
def yOf (q : Stack) (l x : ℕ) : K := q (x + 2 ^ 12 * (736 + l))
def xOf (q : Stack) (i l : ℕ) : K := q (i + 2 ^ 10 * (2848 + l))
theorem stepMleF_eq (w : ℕ) (pt : List E2) (f : ℕ → K) : stepMleF w pt f = stepMleK w pt f := rfl
theorem eqPtN {m : ℕ} {p : List E2} (hp : p.length = m) (x : ℕ) : eqPt p (boolPt m x) = eqAtF p x := by
  have e := K.eqPt_boolPt p x
  rwa [hp] at e
theorem stepMleN {m : ℕ} {p : List E2} (hp : p.length = m) (q : Stack) :
    ∑ x : Fin (2 ^ m), eqPt p (boolPt m x) * algebraMap K E2 (q x) = stepMleK m p q := by
  rw [Fin.sum_univ_eq_sum_range (fun x ↦ eqPt p (boolPt m x) * algebraMap K E2 (q x))]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [eqPtN hp]
theorem pt_holds {m : ℕ} {p : List E2} (hp : p.length = m) {v : E2} {q : Stack}
    (hH : StackClaim6.Holds m (fun pt ↦ eqPt p pt, v) q) : stepMleK m p q = v := by
  unfold StackClaim6.Holds at hH
  dsimp only at hH
  rw [← hH, stepMleN hp]
theorem sum_holds {m : ℕ} {ι : Type} (s : Finset ι) (a : ι → E2) (p : ι → List E2)
    (hp : ∀ i ∈ s, (p i).length = m) {v : E2} {q : Stack}
    (hH : StackClaim6.Holds m (fun pt ↦ ∑ i ∈ s, a i * eqPt (p i) pt, v) q) :
    ∑ i ∈ s, a i * stepMleK m (p i) q = v := by
  unfold StackClaim6.Holds at hH
  dsimp only at hH
  rw [← hH]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [← stepMleN (hp i hi), Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by ring
theorem sum_block {h k o : ℕ} {a : List E2} (ha : a.length = h) (ho : o < 2 ^ k) (G : ℕ → E2) :
    ∑ n ∈ range (2 ^ (h + k)), eqAtF (a ++ bitsF o k) n * G n =
      ∑ x ∈ range (2 ^ h), eqAtF a x * G (x + 2 ^ h * o) := by
  have e := col_splitF (s := (bitsF o k : List E2)) ha G
  rw [bitsF_length] at e
  rw [e]
  exact sum_eqAtF_bitsF ho (fun o ↦ ∑ x ∈ range (2 ^ h), eqAtF a x * G (x + 2 ^ h * o))
theorem blockN {m h k o : ℕ} {a : List E2} (ha : a.length = h) (hk : h + k = m) (ho : o < 2 ^ k)
    (q : ℕ → K) : stepMleK m (a ++ bitsF o k) q = stepMleK h a (fun x ↦ q (x + 2 ^ h * o)) := by
  unfold stepMleK
  rw [← hk]
  exact sum_block ha ho (fun n ↦ kF (q n))
theorem stepMleK_bits {m w : ℕ} (hw : w < 2 ^ m) (q : ℕ → K) :
    stepMleK m (bitsF w m : List E2) q = kF (q w) := by
  unfold stepMleK
  exact sum_eqAtF_bitsF hw (fun n ↦ kF (q n))
variable {β : Type} [Finite β] {C : List Ev → Set β}
end Lvm6.SP
end
section
set_option autoImplicit false
namespace Lvm6.Node.Dep
open Lvm Lvm.Loop Lvm.Typed LeanVM.Protocol LeanVM.Parameters
open Lvm6.Ty (TInst6)
open Lvm6.Ty.TInst6 (comCell)
open Lvm6.SP (xOf yOf)
open Lvm6.KSP (KSFam KSParams)
def ksCellB (Ti : TInst6) (n t : ℕ) : Bool :=
  (Ti.lay.cst? n).isNone && decide (Ti.src? (Ti.lay.wordK n) = some .ks) && decide (Ti.ksW (Ti.lay.wordK n) = t)
def ksAliasPB (P : KSParams) (Ti : TInst6) : Bool :=
  P.fams.all fun f ↦ (List.range f.rows).all fun r ↦ (List.range f.w).all fun l ↦
    ksCellB Ti (f.c0 + f.w * r + l) (f.tgt r l)
section
variable {Ti : TInst6} (L : Lvm.M3.Lay) (pw : ℕ → FK) (p : Column L.nuMain × Column L.nuRec)
end
section
variable {Ti : TInst6} (L : Lvm.M3.Lay) (pw : ℕ → FK) (p : Column L.nuMain × Column L.nuRec)
end
end Lvm6.Node.Dep
end
