-- Pure-Leaf_16 (`P17L`, version `0x04`) WHIR 2-level opening, `M = 21` tree projection, 1-map ring switch,
-- composed verifier program `progLeaf`, knowledge certificate `KLeaf`, fast `FE2` twin `FLeaf`, and
-- executable verifier `VLeaf := VS6M magicLeaf (toVL P17L) FLeaf`.
import Lvm6ParamsLeaf16
import Lvm6LeafQ
import Lvm6WhirGW
import Lvm6WhirFollow
import Lvm6WhirOpen
import Lvm6WhirCommit
import Lvm6KTreeSpec
import Lvm6KS6
import Lvm6MultiaffPhases
import Lvm6VTwF
import Lvm6VQueries
import Lvm6XExt
import Lvm6CertExt

set_option autoImplicit false

namespace Lvm6.Leaf

open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir.AffineCombiner
open LeanVM.Protocol.EndToEnd.Front
open Lvm Lvm.E2V Lvm.FS Lvm.T Lvm6.Whir Lvm6.Ring Lvm6.V
open Polynomial Finset
open scoped ENNReal NNReal

/-! ## 1. Pure-Leaf_16 two-level WHIR ladder (`M = 21`, `ht = [21, 19]`, `fold = [6, 6]`, `tail = 9`) -/

def plLeaf : PLv := Lvm6.ParamsLeaf16.levels

theorem roundsCheck_plLeaf : roundsCheckOf plLeaf = true := by decide +kernel

theorem midLeaf0_row : midRow P17L plLeaf 0 = ⟨0, 14, 6, 21, 9, 6, 19, 6, 38, 6, 19, 19788 - 6⟩ := by
  decide +kernel

theorem finLeaf_row : finRow P17L 1 = ⟨9, 6, 19, 3, 24, 6, 18⟩ := by
  decide +kernel

theorem midLeaf0_valid : (midRow P17L plLeaf 0).Ok plLeaf := by decide +kernel
theorem finLeaf_valid : FinRowI.Ok plLeaf 1 (finRow P17L 1) := by decide +kernel

noncomputable def midLeaf0Base : MidLv E2 WtE (2 ^ 21) 6 (2 ^ 19) 6 :=
  midAt P17L plLeaf 0 midLeaf0_valid

noncomputable def midLeaf0 : MidLv E2 WtE (2 ^ 21) 6 (2 ^ 19) 6 :=
  { midLeaf0Base with
    vals := Lvm6.Leaf.Dep.valsE64 true 21 6 15 (by norm_num)
    word := Lvm6.Leaf.Dep.wordE64 true 0 (0 + 6) 21 }

noncomputable def finLeaf : FinLv E2 WtE (2 ^ 19) 6 :=
  finEOfI plLeaf 1 9 6 19 3 24 6 18
    finLeaf_valid.hκ finLeaf_valid.hℓ finLeaf_valid.hℓ' finLeaf_valid.hh
    finLeaf_valid.hc finLeaf_valid.hch finLeaf_valid.ht

noncomputable def ladLeaf : Lad E2 WtE (2 ^ 21) 6 :=
  .mid midLeaf0 (.fin finLeaf)

private theorem midOK_swap {n ℓ n' ℓ' a i' d' : ℕ} {dom' : Fin n' ↪ E2} {WOK' : WtE.Wt (0 + ℓ') → Prop}
    {M : MidLv E2 WtE n ℓ n' ℓ'} (hM : MidOK chalE2 εW M a i' dom' d' WOK')
    (vals' : List (Whir.Rnd E2) → List E2 → (Fin M.L.t → Fin n) → List (List K) → Fin M.L.t → E2)
    (word' : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word) → Wd E2 n (0 + ℓ))
    (hstab' : ∀ cs c, cs.length = M.i + 1 → word' (cs ++ [c]) = word' cs)
    (hread' : ∀ rs h, (commits h).length = M.i + 2 → ∀ ps rows,
      answer h M.i (List.ofFn fun k ↦ (ps k : ℕ)) = some rows → ∀ hi,
        vals' rs hi ps rows = fun k ↦ foldsQ M.L.dom ℓ rs (word' (commits h)) lane0 (ps k) -
          (M.L.hp hi lane0).eval (M.L.dom (ps k))) :
    MidOK chalE2 εW { M with vals := vals', word := word' } a i' dom' d' WOK' :=
  { hM with hstab := hstab', hread := hread' }

theorem midLeaf0_ok : MidOK chalE2 εW midLeaf0 (271553 - 6) finLeaf.i finLeaf.Fv.dom finLeaf.Fv.d finLeaf.WOK :=
  midOK_swap (midOK_At roundsCheck_plLeaf 0 midLeaf0_valid)
    (Lvm6.Leaf.Dep.valsE64 true 21 6 15 (by norm_num))
    (Lvm6.Leaf.Dep.wordE64 true 0 (0 + 6) 21)
    (fun cs c hl ↦ Lvm6.Leaf.Dep.wordE64_append true 0 (0 + 6) 21 cs c hl)
    (fun rs h₀ _ ps rows hans hi ↦ Lvm6.Leaf.Dep.hread_valsE64 true 0 21 6 15 (by norm_num) rs h₀ ps rows hans hi)

theorem ladLeaf_ok : LadOK chalE2 εW ladLeaf (271553 - 6) :=
  ⟨midLeaf0_ok,
    finOK_EOfI roundsCheck_plLeaf 1 9 6 19 3 24 6 18
      finLeaf_valid.hκ finLeaf_valid.hℓ finLeaf_valid.hℓ' finLeaf_valid.hh
      finLeaf_valid.hc finLeaf_valid.hch finLeaf_valid.ht
      finLeaf_valid.hi finLeaf_valid.hgq finLeaf_valid.hN
      finLeaf_valid.hD finLeaf_valid.hk finLeaf_valid.hq⟩

theorem ladLeaf_i : ladLeaf.i = 0 := rfl
theorem ladLeaf_dom : ladLeaf.dom = domE 21 (by norm_num) := rfl
theorem ladLeaf_d : ladLeaf.d = 2 ^ 15 - 1 + 6 := rfl
theorem ladLeaf_word : ladLeaf.word = Lvm6.Leaf.Dep.wordE64 true 0 (0 + 6) 21 := rfl

theorem midLeaf0_eq : midLeaf0.L = (midEOf plLeaf 0 14 6 21 9 6 19 6 38 6 19 (19788 - 6) true
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).L := rfl

theorem finLeaf_eq : finLeaf = finEOfI plLeaf 1 9 6 19 3 24 6 18
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) := rfl

/-- First 21 entries of a list, zero-padded (`M = 21`). -/
def padLeaf (y : List E2) : List E2 := List.ofFn fun i : Fin 21 ↦ y.getD i 0

/-- Level-0 weight of a batched claim on `M = 21` variables (`6` lane bits first, `15` message bits). -/
noncomputable def w₀Leaf (cl : StackClaim6) : WtE.Wt (0 + 6) :=
  (15, fun y ↦ cl.1 ((padLeaf y).drop 6 ++ (padLeaf y).take 6))

/-- Pure-Leaf_16 WHIR opening program. -/
noncomputable def whirPLeaf (cl : StackClaim6) : VerifierProgram Bool :=
  ladP chalE2 ladLeaf (w₀Leaf cl) cl.2

def opsLeafOpen : List Op :=
  (List.replicate 6 roundOps).flatten ++ (tailOps 6 19 128 14 6 0 ++
    ((List.replicate 6 roundOps).flatten ++ (List.replicate 518 .rd ++
      ([.smp] ++ ((.rd :: List.replicate 4 .smp) ++ ([.opn 1] ++ sumOps 9))))))

theorem opsLeafOpen_eq : opsOf P17L.levs P17L.openPart = opsLeafOpen := by decide +kernel

theorem whirPLeaf_follows (cl : StackClaim6) :
    Follows (whirPLeaf cl) (opsOf P17L.levs P17L.openPart) := by
  rw [opsLeafOpen_eq]
  exact follows_ladP_mid midLeaf0 _ _ (fun _ _ ↦ follows_ladP_finE _ 1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) _ _

/-! ## 2. Level-0 decoding, ball, OOD candidate seam (`IDLeaf`), and opening specs -/

/-- Decoded stack of a level-0 tuple (`64` `K`-lanes × `2^15` message positions = `2^21` words). -/
noncomputable def decLeafS (U : Tup E2 (0 + 6)) : Stack := fun x ↦
  (lowMsgF 15 (U fun i ↦ x.testBit (15 + i)) fun i ↦ x.testBit i).re

/-- Level-0 ball of a history (`A₀ = 271,553 - 6`, `d₀ = 2^15 - 1 + 6`). -/
def ballLeaf (h : List Ev) : Set Stack :=
  {q | q ∈ ball ladLeaf decLeafS (271553 - 6) h}

theorem wordE_im6 (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) (u : Fin (0 + 6) → Bool) (p : Fin (2 ^ 21)) :
    (Lvm6.Leaf.Dep.wordE64 true 0 (0 + 6) 21 cs u p).im = 0 := by
  unfold Lvm6.Leaf.Dep.wordE64
  split
  · simp [Lvm6.Leaf.Dep.laneVal64, QuadraticAlgebra.algebraMap_im]
  · rfl

theorem lane_liftsLeaf (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) (U : Tup E2 (0 + 6))
    (hU : DegLE (2 ^ 15 - 1 + 6) U)
    (hag : 271553 - 6 ≤ (agree (domE 21 (by norm_num)) U (Lvm6.Leaf.Dep.wordE64 true 0 (0 + 6) 21 cs)).card)
    (u : Fin (0 + 6) → Bool) : U u ∈ Polynomial.lifts (algebraMap K E2) := by
  rw [Polynomial.lifts_iff_coeff_lifts]
  intro j
  refine coeff_mem_range_of_agree (U u) (hU u) (fun p : Fin (2 ^ 21) ↦ K.ofBits p) (fun p q hpq ↦ ?_)
    (agree (domE 21 (by norm_num)) U (Lvm6.Leaf.Dep.wordE64 true 0 (0 + 6) 21 cs)) (by norm_num at hag ⊢; omega)
    (fun x hx ↦ ?_) j
  · have hp : (p : ℕ) < 2 ^ 64 := lt_of_lt_of_le p.isLt (by norm_num)
    have hq : (q : ℕ) < 2 ^ 64 := lt_of_lt_of_le q.isLt (by norm_num)
    exact Fin.ext (ofBits_injOn hp hq hpq)
  · rw [mem_agree] at hx
    have := hx u
    rw [show domE 21 (by norm_num) x = algebraMap K E2 (K.ofBits x) from rfl] at this
    rw [this, wordE_im6]

theorem algebraMap_re_lowMsgF_leaf (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) (U : Tup E2 (0 + 6))
    (hU : DegLE (2 ^ 15 - 1 + 6) U)
    (hag : 271553 - 6 ≤ (agree (domE 21 (by norm_num)) U (Lvm6.Leaf.Dep.wordE64 true 0 (0 + 6) 21 cs)).card)
    (u : Fin (0 + 6) → Bool) (c : Fin 15 → Bool) :
    algebraMap K E2 (lowMsgF 15 (U u) c).re = lowMsgF 15 (U u) c := by
  obtain ⟨Q, hQ⟩ := Polynomial.mem_lifts _ |>.mp (lane_liftsLeaf cs U hU hag u)
  rw [← hQ, lowMsgF_map (by norm_num)]
  rfl

noncomputable def idxLeaf : (Fin (0 + 6) → Bool) × (Fin 15 → Bool) ≃ Fin (2 ^ 21) :=
  (Equiv.prodComm _ _).trans <| (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans <|
    (Equiv.arrowCongr finSumFinEquiv (Equiv.refl Bool)).trans (bitsEquiv 21)

theorem testBit_idxLeaf (p : (Fin (0 + 6) → Bool) × (Fin 15 → Bool)) (i : Fin 21) :
    (idxLeaf p : ℕ).testBit i = Fin.append p.2 p.1 i := by
  rw [← bitsEquiv_symm_apply]
  simp only [idxLeaf, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.arrowCongr_apply,
    Equiv.refl_apply, Function.comp_apply, Equiv.prodComm_apply, Prod.swap]
  obtain ⟨u, c⟩ := p
  refine Fin.addCases (m := 15) (n := 6) (fun a ↦ ?_) (fun b ↦ ?_) i
  · simp only [Fin.append_left]
    exact congrArg (Sum.elim c u) (finSumFinEquiv_symm_apply_castAdd a)
  · simp only [Fin.append_right]
    exact congrArg (Sum.elim c u) (finSumFinEquiv_symm_apply_natAdd b)

theorem boolPt_idxLeaf (p : (Fin (0 + 6) → Bool) × (Fin 15 → Bool)) :
    boolPt 21 (idxLeaf p) = bl p.2 ++ bl p.1 := by
  rw [Whir.boolPt_eq, bl, bl, ← List.ofFn_fin_append]
  congr 1
  funext i
  rw [testBit_idxLeaf]
  refine Fin.addCases (m := 15) (n := 6) (fun a ↦ ?_) (fun b ↦ ?_) i <;>
    simp [Fin.append_left, Fin.append_right]

theorem decLeafS_idxLeaf (U : Tup E2 (0 + 6)) (p : (Fin (0 + 6) → Bool) × (Fin 15 → Bool)) :
    decLeafS U (idxLeaf p) = (lowMsgF 15 (U p.1) p.2).re := by
  have e1 : (fun i : Fin (0 + 6) ↦ (idxLeaf p : ℕ).testBit (15 + i)) = p.1 := by
    funext i
    have := testBit_idxLeaf p (Fin.natAdd 15 i)
    rwa [Fin.val_natAdd, Fin.append_right] at this
  have e2 : (fun i : Fin 15 ↦ (idxLeaf p : ℕ).testBit i) = p.2 := by
    funext i
    have := testBit_idxLeaf p (Fin.castAdd 6 i)
    rwa [Fin.val_castAdd, Fin.append_left] at this
  show (lowMsgF 15 (U fun i ↦ (idxLeaf p : ℕ).testBit (15 + i)) fun i ↦ (idxLeaf p : ℕ).testBit i).re = _
  rw [e1, e2]

theorem den_w₀Leaf (cl : StackClaim6) (U : Tup E2 (0 + 6)) :
    WtE.den (w₀Leaf cl) U = ∑ u : Fin (0 + 6) → Bool, ∑ c : Fin 15 → Bool,
      cl.1 ((bl u ++ bl c).drop 6 ++ (bl u ++ bl c).take 6) * lowMsgF 15 (U u) c := by
  show denE (m := 0 + 6) 15 (w₀Leaf cl).2 U = _
  simp only [denE, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  have hp : padLeaf (bl u ++ bl c) = bl u ++ bl c :=
    List.ext_getElem (by simp [padLeaf, bl]) fun i h1 h2 ↦ by
      simp only [padLeaf, List.getElem_ofFn]
      rw [List.getD_eq_getElem _ _ h2]
  simp only [w₀Leaf, hp]

theorem hholdLeaf (cl : StackClaim6) (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) (U : Tup E2 (0 + 6))
    (hU : DegLE (2 ^ 15 - 1 + 6) U)
    (hag : 271553 - 6 ≤ (agree (domE 21 (by norm_num)) U (Lvm6.Leaf.Dep.wordE64 true 0 (0 + 6) 21 cs)).card)
    (hW : WtE.den (w₀Leaf cl) U = cl.2) : cl.Holds 21 (decLeafS U) := by
  unfold StackClaim6.Holds
  rw [← hW, den_w₀Leaf, ← idxLeaf.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  have hlen : (bl u).length = 6 := by simp [bl]
  rw [boolPt_idxLeaf, decLeafS_idxLeaf, algebraMap_re_lowMsgF_leaf cs U hU hag u c,
    List.drop_left' hlen, List.take_left' hlen]

theorem eqPt_rotLeaf (b p : List E2) (hb : b.length = 21) (hp : p.length = 21) :
    eqPt b (p.drop 6 ++ p.take 6) = eqPt (b.drop 15 ++ b.take 15) p := by
  unfold eqPt
  conv_lhs => rw [← List.take_append_drop 15 b]
  conv_rhs => rw [← List.take_append_drop 6 p]
  rw [List.zipWith_append (by simp [hb, hp]), List.zipWith_append (by simp [hb, hp]),
    List.prod_append, List.prod_append, mul_comm]

theorem MA_w₀Leaf (cl : StackClaim6) (hcl : cl.Multiaffine 21) : MA 21 (w₀Leaf cl).2 := by
  have hfun : (w₀Leaf cl).2 = fun y ↦ ∑ x : Fin (2 ^ 21), cl.1 (boolPt 21 x) *
      eqPt ((boolPt 21 x).drop 15 ++ (boolPt 21 x).take 15) (padN 21 y) := by
    funext y
    show cl.1 ((padLeaf y).drop 6 ++ (padLeaf y).take 6) = _
    have hl : ((padLeaf y).drop 6 ++ (padLeaf y).take 6).length = 21 := by simp [padLeaf]
    rw [hcl _ hl]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [eqPt_rotLeaf _ _ (by simp [boolPt]) (by simp [padLeaf])]
    rfl
  rw [hfun]
  refine MA_sum _ _ fun x _ ↦ MA_mul_const _ ?_
  have hlen : ((boolPt 21 x).drop 15 ++ (boolPt 21 x).take 15).length = 21 := by simp [boolPt]
  have := MA_eqPt_padN ((boolPt 21 x).drop 15 ++ (boolPt 21 x).take 15)
  rwa [hlen] at this

theorem openSpecLeaf (cl : StackClaim6) (hcl : cl.Multiaffine 21) :
    Nonempty (Spec (whirPLeaf cl)
      (fun h ↦ (commits h).length = 1 ∧ Doomed ballLeaf (fun q ↦ cl.Holds 21 q) h)
      (fun b _ ↦ b = false) Lvm6.εI 0 0) :=
  openSpecL ladLeaf (271553 - 6) ladLeaf_ok decLeafS (fun q ↦ cl.Holds 21 q) (w₀Leaf cl) cl.2
    ⟨rfl, MA_w₀Leaf cl hcl⟩ fun cs U hU hag hW ↦ hholdLeaf cl cs U hU hag hW

/-- Extractor facts for `whirPLeaf cl`. -/
def GWLeaf (cl : StackClaim6) (h : List Ev) : Prop :=
  ∃ N₀, (commits (h.take N₀)).length = 1 ∧
    (whirPLeaf cl).after (h.drop N₀) = some (.ret true) ∧
    OpenSem WtE chalE2 ladLeaf (w₀Leaf cl) cl.2 (271553 - 6) (commits h) (h.drop N₀)

theorem openGoodLeaf (cl : StackClaim6) :
    Nonempty (Spec (whirPLeaf cl) (fun h ↦ (commits h).length = 1)
      (fun b h ↦ b = true → GWLeaf cl h) Lvm6.εI 0 0) := by
  refine ⟨Spec.atLen fun N ↦ ?_⟩
  have hR : ∀ h₀ l b, ((commits h₀).length = ladLeaf.i + 1 ∧ h₀.length = N) →
      (whirPLeaf cl).Reach h₀ l → (whirPLeaf cl).after l = some (.ret b) →
      (whirPLeaf cl).after ((h₀ ++ l).drop N) = some (.ret b) ∧ (commits ((h₀ ++ l).take N)).length = 1 :=
    fun h₀ l b hp _ ha ↦ by
      refine ⟨by rw [← hp.2]; simpa using ha, ?_⟩
      have hi : ladLeaf.i + 1 = 1 := rfl
      rw [← hp.2]; simpa [hi] using hp.1
  exact (((ladSpecU ladLeaf (271553 - 6) ladLeaf_ok (w₀Leaf cl) cl.2 N).mono
    (fun _ hp ↦ hp) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).traceAnd
    (fun b h ↦ (whirPLeaf cl).after (h.drop N) = some (.ret b) ∧ (commits (h.take N)).length = 1) hR).mono
    (fun _ hp ↦ hp) (fun b h hp hb ↦ ⟨N, hp.2.2, hb ▸ hp.2.1, hp.1 hb⟩) le_rfl le_rfl le_rfl

/-- OOD point (21 draws), value, and claim 0 of a Pure-Leaf_16 history. -/
def oodZLeaf (h : List Ev) : List E2 := ((h.drop (firstCommit h + 3)).take 21).map evVal
def oodYLeaf (h : List Ev) : E2 := (h[firstCommit h + 24]?.map evVal).getD 0
def claim0Leaf (h : List Ev) : StackClaim6 := (fun pt ↦ eqPt (oodZLeaf h) pt, oodYLeaf h)
def HasOodLeaf (h : List Ev) : Prop := commits h ≠ [] ∧ firstCommit h + 25 ≤ h.length

theorem HasOodLeaf.append {h : List Ev} (hp : HasOodLeaf h) (l : List Ev) : HasOodLeaf (h ++ l) :=
  ⟨by rw [commits_app]; exact fun he ↦ hp.1 (List.append_eq_nil_iff.mp he).1, by
    rw [firstCommit_append l hp.1, List.length_append]; have := hp.2; omega⟩

theorem claim0Leaf_append {h : List Ev} (hp : HasOodLeaf h) (l : List Ev) :
    claim0Leaf (h ++ l) = claim0Leaf h := by
  have hf := firstCommit_append l hp.1
  have hl := hp.2
  unfold claim0Leaf oodZLeaf oodYLeaf
  rw [hf, List.getElem?_append_left (by omega), List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by simp; omega)]

theorem ballLeaf_append {h : List Ev} (hc : commits h ≠ []) (l : List Ev) :
    ballLeaf (h ++ l) = ballLeaf h := by
  have hw : Lvm6.Leaf.Dep.wordE64 true 0 (0 + 6) 21 (commits (h ++ l)) =
      Lvm6.Leaf.Dep.wordE64 true 0 (0 + 6) 21 (commits h) := by
    funext u p
    rw [commits_app]
    simp only [Lvm6.Leaf.Dep.wordE64]
    rw [List.getElem?_append_left (List.length_pos_of_ne_nil hc)]
  show ball ladLeaf decLeafS _ (h ++ l) = ball ladLeaf decLeafS _ h
  unfold ball
  simp only [ladLeaf_word, hw]

def candsLeaf (h : List Ev) : Set Stack := {q | q ∈ ballLeaf h ∧ (claim0Leaf h).Holds 21 q}
def pinnedLeaf (h : List Ev) : Prop := HasOodLeaf h ∧ (candsLeaf h).Subsingleton

theorem candsLeaf_append {h : List Ev} (hp : HasOodLeaf h) (l : List Ev) :
    candsLeaf (h ++ l) = candsLeaf h := by
  unfold candsLeaf
  rw [ballLeaf_append hp.1, claim0Leaf_append hp]

theorem ballLeaf_eq (h : List Ev) : ballLeaf h = decLeafS '' ↑(tupleList (domE 21 (by norm_num))
    (Lvm6.Leaf.Dep.wordE64 true 0 (0 + 6) 21 (commits h)) (271553 - 6) (2 ^ 15 - 1 + 6)) := by
  show ball ladLeaf decLeafS _ h = _
  unfold ball
  congr 1
  ext U
  simp only [Set.mem_setOf_eq, Finset.mem_coe, mem_tupleList]
  rfl

theorem ballLeaf_card (h : List Ev) : (ballLeaf h).Finite ∧ (ballLeaf h).ncard ≤ 99 := by
  rw [ballLeaf_eq]
  refine ⟨Set.Finite.image _ (Finset.finite_toSet _), (Set.ncard_image_le (Finset.finite_toSet _)).trans ?_⟩
  rw [Set.ncard_coe_finset]
  refine (card_tupleList_le_jl _ _ _ _ (by norm_num)).trans ?_
  decide +kernel

/-- Candidate seam of Pure-Leaf_16 (`L₀ = 99`). -/
noncomputable def IDLeaf : OpeningIface where
  cands := candsLeaf
  pinned := pinnedLeaf
  pinned_append h l hp := ⟨hp.1.append l, by rw [candsLeaf_append hp.1]; exact hp.2⟩
  pinned_sub _ hp := hp.2
  ball := ballLeaf
  L₀ := 99
  ball_card h _ := ballLeaf_card h
  ball_append h l hp := ballLeaf_append hp.1.1 l
  cands_append h l hp := candsLeaf_append hp.1 l
  cands_sub _ _ hq := hq.1

/-! ## 3. Commit phase (`commit6 P17L`) -/

def commitLeaf : VerifierProgram StackClaim6 := commit6 P17L

theorem commitLeaf_follows : Follows commitLeaf (opsOf P17L.levs P17L.commitPart) :=
  commit6_follows P17L

theorem commitLeaf_ma : RetAll (fun c : StackClaim6 ↦ c.Multiaffine 21) commitLeaf :=
  commit6_ma P17L

private noncomputable def ballCLeaf (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) : Set Stack :=
  decLeafS '' ↑(tupleList (domE 21 (by norm_num)) (Lvm6.Leaf.Dep.wordE64 true 0 (0 + 6) 21 cs) (271553 - 6)
    (2 ^ 15 - 1 + 6))

private noncomputable def evalSLeaf (w : List E2 → E2) (q : Stack) : E2 :=
  ∑ x : Fin (2 ^ 21), w (boolPt 21 x) * algebraMap K E2 (q x)

private def GoodWLeaf (w : List E2 → E2) (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) : Prop :=
  ∀ q ∈ ballCLeaf cs, ∀ q' ∈ ballCLeaf cs, q ≠ q' → evalSLeaf w q ≠ evalSLeaf w q'

private noncomputable def tabQLeaf (q : Stack) : (Fin 21 → Bool) → E2 :=
  fun b ↦ algebraMap K E2 (q (bitsToNat b))

private theorem boolPt_bits21 (b : Fin 21 → Bool) :
    boolPt 21 (bitsToNat b) = List.ofFn fun i : Fin 21 ↦ if b i then (1 : E2) else 0 := by
  rw [Whir.boolPt_eq]
  exact List.ofFn_inj.mpr (funext fun i ↦ by rw [testBit_bitsToNat])

private theorem evalSLeaf_eq_mle (u : Fin 21 → E2) (q : Stack) :
    evalSLeaf (fun pt ↦ eqPt (List.ofFn u) pt) q = mleEval u (tabQLeaf q) := by
  unfold evalSLeaf
  rw [← (bitsEquiv 21).sum_comp]
  simp only [mleEval, mlePoly, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_mul,
    MvPolynomial.eval_C, map_prod]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [bitsEquiv_val, boolPt_bits21, Whir.eqPt_ofFn, mul_comm]
  unfold tabQLeaf
  refine congrArg _ (Finset.prod_congr rfl fun i _ ↦ ?_)
  by_cases hb : b i
  · simp only [hb, ↓reduceIte, mul_one, CharTwo.add_self_eq_zero, mul_zero, add_zero, MvPolynomial.eval_X]
  · simp only [hb, Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add, add_zero, mul_one,
      map_sub, MvPolynomial.eval_X, map_one]
    rw [CharTwo.sub_eq_add]

private theorem decLeafS_periodic (U : Tup E2 (0 + 6)) (x : ℕ) :
    decLeafS U x = decLeafS U (bitsToNat fun i : Fin 21 ↦ x.testBit i) := by
  have e1 : (fun i : Fin (0 + 6) ↦ (bitsToNat fun i : Fin 21 ↦ x.testBit i).testBit (15 + i)) =
      fun i : Fin (0 + 6) ↦ x.testBit (15 + i) := funext fun i ↦
    testBit_bitsToNat (fun i : Fin 21 ↦ x.testBit i) (Fin.natAdd 15 i)
  have e2 : (fun i : Fin 15 ↦ (bitsToNat fun i : Fin 21 ↦ x.testBit i).testBit i) =
      fun i : Fin 15 ↦ x.testBit i := funext fun i ↦
    testBit_bitsToNat (fun i : Fin 21 ↦ x.testBit i) (Fin.castAdd 6 i)
  show _ = (lowMsgF 15 (U fun i ↦ (bitsToNat fun i : Fin 21 ↦ x.testBit i).testBit (15 + i))
    fun i ↦ (bitsToNat fun i : Fin 21 ↦ x.testBit i).testBit i).re
  rw [e1, e2]
  rfl

private theorem tabQLeaf_ne {cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)} {q q' : Stack}
    (hq : q ∈ ballCLeaf cs) (hq' : q' ∈ ballCLeaf cs) (hne : q ≠ q') : tabQLeaf q ≠ tabQLeaf q' := by
  obtain ⟨U, -, rfl⟩ := hq
  obtain ⟨U', -, rfl⟩ := hq'
  intro ht
  apply hne
  funext x
  rw [decLeafS_periodic U x, decLeafS_periodic U' x]
  exact (algebraMap K E2).injective (congrFun ht _)

private theorem ballCLeaf_finite (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) : (ballCLeaf cs).Finite :=
  Set.Finite.image _ (Finset.finite_toSet _)

private theorem ballCLeaf_card (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) :
    (ballCLeaf_finite cs).toFinset.card ≤ 99 := by
  rw [← Set.ncard_eq_toFinset_card _ (ballCLeaf_finite cs)]
  unfold ballCLeaf
  refine (Set.ncard_image_le (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  refine (card_tupleList_le_jl _ _ _ _ (by norm_num)).trans ?_
  decide +kernel

open Classical in
private theorem card_collideLeaf_le (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) :
    (univ.filter fun u : Fin 21 → E2 ↦ ¬ GoodWLeaf (fun pt ↦ eqPt (List.ofFn u) pt) cs).card ≤
      Nat.choose 99 2 * 21 * Fintype.card E2 ^ 20 := by
  set B := (ballCLeaf_finite cs).toFinset
  let bad : Finset Stack → Finset (Fin 21 → E2) := fun s ↦
    univ.filter fun u ↦ ∃ q ∈ s, ∃ q' ∈ s, q ≠ q' ∧ mleEval u (tabQLeaf q) = mleEval u (tabQLeaf q')
  have hsub : (univ.filter fun u : Fin 21 → E2 ↦ ¬ GoodWLeaf (fun pt ↦ eqPt (List.ofFn u) pt) cs) ⊆
      (B.powersetCard 2).biUnion bad := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, GoodWLeaf, not_forall, not_not, exists_prop] at hu
    obtain ⟨q, hq, q', hq', hne, he⟩ := hu
    refine Finset.mem_biUnion.mpr ⟨{q, q'}, Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hne⟩, ?_⟩
    · intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact (ballCLeaf_finite cs).mem_toFinset.mpr hq
      · rw [Finset.mem_singleton.mp hr]; exact (ballCLeaf_finite cs).mem_toFinset.mpr hq'
    · simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨q, by simp, q', by simp, hne, ?_⟩
      rwa [evalSLeaf_eq_mle, evalSLeaf_eq_mle] at he
  have hbad : ∀ s ∈ B.powersetCard 2, (bad s).card ≤ 21 * Fintype.card E2 ^ 20 := by
    intro s hs
    obtain ⟨hsB, hs2⟩ := Finset.mem_powersetCard.mp hs
    obtain ⟨q, q', hne, rfl⟩ := Finset.card_eq_two.mp hs2
    have hq := (ballCLeaf_finite cs).mem_toFinset.mp (hsB (Finset.mem_insert_self q {q'}))
    have hq' := (ballCLeaf_finite cs).mem_toFinset.mp
      (hsB (Finset.mem_insert_of_mem (Finset.mem_singleton_self q')))
    refine le_trans (Finset.card_le_card fun u hu ↦ ?_) (card_mle_eq_le (tabQLeaf_ne hq hq' hne))
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    obtain ⟨a, ha, b, hb, hab, he⟩ := hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact he
    · exact he.symm
    · exact absurd rfl hab
  calc _ ≤ ((B.powersetCard 2).biUnion bad).card := Finset.card_le_card hsub
    _ ≤ ∑ s ∈ B.powersetCard 2, (bad s).card := Finset.card_biUnion_le
    _ ≤ ∑ _s ∈ B.powersetCard 2, 21 * Fintype.card E2 ^ 20 := Finset.sum_le_sum hbad
    _ = B.card.choose 2 * (21 * Fintype.card E2 ^ 20) := by
        rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
    _ ≤ Nat.choose 99 2 * (21 * Fintype.card E2 ^ 20) :=
        Nat.mul_le_mul_right _ (Nat.choose_le_choose 2 (ballCLeaf_card cs))
    _ = _ := by ring

private noncomputable def eOod0Leaf : ℝ≥0∞ :=
  (2 : ℝ≥0∞)⁻¹ ^ 17 * ((Nat.choose 99 2 * 21 : ℕ) : ℝ≥0∞) / (Fintype.card E2 : ℝ≥0∞)

private theorem eOod0Leaf_le : eOod0Leaf ≤ Lvm6.εI := by
  unfold eOod0Leaf Lvm6.εI
  rw [card_E2]
  apply adm_le
  rw [Nat.choose_two_right]
  decide +kernel

private theorem commitLeaf_run {l : List Ev} {c₀ : StackClaim6}
    (h : commitLeaf.after l = some (.ret c₀)) :
    ∃ (W : LeanVM.Protocol.Compile.Word) (b x c : E) (cs : List E) (y : E),
      l = [Ev.commit 21 64 W, Ev.sample b, Ev.read x, Ev.sample c] ++
      (cs.map Ev.sample ++ [Ev.read y]) ∧ cs.length = 20 ∧
      c₀ = (fun pt ↦ eqPt (e2OfE c :: cs.map e2OfE) pt, e2OfE y) := by
  change (VerifierProgram.readCommitment 21 64 >>= fun _ ↦ e2Sep >>= fun _ ↦ grp6 17 20 >>= fun z ↦
    e2Read >>= fun y ↦ (pure (fun pt ↦ eqPt z pt, y) : VerifierProgram StackClaim6)).after l = some (.ret c₀) at h
  obtain ⟨_, l₁, r₁, rfl, h1, hA⟩ := after_bind_ret h
  obtain ⟨W, rfl⟩ := readCommitment_run h1
  obtain ⟨_, l₂, r₂, rfl, h2, hB⟩ := after_bind_ret hA
  obtain ⟨b, rfl⟩ := e2Sep_run h2
  obtain ⟨z, l₃, r₃, rfl, h3, hC⟩ := after_bind_ret hB
  obtain ⟨x, c, cs, rfl, hlen, rfl⟩ := grp6_run h3
  obtain ⟨y, l₄, r₄, rfl, h4, hD⟩ := after_bind_ret hC
  obtain ⟨y', rfl, rfl⟩ := e2Read_run h4
  obtain ⟨rfl, hc⟩ := after_ret_eq hD
  refine ⟨W, b, x, c, cs, y', by simp, hlen, ?_⟩
  exact (by simpa using hc.symm :
    ((fun pt ↦ eqPt (e2OfE c :: cs.map e2OfE) pt, e2OfE y') : StackClaim6) = c₀).symm

private theorem claim0Leaf_run (W : LeanVM.Protocol.Compile.Word) (b x c y : E) (cs : List E)
    (hcs : cs.length = 20) :
    claim0Leaf ([Ev.commit 21 64 W, Ev.sample b, Ev.read x, Ev.sample c] ++
      (cs.map Ev.sample ++ [Ev.read y])) =
      (fun pt ↦ eqPt (e2OfE c :: cs.map e2OfE) pt, e2OfE y) ∧
    HasOodLeaf ([Ev.commit 21 64 W, Ev.sample b, Ev.read x, Ev.sample c] ++
      (cs.map Ev.sample ++ [Ev.read y])) := by
  have hf : firstCommit ([Ev.commit 21 64 W, Ev.sample b, Ev.read x, Ev.sample c] ++
      (cs.map Ev.sample ++ [Ev.read y])) = 0 := rfl
  refine ⟨?_, ⟨by simp [commits], by rw [hf]; simp [hcs]⟩⟩
  unfold claim0Leaf oodZLeaf oodYLeaf
  rw [hf]
  have hz : ((([Ev.commit 21 64 W, Ev.sample b, Ev.read x, Ev.sample c] ++
      (cs.map Ev.sample ++ [Ev.read y])).drop 3).take 21).map evVal = e2OfE c :: cs.map e2OfE := by
    simp only [List.cons_append, List.drop_succ_cons, List.drop_zero, List.nil_append]
    rw [List.take_succ_cons, List.take_append_of_le_length (by simp [hcs]),
      List.take_of_length_le (by simp [hcs])]
    simp [evVal, Function.comp_def]
  have hy : (([Ev.commit 21 64 W, Ev.sample b, Ev.read x, Ev.sample c] ++
      (cs.map Ev.sample ++ [Ev.read y]))[0 + 24]?.map evVal).getD 0 = e2OfE y := by
    rw [List.getElem?_append_right (by simp), List.getElem?_append_right (by simp [hcs])]
    simp [hcs, evVal]
  rw [hz, hy]

noncomputable def commitSpecLeaf :
    Spec commitLeaf (fun h ↦ h = [])
      (fun c₀ h ↦ IDLeaf.pinned h ∧ (commits h).length = 1 ∧ IDLeaf.Tied 21 c₀ h) Lvm6.εI 0 0 := by
  classical
  have hgrp : Spec (grp6 17 20) (fun h ↦ (commits h).length = 1)
      (fun z h ↦ (commits h).length = 1 ∧ GoodWLeaf (fun pt ↦ eqPt z pt) (commits h)) Lvm6.εI 0 0 := by
    refine (((chalE2.grpSpec 17 20 (by show 17 ≤ 64; norm_num) (fun cs ↦ cs.length = 1)
      (fun u cs ↦ cs.length = 1 ∧ GoodWLeaf (fun pt ↦ eqPt (List.ofFn u) pt) cs) eOod0Leaf
      (eOod0Leaf_le.trans_lt εI_lt_one) (fun cs hl ↦ ?_)).mono
      (fun _ h ↦ h) (fun _ _ h ↦ h) eOod0Leaf_le le_rfl le_rfl).traceAnd (fun z _ ↦ z.length = 21)
      (fun _ _ _ _ _ ha ↦ by obtain ⟨_, _, cs, -, hlen, rfl⟩ := grp6_run ha; simp [hlen])).mono
      (fun _ h ↦ h) (fun z h hp ↦ by rw [ofFn_gv hp.2] at hp; exact hp.1) le_rfl le_rfl le_rfl
    unfold grpE eOod0Leaf
    have hq : Fintype.card E2 ≠ 0 := Fintype.card_ne_zero
    calc _ ≤ (2 : ℝ≥0∞)⁻¹ ^ 17 * (((Nat.choose 99 2 * 21 : ℕ) : ℝ≥0∞) *
            (Fintype.card E2 : ℝ≥0∞) ^ 20) / (Fintype.card E2 : ℝ≥0∞) ^ (20 + 1) := by
          gcongr
          refine le_trans (Nat.cast_le.mpr (Finset.card_le_card (t := univ.filter fun u ↦
            ¬ GoodWLeaf (fun pt ↦ eqPt (List.ofFn u) pt) cs) fun u hu ↦ ?_)) ?_
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
            exact fun h ↦ hu ⟨hl, h⟩
          · exact_mod_cast card_collideLeaf_le cs
      _ = _ := by rw [← mul_assoc, ennr_div_pow _ hq]
  have hcore : Spec commitLeaf (fun h ↦ h = [])
      (fun c₀ h ↦ (commits h).length = 1 ∧ ∃ z : List E2, ∃ y : E2, c₀ = (fun pt ↦ eqPt z pt, y) ∧
        GoodWLeaf (fun pt ↦ eqPt z pt) (commits h)) Lvm6.εI 0 0 :=
    (cCommit 21 64).bind' fun _ ↦ cSep.bind' fun _ ↦ hgrp.bind' fun z ↦
      (readFSpec chalE2 (εmax := Lvm6.εI)
        (Inv := fun cs ↦ cs.length = 1 ∧ GoodWLeaf (fun pt ↦ eqPt z pt) cs) (by positivity)).bind' fun y ↦
        (Spec.ret (fun pt ↦ eqPt z pt, y)).mono (fun _ hp ↦ ⟨hp.1, z, y, rfl, hp.2⟩)
          (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  refine (hcore.traceAnd (fun c₀ h ↦ c₀ = claim0Leaf h ∧ HasOodLeaf h)
    (fun h₀ l c₀ hp _ ha ↦ by
      subst hp
      obtain ⟨W, b, x, c, cs, y, rfl, hcs, rfl⟩ := commitLeaf_run ha
      obtain ⟨h1, h2⟩ := claim0Leaf_run W b x c y cs hcs
      simpa using ⟨h1.symm, h2⟩)).mono (fun _ h ↦ h) (fun c₀ h hp ↦ ?_) le_rfl le_rfl le_rfl
  obtain ⟨⟨hl, z, y, hc0, hg⟩, hcl, hood⟩ := hp
  have h1 : (claim0Leaf h).1 = fun pt ↦ eqPt z pt := by rw [← hcl, hc0]
  refine ⟨⟨hood, fun q hq q' hq' ↦ ?_⟩, hl, fun q hqb ↦ ?_⟩
  · by_contra hne
    have hb : ballLeaf h = ballCLeaf (commits h) := ballLeaf_eq h
    have e1 : evalSLeaf (claim0Leaf h).1 q = (claim0Leaf h).2 := hq.2
    have e2 : evalSLeaf (claim0Leaf h).1 q' = (claim0Leaf h).2 := hq'.2
    rw [h1] at e1 e2
    exact hg q (hb ▸ hq.1) q' (hb ▸ hq'.1) hne (e1.trans e2.symm)
  · rw [hcl]
    exact ⟨fun hh ↦ ⟨hqb, hh⟩, fun hh ↦ hh.2⟩

/-! ## 4. Tree phase projected from `M = 22` (`treeProg 18`) to `M = 21` -/

/-- The 12 column claims of `treeProg 18` projected to `M = 21` variables (trailing `[0]` dropped). -/
def treeColsLeaf (h : Digest) (out : Lvm6.K.TreeOut) : List Lvm6.K.SClaim :=
  (List.range 4).map (fun m ↦ (out.ρ ++ [0] ++ bitsF m 3,
      out.dd.getD m 0 + eqAtF out.ρ 0 * kF (out.δ.getD m 0))) ++
    (List.range 4).map (fun m ↦ (out.ρ ++ [0] ++ bitsF (4 + m) 3, out.dd.getD (4 + m) 0)) ++
    (List.range 4).map (fun m ↦ (bitsF 0 18 ++ bitsF (4 + m) 3, kF (K.ofLane (dLane h m))))

/-- Pure-Leaf_16 tree output (`M = 21`): 64 slices at `pt.take 21` and 12 column claims. -/
def toSLeaf (h : Digest) (out : Lvm6.K.TreeOut) : Lvm6.TreeOut :=
  ⟨⟨out.en.pt.take 21, fun z ↦ out.en.s.getD z 0⟩,
    (treeColsLeaf h out).map fun c ↦ (fun pt ↦ eqPt c.1 pt, c.2)⟩

/-- Pure-Leaf_16 tree phase (`treeProg 18` projected to `M = 21`). -/
def treePhLeaf (x : Lvm6.Hdr) : VerifierProgram Lvm6.TreeOut :=
  Lvm6.K.treeProg 18 >>= fun out ↦ pure (toSLeaf x.h out)

theorem treeShapeOK_P17L : Lvm6.K.TreeShapeOK P17L := by decide

theorem treePhLeaf_follows (x : Lvm6.Hdr) :
    Follows (treePhLeaf x) (opsOf P17L.levs P17L.treePart) := by
  rw [Lvm6.K.treePart_ops P17L treeShapeOK_P17L]
  exact ((Lvm6.K.fq_treeProg 17 (by norm_num)).bind_pure (R := fun _ ↦ True) fun _ _ ↦ trivial).follows

theorem treePhLeaf_noCommit (x : Lvm6.Hdr) : Stmt.noCommit (treePhLeaf x) := by
  have h : (treePhLeaf x).NoCommit := Lvm6.K.nc_bind' (Lvm6.K.nc_treeProg 18) fun _ ↦ Lvm6.K.nc_ret _
  exact fun _ _ hl ↦ h.reach_commits hl

theorem treePhLeaf_ma (x : Lvm6.Hdr) :
    RetAll (fun t : Lvm6.TreeOut ↦ ∀ c ∈ t.claims, c.Multiaffine 21) (treePhLeaf x) := by
  unfold treePhLeaf
  refine RetAll.bind (RetAll.of_forall (fun out ↦ ?_) _)
  exact eqClaims_multiaffine 21 (treeColsLeaf x.h out)

private theorem sum_range_append_zero {p : List E2} (hp : p.length = 21) (f : ℕ → E2) :
    ∑ x ∈ range (2 ^ 22), E2V.eqAtF (p ++ [(0 : E2)]) x * f x = ∑ x ∈ range (2 ^ 21), E2V.eqAtF p x * f x := by
  rw [show (2 : ℕ) ^ 22 = 2 ^ 21 + 2 ^ 21 by norm_num, Finset.sum_range_add]
  have h1 : ∀ x ∈ range (2 ^ 21), E2V.eqAtF (p ++ [(0 : E2)]) x * f x = E2V.eqAtF p x * f x := fun x hx ↦ by
    have hx' := Finset.mem_range.mp hx
    rw [E2V.eqAtF_append, hp, Nat.div_eq_of_lt hx', show E2V.eqAtF ([(0 : E2)]) 0 = 1 by simp [E2V.eqAtF], mul_one]
  have h2 : ∀ x ∈ range (2 ^ 21), E2V.eqAtF (p ++ [(0 : E2)]) (2 ^ 21 + x) * f (2 ^ 21 + x) = 0 := fun x hx ↦ by
    have hx' := Finset.mem_range.mp hx
    rw [E2V.eqAtF_append, hp, show (2 ^ 21 + x) / 2 ^ 21 = 1 by omega,
      show E2V.eqAtF ([(0 : E2)]) 1 = 0 by simp [E2V.eqAtF], mul_zero, zero_mul]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_const_zero, add_zero]

private theorem retAll_bind' {α β : Type} {Q : β → Prop} (p : VerifierProgram α) {f : α → VerifierProgram β}
    (hf : ∀ a, RetAll Q (f a)) : RetAll Q (p >>= f) :=
  RetAll.bind (RetAll.of_forall hf p)

private theorem retAll_require {α : Type} {Q : α → Prop} (c : Prop) [Decidable c] {f : Unit → VerifierProgram α}
    (hf : c → RetAll Q (f ())) : RetAll Q (VerifierProgram.require c >>= f) :=
  RetAll.bind (by by_cases hc : c; · rw [VerifierProgram.require, ite_eq_left hc]; exact hf hc
                  · rw [VerifierProgram.require, ite_eq_right hc]; trivial)

private theorem retAll_treeEnd6_last0 (c : KClaim E2) :
    RetAll (fun en ↦ en.pt.length = 22 → en.pt = en.pt.take 21 ++ [(0 : E2)]) (Lvm6.K.treeEnd6 18 c) := by
  unfold Lvm6.K.treeEnd6
  generalize sumcheckE2 gC2 (Lvm6.K.treeV' 18 c) 3 (List.replicate 8 none) = p1
  generalize e2Reads 64 = p2
  refine retAll_bind' p1 fun lv ↦ ?_
  refine retAll_bind' p2 fun s ↦ ?_
  refine retAll_require _ fun _ ↦ ?_
  intro hlen
  simp only [List.length_append, List.length_singleton] at hlen
  have h21 : (lv.1.take 4 ++ c.point.take (18 - 5) ++ lv.1.drop 4).length = 21 := by
    simp only [List.length_append] at hlen ⊢; omega
  rw [List.take_append_of_le_length (le_of_eq h21.symm), List.take_of_length_le (le_of_eq h21)]

private theorem retAll_treeProg_last0 :
    RetAll (fun out ↦ out.en.pt.length = 22 → out.en.pt = out.en.pt.take 21 ++ [(0 : E2)]) (Lvm6.K.treeProg 18) := by
  rw [show (18 : ℕ) = 13 + 5 from rfl, Lvm6.K.treeProg_flat]
  unfold Lvm6.K.treeProgFlat
  generalize Lvm6.K.kReads (3 + 1) = p1
  generalize Lvm6.K.gPoint Lvm6.K.gRho (13 + 3) = p2
  generalize e2Reads (7 + 1) = p3
  generalize e2Sample Lvm6.K.gU = p4
  generalize e2Reads (20 + 1) = p5
  refine retAll_bind' p1 fun δ ↦ ?_
  refine retAll_bind' p2 fun ρ ↦ ?_
  refine retAll_bind' p3 fun dd ↦ ?_
  refine retAll_bind' p4 fun u ↦ ?_
  refine retAll_bind' p5 fun o' ↦ ?_
  generalize Lvm6.K.kHead6 (13 + 5) (u :: ρ) (Lvm6.K.oLow u dd ++ o') = p6
  refine retAll_bind' p6 fun hd ↦ ?_
  exact RetAll.bind (retAll_treeEnd6_last0 hd.claim)

private theorem treeClaims_of_holds21 {out : Lvm6.K.TreeOut} (hs : Lvm6.K.TreeShape 18 out)
    (hlast : out.en.pt = out.en.pt.take 21 ++ [0]) (h : Digest) (q : Stack)
    (hH : (toSLeaf h out).Holds 21 q) : Lvm6.K.TreeClaims 18 q h out := by
  have hρ : out.ρ.length = 17 := hs.2.1
  have hpt : out.en.pt.length = 22 := hs.2.2.2.2.2.2.2.1
  have hpt21 : (out.en.pt.take 21).length = 21 := by simp [hpt]
  refine ⟨fun c hc ↦ ?_, hpt, hs.2.2.2.2.2.2.2.2, fun i hi ↦ ?_⟩
  · have hc' : ∃ p, p.length = 21 ∧ c = (p ++ [0], c.2) ∧ (p, c.2) ∈ treeColsLeaf h out := by
      simp only [Lvm6.K.treeCols, List.mem_append, List.mem_map, List.mem_range] at hc
      rcases hc with (⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩) | ⟨m, hm, rfl⟩
      · refine ⟨out.ρ ++ [0] ++ bitsF m 3, by simp [hρ], rfl, ?_⟩
        simp only [treeColsLeaf, List.mem_append, List.mem_map, List.mem_range]
        exact Or.inl (Or.inl ⟨m, hm, rfl⟩)
      · refine ⟨out.ρ ++ [0] ++ bitsF (4 + m) 3, by simp [hρ], rfl, ?_⟩
        simp only [treeColsLeaf, List.mem_append, List.mem_map, List.mem_range]
        exact Or.inl (Or.inr ⟨m, hm, rfl⟩)
      · refine ⟨bitsF 0 18 ++ bitsF (4 + m) 3, by simp, rfl, ?_⟩
        simp only [treeColsLeaf, List.mem_append, List.mem_map, List.mem_range]
        exact Or.inr ⟨m, hm, rfl⟩
    obtain ⟨p, hp, hceq, hmem⟩ := hc'
    have hcl := hH.2 _ (List.mem_map_of_mem (f := fun c ↦ ((fun pt ↦ eqPt c.1 pt), c.2)) hmem)
    unfold StackClaim6.Holds at hcl
    have hstep : stepMleK 21 p q = c.2 := by
      rw [← hcl, ← hp]
      exact (Lvm6.K.stepMleK_eq_holds q (p, c.2)).symm
    rw [hceq]
    refine ⟨by simp [hp], ?_⟩
    rw [stepMleK, sum_range_append_zero hp]
    exact hstep
  · have h1 := hH.1 ⟨i, hi⟩
    simp only [toSLeaf] at h1
    rw [hlast, sum_range_append_zero hpt21, ← h1,
      Fin.sum_univ_eq_sum_range (fun x ↦ eqPt (out.en.pt.take 21) (boolPt 21 x) * bitE (q x) i)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have heq := Lvm6.K.eqPt_boolPt (out.en.pt.take 21) x
    rw [hpt21] at heq
    rw [heq, Lvm6.K.bitE_eq]

/-- **T2 for `treePhLeaf` (`M = 21`)**. -/
theorem treeSpecLeaf (x : Lvm6.Hdr) :
    DoomSpec (treePhLeaf x) (fun q ↦ TreeOkAt 17 q x.h) (fun o q ↦ o.Holds 21 q) := by
  refine Lvm6.K.doomSpec_of fun {β} _ C hst hcard stk R ↦ ?_
  obtain ⟨S⟩ := Lvm6.K.treeSpec 18 (by norm_num) (by norm_num) C hst hcard stk x.h R 0 zero_le
  refine ⟨((S.mono (fun _ hd ↦ Doomed.mono hd fun q ⟨hq, hR⟩ ↦
    ⟨Lvm6.K.treeOkG_treeOkAt 17 (stk q) x.h hq, hR⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).retInv
      (fun out ↦ out.en.pt.length = 22 → out.en.pt = out.en.pt.take 21 ++ [0])
      retAll_treeProg_last0.ret).bind' fun out ↦
    (Spec.ret (Post := fun o hist ↦ Doomed C (fun q ↦ o.Holds 21 (stk q) ∧ R q) hist) (toSLeaf x.h out)).mono
      (fun _ hd ↦ Doomed.mono hd.1.2 fun q ⟨hh, hR⟩ ↦
        ⟨treeClaims_of_holds21 hd.1.1 (hd.2 hd.1.1.2.2.2.2.2.2.2.1) x.h (stk q) hh, hR⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl⟩

/-! ## 5. Single-ring-switch phase (`ringPartL P17L = [.B, .G 12, .D 16]`) -/

def ringOutLeaf (cs : List E) : (List E2 × List E2) × E2 :=
  (((cs.take 8).map e2OfE, ((cs.drop 8).take 8).map e2OfE), e2OfE (cs.getD 16 0))

def claimOfLeaf (sl : SliceClaim) (st : List StackClaim6) (o : (List E2 × List E2) × E2) : StackClaim6 :=
  Ring.batch o.2 (Lvm6.Leaf.Dep.placeLeafC (ringOf sl o.1.1 o.1.2) st)

def ringBodyLeaf (sl : SliceClaim) (st : List StackClaim6) : VerifierProgram StackClaim6 :=
  VerifierProgram.sampleChallenges 17 >>= fun cs ↦
    VerifierProgram.require (powOK 12 (cs.headD 0)) >>= fun _ ↦ pure (claimOfLeaf sl st (ringOutLeaf cs))

/-- Pure-Leaf_16 §6.5 single-ring-switch phase (`1` slice set, `≤ 15` stacked claims, `G(12) D(16)`). -/
def ringPhLeaf (sl : SliceClaim) (st : List StackClaim6) : VerifierProgram StackClaim6 :=
  VerifierProgram.require (sl.pt.length = 21 ∧ 1 + st.length ≤ 16) >>= fun _ ↦
    e2Sep >>= fun _ ↦ VerifierProgram.readScalar >>= fun _ ↦ ringBodyLeaf sl st

theorem ringOpsLeaf : opsOf P17L.levs (ringPartL P17L) =
    [] ++ ([.smp] ++ ([.rd] ++ (List.replicate 17 .smp ++ ([] ++ [])))) := by
  decide +kernel

theorem ringPhLeaf_follows (sl : SliceClaim) (st : List StackClaim6) :
    Follows (ringPhLeaf sl st) (opsOf P17L.levs (ringPartL P17L)) := by
  rw [ringOpsLeaf]
  exact Follows.bind' (follows_require _) fun _ ↦ Follows.bind' ⟨rfl, fun _ ↦ rfl⟩ fun _ ↦
    Follows.bind' ⟨rfl, fun _ ↦ rfl⟩ fun _ ↦ Follows.bind' (follows_sampleChallenges 17) fun _ ↦
      Follows.bind' (follows_require _) fun _ ↦ rfl

theorem ringPhLeaf_noCommit (sl : SliceClaim) (st : List StackClaim6) :
    Stmt.noCommit (ringPhLeaf sl st) := fun _ _ hr ↦
  VerifierProgram.NoCommit.reach_commits ((ringPhLeaf_follows sl st).noCommit fun ht w hm ↦ by
    rw [ringOpsLeaf] at hm; simp [List.mem_replicate] at hm) hr

private theorem mem_placeLeafC {rt : StackClaim6} {st : List StackClaim6} {x : StackClaim6}
    (hx : x ∈ Lvm6.Leaf.Dep.placeLeafC rt st) : x = rt ∨ x ∈ st := by
  simp only [Lvm6.Leaf.Dep.placeLeafC, List.mem_append, List.mem_cons] at hx
  rcases hx with h | rfl | h
  · exact Or.inr (List.mem_of_mem_take h)
  · exact Or.inl rfl
  · exact Or.inr (List.mem_of_mem_drop h)

private theorem placeLeafC_mem {rt : StackClaim6} {st : List StackClaim6} {x : StackClaim6}
    (hx : x ∈ st) : x ∈ Lvm6.Leaf.Dep.placeLeafC rt st := by
  have e : st = st.take 1 ++ st.drop 1 := (List.take_append_drop 1 st).symm
  rw [e] at hx
  simp only [Lvm6.Leaf.Dep.placeLeafC, List.mem_append, List.mem_cons] at hx ⊢
  tauto

private theorem rt_mem_placeLeafC (rt : StackClaim6) (st : List StackClaim6) :
    rt ∈ Lvm6.Leaf.Dep.placeLeafC rt st := by
  simp [Lvm6.Leaf.Dep.placeLeafC]

private theorem length_placeLeafC (rt : StackClaim6) (st : List StackClaim6) :
    (Lvm6.Leaf.Dep.placeLeafC rt st).length = st.length + 1 := by
  simp only [Lvm6.Leaf.Dep.placeLeafC, List.length_append, List.length_cons, List.length_take, List.length_drop]
  omega

private theorem claimOfLeaf_mle (sl : SliceClaim) (st : List StackClaim6) (o : (List E2 × List E2) × E2)
    (hsl : sl.pt.length = 21) (hst : ∀ c ∈ st, Claim.Mle 21 c) :
    Claim.Mle 21 (claimOfLeaf sl st o) := by
  refine mle_batch 21 _ _ fun c hc ↦ ?_
  rcases mem_placeLeafC hc with rfl | hc'
  · exact ringOf_mle 21 sl hsl _ _
  · exact hst c hc'

private abbrev XLeaf : Type := (Fin 8 → E2) × (Fin 8 → E2)

private def outLLeaf (y : XLeaf × E2) : (List E2 × List E2) × E2 :=
  ((List.ofFn y.1.1, List.ofFn y.1.2), y.2)

private def outOf17 (c : Fin 17 → E) : XLeaf × E2 :=
  ((fun i ↦ e2OfE (c ⟨i, by omega⟩), fun j ↦ e2OfE (c ⟨8 + j, by omega⟩)), e2OfE (c 16))

private theorem ringOutLeaf_ofFn (c : Fin 17 → E) : ringOutLeaf (List.ofFn c) = outLLeaf (outOf17 c) := by
  simp only [ringOutLeaf, outLLeaf, outOf17, Prod.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  all_goals first
    | (apply List.ext_getElem (by simp); intro i h1 h2; simp)
    | simp

private theorem card_badLeaf_le (sl : SliceClaim) (st : List StackClaim6) (hsl : sl.pt.length = 21) (q : Stack)
    (h : ¬ (sl.Holds 21 q ∧ ∀ c ∈ st, c.Holds 21 q)) :
    (univ.filter fun y : XLeaf × E2 ↦ (claimOfLeaf sl st (outLLeaf y)).Holds 21 q).card ≤
      (st.length + 2) * (2 ^ 128) ^ 16 := by
  classical
  let D : XLeaf → List E2 := fun x ↦
    (Lvm6.Leaf.Dep.placeLeafC (ringOf sl (List.ofFn x.1) (List.ofFn x.2)) st).map fun c ↦ sdef 21 c q
  have hDlen : ∀ x, (D x).length = st.length + 1 := fun x ↦ by simp [D, length_placeLeafC]
  have hcard : (univ.filter fun y : XLeaf × E2 ↦ (claimOfLeaf sl st (outLLeaf y)).Holds 21 q) =
      univ.filter fun y : XLeaf × E2 ↦ polyEvalF (D y.1) y.2 = 0 := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, holds_iff_sdef, claimOfLeaf, outLLeaf, sdef_batch, D]
  rw [hcard, card_filter_prod_fst']
  have hE : Fintype.card E2 = 2 ^ 128 := card_E2
  have hx : ∀ x, (univ.filter fun lam ↦ polyEvalF (D x) lam = 0).card ≤
      st.length + (if ∀ d ∈ D x, d = 0 then 2 ^ 128 else 0) := by
    intro x
    split_ifs with h0
    · exact (Finset.card_le_univ _).trans (by rw [hE]; omega)
    · have hex : ∃ d ∈ D x, d ≠ 0 := by by_contra hall; push_neg at hall; exact h0 hall
      have := card_polyEvalF_zero_le _ hex
      rw [hDlen] at this
      omega
  have hZ : (univ.filter fun x : XLeaf ↦ ∀ d ∈ D x, d = 0).card ≤ 2 * (2 ^ 128) ^ 15 := by
    by_cases hst : ∀ c ∈ st, c.Holds 21 q
    · have hsl' : ¬ sl.Holds 21 q := fun hs ↦ h ⟨hs, hst⟩
      refine (Finset.card_le_card fun x hx0 ↦ ?_).trans (card_ringOfBad_le 21 sl hsl q hsl')
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx0 ⊢
      exact hx0 _ (List.mem_map_of_mem (rt_mem_placeLeafC _ _))
    · have : (univ.filter fun x : XLeaf ↦ ∀ d ∈ D x, d = 0) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hall
        exact hst fun c hc ↦ (holds_iff_sdef 21 c q).mpr (hall _ (List.mem_map_of_mem (placeLeafC_mem hc)))
      rw [this, Finset.card_empty]; exact Nat.zero_le _
  have huniv : Fintype.card XLeaf = (2 ^ 128) ^ 16 := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, hE, ← pow_add]
  calc ∑ x, (univ.filter fun lam ↦ polyEvalF (D x) lam = 0).card
      ≤ ∑ x : XLeaf, (st.length + if ∀ d ∈ D x, d = 0 then 2 ^ 128 else 0) :=
        Finset.sum_le_sum fun x _ ↦ hx x
    _ = (2 ^ 128) ^ 16 * st.length +
          (univ.filter fun x : XLeaf ↦ ∀ d ∈ D x, d = 0).card * 2 ^ 128 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, huniv, smul_eq_mul,
          ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    _ ≤ (2 ^ 128) ^ 16 * st.length + 2 * (2 ^ 128) ^ 15 * 2 ^ 128 :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ hZ) _
    _ = (st.length + 2) * (2 ^ 128) ^ 16 := by ring

private theorem card_powOK_outOf17_le (B : XLeaf × E2 → Prop) [DecidablePred B] :
    (univ.filter fun c : Fin 17 → E ↦ powOK 12 (c 0) ∧ B (outOf17 c)).card ≤
      2 ^ (64 - 12) * (2 ^ 64) ^ 16 * (univ.filter B).card := by
  have h := Ring.card_powOK_outOf_le (g := 12) (by decide)
    (fun v : (Fin 8 → E2) × (Fin 8 → E2) × E2 ↦ B ((v.1, v.2.1), v.2.2))
  have h1 : (univ.filter fun c : Fin 17 → E ↦ powOK 12 (c 0) ∧ B (outOf17 c)) =
      univ.filter fun c : Fin 17 → E ↦ powOK 12 (c 0) ∧ B (((Ring.outOf c).1, (Ring.outOf c).2.1), (Ring.outOf c).2.2) :=
    rfl
  rw [h1]
  refine h.trans (Nat.mul_le_mul_left _ ?_)
  refine le_of_eq (Finset.card_equiv (Equiv.prodAssoc _ _ _).symm fun _ ↦ by simp)

private theorem escape_arith17 (L n : ℕ) :
    (Fintype.card E : ℝ≥0∞)⁻¹ ^ 17 *
        ((L : ℝ≥0∞) * ((2 ^ (64 - 12) * (2 ^ 64) ^ 16 * (n * (2 ^ 128) ^ 16) : ℕ) : ℝ≥0∞)) =
      grpEpsE L n 12 := by
  have hcardE : (Fintype.card E : ℝ≥0∞) = 2 ^ 192 := by
    have := LeanVM.Protocol.card_E
    exact_mod_cast this
  rw [hcardE, grpEpsE]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have key : ((2 : ℝ≥0∞) ^ 192)⁻¹ ^ 17 * (2 ^ (64 - 12) * (2 ^ 64) ^ 16 * (2 ^ 128) ^ 16) =
      2⁻¹ ^ 12 * (2 ^ 128)⁻¹ := by
    rw [ENNReal.inv_pow, ENNReal.inv_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add,
      show 192 * 17 = (64 - 12 + 64 * 16 + 128 * 16) + (12 + 128) by norm_num,
      two_inv_pow_mul_two_pow', pow_add]
  calc _ = (L : ℝ≥0∞) * (n * (((2 : ℝ≥0∞) ^ 192)⁻¹ ^ 17 *
          (2 ^ (64 - 12) * (2 ^ 64) ^ 16 * (2 ^ 128) ^ 16))) := by ring
    _ = _ := by rw [key]; ring

private theorem admits_leafRing : Lvm6.Params.admits (17 * 99) 12 = true := by decide

theorem ringSpecLeaf (sl : SliceClaim) (st : List StackClaim6) (hma : ∀ c ∈ st, c.Multiaffine 21)
    (C : List Ev → Set Stack) (G : List Ev → Prop) (hG : ∀ h₀ l, G h₀ → C (h₀ ++ l) = C h₀)
    (hfin : ∀ h, G h → (C h).Finite ∧ (C h).ncard ≤ 99) :
    Nonempty (Spec (ringPhLeaf sl st)
      (fun h ↦ G h ∧ Doomed C (fun q ↦ sl.Holds 21 q ∧ ∀ c ∈ st, c.Holds 21 q) h)
      (fun out h ↦ out.Multiaffine 21 ∧ Doomed C (fun q ↦ out.Holds 21 q) h) Lvm6.εI 0 0) := by
  refine listSpec_of (L₀ := 99) (fun {β} _ C' hst hcard stk ↦ ?_) C G hG hfin
  classical
  let A : β → Prop := fun q ↦ (sl.Holds 21 (stk q) ∧ ∀ c ∈ st, c.Holds 21 (stk q)) ∧ True
  let A' : StackClaim6 → β → Prop := fun out q ↦ out.Holds 21 (stk q) ∧ True
  refine ⟨(Spec.require (c := sl.pt.length = 21 ∧ 1 + st.length ≤ 16)
    (Post := fun _ h ↦ Doomed C' A h ∧ sl.pt.length = 21 ∧ 1 + st.length ≤ 16)
    fun _ hp hc ↦ ⟨hp, hc⟩).bind' fun _ ↦ ?_⟩
  by_cases hok : sl.pt.length = 21 ∧ 1 + st.length ≤ 16
  swap
  · exact Spec.dead.mono (fun _ hp ↦ hok hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  obtain ⟨hsl, hJ⟩ := hok
  have hmle : ∀ o, (claimOfLeaf sl st o).Multiaffine 21 := fun o ↦
    (multiaffine_iff_mle 21 _).mpr (claimOfLeaf_mle sl st o hsl fun c hc ↦ (multiaffine_iff_mle 21 c).mp (hma c hc))
  let e : ℝ≥0∞ := grpEpsE 99 (st.length + 2) 12
  have heI : e ≤ Lvm6.εI := by
    have h1 : e ≤ errG 12 (17 * 99) := by
      show grpEpsE 99 (st.length + 2) 12 ≤ _
      rw [← errG_grpEpsE]
      unfold errG
      have hc : ((99 : ℕ) : ℝ≥0∞) * ((st.length + 2 : ℕ) : ℝ≥0∞) ≤ ((17 * 99 : ℕ) : ℝ≥0∞) := by
        rw [← Nat.cast_mul]; exact_mod_cast (show 99 * (st.length + 2) ≤ 17 * 99 by nlinarith)
      calc (99 : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹ ^ 12 * (((st.length + 2 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 128)⁻¹))
          = (2 : ℝ≥0∞)⁻¹ ^ 12 * (((99 : ℕ) : ℝ≥0∞) * ((st.length + 2 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 128)⁻¹) := by ring
        _ ≤ _ := by gcongr
    exact h1.trans ((errG_le_εI admits_leafRing).trans εI_coe.le)
  have he1 : e < 1 := lt_of_le_of_lt heI εI_lt_one
  have he : e + 0 ≤ Lvm6.εI := by rw [add_zero]; exact heI
  have hreq : ∀ P : Prop, ∀ [Decidable P], NoMoves (VerifierProgram.require P) := by
    intro P _; unfold VerifierProgram.require; split; exact NoMoves.ret (); exact NoMoves.fail
  have hnm : NoMoves (ringBodyLeaf sl st) :=
    (noMoves_sampleN 17).bind fun _ ↦ (hreq _).bind fun _ ↦ NoMoves.ret _
  have hesc : ∀ h₀, Doomed C' A h₀ → VerifierProgram.escRet
      (fun o h ↦ o.Multiaffine 21 ∧ Doomed C' (A' o) h) h₀ [] (ringBodyLeaf sl st) ≤ e := by
    intro h₀ hpre
    have hfin' : (C' h₀).Finite := Set.toFinite _
    rw [escRet_doomed_stableP hst (fun o : StackClaim6 ↦ o.Multiaffine 21) A' h₀ _ [] rfl]
    unfold VerifierProgram.escRet
    rw [show ringBodyLeaf sl st = (VerifierProgram.sampleChallenges 17).bind
        (fun cs ↦ (VerifierProgram.require (powOK 12 (cs.headD 0))).bind fun _ ↦
          VerifierProgram.ret (claimOfLeaf sl st (ringOutLeaf cs))) from rfl, retExp_bind]
    let G' : List E → ℝ≥0∞ := fun l ↦ if powOK 12 (l.headD 0) then
      (if Doomed C' (A' (claimOfLeaf sl st (ringOutLeaf l))) h₀ then 0 else 1) else 0
    have hin : (fun (l : List E) (h : List Ev) ↦ VerifierProgram.retExp (fun o (_ : List Ev) ↦
        @ite _ (o.Multiaffine 21 ∧ Doomed C' (A' o) h₀) (Classical.propDecidable _) (0 : ℝ≥0∞) 1)
          h [] ((VerifierProgram.require (powOK 12 (l.headD 0))).bind fun _ ↦
            VerifierProgram.ret (claimOfLeaf sl st (ringOutLeaf l)))) = fun l _ ↦ G' l := by
      funext l h
      simp only [G', VerifierProgram.require]
      split_ifs <;> simp_all [VerifierProgram.bind, VerifierProgram.retExp]
    beta_reduce
    rw [hin, retExp_sampleN]
    have hcover : ∀ f : Fin 17 → E, G' (List.ofFn f) ≤ ∑ q ∈ hfin'.toFinset,
        (if powOK 12 (f 0) ∧ A' (claimOfLeaf sl st (outLLeaf (outOf17 f))) q then 1 else 0 : ℝ≥0∞) := by
      intro f
      have hhead : (List.ofFn f).headD 0 = f 0 := by simp [List.ofFn_succ]
      simp only [G', hhead, ringOutLeaf_ofFn]
      split_ifs with hp hd
      · exact zero_le
      · simp only [Doomed, not_forall, not_not, exists_prop] at hd
        obtain ⟨q, hq, hA⟩ := hd
        refine le_trans ?_ (Finset.single_le_sum (f := fun q ↦ (if powOK 12 (f 0) ∧
          A' (claimOfLeaf sl st (outLLeaf (outOf17 f))) q then 1 else 0 : ℝ≥0∞)) (fun _ _ ↦ zero_le)
            (hfin'.mem_toFinset.2 hq))
        rw [if_pos ⟨hp, hA⟩]
      · exact zero_le
    have hone : ∀ q ∈ C' h₀, (univ.filter fun f : Fin 17 → E ↦ powOK 12 (f 0) ∧
        A' (claimOfLeaf sl st (outLLeaf (outOf17 f))) q).card ≤
          2 ^ (64 - 12) * (2 ^ 64) ^ 16 * ((st.length + 2) * (2 ^ 128) ^ 16) := by
      intro q hq
      refine (card_powOK_outOf17_le (fun y ↦ A' (claimOfLeaf sl st (outLLeaf y)) q)).trans
        (Nat.mul_le_mul_left _ ?_)
      refine (Finset.card_le_card fun y hy ↦ ?_).trans
        (card_badLeaf_le sl st hsl (stk q) fun hsc ↦ hpre q hq ⟨hsc, trivial⟩)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, A'] at hy ⊢
      exact hy.1
    calc (Fintype.card E : ℝ≥0∞)⁻¹ ^ 17 * ∑ f : Fin 17 → E, G' (List.ofFn f)
        ≤ (Fintype.card E : ℝ≥0∞)⁻¹ ^ 17 * ∑ f : Fin 17 → E, ∑ q ∈ hfin'.toFinset,
            (if powOK 12 (f 0) ∧ A' (claimOfLeaf sl st (outLLeaf (outOf17 f))) q then 1 else 0 : ℝ≥0∞) := by
          gcongr with f; exact hcover f
      _ = (Fintype.card E : ℝ≥0∞)⁻¹ ^ 17 * ∑ q ∈ hfin'.toFinset,
            ((univ.filter fun f : Fin 17 → E ↦ powOK 12 (f 0) ∧
              A' (claimOfLeaf sl st (outLLeaf (outOf17 f))) q).card : ℝ≥0∞) := by
          rw [Finset.sum_comm]; congr 1
          refine Finset.sum_congr rfl fun q _ ↦ by rw [Finset.sum_boole]
      _ ≤ (Fintype.card E : ℝ≥0∞)⁻¹ ^ 17 * ∑ _q ∈ hfin'.toFinset,
            ((2 ^ (64 - 12) * (2 ^ 64) ^ 16 * ((st.length + 2) * (2 ^ 128) ^ 16) : ℕ) : ℝ≥0∞) := by
          gcongr with q hq; exact_mod_cast hone q (hfin'.mem_toFinset.1 hq)
      _ ≤ (Fintype.card E : ℝ≥0∞)⁻¹ ^ 17 * ((99 : ℝ≥0∞) *
            ((2 ^ (64 - 12) * (2 ^ 64) ^ 16 * ((st.length + 2) * (2 ^ 128) ^ 16) : ℕ) : ℝ≥0∞)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; gcongr
          rw [← Set.ncard_eq_toFinset_card _ hfin']; exact_mod_cast hcard h₀
      _ = e := escape_arith17 99 (st.length + 2)
  exact ((doomSep6 (εmax := Lvm6.εI) (T := 0) hst hcard A).mono (fun _ hp ↦ hp.1) (fun _ _ h ↦ h)
    le_rfl le_rfl le_rfl).bind' fun _ ↦
    (doomRead hst A he).bind' fun _ ↦ Spec.ofNoMove hnm.noMove he1 hesc

open Classical in
noncomputable def ringSpecLeafU (sl : SliceClaim) (st : List StackClaim6)
    (hma : ∀ c ∈ st, c.Multiaffine 21) (C : List Ev → Set Stack) (G : List Ev → Prop)
    (hC : ∀ h₀ l, G h₀ → C (h₀ ++ l) = C h₀) (hcard : ∀ h, G h → (C h).Finite ∧ (C h).ncard ≤ 99) :
    Spec (ringPhLeaf sl st) G
      (fun out h ↦ out.Multiaffine 21 ∧ ∀ q ∈ C h, out.Holds 21 q → sl.Holds 21 q ∧ ∀ c ∈ st, c.Holds 21 q)
      Lvm6.εI 0 0 :=
  (ringSpecLeaf sl st hma
    (fun h ↦ {q | q ∈ C h ∧ ¬ (sl.Holds 21 q ∧ ∀ c ∈ st, c.Holds 21 q)}) G
    (fun h₀ l hg ↦ by simp only [hC h₀ l hg])
    (fun h hg ↦ by
      have hsub := Set.sep_subset (C h) fun q ↦ ¬ (sl.Holds 21 q ∧ ∀ c ∈ st, c.Holds 21 q)
      exact ⟨(hcard h hg).1.subset hsub, (Set.ncard_le_ncard hsub (hcard h hg).1).trans (hcard h hg).2⟩)).some.mono
    (fun _ hg ↦ ⟨hg, fun _ hq ↦ hq.2⟩)
    (fun _ _ hp ↦ ⟨hp.1, fun q hq ho ↦ by_contra fun hn ↦ hp.2 q ⟨hq, hn⟩ ho⟩) le_rfl le_rfl le_rfl

/-! ## 6. Composed `progLeaf`, `schemeLeaf`, `specLeafG`, and `KLeaf` -/

noncomputable def restLeaf (x : Lvm6.Hdr) (c0 : StackClaim6) : VerifierProgram Bool :=
  treePhLeaf x >>= fun t ↦ ringPhLeaf t.slices (c0 :: t.claims) >>= fun cl ↦ whirPLeaf cl

/-- **The composed interactive verifier program of Pure-Leaf_16 (`b = 0` only).** -/
noncomputable def progLeaf (x : List UInt8) : VerifierProgram Bool :=
  VerifierProgram.require ((hdrView P17L x).b = 0) >>= fun _ ↦
    commitLeaf >>= fun c0 ↦ restLeaf (hdrView P17L x) c0

theorem sched6L_split : opsOf P17L.levs (sched6L P17L) =
    [] ++ (opsOf P17L.levs P17L.commitPart ++ (opsOf P17L.levs P17L.treePart ++
      (opsOf P17L.levs (ringPartL P17L) ++ opsOf P17L.levs P17L.openPart))) := by
  simp only [sched6L, opsOf_append, List.append_assoc, List.nil_append]

theorem progLeaf_follows (x : List UInt8) :
    Follows (progLeaf x) (opsOf P17L.levs (sched6L P17L)) := by
  rw [sched6L_split]
  exact Follows.bind' (follows_require _) fun _ ↦
    Follows.bind' commitLeaf_follows fun _ ↦
      Follows.bind' (treePhLeaf_follows _) fun _ ↦
        Follows.bind' (ringPhLeaf_follows _ _) fun _ ↦ whirPLeaf_follows _

theorem progLeaf_noGrind (x : List UInt8) : (progLeaf x).NoGrind :=
  (progLeaf_follows x).noGrind

/-- What an accepting Pure-Leaf_16 history gives the extractor. -/
def ExtLeaf (x : List UInt8) (h : List Ev) : Prop :=
  (hdrView P17L x).b = 0 ∧ IDLeaf.pinned h ∧ ∃ q ∈ IDLeaf.cands h, TreeOkAt 17 q (hdrView P17L x).h

/-- Unconditional ring + opening facts of an accepting Pure-Leaf_16 history. -/
def RGLeaf (h : List Ev) : Prop :=
  ∃ cl : StackClaim6, cl.Multiaffine 21 ∧
    (∀ q ∈ IDLeaf.ball h, cl.Holds 21 q → q ∈ IDLeaf.cands h) ∧ GWLeaf cl h

private def JTLeaf (c0 : StackClaim6) (h : List Ev) : Prop :=
  IDLeaf.pinned h ∧ (commits h).length = 1 ∧ IDLeaf.Tied 21 c0 h

private theorem jtLeaf_append {c0 : StackClaim6} {h₀ l : List Ev} (hl : commits l = []) (h : JTLeaf c0 h₀) :
    JTLeaf c0 (h₀ ++ l) :=
  ⟨IDLeaf.pinned_append h₀ l h.1, (by rw [VerifierProgram.commits_app, hl, List.append_nil]; exact h.2.1),
    OpeningIface.Tied.append l h.1 h.2.2⟩

private theorem extLeaf_append (x : List UInt8) (h₀ l : List Ev) (h : ExtLeaf x h₀) : ExtLeaf x (h₀ ++ l) :=
  ⟨h.1, IDLeaf.pinned_append h₀ l h.2.1, by rw [IDLeaf.cands_append h₀ l h.2.1]; exact h.2.2⟩

open Classical in
private noncomputable def doomChainLeaf (x : Lvm6.Hdr) (c0 : StackClaim6) (h0 : c0.Multiaffine 21) :
    Spec (restLeaf x c0) (fun h ↦ JTLeaf c0 h ∧ Doomed IDLeaf.cands (fun q ↦ TreeOkAt 17 q x.h) h)
      (fun b _ ↦ b = false) Lvm6.εI 0 0 := by
  have hT : Spec (treePhLeaf x) (fun h ↦ JTLeaf c0 h ∧ Doomed IDLeaf.cands (fun q ↦ TreeOkAt 17 q x.h) h)
      (fun t h ↦ (Doomed IDLeaf.cands (fun q ↦ t.Holds 21 q) h ∧ JTLeaf c0 h) ∧
        ∀ c ∈ t.claims, c.Multiaffine 21) Lvm6.εI 0 0 :=
    ((((treeSpecLeaf x IDLeaf.cands (fun _ ↦ True) IDLeaf.pinned IDLeaf.cands_append IDLeaf.pinned_sub).some.frame
      (JTLeaf c0) (fun h₀ l hr hj ↦ jtLeaf_append (treePhLeaf_noCommit x h₀ l hr) hj)).mono
      (fun _ hp ↦ ⟨⟨hp.1.1, hp.2.mono fun _ hq ↦ hq.1⟩, hp.1⟩)
      (fun _ _ hp ↦ ⟨hp.1.mono fun _ hq ↦ ⟨hq, trivial⟩, hp.2⟩) le_rfl le_rfl le_rfl).retInv
      (fun t ↦ ∀ c ∈ t.claims, c.Multiaffine 21) (treePhLeaf_ma x).ret)
  refine hT.bind' fun t ↦ if ht : ∀ c ∈ t.claims, c.Multiaffine 21 then ?_
    else Spec.dead.mono (fun _ hp ↦ ht hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  have hma : ∀ c ∈ c0 :: t.claims, c.Multiaffine 21 := fun c hc ↦ by
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact h0
    · exact ht c hc'
  have hR : Spec (ringPhLeaf t.slices (c0 :: t.claims))
      (fun h ↦ (Doomed IDLeaf.cands (fun q ↦ t.Holds 21 q) h ∧ JTLeaf c0 h) ∧ ∀ c ∈ t.claims, c.Multiaffine 21)
      (fun cl h ↦ (cl.Multiaffine 21 ∧ Doomed IDLeaf.ball (fun q ↦ cl.Holds 21 q) h) ∧
        (IDLeaf.pinned h ∧ (commits h).length = 1)) Lvm6.εI 0 0 :=
    ((ringSpecLeaf t.slices (c0 :: t.claims) hma IDLeaf.ball IDLeaf.pinned IDLeaf.ball_append
      (fun h hp ↦ IDLeaf.ball_card h hp)).some.frame (fun h ↦ IDLeaf.pinned h ∧ (commits h).length = 1)
      (fun h₀ l hr hj ↦ ⟨IDLeaf.pinned_append h₀ l hj.1, by
        rw [VerifierProgram.commits_app, ringPhLeaf_noCommit _ _ h₀ l hr, List.append_nil]; exact hj.2⟩)).mono
      (fun _ hp ↦ ⟨⟨hp.1.2.1, (OpeningIface.doomed_ball hp.1.2.2.2 hp.1.1).mono fun q hq ↦ by
        obtain ⟨hsl, hst⟩ := hq
        simp only [List.mem_cons, forall_eq_or_imp] at hst
        exact ⟨hst.1, hsl, hst.2⟩⟩, ⟨hp.1.2.1, hp.1.2.2.1⟩⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  refine hR.bind' fun cl ↦ if hcl : cl.Multiaffine 21 then
    (openSpecLeaf cl hcl).some.mono (fun _ hp ↦ ⟨hp.2.2, hp.1.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hcl hp.1.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

open Classical in
private noncomputable def extChainLeaf (x : List UInt8) (c0 : StackClaim6) (h0 : c0.Multiaffine 21) :
    Spec (restLeaf (hdrView P17L x) c0)
      (fun h ↦ ExtLeaf x h ∧ (commits h).length = 1 ∧ IDLeaf.Tied 21 c0 h)
      (fun b h ↦ b = true → ExtLeaf x h ∧ RGLeaf h) Lvm6.εI 0 0 := by
  let ET : List Ev → Prop := fun h ↦ ExtLeaf x h ∧ (commits h).length = 1 ∧ IDLeaf.Tied 21 c0 h
  have hET : ∀ {h₀ l}, commits l = [] → ET h₀ → ET (h₀ ++ l) := fun hl h ↦
    ⟨extLeaf_append x _ _ h.1, by rw [VerifierProgram.commits_app, hl, List.append_nil]; exact h.2.1,
      OpeningIface.Tied.append _ h.1.2.1 h.2.2⟩
  have hT : Spec (treePhLeaf (hdrView P17L x)) ET
      (fun t h ↦ ET h ∧ ∀ c ∈ t.claims, c.Multiaffine 21) Lvm6.εI 0 0 :=
    (((specTriv (treePhLeaf (hdrView P17L x))).frame ET (fun h₀ l hr h ↦ hET (treePhLeaf_noCommit _ h₀ l hr) h)).mono
      (fun _ h ↦ ⟨trivial, h⟩) (fun _ _ h ↦ h.2) le_rfl le_rfl le_rfl).retInv
      (fun t ↦ ∀ c ∈ t.claims, c.Multiaffine 21) (treePhLeaf_ma (hdrView P17L x)).ret
  refine hT.bind' fun t ↦ if ht : ∀ c ∈ t.claims, c.Multiaffine 21 then ?_
    else Spec.dead.mono (fun _ hp ↦ ht hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  have hma : ∀ c ∈ c0 :: t.claims, c.Multiaffine 21 := fun c hc ↦ by
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact h0
    · exact ht c hc'
  refine ((ringSpecLeafU t.slices (c0 :: t.claims) hma IDLeaf.ball IDLeaf.pinned IDLeaf.ball_append
    (fun h hp ↦ IDLeaf.ball_card h hp)).frame ET (fun h₀ l hr h ↦ hET (ringPhLeaf_noCommit _ _ h₀ l hr) h)).mono
    (fun _ hp ↦ ⟨hp.1.1.2.1, hp.1⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl |>.bind' fun cl ↦ ?_
  refine ((openGoodLeaf cl).some.frame
    (fun h ↦ ExtLeaf x h ∧ cl.Multiaffine 21 ∧ ∀ q ∈ IDLeaf.ball h, cl.Holds 21 q → q ∈ IDLeaf.cands h)
    (fun h₀ l _ h ↦ ⟨extLeaf_append x h₀ l h.1, h.2.1, fun q hq hcl ↦ by
      rw [IDLeaf.cands_append h₀ l h.1.2.1]
      exact h.2.2 q (by rwa [IDLeaf.ball_append h₀ l h.1.2.1] at hq) hcl⟩)).mono
    (fun _ hp ↦ ⟨hp.2.2.1, hp.2.1, hp.1.1, fun q hq hcl ↦
      (hp.2.2.2 q hq).1 ((hp.1.2 q hq hcl).2 c0 List.mem_cons_self)⟩)
    (fun _ _ hp hb ↦ ⟨hp.2.1, cl, hp.2.2.1, hp.2.2.2, hp.1 hb⟩) le_rfl le_rfl le_rfl

open Classical in
/-- **Whole-program specification of `progLeaf`**. -/
noncomputable def specLeafG (x : List UInt8) :
    Spec (progLeaf x) (fun h ↦ h = []) (fun b h ↦ b = true → ExtLeaf x h ∧ RGLeaf h) Lvm6.εI 0 0 := by
  refine (Spec.require (c := (hdrView P17L x).b = 0) (Post := fun _ h ↦ h = [] ∧ (hdrView P17L x).b = 0)
    fun _ hp hc ↦ ⟨hp, hc⟩).bind' fun _ ↦ ?_
  by_cases hb0 : (hdrView P17L x).b = 0
  swap
  · exact Spec.dead.mono (fun _ hp ↦ hb0 hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  refine ((commitSpecLeaf.mono (fun _ hp ↦ hp.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).retInv
    (fun c0 ↦ c0.Multiaffine 21) commitLeaf_ma.ret).bind' fun c0 ↦ ?_
  by_cases h0 : c0.Multiaffine 21
  swap
  · exact Spec.dead.mono (fun _ hp ↦ h0 hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  refine (Spec.exPre (ι := Bool) (Pre := casePre (fun h ↦ ExtLeaf x h ∧ (commits h).length = 1 ∧ IDLeaf.Tied 21 c0 h)
    (fun h ↦ JTLeaf c0 h ∧ Doomed IDLeaf.cands (fun q ↦ TreeOkAt 17 q (hdrView P17L x).h) h)) fun i ↦ ?_).mono
    (fun h hp ↦ ?_) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  · cases i
    · exact (doomChainLeaf (hdrView P17L x) c0 h0).mono (fun _ h ↦ h) (fun b _ hb hb' ↦ by simp [hb] at hb')
        le_rfl le_rfl le_rfl
    · exact extChainLeaf x c0 h0
  · by_cases he : ExtLeaf x h
    · exact ⟨true, he, hp.1.2.1, hp.1.2.2⟩
    · exact ⟨false, hp.1, fun q hq ht ↦ he ⟨hb0, hp.1.1, q, hq, ht⟩⟩

/-- **The compiled Pure-Leaf_16 scheme** (`magicLeaf = 0x04`, canonical `.tag228`). -/
noncomputable def schemeLeaf (vk : Digest) : Scheme :=
  V.schemePM magicLeaf (toVL P17L) vk progLeaf

theorem ok_schemeLeaf (vk c : Digest) (x : List UInt8) :
    (schemeLeaf vk).ok c x = V.hdrOkWithM magicLeaf leafStmt nodeStmt (2 ^ 17) vk c ⟨x.toArray⟩ := rfl

private theorem u64At_rdU64 (x : List UInt8) (o : ℕ) : Lvm.u64At ⟨x.toArray⟩ o = (Lvm6.rdU64 x o).toNat := by
  show (Lvm.laneAt ⟨x.toArray⟩ o).toNat = (K.lane (Lvm.FS.kOfBytes (x.drop o))).toNat
  rw [Lvm.VEq.toNat_laneAt]
  unfold K.lane Lvm.FS.kOfBytes
  rw [BF64.toBitVec_ofBitVec]
  simp only [UInt64.toNat_ofBitVec, BitVec.toNat_ofFin, Fin.val_cast, finFunctionFinEquiv_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Lvm.Replay.get!_bl]
  simp only [Lvm.Replay.bl, List.getD_eq_getElem?_getD, List.getElem?_drop]
  rfl

private theorem digestAt_rdD (x : List UInt8) (o : ℕ) : Lvm.digestAt ⟨x.toArray⟩ o = Lvm6.rdD x o := by
  apply Vector.ext
  intro i hi
  simp only [Lvm.digestAt, Lvm6.rdD, Lvm.FS.dg, Vector.getElem_ofFn, Lvm.Replay.get!_bl,
    Lvm.Replay.bl, List.getD_eq_getElem?_getD, List.getElem?_drop]

private theorem stmt_of_okLeaf {vk c : Digest} {x : List UInt8}
    (hok : (schemeLeaf vk).ok c x = true) (hb0 : (hdrView P17L x).b = 0) :
    c = leafStmt (hdrView P17L x).h (2 ^ 17) := by
  rw [ok_schemeLeaf] at hok
  simp only [V.hdrOkWithM, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, hn⟩, -⟩, hc⟩ := hok
  have h1 : Lvm.u64At ⟨x.toArray⟩ 8 = 0 := by
    rw [u64At_rdU64]
    change (hdrView P17L x).b.toNat = 0
    rw [hb0]; rfl
  rw [hc, V.stmtWith, h1]
  simp only [↓reduceIte, hn]
  exact congrArg (fun d ↦ leafStmt d (2 ^ 17)) (digestAt_rdD x 24)

/-- **Knowledge certificate for Pure-Leaf_16**: works for ANY relation `R` that accepts valid leaf witnesses
(`Rel (accV ... vk)` for every verifier `VS`!). -/
noncomputable def KLeaf (vk : Digest) (R : Digest → Wit → Prop)
    (hLeaf : ∀ c xs, xs.length ≤ leafCap → c = leafStmt (dataRoot xs) xs.length → R c (.leaf xs)) :
    KCert (schemeLeaf vk) R :=
  kcertOfInv (S := schemeLeaf vk) (εI := εI6) (εL := εL6) (Ext := fun x h ↦ ExtLeaf x h ∧ RGLeaf h)
    (fun x ↦ (specLeafG x).mono (fun _ h ↦ h) (fun _ _ h ↦ h) εI6_eq.ge le_rfl le_rfl)
    zero_le (fun x _ hr ↦ reach_grindBits (progLeaf_noGrind x) hr)
    (fun _ _ ↦ False) (fun _ ↦ not_false) (fun _ _ _ _ ↦ not_false) (fun _ _ _ _ _ ↦ not_false)
    (fun _ _ _ _ _ ↦ by rw [Cert.esc_of_forall (fun _ ↦ not_false)]; exact zero_le)
    (by rw [← NNReal.coe_lt_coe]; push_cast [εI6, εL6]; norm_num)
    (fun _ _ h ↦ .leaf (blocksOfAt 17 (X.pick6 IDLeaf h)))
    (fun {c x h} hok _ _ hE _ _ ↦ by
      obtain ⟨⟨hb0, hp, q, hq, ht⟩, -⟩ := hE
      have hpick : X.pick6 IDLeaf h = q := by
        unfold X.pick6
        rw [dite_eq_left ⟨q, hq⟩]
        exact IDLeaf.pinned_sub h hp (Classical.choose_spec (⟨q, hq⟩ : (IDLeaf.cands h).Nonempty)) hq
      rw [hpick]
      refine hLeaf c (blocksOfAt 17 q) (by simp [length_blocksOfAt, leafCap]) ?_
      rw [length_blocksOfAt, treeOk_sound ht]
      exact stmt_of_okLeaf hok hb0)

/-! ## 7. Fast `FE2` twin `FLeaf` and executable verifier `VLeaf` -/

/-- First 21 entries in the word field, zero-padded. -/
def padFLeaf (y : List FE2) : List FE2 := List.ofFn fun i : Fin 21 ↦ y.getD i 0

theorem padLeaf_map (x : List FE2) : padLeaf (x.map FE2.toE2) = (padFLeaf x).map FE2.toE2 :=
  List.ext_getElem (by simp [padLeaf, padFLeaf]) fun i _ _ ↦ by
    simp only [padLeaf, padFLeaf, List.getElem_ofFn, List.getElem_map, List.getD_eq_getElem?_getD,
      List.getElem?_map]
    cases x[i]? <;> simp [FE2.toE2_zero]

/-- Final-level row check of Pure-Leaf_16 (`i = 1, κ = 9, ℓ = 6, h = 19, c = 6, t = 24`). -/
def finRowsOKLeaf (π : ByteArray) (rs : List RndF) (s qv : List FE2) (r : RowsF) : Bool :=
  decide (∀ k : Fin 24, foldRowF (FE2.ofK (kOfNat (posNF 19 6 qv k))) 6 rs (laneF false π r r.os[(k : ℕ)]?) 0 =
    fpolyEvalF 9 6 s (nwF (kOfNat (posNF 19 6 qv k))))

set_option maxRecDepth 10000 in
theorem finRowsOKLeaf_iff (π : ByteArray) (rs : List RndF) (s qv : List FE2) (r : RowsF) :
    finRowsOKLeaf π rs s qv r = true ↔ ∀ k : Fin finLeaf.Fv.t,
      finLeaf.fv (rs.map RndF.dec) (fPos finLeaf.Fv (qv.map FE2.toE2)) (r.dec π) k =
        (finLeaf.Fv.fpoly (s.map FE2.toE2) lane0).eval
          (finLeaf.Fv.dom (fPos finLeaf.Fv (qv.map FE2.toE2) k)) := by
  rw [finLeaf_eq]
  unfold finRowsOKLeaf
  rw [decide_eq_true_iff]
  refine forall_congr' fun k ↦ ?_
  have hp := posE2_val 19 6 4 24 (by norm_num) (by norm_num) qv k
  show _ ↔ fvE false 19 6 (by norm_num) (rs.map RndF.dec)
      (posE2 19 6 4 24 (by norm_num) (by norm_num) (fun i ↦ (qv.map FE2.toE2).getD i 0)) (r.dec π) k =
    (fpolyE 9 6 (s.map FE2.toE2) lane0).eval
      (domE 19 (by norm_num) (posE2 19 6 4 24 (by norm_num) (by norm_num)
        (fun i ↦ (qv.map FE2.toE2).getD i 0) k))
  rw [fvE_eq false 19 6 (by norm_num) rs _ (r.dec π) k (posNF 19 6 qv k) hp _
    (fun s ↦ laneVal_eq false π r k s), domE_eq 19 (by norm_num) _ _ hp,
    fpolyEval_eq 9 6 (by norm_num) (by norm_num) s]
  exact ⟨fun h ↦ congrArg FE2.toE2 h, fun h ↦ FE2.toE2_injective h⟩

/-- Fast final level of Pure-Leaf_16. -/
def fFinLeaf (φ : List FE2 → FE2) (σ : FE2) : VF Bool :=
  VF.bind (fRounds 9 6) fun rs => VF.bind (fE2Reads 518) fun s => VF.bind fSep fun _ => VF.bind (fGrp 18 3) fun qv =>
  VF.bind (fQuery 1 (posListF 19 6 24 qv)) fun r => fun π tr =>
    if finRowsOKLeaf π rs s qv r then
      fSumP 2 (fun y => φ (alphasF 6 rs ++ y)) (mleLF 9 s) 9 [] (foldsCF 6 rs σ) π tr
    else none

theorem tw_finLeaf (w : WtE.Wt (0 + 6)) (φ : List FE2 → FE2) (σ : FE2) (hw : WR 9 6 w φ) :
    TwinF id (ladP chalE2 (.fin finLeaf) w (FE2.toE2 σ)) (fFinLeaf φ σ) := by
  rw [ladP]
  unfold finP fFinLeaf
  have hps : ∀ qv : List FE2, (List.ofFn fun k ↦ (fPos finLeaf.Fv (qv.map FE2.toE2) k : ℕ)) =
      posListF 19 6 24 qv :=
    fun qv ↦ congrArg List.ofFn (funext fun k ↦ posE2_val 19 6 4 24 (by norm_num) (by norm_num) qv k)
  refine tw_bind (tw_rounds 9 6) fun rs ↦ tw_bind (tw_readFs 518) fun s ↦ tw_bind tw_sep fun _ ↦
    tw_bind (tw_grp 18 3) fun qv ↦ ?_
  rw [hps qv]
  refine tw_bindR (twin_query 1 (posListF 19 6 24 qv)) fun π r rows hr tr ↦ ?_
  subst hr
  by_cases hok : finRowsOKLeaf π rs s qv r = true
  · rw [if_pos hok, if_pos ((finRowsOKLeaf_iff π rs s qv r).mp hok)]
    exact tw_sumP 2 (wFolds WtE 6 (rs.map RndF.dec) w).2 (mleL (msgOf 9 (s.map FE2.toE2)))
      (fun y ↦ φ (alphasF 6 rs ++ y)) (mleLF 9 s) (wFolds_val 6 rs w φ (MA_le 6 9 w.2 hw.1.2) hw.2)
      (fun x ↦ (toE2_mleLF 9 s x).symm) 9 [] (foldsCF 6 rs σ) [] _ rfl (foldsC_eq 6 rs σ) π tr
  · rw [if_neg hok, if_neg (fun h ↦ hok ((finRowsOKLeaf_iff π rs s qv r).mpr h)), replayP_fail]
    exact Option.Rel.none

/-- 64-lane level-0 row reader in `FE2` matching `Lvm6.Leaf.Dep.laneVal64` (`63 - s`). -/
@[inline] def laneF64Leaf (z : Bool) (π : ByteArray) (r : RowsF) (oo : Option ℕ) (s : ℕ) : FE2 :=
  match oo with
  | none => 0
  | some o => if z then FE2.ofK (rowWordF π r o (63 - s))
      else ⟨rowWordF π r o (2 * s), rowWordF π r o (2 * s + 1)⟩

theorem laneVal64Leaf_eq (z : Bool) (π : ByteArray) (r : RowsF) (k s : ℕ) :
    Lvm6.Leaf.Dep.laneVal64 z ((r.dec π).getD k []) s = FE2.toE2 (laneF64Leaf z π r r.os[k]? s) := by
  rcases h : r.os[k]? with _ | o
  · have hrow : (r.dec π).getD k [] = [] := by
      simp [RowsF.dec, List.getD_eq_getElem?_getD, List.getElem?_map, h]
    rw [hrow]
    cases z
    · exact QuadraticAlgebra.ext rfl rfl
    · show algebraMap K E2 (([] : List K).getD (63 - s) 0) = FE2.toE2 0
      rw [List.getD_nil, map_zero]
      rfl
  · have hrow : (r.dec π).getD k [] = padRowOf kOfBytes r.wd r.oc (((Lvm.Replay.bl π).drop o).take r.lb) := by
      simp [RowsF.dec, List.getD_eq_getElem?_getD, List.getElem?_map, h]
    rw [hrow]
    cases z
    · exact QuadraticAlgebra.ext (toBF64_rowWordF π r o (2 * s)).symm (toBF64_rowWordF π r o (2 * s + 1)).symm
    · show algebraMap K E2 _ = FE2.toE2 (FE2.ofK _)
      rw [toE2_ofK', toBF64_rowWordF]

def valsMidF64Leaf (z : Bool) (κ ℓ h c t : ℕ) (rs : List RndF) (π : ByteArray) (hi qv : List FE2) (r : RowsF) :
    List FE2 :=
  List.ofFn fun k : Fin t => valAtF κ ℓ rs hi (posNF h c qv k) (laneF64Leaf z π r r.os[(k : ℕ)]?)

/-- Fast opening of Pure-Leaf_16 (64-lane level 0 via `valsMidF64Leaf`). -/
def fMidLeaf64 (frest : (List FE2 → FE2) → FE2 → VF Bool) (φ : List FE2 → FE2) (σ : FE2) : VF Bool :=
  VF.bind (fRounds (Lvm6.Params17.foldGrindAt 0) 6) fun rs =>
  VF.bind (fTail 6 19 128 0 (Lvm6.Params17.midOodGrind 0) 14 19 6 (posListF 21 6 38)
    (valsMidF64Leaf true 15 6 21 6 38 rs)) fun o =>
  frest (glueF 14 38 (fun y => φ (alphasF 6 rs ++ y)) o.zv (o.qv.getD 7 0) (posNF 21 6 o.qv))
    (gluedCF (foldsCF 6 rs σ) o.y (o.qv.getD 7 0) 38 o.c)

def fWhirLeaf (f : List FE2 → FE2) (v : FE2) : VF Bool :=
  fMidLeaf64 fFinLeaf (fun y => f ((padFLeaf y).drop 6 ++ (padFLeaf y).take 6)) v

theorem tw_whirPLeaf (f : List FE2 → FE2) (v : FE2) (hma : StackClaim6.Multiaffine 21 (clDec f v)) :
    TwinF id (whirPLeaf (clDec f v)) (fWhirLeaf f v) := by
  have hval : ∀ x : List FE2, (w₀Leaf (clDec f v)).2 (x.map FE2.toE2) =
      FE2.toE2 ((fun y ↦ f ((padFLeaf y).drop 6 ++ (padFLeaf y).take 6)) x) := fun x ↦ by
    show FE2.toE2 (f (((padLeaf (x.map FE2.toE2)).drop 6 ++
      (padLeaf (x.map FE2.toE2)).take 6).map FE2.ofE2)) = _
    rw [padLeaf_map]
    simp only [← List.map_drop, ← List.map_take, ← List.map_append, List.map_map, Function.comp_def,
      FE2.ofE2_toE2, List.map_id']
  have hps : ∀ qv : List FE2, (List.ofFn fun k => (Whir.qPos midLeaf0.L (qv.map FE2.toE2) k : ℕ)) =
      posListF 21 6 38 qv := fun qv =>
    congrArg List.ofFn (funext fun k => posE2_val 21 6 7 38 (by norm_num) (by norm_num) qv k)
  rw [whirPLeaf, show (clDec f v).2 = FE2.toE2 v from rfl, ladLeaf, Whir.ladP]
  unfold fWhirLeaf fMidLeaf64
  refine tw_bind (tw_rounds (Lvm6.Params17.foldGrindAt 0) 6) fun rs =>
    tw_bind (tw_tail midLeaf0.L 19 128 0 (Lvm6.Params17.midOodGrind 0) 19 _ (posListF 21 6 38) hps
      (valsMidF64Leaf true 15 6 21 6 38 rs) fun π hi qv r k => ?_) fun o => ?_
  · rw [valsMidF64Leaf, getD_ofFn (t := 38) _ k k.isLt]
    have hp : (Whir.qPos midLeaf0.L (qv.map FE2.toE2) k : ℕ) = posNF 21 6 qv k :=
      posE2_val 21 6 7 38 (by norm_num) (by norm_num) qv k
    show Lvm6.Leaf.Dep.valsE64 true 21 6 15 (by norm_num) (rs.map RndF.dec) (hi.map FE2.toE2) _ (r.dec π) k = _
    unfold Lvm6.Leaf.Dep.valsE64 Whir.rowAt
    simp only [valAtF]
    rw [domE_eq 21 (by norm_num) _ (posNF 21 6 qv k) hp, highEval_eq 15 6 (by norm_num) (by norm_num),
      foldRowE_eq _ 6 rs _ (laneF64Leaf true π r r.os[(k : ℕ)]?) (fun v => laneVal64Leaf_eq true π r k _),
      bitsToNat_zero, toE2_sub']
  · refine ladP_claim ?_ (tw_finLeaf _ _ _ ⟨Whir.hglue_E (by norm_num) (w₀Leaf (clDec f v)) ⟨rfl, MA_w₀Leaf _ hma⟩ _ _,
      fun x => ?_⟩)
    · show Whir.gluedC (Whir.foldsC 6 (rs.map RndF.dec) (FE2.toE2 v)) (FE2.toE2 o.y)
        ((o.qv.map FE2.toE2).getD 7 0) (fun k => FE2.toE2 (o.c.getD k 0)) = _
      rw [foldsC_eq, ← toE2_getD]
      exact gluedC_eq 38 _ _ _ o.c
    · exact wGlueE_eq 9 6 14 38 21 (by norm_num) _ (fun y => f ((padFLeaf (alphasF 6 rs ++ y)).drop 6 ++
        (padFLeaf (alphasF 6 rs ++ y)).take 6))
        (fun x => wFolds_val 6 rs (w₀Leaf (clDec f v)) _ (MA_le 6 15 _ (MA_w₀Leaf _ hma)) hval x)
        _ o.zv rfl _ (toE2_getD o.qv 7).symm _ (fun k => posE2_val 21 6 7 38 (by norm_num) (by norm_num) o.qv k) x

/-- Fast `treeColsLeaf` in the word field. -/
def treeColsFLeaf (h : Digest) (out : TreeOutF) : List (List FE2 × FE2) :=
  (List.range 4).map (fun m ↦ (out.ρ ++ [0] ++ bitsF m 3,
      out.dd.getD m 0 + eqAtF out.ρ 0 * algebraMap K FE2 (out.δ.getD m 0))) ++
    (List.range 4).map (fun m ↦ (out.ρ ++ [0] ++ bitsF (4 + m) 3, out.dd.getD (4 + m) 0)) ++
    (List.range 4).map (fun m ↦ (bitsF 0 18 ++ bitsF (4 + m) 3, algebraMap K FE2 (K.ofLane (dLane h m))))

theorem treeColsFLeaf_dec (h : Digest) (out : TreeOutF) :
    (treeColsFLeaf h out).map (fun c ↦ (c.1.map FE2.toE2, FE2.toE2 c.2)) = treeColsLeaf h out.dec := by
  have hA : ∀ k : K, tE (algebraMap K FE2 k) = algebraMap K E2 k := toE2_algebraMap
  simp only [treeColsFLeaf, treeColsLeaf, TreeOutF.dec, List.map_append, List.map_map,
    Function.comp_def, List.map_cons, List.map_nil, ← coe_tE, map_add, map_mul, map_zero, map_eqAtF, map_getD,
    map_bitsF tE, hA, kF]

def toSFLeaf (h : Digest) (out : TreeOutF) : TreeSF := ⟨out.en.pt.take 21, out.en.s, treeColsFLeaf h out⟩

theorem toSFLeaf_dec (h : Digest) (out : TreeOutF) : (toSFLeaf h out).dec = toSLeaf h out.dec := by
  unfold toSFLeaf TreeSF.dec toSLeaf
  rw [← treeColsFLeaf_dec, List.map_map, List.map_take]
  rfl

def fTreePhLeaf (x : Lvm6.Hdr) : VF TreeSF :=
  VF.bind (fTreeProg 18) fun out => VF.pure (toSFLeaf x.h out)

theorem tw_treePhLeaf (x : Lvm6.Hdr) : TwinF TreeSF.dec (treePhLeaf x) (fTreePhLeaf x) :=
  tw_bind (tw_treeProg 18) fun out ↦ tw_pure (toSFLeaf_dec x.h out)

/-- Fast 1-map ring switch for Pure-Leaf_16. -/
def ringOutLeafF (as : List Digest) : (List FE2 × List FE2) × FE2 :=
  (((as.take 8).map fe2OfAns, ((as.drop 8).take 8).map fe2OfAns), V.ansAt as 16)

def claimOfLeafF (sl : SliceF) (st : List FClaim) (o : (List FE2 × List FE2) × FE2) : FClaim :=
  batchF o.2 (Lvm6.Leaf.Dep.placeLeafC (ringOfF sl o.1.1 o.1.2) st)

theorem claimOfLeafF_dec (sl : SliceF) (st : List FClaim) (as : List Digest) :
    (claimOfLeafF sl st (ringOutLeafF as)).dec =
      claimOfLeaf sl.dec (st.map FClaim.dec) (ringOutLeaf (as.map chalOf)) := by
  simp only [claimOfLeafF, claimOfLeaf, batchF_dec, Lvm6.Leaf.Dep.placeLeafC, List.map_append,
    List.map_cons, List.map_take, List.map_drop, ringOfF_dec, ringOutLeafF, ringOutLeaf,
    decAns, map_fe2OfAns]

def fRingPhLeaf (sl : SliceF) (st : List FClaim) : VF FClaim :=
  VF.guard (decide (sl.pt.length = 21 ∧ 1 + st.length ≤ 16)) <|
  VF.bind (VF.bind fSample fun _ => VF.pure ()) fun _ =>
  VF.bind fRead fun _ =>
  VF.bind (fSamples 17) fun as =>
  VF.guard (powHead 12 as) (VF.pure (claimOfLeafF sl st (ringOutLeafF as)))

theorem tw_ringPhLeaf (sl : SliceF) (st : List FClaim) :
    TwinF FClaim.dec (ringPhLeaf sl.dec (st.map FClaim.dec)) (fRingPhLeaf sl st) := by
  unfold ringPhLeaf fRingPhLeaf
  refine tw_guard _ _ (by simp [SliceF.dec]) ?_
  refine tw_bind (d := fun _ ↦ ()) (tw_sample fun _ ↦ tw_pure rfl) fun _ ↦ ?_
  refine tw_skipRead ?_
  unfold ringBodyLeaf
  refine tw_bindR (twin_samples 17) fun π as cs hcs tr ↦ ?_
  subst hcs
  exact tw_guard _ _ (powHead_iff 12 as) (tw_pure (claimOfLeafF_dec sl st as)) π tr

private theorem ringPhLeaf_ma (sl : SliceClaim) (st : List StackClaim6)
    (hst : ∀ c ∈ st, c.Multiaffine 21) :
    RetAll (fun cl ↦ cl.Multiaffine 21) (ringPhLeaf sl st) := by
  unfold ringPhLeaf
  refine retAll_require (sl.pt.length = 21 ∧ 1 + st.length ≤ 16) fun hok ↦ ?_
  generalize e2Sep = p1
  generalize VerifierProgram.readScalar = p2
  refine retAll_bind' p1 fun _ ↦ ?_
  refine retAll_bind' p2 fun _ ↦ ?_
  unfold ringBodyLeaf
  generalize VerifierProgram.sampleChallenges 17 = p3
  refine retAll_bind' p3 fun cs ↦ ?_
  refine retAll_require (powOK 12 (cs.headD 0)) fun _ ↦ ?_
  exact (multiaffine_iff_mle 21 _).mpr
    (claimOfLeaf_mle sl st _ hok.1 fun c hc ↦ (multiaffine_iff_mle 21 c).mp (hst c hc))

/-- Fast `progLeaf` in the word field. -/
def fProgLeaf (x : Lvm6.Hdr) : VF Bool :=
  VF.guard (decide (x.b = 0)) <|
  VF.bind (fCommit6 P17L) fun c0 =>
  VF.bind (fTreePhLeaf x) fun t =>
  VF.bind (fRingPhLeaf ⟨t.pt, t.s⟩ (c0 :: t.cols.map pcF)) fun cl =>
  fWhirLeaf cl.f cl.v

theorem tw_progLeaf (x : List UInt8) : TwinF id (progLeaf x) (fProgLeaf (hdrView P17L x)) := by
  unfold progLeaf fProgLeaf
  refine tw_guard _ _ (by simp) ?_
  refine tw_bindRA (tw_commit6 P17L) commitLeaf_ma fun c0 hc0 ↦ ?_
  refine tw_bindRA (tw_treePhLeaf (hdrView P17L x)) (treePhLeaf_ma (hdrView P17L x)) fun t ht ↦ ?_
  have htsl : (⟨t.pt, t.s⟩ : SliceF).dec = t.dec.slices := rfl
  have htst : (c0 :: t.cols.map pcF).map FClaim.dec = c0.dec :: t.dec.claims := by
    simp only [List.map_cons, List.map_map, Function.comp_def, pcF_dec]; rfl
  rw [← htsl, ← htst]
  refine tw_bindRA (tw_ringPhLeaf ⟨t.pt, t.s⟩ (c0 :: t.cols.map pcF))
    (ringPhLeaf_ma _ _ (by
      rw [htst]
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact hc0
      · exact ht c hc')) fun cl hcl ↦ ?_
  exact tw_whirPLeaf cl.f cl.v hcl

/-- Extract final boolean from a `VF Bool` result. -/
def boolOfLeafRes : Option (Bool × List V.NV) → Bool
  | some (b, []) => b
  | _ => false

/-- Fast decision function of Pure-Leaf_16. -/
def FLeaf (π : ByteArray) (acc : List V.NV) : Bool :=
  boolOfLeafRes (fProgLeaf (hdrView P17L ((Lvm.Replay.bl π).take (V.hdrLen (toVL P17L)))) π acc.reverse)

private theorem FLeaf_eq_aux (x : List UInt8) (π : ByteArray) (acc : List V.NV) :
    boolOfLeafRes (fProgLeaf (hdrView P17L x) π acc.reverse) =
      V.replay (progLeaf x) (acc.map (V.NV.val π)).reverse := by
  rw [V.replay_eq, ← List.map_reverse]
  have hr := tw_progLeaf x π acc.reverse
  revert hr
  generalize fProgLeaf (hdrView P17L x) π acc.reverse = rf
  generalize replayP (progLeaf x) (List.map (V.NV.val π) acc.reverse) = rp
  intro hr
  cases hr with
  | none => rfl
  | some h =>
    rename_i a b
    rcases a with ⟨b1, r1⟩
    rcases b with ⟨b2, r2⟩
    obtain ⟨hb, hrest⟩ := h
    simp only [id] at hb
    subst hb; subst hrest
    cases r1 <;> rfl

theorem FLeaf_eq (π : ByteArray) (acc : List V.NV) :
    FLeaf π acc = V.replay (progLeaf ((Lvm.Replay.bl π).take (V.hdrLen (toVL P17L))))
      (acc.map (V.NV.val π)).reverse :=
  FLeaf_eq_aux _ π acc

/-- **The executable Pure-Leaf_16 verifier** (`magicLeaf = 0x04`, canonical `.tag228`). -/
def VLeaf : SProg := fun vk c π => V.VS6M magicLeaf (toVL P17L) FLeaf vk c π

/-- Pure-Leaf_16 version tag (`0x04`). -/
def isLeaf (π : Proof) : Bool := π.data.getD 7 0 == 0x04
def isLeafH (x : List UInt8) : Bool := x.getD 7 0 == 0x04

theorem isLeafH_take (π : Proof) (n : ℕ) (hn : 8 ≤ n) : isLeafH (π.data.toList.take n) = isLeaf π := by
  simp only [isLeafH, isLeaf, List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?, List.getElem?_take,
    show 7 < n by omega, if_true, Array.getElem?_toList]

/-- **`VLeaf` refines `schemeLeaf`** (on every log). -/
theorem VLeaf_refines (vk : Digest) (L : Log) (c : Digest) (π : Proof)
    (h : (VLeaf vk c π).runLog L = some true) :
    ((schemeLeaf vk).V c π).runLog L = some true := by
  rw [VLeaf, V.VS6M_eq magicLeaf (toVL P17L) vk (fun x acc => V.replay (progLeaf x) acc.reverse)
    FLeaf FLeaf_eq c π] at h
  exact V.replay_refinesM magicLeaf (toVL P17L) vk progLeaf L c π h

theorem queries_P17L : 2 + V.qOf (toVL P17L).levs (toVL P17L).sched ≤ qVlvm := by
  decide +kernel

/-- **`VLeaf` asks at most `qVlvm` queries** on every oracle. -/
theorem queries_VLeaf (H : ByteArray → Digest) (vk c : Digest) (π : Proof) :
    ((VLeaf vk c π).queries H).length ≤ qVlvm := by
  have h1 : ((VLeaf vk c π).queries H).length ≤ 2 + V.qOf (toVL P17L).levs (toVL P17L).sched := by
    unfold VLeaf V.VS6M
    rw [V.walkH_eq]
    split
    · split
      · simp only [OProg.queries, List.length_cons]
        have := V.qsim_walk π (toVL P17L).levs H (toVL P17L).sched ([], 0)
          (fun ns => OProg.ret (FLeaf π ns.acc && decide (π.size ≤ ns.off))) 0
          (fun _ _ => by simp [OProg.queries])
          ⟨V.hdrLen (toVL P17L), ByteArray.empty,
            H (Lvm.digestBytes (H V.q0Q) ++ π.extract 0 (V.hdrLen (toVL P17L))), [], [], [], 0⟩ rfl
        unfold V.qOf V.driveN at *
        omega
      · simp [OProg.queries]
    · simp [OProg.queries]
  exact h1.trans queries_P17L

/-- `VLeaf` rejects any proof whose version byte is not `0x04`. -/
theorem VLeaf_not_isLeaf (vk c : Digest) (π : Proof) (h : isLeaf π = false) :
    VLeaf vk c π = .ret false := by
  unfold VLeaf V.VS6M
  split
  · rename_i hs
    have hv : π.data.getD 7 0 ≠ magicLeaf.getD 7 0 := by
      have : π.data.getD 7 0 ≠ 0x04 := by simpa [isLeaf] using h
      exact this
    rw [V.hdrOkWithM_ver magicLeaf _ _ _ vk c π _ (by simp [V.hdrLen]; omega) hs hv, Bool.false_and,
      if_neg (by simp)]
  · rfl

/-- `VS6` rejects any version-`0x04` proof. -/
theorem VS6_isLeaf (sh : V.VShape) (F : ByteArray → List V.NV → Bool) (vk c : Digest) (π : Proof)
    (h : isLeaf π = true) : V.VS6 sh F vk c π = .ret false := by
  rw [← V.VS6H_eq, ← V.VS6M_magic6]
  unfold V.VS6M
  split
  · rename_i hs
    have hv : π.data.getD 7 0 ≠ V.magic6.getD 7 0 := by
      have : π.data.getD 7 0 = 0x04 := by simpa [isLeaf] using h
      rw [this]; decide
    rw [V.hdrOkWithM_ver V.magic6 _ _ _ vk c π _ (by simp [V.hdrLen]; omega) hs hv, Bool.false_and,
      if_neg (by simp)]
  · rfl

end Lvm6.Leaf
