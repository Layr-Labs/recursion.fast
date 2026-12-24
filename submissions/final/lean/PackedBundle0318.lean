import PackedBundle0315
import PackedBundle0301
import PackedBundle0312
import PackedBundle0316
import PackedBundle0303
import PackedBundle0098
import Batteries.Tactic.OpenPrivate
import PackedBundle0308

section ScopePackedDivision


namespace Lvm6.Balanced.Samples
theorem count_eq (l : Fin 3) : Rows.quota l = degree l + 2 * RowFold.rounds l + 1 :=
  Packed674.Recovery.quota_eq l
end Lvm6.Balanced.Samples
namespace Lvm6.Balanced.Decoder
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters Polynomial
open Solver (Row)
open RowFold (rounds)
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

def numAt (p n j : Nat) := p+2*(n-1-j)
def denAt (p n j : Nat) := numAt p n j+1

theorem Stored.coeffs {M : Mem} {p n : Nat} {u : Row K} (h : Stored M p n u)
    (j : Nat) (hj : j < n) :
    rdK M (numAt p n j) = u.num.coeff j ∧ rdK M (denAt p n j) = u.den.coeff j := by
  have he := h.2 (n-1-j) (by omega)
  rw [show n-1-(n-1-j) = j by omega] at he
  exact ⟨congrArg (fun z : E2 => z.re) he,congrArg (fun z : E2 => z.im) he⟩

def probeDen (p n j : Nat) : XIR :=
  .seq (.blk [.const 59 (toWord (denAt p n j))]) (.load 60 59)

theorem probe_sem (I : Array Word) (s : St) (hs : Inv s.M) {p n : Nat} {u : Row K}
    (h : Stored s.M p n u) (hb : p+2*n < 2^64) (j : Nat) (hj : j < n) (hl : regs ≤ p) :
    let t := semXIR I (probeDen p n j) s
    Inv t.M ∧ rdK t.M 60 = u.den.coeff j ∧ ∀ z, 60 < z → rd t.M z = rd s.M z := by
  let a := semXIR I (.blk [.const 59 (toWord (denAt p n j))]) s
  have ha : Inv a.M := inv_sem I (by simp [WF,Prim.dst]) hs
  have he : rd a.M 59 = toWord (denAt p n j) ∧ ∀ z, 59 < z → rd a.M z = rd s.M z := by
    unfold a
    rw [kc_blk_rd (by simp [Prim.dst]) I s hs.1]
    simp [kcEval,kcStep,upd]
    intro z hz; simp [show z ≠ 59 by omega]
  obtain ⟨hx,hf,hi⟩ := load_sem I a ha (d := 60) (by decide) (by decide) he.1
    (by unfold denAt numAt; omega)
  have hz : 59 < denAt p n j := by unfold denAt numAt; unfold regs at hl; omega
  exact ⟨hi,(congrArg wK (hx.trans (he.2 _ hz))).trans (h.coeffs j hj).2,
    fun z hk => (hf z (by omega)).trans (he.2 z (by omega))⟩

/-- Dispatch to a degree-specific division loop after testing each possible
leading coefficient from highest to lowest. -/
def scanDen (p n : Nat) (f : Nat → XIR) : Nat → XIR
  | 0 => .seq (probeDen p n 0) (f 0)
  | j+1 => .seq (probeDen p n (j+1)) (.ite 60 (f (j+1)) (scanDen p n f j))

theorem scan_sem (I : Array Word) (s : St) (hs : Inv s.M) {p n : Nat} {u : Row K}
    (h : Stored s.M p n u) (hb : p+2*n < 2^64) (hl : regs ≤ p)
    (f : Nat → XIR) (j : Nat) (hj : j < n) (hd : u.den.natDegree ≤ j) (hn : u.den ≠ 0) :
    ∃ t : St, Inv t.M ∧ rdK t.M 60 = u.den.leadingCoeff ∧
      (∀ z, 60 < z → rd t.M z = rd s.M z) ∧
      semXIR I (scanDen p n f j) s = semXIR I (f u.den.natDegree) t := by
  induction j generalizing s with
  | zero =>
    obtain ⟨hi,he,hf⟩ := probe_sem I s hs h hb 0 hj hl
    have hz : u.den.natDegree = 0 := by omega
    refine ⟨_,hi,?_,hf,?_⟩
    · rw [leadingCoeff,hz,he]
    · rw [hz,scanDen,semXIR_seq]
  | succ j ih =>
    let t := semXIR I (probeDen p n (j+1)) s
    obtain ⟨hi,he,hf⟩ := probe_sem I s hs h hb (j+1) hj hl
    have hzero : rd t.M 60 = 0 ↔ u.den.coeff (j+1) = 0 := by
      rw [← he]; exact wK_inj.symm
    rw [scanDen,semXIR_seq,semXIR_ite]
    by_cases hz : u.den.natDegree = j+1
    · have hne : rd t.M 60 ≠ 0 := fun h0 => hn (leadingCoeff_eq_zero.mp (by
        rw [leadingCoeff,hz]; exact hzero.mp h0))
      rw [ite_eq_right hne]
      refine ⟨t,hi,?_,hf,?_⟩
      · rw [leadingCoeff,hz]; exact he
      · rw [hz]
    · have h0 := hzero.mpr (coeff_eq_zero_of_natDegree_lt (by omega))
      rw [ite_eq_left h0]
      have ht := h.frame (N := t.M) hl (fun z h' => hf z (by unfold regs at h'; omega))
      obtain ⟨v,hv,ha,hk,eq⟩ := ih t hi ht (by omega) (by omega)
      exact ⟨v,hv,ha,fun z h' => (hk z h').trans (hf z h'),eq⟩

def chooseDen (l : Fin 3) (f : Bool → Nat → XIR) : XIR :=
  .seq compareWeights (.ite 194 (scanDen (bank true) (capacity l) (f true) (rounds l))
    (scanDen (bank false) (capacity l) (f false) (rounds l)))

theorem chooseDen_sem (l : Fin 3) (I : Array Word) (s : St) (hs : Inv s.M)
    (r : Solver.Pair K) (h : Banks l s.M r) (hw : Weights s.M r)
    (bm : r.1.w < 2^64) (bn : r.2.w < 2^64) (hd : (Solver.pick r).den.natDegree ≤ rounds l)
    (hn : (Solver.pick r).den ≠ 0) (f : Bool → Nat → XIR) :
    let a := Solver.pick r
    ∃ side t, Inv t.M ∧ rdK t.M 60 = a.den.leadingCoeff ∧
      Stored t.M (bank side) (capacity l) a ∧
      (∀ z, 194 < z → rd t.M z = rd s.M z) ∧
      semXIR I (chooseDen l f) s = semXIR I (f side a.den.natDegree) t := by
  let v := semXIR I compareWeights s
  obtain ⟨hi,he,hf⟩ := compare_sem I s hs hw.1 hw.2 bm bn
  have ha : Banks l v.M r := h.frame (fun z hz => hf z (by unfold regs at hz; omega))
  have hb : rounds l < capacity l := by fin_cases l <;> decide
  obtain ⟨hl,_,hm,_,hh⟩ := layout l
  let side := decide (r.2.w < r.1.w)
  have st : Stored v.M (bank side) (capacity l) (Solver.pick r) := by
    unfold side Solver.pick
    by_cases hle : r.1.w ≤ r.2.w
    · simpa [hle,not_lt.mpr hle] using ha.left.1
    · simpa [hle,lt_of_not_ge hle] using ha.right.1
  have bounds : regs ≤ bank side ∧ bank side+2*capacity l < 2^64 := by
    cases side <;> omega
  obtain ⟨t,ht,eq,hg,hu⟩ := scan_sem I v hi st bounds.2 bounds.1 (f side) _ hb hd hn
  have frame' (z : Nat) (hz : 194 < z) : rd t.M z = rd s.M z :=
    (hg z (by omega)).trans (hf z (by omega))
  refine ⟨side,t,ht,eq,st.frame bounds.1 (fun z hz => hg z (by unfold regs at hz; omega)),frame',?_⟩
  rw [← hu,chooseDen,semXIR_seq,semXIR_ite]
  simp only [he]
  by_cases hle : r.1.w ≤ r.2.w
  · simp [side,hle,not_lt.mpr hle,v]
  · simp [side,hle,lt_of_not_ge hle,v]

def Limits (P : XIR) (size fuel : Nat) : Prop :=
  WF P ∧ NoLoopT P ∧ hasOut P = false ∧ sizeIR P ≤ size ∧
  (∀ t, cost P t ≤ fuel) ∧ ∀ z, 194 < z → ¬ Writes P z

theorem scan_static (p n : Nat) (f : Nat → XIR) (j size fuel : Nat)
    (h : ∀ i ≤ j, Limits (f i) size fuel) :
    Limits (scanDen p n f j) ((j+1)*(size+5)) (fuel+5*(j+1)) := by
  induction j with
  | zero =>
    obtain ⟨hw,hl,ho,hz,hc,hf⟩ := h 0 le_rfl
    simp [Limits,scanDen,probeDen,WF,NoLoopT,hasOut,sizeIR,cost,blkSteps,Prim.dst,hw,hl,ho]
    refine ⟨by omega,fun t => ?_,fun z hz' => ?_⟩
    · have := hc t; omega
    · simp [Writes,Prim.dst,hf z hz']; omega
  | succ j ih =>
    obtain ⟨aw,al,ao,az,ac,af⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨hw,hl,ho,hz,hc,hf⟩ := h (j+1) le_rfl
    simp [Limits,scanDen,probeDen,WF,NoLoopT,hasOut,sizeIR,cost,blkSteps,Prim.dst,
      hw,hl,ho,aw,al,ao]
    refine ⟨?_,fun t => ?_,fun z hz' => ?_⟩
    · rw [Nat.succ_mul (j+1)]; omega
    · have := hc t; have := ac t; omega
    · simp [Writes,Prim.dst,hf z hz',af z hz']; omega

theorem chooseDen_static (l : Fin 3) (f : Bool → Nat → XIR) (size fuel : Nat)
    (h : ∀ side i, i ≤ rounds l → Limits (f side i) size fuel) :
    Limits (chooseDen l f) (3+2*((rounds l+1)*(size+5))) (3+fuel+5*(rounds l+1)) := by
  obtain ⟨aw,al,ao,az,ac,af⟩ := scan_static (bank false) (capacity l) _ _ _ _ (h false)
  obtain ⟨hw,hl,ho,hz,hc,hf⟩ := scan_static (bank true) (capacity l) _ _ _ _ (h true)
  simp [Limits,chooseDen,compareWeights,WF,NoLoopT,hasOut,sizeIR,cost,blkSteps,Prim.dst,
    hw,hl,ho,aw,al,ao]
  refine ⟨by omega,fun t => ?_,fun z hz' => ?_⟩
  · have := hc t; have := ac t; omega
  · simp [Writes,Prim.dst,hf z hz',af z hz']; omega

end Lvm6.Balanced.Decoder

namespace Lvm6.Balanced.Decoder
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters Polynomial
open Finset LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds)
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 10000

/-- Descending long division. Every quotient index in the sum is strictly
larger than j. The empty sum also handles constant denominators. -/
theorem quotient_coeff {num den Q : K[X]} {e : Nat}
    (hn : num = den * Q) (hz : den ≠ 0) (he : den.natDegree = e) (j : Nat) :
    Q.coeff j = (num.coeff (j+e) -
      ∑ i ∈ Finset.range e, den.coeff i * Q.coeff (j+e-i)) * (den.coeff e)⁻¹ := by
  have nz : den.coeff e ≠ 0 := by
    rw [← he]
    exact leadingCoeff_ne_zero.mpr hz
  have split : num.coeff (j+e) =
      (∑ i ∈ Finset.range e, den.coeff i * Q.coeff (j+e-i)) + den.coeff e * Q.coeff j := by
    rw [hn,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have cut : (∑ i ∈ Finset.range (j+e+1), den.coeff i * Q.coeff (j+e-i)) =
        ∑ i ∈ Finset.range (e+1), den.coeff i * Q.coeff (j+e-i) := by
      symm
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro i _ hi
      have hi' : den.natDegree < i := by
        simp only [Finset.mem_range] at hi
        omega
      rw [coeff_eq_zero_of_natDegree_lt hi',zero_mul]
    rw [cut,Finset.sum_range_succ,Nat.add_sub_cancel]
  rw [split,add_sub_cancel_left,mul_comm (den.coeff e),mul_assoc,mul_inv_cancel₀ nz,mul_one]

/-- A valid scalar locator forces exact divisibility when at most r
positions disagree with the proposed degree-bounded polynomial. -/
theorem exact_product {n d r : Nat} {dom : Fin n ↪ K} {q : Fin n → K}
    {S : Finset (Fin n)} {num den Q : K[X]}
    (h : Locate.Fits dom S (fun _ : Unit => q) r d den (fun _ => num))
    (hd : Q.natDegree ≤ d) (many : d+2*r < S.card)
    (miss : (S.filter fun i => Q.eval (dom i) ≠ q i).card ≤ r) :
    num = den * Q := by
  by_contra hn
  have deg : (num - den * Q).natDegree ≤ d+r :=
    (natDegree_sub_le _ _).trans (max_le (h.num ()) (natDegree_mul_le.trans
      ((Nat.add_le_add h.deg hd).trans (by omega))))
  have bound := card_filter_eval_eq_zero_le dom (sub_ne_zero.mpr hn)
    (S.filter fun i => Q.eval (dom i) = q i) (by
      intro i hi
      obtain ⟨hs,he⟩ := Finset.mem_filter.mp hi
      rw [eval_sub,eval_mul,he,h.eqn i hs (),sub_self])
  have split := Finset.card_filter_add_card_filter_not (s := S) (fun i => Q.eval (dom i) = q i)
  change (S.filter fun i => ¬Q.eval (dom i) = q i).card ≤ r at miss
  omega

end Lvm6.Balanced.Decoder

namespace Lvm6.Balanced.Decoder
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 10000

/-- Invert the leading coefficient once, before the quotient loop. -/
def invertLead : XIR := .blk (invKC 61 60)

theorem invertLead_static :
    WF invertLead ∧ NoLoopT invertLead ∧ hasOut invertLead = false ∧
    sizeIR invertLead = 1033 ∧ (∀ t, cost invertLead t = 1033) ∧
    ∀ z, 61 < z → ¬ Writes invertLead z := by
  refine ⟨wf_invK 61 60 (by decide), by simp [invertLead,NoLoopT],
    by simp [invertLead,hasOut],?_,cost_invK 61 60,?_⟩
  · rw [invertLead,sizeIR,len_invKC]; rfl
  · intro z hz h
    obtain ⟨op,hop,he⟩ := h
    have := invKC_dst 61 60 op hop
    omega

theorem invertLead_sem (I : Array Word) (s : St) (hs : Inv s.M) :
    let t := semXIR I invertLead s
    Inv t.M ∧ rdK t.M 61 = (rdK s.M 60)⁻¹ ∧
    ∀ z, 12 ≤ z → z ≠ 61 → rd t.M z = rd s.M z := by
  refine ⟨inv_sem I invertLead_static.1 hs,?_,?_⟩
  · rw [invertLead,sem_blk]
    exact invKC_spec (M := s.M) (d := 61) (a := 60) hs (by decide) (by decide)
  · intro z hz hn
    rw [invertLead,sem_blk]
    exact invKC_frame 61 60 (.inr hz) hn s.M

/-- The first numerator word corresponds to degree d + e. -/
def divideInit (p n d e : Nat) : XIR := .blk [
  .const 62 (toWord (p+2*(n-1-(d+e)))),.const 63 (toWord (d+1))]
def divideSetup (p n d e : Nat) : XIR := .seq (divideInit p n d e) invertLead

theorem divideSetup_static (p n d e : Nat) :
    WF (divideSetup p n d e) ∧ NoLoopT (divideSetup p n d e) ∧
    hasOut (divideSetup p n d e) = false ∧ sizeIR (divideSetup p n d e) = 1037 ∧
    (∀ t, cost (divideSetup p n d e) t = 1037) ∧
    ∀ z, 63 < z → ¬ Writes (divideSetup p n d e) z := by
  obtain ⟨hw,hl,ho,hz,hc,hf⟩ := invertLead_static
  refine ⟨⟨by simp [divideInit,WF,Prim.dst],hw⟩,⟨by simp [divideInit,NoLoopT],hl⟩,?_,?_,?_,?_⟩
  · simp [divideSetup,divideInit,hasOut,ho]
  · simp [divideSetup,divideInit,sizeIR,blkSteps,hz]
  · intro t; simp [divideSetup,divideInit,cost,blkSteps,hc]
  · intro z hz'
    exact not_or.mpr ⟨by simp [divideInit,Writes,Prim.dst]; omega,hf z (by omega)⟩

theorem divideSetup_sem (p n d e : Nat) (I : Array Word) (s : St) (hs : Inv s.M) :
    let t := semXIR I (divideSetup p n d e) s
    Inv t.M ∧ rdK t.M 61 = (rdK s.M 60)⁻¹ ∧
    rd t.M 62 = toWord (p+2*(n-1-(d+e))) ∧ rd t.M 63 = toWord (d+1) ∧
    ∀ z, 63 < z → rd t.M z = rd s.M z := by
  let u := semXIR I (divideInit p n d e) s
  have hu : Inv u.M := inv_sem I (by simp [divideInit,WF,Prim.dst]) hs
  have h : rd u.M 62 = toWord (p+2*(n-1-(d+e))) ∧ rd u.M 63 = toWord (d+1) ∧
      ∀ z, z ≠ 62 → z ≠ 63 → rd u.M z = rd s.M z := by
    unfold u divideInit
    rw [kc_blk_rd (by simp [Prim.dst]) I s hs.1]
    simp [kcEval,kcStep,upd]
    intro z h1 h2
    simp [h1,h2]
  obtain ⟨ht,hi,hf⟩ := invertLead_sem I u hu
  dsimp only [divideSetup,semXIR_seq]
  refine ⟨ht,hi.trans ?_,(hf 62 (by decide) (by decide)).trans h.1,
    (hf 63 (by decide) (by decide)).trans h.2.1,?_⟩
  · exact congrArg (fun w : Word => (wK w)⁻¹) (h.2.2 60 (by decide) (by decide))
  · intro z hz
    exact (hf z (by omega) (by omega)).trans (h.2.2 z (by omega) (by omega))

end Lvm6.Balanced.Decoder

namespace Lvm6.Balanced.Decoder
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters Polynomial
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 10000

/-- Replace a consumed numerator coefficient by one quotient coefficient.
The intervening denominator word is retained. -/
def saveQuotient : XIR := .seq (.store 62 65) (.seq (Samples.inc 62) (Samples.inc 62))

theorem saveQuotient_static :
    WF saveQuotient ∧ NoLoopT saveQuotient ∧ hasOut saveQuotient = false ∧
    sizeIR saveQuotient = 9 ∧ (∀ t, cost saveQuotient t = 8) ∧
    ∀ z, 62 < z → ¬ Writes saveQuotient z := by
  simp [saveQuotient,Samples.inc,WF,NoLoopT,hasOut,sizeIR,cost,blkSteps,Prim.dst,Writes,cTmp]
  intro z hz; omega

theorem saveQuotient_sem (I : Array Word) (s : St) (hs : Inv s.M) {p : Nat}
    (hp : rd s.M 62 = toWord p) (hl : regs ≤ p) (hb : p < 2^64) (hz : p < s.M.size) :
    let t := semXIR I saveQuotient s
    Inv t.M ∧ rdK t.M p = rdK s.M 65 ∧ rd t.M 62 = toWord (p+2) ∧
    ∀ z, 12 ≤ z → z ≠ 62 → z ≠ p → rd t.M z = rd s.M z := by
  dsimp only [saveQuotient,semXIR_seq]
  let u := semXIR I (.store 62 65) s
  let v := semXIR I (Samples.inc 62) u
  obtain ⟨he,hf,hu⟩ := store_sem I s hs (v := 65) (by decide) (by decide) hp hl hb hz
  have hn : 62 ≠ p := by unfold regs at hl; omega
  obtain ⟨hv,ha,hg⟩ := Samples.inc_sem I u hu (by decide) (by decide)
    ((hf 62 hn (by decide)).trans hp)
  obtain ⟨ht,hc,hk⟩ := Samples.inc_sem I v hv (by decide) (by decide) ha
  exact ⟨ht,congrArg wK ((hk p hn.symm).trans ((hg p hn.symm).trans he)),hc,
    fun z hz' h1 h2 => (hk z h1).trans ((hg z h1).trans (hf z h2 (by unfold cTmp; omega)))⟩

/-- For a denominator of degree e, quotient coefficient j goes into
the numerator slot of degree j+e. The highest degrees are consumed first. -/
def QuotientPrefix (M : Mem) (p n d e done : Nat) (Q : K[X]) : Prop :=
  ∀ j ≤ d, d-j < done → rdK M (p+2*(n-1-(j+e))) = Q.coeff j

theorem QuotientPrefix.more {M N : Mem} {p n d e done : Nat} {Q : K[X]}
    (h : QuotientPrefix M p n d e done Q) (hl : regs ≤ p) (hn : d+e < n) (hd : done ≤ d)
    (he : rdK N (p+2*(n-1-(d-done+e))) = Q.coeff (d-done))
    (hf : ∀ z, regs ≤ z → z ≠ p+2*(n-1-(d-done+e)) → rd N z = rd M z) :
    QuotientPrefix N p n d e (done+1) Q := by
  intro j hj hk
  by_cases eq : j = d-done
  · subst j; exact he
  · exact (congrArg wK (hf _ (by omega) (by omega))).trans (h j hj (by omega))

theorem QuotientPrefix.read {M : Mem} {p n d e : Nat} {Q : K[X]}
    (h : QuotientPrefix M p n d e (d+1) Q) (j : Nat) (hj : j ≤ d) :
    rdK M (p+2*(n-1-(j+e))) = Q.coeff j :=
  h j hj (by omega)

def quotientAddr (p n e j : Nat) := p+2*(n-1-(j+e))

/-- The only heap cells that may have changed are the consumed numerator slots. -/
def QuotientFrame (M N : Mem) (p n d e done : Nat) : Prop :=
  ∀ z, regs ≤ z → (∀ j ≤ d, d-j < done → z ≠ quotientAddr p n e j) → rd N z = rd M z

theorem QuotientFrame.more {M N T : Mem} {p n d e done : Nat}
    (h : QuotientFrame M N p n d e done) (hd : done ≤ d)
    (hf : ∀ z, regs ≤ z → z ≠ quotientAddr p n e (d-done) → rd T z = rd N z) :
    QuotientFrame M T p n d e (done+1) := by
  intro z hz hn
  exact (hf z hz (hn (d-done) (by omega) (by omega))).trans
    (h z hz (fun j hj hdone => hn j hj (by omega)))

theorem QuotientFrame.read_num {M N : Mem} {p n d e done : Nat} {u : Solver.Row K}
    (h : QuotientFrame M N p n d e done) (a : Stored M p n u)
    (hl : regs ≤ p) (hn : d+e < n) {j : Nat} (hj : j+e < n)
    (hnew : d < j ∨ done ≤ d-j) :
    rdK N (quotientAddr p n e j) = u.num.coeff (j+e) := by
  have he := a.2 (n-1-(j+e)) (by omega)
  rw [show n-1-(n-1-(j+e)) = j+e by omega] at he
  have hf := h (quotientAddr p n e j) (by unfold quotientAddr; omega)
    (fun k hk hm => by unfold quotientAddr; omega)
  exact (congrArg wK hf).trans (congrArg (fun z : E2 => z.re) he)

theorem QuotientFrame.read_den {M N : Mem} {p n d e done : Nat} {u : Solver.Row K}
    (h : QuotientFrame M N p n d e done) (a : Stored M p n u)
    (hl : regs ≤ p) {i : Nat} (hi : i < n) :
    rdK N (p+2*(n-1-i)+1) = u.den.coeff i := by
  have he := a.2 (n-1-i) (by omega)
  rw [show n-1-(n-1-i) = i by omega] at he
  have hf := h (p+2*(n-1-i)+1) (by omega)
    (fun k _ _ => by unfold quotientAddr; omega)
  exact (congrArg wK hf).trans (congrArg (fun z : E2 => z.im) he)

/-- During the first e iterations, a higher quotient slot may still hold
an original numerator coefficient. Its degree then forces it to be zero. -/
theorem QuotientFrame.read_prior {M N : Mem} {p n d e done : Nat}
    {u : Solver.Row K} {Q : K[X]} (h : QuotientFrame M N p n d e done)
    (a : Stored M p n u) (hu : u.num.natDegree ≤ d+e) (hq : Q.natDegree ≤ d)
    (hp : QuotientPrefix N p n d e done Q) (hl : regs ≤ p) (hn : d+2*e < n)
    {j i : Nat} (hj : j+done = d) (hi : i < e) :
    rdK N (quotientAddr p n e (j+e-i)) = Q.coeff (j+e-i) := by
  by_cases hk : j+e-i ≤ d
  · exact hp _ hk (by omega)
  · rw [h.read_num a hl (by omega) (by omega) (.inl (by omega)),
        coeff_eq_zero_of_natDegree_lt (show u.num.natDegree < j+e-i+e by omega),
        coeff_eq_zero_of_natDegree_lt (show Q.natDegree < j+e-i by omega)]

theorem quotientAddr_step {p n d e done : Nat} (hn : d+e < n) (hd : done ≤ d) :
    quotientAddr p n e (d-done) = quotientAddr p n e d + 2*done := by
  unfold quotientAddr; omega

theorem saveQuotient_keep_inv (I : Array Word) (s : St) (hs : Inv s.M) {p : Nat}
    (hp : rd s.M 62 = toWord p) (hl : regs ≤ p) (hb : p < 2^64) (hz : p < s.M.size) :
    rdK (semXIR I saveQuotient s).M 61 = rdK s.M 61 := by
  obtain ⟨_,_,_,hf⟩ := saveQuotient_sem I s hs hp hl hb hz
  exact congrArg wK (hf 61 (by decide) (by decide) (by unfold regs at hl; omega))

end Lvm6.Balanced.Decoder

namespace Lvm6.Balanced.Decoder
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 10000

/-- Load the current numerator term into the division accumulator. -/
def loadNum : XIR := .load 65 62

/-- Scale the accumulator by the precomputed inverse leading coefficient. -/
def scaleNum : XIR := sIR [.mul 65 65 61]

theorem loadNum_static :
    WF loadNum ∧ NoLoopT loadNum ∧ hasOut loadNum = false ∧
    sizeIR loadNum = 1 ∧ (∀ t, cost loadNum t = 1) ∧
    ∀ z, 65 < z → ¬ Writes loadNum z := by
  simp [loadNum,WF,NoLoopT,hasOut,sizeIR,cost,Writes]
  intro z hz; omega

theorem scaleNum_ok : ∀ o ∈ [SOp.mul 65 65 61], o.Ok := by
  simp [SOp.Ok,regs]

theorem scaleNum_static :
    WF scaleNum ∧ NoLoopT scaleNum ∧ hasOut scaleNum = false ∧
    sizeIR scaleNum = 15 ∧ (∀ t, cost scaleNum t = 15) ∧
    ∀ z, 65 < z → ¬ Writes scaleNum z := by
  refine ⟨wf_sIR _ scaleNum_ok,noLoopT_sIR _,hasOut_sIR _,?_,?_,?_⟩
  · simp [scaleNum,sizeIR_sIR,sSize]
  · intro t; simp [scaleNum,cost_sIR,sCost]
  · intro z hz
    simp [scaleNum,writes_sIR_iff,SOp.Wr,SOp.dst,SOp.isMul]; omega

theorem loadNum_sem (I : Array Word) (s : St) (hs : Inv s.M) {p : Nat}
    (hp : rd s.M 62 = toWord p) (hb : p < 2^64) :
    let t := semXIR I loadNum s
    Inv t.M ∧ rdK t.M 65 = rdK s.M p ∧ ∀ z, 12 ≤ z → z ≠ 65 → rd t.M z = rd s.M z := by
  obtain ⟨he,hf,hi⟩ := load_sem I s hs (d := 65) (by decide) (by decide) hp hb
  exact ⟨hi,congrArg wK he,fun z _ hz => hf z hz⟩

theorem scaleNum_sem (I : Array Word) (s : St) (hs : Inv s.M) :
    let t := semXIR I scaleNum s
    Inv t.M ∧ rdK t.M 65 = rdK s.M 65 * rdK s.M 61 ∧
    ∀ z, 12 ≤ z → z ≠ 65 → rd t.M z = rd s.M z := by
  obtain ⟨hr,hf,hi,_⟩ := sIR_sem I (rd s.M) _ s (rd s.M) hs scaleNum_ok
    (fun _ _ => rfl) (fun _ _ => rfl) (by simp [sLd,SOp.LdOk])
  refine ⟨hi,?_,?_⟩
  · rw [scaleNum,Lvm.X.rdK,hr 65 (by simp [Trk,regs])]
    simp [sRun,SOp.step,mulKW_spec,Lvm.X.rdK]
  · intro z hz hn
    by_cases h : z < regs
    · exact frame I scaleNum s scaleNum_static.1 hs z h (by
        simp [scaleNum,writes_sIR_iff,SOp.Wr,SOp.dst,SOp.isMul]; omega)
    · exact hf z (by omega)

theorem loadNum_counter : ¬ Writes loadNum 64 := by
  simp [loadNum,Writes]

theorem scaleNum_counter : ¬ Writes scaleNum 64 := by
  simp [scaleNum,writes_sIR_iff,SOp.Wr,SOp.dst,SOp.isMul]

end Lvm6.Balanced.Decoder

namespace Lvm6.Balanced.Decoder
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 10000

/-- Multiply denominator coefficient i by the earlier quotient coefficient
at offset e - i from the current numerator and accumulate in register 65. -/
def productOps (p n e i : Nat) : List SOp := [
  .cst 66 (toWord (p+2*(n-1-i)+1)), .ld 66 66,
  .cst 67 (toWord (2*(e-i))), .op .sub 67 62 67, .ld 67 67,
  .mul 68 66 67, .op .xor 65 65 68]

def productTerm (p n e i : Nat) : XIR := sIR (productOps p n e i)

theorem productOps_ok (p n e i : Nat) : ∀ o ∈ productOps p n e i, o.Ok := by
  simp [productOps,SOp.Ok,Trk,regs]

theorem productTerm_frame (p n e i z : Nat) (hl : 12 ≤ z) (hh : z < 65 ∨ 68 < z) :
    ¬ Writes (productTerm p n e i) z := by
  simp [productTerm,writes_sIR_iff,productOps,SOp.Wr,SOp.dst,SOp.isMul]; omega

theorem productTerm_counter (p n e i : Nat) : ¬ Writes (productTerm p n e i) 64 :=
  productTerm_frame p n e i 64 (by decide) (.inl (by decide))

theorem productTerm_static (p n e i : Nat) :
    WF (productTerm p n e i) ∧ NoLoopT (productTerm p n e i) ∧
    hasOut (productTerm p n e i) = false ∧ sizeIR (productTerm p n e i) = 27 ∧
    (∀ t, cost (productTerm p n e i) t = 27) ∧
    ∀ z, 68 < z → ¬ Writes (productTerm p n e i) z := by
  refine ⟨wf_sIR _ (productOps_ok p n e i),noLoopT_sIR _,hasOut_sIR _,?_,?_,
    fun z hz => productTerm_frame p n e i z (by omega) (.inr hz)⟩
  · simp [productTerm,sizeIR_sIR,productOps,sSize]
  · intro t; simp [productTerm,cost_sIR,productOps,sCost]

theorem productTerm_sem (p n e i : Nat) (I : Array Word) (s : St) (hs : Inv s.M)
    {j : Nat} (hl : regs ≤ p) (hb : p+2*n < 2^64) (hj : j+2*e < n) (hi : i < e)
    (hp : rd s.M 62 = toWord (p+2*(n-1-(j+e)))) :
    let t := semXIR I (productTerm p n e i) s
    Inv t.M ∧ rdK t.M 65 = rdK s.M 65 +
      rdK s.M (p+2*(n-1-i)+1) * rdK s.M (p+2*(n-1-(j+e-i+e))) ∧
    ∀ z, 12 ≤ z → (z < 65 ∨ 68 < z) → rd t.M z = rd s.M z := by
  have addr : XOp.sub.eval (toWord (p+2*(n-1-(j+e)))) (toWord (2*(e-i))) =
      toWord (p+2*(n-1-(j+e-i+e))) := by
    rw [sub_toWord (by omega) (by omega)]
    congr 1; omega
  have hd := toNat_toWord (by omega : p+2*(n-1-i)+1 < 2^64)
  have hq := toNat_toWord (by omega : p+2*(n-1-(j+e-i+e)) < 2^64)
  have load : sLd (rd s.M) (productOps p n e i) (rd s.M) := by
    simp [productOps,sLd,SOp.LdOk,SOp.step,hp,addr,hd,hq]; omega
  obtain ⟨hr,hf,ht,_⟩ := sIR_sem I _ _ s _ hs (productOps_ok p n e i)
    (fun _ _ => rfl) (fun _ _ => rfl) load
  refine ⟨ht,?_,?_⟩
  · unfold productTerm Lvm.X.rdK
    rw [hr 65 (by simp [Trk,regs])]
    simp [productOps,sRun,SOp.step,hp,addr,hd,hq,eval_xor,wK_xor,mulKW_spec]
  · intro z hz h
    by_cases hreg : z < regs
    · exact frame I _ s (productTerm_static p n e i).1 hs z hreg (productTerm_frame p n e i z hz h)
    · exact hf z (by omega)

end Lvm6.Balanced.Decoder

namespace Lvm6.Balanced.Decoder
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters Polynomial
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

def accumulate (p n e : Nat) : Nat → XIR
  | 0 => loadNum
  | i+1 => .seq (accumulate p n e i) (productTerm p n e i)

def quotientBody (p n e : Nat) : XIR :=
  .seq (accumulate p n e e) (.seq scaleNum saveQuotient)

theorem accumulate_static (p n e i : Nat) :
    WF (accumulate p n e i) ∧ NoLoopT (accumulate p n e i) ∧ hasOut (accumulate p n e i) = false ∧
    sizeIR (accumulate p n e i) = 1+28*i ∧ (∀ t, cost (accumulate p n e i) t = 1+28*i) ∧
    ∀ z, z = 64 ∨ 68 < z → ¬ Writes (accumulate p n e i) z := by
  induction i with
  | zero =>
    obtain ⟨hw,hl,ho,hz,hc,hf⟩ := loadNum_static
    exact ⟨hw,hl,ho,hz,hc,fun z he => by rcases he with rfl|h; exact loadNum_counter; exact hf z (by omega)⟩
  | succ i ih =>
    obtain ⟨aw,al,ao,az,ac,af⟩ := ih
    obtain ⟨hw,hl,ho,hz,hc,hf⟩ := productTerm_static p n e i
    refine ⟨⟨aw,hw⟩,⟨al,hl⟩,?_,?_,?_,?_⟩
    · simp [accumulate,hasOut,ao,ho]
    · rw [accumulate,sizeIR,az,hz]; omega
    · intro t; rw [accumulate,cost,ac,hc]; omega
    · intro z he
      exact not_or.mpr ⟨af z he,productTerm_frame p n e i z (by omega) (by omega)⟩

theorem quotientBody_static (p n e : Nat) :
    WF (quotientBody p n e) ∧ NoLoopT (quotientBody p n e) ∧ hasOut (quotientBody p n e) = false ∧
    sizeIR (quotientBody p n e) = 27+28*e ∧ (∀ t, cost (quotientBody p n e) t = 26+28*e) ∧
    ∀ z, z = 64 ∨ 68 < z → ¬ Writes (quotientBody p n e) z := by
  obtain ⟨aw,al,ao,az,ac,af⟩ := accumulate_static p n e e
  obtain ⟨hw,hl,ho,hz,hc,hf⟩ := scaleNum_static
  obtain ⟨sw,sl,so,sz,sc,sf⟩ := saveQuotient_static
  refine ⟨⟨aw,hw,sw⟩,⟨al,hl,sl⟩,?_,?_,?_,?_⟩
  · simp [quotientBody,hasOut,ao,ho,so]
  · rw [quotientBody,sizeIR,sizeIR,az,hz,sz]; omega
  · intro t; rw [quotientBody,cost,cost,ac,hc,sc]; omega
  · intro z he
    refine not_or.mpr ⟨af z he,not_or.mpr ⟨?_,sf z (by omega)⟩⟩
    rcases he with rfl|h
    · exact scaleNum_counter
    · exact hf z (by omega)

theorem accumulate_sem (p n e j : Nat) (I : Array Word) (s : St) (hs : Inv s.M)
    (hl : regs ≤ p) (hb : p+2*n < 2^64) (hj : j+2*e < n)
    (hp : rd s.M 62 = toWord (quotientAddr p n e j)) (i : Nat) (hi : i ≤ e) :
    let t := semXIR I (accumulate p n e i) s
    Inv t.M ∧ rdK t.M 65 = rdK s.M (quotientAddr p n e j) +
      ∑ k ∈ Finset.range i, rdK s.M (denAt p n k) * rdK s.M (quotientAddr p n e (j+e-k)) ∧
    ∀ z, 12 ≤ z → (z < 65 ∨ 68 < z) → rd t.M z = rd s.M z := by
  induction i with
  | zero =>
    obtain ⟨ha,he,hf⟩ := loadNum_sem I s hs hp (by unfold quotientAddr; omega)
    simp only [accumulate,Finset.range_zero,Finset.sum_empty,add_zero]
    exact ⟨ha,he,fun z hz h => hf z hz (by omega)⟩
  | succ i ih =>
    let u := semXIR I (accumulate p n e i) s
    obtain ⟨ha,he,hf⟩ := ih (by omega)
    obtain ⟨ht,hg,hk⟩ := productTerm_sem p n e i I u ha hl hb hj hi
      ((hf 62 (by decide) (by decide)).trans hp)
    dsimp only [accumulate,semXIR_seq]
    refine ⟨ht,hg.trans ?_,fun z hz h => (hk z hz h).trans (hf z hz h)⟩
    have keep (z : Nat) (hz : p ≤ z) : rdK u.M z = rdK s.M z := by
      unfold regs at hl; exact congrArg wK (hf z (by omega) (by omega))
    change rdK u.M 65 = _ at he
    rw [he,keep _ (by omega),keep _ (by omega),Finset.sum_range_succ,add_assoc]
    rfl

end Lvm6.Balanced.Decoder

namespace Lvm6.Balanced.Decoder
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters Polynomial
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

def divideLoop (p n d e : Nat) (body : XIR) : XIR :=
  .seq (divideSetup p n d e) (.loopK 64 63 (toWord (d+1)) body)

theorem divideLoop_static (p n d e : Nat) (body : XIR) {B C : Nat}
    (hd : d+1 < 2^64) (hw : WF body) (hl : NoLoopT body) (ho : hasOut body = false)
    (hz : sizeIR body ≤ B) (hc : ∀ t, cost body t ≤ C)
    (h64 : ¬ Writes body 64) (hf : ∀ z, 68 < z → ¬ Writes body z) :
    WF (divideLoop p n d e body) ∧ NoLoopT (divideLoop p n d e body) ∧
    hasOut (divideLoop p n d e body) = false ∧ sizeIR (divideLoop p n d e body) ≤ 1049+B ∧
    (∀ t, cost (divideLoop p n d e body) t ≤ 1046+(d+1)*(C+3)) ∧
    ∀ z, 68 < z → ¬ Writes (divideLoop p n d e body) z := by
  obtain ⟨aw,al,ao,az,ac,af⟩ := divideSetup_static p n d e
  refine ⟨⟨aw,?_⟩,⟨al,hl⟩,?_,?_,?_,?_⟩
  · simp [WF,hw,h64,cTmp,regs]
  · simp [divideLoop,hasOut,ao,ho]
  · simp [divideLoop,sizeIR,az]; omega
  · intro t
    have := Nat.mul_le_mul_left (d+1) (Nat.add_le_add_right (hc t) 3)
    simp [divideLoop,cost,ac,toNat_toWord hd]; omega
  · intro z hz'
    exact not_or.mpr ⟨af z (by omega),by simp [Writes,cTmp,hf z hz']; omega⟩

structure Dividing (M : Mem) (p n d e : Nat) (u : Solver.Row K) (Q : K[X])
    (done : Nat) (v : St) : Prop where
  inv : Inv v.M
  size : v.M.size = M.size
  inverse : rdK v.M 61 = (u.den.coeff e)⁻¹
  cursor : rd v.M 62 = toWord (quotientAddr p n e d + 2*done)
  «prefix» : QuotientPrefix v.M p n d e done Q
  frame : QuotientFrame M v.M p n d e done
  keep : ∀ z, 68 < z → z < regs → rd v.M z = rd M z

variable {M : Mem} {p n d e done : Nat} {u : Solver.Row K} {Q : K[X]} {v : St}

theorem Dividing.save (h : Dividing M p n d e u Q done v) (I : Array Word) (t : St)
    (hl : regs ≤ p) (hb : p+2*n < 2^64) (hz : p+2*n ≤ M.size)
    (hn : d+2*e < n) (hd : done < d+1) (ht : Inv t.M) (htSize : t.M.size = v.M.size)
    (hv : rdK t.M 65 = Q.coeff (d-done))
    (hf : ∀ z, z = 61 ∨ z = 62 ∨ 68 < z → rd t.M z = rd v.M z) :
    Dividing M p n d e u Q (done+1) (semXIR I saveQuotient t) := by
  let addr := quotientAddr p n e (d-done)
  have he : addr = quotientAddr p n e d + 2*done :=
    quotientAddr_step (by omega) (by omega)
  have hc : rd t.M 62 = toWord addr := by rw [hf 62 (by decide),h.cursor,he]
  have ha : regs ≤ addr := by unfold addr quotientAddr; omega
  have ha' : addr < p+2*n := by unfold addr quotientAddr; omega
  have size := htSize.trans h.size
  obtain ⟨hi,hq,hc',hg⟩ := saveQuotient_sem I t ht hc ha (by omega) (by omega)
  have heap (z : Nat) (hz' : regs ≤ z) (ne : z ≠ addr) :
      rd (semXIR I saveQuotient t).M z = rd v.M z := by
    unfold regs at hz'
    exact (hg z (by omega) (by omega) ne).trans (hf z (.inr (.inr (by omega))))
  refine ⟨hi,(size_sem I saveQuotient t).trans size,?_,?_,
    h.prefix.more hl (by omega) (by omega) (hq.trans hv) heap,h.frame.more (by omega) heap,?_⟩
  · have eq := (hg 61 (by decide) (by decide) (by unfold regs at ha; omega)).trans (hf 61 (by decide))
    exact (congrArg wK eq).trans h.inverse
  · rw [hc',he,show 2*(done+1) = 2*done+2 by omega,Nat.add_assoc]
  · intro z h1 h2
    exact (hg z (by omega) (by omega) (by omega)).trans
      ((hf z (.inr (.inr h1))).trans (h.keep z h1 h2))

theorem Dividing.dec (h : Dividing M p n d e u Q done v) (hl : regs ≤ p) :
    Dividing M p n d e u Q done (decS 64 v) := by
  refine ⟨inv_decS h.inv (by decide),(size_decS ..).trans h.size,?_,?_,?_,?_,?_⟩
  · exact (congrArg wK (rd_decS (by decide : 64 ≠ 61) v)).trans h.inverse
  · exact (rd_decS (by decide) v).trans h.cursor
  · intro j hj hk
    unfold regs at hl
    exact (congrArg wK (rd_decS (by omega) v)).trans (h.prefix j hj hk)
  · intro z hz he
    exact (rd_decS (by unfold regs at hz; omega) v).trans (h.frame z hz he)
  · intro z hz hz'
    exact (rd_decS (by omega) v).trans (h.keep z hz hz')

theorem divide_entry (M : Mem) (p n d e : Nat) (u : Solver.Row K) (Q : K[X])
    (t : St) (ht : Inv t.M) (hz : t.M.size = M.size)
    (hi : rdK t.M 61 = (u.den.coeff e)⁻¹)
    (hc : rd t.M 62 = toWord (p+2*(n-1-(d+e))))
    (hf : ∀ z, 63 < z → rd t.M z = rd M z) :
    Dividing M p n d e u Q 0 ⟨entryK 64 63 (toWord (d+1)) t.M,t.o⟩ := by
  refine ⟨inv_entryK ht (by decide),?_,?_,?_,fun _ _ hj => False.elim (by omega),?_,?_⟩
  · simp only [size_entryK,hz]
  · unfold Lvm.X.rdK
    rw [entryK_frame _ (by decide) (by decide)]
    exact hi
  · rw [entryK_frame _ (by decide) (by decide)]
    exact hc
  · intro z hz' _
    unfold regs at hz'
    rw [entryK_frame _ (by omega) (by unfold cTmp; omega)]
    exact hf z (by omega)
  · intro z hz' _
    rw [entryK_frame _ (by omega) (by unfold cTmp; omega)]
    exact hf z (by omega)

theorem divideLoop_sem (p n d e : Nat) (body : XIR) (I : Array Word) (s : St) (hs : Inv s.M)
    (hl : regs ≤ p) (hb : p+2*n < 2^64) (_hz : p+2*n ≤ s.M.size) (hn : d+2*e < n)
    {u : Solver.Row K} {Q : K[X]} (_stored : Stored s.M p n u) (_product : u.num = u.den * Q)
    (_nonzero : u.den ≠ 0) (degree : u.den.natDegree = e) (_degreeQ : Q.natDegree ≤ d)
    (lead : rdK s.M 60 = u.den.leadingCoeff)
    (step : ∀ (done : Nat) (v : St), done < d+1 → Dividing s.M p n d e u Q done v →
      Dividing s.M p n d e u Q (done+1) (semXIR I body v)) :
    let t := semXIR I (divideLoop p n d e body) s
    Inv t.M ∧ QuotientPrefix t.M p n d e (d+1) Q ∧ QuotientFrame s.M t.M p n d e (d+1) ∧
    (∀ z, 68 < z → z < regs → rd t.M z = rd s.M z) ∧
    rd t.M 62 = toWord (quotientAddr p n e d + 2*(d+1)) := by
  let t := semXIR I (divideSetup p n d e) s
  obtain ⟨ht,hi,hc,hk,hf⟩ := divideSetup_sem p n d e I s hs
  rw [lead,leadingCoeff,degree] at hi
  have h0 := divide_entry s.M p n d e u Q t ht (size_sem I (divideSetup p n d e) s) hi hc hf
  have hd : d+1 < 2^64 := by omega
  have h := loopK_run I (c := 64) (n := 63) body (Dividing s.M p n d e u Q)
    t ht (by decide) (by decide) (by decide) hk hd h0
    (fun j v hj hv => (step j v hj hv).dec hl)
  exact ⟨h.inv,h.prefix,h.frame,h.keep,h.cursor⟩

end Lvm6.Balanced.Decoder

namespace Lvm6.Balanced.Decoder
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters Polynomial
open RowFold (rounds)
open Samples (degree)
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000

theorem quotient_step (I : Array Word) {M : Mem} {p n d e : Nat} {u : Solver.Row K} {Q : K[X]}
    (hl : regs ≤ p) (hb : p+2*n < 2^64) (hz : p+2*n ≤ M.size) (hn : d+2*e < n)
    (stored : Stored M p n u) (product : u.num = u.den * Q) (nonzero : u.den ≠ 0)
    (degreeE : u.den.natDegree = e) (degreeQ : Q.natDegree ≤ d)
    (done : Nat) (v : St) (hd : done < d+1) (h : Dividing M p n d e u Q done v) :
    Dividing M p n d e u Q (done+1) (semXIR I (quotientBody p n e) v) := by
  let j := d-done
  have hj : j+done = d := by unfold j; omega
  have hp : rd v.M 62 = toWord (quotientAddr p n e j) := by
    rw [quotientAddr_step (by omega) (by omega)]; exact h.cursor
  let a := semXIR I (accumulate p n e e) v
  obtain ⟨ha,he,hf⟩ := accumulate_sem p n e j I v h.inv hl hb (by omega) hp e le_rfl
  obtain ⟨ht,hg,hk⟩ := scaleNum_sem I a ha
  have small : u.num.natDegree ≤ d+e := by
    rw [product]; exact natDegree_mul_le.trans (by omega)
  have terms : (∑ i ∈ Finset.range e, rdK v.M (denAt p n i) *
      rdK v.M (quotientAddr p n e (j+e-i))) =
      ∑ i ∈ Finset.range e, u.den.coeff i * Q.coeff (j+e-i) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    exact congrArg₂ (· * ·) (h.frame.read_den stored hl (i := i) (by omega))
      (h.frame.read_prior stored small degreeQ h.prefix hl hn hj hi')
  have num := h.frame.read_num stored hl (by omega) (j := j) (by omega) (.inr (by omega))
  have inv : rdK a.M 61 = (u.den.coeff e)⁻¹ :=
    (congrArg wK (hf 61 (by decide) (by decide))).trans h.inverse
  change rdK a.M 65 = _ at he
  rw [num,terms] at he
  rw [quotientBody,semXIR_seq,semXIR_seq]
  refine h.save I (semXIR I scaleNum a) hl hb hz hn hd ht ?_ (hg.trans ?_) ?_
  · unfold a; rw [size_sem,size_sem]
  · change _ = Q.coeff j
    rw [he,inv,quotient_coeff product nonzero degreeE j,CharTwo.sub_eq_add]
  · intro z hz'
    exact (hk z (by omega) (by omega)).trans (hf z (by omega) (by omega))

def divide (p n d e : Nat) := divideLoop p n d e (quotientBody p n e)

theorem divide_static (p n d e : Nat) (hd : d+1 < 2^64) :
    Limits (divide p n d e) (1076+28*e) (1046+(d+1)*(29+28*e)) := by
  obtain ⟨hw,hl,ho,hz,hc,hf⟩ := quotientBody_static p n e
  obtain ⟨aw,al,ao,az,ac,af⟩ := divideLoop_static p n d e _ hd hw hl ho hz.le
    (fun t => (hc t).le) (hf 64 (.inl rfl)) (fun z h => hf z (.inr h))
  refine ⟨aw,al,ao,az.trans (by omega),fun t => (ac t).trans ?_,fun z h => af z (by omega)⟩
  rw [show 26+28*e+3 = 29+28*e by omega]

def divisionBranch (l : Fin 3) (side : Bool) (e : Nat) : XIR :=
  divide (bank side) (capacity l) (degree l) e
def quotient (l : Fin 3) := chooseDen l (divisionBranch l)
def quotientSize (l : Fin 3) := 3+2*((rounds l+1)*(1076+28*rounds l+5))
def quotientSteps (l : Fin 3) := 3+(1046+(degree l+1)*(29+28*rounds l))+5*(rounds l+1)

theorem quotient_static (l : Fin 3) : Limits (quotient l) (quotientSize l) (quotientSteps l) := by
  apply chooseDen_static
  intro side e he
  have hd : degree l + 1 < 2^64 := by fin_cases l <;> decide
  obtain ⟨hw,hl,ho,hz,hc,hf⟩ := divide_static (bank side) (capacity l) (degree l) e hd
  exact ⟨hw,hl,ho,hz.trans (by omega),fun t => (hc t).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _),hf⟩

/-- The cursor is one stride past the constant coefficient. The values
themselves remain in descending order in the chosen numerator column. -/
def Result (l : Fin 3) (M : Mem) (Q : K[X]) : Prop :=
  ∃ base : Nat, regs ≤ base ∧ base+2*(degree l+1) < 2^33+2^26 ∧
    rd M 62 = toWord (base+2*(degree l+1)) ∧
    ∀ j ≤ degree l, rdK M (base+2*(degree l-j)) = Q.coeff j

theorem quotient_sem (l : Fin 3) (I : Array Word) (s : St) (hs : Inv s.M)
    (hz : XB.mem6B ≤ s.M.size) (r : Solver.Pair K) (h : Banks l s.M r) (hw : Weights s.M r)
    (bm : r.1.w < 2^64) (bn : r.2.w < 2^64) (Q : K[X])
    (hn : (Solver.pick r).den ≠ 0) (hd : (Solver.pick r).den.natDegree ≤ rounds l)
    (hq : Q.natDegree ≤ degree l) (prod : (Solver.pick r).num = (Solver.pick r).den * Q) :
    let t := semXIR I (quotient l) s
    Inv t.M ∧ Result l t.M Q ∧
    ∀ z, 194 < z → Outside (span l) z → rd t.M z = rd s.M z := by
  let u := Solver.pick r
  let e := u.den.natDegree
  obtain ⟨side,v,hi,lead,st,hf,eq⟩ := chooseDen_sem l I s hs r h hw bm bn hd hn (divisionBranch l)
  have size : v.M.size = s.M.size := by
    have := congrArg (fun t : St => t.M.size) eq
    simpa only [size_sem] using this.symm
  have bound : regs ≤ bank side ∧ bank side+2*capacity l < XB.mem6B := by
    fin_cases l <;> cases side <;> decide
  have hi64 : XB.mem6B < 2^64 := by decide
  have hl := bound.1
  have hb : bank side+2*capacity l < 2^64 := by omega
  have hz' : bank side+2*capacity l ≤ v.M.size := by omega
  have small : degree l+2*e < capacity l := by
    change e ≤ rounds l at hd
    rw [capacity,Samples.count_eq]; omega
  let p := bank side
  let n := capacity l
  let d := degree l
  obtain ⟨ht,pref,frame',keep,ptr⟩ := divideLoop_sem p n d e (quotientBody p n e) I v hi
    hl hb hz' small st prod hn rfl hq lead (quotient_step I hl hb hz' small st prod hn rfl hq)
  dsimp only
  rw [quotient,eq]
  refine ⟨ht,⟨quotientAddr p n e d,?_,?_,ptr,?_⟩,?_⟩
  · unfold quotientAddr p; omega
  · have limit : bank side+2*capacity l < 2^33+2^26 := by fin_cases l <;> cases side <;> decide
    unfold quotientAddr p n d; omega
  · intro j hj
    have addr : quotientAddr p n e d+2*(degree l-j) = p+2*(n-1-(j+e)) := by
      unfold quotientAddr p n d; omega
    rw [addr]; exact pref.read j hj
  · intro z hz'' ho
    refine Eq.trans ?_ (hf z hz'')
    by_cases hr : z < regs
    · exact keep z (by omega) hr
    · apply frame' z (by omega)
      intro j hj _
      unfold quotientAddr p n
      unfold Outside span at ho
      cases side <;> omega

end Lvm6.Balanced.Decoder

end ScopePackedDivision

section ScopePackedIntegration






namespace Packed674.Machine
open RecursionFast Lvm.Bip Lvm.X Lvm6 Lvm6.UnifiedPot Lvm6.Inner4Ary.Whir4Ext
open Lvm6.Balanced.DomainLog
open scoped NNReal

theorem quiet_short (L : Log) (q : ByteArray) (hs : q.size < 32) : Quiet L q := by
  intro a I hi
  obtain ⟨q',_,he,hge⟩ := isNode4_query_ge32 hi
  rw [List.getElem?_append_right le_rfl, Nat.sub_self] at he
  simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at he
  rw [← he.1] at hge
  exact Nat.not_le.mpr hs hge

theorem quiet_domain (L : Log) (l : Layer) (p : Nat) : Quiet L (l.domainQuery p) := by
  apply quiet_short
  rw [Layer.request_eq, length_request]
  decide

theorem header_size (l : Layer) (i : Nat) : (l.header i).size = 5 := by
  simp [Layer.header,ByteArray.size]

theorem quiet_leaf (L : Log) (l : Layer) (p : Nat) (row : ByteArray) (hs : row.size = 256) :
    Quiet L (row ++ l.header (l.leaf p)) := by
  intro _ _
  apply not_isNode4_of_qTag1
  rw [qTag,ByteArray.size_append,hs,header_size]
  decide

theorem quiet_pair (L : Log) (l : Layer) (i : Nat) (a b : Digest) :
    Quiet L (l.pair i a b) := by
  intro _ _
  apply not_isNode4_of_qTag1
  unfold qTag Layer.pair
  simp only [ByteArray.size_append,header_size]
  have sz (d : Digest) : (ByteArray.mk d.toArray).size = 32 := d.size_toArray
  rw [sz, sz]
  decide

theorem certificate_of_terminal (terminal : XIR) (ok : TerminalOk terminal)
    (size : sizeIR terminal ≤ 793000)
    (pot : Digest → Log → ℝ≥0) (law : ∀ vk, TerminalLaw (pot vk))
    (extract : ∀ vk, TerminalExtraction terminal (pot vk) vk) :
    CertificateR XB.declared6B (candidate terminal) :=
  certificate_of_ks terminal ok size fun vk => packed_ks terminal vk (law vk) (extract vk)
end Packed674.Machine

namespace Packed674.Wire
open RecursionFast Lvm Lvm6.Balanced.DomainLog

theorem scanned_opening {l : Layer} {root : Digest} {L : Log} {cs : Array (FE2 × FE2)}
    {poly : Array FE2} {start size : Nat} {ps : List Nat}
    {out : Array Sample} {cur last : Cursor} (stmt : Digest) (π : Proof)
    (hq : ∀ e ∈ L, e.1.size < 2^64) (ht : (extractorInput stmt π L).length ≤ 2^64)
    (hp : π.size < 2^64) (hd : (L.map Prod.fst).Nodup)
    (e : (openRows l root cs poly start ps [] #[] cur).runLog L = some (some (size,out),last)) :
    ∀ p ∈ ps, ∃ x row,
      point (Lvm6.Balanced.Wire.preOutput (scan l.idx) (extractorInput stmt π L)).M l.idx p = some x ∧
      l.Opened root L p row := by
  have ev := (openRows_valid e).2
  clear e
  generalize (#[] : Array Sample) = rows at ev
  induction ev with
  | done => simp
  | @step p ps c rows out x row c' hx _ ho _ ih =>
    intro j hj
    rcases List.mem_cons.mp hj with rfl | h
    · exact ⟨x,row,(Layer.extract_point stmt π L hq ht hp hd l _ ho.1).trans hx,ho⟩
    · exact ih j h

-- Both the point and the exact reconstructed row are determined by the
-- log when there are no competing truncated hashes along these paths.
theorem authenticated_lookup {l : Layer} {root : Digest} {L : Log} {cs : Array (FE2 × FE2)}
    {poly : Array FE2} {c t : Cursor} {size : Nat} {out : Array Sample}
    (stmt : Digest) (π : Proof)
    (hq : ∀ e ∈ L, e.1.size < 2^64) (ht : (extractorInput stmt π L).length ≤ 2^64)
    (hp : π.size < 2^64) (hd : (L.map Prod.fst).Nodup)
    (hc : ∀ j, 0 < j → j < 2*l.count → ¬ l.Clash L j)
    (h : Success L (authenticate l root cs poly) c (size,out) t) :
    ∃ state nonce ps digest,
      (l.draw state nonce).runLog L = some (some (ps,digest)) ∧ ps.length = l.draws ∧
      ∀ p ∈ ps, ∃ x,
        point (Lvm6.Balanced.Wire.preOutput (scan l.idx) (extractorInput stmt π L)).M l.idx p = some x ∧
        ∃! row, l.Opened root L p row := by
  obtain ⟨state,nonce,ps,digest,u,he,hl,hr,_⟩ := authenticate_valid h
  refine ⟨state,nonce,ps,digest,he,hl,?_⟩
  intro p hmem
  obtain ⟨x,row,hx,ho⟩ := scanned_opening stmt π hq ht hp hd hr p hmem
  refine ⟨x,hx,row,ho,?_⟩
  intro r h'
  exact Layer.opening_unique h' ho (fun j hj hle =>
    hc j hj (lt_of_le_of_lt hle (l.leaf_range p ho.1).2))
end Packed674.Wire

end ScopePackedIntegration

section ScopePackedCopy




namespace Packed674.Layer
open RecursionFast Lvm.X Lvm.Bip Lvm6.Balanced Multiproof.TruncatedMerkle
set_option maxRecDepth 4000

theorem row_le (a : ByteArray) (i : Nat) (hi : i+8 ≤ a.size) :
    little a i 8 = Wire.le a i 8 := by
  have step (j : Nat) (h : j < 8) :
      a[i+j]!.toNat * 256^j = ((a[i+j]?.getD 0).toNat <<< (8*j)) := by
    have hj : i+j < a.size := by omega
    rw [getElem!_pos a _ hj,getElem?_pos a _ hj,Option.getD_some,Nat.shiftLeft_eq,
      pow_mul,show (2 : Nat)^8 = 256 by decide]
  change little a i 8 = Wire.le a i 8
  rw [little_spec]
  simp only [littleRaw,Wire.le,Id.run,Std.Legacy.Range.forIn_eq_forIn_range',
    List.forIn_pure_yield_eq_foldl,pure_bind]
  change [0,1,2,3,4,5,6,7].foldl (fun x j => x + a[i+j]!.toNat * 256^j) 0 =
    [0,1,2,3,4,5,6,7].foldl (fun x j => x + ((a[i+j]?.getD 0).toNat <<< (8*j))) 0
  simp only [List.foldl_cons,List.foldl_nil,step 0 (by decide),step 1 (by decide),
    step 2 (by decide),step 3 (by decide),step 4 (by decide),step 5 (by decide),
    step 6 (by decide),step 7 (by decide)]

theorem payload_word (row hdr : ByteArray) (hs : row.size = 256) (j : Nat) (hj : j < 32) :
    (packBytes (row ++ hdr).data.toList).getD j 0 =
      (little row (8*j) 8).toUInt64.toBitVec := by
  have ht : (row ++ hdr).data.toList.take (8*32) = row.data.toList := by
    rw [ByteArray.data_append,Array.toList_append]
    have hlen : row.data.toList.length = 8*32 := by rw [Array.length_toList]; exact hs
    exact hlen ▸ List.take_left
  rw [← cr_pk_take8 _ hj,ht,cr_pk_getD',row_le _ _ (by omega),DomainLog.le8 _ _ (by omega)]
  rfl

-- The destination register is set by the row selector. Only copy
-- payload words, excluding the query's five-byte node suffix.
def copyRow : XIR :=
  .seq (.blk [.op .or crQe crQn crQn]) (crCopyG 0 32)

theorem copy_static (t : Nat) :
    WF copyRow ∧ NoLoopT copyRow ∧ hasOut copyRow = false ∧
    sizeIR copyRow ≤ 80 ∧ cost copyRow t ≤ 1024 := by
  simp +decide [copyRow,crCopyG,crZeroG,crZeroBody,crCopyBody,WF,NoLoopT,Writes,cost,blkSteps]

theorem copy_sem {c : Digest} {π : Proof} {L : Log} (r : Reader c π L)
    (s : St) (hm : Inv s.M) (dst : Nat) (ha : regs ≤ dst)
    (ha' : dst + 34 < 2^64) (hsz : dst + 32 ≤ s.M.size)
    (hw : rd s.M crWA = toWord dst) (k : Nat) (hk : k < L.length)
    (hx : rd s.M crX = toWord (posE4 r.start L k))
    (hn : rd s.M crQn = toWord L[k].1.size)
    (row hdr : ByteArray) (he : L[k].1 = row ++ hdr) (hs : row.size = 256) :
    let t := semXIR (crTape c π L) copyRow s
    Inv t.M ∧ rd t.M crWA = toWord (dst+32) ∧
      (∀ j < 32, rd t.M (dst+j) = (little row (8*j) 8).toUInt64.toBitVec) ∧
      (∀ y, regs ≤ y → (y < dst ∨ dst+32 ≤ y) → rd t.M y = rd s.M y) := by
  let I := crTape c π L
  let a := XIR.blk [.op .or crQe crQn crQn]
  have wf : WF a := by simp +decide [a,WF]
  have fr (x : Nat) (hne : x ≠ crQe) : rd (semXIR I a s).M x = rd s.M x := by
    simp [a,semXIR,runPrims,Prim.run,rd_set_ne,Ne.symm hne]
  have hq : rd (semXIR I a s).M crQe = toWord L[k].1.size := by
    have := hm.1
    simp only [a,semXIR,runPrims,List.foldl,Prim.run,rd_set_self
      (show crQe < s.M.size by unfold crQe regs at *; omega),hn,or_self_eval]
  obtain ⟨words,other,inv,next,_⟩ := crCopyG_sem I (semXIR I a s) (inv_sem I wf hm)
    (z := 0) (occ := 32) (a := dst) (r.dom.hq _ (List.getElem_mem hk)) (by decide)
    ha ha' (by rw [size_sem]; exact hsz) ((fr crX (by decide)).trans hx) hq
    ((fr crWA (by decide)).trans hw)
  dsimp only [copyRow,semXIR_seq]
  refine ⟨inv,next,?_,?_⟩
  · intro j hj
    have h := words j hj
    simp only [crCpRowG,Nat.not_lt_zero,ite_false,Nat.sub_zero] at h
    rw [cr_cpW_entry r.dom hk,crLeafW,Option.getD_some,xQb,he,payload_word row hdr hs j hj] at h
    exact h
  · intro y hy ho
    exact (other y hy ho).trans (fr y (by unfold regs at hy; unfold crQe; omega))
end Packed674.Layer

end ScopePackedCopy

section ScopePackedLane


namespace Lvm6.Balanced.Decoder
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X LeanVM.Parameters Polynomial
open Samples (degree sample width)
open Rows (quota)
open RowFold (rounds)
open Finset

def lane (l : Fin 3) (k : Nat) : XIR := .seq (solveRows l k) (quotient l)

-- The coordinate buffer contains distinct points. This theorem handles
-- arbitrary errors at up to four of the selected points in one limb.
theorem lane_sem (l : Fin 3) (k : Nat) (hk : k < width l)
    (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    {m : Nat} (dom : Fin m ↪ K) (hm : m = quota l)
    (hx : ∀ i : Fin m, dom i = rdK s.M (Rows.coords + i.val))
    (Q : K[X]) (hd : Q.natDegree ≤ degree l)
    (miss : (univ.filter fun i => Q.eval (dom i) ≠ sample l s.M k i.val).card ≤ 4) :
    let t := semXIR I (lane l k) s
    Inv t.M ∧ Result l t.M Q ∧
    ∀ z, 196 < z → Outside (span l) z → rd t.M z = rd s.M z := by
  let a := semXIR I (solveRows l k) s
  let q := fun i : Fin m => sample l s.M k i.val
  let xs := List.finRange m
  let r := Solver.run dom q (degree l) xs
  obtain ⟨ha,hb,hw,hf⟩ := solve_sem I s hs hz dom hm hx k hk
  have hc : xs.length = degree l + 2 * rounds l + 1 := by
    rw [show xs = List.finRange m from rfl,List.length_finRange,hm,Samples.count_eq]
  have fit := Solver.solves dom q xs (List.nodup_finRange _) hc
  have many : degree l + 2 * rounds l < xs.toFinset.card := by
    rw [List.toFinset_card_of_nodup (List.nodup_finRange _),hc]
    omega
  have prod := exact_product fit hd many (le_trans (card_le_card
    (Finset.filter_subset_filter _ (Finset.subset_univ _))) miss)
  have bounds := after_bounds l dom q m hm.le
  dsimp only [afterRows] at bounds
  rw [List.take_of_length_le (by rw [List.length_finRange])] at bounds
  have size : XB.mem6B ≤ a.M.size := by unfold a; rw [size_sem]; exact hz
  obtain ⟨hi,he,hg⟩ := quotient_sem l I a ha size r hb hw bounds.1 bounds.2.1
    Q fit.nz fit.deg hd prod
  rw [lane,semXIR_seq]
  exact ⟨hi,he,fun z hl ho => (hg z (by omega) ho).trans (hf z hl ho)⟩

theorem lane_static (l : Fin 3) (k : Nat) :
    WF (lane l k) ∧ NoLoopT (lane l k) ∧ hasOut (lane l k) = false ∧
    sizeIR (lane l k) ≤ 788 + quotientSize l + 1 ∧
    ∀ t, cost (lane l k) t ≤ levelSteps l + quotientSteps l + 1 := by
  obtain ⟨hw,hl,ho,hz,hc,_⟩ := solve_static l k
  obtain ⟨aw,al,ao,az,ac,_⟩ := quotient_static l
  exact ⟨⟨hw,aw⟩,⟨hl,al⟩,by simp [lane,hasOut,ho,ao],
    by rw [lane,sizeIR]; exact Nat.succ_le_succ (Nat.add_le_add hz az),
    fun t => by rw [lane,cost]; exact Nat.succ_le_succ (Nat.add_le_add (hc t) (ac t))⟩
end Lvm6.Balanced.Decoder

end ScopePackedLane

section ScopePackedChain



open private Lvm6.UnifiedPot.isNode4_parent_of_ne_seed from Lvm6UnifiedPot
open private Lvm6.UnifiedPot.idx_eq_of_snd_nodup from Lvm6UnifiedPot
open private Lvm6.UnifiedPot.digestBytes_eq_toQ from Lvm6UnifiedPot
open private Lvm6.UnifiedPot.toQ_append_inj from Lvm6UnifiedPot

namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm6 Lvm6.V Lvm6.UnifiedPot
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Whir4Ext

-- Suffixes may be empty (expansion), nonces, or absorbed messages.
-- No restriction on their length is needed for disjointness.
inductive Chain (L : Log) : ByteArray → Prop
  | start {i : Nat} {a : Digest} {hdr : ByteArray}
      (hq : L[i]? = some (q0Q,a)) (hv : hdr.data.getD 7 0 = 3) :
      Chain L (digestBytes a ++ hdr)
  | next {i : Nat} {q : ByteArray} {a : Digest}
      (prev : Chain L q) (hq : L[i]? = some (q,a)) (suffix : ByteArray) :
      Chain L (digestBytes a ++ suffix)

theorem Chain.size {L : Log} {q : ByteArray} (h : Chain L q) : 32 ≤ q.size := by
  have sz (d : Digest) : (digestBytes d).size = 32 := d.size_toArray
  cases h <;> rw [ByteArray.size_append,sz] <;> omega

theorem Chain.separate {L : Log} (hfb : ¬ FullBad L) {q : ByteArray} (hc : Chain L q)
    {tail : Log} {j : Nat} (hle : j ≤ L.length) {a : Digest}
    (hj : (L ++ tail)[j]? = some (q,a)) {I : NI4} (hi : IsNode4 (L ++ tail) j I) : False := by
  induction hc generalizing j a I with
  | start hq hv =>
    rcases Lvm6.UnifiedPot.isNode4_parent_of_ne_seed hi with
      ⟨_,_,_,_,_,_,_,_,h,hv4⟩ | ⟨_,hlt,_,_,_,_,_,hn,hp,h⟩
    · rw [hj,Option.some.injEq,Prod.mk.injEq] at h
      have e := h.1
      rw [Lvm6.UnifiedPot.digestBytes_eq_toQ,Lvm6.UnifiedPot.digestBytes_eq_toQ] at e
      have hh := (Lvm6.UnifiedPot.toQ_append_inj e).2
      rw [Array.toList_inj.mp hh,hv4.1] at hv
      contradiction
    · rw [hj,Option.some.injEq,Prod.mk.injEq] at h
      have e := h.1
      rw [Lvm6.UnifiedPot.digestBytes_eq_toQ,Lvm6.UnifiedPot.digestBytes_eq_toQ] at e
      obtain ⟨rfl,_⟩ := Lvm6.UnifiedPot.toQ_append_inj e
      have hp0 := hp
      rw [List.getElem?_append_left (lt_of_lt_of_le hlt hle)] at hp0
      obtain ⟨_,rfl⟩ := Lvm6.UnifiedPot.idx_eq_of_snd_nodup hfb hq hp0
      obtain ⟨_,_,he,hs⟩ := isNode4_query_ge32 hn
      rw [hp,Option.some.injEq,Prod.mk.injEq] at he
      rw [← he.1] at hs
      exact absurd hs (by decide)
  | next prev hq suf ih =>
    rcases Lvm6.UnifiedPot.isNode4_parent_of_ne_seed hi with
      ⟨_,hlt,_,_,_,_,_,hp,h,_⟩ | ⟨_,hlt,_,_,_,_,_,hn,hp,h⟩
    · rw [hj,Option.some.injEq,Prod.mk.injEq] at h
      have e := h.1
      rw [Lvm6.UnifiedPot.digestBytes_eq_toQ,Lvm6.UnifiedPot.digestBytes_eq_toQ] at e
      obtain ⟨rfl,_⟩ := Lvm6.UnifiedPot.toQ_append_inj e
      rw [List.getElem?_append_left (lt_of_lt_of_le hlt hle)] at hp
      have hs := prev.size
      rw [(Lvm6.UnifiedPot.idx_eq_of_snd_nodup hfb hq hp).2] at hs
      exact absurd hs (by decide)
    · rw [hj,Option.some.injEq,Prod.mk.injEq] at h
      have e := h.1
      rw [Lvm6.UnifiedPot.digestBytes_eq_toQ,Lvm6.UnifiedPot.digestBytes_eq_toQ] at e
      obtain ⟨rfl,_⟩ := Lvm6.UnifiedPot.toQ_append_inj e
      have lt := lt_of_lt_of_le hlt hle
      rw [List.getElem?_append_left lt] at hp
      obtain ⟨rfl,_⟩ := Lvm6.UnifiedPot.idx_eq_of_snd_nodup hfb hq hp
      exact ih lt.le ((List.getElem?_append_left lt).trans hq) hn

theorem quiet_chain {L : Log} (hfb : ¬ FullBad L) {q : ByteArray} (hc : Chain L q) :
    Quiet L q := by
  intro a I hi
  exact hc.separate hfb le_rfl (a := a) (by simp) hi

theorem chain_start {L : Log} {i : Nat} {a : Digest} {hdr : ByteArray}
    (hq : L[i]? = some (q0Q,a)) (hs : 8 ≤ hdr.size)
    {leafS : Digest → Nat → Digest} {nodeS : Digest → Digest → Digest}
    {n : Nat} {vk c : Digest}
    (hv : hdrOkWithM Cert.magicB leafS nodeS n vk c hdr = true) :
    Chain L (digestBytes a ++ hdr) := by
  apply Chain.start hq
  by_contra he
  have bad := hdrOkWithM_ver Cert.magicB leafS nodeS n vk c hdr hdr.size hs le_rfl he
  simp [hv] at bad

end Packed674.Machine

namespace Packed674.Wire
open RecursionFast Lvm Packed674.Machine
local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind

def Anchored (L : Log) (a : Digest) : Prop :=
  ∃ q, Chain L q ∧ (q,a) ∈ L

theorem Anchored.extend {L : Log} {a : Digest} (h : Anchored L a) (b : ByteArray) :
    Chain L (digestBytes a ++ b) := by
  obtain ⟨q,hq,hm⟩ := h
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hm
  exact Chain.next hq hi b

theorem advance_chain {L : Log} {c t : Cursor} {d : Digest} (hc : Anchored L c.st)
    (h : Success L advance c d t) :
    Anchored L t.st ∧ t.st = d ∧ t.pending = .empty := by
  unfold advance at h
  obtain ⟨x,u,hget,h⟩ := success_bind h
  change some (some c,c) = some (some x,u) at hget
  cases hget
  obtain ⟨y,v,hask,h⟩ := success_bind h
  obtain ⟨he,rfl⟩ := success_oracle hask
  obtain ⟨a,ha,hr⟩ := Layer.query_inv he
  change some a = some y at hr
  have hy := Option.some.inj hr
  subst y
  obtain ⟨_,w,hset,h⟩ := success_bind h
  change some (some PUnit.unit,{c with st := a, pending := .empty}) = some (some _,w) at hset
  cases hset
  change some (some a,_) = some (some d,t) at h
  cases h
  exact ⟨⟨_,hc.extend _,ha⟩,rfl,rfl⟩

theorem expand_chain {L : Log} (l : Layer) (n : Nat) (a : Digest) (ps : List Nat)
    {out : List Nat} {d : Digest} (ha : Anchored L a)
    (h : (l.expand n a ps).runLog L = some (out,d)) : Anchored L d := by
  induction n generalizing a ps with
  | zero =>
    simp [Layer.expand,OProg.runLog] at h
    exact h.2 ▸ ha
  | succ n ih =>
    rw [Layer.expand] at h
    obtain ⟨b,hb,hr⟩ := Layer.query_inv h
    have hc := ha.extend .empty
    rw [ByteArray.append_empty] at hc
    exact ih b _ ⟨_,hc,hb⟩ hr

theorem draw_chain {L : Log} {l : Layer} {a d : Digest} {nonce : ByteArray} {ps : List Nat}
    (ha : Anchored L a) (h : (l.draw a nonce).runLog L = some (some (ps,d))) :
    Anchored L d := by
  unfold Layer.draw at h
  split at h
  · obtain ⟨b,hb,hr⟩ := Layer.query_inv h
    dsimp only at hr
    split at hr
    · obtain ⟨r,he,hr⟩ := bind_inv hr
      change some (some r) = some (some (ps,d)) at hr
      cases hr
      exact expand_chain l _ _ _ ⟨_,ha.extend nonce,hb⟩ he
    · cases hr
  · cases h
end Packed674.Wire

end ScopePackedChain

section ScopePackedChild


namespace Packed674.Layer
open RecursionFast Lvm.X Lvm.Bip Multiproof.TruncatedMerkle
set_option maxRecDepth 4000

-- Pair queries already contain the masked digests. The heap index
-- determines which of the two consecutive 32-byte windows is needed.
def half (bit : Nat) : XIR :=
  .seq (.blk [.const crHc (toWord (bit+1))]) (.seq (.blk crChildPs) crLd4)

theorem half_static (bit t : Nat) :
    WF (half bit) ∧ LoK (half bit) ∧ NoLoopT (half bit) ∧ hasOut (half bit) = false ∧
    sizeIR (half bit) ≤ 40 ∧ cost (half bit) t ≤ 40 ∧
    ∀ x ∈ [crP,crOk,crSep,crWA], ¬ Writes (half bit) x := by
  refine ⟨⟨by simp +decide [WF,Prim.dst,crHc],cr_wf_child,cr_wf_ld4⟩,?_,?_,?_,?_,?_,?_⟩
  · simp +decide [half,LoK,crChildPs,crLd4,Prim.dst,regs]
  · simp [half,NoLoopT,crLd4]
  · simp [half,hasOut,crLd4]
  · simp +decide [half,crChildPs,crLd4,sizeIR,blkSteps]
  · simp +decide [half,crChildPs,crLd4,cost,blkSteps]
  · simp +decide [half,crChildPs,crLd4,Writes,Prim.dst]

theorem halves (x y : Digest) (b : ByteArray) (i : Nat) :
    let q := ByteArray.mk x.toArray ++ ByteArray.mk y.toArray ++ b
    lanes (if i = 0 then xWin q 0 else xWin q 32) = lanes (if i = 0 then x else y) := by
  let q := ByteArray.mk x.toArray ++ ByteArray.mk y.toArray ++ b
  have he : xQb q = x.toList ++ (y.toList ++ b.data.toList) := by
    simp [q,xQb,ByteArray.data_append,Vector.toList]
  have hx : (xWin q 0).toList = x.toList := by
    rw [xWin,he,List.drop_zero,cr_xDg_toList (by simp)]
    simp
  have hy : (xWin q 32).toList = y.toList := by
    rw [xWin,he,show (x.toList ++ (y.toList ++ b.data.toList)).drop 32 =
        y.toList ++ b.data.toList by simp,
      cr_xDg_toList (by simp)]
    simp
  change lanes (if i = 0 then xWin q 0 else xWin q 32) = _
  unfold lanes
  split <;> simp only [hx,hy]

variable {c : Digest} {π : Proof} {L : Log}

theorem Ready.half_frame {r : Reader c π L} {pos : Nat} {s : St} (h : Ready r pos s)
    (I : Array Word) (bit : Nat) : Ready r pos (semXIR I (half bit) s) := by
  obtain ⟨wf,lo,_,_,_,_,nw⟩ := half_static bit 0
  have high := hframeK I _ s lo
  have low (x : Nat) (hx : x ∈ [crP,crOk,crSep,crWA]) :=
    frame I _ s wf h.inv x ((by decide : ∀ i ∈ [crP,crOk,crSep,crWA], i < regs) x hx) (nw x hx)
  exact ⟨inv_sem I wf h.inv,(high _ r.hs).trans h.ptr,(low crSep (by simp)).trans h.sep,
    fun j hj => (high _ (r.hb.trans (Nat.le_add_right _ _))).trans (h.ix j hj),
    (low crP (by simp)).trans h.position,(low crOk (by simp)).trans h.ok⟩

theorem half_sem (r : Reader c π L) (s : St) (pos bit k : Nat) (h : Ready r pos s)
    (hp : pos < 2^64) (hb : bit + 1 < 64) (hk : k < L.length)
    (hx : rd s.M crX = toWord (posE4 r.start L k))
    (x y : Digest) (b : ByteArray)
    (he : L[k].1 = ByteArray.mk x.toArray ++ ByteArray.mk y.toArray ++ b) :
    target (semXIR (crTape c π L) (half bit) s) =
      lanes (if pos / 2^bit % 2 = 0 then x else y) := by
  let I := crTape c π L
  let a := XIR.blk [.const crHc (toWord (bit+1))]
  let u := semXIR I a s
  have hm := inv_sem I (show WF a by simp +decide [a,WF,Prim.dst,crHc]) h.inv
  have rf (z : Nat) (hn : z ≠ crHc) : rd u.M z = rd s.M z := by
    simp [u,a,semXIR,runPrims,Prim.run,rd_set_ne,Ne.symm hn]
  have hc : rd u.M crHc = toWord (bit+1) := by
    have := h.inv.1
    simp only [u,a,semXIR,runPrims,List.foldl,Prim.run,rd_set_self
      (show crHc < s.M.size by unfold crHc regs at *; omega)]
  have addr := cr_child_sem I u hm hp hb ((rf crX (by decide)).trans hx)
    ((rf crP (by decide)).trans h.position) hc
  have hs : 64 ≤ L[k].1.size := by
    rw [he,ByteArray.size_append,ByteArray.size_append]
    change 64 ≤ x.toArray.size + y.toArray.size + b.size
    rw [x.size_toArray,y.size_toArray]; omega
  have ht := r.dom.posE_lt hk
  unfold half target
  rw [semXIR_seq,semXIR_seq,cr_ld4_sem I _ (inv_sem I cr_wf_child hm) (by omega) addr,
    cr_child_words_ge64 r.dom hk hs (by omega),he]
  exact halves x y b _
end Packed674.Layer

end ScopePackedChild

section ScopePackedColumns

namespace Lvm6.Balanced.Decoder
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 10000

/-- The outer component loop supplies the column in register 197. -/
def beginDynamic (l : Fin 3) : XIR := .blk [
  .const 190 (toWord Rows.coords),.const 191 (toWord Samples.base),
  .op .add 191 191 197,.const 195 (toWord (Rows.quota l))]

def solveDynamic (l : Fin 3) : XIR :=
  .seq (seedBanks l) (.seq (beginDynamic l)
    (.loopK 196 195 (toWord (Rows.quota l)) (transition l)))

theorem beginDynamic_eq (l : Fin 3) (I : Array Word) (s : St) (hs : Inv s.M)
    {k : Nat} (hk : rd s.M 197 = toWord k) :
    semXIR I (beginDynamic l) s = semXIR I (beginSamples l k) s := by
  have he : rd (semXIR I (beginDynamic l) s).M = rd (semXIR I (beginSamples l k) s).M := by
    rw [beginDynamic,beginSamples,kc_blk_rd (by simp [Prim.dst]) I s hs.1,
      kc_blk_rd (by simp [Prim.dst]) I s hs.1]
    funext j
    simp [kcEval,kcStep,upd,hk,add_toWord]
    split_ifs <;> rfl
  have hm : (semXIR I (beginDynamic l) s).M = (semXIR I (beginSamples l k) s).M := by
    apply Array.ext (by rw [size_sem,size_sem])
    intro j h1 h2
    simpa only [Lvm.X.rd,Array.getD_eq_getD_getElem?,getElem?_pos,h1,h2,
      Option.getD_some] using congrFun he j
  exact congrArg (fun M => (⟨M,s.o⟩ : St)) hm

theorem solveDynamic_eq (l : Fin 3) (I : Array Word) (s : St) (hs : Inv s.M)
    {k : Nat} (hk : rd s.M 197 = toWord k) :
    semXIR I (solveDynamic l) s = semXIR I (solveRows l k) s := by
  obtain ⟨hw,_,_,_,_,hf⟩ := seed_static l
  have ht := inv_sem I hw hs
  have he := (frame I _ s hw hs 197 (by decide) (hf 197 (by decide))).trans hk
  simp only [solveDynamic,solveRows,interpolate,semXIR_seq,beginDynamic_eq l I _ ht he]

theorem solveDynamic_static (l : Fin 3) :
    WF (solveDynamic l) ∧ NoLoopT (solveDynamic l) ∧ hasOut (solveDynamic l) = false ∧
    sizeIR (solveDynamic l) ≤ 790 ∧ (∀ t, cost (solveDynamic l) t ≤ levelSteps l+2) ∧
    ∀ z, 196 < z → ¬ Writes (solveDynamic l) z := by
  obtain ⟨hw,hl,ho,hz,hc,hf⟩ := seed_static l
  obtain ⟨aw,al,ao,az,ac,af⟩ := transition_static l
  have hb : Rows.quota l < 2^64 := by have := Rows.quota_bound l; omega
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp [solveDynamic,beginDynamic,WF,Prim.dst,hw,aw,af 196 (by decide),cTmp,regs]
  · simp [solveDynamic,beginDynamic,NoLoopT,hl,al]
  · simp [solveDynamic,beginDynamic,hasOut,ho,ao]
  · simp [solveDynamic,beginDynamic,sizeIR,blkSteps,hz]; omega
  · intro t
    have := Nat.mul_le_mul_left (Rows.quota l)
      (show cost (transition l) t+3 ≤ 112+244*capacity l by have := ac t; omega)
    simp [solveDynamic,beginDynamic,cost,blkSteps,toNat_toWord hb,hc,levelSteps]; omega
  · intro z hz'
    simp [solveDynamic,beginDynamic,Writes,Prim.dst,hf z (by omega),af z (by omega),cTmp]; omega

end Lvm6.Balanced.Decoder

namespace Lvm6.Balanced.Decoder
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 10000

/-- Move backwards by one interleaved numerator and denominator pair. -/
def retreat : XIR := .blk [.op .sub 62 62 cOne,.op .sub 62 62 cOne]
def copyCell : XIR :=
  .seq retreat (.seq (.load 65 62) (.seq (.store 198 65) (Samples.inc 198)))

theorem copyCell_static :
    WF copyCell ∧ NoLoopT copyCell ∧ hasOut copyCell = false ∧
    sizeIR copyCell = 13 ∧ (∀ t, cost copyCell t = 12) ∧
    ∀ z, z = 197 ∨ (65 < z ∧ z ≠ 198) → ¬ Writes copyCell z := by
  simp [copyCell,retreat,Samples.inc,WF,NoLoopT,hasOut,sizeIR,cost,blkSteps,Prim.dst,Writes,cTmp]
  intro z hz; omega

theorem retreat_sem (I : Array Word) (s : St) (hs : Inv s.M) {p : Nat}
    (hp : rd s.M 62 = toWord (p+2)) (hb : p+2 < 2^64) :
    let t := semXIR I retreat s
    Inv t.M ∧ rd t.M 62 = toWord p ∧ ∀ z, z ≠ 62 → rd t.M z = rd s.M z := by
  have hone : rd s.M cOne = 1 := hs.2 0 (by decide)
  have he : XOp.sub.eval (toWord (p+2)) (1#64) = toWord (p+1) := toWord_sub_one (p+1) hb
  have hf : XOp.sub.eval (toWord (p+1)) (1#64) = toWord p := toWord_sub_one p (by omega)
  refine ⟨inv_sem I (by simp [retreat,WF,Prim.dst]) hs,?_⟩
  rw [retreat,kc_blk_rd (by simp [Prim.dst]) I s hs.1]
  constructor
  · simp [kcEval,kcStep,upd,hp,hone,show cOne ≠ 62 by decide,he,hf]
  · intro z hz; simp [kcEval,kcStep,upd,hz]

theorem copyCell_sem (I : Array Word) (s : St) (hs : Inv s.M) {p q : Nat}
    (hp : rd s.M 62 = toWord (p+2)) (hq : rd s.M 198 = toWord q)
    (hl : regs ≤ p) (hm : p+2 < q) (hb : q < 2^64) (hz : q < s.M.size) :
    let t := semXIR I copyCell s
    Inv t.M ∧ rd t.M 62 = toWord p ∧ rd t.M 198 = toWord (q+1) ∧
    rdK t.M q = rdK s.M p ∧
    ∀ z, 65 < z → z ≠ 198 → z ≠ q → rd t.M z = rd s.M z := by
  let a := semXIR I retreat s
  let b := semXIR I (.load 65 62) a
  let c := semXIR I (.store 198 65) b
  obtain ⟨ia,ea,fa⟩ := retreat_sem I s hs hp (by omega)
  obtain ⟨eb,fb,ib⟩ := load_sem I a ia (d := 65) (by decide) (by decide) ea (by omega)
  have size : q < b.M.size := by unfold b a; rw [size_sem,size_sem]; exact hz
  have ptr : rd b.M 198 = toWord q :=
    (fb 198 (by decide)).trans ((fa 198 (by decide)).trans hq)
  obtain ⟨ec,fc,ic⟩ := store_sem I b ib (v := 65) (by decide) (by decide) ptr (by omega) hb size
  unfold regs at hl
  have ptr' : rd c.M 198 = toWord q := (fc 198 (by omega) (by decide)).trans ptr
  obtain ⟨it,et,ft⟩ := Samples.inc_sem I c ic (by decide) (by decide) ptr'
  dsimp only [copyCell,semXIR_seq]
  refine ⟨it,?_,et,?_,?_⟩
  · exact (ft 62 (by decide)).trans ((fc 62 (by omega) (by decide)).trans
      ((fb 62 (by decide)).trans ea))
  · exact congrArg wK ((ft q (by omega)).trans (ec.trans (eb.trans (fa p (by omega)))))
  · intro z h1 h2 h3
    exact (ft z h2).trans ((fc z h3 (by unfold cTmp; omega)).trans
      ((fb z (by omega)).trans (fa z (by omega))))

end Lvm6.Balanced.Decoder

namespace Lvm6.Balanced.Decoder
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters Polynomial
open Samples (degree)
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

/-- After division, register 62 points just past the quotient. Reading
the numerator slots backwards yields coefficients in ascending order. -/
def startCopy (l : Fin 3) : XIR := .blk [.const 199 (toWord (degree l+1))]

structure Copying (l : Fin 3) (M : Mem) (base q : Nat) (Q : K[X]) (j : Nat) (s : St) : Prop where
  inv : Inv s.M
  size : s.M.size = M.size
  src : rd s.M 62 = toWord (base+2*(degree l+1-j))
  dst : rd s.M 198 = toWord (q+j)
  output : ∀ i < j, rdK s.M (q+i) = Q.coeff i
  keep : ∀ z, 65 < z → z ≠ 198 → z ≠ 199 → z ≠ 200 →
    (z < q ∨ q+j ≤ z) → rd s.M z = rd M z

theorem copy_start (l : Fin 3) (I : Array Word) (s : St) (hs : Inv s.M)
    {base q : Nat} (Q : K[X]) (hp : rd s.M 62 = toWord (base+2*(degree l+1)))
    (hq : rd s.M 198 = toWord q) :
    let t := semXIR I (startCopy l) s
    Inv t.M ∧ rd t.M 199 = toWord (degree l+1) ∧
    Copying l s.M base q Q 0 ⟨entryK 200 199 (toWord (degree l+1)) t.M,t.o⟩ := by
  let t := semXIR I (startCopy l) s
  have ht : Inv t.M := inv_sem I (by simp [startCopy,WF,Prim.dst]) hs
  have he : rd t.M 199 = toWord (degree l+1) ∧ ∀ z, z ≠ 199 → rd t.M z = rd s.M z := by
    unfold t startCopy
    rw [kc_blk_rd (by simp [Prim.dst]) I s hs.1]
    simp [kcEval,kcStep,upd]
    intro z hz; simp [hz]
  refine ⟨ht,he.1,inv_entryK ht (by decide),?_,?_,?_,fun _ hi => False.elim (by omega),?_⟩
  · simp only [size_entryK,size_sem]
  · rw [entryK_frame _ (by decide) (by decide)]
    exact (he.2 62 (by decide)).trans hp
  · rw [entryK_frame _ (by decide) (by decide)]
    exact (he.2 198 (by decide)).trans hq
  · intro z hz _ h1 h2 _
    rw [entryK_frame _ (by omega) (by unfold cTmp; omega)]
    exact he.2 z h1

def copyResult (l : Fin 3) : XIR :=
  .seq (startCopy l) (.loopK 200 199 (toWord (degree l+1)) copyCell)

theorem copyResult_static (l : Fin 3) :
    WF (copyResult l) ∧ NoLoopT (copyResult l) ∧ hasOut (copyResult l) = false ∧
    sizeIR (copyResult l) = 26 ∧ (∀ t, cost (copyResult l) t = 10+15*(degree l+1)) ∧
    ∀ z, z = 197 ∨ 200 < z → ¬ Writes (copyResult l) z := by
  obtain ⟨hw,hl,ho,hz,hc,hf⟩ := copyCell_static
  have hb : degree l + 1 < 2^64 := by fin_cases l <;> decide
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp [copyResult,startCopy,WF,Prim.dst,hw,hf 200 (by decide),cTmp,regs]
  · simp [copyResult,startCopy,NoLoopT,hl]
  · simp [copyResult,startCopy,hasOut,ho]
  · simp [copyResult,startCopy,sizeIR,blkSteps,hz]
  · intro t; simp [copyResult,startCopy,cost,blkSteps,hc,toNat_toWord hb]; omega
  · intro z hz'
    simp [copyResult,startCopy,Writes,Prim.dst,cTmp,hf z (by omega)]; omega

theorem copy_step (l : Fin 3) (I : Array Word) (M : Mem) {base q : Nat} {Q : K[X]}
    (ha : regs ≤ base) (ha' : base+2*(degree l+1) < 2^33+2^26)
    (read : ∀ j ≤ degree l, rdK M (base+2*(degree l-j)) = Q.coeff j)
    (hl : 2^33+2^26 ≤ q) (hb : q+degree l+1 < 2^64) (hz : q+degree l+1 ≤ M.size)
    (j : Nat) (s : St) (hj : j < degree l+1) (h : Copying l M base q Q j s) :
    Copying l M base q Q (j+1) (decS 200 (semXIR I copyCell s)) := by
  let p := base+2*(degree l-j)
  have he : rd s.M 62 = toWord (p+2) := by
    rw [h.src,show base+2*(degree l+1-j) = p+2 by unfold p; omega]
  have hp : regs ≤ p := by unfold p; omega
  have hm : p+2 < q+j := by unfold p; omega
  have size := h.size
  obtain ⟨hi,hs,hd,hq,hf⟩ := copyCell_sem I s h.inv he h.dst hp hm (by omega) (by omega)
  unfold regs at hp
  have old : rdK s.M p = Q.coeff j :=
    (congrArg wK (h.keep p (by omega) (by omega) (by omega) (by omega)
      (.inl (by unfold p; omega)))).trans (read j (by omega))
  refine ⟨inv_decS hi (by decide),?_,?_,?_,?_,?_⟩
  · simp only [size_decS,size_sem,h.size]
  · rw [rd_decS (by decide),hs,show degree l+1-(j+1) = degree l-j by omega]
  · rw [rd_decS (by decide),hd,Nat.add_assoc]
  · intro i hi'
    have hdec : rdK (decS 200 (semXIR I copyCell s)).M (q+i) =
        rdK (semXIR I copyCell s).M (q+i) := congrArg wK (rd_decS (by omega) _)
    rw [hdec]
    by_cases eq : i = j
    · subst i; exact hq.trans old
    · exact (congrArg wK (hf _ (by omega) (by omega) (by omega))).trans (h.output i (by omega))
  · intro z hz' h1 h2 h3 hout
    exact (rd_decS h3.symm _).trans ((hf z hz' h1 (by omega)).trans
      (h.keep z hz' h1 h2 h3 (by omega)))

theorem copyResult_sem (l : Fin 3) (I : Array Word) (s : St) (hs : Inv s.M)
    {Q : K[X]} (h : Result l s.M Q) {q : Nat} (hq : rd s.M 198 = toWord q)
    (hl : 2^33+2^26 ≤ q) (hb : q+degree l+1 < 2^64) (hz : q+degree l+1 ≤ s.M.size) :
    let t := semXIR I (copyResult l) s
    Inv t.M ∧ rd t.M 198 = toWord (q+(degree l+1)) ∧
    (∀ j ≤ degree l, rdK t.M (q+j) = Q.coeff j) ∧
    ∀ z, 65 < z → z ≠ 198 → z ≠ 199 → z ≠ 200 →
      (z < q ∨ q+(degree l+1) ≤ z) → rd t.M z = rd s.M z := by
  obtain ⟨base,ha,ha',hp,read⟩ := h
  obtain ⟨ht,hn,h0⟩ := copy_start l I s hs Q hp hq
  have he := loopK_run I (c := 200) (n := 199) copyCell (Copying l s.M base q Q)
    _ ht (by decide) (by decide) (by decide) hn (by omega) h0
    (copy_step l I s.M ha ha' read hl hb hz)
  exact ⟨he.inv,he.dst,fun j hj => he.output j (by omega),he.keep⟩

end Lvm6.Balanced.Decoder

namespace Lvm6.Balanced.Decoder
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 10000

def outputBase : Nat := 2^33+2^26
def destination (l : Fin 3) (k : Nat) := outputBase + k*(Samples.degree l+1)
def openColumns (l : Fin 3) : XIR := .blk [
  .const 197 (toWord 0),.const 198 (toWord outputBase),.const 201 (toWord (Samples.width l))]
def oneColumn (l : Fin 3) : XIR :=
  .seq (solveDynamic l) (.seq (quotient l) (.seq (copyResult l) (Samples.inc 197)))
def columns (l : Fin 3) : XIR :=
  .seq (openColumns l) (.loopK 202 201 (toWord (Samples.width l)) (oneColumn l))

theorem oneColumn_static (l : Fin 3) :
    WF (oneColumn l) ∧ NoLoopT (oneColumn l) ∧ hasOut (oneColumn l) = false ∧
    sizeIR (oneColumn l) ≤ 820+quotientSize l ∧
    (∀ t, cost (oneColumn l) t ≤ levelSteps l+quotientSteps l+16+15*(Samples.degree l+1)) ∧
    ∀ z, 200 < z → ¬ Writes (oneColumn l) z := by
  obtain ⟨hw,hl,ho,hz,hc,hf⟩ := solveDynamic_static l
  obtain ⟨aw,al,ao,az,ac,af⟩ := quotient_static l
  obtain ⟨bw,bl,bo,bz,bc,bf⟩ := copyResult_static l
  refine ⟨⟨hw,aw,bw,by simp [Samples.inc,WF,Prim.dst]⟩,
    ⟨hl,al,bl,by simp [Samples.inc,NoLoopT]⟩,?_,?_,?_,?_⟩
  · simp [oneColumn,Samples.inc,hasOut,ho,ao,bo]
  · simp [oneColumn,Samples.inc,sizeIR,blkSteps,bz]; omega
  · intro t
    have := hc t
    have := ac t
    simp [oneColumn,Samples.inc,cost,blkSteps,bc]; omega
  · intro z hz'
    simp [oneColumn,Samples.inc,Writes,Prim.dst,hf z (by omega),af z (by omega),bf z (.inr hz')]
    omega

def columnSteps (l : Fin 3) : Nat :=
  14+Samples.width l*(levelSteps l+quotientSteps l+19+15*(Samples.degree l+1))

theorem columns_static (l : Fin 3) :
    WF (columns l) ∧ NoLoopT (columns l) ∧ hasOut (columns l) = false ∧
    sizeIR (columns l) ≤ 837+quotientSize l ∧
    (∀ t, cost (columns l) t ≤ columnSteps l) ∧
    ∀ z, 202 < z → ¬ Writes (columns l) z := by
  obtain ⟨hw,hl,ho,hz,hc,hf⟩ := oneColumn_static l
  have hb : Samples.width l < 2^64 := by fin_cases l <;> decide
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp [columns,openColumns,WF,Prim.dst,hw,hf 202 (by decide),cTmp,regs]
  · simp [columns,openColumns,NoLoopT,hl]
  · simp [columns,openColumns,hasOut,ho]
  · simp [columns,openColumns,sizeIR,blkSteps]; omega
  · intro t
    have := Nat.mul_le_mul_left (Samples.width l)
      (show cost (oneColumn l) t+3 ≤ levelSteps l+quotientSteps l+19+15*(Samples.degree l+1) by
        have := hc t; omega)
    simp [columns,openColumns,cost,blkSteps,toNat_toWord hb,columnSteps]; omega
  · intro z hz'
    simp [columns,openColumns,Writes,Prim.dst,hf z (by omega),cTmp]; omega

theorem columns_budget (t : Nat) :
    cost (columns 0) t + cost (columns 1) t + cost (columns 2) t ≤ 8424864461290 ∧
    sizeIR (columns 0) + sizeIR (columns 1) + sizeIR (columns 2) ≤ 38310 := by
  obtain ⟨_,_,_,a,b,_⟩ := columns_static 0
  obtain ⟨_,_,_,c,d,_⟩ := columns_static 1
  obtain ⟨_,_,_,e,f,_⟩ := columns_static 2
  exact ⟨(Nat.add_le_add (Nat.add_le_add (b t) (d t)) (f t)).trans (by decide),
    (Nat.add_le_add (Nat.add_le_add a c) e).trans (by decide)⟩

end Lvm6.Balanced.Decoder

namespace Lvm6.Balanced.Decoder
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters Polynomial
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds)
open Samples (degree width)
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000


variable {l : Fin 3} {M : Mem}
structure Inputs (l : Fin 3) (M : Mem) (P : Nat → K[X]) : Prop where
  data : ∃ dom : Fin (Rows.quota l) ↪ K,
    (∀ i, dom i = rdK M (Rows.coords + i.val)) ∧
    ∀ k < width l, (P k).natDegree ≤ degree l ∧
      (Finset.univ.filter fun i => (P k).eval (dom i) ≠ Samples.sample l M k i.val).card ≤ 4

theorem batch_again {N : Mem} {P : Nat → K[X]} (h : Inputs l M P)
    (he : ∀ z, regs ≤ z → z < bank false → rd N z = rd M z) : Inputs l N P := by
  obtain ⟨dom,hx,hs⟩ := h.data
  have hb := (layout l).2.1
  unfold Samples.stop at hb
  refine ⟨dom,?_,?_⟩
  · intro i
    have hu := i.isLt.trans_le (Rows.quota_bound l)
    have hc : Rows.coords+65554 < bank false := by decide
    rw [hx,rdK,rdK,he _ (Nat.le_add_right_of_le (by decide)) (by omega)]
  · intro k hk
    have eq (i : Fin (Rows.quota l)) :
        Samples.sample l N k i.val = Samples.sample l M k i.val := by
      have ht := Samples.start_mono l i.isLt
      rw [Samples.start_step] at ht
      have hl : regs ≤ Samples.start l i.val := Nat.le_add_right_of_le (by decide)
      unfold Samples.sample rdK
      rw [he _ (by omega) (by omega)]
    simp_rw [eq]
    exact hs k hk
theorem dest_limits (l : Fin 3) :
    regs ≤ bank false ∧ bank false+span l ≤ bank true ∧ bank true+span l ≤ outputBase ∧
    destination l (width l) < XB.mem6B := by
  fin_cases l <;> decide

theorem dest_step (l : Fin 3) (k : Nat) :
    destination l (k+1) = destination l k + (degree l+1) := by
  unfold destination; rw [Nat.succ_mul,Nat.add_assoc]

theorem dest_mono (l : Fin 3) {j k : Nat} (h : j ≤ k) :
    destination l j ≤ destination l k := Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

def Preserved (l : Fin 3) (k z : Nat) :=
  202 < z ∧ (z < bank false ∨ destination l k ≤ z)

theorem one_sem (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)

    (P : Nat → K[X]) (h : Inputs l s.M P)
    (k : Nat) (hk : k < width l) (hc : rd s.M 197 = toWord k)
    (hp : rd s.M 198 = toWord (destination l k)) :
    let t := semXIR I (oneColumn l) s
    Inv t.M ∧ rd t.M 197 = toWord (k+1) ∧ rd t.M 198 = toWord (destination l (k+1)) ∧
    (∀ j ≤ degree l, rdK t.M (destination l k+j) = (P k).coeff j) ∧
    ∀ z, 202 < z → Outside (span l) z → (z < destination l k ∨ destination l (k+1) ≤ z) →
      rd t.M z = rd s.M z := by
  let a := semXIR I (quotient l) (semXIR I (solveRows l k) s)

  obtain ⟨dom,hx,hh⟩ := h.data
  obtain ⟨ha,hr,hf⟩ := lane_sem l k hk I s hs hz dom rfl hx (P k) (hh k hk).1 (hh k hk).2
  simp only [lane,semXIR_seq] at ha hr hf
  have keep (z : Nat) (hl : 196 < z) (hu : z < regs) : rd a.M z = rd s.M z := by
    obtain ⟨lo,mid,_,_⟩ := dest_limits l
    exact hf z hl (by unfold Outside; omega)
  have size : a.M.size = s.M.size := by unfold a; rw [size_sem,size_sem]
  have low : 2^33+2^26 ≤ destination l k := Nat.le_add_right _ _
  have bound := (dest_mono l (Nat.succ_le_of_lt hk)).trans_lt (dest_limits l).2.2.2
  rw [dest_step] at bound
  have lim : XB.mem6B < 2^64 := by decide
  let b := semXIR I (copyResult l) a
  obtain ⟨hb,hq,he,hg⟩ := copyResult_sem l I a ha hr ((keep 198 (by decide) (by decide)).trans hp)
    low (by omega) (by omega)
  have index : rd b.M 197 = toWord k :=
    (hg 197 (by decide) (by decide) (by decide) (by decide) (.inl (by omega))).trans
      ((keep 197 (by decide) (by decide)).trans hc)
  obtain ⟨hi,hn,hh⟩ := Samples.inc_sem I b hb (by decide) (by decide) index
  dsimp only [oneColumn,semXIR_seq]
  rw [solveDynamic_eq l I s hs hc,dest_step]
  refine ⟨hi,hn,(hh 198 (by decide)).trans hq,?_,?_⟩
  · intro j hj
    exact (congrArg wK (hh (destination l k+j) (by omega))).trans (he j hj)
  · intro z hz' ho hu
    exact (hh z (by omega)).trans ((hg z (by omega) (by omega) (by omega) (by omega) hu).trans
      (hf z (by omega) ho))

def Recovered (l : Fin 3) (P : Nat → K[X]) (M : Mem) (k : Nat) :=
  ∀ i, i < k → ∀ _hi : i < width l, ∀ j ≤ degree l,
    rdK M (destination l i+j) = (P i).coeff j

structure Collecting (l : Fin 3) (P : Nat → K[X])
    (M : Mem) (k : Nat) (s : St) : Prop where
  inv : Inv s.M
  size : s.M.size = M.size
  index : rd s.M 197 = toWord k
  dest : rd s.M 198 = toWord (destination l k)
  output : Recovered l P s.M k
  keep : ∀ z, Preserved l k z → rd s.M z = rd M z

theorem columns_entry (l : Fin 3) (P : Nat → K[X])
    (M : Mem) (a : St) (ha : Inv a.M) (size : a.M.size = M.size)
    (he : rd a.M 197 = toWord 0 ∧ rd a.M 198 = toWord (destination l 0) ∧
      rd a.M 201 = toWord (width l) ∧ ∀ z, 202 < z → rd a.M z = rd M z) :
    Collecting l P M 0 ⟨entryK 202 201 (toWord (width l)) a.M,a.o⟩ := by
  refine ⟨inv_entryK ha (by decide),?_,?_,?_,fun _ hi => False.elim (by omega),?_⟩
  · simp only [size_entryK,size]
  · rw [entryK_frame _ (by decide) (by decide)]; exact he.1
  · rw [entryK_frame _ (by decide) (by decide)]; exact he.2.1
  · intro z hz
    have := hz.1
    rw [entryK_frame _ (by omega) (by unfold cTmp; omega)]
    exact he.2.2.2 z this

theorem columns_start (l : Fin 3) (P : Nat → K[X])
    (I : Array Word) (s : St) (hs : Inv s.M) :
    let a := semXIR I (openColumns l) s
    Inv a.M ∧ rd a.M 201 = toWord (width l) ∧
    Collecting l P s.M 0 ⟨entryK 202 201 (toWord (width l)) a.M,a.o⟩ := by
  let a := semXIR I (openColumns l) s
  have ha : Inv a.M := inv_sem I (by simp [openColumns,WF,Prim.dst]) hs
  have he : rd a.M 197 = toWord 0 ∧ rd a.M 198 = toWord (destination l 0) ∧
      rd a.M 201 = toWord (width l) ∧ ∀ z, 202 < z → rd a.M z = rd s.M z := by
    unfold a openColumns
    rw [kc_blk_rd (by simp [Prim.dst]) I s hs.1]
    simp [kcEval,kcStep,upd,destination]
    intro z hz; simp [show z ≠ 197 by omega,show z ≠ 198 by omega,show z ≠ 201 by omega]
  exact ⟨ha,he.2.2.1,columns_entry l P s.M a ha (size_sem I (openColumns l) s) he⟩

theorem columns_step (I : Array Word) (hz : XB.mem6B ≤ M.size)

    (P : Nat → K[X]) (h : Inputs l M P)
    (k : Nat) (s : St) (hk : k < width l) (g : Collecting l P M k s) :
    Collecting l P M (k+1) (decS 202 (semXIR I (oneColumn l) s)) := by
  have batch := batch_again h (N := s.M) (fun z hz' hlt =>
    g.keep z ⟨lt_of_lt_of_le (by decide : 202 < regs) hz',.inl hlt⟩)
  obtain ⟨hi,hc,hp,he,hf⟩ := one_sem I s g.inv (g.size.symm ▸ hz) P batch k hk g.index g.dest
  obtain ⟨hl,hm,hu,_⟩ := dest_limits l
  have base : 202 < outputBase := by decide
  have low (i : Nat) : outputBase ≤ destination l i := Nat.le_add_right _ _
  refine ⟨inv_decS hi (by decide),?_,(rd_decS (by decide) _).trans hc,
    (rd_decS (by decide) _).trans hp,?_,?_⟩
  · simp only [size_decS,size_sem,g.size]
  · intro i hi' hik j hj
    have hn := low i
    unfold Lvm.X.rdK
    rw [rd_decS (by omega)]
    by_cases eq : i = k
    · subst i; exact he j hj
    · have hlt : i < k := by omega
      have prior := dest_mono l (Nat.succ_le_of_lt hlt)
      rw [dest_step] at prior
      rw [hf (destination l i+j) (by omega) (by unfold Outside; omega) (.inl (by omega))]
      exact g.output i hlt hik j hj
  · intro z hz'
    have hstep : destination l k ≤ destination l (k+1) := dest_mono l (Nat.le_succ k)
    have ha := low k
    unfold Preserved at hz'
    rw [rd_decS (by omega)]
    exact (hf z hz'.1 (by unfold Outside; omega) (by omega)).trans
      (g.keep z (by unfold Preserved; omega))

theorem columns_sem (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)

    (P : Nat → K[X]) (h : Inputs l s.M P) :
    let t := semXIR I (columns l) s
    Inv t.M ∧ Recovered l P t.M (width l) ∧ ∀ z, Preserved l (width l) z → rd t.M z = rd s.M z := by
  obtain ⟨ha,hn,h0⟩ := columns_start l P I s hs
  have hb : width l < 2^64 := by fin_cases l <;> decide
  have he := loopK_run I (c := 202) (n := 201) (oneColumn l) (Collecting l P s.M)
    _ ha (by decide) (by decide) (by decide) hn hb h0 (columns_step I hz P h)
  exact ⟨he.inv,he.output,he.keep⟩

end Lvm6.Balanced.Decoder

end ScopePackedColumns

section ScopePackedWalk



namespace Packed674.Layer
open RecursionFast Lvm.X Lvm.Bip Multiproof.TruncatedMerkle
set_option maxRecDepth 5000
set_option maxHeartbeats 120000

-- For each of the two leaf depths the walk is a fixed XIR program.
-- The register crP contains the full heap index, including its top bit.
def walk (l : Layer) (b slot : Nat) : Nat → Nat → XIR
  | _, 0 => .blk []
  | shift, d+1 => .seq (l.walk b slot (shift+1) d)
      (.seq (l.fetch (shift+1) (l.nodeTag (2^d)) 0 b slot) (half shift))

variable {c : Digest} {π : Proof} {L : Log}

-- Only queries on this particular root-to-leaf path need be unambiguous.
def Clear (l : Layer) (r : Reader c π L) (root : Digest) (p : Nat) : Prop :=
  ∀ shift i, l.leaf p / 2^shift = i → 0 < i →
    ∀ q a, l.Linked root (L.take r.cutoff) i a →
      ∀ k, ∀ hk : k < r.cutoff, L[k]'(lt_trans hk r.hc) = (q ++ l.header i,a) →
      q.size = (if i < l.count then 64 else 256) →
      ¬ l.Competing i (L.take k) (q ++ l.header i) a

theorem frozen_entry {r : Reader c π L} {q : ByteArray} {a : Digest}
    (h : (q,a) ∈ L.take r.cutoff) :
    ∃ k, ∃ hk : k < r.cutoff, (L[k]'(lt_trans hk r.hc)) = (q,a) := by
  obtain ⟨k,hk,he⟩ := List.mem_iff_getElem.mp h
  have hn := hk
  rw [List.length_take] at hn
  rw [List.getElem_take] at he
  exact ⟨k,by omega,he⟩

theorem inner_tag (l : Layer) (i : Nat) (hi : 0 < i) (hl : i < l.count) :
    l.nodeTag (2^i.log2) = l.nodeTag i := by
  have h := (Nat.log2_eq_iff hi.ne').mp rfl
  have hlt : 2^i.log2 < l.count := lt_of_le_of_lt h.1 hl
  have he : (2^i.log2 : Nat).log2 = i.log2 := by
    apply (Nat.log2_eq_iff (by positivity)).mpr
    rw [pow_succ]; constructor <;> omega
  simp only [nodeTag,width,he,ite_eq_right (not_le.mpr hlt),ite_eq_right (not_le.mpr hl)]

theorem child_log (i bit : Nat) (hi : 0 < i) (hb : bit ≤ 1) :
    (2*i+bit).log2 = i.log2 + 1 := by
  have h := (Nat.log2_eq_iff hi.ne').mp rfl
  apply (Nat.log2_eq_iff (by omega)).mpr
  rw [pow_succ] at h
  rw [pow_succ _ (i.log2+1),pow_succ]
  constructor <;> omega

theorem parent_index {p shift i bit : Nat} (hb : bit ≤ 1)
    (he : p / 2^shift = 2*i+bit) : p / 2^(shift+1) = i := by
  rw [pow_succ,← Nat.div_div_eq_div_mul,he]
  omega

attribute [local irreducible] fetch half

theorem node_raw (l : Layer) (r : Reader c π L) (p shift i : Nat)
    (hp : p < l.count) (hi : 0 < i) (hl : i < l.count) (hshift : shift+1 < 64)
    (hid : l.leaf p / 2^(shift+1) = i) {root : Digest} (hc : l.Clear r root p)
    (x y d : Digest) (he : (ByteArray.mk x.toArray ++ ByteArray.mk y.toArray ++ l.header i,d) ∈ L.take r.cutoff)
    (link : l.Linked root (L.take r.cutoff) i d)
    (s : St) (h : Ready r (l.leaf p) s)
    (ht : target s = lanes (trimMchg (l.width i) d)) :
    let t := semXIR (crTape c π L)
      (.seq (l.fetch (shift+1) (l.nodeTag (2^i.log2)) 0 r.base r.slot) (half shift)) s
    Ready r (l.leaf p) t ∧ target t =
      lanes (if l.leaf p / 2^shift % 2 = 0 then x else y) := by
  let q := ByteArray.mk x.toArray ++ ByteArray.mk y.toArray
  have hq : q.size = if i < l.count then 64 else 256 := by
    rw [ite_eq_left hl]; unfold q
    rw [ByteArray.size_append]
    change x.toArray.size + y.toArray.size = 64
    rw [x.size_toArray,y.size_toArray]
  have hp64 : l.leaf p < 2^64 := by
    have hc' : l.count ≤ 6553600 := by cases l <;> decide
    have hb := (l.leaf_range p hp).2
    clear * - hc' hb; omega
  obtain ⟨k,hk,hek⟩ := frozen_entry (r := r) he
  obtain ⟨hr,hx,_⟩ := fetch_exact l r s p (shift+1) i hp hshift hid h
    _ (inner_tag l i hi hl) 0 (by rw [ite_eq_left hl]) k hk q
    (congrArg Prod.fst hek) hq (by rw [hek]; exact ht)
    (by rw [hek]; exact hc _ i hid hi q d link k hk hek hq)
  dsimp only
  rw [semXIR_seq]
  refine ⟨hr.half_frame _ _,?_⟩
  rw [half_sem r _ _ _ k hr hp64 hshift (lt_trans hk r.hc) hx x y
    (l.header i) (congrArg Prod.fst hek)]

theorem node_step (l : Layer) (r : Reader c π L) (p shift i : Nat)
    (hp : p < l.count) (hi : 0 < i) (hl : i < l.count) (hshift : shift+1 < 64)
    (hid : l.leaf p / 2^(shift+1) = i) {root : Digest} (hc : l.Clear r root p)
    (a b d : Digest) (he : (l.pair i a b,d) ∈ L.take r.cutoff)
    (link : l.Linked root (L.take r.cutoff) i d)
    (s : St) (h : Ready r (l.leaf p) s)
    (ht : target s = lanes (trimMchg (l.width i) d)) :
    let t := semXIR (crTape c π L)
      (.seq (l.fetch (shift+1) (l.nodeTag (2^i.log2)) 0 r.base r.slot) (half shift)) s
    Ready r (l.leaf p) t ∧ target t =
      lanes (trimMchg (l.width (2*i)) (if l.leaf p / 2^shift % 2 = 0 then a else b)) := by
  unfold pair at he
  simp only [trimLabel_eq] at he
  dsimp only at he ⊢
  rw [apply_ite (trimMchg (l.width (2*i)))]
  exact node_raw l r p shift i hp hi hl hshift hid hc _ _ d he link s h ht
end Packed674.Layer

namespace Packed674.Layer
open RecursionFast Lvm.X Lvm.Bip Multiproof.TruncatedMerkle

theorem walk_sem {c : Digest} {π : Proof} {L : Log} (l : Layer) (r : Reader c π L)
    (p : Nat) (hp : p < l.count) (root : Digest) (hc : l.Clear r root p)
    (s : St) (h : Ready r (l.leaf p) s) (ht : target s = lanes root)
    {i : Nat} {d : Digest} (link : l.Linked root (L.take r.cutoff) i d)
    (shift : Nat) (hid : l.leaf p / 2^shift = i) (hs : shift + i.log2 < 64)
    (hi : i < 2*l.count) :
    let t := semXIR (crTape c π L) (l.walk r.base r.slot shift i.log2) s
    Ready r (l.leaf p) t ∧ target t = lanes (trimMchg (l.width i) d) := by
  induction link generalizing shift with
  | top =>
    rw [show (1:Nat).log2 = 0 by decide,walk,show l.width 1 = 32 from rfl,trimMchg_32]
    exact ⟨h,ht⟩
  | @left i a b d he par ih =>
    have pos := par.positive
    have dep : (2*i).log2 = i.log2+1 := child_log i 0 pos (by decide)
    rw [dep] at hs ⊢
    have eq := parent_index (p := l.leaf p) (shift := shift) (i := i) (bit := 0) (by decide) hid
    obtain ⟨hu,hv⟩ := ih (shift+1) eq (by omega) (by omega)
    dsimp only
    rw [walk,semXIR_seq]
    have step := node_step l r p shift i hp pos (by omega) (by omega) eq hc a b d he par _ hu hv
    rw [ite_eq_left (show l.leaf p / 2^shift % 2 = 0 by omega)] at step
    exact step
  | @right i a b d he par ih =>
    have pos := par.positive
    have dep := child_log i 1 pos (by decide)
    rw [dep] at hs ⊢
    have eq := parent_index (p := l.leaf p) (shift := shift) (i := i) (bit := 1) (by decide) hid
    obtain ⟨hu,hv⟩ := ih (shift+1) eq (by omega) (by omega)
    dsimp only
    rw [walk,semXIR_seq,sibling_width l pos]
    have step := node_step l r p shift i hp pos (by omega) (by omega) eq hc a b d he par _ hu hv
    rw [ite_eq_right (show ¬ l.leaf p / 2^shift % 2 = 0 by omega)] at step
    exact step
end Packed674.Layer

end ScopePackedWalk

section ScopePackedCoefficients




namespace Packed674.Recovery
open RecursionFast Lvm Lvm.X Lvm6 Lvm6.Balanced LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir

def extension {m : Nat} (dom : Fin m ↪ K) : Fin m ↪ E2 where
  toFun i := algebraMap K E2 (dom i)
  inj' := fun _ _ he => dom.injective ((algebraMap K E2).injective he)

def values {m : Nat} (rows : Fin m → ByteArray) (a : Fin 16) (i : Fin m) :=
  FE2.toE2 (readE (rows i) (16*a.val))

def slot (k : Nat) : Fin 16 := ⟨k/2%16,Nat.mod_lt _ (by decide)⟩

theorem limb (l : Fin 3) (row : ByteArray) (k : Nat) (hk : k < 32) :
    wK (Layer.little row (8*k) 8).toUInt64.toBitVec =
      Samples.project l k (FE2.toE2 (readE row (16*(slot k).val))) := by
  have he : (slot k).val = k/2 := Nat.mod_eq_of_lt (by omega)
  rw [he]
  by_cases h : k%2 = 0
  · rw [show 8*k = 16*(k/2) by omega]
    simp only [Samples.project, AddMonoidHom.coe_mk, ZeroHom.coe_mk, h, ite_true]
    rfl
  · rw [show 8*k = 16*(k/2)+8 by omega]
    simp only [Samples.project, AddMonoidHom.coe_mk, ZeroHom.coe_mk, h, ite_false]
    rfl

noncomputable def component (l : Fin 3) (P : Fin 16 → E2[X]) (k : Nat) :=
  Solver.component (Samples.project l k) (P (slot k))

-- The two limbs of each extension element are contiguous. The premise
-- counts errors in whole packed rows, with one shared set across lanes.
theorem coefficients (l : Fin 3) (I : Array Word) (s : St) (hs : Inv s.M)
    (hz : XB.mem6B ≤ s.M.size)
    (dom : Fin (quota l) ↪ K) (rows : Fin (quota l) → ByteArray)
    (hx : ∀ i, dom i = rdK s.M (Rows.coords + i.val))
    (hy : ∀ k < 32, ∀ i : Fin (quota l),
      rd s.M (Samples.start l i.val+k) = (Layer.little (rows i) (8*k) 8).toUInt64.toBitVec)
    (P : Fin 16 → E2[X]) (ht : DegLE (degree l) P)
    (miss : (univ \ agree (extension dom) P (values rows)).card ≤ 4) :
    let t := semXIR I (Decoder.columns l) s
    Inv t.M ∧ (∀ k < 32, ∀ j ≤ degree l,
      rdK t.M (Decoder.destination l k+j) = Samples.project l k ((P (slot k)).coeff j)) ∧
    ∀ z, Decoder.Preserved l 32 z → rd t.M z = rd s.M z := by
  have batch : Decoder.Inputs l s.M (component l P) := by
    refine ⟨dom,hx,?_⟩
    intro k hk
    refine ⟨(Solver.component_deg _ _).trans (ht _),le_trans (card_le_card ?_) miss⟩
    intro i hi
    obtain ⟨hmem,ne⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_sdiff.mpr ⟨hmem,fun hag => ne ?_⟩
    have hval := (mem_agree _ _ _ _).mp hag (slot k)
    change (P (slot k)).eval (algebraMap K E2 (dom i)) = values rows (slot k) i at hval
    refine (Solver.component_eval (algebraMap K E2) _ (Samples.project_linear l k) _ _).trans ?_
    refine (congrArg (Samples.project l k) hval).trans ?_
    change Samples.project l k (values rows (slot k) i) = wK (rd s.M (Samples.start l i.val+k))
    exact (limb l (rows i) k hk).symm.trans (congrArg wK (hy k hk i).symm)
  obtain ⟨hi,out,keep⟩ := Decoder.columns_sem I s hs hz (component l P) batch
  refine ⟨hi,?_,keep⟩
  intro k hk j hj
  rw [out k hk hk j hj,component,Solver.component_coeff]

theorem scan_and_decode_budget (t : Nat) :
    let d := Decoder.columns
    let r := DomainLog.scan
    sizeIR (r 0) + sizeIR (r 1) + sizeIR (r 2) +
      (sizeIR (d 0) + sizeIR (d 1) + sizeIR (d 2)) ≤ 38874 ∧
    cost (r 0) t + cost (r 1) t + cost (r 2) t +
      (cost (d 0) t + cost (d 1) t + cost (d 2) t) ≤ 8424864461383 + 91*t := by
  obtain ⟨a,b⟩ := scans t
  obtain ⟨c,d⟩ := Decoder.columns_budget t
  dsimp only
  constructor <;> omega
end Packed674.Recovery

end ScopePackedCoefficients

section ScopePackedReadRow


namespace Packed674.Layer
open RecursionFast Lvm.X Lvm.Bip Multiproof.TruncatedMerkle
set_option maxRecDepth 5000
set_option maxHeartbeats 600000

def path (l : Layer) (b slot depth : Nat) : XIR :=
  .seq (l.walk b slot 0 depth)
    (l.fetch 0 (l.nodeTag (max l.count (2^depth))) 2 b slot)

def readRow (l : Layer) (b slot depth : Nat) : XIR :=
  .seq (l.path b slot depth) (.ite crOk copyRow (.blk []))

theorem fetch_wa (l : Layer) (bit : Nat) (tag : UInt8) (st b slot : Nat) :
    ¬ Writes (l.fetch bit tag st b slot) crWA := by
  simp only [fetch,seek,Writes,not_or]
  exact ⟨⟨(address_static l bit tag 0).2.2.2.2.2 _ (by decide) (by decide),
    nw_lookMchgDyn _ _ _ (by decide) (by decide) (by decide)⟩,
    by simp +decide [crGet,Writes,Prim.dst]⟩

theorem walk_static (l : Layer) (b slot shift d t : Nat) :
    let a := l.walk b slot shift d
    WF a ∧ LoK a ∧ NoLoopT a ∧ hasOut a = false ∧ ¬ Writes a crWA ∧
    sizeIR a ≤ 1 + d*434 ∧ cost a t ≤ 1 + d*7675 := by
  induction d generalizing shift with
  | zero => simp [walk,WF,LoK,NoLoopT,hasOut,Writes,sizeIR,cost,blkSteps]
  | succ d ih =>
    obtain ⟨w1,l1,n1,o1,f1,s1,c1⟩ := ih (shift+1)
    obtain ⟨w2,l2,n2,o2,s2,c2⟩ := fetch_static l (shift+1) (l.nodeTag (2^d)) 0 b slot t
    obtain ⟨w3,l3,n3,o3,s3,c3,f3⟩ := half_static shift t
    dsimp only
    rw [walk]
    refine ⟨⟨w1,w2,w3⟩,⟨l1,l2,l3⟩,⟨n1,n2,n3⟩,?_,?_,?_,?_⟩
    · simp only [hasOut,o1,o2,o3,Bool.or_self]
    · exact not_or.mpr ⟨f1,not_or.mpr ⟨fetch_wa _ _ _ _ _ _,f3 _ (by simp)⟩⟩
    · rw [sizeIR,sizeIR,s2,show lookMchgDynSize 0 = 370 by decide]
      omega
    · rw [cost,cost,c2,show lookMchgDynCost 0 = 7612 by decide]
      omega

theorem path_static (l : Layer) (b slot d t : Nat) :
    let a := l.path b slot d
    WF a ∧ LoK a ∧ NoLoopT a ∧ hasOut a = false ∧ ¬ Writes a crWA ∧
    sizeIR a ≤ 402 + d*434 ∧ cost a t ≤ 7635 + d*7675 := by
  obtain ⟨w1,l1,n1,o1,f1,s1,c1⟩ := walk_static l b slot 0 d t
  obtain ⟨w2,l2,n2,o2,s2,c2⟩ := fetch_static l 0 (l.nodeTag (max l.count (2^d))) 2 b slot t
  refine ⟨⟨w1,w2⟩,⟨l1,l2⟩,⟨n1,n2⟩,?_,not_or.mpr ⟨f1,fetch_wa _ _ _ _ _ _⟩,?_,?_⟩
  · simp only [path,hasOut,o1,o2,Bool.or_self]
  · rw [path,sizeIR,s2,show lookMchgDynSize 2 = 378 by decide]; omega
  · rw [path,cost,c2,show lookMchgDynCost 2 = 7612 by decide]; omega

theorem row_static (l : Layer) (b slot d t : Nat) :
    let a := l.readRow b slot d
    WF a ∧ NoLoopT a ∧ hasOut a = false ∧
    sizeIR a ≤ 485 + d*434 ∧ cost a t ≤ 8661 + d*7675 := by
  obtain ⟨w1,_,n1,o1,_,s1,c1⟩ := path_static l b slot d t
  obtain ⟨w2,n2,o2,s2,c2⟩ := copy_static t
  refine ⟨⟨w1,w2,by simp [WF]⟩,⟨n1,n2,trivial⟩,?_,?_,?_⟩
  · simp [readRow,hasOut,o1,o2]
  · simp only [readRow,sizeIR,blkSteps,List.length_nil,ite_true]; omega
  · simp only [readRow,cost,blkSteps,List.length_nil,ite_true]; omega

theorem leaf_tag (l : Layer) (p : Nat) (hp : p < l.count) :
    l.nodeTag (max l.count (2^(l.leaf p).log2)) = l.nodeTag (l.leaf p) := by
  have hc : 0 < l.count := by cases l <;> decide
  have hl := (l.leaf_range p hp).1
  have h := (Nat.log2_eq_iff (lt_of_lt_of_le hc hl).ne').mp rfl
  have he : (max l.count (2^(l.leaf p).log2)).log2 = (l.leaf p).log2 :=
    (Nat.log2_eq_iff (by omega)).mpr ⟨le_max_right ..,by omega⟩
  simp only [nodeTag,width,he,ite_eq_left (le_max_left ..),ite_eq_left hl]

variable {c : Digest} {π : Proof} {L : Log}
attribute [local irreducible] walk fetch copyRow

theorem path_sem (l : Layer) (r : Reader c π L) (p : Nat) (root : Digest) (hc : l.Clear r root p) (row : ByteArray) (op : l.Opened root (L.take r.cutoff) p row)
    (s : St) (h : Ready r (l.leaf p) s) (ht : target s = lanes root) :
    let u := semXIR (crTape c π L) (l.path r.base r.slot (l.leaf p).log2) s
    Ready r (l.leaf p) u ∧ ∃ k, ∃ hk : k < L.length,
      L[k].1 = row ++ l.header (l.leaf p) ∧
      rd u.M crX = toWord (posE4 r.start L k) ∧ rd u.M crQn = toWord L[k].1.size := by
  obtain ⟨hp,hs,d,he,link⟩ := op
  have hd : (l.leaf p).log2 < 64 := by
    rw [leaf_depth l p hp]; split <;> cases l <;> decide
  have ⟨hl,hu⟩ := l.leaf_range p hp
  have id : l.leaf p / 2^0 = l.leaf p := by simp
  obtain ⟨hh,hv⟩ := walk_sem l r p hp root hc s h ht link 0 id (by omega) hu
  obtain ⟨k,hk,hk'⟩ := frozen_entry (r := r) he
  have sz : row.size = if l.leaf p < l.count then 64 else 256 := by rw [ite_eq_right (not_lt.mpr hl),hs]
  obtain ⟨hu',hx,hn⟩ := fetch_exact l r _ p 0 (l.leaf p) hp (by decide) id hh
    _ (leaf_tag l p hp) 2 (by rw [ite_eq_right (not_lt.mpr hl)]) k hk row
    (congrArg Prod.fst hk') sz (by rw [hk']; exact hv)
    (by rw [hk']; exact hc _ _ id link.positive row d link k hk hk' sz)
  dsimp only
  rw [path,semXIR_seq]
  exact ⟨hu',k,lt_trans hk r.hc,congrArg Prod.fst hk',hx,hn⟩
end Packed674.Layer

namespace Packed674.Layer
open RecursionFast Lvm.X Lvm.Bip Multiproof.TruncatedMerkle
attribute [local irreducible] path copyRow

-- Static cost of trying every position. The two depth branches have
-- separate code but only one branch is charged at each position.
theorem reader_budget (b slot t : Nat) :
    let steps := fun l : Layer =>
      max (cost (l.readRow b slot l.height) t) (cost (l.readRow b slot (l.height-1)) t) + 1
    let code := fun l : Layer =>
      sizeIR (l.readRow b slot l.height) + sizeIR (l.readRow b slot (l.height-1)) + 1
    code .first + code .middle + code .last ≤ 61000 ∧
      count .first * steps .first + count .middle * steps .middle + count .last * steps .last ≤
        2237383049216 := by
  have bounds (l : Layer) := And.intro (row_static l b slot l.height t).2.2.2
    (row_static l b slot (l.height-1) t).2.2.2
  have h0 := bounds .first
  have h1 := bounds .middle
  have h2 := bounds .last
  dsimp only [count,height] at h0 h1 h2 ⊢
  omega

end Packed674.Layer

end ScopePackedReadRow

section ScopePackedPipeline




namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced

-- Work backwards from the last polynomial. Each ingestion stage may
-- consume the preceding coefficients before the output buffer is reused.
def level (i : Fin 3) (ingest : XIR) : XIR :=
  .seq (DomainLog.scan i.val) (.seq ingest (Decoder.columns i))

def pipeline (ingest : Fin 3 → XIR) (finish : XIR) : XIR :=
  .seq (level 2 (ingest 2)) (.seq (level 1 (ingest 1)) (.seq (level 0 (ingest 0)) finish))

structure SafeStage (p : XIR) : Prop where
  wf : WF p
  bounds : ∀ c (π : Proof) (L : Log) (s : St), π.size ≤ 8 * outCap → (∀ e ∈ L, e.1.size < 2 ^ 64) →
    (extractorInput c π L).length ≤ 2 ^ 64 → Inv s.M →
    XB.mem6B + mpwX * (extractorInput c π L).length ≤ s.M.size →
    BoundsOk (extractorInput c π L).toArray (extractorInput c π L).length p s

theorem SafeStage.seq {p q : XIR} (hp : SafeStage p) (hq : SafeStage q) :
    SafeStage (.seq p q) := by
  refine ⟨⟨hp.wf,hq.wf⟩,?_⟩
  intro c π L s hπ hL ht hs hz
  rw [boundsOk_seq]
  exact ⟨hp.bounds c π L s hπ hL ht hs hz,
    hq.bounds c π L _ hπ hL ht (inv_sem _ hp.wf hs) (by rw [size_sem]; exact hz)⟩

theorem level_safe (i : Fin 3) {p : XIR} (h : SafeStage p) : SafeStage (level i p) := by
  have a : SafeStage (DomainLog.scan i.val) :=
    ⟨(DomainLog.scan_static _).1,fun c π L s hp _ ht hs _ => DomainLog.scan_bounds c π L s hs (lt_of_le_of_lt hp (by unfold outCap; decide)) ht _⟩
  obtain ⟨hw,hl,_⟩ := Decoder.columns_static i
  have b : SafeStage (Decoder.columns i) :=
    ⟨hw,fun _ _ _ s _ _ _ _ _ => boundsOk_of_noLoopT' hl s⟩
  exact a.seq (h.seq b)

theorem no_outputs (p : XIR) (t : Nat) (h : hasOut p = false) : outs p t = 0 := by
  induction p <;> simp_all [hasOut,outs]

theorem level_outputs (i : Fin 3) (p : XIR) (t : Nat) (h : hasOut p = false) :
    outs (level i p) t = 0 := by
  apply no_outputs
  simp only [level,hasOut,h,(DomainLog.scan_static i.val).2.1,
    (Decoder.columns_static i).2.2.1,Bool.or_self]

theorem pipeline_resources (ingest : Fin 3 → XIR) (finish : XIR)
    (hi : ∀ i, SafeStage (ingest i)) (hf : SafeStage finish)
    (ho : ∀ i, hasOut (ingest i) = false) (hout : ∀ t, outs finish t ≤ outCap)
    (hz : sizeIR (ingest 0) + sizeIR (ingest 1) + sizeIR (ingest 2) + sizeIR finish ≤ 754117)
    (hc : ∀ t, cost (ingest 0) t + cost (ingest 1) t + cost (ingest 2) t + cost finish t ≤
      272981392771528 + 7909*t) :
    TerminalOk (pipeline ingest finish) ∧ sizeIR (pipeline ingest finish) ≤ 793000 := by
  have safe : SafeStage (pipeline ingest finish) :=
    (level_safe 2 (hi 2)).seq ((level_safe 1 (hi 1)).seq ((level_safe 0 (hi 0)).seq hf))
  refine ⟨⟨safe.wf,safe.bounds,?_,?_⟩,?_⟩
  · intro t
    have budget := (Recovery.scan_and_decode_budget t).2
    have rem := hc t
    simp only [pipeline,level,cost,show (2 : Fin 3).val = 2 from rfl,
      show (1 : Fin 3).val = 1 from rfl,Fin.val_zero]
    omega
  · intro t
    simp only [pipeline,outs,level_outputs _ _ _ (ho _),Nat.zero_add]
    exact hout t
  · have budget := (Recovery.scan_and_decode_budget 0).1
    simp only [pipeline,level,sizeIR,show (2 : Fin 3).val = 2 from rfl,
      show (1 : Fin 3).val = 1 from rfl,Fin.val_zero]
    omega
end Packed674.Machine

namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.Balanced Lvm6.Balanced.DomainLog

-- A present query overwrites its whole group. Its result therefore
-- survives starting a later scan with nonzero scratch memory.
theorem scan_hit (c : Digest) (π : Proof) (L : Log)
    (hq : ∀ e ∈ L, e.1.size < 2^64) (ht : (extractorInput c π L).length ≤ 2^64)
    (hp : π.size < 2^64) (hd : (L.map Prod.fst).Nodup)
    (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (l : Layer) (p x : Nat) (hj : p < l.count)
    (hit : (l.point p).runLog L = some x) :
    point (semXIR (extractorInput c π L).toArray (scan l.idx) s).M l.idx p = some x := by
  have hl : l.idx < 3 := by cases l <;> decide
  have hg : p/4 < groups l.idx := by
    cases l <;> simp [Layer.count,groups,Layer.idx] at hj ⊢ <;> omega
  rw [← Layer.extract_point c π L hq ht hp hd l p hj,point_spec c π L hq ht hp hd hl hg] at hit
  unfold point
  rw [scan_sem c π L hq ht hp s hs hz hl hg (by decide : 4 < 5),
    scan_sem c π L hq ht hp s hs hz hl hg (by omega : p%4 < 5),
    fold_lookup _ _ _ _ hd,fold_lookup _ _ _ _ hd]
  cases he : lookup L l.idx (p/4) <;> simp [he,show p%4 ≠ 4 by omega] at hit ⊢
  exact hit

end Packed674.Machine

namespace Packed674.Machine
open RecursionFast Lvm.X Lvm6
open scoped NNReal

theorem certificate_of_pipeline (ingest : Fin 3 → XIR) (finish : XIR)
    (hi : ∀ i, SafeStage (ingest i)) (hf : SafeStage finish)
    (ho : ∀ i, hasOut (ingest i) = false) (hout : ∀ t, outs finish t ≤ outCap)
    (hz : sizeIR (ingest 0) + sizeIR (ingest 1) + sizeIR (ingest 2) + sizeIR finish ≤ 754117)
    (hc : ∀ t, cost (ingest 0) t + cost (ingest 1) t + cost (ingest 2) t + cost finish t ≤
      272981392771528 + 7909*t)
    (pot : Digest → Log → ℝ≥0) (law : ∀ vk, TerminalLaw (pot vk))
    (extract : ∀ vk, TerminalExtraction (pipeline ingest finish) (pot vk) vk) :
    CertificateR XB.declared6B (candidate (pipeline ingest finish)) := by
  obtain ⟨ok,size⟩ := pipeline_resources ingest finish hi hf ho hout hz hc
  exact certificate_of_terminal _ ok size pot law extract
end Packed674.Machine

end ScopePackedPipeline

section ScopePackedMiss


namespace Packed674.Layer
open RecursionFast Lvm.X Lvm.Bip Multiproof.TruncatedMerkle
set_option maxRecDepth 5000
set_option maxHeartbeats 260000
variable {c : Digest} {π : Proof} {L : Log}

def Missing (l : Layer) (r : Reader c π L) (i : Nat) (t : Digest) :=
  ∀ k < r.cutoff, keyPrefixT (crTape c π L) (toWord (posE4 r.start L k)) ≠
    toWord (if i < l.count then 0 else 2) :: hdr5Word (l.nodeTag i) (l.idx * 2^29+i) ::
      packBytes t.toList

theorem fetch_missing (l : Layer) (r : Reader c π L) (p shift i : Nat)
    (hp : p < l.count) (hshift : shift < 64) (hid : l.leaf p / 2^shift = i)
    (s : St) (h : Ready r (l.leaf p) s) (t : Digest) (ht : target s = lanes t)
    (tag : UInt8) (htag : tag = l.nodeTag i) (st : Nat) (hst : st = if i < l.count then 0 else 2)
    (miss : l.Missing r i t) :
    rd (semXIR (crTape c π L) (l.fetch shift tag st r.base r.slot) s).M crOk = 0 := by
  subst tag st
  let I := crTape c π L
  let a := l.address shift (l.nodeTag i)
  have wf := (address_static l shift (l.nodeTag i) 0).1
  have high := hframe I a s (by simp +decide [a,address,Lo,Prim.dst,crK,rHdr,regs])
  have fr : ∀ r ∈ [crSep,rQ0,rQ1,rQ2,rQ3], rd (semXIR I a s).M r = rd s.M r := by
    intro r hr
    apply frame I a s wf h.inv
    · exact (by decide : ∀ z ∈ [crSep,rQ0,rQ1,rQ2,rQ3], z < regs) r hr
    · apply (address_static l shift (l.nodeTag i) 0).2.2.2.2.2
      · exact (by decide : ∀ z ∈ [crSep,rQ0,rQ1,rQ2,rQ3], z ≠ crK) r hr
      · exact (by decide : ∀ z ∈ [crSep,rQ0,rQ1,rQ2,rQ3], z ≠ rHdr) r hr
  have hh := address_sem l I s h.inv p shift hp hshift h.position
  dsimp only at hh
  rw [hid] at hh
  let st := if i < l.count then 0 else 2
  have bound : st ≤ 2 := by unfold st; split <;> decide
  have res := (packed_lookup_cases r.hb r.hb' r.hp r.hs r.hs' r.dom r.sorted st bound
      _ r.cutoff r.hc (semXIR I a s) (inv_sem I wf h.inv) ((high _ r.hs).trans h.ptr)
      ((fr crSep (by simp)).trans h.sep) hh (fun x hx =>
        (high (r.base+x) (r.hb.trans (Nat.le_add_right ..))).trans (h.ix x hx)) t
      (by rw [fr rQ0 (by simp),fr rQ1 (by simp),fr rQ2 (by simp),fr rQ3 (by simp)]; exact ht)).1 miss
  let v := semXIR I (l.seek shift (l.nodeTag i) st r.base r.slot) s
  have hv : Inv v.M := inv_sem I (seek_static l shift _ st r.base r.slot 0).1 h.inv
  have hfd : rd v.M rFd = 0 := by unfold v seek; rw [semXIR_seq]; exact res
  rw [fetch,semXIR_seq,semXIR_ite,hfd,ite_eq_left rfl]
  change rd (semXIR I (.blk [.const crOk 0]) v).M crOk = 0
  rw [kc_blk_rd (by simp [Prim.dst,crOk]) I v hv.1]
  simp [kcEval,kcStep,upd]

theorem fetch_zero (l : Layer) (I : Array Word) (s : St) (hs : Inv s.M)
    (hz : rd s.M crOk = 0) (shift : Nat) (tag : UInt8) (st b slot : Nat) :
    rd (semXIR I (l.fetch shift tag st b slot) s).M crOk = 0 := by
  let v := semXIR I (l.seek shift tag st b slot) s
  have wf := (seek_static l shift tag st b slot 0).1
  have hv : Inv v.M := inv_sem I wf hs
  have keep : rd v.M crOk = 0 := by
    refine (frame I _ s wf hs crOk (by decide) ?_).trans hz
    exact not_or.mpr ⟨(address_static l shift tag 0).2.2.2.2.2 _ (by decide) (by decide),
      nw_lookMchgDyn _ _ _ (by decide) (by decide) (by decide)⟩
  rw [fetch,semXIR_seq,semXIR_ite]
  split
  · change rd (semXIR I (.blk [.const crOk 0]) v).M crOk = 0
    rw [kc_blk_rd (by simp [Prim.dst,crOk]) I v hv.1]
    simp [kcEval,kcStep,upd]
  · exact (frame I _ v cr_wf_get hv crOk (by decide) (by simp +decide [crGet,Writes,Prim.dst])).trans keep

end Packed674.Layer

end ScopePackedMiss

section ScopePackedIndex


namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm.Bip

-- Keep the sorted address table above all polynomial scratch memory.
def logIndex : XIR := .seq dynPLIR (idxIR4TDyn XB.mem6B pLSlot)

theorem index_run (c : Digest) (π : Proof) (L : Log) (s : St)
    (hp : π.size ≤ 8 * outCap) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64) (hInv : Inv s.M)
    (hMem : XB.mem6B + mpwX * (extractorInput c π L).length ≤ s.M.size) :
    let I := (extractorInput c π L).toArray
    BoundsOk I (extractorInput c π L).length logIndex s ∧
    SortedT4 (posL π.size) I L
      (fun a => rd (semXIR I logIndex s).M (XB.mem6B + a)) := by
  let I := (extractorInput c π L).toArray
  have hπ7 : π.size + 7 < 2 ^ 64 := by unfold outCap at hp; omega
  have hpL60 : posL π.size ≤ 2^60 := by unfold posL; unfold outCap at hp; omega
  have hI4 : I.getD 4 0 = toWord π.size := by rw [getD_toArray, tape_getD4]
  have hpB : pLSlot < XB.mem6B := by decide
  obtain ⟨hM0,hz0,_,hPL0⟩ := dynPLIR_sem I s hInv (by omega) hπ7 hI4
  let s0 := semXIR I dynPLIR s
  have hPL : rd s0.M pLSlot = toWord (posL π.size) := by simpa [s0] using hPL0 pLSlot (by decide)
  have hlog := log_le_input c π L
  have hsz : XB.mem6B + L.length + L.length ≤ s0.M.size := by
    unfold s0; rw [hz0]; unfold mpwX at hMem; omega
  obtain ⟨he,hb⟩ := idxIR4TDyn_eq_and_bounds (bX := XB.mem6B) (pLAddr := pLSlot)
    (pL := posL π.size) (by decide) hpB (by decide) hpL60 c π L rfl hq ht s0 hM0 hsz hPL
  refine ⟨⟨boundsOk_of_noLoopT' noLoop_dynPLIR _,hb⟩,?_⟩
  dsimp only [logIndex,semXIR_seq]
  rw [he]
  exact idxIR4T_sorted (by decide) (by decide) hpL60 c π L rfl hq ht s0 hM0 hsz

theorem index_safe : SafeStage logIndex :=
  ⟨⟨wf_dynPLIR,wf_idxIR4TDyn _ _⟩,fun c π L s hp hq ht hs hz =>
    (index_run c π L s hp hq ht hs hz).1⟩

theorem index_static (t : Nat) :
    sizeIR logIndex ≤ 824 ∧ hasOut logIndex = false ∧ cost logIndex t ≤ 2751 + 7600*t := by
  have h := cost_idxIR4TDyn XB.mem6B pLSlot t
  have a := sizeIR_idxIR4TDyn_le XB.mem6B pLSlot
  simp only [logIndex,sizeIR,sizeIR_dynPLIR,hasOut,hasOut_dynPLIR,hasOut_idxIR4TDyn,
    Bool.or_self,cost,cost_dynPLIR]
  refine ⟨?_,trivial,?_⟩ <;> omega
end Packed674.Machine

namespace Packed674.Machine
open RecursionFast Lvm.X Lvm6
open scoped NNReal

-- The last layer is decoded first. Build the sorted log once there.
def indexedIngest (loadRows : Fin 3 → XIR) (i : Fin 3) : XIR :=
  if i = 2 then .seq logIndex (loadRows i) else loadRows i

def indexed (loadRows : Fin 3 → XIR) (finish : XIR) : XIR :=
  pipeline (indexedIngest loadRows) finish

theorem certificate_of_indexed (loadRows : Fin 3 → XIR) (finish : XIR)
    (hi : ∀ i, SafeStage (loadRows i)) (hf : SafeStage finish)
    (ho : ∀ i, hasOut (loadRows i) = false) (hout : ∀ t, outs finish t ≤ outCap)
    (hz : sizeIR (loadRows 0) + sizeIR (loadRows 1) + sizeIR (loadRows 2) + sizeIR finish ≤ 753292)
    (hc : ∀ t, cost (loadRows 0) t + cost (loadRows 1) t + cost (loadRows 2) t + cost finish t ≤
      272981392768776 + 309*t)
    (pot : Digest → Log → ℝ≥0) (law : ∀ vk, TerminalLaw (pot vk))
    (extract : ∀ vk, TerminalExtraction (indexed loadRows finish) (pot vk) vk) :
    CertificateR XB.declared6B (candidate (indexed loadRows finish)) := by
  refine certificate_of_pipeline (indexedIngest loadRows) finish ?_ hf ?_ hout ?_ ?_ pot law extract
  · intro i
    unfold indexedIngest
    split
    · exact index_safe.seq (hi i)
    · exact hi i
  · intro i
    unfold indexedIngest
    split <;> simp only [hasOut,(index_static 0).2.1,ho,Bool.or_self]
  · have := (index_static 0).1
    simp only [indexedIngest,show (0 : Fin 3) ≠ 2 by decide,show (1 : Fin 3) ≠ 2 by decide,
      ↓reduceIte,sizeIR]
    omega
  · intro t
    have := (index_static t).2.2
    have h := hc t
    simp only [indexedIngest,show (0 : Fin 3) ≠ 2 by decide,show (1 : Fin 3) ≠ 2 by decide,
      ↓reduceIte,cost]
    omega
end Packed674.Machine

end ScopePackedIndex
