import LvmE2VKS
import LvmKeccakCaller

-- Lvm6KsHLink.lean
section
set_option autoImplicit false
namespace Lvm6.KsH
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front (Doomed Stable)
open Lvm.E2V
open Lvm.KG (SpongeLink ksMsg ksSplitN)
open Lvm.ASM (εS)
open Finset
open scoped ENNReal
def msgH (hh xl:ℕ) (M:ℕ→ℕ→ℕ→K) (X:ℕ→ℕ→K) (k l:ℕ):K :=
  if k % 2 ^ hh < ksSplitN hh xl then M (k / 2 ^ hh) (k % 2 ^ hh) l
  else X (k % 2 ^ hh - ksSplitN hh xl + 2 ^ xl * (k / 2 ^ hh)) l
def selXHF {F:Type} [Field F] (hh xl:ℕ) (pt:List F):F:=selXF xl (pt.take hh)
def ksLinkProgB (hh:ℕ):VerifierProgram (List E2):=e2Samples gC1 (hh + 1 + 5)
def LinkSumB (hh xl:ℕ) (rows:List ℕ) (ks:ℕ→K) (Y:ℕ→ℕ→K) (M:ℕ→ℕ→ℕ→K) (X:ℕ→ℕ→K)
    (kc:List E2):Prop :=
  (∑ l∈range 25,eqAtF (kc.drop (hh + 1)) l *
      ∑ k∈range (2 ^ (hh + 1)),scKF rows (kc.take (hh + 1)) k * kF (Y k l)) +
    (∑ l∈range 25,eqAtF (kc.drop (hh + 1)) l *
      stepMleF (hh + 1) (kc.take (hh + 1)) (fun x ↦ ks (x + 2 ^ (hh + 1) * l))) +
    (∑ l∈range 17,eqAtF (kc.drop (hh + 1)) l * ∑ t∈range 2,eqAtF [(kc.take (hh + 1)).getD hh 0] t *
      ∑ x∈range (ksSplitN hh xl),eqAtF ((kc.take (hh + 1)).take hh) x * kF (M t x l)) +
    selXHF hh xl (kc.take (hh + 1)) * ∑ l∈range 17,eqAtF (kc.drop (hh + 1)) l *
      stepMleF (xl + 1) ((kc.take (hh + 1)).take xl ++ [(kc.take (hh + 1)).getD hh 0]) (fun j ↦ X j l)=0
section Alg
variable {F:Type} [Field F] [Algebra K F]
omit [Algebra K F] in
theorem eqAtF_cat (a b:List F) {u:ℕ} (hu:u < 2 ^ a.length) (v:ℕ) :
    eqAtF (a ++ b) (u + 2 ^ a.length * v)=eqAtF a u * eqAtF b v:=by
  rw [eqAtF_append,eqAtF_mod a (u + _),Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hu,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt hu,zero_add]
theorem half_mle (hh xl:ℕ) (hxl:xl≤hh) (M:ℕ→ℕ→ℕ→K) (X:ℕ→ℕ→K) (l t:ℕ)
    {a:List F} (ha:a.length=hh) :
    ∑ x∈range (2 ^ hh),eqAtF a x * kF (msgH hh xl M X (x + 2 ^ hh * t) l) =
      ∑ x∈range (ksSplitN hh xl),eqAtF a x * kF (M t x l) +
        selXF xl a * ∑ j∈range (2 ^ xl),eqAtF (a.take xl) j * kF (X (j + 2 ^ xl * t) l):=by
  rw [show range (2 ^ hh)=range (ksSplitN hh xl + 2 ^ xl) by rw [Lvm.KG.ksSplitN_add hxl],
    Finset.sum_range_add,Finset.mul_sum]
  have hp:0 < 2 ^ hh:=Nat.two_pow_pos hh
  have hs:=Lvm.KG.ksSplitN_add hxl
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx':=Finset.mem_range.1 hx
    have hle:ksSplitN hh xl≤2 ^ hh:=by rw [← hs]; exact Nat.le_add_right _ _
    have hlt:x < 2 ^ hh:=lt_of_lt_of_le hx' hle
    simp only [msgH,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hlt,Nat.add_mul_div_left _ _ hp,
      Nat.div_eq_of_lt hlt,zero_add,if_pos hx']
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj':=Finset.mem_range.1 hj
    have hlt:ksSplitN hh xl + j < 2 ^ hh:=by rw [← hs]; exact Nat.add_lt_add_left hj' _
    simp only [msgH,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hlt,Nat.add_mul_div_left _ _ hp,
      Nat.div_eq_of_lt hlt,zero_add,if_neg (show ¬ ksSplitN hh xl + j < ksSplitN hh xl by omega),
      Nat.add_sub_cancel_left,eqAtF_split hxl ha hj']
    ring
theorem xhalves_mle (xl:ℕ) (X:ℕ→K) {b:List F} (hb:b.length=xl) (c:F) :
    ∑ t∈range 2,eqAtF [c] t * ∑ j∈range (2 ^ xl),eqAtF b j * kF (X (j + 2 ^ xl * t)) =
      stepMleF (xl + 1) (b ++ [c]) X:=by
  unfold stepMleF
  rw [pow_succ,mul_two,Finset.sum_range_add,Finset.sum_range_succ,Finset.sum_range_succ,
    Finset.sum_range_zero,zero_add,Finset.mul_sum,Finset.mul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j hj ↦ ?_) (Finset.sum_congr rfl fun j hj ↦ ?_)
  · have hj':j < 2 ^ b.length:=by rw [hb]; exact Finset.mem_range.1 hj
    have h:=eqAtF_cat b [c] hj' 0
    rw [mul_zero,add_zero] at h
    rw [h]; ring
  · have hj':j < 2 ^ b.length:=by rw [hb]; exact Finset.mem_range.1 hj
    have h:=eqAtF_cat b [c] hj' 1
    rw [mul_one,hb] at h
    rw [add_comm (2 ^ xl) j,h,mul_one]; ring
theorem msgH_mle (hh xl:ℕ) (hxl:xl≤hh) (M:ℕ→ℕ→ℕ→K) (X:ℕ→ℕ→K) (l:ℕ)
    {pt:List F} (hpt:pt.length=hh + 1) :
    stepMleF (hh + 1) pt (fun k ↦ msgH hh xl M X k l) =
      ∑ t∈range 2,eqAtF [pt.getD hh 0] t *
          ∑ x∈range (ksSplitN hh xl),eqAtF (pt.take hh) x * kF (M t x l) +
        selXHF hh xl pt * stepMleF (xl + 1) (pt.take xl ++ [pt.getD hh 0]) (fun j ↦ X j l):=by
  have ha:(pt.take hh).length=hh:=by simp [hpt]
  have hsplit:pt=pt.take hh ++ [pt.getD hh 0]:=by
    conv_lhs => rw [← List.take_append_drop hh pt]
    rw [List.drop_eq_getElem_cons (by omega),List.drop_of_length_le (by omega),
      List.getD_eq_getElem _ _ (by omega)]
  have htk:pt.take xl=(pt.take hh).take xl:=by rw [List.take_take,min_eq_left hxl]
  rw [← xhalves_mle xl (fun j ↦ X j l) (by simp [hpt]; omega) (pt.getD hh 0),selXHF,Finset.mul_sum]
  unfold stepMleF
  rw [pow_succ,mul_two,Finset.sum_range_add,Finset.sum_range_succ,Finset.sum_range_succ,
    Finset.sum_range_zero,zero_add]
  have e0 : ∀ x∈range (2 ^ hh),eqAtF pt x * kF (msgH hh xl M X x l) =
      eqAtF [pt.getD hh 0] 0 * (eqAtF (pt.take hh) x * kF (msgH hh xl M X (x + 2 ^ hh * 0) l)):=by
    intro x hx
    have hx':x < 2 ^ (pt.take hh).length:=by rw [ha]; exact Finset.mem_range.1 hx
    conv_lhs => rw [hsplit]
    have h:=eqAtF_cat (pt.take hh) [pt.getD hh 0] hx' 0
    rw [mul_zero,add_zero] at h
    rw [h,mul_zero,add_zero]; ring
  have e1 : ∀ x∈range (2 ^ hh),eqAtF pt (2 ^ hh + x) * kF (msgH hh xl M X (2 ^ hh + x) l) =
      eqAtF [pt.getD hh 0] 1 * (eqAtF (pt.take hh) x * kF (msgH hh xl M X (x + 2 ^ hh * 1) l)):=by
    intro x hx
    have hx':x < 2 ^ (pt.take hh).length:=by rw [ha]; exact Finset.mem_range.1 hx
    conv_lhs => rw [hsplit]
    have h:=eqAtF_cat (pt.take hh) [pt.getD hh 0] hx' 1
    rw [mul_one,ha] at h
    rw [add_comm (2 ^ hh) x,h,mul_one]; ring
  rw [Finset.sum_congr rfl e0,Finset.sum_congr rfl e1,← Finset.mul_sum,← Finset.mul_sum,
    half_mle hh xl hxl M X l 0 ha,half_mle hh xl hxl M X l 1 ha,htk]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,mul_zero,add_zero,mul_one]
  ring
end Alg
theorem ksSplitN_self (hk:ℕ):ksSplitN hk hk=0:=by simp [ksSplitN]
theorem ksMsg_self (hk:ℕ) (M T:ℕ→ℕ→K):ksMsg (ksSplitN hk hk) M T=T:=by
  funext i l; simp [ksMsg,ksSplitN_self]
theorem zero_of_linkSum (hh xl:ℕ) (hxl:xl≤hh) (rows:List ℕ) (h0:0∉rows)
    (hrows : ∀ i∈rows,i < 2 ^ (hh + 1)) (ks:ℕ→K) (Y:ℕ→ℕ→K) (M:ℕ→ℕ→ℕ→K)
    (X:ℕ→ℕ→K) {kc:List E2} (hc:kc.length=hh + 1 + 5)
    (hs:LinkSumB hh xl rows ks Y M X kc) :
    ZeroOnF (ksDeltaF (hh + 1) (hh + 1) rows ks Y (fun _ _ ↦ 0) (msgH hh xl M X)) kc (hh + 1 + 5):=by
  have hr:(kc.take (hh + 1)).length=hh + 1:=by simp [hc]
  have hl:(kc.drop (hh + 1)).length=5:=by simp [hc]
  unfold LinkSumB at hs
  set ρ:=kc.take (hh + 1) with hρ
  set lm:=kc.drop (hh + 1) with hlm
  rw [zeroOnF_full _ hc]
  have hsplit:kc=ρ ++ lm:=(List.take_append_drop (hh + 1) kc).symm
  have e1 : ∑ w∈range (2 ^ (hh + 1 + 5)),eqAtF kc w *
      ksDeltaF (hh + 1) (hh + 1) rows ks Y (fun _ _ ↦ 0) (msgH hh xl M X) w =
      ∑ x∈range (2 ^ (hh + 1)),eqAtF ρ x * (inOmF (hh + 1) ks lm x +
        (if x∈rows then yOmF Y lm (x - 1) else 0) +
        msgOmF (hh + 1) (hh + 1) (fun _ _ ↦ 0) (msgH hh xl M X) lm x):=by
    conv_lhs => rw [hsplit]
    rw [show hh + 1 + 5=hh + 1 + lm.length by rw [hl],col_splitF hr]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [← ksDeltaF_row (hh + 1) (hh + 1) rows ks Y _ _ lm hl (Finset.mem_range.1 hx),Finset.mul_sum]
    exact Finset.sum_congr rfl fun o _ ↦ by ring
  rw [e1]
  have hp:=Nat.two_pow_pos (hh + 1)
  obtain ⟨Mk,hMk⟩ : ∃ Mk,2 ^ (hh + 1)=Mk + 1:=⟨2 ^ (hh + 1) - 1,by omega⟩
  have hsc : ∑ u∈range (2 ^ (hh + 1)),scKF rows ρ u * yOmF Y lm u =
      ∑ x∈range (2 ^ (hh + 1)),eqAtF ρ x * (if x∈rows then yOmF Y lm (x - 1) else 0):=by
    rw [hMk,Finset.sum_range_succ,Finset.sum_range_succ']
    have hlast:Mk + 1∉rows:=fun hm ↦ by have:=hrows _ hm; omega
    simp only [scKF,hlast,ite_false,zero_mul,add_zero,h0,mul_zero,Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs <;> simp
  have hY : ∑ x∈range (2 ^ (hh + 1)),eqAtF ρ x * (if x∈rows then yOmF Y lm (x - 1) else 0) =
      ∑ l∈range 25,eqAtF lm l * ∑ k∈range (2 ^ (hh + 1)),scKF rows ρ k * kF (Y k l):=by
    rw [← hsc]
    simp only [yOmF,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hin : ∑ x∈range (2 ^ (hh + 1)),eqAtF ρ x * inOmF (hh + 1) ks lm x =
      ∑ l∈range 25,eqAtF lm l * stepMleF (hh + 1) ρ (fun x ↦ ks (x + 2 ^ (hh + 1) * l)):=by
    simp only [inOmF,stepMleF,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hmsg : ∑ x∈range (2 ^ (hh + 1)),eqAtF ρ x *
      msgOmF (hh + 1) (hh + 1) (fun _ _ ↦ 0) (msgH hh xl M X) lm x =
      ∑ l∈range 17,eqAtF lm l * stepMleF (hh + 1) ρ (fun x ↦ msgH hh xl M X x l):=by
    simp only [msgOmF,ksMsg_self,stepMleF,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have key : ∑ l∈range 17,eqAtF lm l * stepMleF (hh + 1) ρ (fun x ↦ msgH hh xl M X x l) =
      (∑ l∈range 17,eqAtF lm l * ∑ t∈range 2,eqAtF [ρ.getD hh 0] t *
        ∑ x∈range (ksSplitN hh xl),eqAtF (ρ.take hh) x * kF (M t x l)) +
      selXHF hh xl ρ * ∑ l∈range 17,eqAtF lm l *
        stepMleF (xl + 1) (ρ.take xl ++ [ρ.getD hh 0]) (fun j ↦ X j l):=by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [msgH_mle hh xl hxl M X l hr]; ring
  simp only [mul_add,Finset.sum_add_distrib]
  rw [hin,hY,hmsg,key]
  linear_combination hs
variable {β:Type} {C:List Ev→Set β} [Finite β]
theorem ksLinkSpecB (hst:Stable C) (hcard : ∀ h,(C h).ncard≤1) (hh xl:ℕ)
    (hxl:xl≤hh) (rows:List ℕ) (hrows : ∀ i∈rows,1≤ i∧i < 2 ^ (hh + 1)) (ks:β→ℕ→K)
    (Y:β→ℕ→ℕ→K) (M:β→ℕ→ℕ→ℕ→K) (X:β→ℕ→ℕ→K) (R:β→Prop) :
    Nonempty (Spec (ksLinkProgB hh)
      (Doomed C (fun q ↦ SpongeLink (hh + 1) rows (ks q) (Y q) (msgH hh xl (M q) (X q))∧R q))
      (fun kc hist ↦ kc.length=hh + 1 + 5∧Doomed C (fun q ↦
        LinkSumB hh xl rows (ks q) (Y q) (M q) (X q) kc∧R q) hist)
      εS 0 0):=by
  let M0:β→ℕ→ℕ→K:=fun _ _ _ ↦ 0
  let T':β→ℕ→ℕ→K:=fun q ↦ msgH hh xl (M q) (X q)
  have h0:0∉rows:=fun h ↦ by have:=hrows 0 h; omega
  have hz1:((1:ℕ):ℝ≥0∞) * errG gC1 1 + 0≤εS:=by
    rw [add_zero,errG_grpEpsE]; exact table_arch7_εS.1
  exact ⟨(zeroSpecE2 (T:=0) hst hcard (g:=gC1) (by norm_num)
      (fun q ↦ ksDeltaF (hh + 1) (hh + 1) rows (ks q) (Y q) (M0 q) (T' q)) R (n:=hh + 1 + 5) (m:=(hh + 1) + 4)
      le_rfl hz1).mono
    (fun hist (hd:Doomed C (fun q ↦ SpongeLink (hh + 1) rows (ks q) (Y q)
        (msgH hh xl (M q) (X q))∧R q) hist) ↦ Doomed.mono hd fun q ⟨hz,hR⟩ ↦
      ⟨by have:=spongeLink_of_zeroF (hh + 1) (hh + 1) rows (ks q) (Y q) (M0 q) (T' q) hz
          rwa [ksMsg_self] at this,hR⟩)
    (fun kc _ ⟨hl,hd⟩ ↦ ⟨hl,Doomed.mono hd fun q ⟨hs,hR⟩ ↦
      ⟨zero_of_linkSum hh xl hxl rows h0 (fun i hi ↦ (hrows i hi).2) (ks q) (Y q) (M q) (X q) hl hs,hR⟩⟩)
    le_rfl le_rfl le_rfl⟩
end Lvm6.KsH
end

-- Lvm6KsHHalf.lean
section
set_option autoImplicit false
namespace Lvm6.KsH
open LeanVM.Parameters
open Lvm.KG (SpongeLink ksMsg ksSplitN)
def rowsH (hh:ℕ) (rows:List ℕ):List ℕ:=rows ++ rows.map (· + 2 ^ hh)
def ksHalf (hh t:ℕ) (ks:ℕ→K) (w:ℕ):K:=ks (w % 2 ^ hh + 2 ^ hh * t + 2 ^ (hh + 1) * (w / 2 ^ hh))
def yHalf (hh t:ℕ) (Y:ℕ→ℕ→K) (i l:ℕ):K:=Y (i + 2 ^ hh * t) l
def xHalf (xl t:ℕ) (X:ℕ→ℕ→K) (j l:ℕ):K:=X (j + 2 ^ xl * t) l
theorem mem_rowsH {hh:ℕ} {rows:List ℕ} (hr : ∀ i∈rows,1≤ i∧i < 2 ^ hh) {t i:ℕ} (ht:t < 2)
    (hi:i < 2 ^ hh):i + 2 ^ hh * t∈rowsH hh rows↔i∈rows:=by
  unfold rowsH
  rw [List.mem_append,List.mem_map]
  interval_cases t
  · simp only [mul_zero,add_zero]
    constructor
    · rintro (h | ⟨r,hr',he⟩)
      · exact h
      · have:=hr r hr'; omega
    · exact Or.inl
  · simp only [mul_one]
    constructor
    · rintro (h | ⟨r,hr',he⟩)
      · have:=hr _ h; omega
      · have:r=i:=by omega
        exact this ▸ hr'
    · exact fun h ↦ Or.inr ⟨i,h,rfl⟩
theorem spongeLink_half (hh xl:ℕ) (hxl:xl≤hh) (rows:List ℕ) (hr : ∀ i∈rows,1≤ i∧i < 2 ^ hh)
    (ks:ℕ→K) (Y:ℕ→ℕ→K) (M:ℕ→ℕ→ℕ→K) (X:ℕ→ℕ→K)
    (H:SpongeLink (hh + 1) (rowsH hh rows) ks Y (msgH hh xl M X)) (t:ℕ) (ht:t < 2) :
    SpongeLink hh rows (ksHalf hh t ks) (yHalf hh t Y) (ksMsg (ksSplitN hh xl) (M t) (xHalf xl t X)):=by
  intro i hi l hl
  have hp:0 < 2 ^ hh:=Nat.two_pow_pos hh
  have hi':i + 2 ^ hh * t < 2 ^ (hh + 1):=by
    rw [pow_succ]; interval_cases t <;> omega
  have e:=H (i + 2 ^ hh * t) hi' l hl
  have hks:ksHalf hh t ks (i + 2 ^ hh * l)=ks (i + 2 ^ hh * t + 2 ^ (hh + 1) * l):=by
    unfold ksHalf
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi,Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt hi,
      zero_add]
  rw [hks,e]
  congr 1
  · by_cases hm:i∈rows
    · have hm':i + 2 ^ hh * t∈rowsH hh rows:=(mem_rowsH hr ht hi).2 hm
      have h1:=(hr i hm).1
      rw [if_pos hm',if_pos hm,yHalf]
      congr 1; omega
    · have hm':i + 2 ^ hh * t∉rowsH hh rows:=fun h ↦ hm ((mem_rowsH hr ht hi).1 h)
      rw [if_neg hm',if_neg hm]
  · by_cases h17:l < 17
    · rw [if_pos h17,if_pos h17]
      unfold msgH ksMsg xHalf
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi,Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt hi,
        zero_add]
    · rw [if_neg h17,if_neg h17]
theorem inState_half (hh t:ℕ) (col:ℕ→K) {x:ℕ} (hx:x < 2 ^ hh) :
    LeanVM.Protocol.KeccakGkr.inState hh (ksHalf hh t col) 0 x=LeanVM.Protocol.KeccakGkr.inState (hh + 1) col 0 (x + 2 ^ hh * t):=by
  unfold LeanVM.Protocol.KeccakGkr.inState
  congr 1
  funext l
  unfold ksHalf
  have hp:0 < 2 ^ hh:=Nat.two_pow_pos hh
  rw [mul_zero,zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx,Nat.add_mul_div_left _ _ hp,
    Nat.div_eq_of_lt hx,zero_add]
theorem outRel_half (hh nt:ℕ) (col:ℕ→K) (Y:ℕ→ℕ→K) (H:Lvm.KG.OutRel (hh + 1) nt col Y) (t:ℕ)
    (ht:t < 2):Lvm.KG.OutRel hh nt (ksHalf hh t col) (fun l x ↦ Y l (x + 2 ^ hh * t)):=by
  intro l hl x hx
  have hx':x + 2 ^ hh * t < 2 ^ (hh + 1):=by
    rw [pow_succ]; interval_cases t <;> omega
  show Y l (x + 2 ^ hh * t)=_
  rw [inState_half hh t col hx]
  exact H l hl _ hx'
end Lvm6.KsH
end
