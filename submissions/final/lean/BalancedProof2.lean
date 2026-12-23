import BalancedProof1

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm.FS RecursionFast.PaperTheorem Finset
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

/-- At each fresh request the watched draw and the change in potential
share a single allowance. The draw may finish later in the log. -/
theorem retry_potential {α : Type} (P : Plan) (μ : Log → ℝ≥0) (rate : ℝ≥0)
    (drift : ∀ (L : Log) (q : ByteArray), L.length < logCap → μ L < 1 → q ∉ L.map Prod.fst →
      Deferred.density (P L q).accept + ((2 : ℝ≥0)^256)⁻¹ * (∑ a : Digest, μ (L ++ [(q,a)])) ≤
        μ L + rate) :
    ∀ (p : OProg α) (N : Nat) (L : Log),
    (∀ H, Consistent H L → (p.queries H).length ≤ N) → L.length + N ≤ logCap →
    prob (fun _ R => Hit P L.length R ∨ 1 ≤ μ R) p L ≤ μ L + N * rate
  | .ret _,_,L,_,_ => by
    have no : ¬ Hit P L.length L := by rintro ⟨i,hi,lt,_⟩; omega
    by_cases hμ : 1 ≤ μ L
    · exact (prob_le_one _ _ _).trans (hμ.trans (le_add_of_nonneg_right bot_le))
    · simp [prob,no,hμ]
  | .query _ _,0,_,h,_ => (bound_zero h).elim
  | .query q k,N+1,L,h,hl => by
    by_cases hμ : 1 ≤ μ L
    · exact (prob_le_one _ _ _).trans (hμ.trans (le_add_of_nonneg_right bot_le))
    cases he : L.find? (fun e => decide (e.1 = q)) with
    | some e =>
      rw [prob,he]
      exact (retry_potential P μ rate drift _ N L (bound_found he h) (by omega)).trans
        (by gcongr; omega)
    | none =>
      let C := fun (_ : α) R => Seen q (P L q).accept R
      let D := fun (_ : α) R => Hit P (L.length+1) R ∨ 1 ≤ μ R
      have splitHit : prob (fun _ R => Hit P L.length R ∨ 1 ≤ μ R) (.query q k) L ≤
          prob (fun x R => C x R ∨ D x R) (.query q k) L := by
        rw [prob,prob,he]
        apply mul_le_mul_of_nonneg_left _ bot_le
        apply sum_le_sum
        intro a _
        apply prefix_mono
        rintro _ R hp (hit|high)
        · exact (hit_split hp hit).imp_right Or.inl
        · exact Or.inr (Or.inr high)
      have nextBound : prob D (.query q k) L ≤
          ((2 : ℝ≥0)^256)⁻¹ * (∑ a : Digest, μ (L ++ [(q,a)])) + N * rate := by
        rw [prob,he]
        calc
          _ ≤ ((2 : ℝ≥0)^256)⁻¹ * ∑ a : Digest, (μ (L ++ [(q,a)]) + N * rate) := by
            apply mul_le_mul_of_nonneg_left _ bot_le
            apply sum_le_sum
            intro a _
            simpa only [D,List.length_append,List.length_singleton] using
              retry_potential P μ rate drift (k a) N (L ++ [(q,a)]) (bound_fresh he h a)
                (by simp only [List.length_append,List.length_singleton]; omega)
          _ = _ := by rw [sum_add_distrib,mul_add,avg_const]
      refine (splitHit.trans (prob_or_le C D _ _)).trans ?_
      refine (add_le_add (watched (.query q k) L q (P L q).accept
        (fun _ => find_none_fresh he)) nextBound).trans ?_
      rw [← add_assoc, Nat.cast_succ, add_mul, one_mul, add_comm ((N : ℝ≥0) * rate) rate,
        ← add_assoc]
      exact add_le_add (drift L q (by omega) (lt_of_not_ge hμ) (find_none_fresh he)) le_rfl

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open LeanVM.Parameters RecursionFast Lvm.FS Lvm.FS.Scheme Lvm.Bip
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section
open Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB Lvm6.BipBridge Lvm6.Cert
open Multiproof.SmallCaps (rawBytes answerFallbackBytes)
open Wire (probe balancedRecovery FallbackE balancedDecoder)

/-- The legacy branch descends through the full log. Its decoder output
is independent of the program used for smaller Balanced proofs. -/
theorem legacy_recovered (hg : V.guard6 = true) {vk c : Digest} {π : Proof} {L : Log}
    (hS : isS π = true) (hacc : (VSc6 vk c π).runLog L = some true)
    (hfb : ¬ FullBad L) (hp17 : ¬ BadP17 L) (hsum : legacySum hg vk L < 1) :
    ∃ w, Wire.FallbackE Wire.balancedRecovery c π L = some w ∧
      Rel (Wire.probe.acc vk) c w := by
  obtain ⟨hsz,run⟩ := VSc6_replays hg vk c π L hacc
  obtain ⟨x,h,hpre,hp,hr,ha,hBd,hBp,hDp⟩ :=
    p17_accept (legacyK hg vk) (legacy_tags hg vk) L c (π.extract 0 rawBytes) hfb hp17 hsum run
  have hok : (legacyScheme hg vk).ok c x = true := (Bool.and_eq_true _ _ |>.mp hpre).1
  have hR : Rel (probe.acc vk) c (ExtSpec6F (Whir.I6 P17) c x h) :=
    (legacyK hg vk).extract hok hr ha hBd hBp hDp
  change ExBip (schemeOf (prog6 (V.Φ6 V.base6 hg)) P17 vk) (fun _ => .tag228)
    (fun _ x h => (x,h)) c (π.extract 0 rawBytes) L = some (x,h) at hp
  by_cases hD : W.InDomW c π L
  · have hG : X.G6 (fun _ q => SP.SGood6 q)
        (fun x q => Ty.TGood6 (V.inst6 V.base6 hg x) q) x h := by
      have hD0 : (SI6G (V.phaseSpecs6 V.base6 hg) (V.openGood6 V.base6 hg) P17 vk x).D [] h := by
        by_contra hn
        exact hBd (Or.inl hn)
      exact (SI6G (V.phaseSpecs6 V.base6 hg) (V.openGood6 V.base6 hg) P17 vk x).post
        (VerifierProgram.reach_nil_iff.2 hr) ha hD0 rfl
    obtain ⟨hI,hO,hH⟩ := descendsD_fallback (V.phasesFollow6 V.base6 hg) (V.Φ6_whir V.base6 hg)
      hp hsz hD.2.1 hD.2.2 hfb hp17 hG
    exact ⟨_,ex6F_some_memB probe.acc balancedDecoder (Whir.I6 P17) hS hsz hD hp hI hO hH,hR⟩
  · have hk : hdrKey6C π = vk := (hdrKey6C_eq_fallback hsz).trans (hdrKey6_of_ExBip hp)
    have hprobe : probe.acc = accV Wire.branch := by
      apply acc_eq Wire.branch probe _ rfl
      rw [Wire.probe_verifier,VTw.VwithS_eq,VTw.VwithT_eq]
    unfold Wire.FallbackE EXU2C
    rw [if_pos hS,if_neg hD,hk]
    apply search_spec_acc _ ⟨_,hR⟩
    intro stmt proof hfit
    rw [hprobe] at hfit
    exact X.sFits_accV hfit

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open LeanVM.Parameters RecursionFast Lvm.FS Lvm.FS.Scheme Lvm.Bip
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section
open Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB Lvm6.BipBridge Lvm6.Cert
open Multiproof.SmallCaps (rawBytes answerFallbackBytes)
open Wire (probe balancedRecovery FallbackE balancedDecoder)

/-- Full digest failures are paid separately by MerkleBudget. -/
def legacyRisk (vk : Digest) (L : Log) : ℝ≥0 :=
  if hg : V.guard6 = true then
    if FullBad L then 0 else
    if BadP17 L ∨ CapHit Lvm6.offsF L then 1 else legacySum hg vk L
  else 0

theorem legacyRisk_nil (vk : Digest) : legacyRisk vk [] = 0 := by
  have hc : ¬ CapHit Lvm6.offsF [] := by simp [CapHit]
  simp [legacyRisk,not_badP17_nil,hc,legacySum,sumTP17]

theorem legacyRisk_failure {vk c : Digest} {π : Proof} {L : Log}
    (hS : isS π = true) (hacc : (VSc6 vk c π).runLog L = some true)
    (hfb : ¬ FullBad L)
    (hn : ¬ ∃ w, FallbackE balancedRecovery c π L = some w ∧ Rel (probe.acc vk) c w) :
    1 ≤ legacyRisk vk L := by
  by_cases hg : V.guard6 = true
  · rw [legacyRisk,dif_pos hg,ite_eq_right hfb]
    split
    · exact le_rfl
    · rename_i h
      exact le_of_not_gt fun hs => hn (legacy_recovered hg hS hacc hfb
        (fun hp => h (.inl hp)) hs)
  · rw [VSc6_off hg] at hacc
    simp [W.VSoff,OProg.runLog] at hacc

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm.FS RecursionFast.PaperTheorem Finset
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

/-- The watched draw is already present before the request charged by E. -/
def Later {n : Nat} (L : Log) (q : ByteArray) (A : Finset (Draw n)) (E : Plan) (R : Log) : Prop :=
  ∃ i, L.length ≤ i ∧ i ≤ R.length ∧ Seen q A (R.take i) ∧ Hit E i R

private theorem later_advance {n : Nat} {L R : Log} {q t : ByteArray} {d : Digest}
    {A : Finset (Draw (n+1))} {E : Plan} (fresh : Fresh q L)
    (hp : L ++ [(t,d)] <+: R) (h : Later L q A E R) :
    ∃ i, (L ++ [(t,d)]).length ≤ i ∧ i ≤ R.length ∧ L ++ [(t,d)] <+: R.take i ∧
      Seen q A (R.take i) ∧ Hit E i R := by
  obtain ⟨i,lo,hi,seen,hit⟩ := h
  obtain ⟨s,rfl⟩ := hp
  have lt : L.length < i := by
    refine lt_of_le_of_ne lo ?_
    rintro rfl
    rw [List.append_assoc,List.take_left] at seen
    obtain ⟨clean,x,_,recx⟩ := seen
    rw [Recorded] at recx
    exact fresh clean (List.mem_map.mpr ⟨_,recx.1,rfl⟩)
  have le : (L ++ [(t,d)]).length ≤ i := by simpa using lt
  refine ⟨i,le,hi,?_,seen,hit⟩
  have p := List.take_prefix (L ++ [(t,d)]).length (((L ++ [(t,d)]) ++ s).take i)
  rw [List.take_take,min_eq_left le,List.take_left] at p
  exact p

theorem watched_later {α : Type} (E : Plan) (eRate : ℝ≥0)
    (budget : ∀ L q, Deferred.density (E L q).accept ≤ eRate) :
    ∀ (p : OProg α) (N : Nat) (L : Log) (q : ByteArray) {n : Nat} (A : Finset (Draw n)),
    Fresh q L → (∀ H, Consistent H L → (p.queries H).length ≤ N) → L.length + N ≤ logCap →
    prob (fun _ R => Later L q A E R) p L ≤ Deferred.density A * (logCap * eRate)
  | .ret _,_,L,q,n,A,_,_,_ => by
    have no : ¬ Later L q A E L := by
      rintro ⟨i,lo,_,_,j,hj,lt,_⟩
      omega
    simp [prob,no]
  | .query _ _,0,_,_,_,_,_,h,_ => (bound_zero h).elim
  | .query t k,N+1,L,q,n,A,fresh,h,hl => by
    cases n with
    | zero =>
      by_cases ha : A.Nonempty
      · have hc : Fintype.card (Draw 0) = 1 := by rw [Fintype.card_fun,Fintype.card_fin,pow_zero]
        have one : 1 ≤ Deferred.density A := by
          rw [Deferred.density,hc,Nat.cast_one,div_one]
          exact_mod_cast (show 1 ≤ A.card from card_pos.mpr ha)
        refine le_trans (prob_mono (B' := fun _ R => Hit E L.length R) ?_ _ _) ?_
        · rintro _ R ⟨i,lo,_,_,j,hj,rest⟩
          exact ⟨j,lo.trans hj,rest⟩
        refine (retry_bound E eRate budget _ _ L h).trans ?_
        refine le_trans ?_ (le_mul_of_one_le_left bot_le one)
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) bot_le
      · rw [prob_eq_zero]
        · exact bot_le
        · rintro _ R ⟨_,_,_,⟨_,x,hx,_⟩,_⟩
          exact ha ⟨x,hx⟩
    | succ m =>
      cases he : L.find? (fun e => decide (e.1 = t)) with
      | some e =>
        rw [prob,he]
        exact watched_later E eRate budget (k e.2) N L q A fresh (bound_found he h) (by omega)
      | none =>
        rw [prob,he]
        have bound (d : Digest) : (L ++ [(t,d)]).length + N ≤ logCap := by
          simp only [List.length_append,List.length_singleton]
          omega
        by_cases eq : t = q
        · subst t
          rw [← section_density A,mul_assoc,Finset.sum_mul]
          apply mul_le_mul_of_nonneg_left _ bot_le
          apply sum_le_sum
          intro d _
          refine le_trans (prefix_mono ?_ (k d)) (watched_later E eRate budget (k d) N _
            (Wire.bytes d) (sectionAt A d) (fresh_next L q d) (bound_fresh he h d) (bound d))
          intro _ R hp hs
          obtain ⟨i,lo,hi,pre,seen,hit⟩ := later_advance fresh hp hs
          exact ⟨i,lo,hi,seen_next pre seen,hit⟩
        · apply avg_le
          intro d
          refine le_trans (prefix_mono ?_ (k d)) (watched_later E eRate budget (k d) N _
            q A (fresh_other fresh eq) (bound_fresh he h d) (bound d))
          intro _ R hp hs
          obtain ⟨i,lo,hi,_,seen,hit⟩ := later_advance fresh hp hs
          exact ⟨i,lo,hi,seen,hit⟩

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm.FS RecursionFast.PaperTheorem Finset
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

/-- The first request fixes both tests. Only the second test requires a
further hit after its draw is recorded. -/
def Paired (P M E : Plan) (start : Nat) (R : Log) : Prop :=
  ∃ i : Nat, start ≤ i ∧ ∃ hi : i < R.length,
    Seen R[i].1 (P (R.take i) R[i].1).accept R ∨
    Later (R.take i) R[i].1 (M (R.take i) R[i].1).accept E R

theorem paired_split {P M E : Plan} {L R : Log} {q : ByteArray} {d : Digest}
    (hp : L ++ [(q,d)] <+: R) (h : Paired P M E L.length R) :
    (Seen q (P L q).accept R ∨ Later L q (M L q).accept E R) ∨ Paired P M E (L.length+1) R := by
  obtain ⟨i,hi,lt,s⟩ := h
  rcases Nat.eq_or_lt_of_le hi with eq|gt
  · subst i
    obtain ⟨t,rfl⟩ := hp
    have e : (L ++ [(q,d)] ++ t)[L.length] = (q,d) := by
      rw [List.getElem_append_left (by simp),List.getElem_concat_length rfl]
    have et : (L ++ [(q,d)] ++ t).take L.length = L := by
      rw [List.append_assoc,List.take_left]
    rw [e,et] at s
    exact Or.inl s
  · exact Or.inr ⟨i,gt,lt,s⟩

/-- The primary draw, the paired event and the potential share one
allowance on each fresh request. -/
theorem retry_paired {α : Type} (P M E : Plan) (μ : Log → ℝ≥0) (rate eRate : ℝ≥0)
    (budget : ∀ L q, Deferred.density (E L q).accept ≤ eRate)
    (drift : ∀ (L : Log) (q : ByteArray), L.length < logCap → μ L < 1 → q ∉ L.map Prod.fst →
      (Deferred.density (P L q).accept + Deferred.density (M L q).accept * (logCap * eRate)) +
        ((2 : ℝ≥0)^256)⁻¹ * (∑ a : Digest, μ (L ++ [(q,a)])) ≤
        μ L + rate) :
    ∀ (p : OProg α) (N : Nat) (L : Log),
    (∀ H, Consistent H L → (p.queries H).length ≤ N) → L.length + N ≤ logCap →
    prob (fun _ R => Paired P M E L.length R ∨ 1 ≤ μ R) p L ≤ μ L + N * rate
  | .ret _,_,L,_,_ => by
    have no : ¬ Paired P M E L.length L := by rintro ⟨i,hi,lt,_⟩; omega
    by_cases hμ : 1 ≤ μ L
    · exact (prob_le_one _ _ _).trans (hμ.trans (le_add_of_nonneg_right bot_le))
    · simp [prob,no,hμ]
  | .query _ _,0,_,h,_ => (bound_zero h).elim
  | .query q k,N+1,L,h,hl => by
    by_cases hμ : 1 ≤ μ L
    · exact (prob_le_one _ _ _).trans (hμ.trans (le_add_of_nonneg_right bot_le))
    cases he : L.find? (fun e => decide (e.1 = q)) with
    | some e =>
      rw [prob,he]
      exact (retry_paired P M E μ rate eRate budget drift _ N L (bound_found he h) (by omega)).trans
        (by gcongr; omega)
    | none =>
      let A := fun (_ : α) R => Seen q (P L q).accept R
      let B := fun (_ : α) R => Later L q (M L q).accept E R
      let C := fun (x : α) R => A x R ∨ B x R
      let D := fun (_ : α) R => Paired P M E (L.length+1) R ∨ 1 ≤ μ R
      have splitHit : prob (fun _ R => Paired P M E L.length R ∨ 1 ≤ μ R) (.query q k) L ≤
          prob (fun x R => C x R ∨ D x R) (.query q k) L := by
        rw [prob,prob,he]
        apply mul_le_mul_of_nonneg_left _ bot_le
        apply sum_le_sum
        intro a _
        apply prefix_mono
        rintro _ R hp (hit|high)
        · exact (paired_split hp hit).imp_right Or.inl
        · exact Or.inr (Or.inr high)
      have nextBound : prob D (.query q k) L ≤
          ((2 : ℝ≥0)^256)⁻¹ * (∑ a : Digest, μ (L ++ [(q,a)])) + N * rate := by
        rw [prob,he]
        calc
          _ ≤ ((2 : ℝ≥0)^256)⁻¹ * ∑ a : Digest, (μ (L ++ [(q,a)]) + N * rate) := by
            apply mul_le_mul_of_nonneg_left _ bot_le
            apply sum_le_sum
            intro a _
            simpa only [D,List.length_append,List.length_singleton] using
              retry_paired P M E μ rate eRate budget drift (k a) N (L ++ [(q,a)]) (bound_fresh he h a)
                (by simp only [List.length_append,List.length_singleton]; omega)
          _ = _ := by rw [sum_add_distrib,mul_add,avg_const]
      refine (splitHit.trans (prob_or_le C D _ _)).trans ?_
      have fresh : Fresh q L := fun _ => find_none_fresh he
      have current := (prob_or_le A B (.query q k) L).trans (add_le_add
        (watched (.query q k) L q (P L q).accept fresh)
        (watched_later E eRate budget (.query q k) (N+1) L q (M L q).accept fresh h hl))
      refine (add_le_add current nextBound).trans ?_
      rw [← add_assoc, Nat.cast_succ, add_mul, one_mul, add_comm ((N : ℝ≥0) * rate) rate,
        ← add_assoc]
      exact add_le_add (drift L q (by omega) (lt_of_not_ge hμ) (find_none_fresh he)) le_rfl

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm.FS Lvm.X RecursionFast.PaperTheorem Finset Deferred Table
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

structure PairedPlan (vk : Digest) where
  small : SmallExcess
  μ : Assignment keys → Log → ℝ≥0
  initial : ∀ u, μ u [] = 0
  plan : Assignment keys → Plan
  moderate : Assignment keys → Plan
  emergency : Assignment keys → Plan
  eRate : Assignment keys → ℝ≥0
  emergencyBound : ∀ u, ¬ crowded u → DensePruning.Good u → ∀ R q,
    density (emergency u R q).accept ≤ eRate u
  bound : ∀ u, ¬ crowded u → DensePruning.Good u → ∀ (R : Log) (q : ByteArray),
    R.length < logCap → μ u R < 1 → q ∉ R.map Prod.fst →
    (density (plan u R q).accept +
      density (moderate u R q).accept * (logCap * eRate u)) + ((2 : ℝ≥0)^256)⁻¹ * (∑ a : Digest, μ u (R ++ [(q,a)])) ≤
      μ u R + (allowance u + 1 / 2^139)
  covers : ∀ (y : Digest × Proof) L u, Failure vk y.1 y.2 L (projected L u) →
    ¬ crowded (complete L u) → DensePruning.Good (complete L u) →
    (Paired (plan (complete L u)) (moderate (complete L u)) (emergency (complete L u)) 0 (rest keys L) ∨ 1 ≤ μ (complete L u) (rest keys L)) ∨ Hit (DensePruning.attempt DensePruning.source (complete L u)) 0 (rest keys L)

variable {vk : Digest}

def pairedAssessed (J : PairedPlan vk) (u : Assignment keys) (_ : Digest × Proof) (R : Log) : Prop :=
  1 ≤ paid u ∨ (Paired (J.plan u) (J.moderate u) (J.emergency u) 0 R ∨ 1 ≤ J.μ u R) ∨ Hit (DensePruning.attempt DensePruning.source u) 0 R

theorem pairedAssessed_cover (J : PairedPlan vk) (y : Digest × Proof) (L : Log) (u : Assignment keys)
    (h : Failure vk y.1 y.2 L (projected L u)) : pairedAssessed J (complete L u) y (rest keys L) := by
  apply or_iff_not_imp_left.mpr
  intro hn
  obtain ⟨hc,hp⟩ := paid_good hn
  exact J.covers y L u h hc hp

theorem paired_charge (J : PairedPlan vk) (y : Digest × Proof) (L : Log) :
    (Fintype.card (Assignment keys) : ℝ≥0) * loss vk y L ≤ total (pairedAssessed J) y L := by
  have hp : 0 < (Fintype.card (Assignment keys) : ℝ≥0) := by exact_mod_cast Fintype.card_pos
  rw [loss_projection,mul_comm,div_mul_cancel₀ _ hp.ne']
  apply sum_le_sum
  intro u _
  split
  next h => exact le_of_eq (ite_eq_left (show pairedAssessed J _ y _ from pairedAssessed_cover J y L u h)).symm
  next => exact bot_le

theorem paired_bound (J : PairedPlan vk) (p : OProg (Digest × Proof)) (N : Nat)
    (capN : N ≤ logCap) (pos : 1 ≤ N) (queries : ∀ H, (p.queries H).length ≤ N) :
    payoff (loss vk) p [] ≤ N * foldRate := by
  have per (u : Assignment keys) : prob (pairedAssessed J u) (frozen u p) [] ≤ N * paid u := by
    by_cases h : 1 ≤ paid u
    · exact (prob_le_one _ _ _).trans (one_le_mul_of_one_le_of_one_le (by exact_mod_cast pos) h)
    obtain ⟨hc,cap⟩ := paid_good h
    let B := fun (_ : Digest × Proof) R => (Paired (J.plan u) (J.moderate u) (J.emergency u) 0 R ∨ 1 ≤ J.μ u R)
    let C := fun (_ : Digest × Proof) R => Hit (DensePruning.attempt DensePruning.source u) 0 R
    refine le_trans (prob_mono (B' := fun x R => B x R ∨ C x R)
      (fun _ _ hx => Or.resolve_left hx h) _ _) ?_
    refine le_trans (prob_or_le B C _ _) ?_
    have e : paid u = (allowance u + 1 / 2^139) + 1 / 2^168 := by simp [paid,charge,hc,excess,cap]
    rw [e,mul_add]
    have main := retry_paired _ _ _ _ _ _ (J.emergencyBound u hc cap) (J.bound u hc cap) (frozen u p) N []
      (fun H _ => (frozen_queries u H p).trans (queries _)) (by simpa using capN)
    rw [J.initial,zero_add] at main
    exact add_le_add main
      (retry_bound _ _ (DensePruning.rate DensePruning.source u) _ N []
      (fun H _ => (frozen_queries u H p).trans (queries _)))
  have hp : 0 < (Fintype.card (Assignment keys) : ℝ≥0) := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left _ hp
  refine le_trans (scale_mono _ _ _ (paired_charge J) p []) ?_
  rw [coupling]
  have eq (u : Assignment keys) : complete [] u = u := by funext i; rfl
  simp only [eq,rest,List.filter_nil]
  refine le_trans (sum_le_sum (fun u _ => per u)) ?_
  rw [← Finset.mul_sum,mul_left_comm (Fintype.card (Assignment keys) : ℝ≥0)]
  exact mul_le_mul_of_nonneg_left (paid_avg J.small) bot_le

theorem erased_of_paired (plans : ∀ vk, Nonempty (PairedPlan vk)) : FoldErasedBound := by
  intro vk A Q ha hQ
  obtain ⟨J⟩ := plans vk
  rw [← Nat.cast_add]
  apply paired_bound J _ _ hQ
  · have h : 1 ≤ Wire.probe.qV := by decide
    omega
  · intro H
    rw [RecursionFast.OProg.queries_bind,RecursionFast.OProg.queries_bind,List.length_append,List.length_append]
    exact Nat.add_le_add (ha H) (Wire.queries_probe H vk _ _)

theorem certificate_of_paired (plans : ∀ vk, Nonempty (PairedPlan vk)) :
    CertificateR XB.declared6B Wire.balanced :=
  certificate_of_fold_bound (erased_of_paired plans)

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open LeanVM.Parameters RecursionFast Lvm.FS Lvm.FS.Scheme Lvm.Bip
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section
open Table (rest)

def p17Index (L : Log) (i : Nat) := (rest keys (L.take i)).length

theorem p17_get {L : Log} {i : Nat} {e : ByteArray × Digest}
    (hi : L[i]? = some e) (keep : e.1 ∉ keys) :
    (rest keys L)[p17Index L i]? = some e := by
  obtain ⟨bound,rfl⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨j,hj,he,hpre⟩ := rest_index L i bound keep
  have eq : p17Index L i = j := by
    rw [p17Index,← hpre,List.length_take,min_eq_left hj.le]
  rw [eq,List.getElem?_eq_getElem hj,he]

theorem p17_lt {L : Log} {i j : Nat} {e : ByteArray × Digest}
    (hi : L[i]? = some e) (keep : e.1 ∉ keys) (lt : i < j) :
    p17Index L i < p17Index L j := by
  have hi' : (L.take j)[i]? = some e := by rw [List.getElem?_take_of_lt lt,hi]
  have h := (List.getElem?_eq_some_iff.mp (p17_get hi' keep)).1
  rwa [p17Index,List.take_take,min_eq_left lt.le] at h

theorem p17_projected (L : Log) (v : Digest) :
    findProjected0 (rest keys L) v = findProjected0 L v := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    unfold findProjected0 rest at *
    by_cases h : e.1 ∈ keys
    · have htag : qTag e.1 ≠ 0 := by rw [qTag,key_size h]; decide
      rw [List.filter_cons,ite_eq_right (by simp [h] : ¬ decide (e.1 ∉ keys) = true),ih,List.find?_cons]
      simp [htag]
    · simp only [List.filter_cons,decide_eq_true h,ite_true,List.find?_cons,ih]

theorem p17_inner (L : Log) (n : Nat) (v : Digest) (p : Nat) :
    descendInnerT (rest keys L) n v p = descendInnerT L n v p := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp only [descendInnerT,p17_projected,ih]

theorem p17_descend {L : Log} (clean : ¬ FullBad L) (n : Nat) (v : Digest) (p : Nat) :
    descendT (rest keys L) n v p = descendT L n v p := by
  cases n with
  | zero => rfl
  | succ n =>
    simp only [descendT,p17_inner]
    have nd := nodup_snd_of_not_fullBad clean
    cases h : findA (rest keys L) v with
    | some e =>
      obtain ⟨mem,rfl⟩ := findA_mem h
      rw [findA_of_mem nd (List.mem_filter.mp mem).1]
    | none =>
      cases hf : findA L v with
      | none => rfl
      | some e =>
        obtain ⟨mem,rfl⟩ := findA_mem hf
        have hn : e.1.size ≠ 64 := by
          intro sz
          have keep : e.1 ∉ keys := fun h => (by have := key_size h; omega)
          have nt := nodup_snd_of_not_fullBad (sublog_clean clean
            (show (rest keys L).Sublist L from List.filter_sublist))
          rw [findA_of_mem nt (List.mem_filter.mpr ⟨mem,decide_eq_true keep⟩)] at h
          contradiction
        simp [hn]

theorem p17_word (S : Scheme) {L : Log} (clean : ¬ FullBad L) (ci : CapI)
    (lt : ci.lv < ci.ht) : wordOfP17 S L ci = wordOfP17 S (rest keys L) ci := by
  funext p
  simp only [wordOfP17,leafBytesP17,p17_descend clean,
    if_neg (Nat.sub_pos_of_lt lt).ne',p17_projected]

variable {S : Scheme} {modeX : S.Stmt → BipMode} {offs : Nat → List Nat}
    {L : Log} {j : Nat} {I : S.NI}

/-- Every legacy node survives removal of the 16-byte domain requests.
Only positive-depth caps are needed, so all unprojected root lookups
must return 64-byte queries to contribute a row. -/
theorem p17_node (hC : S.CapsOK offs) (seed : toQ S.q0 ∉ keys) (clean : ¬ FullBad L)
    (h : IsNodeP17 S modeX L j I) :
    IsNodeP17 S modeX (rest keys L) (p17Index L j) I := by
  induction h with
  | @seed r j a₀ st x hv hm hr h0 hq hcap =>
    have keep : S.seedQ a₀ x ∉ keys := by
      intro hk
      have hh := key_size hk
      rw [S.seedQ_size] at hh
      omega
    exact IsNodeP17.seed x hv hm (p17_lt h0 seed hr) (p17_get h0 seed) (p17_get hq keep) hcap
  | @child i j I qi ai a msg k hs hb caps hI hij hi hq hcap step ih =>
    obtain ⟨e,he,sz⟩ := isNodeP17_size hI
    rw [hi] at he
    obtain rfl := Option.some.inj he
    have old : qi ∉ keys := by
      intro hk
      change 32 ≤ qi.size at sz
      have := key_size hk
      omega
    have keep : toQ (ai.toList ++ msg) ∉ keys := by
      intro hk
      have hh := key_size hk
      simp at hh
      omega
    refine IsNodeP17.child ih (p17_lt hi old hij) (p17_get hi old) (p17_get hq keep) hcap ?_
    obtain ⟨ha,hn⟩ := isNodeP17_after hI
    exact (S.atS I.x).steps_congrW step fun ci hci => p17_word S clean ci (hC ha hn step ci hci).1

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open LeanVM.Parameters RecursionFast Lvm.FS Lvm.FS.Scheme Lvm.Bip Finset
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open scoped NNReal Classical
open Table (rest)
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

variable {S : Scheme} {R : Digest → Wit → Prop} {offs : Nat → List Nat} {L : Log}

private theorem p17_contrib (K : KCert S R) {j : Nat} {e : ByteArray × Digest}
    (hj : L[j]? = some e) (keep : e.1 ∉ keys) (I : S.NI) :
    contrib K L j I ≤ contrib K (rest keys L) (p17Index L j) I := by
  unfold contrib
  split
  · exact bot_le
  next unpaid =>
    split
    next paid =>
      obtain ⟨cont,d,hd,mem⟩ := paid
      rw [p17_get hj keep] at hd
      obtain rfl := Option.some.inj hd
      have sub : (rest keys L).Sublist L := List.filter_sublist
      exact False.elim (unpaid ⟨cont,_,hj,(sub.map Prod.fst).subset mem⟩)
    · exact le_rfl

/-- Deleting the domain requests cannot decrease the total potential.
Only indices of actual nodes must be embedded into the shorter log. -/
theorem p17_sum (hC : S.CapsOK offs) (seed : toQ S.q0 ∉ keys) (clean : ¬ FullBad L)
    (modeX : S.Stmt → BipMode) (K : KCert S R) :
    sumTP17 modeX K L ≤ sumTP17 modeX K (rest keys L) := by
  let nodes := (range L.length).filter fun j => ∃ I, IsNodeP17 S modeX L j I
  have kept (j : Nat) (hj : j ∈ nodes) : ∃ e, L[j]? = some e ∧ e.1 ∉ keys := by
    obtain ⟨I,hI⟩ := (mem_filter.mp hj).2
    obtain ⟨e,he,sz⟩ := isNodeP17_size hI
    exact ⟨e,he,fun hk => by have := key_size hk; omega⟩
  have strict {i j : Nat} (hi : i ∈ nodes) (lt : i < j) : p17Index L i < p17Index L j := by
    obtain ⟨_,he,hk⟩ := kept i hi
    exact p17_lt he hk lt
  have inj : Set.InjOn (p17Index L) ↑nodes := by
    intro i hi j hj eq
    rcases lt_trichotomy i j with lt|rfl|gt
    · exact False.elim ((strict hi lt).ne eq)
    · rfl
    · exact False.elim ((strict hj gt).ne eq.symm)
  have incl : nodes.image (p17Index L) ⊆ range (rest keys L).length := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    obtain ⟨_,he,hk⟩ := kept i hi
    exact mem_range.mpr (List.getElem?_eq_some_iff.mp (p17_get he hk)).1
  unfold sumTP17
  have cut : nodes ⊆ range L.length := filter_subset _ _
  rw [← sum_subset cut (f := termP17 modeX K L) (by
    intro i hi out
    exact termP17_of_not_node modeX K fun h => out (mem_filter.mpr ⟨hi,h⟩))]
  refine sum_le_sum_of_injOn (p17Index L) inj incl ?_ (fun _ _ _ => bot_le)
  intro j hj
  obtain ⟨I,hI⟩ := (mem_filter.mp hj).2
  obtain ⟨e,he,hk⟩ := kept j hj
  have nd : ¬ FullBad (rest keys L) := sublog_clean clean List.filter_sublist
  rw [termP17_of_node modeX K clean hI,termP17_of_node modeX K nd (p17_node hC seed clean hI)]
  exact p17_contrib K he hk I

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open LeanVM.Parameters RecursionFast Lvm.FS Lvm.FS.Scheme Lvm.Bip
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section
open Table (rest)

theorem p17_pair {L : Log} {i j : Nat} (hij : i ≤ j) (hj : j < L.length)
    (ki : (L[i]'(by omega)).1 ∉ keys) (kj : L[j].1 ∉ keys) :
    ∃ (hle : p17Index L i ≤ p17Index L j) (lt : p17Index L j < (rest keys L).length),
      (rest keys L)[p17Index L i]'(hle.trans_lt lt) = L[i]'(by omega) ∧
      (rest keys L)[p17Index L j] = L[j] := by
  obtain ⟨_,ei⟩ := List.getElem?_eq_some_iff.mp (p17_get (List.getElem?_eq_getElem (by omega : i < L.length)) ki)
  obtain ⟨lt,ej⟩ := List.getElem?_eq_some_iff.mp (p17_get (List.getElem?_eq_getElem hj) kj)
  have le : p17Index L i ≤ p17Index L j := by
    rcases hij.eq_or_lt with eq|lt
    · rw [eq]
    · exact (p17_lt (List.getElem?_eq_getElem (by omega : i < L.length)) ki lt).le
  exact ⟨le,lt,ei,ej⟩

theorem p17_keep {q : ByteArray} (h : qTag q = 0) : q ∉ keys := by
  intro hk
  rw [qTag,key_size hk] at h
  exact (by decide : qTagLen 16 ≠ 0) h

theorem p17_bad_rest {L : Log} (h : BadP17 L) : BadP17 (rest keys L) := by
  rcases h with ⟨i,j,hij,hj,ti,tj,eq⟩|⟨i,j,hij,hj,tj,mem⟩
  · have lt := p17_lt (List.getElem?_eq_getElem (by omega : i < L.length)) (p17_keep ti) hij
    obtain ⟨_,lj,ei,ej⟩ := p17_pair hij.le hj (p17_keep ti) (p17_keep tj)
    refine .inl ⟨_,_,lt,lj,?_⟩
    rw [ei,ej]
    exact ⟨ti,tj,eq⟩
  · have ki : (L[i]'(by omega)).1 ∉ keys := by
      intro hk
      simp [refDigests0,key_size hk] at mem
    obtain ⟨le,lj,ei,ej⟩ := p17_pair hij hj ki (p17_keep tj)
    refine .inr ⟨_,_,le,lj,?_⟩
    rw [ei,ej]
    exact ⟨tj,mem⟩

theorem p17_cap_rest {L : Log} (h : CapHit Lvm6.offsF L) : CapHit Lvm6.offsF (rest keys L) := by
  obtain ⟨i,j,hij,hj,sz,o,ho,eq⟩ := h
  have ki : (L[i]'(by omega)).1 ∉ keys := by
    intro hk
    simp [key_size hk,Lvm6.offsF] at ho
  have kj : L[j].1 ∉ keys := fun hk => by have := key_size hk; omega
  obtain ⟨le,lj,ei,ej⟩ := p17_pair hij hj ki kj
  refine ⟨_,_,le,lj,?_⟩
  rw [ei,ej]
  exact ⟨sz,o,ho,eq⟩

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open LeanVM.Parameters RecursionFast Lvm.FS Lvm.FS.Scheme Lvm.Bip
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section
open Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB Lvm6.BipBridge Lvm6.Cert
open Multiproof.SmallCaps (rawBytes answerFallbackBytes)
open Wire (probe balancedRecovery FallbackE balancedDecoder)

open Table (rest)

theorem legacy_caps (hg : V.guard6 = true) (vk : Digest) :
    (legacyScheme hg vk).CapsOK Lvm6.offsF :=
  (fmtP17 (V.phasesFollow6 V.base6 hg) vk (legacyK hg vk)).capsOK

theorem legacy_seed (hg : V.guard6 = true) (vk : Digest) :
    toQ (legacyScheme hg vk).q0 ∉ keys := by
  intro hk
  have hs := key_size hk
  change 7 = 16 at hs
  exact (by decide : (7 : Nat) ≠ 16) hs

theorem legacy_failure_rest {vk c : Digest} {π : Proof} {L : Log}
    (hS : isS π = true) (hacc : (VSc6 vk c π).runLog L = some true)
    (hfb : ¬ FullBad L)
    (hn : ¬ ∃ w, FallbackE balancedRecovery c π L = some w ∧ Rel (probe.acc vk) c w) :
    1 ≤ legacyRisk vk (rest keys L) := by
  have clean : ¬ FullBad (rest keys L) := sublog_clean hfb List.filter_sublist
  by_cases hg : V.guard6 = true
  · rw [legacyRisk,dite_eq_left hg,ite_eq_right clean]
    split
    · exact le_rfl
    · rename_i h
      have hp : ¬ BadP17 L := fun hb => h (.inl (p17_bad_rest hb))
      refine le_trans (b := legacySum hg vk L) ?_ ?_
      · exact le_of_not_gt fun hs => hn (legacy_recovered hg hS hacc hfb hp hs)
      · exact p17_sum (legacy_caps hg vk) (legacy_seed hg vk) hfb _ (legacyK hg vk)
  · rw [VSc6_off hg] at hacc
    simp [W.VSoff,OProg.runLog] at hacc

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm.FS Lvm.X RecursionFast.PaperTheorem Finset Deferred Table
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

structure SharedPlan (vk : Digest) where
  small : SmallExcess
  plan : Assignment keys → Plan
  moderate : Assignment keys → Plan
  emergency : Assignment keys → Plan
  eRate : Assignment keys → ℝ≥0
  emergencyBound : ∀ u, ¬ crowded u → DensePruning.Good u → ∀ R q,
    density (emergency u R q).accept ≤ eRate u
  bound : ∀ u, ¬ crowded u → DensePruning.Good u → ∀ (R : Log) (q : ByteArray),
    R.length < logCap → legacyRisk vk R < 1 → q ∉ R.map Prod.fst →
    (density (plan u R q).accept +
      density (moderate u R q).accept * (logCap * eRate u)) + ((2 : ℝ≥0)^256)⁻¹ * (∑ a : Digest, legacyRisk vk (R ++ [(q,a)])) ≤
      legacyRisk vk R + (allowance u + 1 / 2^139)
  covers : ∀ (y : Digest × Proof) L u, Failure vk y.1 y.2 L (projected L u) →
    Wire.tag y.2 = true →
    ¬ crowded (complete L u) → DensePruning.Good (complete L u) →
    Paired (plan (complete L u)) (moderate (complete L u)) (emergency (complete L u)) 0 (rest keys L) ∨ Hit (DensePruning.attempt DensePruning.source (complete L u)) 0 (rest keys L)

def paired_of_shared {vk : Digest} (J : SharedPlan vk) : PairedPlan vk where
  small := J.small
  μ := fun _ => legacyRisk vk
  initial := fun _ => legacyRisk_nil vk
  plan := J.plan
  moderate := J.moderate
  emergency := J.emergency
  eRate := J.eRate
  emergencyBound := J.emergencyBound
  bound := J.bound
  covers := by
    intro y L u h hc hp
    rcases h.2.2 with balanced|fallback
    · exact (J.covers y L u h balanced.1 hc hp).imp_left Or.inl
    · exact Or.inl (Or.inr (legacy_failure_rest h.2.1 fallback.2.2.1
        (fun hf => h.1 (.inl hf)) fallback.2.2.2))

theorem certificate_of_shared (plans : ∀ vk, Nonempty (SharedPlan vk)) :
    CertificateR XB.declared6B Wire.balanced :=
  certificate_of_paired (fun vk => (plans vk).map paired_of_shared)

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open LeanVM.Parameters RecursionFast Lvm.FS Lvm.FS.Scheme Lvm.Bip
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

variable {S : Scheme} {R : Digest → Wit → Prop}

open RecursionFast.PaperTheorem Finset

def p17Active (S : Scheme) (modeX : S.Stmt → BipMode) (L : Log) (q : ByteArray) : Prop :=
  (∃ x, SeedQP17 S modeX L q x) ∨
  (∃ i I msg k hs hb caps, ChildQP17 S modeX L q i I msg k hs hb caps)

def p17New (modeX : S.Stmt → BipMode) (K : KCert S R) (L : Log) (q : ByteArray)
    (a : Digest) : ℝ≥0 :=
  if FullBad (L ++ [(q,a)]) ∨ BadP17 (L ++ [(q,a)]) ∨ CapHit Lvm6.offsF (L ++ [(q,a)])
    then 0 else termP17 modeX K (L ++ [(q,a)]) L.length

theorem p17_increment (hg : V.guard6 = true) (vk : Digest) {L : Log} {q : ByteArray}
    (hq : q ∉ L.map Prod.fst) (a : Digest) :
    legacyRisk vk (L ++ [(q,a)]) +
      (∑ j ∈ range L.length, tdropP17 (fun _ => .tag228) (legacyK hg vk) L q j) ≤
    legacySum hg vk L + p17New (fun _ => .tag228) (legacyK hg vk) L q a +
      (if BadP17 (L ++ [(q,a)]) ∨ CapHit Lvm6.offsF (L ++ [(q,a)]) then 1 else 0) := by
  have hd : (∑ j ∈ range L.length, tdropP17 (fun _ => .tag228) (legacyK hg vk) L q j) ≤
      legacySum hg vk L := sum_le_sum fun j _ => tdropP17_le _ _ _ _ j
  rw [legacyRisk,dite_eq_left hg]
  by_cases hf : FullBad (L ++ [(q,a)])
  · rw [ite_eq_left hf,zero_add]
    exact hd.trans ((le_add_of_nonneg_right bot_le).trans (le_add_of_nonneg_right bot_le))
  rw [ite_eq_right hf]
  by_cases hb : BadP17 (L ++ [(q,a)]) ∨ CapHit Lvm6.offsF (L ++ [(q,a)])
  · rw [ite_eq_left hb,ite_eq_left hb,add_comm 1]
    exact add_le_add (hd.trans (le_add_of_nonneg_right bot_le)) le_rfl
  rw [ite_eq_right hb,ite_eq_right hb,add_zero,p17New,ite_eq_right (not_or.mpr ⟨hf,hb⟩)]
  exact (sumTP17_good _ (legacyK hg vk) (legacy_caps hg vk) hf
    (not_or.mp hb).1 (not_or.mp hb).2 hq).le

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open LeanVM.Parameters RecursionFast Lvm.FS Lvm.FS.Scheme Lvm.Bip
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

variable {S : Scheme} {R : Digest → Wit → Prop}

/-- The empty-message continuation transfers its parent's frontier term.
A nonempty message starts a new group at a certified boundary. -/
theorem p17_child (modeX : S.Stmt → BipMode) (K : KCert S R)
    {L : Log} {q : ByteArray} {i : ℕ} {I : S.NI} {msg : Bytes}
    {k : E → VerifierProgram Bool} {hs hb : List Ev} {caps : List CapI}
    (hfb : ¬ FullBad L) (hq : q ∉ L.map Prod.fst)
    (hC : ChildQP17 S modeX L q i I msg k hs hb caps) :
    (∑ a : Digest, gterm K (S.childNI I.x k hs hb caps a)) ≤
      (2 : ℝ≥0)^256 * ((∑ j ∈ Finset.range L.length, tdropP17 modeX K L q j) + (K.ε + K.εB)) := by
  rw [sum_child]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  obtain ⟨hI, ⟨qi, ai, hi, hqeq⟩, _, hst⟩ := hC
  by_cases hm : msg = []
  · subst hm
    obtain ⟨ho, hhb, -⟩ := ((S.atS _).steps_nil_iff _ _ _).mp hst
    simp only at ho hhb
    subst hhb
    have hiL : i < L.length := (List.getElem?_eq_some_iff.mp hi).1
    have hq' : toQ (qi, ai).2.toList = q := by rw [hqeq]; simp
    have hcont : S.Cont I := ⟨k, hs, ho⟩
    have ht : tdropP17 modeX K L q i = gterm K I := by
      unfold tdropP17
      rw [ite_eq_left ⟨I, hI, hcont, (qi, ai), hi, hq'⟩, termP17_of_node modeX K hfb hI]
      unfold contrib
      rw [ite_eq_right]
      rintro ⟨-, e, he, mem⟩
      rw [hi, Option.some.injEq] at he
      subst he
      exact hq (hq' ▸ mem)
    have heq : (if (K.cert I.x).D I.st.hb then escR (K.cert I.x).D hs (.sample k) else 0) +
        (if ¬ K.B I.x I.st.hb then escR (fun h => ¬ K.B I.x h) hs (.sample k) else 0) =
        gterm K I := by
      unfold gterm
      rw [← escR_opens' _ ho, ← escR_opens' _ ho]
    rw [heq, ← ht]
    refine le_trans ?_ (le_add_of_nonneg_right bot_le)
    exact Finset.single_le_sum (fun j _ => zero_le) (Finset.mem_range.mpr hiL)
  · obtain ⟨-, hbd⟩ := (S.atS _).steps_inv (wellShaped_wordOfP17 S L) (nodeP17_inv hI) _ hst
    obtain ⟨pb, h1, h2, h3, h4⟩ := hbd (by
      simp only [List.length_nil]; exact List.length_pos_of_ne_nil hm)
    simp only at h1 h2 h3 h4
    rw [← escR_opens' _ h4, ← escR_opens' _ h4]
    exact (group_le K h1 h3 h2).trans (le_add_of_nonneg_left bot_le)

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open LeanVM.Parameters RecursionFast Lvm.FS Lvm.FS.Scheme Lvm.Bip
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

variable {S : Scheme} {R : Digest → Wit → Prop}

open RecursionFast.PaperTheorem Finset

theorem p17_new_bound (modeX : S.Stmt → BipMode) (K : KCert S R)
    (capsOK : S.CapsOK Lvm6.offsF) {L : Log} {q : ByteArray}
    (hfb : ¬ FullBad L) (hq : q ∉ L.map Prod.fst) :
    ((2 : ℝ≥0)^256)⁻¹ * (∑ a : Digest, p17New modeX K L q a) ≤
      (∑ j ∈ range L.length, tdropP17 modeX K L q j) +
      (if p17Active S modeX L q then K.ε + K.εB else 0) := by
  by_cases act : p17Active S modeX L q
  · rw [ite_eq_left act]
    rcases act with ⟨x,hx⟩|⟨i,I,msg,k,hs,hb,caps,hc⟩
    · refine le_trans (b := gterm K (S.seedNI x)) ?_ ?_
      · apply avg_le
        intro a
        unfold p17New
        split
        · exact bot_le
        · rename_i h
          obtain ⟨hf,hh⟩ := not_or.mp h
          have hn := (isNodeP17_new S modeX capsOK hf (not_or.mp hh).1
            (not_or.mp hh).2 (S.seedNI x)).mpr (.inl ⟨x,hx,rfl⟩)
          rw [termP17_of_node modeX K hf hn]
          exact contrib_le_gterm K _ _ _
      · exact (group_le K (x := x) VerifierProgram.Reachable.nil trivial (after_nil _)).trans
          (le_add_of_nonneg_left bot_le)
    · rw [inv_mul_le_iff₀ (by positivity)]
      refine le_trans (sum_le_sum ?_) (p17_child modeX K hfb hq hc)
      intro a _
      unfold p17New
      split
      · exact bot_le
      · rename_i h
        obtain ⟨hf,hh⟩ := not_or.mp h
        have hn := (isNodeP17_new S modeX capsOK hf (not_or.mp hh).1 (not_or.mp hh).2
          (S.childNI I.x k hs hb caps a)).mpr (.inr ⟨i,I,msg,k,hs,hb,caps,hc,rfl⟩)
        rw [termP17_of_node modeX K hf hn]
        exact contrib_le_gterm K _ _ _
  · apply avg_le
    intro a
    unfold p17New
    split
    · exact bot_le
    · rename_i h
      obtain ⟨hf,hh⟩ := not_or.mp h
      rw [termP17_of_not_node]
      · exact bot_le
      rintro ⟨I,hI⟩
      apply act
      rcases (isNodeP17_new S modeX capsOK hf (not_or.mp hh).1 (not_or.mp hh).2 I).mp hI with
        ⟨x,hx,_⟩|⟨i,J,msg,k,hs,hb,caps,hc,_⟩
      · exact .inl ⟨x,hx⟩
      · exact .inr ⟨i,J,msg,k,hs,hb,caps,hc⟩

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm.FS Lvm.Bip Finset
open Multiproof.TruncatedMerkle (satisfying mem_satisfying projCount projCount_eq)
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

/-- Count only cap hits. The full-digest bad event has already been paid. -/
private theorem p17_cap_count {L : Log} {q : ByteArray} (hlen : L.length < logCap)
    (caps : ¬ CapHit Lvm6.offsF L) :
    (satisfying fun a : Digest => CapHit Lvm6.offsF (L ++ [(q,a)])).card ≤
      if q.size = 64 then 2^120 * 32 else 0 := by
  let C : Finset Digest := if q.size = 64 then
    (q :: L.map Prod.fst).toFinset.biUnion (capsF Lvm6.offsF) else ∅
  have bound : C.card ≤ if q.size = 64 then 2^120 * 32 else 0 := by
    unfold C
    split
    · refine (card_biUnion_le_card_mul _ _ _ (fun t _ => card_capsF_le Lvm6.offsF_le t)).trans ?_
      apply Nat.mul_le_mul_right
      exact (List.toFinset_card_le _).trans (by rw [List.length_cons,List.length_map]; exact hlen)
    · simp
  refine le_trans (card_le_card ?_) bound
  intro a ha
  obtain ⟨i,j,hij,hj,h64,o,ho,eq⟩ := (mem_satisfying _ _).mp ha
  by_cases lt : j < L.length
  · have ilt := hij.trans_lt lt
    rw [List.getElem_append_left lt] at h64 eq
    rw [List.getElem_append_left ilt] at ho eq
    exact False.elim (caps ⟨i,j,hij,lt,h64,o,ho,eq⟩)
  · have last : j = L.length := by simp at hj; omega
    subst j
    rw [List.getElem_concat_length rfl] at h64 eq
    change q.size = 64 at h64
    unfold C
    rw [ite_eq_left h64]
    apply mem_biUnion.mpr
    rcases hij.eq_or_lt with lasti|ilt
    · subst i
      rw [List.getElem_concat_length rfl] at ho eq
      exact ⟨q,List.mem_toFinset.mpr List.mem_cons_self,mem_capsF.mpr ⟨o,ho,eq⟩⟩
    · rw [List.getElem_append_left ilt] at ho eq
      exact ⟨L[i].1,List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_map_of_mem
        (List.getElem_mem ilt))),mem_capsF.mpr ⟨o,ho,eq⟩⟩

theorem p17_collision {L : Log} {q : ByteArray} (hlen : L.length < logCap)
    (old : ¬ BadP17 L) (caps : ¬ CapHit Lvm6.offsF L) :
    ((2 : ℝ≥0)^256)⁻¹ * (∑ a : Digest,
      if BadP17 (L ++ [(q,a)]) ∨ CapHit Lvm6.offsF (L ++ [(q,a)]) then (1:ℝ≥0) else 0) ≤
      (if qTag q = 0 then 384 / 2^139 else 0) + (if q.size = 64 then 256 / 2^139 else 0) := by
  let B := fun a : Digest => BadP17 (L ++ [(q,a)])
  let C := fun a : Digest => CapHit Lvm6.offsF (L ++ [(q,a)])
  have sub : (univ.filter fun a => B a ∨ C a) ⊆ satisfying B ∪ satisfying C := by
    intro a ha
    rw [mem_union,mem_satisfying,mem_satisfying]
    exact (mem_filter.mp ha).2
  have count := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_badP17_snoc (q := q) old hlen) (p17_cap_count (q := q) hlen caps)))
  rw [sum_boole]
  refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr count) bot_le) ?_
  rw [projCount_eq]
  split_ifs <;> rw [← NNReal.coe_le_coe] <;> push_cast <;> norm_num

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open LeanVM.Parameters RecursionFast Lvm.FS Lvm.FS.Scheme Lvm.Bip
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

variable {S : Scheme} {R : Digest → Wit → Prop}

open RecursionFast.PaperTheorem Finset

def legacyActive (vk : Digest) (L : Log) (q : ByteArray) : Prop :=
  ∃ hg : V.guard6 = true, p17Active (legacyScheme hg vk) (fun _ => .tag228) L q

def legacyFee (vk : Digest) (L : Log) (q : ByteArray) : ℝ≥0 :=
  (if legacyActive vk L q then 1600 / 2^139 else 0) +
  ((if qTag q = 0 then 384 / 2^139 else 0) + (if q.size = 64 then 256 / 2^139 else 0))

set_option linter.constructorNameAsVariable false in
theorem legacy_drift (vk : Digest) {L : Log} {q : ByteArray} (hl : L.length < logCap)
    (low : legacyRisk vk L < 1) (hq : q ∉ L.map Prod.fst) :
    ((2 : ℝ≥0)^256)⁻¹ * (∑ a : Digest, legacyRisk vk (L ++ [(q,a)])) ≤
      legacyRisk vk L + legacyFee vk L q := by
  by_cases hg : V.guard6 = true
  case neg => simp [legacyRisk,hg]
  by_cases hf : FullBad L
  · have allbad (a : Digest) : FullBad (L ++ [(q,a)]) :=
      of_not_not fun h => not_fullBad_of_append h hf
    simp [legacyRisk,hg,hf,allbad]
  have ok : ¬ (BadP17 L ∨ CapHit Lvm6.offsF L) := by
    intro hb
    simp [legacyRisk,hg,hf,hb] at low
  have hc := p17_collision (q := q) hl (not_or.mp ok).1 (not_or.mp ok).2
  have hn := p17_new_bound (fun _ => .tag228) (legacyK hg vk) (legacy_caps hg vk) hf hq
  have act : legacyActive vk L q ↔ p17Active (legacyScheme hg vk) (fun _ => .tag228) L q :=
    ⟨fun ⟨_,h⟩ => h, fun h => ⟨hg,h⟩⟩
  rw [legacy_cost] at hn
  have step := mul_le_mul_of_nonneg_left
    (sum_le_sum (s := (univ : Finset Digest)) (fun a _ => p17_increment hg vk hq a))
    (show 0 ≤ ((2 : ℝ≥0)^256)⁻¹ from bot_le)
  simp only [sum_add_distrib,mul_add,avg_const] at step
  rw [legacyFee,if_congr act rfl rfl]
  have e : legacyRisk vk L = legacySum hg vk L := by simp [legacyRisk,hg,hf,ok]
  rw [e]
  apply le_of_add_le_add_right
  refine step.trans ((add_le_add (add_le_add le_rfl hn) hc).trans ?_)
  exact le_of_eq (by ac_rfl)

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open Wire (Check)
def batchPoly (v : Check → E2) : List Check → E2[X]
  | [] => 0
  | c::cs => C (v c) + X * batchPoly v cs

def batchWith (x : E2) (v : Check → E2) (cs : List Check) := C x + X * batchPoly v cs

theorem batch_strip {x : E2} {P : E2[X]} (h : C x + X * P = 0) : x = 0 ∧ P = 0 := by
  have e := congrArg (eval (0 : E2)) h
  simp at e
  simp [e] at h
  exact ⟨e,h⟩

theorem batch_zero {v : Check → E2} {cs : List Check} (h : batchPoly v cs = 0) :
    ∀ c ∈ cs, v c = 0 := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [batchPoly] at h
    obtain ⟨a,b⟩ := batch_strip h
    exact List.forall_mem_cons.mpr ⟨a,ih b⟩

theorem batch_degree (x : E2) (v : Check → E2) (cs : List Check) :
    (batchWith x v cs).natDegree ≤ cs.length := by
  induction cs generalizing x with
  | nil => simp [batchWith,batchPoly]
  | cons c cs ih =>
    change (C x + X * batchWith (v c) v cs).natDegree ≤ cs.length + 1
    refine natDegree_add_le_of_degree_le ?_ ?_
    · simp
    · exact natDegree_mul_le.trans (by rw [natDegree_X]; have := ih (v c); omega)

def batchBad (x : E2) (v : Check → E2) (cs : List Check) :=
  (batchWith x v cs).roots.toFinset

theorem batch_count (x : E2) (v : Check → E2) (cs : List Check) :
    (batchBad x v cs).card ≤ cs.length := by
  exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (batch_degree x v cs))

theorem batch_sound {r x : E2} {v : Check → E2} {cs : List Check}
    (outside : r ∉ batchBad x v cs) (eq : (batchWith x v cs).eval r = 0) :
    x = 0 ∧ ∀ c ∈ cs, v c = 0 := by
  have zero : batchWith x v cs = 0 := by
    by_contra hn
    exact outside (Multiset.mem_toFinset.mpr ((mem_roots hn).mpr eq))
  obtain ⟨a,b⟩ := batch_strip zero
  exact ⟨a,batch_zero b⟩

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open Wire (Check)
def claimTerm (k : Nat) (hi : Array FE2) (c : Check) :=
  c.y + Wire.high (Wire.factors c.z) k hi

def weightTerm (al : List FE2) (s : Array FE2) (c : Check) :=
  Wire.restrictEval (Wire.factors c.z) al s

def mixStep (lam : FE2) (v w : Check → FE2)
    (t : FE2 × FE2 × FE2) (c : Check) : FE2 × FE2 × FE2 :=
  (m2B t.1 lam,t.2.1 + m2B t.1 (v c),t.2.2 + m2B t.1 (w c))

theorem wire_mix (k : Nat) (lam : FE2) (cs : List Check) (hi : Array FE2)
    (al : List FE2) (s : Array FE2) (b d : FE2) :
    Wire.switchEq k lam cs hi al s (b,d) =
      let t := cs.foldl (mixStep lam (claimTerm k hi) (weightTerm al s)) (lam,b,d)
      (t.2.1,t.2.2) := by
  simp only [Wire.switchEq,Id.run,List.forIn_pure_yield_eq_foldl,pure_bind]
  rfl

theorem mix_read (lam : FE2) (v w : Check → FE2) (cs : List Check) (t : FE2 × FE2 × FE2) :
    let out := cs.foldl (mixStep lam v w) t
    out.2.1.toE2 = t.2.1.toE2 + t.1.toE2 * (batchPoly (fun c => (v c).toE2) cs).eval lam.toE2 ∧
    out.2.2.toE2 = t.2.2.toE2 + t.1.toE2 * (batchPoly (fun c => (w c).toE2) cs).eval lam.toE2 := by
  induction cs generalizing t with
  | nil => simp [batchPoly]
  | cons c cs ih =>
    rw [List.foldl_cons]
    obtain ⟨h,g⟩ := ih (mixStep lam v w t c)
    dsimp only
    rw [h,g]
    simp only [mixStep,batchPoly,m2B_mul,toE2_add',toE2_mul',eval_add,eval_C,eval_mul,eval_X]
    constructor <;> ring

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open Wire (Check)
theorem switch_values (k : Nat) (lam : FE2) (cs : List Check) (hi : Array FE2)
    (al : List FE2) (s : Array FE2) (t : FE2 × FE2) :
    let out := Wire.switchEq k lam cs hi al s t
    out.1.toE2 = (batchWith t.1.toE2 (fun c => (claimTerm k hi c).toE2) cs).eval lam.toE2 ∧
    out.2.toE2 = (batchWith t.2.toE2 (fun c => (weightTerm al s c).toE2) cs).eval lam.toE2 := by
  rw [wire_mix k lam cs hi al s t.1 t.2]
  simpa only [batchWith,eval_add,eval_C,eval_mul,eval_X] using
    mix_read lam (claimTerm k hi) (weightTerm al s) cs (lam,t.1,t.2)

theorem batch_sub (x y : E2) (v w : Check → E2) (cs : List Check) :
    batchWith (x-y) (fun c => v c - w c) cs = batchWith x v cs - batchWith y w cs := by
  induction cs generalizing x y with
  | nil => simp [batchWith,batchPoly]
  | cons c cs ih =>
    change C (x-y) + X * batchWith (v c - w c) (fun d => v d - w d) cs =
      (C x + X * batchWith (v c) v cs) - (C y + X * batchWith (w c) w cs)
    rw [ih,map_sub]
    ring

def switchBad (x : E2) (T : E2[X]) (cs : List Check) :=
  batchBad x (fun c => T.eval c.z.toE2 - c.y.toE2) cs

def lowTerm (k : Nat) (hi : Array FE2) (T : E2[X]) (c : Check) :=
  T.eval c.z.toE2 + (Wire.high (Wire.factors c.z) k hi).toE2

theorem switch_sound {k : Nat} {lam : FE2} {cs : List Check} {hi : Array FE2}
    {al : List FE2} {s : Array FE2} {t : FE2 × FE2} {x : E2} {T : E2[X]}
    (safe : lam.toE2 ∉ switchBad (x - t.1.toE2) T cs)
    (eq : (batchWith x (lowTerm k hi T) cs).eval lam.toE2 =
      (Wire.switchEq k lam cs hi al s t).1.toE2) :
    x = t.1.toE2 ∧ ChecksHold cs T := by
  rw [(switch_values k lam cs hi al s t).1] at eq
  have zero := sub_eq_zero.mpr eq
  rw [← eval_sub,← batch_sub] at zero
  have e : (fun c => lowTerm k hi T c - (claimTerm k hi c).toE2) =
      fun c => T.eval c.z.toE2 - c.y.toE2 := by
    funext c
    simp only [lowTerm,claimTerm,toE2_add',add_sub_add_right_eq_sub]
  rw [e] at zero
  obtain ⟨prior,checks⟩ := batch_sound safe zero
  exact ⟨sub_eq_zero.mp prior,fun c h => sub_eq_zero.mp (checks c h)⟩

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open Wire (Check)
theorem opening_length {L : Log} {f : Front} {a : Answers} {l : Fin 3} {xs : Wire.Opened}
    (h : Openings L f a l xs) : xs.length = OpeningDraw.draws l := by
  simpa [Wire.positions] using (List.Forall₂.length_eq h).symm

theorem switch_length {L : Log} {f : Front} {a : Answers} {l : Fin 3} {xs : Wire.Opened}
    (h : Openings L f a l xs) (hl : l ≠ 2) :
    (switchChecks l f a xs).length = if l = 0 then 29 else 22 := by
  have n := opening_length h
  fin_cases l
  · simp [switchChecks,firstChecks,firstMoves,incomingFirst,remaining,Move.update,advance,moveAt,
      Wire.samples,Wire.rowChecks,n,OpeningDraw.draws]
  · simp [switchChecks,middleChecks,middleMoves,incomingMiddle,remaining,Move.update,
      advance,moveAt,Wire.samples,Wire.rowChecks,n,OpeningDraw.draws]
  · exact False.elim (hl rfl)

theorem switch_count {L : Log} {f : Front} {a : Answers} {l : Fin 3} {xs : Wire.Opened}
    (h : Openings L f a l xs) (hl : l ≠ 2) (x : E2) (T : E2[X]) :
    (switchBad x T (switchChecks l f a xs)).card ≤ if l = 0 then 33 else 24 :=
  (batch_count _ _ _).trans ((switch_length h hl).le.trans (by split <;> decide))

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open Lvm.FS
open scoped NNReal
open OpeningDraw (blocks start threshold grind)
variable {n : Nat}

def windowPrefix (d : Draw (n+1)) : Draw n := fun i => d i.castSucc

theorem window_inj {x y : Draw (n+1)} (a : windowPrefix x = windowPrefix y)
    (b : x (Fin.last n) = y (Fin.last n)) : x = y := by
  funext i
  cases i using Fin.lastCases with
  | last => exact b
  | cast i => exact congrFun a i

def extendWindow (S : Finset (Draw n)) : Finset (Draw (n+1)) :=
  univ.filter fun d => windowPrefix d ∈ S

theorem extend_rate (S : Finset (Draw n)) :
    Deferred.density (extendWindow S) ≤ Deferred.density S := by
  have count : (extendWindow S).card ≤ (S ×ˢ (univ : Finset Digest)).card := by
    refine card_le_card_of_injOn (fun d => (windowPrefix d,d (Fin.last n)))
      (fun d hd => mem_product.mpr ⟨(mem_filter.mp hd).2,mem_univ _⟩) ?_
    intro x _ y _ h
    exact window_inj (Prod.mk.inj h).1 (Prod.mk.inj h).2
  rw [card_product,card_univ] at count
  have e : Fintype.card (Draw (n+1)) = Fintype.card (Draw n) * Fintype.card Digest := by
    simp [Draw,pow_succ]
  rw [Deferred.density,Deferred.density,e,Nat.cast_mul]
  have pos : 0 < (Fintype.card Digest : ℝ≥0) := by exact_mod_cast Fintype.card_pos
  exact (div_le_div_of_nonneg_right (by exact_mod_cast count :
    ((extendWindow S).card : ℝ≥0) ≤ S.card * (Fintype.card Digest : ℝ≥0)) bot_le).trans
      (le_of_eq (mul_div_mul_right _ _ pos.ne'))

def passing (l : Fin 3) : Finset (Draw (blocks l)) :=
  univ.filter fun d => grind (d ⟨0,(OpeningDraw.frozen l).2.2.1⟩) < threshold l

def switchWindow (l : Fin 3) (bad : Draw (blocks l) → Finset E2) :
    Finset (Draw (blocks l+1)) :=
  univ.filter fun d => windowPrefix d ∈ passing l ∧
    fieldDraw (d (Fin.last _)) ∈ bad (windowPrefix d)

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open Lvm.FS
open scoped NNReal
open OpeningDraw (blocks start threshold grind)
theorem grind_count (T : Nat) (n : Nat) :
    (univ.filter fun d : Draw (n+1) => grind (d 0) < T).card * 2^64 ≤
      T * Fintype.card (Draw (n+1)) := by
  let A := OpeningDraw.allowed 0 0 T ∅
  have hh : A.card ≤ 2^128 * (T * 2^64) := by
    simpa [A] using OpeningDraw.allowed_card 0 0 T ∅ (by decide)
  have hc : (univ.filter fun d : Draw (n+1) => grind (d 0) < T).card ≤
      (A ×ˢ (univ : Finset (Draw n))).card := by
    refine card_le_card_of_injOn (fun d => (d 0,Fin.tail d)) ?_ ?_
    · intro d hd
      change (d 0, Fin.tail d) ∈ A ×ˢ (univ : Finset (Draw n))
      rw [mem_product]
      refine ⟨?_,mem_univ _⟩
      change d 0 ∈ OpeningDraw.allowed 0 0 T ∅
      unfold OpeningDraw.allowed
      apply mem_filter.mpr
      exact ⟨mem_univ _,(mem_filter.mp hd).2,by simp⟩
    · intro x _ y _ he
      funext i
      cases i using Fin.cases with
      | zero => exact (Prod.mk.inj he).1
      | succ i => exact congrFun (Prod.mk.inj he).2 i
  rw [card_product,card_univ] at hc
  refine (Nat.mul_le_mul_right _ (hc.trans (Nat.mul_le_mul_right _ hh))).trans ?_
  simp only [Draw,Fintype.card_fun,Fintype.card_fin,pow_succ,fintype_card_digest]
  ring_nf
  exact le_rfl

theorem passing_count (l : Fin 3) :
    (passing l).card * 2^64 ≤ threshold l * Fintype.card (Draw (blocks l)) := by
  have aux (n T : Nat) (h : 0 < n) :
      (univ.filter fun d : Draw n => grind (d ⟨0,h⟩) < T).card * 2^64 ≤
        T * Fintype.card (Draw n) := by
    cases n with
    | zero => omega
    | succ n => exact grind_count T n
  exact aux (blocks l) (threshold l) (OpeningDraw.frozen l).2.2.1

theorem switch_card (l : Fin 3) (bad : Draw (blocks l) → Finset E2)
    (N : Nat) (cap : ∀ d, (bad d).card ≤ N) :
    (switchWindow l bad).card ≤ (passing l).card * (N * Fintype.card Remainder) := by
  let code (d : Draw (blocks l)) : ↥(bad d) ↪ Fin N :=
    (bad d).equivFin.toEmbedding.trans (Fin.castLEEmb (cap d))
  let enc : ↥(switchWindow l bad) → ↥(passing l) × Fin N × Remainder := fun d =>
    (⟨_,(mem_filter.mp d.property).2.1⟩,
      code (windowPrefix d.val) ⟨_,(mem_filter.mp d.property).2.2⟩,spare (d.val (Fin.last _)))
  have inj : Function.Injective enc := by
    rintro ⟨x,hx⟩ ⟨y,hy⟩ e
    obtain ⟨hp,he⟩ := Prod.mk.inj e
    have eq : windowPrefix x = windowPrefix y := congrArg Subtype.val hp
    apply Subtype.ext
    apply window_inj eq
    apply digest_inj _ (Prod.mk.inj he).2
    have same := (Prod.mk.inj he).1
    dsimp only at same
    generalize_proofs ax ay at same
    revert ax
    rw [eq]
    intro ax h
    exact congrArg Subtype.val ((code _).injective h)
  simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin] using
    Fintype.card_le_of_injective enc inj

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open Lvm.FS
open scoped NNReal
open OpeningDraw (blocks start threshold grind)
theorem switch_rate (l : Fin 3) (bad : Draw (blocks l) → Finset E2)
    (cap : ∀ d, (bad d).card ≤ OpeningDraw.glue l) :
    Deferred.density (switchWindow l bad) ≤ glueRate l := by
  have count := switch_card l bad _ cap
  have f : Fintype.card (Draw (blocks l+1)) =
      Fintype.card (Draw (blocks l)) * (2^128 * Fintype.card Remainder) := by
    have e : Fintype.card Digest = 2^128 * Fintype.card Remainder := by
      rw [digest_factor,card_E2]
    simp [Draw,pow_succ,e]
  have hc : (switchWindow l bad).card * (2^64 * 2^128) ≤
      threshold l * OpeningDraw.glue l * Fintype.card (Draw (blocks l+1)) := by
    rw [f]
    refine (Nat.mul_le_mul_right _ count).trans ?_
    have h := Nat.mul_le_mul_right (OpeningDraw.glue l * Fintype.card Remainder * 2^128)
      (passing_count l)
    convert h using 1 <;> ring
  rw [Deferred.density,glueRate,div_mul_div_comm,div_le_div_iff₀
    (by exact_mod_cast Fintype.card_pos) (by positivity)]
  exact_mod_cast hc

theorem extended_rate (u : Assignment keys) (l : Fin 3) (S : Finset Nat)
    (small : S.card ≤ siteCap u l) (bad : Draw (blocks l) → Finset E2)
    (cap : ∀ d, (bad d).card ≤ OpeningDraw.glue l) :
    Deferred.density (extendWindow (accepted l S) ∪ switchWindow l bad) ≤ allowance u := by
  refine le_trans ?_ (union_budget u l S small)
  have ex : glueRate l ≤ extraRate u l := by
    unfold extraRate
    split
    · have h : 1 ≤ maskLimit u := by unfold maskLimit; split_ifs <;> decide
      exact le_mul_of_one_le_left bot_le (by exact_mod_cast h)
    · exact le_rfl
  refine le_trans ?_ (add_le_add (extend_rate _) ((switch_rate l bad cap).trans ex))
  rw [Deferred.density,Deferred.density,Deferred.density,← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_union_le _ _) bot_le

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open Lvm.FS
open scoped NNReal
open OpeningDraw (blocks start threshold grind)
structure Windows where
  other : Plan
  bad : (l : Fin 3) → Log → ByteArray → Draw (blocks l) → Finset E2
  cap : ∀ l R q d, (bad l R q d).card ≤ OpeningDraw.glue l

def windowAt (w : Windows) (l : Fin 3) (R : Log) (q : ByteArray) (S : Finset Nat) : Attempt :=
  if l = 2 then ⟨blocks l,accepted l S⟩
  else ⟨blocks l+1,extendWindow (accepted l S) ∪ switchWindow l (w.bad l R q)⟩

def windowPlan (s : Sites) (w : Windows) (R : Log) (q : ByteArray) : Attempt :=
  let t := history R q
  let l := level t.length
  if t.length = start l then windowAt w l R q (s l R t q) else w.other R q

def WindowRates (u : Assignment keys) (w : Windows) : Prop :=
  ∀ R q, (history R q).length ≠ start (level (history R q).length) →
    Deferred.density (w.other R q).accept ≤ allowance u + 1 / 2^139

theorem window_rate (u : Assignment keys) (low : LowRule) (w : Windows)
    (rates : WindowRates u w) (R : Log) (q : ByteArray) :
    Deferred.density (windowPlan (limited u low) w R q).accept ≤ allowance u + 1 / 2^139 := by
  unfold windowPlan
  dsimp only
  by_cases h : (history R q).length = start (level (history R q).length)
  · rw [ite_eq_left h,windowAt]
    apply le_add_of_le_of_nonneg _ bot_le
    by_cases b : level (history R q).length = 2
    · rw [ite_eq_left b]
      exact (le_add_of_nonneg_right bot_le).trans (union_budget u _ _ (limited_size u low _ _ _ _))
    · rw [ite_eq_right b]
      exact extended_rate u _ _ (limited_size u low _ _ _ _) _ (w.cap _ _ _)
  · rw [ite_eq_right h]
    exact rates R q h

theorem window_layout (l : Fin 3) (hl : l ≠ 2) :
    start l + (blocks l+1) ≤ 358 ∧ Merkle.replayWords (start l+blocks l) = 0 := by
  fin_cases l
  · decide +kernel
  · decide +kernel
  · exact False.elim (hl rfl)

theorem window_empty {f : Front} (layout : Merkle.ReplayLayout f)
    (l : Fin 3) (hl : l ≠ 2) (i : Nat) (hi : 0 < i) (hb : i < blocks l+1) :
    f.msgs[start l+i]?.getD .empty = .empty := by
  by_cases lt : i < blocks l
  · exact squeeze_empty layout l i hi lt
  have eq : i = blocks l := by omega
  subst i
  obtain ⟨bound,hz⟩ := window_layout l hl
  rw [layout.slices _ (by omega) (by omega),hz,Nat.mul_zero,Nat.add_zero]
  exact ByteArray.extract_eq_empty_iff.mpr (by omega)

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm.FS Lvm.X RecursionFast.PaperTheorem Finset
open Table (rest Assignment complete frozen total)
open OpeningDraw (blocks start threshold grind draws ceilingRows)
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section


theorem window_hit {s : Sites} {w : Windows} {L : Log} {vk c : Digest} {p : Proof}
    {f : Wire.Front} {a : Wire.Answers} {l : Fin 3} {i : Nat}
    (clean : ¬ FullBad L) (hi : i < L.length)
    (ok : (Wire.verify Wire.decision vk c p).runLog L = some true)
    (hd : Wire.decode vk c p = some f)
    (rep : Merkle.replay L f 358 0 .empty #[] = some a)
    (eq : L[i].1 = request f a (start l))
    (cause : segment a (start l) (blocks l) ∈
        accepted l (s l (rest keys (L.take i)) (past f a (start l)) L[i].1) ∨
      l ≠ 2 ∧ fieldDraw (ans a (start l + blocks l)) ∈
        w.bad l (rest keys (L.take i)) L[i].1 (segment a (start l) (blocks l))) :
    Hit (windowPlan s w) 0 (rest keys L) := by
  have layout := Merkle.decoded_layout hd
  obtain ⟨seed,cap⟩ := Merkle.layout_bounds hd layout
  have all := verified_trace ok hd rep
  have prior : ∀ j < 358, Entry (rest keys L) f a j := fun j hj => rest_entry seed (all j hj)
  have nd : ¬FullBad (rest keys L) := sublog_clean clean List.filter_sublist
  obtain ⟨k,hk,hq,hpre⟩ := rest_index L i hi (by rw [eq]; exact chain_outside seed a _)
  have key : (rest keys L)[k].1 = request f a (start l) := (congrArg Prod.fst hq).trans eq
  have bound := (squeeze_layout l).1
  have pos := (OpeningDraw.frozen l).2.2.1
  have hist := history_eq nd seed cap prior (start l) (by omega) k hk key
  have sel : windowPlan s w ((rest keys L).take k) (rest keys L)[k].1 =
      windowAt w l (rest keys (L.take i)) L[i].1
        (s l (rest keys (L.take i)) (past f a (start l)) L[i].1) := by
    unfold windowPlan
    rw [hist]
    dsimp only
    rw [past_length,level_start,ite_eq_left rfl,hpre,hq]
  refine ⟨k,Nat.zero_le _,hk,?_⟩
  rw [sel,windowAt]
  by_cases hl : l = 2
  · rw [ite_eq_left hl]
    refine ⟨nd,segment a (start l) (blocks l),cause.resolve_right (fun h => h.1 hl),?_⟩
    rw [key]; exact segment_recorded prior _ _ bound (squeeze_empty layout l)
  rw [ite_eq_right hl]
  refine ⟨nd,segment a (start l) (blocks l+1),?_,?_⟩
  · rcases cause with op | ⟨_,bad⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,op⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,
        mem_filter.mpr ⟨mem_univ _,(verified_segment ok hd rep l).2⟩,bad⟩)
  · rw [key]; exact segment_recorded prior _ _ (window_layout l hl).1 (window_empty layout l hl)

theorem escape_window {s : Sites} {L : Log} (w : Windows) (h : Escape (restricted s) L) :
    Hit (windowPlan s w) 0 (rest keys L) := by
  obtain ⟨clean,vk,c,p,f,a,l,i,hi,ok,hd,rep,eq,small,inside⟩ := h
  apply window_hit clean hi ok hd rep eq
  exact Or.inl (mem_filter.mpr ⟨mem_univ _,small,a,fun _ => rfl,(verified_segment ok hd rep l).2,inside⟩)

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open Lvm.FS
open scoped NNReal
open OpeningDraw (blocks start threshold grind)
open Table (rest)

def CoversSwitch (w : Windows) (l : Fin 3) (L : Log) (f : Front) (a : Answers)
    (xs : Wire.Opened) (r : E2) (T : E2[X]) : Prop :=
  ∀ i, ∀ hi : i < L.length, L[i].1 = request f a (start l) →
    switchBad r T (switchChecks l f a xs) ⊆
      w.bad l (rest keys (L.take i)) L[i].1 (segment a (start l) (blocks l))

theorem window_switch {s : Sites} {w : Windows} {L : Log} {vk c : Digest} {p : Proof}
    {f : Front} {a : Answers} {l : Fin 3} {xs : Wire.Opened}
    {k : Nat} {hi : Array FE2} {al : List FE2} {sa : Array FE2}
    {t : FE2 × FE2} {x : E2} {T : E2[X]}
    (clean : ¬ Merkle.Bad L) (hl : l ≠ 2)
    (ok : (Wire.verify Wire.decision vk c p).runLog L = some true)
    (hd : Wire.decode vk c p = some f)
    (rep : Merkle.replay L f 358 0 .empty #[] = some a)
    (no : ¬ Hit (windowPlan s w) 0 (rest keys L))
    (cover : CoversSwitch w l L f a xs (x - t.1.toE2) T)
    (eq : (batchWith x (lowTerm k hi T) (switchChecks l f a xs)).eval
      (Wire.draw a (start l + blocks l)).toE2 =
      (Wire.switchEq k (Wire.draw a (start l + blocks l)) (switchChecks l f a xs) hi al sa t).1.toE2) :
    x = t.1.toE2 ∧ ChecksHold (switchChecks l f a xs) T := by
  apply switch_sound _ eq
  intro bad
  have bound := (window_layout l hl).1
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp (verified_trace ok hd rep (start l) (by omega)).1
  have req : L[i].1 = request f a (start l) := congrArg Prod.fst he
  exact no (window_hit (fun h => clean (.inl h)) hi ok hd rep req
    (Or.inr ⟨hl,cover i hi req bad⟩))

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open Lvm.FS
open scoped NNReal
open OpeningDraw (blocks start threshold grind)
open Table (rest)

structure SwitchCase where
  prior : E2
  target : E2[X]
  checks : List Wire.Check

def SwitchCase.roots (b : SwitchCase) := switchBad b.prior b.target b.checks

def checkLimit (l : Fin 3) : Nat := if l = 0 then 33 else if l = 1 then 24 else 0

def Predictions := (l : Fin 3) → Log → ByteArray → Draw (blocks l) → Finset SwitchCase

def boundedPredictions (B : Predictions) (l : Fin 3) (R : Log) (q : ByteArray)
    (d : Draw (blocks l)) :=
  if (B l R q d).card ≤ 2 then
    (B l R q d).filter fun b => b.checks.length ≤ checkLimit l
  else ∅

theorem prediction_bound (B : Predictions) (l : Fin 3) (R : Log) (q : ByteArray)
    (d : Draw (blocks l)) :
    ((boundedPredictions B l R q d).biUnion SwitchCase.roots).card ≤ OpeningDraw.glue l := by
  have two : (boundedPredictions B l R q d).card ≤ 2 := by
    unfold boundedPredictions
    split
    next h => exact (card_filter_le _ _).trans h
    next => simp
  have each (b) (h : b ∈ boundedPredictions B l R q d) :
      b.roots.card ≤ checkLimit l := by
    unfold boundedPredictions at h
    split at h
    · exact (batch_count _ _ _).trans (mem_filter.mp h).2
    · simp at h
  refine card_biUnion_le.trans ((sum_le_sum each).trans ?_)
  rw [sum_const,smul_eq_mul]
  exact (Nat.mul_le_mul_right _ two).trans (by fin_cases l <;> decide)

def pairedWindows (other : Plan) (B : Predictions) : Windows where
  other := other
  bad := fun l R q d => (boundedPredictions B l R q d).biUnion SwitchCase.roots
  cap := prediction_bound B

theorem prediction_cover {B : Predictions} {l : Fin 3} {L : Log} {f : Front} {a : Answers}
    {xs : Wire.Opened} {r : E2} {T : E2[X]} (other : Plan) (hl : l ≠ 2)
    (hx : Openings L f a l xs)
    (predict : ∀ i, ∀ h : i < L.length, L[i].1 = request f a (start l) →
      let bs := B l (rest keys (L.take i)) L[i].1 (segment a (start l) (blocks l))
      bs.card ≤ 2 ∧ (⟨r,T,switchChecks l f a xs⟩ : SwitchCase) ∈ bs) :
    CoversSwitch (pairedWindows other B) l L f a xs r T := by
  intro i hi eq z hz
  obtain ⟨cap,mem⟩ := predict i hi eq
  apply mem_biUnion.mpr
  refine ⟨⟨r,T,switchChecks l f a xs⟩,?_,hz⟩
  rw [boundedPredictions,ite_eq_left cap]
  refine mem_filter.mpr ⟨mem,?_⟩
  change (switchChecks l f a xs).length ≤ checkLimit l
  rw [switch_length hx hl]
  fin_cases l <;> first | decide | exact False.elim (hl rfl)

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open Wire (Answers Front Opened)
open Table (Assignment)
open OpeningDraw (start draws)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

variable {L : Log} {f : Front} {a : Answers} {l : Fin 3}
open Table (rest complete)
open OpeningDraw (blocks)
open Samples (Position)

def predictedRow (l : Fin 3) (u : Assignment keys) (R : Log) (f : Front)
    (j : Nat) : Nat × ByteArray :=
  if h : j < 2^Roots.height l then
    let i : Position l := ⟨j,h⟩
    (Wire.le (Wire.bytes (u (pointKey i))) (8*(j%4)) 8,RowFold.payload R f i)
  else (0,.empty)

theorem predicted_row {i j : Nat} {r : Nat × ByteArray}
    (clean : ¬ Merkle.Bad L)
    (hist : History (L.take i) (request f a (start l)) (past f a (start l)))
    (hs : LoggedSample L (Roots.root f l) l j r) (u : Assignment keys) :
    predictedRow l (complete L u) (rest keys (L.take i)) f j = r := by
  obtain ⟨hj,shape,pl,_⟩ := sample_bytes hs u
  rw [predictedRow,dite_eq_left hj]
  refine Prod.ext ?_ ?_
  · obtain ⟨_,hx,_⟩ := hs
    have e : Table.answer L (pointKey (l := l) ⟨j,hj⟩).val = DomainLog.lookup L l.val (j/4) := rfl
    dsimp only [Table.complete]
    rw [e]
    unfold Basis.logged at hx
    dsimp only at hx
    cases he : DomainLog.lookup L l.val (j/4) with
    | none => simp [he] at hx
    | some d => simpa [he] using hx
  · dsimp only [RowFold.payload]
    rw [prefix_bytes clean hist _ (Or.inl shape)]
    exact pl

def predictedIndices (l : Fin 3) (d : Draw (blocks l)) :=
  (List.range (draws l)).map fun i =>
    if h : i / 5 < blocks l then
      OpeningDraw.digit (Roots.height l) (OpeningDraw.low (d ⟨i/5,h⟩)) (i%5)
    else 0

theorem predict_indices (l : Fin 3) (a : Answers) :
    predictedIndices l (segment a (start l) (blocks l)) =
      Wire.positions a (start l) (Roots.height l) (draws l) := by
  unfold predictedIndices Wire.positions
  apply List.map_congr_left
  intro i hi
  have fit : draws l ≤ 5 * blocks l := by fin_cases l <;> decide
  have lt := List.mem_range.mp hi
  rw [dite_eq_left (show i / 5 < blocks l by omega),(OpeningDraw.frozen l).1]
  rfl

theorem predict_openings {i : Nat} {xs : Opened}
    (clean : ¬ Merkle.Bad L)
    (hist : History (L.take i) (request f a (start l)) (past f a (start l)))
    (hx : Openings L f a l xs) (u : Assignment keys) :
    (predictedIndices l (segment a (start l) (blocks l))).map
      (predictedRow l (complete L u) (rest keys (L.take i)) f) = xs := by
  rw [predict_indices]
  unfold Openings at hx
  generalize Wire.positions a (start l) (Roots.height l) (draws l) = js at hx ⊢
  induction hx with
  | nil => rfl
  | cons h _ ih => rw [List.map_cons,predicted_row clean hist h u,ih]

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open Lvm.FS
open scoped NNReal
open OpeningDraw (blocks start threshold grind)
open Table (rest)
variable {n : Nat} {f g : Front} {a b : Answers} {l : Fin 3}

theorem View.sample_list (h : View n f a g b) (seed m k count : Nat)
    (bound : seed + count*(m+1) ≤ n) (early : k ≤ n) :
    Wire.samples f a seed m k count = Wire.samples g b seed m k count := by
  have draw (i : Nat) (hi : i < n) : Wire.draw a i = Wire.draw b i :=
    congrArg fe2OfAns (past_eq h.prior hi).2
  unfold Wire.samples
  refine List.map_congr_left fun i hi => ?_
  have step := Nat.mul_le_mul_right (m+1) (show i+1 ≤ count from List.mem_range.mp hi)
  rw [Nat.add_mul,one_mul] at step
  have e : ((List.range m).map fun j => Wire.draw a (seed+i*(m+1)+1+j)) =
      ((List.range m).map fun j => Wire.draw b (seed+i*(m+1)+1+j)) := by
    refine List.map_congr_left fun j hj => draw _ ?_
    have := List.mem_range.mp hj
    omega
  dsimp only
  rw [e,draw _ (by omega)]
  simp only [Wire.msg,h.bytes_eq early]

theorem View.move_eq (h : View n f a g b) (m k count seed off : Nat)
    (bound : seed + count*(m+1) ≤ n) (early : k+1 < n) :
    moveAt f a m k count seed off = moveAt g b m k count seed off := by
  have d (i : Nat) (hi : i < n) : Wire.draw a i = Wire.draw b i :=
    congrArg fe2OfAns (past_eq h.prior hi).2
  simp only [moveAt,h.sample_list seed m k count bound (by omega),d k (by omega),d _ early,
    Wire.msg,h.bytes_eq (show k ≤ n by omega)]

theorem View.first_eq (h : View n f a g b) (bound : 252 ≤ n) :
    firstChecks f a = firstChecks g b := by
  unfold firstChecks firstMoves incomingFirst
  rw [h.move_eq 6 220 0 0 0 (by omega) (by omega),
    h.move_eq 5 228 1 222 1 (by omega) (by omega),
    h.move_eq 4 235 1 230 1 (by omega) (by omega),
    h.move_eq 3 241 1 237 1 (by omega) (by omega),
    h.move_eq 2 246 1 243 1 (by omega) (by omega),
    h.move_eq 1 250 1 248 1 (by omega) (by omega),
    h.sample_list 3 6 45 6 (by omega) (by omega)]

theorem View.middle_eq (h : View n f a g b) (bound : 305 ≤ n) :
    middleChecks f a = middleChecks g b := by
  unfold middleChecks middleMoves incomingMiddle
  rw [h.move_eq 4 288 0 0 0 (by omega) (by omega),
    h.move_eq 3 294 1 290 1 (by omega) (by omega),
    h.move_eq 2 299 1 296 1 (by omega) (by omega),
    h.move_eq 1 303 1 301 1 (by omega) (by omega),
    h.sample_list 252 4 282 6 (by omega) (by omega)]

theorem View.checks_eq (h : View (start l) f a g b) (xs : Wire.Opened) :
    switchChecks l f a xs = switchChecks l g b xs := by
  rw [switchChecks,switchChecks,h.rounds_eq]
  by_cases hl : l = 0
  · rw [ite_eq_left hl,ite_eq_left hl,h.first_eq (by subst l; decide)]
  · rw [ite_eq_right hl,ite_eq_right hl,h.middle_eq (by fin_cases l <;> first | decide | contradiction)]

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open Lvm.FS
open scoped NNReal
open OpeningDraw (blocks start threshold grind)
open Table (rest)
open Lvm6.Balanced.Basis (rowTarget)
variable {l : Fin 3} {L : Log} {f g : Front} {a b : Answers}
  {vk c : Digest} {p : Proof} {v : Input} {xs : Wire.Opened}

theorem View.predicted_eq (h : View (start l) f a g b) (u : Assignment keys) (R : Log) :
    predictedRow l u R f = predictedRow l u R g := by
  funext j
  unfold predictedRow
  split
  · simp only [RowFold.payload,Rows.atRow,h.root_eq]
  · rfl

def switchInputs (u : Assignment keys) (l : Fin 3) (R : Log) (q : ByteArray)
    (d : Draw (blocks l)) : E2[X] × List Wire.Check :=
  let t := history R q
  if h : ∃ x, Represents l t q x then
    let x := h.choose
    let rows := (predictedIndices l d).map (predictedRow l u R x.f)
    (rowTarget l x.p (DensePruning.probeRule u l R t q),switchChecks l x.f x.a rows)
  else (0,[])

theorem switch_inputs_fixed {i : Nat} (hi : i < L.length)
    (req : L[i].1 = request f a (start l))
    (clean : ¬ Merkle.Bad L)
    (ok : (Wire.verify Wire.decision vk c p).runLog L = some true)
    (hd : Wire.decode vk c p = some f)
    (rep : Merkle.replay L f 358 0 .empty #[] = some a)
    (u : Assignment keys) (hx : Openings L f a l xs)
    (lo : SameLow l (DensePruning.probeRule (complete L u) l (rest keys (L.take i))
      (past f a (start l)) L[i].1) v) :
    switchInputs (complete L u) l (rest keys (L.take i)) L[i].1
      (segment a (start l) (blocks l)) = (rowTarget l p v,switchChecks l f a xs) := by
  have layout := Merkle.decoded_layout hd
  obtain ⟨seed,cap⟩ := Merkle.layout_bounds hd layout
  have all := verified_trace ok hd rep
  have lt : start l < 358 := by fin_cases l <;> decide
  have hist := past_history (fun h => clean (.inl h)) seed cap all (start l) lt i hi req i le_rfl
  have prior : ∀ j < 358, Entry (rest keys L) f a j := fun j hj => rest_entry seed (all j hj)
  have nd : ¬FullBad (rest keys L) := sublog_clean (fun h => clean (.inl h)) List.filter_sublist
  obtain ⟨k,hk,hq,hpre⟩ := rest_index L i hi (by rw [req]; exact chain_outside seed a _)
  have key := (congrArg Prod.fst hq).trans req
  have eq := history_eq nd seed cap prior (start l) lt k hk key
  rw [hpre,hq] at eq
  have ex : ∃ x, Represents l (past f a (start l)) L[i].1 x :=
    ⟨⟨vk,c,p,f,a,hd⟩,rfl,req.symm⟩
  have view : View (start l) ex.choose.f ex.choose.a f a :=
    ⟨ex.choose_spec.1,ex.choose_spec.2.trans req⟩
  unfold switchInputs
  dsimp only
  rw [eq,dite_eq_left ex]
  rw [view.target_eq ex.choose.decoded hd lo,view.predicted_eq,predict_openings clean hist hx u,
    view.checks_eq]

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open Lvm.FS
open scoped NNReal
open OpeningDraw (blocks start threshold grind)
open Table (rest)
open Lvm6.Balanced.Basis
variable {l : Fin 3} {L : Log} {f g : Front} {a b : Answers}
  {vk c : Digest} {p : Proof} {v : Input} {xs : Wire.Opened}

abbrev Priors := Fin 3 → Log → ByteArray → E2[X] → E2

def predictCases (u : Assignment keys) (prior : Priors) : Predictions := fun l R q d =>
  let t := switchInputs u l R q d
  {⟨prior l R q t.1,t.1,t.2⟩}

def ScalarFixed (prior : Priors) (l : Fin 3) (L : Log) (f : Front) (a : Answers)
    (T : E2[X]) (r : E2) : Prop :=
  ∀ i, ∀ h : i < L.length, L[i].1 = request f a (start l) →
    prior l (rest keys (L.take i)) L[i].1 T = r

theorem scalar_cover (other : Plan) (prior : Priors)
    (clean : ¬ Merkle.Bad L) (hl : l ≠ 2)
    (ok : (Wire.verify Wire.decision vk c p).runLog L = some true)
    (hd : Wire.decode vk c p = some f)
    (rep : Merkle.replay L f 358 0 .empty #[] = some a)
    (u : Assignment keys) (hx : Openings L f a l xs)
    (good : DensePruning.Good (complete L u))
    (avoid : ¬ Hit (DensePruning.attempt DensePruning.source (complete L u)) 0 (rest keys L))
    {W : Weight (parentLevel l)} {σ r : E2} {P : Tup E2 (rounds (parentLevel l))}
    (hp : Eligible (parentLevel l) (complete L u) L f
      (Wire.samples f a (DensePruning.seed (parentLevel l)) (rounds (parentLevel l)) (DensePruning.target (parentLevel l)) 6) W σ P)
    (msg : Message (parentLevel l) (P ∘ lanes (parentLevel l)) v)
    (fixed : ScalarFixed prior l L f a (rowTarget l p v) r) :
    CoversSwitch (pairedWindows other (predictCases (complete L u) prior)) l L f a xs r
      (rowTarget l p v) := by
  apply prediction_cover (B := predictCases (complete L u) prior) other hl hx
  intro i hi eq
  obtain ⟨seed,cap⟩ := Merkle.layout_bounds hd (Merkle.decoded_layout hd)
  have bound : start l < 358 := by fin_cases l <;> decide
  have hist := past_history (fun h => clean (.inl h)) seed cap (verified_trace ok hd rep)
    (start l) bound i hi eq i le_rfl
  have lo := DensePruning.rule_fixed clean ok hd rep hist (complete L u) good avoid hp.1 (dense_pass P hp.2.1) msg
  rw [← eq] at lo
  have pin := switch_inputs_fixed hi eq clean ok hd rep u hx lo
  simp only [predictCases,pin,fixed i hi eq,card_singleton,mem_singleton]
  exact ⟨by decide,trivial⟩

end
end Lvm6.Balanced.Adaptive

