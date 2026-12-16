-- Focus interactive log potential. Forest cases adapted from bdf611d.
import FocusNodes
set_option maxHeartbeats 16000000
set_option maxRecDepth 18000
namespace Lvm.Bip

open LeanVM.Parameters RecursionFast Lvm.FS Lvm.FS.Scheme
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Multiproof.TruncatedMerkle (trimDigest trimDigest_idempotent satisfying mem_satisfying)
open Lvm6.Params17BS
open Lvm6.Whir (Snap SnapOK AnsOK AReach ASpec drawDig)
open scoped NNReal

attribute [local irreducible] Finset.univ

open Lvm6.FocusWire Lvm6.FocusWire.Frozen
open Lvm6 (powOKT powOK6T powOK6T_iff)
open LeanVM.Parameters (e2OfE)
open Classical
variable {S : Scheme} {R : Digest → Wit → Prop} (modeX : S.Stmt → BipMode)
def forestBad (L : Log) := FullBad L ∨ BadP17 L ∨ False
noncomputable def forestW (K : KCertMchg S modeX R) (L : Log) : ℝ≥0 :=
  if FullBad L then 0 else if BadP17 L then 1 else sumTP17 modeX K.K0 L + sumTMchg modeX K L
private theorem toNNReal_le_of_le_one {x : ENNReal} {y : ℝ≥0} (hx : x ≤ (y : ENNReal)) :
    x.toNNReal ≤ y :=
  (ENNReal.toNNReal_mono ENNReal.coe_ne_top hx).trans_eq (ENNReal.toNNReal_coe y)

private theorem sum_toNNReal_of_le_one {ι : Type*} (s : Finset ι) (f : ι → ENNReal)
    (hf : ∀ i ∈ s, f i ≠ ⊤) :
    ∑ i ∈ s, (f i).toNNReal = (∑ i ∈ s, f i).toNNReal :=
  (ENNReal.toNNReal_sum hf).symm


theorem forest_step (K : KCertMchg S modeX R) (hNoFS : NoMerkleFS S modeX)
    (hProg : MchgProgOK S modeX)
    (budget : max (K.K0.ε + K.K0.εB) K.εM ≤ 2046 / 2^139)
    (L : Log) (q : ByteArray) (hl : L.length < logCap) (hfbL : ¬FullBad L)
    (hs : SnapSafe L) (small : forestW modeX K L < 1) (hq : q ∉ L.map Prod.fst) :
    ∑ a : Digest, forestW modeX K (L ++ [(q,a)]) ≤
      (forestW modeX K L + if relevant q then 0 else 2046 / 2^139)*2^256 := by
  have hp17L : ¬BadP17 L := by
    intro bad
    simp [forestW,hfbL,bad] at small
  rw [forestW,ite_eq_right hfbL,ite_eq_right hp17L] at small ⊢
  have hsmchg : sumTMchg modeX K L < 1 := lt_of_le_of_lt le_add_self small
  set D1 := ∑ j ∈ Finset.range L.length, tdropP17 modeX K.K0 L q j
  set D2 := ∑ j ∈ Finset.range L.length, tdropMchg modeX K L q j
  have hD1 : D1 ≤ sumTP17 modeX K.K0 L := Finset.sum_le_sum fun j _ => tdropP17_le modeX K.K0 L q j
  have hD2 : D2 ≤ sumTMchg modeX K L := Finset.sum_le_sum fun j _ => tdropMchg_le modeX K L q j
  set X1 := sumTP17 modeX K.K0 L - D1
  set X2 := sumTMchg modeX K L - D2
  have hXD1 : X1 + D1 = sumTP17 modeX K.K0 L := tsub_add_cancel_of_le hD1
  have hXD2 : X2 + D2 = sumTMchg modeX K L := tsub_add_cancel_of_le hD2
  have hX1le : X1 ≤ sumTP17 modeX K.K0 L := by rw [← hXD1]; exact le_self_add
  have hX2le : X2 ≤ sumTMchg modeX K L := by rw [← hXD2]; exact le_self_add
  have hgood1 : ∀ a, ¬ forestBad (L ++ [(q, a)]) →
      sumTP17 modeX K.K0 (L ++ [(q, a)]) = X1 + termP17 modeX K.K0 (L ++ [(q, a)]) L.length := by
    intro a ha
    have h1 := sumTP17_good modeX K.K0 (fun hf => ha (Or.inl hf)) (fun hp => ha (Or.inr (Or.inl hp))) hq
    rw [← hXD1, add_right_comm] at h1
    exact add_right_cancel h1
  have hgood2 : ∀ a, ¬ forestBad (L ++ [(q, a)]) →
      sumTMchg modeX K (L ++ [(q, a)]) = X2 + termMchg modeX K (L ++ [(q, a)]) L.length := by
    intro a ha
    have h1 := sumTMchg_good modeX K (fun hf => ha (Or.inl hf)) hq
    rw [← hXD2, add_right_comm] at h1
    exact add_right_cancel h1
  -- Helper for non-FS queries (`qTag q ≠ 3`): zero new P17 and zero new MCHG nodes
  have hno_nodes : qTag q ≠ 3 →
      ∀ a, ¬ forestBad (L ++ [(q, a)]) →
        termP17 modeX K.K0 (L ++ [(q, a)]) L.length = 0 ∧
        termMchg modeX K (L ++ [(q, a)]) L.length = 0 := by
    intro hne3 a ha
    obtain ⟨hns1, hnc1, hns2, hnc2⟩ := hNoFS L q hne3
    constructor
    · apply termP17_of_not_node
      rintro ⟨I, hI⟩
      rcases (isNodeP17_new S modeX (fun h => ha (Or.inl h)) (fun h => ha (Or.inr (Or.inl h))) I).mp hI with
        ⟨x, hx, _⟩ | ⟨i, I₀, msg, k, hs, hb', caps, hC, _⟩
      · exact hns1 ⟨x, hx⟩
      · exact hnc1 ⟨i, I₀, msg, k, hs, hb', caps, hC⟩
    · apply termMchg_of_not_node
      rintro ⟨I, hI⟩
      rcases (isNodeMchg_new S modeX I).mp hI with
        ⟨x, hx, _⟩ | ⟨i, I₀, msg, k', h', caps', jcs', hC, _⟩
      · exact hns2 ⟨x, hx⟩
      · exact hnc2 ⟨i, I₀, msg, k', h', caps', jcs', hC⟩

  have drop : ∀ a, ¬forestBad (L ++ [(q,a)]) →
      forestW modeX K (L ++ [(q,a)]) =
      X1 + X2 + (termP17 modeX K.K0 (L ++ [(q,a)]) L.length +
         termMchg modeX K (L ++ [(q,a)]) L.length) := by
    intro a ha
    rw [forestW,ite_eq_right (fun h => ha (.inl h)),ite_eq_right (fun h => ha (.inr (.inl h))),
      hgood1 a ha,hgood2 a ha]
    ring
  have count := card_badP17_snoc (q:=q) hp17L hl
  by_cases tag : qTag q = 3
  · have hne0 : qTag q ≠ 0 := by rw [tag]; decide
    rw [ite_eq_right hne0] at count
    have no17 (a : Digest) : ¬ BadP17 (L ++ [(q,a)]) := by
      intro bad
      have mem := (mem_satisfying (fun a => BadP17 (L ++ [(q,a)])) a).mpr bad
      exact (not_lt.mpr count) (Finset.card_pos.mpr ⟨_,mem⟩)
    have nr : ¬relevant q := by
      simp only [relevant,Bool.or_eq_true,beq_iff_eq]
      rintro (h|h) <;> simp [qTag,qTagLen,h] at tag
    rw [ite_eq_right nr]
    -- Master bound given upper bounds `newF1, newF2` on the newly created P17 and MCHG node terms
    suffices hsuff : ∀ (newF1 newF2 : Digest → ℝ≥0),
        (∀ a, ¬ forestBad (L ++ [(q, a)]) → termP17 modeX K.K0 (L ++ [(q, a)]) L.length ≤ newF1 a) →
        (∀ a, ¬ forestBad (L ++ [(q, a)]) → termMchg modeX K (L ++ [(q, a)]) L.length ≤ newF2 a) →
        ∑ a : Digest, (newF1 a + newF2 a) ≤
          2 ^ 256 * (D1 + D2 + max (K.K0.ε + K.K0.εB) K.εM) →

        ∑ a : Digest, forestW modeX K (L ++ [(q,a)]) ≤
          (sumTP17 modeX K.K0 L + sumTMchg modeX K L + 2046 / 2^139)*2^256 by
      -- First prove disjointness between P17 and MCHG node creation at `L.length`
      have hdisj_seed_p17_mchg : ∀ x₁ x₂, SeedQP17 S modeX L q x₁ → SeedQMchg S modeX L q x₂ → False := by
        rintro x₁ x₂ ⟨_, hm1, r₁, a₁, h01, hq1, _⟩ ⟨_, hm2, r₂, a₂, h02, hq2, _⟩
        have hrr := idx_eq_of_fst (nodup_fst_of_not_fullBad hfbL) h01 h02 rfl
        subst hrr; rw [h01] at h02; simp only [Option.some.injEq, Prod.mk.injEq, true_and] at h02; subst h02
        have hqeq : S.seedQ a₁ x₁ = S.seedQ a₁ x₂ := hq1.symm.trans hq2
        have hx := S.enc_inj (toQ_append_inj hqeq).2
        subst hx; rw [hm1] at hm2; cases hm2
      have hdisj_seed_child_pm : ∀ x i I₀ msg k' h' caps' jcs',
          SeedQP17 S modeX L q x → ChildQMchg S modeX L q i I₀ msg k' h' caps' jcs' → False := by
        rintro x i I₀ msg k' h' caps' jcs' ⟨_, _, r, a₀, h0, hq1, _⟩ ⟨hI, ⟨qi, ai, hi, hq2⟩, _, _⟩
        have ha := (toQ_append_inj (hq1.symm.trans hq2)).1
        have hri := idx_eq_of_snd (nodup_snd_of_not_fullBad hfbL) h0 hi ha; subst hri
        obtain ⟨e, he, hsz⟩ := isNodeMchg_size hI
        rw [h0] at he; simp only [Option.some.injEq] at he; subst he
        simp only [size_toQ] at hsz; have := S.q0_short; omega
      have hdisj_seed_child_mp : ∀ x i I₀ msg k hs hb' caps,
          SeedQMchg S modeX L q x → ChildQP17 S modeX L q i I₀ msg k hs hb' caps → False := by
        rintro x i I₀ msg k hs hb' caps ⟨_, _, r, a₀, h0, hq1, _⟩ ⟨hI, ⟨qi, ai, hi, hq2⟩, _, _⟩
        have ha := (toQ_append_inj (hq1.symm.trans hq2)).1
        have hri := idx_eq_of_snd (nodup_snd_of_not_fullBad hfbL) h0 hi ha; subst hri
        obtain ⟨e, he, hsz⟩ := isNodeP17_size hI
        rw [h0] at he; simp only [Option.some.injEq] at he; subst he
        simp only [size_toQ] at hsz; have := S.q0_short; omega
      have hdisj_child : ∀ i₁ I₁ msg₁ k₁ hs hb' caps i₂ I₂ msg₂ k₂ h' caps' jcs',
          ChildQP17 S modeX L q i₁ I₁ msg₁ k₁ hs hb' caps →
          ChildQMchg S modeX L q i₂ I₂ msg₂ k₂ h' caps' jcs' → False := by
        rintro i₁ I₁ msg₁ k₁ hs hb' caps i₂ I₂ msg₂ k₂ h' caps' jcs'
          ⟨hI1, ⟨_, a₁, hi1, hq1⟩, _, _⟩ ⟨hI2, ⟨_, a₂, hi2, hq2⟩, _, _⟩
        have ha := (toQ_append_inj (hq1.symm.trans hq2)).1
        have hii := idx_eq_of_snd (nodup_snd_of_not_fullBad hfbL) hi1 hi2 ha; subst hii
        exact isNodeMchg_disjoint_p17 hfbL hI1 hI2
      -- Case 1: `SeedQP17`
      by_cases hsp : ∃ x, SeedQP17 S modeX L q x
      · obtain ⟨x, hx⟩ := hsp
        refine hsuff (fun _ => gterm K.K0 (S.seedNI x)) (fun _ => 0) (fun a ha => ?_) (fun a ha => ?_) ?_
        · have hN := (isNodeP17_new S modeX (fun h => ha (Or.inl h)) (fun h => ha (Or.inr (Or.inl h)))
            (S.seedNI x)).mpr (Or.inl ⟨x, hx, rfl⟩)
          rw [termP17_of_node modeX K.K0 (fun h => ha (Or.inl h)) hN]
          exact contrib_le_gterm K.K0 _ _ _
        · rw [termMchg_of_not_node]
          rintro ⟨I, hI⟩
          rcases (isNodeMchg_new S modeX I).mp hI with ⟨x', hx', _⟩ | ⟨i, I₀, msg, k', h', caps', jcs', hC, _⟩
          · exact hdisj_seed_p17_mchg x x' hx hx'
          · exact hdisj_seed_child_pm x i I₀ msg k' h' caps' jcs' hx hC
        · simp only [add_zero, Finset.sum_const, Finset.card_univ, fintype_card_digest, nsmul_eq_mul,
            Nat.cast_pow, Nat.cast_ofNat]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine (group_le K.K0 (x := x) VerifierProgram.Reachable.nil trivial (after_nil _)).trans ?_
          exact le_trans (le_max_left _ _) (le_add_of_nonneg_left zero_le)
      -- Case 2: `ChildQP17`
      · by_cases hcp : ∃ i I₀ msg k hs hb' caps, ChildQP17 S modeX L q i I₀ msg k hs hb' caps
        · obtain ⟨i, I₀, msg, k, hs, hb', caps, hC⟩ := hcp
          refine hsuff (fun a => gterm K.K0 (S.childNI I₀.x k hs hb' caps a)) (fun _ => 0)
            (fun a ha => ?_) (fun a ha => ?_) ?_
          · have hN := (isNodeP17_new S modeX (fun h => ha (Or.inl h)) (fun h => ha (Or.inr (Or.inl h))) _).mpr
              (Or.inr ⟨i, I₀, msg, k, hs, hb', caps, hC, rfl⟩)
            rw [termP17_of_node modeX K.K0 (fun h => ha (Or.inl h)) hN]
            exact contrib_le_gterm K.K0 _ _ _
          · rw [termMchg_of_not_node]
            rintro ⟨I, hI⟩
            rcases (isNodeMchg_new S modeX I).mp hI with ⟨x', hx', _⟩ | ⟨i', I₀', msg', k', h', caps', jcs', hC', _⟩
            · exact hdisj_seed_child_mp x' i I₀ msg k hs hb' caps hx' hC
            · exact hdisj_child i I₀ msg k hs hb' caps i' I₀' msg' k' h' caps' jcs' hC hC'
          · simp only [add_zero]
            rw [sum_child]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            obtain ⟨hI, ⟨qi, ai, hi, hqeq⟩, hcap, hst⟩ := hC
            by_cases hm : msg = []
            · subst hm
              obtain ⟨ho, hhb, -⟩ := ((S.atS _).steps_nil_iff _ _ _).mp hst
              simp only at ho hhb; subst hhb
              have hg : gterm K.K0 I₀ ≤ D1 := by
                have hiL : i < L.length := (List.getElem?_eq_some_iff.mp hi).1
                have hq' : toQ (qi, ai).2.toList = q := by rw [hqeq]; simp
                have hcont : S.Cont I₀ := ⟨k, hs, ho⟩
                have ht : tdropP17 modeX K.K0 L q i = gterm K.K0 I₀ := by
                  unfold tdropP17
                  rw [ite_eq_left ⟨I₀, hI, hcont, (qi, ai), hi, hq'⟩, termP17_of_node modeX K.K0 hfbL hI]
                  unfold contrib
                  rw [ite_eq_right]
                  rintro ⟨-, e, he, hm⟩
                  rw [hi, Option.some.injEq] at he; subst he; exact hq (hq' ▸ hm)
                rw [← ht]
                exact Finset.single_le_sum (fun j _ => zero_le) (Finset.mem_range.mpr hiL)
              have heq : (if (K.K0.cert I₀.x).D I₀.st.hb then escR (K.K0.cert I₀.x).D hs (.sample k) else 0) +
                  (if ¬ K.K0.B I₀.x I₀.st.hb then escR (fun h => ¬ K.K0.B I₀.x h) hs (.sample k) else 0) = gterm K.K0 I₀ := by
                unfold gterm
                rw [← escR_opens' _ ho, ← escR_opens' _ ho]
              rw [heq]
              exact le_trans hg (le_trans le_self_add le_self_add)
            · obtain ⟨-, hbd⟩ := (S.atS _).steps_inv (wellShaped_wordOfP17 S L) (nodeP17_inv hI) _ hst
              obtain ⟨pb, h1, h2, h3, h4⟩ := hbd (by
                simp only [List.length_nil]; exact List.length_pos_of_ne_nil hm)
              simp only at h1 h2 h3 h4
              rw [← escR_opens' _ h4, ← escR_opens' _ h4]
              exact (group_le K.K0 h1 h3 h2).trans (le_trans (le_max_left _ _) (le_add_of_nonneg_left zero_le))
        -- Case 3: `SeedQMchg`
        · by_cases hsm : ∃ x, SeedQMchg S modeX L q x
          · obtain ⟨x, hx⟩ := hsm
            refine hsuff (fun _ => 0) (fun _ => gtermMchg modeX K (seedMchgNI S x))
              (fun a ha => ?_) (fun a ha => ?_) ?_
            · rw [termP17_of_not_node]
              rintro ⟨I, hI⟩
              rcases (isNodeP17_new S modeX (fun h => ha (Or.inl h)) (fun h => ha (Or.inr (Or.inl h))) I).mp hI with
                ⟨x', hx', _⟩ | ⟨i, I₀, msg, k, hs, hb', caps, hC, _⟩
              · exact hsp ⟨x', hx'⟩
              · exact hcp ⟨i, I₀, msg, k, hs, hb', caps, hC⟩
            · have hN := (isNodeMchg_new S modeX (a := a) (seedMchgNI S x)).mpr (Or.inl ⟨x, hx, rfl⟩)
              rw [termMchg_of_node modeX K (fun h => ha (Or.inl h)) hN]
              exact contribMchg_le_gterm modeX K _ _ _
            · have h0 : gtermMchg modeX K (seedMchgNI S x) = 0 := by
                unfold gtermMchg seedMchgNI
                rw [dite_eq_left ⟨hx.1, hx.2.1⟩, (K.specM x hx.1 hx.2.1).start_V [] [] rfl]
                simp
              simp [h0]
          -- Case 4: `ChildQMchg`
          · by_cases hcm : ∃ i I₀ msg k' h' caps' jcs', ChildQMchg S modeX L q i I₀ msg k' h' caps' jcs'
            · obtain ⟨i, I₀, msg, k', h', caps', jcs', hC⟩ := hcm
              refine hsuff (fun _ => 0) (fun a => gtermMchg modeX K (childMchgNI S L L.length I₀ msg k' h' caps' jcs' a))
                (fun a ha => ?_) (fun a ha => ?_) ?_
              · rw [termP17_of_not_node]
                rintro ⟨I, hI⟩
                rcases (isNodeP17_new S modeX (fun h => ha (Or.inl h)) (fun h => ha (Or.inr (Or.inl h))) I).mp hI with
                  ⟨x', hx', _⟩ | ⟨i', I₀', msg', k, hs, hb', caps, hC', _⟩
                · exact hsp ⟨x', hx'⟩
                · exact hcp ⟨i', I₀', msg', k, hs, hb', caps, hC'⟩
              · have hN := (isNodeMchg_new S modeX (a := a) (childMchgNI S L L.length I₀ msg k' h' caps' jcs' a)).mpr
                  (Or.inr ⟨i, I₀, msg, k', h', caps', jcs', hC, rfl⟩)
                rw [termMchg_of_node modeX K (fun h => ha (Or.inl h)) hN]
                exact contribMchg_le_gterm modeX K _ _ _
              · simp only [zero_add]
                obtain ⟨hI₀, ⟨qi, ai, hi, hqeq⟩, hcap, hb⟩ := hC
                obtain ⟨hvx, hmx⟩ := isNodeMchg_mode hI₀
                have hInv₀ := nodeMchg_inv hProg hfbL hs hI₀
                set AS := K.specM I₀.x hvx hmx
                set σ := logSnap S L caps' jcs'
                have hiL : i < L.length := (List.getElem?_eq_some_iff.mp hi).1
                -- Express the sum over `a : Digest` via `S.chal_sum` and `AS.sample`
                have hsum_step : ∀ (σs_pre : List Snap),
                    AReach (S.P I₀.x) [] [] h' σs_pre →
                    (S.P I₀.x).after h' = some (.sample k') →
                    SnapOK h' σ →
                    (∀ a : Digest, gtermMchg modeX K (childMchgNI S L L.length I₀ msg k' h' caps' jcs' a) =
                      (AS.V [] (h' ++ [.sample (S.chal a)]) (σs_pre ++ [σ])).toNNReal) →
                    ∑ a : Digest, gtermMchg modeX K (childMchgNI S L L.length I₀ msg k' h' caps' jcs' a) ≤
                      2 ^ 256 * (AS.V [] h' σs_pre).toNNReal := by
                  intro σs_pre hA_pre hP_pre hSnap_pre hgt_eq
                  have hcs := S.chal_sum (f := fun c : E => (AS.V [] (h' ++ [.sample c]) (σs_pre ++ [σ])).toNNReal)
                  rw [Finset.sum_congr rfl (fun a _ => hgt_eq a), hcs]
                  have hne_top : ∀ c ∈ (Finset.univ : Finset E), AS.V [] (h' ++ [.sample c]) (σs_pre ++ [σ]) ≠ ⊤ :=
                    fun c _ => ne_top_of_le_ne_top ENNReal.one_ne_top (AS.le_one _ _ _)
                  have hne_pre : AS.V [] h' σs_pre ≠ ⊤ :=
                    ne_top_of_le_ne_top ENNReal.one_ne_top (AS.le_one _ _ _)
                  rw [sum_toNNReal_of_le_one Finset.univ _ hne_top]
                  have hsamp := AS.sample σ hA_pre hP_pre (by simpa using hSnap_pre)
                  have hcardE : (Fintype.card E : ENNReal) = (2 : ENNReal) ^ 192 := by
                    rw [BF64.card_ext3, Nat.cast_pow, Nat.cast_ofNat]
                  have hsum_enn : ∑ c : E, AS.V [] (h' ++ [.sample c]) (σs_pre ++ [σ]) ≤
                      (2 : ENNReal) ^ 192 * AS.V [] h' σs_pre := by
                    have hmul := mul_le_mul_of_nonneg_left hsamp (show (0 : ENNReal) ≤ (Fintype.card E : ENNReal) from zero_le)
                    rw [← mul_assoc, ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_ne_zero)
                      (ENNReal.natCast_ne_top _), one_mul, hcardE] at hmul
                    exact hmul
                  have hsum_nn : (∑ c : E, AS.V [] (h' ++ [.sample c]) (σs_pre ++ [σ])).toNNReal ≤
                      (2 : ℝ≥0) ^ 192 * (AS.V [] h' σs_pre).toNNReal := by
                    refine toNNReal_le_of_le_one ?_
                    calc ∑ c : E, AS.V [] (h' ++ [.sample c]) (σs_pre ++ [σ])
                        ≤ (2 : ENNReal) ^ 192 * AS.V [] h' σs_pre := hsum_enn
                      _ = (((2 : ℝ≥0) ^ 192 * (AS.V [] h' σs_pre).toNNReal : ℝ≥0) : ENNReal) := by
                          rw [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat, ENNReal.coe_toNNReal hne_pre]
                  calc (2 : ℝ≥0) ^ 64 * (∑ c : E, AS.V [] (h' ++ [.sample c]) (σs_pre ++ [σ])).toNNReal
                      ≤ (2 : ℝ≥0) ^ 64 * ((2 : ℝ≥0) ^ 192 * (AS.V [] h' σs_pre).toNNReal) :=
                        mul_le_mul_of_nonneg_left hsum_nn zero_le
                    _ = (2 : ℝ≥0) ^ 256 * (AS.V [] h' σs_pre).toNNReal := by
                        rw [← mul_assoc, ← pow_add, show (64 : ℕ) + 192 = 256 from rfl]
                by_cases hmsg : msg = []
                · -- Continuation (`msg = []`): paid 100% by `D2` (`tdropMchg`)!
                  unfold MchgBridge at hb; rw [ite_eq_left hmsg] at hb
                  obtain ⟨hIp, rfl, rfl, rfl⟩ := hb
                  have hSnap : SnapOK I₀.h σ := snapOK_logSnap S hs hInv₀.hAl hInv₀.hCaps
                  have hsum1 := hsum_step I₀.σs hInv₀.hA (hIp ▸ hInv₀.hP) hSnap (fun a => by
                    have hch : childMchgNI S L L.length I₀ msg k' I₀.h I₀.caps I₀.jcs a =
                        ⟨I₀.x, k' (S.chal a), I₀.h ++ [.sample (S.chal a)], I₀.σs ++ [σ], I₀.gjs ++ [L.length],
                          I₀.caps, I₀.jcs⟩ := by unfold childMchgNI; simp only [hmsg, ↓reduceIte]; rfl
                    rw [hch]; unfold gtermMchg; rw [dite_eq_left ⟨hvx, hmx⟩])
                  have hg_eq : (AS.V [] I₀.h I₀.σs).toNNReal = gtermMchg modeX K I₀ := by
                    unfold gtermMchg; rw [dite_eq_left ⟨hvx, hmx⟩]
                  have hg_le_D2 : gtermMchg modeX K I₀ ≤ D2 := by
                    have hq' : toQ (qi, ai).2.toList = q := by rw [hqeq]; simp [hmsg]
                    have hcont : ContMchg I₀ := ⟨k', hIp⟩
                    have ht : tdropMchg modeX K L q i = gtermMchg modeX K I₀ := by
                      unfold tdropMchg
                      rw [ite_eq_left ⟨I₀, hI₀, hcont, (qi, ai), hi, hq'⟩, termMchg_of_node modeX K hfbL hI₀]
                      unfold contribMchg
                      rw [ite_eq_right]
                      rintro ⟨-, e, he, hm⟩
                      rw [hi, Option.some.injEq] at he; subst he; exact hq (hq' ▸ hm)
                    rw [← ht]
                    exact Finset.single_le_sum (fun j _ => zero_le) (Finset.mem_range.mpr hiL)
                  refine hsum1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
                  rw [hg_eq]
                  exact le_trans hg_le_D2 (le_trans le_add_self le_self_add)
                · -- Fresh group (`msg ≠ []`): paid by `K.εM` via `AS.bound`!
                  unfold MchgBridge at hb; rw [ite_eq_right hmsg] at hb
                  -- First show `gtermMchg K I₀ < 1` (since `I₀.p` is not `.sample` when `msg ≠ []`!)
                  have hnot_cont : ¬ ContMchg I₀ := by
                    rintro ⟨k0, hk0⟩
                    rw [hk0] at hb
                    exact mchgMoveSteps_not_sample_of_ne_nil hb hmsg rfl
                  have hV0_lt : AS.V [] I₀.h I₀.σs < 1 := by
                    have hle_sum : gtermMchg modeX K I₀ ≤ sumTMchg modeX K L := by
                      have h1 : termMchg modeX K L i = gtermMchg modeX K I₀ := by
                        rw [termMchg_of_node modeX K hfbL hI₀]; unfold contribMchg
                        rw [ite_eq_right (fun h => hnot_cont h.1)]
                      rw [← h1]
                      exact Finset.single_le_sum (fun j _ => zero_le) (Finset.mem_range.mpr hiL)
                    have hlt1 : (AS.V [] I₀.h I₀.σs).toNNReal < 1 := by
                      have : gtermMchg modeX K I₀ < 1 := lt_of_le_of_lt hle_sum hsmchg
                      unfold gtermMchg at this; rwa [dite_eq_left ⟨hvx, hmx⟩] at this
                    have hne : AS.V [] I₀.h I₀.σs ≠ ⊤ :=
                      ne_top_of_le_ne_top ENNReal.one_ne_top (AS.le_one _ _ _)
                    rw [← ENNReal.coe_toNNReal hne]; exact_mod_cast hlt1
                  -- Extract `(p0, h0, σs0)` with `AS.D [] h0 σs0` and `MchgMoveSteps` to `h'`
                  have hstart : ∃ (p0 : VerifierProgram Bool) (h0 : List Ev) (σs0 : List Snap),
                      AReach (S.P I₀.x) [] [] h0 σs0 ∧ (S.P I₀.x).after h0 = some p0 ∧
                      AlignMchg S L I₀.caps I₀.jcs h0 ∧ AS.D [] h0 σs0 ∧
                      MchgMoveSteps S L L.length I₀.x (p0, h0, I₀.caps, I₀.jcs, msg)
                        (.sample k', h', caps', jcs', []) := by
                    cases hIp : I₀.p with
                    | query i_q ps_q k_q =>
                      rw [hIp] at hb
                      obtain ⟨hex, hsteps⟩ := hb
                      set rows := Classical.choose hex
                      have hans : AnsOK I₀.h I₀.σs i_q ps_q rows := (Classical.choose_spec hex).1
                      have hA0 : AReach (S.P I₀.x) [] [] (I₀.h ++ [.query rows]) I₀.σs :=
                        hInv₀.hA.query (hIp ▸ hInv₀.hP) (by simpa using hans)
                      have hP0 : (S.P I₀.x).after (I₀.h ++ [.query rows]) = some (k_q rows) := by
                        rw [after_snoc (hIp ▸ hInv₀.hP)]; simp [VerifierProgram.after]
                      have hV_q : AS.V [] (I₀.h ++ [.query rows]) I₀.σs < 1 :=
                        lt_of_le_of_lt (AS.query hInv₀.hA (hIp ▸ hInv₀.hP) (by simpa using hans)) hV0_lt
                      have hmove : (k_q rows).IsMove := mchgMoveSteps_isMove_of_ne_nil hsteps hmsg rfl
                      have hD0 : AS.D [] (I₀.h ++ [.query rows]) I₀.σs := by
                        by_contra hnotD
                        exact absurd (AS.moveEnd hA0 hP0 hmove hnotD) (not_le.mpr hV_q)
                      exact ⟨k_q rows, I₀.h ++ [.query rows], I₀.σs, hA0, hP0,
                        by unfold AlignMchg; rw [commits_append, hInv₀.hAl]; simp [commits], hD0, hsteps⟩
                    | _ =>
                      rw [hIp] at hb
                      have hsteps : MchgMoveSteps S L L.length I₀.x (I₀.p, I₀.h, I₀.caps, I₀.jcs, msg)
                          (.sample k', h', caps', jcs', []) := by simpa [hIp] using hb
                      have hmove : I₀.p.IsMove := mchgMoveSteps_isMove_of_ne_nil hsteps hmsg rfl
                      have hD0 : AS.D [] I₀.h I₀.σs := by
                        by_contra hnotD
                        exact absurd (AS.moveEnd hInv₀.hA hInv₀.hP hmove hnotD) (not_le.mpr hV0_lt)
                      exact ⟨I₀.p, I₀.h, I₀.σs, hInv₀.hA, hInv₀.hP, hInv₀.hAl, hD0, hsteps⟩
                  obtain ⟨p0, h0, σs0, h0A, h0P, h0Al, h0D, hsteps⟩ := hstart
                  have htakeL : L.take L.length = L := List.take_length
                  have hsteps' : MchgMoveSteps S (L.take L.length) L.length I₀.x
                      (p0, h0, I₀.caps, I₀.jcs, msg) (.sample k', h', caps', jcs', []) := by
                    rwa [htakeL]
                  have h0Al' : AlignMchg S (L.take L.length) I₀.caps I₀.jcs h0 := by rwa [htakeL]
                  have hC0' : CapsMchgOK S (L.take L.length) I₀.caps I₀.jcs := by rw [htakeL]; exact hInv₀.hCaps
                  have hJ0' : ∀ idx < I₀.caps.length, I₀.jcs.getD idx (L.take L.length).length ≤ L.length := by
                    intro idx hidx; rw [htakeL]; exact le_trans (hInv₀.hJcsLe idx hidx) (by omega)
                  obtain ⟨hmA, hmP, hmAl, hmC, _, hmEnd⟩ :=
                    mchgMoveSteps_inv hProg le_rfl hvx hmx hsteps' h0A h0P h0Al' hC0' hJ0'
                  rw [ite_eq_right hmsg] at hmA
                  obtain ⟨hne_h', hend_h', _⟩ := hmEnd hmsg
                  have hD' : AS.D [] h' [] := by
                    have h1 := mchgMoveSteps_D AS hsteps h0A h0P h0D
                    rwa [ite_eq_right hmsg] at h1
                  have hV_le : AS.V [] h' [] ≤ (K.εM : ENNReal) := AS.bound hmA hne_h' hend_h' hD'
                  have hmAlL : AlignMchg S L caps' jcs' h' := by rwa [htakeL] at hmAl
                  have hmCL : CapsMchgOK S L caps' jcs' := by rwa [htakeL] at hmC
                  have hSnap : SnapOK h' σ := snapOK_logSnap S hs hmAlL hmCL
                  have hsum1 := hsum_step [] hmA hmP hSnap (fun a => by
                    have hch : childMchgNI S L L.length I₀ msg k' h' caps' jcs' a =
                        ⟨I₀.x, k' (S.chal a), h' ++ [.sample (S.chal a)], [σ], [L.length], caps', jcs'⟩ := by
                      unfold childMchgNI; simp only [hmsg, ↓reduceIte]; rfl
                    rw [hch]; unfold gtermMchg; rw [dite_eq_left ⟨hvx, hmx⟩]; rfl)
                  refine hsum1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
                  exact (toNNReal_le_of_le_one hV_le).trans
                    (le_trans (le_max_right _ _) (le_add_of_nonneg_left zero_le))
            -- Case 5: neither P17 nor MCHG node created
            · refine hsuff (fun _ => 0) (fun _ => 0) (fun a ha => ?_) (fun a ha => ?_) (by simp)
              · rw [termP17_of_not_node]
                rintro ⟨I, hI⟩
                rcases (isNodeP17_new S modeX (fun h => ha (Or.inl h)) (fun h => ha (Or.inr (Or.inl h))) I).mp hI with
                  ⟨x', hx', _⟩ | ⟨i', I₀', msg', k, hs, hb', caps, hC', _⟩
                · exact hsp ⟨x', hx'⟩
                · exact hcp ⟨i', I₀', msg', k, hs, hb', caps, hC'⟩
              · rw [termMchg_of_not_node]
                rintro ⟨I, hI⟩
                rcases (isNodeMchg_new S modeX I).mp hI with
                  ⟨x', hx', _⟩ | ⟨i', I₀', msg', k', h', caps', jcs', hC', _⟩
                · exact hsm ⟨x', hx'⟩
                · exact hcm ⟨i', I₀', msg', k', h', caps', jcs', hC'⟩

    intro newF1 newF2 h1 h2 hsum
    have each (a : Digest) : forestW modeX K (L ++ [(q,a)]) ≤ X1 + X2 + (newF1 a + newF2 a) := by
      by_cases fb : FullBad (L ++ [(q,a)])
      · rw [forestW,ite_eq_left fb]; exact bot_le
      have good : ¬forestBad (L ++ [(q,a)]) := by simp [forestBad,fb,no17]
      rw [drop a good]
      exact add_le_add le_rfl (add_le_add (h1 a good) (h2 a good))
    refine (Finset.sum_le_sum (fun a _ => each a)).trans ?_
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,fintype_card_digest,nsmul_eq_mul,
      Nat.cast_pow,Nat.cast_ofNat]
    refine (add_le_add le_rfl (hsum.trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl budget) zero_le))).trans ?_
    rw [← hXD1,← hXD2]
    exact le_of_eq (by ring)
  · have each (a : Digest) : forestW modeX K (L ++ [(q,a)]) ≤
        (if BadP17 (L ++ [(q,a)]) then 1 else 0) + (sumTP17 modeX K.K0 L + sumTMchg modeX K L) := by
      by_cases fb : FullBad (L ++ [(q,a)])
      · rw [forestW,ite_eq_left fb]; exact bot_le
      by_cases b : BadP17 (L ++ [(q,a)])
      · rw [forestW,ite_eq_right fb,ite_eq_left b,ite_eq_left b];exact le_self_add
      have good : ¬forestBad (L ++ [(q,a)]) := by simp [forestBad,fb,b]
      obtain ⟨h1,h2⟩ := hno_nodes tag a good
      rw [drop a good,h1,h2,add_zero,add_zero,ite_eq_right b,zero_add]
      exact add_le_add hX1le hX2le
    refine (Finset.sum_le_sum (fun a _ => each a)).trans ?_
    rw [Finset.sum_add_distrib,Finset.sum_boole,Finset.sum_const,Finset.card_univ,
      fintype_card_digest,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,add_mul,add_comm,mul_comm (2^256 : ℝ≥0)]
    refine add_le_add le_rfl ?_
    unfold satisfying at count
    refine le_trans (Nat.cast_le.mpr count) ?_
    by_cases z : qTag q = 0
    · have nr : ¬relevant q := by
        simp only [relevant,Bool.or_eq_true,beq_iff_eq]
        rintro (h|h) <;> simp [qTag,qTagLen,h] at z
      rw [ite_eq_left z,ite_eq_right nr,← NNReal.coe_le_coe];push_cast;norm_num
    · rw [ite_eq_right z,Nat.cast_zero]; exact bot_le
#print axioms forest_step
end Lvm.Bip
