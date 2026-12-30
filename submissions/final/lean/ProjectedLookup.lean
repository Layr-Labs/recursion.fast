import ProjectedTapeWords

set_option autoImplicit false

namespace Multiproof.TruncatedMerkle

open RecursionFast Lvm.X

/-- The log's first projected preimage. Under the soundness invariant there
is at most one, regardless of the entry order in the full-width index. -/
def projectedIdx (L : Log) (d : Digest) : Option Nat :=
  L.findIdx? fun entry => decide (logicalAnswer entry = d)

theorem projected_lookup_pure {pL : Nat} (c : Digest) (π : Proof) (L : Log)
    (hs : 5 + (π.size+7)/8 = pL)
    (hq : ∀ e ∈ L, e.1.size < 2^64) (ht : (extractorInput c π L).length ≤ 2^64)
    {X : Nat → Word} (ordered : Sorted4 pL (extractorInput c π L).toArray L X)
    (hn : (L.map logicalAnswer).Nodup) (t : Digest) (trimmed : trimDigest t = t) :
    let I := (extractorInput c π L).toArray
    let search := ltT I X (lanes t)
    ∀ b ≤ L.length, (∀ a < b, search a = true) →
      (∀ a, b ≤ a → a < L.length → search a = false) →
      (∀ k, projectedIdx L t = some k → b < L.length ∧ X b = toWord (posE4 pL L k)) ∧
      (projectedIdx L t = none → ∀ a < L.length, ∃ k, ∃ hk : k < L.length,
        X a = toWord (posE4 pL L k) ∧ logicalAnswer L[k] ≠ t) := by
  dsimp only
  let I := (extractorInput c π L).toArray
  have answers (a : Nat) (ha : a < L.length) :
      ∃ k, ∃ hk : k < L.length, X a = toWord (posE4 pL L k) ∧ ansW I (X a) = lanes L[k].2 := by
    obtain ⟨k,hk,e⟩ := ordered.cov a ha
    exact ⟨k,hk,e,by rw [e]; exact ansW_entry4 c π L hs hq ht hk⟩
  intro b hb lo hi
  constructor
  · intro k found
    obtain ⟨hk,label,_⟩ := List.findIdx?_eq_some_iff_getElem.mp found
    simp only [decide_eq_true_eq] at label
    obtain ⟨a,ha,entry⟩ := ordered.all k hk
    have aAns : ansW I (X a) = lanes L[k].2 := by rw [entry]; exact ansW_entry4 c π L hs hq ht hk
    have haFalse : ltT I X (lanes t) a = false := by
      rw [ltT,aAns,trimmed_lex_compare _ _ trimmed, show trimDigest L[k].2 = t from label,lexW_irrefl]
    have before (j : Nat) (hj : j < a) : ltT I X (lanes t) j = true := by
      obtain ⟨l,hl,key,ans⟩ := answers j (hj.trans ha)
      have lex := ordered.srt j a hj ha
      rw [keyLt,keyW_eq,keyW_eq,lexW_append _ _ (by rw [ansW_length,ansW_length]), ans,aAns] at lex
      have diffIndex : l ≠ k := by
        intro e
        subst l
        have bad := ordered.srt j a hj ha
        rw [key,entry,keyLt,lexW_irrefl] at bad
        exact Bool.noConfusion bad
      have diff : logicalAnswer L[l] ≠ logicalAnswer L[k] := by
        intro e
        apply diffIndex
        exact (List.Nodup.getElem_inj_iff hn (hi := by simpa using hl) (hj := by simpa using hk)).mp
          (by simpa using e)
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at lex
      rcases lex with less | ⟨same,_⟩
      · rw [ltT,ans,← label]
        exact projected_before less diff
      · exact (diff (congrArg trimDigest (packBytes_digest_inj same))).elim
    have ordered₁ : b ≤ a := by
      by_contra h
      have bad := lo a (by omega)
      rw [haFalse] at bad
      contradiction
    have ordered₂ : a ≤ b := by
      by_contra h
      have bad := before b (by omega)
      rw [hi b le_rfl (by omega)] at bad
      contradiction
    rw [Nat.le_antisymm ordered₁ ordered₂]
    exact ⟨ha,entry⟩
  · intro none a ha
    obtain ⟨k,hk,e,_⟩ := answers a ha
    refine ⟨k,hk,e,?_⟩
    have miss := List.findIdx?_eq_none_iff.mp none L[k] (List.getElem_mem hk)
    simpa only [decide_eq_false_iff_not] using miss

end Multiproof.TruncatedMerkle
