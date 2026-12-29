import LvmCompile
namespace Lvm.FS
open LeanVM.Parameters LeanVM.Protocol.Compile RecursionFast
open scoped NNReal
def InTgt (v:Digest) (q:ByteArray):Prop :=
  (32≤q.size∧q.size≤queryCap∧v=win q 0)∨(q.size=64∧v=win q 32)
def TgtHit (L:Log):Prop :=
  ∃ i j:ℕ,∃ (hij:i≤j) (hj:j < L.length),InTgt L[j].2 (L[i]'(by omega)).1
def FullBad (L:Log):Prop := ¬ (L.map Prod.fst).Nodup ∨ ¬ (L.map Prod.snd).Nodup∨TgtHit L
def CapHit (offs:ℕ→List ℕ) (L:Log):Prop :=
  ∃ i j:ℕ,∃ (hij:i≤j) (hj:j < L.length),L[j].1.size=64 ∧
    ∃ o∈offs ((L[i]'(by omega)).1.size - 32),L[j].2=win (L[i]'(by omega)).1 (32 + o)
def fullBadCount:ℕ:=3 * 2 ^ 120
theorem not_fullBad_nil : ¬ FullBad []:=by
  rintro (h | h | ⟨i,j,-,hj,-⟩)
  · exact h List.nodup_nil
  · exact h List.nodup_nil
  · simp at hj
theorem not_capHit_nil (offs:ℕ→List ℕ) : ¬ CapHit offs []:=by
  rintro ⟨i,j,-,hj,-⟩; simp at hj
theorem not_fullBad_of_append {L L₂:Log} (h : ¬ FullBad (L ++ L₂)) : ¬ FullBad L:=by
  rintro (h1 | h2 | ⟨i,j,hij,hj,hm⟩)
  · exact h (Or.inl fun hn => h1 (by rw [List.map_append] at hn; exact hn.of_append_left))
  · exact h (Or.inr (Or.inl fun hn => h2 (by rw [List.map_append] at hn; exact hn.of_append_left)))
  · refine h (Or.inr (Or.inr ⟨i,j,hij,by simp; (clear * - hj; omega),?_⟩))
    rwa [List.getElem_append_left hj,List.getElem_append_left (by (clear * - i L j hij hj; omega))]
theorem not_capHit_of_append {offs:ℕ→List ℕ} {L L₂:Log} (h : ¬ CapHit offs (L ++ L₂)) :
    ¬ CapHit offs L:=by
  rintro ⟨i,j,hij,hj,h64,o,ho,he⟩
  refine h ⟨i,j,hij,by simp; (clear * - hj; omega),?_,o,?_,?_⟩
  · rwa [List.getElem_append_left hj]
  · rwa [List.getElem_append_left (by (clear * - hij hj; omega))]
  · rw [List.getElem_append_left hj,List.getElem_append_left (by (clear * - hij hj; omega))]; exact he
def tgtsF (q:ByteArray):Finset Digest:={win q 0,win q 32}
theorem mem_tgtsF {v:Digest} {q:ByteArray} (h:InTgt v q):v∈tgtsF q:=by
  rcases h with ⟨-,-,rfl⟩ | ⟨-,rfl⟩ <;> simp [tgtsF]
theorem card_tgtsF_le (q:ByteArray):(tgtsF q).card≤2 :=
  (Finset.card_insert_le _ _).trans (by simp)
def capsF (offs:ℕ→List ℕ) (q:ByteArray):Finset Digest :=
  ((offs (q.size - 32)).map fun o => win q (32 + o)).toFinset
theorem mem_capsF {offs:ℕ→List ℕ} {v:Digest} {q:ByteArray} :
    v∈capsF offs q ↔ ∃ o∈offs (q.size - 32),v=win q (32 + o):=by
  unfold capsF
  simp only [List.mem_toFinset,List.mem_map]
  exact ⟨fun ⟨o,ho,he⟩ => ⟨o,ho,he.symm⟩,fun ⟨o,ho,he⟩ => ⟨o,ho,he.symm⟩⟩
theorem card_capsF_le {offs:ℕ→List ℕ} {N:ℕ} (hN : ∀ n,(offs n).length≤N) (q:ByteArray) :
    (capsF offs q).card≤N :=
  (List.toFinset_card_le _).trans (by rw [List.length_map]; exact hN _)
set_option linter.constructorNameAsVariable false in
open Classical in
theorem fullBadCap_step_le {offs:ℕ→List ℕ} {N:ℕ} (hN : ∀ n,(offs n).length≤N) {L:Log}
    {q:ByteArray} (hb : ¬ FullBad L) (hc : ¬ CapHit offs L) (hq:q∉L.map Prod.fst) :
    (Finset.univ.filter fun a:Digest => FullBad (L ++ [(q,a)])∨CapHit offs (L ++ [(q,a)])).card ≤
      L.length + (L.length + 1) * 2 + (if q.size=64 then (L.length + 1) * N else 0):=by
  set A:=(L.map Prod.snd).toFinset
  set B:=L.toFinset.biUnion fun e => tgtsF e.1
  set B':=tgtsF q
  set C:Finset Digest:=if q.size=64 then (q :: L.map Prod.fst).toFinset.biUnion (capsF offs) else ∅
  have hA:A.card≤L.length:=(List.toFinset_card_le _).trans (by simp)
  have hB:B.card≤L.length * 2 :=
    (Finset.card_biUnion_le_card_mul _ _ _ fun e _ => card_tgtsF_le _).trans
      (Nat.mul_le_mul_right _ (List.toFinset_card_le L))
  have hB':B'.card≤2:=card_tgtsF_le q
  have hC:C.card≤ if q.size=64 then (L.length + 1) * N else 0:=by
    unfold C
    split_ifs
    · refine (Finset.card_biUnion_le_card_mul _ _ _ fun e _ => card_capsF_le hN _).trans
        (Nat.mul_le_mul_right _ ((List.toFinset_card_le _).trans (by simp)))
    · simp
  have hn1:(L.map Prod.fst).Nodup:=by by_contra h; exact hb (Or.inl h)
  have hn2:(L.map Prod.snd).Nodup:=by by_contra h; exact hb (Or.inr (Or.inl h))
  have hw : ¬ TgtHit L:=fun h => hb (Or.inr (Or.inr h))
  have hsub:(Finset.univ.filter fun a:Digest => FullBad (L ++ [(q,a)])∨CapHit offs (L ++ [(q,a)])) ⊆
      A∪B∪B'∪C:=by
    intro a ha
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at ha
    simp only [Finset.mem_union]
    rcases ha with (h1 | h2 | ⟨i,j,hij,hj,hm⟩) | ⟨i,j,hij,hj,h64,o,ho,hm⟩
    · exfalso
      apply h1
      rw [List.map_append,List.nodup_append]
      refine ⟨hn1,by simp,?_⟩
      intro x hx y hy hxy
      simp only [List.map_cons,List.map_nil,List.mem_singleton] at hy
      subst hy; subst hxy
      exact hq hx
    · left; left; left
      by_contra hA'
      apply h2
      rw [List.map_append,List.nodup_append]
      refine ⟨hn2,by simp,?_⟩
      intro x hx y hy hxy
      simp only [List.map_cons,List.map_nil,List.mem_singleton] at hy
      subst hy; subst hxy
      exact hA' (List.mem_toFinset.mpr hx)
    · have hlen:(L ++ [(q,a)]).length=L.length + 1:=by simp
      rw [hlen] at hj
      by_cases hjL:j < L.length
      · refine absurd ⟨i,j,hij,hjL,?_⟩ hw
        rwa [List.getElem_append_left hjL,List.getElem_append_left (by (clear * - hij hlen hjL; omega))] at hm
      · have hj':j=L.length:=by (clear * - hj hlen hjL; omega)
        subst hj'
        rw [List.getElem_concat_length rfl] at hm
        by_cases hiL:i < L.length
        · rw [List.getElem_append_left hiL] at hm
          left; left; right
          exact Finset.mem_biUnion.mpr ⟨L[i],List.mem_toFinset.mpr (List.getElem_mem hiL),
            mem_tgtsF hm⟩
        · have hi':i=L.length:=by (clear * - hlen hij hiL; omega)
          subst hi'
          rw [List.getElem_concat_length rfl] at hm
          left; right
          exact mem_tgtsF hm
    · have hlen:(L ++ [(q,a)]).length=L.length + 1:=by simp
      rw [hlen] at hj
      by_cases hjL:j < L.length
      · refine absurd ⟨i,j,hij,hjL,?_,o,?_,?_⟩ hc
        · rwa [List.getElem_append_left hjL] at h64
        · rwa [List.getElem_append_left (by (clear * - hij hlen hjL; omega))] at ho
        · rwa [List.getElem_append_left hjL,List.getElem_append_left (by (clear * - hij hlen hjL; omega))] at hm
      · have hj':j=L.length:=by (clear * - hj hlen hjL; omega)
        subst hj'
        rw [List.getElem_concat_length rfl] at hm h64
        right
        unfold C
        rw [ite_eq_left h64]
        refine Finset.mem_biUnion.mpr ?_
        by_cases hiL:i < L.length
        · rw [List.getElem_append_left hiL] at hm ho
          exact ⟨L[i].1,List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_map_of_mem
            (List.getElem_mem hiL))),mem_capsF.mpr ⟨o,ho,hm⟩⟩
        · have hi':i=L.length:=by (clear * - hlen hij hiL; omega)
          subst hi'
          rw [List.getElem_concat_length rfl] at hm ho
          exact ⟨q,List.mem_toFinset.mpr List.mem_cons_self,mem_capsF.mpr ⟨o,ho,hm⟩⟩
  calc (Finset.univ.filter fun a:Digest => FullBad (L ++ [(q,a)])∨CapHit offs (L ++ [(q,a)])).card
      ≤ (A∪B∪B'∪C).card:=Finset.card_le_card hsub
    _≤A.card + B.card + B'.card + C.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)
    _≤L.length + (L.length + 1) * 2 + (if q.size=64 then (L.length + 1) * N else 0):=by
      have:=hC; (clear * - hA hB hB' this; omega)
open Classical in
theorem fullBadCap_step_frac {offs:ℕ→List ℕ} {N:ℕ} (hN : ∀ n,(offs n).length≤N) {L:Log}
    {q:ByteArray} (hb : ¬ FullBad L) (hc : ¬ CapHit offs L) (hq:q∉L.map Prod.fst)
    (hl:L.length < logCap) :
    (Finset.univ.filter fun a:Digest => FullBad (L ++ [(q,a)])∨CapHit offs (L ++ [(q,a)])).card ≤
      if q.size=64 then (3 + N) * 2 ^ 120 else fullBadCount:=by
  refine (fullBadCap_step_le hN hb hc hq).trans ?_
  unfold logCap at hl
  unfold fullBadCount
  split_ifs
  · nlinarith
  · omega
theorem full_badCount_div_le:(fullBadCount:ℝ≥0) / 2 ^ 256≤3 * (2:ℝ≥0)⁻¹ ^ 136:=by
  unfold fullBadCount
  rw [div_le_iff₀ (by positivity)]
  norm_num
theorem not_capHit_none (L:Log) : ¬ CapHit (fun _ => []) L :=
  fun ⟨_,_,_,_,_,_,ho,_⟩ => List.not_mem_nil ho
set_option linter.constructorNameAsVariable false in
open Classical in
theorem full_bad_step_frac {L:Log} {q:ByteArray} (hb : ¬ FullBad L) (hq:q∉L.map Prod.fst)
    (hl:L.length < logCap) :
    (Finset.univ.filter fun a:Digest => FullBad (L ++ [(q,a)])).card≤fullBadCount:=by
  have h:=fullBadCap_step_le (offs:=fun _ => []) (N:=0) (fun _ => le_refl _) hb
    (not_capHit_none L) hq
  refine (Finset.card_le_card fun a ha => ?_).trans (h.trans ?_)
  · simp only [Finset.mem_filter,Finset.mem_univ,true_and] at ha ⊢; exact Or.inl ha
  · unfold logCap at hl; unfold fullBadCount; split_ifs <;> omega
theorem inTgt_child {q:ByteArray} (h:q.size=64):InTgt (win q 0) q∧InTgt (win q 32) q :=
  ⟨Or.inl ⟨by rw [h]; norm_num,by rw [h]; unfold queryCap; norm_num,rfl⟩,Or.inr ⟨h,rfl⟩⟩
def ctlQ:ByteArray:=⟨(Array.range 64).map fun i => i.toUInt8⟩
def ctlQ':ByteArray:=⟨(Array.range 64).map fun i => (i + 64).toUInt8⟩
theorem ctlQ_size:ctlQ.size=64:=by decide +kernel
theorem ctlQ'_size:ctlQ'.size=64:=by decide +kernel
theorem ctl_fullBad_child:FullBad [(ctlQ,win ctlQ' 0),(ctlQ',win ctlQ 32)] :=
  Or.inr (Or.inr ⟨0,1,by decide,by decide,Or.inr ⟨ctlQ_size,rfl⟩⟩)
theorem ctl_not_fullBad_win1 : ¬ FullBad [(ctlQ,win ctlQ' 0),(ctlQ',win ctlQ 1)]:=by
  rintro (h | h | ⟨i,j,hij,hj,ht⟩)
  · exact h (by decide +kernel)
  · exact h (by decide +kernel)
  · simp only [List.length_cons,List.length_nil] at hj
    interval_cases j <;> interval_cases i <;>
      simp only [List.getElem_cons_zero,List.getElem_cons_succ] at ht <;>
      rcases ht with ⟨-,-,he⟩ | ⟨-,he⟩ <;> exact absurd he (by decide +kernel)
theorem ctl_capHit:CapHit (fun n => if n=32 then [0] else []) [(ctlQ,win ctlQ' 0),(ctlQ',win ctlQ 32)] :=
  ⟨0,1,by decide,by decide,ctlQ'_size,0,by simp [ctlQ_size],rfl⟩
theorem ctl_not_capHit_off : ¬ CapHit (fun n => if n=32 then [1] else []) [(ctlQ,win ctlQ' 0),(ctlQ',win ctlQ 32)]:=by
  rintro ⟨i,j,hij,hj,-,o,ho,he⟩
  simp only [List.length_cons,List.length_nil] at hj
  interval_cases j <;> interval_cases i <;>
    simp only [List.getElem_cons_zero,List.getElem_cons_succ,ctlQ_size,ctlQ'_size] at ho he <;>
    simp at ho <;> subst ho <;> exact absurd he (by decide +kernel)
def ctlQr:ByteArray:=⟨(Array.range 64).map fun i => ((i + 32) % 64).toUInt8⟩
theorem ctlQr_size:ctlQr.size=64:=by decide +kernel
theorem ctl_not_capHit_query :
    ¬ CapHit (fun n => if n=32 then [0] else []) [(ctlQ,win ctlQ' 0),(ctlQr,win ctlQ' 32)]:=by
  rintro ⟨i,j,hij,hj,-,o,ho,he⟩
  simp only [List.length_cons,List.length_nil] at hj
  interval_cases j <;> interval_cases i <;>
    simp only [List.getElem_cons_zero,List.getElem_cons_succ,ctlQ_size,ctlQr_size] at ho he <;>
    simp at ho <;> subst ho <;> exact absurd he (by decide +kernel)
def ctlQ65:ByteArray:=⟨(Array.range 65).map fun i => i.toUInt8⟩
theorem ctlQ65_size:ctlQ65.size=65:=by decide +kernel
theorem ctl_not_capHit_len :
    ¬ CapHit (fun n => if n=32 then [0] else []) [(ctlQ,win ctlQ' 0),(ctlQ65,win ctlQ 32)]:=by
  rintro ⟨i,j,hij,hj,h64,o,ho,he⟩
  simp only [List.length_cons,List.length_nil] at hj
  interval_cases j <;> interval_cases i <;>
    simp only [List.getElem_cons_zero,List.getElem_cons_succ,ctlQ_size,ctlQ65_size] at h64 ho he
  · simp at ho; subst ho; exact absurd he (by decide +kernel)
  · exact absurd h64 (by decide +kernel)
  · exact absurd h64 (by decide +kernel)
end Lvm.FS
