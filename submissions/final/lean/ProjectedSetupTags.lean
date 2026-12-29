import ProjectedSetupKeys
namespace Lvm6.ProjectedSetup
open Finset RecursionFast Quad.Pending Quad.Tasks.Joint ProjectedParser ProjectedLedger ProjectedTranscript
open Lvm.FS
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 700000
def tagNumber (s:Site):ℕ :=
  0x6c65616600000000 + level (stage s) * 2^29 + height (stage s) * 2^23 + row s
theorem leaf_header (s:Site) (ds:List Digest) (b:Bytes) :
    wordAt (leafKey (stage s) (row s) ds b) 0=tagNumber s:=by
  simp only [leafKey,List.append_assoc]
  exact word_at (tagNumber s) [] _ rfl (by cases s <;>
    simp only [tagNumber,ProjectedParser.level,height,row,stage] <;> omega)
theorem leaf_location {s u:Site} {ds es:List Digest} {b c:Bytes}
    (h:leafKey (stage s) (row s) ds b=leafKey (stage u) (row u) es c):s=u:=by
  have he:=(leaf_header s ds b).symm.trans
    ((congrArg (fun q => wordAt q 0) h).trans (leaf_header u es c))
  cases s <;> cases u <;> simp only [tagNumber,ProjectedParser.level,height,row,stage] at he
  · exact congrArg Sum.inl (Fin.ext (by omega))
  · omega
  · omega
  · exact congrArg Sum.inr (Fin.ext (by omega))
theorem leaf_mask {a:Stage} {j:ℕ} {ds es:List Digest} {b c:Bytes}
    (h:leafKey a j ds b=leafKey a j es c):mask192 ds=mask192 es:=by
  have he:=congrArg Lvm.FS.qb h
  simp only [leafKey,qb_toQ,List.append_assoc] at he
  exact List.append_inj_left (List.append_cancel_left he) (by simp [mask192])
private def part (i:Fin 24) (ds:List Digest) (b:UInt8) :=
  ds.foldl (fun x d => x ^^^ d[i.val]'(by omega)) b
private theorem part_inj (i:Fin 24) (ds:List Digest):Function.Injective (part i ds):=by
  induction ds with
  | nil => exact fun _ _ h => h
  | cons d ds ih =>
    intro x y h
    have he:=ih (a₁:=x ^^^ d[i.val]'(by omega)) (a₂:=y ^^^ d[i.val]'(by omega)) h
    simpa only [UInt8.xor_assoc,UInt8.xor_self,UInt8.xor_zero] using
      congrArg (fun v:UInt8 => v ^^^ d[i.val]'(by omega)) he
private theorem unique_part {l:List Index} (hd:l.Nodup) {k:Index} (hk:k∈l)
    {t u:Both} (he : ∀ i,i≠k→t i=u i) (i:Fin 24) (b:UInt8)
    (hp:part i (l.map t) b=part i (l.map u) b) :
    (t k)[i.val]'(by omega)=(u k)[i.val]'(by omega):=by
  induction l generalizing b with
  | nil => simp at hk
  | cons j l ih =>
    rw [List.nodup_cons] at hd
    change part i (l.map t) (b ^^^ (t j)[i.val]'(by omega)) =
      part i (l.map u) (b ^^^ (u j)[i.val]'(by omega)) at hp
    by_cases hj:j=k
    · subst j
      have hm:l.map t=l.map u:=List.map_congr_left fun a ha =>
        he _ (fun h => hd.1 (h ▸ ha))
      rw [hm] at hp
      have h:=part_inj _ _ hp
      simpa only [←UInt8.xor_assoc,UInt8.xor_self,UInt8.zero_xor] using
        congrArg (fun v:UInt8 => b ^^^ v) h
    · rw [he _ hj] at hp
      exact ih hd.2 ((List.mem_cons.mp hk).resolve_left (Ne.symm hj)) _ hp
theorem blocks_unique (s:Site):(blocks s).Nodup:=by
  cases s <;> simp [blocks]
def highBytes (d:Digest):Fin 8→Fin 256 :=
  fun i => (d[24+i.val]'(by omega)).toFin
private theorem same {s:Site} {t u:Both} {k:Index}
    (hk:k∈blocks s) (he : ∀ i,i≠k→t i=u i)
    (hh:highBytes (t k)=highBytes (u k))
    (hm:mask192 (values s t)=mask192 (values s u)):t k=u k:=by
  ext j hj
  apply congrArg UInt8.toNat
  by_cases h:j < 24
  · exact unique_part (blocks_unique s) hk he ⟨j,h⟩ 0
      (congrFun (List.ofFn_injective hm) ⟨j,h⟩)
  · have ht:=UInt8.toFin_inj.mp (congrFun hh ⟨j-24,by omega⟩)
    simpa only [Nat.add_sub_of_le (by omega:24≤j)] using ht
def early (L:Log) (q:ByteArray) (t:Both):Prop :=
  ∃ (s:Site) (b:Bytes),q=leafKey (stage s) (row s) (values s t) b ∧
    ∃ i∈blocks s,lookup L (address i)=none
def risk (L:Log) (q:ByteArray) (t:Both):ℝ≥0 :=
  if early L q t then 1 else 0
theorem correct_before {L:Log} {q:ByteArray} {t:Both} (h:risk L q t < 1)
    (s:Site) (b:Bytes) (he:q=leafKey (stage s) (row s) (values s t) b)
    (i:Index) (hi:i∈blocks s):lookup L (address i)≠none:=by
  intro hn
  have hg:early L q t:=⟨s,b,he,i,hi,hn⟩
  simp [risk,hg] at h
theorem one_missing {L:Log} {q:ByteArray} {s:Site} {ds:List Digest} {b:Bytes}
    (h:q=leafKey (stage s) (row s) ds b)
    {k:Index} (hk:k∈blocks s) (hu:lookup L (address k)=none)
    (t:Both):(∑ d:Digest,risk L q (fill address L (Function.update t k d)))≤2^64:=by
  let F (d:Digest):=fill address L (Function.update t k d)
  have g (d:Digest):F d k=d:=by simp [F,fill,hu]
  have hs (d:Digest) (hd:early L q (F d)):mask192 (values s (F d))=mask192 ds:=by
    obtain ⟨u,c,he,_⟩:=hd
    obtain rfl:=leaf_location (he.symm.trans h)
    exact leaf_mask (he.symm.trans h)
  have he:(univ.filter fun d => early L q (F d)).card ≤
      (univ:Finset (Fin 8→Fin 256)).card:=by
    apply card_le_card_of_injOn highBytes (fun _ _ => mem_univ _)
    intro x hx y hy hxy
    have hi (j:Index) (hj:j≠k):F x j=F y j:=by
      simp only [F,fill,Function.update_of_ne hj]
    have hz:=same hk hi (by rw [g,g]; exact hxy)
      ((hs x (mem_filter.mp hx).2).trans (hs y (mem_filter.mp hy).2).symm)
    rwa [g,g] at hz
  rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at he
  simp only [risk,sum_boole]
  exact_mod_cast he.trans (by decide:256^8≤2^64)
theorem random_coordinate {I:Type} [Fintype I] [DecidableEq I]
    (k:I) (f:Tape I→ℝ≥0)
    (h : ∀ t,(∑ d:Digest,f (Function.update t k d))≤2^64) :
    (∑ t,f t) / Fintype.card (Tape I)≤1 / 2^192:=by
  have hs:=Equiv.sum_comp (exchange k) (fun p => f p.2)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at hs
  change (∑ d:Digest,∑ t,f (Function.update t k d)) = ∑ _:Digest,∑ t,f t at hs
  rw [const_sum,sum_comm] at hs
  have hb:(∑ t,f t) * Q≤(Fintype.card (Tape I):ℝ≥0) * 2^64:=by
    rw [←hs]
    exact (sum_le_sum fun t _ => h t).trans_eq
      (by rw [sum_const,card_univ,nsmul_eq_mul])
  rw [div_le_div_iff₀ count_pos (by positivity),one_mul]
  apply le_of_mul_le_mul_right _ (by positivity:(0:ℝ≥0) < 2^64)
  rwa [mul_assoc,←pow_add]
theorem early_mass (L:Log) (q:ByteArray) :
    average address L (risk L q)≤1 / 2^192:=by
  by_cases h : ∃ t,early L q t
  · obtain ⟨t,s,b,he,k,hk,hu⟩:=h
    exact random_coordinate k (fun t => risk L q (fill address L t)) (one_missing he hk hu)
  · push Not at h
    have he:risk L q=fun _ => 0:=funext fun t => ite_eq_right (h t)
    rw [he,Lvm6.ProjectedSetup.avg_const]
    exact bot_le
end
end Lvm6.ProjectedSetup
