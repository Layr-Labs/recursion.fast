import PackedBundle0343
import PackedFoldRow
import PackedBundle0333
import PackedBundle0304
import PackedBundle0338
import PackedBundle0335
import PackedBundle0339

section ScopePackedRecoverSites

namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Recovery
open scoped Classical
noncomputable section
set_option maxRecDepth 5000

variable {c : Digest} {π : Proof} {L : Log}

-- The tested set is fixed by the commitment prefix, completed table and folded target.
theorem recover_sites (k : Fin 3) (r : Reader c π L) (root : Digest)
    (s : St) (hs : X.Inv s.M) (x : Position k → Word) (stage : Staged k r root s.M)
    (points : ∀ j : Position k, DomainLog.point s.M k.val j.val = ((tree k).point j.val).runLog L)
    (consistent : ∀ j : Position k, ∀ z, ((tree k).point j.val).runLog L = some z → z = (x j).toNat)
    (hr : ¬ Repeats 16 x) (cs : Array (FE2 × FE2)) (P : E2[X]) (tb : Tables k cs P s.M)
    (extra : Finset Nat)
    (H : Nat) (small : extra.card ≤ H)
    {plan : Future.Plan} {vk : Digest} {logical : Proof} (live : LiveTranscript (Future.book plan) L vk c logical)
    {poly : Array FE2} {state last : Digest} {nonce : ByteArray} {ps : List Nat}
    {u : Wire.Cursor} {out : Array Sample}
    (hd : ((tree k).draw state nonce).runLog L = some (some (ps,last)))
    (evidence : Wire.Evidence (tree k) root L cs poly ps u #[] out)
    (assigned : ∀ pre a tail, L = (pre ++ [(digestBytes state ++ nonce,a)]) ++ tail →
      pre ≠ [] ∧ plan.issue pre (digestBytes state ++ nonce) =
        Future.testMc (tree k) H ((sites k (L.take r.cutoff) root x cs P).image Fin.val ∪ extra))
    (sampled : ∀ j : Position k, j.val ∈ ps → ∃ row,
      (tree k).Opened root L j.val row ∧ RowFold.result (x j) cs row = P.eval (embed (x j)))
    (early : ∀ j : Position k, j.val ∈ ps → j.val ∉ extra → ∀ row,
      (tree k).Opened root L j.val row →
      (tree k).Opened root (L.take r.cutoff) j.val row ∧ (tree k).Clear r root j.val)
    (hidden : ((sites k (L.take r.cutoff) root x cs P).filter fun j =>
      ((tree k).point j.val).runLog L = none).card ≤ Future.slack (tree k))
    (B : Tup E2 4 → Prop) (A : Nat → Nat)
    (good : ∀ R ∈ Charts.choices x,
      agreement k + 6 ≤ (agree (Charts.domain x) (fun _ => P)
        (foldsQ (Charts.domain x) (m := 0) 4 (cs.toList.map roundOf)
          (lanesWord (Charts.rows x (rawRow k r root) R)))).card →
      ¬ pulls (Charts.domain x) (m := 0) A (Recovery.degree k) 0 4 (cs.toList.map roundOf)
      (lanesWord (Charts.rows x (rawRow k r root) R)) B (fun _ => P)) :
    let t := semXIR (crTape c π L) (.seq (load probe restore k) (Decoder.columns k)) s
    X.Inv t.M ∧ Retains s.M t.M ∧ ∃ T : Tup E2 4, DegLE (Recovery.degree k) T ∧ ¬ B T ∧
      ∀ a < 32, ∀ j ≤ Recovery.degree k, rdK t.M (Decoder.destination k a+j) =
        Samples.project k a ((lanesPoly T (Recovery.slot a)).coeff j) := by
  refine recover_drawn k r root s hs x stage (fun j z h => consistent j z ((points j).symm.trans h))
    hr cs P tb (sites k (L.take r.cutoff) root x cs P) extra H small live hd evidence assigned ?_
    (fun j hj => (sites_hit (r := r) hj).2) ?_ B A good
  · intro j hj row op
    by_cases ex : j ∈ extra
    · exact mem_union_right _ ex
    let i : Position k := ⟨j,lt_of_lt_of_eq op.1 (by fin_cases k <;> decide)⟩
    obtain ⟨data,opened,eq⟩ := sampled i hj
    obtain ⟨before,clear⟩ := early i hj ex data opened
    exact mem_union_left _ (mem_image.mpr ⟨i,sites_opened s hs stage i before clear eq,rfl⟩)
  · rw [sites_hidden]
    simpa only [points] using hidden

end
end Packed674.Machine

end ScopePackedRecoverSites

section ScopePackedHiddenExchange



namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.Balanced
open Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open PackedTable Table LatePoint Layer
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000
attribute [local irreducible] keys PackedTable.projected

namespace HiddenCount

abbrev Domain := Assignment keys

def owns (k : Fin 3) (a : ↥keys) : Prop := ∃ g : HiddenGroup k [], groupKey g = a

def exchange (k : Fin 3) (u v : Domain) : Domain := fun a => if owns k a then v a else u a

theorem twice (k : Fin 3) (u v : Domain) : exchange k (exchange k u v) (exchange k v u) = u := by
  funext a
  by_cases h : owns k a <;> simp only [exchange,h,ite_false,ite_true]

theorem coordinates_ext (l : Fin 3) (L : Log) (u v : Domain)
    (h : ∀ g : HiddenGroup l [], u (groupKey g) = v (groupKey g)) :
    coordinates (Table.complete L u) l = coordinates (Table.complete L v) l := by
  unfold coordinates
  apply congrArg (iid l)
  funext g
  rw [block_projected,block_projected,Table.complete,Table.complete,h]

theorem here (k : Fin 3) (L : Log) (u v : Domain) :
    coordinates (Table.complete L (exchange k u v)) k = coordinates (Table.complete L v) k :=
  coordinates_ext _ _ _ _ fun g => ite_eq_left (show owns k (groupKey g) from ⟨g,rfl⟩)

theorem elsewhere (k : Fin 3) (L : Log) (u v : Domain) (l : Fin 3) (ne : l ≠ k) :
    coordinates (Table.complete L (exchange k u v)) l = coordinates (Table.complete L u) l := by
  apply coordinates_ext
  intro g
  exact ite_eq_right (show ¬owns k (groupKey g) from fun ⟨_,eq⟩ => ne (group_level eq).symm)

-- Exchange the tested layer with an independent assignment. The other
-- layers still determine the same target polynomial after this swap.
theorem conditional {α : Type} [Fintype α] [Nonempty α] (swap : α → α → α)
    (undo : ∀ u v, swap (swap u v) (swap v u) = u) (A : Finset α) (B : α → Finset α)
    (b : Nat) (hb : ∀ u, (B u).card * b ≤ Fintype.card α)
    (h : ∀ u ∈ A, ∀ v, swap v u ∈ B (swap u v)) :
    A.card * b ≤ Fintype.card α := by
  let f : (↥A × α) → (Σ u, ↥(B u)) :=
    fun p => ⟨swap p.1.val p.2,swap p.2 p.1.val,h _ p.1.property p.2⟩
  let g : (Σ u, ↥(B u)) → α × α :=
    fun p => (swap p.1 p.2.val,swap p.2.val p.1)
  have fi : Function.Injective f := by
    rintro ⟨⟨u,hu⟩,x⟩ ⟨⟨v,hv⟩,y⟩ he
    have e := congrArg g he
    simp only [g,f,undo,Prod.mk.injEq] at e
    obtain ⟨rfl,rfl⟩ := e
    rfl
  have cnt := Fintype.card_le_of_injective f fi
  simp only [Fintype.card_prod,Fintype.card_sigma,Fintype.card_coe] at cnt
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := α))
  rw [Nat.mul_right_comm]
  refine (Nat.mul_le_mul_right _ cnt).trans ?_
  rw [Finset.sum_mul]
  exact (Finset.sum_le_sum (fun u _ => hb u)).trans (by rw [sum_const,card_univ,smul_eq_mul])

end HiddenCount
end
end Packed674.Machine

end ScopePackedHiddenExchange

section ScopePackedHiddenRow



namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.Balanced
open Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

-- With all challenges fixed, each round increases the degree in the
-- unknown domain coordinate by at most one.
theorem folded_polynomial (j : Nat) (rs : List (Rnd E2))
    (p : (Fin (0+j) → Bool) → E2[X]) (k : Nat) (hp : ∀ i, (p i).natDegree ≤ k) :
    ∃ Q : E2[X], Q.natDegree ≤ k+j ∧ ∀ z,
      Q.eval z = foldRowE (m := 0) z j rs (fun u => (p u).eval z) lane0 := by
  induction j generalizing rs k with
  | zero => exact ⟨p lane0,hp _,fun _ => rfl⟩
  | succ j ih =>
    let r := rs.headD default
    let a := C r.α + C r.β * X
    let q := fun u : Fin (0+j) → Bool => p (Fin.cons true u) + a * p (Fin.cons false u)
    have hq : ∀ u, (q u).natDegree ≤ k+1 := by
      intro u
      have ha : a.natDegree ≤ 1 := by
        refine (natDegree_add_le _ _).trans (max_le ?_ ((natDegree_mul_le).trans ?_)) <;> simp
      exact (natDegree_add_le _ _).trans (max_le ((hp _).trans (by omega))
        (natDegree_mul_le.trans ((Nat.add_le_add ha (hp _)).trans (by omega))))
    obtain ⟨Q,hQ,ev⟩ := ih rs.tail q (k+1) hq
    refine ⟨Q,by omega,fun z => ?_⟩
    rw [ev,Whir.foldRowE]
    simp only [q,a,r,eval_add,eval_mul,eval_C,eval_X]

theorem row_polynomial (cs : Array (FE2 × FE2)) (hc : cs.size = 4) (row : ByteArray) :
    ∃ Q : E2[X], Q.natDegree ≤ 4 ∧ ∀ x : Word, Q.eval (embed x) = RowFold.result x cs row := by
  let vs := Array.ofFn fun i : Fin 16 => readE row (16*i.val)
  obtain ⟨Q,hQ,ev⟩ := folded_polynomial 4 (cs.toList.map roundOf)
    (fun u => C vs[bitsToNat u]!.toE2) 0 (by intro i; simp)
  refine ⟨Q,hQ,fun x => ?_⟩
  rw [ev,RowFold.result,row_eq,row_fold _ _ 4 (by simpa using hc) _ (by simp)]
  simp only [eval_C,vs]
  rfl

theorem row_agreement_bound (cs : Array (FE2 × FE2)) (hc : cs.size = 4)
    (P : E2[X]) (hn : 4 < P.natDegree) (row : ByteArray) :
    (univ.filter fun z : Fin (2^64) =>
      RowFold.result (BitVec.ofFin z) cs row = P.eval (embed (BitVec.ofFin z))).card ≤ P.natDegree := by
  obtain ⟨Q,hQ,ev⟩ := row_polynomial cs hc row
  let d : Fin (2^64) ↪ E2 := wordEquiv.symm.toEmbedding.trans embed
  have hnz : Q - P ≠ 0 := sub_ne_zero.mpr fun h => by rw [h] at hQ; omega
  refine (card_filter_eval_eq_zero_le d hnz _ ?_).trans ((natDegree_sub_le _ _).trans (max_le (by omega) le_rfl))
  intro i hi
  rw [eval_sub]
  exact sub_eq_zero.mpr ((ev _).trans (mem_filter.mp hi).2)

end
end Packed674.Machine

end ScopePackedHiddenRow

section ScopePackedBinding


namespace Packed674.Layer
open RecursionFast Lvm.X Lvm.Bip Multiproof.TruncatedMerkle Lvm6.Params17BS
set_option maxRecDepth 5000
set_option maxHeartbeats 450000
variable {l : Layer} {pre : Log} {root : Digest} {p i : Nat}

def Unambiguous (l : Layer) (pre : Log) (root : Digest) (p : Nat) : Prop :=
  ∀ shift i, l.leaf p / 2^shift = i → 0 < i →
    ∀ q a, l.Linked root pre i a → (q ++ l.header i,a) ∈ pre →
      q.size = (if i < l.count then 64 else 256) →
      ¬ l.Competing i pre (q ++ l.header i) a

theorem Unambiguous.clear {c : Digest} {π : Proof} {L : Log} {r : Reader c π L}
    (h : l.Unambiguous (L.take r.cutoff) root p) : l.Clear r root p := by
  intro shift i hi hp q a link k hk eq len clash
  have he : (q ++ l.header i,a) ∈ L.take r.cutoff :=
    List.mem_iff_getElem.mpr ⟨k,by rw [List.length_take]; have := r.hc; omega,by rw [List.getElem_take,eq]⟩
  apply h shift i hi hp q a link he len
  obtain ⟨q',b,mem,rest⟩ := clash
  exact ⟨q',b,List.mem_of_mem_take (by
    rw [List.take_take,min_eq_left hk.le]; exact mem : (q',b) ∈ (L.take r.cutoff).take k),rest⟩

theorem Unambiguous.key (h : l.Unambiguous pre root p)
    (shift : Nat) (hid : l.leaf p / 2^shift = i) (pos : 0 < i) (hi : i < 2*l.count)
    (q : ByteArray) (a : Digest) (link : l.Linked root pre i a)
    (mem : (q ++ l.header i,a) ∈ pre)
    (len : q.size = (if i < l.count then 64 else 256)) :
    ∃ b, l.firstKey pre i (trimMchg (l.width i) a) = some (q ++ l.header i,b) := by
  have hdr := (index_keys l i hi q).1
  have size : (q ++ l.header i).size = (if i < l.count then 69 else 261) := by
    rw [ByteArray.size_append,len,show (l.header i).size = 5 by simp [header,ByteArray.size]]
    split <;> decide
  unfold firstKey
  cases he : pre.find? _ with
  | none =>
    have bad := List.find?_eq_none.mp he _ mem
    simp [keyMatch,size,hdr,lanes] at bad
  | some e =>
    obtain ⟨z,b⟩ := e
    have test := List.find?_some he
    simp only [keyMatch,decide_eq_true_eq] at test
    have eq : z = q ++ l.header i := by
      by_contra ne
      exact h shift i hid pos q a link mem len
        ⟨z,b,List.mem_of_find?_eq_some he,ne,test.1.trans size.symm,
          test.2.1.trans hdr.symm,packBytes_digest_inj test.2.2⟩
    exact ⟨b,by rw [eq]⟩
end Packed674.Layer


end ScopePackedBinding

section ScopePackedVectorRun


namespace Packed674.Machine.Future
open RecursionFast Lvm Lvm.FS LeanVM.Parameters Finset Lvm6.Balanced
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 6000

theorem section_mem {n : Nat} {A : Finset (Draw (n+1))} {x : Draw (n+1)} (hx : x ∈ A) :
    Fin.tail x ∈ sectionAt A (x 0) :=
  mem_filter.mpr ⟨mem_univ _,by rw [Fin.cons_self_tail]; exact hx⟩

theorem follow_run {n : Nat} {A : Finset (Draw n)} {x : Draw n} (hx : x ∈ A)
    {L tail : Log} {q : ByteArray} {a : Digest}
    (clean : ¬FullBad ((L ++ [(q,a)]) ++ tail))
    (seen : Recorded ((L ++ [(q,a)]) ++ tail) (digestBytes a) x) :
    run (follow A a) tail = .done true := by
  induction n generalizing L tail q a with
  | zero =>
    rw [follow,run_done,decide_eq_true (show A.Nonempty from ⟨x,hx⟩)]
  | succ n ih =>
    rw [Recorded] at seen
    have later := answer_later clean (b := x 0) (by rw [ByteArray.append_empty]; exact seen.1)
    rw [ByteArray.append_empty] at later
    obtain ⟨xs,ys,rfl⟩ := List.append_of_mem later
    have un : (((L ++ [(q,a)]) ++ (xs ++ (digestBytes a,x 0)::ys)).map Prod.fst).Nodup :=
      Classical.byContradiction fun e => clean (.inl e)
    rw [List.map_append,List.nodup_append] at un
    rw [follow,run_answer _ _ _ _ _ un.2.1]
    refine ih (section_mem hx) (L := L ++ [(q,a)] ++ xs) (q := digestBytes a) ?_ ?_
    · simpa only [List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using clean
    · simpa only [List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using seen.2

theorem vector_escape {n : Nat} (A : Finset (Draw (n+1))) {x : Draw (n+1)}
    {p : Plan} {L tail : Log} {q : ByteArray}
    (ne : L ≠ []) (clean : ¬FullBad ((L ++ [(q,x 0)]) ++ tail))
    (live : (book p ((L ++ [(q,x 0)]) ++ tail)).failed = false)
    (selected : p.issue L q = vector A)
    (seen : Recorded ((L ++ [(q,x 0)]) ++ tail) q x) : x ∉ A := by
  intro hx
  have h := safe ne live
  rw [Recorded] at seen
  rw [selected,vector,follow_run (section_mem hx) clean seen.2] at h
  exact Bool.noConfusion h

end
end Packed674.Machine.Future

end ScopePackedVectorRun

section ScopePackedMaskBook


namespace Packed674.Machine
open RecursionFast Lvm.FS Lvm.Bip Lvm6 Lvm6.UnifiedPot Lvm6.Inner4Ary.Whir4Ext
open Lvm6.Balanced.PackedTable Lvm6.Balanced.Table Finset
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 600000
set_option linter.constructorNameAsVariable false
attribute [local irreducible] keys maskLimit

abbrev Plans := ∀ u : Assignment keys, Fin (maskLimit u) → Future.Plan

namespace Plans

def funds (p : Plans) (u : Assignment keys) (L : Log) : ℝ≥0 :=
  ∑ i, Future.capital (p u i) L

def value (p : Plans) (L : Log) : ℝ≥0 :=
  (∑ u : Assignment keys, funds p (complete L u) L) / Fintype.card (Assignment keys)

theorem funds_live (p : Plans) (u : Assignment keys) (L : Log) (h : funds p u L < 1)
    (i : Fin (maskLimit u)) : (Future.book (p u i) L).failed = false := by
  apply Future.total_live
  exact lt_of_le_of_lt (single_le_sum (f := fun i => Future.capital (p u i) L)
    (fun _ _ => zero_le) (mem_univ i)) h

theorem funds_step_with (p : Plans) (u : Assignment keys) {L : Log} {q : ByteArray}
    {E : ℝ≥0} (hE : ∑ i, (p u i).excess L q ≤ E)
    (ne : L ≠ []) (cleanL : ¬FullBad L) :
    ∑ d : Digest, funds p u (L ++ [(q,d)]) ≤
      (funds p u L + if Quiet L q then (maskLimit u : ℝ≥0) * ε4_nn + E else 0) * 2^256 := by
  unfold funds
  rw [sum_comm]
  apply (sum_le_sum (fun i _ => Future.capital_step (p u i) q ne cleanL)).trans
  rw [← sum_mul,sum_add_distrib]
  refine mul_le_mul_of_nonneg_right (add_le_add le_rfl ?_) zero_le
  by_cases hq : Quiet L q
  · simp only [ite_eq_left hq, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact add_le_add le_rfl hE
  · simp [ite_eq_right hq]

theorem funds_step (p : Plans) (hz : ∀ u i L q, (p u i).excess L q = 0)
    (u : Assignment keys) {L : Log} {q : ByteArray}
    (ne : L ≠ []) (cleanL : ¬FullBad L) :
    ∑ d : Digest, funds p u (L ++ [(q,d)]) ≤
      (funds p u L + if Quiet L q then (maskLimit u : ℝ≥0) * ε4_nn else 0) * 2^256 := by
  simpa only [add_zero] using funds_step_with p u (E := 0) (by simp [hz]) ne cleanL

theorem reveal (p : Plans) (sep : ∀ u i, Future.Separate (p u i)) (L : Log) (q : ByteArray)
    (fresh : q ∉ L.map Prod.fst) (hq : q ∈ keys) :
    ∑ d : Digest, value p (L ++ [(q,d)]) ≤ value p L * 2^256 := by
  have none : answer L q = none := by
    apply List.find?_eq_none.mpr
    intro e he hm
    exact fresh (List.mem_map.mpr ⟨e,he,of_decide_eq_true hm⟩)
  let f := fun u : Assignment keys => funds p (complete L u) L
  have swap : (∑ d : Digest, ∑ u, f (Function.update u ⟨q,hq⟩ d)) =
      (∑ u, f u) * 2^256 := by
    rw [← swap_average ⟨q,hq⟩ f,mul_comm _ ((2:ℝ≥0)^256),mul_inv_cancel_left₀ (by positivity)]
  unfold value
  rw [← sum_div,div_mul_eq_mul_div,← swap]
  refine div_le_div_of_nonneg_right ?_ zero_le
  refine sum_le_sum fun d _ => sum_le_sum fun u _ => ?_
  rw [show complete (L ++ [(q,d)]) u = complete L (Function.update u ⟨q,hq⟩ d) from
    complete_fresh L u ⟨q,hq⟩ d none]
  exact sum_le_sum fun i _ => sep _ i L q d hq

theorem outside_with (p : Plans) {L : Log} {q : ByteArray} {E : ℝ≥0}
    (hE : ∀ u, ∑ i, (p u i).excess L q ≤ E) (ne : L ≠ [])
    (valid : ¬FullBad L) (hq : q ∉ keys) :
    ∑ d : Digest, value p (L ++ [(q,d)]) ≤
      (value p L + if Quiet L q then maskRate L + E else 0) * 2^256 := by
  let N := Fintype.card (Assignment keys)
  have hn : (N : ℝ≥0) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold value
  simp only [complete_other L _ _ hq]
  rw [← sum_div,sum_comm]
  apply le_trans (div_le_div_of_nonneg_right (sum_le_sum (fun u _ =>
    funds_step_with p (complete L u) (q := q) (hE _) ne valid)) zero_le)
  rw [← sum_mul,sum_add_distrib,mul_div_right_comm,add_div]
  by_cases h : Quiet L q
  · have hn' : ((Fintype.card (Assignment keys) : ℕ) : ℝ≥0) ≠ 0 := hn
    simp only [ite_eq_left h, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
      add_div, mul_div_cancel_left₀ _ hn', maskRate, le_refl]
  · simp only [ite_eq_right h,sum_const_zero,zero_div,le_refl]

theorem outside (p : Plans) (hz : ∀ u i L q, (p u i).excess L q = 0) {L : Log} {q : ByteArray} (ne : L ≠ [])
    (valid : ¬FullBad L) (hq : q ∉ keys) :
    ∑ d : Digest, value p (L ++ [(q,d)]) ≤
      (value p L + if Quiet L q then maskRate L else 0) * 2^256 := by
  simpa only [add_zero] using outside_with p (E := 0) (fun _ => by simp [hz]) ne valid hq

end Plans
end
end Packed674.Machine

end ScopePackedMaskBook

section ScopePackedBEEPSampled


namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Recovery
open scoped Classical
noncomputable section
set_option maxRecDepth 5000

variable {l : Layer} {root : Digest} {L : Log} {cs : Array (FE2 × FE2)} {poly : Array FE2}
    {ps : List Nat} {u : Wire.Cursor} {rows out : Array Sample}

theorem collect_mem (s : Sample) (h : s ∈ rows.toList) (x : Nat) (row : ByteArray) :
    s ∈ (Wire.collect l cs x row rows).toList := by
  unfold Wire.collect
  split
  · simp [h]
  · exact h

theorem evidence_in (ev : Wire.Evidence l root L cs poly ps u rows out) :
    ∀ s ∈ rows.toList, s ∈ out.toList := by
  induction ev with
  | done => exact fun _ h => h
  | step _ _ _ _ ih => exact fun s h => ih _ (collect_mem s h _ _)

theorem evidence_at (ev : Wire.Evidence l root L cs poly ps u rows out) (p : Nat) (hp : p ∈ ps) :
    ∃ x row c c', (l.point p).runLog L = some x ∧ Wire.readRow l cs poly x c = some (row,c') ∧
      l.Opened root L p row ∧ ∀ s ∈ (Wire.collect l cs x row #[]).toList, s ∈ out.toList := by
  induction ev with
  | done => simp at hp
  | step pt read opened rest ih =>
    rcases List.mem_cons.mp hp with rfl | hp
    · refine ⟨_,_,_,_,pt,read,opened,fun s hs => evidence_in rest s ?_⟩
      unfold Wire.collect at hs ⊢
      split <;> simp_all
    · exact ih hp

theorem read_last {x : Nat} {c c' : Wire.Cursor} {row : ByteArray}
    (read : Wire.readRow .last cs poly x c = some (row,c')) :
    ∃ wire, Packed674.restore ⟨x.toUInt64⟩ cs poly wire = some row := by
  simp [Wire.readRow,guard] at read
  split at read <;> simp [Option.bind_eq_some_iff] at read
  exact ⟨_,read.1⟩

end
end Packed674.Machine

end ScopePackedBEEPSampled

section ScopePackedHiddenTail



namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.Balanced
open Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open PackedTable Table LatePoint Layer
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000
attribute [local irreducible] keys PackedTable.projected

-- A hidden point has no logged digest, so completion leaves its coordinate unchanged.
theorem hidden_coordinate (k : Fin 3) (L : Log) (u : Assignment keys) (i : Position k)
    (miss : ((tree k).point i.val).runLog L = none) :
    coordinates (Table.complete L u) k i = coordinates u k i := by
  apply BitVec.eq_of_toNat_eq
  rw [coordinates,coordinates,iid_apply,iid_apply,block_projected,block_projected]
  rw [Layer.point,Layer.request_eq,OProg.runLog] at miss
  let g := (hiddenSplit k [] ((positions k).symm i)).1
  have eq : (groupKey g).val = DomainLog.request (tree k).idx (i.val / 4) := by
    change DomainLog.request k.val (i.val / 4) = _
    rw [show (tree k).idx = k.val by fin_cases k <;> decide]
  have no : answer L (groupKey g).val = none := by
    rw [eq,answer]
    cases e : L.find? (fun x => decide (x.1 = DomainLog.request (tree k).idx (i.val/4))) with
    | none => rfl
    | some x => simp [e,OProg.runLog] at miss
  have fix : Table.complete L u (groupKey g) = u (groupKey g) := by simp [Table.complete,no]
  rw [fix]

def hiddenBad (k : Fin 3) (pre : Log) (root : Digest) (cs : Array (FE2 × FE2))
    (P : E2[X]) (L : Log) : Finset (Assignment keys) :=
  univ.filter fun u => Future.slack (tree k) <
    ((sites k pre root (coordinates (Table.complete L u) k) cs P).filter fun j =>
      ((tree k).point j.val).runLog L = none).card

theorem hidden_tail (k : Fin 3) (pre : Log) (root : Digest) (cs : Array (FE2 × FE2))
    (P : E2[X]) (L : Log) (hc : cs.size = 4) (hd : P.natDegree ≤ Recovery.degree k)
    (hn : 4 < P.natDegree) :
    (hiddenBad k pre root cs P L).card * 2^(24*(Future.slack (tree k)+1)) ≤
      Fintype.card (Assignment keys) := by
  let row (i : Position k) := ((tree k).prefixRow pre root i.val).getD .empty
  let S (i : Position k) := univ.filter fun z : Coordinate =>
    RowFold.result (BitVec.ofFin z) cs (row i) = P.eval (embed (BitVec.ofFin z))
  let b := Future.slack (tree k)+1
  let A := univ.filter fun x : Position k → Coordinate => b ≤ (univ.filter fun i => x i ∈ S i).card
  have hs : ∀ i, (S i).card ≤ 2^16 := fun i =>
    (row_agreement_bound cs hc P hn (row i)).trans (hd.trans (by fin_cases k <;> decide))
  refine HiddenCount.lift k _ A _ (HiddenCount.tail k S b hs A (fun _ hx => (mem_filter.mp hx).2)) ?_
  intro u hu
  refine mem_filter.mpr ⟨mem_univ _,(Nat.succ_le_of_lt (mem_filter.mp hu).2).trans ?_⟩
  apply card_le_card
  intro i hi
  obtain ⟨site,miss⟩ := mem_filter.mp hi
  obtain ⟨v,hv,hit⟩ := (mem_filter.mp site).2
  rw [hidden_coordinate k L u i miss] at hit
  refine mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  simpa only [row,hv,Option.getD_some] using hit

end
end Packed674.Machine

end ScopePackedHiddenTail

section ScopePackedBindingRow


namespace Packed674.Layer
open Lvm6.CompactB RecursionFast Lvm.X Lvm.Bip Multiproof.TruncatedMerkle Lvm6.Params17BS
set_option maxRecDepth 5000
set_option maxHeartbeats 450000
variable {l : Layer} {pre : Log} {root : Digest} {p i : Nat}

theorem Unambiguous.walk (h : l.Unambiguous pre root p)
    {a : Digest} (link : l.Linked root pre i a)
    (shift : Nat) (hid : l.leaf p / 2^shift = i) (hi : i < 2*l.count) :
    l.prefixWalk pre p root shift i.log2 = some (trimMchg (l.width i) a) := by
  induction link generalizing shift with
  | top => rw [show (1:Nat).log2 = 0 by decide,prefixWalk,show l.width 1 = 32 from rfl,trimMchg_32]
  | @left i a b d he par ih =>
    have pos := par.positive
    have dep : (2*i).log2 = i.log2+1 := child_log i 0 pos (by decide)
    have eq := parent_index (p := l.leaf p) (shift := shift) (i := i) (bit := 0) (by decide) hid
    have prev := ih (shift+1) eq (by omega)
    let x := trimMchg (l.width (2*i)) a
    let y := trimMchg (l.width (2*i)) b
    let q := ByteArray.mk x.toArray ++ ByteArray.mk y.toArray
    have len : q.size = (if i < l.count then 64 else 256) := by
      rw [ite_eq_left (by omega)]
      unfold q
      rw [ByteArray.size_append]
      change x.toArray.size + y.toArray.size = 64
      rw [x.size_toArray,y.size_toArray]
    obtain ⟨z,key⟩ := h.key _ eq pos (by omega) q d par he len
    have half := halves x y (l.header i) (l.leaf p / 2^shift % 2)
    have branch : l.leaf p / 2^shift % 2 = 0 := by omega
    simp only [ite_eq_left branch] at half
    rw [dep,prefixWalk,prev]
    simp only [bind,Option.bind_some,eq,key,pure,ite_eq_left branch]
    exact congrArg some (packBytes_digest_inj half)
  | @right i a b d he par ih =>
    have pos := par.positive
    have dep : (2*i+1).log2 = i.log2+1 := child_log i 1 pos (by decide)
    have eq := parent_index (p := l.leaf p) (shift := shift) (i := i) (bit := 1) (by decide) hid
    have prev := ih (shift+1) eq (by omega)
    let x := trimMchg (l.width (2*i)) a
    let y := trimMchg (l.width (2*i)) b
    let q := ByteArray.mk x.toArray ++ ByteArray.mk y.toArray
    have len : q.size = (if i < l.count then 64 else 256) := by
      rw [ite_eq_left (by omega)]
      unfold q
      rw [ByteArray.size_append]
      change x.toArray.size + y.toArray.size = 64
      rw [x.size_toArray,y.size_toArray]
    obtain ⟨z,key⟩ := h.key _ eq pos (by omega) q d par he len
    have half := halves x y (l.header i) (l.leaf p / 2^shift % 2)
    have branch : ¬ l.leaf p / 2^shift % 2 = 0 := by omega
    simp only [ite_eq_right branch] at half
    rw [dep,prefixWalk,prev,sibling_width l pos]
    simp only [bind,Option.bind_some,eq,key,pure,ite_eq_right branch]
    exact congrArg some (packBytes_digest_inj half)

theorem Unambiguous.row (h : l.Unambiguous pre root p) {row : ByteArray}
    (op : l.Opened root pre p row) : l.prefixRow pre root p = some row := by
  obtain ⟨hp,sz,d,mem,link⟩ := op
  obtain ⟨lo,hi⟩ := l.leaf_range p hp
  obtain ⟨z,key⟩ := h.key 0 (by simp) link.positive hi row d link mem (by rwa [ite_eq_right (not_lt.mpr lo)])
  rw [prefixRow,h.walk link 0 (by simp) hi]
  simp only [bind,Option.bind_some,key,pure]
  rw [ByteArray.extract_append_left_exact _ _ _ _ sz.ge,← sz,ByteArray.extract_zero_size]

end Packed674.Layer

end ScopePackedBindingRow

section ScopePackedFieldEvent


namespace Packed674.Machine.Future
open RecursionFast Lvm Lvm.FS LeanVM.Parameters Finset Lvm6.Balanced Wire
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 450000
set_option exponentiation.threshold 1024

variable {n : Nat}

def fieldEvent (price : Nat) (bad : Finset (Fin (n+1) → E2)) : Finset (Draw (n+1)) :=
  univ.filter fun x => ticket (x 0) < fee price ∧ (fun i => fieldOf (x i)) ∈ bad

theorem field_card_aux (price : Nat) (bad : Finset (Fin (n+1) → E2))
    (S : Finset (Draw (n+1)))
    (ok : ∀ x ∈ S, ticket (x 0) < fee price ∧ (fun i => fieldOf (x i)) ∈ bad) :
    S.card ≤ bad.card * fee price * (2^64 * (2^64 * 2^64)^n) := by
  have prop (x : ↥S) := ok x.val x.property
  let enc : ↥S → (↥bad × Fin (fee price)) × LatePoint.Coordinate ×
      (Fin n → LatePoint.Coordinate × LatePoint.Coordinate) :=
    fun x => ((⟨fun i => fieldOf (x.val i),(prop x).2⟩,⟨ticket (x.val 0),(prop x).1⟩),
      LatePoint.lanes (x.val 0) 3,fun i =>
        (LatePoint.lanes (x.val i.succ) 2,LatePoint.lanes (x.val i.succ) 3))
  have he : Function.Injective enc := by
    intro x y h
    apply Subtype.ext
    funext j
    have low : fieldOf (x.val j) = fieldOf (y.val j) := congrArg (fun z => z.1.1.val j) h
    cases j using Fin.cases with
    | zero =>
      exact fields_inj low (congrArg (fun z => z.1.2.val) h) (congrArg (fun z => z.2.1) h)
    | succ i =>
      have e := FE2.toE2_injective low
      apply LatePoint.lanes_injective
      funext a
      fin_cases a
      · rw [packed_word,packed_word]
        exact congrArg (fun w : FE2 => w.re.val.toBitVec.toFin) e
      · rw [packed_word,packed_word]
        exact congrArg (fun w : FE2 => w.im.val.toBitVec.toFin) e
      · exact congrArg (fun z => (z.2.2 i).1) h
      · exact congrArg (fun z => (z.2.2 i).2) h
  simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,LatePoint.Coordinate,
    Fintype.card_fin] using Fintype.card_le_of_injective enc he

theorem field_card (price : Nat) (bad : Finset (Fin (n+1) → E2)) :
    (fieldEvent price bad).card ≤ bad.card * fee price * (2^64 * (2^64 * 2^64)^n) :=
  field_card_aux price bad _ (fun _ hx => (mem_filter.mp hx).2)

theorem field_budget (price : Nat) (bad : Finset (Fin (n+1) → E2))
    (bound : bad.card * 2^128 ≤ price * (2^128)^(n+1)) :
    (fieldEvent price bad).card * 2^139 ≤ 1895 * 2^256 * (2^256)^n := by
  rw [pow_succ _ n,← mul_assoc] at bound
  have hb := Nat.le_of_mul_le_mul_right bound (by decide : 0 < 2^128)
  have fee_le : price * fee price ≤ 1895 * 2^53 := Nat.mul_div_le _ _
  have aux : bad.card * fee price ≤ 1895 * 2^53 * (2^128)^n :=
    (Nat.mul_le_mul_right _ hb).trans (by rw [Nat.mul_right_comm]; exact Nat.mul_le_mul_right _ fee_le)
  apply (Nat.mul_le_mul_right _ ((field_card price bad).trans (Nat.mul_le_mul_right _ aux))).trans
  rw [show (2:Nat)^64 * 2^64 = 2^128 by decide,show (2:Nat)^256 = 2^128 * 2^128 by decide,
    mul_pow]
  exact le_of_eq (by ring)
end
end Packed674.Machine.Future

end ScopePackedFieldEvent

section ScopePackedMaskLaw


namespace Packed674.Machine
open RecursionFast Lvm.FS Lvm.Bip Lvm6 Lvm6.UnifiedPot Lvm6.Inner4Ary.Whir4Ext
open Lvm6.Balanced.PackedTable Lvm6.Balanced.Table Finset
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 8000
set_option linter.constructorNameAsVariable false
attribute [local irreducible] keys maskLimit risk

theorem Plans.zero (p : Plans) (L : Log) (short : L.length ≤ 1) : Plans.value p L = 0 := by
  have empty (b : Future.Plan) : Future.track b L = [] := by
    cases L with
    | nil => simp [Future.track,List.reverseRecOn]
    | cons hd tl =>
      cases tl with
      | nil => simpa using Future.track_add b [] hd.1 hd.2
      | cons => simp at short
  unfold Plans.value
  rw [sum_eq_zero,zero_div]
  intro u _
  unfold Plans.funds
  exact sum_eq_zero fun i _ => by simp only [Future.capital,empty,Future.totalRisk,List.map_nil,List.sum_nil]

theorem Plans.law (p : Plans) (sep : ∀ u i, Future.Separate (p u i))
    (hz : ∀ u i L q, (p u i).excess L q = 0) :
    MaskLaw (withDomain risk (Plans.value p)) where
  empty := by rw [withDomain,ite_eq_left rfl,Plans.zero p _ (by simp),zero_add]
  step := by
    intro L q hl hb hs hf
    have hr : ∑ d : Digest, risk (L ++ [(q,d)]) = risk L * 2^256 := by
      rw [← risk_step L q hf,mul_comm _ ((2:ℝ≥0)^256),mul_inv_cancel_left₀ (by positivity)]
    apply le_trans (b := ∑ d : Digest, (Plans.value p (L ++ [(q,d)]) + risk (L ++ [(q,d)])))
    · apply sum_le_sum
      intro d _
      unfold clean
      split
      · exact zero_le
      · simp [withDomain]
    rw [sum_add_distrib,hr]
    by_cases hn : L = []
    · subst L
      simp only [List.nil_append,withDomain,Plans.zero p [] (by simp),ite_true,quiet_first,zero_add,
        Plans.zero p [(q,_)] (by simp),sum_const_zero]
      exact mul_le_mul_of_nonneg_right (initial_fits.trans (mask_min [])) zero_le
    · rw [withDomain,ite_eq_right hn,add_right_comm,add_mul _ (risk L)]
      refine add_le_add ?_ le_rfl
      by_cases hq : q ∈ keys
      · exact (Plans.reveal p sep L q hf hq).trans (mul_le_mul_of_nonneg_right le_self_add zero_le)
      · exact Plans.outside p hz hn hb hq

end
end Packed674.Machine

end ScopePackedMaskLaw

section ScopePackedBEEPPoints



namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Recovery
open scoped Classical
noncomputable section
set_option maxRecDepth 5000

theorem sampled {k : Fin 3} {root : Digest} {L : Log} {cs : Array (FE2 × FE2)} {poly : Array FE2}
    {ps : List Nat} {u : Wire.Cursor} {rows out : Array Sample}
    (x : Position k → Word) (P : E2[X])
    (consistent : ∀ j : Position k, ∀ z, ((tree k).point j.val).runLog L = some z → z = (x j).toNat)
    (ev : Wire.Evidence (tree k) root L cs poly ps u rows out)
    (early : tree k ≠ .last → ∀ s ∈ out.toList, s.target.toE2 = P.eval s.z.toE2)
    (last : tree k = .last → ∀ z, (eval132 z poly).toE2 = P.eval (Quad.C z.toBF64)) :
    ∀ j : Position k, j.val ∈ ps → ∃ row,
      (tree k).Opened root L j.val row ∧ RowFold.result (x j) cs row = P.eval (embed (x j)) := by
  intro j hj
  obtain ⟨z,row,c,c',pt,read,opened,mem⟩ := evidence_at ev _ hj
  refine ⟨row,opened,?_⟩
  have hz : (⟨z.toUInt64⟩ : FK) = RowFold.pointK (x j) := by
    rw [consistent j z pt]
    simp [RowFold.pointK,Nat.toUInt64]
  by_cases h : tree k = .last
  · rw [h] at read
    obtain ⟨wire,rest⟩ := read_last read
    rw [hz] at rest
    exact (BEEP.restore_eq rest).trans (last h _)
  · let ptK := RowFold.pointK (x j)
    let s := Sample.mk (FE2.ofK ptK) [] (foldRow ptK cs (Array.ofFn fun i : Fin 16 => readE row (16*i.val)))
    have eq := early h s (mem s (by simp [Wire.collect,h,hz,s,ptK]))
    change RowFold.result (x j) cs row = P.eval (FE2.ofK ptK).toE2 at eq
    rw [FE2.toE2_ofK] at eq
    exact eq

end
end Packed674.Machine

end ScopePackedBEEPPoints

section ScopePackedHiddenAdaptive



namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.Balanced
open Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open PackedTable Table LatePoint Layer
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000
attribute [local irreducible] keys PackedTable.projected

open HiddenCount (Domain)

def hiddenAdaptiveBad (k : Fin 3) (pre : Log) (root : Digest) (cs : Array (FE2 × FE2))
    (P : Domain → E2[X]) (L : Log) : Finset Domain :=
  univ.filter fun u => 4 < (P u).natDegree ∧ (P u).natDegree ≤ Recovery.degree k ∧
    u ∈ hiddenBad k pre root cs (P u) L

theorem hidden_adaptive_tail (k : Fin 3) (pre : Log) (root : Digest) (cs : Array (FE2 × FE2))
    (P : Domain → E2[X]) (L : Log) (hc : cs.size = 4)
    (stable : ∀ u v, (∀ l : Fin 3, l ≠ k →
        coordinates (Table.complete L u) l = coordinates (Table.complete L v) l) → P u = P v) :
    (hiddenAdaptiveBad k pre root cs P L).card * 2^(24*(Future.slack (tree k)+1)) ≤
      Fintype.card Domain := by
  let B (u : Domain) := if 4 < (P u).natDegree ∧ (P u).natDegree ≤ Recovery.degree k
    then hiddenBad k pre root cs (P u) L else ∅
  refine HiddenCount.conditional (HiddenCount.exchange k) (HiddenCount.twice k) _ B _ ?_ ?_
  · intro u
    unfold B
    split
    next h => exact hidden_tail k pre root cs _ L hc h.2 h.1
    next => simp
  · intro u hu v
    obtain ⟨lo,hi,bad⟩ := (mem_filter.mp hu).2
    have e := stable (HiddenCount.exchange k u v) u (HiddenCount.elsewhere k L u v)
    unfold B
    rw [e,ite_eq_left ⟨lo,hi⟩,hiddenBad,mem_filter,HiddenCount.here]
    exact ⟨mem_univ _,(mem_filter.mp bad).2⟩

end
end Packed674.Machine

end ScopePackedHiddenAdaptive

section ScopePackedRaggedKey




namespace Packed674.Binding
open RecursionFast Lvm.Bip Lvm6.Params17BS Layer Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

variable {l : Layer} {i p : Nat} {q : ByteArray} {L : Log} {a root : Digest}

def offset (i : Nat) := i - 2^i.log2

theorem node_width (l : Layer) (i : Nat) : bytes l.idx i.log2 = l.width i := by
  cases l <;> simp [bytes,height,Layer.idx,Layer.width,Layer.height] <;> grind

theorem node_level (l : Layer) (i : Nat) (pos : 0 < i) (hi : i < 2*l.count) :
    i.log2 ≤ height l.idx ∧ offset i < 2^i.log2 := by
  have ⟨le,lt⟩ := (Nat.log2_eq_iff (Nat.ne_of_gt pos)).mp rfl
  have bound : i < 2^(height l.idx+1) := by
    cases l <;> simp [Layer.count,height,Layer.idx] at * <;> omega
  rw [pow_succ] at lt
  unfold offset
  exact ⟨Nat.le_of_lt_succ (Nat.lt_of_not_ge (fun h => (Nat.not_le_of_lt bound)
    ((Nat.pow_le_pow_right (by decide : 0 < 2) h).trans le))),by omega⟩

theorem ofU32_bound (a b c d : UInt8) : ofU32LE a b c d < 2^32 := by
  have := a.toNat_lt
  have := b.toNat_lt
  have := c.toNat_lt
  have := d.toNat_lt
  unfold ofU32LE
  omega

theorem parts_bound {tag : UInt8} {n : Nat} (h : mchgHdr5Parts q = some (tag,n)) : n < 2^32 := by
  unfold mchgHdr5Parts at h
  split at h
  · obtain ⟨_,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    apply ofU32_bound
  · cases h

theorem classify_key (pos : 0 < i) (hi : i < 2*l.count)
    (len : q.size = 69 ∨ q.size = 261)
    (key : mchgHdr5OfQuery q = hdr5Word (l.nodeTag i) (l.idx * 2^29+i)) :
    classify q = some (decide (q.size = 69), l.idx, i.log2, offset i, bytes l.idx i.log2) := by
  have sz : 5 ≤ q.size := by omega
  obtain ⟨tag,n,h⟩ : ∃ t n, mchgHdr5Parts q = some (t,n) := by
    rw [mchgHdr5Parts,dite_eq_left sz]
    exact ⟨_,_,rfl⟩
  rw [mchgHdr5OfQuery,h] at key
  have hn := parts_bound h
  have bn := node_range l i hi
  have eq := congrArg BitVec.toNat key
  simp only [hdr5Word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hn,Nat.mod_eq_of_lt bn] at eq
  have htag := tag.toNat_lt
  have htag2 := (l.nodeTag i).toNat_lt
  have same : n = l.idx * 2^29 + i := by omega
  have bi : i < 2^29 := by cases l <;> simp [Layer.count] at hi <;> omega
  have dt : n / 2^29 = l.idx := by omega
  have di : n % 2^29 = i := by omega
  have ht : l.idx < 3 := by cases l <;> decide
  obtain ⟨lev,off⟩ := node_level l i pos hi
  unfold offset at *
  simp only [classify,guard,ite_eq_left len,h,bind,Option.bind_some,pure,dt,di,ite_eq_left (show l.idx < 3 ∧ 1 ≤ i ∧ i.log2 ≤ height l.idx ∧ i - 2^i.log2 < 2^i.log2 from ⟨ht,pos,lev,off⟩)]

end
end Packed674.Binding

end ScopePackedRaggedKey

section ScopePackedFieldPrice


namespace Packed674.Machine.Future
open RecursionFast Lvm Lvm.FS LeanVM.Parameters Finset Lvm6 Lvm6.Balanced
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Whir4Ext Wire
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 6000
set_option exponentiation.threshold 1024
variable {n : Nat}

theorem vector_price (A : Finset (Draw (n+1))) (m : Nat)
    (bound : A.card * 2^139 ≤ m * (1895 * 2^256 * (2^256)^n)) :
    ∑ a, (vector A a).risk ≤ (m : ℝ≥0) * ε4_nn * 2^256 := by
  apply le_of_mul_le_mul_right _ (show (0 : ℝ≥0) < (2^256)^n by positivity)
  have lim : (A.card : ℝ≥0) * 2^139 ≤ (m : ℝ≥0) * (1895 * 2^256 * (2^256)^n) := by
    exact_mod_cast bound
  rw [vector_mass,show ε4_nn = (1895:ℝ≥0)/2^139 by
    rw [← NNReal.coe_inj]; unfold ε4_nn; push_cast; norm_num [epsIBNum4_120],
    ← mul_div_assoc,div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  simpa only [mul_assoc] using lim

theorem vector_cost {L : Log} {q : ByteArray} (quiet : Quiet L q)
    (price : Nat) (bad : Finset (Fin (n+1) → E2))
    (bound : bad.card * 2^128 ≤ price * (2^128)^(n+1)) :
    Issued L q (fun a => (vector (fieldEvent price bad) a).risk) := by
  apply Issued.bounded quiet
  simpa only [Nat.cast_one,one_mul] using vector_price (fieldEvent price bad) 1
    (by rw [one_mul]; exact field_budget price bad bound)

theorem union_price {ι : Type} (C : Finset ι) (price : Nat)
    (bad : ι → Finset (Fin (n+1) → E2))
    (bound : ∀ i ∈ C, (bad i).card * 2^128 ≤ price * (2^128)^(n+1)) :
    ∑ a, (vector (C.biUnion fun i => fieldEvent price (bad i)) a).risk ≤
      (C.card : ℝ≥0) * ε4_nn * 2^256 := by
  apply vector_price
  apply (Nat.mul_le_mul_right _ card_biUnion_le).trans
  rw [sum_mul]
  exact (sum_le_sum (fun i hi => field_budget price (bad i) (bound i hi))).trans
    (by rw [sum_const,smul_eq_mul])

theorem fields_escape {price : Nat} {bad : Finset (Fin (n+1) → E2)} {x : Draw (n+1)}
    {p : Plan} {L tail : Log} {q : ByteArray}
    (ne : L ≠ []) (clean : ¬FullBad ((L ++ [(q,x 0)]) ++ tail))
    (live : (book p ((L ++ [(q,x 0)]) ++ tail)).failed = false)
    (selected : p.issue L q = vector (fieldEvent price bad))
    (seen : Recorded ((L ++ [(q,x 0)]) ++ tail) q x) (paid : ticket (x 0) < fee price) :
    (fun i => fieldOf (x i)) ∉ bad := fun h =>
  vector_escape _ ne clean live selected seen (mem_filter.mpr ⟨mem_univ _,paid,h⟩)

end
end Packed674.Machine.Future

end ScopePackedFieldPrice

section ScopePackedMaskJoint

namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm.X Lvm6 Lvm6.UnifiedPot Lvm6.Inner4Ary
open Lvm6.Inner4Ary.Whir4Ext Lvm6.Balanced Lvm6.Balanced.PackedTable Adaptive.DensePruning
open LeanVM.Parameters Polynomial Finset Table LatePoint
open Lvm.T Lvm.Nb Lvm6.CombinedCert
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 600000
set_option linter.constructorNameAsVariable false
attribute [local irreducible] keys PackedTable.projected Table.complete Plans.value

set_option linter.constructorNameAsVariable false in
theorem all_plans (p : Plans) (L : Log)
    (h : Plans.value p L + risk L < 1) :
    ∃ u : Assignment keys, (∀ i, (Future.book (p (Table.complete L u) i) L).failed = false) ∧
      ∀ k, ¬ MarkedFamily (coordinates (Table.complete L u) k) ∧
        ¬ Repeats 16 (coordinates (Table.complete L u) k) := by
  unfold Plans.value risk at h
  by_contra fail
  have pos : (0 : ℝ≥0) < Fintype.card (Assignment keys) := by exact_mod_cast Fintype.card_pos
  rw [← add_div,← sum_add_distrib,div_lt_iff₀ pos,one_mul] at h
  apply (not_le_of_gt h)
  have e : (∑ _ : Assignment keys, (1:ℝ≥0)) = Fintype.card (Assignment keys) := by
    rw [sum_const,card_univ,nsmul_eq_mul,mul_one]
  refine e.ge.trans (sum_le_sum ?_)
  intro u _
  split
  · exact le_add_self
  next hu =>
    rw [add_zero]
    apply le_of_not_gt
    intro hf
    apply fail
    exact ⟨u,Plans.funds_live p _ _ hf,unmarked_table (PackedTable.projected [] (Table.complete L u)) hu⟩

attribute [local irreducible] risk
def MaskRecovery (off : Log → Prop) (terminal : XIR) (p : Plans) (vk : Digest) : Prop :=
  ∀ L c pi (u : Assignment keys),
    ¬off L → (∀ i, LiveTranscript (Future.book (p (Table.complete L u) i)) L vk c pi) →
    (∀ k, ¬ MarkedFamily (coordinates (Table.complete L u) k) ∧
      ¬ Repeats 16 (coordinates (Table.complete L u) k)) →
    ∃ w, Rel (accV succinct vk) c w ∧
      (InDomFinal c pi L →
        decodeWit (semXIR (extractorInput c pi L).toArray terminal
          (initStFinal (extractorInput c pi L))).o.toList = some w)

theorem MaskRecovery.extract {off : Log → Prop} {terminal : XIR} {p : Plans} {vk : Digest}
    (h : MaskRecovery off terminal p vk) :
    MaskExtraction (fun L => BadOff L ∨ off L) terminal (withDomain risk (Plans.value p)) vk := by
  intro L c pi hl hb hf hs hS hB flag _guard hv
  have front := Front.accepted hv
  have ne : L ≠ [] := by
    obtain ⟨_,_,_,_,_,_,_,_,hm,_⟩ := front.start
    intro he
    rw [he] at hm
    cases hm
  rw [withDomain,ite_eq_right ne] at hs
  refine Exists.elim (all_plans p L hs) ?_
  rintro u ⟨live,good⟩
  have hu : (L.map Prod.fst).Nodup := by
    by_contra e
    exact hf (.inl e)
  exact h L c pi u (fun bad => hb (.inr bad)) (fun i => ⟨hl,(fun bad => hb (.inl bad)),hf,hu,live i,front,⟨hS,hB,flag⟩,
    coordinates (Table.complete L u),fun k => (good k).2,fun k => (good k).1,
    fun l k hk => logged_coordinate l k hk L u,
    fun k => packed_list (good k).1 (good k).2⟩) good

theorem load_budget {off : Log → Prop}
    (small : ∀ (G : OProg (Digest × Proof)) (n : Nat), (∀ H, (G.queries H).length ≤ n) → n ≤ logCap →
      prob (fun _ L => off L) G [] ≤ (n : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 141) :
    LoadBudget (fun L => BadOff L ∨ off L) := by
  intro G n bound cap
  apply (prob_or_le (fun _ L => BadOff L) (fun _ L => off L) G []).trans
  apply (add_le_add (prob_legacy_load G n bound cap) (small G n bound cap)).trans
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ zero_le
  norm_num

end
end Packed674.Machine

end ScopePackedMaskJoint

section ScopePackedBEEPBridge





namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Recovery
open scoped Classical
noncomputable section
set_option maxRecDepth 5000

def highE (p : Array FE2) (i : Nat) := p[i]!.toE2

theorem polynomial_eq (l : Fin 3) (lo hi : Nat → E2) :
    polynomial l lo hi = Basis.message (supplied l) (messageInput l lo hi) :=
  Basis.message_pad (by fin_cases l <;> decide) _

theorem polynomial_last (lo : Nat → E2) (p : Array FE2) :
    polynomial 2 lo (highE p) = BEEP.terminalPoly p := by
  rw [polynomial_eq]
  have h : messageInput 2 lo (highE p) = highE p := by
    funext i
    simp [messageInput,lowCount]
  rw [h]
  rfl

theorem polynomial_early (l : Fin 3) (hn : l ≠ 2) (lo : Nat → E2) (p : Array FE2) (z : FE2) :
    (polynomial l lo (highE p)).eval z.toE2 =
      (Basis.message (2^Basis.bits l) lo).eval z.toE2 +
        (overflow (factors z) (Basis.bits l) p).toE2 := by
  rw [polynomial_eq,show supplied l = 2^Basis.bits l+4 by simp [supplied,highCount,lowCount,hn,Basis.dim]]
  refine BEEP.split_at _ _ _ _ (by fin_cases l <;> decide) (by fin_cases l <;> decide) _ ?_ ?_
  · intro i hi
    simp [messageInput,lowCount,hn,Basis.dim,hi]
  · intro i hi
    simp [messageInput,lowCount,hn,Basis.dim,highE]

theorem sampled_last {root : Digest} {L : Log} {cs : Array (FE2 × FE2)} {poly : Array FE2}
    {ps : List Nat} {u : Wire.Cursor} {rows out : Array Sample}
    (x : Position 2 → Word) (lo : Nat → E2)
    (consistent : ∀ j : Position 2, ∀ z, ((tree 2).point j.val).runLog L = some z → z = (x j).toNat)
    (ev : Wire.Evidence (tree 2) root L cs poly ps u rows out) (hp : poly.size = 132) :
    ∀ j : Position 2, j.val ∈ ps → ∃ row,
      (tree 2).Opened root L j.val row ∧ RowFold.result (x j) cs row =
        (polynomial 2 lo (highE poly)).eval (embed (x j)) := by
  rw [polynomial_last]
  exact sampled x _ consistent ev (fun h => False.elim (h rfl)) (fun _ z => BEEP.eval132_spec z poly hp)

theorem early_clear (k : Fin 3) (hk : k ≠ 2) (lo : Nat → E2) (p : Array FE2)
    (ss rows : Array Sample)
    (clear : ∀ s ∈ (ss ++ rows).toList, s.target.toE2 + (overflow (factors s.z) (Basis.bits k) p).toE2 =
      (Basis.message (2^Basis.bits k) lo).eval s.z.toE2) :
    Adaptive.passes ss.toList (m := 0) (fun _ => polynomial k lo (highE p)) ∧
    ∀ s ∈ rows.toList, s.target.toE2 = (polynomial k lo (highE p)).eval s.z.toE2 := by
  have hold (s : Sample) (hs : s ∈ (ss ++ rows).toList) :
      s.target.toE2 = (polynomial k lo (highE p)).eval s.z.toE2 := by
    rw [polynomial_early k hk,← clear s hs,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  exact ⟨fun s hs => (hold s (by simp [hs])).symm,fun s hs => hold s (by simp [hs])⟩

end
end Packed674.Machine

end ScopePackedBEEPBridge

section ScopePackedRaggedHit


namespace Packed674.Binding
open RecursionFast Lvm.Bip Lvm6.Params17BS Layer Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

variable {l : Layer} {i p : Nat} {q : ByteArray} {L : Log} {a root : Digest}


def Hit (l : Layer) (L : Log) (i : Nat) :=
  offset i ∈ ragMchgHitNodes l.idx i.log2 L

theorem hit_of_earlier {q' : ByteArray} {b : Digest} {t s : Nat}
    (pos : 0 < i) (hi : i < 2*l.count) (earlier : s < t)
    (first : L[s]? = some (q',b)) (last : L[t]? = some (q,a))
    (len : q.size = 69 ∨ q.size = 261)
    (key : mchgHdr5OfQuery q = hdr5Word (l.nodeTag i) (l.idx * 2^29+i))
    (size : q'.size = q.size) (hdr : mchgHdr5OfQuery q' = mchgHdr5OfQuery q)
    (ans : trimMchg (l.width i) b = trimMchg (l.width i) a) : Hit l L i := by
  have ht := List.getElem?_eq_some_iff.mp last
  refine mem_filter.mpr ⟨mem_range.mpr (node_level l i pos hi).2,t,ht.choose,?_⟩
  rw [last]
  refine ⟨_,classify_key pos hi len key,mem_union_left _ ?_⟩
  have mem : (q',b) ∈ L.take t := List.mem_iff_getElem?.mpr
    ⟨s,by rwa [List.getElem?_take_of_lt earlier]⟩
  apply List.mem_toFinset.mpr
  refine List.mem_map.mpr ⟨(q',b),List.mem_filter.mpr ⟨mem,?_⟩,?_⟩
  · have c := classify_key pos hi (q := q') (size ▸ len) (hdr.trans key)
    simp [c]
  · rw [node_width]; exact ans

theorem hit_of_competing (pos : 0 < i) (hi : i < 2*l.count)
    (len : q.size = (if i < l.count then 64 else 256))
    (mem : (q ++ l.header i,a) ∈ L) (clash : l.Competing i L (q ++ l.header i) a) :
    Hit l L i := by
  obtain ⟨z,b,other,ne,size,hdr,ans⟩ := clash
  have sz : (q ++ l.header i).size = 69 ∨ (q ++ l.header i).size = 261 := by
    rw [ByteArray.size_append,len,show (l.header i).size = 5 by simp [Layer.header,ByteArray.size]]
    split <;> decide
  have key := (index_keys l i hi q).1
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp other
  rcases lt_trichotomy k j with lt|eq|gt
  · exact hit_of_earlier pos hi lt hk hj sz key size hdr ans
  · subst k
    exact (ne (Prod.mk.inj (Option.some.inj (hk.symm.trans hj))).1).elim
  · exact hit_of_earlier pos hi gt hj hk (by rw [size]; exact sz)
      (hdr.trans key) size.symm hdr.symm ans.symm

end
end Packed674.Binding

end ScopePackedRaggedHit
