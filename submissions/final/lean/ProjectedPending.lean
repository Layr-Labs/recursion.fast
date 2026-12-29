import ProjectedCoins
import ProjectedReplay
import QuadTaskProjectedFold
namespace Lvm6.ProjectedPending
open RecursionFast ProjectedTranscript ProjectedLedger ProjectedSampling ProjectedCoins
open LeanVM.Parameters LeanVM.Protocol.Verifier Finset
open ProjectedScalar (fraction)
open Quad Quad.Pending Quad.Tasks Quad.Tasks.Pay Quad.Tasks.Pay.Challenge
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 6000
def atKey (t:ProjectedLedger.Ticket) (m:ℕ) (hm:m≤2^62) (d:Digest):Fin m ↪ ByteArray where
  toFun i:=coinKey d (ProjectedParser.counterBase t + i.val)
  inj':=by
    have hu:ProjectedParser.counterBase t≤2^63:=by cases t <;> decide
    intro i j h
    exact Fin.ext (Nat.add_left_cancel (coin_inj (by omega) (by omega) h).2)
theorem count {m:ℕ} (A:Finset Digest) (B:Finset (Answers m))
    (h:mass (A ×ˢ B)≤allowance) :
    (∑ d:Digest,(if d∈A then B else ∅).card) * (2048 * 2^128) ≤
      1856 * 2^256 * Fintype.card (Answers m):=by
  have hs:(∑ d:Digest,(if d∈A then B else ∅).card)=A.card * B.card:=by
    simp only [apply_ite Finset.card,card_empty,← sum_filter,filter_mem_eq_inter,univ_inter,
      sum_const,smul_eq_mul]
  have hp:(0:ℝ≥0) < Fintype.card (Answers m):=by exact_mod_cast Fintype.card_pos
  rw [mass,card_product,Fintype.card_prod,fintype_card_digest,allowance,
    div_le_div_iff₀ (by push_cast; positivity) (by positivity)] at h
  push_cast at h
  rw [hs]
  rw [← mul_assoc (1856:ℝ≥0)] at h
  exact_mod_cast h
def bundle (t:ProjectedLedger.Ticket) (m:ℕ) (hm:m≤2^62) (A:Finset Digest)
    (B:Finset (Answers m)) (h:mass (A ×ˢ B)≤allowance):Group where
  n:=m
  keys:=atKey t m hm
  seeded d i:=by
    constructor
    · change (coinKey d _).size≤queryCap
      rw [coin_size]
      decide
    · refine ⟨[],enc64 (ProjectedParser.counterBase t+i.val) ++ [0x41],?_,
        by simp [digestOffsets]⟩
      change Lvm.FS.qb (coinKey d _)=_
      simp [coinKey,List.append_assoc]
  bad d:=if d∈A then B else ∅
  count:=count A B h
def stream (t:ProjectedLedger.Ticket) {m:ℕ} (hm:m≤2^62) (S:Finset (Fin m→E2))
    (h:fraction S≤raw t):Group :=
  bundle t m hm (gate t) (streamBad S) (by
    unfold allowance
    exact (le_add_of_nonneg_right (by positivity)).trans (expanded_charge t h))
def direct (t:ProjectedLedger.Ticket) (S:Finset E2) (h:fraction S≤raw t):Group :=
  bundle t 0 (by decide) (directBad t S) univ (by
    rw [mass_prod,show mass (univ:Finset (Answers 0))=1 from by simp [mass],mul_one]
    unfold allowance
    exact (le_add_of_nonneg_right (by positivity)).trans (direct_charge t h))
structure Plan where
  g:Group
  parent : ∀ d i,∃ c,g.keys d i=coinKey d c
def field (t:ProjectedLedger.Ticket) {m:ℕ} (hm:m≤2^62)
    (S:Finset (Fin m→E2)) (h:fraction S≤raw t):Plan :=
  ⟨stream t hm S h,fun _ i => ⟨ProjectedParser.counterBase t+i.val,rfl⟩⟩
def single (t:ProjectedLedger.Ticket) (S:Finset E2) (h:fraction S≤raw t):Plan :=
  ⟨direct t S h,fun _ i => Fin.elim0 i⟩
theorem lookup_mem {L:Log} {k:ByteArray} {a:Digest}
    (hc : ¬Bad L) (h:(k,a)∈L):lookup L k=some (k,a):=by
  have hn:(L.map Prod.fst).Nodup:=by by_contra h₁; exact hc (.inl h₁)
  unfold lookup
  cases he:L.find? (fun z => decide (z.1=k)) with
  | none => exact absurd (by simp:decide ((k,a).1=k)=true) (List.find?_eq_none.mp he _ h)
  | some x =>
    have hx:x.1=k:=by simpa using List.find?_some he
    exact congrArg some (List.inj_on_of_nodup_map hn (List.mem_of_find?_eq_some he) h hx)
namespace Plan
variable (p:Plan) (L:Log) (q:ByteArray) (d:Digest)
def issue:Extra.Bet :=
  if Bad (L ++ [(q,d)]) then Extra.Bet.none else p.g.test d
theorem fresh (hc : ¬Bad (L ++ [(q,d)])) (i:Fin p.g.n) :
    lookup (L ++ [(q,d)]) (p.g.keys d i)=none:=by
  apply List.find?_eq_none.mpr
  intro e he h
  obtain ⟨c,hc'⟩:=p.parent d i
  obtain ⟨a,ha,rfl⟩:=List.getElem_of_mem he
  have hb:L.length < (L ++ [(q,d)]).length:=by simp
  have he':(L ++ [(q,d)])[L.length].2=d:=by simp
  have ht:=coin_before hc ha hb (c:=c) (by rw [he',← hc']; exact of_decide_eq_true h)
  simp at ha
  omega
theorem initial :
    (p.issue L q d).value (L ++ [(q,d)]) ≤
      ((p.g.bad d).card:ℝ≥0) / Fintype.card (Answers p.g.n):=by
  by_cases hd:Bad (L ++ [(q,d)])
  · simp only [issue,ite_eq_left hd,Extra.Bet.none]
    exact zero_le
  have hf (t:Answers p.g.n):Joint.fill (p.g.keys d) (L ++ [(q,d)]) t=t:=by
    funext i
    simp [Joint.fill,p.fresh L q d hd]
  simp [issue,hd,Group.test,Group.mass,hf]
theorem charged :
    (∑ a:Digest,(p.issue L q a).value (L ++ [(q,a)]))≤allowance * Q:=by
  apply (sum_le_sum fun a _ => p.initial L q a).trans
  have h:(0:ℝ≥0) < Fintype.card (Answers p.g.n):=by exact_mod_cast Fintype.card_pos
  rw [← sum_div,div_le_iff₀ h,allowance,Q,div_mul_eq_mul_div,div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  exact_mod_cast p.g.count
theorem detected {P S:Log} {q:ByteArray} {d:Digest} {t:Answers p.g.n}
    (hc : ¬Bad (P ++ (q,d) :: S))
    (ht : ∀ i,(p.g.keys d i,t i)∈P ++ (q,d) :: S)
    (h:(p.issue P q d).value (P ++ (q,d) :: S) < 1):t∉p.g.bad d:=by
  intro he
  have hp : ¬Bad (P ++ [(q,d)]):=clean_prefix (tail:=S) (by simpa using hc)
  have ha (u:Answers p.g.n):Joint.fill (p.g.keys d) (P ++ (q,d) :: S) u=t:=by
    funext i
    simp [Joint.fill,lookup_mem hc (ht i)]
  simp [issue,hp,Group.test,Group.mass,ha,he] at h
end Plan
theorem field_safe {P R:Log} {pub:ProjectedParser.Public}
    {prev:Digest} {e:ProjectedParser.Event} {t:ProjectedLedger.Ticket}
    {m:ℕ} {S:Finset (Fin m→E2)} {h:fraction S≤raw t}
    {hm:m≤2^62}
    (hn:(ProjectedParser.layout t).2=m)
    (hc : ¬Bad (P ++ (coinKey e.seed e.nonce,e.draw)::R))
    (hb':((field t hm S h).issue P (coinKey e.seed e.nonce) e.draw).value
      (P ++ (coinKey e.seed e.nonce,e.draw)::R) < 1)
    (hv:ProjectedParser.Valid (P ++ (coinKey e.seed e.nonce,e.draw)::R) pub prev t e) :
    ∃ v:Answers m,e.extensions=List.ofFn v∧(fun i => expansion (v i))∉S:=by
  have he:e.extensions.length=m :=
    hv.expanded.length_eq.symm.trans ((ProjectedParser.keys_length ..).trans hn)
  let v:Answers m:=fun i => e.extensions[i.val]'(by rw [he]; exact i.isLt)
  refine ⟨v,?_,?_⟩
  · apply List.ext_getElem
    · simp [he]
    intro i hi hj
    simp [v]
  have ht : ∀ i,((field t hm S h).g.keys e.draw i,v i) ∈
      P ++ (coinKey e.seed e.nonce,e.draw)::R:=by
    intro i
    have hi:=hv.expanded.get (i:=i.val) (by rw [ProjectedParser.keys_length,hn]; exact i.isLt)
      (by rw [he]; exact i.isLt)
    change (coinKey e.draw (ProjectedParser.counterBase t+i.val),v i)∈_
    simpa only [List.get_eq_getElem,ProjectedParser.keys,List.getElem_map,List.getElem_range,v] using hi
  have hh:=(field t hm S h).detected (t:=v) hc ht hb'
  have hg:e.draw∈gate t:=mem_filter.mpr ⟨mem_univ _,hv.gate⟩
  change v∉(if e.draw∈gate t then streamBad S else ∅) at hh
  rw [ite_eq_left hg] at hh
  exact fun h' => hh (mem_filter.mpr ⟨mem_univ _,h'⟩)
theorem single_safe {P R:Log} {pub:ProjectedParser.Public}
    {prev:Digest} {e:ProjectedParser.Event} {t:ProjectedLedger.Ticket}
    {S:Finset E2} {h:fraction S≤raw t}
    (hc : ¬Bad (P ++ (coinKey e.seed e.nonce,e.draw)::R))
    (hb':((single t S h).issue P (coinKey e.seed e.nonce) e.draw).value
      (P ++ (coinKey e.seed e.nonce,e.draw)::R) < 1)
    (hv:ProjectedParser.Valid (P ++ (coinKey e.seed e.nonce,e.draw)::R) pub prev t e) :
    scalarValue e.draw∉S:=by
  have hh:=(single t S h).detected (t:=fun i => Fin.elim0 i) hc
    (fun i => Fin.elim0 i) hb'
  have hg:e.draw∉directBad t S:=by
    intro hg
    change (fun i:Fin 0 => (Fin.elim0 i:Digest)) ∉
      (if e.draw∈directBad t S then (univ:Finset (Answers 0)) else ∅) at hh
    rw [ite_eq_left hg] at hh
    exact hh (mem_univ _)
  exact fun h' => hg (mem_filter.mpr ⟨mem_univ _,hv.gate,h'⟩)
end
end Lvm6.ProjectedPending
