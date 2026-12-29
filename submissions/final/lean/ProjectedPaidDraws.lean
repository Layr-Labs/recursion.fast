import ProjectedScheduleProof
import ProjectedSwitchSpend
namespace Lvm6.ProjectedScheduleProof
open RecursionFast ProjectedTranscript ProjectedLedger ProjectedParser
open LeanVM.Parameters ProjectedPending ProjectedCoins
open Quad.Tasks.Pay
open Lvm (FE2)
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6400
attribute [local irreducible] Fintype.card Finset.univ
def payField (t:Ticket) {m:ℕ} (A:Tape m→Prop):Move :=
  if h:admits t A∧m≤2^62 then .math (field t h.2 h.1.choose h.1.choose_spec.1)
  else .skip
def payDirect (t:Ticket) (A:E2→Prop):Move :=
  if h:admits t A then .math (single t h.choose h.choose_spec.1)
  else .skip
def limb (e:ProjectedParser.Event) (m:ℕ):Tape m :=
  fun i => expansion (e.extensions.getD i.val default)
def assigned (f:Decide) (L:Log) (t:Ticket) (e:ProjectedParser.Event) (a:Move):Prop :=
  ∀ P T,L=P ++ (coinKey e.seed e.nonce,e.draw)::T →
    ProjectedSwitch.Selected f P L t e.prev e.payload a
variable {m:ℕ} {t:Ticket} {L:Log} {plan:Decide} {pub:Public}
  {d:Digest} {e:ProjectedParser.Event}
def acceptable (f:Decide) (L:Log):Prop :=
  ¬Bad L∧Extra.bank (post (strategy f)) L < 1
theorem selected_bet (hc:acceptable plan L) (hv:Valid L pub d t e)
    (hp:e.payload.length < 2^64) {a:Move} (ha:assigned plan L t e a) :
    ∃ P T,L=P ++ (coinKey e.seed e.nonce,e.draw)::T ∧
      (chosen P (coinKey e.seed e.nonce) e.draw a).value L < 1:=by
  obtain ⟨P,T,he⟩:=List.mem_iff_append.mp hv.nonce
  subst L
  obtain ⟨v,hv₁,hv₂⟩:=picked hc.1 hc.2 hv hp
  have hx:=ha P T rfl v hv₁
  rw [hv.parent] at hx
  exact ⟨P,T,rfl,hx ▸ hv₂⟩
theorem paidField {A:Tape m→Prop}
    (hc:acceptable plan L) (hv:Valid L pub d t e) (hp:e.payload.length < 2^64)
    (hn:(layout t).2=m) (ha:assigned plan L t e (payField t A))
    (h:admits t A):A (limb e m):=by
  have hm:m≤2^62:=by rw [←hn]; cases t <;> decide
  obtain ⟨P,T,hL,hb⟩:=selected_bet hc hv hp ha
  subst L
  rw [payField,dite_eq_left (And.intro h hm)] at hb
  obtain ⟨v,hv₁,hs⟩:=field_safe (hm:=hm) (S:=h.choose) (h:=h.choose_spec.1) hn hc.1 hb hv
  have he:limb e m=fun i => expansion (v i):=by
    funext i
    simp [limb,hv₁,List.getD_eq_getElem?_getD]
  rw [he]
  exact h.choose_spec.2 _ hs
theorem paidDirect {A:E2→Prop}
    (hc:acceptable plan L) (hv:Valid L pub d t e) (hp:e.payload.length < 2^64)
    (ha:assigned plan L t e (payDirect t A)) (h:admits t A):A (scalarValue e.draw):=by
  obtain ⟨P,T,hL,hb⟩:=selected_bet hc hv hp ha
  subst L
  rw [payDirect,dite_eq_left h] at hb
  exact h.choose_spec.2 _ (single_safe (S:=h.choose) (h:=h.choose_spec.1) hc.1 hb hv)
theorem limb_eq (e:ProjectedParser.Event) (m:ℕ) :
    ProjectedRun.decode (ProjectedRun.store (fun i:Fin m =>
      ProjectedRun.expand (e.extensions.getD i.val default)))=limb e m:=by
  rw [ProjectedRun.store_id]
  exact funext (fun i => ProjectedRun.expand_eq _)
theorem short_event (t:Ticket) (hp:e.payload.length=payloadBytes 0 0 t) :
    e.payload.length < 2^64:=by rw [hp]; cases t <;> decide
end
end Lvm6.ProjectedScheduleProof
