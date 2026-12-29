import ProjectedSwitchCheck
import ProjectedScheduleProof
import ProjectedSwitchLogged

-- ProjectedSwitchAttested.lean
section
namespace Lvm6.ProjectedSwitch
open LeanVM.Parameters Finset RecursionFast
open ProjectedLedger ProjectedParser ProjectedMatrix ProjectedMatrix.Puncture
open ProjectedTranscript ProjectedShort ProjectedPending
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
def bid (S:Finset Row) (R:Outer) (Ω:Finset Site) (f:Site→E2) (root:Digest):Bid where
  stage := .outer
  root:=root
  support:=((if S.card≤1 then protectedSet S R Ω f else ∅):Finset Site)
  small:=by
    change ((if S.card≤1 then protectedSet S R Ω f else ∅):Finset Site).card <
      Stage.outer.threshold
    by_cases h:S.card≤1
    · rw [ite_eq_left h]
      exact protected_size h R Ω f
    · rw [ite_eq_right h,card_empty]; decide
open Quad.Tasks.Pay
variable {L P T:Log} {root prev:Digest} {pub:Public} {rd:CompactB.Reader} {o:Opened}
theorem not_attested {b:Bid} {plan:Decide}
    (cut:L=P ++ (coinKey o.challenge.seed o.challenge.nonce,o.challenge.draw)::T)
    (hs : ¬Bad L) (hl:L.length≤logCap) (hc:potential P < 1)
    (hb:Quad.Tasks.Pay.Extra.bank (post (strategy plan)) L < 1)
    (ho:OpenLog L pub b.stage b.root prev rd o)
    (ha : ∀ v:Past P,ProjectedSetup.agrees (earlierKeys P) L v →
      plan P v (queryTicket b.stage) prev o.challenge.payload = .sample b) :
    ¬Attested P ((coinKey o.challenge.seed o.challenge.nonce,o.challenge.draw)::T)
      b.stage b.root o.challenge.draw b.support:=by
  subst L
  have hp:o.challenge.payload.length < 2^64:=by
    rw [ho.data,byteBlock,List.length_ofFn]
    cases b.stage <;> decide
  obtain ⟨v,hv,he⟩:=picked hs hb ho.first hp
  rw [ha v hv] at he
  exact fun h => b.detect P _ _ (select_nonce _ ho.first.small) hl hc he h
variable {tail:Log} {v:ProjectedSwitch.Tape} {S:Finset Row}
    {R:Outer} {Ω:Finset Site} {f:Site→E2} {x:Row} {read:OpenRow→E2}
private theorem paid_member {I α:Type} {X:Finset I} {f g:I→α} {j:I}
    (h:j∈X) (he:g j=f j):j∈scalarAgree X f g:=mem_filter.mpr ⟨h,he⟩
theorem support_paid
    (hs:S.card≤1) (hx:x∈S)
    (hn : ¬Attested P tail .outer root o.challenge.draw (bid S R Ω f root).support)
    (hc : ¬Bad (P ++ tail)) (hw : ¬Wide (P ++ tail)) (hr:BoundRoot P root)
    (ho:OpenLog (P ++ tail) pub .outer root prev rd o)
    (hm:Authenticated (P ++ tail) .outer root (List.ofFn v) o.rows)
    (hf:canonical P root Ω f read)
    {y:Fin (querySet v).card→E2} (ha:authentic v o.rows read y)
    (hy : ∀ k,ProjectedPack.linear R x (uniq v k)=y k) :
    211979≤(support R Ω f x).card:=by
  by_contra! hsmall
  apply hn
  refine ⟨hc,hw,hr,pub,prev,rd,o,ho,rfl,?_⟩
  intro row hrow j hidx d hd
  obtain ⟨k,hk,he⟩:=ha row hrow
  have hj:j=uniq v k:=Fin.ext (hidx.trans hk.symm)
  obtain ⟨hjΩ,hh⟩:=hf j row hidx (hm.paths row hrow).1.body d hd
  change j∈if S.card≤1 then protectedSet S R Ω f else ∅
  rw [ite_eq_left hs]
  apply protected_mem hx hsmall
  exact paid_member hjΩ ((congrArg (ProjectedPack.linear R x) hj).trans
    ((hy k).trans (he.trans hh)))
namespace Last
open LeanVM.Protocol.Compile (Ev)
open ProjectedTerminal (Reading)
def bid (s:Samples) (h₀:List Ev) (r:Middle) (Ω:Finset Index)
    (f:Index→E2) (root:Digest):Bid where
  stage := .middle
  root:=root
  support:=protectedSet s h₀ r Ω f
  small:=protected_size s h₀ r Ω f
variable {s:Samples} {h₀:List Ev} {r:Middle} {U:Reading}
theorem support_paid {v:Last.Tape} {Ω:Finset Index} {f:Index→E2}
    (hu:U∈readings s h₀)
    (hn : ¬Attested P tail .middle root o.challenge.draw (bid s h₀ r Ω f root).support)
    (hc : ¬Bad (P ++ tail)) (hw : ¬Wide (P ++ tail)) (hr:BoundRoot P root)
    (ho:OpenLog (P ++ tail) pub .middle root prev rd o)
    (hm:Authenticated (P ++ tail) .middle root (List.ofFn v) o.rows)
    (hf:canonical P root Ω f read)
    (hy : ∀ k,linear r (message U) (uniq v k)=answers read hm k) :
    12909≤(support r Ω f U).card:=by
  by_contra! hsmall
  apply hn
  refine ⟨hc,hw,hr,pub,prev,rd,o,ho,rfl,?_⟩
  intro row hrow j hidx d hd
  obtain ⟨k,hk,he⟩:=Query.all_rows hm row hrow
  have hj:j=uniq v k:=Fin.ext (hidx.trans hk.symm)
  obtain ⟨hjΩ,hh⟩:=hf j row hidx (hm.paths row hrow).1.body d hd
  change j∈protectedSet s h₀ r Ω f
  refine mem_biUnion.mpr ⟨U,hu,?_⟩
  rw [ite_eq_left hsmall]
  exact mem_filter.mpr ⟨hjΩ,(congrArg (linear r (message U)) hj).trans
    ((hy k).trans ((congrArg read he).trans hh))⟩
end Last
end
end Lvm6.ProjectedSwitch
end

-- ProjectedSwitchBills.lean
section
namespace Lvm6.ProjectedSwitch
open LeanVM.Parameters Finset RecursionFast
open ProjectedLedger ProjectedParser ProjectedMatrix ProjectedMatrix.Puncture
open ProjectedTranscript ProjectedShort ProjectedPending
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
open ProjectedScalar (stepWeight stepTarget)
open ProjectedCoins (scalarValue)
variable {P tail:Log} {root prev:Digest} {pub:Public} {rd:CompactB.Reader}
  {o:Opened} {read:OpenRow→E2} {r:Middle}
theorem acrossPaid {T:FinalPair} {S:Start} {x β:E2} {D:Decoder}
    {R:Outer} {D₀:ProjectedPack.decoder} {Ω:Finset Site} {fold:Rows16→Rows2}
    {p:ProjectedScalar.SoundFold.Draws E2 16 5} {b:Fin 5→Fin 2→E2} {g:Fin 2→E2}
    {v:Tape} {u:Points} {a:E2 × E2} {Y:Partial}
    (hd:Function.LeftInverse D (linear r))
    (hfour:ProjectedScheduleProof.exit .outer (ProjectedPack.linear R) D₀ bits.symm Ω S
      T fold p b g x β)
    (hu:u∉collide (candidates r Y))
    (hn : ¬Attested P tail .outer root o.challenge.draw
      (bid (pinned (candidates r Y) u a) R Ω (folded T x) root).support)
    (hc : ¬Bad (P ++ tail)) (hw : ¬Wide (P ++ tail)) (hr:BoundRoot P root)
    (ho:OpenLog (P ++ tail) pub .outer root prev rd o)
    (hm:Authenticated (P ++ tail) .outer root (List.ofFn v) o.rows)
    (hf:canonical P root Ω (folded T x) read)
    {y:Fin (querySet v).card→E2} (ha:authentic v o.rows read y)
    (hz:scalarValue o.carry.draw∉carryBad r Y R (inherited T p x β)
      (stepTarget T.σ b g x β) (uniq v) y u a)
    {W:Word} (hv:valid (code r) (sites Y) 12905 D
      (carried Y R (inherited T p x β)
        (stepTarget T.σ b g x β) (uniq v) y u a (scalarValue o.carry.draw)) W) :
    let m:=flatten D W
    encoded r (reshape m)=W∧m∈pinned (candidates r Y) u a ∧
    211979≤(support R Ω (folded T x) m).card ∧
    ∃ U,valid (ProjectedPack.code R) Ω 211977 D₀ S U ∧
      agree Ω S.Y U ⊆ support R Ω (folded T x) m ∧
      (support R Ω (folded T x) m \ agree Ω S.Y U).card≤2 ∧
      m=D₀ (fold U 0) + x • D₀ (fold U 1):=by
  obtain ⟨he,hx,hσ,hy⟩:=(recover hd hz W).mp hv
  have hs:=support_paid (pin_unique hu a) hx hn hc hw hr ho hm hf ha hy
  unfold inherited at hσ
  rw [score_dot] at hσ
  have h₁:=hs
  rw [support_child] at h₁
  have hfix:=hfour _ h₁ hσ
  unfold repaired at hfix
  change ∃ U,valid (ProjectedPack.code R) Ω 211977 D₀ S U ∧
    agree Ω S.Y U ⊆ ProjectedScalar.Gain.child
      (terminalRow (ProjectedPack.linear R) bits.symm Ω T) x (tab (flatten D W)) ∧
    (ProjectedScalar.Gain.child (terminalRow (ProjectedPack.linear R) bits.symm Ω T)
      x (tab (flatten D W)) \ agree Ω S.Y U).card≤2 ∧
    tab (flatten D W) ∘ bits.symm=D₀ (fold U 0) + x • D₀ (fold U 1) at hfix
  rw [restore,← support_child] at hfix
  exact ⟨he,hx,hs,hfix⟩
namespace Last
open LeanVM.Protocol.Compile (Ev)
theorem acrossPaid {Q:Folds} {S:Start} {x β:E2} {D:Decoder}
    {Ω:Finset Index} {fold:Word→Group E2 2 (2^21)}
    {p:ProjectedScalar.SoundFold.Draws E2 12 5} {a:Fin 5→Fin 2→E2} {g:Fin 2→E2}
    {v:Tape} {s:Samples} {h₀ h:List Ev} {Nl:ℕ}
    (hfour:ProjectedScheduleProof.exit .middle (linear r) D bits.symm Ω S Q fold p a g x β)
    (hn : ¬Attested P tail .middle root o.challenge.draw (bid s h₀ r Ω (folded Q x) root).support)
    (hc : ¬Bad (P ++ tail)) (hw : ¬Wide (P ++ tail)) (hr:BoundRoot P root)
    (ho:OpenLog (P ++ tail) pub .middle root prev rd o)
    (hm:Authenticated (P ++ tail) .middle root (List.ofFn v) o.rows)
    (hf:canonical P root Ω (folded Q x) read)
    (hread:result s h₀ r
      (stepWeight p (weightRow bits.symm Q 0) (weightRow bits.symm Q 1) x β)
      (stepTarget Q.σ a g x β) (uniq v) (answers read hm) Nl h) :
    ∃ U∈readings s h₀,machine s h Nl U∧12909≤(support r Ω (folded Q x) U).card ∧
    ∃ W,valid (code r) Ω 12905 D S W∧agree Ω S.Y W ⊆ support r Ω (folded Q x) U ∧
      (support r Ω (folded Q x) U \ agree Ω S.Y W).card≤4 ∧
      message U=D (fold W 0) + x • D (fold W 1):=by
  obtain ⟨U,hu,hσ,hy⟩:=decode_result hread
  have hs:=support_paid hu hn hc hw hr ho hm hf hy
  have h₁:=hs
  rw [support_child] at h₁
  have hfix:=hfour _ h₁ hσ
  unfold repaired at hfix
  change ∃ W,valid (code r) Ω 12905 D S W∧agree Ω S.Y W ⊆
    ProjectedScalar.Gain.child (terminalRow (linear r) bits.symm Ω Q) x (tab (message U)) ∧
    (ProjectedScalar.Gain.child (terminalRow (linear r) bits.symm Ω Q)
      x (tab (message U)) \ agree Ω S.Y W).card≤4 ∧
    tab (message U) ∘ bits.symm=D (fold W 0) + x • D (fold W 1) at hfix
  rw [restore,← support_child] at hfix
  exact ⟨U,hu,machine_of_result hread hu,hs,hfix⟩
end Last
end
end Lvm6.ProjectedSwitch
end

-- ProjectedSwitchSpend.lean
section
namespace Lvm6.ProjectedSwitch
open LeanVM.Parameters Finset RecursionFast
open ProjectedLedger ProjectedParser ProjectedMatrix ProjectedMatrix.Puncture
open ProjectedTranscript ProjectedShort ProjectedPending
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
open Quad.Tasks.Pay
open ProjectedScalar (fraction)
open ProjectedCoins (scalarValue)
open LeanVM.Protocol.Compile (Ev)
open ProjectedTerminalWire (wireBad wire_charge)
variable {P T L:Log} {pub:Public} {prev:Digest} {e:ProjectedParser.Event}
  {plan:Decide} {t:Ticket} {rng:Finset E2}
  {front:Lvm.FS.Bytes} {q:Parsed} {r:Middle} {Y:Partial} {R:Outer}
def Selected (plan:Decide) (P L:Log) (t:Ticket) (prev:Digest)
    (payload:Lvm.FS.Bytes) (move:Move) :=
  ∀ v:Past P,ProjectedSetup.agrees (earlierKeys P) L v →
      plan P v t prev payload=move
theorem safe_moved {p:ProjectedPending.Plan}
    (cut:L=P ++ (coinKey e.seed e.nonce,e.draw)::T)
    (hs : ¬Bad L) (hb:Extra.bank (post (strategy plan)) L < 1)
    (ho:ProjectedParser.Valid L pub prev t e)
    (hp:e.payload.length < 2^64)
    (ha:Selected plan P L t prev e.payload (.math p)) :
    (p.issue P (coinKey e.seed e.nonce) e.draw).value L < 1:=by
  subst L
  obtain ⟨v,hv,he⟩:=picked hs hb ho hp
  rw [ha v hv] at he
  exact he
def bindMove (hr:Valid r) (Y:Partial):Move :=
  .math (ProjectedPending.field .binding (by decide) (badPoints (candidates r Y))
    (binding_fraction hr Y))
theorem binding_paid (hr:Valid r)
    (cut:L=P ++ (coinKey q.switch.seed q.switch.nonce,q.switch.draw)::T)
    (hs : ¬Bad L) (hb:Extra.bank (post (strategy plan)) L < 1)
    (h:CoreLog L pub prev front q)
    (ha:Selected plan P L .binding q.switch.prev q.switch.payload (bindMove hr Y)) :
    ProjectedRun.probePoints q∉collide (candidates r Y):=by
  subst L
  have hp:=h.middleRoot.trans_lt (by decide:32 < 2^64)
  have he:=safe_moved (T:=T) (P:=P) rfl hs hb h.bind hp ha
  obtain ⟨v,hv,hpoint⟩:=field_safe (t:=.binding) (hm:=(by decide:32≤2^62))
    (S:=badPoints (candidates r Y)) (h:=binding_fraction hr Y) rfl hs he h.bind
  rw [ProjectedRun.probePoints_eq hv]
  exact points_out hpoint
variable {v:Tape} {w:Row} {σ:E2} {u:Points} {a:E2 × E2}
  {y:Fin (querySet v).card→E2}
def carryMove (hr:Valid r) (Y:Partial) (R:Outer) (w:Row)
    (σ:E2) (v:Tape) (y:Fin (querySet v).card→E2) (u:Points) (a:E2 × E2):Move :=
  .math (ProjectedPending.single .outerCarry (carryBad r Y R w σ (uniq v) y u a)
    (carry_fraction hr Y R w σ (uniq_bound v) (uniq v) y u a))
theorem carry_paid (hr:Valid r)
    (cut:L=P ++ (coinKey e.seed e.nonce,e.draw)::T)
    (hs : ¬Bad L) (hb:Extra.bank (post (strategy plan)) L < 1)
    (ho:ProjectedParser.Valid L pub prev .outerCarry e)
    (hp:e.payload.length < 2^64)
    (ha:Selected plan P L .outerCarry prev e.payload (carryMove hr Y R w σ v y u a)) :
    scalarValue e.draw∉carryBad r Y R w σ (uniq v) y u a:=by
  subst L
  have he:=safe_moved (T:=T) (P:=P) rfl hs hb ho hp ha
  exact single_safe (t:=.outerCarry) (h:=carry_fraction hr Y R w σ (uniq_bound v) (uniq v) y u a)
    hs he ho
namespace Last
open ProjectedSampling (mass)
open Quad.Pending (allowance)
open ProjectedSampling (mass_prod)
def digest (S:Finset Digest) (h:mass S≤allowance):ProjectedPending.Plan :=
  ⟨bundle .middleCarry 0 (by decide) S univ (by
    rw [mass_prod,show mass (univ:Finset (Fin 0→Digest))=1 from by simp [mass],mul_one]
    exact h),fun _ i => Fin.elim0 i⟩
def carryMove (s:Samples) (h₀:List Ev) (r:Middle) (w:Test) (σ:E2)
    (t:Tape) (y:Fin (querySet t).card→E2):Move :=
  .math (digest (wireBad s h₀ (rows r w (uniq t)) (ys σ y) (querySet t).card)
    (le_trans (le_add_of_nonneg_right (by positivity)) (carry_charge s h₀ r w σ t y)))
theorem carry_paid {s:Samples} {h₀:List Ev} {w:Test}
    {t:Tape} {y:Fin (querySet t).card→E2}
    (cut:L=P ++ (coinKey e.seed e.nonce,e.draw)::T)
    (hs : ¬Bad L) (hb:Extra.bank (post (strategy plan)) L < 1)
    (ho:ProjectedParser.Valid L pub prev .middleCarry e)
    (hp:e.payload.length < 2^64)
    (ha:Selected plan P L .middleCarry prev e.payload (carryMove s h₀ r w σ t y)) :
    e.draw∉wireBad s h₀ (rows r w (uniq t)) (ys σ y) (querySet t).card:=by
  subst L
  let B:=wireBad s h₀ (rows r w (uniq t)) (ys σ y) (querySet t).card
  have hB:mass B≤allowance :=
    le_trans (le_add_of_nonneg_right (by positivity)) (carry_charge s h₀ r w σ t y)
  have he:=safe_moved (p:=digest B hB) (T:=T) (P:=P) rfl hs hb ho hp ha
  have hh:=(digest B hB).detected (t:=fun i => Fin.elim0 i) hs (fun i => Fin.elim0 i) he
  change (fun i:Fin 0 => (Fin.elim0 i:Digest)) ∉
    (if e.draw∈B then (univ:Finset (Fin 0→Digest)) else ∅) at hh
  intro hm
  rw [ite_eq_left (show e.draw∈B from hm)] at hh
  exact hh (mem_univ _)
end Last
end
end Lvm6.ProjectedSwitch
end
