import ProjectedSwitchRestricted

-- ProjectedSwitchEffective.lean
section
namespace Lvm6.ProjectedSwitch
open LeanVM.Parameters Finset RecursionFast
open ProjectedLedger ProjectedParser ProjectedMatrix ProjectedMatrix.Puncture
open ProjectedTranscript ProjectedShort
open ProjectedPending hiding Ev
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
variable {P:Log} {root prev:Digest} {pub:Public} {rd:CompactB.Reader} {o:Opened}
variable {tail:Log} {v:ProjectedSwitch.Tape} {S:Finset Row}
    {R:Outer} {Ω:Finset Site} {f:Site→E2} {x:Row} {read:OpenRow→E2}
private theorem observed_member {I α:Type} {X:Finset I} {f g:I→α} {j:I}
    (h:j∈X) (he:g j=f j):j∈scalarAgree X f g:=mem_filter.mpr ⟨h,he⟩
theorem observed_paid
    (hs:S.card≤1) (hx:x∈S)
    (hn : ¬Attested P tail .outer root o.challenge.draw (bid S R (Ω∩loggedSites .outer (upTo P root)) f root).support)
    (hc : ¬Bad (P ++ tail)) (hw : ¬Wide (P ++ tail)) (hr:BoundRoot P root)
    {ω:ProjectedSetup.Both} (hω:ProjectedSetup.Ready ω (P ++ tail))
    (ho:OpenLog (P ++ tail) pub .outer root prev rd o)
    (hm:Authenticated (P ++ tail) .outer root (List.ofFn v) o.rows)
    (hf:canonical P root Ω f read)
    {y:Fin (querySet v).card→E2} (ha:authentic v o.rows read y)
    (hy : ∀ k,ProjectedPack.linear R x (uniq v k)=y k) :
    211979≤(support R (Ω∩loggedSites .outer (upTo P root)) f x).card:=by
  by_contra! hsmall
  apply hn
  refine ⟨hc,hw,hr,pub,prev,rd,o,ho,rfl,?_⟩
  intro row hrow j hidx d hd
  obtain ⟨k,hk,he⟩:=ha row hrow
  have hj:j=uniq v k:=Fin.ext (hidx.trans hk.symm)
  obtain ⟨hjΩ,hh⟩:=hf j row hidx (hm.paths row hrow).1.body d hd
  change j∈if S.card≤1 then protectedSet S R (Ω∩loggedSites .outer (upTo P root)) f else ∅
  rw [ite_eq_left hs]
  apply protected_mem hx hsmall
  exact observed_member (mem_inter.mpr ⟨hjΩ,before_root hc hω (hm.paths row hrow).1 hd j hidx⟩) ((congrArg (ProjectedPack.linear R x) hj).trans
    ((hy k).trans (he.trans hh)))
namespace Last
open LeanVM.Protocol.Compile (Ev)
open ProjectedTerminal (Reading)
variable {s:Samples} {h₀:List Ev} {r:Middle} {U:Reading}
theorem observed_paid {v:Last.Tape} {Ω:Finset Index} {f:Index→E2}
    (hu:U∈readings s h₀)
    (hn : ¬Attested P tail .middle root o.challenge.draw (bid s h₀ r (Ω∩loggedSites .middle (upTo P root)) f root).support)
    (hc : ¬Bad (P ++ tail)) (hw : ¬Wide (P ++ tail)) (hr:BoundRoot P root)
    {ω:ProjectedSetup.Both} (hω:ProjectedSetup.Ready ω (P ++ tail))
    (ho:OpenLog (P ++ tail) pub .middle root prev rd o)
    (hm:Authenticated (P ++ tail) .middle root (List.ofFn v) o.rows)
    (hf:canonical P root Ω f read)
    (hy : ∀ k,linear r (message U) (uniq v k)=answers read hm k) :
    12909≤(support r (Ω∩loggedSites .middle (upTo P root)) f U).card:=by
  by_contra! hsmall
  apply hn
  refine ⟨hc,hw,hr,pub,prev,rd,o,ho,rfl,?_⟩
  intro row hrow j hidx d hd
  obtain ⟨k,hk,he⟩:=Query.all_rows hm row hrow
  have hj:j=uniq v k:=Fin.ext (hidx.trans hk.symm)
  obtain ⟨hjΩ,hh⟩:=hf j row hidx (hm.paths row hrow).1.body d hd
  change j∈protectedSet s h₀ r (Ω∩loggedSites .middle (upTo P root)) f
  refine mem_biUnion.mpr ⟨U,hu,?_⟩
  rw [ite_eq_left hsmall]
  exact mem_filter.mpr ⟨mem_inter.mpr ⟨hjΩ,before_root hc hω (hm.paths row hrow).1 hd j hidx⟩,(congrArg (linear r (message U)) hj).trans
    ((hy k).trans ((congrArg read he).trans hh))⟩
end Last
end
end Lvm6.ProjectedSwitch
end

-- ProjectedSwitchEligible.lean
section
namespace Lvm6.ProjectedSwitch
open LeanVM.Parameters Finset RecursionFast
open ProjectedLedger ProjectedParser ProjectedMatrix ProjectedMatrix.Puncture
open ProjectedTranscript ProjectedShort ProjectedPending
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
variable {n b k A d:ℕ} {I Ω:Finset (Fin n)} {f g:Fin n→E2}
  {C:Code E2 (Fin n)} {D:(Fin n→E2) →ₗ[E2] (Fin k→E2)}
  {S:State E2 b k n} {U:Group E2 b n}
theorem all_card (hs:d≤(scalarAgree (Ω∩I) f g).card) :
    d≤(scalarAgree Ω f g).card:=by
  apply hs.trans (card_le_card ?_)
  intro j hj
  simp only [scalarAgree,mem_filter,mem_inter] at hj ⊢
  exact ⟨hj.1.1,hj.2⟩
theorem valid_mask (hv:valid C Ω A D S U)
    (hsub:agree Ω S.Y U ⊆ scalarAgree Ω f g)
    (hl:(scalarAgree Ω f g \ agree Ω S.Y U).card≤d)
    (hs:A + d≤(scalarAgree (Ω∩I) f g).card) :
    valid C (Ω∩I) A D S U ∧
      agree (Ω∩I) S.Y U ⊆ scalarAgree (Ω∩I) f g ∧
      (scalarAgree (Ω∩I) f g \ agree (Ω∩I) S.Y U).card≤d:=by
  have hc:scalarAgree (Ω∩I) f g=scalarAgree Ω f g∩I:=by
    ext j; simp only [scalarAgree,mem_filter,mem_inter]; tauto
  have ha:agree (Ω∩I) S.Y U=agree Ω S.Y U∩I:=by
    ext j; simp only [coord,mem_inter]; tauto
  rw [hc] at hs
  rw [hc,ha]
  have hb:scalarAgree Ω f g∩I ⊆ (agree Ω S.Y U∩I)∪(scalarAgree Ω f g \ agree Ω S.Y U):=by
    intro j
    simp only [mem_sdiff,mem_union,mem_inter]; tauto
  have ht:=(card_le_card hb).trans (card_union_le _ _)
  refine ⟨⟨hv.1,?_,hv.2.2⟩,?_,?_⟩
  · rw [ha]; omega
  · intro j hj
    exact mem_inter.mpr ⟨hsub (mem_inter.mp hj).1,(mem_inter.mp hj).2⟩
  · apply le_trans (card_le_card ?_) hl
    intro j
    simp only [mem_sdiff,mem_inter]; tauto
end
end Lvm6.ProjectedSwitch
end

-- ProjectedSwitchRepaired.lean
section
namespace Lvm6.ProjectedSwitch
open LeanVM.Parameters Finset RecursionFast
open ProjectedLedger ProjectedParser ProjectedMatrix ProjectedMatrix.Puncture
open ProjectedTranscript ProjectedShort
open ProjectedPending hiding Ev
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
open ProjectedScalar (stepWeight stepTarget)
open ProjectedCoins (scalarValue)
variable {P tail:Log} {root prev:Digest} {pub:Public} {rd:CompactB.Reader}
  {o:Opened} {read:OpenRow→E2} {r:Middle}
theorem acrossObserved {T:FinalPair} {S:Start} {x β:E2} {D:Decoder}
    {R:Outer} {D₀:ProjectedPack.decoder} {Ω:Finset Site} {fold:Rows16→Rows2}
    {p:ProjectedScalar.SoundFold.Draws E2 16 5} {b:Fin 5→Fin 2→E2} {g:Fin 2→E2}
    {v:Tape} {u:Points} {a:E2 × E2} {Y:Partial}
    (hd:Function.LeftInverse D (linear r))
    (hfour:ProjectedScheduleProof.exit .outer (ProjectedPack.linear R) D₀ bits.symm Ω S
      T fold p b g x β)
    (hu:u∉collide (candidates r Y))
    (hn : ¬Attested P tail .outer root o.challenge.draw
      (bid (pinned (candidates r Y) u a) R (Ω∩loggedSites .outer (upTo P root)) (folded T x) root).support)
    (hc : ¬Bad (P ++ tail)) (hw : ¬Wide (P ++ tail)) (hr:BoundRoot P root)
    {ω:ProjectedSetup.Both} (hω:ProjectedSetup.Ready ω (P ++ tail))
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
      (211979≤(support R (Ω∩loggedSites .outer (upTo (P ++ tail) root)) (folded T x) m).card) ∧
      valid (ProjectedPack.code R) (Ω∩loggedSites .outer (upTo (P ++ tail) root)) 211977 D₀ S U ∧
      agree (Ω∩loggedSites .outer (upTo (P ++ tail) root)) S.Y U ⊆ support R (Ω∩loggedSites .outer (upTo (P ++ tail) root)) (folded T x) m ∧
      (support R (Ω∩loggedSites .outer (upTo (P ++ tail) root)) (folded T x) m \ agree (Ω∩loggedSites .outer (upTo (P ++ tail) root)) S.Y U).card≤2 ∧
      m=D₀ (fold U 0) + x • D₀ (fold U 1):=by
  obtain ⟨he,hx,hσ,hy⟩:=(recover hd hz W).mp hv
  have hres:=observed_paid (pin_unique hu a) hx hn hc hw hr hω ho hm hf ha hy
  rw [← upTo_eq hc (present_of_auth hc hr hm)] at hres
  have hs:211979≤(support R Ω (folded T x) (flatten D W)).card:=all_card hres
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
  obtain ⟨U,hv',hu',hl',hm'⟩:=hfix
  obtain ⟨h₁,h₂,h₃⟩:=valid_mask hv' hu' hl' (I:=loggedSites .outer (upTo (P ++ tail) root)) hres
  exact ⟨he,hx,hs,U,hv',hu',hl',hres,h₁,h₂,h₃,hm'⟩
namespace Last
open LeanVM.Protocol.Compile (Ev)
theorem acrossObserved {Q:Folds} {S:Start} {x β:E2} {D:Decoder}
    {Ω:Finset Index} {fold:Word→Group E2 2 (2^21)}
    {p:ProjectedScalar.SoundFold.Draws E2 12 5} {a:Fin 5→Fin 2→E2} {g:Fin 2→E2}
    {v:Tape} {s:Samples} {h₀ h:List Ev} {Nl:ℕ}
    (hfour:ProjectedScheduleProof.exit .middle (linear r) D bits.symm Ω S Q fold p a g x β)
    (hn : ¬Attested P tail .middle root o.challenge.draw (bid s h₀ r (Ω∩loggedSites .middle (upTo P root)) (folded Q x) root).support)
    (hc : ¬Bad (P ++ tail)) (hw : ¬Wide (P ++ tail)) (hr:BoundRoot P root)
    {ω:ProjectedSetup.Both} (hω:ProjectedSetup.Ready ω (P ++ tail))
    (ho:OpenLog (P ++ tail) pub .middle root prev rd o)
    (hm:Authenticated (P ++ tail) .middle root (List.ofFn v) o.rows)
    (hf:canonical P root Ω (folded Q x) read)
    (hread:result s h₀ r
      (stepWeight p (weightRow bits.symm Q 0) (weightRow bits.symm Q 1) x β)
      (stepTarget Q.σ a g x β) (uniq v) (answers read hm) Nl h) :
    ∃ U∈readings s h₀,machine s h Nl U∧12909≤(support r Ω (folded Q x) U).card ∧
    ∃ W,valid (code r) Ω 12905 D S W∧agree Ω S.Y W ⊆ support r Ω (folded Q x) U ∧
      (support r Ω (folded Q x) U \ agree Ω S.Y W).card≤4 ∧
      (12909≤(support r (Ω∩loggedSites .middle (upTo (P ++ tail) root)) (folded Q x) U).card) ∧
      valid (code r) (Ω∩loggedSites .middle (upTo (P ++ tail) root)) 12905 D S W ∧
      agree (Ω∩loggedSites .middle (upTo (P ++ tail) root)) S.Y W ⊆ support r (Ω∩loggedSites .middle (upTo (P ++ tail) root)) (folded Q x) U ∧
      (support r (Ω∩loggedSites .middle (upTo (P ++ tail) root)) (folded Q x) U \ agree (Ω∩loggedSites .middle (upTo (P ++ tail) root)) S.Y W).card≤4 ∧
      message U=D (fold W 0) + x • D (fold W 1):=by
  obtain ⟨U,hu,hσ,hy⟩:=decode_result hread
  have hres:=observed_paid hu hn hc hw hr hω ho hm hf hy
  rw [← upTo_eq hc (present_of_auth hc hr hm)] at hres
  have hs:12909≤(support r Ω (folded Q x) U).card:=all_card hres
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
  obtain ⟨W,hv',hu',hl',hm'⟩:=hfix
  obtain ⟨h₁,h₂,h₃⟩:=valid_mask hv' hu' hl' (I:=loggedSites .middle (upTo (P ++ tail) root)) hres
  exact ⟨U,hu,machine_of_result hread hu,hs,W,hv',hu',hl',hres,h₁,h₂,h₃,hm'⟩
end Last
end
end Lvm6.ProjectedSwitch
end

-- ProjectedSwitchClaim.lean
section
namespace Lvm6.ProjectedSwitch
open LeanVM.Parameters Finset RecursionFast
open ProjectedLedger ProjectedParser ProjectedMatrix ProjectedMatrix.Puncture
open ProjectedTranscript ProjectedShort ProjectedPending
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
open Lvm (FE2)
open ProjectedRun (firstRead lastRead)
open LeanVM.Protocol.Compile (Ev)
namespace First
def exit (z:First) (R:Outer) (D₀:ProjectedPack.decoder) (fold:Rows16→Rows2) :=
  ProjectedScheduleProof.exit .outer (ProjectedPack.linear R) D₀ bits.symm
    (ProjectedPack.sites z.Y) z.init z.two fold z.terms.pointTable
    z.terms.reply (ProjectedRun.decode z.terms.g₃) (FE2.toE2 z.terms.x) (FE2.toE2 z.terms.β)
def available (z:First) (L:Log) :=
  ProjectedPack.sites z.Y∩loggedSites .outer (upTo L z.root)
def recovered (z:First) (L:Log) (R:Outer) (D₀:ProjectedPack.decoder)
    (fold:Rows16→Rows2) (m:Row) (U:Rows16):Prop :=
  let f:=folded z.two (FE2.toE2 z.terms.x)
  let Ω:=ProjectedPack.sites z.Y
  let I:=z.available L
  211979≤(support R Ω f m).card ∧
    valid (ProjectedPack.code R) Ω 211977 D₀ z.init U ∧
    agree Ω z.init.Y U ⊆ support R Ω f m ∧
    (support R Ω f m \ agree Ω z.init.Y U).card≤2 ∧
    211979≤(support R I f m).card ∧
    valid (ProjectedPack.code R) I 211977 D₀ z.init U ∧
    agree I z.init.Y U ⊆ support R I f m ∧
    (support R I f m \ agree I z.init.Y U).card≤2 ∧
    m=D₀ (fold U 0) + FE2.toE2 z.terms.x • D₀ (fold U 1)
theorem canonical_read {P T:Log} {z:First}
    (h : ¬Bad (P ++ T)) (hr:BoundRoot P z.root)
    {v:Tape} {rs:List OpenRow}
    (hm:Authenticated (P ++ T) .outer z.root (List.ofFn v) rs)
    (hy:z.Y=wires (P ++ T) z.root) :
    canonical P z.root (ProjectedPack.sites z.Y) (folded z.two (FE2.toE2 z.terms.x))
      (firstRead z.terms):=by
  rw [stable_wires h (present_of_auth h hr hm)] at hy
  have hh:z.init.Y=ProjectedPack.received (wires P z.root):=by rw [← hy]; rfl
  rw [hy]
  have hc:=canonical_prefix (P:=P) (T:=[]) (U:=T)
    (by simpa only [List.append_nil] using h) hr (v:=v) (rs:=rs)
    (by simpa only [List.append_nil] using hm) z.two
    (ProjectedRun.decode z.terms.t₀) (FE2.toE2 z.terms.x₀)
    (ProjectedRun.decode z.terms.t₁) (FE2.toE2 z.terms.x₁)
    (ProjectedRun.decode z.terms.t₂) (FE2.toE2 z.terms.x)
    (by rw [z.terms.matrix₀,z.terms.matrix₁,z.terms.matrix₂,← hh]; rfl)
  rw [List.append_nil] at hc
  exact hc
end First
namespace Second
abbrev Fold:=Word→Group E2 2 (2^21)
def exit (z:Second) (r:Middle) (D:Decoder) (fold:Fold) :=
  ProjectedScheduleProof.exit .middle (linear r) D Last.bits.symm
    (sites z.V) z.init z.two fold z.terms.pointTable
    z.terms.reply (ProjectedRun.decode z.terms.g₃) (FE2.toE2 z.terms.x) (FE2.toE2 z.terms.β)
def available (z:Second) (L:Log) :=
  sites z.V∩loggedSites .middle (upTo L z.root)
def recovered (z:Second) (L:Log) (r:Middle) (D:Decoder)
    (fold:Fold) (U:ProjectedTerminal.Reading) (W:Word):Prop :=
  let f:=Last.folded z.two (FE2.toE2 z.terms.x)
  let Ω:=sites z.V
  let I:=z.available L
  12909≤(Last.support r Ω f U).card ∧
    valid (code r) Ω 12905 D z.init W ∧
    agree Ω z.init.Y W ⊆ Last.support r Ω f U ∧
    (Last.support r Ω f U \ agree Ω z.init.Y W).card≤4 ∧
    12909≤(Last.support r I f U).card ∧
    valid (code r) I 12905 D z.init W ∧
    agree I z.init.Y W ⊆ Last.support r I f U ∧
    (Last.support r I f U \ agree I z.init.Y W).card≤4 ∧
    Last.message U=D (fold W 0) + FE2.toE2 z.terms.x • D (fold W 1)
theorem canonical_read {P T:Log} {z:Second}
    (h : ¬Bad (P ++ T)) (hr:BoundRoot P z.root)
    {v:Last.Tape} {rs:List OpenRow}
    (hm:Authenticated (P ++ T) .middle z.root (List.ofFn v) rs)
    (hy:z.V=Last.word (P ++ T) z.root) (he:z.init.Y=received z.V) :
    Last.canonical P z.root (sites z.V) (Last.folded z.two (FE2.toE2 z.terms.x))
      (lastRead z.terms):=by
  rw [Last.stable_word h (present_of_auth h hr hm)] at hy
  rw [hy] at he ⊢
  have hc:=Last.canonical_prefix (P:=P) (T:=[]) (U:=T)
    (by simpa only [List.append_nil] using h) hr (v:=v) (rs:=rs)
    (by simpa only [List.append_nil] using hm) z.two
    (ProjectedRun.decode z.terms.t₀) (FE2.toE2 z.terms.x₀)
    (ProjectedRun.decode z.terms.t₁) (FE2.toE2 z.terms.x₁)
    (ProjectedRun.decode z.terms.t₂) (FE2.toE2 z.terms.x)
    (by rw [z.terms.matrix₀,z.terms.matrix₁,z.terms.matrix₂,← he]; rfl)
  rw [List.append_nil] at hc
  exact hc
end Second
end
end Lvm6.ProjectedSwitch
end
