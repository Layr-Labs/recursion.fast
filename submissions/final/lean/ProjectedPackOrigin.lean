import ProjectedFrontProbe
import ProjectedSwitchSpend
import ProjectedSwitchRewind
import ProjectedPaidDraws

-- ProjectedPacking.lean
section
namespace Lvm6.ProjectedPacking
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier Lvm.FS
open ProjectedFront ProjectedPack ProjectedTranscript ProjectedParser
open ProjectedLedger ProjectedPending ProjectedSetup ProjectedCoins
open ProjectedScalar (fraction)
open Quad.Tasks.Pay
open Lvm (FE2)
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
attribute [local irreducible] Finset.univ
def errors (t:Both) (P:Log) (root:Digest) (b:StackClaim6) (payload:Bytes) :
    Finset E2 :=
  (wordListAt (Probe.code t) P root).biUnion
    (ProjectedPack.bad (weights b) b.2 (FE2.toE2 (ProjectedRun.read payload 0)))
theorem count {t:Both} (ht:good t) (P:Log) (root:Digest) (b:StackClaim6)
    (payload:Bytes):(errors t P root b payload).card≤940 :=
  (pack_count _ _ _ _).trans (list_size (Probe.valid ht) _)
theorem bound {t:Both} (ht:good t) (P:Log) (root:Digest) (b:StackClaim6)
    (payload:Bytes):fraction (errors t P root b payload)≤raw .packing:=by
  rw [fraction,card_E2]
  change _≤((940:ℕ):ℚ) / q
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (count ht P root b payload)) (by positivity)
theorem charged {t:Both} (ht:good t) (P:Log) (root:Digest) (b:StackClaim6)
    (payload:Bytes) :
    ProjectedSampling.mass (directBad .packing (errors t P root b payload)) +
      (logCap:ℝ≥0)/2^256≤1856 / (2048 * 2^128) :=
  direct_charge .packing (bound ht P root b payload)
def move (t:Both) (P:Log) (root:Digest) (b:StackClaim6) (payload:Bytes):Move :=
  if ht:good t then
    .math (single .packing (errors t P root b payload) (bound ht P root b payload))
  else .skip
variable {t:Both} {P T L:Log} {root:Digest} {b:StackClaim6}
  {pub:Public} {prev:Digest} {e:ProjectedParser.Event}
theorem safe (ht:good t)
    (cut:L=P ++ (coinKey e.seed e.nonce,e.draw)::T)
    (hs : ¬ProjectedTranscript.Bad L) (ho:ProjectedParser.Valid L pub prev .packing e)
    (hp:(chosen P (coinKey e.seed e.nonce) e.draw (move t P root b e.payload)).value L < 1) :
    FE2.toE2 (ProjectedRun.direct e.draw) ∉
      (wordListAt (Probe.code t) P root).biUnion
        (ProjectedPack.bad (weights b) b.2 (FE2.toE2 (ProjectedRun.read e.payload 0))):=by
  subst L
  rw [move,dite_eq_left ht] at hp
  rw [ProjectedRun.direct_eq]
  exact single_safe (t:=.packing) (S:=errors t P root b e.payload)
    (h:=bound ht P root b e.payload) hs hp ho
theorem paid {plan:Decide} (ht:good t)
    (cut:L=P ++ (coinKey e.seed e.nonce,e.draw)::T)
    (hs : ¬ProjectedTranscript.Bad L) (hb:Extra.bank (post (strategy plan)) L < 1)
    (ho:ProjectedParser.Valid L pub prev .packing e) (hp:e.payload.length < 2^64)
    (ha:ProjectedSwitch.Selected plan P L .packing prev e.payload
      (move t P root b e.payload)) :
    FE2.toE2 (ProjectedRun.direct e.draw) ∉
      (wordListAt (Probe.code t) P root).biUnion
        (ProjectedPack.bad (weights b) b.2 (FE2.toE2 (ProjectedRun.read e.payload 0))):=by
  subst L
  obtain ⟨v,hv,he⟩:=picked hs hb ho hp
  rw [ha v hv] at he
  exact safe ht rfl hs ho he
end
end Lvm6.ProjectedPacking
end

-- ProjectedPackOrigin.lean
section
namespace Lvm6.ProjectedPending
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word Opening
open Lvm6.V ProjectedParser ProjectedTranscript ProjectedFront
open ProjectedSetup (Both good)
open ProjectedLedger
open scoped Classical
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 12000
open ProjectedScheduleProof (acceptable)
open ProjectedPack (weights)
open ProjectedSwitch (wires outer_wires)
def packMove (t:Both) (P:Log) (d:Digest) (p:Bytes) :=
  ProjectedPacking.move t P (outerRoot P d) (claimAt P d) p
variable {P T L:Log} {packet:Proof} {z:Input} {vk c d:Digest}
  {t:Both} {plan:Decide} {e:ProjectedParser.Event}
  {a:Parts} {cap:ByteArray × Digest} {i:Fin L.length} {rest:List (Fin L.length)}
def IsPack (t:Both) (plan:Decide) :=
  ∀ P v prev msg,plan P v .packing prev msg=packMove t P prev msg
theorem pack_cut (h:Trace L (expanded packet) z.front a cap i rest)
    (hv:Verified L vk c packet z) (ht:good t) (hc:acceptable plan L)
    (hf:(frontKey z.front.prev (logicalFront packet),d)∈L)
    (he:Valid L (inputOf (expanded packet) z.front.claim) d .packing e)
    (hp:e.payload.length < 2^64)
    (cut:L=P ++ (coinKey e.seed e.nonce,e.draw)::T)
    (hm:IsPack t plan) :
    FE2.toE2 (ProjectedRun.direct e.draw) ∉
      (wordListAt (Probe.code t) (L.take i.val) (digestAt (expanded packet) 840)).biUnion
        (ProjectedPack.bad (weights z.front.claim.dec) z.front.claim.dec.2
          (FE2.toE2 (ProjectedRun.read e.payload 0))):=by
  have hprior:=prior_of_cut cut hc.1 (by decide:0 < 2) he.path
  have hclean : ¬ProjectedTranscript.Bad P:=by
    have hh:=hc.1
    rw [cut] at hh
    exact clean_prefix hh
  have hselected:ProjectedSwitch.Selected plan P L .packing d e.payload (packMove t P d e.payload) :=
    fun v _ => hm P v d e.payload
  have hs:=ProjectedPacking.paid (root:=outerRoot P d) (b:=claimAt P d)
    ht cut hc.1 hc.2 he hp hselected
  obtain ⟨hr,hb⟩:=priorFront_eq hclean hv hf hprior
  have hw:=outer_wires cut hc.1 hv hf (by decide:0 < 2) he.path
  change wires P (digestAt (expanded packet) 840)=wires L (digestAt (expanded packet) 840) at hw
  rw [hr,hb,wordListAt,hw,h.wire_eq hv hc.1] at hs
  exact hs
theorem pack_guard (h:Trace L (expanded packet) z.front a cap i rest)
    (hv:Verified L vk c packet z) (ht:good t) (hc:acceptable plan L)
    (hm:IsPack t plan) :
    FE2.toE2 (ProjectedRun.packDraw z.opening.core) ∉
      (wordListAt (Probe.code t) (L.take i.val) (digestAt (expanded packet) 840)).biUnion
        (ProjectedPack.bad (weights z.front.claim.dec) z.front.claim.dec.2
          (FE2.toE2 (ProjectedRun.packReply z.opening.core))):=by
  obtain ⟨d,hf,hx⟩:=hv.opening.core.start
  cases he:z.opening.core.outer with
  | nil => rw [he] at hx; exact False.elim hx
  | cons e es =>
    rw [he] at hx
    obtain ⟨hv₁,hp,_⟩:=hx
    obtain ⟨P,T,cut⟩:=List.mem_iff_append.mp hv₁.nonce
    simp only [ProjectedRun.packDraw,ProjectedRun.packReply,ProjectedRun.firstEvent,he]
    exact pack_cut h hv ht hc hf hv₁ (ProjectedScheduleProof.short_event _ hp) cut hm
end
end Lvm6.ProjectedPending
end
