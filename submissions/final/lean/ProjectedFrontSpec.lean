import ProjectedFrontPrefix
import CombinedEnd
import ProjectedTerminalSpec
namespace Lvm6.ProjectedFront
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word Opening
open Lvm6.V ProjectedParser ProjectedTranscript
open ProjectedParser.Bound (success)
set_option maxHeartbeats 900000
set_option maxRecDepth 16384
open Walk
open KBB.Four ProjectedTerminalSpec ProjectedTerminalWire
open Subfield32.Snd
open ProjectedPack (Message)
open scoped Classical ENNReal
noncomputable section
private theorem scalar_replay {α:Type} {u:VerifierProgram α} {os:List Op}
    {xs ys:List Val} {z:α} (hf:Follows u os) (hn:NoOpn os)
    (hc : ∀ n w,Op.cap n w∉os) (h:replayP u xs=some (z,ys)) :
    ∃ es:List Ev,(∀ e∈es,quiet e)∧u.after es=some (.ret z) ∧
      ∀ W,xs.map (event W)=es ++ ys.map (event W):=by
  induction u generalizing os xs with
  | ret y =>
    rw [replayP] at h
    obtain ⟨rfl,rfl⟩:=Prod.mk.inj (Option.some.inj h)
    exact ⟨[],by simp,rfl,fun _ => rfl⟩
  | fail => simp [replayP] at h
  | grind => exact False.elim hf
  | commit => exact (hc _ _ (List.mem_of_head? hf.1)).elim
  | query => exact (hn _ (List.mem_of_head? hf.1)).elim
  | read _ ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      cases x with
      | e a =>
        obtain ⟨es,he,ha,hw⟩:=ih a (hf.2 a)
          (fun i hi => hn i (List.mem_of_mem_tail hi))
          (fun n w hi => hc n w (List.mem_of_mem_tail hi)) h
        refine ⟨.read a :: es,?_,ha,fun W => ?_⟩
        · intro e he'
          rcases List.mem_cons.mp he' with rfl | he'
          · trivial
          · exact he _ he'
        · rw [List.map_cons,hw]; rfl
      | _ => contradiction
  | sample _ ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      cases x with
      | c a =>
        obtain ⟨es,he,ha,hw⟩:=ih a (hf.2 a)
          (fun i hi => hn i (List.mem_of_mem_tail hi))
          (fun n w hi => hc n w (List.mem_of_mem_tail hi)) h
        refine ⟨.sample a :: es,?_,ha,fun W => ?_⟩
        · intro e he'
          rcases List.mem_cons.mp he' with rfl | he'
          · trivial
          · exact he _ he'
        · rw [List.map_cons,hw]; rfl
      | _ => contradiction
def phase (x:Hdr) (y:E):=openingPhase base6.Ti x (e2OfE y)
def stackOf (m:Message):Stack:=ProjectedPack.stack (ProjectedPack.restore m)
def eligible (x:Hdr) (y:E) (m:Message):Prop :=
  eligibleStack base6.Ti x (e2OfE y) (stackOf m)
theorem Replay.after {x:Hdr} {a:Parts} {tr:List Val} (h:Replay x tr a) :
    ∃ es:List Ev,(∀ e∈es,quiet e)∧(phase x a.y).after es=some (.ret a.out) ∧
      (∀ h₀,(phase x a.y).Reach h₀ es) ∧
      ∀ W,tr.map (event W) =
        ((Val.e a.y :: a.probes.vals).map (event W)) ++ es ++ [.read a.nonce,.sample a.batch]:=by
  obtain ⟨v,w,h₀,h₁,h₂⟩:=h.arithmetic
  have hp:replayP (phase x a.y) v=some (a.out,[.e a.nonce,.c a.batch]):=by
    unfold phase openingPhase
    simp only [bind,replayP_bind,h₁,Option.bind_some,h₂]
    rfl
  obtain ⟨es,he,ha,ht⟩:=scalar_replay (phaseFollows Lv ..) (noOpn_of _ phaseNoOpen)
    (QK.ops_nocap Lv phaseItems (List.all_eq_true.mp
      (show phaseItems.all QK.simpleB=true by decide +kernel))) hp
  refine ⟨es,he,ha,fun h₀ => quiet_reach_simple h₀ he ha,fun W => ?_⟩
  simp only [h₀,List.map_cons,List.map_append,ht,List.cons_append,List.append_assoc,List.map_nil,event]
def phaseSpecOne (hflag:flagB=true) (x:Hdr) (y:E) (m:Message) :
    Spec (phase x y) (fun _ => ¬eligible x y m)
      (fun out _ => ¬phaseHolds out (stackOf m)) εI 0 0:=by
  have hB:staticOk6 base6=true:=(Bool.and_eq_true_iff.mp hflag).1
  let C:List Ev→Set Stack:=fun _ => {stackOf m}
  let h:=phaseDoom base6.Ti (staticB hB []).ok (V.staticOk6_ok hB).tyLay
    (comRegOk_base6 hB) x (e2OfE y) C (fun _ => True) (fun _ => True)
    (fun _ _ _ => rfl) (fun _ _ => Set.subsingleton_singleton)
  refine h.some.mono ?_ ?_ le_rfl le_rfl le_rfl
  · intro _ hn
    refine ⟨trivial,?_⟩
    rintro q (hq:q=stackOf m) hq'
    rw [hq] at hq'
    exact hn hq'.1
  · exact fun _ _ hd hh => hd _ rfl ⟨hh,trivial⟩
def phaseAdaptive (hflag:flagB=true) (x:Hdr) (y:E) (m:Message) :
    Whir.ASpecFam (phase x y) (fun _ => ¬eligible x y m)
      (fun out _ => ¬phaseHolds out (stackOf m)) εI :=
  Whir.ASpecFam.ofNoQuery (noQuery_of_follows (phaseFollows Lv ..) (noOpn_of _ phaseNoOpen))
    (Whir.reach_noGrind_zero (phaseFollows Lv ..).noGrind) (phaseSpecOne hflag x y m)
end
end Lvm6.ProjectedFront
