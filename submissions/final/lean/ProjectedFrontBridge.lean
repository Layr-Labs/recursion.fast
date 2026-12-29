import ProjectedFrontPrefix
import ProjectedFrontSpec

-- ProjectedFrontCharge.lean
section
namespace Lvm6.ProjectedFront
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word Opening
open Lvm6.V ProjectedParser ProjectedTranscript
open ProjectedParser.Bound (success)
set_option maxHeartbeats 900000
set_option maxRecDepth 16384
open Walk
open ProjectedPack ProjectedSampling ProjectedLedger
open Finset
open scoped NNReal Classical
noncomputable section
abbrev ProbeTape:=Fin 44→Digest
def two (u:Fin 44→E2):Points :=
  (coords ((List.ofFn u).take 22),coords ((List.ofFn u).drop 22))
theorem points_eq (v:ProbeTape) :
    points ((List.ofFn v).map chalOf)=two (fun i => low (v i)):=by
  have he:((List.ofFn v).map chalOf).map e2OfE=List.ofFn (fun i => low (v i)):=by
    rw [List.map_map,List.map_ofFn]
    rfl
  rw [points,he]
  rfl
theorem two_inj:Function.Injective two:=by
  have h (u:Fin 44→E2) :
      List.ofFn (two u).1 ++ List.ofFn (two u).2=List.ofFn u:=by
    unfold two
    rw [of_coords (by rw [List.length_take,List.length_ofFn];decide),
      of_coords (by rw [List.length_drop,List.length_ofFn])]
    exact List.take_append_drop ..
  intro u v he
  have hh:=h u
  rw [he,h] at hh
  exact List.ofFn_injective hh.symm
def probeBad (S:Finset Message):Finset ProbeTape :=
  univ.filter fun v => points ((List.ofFn v).map chalOf)∈collide S
theorem probe_prob {S:Finset Message} (hs:S.card≤940) :
    mass (probeBad S)≤(Nat.choose 940 2:ℝ≥0) * (22 / 2^128)^2:=by
  let P:=fun w => two w∈collide S
  have he:probeBad S=univ.filter (fun v:ProbeTape => P (fun i => low (v i))):=by
    ext v
    simp only [probeBad,mem_filter,points_eq,P]
  have hb:(univ.filter P).card≤(collide S).card :=
    card_le_card_of_injOn two (fun _ h => (mem_filter.mp h).2) two_inj.injOn
  rw [he,mass_low 44 P,mass,Fintype.card_fun,Fintype.card_fin]
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr (hb.trans (pin_count hs))) zero_le).trans ?_
  have aux (x:ℝ≥0) (hx:x≠0) :
      (Nat.choose 940 2:ℝ≥0) * (22 * x^21)^2 / x^44 =
      (Nat.choose 940 2:ℝ≥0) * (22 / x)^2:=by
    field_simp
  rw [card_E2]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact (aux (2^128) (by positivity)).le
def batchFailures (B:Finset E2):Finset Digest :=
  univ.filter fun d => powOKT Params17BS.batchT (chalOf d)∧low d∈B
theorem batch_prob {B:Finset E2} (hb:B.card≤940*5) :
    mass (batchFailures B)≤(3217084055851169:ℝ≥0) / 2^64 * (5 * 940 / 2^128):=by
  let C:=univ.filter fun c:E => powOKT Params17BS.batchT c∧e2OfE c∈B
  have hc:C.card=B.card * Params17BS.batchT:=by
    have ht:=card_powOKT_prod (show Params17BS.batchT≤2^64 by decide) (fun x => x∈B)
    simpa only [Finset.filter_mem_eq_inter,univ_inter] using ht
  have hm:(batchFailures B).map splitFirst.toEmbedding =
      C ×ˢ (univ:Finset Last):=by
    ext v
    have hh:chalOf (splitFirst.symm v)=v.1 :=
      congrArg Prod.fst (splitFirst.apply_symm_apply v)
    unfold C
    rw [mem_map_equiv,batchFailures,mem_filter,mem_product,mem_filter]
    simp only [ProjectedSampling.low,hh,mem_univ,true_and,and_true]
  have he:mass (batchFailures B)=mass C:=by
    trans mass (C ×ˢ (univ:Finset Last))
    · rw [← hm]
      unfold mass
      rw [Finset.card_map,Fintype.card_congr splitFirst]
    · rw [mass_prod,mass_univ,mul_one]
  rw [he,mass,hc,BF64.card_ext3]
  refine (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Nat.mul_le_mul_right _ hb)) zero_le).trans ?_
  unfold Params17BS.batchT
  norm_num
end
end Lvm6.ProjectedFront
end

-- ProjectedFrontBridge.lean
section
namespace Lvm6.ProjectedFront
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word Opening
open Lvm6.V ProjectedParser ProjectedTranscript
open ProjectedParser.Bound (success)
set_option maxHeartbeats 900000
set_option maxRecDepth 16384
open Walk
open ProjectedPack ProjectedSampling ProjectedLedger
open ProjectedSwitch (wires)
open KBB.Four
open Finset
open scoped NNReal ENNReal Classical
noncomputable section
variable {L:Log} {p:Proof} {x:Checked} {a:Parts} {cap:ByteArray × Digest}
  {first:Fin L.length} {rest:List (Fin L.length)} {R:Outer}
  {packet:Proof} {z:Input} {vk c:Digest}
theorem Trace.tape (h:Trace L p x a cap first rest) :
    ∃ v:ProbeTape,List.ofFn v=answers L (first::rest) ∧
      a.probes.draws=(List.ofFn v).map chalOf:=by
  let ds:=answers L (first::rest)
  have hd:ds.length=44:=by simp [ds,answers,h.count]
  let v:ProbeTape:=fun i => ds[i.val]'(by rw [hd];exact i.isLt)
  have he:List.ofFn v=ds:=by
    apply List.ext_getElem
    · rw [List.length_ofFn,hd]
    · intro i hi hj
      rw [List.getElem_ofFn]
  exact ⟨v,he,by rw [he];exact h.probesEq⟩
def wordListAt (R:Outer) (L:Log) (root:Digest):=candidates R (wires L root)
def badBatch (cs:List StackClaim6) (S:Finset Message) :=
  batchFailures (S.biUnion (batchBad cs))
theorem priced (hr:ProjectedPack.Valid R) (P:Log) (root:Digest)
    (cs:List StackClaim6) (hc:cs.length=6) :
    let S:=wordListAt R P root
    mass (probeBad S) + (logCap:ℝ≥0) / 2^256≤1856/(2048*2^128) ∧
    mass (badBatch cs S) + (logCap:ℝ≥0) / 2^256≤1856/(2048*2^128):=by
  let S:=wordListAt R P root
  have hs:S.card≤940:=list_size hr _
  refine ⟨(add_le_add_left (probe_prob hs) _).trans ?_,
    (add_le_add_left (batch_prob (batch_count cs hc S hs)) _).trans ?_⟩
  · rw [show Nat.choose 940 2=441330 by decide +kernel]
    rw [← NNReal.coe_le_coe]; push_cast; norm_num [logCap]
  · rw [← NNReal.coe_le_coe]; push_cast; norm_num [logCap]
def chosen (S:Finset Message) (b:Commitment):Message :=
  if h:(pinned S b.u b.y).Nonempty then h.choose else 0
theorem chosen_eq {S:Finset Message} {b:Commitment}
    (hu:b.u∉collide S) {m:Message} (hm:m∈pinned S b.u b.y) :
    chosen S b=m:=by
  have h:(pinned S b.u b.y).Nonempty:=⟨m,hm⟩
  rw [chosen,dite_eq_left h]
  exact card_le_one.mp (pin_unique hu b.y) _ h.choose_spec _ hm
theorem Replay.post {x:Hdr} {tr:List Val} (h:Replay x tr a) (hflag:flagB=true)
    {m:Message} (hh:phaseHolds a.out (stackOf m)) :
    eligible x a.y m ∨
      ∃ es,(phase x a.y).Reach [] es∧(phase x a.y).after es=some (.ret a.out) ∧
        (∀ W,tr.map (ProjectedTerminalWire.event W) =
          ((Val.e a.y :: a.probes.vals).map (ProjectedTerminalWire.event W)) ++
          es ++ [.read a.nonce,.sample a.batch]) ∧
        let s:=phaseSpecOne hflag x a.y m
        s.D [] []∧s.V [] []=0∧s.V [] es=1:=by
  by_cases he:eligible x a.y m
  · exact .inl he
  obtain ⟨es,_,ha,hr,hw⟩:=h.after
  let S:=phaseSpecOne hflag x a.y m
  have nd : ¬ S.D [] es:=fun hd => S.post (hr []) ha hd hh
  exact .inr ⟨es,hr [],ha,hw,S.start_D _ he,le_antisymm (S.start_V _ he) zero_le,
    le_antisymm (S.le_one _ _) (S.retEnd (hr []) ha nd)⟩
open ProjectedMatrix.Puncture
attribute [local irreducible] Fintype.card Finset.univ
theorem Trace.recover (h:Trace L (expanded packet) z.front a cap first rest)
    (hv:Verified L vk c packet z) (hb : ¬ProjectedTranscript.Bad L)
    {D:decoder} (hr:ProjectedPack.Valid R) (hd:Function.LeftInverse D (linear R))
    {v:ProbeTape} (ht:List.ofFn v=answers L (first::rest))
    (t η:E2) :
    let root:=digestAt (expanded packet) 840
    let Y:=wires L root
    let S:=wordListAt R (L.take first.val) root
    let b:=z.front.claim.dec
    v∉probeBad S→z.front.prev∉badBatch a.claims S →
    η∉S.biUnion (bad (weights b) b.2 t) →
    ∀ W:Group E2 16 (2^22),
      valid (code R) (sites Y) 211977 D (ProjectedPack.initial Y (weights b) b.2 t η) W →
      let m:=chosen S a.probes
      m=unpackRows D W∧encoded R m=W ∧
      (∀ r,legal (fun s => restore m s r))∧phaseHolds a.out (stackOf m):=by
  intro root Y S b hu hz hη W hw
  have he:S=candidates R Y:=congrArg (candidates R) (h.wire_eq hv hb).symm
  have hp:a.probes.u∉collide S:=by
    intro hp
    apply hu
    rw [probeBad,mem_filter,ht,← h.probesEq]
    simp only [Finset.mem_univ,true_and]; exact hp
  have hg:e2OfE a.batch∉S.biUnion (batchBad a.claims):=by
    intro hg
    apply hz
    obtain ⟨_,ha⟩:=h.arithmetic
    rw [badBatch,batchFailures,mem_filter,ProjectedSampling.low,← h.batchEq]
    simp only [Finset.mem_univ,true_and]; exact ⟨ha.gate,hg⟩
  rw [he] at hp hg hη
  obtain ⟨_,hw,_,hl,hs,hh⟩:=stage hr hd h.combined Y t η hp hg hη W hw
  have hc:chosen S a.probes=unpackRows D W:=by
    rw [he]
    exact chosen_eq hp hs
  dsimp only
  rw [hc]
  exact ⟨rfl,hw,hl,hh⟩
end
end Lvm6.ProjectedFront
end
