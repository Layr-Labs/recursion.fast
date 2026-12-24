import PackedBundle0353
import CombinedEnd
import PackedBundle0352
import PackedBundle0345
import PackedBundle0349
import PackedBundle0348
import PackedExtChain
import PackedBundle0304

section ScopePackedExtCascadeRead


namespace Packed674.Machine.Cascade
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced RowFold Adaptive.DensePruning Layer DomainLog
open LeanVM.Parameters LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

variable {c : Digest} {π : Proof} {L : Log} {r : Reader c π L} {e : BEEP.Execution}
  {M N : Mem} {n m : Nat} {k : Fin 3}

open Multiproof.TruncatedMerkle

def prefixReader (r : Reader c π L) (i : Fin L.length) (h : i.val+1 < L.length) :=
  {r with cutoff := i.val+1, hc := h}

structure Start (k : Fin 3) (r : Reader c π L) (e : BEEP.Execution) (M : Mem) : Prop where
  carry : Carry (k.val+1) k.val r e M
  points : Points k L M

structure Loaded (k : Fin 3) (r : Reader c π L) (e : BEEP.Execution)
    (u : Reader c π L) (root : Digest) (p : Array FE2) (M : Mem) : Prop where
  carry : Carry k.val k.val r e M
  points : Points k L M
  staged : Staged k u root M
  high : ∀ i < highCount k, rdE2 M (highBase k+2*i) = highE p i

def OutputFrame (M N : Mem) :=
  ∀ z, Decoder.outputBase ≤ z → z < 2^33+2^30 → rd N z = rd M z

theorem OutputFrame.decoded {l : Fin 3} {T : Tup E2 4} (f : OutputFrame M N)
    (h : DecodedAt l T M) : DecodedAt l T N := by
  intro a ha j hj
  have b : Decoder.outputBase ≤ Decoder.destination l a + j ∧
      Decoder.destination l a + j < 2^33+2^30 := by
    fin_cases l <;> simp [Decoder.outputBase,Decoder.destination,Samples.degree,Recovery.degree] at hj ⊢ <;> omega
  unfold rdK
  rw [f _ b.1 b.2]
  exact h a ha j hj

theorem scan_layer (k : Fin 3) (s : St) (inv : X.Inv s.M) (hp : π.size < 2^64)
    (a : Carry (k.val+1) (k.val+1) r e s.M) :
    let t := semXIR (crTape c π L) (scan k.val) s
    X.Inv t.M ∧ Start k r e t.M ∧ OutputFrame s.M t.M := by
  have f := fun z (h : AwayFrom k.val z) => scan_frame (crTape c π L) s inv a.mem k.isLt h
  have b : DomainLog.base k.val + 2^24 ≤ headerAddr 0 ∧
      headerAddr 0 ≤ challenge 0 0 ∧ headerAddr 0 ≤ XB.mem6B ∧
      pLSlot < DomainLog.base k.val ∧ headerAddr 0 ≤ Decoder.outputBase ∧
      regs ≤ Decoder.outputBase := by fin_cases k <;> decide
  refine ⟨inv_sem _ (scan_static _).1 inv,⟨a.keep le_rfl (by omega) (size_sem ..) ?_,
    scan_exact r hp r.unique s inv a.mem (a.clear k (by omega))⟩,?_⟩
  · intro z hz
    have hr := (hz.bounds k.isLt k.isLt.le).1
    unfold Held at hz
    exact f z ⟨hr,by omega⟩
  · intro z hz _
    exact f z ⟨by omega,.inr (by omega)⟩

theorem read_layer {j : Fin L.length} {p : Array FE2} {root : Digest}
    (bytes : RootBytes k π root) (high : HighBytes k π p) (entry : RootEntry (tree k) L root j)
    (bound : j.val < r.cutoff) (s : St) (inv : X.Inv s.M) (a : Start k r e s.M) :
    let t := semXIR (crTape c π L) (stageInputs k) s
    X.Inv t.M ∧ Loaded k r e (prefixReader r j entry.successor) root p t.M ∧
      OutputFrame s.M t.M := by
  obtain ⟨hi,st,hp,f⟩ := stageInputs_sem bytes high entry bound s inv (a.carry.roots k (by omega))
  have b : pLSlot < 2^32 ∧ DomainLog.base k.val ≤ 2^33 ∧
      2^33 ≤ headerAddr k ∧ headerAddr k+5 ≤ challenge 0 0 ∧
      challenge 0 0 < RowFold.coeffBase ∧ RowFold.coeffBase ≤ Decoder.outputBase ∧
      Decoder.outputBase < 2^33+2^30 ∧ 2^33+2^30 ≤ highBase k ∧
      highBase k+2*highCount k ≤ XB.mem6B ∧ regs ≤ 2^32 := by fin_cases k <;> decide
  have df : InitFrame s.M (semXIR (crTape c π L) (stageInputs k) s).M :=
    fun z lo up => f z (by omega) (.inl (by omega)) (.inl (by omega))
  refine ⟨hi,⟨a.carry.keep (by omega) le_rfl (size_sem ..) ?_,
    fun i => (df.points k i).trans (a.points i),st,hp⟩,?_⟩
  · intro z hz
    have hr := (hz.bounds k.isLt.le k.isLt.le).1
    have eq : headerAddr 0 + 8*k.val = headerAddr k := by unfold headerAddr; simp
    unfold Held at hz
    exact f z hr (by omega) (by omega)
  · intro z hl hu
    exact f z (by omega) (.inr (by omega)) (.inl (by omega))

end Packed674.Machine.Cascade

end ScopePackedExtCascadeRead

section ScopePackedBEEPFrontStack




namespace Packed674.BEEP
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm6.Balanced
open LeanVM.Parameters LeanVM.Protocol.Whir Lvm6.Subfield32.Fast Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7000
open Machine
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Basis
open Lvm.FS Machine.Future Wire Lvm.Bip Lvm6.UnifiedPot
open Lvm6.Inner4Ary.Asm (tiPure4 tiLeaf4Copy1)

theorem initialBatch (t : FE2) (v : ByteArray) (r : FE2) :
    (initialTarget t (Array.ofFn fun i : Fin 3 => readE v (16*i.val)) r).toE2 =
      firstBatch t.toE2 v r.toE2 := by
  have vec : (Array.ofFn fun i : Fin 3 => readE v (16*i.val)) =
      #[readE v 0,readE v 16,readE v 32] := by
    apply Array.ext
    · simp
    intro i hi _
    rw [Array.size_ofFn] at hi
    interval_cases i <;> simp
  rw [vec]
  exact initial_correct _ _ _ _ _

namespace Execution
variable {L : Log} {c : Cursor} {target : FE2} {initial : Digest × Array Packed674.Sample}
    {eq : Equation} {e : Execution}

theorem Run.stack (run : e.Run L c target initial eq) {cl : FClaim} (val : cl.v = target)
    {p : Plan} (clean : ¬FullBad L) (live : (book p L).failed = false)
    (T : Tup E2 4)
    (assigned : (groupSeg e.u e.v).Assigned L p 4 (mixLoss T (frontWord cl) target.toE2 e.answers))
    (claim : frontWeight (frontWord cl) eq.lambda.toE2 T = (e.start target initial eq).2.1.toE2) :
    Ring.Claim.Holds 21 cl.dec (fun u => stackOf (stackPacked T) (bitsToNat u)) := by
  obtain ⟨obs,eqf⟩ := group_observed run.mix
  have avoid := Segment.clear obs clean live assigned
  apply stack_holds
  rw [val]
  by_contra ne
  rw [eqf,mixLoss,ite_eq_right ne] at avoid
  apply avoid
  refine mem_image.mpr ⟨eq.lambda.toE2,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
  rw [← initialBatch]
  exact claim.symm

end Execution
end
end Packed674.BEEP

end ScopePackedBEEPFrontStack

section ScopePackedBEEPGridSteps



namespace Packed674.BEEP.Grid
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Subfield32.Snd Lvm6.Tower32
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000

def hasWord (h : List Ev) : Prop := ∃ W, firstWord h = some W
def initial : List Ev := [.commit 0 0 (fun _ => [])]

theorem initial_word : hasWord initial := ⟨_,rfl⟩

def goodS (s : Stack) (sp : KClaim E2 × KClaim E2) :=
  KBB.SpongeClaimsB 12 25 (SPB.colOfB (unpackStack32 s)) (SPB.yOfB (unpackStack32 s)) sp

def goodT (i : ProgB.InstB) (s : Stack) :=
  PhB.TStackB i.Ti0 i.Ti1 i.pwA i.pwB i.acc s

def sponge (i : ProgB.InstB) (s : Stack) :
    Spec SPB.spongeBodyB (fun h => hasWord h ∧ ¬ GoodPB i s)
      (fun sp h => (KBB.SpongeShapeB 12 sp ∧ ¬ (goodS s sp ∧ goodT i s)) ∧ hasWord h)
      Params17BS.εIB_enn 0 0 :=
  ((SPB.spongeDoomB (fun _ => (Set.univ : Set Unit)) (fun _ _ _ => rfl)
    (fun _ => by simp) (fun _ => s) (fun _ => goodT i s)).frame hasWord
      (fun _ l _ ⟨_,hw⟩ => ⟨_,firstWord_append hw l⟩)).mono
    (fun _ hp => ⟨fun _ _ => hp.2,hp.1⟩)
    (fun _ _ hp => ⟨⟨hp.1.1,hp.1.2 () (Set.mem_univ _)⟩,hp.2⟩)
    Params17BS.eps25_le_εIB le_rfl le_rfl

def checkT (i : ProgB.InstB) (s : Stack) (o : PhB.OutB) :=
  ∀ c ∈ tyOf i o, c.Holds 21 s

def checkW (s : Stack) (o : PhB.OutB) :=
  PhB.wBitTrue s o.ry o.c0 o.c1 = o.wEval

def typed (i : ProgB.InstB) (hs : PhB.StaticB i.Ti0 i.Ti1 i.acc)
    (s : Stack) (sp : KClaim E2 × KClaim E2) :
    Spec (PhB.typedProgB i.Ti0 i.Ti1 i.pwA i.pwB i.acc)
      (fun h => (KBB.SpongeShapeB 12 sp ∧ ¬ (goodS s sp ∧ goodT i s)) ∧ hasWord h)
      (fun o _ => (o.ry.length = Lvm.Typed.yVars ∧
        ¬ (checkW s o ∧ checkT i s o ∧ goodS s sp)) ∧ ∀ c ∈ tyOf i o, c.Multiaffine 21)
      Params17BS.εIB_enn 0 0 :=
  ((PhB.typedDoomB i.Ti0 i.Ti1 i.pwA i.pwB i.acc hs (fun _ => {s})
    (fun _ => goodS s sp) hasWord (fun _ _ _ => rfl)
    (fun _ _ => Set.subsingleton_singleton) (fun _ h => h)).retInv
    (fun o => ∀ c ∈ tyOf i o, c.Multiaffine 21)
    (PhB.typedProgB_ma i.Ti0 i.Ti1 i.pwA i.pwB i.acc).ret).mono
    (fun _ hp => ⟨hp.2,fun t ht ⟨hT,hS⟩ => hp.1.2 ⟨hS,(show t = s from ht) ▸ hT⟩⟩)
    (fun _ _ hp => ⟨⟨hp.1.1,hp.1.2 s (Set.mem_singleton _)⟩,hp.2⟩)
    Params17BS.eps25_le_εIB le_rfl le_rfl

end
end Packed674.BEEP.Grid

end ScopePackedBEEPGridSteps

section ScopePackedExtCascadeTask

namespace Packed674.Machine.Cascade
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Recovery
open scoped Classical
noncomputable section
set_option maxRecDepth 5000

variable {c : Digest} {π : Proof} {L : Log}


set_option autoImplicit false
set_option maxHeartbeats 550000

def decodeLayer (k : Fin 3) := XIR.seq (load probe restore k) (Decoder.columns k)

def Task (k : Fin 3) (r : Reader c π L) (d : BEEP.Inputs) (v : Wire.State)
    (b : BEEP.Block) (W : BEEP.Weight) (P : E2[X]) (req : BEEP.Request) : Prop :=
  BEEP.Settled L k v b W P req →
  ∀ s : St, X.Inv s.M → Staged k r v.1.1 s.M → Points k L s.M →
    Tables k b.challenges P s.M →
    let t := semXIR (crTape c π L) (decodeLayer k) s
    BEEP.Obtained d k v b W t ∧ Retains s.M t.M

theorem task_of_assignments (k : Fin 3) (r : Reader c π L) (d : BEEP.Inputs) (v : Wire.State)
    (b : BEEP.Block) (W : BEEP.Weight) (P : E2[X]) (req : BEEP.Request)
    (raw : d.data k = rawRow k r v.1.1)
    (consistent : ∀ j : Position k, ∀ z, ((tree k).point j.val).runLog L = some z → z = (d.x k j).toNat)
    (hr : ¬ Repeats 16 (d.x k))
    (extra : Finset Nat)
    (small : extra.card ≤ Future.slack (tree k))
    {m : Nat} (plan : Fin m → Future.Plan) (ix : Fin m)
    {vk : Digest} (live : ∀ i, LiveTranscript (Future.book (plan i)) L vk c π)
    (draws : ∀ {poly : Array FE2} {last : Digest} {ps : List Nat}
    {u : Wire.Cursor} {out : Array Sample},
      Wire.Anchored L req.state →
      ((tree k).draw req.state req.nonce).runLog L = some (some (ps,last)) → ps.length = (tree k).draws →
      Wire.Evidence (tree k) v.1.1 L b.challenges poly ps u #[] out →
      (∀ pre a tail, L = (pre ++ [(req.query,a)]) ++ tail →
      pre ≠ [] ∧ (plan ix).issue pre req.query =
        Future.test (tree k) ((sites k (L.take r.cutoff) v.1.1 (d.x k) b.challenges P).image Fin.val ∪ extra))
      ∧ (∀ j : Position k, j.val ∈ ps → j.val ∉ extra → ∀ row,
      (tree k).Opened v.1.1 L j.val row →
      (tree k).Opened v.1.1 (L.take r.cutoff) j.val row ∧ (tree k).Clear r v.1.1 j.val))
    (hidden : ((sites k (L.take r.cutoff) v.1.1 (d.x k) b.challenges P).filter fun j =>
      ((tree k).point j.val).runLog L = none).card ≤ Future.slack (tree k))
    (each : ∀ R ∈ Charts.choices (d.x k), ∃ i : Fin m,
      BEEP.JointAssigned (d.x k) (rawRow k r v.1.1) L (plan i)
        (initialLayer k (d.x k) (rawRow k r v.1.1) W v.2.1.toE2 b.first.data.cs R) b) :

    Task k r d v b W P req := by
  intro settled s inv st points tables
  obtain ⟨hi,fr,deg,cand,decoded⟩ :=
    recover_settled k r v b W P req settled s inv (d.x k) st points consistent hr tables
      extra small plan ix live draws hidden each
  refine ⟨?_,fr⟩
  unfold BEEP.Obtained BEEP.Inputs.message
  rw [raw]
  exact ⟨hi,deg,cand,decoded⟩

end
end Packed674.Machine.Cascade

end ScopePackedExtCascadeTask

section ScopePackedBEEPFrontBound


namespace Packed674.BEEP
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm6.Balanced
open LeanVM.Parameters LeanVM.Protocol.Whir Lvm6.Subfield32.Fast Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7000
open Machine
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Basis
open Machine.Future Wire Lvm.Bip Lvm6.UnifiedPot
open Lvm6.Inner4Ary.Asm (tiPure4 tiLeaf4Copy1)
open Lvm.FS Lvm.Replay

theorem flag_reg (h : V.flagB = true) : regChkB tiPure4 tiLeaf4Copy1 = true := by
  simp only [V.flagB,Bool.and_eq_true] at h
  exact h.1.1.1.1.2

namespace Execution
variable {L : Log} {c : Cursor} {target : FE2} {initial : Digest × Array Packed674.Sample}
    {eq : Equation} {e : Execution}

theorem Run.bound (run : e.Run L c target initial eq) {x : Hdr} {pi : ByteArray} {tr : List NV}
    {dot : Dot7} (flag : V.flagB = true)
    (read : Front.frontClaim x pi tr = some ((target,dot),[]))
    (test : (projectWith dot eq == eq.required) = true) :
    ∃ cl : FClaim, frontWitness x pi tr = some ((cl,dot),[]) ∧ cl.v = target ∧ DotAgrees dot cl ∧ Ring.Claim.Mle 21 cl.dec ∧
      Ignores 15 (frontWeight (frontWord cl) eq.lambda.toE2) ∧
      projected e.first.block (frontWeight (frontWord cl) eq.lambda.toE2)
        (baseView e.middle.block e.last e.poly) = eq.required.toE2 := by
  obtain ⟨cl,captured,val,ok,mle⟩ := witness_observes x (flag_reg flag) pi tr [] target dot read
  exact ⟨cl,captured,val,ok,mle,front_ignores _ _,run.front ok mle test⟩

end Execution
end
end Packed674.BEEP

end ScopePackedBEEPFrontBound

section ScopePackedBEEPPureCascade




namespace Packed674.BEEP
open LeanVM.Protocol.Whir
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Recovery
open Machine Wire Machine.Future
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

theorem packed_degree (k : Fin 3) (lo hi : Nat → E2) :
    (polynomial k lo hi).natDegree ≤ Recovery.degree k := by
  have large : RowFold.terms k ≤ Recovery.degree k+1 := by fin_cases k <;> decide
  exact Nat.le_of_lt_succ ((Basis.expanded_degree k (fullInput k lo hi)).trans_le large)

def PureObtained (d : Inputs) (k : Fin 3) (s : Wire.State) (b : Block) (W : Weight) :=
  let T := d.message k b
  DegLE (Recovery.degree k) T ∧ Candidate k (d.x k) (d.data k) W s.2.1.toE2 b.first.data.cs T

def PureRecover (d : Inputs) (L : Log) (k : Fin 3) (s : Wire.State) (b : Block)
    (W : Weight) (P : E2[X]) (req : Request) :=
  Settled L k s b W P req → P.natDegree ≤ Recovery.degree k → PureObtained d k s b W

namespace Execution
variable {L : Log} {c : Cursor} {target : FE2} {initial : Digest × Array Packed674.Sample}
    {eq : Equation} {e : Execution} {W : Weight}

theorem Run.pure_cascade (h : e.Run L c target initial eq) (d : Inputs)
    (hw : Ignores 15 W)
    (front : projected e.first.block W (baseView e.middle.block e.last e.poly) = eq.required.toE2)
    (clean : ¬FullBad L) (p₁ p₀ : Plan)
    (live₁ : (book p₁ L).failed = false) (live₀ : (book p₀ L).failed = false)
    (assign₁ : (groupSeg e.middle.groupStart e.j).Assigned L p₁ (9+(tree 1).draws)
      (e.middle.event 1 2 (d.message 2 e.last) (e.middleWeight W)))
    (assign₀ : (groupSeg e.first.groupStart e.i).Assigned L p₀ (9+(tree 0).draws)
      (e.first.event 0 1 (d.message 1 e.middle.block) W))
    (recover₂ : PureRecover d L 2 e.b e.last (e.finalWeight W) (terminalPoly e.poly) e.request)
    (recover₁ : PureRecover d L 1 e.a e.middle.block (e.middleWeight W)
        (e.middle.result 1 2 (d.message 2 e.last)) e.middle.request)
    (recover₀ : PureRecover d L 0 (e.start target initial eq) e.first.block W
        (e.first.result 0 1 (d.message 1 e.middle.block)) e.first.request) :
    PureObtained d 0 (e.start target initial eq) e.first.block W := by
  have deg : (terminalPoly e.poly).natDegree ≤ Recovery.degree 2 := by
    rw [← polynomial_last (fun _ => 0) e.poly]
    exact packed_degree _ _ _
  have two := recover₂ (h.settle_last front) deg
  have one := recover₁ (h.settle_middle _ p₁ clean live₁ assign₁ two.2.1) (packed_degree _ _ _)
  exact recover₀ (h.settle_first hw _ p₀ clean live₀ assign₀ one.2.1) (packed_degree _ _ _)

open Lvm6.V Basis
theorem Run.pure_stack (h : e.Run L c target initial eq) (d : Inputs)
    {cl : FClaim} (val : cl.v = target) {plan : Plan}
    (clean : ¬FullBad L) (live : (book plan L).failed = false)
    (assigned : (groupSeg e.u e.v).Assigned L plan 4
      (mixLoss (d.message 0 e.first.block) (frontWord cl) target.toE2 e.answers))
    (out : PureObtained d 0 (e.start target initial eq) e.first.block
      (frontWeight (frontWord cl) eq.lambda.toE2)) :
    Ring.Claim.Holds 21 cl.dec
      (fun u => stackOf (stackPacked (d.message 0 e.first.block)) (bitsToNat u)) :=
  h.stack val clean live _ assigned out.2.1

end Execution
end
end Packed674.BEEP

end ScopePackedBEEPPureCascade

section ScopePackedBEEPGridMass



-- The field-vector escape argument follows #901 BalancedProof7.
namespace Packed674.BEEP.Grid
open RecursionFast Lvm Lvm.FS Lvm.Replay LeanVM.Parameters Lvm6 Lvm6.Balanced Lvm6.V Finset
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.EndToEnd.Front
open Lvm6.Balanced.Adaptive (density)
open Packed674.Machine.Future (Draw)
open scoped NNReal ENNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 10000
noncomputable section

def phaseSamples {n : Nat} (x : Fin n → E) := (List.ofFn x).map Ev.sample

theorem samples_cons {n : Nat} (d : E) (x : Fin n → E) :
    phaseSamples (Fin.cons (α := fun _ => E) d x) = .sample d :: phaseSamples x := by
  simp only [phaseSamples,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,List.map_cons]

theorem phase_section {n : Nat} (A : Finset (Fin (n+1) → E)) :
    ∑ d : E, (univ.filter fun y : Fin n → E =>
        Fin.cons (α := fun _ => E) d y ∈ A).card = A.card := by
  let e : (E × (Fin n → E)) ≃ (Fin (n+1) → E) := Fin.consEquiv (fun _ => E)
  let f := fun x : Fin (n+1) → E => if x ∈ A then 1 else 0
  have eq := Fintype.sum_equiv e (fun x => f (e x)) f (fun _ => rfl)
  rw [Fintype.sum_prod_type] at eq
  simpa only [e,f,← sum_filter,sum_const,smul_eq_mul,mul_one,
    filter_mem_eq_inter,univ_inter,Fin.consEquiv,Equiv.coe_fn_mk] using eq

variable {α : Type} {P : VerifierProgram α} {pre : List Ev → Prop}
    {post : α → List Ev → Prop} {ε L T : ℝ≥0∞}
    (S : Spec P pre post ε L T)

def phaseFails (h : List Ev) (n : Nat) : Finset (Fin n → E) :=
  univ.filter fun x => P.after (h ++ phaseSamples x) ≠ none ∧
    S.V initial (h ++ phaseSamples x) = 1

theorem phase_mass (n : Nat) (h : List Ev) (hr : P.Reach initial h) :
    (Fintype.card E : ℝ≥0∞)⁻¹ ^ n * ((phaseFails S h n).card : ℝ≥0∞) ≤ S.V initial h := by
  induction n generalizing h with
  | zero =>
    by_cases hv : S.V initial h = 1
    · rw [hv,pow_zero,one_mul]
      exact_mod_cast (card_le_univ (phaseFails S h 0)).trans (by simp [Fintype.card_fun])
    · simp [phaseFails,phaseSamples,hv]
  | succ n ih =>
    rw [← phase_section (phaseFails S h (n+1)),Nat.cast_sum,pow_succ',mul_assoc,Finset.mul_sum]
    by_cases hs : ∃ k, P.after h = some (.sample k)
    · obtain ⟨k,hk⟩ := hs
      refine le_trans (mul_le_mul_right ?_ _) (S.sample hr hk)
      apply sum_le_sum
      intro c _
      have eq : (univ.filter fun y : Fin n → E =>
          Fin.cons (α := fun _ => E) c y ∈ phaseFails S h (n+1)) =
          phaseFails S (h ++ [.sample c]) n := by
        ext y
        simp only [phaseFails,mem_filter,mem_univ,true_and,samples_cons,List.append_assoc,
          List.singleton_append]
      rw [eq]
      exact ih _ (.sample c hr hk)
    · have empty (c : E) : (univ.filter fun y : Fin n → E =>
          Fin.cons (α := fun _ => E) c y ∈ phaseFails S h (n+1)) = ∅ := by
        ext y
        simp only [phaseFails,mem_filter,mem_univ,true_and,samples_cons,VerifierProgram.after_append]
        cases he : P.after h with
        | none => simp
        | some q =>
          cases q <;> first | exact (hs ⟨_,he⟩).elim | simp [VerifierProgram.after]
      simp only [empty,card_empty,Nat.cast_zero,mul_zero,sum_const_zero,zero_le]
abbrev PhasePadding := Fin 8 → Fin UInt8.size

/-- Only the last eight bytes are independent padding for a full
cubic challenge. Its third limb includes the wire grinding word. -/
def phaseSplit (n : Nat) : Draw n ≃ (Fin n → E) × (Fin n → PhasePadding) :=
  Equiv.ofBijective (fun d => (chalOf ∘ d,fun i => (fun j : Fin 8 => ((d i)[24 + j.val]'(by omega)).toFin))) (by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · intro a b h
      obtain ⟨hc,ht⟩ := Prod.mk.inj h
      funext i
      exact chalOf_injective (Prod.ext (congrFun hc i) (congrFun ht i))
    · have h : Fintype.card Digest = Fintype.card E * Fintype.card PhasePadding := by
        rw [fintype_card_digest,LeanVM.Protocol.card_E]
        simp only [PhasePadding,Fintype.card_fun,Fintype.card_fin]
        decide +kernel
      rw [Fintype.card_prod,Fintype.card_fun (α := Fin n) (β := Digest),
        Fintype.card_fun (α := Fin n) (β := E),
        Fintype.card_fun (α := Fin n) (β := PhasePadding),h,mul_pow])

variable {n : Nat}

def phaseDraw (A : Finset (Fin n → E)) : Finset (Draw n) :=
  univ.filter fun d => chalOf ∘ d ∈ A

/-- Any event on the entire phase challenge vector has exactly the same
density under independent digest draws. -/
theorem phase_density (A : Finset (Fin n → E)) :
    density (phaseDraw A) = density A := by
  let pad := (univ : Finset (Fin n → PhasePadding))
  let e := Equiv.subtypeEquiv (phaseSplit n) (p := fun d => d ∈ phaseDraw A)
    (q := fun x => x ∈ A ×ˢ pad) (by
      intro d
      simp only [phaseDraw,mem_filter,mem_product,pad,mem_univ,true_and,and_true] <;> rfl)
  have size : (phaseDraw A).card = A.card * Fintype.card (Fin n → PhasePadding) := by
    rw [← Fintype.card_coe,Fintype.card_congr e,Fintype.card_coe,card_product,card_univ]
  rw [density,density,size,Fintype.card_congr (phaseSplit n),Fintype.card_prod,
    Nat.cast_mul,Nat.cast_mul,mul_div_mul_right _ _ (by exact_mod_cast Fintype.card_ne_zero)]

theorem phase_density_ennreal (A : Finset (Fin n → E)) :
    (density (phaseDraw A) : ENNReal) =
      (Fintype.card E : ENNReal)⁻¹ ^ n * (A.card : ENNReal) := by
  have hn : (Fintype.card (Fin n → E) : ℝ≥0) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [phase_density,density,ENNReal.coe_div hn,ENNReal.coe_natCast,ENNReal.coe_natCast,
    Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,div_eq_mul_inv,mul_comm,ENNReal.inv_pow]


end
end Packed674.BEEP.Grid

end ScopePackedBEEPGridMass

section ScopePackedBEEPGridSpec


namespace Packed674.BEEP.Grid
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Subfield32.Snd Lvm6.Tower32
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000

def frob (i : ProgB.InstB) (s : Stack) (low : IsLowB s)
    (sp : KClaim E2 × KClaim E2) (hsp : KBB.SpongeShapeB 12 sp)
    (o : PhB.OutB) (hry : o.ry.length = Lvm.Typed.yVars) :
    Spec (ProgB.frobEndB sp o)
      (fun _ => (o.ry.length = Lvm.Typed.yVars ∧
        ¬ (checkW s o ∧ checkT i s o ∧ goodS s sp)) ∧ ∀ c ∈ tyOf i o, c.Multiaffine 21)
      (fun fb _ => (¬ (fb.Holds 21 s ∧ checkT i s o)) ∧ fb.Multiaffine 21)
      Params17BS.εIB_enn 0 0 :=
  ((frobEndSpecB (C := fun _ => (Set.univ : Set Unit)) (fun _ _ _ => rfl)
    (fun _ => by simp) sp hsp o hry (fun _ => s) (fun _ => checkT i s o)
    (fun _ _ => low)).retInv (fun fb => fb.Multiaffine 21) (frobEndB_ma sp o).ret).mono
    (fun _ hp _ _ ⟨⟨h0,h1,hw⟩,ht⟩ => hp.1.2 ⟨hw,ht,h0.symm,h1.symm⟩)
    (fun _ _ hp => ⟨hp.1 () (Set.mem_univ _),hp.2⟩)
    Params17BS.eps25_le_εIB le_rfl le_rfl

def ringStep (i : ProgB.InstB) (s : Stack) (low : IsLowB s)
    (o : PhB.OutB) (ma : ∀ c ∈ tyOf i o, c.Multiaffine 21)
    (fb : FrobBundle32) (ok : fb.Multiaffine 21) :
    Spec (ProgB.ringPhaseB P17B fb (tyOf i o))
      (fun _ => (¬ (fb.Holds 21 s ∧ checkT i s o)) ∧ fb.Multiaffine 21)
      (fun out _ => ¬ out.Holds 21 s) Params17BS.εIB_enn 0 0 :=
  (ringSpecBH P17B fb (tyOf i o) (by exact (show 2 ≤ 4 by decide)) ok ma
    (fun _ => {s}) (fun _ => True) (fun _ _ _ => rfl)
    (fun _ _ => ⟨Set.finite_singleton _,by rw [Set.ncard_singleton]; exact (show 1 ≤ 2527 by decide)⟩)).some.mono
    (fun _ hp => ⟨trivial,fun t ht ⟨hb,_⟩ => hp.1 ((show t = s from ht) ▸ hb)⟩)
    (fun _ _ hp hx => hp.2 s (Set.mem_singleton _) ⟨hx,fun j => low _ j.isLt⟩)
    le_rfl le_rfl le_rfl

def gridSpec (x : Hdr) (s : Stack) (low : IsLowB s)
    (hs : PhB.StaticB (iBdep x).Ti0 (iBdep x).Ti1 (iBdep x).acc) :
    Spec (frontProgram x)
      (fun h => hasWord h ∧ ¬ GoodPB (iBdep x) s)
      (fun out _ => ¬ out.Holds 21 s) Params17BS.εIB_enn 0 0 :=
  (sponge (iBdep x) s).bind' fun sp =>
  if hsp : KBB.SpongeShapeB 12 sp then
  (typed (iBdep x) hs s sp).bind' fun o =>
  if hty : o.ry.length = Lvm.Typed.yVars ∧ ∀ c ∈ tyOf (iBdep x) o, c.Multiaffine 21 then
  (frob (iBdep x) s low sp hsp o hty.1).bind' fun fb =>
  if hfb : fb.Multiaffine 21 then
    ringStep (iBdep x) s low o hty.2 fb hfb
  else Spec.dead.mono (fun _ hp => hfb hp.2) (fun _ _ h => h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp => hty ⟨hp.1.1,hp.2⟩) (fun _ _ h => h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp => hsp hp.1.1) (fun _ _ h => h) le_rfl le_rfl le_rfl

end
end Packed674.BEEP.Grid

end ScopePackedBEEPGridSpec

section ScopePackedExtCascadeStep

namespace Packed674.Machine.Cascade
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Recovery
open scoped Classical
noncomputable section
set_option maxRecDepth 5000

variable {c : Digest} {π : Proof} {L : Log}


set_option autoImplicit false
set_option maxHeartbeats 550000

open RowFold
variable {k : Fin 3} {r u : Reader c π L} {e : BEEP.Execution} {d : BEEP.Inputs}
    {v : Wire.State} {b : BEEP.Block} {W : BEEP.Weight} {P : E2[X]} {req : BEEP.Request}

def body (k : Fin 3) := XIR.seq (stageInputs k) (.seq (rebuild k) (decodeLayer k))
def nextLayer (k : Fin 3) := XIR.seq (DomainLog.scan k.val) (body k)

theorem Task.after_build {s t : St} {p : Array FE2} (task : Task k u d v b W P req)
    (settled : BEEP.Settled L k v b W P req) (a : Loaded k r e u v.1.1 p s.M)
    (inv : X.Inv t.M) (sz : t.M.size = s.M.size) (tb : Tables k b.challenges P t.M)
    (fr : ∀ z, regs ≤ z → (z < RowFold.coeffBase ∨ 2^33+2^30 ≤ z) → rd t.M z = rd s.M z) :
    let w := semXIR (crTape c π L) (decodeLayer k) t
    BEEP.Obtained d k v b W w ∧ Carry k.val k.val r e w.M := by
  have far : 2^33+2^30 ≤ XB.mem6B := by decide
  have st := a.staged.keep sz fun z hr ha => fr z hr (by omega)
  have f : InitFrame s.M t.M := fun z hl hu =>
    fr z (le_trans (by decide) hl) (.inl (lt_of_lt_of_le hu (by decide)))
  have carry : Carry k.val k.val r e t.M := a.carry.keep le_rfl le_rfl sz fun z hz => by
    obtain ⟨hr,ha,_⟩ := hz.bounds k.isLt.le k.isLt.le
    exact fr z hr (by omega)
  obtain ⟨got,frame⟩ := task settled t inv st (fun j => (f.points k j).trans (a.points j)) tb
  exact ⟨got,carry.retain (size_sem ..) frame⟩

theorem last {j : Fin L.length} (bytes : RootBytes 2 π e.b.1.1) (high : HighBytes 2 π e.poly)
    (entry : RootEntry (tree 2) L e.b.1.1 j) (bound : j.val < r.cutoff)
    (task : Task 2 (prefixReader r j entry.successor) d e.b e.last W (BEEP.terminalPoly e.poly) e.request)
    (settled : BEEP.Settled L 2 e.b e.last W (BEEP.terminalPoly e.poly) e.request)
    (s : St) (inv : X.Inv s.M) (a : Start 2 r e s.M) :
    let t := semXIR (crTape c π L) (body 2) s
    BEEP.Obtained d 2 e.b e.last W t ∧ Carry 2 2 r e t.M := by
  let I := crTape c π L
  let x := semXIR I (stageInputs 2) s
  let y := semXIR I (build 2) x
  obtain ⟨ix,loaded,_⟩ := read_layer bytes high entry bound s inv a
  obtain ⟨iy,tb,fr⟩ := rebuild_last e I x ix loaded.carry.mem loaded.carry.last loaded.high
  have h := task.after_build (s := x) (t := y) settled loaded iy (size_sem ..) tb
    (fun z hz h => fr z hz (by omega))
  exact h

theorem early {l : Fin 3} (next : k.val+1 = l.val) (block : BEEP.Early)
    (T : Tup E2 4) {j : Fin L.length} (bytes : RootBytes k π v.1.1)
    (high : HighBytes k π block.tail) (entry : RootEntry (tree k) L v.1.1 j) (bound : j.val < r.cutoff)
    (ch : ∀ M, Carry k.val k.val r e M → Challenges k block.block.challenges M)
    (task : Task k (prefixReader r j entry.successor) d v block.block W (block.result k l T) block.request)
    (settled : BEEP.Settled L k v block.block W (block.result k l T) block.request)
    (s : St) (inv : X.Inv s.M) (a : Carry l.val l.val r e s.M)
    (deg : DegLE (Recovery.degree l) T) (atMem : DecodedAt l T s.M) (hp : π.size < 2^64) :
    let t := semXIR (crTape c π L) (nextLayer k) s
    BEEP.Obtained d k v block.block W t ∧ Carry k.val k.val r e t.M := by
  let I := crTape c π L
  let x := semXIR I (DomainLog.scan k.val) s
  let y := semXIR I (stageInputs k) x
  let z := semXIR I (.seq (lower l) (build k)) y
  have arr : Carry (k.val+1) (k.val+1) r e s.M := by rw [next]; exact a
  obtain ⟨ix,st,fx⟩ := scan_layer k s inv hp arr
  obtain ⟨iy,loaded,fy⟩ := read_layer bytes high entry bound x ix st
  obtain ⟨iz,tb,fr⟩ := rebuild_after_lower k l next block T I y iy loaded.carry.mem deg
    (fy.decoded (fx.decoded atMem)) (ch _ loaded.carry) loaded.high
  have hr : rebuild k = .seq (lower l) (build k) := by
    fin_cases k <;> fin_cases l <;> first | rfl | (revert next; decide)
  simp only [nextLayer,body,semXIR_seq,hr]
  exact task.after_build (s := y) (t := z) settled loaded iz (size_sem ..) tb fr

end
end Packed674.Machine.Cascade

end ScopePackedExtCascadeStep

section ScopePackedHistoryClaim



namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.V Lvm6.CompactB Lvm6.Balanced
open Lvm6.Subfield32.Fast
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
open scoped Classical

variable {v w π ρ front other : Proof} {p q : Nat} {t L R : Log} {s d : Digest}

theorem Trail.seen (a : Trail L v t p s) {i : Nat} (hi : i < p) {x : Digest}
    (h : At L v (i+1) x) : Seen t x := by
  obtain ⟨z,u,g,hz⟩ := a.data i hi
  have eq : u = x := Option.some.inj (hz.symm.trans h.answer)
  subst u
  exact ⟨_,List.mem_reverse.mp (List.mem_iff_getElem?.mpr ⟨i,g⟩)⟩

structure FrontData (t : Log) (p : Nat) (cl : FClaim) : Prop where
  source : ∃ (L : Log) (v π front : Proof) (s : Digest) (u : Wire.Cursor) (last : NS) (dot : Dot7),
    Trail L v t p s ∧ View π front v ∧ (∃ q, History L q t) ∧ ¬ FullBad L ∧
    At L v 32 u.st ∧ u.pending = π.extract 6264 6360 ∧ At L v 213 last.st ∧
    (∀ k : NS → OProg Bool, (k last).runLog L = some true →
      (driveN front [] Front.schedule (Front.startState u) k).runLog L = some true) ∧
    BEEP.frontWitness (hdrView P17B (hdrBytesB front)) front last.acc.reverse = some ((cl,dot),[])

theorem FrontData.unique {x y : FClaim} (a : FrontData t p x) (b : FrontData t p y)
    (hi : 213 ≤ p) : x = y := by
  obtain ⟨L,v,π,front,s,u,last,dot,tr,view,⟨q,h⟩,clean,initialFact,buf,stop,drive,read⟩ := a.source
  obtain ⟨R,w,ρ,other,d,j,z,dt,ts,vs,⟨r,g⟩,ok,start,bj,fin,drv,res⟩ := b.source
  have same := tr.front_eq ts view vs hi
  subst other
  have seed := tr.state ts (by omega) initialFact start
  have pre := tr.prefix ts 213 hi (by decide)
  rw [schedule_fit.mix] at pre
  change v.extract 0 7392 = w.extract 0 7392 at pre
  have msg : u.pending = j.pending := by
    rw [buf,bj,← view.seed 6264 6360 (by decide) (by decide) (by decide),
      ← vs.seed 6264 6360 (by decide) (by decide) (by decide)]
    have eq := congrArg (fun z : Proof => z.extract 880 976) pre
    simpa only [ByteArray.extract_extract,Nat.zero_add,Nat.min_eq_right (by decide : 976 ≤ 7392),
      Nat.min_eq_left (by decide : 976 ≤ 7392)] using eq
  have beginEq : Front.startState u = Front.startState j := by rw [Front.startState,Front.startState,seed,msg]
  have left := (Front.drive_replay front h clean (tr.seen hi stop) drive).2
  have right := (Front.drive_replay front g ok (ts.seen hi fin) drv).2
  let k := fun z : NS => OProg.ret (decide (z = last))
  have eq := left k
  rw [beginEq,right] at eq
  simp [k,OProg.runLog] at eq
  subst z
  rw [read,Option.some.injEq,Prod.mk.injEq,Prod.mk.injEq] at res
  exact res.1.1

end Packed674.Machine.Chain

end ScopePackedHistoryClaim

section ScopePackedBEEPGridTest



namespace Packed674.BEEP.Grid
open RecursionFast Lvm Lvm.FS LeanVM.Parameters Lvm6 Lvm6.Balanced Finset
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.EndToEnd.Front Adaptive Machine Machine.Future
open Lvm6.Inner4Ary.Whir4Ext
open scoped NNReal ENNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 10000
noncomputable section

variable {α : Type} {P : VerifierProgram α} {pre : List Ev → Prop}
    {post : α → List Ev → Prop} (S : Spec P pre post Params17BS.εIB_enn 0 0)
    (h : List Ev) (n : Nat)

def window : Finset (Draw (n+1)) :=
  if P.Reach initial h ∧ S.V initial h ≤ Params17BS.εIB_enn then
    phaseDraw (phaseFails S h (n+1)) else ∅

theorem window_rate : density (window S h n) ≤ ε4_nn := by
  unfold window
  split
  next ok =>
    apply ENNReal.coe_le_coe.mp
    rw [phase_density_ennreal]
    exact (phase_mass S _ _ ok.1).trans (ok.2.trans_eq Params17BS.εIB_coe.symm)
  next => simp [density]

def sampleTest : Test where
  run := vector (window S h n)
  away := fun a => follow_away _ a
  cost := by
    intro L q quiet
    apply Issued.bounded quiet
    apply le_of_mul_le_mul_right _ (show (0:ℝ≥0) < (2^256)^n by positivity)
    rw [vector_mass]
    have rate := window_rate S h n
    rw [density,Fintype.card_fun,Fintype.card_fin,fintype_card_digest,
      Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,pow_succ',div_le_iff₀ (by positivity)] at rate
    rwa [mul_assoc]

end
end Packed674.BEEP.Grid

end ScopePackedBEEPGridTest

section ScopePackedHistoryPlan




namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm6 Lvm6.Balanced
open Adaptive.DensePruning PackedTable Table
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

def seedIndex : Fin 3 → Nat := ![2,231,284]
def blockIndex : Fin 3 → Nat := ![214,267,319]
def drawIndex : Fin 3 → Nat := ![262,315,337]
def mixIndex : Fin 3 → Nat := ![213,266,318]

inductive Charge where
  | seed (k : Fin 3)
  | mix (k : Fin 3)
  | fold (k : Fin 3) (j : Fin 4)
  | draw (k : Fin 3)
  deriving DecidableEq

def Charge.index : Charge → Nat
  | .seed k => seedIndex k
  | .mix k => mixIndex k
  | .fold k j => blockIndex k + BEEP.roundStart j
  | .draw k => drawIndex k

theorem Charge.injective : Function.Injective Charge.index := by
  intro a b eq
  cases a <;> cases b <;> revert eq <;> decide +revert

variable (u : Assignment keys)
structure Routing where
  feed : ∀ k, BEEP.Feed (coordinates u k) 4
  mix : Fin 3 → Dispatch
  draw : Fin 3 → Dispatch
  grid : Dispatch := fun _ _ _ => Test.skip

variable {u} (r : Routing u) (i : Fin (maskLimit u))
def Routing.atCharge : Charge → Dispatch
  | .seed _ => jointSeedPlan u i
  | .mix k => r.mix k
  | .fold k j => BEEP.foldTest (coordinates u k) (r.feed k) j
  | .draw k => r.draw k

def Routing.issue : Dispatch := fun pre q t =>
  if h : ∃ a : Charge, a.index = t.length then r.atCharge i h.choose pre q t else r.grid pre q t

theorem Routing.hit (a : Charge) (pre : Log) (q : ByteArray) (t : Log) (len : t.length = a.index) :
    r.issue i pre q t = r.atCharge i a pre q t := by
  have ex : ∃ b : Charge, b.index = t.length := ⟨a,len.symm⟩
  rw [Routing.issue,dite_eq_left ex,Charge.injective (ex.choose_spec.trans len)]

theorem Routing.posts (k : Fin 3) :
    BEEP.Posts (coordinates u k) (r.feed k) (r.issue i) (blockIndex k) :=
  fun j pre q t len => r.hit i (.fold k j) pre q t len

end
end Packed674.Machine

end ScopePackedHistoryPlan

section ScopePackedExtCandidate




namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced RowFold Adaptive.DensePruning PackedTable Table
open scoped NNReal Classical
set_option maxRecDepth 7000

def packedProgram := terminalProgram chainStage

theorem packed_resources : TerminalOk packedProgram ∧ sizeIR packedProgram ≤ 793000 := by
  obtain ⟨sf,hq,sz,cost⟩ := chainStage_static
  exact terminalProgram_ok chainStage sf hq (sz.trans (by decide)) fun t =>
    (cost t).trans (by omega)

abbrev Policies := ∀ u : Assignment keys, Fin (maskLimit u) → Routing u
noncomputable def policies (r : Policies) : Plans :=
  plansOf (fun u i => demands ((r u i).issue i))

theorem certificate_of_routing
    (off : Log → Prop)
    (small : ∀ (G : OProg (Digest × Proof)) (n : Nat), (∀ H, (G.queries H).length ≤ n) → n ≤ logCap →
      prob (fun _ L => off L) G [] ≤ (n : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 141)
    (r : Digest → Policies)
    (recover : ∀ vk, MaskRecovery off packedProgram (policies (r vk)) vk) :
    CertificateR XB.declared6B (candidate packedProgram) := by
  exact certificate_of_ks _ packed_resources.1 packed_resources.2 fun vk =>
    mask_ks (load_budget small) _ vk (Plans.law (policies (r vk))
      (plans_separate (fun u i => demands ((r vk u i).issue i)))) (recover vk).extract

end Packed674.Machine

end ScopePackedExtCandidate

section ScopePackedHistoryPacket



namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.V Lvm6.CompactB Lvm6.Balanced
open Lvm6.Subfield32.Fast
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 7000
open scoped Classical

structure Packet where
  front : Proof
  st : Digest
  u : Wire.Cursor
  last : NS
  initial : Digest × Array Packed674.Sample
  cl : FClaim
  dot : Dot7
  eq : Equation
  exec : BEEP.Execution

namespace Packet
variable (a : Packet)
def tape (π : Proof) := Chain.virtual π a.front
noncomputable def weight := BEEP.frontWeight (BEEP.frontWord a.cl) a.eq.lambda.toE2
noncomputable def start := a.exec.start a.cl.v a.initial a.eq

structure Valid (L : Log) (π : Proof) : Prop where
  clean : ¬FullBad L
  expanded : Front.expand π = some a.front
  layout : InputLayout π a.initial a.exec
  view : Chain.View π a.front (a.tape π)
  ver : (Chain.piece (a.tape π) (Chain.span 1)).data.getD 7 0 = 3
  anchor : Chain.At L (a.tape π) 2 a.st
  anchored : Wire.Anchored L a.st
  seed : Wire.Success L (Wire.seed .first) {pi := π,st := a.st,k := Front.packedSize} a.initial a.u
  pin : a.exec.first.block.seed.query = Wire.seedQuery {pi := π,st := a.st,k := Front.packedSize}
  samples : a.initial.2 = BEEP.seedSamples a.exec.first.block.seed.draw a.u.pending
  before : Chain.At L (a.tape π) 32 a.u.st
  pending : a.u.pending = π.extract 6264 6360
  drive : ∀ k : NS → OProg Bool, (k a.last).runLog L = some true →
    (driveN a.front [] Front.schedule (Front.startState a.u) k).runLog L = some true
  stop : a.last.off = a.front.size
  empty : a.last.buf.isEmpty = true
  frontClaim : BEEP.frontWitness (hdrView P17B (hdrBytesB a.front)) a.front a.last.acc.reverse =
    some ((a.cl,a.dot),[])
  atMix : Chain.At L (a.tape π) 213 a.last.st
  run : a.exec.Run L {a.u with st := a.last.st,pending := a.last.buf} a.cl.v a.initial a.eq
  hist : Chain.HistoryAt L (a.tape π) π a.exec
  projected : BEEP.projected a.exec.first.block a.weight
    (BEEP.baseView a.exec.middle.block a.exec.last a.exec.poly) = a.eq.required.toE2

variable {a} {L : Log} {π : Proof}
theorem Valid.frontData (h : a.Valid L π) {p : Nat} {s : Digest} {q : ByteArray} {t : Log}
    (tr : Chain.Trail L (a.tape π) t p s) (hist : History L q t) :
    Chain.FrontData t p a.cl :=
  ⟨L,_,π,a.front,s,a.u,a.last,a.dot,tr,h.view,⟨q,hist⟩,h.clean,h.before,h.pending,h.atMix,h.drive,h.frontClaim⟩

end Packet

theorem LiveTranscript.packet {book : Log → Ledger} {L : Log} {vk c : Digest} {π : Proof}
    (h : LiveTranscript book L vk c π) : ∃ a : Packet, a.Valid L π := by
  obtain ⟨front,d,st,u,initial,he,hf,hdr,first,second,anchor,seeded,rest⟩ := h.front.start
  obtain ⟨ha,hp,hk,_⟩ := Wire.seed_run seeded anchor
  obtain ⟨last,target,dot,sizes,eq,t,hl,hr,off,buf,claim,op,test⟩ := Front.after_seed rest
  obtain ⟨exec,run,pin,vals⟩ := BEEP.Execution.run ⟨⟨seeded,anchor⟩⟩ (hl ha) op
  obtain ⟨cl,read,rfl,_,_,_,projected⟩ := run.bound h.bits.2.2 claim test
  have layout := input_layout seeded anchor (hl ha) run
  have view := Chain.virtual_view (π := π) (le_trans (by decide) layout.high₂.len) hf
  obtain ⟨mix,hv,start⟩ := Chain.starting view h.unique first second seeded hr buf (hl ha) run
  have head := Chain.at_header (v := Chain.virtual π front) h.unique first (st := st) (by
    change (digestBytes d ++ (Chain.virtual π front).extract 0 840,st) ∈ L
    rwa [view.header]) Chain.schedule_fit.header
  have q : Wire.seedQuery {pi := π,st,k := Front.packedSize} =
      digestBytes st ++ Chain.piece (Chain.virtual π front) (840,40) := by
    simp only [Wire.seedQuery,Front.packedSize,ByteArray.empty_append,ByteArray.extract_append_extract,
      Nat.min_eq_left (by decide : 6224 ≤ 6224+32),Nat.max_eq_right (by decide : 6224+32 ≤ 6224+40)]
    exact congrArg (digestBytes st ++ ·) (view.seed 6224 6264 (by decide) (by decide) (by decide)).symm
  obtain ⟨seed,_,_,pending⟩ := Chain.seed_route seeded _ _ q
  exact ⟨⟨front,st,u,last,initial,cl,dot,eq,exec⟩,h.clean,he,layout,view,view.version hdr,head,anchor,seeded,
    pin,vals,seed _ Chain.schedule_fit.seed head,pending,hr,off,buf,read,mix,run,Chain.history view run hv start,
    projected⟩

end Packed674.Machine

end ScopePackedHistoryPacket

section ScopePackedBEEPSeedOffsets



namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
noncomputable section

def sampleOffset : Fin 3 → Nat := ![6264,7336,13232]
def virtualSamples : Fin 3 → Nat := ![880,8368,14264]

theorem sample_span (k : Fin 3) :
    (span (seedIndex k+30)).1 = virtualSamples k ∧ 96 ≤ (span (seedIndex k+30)).2 := by
  fin_cases k <;> decide +kernel

variable {π v front : Proof} {L t : Log} {m : Nat} {s : Digest} {k : Fin 3}
    {initial : Digest × Array Packed674.Sample} {c u : Wire.Cursor}

attribute [local irreducible] span
theorem View.sample_piece (h : View π front v) (k : Fin 3) :
    (piece v (span (seedIndex k+30))).extract 0 96 =
      π.extract (sampleOffset k) (sampleOffset k + 96) := by
  have fit : virtualSamples k + 96 ≤ v.size := by
    rw [h.size]
    apply le_trans _ h.hp
    fin_cases k <;> decide
  obtain ⟨eq,size⟩ := sample_span k
  rw [piece,eq,ByteArray.extract_extract,Nat.add_zero,Nat.min_eq_left (by omega)]
  fin_cases k
  · exact h.seed 6264 6360 (by decide) (by decide) (by decide)
  · exact h.disk 7336 7432 (by decide) (by decide) (by decide)
  · exact h.disk 13232 13328 (by decide) (by decide) (by decide)

theorem Trail.seed_samples (h : Trail L v t m s) (clean : ¬FullBad L) (view : View π front v)
    (hi : seedIndex k+30 < m) (seed : Seeded L k initial c u) (a : At L v (seedIndex k+30) u.st)
    (buf : u.pending = π.extract (sampleOffset k) (sampleOffset k+96)) :
    Chain.samplesAt t (seedIndex k) = initial.2 :=
  h.samplesAt clean hi seed a ((view.sample_piece k).trans buf.symm)

end
end Packed674.Machine.Chain

end ScopePackedBEEPSeedOffsets

section ScopePackedJointChargePlans



namespace Packed674.Machine
open RecursionFast Lvm.FS Lvm.Bip Lvm6 Lvm6.UnifiedPot Lvm6.Inner4Ary.Whir4Ext
open Lvm6.Balanced.PackedTable Lvm6.Balanced.Table Finset Binding
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 600000
set_option linter.constructorNameAsVariable false
attribute [local irreducible] keys maskLimit risk

variable {L : Log} {q : ByteArray}

theorem merkle_size (h : classify q ≠ none) : q.size = 69 ∨ q.size = 261 := by
  obtain ⟨⟨b,t,d,j,w⟩,eq⟩ := Option.ne_none_iff_exists'.mp h
  exact (classify_bounds eq).2.2.2.2

theorem merkle_quiet (L : Log) (h : classify q ≠ none) : Quiet L q := by
  intro _ _
  apply not_isNode4_of_qTag1
  rcases merkle_size h with e|e <;> rw [qTag,e] <;> decide

theorem merkle_skip (f : Dispatch) (L : Log) (h : classify q ≠ none) (a : Digest) :
    (schedule (demands f)).issue L q a = .done false := by
  change (selectTest (demands f) L q).run a = _
  unfold selectTest chooseTest
  split_ifs with hq ex
  · have eq := ex.choose_spec
    rw [demands,ite_eq_left (merkle_size h)] at eq
    rw [eq]; rfl
  · rfl
  · rfl

theorem merkle_plan (p : Future.Plan) (skip : ∀ a, p.issue L q a = .done false) (ne : L ≠ []) :
    ∑ d : Digest, Future.capital p (L ++ [(q,d)]) = Future.capital p L * 2^256 := by
  simp only [Future.capital,Future.track_add,ite_eq_right ne,skip,
    show ∀ x xs, Future.totalRisk (x::xs) = x.risk + Future.totalRisk xs from
      fun _ _ => by simp [Future.totalRisk],
    Future.risk,Bool.false_eq_true,ite_false,zero_add,Future.total_mean]

theorem merkle_plans (r : Policies) (ne : L ≠ []) (h : classify q ≠ none) :
    ∑ d : Digest, Plans.value (policies r) (L ++ [(q,d)]) = Plans.value (policies r) L * 2^256 := by
  have hk : q ∉ keys := by
    intro hk
    have := Future.key_length hk
    rcases merkle_size h with e|e <;> omega
  have step (u : Assignment keys) : ∑ d : Digest, Plans.funds (policies r) u (L ++ [(q,d)]) =
      Plans.funds (policies r) u L * 2^256 := by
    unfold Plans.funds
    rw [sum_comm,sum_mul]
    apply sum_congr rfl
    intro i _
    exact merkle_plan _ (merkle_skip ((r u i).issue i) L h) ne
  unfold Plans.value
  simp only [complete_other L _ _ hk]
  rw [← sum_div,sum_comm]
  simp only [step,← sum_mul,mul_div_right_comm]

def planDebit (L : Log) (q : ByteArray) : ℝ≥0 :=
  if L = [] then 0 else if classify q = none then (if Quiet L q then maskRate L else 0) else 0

theorem plans_step (r : Policies) (hb : ¬FullBad L) (hf : q ∉ L.map Prod.fst) :
    ∑ d : Digest, Plans.value (policies r) (L ++ [(q,d)]) ≤
      (Plans.value (policies r) L + planDebit L q) * 2^256 := by
  by_cases ne : L = []
  · subst L
    simp only [List.nil_append,Plans.zero _ [(q,_)] (by simp),sum_const_zero]
    exact zero_le
  rw [planDebit,ite_eq_right ne]
  by_cases eq : classify q = none
  · rw [ite_eq_left eq]
    by_cases hq : q ∈ keys
    · have sep : ∀ u i, Future.Separate (policies r u i) :=
        plans_separate (fun u i => demands ((r u i).issue i))
      exact (Plans.reveal _ sep L q hf hq).trans (mul_le_mul_of_nonneg_right le_self_add zero_le)
    · exact Plans.outside _ ne hb hq
  · rw [ite_eq_right eq,add_zero,merkle_plans r ne eq]

end
end Packed674.Machine

end ScopePackedJointChargePlans

section ScopePackedExtCascadeRoots


namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm6 Lvm6.Balanced BEEP Layer Wire
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

variable {L : Log} {π v : Proof} {a : Packet} {p : Nat} {s : Digest}

theorem Chain.At.anchored (h : Chain.At L v (p+1) s) (hp : 0 < p)
    (ver : (Chain.piece v (Chain.span 1)).data.getD 7 0 = 3) : Anchored L s := by
  obtain ⟨d,prev,mem⟩ := h.prev
  have a : Chain.At L v p d := ⟨h.unique,hp,prev⟩
  obtain ⟨_,hist,_⟩ := a.history ver
  exact ⟨_,hist.chain,mem⟩

namespace Cascade
variable {k l : Fin 3} {st z : Wire.State} {b : Block} {c t : Cursor} {ss : Array Packed674.Sample}
    {y : FE2} {poly : Array FE2} {rows : Array Packed674.Sample} {req : Request}

theorem checked (f : Folded L k st c t b ss y) (anchor : Anchored L c.st)
    (auth : Auth L k st.1.1 b poly rows req) :
    Wire.Checked L (tree k) st.1.1 b.challenges poly := by
  obtain ⟨_,_,_,_,four,prices⟩ := folds_run f.run anchor
  obtain ⟨ps,last,u,a,h,len,ev⟩ := auth.draw
  exact ⟨four,prices,_,_,ps,last,u,rows,a,h,len,ev⟩

theorem frozen {e : Early} {q : ByteArray} (h : e.Seeds L k l st z c q)
    (anchor : Anchored L c.st) (clean : ¬FullBad L) :
    ∃ i, FrozenRoot (tree l) L z.1.1 i := by
  obtain ⟨u,v,fold,read,seed,_⟩ := h
  obtain ⟨_,_,_,empty,_⟩ := folds_run fold.run anchor
  obtain ⟨_,_,size,rfl⟩ := take_ok read
  exact frozen_seed seed.source.1 seed.source.2 clean (by rw [ByteArray.size_append,empty,size]; decide)

end Cascade

theorem Packet.Valid.root_entries (h : a.Valid L π) :
    ∃ j₀ j₁ j₂, RootEntry (tree 0) L a.initial.1 j₀ ∧ RootEntry (tree 1) L a.exec.a.1.1 j₁ ∧
      RootEntry (tree 2) L a.exec.b.1.1 j₂ := by
  have av := h.hist.first.state.anchored (by decide) h.ver
  have ai := h.hist.middle.state.anchored (by decide) h.ver
  have aj := h.hist.last.state.anchored (by decide) h.ver
  obtain ⟨_,s₀⟩ := frozen_seed h.seed h.anchored h.clean (by change 0+72 ≤ queryCap; decide)
  obtain ⟨_,s₁⟩ := Cascade.frozen h.run.middleSeed av h.clean
  obtain ⟨_,s₂⟩ := Cascade.frozen h.run.lastSeed ai h.clean
  obtain ⟨_,_,f₀,_⟩ := h.run.first.fold
  obtain ⟨_,_,f₁,_⟩ := h.run.middle.fold
  obtain ⟨_,_,f₂⟩ := h.run.last.fold
  obtain ⟨_,auth⟩ := h.run.last.auth
  obtain ⟨j₀,e₀,_⟩ := root_entry (Cascade.checked f₀ av h.run.first.auth) s₀ h.clean
  obtain ⟨j₁,e₁,_⟩ := root_entry (Cascade.checked f₁ ai h.run.middle.auth) s₁ h.clean
  obtain ⟨j₂,e₂,_⟩ := root_entry (Cascade.checked f₂ aj auth) s₂ h.clean
  exact ⟨j₀,j₁,j₂,e₀,e₁,e₂⟩

end Packed674.Machine

end ScopePackedExtCascadeRoots

section ScopePackedExtCascadeRun



namespace Packed674.Machine.Cascade
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive.DensePruning BEEP Machine.Future
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

variable {c : Digest} {π : Proof} {L : Log} {a : Packet} {d : Inputs} {r : Reader c π L}

structure Scheduled (a : Packet) (r : Reader c π L) (d : Inputs)
    (j₀ j₁ j₂ : Fin L.length) : Prop where
  entry₀ : RootEntry (tree 0) L a.initial.1 j₀
  entry₁ : RootEntry (tree 1) L a.exec.a.1.1 j₁
  entry₂ : RootEntry (tree 2) L a.exec.b.1.1 j₂
  last : Task 2 (prefixReader r j₂ entry₂.successor) d a.exec.b a.exec.last
    (a.exec.finalWeight a.weight) (terminalPoly a.exec.poly) a.exec.request
  middle : Task 1 (prefixReader r j₁ entry₁.successor) d a.exec.a a.exec.middle.block
    (a.exec.middleWeight a.weight) (a.exec.middle.result 1 2 (d.message 2 a.exec.last)) a.exec.middle.request
  first : Task 0 (prefixReader r j₀ entry₀.successor) d a.start a.exec.first.block
    a.weight (a.exec.first.result 0 1 (d.message 1 a.exec.middle.block)) a.exec.first.request
  mix₁ : ∃ p : Plan, (book p L).failed = false ∧
    (groupSeg a.exec.middle.groupStart a.exec.j).Assigned L p (9+(tree 1).draws)
      (a.exec.middle.event 1 2 (d.message 2 a.exec.last) (a.exec.middleWeight a.weight))
  mix₀ : ∃ p : Plan, (book p L).failed = false ∧
    (groupSeg a.exec.first.groupStart a.exec.i).Assigned L p (9+(tree 0).draws)
      (a.exec.first.event 0 1 (d.message 1 a.exec.middle.block) a.weight)

def layers := XIR.seq (body 2) (.seq (nextLayer 1) (nextLayer 0))

theorem Scheduled.run {j₀ j₁ j₂ : Fin L.length} (sched : Scheduled a r d j₀ j₁ j₂)
    (valid : a.Valid L π) (cut : r.cutoff = L.length-1) (hp : π.size < 2^64)
    (s : St) (inv : X.Inv s.M) (ready : Start 2 r a.exec s.M) :
    Obtained d 0 a.start a.exec.first.block a.weight (semXIR (crTape c π L) layers s) := by
  rw [layers,semXIR_seq,semXIR_seq]
  let I := crTape c π L
  let t₂ := semXIR I (body 2) s
  let t₁ := semXIR I (nextLayer 1) t₂
  let t₀ := semXIR I (nextLayer 0) t₁
  obtain ⟨p₁,h₁,m₁⟩ := sched.mix₁
  obtain ⟨p₀,h₀,m₀⟩ := sched.mix₀
  have bound (j : Fin L.length) (hj : j.val+1 < L.length) : j.val < r.cutoff := by omega
  apply valid.run.cascade d (front_ignores _ _) valid.projected valid.clean p₁ p₀ h₁ h₀ m₁ m₀
    t₂ t₁ t₀ (fun k t => Carry k.val k.val r a.exec t.M)
  · intro settled
    exact Cascade.last valid.layout.root₂ valid.layout.high₂ sched.entry₂
      (bound _ sched.entry₂.successor) sched.last settled s inv ready
  · intro step settled
    unfold t₁
    generalize t₂ = state at step ⊢
    exact early (l := 2) (k := 1) (v := a.exec.a) rfl a.exec.middle (d.message 2 a.exec.last)
      valid.layout.root₁ valid.layout.high₁ sched.entry₁ (bound _ sched.entry₁.successor)
      (fun _ x => x.middle) sched.middle settled state step.1.1 step.2 step.1.2.1 step.1.2.2.2 hp
  · intro step settled
    unfold t₀
    generalize t₁ = state at step ⊢
    exact (early (l := 1) (k := 0) (v := a.start) rfl a.exec.first (d.message 1 a.exec.middle.block)
      valid.layout.root₀ valid.layout.high₀ sched.entry₀ (bound _ sched.entry₀.successor)
      (fun _ x => x.first) sched.first settled state step.1.1 step.2 step.1.2.1 step.1.2.2.2 hp).1

end
end Packed674.Machine.Cascade

end ScopePackedExtCascadeRun
