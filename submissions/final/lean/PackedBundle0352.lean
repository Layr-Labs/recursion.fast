import PackedBEEPReduction
import PackedBundle0345
import PackedBundle0349
import PackedBundle0348
import PackedBundle0307
import PackedBundle0308
import PackedBundle0339
import CompactWitness
import PackedBundle0320
import PackedBundle0335
import PackedBundle0266
import PackedBundle0338
section
section ScopePackedBEEPCandidate
namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Recovery
open scoped Classical
noncomputable section
set_option maxRecDepth 5000
variable {c : Digest} {π : Proof} {L : Log}
def Candidate (k : Fin 3) (x : Position k → Word) (data : Position k → ByteArray)
    (W : BEEP.Weight) (claim : E2) (cs : List Sample) (T : Tup E2 4) : Prop :=
  W T = claim ∧ Adaptive.passes cs T ∧ ∃ R ∈ Charts.choices x,
    agreement k + 2 ≤ (agree (Charts.domain x) T (lanesWord (Charts.rows x data R))).card
def initialLayer (k : Fin 3) (x : Position k → Word) (data : Position k → ByteArray)
    (W : BEEP.Weight) (claim : E2) (cs : List Sample) (R : Finset (Position k)) : BEEP.LayerState x 4 :=
  ⟨lanesWord (Charts.rows x data R),W,claim,fun T => ¬Candidate k x data W claim cs T⟩
theorem initial_safe (k : Fin 3) (x : Position k → Word) (data : Position k → ByteArray)
    (W : BEEP.Weight) (claim : E2) (cs : List Sample) (R : Finset (Position k)) (h : R ∈ Charts.choices x) :
    BEEP.safe (Charts.domain x) (Recovery.degree k) (agreement k + 2)
      (initialLayer k x data W claim cs R) cs := by
  intro T _ enough bad eq
  exact bad.1 ⟨eq,bad.2,R,h,enough⟩
end
end Packed674.Machine
end ScopePackedBEEPCandidate
section ScopePackedExtStage
namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Multiproof.TruncatedMerkle
set_option maxRecDepth 7000
set_option maxHeartbeats 450000
def stageInputs (k : Fin 3) : XIR :=
  .seq (readRoot k) (.seq (beginRoot k) (.seq (findCut k) (readHigh k)))
theorem stageInputs_static (k : Fin 3) (t : Nat) :
    SafeStage (stageInputs k) ∧ hasOut (stageInputs k) = false ∧
    sizeIR (stageInputs k) ≤ 6121 ∧ cost (stageInputs k) t ≤ 13363 := by
  obtain ⟨a,b,c,d⟩ := readRoot_static k t
  obtain ⟨e,_,f,g,h,i⟩ := beginRoot_static k t
  obtain ⟨j,l,m,n⟩ := findCut_static k t
  obtain ⟨o,p,q,r⟩ := readHigh_static k t
  have init : SafeStage (beginRoot k) := ⟨e,fun _ _ _ s _ _ _ _ _ => boundsOk_of_noLoopT' f s⟩
  refine ⟨a.seq (init.seq (j.seq o)),by simp only [stageInputs,hasOut,b,g,l,p,Bool.or_self],?_,?_⟩
  · rw [show lookMchgDynSize 0 = 368 by decide] at m
    simp only [stageInputs,sizeIR]; omega
  · rw [show lookMchgDynCost 0 = 7610 by decide] at n
    simp only [stageInputs,cost]; omega
def prepareInputs (chain : XIR) (k : Fin 3) : XIR :=
  if k = 2 then .seq chain (stageInputs k) else stageInputs k
end Packed674.Machine
end ScopePackedExtStage
section ScopePackedBEEPSelection
namespace Packed674.BEEP
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Recovery
open Machine Wire Machine.Future
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 7000
variable {k : Fin 3} (x : Position k → Word) (data : Position k → ByteArray)
def JointAssigned (L : Log) (p : Plan) (s : LayerState x 4) (b : Block) : Prop :=
  let t := next x 0 s b.first
  let u := next x 1 t b.second
  let v := next x 2 u b.third
  b.seed.Assigned L p (Wire.seedPrice (tree k)) (jointWindow x data s.word (floor k 0)) ∧
  b.first.segment.Assigned L p (Wire.priceAt (tree k) 0) (event₀ x s b.first.data) ∧
  b.second.segment.Assigned L p (Wire.priceAt (tree k) 1) (event₁ x t b.second.data) ∧
  b.third.segment.Assigned L p (Wire.priceAt (tree k) 2) (event₂ x u b.third.data) ∧
  b.last.segment.Assigned L p (Wire.priceAt (tree k) 3) (event₃ x v b.last.data)
theorem JointAssigned.assigned {L : Log} {p : Plan} {s : LayerState x 4} {b : Block}
    (h : JointAssigned x data L p s b) : Assigned x L p s b :=
  ⟨⟨_,fun _ m => mem_union_left _ m,h.1⟩,h.2⟩
def select (cs : List Packed674.Sample) : Tup E2 4 :=
  if h : ∃ T ∈ candidates x data, passes cs T then h.choose else 0
theorem select_eq {L : Log} {b : Block} {s : Wire.State} {W : Weight} {P : E2[X]} {r : Request}
    (h : Settled L k s b W P r) {T : Tup E2 4} (deg : DegLE (Recovery.degree k) T)
    (cand : Candidate k x data W s.2.1.toE2 b.first.data.cs T)
    {p : Plan} (clean : ¬FullBad L) (live : (book p L).failed = false)
    (Q : Wd E2 (univ.image x).card 4)
    (assigned : b.seed.Assigned L p (Wire.seedPrice (tree k)) (jointWindow x data Q (floor k 0))) :
    select x data b.first.data.cs = T := by
  obtain ⟨_,checks,R,hR,large⟩ := cand
  have mem : T ∈ candidates x data := mem_biUnion.mpr ⟨R,hR,(mem_tupleList _ _ _ _ _).mpr
    ⟨deg,(Nat.le_add_right _ _).trans large⟩⟩
  have ex : ∃ U ∈ candidates x data, passes b.first.data.cs U := ⟨T,mem,checks⟩
  have bound := Segment.clear h.observed.1 clean live assigned
  have safe : fullProbes b.seed.fields ∉ conflicts x data :=
    fun m => bound (mem_union_right _ ((window_mem _ _ _).mpr m))
  rw [select,dite_eq_left ex]
  apply distinguish x data safe ex.choose_spec.1 mem
  intro i
  obtain ⟨check,read,eq⟩ := h.probes i
  rw [eq]
  exact (ex.choose_spec.2 check read).trans (checks check read).symm
end
end Packed674.BEEP
end ScopePackedBEEPSelection
section ScopePackedExtStaged
namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Multiproof.TruncatedMerkle
set_option maxRecDepth 7000
set_option maxHeartbeats 450000
open LeanVM.Parameters
variable {c : Digest} {pi : Proof} {L : Log} {root : Digest} {k : Fin 3} {r : Reader c pi L}
structure BeforeRoot (k : Fin 3) (r : Reader c pi L) (M : Mem) : Prop where
  mem : XB.mem6B ≤ M.size
  base : r.base = XB.mem6B
  slot : r.slot = pLSlot
  ptr : rd M r.slot = toWord r.start
  index : ∀ a < L.length, rd M (r.base+a) = r.index a
  sep : rd M (headerAddr k) = toWord (posE4 r.start L r.cutoff)
theorem RootBytes.read (h : RootBytes k pi root) (s : St) (hs : X.Inv s.M)
    (pre : BeforeRoot k r s.M) :
    let t := semXIR (crTape c pi L) (readRoot k) s
    X.Inv t.M ∧ Staged k r root t.M ∧
      ∀ a, regs ≤ a → (a ≤ headerAddr k ∨ headerAddr k+5 ≤ a) → rd t.M a = rd s.M a := by
  obtain ⟨u,rfl,off,len,rfl⟩ := h.bytes
  obtain ⟨inv,out,frame⟩ := readRoot_sem k c u L s hs pre.mem len off
  have far : headerAddr k+5 ≤ XB.mem6B := by fin_cases k <;> decide
  refine ⟨inv,⟨by rw [size_sem]; exact pre.mem,pre.base,pre.slot,?_,?_,
    (frame _ (header_bounds k).2.2.2 (.inl le_rfl)).trans pre.sep,out⟩,frame⟩
  · exact (frame r.slot r.hs (by rw [pre.slot]; fin_cases k <;> decide)).trans pre.ptr
  · intro a ha
    exact (frame _ (r.hb.trans (Nat.le_add_right ..)) (.inr (by rw [pre.base]; omega))).trans
      (pre.index a ha)
theorem stageInputs_sem {j : Fin L.length} {p : Array FE2} (h : RootBytes k pi root)
    (high : HighBytes k pi p) (e : RootEntry (tree k) L root j) (bound : j.val < r.cutoff)
    (s : St) (hs : X.Inv s.M) (pre : BeforeRoot k r s.M) :
    let t := semXIR (crTape c pi L) (stageInputs k) s
    X.Inv t.M ∧ Staged k {r with cutoff := j.val+1, hc := e.successor} root t.M ∧
    (∀ i < highCount k, rdE2 t.M (highBase k+2*i) = highE p i) ∧
    ∀ a, regs ≤ a → (a < headerAddr k ∨ headerAddr k+5 ≤ a) →
      (a < highBase k ∨ highBase k+2*highCount k ≤ a) → rd t.M a = rd s.M a := by
  let I := crTape c pi L
  let u := semXIR I (readRoot k) s
  let v := semXIR I (beginRoot k) u
  let w := semXIR I (findCut k) v
  obtain ⟨inv,st,f⟩ := h.read s hs pre
  obtain ⟨ready,target,sv⟩ := beginRoot_sem u inv st
  obtain ⟨iw,sw,g⟩ := findCut_sem r e bound v ready target pre.base pre.slot sv.mem sv.rootWords
  obtain ⟨it,hp,fr⟩ := high.read c L w iw sw.mem
  dsimp only [stageInputs,semXIR_seq]
  refine ⟨it,sw.keep (size_sem ..) ?_,hp,?_⟩
  · have low : RowFold.coeffBase ≤ highBase k := by fin_cases k <;> decide
    have top : highBase k+2*highCount k ≤ XB.mem6B := by fin_cases k <;> decide
    exact fun a ha h => fr a ha (by omega)
  · intro a ha hdr range
    exact (fr a ha range).trans ((g a ha (by omega)).trans
      ((hframeK I _ u (beginRoot_static k 0).2.1 a ha).trans (f a ha (by omega))))
end Packed674.Machine
end ScopePackedExtStaged
section ScopePackedBEEPSeedDispatch
namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.Balanced
open Layer Adaptive.DensePruning Finset LeanVM.Parameters Recovery
open scoped Classical
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 800000
variable {k : Fin 3} (x : Position k → Word) (hm : ¬ MarkedFamily x) (hr : ¬ Repeats 16 x)
    (R : Finset (Position k))
def rowsBefore (L : Log) (k : Fin 3) (cutoff : Nat) (root : Digest) (j : Position k) :=
  ((tree k).prefixRow (L.take cutoff) root j.val).getD .empty
def seedData (k : Fin 3) (pre : Log) (root : Digest) (j : Position k) :=
  ((tree k).prefixRow (frozenPrefix pre root) root j.val).getD .empty
def jointSeedTest (hm : ¬ MarkedFamily x) (hr : ¬ Repeats 16 x) (R : Finset (Position k)) :
    Dispatch := fun pre q _ =>
  let data := seedData k pre (win q (q.size-40))
  let word := lanesWord (Charts.rows x data R)
  Test.fields (Wire.seedPrice (tree k)) (BEEP.jointWindow x data word (BEEP.floor k 0))
    (BEEP.joint_card x data hm hr word _ (by unfold BEEP.floor; omega))
variable {L : Log} {j : Fin L.length} {c : Wire.Cursor} {s : BEEP.Segment 30}
    {d : Digest} {pi : Proof} {r : Nat}
attribute [local irreducible] seedData BEEP.jointWindow Charts.rows rowsBefore Wire.seedRoot Wire.seedQuery tree
include hm hr in
theorem joint_seed_assigned (clean : ¬FullBad L) (size : c.k+40 ≤ c.pi.size)
    (sep : ¬ IsMerkleSize s.query.size) (query : s.query = Wire.seedQuery c) {t : Log} (hist : History L s.query t)
    (root : RootEntry (tree k) L (Wire.seedRoot c) j) (cut : r = j.val+1)
    (f : Dispatch)
    (select : ∀ pre tail, L = (pre ++ [(s.query,s.draw 0)]) ++ tail →
      (∃ a b, ((tree k).pair 1 a b,Wire.seedRoot c) ∈ pre) →
      f pre s.query t = jointSeedTest x hm hr R pre s.query t) :
    s.Assigned L (schedule (demands f)) (Wire.seedPrice (tree k))
      (BEEP.jointWindow x (rowsBefore L k r (Wire.seedRoot c)) (lanesWord (Charts.rows x (rowsBefore L k r (Wire.seedRoot c)) R))
        (BEEP.floor k 0)) := by
  refine History.fields (n := 29) (s := s) hist clean f (Wire.seedPrice (tree k)) _ sep (BEEP.joint_card x (rowsBefore L k r (Wire.seedRoot c)) hm hr (lanesWord (Charts.rows x (rowsBefore L k r (Wire.seedRoot c)) R)) (BEEP.floor k 0) (by unfold BEEP.floor; omega)) ?_
  intro pre tail eq
  have cap : s.query.size ≤ queryCap := hist.capped
  have here : pre.length < L.length := by rw [eq]; simp
  have get : L[pre.length].1 = Wire.seedQuery c := by
    have e : L[pre.length]? = some (s.query,s.draw 0) := by rw [eq]; simp
    rw [List.getElem?_eq_getElem here,Option.some.injEq] at e
    rw [e,query]
  obtain ⟨a,b,e⟩ := root.query
  have mem := Wire.seed_before c size (query ▸ cap) clean ⟨pre.length,here⟩ get
    (List.mem_iff_getElem.mpr ⟨j.val,j.isLt,e⟩)
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp mem
  rw [List.length_take] at hi
  change i < min pre.length L.length at hi
  rw [List.getElem_take] at he
  have same := congrArg Fin.val (root.unique ⟨i,by omega⟩ (congrArg Prod.snd he))
  change i = j.val at same
  have early : j.val < pre.length := by omega
  have word : seedData k pre (win s.query (s.query.size-40)) = rowsBefore L k r (Wire.seedRoot c) := by
    rw [query,Wire.seed_suffix c size]
    funext j
    unfold seedData rowsBefore
    rw [cut,frozen_prefix root eq early]
  have sub : L.take pre.length = pre := by rw [eq,List.append_assoc,List.take_left]
  have hearly : ((tree k).pair 1 a b,Wire.seedRoot c) ∈ pre := by
    rw [← sub]
    exact List.mem_iff_getElem.mpr ⟨j.val,by rw [List.length_take]; omega,by rw [List.getElem_take,e]⟩
  rw [select _ _ eq ⟨a,b,hearly⟩]
  simp only [jointSeedTest,word]
end
end Packed674.Machine
namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.Balanced
open Layer Adaptive.DensePruning Finset LeanVM.Parameters Recovery PackedTable Table
open scoped Classical
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 600000
variable (u : Assignment keys) (i : Fin (maskLimit u))
def jointSeedPlan : Dispatch := fun pre q t =>
  let k := rootLayer pre (win q (q.size-40))
  if hm : ¬ MarkedFamily (coordinates u k) then
    if hr : ¬ Repeats 16 (coordinates u k) then
      jointSeedTest (coordinates u k) hm hr (chartAt u k i hr) pre q t
    else Test.skip
  else Test.skip
variable {k : Fin 3} {L : Log} {j : Fin L.length} {c : Wire.Cursor} {s : BEEP.Segment 30}
    {d : Digest} {pi : Proof} {r : Nat}
attribute [local irreducible] jointSeedTest BEEP.jointWindow Charts.rows coordinates Wire.seedRoot Wire.seedQuery tree
theorem planned_joint_seed (clean : ¬FullBad L) (size : c.k+40 ≤ c.pi.size)
    (sep : ¬ IsMerkleSize s.query.size) (query : s.query = Wire.seedQuery c) {t : Log} (hist : History L s.query t)
    (root : RootEntry (tree k) L (Wire.seedRoot c) j) (cut : r = j.val+1)
    (hm : ¬ MarkedFamily (coordinates u k)) (hr : ¬ Repeats 16 (coordinates u k))
    (R : ↥(Charts.choices (coordinates u k)))
    (f : Dispatch)
    (select : ∀ pre, f pre s.query t = jointSeedPlan u ((mask_slot k hr).some R) pre s.query t) :
    s.Assigned L (schedule (demands f)) (Wire.seedPrice (tree k))
      (BEEP.jointWindow (coordinates u k) (rowsBefore L k r (Wire.seedRoot c))
        (lanesWord (Charts.rows (coordinates u k) (rowsBefore L k r (Wire.seedRoot c)) R.val))
        (BEEP.floor k 0)) := by
  refine joint_seed_assigned (coordinates u k) hm hr R.val clean size sep query hist root cut f ?_
  intro pre tail eq mem
  have hp := not_fullBad_of_append (not_fullBad_of_append (eq ▸ clean :
    ¬FullBad ((pre ++ [(s.query,s.draw 0)]) ++ tail)))
  have tag := RootIn.classify (k := k) (root := Wire.seedRoot c) mem hp
  rw [select,jointSeedPlan,query,Wire.seed_suffix c size,tag]
  rw [dite_eq_left hm,dite_eq_left hr,chartAt_slot]
end
end Packed674.Machine
end ScopePackedBEEPSeedDispatch
section ScopePackedBEEPRecover
namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Recovery
open scoped Classical
noncomputable section
set_option maxRecDepth 5000
variable {c : Digest} {π : Proof} {L : Log}
theorem recover_settled (k : Fin 3) (r : Reader c π L) (v : Wire.State)
    (b : BEEP.Block) (W : BEEP.Weight) (P : E2[X]) (req : BEEP.Request)
    (settled : BEEP.Settled L k v b W P req)
    (s : St) (hs : X.Inv s.M) (x : Position k → Word) (stage : Staged k r v.1.1 s.M)
    (points : ∀ j : Position k, DomainLog.point s.M k.val j.val = ((tree k).point j.val).runLog L)
    (consistent : ∀ j : Position k, ∀ z, ((tree k).point j.val).runLog L = some z → z = (x j).toNat)
    (hr : ¬ Repeats 16 x) (tb : Tables k b.challenges P s.M)
    (extra : Finset Nat)
    (H : Nat) (small : extra.card ≤ H)
    {m : Nat} (plan : Fin m → Future.Plan) (ix : Fin m)
    {vk : Digest} {logical : Proof} (live : ∀ i, LiveTranscript (Future.book (plan i)) L vk c logical)
    (draws : ∀ {poly : Array FE2} {last : Digest} {ps : List Nat}
    {u : Wire.Cursor} {out : Array Sample},
      Wire.Anchored L req.state →
      ((tree k).draw req.state req.nonce).runLog L = some (some (ps,last)) → ps.length = (tree k).draws →
      Wire.Evidence (tree k) v.1.1 L b.challenges poly ps u #[] out →
      (∀ pre a tail, L = (pre ++ [(req.query,a)]) ++ tail →
      pre ≠ [] ∧ (plan ix).issue pre req.query =
        Future.testMc (tree k) H ((sites k (L.take r.cutoff) v.1.1 x b.challenges P).image Fin.val ∪ extra))
      ∧ (∀ j : Position k, j.val ∈ ps → j.val ∉ extra → ∀ row,
      (tree k).Opened v.1.1 L j.val row →
      (tree k).Opened v.1.1 (L.take r.cutoff) j.val row ∧ (tree k).Clear r v.1.1 j.val))
    (hidden : ((sites k (L.take r.cutoff) v.1.1 x b.challenges P).filter fun j =>
      ((tree k).point j.val).runLog L = none).card ≤ Future.slack (tree k))
    (each : ∀ R ∈ Charts.choices x, ∃ i : Fin m,
      BEEP.JointAssigned x (rawRow k r v.1.1) L (plan i)
        (initialLayer k x (rawRow k r v.1.1) W v.2.1.toE2 b.first.data.cs R) b) :
    let t := semXIR (crTape c π L) (.seq (load probe restore k) (Decoder.columns k)) s
    let T := BEEP.select x (rawRow k r v.1.1) b.first.data.cs
    X.Inv t.M ∧ Retains s.M t.M ∧ DegLE (Recovery.degree k) T ∧
      Candidate k x (rawRow k r v.1.1) W v.2.1.toE2 b.first.data.cs T ∧
      ∀ a < 32, ∀ j ≤ Recovery.degree k, rdK t.M (Decoder.destination k a+j) =
        Samples.project k a ((lanesPoly T (Recovery.slot a)).coeff j) := by
  obtain ⟨poly,ps,last,u,out,anchor,hd,len,ev,sampled⟩ := settled.draws
  obtain ⟨assigned,early⟩ := draws anchor hd len ev
  let B := fun T => ¬Candidate k x (rawRow k r v.1.1) W v.2.1.toE2 b.first.data.cs T
  have h := recover_beep k r v.1.1 s hs x stage points consistent hr b.challenges P tb extra H small
    plan ix live hd ev assigned (sampled x consistent) early hidden B b settled.observed rfl settled.holds
    (by
      intro R hR
      obtain ⟨i,scheduled⟩ := each R hR
      exact ⟨i,initialLayer k x (rawRow k r v.1.1) W v.2.1.toE2 b.first.data.cs R,rfl,rfl,
        scheduled.assigned _ _,initial_safe _ _ _ _ _ _ _ hR,settled.endpoint x _ rfl rfl⟩)
  obtain ⟨inv,fr,T,deg,good,coeff⟩ := h
  have cand := not_not.mp good
  obtain ⟨i,scheduled⟩ := each ∅ (by simp [Charts.choices])
  have eq := BEEP.select_eq x (rawRow k r v.1.1) settled deg cand (live i).clean (live i).live
    (lanesWord (Charts.rows x (rawRow k r v.1.1) ∅)) scheduled.1
  subst T
  exact ⟨inv,fr,deg,cand,coeff⟩
end
end Packed674.Machine
end ScopePackedBEEPRecover
section ScopePackedBEEPPureQuota
namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive.DensePruning Finset Polynomial LeanVM.Parameters Recovery
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
def pureData (k : Fin 3) (pre : Log) (root : Digest) (j : Position k) :=
  ((tree k).prefixRow pre root j.val).getD .empty
variable {L : Log} {k : Fin 3} {b : BEEP.Block} {pre : Log} {root : Digest}
    {x : Position k → Word} {P : E2[X]} {req : BEEP.Request}
theorem sites_pure (j : Position k) (h : j ∈ sites k pre root x b.challenges P) :
    RowFold.result (x j) b.challenges (pureData k pre root j) = P.eval (embed (x j)) := by
  obtain ⟨row,hit,eq⟩ := (mem_filter.mp h).2
  rw [pureData,hit,Option.getD_some,eq]
theorem pure_quota {p : Future.Plan} (clean : ¬FullBad L) (live : (Future.book p L).failed = false)
    (extra : Finset Nat) (H : Nat) (small : extra.card ≤ H)
    {ps : List Nat} {last : Digest}
    (hd : ((tree k).draw req.state req.nonce).runLog L = some (some (ps,last)))
    (assigned : ∀ log a tail, L = (log ++ [(req.query,a)]) ++ tail →
      log ≠ [] ∧ p.issue log req.query = Future.testMc (tree k) H
        ((sites k pre root x b.challenges P).image Fin.val ∪ extra))
    (sampled : ∀ j : Position k, j.val ∈ ps → ∃ row,
      (tree k).Opened root L j.val row ∧ RowFold.result (x j) b.challenges row = P.eval (embed (x j)))
    (bound : ∀ i ∈ ps, i < domainSize k)
    (early : ∀ j : Position k, j.val ∈ ps → j.val ∉ extra → ∀ row,
      (tree k).Opened root L j.val row → (tree k).prefixRow pre root j.val = some row) :
    agreement k + 21 ≤ (sites k pre root x b.challenges P).card := by
  let S := sites k pre root x b.challenges P
  have pos : ∀ j ∈ ps, j ∈ S.image Fin.val ∪ extra := by
    intro j hj
    by_cases ex : j ∈ extra
    · exact mem_union_right _ ex
    let i : Position k := ⟨j,bound j hj⟩
    obtain ⟨row,op,eq⟩ := sampled i hj
    exact mem_union_left _ (mem_image.mpr ⟨i,mem_filter.mpr
      ⟨mem_univ _,row,early i hj ex row op,eq⟩,rfl⟩)
  have mem : ∃ a, (req.query,a) ∈ L := by
    unfold Layer.draw at hd
    split at hd
    · obtain ⟨a,ma,_⟩ := Layer.query_inv hd
      exact ⟨a,ma⟩
    · cases hd
  obtain ⟨a,ma⟩ := mem
  obtain ⟨log,tail,eq⟩ := List.append_of_mem ma
  rw [show (req.query,a)::tail = [(req.query,a)] ++ tail from rfl,← List.append_assoc] at eq
  obtain ⟨ne,issue⟩ := assigned log a tail eq
  rw [eq] at clean live hd
  have miss : (S \ ((List.finRange _).filter (fun _ => true)).toFinset).card ≤ Future.slack (tree k) := by
    rw [sdiff_eq_empty_iff_subset.mpr (by intro j _; simp)]
    simp
  exact (Future.draw_quota S extra H small _ miss ne clean live hd issue pos).1
end
end Packed674.Machine
end ScopePackedBEEPPureQuota
section ScopePackedExtTailWalk
namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Multiproof.TruncatedMerkle
set_option maxRecDepth 7000
set_option maxHeartbeats 1800000
open LeanVM.Parameters
def pinEntry := XIR.blk [.const rXA (toWord (headerAddr 2))]
def lastBody := XIR.seq pinEntry walkBody
def lastPre := XIR.seq (reload pLSlot rP) (.seq (.input rN rP) (.blk [.op .add rP rP cOne]))
def lastWalk := XIR.seq lastPre (.loopT rCW rN ⟨0,1,5⟩ lastBody)
theorem lastBody_wf : WF lastBody := ⟨by simp +decide [pinEntry,WF,rXA],wf_walkBody⟩
theorem lastLoop (I : Array Word) (n : Nat) (pos : Nat → Nat)
    (hpos : ∀ j < n, pos j < 2 ^ 64 ∧ pos (j+1) = pos j + 5 + (ceil8 (I.getD (pos j) 0)).toNat) :
    ∀ (m j : Nat) (s : St), j+m = n → X.Inv s.M → headerAddr 2 < s.M.size →
      rd s.M rP = toWord (pos j) → ∀ i, regs ≤ i →
      rd (iterL (semXIR I lastBody) rCW m s).M i =
        if i = headerAddr 2 ∧ 0 < m then toWord (pos (n-1)) else rd s.M i
  | 0, j, s, _, _, _, _, i, _ => by simp [iterL]
  | m+1, j, s, hj, hM, hsz, hp, i, hi => by
    have hjn : j < n := by omega
    let u := semXIR I pinEntry s
    have inv : X.Inv u.M := inv_sem I lastBody_wf.1 hM
    have hu : rd u.M rP = toWord (pos j) := by
      unfold u pinEntry; simp only [semXIR,runPrims,List.foldl,Prim.run,rd_set_ne (show rXA ≠ rP by decide),hp]
    have hx : rd u.M rXA = toWord (headerAddr 2) := by
      have hh := hM.1
      unfold u pinEntry; simp only [semXIR,runPrims,List.foldl,Prim.run,
        rd_set_self (show rXA < s.M.size from lt_of_lt_of_le (by decide) hh)]
    obtain ⟨h1,_,h3⟩ := walkBody_sem I u inv hu hx (hpos j hjn).1 (by decide)
      (by decide) (by unfold u; rw [size_sem]; exact hsz)
    have hM' : X.Inv (decS rCW (semXIR I lastBody s)).M := inv_of_frame
      (inv_sem I lastBody_wf hM) (size_decS ..) fun i hi => rd_decS (by simp only [rCW]; omega) _
    have hp' : rd (decS rCW (semXIR I lastBody s)).M rP = toWord (pos (j+1)) := by
      rw [rd_decS (by decide),lastBody,semXIR_seq]; exact h1.trans (congrArg toWord (hpos j hjn).2.symm)
    simp only [iterL]
    rw [lastLoop I n pos hpos m (j+1) _ (by omega) hM' (by rw [size_decS,size_sem]; exact hsz) hp' i hi,
      rd_decS (by simp only [rCW,regs] at hi ⊢; omega),lastBody,semXIR_seq]
    change (if _ then _ else rd (semXIR I walkBody u).M i) = _
    rw [h3 i hi,show rd u.M i = rd s.M i from hframe I pinEntry s
      (by simp +decide [pinEntry,Lo,rXA]) i hi]
    by_cases eq : i = headerAddr 2
    · by_cases hm : 0 < m
      · simp only [eq,hm,true_and,ite_true,Nat.zero_lt_succ]
      · have he : j = n-1 := by omega
        simp [eq,hm,he]
    · simp [eq]
end Packed674.Machine
end ScopePackedExtTailWalk
section ScopePackedBEEPCascade
namespace Packed674.BEEP
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Recovery
open Machine Wire Machine.Future
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 7000
structure Inputs where
  x : ∀ k : Fin 3, Position k → Word
  data : ∀ k : Fin 3, Position k → ByteArray
def Inputs.message (d : Inputs) (k : Fin 3) (b : Block) :=
  select (d.x k) (d.data k) b.first.data.cs
def Obtained (d : Inputs) (k : Fin 3) (s : Wire.State) (b : Block) (W : Weight) (t : St) :=
  let T := d.message k b
  X.Inv t.M ∧ DegLE (Recovery.degree k) T ∧
    Candidate k (d.x k) (d.data k) W s.2.1.toE2 b.first.data.cs T ∧ DecodedAt k T t.M
namespace Execution
variable {L : Log} {c : Cursor} {target : FE2} {initial : Digest × Array Packed674.Sample}
    {eq : Equation} {e : Execution} {W : Weight}
theorem Run.cascade (h : e.Run L c target initial eq) (d : Inputs)
    (hw : Ignores 15 W)
    (front : projected e.first.block W (baseView e.middle.block e.last e.poly) = eq.required.toE2)
    (clean : ¬FullBad L) (p₁ p₀ : Plan)
    (live₁ : (book p₁ L).failed = false) (live₀ : (book p₀ L).failed = false)
    (assign₁ : (groupSeg e.middle.groupStart e.j).Assigned L p₁ (9+(tree 1).draws)
      (e.middle.event 1 2 (d.message 2 e.last) (e.middleWeight W)))
    (assign₀ : (groupSeg e.first.groupStart e.i).Assigned L p₀ (9+(tree 0).draws)
      (e.first.event 0 1 (d.message 1 e.middle.block) W))
    (t₂ t₁ t₀ : St) (invariant : Fin 3 → St → Prop)
    (recover₂ : Settled L 2 e.b e.last (e.finalWeight W) (terminalPoly e.poly) e.request →
      Obtained d 2 e.b e.last (e.finalWeight W) t₂ ∧ invariant 2 t₂)
    (recover₁ : Obtained d 2 e.b e.last (e.finalWeight W) t₂ ∧ invariant 2 t₂ →
      Settled L 1 e.a e.middle.block (e.middleWeight W)
        (e.middle.result 1 2 (d.message 2 e.last)) e.middle.request →
      Obtained d 1 e.a e.middle.block (e.middleWeight W) t₁ ∧ invariant 1 t₁)
    (recover₀ : Obtained d 1 e.a e.middle.block (e.middleWeight W) t₁ ∧ invariant 1 t₁ →
      Settled L 0 (e.start target initial eq) e.first.block W
        (e.first.result 0 1 (d.message 1 e.middle.block)) e.first.request →
      Obtained d 0 (e.start target initial eq) e.first.block W t₀) :
    Obtained d 0 (e.start target initial eq) e.first.block W t₀ := by
  have two := recover₂ (h.settle_last front)
  have one := recover₁ two (h.settle_middle _ p₁ clean live₁ assign₁ two.1.2.2.1.1)
  exact recover₀ one (h.settle_first hw _ p₀ clean live₀ assign₀ one.1.2.2.1.1)
end Execution
end
end Packed674.BEEP
end ScopePackedBEEPCascade
section ScopePackedBEEPPureRecover
namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive.DensePruning Finset Polynomial LeanVM.Parameters Recovery
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 7000
variable {L : Log} {k : Fin 3} {b : BEEP.Block} {pre : Log} {v : Wire.State}
    {x : Position k → Word} {P : E2[X]} {req : BEEP.Request} {W : BEEP.Weight}
theorem positions_bound {root : Digest} {cs : Array (FE2 × FE2)} {poly : Array FE2} {ps : List Nat}
    {u : Wire.Cursor} {rows out : Array Sample} (ev : Wire.Evidence (tree k) root L cs poly ps u rows out) :
    ∀ i ∈ ps, i < domainSize k := by
  induction ev with
  | done => simp
  | @step p ps _ _ _ _ row _ _ _ op _ ih =>
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hm
    · exact lt_of_lt_of_eq op.1 (by fin_cases k <;> decide)
    · exact ih _ hm
theorem pure_candidate (settled : BEEP.Settled L k v b W P req)
    (deg : P.natDegree ≤ Recovery.degree k) (clean : ¬FullBad L)
    (hr : ¬ Repeats 16 x) (large : agreement k+21 ≤ (sites k pre v.1.1 x b.challenges P).card)
    {p : Future.Plan} (live : (Future.book p L).failed = false)
    (scheduled : BEEP.JointAssigned x (pureData k pre v.1.1) L p
      (initialLayer k x (pureData k pre v.1.1) W v.2.1.toE2 b.first.data.cs ∅) b) :
    let T := BEEP.select x (pureData k pre v.1.1) b.first.data.cs
    DegLE (Recovery.degree k) T ∧ Candidate k x (pureData k pre v.1.1) W v.2.1.toE2 b.first.data.cs T := by
  let data := pureData k pre v.1.1
  let S := sites k pre v.1.1 x b.challenges P
  let A := initialLayer k x data W v.2.1.toE2 b.first.data.cs ∅
  have enough := Charts.folded_agreement x hr ∅ S large data b.challenges rfl P (sites_pure (b := b))
  have hd : DegLE (Recovery.degree k) (fun _ : Fin 0 → Bool => P) := fun _ => deg
  have good := BEEP.good x A b settled.observed clean live (scheduled.assigned _ _)
    (initial_safe _ _ _ _ _ _ _ (by simp [Charts.choices])) _ hd settled.holds
    (settled.endpoint x A rfl rfl) enough
  let B := fun T => ¬Candidate k x data W v.2.1.toE2 b.first.data.cs T
  have lift := four_lift (Charts.domain x) (Charts.rows x data ∅) (Recovery.degree k) B (BEEP.floor k) b.challenges
  obtain ⟨T,ht,_,hb⟩ := lift (fun _ => P) ∅ 0 hd (by simp) good
  have cand := not_not.mp hb
  have eq := BEEP.select_eq x data settled ht cand clean live
    (lanesWord (Charts.rows x data ∅)) scheduled.1
  subst T
  exact ⟨ht,cand⟩
theorem pure_recover_settled (settled : BEEP.Settled L k v b W P req)
    (deg : P.natDegree ≤ Recovery.degree k) (clean : ¬FullBad L)
    (consistent : ∀ j : Position k, ∀ z, ((tree k).point j.val).runLog L = some z → z = (x j).toNat)
    (hr : ¬ Repeats 16 x)
    (extra : Finset Nat) (H : Nat) (small : extra.card ≤ H)
    {m : Nat} (plan : Fin m → Future.Plan) (ix : Fin m)
    (live : ∀ i, (Future.book (plan i) L).failed = false)
    (assigned : ∀ log a tail, L = (log ++ [(req.query,a)]) ++ tail →
      log ≠ [] ∧ (plan ix).issue log req.query = Future.testMc (tree k) H
        ((sites k pre v.1.1 x b.challenges P).image Fin.val ∪ extra))
    (early : ∀ {poly : Array FE2} {last : Digest} {ps : List Nat}
      {u : Wire.Cursor} {out : Array Sample},
      Wire.Anchored L req.state →
      ((tree k).draw req.state req.nonce).runLog L = some (some (ps,last)) → ps.length = (tree k).draws →
      Wire.Evidence (tree k) v.1.1 L b.challenges poly ps u #[] out →
      ∀ j : Position k, j.val ∈ ps → j.val ∉ extra → ∀ row,
        (tree k).Opened v.1.1 L j.val row → (tree k).prefixRow pre v.1.1 j.val = some row)
    (each : ∀ R ∈ Charts.choices x, ∃ i : Fin m,
      BEEP.JointAssigned x (pureData k pre v.1.1) L (plan i)
        (initialLayer k x (pureData k pre v.1.1) W v.2.1.toE2 b.first.data.cs R) b) :
    let T := BEEP.select x (pureData k pre v.1.1) b.first.data.cs
    DegLE (Recovery.degree k) T ∧ Candidate k x (pureData k pre v.1.1) W v.2.1.toE2 b.first.data.cs T := by
  obtain ⟨poly,ps,last,u,out,anchor,hd,len,ev,sampled⟩ := settled.draws
  obtain ⟨i,scheduled⟩ := each ∅ (by simp [Charts.choices])
  have large := pure_quota (b := b) clean (live ix) extra H small hd assigned (sampled x consistent)
    (positions_bound ev) (early anchor hd len ev)
  exact pure_candidate settled deg clean hr large (live i) scheduled
end
end Packed674.Machine
end ScopePackedBEEPPureRecover
section ScopePackedExtPre
namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Multiproof.TruncatedMerkle
set_option maxRecDepth 7000
set_option maxHeartbeats 450000
open LeanVM.Parameters
theorem lastPre_wf : WF lastPre ∧ Lo lastPre ∧ NoLoopT lastPre := by
  simp only [lastPre,reload,WF,Lo,NoLoopT,List.mem_singleton,forall_eq,Prim.dst]; decide
theorem lastPre_sem (I : Array Word) (s : St) (inv : X.Inv s.M) (pL : Nat)
    (bound : pL < 2^64) (slot : rd s.M pLSlot = toWord pL) :
    let t := semXIR I lastPre s
    rd t.M rP = toWord (pL+1) ∧ rd t.M rN = I.getD pL 0 := by
  let u := semXIR I (reload pLSlot rP) s
  obtain ⟨hu,fr⟩ := reload_sem I s inv pLSlot rP (by decide) (by decide) (by decide) (by decide)
  have read : rd u.M rP = toWord pL := (fr rP (by decide)).trans ((ite_eq_left rfl).trans slot)
  have one : rd u.M cOne = 1 := hu.2 0 (by decide)
  have hp : rP < u.M.size := lt_of_lt_of_le (by decide) hu.1
  have hn : rN < u.M.size := lt_of_lt_of_le (by decide) hu.1
  let m := u.M.setIfInBounds rN (I.getD (rd u.M rP).toNat 0)
  have size : rP < m.size := by unfold m; rw [size_set]; exact hp
  have pm : rd m rP = toWord pL := (rd_set_ne (by decide : rN ≠ rP)).trans read
  have om : rd m cOne = 1 := (rd_set_ne (by decide : rN ≠ cOne)).trans one
  change rd (m.setIfInBounds rP (rd m rP + rd m cOne)) rP = toWord (pL+1) ∧
    rd (m.setIfInBounds rP (rd m rP + rd m cOne)) rN = I.getD pL 0
  rw [rd_set_self size,rd_set_ne (by decide : rP ≠ rN),pm,om]
  constructor
  · exact add_one_toWord _
  · unfold m; rw [rd_set_self hn,read,toNat_toWord bound]
end Packed674.Machine
end ScopePackedExtPre
section ScopePackedBEEPFrontBits
namespace Packed674.BEEP
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm6.Balanced
open LeanVM.Parameters LeanVM.Protocol.Whir Lvm6.Subfield32.Fast Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7000
def kernel (ws : List FE2) (i : Nat) := laneProduct ws (laneBits ws.length i)
theorem kernel_empty (i : Nat) : kernel [] i = 1 := by simp [kernel,laneProduct]
theorem kernel_cons (x : FE2) (xs : List FE2) (i : Nat) :
    kernel (x::xs) i = (if i%2 = 1 then x.toE2 else 1 - x.toE2) * kernel xs (i/2) := by
  simp only [kernel,List.length_cons,lane_product_cons,laneBits,Fin.cons_zero,Fin.tail_cons,
    decide_eq_true_eq]
theorem kernel_append (xs ys : List FE2) (i : Nat) :
    kernel (xs++ys) i = kernel xs i * kernel ys (i/2^xs.length) := by
  induction xs generalizing i with
  | nil => simp [kernel_empty]
  | cons x xs ih =>
    rw [List.cons_append,kernel_cons,kernel_cons,ih,List.length_cons,pow_succ',
      Nat.div_div_eq_div_mul,mul_assoc]
theorem kernel_mod (xs : List FE2) (i : Nat) : kernel xs (i%2^xs.length) = kernel xs i := by
  induction xs generalizing i with
  | nil => simp [kernel_empty]
  | cons x xs ih =>
    rw [kernel_cons,kernel_cons,List.length_cons,pow_succ',Nat.mod_mul_right_div_self,
      Nat.mod_mul_right_mod,ih]
theorem kernel_congr (xs : List FE2) {i j : Nat} (h : i%2^xs.length = j%2^xs.length) :
    kernel xs i = kernel xs j := by
  rw [← kernel_mod xs i,h,kernel_mod]
theorem lane_bit_test (n i : Nat) (j : Fin n) : laneBits n i j = i.testBit j.val := by
  induction n generalizing i with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    cases j using Fin.cases with
    | zero => simp [laneBits,Nat.testBit_zero]
    | succ j => rw [laneBits,Fin.cons_succ,ih,Fin.val_succ,Nat.testBit_succ]
end
end Packed674.BEEP
end ScopePackedBEEPFrontBits
section ScopePackedBEEPRebuild
namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced RowFold Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7000
theorem challenges_frame {M N : Mem} {k : Fin 3} {cs : Array (FE2 × FE2)}
    (ch : Challenges k cs M)
    (fr : ∀ i, regs ≤ i → i < RowFold.coeffBase → rd N i = rd M i) : Challenges k cs N := by
  refine ⟨ch.1,fun j hj => ?_⟩
  have ha := (challenge_bounds k (k := j) hj).1
  have hb : challenge k j + 3 < RowFold.coeffBase := by
    unfold challenge RowFold.coeffBase
    omega
  exact ⟨(rdE2_of_frame (fr _ ha (by omega)) (fr _ (by omega) (by omega))).trans (ch.2 j hj).1,
    (rdE2_of_frame (fr _ (by omega) (by omega)) (fr _ (by omega) (by omega))).trans (ch.2 j hj).2⟩
theorem build_tables (k : Fin 3) (lo hi : Nat → E2) (I : Array Word) (s : St)
    (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    {cs : Array (FE2 × FE2)} (ch : Challenges k cs s.M)
    (low : ∀ i < lowCount k, rdE2 s.M (Basis.lowBase+2*i) = lo i)
    (high : ∀ i < highCount k, rdE2 s.M (highBase k+2*i) = hi i) :
    let t := semXIR I (build k) s
    X.Inv t.M ∧ Tables k cs (polynomial k lo hi) t.M ∧
      ∀ z, regs ≤ z → (z < RowFold.coeffBase ∨ 2^33+2^23 ≤ z) → rd t.M z = rd s.M z := by
  obtain ⟨inv,tab,fr⟩ := build_sem k lo hi I s hs hz low high
  exact ⟨inv,⟨challenges_frame ch (fun i a b => fr i a (.inl b)),tab⟩,fr⟩
theorem rebuild_last (e : BEEP.Execution) (I : Array Word) (s : St)
    (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (ch : Challenges 2 e.last.challenges s.M)
    (high : ∀ i < highCount 2, rdE2 s.M (highBase 2+2*i) = highE e.poly i) :
    let t := semXIR I (build 2) s
    X.Inv t.M ∧ Tables 2 e.last.challenges (BEEP.terminalPoly e.poly) t.M ∧
      ∀ z, regs ≤ z → (z < RowFold.coeffBase ∨ 2^33+2^23 ≤ z) → rd t.M z = rd s.M z := by
  have h := build_tables 2 (fun _ => 0) (highE e.poly) I s hs hz ch
    (by intro i hi; exact False.elim (Nat.not_lt_zero i hi)) high
  rw [polynomial_last] at h
  exact h
theorem rebuild_early (k l : Fin 3) (e : BEEP.Early) (T : Tup E2 4) (I : Array Word) (s : St)
    (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (ch : Challenges k e.block.challenges s.M)
    (low : ∀ i < lowCount k, rdE2 s.M (Basis.lowBase+2*i) = interleaved l T i)
    (high : ∀ i < highCount k, rdE2 s.M (highBase k+2*i) = highE e.tail i) :
    let t := semXIR I (build k) s
    X.Inv t.M ∧ Tables k e.block.challenges (e.result k l T) t.M ∧
      ∀ z, regs ≤ z → (z < RowFold.coeffBase ∨ 2^33+2^23 ≤ z) → rd t.M z = rd s.M z :=
  build_tables k (interleaved l T) (highE e.tail) I s hs hz ch low high
end
end Packed674.Machine
end ScopePackedBEEPRebuild
section ScopePackedExtLast
namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Multiproof.TruncatedMerkle
set_option maxRecDepth 7000
set_option maxHeartbeats 450000
open LeanVM.Parameters
theorem lastWalk_run (c : Digest) (π : Proof) (L : Log) (pL : Nat) (hs : 5 + (π.size+7)/8 = pL)
    (hpL : pL < 2^64) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64)
    (s : St) (hM : X.Inv s.M) (hsz : headerAddr 2 < s.M.size) (slot : rd s.M pLSlot = toWord pL) :
    let I := (extractorInput c π L).toArray
    BoundsOk I (extractorInput c π L).length lastWalk s ∧
    ∀ i, regs ≤ i → rd (semXIR I lastWalk s).M i =
      if i = headerAddr 2 ∧ 0 < L.length then toWord (posE4 pL L (L.length-1)) else rd s.M i := by
  dsimp only
  set I := (extractorInput c π L).toArray with hI
  have hend := tape_entries_end4 c π L hs
  have h5 : 5 * L.length ≤ entryOff L L.length := by
    have := length_logEntries L
    rwa [entries_length, ← entryOff_length] at this
  have hcnt : (I.getD pL 0).toNat = L.length := by
    rw [hI, getD_toArray, tape_getD_posL4 c π L hs, toNat_toWord (by (clear * - hs ht hend h5; omega))]
  have hpos : ∀ j < L.length, pL + 1 + entryOff L j < 2 ^ 64 ∧
      pL + 1 + entryOff L (j + 1) = pL + 1 + entryOff L j + 5 +
        (ceil8 (I.getD (pL + 1 + entryOff L j) 0)).toNat := fun j hj => by
    have hle := entryOff_le_sum L (j + 1)
    rw [entryOff_succ L hj] at hle ⊢
    have hq' := hq _ (List.getElem_mem hj)
    have hend' : entryOff L (j + 1) ≤ entryOff L L.length := by
      rw [entryOff_length]; exact entryOff_le_sum L (j + 1)
    rw [entryOff_succ L hj] at hend'
    rw [hI, getD_toArray, tape_entry4 c π L hs hj, toNat_ceil8 hq']
    simp only [qWords] at hend' ⊢
    (clear * - hs ht hend hj hq' hend'; omega)
  let u := semXIR I lastPre s
  obtain ⟨hp,hn⟩ := lastPre_sem I s hM pL hpL slot
  have hu : X.Inv u.M := inv_sem I lastPre_wf.1 hM
  have hc : rCW < u.M.size := lt_of_lt_of_le (by decide) hu.1
  have hE : X.Inv (entryT rCW rN u.M) := inv_of_frame hu (size_entryT ..)
    fun i hi => entryT_frame _ (by simp only [rCW]; omega)
  have hEp : rd (entryT rCW rN u.M) rP = toWord (posE4 pL L 0) := by
    rw [entryT_frame _ (by decide)]; exact hp
  have hEs : headerAddr 2 < (entryT rCW rN u.M).size := by
    unfold u; rw [size_entryT,size_sem]; exact hsz
  refine ⟨⟨boundsOk_of_noLoopT' lastPre_wf.2.2 _,?_,fun _ _ =>
    boundsOk_of_noLoopT' (by simp [lastBody,pinEntry,walkBody,NoLoopT]) _⟩,?_⟩
  · rw [rd_entryT hc,hn]
    simpa [Aff.eval,hI] using tape_count_le4 c π L hs ht
  · intro i hi
    have e : semXIR I lastWalk s = iterL (semXIR I lastBody) rCW L.length
        ⟨entryT rCW rN u.M,u.o⟩ := by
      rw [lastWalk,semXIR_seq,semXIR,rd_entryT hc,hn,hcnt]
    rw [e,lastLoop I L.length (posE4 pL L) hpos L.length 0 ⟨entryT rCW rN u.M,u.o⟩ (Nat.zero_add _) hE hEs hEp i hi]
    have fr : rd (entryT rCW rN u.M) i = rd s.M i := (entryT_frame _ (by simp only [rCW,regs] at hi ⊢; omega)).trans (hframe I lastPre s lastPre_wf.2.1 i hi)
    simp only [fr]
end Packed674.Machine
end ScopePackedExtLast
section ScopePackedBEEPFrontMLE
namespace Packed674.BEEP
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm6.Balanced
open LeanVM.Parameters LeanVM.Protocol.Whir Lvm6.Subfield32.Fast Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7000
theorem lane_eqP {n : Nat} (ws : List FE2) (u : Fin n → Bool) :
    laneProduct ws u = eqP (bitV u) (fun j => (ws.getD j.val 0).toE2) := by
  apply prod_congr rfl
  intro i _
  simp only [bitV]
  split <;> simp [CharTwo.add_self_eq_zero,sub_eq_add_neg,CharTwo.neg_eq]
theorem lane_kernel {n : Nat} (ws : List FE2) (len : ws.length = n) (i : Nat) :
    kernel ws i = laneProduct ws (laneBits n i) := by subst n; rfl
theorem cube_kernel (i j : Nat) (hi : i < 128) (hj : j < 128) :
    kernel (cubePtF 7 j) i = if i = j then 1 else 0 := by
  rw [lane_kernel _ (by simp [cubePtF] : (cubePtF 7 j).length = 7),lane_eqP]
  have point : (fun k : Fin 7 => ((cubePtF 7 j).getD k.val 0).toE2) =
      (bitV (laneBits 7 j) : Fin 7 → E2) := by
    funext k
    simp only [cubePtF,List.getD_eq_getElem?_getD,List.getElem?_ofFn,dite_eq_left k.isLt,
      Option.getD_some,bitV,lane_bit_test]
    split <;> simp
  rw [point,eqP_bitV]
  have eq : laneBits 7 i = laneBits 7 j ↔ i = j :=
    ⟨fun h => (lane_number _ _ hi).symm.trans ((congrArg bitsToNat h).trans (lane_number _ _ hj)),
      fun h => h ▸ rfl⟩
  simp only [eq]
def frontWord (cl : FClaim) (i : Addr) :=
  cl.dec.1 (List.ofFn (bitV (laneBits 21 i.val)))
theorem front_mle (cl : FClaim) (h : Ring.Claim.Mle 21 cl.dec) (ws : List FE2)
    (len : ws.length = 21) :
    (cl.f ws).toE2 = ∑ i : Addr, frontWord cl i * kernel ws i.val := by
  let y := fun j : Fin 21 => (ws.getD j.val 0).toE2
  have point : (List.ofFn y).map FE2.ofE2 = ws := by
    apply List.ext_getElem
    · simp [len]
    intro i hi hj
    rw [List.getElem_map,List.getElem_ofFn]
    simp only [y,List.getD_eq_getElem?_getD,getElem?_pos ws i hj,Option.getD_some,FE2.ofE2_toE2]
  have top : cl.dec.1 (List.ofFn y) = (cl.f ws).toE2 := by simp only [FClaim.dec,point]
  rw [← top,h y]
  refine Fintype.sum_equiv (bitsEquiv 21) _ _ fun u => ?_
  have eq : laneBits 21 (bitsEquiv 21 u).val = u := by
    apply (bitsEquiv 21).injective
    exact Fin.ext ((bitsEquiv_val _).trans (lane_number 21 _ (bitsEquiv 21 u).isLt))
  rw [frontWord,lane_kernel _ len,eq,lane_eqP]
end
end Packed674.BEEP
end ScopePackedBEEPFrontMLE
section ScopePackedBEEPBuildLower
namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced RowFold Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7000
theorem rebuild_after_lower (k l : Fin 3) (next : k.val+1 = l.val)
    (e : BEEP.Early) (T : Tup E2 4) (I : Array Word) (s : St)
    (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (deg : DegLE (Recovery.degree l) T) (atMem : DecodedAt l T s.M)
    (ch : Challenges k e.block.challenges s.M)
    (high : ∀ i < highCount k, rdE2 s.M (highBase k+2*i) = highE e.tail i) :
    let t := semXIR I (.seq (lower l) (build k)) s
    X.Inv t.M ∧ Tables k e.block.challenges (e.result k l T) t.M ∧
      ∀ z, regs ≤ z → (z < RowFold.coeffBase ∨ 2^33+2^30 ≤ z) → rd t.M z = rd s.M z := by
  let a := semXIR I (lower l) s
  obtain ⟨inv,data,fr⟩ := lower_sem l T I s hs hz deg atMem
  have size : XB.mem6B ≤ a.M.size := by unfold a; rw [size_sem]; exact hz
  have coeff : RowFold.coeffBase ≤ Basis.lowBase := by decide
  have stop : Basis.slot l 32 ≤ 2^33+2^30 := by fin_cases l <;> decide
  have start : 2^33+2^30 ≤ highBase k := by unfold highBase; omega
  have ch' : Challenges k e.block.challenges a.M :=
    challenges_frame ch fun i h e => fr i h (.inl (e.trans_le coeff))
  have dim : lowCount k = 16*Basis.dim l := by
    fin_cases k <;> fin_cases l <;> first | rfl | (revert next; decide)
  have high' : ∀ i < highCount k, rdE2 a.M (highBase k+2*i) = highE e.tail i := by
    have reg : regs ≤ 2^33+2^30 := by decide
    intro i hi
    exact (rdE2_of_frame (fr _ (by omega) (.inr (by omega)))
      (fr _ (by omega) (.inr (by omega)))).trans (high i hi)
  obtain ⟨ok,tb,keep⟩ := rebuild_early k l e T I a inv size ch'
    (fun i hi => data i (dim ▸ hi)) high'
  rw [semXIR_seq]
  refine ⟨ok,tb,fun z hr span => ?_⟩
  exact (keep z hr (by omega)).trans (fr z hr (by omega))
end
end Packed674.Machine
end ScopePackedBEEPBuildLower
section ScopePackedExtLimit
namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Multiproof.TruncatedMerkle
set_option maxRecDepth 7000
set_option maxHeartbeats 450000
open LeanVM.Parameters
def copyLimit (k : Fin 3) : XIR := .seq (reload (headerAddr 2) crSep) (saveCut k)
def setLimits : XIR := .seq dynPLIR (.seq lastWalk (.seq (copyLimit 1) (copyLimit 0)))
theorem copyLimit_sem (k : Fin 3) (I : Array Word) (s : St) (inv : X.Inv s.M)
    (room : XB.mem6B ≤ s.M.size) :
    let t := semXIR I (copyLimit k) s
    X.Inv t.M ∧ rd t.M (headerAddr k) = rd s.M (headerAddr 2) ∧
      ∀ a, regs ≤ a → a ≠ headerAddr k → rd t.M a = rd s.M a := by
  let u := semXIR I (reload (headerAddr 2) crSep) s
  obtain ⟨hu,fr⟩ := reload_sem I s inv (headerAddr 2) crSep (by decide) (by decide) (by decide) (by decide)
  obtain ⟨ht,out,keep⟩ := saveCut_sem k I u hu (by unfold u; rw [size_sem]; exact room)
  dsimp only [copyLimit,semXIR_seq]
  refine ⟨ht,out.trans ((fr crSep (by decide)).trans (ite_eq_left rfl)),?_⟩
  intro a ha ne
  exact (keep a ha ne).trans ((fr a (by unfold regs at ha; omega)).trans
    (ite_eq_right (by unfold regs at ha; unfold crSep; omega)))
theorem lastWalk_wf : WF lastWalk := by
  refine ⟨lastPre_wf.1,?_,?_,?_,lastBody_wf⟩ <;> simp +decide [Writes,lastBody,pinEntry,walkBody,ceil8Ps,rCW,regs,rP,rXA,rT1,rT2,rKc,rQL]
theorem setLimits_run (c : Digest) (π : Proof) (L : Log) (s : St)
    (hp : π.size ≤ 8*outCap) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64) (inv : X.Inv s.M)
    (room : XB.mem6B ≤ s.M.size) :
    let I := (extractorInput c π L).toArray
    let t := semXIR I setLimits s
    BoundsOk I (extractorInput c π L).length setLimits s ∧ X.Inv t.M ∧
    rd t.M pLSlot = toWord (posL π.size) ∧
    (0 < L.length → ∀ k, rd t.M (headerAddr k) = toWord (posE4 (posL π.size) L (L.length-1))) ∧
    ∀ a, regs ≤ a → a ≠ pLSlot → (∀ k, a ≠ headerAddr k) → rd t.M a = rd s.M a := by
  let I := (extractorInput c π L).toArray
  let u := semXIR I dynPLIR s
  let v := semXIR I lastWalk u
  let w := semXIR I (copyLimit 1) v
  have fit : pLSlot < XB.mem6B := by decide
  obtain ⟨hu,sz,_,f⟩ := dynPLIR_sem I s inv (fit.trans_le room) (sz := π.size)
    (by unfold outCap at hp; omega) (by rw [getD_toArray,tape_getD4])
  have ptr : rd u.M pLSlot = toWord (posL π.size) := (f _ (by decide : regs ≤ pLSlot)).trans (ite_eq_left rfl)
  have rv : XB.mem6B ≤ v.M.size := by unfold v u; rw [size_sem,sz]; exact room
  have hv : X.Inv v.M := inv_sem I lastWalk_wf hu
  obtain ⟨bounds,g⟩ := lastWalk_run c π L (posL π.size) rfl (by unfold posL; unfold outCap at hp; omega)
    hq ht u hu (lt_of_lt_of_le (by decide : headerAddr 2 < XB.mem6B) (by unfold u; rw [sz]; exact room)) ptr
  obtain ⟨hw,one,h⟩ := copyLimit_sem 1 I v hv rv
  obtain ⟨ht',zero,j⟩ := copyLimit_sem 0 I w hw (by unfold w; rw [size_sem]; exact rv)
  dsimp only [setLimits,semXIR_seq]
  have no (k) : NoLoopT (copyLimit k) := by simp [copyLimit,reload,saveCut,NoLoopT]
  refine ⟨⟨boundsOk_of_noLoopT' noLoop_dynPLIR _,bounds,boundsOk_of_noLoopT' (no 1) _,
    boundsOk_of_noLoopT' (no 0) _⟩,ht',?_,?_,?_⟩
  · exact (j _ (by decide : regs ≤ pLSlot) (by decide)).trans
      ((h _ (by decide) (by decide)).trans ((g _ (by decide)).trans ((ite_eq_right (by exact fun eq => (by decide : pLSlot ≠ headerAddr 2) eq.1)).trans ptr)))
  · intro nonempty k
    have last : rd v.M (headerAddr 2) = toWord (posE4 (posL π.size) L (L.length-1)) :=
      (g _ (by decide : regs ≤ headerAddr 2)).trans (ite_eq_left ⟨rfl,nonempty⟩)
    fin_cases k
    · exact zero.trans ((h _ (by decide) (by decide)).trans last)
    · exact (j _ (by decide) (by decide)).trans (one.trans last)
    · exact (j _ (by decide) (by decide)).trans ((h _ (by decide) (by decide)).trans last)
  · intro a ha ne ex
    exact (j a ha (ex 0)).trans ((h a ha (ex 1)).trans ((g a ha).trans
      ((ite_eq_right (fun eq => ex 2 eq.1)).trans ((f a ha).trans (ite_eq_right ne)))))
end Packed674.Machine
end ScopePackedExtLimit
section ScopePackedBEEPFrontDual
namespace Packed674.BEEP
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm6.Balanced
open LeanVM.Parameters LeanVM.Protocol.Whir Lvm6.Subfield32.Fast Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7000
open Lvm6.Tower32 Lvm6.Ring32 Lvm6.Subfield32
theorem kernel_pair (a b : FE2) (u : Fin 4) :
    kernel [a,b] u.val =
      ![(1+a.toE2)*(1+b.toE2), a.toE2*(1+b.toE2),
        (1+a.toE2)*b.toE2,a.toE2*b.toE2] u := by
  fin_cases u <;> simp [kernel_cons,kernel_empty,sub_eq_add_neg,CharTwo.neg_eq]
def dualData (f : FE2 → FE2) (z y : FE2) : FE2 × FE2 × FE2 :=
  let sz := f z
  let sy := f (f y)
  ((sz+1)⁻¹,(sy+1)⁻¹,(sz+1)*(sy+1)*(z+sz)⁻¹*(y+sy)⁻¹)
theorem dualData_spec (s : E2 ≃+* E2) (f : FE2 → FE2) (ok : ∀ a, (f a).toE2 = s a.toE2) (z y : FE2) :
    (dualData f z y).1.toE2 = coord s z.toE2 ∧
    (dualData f z y).2.1.toE2 = coord (s.trans s) y.toE2 ∧
    (dualData f z y).2.2.toE2 = factor s z.toE2 * factor (s.trans s) y.toE2 := by
  simp only [dualData,FE2.toE2_inv,FE2.fe2_mul_eq,FE2.toE2_add,FE2.toE2_one,ok,
    coord,factor,RingEquiv.trans_apply]
  exact ⟨trivial,trivial,by ring⟩
theorem dual_apply (s : E2 ≃+* E2) (f : FE2 → FE2) (ok : ∀ a, (f a).toE2 = s a.toE2)
    (z y : FE2) (a b : E2) (hz : z.toE2 = a) (hy : y.toE2 = b)
    (na : a ≠ s a) (nb : b ≠ s (s b)) (u : Fin 4) :
    (dualData f z y).2.2.toE2 * kernel [(dualData f z y).1,(dualData f z y).2.1] u.val =
      ![low s a * low (s.trans s) b, high s a * low (s.trans s) b,
        low s a * high (s.trans s) b, high s a * high (s.trans s) b] u := by
  obtain ⟨x,v,w⟩ := dualData_spec s f ok z y
  rw [hz] at x w
  rw [hy] at v w
  rw [kernel_pair,w,x,v]
  exact (Packed674.tensor s (s.trans s) a b na nb u).symm
theorem dual_coordinates : dualCoordinates = dualData twist32 (FE2.ofK FK.x) ⟨0,1⟩ := rfl
theorem dual_spec (u : Fin 4) :
    dualCoordinates.2.2.toE2 * kernel [dualCoordinates.1,dualCoordinates.2.1] u.val = dual u := by
  have hz : (FE2.ofK FK.x).toE2 = ofK2 g := by rw [FE2.toE2_ofK,FK_x_toBF64]; rfl
  rw [dual_coordinates,dual]
  exact dual_apply sigma twist32 twist_correct (FE2.ofK FK.x) ⟨0,1⟩ (ofK2 g) Y hz rfl sigma_g sigma_Y u
end
end Packed674.BEEP
end ScopePackedBEEPFrontDual
end
section
namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm.FS Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open RowFold (Challenges)
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
def chainStage : XIR := .seq Chain.recover
  (.seq (Chain.guardedScan Chain.replayTab) (cpsIR Chain.copies))
theorem chain_static_of_parts (a : XIR) (tab : List Word) (cs : List (Bool × Nat × Nat))
    (ok : WF a ∧ NoLoopT a ∧ hasOut a = false ∧ sizeIR a ≤ 72500 ∧ ∀ t, cost a t ≤ 99000)
    (ht : tab.length = 1308) (hs : cs.length = 48) : SafeStage (.seq a (.seq (Chain.guardedScan tab) (cpsIR cs))) ∧ hasOut (.seq a (.seq (Chain.guardedScan tab) (cpsIR cs))) = false ∧
    sizeIR (.seq a (.seq (Chain.guardedScan tab) (cpsIR cs))) ≤ 88000 ∧ ∀ t, cost (.seq a (.seq (Chain.guardedScan tab) (cpsIR cs))) t ≤ 113000 + 240*t := by
  obtain ⟨wr,nr,or',sr,cr⟩ := ok
  obtain ⟨_,og,sg,cg⟩ := Chain.guarded_static _ ht
  have ha : SafeStage a :=
    ⟨wr,fun _ _ _ s _ _ _ _ _ => boundsOk_of_noLoopT' nr s⟩
  have b : SafeStage (cpsIR cs) :=
    ⟨wf_cpsIR _,fun _ _ _ s _ _ _ _ _ => boundsOk_of_noLoopT' (noLoopT_cpsIR _) s⟩
  refine ⟨ha.seq ((Chain.guarded_safe _ ht).seq b),?_,?_,?_⟩
  · simp only [hasOut,or',og,hasOut_cpsIR,Bool.or_self]
  · have u := sizeIR_cpsIR cs
    rw [hs] at u
    simp only [sizeIR]; omega
  · intro t
    have u := cost_cpsIR t cs
    rw [hs] at u
    have := cr t
    have := cg t
    simp only [cost]; omega
theorem chainStage_static : SafeStage chainStage ∧ hasOut chainStage = false ∧
    sizeIR chainStage ≤ 88000 ∧ ∀ t, cost chainStage t ≤ 113000 + 240*t :=
  chain_static_of_parts Chain.recover Chain.replayTab Chain.copies
    Chain.recover_static Chain.replayTab_length Chain.copies_static.1
theorem chainStage_sem (c : Digest) (π front : Proof) (L : Log) (s : St) {e : BEEP.Execution}
    (hp : π.size ≤ 8*outCap) (hq : ∀ x ∈ L, x.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64) (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (slot : rd s.M pLSlot = toWord (posL π.size)) (len : 19638 ≤ π.size)
    (clean : ¬ FullBad L) (expanded : Front.expand π = some front)
    (hist : Chain.HistoryAt L (Chain.virtual (Chain.sparseRestore π) front) (Chain.sparseRestore π) e) :
    let t := semXIR (crTape c π L) chainStage s
    X.Inv t.M ∧ Challenges 0 e.first.block.challenges t.M ∧
    Challenges 1 e.middle.block.challenges t.M ∧ Challenges 2 e.last.challenges t.M ∧
    ∀ z, regs ≤ z → (z < chB ∨ chEnd ≤ z) → (z < denseBase ∨ denseBase + 2236 ≤ z) →
      Chain.Outside z → rd t.M z = rd s.M z := by
  let I := crTape c π L
  let u := semXIR I Chain.recover s
  let v := semXIR I (Chain.guardedScan Chain.replayTab) u
  have hu : X.Inv u.M := inv_sem I Chain.recover_static.1 hs
  have hv : X.Inv v.M := inv_sem I (Chain.guarded_safe _ Chain.replayTab_length).wf hu
  have zu : XB.mem6B ≤ u.M.size := by unfold u; rw [size_sem]; exact hz
  have zv : XB.mem6B ≤ v.M.size := by unfold v; rw [size_sem]; exact zu
  obtain ⟨eq,fu⟩ := Chain.recover_sem c π front L s len hs (le_trans (by decide) hz) expanded
    (Front.expand_size expanded)
  have pl : rd u.M pLSlot = toWord (posL π.size) :=
    (fu _ (by decide) (.inl (by decide))).trans slot
  obtain ⟨ans,fv⟩ := Chain.guarded_sem c π L u hp (by omega) hq ht
    (BipBridge.notStateHit_of_notFullBad clean) hu zu pl
  change Dense.virtualOf π u = Chain.sparseVirtual π front at eq
  rw [eq] at ans
  obtain ⟨a,b,d,f⟩ := Chain.copied I hv zv (Chain.sparse_answers (by omega) (Front.expand_size expanded) ans) hist
  have inv := inv_sem I chainStage_static.1.wf hs
  dsimp only
  rw [chainStage,semXIR_seq,semXIR_seq] at inv ⊢
  exact ⟨inv,a,b,d,fun z hr hc hd ho =>
    (f z hr ho).trans ((fv z hr hc).trans (fu z hr hd))⟩
end Packed674.Machine
end
section
section ScopePackedBEEPFrontTwist
namespace Packed674.BEEP
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm6.Balanced
open LeanVM.Parameters LeanVM.Protocol.Whir Lvm6.Subfield32.Fast Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7000
theorem power_apply {F : Type} [Field F] (s : F ≃+* F) (x : F) (k : Fin 4) :
    powers s k x = ![x,s x,s (s x),s (s (s x))] k := by fin_cases k <;> rfl
theorem repeat_spec {F A : Type} [Field F] (s : F ≃+* F) (f : A → A) (decode : A → F)
    (ok : ∀ a, decode (f a) = s (decode a)) (k : Fin 4) (x : A) :
    decode (Nat.repeat f k.val x) = powers s k (decode x) := by
  rw [power_apply]
  fin_cases k
  · rfl
  · exact ok x
  · change decode (f (f x)) = _
    rw [ok,ok]; rfl
  · change decode (f (f (f x))) = _
    rw [ok,ok,ok]; rfl
theorem twist_spec (k : Fin 4) (x : FE2) :
    (twist k.val x).toE2 = twists k x.toE2 :=
  repeat_spec sigma twist32 FE2.toE2 twist_correct k x
theorem power_inverse {F : Type} [Field F] (s : F ≃+* F) (four : ∀ x, s (s (s (s x))) = x)
    (k : Fin 4) (x : F) : powers s ⟨(4-k.val)%4,by omega⟩ x = (powers s k).symm x := by
  apply (powers s k).injective
  rw [RingEquiv.apply_symm_apply,power_apply,power_apply]
  fin_cases k <;> first | rfl | exact four x
theorem twist_inverse (k : Fin 4) (x : FE2) :
    (twist ((4-k.val)%4) x).toE2 = (twists k).symm x.toE2 :=
  (twist_spec ⟨(4-k.val)%4,by omega⟩ x).trans (power_inverse sigma sigma_four k _)
theorem kernel_twist (k : Fin 4) (xs : List FE2) (i : Nat) :
    kernel (xs.map (twist k.val)) i = twists k (kernel xs i) := by
  induction xs generalizing i with
  | nil => simp [kernel_empty]
  | cons x xs ih =>
    rw [List.map_cons,kernel_cons,kernel_cons,ih,twist_spec,map_mul]
    split <;> simp
theorem cube_twist (k : Fin 4) (j : Nat) :
    (cubePtF 7 j).map (twist k.val) = cubePtF 7 j := by
  rw [cubePtF,List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  apply FE2.toE2_injective
  rw [Function.comp_apply,twist_spec]
  split <;> simp
end
end Packed674.BEEP
end ScopePackedBEEPFrontTwist
section ScopePackedExtLimitCost
namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Multiproof.TruncatedMerkle
set_option maxRecDepth 7000
set_option maxHeartbeats 450000
open LeanVM.Parameters
theorem setLimits_static (t : Nat) :
    SafeStage setLimits ∧ hasOut setLimits = false ∧ sizeIR setLimits ≤ 160 ∧
    cost setLimits t ≤ 160 + 10*t := by
  have wf (k) : WF (copyLimit k) := by
    simp +decide [copyLimit,reload,saveCut,WF,Prim.dst,crSep]
  refine ⟨⟨⟨wf_dynPLIR,lastWalk_wf,wf 1,wf 0⟩,
    fun c π L s hp hq ht inv sz =>
      (setLimits_run c π L s hp hq ht inv ((Nat.le_add_right ..).trans sz)).1⟩,?_⟩
  simp [setLimits,copyLimit,reload,saveCut,lastWalk,lastPre,lastBody,pinEntry,walkBody,ceil8Ps,
    sizeIR,cost,blkSteps,Aff.eval,hasOut,hasOut_dynPLIR,sizeIR_dynPLIR,cost_dynPLIR]
  omega
end Packed674.Machine
end ScopePackedExtLimitCost
section ScopePackedBEEPFrontAddress
namespace Packed674.BEEP
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm6.Balanced
open LeanVM.Parameters LeanVM.Protocol.Whir Lvm6.Subfield32.Fast Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7000
def projectedPoint (ws : List FE2) (j : Nat) :=
  [dualCoordinates.1,dualCoordinates.2.1] ++ ws.drop 6 ++ cubePtF 7 j ++ ws.take 6
theorem point_length (ws : List FE2) (len : ws.length = 12) (j : Nat) :
    (projectedPoint ws j).length = 21 := by simp [projectedPoint,cubePtF,len]
theorem address_kernel (ws : List FE2) (len : ws.length = 12) (j : Nat) (hj : j < 128)
    (i : Idx) (u : Fin 4) :
    dualCoordinates.2.2.toE2 * kernel (projectedPoint ws j) (address (i,u)).val =
      dual u * kernel ws i.val * (if i.val/4096 = j then 1 else 0) := by
  let pair := [dualCoordinates.1,dualCoordinates.2.1]
  let a := (address (i,u)).val
  have addr : a = 4 * (8192 * (i.val % 64) + i.val / 64) + u.val := rfl
  have size : i.val < 524288 := i.isLt
  have ls : (ws.drop 6).length = 6 := by simp [len]
  have lt : (ws.take 6).length = 6 := by simp [len]
  have lc : (cubePtF 7 j).length = 7 := by simp [cubePtF]
  have low : kernel pair a = kernel pair u.val := by
    apply kernel_congr
    change a%4 = u.val%4
    omega
  have mid : kernel (ws.drop 6) (a/4) = kernel (ws.drop 6) (i.val/64) := by
    apply kernel_congr
    rw [ls]; change a/4%64 = i.val/64%64
    omega
  have endp : kernel (ws.take 6) (a/32768) = kernel (ws.take 6) i.val := by
    apply kernel_congr
    rw [lt]; change a/32768%64 = i.val%64
    have upper : i.val/64 < 8192 := by omega
    have rem := Nat.mod_lt i.val (by decide : 0 < 64)
    have eq : a/32768 = i.val%64 := by omega
    rw [eq,Nat.mod_mod]
  have cube : kernel (cubePtF 7 j) (a/256) = if i.val/4096 = j then 1 else 0 := by
    rw [← kernel_mod,lc,show a/256%2^7 = i.val/4096 from last_seven i u,cube_kernel _ _ (by omega) hj]
  have alpha := kernel_append (ws.take 6) (ws.drop 6) i.val
  rw [List.take_append_drop,lt] at alpha
  change _ * kernel (pair ++ ws.drop 6 ++ cubePtF 7 j ++ ws.take 6) a = _
  rw [kernel_append,kernel_append,kernel_append,List.length_append,List.length_append,
    List.length_append,show pair.length = 2 from rfl,ls,lc,show (2:Nat)^2 = 4 from rfl,
    show (2:Nat)^(2+6) = 256 from rfl,show (2:Nat)^(2+6+7) = 32768 from rfl,low,mid,endp,cube,alpha]
  rw [← mul_assoc,← mul_assoc,← mul_assoc,show dualCoordinates.2.2.toE2 * kernel pair u.val = dual u from dual_spec u]
  ring
end
end Packed674.BEEP
end ScopePackedBEEPFrontAddress
section ScopePackedBEEPFrontPoint
namespace Packed674.BEEP
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm6.Balanced
open LeanVM.Parameters LeanVM.Protocol.Whir Lvm6.Subfield32.Fast Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7000
theorem project_point (cl : FClaim) (h : Ring.Claim.Mle 21 cl.dec)
    (ws : List FE2) (len : ws.length = 12) (j : Nat) (hj : j < 128) (k : Fin 4) :
    dualCoordinates.2.2.toE2 * (twists k).symm
      (cl.f ((projectedPoint ws j).map (twist k.val))).toE2 =
    ∑ i : Idx, column (frontWord cl) i k * kernel ws i.val * (if i.val/4096 = j then 1 else 0) := by
  rw [front_mle cl h _ (by rw [List.length_map,point_length ws len]),map_sum,mul_sum,address_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [column,sum_mul,sum_mul]
  refine sum_congr rfl fun u _ => ?_
  rw [map_mul,kernel_twist,RingEquiv.symm_apply_apply,mul_left_comm,
    address_kernel ws len j hj i u,← mul_assoc,← mul_assoc]
def frontArgs (ws : List FE2) := dualCoordinates.1 :: dualCoordinates.2.1 :: ws.drop 6
theorem point_map (ws : List FE2) (j : Nat) (k : Fin 4) :
    (frontArgs ws).map (twist k.val) ++ cubePtF 7 j ++ (ws.take 6).map (twist k.val) =
      (projectedPoint ws j).map (twist k.val) := by
  rw [projectedPoint,List.map_append,List.map_append,cube_twist]
  rfl
end
end Packed674.BEEP
end ScopePackedBEEPFrontPoint
section ScopePackedExtInitIndex
namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Multiproof.TruncatedMerkle
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 550000
def initStage := XIR.seq logIndex (.seq setLimits chainStage)
theorem index_below (c : Digest) (π : Proof) (L : Log) (s : St)
    (hp : π.size ≤ 8 * outCap) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64) (hInv : X.Inv s.M)
    (hMem : XB.mem6B + mpwX * (extractorInput c π L).length ≤ s.M.size)
    (z : Nat) (hr : regs ≤ z) (hz : z < XB.mem6B) (ne : z ≠ pLSlot) :
    rd (semXIR (crTape c π L) logIndex s).M z = rd s.M z := by
  let I := (extractorInput c π L).toArray
  have hπ7 : π.size + 7 < 2 ^ 64 := by unfold outCap at hp; omega
  have hpL60 : posL π.size ≤ 2^60 := by unfold posL; unfold outCap at hp; omega
  have hI4 : I.getD 4 0 = toWord π.size := by rw [getD_toArray, tape_getD4]
  have hpB : pLSlot < XB.mem6B := by decide
  obtain ⟨hM0,hz0,_,hPL0⟩ := dynPLIR_sem I s hInv (by omega) hπ7 hI4
  let s0 := semXIR I dynPLIR s
  have hPL : rd s0.M pLSlot = toWord (posL π.size) := by simpa [s0] using hPL0 pLSlot (by decide)
  have hlog := log_le_input c π L
  have hsz : XB.mem6B + L.length + L.length ≤ s0.M.size := by
    unfold s0; rw [hz0]; unfold mpwX at hMem; omega
  obtain ⟨he,_⟩ := idxIR4TDyn_eq_and_bounds (bX := XB.mem6B) (pLAddr := pLSlot)
    (pL := posL π.size) (by decide) hpB (by decide) hpL60 c π L rfl hq ht s0 hM0 hsz hPL
  change rd (semXIR I (idxIR4TDyn XB.mem6B pLSlot) s0).M z = _
  rw [he,idxIR4T_below hr hz (by decide) hpL60 c π L rfl hq ht s0 hM0 hsz]
  exact (hPL0 z hr).trans (ite_eq_right ne)
theorem readers {c : Digest} {π : Proof} {L : Log} {s : St}
    (hp : π.size ≤ 8 * outCap) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64) (hInv : X.Inv s.M)
    (hMem : XB.mem6B + mpwX * (extractorInput c π L).length ≤ s.M.size)
    (nonempty : 0 < L.length) (uniq : (L.map Prod.fst).Nodup) :
    let t := semXIR (crTape c π L) setLimits (semXIR (crTape c π L) logIndex s)
    ∃ r : Reader c π L, r.cutoff = L.length-1 ∧ ∀ k, BeforeRoot k r t.M := by
  let I := (extractorInput c π L).toArray
  let u := semXIR I logIndex s
  have hu : X.Inv u.M := inv_sem I index_safe.wf hInv
  have zu : XB.mem6B ≤ u.M.size := by unfold u; rw [size_sem]; omega
  have hpL60 : posL π.size ≤ 2^60 := by unfold posL; unfold outCap at hp; omega
  have sorted := (index_run c π L s hp hq ht hInv hMem).2
  change SortedT4 (posL π.size) I L (fun i => rd u.M (XB.mem6B+i)) at sorted
  change ∃ r : Reader c π L, r.cutoff = L.length-1 ∧ ∀ k, BeforeRoot k r (semXIR I setLimits u).M
  generalize hu1 : u = st at sorted hu zu ⊢
  clear hu1
  have zst : XB.mem6B ≤ (semXIR I setLimits st).M.size := by rw [size_sem]; exact zu
  obtain ⟨_,_,pl,sep,fr⟩ := setLimits_run c π L st hp hq ht hu zu
  let r : Reader c π L := ⟨XB.mem6B,pLSlot,posL π.size,L.length-1,
    fun i => rd st.M (XB.mem6B+i),by decide,by decide,by decide,by decide,hpL60,by omega,
    ⟨rfl,hq,ht⟩,sorted,uniq⟩
  refine ⟨r,rfl,fun k => ⟨zst,rfl,rfl,pl,?_,sep nonempty k⟩⟩
  intro i _
  have g : regs ≤ XB.mem6B := by decide
  have p : pLSlot < XB.mem6B := by decide
  exact fr (XB.mem6B+i) (by omega) (by omega) fun j => by
    have low : headerAddr j < XB.mem6B := by fin_cases j <;> decide
    omega
end Packed674.Machine
end ScopePackedExtInitIndex
section ScopePackedBEEPFrontDot
namespace Packed674.BEEP
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm6.Balanced
open LeanVM.Parameters LeanVM.Protocol.Whir Lvm6.Subfield32.Fast Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7000
open Machine
def DotAgrees (dot : Dot7) (cl : FClaim) :=
  ∀ lo hi : List FE2, ∀ vs : Array FE2, lo.length = 8 → hi.length = 6 →
    dot lo hi vs.toList vs = dot7 cl.f lo hi vs.toList
def frontComponent (dot : Dot7) (ws : List FE2) (p : Array FE2) (k : Nat) :=
  let vals := p.map (twist k)
  twist ((4-k)%4) (dot ((frontArgs ws).map (twist k)) ((ws.take 6).map (twist k)) vals.toList vals)
theorem twisted_get (p : Array FE2) (i : Nat) (hi : i < p.size) (k : Fin 4) :
    (((p.map (twist k.val)).toList.getD i 0).toE2) = twists k (highE p i) := by
  rw [Array.toList_map,List.getD_eq_getElem?_getD,List.getElem?_map,
    getElem?_pos p.toList i (by simpa using hi),Option.map_some,Option.getD_some,
    Array.getElem_toList,twist_spec,highE,getElem!_pos p i hi]
theorem component_at (dot : Dot7) (cl : FClaim) (ok : DotAgrees dot cl)
    (h : Ring.Claim.Mle 21 cl.dec) (ws : List FE2) (len : ws.length = 12)
    (p : Array FE2) (size : 128 ≤ p.size) (k : Fin 4) :
    dualCoordinates.2.2.toE2 * (frontComponent dot ws p k.val).toE2 =
      ∑ i : Idx, column (frontWord cl) i k * kernel ws i.val * highE p (i.val/4096) := by
  rw [frontComponent,twist_inverse,ok _ _ _ (by simp [frontArgs,len]) (by simp [len]),
    dot7,toE2_sumR,map_sum,mul_sum]
  have term (j : Nat) (hj : j ∈ range 128) :
      dualCoordinates.2.2.toE2 * (twists k).symm
        (cl.f ((frontArgs ws).map (twist k.val) ++ cubePtF 7 j ++ (ws.take 6).map (twist k.val)) *
          (p.map (twist k.val)).toList.getD j 0).toE2 =
      ∑ i : Idx, column (frontWord cl) i k * kernel ws i.val *
        (if i.val/4096 = j then 1 else 0) * highE p j := by
    have lt := mem_range.mp hj
    rw [FE2.fe2_mul_eq,map_mul,twisted_get _ _ (lt.trans_le size),RingEquiv.symm_apply_apply,
      ← mul_assoc,point_map,project_point _ h _ len j lt,sum_mul]
  rw [sum_congr rfl term,sum_comm]
  apply sum_congr rfl
  intro i _
  have lt : i.val/4096 < 128 := by have hi : i.val < 524288 := i.isLt; omega
  rw [sum_eq_single_of_mem (i.val/4096) (mem_range.mpr lt)]
  · simp
  · intro j _ ne; simp [Ne.symm ne]
end
end Packed674.BEEP
end ScopePackedBEEPFrontDot
section ScopeSparseTransport
namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm6 Lvm6.Balanced
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000
structure SparseInput (π : Proof) : Prop where
  fits : 20320 ≤ π.size
  front : Front.expand π = Front.expand (Chain.sparseRestore π)
  roots : ∀ k : Fin 3, π.extract (rootOffset k) (rootOffset k+32) =
    (Chain.sparseRestore π).extract (rootOffset k) (rootOffset k+32)
  tails : ∀ k : Fin 3, π.extract (highOffset k) (highOffset k+16*highCount k) =
    (Chain.sparseRestore π).extract (highOffset k) (highOffset k+16*highCount k)
theorem SparseInput.root {π : Proof} (s : SparseInput π) {k : Fin 3} {r : Digest}
    (h : RootBytes k (Chain.sparseRestore π) r) : RootBytes k π r := by
  obtain ⟨u,ep,ek,_,er⟩ := h.bytes
  refine ⟨{u with pi := π},rfl,ek,?_,?_⟩
  · change u.k+32 ≤ π.size
    rw [ek]
    exact (by fin_cases k <;> decide : rootOffset k+32 ≤ 20320).trans s.fits
  · rw [←er]
    simp only [Wire.seedRoot,ek,ep,s.roots]
theorem SparseInput.high {π : Proof} (s : SparseInput π) {k : Fin 3} {p : Array FE2}
    (h : HighBytes k (Chain.sparseRestore π) p) : HighBytes k π p := by
  have len : highOffset k + 16 * highCount k ≤ π.size :=
    (by fin_cases k <;> decide : highOffset k + 16 * highCount k ≤ 20320).trans s.fits
  refine ⟨len,?_⟩
  intro i hi
  rw [←readE_slice π _ _ (16*i) len (by omega),s.tails,
    readE_slice _ _ _ (16*i) h.len (by omega)]
  exact h.data i hi
end Packed674.Machine
end ScopeSparseTransport
section ScopePackedExtInit
namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm.FS Lvm6 Lvm6.X Lvm6.CompactB
open Lvm6.Balanced Layer Adaptive.DensePruning
open RowFold (Challenges challenge)
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 550000
theorem Chain.At.log_pos {L : Log} {v : Proof} {p : ℕ} {d : Digest} (a : Chain.At L v p d) :
    0 < L.length := by
  have ha := a.answer
  have hp := a.pos
  cases p with
  | zero => omega
  | succ n =>
    rw [fmPrev,fmAns_eq,Option.bind_eq_some_iff] at ha
    obtain ⟨_,_,h⟩ := ha
    rw [Option.map_eq_some_iff] at h
    obtain ⟨_,hx,_⟩ := h
    exact List.length_pos_of_mem (List.mem_of_find?_eq_some hx)
def InitFrame (M N : Mem) := ∀ z, 2^32 ≤ z → z < 2^33 → rd N z = rd M z
theorem InitFrame.points {M N : Mem} (frame : InitFrame M N) (k : Fin 3) (j : Position k) :
    DomainLog.point N k.val j.val = DomainLog.point M k.val j.val := by
  have b : j.val < 2^23 := lt_of_lt_of_le j.isLt (by fin_cases k <;> decide)
  have f (i : Nat) (hi : i ≤ 4) :
      rd N (DomainLog.slot k.val (j.val / 4) + i) = rd M (DomainLog.slot k.val (j.val / 4) + i) := by
    have := k.isLt
    apply frame <;> unfold DomainLog.slot DomainLog.base <;> omega
  unfold DomainLog.point
  rw [f 4 le_rfl,f (j.val%4) (by omega)]
theorem across_chain {M N : Mem} (fr : ∀ z, regs ≤ z → (z < chB ∨ chEnd ≤ z) →
    (z < denseBase ∨ denseBase + 2236 ≤ z) → Chain.Outside z → rd N z = rd M z)
    (z : Nat) (hz : z = pLSlot ∨ (2^32 ≤ z ∧ z < challenge 0 0) ∨ XB.mem6B ≤ z) :
    rd N z = rd M z := by
  have p : regs ≤ pLSlot ∧ pLSlot < denseBase ∧ chEnd ≤ pLSlot ∧
      denseBase + 2236 ≤ 2^32 ∧ pLSlot < 2^32 ∧ 2^32 ≤ XB.mem6B := by decide
  refine fr z (by omega) (.inr (by omega)) (by omega) ?_
  intro k
  rcases hz with h|h|h
  · rw [h]; fin_cases k <;> decide
  · exact .inl (lt_of_lt_of_le h.2 (by fin_cases k <;> decide))
  · exact .inr (le_trans (by fin_cases k <;> decide) h)
theorem initStage_sem (c : Digest) (π front : Proof) (L : Log) (s : St) {e : BEEP.Execution}
    (hp : π.size ≤ 8*outCap) (hq : ∀ x ∈ L, x.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64) (hs : X.Inv s.M)
    (hz : XB.mem6B + mpwX * (extractorInput c π L).length ≤ s.M.size)
    (len : 19638 ≤ π.size) (clean : ¬ FullBad L) (expanded : Front.expand π = some front)
    (hist : Chain.HistoryAt L (Chain.virtual (Chain.sparseRestore π) front) (Chain.sparseRestore π) e) :
    let t := semXIR (crTape c π L) initStage s
    X.Inv t.M ∧ (∃ r : Reader c π L, r.cutoff = L.length-1 ∧ ∀ k, BeforeRoot k r t.M) ∧
    Challenges 0 e.first.block.challenges t.M ∧ Challenges 1 e.middle.block.challenges t.M ∧
    Challenges 2 e.last.challenges t.M ∧ InitFrame s.M t.M := by
  rw [initStage,semXIR_seq,semXIR_seq]
  let I := crTape c π L
  let u := semXIR I logIndex s
  let v := semXIR I setLimits u
  have hu : X.Inv u.M := inv_sem I index_safe.wf hs
  have zu : XB.mem6B ≤ u.M.size := by unfold u; rw [size_sem]; omega
  have zv : XB.mem6B ≤ v.M.size := by unfold v; rw [size_sem]; exact zu
  obtain ⟨_,hv,pl,_,fv⟩ := setLimits_run c π L u hp hq ht hu zu
  have result := chainStage_sem c π front L v hp hq ht hv zv pl len clean expanded hist
  have room : XB.mem6B ≤ (semXIR I chainStage v).M.size := by rw [size_sem]; exact zv
  dsimp only at result ⊢
  generalize semXIR I chainStage v = finalState at room result ⊢
  obtain ⟨hi,h₀,h₁,h₂,fr⟩ := result
  have keep := across_chain fr
  obtain ⟨r,cut,roots⟩ := readers hp hq ht hs hz hist.first.state.log_pos hist.first.state.unique
  refine ⟨hi,⟨r,cut,fun k => ?_⟩,h₀,h₁,h₂,?_⟩
  · have pre : BeforeRoot k r v.M := roots k
    refine ⟨?_,pre.base,pre.slot,?_,?_,?_⟩
    · exact room
    · exact (keep r.slot (.inl pre.slot)).trans pre.ptr
    · intro a ha
      exact (keep (r.base+a) (.inr (.inr (by rw [pre.base]; omega)))).trans (pre.index a ha)
    · exact (keep (headerAddr k) (.inr (.inl (by fin_cases k <;> decide)))).trans pre.sep
  · intro z hlo hhi
    have low : regs ≤ 2^32 ∧ pLSlot < 2^32 ∧ 2^33 ≤ XB.mem6B ∧ 2^33 ≤ challenge 0 0 := by decide
    have sep (k : Fin 3) : z ≠ headerAddr k := by
      have hk : 2^33 ≤ headerAddr k := by fin_cases k <;> decide
      omega
    exact (keep z (.inr (.inl ⟨hlo,by omega⟩))).trans
      ((fv z (by omega) (by omega) sep).trans
        (index_below c π L s hp hq ht hs hz z (by omega) (by omega) (by omega)))
end Packed674.Machine
end ScopePackedExtInit
section ScopePackedBEEPFrontProject
namespace Packed674.BEEP
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm6.Balanced
open LeanVM.Parameters LeanVM.Protocol.Whir Lvm6.Subfield32.Fast Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7000
open Machine
def sumFour (f : Nat → FE2) (r scale : FE2) : FE2 := Id.run do
  let mut total : FE2 := 0
  let mut power : FE2 := 1
  for k in [:4] do
    total := total + power * f k
    power := power * r
  return total * scale
theorem sumFour_eq (f : Nat → FE2) (r scale : FE2) :
    (sumFour f r scale).toE2 = ∑ k : Fin 4, r.toE2 ^ k.val * (scale.toE2 * (f k.val).toE2) := by
  simp only [sumFour,Id.run,Std.Legacy.Range.forIn_eq_forIn_range',
    List.forIn_pure_yield_eq_foldl,pure_bind,Fin.sum_univ_four]
  change ((0+1*f 0+1*r*f 1+1*r*r*f 2+1*r*r*r*f 3)*scale).toE2 =
    r.toE2^0*(scale.toE2*(f 0).toE2)+r.toE2^1*(scale.toE2*(f 1).toE2)+
    r.toE2^2*(scale.toE2*(f 2).toE2)+r.toE2^3*(scale.toE2*(f 3).toE2)
  simp only [FE2.toE2_add,FE2.fe2_mul_eq,FE2.toE2_zero,FE2.toE2_one]
  ring
theorem project_spec (dot : Dot7) (cl : FClaim) (ok : DotAgrees dot cl)
    (h : Ring.Claim.Mle 21 cl.dec) (eq : Equation)
    (len : eq.alphas.toList.length = 12) (size : 128 ≤ eq.poly.size) :
    (projectWith dot eq).toE2 =
      ∑ i : Idx, (∑ k : Fin 4, eq.lambda.toE2 ^ k.val * column (frontWord cl) i k) *
        (kernel eq.alphas.toList i.val * highE eq.poly (i.val/4096)) := by
  have formula : projectWith dot eq =
      sumFour (frontComponent dot eq.alphas.toList eq.poly) eq.lambda dualCoordinates.2.2 := rfl
  rw [formula,sumFour_eq]
  simp_rw [component_at dot cl ok h _ len _ size,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_mul]
  apply sum_congr rfl
  intro k _
  simp only [mul_assoc]
end
end Packed674.BEEP
end ScopePackedBEEPFrontProject
section ScopePackedExtInitScan
namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm.FS Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive.DensePruning DomainLog
open RowFold (Challenges)
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 550000
theorem initStage_scan (c : Digest) (π front : Proof) (L : Log) {e : BEEP.Execution}
    (hp : π.size ≤ 8*outCap) (hq : ∀ x ∈ L, x.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64)
    (len : 19638 ≤ π.size) (clean : ¬ FullBad L) (expanded : Front.expand π = some front)
    (hist : Chain.HistoryAt L (Chain.virtual (Chain.sparseRestore π) front) (Chain.sparseRestore π) e) :
    let s := semXIR (crTape c π L) (scan 2) (initStFinal (extractorInput c π L))
    let t := semXIR (crTape c π L) initStage s
    X.Inv t.M ∧ (∃ r : Reader c π L, r.cutoff = L.length-1 ∧ ∀ k, BeforeRoot k r t.M) ∧
    Challenges 0 e.first.block.challenges t.M ∧ Challenges 1 e.middle.block.challenges t.M ∧
    Challenges 2 e.last.challenges t.M ∧
    (∀ j : Position 2, DomainLog.point t.M 2 j.val = ((tree 2).point j.val).runLog L) ∧
    (∀ k : Fin 3, k.val < 2 → ∀ g < groups k.val, rd t.M (DomainLog.slot k.val g + 4) = 0) := by
  let I := crTape c π L
  let x := extractorInput c π L
  let initialState := initStFinal x
  let s := semXIR I (scan 2) initialState
  obtain ⟨hi,hz,h0⟩ := initial_spec x
  have inv : X.Inv s.M := inv_sem I (scan_static 2).1 hi
  have sz : XB.mem6B + mpwX * x.length ≤ s.M.size := by
    unfold s; rw [size_sem]; exact (initStFinal_size x).ge
  obtain ⟨ok,⟨r,cut,roots⟩,a,b,d,f⟩ := initStage_sem c π front L s hp hq ht inv sz len clean expanded hist
  refine ⟨ok,⟨r,cut,roots⟩,a,b,d,fun j => (f.points 2 j).trans ?_,?_⟩
  · refine scan_exact r (by unfold outCap at hp; omega) hist.first.state.unique initialState hi hz ?_ j
    intro g _
    exact h0 _ (by unfold DomainLog.slot DomainLog.base regs; omega)
  · intro k hk g hg
    have hg' := lt_of_lt_of_le hg (groups_le _)
    have h : 2^32 ≤ DomainLog.slot k.val g + 4 ∧ DomainLog.slot k.val g + 4 < base 2 := by
      unfold DomainLog.slot DomainLog.base; omega
    have hr : regs ≤ DomainLog.slot k.val g + 4 := le_trans (by decide) h.1
    exact (f _ h.1 (lt_trans h.2 (by decide))).trans
      ((scan_frame I initialState hi hz (by decide : 2 < 3) ⟨hr,.inl h.2⟩).trans (h0 _ hr))
end Packed674.Machine
end ScopePackedExtInitScan
section ScopePackedBEEPFrontWeight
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
def weightedLanes {ι : Type} [Fintype ι] (g : ι → Weight) (f : ι → E2) : Weight where
  toFun T := ∑ i : ι, f i * g i T
  map_add' := by
    intro x y
    simp only [map_add,mul_add,sum_add_distrib]
  map_smul' := by
    intro r x
    simp only [map_smul,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _
theorem weightedLanes_apply {ι : Type} [Fintype ι] (g : ι → Weight) (f : ι → E2) (T : Tup E2 4) :
    weightedLanes g f T = ∑ i : ι, f i * g i T := rfl
def combineLanes (f : Idx → E2) : Weight :=
  weightedLanes (fun i : Idx => laneCoefficient 4 15 (i.val%16) (i.val/16)) f
def frontWeight (w : Addr → E2) (r : E2) : Weight :=
  combineLanes (fun i => ∑ k : Fin 4, r ^ k.val * column w i k)
theorem frontWeight_apply (w : Addr → E2) (r : E2) (T : Tup E2 4) :
    frontWeight w r T = ∑ i : Idx, (∑ k : Fin 4, r ^ k.val * column w i k) *
      laneCoefficient 4 15 (i.val%16) (i.val/16) T := by
  rw [frontWeight,combineLanes,weightedLanes_apply]
theorem frontWeight_eval (w : Addr → E2) (r : E2) (T : Tup E2 4) :
    frontWeight w r T =
      ∑ i : Idx, (∑ k : Fin 4, r ^ k.val * column w i k) * stackPacked T i := by
  rw [frontWeight_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [stackPacked,interleaved_eq,show bits 0 = 15 from rfl]
theorem front_ignores (w : Addr → E2) (r : E2) : Ignores 15 (frontWeight w r) := by
  intro v a
  rw [frontWeight_apply,frontWeight_apply]
  refine sum_congr rfl fun i _ => ?_
  have hi : i.val/16 < 2^15 := by have hi : i.val < 524288 := i.isLt; omega
  rw [lane_inverse 15 (by decide) (by decide) _ _ _ _ hi,
    lane_exact 15 (by decide) _ _ _ _ hi]
theorem woven_kernel (a : Block) (v : Nat → E2) (i : Nat) :
    woven a.alphas v i = kernel a.alphas i * v (i/16) := by
  rw [woven,← kernel_mod a.alphas i,show a.alphas.length = 4 from rfl,
    lane_kernel a.alphas (by rfl)]
  rfl
theorem lane_view (a b c : Block) (poly : Array FE2) (i : Idx) :
    laneCoefficient 4 15 (i.val%16) (i.val/16)
      (fun x => laneProduct a.alphas x • baseView b c poly) =
    kernel (a.alphas ++ b.alphas ++ c.alphas) i.val * highE poly (i.val/4096) := by
  have hi : i.val/16 < 2^15 := by have hi : i.val < 524288 := i.isLt; omega
  rw [baseView,show 4+(4+7) = 15 from rfl]
  rw [lane_exact 15 (by decide) _ (laneProduct a.alphas) _ _ hi]
  change woven a.alphas (woven b.alphas (woven c.alphas (highE poly))) i.val = _
  rw [woven_kernel,woven_kernel,woven_kernel,kernel_append,kernel_append,
    List.length_append,show a.alphas.length = 4 from rfl,show b.alphas.length = 4 from rfl,
    Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,show (16:Nat)*16*16=4096 from rfl,
    show (2:Nat)^4=16 from rfl,show (2:Nat)^(4+4)=16*16 from rfl,mul_assoc,mul_assoc]
end
end Packed674.BEEP
end ScopePackedBEEPFrontWeight
section ScopePackedBEEPFrontCapture
namespace Packed674.BEEP
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm6.Balanced
open LeanVM.Parameters LeanVM.Protocol.Whir Lvm6.Subfield32.Fast Finset
open Lvm6.Inner4Ary.Asm (tiPure4 tiLeaf4Copy1)
open Lvm6.PhB Lvm6.Tower32
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 7000
open Lvm.FS Lvm.Replay
open Lvm6.CompactB
def frontWitness := Packed674.Compact.retained
def Observes (v : VF (FE2 × Dot7)) (w : VF (FClaim × Dot7)) : Prop :=
  ∀ pi acc rest t dot, v pi acc = some ((t,dot),rest) →
    ∃ cl, w pi acc = some ((cl,dot),rest) ∧ cl.v = t ∧ DotAgrees dot cl ∧ Ring.Claim.Mle 21 cl.dec
theorem Observes.bind {A : Type} {f : VF A} {g : A → VF (FE2 × Dot7)} {k : A → VF (FClaim × Dot7)}
    (h : ∀ a, Observes (g a) (k a)) : Observes (VF.bind f g) (VF.bind f k) := by
  intro pi acc rest t dot run
  obtain ⟨⟨a,mid⟩,read,tail⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨cl,continuation,ok⟩ := h a pi mid rest t dot tail
  exact ⟨cl,Option.bind_eq_some_iff.mpr ⟨(a,mid),read,continuation⟩,ok⟩
theorem Observes.guard {b : Bool} {v : VF (FE2 × Dot7)} {w : VF (FClaim × Dot7)}
    (h : Observes v w) : Observes (VF.guard b v) (VF.guard b w) := by
  cases b
  · intro pi acc rest t dot run; contradiction
  · exact h
theorem witness_observes (x : Hdr) (_reg : regChkB tiPure4 tiLeaf4Copy1 = true) :
    Observes (Front.frontClaim x) (frontWitness x) := by
  unfold Front.frontClaim frontWitness
  unfold Packed674.Compact.observe Packed674.Compact.retained
  refine Observes.guard (Observes.bind fun a => ?_)
  intro pi acc rest t dot h
  simp only [Packed674.Compact.Result.outputs_eq, VF.pure,Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨⟨rfl,rfl⟩,rfl⟩ := h
  exact ⟨Packed674.Unified.Terminal.Grid.physical (a.claim x),rfl,rfl,a.agrees x,
    Packed674.Unified.Terminal.Grid.physical_mle _ (a.mle x)⟩
end
end Packed674.BEEP
end ScopePackedBEEPFrontCapture
section ScopePackedExtCascadeFrame
namespace Packed674.Machine.Cascade
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced RowFold Adaptive.DensePruning Layer DomainLog
open LeanVM.Parameters LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000
variable {c : Digest} {π : Proof} {L : Log} {r : Reader c π L} {e : BEEP.Execution}
  {M N : Mem} {n m : Nat} {k : Fin 3}
def Held (n m z : Nat) : Prop :=
  z = pLSlot ∨ XB.mem6B ≤ z ∨ (2^32 ≤ z ∧ z < DomainLog.base m) ∨
    (headerAddr 0 ≤ z ∧ z < headerAddr 0 + 8*n) ∨
    (challenge 0 0 ≤ z ∧ z < RowFold.coeffBase)
def Fixed (n m : Nat) (M N : Mem) := ∀ z, Held n m z → rd N z = rd M z
def Clear (k : Fin 3) (M : Mem) :=
  ∀ g < groups k.val, rd M (DomainLog.slot k.val g + 4) = 0
def Points (k : Fin 3) (L : Log) (M : Mem) :=
  ∀ j : Position k, DomainLog.point M k.val j.val = ((tree k).point j.val).runLog L
structure Carry (n m : Nat) (r : Reader c π L) (e : BEEP.Execution) (M : Mem) : Prop where
  mem : XB.mem6B ≤ M.size
  roots : ∀ i : Fin 3, i.val < n → BeforeRoot i r M
  clear : ∀ i : Fin 3, i.val < m → Clear i M
  first : Challenges 0 e.first.block.challenges M
  middle : Challenges 1 e.middle.block.challenges M
  last : Challenges 2 e.last.challenges M
theorem Held.bounds {z : Nat} (a : Held n m z) (hn : n ≤ 3) (hm : m ≤ 3) :
    regs ≤ z ∧ (z < RowFold.coeffBase ∨ XB.mem6B ≤ z) ∧ Persistent z := by
  unfold Held at a
  unfold Persistent
  have b : regs ≤ pLSlot ∧ pLSlot < 2^32 ∧ 2^32 < Rows.countAddr ∧
      DomainLog.base 3 ≤ Rows.countAddr ∧ Rows.positions+65554 ≤ headerAddr 0 ∧
      headerAddr 0 + 24 ≤ challenge 0 0 ∧ challenge 0 0 < RowFold.coeffBase ∧
      Rows.countAddr < headerAddr 0 ∧ Rows.countAddr < RowFold.coeffBase ∧ RowFold.coeffBase ≤ Samples.base ∧
      Samples.base < XB.mem6B := by decide
  unfold DomainLog.base at a b
  omega
theorem Fixed.challenges {cs : Array (FE2 × FE2)} (f : Fixed n m M N)
    (a : Challenges k cs M) : Challenges k cs N := by
  refine ⟨a.1,fun j hj => ?_⟩
  have lo : challenge 0 0 ≤ challenge k j := by unfold challenge; simp; omega
  have hi : challenge k j + 3 < RowFold.coeffBase := by
    unfold challenge RowFold.coeffBase
    have := k.isLt
    have lim : rounds k = 4 := by fin_cases k <;> decide
    omega
  have h (z : Nat) (l : challenge k j ≤ z) (u : z ≤ challenge k j + 3) :=
    f z (.inr (.inr (.inr (.inr ⟨by omega,by omega⟩))))
  exact ⟨(rdE2_of_frame (h _ (by omega) (by omega)) (h _ (by omega) (by omega))).trans (a.2 j hj).1,
    (rdE2_of_frame (h _ (by omega) (by omega)) (h _ (by omega) (by omega))).trans (a.2 j hj).2⟩
theorem Carry.keep {n' m' : Nat} (a : Carry n m r e M) (hn : n' ≤ n) (hm : m' ≤ m)
    (sz : N.size = M.size) (f : Fixed n' m' M N) : Carry n' m' r e N := by
  have hz : XB.mem6B ≤ N.size := sz.symm ▸ a.mem
  refine ⟨hz,?_,?_,f.challenges a.first,f.challenges a.middle,f.challenges a.last⟩
  · intro l hl
    have p := a.roots l (hl.trans_le hn)
    refine ⟨hz,p.base,p.slot,(f _ (.inl p.slot)).trans p.ptr,?_,?_⟩
    · intro i hi
      exact (f _ (.inr (.inl (by rw [p.base]; omega)))).trans (p.index i hi)
    · exact (f _ (.inr (.inr (.inr (.inl (by unfold headerAddr; simp; omega)))))).trans p.sep
  · intro l hl g hg
    have hg' := hg.trans_le (groups_le _)
    exact (f _ (.inr (.inr (.inl (by unfold DomainLog.slot DomainLog.base; omega))))).trans
      (a.clear l (hl.trans_le hm) g hg)
theorem Carry.retain (a : Carry k.val k.val r e M) (sz : N.size = M.size)
    (h : Retains M N) : Carry k.val k.val r e N :=
  a.keep le_rfl le_rfl sz fun z hz => h z (hz.bounds k.isLt.le k.isLt.le).2.2
end Packed674.Machine.Cascade
end ScopePackedExtCascadeFrame
section ScopePackedBEEPFrontBatch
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
def stackValue (z : Idx → E2) (w : Addr → E2) :=
  ∑ i : Addr, w i * ofK2 (Packed674.decode z i)
def mixAnswers (v : ByteArray) (i : Nat) := (readE v (16*i)).toE2
def firstBatch (t : E2) (v : ByteArray) (r : E2) :=
  ∑ k, inferred sigma t (mixAnswers v 0) (mixAnswers v 1) (mixAnswers v 2) k * r ^ k.val
def mixLoss (T : Tup E2 4) (w : Addr → E2) (t : E2) (v : ByteArray) : Finset (Fin 1 → E2) :=
  if t = stackValue (stackPacked T) w then ∅ else
    (univ.filter fun r : E2 => firstBatch t v r = frontWeight w r T).image (fun r _ => r)
theorem mixLoss_bound (T : Tup E2 4) (w : Addr → E2) (t : E2) (v : ByteArray) :
    (mixLoss T w t v).card ≤ 3 := by
  rw [mixLoss]
  split
  · simp
  next h =>
    refine card_image_le.trans ?_
    simp_rw [firstBatch,frontWeight_eval]
    exact decoded_batch_bound _ _ _ _ _ _ h
theorem mixLoss_price (T : Tup E2 4) (w : Addr → E2) (t : E2) (v : ByteArray) :
    (mixLoss T w t v).card * 2^128 ≤ 4 * (2^128)^1 :=
  (Nat.mul_le_mul_right _ (mixLoss_bound T w t v)).trans (by decide)
theorem stack_holds (z : Idx → E2) (cl : FClaim)
    (value : cl.v.toE2 = stackValue z (frontWord cl)) :
    Ring.Claim.Holds 21 cl.dec (fun u => stackOf z (bitsToNat u)) := by
  unfold Ring.Claim.Holds
  rw [show cl.dec.2 = cl.v.toE2 from rfl,value,stackValue]
  refine Fintype.sum_equiv (bitsEquiv 21) _ _ fun u => ?_
  have eq : laneBits 21 (bitsEquiv 21 u).val = u := by
    apply (bitsEquiv 21).injective
    exact Fin.ext ((bitsEquiv_val _).trans (lane_number 21 _ (bitsEquiv 21 u).isLt))
  have decoded (i : Addr) : stackOf z i.val = Packed674.decode z i := by
    rw [stackOf,dite_eq_left i.isLt]
  rw [frontWord,eq]
  dsimp only
  rw [← bitsEquiv_val,decoded]
end
end Packed674.BEEP
end ScopePackedBEEPFrontBatch
section ScopePackedBEEPFrontFinish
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
open Wire
theorem extract_high (p : Array FE2) (hp : 128 ≤ p.size) (j : Nat) (hj : j < 128) :
    highE (p.extract 0 128) j = highE p j := by
  rw [highE,highE,getElem!_pos _ _ (by rw [Array.size_extract]; omega),
    Array.getElem_extract,getElem!_pos p j (by omega)]
  simp only [Nat.zero_add]
namespace Execution
variable {L : Log} {c : Cursor} {target : FE2} {initial : Digest × Array Packed674.Sample}
    {eq : Equation} {e : Execution}
theorem Run.front (run : e.Run L c target initial eq) {dot : Dot7} {cl : FClaim}
    (ok : DotAgrees dot cl) (mle : Ring.Claim.Mle 21 cl.dec)
    (test : (projectWith dot eq == eq.required) = true) :
    projected e.first.block (frontWeight (frontWord cl) eq.lambda.toE2)
      (baseView e.middle.block e.last e.poly) = eq.required.toE2 := by
  have hp : 128 ≤ e.poly.size := by unfold poly; rw [run.last.size]; decide
  have size : 128 ≤ eq.poly.size := by rw [run.low,Array.size_extract]; omega
  have len : eq.alphas.toList.length = 12 := by rw [run.all_alphas]; simp [Block.alphas]
  have result := project_spec dot cl ok mle eq len size
  rw [eq_of_beq test,run.all_alphas,run.low] at result
  rw [result,projected_expand]
  rw [frontWeight_apply]
  refine sum_congr rfl fun i _ => ?_
  have hi : i.val/4096 < 128 := by have hi : i.val < 524288 := i.isLt; omega
  rw [lane_view,extract_high _ hp _ hi]
end Execution
end
end Packed674.BEEP
end ScopePackedBEEPFrontFinish
section ScopePackedBEEPFrontSpec
namespace Packed674.BEEP
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm6.Balanced
open LeanVM.Parameters LeanVM.Protocol.Whir Lvm6.Subfield32.Fast Finset
open Lvm6.Inner4Ary.Asm (tiPure4 tiLeaf4Copy1 guardInner4All)
open Lvm6.PhB Lvm6.Tower32
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
open Lvm.FS Lvm.Replay
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Packed674.Unified.Terminal
def frontProgram (x : Hdr) : VerifierProgram StackClaim6 :=
  Packed674.Unified.Terminal.Grid.Compact.front Packed674.Compact.columns liveLay x
def frontFast (x : Hdr) : VF FClaim :=
  Packed674.Unified.Terminal.Grid.Compact.fast Packed674.Compact.eval phiFastPure4 phiFastLeaf4 x
theorem tw_front (x : Hdr) (flag : Lvm6.V.flagB = true) (checked : liveOk = true) :
    TwinF FClaim.dec (frontProgram x) (frontFast x) := by
  unfold Lvm6.V.flagB at flag
  simp only [Bool.and_eq_true] at flag
  obtain ⟨⟨⟨⟨⟨⟨hg,_⟩,_⟩,kc₀⟩,kc₁⟩,_⟩,_⟩ := flag
  have hi := instOkB_dep_fast hg kc₀ kc₁ x
  exact Packed674.Unified.Terminal.Grid.Compact.fast_twin Packed674.Compact.columns x
    (Packed674.Compact.eval_ok checked) hi.phi0 hi.phi1
end
end Packed674.BEEP
end ScopePackedBEEPFrontSpec
end
