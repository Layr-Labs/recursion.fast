import TagTransport
import PackedBEEPReduction
import PackedBundle0345
import PackedBundle0349
import PackedBundle0348
import PackedBundle0307
import PackedBundle0308
import PackedBundle0339

section ScopePackedBEEPCandidate


namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Recovery
open scoped Classical
noncomputable section
set_option maxRecDepth 5000

variable {c : Digest} {π : Proof} {L : Log}

-- The initial invariant only needs the public weight, seed tests and completed chart data.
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
  .seq (readRoot k) (.seq (beginRoot k) (.seq (findCut k) (PolyLog.load k)))

theorem stageInputs_static (k : Fin 3) (t : Nat) :
    SafeStage (stageInputs k) ∧ hasOut (stageInputs k) = false ∧
    sizeIR (stageInputs k) ≤ 6121 ∧ cost (stageInputs k) t ≤ 13363 + 19*t := by
  obtain ⟨a,b,c,d⟩ := readRoot_static k t
  obtain ⟨e,_,f,g,h,i⟩ := beginRoot_static k t
  obtain ⟨j,l,m,n⟩ := findCut_static k t
  obtain ⟨o,p,q,r⟩ := PolyLog.load_static k t
  have init : SafeStage (beginRoot k) := ⟨e,fun _ _ _ s _ _ _ _ _ => boundsOk_of_noLoopT' f s⟩
  refine ⟨a.seq (init.seq (j.seq o)),by simp only [stageInputs,hasOut,b,g,l,p,Bool.or_self],?_,?_⟩
  · rw [show lookMchgDynSize 0 = 370 by decide] at m
    simp only [stageInputs,sizeIR]; omega
  · rw [show lookMchgDynCost 0 = 7612 by decide] at n
    simp only [stageInputs,cost]; omega

def prepareInputs (chain : XIR) (k : Fin 3) : XIR :=
  if k = 2 then .seq chain (stageInputs k) else stageInputs k

theorem terminal_resources (chain : XIR) (safe : SafeStage chain) (quiet : hasOut chain = false)
    (size : sizeIR chain ≤ 211428) (steps : ∀ t, cost chain t ≤ 233973895502952 + 252*t) :
    TerminalOk (indexed (ingest (stagedSetup (prepareInputs chain))) finish) ∧
    sizeIR (indexed (ingest (stagedSetup (prepareInputs chain))) finish) ≤ 793000 := by
  apply staged_resources
  · intro i
    unfold prepareInputs
    split
    · exact safe.seq (stageInputs_static i 0).1
    · exact (stageInputs_static i 0).1
  · intro i
    unfold prepareInputs
    split <;> simp only [hasOut,quiet,(stageInputs_static i 0).2.1,Bool.or_self]
  · have := (stageInputs_static 0 0).2.2.1
    have := (stageInputs_static 1 0).2.2.1
    have := (stageInputs_static 2 0).2.2.1
    simp only [prepareInputs,show (0 : Fin 3) ≠ 2 by decide,show (1 : Fin 3) ≠ 2 by decide,
      ↓reduceIte,sizeIR]
    omega
  · intro t
    have := (stageInputs_static 0 t).2.2.2
    have := (stageInputs_static 1 t).2.2.2
    have := (stageInputs_static 2 t).2.2.2
    specialize steps t
    simp only [prepareInputs,show (0 : Fin 3) ≠ 2 by decide,show (1 : Fin 3) ≠ 2 by decide,
      ↓reduceIte,cost]
    omega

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

-- No weight or later challenge is needed to pick a candidate. The seed has
-- already been answered when the next position request is submitted.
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
    (high : PolyLog.Source k pi L p) (e : RootEntry (tree k) L root j) (bound : j.val < r.cutoff)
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
  obtain ⟨it,hp,fr⟩ := high.read r w iw sw.mem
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

-- Logical commitment lookup also applies to logs outside the extractor's tape domain.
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
    (sep : s.query.size ≠ 69 ∧ s.query.size ≠ 261) (query : s.query = Wire.seedQuery c) {t : Log} (hist : History L s.query t)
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
    (sep : s.query.size ≠ 69 ∧ s.query.size ≠ 261) (query : s.query = Wire.seedQuery c) {t : Log} (hist : History L s.query t)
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

-- The tested set is fixed by the commitment prefix, completed table and folded target.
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
-- #674's walk, with a fixed destination for the last entry instead of an array.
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

-- The chosen message only depends on the completed coordinates, committed
-- bytes, and seed tests. These inputs are already available at the previous
-- layer's draw and at its subsequent batching challenge.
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
