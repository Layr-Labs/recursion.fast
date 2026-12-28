import ColumnCandidates

/-! ## Forward -/

section
namespace Packed674.Columns14.Seed
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm6 Lvm6.UnifiedPot Lvm6.Balanced Adaptive Adaptive.DensePruning
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir LeanVM.Parameters Finset
open Machine Machine.Future
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 900000

set_option maxHeartbeats 1500000
open BEEP
set_option autoImplicit false
def floor (k : Fin 3) (i : Nat) := threshold k + 3 + i

variable {k : Fin 3} (x : Position k → Word)
def next {m n : Nat} (i : Nat) (s : LayerState x (m+1)) (r : Round n) : LayerState x m :=
  shift (Charts.domain x) (degree k) (floor k i) s r.data r.a r.b

def event₀ (s : LayerState x 4) (r : RoundData) :=
  stepWindow (Charts.domain x) (degree k) (floor k 0) (cuts k 0) (Wire.seedPrice (tree k))
    (k := 6) (tail₀ k) s r
def event₁ (s : LayerState x 3) (r : RoundData) :=
  stepWindow (Charts.domain x) (degree k) (floor k 1) (cuts k 1) (Wire.seedPrice (tree k))
    (k := 7) (tail₁ k) s r
def event₂ (s : LayerState x 2) (r : RoundData) :=
  stepWindow (Charts.domain x) (degree k) (floor k 2) (cuts k 2) (Wire.seedPrice (tree k))
    (k := 8) (tail₂ k) s r
def event₃ (s : LayerState x 1) (r : RoundData) :=
  finalWindow (Charts.domain x) (degree k) (floor k 3) 9 (cuts k 3) s r

def Assigned (L : Log) (p : Plan) (s : LayerState x 4) (b : BEEP.Block) : Prop :=
  let t := next x 0 s b.first
  let u := next x 1 t b.second
  let v := next x 2 u b.third
  (∃ events, seedWindow x s.word (floor k 0) ⊆ events ∧
    b.seed.Assigned L p (Wire.seedPrice (tree k)) events) ∧
  b.first.segment.Assigned L p (Wire.priceAt (tree k) 0) (event₀ x s b.first.data) ∧
  b.second.segment.Assigned L p (Wire.priceAt (tree k) 1) (event₁ x t b.second.data) ∧
  b.third.segment.Assigned L p (Wire.priceAt (tree k) 2) (event₂ x u b.third.data) ∧
  b.last.segment.Assigned L p (Wire.priceAt (tree k) 3) (event₃ x v b.last.data)

def endpoint (s : LayerState x 4) (b : BEEP.Block) : LayerState x 0 :=
  next x 3 (next x 2 (next x 1 (next x 0 s b.first) b.second) b.third) b.last
open ProbePath in
theorem seed_clear (A : Nat) {l : Fin 3} (x : Adaptive.DensePruning.Position l → Word)
    (s : State (univ.image x).card 4) (r : RoundData) (v : Fin 30 → E2)
    (read : ∀ i, readAt r (packProbes 3 6 v i)) (clear : v ∉ seedWindow x s.word A) :
    prepared (Machine.Charts.domain x) (degree l) A s r (path l) := by
  rw [seedWindow,mem_window] at clear
  exact ⟨_,clear,read⟩
theorem event₀_card (s : LayerState x 4) (r : RoundData) :
    (event₀ x s r).card * 2^128 ≤ Wire.priceAt (tree k) 0 * (2^128)^6 := by
  have hp := prices k 0
  change Wire.priceAt (tree k) 0 = cuts k 0 + 2 + (Wire.seedPrice (tree k)) at hp
  rw [hp]
  exact step_card _ _ _ _ _ _ _ _

theorem event₁_card (s : LayerState x 3) (r : RoundData) :
    (event₁ x s r).card * 2^128 ≤ Wire.priceAt (tree k) 1 * (2^128)^5 := by
  have hp := prices k 1
  change Wire.priceAt (tree k) 1 = cuts k 1 + 2 + (Wire.seedPrice (tree k)) at hp
  rw [hp]
  exact step_card _ _ _ _ _ _ _ _

theorem event₂_card (s : LayerState x 2) (r : RoundData) :
    (event₂ x s r).card * 2^128 ≤ Wire.priceAt (tree k) 2 * (2^128)^4 := by
  have hp := prices k 2
  change Wire.priceAt (tree k) 2 = cuts k 2 + 2 + (Wire.seedPrice (tree k)) at hp
  rw [hp]
  exact step_card _ _ _ _ _ _ _ _

theorem event₃_card (s : LayerState x 1) (r : RoundData) :
    (event₃ x s r).card * 2^128 ≤ Wire.priceAt (tree k) 3 * (2^128)^2 := by
  have hp := prices k 3
  change Wire.priceAt (tree k) 3 = cuts k 3 + 2 + 0 at hp
  rw [hp,Nat.add_zero]
  exact final_card _ _ _ _ _ _ _

theorem forward (s : LayerState x 4) (b : BEEP.Block) {L : Log} {p : Plan}
    (obs : b.Observed L k) (clean : ¬FullBad L) (live : (book p L).failed = false)
    (scheduled : Assigned x L p s b)
    (start : safe (Charts.domain x) (degree k) (threshold k + 2) s b.first.data.cs) :
    safe (Charts.domain x) (degree k) (threshold k + 6) (endpoint x s b) b.last.out := by
  obtain ⟨seed,first,second,third,last⟩ := obs
  obtain ⟨⟨events,sub,initialFact⟩,test₀,test₁,test₂,test₃⟩ := scheduled
  have ready := seed_clear (floor k 0) x s b.first.data b.seed.fields b.probes
    (fun h => Segment.clear seed clean live initialFact (sub h))
  obtain ⟨cs₁,add₁,new₁⟩ := b.link₀
  obtain ⟨cs₂,add₂,new₂⟩ := b.link₁
  obtain ⟨cs₃,add₃,new₃⟩ := b.link₂
  let D := Charts.domain x
  let d := degree k
  let g := Wire.seedPrice (tree k)
  let t := next x 0 s b.first
  let u := next x 1 t b.second
  let v := next x 2 u b.third
  obtain ⟨i₁,h₁⟩ := step_clear D d (floor k 0) (k := 6) (cuts k 0) g (tail₀ k) s
    b.first.data b.second.data _ _ _ b.first.pair cs₁ add₁ new₁ start ready
    (Segment.clear first clean live test₀)
  obtain ⟨i₂,h₂⟩ := step_clear D d (floor k 1) (k := 7) (cuts k 1) g (tail₁ k) t
    b.second.data b.third.data _ _ _ b.second.pair cs₂ add₂ new₂ i₁ h₁
    (Segment.clear second clean live test₁)
  obtain ⟨i₃,h₃⟩ := step_clear D d (floor k 2) (k := 8) (cuts k 2) g (tail₂ k) u
    b.third.data b.last.data _ _ _ b.third.pair cs₃ add₃ new₃ i₂ h₂
    (Segment.clear third clean live test₂)
  exact final_clear D d (floor k 3) 9 (cuts k 3) v b.last.data _ _ _ b.last.pair i₃ h₃
    (Segment.clear last clean live test₃)

theorem good (s : LayerState x 4) (b : BEEP.Block) {L : Log} {p : Plan}
    (obs : b.Observed L k) (clean : ¬FullBad L) (live : (book p L).failed = false)
    (scheduled : Assigned x L p s b)
    (start : safe (Charts.domain x) (degree k) (threshold k + 2) s b.first.data.cs)
    (P : Tup E2 0) (deg : DegLE (degree k) P) (holds : passes b.last.out P)
    (eq : (endpoint x s b).weight P = (endpoint x s b).claim)
    (enough : threshold k + 6 ≤ (agree (Charts.domain x) P
      (foldsQ (Charts.domain x) (m := 0) 4 (b.challenges.toList.map roundOf) s.word)).card) :
    ¬pulls (Charts.domain x) (m := 0) (floor k) (degree k) 0 4
        (b.challenges.toList.map roundOf) s.word s.reject P := by
  have inv := forward x s b obs clean live scheduled start
  exact close _ _ _ (endpoint x s b) b.last.out P inv deg enough holds eq
end
end Packed674.Columns14.Seed

end

/-! ## Select -/

section
namespace Packed674.Columns14.Seed
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm6 Lvm6.UnifiedPot Lvm6.Balanced Adaptive Adaptive.DensePruning
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir LeanVM.Parameters Finset
open Machine Machine.Future
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 900000

set_option maxHeartbeats 1500000
open BEEP
set_option autoImplicit false
open Polynomial Layer
structure Equations (L : Log) (k : Fin 3) (s : Wire.State) (b : BEEP.Block) (W : Weight) (P : E2[X]) : Prop where
  observed : b.Observed L k
  probes : ∀ i, fullRead b.first.data.cs (fullProbes b.seed.fields i)
  holds : passes b.last.out (m := 0) (fun _ => P)
  target : projected b W P = b.claim s.2.1.toE2
variable {L : Log} {k : Fin 3} {s : Wire.State} {b : BEEP.Block} {W : Weight} {P : E2[X]}

theorem Equations.endpoint (h : Equations L k s b W P) (x : Position k → Word)
    (a : LayerState x 4) (hw : a.weight = W) (hc : a.claim = s.2.1.toE2) :
    (endpoint x a b).weight (fun _ => P) = (endpoint x a b).claim := by
  exact (show (BEEP.endpoint x a b).weight (fun _ => P) = (BEEP.endpoint x a b).claim by rw [projected_eq,endpoint_claim,hw,hc,h.target])

def Candidate (k : Fin 3) (x : Position k → Word) (data : Position k → ByteArray)
    (W : BEEP.Weight) (claim : E2) (cs : List Sample) (T : Tup E2 4) : Prop :=
  W T = claim ∧ Adaptive.passes cs T ∧ ∃ R ∈ Charts.choices x,
    threshold k + 2 ≤ (agree (Charts.domain x) T (lanesWord (Charts.rows x data R))).card

def initialLayer (k : Fin 3) (x : Position k → Word) (data : Position k → ByteArray)
    (W : BEEP.Weight) (claim : E2) (cs : List Sample) (R : Finset (Position k)) : BEEP.LayerState x 4 :=
  ⟨lanesWord (Charts.rows x data R),W,claim,fun T => ¬Candidate k x data W claim cs T⟩

theorem initial_safe (k : Fin 3) (x : Position k → Word) (data : Position k → ByteArray)
    (W : BEEP.Weight) (claim : E2) (cs : List Sample) (R : Finset (Position k)) (h : R ∈ Charts.choices x) :
    BEEP.safe (Charts.domain x) (degree k) (threshold k + 2)
      (initialLayer k x data W claim cs R) cs := by
  intro T _ enough bad eq
  exact bad.1 ⟨eq,bad.2,R,h,enough⟩
variable {k : Fin 3} (x : Position k → Word) (data : Position k → ByteArray)

def JointAssigned (L : Log) (p : Plan) (s : LayerState x 4) (b : BEEP.Block) : Prop :=
  let t := next x 0 s b.first
  let u := next x 1 t b.second
  let v := next x 2 u b.third
  b.seed.Assigned L p (Wire.seedPrice (tree k)) (jointWindow x data s.word (floor k 0)) ∧
  b.first.segment.Assigned L p (Wire.priceAt (tree k) 0) (event₀ x s b.first.data) ∧
  b.second.segment.Assigned L p (Wire.priceAt (tree k) 1) (event₁ x t b.second.data) ∧
  b.third.segment.Assigned L p (Wire.priceAt (tree k) 2) (event₂ x u b.third.data) ∧
  b.last.segment.Assigned L p (Wire.priceAt (tree k) 3) (event₃ x v b.last.data)

theorem JointAssigned.assigned {L : Log} {p : Plan} {s : LayerState x 4} {b : BEEP.Block}
    (h : JointAssigned x data L p s b) : Assigned x L p s b :=
  ⟨⟨_,fun _ m => mem_union_left _ m,h.1⟩,h.2⟩

-- No weight or later challenge is needed to pick a candidate. The seed has
-- already been answered when the next position request is submitted.
def select (cs : List Packed674.Sample) : Tup E2 4 :=
  if h : ∃ T ∈ candidates x data, passes cs T then h.choose else 0

theorem select_eq {L : Log} {b : BEEP.Block} {s : Wire.State} {W : BEEP.Weight} {P : E2[X]}
    (h : Equations L k s b W P) {T : Tup E2 4} (deg : DegLE (degree k) T)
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
variable {L : Log} {k : Fin 3} {b : BEEP.Block} {pre : Log} {v : Wire.State}
    {x : Position k → Word} {P : E2[X]} {W : BEEP.Weight}
theorem pure_candidate (settled : Equations L k v b W P)
    (deg : P.natDegree ≤ degree k) (clean : ¬FullBad L)
    (hr : ¬ Repeats 16 x) (large : threshold k+21 ≤ (sites k pre v.1.1 x b.challenges P).card)
    {p : Future.Plan} (live : (Future.book p L).failed = false)
    (scheduled : JointAssigned x (pureData k pre v.1.1) L p
      (initialLayer k x (pureData k pre v.1.1) W v.2.1.toE2 b.first.data.cs ∅) b) :
    let T := select x (pureData k pre v.1.1) b.first.data.cs
    DegLE (degree k) T ∧ Candidate k x (pureData k pre v.1.1) W v.2.1.toE2 b.first.data.cs T := by
  let data := pureData k pre v.1.1
  let S := sites k pre v.1.1 x b.challenges P
  let A := initialLayer k x data W v.2.1.toE2 b.first.data.cs ∅
  have enough := Input.folded_at x hr ∅ S (threshold k) large data b.challenges rfl P (sites_pure (b := b))
  have hd : DegLE (degree k) (fun _ : Fin 0 → Bool => P) := fun _ => deg
  have good := good x A b settled.observed clean live (scheduled.assigned _ _)
    (initial_safe _ _ _ _ _ _ _ (by simp [Charts.choices])) _ hd settled.holds
    (settled.endpoint x A rfl rfl) enough
  let B := fun T => ¬Candidate k x data W v.2.1.toE2 b.first.data.cs T
  have lift := four_lift (Charts.domain x) (Charts.rows x data ∅) (degree k) B (floor k) b.challenges
  obtain ⟨T,ht,_,hb⟩ := lift (fun _ => P) ∅ 0 hd (by simp) good
  have cand := not_not.mp hb
  have eq := select_eq x data settled ht cand clean live
    (lanesWord (Charts.rows x data ∅)) scheduled.1
  subst T
  exact ⟨ht,cand⟩

/-- The selected message satisfies the public claim and agrees with every
batch of visible rows the machine can collect. -/
theorem recover_rows (settled : Equations L k v b W P)
    (deg : P.natDegree ≤ degree k) (clean : ¬FullBad L)
    (pts : ∀ j : Position k, ∀ z, ((tree k).point j.val).runLog L = some z → z = (x j).toNat)
    (hr : ¬ Repeats 16 x) (large : threshold k+21 ≤ (sites k pre v.1.1 x b.challenges P).card)
    (hidden : ((sites k pre v.1.1 x b.challenges P).filter fun j =>
      ((tree k).point j.val).runLog L = none).card ≤ Future.slack (tree k))
    (plan : Finset (Position k) → Future.Plan)
    (live : ∀ R ∈ Charts.choices x, (Future.book (plan R) L).failed = false)
    (scheduled : ∀ R ∈ Charts.choices x, JointAssigned x (pureData k pre v.1.1) L (plan R)
      (initialLayer k x (pureData k pre v.1.1) W v.2.1.toE2 b.first.data.cs R) b) :
    let T := select x (pureData k pre v.1.1) b.first.data.cs
    W T = v.2.1.toE2 ∧ Input.Matches k L pre v.1.1 b.challenges P T x := by
  let data := pureData k pre v.1.1
  have empty : ∅ ∈ Charts.choices x := by simp [Charts.choices]
  obtain ⟨ht,cand⟩ := pure_candidate settled deg clean hr large (live _ empty) (scheduled _ empty)
  have size : Rows.quota k + 15 + Future.slack (tree k) ≤ threshold k + 21 := by
    fin_cases k <;> decide
  have hd : DegLE (degree k) (fun _ : Fin 0 → Bool => P) := fun _ => deg
  refine ⟨cand.1, Input.matches_of_pulls (A := floor k) (fun i => (ht i).trans (le_decoder k))
    pts hr (size.trans large) hidden large rfl hd
    (fun Q => ¬Candidate k x data W v.2.1.toE2 b.first.data.cs Q) ?_ ?_⟩
  · intro Q hq ok
    exact (select_eq x data settled hq (not_not.mp ok) clean (live _ empty)
      (lanesWord (Charts.rows x data ∅)) (scheduled _ empty).1).symm
  · intro R hR enough
    let A := initialLayer k x data W v.2.1.toE2 b.first.data.cs R
    exact good x A b settled.observed clean (live R hR) ((scheduled R hR).assigned _ _)
      (initial_safe _ _ _ _ _ _ _ hR) _ hd settled.holds (settled.endpoint x A rfl rfl) enough

end
end Packed674.Columns14.Seed

end

/-! ## SeedPlan -/

section
namespace Packed674.Columns14.Seed
open Machine
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.Balanced
open Layer Adaptive.DensePruning Finset LeanVM.Parameters Recovery
open scoped Classical
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 800000

variable {k : Fin 3} (x : Position k → Word) (hm : Regular x) (hr : ¬ Repeats 16 x)
    (R : Finset (Position k))
def jointSeedTest (hm : Regular x) (hr : ¬ Repeats 16 x) (R : Finset (Position k)) :
    Dispatch := fun pre q _ =>
  let data := seedData k pre (win q (q.size-40))
  let word := lanesWord (Charts.rows x data R)
  Test.fields (Wire.seedPrice (tree k)) (jointWindow x data word (floor k 0))
    (joint_card x data hm hr word _ (by unfold floor; omega))

variable {L : Log} {j : Fin L.length} {c : Wire.Cursor} {s : BEEP.Segment 30}
    {d : Digest} {pi : Proof} {r : Nat}

attribute [local irreducible] seedData jointWindow Charts.rows rowsBefore Wire.seedRoot Wire.seedQuery tree
include hm hr in
theorem joint_seed_assigned (clean : ¬FullBad L) (size : c.k+40 ≤ c.pi.size)
    (sep : ¬ IsMerkleSize s.query.size) (query : s.query = Wire.seedQuery c) {t : Log} (hist : History L s.query t)
    (root : RootEntry (tree k) L (Wire.seedRoot c) j) (cut : r = j.val+1)
    (f : Dispatch)
    (select : ∀ pre tail, L = (pre ++ [(s.query,s.draw 0)]) ++ tail →
      (∃ a b, ((tree k).pair 1 a b,Wire.seedRoot c) ∈ pre) →
      f pre s.query t = jointSeedTest x hm hr R pre s.query t) :
    s.Assigned L (Machine.schedule (demands f)) (Wire.seedPrice (tree k))
      (jointWindow x (rowsBefore L k r (Wire.seedRoot c)) (lanesWord (Charts.rows x (rowsBefore L k r (Wire.seedRoot c)) R))
        (floor k 0)) := by
  refine History.fields (n := 29) (s := s) hist clean f (Wire.seedPrice (tree k)) _ sep (joint_card x (rowsBefore L k r (Wire.seedRoot c)) hm hr (lanesWord (Charts.rows x (rowsBefore L k r (Wire.seedRoot c)) R)) (floor k 0) (by unfold floor; omega)) ?_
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
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.Balanced
open Layer Adaptive.DensePruning Finset LeanVM.Parameters Recovery PackedTable Table
open scoped Classical
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 600000

variable (u : Assignment keys) (i : Fin (maskLimit u))
def jointSeedPlan : Dispatch := fun pre q t =>
  let k := rootLayer pre (win q (q.size-40))
  if hm : Regular (coordinates u k) then
    if hr : ¬ Repeats 16 (coordinates u k) then
      jointSeedTest (coordinates u k) hm hr (chartAt u k i hr) pre q t
    else Test.skip
  else Test.skip

variable {k : Fin 3} {L : Log} {j : Fin L.length} {c : Wire.Cursor} {s : BEEP.Segment 30}
    {d : Digest} {pi : Proof} {r : Nat}

attribute [local irreducible] jointSeedTest jointWindow Charts.rows coordinates Wire.seedRoot Wire.seedQuery tree
theorem planned_joint_seed (clean : ¬FullBad L) (size : c.k+40 ≤ c.pi.size)
    (sep : ¬ IsMerkleSize s.query.size) (query : s.query = Wire.seedQuery c) {t : Log} (hist : History L s.query t)
    (root : RootEntry (tree k) L (Wire.seedRoot c) j) (cut : r = j.val+1)
    (hm : Regular (coordinates u k)) (hr : ¬ Repeats 16 (coordinates u k))
    (R : ↥(Charts.choices (coordinates u k)))
    (f : Dispatch)
    (select : ∀ pre, f pre s.query t = jointSeedPlan u ((mask_slot k hr).some R) pre s.query t) :
    s.Assigned L (Machine.schedule (demands f)) (Wire.seedPrice (tree k))
      (jointWindow (coordinates u k) (rowsBefore L k r (Wire.seedRoot c))
        (lanesWord (Charts.rows (coordinates u k) (rowsBefore L k r (Wire.seedRoot c)) R.val))
        (floor k 0)) := by
  refine joint_seed_assigned (coordinates u k) hm hr R.val clean size sep query hist root cut f ?_
  intro pre tail eq mem
  have hp := not_fullBad_of_append (not_fullBad_of_append (eq ▸ clean :
    ¬FullBad ((pre ++ [(s.query,s.draw 0)]) ++ tail)))
  have tag := RootIn.classify (k := k) (root := Wire.seedRoot c) mem hp
  rw [select,jointSeedPlan,query,Wire.seed_suffix c size,tag]
  rw [dite_eq_left hm,dite_eq_left hr,chartAt_slot]
end
end Packed674.Columns14.Seed

end

/-! ## Feed -/

section
namespace Packed674.Columns14.Seed
open BEEP
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm6 Lvm6.Balanced Adaptive
open Machine Machine.Future Packed674.Wire Adaptive.DensePruning LeanVM.Parameters
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 7000

variable {k : Fin 3} (x : Position k → Word)
def advanceFeed {m : Nat} (j n : Nat) (f : Feed x (m+1)) : Feed x m := fun pre q t =>
  let z := behind (n+4) t
  let a := f pre z.1.query z.2
  let r : Round (n+2) := BEEP.restore j a.2 z.1
  (next x j a.1 r,r.out ++ [r.fresh (pending (j+1) q)])

theorem advanceFeed_eq {m j n : Nat} {f : Feed x (m+1)} {s : LayerState x (m+1)}
    {r : Round (n+2)} {u v : Packed674.Wire.Cursor} {L pre t : Log} {ss : Array Packed674.Sample}
    (h : r.Layout L j u v ss) (a : f pre r.segment.query t = (s,r.data.cs))
    {q : ByteArray} (b : pending (j+1) q = v.pending) :
    advanceFeed x j n f pre q (trail r.segment.query t r.segment.draw) =
      (next x j s r,r.out ++ [r.fresh v.pending]) := by
  unfold advanceFeed
  rw [behind_trail]
  simp only [a,h.restores,b]

variable (f : Feed x 4)

def feed₁ := advanceFeed x 0 2 f
def feed₂ := advanceFeed x 1 1 (feed₁ x f)
def feed₃ := advanceFeed x 2 0 (feed₂ x f)

def foldTest₀ : Dispatch := fun pre q t =>
  let a := f pre q t
  let d := data a.2.toArray (payload 0 q)
  Test.fields (priceAt (tree k) 0) (event₀ x a.1 d) (event₀_card x _ _)

def foldTest₁ : Dispatch := fun pre q t =>
  let a := feed₁ x f pre q t
  let d := data a.2.toArray (payload 1 q)
  Test.fields (priceAt (tree k) 1) (event₁ x a.1 d) (event₁_card x _ _)

def foldTest₂ : Dispatch := fun pre q t =>
  let a := feed₂ x f pre q t
  let d := data a.2.toArray (payload 2 q)
  Test.fields (priceAt (tree k) 2) (event₂ x a.1 d) (event₂_card x _ _)

def foldTest₃ : Dispatch := fun pre q t =>
  let a := feed₃ x f pre q t
  let d := data a.2.toArray (payload 3 q)
  Test.fields (priceAt (tree k) 3) (event₃ x a.1 d) (event₃_card x _ _)

def foldTest (j : Fin 4) : Dispatch :=
  ![foldTest₀ x f,foldTest₁ x f,foldTest₂ x f,foldTest₃ x f] j

end
variable {k : Fin 3} (z : Position k → Word) (f : Feed z 4)
noncomputable section
def Posts (g : Dispatch) (start : Nat) : Prop :=
  ∀ (i : Fin 4) pre q t, t.length = start + roundStart i →
    g pre q t = foldTest z f i pre q t

def Reads {m : Nat} (a : Feed z m) (q : ByteArray) (t : Log) (s : LayerState z m)
    (cs : List Packed674.Sample) (L : Log) : Prop :=
  ∀ pre tail, L = pre ++ tail → History pre q t → a pre q t = (s,cs)

theorem Reads.nextRound {m j n : Nat} {a : Feed z (m+1)} {s : LayerState z (m+1)}
    {r : Round (n+2)} {u v : Packed674.Wire.Cursor} {ss : Array Packed674.Sample}
    (h : Reads z a r.segment.query t s r.data.cs L) (layout : r.Layout L j u v ss)
    (ne : t ≠ []) {q : ByteArray} (b : pending (j+1) q = v.pending) :
    Reads z (advanceFeed z j n a) q (trail r.segment.query t r.segment.draw)
      (next z j s r) (r.out ++ [r.fresh v.pending]) L := by
  intro pre tail eq hist
  exact advanceFeed_eq z layout (h _ _ eq (prior_history hist ne (by omega))) b

end
noncomputable section
variable {k : Fin 3} (x : Position k → Word) {f : Feed x 4} {g : Dispatch}
variable {L t : Log} {c u : Packed674.Wire.Cursor} {ss : Array Packed674.Sample} {b : BEEP.Block} {s : LayerState x 4}

def RoundsAssigned (L : Log) (p : Plan) (s : LayerState x 4) (b : BEEP.Block) : Prop :=
  let v₁ := next x 0 s b.first
  let v₂ := next x 1 v₁ b.second
  let v₃ := next x 2 v₂ b.third
  b.first.segment.Assigned L p (priceAt (tree k) 0) (event₀ x s b.first.data) ∧
  b.second.segment.Assigned L p (priceAt (tree k) 1) (event₁ x v₁ b.second.data) ∧
  b.third.segment.Assigned L p (priceAt (tree k) 2) (event₂ x v₂ b.third.data) ∧
  b.last.segment.Assigned L p (priceAt (tree k) 3) (event₃ x v₃ b.last.data)
theorem rounds_assigned (clean : ¬FullBad L) (empty : c.pending = .empty) (layout : b.Layout L c u ss)
    (hist : History L b.first.segment.query t) (post : Posts x f g t.length)
    (ready : Reads x f b.first.segment.query t s b.first.data.cs L) :
    RoundsAssigned x L (Machine.schedule (demands g)) s b := by
  obtain ⟨i,j,l,ss₁,ss₂,ss₃,r₀,r₁,r₂,r₃,i16,j16,l16,_,e₁,e₂,e₃⟩ := layout
  have h₁ := r₁.later i16 (by decide) (prev := b.first.segment) r₀.finish hist
  have h₂ := r₂.later j16 (by decide) (prev := b.second.segment) r₁.finish h₁
  have h₃ := r₃.later l16 (by decide) (prev := b.third.segment) r₂.finish h₂
  have a₁ := Reads.nextRound x (n := 2) (r := b.first) ready r₀ (history_nonempty hist) r₁.decode.1
  rw [← e₁] at a₁
  have a₂ := Reads.nextRound x (n := 1) (r := b.second) a₁ r₁ (history_nonempty h₁) r₂.decode.1
  rw [← e₂] at a₂
  have a₃ := Reads.nextRound x (n := 0) (r := b.third) a₂ r₂ (history_nonempty h₂) r₃.decode.1
  rw [← e₃] at a₃
  refine ⟨?_,?_,?_,?_⟩
  · refine History.fields (n := 5) (s := b.first.segment) hist clean g _ _ (r₀.separate (by rw [empty]; decide)) (event₀_card x _ _) ?_
    intro pre tail eq
    have read := ready pre ([(b.first.segment.query,b.first.segment.draw 0)] ++ tail)
      (by rw [← List.append_assoc]; exact eq) (hist.prefix clean eq)
    rw [post 0 _ _ _ (by change _ = t.length+0; rfl)]
    change (foldTest₀ x f _ _ _).run = _
    simp only [foldTest₀,read,r₀.decode.2]
  · refine History.fields (n := 4) (s := b.second.segment) h₁ clean g _ _ (r₁.separate (by rw [i16])) (event₁_card x _ _) ?_
    intro pre tail eq
    have read := a₁ pre ([(b.second.segment.query,b.second.segment.draw 0)] ++ tail)
      (by rw [← List.append_assoc]; exact eq) (h₁.prefix clean eq)
    rw [post 1 _ _ _ (by change _ = t.length+6; simp only [trail_length]; omega)]
    change (foldTest₁ x f _ _ _).run = _
    simp only [foldTest₁,feed₁,read,r₁.decode.2]
  · refine History.fields (n := 3) (s := b.third.segment) h₂ clean g _ _ (r₂.separate (by rw [j16])) (event₂_card x _ _) ?_
    intro pre tail eq
    have read := a₂ pre ([(b.third.segment.query,b.third.segment.draw 0)] ++ tail)
      (by rw [← List.append_assoc]; exact eq) (h₂.prefix clean eq)
    rw [post 2 _ _ _ (by change _ = t.length+11; simp only [trail_length]; omega)]
    change (foldTest₂ x f _ _ _).run = _
    simp only [foldTest₂,feed₂,feed₁,read,r₂.decode.2]
  · refine History.fields (n := 1) (s := b.last.segment) h₃ clean g _ _ (r₃.separate (by rw [l16])) (event₃_card x _ _) ?_
    intro pre tail eq
    have read := a₃ pre ([(b.last.segment.query,b.last.segment.draw 0)] ++ tail)
      (by rw [← List.append_assoc]; exact eq) (h₃.prefix clean eq)
    rw [post 3 _ _ _ (by change _ = t.length+15; simp only [trail_length]; omega)]
    change (foldTest₃ x f _ _ _).run = _
    simp only [foldTest₃,feed₃,feed₂,feed₁,read,r₃.decode.2]
end
end Packed674.Columns14.Seed

end

/-! ## Routing -/

section
namespace Packed674.Columns14.Policy
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm6 Lvm6.Balanced
open Machine PackedTable Table Adaptive.DensePruning
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8000

def seedAt : Fin 3 → Nat := ![2,221,273]
def blockAt : Fin 3 → Nat := ![204,256,308]
def mixAt : Fin 3 → Nat := ![203,255,307]

def slot : Charge → Nat
  | .seed k => seedAt k
  | .mix k => mixAt k
  | .fold k j => blockAt k + BEEP.roundStart j
  | .draw k => drawAt k

theorem slot_injective : Function.Injective slot := by
  intro a b eq
  cases a <;> cases b <;> revert eq <;> decide +revert

abbrev Ordinary := Log → ByteArray → Log → {t : Test // t.excess = 0}

structure Route where
  feed : ∀ u : Assignment keys, Fin (maskLimit u) → ∀ k, BEEP.Feed (coordinates u k) 4
  mix : ∀ u : Assignment keys, Fin (maskLimit u) → Fin 3 → Ordinary
  grid : ∀ u : Assignment keys, Fin (maskLimit u) → Ordinary
  sites : Assignment keys → Fin 3 → Log → ByteArray → Log → Finset Nat

variable (r : Route) (u : Assignment keys) (i : Fin (maskLimit u))

theorem seed_zero (pre : Log) (q : ByteArray) (t : Log) :
    (Seed.jointSeedPlan u i pre q t).excess = 0 := by
  unfold Seed.jointSeedPlan
  dsimp only
  split
  · split <;> rfl
  · rfl

def Route.test : Charge → Ordinary
  | .seed _ => fun pre q t => ⟨Seed.jointSeedPlan u i pre q t,seed_zero u i pre q t⟩
  | .mix k => r.mix u i k
  | .fold k j => fun pre q t =>
      ⟨Seed.foldTest (coordinates u k) (r.feed u i k) j pre q t,by fin_cases j <;> rfl⟩
  | .draw _ => fun _ _ _ => ⟨Test.skip,rfl⟩

def Route.events : Events where
  ordinary u i pre q t := if h : ∃ a : Charge, slot a = t.length then
    r.test u i h.choose pre q t else r.grid u i pre q t
  sites := r.sites

theorem Route.hit (a : Charge) (other : ∀ k, a ≠ .draw k)
    (pre : Log) (q : ByteArray) (t : Log) (len : t.length = slot a) :
    issue r.events u i pre q t = (r.test u i a pre q t).val := by
  have no : ¬ ∃ k, drawAt k = t.length := by
    rintro ⟨k,h⟩
    exact other k (slot_injective (len.symm.trans h.symm))
  have h : ∃ b : Charge, slot b = t.length := ⟨a,len.symm⟩
  rw [issue,dite_eq_right no]
  simp only [Route.events,dite_eq_left h,slot_injective (h.choose_spec.trans len)]

theorem Route.posts (k : Fin 3) :
    Seed.Posts (coordinates u k) (r.feed u i k) (issue r.events u i) (blockAt k) :=
  fun j pre q t len => r.hit u i (.fold k j) (by simp) pre q t len

theorem Route.seed (k : Fin 3) (pre : Log) (q : ByteArray) (t : Log) (len : t.length = seedAt k) :
    issue r.events u i pre q t = Seed.jointSeedPlan u i pre q t :=
  r.hit u i (.seed k) (by simp) pre q t len

end
end Packed674.Columns14.Policy

end
