import PrivateCandidates
/-! ## Forward -/

section
namespace Packed674.Columns14.JointDomain.Seed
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
variable {k : Fin 3} (x : JointDomain.Position k → Word)
abbrev LayerState (m : Nat) := State (univ.image x).card m

def tail₂ (k : Fin 3) : ProbePath 0 9 := .last (JointPrice.cuts k 3)
def tail₁ (k : Fin 3) : ProbePath 1 8 := .step 1 (JointPrice.cuts k 2) (JointPrice.seed k) (tail₂ k)
def tail₀ (k : Fin 3) : ProbePath 2 7 := .step 1 (JointPrice.cuts k 1) (JointPrice.seed k) (tail₁ k)


def floor (k : Fin 3) (i : Nat) := threshold k + 3 + i

variable {k : Fin 3} (x : JointDomain.Position k → Word)
def next {m n : Nat} (i : Nat) (s : LayerState x (m+1)) (r : Round n) : LayerState x m :=
  shift (Charts.domain x) (degree k) (floor k i) s r.data r.a r.b

def event₀ (s : LayerState x 4) (r : RoundData) :=
  stepWindow (Charts.domain x) (degree k) (floor k 0) (JointPrice.cuts k 0) (JointPrice.seed k)
    (k := 6) (tail₀ k) s r
def event₁ (s : LayerState x 3) (r : RoundData) :=
  stepWindow (Charts.domain x) (degree k) (floor k 1) (JointPrice.cuts k 1) (JointPrice.seed k)
    (k := 7) (tail₁ k) s r
def event₂ (s : LayerState x 2) (r : RoundData) :=
  stepWindow (Charts.domain x) (degree k) (floor k 2) (JointPrice.cuts k 2) (JointPrice.seed k)
    (k := 8) (tail₂ k) s r
def event₃ (s : LayerState x 1) (r : RoundData) :=
  finalWindow (Charts.domain x) (degree k) (floor k 3) 9 (JointPrice.cuts k 3) s r

def Assigned (L : Log) (p : Plan) (s : LayerState x 4) (b : BEEP.Block) : Prop :=
  let t := next x 0 s b.first
  let u := next x 1 t b.second
  let v := next x 2 u b.third
  (∃ events, seedWindow x s.word (floor k 0) ⊆ events ∧
    b.seed.Assigned L p (JointPrice.seed k) events) ∧
  b.first.segment.Assigned L p (priceAt k 0) (event₀ x s b.first.data) ∧
  b.second.segment.Assigned L p (priceAt k 1) (event₁ x t b.second.data) ∧
  b.third.segment.Assigned L p (priceAt k 2) (event₂ x u b.third.data) ∧
  b.last.segment.Assigned L p (priceAt k 3) (event₃ x v b.last.data)

def endpoint (s : LayerState x 4) (b : BEEP.Block) : LayerState x 0 :=
  next x 3 (next x 2 (next x 1 (next x 0 s b.first) b.second) b.third) b.last
open ProbePath in
theorem seed_clear (A : Nat) {l : Fin 3} (x : JointDomain.Position l → Word)
    (s : State (univ.image x).card 4) (r : RoundData) (v : Fin 30 → E2)
    (read : ∀ i, readAt r (packProbes 3 6 v i)) (clear : v ∉ seedWindow x s.word A) :
    prepared (Machine.Charts.domain x) (degree l) A s r (JointPrice.probes l) := by
  rw [seedWindow,mem_window] at clear
  exact ⟨_,clear,read⟩
theorem event₀_card (s : LayerState x 4) (r : RoundData) :
    (event₀ x s r).card * 2^128 ≤ priceAt k 0 * (2^128)^6 := by
  have hp := prices k 0
  change priceAt k 0 = JointPrice.cuts k 0 + 2 + (JointPrice.seed k) at hp
  rw [hp]
  exact step_card _ _ _ _ _ _ _ _

theorem event₁_card (s : LayerState x 3) (r : RoundData) :
    (event₁ x s r).card * 2^128 ≤ priceAt k 1 * (2^128)^5 := by
  have hp := prices k 1
  change priceAt k 1 = JointPrice.cuts k 1 + 2 + (JointPrice.seed k) at hp
  rw [hp]
  exact step_card _ _ _ _ _ _ _ _

theorem event₂_card (s : LayerState x 2) (r : RoundData) :
    (event₂ x s r).card * 2^128 ≤ priceAt k 2 * (2^128)^4 := by
  have hp := prices k 2
  change priceAt k 2 = JointPrice.cuts k 2 + 2 + (JointPrice.seed k) at hp
  rw [hp]
  exact step_card _ _ _ _ _ _ _ _

theorem event₃_card (s : LayerState x 1) (r : RoundData) :
    (event₃ x s r).card * 2^128 ≤ priceAt k 3 * (2^128)^2 := by
  have hp := prices k 3
  change priceAt k 3 = JointPrice.cuts k 3 + 2 + 0 at hp
  rw [hp,Nat.add_zero]
  exact final_card _ _ _ _ _ _ _

theorem forward (s : LayerState x 4) (b : BEEP.Block) {L : Log} {p : Plan}
    (obs : Observed b L k) (clean : ¬FullBad L) (live : (book p L).failed = false)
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
  let g := JointPrice.seed k
  let t := next x 0 s b.first
  let u := next x 1 t b.second
  let v := next x 2 u b.third
  obtain ⟨i₁,h₁⟩ := step_clear D d (floor k 0) (k := 6) (JointPrice.cuts k 0) g (tail₀ k) s
    b.first.data b.second.data _ _ _ b.first.pair cs₁ add₁ new₁ start ready
    (Segment.clear first clean live test₀)
  obtain ⟨i₂,h₂⟩ := step_clear D d (floor k 1) (k := 7) (JointPrice.cuts k 1) g (tail₁ k) t
    b.second.data b.third.data _ _ _ b.second.pair cs₂ add₂ new₂ i₁ h₁
    (Segment.clear second clean live test₁)
  obtain ⟨i₃,h₃⟩ := step_clear D d (floor k 2) (k := 8) (JointPrice.cuts k 2) g (tail₂ k) u
    b.third.data b.last.data _ _ _ b.third.pair cs₃ add₃ new₃ i₂ h₂
    (Segment.clear third clean live test₂)
  exact final_clear D d (floor k 3) 9 (JointPrice.cuts k 3) v b.last.data _ _ _ b.last.pair i₃ h₃
    (Segment.clear last clean live test₃)

theorem good (s : LayerState x 4) (b : BEEP.Block) {L : Log} {p : Plan}
    (obs : Observed b L k) (clean : ¬FullBad L) (live : (book p L).failed = false)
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
end Packed674.Columns14.JointDomain.Seed

end

/-! ## Select -/

section
namespace Packed674.Columns14.JointDomain.Seed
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
def pureData (k : Fin 3) (pre : Log) (root : Digest) (j : JointDomain.Position k) :=
  ((tree k).trial_prefixRow pre root j.val).getD .empty

variable {L : Log} {k : Fin 3} {b : BEEP.Block} {pre : Log} {root : Digest}
    {x : JointDomain.Position k → Word} {P : E2[X]} {req : BEEP.Request}

theorem sites_pure (j : JointDomain.Position k) (h : j ∈ trial_sites k pre root x b.challenges P) :
    RowFold.result (x j) b.challenges (pureData k pre root j) = P.eval (embed (x j)) := by
  obtain ⟨row,hit,eq⟩ := (mem_filter.mp h).2
  rw [pureData,hit,Option.getD_some,eq]

structure Equations (L : Log) (k : Fin 3) (s : Wire.State) (b : BEEP.Block) (W : Weight) (P : E2[X]) : Prop where
  observed : Observed b L k
  probes : ∀ i, fullRead b.first.data.cs (fullProbes b.seed.fields i)
  holds : passes b.last.out (m := 0) (fun _ => P)
  target : BEEP.projected b W P = b.claim s.2.1.toE2
variable {L : Log} {k : Fin 3} {s : Wire.State} {b : BEEP.Block} {W : Weight} {P : E2[X]}

theorem Equations.endpoint (h : Equations L k s b W P) (x : JointDomain.Position k → Word)
    (a : LayerState x 4) (hw : a.weight = W) (hc : a.claim = s.2.1.toE2) :
    (endpoint x a b).weight (fun _ => P) = (endpoint x a b).claim := by
  change BEEP.projected b a.weight P = b.claim a.claim
  rw [hw,hc,h.target]

def Candidate (k : Fin 3) (x : JointDomain.Position k → Word) (data : JointDomain.Position k → ByteArray)
    (W : BEEP.Weight) (claim : E2) (cs : List Sample) (T : Tup E2 4) : Prop :=
  W T = claim ∧ Adaptive.passes cs T ∧ ∃ R ∈ Charts.choices x,
    threshold k + 2 ≤ (agree (Charts.domain x) T (lanesWord (Charts.rows x data R))).card

def initialLayer (k : Fin 3) (x : JointDomain.Position k → Word) (data : JointDomain.Position k → ByteArray)
    (W : BEEP.Weight) (claim : E2) (cs : List Sample) (R : Finset (JointDomain.Position k)) : LayerState x 4 :=
  ⟨lanesWord (Charts.rows x data R),W,claim,fun T => ¬Candidate k x data W claim cs T⟩

theorem initial_safe (k : Fin 3) (x : JointDomain.Position k → Word) (data : JointDomain.Position k → ByteArray)
    (W : BEEP.Weight) (claim : E2) (cs : List Sample) (R : Finset (JointDomain.Position k)) (h : R ∈ Charts.choices x) :
    BEEP.safe (Charts.domain x) (degree k) (threshold k + 2)
      (initialLayer k x data W claim cs R) cs := by
  intro T _ enough bad eq
  exact bad.1 ⟨eq,bad.2,R,h,enough⟩
variable {k : Fin 3} (x : JointDomain.Position k → Word) (data : JointDomain.Position k → ByteArray)

def JointAssigned (L : Log) (p : Plan) (s : LayerState x 4) (b : BEEP.Block) : Prop :=
  let t := next x 0 s b.first
  let u := next x 1 t b.second
  let v := next x 2 u b.third
  b.seed.Assigned L p (JointPrice.seed k) (jointWindow x data s.word (floor k 0)) ∧
  b.first.segment.Assigned L p (priceAt k 0) (event₀ x s b.first.data) ∧
  b.second.segment.Assigned L p (priceAt k 1) (event₁ x t b.second.data) ∧
  b.third.segment.Assigned L p (priceAt k 2) (event₂ x u b.third.data) ∧
  b.last.segment.Assigned L p (priceAt k 3) (event₃ x v b.last.data)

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
    (assigned : b.seed.Assigned L p (JointPrice.seed k) (jointWindow x data Q (floor k 0))) :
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
    {x : JointDomain.Position k → Word} {P : E2[X]} {W : BEEP.Weight}
theorem pure_candidate (settled : Equations L k v b W P)
    (deg : P.natDegree ≤ degree k) (clean : ¬FullBad L)
    (hr : ¬ Repeats 16 x) (large : threshold k+21 ≤ (trial_sites k pre v.1.1 x b.challenges P).card)
    {p : Future.Plan} (live : (Future.book p L).failed = false)
    (scheduled : JointAssigned x (pureData k pre v.1.1) L p
      (initialLayer k x (pureData k pre v.1.1) W v.2.1.toE2 b.first.data.cs ∅) b) :
    let T := select x (pureData k pre v.1.1) b.first.data.cs
    DegLE (degree k) T ∧ Candidate k x (pureData k pre v.1.1) W v.2.1.toE2 b.first.data.cs T := by
  let data := pureData k pre v.1.1
  let S := trial_sites k pre v.1.1 x b.challenges P
  let A := initialLayer k x data W v.2.1.toE2 b.first.data.cs ∅
  have enough := Input.trial_folded_at x hr ∅ S (threshold k) large data b.challenges rfl P (sites_pure (b := b))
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
    (pts : ∀ j : JointDomain.Position k, ∀ z, ((tree k).point j.val).runLog L = some z → z = (x j).toNat)
    (hr : ¬ Repeats 16 x) (large : threshold k+21 ≤ (trial_sites k pre v.1.1 x b.challenges P).card)
    (hidden : ((trial_sites k pre v.1.1 x b.challenges P).filter fun j =>
      ((tree k).point j.val).runLog L = none).card ≤ Future.slack (tree k))
    (plan : Finset (JointDomain.Position k) → Future.Plan)
    (live : ∀ R ∈ Charts.choices x, (Future.book (plan R) L).failed = false)
    (scheduled : ∀ R ∈ Charts.choices x, JointAssigned x (pureData k pre v.1.1) L (plan R)
      (initialLayer k x (pureData k pre v.1.1) W v.2.1.toE2 b.first.data.cs R) b) :
    let T := select x (pureData k pre v.1.1) b.first.data.cs
    W T = v.2.1.toE2 ∧ Input.TrialMatches k L pre v.1.1 b.challenges P T x := by
  let data := pureData k pre v.1.1
  have empty : ∅ ∈ Charts.choices x := by simp [Charts.choices]
  obtain ⟨ht,cand⟩ := pure_candidate settled deg clean hr large (live _ empty) (scheduled _ empty)
  have size : Rows.quota k + 15 + Future.slack (tree k) ≤ threshold k + 21 := by
    fin_cases k <;> decide
  have hd : DegLE (degree k) (fun _ : Fin 0 → Bool => P) := fun _ => deg
  refine ⟨cand.1, Input.trial_matches_of_pulls (A := floor k) (fun i => (ht i).trans (le_decoder k))
    pts hr hidden large rfl hd
    (fun Q => ¬Candidate k x data W v.2.1.toE2 b.first.data.cs Q) ?_ ?_⟩
  · intro Q hq ok
    exact (select_eq x data settled hq (not_not.mp ok) clean (live _ empty)
      (lanesWord (Charts.rows x data ∅)) (scheduled _ empty).1).symm
  · intro R hR enough
    let A := initialLayer k x data W v.2.1.toE2 b.first.data.cs R
    exact good x A b settled.observed clean (live R hR) ((scheduled R hR).assigned _ _)
      (initial_safe _ _ _ _ _ _ _ hR) _ hd settled.holds (settled.endpoint x A rfl rfl) enough

end
end Packed674.Columns14.JointDomain.Seed

end

