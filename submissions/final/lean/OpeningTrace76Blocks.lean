import OpeningTrace76Rounds
import OpeningTrace76Public
import PackedBundle0308
import PackedBundle0335
import OpeningTrace76Retro
import OpeningTrace76Draw
section
section
namespace Trial.Entry.Opening.Trace
open RecursionFast Lvm Lvm.FS LeanVM.Parameters Lvm6.Balanced Adaptive
open Packed674 Packed674.BEEP Machine.Future Wire
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
structure First where
  seed : Segment 35
  first : Round 4
  second : Round 3
  third : Round 0
  last : Round 0
  probes : ∀ i, readAt first.data (packProbes 3 7 seed.fields i)
  link₀ : Joined (m := 2) first second
  link₁ : Joined (m := 1) second third
  link₂ : last.data.cs = third.out
def First.challenges (b : First) := #[b.first.pairFE,b.second.pairFE,b.third.pairFE,b.last.pairFE]
def First.claim (b : First) (initial : E2) :=
  let step := fun {n : Nat} (e : Round n) σ => e.data.next σ (e.a.toE2,e.b.toE2)
  step b.last (step b.third (step b.second (step b.first initial)))
variable {L : Log} {c t : Cursor} {cs : Pairs} {ss samples : Array Packed674.Sample}
    {y target : FE2}
theorem Four.first
    (h : Four L .first c t samples target cs ss y) (seg : Segment 35)
    (read : ∀ i, fullRead samples.toList (seven seg.fields i)) :
    ∃ b : First, b.seed = seg ∧ b.first.data.cs = samples.toList ∧ b.challenges = cs ∧
      b.last.out = ss.toList ∧ b.claim target.toE2 = y.toE2 ∧
      b.first.segment.Observed L (priceAt .first 0) ∧
      b.second.segment.Observed L (priceAt .first 1) ∧
      b.third.segment.Observed L (priceAt .first 2) ∧
      b.last.segment.Observed L (priceAt .first 3) ∧ t.pending = .empty := by
  obtain ⟨x₁,x₂,x₃,x₄,u,v,w,h₀,h₁,h₂,h₃,cfg,_⟩ := h
  obtain ⟨z₀,e₀,he₀,a₀,f₀,_⟩ :=
    live h₀ (j:=0) (m:=2) rfl (by decide) rfl (by decide)
  have eq₀ := ForInStep.yield.inj he₀
  subst z₀
  obtain ⟨z₁,e₁,he₁,a₁,f₁,_⟩ :=
    live h₁ (j:=1) (m:=1) a₀.next (by decide) rfl (by decide)
  have eq₁ := ForInStep.yield.inj he₁
  subst z₁
  obtain ⟨z₂,e₂,he₂,a₂,f₂,_⟩ :=
    fixed h₂ (j:=2) a₁.next (by decide) (by decide)
  have eq₂ := ForInStep.yield.inj he₂
  subst z₂
  obtain ⟨z₃,e₃,he₃,a₃,end₃,empty⟩ :=
    fixed h₃ (j:=3) a₂.next (by decide) (by decide)
  have eq₃ := ForInStep.yield.inj he₃
  subst z₃
  have eq : cs = x₄.1 := congrArg Prod.fst cfg
  have st : ss = x₄.2.1 := congrArg (fun z => z.2.1) cfg
  have et : y = x₄.2.2.1 := congrArg (fun z => z.2.2) cfg
  have probe : ∀ i, readAt e₀.data (packProbes 3 7 seg.fields i) := by
    intro i
    rw [readAt_iff,a₀.checks]
    exact seven_read (read i)
  have link₀ : Joined (m := 2) e₀ e₁ := by rw [Joined,a₁.checks]; exact f₀
  have link₁ : Joined (m := 1) e₁ e₂ := by rw [Joined,a₂.checks]; exact f₁
  have link₂ : e₃.data.cs = e₂.out := a₃.checks.trans f₂
  let b : First := ⟨seg,e₀,e₁,e₂,e₃,probe,link₀,link₁,link₂⟩
  refine ⟨b,rfl,a₀.checks,?_,?_,?_,a₀.seen,a₁.seen,a₂.seen,a₃.seen,empty⟩
  · rw [eq,a₃.pair,a₂.pair,a₁.pair,a₀.pair]; rfl
  · rw [st]; exact end₃.symm
  · rw [et,a₃.claim,a₂.claim,a₁.claim,a₀.claim]; rfl
theorem Four.later {l : Layer} (ne : l ≠ .first)
    (h : Four L l c t samples target cs ss y) (seg : Segment 30)
    (read : ∀ i, fullRead samples.toList (fullProbes seg.fields i)) :
    ∃ b : Block, b.seed = seg ∧ b.first.data.cs = samples.toList ∧ b.challenges = cs ∧
      b.last.out = ss.toList ∧ b.claim target.toE2 = y.toE2 ∧
      b.first.segment.Observed L (priceAt l 0) ∧
      b.second.segment.Observed L (priceAt l 1) ∧
      b.third.segment.Observed L (priceAt l 2) ∧
      b.last.segment.Observed L (priceAt l 3) ∧ t.pending = .empty := by
  obtain ⟨x₁,x₂,x₃,x₄,u,v,w,h₀,h₁,h₂,h₃,cfg,_⟩ := h
  obtain ⟨z₀,e₀,he₀,a₀,f₀,_⟩ :=
    live h₀ (j:=0) (m:=2) rfl (by decide) rfl (by cases l <;> decide)
  have eq₀ := ForInStep.yield.inj he₀
  subst z₀
  obtain ⟨z₁,e₁,he₁,a₁,f₁,_⟩ :=
    live h₁ (j:=1) (m:=1) a₀.next (by decide) rfl (by cases l <;> decide)
  have eq₁ := ForInStep.yield.inj he₁
  subst z₁
  obtain ⟨z₂,e₂,he₂,a₂,f₂,_⟩ :=
    live h₂ (j:=2) (m:=0) a₁.next (by decide) rfl (by cases l <;> first | contradiction | decide)
  have eq₂ := ForInStep.yield.inj he₂
  subst z₂
  obtain ⟨z₃,e₃,he₃,a₃,end₃,empty⟩ :=
    fixed h₃ (j:=3) a₂.next (by decide) (by cases l <;> decide)
  have eq₃ := ForInStep.yield.inj he₃
  subst z₃
  have eq : cs = x₄.1 := congrArg Prod.fst cfg
  have st : ss = x₄.2.1 := congrArg (fun z => z.2.1) cfg
  have et : y = x₄.2.2.1 := congrArg (fun z => z.2.2) cfg
  have probe : ∀ i, readAt e₀.data (packProbes 3 6 seg.fields i) := by
    intro i
    rw [readAt_iff,a₀.checks]
    exact full_to_read (read i)
  have link₀ : Joined (m := 2) e₀ e₁ := by rw [Joined,a₁.checks]; exact f₀
  have link₁ : Joined (m := 1) e₁ e₂ := by rw [Joined,a₂.checks]; exact f₁
  have link₂ : Joined (m := 0) e₂ e₃ := by rw [Joined,a₃.checks]; exact f₂
  let b : Block := ⟨seg,e₀,e₁,e₂,e₃,probe,link₀,link₁,link₂⟩
  refine ⟨b,rfl,a₀.checks,?_,?_,?_,a₀.seen,a₁.seen,a₂.seen,a₃.seen,empty⟩
  · rw [eq,a₃.pair,a₂.pair,a₁.pair,a₀.pair]; rfl
  · rw [st]; exact end₃.symm
  · rw [et,a₃.claim,a₂.claim,a₁.claim,a₀.claim]; rfl
end
end Trial.Entry.Opening.Trace
end
section
namespace Trial.Entry.Opening.Trace
open RecursionFast Lvm Packed674 Packed674.BEEP Packed674.Wire Columns14.Reader
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
def First.logged (b : First) (L : Log) (s : PartialOpening) (a : Pairs) :=
  b.seed.Observed L (Opening.seedPrice .first) ∧
  b.first.data.cs = s.next.2.toList ∧ b.challenges = a ∧
  b.first.segment.Observed L (priceAt .first 0) ∧
  b.second.segment.Observed L (priceAt .first 1) ∧
  b.third.segment.Observed L (priceAt .first 2) ∧
  b.last.segment.Observed L (priceAt .first 3) ∧
  ∀ i, fullRead b.first.data.cs (seven b.seed.fields i)
def logged (b : Block) (L : Log) (l : Layer) (s : PartialOpening) (a : Pairs) :=
  b.seed.Observed L (Opening.seedPrice l) ∧
  b.first.data.cs = s.next.2.toList ∧ b.challenges = a ∧
  b.first.segment.Observed L (priceAt l 0) ∧
  b.second.segment.Observed L (priceAt l 1) ∧
  b.third.segment.Observed L (priceAt l 2) ∧
  b.last.segment.Observed L (priceAt l 3) ∧
  ∀ i, fullRead b.first.data.cs (fullProbes b.seed.fields i)
theorem Run.history {L : Log} {target : FE2} {c t : Cursor} {v : Pending} {a b : Pairs}
    {p : PrefixData} {s : Initial.Data} {stmt : Digest} {pi : Proof}
    (h : Run L target (s.cap,s.samples) c v t a b)
    (hp : Initial.recover stmt pi L = some (p,s)) :
    ∃ answers u w j x k y,
      Success L (takeBytes 48) c answers u ∧ Success L (group 4) u v.eq.lambda w ∧
      Early L .first (start (s.cap,s.samples) target answers v.eq.lambda) w j x a ∧
      Early L .middle j x k y b ∧ Last L v.eq.lambda k y v t ∧
      ∃ (f : First) (m r : Block),
        f.logged L (start (s.cap,s.samples) target answers v.eq.lambda) a ∧
        f.seed.query = Initial.question (pi.extract 0 (pi.size-59)) p.state ∧
        logged m L .middle j b ∧ logged r L .last k v.cs ∧ r.last.out = v.samples.toList := by
  obtain ⟨answers,u,w,j,x,k,y,ha,hg,hf,hm,hr⟩ := h
  refine ⟨answers,u,w,j,x,k,y,ha,hg,hf,hm,hr,?_⟩
  obtain ⟨_,_,⟨sm,om,_,_,_,rm⟩,_⟩ := hf.seed
  obtain ⟨_,_,⟨sr,ort,_,_,_,rr⟩,_⟩ := hm.seed
  obtain ⟨sf,q,ofst,_,_,rf⟩ := recovered_seed hp
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,ff,_⟩ := hf
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,fm,_⟩ := hm
  obtain ⟨_,_,_,_,fr,_⟩ := hr
  obtain ⟨f,ef,ifst,af,_,_,f₀,f₁,f₂,f₃,_⟩ := ff.first sf rf
  obtain ⟨m,em,im,am,_,_,m₀,m₁,m₂,m₃,_⟩ := fm.later (by decide) sm rm
  obtain ⟨r,er,ir,ar,out,_,r₀,r₁,r₂,r₃,_⟩ := fr.later (by decide) sr rr
  subst sf sm sr
  exact ⟨f,m,r,⟨ofst,ifst,af,f₀,f₁,f₂,f₃,by rw [ifst]; exact rf⟩,q,
    ⟨om,im,am,m₀,m₁,m₂,m₃,by rw [im]; exact rm⟩,
    ⟨ort,ir,ar,r₀,r₁,r₂,r₃,by rw [ir]; exact rr⟩,out⟩
end
end Trial.Entry.Opening.Trace
end
end
section
section
namespace RecoveredProbes
open RecursionFast Lvm Lvm6 Lvm6.Balanced Adaptive ProbePath
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir LeanVM.Parameters
open scoped NNReal
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
set_option exponentiation.threshold 2048
open scoped Classical in
theorem repeats (S : Type) [Fintype S] (hs : Fintype.card S = 2^64)
    {n : Nat} (hn : n ∈ [12582912,6029312,2490368]) :
    Fintype.card {w : Fin n → S // Repeats 16 w} * 2^264 ≤ Fintype.card S ^ n := by
  have size : n^16 * n^16 ≤ 2^760 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl <;> decide
  apply Nat.le_of_mul_le_mul_right _ (show (0:Nat) < 2^760 by positivity)
  rw [Nat.mul_assoc, show (2:Nat)^264 * 2^760 = Fintype.card S ^ 16 by rw [hs]; decide]
  refine (repeat_count n 16 S).trans ?_
  rw [Nat.mul_comm (Fintype.card S ^ n)]
  exact Nat.mul_le_mul_right _ size
theorem domain_budget : (1309:Nat) + 3*2^16 ≤ 124*2^16 := by decide
def first : ProbePath 3 7 :=
  .step 1 1 57318 (.step 1 1 57318 (.step 0 1 57318 (.last 171977)))
def middle : ProbePath 3 6 :=
  .step 1 1188 1149 (.step 1 1280 1149 (.step 1 1380 1149 (.last 1486)))
def last : ProbePath 3 6 :=
  .step 1 13 20 (.step 1 19 20 (.step 1 27 20 (.last 40)))
theorem valid : first.valid ∧ middle.valid ∧ last.valid := by
  simp [first,middle,last,ProbePath.valid]
theorem spare :
    mass 24837 (2^80) first + 1 / 2^256 ≤ reserve 57318 ∧
    mass 1555 (2^77) middle + 1 / 2^256 ≤ reserve 1149 ∧
    mass 100 (2^76) last + 1 / 2^256 ≤ reserve 20 := by
  refine ⟨?_,?_,?_⟩ <;>
    norm_num [mass,first,middle,last,seedRate,tripleCount,tripleFloor,
      ProbePath.reserve,ProbePath.cutoff,card_E2] <;>
    rw [div_le_div_iff₀ (by positivity) (by positivity)] <;> norm_num
end RecoveredProbes
end
section
namespace Trial.Entry.Opening.Trace.First
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm6 Lvm6.UnifiedPot Lvm6.Balanced Adaptive
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir LeanVM.Parameters Finset
open Packed674 Columns14.Reader Packed674.Wire Packed674.BEEP Machine Machine.Future ProbePath
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {n : Nat} (D : Fin n ↪ E2) (d A : Nat)
def tail2 : ProbePath 0 9 := .last 171977
def tail1 : ProbePath 1 9 := .step 0 1 57318 tail2
def tail0 : ProbePath 2 8 := .step 1 1 57318 tail1
def seedLoss (s : State n 4) :=
  window (packProbes 3 7) (bad D d RecoveredProbes.first s.word (A+1))
def loss0 (s : State n 4) (r : RoundData) :=
  stepWindow D d (A+1) (k := 7) 1 57318 tail0 s r
def loss1 (s : State n 3) (r : RoundData) :=
  stepWindow D d (A+2) (k := 8) 1 57318 tail1 s r
def loss2 (s : State n 2) (r : RoundData) :=
  fixedWindow D d (A+3) (k := 9) 1 57318 tail2 s r
def loss3 (s : State n 1) (r : RoundData) :=
  finalWindow D d (A+4) 9 171977 s r
theorem cards (s : State n 4) (t : State n 3) (u : State n 2) (v : State n 1) (r : RoundData) :
    (loss0 D d A s r).card * 2^128 ≤ priceAt .first 0 * (2^128)^6 ∧
    (loss1 D d A t r).card * 2^128 ≤ priceAt .first 1 * (2^128)^5 ∧
    (loss2 D d A u r).card * 2^128 ≤ priceAt .first 2 * (2^128)^2 ∧
    (loss3 D d A v r).card * 2^128 ≤ priceAt .first 3 * (2^128)^2 :=
  ⟨step_card D d (A+1) (k := 7) 1 57318 tail0 s r,
   step_card D d (A+2) (k := 8) 1 57318 tail1 t r,
   fixed_card D d (A+3) (k := 9) 1 57318 tail2 u r,
   final_card D d (A+4) 9 171977 v r⟩
def after {m k : Nat} (s : State n (m+1)) (r : Round k) :=
  shift D d A s r.data r.a r.b
def scheduled (L : Log) (p : Plan) (s : State n 4) (b : First) : Prop :=
  let t := after D d (A+1) s b.first
  let u := after D d (A+2) t b.second
  let v := after D d (A+3) u b.third
  (∃ events, seedLoss D d A s ⊆ events ∧
    b.seed.Assigned L p (Opening.seedPrice .first) events) ∧
  b.first.segment.Assigned L p (priceAt .first 0) (loss0 D d A s b.first.data) ∧
  b.second.segment.Assigned L p (priceAt .first 1) (loss1 D d A t b.second.data) ∧
  b.third.segment.Assigned L p (priceAt .first 2) (loss2 D d A u b.third.data) ∧
  b.last.segment.Assigned L p (priceAt .first 3) (loss3 D d A v b.last.data)
def finish (s : State n 4) (b : First) :=
  after D d (A+4) (after D d (A+3) (after D d (A+2) (after D d (A+1) s b.first)
    b.second) b.third) b.last
theorem forward (s : State n 4) (b : First) {L : Log} {p : Plan}
    {current : PartialOpening} {a : Pairs} (obs : b.logged L current a)
    (clean : ¬FullBad L) (live : (book p L).failed = false)
    (assigned : scheduled D d A L p s b)
    (start : safe D d A s b.first.data.cs) :
    safe D d (A+4) (finish D d A s b) b.last.out := by
  obtain ⟨seed,_,_,first,second,third,last,_⟩ := obs
  obtain ⟨⟨events,sub,seedAssigned⟩,test₀,test₁,test₂,test₃⟩ := assigned
  have clear : b.seed.fields ∉ seedLoss D d A s :=
    fun h => Segment.clear seed clean live seedAssigned (sub h)
  rw [seedLoss,mem_window] at clear
  have ready : prepared D d (A+1) s b.first.data RecoveredProbes.first := ⟨_,clear,b.probes⟩
  obtain ⟨cs₁,add₁,new₁⟩ := b.link₀
  obtain ⟨cs₂,add₂,new₂⟩ := b.link₁
  let t := after D d (A+1) s b.first
  let u := after D d (A+2) t b.second
  let v := after D d (A+3) u b.third
  obtain ⟨i₁,h₁⟩ := step_clear D d (A+1) (k := 7) 1 57318 tail0 s
    b.first.data b.second.data _ _ _ b.first.pair cs₁ add₁ new₁ start ready
    (Segment.clear first clean live test₀)
  obtain ⟨i₂,h₂⟩ := step_clear D d (A+2) (k := 8) 1 57318 tail1 t
    b.second.data b.third.data _ _ _ b.second.pair cs₂ add₂ new₂ i₁ h₁
    (Segment.clear second clean live test₁)
  obtain ⟨i₃,h₃⟩ := fixed_clear D d (A+3) (k := 9) 1 57318 tail2 u
    b.third.data b.last.data _ _ _ b.third.pair [] (by rw [List.append_nil]; exact b.link₂)
    (fun i => Fin.elim0 i) i₂ h₂ (Segment.clear third clean live test₂)
  exact final_clear D d (A+4) 9 171977 v b.last.data _ _ _ b.last.pair i₃ h₃
    (Segment.clear last clean live test₃)
end
end Trial.Entry.Opening.Trace.First
end
section
namespace Trial.Entry.Opening.Trace.Later
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm6 Lvm6.UnifiedPot Lvm6.Balanced Adaptive
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir LeanVM.Parameters Finset
open Packed674 Columns14.Reader Packed674.Wire Packed674.BEEP Machine Machine.Future ProbePath
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
inductive Stage | middle | last
def layer : Stage → Layer | .middle => .middle | .last => .last
def path : Stage → ProbePath 3 6
  | .middle => RecoveredProbes.middle
  | .last => RecoveredProbes.last
def c0 : Stage → Nat | .middle => 1188 | .last => 13
def c1 : Stage → Nat | .middle => 1280 | .last => 19
def c2 : Stage → Nat | .middle => 1380 | .last => 27
def c3 : Stage → Nat | .middle => 1486 | .last => 40
variable (l : Stage) {n : Nat} (D : Fin n ↪ E2) (d A : Nat)
def g := Opening.seedPrice (layer l)
def tail2 : ProbePath 0 9 := .last (c3 l)
def tail1 : ProbePath 1 8 := .step 1 (c2 l) (g l) (tail2 l)
def tail0 : ProbePath 2 7 := .step 1 (c1 l) (g l) (tail1 l)
theorem path_eq : path l = (.step 1 (c0 l) (g l) (tail0 l) : ProbePath 3 6) := by
  cases l <;> rfl
def seedLoss (s : State n 4) :=
  window (packProbes 3 6) (bad D d (path l) s.word (A+1))
def loss0 (s : State n 4) (r : RoundData) :=
  stepWindow D d (A+1) (k := 6) (c0 l) (g l) (tail0 l) s r
def loss1 (s : State n 3) (r : RoundData) :=
  stepWindow D d (A+2) (k := 7) (c1 l) (g l) (tail1 l) s r
def loss2 (s : State n 2) (r : RoundData) :=
  stepWindow D d (A+3) (k := 8) (c2 l) (g l) (tail2 l) s r
def loss3 (s : State n 1) (r : RoundData) :=
  finalWindow D d (A+4) 9 (c3 l) s r
theorem cards (s : State n 4) (t : State n 3) (u : State n 2) (v : State n 1) (r : RoundData) :
    (loss0 l D d A s r).card * 2^128 ≤ priceAt (layer l) 0 * (2^128)^6 ∧
    (loss1 l D d A t r).card * 2^128 ≤ priceAt (layer l) 1 * (2^128)^5 ∧
    (loss2 l D d A u r).card * 2^128 ≤ priceAt (layer l) 2 * (2^128)^4 ∧
    (loss3 l D d A v r).card * 2^128 ≤ priceAt (layer l) 3 * (2^128)^2 :=
by
  refine ⟨?_,?_,?_,?_⟩
  · have e : priceAt (layer l) 0 = c0 l + 2 + g l := by cases l <;> decide
    rw [e]; exact step_card D d (A+1) (k := 6) (c0 l) (g l) (tail0 l) s r
  · have e : priceAt (layer l) 1 = c1 l + 2 + g l := by cases l <;> decide
    rw [e]; exact step_card D d (A+2) (k := 7) (c1 l) (g l) (tail1 l) t r
  · have e : priceAt (layer l) 2 = c2 l + 2 + g l := by cases l <;> decide
    rw [e]; exact step_card D d (A+3) (k := 8) (c2 l) (g l) (tail2 l) u r
  · have e : priceAt (layer l) 3 = c3 l + 2 := by cases l <;> decide
    rw [e]; exact final_card D d (A+4) 9 (c3 l) v r
def after {m k : Nat} (s : State n (m+1)) (r : Round k) :=
  shift D d A s r.data r.a r.b
def scheduled (L : Log) (p : Plan) (s : State n 4) (b : Block) : Prop :=
  let t := after D d (A+1) s b.first
  let u := after D d (A+2) t b.second
  let v := after D d (A+3) u b.third
  (∃ events, seedLoss l D d A s ⊆ events ∧
    b.seed.Assigned L p (Opening.seedPrice (layer l)) events) ∧
  b.first.segment.Assigned L p (priceAt (layer l) 0) (loss0 l D d A s b.first.data) ∧
  b.second.segment.Assigned L p (priceAt (layer l) 1) (loss1 l D d A t b.second.data) ∧
  b.third.segment.Assigned L p (priceAt (layer l) 2) (loss2 l D d A u b.third.data) ∧
  b.last.segment.Assigned L p (priceAt (layer l) 3) (loss3 l D d A v b.last.data)
def finish (s : State n 4) (b : Block) :=
  after D d (A+4) (after D d (A+3) (after D d (A+2) (after D d (A+1) s b.first)
    b.second) b.third) b.last
theorem forward (s : State n 4) (b : Block) {L : Log} {p : Plan}
    {current : PartialOpening} {a : Pairs} (obs : logged b L (layer l) current a)
    (clean : ¬FullBad L) (live : (book p L).failed = false)
    (assigned : scheduled l D d A L p s b)
    (start : safe D d A s b.first.data.cs) :
    safe D d (A+4) (finish D d A s b) b.last.out := by
  obtain ⟨seed,_,_,first,second,third,last,_⟩ := obs
  obtain ⟨⟨events,sub,seedAssigned⟩,test₀,test₁,test₂,test₃⟩ := assigned
  have clear : b.seed.fields ∉ seedLoss l D d A s :=
    fun h => Segment.clear seed clean live seedAssigned (sub h)
  rw [seedLoss,mem_window] at clear
  have ready : prepared D d (A+1) s b.first.data (path l) := ⟨_,clear,b.probes⟩
  rw [path_eq] at ready
  obtain ⟨cs₁,add₁,new₁⟩ := b.link₀
  obtain ⟨cs₂,add₂,new₂⟩ := b.link₁
  obtain ⟨cs₃,add₃,new₃⟩ := b.link₂
  let t := after D d (A+1) s b.first
  let u := after D d (A+2) t b.second
  let v := after D d (A+3) u b.third
  obtain ⟨i₁,h₁⟩ := step_clear D d (A+1) (k := 6) (c0 l) (g l) (tail0 l) s
    b.first.data b.second.data _ _ _ b.first.pair cs₁ add₁ new₁ start ready
    (Segment.clear first clean live test₀)
  obtain ⟨i₂,h₂⟩ := step_clear D d (A+2) (k := 7) (c1 l) (g l) (tail1 l) t
    b.second.data b.third.data _ _ _ b.second.pair cs₂ add₂ new₂ i₁ h₁
    (Segment.clear second clean live test₁)
  obtain ⟨i₃,h₃⟩ := step_clear D d (A+3) (k := 8) (c2 l) (g l) (tail2 l) u
    b.third.data b.last.data _ _ _ b.third.pair cs₃ add₃ new₃ i₂ h₂ (Segment.clear third clean live test₂)
  exact final_clear D d (A+4) 9 (c3 l) v b.last.data _ _ _ b.last.pair i₃ h₃
    (Segment.clear last clean live test₃)
end
end Trial.Entry.Opening.Trace.Later
end
section
namespace Trial.Entry.Opening.Trace
open RecursionFast Lvm Lvm6 Lvm6.Balanced Adaptive Adaptive.DensePruning
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir LeanVM.Parameters Finset
open Packed674 Packed674.BEEP Machine ProbePath
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
def clash (k : Nat) (C : Finset (Tup E2 4)) : Finset (ProbeVector 4 k) :=
  ((C ×ˢ C).filter fun p => p.1 ≠ p.2).biUnion
    fun p => Fintype.piFinset fun _ => collisionsAt p.1 p.2
theorem unique {k : Nat} {C : Finset (Tup E2 4)} {v : ProbeVector 4 k}
    (clear : v ∉ clash k C) {P Q : Tup E2 4} (hp : P ∈ C) (hq : Q ∈ C)
    (eq : ∀ i, probeValue P (v i) = probeValue Q (v i)) : P = Q := by
  by_contra ne
  exact clear (mem_biUnion.mpr ⟨(P,Q),mem_filter.mpr ⟨mem_product.mpr ⟨hp,hq⟩,ne⟩,
    Fintype.mem_piFinset.mpr fun i => mem_filter.mpr ⟨mem_univ _,eq i⟩⟩)
theorem seven_inj : Function.Injective seven := by
  intro d e h
  apply pack_inj 3 7
  refine Prod.ext (funext fun i => Prod.ext ?_ (funext fun j => ?_)) (funext fun i => ?_)
  · simpa only [seven] using congrArg Prod.fst (congrFun h i)
  · simpa only [seven,Fin.cons_succ] using congrFun (congrArg Prod.snd (congrFun h i)) j.succ
  · simpa only [seven,Fin.cons_zero] using congrFun (congrArg Prod.snd (congrFun h i)) 0
def Candidates (d : Nat) (C : Finset (Tup E2 4)) : Prop :=
  C.card ≤ 2^96 ∧ ∀ P ∈ C, DegLE d P
theorem clash_rate {k d : Nat} {C : Finset (Tup E2 4)}
    (z : (Fin (k*5) → E2) → ProbeVector 4 k) (inj : Function.Injective z)
    (h : Candidates d C) (small : d+4 ≤ 2^16) (count : k = 6 ∨ k = 7) :
    density (window z (clash k C)) ≤ 1 / 2^256 := by
  have bound : (window z (clash k C)).card ≤ (clash k C).card :=
    card_le_card_of_injOn _ (fun d hd => (window_mem _ _ _).mp hd) inj.injOn
  have prod : (C ×ˢ C).card ≤ 2^96 * 2^96 := by
    rw [card_product]
    exact Nat.mul_le_mul h.1 h.1
  have card : (clash k C).card ≤ (2^96 * 2^96) * ((2^16) * Fintype.card E2 ^ 4)^k := by
    refine le_trans (card_biUnion_le_card_mul _ _ _ ?_)
      (Nat.mul_le_mul_right _ ((card_filter_le _ _).trans prod))
    intro p hp
    obtain ⟨mem,ne⟩ := mem_filter.mp hp
    obtain ⟨left,right⟩ := mem_product.mp mem
    rw [Fintype.card_piFinset_const]
    exact Nat.pow_le_pow_left ((collision_bound _ _ (h.2 _ left) (h.2 _ right) ne).trans
      (Nat.mul_le_mul_right _ small)) _
  rw [density,Fintype.card_fun,Fintype.card_fin,card_E2,div_le_div_iff₀ (by positivity) (by positivity),
    one_mul]
  have estimate := bound.trans card
  rw [card_E2] at estimate
  exact_mod_cast (Nat.mul_le_mul_right (2^256) estimate).trans
    (show _ ≤ (2^128)^(k*5) by rcases count with rfl | rfl <;> decide)
variable {n : Nat} (D : Fin n ↪ E2) (A : Nat) (s : State n 4) (C : Finset (Tup E2 4))
theorem joint_price {d k B price : Nat} {path : ProbePath 3 k}
    (z : (Fin (k*5) → E2) → ProbeVector 4 k) (inj : Function.Injective z)
    (h : Candidates d C) (small : d+4 ≤ 2^16) (count : k = 6 ∨ k = 7)
    (big : d+3 ≤ n) (size : n*n ≤ 2 * Fintype.card E2)
    (cap : lists D d B path s.word (A+1)) (valid : path.valid)
    (spare : mass d B path + 1 / 2^256 ≤ ProbePath.reserve price) :
    (window (packProbes 3 k) (bad D d path s.word (A+1)) ∪ window z (clash k C)).card *
      2^128 ≤ price * (2^128)^(k*5) := by
  let e := window (packProbes 3 k) (bad D d path s.word (A+1)) ∪ window z (clash k C)
  have rate : density e ≤ ProbePath.reserve price := by
    refine (union_density _ _).trans ((add_le_add ?_ (clash_rate z inj h small count)).trans spare)
    exact (density_window _ _ _ (pack_inj 3 k) (pack_card 3 k).symm).trans
      (path_bound D path s.word (A+1) big size valid cap)
  rw [density,ProbePath.reserve,Fintype.card_fun,Fintype.card_fin,card_E2,
    div_le_div_iff₀ (by positivity) (by positivity)] at rate
  exact_mod_cast rate
def First.joint := First.seedLoss D 24837 A s ∪ window seven (clash 7 C)
theorem First.joint_card (big : 24837+3 ≤ n) (size : n*n ≤ 2 * Fintype.card E2)
    (cap : lists D 24837 (2^80) RecoveredProbes.first s.word (A+1)) (h : Candidates 24837 C) :
    (First.joint D A s C).card * 2^128 ≤ Opening.seedPrice .first * (2^128)^35 := by
  exact joint_price D A s C (k := 7) seven seven_inj h (by decide)
    (by decide) big size cap RecoveredProbes.valid.1 RecoveredProbes.spare.1
namespace Later
def degree : Stage → Nat | .middle => 1555 | .last => 100
def bits : Stage → Nat | .middle => 77 | .last => 76
def joint (l : Stage) := seedLoss l D (degree l) A s ∪ window fullProbes (clash 6 C)
theorem joint_card (l : Stage) (big : degree l + 3 ≤ n) (size : n*n ≤ 2 * Fintype.card E2)
    (cap : lists D (degree l) (2^bits l) (path l) s.word (A+1)) (h : Candidates (degree l) C) :
    (joint D A s C l).card * 2^128 ≤ Opening.seedPrice (layer l) * (2^128)^30 := by
  have spare : mass (degree l) (2^bits l) (path l) + 1 / 2^256 ≤
      ProbePath.reserve (Opening.seedPrice (layer l)) := by
    cases l
    · exact RecoveredProbes.spare.2.1
    · exact RecoveredProbes.spare.2.2
  have valid : (path l).valid := by
    cases l
    · exact RecoveredProbes.valid.2.1
    · exact RecoveredProbes.valid.2.2
  exact joint_price D A s C (k := 6) fullProbes full_inj h (by cases l <;> decide)
    (by decide) big size cap valid spare
end Later
end
end Trial.Entry.Opening.Trace
end
end
section
section
namespace Trial.Entry.Opening.Trace.Domain
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Adaptive Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Packed674 Machine BEEP ProbePath Packed674.Layer
open Machine.Charts (coords domain)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {n : Nat} (x : Fin n → Word)
def Marked (d marks bits : Nat) : Prop :=
  ∃ m ≤ 6, ∃ P : Fin (2^bits + 1) ↪ Tup E2 m, ∃ W : Wd E2 n m,
    ∃ D : Finset (Fin n), ∃ S : Fin (2^bits + 1) → Finset (Fin n),
      Set.InjOn x ↑D ∧ ∀ t, DegLE d (P t) ∧ S t ⊆ D ∧ (S t).card = marks ∧
        ∀ i ∈ S t, ∀ b, (P t b).eval (embed (x i)) = W b i
variable {d marks bits : Nat}
def index (j : Fin n) : Fin (univ.image x).card :=
  coords x ⟨x j,mem_image_of_mem x (mem_univ _)⟩
theorem at_index (j : Fin n) : domain x (index x j) = embed (x j) := by
  change embed ((coords x).symm (coords x ⟨x j,_⟩)).val = _
  rw [Equiv.symm_apply_apply]
theorem section_exists : ∃ f : Fin (univ.image x).card ↪ Fin n,
    ∀ i, index x (f i) = i := by
  have sur : Function.Surjective (index x) := by
    intro i
    obtain ⟨j,_,hj⟩ := mem_image.mp ((coords x).symm i).property
    refine ⟨j,(coords x).symm.injective ?_⟩
    rw [index,Equiv.symm_apply_apply]
    exact Subtype.ext hj
  choose f hf using sur
  exact ⟨⟨f,Function.RightInverse.injective hf⟩,hf⟩
theorem list_bound (hm : ¬ Marked x d marks bits) {m : Nat} (hm₆ : m ≤ 6)
    (W : Wd E2 (univ.image x).card m) (C : Finset (Tup E2 m))
    (ok : ∀ P ∈ C, DegLE (d) P ∧
      marks ≤ (agree (domain x) P W).card) : C.card ≤ 2^bits := by
  by_contra! h
  obtain ⟨pick⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (2^bits+1)) ≤ Fintype.card ↥C by
      rw [Fintype.card_coe,Fintype.card_fin]; exact h)
  obtain ⟨f,hf⟩ := section_exists x
  choose S sub count using fun t => exists_subset_card_eq (ok _ (pick t).property).2
  apply hm
  refine ⟨m,hm₆,pick.trans (Function.Embedding.subtype _),fun b j => W b (index x j),
    univ.map f,fun t => (S t).map f,?_,?_⟩
  · intro i hi j hj he
    obtain ⟨a,_,rfl⟩ := mem_map.mp hi
    obtain ⟨b,_,rfl⟩ := mem_map.mp hj
    have e : index x (f a) = index x (f b) := congrArg (coords x) (Subtype.ext he)
    rw [hf,hf] at e
    exact congrArg f e
  · intro t
    refine ⟨(ok _ (pick t).property).1,map_subset_map.mpr (subset_univ _),
      (card_map _).trans (count t),?_⟩
    intro i hi b
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    change ((pick t).val b).eval (embed (x (f j))) = W b (index x (f j))
    rw [← at_index,hf]
    exact (mem_agree _ _ _ _).mp (sub t hj) b
theorem dimensions (d : Nat) (space : d+3+15 ≤ n) (limit : n ≤ 2^25) (hr : ¬ Repeats 16 x) :
    d + 3 ≤ (univ.image x).card ∧
    (univ.image x).card * (univ.image x).card ≤ 2 * Fintype.card E2 := by
  have large := agreement_allowance x hr univ
  have small : (univ \ redundant x).card ≤ (univ.image x).card := by
    rw [← card_image_of_injOn (f := x) (s := univ \ redundant x)
      (fun i hi j hj => representative_inj x (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).2)]
    exact card_le_card (image_mono x (subset_univ _))
  rw [card_univ,Fintype.card_fin] at large
  refine ⟨by omega,?_⟩
  have sz : (univ.image x).card ≤ n :=
    card_image_le.trans (by rw [card_univ,Fintype.card_fin])
  exact (Nat.mul_le_mul (sz.trans limit) (sz.trans limit)).trans (by rw [card_E2]; decide)
theorem path_lists (hm : ¬ Marked x d marks bits) {m t : Nat} (p : ProbePath m t) (h : m ≤ 6)
    (Q : Wd E2 (univ.image x).card (m+1)) (A : Nat) (ha : marks ≤ A) :
    lists (domain x) (d) (2^bits) p Q A := by
  have bound {r : Nat} (hr : r ≤ 6) (V : Wd E2 (univ.image x).card (r+1))
      (a : Nat) (hh : marks ≤ a) (t : ChallengePair) :
      (foldList (domain x) V a (d) t).card ≤ 2^bits := by
    refine list_bound x hm hr (foldQ (domain x) t.1 t.2 V) _ ?_
    intro P hp
    obtain ⟨deg,count⟩ := (mem_tupleList _ _ _ _ _).mp hp
    exact ⟨deg,hh.trans count⟩
  induction p generalizing A with
  | last c => exact bound h Q A ha
  | step j c g tail ih => exact ⟨bound h Q A ha,fun _ => ih (by omega) _ _ (by omega)⟩
def candidates (d marks : Nat) (data : Fin n → ByteArray) : Finset (Tup E2 4) :=
  (Charts.choices x).biUnion fun R =>
    tupleList (domain x) (lanesWord (Charts.rows x data R)) marks d
theorem candidate_bound (hm : ¬ Marked x d marks bits) (hr : ¬ Repeats 16 x)
    (cap : bits ≤ 80) (data : Fin n → ByteArray) : Candidates d (candidates x d marks data) := by
  constructor
  · have size : 2^15 * 2^bits ≤ 2^96 := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    refine le_trans (card_biUnion_le_card_mul _ _ (2^bits) ?_)
      ((Nat.mul_le_mul_right _ (Charts.bound x hr)).trans size)
    exact fun R _ => list_bound x hm (by decide : 4 ≤ 6) (lanesWord (Charts.rows x data R)) _
      (fun P hp => (mem_tupleList _ _ _ _ _).mp hp)
  · intro P hp
    obtain ⟨R,_,mem⟩ := mem_biUnion.mp hp
    exact ((mem_tupleList _ _ _ _ _).mp mem).1
end
end Trial.Entry.Opening.Trace.Domain
end
section
namespace Trial.Entry.Opening.Trace.Domain
open RecursionFast Lvm Lvm6 Lvm6.Balanced Adaptive Adaptive.DensePruning Finset
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir LeanVM.Parameters
open Packed674 Machine BEEP ProbePath
open Machine.Charts (domain)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
def sites : Later.Stage → Nat | .middle => 9175040 | .last => 4194304
def marks : Later.Stage → Nat | .middle => 9700 | .last => 1022
theorem first_card (x : Fin 20971520 → Word) (data : Fin 20971520 → ByteArray)
    (s : State (univ.image x).card 4) (A : Nat) (ha : 119000 ≤ A+1)
    (hm : ¬ Marked x 24837 119000 80) (hr : ¬ Repeats 16 x) :
    (First.joint (domain x) A s (candidates x 24837 119000 data)).card * 2^128 ≤
      Opening.seedPrice .first * (2^128)^35 := by
  obtain ⟨big,size⟩ := dimensions x 24837 (by decide) (by decide) hr
  exact First.joint_card _ _ _ _ big size
    (path_lists x hm _ (by decide) _ _ ha) (candidate_bound x hm hr (by decide) data)
theorem later_card (l : Later.Stage) (x : Fin (sites l) → Word) (data : Fin (sites l) → ByteArray)
    (s : State (univ.image x).card 4) (A : Nat) (ha : marks l ≤ A+1)
    (hm : ¬ Marked x (Later.degree l) (marks l) (Later.bits l)) (hr : ¬ Repeats 16 x) :
    (Later.joint (domain x) A s (candidates x (Later.degree l) (marks l) data) l).card * 2^128 ≤
      Opening.seedPrice (Later.layer l) * (2^128)^30 := by
  obtain ⟨big,size⟩ := dimensions x (Later.degree l) (by cases l <;> decide) (by cases l <;> decide) hr
  exact Later.joint_card _ _ _ _ l big size
    (path_lists x hm _ (by decide) _ _ ha) (candidate_bound x hm hr (by cases l <;> decide) data)
end
end Trial.Entry.Opening.Trace.Domain
end
end
section
namespace Trial.Entry.Opening.Trace.Domain
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Adaptive Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Packed674 Machine BEEP ProbePath Packed674.Layer Recovery
open Machine.Charts (coords domain chooseRow exists_row)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 250000
variable {n : Nat} (x : Fin n → Word)
def representative (R : Finset (Fin n)) (i : Fin (univ.image x).card) :=
  chooseRow x R ((coords x).symm i)
theorem index_rep (R : Finset (Fin n)) (i : Fin (univ.image x).card) :
    index x (representative x R i) = i := by
  apply (coords x).symm.injective
  rw [index,Equiv.symm_apply_apply]
  apply Subtype.ext
  change x (chooseRow x R _) = _
  unfold chooseRow
  split
  next h => exact h.choose_spec.2
  next => exact (mem_filter.mp (min'_mem _ (exists_row x ((coords x).symm i)))).2
theorem retained (hr : ¬ Repeats 16 x) (R S : Finset (Fin n)) :
    S.card ≤ (univ.filter fun i => representative x R i ∈ S).card + 15 := by
  let f := representative x R
  let hit := univ.filter fun i => f i ∈ S
  have large := agreement_allowance x hr univ
  have small : (univ \ redundant x).card ≤ (univ.image x).card := by
    rw [← card_image_of_injOn (f := x) (s := univ \ redundant x)
      (fun i hi j hj => representative_inj x (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).2)]
    exact card_le_card (image_mono x (subset_univ _))
  have inj : Function.Injective f := Function.LeftInverse.injective (index_rep x R)
  have miss : (univ \ hit).image f ⊆ univ \ S := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact mem_sdiff.mpr ⟨mem_univ _,fun h =>
      (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,h⟩)⟩
  have b := card_le_card miss
  rw [card_image_of_injective _ inj,card_sdiff_of_subset (subset_univ _),
    card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at b
  have c := card_le_univ S
  rw [← card_univ] at c
  change S.card ≤ hit.card + 15
  omega
theorem folded_agreement {marks : Nat} (hr : ¬ Repeats 16 x) (R S : Finset (Fin n))
    (large : marks + 21 ≤ S.card) (data : Fin n → ByteArray)
    (cs : Array (FE2 × FE2)) (count : cs.size = 4) (P : E2[X])
    (hit : ∀ j ∈ S, RowFold.result (x j) cs (data j) = P.eval (embed (x j))) :
    marks + 6 ≤ (agree (domain x) (fun _ => P)
      (foldsQ (domain x) (m := 0) 4 (cs.toList.map roundOf) (lanesWord (Charts.rows x data R)))).card := by
  have h := retained x hr R S
  refine le_trans (b := (univ.filter fun i => representative x R i ∈ S).card)
    (by omega) (card_le_card ?_)
  intro i hi
  have e := (at_index x (representative x R i)).symm
  rw [index_rep] at e
  apply (mem_agree _ _ _ _).mpr
  intro b
  rw [lane0_eq b,← packed_fold _ _ _ (RowFold.pointK (x (representative x R i))) e.symm cs count]
  rw [← e]
  exact (hit _ (mem_filter.mp hi).2).symm
variable (data : Fin n → ByteArray)
def Candidate (marks : Nat) (W : BEEP.Weight) (claim : E2)
    (cs : List Packed674.Sample) (T : Tup E2 4) : Prop :=
  W T = claim ∧ Adaptive.passes cs T ∧ ∃ R ∈ Charts.choices x,
    marks + 2 ≤ (agree (domain x) T (lanesWord (Charts.rows x data R))).card
def initial (marks : Nat) (W : BEEP.Weight) (claim : E2) (cs : List Packed674.Sample)
    (R : Finset (Fin n)) : BEEP.State (univ.image x).card 4 :=
  ⟨lanesWord (Charts.rows x data R),W,claim,fun T => ¬Candidate x data marks W claim cs T⟩
theorem initial_safe (d marks : Nat) (W : BEEP.Weight) (claim : E2)
    (cs : List Packed674.Sample) (R : Finset (Fin n)) (h : R ∈ Charts.choices x) :
    BEEP.safe (domain x) d (marks + 2) (initial x data marks W claim cs R) cs := by
  intro T _ enough bad eq
  exact bad.1 ⟨eq,bad.2,R,h,enough⟩
def select (d marks : Nat) (cs : List Packed674.Sample) : Tup E2 4 :=
  if h : ∃ T ∈ candidates x d marks data, passes cs T then h.choose else 0
variable {d marks k : Nat} {cs : List Packed674.Sample} {W : BEEP.Weight} {claim : E2}
theorem select_eq {T : Tup E2 4} (deg : DegLE d T) (cand : Candidate x data marks W claim cs T)
    {v : ProbeVector 4 k} (read : ∀ i, fullRead cs (v i))
    (safe : v ∉ clash k (candidates x d marks data)) : select x data d marks cs = T := by
  obtain ⟨_,checks,R,hR,large⟩ := cand
  have mem : T ∈ candidates x d marks data := mem_biUnion.mpr ⟨R,hR,(mem_tupleList _ _ _ _ _).mpr
    ⟨deg,(Nat.le_add_right _ _).trans large⟩⟩
  have ex : ∃ U ∈ candidates x d marks data, passes cs U := ⟨T,mem,checks⟩
  rw [select,dite_eq_left ex]
  apply unique safe ex.choose_spec.1 mem
  intro i
  obtain ⟨check,hread,eq⟩ := read i
  rw [eq]
  exact (ex.choose_spec.2 check hread).trans (checks check hread).symm
def floor (marks i : Nat) := marks + 3 + i
def Matches (S : Finset (Fin n)) (T : Tup E2 4) :=
  ∀ {m : Nat} (pos : Fin m → Fin n) (dom : Fin m ↪ K),
    (∀ i, pos i ∈ S) → (∀ i, dom i = wK (x (pos i))) →
    (univ \ agree (extension dom) (lanesPoly T) (values fun i => data (pos i))).card ≤ 4
theorem recover_rows {S : Finset (Fin n)} {a : Pairs} {P : E2[X]}
    (hr : ¬ Repeats 16 x) (large : marks + 21 ≤ S.card)
    (count : a.size = 4) (hd : P.natDegree ≤ d)
    (hit : ∀ j ∈ S, RowFold.result (x j) a (data j) = P.eval (embed (x j)))
    {v : ProbeVector 4 k} (read : ∀ i, fullRead cs (v i))
    (clear : v ∉ clash k (candidates x d marks data))
    (good : ∀ R ∈ Charts.choices x, marks + 6 ≤ (agree (domain x) (fun _ => P)
      (foldsQ (domain x) (m := 0) 4 (a.toList.map roundOf) (lanesWord (Charts.rows x data R)))).card →
      ¬ pulls (domain x) (m := 0) (floor marks) d 0 4
        (a.toList.map roundOf) (lanesWord (Charts.rows x data R))
        (fun T => ¬Candidate x data marks W claim cs T) (fun _ => P)) :
    let T := select x data d marks cs
    DegLE d T ∧ Candidate x data marks W claim cs T ∧ Matches x data S T := by
  have deg : DegLE d (fun _ : Fin 0 → Bool => P) := fun _ => hd
  have noPull R hR := good R hR (folded_agreement x hr R _ large data a count P hit)
  let B := fun T => ¬Candidate x data marks W claim cs T
  have lift := four_lift (domain x) (Charts.rows x data ∅) d B (floor marks) a
  obtain ⟨T,ht,_,hb⟩ := lift (fun _ => P) ∅ 0 deg (by simp) (noPull ∅ (by simp [Charts.choices]))
  have cand := not_not.mp hb
  have eq := select_eq x data ht cand read clear
  dsimp only
  refine ⟨eq.symm ▸ ht,eq.symm ▸ cand,?_⟩
  intro m pos dom hp hx
  have inj : Function.Injective (fun j => x (pos j)) := by
    intro i j e
    exact dom.injective ((hx i).trans ((congrArg wK e).trans (hx j).symm))
  obtain ⟨R,hR,chosen⟩ := Charts.selected x data pos inj
  let D := domain x
  let raw := Charts.rows x data R
  obtain ⟨Q,hq,hb,err⟩ := restrict_four D raw dom (fun j => data (pos j))
    B (floor marks) a (fun _ => P) deg (noPull R hR) (fun j => by
      obtain ⟨i,hi,he⟩ := chosen j
      refine ⟨i,hi.trans (congrArg (algebraMap K E2) (hx j).symm),he,?_⟩
      change D i = _ at hi
      change raw i = _ at he
      apply (mem_agree _ _ _ _).mpr
      intro b
      rw [lane0_eq b,← packed_fold D raw i (RowFold.pointK (x (pos j))) hi a count,he,hi]
      exact (hit _ (hp j)).symm)
  rw [select_eq x data hq (not_not.mp hb) read clear]
  exact err
end
end Trial.Entry.Opening.Trace.Domain
end
section
section
namespace Trial.Entry.Opening.Trace
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm6 Lvm6.UnifiedPot Lvm6.Balanced Adaptive
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir LeanVM.Parameters Finset Polynomial
open Packed674 Columns14.Reader Packed674.Wire Packed674.BEEP Machine Machine.Future ProbePath
open Domain Adaptive.DensePruning Packed674.Layer
open Machine.Charts (domain)
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option maxRecDepth 7000
def First.projected (b : First) (W : BEEP.Weight) : PolyWeight :=
  (foldFn (foldFn (foldFn (foldFn W b.first.a.toE2) b.second.a.toE2) b.third.a.toE2)
    b.last.a.toE2).comp constantTuple
theorem First.projected_expand (b : First) (W : BEEP.Weight) (T : E2[X]) :
    b.projected W T = W (fun v => laneProduct (alphas b.challenges) v • T) := by
  simp only [First.projected,LinearMap.comp_apply,constantTuple,LinearMap.coe_mk,AddHom.coe_mk,
    fold_weight_expand]
  apply congrArg W
  funext v
  rw [show alphas b.challenges = [b.first.a,b.second.a,b.third.a,b.last.a] by simp [alphas,First.challenges,Round.pairFE]]
  rw [lane_product_cons,lane_product_cons,lane_product_cons,lane_product_cons]
  simp [laneProduct,mul_smul]
variable {n : Nat} (x : Fin n → Word) (data : Fin n → ByteArray) (W : BEEP.Weight)
    (claim : E2) {L : Log} {S : Finset (Fin n)} {a : Pairs} {P : E2[X]} {cur : PartialOpening}
namespace First
def issued (L : Log) (p : Plan) (b : First) (R : Finset (Fin n)) :=
  let s := initial x data 119000 W claim b.first.data.cs R
  let D := domain x
  let A := 119000 + 2
  let t := after D 24837 (A+1) s b.first
  let u := after D 24837 (A+2) t b.second
  let v := after D 24837 (A+3) u b.third
  b.seed.Assigned L p (Opening.seedPrice .first) (joint D A s (candidates x 24837 119000 data)) ∧
  b.first.segment.Assigned L p (priceAt .first 0) (loss0 D 24837 A s b.first.data) ∧
  b.second.segment.Assigned L p (priceAt .first 1) (loss1 D 24837 A t b.second.data) ∧
  b.third.segment.Assigned L p (priceAt .first 2) (loss2 D 24837 A u b.third.data) ∧
  b.last.segment.Assigned L p (priceAt .first 3) (loss3 D 24837 A v b.last.data)
theorem recover (b : First) (obs : b.logged L cur a)
    (clean : ¬FullBad L) (hr : ¬ Repeats 16 x) (large : 119000 + 21 ≤ S.card)
    (hd : P.natDegree ≤ 24837)
    (hit : ∀ j ∈ S, RowFold.result (x j) b.challenges (data j) = P.eval (embed (x j)))
    (holds : passes b.last.out (m := 0) (fun _ => P))
    (target : First.projected b W P = b.claim claim)
    (plan : Finset (Fin n) → Plan)
    (live : ∀ R ∈ Charts.choices x, (book (plan R) L).failed = false)
    (run : ∀ R ∈ Charts.choices x, issued x data W claim L (plan R) b R) :
    let T := select x data 24837 119000 b.first.data.cs
    DegLE 24837 T ∧ Candidate x data 119000 W claim b.first.data.cs T ∧ Matches x data S T := by
  have empty : ∅ ∈ Charts.choices x := by simp [Charts.choices]
  have clear := Segment.clear obs.1 clean (live _ empty) (run _ empty).1
  have read := obs.2.2.2.2.2.2.2
  refine recover_rows x data (a := b.challenges) hr large rfl hd hit read ?_ ?_
  · exact fun h => clear (mem_union_right _ ((window_mem _ _ _).mpr h))
  intro R hR enough
  let s := initial x data 119000 W claim b.first.data.cs R
  have issuedR := run R hR
  have assigned : scheduled (domain x) 24837 (119000+2) L (plan R) s b :=
    ⟨⟨_,fun _ m => mem_union_left _ m,issuedR.1⟩,issuedR.2⟩
  have inv := forward (domain x) 24837 (119000+2) s b obs clean (live _ hR) assigned
    (initial_safe x data _ _ _ _ _ R hR)
  have deg : DegLE 24837 (fun _ : Fin 0 → Bool => P) := fun _ => hd
  exact BEEP.close _ _ _ (finish (domain x) 24837 (119000+2) s b) b.last.out (fun _ => P)
    inv deg enough holds target
end First
namespace Later
variable (l : Stage)
def issued (L : Log) (p : Plan) (b : Block) (R : Finset (Fin n)) :=
  let s := initial x data (marks l) W claim b.first.data.cs R
  let D := domain x
  let A := (marks l) + 2
  let t := after D (degree l) (A+1) s b.first
  let u := after D (degree l) (A+2) t b.second
  let v := after D (degree l) (A+3) u b.third
  b.seed.Assigned L p (Opening.seedPrice (layer l)) (joint D A s (candidates x (degree l) (marks l) data) l) ∧
  b.first.segment.Assigned L p (priceAt (layer l) 0) (loss0 l D (degree l) A s b.first.data) ∧
  b.second.segment.Assigned L p (priceAt (layer l) 1) (loss1 l D (degree l) A t b.second.data) ∧
  b.third.segment.Assigned L p (priceAt (layer l) 2) (loss2 l D (degree l) A u b.third.data) ∧
  b.last.segment.Assigned L p (priceAt (layer l) 3) (loss3 l D (degree l) A v b.last.data)
theorem recover (b : Block) (obs : logged b L (layer l) cur a)
    (clean : ¬FullBad L) (hr : ¬ Repeats 16 x) (large : (marks l) + 21 ≤ S.card)
    (hd : P.natDegree ≤ (degree l))
    (hit : ∀ j ∈ S, RowFold.result (x j) b.challenges (data j) = P.eval (embed (x j)))
    (holds : passes b.last.out (m := 0) (fun _ => P))
    (target : BEEP.projected b W P = b.claim claim)
    (plan : Finset (Fin n) → Plan)
    (live : ∀ R ∈ Charts.choices x, (book (plan R) L).failed = false)
    (run : ∀ R ∈ Charts.choices x, issued x data W claim l L (plan R) b R) :
    let T := select x data (degree l) (marks l) b.first.data.cs
    DegLE (degree l) T ∧ Candidate x data (marks l) W claim b.first.data.cs T ∧ Matches x data S T := by
  have empty : ∅ ∈ Charts.choices x := by simp [Charts.choices]
  have clear := Segment.clear obs.1 clean (live _ empty) (run _ empty).1
  have read := obs.2.2.2.2.2.2.2
  refine recover_rows x data (a := b.challenges) hr large rfl hd hit read ?_ ?_
  · exact fun h => clear (mem_union_right _ ((window_mem _ _ _).mpr h))
  intro R hR enough
  let s := initial x data (marks l) W claim b.first.data.cs R
  have issuedR := run R hR
  have assigned : scheduled l (domain x) (degree l) ((marks l)+2) L (plan R) s b :=
    ⟨⟨_,fun _ m => mem_union_left _ m,issuedR.1⟩,issuedR.2⟩
  have inv := forward l (domain x) (degree l) ((marks l)+2) s b obs clean (live _ hR) assigned
    (initial_safe x data _ _ _ _ _ R hR)
  have deg : DegLE (degree l) (fun _ : Fin 0 → Bool => P) := fun _ => hd
  exact BEEP.close _ _ _ (finish (domain x) (degree l) ((marks l)+2) s b) b.last.out (fun _ => P)
    inv deg enough holds target
end Later
end
end Trial.Entry.Opening.Trace
end
section
namespace Trial.Entry.Opening.Trace
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm6 Lvm6.UnifiedPot Lvm6.Balanced Adaptive
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir LeanVM.Parameters Finset Polynomial
open Packed674 Columns14.Reader Packed674.Wire Packed674.BEEP Machine Machine.Future ProbePath
open Domain Trial.Entry.Opening.Trace.Auth
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {root : Digest} {L : Log} {a : Pairs} {P : E2[X]} {cur : PartialOpening}
    {cutoff : Nat} {c t : Cursor} {out : Nat × Array Packed674.Sample}
theorem First.from_openings (x : Fin (Opening.sites .first) → Word) (W : BEEP.Weight)
    (claim : E2) (b : First) (obs : b.logged L cur a)
    (auth : Openings L .first root a #[] c out t)
    (binding : Bound .first L root a x P cutoff c)
    (early : ∀ s ∈ out.2.toList, s.target.toE2 = P.eval s.z.toE2)
    (hr : ¬ Repeats 16 x) (hd : P.natDegree ≤ 24837)
    (holds : passes b.last.out (m := 0) (fun _ => P))
    (target : First.projected b W P = b.claim claim)
    (plan : Finset (Fin (Opening.sites .first)) → Plan)
    (live : ∀ R ∈ Charts.choices x, (book (plan R) L).failed = false)
    (run : ∀ R ∈ Charts.choices x,
      First.issued x (Auth.data .first (L.take cutoff) root) W claim L (plan R) b R) :
    let raw := Auth.data .first (L.take cutoff) root
    let T := select x raw 24837 119000 b.first.data.cs
    DegLE 24837 T ∧ Candidate x raw 119000 W claim b.first.data.cs T ∧
      Matches x raw (Auth.matchedSites .first (L.take cutoff) root x a P) T ∧
      119000 + 21 ≤ (Auth.matchedSites .first (L.take cutoff) root x a P).card := by
  have large := binding.enough auth (fun _ => early) (by intro h; cases h)
  have h := First.recover x _ W claim b obs binding.clean hr large hd
    (by rw [obs.2.2.1]; exact matches_hit) holds target plan live run
  exact ⟨h.1,h.2.1,h.2.2,large⟩
theorem Later.from_openings (l : Later.Stage) (x : Fin (Opening.sites (Later.layer l)) → Word)
    (W : BEEP.Weight) (claim : E2) (b : Block) (obs : logged b L (Later.layer l) cur a)
    {poly : Array FE2} (auth : Openings L (Later.layer l) root a poly c out t)
    (binding : Bound (Later.layer l) L root a x P cutoff c)
    (early : Later.layer l ≠ .last → ∀ s ∈ out.2.toList, s.target.toE2 = P.eval s.z.toE2)
    (finalEq : Later.layer l = .last → ∀ z, (eval132 z poly).toE2 = P.eval (Quad.C z.toBF64))
    (hr : ¬ Repeats 16 x) (hd : P.natDegree ≤ Later.degree l)
    (holds : passes b.last.out (m := 0) (fun _ => P))
    (target : BEEP.projected b W P = b.claim claim)
    (plan : Finset (Fin (Opening.sites (Later.layer l))) → Plan)
    (live : ∀ R ∈ Charts.choices x, (book (plan R) L).failed = false)
    (run : ∀ R ∈ Charts.choices x,
      Later.issued x (Auth.data (Later.layer l) (L.take cutoff) root) W claim l L (plan R) b R) :
    let raw := Auth.data (Later.layer l) (L.take cutoff) root
    let T := select x raw (Later.degree l) (Domain.marks l) b.first.data.cs
    DegLE (Later.degree l) T ∧ Candidate x raw (Domain.marks l) W claim b.first.data.cs T ∧
      Matches x raw (Auth.matchedSites (Later.layer l) (L.take cutoff) root x a P) T ∧
      Domain.marks l + 21 ≤ (Auth.matchedSites (Later.layer l) (L.take cutoff) root x a P).card := by
  have large := binding.enough auth early finalEq
  rw [show Draw.agreement (Later.layer l) = Domain.marks l by cases l <;> rfl] at large
  have h := Later.recover x _ W claim l b obs binding.clean hr large hd
    (by rw [obs.2.2.1]; exact matches_hit) holds target plan live run
  exact ⟨h.1,h.2.1,h.2.2,large⟩
end
end Trial.Entry.Opening.Trace
end
end
section
namespace Trial.Entry.Opening.Trace.Auth
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Packed674 Machine Packed674.Layer Packed674.Wire Opening76Bank Opening76Ledger
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
def test (l : Layer) (pre : Log) (S : Finset Nat) :=
  Draw.priced l (truncHitWeight l.idx pre) (S ∪ exceptions l pre)
theorem test_excess (l : Layer) (pre : Log) (S : Finset Nat) :
    (test l pre S).excess ≤ logExcess pre := by
  rw [test,Draw.priced_excess]
  refine le_trans (le_of_eq ?_) (treeExcess_le_logExcess (t := l.idx) (by cases l <;> decide) pre)
  unfold Draw.charge Draw.multiplier treeExcess bankMult
  rw [show Draw.allowance l = baseAllow l.idx by cases l <;> decide,
      show queries l = drawsOf l.idx by cases l <;> decide]
  rfl
variable {l : Layer} {L pre tail : Log} {root : Digest} {cs : Pairs} {poly : Array FE2}
    {x : Fin (sites l) → Word} {P : E2[X]} {c t : Cursor} {out : Nat × Array Packed674.Sample}
    {roots : Roots} {j : Fin L.length}
theorem draw_release (l : Layer) (S : Finset Nat) (hl : L.length < logCap)
    (clean : ¬FullBad L) (cost : Opening76Ledger.bindingCost (retro roots) L < 1)
    (fresh : request c ∉ L.map Prod.fst) :
    (∑ a : Digest, Opening76Ledger.bindingCost (retro roots) (L ++ [(request c,a)])) +
      (test l L S).excess * 2^256 ≤ Opening76Ledger.bindingCost (retro roots) L * 2^256 := by
  have sm : (request c).size ≤ 40 := by
    rw [request,ByteArray.size_append,
      show (digestBytes c.st).size = 32 from c.st.size_toArray,ByteArray.size_extract]
    omega
  have hm : classify (request c) = none := by
    cases eq : classify (request c) with
    | none => rfl
    | some info =>
      obtain ⟨b,t,d,j,w⟩ := info
      exact ((Nat.not_lt_of_ge sm) (classify_bounds eq).2.2.2.2.gt_request).elim
  refine le_trans ?_ $
    Opening76Ledger.binding_step_release (q := request c) (L := L) (retro := retro roots) (retro_law roots) hl clean cost fresh hm
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (test_excess l L S) zero_le)
theorem root_prefix {a : Digest} (clean : ¬FullBad L) (atRoot : L[j.val].2 = root)
    (log : L = (pre ++ [(request c,a)]) ++ tail) (before : j.val < pre.length) :
    frozenPrefix pre root = L.take (j.val+1) ∧
    ∀ q, (q,root) ∈ L → (q,root) ∈ L.take (j.val+1) := by
  have nd : (L.map Prod.snd).Nodup := Classical.byContradiction fun e => clean (.inr (.inl e))
  have sub : pre = L.take pre.length := by rw [log,List.append_assoc,List.take_left]
  have same (i : Nat) (hi : i < pre.length) : pre[i] = L[i]'(by rw [log]; simp; omega) := by
    have e : (L.take pre.length)[i]'(by rw [← sub]; exact hi) = pre[i] := by simp only [← sub]
    rw [← e,List.getElem_take]
  have unique (i : Nat) (hi : i < L.length) (h : L[i].2 = root) : i = j.val := by
    have e : (L.map Prod.snd)[i]'(by simp [hi]) = (L.map Prod.snd)[j.val]'(by simp) := by
      simpa only [List.getElem_map,atRoot] using h
    exact nd.getElem_inj_iff.mp e
  constructor
  · have mem : root ∈ pre.map Prod.snd :=
      List.mem_map.mpr ⟨pre[j.val],List.getElem_mem before,by rw [same,atRoot]⟩
    let i := (pre.map Prod.snd).idxOf root
    have hi : i < pre.length := by simpa [i] using List.idxOf_lt_length_iff.mpr mem
    have hv : pre[i].2 = root := by
      simpa only [List.getElem_map] using List.getElem_idxOf (List.idxOf_lt_length_iff.mpr mem)
    rw [same] at hv
    have he := unique i (by rw [log]; simp; omega) hv
    change pre.take (i+1) = _
    rw [he,sub,List.take_take,min_eq_left before]
  · intro q mem
    obtain ⟨k,hk,eq⟩ := List.mem_iff_getElem.mp mem
    have he := unique k hk (congrArg Prod.snd eq)
    exact List.mem_iff_getElem.mpr ⟨k,by rw [List.length_take]; omega,by rwa [List.getElem_take]⟩
theorem discharge (clean : ¬FullBad L) (safe : ¬Late.Bad L) (cap : L.length ≤ logCap)
    (cost : Opening76Ledger.bindingCost (retro roots) L < 1)
    (consistent : ∀ i : Fin (sites l), ∀ z, (l.point i.val).runLog L = some z → z = (x i).toNat)
    (atRoot : L[j.val].2 = root)
    (assigned : ∀ a pre tail, L = (pre ++ [(request c,a)]) ++ tail → Wire.ticket a < Opening.ticket l →
      j.val < pre.length ∧ roots l pre (request c) = root ∧
      ∃ p : Future.Plan, p.issue pre (request c) =
        (test l pre ((matchedSites l (L.take (j.val+1)) root x cs P).image Fin.val)).run ∧
        (Future.book p L).failed = false) :
    Bound l L root cs x P (j.val+1) c := by
  have good : ¬(ragBadTop28 L ∨ retro roots L) := by
    intro h
    rw [Opening76Ledger.bindingCost,ite_eq_left h] at cost
    exact lt_irrefl _ cost
  obtain ⟨top,no⟩ := not_or.mp good
  refine ⟨clean,consistent,?_⟩
  intro a pre tail log paid
  obtain ⟨before,rootEq,p,issued,live⟩ := assigned a pre tail log paid
  obtain ⟨frozen,early⟩ := root_prefix clean atRoot log before
  have stable := Opening76Bank.freeze clean safe cap log paid rootEq frozen before early top no
  have ht : ¬ragBadTop28 pre := ragNot_badTop28_of_append (suffix := [(request c,a)] ++ tail)
    (by rw [← List.append_assoc,← log]; exact top)
  exact ⟨truncHitWeight l.idx pre,exceptions l pre,p,stable,exceptions_le_truncHitWeight l ht,
    List.ne_nil_of_length_pos (by omega),issued,live⟩
end
end Trial.Entry.Opening.Trace.Auth
end
