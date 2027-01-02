import OpeningTrace76Pulse
import OpeningTrace76GridHeader
section
section
namespace Trial.Entry.Opening.Trace.Route
open RecursionFast Lvm Lvm.FS Lvm.T Lvm6 Lvm6.Balanced Adaptive
open Packed674 Packed674.Wire BEEP Columns14.Reader Machine.Future
open LeanVM.Parameters LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Polynomial
open Machine (Dispatch frozenPrefix)
open Machine.Chain (digestAt queryAt samplesAt drawsAt absorbed)
open _root_.Trial.Entry.Opening.Trace.Auth
open Opening76Domain (Ordinary fields)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 9000
attribute [local irreducible] gridSpan Columns14.Internal.schedule
def atRound (l : Layer) (j : Fin 4) :=
  blockIndex l + ![0,6,11,if l == .first then 13 else 15] j
def Posted (L : Log) (l : Layer) (t : Log) (f : Dispatch)
    (pulse : ByteArray → Log → Fin 4 → Ordinary) : Prop :=
  ∀ (j : Fin 4) {h : Log} {n : Nat} {q : ByteArray} {pre tail : Log} {a : Digest},
    Adds t h n → h.length = atRound l j → History L q h → 40 < q.size → q.size % 8 = 0 →
    L = (pre ++ [(q,a)]) ++ tail → f pre q h = (pulse q h j).val
variable {L t h : Log} {l : Layer} {f : Dispatch} {n k : Nat} {j : Fin 4}
    {r : Round k} {pulse : ByteArray → Log → Fin 4 → Ordinary} {root : Digest}
theorem posted_round (clean : ¬FullBad L) (post : Posted L l t f pulse)
    (here : RoundPlace L l h j.val r) (more : Adds t h n) (len : h.length = atRound l j)
    (price : Nat) (bad : Finset (Fin (k+2) → E2))
    (eq : (pulse r.segment.query h j).val.run = vector (fieldEvent price bad)) :
    r.segment.Assigned L (Machine.schedule (dispatch f)) price bad := by
  intro pre tail log
  obtain ⟨ne,issue⟩ := here.prior.issued clean f log
  rw [post j more len here.prior here.large here.aligned log] at issue
  exact ⟨ne,(congrArg Machine.Test.run issue).trans eq⟩
theorem added (t : Log) {k : Nat} (e : Round k) : Adds t (extendRound t e) (k+2) :=
  trail_adds
theorem extended (t : Log) {k : Nat} (e : Round k) :
    (extendRound t e).length = t.length+(k+2) := (added t e).len
end
end Trial.Entry.Opening.Trace.Route
end
section
namespace Trial.Entry.Opening.Trace.Route
open RecursionFast Lvm Lvm.FS Lvm.T Lvm6 Lvm6.Balanced Adaptive
open Packed674 Packed674.Wire BEEP Columns14.Reader Machine.Future
open LeanVM.Parameters LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Polynomial
open Machine (Dispatch frozenPrefix)
open Machine.Chain (digestAt queryAt samplesAt drawsAt absorbed)
open _root_.Trial.Entry.Opening.Trace.Auth
open Opening76Domain (Ordinary fields)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 9000
attribute [local irreducible] gridSpan Columns14.Internal.schedule
variable {L t : Log} {f : Dispatch} {n : Nat} {root : Digest}
    (D : Fin n ↪ E2) (d A : Nat) (s : State n 4)
attribute [local irreducible] First.after First.loss0 First.loss1 First.loss2 First.loss3
  Later.loss0 Later.loss1 Later.loss2 Later.loss3 roundData feed1 feed2 feed3
theorem first_assigned (b : First)
    (clean : ¬FullBad L) (placed : Placed L .first t root b.first b.second b.third b.last)
    (post : Posted L .first t f (firstPulse D d A (s,b.first.data.cs))) :
    let p := Machine.schedule (dispatch f)
    let v := First.after D d (A+1) s b.first
    let w := First.after D d (A+2) v b.second
    let z := First.after D d (A+3) w b.third
    b.first.segment.Assigned L p (priceAt .first 0) (First.loss0 D d A s b.first.data) ∧
    b.second.segment.Assigned L p (priceAt .first 1) (First.loss1 D d A v b.second.data) ∧
    b.third.segment.Assigned L p (priceAt .first 2) (First.loss2 D d A w b.third.data) ∧
    b.last.segment.Assigned L p (priceAt .first 3) (First.loss3 D d A z b.last.data) := by
  refine ⟨?_,?_,?_,?_⟩
  · refine posted_round (j := 0) clean post placed.p₀ (Adds.refl t) (placed.len) _ _ ?_
    simp only [firstPulse,roundData_eq _ placed.p₀]
    rfl
  · refine posted_round (j := 1) clean post placed.p₁ (added t b.first) (by simp only [extended,placed.len]; rfl) _ _ ?_
    simp only [firstPulse,read1 D d A s placed,roundData_eq _ placed.p₁]
    rfl
  · refine posted_round (j := 2) clean post placed.p₂ ((added t b.first).trans (added _ b.second)) (by simp only [extended,placed.len]; rfl) _ _ ?_
    simp only [firstPulse,read2 D d A s placed,roundData_eq _ placed.p₂]
    rfl
  · refine posted_round (j := 3) clean post placed.p₃ (((added t b.first).trans (added _ b.second)).trans (added _ b.third)) (by simp only [extended,placed.len]; rfl) _ _ ?_
    simp only [firstPulse,readFirst3 D d A s placed b.link₂,roundData_eq _ placed.p₃]
    rfl
theorem later_assigned (k : Later.Stage) (b : Block)
    (clean : ¬FullBad L) (placed : Placed L (Later.layer k) t root b.first b.second b.third b.last)
    (link : b.last.data.cs = b.third.out ++ [b.third.fresh (BEEP.pending (count (Later.layer k) 3-6) b.last.segment.query)])
    (post : Posted L (Later.layer k) t f (laterPulse D d A k (s,b.first.data.cs))) :
    let p := Machine.schedule (dispatch f)
    let v := First.after D d (A+1) s b.first
    let w := First.after D d (A+2) v b.second
    let z := First.after D d (A+3) w b.third
    b.first.segment.Assigned L p (priceAt (Later.layer k) 0) (Later.loss0 k D d A s b.first.data) ∧
    b.second.segment.Assigned L p (priceAt (Later.layer k) 1) (Later.loss1 k D d A v b.second.data) ∧
    b.third.segment.Assigned L p (priceAt (Later.layer k) 2) (Later.loss2 k D d A w b.third.data) ∧
    b.last.segment.Assigned L p (priceAt (Later.layer k) 3) (Later.loss3 k D d A z b.last.data) := by
  refine ⟨?_,?_,?_,?_⟩
  · refine posted_round (j := 0) clean post placed.p₀ (Adds.refl t) (placed.len) _ _ ?_
    simp only [laterPulse,roundData_eq _ placed.p₀]
    rfl
  · refine posted_round (j := 1) clean post placed.p₁ (added t b.first) (by simp only [extended,placed.len]; rfl) _ _ ?_
    simp only [laterPulse,read1 D d A s placed,roundData_eq _ placed.p₁]
    rfl
  · refine posted_round (j := 2) clean post placed.p₂ ((added t b.first).trans (added _ b.second)) (by simp only [extended,placed.len]; rfl) _ _ ?_
    simp only [laterPulse,read2 D d A s placed,roundData_eq _ placed.p₂]
    rfl
  · refine posted_round (j := 3) clean post placed.p₃ (((added t b.first).trans (added _ b.second)).trans (added _ b.third)) (by rw [extended,extended,extended,placed.len]; cases k <;> rfl) _ _ ?_
    simp only [laterPulse,readLater3 D d A s placed (by cases k <;> decide) link,roundData_eq _ placed.p₃]
    rfl
end
end Trial.Entry.Opening.Trace.Route
end
section
namespace Trial.Entry.Opening.Trace.Route
open RecursionFast Lvm Lvm.FS Lvm.T Lvm6 Lvm6.Balanced Adaptive
open Packed674 Packed674.Wire BEEP Columns14.Reader Machine.Future
open LeanVM.Parameters LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Polynomial
open Machine (Dispatch frozenPrefix)
open Machine.Chain (digestAt queryAt samplesAt drawsAt absorbed)
open _root_.Trial.Entry.Opening.Trace.Auth
open Opening76Domain (Ordinary fields)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 9000
attribute [local irreducible] gridSpan Columns14.Internal.schedule
theorem round_range (l : Layer) (j : Fin 4) :
    blockIndex l ≤ atRound l j ∧ atRound l j ≤ blockIndex l + (if l == .first then 13 else 15) := by
  cases l <;> fin_cases j <;> decide +kernel
theorem round_unique {l k : Layer} {i j : Fin 4} (eq : atRound l i = atRound k j) :
    (l,i) = (k,j) := by
  have a := round_range l i
  have b := round_range k j
  have same : l = k := by
    cases l <;> cases k <;> first | rfl |
      simp only [blockIndex,seedIndex] at a b; split_ifs at a b <;> omega
  subst k
  unfold atRound at eq
  have he := Nat.add_left_cancel eq
  have inj (n : Nat) (hn : n = 13 ∨ n = 15) : Function.Injective ![0,6,11,n] := by
    rcases hn with rfl|rfl <;> intro i j h <;> fin_cases i <;> fin_cases j <;> first | rfl | cases h
  have hi := inj _ (by split <;> simp) he
  rw [hi]
theorem round_separate (l : Layer) (j : Fin 4) :
    37+gridSpan < atRound l j ∧ (∀ k, atRound l j ≠ seedIndex k) ∧
      atRound l j ≠ drawIndex .first+3 ∧ atRound l j ≠ drawIndex .middle+3 := by
  have h := round_range l j
  cases l <;> simp only [drawIndex,seedIndex,blockIndex,beq_self_eq_true,ite_true] at h ⊢
  all_goals try split_ifs at h
  all_goals refine ⟨by omega,?_,by omega,by omega⟩
  all_goals intro k; cases k <;> dsimp only <;> omega
open Opening76Domain
open Lvm6.Balanced.Table
attribute [local irreducible] keys maskLimit
abbrev RoundTests := ∀ u : Assignment keys, Fin (maskLimit u) →
  Log → ByteArray → Log → Layer → Fin 4 → Ordinary
def roundEvents (tests : RoundTests) : Events := fun u i pre q t =>
  if h : ∃ z : Layer × Fin 4, t.length = atRound z.1 z.2 then
    tests u i pre q t h.choose.1 h.choose.2
  else skip
theorem round_fixed (vk : Digest) (temp : DynamicMatrix.Template) (grid : GridSource)
    (tests : RoundTests) (u : Assignment keys) (i : Fin (maskLimit u))
    (pre : Log) (q : ByteArray) (t : Log) (l : Layer) (j : Fin 4)
    (n : t.length = atRound l j) (large : 40 < q.size) (even : q.size % 8 = 0) :
    issue (frontEvents vk temp grid (seedEvents (switchEvents vk temp (roundEvents tests))))
      u i pre q t = (tests u i pre q t l j).val := by
  obtain ⟨after,ns,na,nb⟩ := round_separate l j
  have found : ∃ z : Layer × Fin 4, t.length = atRound z.1 z.2 := ⟨(l,j),n⟩
  have read : found.choose = (l,j) := round_unique (found.choose_spec.symm.trans n)
  have hit : Opening76Domain.base (frontEvents vk temp grid (seedEvents (switchEvents vk temp (roundEvents tests))))
      u i pre q t = (tests u i pre q t l j).val := by
    rw [Opening76Domain.base,ite_eq_left (Opening76Domain.aligned even),frontEvents,
      ite_eq_right (by omega),ite_eq_right (by omega),seedEvents,ite_eq_right (n.symm ▸ ns .first),
      ite_eq_right (n.symm ▸ ns .middle),ite_eq_right (n.symm ▸ ns .last),switchEvents,
      ite_eq_right (n.symm ▸ na),ite_eq_right (n.symm ▸ nb),roundEvents,dite_eq_left found,read]
  unfold issue
  split
  · rw [Route.overlay,ite_eq_right (not_le_of_gt large),hit]
  · exact hit
end
end Trial.Entry.Opening.Trace.Route
end
end
section
namespace Trial.Entry.Opening.Trace.Route
open RecursionFast Lvm Lvm.FS Lvm.T Lvm6 Lvm6.Balanced Adaptive
open Packed674 Packed674.Wire BEEP Columns14.Reader Machine.Future
open LeanVM.Parameters LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Polynomial
open Machine (Dispatch frozenPrefix)
open Machine.Chain (digestAt queryAt samplesAt drawsAt absorbed)
open _root_.Trial.Entry.Opening.Trace.Auth
open Opening76Domain (Ordinary fields)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 9000
attribute [local irreducible] gridSpan Columns14.Internal.schedule
open Machine.Charts (domain)
variable {n : Nat} (x : Fin n → Word) (raw : Fin n → ByteArray) (R : Finset (Fin n))
    (W : Weight) (claim : E2) (cs : List Sample)
attribute [local irreducible] Domain.candidates Machine.Charts.rows
theorem first_loss :
    First.joint (domain x) (119000+2) (Domain.initial x raw 119000 W claim cs R)
      (Domain.candidates x 24837 119000 raw) =
    First.joint (domain x) (119000+2) (Domain.initial x raw 119000 0 0 [] R)
      (Domain.candidates x 24837 119000 raw) := by simp only [First.joint,First.seedLoss,Domain.initial]
theorem later_loss (l : Later.Stage) :
    Later.joint (domain x) (Domain.marks l+2) (Domain.initial x raw (Domain.marks l) W claim cs R)
      (Domain.candidates x (Later.degree l) (Domain.marks l) raw) l =
    Later.joint (domain x) (Domain.marks l+2) (Domain.initial x raw (Domain.marks l) 0 0 [] R)
      (Domain.candidates x (Later.degree l) (Domain.marks l) raw) l := by simp only [Later.joint,Later.seedLoss,Domain.initial]
end
end Trial.Entry.Opening.Trace.Route
end
section
section
namespace Trial.Entry.Opening.Trace.Route
open RecursionFast Lvm Lvm.FS Lvm.T Lvm6 Lvm6.Balanced Adaptive
open Packed674 Packed674.Wire BEEP Columns14.Reader Machine.Future
open LeanVM.Parameters LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Polynomial
open Machine (Dispatch frozenPrefix)
open Machine.Chain (digestAt queryAt samplesAt drawsAt absorbed)
open _root_.Trial.Entry.Opening.Trace.Auth
open Opening76Domain (Ordinary fields)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 9000
attribute [local irreducible] gridSpan Columns14.Internal.schedule
open Opening76Domain
open Lvm6.Balanced.Table
open Machine.Charts (domain)
attribute [local irreducible] keys maskLimit FirstBatch.Fits SwitchBatch.decoded
def layerPulse (X : Coordinates) (l : Layer) (R : Finset (Fin (sites l)))
    (data : Fin (sites l) → ByteArray) (p : SwitchBatch.Prior) :
    ByteArray → Log → Fin 4 → Ordinary :=
  let cs := p.samples.toList
  let s := Domain.initial (X l) data (Draw.agreement l) p.W p.target.toE2 cs R
  let D := domain (X l)
  match l with
  | .first => firstPulse D 24837 (119000+2) (s,cs)
  | .middle => laterPulse D 1555 (9700+2) .middle (s,cs)
  | .last => laterPulse D 100 (1022+2) .last (s,cs)
def tests (vk : Digest) (temp : DynamicMatrix.Template) : RoundTests := fun u i pre q t l j =>
  if found : ∃ cl, FirstBatch.Fits vk temp pre (SwitchBatch.cut t (37+gridSpan)) cl then
    let p := SwitchBatch.decoded l (points u) found.choose t
    let root := rootAt l t
    let data := Auth.data l (frozenPrefix pre root) root
    layerPulse (points u) l (chart u l i) data p q t j
  else skip
def scheduled (vk : Digest) (temp : DynamicMatrix.Template) (grid : GridSource) : Events :=
  frontEvents vk temp grid (seedEvents (switchEvents vk temp (roundEvents (tests vk temp))))
open _root_.Trial.Entry.Public
open _root_.Trial.Entry
open SwitchBatch (Decoded clOf expected)
variable {L t : Log} {vk stmt st : Digest} {temp : Checked} {l : Layer} {u : Assignment keys}
    {d : Record76 L} {root : Digest} {a : Fin L.length}
theorem posted (grid : GridSource) (clean : ¬FullBad L)
    (dec : Decoded vk stmt temp d (points u) l t st)
    (seen : SeedSlot l t root) (rooted : Auth.RootEntry l L root a)
    (hr : ¬ Repeats 16 (points u l)) {R : Finset (Fin (sites l))}
    (mem : R ∈ Machine.Charts.choices (points u l)) :
    Posted L l t (issue (scheduled vk temp.val grid) u (Opening76Domain.slot u l R))
      (layerPulse (points u) l R (Auth.data l (L.take (a.val+1)) root) (expected stmt d l)) := by
  intro j h n q pre tail y add len hist large even log
  have fit := dec.fits add hist log
  have found : ∃ cl, FirstBatch.Fits vk temp.val pre (SwitchBatch.cut h (37+gridSpan)) cl :=
    ⟨clOf stmt d,fit⟩
  have unique := found.choose_spec.unique fit
  have ready := hist.prefix clean log
  rw [List.append_assoc] at log
  have slide := seen.next add
  have frozen := slide.frozen ready clean log rooted.atRoot
  unfold scheduled
  rw [round_fixed _ _ _ _ _ _ _ _ _ _ _ len large even]
  simp only [tests,dite_eq_left found,unique,slide.rootAt_eq,frozen,dec.prior add,chart_slot _ _ hr mem]
end
end Trial.Entry.Opening.Trace.Route
end
section
namespace Trial.Entry.Opening.Trace.Route
open RecursionFast Lvm Lvm.FS Lvm.T Lvm6 Lvm6.Balanced Adaptive
open Packed674 Packed674.Wire BEEP Columns14.Reader Machine.Future
open LeanVM.Parameters LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Polynomial
open Machine (Dispatch frozenPrefix)
open Machine.Chain (digestAt queryAt samplesAt drawsAt absorbed)
open _root_.Trial.Entry.Opening.Trace.Auth
open Opening76Domain (Ordinary fields)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 9000
attribute [local irreducible] gridSpan Columns14.Internal.schedule
open Opening76Domain
open Lvm6.Balanced.Table
open Machine.Charts (domain)
open _root_.Trial.Entry.Public
open _root_.Trial.Entry
open SwitchBatch (Decoded clOf expected)
variable {L t h : Log} {vk stmt st : Digest} {temp : Checked} {l : Layer} {u : Assignment keys}
    {d : Record76 L} {root : Digest} {a : Fin L.length} {pi : Proof}
attribute [local irreducible] keys maskLimit FirstBatch.Fits SwitchBatch.decoded
theorem decoded_at (clean : ¬FullBad L) (dec : Decoded vk stmt temp d (points u) l t st)
    (start : Track L h st) : Decoded vk stmt temp d (points u) l h st := by
  have cap : (digestBytes st ++ ByteArray.empty).size ≤ queryCap := by
    rw [ByteArray.append_empty,show (digestBytes st).size = 32 from st.size_toArray]; decide
  rwa [History.unique clean (start.atQuery cap) (dec.track.atQuery cap) rfl]
variable (grid : GridSource)
theorem first_issued (valid : d.Valid temp vk stmt pi)
    (live : Live (scheduled vk temp.val grid) L u)
    (dec : Decoded vk stmt temp d (points u) .first t st)
    (loc : d.u.first.placed L d.s.cap st) :
    ChartsLive L (points u) .first (fun p R => First.issued (points u .first)
      (Auth.data .first (L.take (d.i.val+1)) d.s.cap) d.weight
      (SwitchBatch.init stmt d).target.toE2 L p d.u.first R) := by
  obtain ⟨h,start,here⟩ := loc
  have clean := live.safe.clean
  have mark := decoded_at clean dec start
  have hr := (clean_points live.good).2.2.2 Layer.first
  have seed : SeedPlace L .first d.s.cap d.u.first.seed.query := by
    rw [valid.seed]; exact first_place valid.prefixOk
  refine ⟨chartPlan u .first (scheduled vk temp.val grid),fun R _ => chart_live _ _ live R,?_⟩
  intro R mem
  have post := posted grid clean mark here.slot valid.root₀ hr mem
  have data := valid.blocks.first.2.1
  let raw := Auth.data .first (L.take (d.i.val+1)) d.s.cap
  let s := Domain.initial (points u .first) raw 119000 d.weight
    (SwitchBatch.init stmt d).target.toE2 d.u.first.first.data.cs R
  have exactPost : Posted L .first h (issue (scheduled vk temp.val grid) u (Opening76Domain.slot u .first R))
      (firstPulse (domain (points u .first)) 24837 (119000+2) (s,d.u.first.first.data.cs)) := by
    unfold s
    rw [data]
    exact post
  have seedAss := firstAssigned live (seed_fixed vk temp.val grid (switchEvents vk temp.val (roundEvents (tests vk temp.val)))) d.u.first seed valid.root₀.atRoot mem
  refine ⟨?_,?_⟩
  · rw [first_loss]
    exact seedAss
  exact first_assigned _ _ _ s d.u.first clean here exactPost
end
end Trial.Entry.Opening.Trace.Route
end
section
namespace Trial.Entry.Opening.Trace.Route
open RecursionFast Lvm Lvm.FS Lvm.T Lvm6 Lvm6.Balanced Adaptive
open Packed674 Packed674.Wire BEEP Columns14.Reader Machine.Future
open LeanVM.Parameters LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Polynomial
open Machine (Dispatch frozenPrefix)
open Machine.Chain (digestAt queryAt samplesAt drawsAt absorbed)
open _root_.Trial.Entry.Opening.Trace.Auth
open Opening76Domain (Ordinary fields)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 9000
attribute [local irreducible] gridSpan Columns14.Internal.schedule
open Opening76Domain
open Lvm6.Balanced.Table
open Machine.Charts (domain)
open _root_.Trial.Entry.Public
open _root_.Trial.Entry
open SwitchBatch (Decoded clOf expected)
variable {L t h : Log} {vk stmt st : Digest} {temp : Checked} {l : Layer} {u : Assignment keys}
    {d : Record76 L} {root : Digest} {a : Fin L.length} {pi : Proof}
attribute [local irreducible] keys maskLimit FirstBatch.Fits SwitchBatch.decoded
variable (grid : GridSource)
theorem last_issued (valid : d.Valid temp vk stmt pi)
    (live : Live (scheduled vk temp.val grid) L u)
    (dec : Decoded vk stmt temp d (points u) .last t st)
    (loc : laterPlaced d.u.last L .last d.u.k.next.1 st) :
    ChartsLive L (points u) .last (fun p R => Later.issued (points u .last)
      (Auth.data .last (L.take (d.k.val+1)) d.u.k.next.1) (lastWeight d.weight d.u.first d.u.mid d.u.d d.u.e)
      d.u.k.target.toE2 .last L p d.u.last R) := by
  obtain ⟨h,start,here,link⟩ := loc
  have clean := live.safe.clean
  have mark := decoded_at clean dec start
  have hr := (clean_points live.good).2.2.2 Layer.last
  refine ⟨chartPlan u .last (scheduled vk temp.val grid),fun R _ => chart_live _ _ live R,?_⟩
  intro R mem
  have post := posted grid clean mark here.slot valid.root₂ hr mem
  have data := valid.blocks.last.2.1
  let raw := Auth.data .last (L.take (d.k.val+1)) d.u.k.next.1
  let s := Domain.initial (points u .last) raw 1022 (lastWeight d.weight d.u.first d.u.mid d.u.d d.u.e)
    d.u.k.target.toE2 d.u.last.first.data.cs R
  have exactPost : Posted L .last h (issue (scheduled vk temp.val grid) u (Opening76Domain.slot u .last R))
      (laterPulse (domain (points u .last)) 100 (1022+2) .last (s,d.u.last.first.data.cs)) := by
    unfold s
    rw [data]
    exact post
  have seedAss := lastAssigned live (seed_fixed vk temp.val grid (switchEvents vk temp.val (roundEvents (tests vk temp.val)))) d.u.last valid.blocks.seed₂ valid.root₂.atRoot mem
  refine ⟨?_,?_⟩
  · rw [later_loss]
    exact seedAss
  exact later_assigned _ _ _ s .last d.u.last clean here link exactPost
end
end Trial.Entry.Opening.Trace.Route
end
section
namespace Trial.Entry.Opening.Trace.Route
open RecursionFast Lvm Lvm.FS Lvm.T Lvm6 Lvm6.Balanced Adaptive
open Packed674 Packed674.Wire BEEP Columns14.Reader Machine.Future
open LeanVM.Parameters LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Polynomial
open Machine (Dispatch frozenPrefix)
open Machine.Chain (digestAt queryAt samplesAt drawsAt absorbed)
open _root_.Trial.Entry.Opening.Trace.Auth
open Opening76Domain (Ordinary fields)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 9000
attribute [local irreducible] gridSpan Columns14.Internal.schedule
open Opening76Domain
open Lvm6.Balanced.Table
open Machine.Charts (domain)
open _root_.Trial.Entry.Public
open _root_.Trial.Entry
open SwitchBatch (Decoded clOf expected)
variable {L t h : Log} {vk stmt st : Digest} {temp : Checked} {l : Layer} {u : Assignment keys}
    {d : Record76 L} {root : Digest} {a : Fin L.length} {pi : Proof}
attribute [local irreducible] keys maskLimit FirstBatch.Fits SwitchBatch.decoded
variable (grid : GridSource)
theorem middle_issued (valid : d.Valid temp vk stmt pi)
    (live : Live (scheduled vk temp.val grid) L u)
    (dec : Decoded vk stmt temp d (points u) .middle t st)
    (loc : laterPlaced d.u.mid L .middle d.u.j.next.1 st) :
    ChartsLive L (points u) .middle (fun p R => Later.issued (points u .middle)
      (Auth.data .middle (L.take (d.j.val+1)) d.u.j.next.1) (midWeight d.weight d.u.first d.u.d)
      d.u.j.target.toE2 .middle L p d.u.mid R) := by
  obtain ⟨h,start,here,link⟩ := loc
  have clean := live.safe.clean
  have mark := decoded_at clean dec start
  have hr := (clean_points live.good).2.2.2 Layer.middle
  refine ⟨chartPlan u .middle (scheduled vk temp.val grid),fun R _ => chart_live _ _ live R,?_⟩
  intro R mem
  have post := posted grid clean mark here.slot valid.root₁ hr mem
  have data := valid.blocks.mid.2.1
  let raw := Auth.data .middle (L.take (d.j.val+1)) d.u.j.next.1
  let s := Domain.initial (points u .middle) raw 9700 (midWeight d.weight d.u.first d.u.d)
    d.u.j.target.toE2 d.u.mid.first.data.cs R
  have exactPost : Posted L .middle h (issue (scheduled vk temp.val grid) u (Opening76Domain.slot u .middle R))
      (laterPulse (domain (points u .middle)) 1555 (9700+2) .middle (s,d.u.mid.first.data.cs)) := by
    unfold s
    rw [data]
    exact post
  have seedAss := middleAssigned live (seed_fixed vk temp.val grid (switchEvents vk temp.val (roundEvents (tests vk temp.val)))) d.u.mid valid.blocks.seed₁ valid.root₁.atRoot mem
  refine ⟨?_,?_⟩
  · rw [later_loss]
    exact seedAss
  exact later_assigned _ _ _ s .middle d.u.mid clean here link exactPost
end
end Trial.Entry.Opening.Trace.Route
end
end
