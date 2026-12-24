import BalancedProof6

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open ProbePath Lvm6.Balanced.Basis
open Deferred (density)
open scoped NNReal

open Lvm.FS Lvm.Replay Lvm.E2V
open Lvm6.VBMulti Lvm6.Ride Lvm6.PhB Lvm6.Ty Lvm6.Subfield32.Fast
open Lvm6.KBB Lvm6.KBB.Four Lvm6.KBB.Four.Fast
open Lvm6.SPB Lvm.Typed Lvm6.ProgB Lvm6.FrobK
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.EndToEnd.Front

def simpleNV : NV → Prop
  | .rd _ _ | .draw _ => True
  | _ => False

def simpleStream (s : ReadStream) : Prop := ∀ n ∈ s.1.toList, simpleNV n

theorem read_stream {st : ReadStream} (h : simpleStream st) (w : Nat) :
    simpleStream (readEvent st w) := by
  simp only [simpleStream,readEvent,Array.toList_push,List.forall_mem_append,List.forall_mem_singleton]
  exact ⟨h,trivial⟩

theorem full_stream {st : ReadStream} (h : simpleStream st) (n : Nat) :
    simpleStream (fullEvents st n) := by
  unfold fullEvents
  generalize List.range' 0 n = ks
  induction ks generalizing st with
  | nil => exact h
  | cons k ks ih => exact ih (read_stream h 16)

theorem wire_simple (f : Front) (a : Answers) :
    ∀ n ∈ Wire.events f a, simpleNV n := by
  rw [events_fold]
  suffices ∀ (ks : List Nat) (st : ReadStream), simpleStream st →
      simpleStream (ks.foldl (eventStep f a) st) from this _ _ (by simp [simpleStream])
  intro ks
  induction ks with
  | nil => exact fun _ h => h
  | cons k ks ih =>
    intro st h
    apply ih
    have hh := full_stream h (eventSize f k / 16)
    have ok : simpleStream (if eventSize f k % 16 == 8 then
        readEvent (fullEvents st (eventSize f k / 16)) 8 else fullEvents st (eventSize f k / 16)) := by
      split
      · exact read_stream hh 8
      · exact hh
    simp only [simpleStream,eventStep,Array.toList_push,List.forall_mem_append,List.forall_mem_singleton]
    exact ⟨ok,trivial⟩

def phaseEvent (raw : ByteArray) : NV → Ev
  | .rd o w => .read (eOfBytes (((Lvm.Replay.bl raw).drop o).take w))
  | .draw d => .sample (chalOf d)
  | _ => .grind 0

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open ProbePath Lvm6.Balanced.Basis
open Deferred (density)
open scoped NNReal

open Lvm.FS Lvm.Replay Lvm.E2V
open Lvm6.VBMulti Lvm6.Ride Lvm6.PhB Lvm6.Ty Lvm6.Subfield32.Fast
open Lvm6.KBB Lvm6.KBB.Four Lvm6.KBB.Four.Fast
open Lvm6.SPB Lvm.Typed Lvm6.ProgB Lvm6.FrobK
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.EndToEnd.Front
theorem reach_simple {α : Type} (P : VerifierProgram α) (raw : ByteArray)
    (out : α) (ns : List NV) (simple : ∀ n ∈ ns, simpleNV n)
    (h : List Ev) (Q : VerifierProgram α) (hr : P.Reach [] h) (atQ : P.after h = some Q)
    (rep : replayP Q (ns.map (NV.val raw)) = some (out,[])) :
    P.Reach [] (h ++ ns.map (phaseEvent raw)) ∧
    P.after (h ++ ns.map (phaseEvent raw)) = some (.ret out) := by
  induction ns generalizing h Q with
  | nil =>
    cases Q <;> simp only [List.map_nil,replayP,Option.some.injEq,Prod.mk.injEq,
      and_true,reduceCtorEq] at rep
    subst out
    simpa using And.intro hr atQ
  | cons n ns ih =>
    obtain ⟨hn,hs⟩ := List.forall_mem_cons.mp simple
    rw [List.map_cons,← List.singleton_append,← List.append_assoc]
    cases n with
    | rd o w =>
      cases Q <;> simp only [List.map_cons,NV.val,replayP,reduceCtorEq,Option.some.injEq,
        Prod.mk.injEq,List.cons_ne_nil,and_false] at rep
      exact ih hs _ _ (.read _ hr atQ) (by rw [VerifierProgram.after_append_single _ atQ]; simp only [phaseEvent,VerifierProgram.after]) rep
    | draw d =>
      cases Q <;> simp only [List.map_cons,NV.val,replayP,reduceCtorEq,Option.some.injEq,
        Prod.mk.injEq,List.cons_ne_nil,and_false] at rep
      exact ih hs _ _ (.sample _ hr atQ) (by rw [VerifierProgram.after_append_single _ atQ]; simp only [phaseEvent,VerifierProgram.after]) rep
    | _ => exact False.elim hn

theorem grid_escape {f : Front} {a : Answers} {out : PhaseOutput} (hg : guard6 = true)
    (s : Stack)
    (rep : replayP (openingPhase base6.Ti (hdrView P17B (hdrBytesB f.raw))
        (Wire.msg f 2 0).toE2) ((Wire.events f a).map (NV.val f.raw)) = some (out,[]))
    (valid : phaseHolds out s) (bad : ¬ eligibleStack base6.Ti (hdrView P17B (hdrBytesB f.raw))
        (Wire.msg f 2 0).toE2 s) :
    let S := gridSpec hg (hdrView P17B (hdrBytesB f.raw)) (Wire.msg f 2 0).toE2 s
    S.D [] [] ∧ S.V [] [] = 0 ∧ S.V [] ((Wire.events f a).map (phaseEvent f.raw)) = 1 := by
  intro S
  obtain ⟨hr,he⟩ := reach_simple (openingPhase base6.Ti (hdrView P17B (hdrBytesB f.raw)) (Wire.msg f 2 0).toE2) f.raw out _ (wire_simple f a) [] _ .nil (by rw [VerifierProgram.after]) rep
  rw [List.nil_append] at hr he
  exact ⟨S.start_D [] bad,le_bot_iff.mp (S.start_V [] bad),
    le_antisymm (S.le_one _ _) (S.retEnd hr he (fun hd => S.post hr he hd valid))⟩

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open ProbePath Lvm6.Balanced.Basis
open Deferred (density)
open scoped NNReal

open Lvm.FS Lvm.Replay Lvm.E2V
open Lvm6.VBMulti Lvm6.Ride Lvm6.PhB Lvm6.Ty Lvm6.Subfield32.Fast
open Lvm6.KBB Lvm6.KBB.Four Lvm6.KBB.Four.Fast
open Lvm6.SPB Lvm.Typed Lvm6.ProgB Lvm6.FrobK
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.EndToEnd.Front
open scoped ENNReal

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
    S.V [] (h ++ phaseSamples x) = 1

theorem phase_mass (n : Nat) (h : List Ev) (hr : P.Reach [] h) :
    (Fintype.card E : ℝ≥0∞)⁻¹ ^ n * ((phaseFails S h n).card : ℝ≥0∞) ≤ S.V [] h := by
  induction n generalizing h with
  | zero =>
    by_cases hv : S.V [] h = 1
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

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open Lvm.FS
open Deferred (density)
open scoped NNReal ENNReal

abbrev PhasePadding := Fin 8 → Fin UInt8.size

/-- Only the last eight bytes are independent padding for a full
cubic challenge. Its third limb includes the wire grinding word. -/
def phaseSplit (n : Nat) : Draw n ≃ (Fin n → E) × (Fin n → PhasePadding) :=
  Equiv.ofBijective (fun d => (chalOf ∘ d,fun i => (spare (d i)).2)) (by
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
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm.FS Lvm.X RecursionFast.PaperTheorem
open Wire (Answers Front Check)
open OpeningDraw (start grind)
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
open Merkle (replayLength replayWords replayOffset)

/-- Use short lists for closed layout checks. The kernel checks the
reassembled table against the wire schedule once. -/
private def layoutBlocks : List (List (Nat × Nat × Nat)) :=
  (List.range 23).map fun i => (Wire.schedule.toList.drop (16*i)).take 16

private def layoutAt (k : Nat) : Nat × Nat × Nat :=
  if k < 358 then (layoutBlocks.getD (k/16) []).getD (k%16) (0,0,0)
  else (0,0,0)

private theorem layoutAt_eq (k : Nat) :
    Wire.schedule[k]?.getD (0,0,0) = layoutAt k := by
  have tab : Wire.schedule = Array.ofFn (fun j : Fin 358 => layoutAt j.val) := by
    decide +kernel
  rw [tab, Array.getElem?_ofFn]
  split
  · rfl
  · next h => simp [layoutAt, h]

/-- Each request carrying phase data starts a new group. At request 45
the first 96 payload bytes answer the initial six probes. -/
def phaseSlots : List Nat :=
  List.range' 45 14 ++ List.range' (58+8) 54 ++ List.range' (119+3) 97

-- Verify the three runs once rather than re-evaluating the schedule in every slot check.
private theorem phaseSlots_eq : phaseSlots =
    (List.range' 45 174).filter (fun j => decide (j = 45 ∨ 32 < replayLength j)) := by
  simp only [replayLength, layoutAt_eq]
  decide +kernel

def phaseWidth (j : Nat) : Nat := if j = 58 then 8 else if j = 119 then 3 else 1

theorem mem_phaseSlots {j : Nat} :
    j ∈ phaseSlots ↔ (45 ≤ j ∧ j < 219) ∧ (j = 45 ∨ 32 < replayLength j) := by
  rw [phaseSlots_eq,List.mem_filter,List.mem_range'_1,decide_eq_true_eq]

/-- Every phase response is assigned to exactly one contiguous group. -/
theorem phase_partition :
    phaseSlots.flatMap (fun j => List.range' j (phaseWidth j)) = List.range' 45 174 := by
  decide +kernel

theorem phase_layout (j : Nat) (hj : j ∈ phaseSlots) :
    45 ≤ j ∧ j + phaseWidth j ≤ 219 ∧ 0 < phaseWidth j ∧ 0 < foldThreshold j ∧
    ∀ i : Nat, 0 < i → i < phaseWidth j → replayWords (j+i) = 0 := by
  have check : ∀ k ∈ phaseSlots, k + phaseWidth k ≤ 219 ∧ 0 < phaseWidth k ∧
      0 < foldThreshold k ∧ ∀ i : Fin (phaseWidth k), 0 < i.val → replayWords (k+i.val) = 0 := by
    simp only [replayWords, replayLength, foldThreshold, layoutAt_eq]
    decide +kernel
  obtain ⟨bound,pos,pow,empty⟩ := check j hj
  exact ⟨(mem_phaseSlots.mp hj).1.1,bound,pos,pow,fun i hi lt => empty ⟨i,lt⟩ hi⟩

theorem phase_event_size {f : Front} (layout : Merkle.ReplayLayout f)
    (size : 6616 ≤ f.raw.size) (j : Nat) (lo : 45 ≤ j) (hi : j < 219) :
    eventSize f j = replayLength j - 32 - (if j = 45 then 96 else 0) := by
  have bound := Merkle.replayOffset_mono (show j+1 ≤ 219 by omega)
  rw [Merkle.replayOffset_succ,replayOffset_226] at bound
  rw [eventSize,layout.slices j (by omega) (by omega),ByteArray.size_extract,
    layout.aligned j (by omega) (by omega)]
  simp only [beq_iff_eq]
  omega

theorem phase_recorded {L : Log} {f : Front} {a : Answers} {j : Nat}
    (records : ∀ k < 358, Entry L f a k) (layout : Merkle.ReplayLayout f)
    (slot : j ∈ phaseSlots) :
    Recorded L (request f a j) (segment a j (phaseWidth j)) ∧
    grind (ans a j) < foldThreshold j := by
  obtain ⟨lo,limit,_,threshold,empty⟩ := phase_layout j slot
  refine ⟨segment_recorded records _ _ (by omega) ?_,?_⟩
  · intro i hi hb
    rw [layout.slices _ (by omega) (by omega),empty i hi hb,Nat.mul_zero,Nat.add_zero]
    exact ByteArray.extract_eq_empty_iff.mpr (by omega)
  · exact Or.resolve_left (records j (by omega)).2 (Nat.ne_of_gt threshold)

end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open ProbePath Lvm6.Balanced.Basis
open Deferred (density)
open scoped NNReal

open Lvm.FS Lvm.Replay Lvm.E2V
open Lvm6.VBMulti Lvm6.Ride Lvm6.PhB Lvm6.Ty Lvm6.Subfield32.Fast
open Lvm6.KBB Lvm6.KBB.Four Lvm6.KBB.Four.Fast
open Lvm6.SPB Lvm.Typed Lvm6.ProgB Lvm6.FrobK
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.EndToEnd.Front
open scoped ENNReal

variable {α : Type} {P : VerifierProgram α} {pre : List Ev → Prop}
    {post : α → List Ev → Prop} (S : Spec P pre post Lvm6.εI 0 0)

/-- Only charge a reachable prefix at which the reference specification
already bounds the group. The answer's third limb includes its grinding
word, so there is no additional independent grinding discount. -/
def phaseWindow (h : List Ev) (n : Nat) : Finset (Draw n) :=
  if P.Reach [] h ∧ S.V [] h ≤ Lvm6.εI then phaseDraw (phaseFails S h n) else ∅

theorem phase_window_rate (h : List Ev) (n : Nat) :
    density (phaseWindow S h n) ≤ Deferred.rate := by
  unfold phaseWindow
  split
  · rename_i good
    apply ENNReal.coe_le_coe.mp
    rw [phase_density_ennreal]
    refine (phase_mass S n h good.1).trans (good.2.trans ?_)
    have eq : Lvm6.εI = ((25 / 2^133 : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_div (by positivity)]
      norm_num [Lvm6.εI,← ENNReal.inv_pow,← div_eq_mul_inv]
    rw [eq,ENNReal.coe_le_coe,Deferred.rate,div_le_div_iff₀ (by positivity) (by positivity)]
    norm_num
  · simp [density]

theorem phase_window_clear (h : List Ev) {n : Nat} (x : Draw n)
    (hr : P.Reach [] h) (small : S.V [] h ≤ Lvm6.εI)
    (existsAfter : P.after (h ++ phaseSamples (chalOf ∘ x)) ≠ none)
    (miss : x ∉ phaseWindow S h n) :
    S.V [] (h ++ phaseSamples (chalOf ∘ x)) ≠ 1 := by
  intro one
  rw [phaseWindow,ite_eq_left (And.intro hr small)] at miss
  exact miss (mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,existsAfter,one⟩⟩)

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open ProbePath Lvm6.Balanced.Basis
open Deferred (density)
open scoped NNReal

open Lvm.FS Lvm.Replay Lvm.E2V
open Lvm6.VBMulti Lvm6.Ride Lvm6.PhB Lvm6.Ty Lvm6.Subfield32.Fast
open Lvm6.KBB Lvm6.KBB.Four Lvm6.KBB.Four.Fast
open Lvm6.SPB Lvm.Typed Lvm6.ProgB Lvm6.FrobK
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.EndToEnd.Front

open Merkle (replayWords replayOffset replayOffset_succ ReplayLayout)
variable {f g : Front} {a b : Answers} {j N : Nat}

/-- All phase reads through request j, stopping just before its draw. -/
def phasePrefix (f : Front) (a : Answers) (j : Nat) : List Ev :=
  (((List.range' 45 (j+1-45)).foldl (eventStep f a) (#[],976)).1.toList.dropLast).map
    (phaseEvent f.raw)

def phasePast (f : Front) (a : Answers) (j : Nat) : List Ev :=
  ((List.range' 45 (j-45)).foldl (eventStep f a) (#[],976)).1.toList.map (phaseEvent f.raw)

private theorem drop_draw (ns : List NV) (x : NV) : (ns ++ [x]).dropLast = ns := by
  exact List.dropLast_concat

theorem phase_past_succ (f : Front) (a : Answers) (j : Nat) (lo : 45 ≤ j) :
    phasePast f a (j+1) = phasePrefix f a j ++ [.sample (chalOf (ans a j))] := by
  unfold phasePast phasePrefix
  rw [show j+1-45 = (j-45)+1 by omega,List.range'_1_concat,List.foldl_append,
    List.foldl_cons,List.foldl_nil,show 45+(j-45) = j by omega]
  simp only [eventStep,Array.toList_push,List.map_append,List.map_singleton,drop_draw,phaseEvent]

private theorem full_read_values (raw : ByteArray) (st : ReadStream) (n : Nat) :
    ∃ rs : List E, rs.length = n ∧ (fullEvents st n).1.toList.map (phaseEvent raw) =
      st.1.toList.map (phaseEvent raw) ++ rs.map Ev.read := by
  induction n with
  | zero => exact ⟨[],rfl,by simp [fullEvents]⟩
  | succ n ih =>
    obtain ⟨rs,len,eq⟩ := ih
    let x := eOfBytes (((bl raw).drop (fullEvents st n).2).take 16)
    have step : fullEvents st (n+1) = readEvent (fullEvents st n) 16 := by
      rw [fullEvents,List.range'_1_concat,List.foldl_append]
      rfl
    refine ⟨rs ++ [x],by simp [len],?_⟩
    rw [step]
    simp only [readEvent,Array.toList_push,List.map_append,List.map_singleton,eq,
      List.append_assoc,phaseEvent,x]

private theorem phase_read_count (f : Front) (a : Answers) (j : Nat) (lo : 45 ≤ j) :
    ∃ rs : List E, rs.length = eventSize f j / 16 + (if eventSize f j % 16 == 8 then 1 else 0) ∧
      phasePrefix f a j = phasePast f a j ++ rs.map Ev.read := by
  let st : ReadStream := (List.range' 45 (j-45)).foldl (eventStep f a) (#[],976)
  let t := fullEvents st (eventSize f j / 16)
  have step : phasePrefix f a j =
      (if eventSize f j % 16 == 8 then readEvent t 8 else t).1.toList.map (phaseEvent f.raw) := by
    unfold phasePrefix
    rw [show j+1-45 = (j-45)+1 by omega,List.range'_1_concat,List.foldl_append,
      List.foldl_cons,List.foldl_nil,show 45+(j-45) = j by omega]
    simp only [eventStep,Array.toList_push,drop_draw,t,st]
  obtain ⟨rs,len,eq⟩ := full_read_values f.raw st (eventSize f j / 16)
  change t.1.toList.map (phaseEvent f.raw) = phasePast f a j ++ rs.map Ev.read at eq
  rw [step]
  split
  · let x := eOfBytes (((bl f.raw).drop t.2).take 8)
    refine ⟨rs ++ [x],by simp [len],?_⟩
    simp only [readEvent,Array.toList_push,List.map_append,List.map_singleton,eq,
      List.append_assoc,phaseEvent,x]
  · exact ⟨rs,len,eq⟩

theorem phase_prefix_reads (f : Front) (a : Answers) (j : Nat) (lo : 45 ≤ j) :
    ∃ rs : List E, phasePrefix f a j = phasePast f a j ++ rs.map Ev.read := by
  obtain ⟨rs,_,eq⟩ := phase_read_count f a j lo
  exact ⟨rs,eq⟩

theorem phase_prefix_reads_nonempty (f : Front) (a : Answers) (j : Nat) (lo : 45 ≤ j)
    (size : 16 ≤ eventSize f j ∨ eventSize f j % 16 = 8) :
    ∃ rs : List E, rs ≠ [] ∧ phasePrefix f a j = phasePast f a j ++ rs.map Ev.read := by
  obtain ⟨rs,len,eq⟩ := phase_read_count f a j lo
  refine ⟨rs,?_,eq⟩
  intro empty
  rw [empty,List.length_nil] at len
  simp only [beq_iff_eq] at len
  split at len <;> omega

theorem phase_prefix_empty (f : Front) (a : Answers) (j : Nat) (lo : 45 ≤ j)
    (size : eventSize f j = 0) : phasePrefix f a j = phasePast f a j := by
  obtain ⟨rs,len,eq⟩ := phase_read_count f a j lo
  have empty : rs = [] := List.eq_nil_of_length_eq_zero (by simpa [size] using len)
  simpa only [empty,List.map_nil,List.append_nil] using eq

theorem View.phase_raw (v : View j f a g b) (lf : ReplayLayout f) (lg : ReplayLayout g)
    (hi : j < 219) (n : Nat) (hn : n ≤ j+1) :
    f.raw.extract 0 (8 * replayOffset n) = g.raw.extract 0 (8 * replayOffset n) := by
  induction n with
  | zero =>
    trans ByteArray.empty
    · simp [Merkle.replayOffset]
    · symm; simp [Merkle.replayOffset]
  | succ n ih =>
    have prev := ih (by omega)
    rw [replayOffset_succ, Nat.mul_add]
    by_cases hn0 : n = 0
    · have hz : replayWords n = 0 := by subst n; decide +kernel
      simpa only [hz,Nat.mul_zero,Nat.add_zero] using prev
    have msg := v.bytes_eq (j := n) (by omega)
    rw [lf.slices n (by omega) (by omega),lg.slices n (by omega) (by omega)] at msg
    rw [ByteArray.extract_eq_extract_append_extract (a := f.raw) (8 * replayOffset n)
          (Nat.zero_le _) (Nat.le_add_right _ _),
        ByteArray.extract_eq_extract_append_extract (a := g.raw) (8 * replayOffset n)
          (Nat.zero_le _) (Nat.le_add_right _ _),prev,msg]

theorem phase_span (lf : ReplayLayout f) (lo : 45 ≤ j) (hi : j < 219) :
    (List.range' 45 (j+1-45)).foldl (fun off k => off + eventSize f k) 976 ≤
      8 * replayOffset (j+1) := by
  have eq : eventSize f = eventBytes f := by
    funext k
    simp only [eventSize,eventBytes,beq_iff_eq]
  have off : replayOffset 45 = 110 := by
    rw [← Merkle.prefixWords_eq]
    decide +kernel
  have width : replayWords 45 = 13 := by decide +kernel
  rw [eq,show j+1-45 = (j-45)+1 by omega,List.range'_succ,List.foldl_cons]
  have span := event_span lf (j-45) 46 (976 + eventBytes f 45) (by decide) (by omega)
  rw [show 46+(j-45) = j+1 by omega] at span
  apply span
  have h := event_bytes_bound lf 45 (by decide) (by decide)
  rw [width] at h
  rw [show 46 = 45 + 1 by rfl,replayOffset_succ,off,width,eventBytes,ite_eq_left rfl]
  omega

private theorem phase_loop_good (a : Answers)
    (raw : f.raw.data.toList.take N = g.raw.data.toList.take N)
    (ks : List Nat) (st : ReadStream) (cap : Nat)
    (ok : EventGood f g st) (pos : st.2 ≤ cap)
    (fit : ks.foldl (fun off k => off + eventSize f k) cap ≤ N) :
    EventGood f g (ks.foldl (eventStep f a) st) := by
  induction ks generalizing st cap with
  | nil => exact ok
  | cons k ks ih =>
    rw [List.foldl_cons] at fit ⊢
    have le := (event_limit_mono f ks (cap + eventSize f k)).trans fit
    obtain ⟨good,step⟩ := event_step_good (a := a) raw st k ok (by omega)
    exact ih _ (cap + eventSize f k) good (by omega) fit

private def phaseValue : Val → Ev
  | .e x => .read x
  | .c x => .sample x
  | _ => .grind 0

private theorem phase_map_good {st : ReadStream} (ok : EventGood f g st) :
    st.1.toList.map (phaseEvent f.raw) = st.1.toList.map (phaseEvent g.raw) := by
  have val (r : ByteArray) : phaseValue ∘ NV.val r = phaseEvent r := by
    funext e
    cases e <;> rfl
  have eq := congrArg (List.map phaseValue) ok
  simpa only [List.map_map,val] using eq

private theorem phase_prior (v : View j f a g b) (ks : List Nat)
    (early : ∀ i ∈ ks, i < j) (st : ReadStream) :
    ks.foldl (eventStep f a) st = ks.foldl (eventStep g b) st := by
  induction ks generalizing st with
  | nil => rfl
  | cons i ks ih =>
    have lt := early i List.mem_cons_self
    have size : eventSize f i = eventSize g i := by
      rw [eventSize,eventSize,v.bytes_eq lt.le]
    have step : eventStep f a st i = eventStep g b st i := by
      simp only [eventStep,size,(past_eq v.prior lt).2]
    rw [List.foldl_cons,List.foldl_cons,step]
    exact ih (fun k hk => early k (List.mem_cons_of_mem _ hk)) _

theorem AtRound.phase_prefix {u : Assignment keys} {R t : Log} {q : ByteArray}
    {d e : UpperTrace} (h : AtRound u j R t q d) (k : AtRound u j R t q e)
    (lo : 45 ≤ j) (hi : j < 219) :
    phasePrefix d.f d.a j = phasePrefix e.f e.a j := by
  have v := h.view k
  have raw : d.f.raw.data.toList.take (8 * replayOffset (j+1)) =
      e.f.raw.data.toList.take (8 * replayOffset (j+1)) := by
    have eq := congrArg (fun w : ByteArray => w.data.toList)
      (v.phase_raw h.layout k.layout hi (j+1) le_rfl)
    simpa only [ByteArray.data_extract,Array.toList_extract,List.extract,Nat.sub_zero,
      List.drop_zero] using eq
  have good := phase_map_good (phase_loop_good d.a raw _ (#[],976) 976
    (by simp [EventGood]) le_rfl (phase_span h.layout lo hi))
  have earlier := phase_prior v (List.range' 45 (j-45))
    (by intro i hi; rw [List.mem_range'_1] at hi; omega) (#[],976)
  have size : eventSize d.f j = eventSize e.f j := by
    rw [eventSize,eventSize,v.bytes_eq le_rfl]
  unfold phasePrefix
  simp only [show j+1-45 = (j-45)+1 by omega,List.range'_1_concat,List.foldl_append,
    List.foldl_cons,List.foldl_nil,show 45+(j-45) = j by omega,earlier] at good ⊢
  simp only [eventStep,Array.toList_push,List.map_append,List.map_singleton,drop_draw,
    size,phaseEvent] at good ⊢
  exact List.append_cancel_right good

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open ProbePath Lvm6.Balanced.Basis
open Deferred (density)
open scoped NNReal

open Lvm.FS Lvm.Replay Lvm.E2V
open Lvm6.VBMulti Lvm6.Ride Lvm6.PhB Lvm6.Ty Lvm6.Subfield32.Fast
open Lvm6.KBB Lvm6.KBB.Four Lvm6.KBB.Four.Fast
open Lvm6.SPB Lvm.Typed Lvm6.ProgB Lvm6.FrobK
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.EndToEnd.Front

variable {α : Type} {P : VerifierProgram α} {pre : List Ev → Prop}
    {post : α → List Ev → Prop} (S : Spec P pre post Lvm6.εI 0 0)

private theorem phase_read_head {h tail : List Ev} {x : E}
    (valid : P.after (h ++ (Ev.read x :: tail)) ≠ none) :
    ∃ k, P.after h = some (.read k) := by
  rw [VerifierProgram.after_append] at valid
  cases he : P.after h with
  | none =>
    rw [he] at valid
    exact (valid rfl).elim
  | some q =>
    rw [he,Option.bind_some] at valid
    cases q <;> first | exact ⟨_,rfl⟩ | exact (valid rfl).elim

/-- After the first read, carry doom itself through the remaining reads.
The final read is a move with zero grinding bits. -/
private theorem phase_reads_aux (h : List Ev) (rs : List E) (ne : rs ≠ [])
    (hr : P.Reach [] h) (valid : P.after (h ++ rs.map Ev.read) ≠ none)
    (start : S.D [] h ∨ S.V [] h ≠ 1) :
    P.Reach [] (h ++ rs.map Ev.read) ∧ S.V [] (h ++ rs.map Ev.read) ≤ Lvm6.εI := by
  induction rs generalizing h with
  | nil => exact (ne rfl).elim
  | cons x xs ih =>
    rw [List.map_cons] at valid ⊢
    obtain ⟨k,hk⟩ := phase_read_head valid
    have doomed : S.D [] h := by
      rcases start with hd | hv
      · exact hd
      · by_contra hn
        exact hv (le_antisymm (S.le_one [] h) (S.moveEnd hr hk trivial hn))
    have reach : P.Reach [] (h ++ [Ev.read x]) := .read x hr hk
    have nextD := S.read x hr hk doomed
    cases xs with
    | nil =>
      have bound := S.bound reach (by simp) (by simp [EndsMove]) nextD
      exact ⟨reach,by simpa [grindBits] using bound⟩
    | cons y ys =>
      have step := ih (h ++ [Ev.read x]) (by simp) reach
        (by simpa only [List.append_assoc,List.singleton_append] using valid) (.inl nextD)
      simpa only [List.append_assoc,List.singleton_append] using step

theorem phase_reads (h : List Ev) (rs : List E) (ne : rs ≠ [])
    (hr : P.Reach [] h) (valid : P.after (h ++ rs.map Ev.read) ≠ none)
    (low : S.V [] h ≠ 1) :
    P.Reach [] (h ++ rs.map Ev.read) ∧ S.V [] (h ++ rs.map Ev.read) ≤ Lvm6.εI :=
  phase_reads_aux S h rs ne hr valid (.inr low)

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open ProbePath Lvm6.Balanced.Basis
open Deferred (density)
open scoped NNReal

open Lvm.FS Lvm.Replay Lvm.E2V
open Lvm6.VBMulti Lvm6.Ride Lvm6.PhB Lvm6.Ty Lvm6.Subfield32.Fast
open Lvm6.KBB Lvm6.KBB.Four Lvm6.KBB.Four.Fast
open Lvm6.SPB Lvm.Typed Lvm6.ProgB Lvm6.FrobK
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.EndToEnd.Front

private theorem phase_segment_cons (a : Answers) (j n : Nat) :
    phaseSamples (chalOf ∘ segment a j (n+1)) =
      .sample (chalOf (ans a j)) :: phaseSamples (chalOf ∘ segment a (j+1) n) := by
  have tail : (fun i : Fin n => (chalOf ∘ segment a j (n+1)) i.succ) =
      chalOf ∘ segment a (j+1) n := by
    funext i
    change chalOf (ans a (j+(i.val+1))) = chalOf (ans a (j+1+i.val))
    rw [show j+(i.val+1) = j+1+i.val by omega]
  rw [phaseSamples,List.ofFn_succ,tail,List.map_cons] <;> rfl

private theorem phase_empty_suffix {f : Front} (a : Answers) (j n : Nat)
    (lo : 45 ≤ j) (empty : ∀ i < n, eventSize f (j+i) = 0) :
    phasePast f a (j+n) = phasePast f a j ++ phaseSamples (chalOf ∘ segment a j n) := by
  induction n generalizing j with
  | zero => simp [phaseSamples]
  | succ n ih =>
    have next : ∀ i < n, eventSize f (j+1+i) = 0 := by
      intro i hi
      rw [Nat.add_assoc]
      exact empty _ (by omega)
    rw [show j+n.succ = j+1+n by omega,ih (j+1) (by omega) next,
      phase_past_succ f a j lo,phase_prefix_empty f a j lo (empty 0 (by omega)),
      phase_segment_cons,List.append_assoc,List.singleton_append]

/-- Every sample after the first in a phase group comes from an empty
request payload, so no additional read is interleaved with these samples. -/
theorem phase_block {f : Front} (a : Answers) {j : Nat}
    (layout : Merkle.ReplayLayout f) (slot : j ∈ phaseSlots) :
    phasePast f a (j+phaseWidth j) =
      phasePrefix f a j ++ phaseSamples (chalOf ∘ segment a j (phaseWidth j)) := by
  obtain ⟨lo,bound,pos,_,zero⟩ := phase_layout j slot
  cases hw : phaseWidth j with
  | zero => omega
  | succ n =>
    have empty : ∀ i < n, eventSize f (j+1+i) = 0 := by
      intro i hi
      rw [Nat.add_assoc]
      have h := event_bytes_bound layout (j+(1+i)) (by omega) (by omega)
      rw [zero (1+i) (by omega) (by omega),Nat.mul_zero] at h
      rw [eventSize,show (f.msgs[j+(1+i)]?.getD .empty).size = 0 by omega,Nat.zero_sub]
    rw [show j+n.succ = j+1+n by omega,phase_empty_suffix a (j+1) n (by omega) empty,
      phase_past_succ f a j lo,phase_segment_cons,List.append_assoc,List.singleton_append]

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open ProbePath Lvm6.Balanced.Basis
open Deferred (density)
open scoped NNReal

open Lvm.FS Lvm.Replay Lvm.E2V
open Lvm6.VBMulti Lvm6.Ride Lvm6.PhB Lvm6.Ty Lvm6.Subfield32.Fast
open Lvm6.KBB Lvm6.KBB.Four Lvm6.KBB.Four.Fast
open Lvm6.SPB Lvm.Typed Lvm6.ProgB Lvm6.FrobK
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.EndToEnd.Front
open scoped ENNReal
theorem phase_predecessor {j : Nat} (stop : j = 219 ∨ j ∈ phaseSlots) (ne : j ≠ 45) :
    ∃ k ∈ phaseSlots, k + phaseWidth k = j := by
  refine ⟨if j = 58+8 then 58 else if j = 119+3 then 119 else j-1, ?_⟩
  simp only [phaseSlots,List.mem_append,List.mem_range'_1,phaseWidth] at stop ⊢
  split_ifs <;> omega

theorem phase_has_reads {j : Nat} {f : Front} (lay : Merkle.ReplayLayout f)
    (size : 6616 ≤ f.raw.size) (slot : j ∈ phaseSlots) :
    16 ≤ eventSize f j ∨ eventSize f j % 16 = 8 := by
  have chk : ∀ i ∈ phaseSlots, let n := Merkle.replayLength i - 32 - (if i = 45 then 96 else 0)
                              16 ≤ n ∨ n % 16 = 8 := by
    simp only [Merkle.replayLength, layoutAt_eq]
    decide +kernel
  obtain ⟨⟨lo,hi⟩,_⟩ := mem_phaseSlots.mp slot
  rw [phase_event_size lay size j lo hi]
  exact chk j slot

variable {α : Type} {P : VerifierProgram α}

theorem phase_defined {h t : List Ev} (he : P.after (h ++ t) ≠ none) :
    P.after h ≠ none := by
  intro hn
  apply he
  rw [VerifierProgram.after_append,hn,Option.bind_none]

theorem samples_reachable (h : List Ev) (xs : List E) (hr : P.Reach [] h)
    (valid : P.after (h ++ xs.map Ev.sample) ≠ none) :
    P.Reach [] (h ++ xs.map Ev.sample) := by
  induction xs generalizing h with
  | nil => simpa
  | cons x xs ih =>
    rw [List.map_cons,← List.singleton_append,← List.append_assoc] at valid ⊢
    apply ih _ _ valid
    have head := phase_defined valid
    rw [VerifierProgram.after_append] at head
    cases he : P.after h with
    | none => simp [he] at head
    | some q =>
      cases q <;> first | exact .sample x hr he | simp [he,VerifierProgram.after] at head

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open ProbePath Lvm6.Balanced.Basis
open Deferred (density)
open scoped NNReal

open Lvm.FS Lvm.Replay Lvm.E2V
open Lvm6.VBMulti Lvm6.Ride Lvm6.PhB Lvm6.Ty Lvm6.Subfield32.Fast
open Lvm6.KBB Lvm6.KBB.Four Lvm6.KBB.Four.Fast
open Lvm6.SPB Lvm.Typed Lvm6.ProgB Lvm6.FrobK
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.EndToEnd.Front
open scoped ENNReal

variable {α : Type} {P : VerifierProgram α} {pre : List Ev → Prop}
    {post : α → List Ev → Prop} (S : Spec P pre post Lvm6.εI 0 0)
    {f : Front} {a : Answers}

theorem phase_safe (lay : Merkle.ReplayLayout f) (size : 6616 ≤ f.raw.size)
    (start : S.V [] [] = 0)
    (clear : ∀ j ∈ phaseSlots, segment a j (phaseWidth j) ∉
      phaseWindow S (phasePrefix f a j) (phaseWidth j))
    (j : Nat) (stop : j = 219 ∨ j ∈ phaseSlots)
    (valid : P.after (phasePast f a j) ≠ none) :
    P.Reach [] (phasePast f a j) ∧ S.V [] (phasePast f a j) ≠ 1 := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases first : j = 45
    · subst j
      have empty : phasePast f a 45 = [] := rfl
      rw [empty,start]
      exact ⟨.nil,zero_ne_one⟩
    obtain ⟨k,slot,rfl⟩ := phase_predecessor stop first
    obtain ⟨lo,_,pos,_⟩ := phase_layout k slot
    rw [phase_block a lay slot] at valid ⊢
    obtain ⟨rs,ne,eq⟩ := phase_prefix_reads_nonempty f a k lo (phase_has_reads lay size slot)
    have defined := phase_defined valid
    rw [eq] at defined
    obtain ⟨prior,low⟩ := ih k (by omega) (.inr slot) (phase_defined defined)
    have step := phase_reads S _ rs ne prior defined low
    rw [← eq] at step
    exact ⟨samples_reachable _ _ step.1 valid,
      phase_window_clear S _ _ step.1 step.2 valid (clear k slot)⟩

theorem phase_finish (lay : Merkle.ReplayLayout f) (size : 6616 ≤ f.raw.size)
    (start : S.V [] [] = 0)
    (clear : ∀ j ∈ phaseSlots, segment a j (phaseWidth j) ∉
      phaseWindow S (phasePrefix f a j) (phaseWidth j))
    {out : α} (rep : replayP P ((Wire.events f a).map (NV.val f.raw)) = some (out,[])) :
    S.V [] ((Wire.events f a).map (phaseEvent f.raw)) ≠ 1 := by
  obtain ⟨_,he⟩ := reach_simple P f.raw out _ (wire_simple f a) [] _ .nil
    (by rw [VerifierProgram.after]) rep
  rw [List.nil_append,events_fold] at he
  rw [events_fold]
  have valid : P.after (phasePast f a 219) ≠ none := by
    exact ne_of_eq_of_ne he (by simp)
  exact (phase_safe S lay size start clear 219 (.inl rfl) valid).2

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open ProbePath Lvm6.Balanced.Basis
open Deferred (density)
open scoped NNReal

open Lvm.FS Lvm.Replay Lvm.E2V
open Lvm6.VBMulti Lvm6.Ride Lvm6.PhB Lvm6.Ty Lvm6.Subfield32.Fast
open Lvm6.KBB Lvm6.KBB.Four Lvm6.KBB.Four.Fast
open Lvm6.SPB Lvm.Typed Lvm6.ProgB Lvm6.FrobK
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.EndToEnd.Front
open scoped ENNReal
variable {u : Assignment keys} {d e : UpperTrace} {R t : Log} {q : ByteArray} {j : Nat}

def phaseTest (u : Assignment keys) (j : Nat) (d : UpperTrace) (hg : guard6 = true) :=
  phaseWindow (gridSpec hg (hdrView P17B (hdrBytesB d.f.raw)) (Wire.msg d.f 2 0).toE2
    (gridStack (firstChoice u (committed 0 u d.L d.f) (incomingFirst d.f d.a))))
    (phasePrefix d.f d.a j) (phaseWidth j)

theorem AtRound.phase_test (h : AtRound u j R t q d) (k : AtRound u j R t q e)
    (slot : j ∈ phaseSlots) (hg : guard6 = true) :
    phaseTest u j d hg = phaseTest u j e hg := by
  obtain ⟨⟨lo,hi⟩,_⟩ := mem_phaseSlots.mp slot
  have v := h.view k
  have hdr : hdrBytesB d.f.raw = hdrBytesB e.f.raw := by
    unfold hdrBytesB
    apply congrArg Lvm.Replay.bl
    have eq := v.phase_raw h.layout k.layout hi 2 (by omega)
    rw [show 8 * Merkle.replayOffset 2 = Lvm6.V.hdrLen (toVB P17B) by decide +kernel] at eq
    exact eq
  have msg : Wire.msg d.f 2 0 = Wire.msg e.f 2 0 := by
    rw [Wire.msg,Wire.msg,v.bytes_eq (by omega : 2 ≤ j)]
  unfold phaseTest
  rw [h.phase_stack k lo,h.phase_prefix k lo hi,hdr,msg]

def phaseAttempt (u : Assignment keys) (j : Nat) (R t : Log) (q : ByteArray) :
    Finset (Draw (phaseWidth j)) :=
  if h : ∃ d, AtRound u j R t q d then
    phaseTest u j h.choose (front_checks h.choose_spec.front).1.1 else ∅

theorem phase_attempt_rate (u : Assignment keys) (j : Nat) (R t : Log) (q : ByteArray) :
    density (phaseAttempt u j R t q) ≤ Deferred.rate := by
  unfold phaseAttempt
  split
  · exact phase_window_rate _ _ _
  · simp [density]

theorem AtRound.phase_attempt (h : AtRound u j R t q d) (slot : j ∈ phaseSlots) :
    phaseAttempt u j R t q = phaseTest u j d (front_checks h.front).1.1 := by
  have ex : ∃ e, AtRound u j R t q e := ⟨d,h⟩
  rw [phaseAttempt,dite_eq_left ex]
  exact ex.choose_spec.phase_test h slot _

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open ProbePath Lvm6.Balanced.Basis
open Deferred (density)
open scoped NNReal
open Lvm.FS RecursionFast.PaperTheorem

open OpeningDraw (start grind)
open Table (rest)

def phasePlan (u : Assignment keys) (other : Plan) : Plan := fun R q =>
  let t := history R q
  if t.length ∈ phaseSlots then
    ⟨phaseWidth t.length,phaseAttempt u t.length R t q⟩ else other R q

theorem phase_plan_rate (u : Assignment keys) (other : Plan) (R : Log) (q : ByteArray)
    (bound : (history R q).length ∉ phaseSlots →
      density (other R q).accept ≤ allowance u + 1 / 2^139) :
    density (phasePlan u other R q).accept ≤ allowance u + 1 / 2^139 := by
  unfold phasePlan
  dsimp only
  by_cases slot : (history R q).length ∈ phaseSlots
  · rw [ite_eq_left slot]
    exact (phase_attempt_rate _ _ _ _ _).trans (rate_allowance u)
  · rw [ite_eq_right slot]
    exact bound slot

variable {L : Log} {vk c : Digest} {p : Proof} {f : Front} {a : Answers}
  {b : Wire.Base} {x y : Wire.Opened} {j : Nat}

theorem phase_logged (u : Assignment keys) (other : Plan)
    (clean : ¬ Merkle.Bad L) (ok : (Wire.verify Wire.decision vk c p).runLog L = some true)
    (hd : Wire.decode vk c p = some f) (rep : Merkle.replay L f 358 0 .empty #[] = some a)
    (front : Wire.front f a = some b) (hx : Openings L f a 0 x) (hy : Openings L f a 1 y)
    (miss : ¬ Hit (dispatch vk (frontPlan (complete L u) (phasePlan (complete L u) other))) 0 (rest keys L))
    (slot : j ∈ phaseSlots) :
    segment a j (phaseWidth j) ∉ phaseTest (complete L u) j ⟨L,f,a,x,y,b⟩ (front_checks front).1.1 := by
  obtain ⟨lo,hi⟩ := (mem_phaseSlots.mp slot).1
  obtain ⟨R,t,q,h,hist,avoid,_⟩ := other_logged (j := j) u _ clean ok hd rep front hx hy
    miss (by omega) (by omega)
  have len : t.length = j := h.prior ▸ past_length f a j
  have dispatch : frontPlan (complete L u) (phasePlan (complete L u) other) R q =
      ⟨phaseWidth j,phaseTest (complete L u) j ⟨L,f,a,x,y,b⟩ (front_checks front).1.1⟩ := by
    unfold frontPlan phasePlan
    rw [hist]
    dsimp only
    rw [len,ite_eq_right (Nat.ne_of_lt hi),ite_eq_left slot,h.phase_attempt slot]
  rw [dispatch] at avoid
  intro hit
  apply avoid
  have full : ¬ FullBad L := fun e => clean (.inl e)
  refine ⟨sublog_clean full List.filter_sublist,segment a j (phaseWidth j),hit,?_⟩
  rw [← h.key]
  have seed := (Merkle.layout_bounds hd (Merkle.decoded_layout hd)).1
  have records := verified_trace ok hd rep
  exact (phase_recorded (fun i hi => rest_entry seed (records i hi))
    (Merkle.decoded_layout hd) slot).1

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open Lvm6.Balanced.Basis
open Wire (Opened)
open DenseFolds (LiveState)
variable {l : Fin 3} {u : Assignment keys} {L R : Log}
  {f g : Front} {a b : Answers} {n : Nat} {b₁ b₂ : Wire.Base}


/-- The state whose clean execution is required by CleanRun on one chart. -/
def layerStart (l : Fin 3) (u : Assignment keys) (L : Log) (f : Front)
    (S : Finset (Position l)) (cs : List Wire.Check) (W : Weight l) (σ : E2) :
    LiveState (area (point l u) S).card (rounds l) :=
  ⟨rowWord (point l u) S L f,W,σ,Reject l u L f cs W σ,cs⟩

/-- Committed words determine both the local word and the candidate list
in the rejection predicate. No equality of the full logs is required. -/
theorem layerStart_eq (same : committed l u L f = committed l u R g)
    (S : Finset (Position l)) (cs : List Wire.Check) (W : Weight l) (σ : E2) :
    layerStart l u L f S cs W σ = layerStart l u R g S cs W σ := by
  have hw : rowWord (point l u) S L f = rowWord (point l u) S R g :=
    congrArg (fun w : Words l u => w S) same
  have hwords : DensePruning.fromRows u l L (DensePruning.commitment f l) =
      DensePruning.fromRows u l R (DensePruning.commitment g l) := by
    funext T
    rw [dense_word,dense_word]
    exact congrArg (fun w : Words l u => w T) same
  unfold layerStart Reject Eligible
  rw [hw,hwords]

def middleInitial (u : Assignment keys) (L : Log) (f : Front) (a : Answers)
    (x : Opened) (S : Finset (Position 1)) : LiveState (area (point 1 u) S).card 4 :=
  layerStart 1 u L f S (incomingMiddle f a)
    (middleWeight (wiredOrigin historyInit) f a x) (middleClaim (wiredOrigin historyInit) f a x)

def topInitial (u : Assignment keys) (L : Log) (f : Front) (a : Answers)
    (x y : Opened) (b : Wire.Base) (S : Finset (Position 2)) :
    LiveState (area (point 2 u) S).card 4 :=
  layerStart 2 u L f S (incomingTop f a)
    (finalWeight historyInit f a x y) (Wire.finalState f a x y b).1.toE2

def baseInitial (u : Assignment keys) (L : Log) (f : Front) (a : Answers)
    (S : Finset (Position 0)) : LiveState (area (point 0 u) S).card 6 :=
  let init := historyInit (past f a 220)
  layerStart 0 u L f S (incomingFirst f a) init.1 init.2.toE2

theorem AtRound.base_eq {u : Assignment keys} {d e : UpperTrace} {R t : Log} {q : ByteArray}
    (h : AtRound u n R t q d) (k : AtRound u n R t q e) (early : 220 ≤ n)
    (S : Finset (Position 0)) :
    baseInitial u d.L d.f d.a S = baseInitial u e.L e.f e.a S := by
  have v := h.view k
  unfold baseInitial incomingFirst
  rw [(v.earlier early).prior,v.sample_list 3 6 45 6 (by omega) (by omega)]
  exact layerStart_eq (h.committed_eq k (by change 2 < n; omega)) _ _ _ _

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open Lvm6.Balanced.Basis
open Wire (Opened)
open DenseFolds (LiveState)
variable {l : Fin 3} {u : Assignment keys} {L R : Log}
  {f g : Front} {a b : Answers} {n : Nat} {b₁ b₂ : Wire.Base}

theorem View.middle_initial (h : View n f a g b) (bound : 288 ≤ n)
    (same : committed 1 u L f = committed 1 u R g) (x : Opened) (S : Finset (Position 1)) :
    middleInitial u L f a x S = middleInitial u R g b x S := by
  have checks : incomingMiddle f a = incomingMiddle g b :=
    h.sample_list 252 4 282 6 (by omega) (by omega)
  unfold middleInitial
  rw [checks,h.middle_weight_at bound,h.middle_claim_at bound]
  exact layerStart_eq same S _ _ _

theorem View.top_initial (h : View n f a g b) (bound : 339 ≤ n)
    (same : committed 2 u L f = committed 2 u R g)
    (lf : Merkle.ReplayLayout f) (lg : Merkle.ReplayLayout g)
    (hf : Wire.front f a = some b₁) (hg : Wire.front g b = some b₂)
    (x y : Opened) (S : Finset (Position 2)) :
    topInitial u L f a x y b₁ S = topInitial u R g b x y b₂ S := by
  have checks : incomingTop f a = incomingTop g b :=
    h.sample_list 305 4 335 6 (by omega) (by omega)
  unfold topInitial
  rw [checks,h.final_weight_at bound,h.upper_claim bound lf lg hf hg]
  exact layerStart_eq same S _ _ _

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete rest)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
noncomputable section

open ProbePath Lvm6.Balanced.Basis
open Lvm.FS Lvm.Replay Lvm.E2V
open Lvm6.VBMulti Lvm6.Ride Lvm6.PhB Lvm6.Ty Lvm6.Subfield32.Fast
open Lvm6.KBB Lvm6.KBB.Four Lvm6.KBB.Four.Fast
open Lvm6.SPB Lvm.Typed Lvm6.ProgB Lvm6.FrobK
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.EndToEnd.Front

/-- The selected base stack is fixed before the first phase draw. If the
phase and final batch tests miss every watched request, its replayed claims
give a public child witness for the original statement. -/
theorem dense_front_public {L : Log} {vk c : Digest} {p : Proof} {f : Front} {a : Answers}
    {b : Wire.Base} {x y : Wire.Opened} (u : Assignment keys) (other : Plan)
    (clean : ¬ Merkle.Bad L) (ok : (Wire.verify Wire.decision vk c p).runLog L = some true)
    (hd : Wire.decode vk c p = some f) (rep : Merkle.replay L f 358 0 .empty #[] = some a)
    (front : Wire.front f a = some b) (hx : Openings L f a 0 x) (hy : Openings L f a 1 y)
    (miss : ¬ Hit (dispatch vk (frontPlan (complete L u) (phasePlan (complete L u) other))) 0 (rest keys L)) :
    let T := firstChoice (complete L u) (committed 0 (complete L u) L f) (incomingFirst f a)
    ¬ initialReject (complete L u) L f a T → PublicLanes vk c p (T ∘ lanes 0) := by
  intro T accepted
  obtain ⟨message,holds⟩ := front_grid u (phasePlan (complete L u) other) clean ok hd rep
    front hx hy miss accepted
  obtain ⟨out,replay,valid⟩ := grid_phase_replay front holds
  have eligible : eligibleStack base6.Ti (hdrView P17B (hdrBytesB f.raw))
      (Wire.msg f 2 0).toE2 (gridStack T) := by
    by_contra bad
    obtain ⟨_,zero,one⟩ := grid_escape (front_checks front).1.1 (gridStack T) replay valid bad
    let S := gridSpec (front_checks front).1.1 (hdrView P17B (hdrBytesB f.raw))
      (Wire.msg f 2 0).toE2 (gridStack T)
    refine phase_finish S (Merkle.decoded_layout hd) (by rw [decoded_raw_size hd]; decide)
      zero ?_ replay one
    exact fun j slot => phase_logged u other clean ok hd rep front hx hy miss slot
  obtain ⟨size,child,root,_⟩ := grid_header hd
  exact ⟨gridStack T,_,size,child,root,grid_node_decoded hd front eligible,message⟩


/-- Every eligible base tuple gives the same public lanes. The ambiguity
test is evaluated on the fixed commitment before the probe responses. -/
theorem dense_base_output {L : Log} {vk c : Digest} {p : Proof} {f : Front} {a : Answers}
    {b : Wire.Base} {x y : Wire.Opened} (u : Assignment keys) (other : Plan)
    (clean : ¬ Merkle.Bad L) (ok : (Wire.verify Wire.decision vk c p).runLog L = some true)
    (hd : Wire.decode vk c p = some f) (rep : Merkle.replay L f 358 0 .empty #[] = some a)
    (front : Wire.front f a = some b) (hx : Openings L f a 0 x) (hy : Openings L f a 1 y)
    (good : DensePruning.Good (complete L u))
    (avoid : ¬ Hit (DensePruning.attempt DensePruning.source (complete L u)) 0 (rest keys L))
    (miss : ¬ Hit (dispatch vk (frontPlan (complete L u) (phasePlan (complete L u) other))) 0 (rest keys L)) :
    ∀ T, ¬ initialReject (complete L u) L f a T → PublicLanes vk c p (T ∘ lanes 0) := by
  intro T accept
  have layout := Merkle.decoded_layout hd
  obtain ⟨tag,cap⟩ := Merkle.layout_bounds hd layout
  have trace : DensePruning.Trace L f a := fun j hj => (verified_trace ok hd rep j hj).1
  have el := of_not_not accept
  dsimp only [initialReject,Reject,Eligible] at el
  rw [dense_committed,dense_candidates] at el
  have uniq : ∀ X Y : Tup E2 (rounds 0),
      X ∈ candidates 0 (complete L u) (committed 0 (complete L u) L f) →
      Y ∈ candidates 0 (complete L u) (committed 0 (complete L u) L f) →
      passes (incomingFirst f a) X → passes (incomingFirst f a) Y → X = Y := by
    intro X Y
    have hu := DensePruning.unique_on_trace (f := f) (a := a) clean tag cap layout.slices trace
      (complete L u) good 0 avoid (P := X) (Q := Y)
    rw [show DensePruning.frame f = f by rfl,dense_committed,dense_candidates] at hu
    generalize candidates 0 (complete L u) (committed 0 (complete L u) L f) = C at hu ⊢
    intro hx hy px py
    exact hu hx hy (dense_pass (l := 0) (f := f) (a := a) X px)
      (dense_pass (l := 0) (f := f) (a := a) Y py)
  have eq : firstChoice (complete L u) (committed 0 (complete L u) L f) (incomingFirst f a) = T := by
    unfold firstChoice
    generalize candidates 0 (complete L u) (committed 0 (complete L u) L f) = C at el uniq ⊢
    exact pickTuple_eq C (incomingFirst f a) T uniq el.1 el.2.1
  have out := dense_front_public u other clean ok hd rep front hx hy miss
  dsimp only at out
  rw [eq] at out
  exact out accept

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section
open ProbePath
open scoped NNReal
set_option exponentiation.threshold 2048
namespace DenseFolds
open Lvm.FS
open scoped NNReal
open OpeningDraw (grind)
open Deferred (density)
open ProbePath
open Table (rest)
open RecursionFast.PaperTheorem
/-- Gather the bad draws for each admissible mask, allowing the chart
used to define the bad draws to depend on its membership proof. -/
def gather (l : Fin 3) (u : Assignment keys) {w : Nat}
    (bad : (S : Finset (Position l)) → S ∈ masks (point l u) → Finset (Draw w)) :
    Finset (Draw w) :=
  (masks (point l u)).biUnion fun S => if hs : S ∈ masks (point l u) then bad S hs else ∅

variable {l : Fin 3} {u : Assignment keys} {w : Nat}
  {bad bad' : (S : Finset (Position l)) → S ∈ masks (point l u) → Finset (Draw w)}

theorem gather_rate (good : ¬ crowded u) (j : Nat)
    (h : ∀ S hs, density (bad S hs) ≤ localRate j) :
    density (gather l u bad) ≤ factor u * localRate j := by
  unfold gather
  refine mask_union u good l _ j ?_
  intro S hs
  rw [dite_eq_left hs]
  exact h S hs

theorem gather_clear {d : Draw w} (clear : d ∉ gather l u bad)
    (S : Finset (Position l)) (hs : S ∈ masks (point l u)) : d ∉ bad S hs := by
  intro hit
  apply clear
  unfold gather
  refine mem_biUnion.mpr ⟨S,hs,?_⟩
  rw [dite_eq_left hs]
  exact hit

theorem gather_congr (h : ∀ S hs, bad S hs = bad' S hs) :
    gather l u bad = gather l u bad' := by
  exact congrArg (gather l u) (funext fun S => funext (h S))

theorem gather_ok {a : Answers} {j : Nat} (clear : Clear a j (gather l u bad))
    (S : Finset (Position l)) (hs : S ∈ masks (point l u)) : Clear a j (bad S hs) :=
  ⟨clear.1,gather_clear clear.2 S hs⟩

def slots : List Nat := [3, 252, 305, 220, 228, 235, 241, 246, 250, 288, 294, 299, 303, 339, 345, 350, 354]

def width : Nat → Nat
  | 3 => 42
  | 252 => 30
  | 305 => 30
  | 220 => 8
  | 228 => 7
  | 235 => 6
  | 241 => 5
  | 246 => 4
  | 250 => 2
  | 288 => 6
  | 294 => 5
  | 299 => 4
  | 303 => 2
  | 339 => 6
  | 345 => 5
  | 350 => 4
  | 354 => 2
  | _ => 0

def events (u : Assignment keys) (d : UpperTrace) : (n : Nat) → Finset (Draw (width n))
  | 3 => gather 0 u fun S hs => blockDraw (chart (point 0 u) hs)
      3 base (Samples.degree 0) (cut 0 5) (committed 0 u d.L d.f S)
  | 252 => gather 1 u fun S hs => blockDraw (chart (point 1 u) hs)
      252 middle (Samples.degree 1) (cut 1 3) (committed 1 u d.L d.f S)
  | 305 => gather 2 u fun S hs => blockDraw (chart (point 2 u) hs)
      305 top (Samples.degree 2) (cut 2 3) (committed 2 u d.L d.f S)
  | 220 => gather 0 u fun S hs => window227 (chart (point 0 u) hs)
      (baseInitial u d.L d.f d.a S) d.f d.a
  | 228 => gather 0 u fun S hs => window235 (chart (point 0 u) hs)
      (baseInitial u d.L d.f d.a S) d.f d.a
  | 235 => gather 0 u fun S hs => window242 (chart (point 0 u) hs)
      (baseInitial u d.L d.f d.a S) d.f d.a
  | 241 => gather 0 u fun S hs => window248 (chart (point 0 u) hs)
      (baseInitial u d.L d.f d.a S) d.f d.a
  | 246 => gather 0 u fun S hs => window253 (chart (point 0 u) hs)
      (baseInitial u d.L d.f d.a S) d.f d.a
  | 250 => gather 0 u fun S hs => window257 (chart (point 0 u) hs)
      (baseInitial u d.L d.f d.a S) d.f d.a
  | 288 => gather 1 u fun S hs => window300 (chart (point 1 u) hs)
      (middleInitial u d.L d.f d.a d.x S) d.f d.a
  | 294 => gather 1 u fun S hs => window306 (chart (point 1 u) hs)
      (middleInitial u d.L d.f d.a d.x S) d.f d.a
  | 299 => gather 1 u fun S hs => window311 (chart (point 1 u) hs)
      (middleInitial u d.L d.f d.a d.x S) d.f d.a
  | 303 => gather 1 u fun S hs => window315 (chart (point 1 u) hs)
      (middleInitial u d.L d.f d.a d.x S) d.f d.a
  | 339 => gather 2 u fun S hs => window356 (chart (point 2 u) hs)
      (topInitial u d.L d.f d.a d.x d.y d.b S) d.f d.a
  | 345 => gather 2 u fun S hs => window358 (chart (point 2 u) hs)
      (topInitial u d.L d.f d.a d.x d.y d.b S) d.f d.a
  | 350 => gather 2 u fun S hs => window363 (chart (point 2 u) hs)
      (topInitial u d.L d.f d.a d.x d.y d.b S) d.f d.a
  | 354 => gather 2 u fun S hs => window367 (chart (point 2 u) hs)
      (topInitial u d.L d.f d.a d.x d.y d.b S) d.f d.a
  | _ => ∅

end DenseFolds
end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section
open ProbePath
open scoped NNReal
set_option exponentiation.threshold 2048
namespace DenseFolds
open Lvm.FS
open scoped NNReal
open OpeningDraw (grind)
open Deferred (density)
open ProbePath
open Table (rest)
open RecursionFast.PaperTheorem
variable {u : Assignment keys} {d e : UpperTrace} {n : Nat} {R t : Log} {q : ByteArray}
set_option maxHeartbeats 2400000 in
theorem event_rate (good : DensePruning.Good u) (d : UpperTrace) (slot : n ∈ slots) :
    density (events u d n) ≤ factor u * localRate n := by
  simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at slot
  rcases slot with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [events]
    apply gather_rate good.1 3
    intro S hs
    obtain ⟨big,size⟩ := chart_dimensions good.1 hs
    exact block_rate _ 3 6889 (2^DensePruning.listBits 0) base _ _ _ (by decide +kernel)
      big size valid_paths.1 (guaranteed_lists good hs base (by decide) _ _ (by decide)) base_mass
  · rw [events]
    apply gather_rate good.1 252
    intro S hs
    obtain ⟨big,size⟩ := chart_dimensions good.1 hs
    exact block_rate _ 252 128 (2^DensePruning.listBits 1) middle _ _ _ (by decide +kernel)
      big size valid_paths.2.1 (guaranteed_lists good hs middle (by decide) _ _ (by decide)) middle_mass
  · rw [events]
    apply gather_rate good.1 305
    intro S hs
    obtain ⟨big,size⟩ := chart_dimensions good.1 hs
    exact block_rate _ 305 11 (2^DensePruning.listBits 2) top _ _ _ (by decide +kernel)
      big size valid_paths.2.2 (guaranteed_lists good hs top (by decide) _ _ (by decide)) top_mass
  · rw [events]
    apply gather_rate good.1 220
    intro S hs
    exact rate227 _ _ _ _
  · rw [events]
    apply gather_rate good.1 228
    intro S hs
    exact rate235 _ _ _ _
  · rw [events]
    apply gather_rate good.1 235
    intro S hs
    exact rate242 _ _ _ _
  · rw [events]
    apply gather_rate good.1 241
    intro S hs
    exact rate248 _ _ _ _
  · rw [events]
    apply gather_rate good.1 246
    intro S hs
    exact rate253 _ _ _ _
  · rw [events]
    apply gather_rate good.1 250
    intro S hs
    exact rate257 _ _ _ _
  · rw [events]
    apply gather_rate good.1 288
    intro S hs
    exact rate300 _ _ _ _
  · rw [events]
    apply gather_rate good.1 294
    intro S hs
    exact rate306 _ _ _ _
  · rw [events]
    apply gather_rate good.1 299
    intro S hs
    exact rate311 _ _ _ _
  · rw [events]
    apply gather_rate good.1 303
    intro S hs
    exact rate315 _ _ _ _
  · rw [events]
    apply gather_rate good.1 339
    intro S hs
    exact rate356 _ _ _ _
  · rw [events]
    apply gather_rate good.1 345
    intro S hs
    exact rate358 _ _ _ _
  · rw [events]
    apply gather_rate good.1 350
    intro S hs
    exact rate363 _ _ _ _
  · rw [events]
    apply gather_rate good.1 354
    intro S hs
    exact rate367 _ _ _ _

end DenseFolds
end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section
open ProbePath
open scoped NNReal
set_option exponentiation.threshold 2048
namespace DenseFolds
open Lvm.FS
open scoped NNReal
open OpeningDraw (grind)
open Deferred (density)
open ProbePath
open Table (rest)
open RecursionFast.PaperTheorem
variable {u : Assignment keys} {d e : UpperTrace} {n : Nat} {R t : Log} {q : ByteArray}
/-- A seed can coincide with the request carrying its commitment. The
word is recovered from that request and its strict prefix in this case. -/
def Compatible (u : Assignment keys) (n : Nat) (R t : Log) (q : ByteArray) (d : UpperTrace) :=
  AtRound u n R t q d ∧
  ∀ l, rootStep l = n → beforeSeed l u R q = committed l u d.L d.f

set_option maxHeartbeats 3100000 in
theorem stable (hd : Compatible u n R t q d) (he : Compatible u n R t q e)
    (slot : n ∈ slots) : events u d n = events u e n := by
  have h := hd.1
  have k := he.1
  simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at slot
  rcases slot with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [events,events]
    apply gather_congr
    intro S hs
    rw [h.committed_eq k (l := 0) (by decide)]
  · rw [events,events]
    apply gather_congr
    intro S hs
    rw [← hd.2 1 rfl,← he.2 1 rfl]
  · rw [events,events]
    apply gather_congr
    intro S hs
    rw [← hd.2 2 rfl,← he.2 2 rfl]
  · rw [events,events]
    apply gather_congr
    intro S hs
    rw [h.base_eq k (by decide)]
    exact same227 _ _ _ _ (h.view k)
  · rw [events,events]
    apply gather_congr
    intro S hs
    rw [h.base_eq k (by decide)]
    exact same235 _ _ _ _ (h.view k)
  · rw [events,events]
    apply gather_congr
    intro S hs
    rw [h.base_eq k (by decide)]
    exact same242 _ _ _ _ (h.view k)
  · rw [events,events]
    apply gather_congr
    intro S hs
    rw [h.base_eq k (by decide)]
    exact same248 _ _ _ _ (h.view k)
  · rw [events,events]
    apply gather_congr
    intro S hs
    rw [h.base_eq k (by decide)]
    exact same253 _ _ _ _ (h.view k)
  · rw [events,events]
    apply gather_congr
    intro S hs
    rw [h.base_eq k (by decide)]
    exact same257 _ _ _ _ (h.view k)
  · rw [events,events]
    apply gather_congr
    intro S hs
    rw [h.x_eq k (by decide),(h.view k).middle_initial (by decide) (h.committed_eq k (by decide))]
    exact same300 _ _ _ _ (h.view k)
  · rw [events,events]
    apply gather_congr
    intro S hs
    rw [h.x_eq k (by decide),(h.view k).middle_initial (by decide) (h.committed_eq k (by decide))]
    exact same306 _ _ _ _ (h.view k)
  · rw [events,events]
    apply gather_congr
    intro S hs
    rw [h.x_eq k (by decide),(h.view k).middle_initial (by decide) (h.committed_eq k (by decide))]
    exact same311 _ _ _ _ (h.view k)
  · rw [events,events]
    apply gather_congr
    intro S hs
    rw [h.x_eq k (by decide),(h.view k).middle_initial (by decide) (h.committed_eq k (by decide))]
    exact same315 _ _ _ _ (h.view k)
  · rw [events,events]
    apply gather_congr
    intro S hs
    rw [h.x_eq k (by decide),h.y_eq k (by decide),
      (h.view k).top_initial (by decide) (h.committed_eq k (by decide)) h.layout k.layout h.front k.front]
    exact same356 _ _ _ _ (h.view k)
  · rw [events,events]
    apply gather_congr
    intro S hs
    rw [h.x_eq k (by decide),h.y_eq k (by decide),
      (h.view k).top_initial (by decide) (h.committed_eq k (by decide)) h.layout k.layout h.front k.front]
    exact same358 _ _ _ _ (h.view k)
  · rw [events,events]
    apply gather_congr
    intro S hs
    rw [h.x_eq k (by decide),h.y_eq k (by decide),
      (h.view k).top_initial (by decide) (h.committed_eq k (by decide)) h.layout k.layout h.front k.front]
    exact same363 _ _ _ _ (h.view k)
  · rw [events,events]
    apply gather_congr
    intro S hs
    rw [h.x_eq k (by decide),h.y_eq k (by decide),
      (h.view k).top_initial (by decide) (h.committed_eq k (by decide)) h.layout k.layout h.front k.front]
    exact same367 _ _ _ _ (h.view k)

def selected (u : Assignment keys) (n : Nat) (R t : Log) (q : ByteArray) : Finset (Draw (width n)) :=
  if n ∈ slots then
    if h : ∃ d, Compatible u n R t q d then events u h.choose n else ∅
  else ∅

def plan (u : Assignment keys) : Plan := fun R q =>
  ⟨width (history R q).length, selected u (history R q).length R (history R q) q⟩

theorem plan_rate (good : DensePruning.Good u) (R : Log) (q : ByteArray) :
    density (plan u R q).accept ≤ factor u * localRate (history R q).length := by
  unfold plan
  dsimp only
  unfold selected
  split
  next slot =>
    split
    next h => exact event_rate good h.choose slot
    next => simp [density]
  next => simp [density]

theorem selected_eq (h : Compatible u n R t q d) (slot : n ∈ slots) :
    selected u n R t q = events u d n := by
  have ex : ∃ e, Compatible u n R t q e := ⟨d,h⟩
  rw [selected,ite_eq_left slot,dite_eq_left ex,stable ex.choose_spec h slot]

end DenseFolds
end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section
open ProbePath
open scoped NNReal
set_option exponentiation.threshold 2048
namespace DenseFolds
open Lvm.FS
open scoped NNReal
open OpeningDraw (grind)
open Deferred (density)
open ProbePath
open Table (rest)
open RecursionFast.PaperTheorem
variable {L : Log} {vk c : Digest} {p : Proof} {f : Front} {a : Answers}
  {b : Wire.Base} {x y : Wire.Opened} {j : Nat}

theorem window_layout : ∀ n ∈ slots,
    3 ≤ n ∧ n + width n ≤ 358 ∧ 0 < width n ∧ 0 < foldThreshold n ∧
    ∀ i : Fin (width n), 0 < i.val → Merkle.replayWords (n+i.val) = 0 := by
  simp only [Merkle.replayWords, Merkle.replayLength, foldThreshold, layoutAt_eq]
  decide +kernel

/-- All answers after the first in each window are obtained by hashing
the preceding digest with the empty message. -/
theorem logged (u : Assignment keys) (other : Plan)
    (clean : ¬ Merkle.Bad L) (ok : (Wire.verify Wire.decision vk c p).runLog L = some true)
    (hd : Wire.decode vk c p = some f) (rep : Merkle.replay L f 358 0 .empty #[] = some a)
    (front : Wire.front f a = some b) (hx : Openings L f a 0 x) (hy : Openings L f a 1 y)
    (miss : ¬ Hit (dispatch vk other) 0 (rest keys L))
    (agree : ∀ R q, (history R q).length ∈ slots → other R q = plan (complete L u) R q)
    (slot : j ∈ slots) : Clear a j (events (complete L u) ⟨L,f,a,x,y,b⟩ j) := by
  obtain ⟨lo,bound,pos,pow,empty⟩ := window_layout j slot
  have lt : j < 358 := by omega
  obtain ⟨seed,cap⟩ := Merkle.layout_bounds hd (Merkle.decoded_layout hd)
  have records := verified_trace ok hd rep
  have prior : ∀ i < 358, Entry (rest keys L) f a i := fun i hi => rest_entry seed (records i hi)
  have full : ¬ FullBad L := fun h => clean (.inl h)
  have nd : ¬ FullBad (rest keys L) := sublog_clean full List.filter_sublist
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp (records j lt).1
  have eq : L[i].1 = request f a j := congrArg Prod.fst he
  have pastLog := past_history full seed cap records j lt i hi eq i le_rfl
  obtain ⟨k,hk,hq,hpre⟩ := rest_index L i hi (by rw [eq]; exact chain_outside seed a _)
  have key : (rest keys L)[k].1 = request f a j := (congrArg Prod.fst hq).trans eq
  have hist := history_eq nd seed cap prior j lt k hk key
  have len := (congrArg List.length hist).trans (past_length f a j)
  have layout := Merkle.decoded_layout hd
  have trace : Compatible (complete L u) j ((rest keys L).take k) (past f a j)
      (rest keys L)[k].1 ⟨L,f,a,x,y,b⟩ := by
    refine ⟨⟨rfl,key.symm,⟨i,hpre.symm,pastLog⟩,⟨u,rfl⟩,clean,seed,layout,front,hx,hy⟩,?_⟩
    intro l hl
    rw [hpre,congrArg Prod.fst hq]
    exact candidate_prefix (l := l) (f := f) (a := a) _ clean hi (by rw [hl]; exact eq)
  refine ⟨Or.resolve_left (records j lt).2 (Nat.ne_of_gt pow),?_⟩
  intro hit
  apply miss
  refine ⟨k,Nat.zero_le _,hk,?_⟩
  have route : dispatch vk other ((rest keys L).take k) (rest keys L)[k].1 =
      other ((rest keys L).take k) (rest keys L)[k].1 := by
    rw [key] at hist ⊢
    exact dispatch_trace vk other (Merkle.decoded_layout hd) (decoded_raw_size hd) lo lt
      (sublog_clean nd (List.take_sublist _ _)) hist
  rw [route,agree ((rest keys L).take k) (rest keys L)[k].1 (by rw [len]; exact slot)]
  unfold plan
  rw [hist,past_length,selected_eq trace slot]
  refine ⟨nd,segment a j (width j),hit,?_⟩
  rw [key]
  apply segment_recorded prior _ _ bound
  intro r hr hr'
  have hz : Merkle.replayWords (j+r) = 0 := empty ⟨r,hr'⟩ hr
  rw [layout.slices _ (by omega) (by omega),hz,Nat.mul_zero,Nat.add_zero]
  exact ByteArray.extract_eq_empty_iff.mpr (by omega)

end DenseFolds
end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section
open ProbePath
open scoped NNReal
set_option exponentiation.threshold 2048
namespace DenseFolds
open Lvm.FS
open scoped NNReal
open OpeningDraw (grind)
open Deferred (density)
open ProbePath
open Table (rest)
open RecursionFast.PaperTheorem
variable {L : Log} {vk c : Digest} {p : Proof} {f : Front} {a : Answers}
  {b : Wire.Base} {x y : Wire.Opened} {j : Nat}

set_option maxHeartbeats 2300000 in
theorem clean_runs (u : Assignment keys) (other : Plan)
    (clean : ¬ Merkle.Bad L) (ok : (Wire.verify Wire.decision vk c p).runLog L = some true)
    (hd : Wire.decode vk c p = some f) (rep : Merkle.replay L f 358 0 .empty #[] = some a)
    (front : Wire.front f a = some b) (hx : Openings L f a 0 x) (hy : Openings L f a 1 y)
    (miss : ¬ Hit (dispatch vk other) 0 (rest keys L))
    (agree : ∀ R q, (history R q).length ∈ slots → other R q = plan (complete L u) R q)
    :
    let t := complete L u
    let init := historyInit (past f a 220)
    let o := wiredOrigin historyInit
    CleanRun 0 t L f (firstMoves f a) (incomingFirst f a) init.1 init.2.toE2 ∧
    CleanRun 1 t L f (middleMoves f a) (incomingMiddle f a)
      (middleWeight o f a x) (middleClaim o f a x) ∧
    CleanRun 2 t L f (lastMoves f a) (incomingTop f a)
      (finalWeight historyInit f a x y) (Wire.finalState f a x y b).1.toE2 := by
  have clear := fun n => logged (j := n) u other clean ok hd rep front hx hy miss agree
  refine ⟨?_,?_,?_⟩
  · intro S hs
    apply cleanFirst (chart (point 0 (complete L u)) hs) (baseInitial (complete L u) L f a S) f a rfl
    · have h := clear 3 (by decide)
      rw [events] at h
      exact gather_ok h S hs
    · have h := clear 220 (by decide)
      rw [events] at h
      exact gather_ok h S hs
    · have h := clear 228 (by decide)
      rw [events] at h
      exact gather_ok h S hs
    · have h := clear 235 (by decide)
      rw [events] at h
      exact gather_ok h S hs
    · have h := clear 241 (by decide)
      rw [events] at h
      exact gather_ok h S hs
    · have h := clear 246 (by decide)
      rw [events] at h
      exact gather_ok h S hs
    · have h := clear 250 (by decide)
      rw [events] at h
      exact gather_ok h S hs
  · intro S hs
    apply cleanMiddle (chart (point 1 (complete L u)) hs) (middleInitial (complete L u) L f a x S) f a rfl
    · have h := clear 252 (by decide)
      rw [events] at h
      exact gather_ok h S hs
    · have h := clear 288 (by decide)
      rw [events] at h
      exact gather_ok h S hs
    · have h := clear 294 (by decide)
      rw [events] at h
      exact gather_ok h S hs
    · have h := clear 299 (by decide)
      rw [events] at h
      exact gather_ok h S hs
    · have h := clear 303 (by decide)
      rw [events] at h
      exact gather_ok h S hs
  · intro S hs
    apply cleanTop (chart (point 2 (complete L u)) hs) (topInitial (complete L u) L f a x y b S) f a rfl
    · have h := clear 305 (by decide)
      rw [events] at h
      exact gather_ok h S hs
    · have h := clear 339 (by decide)
      rw [events] at h
      exact gather_ok h S hs
    · have h := clear 345 (by decide)
      rw [events] at h
      exact gather_ok h S hs
    · have h := clear 350 (by decide)
      rw [events] at h
      exact gather_ok h S hs
    · have h := clear 354 (by decide)
      rw [events] at h
      exact gather_ok h S hs

end DenseFolds
end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open ProbePath Lvm6.Balanced.Basis
open Deferred (density)
open scoped NNReal
open Lvm.FS RecursionFast.PaperTheorem

open OpeningDraw (start grind)
open Table (rest)

def denseOther (u : Assignment keys) : Plan :=
  predictionPlan u (DenseFolds.plan u) (priorProgram (wiredOrigin historyInit) u)

def densePrimary (u : Assignment keys) : Plan :=
  frontPlan u (phasePlan u (denseOther u))

theorem dense_agree (u : Assignment keys) (R : Log) (q : ByteArray)
    (slot : (history R q).length ∈ DenseFolds.slots) :
    densePrimary u R q = DenseFolds.plan u R q := by
  have check : ∀ j ∈ DenseFolds.slots, j ≠ 219 ∧ j ∉ phaseSlots ∧ j ≠ start (level j) := by
    decide +kernel
  obtain ⟨front,phase,opening⟩ := check _ slot
  unfold densePrimary frontPlan phasePlan denseOther predictionPlan windowPlan
  dsimp only
  rw [ite_eq_right front,ite_eq_right phase,ite_eq_right opening]
  rfl

theorem dense_primary_bound (u : Assignment keys) (good : DensePruning.Good u)
    (R : Log) (q : ByteArray) :
    density (densePrimary u R q).accept ≤ allowance u + 1 / 2^139 := by
  apply front_plan_rate
  intro _
  apply phase_plan_rate
  intro _
  unfold denseOther predictionPlan
  apply window_rate
  intro A p _
  refine (DenseFolds.plan_rate good A p).trans ?_
  have h : DenseFolds.localRate (history A p).length ≤ Deferred.rate := by
    unfold DenseFolds.localRate DenseFolds.units
    split <;> rw [← NNReal.coe_le_coe] <;> push_cast [Deferred.rate] <;> norm_num
  refine (mul_le_mul_of_nonneg_left h bot_le).trans ?_
  refine le_trans ?_ (full_attempt u)
  unfold DenseFolds.factor
  split <;> simp

/-- Only the four shared fold slots can overlap a fallback leaf charge.
For these slots, apply the per-mask rate before summing the fallback fee. -/
theorem dense_rate (vk : Digest) (u : Assignment keys) (good : DensePruning.Good u)
    (R : Log) (q : ByteArray) :
    density (dispatch vk (densePrimary u) R q).accept + legacyFee vk R q ≤
      allowance u + 1 / 2^139 := by
  by_cases h : drawAllowed vk R q
  · rw [dispatch,ite_eq_left h]
    by_cases shared : (history R q).length ∈ sharedSlots
    · have check : ∀ j ∈ sharedSlots, j ∈ DenseFolds.slots := by decide +kernel
      rw [dense_agree u R q (check _ shared)]
      exact (add_le_add (DenseFolds.plan_rate good R q) le_rfl).trans (DenseFolds.chart_fee u h)
    · apply le_trans _ (dispatch_fee u h)
      rw [slotBudget,ite_eq_right shared]
      exact add_le_add (dense_primary_bound u good R q) le_rfl
  · rw [dispatch,ite_eq_right h]
    simpa [density] using (legacy_fee_le vk R q).trans (rate_allowance u)

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open Lvm.FS
open scoped NNReal
open OpeningDraw (blocks start threshold grind)
open Table (rest)
open Lvm6.Balanced.Basis
variable {l : Fin 3} {L : Log} {f g : Front} {a b : Answers}
  {vk c : Digest} {p : Proof} {v : Input} {xs : Wire.Opened}

structure DenseMiss (vk c : Digest) (p : Proof) (L : Log) (f : Front) (a : Answers)
    (u : Assignment keys) : Prop where
  clean : ¬ Merkle.Bad L
  ok : (Wire.verify Wire.decision vk c p).runLog L = some true
  hd : Wire.decode vk c p = some f
  rep : Merkle.replay L f 358 0 .empty #[] = some a
  miss : ¬ Hit (dispatch vk (densePrimary u)) 0 (rest keys L)

def denseWindows (u : Assignment keys) : Windows :=
  pairedWindows (DenseFolds.plan u)
    (predictCases u (priorProgram (wiredOrigin historyInit) u))

/-- The dispatch key may differ from the key of the accepted trace. The
opening request still has the required layout and transcript history. -/
theorem dense_window_hit (keyVK : Digest) (u : Assignment keys) {i : Nat}
    (clean : ¬ FullBad L) (hi : i < L.length)
    (ok : (Wire.verify Wire.decision vk c p).runLog L = some true)
    (hd : Wire.decode vk c p = some f)
    (rep : Merkle.replay L f 358 0 .empty #[] = some a)
    (eq : L[i].1 = request f a (start l))
    (cause : segment a (start l) (blocks l) ∈
        accepted l (limited u (DensePruning.probeRule u) l (rest keys (L.take i)) (past f a (start l)) L[i].1) ∨
      l ≠ 2 ∧ fieldDraw (ans a (start l + blocks l)) ∈
        (denseWindows u).bad l (rest keys (L.take i)) L[i].1 (segment a (start l) (blocks l))) :
    Hit (dispatch keyVK (densePrimary u)) 0 (rest keys L) := by
  have layout := Merkle.decoded_layout hd
  obtain ⟨seed,cap⟩ := Merkle.layout_bounds hd layout
  have all := verified_trace ok hd rep
  have prior : ∀ j < 358, Entry (rest keys L) f a j := fun j hj => rest_entry seed (all j hj)
  have nd : ¬FullBad (rest keys L) := sublog_clean clean List.filter_sublist
  obtain ⟨k,hk,hq,hpre⟩ := rest_index L i hi (by rw [eq]; exact chain_outside seed a _)
  have key : (rest keys L)[k].1 = request f a (start l) := (congrArg Prod.fst hq).trans eq
  have bound := (squeeze_layout l).1
  have pos := (OpeningDraw.frozen l).2.2.1
  have hist := history_eq nd seed cap prior (start l) (by omega) k hk key
  have slots : 3 ≤ start l ∧ start l ≠ 219 ∧ start l ∉ phaseSlots := by
    fin_cases l <;> decide +kernel
  have sel : dispatch keyVK (densePrimary u) ((rest keys L).take k) (rest keys L)[k].1 =
      windowAt (denseWindows u) l (rest keys (L.take i)) L[i].1
        (limited u (DensePruning.probeRule u) l (rest keys (L.take i)) (past f a (start l)) L[i].1) := by
    rw [key] at hist ⊢
    rw [dispatch_trace keyVK (densePrimary u) layout (decoded_raw_size hd) slots.1 (by omega)
      (sublog_clean nd (List.take_sublist _ _)) hist]
    unfold densePrimary frontPlan phasePlan
    rw [hist]
    dsimp only
    rw [past_length,ite_eq_right slots.2.1,ite_eq_right slots.2.2]
    change windowPlan (limited u (DensePruning.probeRule u)) (denseWindows u) ((rest keys L).take k)
      (request f a (start l)) = _
    unfold windowPlan
    rw [hist]
    dsimp only
    rw [past_length,level_start,ite_eq_left rfl,hpre,← eq]
  refine ⟨k,Nat.zero_le _,hk,?_⟩
  rw [sel,windowAt]
  by_cases hl : l = 2
  · rw [ite_eq_left hl]
    refine ⟨nd,segment a (start l) (blocks l),cause.resolve_right (fun h => h.1 hl),?_⟩
    rw [key]; exact segment_recorded prior _ _ bound (squeeze_empty layout l)
  rw [ite_eq_right hl]
  refine ⟨nd,segment a (start l) (blocks l+1),?_,?_⟩
  · rcases cause with op | ⟨_,bad⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,op⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,
        mem_filter.mpr ⟨mem_univ _,(verified_segment ok hd rep l).2⟩,bad⟩)
  · rw [key]; exact segment_recorded prior _ _ (window_layout l hl).1 (window_empty layout l hl)

theorem DenseMiss.no_escape {u : Assignment keys} (h : DenseMiss vk c p L f a u) :
    ¬ Escape (restricted (limited u (DensePruning.probeRule u))) L := by
  rintro ⟨clean,vk',c',p',f',a',l',i,hi,ok,hd,rep,eq,small,inside⟩
  apply h.miss
  apply dense_window_hit (l := l') vk u clean hi ok hd rep eq
  exact Or.inl (mem_filter.mpr ⟨mem_univ _,small,a',fun _ => rfl,
    (verified_segment ok hd rep l').2,inside⟩)

theorem dense_scalar_unbatch (u : Assignment keys) (h : DenseMiss vk c p L f a (complete L u))
    (hl : l ≠ 2) (hx : Openings L f a l xs)
    (good : DensePruning.Good (complete L u))
    (avoid : ¬ Hit (DensePruning.attempt DensePruning.source (complete L u)) 0 (rest keys L))
    {W : Weight (parentLevel l)} {σ r : E2} {P : Tup E2 (rounds (parentLevel l))}
    (hp : Eligible (parentLevel l) (complete L u) L f
      (Wire.samples f a (DensePruning.seed (parentLevel l)) (rounds (parentLevel l)) (DensePruning.target (parentLevel l)) 6) W σ P)
    (msg : Message (parentLevel l) (P ∘ lanes (parentLevel l)) v)
    (bat : Batched (priorProgram (wiredOrigin historyInit) (complete L u)) l L f a xs (rowTarget l p v) r) :
    r = 0 ∧ ChecksHold (switchChecks l f a xs) (rowTarget l p v) := by
  have cover := scalar_cover (DenseFolds.plan (complete L u))
    (priorProgram (wiredOrigin historyInit) (complete L u)) h.clean hl h.ok h.hd h.rep u hx good avoid hp msg bat.1
  have safe : (Wire.draw a (start l + blocks l)).toE2 ∉
      switchBad r (rowTarget l p v) (switchChecks l f a xs) := by
    intro bad
    have bound := (window_layout l hl).1
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp (verified_trace h.ok h.hd h.rep (start l) (by omega)).1
    have req : L[i].1 = request f a (start l) := congrArg Prod.fst he
    exact h.miss (dense_window_hit vk (complete L u) (fun e => h.clean (.inl e))
      hi h.ok h.hd h.rep req
      (Or.inr ⟨hl,cover i hi req bad⟩))
  obtain ⟨z,checks⟩ := batch_sound safe bat.2
  exact ⟨z,fun c h => sub_eq_zero.mp (checks c h)⟩


end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
noncomputable section

open Lvm6.Balanced.Basis
open Lvm6.Subfield32.Fast Lvm6.VBMulti Lvm6.KBB.Four.Fast

/-- The base weight reads only inverse-transform coefficients from the
sixteen-bit interpolation grid. -/
theorem cube_grid_congr (g : List E2 → E2) (P Q : Tup E2 6)
    (grid : ∀ r i, i < 2^16 →
      (P r).eval (algebraMap K E2 (Lvm6.Subfield32.point i)) =
      (Q r).eval (algebraMap K E2 (Lvm6.Subfield32.point i))) :
    cubeWeight g P = cubeWeight g Q := by
  simp only [cubeWeight,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  refine sum_congr rfl fun j hj => ?_
  refine sum_congr rfl fun r _ => ?_
  refine sum_congr rfl fun b hb => ?_
  refine sum_congr rfl fun a ha => ?_
  have h₁ := mem_range.mp hj
  have h₂ := mem_range.mp hb
  have h₃ := mem_range.mp ha
  have same : laneCoefficient 6 16 r (16*(16*j+b)+a) P =
      laneCoefficient 6 16 r (16*(16*j+b)+a) Q := by
    simp only [laneCoefficient,LinearMap.coe_mk,AddHom.coe_mk]
    apply inverse_prefix
    · exact grid _
    · omega
  rw [same]

theorem cube_cut_weight (g : List E2 → E2) (es : List Move) (hi : Array FE2) (T : E2[X]) :
    projectedWeight 6 es (cubeWeight g) T =
      projectedWeight 6 es (cubeWeight g) (removeHigh 16 hi T) := by
  apply folded_scale_congr
  intro v
  apply cube_grid_congr
  intro r i h
  rw [smul_eq_C_mul,smul_eq_C_mul,eval_mul,eval_mul,remove_grid 16 hi T i h]


/-- Regardless of the history representative, the functional only
depends on the low interpolation grid. This also covers absent histories. -/
theorem dense_history_cut (R : Log) (f : Front) (a : Answers) (T : E2[X]) :
    baseFoldWeight f a (historyInit R).1 T =
      baseFoldWeight f a (historyInit R).1 (removeHigh 16 (firstHi f) T) := by
  unfold baseFoldWeight historyInit
  split
  next h =>
    obtain ⟨_,d,b,_,_,_,eq⟩ := Classical.choose_spec h
    rw [← eq]
    dsimp only [batchRule,realizeBatch]
    exact cube_cut_weight (cubeExtension (initialBatch b (Wire.draw d 219)))
      (firstMoves f a) (firstHi f) T
  next =>
    exact folded_scale_congr (m := 6) (firstMoves f a) 0 (T := T)
      (U := removeHigh 16 (firstHi f) T) (fun _ => rfl)

theorem dense_base_equation (f : Front) (a : Answers) (T : E2[X])
    (zero : baseResidual (wiredOrigin historyInit) f a T = 0) :
    endWeight (rounds 0) (firstMoves f a) (historyInit (past f a 220)).1
      (fun _ => T) =
      foldsC (rounds 0) ((wireRounds f a 0).map RndF.dec)
        (historyInit (past f a 220)).2.toE2 := by
  rw [← (first_schedule f a).1,foldsC_eq]
  dsimp only [baseResidual,wiredOrigin,baseFoldValue] at zero
  have result := (dense_history_cut (past f a 220) f a T).trans (sub_eq_zero.mp zero)
  simp only [baseFoldWeight,projectedWeight,LinearMap.comp_apply,constantTuple,
    LinearMap.coe_mk,AddHom.coe_mk] at result
  exact result

/-- The first block has no reset. Its remaining checks are precisely
the left part of the unbatched switch, so sampled_layer can guard the
terminal functional directly on the same polynomial. -/
theorem dense_guarded_target {u : Assignment keys} {vk c : Digest} {p : Proof}
    {L : Log} {f : Front} {a : Answers} {x : Wire.Opened} {v : Input}
    (run : CleanRun 0 u L f (firstMoves f a) (incomingFirst f a)
      (historyInit (past f a 220)).1 (historyInit (past f a 220)).2.toE2)
    (out : ∀ T, ¬ initialReject u L f a T → PublicLanes vk c p (T ∘ lanes 0))
    (zero : baseResidual (wiredOrigin historyInit) f a (rowTarget 0 p v) = 0)
    (checks : ChecksHold (switchChecks 0 f a x) (rowTarget 0 p v)) :
    LayerClaim 0 u L f a p v (PublicLanes vk c p) := by
  have inv := forward_layer (first_schedule f a).1 (clean_forward run)
  refine sampled_layer inv (dense_base_equation f a _ zero) ?_ (fun T _ => out T)
  intro c hc
  exact checks c (List.mem_append_left _ hc)

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds wireRounds)
open Samples (Position)
open Wire (Answers Front)
open Table (Assignment complete)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open ProbePath Lvm6.Balanced.Basis
open Deferred (density)
open scoped NNReal

open Table (rest)
open Wire (Opened)
variable {vk c : Digest} {p : Proof} {L : Log} {f : Front} {a : Answers} {x y : Opened}

theorem dense_glue (u : Assignment keys) (h : DenseMiss vk c p L f a (complete L u))
    (hx : Openings L f a 0 x) (hy : Openings L f a 1 y)
    (good : DensePruning.Good (complete L u))
    (avoid : ¬ Hit (DensePruning.attempt DensePruning.source (complete L u)) 0 (rest keys L)) :
    UpperGlue vk c p (complete L u) L f a x y := by
  let t := complete L u
  let o := wiredOrigin historyInit
  have clean := h.clean
  have ok := h.ok
  have hd := h.hd
  have rep := h.rep
  intro b hb
  obtain ⟨base,run1,run2⟩ := DenseFolds.clean_runs u (densePrimary t)
    clean ok hd rep hb hx hy h.miss (dense_agree t)
  have out := dense_base_output u (denseOther t) clean ok hd rep hb hx hy good avoid h.miss
  obtain ⟨hg,hc⟩ := (front_checks hb).1
  have front := history_batch hg hc (Merkle.decoded_layout hd) hb
  have initial := (congrArg Prod.snd front).trans (batch_front_claim b a)
  refine ⟨finalWeight historyInit f a x y,run2,front_terminal_weight hd a x y b hb,?_⟩
  intro P hp
  obtain ⟨v,msg⟩ := grid_exists 2 (P ∘ lanes 2)
  have eq := concrete_middle hd historyInit x y b P msg initial hp.2.2
  have bat := pack_batched (fixed_priors o u clean ok hd rep hx (rowTarget 1 p v)).2 eq
  obtain ⟨zero,checks⟩ := dense_scalar_unbatch u h (by decide : (1 : Fin 3) ≠ 2) hy
    good avoid hp msg bat
  refine ⟨v,msg,checks,middleWeight o f a x,middleClaim o f a x,run1,?_,?_⟩
  · apply sub_eq_zero.mp
    rw [middle_residual_eq]
    exact zero
  intro Q hq
  obtain ⟨v',msg'⟩ := grid_exists 1 (Q ∘ lanes 1)
  dsimp only [o] at hq
  have eq' := concrete_base (a := a) hd historyInit x Q msg' hq.2.2
  have bat' := pack_batched (fixed_priors o u clean ok hd rep hx (rowTarget 0 p v')).1 eq'
  obtain ⟨zero',checks'⟩ := dense_scalar_unbatch u h (by decide : (0 : Fin 3) ≠ 2) hx
    good avoid hq msg' bat'
  exact ⟨v',msg',checks',dense_guarded_target base out zero' checks'⟩

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm.FS Lvm.X RecursionFast.PaperTheorem Finset Deferred Table
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
noncomputable section
open Lvm Lvm.T Lvm6.X Lvm6.CompactB LeanVM.Parameters
open Lvm6.Balanced.Wire

def idleDraw : Plan := fun _ _ => ⟨0,∅⟩

/-- All three layers fit the primary per-request allowance. No second
request is charged for a medium or emergency event. -/
def densePlan (vk : Digest) : DensePlan vk where
  plan := fun u => dispatch vk (densePrimary u)
  moderate := fun _ => idleDraw
  emergency := fun _ => idleDraw
  eRate := fun _ => 0
  emergencyBound := by
    intro u good R q
    simp [idleDraw,density]
  rates := by
    intro u good R q
    rw [mul_zero,mul_zero,add_zero]
    exact dense_rate vk u good R q
  covers := by
    intro c p L f a u clean _ _ _ _ _ _ ok hd rep _ t good avoid event
    suffices hit : Hit (dispatch vk (densePrimary t)) 0 (rest keys L) by
      obtain ⟨i,lo,hi,seen⟩ := hit
      exact ⟨i,lo,hi,Or.inl seen⟩
    by_contra miss
    have h : DenseMiss vk c p L f a (complete L u) := ⟨clean,ok,hd,rep,miss⟩
    rcases event with op | ⟨x,y,z,dec,hx,hy,hz,bad⟩
    · exact h.no_escape op
    · exact bad (dense_glue u h hx hy good avoid)

theorem certifiedCompact43 (mark : DensePruning.MarkedBound) :
    CertificateR XB.declared6B Wire.balanced :=
  certificate_of_dense mark (fun vk => ⟨densePlan vk⟩)

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive.DensePrefix
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section

/-- Bernoulli's inequality at the tangent point gives the scalar bound
used in choosing a dense prefix. Here p is one less than E. -/
theorem power_gap (p : ℕ) (hp : 0 < p) {x : ℝ} (hx : 0 < x) :
    x ^ p * (1 - x) ≤ ((p : ℝ) / (p + 1)) ^ (p + 1) / p := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  let c : ℝ := (p : ℝ) / (p + 1)
  have hc : 0 < c := by unfold c; positivity
  have h := one_add_mul_sub_le_pow
    (show (-1 : ℝ) ≤ c / x from le_trans (by norm_num) (div_pos hc hx).le) (p+1)
  have h' := mul_le_mul_of_nonneg_left h (pow_pos hx (p+1)).le
  rw [← mul_pow, mul_div_cancel₀ _ hx.ne', pow_succ x, Nat.cast_add, Nat.cast_one] at h'
  have tangent : x * (1 + ((p : ℝ) + 1) * (c / x - 1)) = p * (1 - x) := by
    unfold c
    field_simp
    ring
  rw [mul_assoc, tangent] at h'
  apply (le_div_iff₀ hp').mpr
  calc
    _ = x ^ p * ((p : ℝ) * (1 - x)) := by ring
    _ ≤ _ := h'

/-- The extra unit on the left accounts for the ceiling of a prefix
length. The margin depends only on the numerical parameters. -/
theorem clip_factor (p : ℕ) (hp : 0 < p) {k ε x : ℝ}
    (hk : 0 < k) (hx : 0 < x) (h1 : x ≤ 1)
    (margin : ((p : ℝ) / (p + 1)) ^ (p + 1) / p + 1 / k ≤ ε) :
    x ^ p * (k * (1 - x) + 1) ≤ ε * k := by
  have pw : x ^ p ≤ 1 := pow_le_one₀ hx.le h1
  have h := mul_le_mul_of_nonneg_right
    ((add_le_add (power_gap p hp hx) (le_refl (1 / k))).trans margin) hk.le
  rw [add_mul, div_mul_cancel₀ _ hk.ne'] at h
  linarith only [pw,h]

variable {A : Type*}

/-- Total excess in a prefix, written as a sum over just its heavy labels. -/
theorem excess_eq (S : Finset A) (X : A → ℝ) (k : ℝ) :
    (∑ i ∈ S, max (X i - k) 0) =
      (∑ i ∈ S.filter (fun i => k < X i), X i) -
        ((S.filter (fun i => k < X i)).card : ℝ) * k := by
  rw [← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  split_ifs with h
  · exact max_eq_left (sub_nonneg.mpr h.le)
  · exact max_eq_right (sub_nonpos.mpr (le_of_not_gt h))

/-- If every r-column subprefix has mass at most C, the mean mass on
any larger set is at most C/r. Erasing a minimum-weight column can
only increase the mean. This does not assume any random ordering. -/
theorem subset_average {I : Type*} (w : I → ℝ) (P : Finset I) (r : ℕ)
    (C : ℝ) (hc : 0 ≤ C) (hr : r ≤ P.card)
    (cap : ∀ Q ⊆ P, Q.card = r → (∑ j ∈ Q, w j) ≤ C) :
    (r : ℝ) * (∑ j ∈ P, w j) ≤ (P.card : ℝ) * C := by
  by_cases zr : r = 0
  · rw [zr,Nat.cast_zero,zero_mul]
    exact mul_nonneg (Nat.cast_nonneg _) hc
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    by_cases same : P.card = r
    · rw [same]
      exact mul_le_mul_of_nonneg_left (cap P (Subset.rfl) same) (Nat.cast_nonneg _)
    have big : 1 < P.card := by omega
    obtain ⟨i,hi,hmin⟩ := exists_max_image P (fun j => -w j)
      (card_pos.mp (by omega))
    have low : (P.card : ℝ) * w i ≤ ∑ j ∈ P, w j := by
      simpa only [sum_const,nsmul_eq_mul] using
        (sum_le_sum (s := P) (fun j hj => neg_le_neg_iff.mp (hmin j hj)))
    have card : (P.erase i).card = P.card - 1 := card_erase_of_mem hi
    have recBound := ih (P.erase i) (erase_ssubset hi) (by omega : r ≤ (P.erase i).card)
      (fun Q hQ => cap Q (hQ.trans (erase_subset i P)))
    rw [card,Nat.cast_sub (by omega : 1 ≤ P.card),Nat.cast_one] at recBound
    have splitSum := add_sum_erase P w hi
    have cmp : ((P.card : ℝ)-1) * (∑ j ∈ P, w j) ≤
        (P.card : ℝ) * (∑ j ∈ P.erase i, w j) := by
      linarith only [low,congrArg (fun z : ℝ => (P.card : ℝ) * z) splitSum]
    have big' : (1 : ℝ) < P.card := by exact_mod_cast big
    apply le_of_mul_le_mul_left _ (sub_pos.mpr big')
    linarith only [mul_le_mul_of_nonneg_left cmp (Nat.cast_nonneg r),
      mul_le_mul_of_nonneg_left recBound (Nat.cast_nonneg P.card)]

/-- Select the sublist maximizing card / length^E. The averaging hypothesis
expresses the test on the prefix one shorter than the shortest prefix of T.
Here X S i counts the marks of label i on the chosen prefix of S. -/
theorem select (U : Finset A) (hu : U.Nonempty) (p : ℕ) (hp : 0 < p)
    (m : Finset A → ℝ) (X : Finset A → A → ℝ) {k ε : ℝ} (hk : 0 < k)
    (margin : ((p : ℝ) / (p + 1)) ^ (p + 1) / p + 1 / k ≤ ε)
    (size : ∀ S ⊆ U, S.Nonempty → k ≤ m S)
    (width : ∀ S ⊆ U, ∀ i ∈ S, X S i ≤ m S)
    (average : ∀ S ⊆ U, ∀ T ⊆ S, T.Nonempty → (∀ i ∈ T, k < X S i) →
      (m T - 1) * (∑ i ∈ T, X S i) ≤ m S * k * (T.card : ℝ)) :
    ∃ S ⊆ U, S.Nonempty ∧
      (U.card : ℝ) * k ^ (p+1) ≤ (S.card : ℝ) * m U ^ (p+1) ∧
      (∑ i ∈ S, max (X S i - k) 0) ≤ ε * k * (S.card : ℝ) := by
  let family := U.powerset.filter fun S => S.Nonempty
  have full : U ∈ family := mem_filter.mpr ⟨mem_powerset.mpr (Subset.rfl),hu⟩
  obtain ⟨S,hs,best⟩ := exists_max_image family
    (fun S => (S.card : ℝ) / m S ^ (p+1)) ⟨U,full⟩
  obtain ⟨sub,ne⟩ := mem_filter.mp hs
  have su := mem_powerset.mp sub
  have ms := hk.trans_le (size S su ne)
  have mu := hk.trans_le (size U (Subset.rfl) hu)
  refine ⟨S,su,ne,?_,?_⟩
  · have h := (div_le_div_iff₀ (pow_pos mu (p+1)) (pow_pos ms (p+1))).mp (best U full)
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk.le (size S su ne) (p+1))
      (Nat.cast_nonneg U.card)).trans h
  rw [excess_eq]
  let T := S.filter fun i => k < X S i
  have ts : T ⊆ S := filter_subset _ _
  have small : 1 ≤ ε * k := by
    have weak : 1 / k ≤ ε := by
      refine le_trans ?_ margin
      exact le_add_of_nonneg_left (by positivity)
    exact (div_le_iff₀ hk).mp weak
  by_cases nt : T.Nonempty
  · have tu := ts.trans su
    have mt := hk.trans_le (size T tu nt)
    have mem : T ∈ family := mem_filter.mpr ⟨mem_powerset.mpr tu,nt⟩
    let x := m T / m S
    have hx : 0 < x := div_pos mt ms
    have xm : m S * x = m T := mul_div_cancel₀ _ ms.ne'
    have pot := (div_le_div_iff₀ (pow_pos mt (p+1)) (pow_pos ms (p+1))).mp (best T mem)
    have rel : (T.card : ℝ) ≤ x ^ (p+1) * S.card := by
      unfold x
      rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos ms (p+1)), mul_comm _ (S.card : ℝ)]
      exact pot
    have upper : (∑ i ∈ T, X S i) ≤ (T.card : ℝ) * m S := by
      simpa only [sum_const,nsmul_eq_mul] using
        (sum_le_sum (s := T) (fun i hi => width S su i (ts hi)))
    have av := average S su T ts nt (fun i hi => (mem_filter.mp hi).2)
    have loss : x * ((∑ i ∈ T, X S i) - (T.card : ℝ) * k) ≤
        (k * (1 - x) + 1) * T.card := by
      apply le_of_mul_le_mul_left _ ms
      rw [← mul_assoc, xm]
      have eq := congrArg (fun z : ℝ => z * k * T.card) xm
      linarith only [av,upper,eq]
    apply le_of_mul_le_mul_left _ hx
    refine loss.trans ?_
    by_cases h1 : x ≤ 1
    · have hpos : 0 ≤ k * (1 - x) + 1 := by
        exact add_nonneg (mul_nonneg hk.le (sub_nonneg.mpr h1)) zero_le_one
      refine (mul_le_mul_of_nonneg_left rel hpos).trans ?_
      calc
        _ = x * (x ^ p * (k * (1 - x) + 1)) * S.card := by rw [pow_succ]; ring
        _ ≤ x * (ε * k) * S.card := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (clip_factor p hp hk hx h1 margin) hx.le) (Nat.cast_nonneg _)
        _ = _ := by ring
    · have h2 : k * (1 - x) + 1 ≤ 1 := by
        exact add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos hk.le
          (sub_nonpos.mpr (le_of_not_ge h1)))
      have le : (T.card : ℝ) ≤ S.card := Nat.cast_le.mpr (card_le_card ts)
      have hr : 1 ≤ x * (ε * k) := one_le_mul_of_one_le_of_one_le (le_of_not_ge h1) small
      rw [← mul_assoc x]
      exact mul_le_mul (h2.trans hr) le (Nat.cast_nonneg _) (zero_le_one.trans hr)
  · have empty := not_nonempty_iff_eq_empty.mp nt
    change (∑ i ∈ T, X S i) - (T.card : ℝ) * k ≤ _
    rw [empty, sum_empty, card_empty, Nat.cast_zero, zero_mul, sub_zero]
    exact mul_nonneg (zero_le_one.trans small) (Nat.cast_nonneg _)

/-- Application to an incidence matrix, including the averaging premise of
`select`. P S is any shortest prefix reaching mass k times the label count.
Ordering columns by mass makes it possible to choose such a prefix. -/
theorem select_marks {I : Type*} (U : Finset A) (hu : U.Nonempty) (D : Finset I)
    (w : A → I → ℝ) (P : Finset A → Finset I)
    (p : ℕ) (hp : 0 < p) {k ε : ℝ} (hk : 0 < k)
    (margin : ((p : ℝ) / (p + 1)) ^ (p + 1) / p + 1 / k ≤ ε)
    (unit : ∀ i ∈ U, ∀ j ∈ D, w i j ≤ 1)
    (inside : ∀ S ⊆ U, P S ⊆ D)
    (reaches : ∀ S ⊆ U, S.Nonempty →
      k * (S.card : ℝ) ≤ ∑ i ∈ S, ∑ j ∈ P S, w i j)
    (shortest : ∀ S ⊆ U, S.Nonempty → ∀ Q ⊆ D,
      k * (S.card : ℝ) ≤ (∑ i ∈ S, ∑ j ∈ Q, w i j) → (P S).card ≤ Q.card) :
    ∃ S ⊆ U, S.Nonempty ∧
      (U.card : ℝ) * k ^ (p+1) ≤ (S.card : ℝ) * ((P U).card : ℝ) ^ (p+1) ∧
      (∑ i ∈ S, max ((∑ j ∈ P S, w i j) - k) 0) ≤ ε * k * (S.card : ℝ) := by
  have width (S : Finset A) (su : S ⊆ U) (i : A) (hi : i ∈ S) :
      (∑ j ∈ P S, w i j) ≤ ((P S).card : ℝ) := by
    simpa only [sum_const,nsmul_eq_mul,mul_one] using
      sum_le_sum (s := P S) (fun j hj => unit i (su hi) j (inside S su hj))
  have size (S : Finset A) (su : S ⊆ U) (ne : S.Nonempty) :
      k ≤ ((P S).card : ℝ) := by
    have cs : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr ne
    apply le_of_mul_le_mul_right _ cs
    refine (reaches S su ne).trans ?_
    simpa only [sum_const,nsmul_eq_mul,mul_comm] using sum_le_sum (width S su)
  refine select U hu p hp (fun S => ((P S).card : ℝ))
    (fun S i => ∑ j ∈ P S, w i j) hk margin size width ?_
  intro S su T ts nt heavy
  have tu := ts.trans su
  have len : (P T).card ≤ (P S).card := by
    apply shortest T tu nt (P S) (inside S su)
    simpa only [sum_const,nsmul_eq_mul,mul_comm] using
      (sum_le_sum (s := T) (fun i hi => (heavy i hi).le))
  have pos : 0 < (P T).card := by exact_mod_cast hk.trans_le (size T tu nt)
  have short := subset_average (fun j => ∑ i ∈ T, w i j) (P S) ((P T).card - 1)
    (k * (T.card : ℝ)) (mul_nonneg hk.le (Nat.cast_nonneg _)) (by omega)
  have bound : ∀ Q ⊆ P S, Q.card = (P T).card - 1 →
      (∑ j ∈ Q, ∑ i ∈ T, w i j) ≤ k * (T.card : ℝ) := by
    intro Q sub lenQ
    rw [sum_comm]
    by_contra! h
    have hlen := shortest T tu nt Q (sub.trans (inside S su)) h.le
    omega
  have ans := short bound
  rw [Nat.cast_sub (by omega : 1 ≤ (P T).card),Nat.cast_one,sum_comm,← mul_assoc] at ans
  exact ans

end
end Lvm6.Balanced.Adaptive.DensePrefix

namespace Lvm6.Balanced.Adaptive.DensePrefix
set_option autoImplicit false
set_option exponentiation.threshold 2048

/-- Scalar margins for select_marks and the integer retention checks.
The first exponent in each row is E - 1. -/
def validLayer (p k e n a lost : ℕ) : Prop :=
  (((p : ℝ) / (p + 1)) ^ (p + 1) / p + 1 / k ≤ (e : ℝ) / 1000) ∧
  ((n*k+a-1)/a)^(p+1) < 2^lost * k^(p+1)

theorem compact43_margins :
    validLayer 8 65542 44 (2^23) 252000 46 ∧
    validLayer 4 4100 83 (2^23) 23500 43 ∧
    validLayer 3 260 110 (2^23) 2080 48 := by
  norm_num [validLayer]

/-- Four existing probes cover ordered pairs even with all 2^15 masks. -/
def prunerBound (bits degree : ℕ) : Prop :=
  (2^15 * 2^bits)^2 * degree^4 * 2^168 ≤ (2^128)^4

theorem compact43_pruners :
    prunerBound 65 65547 ∧ prunerBound 66 4103 ∧ prunerBound 70 263 := by
  unfold prunerBound
  decide +kernel

end Lvm6.Balanced.Adaptive.DensePrefix

namespace Lvm6.Balanced.Adaptive.DensePrefix
open Finset
open scoped Classical
set_option autoImplicit false
noncomputable section

/-- Each fixed star subset may have its own exposure order. The selector can see
the entire domain. The common multiplicative bound on the sum over outcomes
can include the number of ordered domains when working with counting measure. -/
theorem adaptive_history {I Ω : Type*} (D : Finset I) (outcomes : Finset Ω)
    (Z : Finset I → Ω → ℝ) (choose : Ω → Finset I)
    (inside : ∀ o ∈ outcomes, choose o ⊆ D)
    (pos : ∀ s ∈ D.powerset, ∀ o ∈ outcomes, 0 ≤ Z s o)
    (C star pair : ℝ)
    (fixed : ∀ s ∈ D.powerset, ∑ o ∈ outcomes, Z s o ≤
      C * (star ^ s.card * pair ^ (D \ s).card)) :
    ∑ o ∈ outcomes, Z (choose o) o ≤ C * (star + pair) ^ D.card := by
  calc
    _ ≤ ∑ o ∈ outcomes, ∑ s ∈ D.powerset, Z s o := by
      refine sum_le_sum fun o ho => ?_
      exact single_le_sum (f := fun s => Z s o) (fun s hs => pos s hs o ho)
        (mem_powerset.mpr (inside o ho))
    _ = ∑ s ∈ D.powerset, ∑ o ∈ outcomes, Z s o := sum_comm
    _ ≤ ∑ s ∈ D.powerset, C * (star ^ s.card * pair ^ (D \ s).card) :=
      sum_le_sum fixed
    _ = _ := by
      rw [← mul_sum]
      have h := Finset.prod_add (fun _ : I => star) (fun _ => pair) D
      simp only [prod_const] at h
      rw [h]

end
end Lvm6.Balanced.Adaptive.DensePrefix

namespace Lvm6.Balanced.Adaptive.DensePrefix

/-- Prefix-test contributions in thousandths, clearing all denominators.
The exponent j counts completed folds in the single block. -/
def foldMilli (bits g degree j m c allowance : ℕ) : Prop :=
  let q : ℕ := 2^128
  let triples := q^2 * (q^2-1) * (q^2-2)
  1000 * triples * (2^bits)^3 * (degree-j)^m * q^(j+1) ≤
    allowance * q^m * (c*q)^3 * g^(j+1)

theorem compact43_fold_allocations :
    (foldMilli 84 128 65547 0 7 79 1 ∧
     foldMilli 84 128 65547 1 8 128 1 ∧
     foldMilli 84 128 65547 2 9 128 1 ∧
     foldMilli 84 128 65547 3 10 128 1 ∧
     foldMilli 84 128 65547 4 11 128 1 ∧
     foldMilli 84 128 65547 5 12 128 126 ∧
     1+1+1+1+1+126 ≤ (1000 : ℕ)) ∧
    (foldMilli 90 4 4103 0 7 2 1 ∧
     foldMilli 90 4 4103 1 8 4 1 ∧
     foldMilli 90 4 4103 2 9 4 1 ∧
     foldMilli 90 4 4103 3 10 4 4 ∧
     1+1+1+4 ≤ (1000 : ℕ)) ∧
    (foldMilli 92 65536 263 0 7 40643 1 ∧
     foldMilli 92 65536 263 1 7 40643 309 ∧
     foldMilli 92 65536 263 2 8 65536 1 ∧
     foldMilli 92 65536 263 3 9 65536 1 ∧
     1+309+1+1 ≤ (1000 : ℕ)) := by
  unfold foldMilli
  decide +kernel

end Lvm6.Balanced.Adaptive.DensePrefix

namespace Lvm6.Balanced.Adaptive
open Polynomial Finset Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

variable {F A I J : Type} [Field F]

/-- A row of the history tests equality of two labels at a single point. -/
def rsRow (k : Nat) (x : F) (a b : A) : (A → degreeLT F k) →ₗ[F] F where
  toFun p := (p a).val.eval x - (p b).val.eval x
  map_add' p q := by simp only [Pi.add_apply,Submodule.coe_add,eval_add]; ring
  map_smul' c p := by simp [eval_smul,mul_sub]

def rsRows (k : Nat) (x : I → F) (a b : I → A) :
    (A → degreeLT F k) →ₗ[F] (I → F) := LinearMap.pi fun i => rsRow k (x i) (a i) (b i)

/-- Independent interpolation for each label realizes any prescribed
vector of star differences. Multiple rows at the same coordinate
consume only one interpolation site per incident label. -/
theorem rs_stars_onto [DecidableEq J] (k : Nat) (x : J → F)
    (edges : I ↪ J × A) (center : J → A) (sites : A → Finset J)
    (inj : ∀ a, Set.InjOn x ↑(sites a)) (small : ∀ a, (sites a).card ≤ k)
    (leaf : ∀ i, (edges i).1 ∈ sites (edges i).2)
    (hub : ∀ i, (edges i).1 ∈ sites (center (edges i).1))
    (proper : ∀ i, (edges i).2 ≠ center (edges i).1) :
    Function.Surjective (rsRows k (fun i => x (edges i).1)
      (fun i => (edges i).2) (fun i => center (edges i).1)) := by
  intro y
  let value := Function.extend edges y (fun _ => 0)
  let r := fun a j => if a = center j then 0 else value (j,a)
  let p : A → degreeLT F k := fun a => ⟨Lagrange.interpolate (sites a) x (r a),
    mem_degreeLT.mpr ((Lagrange.degree_interpolate_lt _ (inj a)).trans_le
      (by exact_mod_cast small a))⟩
  have read (a : A) (j : J) (hj : j ∈ sites a) :
      (p a).val.eval (x j) = r a j := Lagrange.eval_interpolate_at_node _ (inj a) hj
  refine ⟨p,?_⟩
  funext i
  change (p (edges i).2).val.eval (x (edges i).1) -
    (p (center (edges i).1)).val.eval (x (edges i).1) = y i
  rw [read _ _ (leaf i),read _ _ (hub i)]
  simp only [r,if_neg (proper i),ite_true,sub_zero,Prod.mk.eta]
  exact edges.injective.extend_apply y _ i

end
end Lvm6.Balanced.Adaptive

