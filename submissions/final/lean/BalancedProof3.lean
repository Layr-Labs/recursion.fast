import BalancedProof2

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

def predictionPlan (u : Assignment keys) (other : Plan) (prior : Priors) :=
  windowPlan (limited u (DensePruning.probeRule u)) (pairedWindows other (predictCases u prior))

def Batched (prior : Priors) (l : Fin 3) (L : Log) (f : Front) (a : Answers)
    (xs : Wire.Opened) (T : E2[X]) (r : E2) : Prop :=
  ScalarFixed prior l L f a T r ∧
  (batchWith r (fun c => T.eval c.z.toE2 - c.y.toE2) (switchChecks l f a xs)).eval
    (Wire.draw a (start l + blocks l)).toE2 = 0

theorem scalar_unbatch {other : Plan} {prior : Priors}
    (clean : ¬ Merkle.Bad L) (hl : l ≠ 2)
    (ok : (Wire.verify Wire.decision vk c p).runLog L = some true)
    (hd : Wire.decode vk c p = some f)
    (rep : Merkle.replay L f 358 0 .empty #[] = some a)
    (u : Assignment keys) (hx : Openings L f a l xs)
    (good : DensePruning.Good (complete L u))
    (avoid : ¬ Hit (DensePruning.attempt DensePruning.source (complete L u)) 0 (rest keys L))
    (no : ¬ Hit (predictionPlan (complete L u) other prior) 0 (rest keys L))
    {W : Weight (parentLevel l)} {σ r : E2} {P : Tup E2 (rounds (parentLevel l))}
    (hp : Eligible (parentLevel l) (complete L u) L f
      (Wire.samples f a (DensePruning.seed (parentLevel l)) (rounds (parentLevel l)) (DensePruning.target (parentLevel l)) 6) W σ P)
    (msg : Message (parentLevel l) (P ∘ lanes (parentLevel l)) v)
    (bat : Batched prior l L f a xs (rowTarget l p v) r) :
    r = 0 ∧ ChecksHold (switchChecks l f a xs) (rowTarget l p v) := by
  have cover := scalar_cover other prior clean hl ok hd rep u hx good avoid hp msg bat.1
  have safe : (Wire.draw a (start l + blocks l)).toE2 ∉
      switchBad r (rowTarget l p v) (switchChecks l f a xs) := by
    intro bad
    have bound := (window_layout l hl).1
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp (verified_trace ok hd rep (start l) (by omega)).1
    have req : L[i].1 = request f a (start l) := congrArg Prod.fst he
    exact no (window_hit (fun h => clean (.inl h)) hi ok hd rep req
      (Or.inr ⟨hl,cover i hi req bad⟩))
  obtain ⟨z,checks⟩ := batch_sound safe bat.2
  exact ⟨z,fun c h => sub_eq_zero.mp (checks c h)⟩

theorem batched_wire {prior : Priors} {T : E2[X]} {x : E2} {t : FE2 × FE2}
    {k : Nat} {hi : Array FE2} {al : List FE2} {sa : Array FE2}
    (pin : ScalarFixed prior l L f a T (x - t.1.toE2))
    (eq : (batchWith x (lowTerm k hi T) (switchChecks l f a xs)).eval
      (Wire.draw a (start l + blocks l)).toE2 =
      (Wire.switchEq k (Wire.draw a (start l + blocks l)) (switchChecks l f a xs) hi al sa t).1.toE2) :
    Batched prior l L f a xs T (x - t.1.toE2) := by
  refine ⟨pin,?_⟩
  rw [(switch_values k _ _ hi al sa t).1] at eq
  have zero := sub_eq_zero.mpr eq
  rw [← eval_sub,← batch_sub] at zero
  simpa only [lowTerm,claimTerm,toE2_add',add_sub_add_right_eq_sub] using zero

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
variable {l : Fin 3} {p : Proof} {L : Log} {f : Front} {a : Answers} {v : Input}
open Wire (Opened)
open Table (rest)

def BatchedMiddle (prior : Priors) (vk c : Digest) (p : Proof) (u : Assignment keys) (L : Log)
    (f : Front) (a : Answers) (x y : Opened) (top : Input) : Prop :=
  ∃ (W : Weight 1) (σ : E2),
    CleanRun 1 u L f (middleMoves f a) (incomingMiddle f a) W σ ∧
    Batched prior 1 L f a y (rowTarget 1 p top)
      (endWeight (rounds 1) (middleMoves f a) W (fun _ => rowTarget 1 p top) -
        foldsC (rounds 1) ((wireRounds f a 1).map RndF.dec) σ) ∧
    ∀ P, Eligible 1 u L f (incomingMiddle f a) W σ P →
      ∃ mid, Message 1 (P ∘ lanes 1) mid ∧
        ∃ (B : Tup E2 (rounds 0) → Prop) (V : Tup E2 0 → E2) (τ : E2),
          ChartInvariant 0 u L f a B V τ ∧
          Batched prior 0 L f a x (rowTarget 0 p mid) (V (fun _ => rowTarget 0 p mid) - τ) ∧
          ∀ T, DegLE (Samples.degree 0) T → ¬ B T → PublicLanes vk c p (T ∘ lanes 0)

def BatchedUpper (prior : Priors) (vk c : Digest) (p : Proof) (u : Assignment keys) (L : Log)
    (f : Front) (a : Answers) (x y : Opened) : Prop :=
  ∀ b, Wire.front f a = some b →
    let s := Wire.finalState f a x y b
    ∃ W : Weight 2,
      CleanRun 2 u L f (lastMoves f a) (incomingTop f a) W s.1.toE2 ∧
      endWeight (rounds 2) (lastMoves f a) W (fun _ => rowTarget 2 p (fun _ _ => 0)) = s.2.toE2 ∧
      ∀ P, Eligible 2 u L f (incomingTop f a) W s.1.toE2 P →
        ∃ top, Message 2 (P ∘ lanes 2) top ∧ BatchedMiddle prior vk c p u L f a x y top

theorem unbatch_chain {prior : Priors} {other : Plan} {vk c : Digest} {x y : Opened}
    (clean : ¬ Merkle.Bad L)
    (ok : (Wire.verify Wire.decision vk c p).runLog L = some true)
    (hd : Wire.decode vk c p = some f)
    (rep : Merkle.replay L f 358 0 .empty #[] = some a)
    (u : Assignment keys) (hx : Openings L f a 0 x) (hy : Openings L f a 1 y)
    (good : DensePruning.Good (complete L u))
    (avoid : ¬ Hit (DensePruning.attempt DensePruning.source (complete L u)) 0 (rest keys L))
    (no : ¬ Hit (predictionPlan (complete L u) other prior) 0 (rest keys L))
    (glue : BatchedUpper prior vk c p (complete L u) L f a x y) :
    UpperGlue vk c p (complete L u) L f a x y := by
  intro b hb
  obtain ⟨W,run,eq,out⟩ := glue b hb
  refine ⟨W,run,eq,?_⟩
  intro P hp
  obtain ⟨top,msg,V,σ,run',bat,out'⟩ := out P hp
  obtain ⟨z,checks⟩ := scalar_unbatch clean (by decide : (1 : Fin 3) ≠ 2) ok hd rep u hy
    good avoid no hp msg bat
  refine ⟨top,msg,checks,V,σ,run',sub_eq_zero.mp z,?_⟩
  intro Q hq
  obtain ⟨mid,msg',B,A,τ,inv,bat',rel⟩ := out' Q hq
  obtain ⟨z',checks'⟩ := scalar_unbatch clean (by decide : (0 : Fin 3) ≠ 2) ok hd rep u hx
    good avoid no hq msg' bat'
  exact ⟨mid,msg',checks',B,A,τ,inv,sub_eq_zero.mp z',rel⟩

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open Wire (Answers Front Opened)
open Table (Assignment complete rest)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

/-- On a clean accepted replay the same opening windows certify both
row sampling and the random linear combination used to change layers. -/
theorem prediction_coverage {vk c : Digest} {p : Proof} {f : Front} {a : Answers}
    {L : Log} {prior : Priors} {other : Plan} (u : Assignment keys)
    (clean : ¬ Merkle.Bad L)
    (ok : (Wire.verify Wire.decision vk c p).runLog L = some true)
    (hd : Wire.decode vk c p = some f)
    (rep : Merkle.replay L f 358 0 .empty #[] = some a)
    (good : DensePruning.Good (complete L u))
    (avoid : ¬ Hit (DensePruning.attempt DensePruning.source (complete L u)) 0 (rest keys L))
    (bat : ∀ x y z, Wire.decision f a x y z = true →
      Openings L f a 0 x → Openings L f a 1 y → Openings L f a 2 z →
      BatchedUpper prior vk c p (complete L u) L f a x y)
    (event : Escape (restricted (limited (complete L u) (DensePruning.probeRule (complete L u)))) L ∨
      DensePruning.GlueFailure vk c p (complete L u) L f a) :
    Hit (predictionPlan (complete L u) other prior) 0 (rest keys L) := by
  rcases event with op | ⟨x,y,z,dec,hx,hy,hz,miss⟩
  · exact escape_window _ op
  · by_contra no
    exact miss (unbatch_chain clean ok hd rep u hx hy good avoid no (bat x y z dec hx hy hz))

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open LeanVM.Parameters RecursionFast Lvm.FS Lvm.FS.Scheme Lvm.Bip
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section
open Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB Lvm6.BipBridge Lvm6.Cert

/-- Check the legacy scheme with its own cap table. The combined reference
scheme uses the cap table of the union of both formats. -/
private theorem legacy_segments :
    (segLensOp (V.capOfL P17.levs) (V.widths (sched6 P17)) 0
      (opsOf P17.levs (sched6 P17))).all (fun n => decide (qTagLen n = 3)) = true := by
  rw [opsOf_P17, sched6_P17_eq]
  decide +kernel

/-- The legacy seed and every reachable sample request use the full digest
bucket, including continuations with no message bytes. -/
theorem legacy_noMerkleFS (hg : V.guard6 = true) (vk : Digest) :
    NoMerkleFS (legacyScheme hg vk) (fun _ => .tag228) := by
  let S := legacyScheme hg vk
  have init : ∀ x, ValidStmt S x → ∃ os ws,
      Follows (S.P x) os ∧
      (∀ k, (S.atS x).rw k = ws.getD k 8) ∧
      (segLensOp (S.atS x).capOf ws 0 os).all (fun n => decide (qTagLen n = 3)) = true := by
    intro x _
    exact ⟨opsOf P17.levs (sched6 P17), V.widths (sched6 P17),
      prog6_sched _ (V.phasesFollow6 V.base6 hg) vk x, fun _ => rfl, legacy_segments⟩
  intro L q htag
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨x, ⟨π, body, hdr⟩, _, r, a, _, rfl, _⟩
    have len : x.length = 824 := hdr6_length hdr
    have size : (S.seedQ a x).size = 856 := by
      rw [Scheme.seedQ_size]
      change 32 + x.length = 856
      rw [len]
    apply htag
    change qTagLen (S.seedQ a x).size = 3
    rw [size] <;> decide
  · rintro ⟨i, I, msg, k, hs, hb, caps, node, ⟨qi, ai, _, rfl⟩, _, steps⟩
    obtain ⟨os, ws, follows, widths, tags⟩ :=
      isNodeP17_follow_seg S (fun _ => .tag228) init node
    obtain ⟨os', ws', buf, follows', _, len, seg⟩ :=
      steps_follow_seg (S.atS I.x) (wordOfP17 S L) steps os ws 0 follows widths
    simp only [List.length_nil, Nat.add_zero, Nat.zero_add] at len
    obtain ⟨head, _⟩ := follows'
    cases os' with
    | nil => simp at head
    | cons o tail =>
      have ho : o = .smp := by simpa using head
      subst o
      rw [← seg] at tags
      simp only [segLensOp, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at tags
      have size : (toQ (ai.toList ++ msg)).size = 32 + msg.length := by simp [size_toQ]
      apply htag
      unfold qTag
      rw [size, ← len]
      exact tags.1
  · rintro ⟨x, _, hm, _⟩
    cases hm
  · rintro ⟨i, I, msg, k, hs, caps, jcs, node, _⟩
    have hm := (isNodeMchg_mode node).2
    cases hm

variable {hg : V.guard6 = true} {vk : Digest} {L : Log} {q : ByteArray}

theorem legacy_active_shape
    (h : p17Active (legacyScheme hg vk) (fun _ => .tag228) L q) :
    qTag q ≠ 0 ∧ q.size ≠ 64 := by
  have tag : qTag q = 3 := by
    by_contra hn
    obtain ⟨noSeed, noChild, _⟩ := legacy_noMerkleFS hg vk L q hn
    exact Or.elim h noSeed noChild
  have ne : qTag q ≠ 0 := by rw [tag]; decide
  exact ⟨ne, fun eq => ne (by rw [qTag, eq, qTagLen_64])⟩

theorem legacy_seed_shape {x : (legacyScheme hg vk).Stmt}
    (h : SeedQP17 (legacyScheme hg vk) (fun _ => .tag228) L q x) :
    qTag q ≠ 0 ∧ q.size ≠ 64 :=
  legacy_active_shape (hg := hg) (vk := vk) (L := L) (Or.inl ⟨x, h⟩)

theorem legacy_child_shape {i : Nat} {I : (legacyScheme hg vk).NI} {msg : Bytes}
    {k : E → VerifierProgram Bool} {hs hb : List Ev} {caps : List CapI}
    (h : ChildQP17 (legacyScheme hg vk) (fun _ => .tag228) L q i I msg k hs hb caps) :
    qTag q ≠ 0 ∧ q.size ≠ 64 :=
  legacy_active_shape (hg := hg) (vk := vk) (L := L) (Or.inr ⟨i, I, msg, k, hs, hb, caps, h⟩)

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm.FS Lvm.X RecursionFast.PaperTheorem Finset Deferred Table
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open Lvm.Bip

theorem rate_allowance (u : Assignment keys) : Deferred.rate ≤ allowance u + 1 / 2^139 := by
  refine le_trans ?_ (full_attempt u)
  split
  · exact le_mul_of_one_le_left bot_le (by
      have h : 1 ≤ maskLimit u := by unfold maskLimit; split_ifs <;> decide
      exact_mod_cast h)
  · exact le_rfl

def sharedSlots : List Nat := ([] : List Nat)

def slotBudget (u : Assignment keys) (j : Nat) : ℝ≥0 :=
  if j ∈ sharedSlots then 1638 / 2^139 else allowance u + 1 / 2^139

def drawAllowed (vk : Digest) (L : Log) (q : ByteArray) : Prop :=
  ¬ legacyActive vk L q ∧ q.size ≠ 64 ∧
  (qTag q = 0 → (history L q).length ∈ sharedSlots)

def dispatch (vk : Digest) (P : Plan) : Plan := fun L q =>
  if drawAllowed vk L q then P L q else ⟨0,∅⟩

theorem legacy_fee_le (vk : Digest) (L : Log) (q : ByteArray) :
    legacyFee vk L q ≤ Deferred.rate := by
  by_cases h : legacyActive vk L q
  · obtain ⟨hg,ha⟩ := h
    obtain ⟨ht,hs⟩ := legacy_active_shape ha
    rw [legacyFee,ite_eq_left (show legacyActive vk L q from ⟨hg,ha⟩),
      ite_eq_right ht,ite_eq_right hs]
    rw [← NNReal.coe_le_coe] <;> push_cast [Deferred.rate] <;> norm_num
  · rw [legacyFee,ite_eq_right h]
    split_ifs <;> rw [← NNReal.coe_le_coe] <;> push_cast [Deferred.rate] <;> norm_num

theorem dispatch_fee {vk : Digest} {L : Log} {q : ByteArray} (u : Assignment keys)
    (h : drawAllowed vk L q) :
    slotBudget u (history L q).length + legacyFee vk L q ≤ allowance u + 1 / 2^139 := by
  rw [legacyFee,ite_eq_right h.1,ite_eq_right h.2.1,slotBudget]
  split
  · refine le_trans ?_ (rate_allowance u)
    split <;> rw [← NNReal.coe_le_coe] <;> push_cast [Deferred.rate] <;> norm_num
  · rename_i hn
    rw [ite_eq_right (mt h.2.2 hn)]
    simp

theorem dispatch_cost (vk : Digest) (u : Assignment keys) (P M : Plan) (r : ℝ≥0)
    (L : Log) (q : ByteArray)
    (bound : density (P L q).accept + density (M L q).accept * (logCap * r) ≤
      slotBudget u (history L q).length) :
    (density (dispatch vk P L q).accept + density (dispatch vk M L q).accept * (logCap * r)) +
      legacyFee vk L q ≤ allowance u + 1 / 2^139 := by
  by_cases h : drawAllowed vk L q
  · have eq (A : Plan) : dispatch vk A L q = A L q := by rw [dispatch,ite_eq_left h]
    rw [eq P,eq M]
    exact (add_le_add bound le_rfl).trans (dispatch_fee u h)
  · have eq (A : Plan) : dispatch vk A L q = ⟨0,∅⟩ := by rw [dispatch,ite_eq_right h]
    rw [eq P,eq M]
    simpa [density] using (legacy_fee_le vk L q).trans (rate_allowance u)

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open LeanVM.Parameters RecursionFast Lvm.FS Lvm.FS.Scheme Lvm.Bip
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section
open Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB Lvm6.BipBridge Lvm6.Cert

private theorem legacy_first_segment :
    (segLensOp (V.capOfL P17.levs) (V.widths (sched6 P17)) 0
      (opsOf P17.levs (sched6 P17))).head? = some 1056 := by
  rw [opsOf_P17, sched6_P17_eq]
  decide +kernel

/-- The legacy seed's first child absorbs the 32-digest cap in addition
to its parent digest. This fixes the request length for every statement. -/
theorem legacy_first_size {hg : V.guard6 = true} {vk : Digest} {L : Log} {q : ByteArray}
    {i : Nat} {x : (legacyScheme hg vk).Stmt} {msg : Bytes}
    {k : E → VerifierProgram Bool} {hs hb : List Ev} {caps : List CapI}
    (h : ChildQP17 (legacyScheme hg vk) (fun _ => .tag228) L q i
      ((legacyScheme hg vk).seedNI x) msg k hs hb caps) : q.size = 1056 := by
  let S := legacyScheme hg vk
  obtain ⟨_, ⟨_, ai, _, rfl⟩, _, steps⟩ := h
  have follows : Follows (S.seedNI x).st.p (opsOf P17.levs (sched6 P17)) :=
    prog6_sched _ (V.phasesFollow6 V.base6 hg) vk x
  have widths : ∀ j, (S.atS x).rw (nReads (S.seedNI x).st.h + j) =
      (V.widths (sched6 P17)).getD j 8 := by
    intro j
    rw [show (S.seedNI x).st.h = [] from rfl, Lvm.FS.nReads_nil, Nat.zero_add] <;> rfl
  obtain ⟨os, ws, buf, follows', _, len, seg⟩ :=
    steps_follow_seg (S.atS x) (wordOfP17 S L) steps _ _ 0 follows widths
  simp only [List.length_nil, Nat.add_zero, Nat.zero_add] at len
  obtain ⟨head, _⟩ := follows'
  cases os with
  | nil => simp at head
  | cons o tail =>
    have ho : o = .smp := by simpa using head
    subst o
    have first : (segLensOp (S.atS x).capOf (V.widths (sched6 P17)) 0
        (opsOf P17.levs (sched6 P17))).head? = some 1056 := legacy_first_segment
    rw [← seg] at first
    simp only [segLensOp, List.head?_cons, Option.some.injEq] at first
    have size : (toQ (ai.toList ++ msg)).size = 32 + msg.length := by simp [size_toQ]
    rw [size, ← len]
    exact first

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm.Bip
open Wire (Answers Front bytes)
open Merkle (replayLength replayWords replayOffset ReplayLayout)
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

def priorEntry (t : Log) (j : Nat) : ByteArray × Digest :=
  (t.reverse[j]?).getD default

theorem prior_entry (f : Front) (a : Answers) {j n : Nat} (lt : j < n) :
    priorEntry (past f a n) j = (request f a j,ans a j) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [priorEntry,past,List.reverse_cons]
    have len : (past f a n).reverse.length = n := by rw [List.length_reverse,past_length]
    by_cases h : j = n
    · rw [List.getElem?_append_right (by omega),len,h,Nat.sub_self]
      rfl
    · rw [List.getElem?_append_left (by omega)]
      exact ih (by omega)

theorem p17_wire_length {f : Front} (a : Answers) {n : Nat}
    (layout : ReplayLayout f) (size : f.raw.size = 14200) (lo : 0 < n) (hi : n < 358) :
    (request f a n).size = replayLength n := by
  have bound := (Merkle.replayOffset_mono (Nat.succ_le_of_lt hi)).trans layout.total
  rw [Merkle.replayOffset_succ] at bound
  rw [request,previous,ite_eq_right lo.ne',ByteArray.size_append,
    show (bytes (ans a (n-1))).size = 32 from (ans a (n-1)).size_toArray,
    layout.slices n lo hi,ByteArray.size_extract,size,layout.aligned n lo hi]
  omega

private theorem p17_checked_lengths :
    ∀ j ∈ List.range' 3 355, replayLength j ≠ 64 ∧
      (qTagLen (replayLength j) = 0 → j ∈ ([] : List Nat)) := by
  have check : ∀ t ∈ Wire.schedule.toList.drop 3, t.1 ≠ 64 ∧ qTagLen t.1 ≠ 0 := by
    decide +kernel
  intro j hj
  obtain ⟨lo,hi⟩ := List.mem_range'_1.mp hj
  have h := check _ (Merkle.schedule_mem lo hi)
  exact ⟨h.1,fun eq => (h.2 eq).elim⟩

/-- Slot two binds the Compact43 root. The four 216-byte requests are
the only later draws in the projected P17 class. -/
theorem p17_wire_shape {f : Front} (a : Answers) {n : Nat}
    (layout : ReplayLayout f) (size : f.raw.size = 14200) (lo : 3 ≤ n) (hi : n < 358) :
    (request f a n).size ≠ 64 ∧
    (qTag (request f a n) = 0 → n ∈ ([] : List Nat)) ∧
    ((past f a n).reverse[2]?).map (fun e => e.1.size) = some 80 := by
  have check := p17_checked_lengths n (List.mem_range'_1.mpr ⟨lo,hi⟩)
  rw [qTag,p17_wire_length a layout size (by omega) hi]
  refine ⟨check.1,check.2,?_⟩
  have h2 : 2 < (past f a n).reverse.length := by
    rw [List.length_reverse,past_length]
    omega
  have entry := prior_entry f a (j := 2) (n := n) (by omega)
  rw [priorEntry,List.getElem?_eq_getElem h2,Option.getD_some] at entry
  rw [List.getElem?_eq_getElem h2,entry,Option.map_some]
  change some (request f a 2).size = some 80
  exact congrArg some ((p17_wire_length (n := 2) a layout size (by decide) (by decide)).trans
    (by decide +kernel : replayLength 2 = 80))

end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm.FS Lvm.X RecursionFast.PaperTheorem Finset Deferred Table
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

structure ScheduledPlan (vk : Digest) where
  small : SmallExcess
  plan : Assignment keys → Plan
  moderate : Assignment keys → Plan
  emergency : Assignment keys → Plan
  eRate : Assignment keys → ℝ≥0
  emergencyBound : ∀ u, ¬ crowded u → DensePruning.Good u → ∀ R q,
    density (emergency u R q).accept ≤ eRate u
  bound : ∀ u, ¬ crowded u → DensePruning.Good u → ∀ (R : Log) (q : ByteArray),
    density (plan u R q).accept + density (moderate u R q).accept * (logCap * eRate u) ≤
      slotBudget u (history R q).length
  covers : ∀ (y : Digest × Proof) L u, Failure vk y.1 y.2 L (projected L u) →
    Wire.tag y.2 = true →
    ¬ crowded (complete L u) → DensePruning.Good (complete L u) →
    Paired (dispatch vk (plan (complete L u))) (dispatch vk (moderate (complete L u))) (emergency (complete L u)) 0 (rest keys L) ∨ Hit (DensePruning.attempt DensePruning.source (complete L u)) 0 (rest keys L)

private theorem join_fee {a b c d e : ℝ≥0} (h : a + c ≤ d) (k : b ≤ e + c) : a + b ≤ e + d := by
  refine (add_le_add le_rfl k).trans ?_
  rw [add_left_comm]
  exact add_le_add le_rfl h

set_option linter.constructorNameAsVariable false in
def shared_of_scheduled {vk : Digest} (J : ScheduledPlan vk) : SharedPlan vk where
  small := J.small
  plan := fun u => dispatch vk (J.plan u)
  moderate := fun u => dispatch vk (J.moderate u)
  emergency := J.emergency
  eRate := J.eRate
  emergencyBound := J.emergencyBound
  covers := J.covers
  bound := by
    intro u hc hp L q hl hsmall hq
    have hcst := dispatch_cost vk u (J.plan u) (J.moderate u) (J.eRate u) L q (J.bound u hc hp L q)
    have hd := @legacy_drift vk L q hl
    refine join_fee hcst ?_
    revert hq hsmall
    exact hd

theorem certificate_of_scheduled (plans : ∀ vk, Nonempty (ScheduledPlan vk)) :
    CertificateR XB.declared6B Wire.balanced :=
  certificate_of_shared (fun vk => (plans vk).map shared_of_scheduled)

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open LeanVM.Parameters RecursionFast Lvm.FS Lvm.FS.Scheme Lvm.Bip Lvm.X
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

def LegacyFirstSize (vk : Digest) : Prop :=
  ∀ (hg : V.guard6 = true) (R : Log) (q : ByteArray) (i : ℕ) (x : (legacyScheme hg vk).Stmt)
    (msg : Bytes) (k : E → VerifierProgram Bool) (hs hb : List Ev) (caps : List CapI),
    ChildQP17 (legacyScheme hg vk) (fun _ => .tag228) R q i
      ((legacyScheme hg vk).seedNI x) msg k hs hb caps → q.size ≠ 80

private theorem p17_state_in (d : Digest) (msg : Bytes) (cap : 32 + msg.length ≤ queryCap) :
    stateIn (toQ (d.toList ++ msg)) = some d := by
  have sz : (toQ (d.toList ++ msg)).size = 32 + msg.length := by simp
  rw [stateIn, ite_eq_left ⟨by omega, sz.trans_le cap⟩]
  refine congrArg some (Vector.ext fun i hi => ?_)
  simp only [toQ, List.toList_toArray, Vector.getElem_ofFn]
  rw [List.getD_eq_getElem _ _ (by simp <;> omega), List.getElem_append_left (by simp <;> omega),
    Vector.getElem_toList]

private theorem p17_node_history {vk : Digest} (first : LegacyFirstSize vk)
    {hg : V.guard6 = true} {R : Log} {j : ℕ} {I : (legacyScheme hg vk).NI}
    (node : IsNodeP17 (legacyScheme hg vk) (fun _ => .tag228) R j I) :
    ∃ (q : ByteArray) (d : Digest) (t : Log), R[j]? = some (q,d) ∧ History R q t ∧
      ((t.length = 1 ∧ ∃ x, I = (legacyScheme hg vk).seedNI x) ∨
       (2 ≤ t.length ∧ ∀ e, ((q,d)::t).reverse[2]? = some e → e.1.size ≠ 80)) := by
  induction node with
  | @seed r j a₀ st x _ _ _ h0 hj cap =>
    refine ⟨_,_,[(Wire.seed,a₀)],hj,?_,Or.inl ⟨rfl,x,rfl⟩⟩
    exact .next (p17_state_in a₀ _ cap) (List.mem_of_getElem? h0) .seed
  | @child i j I qi ai a msg k hs hb caps parent _ hi hj cap steps ih =>
    obtain ⟨p,d,t,entry,hist,kind⟩ := ih
    obtain ⟨ep,ed⟩ := Prod.mk.inj (Option.some.inj (entry.symm.trans hi))
    subst qi
    subst ai
    refine ⟨_,_,(p,d)::t,hj,.next (p17_state_in d msg cap) (List.mem_of_getElem? hi) hist,
      Or.inr ?_⟩
    rcases kind with ⟨len,x,hx⟩ | ⟨len,old⟩
    · refine ⟨by simp [len],?_⟩
      intro e he
      rw [List.reverse_cons,List.getElem?_append_right (by simp [len])] at he
      simp only [List.length_reverse,List.length_cons,len] at he
      have eq : (toQ (d.toList ++ msg),a) = e := Option.some.inj he
      subst e
      apply first hg R _ i x msg k hs hb caps
      rw [← hx]
      exact ⟨parent,⟨p,d,hi,rfl⟩,cap,steps⟩
    · refine ⟨by simp only [List.length_cons]; omega,?_⟩
      intro e he
      rw [List.reverse_cons,List.getElem?_append_left (by
        rw [List.length_reverse,List.length_cons]; omega)] at he
      exact old e he

/-- Slot two is the first child of the header. Uniqueness of the history
identifies this slot even if the request has many possible descriptions. -/
theorem legacy_history {vk : Digest} (first : LegacyFirstSize vk)
    {R t : Log} {q : ByteArray} (active : legacyActive vk R q) (clean : ¬ FullBad R)
    (hist : History R q t) (len : 3 ≤ t.length) :
    (t.reverse[2]'(by rw [List.length_reverse]; omega)).1.size ≠ 80 := by
  have nodup := nodup_snd_of_not_fullBad clean
  obtain ⟨hg,active⟩ := active
  rcases active with ⟨x,_,_,r,d,h0,rfl,cap⟩ | ⟨i,I,msg,k,hs,hb,caps,node,⟨p,d,hi,rfl⟩,cap,_⟩
  · have eq := History.unique nodup hist
      (.next (p17_state_in d _ cap) (List.mem_of_getElem? h0) .seed)
    rw [eq] at len
    simp at len
  · obtain ⟨p',d',t',entry,prev,kind⟩ := p17_node_history first node
    obtain ⟨ep,ed⟩ := Prod.mk.inj (Option.some.inj (hi.symm.trans entry))
    subst p'
    subst d'
    have eq := History.unique nodup hist
      (.next (p17_state_in d msg cap) (List.mem_of_getElem? hi) prev)
    subst t
    rcases kind with ⟨short,_⟩ | ⟨_,ok⟩
    · simp [short] at len
    · exact ok _ (List.getElem?_eq_getElem (by rw [List.length_reverse]; omega))

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open LeanVM.Parameters RecursionFast Lvm.FS Lvm.FS.Scheme Lvm.Bip Lvm.X
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open Wire (Answers Front)

theorem legacy_first (vk : Digest) : LegacyFirstSize vk := by
  intro hg R q i x msg k hs hb caps h
  rw [legacy_first_size h]
  decide

theorem dispatch_trace (vk : Digest) (P : Plan) {f : Front} {a : Answers} {n : Nat}
    (layout : Merkle.ReplayLayout f) (size : f.raw.size = 14200)
    (lo : 3 ≤ n) (hi : n < 358) {R : Log} (clean : ¬ FullBad R)
    (hist : history R (request f a n) = past f a n) :
    dispatch vk P R (request f a n) = P R (request f a n) := by
  obtain ⟨sz,tag,two⟩ := p17_wire_shape a layout size lo hi
  rw [dispatch,ite_eq_left]
  refine ⟨?_,sz,?_⟩
  · intro active
    have hh : History R (request f a n) (past f a n) := by
      unfold history at hist
      split at hist
      · rename_i h
        rw [← hist]
        exact h.choose_spec
      · have len := congrArg List.length hist
        rw [past_length,List.length_nil] at len
        omega
    have len : 3 ≤ (past f a n).length := by rwa [past_length]
    have ne := legacy_history (legacy_first vk) active clean hh len
    rw [List.getElem?_eq_getElem (by rw [List.length_reverse]; omega),Option.map_some] at two
    exact ne (Option.some.inj two)
  · rw [hist,past_length]
    exact tag

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive.DensePruning
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X LeanVM.Parameters Finset LatePoint Deferred
open Samples (Position)
open Table (Assignment)
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
set_option exponentiation.threshold 300
noncomputable section

def markedSet (l : Fin 3) : Finset (Block l []) :=
  univ.filter fun z => MarkedFamily (emptyPoints l z)

def MarkedBound : Prop := ∀ l : Fin 3, (markedSet l).card * 2^256 ≤ Fintype.card (Block l [])

theorem marked_count (L : Log) (a : Finset (Block 0 L)) (b : Finset (Block 1 L))
    (c : Finset (Block 2 L))
    (ha : a.card * 2^256 ≤ Fintype.card (Block 0 L))
    (hb : b.card * 2^256 ≤ Fintype.card (Block 1 L))
    (hc : c.card * 2^256 ≤ Fintype.card (Block 2 L)) :
    (three L a b c).card * 2^256 ≤ 3 * Fintype.card (Completion L) := by
  unfold three
  refine le_trans (Nat.mul_le_mul_right _ ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))) ?_
  simp only [card_product,card_univ,Fintype.card_prod,Nat.add_mul]
  have z := Nat.mul_le_mul_right (Fintype.card (Block 1 L) * Fintype.card (Block 2 L)) ha
  have o := Nat.mul_le_mul_right (Fintype.card (Block 0 L) * Fintype.card (Block 2 L)) hb
  have t := Nat.mul_le_mul_right (Fintype.card (Block 0 L) * Fintype.card (Block 1 L)) hc
  convert Nat.add_le_add (Nat.add_le_add z o) t using 1 <;> ring

theorem marked_rare {α : Type} [Fintype α] [Nonempty α] [DecidableEq α] (s : Finset α)
    (h : s.card * 2^256 ≤ 3 * Fintype.card α) :
    (∑ z, if z ∈ s then (1:ℝ≥0) else 0) / Fintype.card α ≤ 3 / 2^256 := by
  have hq : (0 : ℝ≥0) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,filter_mem_eq_inter,univ_inter,
    div_le_div_iff₀ hq (by positivity)]
  exact_mod_cast h

theorem projected_marked (L : Log) (s : Finset (Completion L))
    (h : s.card * 2^256 ≤ 3 * Fintype.card (Completion L)) :
    (∑ u : Assignment keys, if projected L u ∈ s then (1:ℝ≥0) else 0) ≤
      Fintype.card (Assignment keys) * (3 / 2^256) := by
  have hp : (0 : ℝ≥0) < Fintype.card (Assignment keys) := by exact_mod_cast Fintype.card_pos
  rw [mul_comm,← div_le_iff₀ hp]
  have hh := uniform_projection L (fun z => if z ∈ s then 1 else 0)
  exact hh.le.trans (marked_rare s h)

theorem indicator_union {P Q : Prop} [Decidable P] [Decidable Q] (h : P ∨ Q) :
    (1 : ℝ≥0) ≤ (if P then 1 else 0) + (if Q then 1 else 0) := by
  rcases h with hp|hq
  · rw [ite_eq_left hp]; exact le_add_of_nonneg_right bot_le
  · rw [ite_eq_left hq]; exact le_add_of_nonneg_left bot_le

def tooMany (u : Assignment keys) := ∃ l, MarkedFamily (point l u)

theorem split_domain :
    (∑ u : Assignment keys, if Good u then (0:ℝ≥0) else 1) ≤
      (∑ u : Assignment keys, if crowded u then (1:ℝ≥0) else 0) +
      (∑ u : Assignment keys, if tooMany u then (1:ℝ≥0) else 0) := by
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro u _
  by_cases hg : Good u
  · rw [ite_eq_left hg]; exact bot_le
  rw [ite_eq_right hg]
  exact indicator_union (P := crowded u) (Q := tooMany u) (not_good hg)

theorem marked_indicator {A : Type} (x : A) (s : Finset A) [Decidable (x ∈ s)]
    (h : x ∈ s) : (1:ℝ≥0) ≤ if x ∈ s then 1 else 0 := by simp [h]

set_option linter.constructorNameAsVariable false in
theorem bad_domain (bound : MarkedBound) :
    (∑ u : Assignment keys, if Good u then (0:ℝ≥0) else 1) ≤
      Fintype.card (Assignment keys) * (slack + 3 / 2^256) := by
  let s := three [] (markedSet 0) (markedSet 1) (markedSet 2)
  have hc := marked_count [] _ _ _ (bound 0) (bound 1) (bound 2)
  rw [mul_add]
  refine split_domain.trans (add_le_add crowded_bound (le_trans ?_ (projected_marked [] s hc)))
  apply sum_le_sum
  intro u _
  split
  next h =>
    unfold tooMany at h
    obtain ⟨l,hl⟩ := h
    rw [← point_empty l u] at hl
    have hm : projected [] u ∈ s := by
      simp only [s,three,markedSet,mem_union,mem_product,mem_univ,mem_filter,true_and,and_true]
      fin_cases l
      · exact .inl (.inl hl)
      · exact .inl (.inr hl)
      · exact .inr hl
    generalize s = F at hm ⊢
    exact marked_indicator _ F hm
  next => exact bot_le

open Table (complete rest frozen total coupling)

def pruningLoss (L : Log) : ℝ≥0 :=
  (∑ u : Assignment keys, if ¬ Good (complete L u) ∨ Ambiguity (complete L u) L
    then (1:ℝ≥0) else 0) / Fintype.card (Assignment keys)

/-- Domain failures are charged once for the completed public table. Only
the adaptive probe retries are multiplied by the number of oracle calls. -/
theorem pruning_bound {α : Type} (bound : MarkedBound) (p : OProg α) (N : Nat)
    (queries : ∀ H, (p.queries H).length ≤ N) :
    payoff (fun _ L => pruningLoss L) p [] ≤ N * ((1 : ℝ≥0) / 2^168) + (slack + 3 / 2^256) := by
  let B := fun u (_ : α) R => ¬ Good u ∨ Hit (attempt source u) 0 R
  have per (u : Assignment keys) : prob (B u) (frozen u p) [] ≤
      N * ((1 : ℝ≥0) / 2^168) + (if Good u then (0:ℝ≥0) else 1) := by
    by_cases h : Good u
    · rw [ite_eq_left h,add_zero]
      refine le_trans (prob_mono (B' := fun _ R => Hit (attempt source u) 0 R)
        (fun _ _ hc => Or.resolve_left hc (not_not.mpr h)) _ _) ?_
      exact retry_bound _ _ (rate source u) _ N []
        (fun H _ => (Table.frozen_queries u H p).trans (queries _))
    · rw [ite_eq_right h]
      exact (prob_le_one _ _ _).trans (le_add_of_nonneg_left bot_le)
  have hp : 0 < (Fintype.card (Assignment keys) : ℝ≥0) := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left _ hp
  refine le_trans (scale_mono _ (total B) _ ?_ p []) ?_
  · intro x L
    dsimp only [pruningLoss,total]
    rw [mul_comm,div_mul_cancel₀ _ hp.ne']
    apply sum_le_sum
    intro u _
    split
    next h =>
      have hit : B (complete L u) x (rest keys L) := h.imp_right ambiguity_hit
      exact le_of_eq (ite_eq_left hit).symm
    next => exact bot_le
  · rw [coupling]
    have eq (u : Assignment keys) : complete [] u = u := by funext i; rfl
    simp only [eq,rest,List.filter_nil]
    refine le_trans (sum_le_sum (fun u _ => per u)) ?_
    rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_add (Fintype.card (Assignment keys) : ℝ≥0)]
    exact add_le_add (le_refl _) (bad_domain bound)

end
end Lvm6.Balanced.Adaptive.DensePruning

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm.FS Lvm.X RecursionFast.PaperTheorem Finset
open Table (rest Assignment complete frozen total)
open OpeningDraw (start)
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
set_option exponentiation.threshold 300
noncomputable section
open Lvm Lvm.T Lvm6.X Lvm6.CompactB LeanVM.Parameters
open Lvm6.Balanced.Wire

theorem small_of_marked (bound : DensePruning.MarkedBound) : SmallExcess := by
  refine le_trans ?_ ((DensePruning.bad_domain bound).trans ?_)
  · refine sum_le_sum fun u _ => ?_
    by_cases h : DensePruning.Good u
    · simp [excess,h]
    · rw [ite_eq_right h]
      split <;> simp
  · apply mul_le_mul_of_nonneg_left _ bot_le
    norm_num [Deferred.slack]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    norm_num

/-- All other bad events sharing a query must fit in these two branches.
At an opening draw only the reserved glue allowance is available. -/
def ResidualRates (u : Assignment keys) (P : SidePlan) : Prop :=
  ∀ R q, let t := history R q
         let l := level t.length
         (t.length = start l → Deferred.density (P.extra l R q) ≤ extraRate u l) ∧
         (t.length ≠ start l → Deferred.density (P.other R q).accept ≤ allowance u + 1 / 2^139)

theorem residual_rates (u : Assignment keys) (P : SidePlan) (h : ResidualRates u P)
    (R : Log) (q : ByteArray) :
    Deferred.density (mixed (limited u (DensePruning.probeRule u)) P R q).accept ≤
      allowance u + 1 / 2^139 := by
  unfold mixed
  dsimp only
  by_cases eq : (history R q).length = start (level (history R q).length)
  · rw [ite_eq_left eq]
    exact (union_rate u _ _ _ (limited_size u _ _ _ _ _) ((h R q).1 eq)).trans
      (le_add_of_nonneg_right bot_le)
  · rw [ite_eq_right eq]
    exact (h R q).2 eq

structure ResidualPlan (vk : Digest) where
  attempts : Assignment keys → SidePlan
  rates : ∀ u, DensePruning.Good u → ResidualRates u (attempts u)
  glue : ∀ (c : Digest) (p : Proof) (L : Log) (f : Front) (a : Answers) (u : Assignment keys),
    ¬ Merkle.Bad L → isS p = true → tag p = true → 12082 ≤ p.size → p.size ≤ 50674 →
    digest p 67 = vk → highGuard p = true → (verify decision vk c p).runLog L = some true →
    decode vk c p = some f → Merkle.replay L f 358 0 .empty #[] = some a → a.size = 358 →
    let t := complete L u
    DensePruning.Good t →
    ¬ ScheduledHit (limited t (DensePruning.probeRule t)) (rest keys L) →
    ¬ Hit (DensePruning.attempt DensePruning.source t) 0 (rest keys L) →
    DensePruning.GlueFailure vk c p t L f a → Hit (side (attempts t)) 0 (rest keys L)
  fallback : ∀ (c : Digest) (p : Proof) (L : Log) (u : Assignment keys),
    ¬ Merkle.Bad L → isS p = true → tag p = false → p.size = pz6F →
    (Cert.VSc6 vk c p).runLog L = some true →
    ¬ (∃ w, FallbackE balancedRecovery c p L = some w ∧ Rel (probe.acc vk) c w) →
    DensePruning.Good (complete L u) → Hit (side (attempts (complete L u))) 0 (rest keys L)

def seed_of_residual {vk : Digest} (bound : DensePruning.MarkedBound) (P : ResidualPlan vk) :
    SeedPlan vk := by
  refine ⟨small_of_marked bound,fun t => mixed (limited t (DensePruning.probeRule t)) (P.attempts t),
    fun t _ good => residual_rates t _ (P.rates t good),?_⟩
  rintro ⟨c,p⟩ L u ⟨clean,hs,h⟩ sparse good
  let t := complete L u
  by_cases hit : Hit (DensePruning.attempt DensePruning.source t) 0 (rest keys L)
  · exact Or.inr hit
  apply Or.inl
  by_cases op : ScheduledHit (limited t (DensePruning.probeRule t)) (rest keys L)
  · exact scheduled_mixed _ op
  apply side_mixed
  rcases h with ⟨tagged,lo,hi,key,guard,ok,f,a,hd,rep,len,miss⟩ | ⟨tagged,len,ok,miss⟩
  · apply P.glue c p L f a u clean hs tagged lo hi key guard ok hd rep len good op hit
    by_contra ng
    have uniq : (L.map Prod.snd).Nodup := of_not_not fun h => clean (.inl (.inr (.inl h)))
    obtain ⟨x,y,z,dec,hx,hy,hz⟩ := accepted_openings uniq hd rep ok
    have upper : UpperGlue vk c p t L f a x y := of_not_not fun bad => ng ⟨x,y,z,dec,hx,hy,hz,bad⟩
    have chain := chain_of_glue clean ok hd rep u good hit dec hx hy upper
    exact miss (evidence_of_chain clean ok hd rep u sparse (DensePruning.probeRule t) op chain)
  · exact P.fallback c p L u clean hs tagged len ok miss good

theorem certificate_of_residual (bound : DensePruning.MarkedBound)
    (plans : ∀ vk, Nonempty (ResidualPlan vk)) : CertificateR XB.declared6B balanced := by
  apply certificate_of_fold_bound
  apply erased_of_seed
  exact fun vk => (plans vk).map (seed_of_residual bound)

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm.FS Lvm.X RecursionFast.PaperTheorem Finset
open Table (rest Assignment complete)
open Deferred (density)
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section
open Lvm Lvm.T Lvm6.X Lvm6.CompactB LeanVM.Parameters
open Lvm6.Balanced.Wire

/-- All watched draws share a per-request budget with the fallback decoder.
The coverage obligation only concerns the tagged Compact43 branch. -/
structure DensePlan (vk : Digest) where
  plan : Assignment keys → Plan
  moderate : Assignment keys → Plan
  emergency : Assignment keys → Plan
  eRate : Assignment keys → ℝ≥0
  emergencyBound : ∀ u, DensePruning.Good u → ∀ R q,
    density (emergency u R q).accept ≤ eRate u
  rates : ∀ u, DensePruning.Good u → ∀ (R : Log) (q : ByteArray),
    density (plan u R q).accept + density (moderate u R q).accept * (logCap * eRate u) +
      legacyFee vk R q ≤ allowance u + 1 / 2^139
  covers : ∀ (c : Digest) (p : Proof) (L : Log) (f : Front) (a : Answers) (u : Assignment keys),
    ¬ Merkle.Bad L → isS p = true → tag p = true → 12082 ≤ p.size → p.size ≤ 50674 →
    digest p 67 = vk → highGuard p = true → (verify decision vk c p).runLog L = some true →
    decode vk c p = some f → Merkle.replay L f 358 0 .empty #[] = some a → a.size = 358 →
    let t := complete L u
    DensePruning.Good t → ¬ Hit (DensePruning.attempt DensePruning.source t) 0 (rest keys L) →
    Escape (restricted (limited t (DensePruning.probeRule t))) L ∨
      DensePruning.GlueFailure vk c p t L f a →
    Paired (plan t) (moderate t) (emergency t) 0 (rest keys L)

private theorem add_drift {a b c d e : ℝ≥0} (h : a + c ≤ d) (k : b ≤ e + c) :
    a + b ≤ e + d := by
  refine (add_le_add le_rfl k).trans ?_
  rw [add_left_comm]
  exact add_le_add le_rfl h

set_option linter.constructorNameAsVariable false in
def shared_of_dense {vk : Digest} (mark : DensePruning.MarkedBound) (P : DensePlan vk) :
    SharedPlan vk where
  small := small_of_marked mark
  plan := P.plan
  moderate := P.moderate
  emergency := P.emergency
  eRate := P.eRate
  emergencyBound := fun u _ => P.emergencyBound u
  bound := by
    intro u _ good R q hl low fresh
    have drift := @legacy_drift vk R q hl
    refine add_drift (P.rates u good R q) ?_
    revert fresh low
    exact drift
  covers := by
    rintro ⟨c,p⟩ L u ⟨clean,hs,h⟩ tagged sparse good
    let t := complete L u
    by_cases hit : Hit (DensePruning.attempt DensePruning.source t) 0 (rest keys L)
    · exact Or.inr hit
    rcases h with ⟨tagged',lo,hi,key,guard,ok,f,a,hd,rep,len,miss⟩ | ⟨bad,_⟩
    · apply Or.inl
      apply P.covers c p L f a u clean hs tagged' lo hi key guard ok hd rep len good hit
      by_contra ng
      obtain ⟨op,no⟩ := not_or.mp ng
      have uniq : (L.map Prod.snd).Nodup := of_not_not fun h => clean (.inl (.inr (.inl h)))
      obtain ⟨x,y,z,dec,hx,hy,hz⟩ := accepted_openings uniq hd rep ok
      have upper : UpperGlue vk c p t L f a x y := of_not_not fun bad => no ⟨x,y,z,dec,hx,hy,hz,bad⟩
      have chain := chain_of_glue clean ok hd rep u good hit dec hx hy upper
      exact miss (window_evidence_of_chain clean ok hd rep u sparse (DensePruning.probeRule t) op chain)
    · change tag p = true at tagged
      rw [tagged] at bad
      exact Bool.noConfusion bad

theorem certificate_of_dense (mark : DensePruning.MarkedBound)
    (plans : ∀ vk, Nonempty (DensePlan vk)) : CertificateR XB.declared6B balanced :=
  certificate_of_shared (fun vk => (plans vk).map (shared_of_dense mark))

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
open OpeningDraw (grind)

/-- The verifier compares the third packed word to the grinding threshold. -/
theorem grind_spare {a b : Digest} (h : grind a = grind b) :
    (spare a).1 = (spare b).1 := by
  have lane (d : Digest) : (spare d).1 = wK ((packBytes d.toList).getD 2 0) := by
    change (eOfBytes d.toList).limb 2 = _
    rw [limb_eOfBytes]
    exact (wK_packBytes6 d.toList (j := 2) (by rw [packBytes_length]; simp)).symm
  rw [lane,lane]
  apply congrArg wK
  apply BitVec.eq_of_toNat_eq
  rw [DomainLog.answer_word _ 2 (by decide),DomainLog.answer_word _ 2 (by decide)]
  exact h

def pairWindow (T : Nat) (bad : Finset (E2 × E2)) : Finset (Draw 2) :=
  univ.filter fun d => grind (d 0) < T ∧ (fieldDraw (d 0),fieldDraw (d 1)) ∈ bad

theorem pair_mem (d : Draw 2) (T : Nat) (bad : Finset (E2 × E2)) :
    d ∈ pairWindow T bad ↔ grind (d 0) < T ∧ (fieldDraw (d 0),fieldDraw (d 1)) ∈ bad := by
  simp only [pairWindow,mem_filter,mem_univ,true_and]

/-- Count a fixed bad set of field pairs together with the first answer's grind.
The second word of spare data from the first digest and all spare data from
the second are unrestricted. -/
theorem pair_count (T : Nat) (bad : Finset (E2 × E2))
    (S : Finset (Draw 2)) (unpack : ∀ d ∈ S,
      grind (d 0) < T ∧ (fieldDraw (d 0),fieldDraw (d 1)) ∈ bad) :
    S.card * (2^64 * 2^256) ≤ T * bad.card * Fintype.card (Draw 2) := by
  let enc : ↥S → ↥bad × Fin T × (Fin 8 → Fin UInt8.size) × Remainder :=
    fun d => (⟨(fieldDraw (d.val 0),fieldDraw (d.val 1)),(unpack d.val d.property).2⟩,
      ⟨grind (d.val 0),(unpack d.val d.property).1⟩,(spare (d.val 0)).2,spare (d.val 1))
  have inj : Function.Injective enc := by
    intro x y he
    have ep : (fieldDraw (x.val 0),fieldDraw (x.val 1)) =
        (fieldDraw (y.val 0),fieldDraw (y.val 1)) := congrArg (fun z => z.1.val) he
    have eg : grind (x.val 0) = grind (y.val 0) := congrArg (fun z => z.2.1.val) he
    apply Subtype.ext
    funext i
    fin_cases i
    · exact digest_inj (Prod.mk.inj ep).1
        (Prod.ext (grind_spare eg) (congrArg (fun z => z.2.2.1) he))
    · exact digest_inj (Prod.mk.inj ep).2 (congrArg (fun z => z.2.2.2) he)
  have hc := Fintype.card_le_of_injective enc inj
  have hk : Fintype.card K = 2^64 := by rw [Fintype.card_congr BF64.equivFin,Fintype.card_fin]
  simp only [Fintype.card_coe,Remainder,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_fin,hk,UInt8.size] at hc
  refine (Nat.mul_le_mul_right _ hc).trans_eq ?_
  simp only [Draw,Fintype.card_fun,Fintype.card_fin,fintype_card_digest]
  ring

theorem pair_rate (T : Nat) (bad : Finset (E2 × E2)) :
    Deferred.density (pairWindow T bad) ≤ (T / (2:ℝ≥0)^64) * (bad.card / (2:ℝ≥0)^256) := by
  rw [Deferred.density,div_mul_div_comm,div_le_div_iff₀
    (by exact_mod_cast Fintype.card_pos) (by positivity)]
  exact_mod_cast pair_count T bad (pairWindow T bad) (fun d => (pair_mem d T bad).mp)

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm.FS Lvm.X RecursionFast.PaperTheorem
open Wire (Answers Front Check)
open OpeningDraw (start grind)
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

def foldSlots : List Nat := (roundSlots 0 ++ roundSlots 1 ++ roundSlots 2).map Prod.fst

def foldThreshold (k : Nat) : Nat := (Wire.schedule[k]?.getD (0,0,0)).2.2

theorem fold_layout : ∀ k ∈ foldSlots, k+2 ≤ 358 ∧
    Merkle.replayWords (k+1) = 0 ∧ 0 < foldThreshold k := by
  decide +kernel

theorem fold_nonopening : ∀ k ∈ foldSlots, k ≠ start (level k) := by
  decide +kernel

/-- Only the first answer is ground. The second request consists exactly of
the first digest, so both answers belong to a single recorded draw. -/
theorem fold_recorded {L : Log} {f : Front} {a : Answers} {k : Nat}
    (records : ∀ j < 358, Entry L f a j) (layout : Merkle.ReplayLayout f)
    (slot : k ∈ foldSlots) :
    Recorded L (request f a k) (segment a k 2) ∧
    grind (segment a k 2 0) < foldThreshold k := by
  obtain ⟨bound,hz,pos⟩ := fold_layout k slot
  refine ⟨segment_recorded records _ _ bound ?_,?_⟩
  · intro i hi hb
    have eq : i = 1 := by omega
    subst i
    rw [layout.slices _ (by omega) (by omega),hz,Nat.mul_zero,Nat.add_zero]
    exact ByteArray.extract_eq_empty_iff.mpr (by omega)
  · exact Or.resolve_left (records k (by omega)).2 (Nat.ne_of_gt pos)

theorem verified_fold {L : Log} {vk c : Digest} {p : Proof} {f : Front} {a : Answers} {k : Nat}
    (ok : (Wire.verify Wire.decision vk c p).runLog L = some true)
    (hd : Wire.decode vk c p = some f)
    (rep : Merkle.replay L f 358 0 .empty #[] = some a)
    (slot : k ∈ foldSlots) :
    Recorded L (request f a k) (segment a k 2) ∧
    grind (segment a k 2 0) < foldThreshold k :=
  fold_recorded (verified_trace ok hd rep) (Merkle.decoded_layout hd) slot

theorem moveAt_pair (f : Front) (a : Answers) (m k count seed off : Nat) :
    (moveAt f a m k count seed off).pair =
      (fieldDraw (segment a k 2 0),fieldDraw (segment a k 2 1)) := rfl

/-- The round data, including all advice and fresh checks, is fixed by the
history and the current request before the first answer of the pair. -/
theorem View.move_data {f g : Front} {a b : Answers} {k : Nat}
    (h : View k f a g b) (m count seed off : Nat) (cs : List Check)
    (bound : seed + count*(m+1) ≤ k) :
    (moveAt f a m k count seed off).data cs = (moveAt g b m k count seed off).data cs := by
  simp only [Move.data,moveAt,h.sample_list seed m k count bound le_rfl,
    Wire.msg,h.bytes_eq (show k ≤ k from le_rfl)]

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

open Wire (Check)
variable {m n : Nat} (dom : Fin n ↪ E2)

/-- The witness is a folded tuple, with no choice of predecessor required. -/
def Pretends (Q : Wd E2 n (m+1)) (W : Tup E2 (m+1) →ₗ[E2] E2) (σ : E2)
    (A d : Nat) (B : Tup E2 (m+1) → Prop) (r : RoundData) (t : E2 × E2) (P : Tup E2 m) : Prop :=
  DegLE d P ∧ A ≤ (agree dom P (foldQ dom t.1 t.2 Q)).card ∧
  (pullT dom Q A d t.1 t.2 B P ∧ Updated (sampleAt m r.cs r.advice) t P) ∧
  foldFn W t.1 P = r.next σ t

variable (Q : Wd E2 n (m+1)) (W : Tup E2 (m+1) →ₗ[E2] E2) (σ : E2)
    (A d : Nat) (B : Tup E2 (m+1) → Prop) (r : RoundData)

theorem loss_witness {t : E2 × E2} (h : t ∈ roundLoss dom Q W σ A d B r) :
    invariant dom Q W σ (A-1) d B r.cs ∧ ∃ P, Pretends dom Q W σ A d B r t P := by
  unfold roundLoss at h
  split at h
  next hv =>
    have hh := (mem_filter.mp h).2
    simp only [Escapes,TViol,not_forall,not_not,exists_prop] at hh
    exact ⟨hv,hh⟩
  next => simp at h

theorem near_floor {S : Finset (Fin n)} {T : Tup E2 (m+1)}
    (enough : A ≤ S.card) (near : NearT dom Q d S T) :
    A - 1 ≤ (agree dom T Q).card := by
  have loss := Locate.one_more dom (S := S) (r := 0) (by simp) near
  have sub : S ⊆ (S \ agree dom T Q) ∪ agree dom T Q := by
    intro i hi
    by_cases h : i ∈ agree dom T Q
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hi,h⟩)
  have size := (card_le_card sub).trans (card_union_le _ _)
  omega

private theorem in_filter {α : Type} {s : Finset α} {p : α → Prop} {dec : DecidablePred p} {a : α}
    (h : a ∈ s ∧ p a) : a ∈ @Finset.filter α p dec s := by
  let _ := dec
  exact mem_filter.mpr h

/-- If the fixed extension fails any incoming equation, one failed equation
bounds every consistent challenge, independently of the size of the list. -/
theorem false_stack (F H : Tup E2 m) (S : Finset (E2 × E2))
    (bad : ¬ (W (joinT F H) = σ ∧ passes r.cs (joinT F H)))
    (consistent : ∀ t ∈ S, Pretends dom Q W σ A d B r t
      (fun j => H j + lin t.1 t.2 * F j)) :
    S.card ≤ 2 * Fintype.card E2 := by
  have bound := stack_le {(F,H)} (sampleAt m r.cs r.advice)
    (W ∘ₗ inlT) (W ∘ₗ inrT) σ r.u r.v r.x r.y (by
      intro p hp h
      obtain rfl := mem_singleton.mp hp
      apply bad
      constructor
      · rw [map_joinT]
        exact h.1
      · apply (incoming_iff _ r.advice _).mp
        simpa only [Incoming,joinT_false,joinT_true] using h.2)
  rw [card_singleton,one_mul] at bound
  refine le_trans (card_le_card ?_) bound
  intro t ht
  obtain ⟨_,_,⟨_,hs⟩,hc⟩ := consistent t ht
  apply in_filter
  refine ⟨mem_univ _,(F,H),mem_singleton_self _,?_,hs⟩
  unfold RoundData.next at hc
  rw [ClaimHolds,← foldClaim,← hc,foldFn_apply]
  rfl

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open Finset
set_option autoImplicit false

variable {α : Type*} [DecidableEq α]

/-- The first two challenges reconstruct a erased word. The third is
outside the challenges consistent with that word. -/
def outsideTriples (S : Finset α) (consistent : α → α → Finset α) :
    Finset (α × α × α) :=
  (S ×ˢ S ×ˢ S).filter fun t => t.1 ≠ t.2.1 ∧ t.2.2 ∉ consistent t.1 t.2.1

theorem mem_outsideTriples {S : Finset α} {consistent : α → α → Finset α}
    {a c d : α} : (a,c,d) ∈ outsideTriples S consistent ↔
      (a ∈ S ∧ c ∈ S ∧ d ∈ S) ∧ a ≠ c ∧ d ∉ consistent a c := by
  simp only [outsideTriples,mem_filter,mem_product]

theorem outside_distinct {S : Finset α} {consistent : α → α → Finset α}
    (ends : ∀ a ∈ S, ∀ c ∈ S, a ≠ c → a ∈ consistent a c ∧ c ∈ consistent a c)
    {a c d : α} (h : (a,c,d) ∈ outsideTriples S consistent) :
    a ≠ c ∧ a ≠ d ∧ c ≠ d := by
  obtain ⟨⟨ha,hc,_⟩,hne,hd⟩ := mem_outsideTriples.mp h
  obtain ⟨left,right⟩ := ends a ha c hc hne
  exact ⟨hne,fun e => hd (by rw [← e]; exact left),fun e => hd (by rw [← e]; exact right)⟩

/-- Count ordered triples without losing the two reconstructing challenges
a second time. Truncated subtraction also covers empty and singleton sets. -/
theorem triple_lower (S : Finset α) (consistent : α → α → Finset α) (b : Nat)
    (cap : ∀ a ∈ S, ∀ c ∈ S, a ≠ c → (consistent a c).card ≤ b) :
    S.card * (S.card - 1) * (S.card - b) ≤ (outsideTriples S consistent).card := by
  have count : (outsideTriples S consistent).card =
      ∑ a ∈ S, ∑ c ∈ S, (S.filter fun d => a ≠ c ∧ d ∉ consistent a c).card := by
    simp only [outsideTriples,card_filter,sum_product]
  rw [count]
  calc
    _ = ∑ _a ∈ S, (S.card - 1) * (S.card - b) := by
      rw [sum_const,smul_eq_mul,mul_assoc]
    _ ≤ _ := by
      refine sum_le_sum fun a ha => ?_
      calc
        _ = ∑ _c ∈ S.erase a, (S.card - b) := by
          rw [sum_const,smul_eq_mul,card_erase_of_mem ha]
        _ ≤ ∑ c ∈ S.erase a, (S.filter fun d => a ≠ c ∧ d ∉ consistent a c).card := by
          refine sum_le_sum fun c hc => ?_
          have ne := (ne_of_mem_erase hc).symm
          have bound := cap a ha c (mem_of_mem_erase hc) ne
          refine (Nat.sub_le_sub_left bound S.card).trans
            ((le_card_sdiff (consistent a c) S).trans (card_le_card ?_))
          intro d hd
          exact mem_filter.mpr ⟨(mem_sdiff.mp hd).1,ne,(mem_sdiff.mp hd).2⟩
        _ ≤ _ := sum_le_sum_of_subset (erase_subset a S)

end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

variable {F : Type} [Field F] {m n : Nat}

/-- A gained column was wrong in at least one original lane. -/
def gainedAt (dom : Fin n ↪ F) (Q : Wd F n (m+1)) (P G : Tup F m)
    (t : F × F) (i : Fin n) : Prop :=
  i ∈ agree dom (fun j => G j + lin t.1 t.2 * P j) (foldQ dom t.1 t.2 Q) ∧
  ∃ v, (joinT P G v).eval (dom i) ≠ Q v i

/-- Two folds gaining the same column have the same scalar at that column. -/
theorem gain_scalar {dom : Fin n ↪ F} {Q : Wd F n (m+1)} {P G : Tup F m}
    {s t : F × F} {i : Fin n}
    (hs : gainedAt dom Q P G s i) (ht : gainedAt dom Q P G t i) :
    s.1 + s.2 * dom i = t.1 + t.2 * dom i := by
  by_contra ne
  have both (u : Fin m → Bool) :
      (P u).eval (dom i) = Q (Fin.cons false u) i ∧
      (G u).eval (dom i) = Q (Fin.cons true u) i := by
    have a := (mem_agree _ _ _ _).mp hs.1 u
    have b := (mem_agree _ _ _ _).mp ht.1 u
    simp only [foldQ,eval_add,eval_mul,eval_lin] at a b
    have z : ((s.1 + s.2 * dom i) - (t.1 + t.2 * dom i)) *
        ((P u).eval (dom i) - Q (Fin.cons false u) i) = 0 := by
      linear_combination a - b
    have e := sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr ne))
    rw [e] at a
    exact ⟨e,add_right_cancel a⟩
  obtain ⟨v,hv⟩ := hs.2
  apply hv
  have orig : ∀ w, (joinT P G w).eval (dom i) = Q w i := by
    rw [forall_cube_succ]
    exact ⟨fun u => by rw [joinT_false]; exact (both u).1,
      fun u => by rw [joinT_true]; exact (both u).2⟩
  exact orig v

theorem two_gain_unique {dom : Fin n ↪ F} {Q : Wd F n (m+1)} {P G : Tup F m}
    {s t : F × F} {i j : Fin n} (ne : i ≠ j)
    (si : gainedAt dom Q P G s i) (ti : gainedAt dom Q P G t i)
    (sj : gainedAt dom Q P G s j) (tj : gainedAt dom Q P G t j) : s = t := by
  have a := gain_scalar si ti
  have b := gain_scalar sj tj
  have z : (s.2 - t.2) * (dom i - dom j) = 0 := by linear_combination a - b
  have e := sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right
    (sub_ne_zero.mpr (fun h => ne (dom.injective h))))
  rw [e] at a
  exact Prod.ext (add_right_cancel a) e

/-- For a fixed extension, two newly agreeing coordinates determine the
entire affine challenge. This counts challenges once over all lanes. -/
theorem two_mismatch_raw [Fintype F] (dom : Fin n ↪ F) (Q : Wd F n (m+1))
    (P G : Tup F m) (d : Nat) (deg : DegLE d (joinT P G)) :
    (univ.filter fun t : F × F => ¬ NearT dom Q d
      (agree dom (fun j => G j + lin t.1 t.2 * P j) (foldQ dom t.1 t.2 Q))
      (joinT P G)).card ≤ n*n := by
  let S := univ.filter fun t : F × F => ¬ NearT dom Q d
    (agree dom (fun j => G j + lin t.1 t.2 * P j) (foldQ dom t.1 t.2 Q))
    (joinT P G)
  have pick (t : ↥S) : ∃ ij : Fin n × Fin n, ij.1 ≠ ij.2 ∧
      gainedAt dom Q P G t.val ij.1 ∧ gainedAt dom Q P G t.val ij.2 := by
    by_contra h
    apply (mem_filter.mp t.property).2
    refine ⟨deg,card_le_one.mpr ?_⟩
    intro i hi j hj
    by_contra ne
    exact h ⟨(i,j),ne,mem_filter.mp hi,mem_filter.mp hj⟩
  choose pair hp using pick
  have inj : Function.Injective pair := by
    intro s t e
    have hs := hp s
    rw [e] at hs
    exact Subtype.ext (two_gain_unique hs.1 hs.2.1 (hp t).2.1 hs.2.2 (hp t).2.2)
  simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin,S] using
    Fintype.card_le_of_injective pair inj

theorem two_mismatch (dom : Fin n ↪ E2) (Q : Wd E2 n (m+1)) (P G : Tup E2 m)
    (d : Nat) (deg : DegLE d (joinT P G)) (size : n*n ≤ 2 * Fintype.card E2) :
    (univ.filter fun t : E2 × E2 => ¬ NearT dom Q d
      (agree dom (fun j => G j + lin t.1 t.2 * P j) (foldQ dom t.1 t.2 Q))
      (joinT P G)).card ≤ 2 * Fintype.card E2 :=
  (two_mismatch_raw dom Q P G d deg).trans size

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
noncomputable section

variable {m n : Nat}

/-- More than q challenges force a common extension. Two equal second
coordinates recover the first half F. Two equal first coordinates recover
the evaluations of X F, so subtracting both contributions preserves the
degree bound on the other half. No extension is needed off G. -/
theorem partial_extension (dom : Fin n ↪ E2) (U : Wd E2 n (m+1))
    (G : Finset (Fin n)) (d : Nat) (S : Finset (E2 × E2))
    (size : Fintype.card E2 < S.card)
    (fits : ∀ t ∈ S, ∃ P : Tup E2 m, DegLE d P ∧ G ⊆ agree dom P (foldQ dom t.1 t.2 U)) :
    ∃ F H : Tup E2 m, DegLE d (joinT F H) ∧ G ⊆ agree dom (joinT F H) U := by
  have large : (univ : Finset E2).card < S.card := by rwa [card_univ]
  obtain ⟨a,ha,b,hb,ab,same⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to large (f := Prod.snd) (fun _ _ => mem_univ _)
  obtain ⟨c,hc,e,he,ce,equal⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to large (f := Prod.fst) (fun _ _ => mem_univ _)
  have da : a.1 - b.1 ≠ 0 := sub_ne_zero.mpr (fun h => ab (Prod.ext h same))
  have dc : c.2 - e.2 ≠ 0 := sub_ne_zero.mpr (fun h => ce (Prod.ext equal h))
  obtain ⟨A,hA,hag⟩ := fits a ha
  obtain ⟨B,hB,hbg⟩ := fits b hb
  obtain ⟨D,hD,hdg⟩ := fits c hc
  obtain ⟨R,hR,hrg⟩ := fits e he
  let F : Tup E2 m := fun j => C ((a.1 - b.1)⁻¹) * (A j - B j)
  let Y : Tup E2 m := fun j => C ((c.2 - e.2)⁻¹) * (D j - R j)
  let H : Tup E2 m := fun j => A j - C a.1 * F j - C a.2 * Y j
  have fd : DegLE d F := fun j => (natDegree_C_mul_le _ _).trans
    ((natDegree_sub_le _ _).trans (max_le (hA j) (hB j)))
  have yd : DegLE d Y := fun j => (natDegree_C_mul_le _ _).trans
    ((natDegree_sub_le _ _).trans (max_le (hD j) (hR j)))
  have hd : DegLE d H := fun j => (natDegree_sub_le _ _).trans
    (max_le ((natDegree_sub_le _ _).trans
      (max_le (hA j) ((natDegree_C_mul_le _ _).trans (fd j))))
      ((natDegree_C_mul_le _ _).trans (yd j)))
  refine ⟨F,H,degLE_joinT fd hd,?_⟩
  intro i hi
  have ea := (mem_agree _ _ _ _).mp (hag hi)
  have eb := (mem_agree _ _ _ _).mp (hbg hi)
  have ed := (mem_agree _ _ _ _).mp (hdg hi)
  have er := (mem_agree _ _ _ _).mp (hrg hi)
  have ff (j : Fin m → Bool) : (F j).eval (dom i) = U (Fin.cons false j) i := by
    simp only [F,eval_mul,eval_C,eval_sub,ea,eb,foldQ,same]
    rw [show (U (Fin.cons true j) i + (a.1 + b.2 * dom i) * U (Fin.cons false j) i) -
      (U (Fin.cons true j) i + (b.1 + b.2 * dom i) * U (Fin.cons false j) i) =
      (a.1 - b.1) * U (Fin.cons false j) i by ring,← mul_assoc,inv_mul_cancel₀ da,one_mul]
  have yy (j : Fin m → Bool) : (Y j).eval (dom i) = dom i * U (Fin.cons false j) i := by
    simp only [Y,eval_mul,eval_C,eval_sub,ed,er,foldQ,equal]
    rw [show (U (Fin.cons true j) i + (e.1 + c.2 * dom i) * U (Fin.cons false j) i) -
      (U (Fin.cons true j) i + (e.1 + e.2 * dom i) * U (Fin.cons false j) i) =
      (c.2 - e.2) * (dom i * U (Fin.cons false j) i) by ring,← mul_assoc,inv_mul_cancel₀ dc,one_mul]
  rw [agree_joinT,mem_inter,mem_agree,mem_agree]
  refine ⟨ff,?_⟩
  intro j
  simp only [H,eval_sub,eval_mul,eval_C,ea,foldQ,ff,yy]
  ring

/-- Agreement on d+2 columns identifies the whole folded tuple, including
the extra degree introduced by multiplication by the affine polynomial. -/
theorem partial_unique (dom : Fin n ↪ E2) (U : Wd E2 n (m+1))
    (G : Finset (Fin n)) (d : Nat) (big : d+2 ≤ G.card)
    (F H P : Tup E2 m) (t : E2 × E2) (deg : DegLE d (joinT F H))
    (orig : G ⊆ agree dom (joinT F H) U) (out : DegLE d P)
    (fits : G ⊆ agree dom P (foldQ dom t.1 t.2 U)) :
    P = fun j => H j + lin t.1 t.2 * F j := by
  let T : Tup E2 m := fun j => H j + lin t.1 t.2 * F j
  have ld : (lin t.1 t.2).natDegree ≤ 1 := by
    unfold lin
    apply (natDegree_add_le _ _).trans
    exact max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))
  have td : DegLE (d+1) T := by
    intro j
    have fd : (F j).natDegree ≤ d := by simpa only [joinT_false] using deg (Fin.cons false j)
    have hd : (H j).natDegree ≤ d := by simpa only [joinT_true] using deg (Fin.cons true j)
    exact (natDegree_add_le _ _).trans (max_le (hd.trans (by omega))
      (natDegree_mul_le.trans ((Nat.add_le_add ld fd).trans (by omega))))
  have tg : G ⊆ agree dom T (foldQ dom t.1 t.2 U) := by
    rw [agree_joinT] at orig
    intro i hi
    obtain ⟨hf,hh⟩ := mem_inter.mp (orig hi)
    apply (mem_agree _ _ _ _).mpr
    intro j
    simp only [T,eval_add,eval_mul,eval_lin,(mem_agree _ _ _ _).mp hf,
      (mem_agree _ _ _ _).mp hh,foldQ]
  change P = T
  by_contra ne
  have h := (card_le_card (subset_inter fits tg)).trans
    (card_agree_inter_le dom (fun j => (out j).trans (Nat.le_succ d)) td ne _)
  omega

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

open Wire (Check)
variable {m n : Nat} (dom : Fin n ↪ E2)

variable (Q : Wd E2 n (m+1)) (W : Tup E2 (m+1) →ₗ[E2] E2) (σ : E2)
    (A d : Nat) (B : Tup E2 (m+1) → Prop) (r : RoundData)

/-- A single erased word bounds all consistent pretenders. The list
size never enters this count, even when witnesses vary with the challenge. -/
theorem partial_word (U : Wd E2 n (m+1)) (G : Finset (Fin n)) (S : Finset (E2 × E2))
    (big : d+2 ≤ G.card) (size : n*n ≤ 2 * Fintype.card E2)
    (hv : invariant dom Q W σ (A-1) d B r.cs)
    (fits : ∀ t ∈ S, ∃ P, Pretends dom Q W σ A d B r t P ∧
      G ⊆ agree dom P (foldQ dom t.1 t.2 U)) :
    S.card ≤ 2 * Fintype.card E2 := by
  by_cases small : S.card ≤ Fintype.card E2
  · omega
  obtain ⟨F,H,deg,orig⟩ := partial_extension dom U G d S (lt_of_not_ge small) (by
    intro t ht
    obtain ⟨P,hP,hG⟩ := fits t ht
    exact ⟨P,hP.1,hG⟩)
  have consistent (t) (ht : t ∈ S) : Pretends dom Q W σ A d B r t
      (fun j => H j + lin t.1 t.2 * F j) := by
    obtain ⟨P,hP,hG⟩ := fits t ht
    rw [← partial_unique dom U G d big F H P t deg orig hP.1 hG]
    exact hP
  by_cases valid : W (joinT F H) = σ ∧ passes r.cs (joinT F H)
  · refine le_trans (card_le_card ?_) (two_mismatch dom Q F H d deg size)
    intro t ht
    rw [mem_filter]
    refine ⟨mem_univ _,?_⟩
    intro near
    obtain ⟨_,enough,⟨pull,_⟩,_⟩ := consistent t ht
    exact hv _ deg (near_floor dom Q A d enough near)
      ⟨pull enough _ near,valid.2⟩ valid.1
  · exact false_stack dom Q W σ A d B r F H S valid consistent

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open Finset
set_option autoImplicit false

variable {α : Type*} [DecidableEq α]

def distinctThree (S : Finset α) : Finset (α × α × α) :=
  (S ×ˢ S ×ˢ S).filter fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2

theorem distinct_three_card (S : Finset α) :
    (distinctThree S).card = S.card * (S.card-1) * (S.card-2) := by
  have count : (distinctThree S).card =
      ∑ a ∈ S, ∑ b ∈ S, (S.filter fun c => a ≠ b ∧ a ≠ c ∧ b ≠ c).card := by
    simp only [distinctThree,card_filter,sum_product]
  rw [count]
  have inner (a : α) (ha : a ∈ S) :
      (∑ b ∈ S, (S.filter fun c => a ≠ b ∧ a ≠ c ∧ b ≠ c).card) =
        (S.card-1) * (S.card-2) := by
    rw [← add_sum_erase _ _ ha]
    simp only [ne_eq,not_true_eq_false,false_and,filter_false,card_empty,zero_add]
    change (∑ b ∈ S.erase a, (S.filter fun c => a ≠ b ∧ a ≠ c ∧ b ≠ c).card) = _
    calc
      _ = ∑ _b ∈ S.erase a, (S.card-2) := by
        refine sum_congr rfl fun b hb => ?_
        have ne := (ne_of_mem_erase hb).symm
        have eq : (S.filter fun c => a ≠ b ∧ a ≠ c ∧ b ≠ c) = (S.erase a).erase b := by
          ext c
          simp only [mem_filter,mem_erase]
          grind
        rw [eq,card_erase_of_mem hb,card_erase_of_mem ha]
        omega
      _ = _ := by rw [sum_const,smul_eq_mul,card_erase_of_mem ha]
  rw [sum_congr rfl inner,sum_const,smul_eq_mul,mul_assoc]

omit [DecidableEq α] in
/-- Double-count incidences without selecting a random triple after
observing the probes. The relation may depend on the entire probe vector. -/
theorem incidence_bound {β : Type*} [DecidableEq β] (S : Finset α) (T : Finset β)
    (hits : α → Finset β) (lo hi : Nat)
    (cover : ∀ a ∈ S, hits a ⊆ T)
    (lower : ∀ a ∈ S, lo ≤ (hits a).card)
    (upper : ∀ b ∈ T, (S.filter fun a => b ∈ hits a).card ≤ hi) :
    S.card * lo ≤ T.card * hi := by
  calc
    _ = ∑ _a ∈ S, lo := by rw [sum_const,smul_eq_mul]
    _ ≤ ∑ a ∈ S, (hits a).card := sum_le_sum lower
    _ = ∑ a ∈ S, ∑ b ∈ T, if b ∈ hits a then 1 else 0 := by
      refine sum_congr rfl fun a ha => ?_
      have eq : (T.filter fun b => b ∈ hits a) = hits a := by
        ext b
        rw [mem_filter,and_iff_right_of_imp (fun h => cover a ha h)]
      rw [← card_filter,eq]
    _ = ∑ b ∈ T, (S.filter fun a => b ∈ hits a).card := by
      rw [sum_comm]
      simp only [card_filter]
    _ ≤ ∑ _b ∈ T, hi := sum_le_sum upper
    _ = _ := by rw [sum_const,smul_eq_mul]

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

variable {m d : Nat}

/-- Each slot is sampled independently. Repeated probe values are allowed. -/
def probeZeros (k : Nat) (P : Tup E2 m) : Finset (Fin k → Probe m) :=
  Fintype.piFinset fun _ => tensorZeros P

theorem mem_probeZeros {k : Nat} {P : Tup E2 m} {z : Fin k → Probe m} :
    z ∈ probeZeros k P ↔ ∀ i, probeValue P (z i) = 0 := by
  simp only [probeZeros,Fintype.mem_piFinset,tensorZeros,mem_filter,mem_univ,true_and]

theorem probe_power (k : Nat) (P : Tup E2 m) (deg : DegLE (d+1) P) (nz : P ≠ 0) :
    (probeZeros k P).card ≤ ((d+1+m) * Fintype.card E2 ^ m)^k := by
  rw [probeZeros,Fintype.card_piFinset_const]
  exact Nat.pow_le_pow_left (tensor_bound P deg nz) k

/-- Cross-multiplied probability bound, including the empty sequence. -/
theorem probe_power_rate (k : Nat) (P : Tup E2 m) (deg : DegLE (d+1) P) (nz : P ≠ 0) :
    (probeZeros k P).card * Fintype.card E2 ^ k ≤
      (d+1+m)^k * Fintype.card (Fin k → Probe m) := by
  refine (Nat.mul_le_mul_right _ (probe_power k P deg nz)).trans_eq ?_
  rw [Fintype.card_fun,Fintype.card_fin,probe_card,pow_succ,
    ← mul_pow,← mul_pow,mul_assoc]

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

variable {m n : Nat}

def scalar (a : E2 × E2) (z : E2) : E2 := a.1 + a.2 * z

def reconSites (dom : Fin n ↪ E2) (a b : E2 × E2) : Finset (Fin n) :=
  univ.filter fun i => scalar a (dom i) ≠ scalar b (dom i)

/-- Distinct affine challenges have at most one singular column. -/
theorem recon_large (dom : Fin n ↪ E2) (a b : E2 × E2) (ne : a ≠ b) :
    n - 1 ≤ (reconSites dom a b).card := by
  have small : (univ \ reconSites dom a b).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro i hi j hj
    have same (k : Fin n) (hk : k ∈ univ \ reconSites dom a b) :
        a.1 + a.2 * dom k = b.1 + b.2 * dom k := by
      by_contra he
      exact (mem_sdiff.mp hk).2 (mem_filter.mpr ⟨mem_univ _,he⟩)
    have si := same i hi
    have sj := same j hj
    by_contra h
    have zero : (a.2 - b.2) * (dom i - dom j) = 0 := by linear_combination si - sj
    have eq := sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right
      (sub_ne_zero.mpr (fun z => h (dom.injective z))))
    rw [eq] at si
    exact ne (Prod.ext (add_right_cancel si) eq)
  have total := card_sdiff_add_card_eq_card (subset_univ (reconSites dom a b))
  rw [card_univ,Fintype.card_fin] at total
  omega

def reconSlope (dom : Fin n ↪ E2) (a b : E2 × E2) (P Q : Tup E2 m) : Wd E2 n m :=
  fun j i => ((P j).eval (dom i) - (Q j).eval (dom i)) / (scalar a (dom i) - scalar b (dom i))

/-- The two folded values determine both halves on reconSites. The value
of the word on a singular column is immaterial. -/
def reconWord (dom : Fin n ↪ E2) (a b : E2 × E2) (P Q : Tup E2 m) : Wd E2 n (m+1) :=
  fun v i =>
    let f := reconSlope dom a b P Q (Fin.tail v) i
    if v 0 then (P (Fin.tail v)).eval (dom i) - scalar a (dom i) * f else f

theorem recon_left (dom : Fin n ↪ E2) (a b : E2 × E2) (P Q : Tup E2 m) :
    reconSites dom a b ⊆ agree dom P (foldQ dom a.1 a.2 (reconWord dom a b P Q)) := by
  intro i _
  apply (mem_agree _ _ _ _).mpr
  intro j
  simp [foldQ,reconWord,scalar]

theorem recon_right (dom : Fin n ↪ E2) (a b : E2 × E2) (P Q : Tup E2 m) :
    reconSites dom a b ⊆ agree dom Q (foldQ dom b.1 b.2 (reconWord dom a b P Q)) := by
  intro i hi
  apply (mem_agree _ _ _ _).mpr
  intro j
  have ne : scalar a (dom i) - scalar b (dom i) ≠ 0 :=
    sub_ne_zero.mpr (mem_filter.mp hi).2
  have eq : reconSlope dom a b P Q j i * (scalar a (dom i) - scalar b (dom i)) =
      (P j).eval (dom i) - (Q j).eval (dom i) := div_mul_cancel₀ _ ne
  simp [foldQ,reconWord,scalar]
  unfold scalar at eq
  linear_combination eq

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Wire (Check)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

variable {m d : Nat}

/-- The cross product of the three folded equations, with the second
challenge as origin. It contains neither the live targets nor the advice. -/
def triplePoly (a b c : E2 × E2) (P Q R : Tup E2 m) : Tup E2 m :=
  fun j => (lin a.1 a.2 - lin b.1 b.2) * (R j - Q j) -
    (lin c.1 c.2 - lin b.1 b.2) * (P j - Q j)

theorem triple_degree (a b c : E2 × E2) {P Q R : Tup E2 m}
    (hp : DegLE d P) (hq : DegLE d Q) (hr : DegLE d R) :
    DegLE (d+1) (triplePoly a b c P Q R) := by
  have ld (t : E2 × E2) : (lin t.1 t.2).natDegree ≤ 1 := by
    unfold lin
    apply (natDegree_add_le _ _).trans
    exact max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))
  intro j
  have term (t : E2 × E2) (U : Tup E2 m) (hu : DegLE d U) :
      ((lin t.1 t.2 - lin b.1 b.2) * (U j - Q j)).natDegree ≤ d+1 := by
    rw [Nat.add_comm d]
    exact natDegree_mul_le.trans (Nat.add_le_add
      ((natDegree_sub_le _ _).trans (max_le (ld t) (ld b)))
      ((natDegree_sub_le _ _).trans (max_le (hu j) (hq j))))
  exact (natDegree_sub_le _ _).trans (max_le (term a R hr) (term c P hp))

theorem sample_lin (s : Sample E2 (Fin m → Bool)) (t : E2 × E2) (U : Tup E2 m) :
    s.read (fun j => lin t.1 t.2 * U j) = (t.1 + t.2 * s.z) * s.read U := by
  have h := map_fold s.read 0 U t.1 t.2
  rw [s.shift,map_zero,zero_add] at h
  simp only [Pi.zero_apply,zero_add] at h
  rw [h]
  ring

/-- All three equations use the same target, input coordinate and advice.
Eliminating them works even for a repeated scalar at the sample point. -/
theorem triple_read (s : Sample E2 (Fin m → Bool)) (a b c : E2 × E2)
    (P Q R : Tup E2 m)
    (hp : s.read P = s.target + (a.1 + a.2 * s.z - s.u) * s.advice)
    (hq : s.read Q = s.target + (b.1 + b.2 * s.z - s.u) * s.advice)
    (hr : s.read R = s.target + (c.1 + c.2 * s.z - s.u) * s.advice) :
    s.read (triplePoly a b c P Q R) = 0 := by
  let mul (t : E2 × E2) (U : Tup E2 m) : Tup E2 m := fun j => lin t.1 t.2 * U j
  have eq : triplePoly a b c P Q R =
      (mul a (R-Q) - mul b (R-Q)) - (mul c (P-Q) - mul b (P-Q)) := by
    funext j
    simp only [triplePoly,mul,Pi.sub_apply,sub_mul]
  rw [eq,map_sub,map_sub,map_sub]
  unfold mul
  rw [sample_lin s a (R-Q),sample_lin s b (R-Q),sample_lin s c (P-Q),
    sample_lin s b (P-Q),map_sub,map_sub,hp,hq,hr]
  ring

variable {a b c : E2 × E2} {P Q R : Tup E2 m} {cs : List Check} {advice : Nat → FE2}

theorem triple_zero (hp : Updated (sampleAt m cs advice) a P)
    (hq : Updated (sampleAt m cs advice) b Q) (hr : Updated (sampleAt m cs advice) c R)
    (j : LiveIndex cs) :
    tensor j.val.1.z.toE2 (axes m j.val.1.us.tail) (triplePoly a b c P Q R) = 0 :=
  triple_read (sampleAt m cs advice j) a b c P Q R (hp j) (hq j) (hr j)

theorem triple_zero_mem (hp : Updated (sampleAt m cs advice) a P)
    (hq : Updated (sampleAt m cs advice) b Q) (hr : Updated (sampleAt m cs advice) c R)
    (j : LiveIndex cs) :
    (j.val.1.z.toE2,axes m j.val.1.us.tail) ∈ tensorZeros (triplePoly a b c P Q R) :=
  mem_filter.mpr ⟨mem_univ _,triple_zero hp hq hr j⟩

theorem triple_zero_count (hp : DegLE d P) (hq : DegLE d Q) (hr : DegLE d R)
    (nz : triplePoly a b c P Q R ≠ 0) :
    (tensorZeros (triplePoly a b c P Q R)).card ≤ (d+1+m) * Fintype.card E2 ^ m :=
  tensor_bound _ (triple_degree a b c hp hq hr) nz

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

open Wire (Check)
variable {m n : Nat} (dom : Fin n ↪ E2)

abbrev ChallengePair := E2 × E2

theorem recon_third (a b c : ChallengePair) (P Q R : Tup E2 m)
    (zero : triplePoly a b c P Q R = 0) :
    reconSites dom a b ⊆ agree dom R (foldQ dom c.1 c.2 (reconWord dom a b P Q)) := by
  intro i hi
  have ne : a.1 + a.2 * dom i ≠ b.1 + b.2 * dom i := (mem_filter.mp hi).2
  apply (mem_agree _ _ _ _).mpr
  intro j
  have hp := (mem_agree _ _ _ _).mp (recon_left dom a b P Q hi) j
  have hq := (mem_agree _ _ _ _).mp (recon_right dom a b P Q hi) j
  have h := congrArg (fun T : Tup E2 m => (T j).eval (dom i)) zero
  simp only [triplePoly,eval_sub,eval_mul,eval_lin,Pi.zero_apply,eval_zero] at h
  unfold foldQ at hp hq ⊢
  rw [hp,hq] at h
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (a.1 + a.2 * dom i - (b.1 + b.2 * dom i)) * _ = 0 from ?_)).resolve_left
    (sub_ne_zero.mpr ne)
  linear_combination h

def collinear (S : Finset ChallengePair) (pick : ChallengePair → Tup E2 m)
    (a b : ChallengePair) : Finset ChallengePair :=
  S.filter fun c => triplePoly a b c (pick a) (pick b) (pick c) = 0

theorem collinear_ends (S : Finset ChallengePair) (pick : ChallengePair → Tup E2 m)
    (a : ChallengePair) (ha : a ∈ S) (b : ChallengePair) (hb : b ∈ S) :
    a ∈ collinear S pick a b ∧ b ∈ collinear S pick a b := by
  constructor
  · refine mem_filter.mpr ⟨ha,?_⟩
    funext j
    simp [triplePoly]
  · refine mem_filter.mpr ⟨hb,?_⟩
    funext j
    simp [triplePoly]

variable (Q : Wd E2 n (m+1)) (W : Tup E2 (m+1) →ₗ[E2] E2) (σ : E2)
    (A d : Nat) (B : Tup E2 (m+1) → Prop) (r : RoundData)

theorem loss_triples (big : d+3 ≤ n) (size : n*n ≤ 2 * Fintype.card E2)
    (pick : ChallengePair → Tup E2 m)
    (picked : ∀ t ∈ roundLoss dom Q W σ A d B r, Pretends dom Q W σ A d B r t (pick t)) :
    let S := roundLoss dom Q W σ A d B r
    S.card * (S.card-1) * (S.card-2 * Fintype.card E2) ≤
      (outsideTriples S (collinear S pick)).card := by
  intro S
  apply triple_lower
  intro a ha b _ ne
  have hv := (loss_witness dom Q W σ A d B r ha).1
  refine partial_word dom Q W σ A d B r (reconWord dom a b (pick a) (pick b))
    (reconSites dom a b) _ ((show d+2 ≤ n-1 by omega).trans (recon_large dom a b ne)) size hv ?_
  intro c hc
  obtain ⟨mem,zero⟩ := mem_filter.mp hc
  exact ⟨pick c,picked c mem,recon_third dom _ _ _ _ _ _ zero⟩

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

open Wire (Check)
variable {m n : Nat} (dom : Fin n ↪ E2)

abbrev TripleKey := ChallengePair × ChallengePair × ChallengePair
abbrev ProbeVector (m k : Nat) := Fin k → Probe m

variable (Q : Wd E2 n (m+1)) (A d : Nat)

def foldList (a : ChallengePair) : Finset (Tup E2 m) :=
  tupleList dom (foldQ dom a.1 a.2 Q) A d

def messages (t : TripleKey) : Finset (Tup E2 m × Tup E2 m × Tup E2 m) :=
  foldList dom Q A d t.1 ×ˢ foldList dom Q A d t.2.1 ×ˢ foldList dom Q A d t.2.2

def obstruction (t : TripleKey) (p : Tup E2 m × Tup E2 m × Tup E2 m) :=
  triplePoly t.1 t.2.1 t.2.2 p.1 p.2.1 p.2.2

def tripleSeeds (k : Nat) (t : TripleKey) : Finset (ProbeVector m k) :=
  ((messages dom Q A d t).filter fun p => obstruction t p ≠ 0).biUnion fun p =>
    probeZeros k (obstruction t p)

theorem triple_upper (k L : Nat) (t : TripleKey)
    (cap : ∀ a, (foldList dom Q A d a).card ≤ L) :
    (tripleSeeds dom Q A d k t).card ≤
      L^3 * ((d+1+m) * Fintype.card E2 ^ m)^k := by
  have count : (messages dom Q A d t).card ≤ L^3 := by
    rw [messages,card_product,card_product,show L^3 = L*(L*L) by ring]
    exact Nat.mul_le_mul (cap _) (Nat.mul_le_mul (cap _) (cap _))
  refine le_trans (card_biUnion_le_card_mul _ _ _ ?_)
    (Nat.mul_le_mul_right _ ((card_filter_le _ _).trans count))
  intro p hp
  obtain ⟨mem,nz⟩ := mem_filter.mp hp
  rw [messages,mem_product,mem_product] at mem
  apply probe_power k _ _ nz
  exact triple_degree _ _ _ ((mem_tupleList _ _ _ _ _).mp mem.1).1
    ((mem_tupleList _ _ _ _ _).mp mem.2.1).1 ((mem_tupleList _ _ _ _ _).mp mem.2.2).1

def readAt (r : RoundData) (z : Probe m) : Prop :=
  ∃ j : LiveIndex r.cs, z = (j.val.1.z.toE2,axes m j.val.1.us.tail)

theorem hits_seeds {k : Nat} {W : Tup E2 (m+1) →ₗ[E2] E2} {σ : E2}
    {B : Tup E2 (m+1) → Prop} {r : RoundData}
    {a b c : ChallengePair} {P R T : Tup E2 m} {z : ProbeVector m k}
    (probes : ∀ i, readAt r (z i))
    (p : Pretends dom Q W σ A d B r a P) (q : Pretends dom Q W σ A d B r b R)
    (s : Pretends dom Q W σ A d B r c T) (nz : triplePoly a b c P R T ≠ 0) :
    z ∈ tripleSeeds dom Q A d k (a,b,c) := by
  refine mem_biUnion.mpr ⟨(P,R,T),mem_filter.mpr ⟨?_,nz⟩,mem_probeZeros.mpr ?_⟩
  · rw [messages,mem_product,mem_product]
    exact ⟨(mem_tupleList _ _ _ _ _).mpr ⟨p.1,p.2.1⟩,
      (mem_tupleList _ _ _ _ _).mpr ⟨q.1,q.2.1⟩,(mem_tupleList _ _ _ _ _).mpr ⟨s.1,s.2.1⟩⟩
  intro i
  obtain ⟨j,hj⟩ := probes i
  rw [hj]
  exact triple_zero p.2.2.1.2 q.2.2.1.2 s.2.2.1.2 j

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

open Wire (Check)
variable {m n : Nat} (dom : Fin n ↪ E2)

variable (Q : Wd E2 n (m+1)) (A d : Nat) {k : Nat}

/-- All claims, live targets, advice, predicates and weights can depend
on the probes. The word and both cutoffs are fixed before sampling. -/
def UnsafeSeed (t : Nat) (z : ProbeVector m k) : Prop :=
  ∃ (W : Tup E2 (m+1) →ₗ[E2] E2) (σ : E2) (B : Tup E2 (m+1) → Prop) (r : RoundData),
    (∀ i, readAt r (z i)) ∧ t ≤ (roundLoss dom Q W σ A d B r).card

def incident (z : ProbeVector m k) : Finset TripleKey :=
  (distinctThree univ).filter fun u => z ∈ tripleSeeds dom Q A d k u

def tripleFloor (t : Nat) := t * (t-1) * (t-2 * Fintype.card E2)

theorem risky_lower (big : d+3 ≤ n) (size : n*n ≤ 2 * Fintype.card E2)
    {t : Nat} {z : ProbeVector m k} (h : UnsafeSeed dom Q A d t z) :
    tripleFloor t ≤ (incident dom Q A d z).card := by
  obtain ⟨W,σ,B,r,probes,ht⟩ := h
  let S := roundLoss dom Q W σ A d B r
  have witnesses : ∀ a ∈ S, ∃ P, Pretends dom Q W σ A d B r a P :=
    fun a ha => (loss_witness dom Q W σ A d B r ha).2
  choose! pick picked using witnesses
  refine le_trans (Nat.mul_le_mul (Nat.mul_le_mul ht (Nat.sub_le_sub_right ht 1))
    (Nat.sub_le_sub_right ht _)) ((loss_triples dom Q W σ A d B r big size pick picked).trans
      (card_le_card ?_))
  rintro ⟨a,b,c⟩ hx
  have ends := fun a ha b hb (_ : a ≠ b) => collinear_ends S pick a ha b hb
  have ne := outside_distinct ends hx
  obtain ⟨⟨ha,hb,hc⟩,_,out⟩ := mem_outsideTriples.mp hx
  apply mem_filter.mpr
  refine ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨mem_univ _,mem_univ _⟩⟩,ne⟩,?_⟩
  exact hits_seeds dom Q A d probes (picked a ha) (picked b hb) (picked c hc)
    (fun zero => out (mem_filter.mpr ⟨hc,zero⟩))

def riskySeeds (t k : Nat) : Finset (ProbeVector m k) :=
  univ.filter (UnsafeSeed dom Q A d t)

def tripleCount (q : Nat) := q^2 * (q^2-1) * (q^2-2)

theorem risky_count (t k L : Nat) (big : d+3 ≤ n) (size : n*n ≤ 2 * Fintype.card E2)
    (cap : ∀ a, (foldList dom Q A d a).card ≤ L) :
    (riskySeeds dom Q A d t k).card * tripleFloor t ≤
      tripleCount (Fintype.card E2) * (L^3 * ((d+1+m) * Fintype.card E2 ^ m)^k) := by
  have eq : tripleCount (Fintype.card E2) =
      (distinctThree (univ : Finset ChallengePair)).card := by
    rw [distinct_three_card,card_univ,Fintype.card_prod,tripleCount,sq]
  rw [eq]
  apply incidence_bound _ _ (incident dom Q A d)
  · intro z _ u hu
    exact (mem_filter.mp hu).1
  · intro z hz
    exact risky_lower dom Q A d big size (mem_filter.mp hz).2
  · intro u _
    refine le_trans (card_le_card ?_) (triple_upper dom Q A d k L u cap)
    intro z hz
    exact (mem_filter.mp (mem_filter.mp hz).2).2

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

open Wire (Check)
variable {m n : Nat} (dom : Fin n ↪ E2)
open scoped NNReal
open Deferred (density)

/-- A bad prefix consumes this mass before any retry or grinding charge. -/
def seedRate (d m k L t : Nat) : ℝ≥0 :=
  ((tripleCount (Fintype.card E2) * L^3 * (d+1+m)^k : Nat) : ℝ≥0) /
    ((tripleFloor t * Fintype.card E2 ^ k : Nat) : ℝ≥0)

variable (Q : Wd E2 n (m+1)) (A d : Nat)

theorem risky_rate (t k L : Nat) (big : d+3 ≤ n) (size : n*n ≤ 2 * Fintype.card E2)
    (pos : 2 * Fintype.card E2 < t)
    (cap : ∀ a, (foldList dom Q A d a).card ≤ L) :
    density (riskySeeds dom Q A d t k) ≤ seedRate d m k L t := by
  have qpos : 0 < Fintype.card E2 := Fintype.card_pos
  have tp : 0 < tripleFloor t := by
    unfold tripleFloor
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  rw [density,seedRate,div_le_div_iff₀ (by exact_mod_cast Fintype.card_pos) (by positivity)]
  have h := Nat.mul_le_mul_right (Fintype.card E2 ^ k) (risky_count dom Q A d t k L big size cap)
  have he : tripleCount (Fintype.card E2) * (L^3 * ((d+1+m) * Fintype.card E2 ^ m)^k) *
        Fintype.card E2 ^ k =
      tripleCount (Fintype.card E2) * L^3 * (d+1+m)^k * Fintype.card (ProbeVector m k) := by
    rw [Fintype.card_fun,Fintype.card_fin,probe_card,pow_succ (Fintype.card E2) m,mul_pow,mul_pow]
    ring
  rw [he,mul_assoc _ (tripleFloor t)] at h
  exact_mod_cast h

theorem safe_loss {W : Tup E2 (m+1) →ₗ[E2] E2} {σ : E2} {B : Tup E2 (m+1) → Prop}
    {r : RoundData} {k t : Nat} {z : ProbeVector m k}
    (safe : z ∉ riskySeeds dom Q A d t k) (reads : ∀ i, readAt r (z i)) :
    (roundLoss dom Q W σ A d B r).card < t := by
  by_contra! h
  exact safe (mem_filter.mpr ⟨mem_univ _,W,σ,B,r,reads,h⟩)

theorem safe_grind (T : Nat) (W : Tup E2 (m+1) →ₗ[E2] E2) (σ : E2)
    (B : Tup E2 (m+1) → Prop) (r : RoundData) {k t : Nat} {z : ProbeVector m k}
    (safe : z ∉ riskySeeds dom Q A d t k) (reads : ∀ i, readAt r (z i)) :
    density (pairWindow T (roundLoss dom Q W σ A d B r)) ≤
      (T / (2:ℝ≥0)^64) * (t / (2:ℝ≥0)^256) := by
  refine (pair_rate _ _).trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ bot_le) bot_le)
  exact Nat.cast_le.mpr (safe_loss dom Q A d safe reads).le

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

variable {m k j : Nat}

/-- After a fold each retained probe has lost its leading axis.
The fresh probes occupy the final slots of the new vector. -/
def probeShift (z : ProbeVector (m+1) k) (w : ProbeVector m j) : ProbeVector m (k+j) :=
  Fin.append (fun i => strip (z i)) w

/-- Keeping the discarded axes gives a bijection even when no probes arrive. -/
def probeShiftEquiv (m k j : Nat) :
    (ProbeVector (m+1) k × ProbeVector m j) ≃ (ProbeVector m (k+j) × (Fin k → E2)) where
  toFun p := (probeShift p.1 p.2,fun i => (p.1 i).2 0)
  invFun p := (fun i => ((p.1 (Fin.castAdd j i)).1,
      Fin.cons (p.2 i) (p.1 (Fin.castAdd j i)).2),
    fun i => p.1 (Fin.natAdd k i))
  left_inv p := by
    refine Prod.ext ?_ ?_
    · funext i
      simp only [probeShift,Fin.append_left,strip,Fin.cons_self_tail,Prod.mk.eta]
    · funext i
      simp only [probeShift,Fin.append_right]
  right_inv p := by
    refine Prod.ext ?_ ?_
    · simp only [probeShift,strip,Fin.tail_cons,Prod.mk.eta,Fin.append_castAdd_natAdd]
    · funext i
      simp only [Fin.cons_zero]

def shiftPreimage (m k j : Nat) (S : Finset (ProbeVector m (k+j))) :
    Finset (ProbeVector (m+1) k × ProbeVector m j) :=
  univ.filter fun p => probeShift p.1 p.2 ∈ S

theorem shift_preimage_card (m k j : Nat) (S : Finset (ProbeVector m (k+j))) :
    (shiftPreimage m k j S).card = S.card * Fintype.card E2 ^ k := by
  calc
    _ = (S ×ˢ (univ : Finset (Fin k → E2))).card := by
      apply Finset.card_equiv (probeShiftEquiv m k j)
      intro p
      simp only [shiftPreimage,mem_filter,mem_product,mem_univ,true_and,and_true,
        probeShiftEquiv,Equiv.coe_fn_mk]
    _ = _ := by rw [card_product,card_univ,Fintype.card_fun,Fintype.card_fin]

theorem shift_uniform (m k j : Nat) (S : Finset (ProbeVector m (k+j))) :
    (shiftPreimage m k j S).card * Fintype.card (ProbeVector m (k+j)) =
      S.card * Fintype.card (ProbeVector (m+1) k × ProbeVector m j) := by
  have extra : Fintype.card (Fin k → E2) = Fintype.card E2 ^ k := by
    rw [Fintype.card_fun,Fintype.card_fin]
  rw [shift_preimage_card,Fintype.card_congr (probeShiftEquiv m k j),Fintype.card_prod,extra]
  ring

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Wire (Answers Front Check)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

variable {m k j : Nat}

/-- Membership depends only on the probe coordinates in a check. -/
def readIn (cs : List Check) (z : Probe m) : Prop :=
  ∃ c ∈ cs, z = (c.z.toE2,axes m c.us.tail)

theorem readAt_iff (r : RoundData) (z : Probe m) :
    readAt r z ↔ readIn r.cs z := by
  have eq : r.cs.zipIdx.map Prod.fst = r.cs := by simp
  constructor
  · rintro ⟨i,hi⟩
    refine ⟨i.val.1,?_,hi⟩
    simpa only [eq] using List.mem_map_of_mem (f := Prod.fst) i.property
  · rintro ⟨c,hc,h⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (eq.symm ▸ hc : c ∈ r.cs.zipIdx.map Prod.fst)
    exact ⟨⟨i,hi⟩,h⟩

theorem readIn_append (cs ds : List Check) (z : Probe m) :
    readIn (cs ++ ds) z ↔ readIn cs z ∨ readIn ds z := by
  simp only [readIn,List.mem_append,or_and_right,exists_or]

/-- Passing to the next folded word consumes only the first remaining
lane coordinate of a live probe, regardless of the fold and advice. -/
theorem readAt_strip {r : RoundData} {z : Probe (m+1)} (a b : FE2)
    (h : readAt r z) : readIn (advance r.cs a b r.advice) (strip z) := by
  obtain ⟨i,rfl⟩ := h
  refine ⟨updateOne a b (r.advice i.val.2) i.val.1,?_,?_⟩
  · exact List.mem_map_of_mem (f := fun ci : Check × Nat =>
      updateOne a b (r.advice ci.2) ci.1) i.property
  · simp only [strip,axes,Fin.tail_cons,updateOne]

theorem readAt_next {r r' : RoundData} {a b : FE2} {fresh : List Check}
    {z : ProbeVector (m+1) k} {w : ProbeVector m j}
    (step : r'.cs = advance r.cs a b r.advice ++ fresh)
    (old : ∀ i, readAt r (z i)) (new : ∀ i, readIn fresh (w i)) :
    ∀ i, readAt r' (Fin.append (fun t => strip (z t)) w i) := by
  intro i
  rw [readAt_iff,step,readIn_append]
  refine Fin.addCases (fun l => ?_) (fun u => ?_) i
  · rw [Fin.append_left]
    exact Or.inl (readAt_strip a b (old l))
  · rw [Fin.append_right]
    exact Or.inr (new u)

/-- Coordinates from the squeeze alone. The target message and proof
bytes are absent, since they only determine the claimed values. -/
def sampleProbes (a : Answers) (seed m k : Nat) : ProbeVector m k := fun i =>
  let t := seed + i.val * (m+1+1)
  ((Wire.draw a t).toE2,axes m ((List.range (m+1)).map fun h => Wire.draw a (t+1+h)).tail)

theorem sampleProbes_read (f : Front) (a : Answers) (seed m target k : Nat) (i : Fin k) :
    readIn (Wire.samples f a seed (m+1) target k) (sampleProbes a seed m k i) := by
  unfold readIn Wire.samples
  refine ⟨_,List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,rfl⟩,rfl⟩

end
end Lvm6.Balanced.Adaptive

