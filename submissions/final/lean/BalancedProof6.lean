import BalancedProof5

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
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
open Lvm6.Subfield32.Fast Lvm6.VBMulti Lvm6.KBB.Four.Fast
open Lvm6.Ty Lvm6.PhB Lvm6.KBB

-- Convert at an abstract weight, before instantiating the large final state.
private theorem terminalMatch_of_eq {p : Proof} {f : Front} {a : Answers}
    {W : Weight 2} {v : E2}
    (h : endWeight (rounds 2) (lastMoves f a) W (fun _ => rowTarget 2 p (fun _ _ => 0)) = v) :
    TerminalMatch p f a W v := h

theorem front_terminal_weight {vk c : Digest} {p : Proof} {f : Front}
    (hd : Wire.decode vk c p = some f) (a : Answers)
    (x y : Wire.Opened) (b : Wire.Base) (hb : Wire.front f a = some b) :
    TerminalMatch p f a (finalWeight historyInit f a x y) (Wire.finalState f a x y b).2.toE2 := by
  apply terminalMatch_of_eq
  obtain ⟨hg,hc⟩ := (front_checks hb).1
  have front := history_batch hg hc (Merkle.decoded_layout hd) hb
  refine terminal_weight hd historyInit a x y b ?_
  rw [front]
  exact batch_weight hd b a (front_ma hg hc f a b hb)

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

def WiredRun (vk c : Digest) (p : Proof) (u : Assignment keys)
    (L : Log) (f : Front) (a : Answers) (x y : Opened) : Prop :=
  ∀ b, Wire.front f a = some b →
    let s := Wire.finalState f a x y b
    let o := wiredOrigin historyInit
    let W := finalWeight historyInit f a x y
    CleanRun 2 u L f (lastMoves f a) (incomingTop f a) W s.1.toE2 ∧
    CleanRun 1 u L f (middleMoves f a) (incomingMiddle f a)
      (middleWeight o f a x) (middleClaim o f a x) ∧
    ∃ B, ChartInvariant 0 u L f a B (baseValue o f a) (baseFoldClaim o f a) ∧
      ∀ T, DegLE (Samples.degree 0) T → ¬ B T → PublicLanes vk c p (T ∘ lanes 0)

theorem wired_run {vk c : Digest} {u : Assignment keys} {x y : Opened}
    (hd : Wire.decode vk c p = some f) (h : WiredRun vk c p u L f a x y) :
    OriginRun (wiredOrigin historyInit) vk c p u L f a x y := by
  simp only [WiredRun] at h
  simp only [OriginRun]
  intro b hb
  obtain ⟨run2,run1,base⟩ := h b hb
  obtain ⟨hg,hc⟩ := (front_checks hb).1
  have front := history_batch hg hc (Merkle.decoded_layout hd) hb
  have initial := (congrArg Prod.snd front).trans (batch_front_claim b a)
  refine ⟨finalWeight historyInit f a x y,?_,?_,?_,?_,?_⟩
  · exact run2
  · have terminal := front_terminal_weight hd a x y b hb
    generalize Wire.finalState f a x y b = s at terminal ⊢
    generalize finalWeight historyInit f a x y = W at terminal ⊢
    exact terminal
  · exact run1
  · intro P hp
    obtain ⟨v,msg⟩ := grid_exists 2 (P ∘ lanes 2)
    exact ⟨v,msg,concrete_middle hd historyInit x y b P msg initial hp.2.2⟩
  · intro Q hq
    obtain ⟨w,msg⟩ := grid_exists 1 (Q ∘ lanes 1)
    exact ⟨w,msg,concrete_base hd historyInit x Q msg hq.2.2,base⟩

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
def Clear {w : Nat} (a : Answers) (j : Nat) (E : Finset (Draw w)) : Prop :=
  grind (ans a j) < foldThreshold j ∧ segment a j w ∉ E

theorem prepared_seed {m n : Nat} (dom : Fin n ↪ E2) (l : Fin 3)
    (path : ProbePath m 6) (s : LiveState n (m+1)) (e : Move)
    (f : Front) (a : Answers) (slot target : Nat)
    (checks : s.checks = Wire.samples f a slot (m+1) target 6)
    (clear : Clear a slot (blockDraw dom slot path (Samples.degree l) (cut l m) s.word)) :
    Prepared dom l s (e.data s.checks) path := by
  refine ⟨_,block_clear dom slot path _ _ s.word a clear.1 clear.2,?_⟩
  intro i
  rw [checks,readAt_iff]
  exact (readIn_append _ e.fresh _).mpr (Or.inl (sampleProbes_read f a slot m target 6 i))

variable {n : Nat} (dom : Fin n ↪ E2) (s : LiveState n 6) (f : Front) (a : Answers)

def window227 : Finset (Draw 8) :=
  liveDraw (m := 4) (k := 6) (j := 1) dom 0 220 311 6889 (.step 1 659 6889 (.step 1 1395 6889 (.step 1 2955 6889 (.step 1 6261 6889 (.last 13265)))))
    s ((moveAt f a 6 220 0 0 0).data s.checks)

theorem rate227 : density (window227 dom s f a) ≤ localRate 220 :=
  live_rate (m := 4) (k := 6) (j := 1) dom 0 220 311 6889 (by decide +kernel) (.step 1 659 6889 (.step 1 1395 6889 (.step 1 2955 6889 (.step 1 6261 6889 (.last 13265))))) _ _

theorem same227 {g : Front} {b : Answers} (v : View 220 f a g b) :
    window227 dom s f a = window227 dom s g b := by
  unfold window227
  rw [v.move_data 6 0 0 0 _ (by decide)]

def window235 : Finset (Draw 7) :=
  liveDraw (m := 3) (k := 7) (j := 1) dom 0 228 659 6889 (.step 1 1395 6889 (.step 1 2955 6889 (.step 1 6261 6889 (.last 13265))))
    (shiftState dom 0 s (moveAt f a 6 220 0 0 0)) ((moveAt f a 5 228 1 222 1).data (shiftState dom 0 s (moveAt f a 6 220 0 0 0)).checks)

theorem rate235 : density (window235 dom s f a) ≤ localRate 228 :=
  live_rate (m := 3) (k := 7) (j := 1) dom 0 228 659 6889 (by decide +kernel) (.step 1 1395 6889 (.step 1 2955 6889 (.step 1 6261 6889 (.last 13265)))) _ _

theorem same235 {g : Front} {b : Answers} (v : View 228 f a g b) :
    window235 dom s f a = window235 dom s g b := by
  unfold window235
  rw [v.move_eq 6 220 0 0 0 (by decide) (by decide),
    v.move_data 5 1 222 1 _ (by decide)]

def window242 : Finset (Draw 6) :=
  liveDraw (m := 2) (k := 8) (j := 1) dom 0 235 1395 6889 (.step 1 2955 6889 (.step 1 6261 6889 (.last 13265)))
    (shiftState dom 0 (shiftState dom 0 s (moveAt f a 6 220 0 0 0)) (moveAt f a 5 228 1 222 1)) ((moveAt f a 4 235 1 230 1).data (shiftState dom 0 (shiftState dom 0 s (moveAt f a 6 220 0 0 0)) (moveAt f a 5 228 1 222 1)).checks)

theorem rate242 : density (window242 dom s f a) ≤ localRate 235 :=
  live_rate (m := 2) (k := 8) (j := 1) dom 0 235 1395 6889 (by decide +kernel) (.step 1 2955 6889 (.step 1 6261 6889 (.last 13265))) _ _

theorem same242 {g : Front} {b : Answers} (v : View 235 f a g b) :
    window242 dom s f a = window242 dom s g b := by
  unfold window242
  rw [v.move_eq 6 220 0 0 0 (by decide) (by decide),
    v.move_eq 5 228 1 222 1 (by decide) (by decide),
    v.move_data 4 1 230 1 _ (by decide)]

def window248 : Finset (Draw 5) :=
  liveDraw (m := 1) (k := 9) (j := 1) dom 0 241 2955 6889 (.step 1 6261 6889 (.last 13265))
    (shiftState dom 0 (shiftState dom 0 (shiftState dom 0 s (moveAt f a 6 220 0 0 0)) (moveAt f a 5 228 1 222 1)) (moveAt f a 4 235 1 230 1)) ((moveAt f a 3 241 1 237 1).data (shiftState dom 0 (shiftState dom 0 (shiftState dom 0 s (moveAt f a 6 220 0 0 0)) (moveAt f a 5 228 1 222 1)) (moveAt f a 4 235 1 230 1)).checks)

theorem rate248 : density (window248 dom s f a) ≤ localRate 241 :=
  live_rate (m := 1) (k := 9) (j := 1) dom 0 241 2955 6889 (by decide +kernel) (.step 1 6261 6889 (.last 13265)) _ _

theorem same248 {g : Front} {b : Answers} (v : View 241 f a g b) :
    window248 dom s f a = window248 dom s g b := by
  unfold window248
  rw [v.move_eq 6 220 0 0 0 (by decide) (by decide),
    v.move_eq 5 228 1 222 1 (by decide) (by decide),
    v.move_eq 4 235 1 230 1 (by decide) (by decide),
    v.move_data 3 1 237 1 _ (by decide)]

def window253 : Finset (Draw 4) :=
  liveDraw (m := 0) (k := 10) (j := 1) dom 0 246 6261 6889 (.last 13265)
    (shiftState dom 0 (shiftState dom 0 (shiftState dom 0 (shiftState dom 0 s (moveAt f a 6 220 0 0 0)) (moveAt f a 5 228 1 222 1)) (moveAt f a 4 235 1 230 1)) (moveAt f a 3 241 1 237 1)) ((moveAt f a 2 246 1 243 1).data (shiftState dom 0 (shiftState dom 0 (shiftState dom 0 (shiftState dom 0 s (moveAt f a 6 220 0 0 0)) (moveAt f a 5 228 1 222 1)) (moveAt f a 4 235 1 230 1)) (moveAt f a 3 241 1 237 1)).checks)

theorem rate253 : density (window253 dom s f a) ≤ localRate 246 :=
  live_rate (m := 0) (k := 10) (j := 1) dom 0 246 6261 6889 (by decide +kernel) (.last 13265) _ _

theorem same253 {g : Front} {b : Answers} (v : View 246 f a g b) :
    window253 dom s f a = window253 dom s g b := by
  unfold window253
  rw [v.move_eq 6 220 0 0 0 (by decide) (by decide),
    v.move_eq 5 228 1 222 1 (by decide) (by decide),
    v.move_eq 4 235 1 230 1 (by decide) (by decide),
    v.move_eq 3 241 1 237 1 (by decide) (by decide),
    v.move_data 2 1 243 1 _ (by decide)]

def window257 : Finset (Draw 2) :=
  lastDraw dom 0 250 13265
    (shiftState dom 0 (shiftState dom 0 (shiftState dom 0 (shiftState dom 0 (shiftState dom 0 s (moveAt f a 6 220 0 0 0)) (moveAt f a 5 228 1 222 1)) (moveAt f a 4 235 1 230 1)) (moveAt f a 3 241 1 237 1)) (moveAt f a 2 246 1 243 1)) ((moveAt f a 1 250 1 248 1).data (shiftState dom 0 (shiftState dom 0 (shiftState dom 0 (shiftState dom 0 (shiftState dom 0 s (moveAt f a 6 220 0 0 0)) (moveAt f a 5 228 1 222 1)) (moveAt f a 4 235 1 230 1)) (moveAt f a 3 241 1 237 1)) (moveAt f a 2 246 1 243 1)).checks) 11

theorem rate257 : density (window257 dom s f a) ≤ localRate 250 :=
  last_rate dom 0 250 13265 (by decide +kernel) _ _ 11

theorem same257 {g : Front} {b : Answers} (v : View 250 f a g b) :
    window257 dom s f a = window257 dom s g b := by
  unfold window257
  rw [v.move_eq 6 220 0 0 0 (by decide) (by decide),
    v.move_eq 5 228 1 222 1 (by decide) (by decide),
    v.move_eq 4 235 1 230 1 (by decide) (by decide),
    v.move_eq 3 241 1 237 1 (by decide) (by decide),
    v.move_eq 2 246 1 243 1 (by decide) (by decide),
    v.move_data 1 1 248 1 _ (by decide)]

set_option maxHeartbeats 2200000 in
theorem cleanFirst
    (checks : s.checks = incomingFirst f a)
    (hseed : Clear a 3 (blockDraw dom 3 base (Samples.degree 0) (cut 0 5) s.word))
    (h227 : Clear a 220 (window227 dom s f a))
    (h235 : Clear a 228 (window235 dom s f a))
    (h242 : Clear a 235 (window242 dom s f a))
    (h248 : Clear a 241 (window248 dom s f a))
    (h253 : Clear a 246 (window253 dom s f a))
    (h257 : Clear a 250 (window257 dom s f a))
    : runsClean dom 0 s (firstMoves f a) := by
  have ready := prepared_seed dom 0 base s (moveAt f a 6 220 0 0 0) f a 3 45 checks hseed
  obtain ⟨ok0,r0⟩ := live_clear (m := 4) (k := 6) (j := 1) dom 0 220 311 6889 (.step 1 659 6889 (.step 1 1395 6889 (.step 1 2955 6889 (.step 1 6261 6889 (.last 13265)))))
    s (moveAt f a 6 220 0 0 0) (moveAt f a 5 228 1 222 1) a (by decide) rfl
    (sampleProbes_read f a 222 4 228 1) ready h227.1 h227.2
  obtain ⟨ok1,r1⟩ := live_clear (m := 3) (k := 7) (j := 1) dom 0 228 659 6889 (.step 1 1395 6889 (.step 1 2955 6889 (.step 1 6261 6889 (.last 13265))))
    (shiftState dom 0 s (moveAt f a 6 220 0 0 0)) (moveAt f a 5 228 1 222 1) (moveAt f a 4 235 1 230 1) a (by decide) rfl
    (sampleProbes_read f a 230 3 235 1) r0 h235.1 h235.2
  obtain ⟨ok2,r2⟩ := live_clear (m := 2) (k := 8) (j := 1) dom 0 235 1395 6889 (.step 1 2955 6889 (.step 1 6261 6889 (.last 13265)))
    (shiftState dom 0 (shiftState dom 0 s (moveAt f a 6 220 0 0 0)) (moveAt f a 5 228 1 222 1)) (moveAt f a 4 235 1 230 1) (moveAt f a 3 241 1 237 1) a (by decide) rfl
    (sampleProbes_read f a 237 2 241 1) r1 h242.1 h242.2
  obtain ⟨ok3,r3⟩ := live_clear (m := 1) (k := 9) (j := 1) dom 0 241 2955 6889 (.step 1 6261 6889 (.last 13265))
    (shiftState dom 0 (shiftState dom 0 (shiftState dom 0 s (moveAt f a 6 220 0 0 0)) (moveAt f a 5 228 1 222 1)) (moveAt f a 4 235 1 230 1)) (moveAt f a 3 241 1 237 1) (moveAt f a 2 246 1 243 1) a (by decide) rfl
    (sampleProbes_read f a 243 1 246 1) r2 h248.1 h248.2
  obtain ⟨ok4,r4⟩ := live_clear (m := 0) (k := 10) (j := 1) dom 0 246 6261 6889 (.last 13265)
    (shiftState dom 0 (shiftState dom 0 (shiftState dom 0 (shiftState dom 0 s (moveAt f a 6 220 0 0 0)) (moveAt f a 5 228 1 222 1)) (moveAt f a 4 235 1 230 1)) (moveAt f a 3 241 1 237 1)) (moveAt f a 2 246 1 243 1) (moveAt f a 1 250 1 248 1) a (by decide) rfl
    (sampleProbes_read f a 248 0 250 1) r3 h253.1 h253.2
  have ok5 := last_clear dom 0 250 13265 (shiftState dom 0 (shiftState dom 0 (shiftState dom 0 (shiftState dom 0 (shiftState dom 0 s (moveAt f a 6 220 0 0 0)) (moveAt f a 5 228 1 222 1)) (moveAt f a 4 235 1 230 1)) (moveAt f a 3 241 1 237 1)) (moveAt f a 2 246 1 243 1)) (moveAt f a 1 250 1 248 1) 11 a rfl r4 h257.1 h257.2
  exact (clean_cons dom 0 s _ _ ok0 (clean_cons dom 0 _ _ _ ok1 (clean_cons dom 0 _ _ _ ok2 (clean_cons dom 0 _ _ _ ok3 (clean_cons dom 0 _ _ _ ok4 (clean_cons dom 0 _ _ _ ok5 True.intro))))))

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
variable {n : Nat} (dom : Fin n ↪ E2) (s : LiveState n 4) (f : Front) (a : Answers)

def window300 : Finset (Draw 6) :=
  liveDraw (m := 2) (k := 6) (j := 1) dom 1 288 9 128 (.step 1 26 128 (.step 1 81 128 (.last 257)))
    s ((moveAt f a 4 288 0 0 0).data s.checks)

theorem rate300 : density (window300 dom s f a) ≤ localRate 288 :=
  live_rate (m := 2) (k := 6) (j := 1) dom 1 288 9 128 (by decide +kernel) (.step 1 26 128 (.step 1 81 128 (.last 257))) _ _

theorem same300 {g : Front} {b : Answers} (v : View 288 f a g b) :
    window300 dom s f a = window300 dom s g b := by
  unfold window300
  rw [v.move_data 4 0 0 0 _ (by decide)]

def window306 : Finset (Draw 5) :=
  liveDraw (m := 1) (k := 7) (j := 1) dom 1 294 26 128 (.step 1 81 128 (.last 257))
    (shiftState dom 1 s (moveAt f a 4 288 0 0 0)) ((moveAt f a 3 294 1 290 1).data (shiftState dom 1 s (moveAt f a 4 288 0 0 0)).checks)

theorem rate306 : density (window306 dom s f a) ≤ localRate 294 :=
  live_rate (m := 1) (k := 7) (j := 1) dom 1 294 26 128 (by decide +kernel) (.step 1 81 128 (.last 257)) _ _

theorem same306 {g : Front} {b : Answers} (v : View 294 f a g b) :
    window306 dom s f a = window306 dom s g b := by
  unfold window306
  rw [v.move_eq 4 288 0 0 0 (by decide) (by decide),
    v.move_data 3 1 290 1 _ (by decide)]

def window311 : Finset (Draw 4) :=
  liveDraw (m := 0) (k := 8) (j := 1) dom 1 299 81 128 (.last 257)
    (shiftState dom 1 (shiftState dom 1 s (moveAt f a 4 288 0 0 0)) (moveAt f a 3 294 1 290 1)) ((moveAt f a 2 299 1 296 1).data (shiftState dom 1 (shiftState dom 1 s (moveAt f a 4 288 0 0 0)) (moveAt f a 3 294 1 290 1)).checks)

theorem rate311 : density (window311 dom s f a) ≤ localRate 299 :=
  live_rate (m := 0) (k := 8) (j := 1) dom 1 299 81 128 (by decide +kernel) (.last 257) _ _

theorem same311 {g : Front} {b : Answers} (v : View 299 f a g b) :
    window311 dom s f a = window311 dom s g b := by
  unfold window311
  rw [v.move_eq 4 288 0 0 0 (by decide) (by decide),
    v.move_eq 3 294 1 290 1 (by decide) (by decide),
    v.move_data 2 1 296 1 _ (by decide)]

def window315 : Finset (Draw 2) :=
  lastDraw dom 1 303 257
    (shiftState dom 1 (shiftState dom 1 (shiftState dom 1 s (moveAt f a 4 288 0 0 0)) (moveAt f a 3 294 1 290 1)) (moveAt f a 2 299 1 296 1)) ((moveAt f a 1 303 1 301 1).data (shiftState dom 1 (shiftState dom 1 (shiftState dom 1 s (moveAt f a 4 288 0 0 0)) (moveAt f a 3 294 1 290 1)) (moveAt f a 2 299 1 296 1)).checks) 9

theorem rate315 : density (window315 dom s f a) ≤ localRate 303 :=
  last_rate dom 1 303 257 (by decide +kernel) _ _ 9

theorem same315 {g : Front} {b : Answers} (v : View 303 f a g b) :
    window315 dom s f a = window315 dom s g b := by
  unfold window315
  rw [v.move_eq 4 288 0 0 0 (by decide) (by decide),
    v.move_eq 3 294 1 290 1 (by decide) (by decide),
    v.move_eq 2 299 1 296 1 (by decide) (by decide),
    v.move_data 1 1 301 1 _ (by decide)]

set_option maxHeartbeats 2200000 in
theorem cleanMiddle
    (checks : s.checks = incomingMiddle f a)
    (hseed : Clear a 252 (blockDraw dom 252 middle (Samples.degree 1) (cut 1 3) s.word))
    (h300 : Clear a 288 (window300 dom s f a))
    (h306 : Clear a 294 (window306 dom s f a))
    (h311 : Clear a 299 (window311 dom s f a))
    (h315 : Clear a 303 (window315 dom s f a))
    : runsClean dom 1 s (middleMoves f a) := by
  have ready := prepared_seed dom 1 middle s (moveAt f a 4 288 0 0 0) f a 252 282 checks hseed
  obtain ⟨ok0,r0⟩ := live_clear (m := 2) (k := 6) (j := 1) dom 1 288 9 128 (.step 1 26 128 (.step 1 81 128 (.last 257)))
    s (moveAt f a 4 288 0 0 0) (moveAt f a 3 294 1 290 1) a (by decide) rfl
    (sampleProbes_read f a 290 2 294 1) ready h300.1 h300.2
  obtain ⟨ok1,r1⟩ := live_clear (m := 1) (k := 7) (j := 1) dom 1 294 26 128 (.step 1 81 128 (.last 257))
    (shiftState dom 1 s (moveAt f a 4 288 0 0 0)) (moveAt f a 3 294 1 290 1) (moveAt f a 2 299 1 296 1) a (by decide) rfl
    (sampleProbes_read f a 296 1 299 1) r0 h306.1 h306.2
  obtain ⟨ok2,r2⟩ := live_clear (m := 0) (k := 8) (j := 1) dom 1 299 81 128 (.last 257)
    (shiftState dom 1 (shiftState dom 1 s (moveAt f a 4 288 0 0 0)) (moveAt f a 3 294 1 290 1)) (moveAt f a 2 299 1 296 1) (moveAt f a 1 303 1 301 1) a (by decide) rfl
    (sampleProbes_read f a 301 0 303 1) r1 h311.1 h311.2
  have ok3 := last_clear dom 1 303 257 (shiftState dom 1 (shiftState dom 1 (shiftState dom 1 s (moveAt f a 4 288 0 0 0)) (moveAt f a 3 294 1 290 1)) (moveAt f a 2 299 1 296 1)) (moveAt f a 1 303 1 301 1) 9 a rfl r2 h315.1 h315.2
  exact (clean_cons dom 1 s _ _ ok0 (clean_cons dom 1 _ _ _ ok1 (clean_cons dom 1 _ _ _ ok2 (clean_cons dom 1 _ _ _ ok3 True.intro))))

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
variable {n : Nat} (dom : Fin n ↪ E2) (s : LiveState n 4) (f : Front) (a : Answers)

def window356 : Finset (Draw 6) :=
  liveDraw (m := 2) (k := 6) (j := 1) dom 2 339 2 11 (.step 1 4 11 (.step 1 10 11 (.last 28)))
    s ((moveAt f a 4 339 0 0 0).data s.checks)

theorem rate356 : density (window356 dom s f a) ≤ localRate 339 :=
  live_rate (m := 2) (k := 6) (j := 1) dom 2 339 2 11 (by decide +kernel) (.step 1 4 11 (.step 1 10 11 (.last 28))) _ _

theorem same356 {g : Front} {b : Answers} (v : View 339 f a g b) :
    window356 dom s f a = window356 dom s g b := by
  unfold window356
  rw [v.move_data 4 0 0 0 _ (by decide)]

def window358 : Finset (Draw 5) :=
  liveDraw (m := 1) (k := 7) (j := 1) dom 2 345 4 11 (.step 1 10 11 (.last 28))
    (shiftState dom 2 s (moveAt f a 4 339 0 0 0)) ((moveAt f a 3 345 1 341 1).data (shiftState dom 2 s (moveAt f a 4 339 0 0 0)).checks)

theorem rate358 : density (window358 dom s f a) ≤ localRate 345 :=
  live_rate (m := 1) (k := 7) (j := 1) dom 2 345 4 11 (by decide +kernel) (.step 1 10 11 (.last 28)) _ _

theorem same358 {g : Front} {b : Answers} (v : View 345 f a g b) :
    window358 dom s f a = window358 dom s g b := by
  unfold window358
  rw [v.move_eq 4 339 0 0 0 (by decide) (by decide),
    v.move_data 3 1 341 1 _ (by decide)]

def window363 : Finset (Draw 4) :=
  liveDraw (m := 0) (k := 8) (j := 1) dom 2 350 10 11 (.last 28)
    (shiftState dom 2 (shiftState dom 2 s (moveAt f a 4 339 0 0 0)) (moveAt f a 3 345 1 341 1)) ((moveAt f a 2 350 1 347 1).data (shiftState dom 2 (shiftState dom 2 s (moveAt f a 4 339 0 0 0)) (moveAt f a 3 345 1 341 1)).checks)

theorem rate363 : density (window363 dom s f a) ≤ localRate 350 :=
  live_rate (m := 0) (k := 8) (j := 1) dom 2 350 10 11 (by decide +kernel) (.last 28) _ _

theorem same363 {g : Front} {b : Answers} (v : View 350 f a g b) :
    window363 dom s f a = window363 dom s g b := by
  unfold window363
  rw [v.move_eq 4 339 0 0 0 (by decide) (by decide),
    v.move_eq 3 345 1 341 1 (by decide) (by decide),
    v.move_data 2 1 347 1 _ (by decide)]

def window367 : Finset (Draw 2) :=
  lastDraw dom 2 354 28
    (shiftState dom 2 (shiftState dom 2 (shiftState dom 2 s (moveAt f a 4 339 0 0 0)) (moveAt f a 3 345 1 341 1)) (moveAt f a 2 350 1 347 1)) ((moveAt f a 1 354 1 352 1).data (shiftState dom 2 (shiftState dom 2 (shiftState dom 2 s (moveAt f a 4 339 0 0 0)) (moveAt f a 3 345 1 341 1)) (moveAt f a 2 350 1 347 1)).checks) 9

theorem rate367 : density (window367 dom s f a) ≤ localRate 354 :=
  last_rate dom 2 354 28 (by decide +kernel) _ _ 9

theorem same367 {g : Front} {b : Answers} (v : View 354 f a g b) :
    window367 dom s f a = window367 dom s g b := by
  unfold window367
  rw [v.move_eq 4 339 0 0 0 (by decide) (by decide),
    v.move_eq 3 345 1 341 1 (by decide) (by decide),
    v.move_eq 2 350 1 347 1 (by decide) (by decide),
    v.move_data 1 1 352 1 _ (by decide)]

set_option maxHeartbeats 2200000 in
theorem cleanTop
    (checks : s.checks = incomingTop f a)
    (hseed : Clear a 305 (blockDraw dom 305 top (Samples.degree 2) (cut 2 3) s.word))
    (h356 : Clear a 339 (window356 dom s f a))
    (h358 : Clear a 345 (window358 dom s f a))
    (h363 : Clear a 350 (window363 dom s f a))
    (h367 : Clear a 354 (window367 dom s f a))
    : runsClean dom 2 s (lastMoves f a) := by
  have ready := prepared_seed dom 2 top s (moveAt f a 4 339 0 0 0) f a 305 335 checks hseed
  obtain ⟨ok0,r0⟩ := live_clear (m := 2) (k := 6) (j := 1) dom 2 339 2 11 (.step 1 4 11 (.step 1 10 11 (.last 28)))
    s (moveAt f a 4 339 0 0 0) (moveAt f a 3 345 1 341 1) a (by decide) rfl
    (sampleProbes_read f a 341 2 345 1) ready h356.1 h356.2
  obtain ⟨ok1,r1⟩ := live_clear (m := 1) (k := 7) (j := 1) dom 2 345 4 11 (.step 1 10 11 (.last 28))
    (shiftState dom 2 s (moveAt f a 4 339 0 0 0)) (moveAt f a 3 345 1 341 1) (moveAt f a 2 350 1 347 1) a (by decide) rfl
    (sampleProbes_read f a 347 1 350 1) r0 h358.1 h358.2
  obtain ⟨ok2,r2⟩ := live_clear (m := 0) (k := 8) (j := 1) dom 2 350 10 11 (.last 28)
    (shiftState dom 2 (shiftState dom 2 s (moveAt f a 4 339 0 0 0)) (moveAt f a 3 345 1 341 1)) (moveAt f a 2 350 1 347 1) (moveAt f a 1 354 1 352 1) a (by decide) rfl
    (sampleProbes_read f a 352 0 354 1) r1 h363.1 h363.2
  have ok3 := last_clear dom 2 354 28 (shiftState dom 2 (shiftState dom 2 (shiftState dom 2 s (moveAt f a 4 339 0 0 0)) (moveAt f a 3 345 1 341 1)) (moveAt f a 2 350 1 347 1)) (moveAt f a 1 354 1 352 1) 9 a rfl r2 h367.1 h367.2
  exact (clean_cons dom 2 s _ _ ok0 (clean_cons dom 2 _ _ _ ok1 (clean_cons dom 2 _ _ _ ok2 (clean_cons dom 2 _ _ _ ok3 True.intro))))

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

open Lvm.FS
open Lvm6.Balanced.Basis
open OpeningDraw (start)
open Wire (Opened)
variable {f g : Front} {a b : Answers} {n : Nat}

theorem View.middle_weight_at (h : View n f a g b) (bound : 288 ≤ n)
    (o : Origin) (x : Opened) :
    middleWeight o f a x = middleWeight o g b x := by
  have hp := (h.earlier (by omega : 220 ≤ n)).prior
  have old := h.earlier ((show start 0 ≤ 288 by decide).trans bound)
  have he : Wire.draw a 287 = Wire.draw b 287 :=
    congrArg fe2OfAns (past_eq h.prior (show 287 < n by omega)).2
  unfold middleWeight nextWeight
  rw [hp,h.base_weight (by omega),he,old.checks_eq]

theorem View.middle_claim_at (h : View n f a g b) (bound : 288 ≤ n)
    (o : Origin) (x : Opened) :
    middleClaim o f a x = middleClaim o g b x := by
  have hp := (h.earlier (by omega : 220 ≤ n)).prior
  have old := h.earlier ((show start 0 ≤ 288 by decide).trans bound)
  have he : Wire.draw a 287 = Wire.draw b 287 :=
    congrArg fe2OfAns (past_eq h.prior (show 287 < n by omega)).2
  have hi := (h.first_data (by omega)).2.2
  unfold middleClaim middleStart
  rw [hp,h.base_value (by omega),old.checks_eq,hi,he]

theorem View.final_weight_at (h : View n f a g b) (bound : 339 ≤ n)
    (init : InitRule) (x y : Opened) :
    finalWeight init f a x y = finalWeight init g b x y := by
  have old := h.earlier ((show start 1 ≤ 339 by decide).trans bound)
  have he : Wire.draw a 338 = Wire.draw b 338 :=
    congrArg fe2OfAns (past_eq h.prior (show 338 < n by omega)).2
  unfold finalWeight topWeight
  rw [h.middle_weight_at (by omega),old.middle_moves,he,old.checks_eq]

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters
open Lvm.FS
open Wire (Answers Front)
open OpeningDraw (start)
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

variable {n : Nat} {f g : Front} {a b : Answers} {x₀ y₀ : Wire.Base}

/-- Successful front parses sharing the history before the first fold
give the same initial scalar, independently of the later rounds. -/
theorem View.initial_scalar (h : View n f a g b) (bound : 220 ≤ n)
    (lf : Merkle.ReplayLayout f) (lg : Merkle.ReplayLayout g)
    (hf : Wire.front f a = some x₀) (hg : Wire.front g b = some y₀) :
    frontClaim x₀ a = frontClaim y₀ b := by
  obtain ⟨gcheck,regions⟩ := (front_checks hf).1
  have eq := history_batch_eq gcheck regions lf lg hf hg (h.earlier bound).prior
  exact (batch_front_claim x₀ a).symm.trans
    ((congrArg Prod.snd eq).trans (batch_front_claim y₀ b))

/-- The upper claim is already fixed at request 339. Only the scalar
projection of the verifier state is needed, so no final tape or later
fold answer enters the argument. -/
theorem View.upper_claim (h : View n f a g b) (bound : 339 ≤ n)
    (lf : Merkle.ReplayLayout f) (lg : Merkle.ReplayLayout g)
    (hf : Wire.front f a = some x₀) (hg : Wire.front g b = some y₀)
    (x y : Wire.Opened) :
    (Wire.finalState f a x y x₀).1.toE2 = (Wire.finalState g b x y y₀).1.toE2 := by
  have mid := h.earlier ((by decide : start 1 ≤ 339).trans bound)
  have scalar := h.initial_scalar (by omega) lf lg hf hg
  have draw : Wire.draw a 338 = Wire.draw b 338 :=
    congrArg fe2OfAns (past_eq h.prior (show 338 < n by omega)).2
  rw [final_state_claim f a x y x₀,final_state_claim g b x y y₀,scalar,mid.middle_end,mid.second_hi,
    mid.checks_eq,draw]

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
open Lvm6.Balanced.Basis (rowTarget)
variable {l : Fin 3} {L M : Log} {f g : Front} {a b : Answers}
  {n i j : Nat} {xs ys : Wire.Opened}

theorem History.drop_last {R t : Log} {q p : ByteArray} {d : Digest}
    (h : History R q ((p,d)::t)) : History R p t := by
  cases h with
  | next _ _ hp => exact hp

/-- An earlier transcript is witnessed in the same log prefix. -/
theorem History.at_earlier {R : Log} {k : Nat}
    (hist : History R (request f a n) (past f a n)) (le : k ≤ n) :
    History R (request f a k) (past f a k) := by
  induction n with
  | zero =>
    obtain rfl : k = 0 := by omega
    exact hist
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le le with rfl|lt
    · exact hist
    · rw [past] at hist
      exact ih hist.drop_last (by omega)

def priorRows (l : Fin 3) (u : Assignment keys) (R : Log) (f : Front) (a : Answers) :
    Wire.Opened :=
  (predictedIndices l (segment a (start l) (blocks l))).map (predictedRow l u R f)

theorem View.prior_rows (h : View n f a g b) (early : start l + blocks l ≤ n)
    (u : Assignment keys) (R : Log) :
    priorRows l u R f a = priorRows l u R g b := by
  have seg : segment a (start l) (blocks l) = segment b (start l) (blocks l) := by
    funext j
    exact (past_eq h.prior (show start l + j.val < n by omega)).2
  have old := h.earlier (show start l ≤ n by omega)
  rw [priorRows,priorRows,seg,old.predicted_eq]

theorem prior_rows_logged (lt : start l < n) (clean : ¬ Merkle.Bad L)
    (hist : History (L.take i) (request f a n) (past f a n)) (u : Assignment keys)
    (hx : Openings L f a l xs) :
    priorRows l (complete L u) (rest keys (L.take i)) f a = xs :=
  predict_openings clean (hist.at_earlier lt.le) hx u

/-- Once all draw responses are in the prior transcript, its opened rows
are fixed by the projected prefix and the completed domain. -/
theorem View.upper_openings (h : View n f a g b) (early : start l + blocks l ≤ n)
    (cleanL : ¬ Merkle.Bad L) (cleanM : ¬ Merkle.Bad M)
    (histL : History (L.take i) (request f a n) (past f a n))
    (histM : History (M.take j) (request g b n) (past g b n))
    (same : rest keys (L.take i) = rest keys (M.take j))
    (u v : Assignment keys) (table : complete L u = complete M v)
    (hx : Openings L f a l xs) (hy : Openings M g b l ys) : xs = ys := by
  have pos : 0 < blocks l := by fin_cases l <;> decide
  have lt : start l < n := by omega
  rw [← prior_rows_logged lt cleanL histL u hx,← prior_rows_logged lt cleanM histM v hy,
    table,same,h.prior_rows early]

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

abbrev Words (l : Fin 3) (u : Assignment keys) :=
  (S : Finset (Position l)) → Wd E2 (area (point l u) S).card (rounds l)

def listsAt (l : Fin 3) (u : Assignment keys) (w : Words l u)
    (s : ↥(masks (point l u))) : Finset (Tup E2 (rounds l)) :=
  tupleList (chart (point l u) s.property) (w s.val) (agreementFloor l) (Samples.degree l)

def candidates (l : Fin 3) (u : Assignment keys) (w : Words l u) : Finset (Tup E2 (rounds l)) :=
  (masks (point l u)).attach.biUnion (listsAt l u w)

def committed (l : Fin 3) (u : Assignment keys) (L : Log) (f : Front) : Words l u :=
  fun S => rowWord (point l u) S L f

def beforeSeed (l : Fin 3) (u : Assignment keys) (R : Log) (q : ByteArray) : Words l u :=
  fun S => requestWord (point l u) S R q

theorem candidate_prefix (u : Assignment keys) (clean : ¬ Merkle.Bad L)
    {i : Nat} (hi : i < L.length) (req : L[i].1 = request f a (rootStep l)) :
    beforeSeed l u (Table.rest keys (L.take i)) L[i].1 = committed l u L f := by
  funext S
  exact request_word_eq clean hi req _ _

theorem candidate_degree (u : Assignment keys) (w : Words l u)
    (P : Tup E2 (rounds l)) (hp : P ∈ candidates l u w) : DegLE (Samples.degree l) P := by
  obtain ⟨s,_,h⟩ := mem_biUnion.mp hp
  exact ((mem_tupleList _ _ _ _ _).mp h).1

theorem dense_committed (l : Fin 3) (u : Assignment keys) (L : Log) (f : Front) :
    DensePruning.fromRows u l L (DensePruning.commitment f l) = committed l u L f := by
  funext S
  exact dense_word l u L f S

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

open Table (rest)
open OpeningDraw (start)
open Lvm6.Balanced.Basis (parentLevel)
variable {L : Log} {f : Front} {a : Answers} {l : Fin 3} {i : Nat}

def beforeRequest (R : Log) (q : ByteArray) : Log :=
  if h : ∃ k, ∃ hk : k < R.length, R[k].1 = q then R.take h.choose else []

theorem before_eq (clean : (L.map Prod.fst).Nodup) (hi : i < L.length)
    {q : ByteArray} (eq : L[i].1 = q) : beforeRequest L q = L.take i := by
  have h : ∃ k, ∃ hk : k < L.length, L[k].1 = q := ⟨i,hi,eq⟩
  rw [beforeRequest,dite_eq_left h]
  obtain ⟨hk,he⟩ := h.choose_spec
  have e : h.choose = i := by
    have same := List.nodup_iff_injective_get.mp clean
      (a₁ := ⟨h.choose,by simpa using hk⟩) (a₂ := ⟨i,by simpa using hi⟩)
      (by simpa using he.trans eq.symm)
    exact congrArg Fin.val same
  rw [e]

def recoveredWord (l : Fin 3) (u : Assignment keys) (R : Log) (q : ByteArray) : Words l u :=
  beforeSeed l u (beforeRequest R q) q

theorem recovered_eq (clean : ¬ Merkle.Bad L) (seed : f.msgs[0]? = some Wire.seed)
    (u : Assignment keys) {n : Nat} (lt : rootStep l < n)
    (hist : History (L.take i) (request f a n) (past f a n)) :
    recoveredWord l u (rest keys (L.take i)) (request f a (rootStep l)) = committed l u L f := by
  obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp (hist.entries _ (past_entry f a lt))
  obtain ⟨k,hk,hkey,hpre⟩ := rest_index (L.take i) j hj
    (by rw [he]; exact chain_outside seed a _)
  have uniq : ((rest keys (L.take i)).map Prod.fst).Nodup := by
    have nd : (L.map Prod.fst).Nodup := of_not_not fun h => clean (.inl (.inl h))
    exact nd.sublist ((List.filter_sublist.trans (List.take_sublist _ _)).map _)
  have eq := congrArg Prod.fst (hkey.trans he)
  rw [recoveredWord,before_eq uniq hk eq,hpre,List.take_take]
  rw [List.getElem_take] at he
  rw [List.length_take] at hj
  rw [min_eq_left (by omega : j ≤ i)]
  have e : L[j].1 = request f a (rootStep l) := congrArg Prod.fst he
  have cp := candidate_prefix u clean (show j < L.length by omega) e
  rw [e] at cp
  exact cp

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
open Table (rest)

/-- Data from a run that contributes a candidate event at a fold request. -/
structure UpperTrace where
  L : Log
  f : Front
  a : Answers
  x : Wire.Opened
  y : Wire.Opened
  b : Wire.Base

/-- Compatibility with the information available before the round response.
Only the prefix outside the domain keys is shared, along with a completion
of the domain table. -/
structure AtRound (u : Assignment keys) (n : Nat) (R t : Log) (q : ByteArray)
    (d : UpperTrace) : Prop where
  prior : past d.f d.a n = t
  key : request d.f d.a n = q
  «prefix» : ∃ i, rest keys (d.L.take i) = R ∧
    History (d.L.take i) (request d.f d.a n) (past d.f d.a n)
  table : ∃ v, complete d.L v = u
  clean : ¬ Merkle.Bad d.L
  seed : d.f.msgs[0]? = some Wire.seed
  layout : Merkle.ReplayLayout d.f
  front : Wire.front d.f d.a = some d.b
  hx : Openings d.L d.f d.a 0 d.x
  hy : Openings d.L d.f d.a 1 d.y

variable {u : Assignment keys} {n : Nat} {R t : Log} {q : ByteArray}
  {d e : UpperTrace} {l : Fin 3}

theorem AtRound.view (h : AtRound u n R t q d) (k : AtRound u n R t q e) :
    View n d.f d.a e.f e.a :=
  ⟨h.prior.trans k.prior.symm,h.key.trans k.key.symm⟩

theorem AtRound.committed_eq (h : AtRound u n R t q d) (k : AtRound u n R t q e)
    (lt : rootStep l < n) :
    committed l u d.L d.f = committed l u e.L e.f := by
  obtain ⟨i,hi,hd⟩ := h.prefix
  obtain ⟨j,hj,he⟩ := k.prefix
  rw [← recovered_eq h.clean h.seed u lt hd,← recovered_eq k.clean k.seed u lt he,
    hi,hj,(past_eq (h.view k).prior lt).1]

theorem AtRound.x_eq (h : AtRound u n R t q d) (k : AtRound u n R t q e)
    (bound : 288 ≤ n) : d.x = e.x := by
  obtain ⟨i,hi,hd⟩ := h.prefix
  obtain ⟨j,hj,he⟩ := k.prefix
  obtain ⟨v,hv⟩ := h.table
  obtain ⟨w,hw⟩ := k.table
  exact (h.view k).upper_openings (l := 0) (le_trans (by decide) bound)
    h.clean k.clean hd he (hi.trans hj.symm) v w (hv.trans hw.symm) h.hx k.hx

theorem AtRound.y_eq (h : AtRound u n R t q d) (k : AtRound u n R t q e)
    (bound : 339 ≤ n) : d.y = e.y := by
  obtain ⟨i,hi,hd⟩ := h.prefix
  obtain ⟨j,hj,he⟩ := k.prefix
  obtain ⟨v,hv⟩ := h.table
  obtain ⟨w,hw⟩ := k.table
  exact (h.view k).upper_openings (l := 1) (le_trans (by decide) bound)
    h.clean k.clean hd he (hi.trans hj.symm) v w (hv.trans hw.symm) h.hy k.hy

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

variable (u : Assignment keys) (L : Log) (f : Front) (a : Answers)

def initialReject : Tup E2 (rounds 0) → Prop :=
  let initialValue := historyInit (past f a 220)
  Reject 0 u L f (incomingFirst f a) initialValue.1 initialValue.2.toE2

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

def pickTuple {m : Nat} (C : Finset (Tup E2 m)) (cs : List Wire.Check) : Tup E2 m :=
  if h : ∃ T ∈ C, passes cs T then h.choose else 0

theorem pickTuple_eq {m : Nat} (C : Finset (Tup E2 m)) (cs : List Wire.Check) (T : Tup E2 m)
    (uniq : ∀ X Y, X ∈ C → Y ∈ C → passes cs X → passes cs Y → X = Y)
    (cand : T ∈ C) (pass : passes cs T) : pickTuple C cs = T := by
  have ex : ∃ P ∈ C, passes cs P := ⟨T,cand,pass⟩
  rw [pickTuple,dite_eq_left ex]
  exact uniq _ T ex.choose_spec.1 cand ex.choose_spec.2 pass

def firstChoice (u : Assignment keys) (w : Words 0 u) (cs : List Wire.Check) : Tup E2 (rounds 0) :=
  pickTuple (candidates 0 u w) cs

variable {u : Assignment keys} {L : Log} {f : Front} {a : Answers}

theorem AtRound.first_choice {d e : UpperTrace} {R t : Log} {q : ByteArray}
    (h : AtRound u 219 R t q d) (k : AtRound u 219 R t q e) :
    firstChoice u (committed 0 u d.L d.f) (incomingFirst d.f d.a) =
    firstChoice u (committed 0 u e.L e.f) (incomingFirst e.f e.a) := by
  unfold incomingFirst
  rw [h.committed_eq k (by decide : rootStep 0 < 219),
    (h.view k).sample_list 3 6 45 6 (by decide) (by decide)]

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

open Table (rest)
open Lvm.FS RecursionFast.PaperTheorem
open OpeningDraw (grind)
open scoped NNReal
variable {s : Sites} {w : Windows} {L : Log} {vk c : Digest} {p : Proof}
    {f : Front} {a : Answers} {b : Wire.Base} {x y : Wire.Opened} {j : Nat}

open OpeningDraw (start)

theorem other_logged (u : Assignment keys) (other : Plan)
    (clean : ¬ Merkle.Bad L) (ok : (Wire.verify Wire.decision vk c p).runLog L = some true)
    (hd : Wire.decode vk c p = some f) (rep : Merkle.replay L f 358 0 .empty #[] = some a)
    (front : Wire.front f a = some b) (hx : Openings L f a 0 x) (hy : Openings L f a 1 y)
    (miss : ¬ Hit (dispatch vk other) 0 (rest keys L))
    (lo : 3 ≤ j) (lt : j < 358) :
    ∃ R t q, AtRound (complete L u) j R t q ⟨L,f,a,x,y,b⟩ ∧ history R q = t ∧
      ¬ Seen q (other R q).accept (rest keys L) ∧ Entry (rest keys L) f a j := by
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
  refine ⟨_,_,_,⟨rfl,key.symm,⟨i,hpre.symm,pastLog⟩,⟨u,rfl⟩,clean,seed,
    Merkle.decoded_layout hd,front,hx,hy⟩,hist,?_,prior j lt⟩
  intro seen
  apply miss
  refine ⟨k,Nat.zero_le _,hk,?_⟩
  have route : dispatch vk other ((rest keys L).take k) (rest keys L)[k].1 =
      other ((rest keys L).take k) (rest keys L)[k].1 := by
    rw [key] at hist ⊢
    exact dispatch_trace vk other (Merkle.decoded_layout hd) (decoded_raw_size hd) lo lt
      (sublog_clean nd (List.take_sublist _ _)) hist
  rw [route]
  exact seen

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
open Deferred (density)
open ProbePath

/-- The zero polynomial has no entries in Polynomial.roots. Thus this
event only charges an accidental zero of a nonzero batch polynomial. -/
def batchWindow (P : E2[X]) : Finset (Draw 1) :=
  ground (by decide) (foldThreshold 219) (fun x => x 0) P.roots.toFinset

theorem batch_price :
    (foldThreshold 219 / (2:ℝ≥0)^64) * reserve 4 ≤ Deferred.rate := by
  have bound : foldThreshold 219 * 4 * 2^139 ≤ 2022 * (2^64 * 2^128) := by decide +kernel
  rw [reserve,card_E2,Nat.cast_pow,Nat.cast_ofNat,Deferred.rate,div_mul_div_comm,
    div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast bound

theorem batch_window_rate (P : E2[X]) (h : P.natDegree ≤ 4) :
    density (batchWindow P) ≤ Deferred.rate := by
  have count : P.roots.toFinset.card ≤ 4 :=
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans h)
  have inj : Function.Injective (fun x : Fin 1 → E2 => (x 0,())) := by
    intro x y he
    funext i
    rw [Subsingleton.elim i (0 : Fin 1)]
    exact (Prod.mk.inj he).1
  unfold batchWindow
  refine (ground_rate (n := 1) (by decide) (foldThreshold 219) (fun x => x 0)
    P.roots.toFinset (fun _ => ()) inj (by simp [Fintype.card_fun])).trans ?_
  refine le_trans (mul_le_mul_of_nonneg_left ?_ bot_le)
    batch_price
  unfold density reserve
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr count) bot_le

theorem batch_window_clear (P : E2[X]) (a : Answers)
    (pow : grind (ans a 219) < foldThreshold 219)
    (miss : segment a 219 1 ∉ batchWindow P)
    (he : P.eval (Wire.draw a 219).toE2 = 0) : P = 0 := by
  by_contra hn
  rw [batchWindow,DenseFolds.ground_mem] at miss
  exact miss ⟨pow,Multiset.mem_toFinset.mpr ((mem_roots hn).mpr he)⟩

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.V Lvm6.VBMulti Lvm6.Ride Lvm6.PhB Lvm6.Ty Lvm6.Subfield32.Fast Finset
open Lvm6.KBB Lvm6.KBB.Four.Fast
open Lvm6.SPB Lvm.Typed
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1300000
open Lvm6 Lvm6.KBB.Four Lvm6.SPB Lvm6.ProgB Lvm6.FrobK Lvm.E2V
open Table (Assignment)

def frontClaims (b : Wire.Base) : List FClaim :=
  (phaseClaims b).1 :: (phaseClaims b).2

theorem front_claims_length (b : Wire.Base) : (frontClaims b).length = 4 := by
  obtain ⟨p,mu,rl⟩ := b
  rfl

theorem initial_batch_claims (b : Wire.Base) (gamma : FE2) :
    initialBatch b gamma = batchF gamma (frontClaims b) := by
  obtain ⟨p,mu,rl⟩ := b
  rfl

theorem claims_dec_injective : Function.Injective (List.map FClaim.dec) := by
  intro cs ds
  induction cs generalizing ds with
  | nil => cases ds <;> simp
  | cons c cs ih =>
    cases ds with
    | nil => simp
    | cons d ds =>
      simp only [List.map_cons,List.cons.injEq]
      exact fun h => ⟨claim_dec_injective h.1,by apply ih; exact h.2⟩

/-- At request 219 replay already fixes the four input claims.
No batching challenge is included in this view. -/
theorem AtRound.front_claims {u : Assignment keys} {R t : Log} {q : ByteArray}
    {d e : UpperTrace} (h : AtRound u 219 R t q d) (k : AtRound u 219 R t q e) :
    frontClaims d.b = frontClaims e.b := by
  have v := h.view k
  obtain ⟨hg,hc⟩ := (front_checks h.front).1
  have left := front_phase_replay hg hc h.front
  have right := front_phase_replay hg hc k.front
  have hh := congrArg (hdrView P17B) (v.header_eq h.layout k.layout)
  have hm : Wire.msg d.f 2 0 = Wire.msg e.f 2 0 := by
    rw [Wire.msg,Wire.msg,v.bytes_eq (by decide : 2 ≤ 219)]
  have he := v.events_eq (v.raw_take h.layout k.layout (event_limit_bound h.layout))
  rw [hh,hm,he] at left
  have eq := congrArg Prod.fst (Option.some.inj (left.symm.trans right))
  have hd : (phaseClaims d.b).1.dec = (phaseClaims e.b).1.dec := congrArg Prod.fst eq
  have ht : (phaseClaims d.b).2.map FClaim.dec = (phaseClaims e.b).2.map FClaim.dec :=
    congrArg Prod.snd eq
  refine claims_dec_injective ?_
  rw [frontClaims,frontClaims,List.map_cons,List.map_cons,hd,ht]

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
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open Lvm.E2V

def claimGap (T : Tup E2 6) (c : FClaim) : E2 :=
  cubeWeight (cubeExtension c) T - c.v.toE2

def batchResidual (T : Tup E2 6) : List FClaim → E2[X]
  | [] => 0
  | c :: cs => C (claimGap T c) + X * batchResidual T cs

theorem cube_weight_affine (g h : List E2 → E2) (z : E2) (T : Tup E2 6) :
    cubeWeight (fun xs => g xs + z * h xs) T = cubeWeight g T + z * cubeWeight h T := by
  simp only [cubeWeight,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
    add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]

theorem cube_batch_cons (gamma : FE2) (c : FClaim) (cs : List FClaim) :
    cubeExtension (batchF gamma (c :: cs)) =
      fun xs => cubeExtension c xs + gamma.toE2 * cubeExtension (batchF gamma cs) xs := by
  funext xs
  simp only [cubeExtension,batchF_dec,Lvm6.Ring.batch_fst,List.map_cons,Lvm6.Ring.polyEvalF_cons]
  split
  · ring
  · simp

theorem claim_gap_cons (T : Tup E2 6) (gamma : FE2) (c : FClaim) (cs : List FClaim) :
    claimGap T (batchF gamma (c :: cs)) =
      claimGap T c + gamma.toE2 * claimGap T (batchF gamma cs) := by
  have v : (batchF gamma (c :: cs)).v.toE2 =
      c.v.toE2 + gamma.toE2 * (batchF gamma cs).v.toE2 := by
    change (batchF gamma (c :: cs)).dec.2 =
      c.dec.2 + gamma.toE2 * (batchF gamma cs).dec.2
    simp only [batchF_dec,Lvm6.Ring.batch_snd,List.map_cons,Lvm6.Ring.polyEvalF_cons]
    ring
  unfold claimGap
  rw [cube_batch_cons,cube_weight_affine,v]
  ring

theorem batch_residual_eval (T : Tup E2 6) (gamma : FE2) (cs : List FClaim) :
    claimGap T (batchF gamma cs) = (batchResidual T cs).eval gamma.toE2 := by
  induction cs with
  | nil =>
    have zero : cubeExtension (batchF gamma []) = fun _ => 0 := by
      funext xs
      simp [cubeExtension,batchF_dec,Lvm6.Ring.batch_fst,polyEvalF]
    have v : (batchF gamma []).v.toE2 = 0 := by
      change (batchF gamma []).dec.2 = 0
      simp [batchF_dec,Lvm6.Ring.batch_snd,polyEvalF]
    rw [claimGap,zero,v,batchResidual,eval_zero]
    simp [cubeWeight]
  | cons c cs ih =>
    rw [claim_gap_cons,ih,batchResidual,eval_add,eval_C,eval_mul,eval_X]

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

open Lvm.E2V
theorem batchResidual_degree (T : Tup E2 6) (cs : List FClaim) :
    (batchResidual T cs).natDegree ≤ cs.length := by
  induction cs with
  | nil => simp [batchResidual]
  | cons c cs ih =>
    rw [batchResidual,List.length_cons]
    refine natDegree_add_le_of_degree_le ?_ ?_
    · simp
    · exact natDegree_mul_le.trans (by rw [natDegree_X]; omega)

theorem batchResidual_zero (T : Tup E2 6) (cs : List FClaim) (zero : batchResidual T cs = 0) :
    ∀ c ∈ cs, claimGap T c = 0 := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [batchResidual] at zero
    obtain ⟨head,tail⟩ := batch_strip zero
    exact List.forall_mem_cons.mpr ⟨head,ih tail⟩

def frontPoly (u : Assignment keys) (d : UpperTrace) :=
  batchResidual (firstChoice u (committed 0 u d.L d.f) (incomingFirst d.f d.a)) (frontClaims d.b)

theorem AtRound.front_poly {u : Assignment keys} {d e : UpperTrace} {R t : Log} {q : ByteArray}
    (h : AtRound u 219 R t q d) (k : AtRound u 219 R t q e) :
    frontPoly u d = frontPoly u e := by
  unfold frontPoly
  rw [h.first_choice k,h.front_claims k]

def frontEvent (u : Assignment keys) (R t : Log) (q : ByteArray) : Finset (Draw 1) :=
  if h : ∃ d, AtRound u 219 R t q d then batchWindow (frontPoly u h.choose) else ∅

theorem front_event_rate (u : Assignment keys) (R t : Log) (q : ByteArray) :
    density (frontEvent u R t q) ≤ Deferred.rate := by
  unfold frontEvent
  split
  next h =>
    apply batch_window_rate
    exact (batchResidual_degree _ _).trans (front_claims_length h.choose.b).le
  next => simp [density]

theorem AtRound.front_event {u : Assignment keys} {d : UpperTrace} {R t : Log} {q : ByteArray}
    (h : AtRound u 219 R t q d) :
    frontEvent u R t q = batchWindow (frontPoly u d) := by
  have ex : ∃ e, AtRound u 219 R t q e := ⟨d,h⟩
  rw [frontEvent,dite_eq_left ex,ex.choose_spec.front_poly h]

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

def frontPlan (u : Assignment keys) (other : Plan) : Plan := fun R q =>
  let t := history R q
  if t.length = 219 then ⟨1,frontEvent u R t q⟩ else other R q

theorem front_plan_rate (u : Assignment keys) (other : Plan) (R : Log) (q : ByteArray)
    (bound : (history R q).length ≠ 219 →
      density (other R q).accept ≤ allowance u + 1 / 2^139) :
    density (frontPlan u other R q).accept ≤ allowance u + 1 / 2^139 := by
  unfold frontPlan
  dsimp only
  by_cases h : (history R q).length = 219
  · rw [ite_eq_left h]
    exact (front_event_rate _ _ _ _).trans (rate_allowance u)
  · rw [ite_eq_right h]
    exact bound h

variable {L : Log} {vk c : Digest} {p : Proof} {f : Front} {a : Answers}
  {b : Wire.Base} {x y : Wire.Opened}

theorem single_seen {R : Log} {a : Answers} {f : Front} {q : ByteArray} {A : Finset (Draw 1)}
    (nd : ¬ FullBad R) (entry : Entry R f a 219) (key : request f a 219 = q)
    (bad : segment a 219 1 ∈ A) : Seen q A R := by
  subst q
  exact ⟨nd,segment a 219 1,bad,entry.1,True.intro⟩

set_option linter.constructorNameAsVariable false in
theorem front_logged (u : Assignment keys) (other : Plan)
    (clean : ¬ Merkle.Bad L) (ok : (Wire.verify Wire.decision vk c p).runLog L = some true)
    (hd : Wire.decode vk c p = some f) (rep : Merkle.replay L f 358 0 .empty #[] = some a)
    (front : Wire.front f a = some b) (hx : Openings L f a 0 x) (hy : Openings L f a 1 y)
    (miss : ¬ Hit (dispatch vk (frontPlan (complete L u) other)) 0 (rest keys L)) :
    grind (ans a 219) < foldThreshold 219 ∧
    segment a 219 1 ∉ batchWindow (frontPoly (complete L u) ⟨L,f,a,x,y,b⟩) := by
  obtain ⟨R,t,q,h,hist,avoid,entry⟩ := other_logged (j := 219) u _ clean ok hd rep front hx hy
    miss (by decide) (by decide)
  have len : t.length = 219 := h.prior ▸ past_length f a 219
  refine ⟨Or.resolve_left entry.2 (Nat.ne_of_gt (by decide +kernel : 0 < foldThreshold 219)),?_⟩
  unfold frontPlan at avoid
  rw [hist] at avoid
  dsimp only at avoid
  rw [ite_eq_left len,h.front_event] at avoid
  generalize batchWindow (frontPoly (complete L u) ⟨L,f,a,x,y,b⟩) = A at avoid ⊢
  intro hit
  apply avoid
  have full : ¬ FullBad L := fun e => clean (.inl e)
  exact single_seen (A := A) (f := f) (a := a) (sublog_clean full List.filter_sublist) entry h.key hit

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
open Lvm.E2V
variable {L : Log} {vk c : Digest} {p : Proof} {f : Front} {a : Answers}
  {b : Wire.Base} {x y : Wire.Opened}

theorem realized_gap (q : FClaim) (T : Tup E2 (rounds 0))
    (h : (realizeBatch q).1 T = (realizeBatch q).2.toE2) : claimGap T q = 0 :=
  sub_eq_zero.mpr h

theorem initial_gap (u : Assignment keys) (L : Log) (T : Tup E2 (rounds 0))
    (layout : Merkle.ReplayLayout f) (front : Wire.front f a = some b)
    (accepted : ¬ initialReject u L f a T) :
    (batchResidual T (frontClaims b)).eval (Wire.draw a 219).toE2 = 0 := by
  obtain ⟨hg,hc⟩ := (front_checks front).1
  have eq := history_batch hg hc layout front
  have el := of_not_not accepted
  dsimp only [initialReject,Reject,Eligible] at el
  have he := el.2.2
  rw [eq,batchRule] at he
  have gap := realized_gap _ T he
  rw [initial_batch_claims] at gap
  exact (batch_residual_eval T (Wire.draw a 219) (frontClaims b)).symm.trans gap

theorem front_unbatch (u : Assignment keys) (other : Plan)
    (clean : ¬ Merkle.Bad L) (ok : (Wire.verify Wire.decision vk c p).runLog L = some true)
    (hd : Wire.decode vk c p = some f) (rep : Merkle.replay L f 358 0 .empty #[] = some a)
    (front : Wire.front f a = some b) (hx : Openings L f a 0 x) (hy : Openings L f a 1 y)
    (miss : ¬ Hit (dispatch vk (frontPlan (complete L u) other)) 0 (rest keys L)) :
    let T := firstChoice (complete L u) (committed 0 (complete L u) L f) (incomingFirst f a)
    ¬ initialReject (complete L u) L f a T → ∀ q ∈ frontClaims b, claimGap T q = 0 := by
  intro T accepted
  obtain ⟨pow,avoid⟩ := front_logged u other clean ok hd rep front hx hy miss
  have eq := initial_gap (complete L u) L T (Merkle.decoded_layout hd) front accepted
  exact batchResidual_zero T (frontClaims b)
    (batch_window_clear _ a pow avoid eq)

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
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open Lvm6.Balanced.Basis
open Lvm.Nb (coeffsAt)
open Lvm6.Subfield32.Whir
open Lvm6.Subfield32.Fast

theorem grid_sum (g : Nat → E2) :
    (∑ i : Fin (2^22), g i.val) =
      ∑ j ∈ range 256, ∑ r ∈ range 64, ∑ b ∈ range 16, ∑ a ∈ range 16,
        g (r*65536+(16*(16*j+b)+a)) := by
  rw [Fin.sum_univ_eq_sum_range g, show (2:Nat)^22 = 64 * 65536 by decide,
    Lvm.E2V.sum_range_mulK, Finset.sum_comm (s := range 256) (t := range 64)]
  refine sum_congr rfl fun r _ => ?_
  rw [show (65536:Nat) = (256 * 16) * 16 by decide, Lvm.E2V.sum_range_mulK,
    Lvm.E2V.sum_range_mulK]
  refine sum_congr rfl fun j _ => sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  rw [Nat.mul_comm _ r]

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
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open Lvm6.Balanced.Basis
open Lvm.Nb (coeffsAt)
open Lvm6.Subfield32.Whir
open Lvm6.Subfield32.Fast

theorem append_bool_point (m n a b x : Nat) (lo : x % 2^m = a) (hi : x / 2^m = b) :
    Lvm6.boolPt m a ++ Lvm6.boolPt n b = Lvm6.boolPt (m+n) x := by
  rw [Lvm6.Dup.boolPt_add,← Lvm6.Dup.boolPt_mod m x,lo,hi]

theorem base_cube_point (a b j r : Nat) (ha : a < 16) (hb : b < 16) (hj : j < 256) :
    ((cubePtF 4 a ++ cubePtF 4 b) ++ cubePtF 8 j ++ cubePtF 6 r).map FE2.toE2 =
      Lvm6.boolPt 22 (r*65536+(16*(16*j+b)+a)) := by
  simp only [List.map_append,cubePtF_eq_bitsF,decBits,Lvm6.Dup.bitsF_eq_boolPt]
  rw [append_bool_point 4 4 a b (16*b+a) (by omega) (by omega),
    append_bool_point (4+4) 8 (16*b+a) j (16*(16*j+b)+a) (by omega) (by omega),
    append_bool_point (4+4+8) 6 (16*(16*j+b)+a) r
      (r*65536+(16*(16*j+b)+a)) (by omega) (by omega)] <;> rfl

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
open Lvm.Nb (coeffsAt)

theorem inverse_zero_base (n s j : Nat) :
    coeffsAt Lvm6.Subfield32.point 16 n s (fun _ => (0 : K)) j = 0 := by
  induction n generalizing s j with
  | zero => rfl
  | succ n ih =>
    simp only [coeffsAt]
    split <;> simp only [ih,sub_self,mul_zero]

theorem grid_coeff_im (P : Tup E2 6)
    (h : ∀ i, P i = (Solver.component (Samples.project 0 0) (P i)).map (algebraMap K E2))
    (r j : Nat) : (laneCoefficient 6 16 r j P).im = 0 := by
  have zero (i : Nat) :
      Samples.project 1 1 ((P (laneBits 6 r)).eval
        (algebraMap K E2 (Lvm6.Subfield32.point i))) = 0 := by
    rw [h (laneBits 6 r),eval_map,eval₂_at_apply] <;> rfl
  change Samples.project 1 1 (laneCoefficient 6 16 r j P) = 0
  simp only [laneCoefficient,LinearMap.coe_mk,AddHom.coe_mk,inverse_component,zero]
  exact inverse_zero_base 16 0 j

/-- Each lane contributes the 65536 coefficients read on the base grid. -/
def gridStack (P : Tup E2 6) : Stack := fun n =>
  (laneCoefficient 6 16 (n / 65536) (n % 65536) P).re

theorem grid_stack_read (P : Tup E2 6) (r j : Nat) (hj : j < 65536) :
    gridStack P (r*65536+j) = (laneCoefficient 6 16 r j P).re := by
  rw [gridStack,show (r*65536+j)/65536 = r by omega,
    show (r*65536+j)%65536 = j by omega]

theorem grid_stack_coeff (P : Tup E2 6)
    (h : ∀ i, P i = (Solver.component (Samples.project 0 0) (P i)).map (algebraMap K E2))
    (r j : Nat) (hj : j < 65536) :
    laneCoefficient 6 16 r j P = algebraMap K E2 (gridStack P (r*65536+j)) := by
  rw [grid_stack_read P r j hj]
  exact QuadraticAlgebra.ext rfl (grid_coeff_im P h r j)

theorem grid_stack_message (P : Tup E2 6) :
    Message 0 (P ∘ lanes 0) (childMessage (gridStack P)) := by
  intro k hk j hj
  have eq := lane_component (l := 0) (P := P) (grid_read_message 0 (P ∘ lanes 0)) k hk j hj
  rw [← eq,childMessage,stW,grid_stack_read _ _ _ (show j < 65536 from hj)] <;> rfl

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

/-- More than the degree many distinct embedded sites with embedded
values force the entire polynomial to descend to the base field. -/
theorem poly_real_of_agreement {n : Nat} (dom : Fin n ↪ E2)
    (base : ∀ i, ∃ x : K, dom i = algebraMap K E2 x)
    (T : E2[X]) (S : Finset (Fin n)) (many : T.natDegree < S.card)
    (real : ∀ i ∈ S, ∃ y : K, T.eval (dom i) = algebraMap K E2 y) :
    T = (Solver.component (Samples.project 0 0) T).map (algebraMap K E2) := by
  let Q := Solver.component (Samples.project 0 0) T
  have small : (Q.map (algebraMap K E2)).natDegree ≤ T.natDegree := by
    rw [natDegree_map]
    exact Solver.component_deg (Samples.project 0 0) T
  refine Polynomial.eq_of_degrees_lt_of_eval_index_eq (s := S) (v := dom)
    dom.injective.injOn (degree_le_natDegree.trans_lt (by exact_mod_cast many))
    (degree_le_natDegree.trans_lt (by exact_mod_cast small.trans_lt many)) ?_
  intro i hi
  obtain ⟨x,hx⟩ := base i
  obtain ⟨y,hy⟩ := real i hi
  rw [hx] at hy ⊢
  rw [eval_map,eval₂_at_apply,Solver.component_eval (algebraMap K E2)
    (Samples.project 0 0) (Samples.project_linear 0 0),hy] <;> rfl

/-- This includes the unused lanes and the default empty payload for
a row whose wire shape fails. Neither can introduce an extension limb. -/
theorem base_lane_real (row : ByteArray) (j : Nat) :
    ∃ y : K, (Wire.lane 0 row j).toE2 = algebraMap K E2 y := by
  simp only [Wire.lane,show (0 != 0 : Bool) = false by decide,Bool.false_eq_true,ite_false]
  split_ifs
  all_goals first
    | exact ⟨_,toE2_ofK' _⟩
    | exact ⟨0,by simp⟩

theorem candidate_real_of_lanes {l : Fin 3} {u : Assignment keys} {L : Log} {f : Front}
    {P : Tup E2 (rounds l)} (hp : P ∈ candidates l u (committed l u L f))
    (size : Samples.degree l < agreementFloor l)
    (real : ∀ row j, ∃ y : K, (Wire.lane l.val row j).toE2 = algebraMap K E2 y)
    (r : Fin (rounds l) → Bool) :
    P r = (Solver.component (Samples.project 0 0) (P r)).map (algebraMap K E2) := by
  obtain ⟨s,_,hs⟩ := mem_biUnion.mp hp
  obtain ⟨hd,ha⟩ := (mem_tupleList _ _ _ _ _).mp hs
  refine poly_real_of_agreement (chart (point l u) s.property)
    (fun i => ⟨wK (point l u (rowAt (point l u) s.val i).val),rfl⟩)
    (P r) _ (lt_of_le_of_lt (hd r)
      (lt_of_lt_of_le size ha)) ?_
  intro i hi
  rw [(mem_agree _ _ _ _).mp hi r]
  exact real (chartPayload L f (rowAt (point l u) s.val i).val) (laneNo (rounds l) r)

set_option linter.constructorNameAsVariable false in
theorem base_candidate_real {u : Assignment keys} {L : Log} {f : Front}
    {P : Tup E2 (rounds 0)} (hp : P ∈ candidates 0 u (committed 0 u L f))
    (r : Fin (rounds 0) → Bool) :
    P r = (Solver.component (Samples.project 0 0) (P r)).map (algebraMap K E2) := by
  have H := @candidate_real_of_lanes 0 u L f P
  generalize candidates 0 u (committed 0 u L f) = C at H hp
  exact H hp (by decide) base_lane_real r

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
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

open Lvm6.Balanced.Basis
open Lvm.Nb (coeffsAt)
open Lvm6.Subfield32.Whir
open Lvm6.Subfield32.Fast

theorem grid_claim (P : Tup E2 6)
    (real : ∀ i, P i = (Solver.component (Samples.project 0 0) (P i)).map (algebraMap K E2))
    (q : FClaim) (gap : claimGap P q = 0) :
    Lvm6.StackClaim6.Holds 22 q.dec (gridStack P) := by
  let g := fun i : Nat => q.dec.1 (Lvm6.boolPt 22 i) * algebraMap K E2 (gridStack P i)
  change (∑ i : Fin (2^22), g i.val) = q.v.toE2
  unfold claimGap at gap
  rw [grid_sum g, ← sub_eq_zero.mp gap]
  simp only [cubeWeight,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  refine sum_congr rfl fun j hj => sum_congr rfl fun r _ =>
    sum_congr rfl fun b hb => sum_congr rfl fun a ha => ?_
  simp only [mem_range] at ha hb hj
  rw [base_cube_point a b j r ha hb hj,grid_stack_coeff P real _ _ (by omega)]
  simp only [g,cubeExtension,Lvm6.boolPt,List.length_map,List.length_range,ite_true]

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
open Lvm.E2V
variable {L : Log} {vk c : Digest} {p : Proof} {f : Front} {a : Answers}
  {b : Wire.Base} {x y : Wire.Opened}

theorem dense_candidates (l : Fin 3) (u : Assignment keys) (w : Words l u) :
    DensePruning.candidates l u w = candidates l u w := by
  unfold DensePruning.candidates candidates
  have eq : DensePruning.listsAt l u w = listsAt l u w := by
    funext s
    unfold DensePruning.listsAt listsAt DensePruning.agreement agreementFloor
    rfl
  rw [eq]

theorem initial_grid {u : Assignment keys} {T : Tup E2 (rounds 0)}
    (accepted : ¬ initialReject u L f a T)
    (gaps : ∀ q ∈ frontClaims b, claimGap T q = 0) :
    Message 0 (T ∘ lanes 0) (childMessage (gridStack T)) ∧
    ∀ q ∈ frontClaims b, Lvm6.StackClaim6.Holds 22 q.dec (gridStack T) := by
  have el := of_not_not accepted
  dsimp only [initialReject,Reject,Eligible] at el
  rw [dense_committed,dense_candidates] at el
  have real := @base_candidate_real u L f T
  generalize candidates 0 u (committed 0 u L f) = C at real el
  exact ⟨grid_stack_message T,fun q h => grid_claim T (real el.1) q (gaps q h)⟩

theorem front_grid (u : Assignment keys) (other : Plan)
    (clean : ¬ Merkle.Bad L) (ok : (Wire.verify Wire.decision vk c p).runLog L = some true)
    (hd : Wire.decode vk c p = some f) (rep : Merkle.replay L f 358 0 .empty #[] = some a)
    (front : Wire.front f a = some b) (hx : Openings L f a 0 x) (hy : Openings L f a 1 y)
    (miss : ¬ Hit (dispatch vk (frontPlan (complete L u) other)) 0 (rest keys L)) :
    let T := firstChoice (complete L u) (committed 0 (complete L u) L f) (incomingFirst f a)
    ¬ initialReject (complete L u) L f a T →
    Message 0 (T ∘ lanes 0) (childMessage (gridStack T)) ∧
    ∀ q ∈ frontClaims b, Lvm6.StackClaim6.Holds 22 q.dec (gridStack T) := by
  intro T accepted
  exact initial_grid accepted (front_unbatch u other clean ok hd rep front hx hy miss accepted)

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
open Lvm.E2V
variable {L : Log} {vk c : Digest} {p : Proof} {f : Front} {a : Answers}
  {b : Wire.Base} {x y : Wire.Opened}

/-- The sixth sample response and its message are in the prefix at 45.
No opening-phase response participates in selecting this stack. -/
theorem AtRound.phase_stack {u : Assignment keys} {R t : Log} {q : ByteArray}
    {d e : UpperTrace} {n : Nat} (h : AtRound u n R t q d) (k : AtRound u n R t q e)
    (early : 45 ≤ n) :
    gridStack (firstChoice u (committed 0 u d.L d.f) (incomingFirst d.f d.a)) =
      gridStack (firstChoice u (committed 0 u e.L e.f) (incomingFirst e.f e.a)) := by
  unfold incomingFirst
  rw [h.committed_eq k (lt_of_lt_of_le (by decide : rootStep 0 < 45) early),
    (h.view k).sample_list 3 6 45 6 early early]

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

/-- Fix the stack once, before the first phase draw. There is no list
multiplicity in this instance of the reference phase theorem. -/
noncomputable def gridSpec (hg : guard6 = true) (x : Hdr) (y : E2) (s : Stack) :
    Spec (openingPhase base6.Ti x y)
      (fun _ => ¬ eligibleStack base6.Ti x y s)
      (fun out _ => ¬ phaseHolds out s) Lvm6.εI 0 0 := by
  have inst := instOkB_dep_fast hg x
  have hd := phaseDoom base6.Ti inst.ok inst.lay (Lvm6.Subfield32.Snd.staticB hg []).comReg x y
  let C := fun _ : List Ev => ({s} : Set Stack)
  let spec := (hd C (fun _ => True) (fun _ => True)
    (fun _ _ _ => rfl) (fun _ _ => Set.subsingleton_singleton)).some
  refine spec.mono ?_ ?_ le_rfl le_rfl le_rfl
  · intro h bad
    exact ⟨trivial,fun t ht ok => bad ((show t = s from ht) ▸ ok.1)⟩
  · intro out h doomed holds
    exact doomed s (Set.mem_singleton _) ⟨holds,trivial⟩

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

variable {b : Wire.Base} {f : Front} {a : Answers} {q : Stack}

theorem front_claims_phase (holds : ∀ c ∈ frontClaims b, Lvm6.StackClaim6.Holds 22 c.dec q) :
    phaseHolds (phaseDec (phaseClaims b)) q := by
  refine ⟨holds (phaseClaims b).1 List.mem_cons_self,?_⟩
  intro c hc
  change c ∈ (phaseClaims b).2.map FClaim.dec at hc
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
  exact holds d (List.mem_cons_of_mem _ hd)

/-- The phase output on this replay satisfies the reference postcondition
for the stack extracted from the base interpolation grid. -/
theorem grid_phase_replay (front : Wire.front f a = some b) {T : Tup E2 6}
    (holds : ∀ c ∈ frontClaims b, Lvm6.StackClaim6.Holds 22 c.dec (gridStack T)) :
    ∃ out, replayP (openingPhase base6.Ti (hdrView P17B (hdrBytesB f.raw))
        (Wire.msg f 2 0).toE2) ((Wire.events f a).map (NV.val f.raw)) = some (out,[]) ∧
      phaseHolds out (gridStack T) := by
  obtain ⟨hg,hc⟩ := (front_checks front).1
  exact ⟨phaseDec (phaseClaims b),front_phase_replay hg hc front,front_claims_phase holds⟩

theorem grid_node {x : Hdr} {y : E2} {vk c : Digest}
    (front : Wire.front f a = some b)
    (hc : c = nodeStmt x.c' (leafStmt x.h x.n.toNat)) (hvk : x.vk = vk) (hb : x.b = 1)
    (eligible : eligibleStack base6.Ti x y q) :
    Rel (Wire.probe.acc vk) c (XB.witOfB x q) := by
  apply Wire.rel_preserves
  have eq : Cert.VScU3 Cert.VSc6 = Cert.VSc6 := by
    funext a b p
    simp only [Cert.VScU3,ite_self]
  have ok := Lvm6.KBB.Four.node (front_checks front).1.1 Cert.VSc6
    vk c hc hvk hb eligible.1 eligible.2
  rwa [eq] at ok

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

variable {vk c : Digest} {p : Proof} {f : Front}

theorem grid_header_checks (hd : Wire.decode vk c p = some f) :
    12082 ≤ p.size ∧ Wire.digest (Basis.parseHdr p) 88 = vk ∧
    c = nodeStmt (Wire.digest (Basis.parseHdr p) 56)
      (leafStmt (Wire.digest (Basis.parseHdr p) 24) 131072) := by
  rw [Wire.decode,Option.bind_eq_some_iff] at hd
  obtain ⟨_,h,_⟩ := hd
  unfold Wire.unpackFront at h
  obtain ⟨_,size,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,key,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,stmt,_⟩ := Option.bind_eq_some_iff.mp h
  refine ⟨?_,?_,?_⟩
  · by_contra hn
    simp [guard,hn] at size
  · by_contra hn
    unfold Basis.parseHdr at hn
    simp [guard,hn] at key
  · by_contra hn
    unfold Basis.parseHdr at hn
    simp [guard,nodeStmtF_eq,leafStmtF_eq,Ne.symm hn] at stmt

theorem grid_header_bytes (hd : Wire.decode vk c p = some f) :
    hdrBytesB f.raw = bl (Basis.parseHdr p) := by
  have len : (layoutBytes p layoutHeader).length = 824 := by
    rw [layoutBytes_size,show layoutHeader.length = 103 by decide]
  rw [hdrBytesB_eq,← decoded_raw hd,parseHdr_bytes p (grid_header_checks hd).1]
  change (layoutBytes p layout).take 824 = _
  rw [layout,layoutBytes_append,List.take_left' len]

theorem grid_digest_bytes (p : Proof) (k : Nat) :
    rdD (bl p) k = Wire.digest p k := by
  apply Vector.ext
  intro i hi
  simp only [rdD,dg,Wire.digest,Vector.getElem_ofFn,List.getD_eq_getElem?_getD,
    List.getElem?_drop,Lvm.Replay.bl,Array.getElem?_toList] <;> rfl

private abbrev gridPrefix := pushU64 (pushU64 Wire.magic 1) 131072

private theorem grid_prefix_length : (bl gridPrefix).length = 24 := by decide +kernel

theorem grid_header_digest (p : Proof) (size : 12082 ≤ p.size) (k : Nat) (hk : k ≤ 64) :
    rdD (bl (Basis.parseHdr p)) (24+k) = Wire.digest p (3+k) := by
  have middle : (bl (p.extract 3 99)).length = 96 := by
    rw [← size_bl,ByteArray.size_extract]
    omega
  apply Vector.ext
  intro i hi
  rw [← grid_digest_bytes]
  simp only [rdD,dg,Vector.getElem_ofFn,List.getD_eq_getElem?_getD,List.getElem?_drop,
    Basis.parseHdr,bl_append,List.append_assoc]
  have pre := grid_prefix_length
  unfold gridPrefix at pre
  rw [List.getElem?_append_right (by omega),pre,show 24+k+i-24 = k+i by omega,
    List.getElem?_append_left (by omega),bl_extract,List.getElem?_take_of_lt (by omega),
    List.getElem?_drop,Nat.add_assoc]

private theorem grid_prefix_read (tail : List UInt8) (k : Nat) (hk : k+8 ≤ 24) :
    rdU64 (bl gridPrefix ++ tail) k = rdU64 (bl gridPrefix) k := by
  have e : (fun i : Fin 8 => (((bl gridPrefix ++ tail).drop k).getD i.val 0).toFin) =
      fun i : Fin 8 => (((bl gridPrefix).drop k).getD i.val 0).toFin := by
    funext i
    rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_drop,
      List.getElem?_drop,List.getElem?_append_left (by rw [grid_prefix_length]; omega)]
  unfold rdU64 kOfBytes
  rw [e]

theorem grid_header_numbers (p : Proof) :
    rdU64 (bl (Basis.parseHdr p)) 8 = 1 ∧
    (rdU64 (bl (Basis.parseHdr p)) 16).toNat = 131072 := by
  simp only [Basis.parseHdr,bl_append,List.append_assoc]
  rw [grid_prefix_read _ 8 (by decide),grid_prefix_read _ 16 (by decide)]
  rw [rdU64_eq_one,toNat_rdU64]
  decide +kernel

theorem grid_header (hd : Wire.decode vk c p = some f) :
    let x := hdrView P17B (hdrBytesB f.raw)
    x.n.toNat = 131072 ∧ x.c' = Wire.digest p 35 ∧ x.h = Wire.digest p 3 ∧
    c = nodeStmt x.c' (leafStmt x.h x.n.toNat) ∧ x.vk = vk ∧ x.b = 1 := by
  obtain ⟨size,key,stmt⟩ := grid_header_checks hd
  obtain ⟨flag,len⟩ := grid_header_numbers p
  rw [grid_header_bytes hd]
  dsimp only [hdrView]
  refine ⟨len,grid_header_digest p size 32 (by decide),grid_header_digest p size 0 (by decide),
    ?_,(grid_digest_bytes _ _).trans key,flag⟩
  rw [len,grid_digest_bytes,grid_digest_bytes]
  exact stmt

theorem grid_node_decoded {a : Answers} {b : Wire.Base} {q : Stack}
    (hd : Wire.decode vk c p = some f) (front : Wire.front f a = some b)
    (eligible : eligibleStack base6.Ti (hdrView P17B (hdrBytesB f.raw)) (Wire.msg f 2 0).toE2 q) :
    Rel (Wire.probe.acc vk) c (XB.witOfB (hdrView P17B (hdrBytesB f.raw)) q) := by
  obtain ⟨_,_,_,hc,hvk,hb⟩ := grid_header hd
  exact grid_node front hc hvk hb eligible

end
end Lvm6.Balanced.Adaptive

