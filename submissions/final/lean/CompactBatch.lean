import CompactHalving
import Lvm6TowerBridge
import Lvm6FSCert

namespace Packed674.Compact.Batch
open Packed674.Halving Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32
open LeanVM.Parameters LeanVM.Protocol.Compile
set_option autoImplicit false
set_option maxHeartbeats 850000

noncomputable def σ (k : ℕ) : E2 ≃+* E2 where
  toFun := frobE2 k
  invFun := invFrobE2 k
  left_inv := invFrobE2_frobE2 k
  right_inv := frobE2_invFrobE2 k
  map_mul' := frobE2_mul k
  map_add' := frobE2_add k

theorem σ_add (a b : ℕ) (x : E2) : σ (a+b) x = σ a (σ b x) := by
  change frobE2 _ _ = frobE2 _ (frobE2 _ _)
  rw [frobE2,frobE2,frobE2,← pow_mul,← pow_add,Nat.add_comm]

theorem σ_zero (x : E2) : σ 0 x = x := by
  change frobE2 0 x = x
  simp [frobE2]

def decode (s : State FE2) : State E2 :=
  ⟨fun i => (s.weights i).toE2, s.target.toE2⟩

def step (h : ℕ) (s : State FE2) (m r : FE2) : State FE2 :=
  ⟨fun j => if j.val % (2*h) < h then s.weights j
    else s.weights j * invFrobFE2 (j.val % h) r,
   s.target - frobFE2 h m + r*m⟩

theorem step_decode (h : ℕ) (s : State FE2) (m r : FE2) :
    decode (step h s m r) = update σ h (decode s) m.toE2 r.toE2 := by
  unfold decode step update
  congr 1
  · funext j
    by_cases b : j.val % (2*h) < h <;> simp only [b, ↓reduceIte, toE2_mul',toE2_invFrobFE2]; rfl
  · rw [toE2_add',toE2_sub',toE2_mul',toE2_frobFE2]
    rfl

/-- After the five halvings one threshold draw batches the remaining
    scalar with the typed claim. The typed weight is one. -/
def threshold : ℕ := 1350901668993603

def scale {F : Type} [Mul F] (s : State F) (a : F) : State F :=
  ⟨fun j => a * s.weights j, a * s.target⟩

noncomputable def program : ℕ → State E2 → VerifierProgram (State E2)
  | 0,s => e2SampleT threshold >>= fun a => pure (scale s a)
  | n+1,s => e2Read >>= fun m => e2Sample 1 >>= fun r =>
    program n (update σ (2^n) s m r)

def fast : ℕ → State FE2 → VF (State FE2)
  | 0,s => VF.bind (fE2SampleT threshold) fun a => VF.pure (scale s a)
  | n+1,s => VF.bind fReadF fun m => VF.bind (fE2Sample 1) fun r =>
    fast n (step (2^n) s m r)

theorem twin (n : ℕ) (s : State FE2) :
    TwinF decode (program n (decode s)) (fast n s) := by
  induction n generalizing s with
  | zero =>
    rw [program,fast]
    refine tw_bind (tw_e2SampleT threshold) fun a => tw_pure ?_
    simp only [decode,scale,toE2_mul']
  | succ n ih =>
    rw [program,fast]
    refine tw_bind tw_e2Read fun m => tw_bind (tw_e2Sample 1) fun r => ?_
    rw [← step_decode]
    exact ih _

def verify (c : FE2) := fast 5 ⟨fun _ => 1,c⟩

theorem verify_twin (c : FE2) :
    TwinF decode (program 5 (initial c.toE2)) (verify c) := by
  have h := twin 5 ⟨fun _ => 1,c⟩
  simpa only [verify,decode,initial,toE2_one'] using h

end Packed674.Compact.Batch

namespace Packed674.Compact.Batch
open Packed674.Halving Lvm Lvm.E2V Lvm6 Lvm6.V
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Whir.Sound Polynomial
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 850000

private theorem single (P : E2 → Prop) (one : ∀ a b, P a → P b → a = b) :
    avgE (fun c => indE (powOK 1 c ∧ P (e2OfE c))) ≤ errG 1 1 := by
  classical
  by_cases hit : ∃ a, P a
  · obtain ⟨a,ha⟩ := hit
    have ne : (X : E2[X]) ≠ Polynomial.C a := fun h => by
      have := congrArg natDegree h
      simp at this
    refine (avgE_mono fun c => indE_mono fun h => ⟨h.1, ?_⟩).trans
      (sampleG_escape (by decide : 1 ≤ 64) ne (by simp) (by simp))
    rw [eval_X,eval_C]
    exact one _ _ h.2 ha
  · exact (avgE_le_of_le fun _ => (indE_of_not fun h => hit ⟨_,h.2⟩).le).trans zero_le

variable {β : Type} [Finite β] {C : List Ev → Set β} {ε : ℝ≥0∞}
variable (st : Stable C) (card : ∀ h, (C h).ncard ≤ 1)
    (budget : ((1 : ℕ) : ℝ≥0∞) * errG 1 1 + 0 ≤ ε)
    (t : β → Fin 32 → E2) (u : β → E2)

def correct (n : ℕ) (s : State E2) (q : β) :=
  value σ (t q) (2^n) s = s.target ∧ u q = 0

def closed (s : State E2) (q : β) :=
  (∑ j, s.weights j * t q j) + u q = s.target

omit [Finite β] in
private theorem scale_single (s : State E2) (q : β) (bad : ¬ correct t u 0 s q) :
    avgE (fun c => indE (powOKT threshold c ∧ closed t u (scale s (e2OfE c)) q)) ≤ errG 1 1 := by
  refine (avgE_mono fun c => indE_mono fun h => ⟨(powOKT_two_pow (by decide : 1 ≤ 64) c).mp
    (lt_of_lt_of_le h.1 (by decide : threshold ≤ 2^(64-1))),h.2⟩).trans
    (single (fun a => closed t u (scale s a) q) ?_)
  intro a b ha hb
  by_contra ne
  simp only [closed,scale,finish σ (t q) σ_zero] at ha hb
  have eq := congrArg₂ (· - ·) ha hb
  rw [add_sub_add_right_eq_sub,← sub_mul,← sub_mul] at eq
  have good := mul_left_cancel₀ (sub_ne_zero.mpr ne) eq
  rw [good] at ha
  exact bad ⟨good,add_left_cancel (ha.trans (add_zero _).symm)⟩

include st card budget in
noncomputable def scale_spec (s : State E2) :
    Spec (program 0 s) (Doomed C (correct t u 0 s))
      (fun z => Doomed C (closed t u z)) ε 0 0 := by
  rw [program]
  refine Spec.bind' (Post := fun a => Doomed C (closed t u (scale s a))) (p := e2SampleT threshold) (T := 0) ?_ (fun a => Spec.ret (Post := fun z => Doomed C (closed t u z)) (scale s a))
  unfold e2SampleT
  exact (doomRead st _ budget).bind' fun _ =>
    (doomSample (εmax := ε) (T := 0) st card (correct t u 0 s)
      (fun c q => powOKT threshold c ∧ closed t u (scale s (e2OfE c)) q)
      (errG 1 1) (scale_single t u s)).bind' fun c =>
      (Spec.require (Post := fun _ h => Doomed C (closed t u (scale s (e2OfE c))) h)
        (fun _ hd hp q hq ha => hd q hq ⟨hp,ha⟩)).bind' fun _ =>
        Spec.ret (Post := fun a => Doomed C (closed t u (scale s a))) (e2OfE c)

include st card budget in
noncomputable def spec : (n : ℕ) → (s : State E2) →
    Spec (program n s) (Doomed C (correct t u n s))
      (fun z => Doomed C (closed t u z)) ε 0 0
  | 0,s => scale_spec st card budget t u s
  | n+1,s => by
    rw [program]
    refine (e2ReadSpec (T := 0) st _ zero_le).bind' fun m =>
      (doomE2SampleSpec st card (g := 1) (correct t u (n+1) s)
        (fun r => correct t u n (update σ (2^n) s m r)) (errG 1 1) ?_ budget).bind' fun r =>
        spec n (update σ (2^n) s m r)
    intro q bad
    apply single (fun r => correct t u n (update σ (2^n) s m r) q)
    intro a b ha hb
    refine unique_draw σ (t q) σ_add _ (by positivity) s m a b ?_ ha.1 hb.1
    intro h
    apply bad
    exact ⟨by rw [pow_succ',h],ha.2⟩

end Packed674.Compact.Batch
