import BalancedProof0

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

structure RoundData where
  cs : List Check
  advice : Nat → FE2
  u : E2
  v : E2
  x : E2
  y : E2

def RoundData.next (r : RoundData) (σ : E2) (t : E2 × E2) :=
  foldClaim σ t.1 t.2 r.u r.v r.x r.y

def invariant (Q : Wd E2 n m) (W : Tup E2 m →ₗ[E2] E2) (σ : E2) (A d : Nat)
    (B : Tup E2 m → Prop) (cs : List Check) : Prop :=
  TViol dom Q W σ A d (fun P => B P ∧ passes cs P)

def Escapes (Q : Wd E2 n (m+1)) (W : Tup E2 (m+1) →ₗ[E2] E2) (σ : E2)
    (A d : Nat) (B : Tup E2 (m+1) → Prop) (r : RoundData) (t : E2 × E2) : Prop :=
  ¬ TViol dom (foldQ dom t.1 t.2 Q) (foldFn W t.1) (r.next σ t) A d
    (fun P => pullT dom Q A d t.1 t.2 B P ∧ Updated (sampleAt m r.cs r.advice) t P)

theorem step_good (Q : Wd E2 n (m+1)) (W : Tup E2 (m+1) →ₗ[E2] E2) (σ : E2)
    (A d : Nat) (B : Tup E2 (m+1) → Prop) (r : RoundData) (a b : FE2)
    (h : ¬ Escapes dom Q W σ A d B r (a.toE2,b.toE2)) :
    invariant dom (foldQ dom a.toE2 b.toE2 Q) (foldFn W a.toE2)
      (r.next σ (a.toE2,b.toE2)) A d (pullT dom Q A d a.toE2 b.toE2 B)
      (advance r.cs a b r.advice) := by
  intro P hd ha hp
  exact (not_not.mp h) P hd ha ⟨hp.1,(updated_iff _ _ _ _ _).mpr hp.2⟩

theorem step_count (Q : Wd E2 n (m+1)) (W : Tup E2 (m+1) →ₗ[E2] E2) (σ : E2)
    (A d : Nat) (B : Tup E2 (m+1) → Prop) (r : RoundData)
    (pairs : Finset (Tup E2 m × Tup E2 m)) (exc : Finset (E2 × E2))
    (near : ∀ p ∈ pairs, DegLE d (joinT p.1 p.2) ∧
      A-1 ≤ (agree dom (joinT p.1 p.2) Q).card)
    (lift : ∀ t ∉ exc, ∀ P : Tup E2 m, DegLE d P →
      A ≤ (agree dom P (foldQ dom t.1 t.2 Q)).card → Updated (sampleAt m r.cs r.advice) t P →
      ∃ p ∈ pairs, NearT dom Q d (agree dom P (foldQ dom t.1 t.2 Q)) (joinT p.1 p.2) ∧
        P = fun j => p.2 j + lin t.1 t.2 * p.1 j)
    (hv : invariant dom Q W σ (A-1) d B r.cs) :
    (univ.filter (Escapes dom Q W σ A d B r)).card ≤
      exc.card + pairs.card * (2 * Fintype.card E2) := by
  refine le_trans (card_le_card ?_) (descent dom Q W (sampleAt m r.cs r.advice) B σ r.u r.v r.x r.y A d pairs exc near lift ?_)
  · intro t ht
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ht).2⟩
  intro P hd ha hp
  exact hv P hd ha ⟨hp.1,(incoming_iff _ _ _).mp hp.2⟩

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
structure Move where
  r : RndF
  fresh : List Check
  advice : Nat → FE2
  deriving Inhabited

def Move.data (e : Move) (cs : List Check) : RoundData :=
  ⟨cs ++ e.fresh,e.advice,e.r.u₀.toE2,e.r.w.toE2,e.r.c₀.toE2,e.r.c₁.toE2⟩

def Move.pair (e : Move) : E2 × E2 := (e.r.α.toE2,e.r.β.toE2)

def Move.update (e : Move) (cs : List Check) :=
  advance (cs ++ e.fresh) e.r.α e.r.β e.advice

def moveAt (f : Front) (a : Answers) (m k n seed off : Nat) : Move :=
  let fields := Wire.msg f k
  ⟨⟨fields off,fields (off+1),fields (off+2),fields (off+3),Wire.draw a k,Wire.draw a (k+1)⟩,
    Wire.samples f a seed m k n,fun i => fields (off+4+i)⟩

def remaining : List Move → List Check → List Check
  | [], cs => cs
  | e :: es, cs => remaining es (e.update cs)

def endWeight : (m : Nat) → List Move → (Tup E2 m →ₗ[E2] E2) → (Tup E2 0 →ₗ[E2] E2)
  | 0, _, W => W
  | m+1, es, W => endWeight m es.tail (foldFn W (es.headD default).r.α.toE2)

variable {n : Nat} (dom : Fin n ↪ E2)

def roundLoss {m : Nat} (Q : Wd E2 n (m+1)) (W : Tup E2 (m+1) →ₗ[E2] E2)
    (σ : E2) (A d : Nat) (B : Tup E2 (m+1) → Prop) (r : RoundData) : Finset (E2 × E2) :=
  if invariant dom Q W σ (A-1) d B r.cs then univ.filter (Escapes dom Q W σ A d B r) else ∅

theorem advance_invariant {m : Nat} (Q : Wd E2 n (m+1)) (W : Tup E2 (m+1) →ₗ[E2] E2)
    (σ : E2) (A d : Nat) (B : Tup E2 (m+1) → Prop) (cs : List Check) (e : Move)
    (hv : invariant dom Q W σ (A-1) d B cs)
    (ok : e.pair ∉ roundLoss dom Q W σ A d B (e.data cs)) :
    invariant dom (foldQ dom e.pair.1 e.pair.2 Q) (foldFn W e.pair.1)
      ((e.data cs).next σ e.pair) A d (pullT dom Q A d e.pair.1 e.pair.2 B) (e.update cs) := by
  have added : invariant dom Q W σ (A-1) d B (e.data cs).cs := by
    intro P hd ha hp
    exact hv P hd ha ⟨hp.1,((passes_append cs e.fresh P).mp hp.2).1⟩
  rw [roundLoss,ite_eq_left added] at ok
  exact step_good dom Q W σ A d B (e.data cs) e.r.α e.r.β
    (fun h => ok (mem_filter.mpr ⟨mem_univ _,h⟩))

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
variable {n : Nat} (dom : Fin n ↪ E2)

def noLoss (l : Fin 3) (d : Nat) :
    (m : Nat) → List Move → List Check → Wd E2 n m → (Tup E2 m →ₗ[E2] E2) →
    E2 → (Tup E2 m → Prop) → Prop
  | 0, _, _, _, _, _, _ => True
  | m+1, es, cs, Q, W, σ, B =>
    let e := es.headD default
    let A := cut l m
    e.pair ∉ roundLoss dom Q W σ A d B (e.data cs) ∧
    noLoss l d m es.tail (e.update cs) (foldQ dom e.pair.1 e.pair.2 Q)
      (foldFn W e.pair.1) ((e.data cs).next σ e.pair) (pullT dom Q A d e.pair.1 e.pair.2 B)

theorem forward (l : Fin 3) (d m : Nat) (es : List Move) (cs : List Check)
    (Q : Wd E2 n m) (W : Tup E2 m →ₗ[E2] E2) (σ : E2) (B : Tup E2 m → Prop)
    (len : es.length = m) (hv : invariant dom Q W σ (cut l m) d B cs)
    (ok : noLoss dom l d m es cs Q W σ B) :
    invariant dom (foldAll dom m (es.map Move.r) Q) (endWeight m es W)
      (foldsC m ((es.map Move.r).map RndF.dec) σ) (cut l 0) d
      (pullAll dom (cut l) d m (es.map Move.r) Q B) (remaining es cs) := by
  induction m generalizing es cs σ with
  | zero =>
    have : es = [] := List.eq_nil_of_length_eq_zero len
    subst es
    exact hv
  | succ m ih =>
    cases es with
    | nil => simp at len
    | cons e es =>
      have a : cut l (m+1) = cut l m - 1 := by unfold cut; omega
      rw [a] at hv
      rw [noLoss] at ok
      have step := advance_invariant dom Q W σ (cut l m) d B cs e hv ok.1
      simp only [List.map_cons,foldAll,endWeight,foldsC,pullAll,remaining,List.tail_cons,List.headD_cons]
      exact ih es _ _ _ _ _ (by simpa using len) step ok.2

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
def firstMoves (f : Front) (a : Answers) : List Move :=
  [moveAt f a 6 220 0 0 0,
   moveAt f a 5 228 1 222 1,
   moveAt f a 4 235 1 230 1,
   moveAt f a 3 241 1 237 1,
   moveAt f a 2 246 1 243 1,
   moveAt f a 1 250 1 248 1]

def incomingFirst (f : Front) (a : Answers) := Wire.samples f a 3 6 45 6

def middleMoves (f : Front) (a : Answers) : List Move :=
  [moveAt f a 4 288 0 0 0,
   moveAt f a 3 294 1 290 1,
   moveAt f a 2 299 1 296 1,
   moveAt f a 1 303 1 301 1]

def incomingMiddle (f : Front) (a : Answers) := Wire.samples f a 252 4 282 6

def lastMoves (f : Front) (a : Answers) : List Move :=
  [moveAt f a 4 339 0 0 0,
   moveAt f a 3 345 1 341 1,
   moveAt f a 2 350 1 347 1,
   moveAt f a 1 354 1 352 1]

def incomingTop (f : Front) (a : Answers) := Wire.samples f a 305 4 335 6

set_option maxHeartbeats 2200000 in
theorem first_schedule (f : Front) (a : Answers) :
    (firstMoves f a).map Move.r = wireRounds f a 0 ∧
    remaining (firstMoves f a) (incomingFirst f a) =
      (Wire.rounds f a 6 (incomingFirst f a) [(220,0,0,0),(228,1,222,1),(235,1,230,1),(241,1,237,1),(246,1,243,1),(250,1,248,1)]).2 := by
  exact ⟨rfl,rfl⟩

theorem middle_schedule (f : Front) (a : Answers) :
    (middleMoves f a).map Move.r = wireRounds f a 1 ∧
    remaining (middleMoves f a) (incomingMiddle f a) =
      (Wire.rounds f a 4 (incomingMiddle f a) [(288,0,0,0),(294,1,290,1),(299,1,296,1),(303,1,301,1)]).2 := by
  exact ⟨rfl,rfl⟩

theorem last_schedule (f : Front) (a : Answers) :
    (lastMoves f a).map Move.r = wireRounds f a 2 ∧
    remaining (lastMoves f a) (incomingTop f a) =
      lastChecks f a := by
  exact ⟨rfl,rfl⟩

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
open Wire (Check)

def ForwardLayer (l : Fin 3) (u : Assignment keys) (L : Log) (f : Front)
    (es : List Move) (cs : List Check) (W : Tup E2 (rounds l) →ₗ[E2] E2)
    (σ : E2) (B : Tup E2 (rounds l) → Prop) : Prop :=
  ∀ S, ∀ hs : S ∈ masks (point l u),
    let dom := chart (point l u) hs
    let Q := rowWord (point l u) S L f
    invariant dom Q W σ (agreementFloor l) (Samples.degree l) B cs ∧
    noLoss dom l (Samples.degree l) (rounds l) es cs Q W σ B

theorem forward_layer {u : Assignment keys} {es : List Move} {cs : List Check}
    {W : Tup E2 (rounds l) →ₗ[E2] E2} {σ : E2} {B : Tup E2 (rounds l) → Prop}
    (sched : es.map Move.r = wireRounds f a l)
    (h : ForwardLayer l u L f es cs W σ B) :
    SampledInvariant l u L f a B (endWeight (rounds l) es W)
      (foldsC (rounds l) ((wireRounds f a l).map RndF.dec) σ) (remaining es cs) := by
  intro S hs dom Q
  obtain ⟨start,ok⟩ := h S hs
  have len : es.length = rounds l := by
    rw [← List.length_map (f := Move.r),sched,RowFold.wireRounds_length]
  have initialValue : cut l (rounds l) = agreementFloor l := by unfold cut; omega
  have step := forward dom l (Samples.degree l) (rounds l) es cs Q W σ B len
    (by rw [initialValue]; exact start) ok
  rw [sched] at step
  exact step

theorem chain_of_forward {vk c : Digest} {u : Assignment keys} {low : LowRule}
    {x y z : Wire.Opened} (hd : Wire.decode vk c p = some f)
    (ok : Wire.decision f a x y z = true)
    (start : ∀ b, Wire.front f a = some b →
      let s := Wire.finalState f a x y b
      ∃ (B : Tup E2 (rounds 2) → Prop) (W : Tup E2 (rounds 2) →ₗ[E2] E2),
        ForwardLayer 2 u L f (lastMoves f a) (incomingTop f a) W s.1.toE2 B ∧
        endWeight (rounds 2) (lastMoves f a) W (fun _ => rowTarget 2 p (fun _ _ => 0)) = s.2.toE2 ∧
        ∀ T, DegLE (Samples.degree 2) T → ¬ B T →
          TopLanes vk c p u L f a low (T ∘ lanes 2)) :
    ChainClaim vk c p u L f a low := by
  apply chain_of_terminal hd ok
  intro b hb
  obtain ⟨B,W,st,weight,out⟩ := start b hb
  refine ⟨B,endWeight (rounds 2) (lastMoves f a) W,?_,weight,out⟩
  have h := forward_layer (last_schedule f a).1 st
  rw [(last_schedule f a).2] at h
  exact h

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

abbrev Probe (m : Nat) := E2 × (Fin m → E2)
variable {m : Nat}

def probeValue (P : Tup E2 m) (t : Probe m) : E2 := tensor t.1 t.2 P
def tensorZeros (P : Tup E2 m) : Finset (Probe m) := univ.filter fun t => probeValue P t = 0

def halfLanes (P : Tup E2 (m+1)) (b : Bool) : Tup E2 m := fun v => P (Fin.cons b v)
def strip (t : Probe (m+1)) : Probe m := (t.1,Fin.tail t.2)

theorem strip_inj {x y : Probe (m+1)} (hs : strip x = strip y) (hh : x.2 0 = y.2 0) : x = y := by
  have hf := congrArg Prod.fst hs
  refine Prod.ext hf ?_
  funext i
  cases i using Fin.cases with
  | zero => exact hh
  | succ i => exact congrFun (congrArg Prod.snd hs) i

theorem probe_step (P : Tup E2 (m+1)) (t : Probe (m+1)) :
    probeValue P t = probeValue (halfLanes P true) (strip t) +
      t.2 0 * probeValue (halfLanes P false) (strip t) := by
  simp only [probeValue,tensor,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.coe_mk,
    AddHom.coe_mk,LinearMap.smul_apply,smul_eq_mul,strip]
  rfl

theorem zero_strip (P : Tup E2 (m+1)) (b : Bool) {x y : Probe (m+1)}
    (hx : probeValue P x = 0) (hy : probeValue P y = 0)
    (nz : probeValue (halfLanes P b) (strip x) ≠ 0) (hs : strip x = strip y) :
    x = y := by
  rw [probe_step] at hx hy
  rw [← hs] at hy
  have hn : probeValue (halfLanes P false) (strip x) ≠ 0 := by
    intro e
    rw [e,mul_zero,add_zero] at hx
    cases b
    · exact nz e
    · exact nz hx
  exact strip_inj hs (mul_right_cancel₀ hn (add_left_cancel (hx.trans hy.symm)))

theorem strip_count (P : Tup E2 (m+1)) (b : Bool) :
    (tensorZeros P).card ≤ (tensorZeros (halfLanes P b)).card * Fintype.card E2 +
      Fintype.card (Probe m) := by
  let Z := tensorZeros P
  let B := tensorZeros (halfLanes P b)
  rw [← card_filter_add_card_filter_not (s := Z) (fun x => strip x ∈ B)]
  refine Nat.add_le_add ?_ ?_
  · rw [← card_univ (α := E2),← card_product]
    refine card_le_card_of_injOn (fun x => (strip x,x.2 0)) ?_ ?_
    · exact fun x hx => mem_product.mpr ⟨(mem_filter.mp hx).2,mem_univ _⟩
    · intro x _ y _ he
      exact strip_inj (congrArg Prod.fst he) (congrArg Prod.snd he)
  · rw [← card_univ]
    refine card_le_card_of_injOn strip (fun i _ => mem_univ _) ?_
    intro x hx y hy hs
    obtain ⟨zx,bx⟩ := mem_filter.mp hx
    exact zero_strip P b (mem_filter.mp zx).2 (mem_filter.mp (mem_filter.mp hy).1).2
      (fun h => bx (mem_filter.mpr ⟨mem_univ _,h⟩)) hs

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

variable {m d : Nat}

theorem probe_card (m : Nat) : Fintype.card (Probe m) = Fintype.card E2 ^ (m+1) := by
  unfold Probe
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,pow_succ']

theorem zeros_base (P : Tup E2 0) (nz : P Fin.elim0 ≠ 0) :
    (tensorZeros P).card ≤ (P Fin.elim0).natDegree := by
  let e : Probe 0 ↪ E2 :=
    ⟨Prod.fst, fun _ _ he => Prod.ext he (Subsingleton.elim _ _)⟩
  apply card_filter_eval_eq_zero_le e nz
  intro t ht
  exact (mem_filter.mp ht).2

theorem tensor_bound (P : Tup E2 m) (deg : DegLE d P) (nz : P ≠ 0) :
    (tensorZeros P).card ≤ (d+m) * Fintype.card E2 ^ m := by
  induction m with
  | zero =>
    have ne : P Fin.elim0 ≠ 0 := by
      intro h
      apply nz
      funext i
      rw [Subsingleton.elim i Fin.elim0]
      exact h
    simpa using (zeros_base P ne).trans (deg _)
  | succ m ih =>
    obtain ⟨v,hv⟩ : ∃ v, P v ≠ 0 := by
      by_contra! h
      exact nz (funext h)
    have ne : halfLanes P (v 0) ≠ 0 := by
      intro h
      have hh := congrFun h (Fin.tail v)
      simp only [halfLanes,Fin.cons_self_tail,Pi.zero_apply] at hh
      exact hv hh
    have prev := ih _ (fun j => deg (Fin.cons (v 0) j)) ne
    refine le_trans (strip_count P (v 0)) ((Nat.add_le_add_right (Nat.mul_le_mul_right _ prev) _).trans ?_)
    rw [probe_card,pow_succ]
    exact le_of_eq (by ring)

def collisionsAt (P Q : Tup E2 m) : Finset (Probe m) :=
  univ.filter fun t => probeValue P t = probeValue Q t

theorem collision_bound (P Q : Tup E2 m) (dp : DegLE d P) (dq : DegLE d Q) (ne : P ≠ Q) :
    (collisionsAt P Q).card ≤ (d+m) * Fintype.card E2 ^ m := by
  have deg : DegLE d (P-Q) := fun i =>
    (natDegree_sub_le (P i) (Q i)).trans (max_le (dp i) (dq i))
  refine le_trans (card_le_card ?_) (tensor_bound _ deg (sub_ne_zero.mpr ne))
  intro t ht
  exact mem_filter.mpr ⟨mem_univ _,by rw [probeValue,map_sub]; exact sub_eq_zero.mpr (mem_filter.mp ht).2⟩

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

abbrev Remainder := K × (Fin 8 → Fin UInt8.size)

def spare (a : Digest) : Remainder :=
  ((eSplit (chalOf a)).2,fun i => (a[24+i.val]'(by omega)).toFin)

def fieldDraw (a : Digest) := (fe2OfAns a).toE2

theorem digest_inj {a b : Digest} (h : fieldDraw a = fieldDraw b) (s : spare a = spare b) :
    a = b := by
  have tail := congrArg Prod.snd s
  have limb := congrArg Prod.fst s
  apply chalOf_injective
  refine Prod.ext (eSplit.injective (Prod.ext ?_ limb)) tail
  change e2OfE (chalOf a) = e2OfE (chalOf b)
  rw [e2OfE_chal,e2OfE_chal]
  exact h

theorem digest_factor : Fintype.card Digest = Fintype.card E2 * Fintype.card Remainder := by
  have hk : Fintype.card K = 2^64 := by rw [Fintype.card_congr BF64.equivFin,Fintype.card_fin]
  unfold Remainder
  rw [fintype_card_digest,card_E2,Fintype.card_prod,hk,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_fin]
  decide +kernel

def readProbe {m : Nat} (d : Draw (m+1)) : Probe m :=
  (fieldDraw (d 0),fun j => fieldDraw (d j.succ))

def pairSize (m : Nat) := (m+1)+(m+1)

def readTwo (m : Nat) (d : Draw (pairSize m)) : Probe m × Probe m :=
  (readProbe (fun i => d (Fin.castAdd (m+1) i)),readProbe (fun i => d (Fin.natAdd (m+1) i)))

theorem read_inj {m : Nat} {d e : Draw (m+1)} (eq : readProbe d = readProbe e)
    (s : ∀ i, spare (d i) = spare (e i)) : d = e := by
  funext i
  apply digest_inj _ (s i)
  cases i using Fin.cases with
  | zero => exact congrArg Prod.fst eq
  | succ i => exact congrFun (congrArg Prod.snd eq) i

theorem two_inj (m : Nat) :
    Function.Injective (fun d : Draw (pairSize m) => (readTwo m d,spare ∘ d)) := by
  intro d e h
  obtain ⟨eq,s⟩ := Prod.mk.inj h
  have le := read_inj (m := m) (d := fun i => d (Fin.castAdd (m+1) i))
    (e := fun i => e (Fin.castAdd (m+1) i)) (congrArg Prod.fst eq)
    (fun i => congrFun s (Fin.castAdd (m+1) i))
  have re := read_inj (m := m) (d := fun i => d (Fin.natAdd (m+1) i))
    (e := fun i => e (Fin.natAdd (m+1) i)) (congrArg Prod.snd eq)
    (fun i => congrFun s (Fin.natAdd (m+1) i))
  funext i
  exact Fin.addCases (fun j => congrFun le j) (fun j => congrFun re j) i

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive.DensePruning
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds)
open Samples (Position)
open Table (Assignment)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
set_option exponentiation.threshold 2048
noncomputable section

variable {m d : Nat}

/-- The first four probes in a six-sample seed. Probes may coincide. -/
abbrev Four (m : Nat) := Fin 4 → Probe m

def values (t : Four m) (P : Tup E2 m) : Fin 4 → E2 := fun i => probeValue P (t i)

def ambiguous (C : Finset (Tup E2 m)) : Finset (Four m) :=
  univ.filter fun t => ¬ Set.InjOn (values t) ↑C

theorem unique {C : Finset (Tup E2 m)} {t : Four m} (sep : t ∉ ambiguous C)
    {P Q : Tup E2 m} (hp : P ∈ C) (hq : Q ∈ C) (eq : values t P = values t Q) :
    P = Q := by
  have inj : Set.InjOn (values t) ↑C :=
    of_not_not fun hn => sep (mem_filter.mpr ⟨mem_univ _,hn⟩)
  exact inj hp hq eq

/-- Count ordered pairs in the full union. The four equalities must hold
for the same pair of tuples, including pairs belonging to distinct masks. -/
theorem ambiguous_count (C : Finset (Tup E2 m)) (deg : ∀ P ∈ C, DegLE d P) :
    (ambiguous C).card ≤ C.card^2 * ((d+m) * Fintype.card E2 ^ m)^4 := by
  let pairs := (C ×ˢ C).filter fun z => z.1 ≠ z.2
  let bad := fun z : Tup E2 m × Tup E2 m =>
    Fintype.piFinset fun _ : Fin 4 => collisionsAt z.1 z.2
  have sub : ambiguous C ⊆ pairs.biUnion bad := by
    intro t ht
    have h := (mem_filter.mp ht).2
    unfold Set.InjOn at h
    push Not at h
    obtain ⟨P,hP,Q,hQ,eq,ne⟩ := h
    refine mem_biUnion.mpr ⟨(P,Q),mem_filter.mpr ⟨mem_product.mpr ⟨hP,hQ⟩,ne⟩,?_⟩
    exact Fintype.mem_piFinset.mpr fun i => mem_filter.mpr ⟨mem_univ _,congrFun eq i⟩
  have bound : ∀ z ∈ pairs, (bad z).card ≤ ((d+m) * Fintype.card E2 ^ m)^4 := by
    intro z hz
    obtain ⟨hp,ne⟩ := mem_filter.mp hz
    obtain ⟨a,b⟩ := mem_product.mp hp
    rw [show bad z = Fintype.piFinset (fun _ : Fin 4 => collisionsAt z.1 z.2) from rfl,
      Fintype.card_piFinset_const]
    exact Nat.pow_le_pow_left (collision_bound _ _ (deg _ a) (deg _ b) ne) 4
  have size : pairs.card ≤ C.card^2 :=
    (card_filter_le _ _).trans (by rw [card_product,sq])
  exact (card_le_card sub).trans (card_biUnion_le.trans
    ((sum_le_card_nsmul _ _ _ bound).trans (Nat.mul_le_mul_right _ size)))

theorem four_budget (C : Finset (Tup E2 m)) (deg : ∀ P ∈ C, DegLE d P)
    (budget : C.card^2 * (d+m)^4 * 2^168 ≤ Fintype.card E2 ^ 4) :
    (ambiguous C).card * 2^168 ≤ Fintype.card (Four m) := by
  unfold Four
  rw [Fintype.card_fun,Fintype.card_fin,probe_card,pow_succ (Fintype.card E2) m]
  calc
    _ ≤ C.card^2 * ((d+m) * Fintype.card E2 ^ m)^4 * 2^168 :=
      Nat.mul_le_mul_right _ (ambiguous_count C deg)
    _ = (Fintype.card E2 ^ m)^4 * (C.card^2 * (d+m)^4 * 2^168) := by ring
    _ ≤ (Fintype.card E2 ^ m)^4 * Fintype.card E2 ^ 4 := Nat.mul_le_mul_left _ budget
    _ = _ := (mul_pow _ _ _).symm

def listBits (l : Fin 3) : Nat := if l = 0 then 65 else if l = 1 then 66 else 70
def agreement (l : Fin 3) : Nat := if l = 0 then 252000 else if l = 1 then 23500 else 2080

abbrev Words (l : Fin 3) (u : Assignment keys) :=
  (S : Finset (Position l)) → Wd E2 (area (point l u) S).card (rounds l)

def listsAt (l : Fin 3) (u : Assignment keys) (w : Words l u)
    (s : ↥(masks (point l u))) : Finset (Tup E2 (rounds l)) :=
  tupleList (chart (point l u) s.property) (w s.val) (agreement l) (Samples.degree l)

def candidates (l : Fin 3) (u : Assignment keys) (w : Words l u) : Finset (Tup E2 (rounds l)) :=
  (masks (point l u)).attach.biUnion (listsAt l u w)

variable {l : Fin 3}

theorem candidate_degree (u : Assignment keys) (w : Words l u)
    (P : Tup E2 (rounds l)) (hp : P ∈ candidates l u w) : DegLE (Samples.degree l) P := by
  obtain ⟨s,_,h⟩ := mem_biUnion.mp hp
  exact ((mem_tupleList _ _ _ _ _).mp h).1

theorem candidate_size (u : Assignment keys) (good : ¬ crowded u) (w : Words l u)
    (cap : ∀ s, (listsAt l u w s).card ≤ 2^listBits l) :
    (candidates l u w).card ≤ 2^15 * 2^listBits l := by
  refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ _ (fun s _ => cap s)).trans ?_)
  rw [card_attach,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (masks_card _ (sparse good l)).2

theorem candidate_bound (u : Assignment keys) (good : ¬ crowded u) (w : Words l u)
    (cap : ∀ s, (listsAt l u w s).card ≤ 2^listBits l) :
    (ambiguous (candidates l u w)).card * 2^168 ≤ Fintype.card (Four (rounds l)) := by
  apply four_budget _ (candidate_degree u w)
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left (candidate_size u good w cap) 2))).trans ?_
  rw [card_E2]
  fin_cases l <;> decide +kernel

end
end Lvm6.Balanced.Adaptive.DensePruning

namespace Lvm6.Balanced.Adaptive.DensePruning
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds)
open Wire (Answers Front)
open Table (Assignment)
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

variable {m : Nat}

def blockIndex (i : Fin 4) (j : Fin (m+1)) : Fin (4*(m+1)) :=
  ⟨i.val*(m+1)+j.val,by
    have le : i.val*(m+1)+(m+1) ≤ 4*(m+1) := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ i.isLt
    omega⟩

def readFour (m : Nat) (d : Draw (4*(m+1))) : Four m :=
  fun i => readProbe fun j => d (blockIndex i j)

theorem readFour_inj (m : Nat) :
    Function.Injective (fun d : Draw (4*(m+1)) => (readFour m d,spare ∘ d)) := by
  intro d e h
  obtain ⟨eq,s⟩ := Prod.mk.inj h
  funext x
  let i : Fin 4 := ⟨x.val / (m+1),(Nat.div_lt_iff_lt_mul (by omega)).mpr x.isLt⟩
  let j : Fin (m+1) := ⟨x.val % (m+1),Nat.mod_lt _ (by omega)⟩
  have pos : blockIndex i j = x := by
    apply Fin.ext
    change x.val / (m+1) * (m+1) + x.val % (m+1) = x.val
    rw [Nat.add_comm,Nat.mul_comm (x.val / (m+1))]
    exact Nat.mod_add_div _ _
  have sub := read_inj (m := m) (d := fun j => d (blockIndex i j))
    (e := fun j => e (blockIndex i j)) (congrFun eq i)
    (fun j => congrFun s (blockIndex i j))
  rw [← pos]
  exact congrFun sub j

def drawSet (A : Finset (Four m)) : Finset (Draw (4*(m+1))) :=
  univ.filter fun d => readFour m d ∈ A

theorem draw_bound (A : Finset (Four m))
    (h : A.card * 2^168 ≤ Fintype.card (Four m)) :
    Deferred.density (drawSet A) ≤ (1 : ℝ≥0) / 2^168 := by
  let R := Fin (4*(m+1)) → Remainder
  have count : (drawSet A).card ≤ (A ×ˢ (univ : Finset R)).card :=
    card_le_card_of_injOn _ (fun d hd => mem_product.mpr ⟨(mem_filter.mp hd).2,mem_univ _⟩)
      (readFour_inj m).injOn
  rw [card_product,card_univ] at count
  have eq : Fintype.card (Draw (4*(m+1))) =
      Fintype.card (Four m) * Fintype.card R := by
    unfold Draw Four R
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fun,Fintype.card_fin,
      Fintype.card_fun,Fintype.card_fin,probe_card,digest_factor,mul_pow,← pow_mul,
      Nat.mul_comm (m+1) 4]
  have bound : (drawSet A).card * 2^168 ≤ Fintype.card (Draw (4*(m+1))) := by
    rw [eq]
    refine le_trans (Nat.mul_le_mul_right _ count) ?_
    rw [Nat.mul_right_comm]
    exact Nat.mul_le_mul_right _ h
  rw [Deferred.density,div_le_div_iff₀ (by exact_mod_cast Fintype.card_pos) (by positivity),one_mul]
  exact_mod_cast bound

/-- This covers the full union of candidate tuples over masks before observing
the seed. The supplied words can depend on the entire prior oracle history. -/
theorem candidate_rate {l : Fin 3} (u : Assignment keys) (good : ¬ crowded u)
    (w : Words l u) (cap : ∀ s, (listsAt l u w s).card ≤ 2^listBits l) :
    Deferred.density (drawSet (ambiguous (candidates l u w))) ≤ (1 : ℝ≥0) / 2^168 :=
  draw_bound _ (candidate_bound u good w cap)

/-- Interpret a full tensor check by indexing its axes directly. -/
def checkValue (m : Nat) (c : Wire.Check) : Probe m :=
  (c.z.toE2,fun j => (c.us.getD j.val 0).toE2)

def answers (f : Front) (target : Nat) : Fin 4 → E2 :=
  fun i => (Wire.msg f target i.val).toE2

theorem read_segment (a : Answers) (seed m : Nat) (i : Fin 4) :
    readFour m (segment a seed (4*(m+1))) i =
      let k := seed+i.val*(m+1)
      ((Wire.draw a k).toE2,fun j : Fin m => (Wire.draw a (k+1+j.val)).toE2) := by
  refine Prod.ext ?_ ?_
  · change fieldDraw (ans a (seed+(i.val*(m+1)+0))) = _
    rw [Nat.add_zero]
    rfl
  · funext j
    change fieldDraw (ans a (seed+(i.val*(m+1)+(j.val+1)))) = _
    rw [show seed+(i.val*(m+1)+(j.val+1)) = seed+i.val*(m+1)+1+j.val by omega]
    rfl

theorem sample_values (f : Front) (a : Answers) (seed target : Nat) (P : Tup E2 m)
    (pass : ∀ c ∈ Wire.samples f a seed m target 6,
      probeValue P (checkValue m c) = c.y.toE2) :
    values (readFour m (segment a seed (4*(m+1)))) P = answers f target := by
  funext i
  have hi : i.val < 6 := by omega
  unfold Wire.samples at pass
  have h := pass _ (List.mem_map_of_mem (List.mem_range.mpr hi))
  unfold values
  rw [read_segment]
  have axes (k : Nat) :
      (fun j : Fin m =>
        (((List.range m).map fun t => Wire.draw a (k+1+t)).getD j.val 0).toE2) =
      fun j : Fin m => (Wire.draw a (k+1+j.val)).toE2 := by
    funext j
    rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range j.isLt]
    rfl
  simp only [checkValue,axes] at h
  exact h

theorem unique_passing (f : Front) (a : Answers) (seed target : Nat)
    (C : Finset (Tup E2 m)) (sep : segment a seed (4*(m+1)) ∉ drawSet (ambiguous C))
    {P Q : Tup E2 m} (hp : P ∈ C) (hq : Q ∈ C)
    (passP : ∀ c ∈ Wire.samples f a seed m target 6, probeValue P (checkValue m c) = c.y.toE2)
    (passQ : ∀ c ∈ Wire.samples f a seed m target 6, probeValue Q (checkValue m c) = c.y.toE2) :
    P = Q := by
  exact unique (t := readFour m (segment a seed (4*(m+1))))
    (fun h => sep (mem_filter.mpr ⟨mem_univ _,h⟩)) hp hq
    ((sample_values f a seed target P passP).trans (sample_values f a seed target Q passQ).symm)

end
end Lvm6.Balanced.Adaptive.DensePruning

namespace Lvm6.Balanced.Adaptive.DensePruning
open RecursionFast Lvm.FS Lvm.X RecursionFast.PaperTheorem Finset
open RowFold (rounds)
open Wire (Answers Front)
open Table (rest Assignment complete frozen total)
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

/-- A source sees the fixed public domain table, the previous residual log,
and the current request. It cannot see the first probe answer. -/
abbrev Source := ∀ u : Assignment keys, ∀ l : Fin 3, Log → ByteArray → Words l u

def seed (l : Fin 3) : Nat := if l = 0 then 3 else if l = 1 then 252 else 305

def level (n : Nat) : Fin 3 := if n = 3 then 0 else if n = 252 then 1 else 2

def target (l : Fin 3) : Nat := if l = 0 then 45 else if l = 1 then 282 else 335

theorem seed_window (l : Fin 3) :
    level (seed l) = l ∧ seed l + 4*(rounds l+1) ≤ target l ∧
      seed l + 6*(rounds l+1) = target l ∧ target l < 358 := by
  fin_cases l <;> decide +kernel

/-- The good-table condition is uniform over words, including those
selected as functions of the preceding history. -/
def Good (u : Assignment keys) : Prop :=
  ¬ crowded u ∧ ∀ l : Fin 3, ∀ w : Words l u, ∀ s,
    (listsAt l u w s).card ≤ 2^listBits l

def attempt (source : Source) (u : Assignment keys) : Plan := fun R q =>
  let l := level (history R q).length
  if Good u then
    ⟨4*(rounds l+1),drawSet (ambiguous (candidates l u (source u l R q)))⟩
  else ⟨0,∅⟩

theorem rate (source : Source) (u : Assignment keys) (R : Log) (q : ByteArray) :
    Deferred.density (attempt source u R q).accept ≤ (1 : ℝ≥0) / 2^168 := by
  by_cases h : Good u
  · rw [attempt]

    rw [if_pos h]
    exact candidate_rate u h.1 _ (h.2 _ _)
  · rw [attempt,if_neg h]
    simp [Deferred.density]

/-- At the actual seed index, a clean recorded probe segment either separates
all candidates or gives the retry event at that same request. -/
theorem separated_or_hit (source : Source) (u : Assignment keys) (good : Good u)
    (l : Fin 3) (a : Answers) (R : Log) (clean : ¬ FullBad R)
    (i : Nat) (hi : i < R.length)
    (hist : (history (R.take i) R[i].1).length = seed l)
    (record : Recorded R R[i].1 (segment a (seed l) (4*(rounds l+1)))) :
    segment a (seed l) (4*(rounds l+1)) ∉
      drawSet (ambiguous (candidates l u (source u l (R.take i) R[i].1))) ∨
    Hit (attempt source u) 0 R := by
  apply or_iff_not_imp_left.mpr
  intro hn
  refine ⟨i,Nat.zero_le _,hi,?_⟩
  unfold attempt
  rw [hist,(seed_window l).1]
  dsimp only
  rw [ite_eq_left good]
  exact ⟨clean,_,not_not.mp hn,record⟩

/-- Ambiguity is charged at the request *before* its first answer. The
event allows adversarially interleaved squeezes and arbitrarily many retries
subject to the oracle program's query bound. -/
def risk {α : Type} (source : Source) (_ : α) (L : Log) : ℝ≥0 :=
  (∑ u : Assignment keys, if Hit (attempt source (complete L u)) 0 (rest keys L)
      then (1:ℝ≥0) else 0) / Fintype.card (Assignment keys)

theorem adaptive_seed {α : Type} (source : Source) (p : OProg α) (N : Nat)
    (queries : ∀ H, (p.queries H).length ≤ N) :
    Deferred.payoff (risk source) p [] ≤ N * ((1 : ℝ≥0) / 2^168) := by
  let B := fun u (_ : α) R => Hit (attempt source u) 0 R
  have bound (u) : prob (B u) (frozen u p) [] ≤ N * ((1 : ℝ≥0) / 2^168) :=
    retry_bound (attempt source u) _ (rate source u) _ N []
      (fun H _ => (Table.frozen_queries u H p).trans (queries _))
  have hp : 0 < (Fintype.card (Assignment keys) : ℝ≥0) := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left _ hp
  refine le_trans (scale_mono _ (total B) _ ?_ p []) (Table.average_bound B p _ bound)
  intro x L
  dsimp only [risk,total]
  rw [mul_comm,div_mul_cancel₀ _ hp.ne']

end
end Lvm6.Balanced.Adaptive.DensePruning

namespace Lvm6.Balanced.Adaptive.DensePruning
open RecursionFast Lvm.FS Lvm.X RecursionFast.PaperTheorem Finset
open Wire (Answers Front bytes)
open RowFold (rounds)
open Table (rest Assignment)
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

/-- Only the message array is used by the shared history and segment lemmas. -/
def frame (f : Lvm6.Balanced.Wire.Front) : Front := ⟨f.raw,f.msgs⟩

def Trace (L : Log) (f : Front) (a : Answers) : Prop :=
  ∀ j < 358, (request f a j,ans a j) ∈ L

theorem chain_entries (L : Log) (f : Lvm6.Balanced.Wire.Front) (done : Answers → OProg Bool)
    (n k : Nat) (a : Answers) (size : a.size = k)
    (run : (Lvm6.Balanced.Wire.chain f done n k (previous a k) a).runLog L = some true) :
    ∃ z : Answers, (∀ i < k, z[i]? = a[i]?) ∧
      (∀ i, k ≤ i → i < k+n → (request (frame f) z i,ans z i) ∈ L) ∧
      (done z).runLog L = some true := by
  induction n generalizing k a with
  | zero =>
    rw [Lvm6.Balanced.Wire.chain] at run
    exact ⟨a,fun _ _ => rfl,fun _ _ _ => by omega,run⟩
  | succ n ih =>
    rw [Lvm6.Balanced.Wire.chain,OProg.runLog,Option.bind_eq_some_iff] at run
    obtain ⟨e,he,hr⟩ := run
    split at hr
    next =>
      have st : previous (a.push e.2) (k+1) = Lvm6.Balanced.Wire.bytes e.2 := by
        rw [previous,ite_eq_right (by omega),ans,Nat.add_sub_cancel,Array.getElem?_push,size,ite_eq_left rfl]; rfl
      rw [← st] at hr
      obtain ⟨z,old,new,accept⟩ := ih (k+1) (a.push e.2) (by simp [size]) hr
      have pre (i : Nat) (hi : i < k) : z[i]? = a[i]? := by
        rw [old i (by omega),Array.getElem?_push,ite_eq_right (by omega)]
      refine ⟨z,pre,?_,accept⟩
      intro i lo hi
      rcases Nat.eq_or_lt_of_le lo with eq|lt
      · subst i
        have atK : ans z k = e.2 := by
          rw [ans,old k (by omega),Array.getElem?_push,size,ite_eq_left rfl]; rfl
        have before : previous z k = previous a k := by
          cases k with
          | zero => rfl
          | succ j => simp [previous,ans,pre j (by omega)]
        have key : e.1 = request (frame f) a k := by simpa [request,frame] using List.find?_some he
        unfold request
        rw [atK,before]
        change (request (frame f) a k,e.2) ∈ L
        rw [← key]; exact List.mem_of_find?_eq_some he
      · exact new i lt (by omega)
    next => simp [OProg.runLog] at hr

theorem accepted_trace {L : Log} {vk c : Digest} {p : Proof} {f : Lvm6.Balanced.Wire.Front}
    (ok : (Lvm6.Balanced.Wire.verify Lvm6.Balanced.Wire.decision vk c p).runLog L = some true)
    (hd : Lvm6.Balanced.Wire.decode vk c p = some f) :
    ∃ a : Answers, Trace L (frame f) a := by
  rw [Lvm6.Balanced.Wire.verify,hd] at ok
  obtain ⟨a,_,all,_⟩ := chain_entries L f _ 358 0 #[] rfl ok
  exact ⟨a,fun j hj => all j (Nat.zero_le _) hj⟩

theorem trace_history {L : Log} {f : Front} {a : Answers} (clean : ¬ FullBad L)
    (seed : f.msgs[0]? = some Wire.seed) (cap : Merkle.ChainCap f)
    (records : Trace L f a) (n : Nat) (hn : n < 358)
    (i : Nat) (hi : i < L.length) (eq : L[i].1 = request f a n)
    (m : Nat) (hm : i ≤ m) : History (L.take m) (request f a n) (past f a n) := by
  induction n generalizing i with
  | zero =>
    rw [past,request,previous,ite_eq_left rfl,seed,Option.getD_some,ByteArray.empty_append]
    exact .seed
  | succ n ih =>
    have st : stateIn (request f a (n+1)) = some (ans a n) := by
      rw [request,previous,ite_eq_right (by omega),Nat.add_sub_cancel]
      exact Merkle.chain_state cap (n+1) (ans a n) (by omega)
    obtain ⟨j,hj,hrec⟩ := List.mem_iff_getElem.mp (records n (by omega))
    have lt : j < i := by
      by_contra! h
      apply Lvm6.BipBridge.notStateHit_of_notFullBad clean
      refine ⟨i,j,h,hj,?_⟩
      rw [eq,hrec]; exact st
    rw [past]
    refine .next st ?_ (ih (by omega) j hj (congrArg Prod.fst hrec) (by omega))
    exact List.mem_iff_getElem.mpr ⟨j,by rw [List.length_take]; omega,by rw [List.getElem_take,hrec]⟩

theorem trace_history_eq {L : Log} {f : Front} {a : Answers} (clean : ¬ FullBad L)
    (seed : f.msgs[0]? = some Wire.seed) (cap : Merkle.ChainCap f)
    (records : Trace L f a) (n : Nat) (hn : n < 358)
    (i : Nat) (hi : i < L.length) (eq : L[i].1 = request f a n) :
    history (L.take i) L[i].1 = past f a n := by
  have hh := trace_history clean seed cap records n hn i hi eq i le_rfl
  have hu : (L.map Prod.snd).Nodup := of_not_not fun h => clean (.inr (.inl h))
  have ok : ((L.take i).map Prod.snd).Nodup := by rw [List.map_take]; exact hu.take
  rw [eq,history,dite_eq_left (show ∃ t, History (L.take i) (request f a n) t from ⟨_,hh⟩)]
  exact History.unique ok (Exists.choose_spec _) hh

theorem trace_segment {L : Log} {f : Front} {a : Answers}
    (records : Trace L f a)
    (n j : Nat) (bound : j+n ≤ 358)
    (empty : ∀ i, 0 < i → i < n → f.msgs[j+i]?.getD .empty = .empty) :
    Recorded L (request f a j) (segment a j n) := by
  induction n generalizing j with
  | zero => rw [Recorded]; trivial
  | succ n ih =>
    rw [Recorded]
    refine ⟨records j (by omega),?_⟩
    have same : Fin.tail (segment a j (n+1)) = segment a (j+1) n := by
      funext i
      change ans a (j+(i.val+1)) = ans a (j+1+i.val)
      rw [show j+(i.val+1) = j+1+i.val by omega]
    rw [same]
    cases n with
    | zero => rw [Recorded]; trivial
    | succ k =>
      have key : request f a (j+1) = bytes (segment a j (k+1+1) 0) := by
        rw [request,empty 1 (by decide) (by omega),ByteArray.append_empty,previous,
          ite_eq_right (by omega),Nat.add_sub_cancel]
        rfl
      rw [← key]
      apply ih _ (by omega)
      intro i hi hb
      rw [Nat.add_assoc]
      exact empty _ (by omega) (by omega)

def width (j : Nat) : Nat := ((Lvm6.Balanced.Wire.schedule[j]?.getD (0,0,0)).1 - 32) / 8

def Slices (f : Front) : Prop :=
  ∀ j : Nat, 0 < j → j < 358 →
    f.msgs[j]?.getD .empty = f.raw.extract (8 * (∑ k ∈ range j, width k))
      (8 * (∑ k ∈ range j, width k) + 8 * width j)

theorem window (l : Fin 3) : ∀ i : Fin (4*(rounds l+1)), 0 < i.val →
    width (seed l+i.val) = 0 := by
  fin_cases l <;> decide +kernel

theorem recorded {L : Log} {f : Front} {a : Answers} (trace : Trace L f a)
    (slices : Slices f) (l : Fin 3) :
    Recorded L (request f a (seed l)) (segment a (seed l) (4*(rounds l+1))) := by
  obtain ⟨_,h,_,ht⟩ := seed_window l
  apply trace_segment trace _ _ (by omega)
  intro i hi hb
  have hz : width (seed l+i) = 0 := window l ⟨i,hb⟩ hi
  rw [slices _ (by omega) (by omega),hz,Nat.mul_zero,Nat.add_zero]
  exact ByteArray.extract_eq_empty_iff.mpr (by omega)

end
end Lvm6.Balanced.Adaptive.DensePruning

namespace Lvm6.Balanced.Adaptive.DensePruning
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds)
open Samples (Position)
open Table (Assignment)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
set_option exponentiation.threshold 2048
open Wire (Answers Front)
open Table (rest)
open RecursionFast.PaperTheorem
noncomputable section

/-- Layer zero commits one slot before its seed. The two higher layers commit
in the request that starts the seed itself. -/
def commitStep (l : Fin 3) : Nat := if l = 0 then 2 else seed l

def commitment (f : Front) (l : Fin 3) : Digest :=
  Wire.digest (f.msgs[commitStep l]?.getD .empty) (rootOffset l)

def priorDigest (l : Fin 3) (t : Log) (q : ByteArray) : Digest :=
  xWin (if l = 0 then (t.head?.getD default).1 else q) (32+rootOffset l)

theorem priorDigest_eq (f : Front) (a : Answers) (l : Fin 3) :
    priorDigest l (past f a (seed l)) (request f a (seed l)) = commitment f l := by
  have pos : 0 < commitStep l := by fin_cases l <;> decide
  have eq : (if l = 0 then ((past f a (seed l)).head?.getD default).1
      else request f a (seed l)) = request f a (commitStep l) := by
    by_cases h : l = 0
    · subst l; rfl
    · rw [if_neg h,commitStep,if_neg h]
  rw [priorDigest,eq,request,previous,if_neg pos.ne',Merkle.root_window]; rfl

variable {L : Log} {f : Front} {a : Answers} {l : Fin 3} {i : Nat}

theorem prior_commitment (hist : History (L.take i) (request f a (seed l)) (past f a (seed l)))
    (hi : i < L.length) (req : L[i].1 = request f a (seed l)) :
    ∃ j, ∃ hj : j < L.length, j ≤ i ∧ L[j].1 = request f a (commitStep l) := by
  have h : commitStep l ≤ seed l := by fin_cases l <;> decide
  rcases Nat.eq_or_lt_of_le h with eq|lt
  · exact ⟨i,hi,le_rfl,eq.symm ▸ req⟩
  obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp (hist.entries _ (past_entry f a lt))
  rw [List.length_take] at hj
  rw [List.getElem_take] at he
  exact ⟨j,by omega,by omega,congrArg Prod.fst he⟩

theorem prior_row_at_seed (clean : ¬ Merkle.Bad L)
    (hist : History (L.take i) (request f a (seed l)) (past f a (seed l)))
    (hi : i < L.length) (req : L[i].1 = request f a (seed l))
    (p : Nat) {r : List UInt8}
    (h : Merkle.rowAt L (Roots.height l) (commitment f l) p = some r) :
    Merkle.rowAt (L.take i) (Roots.height l) (commitment f l) p = some r := by
  obtain ⟨j,hj,le,he⟩ := prior_commitment hist hi req
  obtain ⟨_,_,off,pos,_,_⟩ := root_data f l
  have hp : 0 < commitStep l := by fin_cases l <;> decide
  refine Merkle.earlier_row (fun h => clean (.inl h)) _ _ _ ?_ h
  intro e hm eq hs
  obtain ⟨k,hk,hkj,ek⟩ := Merkle.earlier_root (fun h => clean (.inr h))
    hj off hm (hs pos) (by
      rw [he,eq,commitment]
      simp only [request,previous,ite_eq_right hp.ne',Merkle.root_window])
  exact ⟨k,hk,by omega,ek⟩

def row (L : Log) (l : Fin 3) (root : Digest) (p : Position l) : List UInt8 :=
  (Merkle.rowAt L (Roots.height l) root p.val).getD []

def payload (L : Log) (l : Fin 3) (root : Digest) (p : Position l) : ByteArray :=
  let r := row L l root p
  if Rows.shape l r then ⟨(r.drop 1).toArray⟩ else .empty

theorem shaped (L : Log) (l : Fin 3) (d : Digest) (p : Position l)
    (h : Rows.shape l (row L l d p)) :
    Merkle.rowAt L (Roots.height l) d p.val = some (row L l d p) := by
  unfold row at *
  cases he : Merkle.rowAt L (Roots.height l) d p.val with
  | none =>
    have len := h.1
    rw [he,Option.getD_none,List.length_nil] at len
    omega
  | some r => rfl

theorem payload_eq (clean : ¬ Merkle.Bad L)
    (hist : History (L.take i) (request f a (seed l)) (past f a (seed l)))
    (hi : i < L.length) (req : L[i].1 = request f a (seed l)) (p : Position l) :
    payload (rest keys (L.take i)) l (commitment f l) p = payload L l (commitment f l) p := by
  have uniq : (L.map Prod.snd).Nodup := of_not_not fun h => clean (.inl (.inr (.inl h)))
  have sub : (rest keys (L.take i)).Sublist L :=
    List.filter_sublist.trans (List.take_sublist _ _)
  have size := (root_data f l).2.2.2.2.1
  simp only [payload]
  by_cases left : Rows.shape l (row L l (commitment f l) p)
  · have old := prior_row_at_seed clean hist hi req _ (shaped _ _ _ p left)
    have hit := transfer_row (uniq.sublist (sub.map _))
      (fun e he hs => List.mem_filter.mpr ⟨he,decide_eq_true fun h => hs (key_size h)⟩)
      _ _ _ (by rw [left.1]; exact size) old
    have same : row (rest keys (L.take i)) l (commitment f l) p = row L l (commitment f l) p := by
      unfold row
      rw [hit,shaped _ _ _ p left]
    rw [same]
  · have right : ¬ Rows.shape l (row (rest keys (L.take i)) l (commitment f l) p) := by
      intro hr
      have hit := transfer_row uniq (fun _ he _ => sub.subset he) _ _ _
        (by rw [hr.1]; exact size) (shaped _ _ _ p hr)
      apply left
      unfold row
      rw [hit]
      exact hr
    rw [ite_eq_right right,ite_eq_right left]

def laneIndex : (m : Nat) → (Fin m → Bool) → Nat
  | 0, _ => 0
  | m+1, v => 2 * laneIndex m (Fin.tail v) + (v 0).toNat

def fromRows (u : Assignment keys) (l : Fin 3) (R : Log) (d : Digest) : Words l u :=
  fun S b j =>
    (Lvm6.Balanced.Wire.lane l.val (payload R l d (rowAt (point l u) S j).val)
      (laneIndex (rounds l) b)).toE2

def source : Source := fun u l R q => fromRows u l R (priorDigest l (history R q) q)

end
end Lvm6.Balanced.Adaptive.DensePruning

namespace Lvm6.Balanced.Adaptive.DensePruning
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds)
open Samples (Position)
open Table (Assignment)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
set_option exponentiation.threshold 2048
open Wire (Answers Front)
open Table (rest)
open RecursionFast.PaperTheorem
noncomputable section
open Lvm.FS

theorem separated {L : Log} {f : Front} {a : Answers}
    (clean : ¬ Merkle.Bad L) (tag : f.msgs[0]? = some Wire.seed) (cap : Merkle.ChainCap f)
    (slices : Slices f) (trace : Trace L f a)
    (u : Assignment keys) (good : Good u) (l : Fin 3)
    (avoid : ¬ Hit (attempt source u) 0 (rest keys L)) :
    segment a (seed l) (4*(rounds l+1)) ∉
      drawSet (ambiguous (candidates l u (fromRows u l L (commitment f l)))) := by
  have nd : ¬ FullBad L := fun h => clean (.inl h)
  have prior : Trace (rest keys L) f a := fun j hj =>
    List.mem_filter.mpr ⟨trace j hj,decide_eq_true (chain_outside tag a j)⟩
  have sub : ¬ FullBad (rest keys L) := sublog_clean nd List.filter_sublist
  have hb : seed l < 358 := by fin_cases l <;> decide
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp (trace _ hb)
  have eq : L[i].1 = request f a (seed l) := congrArg Prod.fst he
  obtain ⟨k,hk,hq,hpre⟩ := rest_index L i hi (by rw [eq]; exact chain_outside tag a _)
  have key : (rest keys L)[k].1 = request f a (seed l) := (congrArg Prod.fst hq).trans eq
  have hist := trace_history_eq sub tag cap prior _ hb k hk key
  have recd := recorded prior slices l
  rw [← key] at recd
  have sep := (separated_or_hit source u good l a (rest keys L) sub k hk
    (by rw [hist,past_length]) recd).resolve_right avoid
  have same : source u l ((rest keys L).take k) (rest keys L)[k].1 =
      fromRows u l L (commitment f l) := by
    rw [source,hist,key,hpre,priorDigest_eq]
    have before := trace_history nd tag cap trace _ hb i hi eq i le_rfl
    funext S b j
    unfold fromRows
    rw [payload_eq clean before hi eq]
  rw [same] at sep
  exact sep

def asCheck (c : Lvm6.Balanced.Wire.Check) : Wire.Check := ⟨c.z,c.us,c.y⟩

def passes (f : Lvm6.Balanced.Wire.Front) (a : Answers) (l : Fin 3)
    (P : Tup E2 (rounds l)) : Prop :=
  ∀ c ∈ Lvm6.Balanced.Wire.samples f a (seed l) (rounds l) (target l) 6,
    probeValue P (checkValue (rounds l) (asCheck c)) = c.y.toE2

theorem passing {f : Lvm6.Balanced.Wire.Front} {a : Answers} {l : Fin 3}
    {P : Tup E2 (rounds l)} (h : passes f a l P) :
    ∀ c ∈ Wire.samples (frame f) a (seed l) (rounds l) (target l) 6,
      probeValue P (checkValue (rounds l) c) = c.y.toE2 := by
  intro c hc
  unfold Wire.samples at hc
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
  unfold passes Lvm6.Balanced.Wire.samples at h
  exact h _ (List.mem_map_of_mem hi)

/-- The fixed transcript targets isolate at most one candidate in the union
over all masks, even when the targets were chosen after seeing all probes. -/
theorem unique_on_trace {L : Log} {f : Lvm6.Balanced.Wire.Front} {a : Answers}
    (clean : ¬ Merkle.Bad L) (tag : f.msgs[0]? = some Wire.seed) (cap : Merkle.ChainCap (frame f))
    (slices : Slices (frame f)) (trace : Trace L (frame f) a)
    (u : Assignment keys) (good : Good u) (l : Fin 3)
    (avoid : ¬ Hit (attempt source u) 0 (rest keys L))
    {P Q : Tup E2 (rounds l)}
    (hp : P ∈ candidates l u (fromRows u l L (commitment (frame f) l)))
    (hq : Q ∈ candidates l u (fromRows u l L (commitment (frame f) l)))
    (passP : passes f a l P) (passQ : passes f a l Q) : P = Q :=
  unique_passing (frame f) a (seed l) (target l) _
    (separated clean tag cap slices trace u good l avoid) hp hq (passing passP) (passing passQ)

end
end Lvm6.Balanced.Adaptive.DensePruning

namespace Lvm6.Balanced.Adaptive.DensePruning
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds)
open Samples (Position)
open Table (Assignment)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
set_option exponentiation.threshold 2048
open Wire (Answers Front)
open Table (rest)
open RecursionFast.PaperTheorem
noncomputable section
open Lvm.FS
open scoped NNReal
open Table (complete)

/-- The three roots are read at the same offsets as the Compact43 extractor. -/
def rootBytes (p : Proof) (l : Fin 3) : Digest :=
  Lvm6.Balanced.Wire.digest p (if l = 0 then 131 else if l = 1 then 5891 else 6867)

theorem packed_commitment {vk c : Digest} {p : Proof} {f : Lvm6.Balanced.Wire.Front}
    (hd : Lvm6.Balanced.Wire.decode vk c p = some f) (l : Fin 3) :
    rootBytes p l = commitment (frame f) l := by
  obtain ⟨first,second,third⟩ := Lvm6.Balanced.Wire.decoded_roots hd
  fin_cases l
  · exact first
  · exact second
  · exact third

/-- A witness may choose its layer, masks, transcript, proof bytes and
targets after the entire log is available. The bound is simultaneous. -/
def Ambiguity (u : Assignment keys) (L : Log) : Prop :=
  ¬ Merkle.Bad L ∧ Good u ∧
  ∃ (vk c : Digest) (p : Proof) (f : Lvm6.Balanced.Wire.Front) (a : Answers) (l : Fin 3),
    Lvm6.Balanced.Wire.decode vk c p = some f ∧
    f.msgs[0]? = some Wire.seed ∧ Merkle.ChainCap (frame f) ∧ Slices (frame f) ∧
    Trace L (frame f) a ∧
    ∃ P Q : Tup E2 (rounds l),
      P ∈ candidates l u (fromRows u l L (rootBytes p l)) ∧
      Q ∈ candidates l u (fromRows u l L (rootBytes p l)) ∧
      passes f a l P ∧ passes f a l Q ∧ P ≠ Q

theorem ambiguity_hit {u : Assignment keys} {L : Log} (h : Ambiguity u L) :
    Hit (attempt source u) 0 (rest keys L) := by
  obtain ⟨clean,good,vk,c,p,f,a,l,hd,tag,cap,slices,trace,P,Q,hp,hq,passP,passQ,ne⟩ := h
  rw [packed_commitment hd] at hp hq
  by_contra avoid
  exact ne (unique_on_trace clean tag cap slices trace u good l avoid hp hq passP passQ)

def loss (L : Log) : ℝ≥0 :=
  (∑ u : Assignment keys, if Ambiguity (complete L u) L then (1:ℝ≥0) else 0) /
    Fintype.card (Assignment keys)

theorem ambiguity_bound {α : Type} (p : OProg α) (N : Nat)
    (queries : ∀ H, (p.queries H).length ≤ N) :
    Deferred.payoff (fun _ L => loss L) p [] ≤ N * ((1 : ℝ≥0) / 2^168) := by
  refine le_trans ?_ (adaptive_seed source p N queries)
  rw [← one_mul (Deferred.payoff (fun _ L => loss L) p [])]
  refine scale_mono _ _ 1 ?_ p []
  intro x L
  rw [one_mul]
  unfold loss risk
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun u _ => ?_
  split
  next h => exact le_of_eq (ite_eq_left (ambiguity_hit h)).symm
  next => exact bot_le

end
end Lvm6.Balanced.Adaptive.DensePruning

namespace Lvm6.Balanced.Adaptive.DensePruning
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds)
open Samples (Position)
open Table (Assignment)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
set_option exponentiation.threshold 2048
open Wire (Answers Front)
open Table (rest)
open RecursionFast.PaperTheorem
noncomputable section
open Lvm.FS
open scoped NNReal
open Table (complete)

/-- The selected tuple depends on the compact roots, probes and their targets.
Any further condition (for example a sumcheck claim) can only discard it. -/
def selected (l : Fin 3) (u : Assignment keys) (L : Log) (p : Proof)
    (f : Lvm6.Balanced.Wire.Front) (a : Answers) : Option (Tup E2 (rounds l)) :=
  if h : ∃ P ∈ candidates l u (fromRows u l L (rootBytes p l)), passes f a l P
  then some h.choose else none

theorem selected_eq {L : Log} {vk c : Digest} {p : Proof}
    {f : Lvm6.Balanced.Wire.Front} {a : Answers}
    (clean : ¬ Merkle.Bad L) (hd : Lvm6.Balanced.Wire.decode vk c p = some f)
    (tag : f.msgs[0]? = some Wire.seed) (cap : Merkle.ChainCap (frame f))
    (slices : Slices (frame f)) (trace : Trace L (frame f) a)
    {u : Assignment keys} (good : Good u) (avoid : ¬ Ambiguity u L) (l : Fin 3)
    {P : Tup E2 (rounds l)}
    (hp : P ∈ candidates l u (fromRows u l L (rootBytes p l))) (ok : passes f a l P) :
    selected l u L p f a = some P := by
  have x : ∃ Q ∈ candidates l u (fromRows u l L (rootBytes p l)), passes f a l Q := ⟨P,hp,ok⟩
  rw [selected,dite_eq_left x]
  apply congrArg some
  by_contra ne
  exact avoid ⟨clean,good,vk,c,p,f,a,l,hd,tag,cap,slices,trace,x.choose,P,
    x.choose_spec.1,hp,x.choose_spec.2,ok,ne⟩

/-- This is the adversary plus signed verifier experiment in ExtractionBound.
The average is over arbitrary completions of the unqueried domain keys. -/
theorem combined_ambiguity (vk : Digest) (A : OProg (Digest × Proof)) (Q : Nat)
    (ha : ∀ H, (A.queries H).length ≤ Q) :
    Deferred.payoff (fun _ L => loss L)
      (A.bind fun x => (Lvm6.Balanced.Wire.probe.V vk x.1 x.2).bind fun _ => .ret x) [] ≤
      (Q + Lvm6.Balanced.Wire.probe.qV) * ((1 : ℝ≥0) / 2^168) := by
  rw [← Nat.cast_add]
  apply ambiguity_bound
  intro H
  rw [RecursionFast.OProg.queries_bind,RecursionFast.OProg.queries_bind,List.length_append,List.length_append]
  exact Nat.add_le_add (ha H) (Lvm6.Balanced.Wire.queries_probe H vk _ _)

end
end Lvm6.Balanced.Adaptive.DensePruning

namespace Lvm6.Balanced.Adaptive.DensePruning
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds)
open Samples (Position)
open Table (Assignment)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
set_option exponentiation.threshold 2048
open Wire (Answers Front)
open Table (rest)
open RecursionFast.PaperTheorem
noncomputable section
open Lvm.FS
/-- One witness on the full sequence of sampled positions. The common
support contains no repeated field point. Each label marks exactly the
required number of rows, and all its lanes agree on every marked row. -/
def MarkedFamily {l : Fin 3} (x : Position l → Word) : Prop :=
  ∃ m ≤ 6, ∃ P : Fin (2^listBits l + 1) ↪ Tup E2 m, ∃ W : Wd E2 (2^Roots.height l) m,
    ∃ D : Finset (Position l), ∃ marks : Fin (2^listBits l + 1) → Finset (Position l),
      Set.InjOn x ↑D ∧ ∀ t, DegLE (Samples.degree l) (P t) ∧
        marks t ⊆ D ∧ (marks t).card = agreement l ∧
        ∀ i ∈ marks t, ∀ b, (P t b).eval (algebraMap K E2 (wK (x i))) = W b i

variable {l : Fin 3} {x : Position l → Word} {S : Finset (Position l)}

/-- Extend the received word arbitrarily off the chart. The marks are
chosen inside the chart before transporting them to the full domain. -/
theorem chart_family (hs : S ∈ masks x) {m : Nat} (hm : m ≤ 6)
    (Q : Wd E2 (area x S).card m)
    (large : 2^listBits l < (tupleList (chart x hs) Q (agreement l) (Samples.degree l)).card) :
    MarkedFamily x := by
  let C := tupleList (chart x hs) Q (agreement l) (Samples.degree l)
  obtain ⟨pick⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (2^listBits l + 1)) ≤ Fintype.card ↥C by
      rw [Fintype.card_fin,Fintype.card_coe]
      exact large)
  let P : Fin (2^listBits l + 1) ↪ Tup E2 m :=
    ⟨fun t => (pick t).val,fun _ _ h => pick.injective (Subtype.ext h)⟩
  have data (t : Fin (2^listBits l + 1)) : DegLE (Samples.degree l) (P t) ∧
      agreement l ≤ (agree (chart x hs) (P t) Q).card :=
    (mem_tupleList _ _ _ _ _).mp (pick t).property
  choose A sub size using fun t => exists_subset_card_eq (data t).2
  let pos : Fin (area x S).card ↪ Position l :=
    ⟨fun j => (rowAt x S j).val,fun _ _ h => (rowAt x S).injective (Subtype.ext h)⟩
  let W : Wd E2 (2^Roots.height l) m := fun b i =>
    if h : i ∈ area x S then Q b ((rowAt x S).symm ⟨i,h⟩) else 0
  have read (b : Fin m → Bool) (j : Fin (area x S).card) : W b (pos j) = Q b j := by
    change W b (rowAt x S j).val = Q b j
    unfold W
    rw [dite_eq_left (rowAt x S j).property]
    exact congrArg (Q b) ((rowAt x S).symm_apply_apply j)
  refine ⟨m,hm,P,W,area x S,fun t => (A t).map pos,area_inj x hs,?_⟩
  intro t
  refine ⟨(data t).1,?_,(Finset.card_map pos).trans (size t),?_⟩
  · intro i hi
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    exact (rowAt x S j).property
  · intro i hi b
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    rw [read]
    exact (mem_agree _ _ _ _).mp (sub t hj) b

/-- Failure of the uniform list cap has one marked witness on the full
domain. The mark support may depend on the complete domain. -/
theorem good_of_no_family {u : Assignment keys} (sparse : ¬ crowded u)
    (none : ∀ l, ¬ MarkedFamily (point l u)) : Good u := by
  refine ⟨sparse,?_⟩
  intro l w s
  have hm : rounds l ≤ 6 := by fin_cases l <;> decide
  exact le_of_not_gt (fun large => none l (chart_family s.property hm (w s.val) large))

theorem not_good {u : Assignment keys} (h : ¬ Good u) :
    crowded u ∨ ∃ l, MarkedFamily (point l u) := by
  by_contra! h'
  exact h (good_of_no_family h'.1 h'.2)

end
end Lvm6.Balanced.Adaptive.DensePruning

namespace Lvm6.Balanced.Adaptive.DensePruning
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds)
open Wire (Answers Front)
open Table (Assignment)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

/-- Assemble the pruning witness from the same final-log replay used by
the extractor. No independent choice of transcript answers is needed. -/
theorem selected_of_replay {L : Log} {vk c : Digest} {p : Proof} {f : Front} {a : Answers}
    (clean : ¬ Merkle.Bad L)
    (ok : (Wire.verify Wire.decision vk c p).runLog L = some true)
    (hd : Wire.decode vk c p = some f)
    (rep : Merkle.replay L f 358 0 .empty #[] = some a)
    {u : Assignment keys} (sparse : ¬ crowded u)
    (small : ∀ l, ¬ MarkedFamily (point l u)) (avoid : ¬ Ambiguity u L) (l : Fin 3)
    {P : Tup E2 (rounds l)}
    (hp : P ∈ candidates l u (fromRows u l L (rootBytes p l))) (pass : passes f a l P) :
    selected l u L p f a = some P := by
  have layout := Merkle.decoded_layout hd
  obtain ⟨tag,cap⟩ := Merkle.layout_bounds hd layout
  have trace : Trace L (frame f) a := fun j hj => (verified_trace ok hd rep j hj).1
  have slices : Slices (frame f) := layout.slices
  exact selected_eq clean hd tag cap slices trace (good_of_no_family sparse small) avoid l hp pass

end
end Lvm6.Balanced.Adaptive.DensePruning

namespace Lvm6.Balanced.Adaptive.DensePruning
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open RowFold (rounds)
open Wire (Answers Front)
open Table (Assignment rest)
open OpeningDraw (start)
open Lvm6.Balanced.Basis
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

variable {l : Fin 3} {p : Proof} {L : Log} {f g : Front} {a b : Answers} {v : Input}

def beforeRequest (R : Log) (q : ByteArray) : Log :=
  if h : ∃ k, ∃ hk : k < R.length, R[k].1 = q then R.take h.choose else []

theorem before_eq {i : Nat} (clean : (L.map Prod.fst).Nodup) (hi : i < L.length)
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

def earlier (l : Fin 3) (u : Assignment keys) (R : Log) (f : Front) (a : Answers) : Words l u :=
  fromRows u l (beforeRequest R (request f a (seed l))) (commitment f l)

theorem parent_window (l : Fin 3) :
    seed (parentLevel l) + 4*(rounds (parentLevel l)+1) ≤ start l ∧
    target (parentLevel l) ≤ start l ∧ commitStep (parentLevel l) ≤ start l := by
  fin_cases l <;> decide

theorem earlier_eq {i : Nat} (clean : ¬ Merkle.Bad L)
    (tag : f.msgs[0]? = some Wire.seed) (cap : Merkle.ChainCap f)
    (trace : Trace L f a) (u : Assignment keys)
    (hist : History (L.take i) (request f a (start l)) (past f a (start l))) :
    earlier (parentLevel l) u (rest keys (L.take i)) f a =
      fromRows u (parentLevel l) L (commitment f (parentLevel l)) := by
  have lt : seed (parentLevel l) < start l := by fin_cases l <;> decide
  obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp (hist.entries _ (past_entry f a lt))
  obtain ⟨k,hk,hkey,hpre⟩ := rest_index (L.take i) j hj
    (by rw [he]; exact chain_outside tag a _)
  have uniq : ((rest keys (L.take i)).map Prod.fst).Nodup := by
    have nd : (L.map Prod.fst).Nodup := of_not_not fun h => clean (.inl (.inl h))
    exact nd.sublist ((List.filter_sublist.trans (List.take_sublist _ _)).map _)
  have eq := congrArg Prod.fst (hkey.trans he)
  rw [earlier,before_eq uniq hk eq,hpre,List.take_take]
  rw [List.getElem_take] at he
  rw [List.length_take] at hj
  rw [min_eq_left (by omega : j ≤ i)]
  have e : L[j].1 = request f a (seed (parentLevel l)) := congrArg Prod.fst he
  have top : seed (parentLevel l) < 358 := by fin_cases l <;> decide
  have before := trace_history (fun h => clean (.inl h)) tag cap trace _ top j (by omega) e j le_rfl
  funext S b r
  unfold fromRows
  rw [payload_eq clean before (by omega) e]

def seedDraw (l : Fin 3) (a : Answers) := segment a (seed l) (4*(rounds l+1))

theorem prefix_data (h : View (start l) f a g b) (u : Assignment keys) (R : Log) :
    earlier (parentLevel l) u R f a = earlier (parentLevel l) u R g b ∧
    seedDraw (parentLevel l) a = seedDraw (parentLevel l) b ∧
    answers f (target (parentLevel l)) = answers g (target (parentLevel l)) := by
  obtain ⟨window,ht,hc⟩ := parent_window l
  have hs : seed (parentLevel l) < start l := by omega
  refine ⟨?_,?_,?_⟩
  · rw [earlier,earlier,(past_eq h.prior hs).1,commitment,commitment,h.bytes_eq hc]
  · funext i
    exact (past_eq h.prior (show seed (parentLevel l)+i.val < start l by omega)).2
  · funext i
    simp only [answers,Wire.msg,h.bytes_eq ht]

theorem same_message {P : LanePolys (parentLevel l)} {w : Input}
    (m1 : Message (parentLevel l) P w) (m2 : Message (parentLevel l) P v) :
    SameLow l w v := by
  have width : Samples.width (parentLevel l) = 32 := by unfold parentLevel; split <;> decide
  have bound := (input_layout l).2.2
  intro j hj
  exact ⟨m1.unique m2 _ (by omega) _ (by omega),m1.unique m2 _ (by omega) _ (by omega)⟩

def Proposed (u : Assignment keys) (l : Fin 3) (R t : Log) (q : ByteArray) (v : Input) : Prop :=
  ∃ (x : Transcript) (P : Tup E2 (rounds (parentLevel l))), Represents l t q x ∧
    P ∈ candidates (parentLevel l) u (earlier (parentLevel l) u R x.f x.a) ∧
    values (readFour _ (seedDraw (parentLevel l) x.a)) P =
      answers x.f (target (parentLevel l)) ∧
    Message (parentLevel l) (P ∘ lanes (parentLevel l)) v

/-- This choice consumes only the prefix and current request available to
the opening plan. It never uses the digest answering that request. -/
def probeRule (u : Assignment keys) : LowRule := fun l R t q =>
  if h : ∃ v, Proposed u l R t q v then h.choose else fun _ _ => 0

theorem rule_fixed {vk c : Digest} {i : Nat} (clean : ¬ Merkle.Bad L)
    (ok : (Wire.verify Wire.decision vk c p).runLog L = some true)
    (hd : Wire.decode vk c p = some f)
    (rep : Merkle.replay L f 358 0 .empty #[] = some a)
    (hist : History (L.take i) (request f a (start l)) (past f a (start l)))
    (u : Assignment keys) (good : Good u) (avoid : ¬ Hit (attempt source u) 0 (rest keys L))
    {P : Tup E2 (rounds (parentLevel l))}
    (cand : P ∈ candidates (parentLevel l) u (fromRows u (parentLevel l) L (commitment f (parentLevel l))))
    (pass : passes f a (parentLevel l) P)
    (msg : Message (parentLevel l) (P ∘ lanes (parentLevel l)) v) :
    SameLow l (probeRule u l (rest keys (L.take i)) (past f a (start l)) (request f a (start l))) v := by
  have layout := Merkle.decoded_layout hd
  obtain ⟨tag,cap⟩ := Merkle.layout_bounds hd layout
  have trace : Trace L f a := fun j hj => (verified_trace ok hd rep j hj).1
  have get := earlier_eq clean tag cap trace u hist
  have eqP := sample_values f a _ _ P (passing pass)
  have ex : ∃ w, Proposed u l (rest keys (L.take i)) (past f a (start l)) (request f a (start l)) w := by
    refine ⟨v,⟨vk,c,p,f,a,hd⟩,P,⟨rfl,rfl⟩,?_,eqP,msg⟩
    change P ∈ candidates _ _ (earlier _ _ _ f a)
    rw [get]
    exact cand
  rw [probeRule,dite_eq_left ex]
  obtain ⟨x,Q,hx,hq,eq,mq⟩ := ex.choose_spec
  have view : View (start l) x.f x.a f a := ⟨hx.1,hx.2⟩
  obtain ⟨ew,es,er⟩ := prefix_data view u (rest keys (L.take i))
  rw [ew,get] at hq
  rw [es,er] at eq
  have sep := separated clean tag cap layout.slices trace u good (parentLevel l) avoid
  have ne : readFour _ (seedDraw (parentLevel l) a) ∉
      ambiguous (candidates (parentLevel l) u (fromRows u (parentLevel l) L (commitment f (parentLevel l)))) :=
    fun h => sep (mem_filter.mpr ⟨mem_univ _,h⟩)
  have e := unique ne hq cand (eq.trans eqP.symm)
  subst Q
  exact same_message mq msg

end
end Lvm6.Balanced.Adaptive.DensePruning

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
open OpeningDraw (start)
open Table (rest)

variable {m : Nat}
theorem axes_get (us : List FE2) (j : Fin m) :
    axes m us j = (us.getD j.val 0).toE2 := by
  induction m generalizing us with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    cases j using Fin.cases with
    | zero => cases us <;> rfl
    | succ i =>
      rw [axes,Fin.cons_succ,ih]
      cases us <;> rfl

theorem dense_word (l : Fin 3) (u : Assignment keys) (L : Log) (f : Front)
    (S : Finset (Position l)) :
    DensePruning.fromRows u l L (DensePruning.commitment f l) S =
      rowWord (point l u) S L f := by
  fin_cases l <;> rfl

theorem dense_pass (P : Tup E2 (rounds l))
    (ok : passes (Wire.samples f a (DensePruning.seed l) (rounds l) (DensePruning.target l) 6) P) :
    DensePruning.passes f a l P := by
  intro c hc
  have axes_eq : axes (rounds l) c.us = fun j : Fin (rounds l) => (c.us.getD j.val 0).toE2 :=
    funext (axes_get c.us)
  have he := ok c hc
  rw [axes_eq] at he
  exact he

def Eligible (l : Fin 3) (u : Assignment keys) (L : Log) (f : Front)
    (cs : List Wire.Check) (W : Tup E2 (rounds l) →ₗ[E2] E2) (σ : E2)
    (P : Tup E2 (rounds l)) : Prop :=
  P ∈ DensePruning.candidates l u (DensePruning.fromRows u l L (DensePruning.commitment f l)) ∧ passes cs P ∧ W P = σ

def Reject (l : Fin 3) (u : Assignment keys) (L : Log) (f : Front)
    (cs : List Wire.Check) (W : Tup E2 (rounds l) →ₗ[E2] E2) (σ : E2)
    (P : Tup E2 (rounds l)) : Prop := ¬ Eligible l u L f cs W σ P

def CleanRun (l : Fin 3) (u : Assignment keys) (L : Log) (f : Front)
    (es : List Move) (cs : List Wire.Check) (W : Tup E2 (rounds l) →ₗ[E2] E2) (σ : E2) : Prop :=
  ∀ S, ∀ hs : S ∈ masks (point l u),
    noLoss (chart (point l u) hs) l (Samples.degree l) (rounds l) es cs
      (rowWord (point l u) S L f) W σ (Reject l u L f cs W σ)

theorem clean_forward {u : Assignment keys} {es : List Move} {cs : List Wire.Check}
    {W : Tup E2 (rounds l) →ₗ[E2] E2} {σ : E2} (run : CleanRun l u L f es cs W σ) :
    ForwardLayer l u L f es cs W σ (Reject l u L f cs W σ) := by
  intro S hs dom Q
  refine ⟨?_,run S hs⟩
  intro P hd ha hp eq
  apply hp.1
  refine ⟨mem_biUnion.mpr ⟨⟨S,hs⟩,mem_attach _ _,?_⟩,hp.2,eq⟩
  unfold DensePruning.listsAt
  rw [dense_word]
  exact (mem_tupleList _ _ _ _ _).mpr ⟨hd,ha⟩

theorem eligible_opening {vk c : Digest} (clean : ¬ Merkle.Bad L)
    (ok : (Wire.verify Wire.decision vk c p).runLog L = some true)
    (hd : Wire.decode vk c p = some f)
    (rep : Merkle.replay L f 358 0 .empty #[] = some a)
    {u : Assignment keys} (good : DensePruning.Good u)
    (avoid : ¬ Hit (DensePruning.attempt DensePruning.source u) 0 (rest keys L))
    {W : Tup E2 (rounds (parentLevel l)) →ₗ[E2] E2} {σ : E2}
    {P : Tup E2 (rounds (parentLevel l))}
    (hp : Eligible (parentLevel l) u L f
      (Wire.samples f a (DensePruning.seed (parentLevel l)) (rounds (parentLevel l)) (DensePruning.target (parentLevel l)) 6) W σ P)
    (msg : Message (parentLevel l) (P ∘ lanes (parentLevel l)) v)
    (inside : Inside l a (indices (agreements l u L f a (rowTarget l p v)))) :
    OpeningClaim l u L f a p v (DensePruning.probeRule u) := by
  refine ⟨?_,inside⟩
  intro i hi eq
  obtain ⟨seed,cap⟩ := Merkle.layout_bounds hd (Merkle.decoded_layout hd)
  have bound : start l < 358 := by fin_cases l <;> decide
  have hist := past_history (fun h => clean (.inl h)) seed cap (verified_trace ok hd rep)
    (start l) bound i hi eq i le_rfl
  rw [eq]
  exact DensePruning.rule_fixed clean ok hd rep hist u good avoid hp.1 (dense_pass P hp.2.1) msg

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
open OpeningDraw (start)
open Table (rest)
open Wire (Opened)

theorem inside_checks {xs : Opened} (hx : Openings L f a l xs)
    (u : Assignment keys) (T : E2[X]) (cs : List Wire.Check)
    (checks : ChecksHold (cs ++ Wire.rowChecks l.val (wireRounds f a l) xs) T) :
    Inside l a (indices (agreements l (complete L u) L f a T)) := by
  refine inside_logged hx u T ?_
  intro r hr
  have hh := checks _ (List.mem_append_right _ (List.mem_map_of_mem
    (f := fun t : Nat × ByteArray =>
      let z := FE2.ofK ⟨t.1.toUInt64⟩
      (⟨z,[],foldRowFB z (wireRounds f a l).length
        (wireRounds f a l) (Wire.lane l.val t.2) 0⟩ : Wire.Check)) hr))
  exact hh.symm

def middleChecks (f : Front) (a : Answers) := remaining (middleMoves f a) (incomingMiddle f a)
def firstChecks (f : Front) (a : Answers) := remaining (firstMoves f a) (incomingFirst f a)

def switchChecks (l : Fin 3) (f : Front) (a : Answers) (xs : Opened) :=
  (if l = 0 then firstChecks f a else middleChecks f a) ++ Wire.rowChecks l.val (wireRounds f a l) xs

theorem open_from_switch {vk c : Digest} (clean : ¬ Merkle.Bad L)
    (ok : (Wire.verify Wire.decision vk c p).runLog L = some true)
    (hd : Wire.decode vk c p = some f)
    (rep : Merkle.replay L f 358 0 .empty #[] = some a)
    (u : Assignment keys) (good : DensePruning.Good (complete L u))
    (avoid : ¬ Hit (DensePruning.attempt DensePruning.source (complete L u)) 0 (rest keys L))
    {W : Tup E2 (rounds (parentLevel l)) →ₗ[E2] E2} {σ : E2}
    {P : Tup E2 (rounds (parentLevel l))}
    (hp : Eligible (parentLevel l) (complete L u) L f
      (Wire.samples f a (DensePruning.seed (parentLevel l)) (rounds (parentLevel l)) (DensePruning.target (parentLevel l)) 6) W σ P)
    (msg : Message (parentLevel l) (P ∘ lanes (parentLevel l)) v)
    {xs : Opened} (hx : Openings L f a l xs)
    (checks : ChecksHold (switchChecks l f a xs) (rowTarget l p v)) :
    OpeningClaim l (complete L u) L f a p v (DensePruning.probeRule (complete L u)) :=
  eligible_opening clean ok hd rep good avoid hp msg (inside_checks hx u _ _ checks)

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

abbrev Weight (l : Fin 3) := Tup E2 (rounds l) →ₗ[E2] E2

def MiddleGlue (vk c : Digest) (p : Proof) (u : Assignment keys) (L : Log)
    (f : Front) (a : Answers) (x : Opened) (top : Input) : Prop :=
  ∃ (W : Weight 1) (σ : E2),
    CleanRun 1 u L f (middleMoves f a) (incomingMiddle f a) W σ ∧
    endWeight (rounds 1) (middleMoves f a) W (fun _ => rowTarget 1 p top) =
      foldsC (rounds 1) ((wireRounds f a 1).map RndF.dec) σ ∧
    ∀ P, Eligible 1 u L f (incomingMiddle f a) W σ P →
      ∃ mid, Message 1 (P ∘ lanes 1) mid ∧
        ChecksHold (switchChecks 0 f a x) (rowTarget 0 p mid) ∧
        LayerClaim 0 u L f a p mid (PublicLanes vk c p)

-- Keep the terminal equality folded when constructing the existential witness.
def TerminalMatch (p : Proof) (f : Front) (a : Answers) (W : Weight 2) (value : E2) : Prop :=
  endWeight (rounds 2) (lastMoves f a) W (fun _ => rowTarget 2 p (fun _ _ => 0)) = value

def UpperGlue (vk c : Digest) (p : Proof) (u : Assignment keys) (L : Log)
    (f : Front) (a : Answers) (x y : Opened) : Prop :=
  ∀ b, Wire.front f a = some b →
    let s := Wire.finalState f a x y b
    ∃ W : Weight 2,
      CleanRun 2 u L f (lastMoves f a) (incomingTop f a) W s.1.toE2 ∧
      TerminalMatch p f a W s.2.toE2 ∧
      ∀ P, Eligible 2 u L f (incomingTop f a) W s.1.toE2 P →
        ∃ top, Message 2 (P ∘ lanes 2) top ∧
          ChecksHold (switchChecks 1 f a y) (rowTarget 1 p top) ∧
          MiddleGlue vk c p u L f a x top

theorem chain_of_glue {vk c : Digest} (clean : ¬ Merkle.Bad L)
    (ok : (Wire.verify Wire.decision vk c p).runLog L = some true)
    (hd : Wire.decode vk c p = some f)
    (rep : Merkle.replay L f 358 0 .empty #[] = some a)
    (u : Assignment keys) (good : DensePruning.Good (complete L u))
    (avoid : ¬ Hit (DensePruning.attempt DensePruning.source (complete L u)) 0 (Table.rest keys L))
    {x y z : Opened} (dec : Wire.decision f a x y z = true)
    (hx : Openings L f a 0 x) (hy : Openings L f a 1 y)
    (glue : UpperGlue vk c p (complete L u) L f a x y) :
    ChainClaim vk c p (complete L u) L f a (DensePruning.probeRule (complete L u)) := by
  apply chain_of_forward hd dec
  intro b hb
  obtain ⟨W,run,eq,out⟩ := glue b hb
  refine ⟨_,W,clean_forward run,eq,?_⟩
  intro P _ hn
  have hp := not_not.mp hn
  obtain ⟨top,msg,hc,W',σ,run',eq',out'⟩ := out P hp
  refine ⟨top,msg,open_from_switch (l := 1) clean ok hd rep u good avoid hp msg hy hc,?_⟩
  have hcs : ChecksHold (middleChecks f a) (rowTarget 1 p top) :=
    fun d h => hc d (List.mem_append_left _ h)
  refine sampled_layer (forward_layer (middle_schedule f a).1 (clean_forward run')) eq' hcs ?_
  intro Q _ hn'
  have hq := not_not.mp hn'
  obtain ⟨mid,msg',hc',base⟩ := out' Q hq
  exact ⟨mid,msg',open_from_switch (l := 0) clean ok hd rep u good avoid hq msg' hx hc',base⟩

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive.DensePruning
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.V LeanVM.Parameters Polynomial Finset
open Wire (Answers Front Opened)
open Table (Assignment complete rest)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

/-- The only remaining algebraic premise after selecting the three row
lists and accounting for the sampled openings. Its witness is required on
the actual accepted transcript, with no second execution of the prover. -/
def GlueFailure (vk c : Digest) (p : Proof) (t : Assignment keys) (L : Log)
    (f : Front) (a : Answers) : Prop :=
  ∃ x y z : Opened, Wire.decision f a x y z = true ∧
    Openings L f a 0 x ∧ Openings L f a 1 y ∧ Openings L f a 2 z ∧
    ¬ UpperGlue vk c p t L f a x y

/-- Bad events before erased rows are decoded. The seed event concerns
the entire union of lists, including candidates from different masks. -/
def ReplayBad (vk c : Digest) (p : Proof) (t : Assignment keys) (L : Log)
    (f : Front) (a : Answers) : Prop :=
  crowded t ∨ (∃ l, MarkedFamily (point l t)) ∨
    Hit (attempt source t) 0 (rest keys L) ∨
    ScheduledHit (limited t (probeRule t)) (rest keys L) ∨ GlueFailure vk c p t L f a

variable {L : Log} {vk c : Digest} {p : Proof} {f : Front} {a : Answers}

theorem evidence_of_replay (clean : ¬ Merkle.Bad L)
    (ok : (Wire.verify Wire.decision vk c p).runLog L = some true)
    (hd : Wire.decode vk c p = some f)
    (rep : Merkle.replay L f 358 0 .empty #[] = some a)
    (u : Assignment keys) (no : ¬ ReplayBad vk c p (complete L u) L f a) :
    Deferred.Evidence vk c p L f a (projected L u) := by
  simp only [ReplayBad,not_or,not_exists] at no
  obtain ⟨sparse,small,seed,op,glue⟩ := no
  have uniq : (L.map Prod.snd).Nodup := of_not_not fun h => clean (.inl (.inr (.inl h)))
  obtain ⟨x,y,z,dec,hx,hy,hz⟩ := accepted_openings uniq hd rep ok
  have upper : UpperGlue vk c p (complete L u) L f a x y :=
    of_not_not fun bad => glue ⟨x,y,z,dec,hx,hy,hz,bad⟩
  have chain := chain_of_glue clean ok hd rep u (good_of_no_family sparse small) seed dec hx hy upper
  exact evidence_of_chain clean ok hd rep u sparse (probeRule (complete L u)) op chain

/-- The final-log decoder also needs to avoid the late-coordinate tail.
The table is only used in the proof. The conclusion depends on the log,
proof bytes and replayed answers alone. -/
theorem log_evidence_of_replay (clean : ¬ Merkle.Bad L)
    (ok : (Wire.verify Wire.decision vk c p).runLog L = some true)
    (hd : Wire.decode vk c p = some f)
    (rep : Merkle.replay L f 358 0 .empty #[] = some a)
    (len : 12082 ≤ p.size) (guard : Wire.highGuard p = true)
    (u : Assignment keys) (no : ¬ ReplayBad vk c p (complete L u) L f a)
    (late : projected L u ∉ Deferred.tails p L f a) :
    Wire.LogEvidence vk c p L f a :=
  Deferred.evidence_to_log len guard late (evidence_of_replay clean ok hd rep u no)

end
end Lvm6.Balanced.Adaptive.DensePruning

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X LeanVM.Parameters Finset LatePoint Deferred
open Samples (Position)
open Table (Assignment)
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
set_option exponentiation.threshold 300
noncomputable section
/-- Extra analytical room for the full frozen grinding thresholds. -/
def foldRate : ℝ≥0 := 8091 / 2^141

theorem fold_reserve :
    (∑ u, charge u) + Fintype.card (Assignment keys) * ((1:ℝ≥0) / 2^139 + (1 / 2^140 + 1 / 2^168)) ≤ Fintype.card (Assignment keys) * foldRate := by
  refine le_trans (add_le_add (sum_le_sum (fun u _ => charge_le u)) (le_refl _)) ?_
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
    ← sum_mul,← sum_mul]
  refine le_trans (add_le_add (add_le_add (add_le_add (add_le_add (le_refl _)
    (mul_le_mul_of_nonneg_right (multi_bound 1) bot_le))
    (mul_le_mul_of_nonneg_right (multi_bound 2) bot_le)) crowded_bound) (le_refl _)) ?_
  rw [mul_assoc,mul_assoc,← mul_add,← mul_add,← mul_add,← mul_add]
  apply mul_le_mul_of_nonneg_left _ bot_le
  norm_num [cheap,rate,slack,foldRate]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  norm_num

theorem full_attempt (u : Assignment keys) :
    (if multi 1 u then (maskLimit u : ℝ≥0) * rate else rate) ≤
      allowance u + 1 / 2^139 := by
  unfold allowance
  split
  · exact le_add_of_nonneg_right bot_le
  · norm_num [cheap,rate]

open Lvm6.CompactB Wire RecursionFast.PaperTheorem

def FoldErasedBound : Prop :=
  ∀ (vk : Digest) (A : OProg (Digest × Proof)) (Q : Nat),
    (∀ H, (A.queries H).length ≤ Q) → Q + probe.qV ≤ logCap →
    payoff (loss vk) (A.bind fun x => (probe.V vk x.1 x.2).bind fun _ => .ret x) [] ≤
      (Q + probe.qV) * foldRate

theorem fold_budget (Q : Nat) : ((Q : ℝ≥0) + probe.qV) * foldRate + slack ≤
    ((Q : ℝ≥0) + probe.qV) * Wire.residual := by
  have hp : (1 : ℝ≥0) ≤ probe.qV := by
    exact_mod_cast (show 1 ≤ probe.qV by decide)
  have ht : (1 : ℝ≥0) ≤ (Q : ℝ≥0) + probe.qV := hp.trans (by rw [add_comm]; exact le_add_of_nonneg_right bot_le)
  have hu : foldRate + slack ≤ Wire.residual := by
    unfold foldRate slack Wire.residual
    rw [div_add_div _ _ (by positivity) (by positivity),div_le_div_iff₀ (by positivity) (by positivity)]
    norm_num
  apply le_trans _ (mul_le_mul_of_nonneg_left hu (show 0 ≤ (Q : ℝ≥0) + probe.qV from bot_le))
  rw [mul_add]
  exact add_le_add (le_refl _) (by simpa using mul_le_mul_of_nonneg_right ht (show 0 ≤ slack from bot_le))

theorem certificate_of_fold_bound (bound : FoldErasedBound) : CertificateR XB.declared6B balanced := by
  apply certificate_of_log
  intro vk A Q ha hq
  exact (terminal_bound _ (loss vk) slack (leaf_bound vk) _ _).trans
    ((add_le_add (bound vk A Q ha hq) (le_refl _)).trans (fold_budget Q))

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm.FS Lvm.X RecursionFast.PaperTheorem Finset Deferred Table
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

def excess (u : Assignment keys) : Prop := ¬ crowded u ∧ ¬ DensePruning.Good u

def paid (u : Assignment keys) : ℝ≥0 :=
  charge u + 1 / 2^139 + (if excess u then 1 else 0) + 1 / 2^168

def SmallExcess : Prop :=
  (∑ u : Assignment keys, if excess u then (1:ℝ≥0) else 0) ≤
    Fintype.card (Assignment keys) * ((1:ℝ≥0) / 2^140)

theorem paid_avg (small : SmallExcess) :
    (∑ u, paid u) ≤ Fintype.card (Assignment keys) * foldRate := by
  unfold paid
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,sum_const,card_univ,
    nsmul_eq_mul,nsmul_eq_mul,add_assoc,add_assoc]
  apply le_trans _ fold_reserve
  rw [mul_add,mul_add]
  exact add_le_add (le_refl _) (add_le_add (le_refl _) (add_le_add small (le_refl _)))

set_option linter.constructorNameAsVariable false in
theorem paid_good {u : Assignment keys} (h : ¬ 1 ≤ paid u) :
    ¬ crowded u ∧ DensePruning.Good u := by
  have hc : ¬ crowded u := by
    intro c
    apply h
    have e : charge u = 1 := by simp [charge,c]
    unfold paid
    rw [e]
    apply le_add_of_le_of_nonneg _ bot_le
    apply le_add_of_le_of_nonneg _ bot_le
    exact le_add_of_nonneg_right bot_le
  refine ⟨hc,?_⟩
  by_contra hn
  apply h
  rw [paid,ite_eq_left (show excess u from ⟨hc,hn⟩)]
  apply le_add_of_le_of_nonneg _ bot_le
  exact le_add_of_nonneg_left bot_le

structure SeedPlan (vk : Digest) where
  small : SmallExcess
  plan : Assignment keys → Plan
  bound : ∀ u, ¬ crowded u → DensePruning.Good u → ∀ R q, density (plan u R q).accept ≤ allowance u + 1 / 2^139
  covers : ∀ (y : Digest × Proof) L u, Failure vk y.1 y.2 L (projected L u) →
    ¬ crowded (complete L u) → DensePruning.Good (complete L u) →
    Hit (plan (complete L u)) 0 (rest keys L) ∨ Hit (DensePruning.attempt DensePruning.source (complete L u)) 0 (rest keys L)

variable {vk : Digest}

def assessed (J : SeedPlan vk) (u : Assignment keys) (_ : Digest × Proof) (R : Log) : Prop :=
  1 ≤ paid u ∨ Hit (J.plan u) 0 R ∨ Hit (DensePruning.attempt DensePruning.source u) 0 R

theorem assessed_cover (J : SeedPlan vk) (y : Digest × Proof) (L : Log) (u : Assignment keys)
    (h : Failure vk y.1 y.2 L (projected L u)) : assessed J (complete L u) y (rest keys L) := by
  apply or_iff_not_imp_left.mpr
  intro hn
  obtain ⟨hc,hp⟩ := paid_good hn
  exact J.covers y L u h hc hp

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm.FS Lvm.X RecursionFast.PaperTheorem Finset Deferred Table
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

variable {vk : Digest}

theorem seed_charge (J : SeedPlan vk) (y : Digest × Proof) (L : Log) :
    (Fintype.card (Assignment keys) : ℝ≥0) * loss vk y L ≤ total (assessed J) y L := by
  have hp : 0 < (Fintype.card (Assignment keys) : ℝ≥0) := by exact_mod_cast Fintype.card_pos
  rw [loss_projection,mul_comm,div_mul_cancel₀ _ hp.ne']
  apply sum_le_sum
  intro u _
  split
  next h => exact le_of_eq (ite_eq_left (show assessed J _ y _ from assessed_cover J y L u h)).symm
  next => exact bot_le

theorem seed_bound (J : SeedPlan vk) (p : OProg (Digest × Proof)) (N : Nat)
    (pos : 1 ≤ N) (queries : ∀ H, (p.queries H).length ≤ N) :
    payoff (loss vk) p [] ≤ N * foldRate := by
  have per (u : Assignment keys) : prob (assessed J u) (frozen u p) [] ≤ N * paid u := by
    by_cases h : 1 ≤ paid u
    · exact (prob_le_one _ _ _).trans (one_le_mul_of_one_le_of_one_le (by exact_mod_cast pos) h)
    obtain ⟨hc,cap⟩ := paid_good h
    let B := fun (_ : Digest × Proof) R => Hit (J.plan u) 0 R
    let C := fun (_ : Digest × Proof) R => Hit (DensePruning.attempt DensePruning.source u) 0 R
    refine le_trans (prob_mono (B' := fun x R => B x R ∨ C x R)
      (fun _ _ hx => Or.resolve_left hx h) _ _) ?_
    refine le_trans (prob_or_le B C _ _) ?_
    have e : paid u = (allowance u + 1 / 2^139) + 1 / 2^168 := by simp [paid,charge,hc,excess,cap]
    rw [e,mul_add]
    exact add_le_add (retry_bound _ _ (J.bound u hc cap) _ N []
      (fun H _ => (frozen_queries u H p).trans (queries _)))
      (retry_bound _ _ (DensePruning.rate DensePruning.source u) _ N []
      (fun H _ => (frozen_queries u H p).trans (queries _)))
  have hp : 0 < (Fintype.card (Assignment keys) : ℝ≥0) := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left _ hp
  refine le_trans (scale_mono _ _ _ (seed_charge J) p []) ?_
  rw [coupling]
  have eq (u : Assignment keys) : complete [] u = u := by funext i; rfl
  simp only [eq,rest,List.filter_nil]
  refine le_trans (sum_le_sum (fun u _ => per u)) ?_
  rw [← Finset.mul_sum,mul_left_comm (Fintype.card (Assignment keys) : ℝ≥0)]
  exact mul_le_mul_of_nonneg_left (paid_avg J.small) bot_le

theorem erased_of_seed (plans : ∀ vk, Nonempty (SeedPlan vk)) : FoldErasedBound := by
  intro vk A Q ha _
  obtain ⟨J⟩ := plans vk
  rw [← Nat.cast_add]
  apply seed_bound J
  · have h : 1 ≤ Wire.probe.qV := by decide
    omega
  · intro H
    rw [RecursionFast.OProg.queries_bind,RecursionFast.OProg.queries_bind,List.length_append,List.length_append]
    exact Nat.add_le_add (ha H) (Wire.queries_probe H vk _ _)

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Adaptive
open RecursionFast Lvm.FS Lvm.X LeanVM.Parameters Finset Deferred
open Table (rest Assignment complete)
open OpeningDraw (start ceilingRows)
open Wire (Answers Front)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

variable {L : Log} {vk c : Digest} {p : Proof} {f : Front} {a : Answers}

theorem window_forced_large (clean : ¬ Merkle.Bad L)
    (ok : (Wire.verify Wire.decision vk c p).runLog L = some true)
    (hd : Wire.decode vk c p = some f)
    (rep : Merkle.replay L f 358 0 .empty #[] = some a)
    (u : Assignment keys)
    (low : LowRule) (l : Fin 3) (v : Input)
    (fixed : ∀ i, ∀ hi : i < L.length, L[i].1 = request f a (start l) →
      SameLow l (low l (rest keys (L.take i)) (past f a (start l)) L[i].1) v)
    (opened : Inside l a (indices (agreements l (complete L u) L f a (Basis.rowTarget l p v)))) :
    ¬ Escape (restricted (limited (complete L u) low)) L →
    siteCap (complete L u) l < (indices (agreements l (complete L u) L f a (Basis.rowTarget l p v))).card := by
  have bound := (squeeze_layout l).1
  have pos := (OpeningDraw.frozen l).2.2.1
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp (verified_trace ok hd rep (start l) (by omega)).1
  have eq : L[i].1 = request f a (start l) := congrArg Prod.fst he
  intro no
  by_contra! small
  have nd : ¬ FullBad L := fun h => clean (.inl h)
  obtain ⟨seed,cap⟩ := Merkle.layout_bounds hd (Merkle.decoded_layout hd)
  have hist := past_history nd seed cap (verified_trace ok hd rep) (start l)
    (by omega) i hi eq i le_rfl
  have hv := fixed i hi eq
  rw [eq] at hv
  apply no
  refine ⟨nd,vk,c,p,f,a,l,i,hi,ok,hd,rep,eq,?_⟩
  dsimp only [restricted,limited]
  rw [eq,sites_fixed hd a _ low l _ hv,prefix_agreement clean hist]
  rw [ite_eq_left small]
  exact ⟨small.trans (cap_le _ _),opened⟩

theorem window_forced_top (clean : ¬ Merkle.Bad L)
    (ok : (Wire.verify Wire.decision vk c p).runLog L = some true)
    (hd : Wire.decode vk c p = some f)
    (rep : Merkle.replay L f 358 0 .empty #[] = some a)
    (u : Assignment keys) (low : LowRule)
    (no : ¬ Escape (restricted (limited (complete L u) low)) L) :
    siteCap (complete L u) 2 < (indices (agreements 2 (complete L u) L f a
      (Basis.rowTarget 2 p (fun _ _ => 0)))).card := by
  have uniq : (L.map Prod.snd).Nodup := of_not_not fun h => clean (.inl (.inr (.inl h)))
  obtain ⟨x,y,z,dec,_,_,hz⟩ := accepted_openings uniq hd rep ok
  refine window_forced_large clean ok hd rep u low 2 _ (fun _ _ _ => top_low _ _) (inside_logged hz u _ ?_) no
  exact fun r hr => (final_row dec r hr).trans (final_eval hd _)

open Lvm Lvm.T Lvm6.X Lvm6.V Polynomial Lvm6.Balanced.Basis
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
variable {l : Fin 3} {v : Input}

theorem window_lower_recovery {vk c : Digest} (clean : ¬ Merkle.Bad L)
    (ok : (Wire.verify Wire.decision vk c p).runLog L = some true)
    (hd : Wire.decode vk c p = some f)
    (rep : Merkle.replay L f 358 0 .empty #[] = some a)
    (u : Assignment keys) (good : ¬ crowded (complete L u)) (low : LowRule)
    (no : ¬ Escape (restricted (limited (complete L u) low)) L)
    (op : OpeningClaim l (complete L u) L f a p v low)
    {post : LanePolys l → Prop} (claim : LayerClaim l (complete L u) L f a p v post) :
    ∃ P, DegLE (Samples.degree l) P ∧ post P ∧ ErasedRows l p L f a v (blockAt l (projected L u)) P :=
  layer_recovery u good (window_forced_large clean ok hd rep u low l v op.1 op.2 no) claim

theorem window_evidence_of_chain {vk c : Digest} (clean : ¬ Merkle.Bad L)
    (ok : (Wire.verify Wire.decision vk c p).runLog L = some true)
    (hd : Wire.decode vk c p = some f)
    (rep : Merkle.replay L f 358 0 .empty #[] = some a)
    (u : Assignment keys) (good : ¬ crowded (complete L u)) (low : LowRule)
    (no : ¬ Escape (restricted (limited (complete L u) low)) L)
    (claim : ChainClaim vk c p (complete L u) L f a low) :
    Deferred.Evidence vk c p L f a (projected L u) := by
  obtain ⟨P,dP,⟨top,mP,op1,h1⟩,eP⟩ :=
    layer_recovery u good (window_forced_top clean ok hd rep u low no) claim
  obtain ⟨Q,dQ,⟨mid,mQ,op0,h0⟩,eQ⟩ :=
    window_lower_recovery clean ok hd rep u good low no op1 h1
  obtain ⟨R,dR,⟨q,x,hx,hc,hh,rel,mR⟩,eR⟩ :=
    window_lower_recovery clean ok hd rep u good low no op0 h0
  exact ⟨q,x,hx,hc,hh,rel,top,mid,⟨P,dP,mP,eP⟩,⟨Q,dQ,mQ,eQ⟩,⟨R,dR,mR,eR⟩⟩

end
end Lvm6.Balanced.Adaptive

namespace Lvm6.Balanced.Wire
open RecursionFast Lvm.T Lvm.FS Lvm.X LeanVM.Parameters Lvm6.Cert
open Multiproof.SmallCaps
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000

theorem second_byte (π : ByteArray) (n : Nat) (hn : 2 ≤ n) (hs : n ≤ π.size) :
    (π.extract 0 n).get! 1 = π.data.getD 1 0 := by
  have h1 : 1 < π.data.size := by rw [ByteArray.size] at hs; omega
  have e : (π.extract 0 n).get! 1 = (π.extract 0 n).data[1]! := rfl
  rw [e, ByteArray.data_extract]
  rw [getElem!_pos _ _ (by simp; omega), Array.getElem_extract, Array.getD_eq_getD_getElem?,
    Array.getElem?_eq_getElem h1]
  rfl

theorem reject_balanced (sh : V.VShape) (F : ByteArray → List V.NV → Bool) (vk c : Digest)
    (π : Proof) (h : π.data.getD 1 0 = 66) : V.VS6 sh F vk c π = .ret false := by
  rw [← V.VS6H_eq, ← V.VS6M_magic6]
  unfold V.VS6M
  split
  · rename_i hs
    have wrong (n : Nat) (hn : 2 ≤ n) (fit : n ≤ π.size) :
        ((List.range 8).all fun i => (π.extract 0 n).get! i == V.magic6.getD i 0) = false := by
      rw [List.all_eq_false]
      exact ⟨1,by simp,by rw [second_byte π n hn fit,h]; decide⟩
    simp only [V.hdrOkWithM,wrong _ (by simp [V.hdrLen]; omega) hs,Bool.false_and,
      Bool.false_eq_true,ite_false]
  · rfl

theorem p17_reject_tag (vk c : Digest) (π : Proof) (h : tag π = true) :
    VSc6 vk c π = .ret false := by
  unfold VSc6
  split
  · unfold fallbackVerifier
    split
    · rename_i hs
      have size : rawBytes ≤ π.size := by rw [hs]; decide
      have eq : π.extract 0 3 = (⟨#[83,66,1]⟩ : ByteArray) := eq_of_beq h
      have hb : (π.extract 0 rawBytes).data.getD 1 0 = 66 := by
        rw [← second_byte _ 3 (by decide) (by rw [ByteArray.size_extract,hs]; decide),
          ByteArray.extract_extract]
        change (π.extract 0 3).get! 1 = 66
        rw [eq]; rfl
      dsimp only
      rw [reject_balanced _ _ _ _ _ hb]
      cases fallbackAnswerTape π <;> rfl
    · rfl
  · rfl

theorem branch_preserves (vk c : Digest) (π : Proof) (T : Trace)
    (h : (VSc6 vk c π).runSeq T = some true) : (branch vk c π).runSeq T = some true := by
  by_cases ht : tag π = true
  · rw [p17_reject_tag vk c π ht] at h
    cases T <;> simp [OProg.runSeq] at h
  · unfold branch
    unfold tag at ht
    rwa [if_neg ht]

theorem acc_preserves (vk c : Digest) (p : Signed) (h : accV VSc6 vk c p = true) :
    probe.acc vk c p = true := by
  have hv : probe.V = Vwith branch := by rw [probe_verifier,VTw.VwithS_eq,VTw.VwithT_eq]
  rw [acc_eq branch probe hv rfl]
  unfold accV accWith at h ⊢
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h ⊢
  exact ⟨h.1,Vwith_mono branch_preserves vk _ c p.π rfl p.tr h.2⟩

theorem rel_preserves (vk c : Digest) (w : Wit) (h : Rel (accV VSc6 vk) c w) :
    Rel (probe.acc vk) c w := by
  cases w with
  | leaf xs => rw [RecursionFast.Rel] at h ⊢; exact h
  | node c₁ c₂ p₁ p₂ =>
    rw [RecursionFast.Rel] at h ⊢
    exact ⟨h.1,acc_preserves vk c₁ p₁ h.2.1,acc_preserves vk c₂ p₂ h.2.2⟩

end Lvm6.Balanced.Wire

namespace Lvm6.Balanced.Adaptive
open LeanVM.Parameters RecursionFast Lvm.FS Lvm.FS.Scheme Lvm.Bip
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section

variable {S : Scheme} {R : Digest → Wit → Prop}

/-- Specialize the seed reconstruction in BipartitePotential.final_good_mchg
to the legacy branch. No MCHG or top-tree potential is needed. -/
theorem p17_accept (K : KCert S R)
    (tags : ∀ x, ValidStmt S x → CommitsTagOK0 S (S.P x))
    (L : Log) (c : Digest) (π : Proof)
    (hfb : ¬ FullBad L) (hp17 : ¬ BadP17 L)
    (hS1 : sumTP17 (fun _ => .tag228) K L < 1)
    (hacc : (S.V c π).runLog L = some true) :
    ∃ (x : S.Stmt) (h : List Ev), S.preOk c x = true ∧
      ExBip S (fun _ => .tag228) (fun _ x h => (x,h)) c π L = some (x,h) ∧
      (S.P x).Reachable h ∧ (S.P x).after h = some (.ret true) ∧ ¬ K.B x h ∧
      (∀ h', h' <+: h → Boundary h' → ¬ K.B x h') ∧
      ∀ h', h' <+: h → Boundary h' → ¬ (K.cert x).D h' := by
  let modeX : S.Stmt → BipMode := fun _ => .tag228
  have eq : VBip S modeX c π = S.V c π := by
    unfold VBip Scheme.V
    rcases S.hdr π with _ | ⟨x,body⟩
    · rfl
    · simp only [modeX,runWBip_tag228]
  rw [← eq] at hacc
  rw [runLog_VBip] at hacc
  cases hh : S.hdr π with
  | none => rw [hh] at hacc; simp at hacc
  | some p =>
    rcases p with ⟨x, body⟩
    rw [hh] at hacc; dsimp only at hacc
    by_cases hok : S.preOk c x = true
    · rw [ite_eq_left hok] at hacc
      cases hf0 : L.find? (fun e => decide (e.1 = toQ S.q0)) with
      | none => rw [hf0] at hacc; simp at hacc
      | some e₀ =>
        rw [hf0, Option.bind_some] at hacc
        cases hf1 : L.find? (fun e => decide (e.1 = S.seedQ e₀.2 x)) with
        | none => rw [hf1] at hacc; simp at hacc
        | some e₁ =>
          rw [hf1, Option.bind_some] at hacc
          cases htr : trunBip (S.atS x) (modeX x) L (S.P x) e₁.2 [] [] body [] with
          | none => rw [htr] at hacc; simp at hacc
          | some res =>
            rcases res with ⟨b, hf_act⟩
            rw [htr, Option.map_some, Option.some.injEq] at hacc
            subst hacc
            obtain ⟨hpe0, r, hr, hLr, -⟩ := List.find?_eq_some_iff_getElem.mp hf0
            obtain ⟨hpe1, j, hj, hLj, -⟩ := List.find?_eq_some_iff_getElem.mp hf1
            have he0_1 : e₀.1 = toQ S.q0 := by simpa using hpe0
            have he1_1 : e₁.1 = S.seedQ e₀.2 x := by simpa using hpe1
            have hgr : L[r]? = some (toQ S.q0, e₀.2) := by
              rw [List.getElem?_eq_some_iff]; exact ⟨hr, by rw [hLr, ← he0_1]⟩
            have hgj : L[j]? = some (S.seedQ e₀.2 x, e₁.2) := by
              rw [List.getElem?_eq_some_iff]; exact ⟨hj, by rw [hLj, ← he1_1]⟩
            have hcap_seed : 32 + (S.enc x).length ≤ queryCap := by
              unfold Scheme.preOk at hok; simp at hok; exact hok.2
            have hrj : r < j := by
              by_contra hle
              refine not_tgt_of_not_fullBad hfb (i := j) (j := r) (by omega) hgj hgr (Or.inl ⟨?_, ?_, ?_⟩)
              · rw [Scheme.seedQ_size]; omega
              · rw [Scheme.seedQ_size]; exact hcap_seed
              unfold win Scheme.seedQ; rw [qb_toQ, List.drop_zero, dg_toList_append]
            have hvx : ValidStmt S x := ⟨π, body, hh⟩
            have hEx : ∀ {W : Type} (ext : Digest → S.Stmt → List Ev → W),
                ExBip S modeX ext c π L = some (ext c x hf_act) := fun ext => by
              unfold ExBip; rw [hh]; dsimp only; rw [ite_eq_left hok, hf0, Option.bind_some, hf1,
                Option.bind_some, htr, Option.bind_some]; simp
            have hmx : modeX x = .tag228 := rfl
            have hN : IsNodeP17 S modeX L j (S.seedNI x) :=
              IsNodeP17.seed x hvx hmx hrj hgr hgj hcap_seed
            obtain ⟨h1, h2, h3, h4, h5⟩ := trunBip_accept_p17 modeX K hfb hp17 hS1 x hmx
              (S.P x) e₁.2 [] [] body [] [] j (S.seedNI x) hf_act hN rfl ⟨_, hgj, rfl⟩
              Relation.ReflTransGen.refl (fun _ hp _ hD => by
                rw [List.prefix_nil.mp hp] at hD; exact hD)
              (K.B_nil x) (fun _ hp _ => by rw [List.prefix_nil.mp hp]; exact K.B_nil x)
              rfl (fun _ hc => by simp at hc) (tags x hvx) htr
            exact ⟨x, hf_act, hok, hEx (fun _ x h => (x,h)), h1, h2, h3, h4, h5⟩
    · rw [ite_eq_right hok] at hacc; simp at hacc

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
open Multiproof.SmallCaps (rawBytes answerFallbackBytes)
open Wire (probe balancedRecovery FallbackE balancedDecoder)

def legacyScheme (hg : V.guard6 = true) (vk : Digest) :=
  schemeOf (prog6 (V.Φ6 V.base6 hg)) P17 vk

def legacyK (hg : V.guard6 = true) (vk : Digest) :
    KCert (legacyScheme hg vk) (Rel (probe.acc vk)) :=
  kcertMono
    (kcertAsmG (V.phaseSpecs6 V.base6 hg) (V.openGood6 V.base6 hg) (V.phasesFollow6 V.base6 hg) vk
      (Xe6 V.base6 hg (node6V_base6_Φ6 hg) vk))
    (fun c w h => Wire.rel_preserves vk c w (by rwa [VSc6_on hg]))

theorem legacy_tags (hg : V.guard6 = true) (vk : Digest) :
    ∀ x, ValidStmt (legacyScheme hg vk) x →
      CommitsTagOK0 (legacyScheme hg vk) ((legacyScheme hg vk).P x) := by
  intro x _
  refine commitsTagOK0_of_follows _ _ (opsOf P17.levs (sched6 P17))
    (prog6_sched _ (V.phasesFollow6 V.base6 hg) vk x) ?_
  have h : (opsOf P17.levs (sched6 P17)).all (fun o =>
      match o with
      | .cap ht w => decide (qTagLen (8 * min (V.occL P17.levs ht w) w) = 0)
      | _ => true) = true := by
    rw [opsOf_P17]
    change _ = true
    decide +kernel
  exact fun ht w hm => of_decide_eq_true (List.all_eq_true.mp h (.cap ht w) hm)

def legacySum (hg : V.guard6 = true) (vk : Digest) (L : Log) :=
  sumTP17 (fun _ => .tag228) (legacyK hg vk) L

theorem legacy_cost (hg : V.guard6 = true) (vk : Digest) :
    (legacyK hg vk).ε + (legacyK hg vk).εB = 1600 / 2^139 := by
  change (0 : ℝ≥0) + (εI6 + 0) = _
  norm_num [εI6]

end
end Lvm6.Balanced.Adaptive

