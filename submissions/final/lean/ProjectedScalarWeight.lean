import ProjectedSwitchRun

namespace Lvm6.ProjectedRun.Terms

open Finset
open Lvm (FE2)
open PairData (evenPoint oddPoint)
open ProjectedMatrix.Puncture (probeBits)
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
variable {p m b d q r : ℕ}

abbrev Packet (q d : ℕ) := Fin q → FE2 × Vec d

def powers (t : Fin q → Vec d) (β : FE2) : Packet q d :=
  fun h => (β^(h.val+1),t h)

/-- Contract the first remaining coordinate of each multilinear weight. -/
def descend (u : Packet q (d+1)) (x : FE2) : Packet q d :=
  fun h =>
    let t := (u h).2
    ((u h).1 * (1 - t 0 + x * t 0), fun l => t l.succ)

def probes (f : Terms p m) : Packet 18 m :=
  let a := powers (evenPoint f.early.pts) f.early.βe
  let b := powers (oddPoint f.early.pts) f.early.βo
  let c := powers (evenPoint f.late.pts) f.late.βe
  let d := powers (oddPoint f.late.pts) f.β
  Fin.append (Fin.append (Fin.append
    (descend (descend (descend a f.x₁) f.x₂) f.x)
    (descend (descend b f.x₂) f.x))
    (descend c f.x)) d

def probeCoeff (f : Terms p m) (i : Fin 18) : FE2 := (f.probes i).1
def probePoint (f : Terms p m) (i : Fin 18) : Vec m := (f.probes i).2
def probeSum (f : Terms p m) (j : Fin (2^m)) :=
  total fun i : Fin 18 => f.probeCoeff i * mle (f.probePoint i) j

def evalPacket (u : Packet q d) (j : Fin (2^m)) : Vec b :=
  fun i => total fun h => (u h).1 * tap (u h).2 j i

theorem eval_append (u : Packet q d) (v : Packet r d) (j : Fin (2^m)) :
    evalPacket (b:=b) (Fin.append u v) j = evalPacket u j + evalPacket v j := by
  funext i
  simp only [evalPacket,Pi.add_apply,total,List.sum_ofFn,Fin.sum_univ_add (a:=q) (b:=r),
    Fin.append_left,Fin.append_right]

theorem eval_one (u : Packet q m) (j : Fin (2^m)) :
    evalPacket (b:=1) u j 0 = total fun h => (u h).1 * mle (u h).2 j := by
  simp [evalPacket,tap,mle,probeBits]

theorem fold_add (u v : Vec (b*2)) (x : FE2) :
    foldScalar (u+v) x = foldScalar u x + foldScalar v x := by
  funext i
  simp only [foldScalar,store_id,Pi.add_apply]
  ring

theorem tap_step (v : Vec (d+1)) (i : Fin b) (j : Fin (2^m)) (e : Fin 2) :
    tap v j (elt i e) =
      (if e=0 then 1 - v 0 else v 0) * tap (fun k : Fin d => v k.succ) j i := by
  have hz : probeBits (m:=m) (elt i e) j (0 : Fin (d+1)) = !decide (e=0) := by
    fin_cases e <;> simp [probeBits,elt,Nat.testBit_zero,Nat.mul_mod,Nat.add_mod]
  have hs (k : Fin d) : probeBits (m:=m) (elt i e) j k.succ = probeBits (m:=m) i j k := by
    simp only [probeBits,elt,Fin.val_succ,Nat.testBit_succ]
    rw [show (e.val + 2*i.val + b*2*j.val)/2 = i.val + b*j.val by
      rw [Nat.mul_right_comm b 2];omega]
  simp only [tap,product,List.prod_ofFn,Fin.prod_univ_succ,hz,hs]
  split <;> simp_all

theorem eval_descend (u : Packet q (d+1)) (j : Fin (2^m)) (x : FE2) :
    foldScalar (b:=b) (evalPacket u j) x = evalPacket (descend u x) j := by
  funext i
  simp only [foldScalar,store_id,evalPacket,total,List.sum_ofFn,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun h _ => ?_
  simp only [tap_step,descend,ite_true,one_ne_zero,ite_false]
  ring

theorem oneWeight_eval (t : Fin q → Vec d) (x β : FE2) (j : Fin (2^m)) (v : Vec (b*2)) :
    oneWeight t x β j v = foldScalar v x + evalPacket (powers t β) j := rfl

theorem shear₀ (f : Terms p m) (w : Vec 16) :
    shear p 8 f.t₀ f.x₀ w = foldScalar w f.x₀ := by
  have hz (i k : Fin 8) : sparse p 8 f.t₀ 0 i k = 0 := by
    rw [sparse]
    split
    · rename_i hi
      change f.t₀ (Fin.natAdd p (⟨i.val*8+k.val,by omega⟩ : Fin 32)) + _ = 0
      rw [early_zero];simp
    · simp
  funext i
  simp [shear,foldScalar,store_id,total,hz]

theorem shear₁ (f : Terms p m) (w : Vec 8) :
    shear 0 4 f.t₁ f.x₁ w = foldScalar w f.x₁ := by
  funext i
  simp [shear,t₁,foldScalar,sparse,store_id,total]

theorem trace₂ (f : Terms p m) (w : Vec 4) :
    trace f.t₂ w = foldScalar w f.x₂ := by
  funext i
  fin_cases i <;> simp [trace,t₂,traceMatrix,foldScalar,store_id,total] <;> ring

theorem weight_eq_column (f : Terms p m) (w : Vec 16) (j : Fin (2^m)) :
    f.weight w j =
      (let a := shear p 8 f.t₀ f.x₀ w
       let b := shear 0 4 f.t₁ f.x₁ a
       let c := trace f.t₂ b
       c 0 + f.x * c 1) + f.probeSum j := by
  let a := powers (evenPoint f.early.pts) f.early.βe
  let b := powers (oddPoint f.early.pts) f.early.βo
  let c := powers (evenPoint f.late.pts) f.late.βe
  let d := powers (oddPoint f.late.pts) f.β
  let u := foldScalar (b:=8) w f.x₀ + evalPacket a j
  let v := foldScalar (b:=4) u f.x₁ + evalPacket b j
  let s := foldScalar (b:=2) v f.x₂ + evalPacket c j
  have hv : f.weight w j = (foldScalar (b:=1) s f.x + evalPacket (b:=1) d j) 0 := by
    rw [Pi.add_apply,eval_one]
    rfl
  have hp : f.probeSum j = evalPacket (b:=1) f.probes j 0 := (eval_one f.probes j).symm
  rw [hv,hp]
  have ha : v = (foldScalar (b:=4) (foldScalar (b:=8) w f.x₀) f.x₁ +
      evalPacket (b:=4) (descend a f.x₁) j) + evalPacket b j := by
    unfold v u
    rw [fold_add (b:=4),eval_descend (b:=4) a]
  have hb : s = ((foldScalar (b:=2) (foldScalar (b:=4) (foldScalar (b:=8) w f.x₀) f.x₁) f.x₂ +
      evalPacket (b:=2) (descend (descend a f.x₁) f.x₂) j) +
      evalPacket (b:=2) (descend b f.x₂) j) + evalPacket c j := by
    unfold s
    rw [ha,fold_add (b:=2),fold_add (b:=2),eval_descend (b:=2) (descend a f.x₁),
      eval_descend (b:=2) b]
  rw [hb,fold_add (b:=1),fold_add (b:=1),fold_add (b:=1),
    eval_descend (b:=1) (descend (descend a f.x₁) f.x₂),
    eval_descend (b:=1) (descend b f.x₂),eval_descend (b:=1) c]
  simp only [probes,eval_append,trace₂,shear₁,shear₀,Pi.add_apply]
  simp only [foldScalar,store_id,add_assoc]
  rfl

end Lvm6.ProjectedRun.Terms
