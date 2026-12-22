import PackedBundle0312

section ScopePackedSolver

namespace Lvm6.Balanced.Rows
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.CompactB
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 10000

/-- Count, followed by coordinates. Positions start after the last
possible coordinate. The same scratch area is reused for each level. -/
def countAddr : Nat := 2^33
def coords : Nat := countAddr + 1
def positions : Nat := coords + 65554

def quota := Packed674.Recovery.quota
theorem quota_bound (l : Fin 3) : quota l ≤ 65554 := by fin_cases l <;> decide
def SafeTest (test : XIR) : Prop :=
  WF test ∧ NoLoopT test ∧ hasOut test = false ∧ ¬ Writes test 196 ∧ ¬ Writes test crP

end Lvm6.Balanced.Rows
namespace Lvm6.Balanced.RowFold
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

/-- Descending monomial coefficients, two words per element. -/
def coeffBase : Nat := 2^33 + 2^21

def rounds (_ : Fin 3) : Nat := 4
def terms (l : Fin 3) := Packed674.Recovery.degree l + 1
def beginAt (base n : Nat) : XIR := .blk [
    .const 32 0,.const 33 0,.const 34 (toWord base),.const 35 (toWord n)]
def multiplyAdd : List SOp :=
  [.mul 32 32 186,.mul 33 33 186,.ld 37 34,.op .add 34 34 cOne,
    .ld 38 34,.op .add 34 34 cOne,.op .xor 32 32 37,.op .xor 33 33 38]
def evaluateAt (base n : Nat) : XIR :=
  .seq (beginAt base n) (.loopK 36 35 (toWord n) (sIR multiplyAdd))

theorem multiply_ok : ∀ o ∈ multiplyAdd, o.Ok := by simp [multiplyAdd,SOp.Ok,Trk,cOne,regs]

theorem at_static (base n : Nat) (hn : n < 2^64) : Rows.SafeTest (evaluateAt base n) ∧ sizeIR (evaluateAt base n) = 60 ∧
    (∀ t, cost (evaluateAt base n) t = 16 + 44*n) ∧
    ∀ i, 9 ≤ i → (i < 32 ∨ 38 < i) → ¬ Writes (evaluateAt base n) i := by
  have hw := wf_sIR _ multiply_ok
  have hh (i : Nat) (hi : 9 ≤ i) (hj : i < 32 ∨ 38 < i) : ¬ Writes (evaluateAt base n) i := by
    simp [evaluateAt,beginAt,Writes,writes_sIR_iff,multiplyAdd,Prim.dst,SOp.Wr,SOp.dst,SOp.isMul,cTmp]
    omega
  refine ⟨⟨?_,?_,?_,hh _ (by decide) (by decide),hh _ (by decide) (by decide)⟩,?_,?_,hh⟩
  · simp [evaluateAt,beginAt,WF,Prim.dst,writes_sIR_iff,multiplyAdd,SOp.Wr,SOp.dst,SOp.isMul,cTmp,regs]
    exact hw
  · simp [evaluateAt,beginAt,NoLoopT,noLoopT_sIR]
  · simp [evaluateAt,beginAt,hasOut,hasOut_sIR]
  · simp [evaluateAt,beginAt,sizeIR,sizeIR_sIR,blkSteps,multiplyAdd,sSize]
  · simp [evaluateAt,beginAt,cost,cost_sIR,blkSteps,multiplyAdd,sCost,toNat_toWord hn]
    ring


def horner {R : Type} [Semiring R] (a : Nat → R) (z : R) : Nat → R
  | 0 => 0
  | j+1 => horner a z j * z + a j

theorem multiply_sem (I : Array Word) (s : St) (hs : Inv s.M) {p : Nat}
    (hp : rd s.M 34 = toWord p) (hlo : regs ≤ p) (hhi : p+1 < 2^64) :
    let v := semXIR I (sIR multiplyAdd) s
    Inv v.M ∧ rd v.M 34 = toWord (p+2) ∧ rd v.M 186 = rd s.M 186 ∧
    rdE2 v.M 32 = rdE2 s.M 32 * algebraMap K E2 (rdK s.M 186) + rdE2 s.M p ∧
    ∀ i, regs ≤ i → rd v.M i = rd s.M i := by
  have h1 : rd s.M cOne = 1 := hs.2 0 (by decide)
  have he : XOp.add.eval (toWord p) (1#64) = toWord (p+1) := add_one_toWord p
  have he' : XOp.add.eval (toWord (p+1)) (1#64) = toWord (p+2) := add_one_toWord (p+1)
  have ht := toNat_toWord (by omega : p < 2^64)
  have ht' := toNat_toWord hhi
  have hl : sLd (rd s.M) multiplyAdd (rd s.M) := by
    simp [multiplyAdd,sLd,SOp.step,SOp.LdOk,hp,h1,
      show cOne ≠ 32 by decide,show cOne ≠ 33 by decide,show cOne ≠ 37 by decide,
      he,ht,ht']
    omega
  obtain ⟨hr,hf,hi,_⟩ := sIR_sem I _ _ s _ hs multiply_ok (fun _ _ => rfl) (fun _ _ => rfl) hl
  refine ⟨hi,?_,?_,?_,hf⟩
  · rw [hr 34 (by simp [Trk,regs])]
    simp [multiplyAdd,sRun,SOp.step,hp,h1,he,he',
      show cOne ≠ 32 by decide,show cOne ≠ 33 by decide,show cOne ≠ 34 by decide,
      show cOne ≠ 37 by decide,show cOne ≠ 38 by decide]
  · rw [hr 186 (by simp [Trk,regs])]; simp [multiplyAdd,sRun,SOp.step,Function.update_apply]
  · unfold Lvm6.X.rdE2 Lvm.X.rdK
    rw [hr 32 (by simp [Trk,regs]),hr (32+1) (by simp [Trk,regs])]
    apply QuadraticAlgebra.ext <;>
      simp [multiplyAdd,sRun,SOp.step,Function.update_apply,hp,h1,he,ht,ht',wK_xor,mulKW_spec,
        show cOne ≠ 32 by decide,show cOne ≠ 33 by decide,show cOne ≠ 37 by decide]

theorem horner_sum {R : Type} [Semiring R] (a : Nat → R) (z : R) (n : Nat) :
    horner a z n = ∑ i ∈ Finset.range n, a (n-1-i) * z^i := by
  induction n with
  | zero => simp [horner]
  | succ n ih =>
    rw [horner,ih,Finset.sum_mul,Finset.sum_range_succ']
    simp only [Nat.add_sub_cancel,pow_zero,mul_one]
    refine congrArg (fun x : R => x + a n) ?_
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ,← mul_assoc,show n-(i+1) = n-1-i by omega]

def EvalInv (base : Nat) (M : Mem) (j : Nat) (v : St) : Prop :=
  Inv v.M ∧ rd v.M 34 = toWord (base+2*j) ∧ rd v.M 186 = rd M 186 ∧
  rdE2 v.M 32 = horner (fun i => rdE2 M (base+2*i)) (algebraMap K E2 (rdK M 186)) j ∧
  ∀ i, regs ≤ i → rd v.M i = rd M i

theorem eval_start (base n : Nat) (I : Array Word) (s : St) (hs : Inv s.M) :
    let u := semXIR I (beginAt base n) s
    Inv u.M ∧ rd u.M 35 = toWord n ∧
      EvalInv base s.M 0 ⟨entryK 36 35 (toWord n) u.M,u.o⟩ := by
  let u := semXIR I (beginAt base n) s
  have hw : WF (beginAt base n) := by simp [beginAt,WF,Prim.dst]
  have hu : Inv u.M := inv_sem I hw hs
  have hr : rd u.M 32 = 0 ∧ rd u.M 33 = 0 ∧ rd u.M 34 = toWord base ∧
      rd u.M 35 = toWord n ∧ rd u.M 186 = rd s.M 186 := by
    unfold u beginAt
    rw [kc_blk_rd (by simp [Prim.dst]) I s hs.1]
    simp [kcEval,kcStep,upd]
  dsimp only [EvalInv]
  refine ⟨hu,hr.2.2.2.1,inv_entryK hu (by decide),?_,?_,?_,?_⟩
  · rw [entryK_frame _ (by decide) (by decide)]
    exact hr.2.2.1
  · rw [entryK_frame _ (by decide) (by decide)]
    exact hr.2.2.2.2
  · unfold Lvm6.X.rdE2 Lvm.X.rdK
    rw [entryK_frame _ (by decide) (by decide),entryK_frame _ (by decide) (by decide)]
    change (⟨wK (rd u.M 32),wK (rd u.M 33)⟩ : E2) = _
    rw [hr.1,hr.2.1,horner]; rfl
  · intro i hi
    unfold regs at hi
    rw [entryK_frame _ (by omega) (by unfold cTmp; omega)]
    exact hframe I (beginAt base n) s (by simp [beginAt,Lo,Prim.dst,regs]) i hi

theorem eval_step (base : Nat) (hlo : regs ≤ base) (I : Array Word) (M : Mem) (j : Nat) (s : St) (hj : base + 2*j + 1 < 2^64)
    (h : EvalInv base M j s) : EvalInv base M (j+1) (decS 36 (semXIR I (sIR multiplyAdd) s)) := by
  obtain ⟨hs,hp,hx,he,hf⟩ := h
  have ha : regs ≤ base+2*j := by omega
  obtain ⟨hi,hp',hx',he',hf'⟩ := multiply_sem I s hs hp ha hj
  refine ⟨inv_decS hi (by decide),?_,?_,?_,?_⟩
  · rw [rd_decS (by decide),hp',show base+2*j+2 = base+2*(j+1) by omega]
  · exact (rd_decS (by decide) _).trans (hx'.trans hx)
  · have eq : rdE2 s.M (base+2*j) = rdE2 M (base+2*j) :=
      rdE2_of_frame (hf _ ha) (hf _ (by omega))
    have hz : rdK s.M 186 = rdK M 186 := congrArg wK hx
    rw [rdE2_of_frame (rd_decS (by decide : 36 ≠ 32) _) (rd_decS (by decide : 36 ≠ 32+1) _),
      he',he,hz,eq,horner]
  · intro i hir
    unfold regs at hir
    exact (rd_decS (by omega) _).trans ((hf' i hir).trans (hf i hir))


theorem at_sem (base n : Nat) (hlo : regs ≤ base) (hhi : base+2*n < 2^64)
    (I : Array Word) (s : St) (hs : Inv s.M) :
    EvalInv base s.M n (semXIR I (evaluateAt base n) s) := by
  obtain ⟨hu,hn,h0⟩ := eval_start base n I s hs
  exact loopK_run I (c := 36) (n := 35) (sIR multiplyAdd) (EvalInv base s.M)
    _ hu (by decide) (by decide) (by decide) hn (by omega) h0
    (fun j v hj hh => eval_step base hlo I s.M j v (by omega) hh)

end Lvm6.Balanced.RowFold
namespace Lvm6.Balanced.Samples
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.CompactB

open Rows (quota)
open LeanVM.Parameters
def width (_ : Fin 3) : Nat := 32
def degree := Packed674.Recovery.degree
def base : Nat := 2^33 + 2^22
def start (l : Fin 3) (j : Nat) := base + j * width l
def stop (l : Fin 3) := start l (quota l)
theorem limits (l : Fin 3) :
    0 < width l ∧ regs ≤ base ∧ Rows.positions+65554 ≤ base ∧
    RowFold.coeffBase + 2*RowFold.terms l ≤ base ∧ stop l < XB.mem6B := by
  fin_cases l <;> decide

theorem start_step (l : Fin 3) (j : Nat) : start l (j+1) = start l j + width l := by
  simp [start,Nat.add_mul,Nat.add_assoc]

theorem start_mono (l : Fin 3) {i j : Nat} (h : i ≤ j) : start l i ≤ start l j :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

def inc (p : Nat) : XIR := .blk [.op .add p p cOne]

theorem inc_sem (I : Array Word) (s : St) (hs : Inv s.M) {p : Nat}
    (hp : 9 ≤ p) (hr : p < regs) {j : Nat} (hj : rd s.M p = toWord j) :
    let v := semXIR I (inc p) s
    Inv v.M ∧ rd v.M p = toWord (j+1) ∧ ∀ i, i ≠ p → rd v.M i = rd s.M i := by
  have hw : WF (inc p) := by simp [inc,WF,Prim.dst]; omega
  have hone : rd s.M cOne = toWord 1 := hs.2 0 (by decide)
  refine ⟨inv_sem I hw hs,?_⟩
  rw [inc,kc_blk_rd (by simp [Prim.dst]; unfold regs at hr; omega) I s hs.1]
  constructor
  · simp [kcEval,kcStep,upd,XOp.eval,hj,hone,toWord_add]
  · intro i hi; simp [kcEval,kcStep,upd,hi]
def project (_l : Fin 3) (k : Nat) : E2 →+ K where
  toFun z := if k%2 = 0 then z.re else z.im
  map_zero' := by split <;> rfl
  map_add' _ _ := by split <;> rfl

theorem project_linear (l : Fin 3) (k : Nat) (a : E2) (b : K) :
    project l k (a * algebraMap K E2 b) = project l k a * b := by
  simp [project]
def sample (l : Fin 3) (M : Mem) (k j : Nat) : K := rdK M (start l j+k)

end Lvm6.Balanced.Samples
namespace Lvm6.Balanced.Decoder
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters Polynomial
open RowFold (horner horner_sum evaluateAt at_static at_sem)
open Solver (Row)
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

/-- Each shift can raise a degree by one. The shifted weights alone
would give a looser bound on the space required by the numerator. -/
def Fits (n : Nat) (u : Row K) := u.num.natDegree < n ∧ u.den.natDegree < n

theorem Fits.succ {n : Nat} {u : Row K} (h : Fits n u) : Fits (n+1) u :=
  ⟨Nat.lt_succ_of_lt h.1,Nat.lt_succ_of_lt h.2⟩

theorem Fits.shift {n : Nat} {u : Row K} (h : Fits n u) (x : K) :
    Fits (n+1) (Solver.shift x u) := by
  have sm (p : K[X]) (hp : p.natDegree < n) :
      ((X-C x)*p).natDegree < n+1 := natDegree_mul_le.trans_lt (by rw [natDegree_X_sub_C]; omega)
  exact ⟨sm _ h.1,sm _ h.2⟩

theorem Fits.combine {n : Nat} {u v : Row K} (h : Fits n u) (g : Fits n v) (a b : K) :
    Fits n (Solver.combine a b u v) := by
  have sm (p q : K[X]) (hp : p.natDegree < n) (hq : q.natDegree < n) :
      (C a*p-C b*q).natDegree < n :=
    (natDegree_sub_le _ _).trans_lt (max_lt ((natDegree_C_mul_le _ _).trans_lt hp)
      ((natDegree_C_mul_le _ _).trans_lt hq))
  exact ⟨sm _ _ g.1 h.1,sm _ _ g.2 h.2⟩

theorem run_fits {m : Nat} (dom : Fin m ↪ K) (q : Fin m → K) (d : Nat) (xs : List (Fin m)) :
    let p := Solver.run dom q d xs
    Fits (xs.length+1) p.1 ∧ Fits (xs.length+1) p.2 := by
  induction xs using List.reverseRecOn with
  | nil => simp [Solver.run,Solver.initialPair,Fits]
  | append_singleton ys i ih =>
    obtain ⟨h,g⟩ := ih
    rw [show Solver.run dom q d (ys ++ [i]) =
      Solver.step (Solver.run dom q d ys).1 (Solver.run dom q d ys).2 (dom i) (q i)
      by simp [Solver.run,List.foldl_append],List.length_append,List.length_singleton]
    dsimp only [Solver.step]
    split
    · split
      · exact ⟨h.succ,g.succ⟩
      · exact ⟨g.shift _,h.succ⟩
    · split
      · exact ⟨h.shift _,g.succ⟩
      · split
        · exact ⟨h.shift _,(h.combine g _ _).succ⟩
        · exact ⟨g.shift _,(g.combine h _ _).succ⟩

/-- Store numerator and denominator coefficients in adjacent words.
One quadratic Horner pass evaluates both at the same base-field point. -/
def Stored (M : Mem) (p n : Nat) (u : Row K) : Prop :=
  Fits n u ∧ ∀ j < n, rdE2 M (p+2*j) =
    ⟨u.num.coeff (n-1-j),u.den.coeff (n-1-j)⟩

theorem eval_limb (a : Nat → E2) (z : K) (n : Nat) (proj : E2 →+ K)
    (linear : ∀ b x, proj (b * algebraMap K E2 x) = proj b * x) :
    proj (horner a (algebraMap K E2 z) n) = horner (fun i => proj (a i)) z n := by
  induction n with
  | zero => simp [horner]
  | succ n ih => rw [horner,map_add,linear,ih,horner]

theorem stored_eval {M : Mem} {p n : Nat} {u : Row K} (h : Stored M p n u) (z : K) :
    horner (fun i => rdE2 M (p+2*i)) (algebraMap K E2 z) n =
      (⟨u.num.eval z,u.den.eval z⟩ : E2) := by
  have limb (k : Nat) (P : K[X]) (hp : P.natDegree < n)
      (he : ∀ i < n, Samples.project 1 k (rdE2 M (p+2*i)) = P.coeff (n-1-i)) :
      Samples.project 1 k (horner (fun i => rdE2 M (p+2*i)) (algebraMap K E2 z) n) = P.eval z := by
    rw [eval_limb _ _ _ _ (Samples.project_linear 1 k),horner_sum,eval_eq_sum_range' hp]
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.mp hi
    rw [he _ (by omega),show n-1-(n-1-i) = i by omega]
  apply QuadraticAlgebra.ext
  · exact limb 0 u.num h.1.1 (fun i hi => by rw [h.2 i hi]; rfl)
  · exact limb 1 u.den h.1.2 (fun i hi => by rw [h.2 i hi]; rfl)

def finish (d : Nat) : List SOp := [.mul d 33 187,.op .xor d 32 d]
def residual (p n d : Nat) : XIR := .seq (evaluateAt p n) (sIR (finish d))

theorem finish_ok {d : Nat} (hd : d = 192 ∨ d = 193) : ∀ o ∈ finish d, o.Ok := by
  simp [finish,SOp.Ok,Trk,regs]; omega

theorem residual_static (p n d : Nat) (hn : n < 2^64) (hd : d = 192 ∨ d = 193) :
    WF (residual p n d) ∧ NoLoopT (residual p n d) ∧ hasOut (residual p n d) = false ∧
    sizeIR (residual p n d) = 78 ∧ (∀ t, cost (residual p n d) t = 34+44*n) ∧
    ∀ i, 38 < i → i ≠ d → ¬ Writes (residual p n d) i := by
  obtain ⟨⟨hw,hl,ho,_,_⟩,hz,hc,hf⟩ := at_static p n hn
  refine ⟨⟨hw,wf_sIR _ (finish_ok hd)⟩,⟨hl,noLoopT_sIR _⟩,?_,?_,?_,?_⟩
  · simp [residual,hasOut,ho,hasOut_sIR]
  · simp [residual,sizeIR,hz,sizeIR_sIR,finish,sSize]
  · intro t; simp [residual,cost,hc,cost_sIR,finish,sCost]; omega
  · intro i hi he
    have := hf i (by omega) (.inr hi)
    simp [residual,Writes,this,writes_sIR_iff,finish,SOp.Wr,SOp.dst,SOp.isMul,he]; omega

theorem finish_sem (I : Array Word) (u : St) (hu : Inv u.M) {d : Nat}
    (hd : d = 192 ∨ d = 193) :
    let v := semXIR I (sIR (finish d)) u
    Inv v.M ∧ rdK v.M d = (rdE2 u.M 32).re + (rdE2 u.M 32).im * rdK u.M 187 ∧
    ∀ i, regs ≤ i → rd v.M i = rd u.M i := by
  obtain ⟨hr,hg,hw,_⟩ := sIR_sem I (rd u.M) _ u (rd u.M) hu (finish_ok hd)
    (fun _ _ => rfl) (fun _ _ => rfl) (by simp [finish,sLd,SOp.LdOk])
  refine ⟨hw,?_,hg⟩
  change wK (rd (semXIR I (sIR (finish d)) u).M d) = wK (rd u.M 32) + wK (rd u.M 33) * wK (rd u.M 187)
  rw [hr d (by unfold Trk regs; omega)]
  simp [finish,sRun,SOp.step,show 32 ≠ d by omega,eval_xor,
    wK_xor,mulKW_spec]

theorem residual_sem (I : Array Word) (s : St) (hs : Inv s.M) {p n d : Nat}
    (hp : regs ≤ p) (hb : p+2*n < 2^64) (hd : d = 192 ∨ d = 193)
    {r : Row K} (h : Stored s.M p n r) :
    let v := semXIR I (residual p n d) s
    Inv v.M ∧ rdK v.M d = Solver.residual r (rdK s.M 186) (rdK s.M 187) ∧
    ∀ i, regs ≤ i → rd v.M i = rd s.M i := by
  dsimp only [residual,semXIR_seq]
  let u := semXIR I (evaluateAt p n) s
  obtain ⟨hu,_,_,he,hf⟩ := at_sem p n hp hb I s hs
  have hv : rdE2 u.M 32 = ⟨r.num.eval (rdK s.M 186),r.den.eval (rdK s.M 186)⟩ :=
    he.trans (stored_eval h _)
  have hy : rd u.M 187 = rd s.M 187 := frame I _ s (at_static p n (by omega)).1.1 hs _
    (by decide) ((at_static p n (by omega)).2.2.2 _ (by decide) (.inr (by decide)))
  obtain ⟨hw,ho,hg⟩ := finish_sem I u hu hd
  refine ⟨hw,ho.trans ?_,fun i hi => (hg i hi).trans (hf i hi)⟩
  rw [hv, Solver.residual, CharTwo.sub_eq_add, show rdK u.M 187 = rdK s.M 187 from congrArg wK hy]

def capacity (l : Fin 3) := Rows.quota l + 1
def bank (side : Bool) : Nat := 2^33 + 2^24 + if side then 2^18 else 0
theorem layout (l : Fin 3) :
    regs ≤ bank false ∧ Samples.stop l ≤ bank false ∧
    bank false + 2*capacity l ≤ bank true ∧ bank true + 2*capacity l < XB.mem6B ∧
    bank true + 2*capacity l < 2^64 := by
  fin_cases l <;> decide

def discrepancies (l : Fin 3) : XIR :=
  .seq (residual (bank false) (capacity l) 192) (residual (bank true) (capacity l) 193)

theorem discrepancies_static (l : Fin 3) :
    WF (discrepancies l) ∧ NoLoopT (discrepancies l) ∧ hasOut (discrepancies l) = false ∧
    sizeIR (discrepancies l) = 157 ∧ (∀ t, cost (discrepancies l) t = 69+88*capacity l) ∧
    ∀ i, 38 < i → i ≠ 192 → i ≠ 193 → ¬ Writes (discrepancies l) i := by
  obtain ⟨_,_,_,_,hb⟩ := layout l
  obtain ⟨wa,la,oa,za,ca,fa⟩ := residual_static (bank false) (capacity l) 192 (by omega) (.inl rfl)
  obtain ⟨wb,lb,ob,zb,cb,fb⟩ := residual_static (bank true) (capacity l) 193 (by omega) (.inr rfl)
  refine ⟨⟨wa,wb⟩,⟨la,lb⟩,?_,?_,?_,?_⟩
  · simp [discrepancies,hasOut,oa,ob]
  · simp [discrepancies,sizeIR,za,zb]
  · intro t; simp [discrepancies,cost,ca,cb]; omega
  · intro i hi ha hb'
    exact not_or.mpr ⟨fa i hi ha,fb i hi hb'⟩

theorem discrepancies_sem (l : Fin 3) (I : Array Word) (s : St) (hs : Inv s.M)
    {a b : Row K} (ha : Stored s.M (bank false) (capacity l) a)
    (hb : Stored s.M (bank true) (capacity l) b) :
    let v := semXIR I (discrepancies l) s
    Inv v.M ∧ rdK v.M 192 = Solver.residual a (rdK s.M 186) (rdK s.M 187) ∧
    rdK v.M 193 = Solver.residual b (rdK s.M 186) (rdK s.M 187) ∧
    ∀ i, regs ≤ i → rd v.M i = rd s.M i := by
  dsimp only [discrepancies,semXIR_seq]
  obtain ⟨hl,_,hm,_,hh⟩ := layout l
  let u := semXIR I (residual (bank false) (capacity l) 192) s
  obtain ⟨hu,he,hf⟩ := residual_sem I s hs hl (by omega) (.inl rfl) ha
  have hb' : Stored u.M (bank true) (capacity l) b := by
    refine ⟨hb.1,fun j hj => ?_⟩
    exact (rdE2_of_frame (hf _ (by omega)) (hf _ (by omega))).trans (hb.2 j hj)
  obtain ⟨hv,hg,hk⟩ := residual_sem I u hu (by omega) (by omega) (.inr rfl) hb'
  obtain ⟨wa,_,_,_,_,fa⟩ := residual_static (bank false) (capacity l) 192 (by omega) (.inl rfl)
  obtain ⟨wb,_,_,_,_,fb⟩ := residual_static (bank true) (capacity l) 193 (by omega) (.inr rfl)
  refine ⟨hv,?_,hg.trans ?_,fun i hi => (hk i hi).trans (hf i hi)⟩
  · exact (congrArg wK (frame I _ u wb hu 192 (by decide)
      (fb 192 (by decide) (by decide)))).trans he
  · exact congrArg₂ (Solver.residual b)
      (congrArg wK (frame I _ s wa hs 186 (by decide) (fa 186 (by decide) (by decide))))
      (congrArg wK (frame I _ s wa hs 187 (by decide) (fa 187 (by decide) (by decide))))

end Lvm6.Balanced.Decoder

namespace Lvm6.Balanced.Decoder
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters
open Solver (Row)
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

def fetch : XIR := .seq (.load 186 190) (.load 187 191)
def observe (l : Fin 3) : XIR := .seq fetch (discrepancies l)

theorem fetch_sem (I : Array Word) (s : St) (hs : Inv s.M) {p q : Nat}
    (hp : rd s.M 190 = toWord p) (hq : rd s.M 191 = toWord q)
    (bp : p < 2^64) (bq : q < 2^64) (lq : regs ≤ q) :
    let v := semXIR I fetch s
    Inv v.M ∧ rdK v.M 186 = rdK s.M p ∧ rdK v.M 187 = rdK s.M q ∧
    ∀ i, regs ≤ i → rd v.M i = rd s.M i := by
  dsimp only [fetch,semXIR_seq]
  let u := semXIR I (.load 186 190) s
  obtain ⟨he,hf,hu⟩ := load_sem I s hs (d := 186) (by decide) (by decide) hp bp
  obtain ⟨hg,hk,hv⟩ := load_sem I u hu (d := 187) (p := 191) (by decide) (by decide)
    ((hf 191 (by decide)).trans hq) bq
  refine ⟨hv,congrArg wK ((hk 186 (by decide)).trans he),
    congrArg wK (hg.trans (hf q (by unfold regs at lq; omega))),?_⟩
  intro i hi
  unfold regs at hi
  exact (hk i (by omega)).trans (hf i (by omega))

theorem Stored.frame {M N : Mem} {p n : Nat} {a : Row K} (h : Stored M p n a)
    (hp : regs ≤ p) (hf : ∀ i, regs ≤ i → rd N i = rd M i) : Stored N p n a := by
  refine ⟨h.1,fun j hj => ?_⟩
  exact (rdE2_of_frame (hf _ (by omega)) (hf _ (by omega))).trans (h.2 j hj)

theorem observe_static (l : Fin 3) :
    WF (observe l) ∧ NoLoopT (observe l) ∧ hasOut (observe l) = false ∧
    sizeIR (observe l) = 161 ∧ (∀ t, cost (observe l) t = 73+88*capacity l) ∧
    ∀ i, 38 < i → i ≠ 186 → i ≠ 187 → i ≠ 192 → i ≠ 193 → ¬ Writes (observe l) i := by
  obtain ⟨hw,hl,ho,hz,hc,hf⟩ := discrepancies_static l
  refine ⟨⟨by simp [fetch,WF],hw⟩,⟨by simp [fetch,NoLoopT],hl⟩,?_,?_,?_,?_⟩
  · simp [observe,fetch,hasOut,ho]
  · simp [observe,fetch,sizeIR,hz]
  · intro t; simp [observe,fetch,cost,hc]; omega
  · intro i hi h1 h2 h3 h4
    simp [observe,fetch,Writes,hf i hi h3 h4,h1,h2]

theorem observe_sem (l : Fin 3) (I : Array Word) (s : St) (hs : Inv s.M)
    {a b : Row K} (ha : Stored s.M (bank false) (capacity l) a)
    (hb : Stored s.M (bank true) (capacity l) b)
    {j k : Nat} (hj : j < Rows.quota l) (hk : k < Samples.width l)
    (hp : rd s.M 190 = toWord (Rows.coords+j)) (hq : rd s.M 191 = toWord (Samples.start l j+k)) :
    let x := rdK s.M (Rows.coords+j)
    let y := Samples.sample l s.M k j
    let v := semXIR I (observe l) s
    Inv v.M ∧ rdK v.M 186 = x ∧ rdK v.M 187 = y ∧
    rdK v.M 192 = Solver.residual a x y ∧ rdK v.M 193 = Solver.residual b x y ∧
    ∀ i, regs ≤ i → rd v.M i = rd s.M i := by
  dsimp only [observe,semXIR_seq,Samples.sample,Lvm.X.rdK]
  have bp : Rows.coords+j < 2^64 := by
    have := Rows.quota_bound l
    unfold Rows.coords Rows.countAddr; omega
  have bq : Samples.start l j+k < 2^64 := by
    have he := Samples.start_mono l (Nat.succ_le_of_lt hj)
    have ht := (Samples.limits l).2.2.2.2
    unfold Samples.stop XB.mem6B at ht
    rw [Samples.start,Nat.succ_mul] at he
    unfold Samples.start at *
    omega
  have lq : regs ≤ Samples.start l j+k := by
    have := (Samples.limits l).2.1
    unfold Samples.start; omega
  let u := semXIR I fetch s
  obtain ⟨hu,hx,hy,hf⟩ := fetch_sem I s hs hp hq bp bq lq
  obtain ⟨hl,_,hm,_,_⟩ := layout l
  obtain ⟨hv,he,hg,hi⟩ := discrepancies_sem l I u hu (ha.frame hl hf) (hb.frame (by omega) hf)
  obtain ⟨hw,_,_,_,_,hn⟩ := discrepancies_static l
  have keep (i : Nat) (h : 38 < i) (h' : i < 192) :
      rdK (semXIR I (discrepancies l) u).M i = rdK u.M i :=
    congrArg wK (frame I _ u hw hu i (by unfold regs; omega) (hn i h (by omega) (by omega)))
  exact ⟨hv,(keep 186 (by decide) (by decide)).trans hx,(keep 187 (by decide) (by decide)).trans hy,
    he.trans (congrArg₂ (Solver.residual a) hx hy),hg.trans (congrArg₂ (Solver.residual b) hx hy),
    fun i h => (hi i h).trans (hf i h)⟩

end Lvm6.Balanced.Decoder

namespace Lvm6.Balanced.Decoder
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters
open Solver (Row)
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 10000

inductive Pivot where
  | skip | leftOnly | rightOnly | leftMix | rightMix

noncomputable def choose (a b : K) (m n : Nat) : Pivot :=
  if a = 0 then if b = 0 then .skip else .rightOnly
  else if b = 0 then .leftOnly else if m ≤ n then .leftMix else .rightMix

noncomputable def next (u v : Row K) (x a b : K) : Pivot → Solver.Pair K
  | .skip => (u,v)
  | .leftOnly => (Solver.shift x u,v)
  | .rightOnly => (Solver.shift x v,u)
  | .leftMix => (Solver.shift x u,Solver.combine a b u v)
  | .rightMix => (Solver.shift x v,Solver.combine b a v u)

theorem choose_step (u v : Row K) (x y : K) :
    let a := Solver.residual u x y
    let b := Solver.residual v x y
    next u v x a b (choose a b u.w v.w) = Solver.step u v x y := by
  dsimp only [choose,Solver.step]
  split_ifs <;> rfl

def compareWeights : XIR := .blk [.op .ltu 194 189 188]
def dispatch (p : Pivot → XIR) : XIR :=
  .seq compareWeights (.ite 192
    (.ite 193 (.ite 194 (p .rightMix) (p .leftMix)) (p .leftOnly))
    (.ite 193 (p .rightOnly) (p .skip)))

theorem dispatch_static (p : Pivot → XIR)
    (hp : ∀ i, WF (p i) ∧ NoLoopT (p i) ∧ hasOut (p i) = false) :
    WF (dispatch p) ∧ NoLoopT (dispatch p) ∧ hasOut (dispatch p) = false ∧
    sizeIR (dispatch p) = 6 + sizeIR (p .skip) + sizeIR (p .leftOnly) +
      sizeIR (p .rightOnly) + sizeIR (p .leftMix) + sizeIR (p .rightMix) ∧
    (∀ t c, (∀ i, cost (p i) t ≤ c) → cost (dispatch p) t ≤ c+5) ∧
    ∀ j, j ≠ 194 → (∀ i, ¬ Writes (p i) j) → ¬ Writes (dispatch p) j := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp [dispatch,compareWeights,WF,Prim.dst,fun i => (hp i).1]
  · simp [dispatch,compareWeights,NoLoopT,fun i => (hp i).2.1]
  · simp [dispatch,compareWeights,hasOut,fun i => (hp i).2.2]
  · simp [dispatch,compareWeights,sizeIR,blkSteps]; omega
  · intro t c h
    have := h .skip
    have := h .leftOnly
    have := h .rightOnly
    have := h .leftMix
    have := h .rightMix
    simp [dispatch,compareWeights,cost,blkSteps]; omega
  · intro j hj h
    simp [dispatch,compareWeights,Writes,Prim.dst,h,Ne.symm hj]

theorem compare_sem (I : Array Word) (s : St) (hs : Inv s.M) {m n : Nat}
    (hm : rd s.M 188 = toWord m) (hn : rd s.M 189 = toWord n)
    (bm : m < 2^64) (bn : n < 2^64) :
    let u := semXIR I compareWeights s
    Inv u.M ∧ (rd u.M 194 = 0 ↔ m ≤ n) ∧ ∀ i, i ≠ 194 → rd u.M i = rd s.M i := by
  refine ⟨inv_sem I (by simp [compareWeights,WF,Prim.dst]) hs,?_⟩
  rw [compareWeights,kc_blk_rd (by simp [Prim.dst]) I s hs.1]
  constructor
  · simp [kcEval,kcStep,upd,XOp.eval,hm,hn,BitVec.lt_def,toNat_toWord bm,toNat_toWord bn]
  · intro i hi; simp [kcEval,kcStep,upd,hi]

theorem dispatch_sem (I : Array Word) (s : St) (hs : Inv s.M) (p : Pivot → XIR)
    {m n : Nat} (hm : rd s.M 188 = toWord m) (hn : rd s.M 189 = toWord n)
    (bm : m < 2^64) (bn : n < 2^64) :
    semXIR I (dispatch p) s =
      semXIR I (p (choose (rdK s.M 192) (rdK s.M 193) m n)) (semXIR I compareWeights s) := by
  obtain ⟨_,he,hf⟩ := compare_sem I s hs hm hn bm bn
  have zero (i : Nat) : rdK s.M i = 0 ↔ rd s.M i = 0 := by
    change wK (rd s.M i) = wK 0 ↔ _
    exact wK_inj
  simp only [dispatch,semXIR_seq,semXIR_ite,hf 192 (by decide),hf 193 (by decide),he,choose,zero]
  split_ifs <;> rfl

def iteration (l : Fin 3) (p : Pivot → XIR) : XIR := .seq (observe l) (dispatch p)

theorem iteration_static (l : Fin 3) (p : Pivot → XIR)
    (hp : ∀ i, WF (p i) ∧ NoLoopT (p i) ∧ hasOut (p i) = false) :
    WF (iteration l p) ∧ NoLoopT (iteration l p) ∧ hasOut (iteration l p) = false ∧
    sizeIR (iteration l p) = 168 + sizeIR (p .skip) + sizeIR (p .leftOnly) +
      sizeIR (p .rightOnly) + sizeIR (p .leftMix) + sizeIR (p .rightMix) ∧
    (∀ t c, (∀ i, cost (p i) t ≤ c) → cost (iteration l p) t ≤ 79+88*capacity l+c) ∧
    ∀ j, 194 < j → (∀ i, ¬ Writes (p i) j) → ¬ Writes (iteration l p) j := by
  obtain ⟨hw,hl,ho,hz,hc,hf⟩ := observe_static l
  obtain ⟨aw,al,ao,az,ac,af⟩ := dispatch_static p hp
  refine ⟨⟨hw,aw⟩,⟨hl,al⟩,?_,?_,?_,?_⟩
  · simp [iteration,hasOut,ho,ao]
  · simp [iteration,sizeIR,hz,az]; omega
  · intro t c h
    have := ac t c h
    rw [iteration,cost,hc]; omega
  · intro j hj h
    exact not_or.mpr ⟨hf j (by omega) (by omega) (by omega) (by omega) (by omega),
      af j (by omega) h⟩

/-- State at entry to the selected polynomial update. -/
def Prepared (s v : St) (a b : Row K) (x y : K) : Prop :=
  Inv v.M ∧ rdK v.M 186 = x ∧ rdK v.M 187 = y ∧
  rdK v.M 192 = Solver.residual a x y ∧ rdK v.M 193 = Solver.residual b x y ∧
  ∀ i, 38 < i → i ≠ 186 → i ≠ 187 → i ≠ 192 → i ≠ 193 → i ≠ 194 →
    rd v.M i = rd s.M i

theorem iteration_sem (l : Fin 3) (I : Array Word) (s : St) (hs : Inv s.M)
    (p : Pivot → XIR) {a b : Row K} (ha : Stored s.M (bank false) (capacity l) a)
    (hb : Stored s.M (bank true) (capacity l) b)
    (hm : rd s.M 188 = toWord a.w) (hn : rd s.M 189 = toWord b.w)
    (bm : a.w < 2^64) (bn : b.w < 2^64)
    {j k : Nat} (hj : j < Rows.quota l) (hk : k < Samples.width l)
    (hp : rd s.M 190 = toWord (Rows.coords+j)) (hq : rd s.M 191 = toWord (Samples.start l j+k)) :
    let x := rdK s.M (Rows.coords+j)
    let y := Samples.sample l s.M k j
    ∃ i v, Prepared s v a b x y ∧
      next a b x (rdK v.M 192) (rdK v.M 193) i = Solver.step a b x y ∧
      semXIR I (iteration l p) s = semXIR I (p i) v := by
  let u := semXIR I (observe l) s
  obtain ⟨hu,hx,hy,he,hg,hi⟩ := observe_sem l I s hs ha hb hj hk hp hq
  obtain ⟨hw,_,_,_,_,hf⟩ := observe_static l
  have keep (i : Nat) (h : 38 < i) (h1 : i ≠ 186) (h2 : i ≠ 187) (h3 : i ≠ 192)
      (h4 : i ≠ 193) : rd u.M i = rd s.M i := by
    by_cases hr : i < regs
    · exact frame I _ s hw hs i hr (hf i h h1 h2 h3 h4)
    · exact hi i (by omega)
  have wm := (keep 188 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hm
  have wn := (keep 189 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hn
  obtain ⟨hv,_,hk'⟩ := compare_sem I u hu wm wn bm bn
  let v := semXIR I compareWeights u
  have cell (i : Nat) (h : i ≠ 194) : rdK v.M i = rdK u.M i := congrArg wK (hk' i h)
  refine ⟨choose (rdK u.M 192) (rdK u.M 193) a.w b.w,v,?_,?_,dispatch_sem I u hu p wm wn bm bn⟩
  · exact ⟨hv,(cell 186 (by decide)).trans hx,(cell 187 (by decide)).trans hy,
      (cell 192 (by decide)).trans he,(cell 193 (by decide)).trans hg,
      fun i h h1 h2 h3 h4 h5 => (hk' i h5).trans (keep i h h1 h2 h3 h4)⟩
  · change rdK u.M 192 = _ at he
    change rdK u.M 193 = _ at hg
    rw [cell 192 (by decide),cell 193 (by decide),he,hg]
    exact choose_step a b _ _

end Lvm6.Balanced.Decoder

namespace Lvm6.Balanced.Decoder
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters Polynomial
open Solver (Row)
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000

def limb (den : Bool) (u : Row K) := if den then u.den else u.num
def lower (p : K[X]) : Nat → K
  | 0 => 0
  | j+1 => p.coeff j

theorem shift_coeff (p : K[X]) (x : K) (j : Nat) :
    ((X-C x)*p).coeff j = x*p.coeff j + lower p j := by
  rw [sub_mul,coeff_sub,coeff_C_mul,CharTwo.sub_eq_add,add_comm]
  cases j <;> simp [lower,coeff_X_mul]

/-- Input 40,41 holds one coefficient from each row. Input 42,43
holds the next lower coefficients, or zeros at degree zero. -/
def arithmetic : Pivot → List SOp
  | .skip => [.op .or 44 40 40,.op .or 45 41 41]
  | .leftOnly => [.mul 44 186 40,.op .xor 44 44 42,.op .or 45 41 41]
  | .rightOnly => [.mul 44 186 41,.op .xor 44 44 43,.op .or 45 40 40]
  | .leftMix => [.mul 44 186 40,.op .xor 44 44 42,.mul 45 192 41,.mul 46 193 40,.op .xor 45 45 46]
  | .rightMix => [.mul 44 186 41,.op .xor 44 44 43,.mul 45 193 40,.mul 46 192 41,.op .xor 45 45 46]

theorem arithmetic_ok (i : Pivot) : ∀ o ∈ arithmetic i, o.Ok := by
  cases i <;> simp [arithmetic,SOp.Ok,Trk,regs]

theorem arithmetic_static (i : Pivot) :
    WF (sIR (arithmetic i)) ∧ NoLoopT (sIR (arithmetic i)) ∧ hasOut (sIR (arithmetic i)) = false ∧
    sizeIR (sIR (arithmetic i)) ≤ 47 ∧ (∀ t, cost (sIR (arithmetic i)) t ≤ 47) ∧
    ∀ j, 46 < j → ¬ Writes (sIR (arithmetic i)) j := by
  refine ⟨wf_sIR _ (arithmetic_ok i),noLoopT_sIR _,hasOut_sIR _,?_,?_,?_⟩
  · cases i <;> simp [sizeIR_sIR,arithmetic,sSize]
  · intro t; cases i <;> simp [cost_sIR,arithmetic,sCost]
  · intro j hj
    cases i <;> simp [writes_sIR_iff,arithmetic,SOp.Wr,SOp.dst,SOp.isMul] <;> omega

theorem arithmetic_sem (I : Array Word) (s : St) (hs : Inv s.M)
    (u v : Row K) (den : Bool) (j : Nat) (i : Pivot)
    (hu : rdK s.M 40 = (limb den u).coeff j) (hv : rdK s.M 41 = (limb den v).coeff j)
    (lu : rdK s.M 42 = lower (limb den u) j) (lv : rdK s.M 43 = lower (limb den v) j) :
    let t := semXIR I (sIR (arithmetic i)) s
    let r := next u v (rdK s.M 186) (rdK s.M 192) (rdK s.M 193) i
    Inv t.M ∧ rdK t.M 44 = (limb den r.1).coeff j ∧ rdK t.M 45 = (limb den r.2).coeff j ∧
    ∀ k, regs ≤ k → rd t.M k = rd s.M k := by
  obtain ⟨hr,hf,hi,_⟩ := sIR_sem I (rd s.M) _ s (rd s.M) hs (arithmetic_ok i)
    (fun _ _ => rfl) (fun _ _ => rfl) (by cases i <;> simp [arithmetic,sLd,SOp.LdOk])
  refine ⟨hi,?_,?_,hf⟩
  · unfold Lvm.X.rdK at *
    rw [hr 44 (by simp [Trk,regs])]
    cases den <;> cases i <;>
      simp [arithmetic,sRun,SOp.step,eval_xor,wK_xor,mulKW_spec,next,limb,
        Solver.shift,shift_coeff] at hu hv lu lv ⊢ <;> simp_all only
  · unfold Lvm.X.rdK at *
    rw [hr 45 (by simp [Trk,regs])]
    cases den <;> cases i <;>
      simp [arithmetic,sRun,SOp.step,eval_xor,wK_xor,mulKW_spec,next,limb,
        Solver.combine,coeff_C_mul,CharTwo.sub_eq_add] at hu hv ⊢ <;> simp_all only

end Lvm6.Balanced.Decoder

namespace Lvm6.Balanced.Decoder
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters
open Solver (Row)
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

/-- Two zero words following each bank supply the missing lower term at degree zero. -/
theorem padded_layout (l : Fin 3) : regs ≤ bank false ∧
    bank false + 2*capacity l + 2 ≤ bank true ∧ bank true + 2*capacity l + 2 < XB.mem6B := by
  fin_cases l <;> decide

def Addresses (M : Mem) (p q : Nat) : Prop :=
  rd M 47 = toWord p ∧ rd M 48 = toWord q ∧ rd M 49 = toWord (p+2) ∧ rd M 50 = toWord (q+2)

def readOps : List SOp := [.ld 40 47,.ld 41 48,.ld 42 49,.ld 43 50]
def writeOps : XIR := .seq (.store 47 44) (.store 48 45)

theorem read_ok : ∀ o ∈ readOps, o.Ok := by simp [readOps,SOp.Ok,Trk,regs]

theorem read_sem (I : Array Word) (s : St) (hs : Inv s.M) {p q : Nat}
    (h : Addresses s.M p q) (hl : regs ≤ p) (hm : p < q) (hh : q+2 < 2^64) :
    let t := semXIR I (sIR readOps) s
    Inv t.M ∧ rdK t.M 40 = rdK s.M p ∧ rdK t.M 41 = rdK s.M q ∧
    rdK t.M 42 = rdK s.M (p+2) ∧ rdK t.M 43 = rdK s.M (q+2) ∧
    ∀ i, 43 < i → rd t.M i = rd s.M i := by
  obtain ⟨ha,hb,hc,hd⟩ := h
  have ea := toNat_toWord (by omega : p < 2^64)
  have eb := toNat_toWord (by omega : q < 2^64)
  have ec := toNat_toWord (by omega : p+2 < 2^64)
  have ed := toNat_toWord hh
  have ld : sLd (rd s.M) readOps (rd s.M) := by
    simp [readOps,sLd,SOp.LdOk,SOp.step,ha,hb,hc,hd,ea,eb,ec,ed]; omega
  obtain ⟨hr,hf,hi,_⟩ := sIR_sem I _ _ s _ hs read_ok (fun _ _ => rfl) (fun _ _ => rfl) ld
  refine ⟨hi,?_,?_,?_,?_,?_⟩
  · rw [Lvm.X.rdK,hr 40 (by simp [Trk,regs])]
    simp [readOps,sRun,SOp.step,ha,ea,Lvm.X.rdK]
  · rw [Lvm.X.rdK,hr 41 (by simp [Trk,regs])]
    simp [readOps,sRun,SOp.step,hb,eb,Lvm.X.rdK]
  · rw [Lvm.X.rdK,hr 42 (by simp [Trk,regs])]
    simp [readOps,sRun,SOp.step,hc,ec,Lvm.X.rdK]
  · rw [Lvm.X.rdK,hr 43 (by simp [Trk,regs])]
    simp [readOps,sRun,SOp.step,hd,ed,Lvm.X.rdK]
  · intro i hi'
    by_cases h : i < regs
    · exact frame I _ s (wf_sIR _ read_ok) hs i h (by
        simp [writes_sIR_iff,readOps,SOp.Wr,SOp.dst,SOp.isMul]; omega)
    · exact hf i (by omega)

theorem write_sem (I : Array Word) (s : St) (hs : Inv s.M) {p q : Nat}
    (hp : rd s.M 47 = toWord p) (hq : rd s.M 48 = toWord q)
    (hl : regs ≤ p) (hm : p < q) (hh : q < 2^64) (hb : q < s.M.size) :
    let t := semXIR I writeOps s
    Inv t.M ∧ rdK t.M p = rdK s.M 44 ∧ rdK t.M q = rdK s.M 45 ∧
    ∀ i, 46 < i → i ≠ p → i ≠ q → rd t.M i = rd s.M i := by
  dsimp only [writeOps,semXIR_seq]
  let u := semXIR I (.store 47 44) s
  obtain ⟨he,hf,hu⟩ := store_sem I s hs (v := 44) (by decide) (by decide) hp hl (by omega) (by omega)
  have hb' : q < u.M.size := by unfold u; rw [size_sem]; exact hb
  unfold regs at hl
  obtain ⟨hg,hk,hv⟩ := store_sem I u hu (v := 45) (p := 48) (by decide) (by decide)
    ((hf 48 (by omega) (by decide)).trans hq) (by unfold regs; omega) hh hb'
  refine ⟨hv,congrArg wK ((hk p (by omega) (by unfold cTmp; omega)).trans he),
    congrArg wK (hg.trans (hf 45 (by omega) (by decide))),?_⟩
  intro i hi h1 h2
  exact (hk i h2 (by unfold cTmp; omega)).trans (hf i h1 (by unfold cTmp; omega))

def updateCell (i : Pivot) : XIR := .seq (sIR readOps) (.seq (sIR (arithmetic i)) writeOps)

theorem updateCell_static (i : Pivot) :
    WF (updateCell i) ∧ NoLoopT (updateCell i) ∧ hasOut (updateCell i) = false ∧
    sizeIR (updateCell i) ≤ 69 ∧ (∀ t, cost (updateCell i) t ≤ 67) ∧
    ∀ j, 46 < j → ¬ Writes (updateCell i) j := by
  obtain ⟨hw,hl,ho,hz,hc,hf⟩ := arithmetic_static i
  refine ⟨⟨wf_sIR _ read_ok,hw,by simp [writeOps,WF,cTmp]⟩,
    ⟨noLoopT_sIR _,hl,by simp [writeOps,NoLoopT]⟩,?_,?_,?_,?_⟩
  · simp [updateCell,writeOps,hasOut,hasOut_sIR]
  · rw [updateCell,sizeIR,sizeIR,sizeIR_sIR]
    simp [readOps,sSize,writeOps,sizeIR]; omega
  · intro t
    rw [updateCell,cost,cost,cost_sIR]
    have := hc t
    simp [readOps,sCost,writeOps,cost]; omega
  · intro j hj
    have hr : ¬ Writes (sIR readOps) j := by
      simp [writes_sIR_iff,readOps,SOp.Wr,SOp.dst,SOp.isMul]; omega
    simp [updateCell,writeOps,Writes,hr,hf j hj,cTmp]; omega

theorem updateCell_sem (I : Array Word) (s : St) (hs : Inv s.M) {p q : Nat}
    (h : Addresses s.M p q) (hl : regs ≤ p) (hm : p < q) (hh : q+2 < 2^64) (hb : q < s.M.size)
    (u v : Row K) (den : Bool) (j : Nat) (i : Pivot)
    (hu : rdK s.M p = (limb den u).coeff j) (hv : rdK s.M q = (limb den v).coeff j)
    (lu : rdK s.M (p+2) = lower (limb den u) j) (lv : rdK s.M (q+2) = lower (limb den v) j) :
    let t := semXIR I (updateCell i) s
    let r := next u v (rdK s.M 186) (rdK s.M 192) (rdK s.M 193) i
    Inv t.M ∧ rdK t.M p = (limb den r.1).coeff j ∧ rdK t.M q = (limb den r.2).coeff j ∧
    ∀ k, 46 < k → k ≠ p → k ≠ q → rd t.M k = rd s.M k := by
  dsimp only [updateCell,semXIR_seq]
  let a := semXIR I (sIR readOps) s
  let b := semXIR I (sIR (arithmetic i)) a
  obtain ⟨ha,e1,e2,e3,e4,fa⟩ := read_sem I s hs h hl hm hh
  obtain ⟨hb',ea,eb,fb⟩ := arithmetic_sem I a ha u v den j i
    (e1.trans hu) (e2.trans hv) (e3.trans lu) (e4.trans lv)
  obtain ⟨hw,_,_,_,_,hf⟩ := arithmetic_static i
  have keep (k : Nat) (hk : 46 < k) : rd b.M k = rd s.M k := by
    refine Eq.trans ?_ (fa k (by omega))
    by_cases hr : k < regs
    · exact frame I _ a hw ha k hr (hf k hk)
    · exact fb k (by omega)
  have size : q < b.M.size := by unfold b a; rw [size_sem,size_sem]; exact hb
  obtain ⟨ht,ep,eq,ft⟩ := write_sem I b hb' ((keep 47 (by decide)).trans h.1)
    ((keep 48 (by decide)).trans h.2.1) hl hm (by omega) size
  have cell (k : Nat) (hk : 43 < k) : rdK a.M k = rdK s.M k := congrArg wK (fa k hk)
  rw [cell 186 (by decide),cell 192 (by decide),cell 193 (by decide)] at ea eb
  exact ⟨ht,ep.trans ea,eq.trans eb,fun k hk kp kq => (ft k hk kp kq).trans (keep k hk)⟩

end Lvm6.Balanced.Decoder

namespace Lvm6.Balanced.Decoder
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters
open Solver (Row)
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000

def Padded (M : Mem) (p n : Nat) (a : Row K) : Prop :=
  Stored M p n a ∧ rdK M (p+2*n) = 0 ∧ rdK M (p+2*n+1) = 0

def oddWord (j : Nat) : Bool := decide (j%2 = 1)
def termAt (a : Row K) (n j : Nat) := (limb (oddWord j) a).coeff (n-1-j/2)

theorem Padded.read {M : Mem} {p n : Nat} {a : Row K} (h : Padded M p n a)
    (j : Nat) (hj : j < 2*n) : rdK M (p+j) = termAt a n j := by
  have he := h.1.2 (j/2) (by omega)
  unfold termAt oddWord
  by_cases ho : j%2 = 1
  · rw [show p+j = p+2*(j/2)+1 by omega]
    rw [show decide (j%2 = 1) = true by simp [ho]]
    exact congrArg (fun z : E2 => z.im) he
  · rw [show p+j = p+2*(j/2) by omega]
    rw [show decide (j%2 = 1) = false by simp [ho]]
    exact congrArg (fun z : E2 => z.re) he

theorem Padded.look {M : Mem} {p n : Nat} {a : Row K} (h : Padded M p n a)
    (j : Nat) (hj : j < 2*n) :
    rdK M (p+j+2) = lower (limb (oddWord j) a) (n-1-j/2) := by
  by_cases he : j+2 < 2*n
  · rw [Nat.add_assoc,h.read _ he,termAt,show oddWord (j+2) = oddWord j by
          unfold oddWord; rw [show (j+2)%2 = j%2 by omega],
        show n-1-j/2 = n-1-(j+2)/2+1 by omega,lower]
  · rw [show n-1-j/2 = 0 by omega,lower]
    by_cases hj' : j+2 = 2*n
    · rw [show p+j+2 = p+2*n by omega,h.2.1]
    · rw [show p+j+2 = p+2*n+1 by omega,h.2.2]

def Outside (j k : Nat) : Prop :=
  52 < k ∧ (k < bank false ∨ bank false+j ≤ k) ∧ (k < bank true ∨ bank true+j ≤ k)

def Prefix (M : Mem) (p n j : Nat) (a : Row K) :=
  ∀ k < j, rdK M (p+k) = termAt a n k

theorem padded_of_prefix {M N : Mem} {n p : Nat} {a : Row K}
    (h : Prefix M p n (2*n) a) (ha : Fits n a)
    (h0 : rdK M (p+2*n) = rdK N (p+2*n)) (h1 : rdK M (p+2*n+1) = rdK N (p+2*n+1))
    {b : Row K} (hb : Padded N p n b) : Padded M p n a := by
  refine ⟨⟨ha,fun j hj => ?_⟩,h0.trans hb.2.1,h1.trans hb.2.2⟩
  apply QuadraticAlgebra.ext
  · have he := h (2*j) (by omega)
    rw [termAt,show oddWord (2*j) = false by simp [oddWord],show 2*j/2 = j by omega] at he
    exact he
  · have he := h (2*j+1) (by omega)
    rw [termAt,show oddWord (2*j+1) = true by simp [oddWord],
      show (2*j+1)/2 = j by omega,← Nat.add_assoc] at he
    exact he

def startWalk (l : Fin 3) : XIR := .blk [
  .const 47 (toWord (bank false)),.const 48 (toWord (bank true)),
  .const 49 (toWord (bank false+2)),.const 50 (toWord (bank true+2)),
  .const 51 (toWord (2*capacity l))]

def bump : XIR := .blk [.op .add 47 47 cOne,.op .add 48 48 cOne,
  .op .add 49 49 cOne,.op .add 50 50 cOne]
def body (i : Pivot) := XIR.seq (updateCell i) bump
def walk (l : Fin 3) (i : Pivot) : XIR :=
  .seq (startWalk l) (.loopK 52 51 (toWord (2*capacity l)) (body i))

theorem bump_sem (I : Array Word) (s : St) (hs : Inv s.M) {p q : Nat} (h : Addresses s.M p q) :
    let t := semXIR I bump s
    Inv t.M ∧ Addresses t.M (p+1) (q+1) ∧ ∀ k, 50 < k → rd t.M k = rd s.M k := by
  obtain ⟨ha,hb,hc,hd⟩ := h
  have hone : rd s.M cOne = toWord 1 := hs.2 0 (by decide)
  have add (x : Nat) : XOp.add.eval (toWord x) (toWord 1) = toWord (x+1) := add_one_toWord x
  refine ⟨inv_sem I (by simp [bump,WF,Prim.dst]) hs,?_⟩
  rw [Addresses,bump,kc_blk_rd (by simp [Prim.dst]) I s hs.1]
  constructor
  · simp [kcEval,kcStep,upd,ha,hb,hc,hd,hone,add,
      show cOne ≠ 47 by decide,show cOne ≠ 48 by decide,show cOne ≠ 49 by decide]
  · intro k hk
    simp [kcEval,kcStep,upd,show k ≠ 47 by omega,show k ≠ 48 by omega,
      show k ≠ 49 by omega,show k ≠ 50 by omega]

structure Walking (l : Fin 3) (M : Mem) (r : Solver.Pair K) (j : Nat) (s : St) : Prop where
  inv : Inv s.M
  size : s.M.size = M.size
  addr : Addresses s.M (bank false+j) (bank true+j)
  left : Prefix s.M (bank false) (capacity l) j r.1
  right : Prefix s.M (bank true) (capacity l) j r.2
  keep : ∀ k, Outside j k → rd s.M k = rd M k

theorem walk_entry (l : Fin 3) (M : Mem) (r : Solver.Pair K) (t : St)
    (ht : Inv t.M) (hz : t.M.size = M.size)
    (he : Addresses t.M (bank false) (bank true) ∧ rd t.M 51 = toWord (2*capacity l) ∧
      ∀ k, 52 < k → rd t.M k = rd M k) :
    Walking l M r 0 ⟨entryK 52 51 (toWord (2*capacity l)) t.M,t.o⟩ := by
  refine ⟨inv_entryK ht (by decide),?_,?_,fun _ hj => False.elim (by omega),
    fun _ hj => False.elim (by omega),?_⟩
  · simp only [size_entryK,hz]
  · dsimp only [Addresses]
    rw [entryK_frame _ (by decide) (by decide),entryK_frame _ (by decide) (by decide),
      entryK_frame _ (by decide) (by decide),entryK_frame _ (by decide) (by decide)]
    exact he.1
  · intro k hk
    have := hk.1
    rw [entryK_frame _ (by omega) (by unfold cTmp; omega)]
    exact he.2.2 k this

theorem walk_start (l : Fin 3) (I : Array Word) (s : St) (hs : Inv s.M) (r : Solver.Pair K) :
    let t := semXIR I (startWalk l) s
    Inv t.M ∧ rd t.M 51 = toWord (2*capacity l) ∧
    Walking l s.M r 0 ⟨entryK 52 51 (toWord (2*capacity l)) t.M,t.o⟩ := by
  let t := semXIR I (startWalk l) s
  have ht : Inv t.M := inv_sem I (by simp [startWalk,WF,Prim.dst]) hs
  have he : Addresses t.M (bank false) (bank true) ∧ rd t.M 51 = toWord (2*capacity l) ∧
      ∀ k, 52 < k → rd t.M k = rd s.M k := by
    unfold Addresses t startWalk
    rw [kc_blk_rd (by simp [Prim.dst]) I s hs.1]
    simp [kcEval,kcStep,upd]
    intro k hk
    simp [show k ≠ 47 by omega,show k ≠ 48 by omega,show k ≠ 49 by omega,
      show k ≠ 50 by omega,show k ≠ 51 by omega]
  exact ⟨ht,he.2.1,walk_entry l s.M r t ht (size_sem I (startWalk l) s) he⟩

theorem Prefix.more {M N : Mem} {p n j : Nat} {a : Row K} (h : Prefix M p n j a)
    (he : rdK N (p+j) = termAt a n j)
    (hf : ∀ k < j, rd N (p+k) = rd M (p+k)) : Prefix N p n (j+1) a := by
  intro k hk
  by_cases e : k = j
  · subst k; exact he
  · exact (congrArg wK (hf k (by omega))).trans (h k (by omega))

theorem Walking.unread {l : Fin 3} {M : Mem} {r : Solver.Pair K} {j : Nat} {s : St}
    (h : Walking l M r j s) (side : Bool) (k : Nat) (hk : j ≤ k) (hb : k < 2*capacity l+2) :
    rdK s.M (bank side+k) = rdK M (bank side+k) := by
  obtain ⟨hl,hm,_⟩ := padded_layout l
  unfold regs at hl
  apply congrArg wK
  apply h.keep
  cases side <;> unfold Outside <;> omega

theorem walk_step (l : Fin 3) (I : Array Word) (M : Mem) (hz : XB.mem6B ≤ M.size)
    (u v : Row K) (hu : Padded M (bank false) (capacity l) u)
    (hv : Padded M (bank true) (capacity l) v) (i : Pivot)
    (j : Nat) (s : St) (hj : j < 2*capacity l)
    (h : Walking l M (next u v (rdK M 186) (rdK M 192) (rdK M 193) i) j s) :
    Walking l M (next u v (rdK M 186) (rdK M 192) (rdK M 193) i) (j+1)
      (decS 52 (semXIR I (body i) s)) := by
  obtain ⟨hl,hm,hh⟩ := padded_layout l
  have hb : XB.mem6B < 2^64 := by decide
  have size := h.size
  let t := semXIR I (updateCell i) s
  have low (side : Bool) : rdK s.M (bank side+j+2) = rdK M (bank side+j+2) := by
    rw [Nat.add_assoc]; exact h.unread side _ (by omega) (by omega)
  obtain ⟨ht,ep,eq,ft⟩ := updateCell_sem I s h.inv h.addr (by omega) (by omega) (by omega)
    (by omega) u v (oddWord j) (capacity l-1-j/2) i
    ((h.unread false j le_rfl (by omega)).trans (hu.read j hj))
    ((h.unread true j le_rfl (by omega)).trans (hv.read j hj))
    ((low false).trans (hu.look j hj)) ((low true).trans (hv.look j hj))
  have reg (k : Nat) (hk : 52 < k) (hk' : k < regs) : rdK s.M k = rdK M k :=
    congrArg wK (h.keep k (by unfold Outside; omega))
  rw [reg 186 (by decide) (by decide),reg 192 (by decide) (by decide),
    reg 193 (by decide) (by decide)] at ep eq
  unfold regs at hl
  have addr : Addresses t.M (bank false+j) (bank true+j) := by
    obtain ⟨a,b,c,d⟩ := h.addr
    exact ⟨(ft 47 (by decide) (by omega) (by omega)).trans a,
      (ft 48 (by decide) (by omega) (by omega)).trans b,
      (ft 49 (by decide) (by omega) (by omega)).trans c,
      (ft 50 (by decide) (by omega) (by omega)).trans d⟩
  obtain ⟨hw,ha,fw⟩ := bump_sem I t ht addr
  let w := decS 52 (semXIR I bump t)
  have keep (k : Nat) (hk : 52 < k) : rd w.M k = rd t.M k :=
    (rd_decS (by omega) _).trans (fw k (by omega))
  have same (k : Nat) (hk : 52 < k) (a : k ≠ bank false+j) (b : k ≠ bank true+j) :
      rd w.M k = rd s.M k := (keep k hk).trans (ft k (by omega) a b)
  rw [body,semXIR_seq]
  refine ⟨inv_decS hw (by decide),?_,?_,h.left.more ?_ ?_,h.right.more ?_ ?_,?_⟩
  · simp only [size_decS,size_sem,h.size]
  · dsimp only [Addresses]
    rw [rd_decS (by decide),rd_decS (by decide),rd_decS (by decide),rd_decS (by decide),
      ← Nat.add_assoc (bank false) j 1,← Nat.add_assoc (bank true) j 1]
    exact ha
  · exact (congrArg wK (keep _ (by omega))).trans ep
  · intro k hk; exact same _ (by omega) (by omega) (by omega)
  · exact (congrArg wK (keep _ (by omega))).trans eq
  · intro k hk; exact same _ (by omega) (by omega) (by omega)
  · intro k hk
    unfold Outside at hk
    exact (same k hk.1 (by omega) (by omega)).trans (h.keep k (by unfold Outside; omega))

theorem walk_static (l : Fin 3) (i : Pivot) :
    WF (walk l i) ∧ NoLoopT (walk l i) ∧ hasOut (walk l i) = false ∧
    sizeIR (walk l i) ≤ 98 ∧ (∀ t, cost (walk l i) t ≤ 18+156*capacity l) ∧
    ∀ k, 52 < k → ¬ Writes (walk l i) k := by
  obtain ⟨hw,hl,ho,hz,hc,hf⟩ := updateCell_static i
  have hb : 2*capacity l < 2^64 := by fin_cases l <;> decide
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp [walk,startWalk,body,bump,WF,Prim.dst,hw,Writes,hf 52 (by decide),cTmp,regs]
  · simp [walk,startWalk,body,bump,NoLoopT,hl]
  · simp [walk,startWalk,body,bump,hasOut,ho]
  · simp [walk,startWalk,body,bump,sizeIR,blkSteps]; omega
  · intro t
    have h := Nat.mul_le_mul_left (2*capacity l) (show cost (updateCell i) t+7+1+3 ≤ 78 by
      have := hc t; omega)
    simp [walk,startWalk,body,bump,cost,blkSteps,toNat_toWord hb]; omega
  · intro k hk
    simp [walk,startWalk,body,bump,Writes,Prim.dst,cTmp,hf k (by omega)]; omega

structure Banks (l : Fin 3) (M : Mem) (r : Solver.Pair K) : Prop where
  left : Padded M (bank false) (capacity l) r.1
  right : Padded M (bank true) (capacity l) r.2

theorem walk_sem (l : Fin 3) (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (u v : Row K) (hu : Padded s.M (bank false) (capacity l) u)
    (hv : Padded s.M (bank true) (capacity l) v) (i : Pivot)
    (fits : let r := next u v (rdK s.M 186) (rdK s.M 192) (rdK s.M 193) i
            Fits (capacity l) r.1 ∧ Fits (capacity l) r.2) :
    let t := semXIR I (walk l i) s
    let r := next u v (rdK s.M 186) (rdK s.M 192) (rdK s.M 193) i
    Inv t.M ∧ Banks l t.M r ∧ ∀ k, Outside (2*capacity l) k → rd t.M k = rd s.M k := by
  let r := next u v (rdK s.M 186) (rdK s.M 192) (rdK s.M 193) i
  obtain ⟨ht,hn,h0⟩ := walk_start l I s hs r
  have hb : 2*capacity l < 2^64 := by fin_cases l <;> decide
  have he := loopK_run I (c := 52) (n := 51) (body i) (Walking l s.M r)
    _ ht (by decide) (by decide) (by decide) hn hb h0 (walk_step l I s.M hz u v hu hv i)
  refine ⟨he.inv,⟨?_,?_⟩,he.keep⟩
  · apply padded_of_prefix he.left fits.1 _ _ hu
    · exact he.unread false _ le_rfl (by omega)
    · rw [Nat.add_assoc]; exact he.unread false _ (by omega) (by omega)
  · apply padded_of_prefix he.right fits.2 _ _ hv
    · exact he.unread true _ le_rfl (by omega)
    · rw [Nat.add_assoc]; exact he.unread true _ (by omega) (by omega)

end Lvm6.Balanced.Decoder

namespace Lvm6.Balanced.Decoder
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters
open Solver (Row)
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000

def weights : Pivot → List Prim
  | .skip => []
  | .leftOnly | .leftMix => [.op .add 188 188 cOne]
  | .rightOnly | .rightMix => [.op .or 50 188 188,.op .add 188 189 cOne,.op .or 189 50 50]

def advance (l : Fin 3) (i : Pivot) : XIR := .blk (weights i ++ [
  .op .add 190 190 cOne,.const 50 (toWord (Samples.width l)),.op .add 191 191 50])

def branch (l : Fin 3) (i : Pivot) := XIR.seq (walk l i) (advance l i)
def transition (l : Fin 3) := iteration l (branch l)

def Cursors (l : Fin 3) (M : Mem) (j k : Nat) : Prop :=
  rd M 190 = toWord (Rows.coords+j) ∧ rd M 191 = toWord (Samples.start l j+k)

def Weights (M : Mem) (r : Solver.Pair K) : Prop :=
  rd M 188 = toWord r.1.w ∧ rd M 189 = toWord r.2.w

theorem advance_static (l : Fin 3) (i : Pivot) :
    WF (advance l i) ∧ NoLoopT (advance l i) ∧ hasOut (advance l i) = false ∧
    sizeIR (advance l i) ≤ 11 ∧ (∀ t, cost (advance l i) t ≤ 11) ∧
    ∀ k, 191 < k → ¬ Writes (advance l i) k := by
  cases i <;> simp [advance,weights,WF,Prim.dst,NoLoopT,hasOut,sizeIR,cost,blkSteps,Writes] <;> omega

theorem advance_sem (l : Fin 3) (i : Pivot) (I : Array Word) (s : St) (hs : Inv s.M)
    (u v : Row K) (x a b : K) (hw : Weights s.M (u,v))
    {j k : Nat} (hc : Cursors l s.M j k) :
    let t := semXIR I (advance l i) s
    Inv t.M ∧ Weights t.M (next u v x a b i) ∧ Cursors l t.M (j+1) k ∧
    ∀ z, 191 < z → rd t.M z = rd s.M z := by
  obtain ⟨hm,hn⟩ := hw
  obtain ⟨hp,hq⟩ := hc
  change rd s.M 188 = toWord u.w at hm
  change rd s.M 189 = toWord v.w at hn
  have hone : rd s.M cOne = toWord 1 := hs.2 0 (by decide)
  have he : Samples.start l j + k + Samples.width l = Samples.start l (j+1)+k := by
    unfold Samples.start; rw [Nat.succ_mul]; omega
  have add (p q : Nat) : XOp.add.eval (toWord p) (toWord q) = toWord (p+q) := add_toWord p q
  refine ⟨inv_sem I (advance_static l i).1 hs,?_,?_,?_⟩
  · rw [Weights,advance,kc_blk_rd (by cases i <;> simp [weights,Prim.dst]) I s hs.1]
    cases i <;> simp [weights,kcEval,kcStep,upd,hm,hn,hone,add,next,Solver.shift,Solver.combine,
      show cOne ≠ 50 by decide]
  · rw [Cursors,advance,kc_blk_rd (by cases i <;> simp [weights,Prim.dst]) I s hs.1]
    cases i <;> simp [weights,kcEval,kcStep,upd,hp,hq,hone,add,he,Nat.add_assoc,
      show cOne ≠ 50 by decide,show cOne ≠ 188 by decide,show cOne ≠ 189 by decide]
  · intro z hz
    by_cases hr : z < regs
    · exact frame I _ s (advance_static l i).1 hs z hr ((advance_static l i).2.2.2.2.2 z hz)
    · exact hframe I (advance l i) s (by cases i <;> simp [advance,weights,Lo,Prim.dst,regs]) z (by omega)

theorem branch_static (l : Fin 3) (i : Pivot) :
    WF (branch l i) ∧ NoLoopT (branch l i) ∧ hasOut (branch l i) = false ∧
    sizeIR (branch l i) ≤ 110 ∧ (∀ t, cost (branch l i) t ≤ 30+156*capacity l) ∧
    ∀ k, 191 < k → ¬ Writes (branch l i) k := by
  obtain ⟨hw,hl,ho,hz,hc,hf⟩ := walk_static l i
  obtain ⟨aw,al,ao,az,ac,af⟩ := advance_static l i
  refine ⟨⟨hw,aw⟩,⟨hl,al⟩,?_,?_,?_,?_⟩
  · simp [branch,hasOut,ho,ao]
  · rw [branch,sizeIR]; omega
  · intro t; have := hc t; have := ac t; rw [branch,cost]; omega
  · intro k hk; exact not_or.mpr ⟨hf k (by omega),af k hk⟩

theorem transition_static (l : Fin 3) :
    WF (transition l) ∧ NoLoopT (transition l) ∧ hasOut (transition l) = false ∧
    sizeIR (transition l) ≤ 718 ∧ (∀ t, cost (transition l) t ≤ 109+244*capacity l) ∧
    ∀ k, 194 < k → ¬ Writes (transition l) k := by
  obtain ⟨hw,hl,ho,hz,hc,hf⟩ := iteration_static l (branch l) (fun i =>
    ⟨(branch_static l i).1,(branch_static l i).2.1,(branch_static l i).2.2.1⟩)
  refine ⟨hw,hl,ho,?_,?_,?_⟩
  · have := (branch_static l .skip).2.2.2.1
    have := (branch_static l .leftOnly).2.2.2.1
    have := (branch_static l .rightOnly).2.2.2.1
    have := (branch_static l .leftMix).2.2.2.1
    have := (branch_static l .rightMix).2.2.2.1
    rw [transition,hz]; omega
  · intro t
    exact (hc t _ (fun i => (branch_static l i).2.2.2.2.1 t)).trans (by omega)
  · intro k hk; exact hf k hk (fun i => (branch_static l i).2.2.2.2.2 k (by omega))

theorem Padded.frame {M N : Mem} {p n : Nat} {a : Row K} (h : Padded M p n a)
    (hp : regs ≤ p) (hf : ∀ i, regs ≤ i → rd N i = rd M i) : Padded N p n a :=
  ⟨h.1.frame hp hf,(congrArg wK (hf _ (by omega))).trans h.2.1,
    (congrArg wK (hf _ (by omega))).trans h.2.2⟩

theorem Banks.frame {l : Fin 3} {M N : Mem} {r : Solver.Pair K} (h : Banks l M r)
    (hf : ∀ i, regs ≤ i → rd N i = rd M i) : Banks l N r := by
  obtain ⟨hl,hm,_⟩ := padded_layout l
  exact ⟨h.left.frame hl hf,h.right.frame (by omega) hf⟩

def Stable (l : Fin 3) (M N : Mem) : Prop :=
  ∀ k, 194 < k → Outside (2*capacity l) k → rd N k = rd M k

theorem branch_sem (l : Fin 3) (i : Pivot) (I : Array Word) (s : St) (hs : Inv s.M)
    (hz : XB.mem6B ≤ s.M.size) (u v : Row K) (h : Banks l s.M (u,v))
    (hw : Weights s.M (u,v)) {j k : Nat} (hc : Cursors l s.M j k)
    (fits : let r := next u v (rdK s.M 186) (rdK s.M 192) (rdK s.M 193) i
            Fits (capacity l) r.1 ∧ Fits (capacity l) r.2) :
    let t := semXIR I (branch l i) s
    let r := next u v (rdK s.M 186) (rdK s.M 192) (rdK s.M 193) i
    Inv t.M ∧ Banks l t.M r ∧ Weights t.M r ∧ Cursors l t.M (j+1) k ∧ Stable l s.M t.M := by
  dsimp only [branch,semXIR_seq]
  let w := semXIR I (walk l i) s
  obtain ⟨hi,ha,hf⟩ := walk_sem l I s hs hz u v h.left h.right i fits
  have keep (z : Nat) (hl : 52 < z) (hh : z < regs) : rd w.M z = rd s.M z := by
    have := (padded_layout l).1
    have := (padded_layout l).2.1
    exact hf z (by unfold Outside; omega)
  have he : Weights w.M (u,v) :=
    ⟨(keep 188 (by decide) (by decide)).trans hw.1,(keep 189 (by decide) (by decide)).trans hw.2⟩
  have hp : Cursors l w.M j k :=
    ⟨(keep 190 (by decide) (by decide)).trans hc.1,(keep 191 (by decide) (by decide)).trans hc.2⟩
  obtain ⟨ht,hg,hd,hk⟩ := advance_sem l i I w hi u v (rdK s.M 186) (rdK s.M 192) (rdK s.M 193) he hp
  exact ⟨ht,ha.frame (fun z hz' => hk z (by unfold regs at hz'; omega)),hg,hd,
    fun z hz' ho => (hk z (by omega)).trans (hf z ho)⟩

theorem transition_sem (l : Fin 3) (I : Array Word) (s : St) (hs : Inv s.M)
    (hz : XB.mem6B ≤ s.M.size) (r : Solver.Pair K) (h : Banks l s.M r)
    (hw : Weights s.M r) (bm : r.1.w < 2^64) (bn : r.2.w < 2^64)
    {j k : Nat} (hj : j < Rows.quota l) (hk : k < Samples.width l) (hc : Cursors l s.M j k)
    (fits : let z := Solver.step r.1 r.2 (rdK s.M (Rows.coords+j)) (Samples.sample l s.M k j)
            Fits (capacity l) z.1 ∧ Fits (capacity l) z.2) :
    let t := semXIR I (transition l) s
    let z := Solver.step r.1 r.2 (rdK s.M (Rows.coords+j)) (Samples.sample l s.M k j)
    Inv t.M ∧ Banks l t.M z ∧ Weights t.M z ∧ Cursors l t.M (j+1) k ∧ Stable l s.M t.M := by
  obtain ⟨i,w,⟨hi,hx,_,_,_,hf⟩,he,ht⟩ := iteration_sem l I s hs (branch l) h.left.1 h.right.1
    hw.1 hw.2 bm bn hj hk hc.1 hc.2
  have size : w.M.size = s.M.size := by
    have := congrArg (fun t : St => t.M.size) ht
    simpa only [size_sem] using this.symm
  have ha : Banks l w.M r := h.frame (fun z hz' =>
    hf z (by unfold regs at hz'; omega) (by unfold regs at hz'; omega)
      (by unfold regs at hz'; omega) (by unfold regs at hz'; omega)
      (by unfold regs at hz'; omega) (by unfold regs at hz'; omega))
  have keep (z : Nat) (hl : 188 ≤ z) (hh : z ≤ 191) : rd w.M z = rd s.M z :=
    hf z (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have wg : Weights w.M r :=
    ⟨(keep 188 (by decide) (by decide)).trans hw.1,(keep 189 (by decide) (by decide)).trans hw.2⟩
  have cp : Cursors l w.M j k :=
    ⟨(keep 190 (by decide) (by decide)).trans hc.1,(keep 191 (by decide) (by decide)).trans hc.2⟩
  have eq := branch_sem l i I w hi (by omega) r.1 r.2 ha wg cp (by
    dsimp only; rw [hx,he]; exact fits)
  dsimp only at eq ⊢
  rw [hx,he] at eq
  rw [transition,ht]
  exact ⟨eq.1,eq.2.1,eq.2.2.1,eq.2.2.2.1,fun z hz' ho => (eq.2.2.2.2 z hz' ho).trans
    (hf z (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))⟩

end Lvm6.Balanced.Decoder

namespace Lvm6.Balanced.Decoder
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters
open Samples (degree sample width)
open Rows (quota)
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000

def beginSamples (l : Fin 3) (k : Nat) : XIR := .blk [
  .const 190 (toWord Rows.coords),.const 191 (toWord (Samples.base+k)),
  .const 195 (toWord (quota l))]
def interpolate (l : Fin 3) (k : Nat) : XIR :=
  .seq (beginSamples l k) (.loopK 196 195 (toWord (quota l)) (transition l))

theorem interpolate_static (l : Fin 3) (k : Nat) :
    WF (interpolate l k) ∧ NoLoopT (interpolate l k) ∧ hasOut (interpolate l k) = false ∧
    sizeIR (interpolate l k) ≤ 735 ∧
    (∀ t, cost (interpolate l k) t ≤ 14+quota l*(112+244*capacity l)) ∧
    ∀ z, 196 < z → ¬ Writes (interpolate l k) z := by
  obtain ⟨hw,hl,ho,hz,hc,hf⟩ := transition_static l
  have hb : quota l < 2^64 := by have := Rows.quota_bound l; omega
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp [interpolate,beginSamples,WF,Prim.dst,hw,hf 196 (by decide),cTmp,regs]
  · simp [interpolate,beginSamples,NoLoopT,hl]
  · simp [interpolate,beginSamples,hasOut,ho]
  · simp [interpolate,beginSamples,sizeIR,blkSteps]; omega
  · intro t
    have := Nat.mul_le_mul_left (quota l)
      (show cost (transition l) t+3 ≤ 112+244*capacity l by have := hc t; omega)
    simp [interpolate,beginSamples,cost,blkSteps,toNat_toWord hb]; omega
  · intro z hz'
    simp [interpolate,beginSamples,Writes,Prim.dst,hf z (by omega),cTmp]; omega

variable {m : Nat}
noncomputable def afterRows (l : Fin 3) (dom : Fin m ↪ K) (q : Fin m → K) (j : Nat) :=
  Solver.run dom q (degree l) ((List.finRange m).take j)

theorem after_succ (l : Fin 3) (dom : Fin m ↪ K) (q : Fin m → K) (j : Nat) (hj : j < m) :
    afterRows l dom q (j+1) =
      Solver.step (afterRows l dom q j).1 (afterRows l dom q j).2 (dom ⟨j,hj⟩) (q ⟨j,hj⟩) := by
  unfold afterRows
  rw [List.take_succ_eq_append_getElem (by simpa using hj),List.getElem_finRange]
  simp [Solver.run,List.foldl_append]

theorem after_bounds (l : Fin 3) (dom : Fin m ↪ K) (q : Fin m → K) (j : Nat) (hj : j ≤ quota l) :
    let r := afterRows l dom q j
    r.1.w < 2^64 ∧ r.2.w < 2^64 ∧ Fits (capacity l) r.1 ∧ Fits (capacity l) r.2 := by
  let xs := (List.finRange m).take j
  have hw := (Solver.run_spec dom q (degree l) xs).1.weight
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := run_fits dom q (degree l) xs
  have hb : xs.length ≤ quota l := (List.length_take_le _ _).trans hj
  have hd : degree l ≤ 65541 := by fin_cases l <;> decide
  have := Rows.quota_bound l
  dsimp only [afterRows,Fits,capacity]
  unfold xs at *
  exact ⟨by omega,by omega,⟨by omega,by omega⟩,by omega,by omega⟩

structure Running (l : Fin 3) (M : Mem) (k : Nat) (dom : Fin m ↪ K) (q : Fin m → K)
    (j : Nat) (s : St) : Prop where
  inv : Inv s.M
  size : s.M.size = M.size
  banks : Banks l s.M (afterRows l dom q j)
  weights : Weights s.M (afterRows l dom q j)
  cursors : Cursors l s.M j k
  keep : ∀ z, 196 < z → Outside (2*capacity l) z → rd s.M z = rd M z

theorem input_bounds (l : Fin 3) {j k : Nat} (hj : j < quota l) (hk : k < width l) :
    196 < Rows.coords+j ∧ Outside (2*capacity l) (Rows.coords+j) ∧
    196 < Samples.start l j+k ∧ Outside (2*capacity l) (Samples.start l j+k) := by
  have he := Samples.start_mono l (Nat.succ_le_of_lt hj)
  rw [Samples.start_step] at he
  have hb := (layout l).2.1
  unfold Samples.stop at hb
  have hl : Samples.base ≤ Samples.start l j := Nat.le_add_right _ _
  have := Rows.quota_bound l
  have ha : Rows.coords + 65554 ≤ Samples.base := by decide
  have hp : 196 < Rows.coords := by decide
  have hq := (padded_layout l).2.1
  unfold Outside; omega

theorem run_sample (l : Fin 3) (I : Array Word) (M : Mem) (hz : XB.mem6B ≤ M.size)
    (dom : Fin m ↪ K) (q : Fin m → K) (hm : m = quota l) {k : Nat} (hk : k < width l)
    (dx : ∀ i, dom i = rdK M (Rows.coords+i.val)) (dy : ∀ i, q i = sample l M k i.val)
    (j : Nat) (s : St) (hj : j < quota l) (h : Running l M k dom q j s) :
    Running l M k dom q (j+1) (decS 196 (semXIR I (transition l) s)) := by
  let r := afterRows l dom q j
  have hj' : j < m := by omega
  obtain ⟨hl,ha,hr,hb⟩ := input_bounds l hj hk
  have x : rdK s.M (Rows.coords+j) = dom ⟨j,hj'⟩ :=
    (congrArg wK (h.keep _ hl ha)).trans (dx ⟨j,hj'⟩).symm
  have y : sample l s.M k j = q ⟨j,hj'⟩ :=
    (congrArg wK (h.keep _ hr hb)).trans (dy ⟨j,hj'⟩).symm
  have eq : Solver.step r.1 r.2 (rdK s.M (Rows.coords+j)) (sample l s.M k j) =
      afterRows l dom q (j+1) := by rw [x,y,after_succ l dom q j hj']
  obtain ⟨bm,bn,_⟩ := after_bounds l dom q j hj.le
  have fits := (after_bounds l dom q (j+1) hj).2.2
  have ht := transition_sem l I s h.inv (h.size.symm ▸ hz) r h.banks h.weights bm bn hj hk
    h.cursors (by dsimp only; rw [eq]; exact fits)
  dsimp only at ht
  rw [eq] at ht
  obtain ⟨hi,hs,hw,hc,hf⟩ := ht
  refine ⟨inv_decS hi (by decide),?_,hs.frame ?_,?_,?_,?_⟩
  · simp only [size_decS,size_sem,h.size]
  · intro z hz'; exact rd_decS (by unfold regs at hz'; omega) _
  · exact ⟨(rd_decS (by decide) _).trans hw.1,(rd_decS (by decide) _).trans hw.2⟩
  · exact ⟨(rd_decS (by decide) _).trans hc.1,(rd_decS (by decide) _).trans hc.2⟩
  · intro z hz' ho
    exact (rd_decS (by omega) _).trans ((hf z (by omega) ho).trans (h.keep z hz' ho))

theorem run_entry (l : Fin 3) (M : Mem) (t : St) (ht : Inv t.M) (hz : t.M.size = M.size)
    (dom : Fin m ↪ K) (q : Fin m → K) (k : Nat)
    (h : Banks l M (Solver.initialPair (degree l)))
    (hw : Weights M (Solver.initialPair (degree l)))
    (he : rd t.M 195 = toWord (quota l) ∧ Cursors l t.M 0 k ∧
      ∀ z, z ≠ 190 → z ≠ 191 → z ≠ 195 → rd t.M z = rd M z) :
    Running l M k dom q 0 ⟨entryK 196 195 (toWord (quota l)) t.M,t.o⟩ := by
  have keep (z : Nat) (hz : 196 < z) :
      rd (entryK 196 195 (toWord (quota l)) t.M) z = rd M z := by
    rw [entryK_frame _ (by omega) (by unfold cTmp; omega)]
    exact he.2.2 z (by omega) (by omega) (by omega)
  refine ⟨inv_entryK ht (by decide),?_,?_,?_,?_,fun z hz _ => keep z hz⟩
  · simp only [size_entryK,hz]
  · have eq : afterRows l dom q 0 = Solver.initialPair (degree l) := by simp [afterRows,Solver.run]
    rw [eq]
    exact h.frame (fun z hz => keep z (by unfold regs at hz; omega))
  · rw [show afterRows l dom q 0 = Solver.initialPair (degree l) by simp [afterRows,Solver.run]]
    dsimp only [Weights]
    rw [entryK_frame _ (by decide) (by decide),entryK_frame _ (by decide) (by decide)]
    exact ⟨(he.2.2 _ (by decide) (by decide) (by decide)).trans hw.1,
      (he.2.2 _ (by decide) (by decide) (by decide)).trans hw.2⟩
  · dsimp only [Cursors]
    rw [entryK_frame _ (by decide) (by decide),entryK_frame _ (by decide) (by decide)]
    exact he.2.1

theorem run_start (l : Fin 3) (I : Array Word) (s : St) (hs : Inv s.M)
    (dom : Fin m ↪ K) (q : Fin m → K) (k : Nat)
    (h : Banks l s.M (Solver.initialPair (degree l)))
    (hw : Weights s.M (Solver.initialPair (degree l))) :
    let t := semXIR I (beginSamples l k) s
    Inv t.M ∧ rd t.M 195 = toWord (quota l) ∧
    Running l s.M k dom q 0 ⟨entryK 196 195 (toWord (quota l)) t.M,t.o⟩ := by
  let t := semXIR I (beginSamples l k) s
  have ht : Inv t.M := inv_sem I (by simp [beginSamples,WF,Prim.dst]) hs
  have he : rd t.M 195 = toWord (quota l) ∧ Cursors l t.M 0 k ∧
      ∀ z, z ≠ 190 → z ≠ 191 → z ≠ 195 → rd t.M z = rd s.M z := by
    unfold Cursors t beginSamples
    rw [kc_blk_rd (by simp [Prim.dst]) I s hs.1]
    simp [kcEval,kcStep,upd,Samples.start]
    intro z h1 h2 h3; simp [h1,h2,h3]
  exact ⟨ht,he.1,run_entry l s.M t ht (size_sem I (beginSamples l k) s) dom q k h hw he⟩

theorem interpolate_sem (l : Fin 3) (I : Array Word) (s : St) (hs : Inv s.M)
    (hz : XB.mem6B ≤ s.M.size) (dom : Fin m ↪ K) (q : Fin m → K) (hm : m = quota l)
    {k : Nat} (hk : k < width l)
    (dx : ∀ i, dom i = rdK s.M (Rows.coords+i.val)) (dy : ∀ i, q i = sample l s.M k i.val)
    (h : Banks l s.M (Solver.initialPair (degree l)))
    (hw : Weights s.M (Solver.initialPair (degree l))) :
    let t := semXIR I (interpolate l k) s
    let r := Solver.run dom q (degree l) (List.finRange m)
    Inv t.M ∧ Banks l t.M r ∧ Weights t.M r ∧
    ∀ z, 196 < z → Outside (2*capacity l) z → rd t.M z = rd s.M z := by
  obtain ⟨ht,hn,h0⟩ := run_start l I s hs dom q k h hw
  have hb : quota l < 2^64 := by have := Rows.quota_bound l; omega
  have he := loopK_run I (c := 196) (n := 195) (transition l) (Running l s.M k dom q)
    _ ht (by decide) (by decide) (by decide) hn hb h0 (run_sample l I s.M hz dom q hm hk dx dy)
  have eq : afterRows l dom q (quota l) = Solver.run dom q (degree l) (List.finRange m) := by
    unfold afterRows; rw [List.take_of_length_le (by rw [List.length_finRange,hm])]
  dsimp only
  rw [← eq]
  exact ⟨he.inv,he.banks,he.weights,he.keep⟩

end Lvm6.Balanced.Decoder

namespace Lvm6.Balanced.Decoder
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters Polynomial
open Rows (quota)
open Samples (degree)
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000

def span (l : Fin 3) := 2*capacity l+2
def unitIndex (l : Fin 3) (side : Bool) := 2*quota l + side.toNat
def seedValue (l : Fin 3) (side : Bool) (j : Nat) : K := if j = unitIndex l side then 1 else 0
def Seeded (l : Fin 3) (M : Mem) (side : Bool) (j : Nat) :=
  ∀ k < j, rdK M (bank side+k) = seedValue l side k

theorem seeded_banks (l : Fin 3) (M : Mem) (a : Seeded l M false (span l))
    (b : Seeded l M true (span l)) : Banks l M (Solver.initialPair (degree l)) := by
  have pad (s : Bool) (h : Seeded l M s (span l)) :
      rdK M (bank s+2*capacity l) = 0 ∧ rdK M (bank s+2*capacity l+1) = 0 := by
    rw [Nat.add_assoc (bank s),h _ (by unfold span; omega),h _ (by unfold span; omega)]
    have e : unitIndex l s < 2*capacity l := by cases s <;> simp [unitIndex,capacity]; omega
    simp [seedValue,show 2*capacity l ≠ unitIndex l s by omega,
      show 2*capacity l+1 ≠ unitIndex l s by omega]
  refine ⟨⟨⟨by simp [Solver.initialPair,Fits,capacity],?_⟩,pad false a⟩,
    ⟨⟨by simp [Solver.initialPair,Fits,capacity],?_⟩,pad true b⟩⟩
  · intro j hj
    unfold capacity at hj
    unfold Lvm6.X.rdE2
    rw [Nat.add_assoc (bank false),a _ (by unfold span capacity; omega),a _ (by unfold span capacity; omega)]
    simp [Solver.initialPair,capacity,seedValue,unitIndex,coeff_one]
    split_ifs <;> first | rfl | omega
  · intro j hj
    unfold capacity at hj
    unfold Lvm6.X.rdE2
    rw [Nat.add_assoc (bank true),b _ (by unfold span capacity; omega),b _ (by unfold span capacity; omega)]
    simp [Solver.initialPair,capacity,seedValue,unitIndex,coeff_one]
    simp [show 2*j ≠ 2*quota l+1 by omega,show quota l-j = 0 ↔ j = quota l by omega]

def startSeed (l : Fin 3) : XIR := .blk [
  .const 47 (toWord (bank false)),.const 48 (toWord (bank true)),
  .const 49 (toWord (bank false+2)),.const 50 (toWord (bank true+2)),
  .const 51 (toWord (span l)),.const 188 (toWord 0),.const 189 (toWord (degree l))]
def flags (l : Fin 3) : XIR := .blk [
  .const 44 (toWord (bank false+unitIndex l false)),.op .eq 44 47 44,
  .const 45 (toWord (bank true+unitIndex l true)),.op .eq 45 48 45]
def seedBody (l : Fin 3) := XIR.seq (flags l) (.seq writeOps bump)
def seedBanks (l : Fin 3) : XIR :=
  .seq (startSeed l) (.loopK 52 51 (toWord (span l)) (seedBody l))

theorem seed_eq (l : Fin 3) (side : Bool) (j : Nat) (hj : j < span l) :
    toWord (bank side+j) = toWord (bank side+unitIndex l side) ↔ j = unitIndex l side := by
  have hb : bank side + span l < 2^64 ∧ unitIndex l side < span l := by
    fin_cases l <;> cases side <;> decide
  refine ⟨fun h => ?_,fun h => by rw [h]⟩
  have he := congrArg BitVec.toNat h
  rw [toNat_toWord (by omega),toNat_toWord (by omega)] at he
  omega

theorem flags_sem (l : Fin 3) (I : Array Word) (s : St) (hs : Inv s.M)
    {j : Nat} (hj : j < span l) (h : Addresses s.M (bank false+j) (bank true+j)) :
    let t := semXIR I (flags l) s
    Inv t.M ∧ rdK t.M 44 = seedValue l false j ∧ rdK t.M 45 = seedValue l true j ∧
    ∀ k, 46 < k → rd t.M k = rd s.M k := by
  refine ⟨inv_sem I (by simp [flags,WF,Prim.dst]) hs,?_⟩
  unfold Lvm.X.rdK
  rw [flags,kc_blk_rd (by simp [Prim.dst]) I s hs.1]
  simp [kcEval,kcStep,upd,h.1,h.2.1,XOp.eval,seed_eq l _ j hj,seedValue,apply_ite wK]
  refine ⟨rfl,rfl,?_⟩
  intro k hk; simp [show k ≠ 44 by omega,show k ≠ 45 by omega]

theorem Seeded.more {l : Fin 3} {side : Bool} {M N : Mem} {j : Nat} (h : Seeded l M side j)
    (he : rdK N (bank side+j) = seedValue l side j)
    (hf : ∀ k < j, rd N (bank side+k) = rd M (bank side+k)) : Seeded l N side (j+1) := by
  intro k hk
  by_cases e : k = j
  · subst k; exact he
  · exact (congrArg wK (hf k (by omega))).trans (h k (by omega))

structure Seeding (l : Fin 3) (M : Mem) (j : Nat) (s : St) : Prop where
  inv : Inv s.M
  size : s.M.size = M.size
  addr : Addresses s.M (bank false+j) (bank true+j)
  left : Seeded l s.M false j
  right : Seeded l s.M true j
  keep : ∀ k, Outside j k → rd s.M k = rd M k

theorem seed_step (l : Fin 3) (I : Array Word) (M : Mem) (hz : XB.mem6B ≤ M.size)
    (j : Nat) (s : St) (hj : j < span l) (h : Seeding l M j s) :
    Seeding l M (j+1) (decS 52 (semXIR I (seedBody l) s)) := by
  obtain ⟨hl,hm,hh⟩ := padded_layout l
  have hb : XB.mem6B < 2^64 := by decide
  have size := h.size
  let a := semXIR I (flags l) s
  let t := semXIR I writeOps a
  obtain ⟨hi,ea,eb,fa⟩ := flags_sem l I s h.inv hj h.addr
  have sa : a.M.size = s.M.size := size_sem ..
  unfold span at hj
  obtain ⟨ht,ep',eq',ft'⟩ := write_sem I a hi ((fa 47 (by decide)).trans h.addr.1)
    ((fa 48 (by decide)).trans h.addr.2.1) (by omega) (by omega) (by omega) (by omega)
  have ep := ep'.trans ea
  have eq := eq'.trans eb
  have ft (k : Nat) (hk : 46 < k) (p : k ≠ bank false+j) (q : k ≠ bank true+j) :
      rd t.M k = rd s.M k := (ft' k hk p q).trans (fa k hk)
  unfold regs at hl
  have addr : Addresses t.M (bank false+j) (bank true+j) := by
    obtain ⟨a,b,c,d⟩ := h.addr
    exact ⟨(ft 47 (by decide) (by omega) (by omega)).trans a,
      (ft 48 (by decide) (by omega) (by omega)).trans b,
      (ft 49 (by decide) (by omega) (by omega)).trans c,
      (ft 50 (by decide) (by omega) (by omega)).trans d⟩
  obtain ⟨hw,ha,fw⟩ := bump_sem I t ht addr
  let w := decS 52 (semXIR I bump t)
  have keep (k : Nat) (hk : 52 < k) : rd w.M k = rd t.M k :=
    (rd_decS (by omega) _).trans (fw k (by omega))
  have same (k : Nat) (hk : 52 < k) (a : k ≠ bank false+j) (b : k ≠ bank true+j) :
      rd w.M k = rd s.M k := (keep k hk).trans (ft k (by omega) a b)
  rw [seedBody,semXIR_seq,semXIR_seq]
  refine ⟨inv_decS hw (by decide),?_,?_,h.left.more ?_ ?_,h.right.more ?_ ?_,?_⟩
  · simp only [size_decS,size_sem,h.size]
  · dsimp only [Addresses]
    rw [rd_decS (by decide),rd_decS (by decide),rd_decS (by decide),rd_decS (by decide),
      ← Nat.add_assoc (bank false) j 1,← Nat.add_assoc (bank true) j 1]
    exact ha
  · exact (congrArg wK (keep _ (by omega))).trans ep
  · intro k hk; exact same _ (by omega) (by omega) (by omega)
  · exact (congrArg wK (keep _ (by omega))).trans eq
  · intro k hk; exact same _ (by omega) (by omega) (by omega)
  · intro k hk
    unfold Outside at hk
    exact (same k hk.1 (by omega) (by omega)).trans (h.keep k (by unfold Outside; omega))

theorem seed_static (l : Fin 3) :
    WF (seedBanks l) ∧ NoLoopT (seedBanks l) ∧ hasOut (seedBanks l) = false ∧
    sizeIR (seedBanks l) = 52 ∧ (∀ t, cost (seedBanks l) t = 22+28*span l) ∧
    ∀ z, 189 < z → ¬ Writes (seedBanks l) z := by
  have hb : span l < 2^64 := by fin_cases l <;> decide
  simp [seedBanks,startSeed,seedBody,flags,bump,writeOps,WF,NoLoopT,hasOut,sizeIR,cost,
    blkSteps,Prim.dst,Writes,cTmp,regs,toNat_toWord hb]
  constructor
  · omega
  · intro z hz; omega

theorem seed_entry (l : Fin 3) (t : St) (ht : Inv t.M)
    (ha : Addresses t.M (bank false) (bank true)) :
    Seeding l t.M 0 ⟨entryK 52 51 (toWord (span l)) t.M,t.o⟩ := by
  refine ⟨inv_entryK ht (by decide),?_,?_,fun _ hj => False.elim (by omega),
    fun _ hj => False.elim (by omega),?_⟩
  · simp only [size_entryK]
  · dsimp only [Addresses]
    rw [entryK_frame _ (by decide) (by decide),entryK_frame _ (by decide) (by decide),
      entryK_frame _ (by decide) (by decide),entryK_frame _ (by decide) (by decide)]
    exact ha
  · intro k hk
    have := hk.1
    exact entryK_frame _ (by omega) (by unfold cTmp; omega)

theorem seed_sem (l : Fin 3) (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size) :
    let v := semXIR I (seedBanks l) s
    Inv v.M ∧ Banks l v.M (Solver.initialPair (degree l)) ∧
    Weights v.M (Solver.initialPair (degree l)) ∧
    ∀ z, 189 < z → Outside (span l) z → rd v.M z = rd s.M z := by
  let t := semXIR I (startSeed l) s
  have ht : Inv t.M := inv_sem I (by simp [startSeed,WF,Prim.dst]) hs
  have he : Addresses t.M (bank false) (bank true) ∧ rd t.M 51 = toWord (span l) ∧
      Weights t.M (Solver.initialPair (degree l)) ∧ ∀ z, 189 < z → rd t.M z = rd s.M z := by
    unfold Weights Addresses t startSeed
    rw [kc_blk_rd (by simp [Prim.dst]) I s hs.1]
    simp [kcEval,kcStep,upd,Solver.initialPair]
    intro z hk
    simp [show z ≠ 47 by omega,show z ≠ 48 by omega,show z ≠ 49 by omega,
      show z ≠ 50 by omega,show z ≠ 51 by omega,show z ≠ 188 by omega,show z ≠ 189 by omega]
  have hb : span l < 2^64 := by fin_cases l <;> decide
  have size : XB.mem6B ≤ t.M.size := by unfold t; rw [size_sem]; exact hz
  have h := loopK_run I (c := 52) (n := 51) (seedBody l) (Seeding l t.M)
    t ht (by decide) (by decide) (by decide) he.2.1 hb (seed_entry l t ht he.1) (seed_step l I t.M size)
  refine ⟨h.inv,seeded_banks l _ h.left h.right,?_,fun z hz' ho => (h.keep z ho).trans (he.2.2.2 z hz')⟩
  exact ⟨(h.keep 188 (by exact ⟨by decide,.inl (by decide),.inl (by decide)⟩)).trans he.2.2.1.1,
    (h.keep 189 (by exact ⟨by decide,.inl (by decide),.inl (by decide)⟩)).trans he.2.2.1.2⟩

def solveRows (l : Fin 3) (k : Nat) : XIR := .seq (seedBanks l) (interpolate l k)

theorem solve_static (l : Fin 3) (k : Nat) :
    WF (solveRows l k) ∧ NoLoopT (solveRows l k) ∧ hasOut (solveRows l k) = false ∧
    sizeIR (solveRows l k) ≤ 788 ∧
    (∀ t, cost (solveRows l k) t ≤ 37+28*span l+quota l*(112+244*capacity l)) ∧
    ∀ z, 196 < z → ¬ Writes (solveRows l k) z := by
  obtain ⟨hw,hl,ho,hz,hc,hf⟩ := seed_static l
  obtain ⟨aw,al,ao,az,ac,af⟩ := interpolate_static l k
  refine ⟨⟨hw,aw⟩,⟨hl,al⟩,?_,?_,?_,?_⟩
  · simp [solveRows,hasOut,ho,ao]
  · rw [solveRows,sizeIR]; omega
  · intro t; have := ac t; rw [solveRows,cost,hc]; omega
  · intro z hz'; exact not_or.mpr ⟨hf z (by omega),af z hz'⟩

theorem solve_sem {l : Fin 3} (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)

    {m : Nat} (dom : Fin m ↪ K) (hm : m = quota l)
    (hx : ∀ i : Fin m, dom i = rdK s.M (Rows.coords + i.val))
    (k : Nat) (hk : k < Samples.width l) :
    let t := semXIR I (solveRows l k) s
    let r := Solver.run dom (fun i => Samples.sample l s.M k i.val)
      (degree l) (List.finRange m)
    Inv t.M ∧ Banks l t.M r ∧ Weights t.M r ∧
    ∀ z, 196 < z → Outside (span l) z → rd t.M z = rd s.M z := by
  let u := semXIR I (seedBanks l) s
  obtain ⟨hu,ha,hw,hf⟩ := seed_sem l I s hs hz
  have size : XB.mem6B ≤ u.M.size := by unfold u; rw [size_sem]; exact hz
  have eq (z : Nat) (hl : 196 < z) (ho : z < bank false) :
      rdK s.M z = rdK u.M z := by
    have := (padded_layout l).2.1
    exact congrArg wK (hf z (by omega) (by unfold Outside; omega)).symm
  have bound (i : Fin m) :
      Rows.coords+i.val < bank false ∧ Samples.start l i.val+k < bank false := by
    have hj := i.isLt.trans_eq hm
    have ht := Samples.start_mono l (Nat.succ_le_of_lt hj)
    rw [Samples.start_step] at ht
    have hb := (layout l).2.1
    unfold Samples.stop at hb
    have := Rows.quota_bound l
    have hp : Rows.coords+65554 < bank false := by decide
    omega
  obtain ⟨ht,hb,hg,he⟩ := interpolate_sem l I u hu size dom
    (fun i => Samples.sample l s.M k i.val) hm hk
    (fun i => by
      obtain ⟨hl,_,_⟩ := input_bounds l (i.isLt.trans_eq hm) hk
      exact (hx i).trans (eq _ hl (bound i).1))
    (fun i => by
      obtain ⟨_,_,hl,_⟩ := input_bounds l (i.isLt.trans_eq hm) hk
      exact eq _ hl (bound i).2) ha hw
  refine ⟨ht,hb,hg,fun z hl ho => ?_⟩
  have ho' : Outside (2*capacity l) z := by unfold Outside span at ho; unfold Outside; omega
  exact (he z hl ho').trans (hf z (by omega) ho)

def levelSteps (l : Fin 3) := 37+28*span l+quota l*(112+244*capacity l)
def solveCost (l : Fin 3) (t : Nat) :=
  ∑ k ∈ Finset.range (Samples.width l), cost (solveRows l k) t

theorem solve_budget (t : Nat) :
    solveCost 0 t + solveCost 1 t + solveCost 2 t ≤ 8424689845984 := by
  have h (l : Fin 3) : solveCost l t ≤ Samples.width l * levelSteps l := by
    unfold solveCost
    calc
      _ ≤ ∑ _k ∈ Finset.range (Samples.width l), levelSteps l :=
        Finset.sum_le_sum (fun k _ => (solve_static l k).2.2.2.2.1 t)
      _ = _ := by simp
  exact (Nat.add_le_add (Nat.add_le_add (h 0) (h 1)) (h 2)).trans (by decide)

end Lvm6.Balanced.Decoder

end ScopePackedSolver

section ScopePackedRowCheck

namespace Lvm6.Balanced.RowFold
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000

/-- Four words per round, real part first. This region is above
the selection arrays and below the log index. -/
def challenge (l : Fin 3) (j : Nat) : Nat := 2^33 + 2^20 + 64 + 24*l.val + 4*j
def factor (M : Mem) (p : Nat) : E2 :=
  rdE2 M p + rdE2 M (p+2) * algebraMap K E2 (rdK M 186)

/-- Inputs occupy d through d+3. Scratch is disjoint from the row
and the scan cursor. Read the coordinate from register 186. -/
def combine (p d : Nat) : List SOp :=
  [.cst 80 (toWord p), .ld 81 80, .cst 80 (toWord (p+1)), .ld 82 80,
   .cst 80 (toWord (p+2)), .ld 83 80, .cst 80 (toWord (p+3)), .ld 84 80,
   .cst 85 (toWord 2), .mul 86 83 186, .op .xor 86 86 81,
   .mul 87 84 186, .op .xor 87 87 82,
   .mul 88 86 d, .mul 89 87 (d+1), .mul 90 86 (d+1), .mul 91 87 d, .mul 92 85 89,
   .op .xor 93 88 89, .op .xor 93 93 (d+2), .op .xor 94 90 91,
   .op .xor 94 94 92, .op .xor 94 94 (d+3)]

def copy (d : Nat) : XIR := .blk [.op .or d 93 93,.op .or (d+1) 94 94]
def pair (p d : Nat) : XIR := .seq (sIR (combine p d)) (copy d)

def Keep (d i : Nat) : Prop := 9 ≤ i ∧ (i < d ∨ (32 ≤ i ∧ i < 80) ∨ 95 ≤ i)
def Good (d : Nat) (a : XIR) : Prop :=
  WF a ∧ NoLoopT a ∧ hasOut a = false ∧ ∀ i, Keep d i → ¬ Writes a i

theorem combine_ok (p d : Nat) (hd : 16 ≤ d) (hb : d+3 < 32) :
    ∀ o ∈ combine p d, o.Ok := by
  simp [combine,SOp.Ok,Trk,regs]
  omega

theorem pair_good (p d : Nat) (hd : 16 ≤ d) (hb : d+3 < 32) : Good d (pair p d) := by
  refine ⟨⟨wf_sIR _ (combine_ok p d hd hb),?_⟩,⟨noLoopT_sIR _,?_⟩,?_,?_⟩
  · simp [copy,WF,Prim.dst]; omega
  · simp [copy,NoLoopT]
  · simp [pair,copy,hasOut,hasOut_sIR]
  · intro i hi
    unfold Keep at hi
    rw [pair,Writes,writes_sIR_iff]
    simp [copy,Writes,Prim.dst,combine,SOp.Wr,SOp.dst,SOp.isMul]
    omega

theorem pair_cost (p d t : Nat) : sizeIR (pair p d) = 135 ∧ cost (pair p d) t = 135 := by
  simp [pair,copy,sizeIR,cost,sizeIR_sIR,cost_sIR,combine,sCost,sSize,blkSteps]

theorem combine_loads (p d : Nat) (H f : Nat → Word) (hp : regs ≤ p) (hu : p+3 < 2^64) :
    sLd H (combine p d) f := by
  simp [combine,sLd,SOp.LdOk,SOp.step,toNat_toWord (by omega : p < 2^64),
    toNat_toWord (by omega : p+1 < 2^64),toNat_toWord (by omega : p+2 < 2^64),toNat_toWord hu]
  omega

theorem combine_value (M : Mem) (p d : Nat) (hb : d+3 < 32) (hu : p+3 < 2^64) :
    let out := sRun (rd M) (combine p d) (rd M)
    (⟨wK (out 93),wK (out 94)⟩ : E2) = rdE2 M (d+2) + factor M p * rdE2 M d := by
  obtain ⟨h1,h2⟩ := foldArith (rd M d) (rd M (d+1)) (rd M (d+2)) (rd M (d+3))
    (rd M p) (rd M (p+1)) (rd M (p+2)) (rd M (p+3)) (rd M 186) (toWord 2) rfl
  dsimp only
  simp only [combine,sRun,SOp.step,Function.update_apply,↓reduceIte,
    Nat.reduceEqDiff,eval_xor,toNat_toWord (by omega : p < 2^64),toNat_toWord (by omega : p+1 < 2^64),
    toNat_toWord (by omega : p+2 < 2^64),toNat_toWord hu]
  simp (disch := omega) only [ite_eq_right]
  rw [h1,h2]
  rfl

theorem pair_sem (p d : Nat) (hd : 16 ≤ d) (hb : d+3 < 32) (hp : regs ≤ p) (hu : p+3 < 2^64)
    (I : Array Word) (s : St) (hs : Inv s.M) :
    let v := semXIR I (pair p d) s
    rdE2 v.M d = rdE2 s.M (d+2) + factor s.M p * rdE2 s.M d ∧
    ∀ i, regs ≤ i → rd v.M i = rd s.M i := by
  let u := semXIR I (sIR (combine p d)) s
  obtain ⟨hr,hf,hi,_⟩ := sIR_sem I (rd s.M) _ s (rd s.M) hs (combine_ok p d hd hb)
    (fun _ _ => rfl) (fun _ _ => rfl) (combine_loads p d _ _ hp hu)
  have hc : rd (semXIR I (copy d) u).M = kcEval [.op .or d 93 93,.op .or (d+1) 94 94] (rd u.M) :=
    kc_blk_rd (by simp [Prim.dst]; omega) I u hi.1
  dsimp only [pair,semXIR_seq]
  constructor
  · unfold Lvm6.X.rdE2 Lvm.X.rdK
    rw [hc]
    have h93 := hr 93 (by simp [Trk,regs])
    have h94 := hr 94 (by simp [Trk,regs])
    change rd u.M 93 = _ at h93
    change rd u.M 94 = _ at h94
    simp [kcEval,kcStep,upd,XOp.eval,show 94 ≠ d by omega,h93,h94]
    exact combine_value s.M p d hb hu
  · intro i h
    exact (hframe I (copy d) u (by simp [copy,Lo,Prim.dst,regs]; omega) i h).trans (hf i h)
end Lvm6.Balanced.RowFold

namespace Lvm6.Balanced.RowFold
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000


def source (_l : Fin 3) (j b : Nat) : Option Nat :=
  if j < 16 then some (2*j+b) else none
def fetch (d : Nat) : Option Nat → Prim
  | none => .const d 0
  | some i => .op .or d (150+i) (150+i)
def access (f : Nat → Word) : Option Nat → Word
  | none => 0
  | some i => f i
def leaf (l : Fin 3) (j d : Nat) : XIR :=
  .blk [fetch d (source l j 0),fetch (d+1) (source l j 1)]
def lane (l : Fin 3) (f : Nat → Word) (j : Nat) : E2 :=
  ⟨wK (access f (source l j 0)),wK (access f (source l j 1))⟩

theorem fetch_dst (d : Nat) (i : Option Nat) : (fetch d i).dst = d := by cases i <;> rfl
theorem leaf_good (l : Fin 3) (j d : Nat) (hd : 16 ≤ d) (hb : d+1 < 32) :
    Good d (leaf l j d) := by
  refine ⟨?_,by simp [leaf,NoLoopT],by simp [leaf,hasOut],?_⟩
  · simp [leaf,WF,fetch_dst]; omega
  · intro i hi; unfold Keep at hi; simp [leaf,Writes,fetch_dst]; omega

theorem source_bound (l : Fin 3) (j b i : Nat) (hb : b ≤ 1) (h : source l j b = some i) :
    i < 32 := by
  unfold source at h
  split_ifs at * <;> simp_all <;> omega

def Input (l : Fin 3) (f : Nat → Word) (c : Nat → E2) (M : Mem) : Prop :=
  (∀ i < 32, rd M (150+i) = f i) ∧
  ∀ k < rounds l, factor M (challenge l k) = c k

theorem leaf_sem (l : Fin 3) (j d : Nat) (hd : 16 ≤ d) (hb : d+1 < 32)
    (I : Array Word) (s : St) (hs : Inv s.M) (f : Nat → Word)
    (hf : ∀ i < 32, rd s.M (150+i) = f i) :
    rdE2 (semXIR I (leaf l j d) s).M d = lane l f j ∧
    ∀ i, regs ≤ i → rd (semXIR I (leaf l j d) s).M i = rd s.M i := by
  constructor
  · have h0 := source_bound l j 0
    have h1 := source_bound l j 1
    unfold Lvm6.X.rdE2 Lvm.X.rdK
    rw [leaf,kc_blk_rd (by simp [fetch_dst]; omega) I s hs.1,lane]
    cases h : source l j 0 <;> cases g : source l j 1
    all_goals simp [fetch,access,kcEval,kcStep,upd,XOp.eval,show ∀ i, 150+i ≠ d by intro i; omega]
    all_goals first
      | rw [hf _ (h0 _ (by decide) h),hf _ (h1 _ (by decide) g)]
      | rw [hf _ (h0 _ (by decide) h)]
      | rw [hf _ (h1 _ (by decide) g)]
    simp
  · exact hframe I _ s (by simp [leaf,Lo,fetch_dst,regs]; omega)

def tree (l : Fin 3) : Nat → Nat → Nat → XIR
  | 0,j,d => leaf l j d
  | k+1,j,d => .seq (tree l k (2*j) d)
      (.seq (tree l k (2*j+1) (d+2)) (pair (challenge l k) d))

def value (f c : Nat → E2) : Nat → Nat → E2
  | 0,j => f j
  | k+1,j => value f c k (2*j+1) + c k * value f c k (2*j)

theorem tree_good (l : Fin 3) (k j d : Nat) (hd : 16 ≤ d) (hb : d+2*k+1 < 32) :
    Good d (tree l k j d) := by
  induction k generalizing j d with
  | zero => exact leaf_good l j d hd (by omega)
  | succ k ih =>
    obtain ⟨aw,an,ao,ak⟩ := ih (2*j) d hd (by omega)
    obtain ⟨bw,bn,bo,bk⟩ := ih (2*j+1) (d+2) (by omega) (by omega)
    obtain ⟨cw,cn,co,ck⟩ := pair_good (challenge l k) d hd (by omega)
    refine ⟨⟨aw,bw,cw⟩,⟨an,bn,cn⟩,by simp [tree,hasOut,ao,bo,co],fun i hi => ?_⟩
    rw [tree,Writes,Writes]
    exact not_or.mpr ⟨ak i hi,not_or.mpr ⟨bk i (by unfold Keep at *; omega),ck i hi⟩⟩

theorem tree_cost (l : Fin 3) (k j d t : Nat) :
    sizeIR (tree l k j d) + 137 = 140*2^k ∧ cost (tree l k j d) t + 137 = 140*2^k := by
  induction k generalizing j d with
  | zero => simp [tree,leaf,sizeIR,cost,blkSteps]
  | succ k ih =>
    obtain ⟨a,b⟩ := ih (2*j) d
    obtain ⟨e,g⟩ := ih (2*j+1) (d+2)
    obtain ⟨u,v⟩ := pair_cost (challenge l k) d t
    simp only [tree,sizeIR,cost,pow_succ]; omega

theorem challenge_bounds (l : Fin 3) {k : Nat} (hk : k < rounds l) :
    regs ≤ challenge l k ∧ challenge l k + 3 < 2^64 ∧
    Rows.positions+65554 ≤ challenge l k ∧ challenge l k+3 < XB.mem6B := by
  have := l.isLt
  unfold challenge regs Rows.positions Rows.coords Rows.countAddr XB.mem6B
  unfold rounds at hk; omega

theorem input_keep {l : Fin 3} {f : Nat → Word} {c : Nat → E2} {d : Nat} {a : XIR}
    (I : Array Word) (s : St) (hs : Inv s.M) (h : Input l f c s.M) (hg : Good d a)
    (hf : ∀ i, regs ≤ i → rd (semXIR I a s).M i = rd s.M i) :
    Input l f c (semXIR I a s).M := by
  have keep (i : Nat) (hi : 95 ≤ i) (hr : i < regs) :=
    frame I a s hg.1 hs i hr (hg.2.2.2 i (by unfold Keep; omega))
  constructor
  · intro i hi
    exact (keep _ (by omega) (by unfold regs; omega)).trans (h.1 i hi)
  · intro k hk
    have ha := (challenge_bounds l hk).1
    rw [← h.2 k hk]
    unfold factor Lvm6.X.rdE2 Lvm.X.rdK
    rw [hf _ ha,hf _ (by omega),hf _ (by omega),hf _ (by omega),keep 186 (by decide) (by decide)]

theorem tree_sem (l : Fin 3) (f : Nat → Word) (c : Nat → E2) (I : Array Word)
    (k j d : Nat) (hd : 16 ≤ d) (hb : d+2*k+1 < 32) (hk : k ≤ rounds l)
    (s : St) (hs : Inv s.M) (h : Input l f c s.M) :
    let v := semXIR I (tree l k j d) s
    rdE2 v.M d = value (lane l f) c k j ∧ ∀ i, regs ≤ i → rd v.M i = rd s.M i := by
  induction k generalizing j d s with
  | zero => exact leaf_sem l j d hd (by omega) I s hs f h.1
  | succ k ih =>
    let u := semXIR I (tree l k (2*j) d) s
    let v := semXIR I (tree l k (2*j+1) (d+2)) u
    have ha := tree_good l k (2*j) d hd (by omega)
    have hb' := tree_good l k (2*j+1) (d+2) (by omega) (by omega)
    have hu : Inv u.M := inv_sem I ha.1 hs
    have hv : Inv v.M := inv_sem I hb'.1 hu
    obtain ⟨he,hf⟩ := ih (2*j) d hd (by omega) (by omega) s hs h
    have hi : Input l f c u.M := input_keep I s hs h ha hf
    obtain ⟨ho,hg⟩ := ih (2*j+1) (d+2) (by omega) (by omega) (by omega) u hu hi
    have hj : Input l f c v.M := input_keep I u hu hi hb' hg
    have hk' : k < rounds l := hk
    obtain ⟨hp,hp',_⟩ := challenge_bounds l hk'
    obtain ⟨hr,ht⟩ := pair_sem _ d hd (by omega) hp hp' I v hv
    have keep (i : Nat) (hi' : d ≤ i) (hl : i ≤ d+1) : rd v.M i = rd u.M i :=
      frame I _ u hb'.1 hu i (by unfold regs; omega) (hb'.2.2.2 i (by unfold Keep; omega))
    have low : rdE2 v.M d = rdE2 u.M d :=
      rdE2_of_frame (keep d le_rfl (by omega)) (keep (d+1) (by omega) le_rfl)
    change rdE2 u.M d = _ at he
    change rdE2 v.M (d+2) = _ at ho
    refine ⟨hr.trans ?_,fun i hi' => (ht i hi').trans ((hg i hi').trans (hf i hi'))⟩
    rw [ho,hj.2 k hk',low,he,value]
end Lvm6.Balanced.RowFold
namespace Lvm6.Balanced.RowFold
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

/-- Evaluate the bottom layer first, as in the wire verifier. -/
theorem value_shift (f c : Nat → E2) (k j : Nat) :
    value f c (k+1) j = value (fun i => f (2*i+1) + c 0 * f (2*i)) (fun t => c (t+1)) k j := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    rw [value,ih,ih]; rfl
def program (l : Fin 3) : XIR := tree l (rounds l) 0 16
theorem program_good (l : Fin 3) : Good 16 (program l) :=
  tree_good _ _ _ _ (by decide) (by fin_cases l <;> decide)
theorem terms_bound (l : Fin 3) : terms l ≤ 65542 ∧
    terms l + 2*rounds l = Rows.quota l := by fin_cases l <;> decide
def evaluate (l : Fin 3) : XIR := evaluateAt coeffBase (terms l)

theorem eval_static (l : Fin 3) : Rows.SafeTest (evaluate l) ∧ sizeIR (evaluate l) = 60 ∧
    (∀ t, cost (evaluate l) t = 16 + 44*terms l) ∧
    ∀ i, 9 ≤ i → (i < 32 ∨ 38 < i) → ¬ Writes (evaluate l) i :=
  at_static _ _ (by have := (terms_bound l).1; omega)
def Table (l : Fin 3) (P : Polynomial E2) (M : Mem) : Prop :=
  P.natDegree < terms l ∧ ∀ j < terms l, rdE2 M (coeffBase+2*j) = P.coeff (terms l-1-j)

theorem table_eval (l : Fin 3) (P : Polynomial E2) (M : Mem) (h : Table l P M) (z : E2) :
    horner (fun j => rdE2 M (coeffBase+2*j)) z (terms l) = P.eval z := by
  rw [horner_sum,Polynomial.eval_eq_sum_range' h.1]
  apply Finset.sum_congr rfl
  intro i hi
  have := Finset.mem_range.mp hi
  rw [h.2 _ (by omega),show terms l-1-(terms l-1-i) = i by omega]

theorem eval_sem (l : Fin 3) (I : Array Word) (s : St) (hs : Inv s.M)
    (P : Polynomial E2) (h : Table l P s.M) :
    let v := semXIR I (evaluate l) s
    Inv v.M ∧ rdE2 v.M 32 = P.eval (algebraMap K E2 (rdK s.M 186)) ∧
    ∀ i, regs ≤ i → rd v.M i = rd s.M i := by
  have hb := (terms_bound l).1
  obtain ⟨hv,_,_,he,hf⟩ := at_sem coeffBase (terms l) (by decide)
    (by unfold coeffBase; omega) I s hs
  exact ⟨hv,he.trans (table_eval l P _ h _),hf⟩
end Lvm6.Balanced.RowFold

namespace Lvm6.Balanced.RowFold
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

def compareBoth : XIR := .blk [
    .op .eq 208 16 32,.op .eq 207 17 33,.op .and 208 208 207]
def checkRow (l : Fin 3) : XIR := .seq (program l) (.seq (evaluate l) compareBoth)

theorem check_static (l : Fin 3) : Rows.SafeTest (checkRow l) ∧
    ∀ i, 95 ≤ i → i ≠ 207 → i ≠ 208 → ¬ Writes (checkRow l) i := by
  obtain ⟨hw,hn,ho,hk⟩ := program_good l
  obtain ⟨⟨aw,an,ao,_,_⟩,_,_,af⟩ := eval_static l
  have keep (i : Nat) (hi : 95 ≤ i) (h7 : i ≠ 207) (h8 : i ≠ 208) : ¬ Writes (checkRow l) i := by
    have ha := hk i (by unfold Keep; omega)
    have hb := af i (by omega) (by omega)
    simp [checkRow,compareBoth,Writes,Prim.dst,ha,hb,Ne.symm h7,Ne.symm h8]
  exact ⟨⟨⟨hw,aw,by simp [compareBoth,WF,Prim.dst]⟩,⟨hn,an,by simp [compareBoth,NoLoopT]⟩,
      by simp [checkRow,compareBoth,hasOut,ho,ao],keep _ (by decide) (by decide) (by decide),
      keep _ (by decide) (by decide) (by decide)⟩,keep⟩

theorem compare_sem (I : Array Word) (s : St) (hs : Inv s.M) :
    rd (semXIR I compareBoth s).M 208 ≠ 0 ↔ rdE2 s.M 16 = rdE2 s.M 32 := by
  have he : rdE2 s.M 16 = rdE2 s.M 32 ↔ rd s.M 16 = rd s.M 32 ∧ rd s.M 17 = rd s.M 33 := by
    unfold Lvm6.X.rdE2 Lvm.X.rdK
    simp only [QuadraticAlgebra.mk.injEq,wK_inj]
  rw [he,compareBoth,kc_blk_rd (by simp [Prim.dst]) I s hs.1]
  simp [kcEval,kcStep,upd,XOp.eval]
  split_ifs <;> simp_all

end Lvm6.Balanced.RowFold

end ScopePackedRowCheck
