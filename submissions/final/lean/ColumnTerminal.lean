import ColumnPacking
import PackedBundle0349
import PackedBundle0353

/-! ## Fold -/

section
namespace Packed674.Columns14
open LeanVM.Parameters Lvm Lvm6 Lvm6.Balanced Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Machine Basis BEEP
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

/-- A low block with a separate four-coefficient overflow. -/
def splitInput (n : Nat) (lo hi : Nat → E2) (i : Nat) :=
  if i < n then lo i else hi (i-n)

theorem represent {n : Nat} (hn : n ≤ 2^64) (P : E2[X]) (hp : P.natDegree < n) :
    ∃ a : Nat → E2, P = message n a := by
  obtain ⟨c,hc⟩ := Lvm.Nb.novel_expand (Lvm6.Subfield32.point_injOn_N (le_refl 64))
    n hn P (degree_le_natDegree.trans_lt (by exact_mod_cast hp))
  let a := fun i => if h : i < n then c ⟨i,h⟩ else 0
  refine ⟨a,?_⟩
  rw [hc,message,← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  simp only [a,dite_eq_left i.isLt,Lvm.Nb.novM,Lvm6.Subfield32.X.novelX_ptK (i.isLt.trans_le hn)]

def lanes (n : Nat) (v : Nat → E2) : Tup E2 4 :=
  fun u => message n (fun j => v (16*j + bitsToNat u))

theorem lanes_degree {n : Nat} (hn : 0 < n) (hb : n ≤ 2^64) (v : Nat → E2) :
    DegLE (n-1) (lanes n v) := by
  intro u
  exact Nat.le_sub_one_of_lt (message_lt hn hb _)

def entries (z : Rectangle) (i : Nat) : E2 :=
  if h : i < 524288 then extend z ⟨i,h⟩ else 0

def initial (z : Rectangle) := lanes 24832 (entries z)

theorem omitted (z : Rectangle) (u : Fin 4 → Bool) (h : 14 ≤ bitsToNat u) :
    initial z u = 0 := by
  have hu : bitsToNat u < 16 := by rw [← bitsEquiv_val]; exact (bitsEquiv 4 u).isLt
  unfold initial lanes message
  apply sum_eq_zero
  intro j hj
  have hj := mem_range.mp hj
  have hz : entries z (16*j + bitsToNat u) = 0 := by
    unfold entries extend
    split
    · dsimp only; split <;> first | rfl | omega
    · rfl
  simp only [hz,map_zero,zero_mul]

/-- Every actual row fold agrees at every field point, including OOD probes. -/
def Fold (P : Tup E2 4) (rs : List (Rnd E2)) (n : Nat) (lo hi : Nat → E2) :=
  ∀ x, (message (n+4) (splitInput n lo hi)).eval x =
    foldRowE (m := 0) x 4 rs (fun u => (P u).eval x) lane0

theorem fold_exists {n : Nat} (hn : 0 < n) (hb : n+4 ≤ 2^64)
    (v : Nat → E2) (rs : List (Rnd E2)) :
    ∃ lo hi, Fold (lanes n v) rs n lo hi ∧
      (message (n+4) (splitInput n lo hi)).natDegree ≤ n+3 := by
  obtain ⟨P,hp,he⟩ := folded_polynomial 4 rs (lanes n v) (n-1) (lanes_degree hn (by omega) v)
  obtain ⟨a,ha⟩ := represent hb P (by omega)
  have heq : splitInput n a (fun i => a (n+i)) = a := by
    funext i
    unfold splitInput
    split
    · rfl
    · exact congrArg a (Nat.add_sub_of_le (by omega))
  refine ⟨a,fun i => a (n+i),?_⟩
  unfold Fold
  rw [heq,← ha]
  exact ⟨he,by omega⟩

end
end Packed674.Columns14

end

/-! ## Switch -/

section
namespace Packed674.Columns14
open LeanVM.Parameters Lvm Lvm6 Lvm6.Balanced Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Machine Basis BEEP
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

/-- Keep the existing inverse transform sizes. Only the low prefix participates
in each switch. This equality is for the submission's actual linear recoder. -/
theorem lane_read {n b : Nat} (hb : b ≤ 16) (hn : n ≤ 2^b)
    (v : Nat → E2) (r j : Nat) (hr : r < 16) (hj : j < 2^b) :
    laneCoefficient 4 b r j (lanes n v) = if j < n then v (16*j+r) else 0 := by
  let a := fun i => v (16*i+r)
  change Lvm.Nb.coeffsAt _ _ _ _ (fun i => (message n
    (fun t => v (16*t + bitsToNat (laneBits 4 r)))).eval _) j = _
  rw [lane_number 4 r hr]
  exact inverse_message_tail b hb (pad n a) (message n a)
    (by rw [message_pad hn]; simp) j hj

theorem recode {n b : Nat} (hb : b ≤ 16) (hn : n ≤ 2^b) (v : Nat → E2) :
    lowRecode 4 b (16*n) (lanes n v) = message (16*n) v := by
  simp only [lowRecode,LinearMap.coe_mk,AddHom.coe_mk,message]
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.mp hi
  rw [lane_read hb hn v _ _ (by omega) (by omega),ite_eq_left (by omega),
    Nat.div_add_mod]

theorem stack_read (z : Rectangle) : stackPacked (initial z) = extend z := by
  funext i
  have bound : i.val < 524288 := i.isLt
  rw [stackPacked,interleaved_eq]
  change laneCoefficient 4 15 _ _ (lanes 24832 (entries z)) = _
  rw [lane_read (by decide) (by decide) _ _ _ (by omega)
    (by change i.val / 16 < 32768; omega),Nat.div_add_mod]
  split
  · simp [entries,bound]
  · unfold extend
    split <;> first | rfl | omega

/-- Reconstruct the shortened rectangle using the production inverse transform. -/
def extract (T : Tup E2 4) : Rectangle :=
  fun l r => laneCoefficient 4 15 l.val r.val T

theorem extract_initial (z : Rectangle) : extract (initial z) = z := by
  funext l r
  have hl := l.isLt
  have hr := r.isLt
  rw [extract,initial,lane_read (by decide) (by decide) _ _ _ (by omega)
    (by change r.val < 32768; omega),ite_eq_left hr]
  unfold entries extend
  split
  · dsimp only
    split
    · congr 1 <;> apply Fin.ext <;> dsimp <;> omega
    · omega
  · omega

/-- An arbitrary decoded tuple is projected to the supported witness. -/
theorem extracted_claim (c : V.FClaim) (T : Tup E2 4) :
    (physical c).dec.Holds 21 (expand (extend (extract T))) ↔
      c.dec.Holds 21 (recover (extend (extract T))) :=
  recovered_holds c _

theorem schedule (z : Rectangle) (a b c : List (Rnd E2)) :
    ∃ x y t hx hy ht,
      Fold (initial z) a 24832 x hx ∧
      lowRecode 4 11 24832 (lanes 1552 x) = message 24832 x ∧
      Fold (lanes 1552 x) b 1552 y hy ∧
      lowRecode 4 7 1552 (lanes 97 y) = message 1552 y ∧
      Fold (lanes 97 y) c 97 t ht ∧
      (message 24836 (splitInput 24832 x hx)).natDegree ≤ 24835 ∧
      (message 1556 (splitInput 1552 y hy)).natDegree ≤ 1555 ∧
      (message 101 (splitInput 97 t ht)).natDegree ≤ 100 := by
  obtain ⟨x,hx,fx,dx⟩ := fold_exists (n := 24832) (by decide) (by decide) (entries z) a
  obtain ⟨y,hy,fy,dy⟩ := fold_exists (n := 1552) (by decide) (by decide) x b
  obtain ⟨t,ht,ft,dt⟩ := fold_exists (n := 97) (by decide) (by decide) y c
  exact ⟨x,y,t,hx,hy,ht,fx,recode (n:=1552) (by decide) (by decide) x,
    fy,recode (n:=97) (by decide) (by decide) y,ft,dx,dy,dt⟩

end
end Packed674.Columns14

end

/-! ## Verifier -/

section
namespace Packed674.Columns14
open LeanVM.Parameters Lvm Lvm6 Lvm6.Balanced Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Machine Basis BEEP
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

open Lvm.E2V

/-- 24832 = 97 * 256 and 1552 = 97 * 16. The two additional
set bits contribute two factors to the existing four-term evaluator. -/
def overflow97 (fs : Array FE2) (s : Nat) (tail : Array FE2) : FE2 :=
  overflow fs s tail * fs[s+5]! * fs[s+6]!

theorem split97 (z : FE2) (s : Nat) (hs : 2 ≤ s) (hb : s ≤ 9)
    (lo : Nat → E2) (tail : Array FE2) :
    (message (97*2^s+4) (splitInput (97*2^s) lo (highE tail))).eval z.toE2 =
    (message (97*2^s) lo).eval z.toE2 + (overflow97 (factors z) s tail).toE2 := by
  have pow : 4 ≤ 2^s := Nat.pow_le_pow_right (by decide : 0 < 2) hs
  rw [overflow97,FE2.fe2_mul_eq,FE2.fe2_mul_eq,overflow_spec z s (by omega),
    factors_spec z (s+5) (by omega),factors_spec z (s+6) (by omega),
    message_at,message_at,message_at,sum_range_add,mul_sum,sum_mul,sum_mul]
  refine congrArg₂ (· + ·) (sum_congr rfl fun i hi => ?_) (sum_congr rfl fun i hi => ?_)
  · simp [splitInput,mem_range.mp hi]
  · have hi := mem_range.mp hi
    have e : 97*2^s+i = 2^(s+6)+(2^(s+5)+(2^s+i)) := by
      rw [pow_add,pow_add]; omega
    rw [splitInput,ite_eq_right (by omega),Nat.add_sub_cancel_left,highE,e,
      atom_add _ (by omega) (by rw [pow_add,pow_add]; omega),
      atom_add _ (by omega) (by rw [pow_add]; omega),atom_add _ (by omega) (by omega)]
    ring

/-- A nonzero transmitted overflow coefficient witnesses the lower
degree required by hidden-coordinate recovery. -/
theorem guarded {n : Nat} (hn : 4 < n) (hb : n+4 ≤ 2^64) (lo hi : Nat → E2)
    (guard : ∃ j < 4, hi j ≠ 0) :
    4 < (message (n+4) (splitInput n lo hi)).natDegree ∧
    (message (n+4) (splitInput n lo hi)).natDegree ≤ n+3 := by
  obtain ⟨j,hj,h⟩ := guard
  refine ⟨lt_of_lt_of_le (show 4 < n+j by omega)
    (message_lower _ _ _ hb (by omega) ?_),Nat.le_of_lt_succ (message_lt (by omega) hb _)⟩
  simpa [splitInput] using h

/-- The current guard cannot be reused at the original 32768 boundary. -/
theorem old_guard_impossible (v : Nat → E2)
    (h : (message 32772 v).natDegree ≤ 24837) (j : Nat) (hj : j < 4) :
    v (32768+j) = 0 := by
  by_contra nz
  have := message_lower 32772 (32768+j) v (by decide) (by omega) nz
  omega

end
end Packed674.Columns14

end

/-! ## Mix -/

section
namespace Packed674.Columns14
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm6 Lvm6.UnifiedPot Lvm6.Balanced Adaptive Adaptive.DensePruning
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir LeanVM.Parameters Polynomial Finset
open Machine Machine.Future BEEP
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

def full (s : Nat) (lo : Nat → E2) (tail : Array FE2) :=
  Basis.message (97*2^s+4) (splitInput (97*2^s) lo (highE tail))

/-- The shift s is the number of folds between this layer and the
97-coefficient terminal vector. -/
def mixStep (bits : Nat) (r : FE2) (tail : Array FE2) (st : MixState) (s : Sample) : MixState :=
  (st.1 + st.2.2 * (s.target + overflow97 (factors s.z) bits tail),
    st.2.1.push ⟨s.z, st.2.2, bits⟩, st.2.2*r)

def mix (bits : Nat) (r : FE2) (tail : Array FE2) (t : FE2) (terms : Array Term)
    (ss : List Sample) : MixState :=
  ss.foldl (mixStep bits r tail) (t,terms,r)

def valueTerm (bits : Nat) (tail : Array FE2) (s : Sample) : E2 :=
  s.target.toE2 + (overflow97 (factors s.z) bits tail).toE2

theorem mix_read (bits : Nat) (r : FE2) (tail : Array FE2) (ss : List Sample)
    (st : MixState) (F : FE2 → Nat → E2) :
    let out := ss.foldl (mixStep bits r tail) st
    out.1.toE2 = st.1.toE2 + st.2.2.toE2 * (batchPoly (valueTerm bits tail) ss).eval r.toE2 ∧
    termSum F out.2.1 = termSum F st.2.1 +
      st.2.2.toE2 * (batchPoly (fun u => F u.z bits) ss).eval r.toE2 := by
  induction ss generalizing st with
  | nil => simp [batchPoly]
  | cons s ss ih =>
    rw [List.foldl_cons]
    obtain ⟨v,w⟩ := ih (mixStep bits r tail st s)
    dsimp only
    rw [v,w]
    simp only [mixStep,valueTerm,batchPoly,termSum,Array.toList_push,List.map_append,List.map_cons,
      List.map_nil,List.sum_append,List.sum_singleton,FE2.toE2_add,FE2.fe2_mul_eq,eval_add,eval_C,eval_mul,eval_X]
    constructor <;> ring

theorem unbatch (s : Nat) (hs : 2 ≤ s) (hb : s ≤ 9) (r t : FE2) (tail : Array FE2) (terms : Array Term)
    (ss rows : Array Sample) (lo : Nat → E2) (x : E2)
    (safe : (fun _ => r.toE2) ∉ switchEvent (x-t.toE2) (full s lo tail) (ss++rows).toList)
    (eq : (batchWith x (fun u => (Basis.message (97*2^s) lo).eval u.z.toE2) (ss++rows).toList).eval r.toE2 =
      (mix s r tail t terms (ss++rows).toList).1.toE2) :
    x = t.toE2 ∧
    passes ss.toList (m := 0) (fun _ => full s lo tail) ∧
    ∀ u ∈ rows.toList, u.target.toE2 = (full s lo tail).eval u.z.toE2 := by
  have v := (mix_read s r tail (ss++rows).toList (t,terms,r) (fun _ _ => 0)).1
  have he : (mix s r tail t terms (ss++rows).toList).1.toE2 =
      (batchWith t.toE2 (valueTerm s tail) (ss++rows).toList).eval r.toE2 := by
    simpa only [mix,batchWith,eval_add,eval_C,eval_mul,eval_X] using v
  rw [he] at eq
  have zero := sub_eq_zero.mpr eq
  rw [← eval_sub,← batch_sub] at zero
  have ee : (fun u : Sample => (Basis.message (97*2^s) lo).eval u.z.toE2 -
      valueTerm s tail u) =
      fun u => (full s lo tail).eval u.z.toE2 - u.target.toE2 := by
    funext u
    rw [full,split97 _ s hs hb,valueTerm]
    simp only [CharTwo.sub_eq_add]
    ring
  rw [ee] at zero
  obtain ⟨hx,h⟩ := switch_clear safe zero
  refine ⟨sub_eq_zero.mp hx,fun s hs => (h s (by simp [hs])).symm,fun s hs => h s (by simp [hs])⟩

end
end Packed674.Columns14

end

/-! ## Weights -/

section
namespace Packed674.Columns14
open LeanVM.Parameters Lvm Lvm6 Lvm6.Balanced Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Machine Basis BEEP
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

open Adaptive Machine.Future

/-- The extension of a short lane is zero on the rest of the virtual grid. -/
theorem short_read {n b : Nat} (hb : b ≤ 16) (hn : n ≤ 2^b)
    (v : Nat → E2) (w : (Fin 4 → Bool) → E2) (r j : Nat) (hj : j < n) :
    laneCoefficient 4 b r j (fun x => w x • message n v) = w (laneBits 4 r) * v j := by
  rw [← message_pad hn,lane_exact b hb _ _ _ _ (hj.trans_le hn),pad,ite_eq_left hj]

def IgnoresTail (n : Nat) (W : Weight) :=
  ∀ (lo hi : Nat → E2) (w : (Fin 4 → Bool) → E2),
    W (fun u => w u • message (n+4) (splitInput n lo hi)) =
    W (fun u => w u • message n lo)

theorem low_read {n b : Nat} (hb : b ≤ 16) (hn : n+4 ≤ 2^b)
    (lo hi : Nat → E2) (w : (Fin 4 → Bool) → E2) (r j : Nat) (hj : j < n) :
    laneCoefficient 4 b r j (fun u => w u • message (n+4) (splitInput n lo hi)) =
    laneCoefficient 4 b r j (fun u => w u • message n lo) := by
  rw [short_read hb hn _ _ _ _ (by omega),short_read hb (by omega) _ _ _ _ hj,
    splitInput,ite_eq_left hj]

theorem switch_ignores {n b : Nat} (hb : b ≤ 16) (hn : n+4 ≤ 2^b)
    (W : PolyWeight) (r : E2) (cs : List Check) :
    IgnoresTail n (transfer (lowRecode 4 b (16*n)) W r cs) := by
  intro lo hi w
  unfold transfer
  simp only [LinearMap.comp_apply]
  apply congrArg
  simp only [lowRecode,LinearMap.coe_mk,AddHom.coe_mk,message]
  refine sum_congr rfl fun i hi' => ?_
  have hi' := mem_range.mp hi'
  exact congrArg (fun t => C t * _) (low_read hb hn lo hi w (i%16) (i/16) (by omega))

/-- Select exactly the 14 × 24832 rectangle for the initial linear claim.
The function f supplies the four-limb batched dual weights in packed order. -/
def front (f : Idx → E2) : Weight :=
  combineLanes (fun i => if i.val%16 < 14 ∧ i.val/16 < 24832 then f i else 0)

theorem front_apply (f : Idx → E2) (T : Tup E2 4) :
    front f T = ∑ i : Idx, f i * extend (extract T) i := by
  rw [front,combineLanes,weightedLanes_apply]
  refine sum_congr rfl fun i _ => ?_
  unfold extend extract
  split <;> simp_all

theorem front_ignores (f : Idx → E2) : IgnoresTail 24832 (front f) := by
  intro lo hi w
  rw [front_apply,front_apply]
  refine sum_congr rfl fun i _ => ?_
  unfold extend extract
  split
  · rw [low_read (b:=15) (n:=24832) (by decide) (by decide) _ _ _ _ _ (Fin.isLt _)]
  · rfl

theorem project_low {n : Nat} {W : Weight} (hw : IgnoresTail n W)
    (a : BEEP.Block) (lo hi : Nat → E2) :
    projected a W (message (n+4) (splitInput n lo hi)) = projected a W (message n lo) := by
  rw [projected_expand,projected_expand,hw]

end
end Packed674.Columns14

end

/-! ## Recovery -/

section
namespace Packed674.Columns14
open LeanVM.Parameters Lvm Lvm6 Lvm6.Balanced Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Machine Basis BEEP
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

open Lvm.E2V Lvm6.V Lvm6.Ring32 Lvm6.Tower32 Adaptive Machine.Future
open scoped Classical

def dualWord (c : FClaim) (i : Addr) :=
  (physical c).dec.1 (boolPt 21 (layout (address.symm i)).val)

def initialWeight (c : FClaim) (r : E2) :=
  front (fun i => ∑ k : Fin 4, r ^ k.val * column (dualWord c) i k)

/-- The production tower pairing, with the physical address permutation
absorbed by the public dual word. No assumption on the decoded padding. -/
theorem value_iff (c : FClaim) (T : Tup E2 4) :
    (physical c).v.toE2 = stackValue (extend (extract T)) (dualWord c) ↔
      c.dec.Holds 21 (recover (extend (extract T))) := by
  rw [← extracted_claim,StackClaim6.Holds,stackValue,eq_comm]
  let e : Addr ≃ Addr := layout.symm.trans address
  rw [← e.sum_comp]
  refine Eq.congr_left ?_
  refine sum_congr rfl fun i _ => ?_
  rw [expand,dite_eq_left i.isLt]
  simp only [e,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.apply_symm_apply,dualWord]

/-- At most three first-batch challenges hide a false recovered claim. -/
theorem recovery_bound (c : FClaim) (T : Tup E2 4) (v : ByteArray)
    (bad : ¬ c.dec.Holds 21 (recover (extend (extract T)))) :
    (univ.filter fun r : E2 =>
      firstBatch (physical c).v.toE2 v r = initialWeight c r T).card ≤ 3 := by
  simp_rw [initialWeight,front_apply,firstBatch]
  exact decoded_batch_bound _ _ _ _ _ _ (fun h => bad ((value_iff c T).mp h))

/-- The actual transfer map at a shortened switch. -/
def transmit (s : Nat) (l : Fin 3) (a : BEEP.Block) (W : Weight) (r : FE2)
    (ss : List Check) :=
  transfer (lowRecode 4 (bits l) (97*2^s)) (projected a W) r.toE2 ss

theorem lower_unbatch (s : Nat) (hs : 2 ≤ s) (hb : s ≤ 9) (l : Fin 3)
    (a : BEEP.Block) (W : Weight) (hw : IgnoresTail (97*2^s) W) (T : Tup E2 4)
    (r t : FE2) (tail : Array FE2) (terms : Array Term) (ss rows : Array Check)
    (safe : (fun _ => r.toE2) ∉ switchEvent
      (projected a W (full s (interleaved l T) tail) - t.toE2)
      (full s (interleaved l T) tail) (ss++rows).toList)
    (eq : transmit s l a W r (ss++rows).toList T =
      (mix s r tail t terms (ss++rows).toList).1.toE2) :
    projected a W (full s (interleaved l T) tail) = t.toE2 ∧
    passes ss.toList (m := 0) (fun _ => full s (interleaved l T) tail) ∧
    ∀ u ∈ rows.toList, u.target.toE2 = (full s (interleaved l T) tail).eval u.z.toE2 := by
  rw [transmit,transfer_message,← project_low hw a _ (highE tail)] at eq
  exact unbatch s hs hb r t tail terms ss rows _ _ safe eq

end
end Packed674.Columns14

end

/-! ## Terminal -/

section
namespace Packed674.Columns14
open LeanVM.Parameters Lvm Lvm6 Lvm6.Balanced Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Machine Basis BEEP
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

open Adaptive Machine.Future

/-- Terminal checks use all 101 values. Projecting backwards only uses the
first 97. Pad those separately to reuse the seven-variable evaluator. -/
def terminalPad (poly : Array FE2) (n : Nat) : Array FE2 :=
  Array.ofFn fun i : Fin 132 => if i.val < n then poly[i.val]! else 0

private theorem ofFn_at {m : Nat} (f : Fin m → FE2) (j : Nat) (hj : j < m) :
    highE (Array.ofFn f) j = (f ⟨j,hj⟩).toE2 := by
  rw [highE,getElem!_pos (Array.ofFn f) j (by simpa using hj),Array.getElem_ofFn]

theorem pad_at (poly : Array FE2) (n j : Nat) (hj : j < 132) :
    highE (terminalPad poly n) j = pad n (highE poly) j := by
  rw [terminalPad,ofFn_at _ _ hj,pad,highE]
  dsimp only
  split
  · rfl
  · exact FE2.toE2_zero

theorem terminal_eq (poly : Array FE2) :
    terminalPoly (terminalPad poly 101) = message 101 (highE poly) := by
  rw [← message_pad (show 101 ≤ 132 by decide)]
  unfold terminalPoly message
  refine sum_congr rfl fun i hi => ?_
  rw [← pad_at poly 101 i (mem_range.mp hi)]
  rfl

theorem woven_zero {n m : Nat} {v : Nat → E2} (hz : ∀ i, n ≤ i → i < m → v i = 0)
    (ws : List FE2) (i : Nat) (hi : 16*n ≤ i) (hm : i < 16*m) : woven ws v i = 0 := by
  rw [woven,hz _ (by omega) (by omega),mul_zero]

theorem recode_short {b n : Nat} (hb : b ≤ 16) (hn : n ≤ 2^b)
    (v : Nat → E2) (hz : ∀ i, n ≤ i → i < 2^b → v i = 0)
    (ws : List FE2) :
    lowRecode 4 b (16*n) (fun u => laneProduct ws u • message (2^b) v) =
      message (2^(4+b)) (woven ws v) := by
  change _ = message (2^(4+b)) (fun i => laneProduct ws (BEEP.laneBits 4 (i%16)) * v (i/16))
  rw [← recode_exact b hb v (laneProduct ws)]
  simp only [lowRecode,LinearMap.coe_mk,AddHom.coe_mk]
  unfold message
  have he : 2^(4+b) = 16*2^b := by rw [pow_add]; rfl
  rw [he]
  refine sum_subset (range_mono (Nat.mul_le_mul_left 16 hn)) ?_
  intro i hi hx
  have hi := mem_range.mp hi
  have hx := mt mem_range.mpr hx
  have hj : i/16 < 2^b := by omega
  have zero := lane_exact b hb v (laneProduct ws) (i%16) (i/16) hj
  rw [hz _ (by omega) hj,mul_zero] at zero
  unfold message at zero
  simp only [zero,map_zero,zero_mul]

theorem middle_short (c : BEEP.Block) (poly : Array FE2) :
    lowRecode 4 7 1552 (fun u => laneProduct c.alphas u • message 101 (highE poly)) =
      middleView c (terminalPad poly 97) := by
  let v := highE (terminalPad poly 97)
  have hz : ∀ i, 97 ≤ i → i < 2^7 → v i = 0 := by
    intro i hi hm
    rw [show v i = _ from pad_at poly 97 i (by omega),pad,ite_eq_right (by omega)]
  rw [middleView,← recode_short (b:=7) (n:=97) (by decide) (by decide) v hz]
  simp only [lowRecode,LinearMap.coe_mk,AddHom.coe_mk]
  have same (i : Nat) (hi : i < 1552) :
      laneCoefficient 4 7 (i%16) (i/16) (fun u => laneProduct c.alphas u • message 101 (highE poly)) =
      laneCoefficient 4 7 (i%16) (i/16) (fun u => laneProduct c.alphas u • message (2^7) v) := by
    rw [short_read (by decide) (by decide) _ _ _ _ (by omega),
      lane_exact 7 (by decide) _ _ _ _ (by omega),show v (i/16) = _ from pad_at poly 97 _ (by omega),
      pad,ite_eq_left (by omega)]
  unfold message at same ⊢
  refine sum_congr rfl fun i hi => ?_
  simp only [same i (mem_range.mp hi)]

theorem base_short (b c : BEEP.Block) (poly : Array FE2) :
    lowRecode 4 11 24832 (fun u => laneProduct b.alphas u • middleView c (terminalPad poly 97)) =
      baseView b c (terminalPad poly 97) := by
  have hz : ∀ i, 97 ≤ i → i < 128 → highE (terminalPad poly 97) i = 0 := by
    intro i hi hm
    rw [pad_at _ _ _ (by omega),pad,ite_eq_right (by omega)]
  exact recode_short (b:=11) (n:=1552) (by decide) (by decide) _
    (woven_zero hz c.alphas) b.alphas

theorem short_sum_read (n : Nat) (r : FE2) (tail : Array FE2) (ss : List Check) (st : MixState)
    (alphas poly : Array FE2) (T : E2[X])
    (evalTerm : ∀ z u, (Term.final ⟨z,u,n⟩ alphas poly).toE2 = u.toE2 * T.eval z.toE2) :
    finalSum alphas poly (ss.foldl (mixStep n r tail) st).2.1 =
      finalSum alphas poly st.2.1 + st.2.2.toE2 * (batchPoly (fun s => T.eval s.z.toE2) ss).eval r.toE2 := by
  induction ss generalizing st with
  | nil => simp [batchPoly]
  | cons s ss ih =>
    rw [List.foldl_cons,ih]
    simp only [mixStep,finalSum,Array.toList_push,List.map_append,List.map_cons,List.map_nil,
      List.sum_append,List.sum_singleton,evalTerm,FE2.fe2_mul_eq,batchPoly,eval_add,eval_C,eval_mul,eval_X]
    ring

theorem terminal_projection (W : Weight) (a b c : BEEP.Block) (r s t u : FE2)
    (p q : Array FE2) (xs ys : List Check) (alphas poly : Array FE2)
    (ha : alphas.toList = a.alphas ++ b.alphas ++ c.alphas) :
    projected c (transmit 4 2 b (transmit 8 1 a W r xs) s ys) (message 101 (highE poly)) =
      projected a W (baseView b c (terminalPad poly 97)) +
        finalSum alphas (terminalPad poly 97) (mix 4 s q u (mix 8 r p t #[] xs).2.1 ys).2.1 := by
  have hp : 128 ≤ (terminalPad poly 97).size := by simp [terminalPad]
  rw [projected_expand,transmit,transfer_eval,show bits 2 = 7 from rfl,
    show 97*2^4 = (1552:Nat) from rfl,middle_short,
    batchWith,eval_add,eval_C,eval_mul,eval_X,projected_expand,transmit,transfer_eval,
    show bits 1 = 11 from rfl,show 97*2^8 = (24832:Nat) from rfl,base_short,
    batchWith,eval_add,eval_C,eval_mul,eval_X,mix,
    short_sum_read 4 s q ys _ alphas _ _ (middle_term a b c alphas _ hp ha),mix,
    short_sum_read 8 r p xs _ alphas _ _ (base_term a b c alphas _ hp ha)]
  simp [finalSum,add_assoc]

end
end Packed674.Columns14

end
