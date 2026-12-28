import ExtraPages
import CompactWitness
section ScopeExtraCombined

namespace Packed674.Columns14.Internal.Extra
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm6.Balanced
open LeanVM.Parameters LeanVM.Protocol.Whir Lvm6.Subfield32.Fast Finset BEEP Machine
open Packed674.Unified.Terminal
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
noncomputable section

def combined (e : Extra) (c : FClaim) : FClaim :=
  ⟨fun p => c.f p + e.claim.f p, c.v + e.target⟩

theorem combined_dec (e : Extra) (c : FClaim) (p : List E2) :
    (e.combined c).dec.1 p = c.dec.1 p + e.claim.dec.1 p := by
  simp only [combined,FClaim.dec,toE2_add']

theorem combined_mle (e : Extra) (c : FClaim) (h : Ring.Claim.Mle 21 c.dec) :
    Ring.Claim.Mle 21 (e.combined c).dec := by
  apply (multiaffine_iff_mle 21 _).mp
  apply IsMA.multiaffine
  rw [funext (e.combined_dec c)]
  exact (Grid.from_mle h).add (Grid.from_mle e.mle)

theorem combined_defect (e : Extra) (c : FClaim) (s : Stack) :
    sdef 21 (e.combined c).dec s = sdef 21 c.dec s + sdef 21 e.claim.dec s := by
  have v : (e.combined c).dec.2 = c.dec.2 + e.claim.dec.2 := toE2_add' _ _
  simp only [sdef,combined_dec,v,add_mul,sum_add_distrib]
  abel

theorem combined_word (e : Extra) (c : FClaim) (i : Addr) :
    dualWord (e.combined c) i = dualWord c i + dualWord e.claim i := by
  unfold dualWord
  simp only [physical_cube _ _ (Columns14.layout (address.symm i)).isLt,place,combined_dec]
  split <;> simp

theorem combined_projection (e : Extra) (c : FClaim) (h : Ring.Claim.Mle 21 c.dec)
    (eq : Equation) (len : eq.alphas.toList.length = 12) (size : 97 ≤ eq.poly.size) :
    project14 (e.combined c) eq = project14 c eq + project14 e.claim eq := by
  apply FE2.toE2_injective
  rw [toE2_add',project14_spec _ (e.combined_mle c h) eq len size,
    project14_spec _ h eq len size,project14_spec _ e.mle eq len size]
  simp only [column,combined_word,map_add,add_mul,sum_add_distrib,mul_add]

theorem check {x : Hdr} {r : Packed674.Compact.Result} {e : Extra} {eq : Equation}
    (ok : (r.sp.1.point.length == 15 && r.sp.2.point.length == 15 &&
      eq.alphas.size == 12 && decide (97 ≤ eq.poly.size) &&
      cachedProject r eq + Internal.project e eq == eq.required) = true) :
    eq.alphas.toList.length = 12 ∧ 97 ≤ eq.poly.size ∧
    project14 (e.combined (r.claim x)) eq = eq.required := by
  simp only [cachedProject_eq,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨hb,ht⟩,len⟩,sz⟩,valid⟩ := ok
  have n : eq.alphas.toList.length = 12 := by rw [Array.length_toList,len]
  refine ⟨n,sz,?_⟩
  rw [combined_projection _ _ (r.mle x) eq n sz,
    ← fastProject_eq x r (r.mle x) eq n sz hb ht,← project_eq e eq n sz,valid]

theorem target_eq (e : Extra) (x : Hdr) (r : Packed674.Compact.Result) :
    (r.outputs x).1 + e.target = (e.combined (r.claim x)).v := by
  rw [Packed674.Compact.Result.outputs_eq]
  rfl

end
end Packed674.Columns14.Internal.Extra
end ScopeExtraCombined

section ScopePrivateDefect

namespace Packed674.Shared.PrivateGrid
open RecursionFast LeanVM.Parameters Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Ring
open Packed674.Unified.Terminal Packed674.Columns14.Internal Packed674.Halving Finset
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
noncomputable section
attribute [local irreducible] liveCache liveLay liveOk checkedData baseEntries blocks physical
  Packed674.Columns14.Internal.reduce Grid.scalar parentTerms

def tailDefect (p : HiddenEnd) (x : Hdr) (stmt : Digest) (s : Stack) (ρ : E2) :=
  Packed674.Columns14.Internal.batch (residual p x stmt s 0) ρ

theorem split_defect (p : HiddenEnd) (x : Hdr) (stmt : Digest) (s : Stack) (ρ : E2) :
    defect p x stmt s ρ = sdef 21 (Grid.scalar x p.wire) s + tailDefect p x stmt s ρ := by
  unfold defect coeffs tailDefect Packed674.Columns14.Internal.batch
  have h (u : E2) : ∑ i ∈ range 12, ρ^i * residual p x stmt s u i =
      u + ∑ i ∈ (range 12).erase 0, ρ^i * residual p x stmt s 0 i := by
    rw [← add_sum_erase _ _ (show 0 ∈ range 12 by decide),pow_zero,one_mul]
    refine congrArg₂ (· + ·) (by simp only [residual,ite_true]) (sum_congr rfl fun i hi => ?_)
    simp only [residual,ite_eq_right (mem_erase.mp hi).1]
  rw [h,h 0,zero_add]

theorem compact_defect (p : HiddenEnd) (x : Hdr) (s : Stack) (μ : E2) (a : State E2) :
    sdef 21 (Grid.Compact.combine p.sp p.wire μ x a) s =
      (∑ k, a.weights k * Grid.Compact.terms p.sp p.wire μ s k) +
        sdef 21 (Grid.scalar x p.wire) s - a.target := by
  unfold sdef Grid.Compact.combine
  simp only [add_mul,sum_mul,sum_add_distrib]
  rw [sum_comm]
  unfold Grid.Compact.terms
  simp only [mul_sum,ofK2,mul_assoc]
  abel

def extraDefect (p : HiddenEnd) (x : Hdr) (stmt : Digest) (s : Stack) (ρ : E2) (a : State E2) :=
  (∑ k, a.weights k * parentTerms s p.sp.1 k) + tailDefect p x stmt s ρ

theorem combined_holds (p : HiddenEnd) (x : Hdr) (stmt : Digest) (s : Stack)
    (ρ μ : E2) (a : State E2) (c : FClaim) (e : Extra)
    (base : c.dec = Grid.Compact.combine p.sp p.wire μ x a)
    (ext : sdef 21 e.claim.dec s = extraDefect p x stmt s ρ a) :
    (e.combined c).dec.Holds 21 s ↔ EndClaim.holds x stmt s ⟨p,ρ,μ,a⟩ := by
  rw [holds_iff_sdef,Extra.combined_defect,base,ext,compact_defect]
  simp only [EndClaim.holds,slices,extraDefect,mul_add,sum_add_distrib,split_defect]
  rw [← sub_eq_zero (a := _ + (_ + _)) (b := a.target)]
  apply iff_of_eq
  apply congrArg (· = (0:E2))
  abel

theorem pack_dec (r : Output) (μ : FE2) (a : State FE2) (x : Hdr) :
    ((pack r μ a).claim x).dec = Grid.Compact.combine (decodeEnd r).sp
      (decodeEnd r).wire μ.toE2 x (Packed674.Compact.Batch.decode a) := by
  rw [Packed674.Compact.Result.claim,Grid.Compact.combine_decode]
  simp only [pack,decodeEnd,HiddenEnd.wire,Wire.FastResult.decode,toE2_one']

/-- The remaining identity involves only the extra terms emitted by reduce.
The compact scalar contributes exactly the constant coefficient. -/
def Reduced (x : Hdr) (stmt : Digest) (s : Stack) (r : Output) (ρ μ : FE2)
    (a : State FE2) : Prop :=
  let e := Packed674.Columns14.Internal.reduce (pack r μ a) stmt r.link ρ
  e.linear (Extra.restrict (fun i => algebraMap K E2 (s i))) - e.target.toE2 =
    extraDefect (decodeEnd r) x stmt s ρ.toE2 (Packed674.Compact.Batch.decode a)

theorem captured_holds (x : Hdr) (stmt : Digest) (s : Stack) (raw : ByteArray)
    (out : Packed674.Compact.Result × Extra)
    (generated : ∀ (r : Output) (ρ μ : FE2) (a : State FE2), Shape (decodeEnd r) →
      Reduced x stmt s r ρ μ a)
    (ok : (out.2.combined (out.1.claim x)).dec.Holds 21 s) :
    ∀ e, captured stmt raw out e → Shape e.p → e.holds x stmt s := by
  rintro _ ⟨r,ρ,μ,a,rfl,rfl⟩ shape
  refine (combined_holds (decodeEnd r) x stmt s ρ.toE2 μ.toE2
    (Packed674.Compact.Batch.decode a) _ (Packed674.Columns14.Internal.reduce (pack r μ a) stmt r.link ρ)
    (pack_dec r μ a x) ?_).mp ok
  rw [Extra.on_stack]
  exact generated r ρ μ a shape

end
end Packed674.Shared.PrivateGrid
end ScopePrivateDefect

section ScopePrivateReads

namespace Packed674.Shared.PrivateGrid
open RecursionFast LeanVM.Parameters Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Ring32 Lvm6.Ring
open Packed674.Unified.Terminal Packed674.Columns14.Internal Packed674.Compact.Matrix
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 9000
noncomputable section

def stackLimbs (s : Stack) := Extra.restrict (fun i => algebraMap K E2 (s i))

theorem limb_at (s : Stack) (i : Nat) (h : i < 2^21) :
    Extra.readLimb i (stackLimbs s) = algebraMap K E2 (s i) := by
  simp only [Extra.readLimb,LinearMap.proj_apply,stackLimbs,Extra.restrict,ite_eq_left h]

theorem stack_word (s : Stack) (a : Nat) (ha : a < 2^20) :
    Extra.readLimb (2*a) (stackLimbs s) +
      (FE2.ofK FK.x).toE2 * Extra.readLimb (2*a+1) (stackLimbs s) =
      algebraMap K E2 (unpackStack32 s a) := by
  rw [limb_at _ _ (by omega),limb_at _ _ (by omega),FE2.toE2_ofK,FK_x_toBF64,
    unpackStack32,map_add,map_mul]
  rfl

theorem private_word (s : Stack) (pub : Nat → K) (a : Nat) (ha : a < 278528) :
    Extra.readWord a (stackLimbs s) = embed (Placement.view s pub) a := by
  have t : a < Placement.trY := by change a < 1048576; omega
  have m : a < 17*Placement.page := ha
  have b : ¬ Placement.isBit a := by unfold Placement.isBit Placement.page; omega
  simp only [Extra.readWord,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    embed,Placement.view,ite_eq_left t,Placement.committed,Placement.moved,ite_eq_left m,
    Placement.bits,ite_eq_right b,add_zero]
  exact stack_word s (393216+a) (by omega)

theorem private_pair (s : Stack) (pub : Nat → K) (a : Nat) (ha : a+1 < 278528) :
    Extra.readPair a (stackLimbs s) = pairAt (Placement.view s pub) a := by
  rw [Extra.readPair,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    private_word s pub a (by omega),private_word s pub (a+1) ha,pairAt]

theorem acc_pair (s : Stack) (pub : Nat → K) :
    Extra.readPair (accStart+88) (stackLimbs s) = (acc (Placement.view s pub)).2 :=
  private_pair _ _ _ (by decide)

theorem output_word (s : Stack) (i : Nat) (hi : i < 4) :
    Extra.readLimb (2*cell i 2501) (stackLimbs s) +
      (FE2.ofK FK.x).toE2 * Extra.readLimb (2*cell i 2501+1) (stackLimbs s) =
      algebraMap K E2 (Placement.Y s 2501 i) := by
  rw [Placement.Y,ite_eq_left (by decide)]
  exact stack_word s (cell i 2501) (by unfold cell; omega)

def evalTerms (s : Stack) (f : Nat → Extra.Form) (ts : Array (Nat × FE2)) :=
  ((ts.toList.map (fun t => t.2.toE2 • f t.1)).sum : Extra.Form) (stackLimbs s)

theorem eval_push (s : Stack) (f : Nat → Extra.Form) (ts : Array (Nat × FE2)) (i : Nat) (c : FE2) :
    evalTerms s f (ts.push (i,c)) = evalTerms s f ts + c.toE2 * f i (stackLimbs s) := by
  simp only [evalTerms,Array.toList_push,List.map_append,List.map_cons,List.map_nil,
    List.sum_append,List.sum_singleton,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]

theorem output_push (s : Stack) (ts : Array (Nat × FE2)) (i : Nat) (hi : i < 4) (c : FE2) :
    let a := 2*cell i 2501
    evalTerms s Extra.readLimb ((ts.push (a,c)).push (a+1,c*FE2.ofK FK.x)) =
      evalTerms s Extra.readLimb ts + c.toE2 * algebraMap K E2 (Placement.Y s 2501 i) := by
  dsimp only
  rw [eval_push,eval_push,toE2_mul',← output_word s i hi,mul_add,← mul_assoc,add_assoc]

theorem eval_extra (e : Extra) (s : Stack) :
    e.linear (stackLimbs s) = evalTerms s Extra.readPair e.terms + evalTerms s Extra.readLimb e.raw := by
  rw [Extra.linear,LinearMap.add_apply]
  rfl

end
end Packed674.Shared.PrivateGrid
end ScopePrivateReads

section ScopeParentCoefficient

namespace Packed674.Shared.PrivateGrid
open LeanVM.Parameters Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Ring32 Lvm6.Ring Lvm6.KBB
open Packed674.Unified.Terminal Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 9000

def laneCoeff (c : KClaimF) (i a k : Nat) : FE2 :=
  let w := (Grid.powerRows (c.weights.extract 8 520)).getD k #[]
  (List.range 64).foldl (fun v j => v + FE2.mulK (w.getD (64*i+j) 0) (sigma32FK a j)) 0

theorem fold_add (n : Nat) (f : Nat → FE2) :
    (List.range n).foldl (fun v j => v + f j) 0 = ∑ j ∈ range n, f j := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,ih,sum_range_succ]

theorem extract_weight (c : KClaimF) (k : Fin 32) (z : Nat) (hz : z < 512) :
    ((((c.weights.extract 8 520).map (invFrobFE2 k.val)).toList.map FE2.toE2).getD z 0) =
      invFrobE2 k.val (c.dec.weights.getD (8+z) 0) := by
  simp only [KClaimF.dec,List.getD_eq_getElem?_getD,List.getElem?_map,Array.getElem?_toList,
    Array.getElem?_map,Array.getElem?_extract]
  by_cases h : 8+z < c.weights.size
  · rw [ite_eq_left (by omega),Array.getElem?_eq_getElem h]
    simp only [Option.map_some,Option.getD_some,toE2_invFrobFE2]
  · rw [ite_eq_right (by omega),Array.getElem?_eq_none (by omega)]
    simp only [Option.map_none,Option.getD_none,invFrobE2_zero]

theorem laneCoeff_eq (c : KClaimF) (i a : Nat) (hi : i < 8) (ha : a < 2) (k : Fin 32) :
    (laneCoeff c i a k.val).toE2 = limbCoeff c.dec i a k := by
  let w := (c.weights.extract 8 520).map (invFrobFE2 k.val)
  have he : laneCoeff c i a k.val = encKF w.toList i a := by
    dsimp only [laneCoeff]
    rw [Grid.powerRows_eq _ k]
    simp only [fold_add,encKF,sum_tau32_encodeTW_FE2 _ a ha,
      List.getD_eq_getElem?_getD,Array.getElem?_toList,Array.getD_eq_getD_getElem?,w]
  rw [he,toE2_encKF,SPB.encK,limbCoeff]
  refine sum_congr rfl fun b _ => ?_
  rw [invFrobE2_encodeTW]
  apply congrArg (tau32E2 b * ·)
  unfold encodeTW
  refine sum_congr rfl fun j hj => ?_
  have h := mem_range.mp hj
  dsimp only
  rw [show (w.toList.map FE2.toE2).getD (64*i+j) 0 = invFrobE2 k.val (laneWeight c.dec i j)
    from extract_weight c k (64*i+j) (by omega)]

end Packed674.Shared.PrivateGrid
end ScopeParentCoefficient

section ScopeParentLoop

namespace Packed674.Shared.PrivateGrid
open LeanVM.Parameters Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Finset
open Packed674.Columns14.Internal
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000

def contributions (r : Packed674.Compact.Result) (k i b : Nat) :=
  r.state.weights ⟨k%32,by omega⟩ * invFrobFE2 k (eqAtFB r.sp.1.point 2501) *
    laneCoeff r.sp.1 i b k

def update (r : Packed674.Compact.Result) (k i : Nat) (w : Array FE2) (b : Nat) :=
  w.set! (2*i+b) (w[2*i+b]! + contributions r k i b)

def lanes (r : Packed674.Compact.Result) (k : Nat) (w : Array FE2) (i : Nat) :=
  (List.range 2).foldl (update r k i) w

def conjugate (r : Packed674.Compact.Result) (w : Array FE2) (k : Nat) :=
  (List.range 8).foldl (lanes r k) w

def coefficients (r : Packed674.Compact.Result) :=
  (List.range 32).foldl (conjugate r) (Array.replicate 16 (0:FE2))

def parentAddr (j : Nat) := 2*cell (j/2%4) (2499+j/8)+j%2

theorem loop_eq (r : Packed674.Compact.Result) :
    Packed674.Columns14.Internal.parentTerms r =
      Array.ofFn (fun j : Fin 16 => (parentAddr j.val,(coefficients r)[j.val]!)) := by
  simp only [Packed674.Columns14.Internal.parentTerms,Id.run,Std.Legacy.Range.forIn_eq_forIn_range',
    List.forIn_pure_yield_eq_foldl,pure_bind,coefficients,
    parentAddr,List.range_eq_range']
  rfl

theorem fold_read (f : Array FE2 → Nat → Array FE2) (n j : Nat) (_hj : j < 16)
    (v : Nat → FE2)
    (step : ∀ i < n, ∀ w : Array FE2, w.size = 16 →
      (f w i).size = 16 ∧ (f w i)[j]! = w[j]! + v i)
    (w : Array FE2) (hw : w.size = 16) :
    ((List.range n).foldl f w).size = 16 ∧
    ((List.range n).foldl f w)[j]! = w[j]! + ∑ i ∈ range n, v i := by
  induction n with
  | zero => simp [hw]
  | succ n ih =>
    obtain ⟨sz,atj⟩ := ih (fun i hi => step i (by omega))
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,sum_range_succ]
    obtain ⟨a,b⟩ := step n (by omega) _ sz
    exact ⟨a,by rw [b,atj,add_assoc]⟩

theorem lanes_read (r : Packed674.Compact.Result) (k i u a : Nat) (hu : u < 8) (ha : a < 2)
    (w : Array FE2) (hw : w.size = 16) :
    (lanes r k w i).size = 16 ∧ (lanes r k w i)[2*u+a]! =
      w[2*u+a]! + if i = u then contributions r k u a else 0 := by
  let v := fun b => if i = u ∧ b = a then contributions r k i b else 0
  have h : (∑ b ∈ range 2, v b) = if i = u then contributions r k u a else 0 := by
    by_cases hi : i = u
    · simp [v,hi,ha]
    · simp [v,hi]
  rw [← h]
  apply fold_read _ _ _ (by omega) v _ w hw
  intro b hb t ht
  simp only [update,Array.set!_eq_setIfInBounds,Array.size_setIfInBounds,ht,true_and]
  have lt : 2*u+a < t.size := by omega
  rw [getElem!_pos _ _ (by rw [Array.size_setIfInBounds]; exact lt),
    Array.getElem_setIfInBounds lt]
  by_cases eq : 2*i+b = 2*u+a
  · obtain ⟨rfl,rfl⟩ : i = u ∧ b = a := by omega
    simp [v,getElem!_pos t (2*i+b) lt]
  · have ne : ¬ (i = u ∧ b = a) := by omega
    simp [eq,v,ne,getElem!_pos t (2*u+a) lt]

theorem conjugate_read (r : Packed674.Compact.Result) (k u a : Nat) (hu : u < 8) (ha : a < 2)
    (w : Array FE2) (hw : w.size = 16) :
    (conjugate r w k).size = 16 ∧ (conjugate r w k)[2*u+a]! =
      w[2*u+a]! + contributions r k u a := by
  have h := fold_read (lanes r k) 8 (2*u+a) (by omega)
    (fun i => if i = u then contributions r k u a else 0)
    (fun i _ => lanes_read r k i u a hu ha) w hw
  simpa only [conjugate,sum_ite_eq',mem_range,ite_eq_left hu] using h

theorem coefficients_read (r : Packed674.Compact.Result) (u a : Nat) (hu : u < 8) (ha : a < 2) :
    (coefficients r)[2*u+a]! = ∑ k ∈ range 32, contributions r k u a := by
  have h := fold_read (conjugate r) 32 (2*u+a) (by omega) (fun k => contributions r k u a)
    (fun k _ => conjugate_read r k u a hu ha) (Array.replicate 16 (0:FE2)) (by simp)
  have lt : 2*u+a < (Array.replicate 16 (0:FE2)).size := by rw [Array.size_replicate]; omega
  rw [coefficients,h.2,getElem!_pos _ (2*u+a) lt,Array.getElem_replicate,zero_add]

end Packed674.Shared.PrivateGrid
end ScopeParentLoop

section ScopeParentEvaluation

namespace Packed674.Shared.PrivateGrid
open LeanVM.Parameters Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.KBB Lvm6.Ring Finset
open Packed674.Columns14.Internal Packed674.Unified.Terminal
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
noncomputable section

theorem parentAddr_eq (i a : Nat) (ha : a < 2) :
    parentAddr (2*i+a) = 2*source i+a := by
  unfold parentAddr source cell Placement.yAddr Placement.rows Placement.states
  omega

theorem coeff_decode (r : Packed674.Compact.Result) (i a : Nat) (hi : i < 8) (ha : a < 2) :
    (coefficients r)[2*i+a]!.toE2 =
      ∑ k : Fin 32, (r.state.weights k).toE2 *
        invFrobE2 k.val (eqAtF r.sp.1.dec.point 2501) * limbCoeff r.sp.1.dec i a k := by
  rw [coefficients_read r i a hi ha,← coe_tE,map_sum,← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun k _ => ?_
  have eq : (⟨k.val%32,by omega⟩ : Fin 32) = k := Fin.ext (Nat.mod_eq_of_lt k.isLt)
  simp only [coe_tE,contributions,eq,toE2_mul',toE2_invFrobFE2,eqAtFB_eq,toE2_eqAtF,
    laneCoeff_eq _ i a hi ha k,KClaimF.dec]

theorem eval_table (s : Stack) (n : Nat) (f : Nat → Nat) (c : Nat → FE2) :
    evalTerms s Extra.readLimb (Array.ofFn fun i : Fin n => (f i.val,c i.val)) =
      ∑ i ∈ range n, (c i).toE2 * Extra.readLimb (f i) (stackLimbs s) := by
  simp only [evalTerms,Array.toList_ofFn,List.map_ofFn,List.sum_ofFn,LinearMap.sum_apply,
    Function.comp_apply,LinearMap.smul_apply,smul_eq_mul,← Fin.sum_univ_eq_sum_range]

theorem parent_eval (s : Stack) (r : Packed674.Compact.Result) :
    evalTerms s Extra.readLimb (Packed674.Columns14.Internal.parentTerms r) =
      ∑ k, (r.state.weights k).toE2 * parentTerms s r.sp.1.dec k := by
  rw [loop_eq,eval_table s 16 parentAddr (fun j => (coefficients r)[j]!),
    show 16 = 8*2 by decide,sum_range_mulK]
  simp only [parentTerms,laneTerms,mul_sum]
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun a ha => ?_
  have hi' := mem_range.mp hi
  have ha' := mem_range.mp ha
  rw [coeff_decode r i a hi' ha',parentAddr_eq i a ha',limb_at _ _ (source_bound hi' ha'),sum_mul]
  simp only [ofK2,mul_assoc]

end
end Packed674.Shared.PrivateGrid
end ScopeParentEvaluation

section ScopePrivateLoops

namespace Packed674.Shared.PrivateGrid
open RecursionFast LeanVM.Parameters Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Inner4Ary.Ty2
open Packed674.Columns14.Internal
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
attribute [local irreducible] blocks TwinRuns.paired Packed674.Columns14.Internal.parentTerms

abbrev Terms := Array (Nat × FE2)
abbrev DigestState := FE2 × FE2 × Terms
abbrev GroupState := FE2 × FE2 × Terms × Nat × FE2

def digestStep (stmt : Digest) (ρ : FE2) (t : DigestState) (i : Nat) : DigestState :=
  let scale := t.2.1 * ρ
  let addr := 2*cell i 2501
  (t.1 + scale * FE2.ofK (digWordK stmt i),scale,
    (t.2.2.push (addr,scale)).push (addr+1,scale*FE2.ofK FK.x))

def coordStep (l : Link) (t : FE2 × Array FE2) (j : Nat) :=
  let u := l.point.getD j 0
  let w := if j < 15 then some (l.weights.getD j 0)
           else if 23 ≤ j ∧ j < 38 then some (l.weights.getD (j-8) 0) else none
  let c := (1+u)*w.getD 1
  let d := match w with | some v => v+u | none => (1:FE2)
  (t.1*c,t.2.map (· * c) ++ t.2.map (· * d))

def groupStep (l : Link) (ρ : FE2) (t : GroupState) (b : Block) : GroupState :=
  let scale := t.2.1 * ρ
  let v := (List.range' b.offset b.width).foldl (coordStep l) (t.2.2.2.2,#[1])
  let terms := (List.range' 1 (b.addr.size-1)).foldl (fun (ts : Terms) m =>
    ts.push (b.addr[m]!,scale*v.2[m]!)) t.2.2.1
  (t.1 + scale * (l.groups.getD t.2.2.2.1 0 + v.2[0]!),scale,terms,t.2.2.2.1+1,v.1)

def groupStart (l : Link) (ρ : FE2) : GroupState :=
  let q := TwinRuns.paired l.point.tail
  let phi := q.1 + l.point.headD 0 * (q.1 + q.2)
  (ρ * (l.last + l.groups.foldl (· * ·) phi),ρ,#[],0,1)

def finishGroups (r : Packed674.Compact.Result) (stmt : Digest) (ρ : FE2) (t : GroupState) : Extra :=
  let d := (List.range 4).foldl (digestStep stmt ρ)
    (t.1,t.2.1,Packed674.Columns14.Internal.parentTerms r)
  ⟨d.1,t.2.2.1.push (accStart+88,ρ*t.2.2.2.2),d.2.2⟩

theorem reduce_eq (r : Packed674.Compact.Result) (stmt : Digest) (l : Link) (ρ : FE2) :
    Packed674.Columns14.Internal.reduce r stmt l ρ =
      finishGroups r stmt ρ (blocks.toList.foldl (groupStep l ρ) (groupStart l ρ)) := by
  simp only [Packed674.Columns14.Internal.reduce,Id.run,← Array.forIn_toList,
    Std.Legacy.Range.forIn_eq_forIn_range',List.forIn_pure_yield_eq_foldl,pure_bind,
    Std.Legacy.Range.size,Nat.div_one,Nat.add_sub_cancel,Nat.add_sub_cancel_left,
    Nat.sub_zero,List.range_eq_range',finishGroups]
  rfl

end Packed674.Shared.PrivateGrid
end ScopePrivateLoops
