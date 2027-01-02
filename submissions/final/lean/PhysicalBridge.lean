import PhysicalRows
import TensorSplit
import HiddenComposition
section
namespace Packed674.Columns14.Internal
open LeanVM.Parameters Lvm.E2V Lvm.E2T Lvm6.Ty Lvm.Typed Lvm.Loop
open Packed674.Compact.Matrix Lvm6.PhB Packed674.Shared
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
theorem physical_group (base : List EntT) (low : ∀ e ∈ base, e.x < 524288)
    (z : Nat → K) (ok : ZeroOnF (rawDelta (table (augment base physical) z)) [] xVars)
    (b : Block) (hb : b ∈ blocks.toList) (xs : List Algebra.Coord) (hx : xs.length = b.width)
    (inputs : ∀ i, i < xs.length → pairAt z (accStart+2*(b.offset+i)) = ((xs[i]?).getD (0,0,0)).2.2) :
    ((Algebra.coefficients xs).zipWith (· * ·)
      ((List.range b.addr.size).map (Algebra.readCell (pairAt z) b))).sum = Algebra.groupEval xs := by
  refine Algebra.read_group (pairAt z) b hb xs hx inputs ?_
  intro i _ hi ne
  exact product_rows base low physical (by rw [physical_check.1]; decide) z ok
    (rowOf b i) (physical_contains b hb i hi ne)
theorem restore_wiring (cols : Columns) (bound : ∀ i < 2^yVars, ∀ j ∈ cols i, j < 2^yVars)
    (Q : Program) (ly : Lay) (valid : ly.Ok Q)
    (low : ∀ e ∈ substitute cols (entsE Q ly), e.x < 524288) (z : Nat → K)
    (ok : ZeroOnF (rawDelta (table (augment (substitute cols (entsE Q ly)) physical) z)) [] xVars) :
    WiringRelE Q ly (Packed674.Compact.Matrix.restore cols (z ∘ redirect)) := by
  have original := original_rows _ low physical z ok
  apply wiringRelE_of_zeroOn Q ly valid
  rw [zeroOnF_nil] at original ⊢
  intro i hi
  have e := original i hi
  rw [rawDelta,base_table cols bound Q ly valid _ 0 i (by decide) hi,
    base_table cols bound Q ly valid _ 1 i (by decide) hi,
    base_table cols bound Q ly valid _ 2 i (by decide) hi] at e
  rw [← zeroGE_bits Q ly _ hi]
  simpa only [zeroGE,zfinE,vals3,List.getD_cons_zero,List.getD_cons_succ,mleXE_bits hi] using e
end
end Packed674.Columns14.Internal
end
section
namespace Packed674.Columns14.Internal.Algebra
open LeanVM.Parameters Lvm.E2V Lvm.E2T Lvm6.Ty Lvm.Typed Lvm.Loop Packed674.Shared
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
def pointOf (z : Nat → K) (b : Block) : List E2 :=
  (List.range b.width).map fun i => pairAt z (accStart+2*(b.offset+i))
def masks (z : Nat → K) : List Block → Weights
  | [] => fun _ => 1
  | d::ds => join d.width (readCell (pairAt z) d) (masks z ds)
def sizeOfBlocks (ds : List Block) : Nat := (ds.map Block.width).sum
def values (z : Nat → K) : List Block → List E2 → List E2 → List E2
  | [], _, _ => []
  | d::ds, b, p =>
    dot (coefficients (coords (pointOf z d) b (p.take d.width))) (readCell (pairAt z) d) ::
    values z ds (b.drop d.width) (p.drop d.width)
theorem point_size (z : Nat → K) (d : Block) : (pointOf z d).length = d.width := by
  simp [pointOf]
theorem flat_size (z : Nat → K) (ds : List Block) :
    (ds.flatMap (pointOf z)).length = sizeOfBlocks ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp [point_size,sizeOfBlocks] at *
theorem values_eq (z : Nat → K) (ds : List Block) (b p : List E2)
    (h : p.length = sizeOfBlocks ds) :
    (values z ds b p).prod = tensor (masks z ds) b p := by
  induction ds generalizing b p with
  | nil =>
    have : p = [] := List.eq_nil_of_length_eq_zero h
    simp [this,values,masks,tensor]
  | cons d ds ih =>
    change p.length = d.width + sizeOfBlocks ds at h
    have e : (p.take d.width).length = d.width := by simp [h]
    have t := tensor_join (p.take d.width) (p.drop d.width) b
      (readCell (pairAt z) d) (masks z ds)
    rw [e,List.take_append_drop] at t
    rw [values,List.prod_cons,masks,t,tensor_dot _ _ _ ((point_size z d).trans e.symm),
      ih _ _ (by rw [List.length_drop]; omega)]
theorem coord_at (a b p : List E2) (h : a.length = p.length) (i : Nat) (hi : i < a.length) :
    (((coords a b p)[i]?).getD (0,0,0)).2.2 = a[i] := by
  induction a generalizing b p i with
  | nil => simp at hi
  | cons x a ih =>
    cases p with
    | nil => simp at h
    | cons t p =>
      cases i with
      | zero => rfl
      | succ i =>
        simp only [coords,List.getElem?_cons_succ,List.getElem_cons_succ]
        exact ih b.tail p (by simpa using h) i (by simpa using hi)
theorem valid_block (base : List EntT) (low : ∀ e ∈ base, e.x < 524288)
    (z : Nat → K) (ok : ZeroOnF (rawDelta (table (augment base physical) z)) [] xVars)
    (d : Block) (hd : d ∈ blocks.toList) (p : List E2) (hp : p.length = d.width) :
    tensor (readCell (pairAt z) d) [] p = factor (pointOf z d) [] p := by
  have n := (point_size z d).trans hp.symm
  have correctD := physical_layout.2.2.1 d hd
  simp only [correct,Bool.and_eq_true,beq_iff_eq] at correctD
  have h := physical_group base low z ok d hd (coords (pointOf z d) [] p)
    ((coords_size _ _ _ n).trans hp) (by
      intro i hi
      have l : i < (pointOf z d).length := by rw [coords_size _ _ _ n,← n] at hi; exact hi
      rw [coord_at _ _ _ n i l]
      simp [pointOf])
  rw [← tensor_dot _ _ _ n,dot,(count _).1,coords_size _ _ _ n,hp,← correctD.1.1,h]
  exact coords_prod _ _ _
end
end Packed674.Columns14.Internal.Algebra
end
section
namespace Packed674.Columns14.Internal.Algebra
open LeanVM.Parameters Lvm.E2V Lvm.E2T Lvm6.Ty Lvm.Typed Lvm.Loop Packed674.Shared
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
theorem factor_append (a c x y : List E2) (h : x.length = a.length) :
    factor (a++c) [] (x++y) = factor a [] x * factor c [] y := by
  induction a generalizing x with
  | nil => simp [List.eq_nil_of_length_eq_zero h,factor]
  | cons u a ih =>
    cases x with
    | nil => simp at h
    | cons t x =>
      simp only [List.cons_append,factor,List.tail_nil,ih x (by simpa using h),mul_assoc]
variable (base : List EntT) (low : ∀ e ∈ base, e.x < 524288)
    (z : Nat → K) (ok : ZeroOnF (rawDelta (table (augment base physical) z)) [] xVars)
include low ok
theorem valid_phase (ds : List Block) (members : ∀ d ∈ ds, d ∈ blocks.toList)
    (p : List E2) (h : p.length = (ds.flatMap (pointOf z)).length) :
    tensor (masks z ds) [] p = factor (ds.flatMap (pointOf z)) [] p := by
  induction ds generalizing p with
  | nil =>
    have : p = [] := List.eq_nil_of_length_eq_zero h
    simp [this,tensor,factor,masks]
  | cons d ds ih =>
    rw [List.flatMap_cons,List.length_append,point_size] at h
    have e : (p.take d.width).length = d.width := by simp [h]
    have t := tensor_join (p.take d.width) (p.drop d.width) []
      (readCell (pairAt z) d) (masks z ds)
    rw [e,List.take_append_drop,List.drop_nil] at t
    have f := factor_append (pointOf z d) (ds.flatMap (pointOf z)) (p.take d.width)
      (p.drop d.width) (e.trans (point_size z d).symm)
    rw [List.take_append_drop] at f
    rw [masks,t,List.flatMap_cons,f,valid_block base low z ok d (members d List.mem_cons_self) _ e,
      ih (fun s hs => members s (List.mem_cons_of_mem _ hs)) _ (by rw [List.length_drop]; omega)]
def leftBlocks := blocks.toList.take 3
def rightBlocks := blocks.toList.drop 3
omit low ok in
theorem phase_sizes : sizeOfBlocks leftBlocks = 23 ∧ sizeOfBlocks rightBlocks = 21 := by
  rw [sizeOfBlocks,sizeOfBlocks,leftBlocks,rightBlocks,List.map_take,List.map_drop,physical_layout.1]
  decide
theorem genuine (F : List E2 → E2) (hF : Linear F) :
    functional 23 (masks z leftBlocks)
      (fun r => functional 21 (masks z rightBlocks) (fun u => F (r++u))) =
      F (blocks.toList.flatMap (pointOf z)) := by
  have l := valid_phase base low z ok leftBlocks (fun _ h => List.mem_of_mem_take h)
  have r := valid_phase base low z ok rightBlocks (fun _ h => List.mem_of_mem_drop h)
  have e := functional_exact _ _ l _ (conditional_linear F hF (masks z rightBlocks) 21)
  rw [flat_size,phase_sizes.1] at e
  rw [e]
  have h : Linear (fun u => F (leftBlocks.flatMap (pointOf z) ++ u)) := by
    intro pre post
    simpa only [List.append_assoc] using hF (leftBlocks.flatMap (pointOf z) ++ pre) post
  have f := functional_exact _ _ r _ h
  rw [flat_size,phase_sizes.2,← List.flatMap_append,leftBlocks,rightBlocks,List.take_append_drop] at f
  exact f
end
end Packed674.Columns14.Internal.Algebra
end
section
namespace Packed674.Columns14.Internal.Algebra
open LeanVM.Parameters Lvm.E2V Lvm.E2T
set_option autoImplicit false
noncomputable section
theorem arbitrary_endpoint (z : Nat → K) (x b d s : List E2)
    (hx : x.length = 23) (hs : s.length = 21) (F : List E2 → E2)
    (y last : E2) (groups : List E2)
    (agrees : groups = values z leftBlocks b x ++ values z rightBlocks d s)
    (lastEq : last = groups.prod * F (x++s) +
      (factor (bitsF 0 23) b x * factor (bitsF 0 21) d s) * y) :
    last = mixed 21 (masks z rightBlocks) d
      (fun t => tensor (masks z leftBlocks) b x * F (x++t))
      (factor (bitsF 0 23) b x * y) s := by
  rw [lastEq,agrees,List.prod_append,values_eq z leftBlocks b x (hx.trans phase_sizes.1.symm),
    values_eq z rightBlocks d s (hs.trans phase_sizes.2.symm),mixed]
  ring
end
end Packed674.Columns14.Internal.Algebra
end
section
namespace Packed674.Shared
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open Lvm.E2V Lvm6.KPack Lvm6.KBB Lvm.ASM Lvm.E2T Lvm6.K Lvm6.Ty Lvm.Typed Lvm.Loop
open Packed674.Compact.Matrix Lvm6.PhB Packed674.Columns14.Internal
open Packed674.Columns14.Internal.Algebra
open Packed674.Unified.Terminal
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000
attribute [local irreducible] liveCache liveLay program liveOk checkedData baseEntries blocks physical
noncomputable section
def opened (p : HiddenEnd) (z : Nat → K) (F : List E2 → E2) (y : E2) :=
  let x := p.point.take 23
  let b := p.weights.take 15
  let d := p.weights.drop 15
  p.groups = values z leftBlocks b x ++ values z rightBlocks d p.ry ∧
  p.last = p.groups.prod * F p.point +
    (Packed674.Columns14.Internal.Algebra.factor (bitsF 0 23) b x *
      Packed674.Columns14.Internal.Algebra.factor (bitsF 0 21) d p.ry) * y
variable {β : Type} [Finite β] {C : List Ev → Set β}
variable (z : β → ℕ → K) (F : β → List E2 → E2) (y : β → E2)
variable (linear : ∀ q, Linear (F q))
variable (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
omit [Finite β] in
theorem opened_end (p : HiddenEnd) (q : β) (hs : p.ry.length = 21)
    (h : opened p (z q) (F q) (y q)) :
    finalRelation (fun q => masks (z q) leftBlocks) (fun q => masks (z q) rightBlocks) F y p q := by
  intro x b d hx hb _ e f
  have tx : p.point.take 23 = x := by rw [e,← hx,List.take_left]
  have tb : p.weights.take 15 = b := by rw [f,← hb,List.take_left]
  have td : p.weights.drop 15 = d := by rw [f,← hb,List.drop_left]
  simp only [opened,tx,tb,td] at h
  exact arbitrary_endpoint (z q) x b d p.ry hx hs (F q) (y q) p.last p.groups h.1
    (by rw [← e]; exact h.2)
include hst hcard linear in
def stackSpec (valid : liveOk = true) (check : checkedData.1 = true)
    (col : β → ℕ → K) (Y : β → ℕ → ℕ → K) :
    Spec (hiddenJoined (augment baseEntries physical))
      (Doomed C fun q => RegionValidB 12 (col q) ∧ OutRel29 12 25 (col q) (Y q) ∧
        WiringRelE program liveLay (Packed674.Compact.Matrix.restore Packed674.Compact.columns (z q ∘ redirect)) ∧
        F q (blocks.toList.flatMap (pointOf (z q))) = y q ∧ R q)
      (fun p h => SpongeShapeB 12 p.sp ∧ p.ry.length = yVars ∧ p.groups.length = 6 ∧
        p.point.length = 44 ∧ p.weights.length = 30 ∧ p.point.drop 23 = p.ry ∧
        Doomed C (fun q => SpongeClaimsB 12 25 (col q) (Y q) p.sp ∧
          p.full = mleYE p.ry (embed (z q)) ∧ opened p (z q) (F q) (y q) ∧ R q) h) εS 0 0 := by
  have fit : Fits baseEntries := by
    rw [baseEntries]
    exact substitute_fit _ Packed674.Compact.columns_fit program liveLay (live_sound valid).1
  have low := base_low valid check
  refine (tableSpec _ (augment_fits fit) z (fun q => masks (z q) leftBlocks)
    (fun q => masks (z q) rightBlocks) F y linear hst hcard R col Y).mono ?_ ?_ le_rfl le_rfl le_rfl
  · intro _ hd q hq h
    have e := genuine baseEntries low (z q) h.2.2.1 (F q) (linear q)
    have w := restore_wiring _ Packed674.Compact.columns_fit program liveLay (live_sound valid).1
      (by unfold baseEntries at low; exact low) (z q) (by unfold baseEntries at h; exact h.2.2.1)
    exact hd q hq ⟨h.1,h.2.1,w,e.symm.trans h.2.2.2.1,h.2.2.2.2⟩
  · intro p _ h
    obtain ⟨sp,hr,hg,hp,hw,hy,hd⟩ := h
    exact ⟨sp,hr,hg,hp,hw,hy,Doomed.mono hd fun q hq =>
      ⟨hq.1,hq.2.1,opened_end z F y p q hr hq.2.2.1,hq.2.2.2⟩⟩
end
end Packed674.Shared
namespace Packed674.Shared
open Packed674.Columns14.Internal Packed674.Unified.Terminal Lvm6.V
attribute [local irreducible] liveCache liveLay program liveOk checkedData baseEntries blocks physical
theorem checked_rounds (valid : liveOk = true) :
    TwinF decodeEnd (hiddenJoined (augment baseEntries physical)) (rounds checkedMatrix) :=
  joined_eq (checkedMatrix_ok valid)
end Packed674.Shared
end
