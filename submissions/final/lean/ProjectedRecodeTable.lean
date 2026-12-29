import ProjectedRecodeData
import ProjectedGatherLoop
namespace ProjectedRow.Recode
open RecursionFast Quad.Tasks Quad.Tasks.Inner Quad.Tasks.Inner.Physical FFT
open SuffixCheckBridge.Matrix SuffixCheckBridge.Matrix.X
open Lvm6.ProjectedCode Lvm6.ProjectedCode.Outer
open scoped Classical
noncomputable section
set_option maxHeartbeats 160000
set_option maxRecDepth 1200
attribute [local irreducible] Fintype.card Finset.univ
theorem outer_at (x:VectorAt H 16) (j:Index) :
    atSite .first (fun i => embed (x i)) j.val=embed (Outer.parent.read j x):=by
  change transform (shifts beta 16) 16 (fun i => embed (x i))
    (curve.x (addr 22 j.val • Physical.base))=_
  rw [← position,← shifts_eq,Outer.value]
  exact transform_embed shifts16 16 x (point j)
theorem middle_at (x:VectorAt K 12) (j:Fin (2^20)) :
    atSite .middle x j.val=parameters.middle.read j x:=by
  change transform (shifts beta 12) 12 x (curve.x (addr 20 j.val • Physical.base))=_
  rw [← middle_site]
  exact (parent_value middleSites 12 (by decide) x j).symm
theorem outer_eval (ω:Raw) (j:Index) (x:VectorAt H 16) :
    (∑ i:Fin 25,(firstTap ω j).wt i *
      atSite .first (fun a => embed (x a)) ((firstTap ω j).index i)) =
    embed (rows Outer.parent.read (decode ω) j x):=by
  change (∑ i:Fin 25,bigWeight ω j i *
    atSite .first (fun a => embed (x a)) (ProjectedRow.next j i).val)=_
  rw [Fin.sum_univ_succ]
  simp only [bigWeight,Fin.cases_zero,Fin.cases_succ,one_mul,outer_at,rows,
    LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
    map_add,map_sum,map_mul]
  rfl
theorem middle_eval (b:Digest) (x:VectorAt K 12) :
    (∑ i:Fin 8,(midTap b).wt i * atSite .middle x ((midTap b).index i)) =
    middleRow parameters.middle val b x:=by
  change (∑ i:Fin 8,midWeight b i *
    atSite .middle x ((middleBlock val b).1 i).val)=_
  simp only [middle_at,midWeight,middleRow,row,LinearMap.sum_apply,
    LinearMap.smul_apply,smul_eq_mul]
end
end ProjectedRow.Recode
namespace ProjectedRow.Recode
open RecursionFast Lvm.X Lvm6
open Quad.Tasks Quad.Tasks.Inner Quad.Tasks.Inner.Physical
open SuffixCheckBridge.Matrix SuffixCheckBridge.Matrix.X
open ProjectedRow.Collect (length)
open ProjectedOuterRecovery
open ProjectedSetup (Both)
open scoped Classical
noncomputable section
set_option maxHeartbeats 160000
set_option maxRecDepth 1200
attribute [local irreducible] Fintype.card Finset.univ
theorem outer_inputs {t:Both} {Ω:Finset (Fin (length .first))} {M:Mem}
    (h:Delivery.outerSeeds Delivery.bigMap (ProjectedSetup.outer t) Ω M) :
    Gather.inputs (outerAnswers t) Ω M :=
  fun i hi => ⟨h i hi,rfl⟩
theorem middle_inputs {t:Both} {Ω:Finset (Fin (length .middle))} {M:Mem}
    (h:Delivery.middleSeeds Delivery.midMap (ProjectedSetup.middle t) Ω M) :
    Gather.inputs (middleAnswers t) Ω M :=
  fun i hi => ⟨h i hi,trivial⟩
theorem outerEntry_inj:Function.Injective outerEntry:=by
  intro x y h
  apply ProjectedPack.coord.injective
  funext l
  apply Lanes.convert.injective
  exact Subtype.ext (congrFun h l)
theorem middleEntry_inj:Function.Injective middleEntry:=by
  intro x y h
  apply ProjectedSwitch.coords.injective
  funext l
  exact Lanes.whole.injective (congrFun h l)
private theorem outer_linear (r:ProjectedCode.Rows H (2^22) (2^16))
    (m:ProjectedSwitch.Row) (j:Fin (length .first)) (l:Fin 4) :
    Physical.embed (r j (fun a => Lanes.convert (ProjectedPack.coord (m a) l))) =
      outerEntry (ProjectedPack.linear (Lanes.rebase r) m j) l:=by
  change _=Physical.embed (Lanes.convert (ProjectedPack.coord
    (ProjectedPack.linear (Lanes.rebase r) m j) l))
  rw [ProjectedPack.linear_eq]
  have hc:=ProjectedPack.coord.apply_symm_apply (fun b =>
    Lanes.rebase r j (fun a => ProjectedPack.coord (m a) b))
  refine Eq.trans ?_ (congrArg (fun x => Physical.embed (Lanes.convert x))
    (congrFun hc l).symm)
  exact congrArg Physical.embed (Lanes.rebase_apply r j
    (fun a => ProjectedPack.coord (m a) l)).symm
set_option maxHeartbeats 500000 in
theorem outer_table_at (t:Both) (m:ProjectedSwitch.Row) (j:Fin (length .first)) :
    Gather.table (outerAnswers t) (outerInput m) j =
      outerEntry (ProjectedPack.linear (ProjectedFront.Probe.code t) m j):=by
  funext l
  refine Eq.trans ?_ (outer_linear (ProjectedCode.Transport.outerRows (ProjectedSetup.outer t)) m j l)
  exact outer_eval (ProjectedSetup.outer t) j
    (fun a => Lanes.convert (ProjectedPack.coord (m a) l))
theorem middle_table_at (t:Both) (U:ProjectedTerminal.Reading) (j:Fin (length .middle)) :
    Gather.table (middleAnswers t) (middleInput U) j =
      middleEntry (ProjectedSwitch.linear (ProjectedActual.small t) (ProjectedSwitch.Last.message U) j):=by
  funext l
  change _=Lanes.whole (ProjectedSwitch.coords
    (ProjectedSwitch.linear (ProjectedActual.small t) (ProjectedSwitch.Last.message U) j) l)
  rw [ProjectedSwitch.linear_eq]
  have hc:=ProjectedSwitch.coords.apply_symm_apply (fun b =>
    ProjectedActual.small t j (fun a => ProjectedSwitch.coords (ProjectedSwitch.Last.message U a) b))
  refine Eq.trans ?_ (congrArg Lanes.whole (congrFun hc l).symm)
  let x:=fun a => ProjectedSwitch.coords (ProjectedSwitch.Last.message U a) l
  exact (middle_eval (ProjectedSetup.middle t j) (fun a => Lanes.whole (x a))).trans
    (ProjectedCode.Transport.converted (ProjectedSetup.middle t) j x).symm
end
end ProjectedRow.Recode
