import CompactColumns
import Lvm6VPhiChkG

namespace Packed674.Compact
open Lvm Lvm.E2V Lvm.Typed Lvm.Loop Lvm6 Lvm6.V LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 850000

abbrev Entry := FE2 × Nat

def replaceColumn (a : Entry) : List Entry :=
  (columns (a.2 / 4194304)).map fun j => (a.1,a.2 % 4194304 + 4194304*j)

def rows (q : Program) (ly : Lay) : Array Entry :=
  (rowsKG q ly).flatMap (fun e => (replaceColumn e).toArray)

def checkEntries (ka : Array Entry) (P : PT) : Bool :=
  let ks := ka.map (·.2)
  let ix := mkIx ka
  let st := P.foldG (stepK ks ix) ⟨true, ka.map (·.1), []⟩
  let sa := st.side.toArray
  P.okBG && st.ok && (zpassK ks ix st.D).all (· == 0) && (zpassF sa (mkIx sa) (sa.map (·.1))).all (· == 0)

theorem checkEntries_sound {ka : Array Entry} {P : PT} (h : checkEntries ka P = true) (pt : List FE2) :
    P.eval pt = sumL ka.toList (eqAtF pt) := by
  have hh : checkEntries ka P =
      (P.okB && P.ents.all (fun q => decide (q.2.1 < 4) && decide (q.2.2.1 < 2 ^ 20)) &&
        cancelChk ka (mkIx ka) (P.ents.map toIdx)) := by
    rw [← cancelChkF_eq]
    unfold checkEntries cancelChkF
    rw [PT.okBG_eq]
    dsimp only
    rw [PT.foldG_eq,foldl_stepK,zpassK_eq]
    simp only [Bool.true_and,Bool.and_assoc]
  rw [hh] at h
  simp only [Bool.and_eq_true] at h
  exact (eval_ents P h.1.1 h.1.2 pt).trans (cancelChk_sound h.2 _)

theorem row_sum (Q : Program) (lay : Lay) (f : EntT → FE2) :
    ((Ty.entsE Q lay).map f).sum = (((rowIs Q lay).flatMap (rowE Q lay)).map f).sum := by
  rw [Ty.entsE,entsT,List.filter_flatMap,sum_map_flatMap]
  rw [Lvm.Typed.KT.w_ents_rows Q lay (fun e => (((splitEnt e).filter fun e => decide (e.o < 4)).map f).sum)]
  rw [sum_map_flatMap,rowIs,sum_map_flatMap]
  refine congrArg List.sum (List.map_congr_left fun s _ => ?_)
  rw [List.map_map]
  refine congrArg List.sum (List.map_congr_left fun jf _ => ?_)
  simp only [Function.comp_apply,rowE,List.filter_flatMap,sum_map_flatMap]

theorem rows_value (Q : Program) (lay : Lay) (ok : lay.Ok Q) (pt : List FE2) :
    sumL (rows Q lay).toList (eqAtF pt) =
      sumL ((Matrix.substitute columns (Ty.entsE Q lay)).map keyE) (eqAtF pt) := by
  simp only [rows,Array.toList_flatMap,rowsKG_eq,rowsK_toList Q lay ok,
    sumL,List.flatMap_map,Matrix.substitute,List.map_map,sum_map_flatMap]
  rw [← sum_map_flatMap,← row_sum]
  refine congrArg List.sum (List.map_congr_left fun e he => ?_)
  obtain ⟨ho,hx,_⟩ := Ty.entsE_fit Q lay ok e he
  have div : Ty.EntT.idxE e / 4194304 = e.y := by unfold Ty.EntT.idxE; change e.x < 1048576 at hx; change (e.o + 4*(e.x+1048576*e.y))/4194304 = e.y; omega
  have rem : Ty.EntT.idxE e % 4194304 = e.o + 4*e.x := by unfold Ty.EntT.idxE; change e.x < 1048576 at hx; change (e.o + 4*(e.x+1048576*e.y))%4194304 = _; omega
  simp only [replaceColumn,keyE,div,rem,List.map_map]
  refine congrArg List.sum (List.map_congr_left fun j _ => ?_)
  simp only [Function.comp_apply]
  congr 2
  change _ = e.o + 4*(e.x+1048576*j)
  omega

end Packed674.Compact
