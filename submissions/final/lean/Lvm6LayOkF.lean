import LvmTypedLayout
import Std.Data.HashMap.Lemmas
set_option autoImplicit false
namespace Lvm.Typed
open Lvm.Loop
def grpX (xs:List XChunk):Std.HashMap ℕ (List XChunk) :=
  xs.foldr (fun c m ↦ m.insert c.blk (c :: m.getD c.blk [])) ∅
theorem grpX_getD (xs:List XChunk) (k:ℕ):(grpX xs).getD k []=xs.filter (·.blk == k):=by
  induction xs with
  | nil => simp [grpX]
  | cons c cs ih =>
    simp only [grpX,List.foldr_cons] at ih ⊢
    rw [Std.HashMap.getD_insert,List.filter_cons]
    by_cases h:c.blk=k
    · subst h
      simp [ih]
    · simp [h,ih]
def blocksOkF (nInK:ℕ) (G:ℕ→List XChunk):ℕ→ℕ→ℕ→List BLay→List Block→Bool
  | _,_,_,[],[] => true
  | b,sK,sE,B :: Bs,Bq :: Bqs =>
    B.dims == Bq.dims && B.stK == sK && B.stE == sE && B.twK == Bq.tw .K && B.twE == Bq.tw .E &&
      tplOk Bq.size nInK Bq.tpl B.cr B.srcK B.srcE 0 &&
      B.chK.all (chFits B.l .K) && B.chE.all (chFits B.l .E) &&
      chunksCover B.l (G b) 0 (nCon Bq) &&
      blocksOkF nInK G (b + 1) (sK + B.twK * Bq.size) (sE + B.twE * Bq.size) Bs Bqs
  | _,_,_,_,_ => false
theorem blocksOk_eq (nInK:ℕ) (xs:List XChunk) : ∀ (b sK sE:ℕ) (Bs:List BLay) (Bqs:List Block),
    blocksOk nInK xs b sK sE Bs Bqs=blocksOkF nInK (fun k ↦ xs.filter (·.blk == k)) b sK sE Bs Bqs
  | _,_,_,[],[] => rfl
  | b,sK,sE,B :: Bs,Bq :: Bqs => by
    rw [blocksOk,blocksOkF,blocksOk_eq nInK xs (b + 1) _ _ Bs Bqs]
  | _,_,_,[],_ :: _ => rfl
  | _,_,_,_ :: _,[] => rfl
def auxOkF (G:ℕ→List XChunk):ℕ→List ABlk→Bool
  | _,[] => true
  | k,A :: As =>
    A.rows.all (fun r ↦ r.ops.all fun e ↦ decide (e.1 < 4) && aopFits A.l e.2.1) &&
      chunksCover A.l (G k) 0 A.rows.length && auxOkF G (k + 1) As
theorem auxOk_eq (xs:List XChunk) : ∀ (k:ℕ) (As:List ABlk),
    auxOk xs k As=auxOkF (fun k ↦ xs.filter (·.blk == k)) k As
  | _,[] => rfl
  | k,A :: As => by rw [auxOk,auxOkF,auxOk_eq xs (k + 1) As]
namespace Lay
variable (lay:Lay)
def okBG (G:Std.HashMap ℕ (List XChunk)) (Q:Program):Bool :=
  lay.nInK == Q.nInK && lay.nInE == Q.nInE && lay.blocks.length == Q.blocks.length &&
    blocksOkF lay.nInK (fun k ↦ G.getD k []) 0 Q.nInK Q.nInE lay.blocks Q.blocks &&
    auxOkF (fun k ↦ G.getD k []) lay.blocks.length lay.aux &&
    xsSorted lay.xs && yregsSorted lay.yregs &&
    lay.inp.all dregFits && lay.dense.all dregFits && decide (lay.one < 2 ^ yVars) &&
    cstOk lay.cst lay.nInK lay.blocks Q.blocks
def okBF (Q:Program):Bool:=lay.okBG (grpX lay.xs) Q
theorem okBF_eq : @okBF = @okB:=by
  funext lay Q
  have hG:(fun k ↦ (grpX lay.xs).getD k [])=fun k ↦ lay.xs.filter (·.blk == k):=funext (grpX_getD lay.xs)
  simp only [okBF,okBG,okB,hG,← blocksOk_eq,← auxOk_eq]
end Lay
end Lvm.Typed
