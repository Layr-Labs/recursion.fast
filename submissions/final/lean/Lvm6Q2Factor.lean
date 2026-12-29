import Lvm6VTwTPhi
set_option autoImplicit false
namespace Lvm6.Q2
open LeanVM.Parameters Lvm Lvm.Typed Lvm.E2V Lvm.Loop
open Lvm6.Ty (entsE PhiQFE PhiQE)
def copyB (e:EntT):EntT:=⟨e.o,e.x + 2 ^ xVars,e.y + 2 ^ yVars,e.c⟩
def entsQ2 (es:List EntT):List EntT:=es ++ es.map copyB
def idxQ2 (e:EntT):ℕ:=e.o + 4 * (e.x + 2 ^ (xVars + 1) * e.y)
def PhiQ2FE (es:List EntT) (pt:List FE2):FE2 :=
  (entsQ2 es).foldr (fun e acc ↦ e.c * eqWT pt (idxQ2 e) + acc) 0
def PhiQ2E (Q:Program) (lay:Lay) (pt:List E2):E2 :=
  FE2.toE2 (PhiQ2FE (entsE Q lay) (pt.map ofE2))
def facQ2 {F:Type} [Field F] (tx ty:F):F:=(1 + tx) * (1 + ty) + tx * ty
def EntsIn (es:List EntT):Prop := ∀ e∈es,e.o < 4∧e.x < 2 ^ xVars∧e.y < 2 ^ yVars
section Alg
variable {F:Type} [Field F]
theorem eqAtF_split2 (a b:List F) {u:ℕ} (hu:u < 2 ^ a.length) (v:ℕ) :
    eqAtF (a ++ b) (u + 2 ^ a.length * v)=eqAtF a u * eqAtF b v:=by
  rw [eqAtF_append,eqAtF_mod a (u + _),Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hu,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt hu,zero_add]
theorem eqAtF_single (t:F) (b:ℕ) (hb:b < 2):eqAtF [t] b=if b=1 then t else 1 + t:=by
  interval_cases b <;> simp [eqAtF_succ]
theorem eqAtF_copy (κx ry:List F) (tx ty:F) (hκx:κx.length=22) (hry:ry.length=21)
    {o x y:ℕ} (ho:o < 4) (hx:x < 2 ^ 20) (hy:y < 2 ^ 21) (b:ℕ) (hb:b < 2) :
    eqAtF (κx ++ [tx] ++ ry ++ [ty]) (o + 4 * (x + 2 ^ 20 * b + 2 ^ 21 * (y + 2 ^ 21 * b))) =
      eqAtF (κx ++ ry) (o + 4 * (x + 2 ^ 20 * y)) * (eqAtF [tx] b * eqAtF [ty] b):=by
  have hu:o + 4 * x < 2 ^ κx.length:=by rw [hκx]; omega
  have e1:o + 4 * (x + 2 ^ 20 * b + 2 ^ 21 * (y + 2 ^ 21 * b)) =
      (o + 4 * x) + 2 ^ κx.length * (b + 2 ^ [tx].length * (y + 2 ^ ry.length * b)):=by
    rw [hκx,hry]; simp only [List.length_singleton]; ring
  have e2:o + 4 * (x + 2 ^ 20 * y)=(o + 4 * x) + 2 ^ κx.length * y:=by rw [hκx]; ring
  rw [e1,e2,List.append_assoc,List.append_assoc,eqAtF_split2 _ _ hu,eqAtF_split2 _ _ hu,
    eqAtF_split2 [tx] _ (by simpa using hb),eqAtF_split2 ry _ (by rw [hry]; exact hy)]
  ring
theorem copies_sum (tx ty:F):eqAtF [tx] 0 * eqAtF [ty] 0 + eqAtF [tx] 1 * eqAtF [ty] 1=facQ2 tx ty:=by
  simp [eqAtF_succ,facQ2]
theorem facQ2_char2 [CharP F 2] (tx ty:F):facQ2 tx ty=1 + tx + ty:=by
  unfold facQ2
  linear_combination (tx * ty) * CharTwo.two_eq_zero (R:=F)
end Alg
theorem eqWT_copyA (κx ry:List FE2) (tx ty:FE2) (hκx:κx.length=22) (hry:ry.length=21) (e:EntT)
    (he:e.o < 4∧e.x < 2 ^ xVars∧e.y < 2 ^ yVars) :
    eqWT (κx ++ [tx] ++ ry ++ [ty]) (idxQ2 e) =
      eqWT (κx ++ ry) (Lvm6.Ty.EntT.idxE e) * (eqAtF [tx] 0 * eqAtF [ty] 0):=by
  have e1:idxQ2 e=e.o + 4 * (e.x + 2 ^ 20 * 0 + 2 ^ 21 * (e.y + 2 ^ 21 * 0)):=by
    unfold idxQ2; simp only [xVars]; ring
  have e2:Lvm6.Ty.EntT.idxE e=e.o + 4 * (e.x + 2 ^ 20 * e.y):=by
    unfold Lvm6.Ty.EntT.idxE; simp only [xVars]
  rw [Lvm6.V.eqWT_eq,Lvm6.V.eqWT_eq,e1,e2,
    eqAtF_copy κx ry tx ty hκx hry he.1 he.2.1 he.2.2 0 (by norm_num)]
theorem eqWT_copyB (κx ry:List FE2) (tx ty:FE2) (hκx:κx.length=22) (hry:ry.length=21) (e:EntT)
    (he:e.o < 4∧e.x < 2 ^ xVars∧e.y < 2 ^ yVars) :
    eqWT (κx ++ [tx] ++ ry ++ [ty]) (idxQ2 (copyB e)) =
      eqWT (κx ++ ry) (Lvm6.Ty.EntT.idxE e) * (eqAtF [tx] 1 * eqAtF [ty] 1):=by
  have e1:idxQ2 (copyB e)=e.o + 4 * (e.x + 2 ^ 20 * 1 + 2 ^ 21 * (e.y + 2 ^ 21 * 1)):=by
    unfold idxQ2 copyB; simp only [xVars,yVars]; ring
  have e2:Lvm6.Ty.EntT.idxE e=e.o + 4 * (e.x + 2 ^ 20 * e.y):=by
    unfold Lvm6.Ty.EntT.idxE; simp only [xVars]
  rw [Lvm6.V.eqWT_eq,Lvm6.V.eqWT_eq,e1,e2,
    eqAtF_copy κx ry tx ty hκx hry he.1 he.2.1 he.2.2 1 (by norm_num)]
private theorem foldr_eq_sum {α:Type} (g:α→FE2) (l:List α) :
    l.foldr (fun e acc ↦ g e + acc) 0=(l.map g).sum:=by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]
theorem phiQ2_factor (es:List EntT) (hes:EntsIn es) (κx ry:List FE2) (tx ty:FE2)
    (hκx:κx.length=22) (hry:ry.length=21) :
    PhiQ2FE es (κx ++ [tx] ++ ry ++ [ty]) =
      facQ2 tx ty * es.foldr (fun e acc ↦ e.c * eqWT (κx ++ ry) (Lvm6.Ty.EntT.idxE e) + acc) 0:=by
  unfold PhiQ2FE entsQ2
  rw [foldr_eq_sum,foldr_eq_sum,List.map_append,List.sum_append,List.map_map]
  have hA:(es.map fun e ↦ e.c * eqWT (κx ++ [tx] ++ ry ++ [ty]) (idxQ2 e)).sum =
      (es.map fun e ↦ e.c * eqWT (κx ++ ry) (Lvm6.Ty.EntT.idxE e)).sum * (eqAtF [tx] 0 * eqAtF [ty] 0):=by
    rw [← List.sum_map_mul_right]
    refine congrArg List.sum (List.map_congr_left fun e he ↦ ?_)
    rw [eqWT_copyA κx ry tx ty hκx hry e (hes e he),mul_assoc]
  have hB:(es.map ((fun e ↦ e.c * eqWT (κx ++ [tx] ++ ry ++ [ty]) (idxQ2 e)) ∘ copyB)).sum =
      (es.map fun e ↦ e.c * eqWT (κx ++ ry) (Lvm6.Ty.EntT.idxE e)).sum * (eqAtF [tx] 1 * eqAtF [ty] 1):=by
    rw [← List.sum_map_mul_right]
    refine congrArg List.sum (List.map_congr_left fun e he ↦ ?_)
    simp only [Function.comp_apply]
    rw [show (copyB e).c=e.c from rfl,eqWT_copyB κx ry tx ty hκx hry e (hes e he),mul_assoc]
  rw [hA,hB,← mul_add,copies_sum,mul_comm]
theorem PhiQ2FE_factor (Q:Program) (lay:Lay) (hin:EntsIn (entsE Q lay)) (κx ry:List FE2) (tx ty:FE2)
    (hκx:κx.length=22) (hry:ry.length=21) :
    PhiQ2FE (entsE Q lay) (κx ++ [tx] ++ ry ++ [ty])=facQ2 tx ty * PhiQFE Q lay (κx ++ ry) :=
  phiQ2_factor _ hin κx ry tx ty hκx hry
theorem PhiQ2E_factor (Q:Program) (lay:Lay) (hin:EntsIn (entsE Q lay)) (κx ry:List E2) (tx ty:E2)
    (hκx:κx.length=22) (hry:ry.length=21) :
    PhiQ2E Q lay (κx ++ [tx] ++ ry ++ [ty])=facQ2 tx ty * PhiQE Q lay (κx ++ ry):=by
  unfold PhiQ2E PhiQE
  have hm:(κx ++ [tx] ++ ry ++ [ty]).map ofE2=κx.map ofE2 ++ [ofE2 tx] ++ ry.map ofE2 ++ [ofE2 ty]:=by
    simp
  have h:=PhiQ2FE_factor Q lay hin (κx.map ofE2) (ry.map ofE2) (ofE2 tx) (ofE2 ty) (by simp [hκx])
    (by simp [hry])
  have hr : ∀ y:E2,Lvm.FE2.toE2 (ofE2 y)=y:=fun y ↦ Lvm.FE2.toE2_ofE2 y
  rw [hm,h,List.map_append,← Lvm.FE2.ringEquivE2_apply,map_mul,Lvm.FE2.ringEquivE2_apply,
    Lvm.FE2.ringEquivE2_apply]
  congr 1
  unfold facQ2
  rw [← Lvm.FE2.ringEquivE2_apply,map_add,map_mul,map_mul,map_add,map_add,map_one,
    Lvm.FE2.ringEquivE2_apply,Lvm.FE2.ringEquivE2_apply,hr,hr]
theorem copyB_apart (e:EntT) (he:e.x < 2 ^ xVars∧e.y < 2 ^ yVars) :
    2 ^ xVars≤(copyB e).x∧(copyB e).x < 2 ^ (xVars + 1) ∧
      2 ^ yVars≤(copyB e).y∧(copyB e).y < 2 ^ (yVars + 1):=by
  simp only [copyB,xVars,yVars] at he ⊢; omega
end Lvm6.Q2
