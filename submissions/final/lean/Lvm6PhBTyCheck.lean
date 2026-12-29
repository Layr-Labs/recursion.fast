import Lvm6PhBTyZero
import Lvm6Q2Factor

-- Lvm6PhBTyWire.lean
section
set_option autoImplicit false
namespace Lvm6.PhB
open Lvm (FE2 FK)
open Lvm.Loop Lvm.Typed Lvm.E2V Lvm.E2T LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open Lvm6.Ty (gGamma gWire wBatchE wGE wBatchE_eq wGE_eq kE inOE colE colE_sum mleXE mleYE
  sum_slot_collapseE sum_k_collapseE sum_pos_collapseE sum_sel_filterE polyLEF_listSumE polyLEF_mleYE gamma_escapeE
  entsE entsE_fit selBitsE)
open Lvm6.Q2 (entsQ2 copyB)
open Finset
open scoped ENNReal
section ES
variable (es:List EntT) (xv:ℕ)
def cE (e:EntT):E2:=FE2.toE2 e.c
def valsES (zw:ℕ→E2) (rx:List E2) (k:ℕ):E2 :=
  (es.map fun e ↦ if inOE k e.o then eqAtF rx e.x * (cE e * zw e.y) else 0).sum
def vals3ES (zw:ℕ→E2) (rx:List E2):List E2:=[valsES es zw rx 0,valsES es zw rx 1,valsES es zw rx 2]
def matMleES (o:ℕ) (rxy:List E2):E2 :=
  ((es.filter fun e ↦ e.o == o).map fun e ↦ cE e * eqAtF rxy (e.x + 2 ^ xv * e.y)).sum
def wireMES (γ:E2) (rx pt:List E2):E2 :=
  (es.map fun e ↦ γ ^ kE e.o * (cE e * eqAtF (rx ++ pt) (e.x + 2 ^ xv * e.y))).sum
def wireGES (zw:ℕ→E2) (γ:E2) (rx pt:List E2):E2:=wireMES es xv γ rx pt * mleYE pt zw
theorem polyLEF_wireGES (zw:ℕ→E2) (γ:E2) (rx pre post:List E2) :
    PolyLEF 2 fun x ↦ wireGES es xv zw γ rx (pre ++ x :: post):=by
  refine PolyLEF.mul ?_ (polyLEF_mleYE pre post zw)
  refine polyLEF_listSumE 1 _ _ fun e _ ↦ PolyLEF.const_mul (PolyLEF.const_mul ?_ _) _
  have:=polyLEF_eqAtF (rx ++ pre) post (e.x + 2 ^ xv * e.y)
  simpa only [List.append_assoc] using this
theorem wire_nil_ES (zw:ℕ→E2) (γ:E2) (n:ℕ)
    (hfit : ∀ e∈es,e.o < 4∧e.x < 2 ^ xv∧e.y < 2 ^ n) {rx:List E2} (hrx:rx.length=xv) :
    tCubeSumF n (wireGES es xv zw γ rx) []=wBatchE γ (vals3ES es zw rx):=by
  have hy : ∀ e∈es,e.y < 2 ^ n:=fun e he ↦ (hfit e he).2.2
  have hb:wBatchE γ (vals3ES es zw rx) =
      (es.map fun e ↦ γ ^ kE e.o * (eqAtF rx e.x * (cE e * zw e.y))).sum:=by
    rw [wBatchE_eq,← sum_k_collapseE es (fun e he ↦ (hfit e he).1) γ]
    simp [vals3ES,valsES,Finset.sum_range_succ]
  rw [tCubeSumF_nil,hb]
  have hpt : ∀ u < 2 ^ n,∀ e∈es,
      eqAtF (rx ++ bitsF u n) (e.x + 2 ^ xv * e.y)=eqAtF rx e.x * (if e.y=u then 1 else 0) :=
    fun u hu e he ↦ by
      have hx:=(hfit e he).2.1
      rw [eqAtF_append,eqAtF_mod rx,hrx,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx,
        Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt hx,zero_add,eqAtF_bitsF_lt hu (hy e he)]
  have hmle : ∀ u < 2 ^ n,mleYE (bitsF u n) zw=zw u:=fun u hu ↦ by
    rw [mleYE,bitsF_length]
    exact sum_eqAtF_bitsF hu _
  have hu : ∀ u∈range (2 ^ n),wireGES es xv zw γ rx (bitsF u n) =
      (es.map fun e ↦ if e.y=u then γ ^ kE e.o * (eqAtF rx e.x * (cE e * zw e.y)) else 0).sum:=fun u hu ↦ by
    have hu':=Finset.mem_range.mp hu
    rw [wireGES,wireMES,hmle u hu',← List.sum_map_mul_right]
    refine congrArg List.sum (List.map_congr_left fun e he ↦ ?_)
    rw [hpt u hu' e he]
    split_ifs with h
    · rw [h]; ring
    · ring
  rw [Finset.sum_congr rfl hu]
  exact sum_pos_collapseE es EntT.y (2 ^ n) hy _
theorem wireMES_vs (hes : ∀ e∈es,e.o < 4) (γ:E2) (rx ry vs:List E2)
    (hV : ∀ o < 4,vs.getD o 0=matMleES es xv o (rx ++ ry)):wireMES es xv γ rx ry=wGE γ vs:=by
  rw [wGE_eq,Finset.sum_congr rfl fun o ho ↦ by
    rw [hV o (by simpa [selBitsE] using Finset.mem_range.mp ho)]]
  simp only [matMleES]
  rw [sum_sel_filterE (fun o ↦ γ ^ kE o) _ _ hes]
  rfl
end ES
def z2 (zz:ℕ→ℕ→FK) (y:ℕ):FK:=zz (y / 2 ^ yVars) (y % 2 ^ yVars)
theorem entsQ2_fit (Q:Program) (lay:Lay) (hlay:lay.Ok Q) :
    ∀ e∈entsQ2 (entsE Q lay),e.o < 4∧e.x < 2 ^ xVars2∧e.y < 2 ^ (yVars + 1):=by
  intro e he
  rcases List.mem_append.mp he with he | he
  · have:=entsE_fit Q lay hlay e he
    refine ⟨this.1,?_,?_⟩
    · have:=this.2.1; rw [xVars2,pow_succ]; omega
    · have:=this.2.2; rw [pow_succ]; omega
  · obtain ⟨e₀,he₀,rfl⟩:=List.mem_map.mp he
    have:=entsE_fit Q lay hlay e₀ he₀
    refine ⟨this.1,?_,?_⟩
    · have hx:=this.2.1
      show e₀.x + 2 ^ xVars < 2 ^ (xVars + 1)
      exact lt_of_lt_of_eq (Nat.add_lt_add_right hx _) (by rw [← mul_two,← pow_succ])
    · have hy:=this.2.2
      show e₀.y + 2 ^ yVars < 2 ^ (yVars + 1)
      exact lt_of_lt_of_eq (Nat.add_lt_add_right hy _) (by rw [← mul_two,← pow_succ])
theorem valsES_Q2 (Q:Program) (lay:Lay) (hlay:lay.Ok Q) (zz:ℕ→ℕ→FK) {k:ℕ} (hk:k < 3)
    (rx:List E2) (hrx:rx.length=xVars2) :
    valsES (entsQ2 (entsE Q lay)) (Ty.zwE (z2 zz)) rx k=mleXE rx (colQ2 Q lay zz k):=by
  have hfit:=entsE_fit Q lay hlay
  have hp:0 < 2 ^ yVars:=Nat.two_pow_pos _
  have hpx:0 < 2 ^ xVars:=Nat.two_pow_pos _
  have hR:mleXE rx (colQ2 Q lay zz k) =
      (∑ x∈range (2 ^ xVars),eqAtF rx x * colE Q lay (zz 0) k x) +
        ∑ x∈range (2 ^ xVars),eqAtF rx (x + 2 ^ xVars) * colE Q lay (zz 1) k x:=by
    rw [mleXE,hrx,xVars2,pow_succ,mul_two,Finset.sum_range_add]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun x hx ↦ ?_) (Finset.sum_congr rfl fun x hx ↦ ?_)
    · have hx':=Finset.mem_range.mp hx
      rw [colQ2,Nat.div_eq_of_lt hx',Nat.mod_eq_of_lt hx']
    · have hx':=Finset.mem_range.mp hx
      rw [colQ2,add_comm (2 ^ xVars) x,Nat.add_div_right _ hpx,Nat.div_eq_of_lt hx',zero_add,
        Nat.add_mod_right,Nat.mod_eq_of_lt hx']
  have hcol : ∀ (t:ℕ) (w:ℕ→E2),∑ x∈range (2 ^ xVars),w x * colE Q lay (zz t) k x =
      ((entsE Q lay).map fun e ↦ if inOE k e.o then w e.x * (cE e * Ty.zwE (zz t) e.y) else 0).sum:=by
    intro t w
    rw [← sum_slot_collapseE (entsE Q lay) (2 ^ xVars) (fun e he ↦ (hfit e he).2.1) (fun e ↦ inOE k e.o) w]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [colE_sum Q lay (zz t) hk x]; rfl
  rw [hR,hcol 0 (fun x ↦ eqAtF rx x),hcol 1 (fun x ↦ eqAtF rx (x + 2 ^ xVars))]
  unfold valsES entsQ2
  rw [List.map_append,List.sum_append,List.map_map]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine congrArg List.sum (List.map_congr_left fun e he ↦ ?_)
    have hy:=(hfit e he).2.2
    simp only [Ty.zwE,z2,Nat.div_eq_of_lt hy,Nat.mod_eq_of_lt hy]
  · refine congrArg List.sum (List.map_congr_left fun e he ↦ ?_)
    have hy:=(hfit e he).2.2
    simp only [Function.comp_apply,copyB,cE,Ty.zwE,z2]
    rw [Nat.add_div_right _ hp,Nat.div_eq_of_lt hy,zero_add,Nat.add_mod_right,Nat.mod_eq_of_lt hy]
    try rfl
theorem vals3ES_Q2 (Q:Program) (lay:Lay) (hlay:lay.Ok Q) (zz:ℕ→ℕ→FK) (rx:List E2)
    (hrx:rx.length=xVars2) :
    vals3ES (entsQ2 (entsE Q lay)) (Ty.zwE (z2 zz)) rx=vals3Q2 Q lay zz rx:=by
  simp only [vals3ES,vals3Q2,valsES_Q2 Q lay hlay zz (by norm_num:0 < 3) rx hrx,
    valsES_Q2 Q lay hlay zz (by norm_num:1 < 3) rx hrx,valsES_Q2 Q lay hlay zz (by norm_num:2 < 3) rx hrx]
def zComb (zz:ℕ→ℕ→FK) (tx:E2) (y:ℕ):E2 :=
  eqAtF [tx] 0 * Ty.zwE (zz 0) y + eqAtF [tx] 1 * Ty.zwE (zz 1) y
private theorem list_sum_map_add {α:Type} (l:List α) (f g:α→E2) :
    (l.map fun e ↦ f e + g e).sum=(l.map f).sum + (l.map g).sum:=by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons,List.sum_cons,ih]; ring
theorem valsES_Q2_comb (Q:Program) (lay:Lay) (hlay:lay.Ok Q) (zz:ℕ→ℕ→FK) {k:ℕ} (hk:k < 3)
    (rx:List E2) (tx:E2) (hrx:rx.length=xVars) :
    valsES (entsE Q lay) (zComb zz tx) rx k=mleXE (rx ++ [tx]) (colQ2 Q lay zz k):=by
  rw [← valsES_Q2 Q lay hlay zz hk (rx ++ [tx]) (by simp [hrx,xVars2])]
  have hfit:=entsE_fit Q lay hlay
  have hp:0 < 2 ^ yVars:=Nat.two_pow_pos _
  unfold valsES entsQ2
  rw [List.map_append,List.sum_append,List.map_map,← list_sum_map_add]
  refine congrArg List.sum (List.map_congr_left fun e he ↦ ?_)
  have hf:=hfit e he
  have h0:eqAtF (rx ++ [tx]) e.x=eqAtF rx e.x * eqAtF [tx] 0:=by
    have h:=Lvm6.Q2.eqAtF_split2 rx [tx] (by rw [hrx]; exact hf.2.1) 0
    simpa only [mul_zero,add_zero] using h
  have h1:eqAtF (rx ++ [tx]) (e.x + 2 ^ xVars)=eqAtF rx e.x * eqAtF [tx] 1:=by
    have h:=Lvm6.Q2.eqAtF_split2 rx [tx] (by rw [hrx]; exact hf.2.1) 1
    simpa only [hrx,mul_one] using h
  have hz0:Ty.zwE (z2 zz) e.y=Ty.zwE (zz 0) e.y:=by
    simp only [Ty.zwE,z2,Nat.div_eq_of_lt hf.2.2,Nat.mod_eq_of_lt hf.2.2]
  have hz1:Ty.zwE (z2 zz) (e.y + 2 ^ yVars)=Ty.zwE (zz 1) e.y:=by
    simp only [Ty.zwE,z2,Nat.add_div_right _ hp,Nat.div_eq_of_lt hf.2.2,zero_add,
      Nat.add_mod_right,Nat.mod_eq_of_lt hf.2.2]
  simp only [Function.comp_apply,copyB,cE,zComb]
  by_cases ho:inOE k e.o
  · simp only [ho,↓reduceIte,h0,h1,hz0,hz1]; ring
  · simp only [ho,↓reduceIte,add_zero]
theorem vals3ES_Q2_comb (Q:Program) (lay:Lay) (hlay:lay.Ok Q) (zz:ℕ→ℕ→FK)
    (rx:List E2) (tx:E2) (hrx:rx.length=xVars) :
    vals3ES (entsE Q lay) (zComb zz tx) rx=vals3Q2 Q lay zz (rx ++ [tx]):=by
  simp only [vals3ES,vals3Q2,valsES_Q2_comb Q lay hlay zz (by norm_num:0 < 3) rx tx hrx,
    valsES_Q2_comb Q lay hlay zz (by norm_num:1 < 3) rx tx hrx,
    valsES_Q2_comb Q lay hlay zz (by norm_num:2 < 3) rx tx hrx]
end Lvm6.PhB
end

-- Lvm6PhBTyCheck.lean
section
set_option autoImplicit false
namespace Lvm6.PhB
open Lvm (FE2 FK)
open Lvm.Loop Lvm.Typed Lvm.E2V LeanVM.Parameters
open Lvm6.Ty (mleYE wGE matMleE entsE entsE_fit)
open Lvm6.Q2 (entsQ2 copyB facQ2 copies_sum eqAtF_split2)
open Finset
theorem eqAtF_copyXY (rx ry:List E2) (tx ty:E2) (hrx:rx.length=xVars) (hry:ry.length=yVars)
    {x y:ℕ} (hx:x < 2 ^ xVars) (hy:y < 2 ^ yVars) (b:ℕ) (hb:b < 2) :
    eqAtF (rx ++ [tx] ++ (ry ++ [ty])) (x + 2 ^ xVars * b + 2 ^ xVars2 * (y + 2 ^ yVars * b)) =
      eqAtF (rx ++ ry) (x + 2 ^ xVars * y) * (eqAtF [tx] b * eqAtF [ty] b):=by
  have hx':x < 2 ^ rx.length:=by rw [hrx]; exact hx
  have e1:x + 2 ^ xVars * b + 2 ^ xVars2 * (y + 2 ^ yVars * b) =
      x + 2 ^ rx.length * (b + 2 ^ [tx].length * (y + 2 ^ ry.length * b)):=by
    rw [hrx,hry,xVars2,pow_succ]; simp only [List.length_singleton]; ring
  rw [e1,List.append_assoc,eqAtF_split2 _ _ hx',eqAtF_split2 [tx] _ (by simpa using hb),
    eqAtF_split2 ry _ (by rw [hry]; exact hy),← hrx,eqAtF_split2 _ _ hx']
  ring
theorem matMleES_Q2 (Q:Program) (lay:Lay) (hlay:lay.Ok Q) (o:ℕ) (rx ry:List E2) (tx ty:E2)
    (hrx:rx.length=xVars) (hry:ry.length=yVars) :
    matMleES (entsQ2 (entsE Q lay)) xVars2 o (rx ++ [tx] ++ (ry ++ [ty])) =
      facQ2 tx ty * matMleE Q lay o (rx ++ ry):=by
  have hfit:=entsE_fit Q lay hlay
  unfold matMleES matMleE entsQ2
  rw [List.filter_append,List.map_append,List.sum_append,← copies_sum,add_mul,← List.sum_map_mul_left,
    ← List.sum_map_mul_left]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine congrArg List.sum (List.map_congr_left fun e he ↦ ?_)
    have hf:=hfit e (List.mem_filter.mp he).1
    have h:=eqAtF_copyXY rx ry tx ty hrx hry hf.2.1 hf.2.2 0 (by norm_num)
    simp only [mul_zero,add_zero] at h
    rw [h,cE]; ring
  · rw [List.filter_map,List.map_map]
    refine congrArg List.sum (List.map_congr_left fun e he ↦ ?_)
    have hf:=hfit e (List.mem_filter.mp he).1
    have h:=eqAtF_copyXY rx ry tx ty hrx hry hf.2.1 hf.2.2 1 (by norm_num)
    simp only [mul_one] at h
    simp only [Function.comp_apply,copyB,cE]
    rw [h]; ring
theorem mleYE_Q2 (zz:ℕ→ℕ→FK) (ry:List E2) (ty:E2) (hry:ry.length=yVars) :
    mleYE (ry ++ [ty]) (Ty.zwE (z2 zz)) =
      eqAtF [ty] 0 * mleYE ry (Ty.zwE (zz 0)) + eqAtF [ty] 1 * mleYE ry (Ty.zwE (zz 1)):=by
  have hp:0 < 2 ^ yVars:=Nat.two_pow_pos _
  unfold mleYE
  rw [List.length_append,List.length_singleton,hry,pow_succ,mul_two,Finset.sum_range_add,
    Finset.mul_sum,Finset.mul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun y hy ↦ ?_) (Finset.sum_congr rfl fun y hy ↦ ?_)
  · have hy':=Finset.mem_range.mp hy
    have h:=eqAtF_split2 ry [ty] (by rw [hry]; exact hy') 0
    rw [mul_zero,add_zero] at h
    rw [h]
    simp only [Ty.zwE,z2,Nat.div_eq_of_lt hy',Nat.mod_eq_of_lt hy']
    ring
  · have hy':=Finset.mem_range.mp hy
    have h:=eqAtF_split2 ry [ty] (by rw [hry]; exact hy') 1
    rw [mul_one,hry] at h
    rw [add_comm (2 ^ yVars) y,h]
    simp only [Ty.zwE,z2]
    rw [Nat.add_div_right _ hp,Nat.div_eq_of_lt hy',zero_add,Nat.add_mod_right,Nat.mod_eq_of_lt hy']
    ring
theorem wireCheckQ2 (Q:Program) (lay:Lay) (hlay:lay.Ok Q) (zz:ℕ→ℕ→FK) (γ:E2) (rx ry vs:List E2)
    (tx ty:E2) (hry:ry.length=yVars)
    (hV : ∀ o < 4,vs.getD o 0=matMleES (entsQ2 (entsE Q lay)) xVars2 o (rx ++ [tx] ++ (ry ++ [ty]))) :
    wireGES (entsQ2 (entsE Q lay)) xVars2 (Ty.zwE (z2 zz)) γ (rx ++ [tx]) (ry ++ [ty]) =
      wGE γ vs * (eqAtF [ty] 0 * mleYE ry (Ty.zwE (zz 0)) + eqAtF [ty] 1 * mleYE ry (Ty.zwE (zz 1))):=by
  rw [wireGES,wireMES_vs _ _ (fun e he ↦ (entsQ2_fit Q lay hlay e he).1) γ _ _ vs hV,mleYE_Q2 zz ry ty hry]
def phiG4E (Q:Program) (lay:Lay) (γ:E2) (rxy:List E2):E2 :=
  Ty.PhiQE Q lay ([0,0] ++ rxy) + γ * Ty.PhiQE Q lay ([1,0] ++ rxy) +
    (γ * γ) * (Ty.PhiQE Q lay ([0,1] ++ rxy) + Ty.PhiQE Q lay ([1,1] ++ rxy))
private theorem phiQE_sel (Q:Program) (lay:Lay) (rxy:List E2) (a0 a1:E2) (w0:ℕ) (hw0:w0 < 4)
    (hw : ∀ w < 4,eqAtF [a0,a1] w=if w=w0 then 1 else 0) :
    Ty.PhiQE Q lay ([a0,a1] ++ rxy)=matMleE Q lay w0 rxy:=by
  have hphi:Ty.PhiQE Q lay ([a0,a1] ++ rxy) =
      ∑ w∈range (2 ^ Ty.selBitsE),eqAtF [a0,a1] w * matMleE Q lay w rxy:=by
    simp only [matMleE]
    rw [Ty.sum_sel_filterE (eqAtF [a0,a1]) _ _ (Ty.entsE_o Q lay),Ty.phiQE_eq_sum]
    refine congrArg List.sum (List.map_congr_left fun e he ↦ ?_)
    have ho:=Ty.entsE_o Q lay e he
    rw [eqAtF_append,eqAtF_mod [a0,a1],List.length_cons,List.length_singleton,Lvm6.Ty.EntT.idxE,
      show (e.o + 4 * (e.x + 2 ^ xVars * e.y)) % 2 ^ (1 + 1)=e.o by omega,
      show (e.o + 4 * (e.x + 2 ^ xVars * e.y)) / 2 ^ (1 + 1)=e.x + 2 ^ xVars * e.y by omega]
    ring
  rw [hphi,show 2 ^ Ty.selBitsE=4 from rfl,Finset.sum_eq_single w0]
  · rw [hw w0 hw0,if_pos rfl,one_mul]
  · intro w hwr hne
    rw [hw w (Finset.mem_range.mp hwr),if_neg hne,zero_mul]
  · intro h; exact absurd (Finset.mem_range.mpr hw0) h
theorem wireMES_eq_phiG4E (Q:Program) (lay:Lay) (γ:E2) (rx ry:List E2) :
    wireMES (entsE Q lay) xVars γ rx ry=phiG4E Q lay γ (rx ++ ry):=by
  have h2e:(1:E2) + 1=0:=by decide
  have h0:Ty.PhiQE Q lay ([0,0] ++ (rx ++ ry))=matMleE Q lay 0 (rx ++ ry) :=
    phiQE_sel Q lay (rx ++ ry) 0 0 0 (by decide) fun w hw ↦ by interval_cases w <;> simp [eqAtF_succ,eqAtF_nil]
  have h1:Ty.PhiQE Q lay ([1,0] ++ (rx ++ ry))=matMleE Q lay 1 (rx ++ ry) :=
    phiQE_sel Q lay (rx ++ ry) 1 0 1 (by decide) fun w hw ↦ by interval_cases w <;> simp [eqAtF_succ,eqAtF_nil,h2e]
  have h2:Ty.PhiQE Q lay ([0,1] ++ (rx ++ ry))=matMleE Q lay 2 (rx ++ ry) :=
    phiQE_sel Q lay (rx ++ ry) 0 1 2 (by decide) fun w hw ↦ by interval_cases w <;> simp [eqAtF_succ,eqAtF_nil,h2e]
  have h3:Ty.PhiQE Q lay ([1,1] ++ (rx ++ ry))=matMleE Q lay 3 (rx ++ ry) :=
    phiQE_sel Q lay (rx ++ ry) 1 1 3 (by decide) fun w hw ↦ by interval_cases w <;> simp [eqAtF_succ,eqAtF_nil,h2e]
  unfold phiG4E
  rw [h0,h1,h2,h3]
  have hsum:matMleE Q lay 0 (rx ++ ry) + γ * matMleE Q lay 1 (rx ++ ry) +
      (γ * γ) * (matMleE Q lay 2 (rx ++ ry) + matMleE Q lay 3 (rx ++ ry)) =
      ∑ w∈range (2 ^ Ty.selBitsE),γ ^ Ty.kE w * matMleE Q lay w (rx ++ ry):=by
    rw [show 2 ^ Ty.selBitsE=4 from rfl]
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,Ty.kE]
    norm_num
    ring
  rw [hsum]
  simp only [matMleE]
  rw [Ty.sum_sel_filterE (fun o ↦ γ ^ Ty.kE o) _ _ (Ty.entsE_o Q lay)]
  rfl
theorem mleYE_zComb (zz:ℕ→ℕ→FK) (tx:E2) (ry:List E2) :
    mleYE ry (zComb zz tx) =
      eqAtF [tx] 0 * mleYE ry (Ty.zwE (zz 0)) + eqAtF [tx] 1 * mleYE ry (Ty.zwE (zz 1)):=by
  unfold mleYE zComb
  simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring) (Finset.sum_congr rfl fun _ _ ↦ by ring)
theorem wireCheckQ21 (Q:Program) (lay:Lay) (zz:ℕ→ℕ→FK) (γ:E2) (rx ry:List E2) (tx:E2) :
    wireGES (entsE Q lay) xVars (zComb zz tx) γ rx ry =
      phiG4E Q lay γ (rx ++ ry) *
        (eqAtF [tx] 0 * mleYE ry (Ty.zwE (zz 0)) + eqAtF [tx] 1 * mleYE ry (Ty.zwE (zz 1))):=by
  rw [wireGES,wireMES_eq_phiG4E,mleYE_zComb]
end Lvm6.PhB
end
