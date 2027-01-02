import SharedCore
import AccumulatorAlgebra
import PrivateLayout
section
namespace Packed674.Shared
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (States inState)
open Lvm.E2V Lvm6.KPack Lvm6.KBB Lvm.ASM Lvm.E2T Lvm6.K Lvm6.Ty Lvm.Typed Lvm.Loop
open Lvm (FE2 FK)
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000
noncomputable section
def keep {β : Type} (C : List Ev → Set β) (R : β → Prop) (h : List Ev) : Set β :=
  {q | q ∈ C h ∧ R q}
variable {β : Type} [Finite β] {C : List Ev → Set β}
variable (Q : Program) (ly : Lay) (z : β → ℕ → FK)
variable (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1) (R : β → Prop)
omit [Finite β] in
include hst in
theorem keepStable : Stable (keep C R) := by
  intro h l hl
  unfold keep
  rw [hst h l hl]
include hcard in
theorem keepBound (h : List Ev) : (keep C R h).ncard ≤ 1 :=
  (Set.ncard_le_ncard (s := keep C R h) (t := C h) (fun _ hx => hx.1)).trans (hcard h)
structure GateOut where
  layer : KClaim E2
  endpoint : KClaim E2
  rx : List E2
  abc : List E2
def firstWeight (rzy rc : List E2) := linearTransposeF (mitmOutWt rzy rc)
def firstValue (r rzy rc : List E2) :=
  iotaSB 12 1 ⟨0, [], r, firstWeight rzy rc⟩
def gateStage (r tau rzy rc : List E2) : VerifierProgram GateOut :=
  block r 3 3 4 5 (firstValue r rzy rc) 0 >>= fun b =>
  VerifierProgram.require (b.1 ≠ 0) >>= fun _ =>
  e2Reads 3 >>= fun abc =>
  let x := b.2.1
  let u := b.2.2.1
  let rem := b.2.2.2 + b.1 * (eqPtPoly tau u * zfinE abc)
  sumcheckE2 gC4B rem 5 (List.replicate 4 none) >>= fun v =>
  let zy := u ++ v.1
  mitmTailB 12 (fun i => Wt9F (firstWeight rzy rc) i zy)
    (fun i => eqPtPoly rzy zy * eqAtF rc i) x (zy,v.2) >>= fun p =>
  pure ⟨p.1,p.2,x++u,abc⟩
theorem cancelTail (a b c : E2) (h : a + c = b) : a = b + c := by
  rw [← h,add_assoc,CharTwo.add_self_eq_zero,add_zero]
include hst hcard
open Classical in
def gateStageSpec (T S : β → States) (r tau rzy rc : List E2) (hr : r.length = 15)
    (ht : tau.length = 5) (hy : rzy.length = 9) :
    Spec (gateStage r tau rzy rc)
      (Doomed C fun q => firstValue r rzy rc =
          FPMitm (T q) (topXorRc (S q)) 12 (firstWeight rzy rc) rzy rc r [] ∧
        0 = gates Q ly z r tau q [] ∧ R q)
      (fun p h => ClaimShapeB 12 p.layer ∧ ClaimShapeB 12 p.endpoint ∧
        p.rx.length = xVars ∧ p.abc.length = 3 ∧
        Doomed C (fun q => ClaimTrueB (T q) 12 p.layer ∧ ClaimTrueB (S q) 12 p.endpoint ∧
          p.abc = vals3 Q ly (z q) p.rx ∧ R q) h) εS 0 0 := by
  let w := firstWeight rzy rc
  let U := fun q => topXorRc (S q)
  unfold gateStage
  refine ((topSpec Q ly z r tau (keepStable hst R) (keepBound hcard R)
      T U w rzy rc hr ht hy (firstValue r rzy rc)).mono
    (fun _ hd q hq h => hd q hq.1 ⟨h.1,h.2,hq.2⟩)
    (fun _ _ hp => hp) le_rfl le_rfl le_rfl).bind' fun b => ?_
  by_cases hx : b.2.1.length = 15
  · by_cases hu : b.2.2.1.length = 5
    · let x := b.2.1
      let u := b.2.2.1
      let A := fun q => b.2.2.2 = FXMitm (T q) (U q) 12 w rzy rc x u +
        b.1 * suffix (gates Q ly z r tau) tau x q u
      refine (Spec.require (Post := fun _ h => Doomed (keep C R) A h)
        (fun _ hp _ => hp.2.2)).bind' fun _ => ?_
      refine (e2ReadsSpec (T := 0) (keepStable hst R) A zero_le 2).bind' fun abc => ?_
      dsimp only
      by_cases ha : abc.length = 3
      · let B := fun q => abc = vals3 Q ly (z q) (x++u) ∧ R q
        let rem := b.2.2.2 + b.1 * (eqPtPoly tau u * zfinE abc)
        refine ((sumcheckGSpec (T := 0) hst hcard B
          (FXMitm_plainFamily T U 12 w rzy rc x) (count := 5) (by decide)
          (by decide) (g := gC4B) (by decide) errG_c4B 4 u rem (by rw [hu])).mono
          ?_ (fun _ _ hh => hh) le_rfl le_rfl le_rfl).bind' fun v => ?_
        · intro _ hp q hq good
          apply hp.2 q ⟨hq,good.2.2⟩
          unfold A
          rw [gate_finish Q ly z r tau hr ht q x u hx hu,← good.2.1]
          exact cancelTail _ _ _ good.1
        · by_cases hv : v.1.length = 4
          · have hz : (u++v.1).length = 9 := by rw [List.length_append,hu,hv]
            refine ((mitmTailSpec hst hcard B T S 12 (by decide) w rzy rc x hx
              (u++v.1,v.2) hz _ _ rfl rfl).mono ?_
              (fun _ _ hh => hh) le_rfl le_rfl le_rfl).bind' fun p => ?_
            · intro _ hp
              exact Doomed.mono hp.2 fun q h => ⟨by
                rw [FXMitm_full _ _ _ _ _ _ _ _ hz]; exact h.1,h.2⟩
            · refine (Spec.ret _).mono ?_ (fun _ _ hh => hh) le_rfl le_rfl le_rfl
              intro _ hp
              exact ⟨hp.1,hp.2.1,by change (x++u).length = _; rw [List.length_append,hx,hu],
                ha,hp.2.2⟩
          · exact Spec.dead.mono (fun _ hp => hv hp.1) (fun _ _ hh => hh) le_rfl le_rfl le_rfl
      · exact Spec.dead.mono (fun _ hp => ha hp.1) (fun _ _ hh => hh) le_rfl le_rfl le_rfl
    · exact Spec.dead.mono (fun _ hp => hu hp.2.1) (fun _ _ hh => hh) le_rfl le_rfl le_rfl
  · exact Spec.dead.mono (fun _ hp => hx (hp.1.trans hr)) (fun _ _ hh => hh) le_rfl le_rfl le_rfl
end
end Packed674.Shared
end
section
namespace Packed674.Columns14.Internal.Algebra
open LeanVM.Parameters Lvm.E2V Lvm.E2T Lvm6.Ty Lvm6.V
open Lvm.Typed Lvm.Loop Finset Packed674.Shared Lvm6.Inner4Ary.Ty2
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
theorem interpolate {g : E2 → E2} (h : PolyLEF 1 g) (a : E2) :
    (1+a)*g 0 + a*g 1 = g a := by
  obtain ⟨p,hp,e⟩ := h
  obtain ⟨l,r,hr⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one hp
  simp only [e,hr,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_X,mul_zero,zero_add,mul_one]
  rw [add_mul,one_mul,mul_add,add_assoc,add_comm (a*l),← add_assoc (a*r),
    CharTwo.add_self_eq_zero,zero_add,add_comm,mul_comm a l]
theorem interpolate_cube (G : List E2 → E2) (h : Linear G) (a : List E2) :
    mleYE a (fun i => G (bitsF i a.length)) = G a := by
  induction a generalizing G with
  | nil => simp [mleYE,bitsF]
  | cons x a ih =>
    have step (b : E2) : Linear (fun p => G (b::p)) :=
      fun pre post => h (b::pre) post
    have e := interpolate (h [] a) x
    change (1+x)*G (0::a) + x*G (1::a) = G (x::a) at e
    rw [← e,← ih _ (step 0),← ih _ (step 1)]
    simp only [mleYE,List.length_cons,sum_cube_succW,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eqAtF_succ,eqAtF_succ,bitsF_two_mul,bitsF_two_mul_add_one,
      ite_eq_right (by omega : ¬ 2*i%2 = 1),ite_eq_left (by omega : (2*i+1)%2 = 1),
      show 2*i/2 = i by omega,show (2*i+1)/2 = i by omega,mul_assoc,mul_assoc]
theorem start_value (a b : List E2) (G : List E2 → E2) (h : Linear G)
    (y : E2) (hb : b.length ≤ a.length) :
    eqCubeSumF b a.length (integrand a b G y) [] = wireScale b * (G a + y) := by
  rw [start a b G y hb,interpolate_cube G h]
theorem phi_linear (Q : Program) (ly : Lay) : Linear (PhiQE Q ly) := by
  intro pre post
  simp only [phiQE_eq_sum]
  exact polyLEF_listSumE 1 _ _ fun _ _ => PolyLEF.const_mul (polyLEF_eqAtF pre post _) _
theorem both_linear (P : Program) (p : Lay) (L : Program) (l : Lay) :
    Linear (phiBothE P p L l) := by
  intro pre post
  cases pre with
  | nil =>
    simp only [List.nil_append,phiBothE,List.getD_cons_zero,List.drop_succ_cons,List.drop_zero]
    exact (((PolyLEF.const 1 1).add PolyLEF.id).mul (PolyLEF.const 0 _)).add
      (PolyLEF.id.mul (PolyLEF.const 0 _))
  | cons s pre =>
    simp only [List.cons_append,phiBothE,List.getD_cons_zero,List.drop_succ_cons,List.drop_zero]
    exact ((phi_linear P p pre post).const_mul _).add ((phi_linear L l pre post).const_mul _)
theorem first_claim (a b : List E2) (P : Program) (p : Lay) (L : Program) (l : Lay)
    (u : E2) (ha : a.length = 44) (hb : b.length = 15) (nz : wireScale b ≠ 0) :
    eqCubeSumF b 23 (integrand (a.take 23) b
      (fun r => phiBothE P p L l (r ++ a.drop 23)) u) [] = 0 ↔
      phiBothE P p L l a = u := by
  have n : (a.take 23).length = 23 := by simp [ha]
  have h : Linear (fun r => phiBothE P p L l (r ++ a.drop 23)) := by
    intro pre post
    simpa only [List.append_assoc,List.cons_append] using
      both_linear P p L l pre (post ++ a.drop 23)
  have e := start_value (a.take 23) b _ h u (by omega)
  rw [n,List.take_append_drop] at e
  rw [e,mul_eq_zero,or_iff_right nz]
  constructor
  · intro eq
    exact (cancelTail _ _ _ eq).trans (zero_add _)
  · intro eq
    rw [eq,CharTwo.add_self_eq_zero]
theorem second_claim (a b r : List E2) (G : List E2 → E2) (h : Linear G)
    (u v : E2) (ha : a.length = 21) (hb : b.length = 15) :
    eqCubeSumF b 21 (integrand a b (fun t => v * G (r++t)) u) [] =
      wireScale b * (v * G (r++a) + u) := by
  have h' : Linear (fun t => v * G (r++t)) := by
    intro pre post
    simpa only [List.append_assoc] using (h (r++pre) post).const_mul v
  simpa only [ha] using start_value a b _ h' u (by omega)
end
end Packed674.Columns14.Internal.Algebra
end
section
namespace Packed674.Columns14.Internal.Algebra
open LeanVM.Parameters Lvm.E2V Lvm.E2T Lvm6.Ty Lvm6.V Packed674.Shared
set_option autoImplicit false
noncomputable section
abbrev Coord := E2 × E2 × E2
def coords : List E2 → List E2 → List E2 → List Coord
  | a::as, b, t::ts =>
      let f := forms b.head? t
      (f.1,f.2,a)::coords as b.tail ts
  | _,_,_ => []
def delta (q : List Coord) := (q.map Prod.fst).prod
theorem coords_prod (a b r : List E2) :
    eval (expand (coords a b r)) = factor a b r := by
  rw [expansion]
  induction a generalizing b r with
  | nil => simp [coords,factor]
  | cons x a ih =>
    cases r with
    | nil => simp [coords,factor]
    | cons t r => simp only [coords,factor,List.map_cons,List.prod_cons,ih]
theorem coords_delta (a b r : List E2) :
    delta (coords a b r) = factor (bitsF 0 a.length) b r := by
  induction a generalizing b r with
  | nil => simp [coords,delta,bitsF,factor]
  | cons x a ih =>
    cases r with
    | nil => simp [coords,delta,factor]
    | cons t r =>
      simp only [delta,coords,List.map_cons,List.prod_cons,List.length_cons,bitsF,
        factor,Nat.zero_mod, Nat.zero_div, ite_eq_right (by decide : ¬ (0:Nat) = 1),
        mul_zero,add_zero] at *
      rw [ih]
def groupEval (g : List Coord) := eval (expand g)
def partition : List Nat → List Coord → List (List Coord)
  | [], _ => []
  | n::ns, l => l.take n :: partition ns (l.drop n)
theorem partition_cover (ns : List Nat) (l : List Coord) (h : ns.sum = l.length) :
    (partition ns l).flatten = l ∧ (partition ns l).map List.length = ns := by
  induction ns generalizing l with
  | nil =>
    have : l = [] := List.eq_nil_of_length_eq_zero h.symm
    simp [partition,this]
  | cons n ns ih =>
    rw [List.sum_cons] at h
    obtain ⟨e,f⟩ := ih (l.drop n) (by rw [List.length_drop]; omega)
    simp only [partition,List.flatten_cons,e,List.take_append_drop,List.map_cons,
      List.length_take,min_eq_left (by omega : n ≤ l.length),f,and_self]
theorem coords_size (a b r : List E2) (h : a.length = r.length) :
    (coords a b r).length = r.length := by
  induction a generalizing b r with
  | nil => simp [coords,← h]
  | cons x a ih =>
    cases r with
    | nil => simp at h
    | cons t r => simp only [coords,List.length_cons,ih _ r (by simpa using h)]
theorem six_groups (a b r c d s : List E2)
    (ha : a.length = 23) (hr : r.length = 23) (hc : c.length = 21) (hs : s.length = 21) :
    let l := coords a b r ++ coords c d s
    let gs := partition [8,8,7,7,7,7] l
    gs.flatten = l ∧ gs.map List.length = [8,8,7,7,7,7] := by
  apply partition_cover
  rw [List.length_append,coords_size a b r (ha.trans hr.symm),
    coords_size c d s (hc.trans hs.symm),hr,hs]
  decide
theorem group_prod (gs : List (List Coord)) :
    (gs.map groupEval).prod = groupEval gs.flatten := by
  induction gs with
  | nil => simp [groupEval,expansion]
  | cons x gs ih =>
    rw [List.map_cons,List.prod_cons,ih,List.flatten_cons]
    simp only [groupEval,expansion,List.map_append,List.prod_append]
theorem carry (a b r c d : List E2) (G : List E2 → E2) (h : Linear G)
    (u : E2) (hc : c.length = 21) (hd : d.length = 15) :
    eqCubeSumF d 21 (integrand c d (fun t => factor a b r * G (r++t))
      (factor (bitsF 0 a.length) b r * u)) [] =
      wireScale d * integrand a b (fun t => G (t++c)) u r :=
  second_claim c d r G h _ _ hc hd
theorem endpoint (a b r c d s : List E2) (G : List E2 → E2) (u : E2)
    (gs : List (List Coord)) (groups : List E2) (last : E2)
    (cover : gs.flatten = coords a b r ++ coords c d s)
    (valid : groups = gs.map groupEval)
    (bound : last = groups.prod * G (r++s) + delta gs.flatten * u) :
    last = integrand c d (fun t => factor a b r * G (r++t))
      (factor (bitsF 0 a.length) b r * u) s := by
  rw [bound,valid,group_prod,cover]
  have prod (v w : List Coord) : groupEval (v++w) = groupEval v * groupEval w := by
    simp [groupEval,expansion]
  have zero (v w : List Coord) : delta (v++w) = delta v * delta w := by
    simp [delta]
  rw [prod,zero,coords_delta,coords_delta]
  simp only [groupEval,coords_prod,integrand]
  ring
end
end Packed674.Columns14.Internal.Algebra
end
section
namespace Packed674.Columns14.Internal.Algebra
open LeanVM.Parameters Lvm.E2V Lvm.E2T
set_option autoImplicit false
noncomputable section
def double (cs : List E2) (p : Coord) :=
  cs.map (· * p.1) ++ cs.map (· * p.2.1)
def coefficients (xs : List Coord) := xs.foldl double [1]
def products (xs : List Coord) :=
  xs.foldl (fun v p => v ++ v.map (· * p.2.2)) [1]
theorem coeff_order (xs : List Coord) :
    coefficients xs = (expand xs.reverse).map Prod.fst := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs p ih =>
    rw [coefficients,List.foldl_append,List.foldl_cons,List.foldl_nil,← coefficients,ih]
    simp [double,expand,List.map_map,Function.comp_def,mul_comm]
theorem product_order (xs : List Coord) :
    products xs = (expand xs.reverse).map Prod.snd := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs p ih =>
    unfold products at *
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,ih]
    simp [expand,List.map_map,Function.comp_def,mul_comm]
theorem dot_eval (v : List (E2 × E2)) :
    ((v.map Prod.fst).zipWith (· * ·) (v.map Prod.snd)).sum = eval v := by
  induction v with
  | nil => rfl
  | cons p v ih =>
    simp only [eval,List.map_cons,List.zipWith_cons_cons,List.sum_cons] at *
    rw [ih]
theorem dot_group (xs : List Coord) :
    ((coefficients xs).zipWith (· * ·) (products xs)).sum = groupEval xs := by
  rw [coeff_order,product_order,dot_eval,expansion,groupEval,expansion,
    List.map_reverse,List.prod_reverse]
theorem count (xs : List Coord) :
    (coefficients xs).length = 2^xs.length ∧ (products xs).length = 2^xs.length := by
  induction xs using List.reverseRecOn with
  | nil => simp [coefficients,products]
  | append_singleton xs p ih =>
    unfold coefficients products at *
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,double,List.length_append,
      List.length_map,ih.1,ih.2,List.length_singleton,pow_succ,mul_two,and_self]
end
end Packed674.Columns14.Internal.Algebra
end
section
namespace Packed674.Columns14.Internal.Algebra
open LeanVM.Parameters Lvm.E2V Lvm.E2T
set_option autoImplicit false
noncomputable section
def rest (m : Nat) := m &&& (m-1)
set_option maxHeartbeats 2400000 in
theorem rest_bound : ∀ i : Fin 256, 0 < i.val → rest i.val < i.val := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem rest_high : ∀ k : Fin 8, ∀ i : Fin (2^k.val),
    rest (2^k.val+i.val) = if i.val = 0 then 0 else 2^k.val+rest i.val := by decide +kernel
def atMask (xs : List Coord) (m : Nat) := (products xs).getD m 0
theorem lower (xs : List Coord) (p : Coord) (m : Nat) (h : m < 2^xs.length) :
    atMask (xs++[p]) m = atMask xs m := by
  have n := (count xs).2
  have e : products (xs++[p]) = products xs ++ (products xs).map (· * p.2.2) := by
    simp [products]
  simp [atMask,e,List.getD, List.getElem?_append_left (show m < (products xs).length by omega)]
theorem upper (xs : List Coord) (p : Coord) (m : Nat) (h : m < 2^xs.length) :
    atMask (xs++[p]) (2^xs.length+m) = atMask xs m * p.2.2 := by
  have n := (count xs).2
  have e : products (xs++[p]) = products xs ++ (products xs).map (· * p.2.2) := by
    simp [products]
  simp only [atMask,e,List.getD,List.getElem?_append_right (by omega :
    (products xs).length ≤ 2^xs.length+m), n, Nat.add_sub_cancel_left,List.getElem?_map,
    List.getElem?_eq_getElem (by omega : m < (products xs).length)]
  rfl
theorem empty_mask (xs : List Coord) : atMask xs 0 = 1 := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs p ih => rw [lower xs p 0 (by positivity),ih]
theorem singleton (xs : List Coord) (i : Nat) (h : i < xs.length) :
    atMask xs (2^i) = (xs[i]).2.2 := by
  induction xs using List.reverseRecOn with
  | nil => simp at h
  | append_singleton xs p ih =>
    simp only [List.length_append,List.length_singleton] at h
    by_cases hi : i < xs.length
    · rw [lower xs p _ (Nat.pow_lt_pow_right (by decide) hi),ih hi,List.getElem_append_left hi]
    · have eq : i = xs.length := by omega
      subst i
      simpa [empty_mask] using upper xs p 0 (by positivity)
theorem rest_lt (m : Nat) (hm : 0 < m) (h : m < 256) : rest m < m :=
  rest_bound ⟨m,h⟩ hm
theorem mask_step (xs : List Coord) (hx : xs.length ≤ 8) (m : Nat)
    (hm : 0 < m) (h : m < 2^xs.length) :
    atMask xs m = atMask xs (m-rest m) * atMask xs (rest m) := by
  induction xs using List.reverseRecOn generalizing m with
  | nil => simp at h; omega
  | append_singleton xs p ih =>
    simp only [List.length_append,List.length_singleton,pow_succ] at hx h
    have cap : 2^xs.length ≤ 256 :=
      Nat.pow_le_pow_right (by decide) (by omega : xs.length ≤ 8)
    by_cases small : m < 2^xs.length
    · have lt := rest_lt m hm (by omega)
      rw [lower xs p _ small,lower xs p _ (by omega),lower xs p _ (by omega)]
      exact ih (by omega) m hm small
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt small)
      have lo : j < 2^xs.length := by omega
      have e : rest (2^xs.length+j) = if j = 0 then 0 else 2^xs.length+rest j :=
        rest_high ⟨xs.length,by omega⟩ ⟨j,lo⟩
      by_cases hj : j = 0
      · rw [e,ite_eq_left hj,Nat.sub_zero,empty_mask,mul_one]
      · have lt := rest_lt j (by omega) (by omega)
        rw [e,ite_eq_right hj,Nat.add_sub_add_left,upper xs p j lo,
          lower xs p _ (by omega),upper xs p (rest j) (by omega),
          ih (by omega) j (by omega) lo,mul_assoc]
theorem committed (xs : List Coord) (hx : xs.length ≤ 8) (w : Nat → E2)
    (unit : w 0 = 1)
    (leaf : ∀ i, 0 < i → i < 2^xs.length → rest i = 0 → w i = atMask xs i)
    (row : ∀ i, 0 < i → i < 2^xs.length → rest i ≠ 0 → w i = w (i-rest i) * w (rest i))
    (m : Nat) (h : m < 2^xs.length) : w m = atMask xs m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm : m = 0
    · rw [hm,unit,empty_mask]
    have cap : 2^xs.length ≤ 256 := Nat.pow_le_pow_right (by decide) hx
    have lt := rest_lt m (by omega) (by omega)
    by_cases single : rest m = 0
    · exact leaf m (by omega) h single
    rw [row m (by omega) h single,ih _ (by omega) (by omega),ih (rest m) lt (by omega)]
    exact (mask_step xs hx m (by omega) h).symm
theorem low_bit : ∀ i : Fin 256, 0 < i.val → rest i.val = 0 →
    i.val = 2^(i.val &&& (i.val ^^^ (i.val-1))).log2 := by decide +kernel
theorem committed_group (xs : List Coord) (hx : xs.length ≤ 8) (w : Nat → E2)
    (unit : w 0 = 1)
    (leaf : ∀ i, i < xs.length → w (2^i) = ((xs[i]?).getD (0,0,0)).2.2)
    (row : ∀ i, 0 < i → i < 2^xs.length → rest i ≠ 0 → w i = w (i-rest i) * w (rest i)) :
    ((coefficients xs).zipWith (· * ·) ((List.range (2^xs.length)).map w)).sum =
      groupEval xs := by
  have cap : 2^xs.length ≤ 256 := Nat.pow_le_pow_right (by decide) hx
  have e : (List.range (2^xs.length)).map w = products xs := by
    apply List.ext_getElem
    · simp [count]
    intro i hi hj
    have h : i < 2^xs.length := by simpa using hi
    rw [List.getElem_map,List.getElem_range]
    refine (committed xs hx w unit ?_ row i h).trans ?_
    · intro m hm lim single
      let k := (m &&& (m ^^^ (m-1))).log2
      have eq : m = 2^k := low_bit ⟨m,by omega⟩ hm single
      have hk : k < xs.length := by
        by_contra! hle
        have := Nat.pow_le_pow_right (by decide : 0 < 2) hle
        omega
      rw [eq,leaf k hk,singleton xs k hk,List.getElem?_eq_getElem hk]
      rfl
    · simp [atMask,List.getD,hj]
  rw [e,dot_group]
end
end Packed674.Columns14.Internal.Algebra
end
section
namespace Packed674.Columns14.Internal
open LeanVM.Parameters Lvm.E2V Lvm.E2T
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000
def allocated (b : Block) : List Nat :=
  ((List.range b.addr.size).filter (fun m => Algebra.rest m != 0)).map (b.addr.getD · 0)
def correct (b : Block) : Bool :=
  b.addr.size == 2^b.width && b.addr.getD 0 1 == 0 &&
  (List.range b.width).all (fun i => b.addr.getD (2^i) 0 == accStart+2*(b.offset+i))
def sequential (b : Block) : List Nat :=
  (b.addr.toList.zipIdx.filter (fun x => Algebra.rest x.2 != 0)).map Prod.fst
theorem sequential_eq (b : Block) : sequential b = allocated b := by
  have eq : b.addr.toList.zipIdx =
      (List.range b.addr.size).map (fun i => (b.addr.getD i 0,i)) := by
    apply List.ext_getElem
    · simp
    · intro i h h'
      have hi : i < b.addr.size := by simpa using h
      simp [Array.getD_eq_getD_getElem?,hi]
  rw [sequential,eq,List.filter_map,List.map_map]
  rfl
def layout : Bool :=
  blocks.toList.map Block.width == widths &&
  blocks.toList.map Block.offset == [0,8,16,23,30,37] &&
  blocks.toList.all correct &&
  blocks.toList.flatMap sequential == (List.range 974).map (fun i => accStart+90+2*i)
theorem layout_checked : layout = true := by decide +kernel
end Packed674.Columns14.Internal
end
section
namespace Packed674.Columns14.Internal.Algebra
open LeanVM.Parameters Lvm.E2V Lvm.E2T
set_option autoImplicit false
noncomputable section
theorem physical_layout :
    blocks.toList.map Block.width = widths ∧
    blocks.toList.map Block.offset = [0,8,16,23,30,37] ∧
    (∀ b ∈ blocks.toList, correct b = true) ∧
    blocks.toList.flatMap allocated = (List.range 974).map (fun i => accStart+90+2*i) := by
  simpa only [layout,funext sequential_eq,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,and_assoc]
    using layout_checked
def readCell (w : Nat → E2) (b : Block) (m : Nat) :=
  if m = 0 then 1 else w (b.addr.getD m 0)
theorem read_group (w : Nat → E2) (b : Block) (hb : b ∈ blocks.toList)
    (xs : List Coord) (hx : xs.length = b.width)
    (inputs : ∀ i, i < xs.length → w (accStart+2*(b.offset+i)) = ((xs[i]?).getD (0,0,0)).2.2)
    (rows : ∀ i, 0 < i → i < b.addr.size → rest i ≠ 0 →
      w (b.addr.getD i 0) = w (b.addr.getD (i-rest i) 0) * w (b.addr.getD (rest i) 0)) :
    ((coefficients xs).zipWith (· * ·) ((List.range b.addr.size).map (readCell w b))).sum =
      groupEval xs := by
  have hw : b.width ∈ widths := physical_layout.1 ▸ List.mem_map_of_mem hb
  have bound : xs.length ≤ 8 := by
    simp [widths] at hw
    omega
  have ok := physical_layout.2.2.1 b hb
  simp only [correct,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range] at ok
  have n := ok.1.1.trans (congrArg (2^·) hx.symm)
  rw [n]
  refine committed_group xs bound _ rfl ?_ ?_
  · intro i hi
    rw [readCell,ite_eq_right (by positivity : ¬ (2:Nat)^i = 0),ok.2 i (by omega),inputs i hi]
  · intro i hi lim hr
    have cap : 2^xs.length ≤ 256 := Nat.pow_le_pow_right (by decide) bound
    have lt := rest_lt i hi (by omega)
    simp only [readCell,ite_eq_right (by omega : i ≠ 0),ite_eq_right hr,
      ite_eq_right (by omega : i-rest i ≠ 0)]
    exact rows i hi (by omega) hr
end
end Packed674.Columns14.Internal.Algebra
end
