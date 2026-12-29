import Lvm6Ride
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import WeightedRoot

-- WeightedFamily.lean
section
set_option autoImplicit false
namespace WeightedFamily
open Lvm.E2V
variable {F:Type} [Field F]
def scale (a b t:F):F:=a + (b-a)*t
def basis (a b i j k t:F):F :=
    ((i-j)*(i-k))⁻¹ * ((b*t - j*scale a b t)*(b*t - k*scale a b t))
def interp (a b c t y₀ y₁ yc:F):F :=
  basis a b 0 1 c t * y₀ + basis a b 1 0 c t * y₁ + basis a b c 0 1 t * yc
theorem lin_degree (a b j:F) :
    PolyLEF 1 (fun t ↦ b*t - j*scale a b t) :=
  (PolyLEF.affine (-(j*a)) (b-j*(b-a))).congr fun t ↦ by unfold scale; ring
theorem basis_degree (a b i j k:F):PolyLEF 2 (basis a b i j k) :=
  ((lin_degree a b j).mul (lin_degree a b k)).const_mul _
theorem interp_degree (a b c y₀ y₁ yc:F) :
    PolyLEF 2 fun t ↦ interp a b c t y₀ y₁ yc :=
  ((((basis_degree a b 0 1 c).const_mul y₀).add
    ((basis_degree a b 1 0 c).const_mul y₁)).add
    ((basis_degree a b c 0 1).const_mul yc)).congr fun t ↦ by unfold interp; ring
theorem quadratic_form {f:F→F} (h:PolyLEF 2 f) :
    ∃ c₀ c₁ c₂,∀ t,f t=c₀ + c₁*t + c₂*t^2:=by
  obtain ⟨p,hp,hf⟩:=h
  refine ⟨p.coeff 0,p.coeff 1,p.coeff 2,fun t ↦ ?_⟩
  have he:=congrArg (Polynomial.eval t) (p.as_sum_range_C_mul_X_pow' (n:=3) (by omega))
  rw [hf,he]
  simp [Finset.sum_range_succ]
theorem interp_draw {f:F→F} (hf:PolyLEF 2 f) (a b c t:F)
    (hc:c≠0) (hc1:c≠1) (hD:scale a b t≠0) :
    interp a b c t (f 0) (f 1) (f c)=(scale a b t)^2 * f (b*t/scale a b t):=by
  obtain ⟨c₀,c₁,c₂,he⟩:=quadratic_form hf
  have h1c:(1:F) - c≠0:=sub_ne_zero.mpr hc1.symm
  have hc1':c - 1≠0:=sub_ne_zero.mpr hc1
  simp only [interp,basis,he]
  field_simp
  ring
theorem interp_zero (a b c v₀ v₁ vc:F) (hc:c≠0) :
    interp a b c 0 v₀ v₁ vc=a^2*v₀:=by
  simp [interp,basis,scale]
  left
  field_simp [hc]
theorem interp_one (a b c v₀ v₁ vc:F) (hc1:c≠1) :
    interp a b c 1 v₀ v₁ vc=b^2*v₁:=by
  simp [interp,basis,scale]
  left
  field_simp [sub_ne_zero.mpr hc1.symm]
def tensor (c:F):List (F × F)→(List F→F)→List F→F
  | [],f,_ => f []
  | _ :: _,_,[] => 0
  | (a,b) :: ps,f,t :: ts =>
    interp a b c t (tensor c ps (fun u ↦ f (0::u)) ts)
      (tensor c ps (fun u ↦ f (1::u)) ts) (tensor c ps (fun u ↦ f (c::u)) ts)
theorem tensor_degree (c:F) (ps:List (F × F)) (f:List F→F) (pre post:List F) :
    PolyLEF 2 fun x ↦ tensor c ps f (pre ++ x :: post):=by
  induction ps generalizing f pre with
  | nil => exact PolyLEF.const _ _
  | cons p ps ih =>
    obtain ⟨a,b⟩:=p
    cases pre with
    | nil => exact interp_degree _ _ _ _ _ _
    | cons t ts =>
      exact (((ih (fun u ↦ f (0::u)) ts).const_mul _).add
        ((ih (fun u ↦ f (1::u)) ts).const_mul _)).add
        ((ih (fun u ↦ f (c::u)) ts).const_mul _)
theorem tensor_family {β:Type} (c:F) (ps:List (F × F)) (G:β→List F→F) :
    PlainFamilyF (fun q acc ↦ Lvm.E2T.tCubeSumF ps.length (tensor c ps (G q)) acc) 2 ps.length :=
  Lvm.E2T.tCubeSumF_plainFamily _ _ _ (fun q pre post ↦ tensor_degree c ps (G q) pre post)
def coordinates [DecidableEq F]:List (F × F)→List F→Option (F × List F)
  | [],[] => some (1,[])
  | (a,b) :: ps,t :: ts =>
    let d:=scale a b t
    if d=0 then none else (coordinates ps ts).map (fun (k,u) ↦ (d^2 * k,(b*t/d)::u))
  | _,_ => none
theorem tensor_eval [DecidableEq F] (c:F) (hc:c≠0) (hc1:c≠1) (ps:List (F × F))
    (f:List F→F) (hf : ∀ pre post,PolyLEF 2 fun x ↦ f (pre ++ x::post))
    (ts u:List F) (k:F) (h:coordinates ps ts=some (k,u)) :
    tensor c ps f ts=k * f u:=by
  induction ps generalizing f ts k u with
  | nil =>
    cases ts <;> simp [coordinates] at h
    obtain ⟨rfl,rfl⟩:=h
    simp [tensor]
  | cons p ps ih =>
    obtain ⟨a,b⟩:=p
    cases ts with
    | nil => simp [coordinates] at h
    | cons t ts =>
      simp only [coordinates] at h
      split at h
      · contradiction
      rename_i hd
      cases hrest:coordinates ps ts with
      | none => simp [hrest] at h
      | some val =>
        obtain ⟨k',u'⟩:=val
        simp [hrest] at h
        obtain ⟨rfl,rfl⟩:=h
        have hchild (i:F):tensor c ps (fun v ↦ f (i::v)) ts=k' * f (i::u') :=
          ih (fun v ↦ f (i :: v)) (fun pre post ↦ hf (i :: pre) post) ts u' k' hrest
        simp only [tensor,hchild]
        have hr:=interp_draw (f:=fun x ↦ k' * f (x :: u'))
          ((hf [] u').const_mul k') a b c t hc hc1 hd
        exact hr.trans (mul_assoc _ _ _).symm
end WeightedFamily
end

-- WeightedStartingSum.lean
section
set_option autoImplicit false
namespace WeightedFamily
open LeanVM.Parameters Lvm.E2V Lvm.E2T Lvm6.Ride
theorem tensor_bits {F:Type} [Field F] (root:F→F × F)
    (hzero : ∀ z,(root z).1 ^ 2=1 + z) (hone : ∀ z,(root z).2 ^ 2=z)
    (c:F) (hc:c≠0) (hc1:c≠1) (z:List F) (f:List F→F) (i:ℕ) :
    tensor c (z.map root) f (bitsF i z.length)=eqAtF z i * f (bitsF i z.length):=by
  induction z generalizing i f with
  | nil => simp [tensor,bitsF,eqAtF]
  | cons x xs ih =>
    simp only [List.length_cons,bitsF,List.map_cons,eqAtF]
    by_cases h:i % 2=1
    · simp only [if_pos h,tensor,interp_one _ _ _ _ _ _ hc1,hone]
      rw [ih,mul_assoc]
    · simp only [if_neg h,tensor,interp_zero _ _ _ _ _ _ hc,hzero]
      rw [ih,mul_assoc]
def rootPair (z:E2):E2 × E2:=(sqrtE2 (1 + z),sqrtE2 z)
theorem rootPair_left (z:E2):(rootPair z).1 ^ 2=1 + z :=
  sqrtE2_sq (1 + z)
theorem rootPair_right (z:E2):(rootPair z).2 ^ 2=z :=
  sqrtE2_sq z
def weightedSum (c:E2) (z:List E2) (f:List E2→E2) (acc:List E2):E2 :=
  tCubeSumF z.length (tensor c (z.map rootPair) f) acc
theorem weightedSum_nil (c:E2) (hc:c≠0) (hc1:c≠1)
    (z:List E2) (f:List E2→E2) :
    weightedSum c z f []=tCubeSumF z.length (fun p ↦ eqEvalF z p * f p) []:=by
  rw [weightedSum,tCubeSumF_nil,tCubeSumF_nil]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [eqEvalF_bitsF,tensor_bits rootPair rootPair_left rootPair_right c hc hc1]
theorem weightedSum_family {β:Type} (c:E2) (z:List E2) (f:β→List E2→E2) :
    PlainFamilyF (fun q acc ↦ weightedSum c z (f q) acc) 2 z.length:=by
  simpa only [weightedSum,List.length_map] using tensor_family c (z.map rootPair) f
theorem zero_start {β:Type} (rd:Rider β) (c:E2) (hc:c≠0) (hc1:c≠1)
    (p z x:List E2) (hp:p.length=16) (hz:z.length=5) (hx:x.length=16) (q:β) :
    rd.zEq (p ++ z) q x=weightedSum c z (fun u ↦ rd.G q (x ++ u)) []:=by
  rw [weightedSum_nil c hc hc1,hz,rd.zEq_bridge p z x hp hz hx]
  rfl
theorem tree_start {β:Type} (leaf:β→ℕ→E2) (c:E2) (hc:c≠0) (hc1:c≠1)
    (z:List E2) (hz:z.length < 7) (q:β) :
    weightedSum c z (fun p ↦ Tree.mle (leaf q) (z.length+1) (p ++ [0]) *
      Tree.mle (leaf q) (z.length+1) (p ++ [1])) []=Tree.mle (leaf q) z.length z:=by
  rw [weightedSum_nil c hc hc1]
  exact Tree.pl_nil leaf hz rfl q
def third:E2:=⟨0,1⟩
theorem third_ne_zero:third≠0:=fun h ↦
  one_ne_zero (show (1:K)=0 from congrArg (fun x:E2 ↦ x.im) h)
theorem third_ne_one:third≠1:=fun h ↦
  one_ne_zero (show (1:K)=0 from congrArg (fun x:E2 ↦ x.im) h)
abbrev warp (z s:List E2):=coordinates (z.map rootPair) s
theorem coordinates_lengths {F:Type} [DecidableEq F] [Field F] (ps:List (F × F)) (ts u:List F)
    (k:F) (hr:coordinates ps ts=some (k,u)) :
    ts.length=ps.length∧u.length=ps.length:=by
  induction ps generalizing ts k u with
  | nil =>
    cases ts <;> simp [coordinates] at hr
    obtain ⟨rfl,rfl⟩:=hr
    simp
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    cases ts with
    | nil => simp [coordinates] at hr
    | cons t ts =>
      simp only [coordinates] at hr
      split at hr
      · contradiction
      cases hrest:coordinates ps ts with
      | none => simp [hrest] at hr
      | some val =>
        obtain ⟨k',u'⟩:=val
        simp [hrest] at hr
        obtain ⟨rfl,rfl⟩:=hr
        obtain ⟨h1,h2⟩:=ih ts u' k' hrest
        simp [h1,h2]
theorem warp_lengths {z s u:List E2} {k:E2} (h:warp z s=some (k,u)) :
    s.length=z.length∧u.length=z.length:=by
  simpa only [List.length_map] using coordinates_lengths (z.map rootPair) s u k h
def zRound {β:Type} (rd:Rider β) (z x:List E2) (q:β) :=
  weightedSum third z (fun u ↦ rd.G q (x ++ u))
theorem zRound_full {β:Type} (rd:Rider β) (z x s u:List E2) (k:E2) (q:β)
    (hx:x.length=16) (hz:z.length=5) (h:warp z s=some (k,u)) :
    zRound rd z x q s=k * Lvm6.Ty.zfinE (rd.vals q (x ++ u)):=by
  have hl:=warp_lengths h
  unfold zRound weightedSum
  rw [tCubeSumF_full _ _ hl.1,
      tensor_eval third third_ne_zero third_ne_one (z.map rootPair) _ _ s u k h,
      rd.fin q (x ++ u) (by simp [hx,hl.2,hz])]
  intro pre post
  exact (rd.hG q (x ++ pre) post).congr fun t ↦ by rw [List.append_assoc]
def treeRound {β:Type} (leaf:β→ℕ→E2) (d:ℕ) (z:List E2) (q:β) :=
  weightedSum third z (fun p ↦ Tree.mle (leaf q) (d+1) (p ++ [0]) *
    Tree.mle (leaf q) (d+1) (p ++ [1]))
theorem treeRound_full {β:Type} (leaf:β→ℕ→E2) (d:ℕ) (z s u:List E2)
    (k:E2) (q:β) (h:warp z s=some (k,u)) :
    treeRound leaf d z q s =
      k * (Tree.mle (leaf q) (d+1) (u ++ [0]) * Tree.mle (leaf q) (d+1) (u ++ [1])):=by
  unfold treeRound weightedSum
  rw [tCubeSumF_full _ _ (warp_lengths h).1]
  apply tensor_eval third third_ne_zero third_ne_one _ _ _ s u k h
  intro pre post
  exact ((Tree.mle_affine (leaf q) (d+1) pre (post ++ [0])).mul
    (Tree.mle_affine (leaf q) (d+1) pre (post ++ [1]))).congr fun t ↦ by
      simp only [List.append_assoc,List.cons_append]
end WeightedFamily
end

-- WeightedBoundary.lean
section
set_option autoImplicit false
namespace WeightedFamily
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front Lvm.E2V Lvm6.Ride
open scoped ENNReal
variable {β:Type} {C:List Ev→Set β} [Finite β] {L₀:ℕ} {εmax T:ℝ≥0∞}
theorem split_terminal (leaf:β→ℕ→E2) (k:ℕ) (z s u:List E2) (q:β) {scale:E2}
    (hw:warp z s=some (scale,u)) {t0 t1 m V rest:E2}
    (h0:t0=Tree.mle (leaf q) (k + 1) (u ++ [0]))
    (h1:t0 + t1=Tree.mle (leaf q) (k + 1) (u ++ [0]) + Tree.mle (leaf q) (k + 1) (u ++ [1]))
    (hV:V + m * (scale * (t0*t1))=rest):V=rest + m * treeRound leaf k z q s:=by
  have ht1:=add_left_cancel (h0 ▸ h1)
  rw [treeRound_full leaf k z s u scale q hw,← h0,← ht1]
  exact split_add hV.symm
def treeEndW (m:E2) (z s:List E2) (V:E2):VerifierProgram (E2 × List E2 × E2) :=
  match warp z s with
  | none => VerifierProgram.fail
  | some (scale,u) =>
    e2Reads 2 >>= fun t ↦ e2Sample gC1 >>= fun ρ' ↦ e2Sample gC1 >>= fun σ ↦
    pure (V + m * (scale * (t.getD 0 0 * t.getD 1 0)) + σ * ((1 + ρ') * t.getD 0 0 + ρ' * t.getD 1 0),
    u ++ [ρ'],σ)
def treeLastW (m:E2) (z s:List E2) (V:E2):VerifierProgram (E2 × List E2 × E2) :=
  match warp z s with
  | none => VerifierProgram.fail
  | some (scale,u) =>
    e2Reads 2 >>= fun t ↦ e2Sample gC1 >>= fun ρ' ↦
    pure (V + m * (scale * (t.getD 0 0 * t.getD 1 0)),u ++ [ρ'],
    (1 + ρ') * t.getD 0 0 + ρ' * t.getD 1 0)
noncomputable def treeEndWSpec (hst:Stable C) (hcard : ∀ h,(C h).ncard≤L₀) (m:E2) (z s:List E2)
    (V:E2) (leaf:β→ℕ→E2) (k:ℕ) (hs:s.length=k) (Rest:β→E2) (R:β→Prop)
    (he:(L₀:ℝ≥0∞) * errG gC1 1 + T≤εmax) :
    Spec (treeEndW m z s V)
      (Doomed C (fun q ↦ V=Rest q + m * treeRound leaf k z q s∧R q))
      (fun res h ↦ res.2.1.length=k + 1 ∧
        Doomed C (fun q ↦ res.1=Rest q + res.2.2 * Tree.mle (leaf q) (k + 1) res.2.1∧R q) h) εmax 0 T:=by
  have he0:(L₀:ℝ≥0∞) * errG gC1 1 + 0≤εmax:=(add_le_add le_rfl zero_le).trans he
  unfold treeEndW
  cases hw:warp z s with
  | none => exact Spec.fail
  | some value =>
   rcases value with ⟨scale,u⟩
   have hu:u.length=k:=(warp_lengths hw).2.trans ((warp_lengths hw).1.symm.trans hs)
   refine (e2ReadsSpec (T:=0) hst _ zero_le 1).bind' fun t ↦ ?_
   refine ((joinSpec (T:=0) hst hcard (g:=gC1) (by norm_num) (t.getD 0 0) (t.getD 0 0 + t.getD 1 0)
       (fun q ↦ Tree.mle (leaf q) (k + 1) (u ++ [0]))
       (fun q ↦ Tree.mle (leaf q) (k + 1) (u ++ [0]) + Tree.mle (leaf q) (k + 1) (u ++ [1]))
       (fun q ↦ V + m * (scale * (t.getD 0 0 * t.getD 1 0))=Rest q∧R q) he0).mono
     (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨h0,h1,hV,hR⟩ ↦ ⟨split_terminal leaf k z s u q hw h0 h1 hV,hR⟩)
     (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun ρ' ↦ ?_
   refine ((joinSpec (T:=T) hst hcard (g:=gC1) (by norm_num)
       (V + m * (scale * (t.getD 0 0 * t.getD 1 0))) ((1 + ρ') * t.getD 0 0 + ρ' * t.getD 1 0)
       Rest (fun q ↦ Tree.mle (leaf q) (k + 1) (u ++ [ρ'])) R he).mono
     (fun _ hd ↦ Doomed.mono hd fun q ⟨ha,hb,hR⟩ ↦ ⟨Tree.line_join (leaf q) (k + 1) u hb,ha,hR⟩)
     (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun σ ↦ ?_
   exact (Spec.ret _).mono (fun _ hd ↦ ⟨by simp [hu],hd⟩) (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
noncomputable def treeLastWSpec (hst:Stable C) (hcard : ∀ h,(C h).ncard≤L₀) (m:E2) (z s:List E2)
    (V:E2) (leaf:β→ℕ→E2) (k:ℕ) (hs:s.length=k) (Rest:β→E2) (R:β→Prop)
    (he:(L₀:ℝ≥0∞) * errG gC1 1 + T≤εmax) :
    Spec (treeLastW m z s V)
      (Doomed C (fun q ↦ V=Rest q + m * treeRound leaf k z q s∧R q))
      (fun res h ↦ res.2.1.length=k + 1 ∧
        Doomed C (fun q ↦ res.1=Rest q∧res.2.2=Tree.mle (leaf q) (k + 1) res.2.1∧R q) h) εmax 0 T:=by
  unfold treeLastW
  cases hw:warp z s with
  | none => exact Spec.fail
  | some value =>
   rcases value with ⟨scale,u⟩
   have hu:u.length=k:=(warp_lengths hw).2.trans ((warp_lengths hw).1.symm.trans hs)
   refine (e2ReadsSpec (T:=0) hst _ zero_le 1).bind' fun t ↦ ?_
   refine ((joinSpec (T:=T) hst hcard (g:=gC1) (by norm_num) (t.getD 0 0) (t.getD 0 0 + t.getD 1 0)
       (fun q ↦ Tree.mle (leaf q) (k + 1) (u ++ [0]))
       (fun q ↦ Tree.mle (leaf q) (k + 1) (u ++ [0]) + Tree.mle (leaf q) (k + 1) (u ++ [1]))
       (fun q ↦ V + m * (scale * (t.getD 0 0 * t.getD 1 0))=Rest q∧R q) he).mono
     (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨h0,h1,hV,hR⟩ ↦ ⟨split_terminal leaf k z s u q hw h0 h1 hV,hR⟩)
     (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl).bind' fun ρ' ↦ ?_
   exact (Spec.ret _).mono
     (fun _ hd ↦ ⟨by simp [hu],Doomed.mono hd fun q ⟨hV,hl,hR⟩ ↦
       ⟨Tree.line_join (leaf q) (k + 1) u hl,hV,hR⟩⟩)
     (fun _ _ hh ↦ hh) le_rfl le_rfl le_rfl
section Follow
open Lvm6 (Item Op opsOf opsOf_append)
open Lvm6.QK (FollowsQ)
variable (L:List Lvm6.V.Lev)
theorem fq_treeEndW (m:E2) (z s:List E2) (V:E2) :
    FollowsQ (fun r:E2 × List E2 × E2 ↦ r.2.1.length=z.length + 1) (treeEndW m z s V)
      (opsOf L treeEndItems):=by
  unfold treeEndW
  cases hw:warp z s with
  | none => trivial
  | some val =>
    obtain ⟨k,u⟩:=val
    unfold treeEndItems
    simp only [opsOf_append]
    exact FollowsQ.bind (Lvm6.QK.fq_e2Reads L 2) fun t _ ↦ FollowsQ.bind (Lvm6.QK.fq_e2Sample L _ 1) fun ρ' _ ↦
      (Lvm6.QK.fq_e2Sample L _ 1).bind_ret fun σ _ ↦ by simp [(warp_lengths hw).2]
theorem fq_treeLastW (m:E2) (z s:List E2) (V:E2) :
    FollowsQ (fun r:E2 × List E2 × E2 ↦ r.2.1.length=z.length + 1) (treeLastW m z s V)
      (opsOf L treeLastItems):=by
  unfold treeLastW
  cases hw:warp z s with
  | none => trivial
  | some val =>
    obtain ⟨k,u⟩:=val
    unfold treeLastItems
    simp only [opsOf_append]
    exact FollowsQ.bind (Lvm6.QK.fq_e2Reads L 2) fun t _ ↦
      (Lvm6.QK.fq_e2Sample L _ 1).bind_ret fun ρ' _ ↦ by simp [(warp_lengths hw).2]
end Follow
end WeightedFamily
end
