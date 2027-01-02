import ExtractChild76Commit
namespace Packed674.ExtractChild76
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Lvm6
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner
open LeanVM.Protocol.EndToEnd.Front
open Lvm.FS Lvm.E2V
open Lvm.Replay hiding bl
open Lvm6.TwoLevel hiding wGlueE2_2L den_wGlueE2_2L hglue_E2_2L
open Lvm6.Whir hiding εW
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Rel Lvm6.Inner4Ary.Phases
open Lvm6.Inner4Ary.SpD8 Lvm6.Inner4Ary.Ty2
open Polynomial Finset
open scoped NNReal ENNReal
open Lvm6.Inner4Ary.Whir4Ext hiding HasOod4 cands4 cands4_append pinned4 pinned4_append
open Packed674.Unified (HasOod4 region)
open private Packed674.Unified.ty2Claims4At_of_holds from SparsePack002
noncomputable def view (b : Bool) (R : Stack → Prop) (h : List Ev) : Set Stack :=
  region 21 b '' {q | q ∈ cands4 h ∧ R q}
theorem view_append (b : Bool) (R : Stack → Prop) {h : List Ev}
    (hp : HasOod4 h) (l : List Ev) : view b R (h ++ l) = view b R h := by
  unfold view
  rw [cands4_append hp]
theorem view_sub (b : Bool) (R : Stack → Prop) {h : List Ev} (hp : pinned4 h) :
    (view b R h).Subsingleton := by
  rintro _ ⟨q, ⟨hq, _⟩, rfl⟩ _ ⟨q', ⟨hq', _⟩, rfl⟩
  rw [hp.2 hq hq']
theorem view_doom (b : Bool) (R P : Stack → Prop) (h : List Ev) :
    Doomed (view b R) P h ↔ Doomed cands4 (fun q => P (region 21 b q) ∧ R q) h := by
  constructor
  · rintro hd q hq ⟨hp, hr⟩
    exact hd _ ⟨q, ⟨hq, hr⟩, rfl⟩ hp
  · rintro hd _ ⟨q, ⟨hq, hr⟩, rfl⟩ hp
    exact hd q hq ⟨hp, hr⟩
noncomputable def tree_spec (keep : Stack → Prop) (x : Hdr4) :
    Spec (tree4Leaf x)
      (fun h => (commits h).length = 1 ∧ pinned4 h ∧
        Doomed (view true keep) (fun q => Lvm6.K.TreeOkG 18 q x.h) h)
      (fun out h => (commits h).length = 1 ∧ pinned4 h ∧
        out.1.pt.length = 21 ∧ out.2.length = 12 ∧ (∀ c ∈ out.2, c.Multiaffine 21) ∧
        Doomed (view true keep) (fun q => out.1.Holds 21 q ∧ ∀ c ∈ out.2, c.Holds 21 q) h)
      ε4 0 0 := by
  let G : List Ev → Prop := fun h => (commits h).length = 1 ∧ pinned4 h
  have hG : ∀ h₀ l, G h₀ → view true keep (h₀ ++ l) = view true keep h₀ :=
    fun h₀ l ⟨_, hp⟩ => view_append true keep hp.1 l
  have hsub : ∀ h, G h → (view true keep h).Subsingleton := fun _ ⟨_, hp⟩ => view_sub true keep hp
  have hnc : Lvm6.Stmt.noCommit (Lvm6.K.treeProg 18) := Lvm6.K.treeProg_noCommit 18
  have hraw : Spec (Lvm6.K.treeProg 18)
      (fun h => G h ∧ Doomed (view true keep) (fun q => Lvm6.K.TreeOkG 18 q x.h) h)
      (fun out h => G h ∧ Lvm6.K.TreeShape 18 out ∧
        out.en.pt = out.en.pt.take 21 ++ [0] ∧
        Doomed (view true keep) (fun q => Lvm6.K.TreeClaims 18 q x.h out) h) ε4 0 0 := by
    have hD : Spec (Lvm6.K.treeProg 18)
        (fun h => G h ∧ Doomed (view true keep) (fun q => Lvm6.K.TreeOkG 18 q x.h) h)
        (fun out h => Lvm6.K.TreeShape 18 out ∧
          Doomed (view true keep) (fun q => Lvm6.K.TreeClaims 18 q x.h out) h) ε4 0 0 := by
      have h1 := (Lvm6.listSpec_of (L₀ := 1) (Q := Lvm6.K.TreeShape 18)
        (Pre' := fun q => Lvm6.K.TreeOkG 18 q x.h)
        (Post' := fun out q => Lvm6.K.TreeClaims 18 q x.h out)
        (fun {β} _ C hst hcard stk => by
          obtain ⟨S⟩ := Lvm6.K.treeSpec 18 (by decide) (by decide) C hst hcard stk x.h (fun _ => True) 0 zero_le
          exact ⟨S⟩)
        (view true keep) G hG
        (fun h hg => ⟨(hsub h hg).finite, by
          rcases (hsub h hg).eq_empty_or_singleton with he | ⟨q, hq⟩
          · rw [he]; simp
          · rw [hq]; simp⟩)).some
      exact h1.mono (fun _ h => h) (fun _ _ h => h) (Lvm6.K.εS_eq_εI ▸ εS_le_ε4) le_rfl le_rfl
    refine (hD.traceAnd (fun out h => G h ∧ out.en.pt = out.en.ϱ.take 4 ++ out.hd.claim.point.take 13 ++ out.en.ϱ.drop 4 ++ [0])
      (fun h₀ l out ⟨hG0, _⟩ hr ha => ⟨⟨by rw [commits_app, hnc h₀ l hr, List.append_nil]; exact hG0.1, pinned4_append hG0.2 l⟩,
        treeProg18_pt_last ha⟩)).mono (fun _ h => h) (fun out h ⟨⟨hs, hd⟩, hG', hpt⟩ => ?_) le_rfl le_rfl le_rfl
    have hlen21 : (out.en.ϱ.take 4 ++ out.hd.claim.point.take 13 ++ out.en.ϱ.drop 4).length = 21 := by
      have hϱ : out.en.ϱ.length = 8 := hs.2.2.2.2.2.2.1
      have hcl : out.hd.claim.point.length = 14 := hs.2.2.2.2.2.1.2.1
      simp only [List.length_append, List.length_take, List.length_drop, hϱ, hcl]
      omega
    have hpt0 : out.en.pt = out.en.pt.take 21 ++ [0] := by
      conv_lhs => rw [hpt]
      rw [hpt, List.take_left' hlen21]
    exact ⟨hG', hs, hpt0, hd⟩
  unfold tree4Leaf
  refine (hraw.mono (fun _ ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩) (fun _ _ h => h) le_rfl le_rfl le_rfl).bind' fun out => ?_
  refine (Spec.ret _).mono (fun h ⟨hG', hs, hpt0, hd⟩ => ?_) (fun _ _ h => h) le_rfl le_rfl le_rfl
  refine ⟨hG'.1, hG'.2, by simp [hs.2.2.2.2.2.2.2.1], by simp [treeCols4], fun c hc => ?_, ?_⟩
  · simp only [treeCols4, List.mem_append, List.mem_map, List.mem_range] at hc
    rcases hc with (⟨m, _, rfl⟩ | ⟨m, _, rfl⟩) | ⟨m, _, rfl⟩
    · exact multiaffine_eqPt21 _ (by simp [hs.2.1]) _
    · exact multiaffine_eqPt21 _ (by simp [hs.2.1]) _
    · exact multiaffine_eqPt21 _ (by simp) _
  · exact Doomed.mono hd fun q ⟨hSl, hC⟩ => treeClaims_of_holds4 hs hpt0 hSl hC
noncomputable def sponge_spec (keep : Stack → Prop) (isB2 : Bool) (x : Hdr4) (R : Stack → Prop) :
    Spec (sponge4Pure isB2 x)
      (fun h => (commits h).length = 1 ∧ pinned4 h ∧
        Doomed (view false keep) (fun q => SGoodInner4 isB2 q ∧ R q) h)
      (fun out h => (commits h).length = 1 ∧ pinned4 h ∧
        out.1.pt.length = 21 ∧ out.2.length = 32 ∧ (∀ c ∈ out.2, c.Multiaffine 21) ∧
        Doomed (view false keep) (fun q => (out.1.Holds 21 q ∧ ∀ c ∈ out.2, c.Holds 21 q) ∧ R q) h)
      ε4 0 0 := by
  let G : List Ev → Prop := fun h => (commits h).length = 1 ∧ pinned4 h
  have hG : ∀ h₀ l, G h₀ → view false keep (h₀ ++ l) = view false keep h₀ :=
    fun h₀ l ⟨_, hp⟩ => view_append false keep hp.1 l
  have hsub : ∀ h, G h → (view false keep h).Subsingleton := fun _ ⟨_, hp⟩ => view_sub false keep hp
  have hraw : Spec (spongePhaseInner4 isB2)
      (fun h => G h ∧ Doomed (view false keep) (fun q => SGoodInner4 isB2 q ∧ R q) h)
      (fun out h => G h ∧ SpongeShapeD8 12 out.1 ∧ out.2.kchal.length = 17 ∧ out.2.shift.length = 12 ∧ out.2.vals.length = 6 ∧
        Doomed (view false keep) (fun q => SpPhaseClaimsInner4 out q ∧ R q) h) ε4 0 0 := by
    have h1 := (Lvm6.listSpec_of (p := spongePhaseInner4 isB2) (L₀ := 1) (Q := fun out : Lvm6.K.SpOut × Link2Out =>
        SpongeShapeD8 12 out.1 ∧ out.2.kchal.length = 17 ∧ out.2.shift.length = 12 ∧ out.2.vals.length = 6)
      (Pre' := fun q => SGoodInner4 isB2 q ∧ R q)
      (Post' := fun out q => SpPhaseClaimsInner4 out q ∧ R q)
      (fun {β} _ C hst hcard stk => by
        unfold spongePhaseInner4
        obtain ⟨Ssp⟩ := spongeSpecD8 12 25 (by norm_num) (by norm_num) C hst hcard
          (fun q => spOf4 (stk q)) (fun q => yOf4 (stk q))
          (fun q => LinkRelInner4 isB2 (stk q) ∧ R (stk q) ∧ True) 0 zero_le
        refine ⟨(Ssp.mono (fun _ hd => Doomed.mono hd fun q ⟨h1, h2, hlk, hR, _⟩ => ⟨⟨⟨h1, h2, hlk⟩, hR⟩, trivial⟩)
          (fun _ _ h' => h') le_rfl le_rfl le_rfl).bind' fun sp => ?_⟩
        by_cases hsh : SpongeShapeD8 12 sp
        · let Slk := (ksLinkSpec2 hst hcard isB2
            (fun q => spOf4 (stk q)) (fun q i l => yOf4 (stk q) l i)
            (fun q => mOf4 (stk q)) (fun q => xOf4 (stk q))
            (fun q => SpongeClaimsD8 12 25 (spOf4 (stk q)) (yOf4 (stk q)) sp ∧ R (stk q) ∧ True)).some
          refine (Slk.mono (fun _ hd => Doomed.mono hd.2 fun q ⟨hlk, hsp, hR, _⟩ => ⟨hsp, hlk, hR, trivial⟩)
            (fun _ _ h' => h') le_rfl le_rfl le_rfl).bind' fun lk => ?_
          exact (Spec.ret (sp, lk)).mono
            (fun _ hd => ⟨⟨hsh, hd.1, hd.2.1, hd.2.2.1⟩,
              Doomed.mono hd.2.2.2 fun q ⟨⟨⟨_, _, _, _, hsp, hlk⟩, hR⟩, _⟩ => ⟨hlk, hsp, hR, trivial⟩⟩)
            (fun _ _ h' => h') le_rfl le_rfl le_rfl
        · exact Spec.dead.mono (fun _ hd => hsh hd.1) (fun _ _ h' => h') le_rfl le_rfl le_rfl)
      (view false keep) G hG
      (fun h hg => ⟨(hsub h hg).finite, by
        rcases (hsub h hg).eq_empty_or_singleton with he | ⟨q, hq⟩
        · rw [he]; simp
        · rw [hq]; simp⟩)).some
    refine ((h1.mono (fun _ h => h) (fun _ _ h => h) (Lvm6.K.εS_eq_εI ▸ εS_le_ε4) le_rfl le_rfl).traceAnd
      (fun _ h => G h) (fun h₀ l _ ⟨hG0, _⟩ hr _ =>
        ⟨by rw [commits_app, spongePhaseInner4_noCommit isB2 h₀ l hr, List.append_nil]; exact hG0.1,
         pinned4_append hG0.2 l⟩)).mono
      (fun _ h => h) (fun out h ⟨⟨⟨hS, hkc, hsh, hvs⟩, hd⟩, hG'⟩ => ⟨hG', hS, hkc, hsh, hvs, hd⟩)
      le_rfl le_rfl le_rfl
  unfold sponge4Pure
  refine (hraw.mono (fun _ ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩) (fun _ _ h => h) le_rfl le_rfl le_rfl).bind' fun out => ?_
  refine (Spec.ret _).mono (fun h ⟨hG', hS, hkc, hsh, hvs, hd⟩ => ?_) (fun _ _ h => h) le_rfl le_rfl le_rfl
  refine ⟨hG'.1, hG'.2, by simp [hS.2.2.2.2.2.2.1], by simp [spClaims4],
    spClaims4_multiaffine hS hsh, Doomed.mono hd fun q ⟨⟨hSl, hC⟩, hR⟩ =>
      ⟨spPhaseClaims_of_holds4 hS hkc hsh hvs hSl hC, hR⟩⟩
noncomputable def typed_spec (keep : Stack → Prop) (hSL : StaticOkLeaf4) (hSP : StaticOkPure4)
    (isB2 : Bool) (x : Hdr4) (R : Stack → Prop) :
    Spec (typed4Pure isB2 x)
      (fun h => (commits h).length = 1 ∧ pinned4 h ∧
        Doomed (view false keep)
          (fun q => TGood2At tiPure4.Q tiPure4.lay tiLeaf4.Q tiLeaf4.lay isB2 x.accIn.1 x.accIn.2
            (z2Of4 layLeaf4 layPure4 isB2 x q) ∧ R q) h)
      (fun out h => (commits h).length = 1 ∧ pinned4 h ∧
        out.length = 4 ∧ (∀ c ∈ out, c.Multiaffine 21) ∧
        Doomed (view false keep) (fun q => (∀ c ∈ out, c.Holds 21 q) ∧ R q) h)
      ε4 0 0 := by
  unfold typed4Pure typed4PureAt
  by_cases ha : x.accIn.1.length = phiVarsBoth
  · simp only [VerifierProgram.require, ha, ↓reduceIte]
    let G : List Ev → Prop := fun h => (commits h).length = 1 ∧ pinned4 h
    have hG : ∀ h₀ l, G h₀ → view false keep (h₀ ++ l) = view false keep h₀ :=
      fun h₀ l ⟨_, hp⟩ => view_append false keep hp.1 l
    have hsub : ∀ h, G h → (view false keep h).Subsingleton := fun _ ⟨_, hp⟩ => view_sub false keep hp
    have hτ : (1 : ℝ≥0∞) * errG Lvm6.Ty.gTau 1 + 0 ≤ Lvm6.εI := by
      rw [← Lvm6.K.εS_eq_εI]
      simpa using errG_le_εS (by unfold grpEps epsS Lvm6.Ty.gTau; norm_num)
    have hz : (1 : ℝ≥0∞) * errG Lvm6.Ty.gZero 2 + 0 ≤ Lvm6.εI := by
      rw [← Lvm6.K.εS_eq_εI]
      simpa using errG_le_εS (by unfold grpEps epsS Lvm6.Ty.gZero; norm_num)
    have hγ : (1 : ℝ≥0∞) * errG Lvm6.Ty.gGamma 2 + 0 ≤ Lvm6.εI := by
      rw [← Lvm6.K.εS_eq_εI]
      simpa using errG_le_εS (by unfold grpEps epsS Lvm6.Ty.gGamma; norm_num)
    have hw : (1 : ℝ≥0∞) * errG Lvm6.Ty.gWire 2 + 0 ≤ Lvm6.εI := by
      rw [← Lvm6.K.εS_eq_εI]
      simpa using errG_le_εS (by unfold grpEps epsS Lvm6.Ty.gWire; norm_num)
    have hκ : errG Lvm6.Ty.gKappa 1 ≤ Lvm6.εI := by
      rw [← Lvm6.K.εS_eq_εI]
      simpa using errG_le_εS (by unfold grpEps epsS Lvm6.Ty.gKappa; norm_num)
    have hgt : errG Lvm6.Ty.gT phiVarsBoth ≤ Lvm6.εI := by
      rw [← Lvm6.K.εS_eq_εI]; exact Lvm6.Inner4Ary.Ty2.errG_gT_44_le_εS
    have hraw : Spec (ty2Inner4Prog3 (tiPure4Of layLeaf4 layPure4).Q (tiPure4Of layLeaf4 layPure4).lay
          (tiLeaf4Of layLeaf4).Q (tiLeaf4Of layLeaf4).lay isB2 (virtFn4At layLeaf4 layPure4 isB2 x)
          x.accIn.1 x.accIn.2)
        (fun h => G h ∧ Doomed (view false keep)
          (fun q => TGood2At tiPure4.Q tiPure4.lay tiLeaf4.Q tiLeaf4.lay isB2 x.accIn.1 x.accIn.2
            (z2Of4 layLeaf4 layPure4 isB2 x q) ∧ R q) h)
        (fun out h => G h ∧
          (out.rx.length = Lvm6.PhB.xVars2 ∧ out.ry.length = Lvm.Typed.yVars + 1 ∧
            out.vPure.length = 4 ∧ out.vLeaf.length = 4 ∧ out.rv.length = 4) ∧
          Doomed (view false keep)
            (fun q => Ty2ClaimsAt (virtFn4At layLeaf4 layPure4 isB2 x) out (z2Of4 layLeaf4 layPure4 isB2 x q) ∧ R q) h)
        ε4 0 0 := by
      have h1 := (Lvm6.listSpec_of (L₀ := 1)
        (Q := fun out : Ty2Out => out.rx.length = Lvm6.PhB.xVars2 ∧ out.ry.length = Lvm.Typed.yVars + 1 ∧
          out.vPure.length = 4 ∧ out.vLeaf.length = 4 ∧ out.rv.length = 4)
        (Pre' := fun q => TGood2At tiPure4.Q tiPure4.lay tiLeaf4.Q tiLeaf4.lay isB2 x.accIn.1 x.accIn.2
          (z2Of4 layLeaf4 layPure4 isB2 x q) ∧ R q)
        (Post' := fun out q => Ty2ClaimsAt (virtFn4At layLeaf4 layPure4 isB2 x) out (z2Of4 layLeaf4 layPure4 isB2 x q) ∧ R q)
        (fun {β} _ C hst hcard stk =>
          ⟨(ty2Inner4Spec3 (C := C) (tiPure4Of layLeaf4 layPure4).Q (tiPure4Of layLeaf4 layPure4).lay
              (tiLeaf4Of layLeaf4).Q (tiLeaf4Of layLeaf4).lay isB2 (virtFn4At layLeaf4 layPure4 isB2 x)
              x.accIn.1 x.accIn.2 (fun q => z2Of4 layLeaf4 layPure4 isB2 x (stk q)) (fun q => R (stk q) ∧ True)
              hst hcard hSP.lay hSL.lay ha hτ hz hγ hw hκ hgt).mono
            (fun _ hd => Doomed.mono hd fun q ⟨hT, hR, _⟩ => ⟨⟨hT, hR⟩, trivial⟩)
            (fun out _ ⟨h1, h2, h3, h4, h5, hd⟩ => ⟨⟨h1, h2, h3, h4, h5⟩,
              Doomed.mono hd fun q ⟨⟨hC, hR⟩, _⟩ => ⟨hC, hR, trivial⟩⟩)
            le_rfl le_rfl le_rfl⟩)
        (view false keep) G hG
        (fun h hg => ⟨(hsub h hg).finite, by
          rcases (hsub h hg).eq_empty_or_singleton with he | ⟨q, hq⟩
          · rw [he]; simp
          · rw [hq]; simp⟩)).some
      refine ((h1.mono (fun _ h => h) (fun _ _ h => h) (Lvm6.K.εS_eq_εI ▸ εS_le_ε4) le_rfl le_rfl).traceAnd
        (fun _ h => G h) (fun h₀ l _ ⟨hG0, _⟩ hr _ =>
          ⟨by rw [commits_app, ty2Inner4Prog3_noCommit _ _ _ _ _ _ _ _ h₀ l hr, List.append_nil]; exact hG0.1,
           pinned4_append hG0.2 l⟩)).mono
        (fun _ h => h) (fun out h ⟨⟨hsh, hd⟩, hG'⟩ => ⟨hG', hsh, hd⟩) le_rfl le_rfl le_rfl
    refine (hraw.mono (fun _ ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩) (fun _ _ h => h) le_rfl le_rfl le_rfl).bind' fun out => ?_
    refine (Spec.ret _).mono (fun h ⟨hG', hsh, hd⟩ => ?_) (fun _ _ h => h) le_rfl le_rfl le_rfl
    refine ⟨hG'.1, hG'.2, by simp [ty2Claims4At], fun c hc => ?_,
      Doomed.mono hd fun q ⟨hC, hR⟩ => ⟨Packed674.Unified.ty2Claims4At_of_holds hSL hSP isB2 x out hsh hC, hR⟩⟩
    simp only [ty2Claims4At, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> exact reg2Claim4_multiaffine _ _ _ _ _ _
  · simp only [VerifierProgram.require, ha, ↓reduceIte]
    have hf : (VerifierProgram.fail >>= fun (_ : Unit) =>
        ty2Inner4Prog3 (tiPure4Of layLeaf4 layPure4).Q (tiPure4Of layLeaf4 layPure4).lay
          (tiLeaf4Of layLeaf4).Q (tiLeaf4Of layLeaf4).lay isB2 (virtFn4At layLeaf4 layPure4 isB2 x)
          x.accIn.1 x.accIn.2 >>= fun out => pure (ty2Claims4At layLeaf4 layPure4 isB2 out)) =
        VerifierProgram.fail := rfl
    rw [hf]
    exact Spec.fail.mono (fun _ _ => trivial) (fun _ _ h => h) zero_le le_rfl le_rfl
end Packed674.ExtractChild76
