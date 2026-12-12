import G3R24SpongeInputs

set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 250000

namespace Lvm6.SP

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front (Doomed Stable)
open LeanVM.Protocol.KeccakGkr (RegionValid)
open Lvm Lvm.E2V Finset
open Lvm.ASM (εS)
open Lvm6.Node.T24 (placement24)
open scoped ENNReal

theorem claimsOfHolds24 {o : K.SpOut} (hs : K.SpongeShape 13 o) {lk : LinkOut}
    (hρ : lk.2.1.1.length = 13) {q : Stack} (hH : (spSP placement24 o lk).Holds 24 q) :
    KsClaimsE2 13 10 (spOf24 q) (fun x l ↦ yOf24 q l x) (mOf24 q) (xOf24 q) (lk.1.drop 13) lk.2.1.1
        lk.2.2 ∧ K.SpongeClaims 13 25 (spOf24 q) (yOf24 q) o := by
  obtain ⟨hr, -, -, -, hϱ, -, hpt, hsl⟩ := hs
  have hC : ∀ c ∈ (spSP placement24 o lk).claims, c.Holds 24 q := hH.2
  have hmem : ∀ c ∈ [cYP placement24 lk, cInP placement24 lk, cMP placement24 lk, cXP placement24 lk], c ∈ (spSP placement24 o lk).claims := fun c hc ↦
    List.mem_cons_of_mem _ (List.mem_append_right _ hc)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, fun i hi ↦ ?_⟩, fun l hl ↦ ?_⟩
  · have h := sum_holds (range 25) (fun l ↦ eqAtF (lk.1.drop 13) l)
      (fun l ↦ lk.2.1.1 ++ bitsF (15 * 32 + l) 11) (fun l _ ↦ by simp [hρ])
      (hC (cYP placement24 lk) (hmem _ (by simp)))
    rw [← h]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl' := Finset.mem_range.1 hl
    rw [blockN (m := 24) hρ rfl (by norm_num; omega), stepMleF_eq]
    rfl
  · have h := sum_holds (range 25) (fun l ↦ eqAtF (lk.1.drop 13) l)
      (fun l ↦ lk.2.1.1 ++ bitsF (6 * 64 + l) 11) (fun l _ ↦ by simp [hρ])
      (hC (cInP placement24 lk) (hmem _ (by simp)))
    rw [← h]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl' := Finset.mem_range.1 hl
    rw [blockN (m := 24) hρ rfl (by norm_num; omega), stepMleF_eq]
    congr 2
    funext x
    unfold spOf24
    congr 1
    ring
  · have hc := hC (cMP placement24 lk) (hmem _ (by simp))
    have hm : cMP placement24 lk =
        ((fun pt ↦ ∑ i ∈ range 17 ×ˢ range 7168,
          eqAtF (lk.1.drop 13) i.1 * eqAtF lk.2.1.1 i.2 *
            eqPt (bitsF (17 * i.2 + i.1 + 14 * 2 ^ 18) 24) pt), lk.2.2.getD 2 0) := rfl
    rw [hm] at hc
    have h := sum_holds (range 17 ×ˢ range 7168)
      (fun i ↦ eqAtF (lk.1.drop 13) i.1 * eqAtF lk.2.1.1 i.2)
      (fun i ↦ bitsF (17 * i.2 + i.1 + 14 * 2 ^ 18) 24) (fun i _ ↦ by simp) hc
    rw [← h, Finset.sum_product, ksSplit_eq]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl' := Finset.mem_range.1 hl
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx' := Finset.mem_range.1 hx
    rw [stepMleK_bits (by norm_num; omega)]
    unfold mOf24
    ring
  · have hc := hC (cXP placement24 lk) (hmem _ (by simp))
    have hm : cXP placement24 lk =
        ((fun pt ↦ ∑ l ∈ range 17, eqAtF (lk.1.drop 13) l *
          eqPt (lk.2.1.1.take 10 ++ bitsF (17 * 2 ^ 8 + l) 14) pt), lk.2.2.getD 3 0) := rfl
    rw [hm] at hc
    have h := sum_holds (range 17) (fun l ↦ eqAtF (lk.1.drop 13) l)
      (fun l ↦ lk.2.1.1.take 10 ++ bitsF (17 * 2 ^ 8 + l) 14) (fun l _ ↦ by simp [hρ]) hc
    rw [← h]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl' := Finset.mem_range.1 hl
    rw [blockN (m := 24) (by simp [hρ]) rfl (by norm_num; omega), stepMleF_eq]
    rfl
  · simp [hr, hϱ]
  · have hc := hC (cOutP placement24 o) List.mem_cons_self
    have hm : cOutP placement24 o =
        (fun q ↦ eqPt (o.1 ++ o.2.2.1.ϱm ++ bitsF 6 5) q, o.2.2.1.cout) := rfl
    rw [hm] at hc
    have h := pt_holds (p := o.1 ++ o.2.2.1.ϱm ++ bitsF 6 5) (by simp [hr, hϱ]) hc
    rw [blockN (m := 24) (h := 19) (by simp [hr, hϱ]) rfl (by norm_num)] at h
    exact h
  · exact hpt
  · exact hsl
  · have h1 := hH.1 ⟨i, hi⟩
    change (∑ x : Fin (2 ^ 24), eqPt (o.2.2.2.pt ++ bitsF 6 5) (boolPt 24 x) * bitE (q x) i) =
      o.2.2.2.s.getD i 0 at h1
    rw [← h1, Fin.sum_univ_eq_sum_range
      (fun x ↦ eqPt (o.2.2.2.pt ++ bitsF 6 5) (boolPt 24 x) * bitE (q x) i)]
    have hlen : (o.2.2.2.pt ++ bitsF 6 5 : List E2).length = 24 := by simp [hpt]
    rw [Finset.sum_congr rfl fun x _ ↦ by rw [eqPtN hlen]]
    refine (sum_block hpt (by norm_num : 6 < 2 ^ 5) (fun n ↦ bitE (q n) i)).trans ?_
    exact Finset.sum_congr rfl fun x _ ↦ by rw [K.bitE_eq]; rfl
  · have hc := hC (cTiedP placement24 o l) (List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_map.2 ⟨l, List.mem_range.2 hl, rfl⟩)))
    have hm : cTiedP placement24 o l =
        (fun q ↦ eqPt (o.1 ++ bitsF (15 * 32 + l) 11) q, o.2.1.getD l 0) := rfl
    rw [hm] at hc
    have h := pt_holds (p := o.1 ++ bitsF (15 * 32 + l) 11) (by simp [hr]) hc
    rw [blockN (m := 24) hr rfl (by norm_num; omega)] at h
    exact h

/-! ## The doom transfer -/

variable {β : Type} [Finite β] {C : List Ev → Set β}

open Classical in
/-- **The sponge body in season 1's doom shape**: K1's caller and core with the link relation
carried, the link with the caller's claims carried, then the placement. -/
noncomputable def spongeBodySpec24 (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ 1) (stk : β → Stack)
    (R : β → Prop) :
    Spec (spongeBodyP placement24) (Doomed C (fun q ↦ SGood24 (stk q) ∧ R q))
      (fun out hist ↦ Doomed C (fun q ↦ out.Holds 24 (stk q) ∧ R q) hist) εS 0 0 :=
  ((K.spongeSpec6 13 25 (by norm_num) le_rfl C hst hcard (fun q ↦ spOf24 (stk q))
      (fun q ↦ yOf24 (stk q)) (fun q ↦ LinkRel24 (stk q) ∧ R q) 0 zero_le).some.mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨h1, h2, h3, hR⟩ ↦ ⟨⟨h1, h2, h3⟩, hR⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun o ↦
  if hs : K.SpongeShape 13 o then
    ((ksLinkSpecE2 hst hcard 13 10 (by norm_num) (contRowsP placement24) contRows24_nodup contRows24_bounds
        (fun q ↦ spOf24 (stk q)) (fun q x l ↦ yOf24 (stk q) l x) (fun q ↦ mOf24 (stk q))
        (fun q ↦ xOf24 (stk q)) (fun q ↦ K.SpongeClaims 13 25 (spOf24 (stk q)) (yOf24 (stk q)) o ∧ R q)
        (T := 0) zero_le).some.mono
      (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hl, hc, hR⟩ ↦ ⟨hc, hl, hR⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun lk ↦
    (Spec.ret (Post := fun out hist ↦ Doomed C (fun q ↦ out.Holds 24 (stk q) ∧ R q) hist)
        (spSP placement24 o lk)).mono
      (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hH, hR⟩ ↦
        ⟨(claimsOfHolds24 hs hd.1 hH).1, (claimsOfHolds24 hs hd.1 hH).2, hR⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hs hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-- **ASM's sponge obligation**: `Stmt.spongeSpec6 (fun sh _ ↦ V.T24N.spongePhase24 sh)` with the relation `SGood24`. -/
theorem spongeSpec24 : Stmt.spongeSpec6 (fun sh _ ↦ V.T24N.spongePhase24 sh) (fun _ q ↦ SGood24 q) := by
  intro sh x
  simp only [V.T24N.spongePhase24]
  split_ifs with hs
  · rw [hs.1]
    exact K.doomSpec_of fun {β} _ C hst hcard stk R ↦ ⟨spongeBodySpec24 hst hcard stk R⟩
  · intro C R G _ _
    exact ⟨Spec.fail⟩

end Lvm6.SP
