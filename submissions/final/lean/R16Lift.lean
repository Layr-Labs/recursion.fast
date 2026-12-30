-- Lift the actual logical claims to the H19 stack, with no assumption on dead cells.
import R16Weight
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
namespace Lvm6.H19
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front Lvm.E2V R13.Packing Finset Lvm
open V.T24N Ty

theorem kept (q : Stack) {i : ℕ} (hi : i < 2^19) :
    logical q (i + 2^19*6) = q (i + 2^19*6) := by
  have hw : forward (i+2^19*6) = some (i+2^19*6) := by
    rw [matches_slot_map,slotMap]
    rw [ite_eq_left (by omega)]
  rw [logical,project,hw]

theorem slice (a : List E2) (ha : a.length = 19) (q : Stack) (z : ℕ) :
    (∑ x : Fin (2^24), eqPt (a ++ bitsF 6 5) (boolPt 24 x) * bitE (logical q x) z) =
     ∑ x : Fin (2^24), eqPt (a ++ bitsF 6 5) (boolPt 24 x) * bitE (q x) z := by
  have hp : (a ++ bitsF 6 5 : List E2).length = 24 := by simp [ha]
  have red (p : Stack) :
      (∑ x : Fin (2^24), eqPt (a ++ bitsF 6 5) (boolPt 24 x) * bitE (p x) z) =
      ∑ x ∈ range (2^19), eqAtF a x * bitE (p (x + 2^19*6)) z := by
    rw [Fin.sum_univ_eq_sum_range (fun x => eqPt (a ++ bitsF 6 5) (boolPt 24 x) * bitE (p x) z)]
    simp only [SP.eqPtN hp]
    exact SP.sum_block ha (by decide : 6 < 2^5) (fun n => bitE (p n) z)
  rw [red, red]
  exact Finset.sum_congr rfl fun i hi => by rw [kept q (mem_range.mp hi)]

theorem moveDoom {α β : Type} {p : VerifierProgram α} {A : Stack → Prop} {B : α → Stack → Prop}
    {F : α → β} {D : β → Stack → Prop} {Q : α → Prop}
    (h : DoomSpec p A B) (r : RetAll Q p) (t : Stack → Stack)
    (imp : ∀ a, Q a → ∀ q, D (F a) q → B a (t q)) :
    DoomSpec (p >>= fun a => pure (F a)) (fun q => A (t q)) D := by
  intro C R G hst hsub
  let C' : List Ev → Set Stack := fun l => t '' {p | p ∈ C l ∧ R p}
  obtain ⟨s⟩ := h C' (fun _ => True) G (by
    intro l m hG
    simp only [C', hst l m hG]) (fun l hG =>
      (show Set.Subsingleton {p | p ∈ C l ∧ R p} from fun _ ha _ hb => hsub l hG ha.1 hb.1).image t)
  let s' : Spec p (fun l => G l ∧ Doomed C (fun q => A (t q) ∧ R q) l)
      (fun a l => Q a ∧ Doomed C' (fun q => B a q ∧ True) l) εI 0 0 :=
    { s with
      start_D := fun l hl => s.start_D l ⟨hl.1,by
        rintro _ ⟨q,⟨hq,hr⟩,rfl⟩ hh
        exact hl.2 q hq ⟨hh.1,hr⟩⟩
      start_V := fun l hl => s.start_V l ⟨hl.1,by
        rintro _ ⟨q,⟨hq,hr⟩,rfl⟩ hh
        exact hl.2 q hq ⟨hh.1,hr⟩⟩
      post := fun hr ha hd => ⟨RetAll.ret r _ _ ha,s.post hr ha hd⟩ }
  refine ⟨s'.bind' fun a => (Spec.ret (Post := fun b l => Doomed C (fun q => D b q ∧ R q) l)
    (F a)).mono ?_ (fun _ _ hp => hp) le_rfl le_rfl le_rfl⟩
  exact fun l hd q hq hqr => hd.2 (t q) ⟨q,⟨hq,hqr.2⟩,rfl⟩ ⟨imp a hd.1 q hqr.1,trivial⟩

def mapped (o : TreeOut) : TreeOut := ⟨o.slices,o.claims.map cut⟩

noncomputable def sp (sh : Shape) : VerifierProgram TreeOut :=
  spongePhase24 sh >>= fun o => pure (mapped o)

noncomputable def ty (sh : Shape) (i : TyInst6) : VerifierProgram (List StackClaim6) :=
  typedPhase24 sh i.Ti i.pw i.acc >>= fun cs => pure (cs.map cut)

theorem tySpec : Stmt.typedSpecE ty (fun i q => TGoodAt 14 i (logical q)) := by
  intro sh i
  by_cases h : sh.M = 24
  · refine moveDoom (F := List.map cut) (typedSpec24 sh i)
      (typedPhase24_ma sh i.Ti i.pw i.acc) logical ?_
    intro cs ma q hq c hc
    rw [h] at hq ma ⊢
    exact (cut_holds c (ma c hc) q).mp (hq _ (List.mem_map_of_mem hc))
  · have hh : sh.M ≠ L6.nuMain := h
    unfold ty typedPhase24
    rw [ite_eq_right hh]
    intro C R G _ _
    exact ⟨Spec.fail⟩
end Lvm6.H19

namespace Lvm6.SP

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front (Doomed Stable)
open LeanVM.Protocol.KeccakGkr (RegionValid)
open Lvm Lvm.E2V Finset
open Lvm.ASM (εS)
open Lvm6.Node.R14 (placement24)

open scoped ENNReal
open Lvm6.H19
def mixed (o : TreeOut) (q : Stack) : Prop :=
  o.slices.Holds 24 q ∧ ∀ c ∈ o.claims, c.Holds 24 (logical q)

theorem mixed_holds {o : K.SpOut} (hs : K.SpongeShape 13 o) {lk : LinkOut}
    {q : Stack} (h : mixed (spSP placement24 o lk) q) :
    (spSP placement24 o lk).Holds 24 (logical q) := by
  obtain ⟨-, -, -, -, -, -, hpt, -⟩ := hs
  refine ⟨fun z => ?_, h.2⟩
  exact (H19.slice _ hpt q z).trans (h.1 z)

variable {β : Type} [Finite β] {C : List Ev → Set β}

open Classical in
/-- **The sponge body in season 1's doom shape**: K1's caller and core with the link relation
carried, the link with the caller's claims carried, then the placement. -/
noncomputable def spongeMixed (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ 1) (stk : β → Stack)
    (R : β → Prop) :
    Spec (spongeBodyP placement24) (Doomed C (fun q ↦ SGood24 (logical (stk q)) ∧ R q))
      (fun out hist ↦ Doomed C (fun q ↦ mixed out (stk q) ∧ R q) hist) εS 0 0 :=
  ((K.spongeSpec6 13 25 (by norm_num) le_rfl C hst hcard (fun q ↦ spOf24 (logical (stk q)))
      (fun q ↦ yOf24 (logical (stk q))) (fun q ↦ LinkRel24 (logical (stk q)) ∧ R q) 0 zero_le).some.mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨h1, h2, h3, hR⟩ ↦ ⟨⟨h1, h2, h3⟩, hR⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun o ↦
  if hs : K.SpongeShape 13 o then
    ((ksLinkSpecE2 hst hcard 13 10 (by norm_num) (contRowsP placement24) contRows24_nodup contRows24_bounds
        (fun q ↦ spOf24 (logical (stk q))) (fun q x l ↦ yOf24 (logical (stk q)) l x) (fun q ↦ mOf24 (logical (stk q)))
        (fun q ↦ xOf24 (logical (stk q))) (fun q ↦ K.SpongeClaims 13 25 (spOf24 (logical (stk q))) (yOf24 (logical (stk q))) o ∧ R q)
        (T := 0) zero_le).some.mono
      (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hl, hc, hR⟩ ↦ ⟨hc, hl, hR⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun lk ↦
    (Spec.ret (Post := fun out hist ↦ Doomed C (fun q ↦ mixed out (stk q) ∧ R q) hist)
        (spSP placement24 o lk)).mono
      (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hH, hR⟩ ↦
        ⟨(claimsOfHolds24 hs hd.1 (mixed_holds hs hH)).1, (claimsOfHolds24 hs hd.1 (mixed_holds hs hH)).2, hR⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hs hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl


theorem mixedSpec (sh : Shape) :
    DoomSpec (V.T24N.spongePhase24 sh) (fun q => SGood24 (logical q)) mixed := by
  unfold V.T24N.spongePhase24
  split
  · exact K.doomSpec_of fun {β} _ C hst hcard stk R => ⟨spongeMixed hst hcard stk R⟩
  · intro C R G _ _
    exact ⟨Spec.fail⟩

theorem mappedSpec : Stmt.spongeSpec6 (fun sh _ => H19.sp sh) (fun _ q => SGood24 (logical q)) := by
  intro sh x
  by_cases h : sh.M = 24
  · refine moveDoom (F := mapped) (mixedSpec sh) (V.T24N.spongePhase24_ma sh) id ?_
    intro o ma q hq
    rw [h] at hq ma
    refine ⟨hq.1, fun c hc => ?_⟩
    exact (cut_holds c (ma c hc) q).mp (hq.2 _ (List.mem_map_of_mem hc))
  · have hh : ¬SpShapeOK sh := fun hx => h hx.1
    dsimp only [H19.sp, V.T24N.spongePhase24]
    rw [ite_eq_right hh]
    intro C R G _ _
    exact ⟨Spec.fail⟩

#print axioms H19.tySpec
#print axioms mappedSpec
end Lvm6.SP
