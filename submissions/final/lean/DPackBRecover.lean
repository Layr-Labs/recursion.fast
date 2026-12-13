import DPackBTrace
import DPackBSynth
import DPackBOut

namespace Lvm6.Subfield32.XB.PackB
open Lvm6.XB
open Lvm6.Subfield32.XB
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Lvm6.Subfield32.Deployed.PackB (synQ A d dom)
open Finset

/-- The synthetic even polynomials vanish identically because their agreements exceed their degree. -/
theorem zero_even (z : Tup E2 6) (Q : Wd E2 (2^23) 5) (hd : DegLE d z)
    (ha : A-1 ≤ (agree dom z (synQ Q)).card) (u : Fin 5 → Bool) : z (Fin.cons false u)=0 := by
  by_contra hz
  have hb := card_filter_eval_eq_zero_le dom hz (agree dom z (synQ Q)) (fun x hx ↦ by
    simpa using (mem_agree _ _ _ _).mp hx (Fin.cons false u))
  have hh := hd (Fin.cons false u)
  have hg : d < A-1 := by decide
  omega

theorem back (cl : StackClaim6) (cs : List (ℕ × ℕ × Word)) (r : Rnd E2) (z : Tup E2 6)
    (hg : Lvm6.Subfield32.Deployed.PackB.Good (cs.take 1) (Lvm6.Subfield32.Deployed.w₀B cl).2 cl.2 r.u₀ r.α)
    (hd : DegLE d z) (ha : A-1 ≤ (agree dom z (synQ (Lvm6.Subfield32.Deployed.PackB.packed (cs.take 1)))).card)
    (hw : Lvm6.Subfield32.Deployed.denE 17 (Lvm6.Subfield32.Deployed.PackB.synTab (Lvm6.Subfield32.Deployed.PackB.nextW cl r).2) z=Lvm6.Subfield32.Deployed.PackB.nextC cl r) :
    DegLE d (extractTuple z) ∧ A-1≤(agree dom (extractTuple z) (Lvm6.Subfield32.Deployed.PackB.raw cs)).card ∧
      Lvm6.Subfield32.Deployed.WtE.den (Lvm6.Subfield32.Deployed.w₀B cl) (extractTuple z) = cl.2 := by
  let P : Tup E2 5 := fun u ↦ z (Fin.cons true u)
  have hdeg : DegLE d P := fun u ↦ hd (Fin.cons true u)
  have hag : (agree dom z (synQ (Lvm6.Subfield32.Deployed.PackB.packed (cs.take 1)))) ⊆
      agree dom P (Lvm6.Subfield32.Deployed.PackB.packed (cs.take 1)) := by
    intro x hx
    apply (mem_agree ..).mpr
    intro u
    simpa [P] using (mem_agree ..).mp hx (Fin.cons true u)
  have hp := ha.trans (Finset.card_le_card hag)
  have hmem : P ∈ Lvm6.Subfield32.Deployed.PackB.cand (cs.take 1) := (mem_tupleList ..).mpr ⟨hdeg,hp⟩
  have he : z = joinT 0 P := by
    funext u
    conv_lhs => rw [←Fin.cons_self_tail u]
    cases hbit : u 0
    · simpa [joinT,hbit] using zero_even z _ hd ha (Fin.tail u)
    · simp [joinT,P,hbit]
  rw [he,Lvm6.Subfield32.Deployed.PackB.den_syn] at hw
  have horig : Lvm6.Subfield32.Deployed.PackB.raw (cs.take 1) = Lvm6.Subfield32.Deployed.PackB.raw cs := Lvm6.Subfield32.XB.midB0_word_take cs
  refine ⟨Lvm6.Subfield32.Deployed.PackB.deg_unpack hdeg,?_,hg P hmem hw⟩
  rw [←horig]
  change A-1 ≤ (agree dom (Lvm6.Subfield32.Deployed.PackB.unpack P) (Lvm6.Subfield32.Deployed.PackB.raw (cs.take 1))).card
  rwa [Lvm6.Subfield32.Deployed.PackB.agree_unpack]

end Lvm6.Subfield32.XB.PackB
