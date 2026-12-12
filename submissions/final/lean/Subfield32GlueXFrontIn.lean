import Lvm6XFrontIn
import Lvm6XBFill
import Subfield32Frame
import Subfield32Desc
import Subfield32XDesc
import Subfield32XDescDec
set_option autoImplicit false
set_option maxRecDepth 8000
set_option autoImplicit false

namespace Lvm6.Subfield32.X
open Lvm6.X

open RecursionFast Lvm Lvm.X Lvm.FS Lvm6.Whir

open LeanVM.Protocol.Compile (Ev VerifierProgram commits)

open LeanVM.Parameters (E E2 e2OfE)

section Values

variable {I : Array Word} {Mf M : Mem} {S : Scheme} {c : Digest} {π : Proof} {L : Log} {h : List Ev}

end Values

def RunMidE {n ℓ n' ℓ' : ℕ} (M : MidLv E2 Lvm6.Subfield32.Deployed.WtE n ℓ n' ℓ') (l : List Ev) (rs : List (Rnd E2))
    (o : TailOut E2 M.L.ko M.L.t n) (l' : List Ev) : Prop :=
  ∃ l₁ l₃, l = l₁ ++ (l₃ ++ l') ∧ (roundsP chalE2Q M.g ℓ).after l₁ = some (.ret rs) ∧
    (tailP M.L chalE2Q M.ht M.wd M.i M.gO M.gQ (M.vals rs)).after l₃ = some (.ret o)

def RunFinE {n ℓ : ℕ} (V : FinLv E2 Lvm6.Subfield32.Deployed.WtE n ℓ) (l : List Ev) (rs : List (Rnd E2)) (sc : List E2) : Prop :=
  ∃ l₁ l₃ l₄, l = l₁ ++ (l₃ ++ l₄) ∧ (roundsP chalE2 V.g ℓ).after l₁ = some (.ret rs) ∧
    (readFs chalE2 V.Fv.nf).after l₃ = some (.ret sc)

theorem mid_seg {n ℓ n' ℓ' : ℕ} (M : MidLv E2 Lvm6.Subfield32.Deployed.WtE n ℓ n' ℓ') {h : List Ev} {N : ℕ} {rs : List (Rnd E2)}
    {o : TailOut E2 M.L.ko M.L.t n} {l' : List Ev} (hR : Lvm6.Subfield32.X.RunMidE M (h.drop N) rs o l') :
    l' = h.drop (N + 7 * ℓ + (tailOps M.L.nh M.ht M.wd M.L.ko M.L.kq M.i).length) ∧ rs.length = ℓ ∧
    (∀ k < ℓ, ∃ c c' : E, h[N + 7 * k + 5]? = some (Ev.sample c) ∧ h[N + 7 * k + 6]? = some (Ev.sample c') ∧
      (rs.getD k default).α = e2OfE c ∧ (rs.getD k default).β = e2OfE c') ∧
    (∀ k < M.L.nh, ∃ x, h[N + 7 * ℓ + k]? = some (Ev.read x) ∧ o.hi.getD k 0 = e2OfE x) := by
  obtain ⟨l₁, l₃, hl, h1, h3⟩ := hR
  rw [query_rounds_eq] at h1
  have a1 : l₁.length = 7 * ℓ := (after_length _ (follows_roundsP M.g ℓ) h1).trans (length_rounds ℓ)
  have a3 := after_length _ (follows_tailPQ M.L M.ht M.wd M.i M.gO M.gQ (M.vals rs)) h3
  obtain ⟨hlen, hr⟩ := roundsP_run ℓ h1
  have hT := Lvm6.XB.tailP_hiQ M.L M.ht M.wd M.i M.gO M.gQ (M.vals rs) h3
  have hg : ∀ j, h[N + j]? = (l₁ ++ (l₃ ++ l'))[j]? := fun j => by rw [← hl, List.getElem?_drop]
  refine ⟨?_, hlen, fun k hk => ?_, fun k hk => ?_⟩
  · have e : l' = (h.drop N).drop (l₁.length + l₃.length) := by
      rw [hl, ← List.append_assoc, List.drop_left' (by simp)]
    rw [e, List.drop_drop]
    congr 1
    rw [a1, a3]
    omega
  · obtain ⟨c, c', b1, b2, b3, b4⟩ := hr k hk
    refine ⟨c, c', ?_, ?_, b3, b4⟩
    · rw [show N + 7 * k + 5 = N + (7 * k + 5) by ring, hg, List.getElem?_append_left (by omega)]; exact b1
    · rw [show N + 7 * k + 6 = N + (7 * k + 6) by ring, hg, List.getElem?_append_left (by omega)]; exact b2
  · obtain ⟨x, b1, b2⟩ := hT k hk
    refine ⟨x, ?_, b2⟩
    have hnh : M.L.nh ≤ (tailOps M.L.nh M.ht M.wd M.L.ko M.L.kq M.i).length := by simp [tailOps]
    rw [show N + 7 * ℓ + k = N + (7 * ℓ + k) by ring, hg, List.getElem?_append_right (by omega), a1,
      Nat.add_sub_cancel_left,
      List.getElem?_append_left (by omega)]
    exact b1

section Levels

variable {M : Mem} {h : List Ev}
  (hS : ∀ n dst, (n, dst) ∈ reqs → ∀ cc, h[n]? = some (Ev.sample cc) → rdE2 M dst = e2OfE cc)
  (hR : ∀ n dst, (n, dst) ∈ reqs → ∀ x, h[n]? = some (Ev.read x) → rdE2 M dst = e2OfE x)

include hS

end Levels

end Lvm6.Subfield32.X
