-- Shape B (slack ladder): the runs of the threshold pieces over `chalE2T` (`grpT_run`, `roundPT_run`,
-- `tailP2_hi`). Used by `Subfield32GlueXBRunS`.
import Lvm6XFill
import Lvm6XFrontIn
import Lvm6WhirSR
import Lvm6WhirST

/-!
# The runs of the slack pieces

* `grpT_run`, `roundPT_run`, **`tailP2_hi`**.
-/

set_option autoImplicit false

namespace Lvm6.X

open RecursionFast Lvm Lvm.X Lvm.FS Lvm6.Whir
open LeanVM.Protocol.Compile (Ev VerifierProgram)
open LeanVM.Parameters (E E2 e2OfE)

theorem grpT_run {T k : ℕ} {l : List Ev} {ys : List E2} (h : (chalE2T.grpT T k).after l = some (.ret ys)) :
    ∃ (x c : E) (cs : List E), l = Ev.read x :: Ev.sample c :: cs.map Ev.sample ∧ cs.length = k ∧
      ys = e2OfE c :: cs.map e2OfE := by
  change (grp6P (powOKT T) k).after l = some (.ret ys) at h
  rcases l with _ | ⟨e, es⟩
  · simp [grp6P, VerifierProgram.after, VerifierProgram.readScalar, VerifierProgram.bind] at h
  · cases e <;> simp [grp6P, VerifierProgram.after, VerifierProgram.readScalar,
      VerifierProgram.bind] at h
    rename_i x
    rcases es with _ | ⟨e, es⟩
    · simp [draws6P, VerifierProgram.after] at h
    · cases e <;> simp [draws6P, VerifierProgram.after] at h
      rename_i c
      split at h
      · obtain ⟨cs, l', hlen, rfl, hf⟩ := drawN_run k es h
        obtain ⟨rfl, hr⟩ := after_ret_eq hf
        exact ⟨x, c, cs, by simp, hlen,
          (by simpa using hr.symm : e2OfE c :: cs.map e2OfE = ys).symm⟩
      · cases es <;> simp [VerifierProgram.after] at h

theorem roundPT_run {T : ℕ} {l : List Ev} {r : Rnd E2} (h : (roundPT chalE2T T).after l = some (.ret r)) :
    ∃ c c' : E, l[5]? = some (Ev.sample c) ∧ l[6]? = some (Ev.sample c') ∧ r.α = e2OfE c ∧ r.β = e2OfE c' := by
  obtain ⟨_, l₁, r₁, rfl, h1, hA⟩ := after_bind_ret h
  obtain ⟨_, rfl, -⟩ := readF_run h1
  obtain ⟨_, l₂, r₂, rfl, h2, hB⟩ := after_bind_ret hA
  obtain ⟨_, rfl, -⟩ := readF_run h2
  obtain ⟨_, l₃, r₃, rfl, h3, hC⟩ := after_bind_ret hB
  obtain ⟨_, rfl, -⟩ := readF_run h3
  obtain ⟨_, l₄, r₄, rfl, h4, hD⟩ := after_bind_ret hC
  obtain ⟨_, rfl, -⟩ := readF_run h4
  obtain ⟨v, l₅, r₅, rfl, h5, hE⟩ := after_bind_ret hD
  obtain ⟨x, c, cs, rfl, hlen, rfl⟩ := grpT_run h5
  obtain ⟨rfl, h6⟩ := after_ret_eq hE
  match cs, hlen with
  | [c'], _ =>
    have h7 := (VerifierProgram.ret.inj h6).symm
    subst h7
    exact ⟨c, c', by simp, by simp, rfl, rfl⟩

theorem tailP2_hi {n n' m' : ℕ} (L : TailIface E2 n n' m') (ht wd i TO TQ TLam nBind : ℕ)
    (rowBind : List (List LeanVM.Parameters.K) → List E2) (vals)
    {l : List Ev} {o : TailOut2 E2 L.ko L.t n}
    (h : (tailP2 L chalE2T ht wd i TO TQ TLam nBind rowBind vals).after l = some (.ret o)) :
    ∀ k < L.nh, ∃ x, l[k]? = some (Ev.read x) ∧ o.hi.getD k 0 = e2OfE x := by
  obtain ⟨hi, l₁, l₂, rfl, h1, hA⟩ := after_bind_ret h
  obtain ⟨hl, hv⟩ := readFs_run L.nh h1
  have ho : o.hi = hi := by
    obtain ⟨_, _, l₃, rfl, -, hB⟩ := after_bind_ret hA
    obtain ⟨_, _, l₄, rfl, -, hC⟩ := after_bind_ret hB
    obtain ⟨_, _, l₅, rfl, -, hD⟩ := after_bind_ret hC
    obtain ⟨_, _, l₆, rfl, -, hE⟩ := after_bind_ret hD
    obtain ⟨_, _, l₇, rfl, -, hF⟩ := after_bind_ret hE
    obtain ⟨_, _, l₈, rfl, -, hG⟩ := after_bind_ret hF
    obtain ⟨_, _, l₉, rfl, -, hH⟩ := after_bind_ret hG
    obtain ⟨_, _, l₁₀, rfl, -, hI⟩ := after_bind_ret hH
    obtain ⟨_, _, l₁₁, rfl, -, hJ⟩ := after_bind_ret hI
    obtain ⟨_, _, l₁₂, rfl, -, hK⟩ := after_bind_ret hJ
    obtain ⟨-, hL⟩ := after_ret_eq hK
    rw [VerifierProgram.ret.inj hL]
  intro k hk
  obtain ⟨x, h1, h2⟩ := hv k hk
  exact ⟨x, by rw [List.getElem?_append_left (by omega)]; exact h1, by rw [ho]; exact h2⟩

end Lvm6.X
