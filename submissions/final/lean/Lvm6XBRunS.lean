-- L14 (shape B, slack ladder): the runs of the threshold pieces over `chalE2T` (`grpT_run`, `roundPT_run`,
-- `roundsPT_run`, `tailP2_hi`) and a slack mid level's segment at an offset (`mid_segS`): the twins of
-- `grp6_run`, `roundP_run`, `roundsP_run`, `tailP_hi`, `mid_seg` for `LadS`. The two-point tail's high part is its
-- first `nh` events, as in `tailP`.
import Lvm6XFrontIn
import Lvm6FXBDesc
import Lvm6WOBGW

/-!
# The runs of the slack pieces

* `grpT_run`, `roundPT_run`, **`roundsPT_run`**, **`tailP2_hi`**, **`mid_segS`** (over `XGB.RunMidS`).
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

theorem roundsPT_run {T : ℕ} : ∀ (j : ℕ) {l : List Ev} {rs : List (Rnd E2)},
    (roundsPT chalE2T T j).after l = some (.ret rs) →
    rs.length = j ∧ ∀ k < j, ∃ c c' : E, l[7 * k + 5]? = some (Ev.sample c) ∧ l[7 * k + 6]? = some (Ev.sample c') ∧
      (rs.getD k default).α = e2OfE c ∧ (rs.getD k default).β = e2OfE c'
  | 0, l, rs, h => by
    obtain ⟨rfl, h2⟩ := after_ret_eq h
    have h3 : rs = [] := VerifierProgram.ret.inj h2
    exact ⟨by simp [h3], fun k hk => absurd hk (by omega)⟩
  | j + 1, l, rs, h => by
    obtain ⟨r, l₁, l₂, rfl, h1, hA⟩ := after_bind_ret h
    obtain ⟨rs', l₃, l₄, rfl, h3, h4⟩ := after_bind_ret hA
    obtain ⟨rfl, h5⟩ := after_ret_eq h4
    have h6 : rs = r :: rs' := VerifierProgram.ret.inj h5
    subst h6
    have hl1 : l₁.length = 7 := after_length _ (follows_roundPT T) h1
    obtain ⟨hl, hv⟩ := roundsPT_run j h3
    refine ⟨by simp [hl], fun k hk => ?_⟩
    cases k with
    | zero =>
      obtain ⟨c, c', a1, a2, a3, a4⟩ := roundPT_run h1
      exact ⟨c, c', by rw [List.getElem?_append_left (by omega)]; exact a1,
        by rw [List.getElem?_append_left (by omega)]; exact a2, a3, a4⟩
    | succ k =>
      obtain ⟨c, c', a1, a2, a3, a4⟩ := hv k (by omega)
      refine ⟨c, c', ?_, ?_, by simpa using a3, by simpa using a4⟩
      · rw [List.getElem?_append_right (by omega), hl1, show 7 * (k + 1) + 5 - 7 = 7 * k + 5 by omega,
          List.append_nil]
        exact a1
      · rw [List.getElem?_append_right (by omega), hl1, show 7 * (k + 1) + 6 - 7 = 7 * k + 6 by omega,
          List.append_nil]
        exact a2

theorem tailP2_hi {n n' m' : ℕ} (L : TailIface E2 n n' m') (ht wd i TO TQ : ℕ) (vals)
    {l : List Ev} {o : TailOut2 E2 L.ko L.t n}
    (h : (tailP2 L chalE2T ht wd i TO TQ vals).after l = some (.ret o)) :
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
    obtain ⟨-, hI⟩ := after_ret_eq hH
    rw [VerifierProgram.ret.inj hI]
  intro k hk
  obtain ⟨x, h1, h2⟩ := hv k hk
  exact ⟨x, by rw [List.getElem?_append_left (by omega)]; exact h1, by rw [ho]; exact h2⟩

/-- **A slack mid level at offset `N`**: the rest is `h.drop (N + 7ℓ + |tail|)`, the rounds' challenges and the
tail's high parts are events of `h`. -/
theorem mid_segS {n ℓ n' ℓ' : ℕ} (M : MidLvS E2 WtE n ℓ n' ℓ') {h : List Ev} {N : ℕ} {rs : List (Rnd E2)}
    {o : TailOut2 E2 M.L.ko M.L.t n} {l' : List Ev} (hR : XGB.RunMidS M (h.drop N) rs o l') :
    l' = h.drop (N + 7 * ℓ + (tailOps2 M.L.nh M.ht M.wd M.L.ko M.L.kq M.i).length) ∧ rs.length = ℓ ∧
    (∀ k < ℓ, ∃ c c' : E, h[N + 7 * k + 5]? = some (Ev.sample c) ∧ h[N + 7 * k + 6]? = some (Ev.sample c') ∧
      (rs.getD k default).α = e2OfE c ∧ (rs.getD k default).β = e2OfE c') ∧
    (∀ k < M.L.nh, ∃ x, h[N + 7 * ℓ + k]? = some (Ev.read x) ∧ o.hi.getD k 0 = e2OfE x) := by
  obtain ⟨l₁, l₃, hl, h1, h3⟩ := hR
  have a1 : l₁.length = 7 * ℓ := (after_length _ (follows_roundsPT M.Tf ℓ) h1).trans (length_rounds ℓ)
  have a3 := after_length _ (follows_tailP2 M.L M.ht M.wd M.i M.TO M.TQ (M.vals rs)) h3
  obtain ⟨hlen, hr⟩ := roundsPT_run ℓ h1
  have hT := tailP2_hi M.L M.ht M.wd M.i M.TO M.TQ (M.vals rs) h3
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
    have hnh : M.L.nh ≤ (tailOps2 M.L.nh M.ht M.wd M.L.ko M.L.kq M.i).length := by simp [tailOps2]
    rw [show N + 7 * ℓ + k = N + (7 * ℓ + k) by ring, hg, List.getElem?_append_right (by omega), a1,
      Nat.add_sub_cancel_left,
      List.getElem?_append_left (by omega)]
    exact b1

end Lvm6.X
