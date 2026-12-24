-- New for P17F (LEAN stream, milestone 3 (b)): the compiled verifier and its replay depend on a scheme's cap
-- levels and occupied words only at the commitment shapes the program commits to. Two schemes with the same
-- decoders, challenges and read widths whose `capOf`/`occ` agree on those shapes run every such program alike.
import LvmCompile

/-!
# Scheme congruence at the committed shapes

* **`CommitsIn K p`**: every commitment `p` can make is at a shape `(ht, w)` with `K ht w`.
* **`Scheme.AgreeOn S S' K`**: `S`, `S'` have the same `decE`, `decK`, `chal`, `rw`, and the same `capOf`, `occ` on `K`.
* **`runW_congr`**, **`trun_congr`**: the compiled run and the replay on a log agree for such a program, from
  commitment records whose shapes are in `K`.
-/

set_option autoImplicit false

namespace Lvm.FS

open LeanVM.Parameters RecursionFast
open LeanVM.Protocol.Compile hiding Proof

/-- **Every commitment the program can make is at a shape in `K`.** -/
def CommitsIn (K : ℕ → ℕ → Prop) : VerifierProgram Bool → Prop
  | .ret _ => True
  | .fail => True
  | .read k => ∀ x, CommitsIn K (k x)
  | .sample k => ∀ c, CommitsIn K (k c)
  | .grind _ k => CommitsIn K k
  | .commit ht w k => K ht w ∧ CommitsIn K k
  | .query _ _ k => ∀ r, CommitsIn K (k r)

namespace Scheme

/-- **Two schemes agree at the shapes `K`.** -/
structure AgreeOn (S S' : Scheme) (K : ℕ → ℕ → Prop) : Prop where
  decE : S.decE = S'.decE
  decK : S.decK = S'.decK
  chal : S.chal = S'.chal
  rw : S.rw = S'.rw
  cap : ∀ ht w, K ht w → S.capOf ht w = S'.capOf ht w
  occ : ∀ ht w, K ht w → S.occ ht w = S'.occ ht w

variable {S S' : Scheme} {K : ℕ → ℕ → Prop}

theorem capI_congr (hA : AgreeOn S S' K) {ht w : ℕ} (hk : K ht w) (b : Bytes) :
    S.capI ht w b = S'.capI ht w b := by
  simp only [capI, capBytes, hA.cap ht w hk]

theorem capBytes_congr (hA : AgreeOn S S' K) {ht w : ℕ} (hk : K ht w) : S.capBytes ht w = S'.capBytes ht w := by
  simp only [capBytes, hA.cap ht w hk]

theorem lb_congr (hA : AgreeOn S S' K) {ci : CapI} (hk : K ci.ht ci.wd) : S.lb ci = S'.lb ci := by
  simp only [lb, hA.occ _ _ hk]

theorem padRow_congr (hA : AgreeOn S S' K) {ci : CapI} (hk : K ci.ht ci.wd) (b : Bytes) :
    S.padRow ci b = S'.padRow ci b := by
  simp only [padRow, hA.occ _ _ hk, hA.decK]

theorem openOne_congr (hA : AgreeOn S S' K) {ci : CapI} (hk : K ci.ht ci.wd) (p : ℕ) (body : Bytes) :
    S.openOne ci p body = S'.openOne ci p body := by
  simp only [openOne, lb_congr hA hk, padRow_congr hA hk]

theorem openAll_congr (hA : AgreeOn S S' K) {ci : CapI} (hk : K ci.ht ci.wd) :
    ∀ (ps : List ℕ) (body : Bytes), S.openAll ci ps body = S'.openAll ci ps body
  | [], _ => rfl
  | p :: ps, body => by
    simp only [openAll, openOne_congr hA hk, openAll_congr hA hk ps]

/-- **The compiled runs agree.** -/
theorem runW_congr (hA : AgreeOn S S' K) :
    ∀ (p : VerifierProgram Bool), CommitsIn K p → ∀ (n : ℕ) (st : Digest) (buf : Bytes) (caps : List CapI)
      (body : Bytes), (∀ ci ∈ caps, K ci.ht ci.wd) →
      S.runW n p st buf caps body = S'.runW n p st buf caps body
  | .ret _, _, _, _, _, _, _, _ => rfl
  | .fail, _, _, _, _, _, _, _ => rfl
  | .grind _ _, _, _, _, _, _, _, _ => rfl
  | .read k, hp, n, st, buf, caps, body, hc => by
    simp only [runW, hA.rw, hA.decE]
    split
    · rfl
    · exact runW_congr hA _ (hp _) _ _ _ _ _ hc
  | .sample k, hp, n, st, buf, caps, body, hc => by
    simp only [runW, hA.chal]
    split
    · congr 1
      funext a
      exact runW_congr hA _ (hp _) _ _ _ _ _ hc
    · rfl
  | .commit ht w k, hp, n, st, buf, caps, body, hc => by
    simp only [runW, capBytes_congr hA hp.1, capI_congr hA hp.1]
    split
    · rfl
    · refine runW_congr hA _ hp.2 _ _ _ _ _ fun ci hci => ?_
      rcases List.mem_append.mp hci with h | h
      · exact hc ci h
      · rw [List.mem_singleton] at h
        subst h
        exact hp.1
  | .query i ps k, hp, n, st, buf, caps, body, hc => by
    simp only [runW]
    cases hci : caps[i]? with
    | none => rfl
    | some ci =>
      have hk : K ci.ht ci.wd := hc ci (List.mem_of_getElem? hci)
      simp only [openAll_congr hA hk]
      congr 1
      funext r
      rcases r with _ | ⟨rows, rest⟩
      · rfl
      · exact runW_congr hA _ (hp _) _ _ _ _ _ hc

theorem wordOf_congr (hA : AgreeOn S S' K) (L : Log) {ci : CapI} (hk : K ci.ht ci.wd) :
    S.wordOf L ci = S'.wordOf L ci := by
  funext p
  simp only [wordOf, padRow_congr hA hk]

/-- **The replays on a log agree.** -/
theorem trun_congr (hA : AgreeOn S S' K) (L : Log) :
    ∀ (p : VerifierProgram Bool), CommitsIn K p → ∀ (st : Digest) (buf : Bytes) (caps : List CapI)
      (body : Bytes) (h : List Ev), (∀ ci ∈ caps, K ci.ht ci.wd) →
      S.trun L p st buf caps body h = S'.trun L p st buf caps body h
  | .ret _, _, _, _, _, _, _, _ => rfl
  | .fail, _, _, _, _, _, _, _ => rfl
  | .grind _ _, _, _, _, _, _, _, _ => rfl
  | .read k, hp, st, buf, caps, body, h, hc => by
    simp only [trun, hA.rw, hA.decE]
    split
    · rfl
    · exact trun_congr hA L _ (hp _) _ _ _ _ _ hc
  | .sample k, hp, st, buf, caps, body, h, hc => by
    simp only [trun, hA.chal]
    split
    · congr 1
      funext e
      exact trun_congr hA L _ (hp _) _ _ _ _ _ hc
    · rfl
  | .commit ht w k, hp, st, buf, caps, body, h, hc => by
    simp only [trun, capBytes_congr hA hp.1, capI_congr hA hp.1]
    split
    · rfl
    · rw [wordOf_congr hA L (ci := S'.capI ht w body) (by simpa [capI] using hp.1)]
      refine trun_congr hA L _ hp.2 _ _ _ _ _ fun ci hci => ?_
      rcases List.mem_append.mp hci with h | h
      · exact hc ci h
      · rw [List.mem_singleton] at h
        subst h
        simpa [capI] using hp.1
  | .query i ps k, hp, st, buf, caps, body, h, hc => by
    simp only [trun]
    cases hci : caps[i]? with
    | none => rfl
    | some ci =>
      have hk : K ci.ht ci.wd := hc ci (List.mem_of_getElem? hci)
      simp only [openAll_congr hA hk]
      congr 1
      funext r
      rcases r with _ | ⟨rows, rest⟩
      · rfl
      · exact trun_congr hA L _ (hp _) _ _ _ _ _ hc

end Scheme

end Lvm.FS
