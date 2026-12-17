-- New for P17F (LEAN stream, milestone 3 (b)): the union scheme's compiled verifier and replay are each shape's on
-- that shape's statements (`runW_congr`/`trun_congr` at the committed shapes, read off `Follows`).
import Lvm6UnionCert

/-!
# The union scheme on each shape's statements

* **`commitsIn_of_follows`**: a program following `os` commits only at the shapes of `os`'s caps.
* **`agreeA`**, **`agreeG`**: `schemeU` agrees with `schemeOf (prog6 Φ) P17` at `P17`'s committed shapes, and with
  the final shape's scheme `schemeGM` at `P17H`'s (`caps_P17_union`, `caps_P17H_union`, decided).
* **`isFH_take`**: the statement's version byte is the proof's.
* **`V_congrA`**, **`Ex_congrA`** (version ≠ 2), **`V_congrG`**, **`Ex_congrG`** (version 2).
-/

set_option autoImplicit false

namespace Lvm6.Cert

open RecursionFast Lvm.T Lvm.FS LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word

/-- **A program that follows `os` commits only at the shapes of `os`'s caps.** -/
theorem commitsIn_of_follows {K : ℕ → ℕ → Prop} :
    ∀ (p : VerifierProgram Bool) (os : List Op), Follows p os → (∀ ht w, Op.cap ht w ∈ os → K ht w) →
      CommitsIn K p
  | .ret _, _, _, _ => trivial
  | .fail, _, _, _ => trivial
  | .grind _ _, _, h, _ => h.elim
  | .read k, os, h, hk => fun x => commitsIn_of_follows (k x) os.tail (h.2 x)
      fun ht w hm => hk ht w (List.mem_of_mem_tail hm)
  | .sample k, os, h, hk => fun x => commitsIn_of_follows (k x) os.tail (h.2 x)
      fun ht w hm => hk ht w (List.mem_of_mem_tail hm)
  | .commit ht w k, os, h, hk => by
    refine ⟨hk ht w ?_, commitsIn_of_follows k os.tail h.2 fun ht' w' hm => hk ht' w' (List.mem_of_mem_tail hm)⟩
    have := h.1
    cases os with
    | nil => cases this
    | cons o r => simp only [List.head?_cons, Option.some.injEq] at this; subst this; exact List.mem_cons_self
  | .query _ _ k, os, h, hk => fun r => commitsIn_of_follows (k r) os.tail (h.2 r)
      fun ht w hm => hk ht w (List.mem_of_mem_tail hm)

/-- The caps of a schedule's operations agree with the merged list's (a decidable check). -/
def capsAgree (U A : List V.Lev) (os : List Op) : Bool :=
  os.all fun o => match o with
    | .cap ht w => V.capOfL U ht w == V.capOfL A ht w && V.occL U ht w == V.occL A ht w
    | _ => true

theorem capsAgree_mem {U A : List V.Lev} {os : List Op} (h : capsAgree U A os = true) {ht w : ℕ}
    (hm : Op.cap ht w ∈ os) : V.capOfL U ht w = V.capOfL A ht w ∧ V.occL U ht w = V.occL A ht w := by
  have := List.all_eq_true.mp h _ hm
  simpa using this

theorem caps_P17_union : capsAgree (P17.levs ++ P17H.levs) P17.levs (opsOf P17.levs (sched6 P17)) = true := by
  decide +kernel

theorem caps_P17H_union : capsAgree (P17.levs ++ P17H.levs) P17H.levs (opsOf P17H.levs (sched6 P17H)) = true := by
  decide +kernel

/-- **The final shape's scheme** at the magic `MAGIC_F`: `schemeOf` at `P17H` with the check at `magicF`. -/
def schemeGM (prog : Shape → Digest → List UInt8 → VerifierProgram Bool) (vk : Digest) : Scheme :=
  { schemeOf prog P17H vk with
    ok := fun c x => V.hdrOkWithM V.magicF leafStmt nodeStmt (toV P17H).nStar vk c ⟨x.toArray⟩ }

/-- H3: **a statement's run of `schemeU` agrees with `P17`'s scheme** at `P17`'s committed shapes, off version 2
(its read widths are the union's `rw`, `P17`'s). -/
theorem agreeA (Φ : Phases) (vk : Digest) (x : List UInt8) (hx : V.isFH x = false) :
    Scheme.AgreeOn ((schemeU Φ vk).atS x) (schemeOf (prog6 Φ) P17 vk)
      (fun ht w => Op.cap ht w ∈ opsOf P17.levs (sched6 P17)) where
  decE := rfl
  decK := rfl
  chal := rfl
  rw := by
    show (schemeU Φ vk).rwAt x = V.rwOf (sched6 P17)
    unfold Scheme.rwAt
    show (match (if V.isFH x = true then some (V.rwOf (sched6 P17H)) else none) with
      | none => V.rwOf (sched6 P17) | some r => fun n => max 1 (r n)) = _
    rw [hx]; rfl
  cap ht w hm := (capsAgree_mem caps_P17_union hm).1
  occ ht w hm := (capsAgree_mem caps_P17_union hm).2

/-- H3: **a version-2 statement's run of `schemeU` agrees with the final shape's scheme** at `P17H`'s committed
shapes (its read widths are `P17H`'s, `rwX`). -/
theorem agreeG (Φ : Phases) (vk : Digest) (x : List UInt8) (hx : V.isFH x = true) :
    Scheme.AgreeOn ((schemeU Φ vk).atS x) (schemeGM (prog6 Φ) vk)
      (fun ht w => Op.cap ht w ∈ opsOf P17H.levs (sched6 P17H)) where
  decE := rfl
  decK := rfl
  chal := rfl
  rw := by
    show (schemeU Φ vk).rwAt x = V.rwOf (sched6 P17H)
    unfold Scheme.rwAt
    show (match (if V.isFH x = true then some (V.rwOf (sched6 P17H)) else none) with
      | none => V.rwOf (sched6 P17) | some r => fun n => max 1 (r n)) = _
    rw [hx]
    funext n
    exact Nat.max_eq_right (V.rwOf_pos _ n)
  cap ht w hm := (capsAgree_mem caps_P17H_union hm).1
  occ ht w hm := (capsAgree_mem caps_P17H_union hm).2

/-- **The statement's version byte is the proof's** (the header is the first `hdrLen ≥ 8` bytes). -/
theorem isFH_take (π : Proof) (n : ℕ) (hn : 8 ≤ n) : V.isFH (π.data.toList.take n) = V.isF π := by
  simp only [V.isFH, V.isF, List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?, List.getElem?_take,
    show 7 < n by omega, if_true, Array.getElem?_toList]

/-- The union scheme's header split is `P17`'s. -/
theorem hdr_schemeU (Φ : Phases) (vk : Digest) (π : Proof) : (schemeU Φ vk).hdr π = V.hdr6 (toV P17) π := rfl

theorem hdr6_some {π : Proof} {x body : List UInt8} (e : V.hdr6 (toV P17) π = some (x, body)) :
    x = π.data.toList.take 824 := by
  unfold V.hdr6 at e
  split at e
  · cases e; rfl
  · cases e

/-- The compiled verifier on a proof whose header splits as `(x, body)`. -/
theorem Scheme_V_some (S : Scheme) {π : Proof} {x : S.Stmt} {body : Bytes} (h : S.hdr π = some (x, body))
    (c : Digest) : S.V c π = if S.preOk c x then
      OProg.query (toQ S.q0) fun a₀ => OProg.query (S.seedQ a₀ x) fun st => (S.atS x).runW 0 (S.P x) st [] [] body
      else OProg.ret false := by
  unfold Scheme.V; rw [h]

/-- The compiled verifier on a proof without a header. -/
theorem Scheme_V_none (S : Scheme) {π : Proof} (h : S.hdr π = none) (c : Digest) : S.V c π = OProg.ret false := by
  unfold Scheme.V; rw [h]

/-- The specification extractor on a proof whose header splits as `(x, body)`. -/
theorem Scheme_Ex_some (S : Scheme) {W' : Type} (ext : Digest → S.Stmt → List Ev → W') {π : Proof} {x : S.Stmt}
    {body : Bytes} (h : S.hdr π = some (x, body)) (c : Digest) (L : Log) : S.Ex ext c π L = if S.preOk c x then
      (L.find? fun e => e.1 = toQ S.q0).bind fun e₀ =>
      (L.find? fun e => e.1 = S.seedQ e₀.2 x).bind fun e₁ =>
      ((S.atS x).trun L (S.P x) e₁.2 [] [] body []).bind fun r => if r.1 then some (ext c x r.2) else none
      else none := by
  unfold Scheme.Ex; rw [h]

theorem Scheme_Ex_none (S : Scheme) {W' : Type} (ext : Digest → S.Stmt → List Ev → W') {π : Proof}
    (h : S.hdr π = none) (c : Digest) (L : Log) : S.Ex ext c π L = none := by
  unfold Scheme.Ex; rw [h]

/-- **Off version 2, the union scheme's compiled verifier is `P17`'s.** -/
theorem V_congrA (Φ : Phases) (hF : PhasesFollow Φ P17) (vk c : Digest) (π : Proof) (hf : V.isF π = false) :
    (schemeU Φ vk).V c π = (schemeOf (prog6 Φ) P17 vk).V c π := by
  rcases e : V.hdr6 (toV P17) π with _ | ⟨x, body⟩
  · rw [Scheme_V_none (schemeU Φ vk) e, Scheme_V_none (schemeOf (prog6 Φ) P17 vk) e]
  · rw [Scheme_V_some (schemeU Φ vk) (x := x) e, Scheme_V_some (schemeOf (prog6 Φ) P17 vk) (x := x) e]
    erw [Scheme.atS_eq (schemeOf (prog6 Φ) P17 vk) rfl]
    have hx := hdr6_some e
    have hfx : V.isFH x = false := by rw [hx, isFH_take π 824 (by norm_num)]; exact hf
    have hpre : (schemeU Φ vk).preOk c x = (schemeOf (prog6 Φ) P17 vk).preOk c x := by
      simp only [Scheme.preOk]
      show ((if V.isFH x = true then _ else _) && _) = _
      rw [hfx]; rfl
    have hP : (schemeU Φ vk).P x = prog6 Φ P17 vk x := by
      show (if V.isFH x = true then _ else _) = _
      rw [hfx]; rfl
    rw [hpre, hP]
    split
    · refine congrArg (OProg.query _) (funext fun a₀ => congrArg (OProg.query _) (funext fun st => ?_))
      exact Scheme.runW_congr (agreeA Φ vk x hfx) _
        (commitsIn_of_follows _ _ (prog6_sched Φ hF vk x) fun _ _ h => h) 0 st [] [] body (by simp)
    · rfl

/-- **Off version 2, the union scheme's specification extractor is `P17`'s.** -/
theorem Ex_congrA (Φ : Phases) (hF : PhasesFollow Φ P17) (vk c : Digest) (π : Proof) (hf : V.isF π = false)
    {W' : Type} (ext : Digest → List UInt8 → List Ev → W') (L : Log) :
    (schemeU Φ vk).Ex ext c π L = (schemeOf (prog6 Φ) P17 vk).Ex ext c π L := by
  rcases e : V.hdr6 (toV P17) π with _ | ⟨x, body⟩
  · rw [Scheme_Ex_none (schemeU Φ vk) ext e, Scheme_Ex_none (schemeOf (prog6 Φ) P17 vk) ext e]
  · rw [Scheme_Ex_some (schemeU Φ vk) ext (x := x) e, Scheme_Ex_some (schemeOf (prog6 Φ) P17 vk) ext (x := x) e]
    erw [Scheme.atS_eq (schemeOf (prog6 Φ) P17 vk) rfl]
    have hx := hdr6_some e
    have hfx : V.isFH x = false := by rw [hx, isFH_take π 824 (by norm_num)]; exact hf
    have hpre : (schemeU Φ vk).preOk c x = (schemeOf (prog6 Φ) P17 vk).preOk c x := by
      simp only [Scheme.preOk]
      show ((if V.isFH x = true then _ else _) && _) = _
      rw [hfx]; rfl
    have hP : (schemeU Φ vk).P x = prog6 Φ P17 vk x := by
      show (if V.isFH x = true then _ else _) = _
      rw [hfx]; rfl
    rw [hpre, hP]
    split
    · congr 1; funext e₀; congr 1; funext e₁
      rw [Scheme.trun_congr (agreeA Φ vk x hfx) L _
        (commitsIn_of_follows _ _ (prog6_sched Φ hF vk x) fun _ _ h => h) e₁.2 [] [] body [] (by simp)]
      rfl
    · rfl

/-- **On version 2, the union scheme's compiled verifier is the final shape's.** -/
theorem V_congrG (Φ : Phases) (hF : PhasesFollow Φ P17H) (vk c : Digest) (π : Proof) (hf : V.isF π = true) :
    (schemeU Φ vk).V c π = (schemeGM (prog6 Φ) vk).V c π := by
  rcases e : V.hdr6 (toV P17) π with _ | ⟨x, body⟩
  · rw [Scheme_V_none (schemeU Φ vk) e, Scheme_V_none (schemeGM (prog6 Φ) vk) e]
  · rw [Scheme_V_some (schemeU Φ vk) (x := x) e, Scheme_V_some (schemeGM (prog6 Φ) vk) (x := x) e]
    erw [Scheme.atS_eq (schemeGM (prog6 Φ) vk) rfl]
    have hx := hdr6_some e
    have hfx : V.isFH x = true := by rw [hx, isFH_take π 824 (by norm_num)]; exact hf
    have hpre : (schemeU Φ vk).preOk c x = (schemeGM (prog6 Φ) vk).preOk c x := by
      simp only [Scheme.preOk]
      show ((if V.isFH x = true then _ else _) && _) = _
      rw [hfx]; rfl
    have hP : (schemeU Φ vk).P x = prog6 Φ P17H vk x := by
      show (if V.isFH x = true then _ else _) = _
      rw [hfx]; rfl
    rw [hpre, hP]
    split
    · refine congrArg (OProg.query _) (funext fun a₀ => congrArg (OProg.query _) (funext fun st => ?_))
      exact Scheme.runW_congr (agreeG Φ vk x hfx) _
        (commitsIn_of_follows _ _ (prog6_sched Φ hF vk x) fun _ _ h => h) 0 st [] [] body (by simp)
    · rfl

/-- **On version 2, the union scheme's specification extractor is the final shape's.** -/
theorem Ex_congrG (Φ : Phases) (hF : PhasesFollow Φ P17H) (vk c : Digest) (π : Proof) (hf : V.isF π = true)
    {W' : Type} (ext : Digest → List UInt8 → List Ev → W') (L : Log) :
    (schemeU Φ vk).Ex ext c π L = (schemeGM (prog6 Φ) vk).Ex ext c π L := by
  rcases e : V.hdr6 (toV P17) π with _ | ⟨x, body⟩
  · rw [Scheme_Ex_none (schemeU Φ vk) ext e, Scheme_Ex_none (schemeGM (prog6 Φ) vk) ext e]
  · rw [Scheme_Ex_some (schemeU Φ vk) ext (x := x) e, Scheme_Ex_some (schemeGM (prog6 Φ) vk) ext (x := x) e]
    erw [Scheme.atS_eq (schemeGM (prog6 Φ) vk) rfl]
    have hx := hdr6_some e
    have hfx : V.isFH x = true := by rw [hx, isFH_take π 824 (by norm_num)]; exact hf
    have hpre : (schemeU Φ vk).preOk c x = (schemeGM (prog6 Φ) vk).preOk c x := by
      simp only [Scheme.preOk]
      show ((if V.isFH x = true then _ else _) && _) = _
      rw [hfx]; rfl
    have hP : (schemeU Φ vk).P x = prog6 Φ P17H vk x := by
      show (if V.isFH x = true then _ else _) = _
      rw [hfx]; rfl
    rw [hpre, hP]
    split
    · congr 1; funext e₀; congr 1; funext e₁
      rw [Scheme.trun_congr (agreeG Φ vk x hfx) L _
        (commitsIn_of_follows _ _ (prog6_sched Φ hF vk x) fun _ _ h => h) e₁.2 [] [] body [] (by simp)]
      rfl
    · rfl

end Lvm6.Cert
