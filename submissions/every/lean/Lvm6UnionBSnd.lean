-- New for H6 (L2, shape B): the final union scheme of `P17` and shape B over the deployed scheme `schemeU`, its
-- knowledge certificate by cases (`kcert3`: the deployed `P17` certificate into the final relation off version 3,
-- shape B's on it), and the soundness of the final `S` branch `VScU3 VSB` (`VSB` on version 3, the deployed `VSc6`
-- otherwise) from shape B's obligations. `P17H` is dropped: its level-0 key `(22, 64)` collides with shape B's
-- (`levsB`, occupied words 46 vs 18), and the stream's last step is shape B. Version-2 statements fail the header
-- check (`schemeU1`), so the union scheme never accepts them. Off version 3 every step is the deployed argument
-- (`refA`, `extA`) through congruences; the extraction re-runs `final_law`/`final_good` at the final certificate.
import Lvm6UnionBV
import Lvm6UnionBCongr
import Lvm6UnionSnd
import Lvm6FormatP17B
import Lvm6Fmt

/-!
# The final certificate (P17 + B)

* `levs3` (`P17`'s and `levsB P17B`), **`schemeU1`** (`schemeU` whose check rejects version 2), `r3`,
  **`scheme3 Φ vk P₂ ok₂`** (`UB.mk3` over `schemeU1` at `isBH`), **`schemeBU Φ vk P₂ ok₂`**.
* `caps3_P17`, `caps3_P17B` (kernel), `agree3A`, `agree3B`; **`V3_off`**, **`V3_v2`**, **`V3_on`**, `Ex3_off`, `Ex3_on`.
* **`K1`** (the deployed `P17` certificate `kcertU` into the final relation, on `schemeU1`, without doom or luck on
  the version-2 statements it never accepts: `KCert.restrict`), **`K3`**, `εFS_K3`, **`fmt3`** (the message format:
  `P17`'s, `P17H`'s and shape B's operation lists, `Lvm6Fmt`).
* `ext_of_avail3`, **`extA3`**, **`sSoundU3_on`**.
-/

set_option autoImplicit false

namespace Lvm6.Cert

open RecursionFast Lvm.T Lvm.FS Lvm.X LeanVM.Parameters
open RecursionFast.WitnessSending (decode)
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.X (ExtSpec6 pick6 EX6D EX6 G6)
open scoped NNReal ENNReal

/-! ## The scheme -/

/-- The final union's levels: `P17`'s, then shape B's (`levsB`; the colliding key `(19, 32)` agrees). -/
def levs3 : List V.Lev := P17.levs ++ levsB P17B

/-- **The deployed scheme without version 2**: `schemeU` whose header check rejects version-2 statements. -/
def schemeU1 (Φ : Phases) (vk : Digest) : Scheme :=
  { schemeU Φ vk with ok := fun c x => !V.isFH x && (schemeU Φ vk).ok c x }

/-- The final read widths: `sched6B P17B`'s on version 3, `schemeU`'s otherwise. -/
def r3 (Φ : Phases) (vk : Digest) (x : List UInt8) : Option (ℕ → ℕ) :=
  if isBH x then some (V.rwOf (sched6B P17B)) else (schemeU Φ vk).rwX x

/-- **The final union scheme**: `schemeU1 Φ vk` off version 3, the program `P₂` with the check `ok₂` on it. -/
def scheme3 (Φ : Phases) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool) (ok₂ : Digest → List UInt8 → Bool) :
    Scheme :=
  UB.mk3 (schemeU1 Φ vk) isBH P₂ ok₂ (V.capOfL levs3) (V.occL levs3) (r3 Φ vk)

/-- **Shape B's scheme in the union's statement format**: `levsB P17B`'s caps and occupied words, `sched6B P17B`'s
widths. -/
def schemeBU (Φ : Phases) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool) (ok₂ : Digest → List UInt8 → Bool) :
    Scheme :=
  UB.mkB (schemeU1 Φ vk) P₂ ok₂ (V.capOfL (levsB P17B)) (V.occL (levsB P17B))
    (fun _ => some (V.rwOf (sched6B P17B)))

theorem caps3_P17 : capsAgree levs3 P17.levs (opsOf P17.levs (sched6 P17)) = true := by
  unfold levs3; decide +kernel

theorem caps3_P17B : capsAgree levs3 (levsB P17B) (opsOf (levsB P17B) (sched6B P17B)) = true := by
  unfold levs3; decide +kernel

section Agree

variable (Φ : Phases) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool) (ok₂ : Digest → List UInt8 → Bool)

/-- **Off versions 2 and 3, `scheme3` agrees with `schemeU1`** at `P17`'s committed shapes. -/
theorem agree3A (x : List UInt8) (hb : isBH x = false) :
    Scheme.AgreeOn ((scheme3 Φ vk P₂ ok₂).atS x) ((schemeU1 Φ vk).atS x)
      (fun ht w => Op.cap ht w ∈ opsOf P17.levs (sched6 P17)) where
  decE := rfl
  decK := rfl
  chal := rfl
  rw := by
    show (scheme3 Φ vk P₂ ok₂).rwAt x = (schemeU1 Φ vk).rwAt x
    unfold Scheme.rwAt
    show (match r3 Φ vk x with | none => (schemeU Φ vk).rw | some r => fun n => max 1 (r n)) =
      (match (schemeU Φ vk).rwX x with | none => (schemeU Φ vk).rw | some r => fun n => max 1 (r n))
    rw [r3, hb]
    rfl
  cap ht w hm := ((capsAgree_mem caps3_P17 hm).1).trans (capsAgree_mem caps_P17_union hm).1.symm
  occ ht w hm := ((capsAgree_mem caps3_P17 hm).2).trans (capsAgree_mem caps_P17_union hm).2.symm

/-- **On version 3, `scheme3` agrees with shape B's scheme** at `levsB P17B`'s committed shapes. -/
theorem agree3B (x : List UInt8) (hb : isBH x = true) :
    Scheme.AgreeOn ((scheme3 Φ vk P₂ ok₂).atS x) ((schemeBU Φ vk P₂ ok₂).atS x)
      (fun ht w => Op.cap ht w ∈ opsOf (levsB P17B) (sched6B P17B)) where
  decE := rfl
  decK := rfl
  chal := rfl
  rw := by
    show (scheme3 Φ vk P₂ ok₂).rwAt x = (schemeBU Φ vk P₂ ok₂).rwAt x
    unfold Scheme.rwAt
    show (match r3 Φ vk x with | none => (schemeU Φ vk).rw | some r => fun n => max 1 (r n)) = _
    rw [r3, hb]
    rfl
  cap ht w hm := (capsAgree_mem caps3_P17B hm).1
  occ ht w hm := (capsAgree_mem caps3_P17B hm).2

end Agree

/-! ## Congruences -/

theorem isBH_of_hdr {π : Proof} {x body : List UInt8} (e : V.hdr6 (toV P17) π = some (x, body)) :
    isBH x = isB π := by
  rw [hdr6_some e, isBH_take π 824 (by norm_num)]

theorem isFH_of_hdr {π : Proof} {x body : List UInt8} (e : V.hdr6 (toV P17) π = some (x, body)) :
    V.isFH x = V.isF π := by
  rw [hdr6_some e, isFH_take π 824 (by norm_num)]

/-- Every program commits at shapes in the trivial set. -/
theorem commitsIn_true : ∀ p : VerifierProgram Bool, CommitsIn (fun _ _ => True) p
  | .ret _ => trivial
  | .fail => trivial
  | .read k => fun x => commitsIn_true (k x)
  | .sample k => fun c => commitsIn_true (k c)
  | .grind _ k => commitsIn_true k
  | .commit _ _ k => ⟨trivial, commitsIn_true k⟩
  | .query _ _ k => fun r => commitsIn_true (k r)

/-- `schemeU1` and `schemeU` agree everywhere but the header check. -/
theorem agreeU1 (Φ : Phases) (vk : Digest) (x : List UInt8) :
    Scheme.AgreeOn ((schemeU1 Φ vk).atS x) ((schemeU Φ vk).atS x) (fun _ _ => True) :=
  ⟨rfl, rfl, rfl, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- **Off version 2, `schemeU1`'s compiled verifier is `schemeU`'s.** -/
theorem VU1_off (Φ : Phases) (vk c : Digest) (π : Proof) (hf : V.isF π = false) :
    (schemeU1 Φ vk).V c π = (schemeU Φ vk).V c π := by
  rcases e : V.hdr6 (toV P17) π with _ | ⟨x, body⟩
  · exact (UB.V_none (schemeU1 Φ vk) (π := π) e c).trans (UB.V_none (schemeU Φ vk) (π := π) e c).symm
  · rw [UB.V_some (schemeU1 Φ vk) (π := π) (x := x) e, UB.V_some (schemeU Φ vk) (π := π) (x := x) e]
    have hfx : V.isFH x = false := by rw [isFH_of_hdr e]; exact hf
    have hpre : (schemeU1 Φ vk).preOk c x = (schemeU Φ vk).preOk c x := by
      simp only [Scheme.preOk]
      show ((!V.isFH x && _) && _) = _
      rw [hfx]; rfl
    rw [hpre]
    split
    · refine congrArg (OProg.query _) (funext fun a₀ => congrArg (OProg.query _) (funext fun st => ?_))
      exact Scheme.runW_congr (agreeU1 Φ vk x) _ (commitsIn_true _) 0 st [] [] body (by simp)
    · rfl

/-- **Off version 2, `schemeU1`'s specification extractor is `schemeU`'s.** -/
theorem ExU1_off (Φ : Phases) (vk : Digest) {W' : Type} (ext : Digest → List UInt8 → List Ev → W') (c : Digest)
    (π : Proof) (L : Log) (hf : V.isF π = false) : (schemeU1 Φ vk).Ex ext c π L = (schemeU Φ vk).Ex ext c π L := by
  rcases e : V.hdr6 (toV P17) π with _ | ⟨x, body⟩
  · exact (UB.Ex_none (schemeU1 Φ vk) ext (π := π) e c L).trans (UB.Ex_none (schemeU Φ vk) ext (π := π) e c L).symm
  · rw [UB.Ex_some (schemeU1 Φ vk) ext (π := π) (x := x) e, UB.Ex_some (schemeU Φ vk) ext (π := π) (x := x) e]
    have hfx : V.isFH x = false := by rw [isFH_of_hdr e]; exact hf
    have hpre : (schemeU1 Φ vk).preOk c x = (schemeU Φ vk).preOk c x := by
      simp only [Scheme.preOk]
      show ((!V.isFH x && _) && _) = _
      rw [hfx]; rfl
    rw [hpre]
    split
    · congr 1; funext e₀; congr 1; funext e₁
      rw [Scheme.trun_congr (agreeU1 Φ vk x) L _ (commitsIn_true _) e₁.2 [] [] body [] (by simp)]
      try rfl
    · rfl

/-- The deployed `P17` program commits at `P17`'s shapes on a version-1 statement. -/
theorem commitsU1 (Φ : Phases) (hF17 : PhasesFollow Φ P17) (vk : Digest) (x : List UInt8)
    (hf : V.isFH x = false) :
    CommitsIn (fun ht w => Op.cap ht w ∈ opsOf P17.levs (sched6 P17)) ((schemeU1 Φ vk).P x) := by
  show CommitsIn _ ((schemeU Φ vk).P x)
  rw [schemeU_P, progU, shOf, hf]
  exact commitsIn_of_follows _ _ (prog6_sched Φ hF17 vk x) fun _ _ h => h

theorem agreeOff (Φ : Phases) (hF17 : PhasesFollow Φ P17) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool)
    (ok₂ : Digest → List UInt8 → Bool) (π : Proof) (hb : isB π = false) (hf : V.isF π = false) :
    ∀ x body, (schemeU1 Φ vk).hdr π = some (x, body) → isBH x = false ∧ ∃ K : ℕ → ℕ → Prop,
      CommitsIn K ((schemeU1 Φ vk).P x) ∧ Scheme.AgreeOn ((scheme3 Φ vk P₂ ok₂).atS x) ((schemeU1 Φ vk).atS x) K := by
  intro x body e
  have hxb : isBH x = false := by rw [isBH_of_hdr e]; exact hb
  have hxf : V.isFH x = false := by rw [isFH_of_hdr e]; exact hf
  exact ⟨hxb, _, commitsU1 Φ hF17 vk x hxf, agree3A Φ vk P₂ ok₂ x hxb⟩

/-- **Off versions 2 and 3, `scheme3`'s compiled verifier is `schemeU`'s.** -/
theorem V3_off (Φ : Phases) (hF17 : PhasesFollow Φ P17) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool)
    (ok₂ : Digest → List UInt8 → Bool) (c : Digest) (π : Proof) (hb : isB π = false) (hf : V.isF π = false) :
    (scheme3 Φ vk P₂ ok₂).V c π = (schemeU Φ vk).V c π :=
  (UB.V_mk3_off c π (agreeOff Φ hF17 vk P₂ ok₂ π hb hf)).trans (VU1_off Φ vk c π hf)

/-- **Off versions 2 and 3, `scheme3`'s specification extractor is `schemeU`'s.** -/
theorem Ex3_off (Φ : Phases) (hF17 : PhasesFollow Φ P17) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool)
    (ok₂ : Digest → List UInt8 → Bool) {W' : Type} (ext : Digest → List UInt8 → List Ev → W') (c : Digest)
    (π : Proof) (L : Log) (hb : isB π = false) (hf : V.isF π = false) :
    (scheme3 Φ vk P₂ ok₂).Ex ext c π L = (schemeU Φ vk).Ex ext c π L := by
  have h1 : (scheme3 Φ vk P₂ ok₂).Ex ext c π L = (schemeU1 Φ vk).Ex ext c π L := by
    unfold scheme3
    exact UB.Ex_mk3_off ext c π L (agreeOff Φ hF17 vk P₂ ok₂ π hb hf)
  exact h1.trans (ExU1_off Φ vk ext c π L hf)

/-- **On version 2, `scheme3` rejects** (its header check fails). -/
theorem V3_v2 (Φ : Phases) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool) (ok₂ : Digest → List UInt8 → Bool)
    (c : Digest) (π : Proof) (hf : V.isF π = true) : (scheme3 Φ vk P₂ ok₂).V c π = OProg.ret false := by
  rcases e : V.hdr6 (toV P17) π with _ | ⟨x, body⟩
  · exact UB.V_none (scheme3 Φ vk P₂ ok₂) (π := π) e c
  · rw [UB.V_some (scheme3 Φ vk P₂ ok₂) (π := π) (x := x) e]
    have hfx : V.isFH x = true := by rw [isFH_of_hdr e]; exact hf
    have hxb : isBH x = false := by
      have : x.getD 7 0 = 0x02 := by simpa [V.isFH] using hfx
      unfold isBH; rw [this]; decide
    have hpre : (scheme3 Φ vk P₂ ok₂).preOk c x = false := by
      simp only [Scheme.preOk]
      show ((if isBH x = true then _ else (!V.isFH x && _)) && _) = false
      rw [hxb, hfx]; rfl
    rw [hpre]; rfl

theorem agreeOn (Φ : Phases) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool)
    (ok₂ : Digest → List UInt8 → Bool) (hFB : ∀ x, isBH x = true → CommitsIn
      (fun ht w => Op.cap ht w ∈ opsOf (levsB P17B) (sched6B P17B)) (P₂ x)) (π : Proof) (hb : isB π = true) :
    ∀ x body, (schemeU1 Φ vk).hdr π = some (x, body) → isBH x = true ∧ ∃ K : ℕ → ℕ → Prop,
      CommitsIn K (P₂ x) ∧ Scheme.AgreeOn ((scheme3 Φ vk P₂ ok₂).atS x) ((schemeBU Φ vk P₂ ok₂).atS x) K := by
  intro x body e
  have hxb : isBH x = true := by rw [isBH_of_hdr e]; exact hb
  exact ⟨hxb, _, hFB x hxb, agree3B Φ vk P₂ ok₂ x hxb⟩

/-- **On version 3, `scheme3`'s compiled verifier is shape B's.** -/
theorem V3_on (Φ : Phases) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool) (ok₂ : Digest → List UInt8 → Bool)
    (hFB : ∀ x, isBH x = true → CommitsIn (fun ht w => Op.cap ht w ∈ opsOf (levsB P17B) (sched6B P17B)) (P₂ x))
    (c : Digest) (π : Proof) (hb : isB π = true) :
    (scheme3 Φ vk P₂ ok₂).V c π = (schemeBU Φ vk P₂ ok₂).V c π :=
  UB.V_mk3_on c π (agreeOn Φ vk P₂ ok₂ hFB π hb)

/-- **On version 3, `scheme3`'s specification extractor is shape B's.** -/
theorem Ex3_on (Φ : Phases) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool) (ok₂ : Digest → List UInt8 → Bool)
    (hFB : ∀ x, isBH x = true → CommitsIn (fun ht w => Op.cap ht w ∈ opsOf (levsB P17B) (sched6B P17B)) (P₂ x))
    {W' : Type} (ext : Digest → List UInt8 → List Ev → W') (c : Digest) (π : Proof) (L : Log) (hb : isB π = true) :
    (scheme3 Φ vk P₂ ok₂).Ex ext c π L = (schemeBU Φ vk P₂ ok₂).Ex ext c π L := by
  unfold scheme3 schemeBU
  exact UB.Ex_mk3_on ext c π L (agreeOn Φ vk P₂ ok₂ hFB π hb)

/-! ## The certificate -/

/-- **`K` off the statements `p` the scheme never accepts**: no doom and no luck on them. -/
noncomputable def _root_.Lvm.FS.KCert.restrict {S : Scheme} {R : Digest → Wit → Prop} (K : KCert S R) (p : S.Stmt → Bool)
    (hp : ∀ c x, p x = true → S.ok c x = false) : KCert S R where
  cert x := if p x then Cert.none (S.P x) else K.cert x
  ε := K.ε
  cert_ε x h hr hb hD := by
    by_cases hx : p x = true
    · rw [if_pos hx] at hD; exact hD.elim
    · rw [if_neg hx] at hD ⊢; exact K.cert_ε x h hr hb hD
  ε_lt_one := K.ε_lt_one
  B x h := p x = false ∧ K.B x h
  εB := K.εB
  εB_lt_one := K.εB_lt_one
  B_nil x hB := K.B_nil x hB.2
  B_read y hr ha hB hB' := K.B_read y hr ha (fun hb => hB ⟨hB'.1, hb⟩) hB'.2
  B_commit word hr ha hw hB hB' := K.B_commit word hr ha hw (fun hb => hB ⟨hB'.1, hb⟩) hB'.2
  B_group {x h q} hr hb ha hq hB := by
    show esc (fun h' => ¬ (p x = false ∧ K.B x h')) h q ≤ K.εB
    cases hx : p x
    · simp only [hx, true_and] at hB ⊢
      exact K.B_group hr hb ha hq hB
    · simp only [Bool.true_eq_false, false_and, not_false_eq_true]
      rw [esc_of_forall (fun _ => trivial)]; exact zero_le
  ext := K.ext
  extract {c x h} hok hr ha hB hB' hD := by
    cases hx : p x
    · refine K.extract hok hr ha (fun hb => hB ⟨hx, hb⟩) (fun h' hh hb' hb => hB' h' hh hb' ⟨hx, hb⟩)
        fun h' hh hb' hd => hD h' hh hb' ?_
      show (if p x = true then Cert.none (S.P x) else K.cert x).D h'
      rw [if_neg (by simp [hx])]; exact hd
    · exact absurd hok (by rw [hp c x hx]; simp)

theorem _root_.Lvm.FS.KCert.restrict_D {S : Scheme} {R : Digest → Wit → Prop} (K : KCert S R) {p : S.Stmt → Bool}
    (hp : ∀ c x, p x = true → S.ok c x = false) {x : S.Stmt} (hx : p x = true) (h : List Ev) :
    ¬ ((K.restrict p hp).cert x).D h := by
  show ¬ (if p x = true then Cert.none (S.P x) else K.cert x).D h
  rw [if_pos hx]; exact id

theorem certIf_D_off {P₁ P₂ : VerifierProgram Bool} {b : Bool} (hb : b = false) (c₁ : Cert P₁) (c₂ : Cert P₂)
    (h : List Ev) : (UB.certIf b c₁ c₂).D h = c₁.D h := by
  subst hb; rfl

section Snd

variable (hB : V.staticOk6 V.base6 = true) (VSB : SProg) (P₂ : List UInt8 → VerifierProgram Bool)
  (ok₂ : Digest → List UInt8 → Bool)

/-- The deployed node theorem's extraction, into the final relation. -/
theorem hext3 (vk : Digest) {c : Digest} {x : List UInt8} {h : List Ev}
    (hok : (schemeU (ΦU hB) vk).ok c x = true)
    (hE : ExtU Whir.I6U (fun _ q => SP.SGood6 q) (fun x q => Ty.TGood6 (V.inst6 V.base6 hB x) q) Whir.GWDcU x h) :
    Rel (accV (VScU3 VSB) vk) c (ExtSpec6 (Whir.I6U (shOf x)) c x h) := by
  have := extractU (VS := VSasm (V.Φ6 V.base6 hB)) (node6V_base6 hB) hok hE
  rw [← VSc6_asm hB] at this
  exact Rel_mono3 VSB vk c _ this

/-- The deployed two-shape certificate (`kcertU` at the deployed phases) into the final relation. -/
noncomputable def K0 (vk : Digest) : KCert (schemeU (ΦU hB) vk) (Rel (accV (VScU3 VSB) vk)) :=
  kcertU (V.phaseSpecsWU (V.inst6 V.base6 hB)) (V.openGoodWU (V.inst6 V.base6 hB))
    (V.phasesFollowWU17 (V.inst6 V.base6 hB)) (V.phasesFollowWU (V.inst6 V.base6 hB)) vk (hext3 hB VSB vk)

set_option maxRecDepth 4000 in
/-- The deployed certificate on `schemeU1` (its check is stronger, so extraction carries over). -/
noncomputable def K1a (vk : Digest) : KCert (schemeU1 (ΦU hB) vk) (Rel (accV (VScU3 VSB) vk)) :=
  let K := K0 hB VSB vk
  ⟨K.cert, K.ε, K.cert_ε, K.ε_lt_one, K.B, K.εB, K.εB_lt_one, K.B_nil, K.B_read, K.B_commit, K.B_group, K.ext,
    fun {c x h} hok hr ha hB' hB'' hD => K.extract (c := c) (x := x) (h := h) (by
      have h' : (!V.isFH x && (schemeU (ΦU hB) vk).ok c x) = true := hok
      simp only [Bool.and_eq_true] at h'
      exact h'.2) hr ha hB' hB'' hD⟩

theorem εFS_K0 (vk : Digest) : Scheme.εFS (K0 hB VSB vk) ≤ (2 : ℝ≥0)⁻¹ ^ 128 :=
  εFS_kcertU (V.phaseSpecsWU (V.inst6 V.base6 hB)) (V.openGoodWU (V.inst6 V.base6 hB))
    (V.phasesFollowWU17 (V.inst6 V.base6 hB)) (V.phasesFollowWU (V.inst6 V.base6 hB)) vk (hext3 hB VSB vk)

/-- **The deployed certificate on `schemeU1`**, restricted off version 2 (`schemeU1` rejects it). -/
noncomputable def K1 (vk : Digest) : KCert (schemeU1 (ΦU hB) vk) (Rel (accV (VScU3 VSB) vk)) :=
  (K1a hB VSB vk).restrict V.isFH fun _ x hx => by
    show (!V.isFH x && _) = false
    rw [hx]; rfl

theorem K1_ε (vk : Digest) : (K1 hB VSB vk).ε = (K0 hB VSB vk).ε := rfl
theorem K1_εB (vk : Digest) : (K1 hB VSB vk).εB = (K0 hB VSB vk).εB := rfl
theorem K1_ext (vk : Digest) : (K1 hB VSB vk).ext = (K0 hB VSB vk).ext := rfl
theorem K1_B {vk : Digest} {x : List UInt8} {h : List Ev} (hx : V.isFH x = false) :
    (K1 hB VSB vk).B x h ↔ (K0 hB VSB vk).B x h :=
  ⟨And.right, fun hb => ⟨hx, hb⟩⟩

/-- **The final knowledge certificate**: the deployed one off version 3, `KB` on it. -/
noncomputable def K3 (vk : Digest) (KB : KCert (schemeBU (ΦU hB) vk P₂ ok₂) (Rel (accV (VScU3 VSB) vk))) :
    KCert (scheme3 (ΦU hB) vk P₂ ok₂) (Rel (accV (VScU3 VSB) vk)) :=
  UB.kcert3 (K1 hB VSB vk) KB

/-- **The final error**: within `2^-128` when shape B's bounds are within the deployed certificate's. -/
theorem εFS_K3 (vk : Digest) (KB : KCert (schemeBU (ΦU hB) vk P₂ ok₂) (Rel (accV (VScU3 VSB) vk)))
    (h1 : KB.ε ≤ (K0 hB VSB vk).ε) (h2 : KB.εB ≤ (K0 hB VSB vk).εB) :
    Scheme.εFS (K3 hB VSB P₂ ok₂ vk KB) ≤ (2 : ℝ≥0)⁻¹ ^ 128 := by
  have h := εFS_K0 hB VSB vk
  unfold Scheme.εFS at h
  exact (UB.εFS_kcert3_le (K1 hB VSB vk) KB (le_of_eq (K1_ε hB VSB vk)) h1 (le_of_eq (K1_εB hB VSB vk)) h2).trans h

/-- The operations of a final statement: shape B's on version 3, `P17H`'s on version 2, `P17`'s otherwise. -/
def ops3 (x : List UInt8) : List Op :=
  if isBH x then opsOf (levsB P17B) (sched6B P17B)
  else if V.isFH x then opsOf P17H.levs (sched6 P17H) else opsOf P17.levs (sched6 P17)

/-- The read widths of a final statement, as `ops3`. -/
def ws3 (x : List UInt8) : List ℕ :=
  if isBH x then V.widths (sched6B P17B) else if V.isFH x then V.widths (sched6 P17H) else V.widths (sched6 P17)

/-- **The final message format** under `K3`: the statements follow `ops3` (`P17`, `P17H`, shape B; `Lvm6Fmt`'s kernel
checks at `levs3`); `P17H`'s 32-byte first message is on version 2, where `K1` has no doom and no luck. -/
noncomputable def fmt3 (vk : Digest) (KB : KCert (schemeBU (ΦU hB) vk P₂ ok₂) (Rel (accV (VScU3 VSB) vk)))
    (followsB : ∀ x, isBH x = true → Follows (P₂ x) (opsOf (levsB P17B) (sched6B P17B))) :
    Scheme.Fmt (K3 hB VSB P₂ ok₂ vk KB) :=
  fmtOfOps _ offs3 128 offs3_le (by norm_num) (fun x => if isBH x || V.isFH x then max 1 else id) 8 ops3 ws3
    (fun x => !isBH x && V.isFH x)
    (fun x => by
      show Follows (if isBH x then P₂ x else if V.isFH x then prog6 (ΦU hB) P17H vk x
        else prog6 (ΦU hB) P17 vk x) (ops3 x)
      unfold ops3
      cases hb : isBH x
      · cases hf : V.isFH x
        · exact prog6_sched _ (V.phasesFollowWU17 _) vk x
        · exact prog6_sched _ (V.phasesFollowWU _) vk x
      · exact followsB x hb)
    (fun x n => by
      show (match r3 (ΦU hB) vk x with | none => (schemeU (ΦU hB) vk).rw | some r => fun n => max 1 (r n)) n = _
      unfold r3 ws3
      cases hb : isBH x
      · show (match (if V.isFH x = true then some (V.rwOf (sched6 P17H)) else none) with
            | none => V.rwOf (sched6 P17) | some r => fun n => max 1 (r n)) n = _
        cases V.isFH x <;> rfl
      · rfl)
    (fun x => by
      unfold ops3 ws3
      cases isBH x
      · cases V.isFH x
        · exact fmt_P17
        · exact fmt_P17H
      · exact fmt_P17B)
    (fun x hx => by
      simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hx
      obtain ⟨hb, hf⟩ := hx
      refine ⟨fun h hD => ?_, fun h hB' => ?_⟩
      · change (UB.certIf (isBH x) ((K1 hB VSB vk).cert x) (KB.cert x)).D h at hD
        rw [certIf_D_off hb] at hD
        exact (K1a hB VSB vk).restrict_D _ hf h hD
      · change (if isBH x = true then KB.B x h else (K1 hB VSB vk).B x h) at hB'
        rw [hb, if_neg Bool.false_ne_true] at hB'
        exact absurd hf (by rw [hB'.1]; simp))

/-- The final extraction map off version 3 is the deployed one's. -/
theorem K3_ext_off (vk : Digest) (KB : KCert (schemeBU (ΦU hB) vk P₂ ok₂) (Rel (accV (VScU3 VSB) vk)))
    (c : Digest) (x : List UInt8) (h : List Ev) (hx : isBH x = false) :
    (K3 hB VSB P₂ ok₂ vk KB).ext c x h = ExtSpec6 (Whir.I6U (shOf x)) c x h := by
  have e := UB.kcert3_ext (S₀ := schemeU1 (ΦU hB) vk) (p := isBH) (P₂ := P₂) (ok₂ := ok₂)
    (c₃ := V.capOfL levs3) (o₃ := V.occL levs3) (r₃ := r3 (ΦU hB) vk) (cB := V.capOfL (levsB P17B))
    (oB := V.occL (levsB P17B)) (rB := fun _ => some (V.rwOf (sched6B P17B))) (K1 hB VSB vk) KB c x h
  simp only [hx, Bool.false_eq_true, ↓reduceIte] at e
  have e2 : (K1 hB VSB vk).ext c x h = ExtSpec6 (Whir.I6U (shOf x)) c x h := by
    rw [K1_ext]; rfl
  unfold K3
  rw [e, e2]

/-- **On an available log of the final certificate, a version-1 replay satisfies `ExtU`.** -/
theorem ext_of_avail3 (vk : Digest) (KB : KCert (schemeBU (ΦU hB) vk P₂ ok₂) (Rel (accV (VScU3 VSB) vk)))
    {c : Digest} {π : Proof} {L : Log} {x : List UInt8} {h : List Ev} (hb : isB π = false) (hf : V.isF π = false)
    (hμ : Scheme.μ (K3 hB VSB P₂ ok₂ vk KB) L < 1)
    (hacc : ((scheme3 (ΦU hB) vk P₂ ok₂).V c π).runLog L = some true)
    (hE : (schemeU (ΦU hB) vk).Ex (fun _ x h ↦ (x, h)) c π L = some (x, h)) :
    ExtU Whir.I6U (fun _ q => SP.SGood6 q) (fun x q => Ty.TGood6 (V.inst6 V.base6 hB x) q) Whir.GWDcU x h := by
  obtain ⟨x', h', -, hr, ha, hBd, -, -, hEx⟩ := Scheme.final_good _ L c π hμ hacc
  have hE3 := (Ex3_off (ΦU hB) (V.phasesFollowWU17 _) vk P₂ ok₂
    (fun (_ : Digest) (x : List UInt8) (h : List Ev) => (x, h)) c π L hb hf).symm.trans
    (hEx (fun (_ : Digest) (x : List UInt8) (h : List Ev) => (x, h)))
  have hE4 := hE.symm.trans hE3
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hE4)
  have hxb : isBH x = false := by rw [(Ex_hdrU hE).1, isBH_take π 824 (by norm_num)]; exact hb
  change (if isBH x = true then _ else ((schemeU (ΦU hB) vk).P x)).Reachable h at hr
  change (if isBH x = true then _ else ((schemeU (ΦU hB) vk).P x)).after h = some (.ret true) at ha
  change ¬ (if isBH x = true then KB.B x h else (K1 hB VSB vk).B x h) at hBd
  rw [hxb] at hr ha hBd
  simp only [Bool.false_eq_true, ↓reduceIte] at hr ha hBd
  have hxf : V.isFH x = false := by rw [(Ex_hdrU hE).1, isFH_take π 824 (by norm_num)]; exact hf
  rw [K1_B hB VSB hxf] at hBd
  have hD : (SIU (V.phaseSpecsWU (V.inst6 V.base6 hB)) (V.openGoodWU (V.inst6 V.base6 hB)) vk x).D [] h := by
    by_contra hD
    exact hBd (Or.inl hD)
  exact (SIU (V.phaseSpecsWU (V.inst6 V.base6 hB)) (V.openGoodWU (V.inst6 V.base6 hB)) vk x).post
    (VerifierProgram.reach_nil_iff.2 hr) ha hD rfl

/-- **Extraction off versions 2 and 3** at the final certificate (`extA`'s argument). -/
theorem extA3 (vk : Digest) (KB : KCert (schemeBU (ΦU hB) vk P₂ ok₂) (Rel (accV (VScU3 VSB) vk)))
    (EX : Digest → Proof → Log → Option Wit)
    (hEA : ∀ c π L, π.size = X.pz6 → EX c π L = EX6D (accV (VScU3 VSB)) DD c π L)
    (L : Log) (c : Digest) (π : Proof) (hS : isS π = true) (hb : isB π = false) (hf : V.isF π = false)
    (hμ : Scheme.μ (K3 hB VSB P₂ ok₂ vk KB) L < 1)
    (hacc3 : ((scheme3 (ΦU hB) vk P₂ ok₂).V c π).runLog L = some true) :
    (∃ w, EX c π L = some w ∧ Rel (accV (VScU3 VSB) vk) c w) ∨
      EX c π L = (scheme3 (ΦU hB) vk P₂ ok₂).Ex (K3 hB VSB P₂ ok₂ vk KB).ext c π L := by
  have hacc : ((schemeU (ΦU hB) vk).V c π).runLog L = some true := by
    rwa [V3_off (ΦU hB) (V.phasesFollowWU17 _) vk P₂ ok₂ c π hb hf] at hacc3
  have hlen : π.size = X.pz6 :=
    len6_whirAt (V.phasesFollow6 V.base6 hB) (V.Φ6_whir V.base6 hB) vk c π L hS (accA hB vk L c π hf hacc)
  rw [hEA c π L hlen]
  obtain ⟨w, hw, hR⟩ := Scheme.final_law (K3 hB VSB P₂ ok₂ vk KB) L c π hμ hacc3
  have hw' := hw
  rw [X.Ex_map] at hw'
  obtain ⟨⟨x, h⟩, hp3, rfl⟩ := Option.map_eq_some_iff.mp hw'
  have hp : (schemeU (ΦU hB) vk).Ex (fun _ x h => (x, h)) c π L = some (x, h) :=
    (Ex3_off (ΦU hB) (V.phasesFollowWU17 _) vk P₂ ok₂
      (fun (_ : Digest) (x : List UInt8) (h : List Ev) => (x, h)) c π L hb hf).symm.trans hp3
  have hpA : (schemeOf (prog6 (V.Φ6 V.base6 hB)) P17 vk).Ex (fun _ x h => (x, h)) c π L = some (x, h) :=
    (exA hB vk c π hf L).symm.trans hp
  have hxb : isBH x = false := by rw [(Ex_hdrU hp).1, isBH_take π 824 (by norm_num)]; exact hb
  by_cases hD : W.InDomW c π L
  · right
    rw [X.EX6D_dom _ _ hD, hw]
    have hx : shOf x = P17 := by rw [(Ex_hdrU hp).1, shOf_take, hf]; rfl
    have hG := G6_of_ExtU hB hx (ext_of_avail3 hB VSB P₂ ok₂ vk KB hb hf hμ hacc3 hp)
    obtain ⟨hI, hO, hH⟩ := X.descendsD (V.phasesFollow6 V.base6 hB) (V.Φ6_whir V.base6 hB) hpA hlen hD.2.1 hD.2.2
      (Scheme.mu_lt_one hμ).1 hG
    rw [X.ex6_some (Whir.I6 P17) hS hlen hpA hI hO hH, K3_ext_off hB VSB P₂ ok₂ vk KB c x h hxb]
    show some (ExtSpec6 (Whir.I6 P17) c x h) = some (ExtSpec6 (Whir.I6U (shOf x)) c x h)
    rw [hx, Whir.I6U_key openKey_P17, X.I6_P]
  · left
    have hk : X.hdrKey6 π = vk := hdrKey6_of_ExU hp
    rw [X.EX6D_out _ _ hS hD, hk]
    exact search_spec_acc (fun _ _ hp' => X.sFits_accV hp') ⟨_, hR⟩

/-- **Soundness of the final `S` branch with the guard on**, from the deployed extractor's `P17` side (searching
under the final acceptance) and shape B's obligations: a certificate `KB` of `schemeBU` within the deployed bounds,
the schedule `followsB`, the refinement `refB`, and the extraction `extB` on version 3. -/
theorem sSoundU3_on (vk : Digest) (EX : Digest → Proof → Log → Option Wit)
    (hEA : ∀ c π L, π.size = X.pz6 → EX c π L = EX6D (accV (VScU3 VSB)) DD c π L)
    (KB : KCert (schemeBU (ΦU hB) vk P₂ ok₂) (Rel (accV (VScU3 VSB) vk)))
    (hKB1 : KB.ε ≤ (K0 hB VSB vk).ε) (hKB2 : KB.εB ≤ (K0 hB VSB vk).εB)
    (followsB : ∀ x, isBH x = true → Follows (P₂ x) (opsOf (levsB P17B) (sched6B P17B)))
    (refB : ∀ L c π, isS π = true → isB π = true → (VSB vk c π).runLog L = some true →
      ((schemeBU (ΦU hB) vk P₂ ok₂).V c π).runLog L = some true)
    (extB : ∀ L c π, isS π = true → isB π = true → L.length ≤ logCap →
      Scheme.μ (K3 hB VSB P₂ ok₂ vk KB) L < 1 → ((scheme3 (ΦU hB) vk P₂ ok₂).V c π).runLog L = some true →
      (∃ w, EX c π L = some w ∧ Rel (accV (VScU3 VSB) vk) c w) ∨
        EX c π L = (scheme3 (ΦU hB) vk P₂ ok₂).Ex (K3 hB VSB P₂ ok₂ vk KB).ext c π L) :
    SSound (VScU3 VSB) EX vk := by
  have hFB : ∀ x, isBH x = true →
      CommitsIn (fun ht w => Op.cap ht w ∈ opsOf (levsB P17B) (sched6B P17B)) (P₂ x) :=
    fun x hx => commitsIn_of_follows _ _ (followsB x hx) fun _ _ h => h
  refine ⟨scheme3 (ΦU hB) vk P₂ ok₂, K3 hB VSB P₂ ok₂ vk KB, ⟨fmt3 hB VSB P₂ ok₂ vk KB followsB⟩,
    εFS_K3 hB VSB P₂ ok₂ vk KB hKB1 hKB2,
    fun L c π hS h => ?_, fun L c π hS hl hμ hacc => ?_⟩
  · cases hb : isB π
    · rw [VScU3_not_isB VSB vk c π hb] at h
      cases hf : V.isF π
      · rw [V3_off (ΦU hB) (V.phasesFollowWU17 _) vk P₂ ok₂ c π hb hf]
        exact refA hB vk L c π hS hf (by rw [VScU_not_isF vk c π hf]; exact h)
      · rw [VSc6_isF vk c π hf] at h
        cases L <;> simp [OProg.runLog] at h
    · rw [VScU3_isB VSB vk c π hb] at h
      rw [V3_on (ΦU hB) vk P₂ ok₂ hFB c π hb]
      exact refB L c π hS hb h
  · cases hb : isB π
    · cases hf : V.isF π
      · exact extA3 hB VSB P₂ ok₂ vk KB EX hEA L c π hS hb hf hμ hacc
      · rw [V3_v2 (ΦU hB) vk P₂ ok₂ c π hf] at hacc
        cases L <;> simp [OProg.runLog] at hacc
    · exact extB L c π hS hb hl hμ hacc

end Snd

end Lvm6.Cert
