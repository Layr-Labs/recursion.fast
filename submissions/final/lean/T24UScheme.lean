/-
  CryptoOps RECURSION R12 (2026-12-12): the T24 final union scheme, on frozen PR #78
  (`85abf755b99007bb73f9af3f2999418ef5875fec`).

  PR #78's `scheme3` is `UB.mk3` over the deployed child scheme `schemeU1`. At T24 the base is the T24 child
  scheme `scheme24` (Codex G3: `schemeP shV24 vk (prog6 (phases24 inst) P17T24 vk)`), shape B keeps PR #78's
  program dispatch on `isBH`, and the shape-B branch `schemeBT24` is `UB.mkB` over that base. Both bases parse the
  same 824-byte header (`hdr24`) with the same `q₀`, seed encoding, scalar decoders and challenges, so shape B's
  scheme over the T24 base agrees with PR #78's `schemeBU` (the scheme of R11's replay theorem) on version 3, and a
  `KCert` of one is a `KCert` of the other (`kcertBT24`: `KCert` reads only `Stmt`, `P`, `ok`).

  Model-assisted (claude-opus-5-5); human-directed. Lineage: PR #78 (`Lvm6UnionBSnd`, `TruncatedReplayB`),
  Codex G3 (`scheme24`, `prog6_sched24`).
-/
import G3RBudget
import Lvm6UnionBSnd
import TruncatedReplayB

set_option autoImplicit false

namespace Lvm6.Cert.T24U

open RecursionFast Lvm Lvm.T Lvm.FS Lvm.FST LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Cert
open Lvm6.CompactB (runWT_agreeOn trunT_agreeOn)

abbrev Inst24 : Type := Lvm6.V.T24.Inst24

/-- The final levels at T24: the T24 child's, then shape B's (`caps3T24_child`, `caps3T24_B`: no key collides). -/
def levs3T24 : List V.Lev := Lvm6.V.T24.P17T24.levs ++ levsB P17B

/-- The final read widths: `sched6B P17B`'s on version 3, the T24 child scheme's otherwise. -/
noncomputable def r3T24 (inst : Inst24) (vk : Digest) (x : List UInt8) : Option (ℕ → ℕ) :=
  if isBH x then some (V.rwOf (sched6B P17B)) else (V.T24N.scheme24 inst vk).rwX x

/-- **The final union scheme at T24**: the T24 child scheme off version 3, `P₂` with the check `ok₂` on it. -/
noncomputable def scheme3T24 (inst : Inst24) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool)
    (ok₂ : Digest → List UInt8 → Bool) : Scheme :=
  UB.mk3 (V.T24N.scheme24 inst vk) isBH P₂ ok₂ (V.capOfL levs3T24) (V.occL levs3T24) (r3T24 inst vk)

/-- **Shape B's scheme over the T24 base** (`schemeBU` with the T24 child scheme as base). -/
noncomputable def schemeBT24 (inst : Inst24) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool)
    (ok₂ : Digest → List UInt8 → Bool) : Scheme :=
  UB.mkB (V.T24N.scheme24 inst vk) P₂ ok₂ (V.capOfL (levsB P17B)) (V.occL (levsB P17B))
    (fun _ => some (V.rwOf (sched6B P17B)))

theorem caps3T24_child : capsAgree levs3T24 Lvm6.V.T24.P17T24.levs
    (opsOf Lvm6.V.T24.P17T24.levs (Lvm6.V.T24.sched6T24 Lvm6.V.T24.P17T24)) = true := by
  unfold levs3T24; decide +kernel

theorem caps3T24_B : capsAgree levs3T24 (levsB P17B) (opsOf (levsB P17B) (sched6B P17B)) = true := by
  unfold levs3T24; decide +kernel

theorem hdrLen24 : V.hdrLen Lvm6.V.T24.shV24 = V.hdrLen (toV P17) := by decide

/-- The T24 child scheme parses PR #78's 824-byte header. -/
theorem hdr24 (inst : Inst24) (vk : Digest) (π : Proof) :
    (V.T24N.scheme24 inst vk).hdr π = V.hdr6 (toV P17) π := by
  show V.hdr6 Lvm6.V.T24.shV24 π = V.hdr6 (toV P17) π
  unfold V.hdr6
  rw [hdrLen24]

section Agree

variable (inst : Inst24) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool) (ok₂ : Digest → List UInt8 → Bool)

/-- **Off version 3, `scheme3T24` agrees with the T24 child scheme** at the child's committed shapes. -/
theorem agree3AT24 (x : List UInt8) (hb : isBH x = false) :
    Scheme.AgreeOn ((scheme3T24 inst vk P₂ ok₂).atS x) ((V.T24N.scheme24 inst vk).atS x)
      (fun ht w => Op.cap ht w ∈ opsOf Lvm6.V.T24.P17T24.levs (Lvm6.V.T24.sched6T24 Lvm6.V.T24.P17T24)) where
  decE := rfl
  decK := rfl
  chal := rfl
  rw := by
    show (scheme3T24 inst vk P₂ ok₂).rwAt x = (V.T24N.scheme24 inst vk).rwAt x
    unfold Scheme.rwAt
    show (match r3T24 inst vk x with
        | none => (V.T24N.scheme24 inst vk).rw | some r => fun n => max 1 (r n)) =
      (match (V.T24N.scheme24 inst vk).rwX x with
        | none => (V.T24N.scheme24 inst vk).rw | some r => fun n => max 1 (r n))
    rw [r3T24, hb]
    rfl
  cap ht w hm := (capsAgree_mem caps3T24_child hm).1
  occ ht w hm := (capsAgree_mem caps3T24_child hm).2

/-- **On version 3, `scheme3T24` agrees with PR #78's shape-B scheme** at `levsB P17B`'s committed shapes. -/
theorem agree3BT24 (Φ : Phases) (x : List UInt8) (hb : isBH x = true) :
    Scheme.AgreeOn ((scheme3T24 inst vk P₂ ok₂).atS x) ((schemeBU Φ vk P₂ ok₂).atS x)
      (fun ht w => Op.cap ht w ∈ opsOf (levsB P17B) (sched6B P17B)) where
  decE := rfl
  decK := rfl
  chal := rfl
  rw := by
    show (scheme3T24 inst vk P₂ ok₂).rwAt x = (schemeBU Φ vk P₂ ok₂).rwAt x
    unfold Scheme.rwAt
    show (match r3T24 inst vk x with
        | none => (V.T24N.scheme24 inst vk).rw | some r => fun n => max 1 (r n)) = _
    rw [r3T24, hb]
    rfl
  cap ht w hm := (capsAgree_mem caps3T24_B hm).1
  occ ht w hm := (capsAgree_mem caps3T24_B hm).2

/-- Shape B's scheme over the T24 base agrees with PR #78's `schemeBU` (identical but for the unused default width). -/
theorem agreeBB24 (Φ : Phases) (x : List UInt8) :
    Scheme.AgreeOn ((schemeBT24 inst vk P₂ ok₂).atS x) ((schemeBU Φ vk P₂ ok₂).atS x) (fun _ _ => True) :=
  ⟨rfl, rfl, rfl, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

end Agree

/-! ## Congruences -/

theorem agreeOffT24 (inst : Inst24) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool)
    (ok₂ : Digest → List UInt8 → Bool) (π : Proof) (hb : isB π = false) :
    ∀ x body, (V.T24N.scheme24 inst vk).hdr π = some (x, body) → isBH x = false ∧ ∃ K : ℕ → ℕ → Prop,
      CommitsIn K ((V.T24N.scheme24 inst vk).P x) ∧
        Scheme.AgreeOn ((scheme3T24 inst vk P₂ ok₂).atS x) ((V.T24N.scheme24 inst vk).atS x) K := by
  intro x body e
  rw [hdr24] at e
  have hxb : isBH x = false := by rw [isBH_of_hdr e]; exact hb
  exact ⟨hxb, _, commitsIn_of_follows _ _ (V.T24N.prog6_sched24 inst vk x) (fun _ _ h => h),
    agree3AT24 inst vk P₂ ok₂ x hxb⟩

/-- **Off version 3, `scheme3T24`'s truncated verifier is the T24 child scheme's compiled verifier.** -/
theorem V3T24_off (inst : Inst24) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool)
    (ok₂ : Digest → List UInt8 → Bool) (c : Digest) (π : Proof) (hb : isB π = false) :
    VT (scheme3T24 inst vk P₂ ok₂) isBH c π = (V.T24N.scheme24 inst vk).V c π := by
  rw [VT_eq_V_of_false (S := scheme3T24 inst vk P₂ ok₂) isBH
    fun x body e => (agreeOffT24 inst vk P₂ ok₂ π hb x body e).1]
  exact UB.V_mk3_off c π (agreeOffT24 inst vk P₂ ok₂ π hb)

/-- **Off version 3, `scheme3T24`'s truncated extractor is the T24 child scheme's.** -/
theorem Ex3T24_off (inst : Inst24) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool)
    (ok₂ : Digest → List UInt8 → Bool) {W' : Type} (ext : Digest → List UInt8 → List Ev → W') (c : Digest)
    (π : Proof) (L : Log) (hb : isB π = false) :
    ExT (scheme3T24 inst vk P₂ ok₂) isBH ext c π L = (V.T24N.scheme24 inst vk).Ex ext c π L := by
  rw [ExT_eq_Ex_of_false (S := scheme3T24 inst vk P₂ ok₂) isBH ext
    fun x body e => (agreeOffT24 inst vk P₂ ok₂ π hb x body e).1]
  unfold scheme3T24
  exact UB.Ex_mk3_off ext c π L (agreeOffT24 inst vk P₂ ok₂ π hb)

/-- **On version 3, `scheme3T24`'s truncated verifier is PR #78's shape-B one** (R11's replay theorem's scheme). -/
theorem V3T24_on (inst : Inst24) (vk : Digest) (Φ : Phases) (P₂ : List UInt8 → VerifierProgram Bool)
    (ok₂ : Digest → List UInt8 → Bool)
    (hFB : ∀ x, isBH x = true → CommitsIn (fun ht w => Op.cap ht w ∈ opsOf (levsB P17B) (sched6B P17B)) (P₂ x))
    (c : Digest) (π : Proof) (hb : isB π = true) :
    VT (scheme3T24 inst vk P₂ ok₂) isBH c π = VT (schemeBU Φ vk P₂ ok₂) (fun _ => true) c π := by
  unfold VT
  have hh3 : (scheme3T24 inst vk P₂ ok₂).hdr π = V.hdr6 (toV P17) π := hdr24 inst vk π
  have hhB : (schemeBU Φ vk P₂ ok₂).hdr π = V.hdr6 (toV P17) π := rfl
  rw [hh3, hhB]
  rcases e : V.hdr6 (toV P17) π with _ | ⟨x, body⟩
  · rfl
  · have hxb : isBH x = true := by rw [isBH_of_hdr e]; exact hb
    have hA := agree3BT24 inst vk P₂ ok₂ Φ x hxb
    have hC := hFB x hxb
    dsimp only
    have hP : (scheme3T24 inst vk P₂ ok₂).P x = P₂ x := by
      show (if isBH x = true then P₂ x else _) = _; rw [hxb]; rfl
    have hok : (scheme3T24 inst vk P₂ ok₂).preOk c x = (schemeBU Φ vk P₂ ok₂).preOk c x := by
      show ((if isBH x = true then ok₂ c x else _) && _) = _; rw [hxb]; rfl
    rw [hxb, hok, hP]
    split
    · refine congrArg (OProg.query _) (funext fun a₀ => congrArg (OProg.query _) (funext fun st => ?_))
      exact runWT_agreeOn hA true (P₂ x) hC 0 st [] [] body (by simp)
    · rfl

/-- **On version 3, `scheme3T24`'s truncated extractor is PR #78's shape-B one.** -/
theorem Ex3T24_on (inst : Inst24) (vk : Digest) (Φ : Phases) (P₂ : List UInt8 → VerifierProgram Bool)
    (ok₂ : Digest → List UInt8 → Bool)
    (hFB : ∀ x, isBH x = true → CommitsIn (fun ht w => Op.cap ht w ∈ opsOf (levsB P17B) (sched6B P17B)) (P₂ x))
    {W' : Type} (ext : Digest → List UInt8 → List Ev → W') (c : Digest) (π : Proof) (L : Log) (hb : isB π = true) :
    ExT (scheme3T24 inst vk P₂ ok₂) isBH ext c π L = ExT (schemeBU Φ vk P₂ ok₂) (fun _ => true) ext c π L := by
  unfold ExT
  have hh3 : (scheme3T24 inst vk P₂ ok₂).hdr π = V.hdr6 (toV P17) π := hdr24 inst vk π
  have hhB : (schemeBU Φ vk P₂ ok₂).hdr π = V.hdr6 (toV P17) π := rfl
  rw [hh3, hhB]
  rcases e : V.hdr6 (toV P17) π with _ | ⟨x, body⟩
  · rfl
  · have hxb : isBH x = true := by rw [isBH_of_hdr e]; exact hb
    have hA := agree3BT24 inst vk P₂ ok₂ Φ x hxb
    have hC := hFB x hxb
    dsimp only
    have hP : (scheme3T24 inst vk P₂ ok₂).P x = P₂ x := by
      show (if isBH x = true then P₂ x else _) = _; rw [hxb]; rfl
    have hok : (scheme3T24 inst vk P₂ ok₂).preOk c x = (schemeBU Φ vk P₂ ok₂).preOk c x := by
      show ((if isBH x = true then ok₂ c x else _) && _) = _; rw [hxb]; rfl
    rw [hxb, hok, hP]
    split
    · congr 1; funext e₀; congr 1; funext e₁
      have htr := trunT_agreeOn hA true L (P₂ x) hC e₁.2 [] [] body [] (by simp)
      change (trunT ((scheme3T24 inst vk P₂ ok₂).atS x) true L (P₂ x) e₁.2 [] [] body []).bind _ =
        (trunT ((schemeBU Φ vk P₂ ok₂).atS x) true L (P₂ x) e₁.2 [] [] body []).bind _
      rw [htr]
    · rfl

/-! ## Certificates -/

/-- A relation-monotone copy of a knowledge certificate. -/
def kcertMono {S : Scheme} {R R' : Digest → Wit → Prop} (hR : ∀ c w, R c w → R' c w) (K : KCert S R) :
    KCert S R' :=
  ⟨K.cert, K.ε, K.cert_ε, K.ε_lt_one, K.B, K.εB, K.εB_lt_one, K.B_nil, K.B_read, K.B_commit, K.B_group, K.ext,
    fun hok hr ha hB hB' hD => hR _ _ (K.extract hok hr ha hB hB' hD)⟩

/-- PR #78's shape-B certificate is one over the T24 base (`KCert` reads only `Stmt`, `P`, `ok`). -/
def kcertBT24 (inst : Inst24) (vk : Digest) (Φ : Phases) (P₂ : List UInt8 → VerifierProgram Bool)
    (ok₂ : Digest → List UInt8 → Bool) {R : Digest → Wit → Prop} (KB : KCert (schemeBU Φ vk P₂ ok₂) R) :
    KCert (schemeBT24 inst vk P₂ ok₂) R :=
  ⟨KB.cert, KB.ε, KB.cert_ε, KB.ε_lt_one, KB.B, KB.εB, KB.εB_lt_one, KB.B_nil, KB.B_read, KB.B_commit,
    KB.B_group, KB.ext, KB.extract⟩

/-- **The final knowledge certificate at T24**: the child's off version 3, shape B's on it. -/
noncomputable def K3T24 (inst : Inst24) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool)
    (ok₂ : Digest → List UInt8 → Bool) {R : Digest → Wit → Prop} (K₀ : KCert (V.T24N.scheme24 inst vk) R)
    (KB : KCert (schemeBT24 inst vk P₂ ok₂) R) : KCert (scheme3T24 inst vk P₂ ok₂) R :=
  @UB.kcert3 R (V.T24N.scheme24 inst vk) (fun x : List UInt8 => isBH x) P₂ ok₂ (V.capOfL levs3T24) (V.occL levs3T24)
    (V.capOfL (levsB P17B)) (V.occL (levsB P17B)) (r3T24 inst vk) (fun _ => some (V.rwOf (sched6B P17B))) K₀ KB

theorem K3T24_ext (inst : Inst24) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool)
    (ok₂ : Digest → List UInt8 → Bool) {R : Digest → Wit → Prop} (K₀ : KCert (V.T24N.scheme24 inst vk) R)
    (KB : KCert (schemeBT24 inst vk P₂ ok₂) R) (c : Digest) (x : List UInt8) (h : List Ev) :
    (K3T24 inst vk P₂ ok₂ K₀ KB).ext c x h = if isBH x then KB.ext c x h else K₀.ext c x h := by
  unfold K3T24
  exact @UB.kcert3_ext R (V.T24N.scheme24 inst vk) (fun x : List UInt8 => isBH x) P₂ ok₂ _ _ _ _ _ _ K₀ KB c x h

end Lvm6.Cert.T24U
