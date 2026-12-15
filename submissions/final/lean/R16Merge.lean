-- H19 union of the actual child and compact terminal. Adapted from CryptoOps #140 T24UScheme.
import R16Accept
import BipLengthBridge
set_option maxRecDepth 9000
set_option maxHeartbeats 1500000
namespace Lvm6.H19.Merge

open RecursionFast Lvm Lvm.T Lvm.FS Lvm.Bip LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Cert

abbrev Inst24 : Type := Hdr → Ty.TyInst6

/-- The final levels at T24: the T24 child's, then shape B's (`caps3T24_child`, `caps3T24_B`: no key collides). -/
def levs3T24 : List V.Lev := Lvm6.V.T24.P17T24.levs ++ levsB P17B

/-- The final read widths: `sched6B P17B`'s on version 3, the T24 child scheme's otherwise. -/
noncomputable def r3T24 (inst : Inst24) (vk : Digest) (x : List UInt8) : Option (ℕ → ℕ) :=
  if isBH x then some (V.rwOf (sched6B P17B)) else (H19.scheme inst vk).rwX x

/-- **The final union scheme at T24**: the T24 child scheme off version 3, `P₂` with the check `ok₂` on it. -/
noncomputable def scheme3T24 (inst : Inst24) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool)
    (ok₂ : Digest → List UInt8 → Bool) : Scheme :=
  UB.mk3 (H19.scheme inst vk) isBH P₂ ok₂ (V.capOfL levs3T24) (V.occL levs3T24) (r3T24 inst vk)

/-- **Shape B's scheme over the T24 base** (`schemeBU` with the T24 child scheme as base). -/
noncomputable def schemeBT24 (inst : Inst24) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool)
    (ok₂ : Digest → List UInt8 → Bool) : Scheme :=
  UB.mkB (H19.scheme inst vk) P₂ ok₂ (V.capOfL (levsB P17B)) (V.occL (levsB P17B))
    (fun _ => some (V.rwOf (sched6B P17B)))

/-- The Merkle mode of the union: shape B's statements open 224-bit bipartite trees, the T24 child's open full
32-byte trees (exactly today's untruncated child compiler). -/
def modeB (x : List UInt8) : BipMode := if isBH x then .bip224 else .full

theorem modeB_of_isBH {x : List UInt8} (h : isBH x = true) : modeB x = .bip224 := by simp [modeB, h]
theorem modeB_of_not_isBH {x : List UInt8} (h : isBH x = false) : modeB x = .full := by simp [modeB, h]

theorem vbip_some (S : Scheme) (modeX : S.Stmt → BipMode) {π : Proof} {x : S.Stmt} {body : Bytes}
    (h : S.hdr π = some (x, body)) (c : Digest) :
    VBip S modeX c π = if S.preOk c x then
      OProg.query (toQ S.q0) fun a₀ => OProg.query (S.seedQ a₀ x) fun st =>
        runWBip (S.atS x) (modeX x) 0 (S.P x) st [] [] body
      else OProg.ret false := by
  unfold VBip; rw [h]

theorem vbip_none (S : Scheme) (modeX : S.Stmt → BipMode) {π : Proof} (h : S.hdr π = none) (c : Digest) :
    VBip S modeX c π = OProg.ret false := by
  unfold VBip; rw [h]

theorem exbip_some (S : Scheme) (modeX : S.Stmt → BipMode) {W' : Type}
    (ext : Digest → S.Stmt → List Ev → W') {π : Proof} {x : S.Stmt} {body : Bytes}
    (h : S.hdr π = some (x, body)) (c : Digest) (L : Log) :
    ExBip S modeX ext c π L = if S.preOk c x then
      (L.find? fun e => e.1 = toQ S.q0).bind fun e₀ =>
      (L.find? fun e => e.1 = S.seedQ e₀.2 x).bind fun e₁ =>
      (trunBip (S.atS x) (modeX x) L (S.P x) e₁.2 [] [] body []).bind fun r =>
        if r.1 then some (ext c x r.2) else none
      else none := by
  unfold ExBip; rw [h]

theorem exbip_none (S : Scheme) (modeX : S.Stmt → BipMode) {W' : Type}
    (ext : Digest → S.Stmt → List Ev → W') {π : Proof} (h : S.hdr π = none) (c : Digest) (L : Log) :
    ExBip S modeX ext c π L = none := by
  unfold ExBip; rw [h]

/-- `VBip` is the generic verifier at a proof whose header statement is in `.full` mode (per-proof form of
`VBip_eq_V_of_full`). -/
theorem vbip_eq_V_at (S : Scheme) (modeX : S.Stmt → BipMode) {c : Digest} {π : Proof}
    (hfull : ∀ x body, S.hdr π = some (x, body) → modeX x = .full) : VBip S modeX c π = S.V c π := by
  unfold VBip Scheme.V
  rcases hh : S.hdr π with _ | ⟨x, body⟩
  · rfl
  · simp only [hfull x body hh, runWBip_full]

/-- `ExBip` is the generic extractor at a proof whose header statement is in `.full` mode. -/
theorem exbip_eq_Ex_at (S : Scheme) (modeX : S.Stmt → BipMode) {Wit' : Type}
    (ext : Digest → S.Stmt → List Ev → Wit') {c : Digest} {π : Proof} {L : Log}
    (hfull : ∀ x body, S.hdr π = some (x, body) → modeX x = .full) : ExBip S modeX ext c π L = S.Ex ext c π L := by
  unfold ExBip Scheme.Ex
  rcases hh : S.hdr π with _ | ⟨x, body⟩
  · rfl
  · simp only [hfull x body hh, trunBip_full]

theorem caps3T24_child : capsAgree levs3T24 Lvm6.V.T24.P17T24.levs
    (opsOf Lvm6.V.T24.P17T24.levs (Lvm6.V.T24.sched6T24 Lvm6.V.T24.P17T24)) = true := by
  unfold levs3T24; decide +kernel

theorem caps3T24_B : capsAgree levs3T24 (levsB P17B) (opsOf (levsB P17B) (sched6B P17B)) = true := by
  unfold levs3T24; decide +kernel

theorem hdrLen24 : V.hdrLen Lvm6.V.T24.shV24 = V.hdrLen (toV P17) := by decide

/-- The T24 child scheme parses PR #78's 824-byte header. -/
theorem hdr24 (inst : Inst24) (vk : Digest) (π : Proof) :
    (H19.scheme inst vk).hdr π = V.hdr6 (toV P17) π := by
  show V.hdr6 Lvm6.V.T24.shV24 π = V.hdr6 (toV P17) π
  unfold V.hdr6
  rw [hdrLen24]

section Agree

variable (inst : Inst24) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool) (ok₂ : Digest → List UInt8 → Bool)

/-- **Off version 3, `scheme3T24` agrees with the T24 child scheme** at the child's committed shapes. -/
theorem agree3AT24 (x : List UInt8) (hb : isBH x = false) :
    Scheme.AgreeOn ((scheme3T24 inst vk P₂ ok₂).atS x) ((H19.scheme inst vk).atS x)
      (fun ht w => Op.cap ht w ∈ opsOf Lvm6.V.T24.P17T24.levs (Lvm6.V.T24.sched6T24 Lvm6.V.T24.P17T24)) where
  decE := rfl
  decK := rfl
  chal := rfl
  rw := by
    show (scheme3T24 inst vk P₂ ok₂).rwAt x = (H19.scheme inst vk).rwAt x
    unfold Scheme.rwAt
    show (match r3T24 inst vk x with
        | none => (H19.scheme inst vk).rw | some r => fun n => max 1 (r n)) =
      (match (H19.scheme inst vk).rwX x with
        | none => (H19.scheme inst vk).rw | some r => fun n => max 1 (r n))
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
        | none => (H19.scheme inst vk).rw | some r => fun n => max 1 (r n)) = _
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
    ∀ x body, (H19.scheme inst vk).hdr π = some (x, body) → isBH x = false ∧ ∃ K : ℕ → ℕ → Prop,
      CommitsIn K ((H19.scheme inst vk).P x) ∧
        Scheme.AgreeOn ((scheme3T24 inst vk P₂ ok₂).atS x) ((H19.scheme inst vk).atS x) K := by
  intro x body e
  rw [hdr24] at e
  have hxb : isBH x = false := by rw [isBH_of_hdr e]; exact hb
  exact ⟨hxb, _, commitsIn_of_follows _ _ (H19.prog6_sched24 inst vk x) (fun _ _ h => h),
    agree3AT24 inst vk P₂ ok₂ x hxb⟩

/-- **Off version 3, `scheme3T24`'s truncated verifier is the T24 child scheme's compiled verifier.** -/
theorem V3T24_off (inst : Inst24) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool)
    (ok₂ : Digest → List UInt8 → Bool) (c : Digest) (π : Proof) (hb : isB π = false) :
    VBip (scheme3T24 inst vk P₂ ok₂) modeB c π = (H19.scheme inst vk).V c π := by
  rw [vbip_eq_V_at (S := scheme3T24 inst vk P₂ ok₂) modeB
    fun x body e => modeB_of_not_isBH (agreeOffT24 inst vk P₂ ok₂ π hb x body e).1]
  exact UB.V_mk3_off c π (agreeOffT24 inst vk P₂ ok₂ π hb)

/-- **Off version 3, `scheme3T24`'s truncated extractor is the T24 child scheme's.** -/
theorem Ex3T24_off (inst : Inst24) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool)
    (ok₂ : Digest → List UInt8 → Bool) {W' : Type} (ext : Digest → List UInt8 → List Ev → W') (c : Digest)
    (π : Proof) (L : Log) (hb : isB π = false) :
    ExBip (scheme3T24 inst vk P₂ ok₂) modeB ext c π L = (H19.scheme inst vk).Ex ext c π L := by
  rw [exbip_eq_Ex_at (S := scheme3T24 inst vk P₂ ok₂) modeB ext
    fun x body e => modeB_of_not_isBH (agreeOffT24 inst vk P₂ ok₂ π hb x body e).1]
  unfold scheme3T24
  exact UB.Ex_mk3_off ext c π L (agreeOffT24 inst vk P₂ ok₂ π hb)

/-- **On version 3, `scheme3T24`'s compiled verifier is shape B's 224-bit one** (R11's replay theorem's scheme). -/
theorem V3T24_on (inst : Inst24) (vk : Digest) (Φ : Phases) (P₂ : List UInt8 → VerifierProgram Bool)
    (ok₂ : Digest → List UInt8 → Bool)
    (hFB : ∀ x, isBH x = true → CommitsIn (fun ht w => Op.cap ht w ∈ opsOf (levsB P17B) (sched6B P17B)) (P₂ x))
    (c : Digest) (π : Proof) (hb : isB π = true) :
    VBip (scheme3T24 inst vk P₂ ok₂) modeB c π = VBip (schemeBU Φ vk P₂ ok₂) (fun _ => .bip224) c π := by
  have hh3 : (scheme3T24 inst vk P₂ ok₂).hdr π = V.hdr6 (toV P17) π := hdr24 inst vk π
  have hhB : (schemeBU Φ vk P₂ ok₂).hdr π = V.hdr6 (toV P17) π := rfl
  rcases e : V.hdr6 (toV P17) π with _ | ⟨x, body⟩
  · exact (vbip_none (scheme3T24 inst vk P₂ ok₂) modeB (hh3.trans e) c).trans
      (vbip_none (schemeBU Φ vk P₂ ok₂) (fun _ => .bip224) (hhB.trans e) c).symm
  · have hxb : isBH x = true := by rw [isBH_of_hdr e]; exact hb
    have hA := agree3BT24 inst vk P₂ ok₂ Φ x hxb
    have hC := hFB x hxb
    rw [vbip_some (scheme3T24 inst vk P₂ ok₂) modeB (hh3.trans e) c,
      vbip_some (schemeBU Φ vk P₂ ok₂) (fun _ => .bip224) (hhB.trans e) c]
    have hP : (scheme3T24 inst vk P₂ ok₂).P x = P₂ x := by
      show (if isBH x = true then P₂ x else _) = _; rw [hxb]; rfl
    have hok : (scheme3T24 inst vk P₂ ok₂).preOk c x = (schemeBU Φ vk P₂ ok₂).preOk c x := by
      show ((if isBH x = true then ok₂ c x else _) && _) = _; rw [hxb]; rfl
    rw [hok, hP, modeB_of_isBH hxb]
    split
    · refine congrArg (OProg.query _) (funext fun a₀ => congrArg (OProg.query _) (funext fun st => ?_))
      exact runWBip_agreeOn hA .bip224 (P₂ x) hC 0 st [] [] body (by simp)
    · rfl

/-- **On version 3, `scheme3T24`'s extractor is shape B's 224-bit one.** -/
theorem Ex3T24_on (inst : Inst24) (vk : Digest) (Φ : Phases) (P₂ : List UInt8 → VerifierProgram Bool)
    (ok₂ : Digest → List UInt8 → Bool)
    (hFB : ∀ x, isBH x = true → CommitsIn (fun ht w => Op.cap ht w ∈ opsOf (levsB P17B) (sched6B P17B)) (P₂ x))
    {W' : Type} (ext : Digest → List UInt8 → List Ev → W') (c : Digest) (π : Proof) (L : Log) (hb : isB π = true) :
    ExBip (scheme3T24 inst vk P₂ ok₂) modeB ext c π L =
      ExBip (schemeBU Φ vk P₂ ok₂) (fun _ => .bip224) ext c π L := by
  have hh3 : (scheme3T24 inst vk P₂ ok₂).hdr π = V.hdr6 (toV P17) π := hdr24 inst vk π
  have hhB : (schemeBU Φ vk P₂ ok₂).hdr π = V.hdr6 (toV P17) π := rfl
  rcases e : V.hdr6 (toV P17) π with _ | ⟨x, body⟩
  · exact (exbip_none (scheme3T24 inst vk P₂ ok₂) modeB ext (hh3.trans e) c L).trans
      (exbip_none (schemeBU Φ vk P₂ ok₂) (fun _ => .bip224) ext (hhB.trans e) c L).symm
  · have hxb : isBH x = true := by rw [isBH_of_hdr e]; exact hb
    have hA := agree3BT24 inst vk P₂ ok₂ Φ x hxb
    have hC := hFB x hxb
    rw [exbip_some (scheme3T24 inst vk P₂ ok₂) modeB ext (hh3.trans e) c L,
      exbip_some (schemeBU Φ vk P₂ ok₂) (fun _ => .bip224) ext (hhB.trans e) c L]
    have hP : (scheme3T24 inst vk P₂ ok₂).P x = P₂ x := by
      show (if isBH x = true then P₂ x else _) = _; rw [hxb]; rfl
    have hok : (scheme3T24 inst vk P₂ ok₂).preOk c x = (schemeBU Φ vk P₂ ok₂).preOk c x := by
      show ((if isBH x = true then ok₂ c x else _) && _) = _; rw [hxb]; rfl
    rw [hok, hP, modeB_of_isBH hxb]
    split
    · congr 1; funext e₀; congr 1; funext e₁
      rw [trunBip_agreeOn hA .bip224 L (P₂ x) hC e₁.2 [] [] body [] (by simp)]
      rfl
    · rfl

/-! ### Lane 37b: static FS-vs-Merkle length disjointness and leaf tags at `scheme3T24` / `modeB` -/

theorem hdr6_length {π : Proof} {x body : List UInt8} (e : V.hdr6 (toV P17) π = some (x, body)) :
    x.length = 824 := by
  unfold V.hdr6 at e
  split at e
  · have h1 := (Prod.mk.inj (Option.some.inj e)).1
    rw [← h1, List.length_take]
    change min 824 π.data.size = 824
    have hsz : π.size = π.data.size := rfl
    have hlen : V.hdrLen (toV P17) = 824 := rfl
    omega
  · cases e

/-- **No Fiat-Shamir query of the deployed union scheme has a bipartite Merkle length** (65, 66, 237, 257, 513). -/
theorem noMerkleFS_scheme3T24 (inst : Inst24) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool)
    (ok₂ : Digest → List UInt8 → Bool) (hF2 : ∀ x, Follows (P₂ x) (opsOf (levsB P17B) (sched6B P17B))) :
    NoMerkleFS (scheme3T24 inst vk P₂ ok₂) modeB := by
  set S := scheme3T24 inst vk P₂ ok₂
  apply Lvm6.BipLenBridge.noMerkleFS_of_static S modeB
  · rintro x ⟨π, body, hhdr⟩ a₀
    have hhdr' : V.hdr6 (toV P17) π = some (x, body) := by rw [← hdr24 inst vk π]; exact hhdr
    have hxlen : x.length = 824 := hdr6_length hhdr'
    rw [Scheme.seedQ_size]
    show qTagLen (32 + x.length) = 3
    rw [hxlen]; decide
  · intro x _
    by_cases hxb : isBH x = true
    · refine ⟨opsOf (levsB P17B) (sched6B P17B), V.widths (sched6B P17B), ?_, ?_, ?_⟩
      · show Follows (if isBH x = true then P₂ x else _) _
        rw [if_pos hxb]; exact hF2 x
      · intro k
        have hr3 : r3T24 inst vk x = some (V.rwOf (sched6B P17B)) := by
          unfold r3T24; simp [hxb]
        show (S.rwAt x) k = _
        unfold Scheme.rwAt
        show (match r3T24 inst vk x with
          | none => (H19.scheme inst vk).rw | some r => fun n => max 1 (r n)) k = _
        rw [hr3]
        show max 1 (V.rwOf (sched6B P17B) k) = (V.widths (sched6B P17B)).getD k 8
        rw [Nat.max_eq_right (V.rwOf_pos _ _), V.rwOf]
      · exact Lvm6.BipLen.segLens_P17B_ok24
    · have hxf : isBH x = false := Bool.eq_false_iff.mpr hxb
      refine ⟨opsOf Lvm6.Node.R14.P17T24.levs (Lvm6.Node.R14.sched6T24 Lvm6.Node.R14.P17T24),
        V.widths (Lvm6.Node.R14.sched6T24 Lvm6.Node.R14.P17T24), ?_, ?_, Lvm6.BipLen.segLens_T24_ok⟩
      · show Follows (if isBH x = true then P₂ x else (H19.scheme inst vk).P x) _
        rw [if_neg hxb]; exact H19.prog6_sched24 inst vk x
      · intro k
        have hr : (S.atS x).rw k = ((H19.scheme inst vk).atS x).rw k :=
          congrFun (agree3AT24 inst vk P₂ ok₂ x hxf).rw k
        rw [hr]; rfl

/-- **Every committed leaf of the deployed union scheme is in its mode's bucket** (`.bip224`: 237/257/513 are tag 1;
`.full`: no condition). -/
theorem leafShapesOK_scheme3T24 (inst : Inst24) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool)
    (ok₂ : Digest → List UInt8 → Bool) (hF2 : ∀ x, Follows (P₂ x) (opsOf (levsB P17B) (sched6B P17B))) :
    LeafShapesOK (scheme3T24 inst vk P₂ ok₂) modeB := by
  set S := scheme3T24 inst vk P₂ ok₂
  intro x _
  by_cases hxb : isBH x = true
  · have hm : modeB x = .bip224 := by simp [modeB, hxb]
    have hP : S.P x = P₂ x := by
      show (if isBH x = true then P₂ x else _) = P₂ x
      rw [if_pos hxb]
    rw [hm, hP]
    exact Lvm6.BipLenBridge.commitsTagOK_of_follows S .bip224 (P₂ x) _ (hF2 x) fun ht w hmem =>
      of_decide_eq_true (List.all_eq_true.mp Lvm6.BipLen.leafTags_P17B_ok24 (.cap ht w) hmem)
  · have hxf : isBH x = false := Bool.eq_false_iff.mpr hxb
    have hm : modeB x = .full := by simp [modeB, hxf]
    have hP : S.P x = (H19.scheme inst vk).P x := by
      show (if isBH x = true then P₂ x else _) = _
      rw [if_neg hxb]
    rw [hm, hP]
    exact Lvm6.BipLenBridge.commitsTagOK_of_follows S .full _ _ (H19.prog6_sched24 inst vk x)
      fun _ _ _ => trivial

/-! Header-split forms of `VBip`/`ExBip` (definitional unfoldings, kept local to this file). -/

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
    (ok₂ : Digest → List UInt8 → Bool) {R : Digest → Wit → Prop} (K₀ : KCert (H19.scheme inst vk) R)
    (KB : KCert (schemeBT24 inst vk P₂ ok₂) R) : KCert (scheme3T24 inst vk P₂ ok₂) R :=
  @UB.kcert3 R (H19.scheme inst vk) (fun x : List UInt8 => isBH x) P₂ ok₂ (V.capOfL levs3T24) (V.occL levs3T24)
    (V.capOfL (levsB P17B)) (V.occL (levsB P17B)) (r3T24 inst vk) (fun _ => some (V.rwOf (sched6B P17B))) K₀ KB

theorem K3T24_ext (inst : Inst24) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool)
    (ok₂ : Digest → List UInt8 → Bool) {R : Digest → Wit → Prop} (K₀ : KCert (H19.scheme inst vk) R)
    (KB : KCert (schemeBT24 inst vk P₂ ok₂) R) (c : Digest) (x : List UInt8) (h : List Ev) :
    (K3T24 inst vk P₂ ok₂ K₀ KB).ext c x h = if isBH x then KB.ext c x h else K₀.ext c x h := by
  unfold K3T24
  exact @UB.kcert3_ext R (H19.scheme inst vk) (fun x : List UInt8 => isBH x) P₂ ok₂ _ _ _ _ _ _ K₀ KB c x h

#print axioms caps3T24_child
#print axioms caps3T24_B
#print axioms V3T24_off
#print axioms V3T24_on
#print axioms Ex3T24_off
#print axioms Ex3T24_on
#print axioms K3T24
end Lvm6.H19.Merge

-- H19 union, two verified history providers and one executable machine.
-- Based on CryptoOps #140 T24HUnion and ArthurOstapenko #229 Lvm6VBK, CombinedCert.
set_option autoImplicit false
set_option maxRecDepth 11000
set_option maxHeartbeats 1500000
namespace Lvm6.H19.Merge
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.Bip Lvm.X Lvm.Nb Lvm6.X LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Cert
open Lvm6.Ty (phiVarsE)
open Lvm6.H19.Deploy Linked Lvm6.CompactB
open Lvm6.Subfield32.Snd (ExtB RGB)
open Lvm6.Subfield32.Deployed (IDB)
open scoped NNReal ENNReal
def both (d : Payload) : SProg := fun vk c π =>
  if isB π then Wire.choose (some d) vk c π else verify d vk c π

def loaded : Option Payload → SProg
  | none => W.VSoff
  | some d => if Fold.valid d then both d else W.VSoff

def exe (VS : SProg) (c : Digest) (π : Proof) (L : Log) : Option Wit :=
  if W.InDomW c π L then Eden XB.mem6B mpwX code c π L
  else if isS π then search (accV VS) (if isB π then hdrKey6C π else Wide.hdrKey24 π) c
  else WitnessSending.decode π

theorem computes_exe (VS : SProg) : Computes machine (exe VS) XB.fuel6B := by
  intro c π L hp hq ht
  rw [exe, ite_eq_left (show W.InDomW c π L from ⟨hp,hq,ht⟩)]
  exact Linked.computes c π L hp hq ht

theorem witness (VS : SProg) (c : Digest) (π : Proof) (L : Log) (h : isS π = false) :
    exe VS c π L = WitnessSending.decode π := by
  rw [exe,h,ite_eq_right (show ¬ false = true by decide)]
  split
  next hd =>
    exact eden_witness XB.mem6B (by decide) c π L
      (lt_of_le_of_lt hd.1 (by simp only [outCap]; norm_num)) h
  next => rfl

theorem queries (d : Payload) (H : ByteArray → Digest) (vk c : Digest) (π : Proof) :
    ((both d vk c π).queries H).length ≤ qVlvm := by
  unfold both
  split
  · exact Wire.choose_queries _ H vk c π
  · exact (V.VS6_queries V.T24.shV24 _ vk c π H).trans
      (R15.Schedule.qS_P17T24.le.trans (by decide))

theorem VS6_isB (sh : V.VShape) (F : ByteArray → List V.NV → Bool) (vk c : Digest) (π : Proof)
    (h : isB π = true) : V.VS6 sh F vk c π = .ret false := by
  unfold V.VS6
  split
  · rename_i hs
    have hv : π.data.getD 7 0 ≠ V.magic6.getD 7 0 := by
      have : π.data.getD 7 0 = 0x03 := by simpa [isB] using h
      rw [this]; decide
    have e : ∀ l n, V.hdrOkWith l n sh.nStar vk c (π.extract 0 (V.hdrLen sh)) =
        V.hdrOkWithM V.magic6 l n sh.nStar vk c (π.extract 0 (V.hdrLen sh)) := fun _ _ ↦ rfl
    rw [e, V.hdrOkWithM_ver V.magic6 _ _ _ vk c π _ (by simp [V.hdrLen]; omega) hs hv, Bool.false_and,
      if_neg (by simp)]
  · rfl
private theorem nodeStmt_of_hdr (h : Hdr) (hb : h.b = 1) :
    stmtOf h = nodeStmt h.c' (leafStmt h.h h.n.toNat) := by
  have hne : h.b ≠ 0 := fun he => (by decide : (1 : UInt64) ≠ 0) (hb.symm.trans he)
  simp only [stmtOf, if_neg hne, leafStmtF_eq, nodeStmtF_eq]

private theorem stmtOk_eq (h : Hdr) (c : Digest) (ok : stmtOk c h = true) :
    c = stmtOf h := by
  unfold stmtOk at ok
  exact of_decide_eq_true (p := c = stmtOf h) ok

private theorem hdrView_nodeBit (sh : Shape) (x : List UInt8)
    (h : (Lvm.u64At ⟨x.toArray⟩ 8 == 1) = true) : (hdrView sh x).b = 1 := by
  change rdU64 x 8 = 1
  exact (rdU64_eq_one x 8).mpr (Nat.eq_of_beq_eq_true h)

private theorem hdrB_of_checks (sh : Shape) (cap hdrok : Bool) {vk c : Digest} {x : List UInt8}
    (spec : hdrok = true →
      HdrWF sh (hdrView sh x) ∧ stmtOk c (hdrView sh x) = true ∧ (hdrView sh x).vk = vk)
    (hok : (cap && (Lvm.u64At ⟨x.toArray⟩ 8 == 1) && hdrok) = true) :
    cap = true ∧ (hdrView sh x).b = 1 ∧
      c = nodeStmt (hdrView sh x).c' (leafStmt (hdrView sh x).h (hdrView sh x).n.toNat) ∧
      (hdrView sh x).vk = vk ∧ (hdrView sh x).accIn.1.length = sh.phiVars := by
  obtain ⟨hfields, hhdr⟩ := Bool.and_eq_true_iff.mp hok
  obtain ⟨hcap, hb1⟩ := Bool.and_eq_true_iff.mp hfields
  obtain ⟨hwf, hst, hvk⟩ := spec hhdr
  have hb := hdrView_nodeBit sh x hb1
  have hc := stmtOk_eq (hdrView sh x) c hst
  exact ⟨hcap, hb, hc.trans (nodeStmt_of_hdr (hdrView sh x) hb), hvk, hwf.pt_len⟩

variable {d : Payload}

theorem header {vk c : Digest} {x : List UInt8} (hok : Wire.pre (Fold.valid d) vk c x = true) :
    Fold.valid d = true ∧ (hdrView P17B x).b = 1 ∧
      c = nodeStmt (hdrView P17B x).c' (leafStmt (hdrView P17B x).h (hdrView P17B x).n.toNat) ∧
      (hdrView P17B x).vk = vk ∧ (hdrView P17B x).accIn.1.length = phiVarsE := by
  apply hdrB_of_checks P17B (Fold.valid d)
    (V.hdrOkWithM Cert.magicB leafStmt nodeStmt (toVB P17B).nStar vk c ⟨x.toArray⟩)
  · intro hhdr
    unfold V.hdrOkWithM at hhdr
    exact hdrView_of_checks P17B vk c x hhdr
  · exact hok

theorem incl (d : Payload) (vk c : Digest) (π : Proof) (T : Trace)
    (h : (verify d vk c π).runSeq T = some true) :
    (both d vk c π).runSeq T = some true := by
  cases hB : isB π
  · rw [both, ite_eq_right (by simp [hB])]
    exact h
  · unfold verify at h
    rw [VS6_isB _ _ vk c π hB] at h
    cases T <;> simp [OProg.runSeq] at h

theorem inclRel (d : Payload) (vk c : Digest) (w : Wit)
    (h : Rel (accV (verify d) vk) c w) : Rel (accV (both d) vk) c w := by
  have ha (c : Digest) (p : Signed) (hp : accV (verify d) vk c p = true) :
      accV (both d) vk c p = true := by
    unfold accV accWith at hp ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp ⊢
    exact ⟨hp.1, Vwith_mono (incl d) vk _ c p.π rfl p.tr hp.2⟩
  cases w with
  | leaf xs => rw [RecursionFast.Rel] at h ⊢; exact h
  | node c₁ c₂ p₁ p₂ =>
    rw [RecursionFast.Rel] at h ⊢
    exact ⟨h.1, ha _ _ h.2.1, ha _ _ h.2.2⟩

noncomputable def postB (d : Payload) (h : Fold.valid d = true) (x : List UInt8) :
    Spec (Fold.program d x) (fun l => l = []) (fun b l => b = true →
      ExtB (Fold.specInst d (hdrView P17B x)) l ∧ RGB l) ((Params17BS.εIB : ℝ≥0) : ℝ≥0∞) 0 0 :=
  (Wire.terminalSpec d h x).mono (fun _ h => h) (fun _ _ h => h) Params17BS.εIB_coe.ge le_rfl le_rfl

theorem ok_schemeBU (Φ : Phases) (vk : Digest) (P : List UInt8 → VerifierProgram Bool)
    (ok : Digest → List UInt8 → Bool) (c : Digest) (x : List UInt8) : (schemeBU Φ vk P ok).ok c x = ok c x := rfl

noncomputable def terminalKey (ho : actual = some d) (hv : Fold.valid d = true)
    (check : CheckRows d) (Φ : Phases) (vk : Digest) :
    KCert (schemeBU Φ vk (Fold.program d) (Wire.pre (Fold.valid d) vk)) (Rel (accV (both d) vk)) :=
  kcertOfInv (S := schemeBU Φ vk (Fold.program d) (Wire.pre (Fold.valid d) vk)) (εI := Params17BS.εIB) (εL := 0)
    (Ext := fun x h => ExtB (Fold.specInst d (hdrView P17B x)) h ∧ RGB h)
    (postB d hv) zero_le (fun x _ hr => reach_grindBits (@Follows.noGrind Bool _ _ (Wire.follows d x)) hr)
    (fun _ _ => False) (fun _ => not_false) (fun _ _ _ _ => not_false) (fun _ _ _ _ _ => not_false)
    (fun _ _ _ _ _ => by rw [esc_of_forall (fun _ => not_false)]; exact zero_le)
    ((add_zero Params17BS.εIB).trans_lt Params17BS.εIB_lt_one')
    (fun _ (x : List UInt8) h => terminalWit (hdrView P17B x) (pick6 IDB h))
    (fun {c x _} hok _ _ he _ _ => by
      have hh := header ((ok_schemeBU Φ vk (Fold.program d) (Wire.pre (Fold.valid d) vk) c x).symm.trans hok)
      exact inclRel d vk c _ (terminal_rel ho hv check vk c _ hh.2.2.1 hh.2.2.2.1 hh.2.1 hh.2.2.2.2 he.1))

#print axioms terminalKey
#print axioms queries
#print axioms computes_exe
end Lvm6.H19.Merge

-- Adapted from CryptoOps #140 T24UCases and #229 CombinedCert.
set_option autoImplicit false
set_option maxRecDepth 11000
set_option maxHeartbeats 1500000
namespace Lvm6.H19.Merge
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.Bip Lvm.X Lvm.Nb Lvm6.X LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Cert
open Lvm6.Ty (phiVarsE)
open Lvm6.H19.Deploy Linked Lvm6.CompactB
open Lvm6.Subfield32.Snd (ExtB RGB)
open Lvm6.Subfield32.Deployed (IDB)
open scoped NNReal ENNReal
open Lvm6.X.Wide Lvm6.X.ScheduleChain
section Cases

variable (VS : SProg) {inst : Inst24} {vk : Digest} {P₂ : List UInt8 → VerifierProgram Bool}
  {ok₂ : Digest → List UInt8 → Bool} (K₀ : KCert (H19.scheme inst vk) (Rel (accV VS vk)))
  (KB : KCert (schemeBT24 inst vk P₂ ok₂) (Rel (accV VS vk)))

theorem K3T24_B (x : List UInt8) (h : List Ev) :
    (K3T24 inst vk P₂ ok₂ K₀ KB).B x h = if isBH x then KB.B x h else K₀.B x h := rfl

theorem scheme3T24_P (x : List UInt8) :
    (scheme3T24 inst vk P₂ ok₂).P x = if isBH x then P₂ x else (H19.scheme inst vk).P x := rfl

/-- `final_good_bip` for the T24 union scheme, with the statement typed as the byte list it is (so no later step
compares the union scheme's statement type with a branch scheme's by unfolding both schemes). -/
theorem final_goodT24 {inst : Inst24} {vk : Digest} {P₂ : List UInt8 → VerifierProgram Bool}
    {ok₂ : Digest → List UInt8 → Bool} {R : Digest → Wit → Prop} (K : KCert (scheme3T24 inst vk P₂ ok₂) R)
    (hLeaf : LeafShapesOK (scheme3T24 inst vk P₂ ok₂) modeB) (L : Log) (c : Digest) (π : Proof) (hμ : μBip (S := scheme3T24 inst vk P₂ ok₂) modeB K L < 1)
    (hacc : (VBip (scheme3T24 inst vk P₂ ok₂) modeB c π).runLog L = some true) :
    ∃ (x : List UInt8) (h : List Ev), (scheme3T24 inst vk P₂ ok₂).ok c x = true ∧
      ((scheme3T24 inst vk P₂ ok₂).P x).Reachable h ∧ ((scheme3T24 inst vk P₂ ok₂).P x).after h = some (.ret true) ∧
      ¬ K.B x h ∧ (∀ h', h' <+: h → Boundary h' → ¬ K.B x h') ∧
      (∀ h', h' <+: h → Boundary h' → ¬ (K.cert x).D h') ∧
      ∀ {W' : Type} (f : Digest → List UInt8 → List Ev → W'),
        ExBip (scheme3T24 inst vk P₂ ok₂) modeB f c π L = some (f c x h) := by
  have H := final_good_bip (S := scheme3T24 inst vk P₂ ok₂) modeB K hLeaf L c π hμ hacc
  exact H

/-- **The T24 child case** (PR #78's `extA3T` at T24): an accepted non-shape-B proof's extraction. -/
theorem childCaseT24 (hLeaf : LeafShapesOK (scheme3T24 inst vk P₂ ok₂) modeB)
    (hK₀B : ∀ (x : List UInt8) (h : List Ev), ¬ K₀.B x h → (H19.integrated inst vk x).D [] h)
    (hK₀ext : ∀ (c : Digest) (x : List UInt8) (h : List Ev), K₀.ext c x h = extract24 x h)
    {L : Log} {c : Digest} {π : Proof} (hS : isS π = true) (hb : isB π = false)
    (hμ : μBip (S := scheme3T24 inst vk P₂ ok₂) modeB (K3T24 inst vk P₂ ok₂ K₀ KB) L < 1)
    (hv : (VBip (scheme3T24 inst vk P₂ ok₂) modeB c π).runLog L = some true) :
    ∃ w, exe VS c π L = some w ∧ Rel (accV VS vk) c w := by

  obtain ⟨x, h, hok, hr, ha, hBd, hBp, hDc, hEx⟩ :=
    final_goodT24 (K3T24 _ vk P₂ ok₂ K₀ KB) hLeaf L c π hμ hv
  have hR := (K3T24 _ vk P₂ ok₂ K₀ KB).extract hok hr ha hBd hBp hDc
  have hp : (H19.scheme inst vk).Ex (fun _ x h => (x, h)) c π L = some (x, h) :=
    (Ex3T24_off _ vk P₂ ok₂ (fun (_ : Digest) (x : List UInt8) (h : List Ev) => (x, h)) c π L hb).symm.trans
      (hEx (fun (_ : Digest) (x : List UInt8) (h : List Ev) => (x, h)))
  have hxb : isBH x = false := by
    rw [(ex_hdr24 hp).1, isBH_take π _ (by decide)]; exact hb
  have eE : (K3T24 inst vk P₂ ok₂ K₀ KB).ext c x h =
      extract24 x h := by
    simp only [K3T24_ext inst vk P₂ ok₂ K₀ KB c x h, hxb, Bool.false_eq_true, ↓reduceIte,
      hK₀ext c x h]
  rw [eE] at hR
  by_cases hD : W.InDomW c π L
  · have eP : (scheme3T24 inst vk P₂ ok₂).P x = (H19.scheme inst vk).P x := by
      simp only [@scheme3T24_P inst vk P₂ ok₂ x, hxb, Bool.false_eq_true, ↓reduceIte]
    have eB : (K3T24 inst vk P₂ ok₂ K₀ KB).B x h = K₀.B x h := by
      simp only [K3T24_B VS K₀ KB x h, hxb, Bool.false_eq_true, ↓reduceIte]
    rw [eP] at hr ha
    rw [eB] at hBd
    have hD₀ := hK₀B x h hBd
    have hG : H19.post inst x h :=
      (H19.integrated inst vk x).post (VerifierProgram.reach_nil_iff.2 hr) ha hD₀ rfl
    have hBad : ¬ Lvm.FS.Bad L := fun hb' =>
      (muBip_lt_one (S := scheme3T24 _ vk P₂ ok₂) modeB hμ).1 (Or.inl hb')
    obtain ⟨a, _, hrp⟩ := ex_run24 hp
    have hz := replaySize24 _ (prog6_sched24 inst vk) (qlen_program inst vk) vk π L x a h hrp
    refine ⟨_, ?_, hR⟩
    rw [exe,ite_eq_left hD]
    exact (eden_child24 (elseBC CompactB.R15.terminal) XB.mem6B (by decide) hS hz).trans
      (eden24_S _ (prog6_sched24 inst vk) (qlen_program inst vk) XB.mem6B (by decide)
        hp hD.2.1 hD.2.2 (Wide.notStateHit_of_notBad6 hBad) hG.1.1 hG.2 hS)
  · have hk := hdrKey24_of_Ex hp
    rw [exe,ite_eq_right hD,ite_eq_left hS,ite_eq_right (show ¬ isB π = true by simp [hb]),hk]
    exact search_spec_acc (fun _ _ hp' => X.sFits_accV hp') ⟨_, hR⟩
end Cases
#print axioms childCaseT24
theorem bCaseT24 (VS : SProg) {inst : Inst24} {vk : Digest} (Φ : Phases) (d : Payload)
    (P : List UInt8 → VerifierProgram Bool) (ok : Digest → List UInt8 → Bool)
    (hSIB : ∀ x : List UInt8, Spec (P x) (fun h ↦ h = [])
      (fun b h ↦ b = true → ExtB (Fold.specInst d (hdrView P17B x)) h ∧ RGB h)
      ((Params17BS.εIB : ℝ≥0) : ℝ≥0∞) 0 0)
    (hF : ∀ x, Follows (P x) (opsOf (levsB P17B) (sched6B P17B))) (hQ : Wire.QLenAll P)
    (hkey : ∀ (c : Digest) (x : List UInt8), ok c x = true → (hdrView P17B x).vk = vk)
    (K₀ : KCert (H19.scheme inst vk) (Rel (accV VS vk))) (KB : KCert (schemeBT24 inst vk P ok) (Rel (accV VS vk)))
    (hKBB : ∀ (x : List UInt8) (h : List Ev), ¬ KB.B x h → (hSIB x).D [] h)
    (hKBext : ∀ (c : Digest) (x : List UInt8) (h : List Ev),
      KB.ext c x h = terminalWit (hdrView P17B x) (pick6 IDB h))
    (hLeaf : LeafShapesOK (scheme3T24 inst vk P ok) modeB)
    {L : Log} {c : Digest} {π front raw : Proof} (hS : isS π = true) (hb : isB π = true) (hπsz : π.size ∈ sizesBC)
    (hexp : expandFront π = some front) (hFM : FrontMatches front raw) (hBraw : isB raw = true)
    (hμ : μBip (S := scheme3T24 inst vk P ok) modeB (K3T24 inst vk P ok K₀ KB) L < 1)
    (hacc : (VBip (schemeBU Φ vk P ok) (fun _ => .bip224) c raw).runLog L = some true) :
    ∃ w, exe VS c π L = some w ∧ Rel (accV VS vk) c w := by
  have hFC : ∀ x, isBH x = true → CommitsIn (fun ht w => Op.cap ht w ∈ opsOf (levsB P17B) (sched6B P17B)) (P x) :=
    fun x _ => Cert.commitsIn_of_follows _ _ (hF x) fun _ _ h => h
  have hacc3 : (VBip (scheme3T24 inst vk P ok) modeB c raw).runLog L = some true := by
    rw [V3T24_on inst vk Φ P ok hFC c raw hBraw]; exact hacc
  obtain ⟨x, h, hok, hr, ha, hBd, hBp, hDc, hEx⟩ := final_goodT24 (K3T24 inst vk P ok K₀ KB) hLeaf L c raw hμ hacc3
  have hR := (K3T24 inst vk P ok K₀ KB).extract hok hr ha hBd hBp hDc
  have hp : ExBip (schemeBU Φ vk P ok) (fun _ => .bip224) (fun _ x h => (x, h)) c raw L = some (x, h) :=
    (Ex3T24_on inst vk Φ P ok hFC (fun (_ : Digest) (x : List UInt8) (h : List Ev) => (x, h)) c raw L
      hBraw).symm.trans (hEx (fun (_ : Digest) (x : List UInt8) (h : List Ev) => (x, h)))
  have hxb : isBH x = true := by
    rw [(ExBip_hdrB hp).1, isBH_take raw _ (by simp only [V.hdrLen]; omega)]
    exact hBraw
  have eE : (K3T24 inst vk P ok K₀ KB).ext c x h = terminalWit (hdrView P17B x) (pick6 IDB h) := by
    simp only [K3T24_ext inst vk P ok K₀ KB c x h, hxb, ↓reduceIte, hKBext c x h]
  rw [eE] at hR
  by_cases hD : W.InDomW c π L
  · have eP : (scheme3T24 inst vk P ok).P x = P x := by
      simp only [@scheme3T24_P inst vk P ok x, hxb, ↓reduceIte]
    have eB : (K3T24 inst vk P ok K₀ KB).B x h = KB.B x h := by
      simp only [K3T24_B VS K₀ KB x h, hxb, ↓reduceIte]
    rw [eP] at hr ha
    rw [eB] at hBd
    obtain ⟨⟨hpin, -⟩, cl, hma, htie, hgw⟩ :=
      (hSIB x).post (VerifierProgram.reach_nil_iff.2 hr) ha (hKBB x h hBd) rfl
    have he := joined_terminal (family inst) (fun _ _ _ => none) Φ vk P ok (hF x) (hQ.q x) hp
      hπsz hexp hFM hD (muBip_lt_one (S := scheme3T24 inst vk P ok) modeB hμ).1
      hpin hma htie hgw hS (hdrView P17B x) (hdrTapeBC (sizesBC_ok _ hπsz).1 hexp hFM (ExBip_hdrB hp).1)
    rw [joined,ite_eq_left hD] at he
    rw [exe,ite_eq_left hD]
    exact ⟨_, he, hR⟩
  · have hok2 : ok c x = true := (ok_schemeBU Φ vk P ok c x).symm.trans (ExBip_ok hp)
    have hkRaw : X.hdrKey6 raw = vk := by
      have hx : x = raw.data.toList.take (hdrLen P17) := (ExBip_hdrB hp).1
      rw [X.hdrKey6, ← hx]; exact hkey c x hok2
    have hkPi : hdrKey6C π = vk := (hdrKey6C_eq_of_front hπsz hexp hFM).trans hkRaw
    rw [exe,ite_eq_right hD,ite_eq_left hS,ite_eq_left hb,hkPi]
    exact search_spec_acc (fun _ _ hp' => X.sFits_accV hp') ⟨_, hR⟩
#print axioms bCaseT24
end Lvm6.H19.Merge

-- Adapted from CryptoOps #140 T24UCert and #229 CombinedCert.
set_option autoImplicit false
set_option maxRecDepth 11000
set_option maxHeartbeats 1500000
namespace Lvm6.H19.Merge
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.Bip Lvm.X Lvm.Nb Lvm6.X LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Cert
open Lvm6.Ty (phiVarsE)
open Lvm6.H19.Deploy Linked Lvm6.CompactB
open Lvm6.Subfield32.Snd (ExtB RGB)
open Lvm6.Subfield32.Deployed (IDB)
open scoped NNReal ENNReal
theorem ksOff (VS : SProg) (h : VS = Lvm6.W.VSoff) (vk : Digest) :
    KS (Rel ((XB.submissionOfB VS (exe VS) machine).acc vk))
      ((XB.submissionOfB VS (exe VS) machine).V vk) (XB.submissionOfB VS (exe VS) machine).E
      (XB.submissionOfB VS (exe VS) machine).ε (XB.submissionOfB VS (exe VS) machine).qV := by
  subst h
  exact ks_subWith Lvm6.W.VSoff (exe Lvm6.W.VSoff) machine
    (fun H vk' c π _ => by simp [Lvm6.W.VSoff, OProg.queries]) (fun c π L h => witness _ c π L h) vk
    (Lvm6.W.sSound_off (exe Lvm6.W.VSoff) vk)

theorem ksOn {d : Payload} (ho : actual = some d) (hg : Fold.valid d = true)
    (check : CheckRows d) (vk : Digest) :
    KS (Rel ((XB.submissionOfB (both d) (exe (both d)) machine).acc vk))
      ((XB.submissionOfB (both d) (exe (both d)) machine).V vk)
      (XB.submissionOfB (both d) (exe (both d)) machine).E
      (XB.submissionOfB (both d) (exe (both d)) machine).ε
      (XB.submissionOfB (both d) (exe (both d)) machine).qV := by
  let VS := both d
  have hs := (Fold.parts hg).1
  let i := instanceOf d hs
  let prog := Fold.program d
  let ok := Wire.pre (Fold.valid d) vk
  have hn : NodeSound (verify d) i := node hs check
  let K₀ : KCert (scheme i vk) (Rel (accV VS vk)) :=
    kcertMono (inclRel d vk) (key hn vk)
  let KB : KCert (schemeBT24 i vk prog ok) (Rel (accV VS vk)) :=
    kcertBT24 i vk (child i) prog ok (terminalKey ho hg check (child i) vk)
  let K := K3T24 i vk prog ok K₀ KB
  have hK₀B : ∀ x h, ¬ K₀.B x h → (integrated i vk x).D [] h := by
    intro x h hB
    by_contra hD
    exact hB (Or.inl hD)
  have hK₀ext : ∀ (c : Digest) (x : List UInt8) (h : List Ev),
      K₀.ext c x h = Wide.extract24 x h := fun _ _ _ => rfl
  have hKBB : ∀ x h, ¬ KB.B x h → (postB d hg x).D [] h := by
    intro x h hB
    by_contra hD
    exact hB (Or.inl hD)
  have hKBext : ∀ (c : Digest) (x : List UInt8) (h : List Ev),
      KB.ext c x h = terminalWit (hdrView P17B x) (pick6 IDB h) := fun _ _ _ => rfl
  have hε : εFSBip K ≤ (2 : ℝ≥0)⁻¹ ^ 128 := by
    have e0 := errors hn vk
    have he1 : K.ε = 0 := by
      show max K₀.ε KB.ε = 0
      rw [show K₀.ε = 0 from e0.1,show KB.ε = 0 from rfl,max_self]
    have he2 : K.εB = Params17BS.εIB := by
      show max K₀.εB KB.εB = Params17BS.εIB
      rw [show K₀.εB = εI6 from e0.2,show KB.εB = Params17BS.εIB from add_zero _]
      exact max_eq_right Lvm6.Params17B.εI_le_bip
    refine εFSBip_le_128 K ?_
    rw [he1, zero_add, he2]
  change KS (Rel ((submissionOf VS (exe VS) machine).acc vk))
    ((submissionOf VS (exe VS) machine).V vk) (submissionOf VS (exe VS) machine).E
    (submissionOf VS (exe VS) machine).ε (submissionOf VS (exe VS) machine).qV
  rw [submissionOf_acc, submissionOf_ε]
  have hNoFS : NoMerkleFS (scheme3T24 i vk prog ok) modeB := noMerkleFS_scheme3T24 i vk prog ok (Wire.follows d)
  have hLeaf : LeafShapesOK (scheme3T24 i vk prog ok) modeB := leafShapesOK_scheme3T24 i vk prog ok (Wire.follows d)
  have k := (KState.congr (kstate_of_kcert_bip (S := scheme3T24 i vk prog ok) modeB K hNoFS hLeaf)
    (V' := Vwith VS vk) (E' := exe VS) (by
    intro L c π _ hμ hacc
    have hμ' : μBip (S := scheme3T24 i vk prog ok) modeB K L < 1 := hμ
    cases hS : isS π
    · left
      obtain ⟨w, hw, hR⟩ := V_W_runLog VS vk c π hS hacc
      exact ⟨w, by rw [witness _ c π L hS, hw], hR⟩
    · rw [V_S VS vk c π hS] at hacc
      change (both d vk c π).runLog L = some true at hacc
      left
      cases hb : isB π
      · rw [both,ite_eq_right (by simp [hb])] at hacc
        have hv : (VBip (scheme3T24 i vk prog ok) modeB c π).runLog L = some true := by
          rw [V3T24_off i vk prog ok c π hb]
          exact refines d hs vk c π L hacc
        exact childCaseT24 VS K₀ KB hLeaf hK₀B hK₀ext hS hb hμ' hv
      · rw [both,ite_eq_left hb] at hacc
        obtain ⟨-,hπsz,front,raw,hexp,-,hBraw,-,hFM,haccBU⟩ :=
          Wire.replays (Fold.valid d) (Fold.finish d) prog (child i) L vk c π (Fold.refinement d) hacc
        exact bCaseT24 VS (child i) d prog ok (postB d hg) (Wire.follows d)
          (Wire.qlen d) (fun _ _ h => (header (d := d) h).2.2.2.1) K₀ KB hKBB hKBext hLeaf
          hS hb hπsz hexp hFM hBraw hμ' haccBU)).mono hε
  exact k.ks fun H c π => V_queries_le VS H (fun vk' c' π' _ => queries d H vk' c' π') vk c π


def entry (VS : SProg) : Submission :=
  { XB.submissionOfB VS (exe VS) machine with V := VTw.VwithS VS }

theorem entry_eq (VS : SProg) : entry VS = XB.submissionOfB VS (exe VS) machine := by
  simp only [entry,VTw.VwithS_eq,VTw.VwithT_eq]
  rfl

def live : SProg := loaded actual
def candidate : Submission := entry live

theorem compose (replay : ∀ d, actual = some d → Fold.valid d = true → CheckRows d) :
    CertificateR XB.declared6B candidate := by
  change CertificateR XB.declared6B (entry live)
  rw [entry_eq]
  have hc := computes_exe live
  have hsz := actual_headroom.1
  refine ⟨⟨fun vk => ?_, fun vk => ?_, hc, ?_⟩, ?_⟩
  · cases ho : actual with
    | none => exact ksOff live (by rw [live,ho];rfl) vk
    | some d =>
      cases hv : Fold.valid d
      · exact ksOff live (by rw [live,ho,loaded,ite_eq_right (by simp [hv])]) vk
      · rw [show live = both d by rw [live,ho,loaded,ite_eq_left hv]]
        exact ksOn ho hv (replay d ho hv) vk
  · rw [show (XB.submissionOfB live (exe live) machine).δ = 0 from
      submissionOf_δ live (exe live) machine]
    exact complete live _ rfl rfl rfl vk
  · refine ⟨by rw [show (XB.submissionOfB live (exe live) machine).ε =
        (2 : ℝ≥0)⁻¹ ^ 128 from submissionOf_ε live (exe live) machine]; rfl,
      by rw [show (XB.submissionOfB live (exe live) machine).δ = 0 from
        submissionOf_δ live (exe live) machine]; exact zero_le,
      show qVlvm ≤ 2 ^ 16 by decide, fun t => ?_, hsz⟩
    simp only [XB.submissionOfB, submissionOf, XB.fuel6B, extractorBudget]; omega
  · refine ⟨?_, by simp [XB.submissionOfB, submissionOf, XB.declared6B], le_rfl, fun t => ⟨le_of_eq ?_, ?_⟩⟩
    · simp only [XB.submissionOfB, submissionOf, XB.declared6B]; push_cast; norm_num
    · simp [XB.submissionOfB, XB.declared6B, XB.fuel6B]
    · simp only [XB.declared6B, extractorBudget]; omega

#print axioms ksOn
#print axioms ksOff
#print axioms compose
end Lvm6.H19.Merge
