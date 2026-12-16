-- Three-shape union scheme of `P17` (fallback), `Pure-Leaf_16` (`0x04`), and Shape B (`P17B`, `0x03`, `A3b`)
-- over unified 228-bit `Lvm.FS.Scheme`:
-- `levsLeaf`, `levs4`, `rLeaf`, `r4`, `scheme0L`, `scheme4`, `schemeBU`, `schemeLeafU`,
-- `caps4_P17`, `caps4_P17L`, `caps4_P17B`, `agree4A`, `agree4L`, `agree4B`,
-- `V4_off`, `Ex4_off`, `V4_leaf`, `Ex4_leaf`, `V4_on`, `Ex4_on`,
-- `K0`, `KLeafU`, `K0L`, `K4`, `K4_ext_off`, `K4_ext_leaf`, `g6_of_avail4`, `gLeaf_of_avail4`.
import Lvm6UnionBV
import Lvm6UnionBCongr
import Lvm6FormatP17B

set_option autoImplicit false

namespace Lvm6.Cert

open RecursionFast Lvm.T Lvm.FS Lvm.X LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Multiproof.SmallCaps
open Lvm6.X (pick6)
open Lvm6.Leaf (isLeaf isLeafH isLeafH_take progLeaf schemeLeaf KLeaf ExtLeaf RGLeaf IDLeaf specLeafG)
open scoped NNReal ENNReal

/-! ## Shape agreement helpers -/

/-- Every commitment shape in `ops` has the same `capOfL` and `occL` in `L` and `L'`. -/
def capsAgree (L L' : List V.Lev) (ops : List Op) : Bool :=
  ops.all fun o => match o with
    | .cap ht w => V.capOfL L ht w == V.capOfL L' ht w && V.occL L ht w == V.occL L' ht w
    | _ => true

theorem capsAgree_mem {L L' : List V.Lev} {ops : List Op} (h : capsAgree L L' ops = true) {ht w : ℕ}
    (hm : Op.cap ht w ∈ ops) : V.capOfL L ht w = V.capOfL L' ht w ∧ V.occL L ht w = V.occL L' ht w := by
  have ha := List.all_eq_true.mp h (.cap ht w) hm
  simp only [Bool.and_eq_true, beq_iff_eq] at ha
  exact ha

/-- A program following `ops` commits only at shapes appearing as `.cap` in `ops`. -/
theorem commitsIn_of_follows {K : ℕ → ℕ → Prop} :
    ∀ (p : VerifierProgram Bool) (ops : List Op), Follows p ops → (∀ ht w, Op.cap ht w ∈ ops → K ht w) →
      CommitsIn K p
  | .ret _, _, _, _ => trivial
  | .fail, _, _, _ => trivial
  | .grind _ _, _, h, _ => False.elim h
  | .read k, ops, h, hK => fun x => by
    cases ops with
    | nil => cases h.1
    | cons o os =>
      exact commitsIn_of_follows (k x) os (h.2 x) fun ht w hm => hK ht w (List.mem_cons_of_mem _ hm)
  | .sample k, ops, h, hK => fun c => by
    cases ops with
    | nil => cases h.1
    | cons o os =>
      exact commitsIn_of_follows (k c) os (h.2 c) fun ht w hm => hK ht w (List.mem_cons_of_mem _ hm)
  | .commit ht w k, ops, h, hK => by
    cases ops with
    | nil => cases h.1
    | cons o os =>
      have ho : o = Op.cap ht w := Option.some.inj h.1
      subst ho
      exact ⟨hK ht w List.mem_cons_self,
        commitsIn_of_follows k os h.2 fun a b hm => hK a b (List.mem_cons_of_mem _ hm)⟩
  | .query i ps k, ops, h, hK => fun r => by
    cases ops with
    | nil => cases h.1
    | cons o os =>
      exact commitsIn_of_follows (k r) os (h.2 r) fun ht w hm => hK ht w (List.mem_cons_of_mem _ hm)

/-! ## The three-shape union scheme (`P17` + `Pure-Leaf_16` + Shape B) -/

/-- `P17` + `Pure-Leaf_16` levels. -/
def levsLeaf : List V.Lev := P17.levs ++ P17L.levs

/-- All three shapes' levels: `P17`, `Pure-Leaf_16`, and Shape B (`levsB P17B`). -/
def levs4 : List V.Lev := P17.levs ++ P17L.levs ++ levsB P17B

/-- Read widths for `P17` + `Pure-Leaf_16`. -/
def rLeaf (x : List UInt8) : Option (ℕ → ℕ) :=
  if isLeafH x then some (V.rwOf (sched6L P17L)) else none

/-- Read widths across all three formats (`0x03` → Shape B, `0x04` → `Pure-Leaf_16`, else `P17`). -/
def r4 (x : List UInt8) : Option (ℕ → ℕ) :=
  if isBH x then some (V.rwOf (sched6B P17B)) else rLeaf x

/-- Inner union scheme (`P17` + `Pure-Leaf_16`). -/
noncomputable def scheme0L (Φ : Phases) (vk : Digest) : Scheme :=
  UB.mk3 (schemeOf (prog6 Φ) P17 vk) isLeafH progLeaf (schemeLeaf vk).ok
    (V.capOfL levsLeaf) (V.occL levsLeaf) rLeaf

/-- **`Pure-Leaf_16`'s scheme in `P17`'s statement format** (matching `schemeLeaf vk` on every field). -/
noncomputable def schemeLeafU (Φ : Phases) (vk : Digest) : Scheme :=
  UB.mkB (schemeOf (prog6 Φ) P17 vk) progLeaf (schemeLeaf vk).ok
    (V.capOfL P17L.levs) (V.occL P17L.levs) (fun _ => some (V.rwOf (sched6L P17L)))

/-- **The three-shape union scheme**: `isBH` → Shape B (`P₂, ok₂`), else `isLeafH` → `Pure-Leaf_16`, else `P17`. -/
noncomputable def scheme4 (Φ : Phases) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool)
    (ok₂ : Digest → List UInt8 → Bool) : Scheme :=
  UB.mk3 (scheme0L Φ vk) isBH P₂ ok₂ (V.capOfL levs4) (V.occL levs4) r4

/-- **Shape B's scheme in `P17`'s statement format**: `levsB P17B`'s caps and occupied words, `sched6B P17B`'s widths. -/
noncomputable def schemeBU (Φ : Phases) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool)
    (ok₂ : Digest → List UInt8 → Bool) : Scheme :=
  UB.mkB (scheme0L Φ vk) P₂ ok₂ (V.capOfL (levsB P17B)) (V.occL (levsB P17B))
    (fun _ => some (V.rwOf (sched6B P17B)))

theorem caps4_P17 : capsAgree levs4 P17.levs (opsOf P17.levs (sched6 P17)) = true := by
  unfold levs4; rw [opsOf_P17]; decide +kernel

theorem caps4_P17L : capsAgree levs4 P17L.levs (opsOf P17L.levs (sched6L P17L)) = true := by
  unfold levs4; decide +kernel

theorem caps4_P17B : capsAgree levs4 (levsB P17B) (opsOf (levsB P17B) (sched6B P17B)) = true := by
  unfold levs4; decide +kernel

theorem hdr_scheme0L (Φ : Phases) (vk : Digest) (π : Proof) :
    (scheme0L Φ vk).hdr π = V.hdr6 (toV P17) π := rfl

theorem hdr_schemeLeaf (vk : Digest) (π : Proof) :
    (schemeLeaf vk).hdr π = V.hdr6 (toV P17) π := rfl

section Agree

variable (Φ : Phases) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool) (ok₂ : Digest → List UInt8 → Bool)

/-- **Off versions 3 and 4, `scheme4` agrees with `schemeOf (prog6 Φ) P17 vk`** at `P17`'s committed shapes. -/
theorem agree4A (x : List UInt8) (hb : isBH x = false) (hl : isLeafH x = false) :
    Scheme.AgreeOn ((scheme4 Φ vk P₂ ok₂).atS x) ((schemeOf (prog6 Φ) P17 vk).atS x)
      (fun ht w => Op.cap ht w ∈ opsOf P17.levs (sched6 P17)) where
  decE := rfl
  decK := rfl
  chal := rfl
  rw := by
    change (match r4 x with | none => _ | some r => fun n => max 1 (r n)) = _
    simp only [r4, hb, rLeaf, hl, Bool.false_eq_true, ↓reduceIte]
    rfl
  cap ht w hm := (capsAgree_mem caps4_P17 hm).1
  occ ht w hm := (capsAgree_mem caps4_P17 hm).2

/-- **On version 4, `scheme4` agrees with `schemeLeaf vk`** at `P17L`'s committed shapes. -/
theorem agree4L (x : List UInt8) (hl : isLeafH x = true) :
    Scheme.AgreeOn ((scheme4 Φ vk P₂ ok₂).atS x) ((schemeLeaf vk).atS x)
      (fun ht w => Op.cap ht w ∈ opsOf P17L.levs (sched6L P17L)) where
  decE := (rfl : ((scheme4 Φ vk P₂ ok₂).atS x).decE = eOfBytes).trans (rfl : eOfBytes = ((schemeLeaf vk).atS x).decE)
  decK := (rfl : ((scheme4 Φ vk P₂ ok₂).atS x).decK = kOfBytes).trans (rfl : kOfBytes = ((schemeLeaf vk).atS x).decK)
  chal := (rfl : ((scheme4 Φ vk P₂ ok₂).atS x).chal = chalOf).trans (rfl : chalOf = ((schemeLeaf vk).atS x).chal)
  rw := by
    have h1 : ((scheme4 Φ vk P₂ ok₂).atS x).rw = fun n => max 1 (V.rwOf (sched6L P17L) n) := by
      change (match r4 x with | none => _ | some r => fun n => max 1 (r n)) = _
      simp only [r4, isBH_of_isLeafH hl, rLeaf, hl, Bool.false_eq_true, ↓reduceIte]
    have h2 : ((schemeLeaf vk).atS x).rw = V.rwOf (sched6L P17L) := rfl
    rw [h1, h2]
    funext n
    exact Nat.max_eq_right (V.rwOf_pos (sched6L P17L) n)
  cap ht w hm :=
    (rfl : ((scheme4 Φ vk P₂ ok₂).atS x).capOf ht w = V.capOfL levs4 ht w).trans
      ((capsAgree_mem caps4_P17L hm).1.trans (rfl : V.capOfL P17L.levs ht w = ((schemeLeaf vk).atS x).capOf ht w))
  occ ht w hm :=
    (rfl : ((scheme4 Φ vk P₂ ok₂).atS x).occ ht w = V.occL levs4 ht w).trans
      ((capsAgree_mem caps4_P17L hm).2.trans (rfl : V.occL P17L.levs ht w = ((schemeLeaf vk).atS x).occ ht w))

/-- **On version 3, `scheme4` agrees with `schemeBU`** at `levsB P17B`'s committed shapes. -/
theorem agree4B (x : List UInt8) (hb : isBH x = true) :
    Scheme.AgreeOn ((scheme4 Φ vk P₂ ok₂).atS x) ((schemeBU Φ vk P₂ ok₂).atS x)
      (fun ht w => Op.cap ht w ∈ opsOf (levsB P17B) (sched6B P17B)) where
  decE := rfl
  decK := rfl
  chal := rfl
  rw := by
    show (scheme4 Φ vk P₂ ok₂).rwAt x = (schemeBU Φ vk P₂ ok₂).rwAt x
    unfold Scheme.rwAt
    show (match r4 x with | none => _ | some r => fun n => max 1 (r n)) = _
    rw [r4, hb]
    rfl
  cap ht w hm := (capsAgree_mem caps4_P17B hm).1
  occ ht w hm := (capsAgree_mem caps4_P17B hm).2

end Agree

/-! ## Congruences -/

theorem hdr6_some {π : Proof} {x body : List UInt8} (e : V.hdr6 (toV P17) π = some (x, body)) :
    x = π.data.toList.take 824 := by
  unfold V.hdr6 at e
  split at e
  · exact (Prod.mk.inj (Option.some.inj e)).1.symm
  · cases e

theorem isBH_of_hdr {π : Proof} {x body : List UInt8} (e : V.hdr6 (toV P17) π = some (x, body)) :
    isBH x = isB π := by
  rw [hdr6_some e, isBH_take π 824 (by norm_num)]

theorem isLeafH_of_hdr {π : Proof} {x body : List UInt8} (e : V.hdr6 (toV P17) π = some (x, body)) :
    isLeafH x = isLeaf π := by
  rw [hdr6_some e, isLeafH_take π 824 (by norm_num)]

theorem agreeOff4 (Φ : Phases) (hF17 : PhasesFollow Φ P17) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool)
    (ok₂ : Digest → List UInt8 → Bool) (π : Proof) (hb : isB π = false) (hl : isLeaf π = false) :
    ∀ x body, (scheme0L Φ vk).hdr π = some (x, body) → isBH x = false ∧ isLeafH x = false ∧ ∃ K : ℕ → ℕ → Prop,
      CommitsIn K ((schemeOf (prog6 Φ) P17 vk).P x) ∧
        Scheme.AgreeOn ((scheme4 Φ vk P₂ ok₂).atS x) ((schemeOf (prog6 Φ) P17 vk).atS x) K := by
  intro x body e
  have hxb : isBH x = false := by rw [isBH_of_hdr e]; exact hb
  have hxl : isLeafH x = false := by rw [isLeafH_of_hdr e]; exact hl
  exact ⟨hxb, hxl, _, commitsIn_of_follows _ _ (prog6_sched Φ hF17 vk x) fun _ _ h => h,
    agree4A Φ vk P₂ ok₂ x hxb hxl⟩

theorem agreeLeaf4 (Φ : Phases) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool)
    (ok₂ : Digest → List UInt8 → Bool) (π : Proof) (hl : isLeaf π = true) :
    ∀ x body, (scheme0L Φ vk).hdr π = some (x, body) → isBH x = false ∧ isLeafH x = true ∧ ∃ K : ℕ → ℕ → Prop,
      CommitsIn K (progLeaf x) ∧
        Scheme.AgreeOn ((scheme4 Φ vk P₂ ok₂).atS x) ((schemeLeaf vk).atS x) K := by
  intro x body e
  have hxl : isLeafH x = true := by rw [isLeafH_of_hdr e]; exact hl
  have hxb : isBH x = false := isBH_of_isLeafH hxl
  exact ⟨hxb, hxl, _, commitsIn_of_follows _ _ (Lvm6.Leaf.progLeaf_follows x) fun _ _ h => h,
    agree4L Φ vk P₂ ok₂ x hxl⟩

theorem agreeOn4 (Φ : Phases) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool)
    (ok₂ : Digest → List UInt8 → Bool) (hFB : ∀ x, isBH x = true → CommitsIn
      (fun ht w => Op.cap ht w ∈ opsOf (levsB P17B) (sched6B P17B)) (P₂ x)) (π : Proof) (hb : isB π = true) :
    ∀ x body, (scheme0L Φ vk).hdr π = some (x, body) → isBH x = true ∧ ∃ K : ℕ → ℕ → Prop,
      CommitsIn K (P₂ x) ∧ Scheme.AgreeOn ((scheme4 Φ vk P₂ ok₂).atS x) ((schemeBU Φ vk P₂ ok₂).atS x) K := by
  intro x body e
  have hxb : isBH x = true := by rw [isBH_of_hdr e]; exact hb
  exact ⟨hxb, _, hFB x hxb, agree4B Φ vk P₂ ok₂ x hxb⟩

/-! ## The 3-format knowledge certificate (`K0`, `KLeafU`, `K0L`, `K4`) -/

section Snd

variable (hB : V.staticOk6 V.base6 = true) (VSB : SProg) (P₂ : List UInt8 → VerifierProgram Bool)
  (ok₂ : Digest → List UInt8 → Bool)

/-- `node6V` at `V.Φ6 V.base6 hB` for `fallbackVS`. -/
theorem node6V_base6_Φ6 :
    Stmt.node6V (fun _ => fallbackVS (V.Φ6 V.base6 hB)) (Node.Asm.rest6 V.base6 hB)
      (fun q => childFromPhysical (Node.Asm.trOfS q) (Node.Asm.σOfS q)) Node.Asm.σlOfS :=
  Stmt.node6V_of_eq (V.fallbackVS_Φ6 V.base6 hB) (Node.Asm.node6V_base6_fallback hB)

/-- **The deployed `P17` certificate into `VScU4`**, on `schemeOf (prog6 (V.Φ6 V.base6 hB)) P17 vk`. -/
noncomputable def K0 (vk : Digest) :
    KCert (schemeOf (prog6 (V.Φ6 V.base6 hB)) P17 vk) (Rel (accV (VScU4 VSB) vk)) :=
  kcertMono
    (kcertAsmG (V.phaseSpecs6 V.base6 hB) (V.openGood6 V.base6 hB) (V.phasesFollow6 V.base6 hB) vk
      (Xe6 V.base6 hB (node6V_base6_Φ6 hB) vk))
    (fun c w h => Rel_mono4_P17 VSB vk c w (by rwa [VSc6_on hB]))

theorem K0_ε_eq (vk : Digest) : (K0 hB VSB vk).ε = 0 := rfl
theorem K0_εB_eq (vk : Digest) : (K0 hB VSB vk).εB = εI6 + 0 := rfl
theorem K0_ext (vk : Digest) : (K0 hB VSB vk).ext = ExtSpec6F (Whir.I6 P17) := rfl

/-- Transport a `KCert` across two schemes with identical `Stmt`, `P`, `ok` without unifying other fields. -/
def kcertSameP {S₁ S₂ : Scheme} {R : Digest → Wit → Prop} (K : KCert S₁ R)
    (hStmt : S₁.Stmt = S₂.Stmt) (hP : ∀ x, S₁.P x = S₂.P (hStmt ▸ x))
    (hok : ∀ c x, S₁.ok c x = S₂.ok c (hStmt ▸ x)) : KCert S₂ R := by
  cases S₁; cases S₂; dsimp only at hStmt hP hok; subst hStmt
  have hPe : _ = _ := funext hP
  have hoke : _ = _ := funext fun c => funext (hok c)
  subst hPe hoke
  exact ⟨K.cert, K.ε, K.cert_ε, K.ε_lt_one, K.B, K.εB, K.εB_lt_one, K.B_nil, K.B_read, K.B_commit, K.B_group, K.ext,
    K.extract⟩

theorem kcertSameP_ε {S₁ S₂ : Scheme} {R : Digest → Wit → Prop} (K : KCert S₁ R)
    (hStmt : S₁.Stmt = S₂.Stmt) (hP : ∀ x, S₁.P x = S₂.P (hStmt ▸ x))
    (hok : ∀ c x, S₁.ok c x = S₂.ok c (hStmt ▸ x)) :
    (kcertSameP K hStmt hP hok).ε = K.ε := by
  cases S₁; cases S₂; dsimp only at hStmt hP hok; subst hStmt
  have hPe : _ = _ := funext hP; have hoke : _ = _ := funext fun c => funext (hok c)
  subst hPe hoke; rfl

theorem kcertSameP_εB {S₁ S₂ : Scheme} {R : Digest → Wit → Prop} (K : KCert S₁ R)
    (hStmt : S₁.Stmt = S₂.Stmt) (hP : ∀ x, S₁.P x = S₂.P (hStmt ▸ x))
    (hok : ∀ c x, S₁.ok c x = S₂.ok c (hStmt ▸ x)) :
    (kcertSameP K hStmt hP hok).εB = K.εB := by
  cases S₁; cases S₂; dsimp only at hStmt hP hok; subst hStmt
  have hPe : _ = _ := funext hP; have hoke : _ = _ := funext fun c => funext (hok c)
  subst hPe hoke; rfl

theorem kcertSameP_ext {S₁ S₂ : Scheme} {R : Digest → Wit → Prop} (K : KCert S₁ R)
    (hStmt : S₁.Stmt = S₂.Stmt) (hP : ∀ x, S₁.P x = S₂.P (hStmt ▸ x))
    (hok : ∀ c x, S₁.ok c x = S₂.ok c (hStmt ▸ x)) (c : Digest) (x : S₁.Stmt) (h : List Ev) :
    (kcertSameP K hStmt hP hok).ext c (hStmt ▸ x) h = K.ext c x h := by
  cases S₁; cases S₂; dsimp only at hStmt hP hok; subst hStmt
  have hPe : _ = _ := funext hP; have hoke : _ = _ := funext fun c => funext (hok c)
  subst hPe hoke; rfl

/-- Transport a `KCert` from `schemeLeaf vk` to `schemeLeafU Φ vk` without unfolding `Φ` or `sched`. -/
noncomputable def kcertLeafU (Φ : Phases) (vk : Digest) {R : Digest → Wit → Prop}
    (K : KCert (schemeLeaf vk) R) : KCert (schemeLeafU Φ vk) R :=
  kcertSameP K
    ((rfl : (schemeLeaf vk).Stmt = List UInt8).trans (rfl : List UInt8 = (schemeLeafU Φ vk).Stmt))
    (fun x => (rfl : (schemeLeaf vk).P x = progLeaf x).trans (rfl : progLeaf x = (schemeLeafU Φ vk).P x))
    (fun c x => (rfl : (schemeLeaf vk).ok c x = (schemeLeaf vk).ok c x).trans
      (rfl : (schemeLeaf vk).ok c x = (schemeLeafU Φ vk).ok c x))

theorem kcertLeafU_ε (Φ : Phases) (vk : Digest) {R : Digest → Wit → Prop} (K : KCert (schemeLeaf vk) R) :
    (kcertLeafU Φ vk K).ε = K.ε :=
  kcertSameP_ε K _ _ _

theorem kcertLeafU_εB (Φ : Phases) (vk : Digest) {R : Digest → Wit → Prop} (K : KCert (schemeLeaf vk) R) :
    (kcertLeafU Φ vk K).εB = K.εB :=
  kcertSameP_εB K _ _ _

theorem kcertLeafU_ext (Φ : Phases) (vk : Digest) {R : Digest → Wit → Prop} (K : KCert (schemeLeaf vk) R)
    (c : Digest) (x : List UInt8) (h : List Ev) :
    (kcertLeafU Φ vk K).ext c x h = K.ext c x h :=
  kcertSameP_ext K _ _ _ c x h

/-- **`Pure-Leaf_16`'s certificate into `VScU4`**, viewed over `schemeLeafU` (`Stmt`, `P`, `ok` defeq to `schemeLeaf`). -/
noncomputable def KLeafU (vk : Digest) :
    KCert (schemeLeafU (V.Φ6 V.base6 hB) vk) (Rel (accV (VScU4 VSB) vk)) :=
  kcertLeafU (V.Φ6 V.base6 hB) vk (KLeaf vk (Rel (accV (VScU4 VSB) vk)) (fun _ _ hlen hc => ⟨hlen, hc⟩))

theorem KLeafU_ε_eq (vk : Digest) : (KLeafU hB VSB vk).ε = 0 :=
  kcertLeafU_ε (V.Φ6 V.base6 hB) vk _

theorem KLeafU_εB_eq (vk : Digest) : (KLeafU hB VSB vk).εB = εI6 + 0 :=
  kcertLeafU_εB (V.Φ6 V.base6 hB) vk _

theorem KLeafU_ext (vk : Digest) (c : Digest) (x : List UInt8) (h : List Ev) :
    (KLeafU hB VSB vk).ext c x h = .leaf (Lvm6.blocksOfAt 17 (pick6 IDLeaf h)) :=
  kcertLeafU_ext (V.Φ6 V.base6 hB) vk _ c x h

/-- Inner certificate combining `P17` and `Pure-Leaf_16`. -/
noncomputable def K0L (vk : Digest) :
    KCert (scheme0L (V.Φ6 V.base6 hB) vk) (Rel (accV (VScU4 VSB) vk)) :=
  UB.kcert3 (K0 hB VSB vk) (KLeafU hB VSB vk)

/-- **The 3-format final knowledge certificate**: Shape B on `0x03`, `Pure-Leaf_16` on `0x04`, `P17` otherwise. -/
noncomputable def K4 (vk : Digest)
    (KB : KCert (schemeBU (V.Φ6 V.base6 hB) vk P₂ ok₂) (Rel (accV (VScU4 VSB) vk))) :
    KCert (scheme4 (V.Φ6 V.base6 hB) vk P₂ ok₂) (Rel (accV (VScU4 VSB) vk)) :=
  UB.kcert3 (K0L hB VSB vk) KB

theorem K4_ε_eq (vk : Digest)
    (KB : KCert (schemeBU (V.Φ6 V.base6 hB) vk P₂ ok₂) (Rel (accV (VScU4 VSB) vk))) :
    (K4 hB VSB P₂ ok₂ vk KB).ε = max 0 KB.ε := by
  change max (max (K0 hB VSB vk).ε (KLeafU hB VSB vk).ε) KB.ε = _
  rw [K0_ε_eq, KLeafU_ε_eq, max_self]

theorem K4_εB_eq (vk : Digest)
    (KB : KCert (schemeBU (V.Φ6 V.base6 hB) vk P₂ ok₂) (Rel (accV (VScU4 VSB) vk))) :
    (K4 hB VSB P₂ ok₂ vk KB).εB = max (εI6 + 0) KB.εB := by
  change max (max (K0 hB VSB vk).εB (KLeafU hB VSB vk).εB) KB.εB = _
  rw [K0_εB_eq, KLeafU_εB_eq, max_self]

/-- The final extraction map on `P17` (off `0x03` and `0x04`) is `P17`'s `ExtSpec6F`. -/
theorem K4_ext_off (vk : Digest)
    (KB : KCert (schemeBU (V.Φ6 V.base6 hB) vk P₂ ok₂) (Rel (accV (VScU4 VSB) vk)))
    (c : Digest) (x : List UInt8) (h : List Ev) (hxb : isBH x = false) (hxl : isLeafH x = false) :
    (K4 hB VSB P₂ ok₂ vk KB).ext c x h = ExtSpec6F (Whir.I6 P17) c x h := by
  change (if isBH x = true then KB.ext c x h else
    if isLeafH x = true then (KLeafU hB VSB vk).ext c x h else (K0 hB VSB vk).ext c x h) = _
  simp only [hxb, hxl, Bool.false_eq_true, ↓reduceIte, K0_ext]

/-- The final extraction map on `Pure-Leaf_16` (`0x04`) is `blocksOfAt 17 (pick6 IDLeaf h)`. -/
theorem K4_ext_leaf (vk : Digest)
    (KB : KCert (schemeBU (V.Φ6 V.base6 hB) vk P₂ ok₂) (Rel (accV (VScU4 VSB) vk)))
    (c : Digest) (x : List UInt8) (h : List Ev) (hxl : isLeafH x = true) :
    (K4 hB VSB P₂ ok₂ vk KB).ext c x h = .leaf (Lvm6.blocksOfAt 17 (pick6 IDLeaf h)) := by
  have hxb := isBH_of_isLeafH hxl
  change (if isBH x = true then KB.ext c x h else
    if isLeafH x = true then (KLeafU hB VSB vk).ext c x h else (K0 hB VSB vk).ext c x h) = _
  simp only [hxb, hxl, Bool.false_eq_true, ↓reduceIte, KLeafU_ext]

end Snd

end Lvm6.Cert
