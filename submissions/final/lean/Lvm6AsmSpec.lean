import Lvm6AsmRing
import Lvm6Stmt
import LvmCertSFrame
import Lvm6FSGroup
import LvmCompileCert
import LvmPotential
import LvmSpecRulesBasic

section
-- Lvm6FSCert
section
-- Lvm6FSScheme
-- lvm6 F1: facts about WP S's compiled scheme `schemeOf` (= V1's `V.scheme6V` walk) that the frame uses:
-- the seed (`FORMAT6.md` v2.5 §3), the commitments' caps and leaves (§5), and no language-level grind.

/-!
# `schemeOf` at `FORMAT6.md`'s bytes

`schemeOf prog sh vk` is V1's specified scheme (`Lvm6VSpec`) with the program `prog` (`V.schemeP`, WP ASM's
decision): the statement is the header bytes, reads of the widths `rwOf (sched6 sh)`, a draw `.sample` with
its proof of work as a `fail` branch. What this module checks:

* **`seedQ6`**, **`seed_length`**: after a passing header check, the seed is `a₀ ‖ HDR` (v2.5: `c`
  inside `HDR`), `168 + 16 v` bytes;
* **`leaf_P17`**: caps `2^7, 2^6, 2^5, 2^5, 2^5`, leaves of 368 and 256 bytes (level 0: 46 of 64 lanes;
  levels 1–4: 32-word rows), paths of 13, 13, 13, 12, 11 siblings (`P18`'s `leaf_P18` is in `Lvm6P18Park`);
* **`walk_noGrind`**: the schedule walk with any decision uses no `grind` node (season 1's compiler
  rejects it; grinding is the nonce lane and the draw's `pw` test). For `schemeOf prog`, `kcert6`'s
  `hng` is a hypothesis on `prog` (WP ASM: `prog6_noGrind`, from the schedule).

The draw value and the PoW lane are WP S's `e2OfE_chalOf` and `powOK6_iff`.
-/

set_option autoImplicit false

namespace Lvm6

open RecursionFast LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word

variable {prog : Shape → Digest → List UInt8 → VerifierProgram Bool} {sh : Shape} {vk : Digest}

/-- **The seed** (§3, v2.5): after a passing header check, the compiled verifier's second query is
`a₀ ‖ HDR` (v2.5: `enc6` is the header bytes; `c` is inside `HDR`). -/
theorem seedQ6 {c : Digest} {x : List UInt8} (_h : (schemeOf prog sh vk).ok c x = true) (a₀ : Digest) :
    (schemeOf prog sh vk).seedQ a₀ x = Lvm.FS.toQ (a₀.toList ++ x) := by
  simp [Lvm.FS.Scheme.seedQ, schemeOf, V.schemeP, V.scheme6V, V.enc6]

/-- The seed's length: `168 + 16 v` for a header of `hdrLen sh` bytes (856 at `P18` and `P17`). -/
theorem seed_length (a₀ : Digest) {x : List UInt8} (hx : x.length = hdrLen sh) :
    (a₀.toList ++ x).length = 168 + 16 * sh.phiVars := by
  simp only [List.length_append, Vector.length_toList, hx, hdrLen]
  omega

/-- **`P17`'s commitments** (§5, FORMAT6 v2.6; PORT17 C1): cap level, leaf bytes `8 · min(occ, w)`, siblings
`ht − lv`. -/
theorem leaf_P17 :
    [(20, 32), (18, 32), (17, 32)].map (fun p : ℕ × ℕ ↦
        (V.capOfL P17.levs p.1 p.2, 8 * min (V.occL P17.levs p.1 p.2) p.2,
          p.1 - V.capOfL P17.levs p.1 p.2)) =
      [(5, 216, 15), (4, 256, 14), (3, 256, 14)] := by decide +kernel

/-! ## No language-level grind -/

/-- A step of the specification that keeps "no grind" for every continuation that has it. -/
def NGSt (f : V.St) : Prop :=
  ∀ ps acc (k : V.Kt), (∀ ps' acc', (k ps' acc').NoGrind) → (f ps acc k).NoGrind

theorem ngSt_seq {f g : V.St} (hf : NGSt f) (hg : NGSt g) : NGSt (V.PS.seq f g) :=
  fun ps acc k hk ↦ hf ps acc _ fun ps' acc' ↦ hg ps' acc' k hk

theorem ngSt_skip : NGSt V.PS.skip := fun ps acc _ hk ↦ hk ps acc

theorem ngSt_rd (w : ℕ) : NGSt (V.PS.rd w) := fun ps _ _ hk ↦ fun _ ↦ hk ps _

theorem ngSt_draw (chk : ℕ → Bool) (upd : List ℕ → ℕ → List ℕ) : NGSt (V.PS.draw chk upd) :=
  by
    intro ps acc k hk c
    show LeanVM.Protocol.Compile.VerifierProgram.NoGrind
      (if chk (LeanVM.Protocol.Verifier.eToNat c) then
        k (upd ps (LeanVM.Protocol.Verifier.eToNat c)) (.c c :: acc) else .fail)
    split
    · exact hk _ _
    · trivial

theorem ngSt_cap (ht w : ℕ) : NGSt (V.PS.cap ht w) := fun ps acc _ hk ↦ hk ps _

theorem ngSt_reset : NGSt V.PS.reset := fun _ acc _ hk ↦ hk [] acc

theorem ngSt_opn (i : ℕ) : NGSt (V.PS.opn i) := fun ps _ _ hk ↦ fun _ ↦ hk ps _

theorem ngSt_rep {f : V.St} (hf : NGSt f) : ∀ m, NGSt (V.PS.rep f m)
  | 0 => ngSt_skip
  | m + 1 => ngSt_seq hf (ngSt_rep hf m)

theorem ngSt_posRest (ht : ℕ) : ∀ cs, NGSt (V.PS.posRest ht cs)
  | [] => ngSt_skip
  | _ :: cs => ngSt_seq (ngSt_draw _ _) (ngSt_posRest ht cs)

theorem ngSt_item (L : List V.Lev) (it : V.Item) : NGSt (V.PS.item L it) := by
  cases it with
  | E k => exact ngSt_rep (ngSt_rd _) _
  | K k => exact ngSt_rep (ngSt_rd _) _
  | cap i => exact ngSt_cap _ _
  | G g => exact ngSt_seq (ngSt_rd _) (ngSt_draw _ _)
  | D k => exact ngSt_rep (ngSt_draw _ _) _
  | B => exact ngSt_draw _ _
  | pos i g => exact ngSt_seq ngSt_reset (ngSt_seq (ngSt_rd _) (ngSt_seq (ngSt_draw _ _)
      (ngSt_posRest _ _)))
  | «open» i => exact ngSt_opn _

theorem ngSt_walk (L : List V.Lev) : ∀ items, NGSt (V.PS.walk L items)
  | [] => ngSt_skip
  | it :: r => ngSt_seq (ngSt_item L it) (ngSt_walk L r)

/-- **The schedule walk uses no `grind` node**, for every decision. -/
theorem walk_noGrind (dec : List UInt8 → List V.Val → Bool) (x : List UInt8) :
    ((V.scheme6V (toV sh) vk dec).P x).NoGrind :=
  ngSt_walk _ _ [] [] _ fun _ _ ↦ trivial

end Lvm6

end

section
-- LvmInvCert
-- New for lvm2 (J2C, J2′ at G0): a knowledge certificate from an invariant (J2C-DES §0, D3 "INV": no doom,
-- luck = "the invariant broke, or the extractor's luck"). J2C-DES's Lean probe,
-- as is.
-- (GOLF2 import pruning: dropped LvmSpecRulesCert: unused by this module.)

-- (GOLF2: 1 declarations that `certified` does not use moved verbatim to `LvmInvCertOff`, outside its import closure.)

set_option autoImplicit false
open LeanVM.Parameters LeanVM.Protocol.Compile RecursionFast VerifierProgram
open scoped NNReal ENNReal

namespace LeanVM.Protocol.Compile

/-- No doom. -/
def Cert.none (P : VerifierProgram Bool) : Cert P where
  D _ := False
  ε _ := 0
  read _ _ _ h := h
  grind _ _ h := h
  commit _ _ _ _ h := h
  group _ _ _ _ h := h.elim
  final _ _ h := h

namespace Spec
variable {P : VerifierProgram Bool} {Post : Bool → List Ev → Prop} {εmax L : ENNReal}

/-- `Spec.esc_le` for any postcondition, from the empty history. -/
theorem esc_le_inv (S : Spec P (fun h ↦ h = []) Post εmax L 0) :
    ∀ (q : VerifierProgram Bool) {l : List Ev}, P.Reachable l → P.after l = some q →
      esc (S.D []) l q ≤ S.V [] l
  | .ret true, l, hl, ha => by
    simp only [esc]
    split_ifs with hD
    · exact zero_le
    · exact S.retEnd (reach_nil_iff.2 hl) ha hD
  | .ret false, l, _, _ => by simp [esc]
  | .fail, l, _, _ => by simp [esc]
  | .read k, l, hl, ha => by
    simp only [esc]
    split_ifs with hD
    · exact zero_le
    · exact S.moveEnd (reach_nil_iff.2 hl) ha trivial hD
  | .grind b k, l, hl, ha => by
    simp only [esc]
    split_ifs with hD
    · exact zero_le
    · exact S.moveEnd (reach_nil_iff.2 hl) ha trivial hD
  | .commit ht w k, l, hl, ha => by
    simp only [esc]
    split_ifs with hD
    · exact zero_le
    · exact S.moveEnd (reach_nil_iff.2 hl) ha trivial hD
  | .sample k, l, hl, ha => by
    simp only [esc]
    calc (Fintype.card E : ENNReal)⁻¹ * ∑ c : E, esc (S.D []) (l ++ [Ev.sample c]) (k c)
        ≤ (Fintype.card E : ENNReal)⁻¹ * ∑ c : E, S.V [] (l ++ [Ev.sample c]) := by
          gcongr with c
          exact esc_le_inv S (k c) (.sample c hl ha) (by rw [after_snoc _ ha]; simp [after])
      _ ≤ S.V [] l := S.sample (reach_nil_iff.2 hl) ha
  | .query i ps k, l, hl, ha => by
    simp only [esc]
    split
    · rename_i rows hans
      exact (esc_le_inv S (k rows) (.query hl ha hans) (by rw [after_snoc _ ha]; simp [after])).trans
        (S.query (reach_nil_iff.2 hl) ha (by simpa using hans))
    · exact zero_le

/-- The invariant's group bound. -/
theorem inv_group (S : Spec P (fun h ↦ h = []) Post εmax L 0) (hL : L ≤ εmax)
    (hng : ∀ h, P.Reachable h → grindBits h = 0) {h : List Ev} {p : VerifierProgram Bool}
    (hr : P.Reachable h) (hb : Boundary h) (ha : P.after h = some p) (hD : S.D [] h) :
    esc (S.D []) h p ≤ εmax := by
  refine (esc_le_inv S p hr ha).trans ?_
  rcases eq_or_ne h [] with rfl | hne
  · exact (S.start_V [] rfl).trans hL
  · have := S.bound (reach_nil_iff.2 hr) hne ((endsMove_iff_boundary hne).2 hb) hD
    rwa [hng h hr, pow_zero, one_mul] at this

end Spec

/-- Two invariants: the escape of the conjunction is at most the sum. -/
theorem esc_and_le (D₁ D₂ : List Ev → Prop) : ∀ (p : VerifierProgram Bool) (h : List Ev),
    esc (fun h ↦ D₁ h ∧ D₂ h) h p ≤ esc D₁ h p + esc D₂ h p
  | .ret true, h => by
    simp only [esc]; split_ifs <;> simp_all
  | .ret false, h => by simp [esc]
  | .fail, h => by simp [esc]
  | .read k, h => by simp only [esc]; split_ifs <;> simp_all
  | .grind b k, h => by simp only [esc]; split_ifs <;> simp_all
  | .commit ht w k, h => by simp only [esc]; split_ifs <;> simp_all
  | .sample k, h => by
    simp only [esc]
    rw [← mul_add, ← Finset.sum_add_distrib]
    gcongr with c
    exact esc_and_le D₁ D₂ (k c) _
  | .query i ps k, h => by
    simp only [esc]
    split
    · exact esc_and_le D₁ D₂ _ _
    · simp

end LeanVM.Protocol.Compile

namespace Lvm.FS

/-- **A knowledge certificate from an invariant**: no doom; luck is "the invariant broke, or the
extractor's luck". -/
noncomputable def kcertOfInv {S : Scheme} {R : Digest → Wit → Prop} {εI εL : ℝ≥0} {L : ℝ≥0∞}
    {Ext : S.Stmt → List Ev → Prop}
    (SI : ∀ x, Spec (S.P x) (fun h ↦ h = []) (fun b h ↦ b = true → Ext x h) (εI : ℝ≥0∞) L 0)
    (hL : L ≤ εI) (hng : ∀ x h, (S.P x).Reachable h → grindBits h = 0)
    (BL : S.Stmt → List Ev → Prop) (BL_nil : ∀ x, ¬ BL x [])
    (BL_read : ∀ {x h k} (y : E), (S.P x).Reachable h → (S.P x).after h = some (.read k) →
      ¬ BL x h → ¬ BL x (h ++ [Ev.read y]))
    (BL_commit : ∀ {x h ht w k} (word : LeanVM.Protocol.Compile.Word), (S.P x).Reachable h →
      (S.P x).after h = some (.commit ht w k) → WellShaped w word → ¬ BL x h →
      ¬ BL x (h ++ [Ev.commit ht w word]))
    (BL_group : ∀ {x h p}, (S.P x).Reachable h → Boundary h → (S.P x).after h = some p →
      ((∃ k, p = .sample k) ∨ (∃ i ps k, p = .query i ps k)) → ¬ BL x h →
      esc (fun h' => ¬ BL x h') h p ≤ εL)
    (hlt : εI + εL < 1)
    (ext : Digest → S.Stmt → List Ev → Wit)
    (extract : ∀ {c x h}, S.ok c x = true → (S.P x).Reachable h →
      (S.P x).after h = some (.ret true) → Ext x h → ¬ BL x h →
      (∀ h', h' <+: h → Boundary h' → ¬ BL x h') → R c (ext c x h)) : KCert S R where
  cert x := Cert.none _
  ε := 0
  cert_ε _ _ _ _ hD := hD.elim
  ε_lt_one := zero_lt_one
  B x h := ¬ (SI x).D [] h ∨ BL x h
  εB := εI + εL
  εB_lt_one := hlt
  B_nil x := by
    simp only [not_or, not_not]; exact ⟨(SI x).start_D [] rfl, BL_nil x⟩
  B_read {x h k} y hr ha hB := by
    simp only [not_or, not_not] at hB ⊢
    exact ⟨(SI x).read y (reach_nil_iff.2 hr) ha hB.1, BL_read y hr ha hB.2⟩
  B_commit {x h ht w k} word hr ha hw hB := by
    simp only [not_or, not_not] at hB ⊢
    exact ⟨(SI x).commit word (reach_nil_iff.2 hr) ha hw hB.1, BL_commit word hr ha hw hB.2⟩
  B_group {x h p} hr hb ha hp hB := by
    simp only [not_or, not_not] at hB ⊢
    refine (esc_and_le _ _ p h).trans ?_
    rw [ENNReal.coe_add]
    exact add_le_add ((SI x).inv_group hL (hng x) hr hb ha hB.1) (BL_group hr hb ha hp hB.2)
  ext := ext
  extract {c x h} hok hr ha hB hBp _ := by
    simp only [not_or, not_not] at hB
    exact extract hok hr ha ((SI x).post (reach_nil_iff.2 hr) ha hB.1 rfl) hB.2
      (fun h' hp hb ↦ fun hbl ↦ hBp h' hp hb (Or.inr hbl))

end Lvm.FS

end

-- lvm6 F1: T5 of BLUEPRINT §5, the v6 instance of season 1's KCert ⇒ KState ⇒ KS compiler
-- (`kcertOfInv`, `kstate_of_kcert`, `εFS_le_of`), and the ledger `εFS ≤ 2^-128`.

/-!
# `kcert6`, `εFS_kcert6`

The S branch's knowledge certificate is season 1's form (`LvmCertSKJ.kcertSJ`): **no doom**
(`ε = 0`), luck "the program's invariant broke, or the extractor's luck" at
`εB = εI + εL = 7·2^-131 + 2^-132`, built by `kcertOfInv` from

* `SI x`: a whole-program specification of `P x` from the empty history, every group `≤ εI` (doom
  created at the commitments, PARAM's ledger: each group's `L₀ · errG g c ≤ εI`, `errG_le_εI`), lead
  `L ≤ εI`, with postcondition "an accepting return satisfies `Ext x h`" (T2–T4' assembled);
* no language-level proof of work (`hng`: for WP ASM's composed `prog6`, `prog6_noGrind`; grinding
  is the nonce lane and the draw's `pw` test);
* `X : Ext6 …`: the extractor's luck `BL` (its group bound `≤ 2^-132`, `εL ≤ logCap·2^-256`) and the
  extraction `ext` with `extract` (X2's obligations).

**`εFS_kcert6`**: `εFS = 0 + (εI + εL) + badCount/2^256 ≤ 2^-128` (`Params17.ledger_total`, PARAM at `P17`).
**`ks6`**: the contract's knowledge soundness of the compiled verifier, the probability of an
accepted, unextracted output at most `(Q + qV) · 2^-128` with `qV = 16384` (`KState.ks`).
**`sound6`**: the field `sound` of WP S's `Open6` (T5 with T8's `ExtEq6`) at a shape `sh` (PORT17 W1: `P17`), from the per-key specifications, extractor obligations and `ExtEq6` of `kcert6`.

The scheme is WP S's `schemeOf prog sh vk` (`Lvm6Stmt`: V1's `V.schemeP` of the program `prog`; WP ASM
takes `prog := prog6`, the composed phase programs).
-/

set_option autoImplicit false

namespace Lvm6

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.T
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open scoped NNReal ENNReal

/-! ## No proof of work in the language -/

section NoGrind

variable {α : Type}

/-- A reachable history of a program with no proof of work has no grind event (season 1's
`LvmCertSNo`, parked). -/
theorem reach_noGrind {p : VerifierProgram α} (hp : p.NoGrind) {h : List Ev}
    (hr : p.Reachable h) : ∀ e ∈ h, ∀ b, e ≠ Ev.grind b := by
  induction hr with
  | nil => simp
  | read x _ _ ih | sample x _ _ ih =>
    intro e he b; rcases List.mem_append.1 he with he | he
    · exact ih e he b
    · simp at he; subst he; simp
  | query _ _ _ ih =>
    intro e he b; rcases List.mem_append.1 he with he | he
    · exact ih e he b
    · simp at he; subst he; simp
  | commit word _ _ _ ih =>
    intro e he b; rcases List.mem_append.1 he with he | he
    · exact ih e he b
    · simp at he; subst he; simp
  | grind _ ha _ => exact ((VerifierProgram.NoGrind.after hp ha) : False).elim

/-- **`hng`**: a reachable history of a program with no proof of work ends in no grind. -/
theorem reach_grindBits {p : VerifierProgram α} (hp : p.NoGrind) {h : List Ev}
    (hr : p.Reachable h) : grindBits h = 0 := by
  have hn := reach_noGrind hp hr
  unfold grindBits
  split
  · rename_i b hb
    exact absurd rfl (hn _ (List.mem_of_getLast? hb) b)
  · rfl

end NoGrind

/-! ## The certificate -/

/-- `εI = 25·2^-133`: every group's escape (PARAM). -/
noncomputable abbrev εI6 : ℝ≥0 := 25 * (2 : ℝ≥0)⁻¹ ^ 133

/-- `εL = 0`: the extractor's luck is empty (`BL _ _ := False`). -/
noncomputable abbrev εL6 : ℝ≥0 := 0

/-- **The extractor's obligations** for a scheme `S`, relation `R` and the programs' postcondition
`Ext`: the luck `BL` and its rules (prover moves keep it out; a group escapes into it with
probability `≤ 2^-132`), and the extraction from an accepting history outside luck. -/
structure Ext6 (S : Scheme) (R : Digest → Wit → Prop) (Ext : S.Stmt → List Ev → Prop) where
  BL : S.Stmt → List Ev → Prop
  BL_nil : ∀ x, ¬ BL x []
  BL_read : ∀ {x h k} (y : E), (S.P x).Reachable h → (S.P x).after h = some (.read k) →
    ¬ BL x h → ¬ BL x (h ++ [Ev.read y])
  BL_commit : ∀ {x h ht w k} (word : LeanVM.Protocol.Compile.Word), (S.P x).Reachable h →
    (S.P x).after h = some (.commit ht w k) → WellShaped w word → ¬ BL x h →
    ¬ BL x (h ++ [Ev.commit ht w word])
  BL_group : ∀ {x h p}, (S.P x).Reachable h → Boundary h → (S.P x).after h = some p →
    ((∃ k, p = .sample k) ∨ (∃ i ps k, p = .query i ps k)) → ¬ BL x h →
    esc (fun h' => ¬ BL x h') h p ≤ (εL6 : ℝ≥0∞)
  ext : Digest → S.Stmt → List Ev → Wit
  extract : ∀ {c x h}, S.ok c x = true → (S.P x).Reachable h →
    (S.P x).after h = some (.ret true) → Ext x h → ¬ BL x h →
    (∀ h', h' <+: h → Boundary h' → ¬ BL x h') → R c (ext c x h)

theorem εI6_add_εL6_lt_one : εI6 + εL6 < 1 := by
  rw [← NNReal.coe_lt_coe]; push_cast; norm_num

variable {R : Digest → Wit → Prop} {Ext : List UInt8 → List Ev → Prop} {L : ℝ≥0∞}

set_option maxRecDepth 4000 in
/-- **T5: the knowledge certificate of the v6 scheme** (`kcertOfInv` on WP S's `schemeOf prog sh vk`;
for WP ASM's `prog6`, `hng` is `prog6_noGrind`). -/
noncomputable def kcert6 (prog : Shape → Digest → List UInt8 → VerifierProgram Bool) (sh : Shape)
    (vk : Digest)
    (SI : ∀ x, Spec ((schemeOf prog sh vk).P x) (fun h ↦ h = []) (fun b h ↦ b = true → Ext x h)
      (εI6 : ℝ≥0∞) L 0)
    (hL : L ≤ εI6) (hng : ∀ x, (prog sh vk x).NoGrind) (X : Ext6 (schemeOf prog sh vk) R Ext) :
    KCert (schemeOf prog sh vk) R :=
  kcertOfInv (S := schemeOf prog sh vk) (εI := εI6) (εL := εL6) SI hL
    (fun x _ hr ↦ reach_grindBits (hng x) hr) X.BL X.BL_nil X.BL_read X.BL_commit
    X.BL_group εI6_add_εL6_lt_one X.ext X.extract

section
variable {prog : Shape → Digest → List UInt8 → VerifierProgram Bool} {sh : Shape} {vk : Digest}
  {SI : ∀ x, Spec ((schemeOf prog sh vk).P x) (fun h ↦ h = []) (fun b h ↦ b = true → Ext x h)
    (εI6 : ℝ≥0∞) L 0}
  {hL : L ≤ εI6} {hng : ∀ x, (prog sh vk x).NoGrind} {X : Ext6 (schemeOf prog sh vk) R Ext}

set_option maxRecDepth 4000 in
/-- **The ledger**: `εFS (kcert6 …) = 0 + (25·2^-133 + 0) + badCount/2^256 ≤ 2^-128`. -/
theorem εFS_kcert6 : Scheme.εFS (kcert6 prog sh vk SI hL hng X) ≤ (2 : ℝ≥0)⁻¹ ^ 128 :=
  Scheme.εFS_le_of _ (by
    show (0 : ℝ≥0) + (εI6 + εL6) + 7 * (2 : ℝ≥0)⁻¹ ^ 133 ≤ (2 : ℝ≥0)⁻¹ ^ 128
    exact Params17.ledger_total)

/-- **Knowledge soundness of the compiled v6 verifier** in the contract's form: with `qV = 16384`
queries, an adversary of `Q` queries outputs an accepted, unextracted proof with probability at most
`(Q + qV) · 2^-128`. -/
theorem ks6 (F : Scheme.Fmt (kcert6 prog sh vk SI hL hng X))
    (hq : ∀ H c π, (((schemeOf prog sh vk).V c π).queries H).length ≤ Params17.qV) :
    KS R (schemeOf prog sh vk).V ((schemeOf prog sh vk).Ex (kcert6 prog sh vk SI hL hng X).ext)
      ((2 : ℝ≥0)⁻¹ ^ 128) Params17.qV :=
  ((Scheme.kstate_of_kcert _ F).mono (max_le εFS_kcert6 F.εCap_le)).ks hq

end

/-- **`Open6.sound` from `kcert6`** (T5 with T8): per key, the whole-program specification at `εI`,
the extractor's obligations, and `ExtEq6` against `kcert6`'s ideal extractor give a certificate with
`εFS ≤ 2^-128` and `ExtEq6`. -/
theorem sound6 {VS : Shape → SProg} {sh : Shape}
    {prog : Shape → Digest → List UInt8 → VerifierProgram Bool}
    {EX : Digest → RecursionFast.Proof → Log → Option Wit}
    {Ext : Digest → List UInt8 → List Ev → Prop}
    (SI : ∀ vk x, Spec ((schemeOf prog sh vk).P x) (fun h ↦ h = [])
      (fun b h ↦ b = true → Ext vk x h) (εI6 : ℝ≥0∞) L 0)
    (hL : L ≤ εI6) (hng : ∀ vk x, (prog sh vk x).NoGrind)
    (X : ∀ vk, Ext6 (schemeOf prog sh vk) (Rel (accV (VS sh) vk)) (Ext vk))
    (hE : ∀ vk, ExtEq6 EX (kcert6 prog sh vk (SI vk) hL (hng vk) (X vk))) :
    ∀ vk, ∃ K : KCert (schemeOf prog sh vk) (Rel (accV (VS sh) vk)),
      Scheme.εFS K ≤ (2 : ℝ≥0)⁻¹ ^ 128 ∧ ExtEq6 EX K :=
  fun vk ↦ ⟨_, εFS_kcert6, hE vk⟩

/-- **`Params17.qS` is the schedule's count** (FORMAT6 v2.6: 4,106; `qS_eq_params17`, PORT17: was `P18`'s
`Params.qS`, 4,349). -/
theorem qS_eq_params : qSOf P17 = Params17.qS := qS_eq_params17

end Lvm6

end

-- New for lvm6 (WP ASM): the composed whole-program specification of `prog6` from the phase
-- specifications (season 1's sequential composition `Spec.bind`, frame `Spec.frame`), its
-- certificate (F1's `kcert6`, `sound6`) and the refinement of V1's executable front.

/-!
# The composed specification of `prog6`

BLUEPRINT v3 §5 (T2–T5, T7). The phases' specifications are WP S's frozen `Prop`s, taken as
hypotheses where a phase is still being proved:

* `Stmt.commitSpec6 I Φ.commit` (T3a: pinned, one commitment, `Tied c₀`), `Stmt.treeSpec Φ.tree`
  (T2), **`Stmt.spongeSpec6`** (new here: the sponge batch in the same `DoomSpec` shape, relation
  `SGood`), `Stmt.typedSpecE Φ.typed TGood` (T4, typed phases and mini-bus), `Stmt.ringSpec6 Φ.ring`
  (T4', list form), `Stmt.openSpec6 I Φ.whir` (T3), `Stmt.noCommit` of the tree, sponge, typed and
  ring programs, and `(I sh).L₀ ≤ sh.L₀` (`CAND-decision.md`).

**`spec6`**: from the empty history, `prog6 Φ sh vk x` accepts only on histories where some candidate
the pinned history binds satisfies the good relation `GoodAll` (`TreeOkAt ∧ SGood ∧ TGood` for the
header view), every group's escape at most `εI`, lead `0`. Proof (`CAND-decision.md` §4): after the
commitment, either a candidate is good already (`ExtAll` holds and is kept: `extSpec`), or none is:
then the doom transfers of tree → sponge → typed run on `cands`, framed with `JT c₀` (pinned, one
commitment, `Tied c₀`; kept by `noCommit`), `doomed_ball` moves doom to the list with claim 0,
`batchJ` runs the ring phase on `ball` (framed with pinned and the commitment count), and the
opening rejects from one commitment and doom over `ball` (`doomChain`).

**`spec6G`** (W2, RG): the same with `RG` in the postcondition, run in the `ExtAll` branch by
`extChainG`: the ring phase's unconditional batching fact (`ringSpecU`, from `Stmt.ringSpec6` at its
own count: the batched claim is multiaffine and, by claim 0 and `Tied c₀`, every list member
satisfying it is a candidate) and the opening's facts `GWc sh cl` for that claim
(`Stmt.openGoodC`); `SI6G`, `kcertAsmG`, `sound_asmG` with `Ext = ExtAll ∧ RG I GWc sh` (any shape `sh`).
**`SI6`** is `kcert6`'s hypothesis `SI` for `schemeOf prog6`; **`sound_asm`** is WP S's
`Open6.sound` from the phase statements, the extractor's obligations (`Ext6`, X2) and `ExtEq6`.
**`refines6_asm`**: V1's front `VS6` with the decision `F6 := replay prog6` refines
`schemeOf prog6` (`VS6_refines` and `replay_refines`), so `Stmt.refines6 (VSasm Φ) (prog6 Φ)`.
-/

set_option autoImplicit false

namespace Lvm6

open LeanVM.Parameters LeanVM.Protocol.Compile Lvm.FS RecursionFast Lvm.T
open LeanVM.Protocol.EndToEnd.Front (Doomed)
open scoped ENNReal NNReal

/-! ## A trivial specification -/

/-- Any program, doom everywhere, potential `0`: the specification that carries a framed
invariant and nothing else. -/
def specTriv {α : Type} (p : VerifierProgram α) {εmax : ℝ≥0∞} :
    Spec p (fun _ ↦ True) (fun _ _ ↦ True) εmax 0 0 where
  D _ _ := True
  V _ _ := 0
  le_one _ _ := zero_le_one
  start_D _ _ := trivial
  start_V _ _ := le_rfl
  read _ _ _ _ := trivial
  grind _ _ _ := trivial
  commit _ _ _ _ _ := trivial
  sample _ _ := by simp
  query _ _ _ := le_rfl
  moveEnd _ _ _ hD := (hD trivial).elim
  retEnd _ _ hD := (hD trivial).elim
  retDoom _ _ _ := by simp
  post _ _ _ := trivial
  bound _ _ _ _ := by simp

/-! ## The new phase statement and the good relation -/

/-- **The sponge batch's doom transfer** (§6.3, same shape as `Stmt.treeSpec`): from the sponge
relation `SGood x` (CB's `SpongeClaims`/`OutRel` placed on the stack, CD) to its slice and stack
claims. -/
def Stmt.spongeSpec6 (spongeProg : Shape → Hdr → VerifierProgram TreeOut)
    (SGood : Hdr → Stack → Prop) : Prop :=
  ∀ sh x, DoomSpec (spongeProg sh x) (SGood x) (fun o q ↦ o.Holds sh.M q)

/-- **The good relation** of a header view: the tree relation for its root, the sponge's, the
typed phases'. -/
def GoodAll (SGood TGood : Hdr → Stack → Prop) (sh : Shape) (x : Hdr) (q : Stack) : Prop :=
  TreeOkAt sh.logN q x.h ∧ SGood x q ∧ TGood x q

/-- **What an accepting history gives the extractor**: it is pinned and one of its candidates is
good for the header's view. -/
def ExtAll (I : Shape → OpeningIface) (SGood TGood : Hdr → Stack → Prop) (sh : Shape)
    (x : List UInt8) (h : List Ev) : Prop :=
  (I sh).pinned h ∧ ∃ q ∈ (I sh).cands h, GoodAll SGood TGood sh (hdrView sh x) q

/-- **Claim 0 is multiaffine** (W1 F-3; WP MA's `commit6_ma`): every claim the commitment
returns (`RetAll`, WP MA's `Lvm6MultiaffBase`). -/
def Stmt.commitMA (commitProg : Shape → VerifierProgram StackClaim6) : Prop :=
  ∀ sh, RetAll (fun c0 : StackClaim6 ↦ c0.Multiaffine sh.M) (commitProg sh)

/-- **The tree's stack claims are multiaffine** (WP MA's `treeProgS6_ma`). -/
def Stmt.treeMA (treeProg : Shape → Hdr → VerifierProgram TreeOut) : Prop :=
  ∀ sh x, RetAll (fun o : TreeOut ↦ ∀ c ∈ o.claims, c.Multiaffine sh.M) (treeProg sh x)

/-- **The sponge's stack claims are multiaffine** (WP MA, once SPH's sponge phase exists). -/
def Stmt.spongeMA (spongeProg : Shape → Hdr → VerifierProgram TreeOut) : Prop :=
  ∀ sh x, RetAll (fun o : TreeOut ↦ ∀ c ∈ o.claims, c.Multiaffine sh.M) (spongeProg sh x)

/-- **The typed phases' stack claims are multiaffine** (WP MA's `typedPhase6_ma_at`). -/
def Stmt.typedMA (typedProg : Shape → Hdr → VerifierProgram (List StackClaim6)) : Prop :=
  ∀ sh x, RetAll (fun ty : List StackClaim6 ↦ ∀ c ∈ ty, c.Multiaffine sh.M) (typedProg sh x)

/-- The phase statements `spec6` assembles (`CAND-decision.md`). -/
structure PhaseSpecs (Φ : Phases) (I : Shape → OpeningIface) (SGood TGood : Hdr → Stack → Prop) :
    Prop where
  commit : Stmt.commitSpec6 I Φ.commit
  tree : Stmt.treeSpec Φ.tree
  sponge : Stmt.spongeSpec6 Φ.sponge SGood
  typed : Stmt.typedSpecE Φ.typed TGood
  ring : Stmt.ringSpec6 Φ.ring
  opening : Stmt.openSpec6 I Φ.whir
  /-- The list bound of the opening's interface is the shape's. -/
  listL : ∀ sh, (I sh).L₀ ≤ sh.L₀
  /-- The phases between the commitment and the opening commit nothing (K1, CB, Y1/MB; RS's:
  `ringPhase6_noCommit`). -/
  ncTree : ∀ sh x, Stmt.noCommit (Φ.tree sh x)
  ncSponge : ∀ sh x, Stmt.noCommit (Φ.sponge sh x)
  ncTyped : ∀ sh x, Stmt.noCommit (Φ.typed sh x)
  ncRing : ∀ sh sl st, Stmt.noCommit (Φ.ring sh sl st)
  /-- The claims the phases return are multiaffine (W1 F-3, `ringSpec6`'s hypothesis; WP MA:
  `commit6_ma`, `treeProgS6_ma`, `typedPhase6_ma_at`; the sponge's waits for SPH). -/
  maCommit : Stmt.commitMA Φ.commit
  maTree : Stmt.treeMA Φ.tree
  maSponge : Stmt.spongeMA Φ.sponge
  maTyped : Stmt.typedMA Φ.typed

/-- The list `ringSpec6` receives is multiaffine when each phase's claims are (WP MA). -/
theorem stackedOf_ma {μ : ℕ} {c0 : StackClaim6} {t s : TreeOut} {ty : List StackClaim6}
    (h0 : c0.Multiaffine μ) (ht : ∀ c ∈ t.claims, c.Multiaffine μ)
    (hs : ∀ c ∈ s.claims, c.Multiaffine μ) (hty : ∀ c ∈ ty, c.Multiaffine μ) :
    ∀ c ∈ stackedOf c0 t s ty, c.Multiaffine μ := by
  intro c hc
  simp only [stackedOf, List.mem_cons, List.mem_append] at hc
  rcases hc with rfl | hc | hc | hc
  · exact h0
  · exact ht c hc
  · exact hs c hc
  · exact hty c hc

section Chain

variable {Φ : Phases} {I : Shape → OpeningIface} {SGood TGood : Hdr → Stack → Prop}
  (H : PhaseSpecs Φ I SGood TGood) (sh : Shape)

/-- What the commitment establishes and every later phase keeps: pinned, one commitment, `Tied c₀`. -/
def JT (I : Shape → OpeningIface) (sh : Shape) (c0 : StackClaim6) (h : List Ev) : Prop :=
  (I sh).pinned h ∧ (commits h).length = 1 ∧ (I sh).Tied sh.M c0 h

theorem jt_append {c0 : StackClaim6} {h₀ l : List Ev} (hl : commits l = []) (h : JT I sh c0 h₀) :
    JT I sh c0 (h₀ ++ l) :=
  ⟨(I sh).pinned_append h₀ l h.1,
    (by rw [VerifierProgram.commits_app, hl, List.append_nil]; exact h.2.1),
    OpeningIface.Tied.append l h.1 h.2.2⟩

/-- A phase's doom transfer on the candidates, framed with `JT c₀`. -/
noncomputable def phaseSpec {α : Type} {p : VerifierProgram α} {Good : Stack → Prop}
    {Holds : α → Stack → Prop} (hD : DoomSpec p Good Holds) (hnc : Stmt.noCommit p)
    (c0 : StackClaim6) (R : Stack → Prop) :
    Spec p (fun h ↦ JT I sh c0 h ∧ Doomed (I sh).cands (fun q ↦ Good q ∧ R q) h)
      (fun out h ↦ Doomed (I sh).cands (fun q ↦ Holds out q ∧ R q) h ∧ JT I sh c0 h) εI 0 0 :=
  ((hD (I sh).cands R (I sh).pinned (I sh).cands_append (I sh).pinned_sub).some.frame (JT I sh c0)
    (fun h₀ l hr hj ↦ jt_append sh (hnc h₀ l hr) hj)).mono (fun _ hp ↦ ⟨⟨hp.1.1, hp.2⟩, hp.1⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-- `batchJ`: the `J₀` check, then the ring phase on the list (at most two slice sets), framed with
the pin and the commitment count. -/
noncomputable def batchSpec (sl : List SliceClaim) (st : List StackClaim6) (hsl : sl.length ≤ 2)
    (hma : ∀ c ∈ st, c.Multiaffine sh.M) :
    Spec (batchJ Φ sh sl st)
      (fun h ↦ ((I sh).pinned h ∧ (commits h).length = 1) ∧ Doomed (I sh).ball
        (fun q ↦ (∀ c ∈ sl, c.Holds sh.M q) ∧ ∀ c ∈ st, c.Holds sh.M q) h)
      (fun cl h ↦ (cl.Multiaffine sh.M ∧ Doomed (I sh).ball (fun q ↦ cl.Holds sh.M q) h) ∧
        ((I sh).pinned h ∧ (commits h).length = 1)) εI 0 0 :=
  (Spec.require (c := sl.length + st.length ≤ sh.J₀) (Post := fun _ h ↦ (((I sh).pinned h ∧
      (commits h).length = 1) ∧ Doomed (I sh).ball
        (fun q ↦ (∀ c ∈ sl, c.Holds sh.M q) ∧ ∀ c ∈ st, c.Holds sh.M q) h) ∧
      sl.length + st.length ≤ sh.J₀) fun _ hp hc ↦ ⟨hp, hc⟩).bind' fun _ ↦
    if hc : sl.length + st.length ≤ sh.J₀ then
      ((H.ring sh sl st hsl hc hma (I sh).ball (I sh).pinned (I sh).ball_append fun h hp ↦
          ⟨((I sh).ball_card h hp).1, ((I sh).ball_card h hp).2.trans (H.listL sh)⟩).some.frame
        (fun h ↦ (I sh).pinned h ∧ (commits h).length = 1) (fun h₀ l hr hj ↦
          ⟨(I sh).pinned_append h₀ l hj.1, by
            rw [VerifierProgram.commits_app, H.ncRing sh sl st h₀ l hr, List.append_nil]
            exact hj.2⟩)).mono
        (fun _ hp ↦ ⟨⟨hp.1.1.1, hp.1.2⟩, hp.1.1⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hp ↦ hc hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

open Classical in
/-- **No candidate good ⟹ rejection**: tree, sponge, typed phases on `cands`, `doomed_ball`,
`batchJ` and the opening on `ball`; each phase's claims are multiaffine (`Spec.retInv` with
`PhaseSpecs.ma*`), as `ringSpec6` and the opening ask. -/
noncomputable def doomChain (x : Hdr) (c0 : StackClaim6) (h0 : c0.Multiaffine sh.M) :
    Spec (rest6 Φ sh x c0)
      (fun h ↦ JT I sh c0 h ∧ Doomed (I sh).cands (fun q ↦ TreeOkAt sh.logN q x.h ∧
        SGood x q ∧ TGood x q) h) (fun b _ ↦ b = false) εI 0 0 :=
  ((phaseSpec sh (H.tree sh x) (H.ncTree sh x) c0 (fun q ↦ SGood x q ∧ TGood x q)).retInv
    (fun t ↦ ∀ c ∈ t.claims, c.Multiaffine sh.M) (H.maTree sh x).ret).bind' fun t ↦
  if ht : ∀ c ∈ t.claims, c.Multiaffine sh.M then
  (((phaseSpec sh (H.sponge sh x) (H.ncSponge sh x) c0
    (fun q ↦ t.Holds sh.M q ∧ TGood x q)).retInv
    (fun s ↦ ∀ c ∈ s.claims, c.Multiaffine sh.M) (H.maSponge sh x).ret).mono
    (fun _ hp ↦ ⟨hp.1.2, hp.1.1.mono fun _ hq ↦ ⟨hq.2.1, hq.1, hq.2.2⟩⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun s ↦
  if hs : ∀ c ∈ s.claims, c.Multiaffine sh.M then
  (((phaseSpec sh (H.typed sh x) (H.ncTyped sh x) c0
    (fun q ↦ s.Holds sh.M q ∧ t.Holds sh.M q)).retInv
    (fun ty ↦ ∀ c ∈ ty, c.Multiaffine sh.M) (H.maTyped sh x).ret).mono
    (fun _ hp ↦ ⟨hp.1.2, hp.1.1.mono fun _ hq ↦ ⟨hq.2.1, hq.2.2, hq.1⟩⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun ty ↦
  if hty : ∀ c ∈ ty, c.Multiaffine sh.M then
  ((batchSpec H sh [t.slices, s.slices] (stackedOf c0 t s ty) (by simp)
      (stackedOf_ma h0 ht hs hty)).mono
    (fun _ hp ↦ ⟨⟨hp.1.2.1, hp.1.2.2.1⟩, (OpeningIface.doomed_ball hp.1.2.2.2 hp.1.1).mono
      fun q hq ↦ by
      obtain ⟨hsl, hst⟩ := hq
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hsl
      simp only [stackedOf, List.mem_cons, List.mem_append, forall_eq_or_imp] at hst
      exact ⟨hst.1, fun c hc ↦ hst.2 c (Or.inr (Or.inr hc)), ⟨hsl.2, fun c hc ↦ hst.2 c (Or.inr
        (Or.inl hc))⟩, ⟨hsl.1, fun c hc ↦ hst.2 c (Or.inl hc)⟩⟩⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun cl ↦
  if hcl : cl.Multiaffine sh.M then
    (H.opening sh cl hcl).some.mono (fun _ hp ↦ ⟨hp.2.2, hp.1.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl
      le_rfl
  else Spec.dead.mono (fun _ hp ↦ hcl hp.1.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hty hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hs hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ ht hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

theorem extAll_append (x : List UInt8) (h₀ l : List Ev) (h : ExtAll I SGood TGood sh x h₀) :
    ExtAll I SGood TGood sh x (h₀ ++ l) :=
  ⟨(I sh).pinned_append h₀ l h.1, by rw [(I sh).cands_append h₀ l h.1]; exact h.2⟩

/-- **A good candidate stays**: any program keeps `ExtAll`. -/
noncomputable def extSpec {α : Type} (p : VerifierProgram α) (x : List UInt8) :
    Spec p (ExtAll I SGood TGood sh x) (fun _ h ↦ ExtAll I SGood TGood sh x h) εI 0 0 :=
  ((specTriv p).frame (ExtAll I SGood TGood sh x) fun h₀ l _ h ↦ extAll_append sh x h₀ l h).mono
    (fun _ h ↦ ⟨trivial, h⟩) (fun _ _ h ↦ h.2) le_rfl le_rfl le_rfl

/-- The two cases after the commitment. -/
def casePre (A B : List Ev → Prop) : Bool → List Ev → Prop
  | true => A
  | false => B

/-- **After the commitment**: a good candidate already, or doom of the good relation. -/
noncomputable def restSpec (x : List UInt8) (c0 : StackClaim6) (h0 : c0.Multiaffine sh.M) :
    Spec (rest6 Φ sh (hdrView sh x) c0)
      (fun h ↦ (I sh).pinned h ∧ (commits h).length = 1 ∧ (I sh).Tied sh.M c0 h)
      (fun b h ↦ b = true → ExtAll I SGood TGood sh x h) εI 0 0 := by
  classical
  refine (Spec.exPre (ι := Bool) (Pre := casePre (ExtAll I SGood TGood sh x)
    (fun h ↦ JT I sh c0 h ∧ Doomed (I sh).cands (fun q ↦ GoodAll SGood TGood sh
      (hdrView sh x) q) h)) fun i ↦ ?_).mono (fun h hp ↦ ?_) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  · cases i
    · exact (doomChain H sh (hdrView sh x) c0 h0).mono (fun _ h ↦ h) (fun b _ hb hb' ↦ by
        simp [hb] at hb') le_rfl le_rfl le_rfl
    · exact (extSpec sh _ x).mono (fun _ h ↦ h) (fun _ _ h _ ↦ h) le_rfl le_rfl le_rfl
  · by_cases he : ExtAll I SGood TGood sh x h
    · exact ⟨true, he⟩
    · exact ⟨false, hp, fun q hq hg ↦ he ⟨hp.1, q, hq, hg⟩⟩

open Classical in
/-- **The composed specification of `prog6`** (T2–T4' assembled into `kcert6`'s shape). -/
noncomputable def spec6 (vk : Digest) (x : List UInt8) :
    Spec (prog6 Φ sh vk x) (fun h ↦ h = []) (fun b h ↦ b = true → ExtAll I SGood TGood sh x h)
      εI 0 0 :=
  ((H.commit sh).some.retInv (fun c0 ↦ c0.Multiaffine sh.M) (H.maCommit sh).ret).bind' fun c0 ↦
    if h0 : c0.Multiaffine sh.M then
      (restSpec H sh x c0 h0).mono (fun _ hp ↦ hp.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hp ↦ h0 hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end Chain

/-! ## The extractor's conjunct outside the doom (W2; X6b F-X6b-2/F-X6b-3)

The extractor (X5's `SFront6.goodL`) needs facts about the opening's challenges on every accepting
available log: every fold pair outside the MCA exceptional set of its word, the claim back through every
fold, the level transitions' agreement. An accepting available log runs the `ExtAll` branch of
`restSpec` (the doom branch rejects), where `extSpec` carried nothing about the opening. `spec6G` runs
the opening's unconditional specification there (`Stmt.openGood6`, no doom precondition), so `kcert6`'s
`Ext` is `ExtAll ∧ GW`. The doom branch and every group's escape are `spec6`'s. -/

/-- **T3 with the extractor's facts** (W1/W2): from one commitment, the opening accepts only on
histories where `GW sh` holds, each group's escape at most `εI`; no doom precondition. -/
def Stmt.openGood6 (GW : Shape → List Ev → Prop)
    (whirProg : Shape → StackClaim6 → VerifierProgram Bool) : Prop :=
  ∀ sh cl, Nonempty (Spec (whirProg sh cl) (fun h ↦ (commits h).length = 1)
    (fun b h ↦ b = true → GW sh h) εI 0 0)

/-- **T3 with the extractor's facts, indexed by the opening's claim** (RG): `Stmt.openGood6` whose
facts may name the claim `cl` the opening was run on, so the extractor can match them with the ring
phase's output. W1's `openGood_W1` proves it for `GWDc sh cl h` (`GWD` with the existential `cl`
replaced by the parameter: its proof's witness is already `cl`). -/
def Stmt.openGoodC (GWc : Shape → StackClaim6 → List Ev → Prop)
    (whirProg : Shape → StackClaim6 → VerifierProgram Bool) : Prop :=
  ∀ sh cl, Nonempty (Spec (whirProg sh cl) (fun h ↦ (commits h).length = 1)
    (fun b h ↦ b = true → GWc sh cl h) εI 0 0)

/-- A claim-free `Stmt.openGood6` is a `Stmt.openGoodC`. -/
theorem Stmt.openGoodC_of {GW : Shape → List Ev → Prop}
    {whirProg : Shape → StackClaim6 → VerifierProgram Bool} (HG : Stmt.openGood6 GW whirProg) :
    Stmt.openGoodC (fun sh _ h ↦ GW sh h) whirProg := HG

/-! ### RG: the ring phase's unconditional batching fact (W1 F-W2-4) -/

open Classical in
/-- **The ring phase without doom** (RG's ring step; from `Stmt.ringSpec6` alone, same group, same
escape): on any history set `C` stable under `G` with at most `L₀` members, the batched claim is
multiaffine and every member of `C` that satisfies it satisfies every slice and stacked claim. Proof:
`Stmt.ringSpec6` at the members of `C` that fail some input claim (a subset, so stable and at most
`L₀`; doomed by definition). For `ringPhase6` the count is `ringSpec6_asm`'s: `card_bad6_le` per
member (`(|st| + 3)·|E2|^32` bad draws), `≤ εI` at `L₀` by `errG_le_εI`. -/
noncomputable def ringSpecU {ringProg : Shape → List SliceClaim → List StackClaim6 →
      VerifierProgram StackClaim6} (HR : Stmt.ringSpec6 ringProg) (sh : Shape) (sl : List SliceClaim)
    (st : List StackClaim6) (hsl : sl.length ≤ 2) (hc : sl.length + st.length ≤ sh.J₀)
    (hma : ∀ c ∈ st, c.Multiaffine sh.M) (C : List Ev → Set Stack) (G : List Ev → Prop)
    (hC : ∀ h₀ l, G h₀ → C (h₀ ++ l) = C h₀) (hcard : ∀ h, G h → (C h).Finite ∧ (C h).ncard ≤ sh.L₀) :
    Spec (ringProg sh sl st) G (fun out h ↦ out.Multiaffine sh.M ∧ ∀ q ∈ C h, out.Holds sh.M q →
      (∀ c ∈ sl, c.Holds sh.M q) ∧ ∀ c ∈ st, c.Holds sh.M q) εI 0 0 :=
  (HR sh sl st hsl hc hma
    (fun h ↦ {q | q ∈ C h ∧ ¬ ((∀ c ∈ sl, c.Holds sh.M q) ∧ ∀ c ∈ st, c.Holds sh.M q)}) G
    (fun h₀ l hg ↦ by simp only [hC h₀ l hg])
    (fun h hg ↦ by
      have hsub := Set.sep_subset (C h) fun q ↦ ¬ ((∀ c ∈ sl, c.Holds sh.M q) ∧ ∀ c ∈ st, c.Holds sh.M q)
      exact ⟨(hcard h hg).1.subset hsub, (Set.ncard_le_ncard hsub (hcard h hg).1).trans (hcard h hg).2⟩)).some.mono
    (fun _ hg ↦ ⟨hg, fun _ hq ↦ hq.2⟩)
    (fun _ _ hp ↦ ⟨hp.1, fun q hq ho ↦ by_contra fun hn ↦ hp.2 q ⟨hq, hn⟩ ho⟩) le_rfl le_rfl le_rfl

/-- **RG for the deployed ring phase** (`ringPhase6`, §6.5 at v2.4): `ringSpecU` at
`ringSpec6_asm`. -/
noncomputable def ringPhase6U (sh : Shape) (sl : List SliceClaim) (st : List StackClaim6)
    (hsl : sl.length ≤ 2) (hc : sl.length + st.length ≤ sh.J₀) (hma : ∀ c ∈ st, c.Multiaffine sh.M)
    (C : List Ev → Set Stack) (G : List Ev → Prop) (hC : ∀ h₀ l, G h₀ → C (h₀ ++ l) = C h₀)
    (hcard : ∀ h, G h → (C h).Finite ∧ (C h).ncard ≤ sh.L₀) :
    Spec (ringPhase6 sh sl st) G (fun out h ↦ out.Multiaffine sh.M ∧ ∀ q ∈ C h, out.Holds sh.M q →
      (∀ c ∈ sl, c.Holds sh.M q) ∧ ∀ c ∈ st, c.Holds sh.M q) εI 0 0 :=
  ringSpecU ringSpec6_asm sh sl st hsl hc hma C G hC hcard

/-- **The batching tie**: every list member that satisfies `cl` is a candidate (with `Tied c₀`, from
claim 0 of the batch). -/
def BatchTie (I : Shape → OpeningIface) (sh : Shape) (cl : StackClaim6) (h : List Ev) : Prop :=
  ∀ q ∈ (I sh).ball h, cl.Holds sh.M q → q ∈ (I sh).cands h

/-- **RG**: the opening ran on a multiaffine claim `cl` tied to the candidates, and its facts
`GWc sh cl` hold. -/
def RG (I : Shape → OpeningIface) (GWc : Shape → StackClaim6 → List Ev → Prop) (sh : Shape)
    (h : List Ev) : Prop :=
  ∃ cl : StackClaim6, cl.Multiaffine sh.M ∧ BatchTie I sh cl h ∧ GWc sh cl h

theorem batchTie_append {I : Shape → OpeningIface} {sh : Shape} {cl : StackClaim6} {h₀ : List Ev}
    (l : List Ev) (hp : (I sh).pinned h₀) (ht : BatchTie I sh cl h₀) : BatchTie I sh cl (h₀ ++ l) := by
  intro q hq hcl
  rw [(I sh).cands_append h₀ l hp]
  exact ht q (by rwa [(I sh).ball_append h₀ l hp] at hq) hcl

/-- What `descends` uses: a list member satisfying the opening's claim is the pinned candidate. -/
theorem RG.mem_cands {I : Shape → OpeningIface} {GWc : Shape → StackClaim6 → List Ev → Prop}
    {sh : Shape} {h : List Ev} (hr : RG I GWc sh h) :
    ∃ cl : StackClaim6, cl.Multiaffine sh.M ∧ GWc sh cl h ∧
      ∀ q ∈ (I sh).ball h, cl.Holds sh.M q → q ∈ (I sh).cands h :=
  let ⟨cl, hm, ht, hg⟩ := hr; ⟨cl, hm, hg, ht⟩

section ChainG

variable {Φ : Phases} {I : Shape → OpeningIface} {SGood TGood : Hdr → Stack → Prop}
  (H : PhaseSpecs Φ I SGood TGood) {GWc : Shape → StackClaim6 → List Ev → Prop}
  (HG : Stmt.openGoodC GWc Φ.whir) (sh : Shape)

/-- The `ExtAll` branch's frame: a good candidate and one commitment. -/
def ExtC (I : Shape → OpeningIface) (SGood TGood : Hdr → Stack → Prop) (sh : Shape) (x : List UInt8)
    (h : List Ev) : Prop :=
  ExtAll I SGood TGood sh x h ∧ (commits h).length = 1

theorem extC_append (x : List UInt8) {h₀ l : List Ev} (hl : commits l = [])
    (h : ExtC I SGood TGood sh x h₀) : ExtC I SGood TGood sh x (h₀ ++ l) :=
  ⟨extAll_append sh x h₀ l h.1, by rw [VerifierProgram.commits_app, hl, List.append_nil]; exact h.2⟩

/-- `ExtC` with claim 0 tied to the candidates (RG). -/
def ExtT (I : Shape → OpeningIface) (SGood TGood : Hdr → Stack → Prop) (sh : Shape) (x : List UInt8)
    (c0 : StackClaim6) (h : List Ev) : Prop :=
  ExtC I SGood TGood sh x h ∧ (I sh).Tied sh.M c0 h

theorem extT_append (x : List UInt8) (c0 : StackClaim6) {h₀ l : List Ev} (hl : commits l = [])
    (h : ExtT I SGood TGood sh x c0 h₀) : ExtT I SGood TGood sh x c0 (h₀ ++ l) :=
  ⟨extC_append sh x hl h.1, OpeningIface.Tied.append l h.1.1.1 h.2⟩

/-- A phase that commits nothing keeps `ExtT`. -/
noncomputable def extTSpec {α : Type} (p : VerifierProgram α) (hnc : Stmt.noCommit p) (x : List UInt8)
    (c0 : StackClaim6) :
    Spec p (ExtT I SGood TGood sh x c0) (fun _ h ↦ ExtT I SGood TGood sh x c0 h) εI 0 0 :=
  ((specTriv p).frame (ExtT I SGood TGood sh x c0) fun h₀ l hr h ↦
    extT_append sh x c0 (hnc h₀ l hr) h).mono
    (fun _ h ↦ ⟨trivial, h⟩) (fun _ _ h ↦ h.2) le_rfl le_rfl le_rfl

open Classical in
/-- **The `ExtAll` branch with the opening's and the ring's facts**: the phases keep `ExtT` (their
claims multiaffine by `PhaseSpecs.ma*`), the ring phase runs `ringSpecU` on `ball` (claim 0 is the
head of the stack list, so with `Tied c₀` the batched claim is tied to `cands`), and the opening's
`Stmt.openGoodC` adds `GWc sh cl` for that same `cl`. -/
noncomputable def extChainG (x : List UInt8) (c0 : StackClaim6) (h0 : c0.Multiaffine sh.M) :
    Spec (rest6 Φ sh (hdrView sh x) c0) (ExtT I SGood TGood sh x c0)
      (fun b h ↦ b = true → ExtAll I SGood TGood sh x h ∧ RG I GWc sh h) εI 0 0 :=
  ((extTSpec sh (Φ.tree sh (hdrView sh x)) (H.ncTree sh _) x c0).retInv
    (fun t ↦ ∀ c ∈ t.claims, c.Multiaffine sh.M) (H.maTree sh _).ret).bind' fun t ↦
  if ht : ∀ c ∈ t.claims, c.Multiaffine sh.M then
  (((extTSpec sh (Φ.sponge sh (hdrView sh x)) (H.ncSponge sh _) x c0).retInv
    (fun s ↦ ∀ c ∈ s.claims, c.Multiaffine sh.M) (H.maSponge sh _).ret).mono
    (fun _ hp ↦ hp.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun s ↦
  if hs : ∀ c ∈ s.claims, c.Multiaffine sh.M then
  (((extTSpec sh (Φ.typed sh (hdrView sh x)) (H.ncTyped sh _) x c0).retInv
    (fun ty ↦ ∀ c ∈ ty, c.Multiaffine sh.M) (H.maTyped sh _).ret).mono
    (fun _ hp ↦ hp.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun ty ↦
  if hty : ∀ c ∈ ty, c.Multiaffine sh.M then
  ((Spec.require (c := [t.slices, s.slices].length + (stackedOf c0 t s ty).length ≤ sh.J₀)
      (Post := fun _ h ↦ ExtT I SGood TGood sh x c0 h ∧
        [t.slices, s.slices].length + (stackedOf c0 t s ty).length ≤ sh.J₀)
      fun _ hp hc ↦ ⟨hp.1, hc⟩).bind' fun _ ↦
    if hc : [t.slices, s.slices].length + (stackedOf c0 t s ty).length ≤ sh.J₀ then
      ((ringSpecU H.ring sh [t.slices, s.slices] (stackedOf c0 t s ty) (by simp) hc
          (stackedOf_ma h0 ht hs hty) (I sh).ball (I sh).pinned (I sh).ball_append fun h hp ↦
          ⟨((I sh).ball_card h hp).1, ((I sh).ball_card h hp).2.trans (H.listL sh)⟩).frame
        (ExtT I SGood TGood sh x c0) fun h₀ l hr hj ↦
          extT_append sh x c0 (H.ncRing sh _ _ h₀ l hr) hj).mono
        (fun _ hp ↦ ⟨hp.1.1.1.1, hp.1⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hp ↦ hc hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun cl ↦
  ((HG sh cl).some.frame
    (fun h ↦ ExtAll I SGood TGood sh x h ∧ cl.Multiaffine sh.M ∧ BatchTie I sh cl h)
    fun h₀ l _ h ↦ ⟨extAll_append sh x h₀ l h.1, h.2.1, batchTie_append l h.1.1 h.2.2⟩).mono
    (fun _ hp ↦ ⟨hp.2.1.2, hp.2.1.1, hp.1.1, fun q hq hcl ↦
      (hp.2.2 q hq).1 ((hp.1.2 q hq hcl).2 c0 (by simp [stackedOf]))⟩)
    (fun _ _ hp hb ↦ ⟨hp.2.1, cl, hp.2.2.1, hp.2.2.2, hp.1 hb⟩) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hty hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hs hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ ht hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-- **After the commitment, with the opening's and the ring's facts**: `restSpec`'s two cases, the
`ExtAll` one by `extChainG`. -/
noncomputable def restSpecG (x : List UInt8) (c0 : StackClaim6) (h0 : c0.Multiaffine sh.M) :
    Spec (rest6 Φ sh (hdrView sh x) c0)
      (fun h ↦ (I sh).pinned h ∧ (commits h).length = 1 ∧ (I sh).Tied sh.M c0 h)
      (fun b h ↦ b = true → ExtAll I SGood TGood sh x h ∧ RG I GWc sh h) εI 0 0 := by
  classical
  refine (Spec.exPre (ι := Bool) (Pre := casePre (ExtT I SGood TGood sh x c0)
    (fun h ↦ JT I sh c0 h ∧ Doomed (I sh).cands (fun q ↦ GoodAll SGood TGood sh
      (hdrView sh x) q) h)) fun i ↦ ?_).mono (fun h hp ↦ ?_) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  · cases i
    · exact (doomChain H sh (hdrView sh x) c0 h0).mono (fun _ h ↦ h) (fun b _ hb hb' ↦ by
        simp [hb] at hb') le_rfl le_rfl le_rfl
    · exact extChainG H HG sh x c0 h0
  · by_cases he : ExtAll I SGood TGood sh x h
    · exact ⟨true, ⟨he, hp.2.1⟩, hp.2.2⟩
    · exact ⟨false, hp, fun q hq hg ↦ he ⟨hp.1, q, hq, hg⟩⟩

open Classical in
/-- **The composed specification with the extractor's conjuncts**: `spec6` whose postcondition also
carries `RG` (the opening's claim multiaffine and tied to the candidates, the opening's facts `GWc`
for it), outside the doom precondition; escapes unchanged. -/
noncomputable def spec6G (vk : Digest) (x : List UInt8) :
    Spec (prog6 Φ sh vk x) (fun h ↦ h = [])
      (fun b h ↦ b = true → ExtAll I SGood TGood sh x h ∧ RG I GWc sh h) εI 0 0 :=
  ((H.commit sh).some.retInv (fun c0 ↦ c0.Multiaffine sh.M) (H.maCommit sh).ret).bind' fun c0 ↦
    if h0 : c0.Multiaffine sh.M then
      (restSpecG H HG sh x c0 h0).mono (fun _ hp ↦ hp.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hp ↦ h0 hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end ChainG


/-! ## The certificate -/

theorem εI6_eq : ((εI6 : ℝ≥0) : ℝ≥0∞) = εI := by
  simp [εI6, εI, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_inv, ENNReal.inv_pow]

theorem zero_le_εI6 : (0 : ℝ≥0∞) ≤ (εI6 : ℝ≥0) := zero_le

/-- **`kcert6`'s hypothesis `SI`** for `schemeOf prog6`. -/
noncomputable def SI6 {Φ : Phases} {I : Shape → OpeningIface} {SGood TGood : Hdr → Stack → Prop}
    (H : PhaseSpecs Φ I SGood TGood) (sh : Shape) (vk : Digest) (x : List UInt8) :
    Spec ((schemeOf (prog6 Φ) sh vk).P x) (fun h ↦ h = [])
      (fun b h ↦ b = true → ExtAll I SGood TGood sh x h) ((εI6 : ℝ≥0) : ℝ≥0∞) 0 0 :=
  (spec6 H sh vk x).mono (fun _ h ↦ h) (fun _ _ h ↦ h) εI6_eq.ge le_rfl le_rfl

/-- **T5 for the composed scheme**: `kcert6` on `schemeOf prog6` at a shape `sh` whose phases follow its
schedule (PORT17 W1: any shape; before, `P18`). -/
noncomputable def kcertAsm {Φ : Phases} {sh : Shape} {I : Shape → OpeningIface}
    {SGood TGood : Hdr → Stack → Prop} {R : Digest → Wit → Prop}
    (H : PhaseSpecs Φ I SGood TGood) (hF : PhasesFollow Φ sh) (vk : Digest)
    (X : Ext6 (schemeOf (prog6 Φ) sh vk) R (ExtAll I SGood TGood sh)) :
    KCert (schemeOf (prog6 Φ) sh vk) R :=
  kcert6 (prog6 Φ) sh vk (SI6 H sh vk) zero_le_εI6 (prog6_noGrind Φ hF vk) X

/-- **`Open6.sound` for `prog6`**: the phase statements, the schedule, the extractor's obligations
and `ExtEq6` give the certificate (F1's `sound6`). -/
theorem sound_asm {VS : Shape → SProg} {EX : Digest → RecursionFast.Proof → Log → Option Wit}
    {Φ : Phases} {sh : Shape}
    {I : Shape → OpeningIface} {SGood TGood : Hdr → Stack → Prop}
    (H : PhaseSpecs Φ I SGood TGood) (hF : PhasesFollow Φ sh)
    (X : ∀ vk, Ext6 (schemeOf (prog6 Φ) sh vk) (Rel (accV (VS sh) vk))
      (ExtAll I SGood TGood sh))
    (hE : ∀ vk, ExtEq6 EX (kcertAsm H hF vk (X vk))) :
    ∀ vk, ∃ K : KCert (schemeOf (prog6 Φ) sh vk) (Rel (accV (VS sh) vk)),
      Scheme.εFS K ≤ (2 : ℝ≥0)⁻¹ ^ 128 ∧ ExtEq6 EX K :=
  sound6 (Ext := fun _ ↦ ExtAll I SGood TGood sh) (fun vk ↦ SI6 H sh vk) zero_le_εI6
    (fun vk ↦ prog6_noGrind Φ hF vk) X hE

/-- **`kcert6`'s hypothesis `SI` with the extractor's conjuncts**: `Ext x h = ExtAll … ∧ RG I GWc sh h`. -/
noncomputable def SI6G {Φ : Phases} {I : Shape → OpeningIface} {SGood TGood : Hdr → Stack → Prop}
    (H : PhaseSpecs Φ I SGood TGood) {GWc : Shape → StackClaim6 → List Ev → Prop}
    (HG : Stmt.openGoodC GWc Φ.whir) (sh : Shape) (vk : Digest) (x : List UInt8) :
    Spec ((schemeOf (prog6 Φ) sh vk).P x) (fun h ↦ h = [])
      (fun b h ↦ b = true → ExtAll I SGood TGood sh x h ∧ RG I GWc sh h) ((εI6 : ℝ≥0) : ℝ≥0∞) 0 0 :=
  (spec6G H HG sh vk x).mono (fun _ h ↦ h) (fun _ _ h ↦ h) εI6_eq.ge le_rfl le_rfl

/-- **T5 with the extractor's conjuncts**: `kcert6` on `schemeOf prog6` at a shape `sh`, the extractor's
`Ext` being `ExtAll ∧ RG I GWc sh` (so `SFront6.goodL` may take `G x h := RG I GWc sh h`, which names the
opening's claim, its facts `GWc sh cl h` and its tie to the candidates). -/
noncomputable def kcertAsmG {Φ : Phases} {sh : Shape} {I : Shape → OpeningIface}
    {SGood TGood : Hdr → Stack → Prop} {R : Digest → Wit → Prop}
    {GWc : Shape → StackClaim6 → List Ev → Prop}
    (H : PhaseSpecs Φ I SGood TGood) (HG : Stmt.openGoodC GWc Φ.whir) (hF : PhasesFollow Φ sh)
    (vk : Digest)
    (X : Ext6 (schemeOf (prog6 Φ) sh vk) R (fun x h ↦ ExtAll I SGood TGood sh x h ∧ RG I GWc sh h)) :
    KCert (schemeOf (prog6 Φ) sh vk) R :=
  kcert6 (prog6 Φ) sh vk (SI6G H HG sh vk) zero_le_εI6 (prog6_noGrind Φ hF vk) X

/-- **`Open6.sound` for `prog6` with the extractor's conjuncts** (`sound_asm` with
`Ext = ExtAll ∧ RG`). -/
theorem sound_asmG {VS : Shape → SProg} {EX : Digest → RecursionFast.Proof → Log → Option Wit}
    {Φ : Phases} {sh : Shape}
    {I : Shape → OpeningIface} {SGood TGood : Hdr → Stack → Prop}
    {GWc : Shape → StackClaim6 → List Ev → Prop}
    (H : PhaseSpecs Φ I SGood TGood) (HG : Stmt.openGoodC GWc Φ.whir) (hF : PhasesFollow Φ sh)
    (X : ∀ vk, Ext6 (schemeOf (prog6 Φ) sh vk) (Rel (accV (VS sh) vk))
      (fun x h ↦ ExtAll I SGood TGood sh x h ∧ RG I GWc sh h))
    (hE : ∀ vk, ExtEq6 EX (kcertAsmG H HG hF vk (X vk))) :
    ∀ vk, ∃ K : KCert (schemeOf (prog6 Φ) sh vk) (Rel (accV (VS sh) vk)),
      Scheme.εFS K ≤ (2 : ℝ≥0)⁻¹ ^ 128 ∧ ExtEq6 EX K :=
  sound6 (Ext := fun _ x h ↦ ExtAll I SGood TGood sh x h ∧ RG I GWc sh h)
    (fun vk ↦ SI6G H HG sh vk) zero_le_εI6 (fun vk ↦ prog6_noGrind Φ hF vk) X hE

/-! ## The executable front refines `schemeOf prog6` -/

/-- **V1's decision for `prog6`**: replay `prog6` on the transcript read off `π`. -/
def F6 (Φ : Phases) (sh : Shape) (vk : Digest) (π : ByteArray) (acc : List V.NV) : Bool :=
  V.replay (prog6 Φ sh vk ((Lvm.Replay.bl π).take (V.hdrLen (toV sh))))
    (acc.map (V.NV.val π)).reverse

/-- **`V_S` for `prog6`**: V1's front with the decision `F6`. -/
def VSasm (Φ : Phases) (sh : Shape) : SProg := fun vk c π ↦ V.VS6 (toV sh) (F6 Φ sh vk) vk c π

/-- **T7 `refines6` for `prog6`** (V1's `VS6_refines`, `replay_refines`). -/
theorem refines6_asm (Φ : Phases) : Stmt.refines6 (VSasm Φ) (prog6 Φ) := by
  intro sh vk L c π _ h
  rw [VSasm, V.VS6_refines (toV sh) vk (fun x acc ↦ V.replay (prog6 Φ sh vk x) acc.reverse)
    (F6 Φ sh vk) (fun _ _ ↦ rfl)] at h
  exact V.replay_refines (toV sh) vk (prog6 Φ sh vk) L c π h

end Lvm6
