import LvmWhirWeights
import LvmFrontMech
import PackedBundle0102
import PackedBundle0059
import LvmKeccakRmfeLit
import PackedBundle0048Part1
section
section ScopeLvmKeccakRounds
namespace LeanVM.Protocol.KeccakGkr
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front Polynomial
open scoped ENNReal
section
noncomputable def errE (d : ℕ) : ℝ≥0∞ := d * (Fintype.card E : ℝ≥0∞)⁻¹
variable {β : Type} {C : List Ev → Set β} {εmax T : ℝ≥0∞}
variable [Finite β] {L₀ : ℕ}
end
end LeanVM.Protocol.KeccakGkr
end ScopeLvmKeccakRounds
section ScopeLvmWhirFolds
section
namespace LeanVM.Protocol.Whir.Sound
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Whir Finset CompPoly
  CMlPolynomialEval
section
end
end LeanVM.Protocol.Whir.Sound
end
section
namespace LeanVM.Protocol.Whir.Sound
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir Finset
section
end
end LeanVM.Protocol.Whir.Sound
end
section
namespace LeanVM.Protocol.Whir.Sound
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier VerifierProgram
section
variable {εmax T : ENNReal}
end
end LeanVM.Protocol.Whir.Sound
end
namespace LeanVM.Protocol.Whir.Sound
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir VerifierProgram Finset
section
section
variable (μ ℓ₀ : ℕ) (w : List E → E) (i : ℕ) (P : LevelCode) (ℓ pre : ℕ)
variable {μ ℓ₀ w i P ℓ pre}
variable (μ ℓ₀ w i P ℓ pre)
end
end
end LeanVM.Protocol.Whir.Sound
end ScopeLvmWhirFolds
end
section
section BroadPackedBundle0118
section ScopeLvmKeccakLayerSum
section
namespace LeanVM.Protocol.KeccakGkr
open LeanVM.Parameters LeanVM.Protocol.Verifier Finset Polynomial
section
theorem rmfeOk_at {a b i : ℕ} (ha : a < 16) (hb : b < 16) (hi : i < 16) :
    parityL (rmfeProject.getD i 0)
      (mulGF2 (bitsFrom (rmfeEmbed.getD a 0) 24) (bitsFrom (rmfeEmbed.getD b 0) 24)) =
        (i == a && a == b) := by
  rw [rmfeEmbed_eq, rmfeProject_eq]
  exact rmfeOk_lit_at ha hb hi
end
end LeanVM.Protocol.KeccakGkr
end
section
namespace LeanVM.Protocol.KeccakGkr
open LeanVM.Parameters LeanVM.Protocol.Verifier Finset Polynomial
section
abbrev States : Type := ℕ → ℕ → ℕ → Bool
def stAt (st : States) (P z i : ℕ) : ℕ → Bool := st (z / 2 ^ P) (i + 16 * (z % 2 ^ P))
end
end LeanVM.Protocol.KeccakGkr
end
namespace LeanVM.Protocol.KeccakGkr
open LeanVM.Parameters LeanVM.Protocol.Verifier Finset Polynomial
section
variable (T : States) (P : ℕ) (s : E) (w : List E)
end
end LeanVM.Protocol.KeccakGkr
end ScopeLvmKeccakLayerSum
section ScopeLvmWhirGroupEscape
section
namespace LeanVM.Protocol.Whir.Sound
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier VerifierProgram Finset
  LeanVM.Protocol.Whir
section
def limbDigits (e : E) : Fin 3 → Fin (2 ^ 64) := fun i ↦ (e.limb i).toBitVec.toFin
theorem limbDigits_injective : Function.Injective limbDigits := by
  intro e e' h
  refine E.ext fun i ↦ ?_
  have := congrFun h i
  simp only [limbDigits] at this
  exact BF64.toBitVec_injective (BitVec.toFin_inj.mp this)
theorem eToNat_eq (e : E) : eToNat e = (finFunctionFinEquiv (limbDigits e) : ℕ) := by
  rw [finFunctionFinEquiv_apply, Fin.sum_univ_three]
  simp only [eToNat, kToNat, limbDigits, BitVec.val_toFin, Fin.val_zero, Fin.val_one, Fin.val_two]
  ring
noncomputable def eNatEquiv : E ≃ Fin ((2 ^ 64) ^ 3) :=
  Equiv.ofBijective (fun e ↦ finFunctionFinEquiv (limbDigits e))
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨finFunctionFinEquiv.injective.comp limbDigits_injective, by
        rw [card_E, Fintype.card_fin]; norm_num⟩)
theorem eNatEquiv_val (e : E) : (eNatEquiv e : ℕ) = eToNat e := by
  rw [eToNat_eq]; rfl
end
end LeanVM.Protocol.Whir.Sound
end
section
namespace LeanVM.Protocol.Whir.Sound
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier VerifierProgram Finset
section
variable {α β : Type}
inductive NoMoves : VerifierProgram α → Prop where
  | ret (a : α) : NoMoves (VerifierProgram.ret a)
  | fail : NoMoves VerifierProgram.fail
  | sample {k : E → VerifierProgram α} : (∀ c, NoMoves (k c)) → NoMoves (VerifierProgram.sample k)
  | query {i : ℕ} {ps : List ℕ} {k : List (List K) → VerifierProgram α} :
      (∀ rows, NoMoves (k rows)) → NoMoves (VerifierProgram.query i ps k)
theorem NoMoves.after {p q : VerifierProgram α} (hp : NoMoves p) :
    ∀ {l : List Ev}, p.after l = some q → NoMoves q := by
  intro l
  induction l generalizing p with
  | nil => intro h; simp [VerifierProgram.after] at h; exact h ▸ hp
  | cons e l ih =>
    intro h
    cases hp with
    | ret a => cases e <;> simp [VerifierProgram.after] at h
    | fail => cases e <;> simp [VerifierProgram.after] at h
    | sample hk =>
      cases e <;> simp [VerifierProgram.after] at h
      exact ih (hk _) h
    | query hk =>
      cases e <;> simp [VerifierProgram.after] at h
      exact ih (hk _) h
theorem NoMoves.not_isMove {q : VerifierProgram α} (hq : NoMoves q) : ¬ q.IsMove := by
  cases hq <;> simp [VerifierProgram.IsMove]
theorem NoMoves.noMove {p : VerifierProgram α} (hp : NoMoves p) :
    ∀ {h₀ l : List Ev} {q : VerifierProgram α}, p.Reach h₀ l → p.after l = some q → ¬ q.IsMove :=
  fun _ ha ↦ (hp.after ha).not_isMove
theorem NoMoves.bind {p : VerifierProgram α} {f : α → VerifierProgram β} (hp : NoMoves p) (hf : ∀ a,
    NoMoves (f a)) :
    NoMoves (p.bind f) := by
  induction hp with
  | ret a => exact hf a
  | fail => exact NoMoves.fail
  | sample _ ih => exact NoMoves.sample ih
  | query _ ih => exact NoMoves.query ih
theorem noMoves_sampleE : NoMoves sampleChallenge := NoMoves.sample fun c ↦ NoMoves.ret c
theorem noMoves_sampleN : ∀ n, NoMoves (sampleChallenges n)
  | 0 => NoMoves.ret []
  | n + 1 => noMoves_sampleE.bind fun _ ↦ (noMoves_sampleN n).bind fun _ ↦ NoMoves.ret _
end
end LeanVM.Protocol.Whir.Sound
end
section
namespace LeanVM.Protocol.Whir.Sound
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir Finset
section
end
end LeanVM.Protocol.Whir.Sound
end
section
namespace LeanVM.Protocol.Whir.Sound
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir Finset
section
end
end LeanVM.Protocol.Whir.Sound
end
namespace LeanVM.Protocol.Whir.Sound
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir VerifierProgram Finset
section
end
end LeanVM.Protocol.Whir.Sound
end ScopeLvmWhirGroupEscape
end BroadPackedBundle0118
section BroadPackedBundle0124Part1
section ScopeLvmKeccakCandidate
section
namespace LeanVM.Protocol.KeccakGkr
open LeanVM.Parameters LeanVM.Protocol.Verifier Finset
section
theorem toBitVec_add (a b : K) : (a + b).toBitVec = a.toBitVec ^^^ b.toBitVec := rfl
theorem toBitVec_sum_getLsbD (bv : BitVec 64) :
    ∀ n, n ≤ 64 → ∀ i < 64,
      (∑ z ∈ range n, (if bv.getLsbD z then K.ofBits (2 ^ z) else 0)).toBitVec.getLsbD i =
        (decide (i < n) && bv.getLsbD i)
  | 0, _, i, _ => by simp
  | n + 1, hn, i, hi => by
    rw [Finset.sum_range_succ, toBitVec_add, BitVec.getLsbD_xor,
      toBitVec_sum_getLsbD bv n (by (clear * - n hn i; omega)) i hi]
    have hpow : (K.ofBits (2 ^ n)).toBitVec.getLsbD i = decide (n = i) := by
      rw [K.ofBits, BF64.toBitVec_ofBitVec, BitVec.getLsbD_ofNat, Nat.testBit_two_pow]
      simp [hi]
    by_cases hb : bv.getLsbD n
    · rw [ite_eq_left hb, hpow]
      by_cases hin : n = i
      · subst hin; simp [hb]
      · have : (i < n + 1) = (i < n) := by apply propext; (clear * - i n hin; omega)
        simp [hin, this]
    · rw [ite_eq_right hb]
      by_cases hin : n = i
      · subst hin; simp [hb]
      · have : (i < n + 1) = (i < n) := by apply propext; (clear * - i n hin; omega)
        simp [this]
theorem word_eq_sum (bv : BitVec 64) :
    BF64.ofBitVec bv = ∑ z ∈ range 64, (if bv.getLsbD z then K.ofBits (2 ^ z) else 0) := by
  refine BF64.ext (BitVec.eq_of_getLsbD_eq fun i hi ↦ ?_)
  rw [toBitVec_sum_getLsbD bv 64 le_rfl i hi]
  simp [hi]
theorem ofLane_lane (a : K) : K.ofLane (K.lane a) = a := rfl
end
end LeanVM.Protocol.KeccakGkr
end
section
namespace LeanVM.Protocol.KeccakGkr
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front Finset Polynomial
open scoped ENNReal
section
variable {β : Type} [Finite β] {C : List Ev → Set β} {L₀ : ℕ} {εmax T : ℝ≥0∞}
end
end LeanVM.Protocol.KeccakGkr
end
namespace LeanVM.Protocol.KeccakGkr
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open Finset
open scoped ENNReal
section
variable (h : ℕ)
def inState (col : ℕ → K) (m x : ℕ) : KeccakState :=
  Vector.ofFn fun l : Fin 25 ↦ K.lane (col (x + 2 ^ h * (25 * m + l)))
def laneWord (a : KeccakState) (l : ℕ) : K := K.ofLane (Keccak.lane a l)
def RegionValid (col : ℕ → K) : Prop :=
  ∀ x < 2 ^ h, inState h col 1 x = roundsFrom 0 12 (inState h col 0 x)
theorem lane_inState (col : ℕ → K) (m x : ℕ) {l : ℕ} (hl : l < 25) :
    Keccak.lane (inState h col m x) l = K.lane (col (x + 2 ^ h * (25 * m + l))) := by
  rw [lane_eq _ hl, inState, Vector.getElem_ofFn]
open LeanVM.Protocol.Compile
structure Shape where
  depth : ℕ
  segments : ℕ
namespace Shape
def tape : Shape := ⟨24, 1⟩
def Ok (sh : Shape) : Prop := (sh.segments = 1 ∨ sh.segments = 2) ∧ sh.depth * sh.segments = 24
def seg (sh : Shape) (m : ℕ) : ℕ := if sh.segments = 1 then 0 else m
def step (sh : Shape) (P m x : ℕ) : ℕ := if sh.segments = 1 then x + 2 ^ (P + 4) * m else x
def logSteps (sh : Shape) (P : ℕ) : ℕ := if sh.segments = 1 then P + 5 else P + 4
theorem tape_ok : tape.Ok := ⟨Or.inl rfl, rfl⟩
theorem tape_logSteps (P : ℕ) : tape.logSteps P = P + 5 := rfl
theorem seg_lt {sh : Shape} (hsh : sh.Ok) {m : ℕ} (hm : m < 2) : sh.seg m < sh.segments := by
  unfold seg; rcases hsh.1 with h | h <;> simp [h] <;> (clear * - hm; omega)
end Shape
def layerRCS (sh : Shape) (step m : ℕ) : UInt64 :=
  keccakRC.getD (sh.depth * (sh.seg m + 1) - step - 1) 0
def afterRoundS (sh : Shape) (T : States) (step : ℕ) : States :=
  fun m x j ↦ roundB (layerRCS sh step m) (T m x) j
variable {β : Type} [Finite β] {C : List Ev → Set β} {L₀ : ℕ} {εmax T : ℝ≥0∞}
def segStateS (sh : Shape) (I : ℕ → ℕ → KeccakState) (m e x : ℕ) : KeccakState :=
  roundsFrom (sh.depth * m) e (I m x)
def statesOfS (sh : Shape) (P : ℕ) (I : ℕ → ℕ → KeccakState) (d : ℕ) : States :=
  fun m x j ↦ sbit (segStateS sh I (sh.seg m) (sh.depth - d) (sh.step P m x)) j
theorem statesOfS_round {sh : Shape} (hsh : sh.Ok) (P : ℕ) (I : ℕ → ℕ → KeccakState) {d : ℕ}
    (hd : d < sh.depth) (m x j : ℕ) (hm : m < 2) (hj : j < 1600) :
    statesOfS sh P I d m x j = afterRoundS sh (statesOfS sh P I (d + 1)) d m x j := by
  have hs := Shape.seg_lt hsh hm
  have hD := hsh.2
  generalize hsm : sh.seg m = sm at hs
  have hle : sh.depth * (sm + 1) ≤ sh.depth * sh.segments := Nat.mul_le_mul_left _ hs
  rw [mul_add, mul_one] at hle
  generalize hA : sh.depth * sm = A at hle
  have e : sh.depth - d = (sh.depth - (d + 1)) + 1 := by (clear * - hd; omega)
  have hlt : A + (sh.depth - (d + 1)) < 24 := by (clear * - hd hD hle; omega)
  have e2 : sh.depth * (sm + 1) - d - 1 = A + (sh.depth - (d + 1)) := by
    rw [mul_add, mul_one, hA]; (clear * - hd hA; omega)
  rw [statesOfS, segStateS, hsm, hA, e, roundsFrom_succ hlt, sbit_round _ _ hj, afterRoundS,
    layerRCS, hsm, e2]
  show _ = roundB _ (fun j ↦ sbit (roundsFrom (sh.depth * sh.seg m) (sh.depth - (d + 1))
    (I (sh.seg m) (sh.step P m x))) j) j
  rw [hsm, hA]
end
end LeanVM.Protocol.KeccakGkr
end ScopeLvmKeccakCandidate
section ScopeLvmWhirLevelMidSpec
section
namespace LeanVM.Protocol.Whir.Sound
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier VerifierProgram Finset
section
end
end LeanVM.Protocol.Whir.Sound
end
section
namespace LeanVM.Protocol.Whir.Sound
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir VerifierProgram Finset
section
section Program
variable (μ ℓ₀ per c₀ n₀ g : ℕ) (dir : Bool) (w : List E → E) (i : ℕ) (level next : Whir.Level)
  (rest : List Whir.Level)
end Program
section Doom
variable (μ ℓ₀ : ℕ) (w : List E → E) (i : ℕ) (P P' : LevelCode) (ℓ ℓ' pre : ℕ)
end Doom
section Lemmas
variable {μ ℓ₀ : ℕ} {w : List E → E} {i : ℕ} {P P' : LevelCode} {ℓ ℓ' pre : ℕ}
end Lemmas
end
end LeanVM.Protocol.Whir.Sound
end
namespace LeanVM.Protocol.Whir.Sound
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir VerifierProgram Finset
section
variable {μ ℓ₀ per c₀ n₀ g : ℕ} {dir : Bool} {w : List E → E} {i : ℕ} {P P' : LevelCode}
  {level next : Whir.Level} {rest : List Whir.Level} {pre : ℕ} {εmax : ENNReal}
end
end LeanVM.Protocol.Whir.Sound
end ScopeLvmWhirLevelMidSpec
end BroadPackedBundle0124Part1
end
