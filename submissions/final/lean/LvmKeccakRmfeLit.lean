import LvmKeccakSpec
import CompPoly.Fields.Binary.BF64.Basic
import CompPoly.Fields.Binary.BF64.Reduce
import CompPoly.Fields.Binary.BF64.Impl
import CompPoly.Fields.Binary.BF64.Ext3
import CompPoly.Fields.Extension
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.LinearCombination
section BroadPackedBundle0039
section ScopeLvmFields
section
namespace LeanVM.Parameters
open CompPoly.Extension
abbrev K : Type := BF64
def K.ofBits (n : ℕ) : K := BF64.ofBitVec (BitVec.ofNat 64 n)
instance instDecidableEqK : DecidableEq K := fun a b ↦
  decidable_of_iff (a.toBitVec = b.toBitVec) BF64.toBitVec_injective.eq_iff
abbrev E : Type := BF64.Ext3
abbrev ofK (a : K) : E := Ext.ofBase a
abbrev E.limb (x : E) (i : Fin 3) : K := Ext.coeff x i
def E.ofLimbs (c0 c1 c2 : K) : E := Ext.ofVector #v[c0, c1, c2]
def g : K := K.ofBits 0x2
def K.ofLane (w : UInt64) : K := BF64.ofBitVec w.toBitVec
def K.lane (a : K) : UInt64 := ⟨a.toBitVec⟩
end LeanVM.Parameters
namespace LeanVM.Protocol.KeccakHash
open LeanVM.Parameters LeanVM.Semantics
end LeanVM.Protocol.KeccakHash
namespace LeanVM.Protocol.Compile
open LeanVM.Parameters LeanVM.Semantics
section Duplex
variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)
end Duplex
end LeanVM.Protocol.Compile
namespace LeanVM.Protocol.Verifier
open LeanVM.Parameters
def eOfNat (n : ℕ) : E := ofK (K.ofBits n)
def gen : E := eOfNat 2
end LeanVM.Protocol.Verifier
end
end ScopeLvmFields
section ScopeLvmDsl
section
namespace LeanVM.Protocol.Compile
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash
inductive VerifierProgram (α : Type) : Type where
  | ret (a : α)
  | fail
  | read (k : E → VerifierProgram α)
  | sample (k : E → VerifierProgram α)
  | grind (bits : ℕ) (k : VerifierProgram α)
  | commit (height width : ℕ) (k : VerifierProgram α)
  | query (i : ℕ) (positions : List ℕ) (k : List (List K) → VerifierProgram α)
namespace VerifierProgram
variable {α β γ : Type}
def bind : VerifierProgram α → (α → VerifierProgram β) → VerifierProgram β
  | ret a, f => f a
  | fail, _ => fail
  | read k, f => read fun x ↦ (k x).bind f
  | sample k, f => sample fun x ↦ (k x).bind f
  | grind b k, f => grind b (k.bind f)
  | commit h w k, f => commit h w (k.bind f)
  | query i ps k, f => query i ps fun r ↦ (k r).bind f
instance : Monad VerifierProgram where
  pure := ret
  bind := bind
def readScalar : VerifierProgram E := read ret
def readScalars : ℕ → VerifierProgram (List E)
  | 0 => ret []
  | n + 1 => do
    let x ← readScalar
    let xs ← readScalars n
    return x :: xs
def sampleChallenge : VerifierProgram E := sample ret
def sampleChallenges : ℕ → VerifierProgram (List E)
  | 0 => ret []
  | n + 1 => do
    let x ← sampleChallenge
    let xs ← sampleChallenges n
    return x :: xs
def readCommitment (height width : ℕ) : VerifierProgram Unit := commit height width (ret ())
def queryOpenings (i : ℕ) (positions : List ℕ) : VerifierProgram (List (List K)) := query i
    positions ret
def require (c : Prop) [Decidable c] : VerifierProgram Unit := if c then ret () else fail
end VerifierProgram
abbrev Bytes : Type := List UInt8
structure Opening where
  leafIndex : ℕ
  leaf : List K
  path : List Digest
structure Proof where
  stream : List E
  openings : List (List Opening)
end LeanVM.Protocol.Compile
namespace LeanVM.Protocol.Compile
open LeanVM.Parameters
abbrev Word : Type := ℕ → List K
end LeanVM.Protocol.Compile
namespace LeanVM.Prover
open LeanVM.Parameters LeanVM.Protocol.Compile
inductive Script (α : Type) : Type where
  | ret (a : α)
  | send (x : E) (k : Script α)
  | sample (k : E → Script α)
  | grind (k : Script α)
  | commit (word : Word) (k : Script α)
  | query (k : List (List K) → Script α)
namespace Script
variable {α β : Type}
end Script
end LeanVM.Prover
end
end ScopeLvmDsl
section ScopeLvmFieldFacts
namespace LeanVM.Parameters
section
open CompPoly.Extension
noncomputable instance instFintypeK : Fintype K := Fintype.ofFinite K
theorem E.ext {x z : E} (h : ∀ i, x.limb i = z.limb i) : x = z := Ext.ext h
@[simp] theorem limb_ofLimbs (c0 c1 c2 : K) (i : Fin 3) :
    (E.ofLimbs c0 c1 c2).limb i = ![c0, c1, c2] i := by
  fin_cases i <;> rfl
@[simp] theorem limb_ofK (a : K) (i : Fin 3) :
    (ofK a).limb i = if (i : ℕ) = 0 then a else 0 :=
  Ext.coeff_ofBase (P := BF64.ext3Params) a i
theorem ofK_injective : Function.Injective ofK := by
  intro a b h
  simpa using congrArg (fun z : E ↦ z.limb 0) h
end
end LeanVM.Parameters
end ScopeLvmFieldFacts
end BroadPackedBundle0039
section BroadLvmVCore
section
section
namespace LeanVM.Parameters.Whir
structure Level where
  fold : ℕ
  logInvRate : ℕ
  queries : ℕ
  deriving DecidableEq
end LeanVM.Parameters.Whir
end
end
section
namespace LeanVM.Protocol.Verifier
open LeanVM.Parameters
open LeanVM.Semantics
def kToNat (a : K) : ℕ := a.toBitVec.toNat
def eToNat (e : E) : ℕ :=
  kToNat (e.limb 0) + 2 ^ 64 * kToNat (e.limb 1) + 2 ^ 128 * kToNat (e.limb 2)
def gpow (index : ℕ) : E := gen ^ index
def sumE (values : List E) : E := values.foldl (· + ·) 0
def prodE (values : List E) : E := values.foldl (· * ·) 1
def powersFrom (acc base : E) : ℕ → List E
  | 0 => []
  | count + 1 => acc :: powersFrom (acc * base) base count
def powers (base : E) (count : ℕ) : List E := powersFrom 1 base count
def eqKernel (point : List E) : List E :=
  point.foldl (fun out r ↦ out.map (· * (1 + r)) ++ out.map (· * r)) [1]
def foldPairs (r : E) : List E → List E
  | a :: b :: rest => (a * (1 + r) + b * r) :: foldPairs r rest
  | _ => []
def multilinearEval (mle point : List E) : E :=
  (point.foldl (fun cur r ↦ foldPairs r cur) mle).headD 0
def bitLength (n : ℕ) : ℕ := if n = 0 then 0 else Nat.log2 n + 1
def eqEval (left right : List E) : E :=
  (List.zipWith (fun x z ↦ 1 + x + z) left right).foldl (· * ·) 1
def dot (left right : List E) : E :=
  (List.zipWith (· * ·) left right).foldl (· + ·) 0
def polyEval (coefficients : List E) (point : E) : E :=
  coefficients.foldr (fun c acc ↦ acc * point + c) 0
def selectorPoint (selector length : ℕ) : List E :=
  (List.range length).map fun bit ↦ eOfNat ((selector >>> bit) % 2)
def globalColumnCount : ℕ := 6
def keccakBits : ℕ := 1600
def keccakLocalBits : ℕ := 11
structure Placement where
  variableCount : ℕ
  index : ℕ
  deriving Inhabited, DecidableEq
def Placement.eqAbove (p : Placement) (point : List E) : E :=
  eqEval (selectorPoint (p.index >>> p.variableCount) (point.length - p.variableCount))
    (point.drop p.variableCount)
structure Form where
  terms : List (List ℕ × E) := []
  deriving Inhabited
def Form.evaluate (f : Form) (column : ℕ → E) : E :=
  sumE (f.terms.map fun t ↦ t.1.foldl (fun acc i ↦ acc * column i) t.2)
def Form.const (value : E) : Form := ⟨[([], value)]⟩
def Form.col (index : ℕ) (exponent : ℕ := 0) : Form := ⟨[([index], gpow exponent)]⟩
structure Flushes where
  push : List (List Form) := []
  pull : List (List Form) := []
  deriving Inhabited
namespace Flushes
end Flushes
structure Table where
  opcode : ℕ
  columns : List String
  flushes : Flushes
  constraints : List E → List E := fun _ ↦ []
  padding : List E := List.replicate columns.length 0
  deriving Inhabited
def Table.width (t : Table) : ℕ := t.columns.length
def Table.nConstraints (t : Table) : ℕ := (t.constraints (List.replicate t.width 0)).length
structure BusBlock where
  logRows : ℕ
  rows : ℕ
  coordinates : List Form
  owner : ℕ
  deriving Inhabited
structure ColumnClaim where
  column : ℕ
  point : List E
  value : E
  deriving Inhabited
structure Layout where
  logMemory : ℕ
  logBytecode : ℕ
  bytecode : List K
  push : List BusBlock
  pull : List BusBlock
  count : List BusBlock
  placements : List (Option Placement)
  stackLog : ℕ
  tableLogHeights : List ℕ
open LeanVM.Protocol.Compile
def sumcheckRoundPoly (count : ℕ) (claim : E) : Option E → VerifierProgram (List E)
  | none => do
    let constant ← VerifierProgram.readScalar
    let tail ← VerifierProgram.readScalars (count - 2)
    return constant :: (claim + sumE tail) :: tail
  | some eqFactor => do
    let tail ← VerifierProgram.readScalars (count - 1)
    return (claim + eqFactor * sumE tail) :: tail
def sumcheck (claim : E) (count : ℕ) : List (Option E) → VerifierProgram (List E × E)
  | [] => return ([], claim)
  | equality :: equalities => do
    let message ← sumcheckRoundPoly count claim equality
    let challenge ← VerifierProgram.sampleChallenge
    let (point, final) ← sumcheck (polyEval message challenge) count equalities
    return (challenge :: point, final)
structure GkrState where
  values : List E
  point : List E
def gkrStep (step : ℕ) (state : GkrState) : VerifierProgram GkrState := do
  let combiner ← VerifierProgram.sampleChallenge
  let claim := polyEval state.values combiner
  let (x, claim) ← sumcheck claim (2 ^ step + 1) (state.point.map some)
  let child0 ← VerifierProgram.readScalars (2 ^ step)
  let child1 ← VerifierProgram.readScalars (2 ^ step)
  let child2 ← VerifierProgram.readScalars (2 ^ step)
  let children := [child0, child1, child2]
  let products := children.map prodE
  VerifierProgram.require (claim = polyEval products combiner)
  let y ← VerifierProgram.sampleChallenges step
  let values := children.map (multilinearEval · y)
  return ⟨values, y ++ x⟩
def gkrLayers : ℕ → GkrState → VerifierProgram GkrState
  | 0, s => return s
  | 1, s => do
    let s ← gkrStep 1 s
    gkrLayers 0 s
  | n + 2, s =>
    if n % 2 = 1 then do
      let s ← gkrStep 1 s
      gkrLayers (n + 1) s
    else do
      let s ← gkrStep 2 s
      gkrLayers n s
def verifyGkrGrandProducts (depth : ℕ) : VerifierProgram (E × List E × List E) := do
  let shared ← VerifierProgram.readScalar
  let count ← VerifierProgram.readScalar
  let s ← gkrLayers depth ⟨[shared, shared, count], []⟩
  return (count, s.point, s.values)
structure BusResult where
  claims : List ColumnClaim
  point : List E
  forms : List (List Form)
  totals : List E
  deriving Inhabited
def tableWeights (heights : List ℕ) (equalityPoint point : List E) : List E :=
  point.zipIdx.foldl (fun weights (challenge, coord) ↦
    let equality := 1 + equalityPoint.getD coord 0 + challenge
    List.zipWith (fun weight height ↦ weight * if coord < height then equality else challenge)
      weights heights) (heights.map fun _ ↦ 1)
structure GluedClaim where
  scalar : E
  foldStart : ℕ
  weightAt : List E → E
def embedBits : ℕ := 24
def productBits : ℕ := 2 * embedBits - 1
def rmfeFactors : List (ℕ × ℕ) :=
  [(0b10, 1), (0b11, 1), (0b1011, 2), (0b1101, 2), (0b100101, 3), (0b101001, 3), (0b101111, 3)]
def carrylessAux : (fuel a b out : ℕ) → ℕ
  | 0, _, _, out => out
  | fuel + 1, a, b, out =>
    if b = 0 then out
    else carrylessAux fuel (a <<< 1) (b >>> 1) (if b % 2 = 1 then out ^^^ a else out)
def carryless (a b : ℕ) : ℕ := carrylessAux b a b 0
def carrylessDivmodAux : (fuel f quotient a : ℕ) → ℕ × ℕ
  | 0, _, quotient, a => (quotient, a)
  | fuel + 1, f, quotient, a =>
    if a ≠ 0 ∧ bitLength f ≤ bitLength a then
      let shift := bitLength a - bitLength f
      carrylessDivmodAux fuel f (quotient ||| (1 <<< shift)) (a ^^^ (f <<< shift))
    else (quotient, a)
def carrylessDivmod (a f : ℕ) : ℕ × ℕ := carrylessDivmodAux (bitLength a + 1) f 0 a
def bitParity (n : ℕ) : ℕ := ((List.range (bitLength n)).countP fun i ↦ n.testBit i) % 2
def rmfeModulus : ℕ :=
  match rmfeFactors.map Prod.fst with
  | [] => 0
  | f :: fs => fs.foldl carryless f
def rmfeFactor (modulus f bits : ℕ) : List ℕ × List ℕ :=
  let cofactor := (carrylessDivmod modulus f).1
  let degree := bitLength f - 1
  let inverse := (((List.range (2 ^ degree)).drop 1).find? fun g ↦
    (carrylessDivmod (carryless (carrylessDivmod cofactor f).2 g) f).2 = 1).getD 0
  let lift := (carrylessDivmod (carryless cofactor inverse) modulus).2
  let residues : List ℕ := if bits = 1 then [1] else if bits = 2 then [0b11, 0b10]
    else [0b011, 0b010, 0b110]
  let embed := residues.map fun r ↦ (carrylessDivmod (carryless lift r) modulus).2
  let masks := (List.range productBits).foldl (fun masks c ↦
    let g := (carrylessDivmod (1 <<< c) f).2
    let atZero := g % 2
    let atOne := bitParity g
    let values : List ℕ := if bits = 1 then [if f = 0b10 then atZero else atOne]
      else if bits = 2 then [atZero, atOne] else [atZero, atOne, g >>> 4]
    List.zipWith (fun mask value ↦ mask ||| (value <<< c)) masks values)
    (List.replicate bits 0)
  (embed, masks)
def rmfe : List ℕ × List ℕ :=
  let (embed, project) := rmfeFactors.foldl (fun (acc : List ℕ × List ℕ) (f, bits) ↦
    let (e, p) := rmfeFactor rmfeModulus f bits
    (acc.1 ++ e, acc.2 ++ p)) ([], [])
  (embed ++ [rmfeModulus], project ++ [1 <<< (productBits - 1)])
def rmfeEmbed : List ℕ := rmfe.1
def rmfeProject : List ℕ := rmfe.2
def keccakAlong (j k : ℕ) : ℕ :=
  let lane := j / 64
  let z := j % 64
  64 * ((lane % 5 + k) % 5 + 5 * (lane / 5)) + z
open LeanVM.Semantics LeanVM.Protocol.KeccakHash
end LeanVM.Protocol.Verifier
end
end BroadLvmVCore
section BroadLvmKeccakRmfeLit
namespace LeanVM.Protocol.KeccakGkr
open LeanVM.Parameters LeanVM.Protocol.Verifier
section
def embedLit : List ℕ := [4244747, 8354290, 4935178, 7500812, 5461978, 1907870, 310894, 7885382,
  621788, 1089150, 2036820, 2178300, 5045448, 7821168, 1602438, 8489494]
def projectLit : List ℕ := [1, 140737488355327, 43218598786281, 32136906789799, 111925089164473,
  101951566367639, 112771593653537, 102871349771039, 126754541004432, 60819261648545,
  20682647020959, 30409630824272, 11891857888673, 6939470531743, 76314673122000, 70368744177664]
set_option maxRecDepth 100000 in
theorem rmfeEmbed_eq : rmfeEmbed = embedLit := by decide +kernel
private theorem bl_le_iff (n k : ℕ) : bitLength n ≤ k ↔ n < 2 ^ k := by
  unfold bitLength
  split_ifs with h
  · subst h; simp
  · rw [Nat.add_one_le_iff]; exact Nat.log2_lt h
private theorem lt_bl_iff (n k : ℕ) : k < bitLength n ↔ 2 ^ k ≤ n := by
  rw [← Nat.not_le, bl_le_iff, Nat.not_lt]
private theorem bl_pos {n : ℕ} (h : n ≠ 0) : 0 < bitLength n := by
  rw [lt_bl_iff, pow_zero]; exact Nat.one_le_iff_ne_zero.2 h
private theorem bl_shl1 {a : ℕ} (h : a ≠ 0) : bitLength (a <<< 1) = bitLength a + 1 := by
  have hp := bl_pos h
  apply Nat.le_antisymm
  · rw [bl_le_iff, Nat.shiftLeft_eq, pow_one, pow_succ]
    exact Nat.mul_lt_mul_of_pos_right ((bl_le_iff a _).1 le_rfl) (by norm_num)
  · rw [Nat.add_one_le_iff, lt_bl_iff, Nat.shiftLeft_eq, pow_one]
    have h1 := (lt_bl_iff a (bitLength a - 1)).1 (by omega)
    calc 2 ^ bitLength a = 2 ^ (bitLength a - 1) * 2 := by rw [← pow_succ]; congr 1; omega
      _ ≤ a * 2 := Nat.mul_le_mul_right 2 h1
private theorem bl_shl {a : ℕ} (h : a ≠ 0) : ∀ s, bitLength (a <<< s) = bitLength a + s
  | 0 => by simp
  | s + 1 => by
    have h' : a <<< s ≠ 0 := by
      rw [Nat.shiftLeft_eq]; exact Nat.mul_ne_zero h (Nat.pos_iff_ne_zero.1 (Nat.two_pow_pos s))
    rw [Nat.shiftLeft_add, bl_shl1 h', bl_shl h s]; omega
private theorem xor_lt_of_top {a b m : ℕ} (ha1 : 2 ^ m ≤ a) (ha2 : a < 2 ^ (m + 1)) (hb1 : 2 ^ m ≤ b)
    (hb2 : b < 2 ^ (m + 1)) : a ^^^ b < 2 ^ m := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [Nat.testBit_xor]
  rcases Nat.eq_or_lt_of_le hi with rfl | hi
  · have t : ∀ x, 2 ^ m ≤ x → x < 2 ^ (m + 1) → x.testBit m = true := fun x h1 h2 => by
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq,
        Nat.div_eq_of_lt_le (k := 1) (by rw [one_mul]; exact h1) (by rw [pow_succ] at h2; omega)]
    rw [t a ha1 ha2, t b hb1 hb2]; rfl
  · have hp : 2 ^ (m + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi
    rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]; rfl
private theorem bl_xor_lt {f a : ℕ} (hf : f ≠ 0) (ha : a ≠ 0) (h : bitLength f ≤ bitLength a) :
    bitLength (a ^^^ (f <<< (bitLength a - bitLength f))) < bitLength a := by
  have hb := bl_shl hf (bitLength a - bitLength f)
  rw [show bitLength f + (bitLength a - bitLength f) = bitLength a by omega] at hb
  have hpa := bl_pos ha
  obtain ⟨m, hm⟩ : ∃ m, bitLength a = m + 1 := ⟨bitLength a - 1, by omega⟩
  rw [hm] at hb ⊢
  rw [Nat.lt_add_one_iff, bl_le_iff]
  refine xor_lt_of_top ((lt_bl_iff _ _).1 (by omega)) ((bl_le_iff _ _).1 hm.le) ((lt_bl_iff _ _).1 (by omega))
    ((bl_le_iff _ _).1 hb.le)
private theorem shl_xor_shl (a f s : ℕ) : (a <<< 1) ^^^ (f <<< (s + 1)) = (a ^^^ (f <<< s)) <<< 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor, Nat.testBit_shiftLeft]
  rcases i with _ | i
  · simp
  · simp only [ge_iff_le, Nat.le_add_left, decide_true, Bool.true_and, Nat.add_sub_cancel,
      Nat.add_le_add_iff_right, Nat.add_sub_add_right]
private def stepR (f r : ℕ) : ℕ := bif Nat.ble (bitLength f) (bitLength (r <<< 1)) then (r <<< 1) ^^^ f else r <<< 1
private theorem cdm_red {f a : ℕ} (h : bitLength a < bitLength f) :
    ∀ (n q : ℕ), (carrylessDivmodAux n f q a).2 = a
  | 0, _ => rfl
  | n + 1, q => by
    rw [carrylessDivmodAux, if_neg (fun h' => absurd h'.2 (by omega))]
private theorem cdm_shl_red {f a : ℕ} (hf : f ≠ 0) (hr : bitLength a < bitLength f) (fuel q q' : ℕ) :
    (carrylessDivmodAux (fuel + 1) f q' (a <<< 1)).2 = stepR f (carrylessDivmodAux fuel f q a).2 := by
  rw [cdm_red hr fuel q, stepR]
  by_cases hc : bitLength f ≤ bitLength (a <<< 1)
  · have hfp := bl_pos hf
    have ha1 : a <<< 1 ≠ 0 := fun h0 => by rw [h0] at hc; simp [bitLength] at hc; omega
    have ha : a ≠ 0 := fun h0 => by rw [h0] at ha1; exact ha1 rfl
    have hl1 := bl_shl1 ha
    have hsh : bitLength (a <<< 1) - bitLength f = 0 := by omega
    have hx := bl_xor_lt hf ha1 hc
    rw [hsh, Nat.shiftLeft_zero] at hx
    rw [carrylessDivmodAux, if_pos ⟨ha1, hc⟩]
    simp only [hsh, Nat.shiftLeft_zero]
    rw [cdm_red (by omega), Nat.ble_eq_true_of_le hc]
    rfl
  · rw [carrylessDivmodAux, if_neg (fun h => hc h.2)]
    rw [show Nat.ble (bitLength f) (bitLength (a <<< 1)) = false from
      Bool.eq_false_iff.2 fun h => hc (Nat.le_of_ble_eq_true h)]
    rfl
private theorem cdm_shl {f : ℕ} (hf : f ≠ 0) : ∀ (fuel a q q' : ℕ), bitLength a < fuel + bitLength f →
    (carrylessDivmodAux (fuel + 1) f q' (a <<< 1)).2 = stepR f (carrylessDivmodAux fuel f q a).2 := by
  intro fuel
  induction fuel with
  | zero => intro a q q' h; exact cdm_shl_red hf (by omega) 0 q q'
  | succ k ih =>
    intro a q q' h
    by_cases hr : bitLength a < bitLength f
    · exact cdm_shl_red hf hr _ q q'
    · have hle : bitLength f ≤ bitLength a := by omega
      have hfp := bl_pos hf
      have ha : a ≠ 0 := fun h0 => by rw [h0] at hle; simp [bitLength] at hle; omega
      have hl1 := bl_shl1 ha
      have ha1 : a <<< 1 ≠ 0 := fun h0 => by rw [h0] at hl1; simp [bitLength] at hl1
      have e1 : carrylessDivmodAux (k + 1) f q a = carrylessDivmodAux k f (q ||| (1 <<< (bitLength a - bitLength f)))
          (a ^^^ (f <<< (bitLength a - bitLength f))) := by
        rw [carrylessDivmodAux, if_pos ⟨ha, hle⟩]
      have e2 : carrylessDivmodAux (k + 1 + 1) f q' (a <<< 1) = carrylessDivmodAux (k + 1) f
          (q' ||| (1 <<< (bitLength (a <<< 1) - bitLength f)))
          ((a <<< 1) ^^^ (f <<< (bitLength (a <<< 1) - bitLength f))) := by
        rw [carrylessDivmodAux, if_pos ⟨ha1, by omega⟩]
      rw [e1, e2, hl1, show bitLength a + 1 - bitLength f = bitLength a - bitLength f + 1 by omega,
        shl_xor_shl]
      exact ih _ _ _ (by have := bl_xor_lt hf ha hle; omega)
private theorem bl_one_shl (c : ℕ) : bitLength (1 <<< c) = c + 1 := by
  rw [bl_shl one_ne_zero, show bitLength 1 = 1 from rfl, Nat.add_comm]
private theorem cdm_pow_succ {f : ℕ} (hf : f ≠ 0) (c : ℕ) :
    (carrylessDivmod (1 <<< (c + 1)) f).2 = stepR f (carrylessDivmod (1 <<< c) f).2 := by
  rw [carrylessDivmod, carrylessDivmod, bl_one_shl, bl_one_shl, Nat.shiftLeft_add]
  exact cdm_shl hf _ _ _ _ (by rw [bl_one_shl]; omega)
private theorem cdm_pow_zero {f : ℕ} (hf : 2 ≤ bitLength f) : (carrylessDivmod (1 <<< 0) f).2 = 1 :=
  cdm_red (by rw [bl_one_shl]; omega) _ _
private def mstep (f bits : ℕ) (masks : List ℕ) (c g : ℕ) : List ℕ :=
  let atZero := g % 2
  let atOne := bitParity g
  let values : List ℕ := if bits = 1 then [if f = 0b10 then atZero else atOne]
    else if bits = 2 then [atZero, atOne] else [atZero, atOne, g >>> 4]
  List.zipWith (fun mask value ↦ mask ||| (value <<< c)) masks values
private def masksS (f bits : ℕ) : List ℕ :=
  ((List.range productBits).foldl (fun (st : List ℕ × ℕ) c ↦ (mstep f bits st.1 c st.2, stepR f st.2))
    (List.replicate bits 0, 1)).1
private theorem foldl_carry {β : Type} (F : β → ℕ → ℕ → β) (G : ℕ → ℕ) (step : ℕ → ℕ)
    (hG : ∀ c, G (c + 1) = step (G c)) : ∀ (n k : ℕ) (m : β),
    ((List.range' k n).foldl (fun (st : β × ℕ) c ↦ (F st.1 c st.2, step st.2)) (m, G k)).1 =
      (List.range' k n).foldl (fun m c ↦ F m c (G c)) m
  | 0, _, _ => rfl
  | n + 1, k, m => by
    rw [List.range'_succ, List.foldl_cons, List.foldl_cons, ← hG]
    exact foldl_carry F G step hG n (k + 1) _
private theorem foldl_carry' {β : Type} (F : β → ℕ → ℕ → β) (G : ℕ → ℕ) (step : ℕ → ℕ)
    (hG : ∀ c, G (c + 1) = step (G c)) (n k : ℕ) (m : β) (g0 : ℕ) (h0 : g0 = G k) :
    ((List.range' k n).foldl (fun (st : β × ℕ) c ↦ (F st.1 c st.2, step st.2)) (m, g0)).1 =
      (List.range' k n).foldl (fun m c ↦ F m c (G c)) m := by
  subst h0; exact foldl_carry F G step hG n k m
private theorem rmfeFactor_snd (modulus : ℕ) {f : ℕ} (hf : 2 ≤ bitLength f) (bits : ℕ) :
    (rmfeFactor modulus f bits).2 = masksS f bits := by
  have hf0 : f ≠ 0 := fun h => by rw [h] at hf; simp [bitLength] at hf
  have h := foldl_carry' (mstep f bits) (fun c ↦ (carrylessDivmod (1 <<< c) f).2) (stepR f)
    (cdm_pow_succ hf0) productBits 0 (List.replicate bits 0) 1 (cdm_pow_zero hf).symm
  rw [← List.range_eq_range'] at h
  rw [masksS, h]
  dsimp only [rmfeFactor, mstep]
private def rmfeEmbOf (modulus f bits : ℕ) : List ℕ := (rmfeFactor modulus f bits).1
private def masksS' (modulus f bits : ℕ) : List ℕ :=
  if 2 ≤ bitLength f then masksS f bits else (rmfeFactor modulus f bits).2
private theorem rmfeFactor_eq (modulus f bits : ℕ) :
    rmfeFactor modulus f bits = (rmfeEmbOf modulus f bits, masksS' modulus f bits) := by
  unfold rmfeEmbOf masksS'
  split_ifs with h
  · exact Prod.mk.eta.symm.trans (congrArg (Prod.mk _) (rmfeFactor_snd modulus h bits))
  · exact Prod.mk.eta.symm
set_option maxRecDepth 100000 in
theorem rmfeProject_eq : rmfeProject = projectLit := by
  unfold rmfeProject rmfe
  simp only [rmfeFactor_eq]
  decide +kernel
theorem rmfeEmbed_length : rmfeEmbed.length = 16 := by rw [rmfeEmbed_eq]; rfl
theorem rmfeProject_length : rmfeProject.length = 16 := by rw [rmfeProject_eq]; rfl
def bitsFrom : ℕ → ℕ → List Bool
  | _, 0 => []
  | n, k + 1 => decide (n % 2 = 1) :: bitsFrom (n / 2) k
def xorL : List Bool → List Bool → List Bool
  | [], l => l
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => (x ^^ y) :: xorL xs ys
def mulGF2 : List Bool → List Bool → List Bool
  | [], _ => []
  | a :: A, B => xorL (if a then B else []) (false :: mulGF2 A B)
def parityL (mask : ℕ) (M : List Bool) : Bool :=
  (List.range 47).foldl (fun acc c ↦ acc ^^ (mask.testBit c && M.getD c false)) false
theorem bitsFrom_getD : ∀ (n k c : ℕ), (bitsFrom n k).getD c false = (decide (c < k) && n.testBit c)
  | n, 0, c => by simp [bitsFrom]
  | n, k + 1, 0 => by simp [bitsFrom, Nat.testBit_zero]
  | n, k + 1, c + 1 => by
    rw [bitsFrom, List.getD_cons_succ, bitsFrom_getD (n / 2) k c, Nat.testBit_div_two]
    simp
def clmulN : List Bool → ℕ → ℕ
  | [], _ => 0
  | a :: A, y => cond a y 0 ^^^ (clmulN A y <<< 1)
def colLit : List ℕ := [14079, 9386, 9386, 9366, 28082, 4702, 18438, 30526, 7402, 19370, 16214,
  25330, 6302, 3974, 894, 16874, 29034, 22998, 15986, 27166, 24070, 31550, 22506, 29802, 7446,
  3058, 18270, 15558, 9150, 24682, 22826, 14038, 9394, 9374, 9350, 28094, 4714, 18474, 30486,
  7410, 19358, 16198, 25342, 6314, 4010, 854, 49650]
def rowOf (P : ℕ) (cols : List ℕ) : ℕ :=
  (List.range 47).foldl (fun acc c ↦ bif P.testBit c then acc ^^^ cols.getD c 0 else acc) 0
def rowsOk (emb cols : List ℕ) : Bool :=
  (List.range 16).all fun a ↦ (List.range 16).all fun b ↦
    rowOf (clmulN (bitsFrom (emb.getD a 0) 24) (emb.getD b 0 % 2 ^ 24)) cols ==
      bif a == b then 1 <<< a else 0
def colsOk (proj cols : List ℕ) : Bool :=
  (List.range 16).all fun i ↦ (List.range 47).all fun c ↦
    (cols.getD c 0).testBit i == (proj.getD i 0).testBit c
def rowOfH : ℕ → List ℕ → ℕ → ℕ
  | _, [], acc => acc
  | P, col :: cs, acc => rowOfH (P / 2) cs (cond (Nat.beq (P % 2) 1) (acc ^^^ col) acc)
def rowsOkH (emb cols : List ℕ) : Bool :=
  (List.range 16).all fun a ↦ (List.range 16).all fun b ↦
    rowOfH (clmulN (bitsFrom (emb.getD a 0) 24) (emb.getD b 0 % 2 ^ 24)) cols 0 ==
      bif a == b then 1 <<< a else 0
private theorem foldl_rowOf (P : ℕ) (cols : List ℕ) : ∀ (n k acc : ℕ), k + n ≤ cols.length →
    (List.range' k n).foldl (fun acc c ↦ bif P.testBit c then acc ^^^ cols.getD c 0 else acc) acc =
      rowOfH (P / 2 ^ k) ((cols.drop k).take n) acc
  | 0, k, acc, _ => by simp [rowOfH]
  | n + 1, k, acc, h => by
    have hk : k < cols.length := by omega
    rw [List.range'_succ, List.foldl_cons, foldl_rowOf P cols n (k + 1) _ (by omega),
      List.drop_eq_getElem_cons hk, List.take_succ_cons, rowOfH, Nat.div_div_eq_div_mul, ← Nat.pow_succ,
      List.getD_eq_getElem _ _ hk, Nat.testBit_eq_decide_div_mod_eq]
    congr 1
theorem rowOf_eq_H (P : ℕ) {cols : List ℕ} (h : cols.length = 47) : rowOf P cols = rowOfH P cols 0 := by
  rw [rowOf, List.range_eq_range', foldl_rowOf P cols 47 0 0 (by omega)]
  simp [← h]
theorem rowsOk_eq_H {emb cols : List ℕ} (h : cols.length = 47) : rowsOk emb cols = rowsOkH emb cols := by
  simp only [rowsOk, rowsOkH, rowOf_eq_H _ h]
section SymPn
open Polynomial
private noncomputable def pn (n : ℕ) : (ZMod 2)[X] :=
  ∑ i ∈ Finset.range n, if n.testBit i then X ^ i else 0
private theorem coeff_pn (n i : ℕ) : (pn n).coeff i = if n.testBit i then 1 else 0 := by
  unfold pn
  rw [finsetSum_coeff]
  simp only [apply_ite (fun p : (ZMod 2)[X] => p.coeff i), coeff_X_pow, coeff_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj.symm]
  · intro hi
    rw [Finset.mem_range, Nat.not_lt] at hi
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) hi))]
    simp
private theorem pn_inj {a b : ℕ} (h : pn a = pn b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  have := congrArg (fun p => p.coeff i) h
  simp only [coeff_pn] at this
  cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all
private theorem pn_xor (a b : ℕ) : pn (a ^^^ b) = pn a + pn b := by
  ext i
  rw [coeff_add, coeff_pn, coeff_pn, coeff_pn, Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> decide
private theorem pn_shl1 (a : ℕ) : pn (a <<< 1) = X * pn a := by
  ext i
  rcases i with _ | i
  · rw [coeff_X_mul_zero, coeff_pn, Nat.testBit_shiftLeft]; simp
  · rw [coeff_X_mul, coeff_pn, coeff_pn, Nat.testBit_shiftLeft]; simp
private theorem pn_zero : pn 0 = 0 := by simp [pn]
private theorem pn_mod_succ (x k : ℕ) :
    pn (x % 2 ^ (k + 1)) = (if x % 2 = 1 then 1 else 0) + X * pn (x / 2 % 2 ^ k) := by
  ext i
  rcases i with _ | i
  · rw [coeff_add, coeff_X_mul_zero, add_zero, coeff_pn]
    by_cases h : x % 2 = 1 <;> simp [h, Nat.testBit_zero]
  · rw [coeff_add, coeff_X_mul, coeff_pn, coeff_pn]
    by_cases h : x % 2 = 1 <;> simp [h, Nat.testBit_mod_two_pow, Nat.testBit_div_two, coeff_one]
private theorem pn_clmulN (y : ℕ) : ∀ (k x : ℕ), pn (clmulN (bitsFrom x k) y) = pn (x % 2 ^ k) * pn y
  | 0, x => by simp [bitsFrom, clmulN, pn_zero, Nat.mod_one]
  | k + 1, x => by
    rw [bitsFrom, clmulN, pn_xor, pn_shl1, pn_clmulN y k (x / 2), pn_mod_succ]
    by_cases h : x % 2 = 1 <;> simp [h, pn_zero] <;> ring
private theorem clmulN_comm (x y : ℕ) :
    clmulN (bitsFrom x 24) (y % 2 ^ 24) = clmulN (bitsFrom y 24) (x % 2 ^ 24) := by
  apply pn_inj
  rw [pn_clmulN, pn_clmulN, mul_comm]
private noncomputable def rowOfR (P : ℕ) (cols : List ℕ) (acc : ℕ) : ℕ :=
  (List.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ acc => acc)
    (fun col _ ih P acc => ih (P / 2) (cond (Nat.beq (P % 2) 1) (acc ^^^ col) acc)) cols) P acc
private theorem rowOfR_eq : ∀ (cols : List ℕ) (P acc : ℕ), rowOfR P cols acc = rowOfH P cols acc
  | [], _, _ => rfl
  | col :: cs, P, acc => by rw [rowOfH, ← rowOfR_eq cs]; rfl
private noncomputable def clmulR (A : List Bool) (y : ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun a _ ih => cond a y 0 ^^^ (ih <<< 1)) A
private theorem clmulR_eq (y : ℕ) : ∀ A, clmulR A y = clmulN A y
  | [] => rfl
  | a :: A => by rw [clmulN, ← clmulR_eq y A]; rfl
private noncomputable def rowsOkHalf (emb cols : List ℕ) : Bool :=
  (List.range 16).all fun a ↦ (List.range 16).all fun b ↦ Nat.blt b a ||
    rowOfR (clmulR (bitsFrom (emb.getD a 0) 24) (emb.getD b 0 % 2 ^ 24)) cols 0 ==
      bif a == b then 1 <<< a else 0
private theorem rowsOkH_of_half {emb cols : List ℕ} (h : rowsOkHalf emb cols = true) :
    rowsOkH emb cols = true := by
  simp only [rowsOkHalf, rowsOkH, List.all_eq_true, List.mem_range, Bool.or_eq_true, rowOfR_eq,
    clmulR_eq] at h ⊢
  intro a ha b hb
  rcases Nat.lt_or_ge b a with hab | hab
  · have h' := (h b hb a ha).resolve_left (by simp only [Nat.blt_eq]; omega)
    rw [clmulN_comm, show (a == b) = (b == a) from by
      rw [beq_false_of_ne (by omega : a ≠ b), beq_false_of_ne (by omega : b ≠ a)]]
    simpa only [show (b == a) = false from beq_false_of_ne (by omega), Bool.cond_false] using h'
  · exact (h a ha b hb).resolve_left (by simp only [Nat.blt_eq]; omega)
end SymPn
set_option maxRecDepth 100000 in
theorem rowsOk_lit : rowsOk embedLit colLit = true := by
  rw [rowsOk_eq_H rfl]; exact rowsOkH_of_half (by decide +kernel)
private noncomputable def allR {α : Type} (l : List α) (f : α → Bool) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun a _ ih => f a && ih) l
private theorem allR_eq {α : Type} (f : α → Bool) : ∀ l : List α, allR l f = l.all f
  | [] => rfl
  | a :: l => by rw [List.all_cons, ← allR_eq f l]; rfl
set_option maxRecDepth 100000 in
theorem colsOk_lit : colsOk projectLit colLit = true := by
  simp only [colsOk, ← allR_eq]
  decide +kernel
private theorem getD_xorL : ∀ (A B : List Bool) (c : ℕ),
    (xorL A B).getD c false = (A.getD c false ^^ B.getD c false)
  | [], l, c => by simp [xorL]
  | x :: xs, [], c => by simp [xorL]
  | x :: xs, y :: ys, 0 => by simp [xorL]
  | x :: xs, y :: ys, c + 1 => by
    rw [xorL, List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ, getD_xorL xs ys c]
private theorem getD_mulGF2 {B : List Bool} {y : ℕ} (hB : ∀ c, B.getD c false = y.testBit c) :
    ∀ (A : List Bool) (c : ℕ), (mulGF2 A B).getD c false = (clmulN A y).testBit c
  | [], c => by simp [mulGF2, clmulN]
  | a :: A, c => by
    rw [mulGF2, clmulN, getD_xorL, Nat.testBit_xor, Nat.testBit_shiftLeft]
    have h1 : (if a then B else []).getD c false = (cond a y 0).testBit c := by
      cases a
      · simp
      · exact hB c
    have h2 : (false :: mulGF2 A B).getD c false =
        (decide (c ≥ 1) && (clmulN A y).testBit (c - 1)) := by
      rcases c with _ | c
      · simp
      · rw [List.getD_cons_succ, getD_mulGF2 hB A c]; simp
    rw [h1, h2]
private theorem getD_bitsFrom_mod (y k c : ℕ) :
    (bitsFrom y k).getD c false = (y % 2 ^ k).testBit c := by
  rw [bitsFrom_getD, Nat.testBit_mod_two_pow]
private theorem testBit_foldl_row (P : ℕ) (cols : List ℕ) (mask i : ℕ) : ∀ (l : List ℕ),
    (∀ c ∈ l, (cols.getD c 0).testBit i = mask.testBit c) → ∀ (acc : ℕ) (b : Bool),
    acc.testBit i = b →
    (l.foldl (fun acc c ↦ bif P.testBit c then acc ^^^ cols.getD c 0 else acc) acc).testBit i =
      l.foldl (fun b c ↦ b ^^ (mask.testBit c && P.testBit c)) b
  | [], _, acc, b, h => h
  | c :: l, hl, acc, b, h => by
    rw [List.foldl_cons, List.foldl_cons]
    apply testBit_foldl_row P cols mask i l (fun c' hc' ↦ hl c' (List.mem_cons_of_mem _ hc'))
    rw [← hl c (by simp), ← h]
    cases P.testBit c <;> simp [Nat.testBit_xor]
theorem rmfeOk_lit_at {a b i : ℕ} (ha : a < 16) (hb : b < 16) (hi : i < 16) :
    parityL (projectLit.getD i 0)
      (mulGF2 (bitsFrom (embedLit.getD a 0) 24) (bitsFrom (embedLit.getD b 0) 24)) =
        (i == a && a == b) := by
  have hr : rowOf (clmulN (bitsFrom (embedLit.getD a 0) 24) (embedLit.getD b 0 % 2 ^ 24)) colLit =
      bif a == b then 1 <<< a else 0 := by
    have h := rowsOk_lit
    simp only [rowsOk, List.all_eq_true, List.mem_range] at h
    exact eq_of_beq (h a ha b hb)
  have hc : ∀ c ∈ List.range 47, (colLit.getD c 0).testBit i = (projectLit.getD i 0).testBit c := by
    have h := colsOk_lit
    simp only [colsOk, List.all_eq_true, List.mem_range] at h
    exact fun c hc ↦ eq_of_beq (h i hi c (List.mem_range.1 hc))
  unfold parityL
  simp_rw [getD_mulGF2 (getD_bitsFrom_mod _ 24)]
  rw [← testBit_foldl_row _ colLit _ i _ hc 0 false (Nat.zero_testBit i)]
  change (rowOf _ colLit).testBit i = _
  rw [hr]
  by_cases hab : a = b
  · subst hab
    by_cases hia : i = a
    · subst hia; simp [Nat.one_shiftLeft]
    · simp [Nat.one_shiftLeft, hia, Ne.symm hia]
  · simp [hab]
end
end LeanVM.Protocol.KeccakGkr
end BroadLvmKeccakRmfeLit
