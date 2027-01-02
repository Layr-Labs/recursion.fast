import Lvm6LeafBlock
import PackedBundle0043
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.BigOperators
import LvmWhirWeights
import PackedBundle0046
section BroadPackedBundle0134Part2
section ScopeLvm6FormatP17B
set_option autoImplicit false
namespace Lvm6
open RecursionFast LeanVM.Parameters
def subTB : SubT where
  spCaller := [.G 6, .D 26]
  spLink := []
  typed := rep 21 [.G 1] ++ rep 21 (rnd 2 2) ++ [.E 2, .G 2] ++
    rep 21 (rnd 2 2) ++ [.E 1]
  bus := [.G 2, .E 31]
def P17B : Shape where
  logN := 17
  κ := 18
  κs := 12
  M := 21
  lanes := 32
  phiVars := 44
  layers := 24
  prodLen := 47
  posRounds := 11
  levels := [⟨25, 0, 256, 22, 6, 0, 0, 0⟩, ⟨24, 0, 256, 17, 4, 0, 0, 0⟩,
    ⟨24, 0, 256, 13, 4, 0, 0, 0⟩]
  finalLen := 132
  tail := 0
  gRing := 0
  J₀ := 4
  L₀ := 2527
  gr := grinds18
  subT := subTB
  qS := 1646
  piLen := 74728
  spMulti := true
  treeTape := true
def mitmLayerB (κ : ℕ) : List Item :=
  rep (κ + 3) (rnd 3 2) ++ rep 9 (rnd 4 3) ++ [.E 9, .G 3]
def spongeLayerB (κ : ℕ) : List Item :=
  rep (κ + 3) (rnd 2 2) ++ rep 9 (rnd 3 2) ++ [.E 4, .G 3]
def spongeCoreB (sh : Shape) : List Item :=
  mitmLayerB sh.κs ++ rep 2 (spongeLayerB sh.κs)
def spongePartB (sh : Shape) : List Item :=
  sh.subT.spCaller ++ spongeCoreB sh ++ sh.subT.spLink
def commitPartB (sh : Shape) : List Item := [.cap 0, .G (sh.lvl 0).gOod, .D (2 * sh.M - 1), .E 2]
def ringPartB (sh : Shape) : List Item := [.B, .G sh.gRing, .D 12]
def levelPartB (sh : Shape) (i : ℕ) : List Item :=
  rep (sh.lvl i).fold [.E 4, .G (sh.lvl i).gFold, .D 1] ++
    if i + 1 < sh.levels.length then
      [.E (sh.lvl i).fold, .cap (i + 1), .B, .G (sh.lvl (i + 1)).gOod, .D (2 * sh.nu (i + 1) - 1), .E 2,
        .pos i (sh.lvl i).gQuery, .open i, .E (16 * (sh.lvl i).nOpen), .B, .G 0]
    else
      [.E sh.finalLen, .B, .pos i (sh.lvl i).gQuery, .open i] ++
        rep sh.tail (rnd 2 sh.gr.tail)
def openPartB (sh : Shape) : List Item := (List.range sh.levels.length).flatMap (levelPartB sh)
def sched6B (sh : Shape) : List Item :=
  commitPartB sh ++ spongePartB sh ++ sh.subT.typed ++ sh.subT.bus ++ ringPartB sh ++ openPartB sh
def levB (sh : Shape) (i : ℕ) : V.Lev :=
  if i = 0 then ⟨(sh.lvl 0).ht, (sh.lvl 0).lv, 32, sh.lanes, (sh.lvl 0).nOpen⟩ else sh.lev i
def levsB (sh : Shape) : List V.Lev := (List.range sh.levels.length).map (levB sh)
def toVB (sh : Shape) : V.VShape := ⟨2 ^ sh.logN, sh.phiVars, levsB sh, sched6B sh⟩
end Lvm6
end ScopeLvm6FormatP17B
section ScopeLvmE2VBaseLemmas
set_option autoImplicit false
namespace Lvm.E2V
open LeanVM.Parameters Polynomial
section
variable {F : Type} [Field F]
namespace PolyLEF
variable {d d' : ℕ} {f g : F → F}
theorem const (d : ℕ) (a : F) : PolyLEF d fun _ ↦ a :=
  ⟨C a, by simp, fun x ↦ by simp⟩
theorem id : PolyLEF 1 fun x : F ↦ x :=
  ⟨X, natDegree_X_le, fun x ↦ by simp⟩
theorem affine (a b : F) : PolyLEF 1 fun x ↦ a + b * x :=
  ⟨C a + C b * X, natDegree_add_le_of_degree_le (by simp)
    ((natDegree_C_mul_le _ _).trans natDegree_X_le), fun x ↦ by simp⟩
theorem mono (h : PolyLEF d f) (hd : d ≤ d') : PolyLEF d' f := by
  obtain ⟨P, hP, hf⟩ := h
  exact ⟨P, hP.trans hd, hf⟩
theorem congr (h : PolyLEF d f) (hfg : ∀ x, f x = g x) : PolyLEF d g := by
  obtain ⟨P, hP, hf⟩ := h
  exact ⟨P, hP, fun x ↦ (hfg x).symm.trans (hf x)⟩
theorem add (hf : PolyLEF d f) (hg : PolyLEF d g) : PolyLEF d fun x ↦ f x + g x := by
  obtain ⟨P, hP, hfP⟩ := hf
  obtain ⟨Q, hQ, hgQ⟩ := hg
  exact ⟨P + Q, natDegree_add_le_of_degree_le hP hQ, fun x ↦ by simp [hfP, hgQ]⟩
theorem mul (hf : PolyLEF d f) (hg : PolyLEF d' g) : PolyLEF (d + d') fun x ↦ f x * g x := by
  obtain ⟨P, hP, hfP⟩ := hf
  obtain ⟨Q, hQ, hgQ⟩ := hg
  exact ⟨P * Q, natDegree_mul_le_of_le hP hQ, fun x ↦ by simp [hfP, hgQ]⟩
theorem const_mul (hf : PolyLEF d f) (a : F) : PolyLEF d fun x ↦ a * f x :=
  ((mul (const 0 a) hf).mono (by omega)).congr fun _ ↦ rfl
end PolyLEF
theorem sumF_eq_sum (l : List F) : sumF l = l.sum := by
  unfold sumF
  suffices h : ∀ a : F, l.foldl (· + ·) a = a + l.sum by simpa using h 0
  induction l with
  | nil => simp
  | cons x l ih => intro a; rw [List.foldl_cons, ih, List.sum_cons, add_assoc]
theorem polyEvalF_eq_sum : ∀ (l : List F) (x : F),
    polyEvalF l x = ∑ i ∈ Finset.range l.length, l.getD i 0 * x ^ i
  | [], x => by simp [polyEvalF]
  | c :: l, x => by
    have h : polyEvalF (c :: l) x = polyEvalF l x * x + c := rfl
    rw [h, polyEvalF_eq_sum l x, List.length_cons, Finset.sum_range_succ', Finset.sum_mul]
    refine congrArg₂ (· + ·) ?_ ?_
    · exact Finset.sum_congr rfl fun i _ ↦ by
        rw [List.getD_cons_succ, pow_succ]; ring
    · rw [List.getD_cons_zero, pow_zero, mul_one]
theorem polyEvalF_zero_cons (c : F) (l : List F) : polyEvalF (c :: l) 0 = c := by
  show polyEvalF l 0 * 0 + c = c
  simp
theorem polyEvalF_one : ∀ l : List F, polyEvalF l 1 = l.sum
  | [] => rfl
  | c :: l => by
    show polyEvalF l 1 * 1 + c = _
    rw [mul_one, polyEvalF_one l, List.sum_cons, add_comm]
noncomputable def listPolyF (l : List F) : F[X] :=
  ∑ c ∈ Finset.range l.length, C (l.getD c 0) * X ^ c
theorem eval_listPolyF (l : List F) (x : F) : (listPolyF l).eval x = polyEvalF l x := by
  rw [polyEvalF_eq_sum, listPolyF, eval_finsetSum]
  simp
theorem natDegree_listPolyF (l : List F) : (listPolyF l).natDegree ≤ l.length - 1 := by
  unfold listPolyF
  refine natDegree_sum_le_of_forall_le _ _ fun c hc ↦ ?_
  have := Finset.mem_range.1 hc
  exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
variable [CharP F 2]
theorem split_noneF (c0 claim : F) (tail : List F) :
    RoundSplitF none claim (polyEvalF (c0 :: (claim + sumF tail) :: tail) 0)
      (polyEvalF (c0 :: (claim + sumF tail) :: tail) 1) := by
  rw [RoundSplitF, polyEvalF_zero_cons, polyEvalF_one, sumF_eq_sum]
  simp only [List.sum_cons]
  linear_combination (CharTwo.two_eq_zero (R := F)) * (c0 + tail.sum)
theorem split_someF (r claim : F) (tail : List F) :
    RoundSplitF (some r) claim (polyEvalF ((claim + r * sumF tail) :: tail) 0)
      (polyEvalF ((claim + r * sumF tail) :: tail) 1) := by
  rw [RoundSplitF, polyEvalF_zero_cons, polyEvalF_one, sumF_eq_sum]
  simp only [List.sum_cons]
  linear_combination (CharTwo.two_eq_zero (R := F)) * (r * claim + r * r * tail.sum + r * tail.sum)
end
instance charP_E2 : CharP E2 2 := charP_of_injective_algebraMap (algebraMap K E2).injective 2
end Lvm.E2V
end ScopeLvmE2VBaseLemmas
section ScopeLvmWhirSpec
namespace LeanVM.Protocol.Whir.Sound
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir LeanVM.Protocol.EndToEnd Finset
section
section Ladder
variable (μ per : ℕ) (codes : ℕ → LevelCode)
end Ladder
section Eps
variable (codes : ℕ → LevelCode) (g : ℕ)
end Eps
variable {μ ℓ₀ per c₀ n₀ g : ℕ} {dir : Bool} {w : List E → E} {codes : ℕ → LevelCode} {εmax : ENNReal}
end
end LeanVM.Protocol.Whir.Sound
end ScopeLvmWhirSpec
section ScopeLvm6Place
set_option autoImplicit false
namespace Lvm6
structure Place where
  M : ℕ
  slotLog : ℕ
  lanes : ℕ
  used : ℕ
  recSlot : ℕ
  relay : ℕ
  sB : ℕ
  sigLog : ℕ
  spOff : ℕ
  spSelBits : ℕ
  comOff : ℕ
  comLog : ℕ
  yBase : ℕ
  yLog : ℕ
  xBase : ℕ
  xLog : ℕ
  xGrp : ℕ
  B : ℕ
  K₁ : ℕ
  K₂ : ℕ
  split : ℕ
  deriving DecidableEq, Repr
namespace Place
variable (pl : Place)
end Place
end Lvm6
end ScopeLvm6Place
end BroadPackedBundle0134Part2
section BroadPackedBundle0144Part1
section ScopeLvmWhirDoom
section
namespace LeanVM.Protocol.Whir.Ud
open Finset
variable {F : Type*} [Field F] {ι M : Type*}
section Reindex
variable [Fintype F] [Fintype ι] {ρ ρ' : Type*} [Fintype ρ] [Fintype ρ']
end Reindex
section Counts
variable [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι]
end Counts
end LeanVM.Protocol.Whir.Ud
end
namespace LeanVM.Protocol.Whir.Sound
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir LeanVM.Protocol.EndToEnd LeanVM.Protocol.Whir.Ud Finset
section
end
end LeanVM.Protocol.Whir.Sound
end ScopeLvmWhirDoom
section ScopeLvmWhirParams
namespace LeanVM.Protocol.Whir.Sound
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir LeanVM.Protocol.EndToEnd Finset
set_option exponentiation.threshold 512
section
end
end LeanVM.Protocol.Whir.Sound
end ScopeLvmWhirParams
section ScopeLvmWhirParams24
namespace LeanVM.Protocol.Whir.Sound
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir LeanVM.Protocol.EndToEnd Finset
set_option exponentiation.threshold 512
section
end
end LeanVM.Protocol.Whir.Sound
end ScopeLvmWhirParams24
section ScopeLvmWhirParamsG
namespace LeanVM.Protocol.Whir.Sound
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir LeanVM.Protocol.EndToEnd Finset
set_option exponentiation.threshold 512
section
end
end LeanVM.Protocol.Whir.Sound
end ScopeLvmWhirParamsG
end BroadPackedBundle0144Part1
