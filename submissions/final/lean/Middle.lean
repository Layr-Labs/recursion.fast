-- Numerical checks for the weighted ambiguity bound. Adapted from
-- ArthurOstapenko, bdf611d, Lvm6Params17BS. Widths are in bits.
import CostBasis
import FocusFront
namespace Lvm6.Middle
open Lvm6.CostBasis
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
def queries : List ℕ := [21, 16, 14]
def queryT : List ℕ := [1010720496445, 539708611020, 30665986917526]
def mchgBitsList : List (List ℕ) := [[224, 224, 224, 224, 224, 224, 224, 224, 224, 224, 211, 200, 195, 192, 190, 189, 188, 187, 186, 185, 184, 183, 182, 181, 180, 179], [224, 224, 224, 224, 224, 224, 224, 224, 224, 224, 224, 221, 205, 197, 193, 191, 189, 188, 187, 186, 185, 184, 183, 182, 181], [224, 224, 224, 224, 224, 224, 224, 224, 224, 224, 224, 214, 202, 196, 194, 193, 192, 191, 190, 189, 188, 187, 186, 185]]
def scales : List ℕ := [1504, 256, 164]
def deltaA (i : ℕ) := 45 * scales.getD i 0 - 1
def height (i : ℕ) := (lvAt i).1 + (lvAt i).2.1
def mchgPMax (tree : ℕ) : ℕ :=
  33 * 2 ^ 27 * queryT.getD tree 0 + mchgTailK


def mchgL0Max (tree d : ℕ) : ℕ :=
  let num := 33 * mchgDrawC tree * 2 ^ 32 * queryT.getD tree 0
  let den := 32 * 2 ^ d
  (num + den - 1) / den + mchgTailK


def mchgL1Max (tree d : ℕ) : ℕ :=
  let num := 33 * mchgDrawKq tree * mchgDrawC tree * mchgPMax tree
  let den := 32 * 2 ^ d
  (num + den - 1) / den + mchgTailK


def mchgLMax (tree d : ℕ) : ℕ := mchgL0Max tree d + mchgL1Max tree d


def levelOKS (J₀ s i : ℕ) : Bool :=
  levelRoundsOKB (lvAt i) (foldNeed.getD i 0) && admitsT (foldNeed.getD i 0) (foldT.getD i 0) &&
    listOKS J₀ (i == 0) (lvAt i) (oodT.getD i 0) &&
    queryOKT (lvAt i) (deltaA i) (queries.getD i 0) s (nextList i) (queryT.getD i 0) &&
    (decide (2 ≤ i) || lamOKT (queries.getD i 0) s (nextList i) (lamT.getD i 0))


def whirOKSAt (J₀ s : ℕ) : Bool :=
  shapeOKS && levels.length == 3 && queries.length == 3 && foldNeed.length == 3 &&
    foldT.length == 3 && oodT.length == 3 && queryT.length == 3 && lamT.length == 2 &&
    (List.range 3).all (levelOKS J₀ s)


def whirOKS : Bool := whirOKSAt stackedClaims oodSamples


theorem whir_okS : whirOKS = true := by decide +kernel


-- A single potential charges 257 units at a truncated node. An uncharged
-- 224-bit top node keeps the existing bound (1024 + one for fullBad).
def nodeOK (i j : ℕ) : Bool :=
  let b := (mchgBitsList.getD i []).getD j 0
  b == 224 || (decide (1 ≤ b ∧ b < 224) &&
    Weighted.check (scales.getD i 0) b (2^(height i - (j+1))) &&
    decide (2^139 * mchgLMax i (j+1) ≤ (2045-257) * 2^b))

def treeOK (i : ℕ) : Bool :=
  let h := height i
  let row := mchgBitsList.getD i []
  let q := queries.getD i 0
  let c := mchgDrawC i
  row.length == h && row.head? == some 224 &&
    decide (1 ≤ scales.getD i 0) && decide (c*h ≤ 128) &&
    decide (mchgDrawKq i * c < q ∧ q ≤ (mchgDrawKq i + 1)*c) &&
    decide (0 < queryT.getD i 0 ∧ queryT.getD i 0 ≤ 2^64) &&
    decide ((2^h+deltaA i)^q ≤ 2*(2^h)^q) &&
    (List.range h).all (nodeOK i)

theorem weighted_ok : (List.range 3).all treeOK = true := by decide +kernel

-- Connect the numerical checks to the generic theorem. Each record
-- represents a hit with its set of descendant leaves. A 224-bit hit is
-- excluded by the inherited top event.
theorem volume_bound {i n : ℕ} (hi : i < 3) (hs : n ≤ 2^96)
    (xs : List Weighted.Record)
    (shape : ∀ r ∈ xs, ∃ j < height i,
      r.bits = (mchgBitsList.getD i []).getD j 0 ∧ r.bits ≠ 224 ∧
      r.below.card ≤ 2^(height i - (j+1)))
    (safe : Weighted.potential n (Weighted.credit xs) < 1) :
    (Weighted.leaves xs).card ≤ deltaA i := by
  refine Weighted.ambiguous hs ?_ safe
  intro r hr
  obtain ⟨j,hj,he,htop,hcard⟩ := shape r hr
  refine ⟨_,hcard,?_⟩
  have ht := List.all_eq_true.mp weighted_ok i (List.mem_range.mpr hi)
  unfold treeOK at ht
  simp only [Bool.and_eq_true] at ht
  have hnode := List.all_eq_true.mp ht.2 j (List.mem_range.mpr hj)
  unfold nodeOK at hnode
  simp only [← he, beq_iff_eq,htop,Bool.or_eq_true,Bool.and_eq_true,false_or] at hnode
  exact hnode.1.2

def D : ℕ := 2^546
def occ (q d : ℕ) := 2^d * ((2^d)^q - (2^d-1)^q) * 2^(546-d*q)
def cost (q d : ℕ) : List ℕ → ℕ
 | [] => 0
 | b::tail => b * (2*occ q d - occ q (d+1)) + cost q (d+1) tail
def bill (i : ℕ) := cost (queries.getD i 0) 0 (mchgBitsList.getD i [])
def upperBits := ((Lvm6.FocusWire.shortFrontBytes + 240*(queries.getD 2 0))*8 + 21)*D +
  bill 0 + bill 1 + bill 2

theorem bill_checked :
    (List.range 3).all (fun i => decide ((queries.getD i 0)*(mchgBitsList.getD i []).length ≤ 546)) = true ∧
    50252 * 8*D < upperBits ∧ upperBits < 50253 * 8*D := by decide +kernel
def trialsUpper := (queryT.map (fun t => (2^64+t-1)/t)).sum
theorem work : trialsUpper = 53031703 := by decide +kernel
#print axioms whir_okS
#print axioms volume_bound
#print axioms bill_checked
end Lvm6.Middle
