import Rate3PhiCorrection
import Lvm6VPhiDiagData
import Lvm6VPhi2L
import PairPlainData0
import PairPlainData1
import PairPlainData2
import PairPlainData3
import PairEvenData0
import PairEvenData1
import PairEvenData2
import PairEvenData3
import PairEvenData4
import PairEvenData5
import PairEvenData6
import PairOddData0

namespace Lvm6.V
open Lvm Lvm.E2V Lvm.Typed Lvm.Loop

/-- R13 on the inlined relation. The donor tables of `2f1c07d8` describe the inlined
    relation of the circuit before R13. R13 makes the three high lane coordinates read
    the head gadget's zero cell in both uses of the initial lane equality table. The
    zero cell is an inlined word with an empty form, so on the inlined relation the
    change only removes terms: the old lane words leave the rows that read them, in
    matrix 1, and nothing is added. In characteristic two adding each old term again
    cancels it. Each removed term is an E2 word pair. The standard phiChkG guard checks
    the complete expanded table against the inlined program. -/
def digestPhi6 : List Q4 :=
  let change : ℕ → ℕ → List Q4 := fun x y ↦ [(1, 1, x, y), (xF, 1, x, y + 1)]
  let group : ℕ → ℕ → ℕ → List Q4 := fun base width y ↦
    (List.range (2 * width)).flatMap fun j ↦ change (base + 1 + j) y
  [0, 128].flatMap fun off ↦
    group (19 + off) 4 1049282 ++ group (28 + off) 8 1049291 ++
    group (45 + off) 16 1049300

/-- logCap `2^120`: the tag-0 label keeps 252 bits (`Multiproof.TruncatedMerkle.trimBits = 4`). The 2,146 projection
rows of `Q` (`Multiproof.Plan.projectionSpec`, the `BOUT` field `fld 4 60 4` where it was `fld 28 36 28`) pack bits
`4..63` of the child label's fourth word instead of `28..63`: each row gains the 24 terms `2^b · w[yb + b]`,
`b = 4..27`, on matrix `2`. On the inlined circuit the rows come in sixteen runs `(x₀ + 2j, yb₀ + 64j)`, `j < 2^n`,
`x₀ = xr·2^(n+1) + 1` (the base and the relation circuit have the same 2,146 rows).
Like `digestPhi6`, this list is data: the start-up guard checks the complete table against `Q`. -/
def trimRuns6 : List (ℕ × ℕ × ℕ) :=
  [(180449, 813056, 4), (181025, 833024, 2), (181033, 835456, 1), (181037, 835584, 1), (181041, 833280, 2), (181049, 833792, 2),
   (184097, 814080, 4), (187169, 815104, 4), (187681, 835840, 1), (233281, 794624, 5), (235649, 352256, 6), (244865, 770048, 6),
   (293121, 761856, 7), (563713, 737280, 8), (622593, 131072, 10), (624641, 688128, 9)]

/-- Each run `(x₀, yb₀, n)` starts at an odd slot `x₀ ≡ 1 (mod 2^(n+1))` (so `trimStr6` rebuilds `x₀` exactly from
`xr = x₀ / 2^(n+1)`) and at a word `yb₀ ≡ 0 (mod 2^(n+6))` (no carry from `64j` into the run's fixed bits). A
diagnostic only: the start-up guard checks the expanded table against `Q`. -/
theorem trimRuns6_aligned :
    (trimRuns6.all fun r => r.1 % 2 ^ (r.2.2 + 1) == 1 && r.2.1 % 2 ^ (r.2.2 + 6) == 0) = true := by
  decide

/-- The 51,504 terms of `trimRuns6` as sixteen strided runs (`SRunF`: slot bit `p = 1`, `n` iteration bits, word
stride `R = 64`), one template `(2^(i+4), 2, 0)` and one group `(yb₀ + i + 4, [(i, 1)])` per bit `i < 24`: run `r`'s
entries are `(2^(i+4), 2, x₀ + 2j, yb₀ + i + 4 + 64j)`, `j < 2^n`. The run's value costs `O(24·n)` products where the
entries one at a time cost about `1.5` each. -/
def trimStr6 : Array SRunF :=
  (trimRuns6.map fun r ↦
    ({ p := 1, n := r.2.2, R := 64, hb := 0, xr := r.1 / 2 ^ (r.2.2 + 1),
       tpl := ((List.range 24).map fun i ↦ (((⟨⟨(2 ^ (i + 4) : ℕ).toUInt64⟩, 0⟩ : FE2)), 2, 0)).toArray,
       grp := ((List.range 24).map fun i ↦ (r.2.1 + i + 4, #[(i, 1)])).toArray } : SRunF)).toArray

def phiPlainTable6 : PT :=
  let packed := hexToBytes (String.join [pairPlainHex0, pairPlainHex1, pairPlainHex2, pairPlainHex3])
  match expandRate3Block packed 1948475 with
  | some table =>
    let t := addPhiEntries (PT.ofLines (phbLines table) 2) digestPhi6
    { t with str := t.str ++ trimStr6 }
  | none => PT.ofClsF #[] #[] 0

def phiEvenTable6 : PT :=
  let packed := hexToBytes (String.join [pairEvenHex0, pairEvenHex1, pairEvenHex2, pairEvenHex3, pairEvenHex4, pairEvenHex5, pairEvenHex6])
  match expandRate3Block packed 3311886 with
  | some table => PT.ofLines (phbLines table) 0
  | none => PT.ofClsF #[] #[] 0

def phiOddTable6 : PT :=
  let packed := hexToBytes (String.join [pairOddHex0])
  match expandRate3Block packed 414736 with
  | some table => PT.ofLines (phbLines table) 0
  | none => PT.ofClsF #[] #[] 0

def phiEven6 : GK := phiEvenTable6.gk.getD 0 default
def phiOdd6 : GK := phiOddTable6.gk.getD 0 default
def phiPair6 : PT := pairedTable phiPlainTable6 phiEven6 phiOdd6

def phiDiagEntries6 : List Q4 := diagGroups6.flatMap DiagGroup.ents

def phiP6 : PT := addPhiEntries phiPair6 phiDiagEntries6

def pairedOk6 : Bool := twinOK false phiEven6 && twinOK true phiOdd6

def phiPlainNoGK6 : PT := { phiPlainTable6 with gk := #[] }

private def plainKeys6 : PTKs := phiPlainNoGK6.ksOf
def phiPlainGK6 : GK := phiPlainTable6.gk.getD 0 default
def plainPlan2L6 : GK2L := buildGK2L phiPlainGK6
def evenPlan2L6 : GK2L := buildGK2L phiEven6

def fast2LOk6 : Bool :=
  pairedOk6 && phiPlainTable6.okB && (phiPlainTable6.gk.size == 1) && (phiPlainGK6.l == 11) &&
    gk2lOk phiPlainGK6 plainPlan2L6 && gk2lOk phiEven6 evenPlan2L6

def phiDiagValue6 (pt : List Lvm.FE2) : Lvm.FE2 :=
  let a := pt.take 2
  let m := (pt.drop 2).take 20
  let b := pt.drop 22
  let mh := kerF (m.drop 11)
  let bh := kerF (b.drop 11)
  (diagGroups6.map fun g => g.val (eqAtF a) m b mh bh).sum

theorem diagGroups6_bounds (g : DiagGroup) (h : g ∈ diagGroups6) : g.log ≤ 20 := by
  simp only [diagGroups6, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> decide

theorem phiDiagValue6_eq (pt : List Lvm.FE2) (hlen : pt.length = 43) :
    phiDiagValue6 pt =
      (phiDiagEntries6.map (qv (eqAtF (pt.take 2)) (eqAtF ((pt.drop 2).take 20)) (eqAtF (pt.drop 22)))).sum := by
  unfold phiDiagValue6 phiDiagEntries6
  rw [sum_map_flatMap]
  refine congrArg List.sum (List.map_congr_left fun g hg => ?_)
  have hk := diagGroups6_bounds g hg
  apply DiagGroup.val_eq <;> simp [hlen] <;> omega

def phiFast6 (pt : List Lvm.FE2) : Lvm.FE2 :=
  if pt.length == 43 && fast2LOk6 then
    evalPaired2L plainKeys6 phiPlainNoGK6 phiPlainGK6 plainPlan2L6 phiEven6 evenPlan2L6 phiOdd6 diagGroups6 pt
  else if pt.length == 43 && pairedOk6 then
    evalPaired phiPlainTable6 phiEven6 phiOdd6 pt + phiDiagValue6 pt
  else phiP6.eval8 pt

theorem phiFast6_eq : phiFast6 = phiP6.eval := by
  funext pt
  unfold phiFast6
  split
  · rename_i h
    simp only [fast2LOk6, pairedOk6, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hlen, ⟨⟨⟨⟨⟨hEvOk, hOdOk⟩, hPok⟩, hPgk⟩, hPgl⟩, hP2L⟩, hEv2L⟩ := h
    rw [phiPlainNoGK6, phiPlainGK6,
      evalPaired2L_eq plainKeys6 phiPlainTable6 plainPlan2L6 phiEven6 evenPlan2L6 phiOdd6 diagGroups6 pt
      hlen hPok hPgk hPgl hP2L hEvOk hEv2L,
      evalPaired_eq _ _ _ hEvOk hOdOk,
      show (diagGroups6.map fun g => g.val (eqAtF (pt.take 2)) ((pt.drop 2).take 20) (pt.drop 22)
        (kerF (((pt.drop 2).take 20).drop 11)) (kerF ((pt.drop 22).drop 11))).sum = phiDiagValue6 pt from rfl,
      phiDiagValue6_eq _ hlen]
    simpa only [PT.eval8_eq, phiP6, phiPair6] using
      (eval8_addPhi phiPair6 phiDiagEntries6 pt hlen).symm
  · split
    · rename_i _ h
      have hp : pt.length = 43 ∧ twinOK false phiEven6 = true ∧ twinOK true phiOdd6 = true := by
        simpa [pairedOk6] using h
      rw [evalPaired_eq _ _ _ hp.2.1 hp.2.2, phiDiagValue6_eq _ hp.1]
      simpa only [PT.eval8_eq, phiP6, phiPair6] using
        (eval8_addPhi phiPair6 phiDiagEntries6 pt hp.1).symm
    · exact PT.eval8_eq _ _

/-- **Single-pass `γ`-weighted `Φ_Q` evaluator**: computes `Φ_Q([0,0]++rxy) + γ·Φ_Q([1,0]++rxy) + γ²·(Φ_Q([0,1]++rxy) + Φ_Q([1,1]++rxy))`
in ONE unchanged `evalPaired2LFa` pass using `at4 = #[1, γ, γ², γ²]`, eliminating `vs` (`E(4) = 64 B`) and `κ` (`2 × G(1)`)! -/
def phiFast6G (γ : Lvm.FE2) (rxy : List Lvm.FE2) : Lvm.FE2 :=
  if rxy.length == 41 && fast2LOk6 then
    let g2 := mulE γ γ
    let at4 : Array Lvm.FE2 := #[1, γ, g2, g2]
    evalPaired2LFa plainKeys6 phiPlainNoGK6 phiPlainGK6 plainPlan2L6 phiEven6 evenPlan2L6 phiOdd6 diagGroups6
      (fun o => if h : o < 4 then at4[o] else at4.getD (o % 4) 0) rxy
  else
    phiFast6 ([0, 0] ++ rxy) + γ * phiFast6 ([1, 0] ++ rxy) +
      (γ * γ) * (phiFast6 ([0, 1] ++ rxy) + phiFast6 ([1, 1] ++ rxy))

private theorem faG_lin (γ : Lvm.FE2) (o : ℕ) :
    (let at4 : Array Lvm.FE2 := #[1, γ, γ * γ, γ * γ]
     if h : o < 4 then at4[o] else at4.getD (o % 4) 0) =
      1 * eqAtF ([0, 0] : List Lvm.FE2) o + γ * eqAtF ([1, 0] : List Lvm.FE2) o +
      (γ * γ) * eqAtF ([0, 1] : List Lvm.FE2) o + (γ * γ) * eqAtF ([1, 1] : List Lvm.FE2) o := by
  have hmod : o % 4 < 4 := Nat.mod_lt o (by decide)
  have heq : ∀ (a0 a1 : Lvm.FE2), eqAtF [a0, a1] o = eqAtF [a0, a1] (o % 4) := fun a0 a1 => by
    simpa using eqAtF_mod [a0, a1] o
  rw [heq 0 0, heq 1 0, heq 0 1, heq 1 1]
  have hlhs : (let at4 : Array Lvm.FE2 := #[1, γ, γ * γ, γ * γ]
      if h : o < 4 then at4[o] else at4.getD (o % 4) 0) =
      (#[1, γ, γ * γ, γ * γ] : Array Lvm.FE2).getD (o % 4) 0 := by
    dsimp only
    split_ifs with h
    · rw [Nat.mod_eq_of_lt h]; simp [Array.getD, h]
    · rfl
  rw [hlhs]
  have h2 : (1 : Lvm.FE2) + 1 = 0 := by decide
  set r := o % 4
  interval_cases r <;> simp [eqAtF_succ, eqAtF_nil, h2]

theorem phiFast6G_eq (γ : Lvm.FE2) (rxy : List Lvm.FE2) :
    phiFast6G γ rxy =
      phiFast6 ([0, 0] ++ rxy) + γ * phiFast6 ([1, 0] ++ rxy) +
        (γ * γ) * (phiFast6 ([0, 1] ++ rxy) + phiFast6 ([1, 1] ++ rxy)) := by
  unfold phiFast6G
  split
  · rename_i h
    simp only [fast2LOk6, pairedOk6, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hlen, ⟨⟨⟨⟨⟨hEvOk, hOdOk⟩, hPok⟩, hPgk⟩, hPgl⟩, hP2L⟩, hEv2L⟩ := h
    have hm2 : mulE γ γ = γ * γ := mulE_eq γ γ
    simp only [hm2]
    have hfast : ∀ a0 a1 : Lvm.FE2,
        phiFast6 ([a0, a1] ++ rxy) =
          (phiPlainTable6.ents.map (qv (eqAtF [a0, a1]) (eqAtF (rxy.take 20)) (eqAtF (rxy.drop 20)))).sum +
          ((phiEven6.ents.flatMap (expandTwins false)).map (qv (eqAtF [a0, a1]) (eqAtF (rxy.take 20)) (eqAtF (rxy.drop 20)))).sum +
          ((phiOdd6.ents.flatMap (expandTwins true)).map (qv (eqAtF [a0, a1]) (eqAtF (rxy.take 20)) (eqAtF (rxy.drop 20)))).sum +
          ((diagGroups6.flatMap DiagGroup.ents).map (qv (eqAtF [a0, a1]) (eqAtF (rxy.take 20)) (eqAtF (rxy.drop 20)))).sum := by
      intro a0 a1
      have hlen43 : ([a0, a1] ++ rxy).length = 43 := by simp [hlen]
      have hcond : (([a0, a1] ++ rxy).length == 43 && fast2LOk6) = true := by
        simp [fast2LOk6, pairedOk6, hEvOk, hOdOk, hPok, hPgk, hPgl, hP2L, hEv2L, hlen]
      unfold phiFast6
      rw [ite_eq_left hcond, phiPlainNoGK6, phiPlainGK6,
        evalPaired2L_eq plainKeys6 phiPlainTable6 plainPlan2L6 phiEven6 evenPlan2L6 phiOdd6 diagGroups6
          ([a0, a1] ++ rxy) hlen43 hPok hPgk hPgl hP2L hEvOk hEv2L]
      have hdiag := phiDiagValue6_eq ([a0, a1] ++ rxy) hlen43
      unfold evalPaired
      rw [ite_eq_left hlen43]
      dsimp only
      have ht2 : ([a0, a1] ++ rxy).take 2 = [a0, a1] := rfl
      have hd2 : ([a0, a1] ++ rxy).drop 2 = rxy := rfl
      have hd22 : ([a0, a1] ++ rxy).drop 22 = rxy.drop 20 := by
        rw [show (22 : ℕ) = 2 + 20 from rfl, ← List.drop_drop, hd2]
      have hP8 : phiPlainTable6.eval8 ([a0, a1] ++ rxy) =
          (phiPlainTable6.ents.map (qv (eqAtF (([a0, a1] ++ rxy).take 2))
            (eqAtF ((([a0, a1] ++ rxy).drop 2).take 20)) (eqAtF (([a0, a1] ++ rxy).drop 22)))).sum := by
        rw [PT.eval8_eq]
        unfold PT.eval
        rw [ite_eq_left hlen43]; dsimp only
        exact evalW_eq phiPlainTable6 hPok ([a0, a1] ++ rxy) hlen43 _ _ _ _
          (fun o => by split <;> simp)
          (fun x => by rw [SEq.atI_eq, mkSEqF_eq, mkSEq_at])
          (fun c => by rw [SEq.atI_eq, mkSEqF_eq, mkSEq_at])
          (fun y => by rw [SEq.atI_eq, mkSEqF_eq, mkSEq_at])
          _ _ _ _ _ rfl
          (by show kerF ((([a0, a1] ++ rxy).drop 22).tail.take 11) = kerF ((([a0, a1] ++ rxy).drop 22).take 12).tail
              cases ([a0, a1] ++ rxy).drop 22 <;> simp)
          rfl rfl rfl
      rw [hP8, ht2, hd2, hd22]
      have hm20 : (rxy.take 20).length = 20 := by simp [hlen]
      have hb21 : (rxy.drop 20).length = 21 := by simp [hlen]
      have hfc : cubeAt [a0, a1] (kerF [a0, a1]) = eqAtF [a0, a1] := funext (cubeAt_ker _)
      rw [hfc, evalTwin_eq false phiEven6 hEvOk _ _ _ hm20 hb21,
        evalTwin_eq true phiOdd6 hOdOk _ _ _ hm20 hb21]
      have hdg' : (diagGroups6.map fun g => g.val (eqAtF [a0, a1]) (rxy.take 20) (rxy.drop 20)
            (kerF ((rxy.take 20).drop 11)) (kerF ((rxy.drop 20).drop 11))).sum =
          ((diagGroups6.flatMap DiagGroup.ents).map (qv (eqAtF [a0, a1]) (eqAtF (rxy.take 20)) (eqAtF (rxy.drop 20)))).sum := by
        simpa only [phiDiagValue6, phiDiagEntries6, ht2, hd2, hd22] using hdiag
      rw [hdg']
    rw [phiPlainNoGK6, phiPlainGK6,
      evalPaired2LFa_eq_sum plainKeys6 phiPlainTable6 plainPlan2L6 phiEven6 evenPlan2L6 phiOdd6 diagGroups6 _ rxy
        hlen hPok hPgk hPgl hP2L hEvOk hEv2L hOdOk diagGroups6_bounds]
    rw [hfast 0 0, hfast 1 0, hfast 0 1, hfast 1 1]
    have h1 := qv_sum_lin4 phiPlainTable6.ents (eqAtF (rxy.take 20)) (eqAtF (rxy.drop 20))
      1 γ (γ * γ) (γ * γ) _ _ _ _ _ (faG_lin γ)
    have h2 := qv_sum_lin4 (phiEven6.ents.flatMap (expandTwins false)) (eqAtF (rxy.take 20)) (eqAtF (rxy.drop 20))
      1 γ (γ * γ) (γ * γ) _ _ _ _ _ (faG_lin γ)
    have h3 := qv_sum_lin4 (phiOdd6.ents.flatMap (expandTwins true)) (eqAtF (rxy.take 20)) (eqAtF (rxy.drop 20))
      1 γ (γ * γ) (γ * γ) _ _ _ _ _ (faG_lin γ)
    have h4 := qv_sum_lin4 (diagGroups6.flatMap DiagGroup.ents) (eqAtF (rxy.take 20)) (eqAtF (rxy.drop 20))
      1 γ (γ * γ) (γ * γ) _ _ _ _ _ (faG_lin γ)
    rw [h1, h2, h3, h4]
    ring
  · rfl

end Lvm6.V
