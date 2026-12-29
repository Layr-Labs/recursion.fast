import LvmKeccakCandidate
import LvmLayoutStack
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Reduced
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Fintype.Card
import LvmEqLemmas
import LvmPolyLE
import LvmVCore
import LvmFieldFacts
import LvmProtoField
import LvmFieldKCorrect
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Vandermonde
import LvmKeccakRounds
import LvmClaims
import LvmLayoutArith
import LvmSpineKeccakZero
import LvmSpecRulesBasic

-- LvmKeccakGkr.lean
section
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/Keccak/Gkr.lean` (formal rev 40f877dc) as `LvmKeccakGkr` for lvm (WP-2).
/-
  LeanVM.Protocol.Keccak.Gkr
  The round-by-round soundness of the Keccak reduction `verifyKeccak`: a doom specification
  from "no candidate makes the table's output claims true" to "no candidate makes the column
  claims and slice claims the reduction leaves true", with the escape of every challenge.
-/

section
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/Keccak/SlotWeights.lean` (formal rev 40f877dc) as `LvmKeccakSlotWeights` for lvm (WP-2).
/-
  LeanVM.Protocol.Keccak.SlotWeights
  `keccakSlotWeights` and the fold of `keccakOpen` in closed form: the weight a claim puts on
  each (slot, slice), and its multilinear extension at the slot point.
-/
namespace LeanVM.Protocol.KeccakGkr
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Compile Finset
section
def rowsF (rows:Array (Array E)) (o z:ℕ):E:=(rows.getD o #[]).getD z 0
def Sized (rows:Array (Array E)):Prop:=rows.size=64 ∧ ∀ o < 64,(rows.getD o #[]).size=64
theorem modify_getD (rows:Array (Array E)) (i o:ℕ) (f:Array E→Array E) :
    (rows.modify i f).getD o #[]=if i=o∧o < rows.size then f (rows.getD o #[])
      else rows.getD o #[]:=by
  simp only [Array.getD_eq_getD_getElem?,Array.getElem?_modify]
  by_cases h1:i=o
  · subst h1
    by_cases h2:i < rows.size
    · simp [h2]
    · simp [h2]
  · simp [h1]
theorem modify_step {rows:Array (Array E)} (hs:Sized rows) (i z':ℕ) (x:E) :
    Sized (rows.modify i fun row ↦ row.setIfInBounds z' x) ∧
      ∀ o z,rowsF (rows.modify i fun row ↦ row.setIfInBounds z' x) o z =
        if i=o∧z'=z∧o < 64∧z < 64 then x else rowsF rows o z:=by
  refine ⟨⟨by simp [hs.1],fun o ho ↦ ?_⟩,fun o z ↦ ?_⟩
  · rw [modify_getD]
    split_ifs
    · rw [Array.size_setIfInBounds]; exact hs.2 o ho
    · exact hs.2 o ho
  · rw [rowsF,modify_getD,rowsF]
    by_cases h1:i=o∧o < rows.size
    · rw [ite_eq_left h1,setIfInBounds_getD]
      have ho:o < 64:=hs.1 ▸ h1.2
      rw [hs.2 o ho]
      by_cases h2:z'=z∧z' < 64
      · rw [ite_eq_left h2,ite_eq_left (show i=o∧z'=z∧o < 64∧z < 64 from
          ⟨h1.1,h2.1,ho,h2.1 ▸ h2.2⟩)]
      · rw [ite_eq_right h2,ite_eq_right (show ¬ (i=o∧z'=z∧o < 64∧z < 64) from
          fun h ↦ h2 ⟨h.2.1,h.2.1 ▸ h.2.2.2⟩)]
    · rw [ite_eq_right h1,ite_eq_right (show ¬ (i=o∧z'=z∧o < 64∧z < 64) from
        fun h ↦ h1 ⟨h.1,hs.1 ▸ h.2.2.1⟩)]
theorem inner_rows (rows0:Array (Array E)) (hs:Sized rows0) (b:ℕ) (V:ℕ→E)
    (hb:b + 25≤64) : ∀ J,J≤1600 →
      Sized ((List.range J).foldl (fun rows j ↦ rows.modify (b + j / 64)
        fun row ↦ row.setIfInBounds (j % 64) (V j)) rows0) ∧
      ∀ o z,rowsF ((List.range J).foldl (fun rows j ↦ rows.modify (b + j / 64)
        fun row ↦ row.setIfInBounds (j % 64) (V j)) rows0) o z =
        if b≤o∧o < b + 25∧z < 64∧64 * (o - b) + z < J then V (64 * (o - b) + z)
        else rowsF rows0 o z
  | 0,_ => ⟨hs,fun o z ↦ by simp⟩
  | J + 1,hJ => by
    obtain ⟨hs',hg⟩:=inner_rows rows0 hs b V hb J (by (clear * - hJ; omega))
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    obtain ⟨hs'',hg''⟩:=modify_step hs' (b + J / 64) (J % 64) (V J)
    refine ⟨hs'',fun o z ↦ ?_⟩
    rw [hg'',hg]
    by_cases h1:b + J / 64=o∧J % 64=z∧o < 64∧z < 64
    · rw [ite_eq_left h1,ite_eq_left (by (clear * - hb hJ h1; omega))]
      congr 1; (clear * - hb hJ h1; omega)
    · rw [ite_eq_right h1]
      by_cases h2:b≤o∧o < b + 25∧z < 64∧64 * (o - b) + z < J
      · rw [ite_eq_left h2,ite_eq_left (by (clear * - h2; omega))]
      · rw [ite_eq_right h2,ite_eq_right (by (clear * - hb h1 h2; omega))]
def slotW (segments w:List E) (first count o z:ℕ):E :=
  if 25 * first≤o∧o < 25 * (first + count)∧z < 64 then
    segments.getD (o / 25 - first) 0 * w.getD (64 * (o % 25) + z) 0 else 0
theorem outer_rows (segments w:List E) (first count:ℕ) (hfc:first + count≤2) :
    ∀ S,S≤count →
      Sized ((List.range S).foldl (fun rows segment ↦ (List.range keccakBits).foldl (fun rows j ↦
        rows.modify (25 * (first + segment) + j / 64) fun row ↦
          row.setIfInBounds (j % 64) (segments.getD segment 0 * w.toArray.getD j 0)) rows)
        (Array.replicate 64 (Array.replicate 64 0))) ∧
      ∀ o z,rowsF ((List.range S).foldl (fun rows segment ↦ (List.range keccakBits).foldl
        (fun rows j ↦ rows.modify (25 * (first + segment) + j / 64) fun row ↦
          row.setIfInBounds (j % 64) (segments.getD segment 0 * w.toArray.getD j 0)) rows)
        (Array.replicate 64 (Array.replicate 64 0))) o z=slotW segments w first S o z
  | 0,_ => by
    refine ⟨⟨by simp,fun o ho ↦ ?_⟩,fun o z ↦ ?_⟩
    · simp [Array.getD_eq_getD_getElem?,ho]
    · simp only [List.range_zero,List.foldl_nil,rowsF,slotW]
      rw [ite_eq_right (by (clear * -; first | decide | (simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]; done) | ring1 | omega))]
      simp only [Array.getD_eq_getD_getElem?,Array.getElem?_replicate]
      by_cases h:o < 64
      · by_cases h':z < 64 <;> simp [h,h']
      · simp [h]
  | S + 1,hS => by
    obtain ⟨hs,hg⟩:=outer_rows segments w first count hfc S (by (clear * - hS; omega))
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    obtain ⟨hs',hg'⟩:=inner_rows _ hs (25 * (first + S))
      (fun j ↦ segments.getD S 0 * w.toArray.getD j 0) (by (clear * - hfc hS; omega)) keccakBits le_rfl
    have hk:keccakBits=1600:=rfl
    refine ⟨hs',fun o z ↦ ?_⟩
    rw [hg',hg,slotW,slotW]
    by_cases h1:25 * (first + S)≤o∧o < 25 * (first + S) + 25∧z < 64 ∧
        64 * (o - 25 * (first + S)) + z < keccakBits
    · rw [ite_eq_left h1,ite_eq_left (by (clear * - h1; omega)),array_getD_toArray]
      have e1:o / 25 - first=S:=by (clear * - hfc hS h1; omega)
      have e2:o % 25=o - 25 * (first + S):=by (clear * - hk h1 e1; omega)
      rw [e1,e2]
    · rw [ite_eq_right h1]
      by_cases h2:25 * first≤o∧o < 25 * (first + S)∧z < 64
      · rw [ite_eq_left h2,ite_eq_left (by (clear * - h2; omega))]
      · rw [ite_eq_right h2,ite_eq_right (by (clear * - hk h1 h2; omega))]
theorem qkeccakSlotBits_eq:qkeccakSlotBits=6:=by decide
theorem toListRows_getD (A:Array (Array E)) {o:ℕ} (ho:o < A.size) (z:ℕ) :
    ((A.toList.map Array.toList).getD o []).getD z 0=(A.getD o #[]).getD z 0:=by
  simp [List.getD_eq_getElem?_getD,Array.getD_eq_getD_getElem?,ho]
theorem toListRows_row (A:Array (Array E)) {o:ℕ} (ho:o < A.size) :
    (A.toList.map Array.toList).getD o []=(A.getD o #[]).toList:=by
  simp [List.getD_eq_getElem?_getD,Array.getD_eq_getD_getElem?,ho]
theorem mapRange_getD (f:ℕ→List E) {n i:ℕ} (hi:i < n) :
    ((List.range n).map f).getD i []=f i:=by
  rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hi]; rfl
theorem slotWeights_getD (logSteps:ℕ) (claim:KeccakClaim) (first count:ℕ)
    (hfc:first + count≤2) {o z:ℕ} (ho:o < 64) :
    ((keccakSlotWeights logSteps claim first count).getD o []).getD z 0 =
      slotW (eqKernel (claim.point.drop (logSteps - 4))) claim.weights first count o z:=by
  obtain ⟨hs,hg⟩:=outer_rows (eqKernel (claim.point.drop (logSteps - 4))) claim.weights
    first count hfc count le_rfl
  rw [← hg o z,rowsF]
  unfold keccakSlotWeights
  simp only [qkeccakSlotBits_eq,show (2:ℕ) ^ 6=64 from rfl]
  exact toListRows_getD _ (by rw [hs.1]; exact ho) z
theorem slotWeights_length (logSteps:ℕ) (claim:KeccakClaim) (first count:ℕ)
    (hfc:first + count≤2):(keccakSlotWeights logSteps claim first count).length=64:=by
  obtain ⟨hs,-⟩:=outer_rows (eqKernel (claim.point.drop (logSteps - 4))) claim.weights
    first count hfc count le_rfl
  unfold keccakSlotWeights
  simp only [qkeccakSlotBits_eq,show (2:ℕ) ^ 6=64 from rfl,List.length_map,
    Array.length_toList]
  exact hs.1
theorem slotWeights_row_length (logSteps:ℕ) (claim:KeccakClaim) (first count:ℕ)
    (hfc:first + count≤2) {o:ℕ} (ho:o < 64) :
    ((keccakSlotWeights logSteps claim first count).getD o []).length=64:=by
  obtain ⟨hs,-⟩:=outer_rows (eqKernel (claim.point.drop (logSteps - 4))) claim.weights
    first count hfc count le_rfl
  unfold keccakSlotWeights
  simp only [qkeccakSlotBits_eq,show (2:ℕ) ^ 6=64 from rfl]
  rw [toListRows_row _ (by rw [hs.1]; exact ho),Array.length_toList]
  exact hs.2 o ho
def foldAll (slot:List E) (rows:List (List E)):List (List E) :=
  slot.foldl (fun rows challenge ↦
    (List.range (rows.length / 2)).map fun i ↦
      List.zipWith (fun lo hi ↦ lo + challenge * (lo + hi)) (rows.getD (2 * i) [])
        (rows.getD (2 * i + 1) [])) rows
theorem zipWith_getD (f:E→E→E) (l₁ l₂:List E) {z:ℕ} (h₁:z < l₁.length)
    (h₂:z < l₂.length):(List.zipWith f l₁ l₂).getD z 0=f (l₁.getD z 0) (l₂.getD z 0):=by
  simp [List.getD_eq_getElem?_getD,List.getElem?_zipWith,List.getElem?_eq_getElem h₁,
    List.getElem?_eq_getElem h₂]
theorem foldAll_eq : ∀ (pt:List E) (rows:List (List E)),rows.length=2 ^ pt.length →
    (∀ o < rows.length,(rows.getD o []).length=64) →
    (foldAll pt rows).length=1∧((foldAll pt rows).headD []).length=64 ∧
      ∀ z < 64,((foldAll pt rows).headD []).getD z 0 =
        ∑ o∈range (2 ^ pt.length),eqAt pt o * (rows.getD o []).getD z 0
  | [],rows,hl,hr => by
    rcases rows with _ | ⟨r,_ | ⟨r',rs⟩⟩
    · simp at hl
    · exact ⟨rfl,hr 0 (by simp),fun z _ ↦ by simp [foldAll]⟩
    · simp at hl
  | c :: pt,rows,hl,hr => by
    have step:foldAll (c :: pt) rows=foldAll pt ((List.range (rows.length / 2)).map fun i ↦
        List.zipWith (fun lo hi ↦ lo + c * (lo + hi)) (rows.getD (2 * i) [])
          (rows.getD (2 * i + 1) [])):=rfl
    have hl':rows.length / 2=2 ^ pt.length:=by
      rw [hl,List.length_cons,pow_succ]; (clear * -; first | decide | (simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]; done) | ring1 | omega)
    have hrow : ∀ i < rows.length / 2,((List.range (rows.length / 2)).map fun i ↦
        List.zipWith (fun lo hi ↦ lo + c * (lo + hi)) (rows.getD (2 * i) [])
          (rows.getD (2 * i + 1) [])).getD i [] =
        List.zipWith (fun lo hi ↦ lo + c * (lo + hi)) (rows.getD (2 * i) [])
          (rows.getD (2 * i + 1) []):=by
      intro i hi
      exact mapRange_getD _ hi
    obtain ⟨h1,h2,h3⟩:=foldAll_eq pt ((List.range (rows.length / 2)).map fun i ↦
        List.zipWith (fun lo hi ↦ lo + c * (lo + hi)) (rows.getD (2 * i) [])
          (rows.getD (2 * i + 1) [])) (by rw [List.length_map,List.length_range,hl'])
      (fun i hi ↦ by
        have hi2:i < rows.length / 2:=by simpa using hi
        rw [hrow i hi2,List.length_zipWith,hr _ (by (clear * - hl hl' hi2; omega)),hr _ (by (clear * - hl hl' hi2; omega)),min_self])
    rw [step]
    refine ⟨h1,h2,fun z hz ↦ ?_⟩
    rw [h3 z hz,List.length_cons,sum_cube_succ]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi':=Finset.mem_range.1 hi
    rw [← hl'] at hi'
    rw [hrow i (by omega),zipWith_getD _ _ _ (by rw [hr _ (by (clear * - hl hl' hi'; omega))]; exact hz)
      (by rw [hr _ (by (clear * - hl hl' hi'; omega))]; exact hz),eqAt_cons,eqAt_cons]
    have e1:2 * i % 2=0:=by (clear * -; first | decide | (simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]; done) | ring1 | omega)
    have e2:(2 * i + 1) % 2=1:=by (clear * - e1; omega)
    have e3:2 * i / 2=i:=by (clear * - e1; omega)
    have e4:(2 * i + 1) / 2=i:=by (clear * - e1 e2; omega)
    simp only [e1,e2,e3,e4,ite_true,zero_ne_one,ite_false]
    ring
theorem keccakOpen_eq (logSteps:ℕ) (claim:KeccakClaim) (first count:ℕ) (value:E) :
    keccakOpen logSteps claim first count value =
      sumcheck value 3 (List.replicate qkeccakSlotBits none) >>= fun x ↦
        VerifierProgram.ret (x.1,(foldAll x.1 (keccakSlotWeights logSteps claim first
            count)).headD [],
          x.2):=rfl
end
end LeanVM.Protocol.KeccakGkr
end
section
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/Keccak/Start.lean` (formal rev 40f877dc) as `LvmKeccakStart` for lvm (WP-2).
/-
  LeanVM.Protocol.Keccak.Start
  The start of `verifyKeccak`: the segment and lane challenges, the committed middle-state value,
  and the first claim, a random combination of the fifty lane claims of the two segments.
-/
/-!
# The first claim
`verify_keccak` (`crates/verifier/src/keccak.rs:247-263`) draws the segment challenge `r_seg` and
five lane challenges, reads `committed` and forms the first claim at the point `(r_pack, r_seg)`
with instance weights `eq(r_low, ·)` and position weights `eq(r_lane, ℓ)·x^z` (`firstClaim`). On a
candidate (`firstClaim_true`), the claim's sum is
  `Σ_m eq(r_seg, m) Σ_ℓ eq(r_lane, ℓ) · stepMle inst (lane ℓ of segment m's output)`,
a random combination of the fifty lane claims of the two segments (`doc/leanvm`
§`keccak:segments`, "The first claim"). The candidate is alive after `committed` when that value
opens the committed middle state (`OpenTrue`) and the first claim holds; before, when the
mismatch table `startDelta` (the fifty differences between the lanes' claimed and true values)
has a zero extension at the challenges drawn (`ZeroOn`). `startSpec`: the six challenges escape
at `L₀/|E|` each.
`sum_split`: the claims' (pack, segment) and instance sums are a sum over the steps with the
equality weights of `(r_low, r_pack)`, the reading of every claim on the committed states.
-/
namespace LeanVM.Protocol.KeccakGkr
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front Finset
open scoped ENNReal
section
theorem sum_split {P:ℕ} {a b seg:List E} (ha:a.length=4) (hb:b.length=P)
    (G:ℕ→ℕ→E) :
    ∑ z∈range (2 ^ (P + 1)),eqAt (b ++ seg) z *
        ∑ i∈range 16,eqAt a i * G (z / 2 ^ P) (i + 16 * (z % 2 ^ P)) =
      ∑ m∈range 2,eqAt seg m * ∑ x∈range (2 ^ (P + 4)),eqAt (a ++ b) x * G m x:=by
  rw [pow_succ,mul_comm (2 ^ P) 2,sum_range_mul 2 (2 ^ P)]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm':=Finset.mem_range.1 hm
  rw [show 2 ^ (P + 4)=2 ^ P * 16 by rw [pow_add]; rfl,sum_range_mul (2 ^ P) 16,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  have hy':=Finset.mem_range.1 hy
  have hd:(2 ^ P * m + y) / 2 ^ P=m:=by
    rw [Nat.add_comm,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt hy',zero_add]
  have hmod:(2 ^ P * m + y) % 2 ^ P=y:=by
    rw [Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hy']
  rw [eqAt_append,hb,hd,eqAt_mod b,hb,hmod,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi':=Finset.mem_range.1 hi
  have e1:(16 * y + i) / 2 ^ 4=y:=by (clear * - hmod hi'; omega)
  have e2:(16 * y + i) % 2 ^ 4=i:=by (clear * - hmod e1; omega)
  rw [eqAt_append a b (16 * y + i),ha,e1,eqAt_mod a (16 * y + i),ha,e2,
    show i + 16 * y=16 * y + i by ring]
  ring
def firstWeights (lanesPt:List E):List E :=
  (List.range keccakBits).map fun j ↦ (eqKernel lanesPt).getD (j / 64) 0 * eOfNat (2 ^ (j % 64))
def firstClaim (inst segment lanesPt output:List E) (committed:E):KeccakClaim :=
  ⟨committed + (eqKernel segment).getD (keccakSegments - 1) 0 *
      dot ((eqKernel lanesPt).take 25) output,
    eqKernel (inst.take 4),inst.drop 4 ++ segment,firstWeights lanesPt⟩
theorem firstClaim_mu (inst segment lanesPt output:List E) (committed:E) :
    (firstClaim inst segment lanesPt output committed).mu=eqKernel (inst.take 4):=by
  simp only [firstClaim]
theorem firstClaim_point (inst segment lanesPt output:List E) (committed:E) :
    (firstClaim inst segment lanesPt output committed).point=inst.drop 4 ++ segment:=by
  simp only [firstClaim]
theorem firstClaim_weights (inst segment lanesPt output:List E) (committed:E) :
    (firstClaim inst segment lanesPt output committed).weights=firstWeights lanesPt:=by
  simp only [firstClaim]
theorem firstWeights_length (lanesPt:List E):(firstWeights lanesPt).length=1600:=by
  rw [firstWeights,List.length_map,List.length_range]; rfl
theorem firstClaim_shape {P:ℕ} {inst segment lanesPt output:List E} (committed:E)
    (hi:inst.length=P + 4) (hs:segment.length=1) :
    ClaimShape P (firstClaim inst segment lanesPt output committed):=by
  refine ⟨?_,?_,?_⟩
  · rw [firstClaim_mu,eqKernel_length,List.length_take,hi,min_eq_left (by (clear * -; first | decide | (simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]; done) | ring1 | omega))]; rfl
  · rw [firstClaim_point,List.length_append,List.length_drop,hi,hs]; (clear * -; first | decide | (simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]; done) | ring1 | omega)
  · rw [firstClaim_weights]; exact firstWeights_length lanesPt
theorem sum_firstWeights {lanesPt:List E} (hl:lanesPt.length=5) (a:KeccakState) :
    ∑ j∈range 1600,(firstWeights lanesPt).getD j 0 * bitE (sbit a j) =
      ∑ l∈range 25,eqAt lanesPt l * ofK (laneWord a l):=by
  rw [show 1600=25 * 64 from rfl,sum_range_mul]
  refine Finset.sum_congr rfl fun l hl' ↦ ?_
  have hl'':=Finset.mem_range.1 hl'
  rw [laneWord,ofK_ofLane,Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hz':=Finset.mem_range.1 hz
  have hj:64 * l + z < 1600:=by (clear * - hl'' hz'; omega)
  rw [firstWeights,List.getD_eq_getElem?_getD,List.getElem?_map,
    List.getElem?_range (by simpa [keccakBits] using hj)]
  simp only [Option.map_some,Option.getD_some]
  have e1:(64 * l + z) / 64=l:=by (clear * - hz'; omega)
  have e2:(64 * l + z) % 64=z:=by (clear * - e1; omega)
  rw [e1,e2,eqKernel_getD,hl,ite_eq_left (by (clear * - hl'' e1; omega)),sbit_lane a l hz']
  ring
variable (h:ℕ)
def midMle (col:ℕ→K) (inst:List E) (l:ℕ):E:=stepMle h inst (fun x ↦ col (x + 2 ^ h * (25 + l)))
theorem add_eq_zero_iff_E {a b:E}:a + b=0↔a=b:=by
  rw [add_eq_zero_iff_eq_neg,CharTwo.neg_eq]
def OpenTrue (col:ℕ→K) (inst segment lanesPt:List E) (committed:E):Prop :=
  committed=eqAt segment 0 * ∑ l∈range 25,eqAt lanesPt l * midMle h col inst l
end
section
def firstClaimS (sh:Shape) (inst segment lanesPt output:List E) (committed:E):KeccakClaim :=
  ⟨committed + (eqKernel segment).getD (sh.segments - 1) 0 *
      dot ((eqKernel lanesPt).take 25) output,
    eqKernel (inst.take 4),inst.drop 4 ++ segment,firstWeights lanesPt⟩
theorem logSteps_ge {sh:Shape} (P:ℕ):P + 4≤sh.logSteps P:=by
  unfold Shape.logSteps; split_ifs <;> omega
theorem sum_low_split (a b:List E) (ha:a.length=4) (H:ℕ→E) :
    ∑ z∈range (2 ^ b.length),eqAt b z * ∑ i∈range 16,eqAt a i * H (i + 16 * z) =
      ∑ x∈range (2 ^ (b.length + 4)),eqAt (a ++ b) x * H x:=by
  rw [show 2 ^ (b.length + 4)=2 ^ b.length * 16 by rw [pow_add]; rfl,
    sum_range_mul (2 ^ b.length) 16]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi':=Finset.mem_range.1 hi
  have e1:(16 * y + i) / 2 ^ 4=y:=by (clear * - hi'; omega)
  have e2:(16 * y + i) % 2 ^ 4=i:=by (clear * - e1; omega)
  rw [eqAt_append a b (16 * y + i),ha,e1,eqAt_mod a (16 * y + i),ha,e2,
    show i + 16 * y=16 * y + i by ring]
  ring
theorem firstClaimS_shape {sh:Shape} (hsh:sh.Ok) {P:ℕ} {inst segment lanesPt output:List E}
    (committed:E) (hi:inst.length=sh.logSteps P) (hs:segment.length=sh.segBits) :
    ClaimShape P (firstClaimS sh inst segment lanesPt output committed):=by
  have h4:=logSteps_ge (sh:=sh) P
  have hw:(firstClaimS sh inst segment lanesPt output committed).weights=firstWeights lanesPt:=by
    simp only [firstClaimS]
  refine ⟨?_,?_,by rw [hw]; exact firstWeights_length lanesPt⟩
  · have hmu:(firstClaimS sh inst segment lanesPt output committed).mu =
        eqKernel (inst.take 4):=rfl
    rw [hmu,eqKernel_length,List.length_take,hi,min_eq_left (by (clear * - hi h4; omega))]; rfl
  · have hpt:(firstClaimS sh inst segment lanesPt output committed).point =
        inst.drop 4 ++ segment:=rfl
    rw [hpt,List.length_append,List.length_drop,hs,hi,Shape.segBits_of_ok hsh,Shape.logSteps]
    rcases hsh.1 with h | h <;> simp [h]
theorem firstClaimS_sum {sh:Shape} (hsh:sh.Ok) (P:ℕ) (I:ℕ→ℕ→KeccakState)
    {inst segment lanesPt:List E} (hi:inst.length=sh.logSteps P)
    (hs:segment.length=sh.segBits) (hl:lanesPt.length=5) (output:List E) (committed:E) :
    claimSum (statesOfS sh P I 0) P (firstClaimS sh inst segment lanesPt output committed).point
        (firstClaimS sh inst segment lanesPt output committed).mu
        (firstClaimS sh inst segment lanesPt output committed).weights =
      ∑ m∈range sh.segments,eqAt segment m * ∑ l∈range 25,eqAt lanesPt l *
        stepMle (sh.logSteps P) inst (fun x ↦ laneWord (segStateS sh I m sh.depth x) l):=by
  have h4:=logSteps_ge (sh:=sh) P
  have ha:(inst.take 4).length=4:=by simp [hi]; (clear * - hi h4; omega)
  simp only [firstClaimS,claimSum,stAt]
  have hmu : ∀ i∈range 16,(eqKernel (inst.take 4)).getD i 0=eqAt (inst.take 4) i :=
    fun i hi' ↦ by
      rw [eqKernel_getD,ha,ite_eq_left (show i < 2 ^ 4 by
        have:=Finset.mem_range.1 hi'; simpa using this)]
  let G:ℕ→ℕ→E:=fun m x ↦ ∑ l∈range 25,eqAt lanesPt l *
    ofK (laneWord (segStateS sh I (sh.seg m) (sh.depth - 0) (sh.step P m x)) l)
  have e : ∀ z,∑ i∈range 16,(eqKernel (inst.take 4)).getD i 0 * ∑ j∈range 1600,
      (firstWeights lanesPt).getD j 0 * bitE (statesOfS sh P I 0 (z / 2 ^ P) (i + 16 * (z % 2 ^ P)) j) =
      ∑ i∈range 16,eqAt (inst.take 4) i * G (z / 2 ^ P) (i + 16 * (z % 2 ^ P)):=by
    intro z
    refine Finset.sum_congr rfl fun i hi' ↦ ?_
    rw [hmu i hi']
    exact congrArg _ (sum_firstWeights hl _)
  simp only [e]
  rcases hsh.1 with h1 | h2
  · have hs0:segment=[]:=List.eq_nil_of_length_eq_zero (by
      rw [hs,Shape.segBits_of_ok hsh,h1])
    subst hs0
    have hb:(inst.drop 4).length=P + 1:=by simp [hi,Shape.logSteps,h1]
    have hlog:sh.logSteps P=P + 1 + 4:=by simp [Shape.logSteps,h1]
    let H:ℕ→E:=fun x ↦ ∑ l∈range 25,eqAt lanesPt l *
      ofK (laneWord (segStateS sh I 0 sh.depth x) l)
    have hG : ∀ z i,G (z / 2 ^ P) (i + 16 * (z % 2 ^ P))=H (i + 16 * z):=by
      intro z i
      have hz:=Nat.mod_add_div z (2 ^ P)
      have hx:i + 16 * (z % 2 ^ P) + 2 ^ (P + 4) * (z / 2 ^ P)=i + 16 * z:=by
        calc i + 16 * (z % 2 ^ P) + 2 ^ (P + 4) * (z / 2 ^ P)
            = i + 16 * (z % 2 ^ P + 2 ^ P * (z / 2 ^ P)):=by rw [pow_add]; ring
          _=i + 16 * z:=by rw [hz]
      simp only [G,H,Shape.seg,Shape.step,h1,if_true,Nat.sub_zero,hx]
    simp only [hG]
    have hsplit:=sum_low_split (inst.take 4) (inst.drop 4) ha H
    rw [hb] at hsplit
    rw [List.append_nil,hsplit,List.take_append_drop,h1,Finset.sum_range_one,eqAt_nil,one_mul,
      hlog]
    simp only [H,stepMle,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
  · have hb:(inst.drop 4).length=P:=by simp [hi,Shape.logSteps,h2]
    have hlog:sh.logSteps P=P + 4:=by simp [Shape.logSteps,h2]
    rw [sum_split ha hb G,List.take_append_drop,h2]
    refine Finset.sum_congr rfl fun m _ ↦ congrArg _ ?_
    have hG : ∀ x,G m x = ∑ l∈range 25,eqAt lanesPt l *
        ofK (laneWord (segStateS sh I m sh.depth x) l):=fun x ↦ by
      simp only [G,Shape.seg,Shape.step,h2,Nat.sub_zero]; rfl
    simp only [hG,hlog,stepMle,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
def OpenTrueS (sh:Shape) (h:ℕ) (I:ℕ→ℕ→KeccakState) (inst segment lanesPt:List E)
    (committed:E):Prop :=
  committed=if sh.segments=1 then 0 else
    eqAt segment 0 * ∑ l∈range 25,eqAt lanesPt l * stepMle h inst (fun x ↦ laneWord (I 1 x) l)
def outClaimsTrueMidS (sh:Shape) (h:ℕ) (I:ℕ→ℕ→KeccakState) (inst output:List E) :
    Prop :=
  ∀ l < 25,stepMle h inst (fun x ↦ laneWord (segStateS sh I (sh.segments - 1) sh.depth x) l) =
    output.getD l 0
def midAgreeS (sh:Shape) (h:ℕ) (I:ℕ→ℕ→KeccakState) (inst:List E):Prop :=
  sh.segments=2 → ∀ l < 25,
    stepMle h inst (fun x ↦ laneWord (segStateS sh I 0 sh.depth x) l) =
      stepMle h inst (fun x ↦ laneWord (I 1 x) l)
def startDeltaS (sh:Shape) (h:ℕ) (I:ℕ→ℕ→KeccakState) (inst output:List E) (u:ℕ) :
    E :=
  if u / sh.segments < 25 then
    stepMle h inst (fun x ↦ laneWord (segStateS sh I (u % sh.segments) sh.depth x)
        (u / sh.segments)) +
      (if u % sh.segments + 1=sh.segments then output.getD (u / sh.segments) 0
        else stepMle h inst (fun x ↦ laneWord (I (u % sh.segments + 1) x) (u / sh.segments)))
  else 0
theorem claims_of_zeroOnS {sh:Shape} (hsh:sh.Ok) (h:ℕ) (I:ℕ→ℕ→KeccakState)
    (inst output:List E) (hz:ZeroOn (startDeltaS sh h I inst output) [] (sh.segBits + 5)) :
    outClaimsTrueMidS sh h I inst output∧midAgreeS sh h I inst:=by
  rw [zeroOn_nil] at hz
  have hb : ∀ u,u < 2 ^ (sh.segments - 1 + 5)→u < 2 ^ (sh.segBits + 5):=fun u hu ↦ by
    rwa [Shape.segBits_of_ok hsh]
  refine ⟨fun l hl ↦ ?_,fun h2 l hl ↦ ?_⟩
  · rcases hsh.1 with h1 | h2
    · have:=hz l (hb l (by rw [h1]; exact lt_of_lt_of_le hl (by norm_num)))
      rw [startDeltaS,h1,Nat.div_one,Nat.mod_one,if_pos hl,if_pos rfl] at this
      rw [h1]
      exact add_eq_zero_iff_E.1 this
    · have:=hz (1 + 2 * l) (hb _ (by rw [h2]; exact lt_of_lt_of_le (by (clear * - hl; omega):1 + 2 * l < 64) (by norm_num)))
      have e1:(1 + 2 * l) / 2=l:=by (clear * -; first | decide | (simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]; done) | ring1 | omega)
      have e2:(1 + 2 * l) % 2=1:=by (clear * - e1; omega)
      rw [startDeltaS,h2,e1,e2,if_pos hl,if_pos rfl] at this
      rw [h2]
      exact add_eq_zero_iff_E.1 this
  · have hl2:2 * l < 2 ^ (sh.segBits + 5):=by
      rw [Shape.segBits_of_ok hsh,h2]
      exact lt_of_lt_of_le (by (clear * - hl; omega):2 * l < 64) (by norm_num)
    have:=hz (2 * l) hl2
    have e1:2 * l / 2=l:=by (clear * -; first | decide | (simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]; done) | ring1 | omega)
    have e2:2 * l % 2=0:=by (clear * - e1; omega)
    rw [startDeltaS,h2,e1,e2,if_pos hl,if_neg (by norm_num)] at this
    exact add_eq_zero_iff_E.1 this
theorem zeroOn_of_firstS {sh:Shape} (hsh:sh.Ok) (P:ℕ) (I:ℕ→ℕ→KeccakState)
    {inst segment lanesPt output:List E} (hi:inst.length=sh.logSteps P)
    (hs:segment.length=sh.segBits) (hl:lanesPt.length=5) (ho:output.length=25)
    (committed:E) (hopen:OpenTrueS sh (sh.logSteps P) I inst segment lanesPt committed)
    (htrue:ClaimTrue (statesOfS sh P I 0) P (firstClaimS sh inst segment lanesPt output committed)) :
    ZeroOn (startDeltaS sh (sh.logSteps P) I inst output) (segment ++ lanesPt) (sh.segBits + 5):=by
  have hsb:=Shape.segBits_of_ok hsh
  rw [zeroOn_full _ (by simp [hs,hl])]
  rw [ClaimTrue,firstClaimS_sum hsh P I hi hs hl] at htrue
  have hdot:dot ((eqKernel lanesPt).take 25) output =
      ∑ l∈range 25,eqAt lanesPt l * output.getD l 0:=by
    rw [dot_eq _ _ (by simp [eqKernel_length,hl,ho])]
    simp only [List.length_take,eqKernel_length,hl]
    refine Finset.sum_congr rfl fun l hl' ↦ ?_
    have hl'':=Finset.mem_range.1 hl'
    rw [List.getD_eq_getElem?_getD,List.getElem?_take,ite_eq_left (by omega),
      ← List.getD_eq_getElem?_getD,eqKernel_getD,hl,ite_eq_left (by (clear * - hl''; omega))]
  change committed + (eqKernel segment).getD (sh.segments - 1) 0 *
    dot ((eqKernel lanesPt).take 25) output=_ at htrue
  rw [hdot] at htrue
  rw [OpenTrueS] at hopen
  rcases hsh.1 with h1 | h2
  · have hs0:segment=[]:=List.eq_nil_of_length_eq_zero (by rw [hs,hsb,h1])
    subst hs0
    rw [if_pos h1] at hopen
    rw [h1,Finset.sum_range_one,eqAt_nil,one_mul,show 1 - 1=0 from rfl,eqKernel_getD,
      if_pos (by simp),eqAt_nil,one_mul,hopen,zero_add] at htrue
    rw [List.nil_append,hsb,h1,show 2 ^ (1 - 1 + 5)=25 + 7 by norm_num,Finset.sum_range_add]
    have hz : ∑ x∈range 7,eqAt lanesPt (25 + x) *
        startDeltaS sh (sh.logSteps P) I inst output (25 + x)=0 :=
      Finset.sum_eq_zero fun x _ ↦ by
        rw [startDeltaS,h1,Nat.div_one,if_neg (by (clear * -; first | decide | (simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]; done) | ring1 | omega)),mul_zero]
    rw [hz,add_zero]
    have hm : ∑ l∈range 25,eqAt lanesPt l * startDeltaS sh (sh.logSteps P) I inst output l =
        ∑ l∈range 25,eqAt lanesPt l *
          stepMle (sh.logSteps P) inst (fun x ↦ laneWord (segStateS sh I 0 sh.depth x) l) +
        ∑ l∈range 25,eqAt lanesPt l * output.getD l 0:=by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l hl' ↦ ?_
      have hl'':=Finset.mem_range.1 hl'
      rw [startDeltaS,h1,Nat.div_one,Nat.mod_one,if_pos hl'',if_pos rfl,mul_add]
    rw [hm]
    linear_combination (-1:E) * htrue +
      (CharTwo.two_eq_zero (R:=E)) * ∑ l∈range 25,eqAt lanesPt l * output.getD l 0
  · rw [if_neg (by (clear * - h2; omega))] at hopen
    have hseg:(eqKernel segment).getD (sh.segments - 1) 0=eqAt segment 1:=by
      rw [eqKernel_getD,hs,hsb,h2]; rfl
    rw [hseg] at htrue
    rw [hsb,h2] at hs ⊢
    have hsplit : ∑ w∈range (2 ^ (2 - 1 + 5)),eqAt (segment ++ lanesPt) w *
          startDeltaS sh (sh.logSteps P) I inst output w =
        ∑ m∈range 2,eqAt segment m * ∑ l∈range 32,eqAt lanesPt l *
          startDeltaS sh (sh.logSteps P) I inst output (2 * l + m):=by
      rw [show 2 ^ (2 - 1 + 5)=32 * 2 by norm_num,sum_range_mul 32 2,Finset.sum_comm]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hm':=Finset.mem_range.1 hm
      have e1:(2 * l + m) / 2=l:=by (clear * - hm'; omega)
      rw [eqAt_append,hs,eqAt_mod segment,hs,show 2 - 1=1 from rfl,pow_one,e1,
        show (2 * l + m) % 2=m by (clear * - e1; omega)]
      ring
    have hzero : ∀ m < 2,∑ x∈range 7,eqAt lanesPt (25 + x) *
        startDeltaS sh (sh.logSteps P) I inst output (2 * (25 + x) + m)=0:=fun m hm ↦
      Finset.sum_eq_zero fun x _ ↦ by
        rw [startDeltaS,h2,if_neg (by (clear * - hm; omega)),mul_zero]
    have hm0 : ∑ l∈range 32,eqAt lanesPt l *
          startDeltaS sh (sh.logSteps P) I inst output (2 * l + 0) =
        ∑ l∈range 25,eqAt lanesPt l *
          stepMle (sh.logSteps P) inst (fun x ↦ laneWord (segStateS sh I 0 sh.depth x) l) +
        ∑ l∈range 25,eqAt lanesPt l *
          stepMle (sh.logSteps P) inst (fun x ↦ laneWord (I 1 x) l):=by
      rw [show 32=25 + 7 from rfl,Finset.sum_range_add,hzero 0 (by norm_num),add_zero,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l hl' ↦ ?_
      have hl'':=Finset.mem_range.1 hl'
      rw [startDeltaS,h2,show (2 * l + 0) / 2=l by (clear * -; first | decide | (simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]; done) | ring1 | omega),show (2 * l + 0) % 2=0 by (clear * -; first | decide | (simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]; done) | ring1 | omega),
        if_pos hl'',if_neg (by norm_num),mul_add]
    have hm1 : ∑ l∈range 32,eqAt lanesPt l *
          startDeltaS sh (sh.logSteps P) I inst output (2 * l + 1) =
        ∑ l∈range 25,eqAt lanesPt l *
          stepMle (sh.logSteps P) inst (fun x ↦ laneWord (segStateS sh I 1 sh.depth x) l) +
        ∑ l∈range 25,eqAt lanesPt l * output.getD l 0:=by
      rw [show 32=25 + 7 from rfl,Finset.sum_range_add,hzero 1 (by norm_num),add_zero,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l hl' ↦ ?_
      have hl'':=Finset.mem_range.1 hl'
      rw [startDeltaS,h2,show (2 * l + 1) / 2=l by (clear * -; first | decide | (simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]; done) | ring1 | omega),show (2 * l + 1) % 2=1 by (clear * -; first | decide | (simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]; done) | ring1 | omega),
        if_pos hl'',if_pos rfl,mul_add]
    rw [hsplit,Finset.sum_range_succ (n:=1),Finset.sum_range_succ (n:=0),
      Finset.sum_range_zero,zero_add,hm0,hm1]
    rw [h2,Finset.sum_range_succ (n:=1),Finset.sum_range_succ (n:=0),Finset.sum_range_zero,
      zero_add] at htrue
    linear_combination (-1:E) * htrue + (-1:E) * hopen +
      (CharTwo.two_eq_zero (R:=E)) * (eqAt segment 1 *
        ∑ l∈range 25,eqAt lanesPt l * output.getD l 0 + committed)
theorem laneWord_inState (h:ℕ) (col:ℕ→K) (m x:ℕ) {l:ℕ} (hl:l < 25) :
    laneWord (inState h col m x) l=col (x + 2 ^ h * (25 * m + l)):=by
  rw [laneWord,lane_inState h col m x hl,ofLane_lane]
theorem midAgree_v1 (h:ℕ) (col:ℕ→K) (inst:List E) :
    midAgree h col inst↔midAgreeS Shape.v1 h (inState h col) inst:=by
  unfold midAgree midAgreeS
  have e : ∀ l < 25,stepMle h inst (fun x ↦ col (x + 2 ^ h * (25 + l))) =
      stepMle h inst (fun x ↦ laneWord (inState h col 1 x) l):=fun l hl ↦
    Finset.sum_congr rfl fun x _ ↦ by beta_reduce; rw [laneWord_inState h col 1 x hl,mul_one]
  constructor
  · intro hm _ l hl; rw [← e l hl]; exact hm l hl
  · intro hm l hl; rw [e l hl]; exact hm rfl l hl
theorem openTrue_v1 (h:ℕ) (col:ℕ→K) (inst segment lanesPt:List E) (committed:E) :
    OpenTrue h col inst segment lanesPt committed ↔
      OpenTrueS Shape.v1 h (inState h col) inst segment lanesPt committed:=by
  unfold OpenTrue OpenTrueS
  rw [if_neg (by decide)]
  have e : ∀ l∈range 25,eqAt lanesPt l * midMle h col inst l =
      eqAt lanesPt l * stepMle h inst (fun x ↦ laneWord (inState h col 1 x) l):=fun l hl ↦ by
    rw [midMle]
    exact congrArg _ (Finset.sum_congr rfl fun x _ ↦ by
      beta_reduce; rw [laneWord_inState h col 1 x (Finset.mem_range.1 hl),mul_one])
  rw [Finset.sum_congr rfl e]
end
end LeanVM.Protocol.KeccakGkr
end
section
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/Keccak/Layers.lean` (formal rev 40f877dc) as `LvmKeccakLayers` for lvm (WP-2).
/-
  LeanVM.Protocol.Keccak.Layers
  The twelve layers of `verifyKeccak` on a candidate's committed states: from a claim on the
  segments' outputs to one on their committed inputs.
-/
namespace LeanVM.Protocol.KeccakGkr
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open scoped ENNReal
section
variable {β:Type} [Finite β] {C:List Ev→Set β} {L₀:ℕ} {εmax T:ℝ≥0∞}
open Classical in
noncomputable def layersSpec (hst:Stable C) (hcard : ∀ h,(C h).ncard≤L₀) (R:β→Prop)
    (qk:β→ℕ→K) (P:ℕ) (h46:(L₀:ℝ≥0∞) * errE 46≤εmax)
    (hβ:(L₀:ℝ≥0∞) * errE 2 + T≤εmax) :
    (n d:ℕ)→d + n=12→(claim:KeccakClaim)→ClaimShape P claim →
      Spec (keccakLayers (P + 4) (List.range' d n) claim)
        (Doomed C (fun q ↦ ClaimTrue (statesAt (P + 4) (qk q) d) P claim∧R q))
        (fun c h ↦ ClaimShape P c ∧
          Doomed C (fun q ↦ ClaimTrue (statesAt (P + 4) (qk q) 12) P c∧R q) h) εmax T T
  | 0,d,hd,claim,hs =>
    (Spec.ret (Post:=fun c h ↦ ClaimShape P c ∧
        Doomed C (fun q ↦ ClaimTrue (statesAt (P + 4) (qk q) 12) P c∧R q) h) claim).mono
      (fun _ h' ↦ ⟨hs,by rw [show d=12 by omega] at h'; exact h'⟩) (fun _ _ h' ↦ h')
      le_rfl le_rfl le_rfl
  | n + 1,d,hd,claim,hs =>
    ((layerSpec (T:=T) hst hcard R (fun q ↦ statesAt (P + 4) (qk q) (d + 1)) d P claim hs h46
      hβ).mono (fun _ h' ↦ Doomed.mono h' fun q ⟨hc,hR⟩ ↦
        ⟨(claimTrue_round (P + 4) (qk q) (by omega) P claim).2 hc,hR⟩)
      (fun _ _ h' ↦ h') le_rfl zero_le le_rfl).bind' fun c ↦
    if hc:ClaimShape P c then
      (layersSpec hst hcard R qk P h46 hβ n (d + 1) (by omega) c hc).mono
        (fun _ h' ↦ h'.2) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ h' ↦ hc h'.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
end
end LeanVM.Protocol.KeccakGkr
end
section
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/Keccak/OpenOut.lean` (formal rev 40f877dc) as `LvmKeccakOpenOut` for lvm (WP-2).
/-
  LeanVM.Protocol.Keccak.OpenOut
  Opening the committed middle state: `keccakOpen` on the first claim's segment `0`, a
  sumcheck over the slot, and the column claim on `q_keccak` it leaves.
-/
namespace LeanVM.Protocol.KeccakGkr
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete Finset
open scoped ENNReal
section
noncomputable def cubeSum (φ:List E→E) (n:ℕ) (acc:List E):E :=
  ∑ u∈range (2 ^ (n - acc.length)),φ (acc ++ bitsE u (n - acc.length))
theorem cube_plainFamily {β:Type} (φ:β→List E→E) {d:ℕ} (n:ℕ)
    (hφ : ∀ q pre post,PolyLE d fun x ↦ φ q (pre ++ x :: post)) :
    PlainFamily (fun q acc ↦ cubeSum (φ q) n acc) d n:=by
  intro q acc hacc
  have hm:n - acc.length=(n - (acc.length + 1)) + 1:=by (clear * - hacc; omega)
  refine ⟨?_,?_⟩
  · have e : ∀ x,cubeSum (φ q) n (acc ++ [x]) =
        ∑ u∈range (2 ^ (n - (acc.length + 1))),φ q (acc ++ x :: bitsE u (n - (acc.length + 1))):=by
      intro x
      simp only [cubeSum,List.length_append,List.length_singleton,List.append_assoc,
        List.singleton_append]
    exact PolyLE.congr (f:=fun x ↦ ∑ u∈range (2 ^ (n - (acc.length + 1))),
      φ q (acc ++ x :: bitsE u (n - (acc.length + 1)))) (PolyLE.sum _ fun u _ ↦ hφ q acc _)
      fun x ↦ (e x).symm
  · simp only [cubeSum,List.length_append,List.length_singleton]
    rw [hm,sum_cube_succ,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [bitsE_two_mul,bitsE_two_mul_add_one]
    simp only [List.append_assoc,List.singleton_append]
theorem cubeSum_nil (φ:List E→E) (n:ℕ) :
    cubeSum φ n [] = ∑ u∈range (2 ^ n),φ (bitsE u n):=by
  simp [cubeSum]
theorem cubeSum_full (φ:List E→E) {n:ℕ} {acc:List E} (h:acc.length=n) :
    cubeSum φ n acc=φ acc:=by
  rw [cubeSum,h,Nat.sub_self]
  simp [bitsE]
theorem polyLE_mle_mul (f g:ℕ→E) (N M:ℕ) (pre post:List E) :
    PolyLE 2 fun x ↦ (∑ o∈range N,eqAt (pre ++ x :: post) o * f o) *
      ∑ o∈range M,eqAt (pre ++ x :: post) o * g o :=
  PolyLE.mul (polyLE_mle pre post N f) (polyLE_mle pre post M g)
theorem col_split {h:ℕ} {a s:List E} (ha:a.length=h) (F:ℕ→E) :
    ∑ n∈range (2 ^ (h + s.length)),eqAt (a ++ s) n * F n =
      ∑ o∈range (2 ^ s.length),eqAt s o * ∑ x∈range (2 ^ h),eqAt a x * F (x + 2 ^ h * o):=by
  rw [pow_add,mul_comm,sum_range_mul]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hx':=Finset.mem_range.1 hx
  have hd:(2 ^ h * o + x) / 2 ^ h=o:=by
    rw [Nat.add_comm,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt hx',zero_add]
  have hmod:(2 ^ h * o + x) % 2 ^ h=x:=by
    rw [Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx']
  rw [eqAt_append,ha,hd,eqAt_mod a,ha,hmod,show 2 ^ h * o + x=x + 2 ^ h * o by ring]
  ring
variable (h:ℕ)
noncomputable def Wo (segment lanesPt pt:List E):E :=
  ∑ o∈range (2 ^ 6),eqAt pt o * slotW (eqKernel segment) (firstWeights lanesPt) 1 1 o 0
noncomputable def Qo (col:ℕ→K) (inst pt:List E):E :=
  ∑ o∈range (2 ^ 6),eqAt pt o * stepMle h inst (fun x ↦ col (x + 2 ^ h * o))
noncomputable def Fo (col:ℕ→K) (inst segment lanesPt:List E) (acc:List E):E :=
  cubeSum (fun pt ↦ Wo segment lanesPt pt * Qo h col inst pt) 6 acc
theorem Fo_plainFamily {β:Type} (qk:β→ℕ→K) (inst segment lanesPt:List E) :
    PlainFamily (fun q acc ↦ Fo h (qk q) inst segment lanesPt acc) 2 6 :=
  cube_plainFamily (fun q pt ↦ Wo segment lanesPt pt * Qo h (qk q) inst pt) 6
    fun _ pre post ↦ polyLE_mle_mul _ _ _ _ pre post
theorem slotW_out {segment lanesPt:List E} (hs:segment.length=1) (hl:lanesPt.length=5)
    (o:ℕ):slotW (eqKernel segment) (firstWeights lanesPt) 1 1 o 0 =
      if 25≤o∧o < 50 then eqAt segment 0 * eqAt lanesPt (o - 25) else 0:=by
  rw [slotW]
  by_cases ho:25≤o∧o < 50
  · rw [ite_eq_left (show 25 * 1≤o∧o < 25 * (1 + 1)∧0 < 64 by (clear * - ho; omega)),ite_eq_left ho]
    have e1:o / 25 - 1=0:=by (clear * - ho; omega)
    have e2:64 * (o % 25) + 0 < 1600:=by (clear * -; first | decide | (simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]; done) | ring1 | omega)
    rw [e1,eqKernel_getD,hs,ite_eq_left (by norm_num),firstWeights,
      List.getD_eq_getElem?_getD,List.getElem?_map,
      List.getElem?_range (by simpa [keccakBits] using e2)]
    simp only [Option.map_some,Option.getD_some]
    have e3:(64 * (o % 25) + 0) / 64=o - 25:=by (clear * - ho e2; omega)
    have e4:(64 * (o % 25) + 0) % 64=0:=by (clear * - e3; omega)
    rw [e3,e4,eqKernel_getD,hl,ite_eq_left (by (clear * - e2 e3; omega)),pow_zero,eOfNat_one,mul_one]
  · rw [ite_eq_right (show ¬ (25 * 1≤o∧o < 25 * (1 + 1)∧0 < 64) by (clear * - ho; omega)),ite_eq_right ho]
theorem Fo_nil (col:ℕ→K) (inst:List E) {segment lanesPt:List E}
    (hs:segment.length=1) (hl:lanesPt.length=5) :
    Fo h col inst segment lanesPt [] =
      eqAt segment 0 * ∑ l∈range 25,eqAt lanesPt l * midMle h col inst l:=by
  rw [Fo,cubeSum_nil]
  have hu : ∀ u∈range (2 ^ 6),Wo segment lanesPt (bitsE u 6) * Qo h col inst (bitsE u 6) =
      slotW (eqKernel segment) (firstWeights lanesPt) 1 1 u 0 *
        stepMle h inst (fun x ↦ col (x + 2 ^ h * u)):=by
    intro u hu
    have hu':=Finset.mem_range.1 hu
    rw [Wo,Qo,sum_eqAt_bitsE hu',sum_eqAt_bitsE hu']
  rw [Finset.sum_congr rfl hu,show 2 ^ 6=25 + (25 + 14) from rfl,Finset.sum_range_add,
    Finset.sum_range_add,Finset.mul_sum]
  have h1 : ∑ u∈range 25,slotW (eqKernel segment) (firstWeights lanesPt) 1 1 u 0 *
      stepMle h inst (fun x ↦ col (x + 2 ^ h * u))=0 :=
    Finset.sum_eq_zero fun u hu ↦ by
      rw [slotW_out hs hl,ite_eq_right (by have:=Finset.mem_range.1 hu; (clear * - this; omega)),zero_mul]
  have h3 : ∑ u∈range 14,slotW (eqKernel segment) (firstWeights lanesPt) 1 1 (25 + (25 + u)) 0 *
      stepMle h inst (fun x ↦ col (x + 2 ^ h * (25 + (25 + u))))=0 :=
    Finset.sum_eq_zero fun u _ ↦ by rw [slotW_out hs hl,ite_eq_right (by (clear * -; first | decide | (simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]; done) | ring1 | omega)),zero_mul]
  rw [h1,h3,zero_add,add_zero]
  refine Finset.sum_congr rfl fun l hl' ↦ ?_
  have hl'':=Finset.mem_range.1 hl'
  rw [slotW_out hs hl,ite_eq_left (by (clear * - hl''; omega)),show 25 + l - 25=l by (clear * - hl''; omega),midMle]
  ring
theorem headD_eq_getD (r:List E):r.headD 0=r.getD 0 0:=by
  cases r <;> rfl
theorem fold_out {P:ℕ} {inst segment lanesPt output:List E} (hi:inst.length=P + 4)
    (committed:E) {slot:List E} (hslot:slot.length=6) :
    ((foldAll slot (keccakSlotWeights (P + 4) (firstClaim inst segment lanesPt output committed)
      1 1)).headD []).headD 0=Wo segment lanesPt slot:=by
  have hrows:=slotWeights_length (P + 4) (firstClaim inst segment lanesPt output committed) 1 1
    (by norm_num)
  obtain ⟨-,-,h3⟩:=foldAll_eq slot _ (by rw [hrows,hslot]; rfl) fun o ho ↦
    slotWeights_row_length _ _ 1 1 (by norm_num) (by (clear * - hrows ho; omega))
  rw [headD_eq_getD,h3 0 (by norm_num),Wo,hslot]
  refine Finset.sum_congr rfl fun o ho ↦ ?_
  rw [slotWeights_getD _ _ 1 1 (by norm_num) (Finset.mem_range.1 ho),firstClaim_point,
    firstClaim_weights,show P + 4 - 4=P by (clear * -; first | decide | (simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]; done) | ring1 | omega),
    List.drop_left' (by simp [hi])]
end
end LeanVM.Protocol.KeccakGkr
end
section
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/Keccak/OpenIn.lean` (formal rev 40f877dc) as `LvmKeccakOpenIn` for lvm (WP-2).
/-
  LeanVM.Protocol.Keccak.OpenIn
  Opening the committed inputs: the claim at depth `12` as a sum over the instances, then over
  the slots and slices of `q_keccak`, down to the `64` bit-slice claims.
-/
/-!
# The inputs' opening
The claim at depth `12` is on the committed inputs, slot `25m + ℓ` of `q_keccak` holding lane
`ℓ` of segment `m`'s input (`doc/leanvm` eq. `keccak:eq:in` with §`keccak:segments`). With
`Φ(i)` the claim's sum restricted to instance `i`:
* the instance rounds (`crates/verifier/src/keccak.rs:280`):
  `Fl acc = Σ_u μ̃(acc ++ u)·Φ̃(acc ++ u)`, a plain family of degree two on four bits, `claimSum`
  before (`Fl_nil`);
* the slot rounds (`keccakOpen` with `first = 0, count = 2`): with the instance point `λ`,
  `Fs acc = μ̃(λ) · Σ_u Σ_z W̃_z(acc ++ u)·S̃_z(acc ++ u)`, `W_z(o)` the slot weights
  (`slotW`), `S_z(o)` slice `z` of slot `o` at the point `(λ, r_pack)` (`sliceMle`); before,
  `μ̃(λ)·Φ̃(λ)` (`Fs_nil`, by `phi_eq`: the claim's positions are the slots' slices);
* `S̃_z(ρ)` is slice `z`'s multilinear extension at `(λ, r_pack, ρ)`, the slice claims.
-/
namespace LeanVM.Protocol.KeccakGkr
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete Finset
open scoped ENNReal
section
variable (P:ℕ)
noncomputable def PhiI (col:ℕ→K) (claim:KeccakClaim) (i:ℕ):E :=
  ∑ z∈range (2 ^ (P + 1)),eqAt claim.point z *
    ∑ j∈range 1600,claim.weights.getD j 0 * bitE (stAt (statesAt (P + 4) col 12) P z i j)
noncomputable def MuT (mu pt:List E):E := ∑ i∈range (2 ^ 4),eqAt pt i * mu.getD i 0
noncomputable def PhiT (col:ℕ→K) (claim:KeccakClaim) (pt:List E):E :=
  ∑ i∈range (2 ^ 4),eqAt pt i * PhiI P col claim i
noncomputable def Fl (col:ℕ→K) (claim:KeccakClaim) (acc:List E):E :=
  cubeSum (fun pt ↦ MuT claim.mu pt * PhiT P col claim pt) 4 acc
theorem Fl_plainFamily {β:Type} (qk:β→ℕ→K) (claim:KeccakClaim) :
    PlainFamily (fun q acc ↦ Fl P (qk q) claim acc) 2 4 :=
  cube_plainFamily (fun q pt ↦ MuT claim.mu pt * PhiT P (qk q) claim pt) 4
    fun _ pre post ↦ polyLE_mle_mul _ _ _ _ pre post
theorem Fl_nil (col:ℕ→K) (claim:KeccakClaim) :
    Fl P col claim []=claimSum (statesAt (P + 4) col 12) P claim.point claim.mu claim.weights:=by
  rw [Fl,cubeSum_nil]
  have hu : ∀ u∈range (2 ^ 4),MuT claim.mu (bitsE u 4) * PhiT P col claim (bitsE u 4) =
      claim.mu.getD u 0 * PhiI P col claim u:=by
    intro u hu
    rw [MuT,PhiT,sum_eqAt_bitsE (Finset.mem_range.1 hu),sum_eqAt_bitsE (Finset.mem_range.1 hu)]
  rw [Finset.sum_congr rfl hu,claimSum]
  simp only [PhiI,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ by ring
noncomputable def sliceMle (col:ℕ→K) (a:List E) (o z:ℕ):E :=
  ∑ x∈range (2 ^ (P + 4)),eqAt a x * bitE ((col (x + 2 ^ (P + 4) * o)).toBitVec.getLsbD z)
noncomputable def Ws (claim:KeccakClaim) (z:ℕ) (pt:List E):E :=
  ∑ o∈range (2 ^ 6),eqAt pt o * slotW (eqKernel (claim.point.drop P)) claim.weights 0 2 o z
noncomputable def Qs (col:ℕ→K) (a:List E) (z:ℕ) (pt:List E):E :=
  ∑ o∈range (2 ^ 6),eqAt pt o * sliceMle P col a o z
noncomputable def Fs (col:ℕ→K) (claim:KeccakClaim) (low:List E) (acc:List E):E :=
  cubeSum (fun pt ↦ MuT claim.mu low * ∑ z∈range 64,
    Ws P claim z pt * Qs P col (low ++ claim.point.take P) z pt) 6 acc
theorem Fs_plainFamily {β:Type} (qk:β→ℕ→K) (claim:KeccakClaim) (low:List E) :
    PlainFamily (fun q acc ↦ Fs P (qk q) claim low acc) 2 6 :=
  cube_plainFamily (fun q pt ↦ MuT claim.mu low * ∑ z∈range 64,
      Ws P claim z pt * Qs P (qk q) (low ++ claim.point.take P) z pt) 6
    fun _ pre post ↦ PolyLE.const_mul (PolyLE.sum _ fun _ _ ↦
      polyLE_mle_mul _ _ _ _ pre post) _
theorem statesAt_12 (col:ℕ→K) (m x:ℕ) {j:ℕ} (hj:j < 1600) :
    statesAt (P + 4) col 12 m x j =
      (col (x + 2 ^ (P + 4) * (25 * m + j / 64))).toBitVec.getLsbD (j % 64):=by
  rw [statesAt,Nat.sub_self,segState,roundsFrom_zero,sbit,lane_inState _ _ _ _ (by omega)]
  rfl
noncomputable def Gin (col:ℕ→K) (claim:KeccakClaim) (m x:ℕ):E :=
  ∑ j∈range 1600,claim.weights.getD j 0 *
    bitE ((col (x + 2 ^ (P + 4) * (25 * m + j / 64))).toBitVec.getLsbD (j % 64))
theorem Gin_eq (col:ℕ→K) (claim:KeccakClaim) (m x:ℕ) :
    Gin P col claim m x = ∑ l∈range 25,∑ z∈range 64,claim.weights.getD (64 * l + z) 0 *
      bitE ((col (x + 2 ^ (P + 4) * (25 * m + l))).toBitVec.getLsbD z):=by
  rw [Gin,show 1600=25 * 64 from rfl,sum_range_mul 25 64]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun z hz ↦ ?_
  have hz':=Finset.mem_range.1 hz
  rw [show (64 * l + z) / 64=l by (clear * - hz'; omega),show (64 * l + z) % 64=z by (clear * - hz'; omega)]
theorem phi_eq (col:ℕ→K) (claim:KeccakClaim) (hshape:ClaimShape P claim) {low:List E}
    (hlow:low.length=4) :
    PhiT P col claim low = ∑ o∈range (2 ^ 6),∑ z∈range 64,
      slotW (eqKernel (claim.point.drop P)) claim.weights 0 2 o z *
        sliceMle P col (low ++ claim.point.take P) o z:=by
  have hb:(claim.point.take P).length=P:=by simp [hshape.2.1]
  have hsd:(claim.point.drop P).length=1:=by simp [hshape.2.1]
  have hX : ∀ z i,∑ j∈range 1600,claim.weights.getD j 0 *
      bitE (stAt (statesAt (P + 4) col 12) P z i j) =
        Gin P col claim (z / 2 ^ P) (i + 16 * (z % 2 ^ P)):=fun z i ↦
    Finset.sum_congr rfl fun j hj ↦ by
      rw [stAt,statesAt_12 P col _ _ (Finset.mem_range.1 hj)]
  have hphi:PhiT P col claim low = ∑ z∈range (2 ^ (P + 1)),
      eqAt (claim.point.take P ++ claim.point.drop P) z *
        ∑ i∈range 16,eqAt low i * Gin P col claim (z / 2 ^ P) (i + 16 * (z % 2 ^ P)):=by
    rw [List.take_append_drop,PhiT]
    simp only [PhiI,hX]
    rw [show (2:ℕ) ^ 4=16 from rfl]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hphi,sum_split hlow hb (Gin P col claim)]
  rw [show 2 ^ 6=2 * 25 + 14 from rfl,Finset.sum_range_add,sum_range_mul 2 25]
  have hzero : ∑ x∈range 14,∑ z∈range 64,
      slotW (eqKernel (claim.point.drop P)) claim.weights 0 2 (2 * 25 + x) z *
        sliceMle P col (low ++ claim.point.take P) (2 * 25 + x) z=0 :=
    Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun z _ ↦ by
      rw [slotW,ite_eq_right (by (clear * -; first | decide | (simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]; done) | ring1 | omega)),zero_mul]
  rw [hzero,add_zero]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm':=Finset.mem_range.1 hm
  simp only [Gin_eq,sliceMle,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z hz ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  have hl':=Finset.mem_range.1 hl
  have hz':=Finset.mem_range.1 hz
  rw [slotW,ite_eq_left (show 25 * 0≤25 * m + l∧25 * m + l < 25 * (0 + 2)∧z < 64 by
    (clear * - hm' hl' hz'; omega))]
  have e3:(25 * m + l) / 25 - 0=m:=by (clear * - hm' hl'; omega)
  have e4:(25 * m + l) % 25=l:=by (clear * - hl' e3; omega)
  rw [e3,e4,eqKernel_getD,hsd,ite_eq_left (by omega)]
  ring
theorem Fs_nil (col:ℕ→K) (claim:KeccakClaim) (hshape:ClaimShape P claim) {low:List E}
    (hlow:low.length=4) :
    Fs P col claim low []=MuT claim.mu low * PhiT P col claim low:=by
  rw [Fs,cubeSum_nil,← Finset.mul_sum,phi_eq P col claim hshape hlow]
  refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun z _ ↦ ?_)
  rw [Ws,Qs,sum_eqAt_bitsE (Finset.mem_range.1 hu),sum_eqAt_bitsE (Finset.mem_range.1 hu)]
theorem fold_in (claim:KeccakClaim) {slot:List E} (hslot:slot.length=6) {z:ℕ}
    (hz:z < 64) :
    ((foldAll slot (keccakSlotWeights (P + 4) claim 0 keccakSegments)).headD []).getD z 0 =
      Ws P claim z slot:=by
  have hrows:=slotWeights_length (P + 4) claim 0 keccakSegments (by decide)
  obtain ⟨-,-,h3⟩:=foldAll_eq slot _ (by rw [hrows,hslot]; rfl) fun o ho ↦
    slotWeights_row_length _ _ 0 keccakSegments (by decide) (by (clear * - hrows ho; omega))
  rw [h3 z hz,Ws,hslot]
  refine Finset.sum_congr rfl fun o ho ↦ ?_
  rw [slotWeights_getD _ _ 0 keccakSegments (by decide) (Finset.mem_range.1 ho),
    show P + 4 - 4=P by (clear * -; first | decide | (simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]; done) | ring1 | omega)]
  rfl
theorem fold_in_length (claim:KeccakClaim) {slot:List E} (hslot:slot.length=6) :
    ((foldAll slot (keccakSlotWeights (P + 4) claim 0 keccakSegments)).headD []).length=64:=by
  have hrows:=slotWeights_length (P + 4) claim 0 keccakSegments (by decide)
  exact (foldAll_eq slot _ (by rw [hrows,hslot]; rfl) fun o ho ↦
    slotWeights_row_length _ _ 0 keccakSegments (by decide) (by (clear * - hrows ho; omega))).2.1
theorem slices_eq (col:ℕ→K) {a slot:List E} (ha:a.length=P + 4) (hslot:slot.length=6)
    (z:ℕ) :
    ∑ n∈range (2 ^ (P + 4 + 6)),eqAt (a ++ slot) n * bitE ((col n).toBitVec.getLsbD z) =
      Qs P col a z slot:=by
  rw [← hslot,col_split ha,Qs,hslot]
  rfl
end
end LeanVM.Protocol.KeccakGkr
end
section
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/Keccak/GkrTail.lean` (formal rev 40f877dc) as `LvmKeccakGkrTail` for lvm (WP-2).
/-
  LeanVM.Protocol.Keccak.GkrTail
  The end of `verifyKeccak` as a specification: the instance and slot sumchecks on the claim at
  depth `12`, the `64` slices, and the final check.
-/
namespace LeanVM.Protocol.KeccakGkr
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete Finset
open scoped ENNReal
section
def inputTail (h:ℕ) (claim:KeccakClaim) (outputs:List ColumnClaim) :
    VerifierProgram (List ColumnClaim × List E × List E) :=
  sumcheck claim.value 3 (List.replicate 4 none) >>= fun y ↦
  keccakOpen h claim 0 keccakSegments y.2 >>= fun x ↦
  VerifierProgram.readScalars kBits >>= fun slices ↦
  VerifierProgram.require (multilinearEval claim.mu y.1 * dot x.2.1 slices=x.2.2) >>= fun _ ↦
  pure (outputs,y.1 ++ claim.point.take (h - 4) ++ x.1,slices)
theorem multilinearEval_mu {mu low:List E} (hmu:mu.length=16) (hlow:low.length=4) :
    multilinearEval mu low=MuT mu low:=by
  rw [multilinearEval_eq low mu (by rw [hmu,hlow]; rfl),MuT,hlow]
theorem final_in (P:ℕ) (col:ℕ→K) (claim:KeccakClaim) (hshape:ClaimShape P claim)
    {low slot slices:List E} (hlow:low.length=4) (hslot:slot.length=6) (value:E)
    (hs:slicesTrue (P + 4) col (low ++ claim.point.take P ++ slot) slices)
    (hc:multilinearEval claim.mu low *
      dot ((foldAll slot (keccakSlotWeights (P + 4) claim 0 keccakSegments)).headD []) slices =
        value) :
    value=Fs P col claim low slot:=by
  have ha:(low ++ claim.point.take P).length=P + 4:=by
    simp [hlow,hshape.2.1]; omega
  rw [← hc,Fs,cubeSum_full _ hslot,multilinearEval_mu hshape.1 hlow,
    dot_eq _ _ (by rw [fold_in_length P claim hslot,hs.2.1]),fold_in_length P claim hslot]
  refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun z hz ↦ ?_)
  have hz':=Finset.mem_range.1 hz
  rw [fold_in P claim hslot hz',hs.2.2 z hz',← slices_eq P col ha hslot z]
variable {β:Type} [Finite β] {C:List Ev→Set β} {L₀:ℕ} {εmax T:ℝ≥0∞}
open Classical in
noncomputable def inputSpec (hst:Stable C) (hcard : ∀ h,(C h).ncard≤L₀) (R:β→Prop)
    (qk:β→ℕ→K) (P:ℕ) (claim:KeccakClaim) (hshape:ClaimShape P claim)
    (outs:List ColumnClaim) (hT:T≤εmax) (h2:(L₀:ℝ≥0∞) * errE 2≤εmax) :
    Spec (inputTail (P + 4) claim outs)
      (Doomed C (fun q ↦ ClaimTrue (statesAt (P + 4) (qk q) 12) P claim∧R q))
      (fun res h ↦ res.1=outs ∧
        Doomed C (fun q ↦ slicesTrue (P + 4) (qk q) res.2.1 res.2.2∧R q) h) εmax 0 T :=
  have h0:(0:ℝ≥0∞)≤εmax:=zero_le
  have he:(L₀:ℝ≥0∞) * errE 2 + 0≤εmax:=by rw [add_zero]; exact h2
  ((sumcheckSpec (T:=0) hst hcard R (Fl_plainFamily P qk claim) (count:=3) (by norm_num)
    (by norm_num) h0 he 4 [] claim.value (by simp)).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv,hR⟩ ↦ ⟨by rw [ClaimTrue,← Fl_nil,hv],hR⟩)
    (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun y ↦
  if hy:y.1.length=4 then
    (Spec.congr (keccakOpen_eq (P + 4) claim 0 keccakSegments y.2).symm <|
      Spec.congr (p:=sumcheck y.2 3 (List.replicate 6 none) >>= fun x ↦
        VerifierProgram.ret (x.1,(foldAll x.1 (keccakSlotWeights (P + 4) claim 0
            keccakSegments)).headD [],
          x.2)) (by rw [qkeccakSlotBits_eq]) <|
      ((sumcheckSpec (T:=0) hst hcard R (Fs_plainFamily P qk claim y.1) (count:=3)
        (by norm_num) (by norm_num) h0 he 6 [] y.2 (by simp)).mono
        (fun _ (hd:y.1.length=4∧Doomed C _ _) ↦ Doomed.mono hd.2 fun q ⟨hv,hR⟩ ↦ ⟨by
          rw [List.nil_append,Fl,cubeSum_full _ hy,hv,Fs_nil P (qk q) claim hshape hy],hR⟩)
        (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun x ↦
      (Spec.ret (Post:=fun (x':List E × List E × E) h ↦ x'.1.length=6 ∧
          x'.2.1=(foldAll x'.1 (keccakSlotWeights (P + 4) claim 0 keccakSegments)).headD [] ∧
          Doomed C (fun q ↦ x'.2.2=Fs P (qk q) claim y.1 x'.1∧R q) h)
        (x.1,(foldAll x.1 (keccakSlotWeights (P + 4) claim 0 keccakSegments)).headD [],x.2)).mono
        (fun _ hd ↦ ⟨hd.1,rfl,by simpa using hd.2⟩) (fun _ _ h' ↦ h') le_rfl le_rfl
        le_rfl).bind' fun x ↦
    if hx:x.1.length=6 ∧
        x.2.1=(foldAll x.1 (keccakSlotWeights (P + 4) claim 0 keccakSegments)).headD [] then
      ((doomReadN (T:=T) hst _ hT 63).mono (fun _ hd ↦ hd.2.2) (fun _ _ h' ↦ h') le_rfl
        le_rfl le_rfl).bind' fun slices ↦
      (Spec.require
        (Pre:=fun h ↦ slices.length=63 + 1 ∧
          Doomed C (fun q ↦ x.2.2=Fs P (qk q) claim y.1 x.1∧R q) h)
        (Post:=fun _ h ↦ Doomed C (fun q ↦
          slicesTrue (P + 4) (qk q) (y.1 ++ claim.point.take (P + 4 - 4) ++ x.1) slices∧R q) h)
        fun _ hd hc ↦ Doomed.mono hd.2 fun q ⟨hs,hR⟩ ↦ ⟨by
          rw [show P + 4 - 4=P by omega] at hs
          rw [hx.2] at hc
          exact final_in P (qk q) claim hshape hy hx.1 _ hs hc,hR⟩).bind' fun _ ↦
      (Spec.ret (outs,y.1 ++ claim.point.take (P + 4 - 4) ++ x.1,slices)).mono
        (fun _ hd ↦ ⟨rfl,hd⟩) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hd ↦ hx ⟨hd.1,hd.2.1⟩) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hy hd.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
end
end LeanVM.Protocol.KeccakGkr
end
namespace LeanVM.Protocol.KeccakGkr
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete Finset
open scoped ENNReal
section
def gkrProg (h:ℕ) (inst output:List E):VerifierProgram (List ColumnClaim × List E × List E) :=
  VerifierProgram.sampleChallenges keccakSegmentBits >>= fun segment ↦
  VerifierProgram.sampleChallenges keccakLaneBits >>= fun lanesPt ↦
  VerifierProgram.readScalar >>= fun committed ↦
  keccakLayers h (List.range keccakDepth) (firstClaim inst segment lanesPt output committed) >>=
    fun claim ↦
  keccakOpen h (firstClaim inst segment lanesPt output committed) 1 (keccakSegments - 1)
    committed >>= fun x ↦
  VerifierProgram.readScalar >>= fun word ↦
  VerifierProgram.require (x.2.1.headD 0 * word=x.2.2) >>= fun _ ↦
  inputTail h claim [(⟨qkeccak,inst.take 4 ++ inst.drop 4 ++ x.1,word⟩:ColumnClaim)]
theorem verifyKeccak_eq (h:ℕ) (inst output:List E) :
    verifyKeccak h inst output=gkrProg h inst output:=rfl
theorem final_out (P:ℕ) (col:ℕ→K) {inst segment lanesPt output:List E}
    (hi:inst.length=P + 4) (committed:E) {slot:List E} (hslot:slot.length=6)
    (word value:E)
    (htrue:colTrue (P + 4) col ⟨qkeccak,inst.take 4 ++ inst.drop 4 ++ slot,word⟩)
    (hc:((foldAll slot (keccakSlotWeights (P + 4)
      (firstClaim inst segment lanesPt output committed) 1 1)).headD []).headD 0 * word=value) :
    value=Fo (P + 4) col inst segment lanesPt slot:=by
  rw [← hc,fold_out hi committed hslot,Fo,cubeSum_full _ hslot]
  refine congrArg (HMul.hMul _) ?_
  obtain ⟨-,-,hv⟩:=htrue
  change word=_ at hv
  rw [hv,List.take_append_drop,← hslot,col_split hi,Qo,hslot]
  rfl
def v1Tail (h:ℕ) (inst output segment lanesPt:List E) (committed:E) (claim:KeccakClaim) :
    VerifierProgram (List ColumnClaim × List E × List E) :=
  keccakOpen h (firstClaim inst segment lanesPt output committed) 1 (keccakSegments - 1)
    committed >>= fun x ↦
  VerifierProgram.readScalar >>= fun word ↦
  VerifierProgram.require (x.2.1.headD 0 * word=x.2.2) >>= fun _ ↦
  inputTail h claim [(⟨qkeccak,inst.take 4 ++ inst.drop 4 ++ x.1,word⟩:ColumnClaim)]
variable {β:Type} [Finite β] {C:List Ev→Set β} {L₀:ℕ} {εmax T:ℝ≥0∞}
def AliveC (qk:β→ℕ→K) (R:β→Prop) (P:ℕ) (inst segment lanesPt output:List E)
    (committed:E) (q:β):Prop :=
  ClaimTrue (statesAt (P + 4) (qk q) 0) P (firstClaim inst segment lanesPt output committed) ∧
    (OpenTrue (P + 4) (qk q) inst segment lanesPt committed∧R q)
def KeccakPost (qk:β→ℕ→K) (R:β→Prop) (P:ℕ) (C:List Ev→Set β)
    (res:List ColumnClaim × List E × List E) (h:List Ev):Prop :=
  Doomed C (fun q ↦ (∀ c∈res.1,colTrue (P + 4) (qk q) c) ∧
    slicesTrue (P + 4) (qk q) res.2.1 res.2.2∧R q) h
open Classical in
noncomputable def outTailSpec (hst:Stable C) (hcard : ∀ h,(C h).ncard≤L₀) (R:β→Prop)
    (qk:β→ℕ→K) (P:ℕ) {inst segment lanesPt:List E} (output:List E)
    (hi:inst.length=P + 4) (hs:segment.length=1) (hl:lanesPt.length=5)
    (committed:E) (hT:T≤εmax) (h46:(L₀:ℝ≥0∞) * errE 46≤εmax) (claim:KeccakClaim)
    (hc:ClaimShape P claim) :
    Spec (v1Tail (P + 4) inst output segment lanesPt committed claim)
      (Doomed C (fun q ↦ ClaimTrue (statesAt (P + 4) (qk q) 12) P claim ∧
        (OpenTrue (P + 4) (qk q) inst segment lanesPt committed∧R q)))
      (KeccakPost qk R P C) εmax 0 T :=
  have h0:(0:ℝ≥0∞)≤εmax:=zero_le
  have h2:(L₀:ℝ≥0∞) * errE 2≤εmax:=le_trans (by gcongr; exact errE_mono (by norm_num)) h46
  have h2':(L₀:ℝ≥0∞) * errE 2 + 0≤εmax:=by rw [add_zero]; exact h2
  let first:=firstClaim inst segment lanesPt output committed
  (Spec.congr (keccakOpen_eq (P + 4) first 1 (keccakSegments - 1) committed).symm <|
    Spec.congr (p:=sumcheck committed 3 (List.replicate 6 none) >>= fun x ↦
      VerifierProgram.ret (x.1,(foldAll x.1 (keccakSlotWeights (P + 4) first 1 1)).headD
          [],x.2))
      (by rw [qkeccakSlotBits_eq]; rfl) <|
    ((sumcheckSpec (T:=0) hst hcard
      (fun q ↦ ClaimTrue (statesAt (P + 4) (qk q) 12) P claim∧R q)
      (Fo_plainFamily (P + 4) qk inst segment lanesPt) (count:=3) (by norm_num)
      (by norm_num) h0 h2' 6 [] committed (by simp)).mono
      (fun _ (hd:Doomed C _ _) ↦ Doomed.mono hd
        fun q ⟨hv,hct,hR⟩ ↦ ⟨hct,by
          rw [OpenTrue,hv,Fo_nil (P + 4) (qk q) inst hs hl],hR⟩)
      (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun x ↦
    (Spec.ret (Post:=fun (x':List E × List E × E) h ↦ x'.1.length=6 ∧
        x'.2.1=(foldAll x'.1 (keccakSlotWeights (P + 4) first 1 1)).headD [] ∧
        Doomed C (fun q ↦ x'.2.2=Fo (P + 4) (qk q) inst segment lanesPt x'.1 ∧
          (ClaimTrue (statesAt (P + 4) (qk q) 12) P claim∧R q)) h)
      (x.1,(foldAll x.1 (keccakSlotWeights (P + 4) first 1 1)).headD [],x.2)).mono
      (fun _ hd ↦ ⟨hd.1,rfl,by simpa using hd.2⟩) (fun _ _ h' ↦ h') le_rfl le_rfl
      le_rfl).bind' fun x ↦
  if hx:x.1.length=6 ∧
      x.2.1=(foldAll x.1 (keccakSlotWeights (P + 4) first 1 1)).headD [] then
    ((doomRead (T:=0) hst _ h0).mono (fun _ hd ↦ hd.2.2) (fun _ _ h' ↦ h') le_rfl le_rfl
      le_rfl).bind' fun word ↦
    (Spec.require
      (Pre:=Doomed C (fun q ↦ x.2.2=Fo (P + 4) (qk q) inst segment lanesPt x.1 ∧
          (ClaimTrue (statesAt (P + 4) (qk q) 12) P claim∧R q)))
      (Post:=fun _ h ↦ Doomed C (fun q ↦ ClaimTrue (statesAt (P + 4) (qk q) 12) P claim ∧
        ((∀ c∈[(⟨qkeccak,inst.take 4 ++ inst.drop 4 ++ x.1,word⟩:ColumnClaim)],
          colTrue (P + 4) (qk q) c)∧R q)) h)
      fun _ hd hcheck ↦ Doomed.mono hd fun q ⟨hct,hcol,hR⟩ ↦ ⟨by
        rw [hx.2] at hcheck
        exact final_out P (qk q) hi committed hx.1 word _ (hcol _ (List.mem_singleton_self _))
          hcheck,hct,hR⟩).bind' fun _ ↦
    (inputSpec hst hcard _ qk P claim hc _ hT h2).mono (fun _ h' ↦ h')
      (fun res h' (hr:res.1=_∧_) ↦ Doomed.mono hr.2 fun q ⟨hcol,hsl,hR⟩ ↦
        ⟨hsl,by rw [← hr.1]; exact hcol,hR⟩) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hx ⟨hd.1,hd.2.1⟩) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
open Classical in
noncomputable def midSpec (hst:Stable C) (hcard : ∀ h,(C h).ncard≤L₀) (R:β→Prop)
    (qk:β→ℕ→K) (P:ℕ) {inst segment lanesPt:List E} (output:List E)
    (hi:inst.length=P + 4) (hs:segment.length=1) (hl:lanesPt.length=5)
    (committed:E) (hT:T≤εmax)
    (h46:(L₀:ℝ≥0∞) * errE 46≤εmax) :
    Spec (keccakLayers (P + 4) (List.range keccakDepth)
        (firstClaim inst segment lanesPt output committed) >>= fun claim ↦
      keccakOpen (P + 4) (firstClaim inst segment lanesPt output committed) 1 (keccakSegments - 1)
        committed >>= fun x ↦
      VerifierProgram.readScalar >>= fun word ↦
      VerifierProgram.require (x.2.1.headD 0 * word=x.2.2) >>= fun _ ↦
      inputTail (P + 4) claim [(⟨qkeccak,inst.take 4 ++ inst.drop 4 ++ x.1,word⟩:ColumnClaim)])
      (Doomed C (AliveC qk R P inst segment lanesPt output committed))
      (KeccakPost qk R P C) εmax 0 T :=
  have h0:(0:ℝ≥0∞)≤εmax:=zero_le
  have h2:(L₀:ℝ≥0∞) * errE 2≤εmax:=le_trans (by gcongr; exact errE_mono (by norm_num)) h46
  have h2':(L₀:ℝ≥0∞) * errE 2 + 0≤εmax:=by rw [add_zero]; exact h2
  let first:=firstClaim inst segment lanesPt output committed
  (Spec.congr (p:=keccakLayers (P + 4) (List.range' 0 12) first) (by rw [List.range_eq_range']; rfl)
    (layersSpec (T:=0) hst hcard (fun q ↦ OpenTrue (P + 4) (qk q) inst segment lanesPt committed∧R q)
      qk P h46 h2' 12 0 rfl first (firstClaim_shape committed hi hs))).bind' fun claim ↦
  if hc:ClaimShape P claim then
    (outTailSpec hst hcard R qk P output hi hs hl committed hT h46 claim hc).mono
      (fun _ hd ↦ hd.2) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hc hd.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
noncomputable def ztE (n i:ℕ):ℝ≥0∞ := if i < n then errE 1 else 1
theorem keccakSegmentBits_eq:keccakSegmentBits=1:=by decide
def gkrProgS {α:Type} (sh:Shape) (h:ℕ) (inst output:List E)
    (k:List E→List E→E→KeccakClaim→VerifierProgram α):VerifierProgram α :=
  VerifierProgram.sampleChallenges sh.segBits >>= fun segment ↦
  VerifierProgram.sampleChallenges keccakLaneBits >>= fun lanesPt ↦
  (if 1 < sh.segments then VerifierProgram.readScalar else pure 0) >>= fun committed ↦
  keccakLayersS sh h (List.range sh.depth) (firstClaimS sh inst segment lanesPt output committed) >>=
    fun claim ↦
  k segment lanesPt committed claim
theorem gkrProg_v1 (h:ℕ) (inst output:List E) :
    gkrProg h inst output=gkrProgS Shape.v1 h inst output (v1Tail h inst output):=by
  simp only [gkrProg,gkrProgS,keccakLayers_v1]
  rfl
def tapeGkr (h:ℕ) (inst output:List E):VerifierProgram KeccakClaim :=
  gkrProgS Shape.tape h inst output fun _ _ _ claim ↦ pure claim
open Classical in
noncomputable def layersSpecS {sh:Shape} (hsh:sh.Ok) (hst:Stable C)
    (hcard : ∀ h,(C h).ncard≤L₀) (R:β→Prop) (Iq:β→ℕ→ℕ→KeccakState) (P:ℕ)
    (h46:(L₀:ℝ≥0∞) * errE 46≤εmax) (hβ:(L₀:ℝ≥0∞) * errE 2 + T≤εmax) :
    (n d:ℕ)→d + n + 1=sh.depth→(claim:KeccakClaim)→ClaimShape P claim →
      Spec (keccakLayersS sh (sh.logSteps P) (List.range' d (n + 1)) claim)
        (Doomed C (fun q ↦ ClaimTrue (statesOfS sh P (Iq q) d) P claim∧R q))
        (fun c h ↦ ClaimShape P c ∧
          Doomed C (fun q ↦ ClaimTrue (statesOfS sh P (Iq q) sh.depth) P c∧R q) h) εmax 0 T
  | 0,d,hd,claim,hs =>
    ((layerSpecS (T:=T) hsh hst hcard R (fun q ↦ statesOfS sh P (Iq q) (d + 1)) d P claim hs
      h46 hβ).mono (fun _ h' ↦ Doomed.mono h' fun q ⟨hc,hR⟩ ↦
        ⟨(claimTrue_roundS hsh P (Iq q) (by omega) claim).2 hc,hR⟩)
      (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun c ↦
    (Spec.ret (Post:=fun c h ↦ ClaimShape P c ∧
        Doomed C (fun q ↦ ClaimTrue (statesOfS sh P (Iq q) sh.depth) P c∧R q) h) c).mono
      (fun _ h' ↦ by rw [show d + 1=sh.depth by omega] at h'; exact h') (fun _ _ h' ↦ h')
      le_rfl le_rfl le_rfl
  | n + 1,d,hd,claim,hs =>
    ((layerSpecS (T:=T) hsh hst hcard R (fun q ↦ statesOfS sh P (Iq q) (d + 1)) d P claim hs
      h46 hβ).mono (fun _ h' ↦ Doomed.mono h' fun q ⟨hc,hR⟩ ↦
        ⟨(claimTrue_roundS hsh P (Iq q) (by omega) claim).2 hc,hR⟩)
      (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun c ↦
    if hc:ClaimShape P c then
      (layersSpecS hsh hst hcard R Iq P h46 hβ n (d + 1) (by omega) c hc).mono
        (fun _ h' ↦ h'.2) (fun _ _ h' ↦ h') le_rfl zero_le le_rfl
    else Spec.dead.mono (fun _ h' ↦ hc h'.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
def AliveKS (sh:Shape) (Iq:β→ℕ→ℕ→KeccakState) (R:β→Prop) (P:ℕ)
    (inst segment lanesPt output:List E) (committed:E) (q:β):Prop :=
  ClaimTrue (statesOfS sh P (Iq q) 0) P (firstClaimS sh inst segment lanesPt output committed) ∧
    (OpenTrueS sh (sh.logSteps P) (Iq q) inst segment lanesPt committed∧R q)
omit [Finite β] in
theorem zt_escapeS {n:ℕ} (δ:β→ℕ→E) (R:β→Prop) (pre:List E) {k:ℕ}
    (hpre:pre.length + k=n) (acc:List E) (q:β)
    (hq : ¬ (ZeroOn (δ q) (pre ++ acc) n∧R q)) :
    avgE (fun c ↦ indE (ZeroOn (δ q) (pre ++ (acc ++ [c])) n∧R q))≤ztE k acc.length:=by
  unfold ztE
  split_ifs with hn
  · by_cases hR:R q
    · refine (avgE_mono fun c ↦ indE_mono fun hc ↦ ?_).trans
        (zeroOn_escape (δ q) (acc:=pre ++ acc) (by simp; (clear * - hpre hn; omega)) fun h ↦ hq ⟨h,hR⟩)
      rw [List.append_assoc]; exact hc.1
    · exact (avgE_mono fun c ↦ indE_mono (q:=False) fun h ↦ hR h.2).trans
        ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)
  · exact avgE_indE_le_one _
theorem lead_eqS (L₀ b:ℕ) :
    (∑ i∈range b,(L₀:ℝ≥0∞) * ztE (b + 5) (0 + i)) +
        ((∑ i∈range 5,(L₀:ℝ≥0∞) * ztE 5 (0 + i)) + 0)=(L₀:ℝ≥0∞) * errE (b + 5):=by
  have e1 : ∀ n k,n≤k → ∑ i∈range n,(L₀:ℝ≥0∞) * ztE k (0 + i) =
      n * ((L₀:ℝ≥0∞) * errE 1):=by
    intro n k hnk
    rw [Finset.sum_congr rfl fun i hi ↦ by
      rw [ztE,if_pos (by have:=Finset.mem_range.1 hi; (clear * - hnk this; omega))],Finset.sum_const,
      Finset.card_range,nsmul_eq_mul]
  rw [e1 b (b + 5) (by (clear * -; first | decide | (simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]; done) | ring1 | omega)),e1 5 5 le_rfl,errE,errE]
  push_cast
  ring
theorem depth_pos {sh:Shape} (hsh:sh.Ok):0 < sh.depth:=by
  rcases Nat.eq_zero_or_pos sh.depth with h | h
  · have:=hsh.2; rw [h,zero_mul] at this; (clear * - this; omega)
  · exact h
open Classical in
noncomputable def midSpecS {α:Type} {sh:Shape} (hsh:sh.Ok) (hst:Stable C)
    (hcard : ∀ h,(C h).ncard≤L₀) (R:β→Prop) (Iq:β→ℕ→ℕ→KeccakState) (P:ℕ)
    {inst segment lanesPt:List E} (output:List E) (hi:inst.length=sh.logSteps P)
    (hs:segment.length=sh.segBits) (hl:lanesPt.length=5) (committed:E)
    (hc0:sh.segments=1→committed=0)
    {Tk:ℝ≥0∞} {Post:α→List Ev→Prop}
    (k:List E→List E→E→KeccakClaim→VerifierProgram α)
    (hk : ∀ claim,ClaimShape P claim →
      Spec (k segment lanesPt committed claim)
        (Doomed C (fun q ↦ ClaimTrue (statesOfS sh P (Iq q) sh.depth) P claim ∧
          (OpenTrueS sh (sh.logSteps P) (Iq q) inst segment lanesPt committed∧R q)))
        Post εmax Tk T)
    (h46:(L₀:ℝ≥0∞) * errE 46≤εmax) (hβ:(L₀:ℝ≥0∞) * errE 2 + Tk≤εmax) :
    Spec (keccakLayersS sh (sh.logSteps P) (List.range sh.depth)
        (firstClaimS sh inst segment lanesPt output committed) >>= fun claim ↦
      k segment lanesPt committed claim)
      (Doomed C (AliveKS sh Iq R P inst segment lanesPt output committed)) Post εmax 0 T :=
  have hd:=depth_pos hsh
  Spec.congr (p:=keccakLayersS sh (sh.logSteps P) (List.range' 0 (sh.depth - 1 + 1))
      (firstClaimS sh inst segment lanesPt output committed) >>= fun claim ↦
      k segment lanesPt committed claim)
    (by rw [show sh.depth - 1 + 1=sh.depth by omega,List.range_eq_range']) <|
  ((layersSpecS (T:=Tk) hsh hst hcard
      (fun q ↦ OpenTrueS sh (sh.logSteps P) (Iq q) inst segment lanesPt committed∧R q) Iq P h46 hβ
      (sh.depth - 1) 0 (by omega) _ (firstClaimS_shape hsh committed hi hs)).mono
    (fun _ h' ↦ h') (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun claim ↦
  if hc:ClaimShape P claim then
    (hk claim hc).mono (fun _ h' ↦ h'.2) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ h' ↦ hc h'.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
open Classical in
noncomputable def committedSpecS {sh:Shape} (hsh:sh.Ok) (hst:Stable C) (R:β→Prop)
    (Iq:β→ℕ→ℕ→KeccakState) (P:ℕ) {inst segment lanesPt output:List E}
    (hi:inst.length=sh.logSteps P) (ho:output.length=25)
    (hs:segment.length=sh.segBits) (hl:lanesPt.length=5) (h0:(0:ℝ≥0∞)≤εmax) :
    Spec (if 1 < sh.segments then VerifierProgram.readScalar else pure 0)
      (fun h ↦ lanesPt.length=5∧Doomed C (fun q ↦ ZeroOn
        (startDeltaS sh (sh.logSteps P) (Iq q) inst output) (segment ++ ([] ++ lanesPt))
        (sh.segBits + 5)∧R q) h)
      (fun c h ↦ (sh.segments=1→c=0) ∧
        Doomed C (AliveKS sh Iq R P inst segment lanesPt output c) h) εmax 0 0 :=
  Spec.ite
    (fun hseg ↦ Spec.readE (fun h₀ c hd ↦ ⟨fun h1 ↦ absurd h1 (by omega),
      (Doomed.append hst rfl).mpr (Doomed.mono hd.2 fun q ⟨htrue,hopen,hR⟩ ↦
        ⟨by rw [List.nil_append]; exact zeroOn_of_firstS hsh P (Iq q) hi hs hl ho c hopen htrue,
          hR⟩)⟩) h0)
    (fun _ ↦ (Spec.ret (Post:=fun c h ↦ (sh.segments=1→c=0) ∧
        Doomed C (AliveKS sh Iq R P inst segment lanesPt output c) h) 0).mono
      (fun _ hd ↦ ⟨fun _ ↦ rfl,Doomed.mono hd.2 fun q ⟨htrue,hopen,hR⟩ ↦
        ⟨by rw [List.nil_append]; exact zeroOn_of_firstS hsh P (Iq q) hi hs hl ho 0 hopen htrue,
          hR⟩⟩) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl)
open Classical in
noncomputable def gkrSpecS {α:Type} {sh:Shape} (hsh:sh.Ok) (hst:Stable C)
    (hcard : ∀ h,(C h).ncard≤L₀) (R:β→Prop) (Iq:β→ℕ→ℕ→KeccakState) (P:ℕ)
    {inst output:List E} (hi:inst.length=sh.logSteps P) (ho:output.length=25)
    {Tk:ℝ≥0∞} {Post:α→List Ev→Prop}
    (k:List E→List E→E→KeccakClaim→VerifierProgram α)
    (hk : ∀ segment lanesPt committed claim,segment.length=sh.segBits→lanesPt.length=5 →
      ClaimShape P claim→(sh.segments=1→committed=0) →
      Spec (k segment lanesPt committed claim)
        (Doomed C (fun q ↦ ClaimTrue (statesOfS sh P (Iq q) sh.depth) P claim ∧
          (OpenTrueS sh (sh.logSteps P) (Iq q) inst segment lanesPt committed∧R q)))
        Post εmax Tk T)
    (h46:(L₀:ℝ≥0∞) * errE 46≤εmax) (hβ:(L₀:ℝ≥0∞) * errE 2 + Tk≤εmax) :
    Spec (gkrProgS sh (sh.logSteps P) inst output k)
      (Doomed C (fun q ↦ outClaimsTrueMidS sh (sh.logSteps P) (Iq q) inst output ∧
        midAgreeS sh (sh.logSteps P) (Iq q) inst∧R q))
      Post εmax ((L₀:ℝ≥0∞) * errE (sh.segBits + 5)) T :=
  have h0:(0:ℝ≥0∞)≤εmax:=zero_le
  let δ:=fun q ↦ startDeltaS sh (sh.logSteps P) (Iq q) inst output
  ((doomSampleN (εmax:=εmax) hst hcard
    (fun acc q ↦ ZeroOn (δ q) ([] ++ acc) (sh.segBits + 5)∧R q)
    (ztE (sh.segBits + 5)) (fun acc q hq ↦ zt_escapeS δ R [] (by simp) acc q hq) sh.segBits
    []).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hz,hR⟩ ↦ by
      obtain ⟨h1,h2⟩:=claims_of_zeroOnS hsh _ (Iq q) inst output (by simpa using hz)
      exact ⟨h1,h2,hR⟩)
    (fun _ _ h' ↦ h') le_rfl (le_of_eq (lead_eqS L₀ sh.segBits)) le_rfl).bind' fun segment ↦
  if hs:segment.length=sh.segBits then
    ((doomSampleN (εmax:=εmax) hst hcard
      (fun acc q ↦ ZeroOn (δ q) (segment ++ acc) (sh.segBits + 5)∧R q)
      (ztE 5) (fun acc q hq ↦ zt_escapeS δ R segment (by rw [hs]) acc q hq) 5 []).mono
      (fun _ (hd:segment.length=sh.segBits∧_) ↦ by simpa using hd.2) (fun _ _ h' ↦ h')
      le_rfl le_rfl le_rfl).bind' fun lanesPt ↦
    if hl:lanesPt.length=5 then
      (committedSpecS hsh hst R Iq P hi ho hs hl h0).bind' fun committed ↦
      if hc0:sh.segments=1→committed=0 then
        (midSpecS hsh hst hcard R Iq P output hi hs hl committed hc0 k
          (fun claim hc ↦ hk segment lanesPt committed claim hs hl hc hc0) h46 hβ).mono
          (fun _ h' ↦ h'.2) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
      else Spec.dead.mono (fun _ h' ↦ hc0 h'.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hd ↦ hl hd.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hs hd.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
abbrev tapeStates (P:ℕ) (I:ℕ→KeccakState) (d:ℕ):States :=
  statesOfS Shape.tape P (fun _ ↦ I) d
theorem claimTrue_tapeStates (P:ℕ) (I:ℕ→KeccakState) (c:KeccakClaim) :
    ClaimTrue (tapeStates P I 24) P c ↔
      c.value = ∑ x∈range (2 ^ (P + 5)),eqAt c.point (x / 16) * c.mu.getD (x % 16) 0 *
        ∑ j∈range 1600,c.weights.getD j 0 * bitE (sbit (I x) j):=by
  rw [tapeStates,claimTrue_inputs_tape,
    show 2 ^ (P + 5)=2 ^ (P + 1) * 16 by rw [show P + 5=(P + 1) + 4 from rfl,pow_add]; rfl,
    sum_range_mul]
  refine Iff.of_eq (congrArg _ (Finset.sum_congr rfl fun z _ ↦ ?_))
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi':=Finset.mem_range.1 hi
  rw [show (16 * z + i) / 16=z by (clear * - hi'; omega),show (16 * z + i) % 16=i by (clear * - hi'; omega),
    show i + 16 * z=16 * z + i by ring]
  ring
def tapeFirstClaim (inst lanesPt output:List E):KeccakClaim :=
  ⟨dot ((eqKernel lanesPt).take 25) output,eqKernel (inst.take 4),inst.drop 4,
    firstWeights lanesPt⟩
theorem firstClaimS_tape (inst lanesPt output:List E) :
    firstClaimS Shape.tape inst [] lanesPt output 0=tapeFirstClaim inst lanesPt output:=by
  have e:(eqKernel ([]:List E)).getD (Shape.tape.segments - 1) 0=1:=by
    rw [eqKernel_getD,show Shape.tape.segments - 1=0 from rfl]; simp
  simp only [firstClaimS,tapeFirstClaim,e,zero_add,one_mul,List.append_nil]
theorem tapeGkr_eq (h:ℕ) (inst output:List E) :
    tapeGkr h inst output=VerifierProgram.sampleChallenges keccakLaneBits >>= fun lanesPt ↦
      keccakLayersS Shape.tape h (List.range 24) (tapeFirstClaim inst lanesPt output):=by
  simp only [tapeGkr,gkrProgS,bind_pure,← firstClaimS_tape]
  rfl
open Classical in
/-- **The tape's reduction** (`24 × 1`, BLUEPRINT2 T2): from doom of "the `25` output-lane claims
`Σ_x eq(inst, x)·lane_l(keccakF(I x)) = output_l` hold" to doom of "the returned claim holds of the
inputs" (`claimTrue_inputs_tape` spells it out: `value = Σ_i eq(point, i ≫ 4)·μ[i & 15]·⟨w, I i⟩`).
Lead `L₀·5/|E|`; per layer `L₀·46/|E|` (`s`), `L₀·3/|E|` (each of the `P + 1 + 11` rounds),
`L₀·2/|E|` (`β`); the follower's lead `T`. `logSteps = P + 5` (at least `5`); the caller states the
row count (leanVM's shape check, `keccak.rs:243-246`, is the caller's: `n_log = 21`, `P = 16`). -/
noncomputable def tapeGkrSpec (hst:Stable C) (hcard : ∀ h,(C h).ncard≤L₀) (R:β→Prop)
    (Iq:β→ℕ→KeccakState) (P:ℕ) {inst output:List E} (hi:inst.length=P + 5)
    (ho:output.length=25) (h46:(L₀:ℝ≥0∞) * errE 46≤εmax)
    (hβ:(L₀:ℝ≥0∞) * errE 2 + T≤εmax) :
    Spec (tapeGkr (P + 5) inst output)
      (Doomed C (fun q ↦ (∀ l < 25,stepMle (P + 5) inst
        (fun x ↦ laneWord (keccakF1600 (Iq q x)) l)=output.getD l 0)∧R q))
      (fun c h ↦ ClaimShape P c∧Doomed C (fun q ↦ ClaimTrue (tapeStates P (Iq q) 24) P c∧R q) h)
      εmax ((L₀:ℝ≥0∞) * errE 5) T :=
  (gkrSpecS Shape.tape_ok hst hcard R (fun q _ ↦ Iq q) P hi ho (fun _ _ _ claim ↦ pure claim)
    (fun _ _ committed claim _ _ hc hc0 ↦
      (Spec.ret (Post:=fun c h ↦ ClaimShape P c ∧
          Doomed C (fun q ↦ ClaimTrue (tapeStates P (Iq q) 24) P c∧R q) h) claim).mono
        (fun _ hd ↦ ⟨hc,Doomed.mono hd fun q ⟨hct,hR⟩ ↦
          ⟨hct,by rw [OpenTrueS,if_pos (show Shape.tape.segments=1 from rfl)]; exact hc0 rfl,hR⟩⟩)
        (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl) h46 hβ).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hout,_,hR⟩ ↦ ⟨fun l hl ↦ hout l hl,hR⟩)
    (fun _ _ h' ↦ h') le_rfl (le_of_eq (by rw [Shape.tape_segBits])) le_rfl
open Classical in
noncomputable def gkrSpec (hst:Stable C) (hcard : ∀ h,(C h).ncard≤L₀) (R:β→Prop)
    (qk:β→ℕ→K) (P:ℕ) {inst output:List E} (hi:inst.length=P + 4)
    (ho:output.length=25) (hT:T≤εmax) (h46:(L₀:ℝ≥0∞) * errE 46≤εmax) :
    Spec (verifyKeccak (P + 4) inst output)
      (Doomed C (fun q ↦ outClaimsTrueMid (P + 4) (qk q) inst output ∧
        midAgree (P + 4) (qk q) inst∧R q))
      (KeccakPost qk R P C) εmax ((L₀:ℝ≥0∞) * errE 6) T :=
  have h2:(L₀:ℝ≥0∞) * errE 2 + 0≤εmax:=by
    rw [add_zero]; exact le_trans (by gcongr; exact errE_mono (by norm_num)) h46
  Spec.congr ((gkrProg_v1 (P + 4) inst output).symm.trans (verifyKeccak_eq (P + 4) inst output).symm) <|
  (gkrSpecS Shape.v1_ok hst hcard R (fun q ↦ inState (P + 4) (qk q)) P hi ho
    (v1Tail (P + 4) inst output)
    (fun segment lanesPt committed claim hs hl hc _ ↦
      (outTailSpec hst hcard R qk P output hi (hs.trans Shape.v1_segBits) hl committed hT h46 claim
        hc).mono
        (fun _ hd ↦ Doomed.mono hd fun q ⟨hct,hopen,hR⟩ ↦
          ⟨hct,(openTrue_v1 _ _ _ _ _ _).1 hopen,hR⟩)
        (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl) h46 h2).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hmid,hagree,hR⟩ ↦
      ⟨hmid,(midAgree_v1 _ _ _).2 hagree,hR⟩)
    (fun _ _ h' ↦ h') le_rfl (le_of_eq (by rw [Shape.v1_segBits])) le_rfl
end
end LeanVM.Protocol.KeccakGkr
end

-- LvmRingFidelity.lean
section
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/EndToEnd/Front/RingFidelity.lean` (formal rev 40f877dc) as `LvmRingFidelity` for lvm (WP-2).
/-
  LeanVM.Protocol.EndToEnd.Front.RingFidelity
  The algebra of the program's ring switching on `q_keccak`: its staged map, its weight and its
  target, and the pairing of its claim with a stack, given where the layout places `q_keccak`.
-/














section
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/ToArkLib/FrobeniusMap.lean` (formal rev 40f877dc) as `LvmFrobeniusMap` for lvm (WP-2).
/-
  LeanVM.Protocol.ToArkLib.FrobeniusMap
  The staged additive map of Frobenius-map ring switching: a composition of stages
  `a ↦ a + f · a ^ 2 ^ s`, its expansion as a sum of Frobenius powers, its additivity, and the
  stage-by-stage bound that one challenge cancels a nonzero family at one value at most.
  Candidate for ArkLib.
-/
/-!
# The staged Frobenius map
In a commutative ring of characteristic two, `a ↦ a + f · a ^ 2 ^ s` is additive, and so is any
composition of such stages. `frobMap st a` applies the stages of the list `st`, a stage being a
shift `s` and a coefficient `f`, in order. Ring switching from `GF(2)` to a field `E` draws the
coefficients as challenges: the composed map is a random `GF(2)`-linear map cheap to apply.
* `frobMap_eq_sum`: the map is the Frobenius sum `Σ_{(c, e)} c · a ^ 2 ^ e` over the terms
  `frobTerms st`, two terms per term of the later stages; with `m` stages there are `2 ^ m`.
* `frobMapHom`: the map as an additive homomorphism, so it commutes with sums and differences.
* `frobPair_stage`, `card_stage_zero_le_one`: for weights `w` and a family `b`, write
  `π_k(b) = Σ_i w_i · b_i ^ 2 ^ k`. One stage with shift `M` sends `π_k` to
  `π_k + f ^ 2 ^ k · π_{M + k}`, so a family with some `π_k ≠ 0`, `k < 2M`, keeps some
  `π_k ≠ 0`, `k < M`, for every coefficient `f` but at most one: `a + f ^ 2 ^ k · b = 0` with
  `(a, b) ≠ (0, 0)` has at most one root, the Frobenius being injective.
The declarations live in `LeanVM.Protocol.Ring`; ring switching on `q_keccak`
(`EndToEnd/Front/RingSwitch.lean`) uses them. Nothing here transcribes a source.
-/
namespace LeanVM.Protocol.Ring
section
variable {R:Type*} [CommRing R]
def frobMap:List (ℕ × R)→R→R
  | [],a => a
  | (s,f) :: st,a => frobMap st (a + f * a ^ 2 ^ s)
def frobTerms:List (ℕ × R)→List (R × ℕ)
  | [] => [(1,0)]
  | (s,f) :: st => (frobTerms st).flatMap fun t ↦ [(t.1,t.2),(t.1 * f ^ 2 ^ t.2,s + t.2)]
variable [CharP R 2]
theorem frobMap_eq_sum (st:List (ℕ × R)) (a:R) :
    frobMap st a=((frobTerms st).map fun t ↦ t.1 * a ^ 2 ^ t.2).sum:=by
  induction st generalizing a with
  | nil => simp only [frobMap,frobTerms,List.map_cons,pow_zero,pow_one,one_mul,List.map_nil,
      List.sum_cons,List.sum_nil,add_zero]
  | cons p st ih =>
    obtain ⟨s,f⟩:=p
    rw [frobMap,ih,frobTerms]
    generalize frobTerms st=L
    induction L with
    | nil => simp only [List.map_nil,List.sum_nil,Prod.mk.eta,List.flatMap_nil]
    | cons t L ihL =>
      simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,
        List.sum_cons,List.map_nil,List.sum_nil,add_zero,ihL]
      rw [add_pow_char_pow,mul_pow,← pow_mul,← pow_add]
      ring
omit [CharP R 2] in
theorem frobMap_append (st₁ st₂:List (ℕ × R)) (a:R) :
    frobMap (st₁ ++ st₂) a=frobMap st₂ (frobMap st₁ a):=by
  induction st₁ generalizing a with
  | nil => rfl
  | cons p st ih =>
    obtain ⟨s,f⟩:=p
    exact ih _
theorem frobMap_add (st:List (ℕ × R)) (a b:R) :
    frobMap st (a + b)=frobMap st a + frobMap st b:=by
  induction st generalizing a b with
  | nil => rfl
  | cons p st ih =>
    obtain ⟨s,f⟩:=p
    simp only [frobMap]
    rw [← ih,add_pow_char_pow]
    congr 1
    ring
omit [CharP R 2] in
theorem frobMap_zero (st:List (ℕ × R)):frobMap st 0=0:=by
  induction st with
  | nil => rfl
  | cons p st ih =>
    obtain ⟨s,f⟩:=p
    simp only [frobMap]
    rw [zero_pow (pow_ne_zero _ two_ne_zero),mul_zero,add_zero,ih]
def frobMapHom (st:List (ℕ × R)):R →+ R where
  toFun:=frobMap st
  map_zero':=frobMap_zero st
  map_add':=frobMap_add st
def frobPair {ι:Type*} (s:Finset ι) (w b:ι→R) (k:ℕ):R :=
  ∑ i∈s,w i * b i ^ 2 ^ k
theorem frobPair_stage {ι:Type*} (s:Finset ι) (w b:ι→R) (M:ℕ) (f:R) (k:ℕ) :
    frobPair s w (fun i ↦ b i + f * b i ^ 2 ^ M) k =
      frobPair s w b k + f ^ 2 ^ k * frobPair s w b (M + k):=by
  simp only [frobPair,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [add_pow_char_pow,mul_pow,← pow_mul,← pow_add]
  ring
theorem card_frob_root_le_one {F:Type*} [Field F] [CharP F 2] [Fintype F] [DecidableEq F]
    (k:ℕ) {a b:F} (hab:a≠0∨b≠0) :
    (Finset.univ.filter fun f:F ↦ a + f ^ 2 ^ k * b=0).card≤1:=by
  refine Finset.card_le_one.mpr fun f₁ h₁ f₂ h₂ ↦ ?_
  rw [Finset.mem_filter] at h₁ h₂
  have hb:b≠0:=by
    rintro rfl
    simp only [mul_zero,add_zero] at h₁
    exact hab.elim (· h₁.2) (· rfl)
  have heq:f₁ ^ 2 ^ k=f₂ ^ 2 ^ k :=
    mul_right_cancel₀ hb (add_left_cancel (h₁.2.trans h₂.2.symm))
  exact iterateFrobenius_inj F 2 k heq
theorem card_stage_zero_le_one {F:Type*} [Field F] [CharP F 2] [Fintype F] [DecidableEq F]
    {ι:Type*} (s:Finset ι) (w b:ι→F) (M:ℕ) (h : ∃ k < 2 * M,frobPair s w b k≠0) :
    (Finset.univ.filter fun f:F ↦
      ∀ k < M,frobPair s w (fun i ↦ b i + f * b i ^ 2 ^ M) k=0).card≤1:=by
  obtain ⟨k₀,hk₀,hne⟩:=h
  obtain ⟨k,hk,hab⟩ : ∃ k < M,frobPair s w b k≠0∨frobPair s w b (M + k)≠0:=by
    by_cases hlt:k₀ < M
    · exact ⟨k₀,hlt,Or.inl hne⟩
    · refine ⟨k₀ - M,by omega,Or.inr ?_⟩
      rwa [show M + (k₀ - M)=k₀ by omega]
  refine (Finset.card_le_card fun f hf ↦ ?_).trans (card_frob_root_le_one k hab)
  rw [Finset.mem_filter] at hf ⊢
  refine ⟨Finset.mem_univ _,?_⟩
  rw [← frobPair_stage]
  exact hf.2 k hk
end
end LeanVM.Protocol.Ring
end
section
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/EndToEnd/Complete/Gkr.lean` (formal rev
-- 40f877dc), lines 55-353 (cube points and extensions, products, layers, one GKR step's algebra)
-- and `prodE_eq` (390-392), as `LvmGkrLemmas` for lvm (WP-2). The honest GKR prover (`GkrInv`,
-- `hStep`, `hLayers`, `hGkr`, `follows_*`) is completeness and is not ported.
namespace LeanVM.Protocol.EndToEnd.Complete
open LeanVM.Prover (Script)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.Whir.Complete LeanVM.Protocol.EndToEnd Finset
section
theorem eqEval_boolPoint_boolPoint : ∀ (m i j:ℕ),i < 2 ^ m→j < 2 ^ m →
    eqEval (boolPoint m i) (boolPoint m j)=if i=j then 1 else 0
  | 0,i,j,hi,hj => by
    obtain rfl:i=0:=by simpa using hi
    obtain rfl:j=0:=by simpa using hj
    simp only [boolPoint_zero,eqEval_nil_right,↓reduceIte]
  | m + 1,i,j,hi,hj => by
    rw [pow_succ] at hi hj
    rw [boolPoint_succ,boolPoint_succ,eqEval_cons,
      eqEval_boolPoint_boolPoint m (i / 2) (j / 2) (by (clear * - hi; omega)) (by (clear * - hj; omega))]
    by_cases hij:i=j
    · subst hij
      rcases Nat.mod_two_eq_zero_or_one i with h | h <;>
        simp only [Nat.testBit_zero,h,zero_ne_one,decide_false,Bool.false_eq_true,↓reduceIte,
            add_zero,mul_one,decide_true,one_add_one_E,zero_add]
    · by_cases hh:i / 2=j / 2
      · have hb:i % 2≠j % 2:=fun hb ↦ hij (by (clear * - hh hb; omega))
        simp only [hh,↓reduceIte,mul_one,hij,Nat.testBit_zero]
        rcases Nat.mod_two_eq_zero_or_one i with h1 | h1 <;>
          rcases Nat.mod_two_eq_zero_or_one j with h2 | h2 <;>
          simp_all only [ne_eq,not_true_eq_false,zero_ne_one,not_false_eq_true,decide_false,
              Bool.false_eq_true,↓reduceIte,add_zero,decide_true,one_add_one_E,one_ne_zero]
      · simp only [Nat.testBit_zero,decide_eq_true_eq,hh,↓reduceIte,mul_zero,hij]
def child (C:List E) (step:ℕ) (x:List E):List E :=
  (List.range (2 ^ step)).map fun j ↦ multilinearEval C (boolPoint step j ++ x)
end
end LeanVM.Protocol.EndToEnd.Complete
end
section
-- Ported from leanVM `formal/lean_vm/LeanVM/Protocol/RingFields.lean` (formal rev 40f877dc) as `LvmRingFields` for lvm (WP-2).
/-
  LeanVM.Protocol.RingFields
  The facts about leanVM's fields that ring switching rests on: a word of `K` is its bits packed
  by the powers of `x`, the Frobenius periods, and the injectivity of ring switching.
-/
/-!
# Field facts for ring switching
Ring switching (`ringSwitch`, `crates/verifier/src/ring_switch.rs:36-54` at leanVM `40f877dc`;
`crates/pcs/src/ring_switch.rs`) packs the `64` bit
slices of `q_keccak` by the powers of `x = g` and draws a random `F_2`-linear map. Its soundness
rests on two facts about `K = GF(2^64)` and `E = K[y]/(y^3 + y + 1)` (`LeanVM.Parameters.Field`):
* `K.eq_sum_bits`: a word of `K` is its bits packed by the powers of `x`,
  `a = Σ_{i < 64} a_i · x^i` (through CompPoly's bridge to `GF(2)[X] / (X^64 + X^4 + X^3 + X + 1)`).
* **Ring-switching injectivity**, `ringSwitch_injective`: a family `δ : Fin 64 → E` with
  `Σ_i x^i · δ_i^(2^k) = 0` for every `k < 64` is zero. Two steps: `limbs_eq_zero_of_frob`
  (`1, y^(2^k), y^(2^(k+1))` is a `K`-basis of `E`, so each limb family satisfies the same
  equations in `K`) and `eq_zero_of_frob_sums_K` (the polynomial `Σ_i d_i X^i`, of degree below
  64, vanishes at the 64 conjugates `x^(2^m)` of `x = g`, which are distinct by
  `g_conj_injective`, a kernel check on `K` words).
`ringSwitch_injective` needs all 64 twists `k < 64`: `δ ↦ (Σ_i x^i · δ_i^(2^k))_k` is
`F_2`-linear from `E^64`, so fewer than 64 twists cannot make it injective. The declarations live
in `LeanVM.Protocol.Ring`.
-/
namespace LeanVM.Protocol.Ring
open LeanVM.Parameters
section
theorem K.eq_sum_bits (a:K) :
    a = ∑ i:Fin 64,if a.toBitVec.getLsbD i then g ^ (i:ℕ) else 0:=by
  apply BF64.toQuot_injective
  have hg:BF64.toQuot g=AdjoinRoot.root BF64.basePoly:=by
    rw [BF64.toQuot,BF64.toPolyBF64,g,K.ofBits,BF64.toBitVec_ofBitVec,
      show BitVec.ofNat 64 2=(1 <<< 1:BitVec 64) by decide,
      BinaryField.toPoly_one_shiftLeft 1 (by norm_num),pow_one,AdjoinRoot.mk_X]
  have hsum : ∀ (s:Finset (Fin 64)) (f:Fin 64→K),
      BF64.toQuot (∑ i∈s,f i) = ∑ i∈s,BF64.toQuot (f i):=fun s f ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty,BF64.toQuot_zero]
    | insert a s ha ih => rw [Finset.sum_insert ha,Finset.sum_insert ha,BF64.toQuot_add,ih]
  rw [hsum]
  conv_lhs => rw [BF64.toQuot,BF64.toPolyBF64,BinaryField.toPoly,map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [BitVec.getLsb,BitVec.getLsbD]
  split
  · rw [map_pow,AdjoinRoot.mk_X,BF64.toQuot_npow,hg]
  · rw [map_zero,BF64.toQuot_zero]
private theorem ofK_pow (a:K) (n:ℕ):ofK (a ^ n)=ofK a ^ n:=map_pow (algebraMap K E) a n
private theorem ofK_sum {ι:Type*} (s:Finset ι) (f:ι→K) :
    ofK (∑ i∈s,f i) = ∑ i∈s,ofK (f i) :=
  map_sum (algebraMap K E) f s
theorem K.pow_two_pow_sixtyFour (a:K):a ^ 2 ^ 64=a:=by
  have h:=FiniteField.pow_card a
  simp only [BF64.card_bf64] at h
  exact h
theorem E.pow_two_pow_oneNinetyTwo (a:E):a ^ 2 ^ 192=a:=by
  have h:=FiniteField.pow_card a
  simp only [card_E] at h
  exact h
private theorem frob_cancel {R:Type*} [CommRing R] [IsReduced R] [ExpChar R 2] (x:R)
    {a b:ℕ} (hab:a≤b) (h:x ^ 2 ^ a=x ^ 2 ^ b):x ^ 2 ^ (b - a)=x:=by
  apply iterateFrobenius_inj R 2 a
  simp only [iterateFrobenius_def]
  rw [← pow_mul,← pow_add,Nat.sub_add_cancel hab]
  exact h.symm
private theorem frob_sum {R:Type*} [CommRing R] [ExpChar R 2] {n:ℕ} (x:R) (v:Fin n→R)
    (m:ℕ) :
    (∑ i:Fin n,x ^ i.val * v i) ^ 2 ^ m = ∑ i:Fin n,(x ^ 2 ^ m) ^ i.val * v i ^ 2 ^ m:=by
  rw [sum_pow_char_pow]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_pow,pow_right_comm x i.val (2 ^ m)]
private def sqChain {R:Type} [Mul R] [DecidableEq R] (t:R):ℕ→R→Bool
  | 0,_ => true
  | n + 1,x => !decide (x * x=t) && sqChain t n (x * x)
private theorem sqChain_spec {R:Type} [Mul R] [DecidableEq R] (t:R) : ∀ (n:ℕ) (x:R),
    sqChain t n x=true → ∀ e < n,(fun a:R ↦ a * a)^[e + 1] x≠t
  | 0,_,_,e,he => absurd he (Nat.not_lt_zero e)
  | n + 1,x,h,e,he => by
    simp only [sqChain,Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not] at h
    cases e with
    | zero => exact h.1
    | succ e =>
      rw [Function.iterate_succ_apply]
      exact sqChain_spec t n (x * x) h.2 e (by omega)
private theorem toBF64_sq_iterate (n:ℕ) (a:Lvm.FK) :
    Lvm.FK.toBF64 ((fun b:Lvm.FK ↦ b * b)^[n] a)=(fun b:K ↦ b * b)^[n] (Lvm.FK.toBF64 a):=by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',Lvm.FK.toBF64_mul,ih]
private theorem g_frob_ne : ∀ d:Fin 64,d.val≠0→g ^ 2 ^ d.val≠g:=by
  have h : ∀ n:ℕ,g ^ 2 ^ n=(fun a:K ↦ a * a)^[n] g:=fun n ↦ by
    induction n with
    | zero => simp only [pow_zero,pow_one,Function.iterate_zero,id_eq]
    | succ n ih => rw [Function.iterate_succ_apply',← ih,pow_succ,pow_mul,sq]
  have hx:Lvm.FK.toBF64 Lvm.FK.x=g:=by decide
  have hc:sqChain Lvm.FK.x 63 Lvm.FK.x=true:=by decide +kernel
  intro d hd
  obtain ⟨e,he⟩ : ∃ e,d.val=e + 1:=⟨d.val - 1,by (clear * - hd; omega)⟩
  rw [h,he,← hx,← toBF64_sq_iterate]
  exact fun hq ↦ sqChain_spec _ 63 _ hc e (by (clear * - he; omega)) (Lvm.FK.toBF64_injective hq)
theorem g_conj_injective:Function.Injective fun m:Fin 64 ↦ g ^ 2 ^ m.val:=by
  intro a b hab
  simp only at hab
  by_contra hne
  rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hlt
  · exact g_frob_ne ⟨b.val - a.val,by (clear * - hlt; omega)⟩ (Nat.sub_ne_zero_of_lt hlt)
      (frob_cancel g hlt.le hab)
  · exact g_frob_ne ⟨a.val - b.val,by (clear * - hlt; omega)⟩ (Nat.sub_ne_zero_of_lt hlt)
      (frob_cancel g hlt.le hab.symm)
theorem eq_zero_of_frob_sums_K (d:Fin 64→K)
    (h : ∀ k < 64,∑ i:Fin 64,g ^ i.val * d i ^ 2 ^ k=0) : ∀ i,d i=0:=by
  have hroot : ∀ m:Fin 64,∑ i:Fin 64,(g ^ 2 ^ m.val) ^ i.val * d i=0:=by
    intro m
    by_cases hm:m.val=0
    · simpa [hm] using h 0 (by norm_num)
    · have hk:(∑ i:Fin 64,g ^ i.val * d i ^ 2 ^ (64 - m.val)) ^ 2 ^ m.val=0:=by
        rw [h _ (by (clear * - hm; omega)),zero_pow (pow_ne_zero _ two_ne_zero)]
      rw [frob_sum] at hk
      rw [← hk]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← pow_mul (d i),← pow_add,Nat.sub_add_cancel (by (clear * -; first | decide | (simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]; done) | ring1 | omega)),K.pow_two_pow_sixtyFour]
  exact congrFun (Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero g_conj_injective hroot)
theorem limbs_eq_zero_of_frob (k:ℕ) (hk:k < 192) (a b c:K)
    (h:ofK a + ofK b * y ^ 2 ^ k + ofK c * (y ^ 2 ^ k) ^ 2=0):a=0∧b=0∧c=0:=by
  have hy:(y ^ 2 ^ k) ^ 2 ^ (192 - k)=y:=by
    rw [← pow_mul,← pow_add,Nat.add_sub_cancel' hk.le,E.pow_two_pow_oneNinetyTwo]
  have h':(ofK a + ofK b * y ^ 2 ^ k + ofK c * (y ^ 2 ^ k) ^ 2) ^ 2 ^ (192 - k)=0:=by
    rw [h,zero_pow (pow_ne_zero _ two_ne_zero)]
  rw [add_pow_char_pow,add_pow_char_pow,mul_pow,mul_pow,
    pow_right_comm (y ^ 2 ^ k) 2 (2 ^ (192 - k)),hy,← ofK_pow,← ofK_pow,← ofK_pow,
    ← ofLimbs_eq] at h'
  have h0:=congrArg (fun z:E ↦ z.limb 0) h'
  have h1:=congrArg (fun z:E ↦ z.limb 1) h'
  have h2:=congrArg (fun z:E ↦ z.limb 2) h'
  simp only [limb_ofLimbs,limb_zero,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons] at h0 h1 h2
  have hn:2 ^ (192 - k)≠0:=pow_ne_zero _ two_ne_zero
  exact ⟨(pow_eq_zero_iff hn).mp h0,(pow_eq_zero_iff hn).mp h1,(pow_eq_zero_iff hn).mp h2⟩
private theorem frob_limbs (x:E) (k:ℕ) :
    x ^ 2 ^ k=ofK (x.limb 0 ^ 2 ^ k) + ofK (x.limb 1 ^ 2 ^ k) * y ^ 2 ^ k +
      ofK (x.limb 2 ^ 2 ^ k) * (y ^ 2 ^ k) ^ 2:=by
  conv_lhs => rw [E.eq_sum_limbs x]
  rw [add_pow_char_pow,add_pow_char_pow,mul_pow,mul_pow,pow_right_comm y 2 (2 ^ k),
    ofK_pow,ofK_pow,ofK_pow]
theorem ringSwitch_injective (δ:Fin 64→E)
    (h : ∀ k < 64,∑ i:Fin 64,algebraMap K E (g ^ i.val) * δ i ^ 2 ^ k=0) :
    ∀ i,δ i=0:=by
  have hsplit : ∀ k < 64,(∑ i:Fin 64,g ^ i.val * (δ i).limb 0 ^ 2 ^ k)=0 ∧
      (∑ i:Fin 64,g ^ i.val * (δ i).limb 1 ^ 2 ^ k)=0 ∧
      (∑ i:Fin 64,g ^ i.val * (δ i).limb 2 ^ 2 ^ k)=0:=by
    intro k hk
    apply limbs_eq_zero_of_frob k (by (clear * - hk; omega))
    have e : ∀ i:Fin 64,algebraMap K E (g ^ i.val) * δ i ^ 2 ^ k =
        ofK (g ^ i.val * (δ i).limb 0 ^ 2 ^ k) +
          ofK (g ^ i.val * (δ i).limb 1 ^ 2 ^ k) * y ^ 2 ^ k +
          ofK (g ^ i.val * (δ i).limb 2 ^ 2 ^ k) * (y ^ 2 ^ k) ^ 2:=by
      intro i
      rw [frob_limbs (δ i) k,ofK_mul,ofK_mul,ofK_mul]
      change ofK (g ^ i.val) * _=_
      ring
    rw [← h k hk,Finset.sum_congr rfl fun i _ ↦ e i,Finset.sum_add_distrib,
      Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,ofK_sum,ofK_sum,ofK_sum]
  have ha:=eq_zero_of_frob_sums_K (fun i ↦ (δ i).limb 0) fun k hk ↦ (hsplit k hk).1
  have hb:=eq_zero_of_frob_sums_K (fun i ↦ (δ i).limb 1) fun k hk ↦ (hsplit k hk).2.1
  have hc:=eq_zero_of_frob_sums_K (fun i ↦ (δ i).limb 2) fun k hk ↦ (hsplit k hk).2.2
  intro i
  refine E.ext fun j ↦ ?_
  rw [limb_zero]
  fin_cases j
  exacts [ha i,hb i,hc i]
end
end LeanVM.Protocol.Ring
end
/-!
# The algebra of ring switching
The program (`ringMapShifts`, `phiMap`, `ringWeight`, `ringCoefficients`, `ringSwitch`,
`crates/verifier/src/ring_switch.rs:8-54` at leanVM `40f877dc`; `crates/pcs/src/ring_switch.rs`)
and its claim on the stack (`ringSwitchClaim`, `crates/verifier/src/lib.rs:303-311`):
* `phiMap_eq_frobMap`: the program's `Φ`, a fold over the coefficients with shifts
  `32, 16, 8, 4, 2, 1`, is the staged map `frobMap (stagesOf ch)` (`ToArkLib/FrobeniusMap.lean`);
  `phiMap_eq_sum`: with six coefficients it is the Frobenius sum `Σ_{k < 64} c_k b^(2^k)` with the
  program's closed-form coefficients `c_k = ringCoefficients ch` (a computation over the six
  coefficients, `frobTerms_stagesOf`);
* `ringWeight_eq_sum`: the program's weight is `Σ_k c_k eq(r^(2^k), ·)`;
* `ringTarget_eq_sum`: the target `poly_eval([Φ(s_i)], GEN)` is `Σ_i x^i Φ(s_i)`;
* `colExt_frob`: the extension of `q_keccak` at `point^(2^k)` is `Σ_i x^i ẑ_i(point)^(2^k)`,
  `ẑ_i` the extension of bit slice `i` (`sliceExt`): a word is its bits packed by the powers of
  `x` (`K.eq_sum_bits`), and the Frobenius fixes bits and raises the equality weights;
* `pair_ringClaim`: where the layout places `q_keccak` on an aligned block of `2^(h + 6)` cells
  (`RingLayoutHyp`), the program's ring claim paired with a stack is `Σ_i x^i Φ(ẑ_i(point))`;
  so (`ringClaim_holds_iff`) the claim holds exactly when `Σ_i x^i Φ(s_i - ẑ_i(point)) = 0`, the
  `k = 0` sum of the ring-switching errors under the drawn map;
* `ringLayoutHyp_verifierLayout`: the verifier's layout places `q_keccak` so.
No mismatch.
-/
namespace LeanVM.Protocol.EndToEnd.Front
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Ring LeanVM.Protocol.KeccakGkr
open LeanVM.Semantics
section
theorem ring_frob_add (a b:E) (k:ℕ):(a + b) ^ 2 ^ k=a ^ 2 ^ k + b ^ 2 ^ k :=
  add_pow_char_pow a b 2 k
theorem ring_frob_sum {ι:Type} (s:Finset ι) (f:ι→E) (k:ℕ) :
    (∑ i∈s,f i) ^ 2 ^ k = ∑ i∈s,f i ^ 2 ^ k:=by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,ne_eq,Nat.pow_eq_zero,OfNat.ofNat_ne_zero,false_and,
      not_false_eq_true,zero_pow]
  | insert a s ha ih => rw [Finset.sum_insert ha,Finset.sum_insert ha,ring_frob_add,ih]
theorem bitE_frob (b:Bool) (k:ℕ):bitE b ^ 2 ^ k=bitE b:=by
  cases b <;> simp only [bitE,Bool.false_eq_true,↓reduceIte,ne_eq,Nat.pow_eq_zero,
      OfNat.ofNat_ne_zero,false_and,not_false_eq_true,zero_pow,one_pow]
theorem eqAt_frob (k:ℕ) : ∀ (pt:List E) (w:ℕ),
    eqAt pt w ^ 2 ^ k=eqAt (pt.map (· ^ 2 ^ k)) w
  | [],_ => by simp only [eqAt_nil,one_pow,List.map_nil]
  | r :: rs,w => by
    rw [List.map_cons,eqAt_cons,eqAt_cons,mul_pow,eqAt_frob k rs]
    split_ifs
    · rfl
    · rw [ring_frob_add,one_pow]
theorem foldl_zip_eqEval (c:E) : ∀ (r y:List E),
    (List.zip r y).foldl (fun product (p:E × E) ↦ product * (1 + p.1 + p.2)) c =
      c * eqEval r y
  | [],_ => by simp only [List.zip_nil_left,List.foldl_nil,eqEval,List.zipWith_nil_left,
      mul_one]
  | _ :: _,[] => by simp only [List.zip_nil_right,List.foldl_nil,eqEval,List.zipWith_nil_right,
      mul_one]
  | a :: r,b :: y => by
    rw [List.zip_cons_cons,List.foldl_cons,foldl_zip_eqEval _ r y,
      Whir.Complete.eqEval_cons]
    ring
theorem ringWeight_fold (y:List E) :
    ∀ (cs:List E) (a:E) (r:List E),
      (cs.foldl (fun (acc:E × List E) c ↦
        ((acc.1 + (List.zip acc.2 y).foldl (fun product (p:E × E) ↦
          product * (1 + p.1 + p.2)) c),acc.2.map (· ^ 2))) (a,r)).1 =
        a + ∑ k∈Finset.range cs.length,cs.getD k 0 * eqEval (r.map (· ^ 2 ^ k)) y
  | [],a,r => by simp only [List.foldl_nil,List.length_nil,Finset.range_zero,
      List.getD_eq_getElem?_getD,not_lt_zero,not_false_eq_true,getElem?_neg,Option.getD_none,
      zero_mul,Finset.sum_const_zero,add_zero]
  | c :: cs,a,r => by
    rw [List.foldl_cons]
    rw [ringWeight_fold y cs,foldl_zip_eqEval,List.length_cons,Finset.sum_range_succ']
    simp only [List.getD_cons_succ,List.getD_cons_zero,pow_zero,pow_one,List.map_map]
    have e : ∀ k∈Finset.range cs.length,
        cs.getD k 0 * eqEval (List.map ((fun x ↦ x ^ 2 ^ k) ∘ fun x ↦ x ^ 2) r) y =
          cs.getD k 0 * eqEval (List.map (fun x ↦ x ^ 2 ^ (k + 1)) r) y:=fun k _ ↦ by
      have:((fun x:E ↦ x ^ 2 ^ k) ∘ fun x ↦ x ^ 2)=fun x ↦ x ^ 2 ^ (k + 1):=by
        funext b
        simp only [Function.comp]
        rw [← pow_mul,pow_succ 2 k,mul_comm]
      rw [this]
    rw [Finset.sum_congr rfl e]
    simp only [List.map_id']
    ring
theorem ringWeight_eq_sum (r y cs:List E) :
    ringWeight r y cs =
      ∑ k∈Finset.range cs.length,cs.getD k 0 * eqEval (r.map (· ^ 2 ^ k)) y:=by
  rw [ringWeight]
  exact (ringWeight_fold y cs 0 r).trans (zero_add _)
def stagesOf (ch:List E):List (ℕ × E):=(List.zip ch ringMapShifts).map fun p ↦ (p.2,p.1)
theorem phiMap_eq_frobMap (a:E) (ch:List E):phiMap a ch=frobMap (stagesOf ch) a:=by
  unfold phiMap stagesOf
  generalize List.zip ch ringMapShifts=l
  induction l generalizing a with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨c,sh⟩:=p
    simp only [List.foldl_cons,List.map_cons,frobMap]
    exact ih _
theorem zip_append_of_le {α β:Type} :
    ∀ (l r:List α) (l':List β),l'.length≤l.length→List.zip (l ++ r) l'=List.zip l l'
  | _,_,[],_ => by simp only [List.zip_nil_right]
  | [],_,_ :: _,h => by simp only [List.length_cons,List.length_nil,nonpos_iff_eq_zero,Nat.add_eq_zero_iff,List.length_eq_zero_iff,one_ne_zero,and_false] at h
  | a :: l,r,b :: l',h => by
    rw [List.cons_append,List.zip_cons_cons,List.zip_cons_cons,
      zip_append_of_le l r l' (by simpa using h)]
theorem stagesOf_snoc (acc:List E) (c:E) (h:acc.length < 6) :
    stagesOf (acc ++ [c])=stagesOf acc ++ [(2 ^ (5 - acc.length),c)]:=by
  match acc,h with
  | [],_ => rfl
  | [_],_ => rfl
  | [_,_],_ => rfl
  | [_,_,_],_ => rfl
  | [_,_,_,_],_ => rfl
  | [_,_,_,_,_],_ => rfl
theorem stagesOf_snoc_of_le (acc:List E) (c:E) (h:6≤acc.length) :
    stagesOf (acc ++ [c])=stagesOf acc:=by
  unfold stagesOf
  rw [zip_append_of_le acc [c] ringMapShifts (by simpa [ringMapShifts] using h)]
theorem frobTerms_stagesOf (f0 f1 f2 f3 f4 f5:E) (F:ℕ→E) :
    ((frobTerms (stagesOf [f0,f1,f2,f3,f4,f5])).map fun t ↦ t.1 * F t.2).sum =
      ∑ k∈Finset.range 64,(ringCoefficients [f0,f1,f2,f3,f4,f5]).getD k 0 * F k:=by
  simp only [ringCoefficients,ringMapShifts,kBits,List.zip_cons_cons,List.zip_nil_right,
    stagesOf]
  simp only [List.map_cons,List.map_nil,frobTerms,Prod.mk.eta,List.flatMap_cons,pow_zero,
    pow_one,one_mul,add_zero,List.flatMap_nil,List.append_nil,Nat.reduceAdd,List.cons_append,
    List.nil_append,Nat.reducePow,List.sum_cons,List.sum_nil,List.filter,ne_eq,decide_not,
    Nat.and_one_is_mod,Nat.mod_two_not_eq_zero,List.getD_eq_getElem?_getD,List.getElem?_map,
    Finset.sum_range_succ,Finset.range_one,Finset.sum_singleton,List.length_range,Nat.ofNat_pos,
    getElem?_pos,List.getElem_range,Option.map_some,Nat.zero_mod,Nat.zero_and,decide_true,
    Bool.not_true,zero_ne_one,decide_false,List.foldl_nil,Option.getD_some,Nat.one_lt_ofNat,
    Nat.one_and_eq_mod_two,Nat.reduceMod,Nat.mod_self,Nat.mod_succ,List.foldl_cons,Nat.reduceLT,
    Nat.reduceAnd,Nat.and_self,OfNat.ofNat_ne_zero,Bool.not_false,Nat.lt_add_one]
  ring
theorem phiMap_eq_sum {ch:List E} (h:ch.length=6) (b:E) :
    phiMap b ch = ∑ k∈Finset.range 64,(ringCoefficients ch).getD k 0 * b ^ 2 ^ k:=by
  rw [phiMap_eq_frobMap,frobMap_eq_sum]
  match ch,h with
  | [f0,f1,f2,f3,f4,f5],_ => exact frobTerms_stagesOf f0 f1 f2 f3 f4 f5 fun k ↦ b ^ 2 ^ k
theorem length_ringCoefficients (ch:List E):(ringCoefficients ch).length=64:=by
  simp only [ringCoefficients,ne_eq,decide_not,kBits,List.length_map,List.length_range]
theorem phiMap_sub (ch:List E) (a b:E):phiMap (a - b) ch=phiMap a ch - phiMap b ch:=by
  simp only [phiMap_eq_frobMap]
  exact map_sub (frobMapHom (stagesOf ch)) a b
def ringW (i:Fin 64):E:=algebraMap K E (g ^ i.val)
theorem ringTarget_eq_sum (sv ch:List E) (hsv:sv.length=64) :
    polyEval (sv.map (phiMap · ch)) gen = ∑ i:Fin 64,ringW i * phiMap (sv.getD i 0) ch:=by
  rw [Complete.polyEval_eq_sum,List.length_map,hsv,← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_map,hsv,Fin.is_lt]),List.getElem_map,
    List.getD_eq_getElem _ _ (by simp only [hsv,Fin.is_lt]),ringW,map_pow,mul_comm]
  rfl
def sliceExt (h:ℕ) (col:ℕ→K) (pt:List E) (i:ℕ):E :=
  ∑ n∈Finset.range (2 ^ (h + 6)),eqAt pt n * bitE ((col n).toBitVec.getLsbD i)
def colExt (h:ℕ) (col:ℕ→K) (pt:List E):E :=
  ∑ n∈Finset.range (2 ^ (h + 6)),eqAt pt n * ofK (col n)
theorem ofK_eq_sum_bitE (a:K):ofK a = ∑ i:Fin 64,ringW i * bitE (a.toBitVec.getLsbD i):=by
  conv_lhs => rw [K.eq_sum_bits a]
  change algebraMap K E _=_
  rw [map_sum (algebraMap K E)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  unfold ringW
  split <;> simp_all only [Finset.mem_univ,Fin.is_lt,BitVec.getLsbD_eq_getElem,
      CompPoly.Extension.Ext.algebraMap_eq_ofBase,bitE,↓reduceIte,mul_one,Bool.not_eq_true,
      CompPoly.Extension.Ext.ofBase_zero,Bool.false_eq_true,mul_zero]
theorem colExt_frob (h:ℕ) (col:ℕ→K) (pt:List E) (k:ℕ) :
    colExt h col (pt.map (· ^ 2 ^ k)) = ∑ i:Fin 64,ringW i * sliceExt h col pt i ^ 2 ^ k:=by
  simp only [colExt,sliceExt,ring_frob_sum,mul_pow,bitE_frob,eqAt_frob,ofK_eq_sum_bitE,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring
theorem eqEval_boolPoint_eqAt : ∀ (p:List E) (y:ℕ),eqEval p (boolPoint p.length y)=eqAt p y
  | [],_ => by simp only [eqEval,boolPoint,List.length_nil,List.range_zero,List.map_nil,
      List.zipWith_self,List.foldl_nil,eqAt_nil]
  | r :: p,y => by
    rw [List.length_cons,Whir.Complete.boolPoint_succ,Whir.Complete.eqEval_cons,
      eqEval_boolPoint_eqAt p,eqAt_cons]
    congr 1
    rw [Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one y with hy | hy
    · simp only [hy,zero_ne_one,decide_false,Bool.false_eq_true,↓reduceIte,add_zero]
    · simp only [hy,decide_true,↓reduceIte]
      linear_combination CharTwo.add_self_eq_zero (1:E)
def ringErr (h:ℕ) (col:ℕ→K) (pt sv:List E) (i:Fin 64):E :=
  sv.getD i 0 - sliceExt h col pt i
-- lvm (WP-2): leanVM's `ringLayoutHyp_verifierLayout` (the leanISA layout meets `RingLayoutHyp`,
-- through `KeccakLayout.placement_qkeccak`) is not ported: an instance supplies its own
-- `RingLayoutHyp`.
end
end LeanVM.Protocol.EndToEnd.Front
end

-- LvmKeccakCallerRing.lean
section
-- New for lvm (WP-8): ring switching on a block column with a carried predicate, and a zero test over
-- challenges. Adapted from leanVM `EndToEnd/Front/RingSwitch.lean` as ported by WP-2 (`LvmRingSwitch`:
-- `RingAlive`, `ring_escape`, `ring_start`, `ring_end`, `ringSpecOf`), with the leanISA stack and
-- `ColumnClaimsHold` replaced by a column accessor and an arbitrary carried predicate `R`.








section
-- Ported from leanVM (formal rev 40f877dc) for lvm (WP-2) as `LvmKeccakBridge`: the generic parts of
-- `EndToEnd/Sound/Returns.lean` (the return invariant `RetOK`, lines 46-107), of
-- `EndToEnd/Front/LayoutBridgeB.lean` (`castColumn`, `holds_castColumn`, `sum_eqEval_mul`, lines
-- 37-56) and of `EndToEnd/Front/KeccakBridge.lean` (the returns of the Keccak reduction and the
-- equality weights, lines 57-234). Cut (leanISA): `retOK_verifyBusBalance` ... `retOK_publicInputPhase`
-- of Returns, the candidate reading of LayoutBridgeB (`toI`, `WireHolds`, ...), and from KeccakBridge
-- line 235 on (`q_keccak` on a leanISA candidate, `tablePost_pubPre`, `keccakPhaseSpec`): the Keccak
-- phase spec over the leanISA layout. lvm's Keccak phase (caller claims, WP-8) uses `gkrSpec`
-- (`LvmKeccakGkr`) directly.
namespace LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
section
variable {α β:Type}
variable {α β:Type}
def RetOK (Q:α→Prop) (p:VerifierProgram α):Prop :=
  ∀ (l:List Ev) (a:α),p.after l=some (.ret a)→Q a
theorem RetOK.mono {Q Q':α→Prop} {p:VerifierProgram α} (h:RetOK Q p) (hQ : ∀ a,Q a →
    Q' a) :
    RetOK Q' p :=
  fun l a hl ↦ hQ a (h l a hl)
theorem RetOK.ret {Q:α→Prop} {a:α} (h:Q a):RetOK Q (VerifierProgram.ret a):=by
  intro l b hl
  cases l with
  | nil =>
    simp only [VerifierProgram.after,Option.some.injEq,VerifierProgram.ret.injEq] at hl
    exact hl ▸ h
  | cons e l => cases e <;> simp [VerifierProgram.after] at hl
theorem RetOK.fail {Q:α→Prop}:RetOK Q (VerifierProgram.fail:VerifierProgram α):=by
  intro l b hl
  cases l with
  | nil => simp [VerifierProgram.after] at hl
  | cons e l => cases e <;> simp [VerifierProgram.after] at hl
theorem RetOK.true (p:VerifierProgram α):RetOK (fun _ ↦ True) p :=
  fun _ _ _ ↦ trivial
private theorem bind_eq_ret' {p:VerifierProgram α} {f:α→VerifierProgram β} {b:β} (h:p.bind
    f = .ret b) :
    ∃ a,p = .ret a∧f a = .ret b:=by
  cases p <;> simp_all [VerifierProgram.bind]
theorem RetOK.bind {Q':α→Prop} {Q:β→Prop} {p:VerifierProgram α} {f:α →
    VerifierProgram β}
    (hp:RetOK Q' p) (hf : ∀ a,Q' a→RetOK Q (f a)):RetOK Q (p.bind f):=by
  intro l b hl
  rcases VerifierProgram.after_bind_cases f hl with ⟨q,hq,hr⟩ | ⟨a,l₁,l₂,-,h1,-,h2⟩
  · obtain ⟨a,rfl,hfa⟩:=bind_eq_ret' hr.symm
    exact hf a (hp l a hq) [] b (by simp [VerifierProgram.after,hfa])
  · exact hf a (hp l₁ a h1) l₂ b h2
theorem RetOK.bind_true {Q:β→Prop} {p:VerifierProgram α} {f:α→VerifierProgram β}
    (hf : ∀ a,RetOK Q (f a)):RetOK Q (p.bind f) :=
  (RetOK.true p).bind fun a _ ↦ hf a
theorem RetOK.readN : ∀ n:ℕ,RetOK (fun xs:List E ↦ xs.length=n)
    (VerifierProgram.readScalars n)
  | 0 => RetOK.ret rfl
  | n + 1 => RetOK.bind_true fun _ ↦ (RetOK.readN n).bind fun xs hxs ↦
      RetOK.ret (by simp [hxs])
end
end LeanVM.Protocol.EndToEnd.Sound
namespace LeanVM.Protocol.EndToEnd.Front
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier CompPoly CMlPolynomialEval
open LeanVM.Protocol.EndToEnd.Sound (RetOK RetOK.ret RetOK.bind RetOK.bind_true)
open Finset
open scoped NNReal ENNReal
section
def castColumn {a b:ℕ} (h:a=b) (q:Column a):Column b :=
  ⟨Vector.cast (congrArg (2 ^ ·) h) q.values⟩
theorem holds_castColumn {a b:ℕ} (h:a=b) (c:StackClaim) (q:Column a) :
    StackClaim.Holds a c q↔StackClaim.Holds b c (castColumn h q):=by
  subst h
  simp [castColumn]
theorem sum_eqEval_mul {μ:ℕ} (z:Vector E μ) (q:Column μ) :
    ∑ x:Fin (2 ^ μ),eqEval z.toList (boolPoint μ x) * ofK (q.values.getD x 0) =
      eval₂Mle q.values (algebraMap K E) z:=by
  rw [eval₂Mle,evalMle_eq_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [eqEval_boolPoint,mul_comm]
  simp [CMlPolynomialEval.map,Vector.getD,x.isLt]
theorem retOK_sumcheck (count:ℕ) : ∀ (eqs:List (Option E)) (claim:E),
    RetOK (fun r:List E × E ↦ r.1.length=eqs.length) (Verifier.sumcheck claim count eqs)
  | [],_ => RetOK.ret rfl
  | _ :: eqs,_ => RetOK.bind_true fun _ ↦ RetOK.bind_true fun _ ↦
      (retOK_sumcheck count eqs _).bind fun r hr ↦ RetOK.ret (by simp [hr])
theorem retOK_keccakOpen (logSteps:ℕ) (claim:KeccakClaim) (first count:ℕ) (value:E) :
    RetOK (fun r:List E × List E × E ↦ r.1.length=qkeccakSlotBits)
      (keccakOpen logSteps claim first count value) :=
  (retOK_sumcheck 3 _ value).bind fun r hr ↦ RetOK.ret (by simpa using hr)
theorem retOK_verifyKeccak (logSteps:ℕ) (inst output:List E) (hi:4≤ inst.length) :
    RetOK (fun r:List Verifier.ColumnClaim × List E × List E ↦
      ∀ c∈r.1,c.column=qkeccak∧c.point.length=inst.length + 6)
      (verifyKeccak logSteps inst output):=by
  unfold verifyKeccak
  refine RetOK.bind_true fun _ ↦ RetOK.bind_true fun _ ↦ RetOK.bind_true fun _ ↦
    RetOK.bind_true fun _ ↦ ?_
  simp only [show 1 < keccakSegments from by decide,↓reduceIte]
  refine (retOK_keccakOpen _ _ _ _ _).bind fun r hr ↦ ?_
  obtain ⟨slot,weights,value⟩:=r
  refine RetOK.bind_true fun _ ↦ RetOK.bind_true fun _ ↦
    (RetOK.ret (Q:=fun cs:List Verifier.ColumnClaim ↦
      ∀ c∈cs,c.column=qkeccak∧c.point.length=inst.length + 6) ?_).bind fun cs hcs ↦ ?_
  · intro c hc
    simp only [List.mem_singleton] at hc
    subst hc
    refine ⟨rfl,?_⟩
    simp only [List.length_append,List.length_take,List.length_drop]
    rw [show (slot,weights,value).1=slot from rfl] at hr
    rw [hr,show qkeccakSlotBits=6 by decide]
    (clear * - hi; omega)
  · refine RetOK.bind_true fun r ↦ ?_
    obtain ⟨low,v⟩:=r
    refine RetOK.bind_true fun r ↦ ?_
    obtain ⟨slot',weights',value'⟩:=r
    exact RetOK.bind_true fun _ ↦ RetOK.bind_true fun _ ↦ RetOK.ret hcs
theorem retOK_verifyKeccak_count (logSteps:ℕ) (inst output:List E) :
    RetOK (fun r:List Verifier.ColumnClaim × List E × List E ↦ r.1.length≤1)
      (verifyKeccak logSteps inst output):=by
  unfold verifyKeccak
  refine RetOK.bind_true fun _ ↦ RetOK.bind_true fun _ ↦ RetOK.bind_true fun _ ↦
    RetOK.bind_true fun _ ↦ ?_
  simp only [show 1 < keccakSegments from by decide,↓reduceIte]
  refine RetOK.bind_true fun r ↦ ?_
  obtain ⟨slot,weights,value⟩:=r
  refine RetOK.bind_true fun _ ↦ RetOK.bind_true fun _ ↦
    (RetOK.ret (Q:=fun cs:List Verifier.ColumnClaim ↦ cs.length≤1) (by simp)).bind
      fun cs hcs ↦ ?_
  refine RetOK.bind_true fun r ↦ ?_
  obtain ⟨low,v⟩:=r
  refine RetOK.bind_true fun r ↦ ?_
  obtain ⟨slot',weights',value'⟩:=r
  exact RetOK.bind_true fun _ ↦ RetOK.bind_true fun _ ↦ RetOK.ret hcs
-- lvm (WP-2): `retOK_keccakPhase` (leanISA's `keccakPhaseClaims`) is not ported.
theorem retOK_sampleN : ∀ n:ℕ,RetOK (fun xs:List E ↦ xs.length=n)
    (VerifierProgram.sampleChallenges n)
  | 0 => RetOK.ret rfl
  | n + 1 => RetOK.bind_true fun _ ↦ (retOK_sampleN n).bind fun xs hxs ↦
      RetOK.ret (by simp [hxs])
theorem retOK_keccakPackRounds : ∀ (rs:List E) (value scale:E),
    RetOK (fun r:E × E × List E ↦ r.2.2.length=rs.length) (keccakPackRounds rs value scale)
  | [],_,_ => RetOK.ret rfl
  | _ :: rs,_,_ => RetOK.bind_true fun _ ↦ RetOK.bind_true fun _ ↦
      (retOK_keccakPackRounds rs _ _).bind fun r hr ↦ RetOK.ret (by simp [hr])
theorem retOK_verifyKeccakLayer (logSteps step:ℕ) (claim:KeccakClaim) :
    RetOK (fun c:KeccakClaim ↦ c.point.length=claim.point.length)
      (verifyKeccakLayer logSteps step claim):=by
  unfold verifyKeccakLayer
  refine RetOK.bind_true fun _ ↦ RetOK.bind_true fun _ ↦ RetOK.bind_true fun _ ↦ ?_
  refine (retOK_keccakPackRounds _ _ _).bind fun r hr ↦ ?_
  obtain ⟨value,scale,point⟩:=r
  refine RetOK.bind_true fun r ↦ ?_
  obtain ⟨localPoint,value'⟩:=r
  exact RetOK.bind_true fun _ ↦ RetOK.bind_true fun _ ↦ RetOK.bind_true fun _ ↦ RetOK.ret hr
theorem retOK_keccakLayers (logSteps:ℕ) : ∀ (steps:List ℕ) (claim:KeccakClaim),
    RetOK (fun c:KeccakClaim ↦ c.point.length=claim.point.length)
      (keccakLayers logSteps steps claim)
  | [],_ => RetOK.ret rfl
  | _ :: steps,_ => (retOK_verifyKeccakLayer _ _ _).bind fun c hc ↦
      (retOK_keccakLayers logSteps steps c).mono fun _ h ↦ h.trans hc
theorem retOK_verifyKeccak_point (logSteps:ℕ) (inst output:List E)
    (hi:4≤ inst.length) (hl:inst.length=logSteps) :
    RetOK (fun r:List Verifier.ColumnClaim × List E × List E ↦
      r.2.1.length=inst.length + 6∧r.2.2.length=64)
      (verifyKeccak logSteps inst output):=by
  unfold verifyKeccak
  refine (retOK_sampleN _).bind fun segment hseg ↦ RetOK.bind_true fun _ ↦
    RetOK.bind_true fun _ ↦ ?_
  refine (retOK_keccakLayers _ _ _).bind fun claim hclaim ↦ ?_
  simp only [show 1 < keccakSegments from by decide,↓reduceIte]
  refine RetOK.bind_true fun r ↦ ?_
  obtain ⟨slot,weights,value⟩:=r
  refine RetOK.bind_true fun _ ↦ RetOK.bind_true fun _ ↦ RetOK.bind_true fun _ ↦ ?_
  refine (retOK_sumcheck 3 _ _).bind fun r hr ↦ ?_
  obtain ⟨low,v⟩:=r
  refine (retOK_keccakOpen _ _ _ _ _).bind fun r hr' ↦ ?_
  obtain ⟨slot',weights',value'⟩:=r
  refine (RetOK.readN _).bind fun slices hs ↦ RetOK.bind_true fun _ ↦ RetOK.ret ⟨?_,?_⟩
  · simp only [List.length_append,List.length_take] at hr hr' ⊢
    rw [hclaim]
    simp only [keccakFirstClaim,List.length_append,List.length_drop,List.length_replicate]
      at hr ⊢
    rw [hseg,hr,hr',show qkeccakSlotBits=6 by decide,
      show keccakSegmentBits=1 by decide]
    (clear * - hi hl; omega)
  · exact hs
theorem boolPoint_succ (n x:ℕ) :
    boolPoint (n + 1) x=(if x.testBit 0 then 1 else 0) :: boolPoint n (x / 2):=by
  simp only [boolPoint,List.range_succ_eq_map,List.map_cons,List.map_map]
  congr 1
  refine List.map_congr_left fun i _ ↦ ?_
  simp [Nat.testBit_succ]
theorem eqAt_eq_eqEval : ∀ (pt:List E) (x:ℕ),
    KeccakGkr.eqAt pt x=eqEval pt (boolPoint pt.length x)
  | [],x => by simp [eqEval]
  | r :: rs,x => by
    rw [KeccakGkr.eqAt_cons,eqAt_eq_eqEval rs (x / 2),List.length_cons,boolPoint_succ,
      eqEval_eq_list_prod,eqEval_eq_list_prod,List.zipWith_cons_cons,List.prod_cons,
      Nat.testBit_zero]
    congr 1
    by_cases h:x % 2=1
    · simp only [h,↓reduceIte,decide_true]
      rw [add_comm 1 r,add_assoc,CharTwo.add_self_eq_zero,add_zero]
    · simp [h]
theorem keccakZero_eqAt : ∀ (pt:List E) (x:ℕ),KeccakZero.eqAt pt x=KeccakGkr.eqAt pt x
  | [],_ => rfl
  | r :: rs,x => by
    rw [KeccakZero.eqAt,KeccakGkr.eqAt_cons,keccakZero_eqAt rs,CharTwo.sub_eq_add]
theorem eval₂Mle_eq_sum_eqAt {n:ℕ} (v:Vector K (2 ^ n)) (z:Vector E n) :
    eval₂Mle v (algebraMap K E) z =
      ∑ x∈range (2 ^ n),KeccakGkr.eqAt z.toList x * ofK (v.getD x 0):=by
  rw [← sum_eqEval_mul z ⟨v⟩,Finset.sum_range]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [eqAt_eq_eqEval,Vector.length_toList]
end
end LeanVM.Protocol.EndToEnd.Front
end
/-!
# Generic tools for the `CH`/`KS` phases
* `specWithRet`: a specification's postcondition strengthened by a fact every return satisfies
  (`RetOK`), e.g. the lengths `verifyKeccak` returns.
* `RingColTrue h col (target, W)`: the ring-switched claim on a `2^(h+6)`-word block column,
  `target = Σ_n W(n)·col(n)` (the claim V_S places as `⟨blk, ring.2, ring.1⟩`); **`ringCol_iff`**: it
  holds iff `Σ_i x^i Φ(s_i − ẑ_i(pt)) = 0` (leanVM's `ringClaim_holds_iff` on a block).
* **`ringColSpec`**: `ringSwitch pt sv` from doom of `slicesTrue ∧ R` to doom of `RingColTrue ∧ R`,
  six challenges at `L₀/|E|` each (leanVM's `ringSpecOf` with `R` for the column claims).
* `ZeroAlive`, **`zero_escape`**: a multilinear zero test with a carried predicate, `1/|E|` per
  coordinate (leanVM's `zt_escape`, any number of coordinates).
-/
set_option autoImplicit false
namespace Lvm.KG
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.Ring Finset
open scoped ENNReal
def specWithRet {α:Type} {p:VerifierProgram α} {Pre:List Ev→Prop}
    {Post:α→List Ev→Prop} {εmax L T:ℝ≥0∞} (S:Spec p Pre Post εmax L T) {Q:α→Prop}
    (hQ:RetOK Q p):Spec p Pre (fun a h ↦ Q a∧Post a h) εmax L T :=
  { S with post:=fun hl ha hD ↦ ⟨hQ _ _ ha,S.post hl ha hD⟩ }
def RingColTrue (h:ℕ) (col:ℕ→K) (ring:E × (List E→E)):Prop :=
  ring.1 = ∑ n∈range (2 ^ (h + 6)),ring.2 (boolPoint (h + 6) n) * ofK (col n)
theorem pair_ringCol (h:ℕ) (col:ℕ→K) {pt ch:List E} (hpt:pt.length=h + 6)
    (hch:ch.length=6) :
    ∑ n∈range (2 ^ (h + 6)),ringWeight pt (boolPoint (h + 6) n) (ringCoefficients ch) * ofK (col n) =
      ∑ i:Fin 64,ringW i * phiMap (sliceExt h col pt i) ch:=by
  simp only [ringWeight_eq_sum,length_ringCoefficients,Finset.sum_mul]
  rw [Finset.sum_comm]
  have e : ∀ k∈range 64,∑ n∈range (2 ^ (h + 6)),
      (ringCoefficients ch).getD k 0 * eqEval (pt.map (· ^ 2 ^ k)) (boolPoint (h + 6) n) *
        ofK (col n) =
      (ringCoefficients ch).getD k 0 * ∑ i:Fin 64,ringW i * sliceExt h col pt i ^ 2 ^ k:=by
    intro k _
    rw [← colExt_frob,colExt,Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hl:(pt.map (· ^ 2 ^ k)).length=h + 6:=by rw [List.length_map,hpt]
    rw [← hl,eqEval_boolPoint_eqAt]
    ring
  rw [Finset.sum_congr rfl e]
  simp only [phiMap_eq_sum hch,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
theorem ringCol_iff (h:ℕ) (col:ℕ→K) {pt sv ch:List E} (hpt:pt.length=h + 6)
    (hsv:sv.length=64) (hch:ch.length=6) :
    RingColTrue h col (polyEval (sv.map (phiMap · ch)) gen,
        fun rPrime ↦ ringWeight pt rPrime (ringCoefficients ch)) ↔
      ∑ i:Fin 64,ringW i * phiMap (ringErr h col pt sv i) ch=0:=by
  unfold RingColTrue
  simp only
  rw [pair_ringCol h col hpt hch,ringTarget_eq_sum sv ch hsv]
  simp only [ringErr,phiMap_sub,mul_sub,Finset.sum_sub_distrib]
  rw [sub_eq_zero]
variable {β:Type} {C:List Ev→Set β}
def RingAliveC (h:ℕ) (col:β→ℕ→K) (R:β→Prop) (pt sv acc:List E) (q:β):Prop :=
  R q ∧ ∀ k < 2 ^ (6 - acc.length),
    frobPair Finset.univ ringW (fun i ↦ frobMap (stagesOf acc) (ringErr h (col q) pt sv i)) k=0
/-- A coefficient's escape (leanVM's `ring_escape`). -/
theorem ringC_escape (h:ℕ) (col:β→ℕ→K) (R:β→Prop) (pt sv acc:List E) (q:β)
    (hq : ¬ RingAliveC h col R pt sv acc q) :
    avgE (fun c ↦ indE (RingAliveC h col R pt sv (acc ++ [c]) q))≤errE 1:=by
  classical
  have hzero:avgE (fun _:E ↦ indE False)≤errE 1 :=
    (avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le
  by_cases hG:R q
  swap
  · exact (avgE_mono fun c ↦ indE_mono (q:=False) fun hc ↦ hG hc.1).trans hzero
  let b:Fin 64→E:=fun i ↦ frobMap (stagesOf acc) (ringErr h (col q) pt sv i)
  rcases Nat.lt_or_ge acc.length 6 with hlen | hlen
  · let M:=2 ^ (5 - acc.length)
    have h2M:2 * M=2 ^ (6 - acc.length):=by
      simp only [M,← pow_succ']
      congr 1
      (clear * - hlen; omega)
    have hex : ∃ k < 2 * M,frobPair Finset.univ ringW b k≠0:=by
      by_contra hall
      simp only [not_exists,not_and,not_not] at hall
      exact hq ⟨hG,fun k hk ↦ hall k (by rw [h2M]; exact hk)⟩
    have hcard:=card_stage_zero_le_one Finset.univ ringW b M hex
    calc avgE (fun c ↦ indE (RingAliveC h col R pt sv (acc ++ [c]) q))
        ≤ avgE (fun c ↦ indE (∀ k < M,
            frobPair Finset.univ ringW (fun i ↦ b i + c * b i ^ 2 ^ M) k=0)) :=
          avgE_mono fun c ↦ indE_mono fun hc k hk ↦ by
            have h':=hc.2 k (by
              rw [List.length_append,List.length_singleton]
              simp only [M] at hk
              rwa [show 6 - (acc.length + 1)=5 - acc.length by (clear * - hlen hex; omega)])
            rw [stagesOf_snoc acc c hlen] at h'
            simp only [frobMap_append] at h'
            exact h'
      _=(Fintype.card E:ℝ≥0∞)⁻¹ * ((Finset.univ.filter fun c:E ↦ ∀ k < M,
            frobPair Finset.univ ringW (fun i ↦ b i + c * b i ^ 2 ^ M) k=0).card:ℝ≥0∞) :=
          (card_filter_eq_avgE _).symm
      _≤(Fintype.card E:ℝ≥0∞)⁻¹ * 1:=by
          gcongr
          exact_mod_cast hcard
      _=errE 1:=by rw [mul_one,errE,Nat.cast_one,one_mul]
  · refine (avgE_mono fun c ↦ indE_mono (q:=False) fun hc ↦ hq ⟨hG,fun k hk ↦ ?_⟩).trans hzero
    have h':=hc.2 k (by
      rw [List.length_append,List.length_singleton]
      rwa [show 6 - (acc.length + 1)=6 - acc.length by (clear * - hlen; omega)])
    rwa [stagesOf_snoc_of_le acc c hlen] at h'
variable [Finite β] {L₀:ℕ}
theorem ringSwitch_eq' (point sv:List E) :
    ringSwitch point sv=VerifierProgram.sampleChallenges 6 >>= fun ch ↦
      VerifierProgram.ret (polyEval (sv.map (phiMap · ch)) gen,
        fun rPrime ↦ ringWeight point rPrime (ringCoefficients ch)):=rfl
noncomputable def ringColSpec (hst:Stable C) (hcard : ∀ h,(C h).ncard≤L₀) (h:ℕ)
    (col:β→ℕ→K) (R:β→Prop) {εmax T:ℝ≥0∞} (pt sv:List E)
    (hl:pt.length=h + 6∧sv.length=64) :
    Spec (ringSwitch pt sv) (Doomed C (fun q ↦ slicesTrue h (col q) pt sv∧R q))
      (fun r hist ↦ Doomed C (fun q ↦ RingColTrue h (col q) r∧R q) hist) εmax
      ((∑ _i∈range 6,(L₀:ℝ≥0∞) * errE 1) + T) T :=
  Spec.congr (ringSwitch_eq' pt sv).symm <|
    ((doomSampleN hst hcard (fun acc q ↦ RingAliveC h col R pt sv acc q) (fun _ ↦ errE 1)
        (fun acc q hq ↦ ringC_escape h col R pt sv acc q hq) 6 []).mono
        (fun _ hd q hq ⟨hR,hπ⟩ ↦ hd q hq ⟨by
          refine ⟨hl.1,hl.2,fun i hi ↦ ?_⟩
          have hδ:=ringSwitch_injective (fun i ↦ ringErr h (col q) pt sv i)
            (fun k hk ↦ hπ k (by simpa using hk)) ⟨i,hi⟩
          exact sub_eq_zero.mp hδ,hR⟩)
        (fun _ _ h ↦ h) le_rfl (by simp) le_rfl).bind' fun ch ↦
      (Spec.ret _).mono (fun _ hd ↦ by
          intro q hq ⟨hclaim,hR⟩
          refine hd.2 q hq ?_
          have h6:ch.length=6:=by simpa using hd.1
          refine ⟨hR,fun k hk ↦ ?_⟩
          rw [List.nil_append,h6,Nat.sub_self,pow_zero,Nat.lt_one_iff] at hk
          subst hk
          have:=(ringCol_iff h (col q) hl.1 hl.2 h6).mp hclaim
          simpa only [List.nil_append,frobPair,pow_zero,pow_one,phiMap_eq_frobMap] using this)
        (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
noncomputable def zE (n i:ℕ):ℝ≥0∞ := if i < n then errE 1 else 1
omit [Finite β] in
/-- **A zero-test coordinate's escape**, carrying `R` (leanVM's `zt_escape`, `n` coordinates). -/
theorem zero_escape (δ:β→ℕ→E) (R:β→Prop) (n:ℕ) (acc:List E) (q:β)
    (hq : ¬ (ZeroOn (δ q) acc n∧R q)) :
    avgE (fun c ↦ indE (ZeroOn (δ q) (acc ++ [c]) n∧R q))≤zE n acc.length:=by
  unfold zE
  split_ifs with hn
  · by_cases hR:R q
    · exact (avgE_mono fun c ↦ indE_mono fun hc ↦ hc.1).trans
        (zeroOn_escape (δ q) hn fun h ↦ hq ⟨h,hR⟩)
    · exact (avgE_mono fun c ↦ indE_mono (q:=False) fun h ↦ hR h.2).trans
        ((avgE_le_of_le fun c ↦ (indE_of_not not_false).le).trans zero_le)
  · exact avgE_indE_le_one _
theorem sum_zE {n m:ℕ} (hm:m≤n) (L₀:ℕ) :
    ∑ i∈range m,(L₀:ℝ≥0∞) * zE n (0 + i)=m * (L₀ * errE 1):=by
  rw [Finset.sum_congr rfl fun i hi ↦ by
    rw [zE,if_pos (by have:=Finset.mem_range.1 hi; (clear * - hm this; omega))]]
  simp
noncomputable def zeroSpec (hst:Stable C) (hcard : ∀ h,(C h).ncard≤L₀) (δ:β→ℕ→E)
    (R:β→Prop) {n m:ℕ} (hm:m≤n) {εmax T:ℝ≥0∞} :
    Spec (VerifierProgram.sampleChallenges m) (Doomed C (fun q ↦ ZeroOn (δ q) [] n∧R q))
      (fun pt hist ↦ pt.length=m∧Doomed C (fun q ↦ ZeroOn (δ q) pt n∧R q) hist) εmax
      (m * (L₀ * errE 1) + T) T :=
  (doomSampleN hst hcard (fun acc q ↦ ZeroOn (δ q) acc n∧R q) (zE n)
      (fun acc q hq ↦ zero_escape δ R n acc q hq) m []).mono (fun _ h ↦ h)
    (fun _ _ h ↦ by simpa using h) le_rfl (by rw [List.length_nil,sum_zE hm]) le_rfl
end Lvm.KG
end
