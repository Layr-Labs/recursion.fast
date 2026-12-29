import BitGrade
import PackedIndexKeys
import BipartiteBank
import Batteries.Tactic.OpenPrivate

section BroadPackedBundle0303Part1
section ScopePackedRagged

namespace Packed674.JointBinding
open RecursionFast Lvm.Bip Lvm6.Params17BS Lvm6.Whir
open Lvm.FS (Bytes qb toQ dg win FullBad fullBadCount not_fullBad_nil not_fullBad_of_append
  full_bad_step_frac chalOf chalOf_sum)
open Multiproof.TruncatedMerkle (trimDigest trimDigest_idempotent satisfying mem_satisfying
  card_fiber_le card_trim_fiber card_filter_mem_le trimFiberCap)
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8000
set_option exponentiation.threshold 10000
attribute [local irreducible] Finset.univ

-- Classify malformed requests too. The extractor indexes them by length and header.
def height (t : Nat) := if t = 0 then 24 else 22
def bytes (t d : Nat) :=
  if d = 0 then 32 else BitGrade.grade t (height t - d)

theorem bytes_ok (t d : Nat) :
    (0 ≤ bytes t d ∧ bytes t d < 23) ∨ bytes t d = 31 ∨ bytes t d = 32 := by
  unfold bytes
  split
  · exact .inr (.inr rfl)
  · exact (BitGrade.range _ _).imp_right Or.inl

def classify (q : ByteArray) : Option (Bool × Nat × Nat × Nat × Nat) := do
  guard (IsMerkleSize q.size)
  let (_,n) ← mchgHdr5Parts q
  let t := n / 2^29
  let i := n % 2^29
  let d := i.log2
  guard (t < 3 ∧ 1 ≤ i ∧ d ≤ height t ∧ i - 2^d < 2^d)
  return (decide (q.size = 69),t,d,i - 2^d,bytes t d)

theorem classify_bounds {q : ByteArray} {isInt : Bool} {tree d j bw : ℕ}
    (h : classify q = some (isInt, tree, d, j, bw)) :
    tree < 3 ∧ d ≤ height tree ∧ j < 2 ^ d ∧ bw = bytes tree d ∧
      (IsMerkleSize q.size) := by
  simp only [classify,guard,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at h
  split_ifs at h <;> simp_all [Prod.mk.injEq]
  grind

theorem parent_top : ∀ tree d, tree < 3 → 1 ≤ d → d ≤ height tree →
    bytes tree d = mchgTopBytes → mchgTopBytes ≤ bytes tree (d - 1) := by
  intro t d ht hd hi eq
  change bytes t d = 31 at eq
  change 31 ≤ bytes t (d-1)
  rw [bytes,if_neg (by omega)] at eq
  rw [bytes]
  split
  · decide
  · rw [show height t - (d-1) = height t - d + 1 by omega,BitGrade.top _ _ eq]

end Packed674.JointBinding

end ScopePackedRagged

section ScopePackedRaggedTop

-- Specialized from #674 BipartiteMerkle for the packed heap addresses.
namespace Packed674.JointBinding
open RecursionFast Lvm.Bip Lvm6.Params17BS Lvm6.Whir
open Lvm.FS (Bytes qb toQ dg win FullBad fullBadCount not_fullBad_nil not_fullBad_of_append
  full_bad_step_frac chalOf chalOf_sum)
open Multiproof.TruncatedMerkle (trimDigest trimDigest_idempotent satisfying mem_satisfying
  card_fiber_le card_trim_fiber card_filter_mem_le trimFiberCap)
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8000
set_option exponentiation.threshold 10000
attribute [local irreducible] Finset.univ

open Classical in
/-- Digests exposed at MCHG node `(tree, d, j)` (`1 ≤ d ≤ H`, width `bw = bytes tree d`) by log `L`:
all earlier answers at `(tree, d, j)` plus child `j % 2` of all earlier parent queries at `(tree, d - 1, j / 2)`. -/
noncomputable def ragExposedMchg (L : Log) (tree d j : ℕ) : Finset Digest :=
  let bw := bytes tree d
  ((L.filter fun e => match classify e.1 with
      | some (_, t, d', j', _) => decide (t = tree ∧ d' = d ∧ j' = j)
      | none => false).map fun e => trimMchg bw e.2).toFinset ∪
  ((L.filter fun e => match classify e.1 with
      | some (true, t, d', j', _) => decide (t = tree ∧ d' = d - 1 ∧ j' = j / 2)
      | _ => false).map fun e => childMchg bw e.1 (j % 2)).toFinset

/-- Predicate: query `q` is a top-band MCHG query (`bw ≥ mchgTopBytes`, i.e., `d = 0` or `bw = mchgTopBytes`). -/
def ragIsTopMchg (q : ByteArray) : Bool :=
  match classify q with
  | some (_, _, _, _, bw) => decide (mchgTopBytes ≤ bw)
  | none => false

/-- Count of top-band MCHG queries (`bw ∈ {32, mchgTopBytes}`) in `L`. -/
def ragMTop (L : Log) : ℕ := (L.filter fun e => ragIsTopMchg e.1).length

@[simp] theorem mTop_nil : ragMTop [] = 0 := rfl

theorem ragMTop_snoc (L : Log) (q : ByteArray) (a : Digest) :
    ragMTop (L ++ [(q, a)]) = ragMTop L + if ragIsTopMchg q = true then 1 else 0 := by
  unfold ragMTop; rw [List.filter_append, List.length_append]
  cases h : ragIsTopMchg q <;> simp [h]

theorem ragMTop_le_length (L : Log) : ragMTop L ≤ L.length := List.length_filter_le _ _

/-- Step `t` of `L` is a hit at MCHG node `(tree, d)` (`1 ≤ d ≤ H`). -/
def ragIsMchgHitAt (Lprev : Log) (tree d : ℕ) (q : ByteArray) (a : Digest) : Prop :=
  ∃ isInt j, classify q = some (isInt, tree, d, j, bytes tree d) ∧
    trimMchg (bytes tree d) a ∈ ragExposedMchg Lprev tree d j

/-- Top-band `mchgTopBytes` bad event: any step in `L` hits an exposed target at a top-band depth (`C = 1`). -/
def ragBadTop28 (L : Log) : Prop :=
  ∃ t : ℕ, ∃ (ht : t < L.length), ∃ tree d,
    1 ≤ d ∧ bytes tree d = mchgTopBytes ∧ ragIsMchgHitAt (L.take t) tree d L[t].1 L[t].2

theorem ragNot_badTop28_nil : ¬ ragBadTop28 [] := by
  rintro ⟨_, ht, _⟩; simp at ht

theorem ragNot_badTop28_of_append {L suffix : Log} (h : ¬ ragBadTop28 (L ++ suffix)) : ¬ ragBadTop28 L := by
  rintro ⟨t, ht, tree, d, hd1, h28, hhit⟩
  apply h
  refine ⟨t, by simp; omega, tree, d, hd1, h28, ?_⟩
  rwa [List.take_append_of_le_length (by omega), List.getElem_append_left ht]

theorem ragBadTop28_snoc_iff {L : Log} {q : ByteArray} {a : Digest} :
    ragBadTop28 (L ++ [(q, a)]) ↔
      ragBadTop28 L ∨ ∃ tree d, 1 ≤ d ∧ bytes tree d = mchgTopBytes ∧ ragIsMchgHitAt L tree d q a := by
  constructor
  · rintro ⟨t, ht, tree, d, hd1, h28, hhit⟩
    have hlen : (L ++ [(q, a)]).length = L.length + 1 := by simp
    by_cases hlt : t < L.length
    · left
      rw [List.take_append_of_le_length (by omega), List.getElem_append_left hlt] at hhit
      exact ⟨t, hlt, tree, d, hd1, h28, hhit⟩
    · right
      have htL : t = L.length := by omega
      subst t
      rw [List.take_left, List.getElem_concat_length rfl] at hhit
      exact ⟨tree, d, hd1, h28, hhit⟩
  · rintro (⟨t, ht, tree, d, hd1, h28, hhit⟩ | ⟨tree, d, hd1, h28, hhit⟩)
    · refine ⟨t, by simp; omega, tree, d, hd1, h28, ?_⟩
      rwa [List.take_append_of_le_length (by omega), List.getElem_append_left ht]
    · refine ⟨L.length, by simp, tree, d, hd1, h28, ?_⟩
      rwa [List.take_left, List.getElem_concat_length rfl]

theorem ragCountP_disjoint_add {α : Type} (p q r : α → Bool)
    (hp : ∀ x, p x = true → r x = true)
    (hq : ∀ x, q x = true → r x = true)
    (hdisj : ∀ x, p x = true → q x = false) :
    ∀ l : List α, (l.filter p).length + (l.filter q).length ≤ (l.filter r).length
  | [] => Nat.le_refl 0
  | x :: xs => by
    have ih := ragCountP_disjoint_add p q r hp hq hdisj xs
    cases hpx : p x
    · cases hqx : q x
      · simp only [List.filter_cons, hpx, hqx, Bool.false_eq_true, ↓reduceIte]
        cases r x <;> simp <;> omega
      · have hrx := hq x hqx
        simp only [List.filter_cons, hpx, hqx, hrx, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        omega
    · have hqx := hdisj x hpx
      have hrx := hp x hpx
      simp only [List.filter_cons, hpx, hqx, hrx, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      omega

open Classical in
theorem ragCard_exposedMchg_le_mTop {L : Log} {tree d j : ℕ}
    (ht : tree < 3) (hd1 : 1 ≤ d) (hd2 : d ≤ height tree) (h28 : bytes tree d = mchgTopBytes) :
    (ragExposedMchg L tree d j).card ≤ ragMTop L := by
  unfold ragExposedMchg ragMTop
  refine (Finset.card_union_le _ _).trans ?_
  refine (Nat.add_le_add ((List.toFinset_card_le _).trans (by rw [List.length_map]))
    ((List.toFinset_card_le _).trans (by rw [List.length_map]))).trans ?_
  refine ragCountP_disjoint_add _ _ _ ?_ ?_ ?_ L
  · intro e he
    cases hm : classify e.1 with
    | none => simp [hm] at he
    | some v =>
      rcases v with ⟨isInt, t, d', j', bw⟩
      simp only [hm, decide_eq_true_eq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      have hb := (classify_bounds hm).2.2.2.1
      unfold ragIsTopMchg; rw [hm, hb, h28]; exact decide_eq_true le_rfl
  · intro e he
    cases hm : classify e.1 with
    | none => simp [hm] at he
    | some v =>
      rcases v with ⟨isInt, t, d', j', bw⟩
      cases isInt
      · simp [hm] at he
      · simp only [hm, decide_eq_true_eq] at he
        obtain ⟨rfl, hd', rfl⟩ := he
        have hb := (classify_bounds hm).2.2.2.1
        have hge : mchgTopBytes ≤ bytes t (d - 1) := parent_top t d ht hd1 hd2 h28
        unfold ragIsTopMchg; rw [hm, hb, hd']; exact decide_eq_true hge
  · intro e he
    cases hm : classify e.1 with
    | none => simp [hm] at he
    | some v =>
      rcases v with ⟨isInt, t, d', j', bw⟩
      simp only [hm, decide_eq_true_eq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      cases isInt <;> simp; omega

open Classical in
theorem ragCard_badTop28_snoc {L : Log} {q : ByteArray} (old : ¬ ragBadTop28 L) :
    (satisfying fun a : Digest => ragBadTop28 (L ++ [(q, a)])).card ≤
      match classify q with
      | some (_, _, d, _, bw) => if bw = mchgTopBytes ∧ 1 ≤ d then ragMTop L * 2 ^ (8 * (32 - mchgTopBytes)) else 0
      | none => 0 := by
  cases hm : classify q with
  | none =>
    refine Nat.le_of_eq (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun a _ hbad => ?_))
    rcases ragBadTop28_snoc_iff.mp hbad with h1 | ⟨tree, d, _, _, isInt, j, hmq, _⟩
    · exact old h1
    · rw [hm] at hmq; cases hmq
  | some v =>
    rcases v with ⟨isInt, tree, d, j, bw⟩
    dsimp only
    by_cases hcond : bw = mchgTopBytes ∧ 1 ≤ d
    · rw [ite_eq_left hcond]
      obtain ⟨rfl, hd1⟩ := hcond
      have hb := classify_bounds hm
      have h28 : bytes tree d = mchgTopBytes := hb.2.2.2.1.symm
      have hge23 : 23 ≤ mchgTopBytes := by unfold mchgTopBytes; split_ifs <;> decide
      have hsub : (satisfying fun a : Digest => ragBadTop28 (L ++ [(q, a)])) ⊆
          satisfying fun a : Digest => trimMchg mchgTopBytes a ∈ ragExposedMchg L tree d j := by
        intro a ha
        rw [mem_satisfying]
        rcases ragBadTop28_snoc_iff.mp ((mem_satisfying _ a).mp ha) with h1 | ⟨t', d', _, _, isInt', j', hmq, hmem⟩
        · exact (old h1).elim
        · rw [hm, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at hmq
          obtain ⟨rfl, rfl, rfl, rfl, hbw⟩ := hmq
          rwa [h28] at hmem
      calc (satisfying fun a : Digest => ragBadTop28 (L ++ [(q, a)])).card
          ≤ (satisfying fun a : Digest => trimMchg mchgTopBytes a ∈ ragExposedMchg L tree d j).card := Finset.card_le_card hsub
        _ ≤ (ragExposedMchg L tree d j).card * 2 ^ (8 * (32 - mchgTopBytes)) :=
            card_filter_mem_le (trimMchg mchgTopBytes) (ragExposedMchg L tree d j) (2 ^ (8 * (32 - mchgTopBytes)))
              (card_trimMchg_fiber hge23)
        _ ≤ ragMTop L * 2 ^ (8 * (32 - mchgTopBytes)) :=
            Nat.mul_le_mul_right _ (ragCard_exposedMchg_le_mTop hb.1 hd1 hb.2.1 h28)
    · rw [ite_eq_right hcond]
      refine Nat.le_of_eq (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun a _ hbad => ?_))
      rcases ragBadTop28_snoc_iff.mp hbad with h1 | ⟨t', d', hd1', h28', isInt', j', hmq, _⟩
      · exact old h1
      · rw [hm, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at hmq
        obtain ⟨_, rfl, rfl, _, hbw⟩ := hmq
        exact hcond ⟨hbw.trans h28', hd1'⟩

end Packed674.JointBinding

end ScopePackedRaggedTop

section ScopePackedRaggedPool

-- Specialized from #674 BipartiteMerkle for the packed heap addresses.
namespace Packed674.JointBinding
open RecursionFast Lvm.Bip Lvm6.Params17BS Lvm6.Whir
open Lvm.FS (Bytes qb toQ dg win FullBad fullBadCount not_fullBad_nil not_fullBad_of_append
  full_bad_step_frac chalOf chalOf_sum)
open Multiproof.TruncatedMerkle (trimDigest trimDigest_idempotent satisfying mem_satisfying
  card_fiber_le card_trim_fiber card_filter_mem_le trimFiberCap)
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8000
set_option exponentiation.threshold 10000
attribute [local irreducible] Finset.univ

/-- `q` is a query at node `(tree, d, j)` whose trimmed answer hits `ragExposedMchg L tree d j`. -/
def ragIsMchgHitAtNode (L : Log) (tree d j : ℕ) (q : ByteArray) (a : Digest) : Prop :=
  ∃ isInt, classify q = some (isInt, tree, d, j, bytes tree d) ∧
    trimMchg (bytes tree d) a ∈ ragExposedMchg L tree d j

open Classical in
/-- Distinct nodes `j < 2^d` at `(tree, d)` that experienced an MCHG hit along `L`. -/
noncomputable def ragMchgHitNodes (tree d : ℕ) (L : Log) : Finset ℕ :=
  (Finset.range (2 ^ d)).filter fun j =>
    ∃ t < L.length, match L[t]? with
      | some (q, a) => ragIsMchgHitAtNode (L.take t) tree d j q a
      | none => False

open Classical in
/-- Number of distinct hit nodes at `(tree, d)` along `L`. -/
noncomputable def ragMchgNodeHits (tree d : ℕ) (L : Log) : ℕ := (ragMchgHitNodes tree d L).card

theorem ragMchgHitNodes_nil (tree d : ℕ) : ragMchgHitNodes tree d [] = ∅ := by
  simp [ragMchgHitNodes]

theorem ragMchgNodeHits_nil (tree d : ℕ) : ragMchgNodeHits tree d [] = 0 := by
  simp [ragMchgNodeHits, ragMchgHitNodes_nil]

open Classical in
theorem ragMchgHitNodes_snoc_hit {tree d j : ℕ} {L : Log} {q : ByteArray} {a : Digest}
    (hj : j < 2 ^ d) (hhit : ragIsMchgHitAtNode L tree d j q a) :
    ragMchgHitNodes tree d (L ++ [(q, a)]) = insert j (ragMchgHitNodes tree d L) := by
  ext j'
  simp only [ragMchgHitNodes, Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
    List.length_append, List.length_singleton]
  constructor
  · rintro ⟨hj', t, ht, hm⟩
    by_cases htl : t < L.length
    · right
      rw [List.getElem?_append_left htl, List.take_append_of_le_length (by omega)] at hm
      exact ⟨hj', t, htl, hm⟩
    · have hteq : t = L.length := by omega
      subst hteq
      rw [List.getElem?_concat_length, List.take_left] at hm
      obtain ⟨_, hmq1, _⟩ := hhit
      obtain ⟨_, hmq2, _⟩ := hm
      rw [hmq1, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at hmq2
      left; exact hmq2.2.2.2.1.symm
  · rintro (rfl | ⟨hj', t, htl, hm⟩)
    · refine ⟨hj, L.length, by omega, ?_⟩
      rw [List.getElem?_concat_length, List.take_left]
      exact hhit
    · refine ⟨hj', t, by omega, ?_⟩
      rw [List.getElem?_append_left htl, List.take_append_of_le_length (by omega)]
      exact hm

open Classical in
theorem ragMchgHitNodes_snoc_nohit {tree d : ℕ} {L : Log} {q : ByteArray} {a : Digest}
    (hno : ∀ j, ¬ ragIsMchgHitAtNode L tree d j q a) :
    ragMchgHitNodes tree d (L ++ [(q, a)]) = ragMchgHitNodes tree d L := by
  ext j'
  simp only [ragMchgHitNodes, Finset.mem_filter, Finset.mem_range, List.length_append, List.length_singleton]
  constructor
  · rintro ⟨hj', t, ht, hm⟩
    by_cases htl : t < L.length
    · rw [List.getElem?_append_left htl, List.take_append_of_le_length (by omega)] at hm
      exact ⟨hj', t, htl, hm⟩
    · have hteq : t = L.length := by omega
      subst hteq
      rw [List.getElem?_concat_length, List.take_left] at hm
      exact (hno j' hm).elim
  · rintro ⟨hj', t, htl, hm⟩
    refine ⟨hj', t, by omega, ?_⟩
    rw [List.getElem?_append_left htl, List.take_append_of_le_length (by omega)]
    exact hm

open Classical in
theorem ragMchgHitNodes_subset_append (tree d : ℕ) {L suffix : Log} :
    ragMchgHitNodes tree d L ⊆ ragMchgHitNodes tree d (L ++ suffix) := by
  intro j hj
  simp only [ragMchgHitNodes, Finset.mem_filter, Finset.mem_range] at hj ⊢
  obtain ⟨hj2, t, htl, hm⟩ := hj
  refine ⟨hj2, t, by simp; omega, ?_⟩
  rw [List.getElem?_append_left htl, List.take_append_of_le_length (by omega)]
  exact hm

/-- Un-deduplicated query pool count at `(tree, d, j)`: self queries at `(tree, d, j)` plus
parent internal queries at `(tree, d - 1, j / 2)`. -/
def ragMchgNodePool (tree d j : ℕ) (L : Log) : ℕ :=
  (L.filter fun e => match classify e.1 with
    | some (_, t, d', j', _) => decide (t = tree ∧ d' = d ∧ j' = j)
    | none => false).length +
  (L.filter fun e => match classify e.1 with
    | some (true, t, d', j', _) => decide (t = tree ∧ d' = d - 1 ∧ j' = j / 2)
    | _ => false).length

open Classical in
theorem ragCard_exposedMchg_le_nodePool {L : Log} {tree d j : ℕ} :
    (ragExposedMchg L tree d j).card ≤ ragMchgNodePool tree d j L := by
  unfold ragExposedMchg ragMchgNodePool
  refine (Finset.card_union_le _ _).trans ?_
  refine Nat.add_le_add ?_ ?_
  · refine (List.toFinset_card_le _).trans ?_; rw [List.length_map] <;> exact le_rfl
  · refine (List.toFinset_card_le _).trans ?_; rw [List.length_map] <;> exact le_rfl

/-- Truncated MCHG depth list `(tree, d)` across all 3 trees with `bytes tree d < mchgTopBytes`. -/
def ragMchgTruncDepths : List (ℕ × ℕ) :=
  (List.range 3).flatMap fun tree =>
    ((List.range (height tree)).map fun k => (tree, k + 1)).filter fun p =>
      decide (bytes p.1 p.2 < mchgTopBytes)

theorem ragMem_mchgTruncDepths {tree d : ℕ} (ht : tree < 3) (hd1 : 1 ≤ d) (hd2 : d ≤ height tree)
    (hlt : bytes tree d < mchgTopBytes) : (tree, d) ∈ ragMchgTruncDepths := by
  unfold ragMchgTruncDepths
  rw [List.mem_flatMap]
  refine ⟨tree, List.mem_range.mpr ht, ?_⟩
  rw [List.mem_filter]
  refine ⟨List.mem_map.mpr ⟨d - 1, List.mem_range.mpr (by omega), by ext <;> dsimp <;> omega⟩,
    decide_eq_true hlt⟩

end Packed674.JointBinding

end ScopePackedRaggedPool

section ScopePackedMeanBank

namespace Packed674.JointBinding
open RecursionFast Lvm.Bip Lvm6.Params17BS Lvm6.Whir
open Lvm.FS (Bytes qb toQ dg win FullBad fullBadCount not_fullBad_nil not_fullBad_of_append
  full_bad_step_frac chalOf chalOf_sum)
open Multiproof.TruncatedMerkle (trimDigest trimDigest_idempotent satisfying mem_satisfying
  card_fiber_le card_trim_fiber card_filter_mem_le trimFiberCap)
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8000
set_option exponentiation.threshold 10000
attribute [local irreducible] Finset.univ

def baseAllow (t : ℕ) : ℕ := if t = 0 then 112020 else if t = 1 then 8120 else 770
def drawsOf (t : ℕ) : ℕ := if t = 0 then 15 else if t = 1 then 12 else 9

theorem baseAllow_pos (t : ℕ) : 0 < baseAllow t := by
  unfold baseAllow; split_ifs <;> decide

noncomputable def εDraw : ℝ≥0 := 1895 * (2 : ℝ≥0)⁻¹ ^ 139

noncomputable def bankMult (t H : ℕ) : ℝ≥0 :=
  (((baseAllow t + H : ℕ) : ℝ≥0) / (baseAllow t : ℝ≥0)) ^ drawsOf t

theorem bankMult_zero (t : ℕ) : bankMult t 0 = 1 := by
  unfold bankMult
  have hp : (baseAllow t : ℝ≥0) ≠ 0 := by exact_mod_cast (baseAllow_pos t).ne'
  simp [hp]

theorem one_le_bankMult (t H : ℕ) : 1 ≤ bankMult t H := by
  unfold bankMult
  have hp : (0 : ℝ≥0) < (baseAllow t : ℝ≥0) := by exact_mod_cast baseAllow_pos t
  refine one_le_pow₀ ((one_le_div hp).mpr ?_)
  exact_mod_cast Nat.le_add_right (baseAllow t) H

theorem bankMult_mono (t : ℕ) {H₁ H₂ : ℕ} (h : H₁ ≤ H₂) : bankMult t H₁ ≤ bankMult t H₂ := by
  unfold bankMult
  gcongr

theorem bankMult_add_le (t H w : ℕ) :
    bankMult t (H + w) ≤ bankMult t H * (1 + (bankMult t w - 1)) := by
  rw [add_tsub_cancel_of_le (one_le_bankMult t w)]
  unfold bankMult
  rw [← mul_pow]
  refine pow_le_pow_left' ?_ _
  have hp : (0 : ℝ≥0) < (baseAllow t : ℝ≥0) := by exact_mod_cast baseAllow_pos t
  rw [div_mul_div_comm, div_le_div_iff₀ hp (mul_pos hp hp)]
  have hnat : (baseAllow t + (H + w)) * (baseAllow t * baseAllow t) ≤
      (baseAllow t + H) * (baseAllow t + w) * baseAllow t := by
    calc (baseAllow t + (H + w)) * (baseAllow t * baseAllow t)
        = baseAllow t ^ 3 + baseAllow t ^ 2 * H + baseAllow t ^ 2 * w := by ring
      _ ≤ baseAllow t ^ 3 + baseAllow t ^ 2 * H + baseAllow t ^ 2 * w + baseAllow t * H * w :=
          Nat.le_add_right _ _
      _ = (baseAllow t + H) * (baseAllow t + w) * baseAllow t := by ring
  exact_mod_cast hnat

noncomputable def bankMultR (t : ℕ) (H : ℝ≥0) : ℝ≥0 :=
  (((baseAllow t : ℝ≥0) + H) / (baseAllow t : ℝ≥0)) ^ drawsOf t

theorem bankMult_eq_bankMultR (t H : ℕ) : bankMult t H = bankMultR t (H : ℝ≥0) := by
  unfold bankMult bankMultR
  push_cast; rfl

theorem bankMultR_zero (t : ℕ) : bankMultR t 0 = 1 := by
  unfold bankMultR
  have hp : (baseAllow t : ℝ≥0) ≠ 0 := by exact_mod_cast (baseAllow_pos t).ne'
  simp [hp]

theorem one_le_bankMultR (t : ℕ) (H : ℝ≥0) : 1 ≤ bankMultR t H := by
  unfold bankMultR
  have hp : (0 : ℝ≥0) < (baseAllow t : ℝ≥0) := by exact_mod_cast baseAllow_pos t
  exact one_le_pow₀ ((one_le_div hp).mpr le_self_add)

theorem bankMultR_mono (t : ℕ) {H₁ H₂ : ℝ≥0} (h : H₁ ≤ H₂) : bankMultR t H₁ ≤ bankMultR t H₂ := by
  unfold bankMultR
  gcongr

theorem bankMultR_add_le (t : ℕ) (H δ : ℝ≥0) :
    bankMultR t (H + δ) ≤ bankMultR t H * bankMultR t δ := by
  unfold bankMultR
  rw [← mul_pow]
  refine pow_le_pow_left' ?_ _
  have hp : (0 : ℝ≥0) < (baseAllow t : ℝ≥0) := by exact_mod_cast baseAllow_pos t
  rw [div_mul_div_comm, div_le_div_iff₀ hp (mul_pos hp hp)]
  rw [← NNReal.coe_le_coe]
  push_cast
  have hdiff : ((baseAllow t : ℝ) + H) * ((baseAllow t : ℝ) + δ) * (baseAllow t : ℝ) -
      ((baseAllow t : ℝ) + (H + δ)) * ((baseAllow t : ℝ) * (baseAllow t : ℝ)) =
      (baseAllow t : ℝ) * H * δ := by ring
  have hnn : (0 : ℝ) ≤ (baseAllow t : ℝ) * H * δ := by positivity
  linarith

private theorem pow_one_add_scale_le {x α : ℝ≥0} (hα : α ≤ 1) :
    ∀ n : ℕ, (1 + α * x) ^ n - 1 ≤ α * ((1 + x) ^ n - 1)
  | 0 => by simp
  | n + 1 => by
    have ih := pow_one_add_scale_le (x := x) hα n
    have h1 : (1 : ℝ≥0) ≤ (1 + α * x) ^ n := one_le_pow₀ le_self_add
    have h2 : (1 : ℝ≥0) ≤ (1 + x) ^ n := one_le_pow₀ le_self_add
    have h1' : (1 : ℝ≥0) ≤ (1 + α * x) ^ (n + 1) := one_le_pow₀ le_self_add
    have h2' : (1 : ℝ≥0) ≤ (1 + x) ^ (n + 1) := one_le_pow₀ le_self_add
    have huv : (1 + α * x) ^ n ≤ (1 + x) ^ n :=
      pow_le_pow_left' (add_le_add le_rfl (mul_le_of_le_one_left zero_le hα)) n
    rw [← NNReal.coe_le_coe] at ih hα h1 h2 h1' h2' huv ⊢
    push_cast [NNReal.coe_sub h1, NNReal.coe_sub h2, NNReal.coe_sub h1', NNReal.coe_sub h2'] at ih huv ⊢
    rw [pow_succ', pow_succ']
    have hx : (0 : ℝ) ≤ x := NNReal.coe_nonneg x
    have ha : (0 : ℝ) ≤ α := NNReal.coe_nonneg α
    have hterm : (0 : ℝ) ≤ (α : ℝ) * (x : ℝ) * (((1 + x) ^ n : ℝ) - ((1 + α * x) ^ n : ℝ)) :=
      mul_nonneg (mul_nonneg ha hx) (sub_nonneg.mpr huv)
    linarith

theorem bankMultR_scale_le (t : ℕ) {w α : ℝ≥0} (hα : α ≤ 1) :
    bankMultR t (α * w) - 1 ≤ α * (bankMultR t w - 1) := by
  have hp : (baseAllow t : ℝ≥0) ≠ 0 := by exact_mod_cast (baseAllow_pos t).ne'
  have h1 : ((baseAllow t : ℝ≥0) + α * w) / (baseAllow t : ℝ≥0) =
      1 + α * (w / (baseAllow t : ℝ≥0)) := by
    rw [add_div, div_self hp, mul_div_assoc]
  have h2 : ((baseAllow t : ℝ≥0) + w) / (baseAllow t : ℝ≥0) =
      1 + (w / (baseAllow t : ℝ≥0)) := by
    rw [add_div, div_self hp]
  unfold bankMultR
  rw [h1, h2]
  exact pow_one_add_scale_le hα (drawsOf t)

theorem bankMultR_add_mul_le (t : ℕ) (H w α₀ α₁ : ℝ≥0) (h0 : α₀ ≤ 1) (h1 : α₁ ≤ 1) :
    bankMultR t (H + (α₀ * w + α₁ * w)) ≤
      bankMultR t H * (1 + (α₀ * (bankMultR t w - 1) +
        (1 + α₀ * (bankMultR t w - 1)) * (α₁ * (bankMultR t w - 1)))) := by
  have hm0 : bankMultR t (α₀ * w) ≤ 1 + α₀ * (bankMultR t w - 1) := by
    have h := bankMultR_scale_le t (w := w) h0
    have hge := one_le_bankMultR t (α₀ * w)
    rw [← NNReal.coe_le_coe] at h hge ⊢
    push_cast [NNReal.coe_sub hge] at h ⊢
    linarith
  have hm1 : bankMultR t (α₁ * w) ≤ 1 + α₁ * (bankMultR t w - 1) := by
    have h := bankMultR_scale_le t (w := w) h1
    have hge := one_le_bankMultR t (α₁ * w)
    rw [← NNReal.coe_le_coe] at h hge ⊢
    push_cast [NNReal.coe_sub hge] at h ⊢
    linarith
  calc bankMultR t (H + (α₀ * w + α₁ * w))
      = bankMultR t ((H + α₀ * w) + α₁ * w) := by rw [add_assoc]
    _ ≤ bankMultR t (H + α₀ * w) * bankMultR t (α₁ * w) := bankMultR_add_le t _ _
    _ ≤ (bankMultR t H * bankMultR t (α₀ * w)) * bankMultR t (α₁ * w) :=
        mul_le_mul_of_nonneg_right (bankMultR_add_le t _ _) zero_le
    _ ≤ (bankMultR t H * (1 + α₀ * (bankMultR t w - 1))) * (1 + α₁ * (bankMultR t w - 1)) := by
        gcongr
    _ = bankMultR t H * (1 + (α₀ * (bankMultR t w - 1) +
          (1 + α₀ * (bankMultR t w - 1)) * (α₁ * (bankMultR t w - 1)))) := by ring

open Classical in
/-- Weighted leaf count of truncated (`bytes < 31`) node collisions in tree `t`. -/
noncomputable def truncHitWeight (t : ℕ) (L : Log) : ℕ :=
  ∑ k ∈ (Finset.range (height t)).filter (fun k => bytes t (k + 1) < 31),
    ragMchgNodeHits t (k + 1) L * 2 ^ (height t - (k + 1))

open Classical in
/-- Linear-ramp per-node collision credit in `[0, 1]`:
    `1` once node `(t, d, j)` is hit or saturated (`pool ≥ K + 1`),
    `0` on uncapped depths (`capK = 0`) when unhit, and `(pool - 1) / K` otherwise. -/
noncomputable def nodeCredit (t d j : ℕ) (L : Log) : ℝ≥0 :=
  if j ∈ ragMchgHitNodes t d L then 1
  else if BitLabels.capK t (height t - d) = 0 then 0
  else min 1 (((ragMchgNodePool t d j L - 1 : ℕ) : ℝ≥0) / (BitLabels.capK t (height t - d) : ℝ≥0))

private theorem nodeCredit_le_one (t d j : ℕ) (L : Log) : nodeCredit t d j L ≤ 1 := by
  unfold nodeCredit
  split_ifs
  · exact le_rfl
  · exact zero_le
  · exact min_le_left _ _

open Classical in
/-- Smooth capped-birthday leaf weight dominating `truncHitWeight`. -/
noncomputable def smoothWeight (t : ℕ) (L : Log) : ℝ≥0 :=
  ∑ k ∈ (Finset.range (height t)).filter (fun k => bytes t (k + 1) < 31),
    (∑ j ∈ Finset.range (2 ^ (k + 1)), nodeCredit t (k + 1) j L) *
      ((2 ^ (height t - (k + 1)) : ℕ) : ℝ≥0)

open Classical in
theorem truncHitWeight_le_smoothWeight (t : ℕ) (L : Log) :
    (truncHitWeight t L : ℝ≥0) ≤ smoothWeight t L := by
  unfold truncHitWeight smoothWeight
  rw [Nat.cast_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [Nat.cast_mul]
  refine mul_le_mul_of_nonneg_right ?_ zero_le
  unfold ragMchgNodeHits
  have hsub : ragMchgHitNodes t (k + 1) L ⊆ Finset.range (2 ^ (k + 1)) := by
    intro j hj
    exact (Finset.mem_filter.mp hj).1
  calc ((ragMchgHitNodes t (k + 1) L).card : ℝ≥0)
      = ∑ _j ∈ ragMchgHitNodes t (k + 1) L, (1 : ℝ≥0) := by simp
    _ = ∑ j ∈ ragMchgHitNodes t (k + 1) L, nodeCredit t (k + 1) j L := by
        refine Finset.sum_congr rfl fun j hj => ?_
        simp [nodeCredit, hj]
    _ ≤ ∑ j ∈ Finset.range (2 ^ (k + 1)), nodeCredit t (k + 1) j L :=
        Finset.sum_le_sum_of_subset hsub

open Classical in
/-- Per-tree draw excess at log `L` under the smooth capped potential. -/
noncomputable def treeExcess (t : ℕ) (L : Log) : ℝ≥0 :=
  εDraw * (bankMultR t (smoothWeight t L) - 1)

open Classical in
/-- Total Mean-Charging draw excess across all three Merkle trees at log `L`. -/
noncomputable def logExcess (L : Log) : ℝ≥0 :=
  ∑ t ∈ Finset.range 3, treeExcess t L

open Classical in
/-- Mean-Charging bank `(logCap - |L|) * logExcess L`. -/
noncomputable def bankMchg (L : Log) : ℝ≥0 :=
  ((logCap - L.length : ℕ) : ℝ≥0) * logExcess L

theorem truncHitWeight_nil (t : ℕ) : truncHitWeight t [] = 0 := by
  simp [truncHitWeight, ragMchgNodeHits_nil]

theorem smoothWeight_nil (t : ℕ) : smoothWeight t [] = 0 := by
  simp [smoothWeight, nodeCredit, ragMchgHitNodes_nil, ragMchgNodePool]

theorem logExcess_nil : logExcess [] = 0 := by
  simp [logExcess, treeExcess, smoothWeight_nil, bankMultR_zero]

theorem bankMchg_nil : bankMchg [] = 0 := by
  simp [bankMchg, logExcess_nil]

theorem treeExcess_le_logExcess {t : ℕ} (ht : t < 3) (L : Log) :
    treeExcess t L ≤ logExcess L :=
  Finset.single_le_sum (f := fun x => treeExcess x L) (fun _ _ => zero_le) (Finset.mem_range.mpr ht)

theorem truncHitWeight_single (t : ℕ) (q : ByteArray) (a : Digest) :
    truncHitWeight t [(q, a)] = 0 := by
  have hno : ∀ k, ragMchgHitNodes t (k + 1) [(q, a)] = ∅ := fun k => by
    have h0 : ∀ j, ¬ ragIsMchgHitAtNode [] t (k + 1) j q a := by
      rintro j ⟨_, _, hmem⟩
      simp [ragExposedMchg] at hmem
    simpa [List.nil_append, ragMchgHitNodes_nil] using
      (ragMchgHitNodes_snoc_nohit (L := []) (q := q) (a := a) h0)
  unfold truncHitWeight ragMchgNodeHits
  simp [hno]

theorem ragMchgNodePool_le_length {tree d j : ℕ} (hd1 : 1 ≤ d) (L : Log) :
    ragMchgNodePool tree d j L ≤ L.length := by
  unfold ragMchgNodePool
  have h := ragCountP_disjoint_add
    (fun e : ByteArray × Digest => match classify e.1 with
      | some (_, t, d', j', _) => decide (t = tree ∧ d' = d ∧ j' = j) | none => false)
    (fun e : ByteArray × Digest => match classify e.1 with
      | some (true, t, d', j', _) => decide (t = tree ∧ d' = d - 1 ∧ j' = j / 2) | _ => false)
    (fun _ => true)
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun e he => by
      cases hm : classify e.1 with
      | none => simp [hm] at he
      | some v =>
        rcases v with ⟨isInt, t, d', j', bw⟩
        simp only [hm, decide_eq_true_eq] at he
        cases isInt <;> simp; omega) L
  simpa using h

theorem ragMchgNodePool_single_le_one (t d j : ℕ) (hd1 : 1 ≤ d) (q : ByteArray) (a : Digest) :
    ragMchgNodePool t d j [(q, a)] ≤ 1 := by
  have h := ragMchgNodePool_le_length (tree := t) (d := d) (j := j) hd1 [(q, a)]
  simpa using h

theorem smoothWeight_single (t : ℕ) (q : ByteArray) (a : Digest) :
    smoothWeight t [(q, a)] = 0 := by
  have hno : ∀ k, ragMchgHitNodes t (k + 1) [(q, a)] = ∅ := fun k => by
    have h0 : ∀ j, ¬ ragIsMchgHitAtNode [] t (k + 1) j q a := by
      rintro j ⟨_, _, hmem⟩
      simp [ragExposedMchg] at hmem
    simpa [List.nil_append, ragMchgHitNodes_nil] using
      (ragMchgHitNodes_snoc_nohit (L := []) (q := q) (a := a) h0)
  unfold smoothWeight
  refine Finset.sum_eq_zero fun k _ => ?_
  have hzero : ∀ j ∈ Finset.range (2 ^ (k + 1)), nodeCredit t (k + 1) j [(q, a)] = 0 := by
    intro j _
    unfold nodeCredit
    rw [hno k]
    simp only [Finset.notMem_empty, ↓reduceIte]
    have hp := ragMchgNodePool_single_le_one t (k + 1) j (by omega) q a
    have hsub : ragMchgNodePool t (k + 1) j [(q, a)] - 1 = 0 := by omega
    rw [hsub]
    split_ifs <;> simp
  rw [Finset.sum_eq_zero hzero, zero_mul]

theorem bankMchg_single (q : ByteArray) (a : Digest) : bankMchg [(q, a)] = 0 := by
  simp [bankMchg, logExcess, treeExcess, smoothWeight_single, bankMultR_zero]

theorem ragMchgNodePool_snoc (t d j : ℕ) (L : Log) (q : ByteArray) (a : Digest) :
    ragMchgNodePool t d j (L ++ [(q, a)]) = ragMchgNodePool t d j L +
      (match classify q with
        | some (_, t', d', j', _) => if t' = t ∧ d' = d ∧ j' = j then 1 else 0
        | none => 0) +
      (match classify q with
        | some (true, t', d', j', _) => if t' = t ∧ d' = d - 1 ∧ j' = j / 2 then 1 else 0
        | _ => 0) := by
  unfold ragMchgNodePool
  simp only [List.filter_append, List.length_append, List.filter_cons, List.filter_nil, List.length_nil]
  cases classify q with
  | none => simp
  | some v =>
    rcases v with ⟨isInt, t', d', j', bw⟩
    have h1 : (if decide (t' = t ∧ d' = d ∧ j' = j) = true then [(q, a)] else []).length =
        if t' = t ∧ d' = d ∧ j' = j then 1 else 0 := by
      split_ifs <;> simp_all
    cases isInt with
    | false =>
      simp only [h1, Bool.false_eq_true, ↓reduceIte, List.length_nil, add_zero]
      omega
    | true =>
      have h2 : (if decide (t' = t ∧ d' = d - 1 ∧ j' = j / 2) = true then [(q, a)] else []).length =
          if t' = t ∧ d' = d - 1 ∧ j' = j / 2 then 1 else 0 := by
        split_ifs <;> simp_all
      simp only [h1, h2]
      omega

theorem smoothWeight_snoc_of_none {t : ℕ} {L : Log} {q : ByteArray} (hm : classify q = none) (a : Digest) :
    smoothWeight t (L ++ [(q, a)]) = smoothWeight t L := by
  unfold smoothWeight
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hno : ∀ j', ¬ ragIsMchgHitAtNode L t (k + 1) j' q a := by
    rintro j' ⟨_, hmq, _⟩; rw [hm] at hmq; cases hmq
  unfold nodeCredit
  rw [ragMchgHitNodes_snoc_nohit hno, ragMchgNodePool_snoc, hm]
  simp

theorem smoothWeight_snoc_other_tree {t isInt tree d j bw : ℕ} {L : Log} {q : ByteArray}
    (hm : classify q = some (decide (isInt = 1), tree, d, j, bw)) (hne : t ≠ tree) (a : Digest) :
    smoothWeight t (L ++ [(q, a)]) = smoothWeight t L := by
  unfold smoothWeight
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun j' _ => ?_
  have hno : ∀ j'', ¬ ragIsMchgHitAtNode L t (k + 1) j'' q a := by
    rintro j'' ⟨_, hmq, _⟩
    rw [hm, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at hmq
    exact hne hmq.2.1.symm
  unfold nodeCredit
  rw [ragMchgHitNodes_snoc_nohit hno, ragMchgNodePool_snoc, hm]
  cases decide (isInt = 1) <;> simp [hne.symm]

theorem logExcess_snoc_of_none {L : Log} {q : ByteArray} (hm : classify q = none) (a : Digest) :
    logExcess (L ++ [(q, a)]) = logExcess L := by
  unfold logExcess treeExcess
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [smoothWeight_snoc_of_none hm a]

theorem bankMchg_snoc_release {L : Log} {q : ByteArray} (hl : L.length < logCap)
    (hm : classify q = none) (a : Digest) :
    bankMchg (L ++ [(q, a)]) + logExcess L = bankMchg L := by
  unfold bankMchg
  rw [List.length_append, List.length_singleton, logExcess_snoc_of_none hm]
  have hsub : logCap - L.length = (logCap - (L.length + 1)) + 1 := by omega
  rw [hsub]
  push_cast
  ring

open Classical in
theorem bankMchg_sum_release {L : Log} {q : ByteArray} (hl : L.length < logCap)
    (hm : classify q = none) :
    (∑ a : Digest, bankMchg (L ++ [(q, a)])) + logExcess L * 2 ^ 256 = bankMchg L * 2 ^ 256 := by
  have h1 : ∑ a : Digest, (bankMchg (L ++ [(q, a)]) + logExcess L) =
      ∑ _a : Digest, bankMchg L :=
    Finset.sum_congr rfl fun a _ => bankMchg_snoc_release hl hm a
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, Finset.card_univ,
    fintype_card_digest, nsmul_eq_mul, nsmul_eq_mul, mul_comm _ (logExcess L),
    mul_comm _ (bankMchg L), Nat.cast_pow, Nat.cast_ofNat] at h1
  exact h1

private theorem four_mul_le_sq (x y : ℕ) : 4 * (x * y) ≤ (x + y) ^ 2 := by
  zify
  nlinarith [sq_nonneg ((x : ℤ) - (y : ℤ))]

private def childCap (t r : ℕ) : ℕ :=
  if 0 < r then BitLabels.capK t (r - 1) else 0

private def bankEntryOK (t d : ℕ) : Bool :=
  let r := height t - d
  let b := mchgBitWidth (bytes t d)
  let A := baseAllow t
  let D := drawsOf t
  let num := (A + 2 ^ r) ^ D - A ^ D
  let den := A ^ D
  let ru := BitLabels.retroShare t r
  let bu := 1895 - ru
  let K := BitLabels.capK t r
  let Kc := childCap t r
  decide (ru < 1895 ∧
    (K = 0 ∨ 2 ≤ K) ∧
    (Kc = 0 ∨ 2 ≤ Kc) ∧
    (if K = 0 then
       if Kc = 0 then
         1895 * 2 ^ 238 * num ≤ bu * 2 ^ b * den
       else
         1895 * (2 ^ 120 * 2 ^ b * den + 2 ^ 238 * (Kc * den + num)) * num ≤ bu * Kc * 2 ^ b * den * den
     else
       if Kc = 0 then
         1895 * 2 ^ 120 * (4 * 2 ^ b + (K + 1) ^ 2) * num ≤ bu * 4 * K * 2 ^ b * den
       else
         1895 * 2 ^ 120 * (4 * 2 ^ b * (Kc + K) * den + (K + 1) ^ 2 * (Kc * den + num)) * num ≤
           bu * 4 * K * Kc * 2 ^ b * den * den))

private theorem bank_capped_table_ok : ∀ p ∈ ragMchgTruncDepths, bankEntryOK p.1 p.2 = true := by
  have h : ragMchgTruncDepths.all (fun p => bankEntryOK p.1 p.2) = true := by decide +kernel
  intro p hp
  exact List.all_eq_true.mp h p hp

private theorem capK_child_zero_of_top :
    ∀ t : Fin 3, ∀ d : Fin 25, d.val ≤ height t.val → ¬ (bytes t.val d.val < 31) →
      d.val + 1 ≤ height t.val → BitLabels.capK t.val (height t.val - (d.val + 1)) = 0 := by
  decide +kernel

theorem retroShare_le (t r : ℕ) : BitLabels.retroShare t r ≤ 1895 := by
  by_cases ht : t < 3
  · by_cases hr : r < 16
    · have all : ∀ i : Fin 3, ∀ j : Fin 16, BitLabels.retroShare i.val j.val ≤ 1895 := by decide +kernel
      exact all ⟨t, ht⟩ ⟨r, hr⟩
    · rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl <;>
      · unfold BitLabels.retroShare BitLabels.retroShareTable
        simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        rw [List.getElem?_eq_none (by simp; omega)]
        simp
  · have houter : BitLabels.retroShareTable.getD t [] = [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by unfold BitLabels.retroShareTable; simp; omega)]
      rfl
    unfold BitLabels.retroShare
    rw [houter, List.getD_nil]
    exact Nat.zero_le _

def bankUnits (L : Log) (q : ByteArray) : ℕ :=
  if L = [] then 0
  else match classify q with
    | some (_, t, d, _, w) => if w < 31 then 1895 - BitLabels.retroShare t (height t - d) else 0
    | none => 0

private theorem nodeCredit_pool_step_le (t d j : ℕ) (L : Log) (q : ByteArray) (a : Digest)
    (hno : j ∉ ragMchgHitNodes t d (L ++ [(q, a)]))
    (hstep : ragMchgNodePool t d j (L ++ [(q, a)]) ≤ ragMchgNodePool t d j L + 1) :
    nodeCredit t d j (L ++ [(q, a)]) ≤
      nodeCredit t d j L + (if BitLabels.capK t (height t - d) = 0 then 0 else (BitLabels.capK t (height t - d) : ℝ≥0)⁻¹) := by
  have hnoL : j ∉ ragMchgHitNodes t d L := fun h => hno (ragMchgHitNodes_subset_append t d h)
  unfold nodeCredit
  rw [ite_eq_right hno, ite_eq_right hnoL]
  by_cases hK : BitLabels.capK t (height t - d) = 0
  · simp [hK]
  · rw [ite_eq_right hK, ite_eq_right hK, ite_eq_right hK]
    have hKpos : (0 : ℝ≥0) < (BitLabels.capK t (height t - d) : ℝ≥0) := by
      exact_mod_cast Nat.pos_of_ne_zero hK
    set K : ℝ≥0 := (BitLabels.capK t (height t - d) : ℝ≥0)
    have hm : ((ragMchgNodePool t d j (L ++ [(q, a)]) - 1 : ℕ) : ℝ≥0) ≤
        ((ragMchgNodePool t d j L - 1 : ℕ) : ℝ≥0) + 1 := by
      exact_mod_cast (show ragMchgNodePool t d j (L ++ [(q, a)]) - 1 ≤
        (ragMchgNodePool t d j L - 1) + 1 by omega)
    rcases le_total 1 (((ragMchgNodePool t d j L - 1 : ℕ) : ℝ≥0) / K) with hge | hle
    · rw [min_eq_left hge]
      exact (min_le_left _ _).trans le_self_add
    · rw [min_eq_right hle]
      refine (min_le_right _ _).trans ?_
      calc ((ragMchgNodePool t d j (L ++ [(q, a)]) - 1 : ℕ) : ℝ≥0) / K
          = ((ragMchgNodePool t d j (L ++ [(q, a)]) - 1 : ℕ) : ℝ≥0) * K⁻¹ := div_eq_mul_inv _ _
        _ ≤ (((ragMchgNodePool t d j L - 1 : ℕ) : ℝ≥0) + 1) * K⁻¹ :=
            mul_le_mul_of_nonneg_right hm zero_le
        _ = ((ragMchgNodePool t d j L - 1 : ℕ) : ℝ≥0) / K + K⁻¹ := by
            rw [add_mul, one_mul, div_eq_mul_inv]

private theorem child_level_increase_le {isInt : Bool} {tree d j bw : ℕ} {L : Log} {q : ByteArray} (a : Digest)
    (hm : classify q = some (isInt, tree, d, j, bw))
    (hd1 : 1 ≤ d) (hdlt : d < height tree) :
    ∑ j' ∈ Finset.range (2 ^ (d + 1)), nodeCredit tree (d + 1) j' (L ++ [(q, a)]) ≤
      (∑ j' ∈ Finset.range (2 ^ (d + 1)), nodeCredit tree (d + 1) j' L) +
        2 * (if BitLabels.capK tree (height tree - (d + 1)) = 0 then 0
             else (BitLabels.capK tree (height tree - (d + 1)) : ℝ≥0)⁻¹) := by
  have hno_hit : ∀ j', ¬ ragIsMchgHitAtNode L tree (d + 1) j' q a := by
    rintro j' ⟨_, hmq, _⟩
    rw [hm, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at hmq
    omega
  have hhit_eq : ragMchgHitNodes tree (d + 1) (L ++ [(q, a)]) = ragMchgHitNodes tree (d + 1) L :=
    ragMchgHitNodes_snoc_nohit hno_hit
  set inc : ℝ≥0 := if BitLabels.capK tree (height tree - (d + 1)) = 0 then 0
    else (BitLabels.capK tree (height tree - (d + 1)) : ℝ≥0)⁻¹
  have hother : ∀ j' ∈ Finset.range (2 ^ (d + 1)), j' ≠ 2 * j → j' ≠ 2 * j + 1 →
      nodeCredit tree (d + 1) j' (L ++ [(q, a)]) = nodeCredit tree (d + 1) j' L := by
    intro j' _ hne0 hne1
    unfold nodeCredit
    rw [hhit_eq, ragMchgNodePool_snoc, hm]
    have hdiv : j' / 2 ≠ j := by omega
    cases isInt <;> simp [hdiv.symm, (show d ≠ d + 1 by omega)]
  have hstep_any : ∀ j', nodeCredit tree (d + 1) j' (L ++ [(q, a)]) ≤ nodeCredit tree (d + 1) j' L + inc := by
    intro j'
    by_cases hmem : j' ∈ ragMchgHitNodes tree (d + 1) (L ++ [(q, a)])
    · have hmemL : j' ∈ ragMchgHitNodes tree (d + 1) L := hhit_eq ▸ hmem
      simp [nodeCredit, hmem, hmemL]
    · refine nodeCredit_pool_step_le tree (d + 1) j' L q a hmem ?_
      rw [ragMchgNodePool_snoc, hm]
      cases isInt <;> simp [(show d ≠ d + 1 by omega)] <;> split_ifs <;> omega
  have hj := (classify_bounds hm).2.2.1
  have h2j : 2 * j ∈ Finset.range (2 ^ (d + 1)) := by
    rw [Finset.mem_range, Nat.pow_succ]; omega
  have h2j1 : 2 * j + 1 ∈ (Finset.range (2 ^ (d + 1))).erase (2 * j) := by
    rw [Finset.mem_erase, Finset.mem_range, Nat.pow_succ]; omega
  rw [← Finset.add_sum_erase _ _ h2j, ← Finset.add_sum_erase _ _ h2j1,
    ← Finset.add_sum_erase (Finset.range (2 ^ (d + 1))) (fun j' => nodeCredit tree (d + 1) j' L) h2j,
    ← Finset.add_sum_erase ((Finset.range (2 ^ (d + 1))).erase (2 * j)) (fun j' => nodeCredit tree (d + 1) j' L) h2j1]
  have hrest : ∑ j' ∈ ((Finset.range (2 ^ (d + 1))).erase (2 * j)).erase (2 * j + 1),
      nodeCredit tree (d + 1) j' (L ++ [(q, a)]) =
      ∑ j' ∈ ((Finset.range (2 ^ (d + 1))).erase (2 * j)).erase (2 * j + 1),
        nodeCredit tree (d + 1) j' L := by
    refine Finset.sum_congr rfl fun j' hj' => ?_
    obtain ⟨hne1, hj'2⟩ := Finset.mem_erase.mp hj'
    obtain ⟨hne0, hj'r⟩ := Finset.mem_erase.mp hj'2
    exact hother j' hj'r hne0 hne1
  rw [hrest]
  have ha0 := hstep_any (2 * j)
  have ha1 := hstep_any (2 * j + 1)
  have h2 : (2 : ℝ≥0) * inc = inc + inc := two_mul inc
  rw [h2]
  calc nodeCredit tree (d + 1) (2 * j) (L ++ [(q, a)]) +
        (nodeCredit tree (d + 1) (2 * j + 1) (L ++ [(q, a)]) +
          ∑ j' ∈ ((Finset.range (2 ^ (d + 1))).erase (2 * j)).erase (2 * j + 1),
            nodeCredit tree (d + 1) j' L)
      ≤ (nodeCredit tree (d + 1) (2 * j) L + inc) +
        ((nodeCredit tree (d + 1) (2 * j + 1) L + inc) +
          ∑ j' ∈ ((Finset.range (2 ^ (d + 1))).erase (2 * j)).erase (2 * j + 1),
            nodeCredit tree (d + 1) j' L) :=
        add_le_add ha0 (add_le_add ha1 le_rfl)
    _ = _ := by ring

open Classical in
theorem bankMchg_step {L : Log} {q : ByteArray} (hl : L.length < logCap) :
    ∑ a : Digest, bankMchg (L ++ [(q, a)]) ≤
      (bankMchg L + (bankUnits L q : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139) * 2 ^ 256 := by
  by_cases hnil : L = []
  · subst hnil
    simp only [List.nil_append, bankMchg_single, Finset.sum_const_zero, zero_le]
  cases hm : classify q with
  | none =>
    have hle : ∀ a : Digest, bankMchg (L ++ [(q, a)]) ≤ bankMchg L := fun a =>
      le_trans le_self_add (bankMchg_snoc_release hl hm a).le
    calc ∑ a : Digest, bankMchg (L ++ [(q, a)])
        ≤ ∑ _a : Digest, bankMchg L := Finset.sum_le_sum fun a _ => hle a
      _ = (bankMchg L + (bankUnits L q : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139) * 2 ^ 256 := by
          unfold bankUnits; rw [if_neg hnil, hm]
          rw [Finset.sum_const, Finset.card_univ, fintype_card_digest, nsmul_eq_mul, mul_comm,
            Nat.cast_pow, Nat.cast_ofNat, Nat.cast_zero, zero_mul, add_zero]
  | some v =>
    rcases v with ⟨isInt, tree, d, j, bw⟩
    have hb := classify_bounds hm
    by_cases hbw : bw < 31
    · have hd1 : 1 ≤ d := by
        by_contra h0
        have hd0 : d = 0 := by omega
        subst hd0
        have : bw = 32 := hb.2.2.2.1.trans (by simp [bytes])
        omega
      have hbw_eq : bw = bytes tree d := hb.2.2.2.1
      have hp : (tree, d) ∈ ragMchgTruncDepths :=
        ragMem_mchgTruncDepths hb.1 hd1 hb.2.1 (by simpa [← hbw_eq, show mchgTopBytes = 31 by decide] using hbw)
      obtain ⟨hbw32,hbwMin,hbwMax⟩ := BitGrade.limits (bytes_ok tree d)
      set r := height tree - d
      set wNat := 2 ^ r
      set w : ℝ≥0 := (wNat : ℝ≥0)
      set H0 := smoothWeight tree L
      set W := bankMultR tree H0
      set φ := bankMultR tree w - 1
      set ru := BitLabels.retroShare tree r
      set bu := 1895 - ru
      set β : ℝ≥0 := (bu : ℝ≥0) / 1895
      set K := BitLabels.capK tree r
      set Kc := childCap tree r
      set αc : ℝ≥0 := if Kc = 0 then 0 else (Kc : ℝ≥0)⁻¹
      have htab := of_decide_eq_true (bank_capped_table_ok (tree, d) hp)
      dsimp only [r, ru, bu, K, Kc] at htab ⊢
      obtain ⟨hru_lt, hK_ge, hKc_ge, hbank_ineq⟩ := htab
      have hαc_le1 : αc ≤ 1 := by
        dsimp only [αc]
        split_ifs with h0
        · exact zero_le
        · have h2 : 2 ≤ Kc := hKc_ge.resolve_left h0
          rw [inv_le_one₀ (by exact_mod_cast (by omega : 0 < Kc))]
          exact_mod_cast (by omega : 1 ≤ Kc)
      set term : ℕ → Log → ℝ≥0 := fun t X =>
        εDraw * ((logCap - X.length : ℕ) : ℝ≥0) * (bankMultR t (smoothWeight t X) - 1)
      have hbank_eq : ∀ X : Log, bankMchg X = ∑ t ∈ Finset.range 3, term t X := fun X => by
        unfold bankMchg logExcess treeExcess term
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => by ring
      simp_rw [hbank_eq (L ++ [(q, _)]), hbank_eq L]
      rw [Finset.sum_comm]
      have hmem3 : tree ∈ Finset.range 3 := Finset.mem_range.mpr hb.1
      rw [← Finset.add_sum_erase _ _ hmem3]
      have hother : ∀ t ∈ (Finset.range 3).erase tree,
          ∑ a : Digest, term t (L ++ [(q, a)]) ≤ term t L * 2 ^ 256 := by
        intro t ht
        have hne : t ≠ tree := Finset.ne_of_mem_erase ht
        have heach : ∀ a : Digest, term t (L ++ [(q, a)]) ≤ term t L := fun a => by
          dsimp only [term]
          have hm' : classify q = some (decide ((if isInt then 1 else 0) = 1), tree, d, j, bw) := by
            cases isInt <;> simpa using hm
          rw [smoothWeight_snoc_other_tree hm' hne a, List.length_append, List.length_singleton]
          gcongr
          omega
        calc ∑ a : Digest, term t (L ++ [(q, a)])
            ≤ ∑ _a : Digest, term t L := Finset.sum_le_sum fun a _ => heach a
          _ = term t L * 2 ^ 256 := by
              rw [Finset.sum_const, Finset.card_univ, fintype_card_digest, nsmul_eq_mul, mul_comm,
                Nat.cast_pow, Nat.cast_ofNat]
      -- Bound smoothWeight increase on `tree` in terms of self-node increase `δself` + child increase `≤ αc * w`
      have hsmooth_le : ∀ (a : Digest) (δself : ℝ≥0),
          nodeCredit tree d j (L ++ [(q, a)]) ≤ nodeCredit tree d j L + δself →
          smoothWeight tree (L ++ [(q, a)]) ≤ H0 + (αc * w + δself * w) := by
        intro a δself hself
        unfold H0 smoothWeight
        set S := (Finset.range (height tree)).filter (fun k => bytes tree (k + 1) < 31)
        have hmemS : d - 1 ∈ S := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
          simpa [show d - 1 + 1 = d by omega, ← hbw_eq] using hbw
        -- Level `d - 1` (depth `d`): only node `j` changes
        have hself_sum : ∑ j' ∈ Finset.range (2 ^ d), nodeCredit tree d j' (L ++ [(q, a)]) ≤
            (∑ j' ∈ Finset.range (2 ^ d), nodeCredit tree d j' L) + δself := by
          have hj_mem : j ∈ Finset.range (2 ^ d) := Finset.mem_range.mpr hb.2.2.1
          rw [← Finset.add_sum_erase _ _ hj_mem,
            ← Finset.add_sum_erase (Finset.range (2 ^ d)) (fun j' => nodeCredit tree d j' L) hj_mem]
          have hother_j : ∀ j' ∈ (Finset.range (2 ^ d)).erase j,
              nodeCredit tree d j' (L ++ [(q, a)]) = nodeCredit tree d j' L := by
            intro j' hj'
            have hne_j : j' ≠ j := Finset.ne_of_mem_erase hj'
            unfold nodeCredit
            have hno_j' : ¬ ragIsMchgHitAtNode L tree d j' q a := by
              rintro ⟨_, hmq, _⟩
              rw [hm, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at hmq
              exact hne_j hmq.2.2.2.1.symm
            have hmem_iff : j' ∈ ragMchgHitNodes tree d (L ++ [(q, a)]) ↔ j' ∈ ragMchgHitNodes tree d L := by
              by_cases hhitj : ragIsMchgHitAtNode L tree d j q a
              · rw [ragMchgHitNodes_snoc_hit hb.2.2.1 hhitj, Finset.mem_insert, or_iff_right hne_j]
              · have hall : ∀ j'', ¬ ragIsMchgHitAtNode L tree d j'' q a := by
                  intro j'' ⟨isInt'', hmq'', hmem''⟩
                  have heq := hmq''.symm.trans hm
                  simp only [Option.some.injEq, Prod.mk.injEq] at heq
                  have hj_eq : j'' = j := heq.2.2.2.1
                  subst hj_eq; exact hhitj ⟨isInt'', hmq'', hmem''⟩
                rw [ragMchgHitNodes_snoc_nohit hall]
            have hpool_eq : ragMchgNodePool tree d j' (L ++ [(q, a)]) = ragMchgNodePool tree d j' L := by
              rw [ragMchgNodePool_snoc, hm]
              cases isInt <;> simp [hne_j.symm, (show d ≠ d - 1 by omega)]
            simp only [hmem_iff, hpool_eq]
          rw [Finset.sum_congr rfl hother_j]
          calc nodeCredit tree d j (L ++ [(q, a)]) +
                ∑ j' ∈ (Finset.range (2 ^ d)).erase j, nodeCredit tree d j' L
              ≤ (nodeCredit tree d j L + δself) +
                ∑ j' ∈ (Finset.range (2 ^ d)).erase j, nodeCredit tree d j' L :=
                add_le_add hself le_rfl
            _ = _ := by ring
        -- All levels `k ∉ {d - 1, d}` are completely unchanged
        have hother_k : ∀ k ∈ S, k ≠ d - 1 → k ≠ d →
            ∑ j' ∈ Finset.range (2 ^ (k + 1)), nodeCredit tree (k + 1) j' (L ++ [(q, a)]) =
              ∑ j' ∈ Finset.range (2 ^ (k + 1)), nodeCredit tree (k + 1) j' L := by
          intro k _ hne1 hne2
          refine Finset.sum_congr rfl fun j' _ => ?_
          have hno_k : ∀ j'', ¬ ragIsMchgHitAtNode L tree (k + 1) j'' q a := by
            rintro j'' ⟨_, hmq, _⟩
            rw [hm, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at hmq
            omega
          unfold nodeCredit
          rw [ragMchgHitNodes_snoc_nohit hno_k, ragMchgNodePool_snoc, hm]
          cases isInt <;> simp [(show d ≠ k + 1 by omega), (show d ≠ k by omega)]
        by_cases hmemC : d ∈ S
        · have hne_cd : d ≠ d - 1 := by omega
          have hmemC' : d ∈ S.erase (d - 1) := Finset.mem_erase.mpr ⟨hne_cd, hmemC⟩
          have hdlt : d < height tree := Finset.mem_range.mp (Finset.mem_filter.mp hmemC).1
          rw [← Finset.add_sum_erase _ _ hmemS, ← Finset.add_sum_erase _ _ hmemC',
            ← Finset.add_sum_erase S (fun k => (∑ j' ∈ Finset.range (2 ^ (k + 1)), nodeCredit tree (k + 1) j' L) * ((2 ^ (height tree - (k + 1)) : ℕ) : ℝ≥0)) hmemS,
            ← Finset.add_sum_erase (S.erase (d - 1)) (fun k => (∑ j' ∈ Finset.range (2 ^ (k + 1)), nodeCredit tree (k + 1) j' L) * ((2 ^ (height tree - (k + 1)) : ℕ) : ℝ≥0)) hmemC']
          have hrest : ∑ k ∈ (S.erase (d - 1)).erase d,
              (∑ j' ∈ Finset.range (2 ^ (k + 1)), nodeCredit tree (k + 1) j' (L ++ [(q, a)])) * ((2 ^ (height tree - (k + 1)) : ℕ) : ℝ≥0) =
              ∑ k ∈ (S.erase (d - 1)).erase d,
                (∑ j' ∈ Finset.range (2 ^ (k + 1)), nodeCredit tree (k + 1) j' L) * ((2 ^ (height tree - (k + 1)) : ℕ) : ℝ≥0) := by
            refine Finset.sum_congr rfl fun k hk => ?_
            obtain ⟨hnek2, hk'⟩ := Finset.mem_erase.mp hk
            obtain ⟨hnek1, hkS⟩ := Finset.mem_erase.mp hk'
            rw [hother_k k hkS hnek1 hnek2]
          rw [hrest]
          have hchild := child_level_increase_le (L := L) a hm hd1 hdlt
          have hr_pos : 0 < r := by omega
          have hKc_eq : BitLabels.capK tree (height tree - (d + 1)) = Kc := by
            dsimp only [Kc, childCap, r]; rw [ite_eq_left hr_pos, Nat.sub_sub]
          have hpow_c : (2 : ℝ≥0) * ((2 ^ (height tree - (d + 1)) : ℕ) : ℝ≥0) = w := by
            dsimp only [w, wNat, r]
            rw [show height tree - d = (height tree - (d + 1)) + 1 by omega, pow_succ']
            push_cast; rfl
          have hd_eq : d - 1 + 1 = d := by omega
          have hself_term :
              (∑ j' ∈ Finset.range (2 ^ (d - 1 + 1)), nodeCredit tree (d - 1 + 1) j' (L ++ [(q, a)])) * ((2 ^ (height tree - (d - 1 + 1)) : ℕ) : ℝ≥0) ≤
              (∑ j' ∈ Finset.range (2 ^ (d - 1 + 1)), nodeCredit tree (d - 1 + 1) j' L) * ((2 ^ (height tree - (d - 1 + 1)) : ℕ) : ℝ≥0) + δself * w := by
            rw [hd_eq, ← add_mul]
            exact mul_le_mul_of_nonneg_right hself_sum zero_le
          have hchild_term :
              (∑ j' ∈ Finset.range (2 ^ (d + 1)), nodeCredit tree (d + 1) j' (L ++ [(q, a)])) * ((2 ^ (height tree - (d + 1)) : ℕ) : ℝ≥0) ≤
              (∑ j' ∈ Finset.range (2 ^ (d + 1)), nodeCredit tree (d + 1) j' L) * ((2 ^ (height tree - (d + 1)) : ℕ) : ℝ≥0) + αc * w := by
            rw [hKc_eq] at hchild
            calc _ ≤ ((∑ j' ∈ Finset.range (2 ^ (d + 1)), nodeCredit tree (d + 1) j' L) + 2 * αc) * ((2 ^ (height tree - (d + 1)) : ℕ) : ℝ≥0) :=
                  mul_le_mul_of_nonneg_right hchild zero_le
              _ = (∑ j' ∈ Finset.range (2 ^ (d + 1)), nodeCredit tree (d + 1) j' L) * ((2 ^ (height tree - (d + 1)) : ℕ) : ℝ≥0) +
                  αc * (2 * ((2 ^ (height tree - (d + 1)) : ℕ) : ℝ≥0)) := by ring
              _ = _ := by rw [hpow_c]
          calc _ ≤ ((∑ j' ∈ Finset.range (2 ^ (d - 1 + 1)), nodeCredit tree (d - 1 + 1) j' L) * ((2 ^ (height tree - (d - 1 + 1)) : ℕ) : ℝ≥0) + δself * w) +
                (((∑ j' ∈ Finset.range (2 ^ (d + 1)), nodeCredit tree (d + 1) j' L) * ((2 ^ (height tree - (d + 1)) : ℕ) : ℝ≥0) + αc * w) +
                  ∑ k ∈ (S.erase (d - 1)).erase d,
                    (∑ j' ∈ Finset.range (2 ^ (k + 1)), nodeCredit tree (k + 1) j' L) * ((2 ^ (height tree - (k + 1)) : ℕ) : ℝ≥0)) :=
                add_le_add hself_term (add_le_add hchild_term le_rfl)
            _ = _ := by ring
        · rw [← Finset.add_sum_erase _ _ hmemS,
            ← Finset.add_sum_erase S (fun k => (∑ j' ∈ Finset.range (2 ^ (k + 1)), nodeCredit tree (k + 1) j' L) * ((2 ^ (height tree - (k + 1)) : ℕ) : ℝ≥0)) hmemS]
          have hrest : ∑ k ∈ S.erase (d - 1),
              (∑ j' ∈ Finset.range (2 ^ (k + 1)), nodeCredit tree (k + 1) j' (L ++ [(q, a)])) * ((2 ^ (height tree - (k + 1)) : ℕ) : ℝ≥0) =
              ∑ k ∈ S.erase (d - 1),
                (∑ j' ∈ Finset.range (2 ^ (k + 1)), nodeCredit tree (k + 1) j' L) * ((2 ^ (height tree - (k + 1)) : ℕ) : ℝ≥0) := by
            refine Finset.sum_congr rfl fun k hk => ?_
            obtain ⟨hnek1, hkS⟩ := Finset.mem_erase.mp hk
            have hnek2 : k ≠ d := fun h => hmemC (h ▸ hkS)
            rw [hother_k k hkS hnek1 hnek2]
          rw [hrest]
          have hd_eq : d - 1 + 1 = d := by omega
          have hself_term :
              (∑ j' ∈ Finset.range (2 ^ (d - 1 + 1)), nodeCredit tree (d - 1 + 1) j' (L ++ [(q, a)])) * ((2 ^ (height tree - (d - 1 + 1)) : ℕ) : ℝ≥0) ≤
              (∑ j' ∈ Finset.range (2 ^ (d - 1 + 1)), nodeCredit tree (d - 1 + 1) j' L) * ((2 ^ (height tree - (d - 1 + 1)) : ℕ) : ℝ≥0) + δself * w := by
            rw [hd_eq, ← add_mul]
            exact mul_le_mul_of_nonneg_right hself_sum zero_le
          calc _ ≤ ((∑ j' ∈ Finset.range (2 ^ (d - 1 + 1)), nodeCredit tree (d - 1 + 1) j' L) * ((2 ^ (height tree - (d - 1 + 1)) : ℕ) : ℝ≥0) + δself * w) +
                ∑ k ∈ S.erase (d - 1),
                  (∑ j' ∈ Finset.range (2 ^ (k + 1)), nodeCredit tree (k + 1) j' L) * ((2 ^ (height tree - (k + 1)) : ℕ) : ℝ≥0) :=
                add_le_add hself_term le_rfl
            _ = ((∑ j' ∈ Finset.range (2 ^ (d - 1 + 1)), nodeCredit tree (d - 1 + 1) j' L) * ((2 ^ (height tree - (d - 1 + 1)) : ℕ) : ℝ≥0) +
                ∑ k ∈ S.erase (d - 1),
                  (∑ j' ∈ Finset.range (2 ^ (k + 1)), nodeCredit tree (k + 1) j' L) * ((2 ^ (height tree - (k + 1)) : ℕ) : ℝ≥0)) + (0 + δself * w) := by ring
            _ ≤ _ := add_le_add le_rfl (add_le_add zero_le le_rfl)
      -- Common algebraic facts for `φ` and `β`
      set A := baseAllow tree
      set D := drawsOf tree
      set num := (A + wNat) ^ D - A ^ D
      have hAD_le : A ^ D ≤ (A + wNat) ^ D := Nat.pow_le_pow_left (Nat.le_add_right A wNat) D
      have hAD_pos : (0 : ℝ≥0) < (A : ℝ≥0) ^ D := by exact_mod_cast Nat.pow_pos (baseAllow_pos tree)
      have hφ_eq : φ = (num : ℝ≥0) / ((A : ℝ≥0) ^ D) := by
        have hsub_cast : (num : ℝ≥0) =
            (((A + wNat : ℕ) : ℝ≥0) ^ D) - ((A : ℝ≥0) ^ D) := by
          dsimp only [num]
          rw [← NNReal.coe_inj]; push_cast [Nat.cast_sub hAD_le]; rfl
        dsimp only [φ, w]
        rw [← bankMult_eq_bankMultR]
        unfold bankMult
        rw [hsub_cast, tsub_div, div_self hAD_pos.ne', ← div_pow]
      have hβ1 : β ≤ 1 := by
        dsimp only [β]
        rw [div_le_one (by norm_num)]
        exact_mod_cast (by omega : bu ≤ 1895)
      have hlog120 : logCap = 2 ^ 120 := by unfold logCap; decide
      have hrem_le : ((logCap - L.length - 1 : ℕ) : ℝ≥0) ≤ ((2 ^ 120 : ℕ) : ℝ≥0) := by
        exact_mod_cast (show logCap - L.length - 1 ≤ 2 ^ 120 by omega)
      have h256 : (2 ^ 256 : ℕ) = 2 ^ (mchgBitWidth (bytes tree d)) * 2 ^ (256 - mchgBitWidth (bytes tree d)) := by
        rw [← pow_add]; congr 1; omega
      have h2b_pos : (0 : ℝ≥0) < ((2 ^ (mchgBitWidth (bytes tree d)) : ℕ) : ℝ≥0) := by
        exact_mod_cast Nat.pow_pos (by decide : 0 < 2)
      set hit : Digest → Prop := fun a => ragIsMchgHitAtNode L tree d j q a
      have hmain : ∑ a : Digest, term tree (L ++ [(q, a)]) ≤
          (term tree L + εDraw * β) * ((2 ^ 256 : ℕ) : ℝ≥0) := by
        by_cases hK0 : K = 0
        · -- Case 1: Uncapped depth (`K = 0`)
          set c := L.length * 2 ^ (256 - mchgBitWidth (bytes tree d))
          have hc_card : (Finset.univ.filter hit).card ≤ c := by
            have hsub : Finset.univ.filter hit ⊆
                satisfying fun a => trimMchg (bytes tree d) a ∈ ragExposedMchg L tree d j := by
              intro a ha; rw [mem_satisfying]; exact (Finset.mem_filter.mp ha).2.choose_spec.2
            calc (Finset.univ.filter hit).card
                ≤ (satisfying fun a => trimMchg (bytes tree d) a ∈ ragExposedMchg L tree d j).card := Finset.card_le_card hsub
              _ ≤ (ragExposedMchg L tree d j).card * 2 ^ (mchgDropBits (bytes tree d)) :=
                  card_filter_mem_le _ _ _ (card_trimMchg_any_fiber hbw32)
              _ ≤ ragMchgNodePool tree d j L * 2 ^ (256 - mchgBitWidth (bytes tree d)) :=
                  Nat.mul_le_mul_right _ ragCard_exposedMchg_le_nodePool
              _ ≤ c := Nat.mul_le_mul_right _ (ragMchgNodePool_le_length hd1 L)
          have hcM : c ≤ 2 ^ 256 := by
            have hl2 : L.length ≤ 2 ^ (mchgBitWidth (bytes tree d)) :=
              (show L.length ≤ 2 ^ 120 by omega).trans (Nat.pow_le_pow_right (by decide) (by omega))
            calc c = L.length * 2 ^ (256 - mchgBitWidth (bytes tree d)) := rfl
              _ ≤ 2 ^ (mchgBitWidth (bytes tree d)) * 2 ^ (256 - mchgBitWidth (bytes tree d)) := Nat.mul_le_mul_right _ hl2
              _ = 2 ^ 256 := h256.symm
          set φ₀ := αc * φ
          set Δ := (1 + αc * φ) * φ
          have hB0 : ∀ a : Digest, ¬ hit a →
              term tree (L ++ [(q, a)]) ≤ εDraw * ((logCap - L.length - 1 : ℕ) : ℝ≥0) * (W * (1 + φ₀) - 1) := by
            intro a hna
            have hself : nodeCredit tree d j (L ++ [(q, a)]) ≤ nodeCredit tree d j L + 0 := by
              have hno_all : ∀ j', ¬ ragIsMchgHitAtNode L tree d j' q a := by
                rintro j' ⟨isInt', hmq', hmem'⟩
                have heq := hmq'.symm.trans hm
                simp only [Option.some.injEq, Prod.mk.injEq] at heq
                have hj_eq : j' = j := heq.2.2.2.1; subst hj_eq
                exact hna ⟨isInt', hmq', hmem'⟩
              dsimp only [K, r] at hK0
              simp [nodeCredit, ragMchgHitNodes_snoc_nohit hno_all, hK0]
            have hsw := hsmooth_le a 0 hself
            dsimp only [term, W, φ₀]
            rw [List.length_append, List.length_singleton, show logCap - (L.length + 1) = logCap - L.length - 1 by omega]
            refine mul_le_mul_of_nonneg_left (tsub_le_tsub_right ?_ 1) zero_le
            have hm := bankMultR_add_mul_le tree H0 w αc 0 hαc_le1 zero_le
            simp only [zero_mul, mul_zero, add_zero] at hm hsw
            exact (bankMultR_mono tree hsw).trans hm
          have hB1 : ∀ a : Digest, hit a →
              term tree (L ++ [(q, a)]) ≤ εDraw * ((logCap - L.length - 1 : ℕ) : ℝ≥0) * (W * (1 + (φ₀ + Δ)) - 1) := by
            intro a _
            have hself : nodeCredit tree d j (L ++ [(q, a)]) ≤ nodeCredit tree d j L + 1 :=
              (nodeCredit_le_one tree d j (L ++ [(q, a)])).trans le_add_self
            have hsw := hsmooth_le a 1 hself
            dsimp only [term, W, φ₀, Δ]
            rw [List.length_append, List.length_singleton, show logCap - (L.length + 1) = logCap - L.length - 1 by omega]
            refine mul_le_mul_of_nonneg_left (tsub_le_tsub_right ?_ 1) zero_le
            have hm := bankMultR_add_mul_le tree H0 w αc 1 hαc_le1 le_rfl
            simpa only [one_mul] using (bankMultR_mono tree hsw).trans hm
          have hβ : ((logCap - L.length - 1 : ℕ) : ℝ≥0) * (φ₀ + (c : ℝ≥0) / ((2 ^ 256 : ℕ) : ℝ≥0) * Δ) ≤ β := by
            have hamgm : L.length * (logCap - L.length - 1) ≤ 2 ^ 238 := by
              have hsum : L.length + (logCap - L.length - 1) < 2 ^ 120 := by omega
              have h4 : 4 * (L.length * (logCap - L.length - 1)) ≤ (L.length + (logCap - L.length - 1)) ^ 2 :=
                four_mul_le_sq _ _
              have hsq : (L.length + (logCap - L.length - 1)) ^ 2 ≤ (2 ^ 120) ^ 2 :=
                Nat.pow_le_pow_left hsum.le 2
              have h240 : (2 ^ 120 : ℕ) ^ 2 = 4 * 2 ^ 238 := by norm_num
              omega
            have hc_rem : ((logCap - L.length - 1 : ℕ) : ℝ≥0) * ((c : ℝ≥0) / ((2 ^ 256 : ℕ) : ℝ≥0)) ≤
                ((2 ^ 238 : ℕ) : ℝ≥0) / ((2 ^ (mchgBitWidth (bytes tree d)) : ℕ) : ℝ≥0) := by
              dsimp only [c]
              rw [h256, Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ (by positivity), mul_div_assoc']
              gcongr
              rw [mul_comm]; exact_mod_cast hamgm
            rw [mul_add]
            rw [ite_eq_left hK0] at hbank_ineq
            by_cases hKc0 : Kc = 0
            · rw [ite_eq_left hKc0] at hbank_ineq
              have hα0 : αc = 0 := by simp [αc, hKc0]
              dsimp only [φ₀, Δ]; rw [hα0]
              simp only [zero_mul, zero_add, add_zero, mul_zero, one_mul, ← mul_assoc]
              calc ((logCap - L.length - 1 : ℕ) : ℝ≥0) * ((c : ℝ≥0) / ((2 ^ 256 : ℕ) : ℝ≥0)) * φ
                  ≤ ((2 ^ 238 : ℕ) : ℝ≥0) / ((2 ^ (mchgBitWidth (bytes tree d)) : ℕ) : ℝ≥0) * φ := by gcongr
                _ ≤ β := by
                    rw [hφ_eq, div_mul_div_comm]
                    dsimp only [β]
                    rw [div_le_div_iff₀ (mul_pos h2b_pos hAD_pos) (by norm_num)]
                    have hnat : 2 ^ 238 * ((A + wNat) ^ D - A ^ D) * 1895 ≤
                        bu * (2 ^ (mchgBitWidth (bytes tree d)) * A ^ D) := by
                      calc 2 ^ 238 * ((A + wNat) ^ D - A ^ D) * 1895
                          = 1895 * 2 ^ 238 * ((A + wNat) ^ D - A ^ D) := by ring
                        _ ≤ bu * 2 ^ (mchgBitWidth (bytes tree d)) * A ^ D := hbank_ineq
                        _ = bu * (2 ^ (mchgBitWidth (bytes tree d)) * A ^ D) := by ring
                    exact_mod_cast hnat
            · rw [ite_eq_right hKc0] at hbank_ineq
              have hKc_pos : (0 : ℝ≥0) < (Kc : ℝ≥0) := by exact_mod_cast (Nat.pos_of_ne_zero hKc0)
              have hα_val : αc = (Kc : ℝ≥0)⁻¹ := by simp [αc, hKc0]
              have hstep1 : ((logCap - L.length - 1 : ℕ) : ℝ≥0) * φ₀ +
                  ((logCap - L.length - 1 : ℕ) : ℝ≥0) * ((c : ℝ≥0) / ((2 ^ 256 : ℕ) : ℝ≥0) * Δ) ≤
                  ((2 ^ 120 : ℕ) : ℝ≥0) * φ₀ +
                  (((2 ^ 238 : ℕ) : ℝ≥0) / ((2 ^ (mchgBitWidth (bytes tree d)) : ℕ) : ℝ≥0)) * Δ := by
                rw [← mul_assoc ((logCap - L.length - 1 : ℕ) : ℝ≥0) ((c : ℝ≥0) / ((2 ^ 256 : ℕ) : ℝ≥0)) Δ]
                exact add_le_add (mul_le_mul_of_nonneg_right hrem_le zero_le)
                  (mul_le_mul_of_nonneg_right hc_rem zero_le)
              refine hstep1.trans ?_
              dsimp only [φ₀, Δ, β]
              rw [hα_val, hφ_eq]
              rw [← NNReal.coe_le_coe]
              push_cast
              have hKcR : (0 : ℝ) < Kc := by exact_mod_cast Nat.pos_of_ne_zero hKc0
              have h2bR : (0 : ℝ) < (2 : ℝ) ^ (mchgBitWidth (bytes tree d)) := by positivity
              have hADR : (0 : ℝ) < (A : ℝ) ^ D := by exact_mod_cast Nat.pow_pos (baseAllow_pos tree)
              have hnatR : (1895 : ℝ) * (2 ^ 120 * (2 : ℝ) ^ (mchgBitWidth (bytes tree d)) * (A : ℝ) ^ D +
                  2 ^ 238 * ((Kc : ℝ) * (A : ℝ) ^ D + (num : ℝ))) * (num : ℝ) ≤
                  (bu : ℝ) * (Kc : ℝ) * (2 : ℝ) ^ (mchgBitWidth (bytes tree d)) * (A : ℝ) ^ D * (A : ℝ) ^ D := by
                exact_mod_cast hbank_ineq
              have hdiv_pos : (0 : ℝ) < 1895 * (Kc : ℝ) * (2 : ℝ) ^ (mchgBitWidth (bytes tree d)) * ((A : ℝ) ^ D) * ((A : ℝ) ^ D) := by
                positivity
              refine le_of_mul_le_mul_right ?_ hdiv_pos
              calc _ = 1895 * (2 ^ 120 * (2 : ℝ) ^ (mchgBitWidth (bytes tree d)) * (A : ℝ) ^ D +
                    2 ^ 238 * ((Kc : ℝ) * (A : ℝ) ^ D + (num : ℝ))) * (num : ℝ) := by
                    field_simp [hKcR.ne', h2bR.ne', hADR.ne']; ring
                _ ≤ (bu : ℝ) * (Kc : ℝ) * (2 : ℝ) ^ (mchgBitWidth (bytes tree d)) * (A : ℝ) ^ D * (A : ℝ) ^ D := hnatR
                _ = _ := by ring
          exact Lvm.Bank.bank_step_drift_sum_le (A := Digest) (M := 2 ^ 256)
            fintype_card_digest (by positivity) hl (one_le_bankMultR tree H0)
            (fun a => term tree (L ++ [(q, a)])) hit c hc_card hcM hB0 hB1 hβ hβ1
        · -- Case 2: Capped depth (`K > 0`)
          rw [ite_eq_right hK0] at hbank_ineq
          have hK_pos_nat : 0 < K := Nat.pos_of_ne_zero hK0
          have hK_ge2 : 2 ≤ K := hK_ge.resolve_left hK0
          have hK_pos : (0 : ℝ≥0) < (K : ℝ≥0) := by exact_mod_cast hK_pos_nat
          have hKinv_le1 : (K : ℝ≥0)⁻¹ ≤ 1 := by
            rw [inv_le_one₀ hK_pos]; exact_mod_cast (by omega : 1 ≤ K)
          set m := ragMchgNodePool tree d j L
          by_cases hsat : j ∈ ragMchgHitNodes tree d L ∨ m = 0 ∨ K < m
          · -- Subcase 2a: Node `j` is already hit, unexposed (`m = 0`), or saturated (`m ≥ K + 1`):
            -- self-node `nodeCredit` does NOT increase for ANY `a : Digest`!
            have hself0 : ∀ a : Digest, nodeCredit tree d j (L ++ [(q, a)]) ≤ nodeCredit tree d j L + 0 := by
              intro a
              rw [add_zero]
              rcases hsat with hhitL | hm0 | hgtK
              · have hhitA : j ∈ ragMchgHitNodes tree d (L ++ [(q, a)]) :=
                  ragMchgHitNodes_subset_append tree d hhitL
                simp [nodeCredit, hhitL, hhitA]
              · have hno_hit : ¬ ragIsMchgHitAtNode L tree d j q a := by
                  rintro ⟨_, _, hmem⟩
                  have hcard0 : (ragExposedMchg L tree d j).card = 0 := by
                    have hle := ragCard_exposedMchg_le_nodePool (L := L) (tree := tree) (d := d) (j := j)
                    dsimp only [m] at hm0; omega
                  exact Finset.notMem_empty _ (Finset.card_eq_zero.mp hcard0 ▸ hmem)
                have hno_all : ∀ j', ¬ ragIsMchgHitAtNode L tree d j' q a := by
                  rintro j' ⟨isInt', hmq', hmem'⟩
                  have heq := hmq'.symm.trans hm
                  simp only [Option.some.injEq, Prod.mk.injEq] at heq
                  have hj_eq : j' = j := heq.2.2.2.1; subst hj_eq
                  exact hno_hit ⟨isInt', hmq', hmem'⟩
                have hpool1 : ragMchgNodePool tree d j (L ++ [(q, a)]) = 1 := by
                  rw [ragMchgNodePool_snoc, hm]
                  have : ragMchgNodePool tree d j L = 0 := hm0
                  cases isInt <;> simp [this, (show d ≠ d - 1 by omega)]
                unfold nodeCredit
                rw [ragMchgHitNodes_snoc_nohit hno_all, hpool1]
                change ragMchgNodePool tree d j L = 0 at hm0
                rw [hm0]
              · have hpool_ge : K ≤ ragMchgNodePool tree d j L - 1 := by
                  dsimp only [m] at hgtK; omega
                have h1le : (1 : ℝ≥0) ≤ ((ragMchgNodePool tree d j L - 1 : ℕ) : ℝ≥0) / (K : ℝ≥0) := by
                  rw [one_le_div hK_pos]; exact_mod_cast hpool_ge
                have hcur1 : nodeCredit tree d j L = 1 := by
                  dsimp only [K, r] at hK0 h1le
                  unfold nodeCredit
                  rw [ite_eq_right hK0]
                  split_ifs
                  · rfl
                  · exact min_eq_left h1le
                rw [hcur1]
                exact nodeCredit_le_one tree d j (L ++ [(q, a)])
            set φ₀ := αc * φ
            have hB : ∀ a : Digest,
                term tree (L ++ [(q, a)]) ≤ εDraw * ((logCap - L.length - 1 : ℕ) : ℝ≥0) * (W * (1 + φ₀) - 1) := by
              intro a
              have hsw := hsmooth_le a 0 (hself0 a)
              dsimp only [term, W, φ₀]
              rw [List.length_append, List.length_singleton, show logCap - (L.length + 1) = logCap - L.length - 1 by omega]
              refine mul_le_mul_of_nonneg_left (tsub_le_tsub_right ?_ 1) zero_le
              have hm := bankMultR_add_mul_le tree H0 w αc 0 hαc_le1 zero_le
              simp only [zero_mul, mul_zero, add_zero] at hm hsw
              exact (bankMultR_mono tree hsw).trans hm
            have hβ : ((logCap - L.length - 1 : ℕ) : ℝ≥0) * (φ₀ + ((0 : ℕ) : ℝ≥0) / ((2 ^ 256 : ℕ) : ℝ≥0) * 0) ≤ β := by
              simp only [Nat.cast_zero, zero_div, zero_mul, add_zero]
              by_cases hKc0 : Kc = 0
              · have hα0 : αc = 0 := by simp [αc, hKc0]
                simp [φ₀, hα0]
              · rw [ite_eq_right hKc0] at hbank_ineq
                have hKc_pos : (0 : ℝ≥0) < (Kc : ℝ≥0) := by exact_mod_cast Nat.pos_of_ne_zero hKc0
                have hα_val : αc = (Kc : ℝ≥0)⁻¹ := by simp [αc, hKc0]
                refine (mul_le_mul_of_nonneg_right hrem_le zero_le).trans ?_
                dsimp only [φ₀, β]; rw [hα_val, hφ_eq]
                rw [← NNReal.coe_le_coe]; push_cast
                have hKcR : (0 : ℝ) < Kc := by exact_mod_cast Nat.pos_of_ne_zero hKc0
                have hKR : (0 : ℝ) < K := by exact_mod_cast hK_pos_nat
                have h2bR : (0 : ℝ) < (2 : ℝ) ^ (mchgBitWidth (bytes tree d)) := by positivity
                have hADR : (0 : ℝ) < (A : ℝ) ^ D := by exact_mod_cast Nat.pow_pos (baseAllow_pos tree)
                have hnatR : (1895 : ℝ) * 2 ^ 120 *
                    (4 * (2 : ℝ) ^ (mchgBitWidth (bytes tree d)) * ((Kc : ℝ) + K) * (A : ℝ) ^ D +
                      ((K : ℝ) + 1) ^ 2 * ((Kc : ℝ) * (A : ℝ) ^ D + (num : ℝ))) * (num : ℝ) ≤
                    (bu : ℝ) * 4 * (K : ℝ) * (Kc : ℝ) * (2 : ℝ) ^ (mchgBitWidth (bytes tree d)) * (A : ℝ) ^ D * (A : ℝ) ^ D := by
                  exact_mod_cast hbank_ineq
                have hsub : (1895 : ℝ) * 2 ^ 120 * (4 * (2 : ℝ) ^ (mchgBitWidth (bytes tree d)) * (K : ℝ) * (A : ℝ) ^ D) * (num : ℝ) ≤
                    (bu : ℝ) * 4 * (K : ℝ) * (Kc : ℝ) * (2 : ℝ) ^ (mchgBitWidth (bytes tree d)) * (A : ℝ) ^ D * (A : ℝ) ^ D := by
                  have hdiff : (1895 : ℝ) * 2 ^ 120 *
                      (4 * (2 : ℝ) ^ (mchgBitWidth (bytes tree d)) * ((Kc : ℝ) + K) * (A : ℝ) ^ D +
                        ((K : ℝ) + 1) ^ 2 * ((Kc : ℝ) * (A : ℝ) ^ D + (num : ℝ))) * (num : ℝ) -
                      (1895 : ℝ) * 2 ^ 120 * (4 * (2 : ℝ) ^ (mchgBitWidth (bytes tree d)) * (K : ℝ) * (A : ℝ) ^ D) * (num : ℝ) =
                      (1895 : ℝ) * 2 ^ 120 *
                      (4 * (2 : ℝ) ^ (mchgBitWidth (bytes tree d)) * (Kc : ℝ) * (A : ℝ) ^ D +
                        ((K : ℝ) + 1) ^ 2 * ((Kc : ℝ) * (A : ℝ) ^ D + (num : ℝ))) * (num : ℝ) := by ring
                  have hnn : (0 : ℝ) ≤ (1895 : ℝ) * 2 ^ 120 *
                      (4 * (2 : ℝ) ^ (mchgBitWidth (bytes tree d)) * (Kc : ℝ) * (A : ℝ) ^ D +
                        ((K : ℝ) + 1) ^ 2 * ((Kc : ℝ) * (A : ℝ) ^ D + (num : ℝ))) * (num : ℝ) := by positivity
                  linarith
                have hdiv_pos : (0 : ℝ) < 1895 * 4 * (K : ℝ) * (Kc : ℝ) * (2 : ℝ) ^ (mchgBitWidth (bytes tree d)) * (A : ℝ) ^ D * (A : ℝ) ^ D := by
                  positivity
                refine le_of_mul_le_mul_right ?_ hdiv_pos
                calc _ = (1895 : ℝ) * 2 ^ 120 * (4 * (2 : ℝ) ^ (mchgBitWidth (bytes tree d)) * (K : ℝ) * (A : ℝ) ^ D) * (num : ℝ) := by
                      field_simp [hKcR.ne', hADR.ne']; ring
                  _ ≤ (bu : ℝ) * 4 * (K : ℝ) * (Kc : ℝ) * (2 : ℝ) ^ (mchgBitWidth (bytes tree d)) * (A : ℝ) ^ D * (A : ℝ) ^ D := hsub
                  _ = _ := by ring
            exact Lvm.Bank.bank_step_drift_sum_le (A := Digest) (M := 2 ^ 256)
              fintype_card_digest (by positivity) hl (one_le_bankMultR tree H0)
              (fun a => term tree (L ++ [(q, a)])) (fun _ => False) 0 (by simp) (Nat.zero_le _)
              (fun a _ => hB a) (fun _ h => h.elim) hβ hβ1
          · -- Subcase 2b: Active capped node (`j ∉ Hit`, `1 ≤ m ≤ K`)
            push Not at hsat
            obtain ⟨hnoL, hm_pos_ne, hm_leK⟩ := hsat
            have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm_pos_ne
            set c := m * 2 ^ (256 - mchgBitWidth (bytes tree d))
            have hc_card : (Finset.univ.filter hit).card ≤ c := by
              have hsub : Finset.univ.filter hit ⊆
                  satisfying fun a => trimMchg (bytes tree d) a ∈ ragExposedMchg L tree d j := by
                intro a ha; rw [mem_satisfying]; exact (Finset.mem_filter.mp ha).2.choose_spec.2
              calc (Finset.univ.filter hit).card
                  ≤ (satisfying fun a => trimMchg (bytes tree d) a ∈ ragExposedMchg L tree d j).card := Finset.card_le_card hsub
                _ ≤ (ragExposedMchg L tree d j).card * 2 ^ (mchgDropBits (bytes tree d)) :=
                    card_filter_mem_le _ _ _ (card_trimMchg_any_fiber hbw32)
                _ ≤ c := Nat.mul_le_mul_right _ ragCard_exposedMchg_le_nodePool
            have hcM : c ≤ 2 ^ 256 := by
              have hm_le_len : m ≤ L.length := ragMchgNodePool_le_length hd1 L
              have hl2 : m ≤ 2 ^ (mchgBitWidth (bytes tree d)) :=
                (show m ≤ 2 ^ 120 by omega).trans (Nat.pow_le_pow_right (by decide) (by omega))
              calc c = m * 2 ^ (256 - mchgBitWidth (bytes tree d)) := rfl
                _ ≤ 2 ^ (mchgBitWidth (bytes tree d)) * 2 ^ (256 - mchgBitWidth (bytes tree d)) := Nat.mul_le_mul_right _ hl2
                _ = 2 ^ 256 := h256.symm
            have hcur_eq : nodeCredit tree d j L = ((m - 1 : ℕ) : ℝ≥0) / (K : ℝ≥0) := by
              have hm_le : ragMchgNodePool tree d j L - 1 ≤ K := by dsimp only [m] at hm_leK; omega
              dsimp only [K, r] at hK0
              unfold nodeCredit
              rw [ite_eq_right hnoL, ite_eq_right hK0]
              exact min_eq_right ((div_le_one hK_pos).mpr (by exact_mod_cast hm_le))
            set α_hit : ℝ≥0 := ((K + 1 - m : ℕ) : ℝ≥0) / (K : ℝ≥0)
            have hα_hit_le1 : α_hit ≤ 1 := by
              dsimp only [α_hit]; rw [div_le_one hK_pos]; exact_mod_cast (by omega : K + 1 - m ≤ K)
            have hKinv_le_hit : (K : ℝ≥0)⁻¹ ≤ α_hit := by
              dsimp only [α_hit]; rw [← one_div]
              exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : 1 ≤ K + 1 - m)) zero_le
            -- Set φ₀ = (αc + K⁻¹) * φ, Δ = (1 + αc * φ) * α_hit * φ
            -- Note: on ¬hit, δself = K⁻¹, so αc*w + K⁻¹*w = (αc + K⁻¹)*w; since αc + K⁻¹ ≤ 1, bankMultR(H0 + (αc+K⁻¹)*w) ≤ W*(1 + (αc+K⁻¹)*φ)!
            -- On hit, δself = α_hit, so bankMultR(H0 + (αc*w + α_hit*w)) ≤ W*(1 + αc*φ + (1 + αc*φ)*α_hit*φ) ≤ W*(1 + φ₀ + Δ)!
            have hsum_le1 : αc + (K : ℝ≥0)⁻¹ ≤ 1 := by
              dsimp only [αc]
              split_ifs with h0
              · simpa using hKinv_le1
              · have hKc2 : 2 ≤ Kc := hKc_ge.resolve_left h0
                rw [← NNReal.coe_le_coe]; push_cast
                have h1 : (Kc : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hKc2)
                have h2 : (K : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hK_ge2)
                linarith
            set φ₀ := (αc + (K : ℝ≥0)⁻¹) * φ
            set Δ := (1 + αc * φ) * (α_hit * φ)
            have hB0 : ∀ a : Digest, ¬ hit a →
                term tree (L ++ [(q, a)]) ≤ εDraw * ((logCap - L.length - 1 : ℕ) : ℝ≥0) * (W * (1 + φ₀) - 1) := by
              intro a hna
              have hno_all : ∀ j', ¬ ragIsMchgHitAtNode L tree d j' q a := by
                rintro j' ⟨isInt', hmq', hmem'⟩
                have heq := hmq'.symm.trans hm
                simp only [Option.some.injEq, Prod.mk.injEq] at heq
                have hj_eq : j' = j := heq.2.2.2.1; subst hj_eq
                exact hna ⟨isInt', hmq', hmem'⟩
              have hnoA : j ∉ ragMchgHitNodes tree d (L ++ [(q, a)]) := by
                rw [ragMchgHitNodes_snoc_nohit hno_all]; exact hnoL
              have hself : nodeCredit tree d j (L ++ [(q, a)]) ≤ nodeCredit tree d j L + (K : ℝ≥0)⁻¹ := by
                have h := nodeCredit_pool_step_le tree d j L q a hnoA (by
                  rw [ragMchgNodePool_snoc, hm]
                  cases isInt <;> simp [(show d ≠ d - 1 by omega)])
                simpa [K, r, hK0] using h
              have hsw := hsmooth_le a (K : ℝ≥0)⁻¹ hself
              have hsw' : smoothWeight tree (L ++ [(q, a)]) ≤ H0 + ((αc + (K : ℝ≥0)⁻¹) * w + 0 * w) := by
                simpa [add_mul, zero_mul, add_zero] using hsw
              dsimp only [term, W, φ₀]
              rw [List.length_append, List.length_singleton, show logCap - (L.length + 1) = logCap - L.length - 1 by omega]
              refine mul_le_mul_of_nonneg_left (tsub_le_tsub_right ?_ 1) zero_le
              have hm := bankMultR_add_mul_le tree H0 w (αc + (K : ℝ≥0)⁻¹) 0 hsum_le1 zero_le
              simp only [zero_mul, mul_zero, add_zero] at hm hsw'
              exact (bankMultR_mono tree hsw').trans hm
            have hB1 : ∀ a : Digest, hit a →
                term tree (L ++ [(q, a)]) ≤ εDraw * ((logCap - L.length - 1 : ℕ) : ℝ≥0) * (W * (1 + (φ₀ + Δ)) - 1) := by
              intro a _
              have hself : nodeCredit tree d j (L ++ [(q, a)]) ≤ nodeCredit tree d j L + α_hit := by
                rw [hcur_eq]
                have hle1 : nodeCredit tree d j (L ++ [(q, a)]) ≤ 1 := nodeCredit_le_one tree d j (L ++ [(q, a)])
                have hsum1 : ((m - 1 : ℕ) : ℝ≥0) / (K : ℝ≥0) + α_hit = 1 := by
                  dsimp only [α_hit]
                  rw [← add_div, ← Nat.cast_add, show m - 1 + (K + 1 - m) = K by omega, div_self hK_pos.ne']
                exact hle1.trans (le_of_eq hsum1.symm)
              have hsw := hsmooth_le a α_hit hself
              dsimp only [term, W, φ₀, Δ]
              rw [List.length_append, List.length_singleton, show logCap - (L.length + 1) = logCap - L.length - 1 by omega]
              refine mul_le_mul_of_nonneg_left (tsub_le_tsub_right ?_ 1) zero_le
              have hm := bankMultR_add_mul_le tree H0 w αc α_hit hαc_le1 hα_hit_le1
              refine ((bankMultR_mono tree hsw).trans hm).trans ?_
              have hge : αc * φ + (1 + αc * φ) * (α_hit * φ) ≤ (αc + (K : ℝ≥0)⁻¹) * φ + (1 + αc * φ) * (α_hit * φ) :=
                add_le_add (by rw [add_mul]; exact le_self_add) le_rfl
              gcongr
            have hβ : ((logCap - L.length - 1 : ℕ) : ℝ≥0) * (φ₀ + (c : ℝ≥0) / ((2 ^ 256 : ℕ) : ℝ≥0) * Δ) ≤ β := by
              have h4m : 4 * (m * (K + 1 - m)) ≤ (K + 1) ^ 2 := by
                have h := four_mul_le_sq m (K + 1 - m)
                rwa [show m + (K + 1 - m) = K + 1 by omega] at h
              have hc_hit : (c : ℝ≥0) / ((2 ^ 256 : ℕ) : ℝ≥0) * α_hit ≤
                  (((K + 1) ^ 2 : ℕ) : ℝ≥0) / ((4 * K * 2 ^ (mchgBitWidth (bytes tree d)) : ℕ) : ℝ≥0) := by
                dsimp only [c, α_hit]
                rw [h256, Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ (by positivity), div_mul_div_comm]
                rw [div_le_div_iff₀ (mul_pos h2b_pos hK_pos) (by positivity)]
                have hnat : m * (K + 1 - m) * (4 * K * 2 ^ (mchgBitWidth (bytes tree d))) ≤
                    (K + 1) ^ 2 * (2 ^ (mchgBitWidth (bytes tree d)) * K) := by
                  calc m * (K + 1 - m) * (4 * K * 2 ^ (mchgBitWidth (bytes tree d)))
                      = (4 * (m * (K + 1 - m))) * (2 ^ (mchgBitWidth (bytes tree d)) * K) := by ring
                    _ ≤ (K + 1) ^ 2 * (2 ^ (mchgBitWidth (bytes tree d)) * K) :=
                        Nat.mul_le_mul_right _ h4m
                exact_mod_cast hnat
              have hstep1 : ((logCap - L.length - 1 : ℕ) : ℝ≥0) * (φ₀ + (c : ℝ≥0) / ((2 ^ 256 : ℕ) : ℝ≥0) * Δ) ≤
                  ((2 ^ 120 : ℕ) : ℝ≥0) * ((αc + (K : ℝ≥0)⁻¹) * φ +
                    (((K + 1) ^ 2 : ℕ) : ℝ≥0) / ((4 * K * 2 ^ (mchgBitWidth (bytes tree d)) : ℕ) : ℝ≥0) * ((1 + αc * φ) * φ)) := by
                refine mul_le_mul hrem_le ?_ zero_le zero_le
                refine add_le_add le_rfl ?_
                dsimp only [Δ]
                calc (c : ℝ≥0) / ((2 ^ 256 : ℕ) : ℝ≥0) * ((1 + αc * φ) * (α_hit * φ))
                    = ((c : ℝ≥0) / ((2 ^ 256 : ℕ) : ℝ≥0) * α_hit) * ((1 + αc * φ) * φ) := by ring
                  _ ≤ _ := mul_le_mul_of_nonneg_right hc_hit zero_le
              refine hstep1.trans ?_
              by_cases hKc0 : Kc = 0
              · rw [ite_eq_left hKc0] at hbank_ineq
                have hα0 : αc = 0 := by simp [αc, hKc0]
                rw [hα0]; simp only [zero_add, zero_mul, add_zero, one_mul]
                dsimp only [β]; rw [hφ_eq]
                rw [← NNReal.coe_le_coe]; push_cast
                have hKR : (0 : ℝ) < K := by exact_mod_cast hK_pos_nat
                have h2bR : (0 : ℝ) < (2 : ℝ) ^ (mchgBitWidth (bytes tree d)) := by positivity
                have hADR : (0 : ℝ) < (A : ℝ) ^ D := by exact_mod_cast Nat.pow_pos (baseAllow_pos tree)
                have hnatR : (1895 : ℝ) * 2 ^ 120 *
                    (4 * (2 : ℝ) ^ (mchgBitWidth (bytes tree d)) + ((K : ℝ) + 1) ^ 2) * (num : ℝ) ≤
                    (bu : ℝ) * 4 * (K : ℝ) * (2 : ℝ) ^ (mchgBitWidth (bytes tree d)) * (A : ℝ) ^ D := by
                  exact_mod_cast hbank_ineq
                have hdiv_pos : (0 : ℝ) < 1895 * 4 * (K : ℝ) * (2 : ℝ) ^ (mchgBitWidth (bytes tree d)) * (A : ℝ) ^ D := by
                  positivity
                refine le_of_mul_le_mul_right ?_ hdiv_pos
                calc _ = (1895 : ℝ) * 2 ^ 120 *
                      (4 * (2 : ℝ) ^ (mchgBitWidth (bytes tree d)) + ((K : ℝ) + 1) ^ 2) * (num : ℝ) := by
                      field_simp [hKR.ne', h2bR.ne', hADR.ne']; ring
                  _ ≤ (bu : ℝ) * 4 * (K : ℝ) * (2 : ℝ) ^ (mchgBitWidth (bytes tree d)) * (A : ℝ) ^ D := hnatR
                  _ = _ := by ring
              · rw [ite_eq_right hKc0] at hbank_ineq
                have hα_val : αc = (Kc : ℝ≥0)⁻¹ := by simp [αc, hKc0]
                rw [hα_val]; dsimp only [β]; rw [hφ_eq]
                rw [← NNReal.coe_le_coe]; push_cast
                have hKcR : (0 : ℝ) < Kc := by exact_mod_cast Nat.pos_of_ne_zero hKc0
                have hKR : (0 : ℝ) < K := by exact_mod_cast hK_pos_nat
                have h2bR : (0 : ℝ) < (2 : ℝ) ^ (mchgBitWidth (bytes tree d)) := by positivity
                have hADR : (0 : ℝ) < (A : ℝ) ^ D := by exact_mod_cast Nat.pow_pos (baseAllow_pos tree)
                have hnatR : (1895 : ℝ) * 2 ^ 120 *
                    (4 * (2 : ℝ) ^ (mchgBitWidth (bytes tree d)) * ((Kc : ℝ) + K) * (A : ℝ) ^ D +
                      ((K : ℝ) + 1) ^ 2 * ((Kc : ℝ) * (A : ℝ) ^ D + (num : ℝ))) * (num : ℝ) ≤
                    (bu : ℝ) * 4 * (K : ℝ) * (Kc : ℝ) * (2 : ℝ) ^ (mchgBitWidth (bytes tree d)) * (A : ℝ) ^ D * (A : ℝ) ^ D := by
                  exact_mod_cast hbank_ineq
                have hdiv_pos : (0 : ℝ) < 1895 * 4 * (K : ℝ) * (Kc : ℝ) * (2 : ℝ) ^ (mchgBitWidth (bytes tree d)) * (A : ℝ) ^ D * (A : ℝ) ^ D := by
                  positivity
                refine le_of_mul_le_mul_right ?_ hdiv_pos
                calc _ = (1895 : ℝ) * 2 ^ 120 *
                      (4 * (2 : ℝ) ^ (mchgBitWidth (bytes tree d)) * ((Kc : ℝ) + K) * (A : ℝ) ^ D +
                        ((K : ℝ) + 1) ^ 2 * ((Kc : ℝ) * (A : ℝ) ^ D + (num : ℝ))) * (num : ℝ) := by
                      field_simp [hKcR.ne', hKR.ne', h2bR.ne', hADR.ne']; ring
                  _ ≤ (bu : ℝ) * 4 * (K : ℝ) * (Kc : ℝ) * (2 : ℝ) ^ (mchgBitWidth (bytes tree d)) * (A : ℝ) ^ D * (A : ℝ) ^ D := hnatR
                  _ = _ := by ring
            exact Lvm.Bank.bank_step_drift_sum_le (A := Digest) (M := 2 ^ 256)
              fintype_card_digest (by positivity) hl (one_le_bankMultR tree H0)
              (fun a => term tree (L ++ [(q, a)])) hit c hc_card hcM hB0 hB1 hβ hβ1
      have hεβ : εDraw * β = (bankUnits L q : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139 := by
        unfold bankUnits εDraw
        rw [ite_eq_right hnil, hm]
        dsimp only [β, bu, ru, r]
        rw [ite_eq_left hbw]
        rw [← NNReal.coe_inj]; push_cast; ring
      have hreassemble : term tree L + ∑ t ∈ (Finset.range 3).erase tree, term t L =
          ∑ t ∈ Finset.range 3, term t L :=
        Finset.add_sum_erase (Finset.range 3) (fun t => term t L) hmem3
      calc (∑ a : Digest, term tree (L ++ [(q, a)])) +
            ∑ t ∈ (Finset.range 3).erase tree, ∑ a : Digest, term t (L ++ [(q, a)])
          ≤ (term tree L + εDraw * β) * ((2 ^ 256 : ℕ) : ℝ≥0) +
              ∑ t ∈ (Finset.range 3).erase tree, term t L * 2 ^ 256 :=
            add_le_add hmain (Finset.sum_le_sum hother)
        _ = ((term tree L + ∑ t ∈ (Finset.range 3).erase tree, term t L) +
              (bankUnits L q : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139) * 2 ^ 256 := by
            rw [hεβ, ← Finset.sum_mul, Nat.cast_pow, Nat.cast_ofNat]
            ring
        _ = (∑ t ∈ Finset.range 3, term t L +
              (bankUnits L q : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139) * 2 ^ 256 := by
            rw [hreassemble]
    · -- `bw ≥ 31`: zero bank drift (`capK_child_zero_of_top` guarantees no capped child is touched!)
      have hle : ∀ a : Digest, bankMchg (L ++ [(q, a)]) ≤ bankMchg L := fun a => by
        unfold bankMchg logExcess treeExcess
        have hsame : ∀ t ∈ Finset.range 3, smoothWeight t (L ++ [(q, a)]) = smoothWeight t L := by
          intro t _
          by_cases hteq : t = tree
          · subst t
            unfold smoothWeight
            refine Finset.sum_congr rfl fun k hk => ?_
            have hk_lt : k < height tree := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
            have hk_bw : bytes tree (k + 1) < 31 := (Finset.mem_filter.mp hk).2
            congr 1
            refine Finset.sum_congr rfl fun j' _ => ?_
            have hne_d : d ≠ k + 1 := fun h => hbw (hb.2.2.2.1.trans_lt (h ▸ hk_bw))
            have hno_k : ∀ j'', ¬ ragIsMchgHitAtNode L tree (k + 1) j'' q a := by
              rintro j'' ⟨_, hmq, _⟩
              rw [hm, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at hmq
              exact hne_d hmq.2.2.1
            unfold nodeCredit
            rw [ragMchgHitNodes_snoc_nohit hno_k]
            by_cases hk_c : k = d
            · subst k
              have hK0 : BitLabels.capK tree (height tree - (d + 1)) = 0 := by
                have hd25 : d < 25 := by
                  have : height tree ≤ 24 := by unfold height; split_ifs <;> decide
                  omega
                exact capK_child_zero_of_top ⟨tree, hb.1⟩ ⟨d, hd25⟩ hb.2.1
                  (by rwa [← hb.2.2.2.1]) (by dsimp; omega)
              simp [hK0]
            · rw [ragMchgNodePool_snoc, hm]
              cases isInt <;> simp [hne_d, (show d ≠ k by omega)]
          · have hm' : classify q = some (decide ((if isInt then 1 else 0) = 1), tree, d, j, bw) := by
              cases isInt <;> simpa using hm
            exact smoothWeight_snoc_other_tree hm' hteq a
        rw [Finset.sum_congr rfl fun t ht => by rw [hsame t ht]]
        rw [List.length_append, List.length_singleton]
        gcongr
        omega
      calc ∑ a : Digest, bankMchg (L ++ [(q, a)])
          ≤ ∑ _a : Digest, bankMchg L := Finset.sum_le_sum fun a _ => hle a
        _ = (bankMchg L + (bankUnits L q : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139) * 2 ^ 256 := by
            unfold bankUnits; rw [ite_eq_right hnil, hm]; dsimp only; rw [ite_eq_right hbw]
            rw [Finset.sum_const, Finset.card_univ, fintype_card_digest, nsmul_eq_mul, mul_comm,
              Nat.cast_pow, Nat.cast_ofNat, Nat.cast_zero, zero_mul, add_zero]

end Packed674.JointBinding

end ScopePackedMeanBank
end BroadPackedBundle0303Part1

section BroadPackedBundle0304
section ScopePackedJointCharge

namespace Packed674.JointLedger
open RecursionFast Lvm.FS Lvm.Bip Lvm6.Params17BS JointBinding Finset
open Multiproof.TruncatedMerkle (satisfying mem_satisfying)
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 1300000
set_option exponentiation.threshold 10000
attribute [local irreducible] Finset.univ

def retroUnits (q : ByteArray) : Nat :=
  match classify q with
  | some (_,t,d,_,w) => if w < 31 then BitLabels.retroShare t (height t - d) else 0
  | none => 0

structure RetroLaw (retro : Log → Prop) : Prop where
  empty : ¬retro []
  first : ∀ q a, ¬retro [(q,a)]
  step : ∀ {L : Log} {q : ByteArray}, L.length < logCap → ¬FullBad L →
    ¬ragBadTop28 L → ¬retro L → q ∉ L.map Prod.fst →
    ((satisfying fun a => retro (L ++ [(q,a)])).card : ℝ≥0) ≤
      ((retroUnits q : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139) * 2^256

def bindingCost (retro : Log → Prop) (L : Log) : ℝ≥0 :=
  if ragBadTop28 L ∨ retro L then 1 else PTop (ragMTop L) + bankMchg L

def topUnits (q : ByteArray) : Nat := if ragIsTopMchg q then 1024 else 0
def jointUnits (L : Log) (q : ByteArray) :=
  topUnits q + bankUnits L q + (if L = [] then 0 else retroUnits q)

theorem jointUnits_le (L : Log) (q : ByteArray) :
    jointUnits L q ≤ (if L = [] then 1026 else 1895) := by
  unfold jointUnits topUnits ragIsTopMchg bankUnits retroUnits
  cases h : classify q with
  | none => split_ifs <;> simp
  | some v =>
    obtain ⟨b,t,d,j,w⟩ := v
    have hrs := retroShare_le t (height t - d)
    simp only [show mchgTopBytes = 31 by decide,decide_eq_true_eq]
    split_ifs <;> omega

theorem jointUnits_none (L : Log) {q : ByteArray} (h : classify q = none) :
    jointUnits L q = 0 := by
  by_cases hL : L = [] <;> simp [jointUnits, topUnits, ragIsTopMchg, bankUnits, retroUnits, h, hL]

end
end Packed674.JointLedger

end ScopePackedJointCharge

section ScopePackedJointChargeStep

namespace Packed674.JointLedger
open RecursionFast Lvm.FS Lvm.Bip Lvm6.Params17BS JointBinding Finset
open Multiproof.TruncatedMerkle (satisfying mem_satisfying)
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 1300000
set_option exponentiation.threshold 10000
attribute [local irreducible] Finset.univ

theorem top_charge {L : Log} {q : ByteArray} (hl : L.length < logCap) (old : ¬ragBadTop28 L) :
    (∑ a : Digest, ((if ragBadTop28 (L ++ [(q,a)]) then 1 else 0 : ℝ≥0) +
      PTop (ragMTop (L ++ [(q,a)])))) ≤
      (PTop (ragMTop L) + (topUnits q : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139) * 2^256 := by
  let m := ragMTop L
  have bound : (satisfying fun a => ragBadTop28 (L ++ [(q,a)])).card ≤
      if ragIsTopMchg q then m * 2 ^ (8 * (32 - mchgTopBytes)) else 0 := by
    apply (ragCard_badTop28_snoc old).trans
    unfold ragIsTopMchg
    cases hm : classify q with
    | none => exact le_rfl
    | some v =>
      obtain ⟨b,t,d,j,w⟩ := v
      by_cases hw : w = mchgTopBytes ∧ 1 ≤ d
      · simp [hw,m]
      · simp [hw]
  rw [sum_add_distrib,sum_boole]
  simp only [ragMTop_snoc,sum_const,card_univ,fintype_card_digest,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  apply le_trans (add_le_add (Nat.cast_le.mpr bound) le_rfl)
  unfold topUnits
  cases h : ragIsTopMchg q with
  | false => simp [mul_comm]
  | true =>
    have step := PTop_step_real (m := m) ((ragMTop_le_length L).trans_lt hl)
    rw [← NNReal.coe_le_coe]
    simp only [ite_true]
    push_cast
    change _ + _ * (PTop (m + 1) : ℝ) ≤ ((PTop m : ℝ) + _) * _
    norm_num [show mchgTopBytes = 31 by decide,logCap] at step ⊢
    linarith only [step]

variable {retro : Log → Prop} {L : Log} {q : ByteArray}
attribute [local irreducible] bankMchg logExcess PTop

theorem retro_charge (hr : RetroLaw retro) (hl : L.length < logCap) (hb : ¬FullBad L)
    (ht : ¬ragBadTop28 L) (hn : ¬retro L) (hf : q ∉ L.map Prod.fst) :
    (∑ a : Digest, (if retro (L ++ [(q,a)]) then 1 else 0 : ℝ≥0)) ≤
      (((if L = [] then 0 else retroUnits q : Nat) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139) * 2^256 := by
  by_cases e : L = []
  · subst L; simp [hr.first]
  rw [sum_boole,ite_eq_right e]
  exact hr.step hl hb ht hn hf

theorem binding_step (hr : RetroLaw retro) (hl : L.length < logCap) (hb : ¬FullBad L)
    (hs : bindingCost retro L < 1) (hf : q ∉ L.map Prod.fst) :
    (∑ a : Digest, bindingCost retro (L ++ [(q,a)])) ≤
      (bindingCost retro L + (jointUnits L q : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139) * 2^256 := by
  have clean : ¬(ragBadTop28 L ∨ retro L) := by
    intro h; rw [bindingCost,ite_eq_left h] at hs; exact lt_irrefl _ hs
  obtain ⟨ht,hn⟩ := not_or.mp clean
  rw [bindingCost,ite_eq_right clean] at hs
  let top := fun X : Log => (if ragBadTop28 X then 1 else 0 : ℝ≥0) + PTop (ragMTop X)
  apply le_trans (b := ∑ a : Digest, (top (L ++ [(q,a)]) + bankMchg (L ++ [(q,a)]) +
    (if retro (L ++ [(q,a)]) then 1 else 0 : ℝ≥0)))
  · apply sum_le_sum
    intro a _
    unfold bindingCost top
    split
    next bad =>
      rcases bad with bad|bad
      · rw [ite_eq_left bad]
        exact le_trans (le_trans le_self_add le_self_add) le_self_add
      · rw [ite_eq_left bad]
        exact le_add_self
    next good =>
      rw [ite_eq_right (not_or.mp good).1,ite_eq_right (not_or.mp good).2,zero_add,add_zero]
  rw [sum_add_distrib,sum_add_distrib]
  apply le_trans (add_le_add (add_le_add (top_charge hl ht) (bankMchg_step hl))
    (retro_charge hr hl hb ht hn hf))
  rw [bindingCost,ite_eq_right clean,jointUnits,Nat.cast_add,Nat.cast_add]
  generalize (2 : ℝ≥0)⁻¹ ^ 139 = u, (2 : ℝ≥0) ^ 256 = M
  exact le_of_eq (by ring)

theorem binding_step_release (hr : RetroLaw retro) (hl : L.length < logCap) (hb : ¬FullBad L)
    (hs : bindingCost retro L < 1) (hf : q ∉ L.map Prod.fst) (hm : classify q = none) :
    (∑ a : Digest, bindingCost retro (L ++ [(q,a)])) + logExcess L * 2^256 ≤
      bindingCost retro L * 2^256 := by
  have clean : ¬(ragBadTop28 L ∨ retro L) := by
    intro h; rw [bindingCost,ite_eq_left h] at hs; exact lt_irrefl _ hs
  obtain ⟨ht,hn⟩ := not_or.mp clean
  have htop0 : topUnits q = 0 := by simp [topUnits, ragIsTopMchg, hm]
  have hret0 : retroUnits q = 0 := by simp [retroUnits, hm]
  let top := fun X : Log => (if ragBadTop28 X then 1 else 0 : ℝ≥0) + PTop (ragMTop X)
  have h1 : ∑ a : Digest, bindingCost retro (L ++ [(q,a)]) ≤
      ∑ a : Digest, (top (L ++ [(q,a)]) + bankMchg (L ++ [(q,a)]) +
        (if retro (L ++ [(q,a)]) then 1 else 0 : ℝ≥0)) := by
    refine sum_le_sum fun a _ => ?_
    unfold bindingCost top
    split
    next bad =>
      rcases bad with bad|bad
      · rw [ite_eq_left bad]; exact le_trans (le_trans le_self_add le_self_add) le_self_add
      · rw [ite_eq_left bad]; exact le_add_self
    next good =>
      rw [ite_eq_right (not_or.mp good).1,ite_eq_right (not_or.mp good).2,zero_add,add_zero]
  have hbank_rel : (∑ a : Digest, bankMchg (L ++ [(q,a)])) + logExcess L * 2^256 =
      bankMchg L * 2^256 := bankMchg_sum_release hl hm
  have htc := top_charge (q := q) hl ht
  rw [htop0, Nat.cast_zero, zero_mul, add_zero] at htc
  have hrc := retro_charge (L := L) (q := q) hr hl hb ht hn hf
  rw [hret0, ite_self, Nat.cast_zero, zero_mul, zero_mul] at hrc
  calc (∑ a : Digest, bindingCost retro (L ++ [(q,a)])) + logExcess L * 2^256
      ≤ (∑ a : Digest, top (L ++ [(q,a)]) + ∑ a : Digest, bankMchg (L ++ [(q,a)]) +
          ∑ a : Digest, (if retro (L ++ [(q,a)]) then 1 else 0 : ℝ≥0)) + logExcess L * 2^256 := by
        rw [← sum_add_distrib, ← sum_add_distrib]; exact add_le_add h1 le_rfl
    _ ≤ (PTop (ragMTop L) * 2^256 + ∑ a : Digest, bankMchg (L ++ [(q,a)]) + 0) + logExcess L * 2^256 :=
        add_le_add (add_le_add (add_le_add htc le_rfl) hrc) le_rfl
    _ = PTop (ragMTop L) * 2^256 + ((∑ a : Digest, bankMchg (L ++ [(q,a)])) + logExcess L * 2^256) := by
        rw [add_zero, add_assoc]
    _ = (PTop (ragMTop L) + bankMchg L) * 2^256 := by rw [hbank_rel, add_mul]
    _ = bindingCost retro L * 2^256 := by rw [bindingCost, ite_eq_right clean]

end
end Packed674.JointLedger

end ScopePackedJointChargeStep
end BroadPackedBundle0304
