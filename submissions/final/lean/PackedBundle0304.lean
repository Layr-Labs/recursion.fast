import PackedIndexKeys
import BipartiteBank
import Batteries.Tactic.OpenPrivate

section BroadPackedBundle0303Part1
section ScopePackedRagged



namespace Packed674.Binding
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
def height (t : Nat) := if t = 0 then 24 else if t = 1 then 23 else 22
def bytes (t d : Nat) :=
  if d = 0 then 32 else Layer.widthByRem t (height t - d)
def cap (t d : Nat) := mchgCapOfBytes (bytes t d)
def drift (t d : Nat) := mchgDeltaU (bytes t d)

def classify (q : ByteArray) : Option (Bool × Nat × Nat × Nat × Nat) := do
  guard (q.size = 69 ∨ q.size = 261)
  let (_,n) ← mchgHdr5Parts q
  let t := n / 2^29
  let i := n % 2^29
  let d := i.log2
  guard (t < 3 ∧ 1 ≤ i ∧ d ≤ height t ∧ i - 2^d < 2^d)
  return (decide (q.size = 69),t,d,i - 2^d,bytes t d)

theorem classify_bounds {q : ByteArray} {isInt : Bool} {tree d j bw : ℕ}
    (h : classify q = some (isInt, tree, d, j, bw)) :
    tree < 3 ∧ d ≤ height tree ∧ j < 2 ^ d ∧ bw = bytes tree d ∧
      (q.size = 69 ∨ q.size = 261) := by
  simp only [classify,guard,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at h
  split_ifs at h <;> simp_all [Prod.mk.injEq]
  grind

theorem bytes_range {tree d : ℕ} (_ht : tree < 3) (_hd : d ≤ height tree) :
    4 ≤ bytes tree d ∧ bytes tree d ≤ 32 := by
  unfold bytes Layer.widthByRem
  split_ifs <;> omega

theorem parent_top : ∀ tree d, tree < 3 → 1 ≤ d → d ≤ height tree →
    bytes tree d = mchgTopBytes → mchgTopBytes ≤ bytes tree (d - 1) := by
  intro t d ht hd hi eq
  change bytes t d = 31 at eq
  change 31 ≤ bytes t (d-1)
  unfold bytes Layer.widthByRem at *
  split_ifs at * <;> omega

end Packed674.Binding

end ScopePackedRagged

section ScopePackedRaggedTop



-- Specialized from #674 BipartiteMerkle for the packed heap addresses.
namespace Packed674.Binding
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

end Packed674.Binding

end ScopePackedRaggedTop

section ScopePackedRaggedPool



-- Specialized from #674 BipartiteMerkle for the packed heap addresses.
namespace Packed674.Binding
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

theorem ragMchgNodeHits_mono (tree d : ℕ) {L suffix : Log} :
    ragMchgNodeHits tree d L ≤ ragMchgNodeHits tree d (L ++ suffix) :=
  Finset.card_le_card (ragMchgHitNodes_subset_append tree d)

/-- Count of queries in `L` at depth `d` or parent depth `d - 1` of `tree`. -/
def ragMchgPairCount (tree d : ℕ) (L : Log) : ℕ :=
  (L.filter fun e => match classify e.1 with
    | some (_, t, d', _, _) => decide (t = tree ∧ d' = d)
    | none => false).length +
  (L.filter fun e => match classify e.1 with
    | some (true, t, d', _, _) => decide (t = tree ∧ d' = d - 1)
    | _ => false).length

theorem ragMchgPairCount_nil (tree d : ℕ) : ragMchgPairCount tree d [] = 0 := rfl

theorem ragMchgPairCount_le_length {tree d : ℕ} (hd1 : 1 ≤ d) (L : Log) :
    ragMchgPairCount tree d L ≤ L.length := by
  unfold ragMchgPairCount
  have h := ragCountP_disjoint_add
    (fun e : ByteArray × Digest => match classify e.1 with
      | some (_, t, d', _, _) => decide (t = tree ∧ d' = d) | none => false)
    (fun e : ByteArray × Digest => match classify e.1 with
      | some (true, t, d', _, _) => decide (t = tree ∧ d' = d - 1) | _ => false)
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

theorem ragMchgPairCount_snoc {tree d : ℕ} (hd1 : 1 ≤ d) (L : Log) (q : ByteArray) (a : Digest) :
    ragMchgPairCount tree d (L ++ [(q, a)]) = ragMchgPairCount tree d L +
      match classify q with
      | some (isInt, t, d', _, _) =>
        if t = tree ∧ d' = d then 1
        else if isInt = true ∧ t = tree ∧ d' = d - 1 then 1
        else 0
      | none => 0 := by
  unfold ragMchgPairCount
  rw [List.filter_append, List.filter_append, List.length_append, List.length_append]
  cases hm : classify q with
  | none => simp [hm]
  | some v =>
    rcases v with ⟨isInt, t, d', j', bw⟩
    by_cases h1 : t = tree ∧ d' = d
    · have hne : d' ≠ d - 1 := by omega
      obtain ⟨rfl, rfl⟩ := h1
      cases isInt <;> simp [hm, hne] <;> omega
    · cases isInt
      · simp [hm, h1]
      · by_cases h2 : t = tree ∧ d' = d - 1
        · obtain ⟨rfl, rfl⟩ := h2
          have hne : d - 1 ≠ d := by omega
          simp [hm, hne]; omega
        · simp [hm, h1, h2]

/-- Un-deduplicated query pool count at `(tree, d, j)`: self queries at `(tree, d, j)` plus
parent internal queries at `(tree, d - 1, j / 2)`. -/
def ragMchgNodePool (tree d j : ℕ) (L : Log) : ℕ :=
  (L.filter fun e => match classify e.1 with
    | some (_, t, d', j', _) => decide (t = tree ∧ d' = d ∧ j' = j)
    | none => false).length +
  (L.filter fun e => match classify e.1 with
    | some (true, t, d', j', _) => decide (t = tree ∧ d' = d - 1 ∧ j' = j / 2)
    | _ => false).length

theorem ragMchgNodePool_nil (tree d j : ℕ) : ragMchgNodePool tree d j [] = 0 := rfl

open Classical in
theorem ragCard_exposedMchg_le_nodePool {L : Log} {tree d j : ℕ} :
    (ragExposedMchg L tree d j).card ≤ ragMchgNodePool tree d j L := by
  unfold ragExposedMchg ragMchgNodePool
  refine (Finset.card_union_le _ _).trans ?_
  refine Nat.add_le_add ?_ ?_
  · refine (List.toFinset_card_le _).trans ?_; rw [List.length_map] <;> exact le_rfl
  · refine (List.toFinset_card_le _).trans ?_; rw [List.length_map] <;> exact le_rfl

theorem ragMchgNodePool_snoc {tree d j : ℕ} (hd1 : 1 ≤ d) (L : Log) (q : ByteArray) (a : Digest) :
    ragMchgNodePool tree d j (L ++ [(q, a)]) = ragMchgNodePool tree d j L +
      match classify q with
      | some (isInt, t, d', j', _) =>
        if t = tree ∧ d' = d ∧ j' = j then 1
        else if isInt = true ∧ t = tree ∧ d' = d - 1 ∧ j' = j / 2 then 1
        else 0
      | none => 0 := by
  unfold ragMchgNodePool
  rw [List.filter_append, List.filter_append, List.length_append, List.length_append]
  cases hm : classify q with
  | none => simp [hm]
  | some v =>
    rcases v with ⟨isInt, t, d', j', bw⟩
    by_cases h1 : t = tree ∧ d' = d ∧ j' = j
    · have hne : d' ≠ d - 1 := by omega
      obtain ⟨rfl, rfl, rfl⟩ := h1
      cases isInt <;> simp [hm, hne] <;> omega
    · cases isInt
      · simp [hm, h1]
      · by_cases h2 : t = tree ∧ d' = d - 1 ∧ j' = j / 2
        · obtain ⟨rfl, rfl, rfl⟩ := h2
          have hne : d - 1 ≠ d := by omega
          simp [hm, hne]; omega
        · simp [hm, h1, h2]

theorem ragMchgPairCount_le_sum_nodePool {tree d : ℕ} (hd1 : 1 ≤ d) (L : Log) :
    ragMchgPairCount tree d L ≤ ∑ j ∈ Finset.range (2 ^ d), ragMchgNodePool tree d j L := by
  induction L using List.reverseRecOn with
  | nil => simp [ragMchgPairCount_nil, ragMchgNodePool_nil]
  | append_singleton L e ih =>
    rcases e with ⟨q, a⟩
    rw [ragMchgPairCount_snoc hd1]
    have hge_each : ∀ j ∈ Finset.range (2 ^ d), ragMchgNodePool tree d j L ≤ ragMchgNodePool tree d j (L ++ [(q, a)]) :=
      fun j _ => by rw [ragMchgNodePool_snoc hd1]; omega
    cases hm : classify q with
    | none =>
      simp only [hm, add_zero]
      exact ih.trans (Finset.sum_le_sum hge_each)
    | some v =>
      rcases v with ⟨isInt, t, d', j', bw⟩
      have hb := classify_bounds hm
      by_cases h1 : t = tree ∧ d' = d
      · obtain ⟨rfl, rfl⟩ := h1
        have hj' : j' ∈ Finset.range (2 ^ d') := Finset.mem_range.mpr hb.2.2.1
        have hstep : ragMchgNodePool t d' j' (L ++ [(q, a)]) = ragMchgNodePool t d' j' L + 1 := by
          rw [ragMchgNodePool_snoc hd1, hm]; simp
        have hsum_add : (∑ j ∈ Finset.range (2 ^ d'), ragMchgNodePool t d' j L) + 1 ≤
            ∑ j ∈ Finset.range (2 ^ d'), ragMchgNodePool t d' j (L ++ [(q, a)]) := by
          rw [← Finset.add_sum_erase _ _ hj', ← Finset.add_sum_erase _ (fun j => ragMchgNodePool t d' j (L ++ [(q, a)])) hj',
            hstep]
          have herase := Finset.sum_le_sum (s := (Finset.range (2 ^ d')).erase j')
            (fun j hj => hge_each j (Finset.mem_of_mem_erase hj))
          omega
        simp only [hm, and_self, ↓reduceIte]
        omega
      · by_cases h2 : isInt = true ∧ t = tree ∧ d' = d - 1
        · obtain ⟨rfl, rfl, rfl⟩ := h2
          have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by
            rw [← pow_succ', show d - 1 + 1 = d by omega]
          have hj0 : 2 * j' ∈ Finset.range (2 ^ d) := Finset.mem_range.mpr (by have := hb.2.2.1; omega)
          have hdiv : (2 * j') / 2 = j' := by omega
          have hstep : ragMchgNodePool t d (2 * j') (L ++ [(q, a)]) = ragMchgNodePool t d (2 * j') L + 1 := by
            rw [ragMchgNodePool_snoc hd1, hm]; dsimp only
            have hne1 : ¬ (t = t ∧ d - 1 = d ∧ j' = 2 * j') := by omega
            rw [if_neg hne1, if_pos ⟨rfl, rfl, rfl, hdiv.symm⟩]
          have hsum_add : (∑ j ∈ Finset.range (2 ^ d), ragMchgNodePool t d j L) + 1 ≤
              ∑ j ∈ Finset.range (2 ^ d), ragMchgNodePool t d j (L ++ [(q, a)]) := by
            rw [← Finset.add_sum_erase _ _ hj0, ← Finset.add_sum_erase _ (fun j => ragMchgNodePool t d j (L ++ [(q, a)])) hj0,
              hstep]
            have herase := Finset.sum_le_sum (s := (Finset.range (2 ^ d)).erase (2 * j'))
              (fun j hj => hge_each j (Finset.mem_of_mem_erase hj))
            omega
          have hne_pair : ¬ (t = t ∧ d - 1 = d) := by omega
          dsimp only; rw [ite_eq_right hne_pair, ite_eq_left ⟨rfl, rfl, rfl⟩]
          omega
        · simp only [hm, h1, h2, ↓reduceIte, add_zero]
          exact ih.trans (Finset.sum_le_sum hge_each)
/-- Truncated MCHG depth list `(tree, d)` across all 3 trees with `bytes tree d < mchgTopBytes`. -/
def ragMchgTruncDepths : List (ℕ × ℕ) :=
  (List.range 3).flatMap fun tree =>
    ((List.range (height tree)).map fun k => (tree, k + 1)).filter fun p =>
      decide (bytes p.1 p.2 < mchgTopBytes)

theorem ragMchgTruncDepths_length_le : ragMchgTruncDepths.length ≤ 64 := by decide +kernel

theorem ragMchgTruncDepths_nodup : ragMchgTruncDepths.Nodup := by decide +kernel



theorem ragMem_mchgTruncDepths {tree d : ℕ} (ht : tree < 3) (hd1 : 1 ≤ d) (hd2 : d ≤ height tree)
    (hlt : bytes tree d < mchgTopBytes) : (tree, d) ∈ ragMchgTruncDepths := by
  unfold ragMchgTruncDepths
  rw [List.mem_flatMap]
  refine ⟨tree, List.mem_range.mpr ht, ?_⟩
  rw [List.mem_filter]
  refine ⟨List.mem_map.mpr ⟨d - 1, List.mem_range.mpr (by omega), by ext <;> dsimp <;> omega⟩,
    decide_eq_true hlt⟩

/-- MCHG multi-collision bad event across the truncated depths: `≥ C(tree, d)` distinct hit nodes. -/
def ragBadMchg (L : Log) : Prop :=
  ∃ p ∈ ragMchgTruncDepths, cap p.1 p.2 ≤ ragMchgNodeHits p.1 p.2 L

theorem ragNot_badMchg_nil : ¬ ragBadMchg [] := by
  rintro ⟨p, hp, hge⟩
  rw [ragMchgNodeHits_nil] at hge
  have h : ragMchgTruncDepths.all (fun q => decide (0 < cap q.1 q.2)) = true := by decide +kernel
  have hpos : 0 < cap p.1 p.2 := of_decide_eq_true (List.all_eq_true.mp h p hp)
  omega

theorem ragBadMchg_mono {L suffix : Log} (h : ragBadMchg L) : ragBadMchg (L ++ suffix) := by
  obtain ⟨p, hp, hge⟩ := h
  exact ⟨p, hp, hge.trans (ragMchgNodeHits_mono p.1 p.2)⟩

/-! ### Supporting-tangent potential `H_C` for `PHI-DISJ-E1` (`ragSumHMchg`) -/

end Packed674.Binding

end ScopePackedRaggedPool

section ScopePackedMeanBank

namespace Packed674.Binding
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

def baseAllow (t : ℕ) : ℕ := if t = 0 then 136020 else if t = 1 then 10420 else 955
def drawsOf (t : ℕ) : ℕ := if t = 0 then 16 else if t = 1 then 12 else 9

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

open Classical in
/-- Weighted leaf count of truncated (`bytes < 31`) node collisions in tree `t`. -/
noncomputable def truncHitWeight (t : ℕ) (L : Log) : ℕ :=
  ∑ k ∈ (Finset.range (height t)).filter (fun k => bytes t (k + 1) < 31),
    ragMchgNodeHits t (k + 1) L * 2 ^ (height t - (k + 1))

open Classical in
/-- Per-tree draw excess at log `L`. -/
noncomputable def treeExcess (t : ℕ) (L : Log) : ℝ≥0 :=
  εDraw * (bankMult t (truncHitWeight t L) - 1)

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

theorem logExcess_nil : logExcess [] = 0 := by
  simp [logExcess, treeExcess, truncHitWeight_nil, bankMult_zero]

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

theorem bankMchg_single (q : ByteArray) (a : Digest) : bankMchg [(q, a)] = 0 := by
  simp [bankMchg, logExcess, treeExcess, truncHitWeight_single, bankMult_zero]

theorem truncHitWeight_snoc_unchanged {t : ℕ} {L : Log} {q : ByteArray} (a : Digest)
    (hno : ∀ isInt d j bw, classify q = some (isInt, t, d, j, bw) → ¬ (1 ≤ d ∧ d ≤ height t ∧ bytes t d < 31)) :
    truncHitWeight t (L ++ [(q, a)]) = truncHitWeight t L := by
  unfold truncHitWeight
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨hk_lt, hk_bw⟩ := Finset.mem_filter.mp hk
  have hk_r := Finset.mem_range.mp hk_lt
  have h0 : ∀ j, ¬ ragIsMchgHitAtNode L t (k + 1) j q a := by
    rintro j ⟨isInt, hmq, _⟩
    exact hno isInt (k + 1) j (bytes t (k + 1)) hmq ⟨by omega, by omega, hk_bw⟩
  unfold ragMchgNodeHits
  rw [ragMchgHitNodes_snoc_nohit h0]

theorem logExcess_snoc_of_none {L : Log} {q : ByteArray} (hm : classify q = none) (a : Digest) :
    logExcess (L ++ [(q, a)]) = logExcess L := by
  unfold logExcess treeExcess
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [truncHitWeight_snoc_unchanged a (fun _ _ _ _ h => by rw [hm] at h; cases h)]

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

private theorem four_mul_le_sq (x y : ℕ) : 4 * (x * y) ≤ (x + y) ^ 2 := by
  zify
  nlinarith [sq_nonneg ((x : ℤ) - (y : ℤ))]

private theorem bank_beta_table_ok : ∀ p ∈ ragMchgTruncDepths,
    1895 * 2 ^ 238 * ((baseAllow p.1 + 2 ^ (height p.1 - p.2)) ^ drawsOf p.1 - (baseAllow p.1) ^ drawsOf p.1) ≤
      1583 * 2 ^ (mchgBitWidth (bytes p.1 p.2)) * (baseAllow p.1) ^ drawsOf p.1 := by
  have h : ragMchgTruncDepths.all (fun p =>
      decide (1895 * 2 ^ 238 * ((baseAllow p.1 + 2 ^ (height p.1 - p.2)) ^ drawsOf p.1 -
          (baseAllow p.1) ^ drawsOf p.1) ≤
        1583 * 2 ^ (mchgBitWidth (bytes p.1 p.2)) * (baseAllow p.1) ^ drawsOf p.1)) = true := by
    decide +kernel
  intro p hp
  exact of_decide_eq_true (List.all_eq_true.mp h p hp)

def bankUnits (L : Log) (q : ByteArray) : ℕ :=
  if L = [] then 0
  else match classify q with
    | some (_, _, _, _, w) => if w < 31 then 1583 else 0
    | none => 0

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
      have hbw_le32 : bytes tree d ≤ 32 := by
        unfold bytes Layer.widthByRem; split_ifs <;> omega
      have hbit_bounds : 229 ≤ mchgBitWidth (bytes tree d) ∧ mchgBitWidth (bytes tree d) ≤ 247 := by
        have hlt23 : bytes tree d < 23 := by
          unfold bytes Layer.widthByRem at hbw_eq ⊢; split_ifs at hbw_eq ⊢ <;> omega
        have hge2 : 4 ≤ bytes tree d := by
          unfold bytes Layer.widthByRem; split_ifs <;> omega
        unfold mchgBitWidth; rw [ite_eq_left hlt23]; omega
      set term : ℕ → Log → ℝ≥0 := fun t X =>
        εDraw * ((logCap - X.length : ℕ) : ℝ≥0) * (bankMult t (truncHitWeight t X) - 1)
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
          rw [truncHitWeight_snoc_unchanged a (fun _ _ _ _ h _ => by
            rw [hm, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
            exact hne h.2.1.symm)]
          rw [List.length_append, List.length_singleton]
          gcongr
          omega
        calc ∑ a : Digest, term t (L ++ [(q, a)])
            ≤ ∑ _a : Digest, term t L := Finset.sum_le_sum fun a _ => heach a
          _ = term t L * 2 ^ 256 := by
              rw [Finset.sum_const, Finset.card_univ, fintype_card_digest, nsmul_eq_mul, mul_comm,
                Nat.cast_pow, Nat.cast_ofNat]
      -- Main tree `tree`: apply `Lvm.Bank.bank_step_sum_le`
      set H0 := truncHitWeight tree L
      set w := 2 ^ (height tree - d)
      set W := bankMult tree H0
      set φ := bankMult tree w - 1
      set β : ℝ≥0 := (1583 : ℝ≥0) / 1895
      set c := L.length * 2 ^ (256 - mchgBitWidth (bytes tree d))
      set hit : Digest → Prop := fun a => ragIsMchgHitAtNode L tree d j q a
      have hc_card : (Finset.univ.filter hit).card ≤ c := by
        have hsub : Finset.univ.filter hit ⊆
            satisfying fun a => trimMchg (bytes tree d) a ∈ ragExposedMchg L tree d j := by
          intro a ha
          rw [mem_satisfying]
          exact (Finset.mem_filter.mp ha).2.choose_spec.2
        calc (Finset.univ.filter hit).card
            ≤ (satisfying fun a => trimMchg (bytes tree d) a ∈ ragExposedMchg L tree d j).card :=
              Finset.card_le_card hsub
          _ ≤ (ragExposedMchg L tree d j).card * 2 ^ (mchgDropBits (bytes tree d)) :=
              card_filter_mem_le _ _ _ (card_trimMchg_any_fiber hbw_le32)
          _ ≤ ragMchgNodePool tree d j L * 2 ^ (256 - mchgBitWidth (bytes tree d)) := by
              unfold mchgDropBits
              exact Nat.mul_le_mul_right _ ragCard_exposedMchg_le_nodePool
          _ ≤ c := Nat.mul_le_mul_right _ (ragMchgNodePool_le_length hd1 L)
      have hlog120 : logCap = 2 ^ 120 := by unfold logCap; decide
      have hcM : c ≤ 2 ^ 256 := by
        have hl2 : L.length ≤ 2 ^ (mchgBitWidth (bytes tree d)) := by
          have h1 : L.length ≤ 2 ^ 120 := by omega
          exact h1.trans (Nat.pow_le_pow_right (by decide) (by omega))
        calc c = L.length * 2 ^ (256 - mchgBitWidth (bytes tree d)) := rfl
          _ ≤ 2 ^ (mchgBitWidth (bytes tree d)) * 2 ^ (256 - mchgBitWidth (bytes tree d)) := Nat.mul_le_mul_right _ hl2
          _ = 2 ^ 256 := by rw [← pow_add]; congr 1; omega
      have hB0 : ∀ a : Digest, ¬ hit a →
          term tree (L ++ [(q, a)]) ≤ εDraw * ((logCap - L.length - 1 : ℕ) : ℝ≥0) * (W - 1) := by
        intro a hna
        have hsame : truncHitWeight tree (L ++ [(q, a)]) = H0 := by
          unfold H0 truncHitWeight
          refine Finset.sum_congr rfl fun k hk => ?_
          have hno : ∀ j', ¬ ragIsMchgHitAtNode L tree (k + 1) j' q a := by
            rintro j' ⟨isInt', hmq', hmem'⟩
            have hmq_eq := hmq'.symm.trans hm
            simp only [Option.some.injEq, Prod.mk.injEq] at hmq_eq
            obtain ⟨_, _, hdk, rfl, _⟩ := hmq_eq
            subst hdk
            exact hna ⟨isInt', hmq', hmem'⟩
          unfold ragMchgNodeHits
          rw [ragMchgHitNodes_snoc_nohit hno]
        dsimp only [term, W]
        rw [List.length_append, List.length_singleton, hsame,
          show logCap - (L.length + 1) = logCap - L.length - 1 by omega]
      have hB1 : ∀ a : Digest, hit a →
          term tree (L ++ [(q, a)]) ≤ εDraw * ((logCap - L.length - 1 : ℕ) : ℝ≥0) * (W * (1 + φ) - 1) := by
        intro a ha
        have hle_H : truncHitWeight tree (L ++ [(q, a)]) ≤ H0 + w := by
          unfold H0 truncHitWeight
          set S := (Finset.range (height tree)).filter (fun k => bytes tree (k + 1) < 31)
          have hmemS : d - 1 ∈ S := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
            simpa [show d - 1 + 1 = d by omega, ← hbw_eq] using hbw
          rw [← Finset.add_sum_erase _ _ hmemS,
            ← Finset.add_sum_erase S (fun k => ragMchgNodeHits tree (k + 1) L * 2 ^ (height tree - (k + 1))) hmemS]
          have hrest : ∀ k ∈ S.erase (d - 1),
              ragMchgNodeHits tree (k + 1) (L ++ [(q, a)]) = ragMchgNodeHits tree (k + 1) L := by
            intro k hk
            have hne_k : k ≠ d - 1 := Finset.ne_of_mem_erase hk
            have hno : ∀ j', ¬ ragIsMchgHitAtNode L tree (k + 1) j' q a := by
              rintro j' ⟨isInt', hmq', _⟩
              have hmq_eq := hmq'.symm.trans hm
              simp only [Option.some.injEq, Prod.mk.injEq] at hmq_eq
              have : d = k + 1 := hmq_eq.2.2.1.symm
              omega
            unfold ragMchgNodeHits
            rw [ragMchgHitNodes_snoc_nohit hno]
          rw [Finset.sum_congr rfl fun k hk => by rw [hrest k hk]]
          have hd_eq : d - 1 + 1 = d := by omega
          have hhit_d : ragMchgNodeHits tree d (L ++ [(q, a)]) ≤ ragMchgNodeHits tree d L + 1 := by
            unfold ragMchgNodeHits
            rw [ragMchgHitNodes_snoc_hit hb.2.2.1 ha]
            exact Finset.card_insert_le _ _
          rw [hd_eq]
          have hmul : ragMchgNodeHits tree d (L ++ [(q, a)]) * w ≤ ragMchgNodeHits tree d L * w + w := by
            simpa [Nat.add_mul] using Nat.mul_le_mul_right w hhit_d
          dsimp only [w] at hmul ⊢
          omega
        dsimp only [term]
        rw [List.length_append, List.length_singleton,
          show logCap - (L.length + 1) = logCap - L.length - 1 by omega]
        refine mul_le_mul_of_nonneg_left (tsub_le_tsub_right ?_ 1) (by positivity)
        exact (bankMult_mono tree hle_H).trans (bankMult_add_le tree H0 w)
      have hβ : (c : ℝ≥0) / ((2 ^ 256 : ℕ) : ℝ≥0) * ((logCap - L.length - 1 : ℕ) : ℝ≥0) * φ ≤ β := by
        have hamgm : L.length * (logCap - L.length - 1) ≤ 2 ^ 238 := by
          have hsum : L.length + (logCap - L.length - 1) < 2 ^ 120 := by omega
          have h4 : 4 * (L.length * (logCap - L.length - 1)) ≤ (L.length + (logCap - L.length - 1)) ^ 2 :=
            four_mul_le_sq _ _
          have hsq : (L.length + (logCap - L.length - 1)) ^ 2 ≤ (2 ^ 120) ^ 2 :=
            Nat.pow_le_pow_left hsum.le 2
          have h240 : (2 ^ 120 : ℕ) ^ 2 = 4 * 2 ^ 238 := by norm_num
          omega
        have htab := bank_beta_table_ok (tree, d) hp
        dsimp only at htab
        set A := baseAllow tree
        set K := drawsOf tree
        have hAK_le : A ^ K ≤ (A + w) ^ K := Nat.pow_le_pow_left (Nat.le_add_right A w) K
        have hAK_pos : (0 : ℝ≥0) < (A : ℝ≥0) ^ K := by
          exact_mod_cast Nat.pow_pos (baseAllow_pos tree)
        have hφ_eq' : φ = (((A + w) ^ K - A ^ K : ℕ) : ℝ≥0) / ((A : ℝ≥0) ^ K) := by
          have hsub_cast : (((A + w) ^ K - A ^ K : ℕ) : ℝ≥0) =
              (((A + w : ℕ) : ℝ≥0) ^ K) - ((A : ℝ≥0) ^ K) := by
            rw [← NNReal.coe_inj]
            push_cast [Nat.cast_sub hAK_le]
            rfl
          rw [hsub_cast, tsub_div, div_self hAK_pos.ne', ← div_pow]
          rfl
        have hc_div : (c : ℝ≥0) / ((2 ^ 256 : ℕ) : ℝ≥0) * ((logCap - L.length - 1 : ℕ) : ℝ≥0) ≤
            ((2 ^ 238 : ℕ) : ℝ≥0) / ((2 ^ (mchgBitWidth (bytes tree d)) : ℕ) : ℝ≥0) := by
          have h256 : (2 ^ 256 : ℕ) = 2 ^ (mchgBitWidth (bytes tree d)) * 2 ^ (256 - mchgBitWidth (bytes tree d)) := by
            rw [← pow_add]; congr 1; omega
          dsimp only [c]
          rw [h256, Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ (by positivity), div_mul_eq_mul_div]
          gcongr
          exact_mod_cast hamgm
        calc (c : ℝ≥0) / ((2 ^ 256 : ℕ) : ℝ≥0) * ((logCap - L.length - 1 : ℕ) : ℝ≥0) * φ
            ≤ ((2 ^ 238 : ℕ) : ℝ≥0) / ((2 ^ (mchgBitWidth (bytes tree d)) : ℕ) : ℝ≥0) * φ := by gcongr
          _ = (((2 ^ 238 * ((A + w) ^ K - A ^ K) : ℕ) : ℝ≥0)) /
                (((2 ^ (mchgBitWidth (bytes tree d)) * A ^ K : ℕ) : ℝ≥0)) := by
              rw [hφ_eq', div_mul_div_comm]
              push_cast; rfl
          _ ≤ β := by
              dsimp only [β]
              have hden_pos : (0 : ℝ≥0) < ((2 ^ (mchgBitWidth (bytes tree d)) * A ^ K : ℕ) : ℝ≥0) := by
                exact_mod_cast Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) (Nat.pow_pos (baseAllow_pos tree))
              rw [div_le_div_iff₀ hden_pos (by norm_num)]
              have hnat : (2 ^ 238 * ((A + w) ^ K - A ^ K)) * 1895 ≤
                  1583 * (2 ^ (mchgBitWidth (bytes tree d)) * A ^ K) := by
                calc (2 ^ 238 * ((A + w) ^ K - A ^ K)) * 1895
                    = 1895 * 2 ^ 238 * ((A + w) ^ K - A ^ K) := by ring
                  _ ≤ 1583 * 2 ^ (mchgBitWidth (bytes tree d)) * A ^ K := htab
                  _ = 1583 * (2 ^ (mchgBitWidth (bytes tree d)) * A ^ K) := by ring
              have h1 : (1895 : ℝ≥0) = ((1895 : ℕ) : ℝ≥0) := by norm_num
              have h2 : (1583 : ℝ≥0) = ((1583 : ℕ) : ℝ≥0) := by norm_num
              rw [h1, h2, ← Nat.cast_mul, ← Nat.cast_mul]
              exact Nat.cast_le.mpr hnat
      have hβ1 : β ≤ 1 := by
        dsimp only [β]
        rw [← NNReal.coe_le_coe]; push_cast; norm_num
      have hmain := Lvm.Bank.bank_step_sum_le (A := Digest) (M := 2 ^ 256)
        fintype_card_digest (by positivity) hl (one_le_bankMult tree H0)
        (fun a => term tree (L ++ [(q, a)])) hit c hc_card hcM hB0 hB1 hβ hβ1
      have hεβ : εDraw * β = (bankUnits L q : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139 := by
        unfold bankUnits εDraw
        rw [ite_eq_right hnil, hm]
        dsimp only [β]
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
    · -- `bw ≥ 31`: zero bank drift!
      have hle : ∀ a : Digest, bankMchg (L ++ [(q, a)]) ≤ bankMchg L := fun a => by
        unfold bankMchg logExcess treeExcess
        have hsame : ∀ t ∈ Finset.range 3, truncHitWeight t (L ++ [(q, a)]) = truncHitWeight t L := by
          intro t _
          refine truncHitWeight_snoc_unchanged a (fun _ d' _ _ h hcond => ?_)
          rw [hm, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
          obtain ⟨_, rfl, rfl, _, _⟩ := h
          exact hbw (hb.2.2.2.1.trans_lt hcond.2.2)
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

end Packed674.Binding

end ScopePackedMeanBank
end BroadPackedBundle0303Part1

section BroadPackedBundle0304
section ScopePackedJointCharge


namespace Packed674.Machine
open RecursionFast Lvm.FS Lvm.Bip Lvm6.Params17BS Binding Finset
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
  | some (_,_,_,_,w) => if w < 31 then 312 else 0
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
    simp only [show mchgTopBytes = 31 by decide,decide_eq_true_eq]
    split_ifs <;> omega

theorem jointUnits_none (L : Log) {q : ByteArray} (h : classify q = none) :
    jointUnits L q = 0 := by
  by_cases hL : L = [] <;> simp [jointUnits, topUnits, ragIsTopMchg, bankUnits, retroUnits, h, hL]

end
end Packed674.Machine

end ScopePackedJointCharge

section ScopePackedJointChargeStep


namespace Packed674.Machine
open RecursionFast Lvm.FS Lvm.Bip Lvm6.Params17BS Binding Finset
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
end Packed674.Machine

end ScopePackedJointChargeStep
end BroadPackedBundle0304
