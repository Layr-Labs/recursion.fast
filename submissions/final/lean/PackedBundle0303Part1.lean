import PackedIndexKeys
import Batteries.Tactic.OpenPrivate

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
def height (t : Nat) := if t = 0 then 23 else 22
def bytes (t d : Nat) :=
  if d = 0 then 32 else if height t - d < (if t = 0 then 7 else if t = 1 then 4 else 1) then 29
  else if height t - d < (if t = 0 then 7 else if t = 1 then 4 else 3) then 30 else 31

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
    23 ≤ bytes tree d ∧ bytes tree d ≤ 32 := by
  unfold bytes
  split_ifs <;> decide

theorem parent_top : ∀ tree d, tree < 3 → 1 ≤ d → d ≤ height tree →
    bytes tree d = mchgTopBytes → mchgTopBytes ≤ bytes tree (d - 1) := by
  intro t d ht hd hi eq
  change bytes t d = 31 at eq
  change 31 ≤ bytes t (d-1)
  unfold bytes at *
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

end Packed674.Binding

end ScopePackedRaggedPool


/- Joint accounting for all truncated levels.

At a node we count previous answer labels and previously exposed child labels.
The first hit sets a fixed reward that is exponential in the subtree size.
Unmarked nodes grow linearly in their exposure count. An oracle query can
increase one node factor and cause up to two deterministic increments on the
level below. The product controls the weighted number of marked addresses.
The time discount gives an additive error charge per log step, even if the
query strategy changes the tree or the depth adaptively.
-/

section ScopePackedPoolScalar
namespace Packed674.Binding.Pool
open RecursionFast Lvm.Bip Lvm6.Params17BS Lvm6.Whir Finset
open Multiproof.TruncatedMerkle (satisfying mem_satisfying card_filter_mem_le)
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
set_option exponentiation.threshold 10000
attribute [local irreducible] Finset.univ

/-- A slope and a one-step growth allowance. The last condition is the
discriminant bound after completing the square in the exposure count. -/
structure Local (t u l A : ℝ≥0) : Prop where
  slope : 0 < t
  fit : t ≤ u
  small : l ≤ 1
  disc : (l : ℝ) * ((A : ℝ)-1-(u : ℝ)*t)^2 ≤ 4*(t : ℝ)*((u : ℝ)-t)

theorem Local.quad {t u l A : ℝ≥0} (c : Local t u l A) (x : ℝ≥0) :
    t + l*x*A ≤ u*(1+t*x)+l*x*(1+t*x) := by
  apply NNReal.coe_le_coe.mp
  push_cast
  have ht : 0 < (t : ℝ) := c.slope
  have hh := mul_nonneg (NNReal.coe_nonneg l)
    (sq_nonneg (2*(t : ℝ)*x-((A : ℝ)-1-(u : ℝ)*t)))
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 4 * t by positivity)
  have ll : (l : ℝ) ≤ 1 := by exact_mod_cast c.small
  have prod : 0 ≤ 4*(t : ℝ)^2*u*x*(1-(l : ℝ)) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr ll)
  linarith only [hh, c.disc, prod]

/-- All entries in the same address use the current number of exposures.
Here p counts the successful answers and z counts the others. -/
theorem Local.exposure {t u l A : ℝ≥0} (c : Local t u l A) (x h p z N : ℝ≥0)
    (sum : p+z=N) (prob : p≤l*x*h*N) :
    p*A + z*(1+t*(x+h)) ≤ (1+u*h)*(1+t*x)*N := by
  subst N
  have small : z*(t*h) ≤ (p+z)*(t*h) :=
    mul_le_mul_left (le_add_self) _
  have goal : p*A + (p+z)*(t*h) ≤ p*(1+t*x)+(p+z)*(u*(1+t*x)*h) := by
    rcases le_total A (1+t*x) with lo | hi
    · exact add_le_add (mul_le_mul_right lo p)
        (mul_le_mul_right (mul_le_mul_left (c.fit.trans
          (le_mul_of_one_le_right zero_le (le_self_add))) h) (p+z))
    · have e := mul_le_mul_of_nonneg_left (c.quad x) (show 0 ≤ h*(p+z) from zero_le)
      have k : p*A + l*x*h*(p+z)*(1+t*x) ≤ l*x*h*(p+z)*A + p*(1+t*x) := by
        apply NNReal.coe_le_coe.mp
        have HH : (1 : ℝ) + (t : ℝ)*x ≤ A := by exact_mod_cast hi
        have PP : (p : ℝ) ≤ (l : ℝ)*x*h*((p : ℝ)+z) := by exact_mod_cast prob
        push_cast
        linarith only [mul_nonneg (sub_nonneg.mpr PP) (sub_nonneg.mpr HH)]
      apply NNReal.coe_le_coe.mp
      have er := NNReal.coe_le_coe.mpr e
      have kr := NNReal.coe_le_coe.mpr k
      push_cast at er kr ⊢
      linarith only [er,kr]
  calc
    _ = (p*A + z*(t*h)) + z*(1+t*x) := by ring
    _ ≤ (p*(1+t*x)+(p+z)*(u*(1+t*x)*h)) + z*(1+t*x) :=
      add_le_add_left ((add_le_add_right small _).trans goal) _
    _ = _ := by ring

theorem sum_digest (x : ℝ≥0) : (∑ _a : Digest, x) = x*2^256 := by
  rw [sum_const,card_univ,fintype_card_digest,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_comm]

theorem Local.sum {t u l A : ℝ≥0} (c : Local t u l A)
    (x h : ℝ≥0) (hit : Digest → Prop)
    (prob : ((satisfying hit).card : ℝ≥0) ≤ l*x*h*2^256) :
    (∑ a : Digest, if hit a then A else 1+t*(x+h)) ≤ (1+u*h)*(1+t*x)*2^256 := by
  rw [Finset.sum_ite,Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul]
  unfold satisfying at prob
  refine c.exposure _ _ _ _ _ ?_ prob
  rw [← Nat.cast_add,Finset.card_filter_add_card_filter_not,card_univ,
    fintype_card_digest,Nat.cast_pow,Nat.cast_ofNat]

/-- Deterministic contribution for all the factors at a level when a parent
query can increase the exposure count of at most two children. -/
theorem children {s : Finset ℕ} (f g : ℕ → ℝ≥0) (w : ℝ≥0) (hw : 1 ≤ w)
    (j : ℕ) (le : ∀ i ∈ s, g i ≤ w * f i)
    (eq : ∀ i ∈ s, i/2 ≠ j → g i = f i) :
    (∏ i ∈ s, g i) ≤ w^2 * ∏ i ∈ s, f i := by
  let small := s.filter fun i => i/2 = j
  have sub : small ⊆ {2*j,2*j+1} := by
    intro i hi
    have h : i/2 = j := (mem_filter.mp hi).2
    simp only [mem_insert,mem_singleton]
    omega
  have ca : small.card ≤ 2 := (card_le_card sub).trans (by
    rw [Finset.card_pair (by omega : 2*j ≠ 2*j+1)])
  calc
    _ ≤ ∏ i ∈ s, (if i/2 = j then w else 1) * f i := by
        apply prod_le_prod
        intro i hi
        split
        · exact le i hi
        next h => rw [one_mul,eq i hi h]
    _ ≤ _ := by
      rw [prod_mul_distrib,← prod_filter,prod_const]
      exact mul_le_mul_left (pow_le_pow_right₀ hw ca) _
end
end Packed674.Binding.Pool
end ScopePackedPoolScalar

section ScopePackedPoolParams
namespace Packed674.Binding.Pool
open RecursionFast Lvm.Bip Lvm6.Params17BS Lvm6.Whir Finset
open Multiproof.TruncatedMerkle (satisfying mem_satisfying card_filter_mem_le)
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
set_option exponentiation.threshold 10000
attribute [local irreducible] Finset.univ

def lo (t : ℕ) := if t = 0 then 17 else if t = 1 then 19 else 20
def depths (t : ℕ) := Finset.Icc (lo t) (height t)
def charge (t : ℕ) := if t = 0 then 2047 else if t = 1 then 255 else 44
def mass (t d : ℕ) := 2^(height t-d)
def unit (t : ℕ) : ℝ≥0 :=
  if t = 0 then 102757/100000 else if t = 1 then 124304/100000 else 188/100
def reward (t d : ℕ) : ℝ≥0 := unit t ^ mass t d
def slN (t d : ℕ) : ℕ :=
  if d < lo t ∨ height t < d then 0 else
  if t = 2 then
    if d = 20 then 36000 else if d = 21 then 2600 else 23900
  else match d-lo t with
    | 0 => 120200
    | 1 => 13100
    | 2 => 2490
    | 3 => 552
    | 4 => 131
    | 5 => 32
    | _ => 8
def rateN (t : ℕ) : ℕ := if t = 2 then 76000 else 241000
def sl (t d : ℕ) : ℝ≥0 := (slN t d : ℝ≥0)/100000
def own (t d : ℕ) : ℝ≥0 := ((rateN t - 2*slN t (d+1) : ℕ) : ℝ≥0)/100000
def h : ℝ≥0 := 1/2^116
def rate (t : ℕ) : ℝ≥0 := (rateN t : ℝ≥0)/100000
def gamma (t : ℕ) : ℝ≥0 := 1+(rate t + 1/1000)*h
def ratio (t d : ℕ) : ℝ≥0 := 2^232 / 2^(8*bytes t d)
def denom (t : ℕ) : ℝ≥0 := unit t^(charge t + 1)-1

theorem one_unit (t : ℕ) : 1 < unit t := by
  unfold unit
  split_ifs <;> norm_num

theorem one_reward (t d : ℕ) : 1 ≤ reward t d :=
  one_le_pow₀ (one_unit t).le

theorem denom_pos (t : ℕ) : 0 < denom t := by
  exact tsub_pos_of_lt (one_lt_pow₀ (one_unit t) (by omega))

theorem one_gamma (t : ℕ) : 1 ≤ gamma t := le_self_add

theorem level {t d : ℕ} (hd : d ∈ depths t) : 1 ≤ d := by
  have pr := (mem_Icc.mp hd).1
  unfold lo at pr
  split_ifs at pr <;> omega

theorem level_low {t d : ℕ} (_ht : t < 3) (hd : 1 ≤ d) (hm : d ≤ height t)
    (hn : d ∉ depths t) : bytes t d = 31 := by
  simp only [depths,mem_Icc,lo,height] at *
  unfold bytes height
  split_ifs at * <;> omega

theorem scaled_small (t d : ℕ) : 2*slN t d ≤ rateN t := by
  unfold slN rateN
  split_ifs <;> try omega
  split <;> omega

theorem local_fit {t d : ℕ} (ht : t < 3) (hd : d ∈ depths t) :
    Local (sl t d) (own t d) (ratio t d) (reward t d) := by
  rw [depths,mem_Icc] at hd
  obtain ⟨hm,hn⟩ := hd
  interval_cases t <;> norm_num [height,lo] at hm hn <;> interval_cases d <;>
    constructor <;> norm_num [sl,slN,own,height,lo,rateN,ratio,bytes,reward,unit,mass] <;>
      apply NNReal.coe_le_coe.mp <;> norm_num

theorem add_rates (t d : ℕ) : own t d + 2 * sl t (d+1) = rate t := by
  unfold own sl rate
  rw [← mul_div_assoc,← add_div]
  congr 1
  exact_mod_cast Nat.sub_add_cancel (scaled_small t (d+1))

theorem rate_max (t : ℕ) : rate t ≤ 3 := by
  apply NNReal.coe_le_coe.mp
  unfold rate rateN
  split <;> norm_num

theorem cross (u v : ℝ≥0) (hu : u ≤ 3) (hv : v ≤ 3) :
    (1+u*h)*(1+v*h)^2 ≤ 1+(u+2*v+1/1000)*h := by
  have bound : v^2+2*u*v+u*v^2*h ≤ 1/1000 / h := by
    calc
      _ ≤ 3^2+2*3*3+3*3^2*h := by gcongr
      _ ≤ _ := by apply NNReal.coe_le_coe.mp; norm_num [h]
  have hh : 0 < h := by unfold h; positivity
  have z := mul_le_mul_left ((le_div_iff₀ hh).mp bound) h
  calc
    _ = 1+(u+2*v)*h+(v^2+2*u*v+u*v^2*h)*h*h := by ring
    _ ≤ 1+(u+2*v)*h+1/1000*h := add_le_add_right z _
    _ = _ := by ring

theorem product_rate (t d : ℕ) :
    (1+own t d*h)*(1+sl t (d+1)*h)^2 ≤ gamma t := by
  have a := add_rates t d
  have m := rate_max t
  have x : own t d ≤ 3 := le_trans (le_self_add.trans a.le) m
  have y : sl t (d+1) ≤ 3 := by
    apply le_trans (b := 2*sl t (d+1))
    · rw [two_mul]; exact le_self_add
    exact le_trans (le_add_self.trans a.le) m
  unfold gamma
  exact (cross _ _ x y).trans_eq (by rw [a])
end
end Packed674.Binding.Pool
end ScopePackedPoolParams

section ScopePackedPoolPrice
namespace Packed674.Binding.Pool
open RecursionFast Lvm.Bip Lvm6.Params17BS Lvm6.Whir Finset
open Multiproof.TruncatedMerkle (satisfying mem_satisfying card_filter_mem_le)
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
set_option exponentiation.threshold 10000
attribute [local irreducible] Finset.univ

def bump (t : ℕ) := (rate t + 1/1000)*h
def low (t : ℕ) : ℝ≥0 := if t = 2 then 47/25 else 57/10
def cutoff (t : ℕ) := if t = 2 then 45 else 32
def scale (t : ℕ) := if t = 0 then 64 else if t = 1 then 8 else 1
def stepFloor (t : ℕ) : ℝ≥0 := if t = 2 then 255239/256000 else 253589/256000
def chunkFloor (t : ℕ) : ℝ≥0 := if t = 2 then 6831/10000 else 2978/10000
def eps : ℝ≥0 := (2 : ℝ≥0)⁻¹^139

theorem verified (t : ℕ) (ht : t < 3) :
    charge t + 1 = scale t * cutoff t ∧
    low t ≤ unit t ^ scale t ∧
    bump t ≤ 1 ∧
    stepFloor t + 2^108 * bump t ≤ 1 ∧
    chunkFloor t ≤ stepFloor t ^ 128 ∧
    bump t + chunkFloor t ^ 32 * eps ≤ chunkFloor t ^ 32 * eps * low t ^ cutoff t := by
  interval_cases t <;> refine ⟨by decide, ?_, ?_, ?_, ?_, ?_⟩ <;>
    apply NNReal.coe_le_coe.mp <;>
    norm_num [unit,low,scale,stepFloor,chunkFloor,bump,rate,rateN,h,eps,cutoff]

theorem block (p y : ℝ≥0) (n : ℕ) (hy : y ≤ 1) (hp : p + n*y ≤ 1) :
    (1+y)^n * p ≤ 1 := by
  apply NNReal.coe_le_coe.mp
  have yy : (y : ℝ) ≤ 1 := by exact_mod_cast hy
  have pp : (p : ℝ) + (n : ℝ)*(y : ℝ) ≤ 1 := by exact_mod_cast hp
  push_cast
  have one : 0 ≤ 1 - (y : ℝ) := by linarith only [yy]
  have hmul : (1+(y : ℝ))*(1-y) ≤ 1 := by nlinarith [sq_nonneg (y : ℝ)]
  have side := one_add_mul_le_pow (a := -(y : ℝ)) (by linarith only [yy]) n
  have lift : (p : ℝ) ≤ (1-(y : ℝ))^n := by
    rw [sub_eq_add_neg]
    linarith only [pp, side]
  refine (mul_le_mul_of_nonneg_left lift (pow_nonneg (by positivity) n)).trans ?_
  rw [← mul_pow]
  exact pow_le_one₀ (mul_nonneg (by positivity) one) hmul

theorem price (t : ℕ) (ht : t < 3) : gamma t ^ logCap * bump t ≤ eps * denom t := by
  obtain ⟨fix,raised,small,lim,chunk,fee⟩ := verified t ht
  have block1 : gamma t^(2^108) * stepFloor t ≤ 1 := by
    apply block (stepFloor t) (bump t) (2^108) small
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using lim
  have block2 : gamma t^(2^108*128) * chunkFloor t ≤ 1 := by
    rw [pow_mul]
    refine (mul_le_mul_right chunk _).trans ?_
    rw [← mul_pow]
    exact pow_le_one₀ zero_le block1
  have horizon : gamma t^logCap * chunkFloor t^32 ≤ 1 := by
    rw [show logCap = (2^108*128)*32 by decide, pow_mul,← mul_pow]
    exact pow_le_one₀ zero_le block2
  have raise : low t^cutoff t ≤ unit t ^ (charge t + 1) := by
    rw [fix,pow_mul]
    exact pow_le_pow_left₀ zero_le raised _
  have tax : bump t ≤ chunkFloor t ^ 32 * (eps * denom t) := by
    have eq : denom t + 1 = unit t ^ (charge t + 1) := tsub_add_cancel_of_le (one_le_pow₀ (one_unit _).le)
    refine le_of_add_le_add_right (fee.trans ?_)
    exact (mul_le_mul_right (raise.trans_eq eq.symm) (chunkFloor t ^ 32 * eps)).trans_eq (by ring)
  refine (mul_le_mul_right tax _).trans ?_
  rw [← mul_assoc]
  exact mul_le_of_le_one_left zero_le horizon
end
end Packed674.Binding.Pool
end ScopePackedPoolPrice

section ScopePackedPoolNode
namespace Packed674.Binding.Pool
open RecursionFast Lvm.Bip Lvm6.Params17BS Lvm6.Whir Finset
open Multiproof.TruncatedMerkle (satisfying mem_satisfying card_filter_mem_le)
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
set_option exponentiation.threshold 10000
attribute [local irreducible] Finset.univ

def exposure (t d i : ℕ) (L : Log) : ℝ≥0 := (ragMchgNodePool t d i L : ℝ≥0)*h
def node (t d i : ℕ) (L : Log) : ℝ≥0 :=
  if i ∈ ragMchgHitNodes t d L then reward t d else 1+sl t d*exposure t d i L
def layer (t d : ℕ) (L : Log) : ℝ≥0 := ∏ i ∈ range (2^d), node t d i L
def potential (t : ℕ) (L : Log) : ℝ≥0 := ∏ d ∈ depths t, layer t d L
def weight (t : ℕ) (L : Log) := ∑ d ∈ depths t, ragMchgNodeHits t d L * mass t d

theorem nil_potential (t : ℕ) : potential t [] = 1 := by
  simp [potential,layer,node,ragMchgHitNodes_nil,exposure,ragMchgNodePool_nil]

theorem one_node (t d i : ℕ) (L : Log) : 1 ≤ node t d i L := by
  unfold node
  split
  · exact one_reward t d
  · exact le_self_add

theorem one_layer (t d : ℕ) (L : Log) : 1 ≤ layer t d L :=
  one_le_prod fun _ _ => one_node _ _ _ _

theorem one_potential (t : ℕ) (L : Log) : 1 ≤ potential t L :=
  one_le_prod fun _ _ => one_layer _ _ _

theorem weight_le (t : ℕ) (L : Log) : unit t ^ weight t L ≤ potential t L := by
  unfold weight potential
  rw [← prod_pow_eq_pow_sum]
  apply prod_le_prod
  intro d hd
  have sub : ragMchgHitNodes t d L ⊆ range (2^d) := filter_subset _ _
  rw [mul_comm, pow_mul]
  change reward t d ^ (ragMchgHitNodes t d L).card ≤ ∏ i ∈ range (2^d), node t d i L
  rw [← prod_const, ← prod_sdiff sub]
  have eq : ∏ _i ∈ ragMchgHitNodes t d L, reward t d =
      ∏ i ∈ ragMchgHitNodes t d L, node t d i L := by
    exact prod_congr rfl fun i hi => by rw [node,ite_eq_left hi]
  rw [eq]
  exact le_mul_of_one_le_left zero_le (one_le_prod fun i _ => one_node t d i L)

theorem snoc_mem (t d i : ℕ) (L : Log) (q : ByteArray) (a : Digest) :
    i ∈ ragMchgHitNodes t d (L ++ [(q,a)]) ↔
      i ∈ ragMchgHitNodes t d L ∨ ragIsMchgHitAtNode L t d i q a := by
  by_cases hit : ∃ j, ragIsMchgHitAtNode L t d j q a
  · obtain ⟨j,hj⟩ := hit
    have k := hj
    obtain ⟨b,hb,_⟩ := k
    rw [ragMchgHitNodes_snoc_hit (classify_bounds hb).2.2.1 hj,mem_insert]
    constructor
    · rintro (rfl|h)
      · exact Or.inr hj
      exact Or.inl h
    · rintro (h|⟨b',hb',_⟩)
      · exact Or.inr h
      left
      have := hb'.symm.trans hb
      simp only [Option.some.injEq,Prod.mk.injEq] at this
      exact this.2.2.2.1
  · rw [ragMchgHitNodes_snoc_nohit (not_exists.mp hit)]
    simp only [not_exists.mp hit i,or_false]

variable {t d i k e j : ℕ} {q : ByteArray} {isInt : Bool} {bw : ℕ} {L : Log}

theorem prob_hit (ht : t < 3) (hd : d ∈ depths t) (i : ℕ) (L : Log) (q : ByteArray) :
    ((satisfying (ragIsMchgHitAtNode L t d i q)).card : ℝ≥0) ≤
      ratio t d * exposure t d i L * h * 2^256 := by
  obtain ⟨low,high⟩ := bytes_range ht (mem_Icc.mp hd).2
  have sub : satisfying (ragIsMchgHitAtNode L t d i q) ⊆
      satisfying fun a => trimMchg (bytes t d) a ∈ ragExposedMchg L t d i := by
    intro a ha
    obtain ⟨_,_,hmem⟩ := (mem_satisfying _ _).mp ha
    exact (mem_satisfying _ _).mpr hmem
  have card : (satisfying (ragIsMchgHitAtNode L t d i q)).card ≤
      ragMchgNodePool t d i L * 2^(8*(32-bytes t d)) :=
    (card_le_card sub).trans ((card_filter_mem_le _ _ _ (card_trimMchg_fiber low)).trans
      (Nat.mul_le_mul_right _ ragCard_exposedMchg_le_nodePool))
  have eq : (2:ℝ≥0)^256 = 2^(8*(32-bytes t d)) * 2^(8*bytes t d) := by
    rw [← pow_add,show 8*(32-bytes t d)+8*bytes t d=256 by omega]
  refine (Nat.cast_le (α:=ℝ≥0)).mpr card |>.trans_eq ?_
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,ratio,exposure,h,eq]
  have ne : (2:ℝ≥0)^(8*bytes t d) ≠ 0 := by positivity
  field_simp

theorem same (hd : d ∈ depths t) (hq : classify q = some (isInt,k,e,j,bw))
    (off : ¬ (k=t ∧ e=d ∧ j=i))
    (above : ¬ (isInt=true ∧ k=t ∧ e=d-1 ∧ j=i/2)) (a : Digest) :
    node t d i (L ++ [(q,a)]) = node t d i L := by
  have no : ¬ragIsMchgHitAtNode L t d i q a := by
    rintro ⟨_,hs,_⟩
    have := hq.symm.trans hs
    simp only [Option.some.injEq,Prod.mk.injEq] at this
    exact off ⟨this.2.1,this.2.2.1,this.2.2.2.1⟩
  simp only [node,snoc_mem,no,or_false,exposure,ragMchgNodePool_snoc (level hd),hq,
    ite_eq_right off,ite_eq_right above,add_zero]

theorem node_sum (hd : d ∈ depths t) (hq : classify q = some (isInt,t,d,i,bw)) :
    ∑ a : Digest, node t d i (L ++ [(q,a)]) ≤
      (1+own t d*h) * node t d i L * 2^256 := by
  have ht := (classify_bounds hq).1
  by_cases marked : i ∈ ragMchgHitNodes t d L
  · simp only [node,snoc_mem,marked,true_or,ite_true,sum_digest]
    exact mul_le_mul_left (le_mul_of_one_le_left zero_le le_self_add) _
  have val (a : Digest) : node t d i (L ++ [(q,a)]) =
      if ragIsMchgHitAtNode L t d i q a then reward t d
      else 1+sl t d*(exposure t d i L+h) := by
    simp only [node,snoc_mem,marked,false_or,exposure,ragMchgNodePool_snoc (level hd),hq,
      and_self,ite_true,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  simp_rw [val]
  rw [node,ite_eq_right marked]
  exact (local_fit ht hd).sum _ _ _ (prob_hit ht hd i L q)
end
end Packed674.Binding.Pool
end ScopePackedPoolNode

section ScopePackedPoolLayers
namespace Packed674.Binding.Pool
open RecursionFast Lvm.Bip Lvm6.Params17BS Lvm6.Whir Finset
open Multiproof.TruncatedMerkle (satisfying mem_satisfying card_filter_mem_le)
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
set_option exponentiation.threshold 10000
attribute [local irreducible] Finset.univ

variable {t d i k e j bw : ℕ} {isInt : Bool} {q : ByteArray} {L : Log}

theorem self_layer (hd : d ∈ depths t) (hq : classify q = some (isInt,t,d,i,bw)) :
    ∑ a : Digest, layer t d (L ++ [(q,a)]) ≤ (1+own t d*h)*layer t d L*2^256 := by
  let s := range (2^d)
  have hi : i ∈ s := mem_range.mpr (classify_bounds hq).2.2.1
  let more := ∏ j ∈ s.erase i, node t d j L
  have eq : ∀ a, layer t d (L ++ [(q,a)]) = node t d i (L ++ [(q,a)]) * more := by
    intro a
    unfold layer
    rw [← mul_prod_erase s (fun j => node t d j (L ++ [(q,a)])) hi]
    congr 1
    apply prod_congr rfl
    intro j hj
    have m := (mem_erase.mp hj).1
    have ge := level hd
    exact same hd hq (by omega) (by omega) _
  simp_rw [eq]
  rw [← sum_mul]
  refine (mul_le_mul_left (node_sum (L:=L) hd hq) more).trans_eq ?_
  dsimp [layer,more]
  rw [← mul_prod_erase s (fun j => node t d j L) hi]
  ring

theorem child_layer (hd : d ∈ depths t) (hq : classify q = some (isInt,t,e,i,bw))
    (ne : d ≠ e) (a : Digest) :
    layer t d (L ++ [(q,a)]) ≤ (1+sl t d*h)^2 * layer t d L := by
  apply children (fun j => node t d j L) (fun j => node t d j (L ++ [(q,a)]))
    _ le_self_add i
  · intro j hj
    have no : ¬ragIsMchgHitAtNode L t d j q a := by
      rintro ⟨_,hs,_⟩
      have := hq.symm.trans hs
      simp only [Option.some.injEq,Prod.mk.injEq] at this
      exact ne this.2.2.1.symm
    have inc : exposure t d j (L ++ [(q,a)]) ≤ exposure t d j L + h := by
      unfold exposure
      simp only [ragMchgNodePool_snoc (level hd),hq]
      split_ifs <;> simp [add_mul]
    simp only [node,snoc_mem,no,or_false]
    split
    · exact le_mul_of_one_le_left zero_le le_self_add
    · refine (add_le_add_right (mul_le_mul_right inc _) _).trans ?_
      calc
        _ = (1+sl t d*exposure t d j L) + sl t d*h := by ring
        _ ≤ (1+sl t d*exposure t d j L) +
            sl t d*h*(1+sl t d*exposure t d j L) :=
          add_le_add_right (le_mul_of_one_le_right zero_le le_self_add) _
        _ = _ := by ring
  · intro j _ hj
    exact same hd hq (by omega) (by omega) a

theorem others (hq : classify q = some (isInt,t,e,i,bw))
    {s : Finset ℕ} (sub : s ⊆ depths t) (miss : e ∉ s) (a : Digest) :
    ∏ d ∈ s, layer t d (L ++ [(q,a)]) ≤
      (1+sl t (e+1)*h)^2 * ∏ d ∈ s, layer t d L := by
  let w := (1+sl t (e+1)*h)^2
  have lo : 1 ≤ w := one_le_pow₀ le_self_add
  calc
    _ ≤ ∏ d ∈ s, (if d = e+1 then w else 1) * layer t d L := by
        apply prod_le_prod
        intro d hd
        have hd' := sub hd
        have ge := level hd'
        have ne : d ≠ e := by rintro rfl; contradiction
        split
        next he => subst d; exact child_layer hd' hq ne a
        next he =>
          rw [one_mul]
          unfold layer
          apply le_of_eq
          exact prod_congr rfl fun j _ => same hd' hq (by omega) (by omega) a
    _ ≤ _ := by
        rw [prod_mul_distrib,Finset.prod_ite_eq']
        apply mul_le_mul_left _ _
        split
        · exact le_rfl
        exact lo

theorem growth (hq : classify q = some (isInt,t,e,i,bw)) :
    ∑ a : Digest, potential t (L ++ [(q,a)]) ≤ gamma t * potential t L * 2^256 := by
  let w := (1+sl t (e+1)*h)^2
  let u := 1+own t e*h
  have lim : u*w ≤ gamma t := product_rate _ _
  by_cases mem : e ∈ depths t
  · let extra := ∏ d ∈ (depths t).erase e, layer t d L
    have eq : potential t L = layer t e L * extra :=
      (mul_prod_erase _ _ mem).symm
    have step (a : Digest) :
        potential t (L ++ [(q,a)]) ≤ layer t e (L ++ [(q,a)])*(w*extra) := by
      unfold potential
      rw [← mul_prod_erase _ _ mem]
      exact mul_le_mul_right (others hq (erase_subset _ _) (notMem_erase _ _) _) _
    refine (sum_le_sum (fun a _ => step a)).trans ?_
    rw [← sum_mul,eq]
    refine (mul_le_mul_left (self_layer (L:=L) mem hq) _).trans ?_
    calc
      _ = u*w * (layer t e L * extra) * 2^256 := by unfold u; ring
      _ ≤ _ := mul_le_mul_left (mul_le_mul_left lim _) _
  · have nearly : w ≤ gamma t :=
      (le_mul_of_one_le_left zero_le (show 1 ≤ u from le_self_add)).trans lim
    refine (sum_le_sum (fun a _ => others (L:=L) hq (Subset.refl _) mem a)).trans ?_
    rw [sum_digest]
    exact mul_le_mul_left (mul_le_mul_left nearly _) _

theorem stable (hq : classify q = some (isInt,k,e,i,bw)) (ne : k ≠ t) (a : Digest) :
    potential t (L ++ [(q,a)]) = potential t L := by
  unfold potential layer
  exact prod_congr rfl fun _ hd => prod_congr rfl fun _ _ =>
    same hd hq (by simp [ne]) (by simp [ne]) a

theorem stable_none (hq : classify q = none) (t : ℕ) (a : Digest) :
    potential t (L ++ [(q,a)]) = potential t L := by
  unfold potential layer
  refine prod_congr rfl fun d hd => prod_congr rfl fun j _ => ?_
  have no : ¬ragIsMchgHitAtNode L t d j q a := by
    rintro ⟨_,hs,_⟩
    rw [hq] at hs
    contradiction
  simp only [node,snoc_mem,no,or_false,exposure,ragMchgNodePool_snoc (level hd),hq,add_zero]
end
end Packed674.Binding.Pool
end ScopePackedPoolLayers

section ScopePackedPool
namespace Packed674.Binding.Pool
open RecursionFast Lvm.Bip Lvm6.Params17BS Lvm6.Whir Finset
open Multiproof.TruncatedMerkle (satisfying mem_satisfying card_filter_mem_le)
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
set_option exponentiation.threshold 10000
attribute [local irreducible] Finset.univ

/-- The countdown uses the entire log length. For a query on another tree
the corresponding discount can only go down. -/
def disc (t n : ℕ) := gamma t ^ (logCap - n)
def cost (t : ℕ) (L : Log) := (potential t L - 1)*disc t L.length / denom t
def total (L : Log) := ∑ t ∈ range 3, cost t L
def Bad (L : Log) : Prop := ∃ t < 3, charge t < weight t L
def fee (q : ByteArray) : ℕ := if (classify q).isSome then 1 else 0

theorem cost_eq (t : ℕ) (L : Log) :
    cost t L * denom t + disc t L.length = potential t L*disc t L.length := by
  unfold cost
  rw [div_mul_cancel₀ _ (denom_pos _).ne',← add_one_mul,
    tsub_add_cancel_of_le (one_potential t L)]

theorem total_nil : total [] = 0 := by
  simp [total,cost,nil_potential]

theorem Bad_mono {L suf : Log} (bad : Bad L) : Bad (L ++ suf) := by
  obtain ⟨t,ht,c⟩ := bad
  exact ⟨t,ht,c.trans_le (sum_le_sum fun d _ =>
    Nat.mul_le_mul_right _ (ragMchgNodeHits_mono t d))⟩

-- The constructor-name linter unfolds the implicit product of all addresses.
set_option linter.constructorNameAsVariable false in
theorem not_bad {L : Log} (small : total L < 1) : ¬Bad L := by
  intro bad
  obtain ⟨t,ht,hcap⟩ := bad
  have big : charge t + 1 ≤ weight t L := Nat.succ_le_of_lt hcap
  have lower : denom t ≤ potential t L - 1 := by
    unfold denom
    exact tsub_le_tsub_right ((pow_le_pow_right₀ (one_unit t).le big).trans (weight_le t L)) _
  have yes : 1 ≤ cost t L := by
    apply (le_div_iff₀ (denom_pos t)).mpr
    rw [one_mul]
    exact lower.trans (le_mul_of_one_le_right zero_le (one_le_pow₀ (one_gamma t)))
  exact small.not_ge (yes.trans (single_le_sum (f:=fun j => cost j L)
    (fun _ _ => zero_le) (mem_range.mpr ht)))

theorem untouched (t : ℕ) {L : Log} {q : ByteArray} (a : Digest)
    (eq : potential t (L ++ [(q,a)]) = potential t L) :
    cost t (L ++ [(q,a)]) ≤ cost t L := by
  unfold cost disc
  rw [eq,List.length_append,List.length_singleton]
  exact div_le_div_of_nonneg_right (mul_le_mul_right (pow_le_pow_right₀
    (one_gamma t) (by omega)) _) zero_le

theorem charge_one {t e i bw : ℕ} {isInt : Bool} {q : ByteArray} {L : Log}
    (hl : L.length < logCap) (hq : classify q = some (isInt,t,e,i,bw)) :
    ∑ a : Digest, cost t (L ++ [(q,a)]) ≤ (cost t L + eps)*2^256 := by
  have ht := (classify_bounds hq).1
  let z := disc t (L.length + 1)
  have prior : disc t L.length = z*gamma t := by
    unfold z disc
    rw [show logCap-L.length=logCap-(L.length+1)+1 by omega,pow_succ]
  have taxes : z*bump t ≤ eps*denom t :=
    (mul_le_mul_left (pow_le_pow_right₀ (one_gamma t) (Nat.sub_le logCap (L.length+1))) _).trans
      (price t ht)
  have eq (a : Digest) :
      cost t (L ++ [(q,a)]) * denom t + z = potential t (L ++ [(q,a)])*z := by
    simpa only [List.length_append,List.length_singleton,z] using cost_eq t (L ++ [(q,a)])
  apply le_of_mul_le_mul_right _ (denom_pos t)
  refine le_of_add_le_add_right (a:=z*2^256) ?_
  rw [sum_mul,← sum_digest z,← sum_add_distrib]
  simp_rw [eq]
  rw [← sum_mul,sum_digest]
  refine (mul_le_mul_left (growth (L:=L) hq) _).trans ?_
  have old := cost_eq t L
  rw [prior] at old
  calc
    _ = (cost t L * denom t + z*gamma t)*2^256 := by rw [old]; ring
    _ = (cost t L * denom t + z + z*bump t)*2^256 := by
      change (cost t L * denom t + z*(1+bump t))*2^256 = _
      ring
    _ ≤ (cost t L * denom t + z + eps*denom t)*2^256 :=
      mul_le_mul_left (add_le_add_right taxes _) _
    _ = _ := by ring

theorem step {L : Log} {q : ByteArray} (hl : L.length < logCap) :
    ∑ a : Digest, total (L ++ [(q,a)]) ≤
      (total L + (fee q : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139) * 2 ^ 256 := by
  unfold total fee
  rw [sum_comm]
  cases hq : classify q with
  | none =>
    simp only [Option.isSome_none,Bool.false_eq_true,ite_false,Nat.cast_zero,zero_mul,add_zero]
    rw [sum_mul]
    apply sum_le_sum
    intro t _
    exact (sum_le_sum (fun a _ => untouched t a (stable_none hq t a))).trans_eq (sum_digest _)
  | some v =>
    obtain ⟨isInt,k,d,j,bw⟩ := v
    have ht : k ∈ range 3 := mem_range.mpr (classify_bounds hq).1
    have each (t : ℕ) : ∑ a : Digest, cost t (L ++ [(q,a)]) ≤
        (cost t L + if t=k then eps else 0)*2^256 := by
      by_cases eq : t=k
      · subst t
        rw [ite_eq_left rfl]
        exact charge_one hl hq
      rw [ite_eq_right eq,add_zero]
      exact (sum_le_sum (fun a _ => untouched t a (stable hq (Ne.symm eq) a))).trans_eq
        (sum_digest _)
    refine (sum_le_sum (s:=range 3) (fun t _ => each t)).trans_eq ?_
    rw [← sum_mul,sum_add_distrib,sum_ite_eq',ite_eq_left ht]
    simp [eps]
end
end Packed674.Binding.Pool
end ScopePackedPool
