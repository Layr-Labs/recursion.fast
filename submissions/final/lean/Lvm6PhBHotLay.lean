-- CryptoOps H19 specialization of ArthurOstapenko #229 Lvm6PhBHotLay.
import R16Deploy
import Lvm6VTwBTabs
import Lvm6NodeTiQ

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
namespace Lvm6.PhBTab
open Lvm Lvm.M3 Lvm6.Node.Mb Lvm6.NodeB
open Lvm6.Node.R14 Lvm6.H19.Deploy Lvm6.H19.Terminal Lvm6.Node.Dep
theorem heights19 : capTaus24 = capTaus6 := by
  rw [checkedPlan24.2.2.1.2]
  decide +kernel

-- Keep the instance-dependent cap address pairs in a shared constant.
def positionsOf (o : Option Payload) : Option (MbPar × Array (ℕ × ℕ)) :=
  o.map fun d => (mbPar24 d.lay, copyWords24 d.lay)

def selected (v : Bool) (k : ℕ) (ws : Array (ℕ × ℕ)) : ℕ :=
  let w := ws.getD k (0,0)
  if v then w.2 else w.1

def positions := positionsOf actual

def posWith (cache : Option (MbPar × Array (ℕ × ℕ))) (v : Bool) (t τ k : ℕ) :=
  let n := 2 ^ τ
  let base := match cache with
    | none => 0
    | some (p,ws) => relocated t (alignW p τ (selected v k ws))
  n * (base / n)

def pos := posWith positions

theorem pos_dvd (v : Bool) (t τ k : ℕ) : 2^τ ∣ pos v t τ k :=
  dvd_mul_right _ _

theorem pos_fit (v : Bool) {t τ : ℕ} (k : ℕ) (ht : t < 2) (hτ : τ ≤ 6) :
    pos v t τ k + 2^τ ≤ 2^23 := by
  have hbase (w : ℕ) : relocated t w < 2^23 := by
    unfold relocated
    cases h : addr page t w with
    | none => exact Nat.pow_pos (by decide)
    | some x => exact addr_lt page ht h
  have aux (b : ℕ) (hb : b < 2^23) : 2^τ * (b / 2^τ) + 2^τ ≤ 2^23 := by
    have hd : 2^τ ∣ 2^23 := pow_dvd_pow 2 (show τ ≤ 23 by omega)
    rw [← Nat.mul_succ]
    apply (Nat.mul_le_mul_left _ (Nat.succ_le_of_lt
      ((Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^τ)).mpr
        (show b < 2^23 / 2^τ * 2^τ by rw [Nat.div_mul_cancel hd]; exact hb)))).trans
    rw [Nat.mul_div_cancel' hd]
  unfold pos posWith
  cases positions with
  | none => exact aux 0 (by decide)
  | some p => exact aux _ (hbase _)

attribute [local irreducible] actual copyWords24 capTaus24

theorem selected_false_eq (ws : Array (ℕ × ℕ)) (k : ℕ) :
    selected false k ws = pairFst ws k := rfl

theorem selected_true_eq (ws : Array (ℕ × ℕ)) (k : ℕ) :
    selected true k ws = pairSnd ws k := rfl

theorem pos_actual (o : Option Payload) (d : Payload) (ha : o = some d) (v : Bool) {t k : ℕ} (ht : t < 2)
    (hk : k < capTaus24.length) (h : hotOK d.lay = true) :
    posWith (positionsOf o) v t capTaus24[k] k =
      relocated t (alignW (mbPar24 d.lay) capTaus24[k] (selected v k (copyWords24 d.lay))) := by
  have hr := pair_ok d.lay h ht hk
  subst o
  unfold posWith positionsOf
  dsimp only [Option.map_some]
  apply Nat.mul_div_cancel'
  apply Nat.dvd_of_mod_eq_zero
  cases v
  · rw [selected_false_eq]; exact (row_ok hr.1).1.2.2.1
  · rw [selected_true_eq]; exact (row_ok hr.2).1.2.2.1

theorem seed_bound19 : ∀ b ∈ seedBlocks24, b < 2^14 := by
  intro b hb
  exact of_decide_eq_true (List.all_eq_true.mp mbGeometry24.2.2.1 _ hb)


/-! ## The lookup's shape (`fs6::params::HOT_*`, `r3core::layout::b::PTR_BASE`) -/

/-- The lookup's row variables: `2^12` read rows (`HOT_M`). -/
abbrev hotM : ℕ := 12

/-- The lookup's index variables: `2^12` entries (`HOT_W`). -/
abbrev hotW : ℕ := 12

/-- The number of one-hot chunks of a pointer word (`HOT_D`). -/
abbrev hotD : ℕ := 4

/-- The bits of an entry index per chunk (`HOT_CHUNK`): chunk `i` is one-hot over `2^3` bits. -/
abbrev hotChunk : ℕ := 3

/-- Each copy's half of the row space and of the index space: `2^11` (`r3mb::hot::COPY_LOG`). -/
abbrev copyLog : ℕ := 11

/-- The entry padding rows point at (`J_PAD`), past copy B's seeds. -/
abbrev jPad : ℕ := 2 ^ hotW - 1

/-- The pointer column's first word on the B stack (`PTR_BASE = counts_base(0)`). -/
abbrev ptrBase : ℕ := 225 * 2 ^ 14

/-- The pointer column as a block of `2^hotM` words: block `900`. -/
abbrev ptrBlk : ℕ := ptrBase / 2 ^ hotM

/-- The link group's grind (`G_HOT_LINK`; `c = hotM + 1 = 13`). -/
abbrev gHotL : ℕ := 4

/-- The one-hot coefficients' grind (`G_HOT_ALPHA`; `c = 1`). -/
abbrev gHotA : ℕ := 1

/-- The row rounds' grind (`G_HOT_ROW`; `c = hotD + 1 = 5`). -/
abbrev gHotR : ℕ := 3

/-- The shape's consistency (`fs6::params` and `r3mb::hot` asserts): the chunks cover the index bits, each copy
owns half of each space, the pointer column is `2^hotM`-aligned and lies in copy A's `8192` count words. -/
theorem hotShape_ok : hotD * hotChunk = hotW ∧ copyLog + 1 = hotM ∧ copyLog + 1 = hotW ∧
    ptrBase % 2 ^ hotM = 0 ∧ ptrBlk = 900 ∧ ptrBase = 225 * 2^14 ∧ 2 ^ hotM ≤ 8192 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, by decide⟩

/-- The grinds are the least that admit their groups (`8 c ≤ 7·2^g`, `fs6::params::grind_for`). -/
theorem hotGrinds_least :
    8 * (hotM + 1) ≤ 7 * 2 ^ gHotL ∧ ¬ 8 * (hotM + 1) ≤ 7 * 2 ^ (gHotL - 1) ∧
    8 * 1 ≤ 7 * 2 ^ gHotA ∧ ¬ 8 * 1 ≤ 7 * 2 ^ (gHotA - 1) ∧
    8 * (hotD + 1) ≤ 7 * 2 ^ gHotR ∧ ¬ 8 * (hotD + 1) ≤ 7 * 2 ^ (gHotR - 1) := by
  decide

/-! ## The read tables (`HotLayout::of`'s `reads`) -/

/-- Copy `t`'s separator: `g^3` for copy A, `g^5` for copy B (the relocated `K` separator, `sepOf_eq`). -/
def sepOf (t : ℕ) : FK := if t = 0 then FK.x ^ 3 else FK.x ^ 5

/-- `sepOf` is copy `t`'s relocated separator `V.sepMapB t g^3` (what `V.tabsB`'s keys carry). -/
theorem sepOf_eq {t : ℕ} (ht : t < 2) : sepOf t = V.sepMapB t (FK.x ^ 3) := by
  rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl <;> simp [sepOf, V.sepMapB]

/-- A read table of the lookup: rows `u0 … u0 + 2^τ − 1` of the row space hold copy `t`'s cap read `k`. -/
structure HotRead where
  /-- The first row. -/
  u0 : ℕ
  /-- The log-height. -/
  τ : ℕ
  /-- The cap read (`capTaus6`' index). -/
  k : ℕ
  /-- The copy. -/
  t : ℕ
deriving DecidableEq, Repr

/-- A read table's address column on the B stack: copy `t`'s relocated, clamped word of cap read `k`. -/
def HotRead.addr (r : HotRead) : ℕ := pos false r.t r.τ r.k

/-- A read table's value column on the B stack. -/
def HotRead.val (r : HotRead) : ℕ := pos true r.t r.τ r.k

/-- A read table's separator. -/
def HotRead.sep (r : HotRead) : FK := sepOf r.t

/-- The cap reads by decreasing height, ties in cap order: the stable insertion sort, as Rust's stable
`sort_by_key(Reverse(τ))` (`readOrder_perm`, `readOrder_sorted`). -/
def readOrder : List ℕ :=
  (List.range capTaus6.length).insertionSort fun a b ↦ capTaus6.getD b 0 ≤ capTaus6.getD a 0

/-- Copy `t`'s read tables in the order `ks`, from row offset `u` of the copy's half (`HotLayout::of`'s loop). -/
def placeReads (t : ℕ) : List ℕ → ℕ → List HotRead
  | [], _ => []
  | k :: ks, u => ⟨t * 2 ^ copyLog + u, capTaus6.getD k 0, k, t⟩ :: placeReads t ks (u + 2 ^ capTaus6.getD k 0)

/-- **Copy `t`'s read tables**, placed by decreasing height from row `t·2^11`. -/
def readsOf (t : ℕ) : List HotRead := placeReads t readOrder 0

/-- **The lookup's read tables**: copy A's, then copy B's. -/
def hotReads : List HotRead := readsOf 0 ++ readsOf 1

/-! ## The entries (`HotLayout::of`'s `seeds`) -/

/-- Entry `j`'s value word on the B stack when `j = t·2^11 + 16·blk + x` is a seeded entry (`t < 2`,
`blk < 76`): copy `t`'s stream cell `16·seedBlocks24[blk] + x` (at `stB t`); `none` otherwise. -/
def entryWord (j : ℕ) : Option ℕ :=
  let t := j / 2 ^ copyLog; let blk := j % 2 ^ copyLog / 2 ^ mbBlk6; let x := j % 2 ^ mbBlk6
  if t < 2 ∧ blk < seedBlocks24.length then some (stB t (2 ^ mbBlk6 * seedBlocks24.getD blk 0 + x)) else none

/-- Entry `j`'s fixed address: `g^(sb + 16·seedBlocks24[blk] + x)` on a seeded entry (the seed table's fixed column,
`InArr.tab` at `seedArr6 P6`), `0` otherwise. -/
def idxOf (j : ℕ) : FK :=
  if (entryWord j).isSome then
    FK.x ^ (Lvm6.Node.Dep.sbC + 2 ^ mbBlk6 * seedBlocks24.getD (j % 2 ^ copyLog / 2 ^ mbBlk6) 0 + j % 2 ^ mbBlk6)
  else 0

/-- Entry `j`'s separator: its copy's on a seeded entry, `0` otherwise. -/
def sepE (j : ℕ) : FK := if (entryWord j).isSome then sepOf (j / 2 ^ copyLog) else 0

/-! ## Layout facts -/

/-- The cap reads (`capTaus6`): 32 of them. -/
theorem capTaus6_length : capTaus6.length = 32 := mbStatic6.nReads

/-- The seed blocks (`seedBlocks24`): 76 of them. -/
theorem seedBlocks6_length : seedBlocks24.length = 76 := checkedPlan24.2.2.1.1

/-- The read order holds every cap read once. -/
theorem readOrder_perm : readOrder.Perm (List.range capTaus6.length) := List.perm_insertionSort _ _

/-- The read order is by decreasing height, ties in cap order: with `readOrder_perm`, this determines it as the
stable sort of `0 … 39` by decreasing `τ` (the strict order below is total on distinct indices). -/
theorem readOrder_sorted : readOrder.Pairwise fun a b ↦
    capTaus6.getD b 0 < capTaus6.getD a 0 ∨ (capTaus6.getD a 0 = capTaus6.getD b 0 ∧ a < b) := by
  decide +kernel

/-- The heights of placed tables are their cap reads' heights, whatever the copy and the start. -/
theorem placeReads_τ (t : ℕ) : ∀ (ks : List ℕ) (u : ℕ),
    (placeReads t ks u).map HotRead.τ = ks.map (capTaus6.getD · 0)
  | [], _ => rfl
  | k :: ks, u => by simp only [placeReads, List.map_cons, placeReads_τ t ks]

/-- Each copy has 32 read tables over 1,120 rows, which fit its half (`2^11` rows). -/
theorem readsOf_rows (t : ℕ) : (readsOf t).length = 32 ∧ ((readsOf t).map fun r ↦ 2 ^ r.τ).sum = 1120 ∧
    1120 ≤ 2 ^ copyLog := by
  have h : (readsOf t).map HotRead.τ = readOrder.map (capTaus6.getD · 0) := placeReads_τ t readOrder 0
  have hs : ((readsOf t).map fun r ↦ 2 ^ r.τ) = ((readsOf t).map HotRead.τ).map (2 ^ ·) := (List.map_map ..).symm
  rw [← List.length_map HotRead.τ, hs, h]
  decide +kernel

/-- The read tables: each starts at a multiple of its height, ends inside its copy's half, and they are disjoint and
in row order. -/
theorem hotReads_placed :
    hotReads.all (fun r ↦ r.u0 % 2 ^ r.τ == 0 && decide (r.u0 + 2 ^ r.τ ≤ (r.t + 1) * 2 ^ copyLog)) = true ∧
    hotReads.Pairwise (fun a b ↦ a.u0 + 2 ^ a.τ ≤ b.u0) := by
  decide +kernel

/-- The copy index of an entry of the hot table is `0` or `1`. -/
theorem entryWord_copy_lt {j : ℕ} (hj : j < 2 ^ hotW) : j / 2 ^ copyLog < 2 := by
  rw [Nat.div_lt_iff_lt_mul (by positivity)]; simpa [hotW, copyLog] using hj

/-- `entryWord j` is seeded iff its copy index is `0` or `1` and its block index is below the block count. -/
theorem entryWord_isSome_blk (j : ℕ) (ht : j / 2 ^ copyLog < 2) :
    (entryWord j).isSome ↔ j % 2 ^ copyLog / 2 ^ mbBlk6 < seedBlocks24.length := by
  unfold entryWord
  constructor
  · intro hs
    by_contra hc
    rw [ite_eq_right_iff.mpr (fun hh => absurd hh.2 hc)] at hs
    exact Bool.false_ne_true hs
  · intro hb
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨ht, hb⟩)]
    rfl

theorem entryWord_blk_iff (j L : ℕ) :
    j % 2 ^ copyLog < 2 ^ mbBlk6 * L ↔ j % 2 ^ copyLog / 2 ^ mbBlk6 < L := by
  rw [mul_comm, ← Nat.div_lt_iff_lt_mul (by positivity)]

/-- **The seeded entries**: in each copy's half, the first `16·76 = 1,216` entries (`2·1,216 = 2,432` in all).
Composed from the three lemmas above: as one tactic proof its kernel check evaluated `seedBlocks24`
(about 5 s of kernel replay); composed, it checks in milliseconds. -/
theorem entryWord_isSome {j : ℕ} (hj : j < 2 ^ hotW) :
    (entryWord j).isSome ↔ j % 2 ^ copyLog < 2 ^ mbBlk6 * seedBlocks24.length :=
  (entryWord_isSome_blk j (entryWord_copy_lt hj)).trans (entryWord_blk_iff j _).symm

/-- The entry padding rows point at is not seeded (so its triple is `(0, 0, 0)`). -/
theorem entryWord_jPad : entryWord jPad = none :=
  Option.not_isSome_iff_eq_none.mp <| (entryWord_isSome (by decide)).not.mpr <| by
    rw [seedBlocks6_length]; decide

#print axioms pos_actual
#print axioms pos_fit
#print axioms heights19
end Lvm6.PhBTab
