-- New for C12 (H+, task L1): the relation shape B's one-hot lookup proves (`PtrB`, the weak relation in
-- `TGoodB`'s place of the mini-bus), the lookup relation `LookupRelB` and `LookupRelB ⇒ PtrB`, and the algebra of
-- the lookup's soundness: the candidate's access, mirror deficit and read-sum deficit, the link group's one
-- polynomial per failing candidate, the wiring rounds' frame and its one-round escape, the hot term's cube sum.
import Lvm6PhBHotLay
import Lvm6HwMirror
import Lvm6NodeBView
import Lvm6NodeAsmG
import Lvm6MbMid
import LvmE2TSum
import Lvm6StmtPhase

/-!
# What the lookup proves

Shape B's read rows (`hotReads`, `2^12` rows) look up the seeded entries (`entryWord`, `2^12` entries) through a
pointer word per row: four one-hot chunks of 8 bits (`chunk`), chunk `i` one-hot at bits `3i … 3i+2` of the entry
(`chunkOf`). A row carries `(v, a, s)` (`rowVAS`: value, address, separator; `0` on padding rows), an entry
`(M, idx, sep)` (`entMIS`: the stream word, `g^cell`, the copy's separator; `0` past the seeds).

* **`PtrB`**: copy `t`'s read row `x` of cap read `k` reads a seeded cell of copy `t` (address `g^cell`, value the
  stream cell), over `C_main` of the pair (`⟨23, 18⟩ = PhB.LB`). **`hbus_viewP`**: `hbus_view`'s conclusion from `PtrB` and the cap reads' placement
  `CapInP` (what `capIn_of` gives from `capInB = true`).
* **`LookupRelB`**: every row (padding included) is one-hot at some entry `j`, and its triple is `j`'s.
  **`ptrB_of_lookup`** (`ptrB_of_cells`): `LookupRelB ⇒ PtrB`, by the separators (`g³ ≠ g⁵`, both nonzero, `0` on
  unseeded entries) and the layout (`hotReads_placed`: the read tables are disjoint). **`sum_rowVAS`**: a sum over
  the row space of a function of the rows' triples is the sum over the read tables of their rows.
* The candidate's polynomials (`E2`, characteristic two, `eqAtF` low bit first):
  - `chunkE q u i X = ẽ_i(u, X)`, `hotAcc q τ X = Σ_u eq(τ, u)·Π_i ẽ_i(u, X_i)` (chunk `i`'s coordinates
    `rChunk X i`), `mGamma q γ_h γ₂ X = M_γ(X)`, `hotTerm` (the wiring summand's index side, selector `selHi`);
  - `mirrorDef q τ X i = Σ_u eq(τ, u)·ẽ_i(u, X)·ẽ_i(u, 1 + X) + π₃(X)` (the mirror deficit, `mirror3 = π₃`);
  - **`RmB q τ acc`**: the wiring rounds' frame (every completion of the bound prefix has all four mirror deficits
    `0`); `readSumDef` (the read-sum deficit `Σ_u eq(τ, u)·(v + γ_h a + γ₂ s)(u) + Σ_j acc_q(τ, j)·M_γ(j)`).
* **`hot_link_poly`**: a candidate that fails `LookupRelB` has one nonzero polynomial of total degree `≤ 13` in the
  link group's draws `(τ, γ_h, γ₂)` vanishing wherever its frame `RmB q τ []` holds and its read-sum deficit is `0`:
  a row whose chunk is not one-hot gives the mirror deficit at a point `X₀` (degree `12` in `τ`, by the mirror
  lemma `mirrorPoly_eq_zero_iff` and the independence of `eq(τ, u)`); a one-hot row with a wrong triple gives the
  read-sum deficit (degree `13`). **`card_hot_link_le`**: the count, `≤ 13·|E2|^13` of the `|E2|^14` draws.
* **`rmB_step`**: a false frame becomes true at the next coordinate only on the roots of a nonzero polynomial of
  degree `≤ 2` (`sumcheckGSpecML`'s `hRm` at `N = 22`). `rmB_of_lookup`, `rmB_full`: the frame's completeness and
  its end.
* **`hot_nil`**: the hot term's cube sum over the 22 wiring variables is `ρ·Σ_j acc_q(τ, j)·M_γ(j)` (the selector
  keeps `y_hi = 0`). **`readSum_true`**: under `LookupRelB` the read-sum deficit is `0`;
  `readSumDef_eq`: its row form.
* Controls: `not_lookupRelB_zero` (the all-zero stack fails `LookupRelB`), `not_rmB_zero` (and its frame fails),
  `rmB_oneHotStack` (a stack whose pointer words are one-hot in each byte has its frame at every prefix).
-/

set_option autoImplicit false

namespace Lvm6.PhBTab

open Lvm LeanVM.Parameters Lvm.E2V Lvm6.Node.Mb Lvm6.NodeB Finset
open LeanVM.Protocol (Column)

attribute [local irreducible] seedBlocks6 capTaus6 capRegs6

/-! ## H2: the relation (`TGoodB`'s second conjunct; `hbus_view`'s premise) -/

/-- **`PtrB`: copy `t`'s read rows read copy `t`'s seeded cells.** For each copy `t < 2`, cap read `k` and row
`x < 2^τ_k`, some seed block `i` and offset `x' < 16` have: the row's address cell (copy `t`'s relocated address
word of `k`, plus `x`) holds `g^(sb + 16·seedBlocks6[i] + x')`, and its value cell holds copy `t`'s stream cell
`16·seedBlocks6[i] + x'` (at `stB t`, l34). Read on `C_main` of the pair at `⟨23, 18⟩` (`PhB.LB`). -/
def PtrB (q : Column 23 × Column 18) : Prop :=
  ∀ t < 2, ∀ k (hk : k < capTaus6.length), ∀ x < 2 ^ capTaus6[k],
    ∃ i, ∃ _ : i < seedBlocks6.length, ∃ x' < 2 ^ mbBlk6,
      Lvm6.Mb.comCellG ⟨23, 18⟩ q.1 q.2 false (relW t (alignW P6 capTaus6[k] (wa6 k)) + x) =
          FK.toBF64 (FK.x ^ (P6.sb + 2 ^ mbBlk6 * seedBlocks6[i] + 1 * x')) ∧
        Lvm6.Mb.comCellG ⟨23, 18⟩ q.1 q.2 false (relW t (alignW P6 capTaus6[k] (wv6 k)) + x) =
          Lvm6.Mb.comCellG ⟨23, 18⟩ q.1 q.2 false (stB t (2 ^ mbBlk6 * seedBlocks6[i] + x'))

/-- **The cap reads lie in the placed `com` region**: every deployed cap read's address and value blocks are inside
`[9·2^20, 9·2^20 + 15·2^16)` (l34: below the unreferenced half-block 15, which has no place), where copy `t`'s view is
the relocation `vB t`; and (C36) every seed block lies in the placed stream words (`16·seedBlocks6[i] + 15 <
69,632`); and (C36) the first and last word of every read block lie on placed pages in both copies (`comDead`
false). The conclusion of `capIn_of`, `seedIn_of` and `liveIn_of` at `capInB = true`. -/
def CapInP : Prop :=
  (∀ k (hk : k < capTaus6.length),
    (9 * 2 ^ 20 ≤ alignW P6 capTaus6[k] (wa6 k) ∧
      alignW P6 capTaus6[k] (wa6 k) + 2 ^ capTaus6[k] ≤ 9 * 2 ^ 20 + 15 * 2 ^ 16) ∧
    (9 * 2 ^ 20 ≤ alignW P6 capTaus6[k] (wv6 k) ∧
      alignW P6 capTaus6[k] (wv6 k) + 2 ^ capTaus6[k] ≤ 9 * 2 ^ 20 + 15 * 2 ^ 16)) ∧
  (∀ i (hi : i < seedBlocks6.length), seedBlocks6[i] < 4352) ∧
  ∀ k (hk : k < capTaus6.length), ∀ t < 2,
    (comDead t (alignW P6 capTaus6[k] (wa6 k) - 9 * 2 ^ 20) = false ∧
      comDead t (alignW P6 capTaus6[k] (wa6 k) - 9 * 2 ^ 20 + (2 ^ capTaus6[k] - 1)) = false) ∧
    (comDead t (alignW P6 capTaus6[k] (wv6 k) - 9 * 2 ^ 20) = false ∧
      comDead t (alignW P6 capTaus6[k] (wv6 k) - 9 * 2 ^ 20 + (2 ^ capTaus6[k] - 1)) = false)

/-- `C_main` of a B stack's pair is the stack below `2^23`. -/
theorem comCellG_pair (q : Lvm6.Stack) {w : ℕ} (hw : w < 2 ^ 23) :
    Lvm6.Mb.comCellG ⟨23, 18⟩ (Ty.colOf 23 q, Ty.colOf 18 fun _ ↦ 0).1 (Ty.colOf 23 q, Ty.colOf 18 fun _ ↦ 0).2
      false w = q w := by
  simp only [Lvm6.Mb.comCellG, Ty.colOf, Bool.false_eq_true, ↓reduceIte, hw, ↓reduceDIte, Vector.getElem_ofFn]

/-- A placed `com` word's relocation in copy `t`. -/
theorem relW_com (t : ℕ) {w : ℕ} (h1 : 9 * 2 ^ 20 ≤ w) (h2 : w < 9 * 2 ^ 20 + 15 * 2 ^ 16)
    (hd : comDead t (w - 9 * 2 ^ 20) = false) :
    relW t w = comB t (w - 9 * 2 ^ 20) := by
  rw [relW, vB_com t h1 (by omega) (by omega) hd, Option.getD_some]

/-- A multiple of `d ∣ 2^5` below `2^5` leaves room for `d` more. -/
theorem piece_add_lt {d r x : ℕ} (hd : d ∣ 2 ^ 5) (hr : d ∣ r) (hr' : r < 2 ^ 5) (hx : x < d) : r + x < 2 ^ 5 := by
  obtain ⟨u, rfl⟩ := hr
  obtain ⟨v, hv⟩ := hd
  have hu : u < v := by rw [hv] at hr'; exact Nat.lt_of_mul_lt_mul_left hr'
  have h3 : d * (u + 1) ≤ d * v := Nat.mul_le_mul_left d hu
  rw [Nat.mul_succ] at h3
  generalize d * u = a at *
  generalize d * v = b at *
  omega

/-- An aligned `com` block of copy `t`'s view (below half-block 15, `τ ≤ 5`) is the relocated block of the B stack. -/
theorem view_com_of {t : ℕ} (q : Lvm6.Stack) {a τ x : ℕ} (h1 : 9 * 2 ^ 20 ≤ a)
    (h2 : a + 2 ^ τ ≤ 9 * 2 ^ 20 + 15 * 2 ^ 16) (hal : 2 ^ τ ∣ a) (hτ : τ ≤ 5) (hx : x < 2 ^ τ)
    (hdead : comDead t (a - 9 * 2 ^ 20) = false) :
    viewB t q (a + x) = q (relW t a + x) := by
  have hd : 2 ^ τ ∣ 2 ^ 5 := Nat.pow_dvd_pow 2 hτ
  have hw : 2 ^ τ ∣ a - 9 * 2 ^ 20 := Nat.dvd_sub hal (hd.trans ⟨294912, by norm_num⟩)
  have hm : 2 ^ τ ∣ (a - 9 * 2 ^ 20) % 2 ^ 5 := (Nat.dvd_mod_iff hd).mpr hw
  have hlt : (a - 9 * 2 ^ 20) % 2 ^ 5 + x < 2 ^ 5 := piece_add_lt hd hm (Nat.mod_lt _ (by norm_num)) hx
  have hp : 0 < 2 ^ τ := by positivity
  generalize 2 ^ τ = d at h2 hx hp
  have hdx : comDead t (a + x - 9 * 2 ^ 20) = false := by
    have e : (a + x - 9 * 2 ^ 20) / 2 ^ 5 = (a - 9 * 2 ^ 20) / 2 ^ 5 := by omega
    unfold comDead at hdead ⊢
    rw [e]; exact hdead
  rw [relW_com t h1 (by omega) hdead, ← comB_add t hlt,
    viewB_of_vB q (vB_com t (by omega) (by omega) (by omega) hdx)]
  exact congrArg q (congrArg (comB t) (by omega))

/-- C29: an aligned `2^6`-word `com` block of `hotBlocksB` (below half-block 15) of copy `t`'s view is the relocated
block of the B stack. -/
theorem view_com_of6 {t : ℕ} (q : Lvm6.Stack) {a x : ℕ} (h1 : 9 * 2 ^ 20 ≤ a)
    (h2 : a + 2 ^ 6 ≤ 9 * 2 ^ 20 + 15 * 2 ^ 16) (hal : 2 ^ 6 ∣ a) (hh : (a - 9 * 2 ^ 20) / 2 ^ 6 ∈ hotBlocksB)
    (hx : x < 2 ^ 6) (hd0 : comDead t (a - 9 * 2 ^ 20) = false)
    (hd1 : comDead t (a - 9 * 2 ^ 20 + (2 ^ 6 - 1)) = false) : viewB t q (a + x) = q (relW t a + x) := by
  have hlt : (a - 9 * 2 ^ 20) % 2 ^ 6 + x < 2 ^ 6 := by omega
  have hdx : comDead t (a + x - 9 * 2 ^ 20) = false := by
    rcases Nat.lt_or_ge x 32 with hx32 | hx32
    · have e : (a + x - 9 * 2 ^ 20) / 2 ^ 5 = (a - 9 * 2 ^ 20) / 2 ^ 5 := by omega
      unfold comDead at hd0 ⊢
      rw [e]; exact hd0
    · have e : (a + x - 9 * 2 ^ 20) / 2 ^ 5 = (a - 9 * 2 ^ 20 + (2 ^ 6 - 1)) / 2 ^ 5 := by omega
      unfold comDead at hd1 ⊢
      rw [e]; exact hd1
  rw [relW_com t h1 (by omega) hd0, ← comB_add6 t hh hlt,
    viewB_of_vB q (vB_com t (by omega) (by omega) (by omega) hdx)]
  exact congrArg q (congrArg (comB t) (by omega))

/-- **`hbus_view` from `PtrB`**: the per-copy read→seed fact on `toPair (viewB t q)` at the P17 placements
(`readdOk_of_chk6`'s `hbus` at `mbPar6 layQ6`), from `PtrB` of the B stack's pair and the cap reads' placement. -/
theorem hbus_viewP (hG : CapInP) {t : ℕ} (ht : t < 2) (q : Lvm6.Stack)
    (hP : PtrB (Ty.colOf 23 q, Ty.colOf 18 fun _ ↦ 0)) :
    ∀ k (hk : k < capTaus6.length), ∀ x < 2 ^ capTaus6[k],
      ∃ i, ∃ hi : i < seedBlocks6.length, ∃ x' < 2 ^ mbBlk6,
        Ty.TInst6.comCell Ty.L6 (Ty.toPair (viewB t q)).1 (Ty.toPair (viewB t q)).2 false
            (alignW P6 capTaus6[k] (wa6 k) + x) =
          FK.toBF64 (FK.x ^ (P6.sb + 2 ^ mbBlk6 * seedBlocks6[i] + 1 * x')) ∧
        Ty.TInst6.comCell Ty.L6 (Ty.toPair (viewB t q)).1 (Ty.toPair (viewB t q)).2 false
            (alignW P6 capTaus6[k] (wv6 k) + x) =
          Ty.TInst6.comCell Ty.L6 (Ty.toPair (viewB t q)).1 (Ty.toPair (viewB t q)).2 false
            (QD.streamIdx (2 ^ mbBlk6 * seedBlocks6[i]) + x') := by
  intro k hk x hx
  obtain ⟨⟨ha1, ha2⟩, ⟨hv1, hv2⟩⟩ := hG.1 k hk
  obtain ⟨i, hi, x', hx', h1, h2⟩ := hP t ht k hk x hx
  have hq := hG.2.1 i hi
  obtain ⟨⟨hda0, hda1⟩, ⟨hdv0, hdv1⟩⟩ := hG.2.2 k hk t ht
  refine ⟨i, hi, x', hx', ?_⟩
  have hτ6 : capTaus6[k] ≤ 6 := mbStatic6.τle _ (List.getElem_mem hk)
  have hala := (alignW_ok P6 (hτ6.trans (by decide)) (wa6 k)).1
  have halv := (alignW_ok P6 (hτ6.trans (by decide)) (wv6 k)).1
  -- C29: a height-6 read is a block of `hotBlocksB`; lower reads lie inside one 32-word page
  have ea : viewB t q (alignW P6 capTaus6[k] (wa6 k) + x) = q (relW t (alignW P6 capTaus6[k] (wa6 k)) + x) := by
    rcases Nat.lt_or_ge capTaus6[k] 6 with h5 | h6
    · exact view_com_of (t := t) q ha1 ha2 hala (by omega) hx hda0
    · have e6 : capTaus6[k] = 6 := by omega
      have hh := (hot_of_read hk e6).1
      rw [e6] at ha1 ha2 hala hx hda0 hda1 ⊢
      exact view_com_of6 (t := t) q ha1 ha2 hala hh hx hda0 hda1
  have ev : viewB t q (alignW P6 capTaus6[k] (wv6 k) + x) = q (relW t (alignW P6 capTaus6[k] (wv6 k)) + x) := by
    rcases Nat.lt_or_ge capTaus6[k] 6 with h5 | h6
    · exact view_com_of (t := t) q hv1 hv2 halv (by omega) hx hdv0
    · have e6 : capTaus6[k] = 6 := by omega
      have hh := (hot_of_read hk e6).2
      rw [e6] at hv1 hv2 halv hx hdv0 hdv1 ⊢
      exact view_com_of6 (t := t) q hv1 hv2 halv hh hx hdv0 hdv1
  have ra := relW_fit (y := alignW P6 capTaus6[k] (wa6 k)) ht hτ6
  have rv := relW_fit (y := alignW P6 capTaus6[k] (wv6 k)) ht hτ6
  have hs' : 2 ^ mbBlk6 * seedBlocks6[i] + x' < 69632 := by simp only [mbBlk6] at hx' ⊢; omega
  have est : viewB t q (QD.streamIdx (2 ^ mbBlk6 * seedBlocks6[i]) + x') =
      q (stB t (2 ^ mbBlk6 * seedBlocks6[i] + x')) := by
    rw [show QD.streamIdx (2 ^ mbBlk6 * seedBlocks6[i]) + x' = QD.streamIdx (2 ^ mbBlk6 * seedBlocks6[i] + x') by
      simp only [QD.streamIdx]; omega]
    exact viewB_of_vB q (vB_stream t (Or.inl hs'))
  have hst := stB_lt ht (show 2 ^ mbBlk6 * seedBlocks6[i] + x' < 2 ^ 18 by omega)
  generalize capTaus6[k] = τ at ha1 ha2 hv1 hv2 hx h1 h2 ea ev ra rv ⊢
  generalize alignW P6 τ (wa6 k) = a at ha1 ha2 h1 ea ra ⊢
  generalize alignW P6 τ (wv6 k) = v at hv1 hv2 h2 ev rv ⊢
  generalize relW t a = ra' at h1 ea ra
  generalize relW t v = rv' at h2 ev rv
  generalize stB t (2 ^ mbBlk6 * seedBlocks6[i] + x') = sw at h2 est hst
  generalize 2 ^ mbBlk6 * seedBlocks6[i] = b at h1 hs' est ⊢
  generalize 2 ^ τ = d at ha2 hv2 hx ra rv
  have hS : QD.streamIdx b + x' < 2 ^ 24 := by simp only [QD.streamIdx, QD.recSlot]; omega
  rw [comCellG_pair q (by omega)] at h1
  rw [comCellG_pair q (by omega), comCellG_pair q (by omega)] at h2
  refine ⟨?_, ?_⟩
  · rw [Lvm6.Node.Asm.comCell_main6 _ (by omega), ea, h1]
  · rw [Lvm6.Node.Asm.comCell_main6 _ (by omega), ev, h2, Lvm6.Node.Asm.comCell_main6 _ hS, est]

/-! ## H3: what the lookup proves (all `2^12` rows, padding included) -/

/-- Chunk `i` of row `u`'s pointer word: bit `8i + v` of the stack word `q (ptrBase + u)`, as a field value
(`v < 8`; one-hot for an honest pointer). -/
def chunk (q : Lvm6.Stack) (u i : ℕ) : ℕ → E2 := fun v ↦ Lvm6.bitE (q (ptrBase + u)) (8 * i + v)

/-- A row's `(v, a, s)`: the value and address cells of the read table holding row `u` (its first one in
`hotReads`), as field values, and the table's separator; `(0, 0, 0)` on a row of no table (padding). -/
def rowVAS (q : Lvm6.Stack) (u : ℕ) : E2 × E2 × E2 :=
  match hotReads.find? (fun r ↦ decide (r.u0 ≤ u ∧ u < r.u0 + 2 ^ r.τ)) with
  | some r => (algebraMap K E2 (q (r.val + (u - r.u0))), algebraMap K E2 (q (r.addr + (u - r.u0))),
      Lvm6.Mb.kG r.sep)
  | none => (0, 0, 0)

/-- An entry's `(M, idx, sep)`: on a seeded entry, its stream cell as a field value, its address `g^cell` and its
copy's separator; `(0, 0, 0)` past the seeds. -/
def entMIS (q : Lvm6.Stack) (j : ℕ) : E2 × E2 × E2 :=
  match entryWord j with
  | some w => (algebraMap K E2 (q w), Lvm6.Mb.kG (idxOf j), Lvm6.Mb.kG (sepE j))
  | none => (0, 0, 0)

/-- Chunk `i` of the entry index `j`: its bits `3i … 3i+2`. -/
def chunkOf (j i : ℕ) : ℕ := j / 2 ^ (hotChunk * i) % 2 ^ hotChunk

/-- **The lookup relation**: every row `u < 2^12` (padding included) has its four chunks one-hot at the chunks of
some entry `j < 2^12`, and its triple `(v, a, s)` is that entry's `(M, idx, sep)`. -/
def LookupRelB (q : Lvm6.Stack) : Prop :=
  ∀ u < 2 ^ hotM, ∃ j < 2 ^ hotW,
    (∀ i < hotD, ∀ v < 2 ^ hotChunk, chunk q u i v = if v = chunkOf j i then 1 else 0) ∧ rowVAS q u = entMIS q j

/-! ### The layout facts `ptrB_of_lookup` uses -/

/-- In a list whose elements are pairwise related by `R`, and where no two `R`-related elements both satisfy `p`,
`find? p` returns any element that satisfies `p`. -/
theorem find?_eq_of_pairwise {α : Type} {R : α → α → Prop} {p : α → Bool}
    (hd : ∀ a b, R a b → p a = true → p b = true → False) :
    ∀ {l : List α} {r : α}, l.Pairwise R → r ∈ l → p r = true → l.find? p = some r
  | [], _, _, hr, _ => absurd hr List.not_mem_nil
  | a :: l, r, hl, hr, hp => by
    rw [List.pairwise_cons] at hl
    by_cases ha : p a = true
    · rw [List.find?_cons_of_pos ha]
      rcases List.mem_cons.mp hr with rfl | hr'
      · rfl
      · exact (hd a r (hl.1 r hr') ha hp).elim
    · rw [List.find?_cons_of_neg ha]
      rcases List.mem_cons.mp hr with rfl | hr'
      · exact absurd hp ha
      · exact find?_eq_of_pairwise hd hl.2 hr' hp

/-- Each cap read in the order `ks` gets a placed table of its copy and height. -/
theorem mem_placeReads (t : ℕ) : ∀ (ks : List ℕ) (u : ℕ) {k : ℕ}, k ∈ ks →
    ∃ r ∈ placeReads t ks u, r.k = k ∧ r.t = t ∧ r.τ = capTaus6.getD k 0
  | [], _, _, h => absurd h List.not_mem_nil
  | k' :: ks, u, k, h => by
    rcases List.mem_cons.mp h with rfl | h'
    · exact ⟨_, List.mem_cons_self .., rfl, rfl, rfl⟩
    · obtain ⟨r, hr, h1⟩ := mem_placeReads t ks _ h'
      exact ⟨r, List.mem_cons_of_mem _ hr, h1⟩

/-- **Each copy's cap read has its read table** among the lookup's. -/
theorem exists_hotRead {t : ℕ} (ht : t < 2) {k : ℕ} (hk : k < capTaus6.length) :
    ∃ r ∈ hotReads, r.k = k ∧ r.t = t ∧ r.τ = capTaus6[k] := by
  have hko : k ∈ readOrder := readOrder_perm.mem_iff.mpr (List.mem_range.mpr hk)
  obtain ⟨r, hr, h1, h2, h3⟩ := mem_placeReads t readOrder 0 hko
  refine ⟨r, ?_, h1, h2, by rw [h3, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]⟩
  rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
  · exact List.mem_append_left _ hr
  · exact List.mem_append_right _ hr

/-- A read table's rows lie below `2^12`. -/
theorem hotRead_lt {r : HotRead} (hr : r ∈ hotReads) (ht : r.t < 2) {x : ℕ} (hx : x < 2 ^ r.τ) :
    r.u0 + x < 2 ^ hotM := by
  have h := List.all_eq_true.mp hotReads_placed.1 r hr
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  have : (r.t + 1) * 2 ^ copyLog ≤ 2 ^ hotM := by
    simp only [copyLog, hotM]; omega
  omega

/-- **A read table's row reads its table's cells** (the tables are disjoint, so the first table holding the row is
this one). -/
theorem rowVAS_read (q : Lvm6.Stack) {r : HotRead} (hr : r ∈ hotReads) {x : ℕ} (hx : x < 2 ^ r.τ) :
    rowVAS q (r.u0 + x) =
      (algebraMap K E2 (q (r.val + x)), algebraMap K E2 (q (r.addr + x)), Lvm6.Mb.kG r.sep) := by
  have hf : hotReads.find? (fun r' ↦ decide (r'.u0 ≤ r.u0 + x ∧ r.u0 + x < r'.u0 + 2 ^ r'.τ)) = some r := by
    refine find?_eq_of_pairwise (R := fun a b ↦ a.u0 + 2 ^ a.τ ≤ b.u0) (fun a b hab ha hb ↦ ?_)
      hotReads_placed.2 hr (by simp only [decide_eq_true_eq]; omega)
    simp only [decide_eq_true_eq] at ha hb
    omega
  rw [rowVAS, hf]; dsimp only; rw [Nat.add_sub_cancel_left]

/-- In a list where no two `R`-related elements both satisfy `p`, the sum of `h` over the elements satisfying `p` is
`h` of the first one (`0` if none). -/
theorem sum_ite_eq_find? {α : Type} {R : α → α → Prop} {p : α → Bool} (h : α → E2)
    (hd : ∀ a b, R a b → p a = true → p b = true → False) :
    ∀ {l : List α}, l.Pairwise R → (l.map fun r ↦ if p r = true then h r else 0).sum = (l.find? p).elim 0 h
  | [], _ => rfl
  | a :: l, hl => by
    rw [List.pairwise_cons] at hl
    rw [List.map_cons, List.sum_cons]
    by_cases ha : p a = true
    · rw [List.find?_cons_of_pos ha, ite_eq_left ha, Option.elim_some]
      refine add_eq_left.mpr (List.sum_eq_zero fun x hx ↦ ?_)
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
      exact ite_eq_right fun hpb ↦ hd a b (hl.1 b hb) ha hpb
    · rw [List.find?_cons_of_neg ha, ite_eq_right ha, zero_add, sum_ite_eq_find? h hd hl.2]

/-- A Finset sum commutes with a list sum. -/
theorem sum_list_map_comm {α : Type} (l : List α) (s : Finset ℕ) (F : ℕ → α → E2) :
    ∑ u ∈ s, (l.map (F u)).sum = (l.map fun r ↦ ∑ u ∈ s, F u r).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, sum_add_distrib, ih]

/-- A read table's rows, as a sum over the row space. -/
theorem sum_rows_table {r : HotRead} (hr : r ∈ hotReads) (ht : r.t < 2) (F : ℕ → E2) :
    ∑ u ∈ range (2 ^ hotM), (if decide (r.u0 ≤ u ∧ u < r.u0 + 2 ^ r.τ) = true then F (u - r.u0) else 0) =
      ∑ x ∈ range (2 ^ r.τ), F x := by
  have hsub : (range (2 ^ r.τ)).image (r.u0 + ·) ⊆ range (2 ^ hotM) := fun u hu ↦ by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    exact mem_range.mpr (hotRead_lt hr ht (mem_range.mp hx))
  rw [← sum_subset hsub fun u _ hu ↦ ite_eq_right fun hI ↦ hu (mem_image.mpr ⟨u - r.u0, mem_range.mpr (by
      simp only [decide_eq_true_eq] at hI; omega), by simp only [decide_eq_true_eq] at hI; omega⟩),
    sum_image fun x _ y _ h ↦ by simpa using h]
  exact sum_congr rfl fun x hx ↦ by
    rw [ite_eq_left (by simp only [decide_eq_true_eq]; have := mem_range.mp hx; omega), Nat.add_sub_cancel_left]

/-- Every read table is of copy `0` or `1`. -/
theorem hotRead_t_lt {r : HotRead} (hr : r ∈ hotReads) : r.t < 2 := by
  have key : ∀ (t : ℕ) (ks : List ℕ) (u : ℕ), ∀ r ∈ placeReads t ks u, r.t = t := by
    intro t ks
    induction ks with
    | nil => intro u r hr; simp [placeReads] at hr
    | cons k ks ih =>
      intro u r hr
      rcases List.mem_cons.mp hr with rfl | hr'
      · rfl
      · exact ih _ r hr'
  rcases List.mem_append.mp hr with h | h
  · rw [key 0 _ _ r h]; decide
  · rw [key 1 _ _ r h]; decide

/-- **The rows' sum by read tables**: a weighted sum of a function of the rows' triples over the row space is the sum
over the read tables of their rows' terms (the tables are disjoint, and rows of no table have the triple
`(0, 0, 0)`, where `g` vanishes). -/
theorem sum_rowVAS (q : Lvm6.Stack) (f : ℕ → E2) (g : E2 × E2 × E2 → E2) (hg : g (0, 0, 0) = 0) :
    ∑ u ∈ range (2 ^ hotM), f u * g (rowVAS q u) =
      (hotReads.map fun r ↦ ∑ x ∈ range (2 ^ r.τ), f (r.u0 + x) *
        g (algebraMap K E2 (q (r.val + x)), algebraMap K E2 (q (r.addr + x)), Lvm6.Mb.kG r.sep)).sum := by
  set G : HotRead → ℕ → E2 := fun r x ↦ f (r.u0 + x) *
    g (algebraMap K E2 (q (r.val + x)), algebraMap K E2 (q (r.addr + x)), Lvm6.Mb.kG r.sep) with hG
  have hrow : ∀ u, f u * g (rowVAS q u) = (hotReads.map fun r ↦
      if decide (r.u0 ≤ u ∧ u < r.u0 + 2 ^ r.τ) = true then G r (u - r.u0) else 0).sum := fun u ↦ by
    rw [sum_ite_eq_find? (R := fun a b ↦ a.u0 + 2 ^ a.τ ≤ b.u0) (fun r ↦ G r (u - r.u0))
      (fun a b hab ha hb ↦ by simp only [decide_eq_true_eq] at ha hb; omega) hotReads_placed.2]
    rw [rowVAS]
    split
    · rename_i r hf
      rw [hf, Option.elim_some]
      have hI := List.find?_some hf
      simp only [decide_eq_true_eq] at hI
      rw [hG]; dsimp only; rw [Nat.add_sub_cancel' hI.1]
    · rename_i hf
      rw [hf, Option.elim_none, hg, mul_zero]
  rw [sum_congr rfl fun u _ ↦ hrow u, sum_list_map_comm]
  exact congrArg List.sum (List.map_congr_left fun r hr ↦ sum_rows_table hr (hotRead_t_lt hr) (G r))

/-! ### The separators -/

theorem kG_injective : Function.Injective Lvm6.Mb.kG := fun a b h ↦ by
  rw [Lvm6.Mb.kG_eq, Lvm6.Mb.kG_eq] at h
  exact FK.toBF64_injective ((algebraMap K E2).injective h)

/-- The separators are nonzero. -/
theorem sepOf_ne_zero (t : ℕ) : sepOf t ≠ 0 := by
  unfold sepOf; split <;> decide

/-- The two copies' separators differ (`g³ ≠ g⁵`). -/
theorem sepOf_inj {t t' : ℕ} (ht : t < 2) (ht' : t' < 2) (h : sepOf t = sepOf t') : t = t' := by
  rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl <;> rcases (by omega : t' = 0 ∨ t' = 1) with rfl | rfl <;>
    first | rfl | exact absurd h (by decide)

/-- **`LookupRelB ⇒ PtrB`**, for any pair whose `C_main` is the stack below `2^23`. A copy-`t` read row's
separator `sepOf t` is nonzero, so its entry is seeded, and of copy `t` (`g³ ≠ g⁵`); the entry's address and value
are then the seed cell's. -/
theorem ptrB_of_cells (Q : Lvm6.Stack) (p : Column 23 × Column 18)
    (hp : ∀ w < 2 ^ 23, Lvm6.Mb.comCellG ⟨23, 18⟩ p.1 p.2 false w = Q w) (h : LookupRelB Q) : PtrB p := by
  intro t ht k hk x hx
  obtain ⟨r, hr, hrk, hrt, hrτ⟩ := exists_hotRead ht hk
  have hxr : x < 2 ^ r.τ := hrτ ▸ hx
  obtain ⟨j, hj, -, hvas⟩ := h _ (hotRead_lt hr (hrt ▸ ht) hxr)
  rw [rowVAS_read Q hr hxr] at hvas
  have hτ6 : capTaus6[k] ≤ 6 := mbStatic6.τle _ (List.getElem_mem hk)
  have hal : ∀ w, relW t (alignW P6 capTaus6[k] w) + 2 ^ capTaus6[k] ≤ 2 ^ 23 := fun w ↦ relW_fit ht hτ6
  have hadd : r.addr = relW t (alignW P6 capTaus6[k] (wa6 k)) := by rw [HotRead.addr, hrt, hrτ, hrk]
  have hval : r.val = relW t (alignW P6 capTaus6[k] (wv6 k)) := by rw [HotRead.val, hrt, hrτ, hrk]
  have hsep : r.sep = sepOf t := by rw [HotRead.sep, hrt]
  rw [hadd, hval, hsep] at hvas
  unfold entMIS at hvas
  have hc : j / 2 ^ copyLog < 2 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]; simpa [hotW, copyLog] using hj
  cases hw : entryWord j with
  | none =>
    rw [hw] at hvas
    exact absurd (kG_injective ((Prod.mk.inj (Prod.mk.inj hvas).2).2.trans Lvm6.Ty.kG_zero.symm)) (sepOf_ne_zero t)
  | some w =>
    rw [hw] at hvas
    simp only [Prod.mk.injEq] at hvas
    obtain ⟨hv, ha, hs⟩ := hvas
    have hsome : (entryWord j).isSome := by rw [hw]; rfl
    rw [sepE, ite_eq_left hsome] at hs
    have htj : t = j / 2 ^ copyLog := sepOf_inj ht hc (kG_injective hs)
    have hblk : j % 2 ^ copyLog / 2 ^ mbBlk6 < seedBlocks6.length :=
      Nat.div_lt_of_lt_mul ((entryWord_isSome hj).mp hsome)
    have hwv : w = stB t (2 ^ mbBlk6 * seedBlocks6[j % 2 ^ copyLog / 2 ^ mbBlk6] + j % 2 ^ mbBlk6) := by
      simp only [entryWord] at hw; rw [ite_eq_left ⟨hc, hblk⟩] at hw
      rw [← Option.some.inj hw, htj, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hblk, Option.getD_some]
    rw [idxOf, ite_eq_left hsome] at ha
    refine ⟨j % 2 ^ copyLog / 2 ^ mbBlk6, hblk, j % 2 ^ mbBlk6, Nat.mod_lt _ (by positivity), ?_, ?_⟩
    · rw [hp _ (by have := hal (wa6 k); omega), one_mul]
      rw [Lvm6.Mb.kG_eq] at ha
      rw [(algebraMap K E2).injective ha, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hblk, Option.getD_some]
    · have hq := mbStatic6.seedLt _ (List.getElem_mem hblk)
      have hx' := Nat.mod_lt j (show 0 < 2 ^ mbBlk6 by positivity)
      have hsl := stB_lt (t := t) (n := 2 ^ mbBlk6 * seedBlocks6[j % 2 ^ copyLog / 2 ^ mbBlk6] + j % 2 ^ mbBlk6) ht
        (by simp only [mbBlk6] at hx' hq ⊢; omega)
      rw [hp _ (by have := hal (wv6 k); omega), hp _ hsl, (algebraMap K E2).injective hv, hwv]

/-- **`LookupRelB ⇒ PtrB`** on a B stack's pair (`toPairB q`). -/
theorem ptrB_of_lookup (q : Lvm6.Stack) (h : LookupRelB q) : PtrB (Ty.colOf 23 q, Ty.colOf 18 fun _ ↦ 0) :=
  ptrB_of_cells q _ (fun _ hw ↦ comCellG_pair q hw) h

/-! ## H7: the candidate's polynomials -/

/-- Chunk `i`'s coordinates of an index point: coordinates `3i … 3i+2`. -/
def rChunk {α : Type} (rj : List α) (i : ℕ) : List α := (rj.drop (hotChunk * i)).take hotChunk

/-- `π₃(X) = Π_h X_h·(1 + X_h)`, the mirror term of a chunk's point (Hotwire's `mirror`). -/
def mirror3 (X : List E2) : E2 := (X.map fun z ↦ z * (1 + z)).prod

/-- The selector of the wiring point's coordinates past the index's `12`: `Π_{h ≥ 12}(1 + y_h)`, which is `1` at
`y_hi = 0` and `0` elsewhere on the cube (characteristic two). -/
def selHi (y : List E2) : E2 := ((y.drop hotW).map (1 + ·)).prod

/-- `ẽ_i(u, X)`: chunk `i` of row `u`'s pointer word read at a chunk's point `X` (its multilinear extension,
`Σ_{v < 8} eq(X, v)·chunk_v`). -/
def chunkE (q : Lvm6.Stack) (u i : ℕ) (X : List E2) : E2 :=
  ∑ v ∈ range (2 ^ hotChunk), eqAtF X v * chunk q u i v

/-- **A candidate's access** at an index point `X`: `acc_q(τ, X) = Σ_u eq(τ, u)·Π_i ẽ_i(u, X_i)`, the rows'
pointers read at `X` with the row weights `eq(τ, u)`. At a cube point `j` of a one-hot candidate it is the weight
of the rows that point at `j`. -/
def hotAcc (q : Lvm6.Stack) (τ X : List E2) : E2 :=
  ∑ u ∈ range (2 ^ hotM), eqAtF τ u * ∏ i ∈ range hotD, chunkE q u i (rChunk X i)

/-- **Chunk `i`'s mirror deficit** at a chunk's point `X`: `Σ_u eq(τ, u)·ẽ_i(u, X)·ẽ_i(u, 1 + X) + π₃(X)`. For
`|τ| = 12` it is `Σ_u eq(τ, u)·mirrorCert(X, chunk_i(u))` (`mirrorDef_eq_sum`), so `0` for every `X` when every row's
chunk `i` is one-hot, and a nonzero polynomial in `(τ, X)` otherwise (the mirror lemma). -/
def mirrorDef (q : Lvm6.Stack) (τ X : List E2) (i : ℕ) : E2 :=
  ∑ u ∈ range (2 ^ hotM), eqAtF τ u * (chunkE q u i X * chunkE q u i (X.map (1 + ·))) + mirror3 X

/-- **The wiring rounds' frame**: with the prefix `acc` of the wiring point bound, every completion to the 22
wiring coordinates has all four chunks' mirror deficits `0` at its index coordinates (vacuous past 22). -/
def RmB (q : Lvm6.Stack) (τ acc : List E2) : Prop :=
  ∀ rest : List E2, (acc ++ rest).length = Lvm.Typed.yVars + 1 → ∀ i < hotD,
    mirrorDef q τ (rChunk (acc ++ rest) i) i = 0

/-- An entry's batched triple `M + γ_h·idx + γ₂·sep`. -/
def entGamma (q : Lvm6.Stack) (γh γ2 : E2) (j : ℕ) : E2 :=
  (entMIS q j).1 + γh * (entMIS q j).2.1 + γ2 * (entMIS q j).2.2

/-- A row's batched triple `v + γ_h·a + γ₂·s`. -/
def rowGamma (q : Lvm6.Stack) (γh γ2 : E2) (u : ℕ) : E2 :=
  (rowVAS q u).1 + γh * (rowVAS q u).2.1 + γ2 * (rowVAS q u).2.2

/-- `M_γ(X) = M(X) + γ_h·idx(X) + γ₂·sep(X)` of a candidate: the entries' batched triples at an index point. -/
def mGamma (q : Lvm6.Stack) (γh γ2 : E2) (X : List E2) : E2 :=
  ∑ j ∈ range (2 ^ hotW), eqAtF X j * entGamma q γh γ2 j

/-- **The hot term of the wiring summand** at a wiring point `y` (22 coordinates):
`ρ·sel(y)·acc_q(τ, y_lo)·M_γ(y_lo)`, `y_lo` the first 12. -/
def hotTerm (q : Lvm6.Stack) (τ : List E2) (γh γ2 ρ : E2) (y : List E2) : E2 :=
  ρ * selHi y * hotAcc q τ (y.take hotW) * mGamma q γh γ2 (y.take hotW)

/-- **The read-sum deficit**: `Σ_u eq(τ, u)·(v + γ_h a + γ₂ s)(u) + Σ_j acc_q(τ, j)·M_γ(j)` (`+` is `−`): the read
sum minus the index side's sum over the entries' cube. `0` under `LookupRelB` (`readSum_true`). -/
def readSumDef (q : Lvm6.Stack) (τ : List E2) (γh γ2 : E2) : E2 :=
  ∑ u ∈ range (2 ^ hotM), eqAtF τ u * rowGamma q γh γ2 u +
    ∑ j ∈ range (2 ^ hotW), hotAcc q τ (bitsF j hotW) * mGamma q γh γ2 (bitsF j hotW)

/-! ### Cube points -/

theorem bitsF_mod : ∀ (z m : ℕ), (bitsF (z % 2 ^ m) m : List E2) = bitsF z m
  | _, 0 => rfl
  | z, m + 1 => by
    rw [bitsF, bitsF, pow_succ, mul_comm (2 ^ m) 2, Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self,
      bitsF_mod (z / 2) m]

/-- A cube point's chunk `i` is the cube point of the index's chunk `i`. -/
theorem rChunk_bitsF (j : ℕ) {i : ℕ} (hi : i < hotD) :
    rChunk (bitsF j hotW : List E2) i = bitsF (chunkOf j i) hotChunk := by
  rw [rChunk, Lvm6.Mb.bitsF_drop j hotW _ (by simp only [hotChunk, hotD, hotW] at hi ⊢; omega),
    Lvm6.Mb.bitsF_take _ _ _ (by simp only [hotChunk, hotD, hotW] at hi ⊢; omega), chunkOf, bitsF_mod]

theorem chunkOf_lt (j i : ℕ) : chunkOf j i < 2 ^ hotChunk := Nat.mod_lt _ (by positivity)

/-- A chunk read at a cube point is its value there. -/
theorem chunkE_bitsF (q : Lvm6.Stack) (u i : ℕ) {c : ℕ} (hc : c < 2 ^ hotChunk) :
    chunkE q u i (bitsF c hotChunk) = chunk q u i c :=
  sum_eqAtF_bitsF hc _

/-- `M_γ` at a cube point is the entry's batched triple. -/
theorem mGamma_bitsF (q : Lvm6.Stack) (γh γ2 : E2) {j : ℕ} (hj : j < 2 ^ hotW) :
    mGamma q γh γ2 (bitsF j hotW) = entGamma q γh γ2 j :=
  sum_eqAtF_bitsF hj _

/-- An index below `2^12` is determined by its four chunks. -/
theorem chunkOf_inj {j j' : ℕ} (hj : j < 2 ^ hotW) (hj' : j' < 2 ^ hotW)
    (h : ∀ i < hotD, chunkOf j i = chunkOf j' i) : j = j' := by
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  simp only [chunkOf, hotChunk, hotW] at h0 h1 h2 h3 hj hj'
  norm_num at h0 h1 h2 h3 hj hj'
  omega

/-- Four one-hot chunks name an entry: the index whose chunks are their hot values. -/
theorem exists_ptr_of_oneHot (e : ℕ → ℕ → E2)
    (h : ∀ i < hotD, ∃ σ < 2 ^ hotChunk, LeanVM.Protocol.Hotwire.OneHot hotChunk (e i) σ) :
    ∃ j < 2 ^ hotW, ∀ i < hotD, ∀ v < 2 ^ hotChunk, e i v = if v = chunkOf j i then 1 else 0 := by
  choose! σ hσ he using h
  have b : ∀ i < hotD, σ i < 8 := hσ
  have h0 := b 0 (by decide)
  have h1 := b 1 (by decide)
  have h2 := b 2 (by decide)
  have h3 := b 3 (by decide)
  refine ⟨σ 0 + 8 * σ 1 + 64 * σ 2 + 512 * σ 3, by simp only [hotW]; omega, fun i hi ↦ ?_⟩
  have hc : chunkOf (σ 0 + 8 * σ 1 + 64 * σ 2 + 512 * σ 3) i = σ i := by
    simp only [hotD] at hi
    interval_cases i <;> simp only [chunkOf, hotChunk] <;> omega
  rw [hc]
  exact he i hi

/-- **A one-hot row's pointer read at a cube point** is the indicator of its entry. -/
theorem prod_chunkE_oneHot (q : Lvm6.Stack) {u j0 : ℕ} (hj0 : j0 < 2 ^ hotW)
    (hoh : ∀ i < hotD, ∀ v < 2 ^ hotChunk, chunk q u i v = if v = chunkOf j0 i then 1 else 0)
    {j : ℕ} (hj : j < 2 ^ hotW) :
    ∏ i ∈ range hotD, chunkE q u i (rChunk (bitsF j hotW) i) = if j = j0 then 1 else 0 := by
  have e : ∀ i ∈ range hotD, chunkE q u i (rChunk (bitsF j hotW) i) =
      if chunkOf j i = chunkOf j0 i then 1 else 0 := fun i hi ↦ by
    rw [rChunk_bitsF j (mem_range.mp hi), chunkE_bitsF q u i (chunkOf_lt j i),
      hoh i (mem_range.mp hi) _ (chunkOf_lt j i)]
  rw [prod_congr rfl e]
  by_cases hjj : j = j0
  · subst hjj; simp
  · rw [ite_eq_right hjj]
    obtain ⟨i, hi, hne⟩ : ∃ i < hotD, chunkOf j i ≠ chunkOf j0 i := by
      by_contra hc; push Not at hc; exact hjj (chunkOf_inj hj hj0 hc)
    exact prod_eq_zero (mem_range.mpr hi) (ite_eq_right hne)

/-- A one-hot row's pointer, read on the cube against `f`, picks `f` at its entry. -/
theorem sum_prod_chunkE_oneHot (q : Lvm6.Stack) {u j0 : ℕ} (hj0 : j0 < 2 ^ hotW)
    (hoh : ∀ i < hotD, ∀ v < 2 ^ hotChunk, chunk q u i v = if v = chunkOf j0 i then 1 else 0) (f : ℕ → E2) :
    ∑ j ∈ range (2 ^ hotW), (∏ i ∈ range hotD, chunkE q u i (rChunk (bitsF j hotW) i)) * f j = f j0 := by
  rw [sum_congr rfl fun j hj ↦ by rw [prod_chunkE_oneHot q hj0 hoh (mem_range.mp hj)]]
  simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_range, hj0, ↓reduceIte]

/-! ### The read-sum deficit -/

/-- **The read-sum deficit row by row**: `Σ_u eq(τ, u)·(row_γ(u) + Σ_j [u's pointer read at j]·M_γ(j))`. -/
theorem readSumDef_eq (q : Lvm6.Stack) (τ : List E2) (γh γ2 : E2) :
    readSumDef q τ γh γ2 = ∑ u ∈ range (2 ^ hotM), eqAtF τ u * (rowGamma q γh γ2 u +
      ∑ j ∈ range (2 ^ hotW), (∏ i ∈ range hotD, chunkE q u i (rChunk (bitsF j hotW) i)) * entGamma q γh γ2 j) := by
  have e : ∑ j ∈ range (2 ^ hotW), hotAcc q τ (bitsF j hotW) * mGamma q γh γ2 (bitsF j hotW) =
      ∑ u ∈ range (2 ^ hotM), eqAtF τ u *
        ∑ j ∈ range (2 ^ hotW), (∏ i ∈ range hotD, chunkE q u i (rChunk (bitsF j hotW) i)) * entGamma q γh γ2 j := by
    rw [sum_congr rfl fun j hj ↦ by rw [mGamma_bitsF q γh γ2 (mem_range.mp hj)]]
    simp only [hotAcc, sum_mul, mul_sum, mul_assoc]
    exact sum_comm
  rw [readSumDef, e, ← sum_add_distrib]
  simp only [mul_add]

/-- **Completeness of the read sum**: under `LookupRelB` the read-sum deficit is `0` at every point. -/
theorem readSum_true (q : Lvm6.Stack) (h : LookupRelB q) (τ : List E2) (γh γ2 : E2) :
    readSumDef q τ γh γ2 = 0 := by
  rw [readSumDef_eq]
  refine sum_eq_zero fun u hu ↦ ?_
  obtain ⟨j0, hj0, hoh, hvas⟩ := h u (mem_range.mp hu)
  rw [sum_prod_chunkE_oneHot q hj0 hoh, show rowGamma q γh γ2 u = entGamma q γh γ2 j0 by rw [rowGamma, entGamma, hvas],
    CharTwo.add_self_eq_zero, mul_zero]

/-! ### The hot term's cube sum -/

/-- `Π_h (1 + y_h)` over a cube point is `1` at the zero point and `0` elsewhere (characteristic two). -/
theorem prod_one_add_bitsF : ∀ (m z : ℕ),
    ((bitsF z m : List E2).map (1 + ·)).prod = if z % 2 ^ m = 0 then 1 else 0
  | 0, z => by simp [bitsF, Nat.mod_one]
  | m + 1, z => by
    rw [bitsF, List.map_cons, List.prod_cons, prod_one_add_bitsF m (z / 2), pow_succ', Nat.mod_mul]
    rcases Nat.mod_two_eq_zero_or_one z with h | h
    · simp only [h, zero_ne_one, ↓reduceIte, add_zero, one_mul, zero_add, mul_eq_zero, OfNat.ofNat_ne_zero,
        false_or]
    · simp only [h, ↓reduceIte, CharTwo.add_self_eq_zero, zero_mul, Nat.add_eq_zero_iff, one_ne_zero, false_and]

/-- The hot term at a cube point of the 22 wiring variables: the index side's term at `y_lo` when `y_hi = 0`,
`0` otherwise. -/
theorem hotTerm_bitsF (q : Lvm6.Stack) (τ : List E2) (γh γ2 ρ : E2) {u : ℕ} (hu : u < 2 ^ (Lvm.Typed.yVars + 1)) :
    hotTerm q τ γh γ2 ρ (bitsF u (Lvm.Typed.yVars + 1)) =
      if u < 2 ^ hotW then ρ * (hotAcc q τ (bitsF u hotW) * mGamma q γh γ2 (bitsF u hotW)) else 0 := by
  rw [hotTerm, selHi, Lvm6.Mb.bitsF_take u _ hotW (by decide), Lvm6.Mb.bitsF_drop u _ hotW (by decide),
    prod_one_add_bitsF]
  have e : u / 2 ^ hotW % 2 ^ (Lvm.Typed.yVars + 1 - hotW) = 0 ↔ u < 2 ^ hotW := by
    simp only [hotW, Lvm.Typed.yVars] at hu ⊢; omega
  by_cases h : u < 2 ^ hotW
  · rw [ite_eq_left (e.mpr h), ite_eq_left h]; ring
  · rw [ite_eq_right (mt e.mp h), ite_eq_right h]; ring

/-- **The hot term's cube sum** over the 22 wiring variables is `ρ·Σ_j acc_q(τ, j)·M_γ(j)`: the selector keeps the
points with `y_hi = 0`. -/
theorem hot_nil (q : Lvm6.Stack) (τ : List E2) (γh γ2 ρ : E2) :
    Lvm.E2T.tCubeSumF (Lvm.Typed.yVars + 1) (hotTerm q τ γh γ2 ρ) [] =
      ρ * ∑ j ∈ range (2 ^ hotW), hotAcc q τ (bitsF j hotW) * mGamma q γh γ2 (bitsF j hotW) := by
  rw [Lvm.E2T.tCubeSumF_nil, sum_congr rfl fun u hu ↦ hotTerm_bitsF q τ γh γ2 ρ (mem_range.mp hu),
    show 2 ^ (Lvm.Typed.yVars + 1) = 2 ^ hotW + (2 ^ (Lvm.Typed.yVars + 1) - 2 ^ hotW) by decide, sum_range_add,
    mul_sum]
  simp only [show ∀ x : ℕ, ¬ (2 ^ hotW + x < 2 ^ hotW) from fun x ↦ by omega, ↓reduceIte, sum_const_zero,
    add_zero]
  exact sum_congr rfl fun j hj ↦ ite_eq_left (mem_range.mp hj)

/-! ### The link group's polynomial -/

section Link

open LeanVM.Protocol.Hotwire

/-- `Σ_u eq(τ, u) = 1` over the rows, for a row point of 12 coordinates. -/
theorem sum_eqAtF_rows {τ : List E2} (hτ : τ.length = hotM) : ∑ u ∈ range (2 ^ hotM), eqAtF τ u = 1 := by
  rw [← hτ]; simp only [eqAtF_eq_eqAt]; exact sum_eqAt τ

/-- A chunk read at a point of three coordinates is Hotwire's `chunkEval`. -/
theorem chunkE_eq_chunkEval (q : Lvm6.Stack) (u i : ℕ) {X : List E2} (hX : X.length = hotChunk) :
    chunkE q u i X = chunkEval X (chunk q u i) := by
  rw [chunkE, chunkEval, hX]; simp only [eqAtF_eq_eqAt]

/-- **The mirror deficit as the rows' certificates**: for `|τ| = 12` and a chunk's point `X`,
`mirrorDef q τ X i = Σ_u eq(τ, u)·mirrorCert(X, chunk_i(u))`. -/
theorem mirrorDef_eq_sum (q : Lvm6.Stack) {τ X : List E2} (hτ : τ.length = hotM) (hX : X.length = hotChunk)
    (i : ℕ) : mirrorDef q τ X i = ∑ u ∈ range (2 ^ hotM), eqAtF τ u * mirrorCert X (chunk q u i) := by
  have hX' : (X.map (1 + ·)).length = hotChunk := by rw [List.length_map, hX]
  have e : mirror3 X = ∑ u ∈ range (2 ^ hotM), eqAtF τ u * mirror3 X := by
    rw [← sum_mul, sum_eqAtF_rows hτ, one_mul]
  rw [mirrorDef, e, ← sum_add_distrib]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [mirrorCert, ← chunkE_eq_chunkEval q u i hX, mirrorPt, ← chunkE_eq_chunkEval q u i hX', mirror3, mirror]
  ring

/-- The link group's row point `τ` (its first 12 draws) as polynomials in the 14 draws. -/
noncomputable def τVars : List (MvPolynomial (Fin (hotM + 2)) E2) :=
  List.ofFn fun k : Fin hotM ↦ MvPolynomial.X (Fin.castLE (by omega) k)

theorem τVars_eval (y : Fin (hotM + 2) → E2) :
    τVars.map (MvPolynomial.eval y) = (List.ofFn y).take hotM := by
  apply List.ext_getElem <;> simp [τVars]

theorem eval_eqAt_τVars (y : Fin (hotM + 2) → E2) (u : ℕ) :
    MvPolynomial.eval y (eqAt τVars u) = eqAtF ((List.ofFn y).take hotM) u := by
  rw [map_eqAt, τVars_eval, eqAtF_eq_eqAt]

theorem totalDegree_eqAt_τVars (u : ℕ) : (eqAt τVars u).totalDegree ≤ hotM := by
  have h := totalDegree_eqAt τVars u (totalDegree_ofFn_X_le _)
  rwa [τVars, List.length_ofFn] at h

/-- The draws with row point `τ` and batching coefficients `a`, `b`. -/
def linkPt (τ : List E2) (a b : E2) : Fin (hotM + 2) → E2 :=
  fun k ↦ if k.val < hotM then τ.getD k 0 else if k.val = hotM then a else b

theorem linkPt_take {τ : List E2} (hτ : τ.length = hotM) (a b : E2) :
    (List.ofFn (linkPt τ a b)).take hotM = τ := by
  apply List.ext_getElem (by simp [hτ])
  intro n h1 _
  have hn : n < hotM := by simpa using h1
  rw [List.getElem_take, List.getElem_ofFn]
  simp only [linkPt, hn, ↓reduceIte]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hτ ▸ hn)]
  rfl

/-- **Case (a), a chunk that is not one-hot**: a nonzero polynomial of degree `≤ 12` in `τ` vanishing wherever the
frame `RmB q τ []` holds: the chunk's mirror deficit at a point `X₀` where the row's certificate is nonzero (the
mirror lemma; `E2` is large, so such a point exists), whose `τ`-coefficients `mirrorCert(X₀, chunk_i(u))` are those
of the independent weights `eq(τ, u)`. -/
theorem link_poly_mirror (q : Lvm6.Stack) {u0 i0 : ℕ} (hu0 : u0 < 2 ^ hotM) (hi0 : i0 < hotD)
    (hbad : ¬ ∃ σ < 2 ^ hotChunk, OneHot hotChunk (chunk q u0 i0) σ) :
    ∃ P : MvPolynomial (Fin (hotM + 2)) E2, P ≠ 0 ∧ P.totalDegree ≤ hotM ∧
      ∀ y : Fin (hotM + 2) → E2, RmB q ((List.ofFn y).take hotM) [] → MvPolynomial.eval y P = 0 := by
  classical
  obtain ⟨r, hr⟩ : ∃ r : Fin hotChunk → E2, mirrorCert (List.ofFn r) (chunk q u0 i0) ≠ 0 := by
    by_contra hc
    push Not at hc
    have hcard := card_mirrorCert_eq_zero_le (F := E2) hbad
    rw [filter_true_of_mem (fun r _ ↦ hc r), card_univ, Fintype.card_fun, Fintype.card_fin, card_E2] at hcard
    norm_num at hcard
  set X₀ := List.ofFn r with hX₀
  have hX : X₀.length = hotChunk := List.length_ofFn
  set P : MvPolynomial (Fin (hotM + 2)) E2 :=
    ∑ u ∈ range (2 ^ hotM), eqAt τVars u * MvPolynomial.C (mirrorCert X₀ (chunk q u i0)) with hPdef
  have heval : ∀ y, MvPolynomial.eval y P = mirrorDef q ((List.ofFn y).take hotM) X₀ i0 := fun y ↦ by
    rw [mirrorDef_eq_sum q (by simp) hX, hPdef]
    simp only [map_sum, map_mul, MvPolynomial.eval_C, eval_eqAt_τVars]
  refine ⟨P, fun h0 ↦ hr ?_, ?_, fun y hy ↦ ?_⟩
  · have e := heval (linkPt (bitsF u0 hotM) 0 0)
    rw [h0, map_zero, linkPt_take (bitsF_length u0 hotM), mirrorDef_eq_sum q (bitsF_length u0 hotM) hX,
      sum_eqAtF_bitsF hu0] at e
    exact e.symm
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun u _ ↦ ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, add_zero]
    exact totalDegree_eqAt_τVars u
  · rw [heval]
    have hlen : (List.replicate (hotChunk * i0) (0 : E2) ++ X₀ ++
        List.replicate (Lvm.Typed.yVars + 1 - hotChunk * i0 - hotChunk) 0).length = Lvm.Typed.yVars + 1 := by
      simp only [List.length_append, List.length_replicate, hX]
      simp only [hotD, hotChunk, Lvm.Typed.yVars] at hi0 ⊢; omega
    have h := hy _ (by rwa [List.nil_append]) i0 hi0
    rwa [List.nil_append, rChunk, List.append_assoc, List.drop_left' (List.length_replicate ..),
      List.take_left' hX] at h

/-- **Case (b), one-hot rows with a wrong triple**: the read-sum deficit is the evaluation of a polynomial of degree
`≤ 13` in `(τ, γ_h, γ₂)` (`Σ_u eq(τ, u)·(a₁(u) + γ_h·a₂(u) + γ₂·a₃(u))`), nonzero when row `u0` is one-hot at `j0` and
its triple is not `j0`'s (then `a(u0)` is the triples' difference). -/
theorem link_poly_read (q : Lvm6.Stack) {u0 j0 : ℕ} (hu0 : u0 < 2 ^ hotM) (hj0 : j0 < 2 ^ hotW)
    (hoh : ∀ i < hotD, ∀ v < 2 ^ hotChunk, chunk q u0 i v = if v = chunkOf j0 i then 1 else 0)
    (hne : rowVAS q u0 ≠ entMIS q j0) :
    ∃ P : MvPolynomial (Fin (hotM + 2)) E2, P ≠ 0 ∧ P.totalDegree ≤ hotM + 1 ∧
      ∀ y : Fin (hotM + 2) → E2, MvPolynomial.eval y P =
        readSumDef q ((List.ofFn y).take hotM) (y ⟨hotM, by omega⟩) (y ⟨hotM + 1, by omega⟩) := by
  classical
  set pj : ℕ → ℕ → E2 := fun u j ↦ ∏ i ∈ range hotD, chunkE q u i (rChunk (bitsF j hotW) i) with hpj
  set a1 : ℕ → E2 := fun u ↦ (rowVAS q u).1 + ∑ j ∈ range (2 ^ hotW), pj u j * (entMIS q j).1 with ha1
  set a2 : ℕ → E2 := fun u ↦ (rowVAS q u).2.1 + ∑ j ∈ range (2 ^ hotW), pj u j * (entMIS q j).2.1 with ha2
  set a3 : ℕ → E2 := fun u ↦ (rowVAS q u).2.2 + ∑ j ∈ range (2 ^ hotW), pj u j * (entMIS q j).2.2 with ha3
  set P : MvPolynomial (Fin (hotM + 2)) E2 := ∑ u ∈ range (2 ^ hotM), eqAt τVars u *
    (MvPolynomial.C (a1 u) + MvPolynomial.X ⟨hotM, by omega⟩ * MvPolynomial.C (a2 u) +
      MvPolynomial.X ⟨hotM + 1, by omega⟩ * MvPolynomial.C (a3 u)) with hPdef
  have heval : ∀ y : Fin (hotM + 2) → E2, MvPolynomial.eval y P = ∑ u ∈ range (2 ^ hotM),
      eqAtF ((List.ofFn y).take hotM) u * (a1 u + y ⟨hotM, by omega⟩ * a2 u + y ⟨hotM + 1, by omega⟩ * a3 u) :=
    fun y ↦ by
      simp only [hPdef, map_sum, map_mul, map_add, MvPolynomial.eval_C, MvPolynomial.eval_X, eval_eqAt_τVars]
  have hsum : ∀ (u : ℕ) (γh γ2 : E2), ∑ j ∈ range (2 ^ hotW), pj u j * entGamma q γh γ2 j =
      ∑ j ∈ range (2 ^ hotW), pj u j * (entMIS q j).1 + γh * ∑ j ∈ range (2 ^ hotW), pj u j * (entMIS q j).2.1 +
        γ2 * ∑ j ∈ range (2 ^ hotW), pj u j * (entMIS q j).2.2 := fun u γh γ2 ↦ by
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun j _ ↦ by rw [entGamma]; ring
  have hcol : ∀ f : E2 × E2 × E2 → E2, ∑ j ∈ range (2 ^ hotW), pj u0 j * f (entMIS q j) = f (entMIS q j0) :=
    fun f ↦ sum_prod_chunkE_oneHot q hj0 hoh fun j ↦ f (entMIS q j)
  have hpt : ∀ a b : E2, MvPolynomial.eval (linkPt (bitsF u0 hotM) a b) P = a1 u0 + a * a2 u0 + b * a3 u0 := by
    intro a b
    rw [heval, linkPt_take (bitsF_length u0 hotM), sum_eqAtF_bitsF hu0]
    simp [linkPt]
  refine ⟨P, fun h0 ↦ hne ?_, ?_, fun y ↦ ?_⟩
  · have hz : ∀ a b : E2, a1 u0 + a * a2 u0 + b * a3 u0 = 0 := fun a b ↦ by rw [← hpt, h0, map_zero]
    have e1 := hz 0 0
    have e2 := hz 1 0
    have e3 := hz 0 1
    simp only [zero_mul, add_zero, one_mul] at e1 e2 e3
    rw [e1, zero_add] at e2 e3
    have f1 := CharTwo.add_eq_zero.mp (show a1 u0 = 0 from e1)
    have f2 := CharTwo.add_eq_zero.mp e2
    have f3 := CharTwo.add_eq_zero.mp e3
    rw [hcol (·.1)] at f1
    rw [hcol (·.2.1)] at f2
    rw [hcol (·.2.2)] at f3
    exact Prod.ext f1 (Prod.ext f2 f3)
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun u _ ↦ ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans (add_le_add (totalDegree_eqAt_τVars u) ?_)
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ((MvPolynomial.totalDegree_add _ _).trans
      (max_le (by simp) ?_)) ?_) <;>
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      simp
  · rw [heval, readSumDef_eq]
    refine sum_congr rfl fun u _ ↦ ?_
    rw [hsum, rowGamma]
    ring

/-- **The link group's one polynomial per failing candidate** (max, not sum): a candidate that fails `LookupRelB`
has a nonzero polynomial of total degree `≤ 13` in the link group's draws `(τ, γ_h, γ₂)` that vanishes wherever its
frame `RmB q τ []` holds and its read-sum deficit is `0`. A row with a chunk that is not one-hot gives the mirror
deficit at a point (degree `12` in `τ`); a one-hot row with a wrong triple gives the read-sum deficit (degree
`13`). -/
theorem hot_link_poly (q : Lvm6.Stack) (h : ¬ LookupRelB q) :
    ∃ P : MvPolynomial (Fin (hotM + 2)) E2, P ≠ 0 ∧ P.totalDegree ≤ hotM + 1 ∧
      ∀ y : Fin (hotM + 2) → E2, RmB q ((List.ofFn y).take hotM) [] →
        readSumDef q ((List.ofFn y).take hotM) (y ⟨hotM, by omega⟩) (y ⟨hotM + 1, by omega⟩) = 0 →
          MvPolynomial.eval y P = 0 := by
  obtain ⟨u0, hu0, hbad⟩ : ∃ u0 < 2 ^ hotM, ¬ ∃ j < 2 ^ hotW,
      (∀ i < hotD, ∀ v < 2 ^ hotChunk, chunk q u0 i v = if v = chunkOf j i then 1 else 0) ∧
        rowVAS q u0 = entMIS q j := by
    by_contra hc
    exact h fun u hu ↦ by_contra fun hn ↦ hc ⟨u, hu, hn⟩
  by_cases hoh : ∀ i < hotD, ∃ σ < 2 ^ hotChunk, OneHot hotChunk (chunk q u0 i) σ
  · obtain ⟨j0, hj0, hoh'⟩ := exists_ptr_of_oneHot (chunk q u0) hoh
    obtain ⟨P, hP, hd, he⟩ := link_poly_read q hu0 hj0 hoh' fun e ↦ hbad ⟨j0, hj0, hoh', e⟩
    exact ⟨P, hP, hd, fun y _ hy ↦ (he y).trans hy⟩
  · obtain ⟨i0, hi0, hbad'⟩ : ∃ i < hotD, ¬ ∃ σ < 2 ^ hotChunk, OneHot hotChunk (chunk q u0 i) σ := by
      by_contra hc
      exact hoh fun i hi ↦ by_contra fun hn ↦ hc ⟨i, hi, hn⟩
    obtain ⟨P, hP, hd, he⟩ := link_poly_mirror q hu0 hi0 hbad'
    exact ⟨P, hP, hd.trans (Nat.le_succ _), fun y hy _ ↦ he y hy⟩

open Classical in
/-- **The count of the link group's escapes** (the B adapter of Hotwire's lookup count): for a candidate that fails
`LookupRelB`, at most `13·|E2|^13` of the `|E2|^14` draws `(τ, γ_h, γ₂)` make both its frame `RmB q τ []` true and
its read-sum deficit `0` (Schwartz-Zippel on `hot_link_poly`'s polynomial). -/
theorem card_hot_link_le (q : Lvm6.Stack) (h : ¬ LookupRelB q) :
    #{y : Fin (hotM + 2) → E2 | RmB q ((List.ofFn y).take hotM) [] ∧
      readSumDef q ((List.ofFn y).take hotM) (y ⟨hotM, by omega⟩) (y ⟨hotM + 1, by omega⟩) = 0} ≤
      (hotM + 1) * Fintype.card E2 ^ (hotM + 1) := by
  obtain ⟨P, hP, hd, hz⟩ := hot_link_poly q h
  refine (card_le_card fun y hy ↦ ?_).trans (card_zeros_le_of_totalDegree_le_fin P hP hd)
  simp only [mem_filter, mem_univ, true_and] at hy ⊢
  exact hz y hy.1 hy.2

/-- **The frame's completeness**: under `LookupRelB` every row's chunks are one-hot, so every mirror deficit is `0`
(Hotwire's `mirrorCert_eq_zero_of_oneHot`) and the frame holds at every prefix, for a row point of 12 coordinates. -/
theorem rmB_of_lookup (q : Lvm6.Stack) (h : LookupRelB q) {τ : List E2} (hτ : τ.length = hotM) (acc : List E2) :
    RmB q τ acc := by
  intro rest hlen i hi
  have hX : (rChunk (acc ++ rest) i).length = hotChunk := by
    simp only [rChunk, List.length_take, List.length_drop, hlen]
    simp only [hotChunk, hotD, Lvm.Typed.yVars] at hi ⊢; omega
  rw [mirrorDef_eq_sum q hτ hX]
  refine sum_eq_zero fun u hu ↦ ?_
  obtain ⟨j, -, hoh, -⟩ := h u (mem_range.mp hu)
  rw [mirrorCert_eq_zero_of_oneHot CharTwo.two_eq_zero _ _ (chunkOf j i) (by rw [hX]; exact hoh i hi)
    (by rw [hX]; exact chunkOf_lt j i), mul_zero]

/-- **The frame at the end of the wiring rounds**: at a full wiring point every chunk's mirror deficit is `0`. -/
theorem rmB_full {q : Lvm6.Stack} {τ ry : List E2} (h : RmB q τ ry) (hl : ry.length = Lvm.Typed.yVars + 1)
    {i : ℕ} (hi : i < hotD) : mirrorDef q τ (rChunk ry i) i = 0 := by
  simpa using h [] (by simpa using hl) i hi

end Link

/-! ### The wiring rounds' frame: one round's escape -/

section Step

open Polynomial LeanVM.Protocol.Hotwire

theorem natDegree_eqAt_le : ∀ (L : List E2[X]) (j : ℕ), (eqAt L j).natDegree ≤ (L.map natDegree).sum
  | [], _ => by simp
  | z :: L, j => by
    rw [eqAt_cons, List.map_cons, List.sum_cons]
    refine natDegree_mul_le.trans (add_le_add ?_ (natDegree_eqAt_le L (j / 2)))
    split_ifs
    · exact le_rfl
    · exact (natDegree_sub_le _ _).trans (by simp)

theorem sum_natDegree_one_add_le : ∀ (L : List E2[X]),
    ((L.map (1 + ·)).map natDegree).sum ≤ (L.map natDegree).sum
  | [] => le_rfl
  | z :: L => by
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add ((natDegree_add_le _ _).trans (by simp)) (sum_natDegree_one_add_le L)

theorem natDegree_mirrorProd_le : ∀ (L : List E2[X]),
    (L.map fun z ↦ z * (1 + z)).prod.natDegree ≤ 2 * (L.map natDegree).sum
  | [] => by simp
  | z :: L => by
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    have h1 : (z * (1 + z)).natDegree ≤ 2 * z.natDegree := by
      have h := natDegree_add_le (1 : E2[X]) z
      simp only [natDegree_one, zero_le, max_eq_right] at h
      exact natDegree_mul_le.trans (by omega)
    have h2 := natDegree_mirrorProd_le L
    exact natDegree_mul_le.trans (by omega)

theorem eval_eqAt (x : E2) (L : List E2[X]) (j : ℕ) : (eqAt L j).eval x = eqAtF (L.map (eval x)) j := by
  have h := map_eqAt (Polynomial.evalRingHom x) L j
  simp only [coe_evalRingHom] at h
  rw [h, eqAtF_eq_eqAt]

/-- `ẽ_i(u, ·)` at a point whose coordinates are polynomials in one variable. -/
noncomputable def chunkP (q : Lvm6.Stack) (u i : ℕ) (Y : List E2[X]) : E2[X] :=
  ∑ v ∈ range (2 ^ hotChunk), eqAt Y v * C (chunk q u i v)

/-- Chunk `i`'s mirror deficit at a point whose coordinates are polynomials in one variable. -/
noncomputable def mirrorDefP (q : Lvm6.Stack) (τ : List E2) (Y : List E2[X]) (i : ℕ) : E2[X] :=
  ∑ u ∈ range (2 ^ hotM), C (eqAtF τ u) * (chunkP q u i Y * chunkP q u i (Y.map (1 + ·))) +
    (Y.map fun z ↦ z * (1 + z)).prod

theorem eval_chunkP (q : Lvm6.Stack) (u i : ℕ) (Y : List E2[X]) (x : E2) :
    (chunkP q u i Y).eval x = chunkE q u i (Y.map (eval x)) := by
  simp only [chunkP, chunkE, eval_finsetSum, eval_mul, eval_C, eval_eqAt]

theorem eval_mirrorDefP (q : Lvm6.Stack) (τ : List E2) (Y : List E2[X]) (i : ℕ) (x : E2) :
    (mirrorDefP q τ Y i).eval x = mirrorDef q τ (Y.map (eval x)) i := by
  have e : (Y.map (1 + ·)).map (eval x) = (Y.map (eval x)).map (1 + ·) := by
    simp [List.map_map, Function.comp_def]
  simp only [mirrorDefP, mirrorDef, eval_add, eval_finsetSum, eval_mul, eval_C, eval_chunkP, e, mirror3,
    eval_list_prod, List.map_map, Function.comp_def, eval_one]

theorem natDegree_mirrorDefP (q : Lvm6.Stack) (τ : List E2) (Y : List E2[X]) (i : ℕ) :
    (mirrorDefP q τ Y i).natDegree ≤ 2 * (Y.map natDegree).sum := by
  have hc : ∀ (u : ℕ) (Z : List E2[X]), (chunkP q u i Z).natDegree ≤ (Z.map natDegree).sum := fun u Z ↦
    natDegree_sum_le_of_forall_le _ _ fun v _ ↦ (natDegree_mul_C_le _ _).trans (natDegree_eqAt_le Z v)
  refine (natDegree_add_le _ _).trans (max_le ?_ (natDegree_mirrorProd_le Y))
  refine natDegree_sum_le_of_forall_le _ _ fun u _ ↦ (natDegree_C_mul_le _ _).trans ?_
  have h1 := hc u Y
  have h2 := (hc u (Y.map (1 + ·))).trans (sum_natDegree_one_add_le Y)
  exact natDegree_mul_le.trans (by omega)

/-- **One wiring round's frame escape** (`sumcheckGSpecML`'s `hRm` at `N = 22`, `d = 2`): if the frame fails at a
prefix shorter than 22, some completion and chunk have a nonzero mirror deficit; as a function of the next
coordinate it is a polynomial of degree `≤ 2` (degree `1` in each chunk read, `2` in `π₃`), nonzero, and `0` wherever
the frame holds at the longer prefix. -/
theorem rmB_step (q : Lvm6.Stack) (τ acc : List E2) (hacc : acc.length < Lvm.Typed.yVars + 1)
    (h : ¬ RmB q τ acc) :
    ∃ P : Polynomial E2, P ≠ 0 ∧ P.natDegree ≤ 2 ∧ ∀ x, RmB q τ (acc ++ [x]) → P.eval x = 0 := by
  obtain ⟨rest, hlen, i, hi, hne⟩ : ∃ rest : List E2, (acc ++ rest).length = Lvm.Typed.yVars + 1 ∧
      ∃ i < hotD, mirrorDef q τ (rChunk (acc ++ rest) i) i ≠ 0 := by
    by_contra hc
    exact h fun rest hr i hi ↦ by_contra fun hn ↦ hc ⟨rest, hr, i, hi, hn⟩
  rcases rest with _ | ⟨x0, rest'⟩
  · simp only [List.append_nil] at hlen; omega
  set L : List E2[X] := acc.map C ++ X :: rest'.map C with hLdef
  have hLx : ∀ x, L.map (eval x) = acc ++ x :: rest' := fun x ↦ by
    simp [hLdef, List.map_map, Function.comp_def]
  have hL : (L.map natDegree).sum = 1 := by simp [hLdef, List.map_map, Function.comp_def]
  have hY : ((rChunk L i).map natDegree).sum ≤ 1 := by
    rw [rChunk, List.map_take, List.map_drop, ← hL]
    exact ((List.take_sublist _ _).trans (List.drop_sublist _ _)).sum_le_sum fun _ _ ↦ Nat.zero_le _
  have hYx : ∀ x, (rChunk L i).map (eval x) = rChunk (acc ++ x :: rest') i := fun x ↦ by
    rw [rChunk, rChunk, List.map_take, List.map_drop, hLx]
  refine ⟨mirrorDefP q τ (rChunk L i) i, fun h0 ↦ hne ?_, ?_, fun x hx ↦ ?_⟩
  · have e := eval_mirrorDefP q τ (rChunk L i) i x0
    rw [h0, eval_zero, hYx] at e
    exact e.symm
  · exact (natDegree_mirrorDefP q τ _ i).trans (by omega)
  · rw [eval_mirrorDefP, hYx]
    have e := hx rest' (by rw [List.append_assoc, List.singleton_append]; simpa using hlen) i hi
    rwa [List.append_assoc, List.singleton_append] at e

end Step

/-! ## Controls -/

/-- The zero word's bits are `0`. -/
theorem bitE_zero (z : ℕ) : Lvm6.bitE (0 : K) z = 0 := by
  have h : (K.lane 0).toNat = 0 := by decide
  simp [Lvm6.bitE, h]

/-- Negative control: the all-zero stack fails `LookupRelB` (no pointer chunk of it is one-hot), so the hypothesis of
`hot_link_poly` and `card_hot_link_le` is met by some candidate. -/
theorem not_lookupRelB_zero : ¬ LookupRelB (fun _ ↦ 0) := by
  intro h
  obtain ⟨j, -, hoh, -⟩ := h 0 (by decide)
  have e := hoh 0 (by decide) (chunkOf j 0) (chunkOf_lt j 0)
  simp [chunk, bitE_zero] at e

/-- `E2` has an element other than `0` and `1`. -/
theorem exists_ne_zero_one : ∃ a : E2, a ≠ 0 ∧ a ≠ 1 := by
  obtain ⟨a, -, ha⟩ := exists_mem_notMem_of_card_lt_card (s := ({0, 1} : Finset E2)) (t := univ)
    (card_le_two.trans_lt (by rw [card_univ, card_E2]; norm_num))
  exact ⟨a, by simpa [not_or] using ha⟩

/-- Negative control: the wiring rounds' frame is a real condition. For the all-zero stack (every chunk read is `0`)
it fails at the empty prefix, whatever `τ`: chunk `0`'s mirror deficit at the completion `(a, a, …)` is
`π₃(a, a, a) = (a·(1 + a))³ ≠ 0` for `a ∉ {0, 1}`. -/
theorem not_rmB_zero (τ : List E2) : ¬ RmB (fun _ ↦ 0) τ [] := by
  obtain ⟨a, ha0, ha1⟩ := exists_ne_zero_one
  intro h
  have e := h (List.replicate (Lvm.Typed.yVars + 1) a) (by simp) 0 (by decide)
  have hc : ∀ (u i : ℕ) (X : List E2), chunkE (fun _ ↦ 0) u i X = 0 := fun u i X ↦ by
    simp [chunkE, chunk, bitE_zero]
  have h1 : 1 + a ≠ 0 := fun h1 ↦ ha1 (CharTwo.add_eq_zero.mp h1).symm
  simp only [mirrorDef, hc, mul_zero, sum_const_zero, zero_add, mirror3, rChunk, List.nil_append] at e
  simp [List.drop_replicate, List.take_replicate, ha0, h1] at e

/-- The lane `0x01010101` has, in each of its four low bytes, only bit `0` set. -/
theorem laneOneHot_testBit :
    ∀ i < 4, ∀ v < 8, (0x01010101 : UInt64).toNat.testBit (8 * i + v) = decide (v = 0) := by
  decide

open LeanVM.Protocol.Hotwire in
/-- Positive control: the wiring rounds' frame is satisfiable. A stack whose every word has lane `0x01010101` (each
pointer chunk one-hot at `0`) has its frame at every prefix, for a row point of 12 coordinates, so `RmB` in the
conclusions of `hot_link_poly` and `rmB_step` is not unsatisfiable. -/
theorem rmB_oneHotStack {τ : List E2} (hτ : τ.length = hotM) (acc : List E2) :
    RmB (fun _ ↦ K.ofLane 0x01010101) τ acc := by
  intro rest hlen i hi
  have hX : (rChunk (acc ++ rest) i).length = hotChunk := by
    simp only [rChunk, List.length_take, List.length_drop, hlen]
    simp only [hotChunk, hotD, Lvm.Typed.yVars] at hi ⊢; omega
  rw [mirrorDef_eq_sum _ hτ hX]
  refine sum_eq_zero fun u _ ↦ ?_
  have hoh : OneHot (rChunk (acc ++ rest) i).length (chunk (fun _ ↦ K.ofLane 0x01010101) u i) 0 := by
    rw [hX]
    intro v hv
    simp only [hotD] at hi
    simp only [hotChunk] at hv
    simp only [chunk, Lvm6.bitE, Lvm.KG.lane_ofLane', laneOneHot_testBit i hi v hv, decide_eq_true_eq]
  rw [mirrorCert_eq_zero_of_oneHot CharTwo.two_eq_zero _ _ 0 hoh (by positivity), mul_zero]

end Lvm6.PhBTab
