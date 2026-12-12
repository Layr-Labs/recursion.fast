/-
  CryptoOps RECURSION (2026-12-11), Shape-B certificate work at T24 on PR #78 (`85abf755`): what the T24 Hotwire
  lookup's pointer relation gives each copy's memory (the T24 twin of PR #78's `hbus_viewP` / `hbus_view` /
  `capIn_of`, `Lvm6PhBHotRel` / `Lvm6PhBTabRead`).

  * `mbTOf24_get_read`, `capAV24_eq`: cap read `k`'s address and value words, read off tables of the form
    `mbTOf24 P wa wv` (R10's T24 mini-bus tables), are the clamped words `alignW P τ_k (wa k)`, `alignW P τ_k (wv k)`.
  * `capIn24_of`: R11's start-up Boolean `capInB24` (`flagB24`'s second conjunct) puts both in the T24 `com` region
    `[2·2^20, 3·2^20)`.
  * **`hbus_view24`**: under `capInB24` and the T24 pointer relation `PtrB Ti` of a B stack's pair, copy `t`'s read
    rows read copy `t`'s seeds on the copy's view `viewB24 t q`: exactly the `hbus` premise of Codex's
    `readdOk_of_chk24` (G3-C24 `G3R24BusRead`) at `L6`, the view's columns (`C_rec` at `recOff24`) and any
    `P` with `P.sb = sbC` (R10's `mbPar24 lay`).

  Model-assisted (claude-opus-5-5); human-directed.
-/
import T24HRel

set_option autoImplicit false

namespace Lvm6.PhBTab.T24H

open Lvm LeanVM.Parameters Lvm6.Node.Mb Lvm6.NodeB
open LeanVM.Protocol (Column)
open Lvm6.Ty (TInst6)
open Lvm6.Ty.TInst6 (comCell)
open Lvm6.Node.T24 (seedBlocks24 capTaus24 mbTOf24 streamIdx24 recOff24)
open Lvm6.V.T24B (relW24 capAV24 vB24 capInB24 colInB24)
open Lvm6.V (comColW)

attribute [local irreducible] seedBlocks24 capTaus6 capRegs6 capTaus24

theorem mbTOf24_get_read (P : MbPar) (wa wv : ℕ → ℕ) {k : ℕ} (hk : k < capTaus24.length) :
    (mbTOf24 P wa wv)[seedBlocks24.length + k]? = some (QTyped.readTab capTaus24[k]
      (alignW P capTaus24[k] (wa k)) (alignW P capTaus24[k] (wv k)) (cnt6 P k)) := by
  rw [mbTOf24, List.getElem?_append_right (by simp), List.length_map, List.length_zipIdx, Nat.add_sub_cancel_left]
  simp [List.getElem?_zipIdx, hk]

theorem capAV24_eq (Ti : TInst6) (P : MbPar) (wa wv : ℕ → ℕ) (hT : Ti.mbT = mbTOf24 P wa wv) {k : ℕ}
    (hk : k < capTaus24.length) :
    capAV24 Ti k = (alignW P capTaus24[k] (wa k), alignW P capTaus24[k] (wv k)) := by
  unfold capAV24
  rw [hT, mbTOf24_get_read P wa wv hk]
  simp [comColW, QTyped.readTab]

theorem capIn24_of (Ti : TInst6) (P : MbPar) (wa wv : ℕ → ℕ) (hT : Ti.mbT = mbTOf24 P wa wv)
    (h : capInB24 Ti = true) {k : ℕ} (hk : k < capTaus24.length) :
    (2 * 2 ^ 20 ≤ alignW P capTaus24[k] (wa k) ∧ alignW P capTaus24[k] (wa k) + 2 ^ capTaus24[k] ≤ 3 * 2 ^ 20) ∧
    (2 * 2 ^ 20 ≤ alignW P capTaus24[k] (wv k) ∧ alignW P capTaus24[k] (wv k) + 2 ^ capTaus24[k] ≤ 3 * 2 ^ 20) := by
  have hg := mbTOf24_get_read P wa wv hk
  rw [← hT] at hg
  obtain ⟨hj, hget⟩ := List.getElem?_eq_some_iff.mp hg
  have hm := List.all_eq_true.mp h _ (hget ▸ List.getElem_mem hj)
  simp only [QTyped.readTab, List.isEmpty_nil, Bool.not_true, Bool.false_or, List.take_succ_cons,
    List.take_zero, List.all_cons, List.all_nil, colInB24, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hm
  exact ⟨hm.1, hm.2⟩

/-- A clamped word inside the `com` region is aligned to its block. -/
theorem alignW_dvd_of_pos (P : MbPar) {τ y : ℕ} (h : 0 < alignW P τ y) : 2 ^ τ ∣ alignW P τ y := by
  unfold alignW at h ⊢
  split
  · rename_i hc; exact hc.1
  · rename_i hc; rw [if_neg hc] at h; exact absurd h (lt_irrefl 0)

theorem capTaus24_getElem {k : ℕ} (hk : k < capTaus24.length) :
    ∃ hk6 : k < capTaus6.length, capTaus24[k] = capTaus6[k] := by
  have : ∀ (l l' : List ℕ) (e : l = l') (h : k < l.length), ∃ h' : k < l'.length, l[k] = l'[k] := by
    intro l l' e h; subst e; exact ⟨h, rfl⟩
  exact this _ _ capTaus24_eq hk

theorem capTaus24_le {k : ℕ} (hk : k < capTaus24.length) : capTaus24[k] ≤ 6 := by
  obtain ⟨hk6, he⟩ := capTaus24_getElem hk
  rw [he]; exact mbStatic6.τle _ (List.getElem_mem hk6)

/-- The relocated `com` word: `relW24 t w = w + (2 + t)·2^20` on `[2·2^20, 3·2^20)`. -/
theorem relW24_com (t : ℕ) {w : ℕ} (h1 : 2 * 2 ^ 20 ≤ w) (h2 : w < 3 * 2 ^ 20) :
    relW24 t w = w - 2 * 2 ^ 20 + (4 + t) * 2 ^ 20 := by
  unfold relW24
  rw [NodeB.R11F.vB24_com t h1 h2, Option.getD_some]

/-- An aligned `com` block's relocation is aligned (`2^τ ∣ 2^20`), so `addrK`/`valK`'s clamp is the identity. -/
theorem align_relW24 (t : ℕ) {τ w : ℕ} (hτ : τ ≤ 6) (hd : 2 ^ τ ∣ w) (h1 : 2 * 2 ^ 20 ≤ w) (h2 : w < 3 * 2 ^ 20) :
    2 ^ τ * (relW24 t w / 2 ^ τ) = w - 2 * 2 ^ 20 + (4 + t) * 2 ^ 20 := by
  rw [relW24_com t h1 h2]
  have h20 : 2 ^ τ ∣ 2 ^ 20 := Nat.pow_dvd_pow 2 (by omega)
  have hd' : 2 ^ τ ∣ w - 2 * 2 ^ 20 + (4 + t) * 2 ^ 20 :=
    Nat.dvd_add (Nat.dvd_sub hd (Dvd.dvd.mul_left h20 2)) (Dvd.dvd.mul_left h20 _)
  exact Nat.mul_div_cancel' hd'

/-- `C_main` of a copy's pair is the view below `2^24`. -/
theorem comCell_view24 (p : Lvm6.Stack) (f : ℕ → K) {n : ℕ} (hn : n < 2 ^ 24) :
    comCell Ty.L6 (Ty.colOf 24 p) (Ty.colOf 18 f) false n = p n := by
  simp only [comCell, Ty.colOf, Bool.false_eq_true, if_false]
  rw [dif_pos (show n < 2 ^ Ty.L6.nuMain from hn)]
  simp

theorem view24_com {t : ℕ} (q : Lvm6.Stack) {w : ℕ} (h1 : 2 * 2 ^ 20 ≤ w) (h2 : w < 3 * 2 ^ 20) :
    viewB24 t q w = q (w - 2 * 2 ^ 20 + (4 + t) * 2 ^ 20) :=
  NodeB.R11F.viewB24_of_vB24 q (NodeB.R11F.vB24_com t h1 h2)

theorem view24_stream {t : ℕ} (q : Lvm6.Stack) {n : ℕ} (hn : n < 2 ^ 18) :
    viewB24 t q (streamIdx24 n) = q (soB t + n) := by
  have e : streamIdx24 n = 14 * 2 ^ 18 + n := by
    simp only [streamIdx24, recOff24]; omega
  rw [e, NodeB.R11F.viewB24_of_vB24 q (NodeB.R11F.vB24_rec t hn), soB]
  congr 1; ring

/-- **What the T24 lookup gives copy `t`'s memory** (PR #78's `hbus_viewP` at T24): the `hbus` premise of
`readdOk_of_chk24` at the copy's view, from `capInB24` and the pointer relation `PtrB Ti` of the B stack's pair. -/
theorem hbus_view24 (Ti : TInst6) (P : MbPar) (wa wv : ℕ → ℕ) (hT : Ti.mbT = mbTOf24 P wa wv)
    (hsb : P.sb = Lvm6.Node.Dep.sbC) (hG : capInB24 Ti = true) {t : ℕ} (ht : t < 2) (q : Lvm6.Stack)
    (hP : PtrB Ti (Ty.colOf 23 q, Ty.colOf 18 fun _ ↦ 0)) :
    ∀ k (hk : k < capTaus24.length), ∀ x < 2 ^ capTaus24[k],
      ∃ i, ∃ hi : i < seedBlocks24.length, ∃ x' < 2 ^ mbBlk6,
        comCell Ty.L6 (Ty.colOf 24 (viewB24 t q)) (Ty.colOf 18 fun n ↦ viewB24 t q (recOff24 + n)) false
            (alignW P capTaus24[k] (wa k) + x) =
          FK.toBF64 (FK.x ^ (P.sb + 2 ^ mbBlk6 * seedBlocks24[i] + 1 * x')) ∧
        comCell Ty.L6 (Ty.colOf 24 (viewB24 t q)) (Ty.colOf 18 fun n ↦ viewB24 t q (recOff24 + n)) false
            (alignW P capTaus24[k] (wv k) + x) =
          comCell Ty.L6 (Ty.colOf 24 (viewB24 t q)) (Ty.colOf 18 fun n ↦ viewB24 t q (recOff24 + n)) false
            (streamIdx24 (2 ^ mbBlk6 * seedBlocks24[i]) + x') := by
  intro k hk x hx
  obtain ⟨hk6, hτe⟩ := capTaus24_getElem hk
  have hτg : capTaus6.getD k 0 = capTaus24[k] := by
    rw [hτe, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk6, Option.getD_some]
  have hτ6 := capTaus24_le hk
  obtain ⟨⟨ha1, ha2⟩, ⟨hv1, hv2⟩⟩ := capIn24_of Ti P wa wv hT hG hk
  have hav := capAV24_eq Ti P wa wv hT hk
  obtain ⟨i, hi, x', hx', h1, h2⟩ := hP t ht k hk6 x (hτe ▸ hx)
  have hq := seedBlocks24_lt _ (List.getElem_mem hi)
  refine ⟨i, hi, x', hx', ?_⟩
  have hpos : 0 < 2 ^ capTaus24[k] := Nat.two_pow_pos _
  have had : addrK Ti t k = alignW P capTaus24[k] (wa k) - 2 * 2 ^ 20 + (4 + t) * 2 ^ 20 := by
    unfold addrK; rw [hav, hτg]
    exact align_relW24 t hτ6 (alignW_dvd_of_pos P (by omega)) ha1 (by omega)
  have hvd : valK Ti t k = alignW P capTaus24[k] (wv k) - 2 * 2 ^ 20 + (4 + t) * 2 ^ 20 := by
    unfold valK; rw [hav, hτg]
    exact align_relW24 t hτ6 (alignW_dvd_of_pos P (by omega)) hv1 (by omega)
  have hb : 2 ^ mbBlk6 * seedBlocks24[i] + x' < 2 ^ 18 := by simp only [mbBlk6] at hx' ⊢; omega
  have hso := soB_le t
  rw [had, comCellG_pair q (by omega)] at h1
  rw [hvd, comCellG_pair q (by omega), comCellG_pair q (by omega)] at h2
  refine ⟨?_, ?_⟩
  · rw [comCell_view24 _ _ (by omega), view24_com q (show 2 * 2 ^ 20 ≤ alignW P capTaus24[k] (wa k) + x by omega)
      (by omega), hsb]
    rw [← h1]; exact congrArg q (by omega)
  · have hs : streamIdx24 (2 ^ mbBlk6 * seedBlocks24[i]) + x' = streamIdx24 (2 ^ mbBlk6 * seedBlocks24[i] + x') := by
      simp only [streamIdx24]; omega
    have hs24 : streamIdx24 (2 ^ mbBlk6 * seedBlocks24[i] + x') < 2 ^ 24 := by
      simp only [streamIdx24, recOff24]; omega
    rw [comCell_view24 _ _ (by omega), view24_com q (show 2 * 2 ^ 20 ≤ alignW P capTaus24[k] (wv k) + x by omega)
      (by omega), hs, comCell_view24 _ _ hs24,
      view24_stream q hb]
    rw [show alignW P capTaus24[k] (wv k) + x - 2 * 2 ^ 20 + (4 + t) * 2 ^ 20 =
      alignW P capTaus24[k] (wv k) - 2 * 2 ^ 20 + (4 + t) * 2 ^ 20 + x by omega, h2, Nat.add_assoc]

end Lvm6.PhBTab.T24H
