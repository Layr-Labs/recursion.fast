-- EV10 opening-phase stream slots (`openingEV = Ride.itemsOf s66PQ2`):
-- proves `PowLayO M layOEV ∧ OEvMatch M layOEV ((readEV πW τW prefixEV openingEV).map toEv)`
-- on physical memory `M`, cleanly downstream of `EVStreams` without importing stale `Lvm6NodeSplit*`.
import EVStreams
import Lvm6NodeSplitSim
import SmallCapsEvents
import Lvm6QCL1PQ2
import Lvm6QCPQ2

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 1200000

namespace Lvm6.Node2.EV.OpenSlots

open Lvm6.Node2.EV Lvm6.Node.Split Lvm6.PQ2Params17

open RecursionFast Lvm Lvm.Replay Lvm6.Q Lvm6.QK Lvm6.Node
open Lvm.QLink (lw laneK slenS)
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm.Loop LeanVM.Parameters
open Multiproof.SmallCaps

/-! ## Caps' shapes -/

/-- The shape a cap item records. -/
def capSh (L : List V.Lev) : V.Item → List (ℕ × ℕ)
  | .cap i => [((L.getD i default).ht, (L.getD i default).wd)]
  | _ => []

section CapsSh

variable (π : ByteArray) (L : List V.Lev) (tr : Trace)

theorem item_capsSh (it : V.Item) (s : AS) :
    (nxt π L tr [it] s).1.caps.map (·.2) = s.1.caps.map (·.2) ++ capSh L it := by
  rw [nxt_one]
  cases it with
  | E k =>
    show (V.Prims.rep (PA π L tr) ((PA π L tr).rd 16) k s).1.caps.map (·.2) = _
    rw [rep_caps π L tr (f := (PA π L tr).rd 16) (fun _ ↦ rfl)]; simp [capSh]
  | K k =>
    show (V.Prims.rep (PA π L tr) ((PA π L tr).rd 8) k s).1.caps.map (·.2) = _
    rw [rep_caps π L tr (f := (PA π L tr).rd 8) (fun _ ↦ rfl)]; simp [capSh]
  | cap i => simp [V.Prims.item, PA, aCap, capSh]
  | G g => simp [capSh]; rfl
  | D k =>
    show (V.Prims.rep (PA π L tr) ((PA π L tr).draw V.tt V.keepPs) k s).1.caps.map (·.2) = _
    rw [rep_caps π L tr (f := (PA π L tr).draw V.tt V.keepPs) (fun _ ↦ rfl)]; simp [capSh]
  | B => simp [capSh]; rfl
  | pos i g =>
    show (V.Prims.posRest (PA π L tr) _ _ _).1.caps.map (·.2) = _
    rw [posRest_caps]; simp [capSh]; rfl
  | «open» i =>
    show ((PA π L tr).opn i s).1.caps.map (·.2) = _
    simp only [PA]
    split
    · simp [capSh]
    · simp [capSh]; rfl

theorem walk_capsSh : ∀ (its : List V.Item) (s : AS),
    (nxt π L tr its s).1.caps.map (·.2) = s.1.caps.map (·.2) ++ its.flatMap (capSh L)
  | [], _ => by simp; rfl
  | it :: its, s => by
    rw [nxt_cons, walk_capsSh its, item_capsSh, List.flatMap_cons, List.append_assoc]

theorem posRest_off (ht : ℕ) : ∀ cs s, (V.Prims.posRest (PA π L tr) ht cs s).1.off = s.1.off
  | [], _ => rfl
  | _ :: cs, _ => posRest_off ht cs _

end CapsSh

/-! ## The opening slots along a simulation -/

section SimO

variable (P : List PE6) (ws : List Word) (lv : ℕ → Lv) (L : List V.Lev) (M : Mem)

set_option hygiene false in
local notation "τP" => decode6 P ws
set_option hygiene false in
local notation "πP" => reassemble6 P (decode6 P ws)

/-- **The simulation over `its`, against opening slots `lay`**, from `(w, s)` to `w'`. -/
def SimO (its : List V.Item) (_w : WS6) (s : AS) (R : List It) (lay : List QC.OEv) (w' : WS6) : Prop :=
  Inv P ws lv w' (nxt πP L τP its s) R ∧ QC.OEvMatch M lay ((segV πP L τP its s).map toEv) ∧ QC.PowLayO M lay

variable {P ws lv L M}

theorem simO_append {a b : List V.Item} {w w1 w2 : WS6} {s : AS} {R : List It} {la lb : List QC.OEv}
    (ha : SimO P ws lv L M a w s (b.flatMap (itOfs lv) ++ R) la w1)
    (hb : SimO P ws lv L M b w1 (nxt πP L τP a s) R lb w2) :
    SimO P ws lv L M (a ++ b) w s R (la ++ lb) w2 := by
  obtain ⟨-, e1, p1⟩ := ha
  obtain ⟨i2, e2, p2⟩ := hb
  refine ⟨by rw [nxt_append]; exact i2, by rw [segV_append, List.map_append]; exact List.rel_append e1 e2, ?_⟩
  intro x g hm
  rcases List.mem_append.mp hm with hm | hm
  · exact p1 x g hm
  · exact p2 x g hm

theorem simO_eq {its : List V.Item} {w w' : WS6} {s : AS} {R : List It} {l l' : List QC.OEv} (h : l = l')
    (hs : SimO P ws lv L M its w s R l w') : SimO P ws lv L M its w s R l' w' := h ▸ hs

variable (hS : streamOkL6 P = true) (hw : hashedLen6 P ≤ 8 * ws.length)
  (hM : ∀ j < ws.length, M.k j = laneK ws j) (hpow : PowLanes6 P ws)

include hS hw hM hpow in
/-- **Plain items** on the opening slots (`bl` of their `layItems`). -/
theorem simO_plain (its : List V.Item) (hp : ∀ it ∈ its, plainB it = true) {w : WS6} {s : AS} {R : List It}
    (h : Inv P ws lv w s (its.flatMap (itOfs lv) ++ R)) :
    SimO P ws lv L M its w s R (QC.bl (layItems its (laneW P w))) (walk lv w (its.flatMap (itOfs lv))).2 ∧
      layEnd its (laneW P w) = laneW P (walk lv w (its.flatMap (itOfs lv))).2 := by
  obtain ⟨i1, e1, -, p1, l1, -, -⟩ := simPart lv L hS hw hM hpow its hp h
  exact ⟨⟨i1, QC.oevMatch_bl.mpr e1, QC.powLayO_bl.mpr p1⟩, l1⟩

/-- **A cap**: the value `.cap ht wd`, the slot `.c ht wd`. -/
theorem simO_cap (i : ℕ) (hcap : V.capOfL L (L.getD i default).ht (L.getD i default).wd = (lv i).lv)
    {w : WS6} {s : AS} {R : List It} (h : Inv P ws lv w s (itOfs lv (.cap i) ++ R)) :
    SimO P ws lv L M [.cap i] w s R [.c (L.getD i default).ht (L.getD i default).wd]
      (walk lv w ([V.Item.cap i].flatMap (itOfs lv))).2 ∧
      (walk lv w ([V.Item.cap i].flatMap (itOfs lv))).2.i = w.i ∧
      (walk lv w ([V.Item.cap i].flatMap (itOfs lv))).2.pend = w.pend + 32 * 2 ^ (lv i).lv := by
  obtain ⟨i1, hv, q1, d1⟩ := sim_cap lv L i hcap h
  refine ⟨⟨i1, ?_, ?_⟩, q1, d1⟩
  · rw [hv]
    exact List.Forall₂.cons ⟨rfl, rfl⟩ List.Forall₂.nil
  · intro a g hm; simp at hm

end SimO

/-! ## The entries of an opening -/

theorem len_flatMap_range {α : Type} (g : ℕ → List α) (c : ℕ) (hg : ∀ k, (g k).length = c) :
    ∀ t, ((List.range t).flatMap g).length = t * c
  | 0 => by simp
  | t + 1 => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
      len_flatMap_range g c hg t, hg, Nat.succ_mul]

theorem getD_flatMap_range {α : Type} [Inhabited α] (g : ℕ → List α) (c : ℕ) (hg : ∀ k, (g k).length = c) :
    ∀ (t k m : ℕ), k < t → m < c → ((List.range t).flatMap g).getD (k * c + m) default = (g k).getD m default
  | 0, _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | t + 1, k, m, hk, hm => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hlen := len_flatMap_range g c hg t
    by_cases hkt : k < t
    · have : (k + 1) * c ≤ t * c := Nat.mul_le_mul_right _ hkt
      rw [List.getD_append _ _ _ _ (by rw [hlen]; rw [Nat.succ_mul] at this; omega)]
      exact getD_flatMap_range g c hg t k m hkt hm
    · have hk' : k = t := by omega
      subst hk'
      rw [List.getD_append_right _ _ _ _ (by rw [hlen]; omega), hlen, Nat.add_sub_cancel_left]

section Open

variable {P : List PE6} {ws : List Word} {lv : ℕ → Lv} {L : List V.Lev} {M : Mem}

set_option hygiene false in
local notation "τP" => decode6 P ws
set_option hygiene false in
local notation "πP" => reassemble6 P (decode6 P ws)

variable (hS : streamOkL6 P = true) (hw : hashedLen6 P ≤ 8 * ws.length)
  (hM : ∀ j < ws.length, M.k j = laneK ws j)

include hw in
theorem contrib_leaf {n : ℕ} (hn : n < P.length) {len : ℕ} (hg : P.getD n default = ⟨.leaf, len⟩) :
    (bodyTo τP P (n + 1)).length = (bodyTo τP P n).length + len := by
  rw [Lvm6.Node.bodyTo_succ, List.length_append, hg]
  simp only [contrib6]
  have hB := hB6 hw hn
  rw [hg] at hB
  rw [bl_qOf6 P ws hn, List.length_take, List.length_drop, hg]
  simp only at hB ⊢
  omega

include hw in
theorem contrib_node {n : ℕ} (hn : n < P.length) {pd sh h lvl : ℕ} {cap : Option (ℕ × ℕ × ℕ)}
    (hg : P.getD n default = ⟨.node pd sh h lvl cap, 64⟩) :
    (bodyTo τP P (n + 1)).length = (bodyTo τP P n).length + 32 := by
  rw [Lvm6.Node.bodyTo_succ, List.length_append, hg]
  have hB := hB6 hw hn
  rw [hg] at hB
  have hq : (bl (qOf τP n)).length = 64 := by
    rw [bl_qOf6 P ws hn, List.length_take, List.length_drop, hg]; simp only at hB ⊢; omega
  simp only [contrib6]
  split <;> simp [hq]

include hS hw in
/-- A leaf entry's contribution is its query: byte `y` is stream byte `8 · eLane6 n + 8 + y`. -/
theorem pi_leaf {n : ℕ} (h1 : 1 ≤ n) (hn : n < P.length) {len : ℕ} (hg : P.getD n default = ⟨.leaf, len⟩)
    {y : ℕ} (hy : y < len) :
    (bl πP).getD ((bodyTo τP P n).length + y) 0 = (wordsBytes ws).getD (8 * eLane6 P n + 8 + y) 0 := by
  obtain ⟨R, hR⟩ := body_at τP P hn
  have hq := bl_qOf6 P ws hn
  have hB := hB6 hw hn
  rw [hg] at hB hq
  have hc : contrib6 τP n (P.getD n default) = bl (qOf τP n) := by rw [hg]; rfl
  have hlen : y < (bl (qOf τP n)).length := by
    rw [hq, List.length_take, List.length_drop]; simp only at hB ⊢; omega
  rw [← Lvm.VEq.getD_drop_bytes, hR, hc, List.getD_append _ _ _ _ hlen, hq,
    List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hy, List.getElem?_drop,
    ← List.getD_eq_getElem?_getD, bOff6_eq hS h1 hn.le]

include hS hw in
/-- The lanes and body bytes of `k` openings (a leaf of `lf` bytes, `p` nodes each). -/
theorem open_geo {n0 : ℕ} (h1 : 1 ≤ n0) {es rest : List PE6} {lf p t : ℕ} (hd : P.drop n0 = es ++ rest)
    (hlen : es.length = t * (1 + p))
    (hes : ∀ k < t, ∀ m < 1 + p, ∃ e, es.getD (k * (1 + p) + m) default = e ∧
      (m = 0 → e = ⟨.leaf, lf⟩) ∧ (0 < m → ∃ pd sh h lvl cap, e = ⟨.node pd sh h lvl cap, 64⟩)) :
    ∀ k ≤ t, eLane6 P (n0 + k * (1 + p)) = eLane6 P n0 + k * (5 + lf / 8 + 13 * p) ∧
      (bodyTo τP P (n0 + k * (1 + p))).length = (bodyTo τP P n0).length + k * (lf + 32 * p) := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have hb : ∀ m ≤ p, k * (1 + p) + m < es.length := by
      intro m hm
      rw [hlen]
      have : (k + 1) * (1 + p) ≤ t * (1 + p) := Nat.mul_le_mul_right _ hk
      rw [Nat.succ_mul] at this
      omega
    have inner : ∀ m ≤ p, eLane6 P (n0 + k * (1 + p) + 1 + m) = eLane6 P (n0 + k * (1 + p)) + 5 + lf / 8 + 13 * m ∧
        (bodyTo τP P (n0 + k * (1 + p) + 1 + m)).length = (bodyTo τP P (n0 + k * (1 + p))).length + lf + 32 * m := by
      intro m hm
      induction m with
      | zero =>
        obtain ⟨e, he, hl, -⟩ := hes k (by omega) 0 (by omega)
        have hl' := hl rfl
        subst hl'
        obtain ⟨hn, hg⟩ := getD_of_drop' hd (j := k * (1 + p) + 0) (hb 0 (by omega))
        rw [he] at hg
        rw [Nat.add_zero] at hn hg
        have := eLane6_succ hS (i := n0 + k * (1 + p)) (by omega) hn
        rw [hg] at this
        simp only at this
        show eLane6 P (n0 + k * (1 + p) + 1) = _ ∧ (bodyTo τP P (n0 + k * (1 + p) + 1)).length = _
        constructor
        · rw [this]; omega
        · rw [contrib_leaf hw hn hg]; omega
      | succ m ihm =>
        obtain ⟨a1, a2⟩ := ihm (by omega)
        obtain ⟨e, he, -, hn2⟩ := hes k (by omega) (m + 1) (by omega)
        obtain ⟨pd, sh, h, lvl, cap, rfl⟩ := hn2 (by omega)
        obtain ⟨hn, hg⟩ := getD_of_drop' hd (j := k * (1 + p) + (m + 1)) (hb (m + 1) hm)
        rw [he] at hg
        have e : n0 + (k * (1 + p) + (m + 1)) = n0 + k * (1 + p) + 1 + m := by omega
        rw [e] at hn hg
        have := eLane6_succ hS (i := n0 + k * (1 + p) + 1 + m) (by omega) hn
        rw [hg] at this
        simp only at this
        have e2 : n0 + k * (1 + p) + 1 + (m + 1) = n0 + k * (1 + p) + 1 + m + 1 := by omega
        rw [e2]
        constructor
        · rw [this, a1]; omega
        · rw [contrib_node hw hn hg, a2]; omega
    obtain ⟨b1, b2⟩ := inner p le_rfl
    have e3 : n0 + (k + 1) * (1 + p) = n0 + k * (1 + p) + 1 + p := by rw [Nat.succ_mul]; omega
    have m1 : (k + 1) * (5 + lf / 8 + 13 * p) = k * (5 + lf / 8 + 13 * p) + (5 + lf / 8 + 13 * p) :=
      Nat.succ_mul _ _
    have m2 : (k + 1) * (lf + 32 * p) = k * (lf + 32 * p) + (lf + 32 * p) := Nat.succ_mul _ _
    rw [e3, b1, b2, ih1, ih2, m1, m2]
    constructor <;> omega

end Open

/-! ## An opening -/

section OpenStep

variable {P : List PE6} {ws : List Word} {lv : ℕ → Lv} {L : List V.Lev} {M : Mem}

set_option hygiene false in
local notation "τP" => decode6 P ws
set_option hygiene false in
local notation "πP" => reassemble6 P (decode6 P ws)

theorem inv_congr {w : WS6} {s s' : AS} {R : List It} (h2 : s'.2 = s.2) (ho : s'.1.off = s.1.off)
    (h : Inv P ws lv w s R) : Inv P ws lv w s' R := by
  obtain ⟨a, b, c, d, e, f, g⟩ := h
  exact ⟨h2.trans a, b, ho.trans c, d, e, f, g⟩

/-- The entries of `openPlan6`: a leaf, then `path` nodes, per opening. -/
theorem openPlan6_entries (Lv0 : Lv) (pd0 ce co : ℕ) :
    (openPlan6 Lv0 pd0 ce co).length = Lv0.t * (1 + Lv0.path) ∧
    ∀ k < Lv0.t, ∀ m < 1 + Lv0.path, ∃ e, (openPlan6 Lv0 pd0 ce co).getD (k * (1 + Lv0.path) + m) default = e ∧
      (m = 0 → e = ⟨.leaf, Lv0.leaf⟩) ∧ (0 < m → ∃ pd sh h lvl cap, e = ⟨.node pd sh h lvl cap, 64⟩) := by
  have hg : ∀ j, ((fun j ↦ (⟨.leaf, Lv0.leaf⟩ : PE6) :: (List.range Lv0.path).map fun lvl ↦
      (⟨.node (pd0 + j / ppa Lv0.ht) (j % ppa Lv0.ht * Lv0.ht) Lv0.ht lvl
        (if lvl + 1 = Lv0.path then some (ce, co, Lv0.path) else none), 64⟩ : PE6)) j).length = 1 + Lv0.path := by
    intro j; simp [Nat.add_comm]
  refine ⟨len_flatMap_range _ _ hg _, fun k hk m hm ↦ ⟨_, getD_flatMap_range _ _ hg _ k m hk hm, ?_, ?_⟩⟩
  · rintro rfl; rfl
  · intro hm0
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_map,
      List.getElem?_range (show m' < Lv0.path by omega), Option.map_some, Option.getD_some]
    exact ⟨_, _, _, _, _, rfl⟩

variable (hS : streamOkL6 P = true) (hw : hashedLen6 P ≤ 8 * ws.length)
  (hM : ∀ j < ws.length, M.k j = laneK ws j)

include hS hw hM in
/-- **An opening** of commitment `i` (its cap of shape `(ht, wd)` read, `t` positions): the value
`.rows i ps r` with `r` the rows the opening slot reads at lane `laneW w − 4` (`openRows lev wd`). -/
theorem simO_open (i : ℕ) {lev : Level} {wd o : ℕ} {w : WS6} {s : AS} {R : List It}
    (h : Inv P ws lv w s (itOfs lv (.open i) ++ R)) (hps : s.1.ps.length = (lv i).t)
    (hcap : s.1.caps[i]? = some (o, (L.getD i default).ht, wd))
    (hht : (L.getD i default).ht = (lv i).ht) (hcl : V.capOfL L (L.getD i default).ht wd = (lv i).lv)
    (hlf : 8 * min (V.occL L (L.getD i default).ht wd) wd = (lv i).leaf)
    (hlev : lev.leafB = (lv i).leaf ∧ lev.ht = (lv i).ht ∧ lev.lv = (lv i).lv) :
    ∃ w', SimO P ws lv L M [.open i] w s R [.o (oldOpenRows lev wd (laneW P w - 4) (lv i).t)] w' ∧
      laneW P w' = laneW P w + (lv i).t * QC.openStride lev := by
  obtain ⟨h2, hi2, hoff, h8, hdrop, hok, hpe⟩ := h
  have hok' := walk_ok lv _ R hok
  cases hf : w.caps.find? (·.1 == i) with
  | none =>
    exfalso
    simp [walkIt, hf] at hok'
  | some x =>
    obtain ⟨l, ce, co, nb⟩ := x
    have hwi : walkIt lv w (.open i) = (openPlan6 (lv i) (w.i - 1 - (lv i).gap - ((lv i).d - 1)) ce co,
        { w with i := w.i + (lv i).t * (1 + (lv i).path), run := 0,
                 ok := w.ok && w.pend == 0 && w.pcaps.isEmpty && decide (1 ≤ (lv i).d) &&
                   decide ((lv i).d + (lv i).gap = w.run) && decide (1 ≤ (lv i).path) &&
                   decide ((lv i).lv ≤ (lv i).ht) && decide (1 ≤ (lv i).ht) && decide ((lv i).ht ≤ 128) &&
                   decide (nb = 32 * 2 ^ (lv i).lv) }) := by
      simp only [walkIt, hf]
    rw [hwi] at hok'
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok'
    have hp0 : w.pend = 0 := hok'.1.1.1.1.1.1.1.1.2
    have hpath : 1 ≤ (lv i).path := hok'.1.1.1.1.2
    set Lv0 := lv i with hLv0
    obtain ⟨hlenE, hes⟩ := openPlan6_entries Lv0 (w.i - 1 - Lv0.gap - (Lv0.d - 1)) ce co
    have hdrop' : P.drop w.i = openPlan6 Lv0 (w.i - 1 - Lv0.gap - (Lv0.d - 1)) ce co ++
        (walk lv (walkIt lv w (.open i)).2 R).1 := by
      rw [hdrop, show itOfs lv (.open i) ++ R = It.open i :: R from rfl, walk_cons, hwi]
    have geo := open_geo hS hw (n0 := w.i) (by omega) hdrop' hlenE hes
    obtain ⟨gE, gB⟩ := geo Lv0.t le_rfl
    -- V1's side
    have hpe' : Lv0.path = (L.getD i default).ht - V.capOfL L (L.getD i default).ht wd := by
      rw [hcl, hht]; rfl
    have hopn : opnB L (L.getD i default).ht wd = Lv0.leaf + 32 * Lv0.path := by
      rw [opnB, hlf, hpe']
    have hv : segV πP L τP [.open i] s = [V.NV.val πP (.rows i s.1.ps wd (V.occL L (L.getD i default).ht wd)
        (8 * min (V.occL L (L.getD i default).ht wd) wd)
        ((List.range s.1.ps.length).map fun j ↦ s.1.off + j * opnB L (L.getD i default).ht wd))] := by
      rw [segV_one]
      show ((((PA πP L τP).opn i (clr s)).1.acc.map (V.NV.val πP)).reverse = _)
      simp only [PA, clr, hcap]
      rfl
    have hn : nxt πP L τP [.open i] s = (aOpn L i (L.getD i default).ht wd s.1,
        s.2 + s.1.ps.length * (1 + ((L.getD i default).ht - V.capOfL L (L.getD i default).ht wd))) := by
      rw [nxt_one]
      show (PA πP L τP).opn i s = _
      simp only [PA, hcap]
    rw [hopn] at hv
    refine ⟨(walkIt lv w (.open i)).2, ⟨⟨?_, ?_, ?_, ?_, ?_, hok, hpe⟩, ?_, ?_⟩, ?_⟩
    · rw [hn, hwi]; show s.2 + _ = w.i + _; rw [h2, hps, ← hpe']
    · rw [hwi]; show 2 ≤ w.i + _; omega
    · rw [hn, hwi]
      show s.1.off + s.1.ps.length * opnB L _ wd = (bodyTo τP P (w.i + Lv0.t * (1 + Lv0.path))).length + w.pend
      rw [hps, hopn, hoff, gB, hp0]; ring
    · rw [hwi]; show w.pend % 8 = 0; exact h8
    · have hds := drop_step lv (P := P) (x := .open i) (R := R) hdrop (by
        rw [hwi]; show w.i + (openPlan6 _ _ _ _).length = w.i + Lv0.t * (1 + Lv0.path); rw [hlenE])
      exact hds
    · rw [hv]
      refine List.Forall₂.cons ?_ List.Forall₂.nil
      show _ = QC.rowsOf M _
      simp only [QC.rowsOf, oldOpenRows, List.map_map]
      apply List.ext_getElem (by simp [hps])
      intro k hk1 hk2
      simp only [List.length_map, List.length_range] at hk1
      rw [hps] at hk1
      simp only [List.getElem_map, List.getElem_range, Function.comp]
      -- one row
      have hm8 : min (V.occL L (L.getD i default).ht wd) wd = lev.leafB / 8 := by
        rw [hlev.1, ← hlf]; omega
      simp only [Lvm.FS.padRowOf, hm8, oldOpenRow, List.map_append, List.map_replicate, List.map_map]
      congr 1
      simp only [Lvm.FS.rowOf]
      · apply List.map_congr_left
        intro jj hjj
        simp only [List.mem_range] at hjj
        simp only [Function.comp, QC.lw]
        -- the entry `w.i + k (1 + Lv0.path)` is the `k`-th leaf
        obtain ⟨gEk, gBk⟩ := geo k hk1.le
        obtain ⟨e, he, hl, -⟩ := hes k hk1 0 (by omega)
        have hl' := hl rfl; subst hl'
        obtain ⟨hnk, hgk⟩ := getD_of_drop' hdrop' (j := k * (1 + Lv0.path) + 0) (by
          rw [hlenE]; have : (k + 1) * (1 + Lv0.path) ≤ Lv0.t * (1 + Lv0.path) := Nat.mul_le_mul_right _ hk1
          rw [Nat.succ_mul] at this; omega)
        rw [he, Nat.add_zero] at hgk
        rw [Nat.add_zero] at hnk
        have hlen := eLane6_bound hS hw (i := w.i + k * (1 + Lv0.path)) (by omega) hnk
        rw [hgk] at hlen
        simp only at hlen
        have hjl : 8 * jj + 8 ≤ Lv0.leaf := by rw [← hlev.1]; omega
        have hstr : QC.openStride lev = 5 + Lv0.leaf / 8 + 13 * Lv0.path := by
          simp only [QC.openStride, hlev.1, hlev.2.1, hlev.2.2, Lv.path]; omega
        have hlw : laneW P w = eLane6 P w.i + 5 := by simp only [laneW, hp0]
        rw [lk_lane hM (by rw [hlw, hstr]; omega)]
        refine (kOf_lane (by rw [hlw, hstr]; omega) fun x hx ↦ ?_)
        rw [getD_take_drop _ _ _ _ hx, getD_take_drop _ _ _ _ (by omega), hoff, hp0,
          show (bodyTo τP P w.i).length + 0 + k * (Lv0.leaf + 32 * Lv0.path) + (8 * jj + x) =
            (bodyTo τP P (w.i + k * (1 + Lv0.path))).length + (8 * jj + x) by rw [gBk]; ring,
          pi_leaf hS hw (by omega) hnk hgk (by omega), gEk]
        congr 1
        rw [hlw, hstr]
        omega
    · intro a g hm; simp at hm
    · simp only [laneW, hwi, hp0]
      show eLane6 P (w.i + Lv0.t * (1 + Lv0.path)) + 5 + 0 / 8 = _
      rw [gE]
      simp only [QC.openStride, hlev.1, hlev.2.1, hlev.2.2, Lv.path]
      ring_nf

include hS hw hM in
/-- **A position group** `pos i g` as `G g, D (d − 1)` (values, cursor and entry). -/
theorem simO_pos (hpow : PowLanes6 P ws) (i g : ℕ) {w : WS6} {s : AS} {R : List It}
    (hd : V.Lev.draws (L.getD i default) = (lv i).d) (hp1 : 1 ≤ V.Lev.per (L.getD i default))
    (ht1 : 1 ≤ (L.getD i default).t) (h : Inv P ws lv w s (itOfs lv (.pos i g) ++ R)) :
    SimO P ws lv L M [.pos i g] w s R (QC.bl (layItems [.G g, .D ((lv i).d - 1)] (laneW P w)))
        (walk lv w ([V.Item.G g, .D ((lv i).d - 1)].flatMap (itOfs lv))).2 ∧
      layEnd [.G g, .D ((lv i).d - 1)] (laneW P w) =
        laneW P (walk lv w ([V.Item.G g, .D ((lv i).d - 1)].flatMap (itOfs lv))).2 := by
  have hd1 : 1 ≤ (lv i).d := by rw [← hd]; exact le_max_left _ _
  obtain ⟨⟨i1, e1, p1⟩, l1⟩ := simO_plain hS hw hM hpow (L := L) [.G g, .D ((lv i).d - 1)]
    (by intro it hit; simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
        rcases hit with rfl | rfl <;> rfl) (R := R) h
  obtain ⟨v1, n1, -, -⟩ := item_pos πP L τP (i := i) (g := g) hp1 ht1 s
  have hseg : segV πP L τP [.pos i g] s = segV πP L τP [.G g, .D ((lv i).d - 1)] s := by
    rw [v1, segV_cons, (item_G πP L τP g s).1, (item_D πP L τP _ _).1, (item_G πP L τP g s).2.2, hd]
    rw [show (lv i).d = ((lv i).d - 1) + 1 by omega, List.range_succ_eq_map]
    simp only [Nat.add_sub_cancel, List.map_cons, List.map_map, Nat.add_zero, List.cons_append]
    congr 2
    apply List.map_congr_left
    intro x _
    simp only [Function.comp]
    congr 3
    omega
  have hoff : (nxt πP L τP [.pos i g] s).1.off = (nxt πP L τP [.G g, .D ((lv i).d - 1)] s).1.off := by
    rw [nxt_cons πP L τP (.G g) [.D ((lv i).d - 1)] s, (item_D πP L τP _ _).2.1, (item_G πP L τP g s).2.1, nxt_one]
    show (V.Prims.posRest (PA πP L τP) _ _ _).1.off = _
    rw [posRest_off]; rfl
  have h2 : (nxt πP L τP [.pos i g] s).2 = (nxt πP L τP [.G g, .D ((lv i).d - 1)] s).2 := by
    rw [n1, nxt_cons πP L τP (.G g) [.D ((lv i).d - 1)] s, (item_D πP L τP _ _).2.2, (item_G πP L τP g s).2.2, hd]
    omega
  exact ⟨⟨inv_congr h2 hoff i1, by rw [hseg]; exact e1, p1⟩, l1⟩

end OpenStep

/-! ## One level, generic in its parameters -/

/-- **A mid level's parameters** (FORMAT6 §6.6 `levelPart j`; CC's `layRounds`, `layTail`). -/
structure MidP where
  /-- The level's index. -/
  j : ℕ
  /-- The fold rounds' grind and their number (`= nh`, the high part's scalars). -/
  g : ℕ
  ℓ : ℕ
  /-- The OOD group's further draws, the query group's further draws, the openings. -/
  ko : ℕ
  kq : ℕ
  t : ℕ
  /-- The OOD and query grinds. -/
  gO : ℕ
  gQ : ℕ
  /-- The next commitment's height, width and cap level. -/
  ht : ℕ
  wd : ℕ
  lvN : ℕ
  /-- This commitment's width and level. -/
  wdI : ℕ
  lev : Level

/-- The rounds, the high part, and the pre-cap bind (plain). -/
def MidP.pre (q : MidP) : List V.Item := rep q.ℓ [.E 4, .G q.g, .D 1] ++ [.E q.ℓ, .B]

/-- The bind, the OOD group and `y` (plain). -/
def MidP.ood (q : MidP) : List V.Item := [.B, .G q.gO, .D q.ko, .E 1]

/-- **The level's items** (V1's schedule). -/
def MidP.items (q : MidP) : List V.Item :=
  q.pre ++ ([.cap (q.j + 1)] ++ (q.ood ++ ([.pos q.j q.gQ] ++ ([.D 1] ++ [.open q.j]))))

/-- **The level's opening slots** from lane `a` (CC's `layRounds`, `layTail`). -/
def MidP.lay (q : MidP) (a : ℕ) : List QC.OEv :=
  QC.layRounds q.g q.ℓ a ++ QC.layTail q.ℓ q.ko q.kq q.t q.lev q.wdI q.ht q.wd q.lvN q.gO q.gQ (a + 27 * q.ℓ)

def rowTail (nh ko kq count : Nat) (lev : Level)
    (wdI ht wd lvN gO gQ a : Nat) : List QC.OEv :=
  let a1 := a + 2 * nh
  let a2 := a1 + 9 + 4 * 2 ^ lvN
  QC.bl (layItems [.E nh] a) ++ [.b (.d a1 0)] ++ [.c ht wd] ++ [.b (.d a2 0)] ++
    QC.bl (layItems [.G gO, .D ko, .E 1, .G gQ, .D (kq + 1)] (a2 + 9)) ++
    [.o (oldOpenRows lev wdI (QC.tailOpenAt nh ko kq lvN a - 4) count)]

def MidP.rowLay (q : MidP) (a : Nat) : List QC.OEv :=
  QC.layRounds q.g q.ℓ a ++ rowTail q.ℓ q.ko q.kq q.t q.lev
    q.wdI q.ht q.wd q.lvN q.gO q.gQ (a + 27 * q.ℓ)

/-- The lane after the level (after its openings). -/
def MidP.aEnd (q : MidP) (a : ℕ) : ℕ :=
  QC.tailOpenAt q.ℓ q.ko q.kq q.lvN (a + 27 * q.ℓ) + q.t * QC.openStride q.lev

/-- **What a mid level's parameters must meet** against V1's levels `L` and CA's `lv`. -/
structure MidOk (L : List V.Lev) (lv : ℕ → Lv) (q : MidP) : Prop where
  draws : V.Lev.draws (L.getD q.j default) = (lv q.j).d
  kq : q.kq + 1 = (lv q.j).d
  per : 1 ≤ V.Lev.per (L.getD q.j default)
  tL : (L.getD q.j default).t = q.t
  tv : (lv q.j).t = q.t
  t1 : 1 ≤ q.t
  htI : (L.getD q.j default).ht = (lv q.j).ht
  wdI : (L.getD q.j default).wd = q.wdI
  capI : V.capOfL L (L.getD q.j default).ht q.wdI = (lv q.j).lv
  leafI : 8 * min (V.occL L (L.getD q.j default).ht q.wdI) q.wdI = (lv q.j).leaf
  levLeaf : q.lev.leafB = (lv q.j).leaf
  levHt : q.lev.ht = (lv q.j).ht
  levLv : q.lev.lv = (lv q.j).lv
  htN : (L.getD (q.j + 1) default).ht = q.ht
  wdN : (L.getD (q.j + 1) default).wd = q.wd
  capN : V.capOfL L q.ht q.wd = (lv (q.j + 1)).lv
  lvN : (lv (q.j + 1)).lv = q.lvN

theorem layEnd_append : ∀ (l₁ l₂ : List V.Item) (a : ℕ), layEnd (l₁ ++ l₂) a = layEnd l₂ (layEnd l₁ a)
  | [], _, _ => rfl
  | it :: its, l₂, a => by
    rw [List.cons_append, layEnd_cons, layEnd_append its l₂, layEnd_cons it its]

theorem rep_cons (n : ℕ) (l : List V.Item) : rep (n + 1) l = l ++ rep n l := by
  simp [rep, List.replicate_succ]

theorem layRounds_eq (g : ℕ) : ∀ ℓ a, QC.layRounds g ℓ a = QC.bl (layItems (rep ℓ [.E 4, .G g, .D 1]) a) ∧
    layEnd (rep ℓ [.E 4, .G g, .D 1]) a = a + 27 * ℓ
  | 0, a => ⟨rfl, rfl⟩
  | ℓ + 1, a => by
    obtain ⟨h1, h2⟩ := layRounds_eq g ℓ (a + 27)
    rw [rep_cons, layItems_append, layEnd_append]
    refine ⟨?_, ?_⟩
    · show QC.layRound g a ++ QC.layRounds g ℓ (a + 27) = _
      rw [h1, QC.bl, QC.bl, List.map_append]
      rfl
    · show layEnd _ (a + 4 * 2 + 10 + 9 * 1) = _
      rw [h2]; ring

theorem layItems_GD_succ (g k b : ℕ) : layItems [.G g, .D (k + 1)] b =
    layItems [.G g, .D k] b ++ layItems [.D 1] (layEnd [.G g, .D k] b) := by
  simp [layItems, layEnd, List.range_succ]

theorem layItems_B_cons (r : List V.Item) (x : ℕ) : layItems (.B :: r) x = [.d x 0] ++ layItems r (x + 9) := rfl
theorem layEnd_B_cons (r : List V.Item) (x : ℕ) : layEnd (.B :: r) x = layEnd r (x + 9) := rfl

/-- **CC's level slots, piece by piece** (the lanes of the pieces as `layEnd`s). -/
theorem MidP.rowLay_eq (q : MidP) (a : ℕ) : q.rowLay a =
    QC.bl (layItems q.pre a) ++ ([.c q.ht q.wd] ++ (QC.bl (layItems q.ood (layEnd q.pre a + 4 * 2 ^ q.lvN)) ++
      (QC.bl (layItems [.G q.gQ, .D q.kq] (layEnd q.ood (layEnd q.pre a + 4 * 2 ^ q.lvN))) ++
      (QC.bl (layItems [.D 1] (layEnd [.G q.gQ, .D q.kq] (layEnd q.ood (layEnd q.pre a + 4 * 2 ^ q.lvN)))) ++
      [.o (oldOpenRows q.lev q.wdI (layEnd [.D 1] (layEnd [.G q.gQ, .D q.kq]
        (layEnd q.ood (layEnd q.pre a + 4 * 2 ^ q.lvN))) - 4) q.t)])))) := by
  obtain ⟨r1, r2⟩ := layRounds_eq q.g q.ℓ a
  have hpre : layEnd q.pre a = a + 27 * q.ℓ + 2 * q.ℓ + 9 := by
    rw [MidP.pre, layEnd_append, r2]; rfl
  have ft : QC.tailOpenAt q.ℓ q.ko q.kq q.lvN (a + 27 * q.ℓ) = layEnd [.D 1] (layEnd [.G q.gQ, .D q.kq]
      (layEnd q.ood (a + 27 * q.ℓ + 2 * q.ℓ + 9 + 4 * 2 ^ q.lvN))) := by
    simp only [QC.tailOpenAt, MidP.ood, layEnd]; ring
  rw [hpre, MidP.rowLay, r1, rowTail]
  rw [ft, show [V.Item.G q.gO, .D q.ko, .E 1, .G q.gQ, .D (q.kq + 1)] =
    [V.Item.G q.gO, .D q.ko, .E 1] ++ [.G q.gQ, .D (q.kq + 1)] from rfl, layItems_append, layItems_GD_succ,
    MidP.pre, layItems_append, r2, show [V.Item.E q.ℓ, .B] = [V.Item.E q.ℓ] ++ [.B] from rfl, layItems_append,
    MidP.ood, layItems_B_cons, layEnd_B_cons]
  simp only [QC.bl, layItems, layEnd, List.map_append, List.append_assoc, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append]

/-- **CC's level end lane** is the pieces'. -/
theorem MidP.aEnd_eq (q : MidP) (a : ℕ) : q.aEnd a = layEnd [.D 1] (layEnd [.G q.gQ, .D q.kq]
    (layEnd q.ood (layEnd q.pre a + 4 * 2 ^ q.lvN))) + q.t * QC.openStride q.lev := by
  obtain ⟨-, r2⟩ := layRounds_eq q.g q.ℓ a
  rw [MidP.aEnd, MidP.pre, layEnd_append, r2]
  simp only [MidP.ood, layEnd, QC.tailOpenAt]
  ring

/-- **A final level's parameters** (`levelPart` of the last level; CC's `layFin`). -/
structure FinP where
  j : ℕ
  g : ℕ
  ℓ : ℕ
  nf : ℕ
  kq : ℕ
  t : ℕ
  gq : ℕ
  gT : ℕ
  κ : ℕ
  wdI : ℕ
  lev : Level

def FinP.pre (q : FinP) : List V.Item := rep q.ℓ [.E 4, .G q.g, .D 1] ++ [.E q.nf, .B]
def FinP.tl (q : FinP) : List V.Item := rep q.κ (rnd 2 q.gT)
def FinP.items (q : FinP) : List V.Item := q.pre ++ ([.pos q.j q.gq] ++ ([.open q.j] ++ q.tl))
def FinP.lay (q : FinP) (a : ℕ) : List QC.OEv :=
  QC.layFin q.nf q.kq q.t q.κ q.lev q.wdI q.g q.gq q.gT q.ℓ a

structure FinOk (L : List V.Lev) (lv : ℕ → Lv) (q : FinP) : Prop where
  draws : V.Lev.draws (L.getD q.j default) = (lv q.j).d
  kq : q.kq + 1 = (lv q.j).d
  per : 1 ≤ V.Lev.per (L.getD q.j default)
  tL : (L.getD q.j default).t = q.t
  tv : (lv q.j).t = q.t
  t1 : 1 ≤ q.t
  htI : (L.getD q.j default).ht = (lv q.j).ht
  wdI : (L.getD q.j default).wd = q.wdI
  capI : V.capOfL L (L.getD q.j default).ht q.wdI = (lv q.j).lv
  leafI : 8 * min (V.occL L (L.getD q.j default).ht q.wdI) q.wdI = (lv q.j).leaf
  levLeaf : q.lev.leafB = (lv q.j).leaf
  levHt : q.lev.ht = (lv q.j).ht
  levLv : q.lev.lv = (lv q.j).lv

def rowFin (nf kq count κ : Nat) (lev : Level) (wdI g gq gT ℓ a : Nat) : List QC.OEv :=
  QC.layRounds g ℓ a ++ QC.bl (layItems [.E nf, .B, .G gq, .D kq] (a + 27 * ℓ)) ++
    [.o (oldOpenRows lev wdI (QC.finOpenAt nf kq ℓ a - 4) count)] ++
    QC.bl (layItems (rep κ (rnd 2 gT)) (QC.finOpenAt nf kq ℓ a + count * QC.openStride lev))

def FinP.rowLay (q : FinP) (a : Nat) : List QC.OEv :=
  rowFin q.nf q.kq q.t q.κ q.lev q.wdI q.g q.gq q.gT q.ℓ a

theorem FinP.rowLay_eq (q : FinP) (a : ℕ) : q.rowLay a =
    QC.bl (layItems q.pre a) ++ (QC.bl (layItems [.G q.gq, .D q.kq] (layEnd q.pre a)) ++
      ([.o (oldOpenRows q.lev q.wdI (layEnd [.G q.gq, .D q.kq] (layEnd q.pre a) - 4) q.t)] ++
      QC.bl (layItems q.tl (layEnd [.G q.gq, .D q.kq] (layEnd q.pre a) + q.t * QC.openStride q.lev)))) := by
  obtain ⟨r1, r2⟩ := layRounds_eq q.g q.ℓ a
  have hpre : layEnd q.pre a = a + 27 * q.ℓ + 2 * q.nf + 9 := by
    rw [FinP.pre, layEnd_append, r2]; rfl
  have f1 : QC.finOpenAt q.nf q.kq q.ℓ a = layEnd [.G q.gq, .D q.kq] (a + 27 * q.ℓ + 2 * q.nf + 9) := by
    simp only [QC.finOpenAt, layEnd]
  have f2 : layEnd [.E q.nf, .B] (a + 27 * q.ℓ) = a + 27 * q.ℓ + 2 * q.nf + 9 := by simp only [layEnd]
  rw [hpre, FinP.rowLay, rowFin, r1, f1, show [V.Item.E q.nf, .B, .G q.gq, .D q.kq] =
    [V.Item.E q.nf, .B] ++ [.G q.gq, .D q.kq] from rfl, layItems_append, f2, FinP.pre, layItems_append, r2]
  simp only [QC.bl, List.map_append, List.append_assoc, FinP.tl]

section Level

variable {P : List PE6} {ws : List Word} {lv : ℕ → Lv} {L : List V.Lev} {M : Mem}

set_option hygiene false in
local notation "τP" => decode6 P ws
set_option hygiene false in
local notation "πP" => reassemble6 P (decode6 P ws)

variable (hS : streamOkL6 P = true) (hw : hashedLen6 P ≤ 8 * ws.length)
  (hM : ∀ j < ws.length, M.k j = laneK ws j) (hpow : PowLanes6 P ws)

theorem capsSh_plain {its : List V.Item} (h : ∀ it ∈ its, plainB it = true) : its.flatMap (capSh L) = [] := by
  rw [List.flatMap_eq_nil_iff]
  intro it hit
  have := h it hit
  cases it <;> simp_all [plainB, capSh]

theorem caps_at {l : List (ℕ × ℕ × ℕ)} {j : ℕ} {x : ℕ × ℕ} (h : (l.map (·.2))[j]? = some x) :
    ∃ o, l[j]? = some (o, x) := by
  rw [List.getElem?_map] at h
  cases hl : l[j]? with
  | none => rw [hl] at h; simp at h
  | some y => rw [hl] at h; simp at h; exact ⟨y.1, by rw [← h]⟩

theorem pre_plain (ℓ g e : ℕ) : ∀ it ∈ rep ℓ [V.Item.E 4, .G g, .D 1] ++ [.E e, .B], plainB it = true := by
  intro it hit
  rcases List.mem_append.mp hit with hit | hit
  · simp only [rep, List.mem_flatten, List.mem_replicate] at hit
    obtain ⟨_, ⟨-, rfl⟩, hx⟩ := hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl <;> rfl

include hS hw hM hpow in
/-- **One mid level** (generic): V1's values of `q.items` match CC's slots `q.lay (laneW w)`, the simulation
reaches the level's end lane `q.aEnd`, and the level's cap shape is recorded. -/
theorem simO_mid (q : MidP) (hq : MidOk L lv q) {w : WS6} {s : AS} {R : List It}
    (h : Inv P ws lv w s (q.items.flatMap (itOfs lv) ++ R))
    (hc : (s.1.caps.map (·.2))[q.j]? = some ((L.getD q.j default).ht, (L.getD q.j default).wd)) :
    ∃ w', SimO P ws lv L M q.items w s R (q.rowLay (laneW P w)) w' ∧ laneW P w' = q.aEnd (laneW P w) ∧
      (nxt πP L τP q.items s).1.caps.map (·.2) = s.1.caps.map (·.2) ++ [(q.ht, q.wd)] := by
  have hpp : ∀ it ∈ q.pre, plainB it = true := pre_plain q.ℓ q.g q.ℓ
  have hop : ∀ it ∈ q.ood, plainB it = true := by
    intro it hit; simp only [MidP.ood, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl | rfl <;> rfl
  have e1 : q.items.flatMap (itOfs lv) ++ R = q.pre.flatMap (itOfs lv) ++
      (([V.Item.cap (q.j + 1)] ++ (q.ood ++ ([V.Item.pos q.j q.gQ] ++ ([V.Item.D 1] ++ [V.Item.open q.j])))).flatMap (itOfs lv) ++ R) := by
    simp [MidP.items]
  rw [e1] at h
  obtain ⟨S1, l1⟩ := simO_plain hS hw hM hpow (L := L) q.pre hpp h
  have h1 := S1.1
  rw [show ([V.Item.cap (q.j + 1)] ++ (q.ood ++ ([V.Item.pos q.j q.gQ] ++ ([V.Item.D 1] ++ [V.Item.open q.j])))).flatMap (itOfs lv) ++ R =
    itOfs lv (.cap (q.j + 1)) ++ ((q.ood ++ ([V.Item.pos q.j q.gQ] ++ ([V.Item.D 1] ++ [V.Item.open q.j]))).flatMap (itOfs lv) ++ R)
    by simp] at h1
  obtain ⟨S2, q2, d2⟩ := simO_cap (M := M) (q.j + 1) (by rw [hq.htN, hq.wdN]; exact hq.capN) h1
  have h2 := S2.1
  rw [show (q.ood ++ ([V.Item.pos q.j q.gQ] ++ ([V.Item.D 1] ++ [V.Item.open q.j]))).flatMap (itOfs lv) ++ R =
    q.ood.flatMap (itOfs lv) ++ (([V.Item.pos q.j q.gQ] ++ ([V.Item.D 1] ++ [V.Item.open q.j])).flatMap (itOfs lv) ++ R)
    by simp] at h2
  obtain ⟨S3, l3⟩ := simO_plain hS hw hM hpow (L := L) q.ood hop h2
  have h3 := S3.1
  rw [show ([V.Item.pos q.j q.gQ] ++ ([V.Item.D 1] ++ [V.Item.open q.j])).flatMap (itOfs lv) ++ R =
    itOfs lv (.pos q.j q.gQ) ++ (([V.Item.D 1] ++ [V.Item.open q.j]).flatMap (itOfs lv) ++ R) by simp] at h3
  have ekq : (lv q.j).d - 1 = q.kq := by have := hq.kq; omega
  obtain ⟨S4, l4⟩ := simO_pos (L := L) hS hw hM hpow q.j q.gQ hq.draws hq.per (by rw [hq.tL]; exact hq.t1) h3
  rw [ekq] at S4 l4
  have h4 := S4.1
  rw [show ([V.Item.D 1] ++ [V.Item.open q.j]).flatMap (itOfs lv) ++ R =
    [V.Item.D 1].flatMap (itOfs lv) ++ ([V.Item.open q.j].flatMap (itOfs lv) ++ R) by simp] at h4
  obtain ⟨S5, l5⟩ := simO_plain hS hw hM hpow (L := L) [V.Item.D 1] (by intro it hit; simp at hit; subst hit; rfl) h4
  have h5 := S5.1
  rw [show [V.Item.open q.j].flatMap (itOfs lv) ++ R = itOfs lv (.open q.j) ++ R by simp] at h5
  -- the opening: positions and cap
  have hps : (nxt πP L τP [V.Item.D 1] (nxt πP L τP [V.Item.pos q.j q.gQ] (nxt πP L τP q.ood
      (nxt πP L τP [.cap (q.j + 1)] (nxt πP L τP q.pre s))))).1.ps.length = (lv q.j).t := by
    rw [nxt_one]
    show (V.Prims.rep (PA πP L τP) ((PA πP L τP).draw V.tt V.keepPs) 1 _).1.ps.length = _
    rw [rep_ps_keep, (item_pos πP L τP (i := q.j) (g := q.gQ) hq.per (by rw [hq.tL]; exact hq.t1) _).2.2.1,
      posAll_length, hq.tL, hq.tv]
  have hcs : (nxt πP L τP [V.Item.D 1] (nxt πP L τP [V.Item.pos q.j q.gQ] (nxt πP L τP q.ood
      (nxt πP L τP [.cap (q.j + 1)] (nxt πP L τP q.pre s))))).1.caps.map (·.2) =
      s.1.caps.map (·.2) ++ [(q.ht, q.wd)] := by
    have e := walk_capsSh πP L τP (q.pre ++ ([V.Item.cap (q.j + 1)] ++ (q.ood ++ ([V.Item.pos q.j q.gQ] ++ [V.Item.D 1])))) s
    rw [nxt_append, nxt_append, nxt_append, nxt_append] at e
    rw [e, List.flatMap_append, List.flatMap_append, List.flatMap_append, List.flatMap_append,
      capsSh_plain hpp, capsSh_plain hop]
    simp [capSh, ← hq.htN, ← hq.wdN]
  have hcj : ∃ o, (nxt πP L τP [V.Item.D 1] (nxt πP L τP [V.Item.pos q.j q.gQ] (nxt πP L τP q.ood
      (nxt πP L τP [.cap (q.j + 1)] (nxt πP L τP q.pre s))))).1.caps[q.j]? =
      some (o, (L.getD q.j default).ht, q.wdI) := by
    apply caps_at
    rw [hcs, List.getElem?_append_left (by
      have := (List.getElem?_eq_some_iff.mp hc).1; exact this), hc, hq.wdI]
  obtain ⟨o, hcj⟩ := hcj
  obtain ⟨w6, S6, l6⟩ := simO_open hS hw hM (L := L) (lev := q.lev) q.j h5 hps hcj hq.htI hq.capI hq.leafI
    ⟨hq.levLeaf, hq.levHt, hq.levLv⟩
  have T := simO_append S1 (simO_append S2 (simO_append S3 (simO_append S4 (simO_append S5 S6))))
  have c2 : laneW P (walk lv (walk lv w (q.pre.flatMap (itOfs lv))).2 ([V.Item.cap (q.j + 1)].flatMap (itOfs lv))).2 =
      laneW P (walk lv w (q.pre.flatMap (itOfs lv))).2 + 4 * 2 ^ q.lvN := by
    have h8 := S1.1.2.2.2.1
    simp only [laneW]
    rw [q2, d2, ← hq.lvN]
    omega
  refine ⟨w6, simO_eq ?_ T, ?_, ?_⟩
  · rw [q.rowLay_eq, l1, ← c2, l3, l4, l5, hq.htN, hq.wdN, hq.tv]
  · rw [l6, q.aEnd_eq, l1, ← c2, l3, l4, l5, hq.tv]
  · have e := walk_capsSh πP L τP q.items s
    rw [e]
    simp [MidP.items, List.flatMap_append, capsSh_plain hpp, capsSh_plain hop, capSh, ← hq.htN, ← hq.wdN]


end Level

/-! ## EV10 Opening Segments (`L0`, `L1 PQ2`, `L2 PQ2`) -/

def mid0EV : MidP where
  j := 0
  g := 9
  ℓ := 5
  ko := 16
  kq := 12
  t := 75
  gO := 16
  gQ := 17
  ht := 18
  wd := 32
  lvN := 3
  wdI := 32
  lev := P17.lvl 0

theorem mid0EV_ok : MidOk levsPQ2 lvPQ2 mid0EV :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

def pre1SegEV : List V.Item := rep 4 [.E 4, .G 9, .D 1] ++ [.E 4, .B]
def smp1EV : List V.Item := [.B, .G 1, .D 159, .E 80, .B]
def mid1ItemsEV : List V.Item :=
  pre1SegEV ++ ([.cap 2] ++ (smp1EV ++ ([.pos 1 16] ++ ([.D 1] ++ [.open 1]))))

def rowTail1PQ2 (a : ℕ) : List QC.OEv :=
  QC.bl (layItems [.E 4] a) ++ [.b (.d (a + 8) 0), .c 17 32, .b (.d (a + 8 + 9 + 4 * 2 ^ 1) 0)] ++
  QC.bl (layItems [.G 1, .D 159, .E 80, .B, .G 16, .D 7] (Lvm6.QC.L1PQ2.pq2SmpAt 4 1 a)) ++
  [.o (oldOpenRows (P17.lvl 1) 32 (Lvm6.QC.L1PQ2.pq2TailOpenAt 4 1 80 6 a - 4) 46)]

def rowLay1EV (a : ℕ) : List QC.OEv :=
  QC.layRounds 9 4 a ++ rowTail1PQ2 (a + 27 * 4)

def lay1EV (a : ℕ) : List QC.OEv :=
  QC.layRounds 9 4 a ++ Lvm6.QC.L1PQ2.layTailPQ2Smp 4 80 6 46 (P17.lvl 1) 32 17 32 1 1 16 (a + 27 * 4)

def a1EndEV (a : ℕ) : ℕ :=
  Lvm6.QC.L1PQ2.pq2TailOpenAt 4 1 80 6 (a + 27 * 4) + 46 * QC.openStride (P17.lvl 1)

theorem rowLay1EV_eq (a : ℕ) : rowLay1EV a =
    QC.bl (layItems pre1SegEV a) ++ ([.c 17 32] ++ (QC.bl (layItems smp1EV (layEnd pre1SegEV a + 4 * 2 ^ 1)) ++
      (QC.bl (layItems [.G 16, .D 6] (layEnd smp1EV (layEnd pre1SegEV a + 4 * 2 ^ 1))) ++
      (QC.bl (layItems [.D 1] (layEnd [.G 16, .D 6] (layEnd smp1EV (layEnd pre1SegEV a + 4 * 2 ^ 1)))) ++
      [.o (oldOpenRows (P17.lvl 1) 32 (layEnd [.D 1] (layEnd [.G 16, .D 6]
        (layEnd smp1EV (layEnd pre1SegEV a + 4 * 2 ^ 1))) - 4) 46)])))) := by
  obtain ⟨r1, r2⟩ := layRounds_eq 9 4 a
  have hpre : layEnd pre1SegEV a = a + 27 * 4 + 2 * 4 + 9 := by
    rw [pre1SegEV, layEnd_append, r2]; rfl
  have hsmp : Lvm6.QC.L1PQ2.pq2SmpAt 4 1 (a + 27 * 4) = a + 27 * 4 + 2 * 4 + 9 + 4 * 2 ^ 1 + 9 := by
    simp only [Lvm6.QC.L1PQ2.pq2SmpAt]
  have ft : Lvm6.QC.L1PQ2.pq2TailOpenAt 4 1 80 6 (a + 27 * 4) =
      layEnd [.D 1] (layEnd [.G 16, .D 6] (layEnd smp1EV (a + 27 * 4 + 2 * 4 + 9 + 4 * 2 ^ 1))) := by
    simp only [Lvm6.QC.L1PQ2.pq2TailOpenAt, Lvm6.QC.L1PQ2.pq2QAt, Lvm6.QC.L1PQ2.pq2SmpAt,
      smp1EV, layEnd]
  have hpreItems : layItems pre1SegEV a =
      layItems (rep 4 [.E 4, .G 9, .D 1]) a ++ (layItems [.E 4] (a + 27 * 4) ++ layItems [.B] (a + 27 * 4 + 2 * 4)) := by
    rw [pre1SegEV, layItems_append, r2, show [V.Item.E 4, .B] = [V.Item.E 4] ++ [.B] from rfl, layItems_append]; rfl
  rw [hpre, rowLay1EV, r1, rowTail1PQ2, ft, hsmp, hpreItems]
  rw [show [V.Item.G 1, .D 159, .E 80, .B, .G 16, .D 7] =
      [V.Item.G 1, .D 159, .E 80, .B] ++ [.G 16, .D (6 + 1)] from rfl,
    layItems_append, layItems_GD_succ,
    smp1EV, layItems_B_cons, layEnd_B_cons]
  have hpre2 : a + 27 * 4 + 8 = a + 27 * 4 + 2 * 4 := by omega
  rw [hpre2]
  simp only [QC.bl, layItems, layEnd, List.map_append, List.append_assoc, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append]

theorem a1EndEV_eq (a : ℕ) : a1EndEV a =
    layEnd [.D 1] (layEnd [.G 16, .D 6] (layEnd smp1EV (layEnd pre1SegEV a + 4 * 2 ^ 1))) +
    46 * QC.openStride (P17.lvl 1) := by
  obtain ⟨-, r2⟩ := layRounds_eq 9 4 a
  have hpre : layEnd pre1SegEV a = a + 27 * 4 + 2 * 4 + 9 := by
    rw [pre1SegEV, layEnd_append, r2]; rfl
  rw [a1EndEV, hpre]
  simp only [Lvm6.QC.L1PQ2.pq2TailOpenAt, Lvm6.QC.L1PQ2.pq2QAt, Lvm6.QC.L1PQ2.pq2SmpAt, smp1EV, layEnd]

section EVSegs

variable {ws : List Word} {M : Mem}
variable (hw : hashedLen6 P6 ≤ 8 * ws.length) (hM : ∀ j < ws.length, M.k j = laneK ws j) (hpow : PowLanes6 P6 ws)

set_option hygiene false in
local notation "τW" => decode6 P6 ws
set_option hygiene false in
local notation "πW" => reassemble6 P6 (decode6 P6 ws)

include hw hM hpow in
theorem simO_mid1PQ2 {w : WS6} {s : AS} {R : List It}
    (h : Inv P6 ws lvPQ2 w s (mid1ItemsEV.flatMap (itOfs lvPQ2) ++ R))
    (hc : (s.1.caps.map (·.2))[1]? = some ((levsPQ2.getD 1 default).ht, (levsPQ2.getD 1 default).wd)) :
    ∃ w', SimO P6 ws lvPQ2 levsPQ2 M mid1ItemsEV w s R (rowLay1EV (laneW P6 w)) w' ∧
      laneW P6 w' = a1EndEV (laneW P6 w) ∧
      (nxt πW levsPQ2 τW mid1ItemsEV s).1.caps.map (·.2) = s.1.caps.map (·.2) ++ [(17, 32)] := by
  have hpp : ∀ it ∈ pre1SegEV, plainB it = true := pre_plain 4 9 4
  have hop : ∀ it ∈ smp1EV, plainB it = true := by
    intro it hit; simp only [smp1EV, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl | rfl | rfl <;> rfl
  have e1 : mid1ItemsEV.flatMap (itOfs lvPQ2) ++ R = pre1SegEV.flatMap (itOfs lvPQ2) ++
      (([V.Item.cap 2] ++ (smp1EV ++ ([V.Item.pos 1 16] ++ ([V.Item.D 1] ++ [V.Item.open 1])))).flatMap (itOfs lvPQ2) ++ R) := by
    simp [mid1ItemsEV]
  rw [e1] at h
  obtain ⟨S1, l1⟩ := simO_plain streamOkP17 hw hM hpow (L := levsPQ2) pre1SegEV hpp h
  have h1 := S1.1
  rw [show ([V.Item.cap 2] ++ (smp1EV ++ ([V.Item.pos 1 16] ++ ([V.Item.D 1] ++ [V.Item.open 1])))).flatMap (itOfs lvPQ2) ++ R =
    itOfs lvPQ2 (.cap 2) ++ ((smp1EV ++ ([V.Item.pos 1 16] ++ ([V.Item.D 1] ++ [V.Item.open 1]))).flatMap (itOfs lvPQ2) ++ R)
    by simp] at h1
  obtain ⟨S2, q2, d2⟩ := simO_cap (M := M) (L := levsPQ2) (lv := lvPQ2) 2 (by decide) h1
  have h2 := S2.1
  rw [show (smp1EV ++ ([V.Item.pos 1 16] ++ ([V.Item.D 1] ++ [V.Item.open 1]))).flatMap (itOfs lvPQ2) ++ R =
    smp1EV.flatMap (itOfs lvPQ2) ++ (([V.Item.pos 1 16] ++ ([V.Item.D 1] ++ [V.Item.open 1])).flatMap (itOfs lvPQ2) ++ R)
    by simp] at h2
  obtain ⟨S3, l3⟩ := simO_plain streamOkP17 hw hM hpow (L := levsPQ2) smp1EV hop h2
  have h3 := S3.1
  rw [show ([V.Item.pos 1 16] ++ ([V.Item.D 1] ++ [V.Item.open 1])).flatMap (itOfs lvPQ2) ++ R =
    itOfs lvPQ2 (.pos 1 16) ++ (([V.Item.D 1] ++ [V.Item.open 1]).flatMap (itOfs lvPQ2) ++ R) by simp] at h3
  obtain ⟨S4, l4⟩ := simO_pos (L := levsPQ2) streamOkP17 hw hM hpow 1 16 (by decide) (by decide) (by decide) h3
  have h4 := S4.1
  rw [show ([V.Item.D 1] ++ [V.Item.open 1]).flatMap (itOfs lvPQ2) ++ R =
    [V.Item.D 1].flatMap (itOfs lvPQ2) ++ ([V.Item.open 1].flatMap (itOfs lvPQ2) ++ R) by simp] at h4
  obtain ⟨S5, l5⟩ := simO_plain streamOkP17 hw hM hpow (L := levsPQ2) [V.Item.D 1] (by intro it hit; simp at hit; subst hit; rfl) h4
  have h5 := S5.1
  rw [show [V.Item.open 1].flatMap (itOfs lvPQ2) ++ R = itOfs lvPQ2 (.open 1) ++ R by simp] at h5
  have hps : (nxt πW levsPQ2 τW [V.Item.D 1] (nxt πW levsPQ2 τW [V.Item.pos 1 16] (nxt πW levsPQ2 τW smp1EV
      (nxt πW levsPQ2 τW [.cap 2] (nxt πW levsPQ2 τW pre1SegEV s))))).1.ps.length = (lvPQ2 1).t := by
    rw [nxt_one]
    show (V.Prims.rep (PA πW levsPQ2 τW) ((PA πW levsPQ2 τW).draw V.tt V.keepPs) 1 _).1.ps.length = _
    rw [rep_ps_keep, (item_pos πW levsPQ2 τW (i := 1) (g := 16) (by decide) (by decide) _).2.2.1, posAll_length]
    rfl
  have hcs : (nxt πW levsPQ2 τW [V.Item.D 1] (nxt πW levsPQ2 τW [V.Item.pos 1 16] (nxt πW levsPQ2 τW smp1EV
      (nxt πW levsPQ2 τW [.cap 2] (nxt πW levsPQ2 τW pre1SegEV s))))).1.caps.map (·.2) =
      s.1.caps.map (·.2) ++ [(17, 32)] := by
    have e := walk_capsSh πW levsPQ2 τW (pre1SegEV ++ ([V.Item.cap 2] ++ (smp1EV ++ ([V.Item.pos 1 16] ++ [V.Item.D 1])))) s
    rw [nxt_append, nxt_append, nxt_append, nxt_append] at e
    rw [e, List.flatMap_append, List.flatMap_append, List.flatMap_append, List.flatMap_append,
      capsSh_plain hpp, capsSh_plain hop]
    simp [capSh]; exact ⟨rfl, rfl⟩
  have hcj : ∃ o, (nxt πW levsPQ2 τW [V.Item.D 1] (nxt πW levsPQ2 τW [V.Item.pos 1 16] (nxt πW levsPQ2 τW smp1EV
      (nxt πW levsPQ2 τW [.cap 2] (nxt πW levsPQ2 τW pre1SegEV s))))).1.caps[1]? =
      some (o, (levsPQ2.getD 1 default).ht, 32) := by
    apply caps_at
    rw [hcs, List.getElem?_append_left (by have := (List.getElem?_eq_some_iff.mp hc).1; exact this), hc]
    rfl
  obtain ⟨o, hcj⟩ := hcj
  obtain ⟨w6, S6, l6⟩ := simO_open streamOkP17 hw hM (L := levsPQ2) (lev := P17.lvl 1) 1 h5 hps hcj
    (by decide) (by decide) (by decide) ⟨by decide, by decide, by decide⟩
  have T := simO_append S1 (simO_append S2 (simO_append S3 (simO_append S4 (simO_append S5 S6))))
  have c2 : laneW P6 (walk lvPQ2 (walk lvPQ2 w (pre1SegEV.flatMap (itOfs lvPQ2))).2 ([V.Item.cap 2].flatMap (itOfs lvPQ2))).2 =
      laneW P6 (walk lvPQ2 w (pre1SegEV.flatMap (itOfs lvPQ2))).2 + 4 * 2 ^ 1 := by
    have h8 := S1.1.2.2.2.1
    simp only [laneW]
    rw [q2, d2]
    show _ + 5 + (_ + 32 * 2 ^ 1) / 8 = _
    omega
  refine ⟨w6, simO_eq ?_ T, ?_, ?_⟩
  · rw [rowLay1EV_eq, l1, ← c2, l3, show (lvPQ2 1).d - 1 = 6 from rfl] at *
    rw [l4, l5]
    rfl
  · rw [l6, a1EndEV_eq, l1, ← c2, l3, show (lvPQ2 1).d - 1 = 6 from rfl] at *
    rw [l4, l5]
    rfl
  · have e := walk_capsSh πW levsPQ2 τW mid1ItemsEV s
    rw [e]
    simp [mid1ItemsEV, List.flatMap_append, capsSh_plain hpp, capsSh_plain hop, capSh]; exact ⟨rfl, rfl⟩

def pre2SegEV : List V.Item :=
  rep 13 [.E 2, .G 2] ++ [.E 32, .G 6, .E 15, .G 4, .D 95, .K 256, .B]
def fin2ItemsEV : List V.Item :=
  pre2SegEV ++ ([.pos 2 17] ++ [.open 2])

def rowLay2EV (a : ℕ) : List QC.OEv :=
  QC.bl (layItems (rep 13 [.E 2, .G 2]) a) ++
  QC.bl (layItems [.E 32, .G 6] (a + 182)) ++
  QC.bl (layItems [.E 15, .G 4, .D 95] (a + 256)) ++
  QC.bl (layItems [.K 256, .B, .G 17, .D 2] (a + 1151)) ++
  [.o (oldOpenRows Dep.lev2PQ2 32 (Lvm6.QC.PQ2.pq2OpenAt a - 4) 17)]

def lay2EV (a : ℕ) : List QC.OEv :=
  Lvm6.QC.PQ2.layPQ2Fin Dep.lev2PQ2 32 2 6 4 17 a

theorem pre2SegEV_plain : ∀ it ∈ pre2SegEV, plainB it = true := by
  intro it hit
  have h1 : ∀ x ∈ rep 13 [V.Item.E 2, .G 2], plainB x = true := by
    intro x hx
    have : ∀ n x, x ∈ rep n [V.Item.E 2, .G 2] → plainB x = true := by
      intro n
      induction n with
      | zero => intro x h; cases h
      | succ n ih =>
        intro x h
        rw [rep_cons, List.mem_append] at h
        rcases h with h | h
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl <;> rfl
        · exact ih x h
    exact this 13 x hx
  rw [pre2SegEV, List.mem_append] at hit
  rcases hit with h | h
  · exact h1 it h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem layEnd_rep_sc (a : ℕ) : layEnd (rep 13 [.E 2, .G 2]) a = a + 182 := by
  have : ∀ n b, layEnd (rep n [.E 2, .G 2]) b = b + 14 * n := by
    intro n
    induction n with
    | zero => intro b; simp [rep, layEnd]
    | succ n ih =>
      intro b
      rw [rep_cons, layEnd_append, ih]
      simp only [layEnd]; omega
  rw [this]

theorem rowLay2EV_eq (a : ℕ) : rowLay2EV a =
    QC.bl (layItems pre2SegEV a) ++ (QC.bl (layItems [.G 17, .D 2] (layEnd pre2SegEV a)) ++
      [.o (oldOpenRows Dep.lev2PQ2 32 (layEnd [.G 17, .D 2] (layEnd pre2SegEV a) - 4) 17)]) := by
  have h1 : layEnd (rep 13 [.E 2, .G 2]) a = a + 182 := layEnd_rep_sc a
  have h2 : layEnd pre2SegEV a = a + 1416 := by
    rw [pre2SegEV, layEnd_append, h1]; simp only [layEnd]
  have h3 : Lvm6.QC.PQ2.pq2OpenAt a = layEnd [.G 17, .D 2] (a + 1416) := by
    simp only [Lvm6.QC.PQ2.pq2OpenAt, layEnd]
  have hitems : layItems pre2SegEV a =
      layItems (rep 13 [.E 2, .G 2]) a ++ (layItems [.E 32, .G 6] (a + 182) ++
        (layItems [.E 15, .G 4, .D 95] (a + 256) ++ layItems [.K 256, .B] (a + 1151))) := by
    have hsplit : pre2SegEV = rep 13 [.E 2, .G 2] ++ ([.E 32, .G 6] ++ ([.E 15, .G 4, .D 95] ++ [.K 256, .B])) := by
      simp [pre2SegEV]
    rw [hsplit, layItems_append, layItems_append, layItems_append, h1]
    have e2 : layEnd [.E 32, .G 6] (a + 182) = a + 256 := by simp only [layEnd]
    have e3 : layEnd [.E 15, .G 4, .D 95] (a + 256) = a + 1151 := by simp only [layEnd]
    rw [e2, e3]
  have e4 : layEnd [V.Item.K 256, .B] (a + 1151) = a + 1416 := by simp only [layEnd]
  rw [h2, rowLay2EV, h3, hitems]
  rw [show [V.Item.K 256, .B, .G 17, .D 2] = [V.Item.K 256, .B] ++ [.G 17, .D 2] from rfl,
    layItems_append, e4]
  simp only [QC.bl, List.map_append, List.append_assoc]

include hw hM hpow in
theorem simO_fin2PQ2 {w : WS6} {s : AS} {R : List It}
    (h : Inv P6 ws lvPQ2 w s (fin2ItemsEV.flatMap (itOfs lvPQ2) ++ R))
    (hc : (s.1.caps.map (·.2))[2]? = some ((levsPQ2.getD 2 default).ht, (levsPQ2.getD 2 default).wd)) :
    ∃ w', SimO P6 ws lvPQ2 levsPQ2 M fin2ItemsEV w s R (rowLay2EV (laneW P6 w)) w' := by
  have e1 : fin2ItemsEV.flatMap (itOfs lvPQ2) ++ R = pre2SegEV.flatMap (itOfs lvPQ2) ++
      (([V.Item.pos 2 17] ++ [V.Item.open 2]).flatMap (itOfs lvPQ2) ++ R) := by
    simp [fin2ItemsEV]
  rw [e1] at h
  obtain ⟨S1, l1⟩ := simO_plain streamOkP17 hw hM hpow (L := levsPQ2) pre2SegEV pre2SegEV_plain h
  have h1 := S1.1
  rw [show ([V.Item.pos 2 17] ++ [V.Item.open 2]).flatMap (itOfs lvPQ2) ++ R =
    itOfs lvPQ2 (.pos 2 17) ++ ([V.Item.open 2].flatMap (itOfs lvPQ2) ++ R) by simp] at h1
  obtain ⟨S2, l2⟩ := simO_pos (L := levsPQ2) streamOkP17 hw hM hpow 2 17 (by decide) (by decide) (by decide) h1
  have h2 := S2.1
  rw [show [V.Item.open 2].flatMap (itOfs lvPQ2) ++ R = itOfs lvPQ2 (.open 2) ++ R by simp] at h2
  have hps : (nxt πW levsPQ2 τW [V.Item.pos 2 17] (nxt πW levsPQ2 τW pre2SegEV s)).1.ps.length = (lvPQ2 2).t := by
    rw [(item_pos πW levsPQ2 τW (i := 2) (g := 17) (by decide) (by decide) _).2.2.1, posAll_length]
    rfl
  have hcs : (nxt πW levsPQ2 τW [V.Item.pos 2 17] (nxt πW levsPQ2 τW pre2SegEV s)).1.caps.map (·.2) =
      s.1.caps.map (·.2) := by
    have e := walk_capsSh πW levsPQ2 τW (pre2SegEV ++ [V.Item.pos 2 17]) s
    rw [nxt_append] at e
    rw [e, List.flatMap_append, capsSh_plain pre2SegEV_plain]
    simp [capSh]
  have hcj : ∃ o, (nxt πW levsPQ2 τW [V.Item.pos 2 17] (nxt πW levsPQ2 τW pre2SegEV s)).1.caps[2]? =
      some (o, (levsPQ2.getD 2 default).ht, 32) := by
    apply caps_at
    rw [hcs, hc]; rfl
  obtain ⟨o, hcj⟩ := hcj
  obtain ⟨w3, S3, -⟩ := simO_open streamOkP17 hw hM (L := levsPQ2) (lev := Dep.lev2PQ2) 2 h2 hps hcj
    (by decide) (by decide) (by decide) ⟨by decide, by decide, by decide⟩
  have T := simO_append S1 (simO_append S2 S3)
  refine ⟨w3, simO_eq ?_ T⟩
  rw [rowLay2EV_eq, l1, show (lvPQ2 2).d - 1 = 2 from rfl] at *
  rw [l2]
  rfl

end EVSegs

def a0EV : ℕ := 13060
def a1EV : ℕ := 32288
def a2EV : ℕ := 44785

def rowLayOEV : List QC.OEv :=
  mid0EV.rowLay a0EV ++ (rowLay1EV a1EV ++ rowLay2EV a2EV)

def layOEV : List QC.OEv :=
  mid0EV.lay a0EV ++ (lay1EV a1EV ++ lay2EV a2EV)

theorem openingEV_split : openingEV = mid0EV.items ++ (mid1ItemsEV ++ fin2ItemsEV) := by
  decide +kernel

theorem lanes_ev_check :
    Lvm6.Node.Dep.laneAt geo2 i2O = a0EV ∧ mid0EV.aEnd a0EV = a1EV ∧ a1EndEV a1EV = a2EV := by
  decide +kernel

theorem rowLayOEV_checks : rowLayOEV.map layerSlot = layOEV ∧ rowLayOEV.all fixedOpening = true := by
  decide +kernel

theorem prefixCapsEV (ws : List Word) :
    (stAfterEV ws prefixEV).1.caps.map (·.2) = [(20, 32)] := by
  have h := walk_capsSh (reassemble6 P6 (decode6 P6 ws)) levsPQ2 (decode6 P6 ws) prefixEV (initStateEV ws)
  rw [show (initStateEV ws).1.caps = [] from rfl, List.map_nil, List.nil_append] at h
  rw [stAfterEV, h]
  have hf : prefixEV.flatMap (capSh levsPQ2) = [(20, 32)] := by decide +kernel
  exact hf

theorem atEV_eq_stAfterEV (ws : List Word) (pre : List V.Item) :
    atEV (reassemble6 P6 (decode6 P6 ws)) (decode6 P6 ws) pre = stAfterEV ws pre := rfl

section OpenSlotsMain
attribute [local irreducible] prefixEV openingEV rowLayOEV layOEV mid1ItemsEV fin2ItemsEV stAfterEV atEV readEV

private theorem rowLayOEV_def : rowLayOEV = mid0EV.rowLay a0EV ++ (rowLay1EV a1EV ++ rowLay2EV a2EV) := by
  with_unfolding_all rfl

private theorem readEV_def (π : ByteArray) (tr : Trace) (pre part : List V.Item) :
    readEV π tr pre part = segV π levsPQ2 tr part (atEV π tr pre) := by
  with_unfolding_all rfl

/-- **EV10 opening-phase slot facts on physical memory `M`**:
`PowLayO M layOEV` and `OEvMatch M layOEV ((readEV πW τW prefixEV openingEV).map toEv)`. -/
theorem open_slots_ev {ws : List Word} {M : Mem}
    (hw : hashedLen6 P6 ≤ 8 * ws.length)
    (view : ∀ j < ws.length, (logicalMem M).k j = laneK ws j)
    (hpow : PowLanes6 P6 ws) :
    QC.PowLayO M layOEV ∧
    QC.OEvMatch M layOEV ((readEV (reassemble6 P6 (decode6 P6 ws)) (decode6 P6 ws) prefixEV openingEV).map toEv) := by
  obtain ⟨-, -, -, -, w0, hinv0, hlane0⟩ := streamSlotsEV hw view hpow
  rw [openingEV_split, toItEV] at hinv0
  rw [show (mid0EV.items ++ (mid1ItemsEV ++ fin2ItemsEV)).flatMap (itOfs lvPQ2) =
      mid0EV.items.flatMap (itOfs lvPQ2) ++ ((mid1ItemsEV ++ fin2ItemsEV).flatMap (itOfs lvPQ2) ++ []) by
        rw [List.flatMap_append, List.append_nil]] at hinv0
  have hc0 : ((stAfterEV ws prefixEV).1.caps.map (·.2))[0]? =
      some ((levsPQ2.getD 0 default).ht, (levsPQ2.getD 0 default).wd) := by
    rw [prefixCapsEV]; decide
  obtain ⟨w1, S0, l0, caps1⟩ := simO_mid streamOkP17 hw view hpow mid0EV mid0EV_ok hinv0 hc0
  have hinv1 := S0.1
  rw [List.flatMap_append, List.append_assoc] at hinv1
  have hmid0_cap : (mid0EV.ht, mid0EV.wd) = (18, 32) := by with_unfolding_all decide
  have hc1 : ((nxt (reassemble6 P6 (decode6 P6 ws)) levsPQ2 (decode6 P6 ws) mid0EV.items
      (stAfterEV ws prefixEV)).1.caps.map (·.2))[1]? =
      some ((levsPQ2.getD 1 default).ht, (levsPQ2.getD 1 default).wd) := by
    rw [caps1, prefixCapsEV, hmid0_cap]; decide
  obtain ⟨w2, S1, l1, caps2⟩ := simO_mid1PQ2 hw view hpow hinv1 hc1
  have hinv2 := S1.1
  have hc2 : ((nxt (reassemble6 P6 (decode6 P6 ws)) levsPQ2 (decode6 P6 ws) mid1ItemsEV
      (nxt (reassemble6 P6 (decode6 P6 ws)) levsPQ2 (decode6 P6 ws) mid0EV.items
        (stAfterEV ws prefixEV))).1.caps.map (·.2))[2]? =
      some ((levsPQ2.getD 2 default).ht, (levsPQ2.getD 2 default).wd) := by
    rw [caps2, caps1, prefixCapsEV, hmid0_cap]; decide
  obtain ⟨w3, S2⟩ := simO_fin2PQ2 hw view hpow hinv2 hc2
  have Tall := simO_append S0 (simO_append S1 S2)
  rw [hlane0, lanes_ev_check.1] at Tall l0
  rw [l0, lanes_ev_check.2.1] at Tall l1
  rw [l1, lanes_ev_check.2.2] at Tall
  have hmatch : QC.OEvMatch (logicalMem M) rowLayOEV
      ((readEV (reassemble6 P6 (decode6 P6 ws)) (decode6 P6 ws) prefixEV openingEV).map toEv) := by
    rw [rowLayOEV_def, readEV_def, atEV_eq_stAfterEV, openingEV_split]
    exact Tall.2.1
  have hpowL : QC.PowLayO (logicalMem M) rowLayOEV := by
    rw [rowLayOEV_def]
    exact Tall.2.2
  rw [← rowLayOEV_checks.1]
  exact ⟨openingPow_original rowLayOEV_checks.2 hpowL, openingEvents_original rowLayOEV_checks.2 hmatch⟩

end OpenSlotsMain

end Lvm6.Node2.EV.OpenSlots
