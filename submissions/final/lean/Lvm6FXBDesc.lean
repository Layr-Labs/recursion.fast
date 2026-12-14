-- Shape B (B1, 3-level rate-jump WHIR): the descent's height-dependent layer at heights `24, 22, 21` (C32),
-- fold 5 per level, caps `2^[0, 0, 0]`, in namespace `Lvm6.XGB`.
import Lvm6XIndChain
import Lvm6WhirSL
import Lvm6WhirSR

/-!
# The 3-level Shape-B descent layer (`Lvm6.XGB`)

Namespace `Lvm6.XGB` defines B1's 3-level parameters (`ht6`, `lv6`, `occ6`, `rds`, `lns`, `kapD`, `rndD`, `dD`,
`ncD`, `gCap`) and proves the descent's structural obligations, decoder cost, program size, level semantics
(`levelX_sem`, `levelX_sem_tr`, `levelX_cols`, `levelX_back`), and step lemmas (`levelX_run`, `fin_step`,
`mid_step`, `lvRun`).
-/

set_option autoImplicit false

namespace Lvm6.XGB

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner Polynomial
open LeanVM.Protocol.Compile (Ev)
open scoped ENNReal
open Lvm6.X

/-! ## Shape-B 3-level parameters -/

/-- Level `i`'s tree height at Shape B (B1): `2^ht` positions (`24, 24, 24`; l56: `R = [7, 11, 16]`). -/
def ht6 : ℕ → ℕ
  | 0 => 24
  | 1 => 24
  | _ => 24

/-- Level `i`'s cap level at Shape B (B1): `2^0 = 1` cap node per level. -/
def lv6 : ℕ → ℕ
  | _ => 0

/-- Level `i`'s occupied row words at Shape B (B1): `46` at level 0 (l54), `32` (`2 * 2^4`) at level 1, `64` (`2 * 2^5`) at level 2. -/
def occ6 : ℕ → ℕ
  | 0 => 46
  | 1 => 32
  | _ => 64

/-- Level `i`'s fold rounds at Shape B (B1): `6, 4, 5`. -/
def rds : ℕ → ℕ
  | 0 => 6
  | 1 => 4
  | _ => 5

/-- Level `i`'s decoder lane budget at Shape B (B1): `216` at level 0 (`4+8+16+32+64+92`), `80` at level 1 (`2*8+2*32`), `176` at level 2 (`3*16+2*64`). -/
def lns : ℕ → ℕ
  | 0 => 216
  | 1 => 80
  | _ => 176

/-- Level `i`'s residual log-degree `κ` (`17, 13, 8`). -/
def kapD : ℕ → ℕ
  | 0 => 17
  | 1 => 13
  | _ => 8

/-- Level `i`'s fold rounds (`6, 4, 5`). -/
def rndD : ℕ → ℕ
  | 0 => 6
  | 1 => 4
  | _ => 5

/-- Level `i`'s polynomial degree `2^κ − 1 + ℓ`. -/
def dD (i : ℕ) : ℕ := 2 ^ kapD i - 1 + rndD i

/-- Columns decoded by round `r` at level `i`. -/
def ncD (i r : ℕ) : ℕ := if i = 0 ∧ r = 6 then 92 else 2 * 2 ^ r

/-- Group count cap per level: `6` at level 0, `2` at levels 1–2. -/
def gCap : ℕ → ℕ
  | 0 => 6
  | _ => 2

/-- Level `i`'s parts within their size caps (using `XGB.gCap`). -/
structure LevelSz (i : ℕ) (L : LevelX) : Prop where
  tr : sizeIR L.tr ≤ trSz
  sb : ∀ g ∈ L.gs, sizeIR g.sb ≤ sbSz
  ld : ∀ g ∈ L.gs, sizeIR g.ld ≤ ldSz
  len : L.gs.length ≤ gCap i

/-- The heights are at most `24`. -/
theorem ht6_le (i : ℕ) : ht6 i ≤ 24 := by
  unfold ht6; split <;> omega

/-- The occupied words are at most `64`. -/
theorem occ6_le (i : ℕ) : occ6 i ≤ 64 := by
  unfold occ6; split <;> omega

/-- Cap levels are below the heights. -/
theorem lv6_le_ht6 (i : ℕ) : lv6 i ≤ ht6 i := by
  simp [lv6]

/-! ## Readers -/

/-- **The row the log holds at position `p` of level `i`** under cap `cap`. -/
def rows6 (i : ℕ) (L : Log) (cap : List Digest) (p : ℕ) : List BF64 :=
  readRowG (ht6 i) (lv6 i) 0 (occ6 i) L cap p

/-- **The reads of level `i`**: row word `t` of position `p` at `wB + occ6 i · p + t`. -/
def read6IR (i bX pL capW wB : ℕ) : XIR :=
  readGIR bX pL capW wB (2 ^ ht6 i) (ht6 i - lv6 i) 0 (occ6 i)

theorem wf_read6IR (i bX pL capW wB : ℕ) : WF (read6IR i bX pL capW wB) :=
  wf_readGIR ..

theorem noLoopT_read6IR (i bX pL capW wB : ℕ) : NoLoopT (read6IR i bX pL capW wB) :=
  noLoopT_readGIR ..

theorem outs_read6IR (i bX pL capW wB t : ℕ) : outs (read6IR i bX pL capW wB) t = 0 :=
  outs_readGIR ..

theorem sizeIR_read6IR (i bX pL capW wB : ℕ) : sizeIR (read6IR i bX pL capW wB) = 563 :=
  sizeIR_readGIR ..

/-- **The exact cost of level `i`'s reads**, on every tape. -/
theorem cost_read6IR (i bX pL capW wB t : ℕ) :
    cost (read6IR i bX pL capW wB) t =
      14 + 2 ^ ht6 i * (6572 + 6532 * (ht6 i - lv6 i) + 25 * occ6 i) := by
  have h1 : 2 ^ ht6 i ≤ 2 ^ 24 := Nat.pow_le_pow_right (by norm_num) (ht6_le i)
  have h2 := ht6_le i
  have h3 := occ6_le i
  rw [read6IR, cost_readGIR _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)]
  simp

/-- The three levels' reads together at B1: `8,280,730,501,162` steps, on every tape. -/
theorem cost6_reads (bX pL : ℕ) (capW wB : ℕ → ℕ) (t : ℕ) :
    (List.range 3).foldr (fun i a => cost (read6IR i bX pL (capW i) (wB i)) t + a) 0 = 8280730501162 := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.foldr_cons,
    List.foldr_nil, cost_read6IR]
  norm_num [ht6, lv6, occ6]

theorem read6IR_sem {i bX pL : ℕ} (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60) (hpL : pL ≤ 2 ^ 60)
    (c : Digest) (π : Proof) (L : Log) (hs : 5 + (π.size + 7) / 8 = pL)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64)
    (s : St) (hM : Inv s.M) (hsz : bX + L.length + L.length ≤ s.M.size)
    (s₂ : St) (hM₂ : Inv s₂.M) (hsz₂ : bX ≤ s₂.M.size)
    (hX₂ : ∀ a < L.length, rd s₂.M (bX + a) =
      rd (semXIR (extractorInput c π L).toArray (idxIR4 bX pL) s).M (bX + a))
    {capW wB : ℕ} {cap : List Digest} (hcl : cap.length = 2 ^ lv6 i)
    (hcw : capW + 4 * 2 ^ lv6 i < 2 ^ 62)
    (hcap : ∀ e (he : e < cap.length), ∀ m < 4,
      (extractorInput c π L).toArray.getD (capW + 4 * e + m) 0 = (packBytes cap[e].toList).getD m 0)
    (hwB : regs ≤ wB) (hwB2 : wB + occ6 i * 2 ^ ht6 i ≤ bX) :
    (∀ p < 2 ^ ht6 i, ∀ t < occ6 i,
      rdK (semXIR (extractorInput c π L).toArray (read6IR i bX pL capW wB) s₂).M (wB + occ6 i * p + t) =
        (rows6 i L cap p).getD t 0) ∧
    (∀ y, regs ≤ y → (y < wB ∨ wB + occ6 i * 2 ^ ht6 i ≤ y) →
      rd (semXIR (extractorInput c π L).toArray (read6IR i bX pL capW wB) s₂).M y = rd s₂.M y) ∧
    (∀ a < L.length,
      rd (semXIR (extractorInput c π L).toArray (read6IR i bX pL capW wB) s₂).M (bX + a) = rd s₂.M (bX + a)) ∧
    Inv (semXIR (extractorInput c π L).toArray (read6IR i bX pL capW wB) s₂).M := by
  have hlh := lv6_le_ht6 i
  have hh := ht6_le i
  have hh2 : 2 ^ ht6 i ≤ 2 ^ 24 := Nat.pow_le_pow_right (by norm_num) hh
  have hcl' : ∀ q < 2 ^ ht6 i, q / 2 ^ (ht6 i - lv6 i) < cap.length := fun q hq => by
    rw [hcl, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, Nat.add_sub_cancel' hlh]
    exact hq
  have r := readGIR_sem hbX hbX2 hpL c π L hs hq ht s hM hsz s₂ hM₂ hsz₂ hX₂ (ht' := ht6 i) (lv := lv6 i) (z := 0)
    (occ := occ6 i) (capW := capW) (wB := wB) hcl' (by rw [hcl]; exact hcw) (by omega) (by omega)
    (by have := occ6_le i; omega) hcap hwB (by simpa using hwB2)
  simp only [Nat.zero_add] at r
  exact r

/-! ## Decoder cost -/

/-- One level's decoder cost at `|S| = m`. -/
def descLvl (i m : ℕ) : ℕ :=
  rds i * lamCost (ht6 i + 1) (ht6 i) m + lns i * laneCost (ht6 i + 1) (ht6 i) m

/-- **The descent's cost** over the three levels, at `|S| = 2^ht6 i`. -/
def descCost6 : ℕ :=
  descLvl 0 (2 ^ ht6 0) + descLvl 1 (2 ^ ht6 1) + descLvl 2 (2 ^ ht6 2)

theorem descLvl_mono (i : ℕ) {m m' : ℕ} (h : m ≤ m') : descLvl i m ≤ descLvl i m' :=
  Nat.add_le_add (Nat.mul_le_mul_left _ (lamCost_mono h)) (Nat.mul_le_mul_left _ (laneCost_mono h))

theorem descCost6_mono (m : ℕ → ℕ) (hm : ∀ i < 3, m i ≤ 2 ^ ht6 i) :
    descLvl 0 (m 0) + descLvl 1 (m 1) + descLvl 2 (m 2) ≤ descCost6 :=
  Nat.add_le_add (Nat.add_le_add (descLvl_mono 0 (hm 0 (by norm_num)))
    (descLvl_mono 1 (hm 1 (by norm_num)))) (descLvl_mono 2 (hm 2 (by norm_num)))

/-- Level 0's decoder cost at B1 (`~67.56 T` at height 24 with block-16 NTT). -/
theorem descLvl_0 : descLvl 0 (2 ^ ht6 0) ≤ 70000000000000 := by
  simp only [descLvl, rds, lns, ht6, lamCost, laneCost, treeC, levelC, parentC, bflyC, fwdC, wtabC]
  norm_num

/-- Level 1's decoder cost at B1 (`~36.93 T` at height 24 with block-16 NTT). -/
theorem descLvl_1 : descLvl 1 (2 ^ ht6 1) ≤ 40000000000000 := by
  simp only [descLvl, rds, lns, ht6, lamCost, laneCost, treeC, levelC, parentC, bflyC, fwdC, wtabC]
  norm_num

/-- Level 2's decoder cost at B1 (`~55.79 T` at height 24 with block-16 NTT). -/
theorem descLvl_2 : descLvl 2 (2 ^ ht6 2) ≤ 60000000000000 := by
  simp only [descLvl, rds, lns, ht6, lamCost, laneCost, treeC, levelC, parentC, bflyC, fwdC, wtabC]
  norm_num

/-- **The descent fits `2^48`** at Shape B (B1). -/
theorem descCost6_le : descCost6 ≤ 2 ^ 48 := by
  have := descLvl_0; have := descLvl_1; have := descLvl_2
  simp only [descCost6]; omega

/-- **The descent's structural obligations at B1**. -/
structure DescOk6 (descX : XIR) : Prop where
  wf : WF descX
  noLoopT : NoLoopT descX
  outs : ∀ t, outs descX t = 0
  cost : ∀ t, cost descX t ≤ descCost6 + 2 ^ 46

theorem cost_rounds_le (i m m' : ℕ) (hmm : m ≤ m') (ns : List ℕ) (hr : ns.length ≤ rds i)
    (hl : ns.sum ≤ lns i) :
    (ns.map fun n ↦ lamCost (ht6 i + 1) (ht6 i) m + n * laneCost (ht6 i + 1) (ht6 i) m).sum ≤
      descLvl i m' := by
  rw [sum_rounds, descLvl]
  exact Nat.add_le_add (Nat.mul_le_mul hr (lamCost_mono hmm)) (Nat.mul_le_mul hl (laneCost_mono hmm))

/-! ## Descent program & part budgets -/

/-- Builder's previous-round column bound `K` for a group of `n` lanes at level `i`. -/
def sbK (i n : ℕ) : ℕ := if i = 0 ∧ n = 92 then 64 else n / 2

theorem sbK_le (i n : ℕ) : sbK i n ≤ n := by
  unfold sbK; split <;> omega

/-- The agreement-set builder's budget for a round of `K` prior lanes at level `i`. -/
def sbCap (i K : ℕ) : ℕ := 2 ^ 30 + K * (5200 * 2 ^ ht6 i)
/-- A lane loader's budget (`28 + 13 * 2^24 <= 2^28`). -/
def ldCap : ℕ := 2 ^ 28
/-- A level transition's budget (`<= 2^40`; C32: level 0's transition at height 24, `tr0MB_part24`). -/
def trCap : ℕ := 2 ^ 40
/-- The level-0 map's budget. -/
def finCap : ℕ := 2 ^ 38

/-- A part within `c` is within any `c' ≥ c`. -/
theorem partOk_up {P : XIR} {c c' : ℕ} (h : PartOk P c) (hc : c ≤ c') : PartOk P c' :=
  ⟨h.wf, h.noLoopT, h.outs, fun t ↦ (h.cost t).trans hc⟩

theorem trCap_up : Lvm6.X.trCap ≤ trCap := by simp only [Lvm6.X.trCap, trCap]; norm_num

/-- Level `i` on the machine (domain `2^ht6 i`, table dimension `ht6 i + 1`); the round index starts at `0`. -/
def levelX (i : ℕ) (L : LevelX) : XIR :=
  .seq L.tr (.seq (.blk [.const rRd 0]) (groupsX (ht6 i + 1) (ht6 i) L.B L.colB L.str L.gs))

/-- **The 3-level descent**: levels 2 down to 0, then the level-0 map `fin`. -/
def descX6 (L : ℕ → LevelX) (fin : XIR) : XIR :=
  .seq (levelX 2 (L 2)) (.seq (levelX 1 (L 1)) (.seq (levelX 0 (L 0)) fin))

/-- A group of level `i`. -/
structure GroupOk (i : ℕ) (g : GroupX) : Prop where
  sb : LoopPart g.sb (sbCap i (sbK i g.n))
  ld : LoopPart g.ld ldCap
  m : g.m ≤ 2 ^ ht6 i
  n : g.n ≤ lns i

/-- Level `i`: transition within budget, every group ok, at most `rds i` groups and rounds, `lns i` lanes. -/
structure LevelOk (i : ℕ) (L : LevelX) : Prop where
  tr : PartOk L.tr trCap
  gs : ∀ g ∈ L.gs, GroupOk i g
  len : L.gs.length ≤ rds i
  rounds : (L.gs.map GroupX.nr).sum ≤ rds i
  lanes : (L.gs.map fun g ↦ g.nr * g.n).sum ≤ lns i

theorem groupsX_struct (i B colB str : ℕ) : ∀ gs : List GroupX, (∀ g ∈ gs, GroupOk i g) →
    WF (groupsX (ht6 i + 1) (ht6 i) B colB str gs) ∧ NoLoopT (groupsX (ht6 i + 1) (ht6 i) B colB str gs) ∧
      ∀ t, outs (groupsX (ht6 i + 1) (ht6 i) B colB str gs) t = 0
  | [], _ => ⟨by simp [groupsX, WF], by simp [groupsX, NoLoopT], fun _ ↦ by simp [groupsX, outs]⟩
  | g :: gs, h => by
    have hg := h g List.mem_cons_self
    obtain ⟨a, b, c⟩ := groupX_struct (N := ht6 i + 1) (ℓ := ht6 i) (B := B) (colB := colB) (str := str) hg.sb hg.ld
    obtain ⟨a', b', c'⟩ := groupsX_struct i B colB str gs fun g' hg' ↦ h g' (List.mem_cons_of_mem _ hg')
    exact ⟨⟨a, a'⟩, ⟨b, b'⟩, fun t ↦ by simp only [groupsX, outs, c, c', Nat.add_zero]⟩

theorem levelX_struct {i : ℕ} {L : LevelX} (h : LevelOk i L) :
    WF (levelX i L) ∧ NoLoopT (levelX i L) ∧ ∀ t, outs (levelX i L) t = 0 := by
  obtain ⟨a, b, c⟩ := groupsX_struct i L.B L.colB L.str L.gs h.gs
  exact ⟨⟨h.tr.wf, by simp +decide [WF], a⟩, ⟨h.tr.noLoopT, trivial, b⟩,
    fun t ↦ by simp only [levelX, outs, h.tr.outs, c, Nat.add_zero]⟩

/-- A group's cost at level `i`. -/
theorem cost_groupX_le {i B colB str : ℕ} {g : GroupX} (h : GroupOk i g) (hnr : g.nr ≤ rds i) (t : ℕ) :
    cost (groupX (ht6 i + 1) (ht6 i) B colB str g) t ≤
      g.nr * (lamCost (ht6 i + 1) (ht6 i) (2 ^ ht6 i) + 2 ^ 30 + 23) +
        g.nr * g.n * (laneCost (ht6 i + 1) (ht6 i) (2 ^ ht6 i) + ldCap + 25 + 13 * 2 ^ ht6 i) +
        g.nr * sbK i g.n * (5200 * 2 ^ ht6 i) + 10 := by
  have h24 := ht6_le i
  have hp : 2 ^ ht6 i ≤ 2 ^ 24 := Nat.pow_le_pow_right (by norm_num) h24
  have hr6 : rds i ≤ 6 := by unfold rds; split <;> omega
  have hl6 : lns i ≤ 256 := by unfold lns; split <;> omega
  have hn := h.n
  have hmm := h.m
  rw [cost_groupX _ _ _ _ _ t g (by omega), cost_roundL _ _ _ _ _ t g le_rfl (by omega) (by omega) (by omega)
    (by omega)]
  have hX : cost g.ld t + laneCost (ht6 i + 1) (ht6 i) g.m + 25 + 13 * 2 ^ ht6 i ≤
      laneCost (ht6 i + 1) (ht6 i) (2 ^ ht6 i) + ldCap + 25 + 13 * 2 ^ ht6 i := by
    have := h.ld.cost t; have := laneCost_mono (N := ht6 i + 1) (ℓ := ht6 i) h.m; omega
  have hR : cost g.sb t + lamCost (ht6 i + 1) (ht6 i) g.m + 20 +
      g.n * (cost g.ld t + laneCost (ht6 i + 1) (ht6 i) g.m + 25 + 13 * 2 ^ ht6 i) + 3 ≤
      (lamCost (ht6 i + 1) (ht6 i) (2 ^ ht6 i) + 2 ^ 30 + 23) +
        g.n * (laneCost (ht6 i + 1) (ht6 i) (2 ^ ht6 i) + ldCap + 25 + 13 * 2 ^ ht6 i) +
        sbK i g.n * (5200 * 2 ^ ht6 i) := by
    have := Nat.mul_le_mul_left g.n hX; have := h.sb.cost t
    have := lamCost_mono (N := ht6 i + 1) (ℓ := ht6 i) h.m; simp only [sbCap] at *; omega
  calc 10 + g.nr * (cost g.sb t + lamCost (ht6 i + 1) (ht6 i) g.m + 20 +
        g.n * (cost g.ld t + laneCost (ht6 i + 1) (ht6 i) g.m + 25 + 13 * 2 ^ ht6 i) + 3)
      ≤ 10 + g.nr * ((lamCost (ht6 i + 1) (ht6 i) (2 ^ ht6 i) + 2 ^ 30 + 23) +
        g.n * (laneCost (ht6 i + 1) (ht6 i) (2 ^ ht6 i) + ldCap + 25 + 13 * 2 ^ ht6 i) +
        sbK i g.n * (5200 * 2 ^ ht6 i)) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ hR) _
    _ = _ := by ring

theorem cost_groupsX_le (i B colB str t : ℕ) : ∀ gs : List GroupX, (∀ g ∈ gs, GroupOk i g ∧ g.nr ≤ rds i) →
    cost (groupsX (ht6 i + 1) (ht6 i) B colB str gs) t ≤
      (gs.map GroupX.nr).sum * (lamCost (ht6 i + 1) (ht6 i) (2 ^ ht6 i) + 2 ^ 30 + 23) +
        (gs.map fun g ↦ g.nr * g.n).sum * (laneCost (ht6 i + 1) (ht6 i) (2 ^ ht6 i) + ldCap + 25 +
          13 * 2 ^ ht6 i) +
        (gs.map fun g ↦ g.nr * sbK i g.n).sum * (5200 * 2 ^ ht6 i) +
          11 * gs.length + 1
  | [], _ => by simp [groupsX, cost, blkSteps]
  | g :: gs, h => by
    have h1 := cost_groupX_le (B := B) (colB := colB) (str := str) (h g List.mem_cons_self).1
      (h g List.mem_cons_self).2 t
    have h2 := cost_groupsX_le i B colB str t gs fun g' hg' ↦ h g' (List.mem_cons_of_mem _ hg')
    simp only [groupsX, cost, List.length_cons, List.map_cons, List.sum_cons]
    nlinarith

/-- The part of level `i` outside the decoder. -/
def exL (i : ℕ) : ℕ :=
  trCap + rds i * (2 ^ 30 + 34) + lns i * (ldCap + 25 + 13 * 2 ^ ht6 i + 5200 * 2 ^ ht6 i) + 4

theorem cost_levelX_le {i : ℕ} {L : LevelX} (h : LevelOk i L) (t : ℕ) :
    cost (levelX i L) t ≤ descLvl i (2 ^ ht6 i) + exL i := by
  have hnr : ∀ g ∈ L.gs, g.nr ≤ rds i := fun g hg ↦ le_trans
    (List.le_sum_of_mem (List.mem_map_of_mem (f := GroupX.nr) hg)) h.rounds
  have h1 := cost_groupsX_le i L.B L.colB L.str t L.gs fun g hg ↦ ⟨h.gs g hg, hnr g hg⟩
  have h2 := Nat.mul_le_mul_right (lamCost (ht6 i + 1) (ht6 i) (2 ^ ht6 i) + 2 ^ 30 + 23) h.rounds
  have h3 := Nat.mul_le_mul_right (laneCost (ht6 i + 1) (ht6 i) (2 ^ ht6 i) + ldCap + 25 + 13 * 2 ^ ht6 i) h.lanes
  have hk_sum : (L.gs.map fun g ↦ g.nr * sbK i g.n).sum ≤ (L.gs.map fun g ↦ g.nr * g.n).sum :=
    List.sum_le_sum fun g _ ↦ Nat.mul_le_mul_left g.nr (sbK_le i g.n)
  have h3k := Nat.mul_le_mul_right (5200 * 2 ^ ht6 i) (hk_sum.trans h.lanes)
  have h4 := h.tr.cost t
  have h5 := h.len
  have e : cost (.blk [.const rRd 0]) t = 1 := rfl
  simp only [levelX, cost] at e ⊢
  simp only [descLvl, exL]
  nlinarith

/-- **The parts outside the decoder fit `2^46`** at B1. -/
theorem exL_sum_le : exL 0 + exL 1 + exL 2 + finCap + 3 ≤ 2 ^ 46 := by
  simp only [exL, rds, lns, ht6, trCap, ldCap, finCap]
  norm_num

/-- **`DescOk6` of the concrete 3-level descent**, from its parts' obligations. -/
theorem descOk6_descX6 {L : ℕ → LevelX} {fin : XIR} (hL : ∀ i < 3, LevelOk i (L i)) (hf : PartOk fin finCap) :
    DescOk6 (descX6 L fin) := by
  obtain ⟨w2, n2, o2⟩ := levelX_struct (hL 2 (by norm_num))
  obtain ⟨w1, n1, o1⟩ := levelX_struct (hL 1 (by norm_num))
  obtain ⟨w0, n0, o0⟩ := levelX_struct (hL 0 (by norm_num))
  refine ⟨⟨w2, w1, w0, hf.wf⟩, ⟨n2, n1, n0, hf.noLoopT⟩, fun t ↦ ?_, fun t ↦ ?_⟩
  · simp only [descX6, outs, o2, o1, o0, hf.outs]
  · have c2 := cost_levelX_le (hL 2 (by norm_num)) t
    have c1 := cost_levelX_le (hL 1 (by norm_num)) t
    have c0 := cost_levelX_le (hL 0 (by norm_num)) t
    have cf := hf.cost t
    have hs := exL_sum_le
    simp only [descX6, cost, descCost6]
    omega

/-! ## Program size: `sizeIR descX6 ≤ 2^19` -/

/-- `lamIR`'s statements at B1 levels (`25, 25, 25`): `17453`. -/
theorem sizeIR_lamIR_le (i m B : ℕ) : sizeIR (lamIR (ht6 i + 1) (ht6 i) m B) ≤ 18029 := by
  have e0 : sizeIR (lamIR 25 24 0 0) = 17453 := by decide +kernel
  have e1 : sizeIR (lamIR 25 24 0 0) = 17453 := by decide +kernel
  have e2 : sizeIR (lamIR 25 24 0 0) = 17453 := by decide +kernel
  rw [sizeIR_lamIR_free]
  rcases i with _ | _ | i
  · exact e0.le.trans (by norm_num)
  · exact e1.le.trans (by norm_num)
  · exact e2.le.trans (by norm_num)

/-- `laneIR`'s statements at B1 levels: `≤ 2600` (block-16 NTT). -/
theorem sizeIR_laneIR_le (i m B : ℕ) : sizeIR (laneIR (ht6 i + 1) (ht6 i) m B) ≤ 2600 := by
  have e0 : sizeIR (laneIR 25 24 0 0) ≤ 2600 := by decide +kernel
  have e1 : sizeIR (laneIR 25 24 0 0) ≤ 2600 := by decide +kernel
  have e2 : sizeIR (laneIR 25 24 0 0) ≤ 2600 := by decide +kernel
  rw [sizeIR_laneIR_free]
  rcases i with _ | _ | i
  · exact e0
  · exact e1
  · exact e2

theorem sizeIR_groupsX_le (i B colB str : ℕ) : ∀ gs : List GroupX,
    (∀ g ∈ gs, sizeIR g.sb ≤ sbSz ∧ sizeIR g.ld ≤ ldSz) →
    sizeIR (groupsX (ht6 i + 1) (ht6 i) B colB str gs) ≤ gs.length * 45300 + 1
  | [], _ => by simp [groupsX, sizeIR, blkSteps]
  | g :: gs, h => by
    have hg := h g List.mem_cons_self
    have h1 := sizeIR_groupsX_le i B colB str gs fun g' hg' ↦ h g' (List.mem_cons_of_mem _ hg')
    have h2 := sizeIR_lamIR_le i g.m B
    have h3 := sizeIR_laneIR_le i g.m B
    have e : sizeIR (groupsX (ht6 i + 1) (ht6 i) B colB str (g :: gs)) =
        sizeIR (groupX (ht6 i + 1) (ht6 i) B colB str g) + sizeIR (groupsX (ht6 i + 1) (ht6 i) B colB str gs) + 1 :=
      rfl
    rw [e, sizeIR_groupX, List.length_cons]
    simp only [sbSz, ldSz] at hg
    omega

theorem sizeIR_levelX_le {i : ℕ} {L : LevelX} (h : LevelSz i L) :
    sizeIR (levelX i L) ≤ trSz + gCap i * 45300 + 4 := by
  have h1 := sizeIR_groupsX_le i L.B L.colB L.str L.gs fun g hg ↦ ⟨h.sb g hg, h.ld g hg⟩
  have h2 := Nat.mul_le_mul_right 45300 h.len
  have e : sizeIR (levelX i L) = sizeIR L.tr + (1 + sizeIR (groupsX (ht6 i + 1) (ht6 i) L.B L.colB L.str L.gs) + 1)
    + 1 := rfl
  have := h.tr
  omega

/-- **The 3-level descent fits `2^19` statements** (`≤ 431,483`). -/
theorem sizeIR_descX6_le {L : ℕ → LevelX} {fin : XIR} (hS : ∀ i < 3, LevelSz i (L i)) (hf : sizeIR fin ≤ finSz) :
    sizeIR (descX6 L fin) ≤ 2 ^ 19 := by
  have h2 := sizeIR_levelX_le (hS 2 (by norm_num))
  have h1 := sizeIR_levelX_le (hS 1 (by norm_num))
  have h0 := sizeIR_levelX_le (hS 0 (by norm_num))
  simp only [gCap, trSz] at h2 h1 h0
  simp only [finSz] at hf
  simp only [descX6, sizeIR]
  omega

/-! ## Decoder correctness & level semantics -/

theorem descD_correct6 (i : ℕ) {m d : ℕ} (hd : d + 1 ≤ 2 ^ ht6 i) (j : ℕ) (ch : List (E2 × E2))
    (Q : Wd E2 (2 ^ ht6 i) (m + j)) (a : ℕ) (Tc : CT E2 m) (T : Tup E2 m) (hj : d + 3 + j ≤ a)
    (hG : GoodL d (domE (ht6 i) ((ht6_le i).trans (by norm_num))) j ch Q a) (hR : RepT d Tc T)
    (hT : DegLE d T)
    (hA : a ≤ (agree (domE (ht6 i) ((ht6_le i).trans (by norm_num))) T
      (foldsQX (domE (ht6 i) ((ht6_le i).trans (by norm_num))) j ch Q)).card) :
    ∃ T₀ : Tup E2 (m + j), RepT d (descD basisE2 (ht6 i + 1) d (domE (ht6 i) ((ht6_le i).trans (by norm_num)))
        j ch Q Tc) T₀ ∧ DegLE d T₀ ∧ a - j ≤ (agree (domE (ht6 i) ((ht6_le i).trans (by norm_num))) T₀ Q).card :=
  descD_correctE _ le_rfl (by have := ht6_le i; omega) hd j ch Q a Tc T hj hG hR hT hA

theorem levelX_sem (I : Array Word) (i : ℕ) (L : LevelX) (M₀ : Mem) (Ss : ℕ → List ℕ) (ys : ℕ → ℕ → ℕ → BF64)
    (Q : ℕ → St → Prop) (hN64 : ht6 i + 1 ≤ 64) (hB : regs ≤ L.B) (hcol : fdEnd L.B (ht6 i) ≤ L.colB)
    (hstr : 2 ^ ht6 i ≤ L.str) (hQ : ∀ j, HeapPred (Q j)) (s : St)
    (htr : Inv (semXIR I L.tr s).M ∧ Q 0 (semXIR I L.tr s) ∧
      (∀ x, regs ≤ x → x < L.B → rd (semXIR I L.tr s).M x = rd M₀ x))
    (hgs : GroupsSem I (ht6 i + 1) (ht6 i) L.B L.colB L.str M₀ Ss ys Q (semXIR I L.tr s).M.size L.gs 0) :
    Q (L.gs.map GroupX.nr).sum (semXIR I (levelX i L) s) ∧ Inv (semXIR I (levelX i L) s).M ∧
      (semXIR I (levelX i L) s).o = (semXIR I L.tr s).o ∧
      ∀ x, regs ≤ x → x < L.B → rd (semXIR I (levelX i L) s).M x = rd M₀ x := by
  obtain ⟨t1, t2, t3⟩ := htr
  rw [levelX, semXIR_seq, semXIR_seq]
  generalize semXIR I L.tr s = s1 at t1 t2 t3 hgs
  have hs := t1.1
  simp only [regs] at hs
  have w0 : WF (.blk [.const rRd 0]) := by simp +decide [WF, Prim.dst, rRd]
  have hM0 := inv_sem I w0 t1
  have z0 := size_sem I (.blk [.const rRd 0]) s1
  have v0 : rd (semXIR I (.blk [.const rRd 0]) s1).M rRd = toWord 0 := by
    rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by simp only [rRd]; omega)]; rfl
  have k0 : ∀ x, regs ≤ x → rd (semXIR I (.blk [.const rRd 0]) s1).M x = rd s1.M x := fun x hx ↦
    rd_blk_of_not_dst I _ s1 (by simp only [List.mem_singleton, forall_eq, Prim.dst]; exact
      (ne_of_regs hx (by decide)).symm)
  have q0 : Q 0 (semXIR I (.blk [.const rRd 0]) s1) := hQ 0 s1 _ z0 rfl k0 t2
  have o0 : (semXIR I (.blk [.const rRd 0]) s1).o = s1.o := rfl
  generalize semXIR I (.blk [.const rRd 0]) s1 = s2 at hM0 z0 v0 k0 q0 o0
  obtain ⟨b1, b2, b3, -, -, b6⟩ := groupsX_sem I M₀ Ss ys Q (Nat.le_refl _) hN64 hB hcol hstr hQ L.gs 0 s2
    (by rw [z0]; exact hgs) hM0 q0 v0 (fun x hx hxB ↦ by rw [k0 x hx, t3 x hx hxB])
  rw [Nat.zero_add] at b1
  exact ⟨b1, b2, b3.trans o0, b6⟩

theorem levelX_sem_tr (I : Array Word) (i : ℕ) (L : LevelX) (Ss : ℕ → List ℕ) (ys : ℕ → ℕ → ℕ → BF64)
    (Q : ℕ → St → Prop) (hN64 : ht6 i + 1 ≤ 64) (hBr : regs ≤ L.B) (hcol : fdEnd L.B (ht6 i) ≤ L.colB)
    (hstr : 2 ^ ht6 i ≤ L.str) (hQ : ∀ j, HeapPred (Q j)) (s : St) (hM : Inv s.M)
    {h : ℕ} (hh : h ≤ 64) {m j : ℕ} {bf ch : ℕ → ℕ} {tb tS : ℕ} (htr : L.tr = trIR h m j bf ch tb tS)
    (l : List (E2 × E2)) (W : Wd E2 (2 ^ h) (m + j)) (hm : m + j < 64)
    (hB : ∀ k ≤ j, regs ≤ bf k ∧ bf k + bsz h m j k < 2 ^ 64 ∧ bf k + bsz h m j k ≤ s.M.size)
    (hC : ∀ k < j, regs ≤ ch k ∧ ch k + 4 < 2 ^ 64)
    (hD : ∀ k ≤ j, ∀ k' ≤ j, k ≠ k' → bf k + bsz h m j k ≤ bf k' ∨ bf k' + bsz h m j k' ≤ bf k)
    (hDC : ∀ k < j, ∀ k', 1 ≤ k' → k' ≤ j → ch k + 4 ≤ bf k' ∨ bf k' + bsz h m j k' ≤ ch k)
    (htb : regs ≤ tb) (htS : regs ≤ tS) (hd : tb + 2 * j ≤ tS ∨ tS + 2 * j ≤ tb) (h64 : tb + 2 * j < 2 ^ 64)
    (h64' : tS + 2 * j < 2 ^ 64) (hs1 : tb + 2 * j ≤ s.M.size) (hs2 : tS + 2 * j ≤ s.M.size)
    (hDT : ∀ k ≤ j, (tb + 2 * j ≤ bf k ∨ bf k + bsz h m j k ≤ tb) ∧
      (tS + 2 * j ≤ bf k ∨ bf k + bsz h m j k ≤ tS))
    (hW : HoldsW s.M (bf 0) h (m + j) W)
    (hch : ∀ k < j, rdE2 s.M (ch k) = (l.getD k (0, 0)).1 ∧ rdE2 s.M (ch k + 2) = (l.getD k (0, 0)).2)
    (hQ0 : ∀ t : St, Inv t.M → ChainW t.M h hh m j bf l W → TabW t.M j m tb tS bf j → Q 0 t)
    (hgs : GroupsSem I (ht6 i + 1) (ht6 i) L.B L.colB L.str (semXIR I L.tr s).M Ss ys Q (semXIR I L.tr s).M.size
      L.gs 0) :
    Q (L.gs.map GroupX.nr).sum (semXIR I (levelX i L) s) ∧ Inv (semXIR I (levelX i L) s).M ∧
      (semXIR I (levelX i L) s).o = s.o ∧
      ∀ x, regs ≤ x → x < L.B → rd (semXIR I (levelX i L) s).M x = rd (semXIR I L.tr s).M x := by
  obtain ⟨a1, a2, a3, a4, -, -⟩ := trIR_sem I hh l W s hM hm hB hC hD hDC htb htS hd h64 h64' hs1 hs2 hDT hW hch
  rw [← htr] at a1 a2 a3 a4
  obtain ⟨b1, b2, b3, b4⟩ := levelX_sem I i L (semXIR I L.tr s).M Ss ys Q hN64 hBr hcol hstr hQ s
    ⟨a3, hQ0 _ a3 a1 a2, fun _ _ _ ↦ rfl⟩ hgs
  exact ⟨b1, b2, b3.trans a4, b4⟩

theorem levelX_cols (I : Array Word) (i : ℕ) (L : LevelX) (s : St) {d tb tS : ℕ} (nc : ℕ → ℕ)
    (hN64 : ht6 i + 1 ≤ 64) (hB : regs ≤ L.B) (hE : fdEnd L.B (ht6 i) < 2 ^ 64)
    (hNN : (ht6 i + 1) * (ht6 i + 1) ≤ 8 * 2 ^ ht6 i) (hd : d + 3 ≤ 2 ^ ht6 i) (hcol : fdEnd L.B (ht6 i) ≤ L.colB)
    (hstr : 2 ^ ht6 i ≤ L.str) (htb : regs ≤ tb) (htS : regs ≤ tS)
    (htr : Inv (semXIR I L.tr s).M)
    (hgs : GrpsOK (semXIR I L.tr s).M (ht6 i + 1) (ht6 i) L.B L.colB L.str d tb tS
      (fun q x ↦ rdK (semXIR I L.tr s).M (L.colB + L.str * q + x)) nc (semXIR I L.tr s).M.size L.gs 0) :
    let M₀ := (semXIR I L.tr s).M
    QL M₀ (ht6 i + 1) (ht6 i) L.B L.colB L.str d tb tS (fun q x ↦ rdK M₀ (L.colB + L.str * q + x)) nc
        (L.gs.map GroupX.nr).sum (semXIR I (levelX i L) s) ∧ Inv (semXIR I (levelX i L) s).M ∧
      (semXIR I (levelX i L) s).o = (semXIR I L.tr s).o ∧
      ∀ x, regs ≤ x → x < L.B → rd (semXIR I (levelX i L) s).M x = rd M₀ x := by
  intro M₀
  have hc : regs ≤ L.colB := le_trans hB (le_trans (by simp only [fdEnd]; omega) hcol)
  exact levelX_sem I i L M₀ _ _ (QL M₀ (ht6 i + 1) (ht6 i) L.B L.colB L.str d tb tS
      (fun q x ↦ rdK M₀ (L.colB + L.str * q + x)) nc) hN64 hB hcol hstr
    (fun j ↦ heapPred_QL M₀ _ nc hc j) s
    ⟨htr, ⟨fun _ _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩, fun _ _ _ ↦ rfl⟩
    (groupsSem_L I M₀ _ nc (by omega) (by omega) (by omega) hB hE hNN hd hcol hstr htb htS L.gs 0 hgs)

theorem levelX_back (I : Array Word) (i : ℕ) (L : LevelX) (s : St) {h d tb tS m J : ℕ} (nc : ℕ → ℕ)
    (hh : ht6 i = h) {dom : Fin (2 ^ h) ↪ E2} (hdom : ∀ j, dom j = algebraMap BF64 E2 (ptK j))
    (hN64 : ht6 i + 1 ≤ 64) (hB : regs ≤ L.B) (hE : fdEnd L.B (ht6 i) < 2 ^ 64)
    (hNN : (ht6 i + 1) * (ht6 i + 1) ≤ 8 * 2 ^ ht6 i) (hd : d + 3 ≤ 2 ^ ht6 i) (hcol : fdEnd L.B (ht6 i) ≤ L.colB)
    (hstr : 2 ^ ht6 i ≤ L.str) (htb : regs ≤ tb) (htS : regs ≤ tS)
    (htr : Inv (semXIR I L.tr s).M)
    (hlay : (∀ r < J, (sbList (semXIR I L.tr s).M (ht6 i + 1) (ht6 i) d tS r (colsL (semXIR I L.tr s).M (ht6 i + 1)
      (ht6 i) d tb tS (fun q x ↦ rdK (semXIR I L.tr s).M (L.colB + L.str * q + x)) r)).length = d + 3) →
      GrpsOK (semXIR I L.tr s).M (ht6 i + 1) (ht6 i) L.B L.colB L.str d tb tS
        (fun q x ↦ rdK (semXIR I L.tr s).M (L.colB + L.str * q + x)) nc (semXIR I L.tr s).M.size L.gs 0)
    (hJ : (L.gs.map GroupX.nr).sum = J)
    (rs : List (Rnd E2)) (Q : Wd E2 (2 ^ h) (m + J))
    (hT : TblOK (semXIR I L.tr s).M h tb tS dom m J (rs.map fun r ↦ (r.α, r.β)) Q)
    {Ar : ℕ → ℕ} {t : ℕ} {W : Tup E2 (m + J) →ₗ[E2] E2} {σ : E2} {a : ℕ}
    (hG : GoodRs dom Ar d J t rs Q W σ) (hch : ∀ s, t ≤ s → s + 1 < t + J → Ar s ≤ Ar (s + 1) - 1)
    (ha : 0 < J → a ≤ Ar t - 1) (h3 : ∀ s, t ≤ s → s < t + J → d + 3 ≤ Ar s)
    {Tc : CT E2 m} {P : Tup E2 m}
    (hC : ColsRep d (fun q x ↦ rdK (semXIR I L.tr s).M (L.colB + L.str * q + x)) Tc)
    (hR : RepT d Tc P) (hP : DegLE d P) (hA : aOut Ar a t J ≤ (agree dom P (foldsQ dom J rs Q)).card)
    (hW : foldsW J rs W P = foldsC J rs σ) :
    ∃ (T : Tup E2 (m + J)) (Tc' : CT E2 (m + J)), RepT d Tc' T ∧ DegLE d T ∧ a ≤ (agree dom T Q).card ∧
      W T = σ ∧ ColsRepN d (nc J) (fun q x ↦ rdK (semXIR I (levelX i L) s).M (L.colB + L.str * q + x)) Tc' ∧
      Inv (semXIR I (levelX i L) s).M ∧ (semXIR I (levelX i L) s).o = (semXIR I L.tr s).o ∧
      ∀ x, regs ≤ x → x < L.B → rd (semXIR I (levelX i L) s).M x = rd (semXIR I L.tr s).M x := by
  subst hh
  have hd1 : d + 1 ≤ 2 ^ ht6 i := by omega
  have hlens := lens_back (M₀ := (semXIR I L.tr s).M) (N := ht6 i + 1) (tb := tb) (tS := tS) le_rfl hN64 hd1 hdom
    (fun q x ↦ rdK (semXIR I L.tr s).M (L.colB + L.str * q + x)) J t rs Q W σ a hG hch ha h3 Tc P hR hP hA hW
    hT hC
  have hgs := hlay hlens
  obtain ⟨hQL, hI, hO, hF⟩ := levelX_cols I i L s nc hN64 hB hE hNN hd hcol hstr htb htS htr hgs
  obtain ⟨T, hRT, hTd, hTa, hTW⟩ := roundsBackD basisE2 (N := ht6 i + 1) le_rfl hN64 hd1 hdom J t rs Q W σ a
    hG hch ha h3 Tc P hR hP hA hW
  have hcols := colsL_descD (M₀ := (semXIR I L.tr s).M) (N := ht6 i + 1) (by omega) hN64 hd1
    (fun q x ↦ rdK (semXIR I L.tr s).M (L.colB + L.str * q + x)) J _ Q Tc hT hC
  refine ⟨T, _, hRT, hTd, hTa, hTW, fun u k hq x hx ↦ ?_, hI, hO, hF⟩
  rw [← hcols u k x hx]
  rw [hJ] at hQL
  exact hQL.1 _ hq x hx

/-! ## Level inputs & chain helpers -/

structure LvRun (I : Array Word) (i : ℕ) (L : LevelX) (s : St) (h d tb tS m J : ℕ) (nc : ℕ → ℕ) (nO lo : ℕ)
    (dom : Fin (2 ^ h) ↪ E2) (rs : List (Rnd E2)) (Q : Wd E2 (2 ^ h) (m + J)) (Tc : CT E2 m) : Prop where
  hh : ht6 i = h
  hN64 : ht6 i + 1 ≤ 64
  hNN : (ht6 i + 1) * (ht6 i + 1) ≤ 8 * 2 ^ ht6 i
  hB : regs ≤ L.B
  hE : fdEnd L.B (ht6 i) < 2 ^ 64
  hd : d + 3 ≤ 2 ^ ht6 i
  hcol : fdEnd L.B (ht6 i) ≤ L.colB
  hstr : 2 ^ ht6 i ≤ L.str
  htb : regs ≤ tb
  htS : regs ≤ tS
  htr : Inv (semXIR I L.tr s).M
  hO : (semXIR I L.tr s).o = s.o
  hlay : (∀ r < J, (sbList (semXIR I L.tr s).M (ht6 i + 1) (ht6 i) d tS r (colsL (semXIR I L.tr s).M (ht6 i + 1)
      (ht6 i) d tb tS (fun q x ↦ rdK (semXIR I L.tr s).M (L.colB + L.str * q + x)) r)).length = d + 3) →
    GrpsOK (semXIR I L.tr s).M (ht6 i + 1) (ht6 i) L.B L.colB L.str d tb tS
      (fun q x ↦ rdK (semXIR I L.tr s).M (L.colB + L.str * q + x)) nc (semXIR I L.tr s).M.size L.gs 0
  hJ : (L.gs.map GroupX.nr).sum = J
  hnc : nO ≤ nc J
  hT : TblOK (semXIR I L.tr s).M h tb tS dom m J (rs.map fun r ↦ (r.α, r.β)) Q
  hC : ColsRep d (fun q x ↦ rdK (semXIR I L.tr s).M (L.colB + L.str * q + x)) Tc
  hlo : lo ≤ L.B
  hfr : ∀ x, regs ≤ x → x < lo → rd (semXIR I L.tr s).M x = rd s.M x

theorem levelX_run (I : Array Word) (i : ℕ) (L : LevelX) (s : St) {h d tb tS m J : ℕ} {nc : ℕ → ℕ} {nO lo : ℕ}
    {dom : Fin (2 ^ h) ↪ E2} (hdom : ∀ j, dom j = algebraMap BF64 E2 (ptK j)) {rs : List (Rnd E2)}
    {Q : Wd E2 (2 ^ h) (m + J)} {Tc : CT E2 m} (H : LvRun I i L s h d tb tS m J nc nO lo dom rs Q Tc)
    {Ar : ℕ → ℕ} {t : ℕ} {W : Tup E2 (m + J) →ₗ[E2] E2} {σ : E2} {a : ℕ}
    (hG : GoodRs dom Ar d J t rs Q W σ) (hch : ∀ s, t ≤ s → s + 1 < t + J → Ar s ≤ Ar (s + 1) - 1)
    (ha : 0 < J → a ≤ Ar t - 1) (h3 : ∀ s, t ≤ s → s < t + J → d + 3 ≤ Ar s) {P : Tup E2 m}
    (hR : RepT d Tc P) (hP : DegLE d P) (hA : aOut Ar a t J ≤ (agree dom P (foldsQ dom J rs Q)).card)
    (hW : foldsW J rs W P = foldsC J rs σ) :
    ∃ T : Tup E2 (m + J), DegLE d T ∧ a ≤ (agree dom T Q).card ∧ W T = σ ∧
      RepAt (semXIR I (levelX i L) s).M L d nO T ∧ Inv (semXIR I (levelX i L) s).M ∧
      (semXIR I (levelX i L) s).o = s.o ∧
      ∀ x, regs ≤ x → x < lo → rd (semXIR I (levelX i L) s).M x = rd s.M x := by
  obtain ⟨T, Tc', h1, h2, h3', h4, h5, h6, h7, h8⟩ := levelX_back I i L s nc H.hh hdom H.hN64 H.hB H.hE H.hNN H.hd
    H.hcol H.hstr H.htb H.htS H.htr H.hlay H.hJ rs Q H.hT hG hch ha h3 H.hC hR hP hA hW
  exact ⟨T, h2, h3', h4, ⟨Tc', h1, h5.mono H.hnc⟩, h6, h7.trans H.hO, fun x hx hlo ↦
    (h8 x hx (lt_of_lt_of_le hlo H.hlo)).trans (H.hfr x hx hlo)⟩

section Steps

variable {WI : WtIface E2} {εmax : ℝ≥0∞}

theorem fin_step (I : Array Word) (i : ℕ) (L : LevelX) (s : St) {h ℓ nO lo : ℕ} (V : FinLvS E2 WI (2 ^ h) ℓ) {a : ℕ}
    (hok : FinOKS εmax V a) (hdom : ∀ j, V.Fv.dom j = algebraMap BF64 E2 (ptK j)) (hd1 : 1 ≤ V.Fv.d)
    (w : WI.Wt (0 + ℓ)) (σ : E2) (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) (hw : V.WOK w) (rs : List (Rnd E2)) (sc : List E2)
    (hG : GoodRs V.Fv.dom (fun t ↦ (V.par t).A) V.Fv.d ℓ V.t₀ rs (V.word (cs.take (V.i + 1))) (WI.den w) σ)
    (hA : aOut (fun t ↦ (V.par t).A) a V.t₀ ℓ ≤
      (agree V.Fv.dom (V.Fv.fpoly sc) (foldsQ V.Fv.dom ℓ rs (V.word (cs.take (V.i + 1))))).card)
    (hC : V.WOK w → WI.den (wFolds WI ℓ rs w) (V.Fv.fpoly sc) = foldsC ℓ rs σ)
    (hM : ∃ tb tS nc Tc, RepT V.Fv.d Tc (V.Fv.fpoly sc) ∧
      LvRun I i L s h V.Fv.d tb tS 0 ℓ nc nO lo V.Fv.dom rs (V.word (cs.take (V.i + 1))) Tc) :
    ∃ U : Tup E2 (0 + ℓ), DegLE V.Fv.d U ∧ a ≤ (agree V.Fv.dom U (V.word (cs.take (V.i + 1)))).card ∧
      WI.den w U = σ ∧ RepAt (semXIR I (levelX i L) s).M L V.Fv.d nO U ∧ Inv (semXIR I (levelX i L) s).M ∧
      (semXIR I (levelX i L) s).o = s.o ∧
      ∀ x, regs ≤ x → x < lo → rd (semXIR I (levelX i L) s).M x = rd s.M x := by
  obtain ⟨tb, tS, nc, Tc, hR, H⟩ := hM
  have hC' := hC hw
  rw [den_wFolds] at hC'
  exact levelX_run I i L s hdom H hG hok.hchain hok.ha
    (fun t h1 h2 ↦ h3_of_round (hok.hpar t h1 h2).1 hd1 (H.hh ▸ H.hd)) hR (V.Fv.fdeg sc) hA hC'

theorem mid_step (I : Array Word) (i : ℕ) (L : LevelX) (s : St) {h ℓ n' ℓ' nO lo : ℕ}
    (M : MidLvS E2 WI (2 ^ h) ℓ n' ℓ') (rest : LadS E2 WI n' ℓ') {a : ℕ}
    (hok : MidOKS εmax M a rest.i rest.dom rest.d rest.WOK) (hdom : ∀ j, M.L.dom j = algebraMap BF64 E2 (ptK j))
    (hd1 : 1 ≤ M.L.d) (w : WI.Wt (0 + ℓ)) (σ : E2) (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) (hw : M.WOK w)
    (rs : List (Rnd E2)) (o : TailOut2 E2 M.L.ko M.L.t (2 ^ h))
    (hG : GoodRs M.L.dom (fun t ↦ (M.par t).A) M.L.d ℓ M.t₀ rs (M.word (cs.take (M.i + 1))) (WI.den w) σ)
    (htf : TailFacts2 M.L (foldsQ M.L.dom ℓ rs (M.word (cs.take (M.i + 1)))) (rest.word (cs.take (M.i + 2)))
      (WI.den (wFolds WI ℓ rs w)) (foldsC ℓ rs σ) (aOut (fun t ↦ (M.par t).A) a M.t₀ ℓ) M.A' o)
    (U : Tup E2 (0 + ℓ')) (hU : DegLE rest.d U)
    (hUa : M.A' ≤ (agree rest.dom U (rest.word (cs.take (rest.i + 1)))).card)
    (hUw : WI.den (M.wGlue (wFolds WI ℓ rs w) o) U = gluedC2 (foldsC ℓ rs σ) o.y o.y' o.lam o.c)
    (hM : ∃ tb tS nc Tc, RepT M.L.d Tc (M.L.cand o.hi U) ∧
      LvRun I i L s h M.L.d tb tS 0 ℓ nc nO lo M.L.dom rs (M.word (cs.take (M.i + 1))) Tc) :
    ∃ U₀ : Tup E2 (0 + ℓ), DegLE M.L.d U₀ ∧ a ≤ (agree M.L.dom U₀ (M.word (cs.take (M.i + 1)))).card ∧
      WI.den w U₀ = σ ∧ RepAt (semXIR I (levelX i L) s).M L M.L.d nO U₀ ∧ Inv (semXIR I (levelX i L) s).M ∧
      (semXIR I (levelX i L) s).o = s.o ∧
      ∀ x, regs ≤ x → x < lo → rd (semXIR I (levelX i L) s).M x = rd s.M x := by
  obtain ⟨-, htb, hc⟩ := htf
  rw [hok.den_wGlue w hw rs o, hc] at hUw
  have hi : rest.i + 1 = M.i + 2 := by rw [hok.hi']
  rw [hi, hok.hdom'] at hUa
  rw [hok.hd'] at hU
  obtain ⟨hq, hA⟩ := htb U ((mem_tupleList _ _ _ _ _).mpr ⟨hU, hUa⟩) hUw
  have hq0 := congrFun hq 0
  simp only [coefQ2, Fin.cons_zero, Pi.zero_apply] at hq0
  have hWc : WI.den (wFolds WI ℓ rs w) (M.L.cand o.hi U) = foldsC ℓ rs σ := by
    rw [TailIface.cand, map_add, hok.hWH w hw rs o.hi, add_zero]
    exact sub_eq_zero.mp hq0
  rw [den_wFolds] at hWc
  obtain ⟨tb, tS, nc, Tc, hR, H⟩ := hM
  exact levelX_run I i L s hdom H hG hok.hchain hok.ha
    (fun t h1 h2 ↦ h3_of_round (hok.hpar t h1 h2).1 hd1 (H.hh ▸ H.hd)) hR (M.L.cand_deg U o.hi hU) hA hWc

end Steps

def GlueIn (I : Array Word) (k : ℕ) (L Lp : LevelX) (s₀ : St) (b lo : ℕ) (s : St) {h ℓ n' ℓ' : ℕ}
    (M : MidLvS E2 WtE (2 ^ h) ℓ n' ℓ') (d' nP nO : ℕ) (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word))
    (rs : List (Rnd E2)) (o : TailOut2 E2 M.L.ko M.L.t (2 ^ h)) : Prop :=
  ∀ U : Tup E2 (0 + ℓ'), RepAt s.M Lp d' nP U → Agree s₀ s b → Inv s.M → ∃ tb tS nc Tc, RepT M.L.d Tc (M.L.cand o.hi U) ∧
    LvRun I k L s h M.L.d tb tS 0 ℓ nc nO lo M.L.dom rs (M.word (cs.take (M.i + 1))) Tc

def FinIn (I : Array Word) (k : ℕ) (L : LevelX) (lo : ℕ) (s : St) {h ℓ : ℕ} (V : FinLvS E2 WtE (2 ^ h) ℓ) (nO : ℕ)
    (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) (rs : List (Rnd E2)) (sc : List E2) : Prop :=
  ∃ tb tS nc Tc, RepT V.Fv.d Tc (V.Fv.fpoly sc) ∧
    LvRun I k L s h V.Fv.d tb tS 0 ℓ nc nO lo V.Fv.dom rs (V.word (cs.take (V.i + 1))) Tc

/-- **A slack mid level's runs** on the log `l` (L14; `RunMid` over `roundsPT`/`tailP2` at `chalE2T`): the rounds
return `rs`, the two-point tail returns `o`, the rest is `l'`. -/
def RunMidS {n ℓ n' ℓ' : ℕ} (M : MidLvS E2 WtE n ℓ n' ℓ') (l : List Ev) (rs : List (Rnd E2))
    (o : TailOut2 E2 M.L.ko M.L.t n) (l' : List Ev) : Prop :=
  ∃ l₁ l₃, l = l₁ ++ (l₃ ++ l') ∧ (roundsPT chalE2T M.Tf ℓ).after l₁ = some (.ret rs) ∧
    (tailP2 M.L chalE2T M.ht M.wd M.i M.TO M.TQ (M.vals rs)).after l₃ = some (.ret o)

/-- **A slack final level's runs** on the log `l`: the rounds return `rs`, the final scalars are `sc`. -/
def RunFinS {n ℓ : ℕ} (V : FinLvS E2 WtE n ℓ) (l : List Ev) (rs : List (Rnd E2)) (sc : List E2) : Prop :=
  ∃ l₁ l₃ l₄, l = l₁ ++ (l₃ ++ l₄) ∧ (roundsPT chalE2T V.Tf ℓ).after l₁ = some (.ret rs) ∧
    (readFs chalE2T.toChalIface V.Fv.nf).after l₃ = some (.ret sc)

/-- **The state after the first `j` levels** of 3-level `descX6` (levels `2, …, 3 − j`). -/
def lvRun (I : Array Word) (Lv : ℕ → LevelX) (s₀ : St) : ℕ → St
  | 0 => s₀
  | j + 1 => semXIR I (levelX (2 - j) (Lv (2 - j))) (lvRun I Lv s₀ j)

end Lvm6.XGB
