-- New for P17F (LEAN stream, X): the descent's height-dependent layer at the final shape `P17H` (heights `22 … 18`,
-- caps `2^[6,5,5,6,5]`): the twins, in namespace `Lvm6.XG`, of the declarations of `Lvm6XRead` … `Lvm6XIndChain` that read
-- the deployed heights (`ht6`, `lv6`), with the opening's ladder `ladG`. Every other declaration is `Lvm6.X`'s.
import Lvm6XIndChain
import Lvm6WhirProgG

/-!
# The descent's height-dependent layer at `P17H`

Namespace `Lvm6.XG` shadows `Lvm6.X`'s `ht6`, `lv6` (now `P17H`'s heights and cap levels) and re-proves, at these
heights, the declarations that read them: the readers (`read6IR`, `read6IR_sem`), the descent's cost (`descCost6`),
the program (`levelX`, `descX6`, `GroupOk`, `LevelOk`, `DescOk6`, `descOk6_descX6`, sizes), the decoder at the levels
(`descD_correct6`), the levels' semantics (`levelX_sem`, `levelX_sem_tr`, `levelX_cols`, `levelX_back`) and the chain
of the five levels against the opening's facts at `ladG` (`LvRun`, `Mach`, `chainD`).
-/

set_option autoImplicit false

namespace Lvm6.XG

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner Polynomial
open LeanVM.Protocol.Compile (Ev)
open scoped ENNReal
open Lvm6.X
def occ6 : ℕ → ℕ
  | 0 => 46
  | _ => 32
theorem occ6_le (i : ℕ) : occ6 i ≤ 46 := by unfold occ6; split <;> omega
def rds : ℕ → ℕ
  | 0 => 6
  | _ => 4
def lns : ℕ → ℕ
  | 0 => 130
  | _ => 256

/-! ## From `Lvm6XRead` -/

/-- Level `i`'s tree height at `P17H`: `2^ht` positions. -/
def ht6 : ℕ → ℕ
  | 0 => 22
  | 1 => 21
  | 2 => 20
  | _ => 19

/-- Level `i`'s cap level at `P17H`: `2^lv` cap nodes. -/
def lv6 : ℕ → ℕ
  | 0 => 6
  | 1 => 5
  | 2 => 5
  | _ => 6

/-- **The row the log holds at position `p` of level `i`** under the cap `cap` (`occ6 i` words, hashed order;
the zero row for an erasure). -/
def rows6 (i : ℕ) (L : Log) (cap : List Digest) (p : ℕ) : List BF64 :=
  readRowG (ht6 i) (lv6 i) 0 (occ6 i) L cap p

/-- **The reads of level `i`**: row word `t` of position `p` at `wB + occ6 i · p + t`. -/
def read6IR (i bX pL capW wB : ℕ) : XIR :=
  readGIR bX pL capW wB (2 ^ ht6 i) (ht6 i - lv6 i) 0 (occ6 i)

/-- `wf_read6IR` (twin at `P17H`). -/
theorem wf_read6IR (i bX pL capW wB : ℕ) : WF (read6IR i bX pL capW wB) :=
  wf_readGIR ..

/-- `noLoopT_read6IR` (twin at `P17H`). -/
theorem noLoopT_read6IR (i bX pL capW wB : ℕ) : NoLoopT (read6IR i bX pL capW wB) :=
  noLoopT_readGIR ..

/-- `outs_read6IR` (twin at `P17H`). -/
theorem outs_read6IR (i bX pL capW wB t : ℕ) : outs (read6IR i bX pL capW wB) t = 0 :=
  outs_readGIR ..

/-- `sizeIR_read6IR` (twin at `P17H`). -/
theorem sizeIR_read6IR (i bX pL capW wB : ℕ) : sizeIR (read6IR i bX pL capW wB) = 563 :=
  sizeIR_readGIR ..

/-- The heights are at most `22`. -/
theorem ht6_le (i : ℕ) : ht6 i ≤ 22 := by
  unfold ht6; split <;> omega

/-- Cap levels are below the heights. -/
theorem lv6_le_ht6 (i : ℕ) : lv6 i ≤ ht6 i := by
  match i with
  | 0 | 1 | 2 => decide
  | _ + 3 => simp [lv6, ht6]

/-- **The exact cost of level `i`'s reads**, on every tape. -/
theorem cost_read6IR (i bX pL capW wB t : ℕ) :
    cost (read6IR i bX pL capW wB) t =
      14 + 2 ^ ht6 i * (6572 + 6532 * (ht6 i - lv6 i) + 25 * occ6 i) := by
  have h1 : 2 ^ ht6 i ≤ 2 ^ 22 := Nat.pow_le_pow_right (by norm_num) (ht6_le i)
  have h2 := ht6_le i
  have h3 := occ6_le i
  rw [read6IR, cost_readGIR _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)]
  simp

/-- The four levels' reads together at `P17H`: `864,236,339,256` steps (≈ `2^39.65`), on every tape. -/
theorem cost6_reads (bX pL : ℕ) (capW wB : ℕ → ℕ) (t : ℕ) :
    (List.range 4).foldr (fun i a => cost (read6IR i bX pL (capW i) (wB i)) t + a) 0 = 864236339256 := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.foldr_cons,
    List.foldr_nil, cost_read6IR]
  norm_num [ht6, lv6, occ6]

/-- **The reads of level `i` compute `rows6`**: after the index (`idxIR4`), `read6IR i` stores row word `t` of
position `p` as `rows6 i L cap p`'s word `t` at `wB + occ6 i · p + t`, for the cap `cap` at tape word `capW`; the
index and every heap cell outside the rows are kept. -/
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
  have hh2 : 2 ^ ht6 i ≤ 2 ^ 22 := Nat.pow_le_pow_right (by norm_num) hh
  have hcl' : ∀ q < 2 ^ ht6 i, q / 2 ^ (ht6 i - lv6 i) < cap.length := fun q hq => by
    rw [hcl, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, Nat.add_sub_cancel' hlh]
    exact hq
  have r := readGIR_sem hbX hbX2 hpL c π L hs hq ht s hM hsz s₂ hM₂ hsz₂ hX₂ (ht' := ht6 i) (lv := lv6 i) (z := 0)
    (occ := occ6 i) (capW := capW) (wB := wB) hcl' (by rw [hcl]; exact hcw) (by omega) (by omega)
    (by have := occ6_le i; omega) hcap hwB (by simpa using hwB2)
  simp only [Nat.zero_add] at r
  exact r

/-! ## From `Lvm6XCost` -/

/-- One level's decoder cost at `|S| = m`. -/
def descLvl (i m : ℕ) : ℕ :=
  rds i * lamCost (ht6 i + 1) (ht6 i) m + lns i * laneCost (ht6 i + 1) (ht6 i) m

/-- **The descent's cost** over the four levels, at `|S| = 2^ht6 i`. -/
def descCost6 : ℕ :=
  descLvl 0 (2 ^ ht6 0) + descLvl 1 (2 ^ ht6 1) + descLvl 2 (2 ^ ht6 2) + descLvl 3 (2 ^ ht6 3)

/-- `descLvl_mono` (twin at `P17H`). -/
theorem descLvl_mono (i : ℕ) {m m' : ℕ} (h : m ≤ m') : descLvl i m ≤ descLvl i m' :=
  Nat.add_le_add (Nat.mul_le_mul_left _ (lamCost_mono h)) (Nat.mul_le_mul_left _ (laneCost_mono h))

/-- **Any agreement sets within the domains** cost at most `descCost6`. -/
theorem descCost6_mono (m : ℕ → ℕ) (hm : ∀ i < 4, m i ≤ 2 ^ ht6 i) :
    descLvl 0 (m 0) + descLvl 1 (m 1) + descLvl 2 (m 2) + descLvl 3 (m 3) ≤ descCost6 :=
  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (descLvl_mono 0 (hm 0 (by norm_num)))
    (descLvl_mono 1 (hm 1 (by norm_num)))) (descLvl_mono 2 (hm 2 (by norm_num))))
    (descLvl_mono 3 (hm 3 (by norm_num)))

/-- Level 0's decoder cost at `P17H`. -/
theorem descLvl_0 : descLvl 0 (2 ^ ht6 0) ≤ 28000000000000 := by
  simp only [descLvl, rds, lns, ht6, lamCost, laneCost, treeC, levelC, parentC, bflyC, fwdC, wtabC]
  norm_num

/-- Level 1's decoder cost at `P17H`. -/
theorem descLvl_1 : descLvl 1 (2 ^ ht6 1) ≤ 19000000000000 := by
  simp only [descLvl, rds, lns, ht6, lamCost, laneCost, treeC, levelC, parentC, bflyC, fwdC, wtabC]
  norm_num

/-- Level 2's decoder cost at `P17H`. -/
theorem descLvl_2 : descLvl 2 (2 ^ ht6 2) ≤ 8300000000000 := by
  simp only [descLvl, rds, lns, ht6, lamCost, laneCost, treeC, levelC, parentC, bflyC, fwdC, wtabC]
  norm_num

/-- Level 3's decoder cost at `P17H`. -/
theorem descLvl_3 : descLvl 3 (2 ^ ht6 3) ≤ 3800000000000 := by
  simp only [descLvl, rds, lns, ht6, lamCost, laneCost, treeC, levelC, parentC, bflyC, fwdC, wtabC]
  norm_num

/-- **The descent fits `2^46`** at `P17H` (`≈ 2^45.74`). -/
theorem descCost6_le : descCost6 ≤ 2 ^ 46 := by
  have := descLvl_0; have := descLvl_1; have := descLvl_2; have := descLvl_3
  simp only [descCost6]; omega

/-- **The budget**: readers, descent, a constant part and `8000` steps a tape word fit the declared fuel. -/
theorem budget6 (bX pL : ℕ) (capW wB : ℕ → ℕ) (t d x : ℕ) (hd : d ≤ descCost6) (hx : x ≤ 2 ^ 44) :
    (List.range 4).foldr (fun i a => cost (read6IR i bX pL (capW i) (wB i)) t + a) 0 + d + x + 8000 * t ≤
      2 ^ 47 + 8192 * t := by
  rw [cost6_reads]
  have := descCost6_le
  omega

/-- **The descent's structural obligations at `P17H`** (well formed, no `loopT`, no output, cost within
`descCost6 + 2^44` at `P17H`'s heights). -/
structure DescOk6 (descX : XIR) : Prop where
  wf : WF descX
  noLoopT : NoLoopT descX
  outs : ∀ t, outs descX t = 0
  cost : ∀ t, cost descX t ≤ descCost6 + 2 ^ 44

/-! ## From `Lvm6XDescIR` -/

/-- **A level's decoder cost is within X2's `descLvl`**: at most `rds i` rounds, at most `lns i` lanes
in all, `|S| ≤ m'`. -/
theorem cost_rounds_le (i m m' : ℕ) (hmm : m ≤ m') (ns : List ℕ) (hr : ns.length ≤ rds i)
    (hl : ns.sum ≤ lns i) :
    (ns.map fun n ↦ lamCost (ht6 i + 1) (ht6 i) m + n * laneCost (ht6 i + 1) (ht6 i) m).sum ≤
      descLvl i m' := by
  rw [sum_rounds, descLvl]
  exact Nat.add_le_add (Nat.mul_le_mul hr (lamCost_mono hmm)) (Nat.mul_le_mul hl (laneCost_mono hmm))

/-! ## From `Lvm6XDescProg` -/

/-- The agreement-set builder's budget for a round of `n` lanes at level `i` (affine: X8a F-X8a-1). -/
def sbCap (i n : ℕ) : ℕ := 2 ^ 28 + n * 2 ^ (ht6 i + 13)
/-- A lane loader's budget. -/ def ldCap : ℕ := 2 ^ 26
/-- A level transition's budget. -/ def trCap : ℕ := 2 ^ 38
/-- The level-0 map's budget. -/ def finCap : ℕ := 2 ^ 38

/-- Level `i` on the machine (domain `2^ht6 i`, table dimension `ht6 i + 1`); the round index starts at `0`. -/
def levelX (i : ℕ) (L : LevelX) : XIR :=
  .seq L.tr (.seq (.blk [.const rRd 0]) (groupsX (ht6 i + 1) (ht6 i) L.B L.colB L.str L.gs))

/-- **The descent**: levels 3 down to 0, then the level-0 map `fin`. -/
def descX6 (L : ℕ → LevelX) (fin : XIR) : XIR :=
  .seq (levelX 3 (L 3)) (.seq (levelX 2 (L 2)) (.seq (levelX 1 (L 1))
    (.seq (levelX 0 (L 0)) fin)))

/-- A group of level `i`: builder and loader within budget, `|S|` within the domain, at most `lns i` lanes a round. -/
structure GroupOk (i : ℕ) (g : GroupX) : Prop where
  sb : LoopPart g.sb (sbCap i g.n)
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

/-- `groupsX_struct` (twin at `P17H`). -/
theorem groupsX_struct (i B colB str : ℕ) : ∀ gs : List GroupX, (∀ g ∈ gs, GroupOk i g) →
    WF (groupsX (ht6 i + 1) (ht6 i) B colB str gs) ∧ NoLoopT (groupsX (ht6 i + 1) (ht6 i) B colB str gs) ∧
      ∀ t, outs (groupsX (ht6 i + 1) (ht6 i) B colB str gs) t = 0
  | [], _ => ⟨by simp [groupsX, WF], by simp [groupsX, NoLoopT], fun _ ↦ by simp [groupsX, outs]⟩
  | g :: gs, h => by
    have hg := h g List.mem_cons_self
    obtain ⟨a, b, c⟩ := groupX_struct (N := ht6 i + 1) (ℓ := ht6 i) (B := B) (colB := colB) (str := str) hg.sb hg.ld
    obtain ⟨a', b', c'⟩ := groupsX_struct i B colB str gs fun g' hg' ↦ h g' (List.mem_cons_of_mem _ hg')
    exact ⟨⟨a, a'⟩, ⟨b, b'⟩, fun t ↦ by simp only [groupsX, outs, c, c', Nat.add_zero]⟩

/-- `levelX_struct` (twin at `P17H`). -/
theorem levelX_struct {i : ℕ} {L : LevelX} (h : LevelOk i L) :
    WF (levelX i L) ∧ NoLoopT (levelX i L) ∧ ∀ t, outs (levelX i L) t = 0 := by
  obtain ⟨a, b, c⟩ := groupsX_struct i L.B L.colB L.str L.gs h.gs
  exact ⟨⟨h.tr.wf, by simp +decide [WF], a⟩, ⟨h.tr.noLoopT, trivial, b⟩,
    fun t ↦ by simp only [levelX, outs, h.tr.outs, c, Nat.add_zero]⟩

/-- A group's cost at level `i`: per round the builder and `Λ`, per lane the loader, `laneIR` and the copy. -/
theorem cost_groupX_le {i B colB str : ℕ} {g : GroupX} (h : GroupOk i g) (hnr : g.nr ≤ rds i) (t : ℕ) :
    cost (groupX (ht6 i + 1) (ht6 i) B colB str g) t ≤
      g.nr * (lamCost (ht6 i + 1) (ht6 i) (2 ^ ht6 i) + 2 ^ 28 + 23) +
        g.nr * g.n * (laneCost (ht6 i + 1) (ht6 i) (2 ^ ht6 i) + ldCap + 25 + 13 * 2 ^ ht6 i +
          2 ^ (ht6 i + 13)) + 10 := by
  have h21 := ht6_le i
  have hp : 2 ^ ht6 i ≤ 2 ^ 22 := Nat.pow_le_pow_right (by norm_num) h21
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
      (lamCost (ht6 i + 1) (ht6 i) (2 ^ ht6 i) + 2 ^ 28 + 23) +
        g.n * (laneCost (ht6 i + 1) (ht6 i) (2 ^ ht6 i) + ldCap + 25 + 13 * 2 ^ ht6 i + 2 ^ (ht6 i + 13)) := by
    have := Nat.mul_le_mul_left g.n hX; have := h.sb.cost t
    have := Nat.mul_add g.n (laneCost (ht6 i + 1) (ht6 i) (2 ^ ht6 i) + ldCap + 25 + 13 * 2 ^ ht6 i)
      (2 ^ (ht6 i + 13))
    have := lamCost_mono (N := ht6 i + 1) (ℓ := ht6 i) h.m; simp only [sbCap] at *; omega
  calc 10 + g.nr * (cost g.sb t + lamCost (ht6 i + 1) (ht6 i) g.m + 20 +
        g.n * (cost g.ld t + laneCost (ht6 i + 1) (ht6 i) g.m + 25 + 13 * 2 ^ ht6 i) + 3)
      ≤ 10 + g.nr * ((lamCost (ht6 i + 1) (ht6 i) (2 ^ ht6 i) + 2 ^ 28 + 23) +
        g.n * (laneCost (ht6 i + 1) (ht6 i) (2 ^ ht6 i) + ldCap + 25 + 13 * 2 ^ ht6 i + 2 ^ (ht6 i + 13))) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ hR) _
    _ = _ := by ring

/-- A level's groups. -/
theorem cost_groupsX_le (i B colB str t : ℕ) : ∀ gs : List GroupX, (∀ g ∈ gs, GroupOk i g ∧ g.nr ≤ rds i) →
    cost (groupsX (ht6 i + 1) (ht6 i) B colB str gs) t ≤
      (gs.map GroupX.nr).sum * (lamCost (ht6 i + 1) (ht6 i) (2 ^ ht6 i) + 2 ^ 28 + 23) +
        (gs.map fun g ↦ g.nr * g.n).sum * (laneCost (ht6 i + 1) (ht6 i) (2 ^ ht6 i) + ldCap + 25 +
          13 * 2 ^ ht6 i + 2 ^ (ht6 i + 13)) +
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
  trCap + rds i * (2 ^ 28 + 34) + lns i * (ldCap + 25 + 13 * 2 ^ ht6 i + 2 ^ (ht6 i + 13)) + 4

/-- `cost_levelX_le` (twin at `P17H`). -/
theorem cost_levelX_le {i : ℕ} {L : LevelX} (h : LevelOk i L) (t : ℕ) :
    cost (levelX i L) t ≤ descLvl i (2 ^ ht6 i) + exL i := by
  have hnr : ∀ g ∈ L.gs, g.nr ≤ rds i := fun g hg ↦ le_trans
    (List.le_sum_of_mem (List.mem_map_of_mem (f := GroupX.nr) hg)) h.rounds
  have h1 := cost_groupsX_le i L.B L.colB L.str t L.gs fun g hg ↦ ⟨h.gs g hg, hnr g hg⟩
  have h2 := Nat.mul_le_mul_right (lamCost (ht6 i + 1) (ht6 i) (2 ^ ht6 i) + 2 ^ 28 + 23) h.rounds
  have h3 := Nat.mul_le_mul_right (laneCost (ht6 i + 1) (ht6 i) (2 ^ ht6 i) + ldCap + 25 + 13 * 2 ^ ht6 i +
    2 ^ (ht6 i + 13)) h.lanes
  have h4 := h.tr.cost t
  have h5 := h.len
  have e : cost (.blk [.const rRd 0]) t = 1 := rfl
  simp only [levelX, cost] at e ⊢
  simp only [descLvl, exL]
  nlinarith

/-- **The parts outside the decoder fit `2^44`** at `P17H`. -/
theorem exL_sum_le : exL 0 + exL 1 + exL 2 + exL 3 + finCap + 4 ≤ 2 ^ 44 := by
  simp only [exL, rds, lns, ht6, trCap, ldCap, finCap]
  norm_num

/-- **`DescOk6` of the concrete descent**, from its parts' obligations. -/
theorem descOk6_descX6 {L : ℕ → LevelX} {fin : XIR} (hL : ∀ i < 4, LevelOk i (L i)) (hf : PartOk fin finCap) :
    DescOk6 (descX6 L fin) := by
  obtain ⟨w3, n3, o3⟩ := levelX_struct (hL 3 (by norm_num))
  obtain ⟨w2, n2, o2⟩ := levelX_struct (hL 2 (by norm_num))
  obtain ⟨w1, n1, o1⟩ := levelX_struct (hL 1 (by norm_num))
  obtain ⟨w0, n0, o0⟩ := levelX_struct (hL 0 (by norm_num))
  refine ⟨⟨w3, w2, w1, w0, hf.wf⟩, ⟨n3, n2, n1, n0, hf.noLoopT⟩, fun t ↦ ?_, fun t ↦ ?_⟩
  · simp only [descX6, outs, o3, o2, o1, o0, hf.outs]
  · have c3 := cost_levelX_le (hL 3 (by norm_num)) t
    have c2 := cost_levelX_le (hL 2 (by norm_num)) t
    have c1 := cost_levelX_le (hL 1 (by norm_num)) t
    have c0 := cost_levelX_le (hL 0 (by norm_num)) t
    have cf := hf.cost t
    have hs := exL_sum_le
    simp only [descX6, cost, descCost6]
    omega

/-! ## Program size: `sizeIR descX6 ≤ 2^19` -/


/-- `lamIR`'s statements at every level (`treeIR` unrolls its `ℓ` tree levels): 15,409, 14,754, 14,099, 13,444,
12,789 at `P17`; at `P17H` 16,719 … 14,099 (kernel evaluation). -/
theorem sizeIR_lamIR_le (i m B : ℕ) : sizeIR (lamIR (ht6 i + 1) (ht6 i) m B) ≤ 16719 := by
  have e0 : sizeIR (lamIR 23 22 0 0) = 16719 := by decide +kernel
  have e1 : sizeIR (lamIR 22 21 0 0) = 16064 := by decide +kernel
  have e2 : sizeIR (lamIR 21 20 0 0) = 15409 := by decide +kernel
  have e3 : sizeIR (lamIR 20 19 0 0) = 14754 := by decide +kernel
  rw [sizeIR_lamIR_free]
  rcases i with _ | _ | _ | i
  · exact e0.le.trans (by norm_num)
  · exact e1.le.trans (by norm_num)
  · exact e2.le.trans (by norm_num)
  · exact e3.le.trans (by norm_num)

/-- `laneIR`'s statements at every level: 1,617 (kernel evaluation). -/
theorem sizeIR_laneIR_le (i m B : ℕ) : sizeIR (laneIR (ht6 i + 1) (ht6 i) m B) ≤ 1617 := by
  have e0 : sizeIR (laneIR 23 22 0 0) = 1617 := by decide +kernel
  have e1 : sizeIR (laneIR 22 21 0 0) = 1617 := by decide +kernel
  have e2 : sizeIR (laneIR 21 20 0 0) = 1617 := by decide +kernel
  have e3 : sizeIR (laneIR 20 19 0 0) = 1617 := by decide +kernel
  rw [sizeIR_laneIR_free]
  rcases i with _ | _ | _ | i
  · exact e0.le
  · exact e1.le
  · exact e2.le
  · exact e3.le

/-- `sizeIR_groupsX_le` (twin at `P17H`). -/
theorem sizeIR_groupsX_le (i B colB str : ℕ) : ∀ gs : List GroupX,
    (∀ g ∈ gs, sizeIR g.sb ≤ sbSz ∧ sizeIR g.ld ≤ ldSz) →
    sizeIR (groupsX (ht6 i + 1) (ht6 i) B colB str gs) ≤ gs.length * 42985 + 1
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

/-- `sizeIR_levelX_le` (twin at `P17H`). -/
theorem sizeIR_levelX_le {i : ℕ} {L : LevelX} (h : LevelSz i L) :
    sizeIR (levelX i L) ≤ trSz + gCap i * 42985 + 4 := by
  have h1 := sizeIR_groupsX_le i L.B L.colB L.str L.gs fun g hg ↦ ⟨h.sb g hg, h.ld g hg⟩
  have h2 := Nat.mul_le_mul_right 42985 h.len
  have e : sizeIR (levelX i L) = sizeIR L.tr + (1 + sizeIR (groupsX (ht6 i + 1) (ht6 i) L.B L.colB L.str L.gs) + 1)
    + 1 := rfl
  have := h.tr
  omega

/-- **The descent fits `2^19` statements** (X6a's `size_extX6`): `≤ 472,477`. -/
theorem sizeIR_descX6_le {L : ℕ → LevelX} {fin : XIR} (hS : ∀ i < 4, LevelSz i (L i)) (hf : sizeIR fin ≤ finSz) :
    sizeIR (descX6 L fin) ≤ 2 ^ 19 := by
  have h3 := sizeIR_levelX_le (hS 3 (by norm_num))
  have h2 := sizeIR_levelX_le (hS 2 (by norm_num))
  have h1 := sizeIR_levelX_le (hS 1 (by norm_num))
  have h0 := sizeIR_levelX_le (hS 0 (by norm_num))
  simp only [gCap, trSz] at h3 h2 h1 h0
  simp only [finSz] at hf
  simp only [descX6, sizeIR]
  omega

/-! ## From `Lvm6XDescW` -/

/-- **At the five deployed levels** (`h = ht6 i`, the decoder's table dimension `ht6 i + 1`). -/
theorem descD_correct6 (i : ℕ) {m d : ℕ} (hd : d + 1 ≤ 2 ^ ht6 i) (j : ℕ) (ch : List (E2 × E2))
    (Q : Wd E2 (2 ^ ht6 i) (m + j)) (a : ℕ) (Tc : CT E2 m) (T : Tup E2 m) (hj : d + 3 + j ≤ a)
    (hG : GoodL d (domE (ht6 i) ((ht6_le i).trans (by norm_num))) j ch Q a) (hR : RepT d Tc T)
    (hT : DegLE d T)
    (hA : a ≤ (agree (domE (ht6 i) ((ht6_le i).trans (by norm_num))) T
      (foldsQX (domE (ht6 i) ((ht6_le i).trans (by norm_num))) j ch Q)).card) :
    ∃ T₀ : Tup E2 (m + j), RepT d (descD basisE2 (ht6 i + 1) d (domE (ht6 i) ((ht6_le i).trans (by norm_num)))
        j ch Q Tc) T₀ ∧ DegLE d T₀ ∧ a - j ≤ (agree (domE (ht6 i) ((ht6_le i).trans (by norm_num))) T₀ Q).card :=
  descD_correctE _ le_rfl (by have := ht6_le i; omega) hd j ch Q a Tc T hj hG hR hT hA

/-! ## From `Lvm6XDescGroups` -/

/-- **A level on the machine**: the transition `L.tr`, then `rRd := 0`, then the groups; from a transition whose
end state satisfies `Q 0` with the heap below `B` equal to `M₀`, the level ends in `Q (Σ nr)`. -/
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

/-! ## From `Lvm6XDescTr` -/

/-- **A level with the transition `trIR`** (`levelX_sem`'s transition hypothesis discharged): `M₀` is the heap after
the transition; `Q 0` follows from the chain's words and the tables. -/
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

/-! ## From `Lvm6XDescLv` -/

/-- **A level on the machine, by X9's parts**: from any transition (`M₀` the heap after it), the level ends with
the columns `colsL (Σ nr)` from the columns after the transition, `Inv`, the transition's output, and the heap
below `B` of `M₀`. -/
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


/-! ## From `Lvm6XInd` -/

/-- **The level theorem**: a level run from a transition whose round tables are `TblOK` for the rounds `rs` of the
level's word `Q`, whose layout gives `GrpsOK` once every round's list has `d + 3` positions (`GrpsLay` with `grpsOK_of_lay`, or
EXG's `grpsOK`), and whose columns represent the coefficients `Tc` of a start tuple `P`
with W1's start facts (`GoodRs` a round, `P`'s degree, agreement with the folded word and claim) ends with its first `nc J`
columns representing the coefficients of a tuple `T` of degree `≤ d` agreeing with `Q` on `a` columns and with `W T = σ`
(the backward chain's tuple), `Inv`, the transition's output and the heap below `B` of the transition. -/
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

/-! ## From `Lvm6XIndChain` -/

/-- **A level's machine inputs** at state `s`: the level's numbers, the transition's `Inv` and output, the layout,
the round tables of the rounds `rs` on the level's word `Q`, the start columns representing `Tc`. -/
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

/-- **`levelX_back` from the machine inputs.** -/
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

variable {WI : WtIface E2} {I' : ChalIface E2} {εmax : ℝ≥0∞}

/-- **The final level on the machine**: from the level's opening facts (rounds, final polynomial `fpoly sc`) and
the machine's inputs with start columns representing `fpoly sc`. -/
theorem fin_step (I : Array Word) (i : ℕ) (L : LevelX) (s : St) {h ℓ nO lo : ℕ} (V : FinLv E2 WI (2 ^ h) ℓ) {a : ℕ}
    (hok : FinOK I' εmax V a) (hdom : ∀ j, V.Fv.dom j = algebraMap BF64 E2 (ptK j)) (hd1 : 1 ≤ V.Fv.d)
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

/-- **A mid level on the machine**: from the level's opening facts (rounds, `TailFacts` of the tail `o`), a tuple
`U` of the next level satisfying the next claim, and the machine's inputs with start columns representing
`cand o.hi U`. -/
theorem mid_step (I : Array Word) (i : ℕ) (L : LevelX) (s : St) {h ℓ n' ℓ' nO lo : ℕ}
    (M : MidLv E2 WI (2 ^ h) ℓ n' ℓ') (rest : Lad E2 WI n' ℓ') {a : ℕ}
    (hok : MidOK I' εmax M a rest.i rest.dom rest.d rest.WOK) (hdom : ∀ j, M.L.dom j = algebraMap BF64 E2 (ptK j))
    (hd1 : 1 ≤ M.L.d) (w : WI.Wt (0 + ℓ)) (σ : E2) (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) (hw : M.WOK w)
    (rs : List (Rnd E2)) (o : TailOut E2 M.L.ko M.L.t (2 ^ h))
    (hG : GoodRs M.L.dom (fun t ↦ (M.par t).A) M.L.d ℓ M.t₀ rs (M.word (cs.take (M.i + 1))) (WI.den w) σ)
    (htf : TailFacts M.L (foldsQ M.L.dom ℓ rs (M.word (cs.take (M.i + 1)))) (rest.word (cs.take (M.i + 2)))
      (WI.den (wFolds WI ℓ rs w)) (foldsC ℓ rs σ) (aOut (fun t ↦ (M.par t).A) a M.t₀ ℓ) M.A' o)
    (U : Tup E2 (0 + ℓ')) (hU : DegLE rest.d U)
    (hUa : M.A' ≤ (agree rest.dom U (rest.word (cs.take (rest.i + 1)))).card)
    (hUw : WI.den (M.wGlue (wFolds WI ℓ rs w) o) U = gluedC (foldsC ℓ rs σ) o.y o.lam o.c)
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
  simp only [coefQ, Fin.cons_zero, Pi.zero_apply] at hq0
  have hWc : WI.den (wFolds WI ℓ rs w) (M.L.cand o.hi U) = foldsC ℓ rs σ := by
    rw [TailIface.cand, map_add, hok.hWH w hw rs o.hi, add_zero]
    exact sub_eq_zero.mp hq0
  rw [den_wFolds] at hWc
  obtain ⟨tb, tS, nc, Tc, hR, H⟩ := hM
  exact levelX_run I i L s hdom H hG hok.hchain hok.ha
    (fun t h1 h2 ↦ h3_of_round (hok.hpar t h1 h2).1 hd1 (H.hh ▸ H.hd)) hR (M.L.cand_deg U o.hi hU) hA hWc

end Steps

/-- **A mid level's machine inputs** at state `s` (after the next level `Lp`) for the rounds `rs` and the tail `o`:
for every tuple `U` the next level's first `nP` columns represent (degree `d'`), if the heap below `b` is still the
front's (`s₀`) and `Inv` holds, the level's transition (with the glue) starts from columns representing `cand o.hi U` and keeps the
heap below `lo`. -/
def GlueIn (I : Array Word) (k : ℕ) (L Lp : LevelX) (s₀ : St) (b lo : ℕ) (s : St) {h ℓ n' ℓ' : ℕ}
    (M : MidLv E2 WtE (2 ^ h) ℓ n' ℓ') (d' nP nO : ℕ) (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word))
    (rs : List (Rnd E2)) (o : TailOut E2 M.L.ko M.L.t (2 ^ h)) : Prop :=
  ∀ U : Tup E2 (0 + ℓ'), RepAt s.M Lp d' nP U → Agree s₀ s b → Inv s.M → ∃ tb tS nc Tc, RepT M.L.d Tc (M.L.cand o.hi U) ∧
    LvRun I k L s h M.L.d tb tS 0 ℓ nc nO lo M.L.dom rs (M.word (cs.take (M.i + 1))) Tc

/-- **The final level's machine inputs** at state `s` for the rounds `rs` and the final scalars `sc`. -/
def FinIn (I : Array Word) (k : ℕ) (L : LevelX) (lo : ℕ) (s : St) {h ℓ : ℕ} (V : FinLv E2 WtE (2 ^ h) ℓ) (nO : ℕ)
    (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) (rs : List (Rnd E2)) (sc : List E2) : Prop :=
  ∃ tb tS nc Tc, RepT V.Fv.d Tc (V.Fv.fpoly sc) ∧
    LvRun I k L s h V.Fv.d tb tS 0 ℓ nc nO lo V.Fv.dom rs (V.word (cs.take (V.i + 1))) Tc

/-- **The state after the first `j` levels** of `descX6` (levels `3, …, 4 − j`). -/
def lvRun (I : Array Word) (Lv : ℕ → LevelX) (s₀ : St) : ℕ → St
  | 0 => s₀
  | j + 1 => semXIR I (levelX (3 - j) (Lv (3 - j))) (lvRun I Lv s₀ j)

/-- Level 0's word at `P17H` reads commitment `0` only. -/
theorem ladG_word_take (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) :
    midG0.word (cs.take (midG0.i + 1)) = wordE true 0 (0 + 6) 22 cs := by
  funext u p
  show wordE true 0 (0 + 6) 22 (cs.take 1) u p = wordE true 0 (0 + 6) 22 cs u p
  simp only [wordE, List.getElem?_take, Nat.zero_lt_one, ite_true]

/-- **The descent's machine inputs at `P17H`** (the front's words and challenges, the levels and their glue): for
every decomposition of the opening's log `l` into the levels' runs, each level's inputs at the state the levels below
leave, given that the heap below `b` is still the front's; levels 3–1 keep the heap below `b`, level 0 leaves `n₀`
columns. -/
def Mach (I : Array Word) (Lv : ℕ → LevelX) (n₀ b : ℕ) (s₀ : St)
    (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) (l : List Ev) : Prop :=
  ∀ rs0 o0 l1 rs1 o1 l2 rs2 o2 l3 rs3 sc,
    RunMid midG0 l rs0 o0 l1 → RunMid midG1 l1 rs1 o1 l2 → RunMid midG2 l2 rs2 o2 l3 →
    RunFin finG l3 rs3 sc →
    FinIn I 3 (Lv 3) b (lvRun I Lv s₀ 0) finG (2 * 2 ^ 4) cs rs3 sc ∧
    GlueIn I 2 (Lv 2) (Lv 3) s₀ b b (lvRun I Lv s₀ 1) midG2 finG.Fv.d (2 * 2 ^ 4) (2 * 2 ^ 4) cs rs2 o2 ∧
    GlueIn I 1 (Lv 1) (Lv 2) s₀ b b (lvRun I Lv s₀ 2) midG1 midG2.L.d (2 * 2 ^ 4) (2 * 2 ^ 4) cs rs1 o1 ∧
    GlueIn I 0 (Lv 0) (Lv 1) s₀ b 0 (lvRun I Lv s₀ 3) midG0 midG1.L.d (2 * 2 ^ 4) n₀ cs rs0 o0

/-- **The four levels chained at `P17H`** (the ladder `ladG`): from the opening's facts for a multiaffine claim and
the machine's inputs tied to the opening's log, after level 0 the first `n₀` columns represent a level-0 tuple of
degree `≤ 2^18 + 5` agreeing with commitment 0's word on `1,060,192` columns and satisfying the claim (`Back`'s
facts), with `Inv` and the output of the state before the descent. -/
theorem chainD (I : Array Word) (Lv : ℕ → LevelX) (n₀ b : ℕ) (s₀ : St) (cl : StackClaim6)
    (hma : cl.Multiaffine 24) (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) (l : List Ev)
    (hs : OpenSem WtE chalE2 ladG (w₀ cl) cl.2 (1060198 - 6) cs l) (hM : Mach I Lv n₀ b s₀ cs l) :
    ∃ U : Tup E2 (0 + 6), DegLE (2 ^ 18 - 1 + 6) U ∧
      1060198 - 6 ≤ (agree (domE 22 (by norm_num)) U (wordE true 0 (0 + 6) 22 cs)).card ∧
      WtE.den (w₀ cl) U = cl.2 ∧ RepAt (lvRun I Lv s₀ 4).M (Lv 0) (2 ^ 18 - 1 + 6) n₀ U ∧
      Inv (lvRun I Lv s₀ 4).M ∧ (lvRun I Lv s₀ 4).o = s₀.o := by
  obtain ⟨k0, k1, k2, k3⟩ := ladG_ok
  have hw0 : midG0.WOK (w₀ cl) := ⟨rfl, MA_w₀ cl hma⟩
  obtain ⟨rs0, a0, b0, e0, hr0, hG0, o0, c0, l1, f0, ho0, htf0, hs1⟩ := hs
  obtain ⟨rs1, a1, b1, e1, hr1, hG1, o1, c1, l2, f1, ho1, htf1, hs2⟩ := hs1
  obtain ⟨rs2, a2, b2, e2, hr2, hG2, o2, c2, l3, f2, ho2, htf2, hs3⟩ := hs2
  obtain ⟨rs3, a3, b3, e3, hr3, hG3, sc, c3, d3, f3, hsc, hA3, hC3⟩ := hs3
  obtain ⟨m3, m2, m1, m0⟩ := hM rs0 o0 l1 rs1 o1 l2 rs2 o2 l3 rs3 sc
    ⟨a0, c0, by rw [e0, f0], hr0, ho0⟩ ⟨a1, c1, by rw [e1, f1], hr1, ho1⟩ ⟨a2, c2, by rw [e2, f2], hr2, ho2⟩
    ⟨a3, c3, d3, by rw [e3, f3], hr3, hsc⟩
  have hw1 := k0.hglue _ hw0 rs0 o0
  have hw2 := k1.hglue _ hw1 rs1 o1
  have hw3 := k2.hglue _ hw2 rs2 o2
  have g0 : Agree s₀ (lvRun I Lv s₀ 0) b := fun _ _ _ ↦ rfl
  obtain ⟨U3, hU3, hA3', hW3, hR3, hI3, hO3, hF3⟩ := fin_step I 3 (Lv 3) (lvRun I Lv s₀ 0) finG k3 (fun _ ↦ rfl)
    (by show 1 ≤ 2 ^ 6 - 1 + 4; norm_num) _ _ cs hw3 rs3 sc hG3 hA3 hC3 m3
  have g1 : Agree s₀ (lvRun I Lv s₀ 1) b := g0.step hF3
  obtain ⟨U2, hU2, hA2', hW2, hR2, hI2, hO2, hF2⟩ := mid_step I 2 (Lv 2) (lvRun I Lv s₀ 1) midG2 _ k2 (fun _ ↦ rfl)
    (by show 1 ≤ 2 ^ (9 + 1) - 1 + 4; norm_num) _ _ cs hw2 rs2 o2 hG2 htf2 U3 hU3 hA3' hW3 (m2 U3 hR3 g1 hI3)
  have g2 : Agree s₀ (lvRun I Lv s₀ 2) b := g1.step hF2
  obtain ⟨U1, hU1, hA1', hW1, hR1, hI1, hO1, hF1⟩ := mid_step I 1 (Lv 1) (lvRun I Lv s₀ 2) midG1 _ k1 (fun _ ↦ rfl)
    (by show 1 ≤ 2 ^ (13 + 1) - 1 + 4; norm_num) _ _ cs hw1 rs1 o1 hG1 htf1 U2 hU2 hA2' hW2 (m1 U2 hR2 g2 hI2)
  have g3 : Agree s₀ (lvRun I Lv s₀ 3) b := g2.step hF1
  obtain ⟨U0, hU0, hA0', hW0, hR0, hI0, hO0, -⟩ := mid_step I 0 (Lv 0) (lvRun I Lv s₀ 3) midG0 _ k0 (fun _ ↦ rfl)
    (by show 1 ≤ 2 ^ (17 + 1) - 1 + 6; norm_num) (w₀ cl) cl.2 cs hw0 rs0 o0 hG0 htf0 U1 hU1 hA1'
    hW1 (m0 U1 hR1 g3 hI1)
  have e : midG0.word (cs.take (midG0.i + 1)) = wordE true 0 (0 + 6) 22 cs := ladG_word_take cs
  rw [e] at hA0'
  exact ⟨U0, hU0, hA0', hW0, hR0, hI0, hO0.trans (hO1.trans (hO2.trans hO3))⟩

end Lvm6.XG
