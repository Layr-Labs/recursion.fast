import PackedBundle0245Part1
import PackedBundle0208
import PackedBundle0181Part1
import PackedBundle0240Part1
import PackedBundle0172Part2
import PackedBundle0151Part2
import PackedBundle0154Part3
import Lvm6XFillG

section ScopeLvm6FXBDesc
-- Shape B (B1, 3-level rate-jump WHIR): the descent's height-dependent layer at heights `24, 22, 21` (C32),
-- fold 5 per level, caps `2^[0, 0, 0]`, in namespace `Lvm6.XGB`.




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

/-- Level `i`'s tree height at Shape B (`T0-3L-S6D4-Mid`, `[25, 24, 24]`): `2^ht` positions (`25, 24, 24`). -/
def ht6 : ℕ → ℕ
  | 0 => 25
  | 1 => 24
  | _ => 24

/-- Level `i`'s cap level at Shape B (B1): `2^0 = 1` cap node per level. -/
def lv6 : ℕ → ℕ
  | _ => 0

/-- Level `i`'s occupied row words at Shape B (`A3b`): `32` (`64` packed `u32` lanes at L0; `2 * 2^4` at L1–L2). -/
def occ6 : ℕ → ℕ
  | 0 => 32
  | 1 => 32
  | _ => 32

/-- Level `i`'s fold rounds at Shape B: `6, 4, 4`. -/
def rds : ℕ → ℕ
  | 0 => 6
  | 1 => 4
  | _ => 4

/-- Level `i`'s decoder lane budget at Shape B: `256` at level 0 (`2*8+16+32+64+128`), `72` at level 1 (`2*8+16+32`), `80` at level 2 (`2*8+2*32`). -/
def lns : ℕ → ℕ
  | 0 => 256
  | 1 => 72
  | _ => 80

/-- Level `i`'s residual log-degree `κ` (`15, 11, 7`). -/
def kapD : ℕ → ℕ
  | 0 => 15
  | 1 => 11
  | _ => 7

/-- Level `i`'s fold rounds (`6, 4, 4`). -/
def rndD : ℕ → ℕ
  | 0 => 6
  | 1 => 4
  | _ => 4

/-- Level `i`'s polynomial degree `2^κ − 1 + ℓ`. -/
def dD (i : ℕ) : ℕ := 2 ^ kapD i - 1 + rndD i

/-- Columns decoded by round `r` at level `i` (`2 * 2^r`, so `128` at level 0 round 6 covering all `64` `GF(2^32)` lanes). -/
def ncD (_i r : ℕ) : ℕ := 2 * 2 ^ r

/-- Group count cap per level: `5` at level 0, `3` at level 1, `2` at level 2. -/
def gCap : ℕ → ℕ
  | 0 => 5
  | 1 => 3
  | _ => 2

/-- Level `i`'s parts within their size caps (using `XGB.gCap`). -/
structure LevelSz (i : ℕ) (L : LevelX) : Prop where
  tr : sizeIR L.tr ≤ trSz
  sb : ∀ g ∈ L.gs, sizeIR g.sb ≤ sbSz
  ld : ∀ g ∈ L.gs, sizeIR g.ld ≤ ldSz
  len : L.gs.length ≤ gCap i

/-- The heights are at most `26`. -/
theorem ht6_le (i : ℕ) : ht6 i ≤ 26 := by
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
  have h1 : 2 ^ ht6 i ≤ 2 ^ 26 := Nat.pow_le_pow_right (by norm_num) (ht6_le i)
  have h2 := ht6_le i
  have h3 := occ6_le i
  rw [read6IR, cost_readGIR _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)]
  simp

/-- The three levels' reads together at `T0-3L-S6D4-Mid` (`[25, 24, 24]`, `occ = [32, 32, 32]`): `11,234,426,486,826` steps, on every tape. -/
theorem cost6_reads (bX pL : ℕ) (capW wB : ℕ → ℕ) (t : ℕ) :
    (List.range 3).foldr (fun i a => cost (read6IR i bX pL (capW i) (wB i)) t + a) 0 = 11234426486826 := by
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
  have hh2 : 2 ^ ht6 i ≤ 2 ^ 26 := Nat.pow_le_pow_right (by norm_num) hh
  have hcl' : ∀ q < 2 ^ ht6 i, q / 2 ^ (ht6 i - lv6 i) < cap.length := fun q hq => by
    rw [hcl, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, Nat.add_sub_cancel' hlh]
    exact hq
  have r := readGIR_sem hbX hbX2 hpL c π L hs hq ht s hM hsz s₂ hM₂ hsz₂ hX₂ (ht' := ht6 i) (lv := lv6 i) (z := 0)
    (occ := occ6 i) (capW := capW) (wB := wB) hcl' (by rw [hcl]; exact hcw) (by omega) (by omega)
    (by have := occ6_le i; omega) hcap hwB (by simpa using hwB2)
  simp only [Nat.zero_add] at r
  exact r

/-! ## Descent program definitions -/

/-- Builder's previous-round column bound `K` for a group of `n` lanes at level `i`. -/
def sbK (_i n : ℕ) : ℕ := n / 2

theorem sbK_le (i n : ℕ) : sbK i n ≤ n := by
  unfold sbK; omega

/-- The agreement-set builder's budget for a round of `K` prior lanes at level `i`. -/
def sbCap (i K : ℕ) : ℕ := 2 ^ 30 + K * (5200 * 2 ^ ht6 i)
/-- A lane loader's budget. -/
def ldCap : ℕ := 2 ^ 29
/-- A level transition's budget. -/
def trCap : ℕ := 2 ^ 41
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
    (hUw : WI.den (M.wGlue (wFolds WI ℓ rs w) o) U = gluedCSum (foldsC ℓ rs σ) o.y o.y' o.lam o.cSum)
    (hM : ∃ tb tS nc Tc, RepT M.L.d Tc (M.L.cand o.hi U) ∧
      LvRun I i L s h M.L.d tb tS 0 ℓ nc nO lo M.L.dom rs (M.word (cs.take (M.i + 1))) Tc) :
    ∃ U₀ : Tup E2 (0 + ℓ), DegLE M.L.d U₀ ∧ a ≤ (agree M.L.dom U₀ (M.word (cs.take (M.i + 1)))).card ∧
      WI.den w U₀ = σ ∧ RepAt (semXIR I (levelX i L) s).M L M.L.d nO U₀ ∧ Inv (semXIR I (levelX i L) s).M ∧
      (semXIR I (levelX i L) s).o = s.o ∧
      ∀ x, regs ≤ x → x < lo → rd (semXIR I (levelX i L) s).M x = rd s.M x := by
  obtain ⟨-, htb⟩ := htf
  rw [hok.den_wGlue w hw rs o] at hUw
  have hi : rest.i + 1 = M.i + 2 := by rw [hok.hi']
  rw [hi, hok.hdom'] at hUa
  rw [hok.hd'] at hU
  obtain ⟨hq0, hA⟩ := htb U ((mem_tupleList _ _ _ _ _).mpr ⟨hU, hUa⟩) hUw
  have hWc : WI.den (wFolds WI ℓ rs w) (M.L.cand o.hi U) = foldsC ℓ rs σ := by
    rw [TailIface.cand, map_add, hok.hWH w hw rs o.hi, add_zero]
    exact hq0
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
    (tailP2 M.L chalE2T M.ht M.wd M.i M.TO M.TQ M.TLam M.nBind M.rowBind (M.vals rs)).after l₃ = some (.ret o)

/-- **A slack final level's runs** on the log `l`: the rounds return `rs`, the final scalars are `sc`. -/
def RunFinS {n ℓ : ℕ} (V : FinLvS E2 WtE n ℓ) (l : List Ev) (rs : List (Rnd E2)) (sc : List E2) : Prop :=
  ∃ l₁ l₃ l₄, l = l₁ ++ (l₃ ++ l₄) ∧ (roundsPT chalE2T V.Tf ℓ).after l₁ = some (.ret rs) ∧
    (readFs chalE2T.toChalIface V.Fv.nf).after l₃ = some (.ret sc)

/-- **The state after the first `j` levels** of 3-level `descX6` (levels `2, …, 3 − j`). -/
def lvRun (I : Array Word) (Lv : ℕ → LevelX) (s₀ : St) : ℕ → St
  | 0 => s₀
  | j + 1 => semXIR I (levelX (2 - j) (Lv (2 - j))) (lvRun I Lv s₀ j)

end Lvm6.XGB

end ScopeLvm6FXBDesc

section ScopeLvm6NodeCells
-- New for lvm6 (WP N4-cells). `NodeFacts6`'s input cells, sponge rows and readers on the deployed layout: what
-- follows from the memory read off a candidate pair (stream words, QLT constants, `PUB` lanes = header bytes,
-- `KS` aliases), and the reader definitions. What does not follow is named (module doc, `N4-cells.md`).




/-!
# Input cells, CB-4 sponge rows and readers of `node6V_Q` (WP N4-cells, targets 2–4)

Every fact here is about `memTi Ti L pw p` = `memOf Ti.lay (Ti.zOf …)`, whose `K` cell `n` is the constant
`Ti.lay.cst? n` if any, else the word `Ti.lay.wordK n` read through its source (`zOf`).

* **Stream** (`wsOf`): the stream words are *defined* as the cells `sbC + j`, `j < 2^18`; `QIn6.stream` and
  `ws.length = 2^18` hold by definition (`laneK_wsOf`, `wsOf_length`).
* **QLT** (`QltCst`, layout fact): the deployed `lay.cst` is the exporter's `[(zC, [0]), (qtC, qltData6 P6 lay6)]`;
  `qlt_of_cst` gives `QIn6.table`.
* **`PUB`** (`PubCells`, layout fact): cell `pbC + l` is `PUB` word `pubBase + l`. With CD's `pw = pwOf Ti (hdrBytes x)`
  (`TyRest6`), cell `pbC + l` is header lane `l` (`pub_lane`): **the flag** (lane 1 = `b`) is `1` in node mode
  (`flag_cell`), the key is at `pbC + 11` (`key_cells`), `c'` at `pbC + 7` (`cp_cells`). (NODE3 F1 moved the
  deployed `sigI.vk`, `sigI.cL` to these lanes; RV4 m3: the old `sigI_vk_cells`, `sigI_cL_cells` are removed.)
* **`KS` aliases** (`KSAlias`, layout fact on `ksW`): the alias cells hold the node's sponge rows `X`, `Yl`;
  with K1's `OutRel`/`SpongeLink` (relation facts of the node's own sponge table, `rest`), CB-4 gives `SigKSin`,
  `SigKSinC` (`sigKS_of_alias`) and `hmd` (`md_of_alias`); `B = 3390` (`blocks_P17`).
* **Readers** (`wsOf`, `trOfM`, `σOfM`, `σlOfM` of a memory map `mOf : Stack → Mem`): equal to the cells' values
  wherever `mOf q` agrees with the pair's memory on the stream and signature cells (`readers_of_agree`); `PUB`
  words do not matter there when those cells are not `PUB` (`memTi_pw`).
* **`nodeFacts6_of_cells`**: `NodeFacts6` from the guard, `TGoodE`, the layout facts, the `BITS` cells (not
  constrained by the deployed layout), the node's sponge relations, `hdec` and the readers.
-/

set_option autoImplicit false

namespace Lvm6.Node.Dep

open Multiproof.SmallCaps
open RecursionFast Lvm6.Q Lvm.Replay
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.Har Lvm.E2V LeanVM.Protocol
open Lvm6.QK Lvm6.QD Lvm6.Node Lvm.QSig Lvm.QLink Lvm.Wots Lvm.Bits
open Lvm6.Ty (TInst6 TGoodE NoE3)
open LeanVM.Parameters

/-! ## Stream words -/

/-- **The stream words of a memory**: its `K` cells `sbC + j`, `j < 2^16`. -/
def wsOf (M : Mem) : List Word := (List.range (2 ^ 16)).map fun j ↦ (M.k (sbC + j)).val.toBitVec

theorem wsOf_length (M : Mem) : (wsOf M).length = 2 ^ 16 := by simp [wsOf]

theorem laneK_wsOf (M : Mem) {j : ℕ} (hj : j < 2 ^ 16) : laneK (wsOf M) j = M.k (sbC + j) := by
  simp only [laneK, wsOf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, Option.map_some,
    Option.getD_some]

/-! ## The QLT constants -/

/-- **The deployed layout's constant cells** (the exporter's `specOf`): the zero cell, the QLT table. -/
def QltCst (lay : Lay) : Prop := lay.cst = [(zC, [0]), (qtC, qltData6 P6 lay6)]

/-- `qlt_of_cst` at any table `D` (KDN: the kernel checks it with `D` a variable, so it never evaluates
`qltData6 P6 lay6`). -/
theorem qlt_of_cst_aux {lay : Lay} {D : List FK} (h : lay.cst = [(zC, [0]), (qtC, D)]) (z : ℕ → FK) {x : ℕ}
    (hx : x < D.length) : (memOf lay z).k (qtC + x) = D.getD x 0 := by
  have h1 : ¬ (zC ≤ qtC + x ∧ qtC + x < zC + [(0 : FK)].length) := by
    simp only [zC, qtC, X0, List.length_singleton]; omega
  have h2 : qtC ≤ qtC + x ∧ qtC + x < qtC + D.length := ⟨by omega, by omega⟩
  show (lay.cst? (qtC + x)).getD _ = _
  rw [Lay.cst?, h, List.find?_cons_of_neg (by simpa only [decide_eq_true_eq] using h1),
    List.find?_cons_of_pos (by simpa only [decide_eq_true_eq] using h2)]
  simp

theorem qlt_of_cst {lay : Lay} (h : QltCst lay) (z : ℕ → FK) {x : ℕ} (hx : x < (qltData6 P6 lay6).length) :
    (memOf lay z).k (lay6.qt + x) = (qltData6 P6 lay6).getD x 0 := by
  have e : lay6.qt = qtC := rfl
  rw [e]
  exact qlt_of_cst_aux h z hx

/-! ## `PUB` cells and the header -/

/-- **The deployed layout's `PUB` cells**: `K` cell `pbC + l` (`l < 2^10`) is no constant and holds `PUB` word
`pubBase + l`. -/
def PubCells (Ti : TInst6) : Prop :=
  ∀ l < 2 ^ 10, Ti.lay.cst? (pbC + l) = none ∧ Ti.lay.wordK (pbC + l) = pubBase Ti + l ∧
    Ti.src? (pubBase Ti + l) = some .pub

theorem pub_cell {Ti : TInst6} (hP : PubCells Ti) (L : Lvm.M3.Lay) (pw : ℕ → FK)
    (p : Column L.nuMain × Column L.nuRec) {l : ℕ} (hl : l < 2 ^ 10) :
    (memTi Ti L pw p).k (pbC + l) = pw (pubBase Ti + l) := by
  obtain ⟨h1, h2, h3⟩ := hP l hl
  show (Ti.lay.cst? (pbC + l)).getD (Ti.zOf L pw p.1 p.2 (Ti.lay.wordK (pbC + l))) = _
  rw [h1, Option.getD_none, h2]
  unfold TInst6.zOf
  rw [h3]

/-- `PUB` lane `l` of a header's bytes. -/
theorem pwOf_lane (Ti : TInst6) (H : List UInt8) (l : ℕ) :
    pwOf Ti H (pubBase Ti + l) = w64 (le8 H (8 * l)).toUInt64 := by
  simp [pwOf]

/-- **`PUB` cell `pbC + l` is header lane `l`** (CD's public words). -/
theorem pub_lane {Ti : TInst6} (hP : PubCells Ti) (L : Lvm.M3.Lay) (H : List UInt8)
    (p : Column L.nuMain × Column L.nuRec) {l : ℕ} (hl : l < 2 ^ 10) :
    (memTi Ti L (pwOf Ti H) p).k (pbC + l) = w64 (le8 H (8 * l)).toUInt64 := by
  rw [pub_cell hP L _ p hl, pwOf_lane]

theorem le8_expand (H : List UInt8) (o : ℕ) : le8 H o =
    (H.getD (o + 0) 0).toNat + (H.getD (o + 1) 0).toNat * 2 ^ 8 + (H.getD (o + 2) 0).toNat * 2 ^ 16 +
      (H.getD (o + 3) 0).toNat * 2 ^ 24 + (H.getD (o + 4) 0).toNat * 2 ^ 32 + (H.getD (o + 5) 0).toNat * 2 ^ 40 +
      (H.getD (o + 6) 0).toNat * 2 ^ 48 + (H.getD (o + 7) 0).toNat * 2 ^ 56 := by
  unfold le8
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil, List.map_append,
    List.sum_cons, List.sum_nil, List.sum_append]
  ring

theorem le8_lt (H : List UInt8) (o : ℕ) : le8 H o < 2 ^ 64 := by
  have hb : ∀ t, (H.getD (o + t) 0).toNat < 256 := fun t ↦ (H.getD (o + t) 0).toNat_lt
  have h0 := hb 0; have h1 := hb 1; have h2 := hb 2; have h3 := hb 3
  have h4 := hb 4; have h5 := hb 5; have h6 := hb 6; have h7 := hb 7
  clear hb
  rw [le8_expand]
  generalize (H.getD (o + 0) 0).toNat = b0 at h0 ⊢
  generalize (H.getD (o + 1) 0).toNat = b1 at h1 ⊢
  generalize (H.getD (o + 2) 0).toNat = b2 at h2 ⊢
  generalize (H.getD (o + 3) 0).toNat = b3 at h3 ⊢
  generalize (H.getD (o + 4) 0).toNat = b4 at h4 ⊢
  generalize (H.getD (o + 5) 0).toNat = b5 at h5 ⊢
  generalize (H.getD (o + 6) 0).toNat = b6 at h6 ⊢
  generalize (H.getD (o + 7) 0).toNat = b7 at h7 ⊢
  norm_num
  omega

/-- **Byte `t` of a little-endian word is byte `o + t` of the list.** -/
theorem byteW_le8 (H : List UInt8) (o : ℕ) {t : ℕ} (ht : t < 8) :
    byteW (le8 H o).toUInt64 t = H.getD (o + t) 0 := by
  rw [byteW_toNat _ ht, show (le8 H o).toUInt64.toNat = le8 H o from by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (le8_lt H o)]
  apply UInt8.toNat_inj.mp
  have e : ∀ y : ℕ, y.toUInt8.toNat = y % 256 := fun y ↦ by simp [Nat.toUInt8]
  rw [e, le8_expand]
  have hb : ∀ t, (H.getD (o + t) 0).toNat < 256 := fun t ↦ (H.getD (o + t) 0).toNat_lt
  have h0 := hb 0; have h1 := hb 1; have h2 := hb 2; have h3 := hb 3
  have h4 := hb 4; have h5 := hb 5; have h6 := hb 6; have h7 := hb 7
  clear hb
  interval_cases t <;>
  · generalize (H.getD (o + 0) 0).toNat = b0 at h0 ⊢
    generalize (H.getD (o + 1) 0).toNat = b1 at h1 ⊢
    generalize (H.getD (o + 2) 0).toNat = b2 at h2 ⊢
    generalize (H.getD (o + 3) 0).toNat = b3 at h3 ⊢
    generalize (H.getD (o + 4) 0).toNat = b4 at h4 ⊢
    generalize (H.getD (o + 5) 0).toNat = b5 at h5 ⊢
    generalize (H.getD (o + 6) 0).toNat = b6 at h6 ⊢
    generalize (H.getD (o + 7) 0).toNat = b7 at h7 ⊢
    norm_num
    omega

/-- **Four cells holding header lanes `k … k + 3` are the digest at bytes `8k`.** -/
theorem digAt_lanes {v : ℕ → FK} {a k : ℕ} {H : List UInt8}
    (hv : ∀ l < 4, v (a + l) = w64 (le8 H (8 * (k + l))).toUInt64) : digAt v a = dig32 H (8 * k) := by
  apply Vector.ext
  intro i hi
  simp only [digAt, dig32, Vector.getElem_ofFn]
  rw [digOfW_get _ hi, hv _ (by omega)]
  show byteW (le8 H (8 * (k + i / 8))).toUInt64 (i % 8) = _
  rw [byteW_le8 _ _ (Nat.mod_lt _ (by norm_num))]
  congr 1
  omega

/-- The header's byte layout: the 88 bytes before `vk` (magic, `b`, `n`, `h`, `c'`). -/
theorem hdrBytes_split (x : Hdr) :
    hdrBytes x = (V.magic6 ++ le64 x.b ++ le64 x.n ++ x.h.toList) ++ (x.c'.toList ++ (x.vk.toList ++
      (x.accIn.1.flatMap eBytes ++ eBytes x.accIn.2))) := by
  simp [hdrBytes, List.append_assoc]

theorem len56 (x : Hdr) : (V.magic6 ++ le64 x.b ++ le64 x.n ++ x.h.toList).length = 56 := by
  simp [V.magic6, le64]

theorem dig32_vk (x : Hdr) : dig32 (hdrBytes x) (8 * 11) = x.vk := by
  apply Vector.ext
  intro i hi
  simp only [dig32, Vector.getElem_ofFn]
  rw [hdrBytes_split, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [len56]; omega), len56,
    List.getElem?_append_right (by simp; omega), List.getElem?_append_left (by simp; omega)]
  simp only [Vector.length_toList, Vector.getElem?_toList]
  rw [show 8 * 11 + i - 56 - 32 = i by omega, Vector.getElem?_eq_getElem hi, Option.getD_some]

theorem dig32_cp (x : Hdr) : dig32 (hdrBytes x) (8 * 7) = x.c' := by
  apply Vector.ext
  intro i hi
  simp only [dig32, Vector.getElem_ofFn]
  rw [hdrBytes_split, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [len56]; omega), len56,
    List.getElem?_append_left (by simp; omega)]
  simp only [Vector.getElem?_toList]
  rw [show 8 * 7 + i - 56 = i by omega, Vector.getElem?_eq_getElem hi, Option.getD_some]

section Pub

variable {Ti : TInst6} (hP : PubCells Ti) (L : Lvm.M3.Lay) (x : Hdr) (p : Column L.nuMain × Column L.nuRec)
include hP

/-- The digest at `PUB` cell `pbC + k` is the header's bytes `8k … 8k + 31`. -/
theorem pub_dig {k : ℕ} (hk : k + 4 ≤ 2 ^ 10) :
    digAt (memTi Ti L (pwOf Ti (hdrBytes x)) p).k (pbC + k) = dig32 (hdrBytes x) (8 * k) :=
  digAt_lanes fun l hl ↦ by rw [Nat.add_assoc, pub_lane hP L _ p (by omega)]

/-- **The key's cells**: header lanes 11–14 (FORMAT6 §2: `vk` at byte 88). -/
theorem key_cells : digAt (memTi Ti L (pwOf Ti (hdrBytes x)) p).k (pbC + 11) = x.vk := by
  rw [pub_dig hP L x p (by norm_num), dig32_vk]

/-- **`c'`'s cells**: header lanes 7–10 (FORMAT6 §2: `c'` at byte 56). -/
theorem cp_cells : digAt (memTi Ti L (pwOf Ti (hdrBytes x)) p).k (pbC + 7) = x.c' := by
  rw [pub_dig hP L x p (by norm_num), dig32_cp]

/-- **The flag** (header lane 1 = `b`) is `1` in node mode; `sigIl.flag = sigI.flag = lay6.fg`. -/
theorem flag_cell (hb : x.b = 1) : (memTi Ti L (pwOf Ti (hdrBytes x)) p).k (pbC + 1) = 1 := by
  rw [pub_lane hP L _ p (by norm_num)]
  have e : le8 (hdrBytes x) (8 * 1) = 1 := by
    unfold le8
    have h : ∀ t ∈ List.range 8, ((hdrBytes x).getD (8 * 1 + t) 0).toNat * 2 ^ (8 * t) =
        ((le64 x.b).getD t 0).toNat * 2 ^ (8 * t) := by
      intro t ht
      have ht8 := List.mem_range.mp ht
      rw [hdrBytes_split, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [len56]; omega),
        List.getElem?_append_left (by simp [V.magic6, le64]; omega),
        List.getElem?_append_left (by simp [V.magic6, le64]; omega),
        List.getElem?_append_right (by simp [V.magic6]), List.getD_eq_getElem?_getD,
        show 8 * 1 + t - V.magic6.length = t by simp [V.magic6]]
    rw [List.map_congr_left h, hb]
    decide
  rw [e]
  rfl

omit hP in
/-- Cells whose word is not `PUB` do not depend on the public words. -/
theorem memTi_pw (pw pw' : ℕ → FK) {n : ℕ} (h : Ti.src? (Ti.lay.wordK n) ≠ some .pub) :
    (memTi Ti L pw p).k n = (memTi Ti L pw' p).k n := by
  show (Ti.lay.cst? n).getD (Ti.zOf L pw p.1 p.2 _) = (Ti.lay.cst? n).getD (Ti.zOf L pw' p.1 p.2 _)
  congr 1
  unfold TInst6.zOf
  rcases hs : Ti.src? (Ti.lay.wordK n) with _ | s
  · rfl
  · cases s <;> first | rfl | exact absurd hs h

end Pub

/-! ## CB-4: the `KS` alias cells -/

/-- **The `KS` alias cells** of the deployed layout hold the node's sponge rows: input lanes `X r l` (`r < 912`) at
`xsC + 17 r + l`; output lanes of rows `3072 + r` (`r < 449`) at `ysC + 4 r + l`, of rows `3584 + r` (`r < 400`) at
`ysC + 4·2^10 + 4 r + l`, of row `3034 = B − 1` at `mdC + l`. A layout fact on `Ti.ksW` once `X`, `Yl` are read
off the stack's sponge columns. -/
structure KSAlias (v : ℕ → FK) (X Yl : ℕ → ℕ → K) : Prop where
  xs : ∀ r < 912, ∀ l < 17, v (xsC + 17 * r + l) = FK.ofBF64 (X r l)
  ys : ∀ r < 449, ∀ l < 4, v (ysC + 4 * r + l) = FK.ofBF64 (Yl l (3072 + r))
  ysl : ∀ r < 400, ∀ l < 4, v (ysC + 4 * 2 ^ 10 + 4 * r + l) = FK.ofBF64 (Yl l (3584 + r))
  md : ∀ l < 4, v (mdC + l) = FK.ofBF64 (Yl l 2953)

section KS

variable {v : ℕ → FK} {ks : ℕ → K} {X Yl Mx : ℕ → ℕ → K}

/-- **`Q_sig`'s `KS` hypotheses** (both walks) from the node's sponge relations and the alias cells. -/
theorem sigKS_of_alias (hout : Lvm.KG.OutRel 12 25 ks Yl)
    (hlink : Lvm.KG.SpongeLink 12 (rowsBK2 2954 3471 3936) ks (fun i l ↦ Yl l i) (Lvm.KG.ksMsg 3072 Mx X))
    (hA : KSAlias v X Yl) : SigKSin sigI v ∧ SigKSinC sigIl v := by
  have hn := W.nStepRowsC_eq
  refine ⟨W.sigKSin6 (by norm_num) hout hlink (fun r hr l hl ↦ hA.xs r (by omega) l hl)
    (fun r hr l hl ↦ hA.ys r (by omega) l hl) (fun t ht l hl ↦ ?_) (fun l hl ↦ hA.ys 447 (by norm_num) l hl)
    (fun l hl ↦ hA.ys 448 (by norm_num) l hl),
    W.sigKSinC6 (by norm_num) hout hlink (fun r hr l hl ↦ ?_) (fun r hr l hl ↦ hA.ysl r (by omega) l hl)
      (fun t ht l hl ↦ ?_)⟩
  · have := hA.ys (430 + t) (by omega) l hl
    rw [show ysC + 4 * (430 + t) + l = sigI.yc + 4 * t + l by simp only [sigI]; omega,
      show 3072 + (430 + t) = 3072 + 430 + t by omega] at this
    exact this
  · have := hA.xs (512 + r) (by omega) l hl
    rw [show xsC + 17 * (512 + r) + l = sigIl.xs + 17 * r + l by simp only [sigIl, sigI]; omega] at this
    exact this
  · have := hA.ysl (383 + t) (by omega) l hl
    rw [show ysC + 4 * 2 ^ 10 + 4 * (383 + t) + l = sigIl.yc + 4 * t + l by simp only [sigIl, sigI, hn]; omega,
      show 3584 + (383 + t) = 3584 + 383 + t by omega] at this
    exact this

/-- **CB-4's digest cells** (`hmd`) from the alias cells, at `B = 2954`. -/
theorem md_of_alias (hA : KSAlias v X Yl) : ∀ l < 4, v (sigI.md + l) = FK.ofBF64 (Yl l (2954 - 1)) :=
  fun l hl ↦ hA.md l hl

/-- `B = nBlk (hashedLen6 P6) = 2954` (CB-4's `blocks_P17`). -/
theorem nBlk_P6 : (2954 : ℕ) = Lvm.KSponge.nBlk (hashedLen6 P6) := W.blocks_P17.2.symm

end KS

/-! ## Readers -/

/-- **The child's trace read off a memory map** (the stream words, decoded). -/
def trOfM (mOf : Stack → Mem) (q : Stack) : Trace := decode6 physicalPlan (wsOf (mOf q))

/-- **`σ'` read off a memory map** (cells from `sigI.sg = sgC`). -/
def σOfM (mOf : Stack → Mem) (q : Stack) : Sig := sigAt' (mOf q).k sigI.sg

/-- **`σ_leaf` read off a memory map** (cells from `sigIl.sg = dstC`, chains in `permC` order). -/
def σlOfM (mOf : Stack → Mem) (q : Stack) : Sig := sigAtP (mOf q).k sigIl.sg

theorem digAt_congr {v v' : ℕ → FK} {a : ℕ} (h : ∀ l < 4, v (a + l) = v' (a + l)) : digAt v a = digAt v' a :=
  SigH.digOfW_congr fun l hl ↦ by show (v (a + l)).val = (v' (a + l)).val; rw [h l hl]

theorem sigAt'_congr {v v' : ℕ → FK} {a : ℕ} (h : ∀ i < 597, v (a + i) = v' (a + i)) :
    sigAt' v a = sigAt' v' a := by
  have e1 : v a = v' a := by simpa using h 0 (by norm_num)
  have e2 : (List.range wotsLen).map (fun i => digAt v (a + 1 + 4 * i)) =
      (List.range wotsLen).map (fun i => digAt v' (a + 1 + 4 * i)) :=
    List.map_congr_left fun i hi ↦ digAt_congr fun l hl ↦ by
      have hi' : i < 133 := List.mem_range.mp hi
      rw [show a + 1 + 4 * i + l = a + (1 + 4 * i + l) by omega, h _ (by omega)]
  have e3 : (List.range sigHeight).map (fun t => digAt v (a + 533 + 4 * t)) =
      (List.range sigHeight).map (fun t => digAt v' (a + 533 + 4 * t)) :=
    List.map_congr_left fun t ht ↦ digAt_congr fun l hl ↦ by
      have ht' : t < 16 := List.mem_range.mp ht
      rw [show a + 533 + 4 * t + l = a + (533 + 4 * t + l) by omega, h _ (by omega)]
  rw [sigAt', sigAt', e1, e2, e3]

theorem sigAtP_congr {v v' : ℕ → FK} {a : ℕ} (h : ∀ i < 597, v (a + i) = v' (a + i)) :
    sigAtP v a = sigAtP v' a := by
  have e1 : v a = v' a := by simpa using h 0 (by norm_num)
  have e2 : (List.range wotsLen).map (fun i => digAt v (a + 1 + 4 * posC i)) =
      (List.range wotsLen).map (fun i => digAt v' (a + 1 + 4 * posC i)) :=
    List.map_congr_left fun i hi ↦ digAt_congr fun l hl ↦ by
      have hi' : i < 133 := List.mem_range.mp hi
      have hp : posC i < 133 := by
        obtain ⟨hd, -, hlt, -⟩ := posC_spec hi'
        have hb : ∀ d ≤ 3, gOffC d + (grpC d).length ≤ 133 := by decide +kernel
        exact lt_of_lt_of_le hlt (hb _ hd)
      rw [show a + 1 + 4 * posC i + l = a + (1 + 4 * posC i + l) by omega, h _ (by omega)]
  have e3 : (List.range sigHeight).map (fun t => digAt v (a + 533 + 4 * t)) =
      (List.range sigHeight).map (fun t => digAt v' (a + 533 + 4 * t)) :=
    List.map_congr_left fun t ht ↦ digAt_congr fun l hl ↦ by
      have ht' : t < 16 := List.mem_range.mp ht
      rw [show a + 533 + 4 * t + l = a + (533 + 4 * t + l) by omega, h _ (by omega)]
  rw [sigAtP, sigAtP, e1, e2, e3]

/-- **The readers are the cells' values** wherever the memory map agrees with the pair's memory on the stream
cells and the two signatures' cells. -/
theorem readers_of_agree {M : Mem} {mOf : Stack → Mem} {q : Stack}
    (hs : ∀ j < 2 ^ 16, (mOf q).k (sbC + j) = M.k (sbC + j))
    (hσ : ∀ i < 597, (mOf q).k (sgC + i) = M.k (sgC + i))
    (hσl : ∀ i < 597, (mOf q).k (dstC + i) = M.k (dstC + i)) :
    trOfM mOf q = decode6 physicalPlan (wsOf M) ∧ σOfM mOf q = sigAt' M.k sigI.sg ∧ σlOfM mOf q = sigAtP M.k sigIl.sg := by
  refine ⟨?_, sigAt'_congr hσ, sigAtP_congr hσl⟩
  have e : (List.range (2 ^ 16)).map (fun j ↦ ((mOf q).k (sbC + j)).val.toBitVec) =
      (List.range (2 ^ 16)).map (fun j ↦ (M.k (sbC + j)).val.toBitVec) :=
    List.map_congr_left fun j hj ↦ by rw [hs j (List.mem_range.mp hj)]
  unfold trOfM wsOf
  rw [e]

/-! ## `NodeFacts6` from the cells -/

/-- **`Q_link`'s position bits** (`QIn6.bits` at the deployed layout): free committed cells of the deployed
layout (`bbC`, `.com`; no `BITS` row constrains them). -/
def PosBits6 (ws : List Word) (M : Mem) : Prop :=
  ∀ k < opensP17.length, ∀ j < (opensP17.getD k default).t, ∀ z < (opensP17.getD k default).h,
    M.k (bitBase6 opensP17 lay6 k + (opensP17.getD k default).h * j + z) =
      if ansBit6 P6 ws ((opensP17.getD k default).pd0 + j / (opensP17.getD k default).per)
        (j % (opensP17.getD k default).per * (opensP17.getD k default).h + z) then 1 else 0

/-- **`NodeFacts6` from the cells.** The guard and the relation as in `node6V_Q`; the layout facts `PowAuxIn`,
`QltCst`, `PubCells`, `KSAlias`; the `BITS` cells (`PosBits6`, `SigBits`, `SigBitsC`); the node's own sponge
relations (`OutRel`, `SpongeLink`) and its message rows on the stream (`hM`); the decision; the readers. The
stream words are `wsOf` of the memory, `B = 3035`, the public words CD's `pwOf Ti (hdrBytes x)`. -/
theorem nodeFacts6_of_cells (Φ : Phases) (trOf : Stack → Trace) (σOf σlOf : Stack → Sig) (x : Hdr) (q : Stack)
    (hb : x.b = 1) (Ti : TInst6) (L : Lvm.M3.Lay)
    (p : Column L.nuMain × Column L.nuRec) (N : ℕ) (ks : ℕ → K) (Yl Mx X : ℕ → ℕ → K)
    -- the guard and the relation
    (hQ : Ti.Q = progQ6 Ti.lay) (hwf : Ti.Q.wf = true) (htw : Ti.Q.twinsOk = true) (hE3 : NoE3 Ti.Q Ti.lay)
    (hok : Ti.Ok) (hrd : ReaddOk Ti.Q (memTi Ti L (pwOf Ti (hdrBytes x)) p))
    (hg : TGoodE Ti L (pwOf Ti (hdrBytes x)) p)
    (hinj : GInj N) (hN : (ctxOf Ti.Q).cells .K ≤ N) (hNs : sbC + 2 ^ 16 ≤ N)
    (hinj' : ∀ a b, a < 1024 → b < 1024 → FK.x ^ a = FK.x ^ b → a = b)
    -- the layout facts
    (hpow : PowAuxIn Ti.lay) (hcst : QltCst Ti.lay) (hpub : PubCells Ti)
    (hA : KSAlias (memTi Ti L (pwOf Ti (hdrBytes x)) p).k X Yl)
    -- the `BITS` cells
    (hpb : PosBits6 (wsOf (memTi Ti L (pwOf Ti (hdrBytes x)) p)) (memTi Ti L (pwOf Ti (hdrBytes x)) p))
    (hbits : SigBits sigI (qsig6 sigI sigIl sbC (pS Ti.lay ⟨nK, 0⟩)).1.1 (memTi Ti L (pwOf Ti (hdrBytes x)) p).k)
    (hbitsL : SigBitsC sigIl (qsig6 sigI sigIl sbC (pS Ti.lay ⟨nK, 0⟩)).1.2.pa
      (memTi Ti L (pwOf Ti (hdrBytes x)) p).k)
    (hProj : Multiproof.Plan.ProjectedLinks physicalPlan lay6 opensP17 (memTi Ti L (pwOf Ti (hdrBytes x)) p))
    -- the node's sponge table
    (hout : Lvm.KG.OutRel 12 25 ks Yl)
    (hlink : Lvm.KG.SpongeLink 12 (rowsBK2 2954 3471 3936) ks (fun i l ↦ Yl l i) (Lvm.KG.ksMsg 3072 Mx X))
    (hM : ∀ i < 3072, ∀ l < 17,
      (Mx i l).toBitVec.toNat = lw (wsOf (memTi Ti L (pwOf Ti (hdrBytes x)) p)) (17 * i + l))
    -- the decision
    (hdec : F6 Φ P17 (digAt (memTi Ti L (pwOf Ti (hdrBytes x)) p).k sigI.vk)
      (reassemble6 P6 (semanticTrace (wsOf (memTi Ti L (pwOf Ti (hdrBytes x)) p))))
      (accOf P17 (reassemble6 P6 (semanticTrace (wsOf (memTi Ti L (pwOf Ti (hdrBytes x)) p))))
        (semanticTrace (wsOf (memTi Ti L (pwOf Ti (hdrBytes x)) p)))) = true)
    -- the readers
    (hvk : digAt (memTi Ti L (pwOf Ti (hdrBytes x)) p).k sigI.vk = x.vk)
    (hcL : digAt (memTi Ti L (pwOf Ti (hdrBytes x)) p).k sigI.cL = x.c')
    (htr : trOf q = physicalTrace (wsOf (memTi Ti L (pwOf Ti (hdrBytes x)) p)))
    (hσ : σOf q = sigAt' (memTi Ti L (pwOf Ti (hdrBytes x)) p).k sigI.sg)
    (hσl : σlOf q = sigAtP (memTi Ti L (pwOf Ti (hdrBytes x)) p).k sigIl.sg) :
    NodeFacts6 Φ trOf σOf σlOf x q := by
  set M := memTi Ti L (pwOf Ti (hdrBytes x)) p with hMdef
  have hfl : M.k (pbC + 1) = 1 := flag_cell hpub L x p hb
  have hks := sigKS_of_alias hout hlink hA
  have hin : QIn6 physicalPlan opensP17 lay6 (wsOf M) M := by
    refine ⟨hfl, fun j hj ↦ (laneK_wsOf M hj).symm, ?_, ?_⟩
    · rw [table_kept]
      exact fun _ hx ↦ qlt_of_cst hcst _ hx
    · intro k hk j hj z hz
      rw [posBits_same hk hj]
      exact hpb k hk j hj z hz
  exact ⟨Ti, L, pwOf Ti (hdrBytes x), p, wsOf M, N, 2954, ks, Yl, Mx, X, hQ, hwf, htw, hE3, hok, hrd, hg,
    hin, wsOf_length M, hinj, hN, hNs, hinj', hfl, hks.1, hbits, hfl, hks.2, hbitsL, hProj,
    powRowsHold_of_tgoodE Ti L _ p hok hE3 hg hpow, by norm_num, hout, hlink, nBlk_P6, hM,
    md_of_alias hA, hdec, hvk, hcL, htr, hσ, hσl⟩

end Lvm6.Node.Dep

end ScopeLvm6NodeCells

section ScopeLvm6FXBLv
-- Shape B (`081-43L-23`, `ht = [26, 25, 23]`): the concrete 3-level descent layout inside `mem6B = 2^35`,
-- `wB6`, `bfD`, `tbD`, `tSD`, `BD`, `colBD`, `strD`, `grpD`, `gsD`, `LvD`, `dD_le`, `layoutD`, `glueLay`, `grpsOK`.



set_option autoImplicit false

namespace Lvm6.XGB

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner
open LeanVM.Protocol.Compile (Ev)
open Lvm6.X

/-! ## Rows and layout inside `2^36` -/

/-- Level `i`'s committed rows at `A3b` (`[26, 26, 25]`, `occ = [32, 32, 32]`): `occ6 i · 2^ht6 i` words from `wB6 i`. -/
def wB6 : ℕ → ℕ
  | 0 => 134217728
  | 1 => 2281701376
  | _ => 4429185024

/-- Buffer `k` of level `i` (`bsz (ht6 i) 0 (rndD i) k` words; levels 1–2 buffer `0` is the rows). -/
def bfD : ℕ → ℕ → ℕ
  | 0, k => [15000000000, 23589934592, 27884901888, 30032385536, 31106127360, 31642998272, 31911433728].getD k 0
  | 1, k => [2281701376, 9000000000, 10073741824, 10610612736, 10879048192].getD k 0
  | _, k => [4429185024, 5600000000, 6136870912, 6405306368, 6539524096].getD k 0

/-- The loaders' table. -/
def tbD : ℕ → ℕ
  | 0 => 32045651456
  | 1 => 11013265920
  | _ => 6606632960

/-- The builder's table. -/
def tSD (i : ℕ) : ℕ := tbD i + 16

/-- The decoder's scratch. -/
def BD : ℕ → ℕ
  | 0 => 32045651536
  | 1 => 11013266000
  | _ => 6606633040

/-- The columns. -/
def colBD : ℕ → ℕ
  | 0 => 33500000000
  | 1 => 12500000000
  | _ => 7500000000

/-- The column stride (`2^ht6 i`). -/
def strD (i : ℕ) : ℕ := 2 ^ ht6 i

/-- A group of level `i`: `nr` rounds of `n` columns, the builder's lane bound `K`. -/
def grpD (i nr n K : ℕ) : GroupX :=
  ⟨sbIR (ht6 i + 1) (ht6 i) (BD i) (colBD i) (strD i) (dD i) (tSD i) K, ldF (tbD i) (BD i) (ht6 i), nr, n,
    dD i + 3⟩

/-- Level `i`'s groups: `5 + 3 + 2` split (`L0: [2×8, 1×16, 1×32, 1×64, 1×128]`, `L1: [2×8, 1×16, 1×32]`, `L2: [2×8, 2×32]`). -/
def gsD : ℕ → List GroupX
  | 0 => [grpD 0 2 8 4, grpD 0 1 16 8, grpD 0 1 32 16, grpD 0 1 64 32, grpD 0 1 128 64]
  | 1 => [grpD 1 2 8 4, grpD 1 1 16 8, grpD 1 1 32 16]
  | _ => [grpD 2 2 8 4, grpD 2 2 32 16]

/-- **The levels**: level 1 (fold 4) glues level 2's 32 columns; level 2 (final, residual 8, fold 4) starts from `F.s`. -/
def LvD (F : FrontA) : ℕ → LevelX
  | 0 => ⟨tr0M (kapD 1) 4 (colBD 1) (strD 1) (F.hi 0) (colBD 0) (strD 0) (ht6 0) (wB6 0) (bfD 0) (F.ch 0)
      (tbD 0) (tSD 0), gsD 0, BD 0, colBD 0, strD 0⟩
  | 1 => ⟨trM (kapD 2) 4 4 (colBD 2) (strD 2) (F.hi 1) (colBD 1) (strD 1) (ht6 1) (bfD 1)
      (F.ch 1) (tbD 1) (tSD 1), gsD 1, BD 1, colBD 1, strD 1⟩
  | _ => ⟨trF (kapD 2) 4 F.s (colBD 2) (strD 2) (ht6 2) (bfD 2) (F.ch 2) (tbD 2) (tSD 2), gsD 2, BD 2,
      colBD 2, strD 2⟩

theorem dD_le {i : ℕ} (hi : i < 3) : dD i + 3 ≤ 2 ^ ht6 i := by
  interval_cases i <;> decide +kernel

theorem cost_descX6 (L : ℕ → LevelX) (fin : XIR) (t : ℕ) : cost (descX6 L fin) t =
    cost (levelX 2 (L 2)) t + (cost (levelX 1 (L 1)) t + (cost (levelX 0 (L 0)) t + cost fin t + 1) + 1) + 1 := rfl

/-- **The layout facts** `levelX_cols` and `groupSem_L` need, at every level (inside `2^36`). -/
theorem layoutD {i : ℕ} (hi : i < 3) :
    ht6 i + 1 ≤ 64 ∧ regs ≤ BD i ∧ fdEnd (BD i) (ht6 i) < 2 ^ 64 ∧
      (ht6 i + 1) * (ht6 i + 1) ≤ 8 * 2 ^ ht6 i ∧ dD i + 3 ≤ 2 ^ ht6 i ∧ fdEnd (BD i) (ht6 i) ≤ colBD i ∧
      2 ^ ht6 i ≤ strD i ∧ regs ≤ tbD i ∧ regs ≤ tSD i ∧ tbD i + 2 * rndD i ≤ tSD i ∧
      tSD i + 2 * rndD i + 1 < BD i ∧ colBD i + strD i * 64 ≤ 2 ^ 36 := by
  interval_cases i <;> decide +kernel

/-- **The glue's layout facts** at levels 0–1 (from level `i + 1`'s `2 * 2^(rndD (i+1))` columns): `κ_i = rndD(i+1) + κ_{i+1}`,
the start columns' two rows hold `2^κ + rndD i` coefficients, the regions are disjoint and inside `2^36`. -/
theorem glueLay {i : ℕ} (hi : i < 2) :
    kapD i = rndD (i + 1) + kapD (i + 1) ∧ regs ≤ colBD i ∧ regs ≤ colBD (i + 1) ∧
      2 ^ (rndD (i + 1) + kapD (i + 1)) + rndD i ≤ strD i ∧ 2 ^ kapD (i + 1) ≤ strD (i + 1) ∧
      colBD i + 3 * strD i < 2 ^ 64 ∧ colBD (i + 1) + strD (i + 1) * (2 * 2 ^ rndD (i + 1)) < 2 ^ 64 ∧
      colBD i + 2 * strD i ≤ 2 ^ 36 ∧
      (colBD i + 2 * strD i ≤ colBD (i + 1) ∨ colBD (i + 1) + strD (i + 1) * (2 * 2 ^ rndD (i + 1)) ≤ colBD i) := by
  interval_cases i <;> decide +kernel

/-- **`GrpsOK` at levels 1–2**, from `TabW`, a heap of `≥ 2^36` words, and agreement. -/
theorem grpsOK {i : ℕ} (h1 : 1 ≤ i) (hi : i < 3) {M₀ : Mem} (C₀ : ℕ → ℕ → BF64) {sz : ℕ} (hsz : 2 ^ 36 ≤ sz)
    (hT : TabW M₀ (rndD i) 0 (tbD i) (tSD i) (bfD i) (rndD i))
    (hL : ∀ r < rndD i, (sbList M₀ (ht6 i + 1) (ht6 i) (dD i) (tSD i) r
      (colsL M₀ (ht6 i + 1) (ht6 i) (dD i) (tbD i) (tSD i) C₀ r)).length = dD i + 3) :
    GrpsOK M₀ (ht6 i + 1) (ht6 i) (BD i) (colBD i) (strD i) (dD i) (tbD i) (tSD i) C₀ (ncD i) sz
      (gsD i) 0 := by
  have hbf : ∀ k ≤ rndD i, bfD i k < 2 ^ 64 := fun k hk ↦ by
    interval_cases i <;> simp only [rndD] at hk <;> interval_cases k <;> decide +kernel
  have hR : rndD i < 63 := by interval_cases i <;> decide +kernel
  have hL' : ∀ r j, r + j < rndD i → (sbList M₀ (ht6 i + 1) (ht6 i) (dD i) (tSD i) (r + j)
      (colsL M₀ (ht6 i + 1) (ht6 i) (dD i) (tbD i) (tSD i) C₀ (r + j))).length = dD i + 3 :=
    fun r j h ↦ hL (r + j) h
  interval_cases i
  · simp only [gsD, GrpsOK]
    refine ⟨?_, ?_, ?_, trivial⟩ <;>
      refine grpOK_of hT hbf hR rfl rfl rfl (by decide) (by decide) (le_trans (by decide) hsz) (by decide)
        (fun j hj ↦ ?_) (fun j hj ↦ hL' _ _ (by simp only [grpD, rndD] at hj ⊢; omega)) <;>
      simp only [grpD] at hj <;> interval_cases j <;> decide +kernel
  · simp only [gsD, GrpsOK]
    refine ⟨?_, ?_, trivial⟩ <;>
      refine grpOK_of hT hbf hR rfl rfl rfl (by decide) (by decide) (le_trans (by decide) hsz) (by decide)
        (fun j hj ↦ ?_) (fun j hj ↦ hL' _ _ (by simp only [grpD, rndD] at hj ⊢; omega)) <;>
      simp only [grpD] at hj <;> interval_cases j <;> decide +kernel

end Lvm6.XGB

end ScopeLvm6FXBLv

section ScopeLvm6FXBParts
-- Shape B (B1, 3-level rate-jump WHIR): the descent's parts within their budgets at heights up to `24`.



/-!
# The parts at height `24` (`Lvm6.XGB`)

* **`ldF_part24`**: the loader within `ldCap = 2^28` (`ℓ ≤ 24`).
* **`laneBCost_le24`**, **`sbCost_le24`**: the builder within `2^30 + K · 2^(ℓ + 13)` (`ℓ ≤ 24`).
* **`trM_part28`**: a mid-level transition within `trCap = 2^39` (`h + ℓ ≤ 28`, covering B1 level 1 at `h = 23, ℓ = 5`).
-/

set_option autoImplicit false

namespace Lvm6.XGB

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset
open Lvm6.X

/-- **The loader is a part within `ldCap = 2^28`** (`ℓ ≤ 24`). -/
theorem ldF_part24 (tb B : ℕ) {ℓ : ℕ} (hℓ : ℓ ≤ 24) : PartOk (ldF tb B ℓ) ldCap where
  wf := wf_ldF ..
  noLoopT := noLoopT_ldF ..
  outs t := outs_ldF _ _ _ t
  cost t := by
    have hp : 2 ^ ℓ ≤ 2 ^ 24 := Nat.pow_le_pow_right (by norm_num) hℓ
    rw [cost_ldF _ _ _ t (lt_of_le_of_lt hp (by norm_num)), ldCap]
    omega

/-- One lane of the builder within `5200 * 2^ℓ` (`ℓ ≤ 24`). -/
theorem laneBCost_le24 {ℓ d : ℕ} (hℓ : ℓ ≤ 24) (hd : d + 1 ≤ 2 ^ ℓ) :
    laneBCost (ℓ + 1) ℓ d + 3 ≤ 5200 * 2 ^ ℓ := by
  by_cases h5 : ℓ < 5
  · interval_cases ℓ <;> (unfold laneBCost; norm_num at hd ⊢; omega)
  · have hP1 : 2 ^ ℓ = 2 * 2 ^ (ℓ - 1) := by
      conv_lhs => rw [show ℓ = (ℓ - 1) + 1 by omega, pow_succ]
      ring
    have hP : 5200 * 2 ^ ℓ = 10400 * 2 ^ (ℓ - 1) := by rw [hP1]; ring
    have hH16 : 16 ≤ 2 ^ (ℓ - 1) := by
      calc (16 : ℕ) = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ (ℓ - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    unfold laneBCost
    rw [hP, hP1]
    rw [hP1] at hd
    generalize 2 ^ (ℓ - 1) = H at hd hH16 ⊢
    have h1 : (67 + 14 * (ℓ + 1)) * H ≤ 417 * H := Nat.mul_le_mul_right H (by omega)
    have h2 : ℓ * ((67 + 14 * (ℓ + 1)) * H + 27) ≤ 24 * (417 * H + 27) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega

/-- **The builder within `2^30 + K · (5200 · 2^ℓ)`** at heights up to `24`. -/
theorem sbCost_le24 {ℓ d K : ℕ} (hℓ : ℓ ≤ 24) (hd : d + 1 ≤ 2 ^ ℓ) :
    sbCost (ℓ + 1) ℓ d K ≤ 2 ^ 30 + K * (5200 * 2 ^ ℓ) := by
  have hL := laneBCost_le24 hℓ hd
  have hP : 2 ^ ℓ ≤ 16777216 := (Nat.pow_le_pow_right (by norm_num) hℓ).trans (by norm_num)
  have hF : (ℓ + 1 - 1) * (1077 + 45 * (ℓ + 1)) ≤ 24 * 2202 := Nat.mul_le_mul (by omega) (by omega)
  have := Nat.mul_le_mul_left K hL
  have e : (2 : ℕ) ^ 30 = 1073741824 := by norm_num
  unfold sbCost
  rw [e]
  omega

/-- **A mid-level transition within `trCap = 2^39`** for `h + ℓ ≤ 28` (covers B1 level 1: `h = 23, ℓ = 5`). -/
theorem trM_part28 (κ' ℓ' ℓ colB' str' hA colB str h : ℕ) (bf ch : ℕ → ℕ) (tb tS : ℕ) (hκ : κ' ≤ 20)
    (hℓ' : ℓ' ≤ 6) (hℓ : ℓ ≤ 6) (hc : h + ℓ ≤ 28) : PartOk (trM κ' ℓ' ℓ colB' str' hA colB str h bf ch tb tS) trCap := by
  have hn : 2 ^ κ' ≤ 2 ^ 20 := Nat.pow_le_pow_right (by norm_num) hκ
  have hS : 2 ^ ℓ' ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) hℓ'
  have hg := glueIR_part κ' ℓ' ℓ colB' str' hA colB str (by omega) (by omega)
  have tw := part_tabsIR ℓ 0 tb tS bf 0 ℓ
  refine ⟨⟨hg.wf, wf_foldsIR .., tw.1⟩, ⟨hg.noLoopT, noLoopT_foldsIR .., tw.2.1⟩,
    fun t ↦ ?_, fun t ↦ ?_⟩
  · simp only [trM, trIR, outs, hg.outs, outs_foldsIR, (part_tabsIR ℓ 0 tb tS bf t ℓ).2.2.1, Nat.add_zero]
  · have c1 := cost_foldsIR_le h t 0 ℓ bf ch (by omega)
    have c2 := (part_tabsIR ℓ 0 tb tS bf t ℓ).2.2.2
    have cg := hg.cost t
    have hp : 2 ^ (h + (0 + ℓ)) ≤ 2 ^ 28 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h1 := Nat.mul_le_mul hℓ (show 43 + 152 * 2 ^ (h + (0 + ℓ)) ≤ 43 + 152 * 2 ^ 28 by omega)
    have h2 := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hS) (show 17 + 13 * 2 ^ κ' ≤ 17 + 13 * 2 ^ 20 by omega)
    simp only [trM, trIR, cost, trCap]
    norm_num at h1 h2 c1 cg ⊢
    omega

end Lvm6.XGB

end ScopeLvm6FXBParts

section ScopeLvm6NodeBits
-- New for lvm6 (WP NODE3 phase 3, F2). The deployed circuit's `BITS` classes as typed auxiliary rows (season 1's
-- `BSpec.ablks`): `Q_sig`'s six walk classes and the specialised leaf walk's three, and a new class per
-- (opening, answer lane) for `Q_link`'s position bits (`posSpec6`); the guard's Bool that the layout holds them.







/-!
# `BITS` classes of the deployed circuit (WP NODE3, F2)

Before F2 the `BITS` output cells (`Q_sig`'s `bi … bp`, `bn`, `bh`, `bcl`, `bls`, the leaf walk's, `Q_link`'s
position bits from `lay6.bb`) were free committed words: nothing constrained them. With F2 the exporter's layout
spec adds, per class `S`, the blocks `S.ablks bw` (booleanity of 64 bit words a row, the word read from `wc x`,
each output `oc j x` as the bits' combination; `LvmQTypedBits`), so `LvmBits.row_sound` gives the outputs.

* **`posSpec6 k l`**: opening `k` of `opensP17`, answer lane `l < 2`: one row per draw `q` of the opening's position
  group (entry `pd0 + q`), reading stream cell `sbC + ansLane6 P6 (pd0 + q) + l`. Output `z` is bit `z` of that
  lane (`BOut.bit z`). It goes to `Q_link`'s bit cell `bitBase6 opensP17 lay6 k + h·j + z'` for the position
  `j = q·per + n / h`, bit `z' = n % h` of answer bit `n = 64 l + z` (`QIn6.bits`), when `n < per·h`. The answer's
  unused bits go to a scratch region `lay6.bb + 5120 + 256 k` (unique cells, so no two bits share a cell:
  `Lvm6PlaceBits.posOut_nodup17`; at `P17` level 0 has `19·8 = 152 > 128` unused bits, so the stride is `256`).
* **`sigSpecs6 lay`**: season 1's `SigBits.sigSpecs sigI o` (six classes: the walk's `SigBits`) and
  `QSig.sigSpecsC sigIl sigIl.ys pa` (three: `SigBitsC`), at `qsig6`'s outputs at its pointer `pS lay ⟨nK, 0⟩`.
* **`boolBlk6 S w x`, `outBlk6 S w x`**: row `x` of class `S` (`rowRows6`, `S.chunkRows` at that row, bits from word
  `w`) as two one-iteration aux blocks: the 64 booleanity rows (exactly `2^6` slots), then the word and output rows.
  The exporter lays each as an instance of an aux class per `S` and kind (cost: the class templates plus the
  per-instance cells; one 67-row block padded to `2^7` overflowed the `2^20` slots, NODE3.md).
* **`bitsAuxInB lay`/`bitsAuxInB_sound`**: after the PoW blocks the layout's aux blocks are the rows `bitsRows6`, two
  a row, in order: `∀ S ∈ bitsSpecs6 lay, ∀ x < S.n, ∃ w, boolBlk6 S w x ∈ lay.aux ∧ outBlk6 S w x ∈ lay.aux`.
-/

set_option autoImplicit false

namespace Lvm6.Node.Dep

open Lvm Lvm.Loop Lvm.Typed Lvm.BitsTab Lvm.Bits Lvm.QSig
open Lvm6.Q (opensP17 bitBase6 ansLane6 qsig6)

/-- No bus placement (typed rows read none). -/
def noPl : ℕ → Bool × ℕ := fun _ ↦ (false, 0)

/-- The draws of opening `k`'s position group. -/
def nDraws (k : ℕ) : ℕ := ((opensP17.getD k default).t + (opensP17.getD k default).per - 1) /
  (opensP17.getD k default).per

/-- Answer bits opening `k`'s positions use per draw. -/
def usedBits (k : ℕ) : ℕ := (opensP17.getD k default).per * (opensP17.getD k default).h

/-- The output cell of answer bit `n` of draw `q` of opening `k`: `Q_link`'s position-bit cell, or scratch. -/
def posOut (k q n : ℕ) : ℕ :=
  let o := opensP17.getD k default
  if n < usedBits k ∧ q * o.per + n / o.h < o.t then
    bitBase6 opensP17 lay6 k + o.h * (q * o.per + n / o.h) + n % o.h
  else if n < usedBits k then
    lay6.bb + 4096 + 256 * k + (q * o.per + n / o.h - o.t) * o.h + n % o.h
  else
    lay6.bb + 5120 + 256 * k + q * (128 - usedBits k) + (n - usedBits k)

/-- **`Q_link`'s position bits, opening `k`, answer lane `l`**: one row per draw. -/
def posSpec6 (k l : ℕ) : BSpec :=
  ⟨Nat.log2 (nDraws k) + 1, nDraws k, (List.range 64).map BOut.bit, true,
    fun q ↦ sbC + ansLane6 P6 ((opensP17.getD k default).pd0 + q) + l,
    fun z q ↦ posOut k q (64 * l + z), noPl, 0, by intros; omega⟩

/-- The position classes: openings `0 … 4`, lanes `0, 1`. -/
def posSpecs6 : List BSpec := (List.range opensP17.length).flatMap fun k ↦ [posSpec6 k 0, posSpec6 k 1]

/-- **`Q_sig`'s classes** at its outputs (pointer `pS lay ⟨nK, 0⟩`). -/
def sigSpecs6 (lay : Lay) : List BSpec :=
  let q := qsig6 sigI sigIl sbC (pS lay ⟨nK, 0⟩)
  SigBits.sigSpecs sigI q.1.1 (fun _ ↦ noPl) ++ sigSpecsC sigIl sigIl.ys q.1.2.pa (fun _ ↦ noPl)

def projectionSpecs6 : List BSpec :=
  opensP17.map (Multiproof.Plan.projectionSpec Multiproof.SmallCaps.physicalPlan lay6)

/-- **All `BITS` classes of the deployed circuit.** -/
def bitsSpecs6 (lay : Lay) : List BSpec := (sigSpecs6 lay ++ posSpecs6) ++ projectionSpecs6

/-! ## The guard's Bool -/

/-- Two block lists are equal (heights and rows). -/
def ablksEqB : List ABlk → List ABlk → Bool
  | [], [] => true
  | a :: as, b :: bs => decide (a.l = b.l) && decide (a.rows.map ARow.ops = b.rows.map ARow.ops) && ablksEqB as bs
  | _, _ => false

theorem ablksEqB_sound : ∀ {as bs : List ABlk}, ablksEqB as bs = true → as = bs
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [ablksEqB, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [ablk_eq h.1.1 h.1.2, ablksEqB_sound h.2]
  | [], _ :: _, h => by simp [ablksEqB] at h
  | _ :: _, [], h => by simp [ablksEqB] at h

/-- The rows of every class, in order (`S`, `x`). -/
def bitsRows6 (lay : Lay) : List (BSpec × ℕ) := (bitsSpecs6 lay).flatMap fun S ↦ (List.range S.n).map fun x ↦ (S, x)

/-- The aux blocks `bs` start with the rows `rs`' two blocks each, in order (the bit base read off each booleanity
block). One walk over both lists. -/
def pairsB : List ABlk → List (BSpec × ℕ) → Bool
  | _, [] => true
  | b :: c :: bs, (S, x) :: rs =>
    ablksEqB [b, c] [boolBlk6 S (blkBw b) x, outBlk6 S (blkBw b) x] && pairsB bs rs
  | _, _ :: _ => false

theorem pairsB_sound : ∀ {bs : List ABlk} {rs : List (BSpec × ℕ)}, pairsB bs rs = true →
    ∀ S x, (S, x) ∈ rs → ∃ w, boolBlk6 S w x ∈ bs ∧ outBlk6 S w x ∈ bs
  | _, [], _, _, _, hm => absurd hm (List.not_mem_nil)
  | [], _ :: _, h, _, _, _ => by simp [pairsB] at h
  | [_], _ :: _, h, _, _, _ => by simp [pairsB] at h
  | b :: c :: bs, (S', x') :: rs, h, S, x, hm => by
    simp only [pairsB, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with he | hm'
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      have e := ablksEqB_sound h.1
      simp only [List.cons.injEq, and_true] at e
      exact ⟨blkBw b, e.1 ▸ List.mem_cons_self .., e.2 ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩
    · obtain ⟨w, hb, ho⟩ := pairsB_sound h.2 S x hm'
      exact ⟨w, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ho)⟩

/-- **The `BITS` rows are in the layout**: after the PoW blocks, the aux blocks are the rows of `bitsRows6`, two a
row (booleanity, then word/output), in order (G0: the rows built once, one walk). -/
def bitsAuxInB (lay : Lay) : Bool := pairsB (lay.aux.drop powAns.length) (bitsRows6 lay)

theorem bitsAuxInB_sound {lay : Lay} (h : bitsAuxInB lay = true) :
    ∀ S ∈ bitsSpecs6 lay, ∀ x < S.n, ∃ w, boolBlk6 S w x ∈ lay.aux ∧ outBlk6 S w x ∈ lay.aux := by
  intro S hS x hx
  have hm : (S, x) ∈ bitsRows6 lay :=
    List.mem_flatMap.mpr ⟨S, hS, List.mem_map.mpr ⟨x, List.mem_range.mpr hx, rfl⟩⟩
  obtain ⟨w, hb, ho⟩ := pairsB_sound h S x hm
  exact ⟨w, List.mem_of_mem_drop hb, List.mem_of_mem_drop ho⟩

/-! ## CC's region claims (RV4 B1) -/

/-- **`RegAff` at run time** (CLG's `RegAff`: the source's regions are `regs`, aligned, `w` affine onto the targets). -/
def regAffB (Ti : Lvm6.Ty.TInst6) (s : YSrc) (w : ℕ → ℕ) (regs : List (YReg × ℕ)) : Bool :=
  decide ((Ti.lay.yregs.filter fun r ↦ r.src == s) = regs.map Prod.fst) &&
    regs.all fun p ↦ decide (p.1.base % 2 ^ p.1.log = 0) && decide (p.2 % 2 ^ p.1.log = 0) &&
      (List.range (2 ^ p.1.log)).all fun i ↦ decide (w (p.1.base + i) = p.2 + i)

theorem regAffB_sound {Ti : Lvm6.Ty.TInst6} {s : YSrc} {w : ℕ → ℕ} {regs : List (YReg × ℕ)}
    (h : regAffB Ti s w regs = true) : Lvm6.QC.RegAff Ti s w regs := by
  simp only [regAffB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  exact ⟨h.1, fun p hp ↦ ⟨(h.2 p hp).1.1, (h.2 p hp).1.2, (h.2 p hp).2⟩⟩

/-- **CC's claims 48 and 49 read the deployed layout's regions**: `RegAff` for `com` and `KS` at `regsOf`. -/
def ccRegsB (Ti : Lvm6.Ty.TInst6) : Bool :=
  regAffB Ti .com Ti.comW (regsOf Ti.lay .com) && regAffB Ti .ks Ti.ksW (regsOf Ti.lay .ks)

/-- **Claim 47's base is the layout's `σ′` region** (with `tyLayOkB`'s form of the `σ′` region). -/
theorem sigBgOf_eq {lay : Lay} {bg l : ℕ} (h : (lay.yregs.filter fun r ↦ r.src == .sigma) = [⟨bg, l, .sigma⟩]) :
    sigBgOf lay = bg := by
  simp [sigBgOf, h]

/-- **The node layout's facts with F2 and B1** (`nodeLayB`, the `BITS` classes, CC's regions). -/
def nodeLayB2 (Ti : Lvm6.Ty.TInst6) : Bool := nodeLayB Ti && bitsAuxInB Ti.lay && ccRegsB Ti

end Lvm6.Node.Dep

namespace Lvm6.Node.Dep

/-- **`sigI.sl` is dead in v6**: `qsig6` is the header copy and `qsigSC` (`qsigNoSl`, no `σ_leaf'` loop `slTpl`), so
the program does not read the season-1 field `sl` (σ_leaf lives in `STREAM`/`σ`, FORMAT6 §2, §8). -/
theorem qsig6_sl (s : ℕ) : Lvm6.Q.qsig6 { sigI with sl := s } sigIl sbC = Lvm6.Q.qsig6 sigI sigIl sbC := rfl

end Lvm6.Node.Dep

end ScopeLvm6NodeBits

section ScopeLvm6FXBInd
-- Shape B (B1, 3-level rate-jump WHIR): the descent's machine inputs at levels 1–2 from the front's heap facts
-- (heap `2^33`, 5 folds per level, `bDep = 1,719,664,640`).



/-!
# The 3-level descent's inputs (`Lvm6.XGB`)

* **`bDep = 5,600,000,000`** (levels 2–1 write nothing below it).
* **`CellsOK F`**, **`cellsOK`** (`CellsOK FDep`), **`ChOK`**, **`num`**, **`lvRun_post`**, **`lvRunD`**,
  **`glueD`**, **`lvRun_size`**, **`glueRun`**, **`semXIR_descX6`**.
-/

set_option autoImplicit false

namespace Lvm6.X

open RecursionFast Lvm.X Lvm6.Whir LeanVM.Parameters

/-- Shared front-cell addresses in `[33554432, 67108864)` for the 3-level descent. -/
def FDep : FrontA := ⟨fun i k ↦ 33554432 + 32 * i + 4 * k, fun i ↦ 33554688 + 16 * i, 33554944⟩

/-- `n` `E2` scalars stored at `a + 2k`. -/
def SclOK (M : Mem) (a n : ℕ) (v : List E2) : Prop := ∀ k < n, rdE2 M (a + 2 * k) = v.getD k 0

theorem rdE2_agree {s₀ s : St} {b a : ℕ} (hA : Agree s₀ s b) (ha : regs ≤ a) (hb : a + 2 ≤ b) :
    rdE2 s.M a = rdE2 s₀.M a :=
  rdE2_of_frame (hA a ha (by omega)) (hA (a + 1) (by omega) (by omega))

theorem SclOK.agree {s₀ s : St} {b a n : ℕ} {v : List E2} (h : SclOK s₀.M a n v) (hA : Agree s₀ s b)
    (ha : regs ≤ a) (hb : a + 2 * n ≤ b) : SclOK s.M a n v := fun k hk ↦ by
  rw [rdE2_agree hA (by omega) (by omega)]
  exact h k hk

end Lvm6.X

namespace Lvm6.XGB

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner
open LeanVM.Protocol.Compile (Ev)
open Lvm6.X

/-- **A level's `LvRun`** from the start program's facts at `s1`, the transition's facts (chain, tables, `Inv`,
output, frame `Out`) and the disjointness of the start columns and of `[regs, lo)` from the transition's writes. -/
theorem lvRun_post (I : Array Word) (i : ℕ) (L : LevelX) (s s1 : St) {h d tb tS J : ℕ} {nc : ℕ → ℕ}
    {nO lo : ℕ} (hh : ht6 i = h) (hh64 : h ≤ 64) {bf : ℕ → ℕ} {rs : List (Rnd E2)} {Q : Wd E2 (2 ^ h) (0 + J)}
    {Tc : CT E2 0} (Out : ℕ → Prop) (hG2 : s1.o = s.o)
    (hG3 : ColsRep d (fun q x ↦ rdK s1.M (L.colB + L.str * q + x)) Tc)
    (hG4 : ∀ x, regs ≤ x → x < lo → rd s1.M x = rd s.M x)
    (hT1 : ChainW (semXIR I L.tr s).M h hh64 0 J bf (rs.map fun r ↦ (r.α, r.β)) Q)
    (hT2 : TabW (semXIR I L.tr s).M J 0 tb tS bf J) (hT3 : Inv (semXIR I L.tr s).M)
    (hT4 : (semXIR I L.tr s).o = s1.o)
    (hT5 : ∀ x, regs ≤ x → Out x → rd (semXIR I L.tr s).M x = rd s1.M x)
    (hcolO : ∀ x, L.colB ≤ x → x < L.colB + 2 * L.str → Out x) (hcolR : regs ≤ L.colB)
    (hloO : ∀ x, x < lo → Out x) (hbf : ∀ k ≤ J, bf k < 2 ^ 64) (hJ63 : J < 63)
    (hN64 : ht6 i + 1 ≤ 64) (hNN : (ht6 i + 1) * (ht6 i + 1) ≤ 8 * 2 ^ ht6 i) (hB : regs ≤ L.B)
    (hE : fdEnd L.B (ht6 i) < 2 ^ 64) (hd : d + 3 ≤ 2 ^ ht6 i) (hcol : fdEnd L.B (ht6 i) ≤ L.colB)
    (hstr : 2 ^ ht6 i ≤ L.str) (htb : regs ≤ tb) (htS : regs ≤ tS) (hlo : lo ≤ L.B)
    (hgs : (∀ r < J, (sbList (semXIR I L.tr s).M (ht6 i + 1) (ht6 i) d tS r (colsL (semXIR I L.tr s).M (ht6 i + 1)
      (ht6 i) d tb tS (fun q x ↦ rdK (semXIR I L.tr s).M (L.colB + L.str * q + x)) r)).length = d + 3) →
      GrpsOK (semXIR I L.tr s).M (ht6 i + 1) (ht6 i) L.B L.colB L.str d tb tS
        (fun q x ↦ rdK (semXIR I L.tr s).M (L.colB + L.str * q + x)) nc (semXIR I L.tr s).M.size L.gs 0)
    (hJ : (L.gs.map GroupX.nr).sum = J) (hnc : nO ≤ nc J) :
    LvRun I i L s h d tb tS 0 J nc nO lo (domE h hh64) rs Q Tc := by
  refine ⟨hh, hN64, hNN, hB, hE, hd, hcol, hstr, htb, htS, hT3, hT4.trans hG2, hgs, hJ, hnc,
    tblOK_of_chain hh64 J bf _ Q hT1 fun r hr ↦ TabW.entries hT2 hbf (by omega) hr hr, ?_, hlo,
    fun x hx hlx ↦ (hT5 x hx (hloO x hlx)).trans (hG4 x hx hlx)⟩
  intro u i' x hx
  have hu : bitsToNat u = 0 := bitsToNat_fin0 u
  have hi2 := i'.isLt
  have hc : L.str * (2 * bitsToNat u + (i' : ℕ)) + x < 2 * L.str := by
    rw [hu]; rcases (show (i' : ℕ) = 0 ∨ (i' : ℕ) = 1 by omega) with e | e <;> rw [e] <;> omega
  show wK (rd (semXIR I L.tr s).M (L.colB + L.str * (2 * bitsToNat u + i') + x)) = _
  rw [hT5 _ (by omega) (hcolO _ (by omega) (by omega))]
  exact hG3 u i' x hx

/-- Levels 2–1 write nothing below `bDep` (the rows of commitments 0–2 and the front's cells lie below it). -/
def bDep : ℕ := 5600000000

/-- **The challenge pairs** of a level's `J` rounds at the cells `c k`. -/
def ChOK (M : Mem) (c : ℕ → ℕ) (J : ℕ) (rs : List (Rnd E2)) : Prop :=
  ∀ k < J, rdE2 M (c k) = ((rs.map fun r ↦ (r.α, r.β)).getD k (0, 0)).1 ∧
    rdE2 M (c k + 2) = ((rs.map fun r ↦ (r.α, r.β)).getD k (0, 0)).2

/-- **FrontA's cells** lie in `[regs, wB6 0)` (below every region the 3-level descent writes). -/
def CellsOK (F : FrontA) : Prop :=
  (∀ i < 3, ∀ k < rndD i, regs ≤ F.ch i k ∧ F.ch i k + 4 ≤ wB6 0) ∧
    (∀ i < 2, regs ≤ F.hi i ∧ F.hi i + 2 * rndD i + 1 ≤ wB6 0) ∧ regs ≤ F.s ∧ F.s + 2 * (2 ^ 7 + 4) + 1 ≤ wB6 0

/-- **`FDep`'s cells** satisfy `CellsOK` at B1. -/
theorem cellsOK : CellsOK FDep := by
  have hw0 : wB6 0 = 134217728 := rfl
  have hreg : regs = 256 := rfl
  refine ⟨fun i hi k hk ↦ ?_, fun i hi ↦ ?_, ?_, ?_⟩
  · interval_cases i <;> simp only [rndD] at hk <;> simp only [FDep, hw0, hreg] <;> omega
  · interval_cases i <;> simp only [rndD, FDep, hw0, hreg] <;> omega
  · simp only [FDep, hreg]; norm_num
  · simp only [FDep, hw0]; norm_num

theorem ChOK.agree {s₀ s : St} {b J : ℕ} {c : ℕ → ℕ} {rs : List (Rnd E2)} (h : ChOK s₀.M c J rs)
    (hA : Agree s₀ s b) (hc : ∀ k < J, regs ≤ c k ∧ c k + 4 ≤ b) : ChOK s.M c J rs := fun k hk ↦ by
  obtain ⟨c1, c2⟩ := hc k hk
  rw [rdE2_agree hA c1 (by omega), rdE2_agree hA (by omega) (by omega)]
  exact h k hk

/-- Layout arithmetic for levels 1–2 at `A3b` (`2^36` heap, `rndD i` folds). -/
theorem num {i : ℕ} (h1 : 1 ≤ i) (h3 : i < 3) :
    ((gsD i).map GroupX.nr).sum = rndD i ∧ 2 * 2 ^ rndD i ≤ ncD i (rndD i) ∧ 1 ≤ dD i ∧
    (∀ k ≤ rndD i, regs ≤ bfD i k ∧ bfD i k + bsz (ht6 i) 0 (rndD i) k ≤ 2 ^ 36 ∧ wB6 0 ≤ bfD i k) ∧
    (∀ k ≤ rndD i, ∀ k' ≤ rndD i, k ≠ k' → bfD i k + bsz (ht6 i) 0 (rndD i) k ≤ bfD i k' ∨
      bfD i k' + bsz (ht6 i) 0 (rndD i) k' ≤ bfD i k) ∧
    (∀ k ≤ rndD i, 1 ≤ k → bDep ≤ bfD i k ∧ bfD i k + bsz (ht6 i) 0 (rndD i) k ≤ colBD i) ∧
    (∀ k ≤ rndD i, (tbD i + 2 * rndD i ≤ bfD i k ∨ bfD i k + bsz (ht6 i) 0 (rndD i) k ≤ tbD i) ∧
      (tSD i + 2 * rndD i ≤ bfD i k ∨ bfD i k + bsz (ht6 i) 0 (rndD i) k ≤ tSD i)) ∧
    bDep ≤ tbD i ∧ tbD i + 2 * rndD i ≤ tSD i ∧ tSD i + 2 * rndD i ≤ colBD i ∧ bDep ≤ BD i ∧
    colBD i + 2 * strD i ≤ 2 ^ 36 ∧ bfD i 0 = wB6 i ∧ wB6 i + 2 * 2 ^ (ht6 i + (0 + rndD i)) ≤ bDep ∧
    wB6 0 ≤ wB6 i ∧ rndD i < 63 := by
  interval_cases i <;> decide +kernel

/-- **Levels 1–2**: the start program's facts at `s1` and the level's word and challenges in `s` give `LvRun`. -/
theorem lvRunD (I : Array Word) (F : FrontA) (hF : CellsOK F) {i : ℕ} (h1 : 1 ≤ i) (h3 : i < 3) (L : LevelX)
    (hL : L = ⟨L.tr, gsD i, BD i, colBD i, strD i⟩) {h : ℕ} (hh : ht6 i = h) (hh64 : h ≤ 64)
    (s s1 : St) (hsz : 2 ^ 36 ≤ s.M.size) (G : XIR)
    (htrE : L.tr = .seq G (trIR (ht6 i) 0 (rndD i) (bfD i) (F.ch i) (tbD i) (tSD i))) (hs1e : semXIR I G s = s1)
    (hG1 : Inv s1.M) (hG2 : s1.o = s.o) {Tc : CT E2 0}
    (hG3 : ColsRep (dD i) (fun q x ↦ rdK s1.M (colBD i + strD i * q + x)) Tc)
    (hG4 : ∀ x, regs ≤ x → (x < colBD i ∨ colBD i + 2 * strD i ≤ x) → rd s1.M x = rd s.M x)
    {rs : List (Rnd E2)} {Q : Wd E2 (2 ^ h) (0 + rndD i)}
    (hW : HoldsW s.M (wB6 i) h (0 + rndD i) Q) (hch : ChOK s.M (F.ch i) (rndD i) rs) :
    LvRun I i L s h (dD i) (tbD i) (tSD i) 0 (rndD i) (ncD i) (2 * 2 ^ rndD i) bDep (domE h hh64) rs Q Tc := by
  subst hh
  have htr : semXIR I L.tr s = semXIR I (trIR (ht6 i) 0 (rndD i) (bfD i) (F.ch i) (tbD i) (tSD i)) s1 := by
    rw [htrE, semXIR_seq, hs1e]
  obtain ⟨tr, gs, B, colB, str⟩ := L
  cases hL
  have hw0 : wB6 0 = 134217728 := rfl
  have hreg : regs = 256 := rfl
  have hb18 : bDep = 5600000000 := rfl
  have e32 : (2 : ℕ) ^ 36 = 68719476736 := by norm_num
  have e64 : (2 : ℕ) ^ 64 = 18446744073709551616 := by norm_num
  obtain ⟨n2, n3, -, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17⟩ := num h1 h3
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, -, -, -⟩ := layoutD h3
  have hs1 : s1.M.size = s.M.size := by
    have := congrArg (fun t : St ↦ t.M.size) htr
    simp only [size_sem] at this
    exact this.symm
  have hcF : ∀ k < rndD i, regs ≤ F.ch i k ∧ F.ch i k + 4 ≤ wB6 0 := fun k hk ↦ hF.1 i h3 k hk
  have hW1 : HoldsW s1.M (bfD i 0) (ht6 i) (0 + rndD i) Q := by
    rw [n14]
    exact hW.of_frame fun x hx1 hx2 ↦ hG4 x (by omega) (Or.inl (by omega))
  have hch1 : ∀ k < rndD i, rdE2 s1.M (F.ch i k) = ((rs.map fun r ↦ (r.α, r.β)).getD k (0, 0)).1 ∧
      rdE2 s1.M (F.ch i k + 2) = ((rs.map fun r ↦ (r.α, r.β)).getD k (0, 0)).2 := fun k hk ↦ by
    obtain ⟨c1, c2⟩ := hcF k hk
    rw [rdE2_of_frame (hG4 _ c1 (Or.inl (by omega))) (hG4 _ (by omega) (Or.inl (by omega))),
      rdE2_of_frame (hG4 _ (by omega) (Or.inl (by omega))) (hG4 _ (by omega) (Or.inl (by omega)))]
    exact hch k hk
  obtain ⟨t1, t2, t3, t4, -, t6⟩ := trIR_sem I hh64 (m := 0) (j := rndD i) (bf := bfD i) (ch := F.ch i)
    (tb := tbD i) (tS := tSD i) (rs.map fun r ↦ (r.α, r.β)) Q s1 hG1 (by omega)
    (fun k hk ↦ ⟨(n5 k hk).1, by have := (n5 k hk).2.1; omega, by have := (n5 k hk).2.1; omega⟩)
    (fun k hk ↦ ⟨(hcF k hk).1, by have := (hcF k hk).2; omega⟩) n6
    (fun k hk k' hk1 hk2 ↦ Or.inl (le_trans (hcF k hk).2 (n5 k' hk2).2.2)) l8 l9 (Or.inl n10) (by omega)
    (by omega) (by omega) (by omega) n8 hW1 hch1
  rw [← htr] at t1 t2 t3 t4 t6
  have hM0 : 2 ^ 36 ≤ (semXIR I tr s).M.size := by rw [size_sem]; exact hsz
  refine lvRun_post I i ⟨tr, gsD i, BD i, colBD i, strD i⟩ s s1 rfl hh64
    (fun x ↦ (∀ k, 1 ≤ k → k ≤ rndD i → x < bfD i k ∨ bfD i k + bsz (ht6 i) 0 (rndD i) k ≤ x) ∧
      (x < tbD i ∨ tbD i + 2 * rndD i ≤ x) ∧ (x < tSD i ∨ tSD i + 2 * rndD i ≤ x))
    hG2 hG3 (fun x hx hlx ↦ hG4 x hx (Or.inl (by have := n9; omega))) t1 t2 t3 t4
    (fun x hx ho ↦ t6 x hx ho.1 ho.2.1 ho.2.2)
    (fun x (hx1 : colBD i ≤ x) _ ↦ ⟨fun k k1 k2 ↦ Or.inr (by have := (n7 k k2 k1).2; omega), Or.inr (by omega),
      Or.inr (by omega)⟩) (show regs ≤ colBD i by omega)
    (fun x hx ↦ ⟨fun k k1 k2 ↦ Or.inl (by have := (n7 k k2 k1).1; omega), Or.inl (by omega), Or.inl (by omega)⟩)
    (fun k hk ↦ by have := (n5 k hk).2.1; omega) n17 l1 l4 l2 l3 l5 l6 l7 l8 l9 n12
    (fun hL' ↦ grpsOK h1 h3 _ hM0 t2 hL') n2 n3

/-- **The glue at level `i < 2`**: from level `i + 1`'s first `2 * 2^(rndD (i+1))` columns representing `Tc'` and the high part at
`F.hi i`, the start columns hold `candC (kapD i) Tc' hv`; the heap outside them is kept. -/
theorem glueD (I : Array Word) (F : FrontA) (hF : CellsOK F) {i : ℕ} (hi : i < 2) (s : St) (hM : Inv s.M)
    (hsz : 2 ^ 36 ≤ s.M.size) {Tc' : CT E2 (rndD (i + 1))} {hv : List E2}
    (hsrc : ColsRepN (2 ^ kapD (i + 1) - 1 + rndD (i + 1)) (2 * 2 ^ rndD (i + 1))
      (fun q x ↦ rdK s.M (colBD (i + 1) + strD (i + 1) * q + x)) Tc')
    (hhi : SclOK s.M (F.hi i) (rndD i) hv) :
    ColsRep (dD i) (fun q x ↦ rdK (semXIR I (glueIR (kapD (i + 1)) (rndD (i + 1)) (rndD i) (colBD (i + 1)) (strD (i + 1))
        (F.hi i) (colBD i) (strD i)) s).M (colBD i + strD i * q + x)) (candC (kapD i) Tc' hv) ∧
      (∀ x, regs ≤ x → (x < colBD i ∨ colBD i + 2 * strD i ≤ x) →
        rd (semXIR I (glueIR (kapD (i + 1)) (rndD (i + 1)) (rndD i) (colBD (i + 1)) (strD (i + 1)) (F.hi i) (colBD i)
          (strD i)) s).M x = rd s.M x) ∧
      Inv (semXIR I (glueIR (kapD (i + 1)) (rndD (i + 1)) (rndD i) (colBD (i + 1)) (strD (i + 1)) (F.hi i) (colBD i)
        (strD i)) s).M ∧
      (semXIR I (glueIR (kapD (i + 1)) (rndD (i + 1)) (rndD i) (colBD (i + 1)) (strD (i + 1)) (F.hi i) (colBD i)
        (strD i)) s).o = s.o := by
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8⟩ := glueLay hi
  have hw0 : wB6 0 = 134217728 := rfl
  have e32 : (2 : ℕ) ^ 36 = 68719476736 := by norm_num
  have e64 : (2 : ℕ) ^ 64 = 18446744073709551616 := by norm_num
  have hcw : wB6 0 ≤ colBD i := by interval_cases i <;> decide +kernel
  obtain ⟨hA1, hA2⟩ := hF.2.1 i hi
  obtain ⟨a1, a2, a3, a4⟩ := glueIR_cols I s hM (κ' := kapD (i + 1)) (ℓ' := rndD (i + 1)) (ℓ := rndD i)
    (colB' := colBD (i + 1)) (str' := strD (i + 1)) (hA := F.hi i) (colB := colBD i) (str := strD i)
    g1 g2 hA1 g3 g4 g5 g6 (by omega) (by omega) g8 (Or.inr (by omega)) (Tc := Tc') (hi := hv)
    (fun u i' y hy ↦ hsrc u i' (by have := bitsToNat_lt u; have := i'.isLt; omega) y
      (by have := Nat.one_le_two_pow (n := kapD (i + 1)); omega)) hhi
  refine ⟨fun u i' x hx ↦ ?_, a2, a3, a4⟩
  have hx' : x < 2 ^ (rndD (i + 1) + kapD (i + 1)) + rndD i := by
    have := Nat.one_le_two_pow (n := kapD i)
    simp only [dD] at hx; rw [g0] at hx this; omega
  rw [g0]
  exact a1 u i' x hx'

theorem lvRun_size (I : Array Word) (Lv : ℕ → LevelX) (s₀ : St) : ∀ j, (lvRun I Lv s₀ j).M.size = s₀.M.size
  | 0 => rfl
  | j + 1 => by simp only [lvRun, size_sem]; exact lvRun_size I Lv s₀ j

/-- **Mid level `i = 1`'s inputs** from the front's facts (below `bDep`) and level 2's 32 columns. -/
theorem glueRun (I : Array Word) (F : FrontA) (hF : CellsOK F) {i : ℕ} (h1 : 1 ≤ i) (hi : i < 2) {h : ℕ}
    (hh : ht6 i = h) (hh64 : h ≤ 64) (s₀ s : St) (hA : Agree s₀ s bDep) (hI : Inv s.M) (hsz : 2 ^ 36 ≤ s.M.size)
    {Tc' : CT E2 (rndD (i + 1))} (hsrc : ColsRepN (2 ^ kapD (i + 1) - 1 + rndD (i + 1)) (2 * 2 ^ rndD (i + 1))
      (fun q x ↦ rdK s.M (colBD (i + 1) + strD (i + 1) * q + x)) Tc')
    {hv : List E2} (hhi : SclOK s₀.M (F.hi i) (rndD i) hv) {rs : List (Rnd E2)} {Q : Wd E2 (2 ^ h) (0 + rndD i)}
    (hW : HoldsW s₀.M (wB6 i) h (0 + rndD i) Q) (hch : ChOK s₀.M (F.ch i) (rndD i) rs)
    (hL : LvD F i = ⟨(LvD F i).tr, gsD i, BD i, colBD i, strD i⟩)
    (htrE : (LvD F i).tr = .seq (glueIR (kapD (i + 1)) (rndD (i + 1)) (rndD i) (colBD (i + 1)) (strD (i + 1)) (F.hi i)
      (colBD i) (strD i)) (trIR (ht6 i) 0 (rndD i) (bfD i) (F.ch i) (tbD i) (tSD i))) :
    LvRun I i (LvD F i) s h (dD i) (tbD i) (tSD i) 0 (rndD i) (ncD i) (2 * 2 ^ rndD i) bDep (domE h hh64) rs Q
      (candC (kapD i) Tc' hv) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, n15, n16, -⟩ := num h1 (by omega)
  have hw0 : wB6 0 = 134217728 := rfl
  have hreg : regs = 256 := rfl
  have hb18 : bDep = 5600000000 := rfl
  have hhi' : SclOK s.M (F.hi i) (rndD i) hv := by
    have := hF.2.1 i hi
    exact hhi.agree hA this.1 (by omega)
  obtain ⟨g1, g2, g3, g4⟩ := glueD I F hF hi s hI hsz hsrc hhi'
  subst hh
  exact lvRunD I F hF h1 (by omega) (LvD F i) hL rfl hh64 s _ hsz _ htrE rfl g3 g4 g1 g2
    (hW.of_frame fun x hx1 hx2 ↦ hA x (by omega) (by omega))
    (hch.agree hA fun k hk ↦ by have := hF.1 i (by omega) k hk; omega)

theorem semXIR_descX6 (I : Array Word) (Lv : ℕ → LevelX) (fin : XIR) (s : St) :
    semXIR I (descX6 Lv fin) s = semXIR I fin (lvRun I Lv s 3) := by
  simp only [descX6, semXIR_seq, lvRun]

end Lvm6.XGB

end ScopeLvm6FXBInd
