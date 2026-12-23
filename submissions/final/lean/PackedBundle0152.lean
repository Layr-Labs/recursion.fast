import PackedBundle0135
import PackedBundle0128
import PackedBundle0105Part1
import PackedBundle0113
import PackedBundle0138Part1

section ScopeLvmQAsmArith2WhirG
-- New for lvm (HAR-WH): Q_arith phases 8–9 (the stacked WHIR openings of `C_rec` and `C_main`): the
-- stream layout of one opening, `F`'s values as pure functions of the stream, and the level gadgets
-- (rounds, glue, row folds with the enforced sum, column weights, constants, the final weight sum),
-- wiring QA2's gadgets (`LvmQWhir*`).





-- ===== merged from `LvmQWhirWeight` (GOLF module merge: `LvmQWhirWeight.lean` is now a stub importing `LvmQAsmArith2WhirG`) =====
section

/-!
# QA2: WHIR column weights (`inducedWeight`) as builder gadgets

`F`'s glued weight of a level (`LvmDecideWhir.inducedWeight`, leanVM `induced_weight`):
`Σ_q w_q · Π_k (1 + p_k (1 + W_k(x_q) · inv_k))` with the subspace-polynomial chain
`W_0 = x_q`, `W_{k+1} = W_k² + R_k W_k` (`R` = `subspaceRoots`, `inv` their inverses).

**The F side** (`inducedWeight_eq`): the outer fold is a sum over the positions of `iwSeq … κ`,
the inner fold after `κ = |point|` coordinates (`iwSeq`, one `iwStep` per coordinate).

**The circuit** (`colWeight`), for `2^a` positions and the coordinates cut into chunks `2^c_i`
(`Σ 2^c_i = κ`):
* constants, per coordinate `k` (`E` cells at `cb + 2k`, `cb + 2k + 1`): `A_k = 1 + p_k`,
  `B_k = p_k · I_k` (`I_k` a `K` cell holding `inv_k`);
* prologue (loop `[a]`): `acc_q = w_q`, `W_q = x_q` (copies, laid out as the main loop's carried rows);
* per chunk a loop of dims `[a, c]` (**position inner, coordinate outer**), four rows:
  `f = B_k · W + A_k` (E·K), `acc' = acc · f` (E·E), `u = W + R_k` (K lin), `W' = W · u` (K muladd); the
  carried `acc`, `W` are read at offset `−2·2^a` (the previous coordinate, or the prologue);
* the sum over positions (loop `[a]`, running `lin`) and one difference row.
Cost per (position, coordinate): 14 + 16 + 6 + 8 = 44 words.

Reuse: leanerVM `Protocol/NovelBasis.lean` (`vanish`: `V_{k+1} = V_k (V_k + root_k)`, `normW`)
states the same chain; restated here on `Lvm.FE` against `F`'s own definitions.
-/

set_option autoImplicit false

namespace Lvm.Loop.Build

open Lvm Lvm.Loop

/-! ## The F side -/

/-- One coordinate of `inducedWeight`'s inner fold (`LvmDecideWhir:54-56`). -/
def iwStep (R I : List FE) (acc : FE × FE) (ck : FE × Nat) : FE × FE :=
  (acc.1 * (1 + ck.1 * (1 + acc.2 * I.getD ck.2 0)), FE.sq acc.2 + R.getD ck.2 0 * acc.2)

/-- The inner fold after `k` coordinates. -/
def iwSeq (R I pt : List FE) (w x : FE) : Nat → FE × FE
  | 0 => (w, x)
  | k + 1 => iwStep R I (iwSeq R I pt w x k) (pt.getD k 0, k)

theorem iwSeq_congr (R I : List FE) (w x : FE) {pt pt' : List FE} :
    ∀ k, (∀ j < k, pt.getD j 0 = pt'.getD j 0) → iwSeq R I pt w x k = iwSeq R I pt' w x k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [iwSeq]
    rw [iwSeq_congr R I w x k (fun j hj => h j (by (clear * - hj; omega))), h k (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - k; omega)))]

theorem foldl_zipIdx_eq (R I : List FE) (w x : FE) : ∀ (pt : List FE),
    pt.zipIdx.foldl (iwStep R I) (w, x) = iwSeq R I pt w x pt.length := by
  intro pt
  induction pt using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    rw [List.zipIdx_append, List.foldl_append, ih]
    simp only [List.zipIdx_cons, List.zipIdx_nil, List.foldl_cons, List.foldl_nil,
      List.length_append, List.length_singleton, iwSeq, Nat.zero_add]
    rw [iwSeq_congr R I w x (pt := l ++ [a]) (pt' := l) l.length
      (fun j hj => by rw [List.getD_append _ _ _ _ hj])]
    simp

theorem foldl_add_map {α : Type} (g : α → FE) : ∀ (l : List α) (a : FE),
    l.foldl (fun acc x => acc + g x) a = a + (l.map g).sum
  | [], a => by simp
  | x :: l, a => by rw [List.foldl_cons, foldl_add_map g l]; simp [add_assoc]

/-- The roots and inverses `inducedWeight` uses. -/
def iwRoots (m : Nat) : List FE := subspaceRoots m

/-- The inverses `inducedWeight` uses. -/
def iwInvs (m : Nat) : List FE := (subspaceRoots m).map fun v => if v == 0 then 0 else v⁻¹

/-- **`inducedWeight` as a sum over the positions** of the inner fold after `|point|`
coordinates (`x_q = eOfNat q`). -/
theorem inducedWeight_eq (m : Nat) (qs : List Nat) (ws pt : List FE) :
    inducedWeight m qs ws pt = ((List.zip ws qs).map fun wq =>
      (iwSeq (iwRoots m) (iwInvs m) pt wq.1 (eOfNat wq.2) pt.length).1).sum := by
  show List.foldl (fun total x => total +
      (List.foldl (iwStep (iwRoots m) (iwInvs m)) (x.1, eOfNat x.2) pt.zipIdx).1) 0 (ws.zip qs) = _
  rw [foldl_add_map (fun x : FE × Nat =>
      (List.foldl (iwStep (iwRoots m) (iwInvs m)) (x.1, eOfNat x.2) pt.zipIdx).1), zero_add]
  congr 1
  apply List.map_congr_left
  intro wq _
  rw [foldl_zipIdx_eq]

/-! ## The circuit -/

/-- Constants of coordinates `[k₀, k₀ + 2^c)`: `A_k = 1 + p_k`, `B_k = p_k · I_k` (`p_k` the `E`
cell `ptb + k`, `I_k` the `K` cell `ib + k`, `z` an `E` zero cell). -/
def cwConsts (c k₀ ptb ib z : Nat) : BM LoopOut :=
  loop [c] [⟨.lin 0 1, .E, [.abs ⟨.E, ptb + k₀, [1]⟩, .abs ⟨.E, ptb + k₀, [1]⟩]⟩,
    ⟨.muladd, .E, [.abs ⟨.E, ptb + k₀, [1]⟩, .abs ⟨.K, ib + k₀, [1]⟩, .abs ⟨.E, z, [0]⟩]⟩]

/-- The prologue: `acc_q = w_q` (`E` cell `wb + q`), `W_q = x_q` (`K` cell `xb + q`), each after a
padding row so that they sit where the main loop's carried rows do. -/
def cwPro (a wb xb : Nat) : BM LoopOut :=
  loop [a] [⟨.lin 0 0, .E, [.abs ⟨.E, wb, [1]⟩, .abs ⟨.E, wb, [1]⟩]⟩,
    ⟨.lin 0 0, .E, [.abs ⟨.E, wb, [1]⟩, .abs ⟨.E, wb, [1]⟩]⟩,
    ⟨.lin 0 0, .K, [.abs ⟨.K, xb, [1]⟩, .abs ⟨.K, xb, [1]⟩]⟩,
    ⟨.lin 0 0, .K, [.abs ⟨.K, xb, [1]⟩, .abs ⟨.K, xb, [1]⟩]⟩]

/-- The template of a chunk at pointer `p`: coordinates `k₀ + k`, constants at `cb + 2k`, roots
`R_k` at the `K` cells `rb + k₀ + k`. -/
def cwTpl (a k₀ cb rb z zk : Nat) (p : Ptr) : List LRow :=
  [⟨.muladd, .E, [.abs ⟨.E, cb + 2 * k₀ + 1, [0, 2]⟩, .abs ⟨.K, p.k + 1 - 2 * 2 ^ a, [2, 2 * 2 ^ a]⟩,
      .abs ⟨.E, cb + 2 * k₀, [0, 2]⟩]⟩,
   ⟨.muladd, .E, [.abs ⟨.E, p.e + 1 - 2 * 2 ^ a, [2, 2 * 2 ^ a]⟩, .cur 0, .abs ⟨.E, z, [0, 0]⟩]⟩,
   ⟨.lin 1 0, .K, [.abs ⟨.K, p.k + 1 - 2 * 2 ^ a, [2, 2 * 2 ^ a]⟩, .abs ⟨.K, rb + k₀, [0, 1]⟩]⟩,
   ⟨.muladd, .K, [.abs ⟨.K, p.k + 1 - 2 * 2 ^ a, [2, 2 * 2 ^ a]⟩, .cur 2, .abs ⟨.K, zk, [0, 0]⟩]⟩]

/-- The chunks: coordinates `[k₀, k₀ + Σ 2^c)`. -/
def cwChunks (a cb rb z zk : Nat) : Nat → List Nat → BM Unit
  | _, [] => pure ()
  | k₀, cc :: cs => fun p =>
    ((), (loop [a, cc] (cwTpl a k₀ cb rb z zk p) p).2 ++
      (cwChunks a cb rb z zk (k₀ + 2 ^ cc) cs (p.adv (loop [a, cc] (cwTpl a k₀ cb rb z zk p) p).2)).2)

/-- The constants of every chunk, contiguous: `A_k`, `B_k` at `p.e + 2k`, `p.e + 2k + 1`. -/
def cwConstsAll (ptb ib z : Nat) : Nat → List Nat → BM Unit
  | _, [] => pure ()
  | k₀, cc :: cs => fun p =>
    ((), (cwConsts cc k₀ ptb ib z p).2 ++
      (cwConstsAll ptb ib z (k₀ + 2 ^ cc) cs (p.adv (cwConsts cc k₀ ptb ib z p).2)).2)

/-- The sum over the positions of the carried `acc` cells at `base + 2q` (running `lin`, then the
difference with the cell before the loop). -/
def cwSum (a n base : Nat) : BM Cell := do
  let p ← getPtr
  let s ← loop [a] [⟨.lin 1 0, .E, [.abs ⟨.E, base, [2]⟩, .prev 0]⟩]
  add (s.cell 0 (n - 1)) (ec (p.e - 1))

/-- **The column weight of one level** over `n ≤ 2^a` positions (the loops run `2^a`, the sum stops
at `n`) (weights `w_q` at `E` cells `wb + q`,
points `x_q` at `K` cells `xb + q`) and the coordinates in chunks `cs` (point coordinates at the
`E` cells `ptb + k`, roots and inverses at the `K` cells `rb + k`, `ib + k`; `z`, `zk` zero cells). -/
def colWeight (a n : Nat) (cs : List Nat) (ptb ib rb wb xb z zk : Nat) : BM Cell := do
  let p ← getPtr
  cwConstsAll ptb ib z 0 cs
  let _ ← cwPro a wb xb
  cwChunks a p.e rb z zk 0 cs
  let p' ← getPtr
  cwSum a n (p'.e + 1 - 2 * 2 ^ a)

variable {c : Ctx} {M : Mem}

theorem unflat_qk {a c q k : Nat} (hq : q < 2 ^ a) (hk : k < 2 ^ c) :
    unflat [a, c] (q + 2 ^ a * k) = [q, k] := unflat_two hq hk

/-- The four row equations of a chunk at position `q`, coordinate `k`. -/
theorem cwChunk_rows {p : Ptr} {a cc k₀ cb rb z zk : Nat}
    (h : SegsHold c M p (loop [a, cc] (cwTpl a k₀ cb rb z zk p) p).2) {q k : Nat} (hq : q < 2 ^ a)
    (hk : k < 2 ^ cc) :
    M.e (p.e + 2 * (q + 2 ^ a * k)) = M.e (cb + 2 * k₀ + 1 + 2 * k) *
        FE.ofK (M.k (p.k + 1 - 2 * 2 ^ a + (2 * q + 2 * 2 ^ a * k))) + M.e (cb + 2 * k₀ + 2 * k) ∧
    M.e (p.e + 1 + 2 * (q + 2 ^ a * k)) =
      M.e (p.e + 1 - 2 * 2 ^ a + (2 * q + 2 * 2 ^ a * k)) * M.e (p.e + 2 * (q + 2 ^ a * k)) + M.e z ∧
    FE.ofK (M.k (p.k + 2 * (q + 2 ^ a * k))) =
      FE.ofK (M.k (p.k + 1 - 2 * 2 ^ a + (2 * q + 2 * 2 ^ a * k))) + FE.ofK (M.k (rb + k₀ + k)) ∧
    FE.ofK (M.k (p.k + 1 + 2 * (q + 2 ^ a * k))) =
      FE.ofK (M.k (p.k + 1 - 2 * 2 ^ a + (2 * q + 2 * 2 ^ a * k))) *
        FE.ofK (M.k (p.k + 2 * (q + 2 ^ a * k))) + FE.ofK (M.k zk) := by
  have hjf : q + 2 ^ a * k < 2 ^ [a, cc].sum := by
    have := lt_size_la hq hk; simpa using this
  have hu := unflat_qk hq hk
  have r0 := loop_rel h (jf := q + 2 ^ a * k) (t := 0) hjf (by simp [cwTpl])
  have r1 := loop_rel h (jf := q + 2 ^ a * k) (t := 1) hjf (by simp [cwTpl])
  have r2 := loop_rel h (jf := q + 2 ^ a * k) (t := 2) hjf (by simp [cwTpl])
  have r3 := loop_rel h (jf := q + 2 ^ a * k) (t := 3) hjf (by simp [cwTpl])
  simp only [LRel, cwTpl, List.getD_cons_zero, List.getD_cons_succ, LoopOut.arg, loop_apply,
    LoopOut.cell_val, Opd.val_abs] at r0 r1 r2 r3
  rw [Opd.val_cur M _ hjf] at r1 r3
  simp [lrank, ltw, LRow.w, Row.w, Row.writes, Ptr.at, Addr.at, dot, hu, LoopOut.cell_val,
    Mem.rd_E, Mem.rd_K] at r0 r1 r2 r3
  rw [ofK_one, ofK_zero, one_mul, add_zero] at r2
  exact ⟨r0, r1, r2, r3⟩

/-- The values a chunk carries: `acc` and `W` of position `q` after `k` coordinates, at the cells
`base + 2q + 2·2^a·k` (`base` = the carried rows' first cells, one coordinate before the chunk). -/
def CwAt (M : Mem) (R I pt : List FE) (w x : Nat → FE) (a be bk k₀ k : Nat) : Prop :=
  ∀ q < 2 ^ a, M.e (be + (2 * q + 2 * 2 ^ a * k)) = (iwSeq R I pt (w q) (x q) (k₀ + k)).1 ∧
    FE.ofK (M.k (bk + (2 * q + 2 * 2 ^ a * k))) = (iwSeq R I pt (w q) (x q) (k₀ + k)).2

/-- **A chunk advances the carried values** by its `2^cc` coordinates. -/
theorem cwChunk_spec {p : Ptr} {a cc k₀ cb rb z zk : Nat} {R I pt : List FE} {w x : Nat → FE}
    (h : SegsHold c M p (loop [a, cc] (cwTpl a k₀ cb rb z zk p) p).2)
    (hpe : 2 * 2 ^ a ≤ p.e) (hpk : 2 * 2 ^ a ≤ p.k) (hz : M.e z = 0) (hzk : M.k zk = 0)
    (hA : ∀ k < 2 ^ cc, M.e (cb + 2 * k₀ + 2 * k) = 1 + pt.getD (k₀ + k) 0)
    (hB : ∀ k < 2 ^ cc, M.e (cb + 2 * k₀ + 1 + 2 * k) = pt.getD (k₀ + k) 0 * I.getD (k₀ + k) 0)
    (hR : ∀ k < 2 ^ cc, FE.ofK (M.k (rb + k₀ + k)) = R.getD (k₀ + k) 0)
    (hin : CwAt M R I pt w x a (p.e + 1 - 2 * 2 ^ a) (p.k + 1 - 2 * 2 ^ a) k₀ 0) :
    ∀ k ≤ 2 ^ cc, CwAt M R I pt w x a (p.e + 1 - 2 * 2 ^ a) (p.k + 1 - 2 * 2 ^ a) k₀ k := by
  intro k hk
  induction k with
  | zero => exact hin
  | succ k ih =>
    intro q hq
    obtain ⟨r0, r1, r2, r3⟩ := cwChunk_rows h hq (k := k) (by (clear * - k cc p a hk q; omega))
    obtain ⟨ha, hw⟩ := ih (by (clear * - k cc p a hk q; omega)) q hq
    have m : 2 * 2 ^ a * (k + 1) = 2 * (2 ^ a * k) + 2 * 2 ^ a := by ring
    have m' : 2 * 2 ^ a * k = 2 * (2 ^ a * k) := by ring
    have e1 : p.e + 1 - 2 * 2 ^ a + (2 * q + 2 * 2 ^ a * (k + 1)) = p.e + 1 + 2 * (q + 2 ^ a * k) := by
      rw [m]; (clear * - p a q k cc hpe; omega)
    have e2 : p.k + 1 - 2 * 2 ^ a + (2 * q + 2 * 2 ^ a * (k + 1)) = p.k + 1 + 2 * (q + 2 ^ a * k) := by
      rw [m]; (clear * - p a q k cc hpk; omega)
    rw [e1, e2, r1, r3, r2, r0, ha, hw, hz, hzk, ofK_zero, hA k (by (clear * - k cc p a hk q; omega)), hB k (by (clear * - k cc p a hk q; omega)),
      hR k (by (clear * - k cc p a hk q; omega)), show k₀ + (k + 1) = (k₀ + k) + 1 by ring]
    simp only [iwSeq, iwStep, FE.sq_eq_mul]
    constructor <;> ring

/-! ### Pointer advances -/

/-- The total number of coordinates of a chunk list. -/
def csum (cs : List Nat) : Nat := (cs.map (2 ^ ·)).sum

theorem csum_cons (cc : Nat) (cs : List Nat) : csum (cc :: cs) = 2 ^ cc + csum cs := by
  simp [csum]

/-! ### Constants -/

theorem cwConsts_spec {p : Ptr} {cc k₀ ptb ib z : Nat} (h : SegsHold c M p (cwConsts cc k₀ ptb ib z p).2)
    {k : Nat} (hk : k < 2 ^ cc) :
    M.e (p.e + 2 * k) = 1 + M.e (ptb + k₀ + k) ∧
      M.e (p.e + 2 * k + 1) = M.e (ptb + k₀ + k) * FE.ofK (M.k (ib + k₀ + k)) + M.e z := by
  have hjf : k < 2 ^ [cc].sum := by simpa using hk
  have hu : unflat [cc] k = [k] := by simp [unflat, Nat.mod_eq_of_lt hk]
  have r0 := loop_rel h (jf := k) (t := 0) hjf (by simp)
  have r1 := loop_rel h (jf := k) (t := 1) hjf (by simp)
  simp only [LRel, List.getD_cons_zero, List.getD_cons_succ, LoopOut.arg, loop_apply,
    LoopOut.cell_val, Opd.val_abs] at r0 r1
  simp [lrank, ltw, LRow.w, Row.w, Row.writes, Ptr.at, Addr.at, dot, hu, Mem.rd_E, Mem.rd_K] at r0 r1
  rw [ofK_zero, ofK_one, zero_mul, add_zero] at r0
  refine ⟨by rw [r0]; ring_nf, by rw [show p.e + 2 * k + 1 = p.e + 1 + 2 * k by ring, r1]⟩

theorem cwConstsAll_adv (ptb ib z : Nat) : ∀ (cs : List Nat) (k₀ : Nat) (p : Ptr),
    p.adv (cwConstsAll ptb ib z k₀ cs p).2 = ⟨p.k, p.e + 2 * csum cs⟩
  | [], _, p => by simp [cwConstsAll, pure_apply, csum]
  | cc :: cs, k₀, p => by
    simp only [cwConstsAll, Ptr.adv_append, cwConstsAll_adv ptb ib z cs, cwConsts, loop_adv, csum_cons]
    simp [ltw, LRow.w, Row.w, Row.writes]; ring

theorem cwConstsAll_spec (ptb ib z : Nat) : ∀ (cs : List Nat) (k₀ : Nat) (p : Ptr),
    SegsHold c M p (cwConstsAll ptb ib z k₀ cs p).2 → ∀ k < csum cs,
      M.e (p.e + 2 * k) = 1 + M.e (ptb + k₀ + k) ∧
        M.e (p.e + 2 * k + 1) = M.e (ptb + k₀ + k) * FE.ofK (M.k (ib + k₀ + k)) + M.e z
  | [], _, _, _, k, hk => by simp [csum] at hk
  | cc :: cs, k₀, p, h, k, hk => by
    simp only [cwConstsAll] at h
    rw [segsHold_append] at h
    rw [csum_cons] at hk
    by_cases hlt : k < 2 ^ cc
    · exact cwConsts_spec h.1 hlt
    · have ih := cwConstsAll_spec ptb ib z cs (k₀ + 2 ^ cc) _ h.2 (k - 2 ^ cc) (by (clear * - hk hlt; omega))
      have ha : (p.adv (cwConsts cc k₀ ptb ib z p).2).e = p.e + 2 * 2 ^ cc := by
        simp [cwConsts, loop_adv, ltw, LRow.w, Row.w, Row.writes]
      rw [ha] at ih
      have e1 : p.e + 2 * 2 ^ cc + 2 * (k - 2 ^ cc) = p.e + 2 * k := by (clear * - hlt; omega)
      have e2 : ptb + (k₀ + 2 ^ cc) + (k - 2 ^ cc) = ptb + k₀ + k := by (clear * - e1; omega)
      have e3 : ib + (k₀ + 2 ^ cc) + (k - 2 ^ cc) = ib + k₀ + k := by (clear * - e1; omega)
      rw [e1, e2, e3] at ih
      exact ih

/-! ### Prologue, chunks, sum -/

theorem cwPro_adv (a wb xb : Nat) (p : Ptr) :
    p.adv (cwPro a wb xb p).2 = ⟨p.k + 2 * 2 ^ a, p.e + 2 * 2 ^ a⟩ := by
  simp [cwPro, loop_adv, ltw, LRow.w, Row.w, Row.writes]

theorem cwPro_spec {p : Ptr} {a wb xb : Nat} (h : SegsHold c M p (cwPro a wb xb p).2) {q : Nat}
    (hq : q < 2 ^ a) :
    M.e (p.e + 1 + 2 * q) = M.e (wb + q) ∧ M.k (p.k + 1 + 2 * q) = M.k (xb + q) := by
  have hjf : q < 2 ^ [a].sum := by simpa using hq
  have hu : unflat [a] q = [q] := by simp [unflat, Nat.mod_eq_of_lt hq]
  have r1 := loop_rel h (jf := q) (t := 1) hjf (by simp [cwPro])
  have r3 := loop_rel h (jf := q) (t := 3) hjf (by simp [cwPro])
  simp only [cwPro, LRel, List.getD_cons_zero, List.getD_cons_succ, LoopOut.arg, loop_apply,
    LoopOut.cell_val, Opd.val_abs] at r1 r3
  simp [lrank, ltw, LRow.w, Row.w, Row.writes, Ptr.at, Addr.at, dot, hu, Mem.rd_E, Mem.rd_K,
    ofK_zero] at r1 r3
  exact ⟨by rw [← r1], ofK_inj (by rw [← r3])⟩

theorem cwChunks_adv (a cb rb z zk : Nat) : ∀ (cs : List Nat) (k₀ : Nat) (p : Ptr),
    p.adv (cwChunks a cb rb z zk k₀ cs p).2 =
      ⟨p.k + 2 * 2 ^ a * csum cs, p.e + 2 * 2 ^ a * csum cs⟩
  | [], _, p => by simp [cwChunks, pure_apply, csum]
  | cc :: cs, k₀, p => by
    simp only [cwChunks, Ptr.adv_append, cwChunks_adv a cb rb z zk cs, loop_adv, csum_cons]
    simp [cwTpl, ltw, LRow.w, Row.w, Row.writes, pow_add]; constructor <;> ring

theorem CwAt.shift {R I pt : List FE} {w x : Nat → FE} {a be bk k₀ n : Nat}
    (h : CwAt M R I pt w x a be bk k₀ n) :
    CwAt M R I pt w x a (be + 2 * 2 ^ a * n) (bk + 2 * 2 ^ a * n) (k₀ + n) 0 := by
  intro q hq
  have := h q hq
  simp only [Nat.mul_zero, Nat.add_zero] at this ⊢
  rw [show be + 2 * 2 ^ a * n + 2 * q = be + (2 * q + 2 * 2 ^ a * n) by ring,
    show bk + 2 * 2 ^ a * n + 2 * q = bk + (2 * q + 2 * 2 ^ a * n) by ring]
  exact this

/-- **The chunks carry the values through every coordinate.** -/
theorem cwChunks_spec {a cb rb z zk K : Nat} {R I pt : List FE} {w x : Nat → FE}
    (hz : M.e z = 0) (hzk : M.k zk = 0)
    (hA : ∀ k < K, M.e (cb + 2 * k) = 1 + pt.getD k 0)
    (hB : ∀ k < K, M.e (cb + 2 * k + 1) = pt.getD k 0 * I.getD k 0)
    (hR : ∀ k < K, FE.ofK (M.k (rb + k)) = R.getD k 0) :
    ∀ (cs : List Nat) (k₀ : Nat) (p : Ptr), SegsHold c M p (cwChunks a cb rb z zk k₀ cs p).2 →
      k₀ + csum cs ≤ K → 2 * 2 ^ a ≤ p.e → 2 * 2 ^ a ≤ p.k →
      CwAt M R I pt w x a (p.e + 1 - 2 * 2 ^ a) (p.k + 1 - 2 * 2 ^ a) k₀ 0 →
      CwAt M R I pt w x a (p.e + 2 * 2 ^ a * csum cs + 1 - 2 * 2 ^ a)
        (p.k + 2 * 2 ^ a * csum cs + 1 - 2 * 2 ^ a) (k₀ + csum cs) 0
  | [], k₀, p, _, _, _, _, hin => by simpa [csum] using hin
  | cc :: cs, k₀, p, h, hK, hpe, hpk, hin => by
    simp only [cwChunks] at h
    rw [segsHold_append] at h
    rw [csum_cons] at hK ⊢
    have hc := cwChunk_spec (R := R) (I := I) (pt := pt) (w := w) (x := x) h.1 hpe hpk hz hzk
      (fun k hk => by rw [show cb + 2 * k₀ + 2 * k = cb + 2 * (k₀ + k) by ring]; exact hA _ (by (clear * - hK hk; omega)))
      (fun k hk => by
        rw [show cb + 2 * k₀ + 1 + 2 * k = cb + 2 * (k₀ + k) + 1 by ring]; exact hB _ (by (clear * - hK hk; omega)))
      (fun k hk => by rw [show rb + k₀ + k = rb + (k₀ + k) by ring]; exact hR _ (by (clear * - hK hk; omega)))
      hin (2 ^ cc) le_rfl
    have hs := hc.shift
    have hp' : p.adv (loop [a, cc] (cwTpl a k₀ cb rb z zk p) p).2 =
        ⟨p.k + 2 * 2 ^ a * 2 ^ cc, p.e + 2 * 2 ^ a * 2 ^ cc⟩ := by
      rw [loop_adv]; congr 1 <;> simp [cwTpl, ltw, LRow.w, Row.w, Row.writes, pow_add] <;> ring
    have ih := cwChunks_spec hz hzk hA hB hR cs (k₀ + 2 ^ cc) _ h.2 (by (clear * - hK; omega))
      (by rw [hp']; exact le_trans hpe (Nat.le_add_right _ _))
      (by rw [hp']; exact le_trans hpk (Nat.le_add_right _ _))
      (by
        rw [hp']; dsimp only
        have e1 : p.e + 2 * 2 ^ a * 2 ^ cc + 1 - 2 * 2 ^ a = p.e + 1 - 2 * 2 ^ a + 2 * 2 ^ a * 2 ^ cc := by
          (clear * - hpe; omega)
        have e2 : p.k + 2 * 2 ^ a * 2 ^ cc + 1 - 2 * 2 ^ a = p.k + 1 - 2 * 2 ^ a + 2 * 2 ^ a * 2 ^ cc := by
          (clear * - hpk; omega)
        rw [e1, e2]; exact hs)
    rw [hp'] at ih
    dsimp only at ih
    rw [show k₀ + (2 ^ cc + csum cs) = k₀ + 2 ^ cc + csum cs by ring,
      show p.e + 2 * 2 ^ a * (2 ^ cc + csum cs) = p.e + 2 * 2 ^ a * 2 ^ cc + 2 * 2 ^ a * csum cs by ring,
      show p.k + 2 * 2 ^ a * (2 ^ cc + csum cs) = p.k + 2 * 2 ^ a * 2 ^ cc + 2 * 2 ^ a * csum cs by ring]
    exact ih

/-- **The sum over the positions**: `Σ_q acc_q`, `acc_q` the `E` cell `base + 2q`. -/
theorem cwSum_spec {p : Ptr} {a n base : Nat} (h : SegsHold c M p (cwSum a n base p).2) (hp : 1 ≤ p.e)
    (hn : 1 ≤ n) (hna : n ≤ 2 ^ a) :
    (cwSum a n base p).1.val M = ∑ q ∈ Finset.range n, M.e (base + 2 * q) := by
  simp only [cwSum, bind_apply, getPtr, pure_apply, List.nil_append, Ptr.adv_nil] at h ⊢
  rw [segsHold_append] at h
  have hs := lin_spec h.2
  simp only [add] at hs ⊢
  rw [hs]
  have hstep : ∀ x < 2 ^ a, M.e (p.e + 1 * x) = M.e (base + 2 * x) + M.e (p.e - 1 + 1 * x) := by
    intro x hx
    have hjf : x < 2 ^ [a].sum := by simpa using hx
    have hu : unflat [a] x = [x] := by simp [unflat, Nat.mod_eq_of_lt hx]
    have r := loop_rel h.1 (jf := x) (t := 0) hjf (by simp)
    simp only [LRel, List.getD_cons_zero, List.getD_cons_succ, LoopOut.arg, loop_apply,
      LoopOut.cell_val, Opd.val_abs] at r
    rw [Opd.val_prev M _ hjf] at r
    simp [lrank, ltw, LRow.w, Row.w, Row.writes, Ptr.at, Addr.at, dot, hu, Mem.rd_E, ofK_one,
      ofK_zero] at r
    simp only [Nat.one_mul]
    rw [r]
  have hpre := prefix_cells M.e p.e 1 (2 ^ a) hp (fun q => M.e (base + 2 * q)) hstep
  have hl := hpre n hna
  simp only [Nat.one_mul] at hl
  have hc : (LoopOut.cell ⟨p, [a], [⟨.lin 1 0, .E, [.abs ⟨.E, base, [2]⟩, .prev 0]⟩]⟩ 0 (n - 1)).val M
      = M.e (p.e - 1 + n) := by
    simp [LoopOut.cell_val, lrank, ltw, LRow.w, Row.w, Row.writes, Ptr.at, Mem.rd_E]
    congr 1; (clear * - p n a hp hn; omega)
  simp only [loop_apply] at hc ⊢
  rw [hc, hl, ofK_one, ofK_zero, one_mul, add_zero, Cell.val_E, add_right_comm,
    CharTwo.add_self_eq_zero, zero_add]

/-- **The column weight gadget**: its cell is `Σ_q (iwSeq R I pt w_q x_q κ).1`, `κ = csum cs`. -/
theorem colWeight_spec {p : Ptr} {a n : Nat} {cs : List Nat} {ptb ib rb wb xb z zk : Nat}
    (h : SegsHold c M p (colWeight a n cs ptb ib rb wb xb z zk p).2) (hz : M.e z = 0) (hzk : M.k zk = 0)
    (hn : 1 ≤ n) (hna : n ≤ 2 ^ a)
    (R I pt : List FE)
    (hpt : ∀ k < csum cs, M.e (ptb + k) = pt.getD k 0)
    (hI : ∀ k < csum cs, FE.ofK (M.k (ib + k)) = I.getD k 0)
    (hR : ∀ k < csum cs, FE.ofK (M.k (rb + k)) = R.getD k 0) :
    (colWeight a n cs ptb ib rb wb xb z zk p).1.val M = ∑ q ∈ Finset.range n,
      (iwSeq R I pt (M.e (wb + q)) (FE.ofK (M.k (xb + q))) (csum cs)).1 := by
  simp only [colWeight, bind_apply, getPtr, pure_apply, List.nil_append, List.append_nil,
    Ptr.adv_nil] at h ⊢
  rw [segsHold_append, segsHold_append, segsHold_append] at h
  obtain ⟨hc, hpr, hch, hs⟩ := h
  rw [cwConstsAll_adv] at hpr hch hs ⊢
  rw [cwPro_adv] at hch hs ⊢
  rw [cwChunks_adv] at hs ⊢
  dsimp only at hch hs ⊢
  have hcon := cwConstsAll_spec ptb ib z cs 0 p hc
  have hA : ∀ k < csum cs, M.e (p.e + 2 * k) = 1 + pt.getD k 0 := fun k hk => by
    rw [(hcon k hk).1, Nat.add_zero, hpt k hk]
  have hB : ∀ k < csum cs, M.e (p.e + 2 * k + 1) = pt.getD k 0 * I.getD k 0 := fun k hk => by
    rw [(hcon k hk).2, Nat.add_zero, Nat.add_zero, hpt k hk, hI k hk, hz, add_zero]
  have hin : CwAt M R I pt (fun q => M.e (wb + q)) (fun q => FE.ofK (M.k (xb + q))) a
      (p.e + 2 * csum cs + 2 * 2 ^ a + 1 - 2 * 2 ^ a) (p.k + 2 * 2 ^ a + 1 - 2 * 2 ^ a) 0 0 := by
    intro q hq
    obtain ⟨h1, h2⟩ := cwPro_spec hpr hq
    simp only [Nat.mul_zero, Nat.add_zero, iwSeq]
    rw [show p.e + 2 * csum cs + 2 * 2 ^ a + 1 - 2 * 2 ^ a + 2 * q = p.e + 2 * csum cs + 1 + 2 * q by
      (clear * - p cs a q n; omega), show p.k + 2 * 2 ^ a + 1 - 2 * 2 ^ a + 2 * q = p.k + 1 + 2 * q by (clear * - p a q n; omega)]
    exact ⟨h1, by rw [h2]⟩
  have hout := cwChunks_spec (c := c) (M := M) (K := csum cs) hz hzk hA hB
    (fun k hk => hR k hk) cs 0 _ hch (by simp) (by dsimp only; (clear * - a p cs n; omega)) (by dsimp only; (clear * - a p n; omega)) hin
  rw [cwSum_spec hs (by have := Nat.one_le_two_pow (n := a); dsimp only; (clear * - p cs a n this; omega)) hn hna]
  refine Finset.sum_congr rfl fun q hq => ?_
  have := (hout q (lt_of_lt_of_le (Finset.mem_range.mp hq) hna)).1
  simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add] at this
  exact this

/-! ## Equivalence with `F` -/

theorem sum_zip_map (g : FE × Nat → FE) : ∀ (ws : List FE) (qs : List Nat), ws.length = qs.length →
    ((ws.zip qs).map g).sum = ∑ i ∈ Finset.range qs.length, g (ws.getD i 0, qs.getD i 0)
  | [], [], _ => by simp
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | w :: ws, q :: qs, h => by
    simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, List.length_cons,
      Finset.sum_range_succ', List.getD_cons_succ, List.getD_cons_zero]
    rw [sum_zip_map g ws qs (by simpa using h), add_comm]

/-- **`inducedWeight` as a sum over the positions** (`Finset` form). -/
theorem inducedWeight_sum (m : Nat) (qs : List Nat) (ws pt : List FE) (h : ws.length = qs.length) :
    inducedWeight m qs ws pt = ∑ i ∈ Finset.range qs.length,
      (iwSeq (iwRoots m) (iwInvs m) pt (ws.getD i 0) (eOfNat (qs.getD i 0)) pt.length).1 := by
  rw [inducedWeight_eq, sum_zip_map _ ws qs h]

/-- **Q_arith_eq, column weights**: the gadget over the positions `[q₀, q₀ + 2^a)` of a level is
their part of `F`'s `inducedWeight m qs ws pt` (`inducedWeight_sum`), when the weight cells hold
`ws`, the position cells hold `x_q = eOfNat q` (`K`), the point cells `pt`, and the constant cells
the roots and inverses of `subspaceRoots m` (`K`-valued: `iwRoots_isK`, `iwInvs_isK`). -/
theorem colWeight_eq {p : Ptr} {a n : Nat} {cs : List Nat} {ptb ib rb wb xb z zk : Nat}
    (h : SegsHold c M p (colWeight a n cs ptb ib rb wb xb z zk p).2) (hz : M.e z = 0) (hzk : M.k zk = 0)
    (hn : 1 ≤ n) (hna : n ≤ 2 ^ a)
    (m q₀ : Nat) (qs : List Nat) (ws pt : List FE) (hκ : csum cs = pt.length)
    (hpt : ∀ k < pt.length, M.e (ptb + k) = pt.getD k 0)
    (hI : ∀ k < pt.length, FE.ofK (M.k (ib + k)) = (iwInvs m).getD k 0)
    (hR : ∀ k < pt.length, FE.ofK (M.k (rb + k)) = (iwRoots m).getD k 0)
    (hw : ∀ q < n, M.e (wb + q) = ws.getD (q₀ + q) 0)
    (hx : ∀ q < n, FE.ofK (M.k (xb + q)) = eOfNat (qs.getD (q₀ + q) 0)) :
    (colWeight a n cs ptb ib rb wb xb z zk p).1.val M = ∑ q ∈ Finset.range n,
      (iwSeq (iwRoots m) (iwInvs m) pt (ws.getD (q₀ + q) 0) (eOfNat (qs.getD (q₀ + q) 0))
        pt.length).1 := by
  rw [colWeight_spec h hz hzk hn hna (iwRoots m) (iwInvs m) pt (hκ ▸ hpt) (hκ ▸ hI) (hκ ▸ hR), hκ]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [hw q (Finset.mem_range.mp hq), hx q (Finset.mem_range.mp hq)]

/-! ## The roots and inverses are `K` values (the constant cells exist) -/

theorem subspaceRootsAux_isK : ∀ (n : Nat) (last : FE) (layer : List FE), Program.IsK last →
    (∀ v ∈ layer, Program.IsK v) → ∀ r ∈ subspaceRootsAux n last layer, Program.IsK r
  | 0, _, _, _, _ => by simp [subspaceRootsAux]
  | n + 1, last, layer, hl, hv => by
    intro r hr
    have hmap : ∀ v ∈ layer.map (fun value => FE.sq value + last * value), Program.IsK v := by
      intro v hv'
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv'
      rw [FE.sq_eq_mul]
      exact Program.isK_add (Program.isK_mul (hv u hu) (hv u hu)) (Program.isK_mul hl (hv u hu))
    simp only [subspaceRootsAux] at hr
    split at hr
    · simp at hr
    · next root rest heq =>
      rw [heq] at hmap
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hmap _ (by simp)
      · exact subspaceRootsAux_isK n root rest (hmap _ (by simp))
          (fun v hv => hmap v (by simp [hv])) r hr

theorem isK_zero : Program.IsK 0 := rfl

theorem iwRoots_isK (m k : Nat) : Program.IsK ((iwRoots m).getD k 0) := by
  have hall : ∀ r ∈ iwRoots m, Program.IsK r := by
    intro r hr
    simp only [iwRoots, subspaceRoots] at hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact Program.isK_ofK 1
    · refine subspaceRootsAux_isK m 1 _ (Program.isK_ofK 1) (fun v hv => ?_) r hr
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hv
      exact Program.isK_ofK _
  rw [List.getD_eq_getElem?_getD]
  cases h : (iwRoots m)[k]? with
  | none => exact isK_zero
  | some r => exact hall r (List.mem_of_getElem? h)

theorem isK_inv {v : FE} (hv : Program.IsK v) : Program.IsK v⁻¹ := by
  unfold Program.IsK at hv ⊢
  have e : (FE.ofK v.c₀)⁻¹ = FE.ofK v.c₀⁻¹ := (map_inv₀ Lvm.FE.ofKRingHom v.c₀).symm
  rw [← hv, e]
  rfl

theorem iwInvs_isK (m k : Nat) : Program.IsK ((iwInvs m).getD k 0) := by
  simp only [iwInvs, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases h : (subspaceRoots m)[k]? with
  | none => exact isK_zero
  | some r =>
    have := iwRoots_isK m k
    simp only [iwRoots, List.getD_eq_getElem?_getD, h, Option.getD_some] at this
    simp only [Option.map_some, Option.getD_some]
    split
    · exact isK_zero
    · exact isK_inv this

end Lvm.Loop.Build
end
-- ===== end of `LvmQWhirWeight` =====

-- ===== merged from `LvmQWhirClaim` (GOLF module merge: `LvmQWhirClaim.lean` is now a stub importing `LvmQAsmArith2WhirG`) =====
section

/-!
# QA2: column-claim weights at the WHIR terminal point (`eqEval`)

The stacked opening's basis (`LvmDecideWhir.verifyStackedOpening`, `evaluateBasis`) is
`Σ_c s^c · W_c(x)`, and a column claim's weight is `eqAbove · eqEval z (x.take n)`
(`LvmDecideBase.BlockClaim.point`, `onStack`), both products of `eqEval`'s factors
`1 + l_i + r_i`. **`eqEvalG cs lb rb acc`**: `acc · Π_{i < Σ 2^c} (1 + l_i + r_i)` with `l_i`, `r_i`
the `E` cells `lb + i`, `rb + i`; one loop with a prologue per chunk `2^c` of coordinates (a `lin`
and a `muladd` per coordinate, 28 words). `eqEvalG_eq`: with `acc = 1` it is `F`'s `eqEval`.
-/

set_option autoImplicit false

namespace Lvm.Loop.Build

open Lvm Lvm.Loop

/-- The template of one chunk from coordinate `i₀`. -/
def eeTpl (lb rb i₀ : Nat) (z : Cell) : List LRow :=
  [⟨.lin 1 1, .E, [.abs ⟨.E, lb + i₀, [1]⟩, .abs ⟨.E, rb + i₀, [1]⟩]⟩,
   ⟨.muladd, .E, [.prev 1, .cur 0, z.opd]⟩]

/-- **`acc · Π_i (1 + l_i + r_i)`** over the chunks `cs` of coordinates from `i₀`. -/
def eqEvalG (lb rb : Nat) (z : Cell) : List Nat → Nat → Cell → BM Cell
  | [], _, acc => pure acc
  | cc :: cs, i₀, acc => do
    let o ← loopP [cc] (eeTpl lb rb i₀ z) fun _ => acc
    eqEvalG lb rb z cs (i₀ + 2 ^ cc) (o.cell 1 (2 ^ cc - 1))

variable {c : Ctx} {M : Mem}

theorem eeChunk_spec {cc lb rb i₀ : Nat} {z acc : Cell} {p : Ptr}
    (h : SegsHold c M p (loopP [cc] (eeTpl lb rb i₀ z) (fun _ => acc) p).2) (hz : z.val M = 0) :
    ∀ x < 2 ^ cc, ((loopP [cc] (eeTpl lb rb i₀ z) (fun _ => acc) p).1.cell 1 x).val M =
      acc.val M * ∏ i ∈ Finset.range (x + 1), (1 + M.e (lb + i₀ + i) + M.e (rb + i₀ + i)) := by
  have hzv : M.rd z.ty z.n = 0 := hz
  have rows : ∀ x < 2 ^ cc,
      ((loopP [cc] (eeTpl lb rb i₀ z) (fun _ => acc) p).1.cell 1 x).val M =
        (Opd.prev 1).val M (loopP [cc] (eeTpl lb rb i₀ z) (fun _ => acc) p).1 x *
          (1 + M.e (lb + i₀ + x) + M.e (rb + i₀ + x)) := by
    intro x hx
    have hjf : x < 2 ^ [cc].sum := by simpa using hx
    have hu : unflat [cc] x = [x] := by simp [unflat, Nat.mod_eq_of_lt hx]
    have r0 := loopP_rel h (jf := x) (t := 0) hjf (by simp [eeTpl])
    have r1 := loopP_rel h (jf := x) (t := 1) hjf (by simp [eeTpl])
    generalize ho : (loopP [cc] (eeTpl lb rb i₀ z) (fun _ => acc) p).1 = o at r0 r1 ⊢
    have htpl : o.tpl = eeTpl lb rb i₀ z := by rw [← ho]; rfl
    have hdims : o.dims = [cc] := by rw [← ho]; rfl
    unfold LRel at r0 r1
    simp only [LoopOut.arg, htpl, eeTpl, List.getD_cons_zero, List.getD_cons_succ] at r0 r1
    rw [Opd.val_cur M _ (by rw [hdims]; simpa using hjf)] at r1
    rw [r1, r0]
    simp only [Opd.val_abs, Cell.opd, Cell.addr, Addr.at, hdims, hu, dot, Mem.rd_E, ofK_one, one_mul,
      Nat.add_zero]
    rw [hzv, add_zero]
    ring
  intro x hx
  induction x with
  | zero =>
    rw [rows 0 hx, loopP_prev_zero h (t := 1) (by simp [eeTpl]) (by simp [eeTpl])]
    simp
  | succ x ih =>
    rw [rows (x + 1) hx, loopP_prev_succ M _ _ _ p (by simpa using hx), ih (by (clear * - x cc hx; omega)),
      Finset.prod_range_succ _ (x + 1)]
    ring

theorem eqEvalG_spec (lb rb : Nat) (z : Cell) (hz : z.val M = 0) :
    ∀ (cs : List Nat) (i₀ : Nat) (acc : Cell) (p : Ptr),
      SegsHold c M p (eqEvalG lb rb z cs i₀ acc p).2 →
      (eqEvalG lb rb z cs i₀ acc p).1.val M =
        acc.val M * ∏ i ∈ Finset.range (csum cs), (1 + M.e (lb + i₀ + i) + M.e (rb + i₀ + i))
  | [], _, acc, _, _ => by simp [eqEvalG, pure_apply, csum]
  | cc :: cs, i₀, acc, p, h => by
    simp only [eqEvalG, bind_apply] at h ⊢
    rw [segsHold_append] at h
    rw [eqEvalG_spec lb rb z hz cs _ _ _ h.2, eeChunk_spec h.1 hz _ (by have := Nat.two_pow_pos cc; (clear * - cc this; omega)),
      show 2 ^ cc - 1 + 1 = 2 ^ cc by have := Nat.two_pow_pos cc; (clear * - cc this; omega), csum_cons,
      Finset.prod_range_add, mul_assoc]
    congr 2
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [show lb + (i₀ + 2 ^ cc) + i = lb + i₀ + (2 ^ cc + i) by ring,
      show rb + (i₀ + 2 ^ cc) + i = rb + i₀ + (2 ^ cc + i) by ring]

/-- `F`'s `eqEval` as a product. -/
theorem eqEval_prod : ∀ (l r : List FE), l.length = r.length →
    eqEval l r = ∏ i ∈ Finset.range l.length, (1 + l.getD i 0 + r.getD i 0)
  | [], [], _ => by simp [eqEval]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: l, y :: r, h => by
    have ih := eqEval_prod l r (by simpa using h)
    have key : ∀ (L : List FE) (a : FE), L.foldl (· * ·) a = a * L.foldl (· * ·) 1 := by
      intro L; induction L with
      | nil => simp
      | cons b L ihL => intro a; simp only [List.foldl_cons]; rw [ihL (a * b), ihL (1 * b)]; ring
    simp only [eqEval, List.zipWith_cons_cons, List.foldl_cons, one_mul] at ih ⊢
    rw [key, ih, List.length_cons, Finset.prod_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    ring

/-- **Q_arith_eq, `eqEval`**: from a cell holding `1`, the gadget is `F`'s `eqEval l r`. -/
theorem eqEvalG_eq {lb rb : Nat} {z one : Cell} {cs : List Nat} {p : Ptr} (l r : List FE)
    (h : SegsHold c M p (eqEvalG lb rb z cs 0 one p).2) (hz : z.val M = 0) (hone : one.val M = 1)
    (hl : l.length = csum cs) (hr : r.length = csum cs)
    (hlc : ∀ i < csum cs, M.e (lb + i) = l.getD i 0) (hrc : ∀ i < csum cs, M.e (rb + i) = r.getD i 0) :
    (eqEvalG lb rb z cs 0 one p).1.val M = eqEval l r := by
  rw [eqEvalG_spec lb rb z hz cs 0 one p h, hone, one_mul, eqEval_prod l r (hl.trans hr.symm), hl]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Nat.add_zero, Nat.add_zero, hlc i (Finset.mem_range.mp hi), hrc i (Finset.mem_range.mp hi)]

end Lvm.Loop.Build
end
-- ===== end of `LvmQWhirClaim` =====

-- ===== merged from `LvmQWhirFinal` (GOLF module merge: `LvmQWhirFinal.lean` is now a stub importing `LvmQAsmArith2WhirG`) =====
section

/-!
# QA2: the WHIR terminal: `multilinearEval` of the residual, and the terminal check

`F`'s final level (`LvmDecideWhir.whirLevels`, `[]` case): `terminal = weight · multilinearEval
residual tailFolds`, `require (terminal == target)`.

* **`mleFold n tb ts rp`**: the residual (`2^n` `E` cells at `tb + ts·v`) folded by the points
  `rp 0 … rp (n−1)` (`F`'s `foldPairs`, one level per coordinate): per pair a `lin` (`a + b`) and a
  `muladd` (`r·(a + b) + a = a(1+r) + br`), 28 words per pair; the levels are loops of dims
  `[n − j − 1]`. `mleFold_spec`: the result is `multilinearEval residual point`.
* **`terminalCheck weight mle target gate`**: `t = weight · mle + target`, `assert0 t gate`:
  with the gate on, the assertion holds iff `weight · mle = target` (`F`'s `terminal == target`).

Cost (P20): C_rec 2^13 residual: 8,191 pairs (229 k words) + its loads; C_main 2^8: 255 pairs.
-/

set_option autoImplicit false

namespace Lvm.Loop.Build

open Lvm Lvm.Loop

/-! ## The F side -/

/-- One fold of `multilinearEval` as an index function. -/
theorem foldPairs_getD (r : FE) : ∀ (L : List FE) (x : Nat), 2 * x + 1 < L.length →
    (foldPairs r L).getD x 0 = L.getD (2 * x) 0 * (1 + r) + L.getD (2 * x + 1) 0 * r
  | [], _, h => by simp at h
  | [_], _, h => by simp at h
  | a :: b :: rest, 0, _ => by simp [foldPairs]
  | a :: b :: rest, x + 1, h => by
    simp only [foldPairs, List.getD_cons_succ]
    rw [foldPairs_getD r rest x (by simp at h; (clear * - x rest h; omega))]
    congr 2 <;> congr 1 <;> ring

theorem foldPairs_length (r : FE) : ∀ (L : List FE), (foldPairs r L).length = L.length / 2
  | [] => rfl
  | [_] => by simp [foldPairs]
  | a :: b :: rest => by
    simp only [foldPairs, List.length_cons, foldPairs_length r rest]; (clear * - rest; omega)

/-- The residual after `j` folds. -/
def resAfter (res pt : List FE) (j : Nat) : List FE := (pt.take j).foldl (fun cur r => foldPairs r cur) res

theorem resAfter_succ (res pt : List FE) (j : Nat) (hj : j < pt.length) :
    resAfter res pt (j + 1) = foldPairs (pt.getD j 0) (resAfter res pt j) := by
  simp only [resAfter]
  rw [List.take_succ, List.foldl_append, List.getElem?_eq_getElem hj]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

theorem resAfter_length (res pt : List FE) (n : Nat) (hres : res.length = 2 ^ n) :
    ∀ j ≤ n, j ≤ pt.length → (resAfter res pt j).length = 2 ^ (n - j) := by
  intro j hj hjp
  induction j with
  | zero => simpa [resAfter] using hres
  | succ j ih =>
    rw [resAfter_succ _ _ _ (by (clear * - hjp; omega)), foldPairs_length, ih (by (clear * - hj; omega)) (by (clear * - hjp; omega))]
    rw [show n - j = (n - (j + 1)) + 1 by (clear * - hj; omega), pow_succ]; simp

theorem multilinearEval_eq (res pt : List FE) (n : Nat) (hres : res.length = 2 ^ n)
    (hpt : pt.length = n) : multilinearEval res pt = (resAfter res pt n).getD 0 0 := by
  simp only [multilinearEval, resAfter]
  rw [← hpt, List.take_length]
  cases h : List.foldl (fun cur r => foldPairs r cur) res pt with
  | nil => rfl
  | cons a l => rfl

/-! ## The circuit -/

/-- The fold levels `j, j+1, …, n−1` from the table at `tb` (stride `ts`, `2^(n−j)` entries). -/
def mleLevels (rp : Nat → Cell) (n : Nat) : (j tb ts : Nat) → (fuel : Nat) → BM Cell
  | _, tb, _, 0 => pure (ec tb)
  | j, tb, ts, fuel + 1 => do
    let p ← getPtr
    let _ ← loop [n - j - 1] [⟨.lin 1 0, .E, [.abs ⟨.E, tb, [2 * ts]⟩, .abs ⟨.E, tb + ts, [2 * ts]⟩]⟩,
      ⟨.muladd, .E, [(rp j).opd, .cur 0, .abs ⟨.E, tb, [2 * ts]⟩]⟩]
    mleLevels rp n (j + 1) (p.e + 1) 2 fuel

/-- **The residual's multilinear evaluation**: load the `2^n` scalars (lanes `lb + 3v + (0,1,2)`),
then fold them by `rp 0, …, rp (n−1)`; the result cell. -/
def mleFold (n lb : Nat) (rp : Nat → Cell) : BM Cell := do
  let p ← getPtr
  let _ ← loop [n] [⟨.loadE, .E, [.abs ⟨.K, lb, [3]⟩, .abs ⟨.K, lb + 1, [3]⟩, .abs ⟨.K, lb + 2, [3]⟩]⟩]
  mleLevels rp n 0 p.e 1 n

variable {c : Ctx} {M : Mem}

theorem mleLevels_spec (rp : Nat → Cell) (n : Nat) (res pt : List FE) (hres : res.length = 2 ^ n)
    (hpt : pt.length = n) (hrp : ∀ j < n, (rp j).val M = pt.getD j 0) :
    ∀ (fuel j tb ts : Nat) (p : Ptr), j + fuel = n →
      SegsHold c M p (mleLevels rp n j tb ts fuel p).2 →
      (∀ x < 2 ^ (n - j), M.e (tb + ts * x) = (resAfter res pt j).getD x 0) →
      (mleLevels rp n j tb ts fuel p).1.val M = (resAfter res pt n).getD 0 0
  | 0, j, tb, ts, p, hj, _, hT => by
    simp only [mleLevels, pure_apply, Cell.val_E]
    have := hT 0 (Nat.two_pow_pos _)
    rw [Nat.add_zero] at hj; subst hj
    simpa using this
  | fuel + 1, j, tb, ts, p, hj, h, hT => by
    simp only [mleLevels, bind_apply, getPtr, pure_apply, List.nil_append, Ptr.adv_nil] at h ⊢
    rw [segsHold_append] at h
    apply mleLevels_spec rp n res pt hres hpt hrp fuel (j + 1) (p.e + 1) 2 _ (by (clear * - hj; omega)) h.2
    intro x hx
    have hjf : x < 2 ^ [n - j - 1].sum := by
      simp; rwa [show n - (j + 1) = n - j - 1 by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - n j; omega))] at hx
    have hu : unflat [n - j - 1] x = [x] := by
      simp [unflat, Nat.mod_eq_of_lt (by simpa using hjf)]
    have r0 := loop_rel h.1 (jf := x) (t := 0) hjf (by simp)
    have r1 := loop_rel h.1 (jf := x) (t := 1) hjf (by simp)
    simp only [LRel, List.getD_cons_zero, List.getD_cons_succ, LoopOut.arg, loop_apply,
      LoopOut.cell_val, Opd.val_abs, Cell.opd] at r0 r1
    rw [Opd.val_cur M _ hjf] at r1
    simp [lrank, ltw, LRow.w, Row.w, Row.writes, Ptr.at, Addr.at, dot, hu, Mem.rd_E, Cell.addr,
      LoopOut.cell_val, ofK_one, ofK_zero] at r0 r1
    have hlen := resAfter_length res pt n hres j (by (clear * - hj; omega)) (by (clear * - hpt hj; omega))
    have hlt : 2 * x + 1 < (resAfter res pt j).length := by
      rw [hlen, show n - j = (n - (j + 1)) + 1 by (clear * - hj; omega), pow_succ]; (clear * - hx; omega)
    rw [resAfter_succ res pt j (by (clear * - hpt hj; omega)), foldPairs_getD _ _ x hlt]
    have ha := hT (2 * x) (by rw [← hlen]; (clear * - hlen hlt; omega))
    have hb := hT (2 * x + 1) (by rw [← hlen]; (clear * - hlt; omega))
    rw [r1, r0, ← hrp j (by (clear * - hj; omega))]
    rw [show tb + 2 * ts * x = tb + ts * (2 * x) by ring, show tb + ts + 2 * ts * x = tb + ts * (2 * x + 1) by
      ring, ha, hb]
    have hrv : M.rd (rp j).ty (rp j).n = (rp j).val M := rfl
    rw [hrv]
    ring

/-- **Q_arith_eq, residual evaluation**: the gadget's cell is `F`'s `multilinearEval res pt`, when
the stream lanes hold the residual's `2^n` scalars and `rp j` holds `pt[j]`. -/
theorem mleFold_eq {p : Ptr} {n lb : Nat} {rp : Nat → Cell} (h : SegsHold c M p (mleFold n lb rp p).2)
    (sig : ByteArray) (res pt : List FE) (hres : res.length = 2 ^ n) (hpt : pt.length = n)
    (hrp : ∀ j < n, (rp j).val M = pt.getD j 0)
    (hS : ∀ v < 2 ^ n, ∀ k < 3, M.k (lb + k + 3 * v) = lane sig (lb + k + 3 * v))
    (hv : ∀ v < 2 ^ n, feAt sig (8 * (lb + 3 * v)) = res.getD v 0) :
    (mleFold n lb rp p).1.val M = multilinearEval res pt := by
  simp only [mleFold, bind_apply, getPtr, pure_apply, List.nil_append, Ptr.adv_nil] at h ⊢
  rw [segsHold_append] at h
  rw [multilinearEval_eq res pt n hres hpt]
  refine mleLevels_spec rp n res pt hres hpt hrp n 0 p.e 1 _ (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)) h.2 ?_
  intro v hv'
  have hv2 : v < 2 ^ n := by simpa using hv'
  have hjf : v < 2 ^ [n].sum := by simpa using hv2
  have hu : unflat [n] v = [v] := by simp [unflat, Nat.mod_eq_of_lt hv2]
  have r0 := loop_rel h.1 (jf := v) (t := 0) hjf (by simp)
  simp only [LRel, List.getD_cons_zero, List.getD_cons_succ, LoopOut.arg, loop_apply,
    LoopOut.cell_val, Opd.val_abs] at r0
  simp [lrank, ltw, LRow.w, Row.w, Row.writes, Ptr.at, Addr.at, dot, hu, Mem.rd_E, Mem.rd_K] at r0
  rw [loadE_eq] at r0
  simp only [Nat.one_mul, resAfter, List.take_zero, List.foldl_nil]
  rw [r0, ← hv v hv2]
  have h0 := hS v hv2 0 (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega))
  have h1 := hS v hv2 1 (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega))
  have h2 := hS v hv2 2 (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega))
  simp only [Nat.add_zero] at h0
  rw [show lb + 1 + 3 * v = lb + 1 + 3 * v from rfl, h0, h1, h2]
  simp only [lane, feAt]
  -- `rw`, not `congr 1`: its `rfl` attempt on `kAt` unfolds the lane reads (31 s)
  rw [show 8 * (lb + 1 + 3 * v) = 8 * (lb + 3 * v) + 8 by ring,
    show 8 * (lb + 2 + 3 * v) = 8 * (lb + 3 * v) + 16 by ring]

/-- **The terminal check**: `t = weight · mle + target`, asserted zero under the gate. -/
def terminalCheck (w m tgt gate : Cell) : BM Unit := do
  let t ← mulAdd .E w m tgt
  assert0 t gate

/-- **Q_arith_eq, terminal check**: with the gate on, the assertion holds iff `F`'s
`terminal == target` (`weight · mle = target`). -/
theorem terminalCheck_iff {p : Ptr} {w m tgt gate : Cell}
    (h : SegsHold c M p (terminalCheck w m tgt gate p).2) (hg : gate.val M = 1) :
    SegsAssert M p (terminalCheck w m tgt gate p).2 ↔ w.val M * m.val M = tgt.val M := by
  simp only [terminalCheck, bind_apply, List.nil_append] at h ⊢
  rw [segsHold_append] at h
  have ht := mulAdd_spec h.1
  rw [segsAssert_append]
  have hrow : SegsAssert M p (mulAdd Ty.E w m tgt p).2 := by
    simp [mulAdd, rowRes, SegsAssert, Program.RowAssert, rowInst]
  constructor
  · intro ha
    have := assert0_spec ha.2
    rw [hg, one_mul, ht] at this
    have h2 : w.val M * m.val M + tgt.val M + tgt.val M = tgt.val M := by rw [this, zero_add]
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero] at h2
    exact h2
  · intro he
    refine ⟨hrow, ?_⟩
    simp only [assert0, emit]
    rw [segsAssert_row]
    show M.arg _ 1 * M.arg _ 0 = 0
    rw [rowInst_arg, rowInst_arg]
    show gate.val M * (mulAdd Ty.E w m tgt p).1.val M = 0
    rw [hg, one_mul, ht, he, CharTwo.add_self_eq_zero]

end Lvm.Loop.Build
end
-- ===== end of `LvmQWhirFinal` =====

/-!
# Phases 8–9: layout, `F`'s values, level gadgets

**Layout** (lanes; `F` reads position `8V` at byte `8V + 40`, so a scalar read at position `8V` is
lanes `V + 5, V + 6, V + 7`). One stacked opening at position `8U`: the batching challenge at lane
`U + 5`; `verifyWhir`'s first polynomial at position `8(U + 9)` (lanes `U + 14`, `U + 17`); the
levels from lane `U + 15`. A level from lane `V` (`lvLanes`): fold round `j` at `V + 15 j`
(challenge `+5`, polynomial `+14`, `+17`); the final residual (`2^κ` scalars) or the next cap; the
positions (`⌈t/8⌉` answers); `λ` at `V3 + 5`; the openings from `V4` (row `q` at lane
`V4 + 1 + oStr·q`); the intro polynomial at position `8 V5`; the final level's tail rounds from
`V6`. `chLanes`: every fold and tail challenge in `F`'s order; `stackEndL`: the end lane.

**`F`'s values** (`frQ`, `frC`, `tlT`, `qsAt`): the running quadratic after fold rounds, the fold
challenges, the final target of the tail rounds, the positions of a level: functions of the stream
and the position (the run lemmas are in `LvmQAsmArith2WhirF`).
-/

set_option autoImplicit false

namespace Lvm.Har

open Lvm Lvm.Loop Lvm.Loop.Build DM

/-! ## Layout -/

/-- A level's opening stride in lanes: one leaf entry (`40 + row` bytes) and `path` node entries. -/
def oStr (L : Level) : Nat := (40 + L.row + 104 * L.path) / 8

/-- The lanes of a level. -/
structure LvLanes where
  /-- After the fold rounds. -/
  V1 : Nat
  /-- The positions' first answer (after the residual or the next cap, the OOD items, the grinding). -/
  V2 : Nat
  /-- After the positions. -/
  V3 : Nat
  /-- After `λ`: the rows start at `V4 + 1`. -/
  V4 : Nat
  /-- After the openings. -/
  V5 : Nat
  /-- After the intro polynomial. -/
  V6 : Nat
  /-- After the residual (final level) or the next level's cap. -/
  Vc : Nat
  /-- After the OOD items (JB-L §3: `κ` samples, the answer, the intro polynomial; `= Vc` without). -/
  Vo : Nat

/-- The lanes of level `L` from lane `V` (`nxt`: the next level, `none` for the final level; `g`: the
PoW bits, PI-GRIND: with `g > 0` the separator (9 lanes), the nonce (3), the PoW challenge (9) before
the positions; `ood`: the OOD items after a next cap, JB-L §3). -/
def lvLanes (g : Nat) (ood : Bool) (L : Level) (nxt : Option Level) (V : Nat) : LvLanes :=
  let V1 := V + 15 * L.fold
  let Vc := match nxt with
    | none => V1 + 3 * 2 ^ L.kappa
    | some N => V1 + 4 * 2 ^ N.cap
  let Vo := if ood && nxt.isSome then Vc + 9 * L.kappa + 9 else Vc
  let V2 := if g = 0 then Vo else Vo + 21
  let V3 := V2 + 9 * ((L.t + positionsPerAnswer - 1) / positionsPerAnswer)
  let V4 := V3 + 9
  let V5 := V4 + oStr L * L.t
  ⟨V1, V2, V3, V4, V5, V5 + 6, Vc, Vo⟩

/-- The lanes of the fold and tail challenges of the levels from lane `V`, in `F`'s order. -/
def chLanes (g : Nat) (ood : Bool) : List Level → Nat → List Nat
  | [], _ => []
  | L :: rest, V =>
    (List.range L.fold).map (fun j => V + 15 * j + 5) ++
    match rest with
    | [] => (List.range L.kappa).map (fun j => (lvLanes g ood L none V).V6 + 15 * j + 5)
    | N :: rest' => chLanes g ood (N :: rest') (lvLanes g ood L (some N) V).V6

/-- The lanes of the levels' positions queries (`8 V2`). -/
def posLanes (g : Nat) (ood : Bool) : List Level → Nat → List Nat
  | [], _ => []
  | L :: rest, V =>
    match rest with
    | [] => [(lvLanes g ood L none V).V2]
    | N :: rest' => (lvLanes g ood L (some N) V).V2 :: posLanes g ood (N :: rest') (lvLanes g ood L (some N) V).V6

/-- The lane after the levels from lane `V` (the final level ends with a challenge). -/
def stackEndL (g : Nat) (ood : Bool) : List Level → Nat → Nat
  | [], V => V
  | L :: rest, V =>
    match rest with
    | [] => (lvLanes g ood L none V).V6 + 15 * (L.kappa - 1) + 9
    | N :: rest' => stackEndL g ood (N :: rest') (lvLanes g ood L (some N) V).V6

/-! ## `F`'s values -/

/-- The running quadratic after `n` fold rounds from position `P` (bytes). -/
def frQ (sig : ByteArray) : Nat → Nat → List FE → List FE
  | _, 0, q => q
  | P, n + 1, q => frQ sig (P + 120) n
      [feAt sig (P + 112), polyEval q (feAt sig (P + 40)) + feAt sig (P + 136), feAt sig (P + 136)]

/-- The challenges of `n` rounds from position `P`. -/
def frC (sig : ByteArray) (P n : Nat) : List FE := (List.range n).map fun j => feAt sig (P + 120 * j + 40)

/-- The final target of `n ≥ 1` tail rounds from position `P`. -/
def tlT (sig : ByteArray) : Nat → Nat → List FE → FE
  | _, 0, _ => 0
  | P, 1, q => polyEval q (feAt sig (P + 40))
  | P, n + 2, q => tlT sig (P + 120) (n + 1)
      [feAt sig (P + 112), polyEval q (feAt sig (P + 40)) + feAt sig (P + 136), feAt sig (P + 136)]

/-- The positions `F` draws for level `L` at position `P`. -/
def qsAt (sig : ByteArray) (P : Nat) (L : Level) : List Nat := (positionsR L sig ⟨P, 0, true⟩).1

/-! ## Gadgets -/

/-- The scalar in lanes `v, v + 1, v + 2` (`F`'s `feAt sig (8 v)`). -/
def ldEW (v : Nat) : BM Cell := loadE (kc v) (kc (v + 1)) (kc (v + 2))

/-- `polyEval [q₀, q₁, q₂] c = q₀ + c (q₁ + c q₂)`. -/
def pev (q : Cell × Cell × Cell) (c : Cell) : BM Cell := do
  let t ← mulAdd .E c q.2.2 q.2.1
  mulAdd .E c t q.1

/-- The round polynomial `F` reads at position `8 v` with the running claim `cl`:
`(a₀, cl + a₂, a₂)` (`sumcheckRoundPoly 3 cl none`). -/
def rdQ (v : Nat) (cl : Cell) : BM (Cell × Cell × Cell) := do
  let a0 ← ldEW (v + 5)
  let a2 ← ldEW (v + 8)
  let q1 ← add cl a2
  pure (a0, q1, a2)

/-- `n` fold rounds from lane `V`: round `j`'s challenge is the `E` cell `pc + f + j`; the running
quadratic after them. -/
def roundsG (pc : Nat) : Nat → Nat → Nat → Cell × Cell × Cell → BM (Cell × Cell × Cell)
  | _, _, 0, q => pure q
  | f, V, n + 1, q => do
    let cl ← pev q (ec (pc + f))
    let q' ← rdQ (V + 9) cl
    roundsG pc (f + 1) (V + 15) n q'

/-- `n ≥ 1` tail rounds from lane `V` (challenges `pc + f + j`); the final target. -/
def tailG (pc : Nat) : Nat → Nat → Nat → Cell × Cell × Cell → BM Cell
  | _, _, 0, _ => pure (ec 0)
  | f, _, 1, q => pev q (ec (pc + f))
  | f, V, n + 2, q => do
    let cl ← pev q (ec (pc + f))
    let q' ← rdQ (V + 9) cl
    tailG pc (f + 1) (V + 15) (n + 1) q'

/-- The glue of one level: `q + λ·i`. -/
def glueG (lam : Cell) (q i : Cell × Cell × Cell) : BM (Cell × Cell × Cell) := do
  let a ← mulAdd .E lam i.1 q.1
  let b ← mulAdd .E lam i.2.1 q.2.1
  let d ← mulAdd .E lam i.2.2 q.2.2
  pure (a, b, d)

/-- The row folds of a level's positions `[q₀, t)` in chunks of `2^a` positions (`as`): word or
scalar `k` of row `q` at lane `lb + k + S q` / `lb + 3k + S q`, the `eq` table at `er` (reversed at
level 0), each chunk dotted with the query weights at `lp + q`; the enforced sum. -/
def foldsG (lvl0 : Bool) (l lb S er lp t : Nat) (z : Cell) : Nat → List Nat → BM Cell
  | _, [] => pure z
  | q₀, a :: as => do
    let fc ← if lvl0 then rowFold0 l a (lb + S * q₀) S er else rowFoldE l a (lb + S * q₀) S er
    let d ← dotG a (min (2 ^ a) (t - q₀)) (lp + q₀) 1 (fc 0).n 1
    let rest ← foldsG lvl0 l lb S er lp t z (q₀ + 2 ^ a) as
    add d rest

/-- The column weight of a level over its positions `[q₀, t)` in chunks `as` (QA2's `colWeight`;
weights at `lp + q`, positions at the `K` cells `xb + q`, point at `ptb + k`, roots/inverses at the
`K` cells `rb + k`, `ib + k`, coordinate chunks `cs`, zero cells `z`, `zk`). -/
def colWG (cs : List Nat) (ptb ib rb lp xb t : Nat) (z : Cell) (zk : Nat) : Nat → List Nat → BM Cell
  | _, [] => pure z
  | q₀, a :: as => do
    let w ← colWeight a (min (2 ^ a) (t - q₀)) cs ptb ib rb (lp + q₀) (xb + q₀) z.n zk
    let rest ← colWG cs ptb ib rb lp xb t z zk (q₀ + 2 ^ a) as
    add w rest

/-- Contiguous `K` cells holding the constants `vs` (`const` rows from the `K` cell `g`). -/
def kconsts (g : Cell) : List FK → BM Unit
  | [] => pure ()
  | v :: vs => do
    let _ ← const .K v g
    kconsts g vs

/-- The roots of `subspaceRoots m`, then their inverses, as `K` constants (`2m` cells from the
pointer: roots at `+k`, inverses at `+m+k`). -/
def iwConsts (m : Nat) (g : Cell) : BM Unit := do
  kconsts g ((List.range m).map fun k => ((iwRoots m).getD k 0).c₀)
  kconsts g ((List.range m).map fun k => ((iwInvs m).getD k 0).c₀)

/-- The final weight `w + Σ_i λ_i W_i` (left to right, `F`'s `glued.foldl`). -/
def wsumG : Cell → List (Cell × Cell) → BM Cell
  | w, [] => pure w
  | w, (lam, W) :: gl => do
    let w' ← mulAdd .E lam W w
    wsumG w' gl

/-- `acc · Π_j (1 + a_j + b_j)` (the OOD weight `eq(z, x)`, `eqEval`, char 2) over the pairs `ab`
(`zc` a zero cell). -/
def eqZG (zc : Cell) : List (Cell × Cell) → Cell → BM Cell
  | [], acc => pure acc
  | (a, b) :: ab, acc => do
    let s ← lin .E 1 1 a b
    let acc' ← mulAdd .E acc s zc
    eqZG zc ab acc'

/-- Copies of `cells` at consecutive `E` cells from the returned one. -/
def copiesG (cells : List Cell) : BM Nat := do
  let p ← getPtr
  let _ ← seqAll (cells.map copy)
  pure p.e

/-- The scalars at the lanes `ls` (`ldEW`) at consecutive `E` cells from the returned one. -/
def preloadG (ls : List Nat) : BM Nat := do
  let p ← getPtr
  let _ ← seqAll (ls.map ldEW)
  pure p.e

end Lvm.Har

end ScopeLvmQAsmArith2WhirG

section ScopeLvmQAsmArith2WhirBasis
-- New for lvm (HAR-WH): the claim batching of a stacked opening, part 3: the claims as trie terms
-- and the batched basis `Σ_i s^i · onStack_i(x)` (`basisG`, `basisG_spec`); with `targetG`
-- (`LvmQAsmArith2WhirBasis0`) the two values `verifyStackedOpening` batches.


-- ===== merged from `LvmQAsmArith2WhirBasis0` (GOLF module merge: `LvmQAsmArith2WhirBasis0.lean` is now a stub importing `LvmQAsmArith2WhirBasis`) =====
section
-- New for lvm (HAR-WH): the claim batching of a stacked opening, part 1: pointer-free gadget specs
-- (`Hs`), the binary trie over static selector keys (`trieG`), memoised `eq` chains (`chainG`), the
-- batched target (`targetG`), `F`'s `dot (powers s n)` as a running sum (`bsum`).

/-!
# Claim batching, part 1: trie, chains, target

* **`Hs c M m P`**: wherever the gadget `m` is placed, if its rows hold its output satisfies `P`
  (`hs_bind`, `hs_pure`, `hs_mono`, `hs_mulAdd`, `hs_lin`): the specs below need no pointer.
* **Terms** `TC = (scale cell, key, leaf cell)`, value `scale · Π_j f(key_j, x_{n−1−j}) · leaf`
  (`tval`, `kprod`), `f(0, y) = 1 + y`, `f(1, y) = y` (`fb`): a key fixes the top coordinates of the
  point bit by bit. **`trieG xb z n ts`**: `Σ_t tval t` by a binary trie over the keys from the top
  coordinate `n − 1` (coordinate `i` in the `E` cell `xb + i`): a node is
  `Σ_here scale·leaf + (1 + x) V₀ + x V₁` (two rows; one row with one child; none when empty).
  Rows: one per term, one per one-child node, two per two-child node. `trieG_spec`.
* **`chainG`**: `Π_{i<n} (1 + z_i + x_i)` for a cell list `z`, memoised by prefix (a hit costs
  nothing, a new prefix two rows; invariant `MemoOk`). `chainG_spec`.
* **`targetG`**: `Σ_i s^i v_i`, one `mulAdd` per claim. `targetG_spec`; `dot_powers_bsum`:
  `F`'s `dot (powers s |w|) w` is `bsum s 0 w`.
-/

set_option autoImplicit false

namespace Lvm.Har

open Lvm Lvm.Loop Lvm.Loop.Build

/-! ## Pointer-free specs -/

/-- Wherever `m` is placed, if its rows hold, its output satisfies `P`. -/
def Hs (c : Ctx) (M : Mem) {α : Type} (m : BM α) (P : α → Prop) : Prop :=
  ∀ p : Ptr, SegsHold c M p (m p).2 → P (m p).1

variable {c : Ctx} {M : Mem}

theorem hs_bind {α β : Type} {m : BM α} {f : α → BM β} {P : α → Prop} {Q : β → Prop}
    (hm : Hs c M m P) (hf : ∀ a, P a → Hs c M (f a) Q) : Hs c M (m >>= f) Q := by
  intro p h
  rw [hold_bind] at h
  exact hf _ (hm p h.1) _ h.2

theorem hs_pure {α : Type} {a : α} {P : α → Prop} (h : P a) : Hs c M (pure a) P := fun _ _ => h

theorem hs_mono {α : Type} {m : BM α} {P Q : α → Prop} (h : Hs c M m P) (hPQ : ∀ a, P a → Q a) :
    Hs c M m Q := fun p hp => hPQ _ (h p hp)

theorem hs_mulAdd (τ : Ty) (a b d : Cell) :
    Hs c M (mulAdd τ a b d) (fun r => r.val M = a.val M * b.val M + d.val M) := fun _ h => mulAdd_spec h

theorem hs_lin (τ : Ty) (k k' : FK) (a b : Cell) :
    Hs c M (lin τ k k' a b) (fun r => r.val M = a.val M + FE.ofK k * b.val M + FE.ofK k') :=
  fun _ h => lin_spec h

/-! ## Terms and the trie -/

/-- A term: scale cell, key (top coordinate first), leaf cell. -/
structure TC where
  /-- The scale. -/
  sc : Cell
  /-- The fixed top coordinates' bits, the top one first. -/
  key : List Bool
  /-- The leaf (the weight over the coordinates below the key). -/
  lf : Cell

/-- The factor of a fixed coordinate: `y` for bit 1, `1 + y` for bit 0. -/
def fb (b : Bool) (y : FE) : FE := if b then y else 1 + y

/-- The product of a key's factors, the first bit at coordinate `n − 1`. -/
def kprod (X : Nat → FE) : Nat → List Bool → FE
  | _, [] => 1
  | 0, _ :: _ => 1
  | n + 1, b :: bs => fb b (X n) * kprod X n bs

/-- A term's value below coordinate `n`. -/
def tval (M : Mem) (X : Nat → FE) (n : Nat) (t : TC) : FE := t.sc.val M * kprod X n t.key * t.lf.val M

/-- The terms whose key ends here. -/
def here (ts : List TC) : List TC := ts.filter fun t => t.key.isEmpty

/-- The terms whose key continues with bit `b`, the bit removed. -/
def sub (b : Bool) (ts : List TC) : List TC := ts.filterMap fun t => match t.key with
  | b' :: r => if b' = b then some ⟨t.sc, r, t.lf⟩ else none
  | [] => none

/-- `w + Σ_t scale·leaf`, one row per term. -/
def hereG : Cell → List TC → BM Cell
  | w, [] => pure w
  | w, t :: ts => do
    let w' ← mulAdd .E t.sc t.lf w
    hereG w' ts

/-- A trie node: `(1 + x) V₀ + x V₁` from the children (`b₀`/`b₁`: the child is empty). -/
def node (xc z : Cell) : Bool → Bool → BM Cell → BM Cell → BM Cell
  | true, true, _, _ => pure z
  | false, true, m0, _ => do
    let v ← m0
    mulAdd .E xc v v
  | true, false, _, m1 => do
    let v ← m1
    mulAdd .E xc v z
  | false, false, m0, m1 => do
    let v0 ← m0
    let v1 ← m1
    let u ← add v0 v1
    mulAdd .E xc u v0

/-- **The trie** of the terms below coordinate `n` (coordinate `i` in the `E` cell `xb + i`). -/
def trieG (xb : Nat) (z : Cell) : Nat → List TC → BM Cell
  | 0, ts => hereG z ts
  | n + 1, ts => do
    let w ← node (ec (xb + n)) z (sub false ts).isEmpty (sub true ts).isEmpty
      (trieG xb z n (sub false ts)) (trieG xb z n (sub true ts))
    hereG w (here ts)

theorem hereG_spec : ∀ (ts : List TC) (w : Cell), Hs c M (hereG w ts)
    (fun r => r.val M = w.val M + (ts.map fun t => t.sc.val M * t.lf.val M).sum)
  | [], w => hs_pure (by simp)
  | t :: ts, w => by
    show Hs c M (mulAdd .E t.sc t.lf w >>= fun w' => hereG w' ts) _
    refine hs_bind (hs_mulAdd _ _ _ _) fun w' hw' => hs_mono (hereG_spec ts w') fun r hr => ?_
    rw [hr, hw', List.map_cons, List.sum_cons]
    ring

theorem node_spec {xc z : Cell} (hz : z.val M = 0) {b0 b1 : Bool} {m0 m1 : BM Cell} {A0 A1 : FE}
    (h0 : Hs c M m0 (fun v => v.val M = A0)) (h1 : Hs c M m1 (fun v => v.val M = A1))
    (e0 : b0 = true → A0 = 0) (e1 : b1 = true → A1 = 0) :
    Hs c M (node xc z b0 b1 m0 m1) (fun w => w.val M = (1 + xc.val M) * A0 + xc.val M * A1) := by
  cases b0 <;> cases b1
  · refine hs_bind h0 fun v hv => hs_bind h1 fun v1 hv1 => hs_bind (hs_lin _ _ _ _ _) fun u hu =>
      hs_mono (hs_mulAdd _ _ _ _) fun w hw => ?_
    rw [hw, hu, hv, hv1, ofK_one, ofK_zero]
    ring
  · refine hs_bind h0 fun v hv => hs_mono (hs_mulAdd _ _ _ _) fun w hw => ?_
    rw [hw, hv, e1 rfl]
    ring
  · refine hs_bind h1 fun v hv => hs_mono (hs_mulAdd _ _ _ _) fun w hw => ?_
    rw [hw, hv, hz, e0 rfl]
    ring
  · exact hs_pure (by rw [hz, e0 rfl, e1 rfl]; ring)

theorem here_nil (sc lf : Cell) (ts : List TC) : here (⟨sc, [], lf⟩ :: ts) = ⟨sc, [], lf⟩ :: here ts := rfl
theorem here_cons (sc lf : Cell) (b : Bool) (r : List Bool) (ts : List TC) :
    here (⟨sc, b :: r, lf⟩ :: ts) = here ts := rfl
theorem sub_nil (b : Bool) (sc lf : Cell) (ts : List TC) : sub b (⟨sc, [], lf⟩ :: ts) = sub b ts := rfl
theorem sub_same (b : Bool) (sc lf : Cell) (r : List Bool) (ts : List TC) :
    sub b (⟨sc, b :: r, lf⟩ :: ts) = ⟨sc, r, lf⟩ :: sub b ts := by cases b <;> rfl
theorem sub_ft (sc lf : Cell) (r : List Bool) (ts : List TC) :
    sub true (⟨sc, false :: r, lf⟩ :: ts) = sub true ts := rfl
theorem sub_tf (sc lf : Cell) (r : List Bool) (ts : List TC) :
    sub false (⟨sc, true :: r, lf⟩ :: ts) = sub false ts := rfl

theorem sum_split (X : Nat → FE) (n : Nat) : ∀ ts : List TC,
    (ts.map (tval M X (n + 1))).sum = ((here ts).map fun t => t.sc.val M * t.lf.val M).sum +
      (1 + X n) * ((sub false ts).map (tval M X n)).sum + X n * ((sub true ts).map (tval M X n)).sum
  | [] => by simp [here, sub]
  | ⟨sc, key, lf⟩ :: ts => by
    have ih := sum_split X n ts
    rcases key with _ | ⟨b, r⟩
    · rw [here_nil, sub_nil, sub_nil, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih]
      simp only [tval, kprod]
      ring
    · cases b
      · rw [here_cons, sub_same, sub_ft, List.map_cons, List.map_cons,
          List.sum_cons, List.sum_cons, ih]
        simp only [tval, kprod, fb, Bool.false_eq_true, if_false]
        ring
      · rw [here_cons, sub_same, sub_tf, List.map_cons, List.map_cons,
          List.sum_cons, List.sum_cons, ih]
        simp only [tval, kprod, fb, if_true]
        ring

theorem sum_nil_of_isEmpty {ts : List TC} {g : TC → FE} (h : ts.isEmpty = true) : (ts.map g).sum = 0 := by
  rw [List.isEmpty_iff] at h; subst h; rfl

/-- **The trie**: its cell is `Σ_t tval t` (coordinate `i` in the `E` cell `xb + i`). -/
theorem trieG_spec {xb : Nat} {z : Cell} (hz : z.val M = 0) : ∀ (n : Nat) (ts : List TC),
    Hs c M (trieG xb z n ts) (fun r => r.val M = (ts.map (tval M (fun i => M.e (xb + i)) n)).sum)
  | 0, ts => by
    refine hs_mono (hereG_spec ts z) fun r hr => ?_
    rw [hr, hz, zero_add]
    refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
    rcases t with ⟨sc, key, lf⟩
    rcases key with _ | ⟨b, r⟩ <;> simp only [tval, kprod, mul_one]
  | n + 1, ts => by
    show Hs c M (node (ec (xb + n)) z (sub false ts).isEmpty (sub true ts).isEmpty
      (trieG xb z n (sub false ts)) (trieG xb z n (sub true ts)) >>= fun w => hereG w (here ts)) _
    refine hs_bind (node_spec hz (trieG_spec hz n _) (trieG_spec hz n _) sum_nil_of_isEmpty sum_nil_of_isEmpty)
      fun w hw => hs_mono (hereG_spec _ w) fun r hr => ?_
    rw [hr, hw, sum_split]
    simp only [Cell.val_E]
    ring

/-! ## Memoised `eq` chains -/

/-- The memo: prefixes and their chain cells. -/
abbrev Memo := List (List Cell × Cell)

/-- `Π_{i<n} (1 + z_i + x_i)`. -/
def cv (M : Mem) (X : Nat → FE) (l : List Cell) (n : Nat) : FE :=
  ∏ i ∈ Finset.range n, (1 + (l.getD i default).val M + X i)

/-- Every memo entry holds its prefix's chain. -/
def MemoOk (M : Mem) (X : Nat → FE) (memo : Memo) : Prop := ∀ e ∈ memo, e.2.val M = cv M X e.1 e.1.length

/-- **The chain of the first `n` cells of `zl`**, from the memo or extended from the chain of
the first `n − 1` (`o` holds `1`, `z` holds `0`). -/
def chainG (xb : Nat) (z o : Cell) (zl : List Cell) : Nat → Memo → BM (Memo × Cell)
  | 0, memo => pure (memo, o)
  | n + 1, memo =>
    match memo.find? (fun e => e.1 == zl.take (n + 1)) with
    | some e => pure (memo, e.2)
    | none => do
      let r ← chainG xb z o zl n memo
      let f ← lin .E 1 1 (zl.getD n default) (ec (xb + n))
      let c' ← mulAdd .E r.2 f z
      pure ((zl.take (n + 1), c') :: r.1, c')

theorem cv_take (X : Nat → FE) (l : List Cell) {m n : Nat} (h : n ≤ m) :
    cv M X (l.take m) n = cv M X l n := by
  refine Finset.prod_congr rfl fun i hi => ?_
  have hi' : i < m := lt_of_lt_of_le (Finset.mem_range.mp hi) h
  simp [List.getD_eq_getElem?_getD, List.getElem?_take, hi']

theorem chainG_spec {xb : Nat} {z o : Cell} {zl : List Cell} (hz : z.val M = 0) (ho : o.val M = 1) :
    ∀ (n : Nat) (memo : Memo), n ≤ zl.length → MemoOk M (fun i => M.e (xb + i)) memo →
      Hs c M (chainG xb z o zl n memo)
        (fun r => MemoOk M (fun i => M.e (xb + i)) r.1 ∧ r.2.val M = cv M (fun i => M.e (xb + i)) zl n)
  | 0, memo, _, hm => hs_pure ⟨hm, by simp [cv, ho]⟩
  | n + 1, memo, hn, hm => by
    have hlen : (zl.take (n + 1)).length = n + 1 := by simp; (clear * - n zl hn; omega)
    rw [chainG]
    split
    · next e he =>
      refine hs_pure ⟨hm, ?_⟩
      have he1 : e.1 = zl.take (n + 1) := by simpa using List.find?_some he
      rw [hm e (List.mem_of_find?_eq_some he), he1, hlen, cv_take _ _ le_rfl]
    · refine hs_bind (chainG_spec hz ho n memo (by (clear * - n zl hn hlen; omega)) hm) fun r ⟨hm', hv⟩ =>
        hs_bind (hs_lin _ _ _ _ _) fun f hf => hs_bind (hs_mulAdd _ _ _ _) fun c' hc' => hs_pure ⟨?_, ?_⟩
      · have hval : c'.val M = cv M (fun i => M.e (xb + i)) zl (n + 1) := by
          rw [hc', hf, hv, hz, cv, cv, Finset.prod_range_succ, ofK_one]
          simp only [Cell.val_E]
          ring
        intro e he
        rcases List.mem_cons.mp he with rfl | he
        · rw [hlen, cv_take _ _ le_rfl, hval]
        · exact hm' e he
      · rw [hc', hf, hv, hz, cv, cv, Finset.prod_range_succ, ofK_one]
        simp only [Cell.val_E]
        ring

/-! ## The batched target -/

/-- `Σ_j s^(i+j) w_j`. -/
def bsum (s : FE) : Nat → List FE → FE
  | _, [] => 0
  | i, w :: ws => s ^ i * w + bsum s (i + 1) ws

theorem zip_powersFrom (s : FE) : ∀ (ws : List FE) (i : Nat) (a : FE),
    (List.zipWith (· * ·) (powersFrom (s ^ i) s ws.length) ws).foldl (· + ·) a = a + bsum s i ws
  | [], _, a => by simp [bsum, powersFrom]
  | w :: ws, i, a => by
    simp only [List.length_cons, powersFrom, List.zipWith_cons_cons, List.foldl_cons, bsum]
    rw [← pow_succ, zip_powersFrom s ws (i + 1)]
    ring

/-- **`F`'s batched sum**: `dot (powers s |w|) w = Σ_j s^j w_j`. -/
theorem dot_powers_bsum (s : FE) (ws : List FE) : Lvm.dot (powers s ws.length) ws = bsum s 0 ws := by
  have := zip_powersFrom s ws 0 0
  rw [pow_zero, zero_add] at this
  exact this

/-- The claim's value is its value cell's. -/
theorem cval_value (cc : CClaim) : (cc.val M).2.value = cc.value.val M := by
  rcases cc with ⟨com, cw, v⟩
  cases cw <;> rfl

/-- `acc + Σ_j s^(i+j) v_j` over the claims' value cells (`sp + i + j` holds `s^(i+j)`). -/
def targetGo (sp : Nat) : Nat → List CClaim → Cell → BM Cell
  | _, [], acc => pure acc
  | i, cc :: cl, acc => do
    let a ← mulAdd .E (ec (sp + i)) cc.value acc
    targetGo sp (i + 1) cl a

/-- `Σ_i s^i v_i` over the claims' value cells (`sp + i` holds `s^i`). -/
def targetG (cl : List CClaim) (sp : Nat) (z : Cell) : BM Cell := targetGo sp 0 cl z

theorem targetGo_spec {sp N : Nat} {s : FE} (hs : ∀ i < N, M.e (sp + i) = s ^ i) :
    ∀ (cl : List CClaim) (i : Nat) (acc : Cell), i + cl.length ≤ N →
      Hs c M (targetGo sp i cl acc)
        (fun r => r.val M = acc.val M + bsum s i (cl.map fun cc => cc.value.val M))
  | [], _, acc, _ => hs_pure (by simp [bsum])
  | cc :: cl, i, acc, hN => by
    simp only [List.length_cons] at hN
    show Hs c M (mulAdd .E (ec (sp + i)) cc.value acc >>= fun a => targetGo sp (i + 1) cl a) _
    refine hs_bind (hs_mulAdd _ _ _ _) fun a ha =>
      hs_mono (targetGo_spec hs cl (i + 1) a (by (clear * - i cl N hN; omega))) fun r hr => ?_
    rw [hr, ha, List.map_cons, bsum, Cell.val_E, hs i (by (clear * - i N cl hN; omega))]
    ring

theorem targetG_spec {cl : List CClaim} {sp : Nat} {z : Cell} {p : Ptr} (h : SegsHold c M p (targetG cl sp z p).2)
    (hz : z.val M = 0) (s : FE) (hs : ∀ i < cl.length, M.e (sp + i) = s ^ i) :
    (targetG cl sp z p).1.val M = Lvm.dot (powers s cl.length) (cl.map fun cc => (cc.val M).2.value) := by
  have e := targetGo_spec (c := c) hs cl 0 z (by (clear * - cl; omega)) p h
  rw [show (targetG cl sp z p).1 = (targetGo sp 0 cl z p).1 from rfl, e, hz, zero_add]
  have hl : cl.length = (cl.map fun cc => (cc.val M).2.value).length := by simp
  rw [hl, dot_powers_bsum]
  exact congrArg (bsum s 0) (List.map_congr_left fun cc _ => (cval_value cc).symm)

end Lvm.Har
end
-- ===== end of `LvmQAsmArith2WhirBasis0` =====

-- ===== merged from `LvmQAsmArith2WhirBasis1` (GOLF module merge: `LvmQAsmArith2WhirBasis1.lean` is now a stub importing `LvmQAsmArith2WhirBasis`) =====
section
-- New for lvm (HAR-WH): the claim batching of a stacked opening, part 2: the ring-switching leaf
-- `ringWeight pt x cs` with the coefficients given as cells (QA2's `ringWeightG` with the 64
-- coefficients copied instead of computed from the challenges; its proof adapted from
-- `LvmQRingWeight.ringWeight_eq`).

/-!
# Claim batching, part 2: the ring leaf

`ringLeaf vc pt cs xb z`: copies of the point cells `pt` (contiguous), QA2's factor tables
`fChunks` (`66·vc` rows) over the point and the coordinates `x_n` in the `E` cells `xb + n`
(`n < vc`, chunks `binDec 64 vc 0`: the binary digits of `vc`), copies of the 64 coefficient cells,
QA2's products `pChunks` (`64·vc` rows), the sum of the 64 products (65 rows).
`ringLeaf_spec`: the cell is `F`'s `ringWeight (vs M pt) ys (vs M cs)` for `ys = x.take vc`.
-/

set_option autoImplicit false

namespace Lvm.Har

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Loop.QRing

variable {c : Ctx} {M : Mem}

/-- Copies of the cells at consecutive `E` cells from the pointer. -/
def copyN : List Cell → BM Unit
  | [] => pure ()
  | a :: cs => do
    let _ ← lin .E 0 0 a a
    copyN cs

theorem linE_adv (k k' : FK) (a b : Cell) (p : Ptr) : p.adv (lin .E k k' a b p).2 = ⟨p.k, p.e + 1⟩ := by
  simp [lin, rowRes, Ptr.adv, segsW, Seg.w, Row.w, Row.writes]

theorem copyN_adv : ∀ (cs : List Cell) (p : Ptr), p.adv (copyN cs p).2 = ⟨p.k, p.e + cs.length⟩
  | [], p => by simp [copyN, pure_apply]
  | a :: cs, p => by
    simp only [copyN]
    rw [bind_adv_eq rfl (linE_adv _ _ _ _ _), copyN_adv cs, List.length_cons]
    simp only [Ptr.mk.injEq, true_and]
    (clear * - p cs; omega)

theorem copyN_spec : ∀ (cs : List Cell) (p : Ptr), SegsHold c M p (copyN cs p).2 →
    ∀ k < cs.length, M.e (p.e + k) = (cs.getD k default).val M
  | [], _, _, k, hk => by simp at hk
  | a :: cs, p, h, k, hk => by
    simp only [copyN] at h
    rw [hold_bind_eq rfl (linE_adv _ _ _ _ _)] at h
    obtain ⟨h1, h2⟩ := h
    rcases k with _ | k
    · have e := lin_spec h1
      simp only [lin, rowRes, Ptr.at, Cell.val_E, ofK_zero, zero_mul, add_zero] at e
      simpa using e
    · have e := copyN_spec cs ⟨p.k, p.e + 1⟩ h2 k (by simpa using hk)
      simp only at e
      rw [show p.e + (k + 1) = p.e + 1 + k by ring, e]
      simp

/-- The binary digits of `n` from weight `2^k` (at most `fuel` of them), as exponents. -/
def binDec : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | f + 1, n, k => if n = 0 then [] else (if n % 2 = 1 then [k] else []) ++ binDec f (n / 2) (k + 1)

/-- QA2's `ringWeightG` with the 64 coefficients copied from the cells `cs`. -/
def ringWeightC (bs : List Nat) (cs : List Cell) (r0 rp0 z : Nat) : BM Nat := do
  let Fs ← fChunks r0 rp0 0 bs
  copyN cs
  pChunks z bs Fs
  let p ← getPtr
  let q ← copy (ec z)
  let _ ← linL [6] 1 0 (eA (p.e - 64) [1]) (eA q.n [1])
  pure (q.n + 64)

/-- **The ring leaf**: `ringWeight pt x cs` over the first `vc` coordinates `x_n = M.e (xb + n)`. -/
def ringLeaf (vc : Nat) (pt cs : List Cell) (xb z : Nat) : BM Cell := do
  let p ← getPtr
  copyN pt
  let w ← ringWeightC (binDec 64 vc 0) cs p.e xb z
  pure (ec w)

theorem getD_map_val (l : List Cell) {n : Nat} (hn : n < l.length) :
    (vs M l).getD n 0 = (l.getD n default).val M := by
  simp [vs, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn]

theorem ringWeightC_spec {bs : List Nat} {cs : List Cell} {r0 rp0 z : Nat} {R R' : Nat → FE}
    (hcs : cs.length = 64) (hz : M.e z = 0)
    (hrv : ∀ n < sz bs, M.e (r0 + n) = R n) (hrpv : ∀ n < sz bs, M.e (rp0 + n) = R' n)
    {p : Ptr} (h : SegsHold c M p (ringWeightC bs cs r0 rp0 z p).2) :
    M.e (ringWeightC bs cs r0 rp0 z p).1 = ∑ i ∈ Finset.range 64,
      (cs.getD i default).val M * ∏ n ∈ Finset.range (sz bs), wf (R n) (R' n) i := by
  have hout : (ringWeightC bs cs r0 rp0 z p).1 = p.e + 130 * sz bs + 128 := by
    simp only [ringWeightC]
    rw [bind_fst_eq rfl (fChunks_adv _ _ _ _ _), bind_fst_eq rfl (copyN_adv _ _),
      bind_fst_eq rfl (pChunks_adv _ _ _ _), bind_fst_eq (getPtr_out _) (getPtr_adv _),
      bind_fst_eq (copy_out _ _) (copyE_adv _ _), bind_fst_eq rfl (linL_adv _ _ _ _ _ _), pure_apply]
    simp only [ec, Ptr.at, hcs]
    ring
  rw [hout]
  simp only [ringWeightC] at h
  rw [hold_bind_eq rfl (fChunks_adv _ _ _ _ _)] at h
  obtain ⟨hf, h⟩ := h
  rw [hold_bind_eq rfl (copyN_adv _ _)] at h
  obtain ⟨hc, h⟩ := h
  rw [hold_bind_eq rfl (pChunks_adv _ _ _ _)] at h
  obtain ⟨hp, h⟩ := h
  rw [hcs] at hp
  rw [hold_bind_eq (getPtr_out _) (getPtr_adv _)] at h
  obtain ⟨-, h⟩ := h
  rw [hold_bind_eq (copy_out _ _) (copyE_adv _ _)] at h
  obtain ⟨hq, h⟩ := h
  rw [hold_bind_eq rfl (linL_adv' [6] 64 rfl _ _ _ _ _)] at h
  obtain ⟨hH, -⟩ := h
  have hF := fChunks_spec (R := R) (R' := R') bs 0 p (by simpa using hrv) (by simpa using hrpv) hf
  have hC := copyN_spec cs _ hc
  simp only [hcs] at hC
  have hP := pChunks_spec hz bs _ 0 ⟨p.k, p.e + 66 * sz bs + 64⟩
    (fun k => (cs.getD k default).val M) (by show 64 ≤ p.e + 66 * sz bs + 64; (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - p bs; omega)))
    (fun k hk => by
      rw [← hC k hk]
      show M.e (p.e + 66 * sz bs + 64 - 64 + k) = M.e (p.e + 66 * sz bs + k)
      rw [show p.e + 66 * sz bs + 64 - 64 + k = p.e + 66 * sz bs + k by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - p bs k; omega))]) hF hp
  simp only [Nat.zero_add] at hP
  have h0 := (copyE_spec hq).2
  simp only [ec, Ptr.at, hcs] at h0 hH
  have hacc : ∀ k < 64, M.e (p.e + 66 * sz bs + 64 + 64 * sz bs + 1 + k) =
      ∑ j ∈ Finset.range (k + 1), (cs.getD j default).val M * ∏ n ∈ Finset.range (sz bs), wf (R n) (R' n) j := by
    intro k hk
    induction k with
    | zero =>
      have e := linL_spec hH (jf := 0) (by simp)
      simp only [Mem.rd, Addr.at, unflat_one (show 0 < 2 ^ 6 by norm_num), Loop.dot, Nat.add_zero,
        Nat.mul_zero, h0, hz, mul_zero, ofK_zero, ofK_one, one_mul, add_zero] at e
      rw [e, zero_add, Finset.sum_range_one]
      exact hP 0 hk
    | succ k ih =>
      have e := linL_spec hH (jf := k + 1) (by simpa using hk)
      simp only [Mem.rd, Addr.at, unflat_one (show k + 1 < 2 ^ 6 by simpa using hk), Loop.dot,
        Nat.add_zero, ofK_zero, ofK_one, one_mul, Nat.one_mul, add_zero] at e
      rw [e, Finset.sum_range_succ, ← ih (by (clear * - hk; omega)), ← hP (k + 1) hk, add_comm]
      congr 2
      (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)
  rw [show p.e + 130 * sz bs + 128 = p.e + 66 * sz bs + 64 + 64 * sz bs + 1 + 63 by ring,
    hacc 63 (by norm_num)]

/-- **The ring leaf**: `F`'s `ringWeight (vs M pt) ys (vs M cs)` for `ys` the first `vc`
coordinates (`ys_n = M.e (xb + n)`). -/
theorem ringLeaf_spec {vc xb z : Nat} {pt cs : List Cell} (hz : M.e z = 0) (hpt : pt.length = vc)
    (hcs : cs.length = 64) (hbs : sz (binDec 64 vc 0) = vc) (ys : List FE) (hys : ys.length = vc)
    (hy : ∀ n < vc, ys.getD n 0 = M.e (xb + n)) :
    Hs c M (ringLeaf vc pt cs xb z) (fun r => r.val M = ringWeight (vs M pt) ys (vs M cs)) := by
  intro p h
  simp only [ringLeaf] at h ⊢
  rw [hold_bind_eq (getPtr_out _) (getPtr_adv _)] at h
  obtain ⟨-, h⟩ := h
  rw [hold_bind_eq rfl (copyN_adv _ _)] at h
  obtain ⟨hc, h⟩ := h
  rw [hold_bind_eq rfl rfl] at h
  obtain ⟨hw, -⟩ := h
  rw [bind_fst_eq (getPtr_out _) (getPtr_adv _), bind_fst_eq rfl (copyN_adv _ _), bind_apply]
  simp only [pure_apply, Cell.val_E]
  have hC := copyN_spec pt _ hc
  rw [ringWeightC_spec (R := fun n => (vs M pt).getD n 0) (R' := fun n => ys.getD n 0) hcs hz
    (fun n hn => by rw [hC n (by (clear * - hpt hbs hys hn; omega)), getD_map_val pt (by (clear * - hpt hbs hys hn; omega))])
    (fun n hn => (hy n (by (clear * - hbs hys hn; omega))).symm) hw]
  have hl : (vs M pt).length = ys.length := by simp [vs, hpt, hys]
  rw [ringWeight_sum _ _ _ hl, hbs]
  have hl2 : (vs M cs).length = 64 := by simp [vs, hcs]
  have hl3 : (vs M pt).length = vc := by simp [vs, hpt]
  rw [hl2, hl3]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [getD_map_val cs (by rw [hcs]; exact Finset.mem_range.mp hi)]

end Lvm.Har
end
-- ===== end of `LvmQAsmArith2WhirBasis1` =====

/-!
# Claim batching, part 3: the basis

Every claim becomes trie terms (`TC`, `LvmQAsmArith2WhirBasis0`) of value
`scale · Π_{i ∈ [k, ν)} f(bit_i, x_i) · leaf`:

* a point claim `(blk, z)`: one term, scale `s^i`; the bits are `eqAbove`'s selector bits on
  `[vc, ν)` and, below `vc`, the maximal suffix of `z` made of the constant cells `z` (bit 0) and
  `o` (bit 1) (`ncPre`, `bitP`); the leaf is the memoised chain `Π_{i<k} (1 + z_i + x_i)`
  (`chainG`: table claims share their point, so their chains are memo hits);
* a ring claim `(blk, pt, cs)`: one term, the selector bits on `[vc, ν)`, the leaf
  `ringWeight pt (x.take vc) cs` (`ringLeaf`);
* a sum claim `(nu, parts)`: one term per part, scale `s^i · c_j` (one row), bits 0 on `[nu, ν)`
  then the part's as for a point claim.

`partW_eq` is the algebra (`eqAbove`, `eqEval` as products of the factors `f(bit, x_i)`); the
terms' sum is `F`'s `dot (powers s n) (claims.map (·.onStack.1 x))` (`claimTerms_spec`,
`basisG_spec`). **Rows** (`E·E` `mulAdd` unless noted): `targetG` 1 per claim; `basisG`: per term
1 (leaf) + 1 per sum part (scale); per new chain prefix 2 (`E lin` + `mulAdd`); per one-child trie
node 1, per two-child node 2 (`E lin` + `mulAdd`); per ring claim `vc` + 64 copies (`E lin`),
`130·vc + 1` loop rows + 65 (QA2's `fChunks`/`pChunks`, 64-sum).
-/

set_option autoImplicit false

namespace Lvm.Har

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Loop.QRing

variable {c : Ctx} {M : Mem}

/-! ## Keys -/

/-- The length of `l` without its maximal suffix of constant cells (`z` or `o`). -/
def ncPre (z o : Cell) : List Cell → Nat
  | [] => 0
  | a :: l => if ncPre z o l = 0 ∧ (a = z ∨ a = o) then 0 else ncPre z o l + 1

theorem ncPre_le (z o : Cell) : ∀ l : List Cell, ncPre z o l ≤ l.length
  | [] => le_rfl
  | a :: l => by
    have := ncPre_le z o l
    simp only [ncPre, List.length_cons]
    split_ifs <;> omega

theorem ncPre_const (z o : Cell) : ∀ (l : List Cell) (i : Nat), ncPre z o l ≤ i → i < l.length →
    l.getD i default = z ∨ l.getD i default = o
  | [], _, _, hi => by simp at hi
  | a :: l, i, hk, hi => by
    simp only [ncPre] at hk
    split_ifs at hk with h
    · rcases i with _ | i
      · simpa using h.2
      · simpa using ncPre_const z o l i (by (clear * - h; omega)) (by simpa using hi)
    · rcases i with _ | i
      · (clear * - hk; omega)
      · simpa using ncPre_const z o l i (by (clear * - hk; omega)) (by simpa using hi)

/-- Bit `i` of the selector above a block (`eqAbove`'s `selectorPoint`). -/
def selbit (blk : Placement) (i : Nat) : Bool :=
  (blk.index >>> blk.variableCount >>> (i - blk.variableCount)) % 2 == 1

/-- The bit of coordinate `i` of a part of a claim on `nu` variables: 0 above `nu`, the selector
on `[vc, nu)`, the constant cell below. -/
def bitP (z o : Cell) (nu : Nat) (blk : Placement) (zl : List Cell) (i : Nat) : Bool :=
  if nu ≤ i then false else if blk.variableCount ≤ i then selbit blk i else zl.getD i default == o

/-- The key of the coordinates `[k, n)`, the top one first. -/
def keyOf (bit : Nat → Bool) : Nat → Nat → List Bool
  | 0, _ => []
  | n + 1, k => if n < k then [] else bit n :: keyOf bit n k

theorem kprod_keyOf (X : Nat → FE) (bit : Nat → Bool) (k : Nat) :
    ∀ n, kprod X n (keyOf bit n k) = ∏ i ∈ Finset.Ico k n, fb (bit i) (X i)
  | 0 => by simp [keyOf, kprod]
  | n + 1 => by
    simp only [keyOf]
    split_ifs with h
    · rw [Finset.Ico_eq_empty_of_le (by (clear * - n k h; omega)), Finset.prod_empty]; rfl
    · rw [kprod, kprod_keyOf X bit k n, Finset.prod_Ico_succ_top (by (clear * - k n h; omega))]
      ring

/-! ## The algebra -/

theorem eOfNat_zero : eOfNat 0 = 0 := rfl
theorem eOfNat_one : eOfNat 1 = 1 := rfl

theorem eOfNat_bit (b : Nat) (y : FE) : 1 + eOfNat (b % 2) + y = fb (b % 2 == 1) y := by
  rcases Nat.mod_two_eq_zero_or_one b with h | h <;> rw [h]
  · simp [fb, eOfNat_zero]
  · simp only [eOfNat_one, fb, beq_self_eq_true, if_true]
    rw [CharTwo.add_self_eq_zero, zero_add]

theorem getD_take' {α : Type} (l : List α) (d : α) {i m : Nat} (hi : i < m) :
    (l.take m).getD i d = l.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_take, hi]

/-- **`eqAbove` as a product** of the factors `f(bit_i, y_i)` over `[vc, |ys|)`. -/
theorem eqAbove_prod (blk : Placement) (ys : List FE) (Y : Nat → FE) (hv : blk.variableCount ≤ ys.length)
    (hy : ∀ i < ys.length, ys.getD i 0 = Y i) :
    blk.eqAbove ys = ∏ i ∈ Finset.Ico blk.variableCount ys.length, fb (selbit blk i) (Y i) := by
  rw [Placement.eqAbove, eqEval_prod _ _ (by simp [selectorPoint]), Finset.prod_Ico_eq_prod_range]
  simp only [selectorPoint, List.length_map, List.length_range]
  refine Finset.prod_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj', Option.map_some,
    Option.getD_some, List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD,
    hy _ (by (clear * - hv hj'; omega)), eOfNat_bit, selbit, Nat.add_sub_cancel_left]

/-- The point `x` as a list. -/
def xsOf (M : Mem) (ν xb : Nat) : List FE := (List.range ν).map fun i => M.e (xb + i)

theorem xs_length (ν xb : Nat) : (xsOf M ν xb).length = ν := by simp [xsOf]

theorem xs_getD {ν xb i : Nat} (hi : i < ν) : (xsOf M ν xb).getD i 0 = M.e (xb + i) := by
  simp [xsOf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]

/-- The selector-and-point part of a part's weight on `nu` variables. -/
def partW (M : Mem) (ν xb nu : Nat) (blk : Placement) (zl : List Cell) : FE :=
  blk.eqAbove ((xsOf M ν xb).take nu) * eqEval (vs M zl) (((xsOf M ν xb).take nu).take blk.variableCount)

/-- The zero selector bits above `nu`. -/
def e0f (M : Mem) (ν xb nu : Nat) : FE := ∏ i ∈ Finset.Ico nu ν, (1 + M.e (xb + i))

theorem bitP_hi {z o : Cell} {nu : Nat} {blk : Placement} {zl : List Cell} {i : Nat} (h : nu ≤ i) :
    bitP z o nu blk zl i = false := by simp [bitP, h]

theorem bitP_mid {z o : Cell} {nu : Nat} {blk : Placement} {zl : List Cell} {i : Nat} (h : ¬ nu ≤ i)
    (h' : blk.variableCount ≤ i) : bitP z o nu blk zl i = selbit blk i := by simp [bitP, h, h']

theorem bitP_lo {z o : Cell} {nu : Nat} {blk : Placement} {zl : List Cell} {i : Nat} (h : ¬ nu ≤ i)
    (h' : ¬ blk.variableCount ≤ i) : bitP z o nu blk zl i = (zl.getD i default == o) := by
  simp [bitP, h, h']

/-- **A part's weight as a product**: the key's factors on `[k, ν)` times the chain below `k`. -/
theorem partW_eq {ν xb nu : Nat} {z o : Cell} {blk : Placement} {zl : List Cell}
    (hz : z.val M = 0) (ho : o.val M = 1)
    (hzl : zl.length = blk.variableCount) (hvc : blk.variableCount ≤ nu) (hnu : nu ≤ ν) :
    (∏ i ∈ Finset.Ico (ncPre z o zl) ν, fb (bitP z o nu blk zl i) (M.e (xb + i))) *
        cv M (fun i => M.e (xb + i)) zl (ncPre z o zl) = e0f M ν xb nu * partW M ν xb nu blk zl := by
  have hk : ncPre z o zl ≤ blk.variableCount := hzl ▸ ncPre_le z o zl
  have hys : ((xsOf M ν xb).take nu).length = nu := by rw [List.length_take, xs_length]; (clear * - hnu; omega)
  have e1 : ∏ i ∈ Finset.Ico nu ν, fb (bitP z o nu blk zl i) (M.e (xb + i)) = e0f M ν xb nu :=
    Finset.prod_congr rfl fun i hi => by
      rw [bitP_hi (Finset.mem_Ico.mp hi).1]; rfl
  have e2 : ∏ i ∈ Finset.Ico blk.variableCount nu, fb (bitP z o nu blk zl i) (M.e (xb + i)) =
      blk.eqAbove ((xsOf M ν xb).take nu) := by
    rw [eqAbove_prod blk _ (fun i => M.e (xb + i)) (by rw [hys]; exact hvc) (fun i hi => by
      rw [hys] at hi; rw [getD_take' _ _ hi, xs_getD (by (clear * - hnu hys hi; omega))]), hys]
    refine Finset.prod_congr rfl fun i hi => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hi
    rw [bitP_mid (by (clear * - hys h2; omega)) h1]
  have hZ : ∀ i < blk.variableCount, (vs M zl).getD i 0 = (zl.getD i default).val M := fun i hi =>
    getD_map_val zl (by (clear * - hzl hi; omega))
  have e3 : eqEval (vs M zl) (((xsOf M ν xb).take nu).take blk.variableCount) =
      cv M (fun i => M.e (xb + i)) zl (ncPre z o zl) *
        ∏ i ∈ Finset.Ico (ncPre z o zl) blk.variableCount, fb (bitP z o nu blk zl i) (M.e (xb + i)) := by
    rw [eqEval_prod _ _ (by simp [vs, xs_length, hzl]; (clear * - hvc hnu hys; omega))]
    have hl : (vs M zl).length = blk.variableCount := by simp [vs, hzl]
    rw [hl, cv, ← Finset.prod_range_mul_prod_Ico _ hk]
    congr 1
    · refine Finset.prod_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      rw [hZ i (by (clear * - hk hl hi'; omega)), getD_take' _ _ (by (clear * - hk hl hi'; omega)), getD_take' _ _ (by (clear * - hvc hk hys hl hi'; omega)), xs_getD (by (clear * - hvc hnu hk hys hl hi'; omega))]
    · refine Finset.prod_congr rfl fun i hi => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hi
      rw [hZ i h2, getD_take' _ _ h2, getD_take' _ _ (by (clear * - hvc hys hl h2; omega)), xs_getD (by (clear * - hvc hnu hys hl h2; omega)),
        bitP_lo (by (clear * - hvc hys hl h2; omega)) (by (clear * - hl h2; omega))]
      rcases ncPre_const z o zl i h1 (by (clear * - hzl hl h2; omega)) with hc | hc
      · by_cases ho' : zl.getD i default = o
        · rw [ho', ho, beq_self_eq_true, fb, if_pos rfl, CharTwo.add_self_eq_zero, zero_add]
        · have hb : (zl.getD i default == o) = false := by simpa using ho'
          rw [hb, hc, hz, fb, if_neg (by simp), add_zero]
      · rw [hc, ho, beq_self_eq_true, fb, if_pos rfl, CharTwo.add_self_eq_zero, zero_add]
  rw [partW, e3, ← e2, ← e1, ← Finset.prod_Ico_consecutive _ hk (le_trans hvc hnu),
    ← Finset.prod_Ico_consecutive _ hvc hnu]
  ring

/-! ## Terms of the claims -/

/-- The term of a part (a point claim, or a part of a sum claim on `nu` variables). -/
def partTerm (ν xb : Nat) (z o sc : Cell) (nu : Nat) (blk : Placement) (zl : List Cell) (memo : Memo) :
    BM (Memo × TC) := do
  let r ← chainG xb z o zl (ncPre z o zl) memo
  pure (r.1, ⟨sc, keyOf (bitP z o nu blk zl) ν (ncPre z o zl), r.2⟩)

/-- The term of a ring claim. -/
def ringTerm (ν xb : Nat) (z sc : Cell) (blk : Placement) (pt cs : List Cell) : BM TC := do
  let lf ← ringLeaf blk.variableCount pt cs xb z.n
  pure ⟨sc, keyOf (selbit blk) ν blk.variableCount, lf⟩

/-- The terms of a sum claim's parts (scale `sc · c_j`). -/
def partsTerms (ν xb : Nat) (z o sc : Cell) (nu : Nat) :
    List (Cell × Placement × List Cell) → Memo → BM (Memo × List TC)
  | [], memo => pure (memo, [])
  | x :: ps, memo => do
    let sc' ← mulAdd .E sc x.1 z
    let r ← partTerm ν xb z o sc' nu x.2.1 x.2.2 memo
    let r' ← partsTerms ν xb z o sc nu ps r.1
    pure (r'.1, r.2 :: r'.2)

/-- The terms of a claim (scale cell `sc`). -/
def oneClaim (ν xb : Nat) (z o sc : Cell) (cc : CClaim) (memo : Memo) : BM (Memo × List TC) :=
  match cc.cw with
  | .point blk zl => do
    let r ← partTerm ν xb z o sc ν blk zl memo
    pure (r.1, [r.2])
  | .ring blk pt cs => do
    let t ← ringTerm ν xb z sc blk pt cs
    pure (memo, [t])
  | .sum nu parts => partsTerms ν xb z o sc nu parts memo

/-- The terms of the claims from index `i` (scale cells `sp + i`). -/
def claimTerms (ν xb : Nat) (z o : Cell) (sp : Nat) : Nat → List CClaim → Memo → BM (Memo × List TC)
  | _, [], memo => pure (memo, [])
  | i, cc :: cl, memo => do
    let r ← oneClaim ν xb z o (ec (sp + i)) cc memo
    let r' ← claimTerms ν xb z o sp (i + 1) cl r.1
    pure (r'.1, r.2 ++ r'.2)

/-- Static well-formedness of one claim. -/
def WF1 (ν : Nat) (cc : CClaim) : Bool :=
  match cc.cw with
  | .point blk zl => decide (blk.variableCount ≤ ν) && decide (zl.length = blk.variableCount)
  | .ring blk pt cs => decide (blk.variableCount ≤ ν) && decide (pt.length = blk.variableCount) &&
      decide (cs.length = 64) && decide (sz (binDec 64 blk.variableCount 0) = blk.variableCount)
  | .sum nu parts => decide (nu ≤ ν) &&
      parts.all fun x => decide (x.2.1.variableCount ≤ nu) && decide (x.2.2.length = x.2.1.variableCount)

/-- Static well-formedness of the claims for a stack of `ν` variables (cheap to decide on ≈ 3 k claims). -/
def ClaimsWF (ν : Nat) (cl : List CClaim) : Bool := cl.all (WF1 ν)

/-- The batched weight `Σ_i s^i · onStack_i(x)` at the point in the `E` cells `xb + i`, `i < ν`. -/
def basisG (ν : Nat) (cl : List CClaim) (sp xb : Nat) (z o _g : Cell) : BM Cell := do
  let r ← claimTerms ν xb z o sp 0 cl []
  trieG xb z ν r.2

/-! ## Specs -/

section
variable {ν xb : Nat} {z o : Cell}

theorem partTerm_spec (hz : z.val M = 0) (ho : o.val M = 1) {sc : Cell} {nu : Nat} {blk : Placement}
    {zl : List Cell} {memo : Memo} (hm : MemoOk M (fun i => M.e (xb + i)) memo)
    (hzl : zl.length = blk.variableCount) (hvc : blk.variableCount ≤ nu) (hnu : nu ≤ ν) :
    Hs c M (partTerm ν xb z o sc nu blk zl memo) (fun r => MemoOk M (fun i => M.e (xb + i)) r.1 ∧
      tval M (fun i => M.e (xb + i)) ν r.2 = sc.val M * (e0f M ν xb nu * partW M ν xb nu blk zl)) :=
  hs_bind (chainG_spec hz ho _ memo (ncPre_le z o zl) hm) fun r ⟨hm', hv⟩ => hs_pure ⟨hm', by
    rw [tval, kprod_keyOf, hv, ← partW_eq hz ho hzl hvc hnu]
    ring⟩

theorem zval_e (hz : z.val M = 0) (hzE : z.ty = .E) : M.e z.n = 0 := by
  rw [← hz]; rcases z with ⟨ty, n⟩; cases hzE; rfl

theorem ringTerm_spec (hz : z.val M = 0) (hzE : z.ty = .E) {sc : Cell} {blk : Placement} {pt cs : List Cell}
    (hvc : blk.variableCount ≤ ν) (hpt : pt.length = blk.variableCount) (hcs : cs.length = 64)
    (hbs : sz (binDec 64 blk.variableCount 0) = blk.variableCount) :
    Hs c M (ringTerm ν xb z sc blk pt cs) (fun t => tval M (fun i => M.e (xb + i)) ν t =
      sc.val M * (blk.eqAbove (xsOf M ν xb) *
        ringWeight (vs M pt) ((xsOf M ν xb).take blk.variableCount) (vs M cs))) :=
  hs_bind (ringLeaf_spec (zval_e hz hzE) hpt hcs hbs ((xsOf M ν xb).take blk.variableCount)
    (by rw [List.length_take, xs_length]; (clear * - hvc hpt hbs; omega))
    (fun n hn => by rw [getD_take' _ _ hn, xs_getD (by (clear * - hvc hpt hbs hn; omega))])) fun lf hlf => hs_pure (by
    rw [tval, kprod_keyOf, hlf, eqAbove_prod blk _ (fun i => M.e (xb + i)) (by rw [xs_length]; exact hvc)
      (fun i hi => xs_getD (by rwa [xs_length] at hi)), xs_length]
    ring)

theorem partsTerms_spec (hz : z.val M = 0) (ho : o.val M = 1) {sc : Cell} {nu : Nat} (hnu : nu ≤ ν) :
    ∀ (ps : List (Cell × Placement × List Cell)) (memo : Memo),
      (ps.all fun x => decide (x.2.1.variableCount ≤ nu) && decide (x.2.2.length = x.2.1.variableCount)) = true →
      MemoOk M (fun i => M.e (xb + i)) memo →
      Hs c M (partsTerms ν xb z o sc nu ps memo) (fun r => MemoOk M (fun i => M.e (xb + i)) r.1 ∧
        (r.2.map (tval M (fun i => M.e (xb + i)) ν)).sum =
          sc.val M * (e0f M ν xb nu * (ps.map fun x => x.1.val M * partW M ν xb nu x.2.1 x.2.2).sum))
  | [], memo, _, hm => hs_pure ⟨hm, by simp⟩
  | x :: ps, memo, hwf, hm => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hwf
    obtain ⟨⟨h1, h2⟩, hrest⟩ := hwf
    show Hs c M (mulAdd .E sc x.1 z >>= fun sc' => partTerm ν xb z o sc' nu x.2.1 x.2.2 memo >>= fun r =>
      partsTerms ν xb z o sc nu ps r.1 >>= fun r' => pure (r'.1, r.2 :: r'.2)) _
    refine hs_bind (hs_mulAdd _ _ _ _) fun sc' hsc => hs_bind (partTerm_spec hz ho hm h2 h1 hnu)
      fun r ⟨hm', hv⟩ => hs_bind (partsTerms_spec hz ho hnu ps r.1 hrest hm') fun r' ⟨hm'', hv'⟩ =>
        hs_pure ⟨hm'', ?_⟩
    rw [List.map_cons, List.sum_cons, hv, hv', hsc, hz, List.map_cons, List.sum_cons]
    ring

theorem sumE_eq (l : List FE) : sumE l = l.sum := by
  rw [sumE, foldl_add_id, zero_add]

/-- A sum claim's weight on the stack. -/
theorem sum_onStack (nu : Nat) (parts : List (Cell × Placement × List Cell)) (com : Com) (v : Cell)
    (xs : List FE) :
    ((⟨com, .sum nu parts, v⟩ : CClaim).val M).2.onStack.1 xs =
      (⟨nu, 0⟩ : Placement).eqAbove xs * (parts.map fun x => x.1.val M *
        (x.2.1.eqAbove (xs.take nu) * eqEval (vs M x.2.2) ((xs.take nu).take x.2.1.variableCount))).sum := by
  simp only [CClaim.val, sumClaim, BlockClaim.onStack, sumE_eq, List.map_map]
  refine congrArg (_ * ·) (congrArg List.sum (List.map_congr_left fun x _ => ?_))
  rcases x with ⟨k, blk, zl⟩
  simp only [Function.comp_apply]
  ring

theorem oneClaim_spec (hz : z.val M = 0) (ho : o.val M = 1) (hzE : z.ty = .E) {sc : Cell} {cc : CClaim}
    {memo : Memo} (hwf : WF1 ν cc = true) (hm : MemoOk M (fun i => M.e (xb + i)) memo) :
    Hs c M (oneClaim ν xb z o sc cc memo) (fun r => MemoOk M (fun i => M.e (xb + i)) r.1 ∧
      (r.2.map (tval M (fun i => M.e (xb + i)) ν)).sum = sc.val M * (cc.val M).2.onStack.1 (xsOf M ν xb)) := by
  rcases cc with ⟨com, cw, v⟩
  cases cw with
  | point blk zl =>
    simp only [WF1, Bool.and_eq_true, decide_eq_true_eq] at hwf
    show Hs c M (partTerm ν xb z o sc ν blk zl memo >>= fun r => pure (r.1, [r.2])) _
    refine hs_bind (partTerm_spec hz ho hm hwf.2 hwf.1 le_rfl) fun r ⟨hm', hv⟩ => hs_pure ⟨hm', ?_⟩
    rw [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hv, e0f, partW, Finset.Ico_self,
      Finset.prod_empty, List.take_of_length_le (by rw [xs_length])]
    show _ = sc.val M * (blk.eqAbove (xsOf M ν xb) * eqEval (vs M zl) ((xsOf M ν xb).take blk.variableCount))
    ring
  | ring blk pt cs =>
    simp only [WF1, Bool.and_eq_true, decide_eq_true_eq] at hwf
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hwf
    show Hs c M (ringTerm ν xb z sc blk pt cs >>= fun t => pure (memo, [t])) _
    refine hs_bind (ringTerm_spec hz hzE h1 h2 h3 h4) fun t ht => hs_pure ⟨hm, ?_⟩
    rw [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ht]
    rfl
  | sum nu parts =>
    simp only [WF1, Bool.and_eq_true, decide_eq_true_eq] at hwf
    show Hs c M (partsTerms ν xb z o sc nu parts memo) _
    refine hs_mono (partsTerms_spec hz ho hwf.1 parts memo hwf.2 hm) fun r ⟨hm', hv⟩ => ⟨hm', ?_⟩
    rw [hv, sum_onStack, eqAbove_prod ⟨nu, 0⟩ _ (fun i => M.e (xb + i)) (by rw [xs_length]; exact hwf.1)
      (fun i hi => xs_getD (by rwa [xs_length] at hi)), xs_length]
    have e0 : ∏ i ∈ Finset.Ico nu ν, fb (selbit ⟨nu, 0⟩ i) (M.e (xb + i)) = e0f M ν xb nu :=
      Finset.prod_congr rfl fun i _ => by simp [selbit, fb]
    rw [e0]
    exact congrArg (_ * ·) (congrArg (_ * ·) (congrArg List.sum (List.map_congr_left fun x _ => rfl)))

theorem claimTerms_spec (hz : z.val M = 0) (ho : o.val M = 1) (hzE : z.ty = .E) {sp N : Nat} {s : FE}
    (hs : ∀ j < N, M.e (sp + j) = s ^ j) :
    ∀ (cl : List CClaim) (i : Nat) (memo : Memo), cl.all (WF1 ν) = true →
      MemoOk M (fun i => M.e (xb + i)) memo → i + cl.length ≤ N →
      Hs c M (claimTerms ν xb z o sp i cl memo) (fun r => MemoOk M (fun i => M.e (xb + i)) r.1 ∧
        (r.2.map (tval M (fun i => M.e (xb + i)) ν)).sum =
          bsum s i (cl.map fun cc => (cc.val M).2.onStack.1 (xsOf M ν xb)))
  | [], _, memo, _, hm, _ => hs_pure ⟨hm, by simp [bsum]⟩
  | cc :: cl, i, memo, hwf, hm, hN => by
    simp only [List.all_cons, Bool.and_eq_true] at hwf
    simp only [List.length_cons] at hN
    show Hs c M (oneClaim ν xb z o (ec (sp + i)) cc memo >>= fun r =>
      claimTerms ν xb z o sp (i + 1) cl r.1 >>= fun r' => pure (r'.1, r.2 ++ r'.2)) _
    refine hs_bind (oneClaim_spec hz ho hzE hwf.1 hm) fun r ⟨hm', hv⟩ =>
      hs_bind (claimTerms_spec hz ho hzE hs cl (i + 1) r.1 hwf.2 hm' (by (clear * - hN; omega))) fun r' ⟨hm'', hv'⟩ =>
        hs_pure ⟨hm'', ?_⟩
    rw [List.map_append, List.sum_append, hv, hv', List.map_cons, bsum, Cell.val_E, hs i (by (clear * - hN; omega))]

end

/-- **The batched basis**: the cell is `F`'s `dot (powers s n) (claims.map (·.onStack.1 x))`. -/
theorem basisG_spec {ν : Nat} {cl : List CClaim} {sp xb : Nat} {z o g : Cell} {p : Ptr}
    (h : SegsHold c M p (basisG ν cl sp xb z o g p).2) (hwf : ClaimsWF ν cl = true)
    (hz : z.val M = 0) (ho : o.val M = 1) (hzE : z.ty = .E) (_hoE : o.ty = .E) (_hg : g.ty = .K) (s : FE) (hs : ∀ i < cl.length, M.e (sp + i) = s ^ i) :
    (basisG ν cl sp xb z o g p).1.val M =
      Lvm.dot (powers s cl.length) (cl.map fun cc => (cc.val M).2.onStack.1 ((List.range ν).map fun i => M.e (xb + i))) := by
  have key := hs_bind (claimTerms_spec (c := c) (ν := ν) (xb := xb) hz ho hzE hs cl 0 [] hwf
    (fun _ he => by simp at he) (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - cl; omega)))) fun r ⟨_, hv⟩ =>
      hs_mono (trieG_spec (c := c) (xb := xb) hz ν r.2) fun w hw => hw.trans hv
  have e := key p h
  rw [show (basisG ν cl sp xb z o g p).1 = ((claimTerms ν xb z o sp 0 cl [] >>= fun r => trieG xb z ν r.2) p).1
    from rfl, e]
  show _ = Lvm.dot (powers s cl.length) (cl.map fun cc => (cc.val M).2.onStack.1 (xsOf M ν xb))
  have hl : cl.length = (cl.map fun cc => (cc.val M).2.onStack.1 (xsOf M ν xb)).length := by simp
  rw [hl, dot_powers_bsum]

end Lvm.Har

end ScopeLvmQAsmArith2WhirBasis

section ScopeLvmQAsmArith2WhirL
-- New for lvm (HAR-WH): the levels of one stacked WHIR opening as one gadget (`levelsG`, the
-- circuit's `whirLevels`) and its static checks (`lvOk`).


/-!
# The levels of a stacked opening

`levelsG C pc zc oc g zk bas Ls i f V q gl` is `F`'s `whirLevels` on the levels `Ls` (level `i` of the
opening, `f` fold challenges before it, first lane `V`, running quadratic `q`, glued claims `gl` as
`(λ, W)` cells): per level the fold rounds (`roundsG`), `λ`, its powers, the fold `eq` table
(reversed at level 0), the row folds and the enforced sum (`foldsG`), the intro polynomial and the
glue, the roots/inverses and the column weight (`colWG`); at the final level the tail rounds, the
residual's evaluation (`mleFold`), the weight `basis + Σ λ_i W_i` (`wsumG`) and the terminal check
under the gate `g`. All fold and tail challenges are the `E` cells `pc + k` (`chLanes`' order).

`lvOk C T Ls i f V` is the static side: message logs, row strides, at level 0 a fold `ℓ ≥ 1` and a
leaf of at most `2^ℓ` words, position chunks covering `t`, coordinate chunks covering `κ`, lanes
below `T`, final `κ ≥ 1`. (At `ℓ = 0` the reversed table is the existing one-cell table, so the
window would not start after the level's zero cells; no shipped level folds 0 variables.)

A level-0 leaf of `w < 2^ℓ` words (the stack's occupied lanes, `Level.row = 8w`) is folded against a
window of the reversed `eq` table followed by `2^ℓ − w` zero cells (`lvPre`), so that the loop keeps
its `2^ℓ` iterations and word `k` meets `eq[w − 1 − k]`, `F`'s `foldRow0` of `w` words.
-/

set_option autoImplicit false

namespace Lvm.Har

open Lvm Lvm.Loop Lvm.Loop.Build

/-- The static configuration of one stacked opening. -/
structure SCfg where
  /-- The WHIR levels. -/
  levels : List Level
  /-- The stack's variables. -/
  nu : Nat
  /-- The first lane: the opening starts at position `8 U`. -/
  U : Nat
  /-- Level `i`'s positions are the `K` cells `pb i + j`. -/
  pb : Nat → Nat
  /-- Level `i`'s position chunks (logs). -/
  pch : Nat → List Nat
  /-- Level `i`'s coordinate chunks for its column weight (logs, `Σ 2^c = κ`). -/
  cch : Nat → List Nat
  /-- The PoW bits per level (PI-GRIND; `0`: no grinding). -/
  g : Nat
  /-- The OOD items after each next cap (JB-L §3; J1: `C_main`). -/
  ood : Bool
  /-- Level `i`'s PoW field: the `K` cell `pw i` holds lane 2 of its PoW challenge's answer below `2^(64−g)`
  (a `BITS` field, `powSpec`). -/
  pw : Nat → Nat

/-- `Σ 2^a`. -/
def pw (as : List Nat) : Nat := (as.map (2 ^ ·)).sum

/-- The PoW check of level `i` (PI-GRIND): lane 2 of the PoW challenge's answer (lane `V2 − 2`) equals
the `BITS` field `pw i` (gated); nothing without grinding. -/
def powG (C : SCfg) (V2 i : Nat) (g : Cell) : BM Unit :=
  if C.g = 0 then pure () else assertEq (kc (V2 - 2)) (kc (C.pw i)) g

/-- **One level up to its column weight**: the fold rounds, `λ` and its powers, the fold `eq` table,
the row folds and the enforced sum, the intro polynomial; with the OOD items (`C.ood`, a next level),
the OOD point (`κ` loads), its answer and intro polynomial, `λ²`, and the glue `q + λ·intro_ood + λ²·intro`
(else `q + λ·intro`); the roots/inverses and the column weight; the OOD weight `eq(z, ·)` at the point's
suffix; with grinding (`C.g ≠ 0`), the PoW check: lane 2 of the PoW answer equals the `BITS` field `pw i`
(gated). The running quadratic after the glue and the glued `(scalar, weight)` cells. -/
def lvPre (C : SCfg) (pc : Nat) (zc oc g : Cell) (zk : Nat) (L : Level) (nxt : Option Level)
    (i f V : Nat) (q : Cell × Cell × Cell) : BM ((Cell × Cell × Cell) × List (Cell × Cell)) := do
  let ll := lvLanes C.g C.ood L nxt V
  let q ← roundsG pc f V L.fold q
  let lam ← ldEW (ll.V3 + 5)
  let lp ← pows (Nat.clog 2 (pw (C.pch i))) lam oc zc
  let er0 ← eqTab (fun j => ec (pc + f + j)) zc oc (decide (L.level = 0)) L.fold
  -- A level-0 leaf of `w < 2^ℓ` words (the stack's occupied lanes) is folded by the window `er0 + z`
  -- of the reversed table and the `z = 2^ℓ − w` zero cells after it: word `k < w` meets
  -- `eq[w − 1 − k]`, and the `z` lanes the loop reads past the leaf meet zero cells.
  let er ← if L.level = 0 ∧ L.row / 8 < 2 ^ L.fold then do
      let _ ← seqAll ((List.range (2 ^ L.fold - L.row / 8)).map fun _ => lin .E 0 0 zc zc)
      pure (er0 + (2 ^ L.fold - L.row / 8))
    else pure er0
  let enf ← foldsG (decide (L.level = 0)) L.fold (ll.V4 + 1) (oStr L) er lp L.t zc 0 (C.pch i)
  let it ← rdQ ll.V5 enf
  let cp ← getPtr
  iwConsts L.kappa g
  let W ← colWG (C.cch i) (pc + (f + L.fold)) (cp.k + L.kappa) cp.k lp (C.pb i) L.t zc zk 0 (C.pch i)
  powG C ll.V2 i g
  if C.ood && nxt.isSome then do
    let zb ← preloadG ((List.range L.kappa).map fun j => ll.Vc + 9 * j + 5)
    let y ← ldEW (ll.Vc + 9 * L.kappa + 5)
    let io ← rdQ (ll.Vc + 9 * L.kappa + 3) y
    let lam2 ← mulAdd .E lam lam zc
    let q ← glueG lam q io
    let q ← glueG lam2 q it
    let Wo ← eqZG zc ((List.range L.kappa).map fun j => (ec (zb + j), ec (pc + (f + L.fold) + j))) oc
    pure (q, [(lam, Wo), (lam2, W)])
  else do
    let q ← glueG lam q it
    pure (q, [(lam, W)])

/-- **The levels from level `i`** (see the module doc). -/
def levelsG (C : SCfg) (pc : Nat) (zc oc g : Cell) (zk : Nat) (bas : Cell) :
    List Level → Nat → Nat → Nat → Cell × Cell × Cell → List (Cell × Cell) → BM Unit
  | [], _, _, _, _, _ => pure ()
  | L :: rest, i, f, V, q, gl => do
    let r ← lvPre C pc zc oc g zk L rest.head? i f V q
    match rest with
    | [] => do
      let ll := lvLanes C.g C.ood L none V
      let tgt ← tailG pc (f + L.fold) ll.V6 L.kappa r.1
      let mle ← mleFold L.kappa (ll.V1 + 5) (fun j => ec (pc + (f + L.fold) + j))
      let w ← wsumG bas (gl ++ r.2)
      terminalCheck w mle tgt g
    | N :: rest' =>
      levelsG C pc zc oc g zk bas (N :: rest') (i + 1) (f + L.fold) (lvLanes C.g C.ood L (some N) V).V6 r.1
        (gl ++ r.2)

/-- **The static checks of the levels from level `i`.** -/
def lvOk (C : SCfg) (T : Nat) : List Level → Nat → Nat → Nat → Bool
  | [], _, _, _ => false
  | L :: rest, i, f, V =>
    let ll := lvLanes C.g C.ood L rest.head? V
    decide (f + L.fold + L.kappa = C.nu) && decide (L.row % 8 = 0) &&
    decide (L.level ≠ 0 ∨ (0 < L.fold ∧ L.row / 8 ≤ 2 ^ L.fold)) && decide (1 ≤ L.t) &&
    decide (L.t ≤ pw (C.pch i)) &&
    (List.range (C.pch i).length).all (fun k => decide (pw ((C.pch i).take k) < L.t)) &&
    decide (csum (C.cch i) = L.kappa) &&
    decide (ll.V4 + 1 + oStr L * (L.t - 1) + 3 * 2 ^ L.fold + 2 < T) &&
    decide (ll.V6 + 15 * (L.kappa - 1) + 8 < T) && decide (1 ≤ L.kappa) && decide (C.g ≤ 64) &&
    match rest with
    | [] => true
    | N :: rest' => lvOk C T (N :: rest') (i + 1) (f + L.fold) ll.V6

/-- The values of the challenge cells: `F`'s point (`s.folds ++ tailFolds` at the end). -/
def ptv (M : Mem) (pc ν : Nat) : List FE := (List.range ν).map fun k => M.e (pc + k)

end Lvm.Har

end ScopeLvmQAsmArith2WhirL

section ScopeLvmQAsmArith2WhirOk
-- Moved out of `LvmQAsmArith2WhirLS` (`okb`) and `LvmQAsmArith2WhirGS` (`adv_e_le`) (lvm2 roll 8, wave L, L-W; a pure
-- move): the two pointer/`Ok` lemmas that the typed HAR (`LvmQTypedHar*`) reads through the B program's definitions'
-- path, so that path need not import `LvmQAsmArith2WhirLS` (a shorter build critical path).


set_option autoImplicit false

namespace Lvm.Har

open Lvm Lvm.Loop Lvm.Loop.Build DM

variable {c : Ctx} {M : Mem}

theorem adv_e_le (p : Ptr) (δ : List Seg) : p.e ≤ (p.adv δ).e := Nat.le_add_right _ _

theorem okb {α β : Type} {m : BM α} {f : α → BM β} {p : Ptr} (h : Lvm.QSig.Ok c M (m >>= f) p) :
    Lvm.QSig.Ok c M m p ∧ Lvm.QSig.Ok c M (f (m p).1) (p.adv (m p).2) := by
  obtain ⟨h1, h2⟩ := h
  rw [hold_bind] at h1; rw [assert_bind] at h2
  exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩

end Lvm.Har

end ScopeLvmQAsmArith2WhirOk

section ScopeLvmE2QWKitSem
-- New for lvm2 E2F (slice S1, E2F-QH2): the semantics of the `E2` gadget kit (`LvmE2QWKit`) in `Hs` form
-- (`LvmQAsmArith2WhirBasis0`): on a memory where a gadget's segments hold, its outputs are the field expressions.



/-!
# The kit's semantics

* `hs_g2Mul`, `hs_g2Lin`, `hs_g2Add`, `hs_g2One`, `hs_g2Zero`, `hs_g2Const`: one twin pair each;
* `hs_mapB`, `hs_g2Sum`, `hs_g2Dot`, `hs_g2Prod`, `hs_g2EqTab` (`eqKernelF`'s fold from a table);
* **`hs_scRound2`**, **`hs_sc2`**: the round's challenge is the stream value at the answer lane, the next claim
  `polyEval [c₀, claim + c₂, c₂] r` (`scStep2`); `R` rounds fold it (`scFold2`).
-/

set_option autoImplicit false

namespace Lvm.Q2

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Har

variable {c : Ctx} {M : Mem}

theorem fe2_add_self (a : FE2) : a + a = 0 := by
  apply FE2.ext_coord <;> simp only [FE2.add_def, FE2.coord_false, FE2.coord_true] <;> exact fk_add_self _

theorem hs_g2Mul (a b d : C2) : Hs c M (g2Mul a b d) (fun r => r.val M = a.val M * b.val M + d.val M) :=
  fun p h => gE2mul_sem c M p a b d h

theorem hs_g2Lin (k : FK) (k' : FE2) (a b : C2) :
    Hs c M (g2Lin k k' a b) (fun r => r.val M = a.val M + FE2.ofK k * b.val M + k') :=
  fun p h => gE2lin_sem c M p k k' a b h

theorem hs_g2Add (a b : C2) : Hs c M (g2Add a b) (fun r => r.val M = a.val M + b.val M) :=
  fun p h => add2_sem c M p a b h

theorem hs_g2Const (k : FE2) (a : C2) : Hs c M (g2Const k a) (fun r => r.val M = k) :=
  fun p h => const2_sem c M p k a h

theorem hs_g2Zero (a : C2) : Hs c M (g2Zero a) (fun r => r.val M = 0) :=
  fun p h => const2_sem c M p 0 a h

theorem hs_g2One (a : C2) : Hs c M (g2One a) (fun r => r.val M = 1 + a.val M) :=
  hs_mono (hs_g2Lin 0 1 a a) fun r hr => by
    rw [hr, show FE2.ofK 0 = 0 from rfl, zero_mul, add_zero, add_comm]

theorem hs_mapB {α : Type} (f : α → BM C2) (g : α → FE2) (hf : ∀ a, Hs c M (f a) (fun r => r.val M = g a)) :
    ∀ l : List α, Hs c M (mapB f l) (fun rs => rs.map (C2.val M) = l.map g)
  | [] => hs_pure rfl
  | a :: l => hs_bind (hf a) fun r hr => hs_bind (hs_mapB f g hf l) fun rs hrs =>
    hs_pure (by rw [List.map_cons, List.map_cons, hr, hrs])

theorem hs_g2Sum : ∀ (s : C2) (cs : List C2),
    Hs c M (g2Sum s cs) (fun r => r.val M = s.val M + (cs.map (C2.val M)).sum)
  | s, [] => hs_pure (by simp)
  | s, x :: cs => hs_bind (hs_g2Add s x) fun s' hs' => hs_mono (hs_g2Sum s' cs) fun r hr => by
    rw [hr, hs', List.map_cons, List.sum_cons, add_assoc]

theorem hs_g2Dot : ∀ (acc : C2) (l : List (C2 × C2)),
    Hs c M (g2Dot acc l) (fun r => r.val M = acc.val M + (l.map fun e => e.1.val M * e.2.val M).sum)
  | acc, [] => hs_pure (by simp)
  | acc, (a, b) :: l => hs_bind (hs_g2Mul a b acc) fun s hs => hs_mono (hs_g2Dot s l) fun r hr => by
    rw [hr, hs, List.map_cons, List.sum_cons]; ring

theorem hs_g2Prod {z : C2} (hz : z.val M = 0) : ∀ (acc : C2) (xs : List C2),
    Hs c M (g2Prod z acc xs) (fun r => r.val M = acc.val M * (xs.map (C2.val M)).prod)
  | acc, [] => hs_pure (by simp)
  | acc, x :: xs => hs_bind (hs_g2Mul acc x z) fun s hs => hs_mono (hs_g2Prod hz s xs) fun r hr => by
    rw [hr, hs, hz, add_zero, List.map_cons, List.prod_cons, mul_assoc]

/-- One level of `eqKernelF`. -/
def eqStep2 (out : List FE2) (r : FE2) : List FE2 := out.map (· * (1 + r)) ++ out.map (· * r)

theorem hs_g2EqStep {z : C2} (hz : z.val M = 0) (tab : List C2) (r : C2) :
    Hs c M (g2EqStep z tab r) (fun t => t.map (C2.val M) = eqStep2 (tab.map (C2.val M)) (r.val M)) :=
  hs_bind (hs_g2One r) fun r1 hr1 =>
    hs_bind (hs_mapB (fun e => g2Mul e r1 z) (fun e => e.val M * (1 + r.val M))
      (fun e => hs_mono (hs_g2Mul e r1 z) fun x hx => by rw [hx, hr1, hz, add_zero]) tab) fun lo hlo =>
    hs_bind (hs_mapB (fun e => g2Mul e r z) (fun e => e.val M * r.val M)
      (fun e => hs_mono (hs_g2Mul e r z) fun x hx => by rw [hx, hz, add_zero]) tab) fun hi hhi =>
    hs_pure (by rw [List.map_append, hlo, hhi, eqStep2, List.map_map, List.map_map]; rfl)

/-- **The `eq` table** is `eqKernelF`'s fold from the table's values. -/
theorem hs_g2EqTab {z : C2} (hz : z.val M = 0) : ∀ (tab pt : List C2),
    Hs c M (g2EqTab z tab pt) (fun t => t.map (C2.val M) = (pt.map (C2.val M)).foldl eqStep2 (tab.map (C2.val M)))
  | tab, [] => hs_pure rfl
  | tab, r :: rs => hs_bind (hs_g2EqStep hz tab r) fun t ht => hs_mono (hs_g2EqTab hz t rs) fun u hu => by
    rw [hu, ht]; rfl

/-! ## The sumcheck rounds -/

/-- The next claim of a round: `polyEval [c₀, claim + c₂, c₂] r`. -/
def scStep2 (c0 c2 r claim : FE2) : FE2 := ((claim + c2) + c2 * r) * r + c0

theorem hs_scRound2 (q : Nat) (claim : C2) :
    Hs c M (scRound2 q claim) (fun rc => rc.1 = ld2 (q + 5) ∧
      rc.2.val M = scStep2 ((ld2 q).val M) ((ld2 (q + 2)).val M) ((ld2 (q + 5)).val M) (claim.val M)) :=
  hs_bind (hs_g2Add claim (ld2 (q + 2))) fun c1 hc1 => hs_bind (hs_g2Mul _ _ c1) fun t ht =>
    hs_bind (hs_g2Mul t _ _) fun nc hnc => hs_pure ⟨rfl, by rw [hnc, ht, hc1, scStep2]; ring⟩

/-- `R` rounds' final claim from lane `q`, on the stream values `v`. -/
def scFold2 (v : Nat → FE2) : Nat → Nat → FE2 → FE2
  | 0, _, claim => claim
  | R + 1, q, claim => scFold2 v R (q + roundLanes2) (scStep2 (v q) (v (q + 2)) (v (q + 5)) claim)

/-- **`R` rounds**: the challenges are the stream values at the answer lanes, the final claim `scFold2`. -/
theorem hs_sc2 : ∀ (R q : Nat) (claim : C2),
    Hs c M (sc2 R q claim) (fun res => res.1 = (sc2Ans R q).map ld2 ∧
      res.2.val M = scFold2 (fun k => (ld2 k).val M) R q (claim.val M))
  | 0, q, claim => hs_pure ⟨rfl, rfl⟩
  | R + 1, q, claim => hs_bind (hs_scRound2 q claim) fun rc ⟨h1, h2⟩ =>
    hs_bind (hs_sc2 R (q + roundLanes2) rc.2) fun res ⟨e1, e2⟩ => hs_pure ⟨by
      rw [e1, h1]
      simp only [sc2Ans, List.range_succ_eq_map, List.map_cons, List.map_map, roundLanes2, Nat.mul_zero,
        Nat.add_zero, List.cons.injEq, true_and]
      exact List.map_congr_left fun k _ => by simp only [Function.comp_apply]; congr 1; omega,
      by rw [e2, h2]; rfl⟩

end Lvm.Q2

end ScopeLvmE2QWKitSem
