import PackedBundle0216Part1
import PackedBundle0187Part1
import Lvm6XFront
import Lvm6FDCost
import Lvm6WhirProg
import PackedBundle0176
import PackedBundle0181Part1

section BroadPackedBundle0220
section ScopeLvm6XDescDec
-- lvm6 X6b (X4 §4 item 6, X6b §3 item 4): the level-0 map. X's novel basis at `ptK` is W1's (`novelX_ptK`,
-- `novM_eq_novelF`); the low message of a polynomial given by novel-basis coefficients below `2^(κ+1)` is its
-- coefficients below `2^κ` (`lowMsgF_sum_novelF`); hence W1's `decD` of a decoded tuple reads its coefficients
-- (`decD_of_rep`). The program `fin` (`finIR`): the 34 slot copies to the stack at `colB6`, with its semantics
-- (`finIR_sem`, `finIR_heapHolds`) and budget (`finIR_part`). New.




/-!
# The level-0 map `fin`

* **`normW_ptK`**, **`novelX_ptK`**: `Ŵ_v` and `X_x` at `ptK` (X's `bitProd (normW ptK)`) are leanVM's
  `normVanishing v`, `novel x` (W1's basis), for `x < 2^64`; **`novM_eq_novelF`** over any `F`.
* **`novel_two_pow_add`**: `X_{2^κ + y} = X_y · Ŵ_κ` (`y < 2^κ`); **`novelF_two_pow_add`**: `= W_κ · (c · X_y)`.
* **`lowMsgF_sum_novelF`**: for `m ≤ 2^κ`, `lowMsgF κ (Σ_{x < 2^κ + m} c_x X_x) u = c_{⟨u⟩}`.
* **`decD_of_rep`**: if `Tc` holds the coefficients of `U` (`RepT (2^18 − 1 + 6)`, `P17`), `decD U x` is the `K` part
  of `Tc` at lane `x[18..24)` and row `x[0..18)`.
* **`finIR src`**: slot `m < 34` (`2^18` words at `P17`) from `src m` to `colB6 + m·2^18` (`mcpIR`); **`finIR_heapHolds`**:
  when the sources hold the stack `q`'s slots, the heap holds `q` from `colB6` (X5's `HeapHolds`).
-/

set_option autoImplicit false

namespace Lvm6.X

open RecursionFast Polynomial Finset Lvm.Nb Lvm.X LeanVM.Parameters LeanVM.Protocol.Whir

/-! ## The two novel bases -/

theorem subW_ptK (v : ℕ) : subW ptK v = vanishing v := by
  rw [subW, vanishing]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [sub_eq_add_neg, ← C_neg, CharTwo.neg_eq]
  rfl

theorem normW_ptK (v : ℕ) : Lvm.Nb.normW ptK v = normVanishing v := by
  rw [Lvm.Nb.normW, normVanishing, subW_ptK]
  congr 3
  rw [vanishing, eval_prod, vanishingAt]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  simp only [eval_add, eval_X, eval_C]
  rfl

/-- **X's novel basis at `ptK` is leanVM's.** -/
theorem novelX_ptK {x : ℕ} (hx : x < 2 ^ 64) : novelX ptK x = novel x := by
  rw [novelX_eq_bitProd ptK hx, bitProd, bitSel, novel]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  split_ifs
  · exact normW_ptK i
  · rfl

/-- **X4's `novM ptK` is W1's `novelF`.** -/
theorem novM_eq_novelF {F : Type} [Field F] [Algebra K F] {x : ℕ} (hx : x < 2 ^ 64) :
    (novM ptK x : F[X]) = Lvm6.Whir.novelF x := by
  rw [novM, novelX_ptK hx]

theorem novel_two_pow_add {κ y : ℕ} (hκ : κ < 64) (hy : y < 2 ^ κ) :
    novel (2 ^ κ + y) = novel y * normVanishing κ := by
  have hyκ : y.testBit κ = false := Nat.testBit_lt_two_pow hy
  have hb : ∀ i, i ≠ κ → (2 ^ κ + y).testBit i = y.testBit i := by
    intro i hi
    rcases Nat.lt_or_gt_of_ne hi with h | h
    · exact Nat.testBit_two_pow_add_gt h y
    · have h2 : 2 ^ (κ + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) h
      rw [pow_succ] at h2
      have h3 : y < 2 ^ i := by omega
      rw [Nat.testBit_lt_two_pow (show 2 ^ κ + y < 2 ^ i by omega), Nat.testBit_lt_two_pow h3]
  have hk : (2 ^ κ + y).testBit κ = true := by rw [Nat.testBit_two_pow_add_eq, hyκ]; rfl
  rw [novel, novel, ← Finset.mul_prod_erase _ _ (mem_range.2 hκ),
    ← Finset.mul_prod_erase (range 64) _ (mem_range.2 hκ), if_pos hk, hyκ, if_neg Bool.false_ne_true, one_mul,
    mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun i hi ↦ by rw [hb i (Finset.ne_of_mem_erase hi)]

section Msg

variable {F : Type} [Field F] [Algebra K F]

theorem novelF_two_pow_add {κ y : ℕ} (hκ : κ < 64) (hy : y < 2 ^ κ) :
    (Lvm6.Whir.novelF (2 ^ κ + y) : F[X]) =
      Lvm6.Whir.vanF κ * (C (algebraMap K F (vanishingAt κ (basisVec κ))⁻¹) * Lvm6.Whir.novelF y) := by
  simp only [Lvm6.Whir.novelF, Lvm6.Whir.vanF, novel_two_pow_add hκ hy, normVanishing, Polynomial.map_mul,
    Polynomial.map_C]
  ring

/-- **The low message of a polynomial in the novel basis**: its coefficients below `2^κ`. -/
theorem lowMsgF_sum_novelF {κ m : ℕ} (hκ : κ < 64) (hm : m ≤ 2 ^ κ) (c : ℕ → F) (u : Fin κ → Bool) :
    Lvm6.Whir.lowMsgF κ (∑ x ∈ range (2 ^ κ + m), C (c x) * Lvm6.Whir.novelF x) u = c (bitsToNat u) := by
  rw [Finset.sum_range_add]
  have hlow : ∑ x ∈ range (2 ^ κ), C (c x) * (Lvm6.Whir.novelF x : F[X]) =
      Lvm6.Whir.msgPolyF κ (fun v ↦ c (bitsToNat v)) := by
    show _ = ∑ v, c (bitsToNat v) • Lvm6.Whir.novelF (bitsToNat v)
    rw [← Fin.sum_univ_eq_sum_range (fun x ↦ C (c x) * (Lvm6.Whir.novelF x : F[X])),
      ← (bitsEquiv κ).sum_comp]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [bitsEquiv_val, Polynomial.smul_eq_C_mul]
  have hhigh : ∑ x ∈ range m, C (c (2 ^ κ + x)) * (Lvm6.Whir.novelF (2 ^ κ + x) : F[X]) =
      Lvm6.Whir.vanF κ * ∑ x ∈ range m, C (c (2 ^ κ + x)) *
        (C (algebraMap K F (vanishingAt κ (basisVec κ))⁻¹) * Lvm6.Whir.novelF x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [novelF_two_pow_add hκ (lt_of_lt_of_le (mem_range.1 hx) hm)]
    ring
  rw [hlow, hhigh, Lvm6.Whir.lowMsgF_msgPolyF_add hκ.le]

end Msg

/-- **W1's `decD` of a decoded level-0 tuple** reads its novel-basis coefficients. -/
theorem decD_of_rep {Tc : CT E2 (0 + 5)} {U : Lvm6.Whir.Tup E2 (0 + 5)} (hR : RepT (2 ^ 17 - 1 + 5) Tc U)
    (x : ℕ) : Lvm6.Whir.decD U x =
      (Tc (fun i ↦ x.testBit (17 + i)) (bitsToNat fun i : Fin 17 ↦ x.testBit i)).re := by
  have hR' : ∀ u, U u = ∑ j : Fin (2 ^ 17 - 1 + 5 + 1), C (Tc u j) * (novM ptK j : E2[X]) := hR
  set u : Fin (0 + 5) → Bool := fun i ↦ x.testBit (17 + i)
  have hs : ∑ j ∈ range (2 ^ 17 + 5), C (Tc u j) * (novM ptK j : E2[X]) =
      ∑ j ∈ range (2 ^ 17 + 5), C (Tc u j) * Lvm6.Whir.novelF j :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [novM_eq_novelF (F := E2) (lt_of_lt_of_le (mem_range.1 hj) (by norm_num))]
  simp only [Lvm6.Whir.decD]
  rw [hR' u, Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ C (Tc u j) * (novM ptK j : E2[X])) (2 ^ 17 - 1 + 5 + 1),
    show 2 ^ 17 - 1 + 5 + 1 = 2 ^ 17 + 5 by norm_num, hs, lowMsgF_sum_novelF (by norm_num) (by norm_num)]

/-! ## The program -/

/-- **`fin`**: half-slots `0 … k − 1`, half-slot `m` (`2^17` words at `M = 22`) from `src m` to `colB6 + m·2^17`. -/
def finIR (src : ℕ → ℕ) : ℕ → XIR
  | 0 => .blk []
  | k + 1 => .seq (finIR src k) (mcpIR stride6 (src k) 1 (colB6 + k * stride6))

theorem finIR_part (src : ℕ → ℕ) : ∀ k, k ≤ 32 → PartOk (finIR src k) (k * (17 + 13 * stride6) + 1)
  | 0, _ => ⟨by simp [finIR, WF], by simp [finIR, NoLoopT], fun _ ↦ by simp [finIR, outs],
      fun _ ↦ by simp [finIR, cost, blkSteps]⟩
  | k + 1, hk => by
    have ih := finIR_part src k (by omega)
    refine ⟨⟨ih.wf, wf_mcpIR ..⟩, ⟨ih.noLoopT, noLoopT_mcpIR ..⟩, fun t ↦ ?_, fun t ↦ ?_⟩
    · simp only [finIR, outs, ih.outs, outs_mcpIR, Nat.add_zero]
    · have h1 := ih.cost t
      simp only [finIR, cost, cost_mcpIR _ _ _ _ t (show stride6 < 2 ^ 64 by simp only [stride6]; norm_num)]
      nlinarith

/-- **`fin` within `finCap`.** -/
theorem finIR_part32 (src : ℕ → ℕ) : PartOk (finIR src 32) finCap := by
  obtain ⟨a, b, c, d⟩ := finIR_part src 32 le_rfl
  exact ⟨a, b, c, fun t ↦ (d t).trans (by simp only [stride6, finCap]; norm_num)⟩

/-- **The half-slot copies on the machine**: the sources lie outside the stack and stay below `2^64`. -/
theorem finIR_sem (I : Array Word) (src : ℕ → ℕ)
    (hsrc : ∀ m < 32, regs ≤ src m ∧ src m + stride6 < 2 ^ 64 ∧
      (src m + stride6 ≤ colB6 ∨ colB6 + 32 * stride6 ≤ src m)) :
    ∀ k ≤ 32, ∀ s : St, Inv s.M → colB6 + 32 * stride6 ≤ s.M.size →
      (∀ m < k, ∀ r < stride6, rd (semXIR I (finIR src k) s).M (colB6 + m * stride6 + r) = rd s.M (src m + r)) ∧
      (∀ x, regs ≤ x → (x < colB6 ∨ colB6 + k * stride6 ≤ x) → rd (semXIR I (finIR src k) s).M x = rd s.M x) ∧
      Inv (semXIR I (finIR src k) s).M ∧ (semXIR I (finIR src k) s).o = s.o
  | 0, _, s, hM, _ => by
    have e : semXIR I (finIR src 0) s = s := by simp [finIR, semXIR, runPrims]
    rw [e]
    exact ⟨fun _ h ↦ absurd h (Nat.not_lt_zero _), fun _ _ _ ↦ rfl, hM, rfl⟩
  | k + 1, hk, s, hM, hsz => by
    obtain ⟨a1, a2, a3, a4⟩ := finIR_sem I src hsrc k (by omega) s hM hsz
    obtain ⟨r1, r2, r3⟩ := hsrc k (by omega)
    have z1 := size_sem I (finIR src k) s
    have eS : stride6 = 131072 := rfl
    have eC : colB6 = 67108864 := rfl
    have hk1 : k * stride6 + stride6 ≤ 32 * stride6 := by
      have := Nat.mul_le_mul_right stride6 hk; rwa [Nat.add_mul, Nat.one_mul] at this
    simp only [finIR, semXIR_seq]
    generalize semXIR I (finIR src k) s = s1 at a1 a2 a3 a4 z1
    obtain ⟨c1, c2, c3⟩ := mcpIR_sem I s1 a3 (n := stride6) (src := src k) (str := 1)
      (dst := colB6 + k * stride6) (by rw [eS]; norm_num) (by omega) (by norm_num) (by simp only [regs]; omega)
      (by omega) (by omega) (fun i hi ↦ by omega) (fun i _ ↦ by omega)
    have c4 := sem_o I (mcpIR stride6 (src k) 1 (colB6 + k * stride6)) s1 (hasOut_mcpIR _ _ _ _)
    refine ⟨fun m hm r hr ↦ ?_, fun x hx hx' ↦ ?_, c3, c4.trans a4⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
      · have hmk : (m + 1) * stride6 ≤ k * stride6 := Nat.mul_le_mul_right _ hm
        rw [Nat.add_mul, Nat.one_mul] at hmk
        rw [c2 _ (by simp only [regs]; omega) (Or.inl (by omega)), a1 m hm r hr]
      · rw [c1 r hr, Nat.one_mul, a2 _ (by omega) (by omega)]
    · rw [c2 x hx (by rw [Nat.add_mul, Nat.one_mul] at hx'; omega),
        a2 x hx (by rw [Nat.add_mul, Nat.one_mul] at hx'; omega)]

/-- **`fin` puts the stack `q` at `colB6`** when half-slot `m`'s source holds `q`'s half-slot `m`. -/
theorem finIR_heapHolds (I : Array Word) (src : ℕ → ℕ)
    (hsrc : ∀ m < 32, regs ≤ src m ∧ src m + stride6 < 2 ^ 64 ∧
      (src m + stride6 ≤ colB6 ∨ colB6 + 32 * stride6 ≤ src m))
    (s : St) (hM : Inv s.M) (hsz : colB6 + 32 * stride6 ≤ s.M.size) (q : Stack)
    (hq : ∀ m < 32, ∀ r < stride6, rd s.M (src m + r) = stW q (m * stride6 + r)) :
    HeapHolds (semXIR I (finIR src 32) s).M q := by
  obtain ⟨a1, -, -, -⟩ := finIR_sem I src hsrc 32 le_rfl s hM hsz
  intro w hw
  have hs : 0 < stride6 := by simp only [stride6]; norm_num
  have hm : w / stride6 < 32 := (Nat.div_lt_iff_lt_mul hs).2 hw
  have hw' : w = w / stride6 * stride6 + w % stride6 := by
    rw [Nat.mul_comm]; exact (Nat.div_add_mod w stride6).symm
  rw [hw', ← Nat.add_assoc, a1 _ hm _ (Nat.mod_lt _ hs), hq _ hm _ (Nat.mod_lt _ hs)]

end Lvm6.X

end ScopeLvm6XDescDec

section ScopeLvm6XDescFold
-- lvm6 X7b (X6b §4 item 2): the descent's fold loaders. A straight-line kit (`sIR`: constants, register
-- operations, `K` products, heap loads, run on a functional register file); the `E2` fold of a position-major
-- word (`foldIR`, one `loopK`, 7 `K` products a lane); the loader of a round's folded word (`ldF`, register-
-- addressed through a table, X7a's interface) meeting `LoadOkB`. New.



/-!
# Fold loaders

* **`sIR os`**, **`sIR_sem`**: a list of straight-line operations (`SOp`: `cst`, `op`, `mul` = `mulKC`, `ld`) runs
  as the pure `sRun` on the registers `< 4` and `≥ 9` (the field scratch `5 … 8` and `cTmp` are not tracked);
  the heap is kept.
* **`foldIR h m inB outB chA`**: for `k < 2^(h+m)`, position `x = k >> m`, `c = α + β·ptK x`
  (`α`, `β` the `E2` values at `chA`, `chA + 2`): `out[k] = in[2k+1] + c · in[2k]` (`E2` values, two words each,
  `in` lanes at `inB + 2i`, `out` at `outB + 2k`). **`foldIR_sem`**; **`foldIR_holds`**: on a position-major word
  (`HoldsW`: lane `u` of position `p` at `buf + 2(p·2^m + ⟨u⟩)`), the output is W1's `foldQ (domE h) α β`.
  Exact cost `cost_foldIR`: `42 + 2^(h+m) · 152`; size `sizeIR_foldIR = 196`.
* **`ldF tb B ℓ`**: round `r` (register 248), `K`-lane `q` (register 249): the table at `tb + 2r` gives the base
  and the row stride of round `r`'s word, then `2^ℓ` words `base + occ·p + q` to `yA B ℓ`. **`ldF_ok`**: X7a's
  obligation `LoadOkB I (.seq (.blk [.const 248 r, .const 249 q]) (ldF tb B ℓ)) ℓ B M₀ (ysF M₀ tb r q)`;
  **`ysF_coord`**: on a `HoldsW` buffer (`occ = 2^(m+1)`) the lane values are `basisE2.coord (q % 2)` of lane
  `q / 2`. **`ldF_part`**: `PartOk … ldCap`, `AllBelow 248`.
-/

set_option autoImplicit false

namespace Lvm6.X

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir

attribute [local irreducible] entryK storeM

/-! ## The straight-line kit -/

/-- The registers the kit tracks: the constants and every register from `9`. -/
def Trk (r : ℕ) : Prop := r < regs ∧ (r < 4 ∨ 9 ≤ r)

/-- A straight-line operation. -/
inductive SOp where
  | cst (d : ℕ) (w : Word)
  | op (o : XOp) (d a b : ℕ)
  | mul (d a b : ℕ)
  | ld (d a : ℕ)

namespace SOp

/-- The operation as `XIR`. -/
def ir : SOp → XIR
  | cst d w => .blk [.const d w]
  | op o d a b => .blk [.op o d a b]
  | mul d a b => .blk (mulKC d a b)
  | ld d a => .load d a

/-- Its registers are tracked. -/
def Ok : SOp → Prop
  | cst d _ => 9 ≤ d ∧ d < regs
  | op _ d a b => 9 ≤ d ∧ d < regs ∧ Trk a ∧ Trk b
  | mul d a b => 9 ≤ d ∧ d < regs ∧ 9 ≤ a ∧ 9 ≤ b ∧ a < regs ∧ b < regs
  | ld d a => 9 ≤ d ∧ d < regs ∧ Trk a

/-- One operation on the register file `f`, the heap read through `H`. -/
def step (H : ℕ → Word) (f : ℕ → Word) : SOp → ℕ → Word
  | cst d w => Function.update f d w
  | op o d a b => Function.update f d (o.eval (f a) (f b))
  | mul d a b => Function.update f d (mulKW (f a) (f b))
  | ld d a => Function.update f d (H (f a).toNat)

/-- A load reads the heap. -/
def LdOk (f : ℕ → Word) : SOp → Prop
  | ld _ a => regs ≤ (f a).toNat
  | _ => True

end SOp

/-- The operations in order. -/
def sIR : List SOp → XIR
  | [] => .blk []
  | o :: os => .seq o.ir (sIR os)

/-- The pure run on the register file. -/
def sRun (H : ℕ → Word) : List SOp → (ℕ → Word) → ℕ → Word
  | [], f => f
  | o :: os, f => sRun H os (o.step H f)

/-- Every load of the run reads the heap. -/
def sLd (H : ℕ → Word) : List SOp → (ℕ → Word) → Prop
  | [], _ => True
  | o :: os, f => o.LdOk f ∧ sLd H os (o.step H f)

theorem sOp_sem (I : Array Word) (s : St) (hM : Inv s.M) (o : SOp) (ho : o.Ok) (H f : ℕ → Word)
    (hf : ∀ r, Trk r → rd s.M r = f r) (hH : ∀ x, regs ≤ x → rd s.M x = H x) (hl : o.LdOk f) :
    (∀ r, Trk r → rd (semXIR I o.ir s).M r = o.step H f r) ∧
      (∀ x, regs ≤ x → rd (semXIR I o.ir s).M x = rd s.M x) ∧ Inv (semXIR I o.ir s).M ∧
      (semXIR I o.ir s).o = s.o := by
  have hs : regs ≤ s.M.size := hM.1
  cases o with
  | cst d w =>
    obtain ⟨h1, h2⟩ := ho
    refine ⟨fun r hr ↦ ?_, fun x hx ↦ ?_, inv_sem I (P := .blk [.const d w]) (by
      simp only [WF, List.mem_cons, List.mem_nil_iff, or_false, forall_eq, Prim.dst]; omega) hM, rfl⟩
    · rw [show semXIR I (SOp.cst d w).ir s = ⟨(Prim.const d w).run s.M, s.o⟩ from rfl]
      simp only [Prim.run, SOp.step, rd_set, Function.update_apply]
      by_cases e : r = d
      · subst e; simp [show r < s.M.size by omega]
      · rw [if_neg (by omega), if_neg e, hf r hr]
    · rw [show semXIR I (SOp.cst d w).ir s = ⟨(Prim.const d w).run s.M, s.o⟩ from rfl]
      exact rd_set_ne (by omega)
  | op o d a b =>
    obtain ⟨h1, h2, ha, hb⟩ := ho
    refine ⟨fun r hr ↦ ?_, fun x hx ↦ ?_, inv_sem I (P := .blk [.op o d a b]) (by
      simp only [WF, List.mem_cons, List.mem_nil_iff, or_false, forall_eq, Prim.dst]; omega) hM, rfl⟩
    · rw [show semXIR I (SOp.op o d a b).ir s = ⟨(Prim.op o d a b).run s.M, s.o⟩ from rfl]
      simp only [Prim.run, SOp.step, rd_set, Function.update_apply, hf a ha, hf b hb]
      by_cases e : r = d
      · subst e; simp [show r < s.M.size by omega]
      · rw [if_neg (by omega), if_neg e, hf r hr]
    · rw [show semXIR I (SOp.op o d a b).ir s = ⟨(Prim.op o d a b).run s.M, s.o⟩ from rfl]
      exact rd_set_ne (by omega)
  | mul d a b =>
    obtain ⟨h1, h2, ha, hb, ha', hb'⟩ := ho
    have hI : Inv (runPrims (mulKC d a b) s.M) := mulKC_inv d a b (by omega) hM
    rw [show semXIR I (SOp.mul d a b).ir s = ⟨runPrims (mulKC d a b) s.M, s.o⟩ from rfl]
    dsimp only
    refine ⟨fun r hr ↦ ?_, fun x hx ↦ ?_, hI, rfl⟩
    · simp only [SOp.step, Function.update_apply]
      by_cases e : r = d
      · subst e
        rw [if_pos rfl, mulKC_run hM h1 h2 ha hb, hf a ⟨ha', Or.inr ha⟩, hf b ⟨hb', Or.inr hb⟩]
      · rw [if_neg e, mulKC_frame d a b (by rcases hr.2 with h | h <;> omega) e, hf r hr]
    · exact mulKC_frame d a b (by simp only [regs] at hx; omega) (by omega) s.M
  | ld d a =>
    obtain ⟨h1, h2, ha⟩ := ho
    have hI : Inv (s.M.setIfInBounds d (rd s.M (rd s.M a).toNat)) :=
      inv_sem I (P := .load d a) (by simp only [WF]; omega) hM
    rw [show semXIR I (SOp.ld d a).ir s = ⟨s.M.setIfInBounds d (rd s.M (rd s.M a).toNat), s.o⟩ from rfl]
    dsimp only
    refine ⟨fun r hr ↦ ?_, fun x hx ↦ ?_, hI, rfl⟩
    · simp only [SOp.step, rd_set, Function.update_apply, hf a ha]
      by_cases e' : r = d
      · subst e'
        simp only [SOp.LdOk] at hl
        simp [show r < s.M.size by omega, hH _ hl]
      · rw [if_neg (by omega), if_neg e', hf r hr]
    · exact rd_set_ne (by omega)

/-- **The kit on the machine.** -/
theorem sIR_sem (I : Array Word) (H : ℕ → Word) :
    ∀ (os : List SOp) (s : St) (f : ℕ → Word), Inv s.M → (∀ o ∈ os, o.Ok) →
      (∀ r, Trk r → rd s.M r = f r) → (∀ x, regs ≤ x → rd s.M x = H x) → sLd H os f →
      (∀ r, Trk r → rd (semXIR I (sIR os) s).M r = sRun H os f r) ∧
        (∀ x, regs ≤ x → rd (semXIR I (sIR os) s).M x = rd s.M x) ∧ Inv (semXIR I (sIR os) s).M ∧
        (semXIR I (sIR os) s).o = s.o
  | [], s, f, hM, _, hf, _, _ => ⟨fun r hr ↦ hf r hr, fun _ _ ↦ rfl, hM, rfl⟩
  | o :: os, s, f, hM, hok, hf, hH, hl => by
    obtain ⟨a1, a2, a3, a4⟩ := sOp_sem I s hM o (hok o List.mem_cons_self) H f hf hH hl.1
    obtain ⟨b1, b2, b3, b4⟩ := sIR_sem I H os (semXIR I o.ir s) (o.step H f) a3
      (fun o' ho' ↦ hok o' (List.mem_cons_of_mem _ ho')) a1 (fun x hx ↦ (a2 x hx).trans (hH x hx)) hl.2
    refine ⟨fun r hr ↦ b1 r hr, fun x hx ↦ (b2 x hx).trans (a2 x hx), b3, b4.trans a4⟩

theorem size_sIR (I : Array Word) (os : List SOp) (s : St) : (semXIR I (sIR os) s).M.size = s.M.size :=
  size_sem I _ s

/-- The kit's cost: one step per operation (13 per product), one per `seq`, one for the end. -/
def sCost : List SOp → ℕ
  | [] => 1
  | .mul .. :: os => 14 + sCost os
  | _ :: os => 2 + sCost os

theorem cost_sIR : ∀ (os : List SOp) (t : ℕ), cost (sIR os) t = sCost os
  | [], _ => rfl
  | .cst .. :: os, t => by simp only [sIR, SOp.ir, cost, blkSteps, cost_sIR os t, sCost]; simp; omega
  | .op .. :: os, t => by simp only [sIR, SOp.ir, cost, blkSteps, cost_sIR os t, sCost]; simp; omega
  | .mul .. :: os, t => by simp only [sIR, SOp.ir, cost, blkSteps, len_mulKC, cost_sIR os t, sCost]; simp; omega
  | .ld .. :: os, t => by simp only [sIR, SOp.ir, cost, cost_sIR os t, sCost]; omega

/-- The kit's size. -/
def sSize : List SOp → ℕ
  | [] => 1
  | .mul .. :: os => 14 + sSize os
  | _ :: os => 2 + sSize os

theorem sizeIR_sIR : ∀ os : List SOp, sizeIR (sIR os) = sSize os
  | [] => rfl
  | .cst .. :: os => by simp only [sIR, SOp.ir, sizeIR, blkSteps, sizeIR_sIR os, sSize]; simp; omega
  | .op .. :: os => by simp only [sIR, SOp.ir, sizeIR, blkSteps, sizeIR_sIR os, sSize]; simp; omega
  | .mul .. :: os => by simp only [sIR, SOp.ir, sizeIR, blkSteps, len_mulKC, sizeIR_sIR os, sSize]; simp; omega
  | .ld .. :: os => by simp only [sIR, SOp.ir, sizeIR, sizeIR_sIR os, sSize]; omega

theorem noLoopT_sIR : ∀ os : List SOp, NoLoopT (sIR os)
  | [] => trivial
  | o :: os => ⟨by cases o <;> trivial, noLoopT_sIR os⟩

theorem outs_sIR : ∀ (os : List SOp) (t : ℕ), outs (sIR os) t = 0
  | [], _ => rfl
  | o :: os, t => by cases o <;> simp [sIR, SOp.ir, outs, outs_sIR os t]

/-- The destination. -/
def SOp.dst : SOp → ℕ
  | .cst d _ => d
  | .op _ d _ _ => d
  | .mul d _ _ => d
  | .ld d _ => d

/-- A product (it also writes the scratch `5 … 8`). -/
def SOp.isMul : SOp → Prop
  | .mul .. => True
  | _ => False

/-- The cells an operation names. -/
def SOp.Wr (o : SOp) (r : ℕ) : Prop := r = o.dst ∨ (o.isMul ∧ 5 ≤ r ∧ r < 9)

theorem writes_sIR_iff : ∀ (os : List SOp) (r : ℕ), Writes (sIR os) r ↔ ∃ o ∈ os, o.Wr r
  | [], r => by simp [sIR, Writes]
  | o :: os, r => by
    rw [sIR, Writes, writes_sIR_iff os r]
    simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left]
    apply or_congr_left
    cases o with
    | cst d w => simp [SOp.ir, Writes, Prim.dst, SOp.Wr, SOp.dst, SOp.isMul, eq_comm]
    | op o d a b => simp [SOp.ir, Writes, Prim.dst, SOp.Wr, SOp.dst, SOp.isMul, eq_comm]
    | ld d a => simp [SOp.ir, Writes, SOp.Wr, SOp.dst, SOp.isMul]
    | mul d a b =>
      simp only [SOp.ir, Writes, SOp.Wr, SOp.dst, SOp.isMul, true_and]
      constructor
      · rintro ⟨p, hp, rfl⟩
        rcases mulKC_dst d a b p hp with h | h
        · exact Or.inl h
        · exact Or.inr h
      · rintro (rfl | ⟨h5, h9⟩)
        · exact ⟨.op .xor r 7 8, by simp [mulKC, redC], rfl⟩
        · simp only [mulKC, redC, List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff,
            or_false, exists_eq_or_imp, Prim.dst, exists_eq_left]
          omega

theorem wf_sIR : ∀ os : List SOp, (∀ o ∈ os, o.Ok) → WF (sIR os)
  | [], _ => by simp [sIR, WF]
  | o :: os, h => by
    refine ⟨?_, wf_sIR os fun o' ho' ↦ h o' (List.mem_cons_of_mem _ ho')⟩
    have ho := h o List.mem_cons_self
    cases o with
    | cst d w =>
      have := ho.1
      simp only [SOp.ir, WF, List.mem_cons, List.mem_nil_iff, or_false, forall_eq, Prim.dst]
      omega
    | op o d a b =>
      have := ho.1
      simp only [SOp.ir, WF, List.mem_cons, List.mem_nil_iff, or_false, forall_eq, Prim.dst]
      omega
    | ld d a =>
      have := ho.1
      simp only [SOp.ir, WF]
      omega
    | mul d a b =>
      have := ho.1
      intro p hp
      rcases mulKC_dst d a b p hp with h' | h' <;> omega

theorem allBelow_sIR {b : ℕ} (hb : 9 ≤ b) : ∀ os : List SOp, (∀ o ∈ os, SOp.dst o < b) →
    AllBelow b (sIR os)
  | [], _ => by simp [sIR, AllBelow]
  | o :: os, h => by
    refine ⟨?_, allBelow_sIR hb os fun o' ho' ↦ h o' (List.mem_cons_of_mem _ ho')⟩
    have ho := h o List.mem_cons_self
    cases o with
    | cst d w => simpa [SOp.ir, AllBelow, Prim.dst, SOp.dst] using ho
    | op o d a b => simpa [SOp.ir, AllBelow, Prim.dst, SOp.dst] using ho
    | ld d a => simpa [SOp.ir, AllBelow, SOp.dst] using ho
    | mul d a b =>
      intro p hp
      simp only [SOp.dst] at ho
      rcases mulKC_dst d a b p hp with h' | h' <;> omega

/-! ## `E2` values on the machine -/

/-- The `E2` value in cells `a`, `a + 1` (`re`, `im`). -/
def rdE2 (M : Mem) (a : ℕ) : E2 := ⟨rdK M a, rdK M (a + 1)⟩

/-- **A position-major word**: lane `u` of position `p` at `buf + 2 (p·2^m + ⟨u⟩)`. -/
def HoldsW (M : Mem) (buf h m : ℕ) (W : Wd E2 (2 ^ h) m) : Prop :=
  ∀ (p : Fin (2 ^ h)) (u : Fin m → Bool), rdE2 M (buf + 2 * (p * 2 ^ m + bitsToNat u)) = W u p

/-! ## The fold program -/

/-- Fold registers. -/ def fC : ℕ := 210
/-- A fold register. -/ def fNn : ℕ := 211
/-- A fold register. -/ def fK : ℕ := 212
/-- A fold register. -/ def fP : ℕ := 213
/-- A fold register. -/ def fQ : ℕ := 214
/-- A fold register. -/ def fM : ℕ := 215
/-- A fold register. -/ def fX : ℕ := 216
/-- A fold register. -/ def fA0 : ℕ := 217
/-- A fold register. -/ def fA1 : ℕ := 218
/-- A fold register. -/ def fB0 : ℕ := 219
/-- A fold register. -/ def fB1 : ℕ := 220
/-- A fold register. -/ def fT : ℕ := 221
/-- A fold register. -/ def fa0 : ℕ := 222
/-- A fold register. -/ def fa1 : ℕ := 223
/-- A fold register. -/ def fb0 : ℕ := 224
/-- A fold register. -/ def fb1 : ℕ := 225
/-- A fold register. -/ def fc0 : ℕ := 226
/-- A fold register. -/ def fc1 : ℕ := 227
/-- A fold register. -/ def ft0 : ℕ := 228
/-- A fold register. -/ def ft1 : ℕ := 229
/-- A fold register. -/ def ft2 : ℕ := 230
/-- A fold register. -/ def ft3 : ℕ := 231
/-- A fold register. -/ def ft4 : ℕ := 232
/-- A fold register. -/ def fG : ℕ := 233
/-- A fold register. -/ def fV : ℕ := 234
/-- A fold register. -/ def fW : ℕ := 235
/-- A fold register. -/ def f4 : ℕ := 236
/-- A fold register. -/ def f2 : ℕ := 237
/-- A fold register. -/ def fQ1 : ℕ := 238

/-- The prologue: pointers, constants, the challenges `α` (`fA0`, `fA1`) and `β` (`fB0`, `fB1`). -/
def foldPro (m inB outB chA K : ℕ) : List SOp :=
  [.cst fP (toWord inB), .cst fQ (toWord outB), .cst fK (toWord 0), .cst fM (toWord m), .cst fG (toWord 2), .cst f4 (toWord 4), .cst f2 (toWord 2),
    .cst fNn (toWord K), .cst fT (toWord chA), .ld fA0 fT, .op .add fT fT cOne, .ld fA1 fT, .op .add fT fT cOne,
    .ld fB0 fT, .op .add fT fT cOne, .ld fB1 fT]

/-- One position-lane: the loads, `x = k >> m`, `c = α + βx`, `out = b + c·a` (7 products). -/
def foldPre : List SOp :=
  [.ld fa0 fP, .op .add fT fP cOne, .ld fa1 fT, .op .add fT fT cOne, .ld fb0 fT, .op .add fT fT cOne, .ld fb1 fT,
    .op .shr fX fK fM, .mul fc0 fB0 fX, .op .xor fc0 fc0 fA0, .mul fc1 fB1 fX, .op .xor fc1 fc1 fA1,
    .mul ft0 fc0 fa0, .mul ft1 fc1 fa1, .mul ft2 fc0 fa1, .mul ft3 fc1 fa0, .mul ft4 fG ft1,
    .op .xor fV ft0 ft1, .op .xor fV fV fb0, .op .xor fW ft2 ft3, .op .xor fW fW ft4, .op .xor fW fW fb1,
    .op .add fQ1 fQ cOne]

/-- The pointer steps. -/
def foldPost : List SOp := [.op .add fP fP f4, .op .add fQ fQ f2, .op .add fK fK cOne]

/-- The loop body. -/
def foldBody : XIR := .seq (sIR foldPre) (.seq (.store fQ fV) (.seq (.store fQ1 fW) (sIR foldPost)))

/-- **The `E2` fold** of `2^(h+m)` output lanes. -/
def foldIR (h m inB outB chA : ℕ) : XIR :=
  .seq (sIR (foldPro m inB outB chA (2 ^ (h + m)))) (.loopK fC fNn (toWord (2 ^ (h + m))) foldBody)

/-! ## Structure, cost, size -/

theorem wf_foldIR (h m inB outB chA : ℕ) : WF (foldIR h m inB outB chA) := by
  refine ⟨wf_sIR _ ?_, ?_⟩
  · simp +decide [foldPro, SOp.Ok, Trk, regs, fP, fQ, fK, fM, fG, f4, f2, fNn, fT, fA0, fA1, fB0, fB1, cOne]
  · refine ⟨by decide, by decide, ?_, ?_⟩
    · simp only [foldBody, Writes, writes_sIR_iff, not_or, not_exists, not_and]
      refine ⟨?_, by decide, by decide, ?_⟩ <;>
        simp +decide [foldPre, foldPost, SOp.Wr, SOp.dst, SOp.isMul, fC, fP, fT, fa0, fa1, fb0, fb1,
          fX, fc0, fc1, ft0, ft1, ft2, ft3, ft4, fV, fW, fQ1, fQ, fK, cTmp]
    · refine ⟨wf_sIR _ ?_, (by simp only [WF]; decide), (by simp only [WF]; decide), wf_sIR _ ?_⟩
      · simp +decide [foldPre, SOp.Ok, Trk, regs, fP, fT, fa0, fa1, fb0, fb1, fX, fK, fM, fc0, fc1, fB0, fB1,
          fA0, fA1, ft0, ft1, ft2, ft3, ft4, fG, fV, fW, fQ1, fQ, cOne]
      · simp +decide [foldPost, SOp.Ok, Trk, regs, fP, fQ, fK, f4, f2, cOne]

theorem noLoopT_foldIR (h m inB outB chA : ℕ) : NoLoopT (foldIR h m inB outB chA) :=
  ⟨noLoopT_sIR _, noLoopT_sIR _, trivial, trivial, noLoopT_sIR _⟩

theorem outs_foldIR (h m inB outB chA t : ℕ) : outs (foldIR h m inB outB chA) t = 0 := by
  simp [foldIR, foldBody, outs, outs_sIR]

/-- **The fold's exact cost**: `42 + 2^(h+m) · 152` steps. -/
theorem cost_foldIR (h m inB outB chA t : ℕ) (hK : 2 ^ (h + m) < 2 ^ 64) :
    cost (foldIR h m inB outB chA) t = 42 + 2 ^ (h + m) * 152 := by
  simp only [foldIR, foldBody, cost, cost_sIR, toNat_toWord hK]
  simp only [foldPro, foldPre, foldPost, sCost]
  ring

theorem sizeIR_foldIR (h m inB outB chA : ℕ) : sizeIR (foldIR h m inB outB chA) = 196 := by
  simp only [foldIR, foldBody, sizeIR, sizeIR_sIR, foldPro, foldPre, foldPost, sSize]

theorem allBelow_foldIR (h m inB outB chA : ℕ) : AllBelow 248 (foldIR h m inB outB chA) := by
  refine ⟨allBelow_sIR (by norm_num) _ ?_, by decide, by decide, allBelow_sIR (by norm_num) _ ?_,
    (by simp only [AllBelow]; decide), (by simp only [AllBelow]; decide), allBelow_sIR (by norm_num) _ ?_⟩ <;>
  simp +decide [foldPro, foldPre, foldPost, SOp.dst, fP, fQ, fK, fM, fG, f4, f2, fNn, fT, fA0, fA1, fB0, fB1,
    fa0, fa1, fb0, fb1, fX, fc0, fc1, ft0, ft1, ft2, ft3, ft4, fV, fW, fQ1]

/-! ## The fold's semantics -/

/-- **The fold's value at output lane `k`**: `in[2k+1] + (α + β·ptK (k >> m)) · in[2k]`. -/
def foldV (M : Mem) (inB chA m k : ℕ) : E2 :=
  rdE2 M (inB + 4 * k + 2) + (rdE2 M chA + rdE2 M (chA + 2) * algebraMap K E2 (ptK (k / 2 ^ m))) *
    rdE2 M (inB + 4 * k)

/-- The machine's words compute the fold's `E2` components. -/
theorem foldArith (a0 a1 b0 b1 α0 α1 β0 β1 x gw : Word) (hg : wK gw = g) :
    wK ((mulKW (mulKW β0 x ^^^ α0) a0 ^^^ mulKW (mulKW β1 x ^^^ α1) a1) ^^^ b0) =
        ((⟨wK b0, wK b1⟩ : E2) + (⟨wK α0, wK α1⟩ + ⟨wK β0, wK β1⟩ * algebraMap K E2 (wK x)) *
          ⟨wK a0, wK a1⟩).re ∧
      wK (((mulKW (mulKW β0 x ^^^ α0) a1 ^^^ mulKW (mulKW β1 x ^^^ α1) a0) ^^^
          mulKW gw (mulKW (mulKW β1 x ^^^ α1) a1)) ^^^ b1) =
        ((⟨wK b0, wK b1⟩ : E2) + (⟨wK α0, wK α1⟩ + ⟨wK β0, wK β1⟩ * algebraMap K E2 (wK x)) *
          ⟨wK a0, wK a1⟩).im := by
  simp only [wK_xor, mulKW_spec, hg, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul, QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im]
  constructor <;> ring

/-- The registers the position-lane step writes. -/
def preDst : List ℕ := [fa0, fT, fa1, fb0, fb1, fX, fc0, fc1, ft0, ft1, ft2, ft3, ft4, fV, fW, fQ1]

/-- **The position-lane step, pure.** -/
theorem foldPre_run (H f : ℕ → Word) {P Q j m : ℕ} (hP : f fP = toWord P) (hQ : f fQ = toWord Q)
    (hK : f fK = toWord j) (hMm : f fM = toWord m) (h1 : f cOne = 1) (hP2 : P + 3 < 2 ^ 64)
    (hQ2 : Q + 1 < 2 ^ 64) (hj : j < 2 ^ 64) (hm : m < 64) (hPr : regs ≤ P) :
    sLd H foldPre f ∧
    sRun H foldPre f fV = (mulKW (mulKW (f fB0) (toWord (j / 2 ^ m)) ^^^ f fA0) (H P) ^^^
        mulKW (mulKW (f fB1) (toWord (j / 2 ^ m)) ^^^ f fA1) (H (P + 1))) ^^^ H (P + 2) ∧
    sRun H foldPre f fW = ((mulKW (mulKW (f fB0) (toWord (j / 2 ^ m)) ^^^ f fA0) (H (P + 1)) ^^^
        mulKW (mulKW (f fB1) (toWord (j / 2 ^ m)) ^^^ f fA1) (H P)) ^^^
        mulKW (f fG) (mulKW (mulKW (f fB1) (toWord (j / 2 ^ m)) ^^^ f fA1) (H (P + 1)))) ^^^ H (P + 3) ∧
    sRun H foldPre f fQ1 = toWord (Q + 1) ∧
    ∀ r, r ∉ preDst → sRun H foldPre f r = f r := by
  have e1 : XOp.add.eval (toWord P) 1 = toWord (P + 1) := add_one_toWord P
  have e2 : XOp.add.eval (toWord (P + 1)) 1 = toWord (P + 2) := add_one_toWord (P + 1)
  have e3 : XOp.add.eval (toWord (P + 2)) 1 = toWord (P + 3) := add_one_toWord (P + 2)
  have e4 : XOp.add.eval (toWord Q) 1 = toWord (Q + 1) := add_one_toWord Q
  have e5 : XOp.shr.eval (toWord j) (toWord m) = toWord (j / 2 ^ m) := shr_toWord hj hm
  have t0 : (toWord P).toNat = P := toNat_toWord (by omega)
  have t1 : (toWord (P + 1)).toNat = P + 1 := toNat_toWord (by omega)
  have t2 : (toWord (P + 2)).toNat = P + 2 := toNat_toWord (by omega)
  have t3 : (toWord (P + 3)).toNat = P + 3 := toNat_toWord (by omega)
  simp only [regs] at hPr
  replace hP : f 213 = toWord P := hP
  replace hQ : f 214 = toWord Q := hQ
  replace hK : f 212 = toWord j := hK
  replace hMm : f 215 = toWord m := hMm
  replace h1 : f 0 = 1 := h1
  refine ⟨?_, ?_, ?_, ?_, fun r hr ↦ ?_⟩
  · simp only [↓reduceIte, Nat.reduceEqDiff, sLd, foldPre, SOp.LdOk, SOp.step, Function.update_apply, fa0, fT,
      fa1, fb0, fb1, fX, fK, fM, fc0, fc1, fB0, fB1, fA0, fA1, ft0, ft1, ft2, ft3, ft4, fG, fV, fW, fQ1, fQ, fP,
      cOne, regs, hP, h1, e1, e2, e3, t0, t1, t2, t3]
    simp
    omega
  rotate_left 3
  · simp only [preDst, fa0, fT, fa1, fb0, fb1, fX, fc0, fc1, ft0, ft1, ft2, ft3, ft4, fV, fW, fQ1,
      List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16⟩ := hr
    simp [sRun, foldPre, SOp.step, Function.update_apply, fa0, fT, fa1, fb0, fb1, fX, fc0, fc1, ft0, ft1, ft2,
      ft3, ft4, fV, fW, fQ1, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16]
  all_goals simp only [↓reduceIte, Nat.reduceEqDiff, sRun, foldPre, SOp.step, Function.update_apply, fa0, fT,
      fa1, fb0, fb1, fX, fK, fM, fc0, fc1, fB0, fB1, fA0, fA1, ft0, ft1, ft2, ft3, ft4, fG, fV, fW, fQ1, fQ, fP,
      cOne, hP, hQ, hK, hMm, h1, e1, e2, e3, e4, e5, t0, t1, t2, t3, eval_xor]

theorem hasOut_sIR : ∀ os : List SOp, hasOut (sIR os) = false
  | [] => rfl
  | o :: os => by cases o <;> simp [sIR, SOp.ir, hasOut, hasOut_sIR os]

/-- The registers the prologue writes. -/
def proDst : List ℕ := [fP, fQ, fK, fM, fG, f4, f2, fNn, fT, fA0, fA1, fB0, fB1]

/-- **The prologue, pure.** -/
theorem foldPro_run (H f : ℕ → Word) {m inB outB chA K : ℕ} (h1 : f 0 = 1) (hc2 : chA + 3 < 2 ^ 64)
    (hcr : regs ≤ chA) :
    sLd H (foldPro m inB outB chA K) f ∧
    sRun H (foldPro m inB outB chA K) f fP = toWord inB ∧
    sRun H (foldPro m inB outB chA K) f fQ = toWord outB ∧
    sRun H (foldPro m inB outB chA K) f fK = toWord 0 ∧
    sRun H (foldPro m inB outB chA K) f fM = toWord m ∧
    sRun H (foldPro m inB outB chA K) f fG = toWord 2 ∧
    sRun H (foldPro m inB outB chA K) f f4 = toWord 4 ∧
    sRun H (foldPro m inB outB chA K) f f2 = toWord 2 ∧
    sRun H (foldPro m inB outB chA K) f fNn = toWord K ∧
    sRun H (foldPro m inB outB chA K) f fA0 = H chA ∧
    sRun H (foldPro m inB outB chA K) f fA1 = H (chA + 1) ∧
    sRun H (foldPro m inB outB chA K) f fB0 = H (chA + 2) ∧
    sRun H (foldPro m inB outB chA K) f fB1 = H (chA + 3) ∧
    ∀ r, r ∉ proDst → sRun H (foldPro m inB outB chA K) f r = f r := by
  have e1 : XOp.add.eval (toWord chA) 1 = toWord (chA + 1) := add_one_toWord chA
  have e2 : XOp.add.eval (toWord (chA + 1)) 1 = toWord (chA + 2) := add_one_toWord (chA + 1)
  have e3 : XOp.add.eval (toWord (chA + 2)) 1 = toWord (chA + 3) := add_one_toWord (chA + 2)
  have t0 : (toWord chA).toNat = chA := toNat_toWord (by omega)
  have t1 : (toWord (chA + 1)).toNat = chA + 1 := toNat_toWord (by omega)
  have t2 : (toWord (chA + 2)).toNat = chA + 2 := toNat_toWord (by omega)
  have t3 : (toWord (chA + 3)).toNat = chA + 3 := toNat_toWord (by omega)
  simp only [regs] at hcr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun r hr ↦ ?_⟩
  · simp only [↓reduceIte, Nat.reduceEqDiff, sLd, foldPro, SOp.LdOk, SOp.step, Function.update_apply, fP, fQ,
      fK, fM, fG, f4, f2, fNn, fT, fA0, fA1, fB0, fB1, cOne, regs, h1, e1, e2, e3, t0, t1, t2, t3]
    simp
    omega
  rotate_left 12
  · simp only [proDst, fP, fQ, fK, fM, fG, f4, f2, fNn, fT, fA0, fA1, fB0, fB1,
      List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13⟩ := hr
    simp [sRun, foldPro, SOp.step, Function.update_apply, fP, fQ, fK, fM, fG, f4, f2, fNn, fT, fA0, fA1, fB0,
      fB1, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13]
  all_goals simp only [↓reduceIte, Nat.reduceEqDiff, sRun, foldPro, SOp.step, Function.update_apply, fP, fQ,
      fK, fM, fG, f4, f2, fNn, fT, fA0, fA1, fB0, fB1, cOne, h1, e1, e2, e3, t0, t1, t2, t3]

/-- **The pointer steps, pure.** -/
theorem foldPost_run (H f : ℕ → Word) {P Q j : ℕ} (hP : f fP = toWord P) (hQ : f fQ = toWord Q)
    (hK : f fK = toWord j) (h4 : f f4 = toWord 4) (h2 : f f2 = toWord 2) (h1 : f 0 = 1) :
    sLd H foldPost f ∧ sRun H foldPost f fP = toWord (P + 4) ∧ sRun H foldPost f fQ = toWord (Q + 2) ∧
      sRun H foldPost f fK = toWord (j + 1) ∧
      ∀ r, r ≠ fP → r ≠ fQ → r ≠ fK → sRun H foldPost f r = f r := by
  replace hP : f 213 = toWord P := hP
  replace hQ : f 214 = toWord Q := hQ
  replace hK : f 212 = toWord j := hK
  replace h4 : f 236 = toWord 4 := h4
  replace h2 : f 237 = toWord 2 := h2
  have e1 := add_toWord P 4
  have e2 := add_toWord Q 2
  have e3 := add_one_toWord j
  refine ⟨by simp [sLd, foldPost, SOp.LdOk], ?_, ?_, ?_, fun r r1 r2 r3 ↦ ?_⟩
  · simp only [↓reduceIte, Nat.reduceEqDiff, sRun, foldPost, SOp.step, Function.update_apply, fP, fQ, fK, f4,
      f2, cOne, hP, hQ, hK, h4, h2, h1, e1, e2, e3]
  · simp only [↓reduceIte, Nat.reduceEqDiff, sRun, foldPost, SOp.step, Function.update_apply, fP, fQ, fK, f4,
      f2, cOne, hP, hQ, hK, h4, h2, h1, e1, e2, e3]
  · simp only [↓reduceIte, Nat.reduceEqDiff, sRun, foldPost, SOp.step, Function.update_apply, fP, fQ, fK, f4,
      f2, cOne, hP, hQ, hK, h4, h2, h1, e1, e2, e3]
  · simp only [fP, fQ, fK] at r1 r2 r3
    simp [sRun, foldPost, SOp.step, Function.update_apply, fP, fQ, fK, r1, r2, r3]

theorem ok_foldPro (m inB outB chA K : ℕ) : ∀ o ∈ foldPro m inB outB chA K, o.Ok := by
  simp +decide [foldPro, SOp.Ok, Trk, regs, fP, fQ, fK, fM, fG, f4, f2, fNn, fT, fA0, fA1, fB0, fB1, cOne]

theorem ok_foldPre : ∀ o ∈ foldPre, o.Ok := by
  simp +decide [foldPre, SOp.Ok, Trk, regs, fP, fT, fa0, fa1, fb0, fb1, fX, fK, fM, fc0, fc1, fB0, fB1,
    fA0, fA1, ft0, ft1, ft2, ft3, ft4, fG, fV, fW, fQ1, fQ, cOne]

theorem ok_foldPost : ∀ o ∈ foldPost, o.Ok := by
  simp +decide [foldPost, SOp.Ok, Trk, regs, fP, fQ, fK, f4, f2, cOne]

/-- The registers the loop keeps from the prologue. -/
def keepL : List ℕ := [fM, fG, f4, f2, fA0, fA1, fB0, fB1]

theorem trk_of_mem {r : ℕ} (h : r ∈ keepL) : Trk r := by
  simp only [keepL, fM, fG, f4, f2, fA0, fA1, fB0, fB1, List.mem_cons, List.not_mem_nil, or_false] at h
  simp only [Trk, regs]; omega

/-- **The fold on the machine**: output lane `k` is `foldV` of the input heap; the heap outside the output is
kept. -/
theorem foldIR_sem (I : Array Word) (s : St) (hM : Inv s.M) {h m inB outB chA : ℕ} (hm : m < 64)
    (hin : regs ≤ inB) (hin2 : inB + 4 * 2 ^ (h + m) < 2 ^ 64) (hch : regs ≤ chA) (hch2 : chA + 4 < 2 ^ 64)
    (hout : regs ≤ outB) (hout2 : outB + 2 * 2 ^ (h + m) < 2 ^ 64) (hsz : outB + 2 * 2 ^ (h + m) ≤ s.M.size)
    (hdi : inB + 4 * 2 ^ (h + m) ≤ outB ∨ outB + 2 * 2 ^ (h + m) ≤ inB)
    (hdc : chA + 4 ≤ outB ∨ outB + 2 * 2 ^ (h + m) ≤ chA) :
    (∀ k < 2 ^ (h + m), rdE2 (semXIR I (foldIR h m inB outB chA) s).M (outB + 2 * k) =
        foldV s.M inB chA m k) ∧
      (∀ x, regs ≤ x → (x < outB ∨ outB + 2 * 2 ^ (h + m) ≤ x) →
        rd (semXIR I (foldIR h m inB outB chA) s).M x = rd s.M x) ∧
      Inv (semXIR I (foldIR h m inB outB chA) s).M ∧ (semXIR I (foldIR h m inB outB chA) s).o = s.o := by
  set K := 2 ^ (h + m) with hKdef
  have hK : K < 2 ^ 64 := by omega
  have hs := hM.1
  have c1 : rd s.M 0 = 1 := hM.2 0 (by decide)
  simp only [regs] at hin hch hout hs
  suffices H : (∀ k < K, rdE2 (semXIR I (foldIR h m inB outB chA) s).M (outB + 2 * k) =
        foldV s.M inB chA m k) ∧
      (∀ x, regs ≤ x → (x < outB ∨ outB + 2 * K ≤ x) →
        rd (semXIR I (foldIR h m inB outB chA) s).M x = rd s.M x) ∧
      Inv (semXIR I (foldIR h m inB outB chA) s).M by
    exact ⟨H.1, H.2.1, H.2.2, sem_o I _ s (by simp [foldIR, foldBody, hasOut, hasOut_sIR])⟩
  rw [foldIR, semXIR_seq]
  · 
    obtain ⟨p1, p2, p3, -⟩ := sIR_sem I (rd s.M) (foldPro m inB outB chA K) s (rd s.M) hM (ok_foldPro m inB outB chA K)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (foldPro_run (m := m) (inB := inB) (outB := outB) (chA := chA) (K := K) (rd s.M) (rd s.M) c1 (by omega) (by simp only [regs]; omega)).1
    obtain ⟨-, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, -⟩ :=
      foldPro_run (K := K) (inB := inB) (outB := outB) (m := m) (chA := chA) (rd s.M) (rd s.M) c1 (by omega)
        (by simp only [regs]; omega)
    have z0 := size_sIR I (foldPro m inB outB chA K) s
    generalize semXIR I (sIR (foldPro m inB outB chA K)) s = s0 at p1 p2 p3 z0
    have q : ∀ r, Trk r → rd s0.M r = sRun (rd s.M) (foldPro m inB outB chA K) (rd s.M) r := p1
    have hTrk : ∀ r, r < regs → 9 ≤ r → Trk r := fun r h1 h2 ↦ ⟨h1, Or.inr h2⟩
    -- the loop invariant
    let Pinv : ℕ → St → Prop := fun j s' ↦ Inv s'.M ∧ s'.M.size = s.M.size ∧
      rd s'.M fP = toWord (inB + 4 * j) ∧ rd s'.M fQ = toWord (outB + 2 * j) ∧ rd s'.M fK = toWord j ∧
      (∀ r ∈ keepL, rd s'.M r = rd s0.M r) ∧
      (∀ k < j, rdE2 s'.M (outB + 2 * k) = foldV s.M inB chA m k) ∧
      (∀ x, regs ≤ x → (x < outB ∨ outB + 2 * j ≤ x) → rd s'.M x = rd s.M x)
    have hE : ∀ i, i ≠ fC → i ≠ cTmp → rd (entryK fC fNn (toWord K) s0.M) i = rd s0.M i :=
      fun i h1 h2 ↦ entryK_frame _ (Ne.symm h1) (Ne.symm h2)
    have h0 : Pinv 0 ⟨entryK fC fNn (toWord K) s0.M, s0.o⟩ := by
      refine ⟨inv_entryK p3 (by decide), by simp only [size_entryK, z0], ?_, ?_, ?_, fun r hr ↦ ?_,
        fun k hk ↦ absurd hk (Nat.not_lt_zero _), fun x hx _ ↦ ?_⟩ <;> dsimp only
      · rw [hE _ (by decide) (by decide), q _ (hTrk _ (by decide) (by decide)), v1, Nat.mul_zero, Nat.add_zero]
      · rw [hE _ (by decide) (by decide), q _ (hTrk _ (by decide) (by decide)), v2, Nat.mul_zero, Nat.add_zero]
      · rw [hE _ (by decide) (by decide), q _ (hTrk _ (by decide) (by decide)), v3]
      · have := trk_of_mem hr
        rw [hE _ (by simp only [keepL, fM, fG, f4, f2, fA0, fA1, fB0, fB1, List.mem_cons, List.not_mem_nil,
          or_false] at hr; simp only [fC]; omega) (by simp only [Trk, cTmp] at this ⊢; omega)]
      · simp only [regs] at hx
        rw [hE _ (by simp only [fC]; omega) (by simp only [cTmp]; omega), p2 x (by simp only [regs]; omega)]
    have hstep : ∀ j s', j < K → Pinv j s' → Pinv (j + 1) (decS fC (semXIR I foldBody s')) := by
      rintro j s' hj ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩
      have hs' := i1.1
      have k4 : ∀ r ∈ keepL, rd s'.M r = sRun (rd s.M) (foldPro m inB outB chA K) (rd s.M) r :=
        fun r hr ↦ (i6 r hr).trans (q r (trk_of_mem hr))
      have hjK : j + 1 ≤ K := hj
      have hPj : inB + 4 * j + 3 < inB + 4 * K := by omega
      have hQj : outB + 2 * j + 1 < outB + 2 * K := by omega
      obtain ⟨pr0, pr1, pr2, pr3, pr4⟩ := foldPre_run (rd s'.M) (rd s'.M) i3 i4 i5
        ((k4 fM (by simp [keepL])).trans v4) (i1.2 0 (by decide)) (by omega) (by omega) (by omega) hm
        (by simp only [regs]; omega)
      rw [foldBody, semXIR_seq]
      obtain ⟨a1, a2, a3, -⟩ := sIR_sem I (rd s'.M) foldPre s' (rd s'.M) i1 ok_foldPre (fun _ _ ↦ rfl)
        (fun _ _ ↦ rfl) pr0
      have z1 := size_sIR I foldPre s'
      generalize semXIR I (sIR foldPre) s' = s1 at a1 a2 a3 z1
      have nP : ∀ r, Trk r → r ∉ preDst → rd s1.M r = rd s'.M r := fun r hr hn ↦ (a1 r hr).trans (pr4 r hn)
      -- the stores
      rw [semXIR_seq]
      obtain ⟨c1, c2, hM2⟩ := store_sem I s1 a3 (p := fQ) (v := fV) (x := outB + 2 * j) (by decide) (by decide)
        ((nP _ (hTrk _ (by decide) (by decide)) (by decide)).trans i4) (by simp only [regs]; omega) (by omega)
        (by omega)
      have z2 := size_sem I (.store fQ fV) s1
      generalize semXIR I (.store fQ fV) s1 = s2 at c1 c2 hM2 z2
      have hr2 : ∀ r, r < regs → rd s2.M r = if r = cTmp then rd s2.M r else rd s1.M r := fun r hr ↦ by
        split
        · rfl
        · exact c2 r (by simp only [regs] at hr; omega) (by assumption)
      rw [semXIR_seq]
      obtain ⟨d1, d2, hM3⟩ := store_sem I s2 hM2 (p := fQ1) (v := fW) (x := outB + 2 * j + 1) (by decide)
        (by decide) (by rw [c2 _ (by simp only [fQ1]; omega) (by decide), a1 _ (hTrk _ (by decide) (by decide)),
          pr3]) (by simp only [regs]; omega) (by omega) (by omega)
      have z3 := size_sem I (.store fQ1 fW) s2
      generalize semXIR I (.store fQ1 fW) s2 = s3 at d1 d2 hM3 z3
      -- registers of `s3`
      have r3 : ∀ r, Trk r → r ≠ cTmp → rd s3.M r = rd s1.M r := fun r hr hc ↦ by
        rw [d2 r (by simp only [Trk, regs] at hr; omega) hc, c2 r (by simp only [Trk, regs] at hr; omega) hc]
      obtain ⟨po0, po1, po2, po3, po4⟩ := foldPost_run (rd s3.M) (rd s3.M) (P := inB + 4 * j)
        (Q := outB + 2 * j) (j := j)
        (by rw [r3 _ (hTrk _ (by decide) (by decide)) (by decide), nP _ (hTrk _ (by decide) (by decide))
          (by decide), i3])
        (by rw [r3 _ (hTrk _ (by decide) (by decide)) (by decide), nP _ (hTrk _ (by decide) (by decide))
          (by decide), i4])
        (by rw [r3 _ (hTrk _ (by decide) (by decide)) (by decide), nP _ (hTrk _ (by decide) (by decide))
          (by decide), i5])
        (by rw [r3 _ (hTrk _ (by decide) (by decide)) (by decide), nP _ (hTrk _ (by decide) (by decide))
          (by decide), k4 f4 (by simp [keepL]), v6])
        (by rw [r3 _ (hTrk _ (by decide) (by decide)) (by decide), nP _ (hTrk _ (by decide) (by decide))
          (by decide), k4 f2 (by simp [keepL]), v7])
        (hM3.2 0 (by decide))
      obtain ⟨e1, e2, e3, -⟩ := sIR_sem I (rd s3.M) foldPost s3 (rd s3.M) hM3 ok_foldPost (fun _ _ ↦ rfl)
        (fun _ _ ↦ rfl) po0
      have z4 := size_sIR I foldPost s3
      generalize semXIR I (sIR foldPost) s3 = s4 at e1 e2 e3 z4
      have hd : ∀ x, x ≠ fC → rd (decS fC s4).M x = rd s4.M x := fun x hx ↦ rd_decS (Ne.symm hx) _
      -- the heap after the body
      have hH : ∀ x, regs ≤ x → x ≠ outB + 2 * j → x ≠ outB + 2 * j + 1 →
          rd (decS fC s4).M x = rd s'.M x := fun x hx h1 h2 ↦ by
        simp only [regs] at hx
        rw [hd x (by simp only [fC]; omega), e2 x (by simp only [regs]; omega),
          d2 x h2 (by simp only [cTmp]; omega), c2 x h1 (by simp only [cTmp]; omega), a2 x (by simp only [regs]; omega)]
      have v0 : rd (decS fC s4).M (outB + 2 * j) = rd s1.M fV := by
        rw [hd _ (by simp only [fC]; omega), e2 _ (by simp only [regs]; omega),
          d2 _ (by omega) (by simp only [cTmp]; omega), c1]
      have w0 : rd (decS fC s4).M (outB + 2 * j + 1) = rd s1.M fW := by
        rw [hd _ (by simp only [fC]; omega), e2 _ (by simp only [regs]; omega), d1,
          c2 _ (by simp only [fW]; omega) (by decide)]
      have hin' : ∀ i < 4, rd s'.M (inB + 4 * j + i) = rd s.M (inB + 4 * j + i) := fun i hi ↦
        i8 _ (by simp only [regs]; omega) (by omega)
      refine ⟨inv_decS e3 (by decide), by rw [size_decS, z4, z3, z2, z1, i2], ?_, ?_, ?_, fun r hr ↦ ?_,
        fun k hk ↦ ?_, fun x hx hx' ↦ ?_⟩
      · rw [hd _ (by decide), e1 _ (hTrk _ (by decide) (by decide)), po1]; congr 1
      · rw [hd _ (by decide), e1 _ (hTrk _ (by decide) (by decide)), po2]; congr 1
      · rw [hd _ (by decide), e1 _ (hTrk _ (by decide) (by decide)), po3]
      · have ht := trk_of_mem hr
        simp only [keepL, fM, fG, f4, f2, fA0, fA1, fB0, fB1, List.mem_cons, List.not_mem_nil, or_false] at hr
        rw [hd _ (by simp only [fC]; omega), e1 _ ht, po4 _ (by simp only [fP]; omega) (by simp only [fQ]; omega)
          (by simp only [fK]; omega), r3 _ ht (by simp only [cTmp]; omega), nP _ ht (by
            simp only [preDst, fa0, fT, fa1, fb0, fb1, fX, fc0, fc1, ft0, ft1, ft2, ft3, ft4, fV, fW, fQ1,
              List.mem_cons, List.not_mem_nil, or_false]; omega), i6 r (by
            simp only [keepL, fM, fG, f4, f2, fA0, fA1, fB0, fB1, List.mem_cons, List.not_mem_nil, or_false]
            omega)]
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
        · have h1 := i7 k hk
          simp only [rdE2, rdK] at h1 ⊢
          rw [hH _ (by simp only [regs]; omega) (by omega) (by omega),
            hH _ (by simp only [regs]; omega) (by omega) (by omega), h1]
        · simp only [rdE2, rdK]
          rw [v0, w0, a1 _ (hTrk _ (by decide) (by decide)), a1 _ (hTrk _ (by decide) (by decide)), pr1, pr2]
          have g0 := k4 fA0 (by simp [keepL])
          have g1 := k4 fA1 (by simp [keepL])
          have g2 := k4 fB0 (by simp [keepL])
          have g3 := k4 fB1 (by simp [keepL])
          have g4 := k4 fG (by simp [keepL])
          rw [v9] at g0; rw [v10] at g1; rw [v11] at g2; rw [v12] at g3; rw [v5] at g4
          rw [g0, g1, g2, g3, g4]
          have x0 := hin' 0 (by norm_num)
          have x1 := hin' 1 (by norm_num)
          have x2 := hin' 2 (by norm_num)
          have x3 := hin' 3 (by norm_num)
          simp only [Nat.add_zero] at x0
          rw [x0, x1, x2, x3]
          obtain ⟨f1, f2⟩ := foldArith (rd s.M (inB + 4 * k)) (rd s.M (inB + 4 * k + 1))
            (rd s.M (inB + 4 * k + 2)) (rd s.M (inB + 4 * k + 3)) (rd s.M chA) (rd s.M (chA + 1))
            (rd s.M (chA + 2)) (rd s.M (chA + 3)) (toWord (k / 2 ^ m)) (toWord 2) rfl
          rw [f1, f2]
          rfl
      · rw [hH x hx (by omega) (by omega), i8 x hx (by omega)]
    have hfin := loopK_run I foldBody Pinv s0 p3 (c := fC) (n := fNn) (K := K) (by decide) (by decide)
      (by decide) ((q _ (hTrk _ (by decide) (by decide))).trans v8) hK h0 hstep
    obtain ⟨f1, -, -, -, -, -, f7, f8⟩ := hfin
    exact ⟨f7, fun x hx hx' ↦ f8 x hx hx', f1⟩


/-! ## The loader of a round's folded word (X7a's interface: round in register 248, lane in 249) -/

/-- A loader register. -/ def lT : ℕ := 239
/-- A loader register. -/ def lU : ℕ := 240
/-- X7a's round register. -/ def xR : ℕ := 248
/-- X7a's lane register. -/ def xQ : ℕ := 249

/-- The loader's prologue: `lU := M[tb + 2r]` (base), `yStr := M[tb + 2r + 1]` (row stride), `ySr := base + q`,
`yDs := yA B ℓ`. -/
def ldPro (tb B ℓ : ℕ) : List SOp :=
  [.op .add lT xR xR, .cst lU (toWord tb), .op .add lT lT lU, .ld lU lT, .op .add lT lT cOne, .ld yStr lT,
    .op .add ySr lU xQ, .cst yDs (toWord (yA B ℓ))]

/-- **The loader** of `K`-lane `q` of round `r`'s word: `2^ℓ` words `base + q + occ·p`. -/
def ldF (tb B ℓ : ℕ) : XIR := .seq (sIR (ldPro tb B ℓ)) (mcpLoop (2 ^ ℓ))

/-- Round `r`'s word base in the table at `tb`. -/
def tbBase (M : Mem) (tb r : ℕ) : ℕ := (rd M (tb + 2 * r)).toNat
/-- Round `r`'s row stride in the table at `tb`. -/
def tbOcc (M : Mem) (tb r : ℕ) : ℕ := (rd M (tb + 2 * r + 1)).toNat

/-- **The lane values the loader writes**: word `q` of every row of round `r`'s word. -/
def ysF (M₀ : Mem) (tb r q p : ℕ) : BF64 := rdK M₀ (tbBase M₀ tb r + q + tbOcc M₀ tb r * p)

theorem toWord_toNat (w : Word) : toWord w.toNat = w := BitVec.eq_of_toNat_eq (toNat_toWord w.isLt)

/-- The registers the loader's prologue writes. -/
def ldDst : List ℕ := [lT, lU, yStr, ySr, yDs]

/-- **The loader's prologue, pure.** -/
theorem ldPro_run (H f : ℕ → Word) {tb B ℓ r q : ℕ} (hR : f xR = toWord r) (hQ : f xQ = toWord q)
    (h1 : f 0 = 1) (htb : regs ≤ tb) (h64 : tb + 2 * r + 2 < 2 ^ 64) :
    sLd H (ldPro tb B ℓ) f ∧ sRun H (ldPro tb B ℓ) f ySr = toWord ((H (tb + 2 * r)).toNat + q) ∧
      sRun H (ldPro tb B ℓ) f yStr = toWord (H (tb + 2 * r + 1)).toNat ∧
      sRun H (ldPro tb B ℓ) f yDs = toWord (yA B ℓ) := by
  replace hR : f 248 = toWord r := hR
  replace hQ : f 249 = toWord q := hQ
  have e1 : XOp.add.eval (toWord r) (toWord r) = toWord (2 * r) := by
    rw [add_toWord]; congr 1; omega
  have e2 : XOp.add.eval (toWord (2 * r)) (toWord tb) = toWord (tb + 2 * r) := by
    rw [add_toWord]; congr 1; omega
  have e3 : XOp.add.eval (toWord (tb + 2 * r)) 1 = toWord (tb + 2 * r + 1) := add_one_toWord _
  have e4 : XOp.add.eval (H (tb + 2 * r)) (toWord q) = toWord ((H (tb + 2 * r)).toNat + q) := by
    conv_lhs => rw [← toWord_toNat (H (tb + 2 * r))]
    exact add_toWord _ _
  have t0 : (toWord (tb + 2 * r)).toNat = tb + 2 * r := toNat_toWord (by omega)
  have t1 : (toWord (tb + 2 * r + 1)).toNat = tb + 2 * r + 1 := toNat_toWord (by omega)
  simp only [regs] at htb
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [↓reduceIte, Nat.reduceEqDiff, sLd, ldPro, SOp.LdOk, SOp.step, Function.update_apply, lT, lU, xR,
      xQ, yStr, ySr, yDs, cOne, regs, hR, hQ, h1, e1, e2, e3, t0, t1]
    simp
    omega
  all_goals simp only [↓reduceIte, Nat.reduceEqDiff, sRun, ldPro, SOp.step, Function.update_apply, lT, lU, xR,
      xQ, yStr, ySr, yDs, cOne, hR, hQ, h1, e1, e2, e3, e4, t0, t1, toWord_toNat]

theorem ok_ldPro (tb B ℓ : ℕ) : ∀ o ∈ ldPro tb B ℓ, o.Ok := by
  simp +decide [ldPro, SOp.Ok, Trk, regs, lT, lU, xR, xQ, yStr, ySr, yDs, cOne]

theorem wf_mcpLoop (n : ℕ) : WF (mcpLoop n) := by
  simp +decide [mcpLoop, mcpBody, WF, Writes, Prim.dst, ySr, yDs, yStr, yV, yC, yN, cTmp, regs]

theorem wf_ldF (tb B ℓ : ℕ) : WF (ldF tb B ℓ) := ⟨wf_sIR _ (ok_ldPro tb B ℓ), wf_mcpLoop _⟩

theorem noLoopT_ldF (tb B ℓ : ℕ) : NoLoopT (ldF tb B ℓ) :=
  ⟨noLoopT_sIR _, by simp [mcpLoop, mcpBody, NoLoopT]⟩

theorem outs_ldF (tb B ℓ t : ℕ) : outs (ldF tb B ℓ) t = 0 := by
  simp [ldF, outs, outs_sIR, mcpLoop, mcpBody]

theorem hasOut_ldF (tb B ℓ : ℕ) : hasOut (ldF tb B ℓ) = false := by
  simp [ldF, hasOut, hasOut_sIR, mcpLoop, mcpBody]

/-- **The loader's exact cost**: `28 + 13·2^ℓ`. -/
theorem cost_ldF (tb B ℓ t : ℕ) (hℓ : 2 ^ ℓ < 2 ^ 64) : cost (ldF tb B ℓ) t = 28 + 13 * 2 ^ ℓ := by
  simp only [ldF, cost, cost_sIR, ldPro, sCost, mcpLoop, mcpBody, blkSteps, List.length_cons, List.length_nil,
    toNat_toWord hℓ]
  norm_num; ring

theorem sizeIR_ldF (tb B ℓ : ℕ) : sizeIR (ldF tb B ℓ) = 42 := by
  simp only [ldF, sizeIR, sizeIR_sIR, ldPro, sSize, mcpLoop, mcpBody, blkSteps, List.length_cons,
    List.length_nil]
  norm_num

theorem allBelow_ldF (tb B ℓ : ℕ) : AllBelow 248 (ldF tb B ℓ) := by
  refine ⟨allBelow_sIR (by norm_num) _ ?_, ?_⟩
  · simp +decide [ldPro, SOp.dst, lT, lU, yStr, ySr, yDs]
  · simp +decide [mcpLoop, mcpBody, AllBelow, Prim.dst, ySr, yDs, yV, yC, yN, cTmp]

/-- **The loader is a part within `ldCap`** (`ℓ ≤ 21`). -/
theorem ldF_part (tb B : ℕ) {ℓ : ℕ} (hℓ : ℓ ≤ 21) : PartOk (ldF tb B ℓ) ldCap where
  wf := wf_ldF ..
  noLoopT := noLoopT_ldF ..
  outs t := outs_ldF _ _ _ t
  cost t := by
    have hp : 2 ^ ℓ ≤ 2 ^ 21 := Nat.pow_le_pow_right (by norm_num) hℓ
    rw [cost_ldF _ _ _ t (lt_of_le_of_lt hp (by norm_num)), ldCap]
    omega

/-- **X7a's loader obligation**: with round `r` and lane `q` in registers 248, 249, `ldF` meets `LoadOkB` with
the lane values `ysF M₀ tb r q`, when the table entry and the rows it names lie in the heap below `B`. -/
theorem ldF_ok (I : Array Word) {tb B ℓ r q : ℕ} (M₀ : Mem) (htb : regs ≤ tb) (htb2 : tb + 2 * r + 2 ≤ B)
    (hocc : tbOcc M₀ tb r ≤ 4096) (hsr : regs ≤ tbBase M₀ tb r + q)
    (hsrc : ∀ p < 2 ^ ℓ, tbBase M₀ tb r + q + tbOcc M₀ tb r * p < B) (h64 : fdEnd B ℓ < 2 ^ 64) :
    LoadOkB I (.seq (.blk [.const 248 (toWord r), .const 249 (toWord q)]) (ldF tb B ℓ)) ℓ B M₀ (ysF M₀ tb r q) := by
  intro s hM hsz h0
  have hs := hM.1
  have eY : yA B ℓ = B + 4096 + 2 ^ ℓ := rfl
  have eE : fdEnd B ℓ = B + 4096 + 11 * 2 ^ ℓ := rfl
  simp only [regs] at hs htb hsr
  have hpos : 0 < 2 ^ ℓ := pow_pos (by norm_num) ℓ
  rw [semXIR_seq]
  -- the round and lane registers
  have w0 : WF (.blk [.const 248 (toWord r), .const 249 (toWord q)]) := by
    simp +decide [WF, Prim.dst]
  have hM0 := inv_sem I w0 hM
  have z0 := size_sem I (.blk [.const 248 (toWord r), .const 249 (toWord q)]) s
  have r0 : rd (semXIR I (.blk [.const 248 (toWord r), .const 249 (toWord q)]) s).M xR = toWord r ∧
      rd (semXIR I (.blk [.const 248 (toWord r), .const 249 (toWord q)]) s).M xQ = toWord q := by
    rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run, xR, xQ]
    exact ⟨by rw [rd_set_ne (by decide), rd_set_self (by omega)], by rw [rd_set_self (by simp; omega)]⟩
  have k0 : ∀ x, regs ≤ x → rd (semXIR I (.blk [.const 248 (toWord r), .const 249 (toWord q)]) s).M x =
      rd s.M x := fun x hx ↦ rd_blk_of_not_dst I _ s (by simp only [regs] at hx; simp [Prim.dst]; omega)
  have o0 : (semXIR I (.blk [.const 248 (toWord r), .const 249 (toWord q)]) s).o = s.o := rfl
  generalize semXIR I (.blk [.const 248 (toWord r), .const 249 (toWord q)]) s = s0 at hM0 z0 r0 k0 o0
  have hB0 : ∀ x, regs ≤ x → x < B → rd s0.M x = rd M₀ x := fun x hx hxB ↦ (k0 x hx).trans (h0 x hx hxB)
  -- the prologue
  have eb : rd s0.M (tb + 2 * r) = rd M₀ (tb + 2 * r) := hB0 _ (by simp only [regs]; omega) (by omega)
  have eo : rd s0.M (tb + 2 * r + 1) = rd M₀ (tb + 2 * r + 1) := hB0 _ (by simp only [regs]; omega) (by omega)
  have hsrc0 := hsrc 0 hpos
  have hsrcL := hsrc (2 ^ ℓ - 1) (by omega)
  have hmul : tbOcc M₀ tb r * 2 ^ ℓ = tbOcc M₀ tb r * (2 ^ ℓ - 1) + tbOcc M₀ tb r := by
    rw [← Nat.mul_succ]; congr 1; omega
  obtain ⟨pr0, pr1, pr2, pr3⟩ := ldPro_run (tb := tb) (B := B) (ℓ := ℓ) (rd s0.M) (rd s0.M) r0.1 r0.2 (hM0.2 0 (by decide))
    (by simp only [regs]; omega) (by omega)
  rw [ldF, semXIR_seq]
  obtain ⟨a1, a2, a3, a4⟩ := sIR_sem I (rd s0.M) (ldPro tb B ℓ) s0 (rd s0.M) hM0 (ok_ldPro tb B ℓ)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) pr0
  have z1 := size_sIR I (ldPro tb B ℓ) s0
  generalize semXIR I (sIR (ldPro tb B ℓ)) s0 = s1 at a1 a2 a3 a4 z1
  rw [eb] at pr1; rw [eo] at pr2
  have hT : ∀ r, r < regs → 9 ≤ r → Trk r := fun r h1 h2 ↦ ⟨h1, Or.inr h2⟩
  obtain ⟨c1, c2, c3⟩ := mcpLoop_sem I s1 a3 (n := 2 ^ ℓ) (src := tbBase M₀ tb r + q) (str := tbOcc M₀ tb r)
    (dst := yA B ℓ) (by omega) (by omega) (by simp only [regs]; omega) (by omega) (by omega)
    (fun i hi ↦ Or.inl (by have := hsrc i hi; omega)) (fun i hi ↦ by simp only [regs]; omega)
    ((a1 _ (hT _ (by decide) (by decide))).trans pr1) ((a1 _ (hT _ (by decide) (by decide))).trans pr3)
    ((a1 _ (hT _ (by decide) (by decide))).trans pr2)
  refine ⟨fun j hj ↦ ?_, c3, ?_, fun x hx hx' ↦ ?_⟩
  · simp only [rdK, ysF]
    rw [c1 j hj, a2 _ (by have := hsrc j hj; simp only [regs]; omega), hB0 _ (by simp only [regs]; omega)
      (hsrc j hj)]
  · rw [sem_o I _ s1 (by simp [hasOut, mcpLoop, mcpBody]), a4, o0]
  · rw [c2 x (keepC_of_regs hx) hx', a2 x hx, k0 x hx]


/-! ## The fold and the loader on position-major words -/

theorem bitsToNat_cons' {m : ℕ} (b : Bool) (u : Fin m → Bool) :
    bitsToNat (Fin.cons b u : Fin (m + 1) → Bool) = b.toNat + 2 * bitsToNat u := by
  simp only [bitsToNat, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, pow_zero,
    mul_one, Fin.val_succ, pow_succ, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **The fold of a position-major word is W1's `foldQ`** (`domE h`, the challenges at `chA`, `chA + 2`). -/
theorem foldIR_holds (I : Array Word) (s : St) (hM : Inv s.M) {h m inB outB chA : ℕ} (hh : h ≤ 64)
    (hm : m < 64) (hin : regs ≤ inB) (hin2 : inB + 4 * 2 ^ (h + m) < 2 ^ 64) (hch : regs ≤ chA)
    (hch2 : chA + 4 < 2 ^ 64) (hout : regs ≤ outB) (hout2 : outB + 2 * 2 ^ (h + m) < 2 ^ 64)
    (hsz : outB + 2 * 2 ^ (h + m) ≤ s.M.size) (hdi : inB + 4 * 2 ^ (h + m) ≤ outB ∨ outB + 2 * 2 ^ (h + m) ≤ inB)
    (hdc : chA + 4 ≤ outB ∨ outB + 2 * 2 ^ (h + m) ≤ chA) {W : Wd E2 (2 ^ h) (m + 1)} {α β : E2}
    (hW : HoldsW s.M inB h (m + 1) W) (hα : rdE2 s.M chA = α) (hβ : rdE2 s.M (chA + 2) = β) :
    HoldsW (semXIR I (foldIR h m inB outB chA) s).M outB h m (foldQ (domE h hh) α β W) := by
  intro p u
  have hu := bitsToNat_lt u
  have hp := p.isLt
  have hk : (p : ℕ) * 2 ^ m + bitsToNat u < 2 ^ (h + m) := by
    rw [pow_add]
    have : ((p : ℕ) + 1) * 2 ^ m ≤ 2 ^ h * 2 ^ m := Nat.mul_le_mul_right _ hp
    rw [Nat.add_mul, one_mul] at this
    omega
  rw [(foldIR_sem I s hM hm hin hin2 hch hch2 hout hout2 hsz hdi hdc).1 _ hk, foldV, hα, hβ, foldQ]
  have h0 := hW p (Fin.cons false u)
  have h1 := hW p (Fin.cons true u)
  rw [bitsToNat_cons'] at h0 h1
  have e2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
  rw [e2] at h0 h1
  have ediv : ((p : ℕ) * 2 ^ m + bitsToNat u) / 2 ^ m = p := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hu, Nat.zero_add]
  rw [ediv]
  simp only [Bool.toNat_false, Bool.toNat_true, Nat.zero_add] at h0 h1
  rw [show inB + 4 * ((p : ℕ) * 2 ^ m + bitsToNat u) = inB + 2 * (p * (2 * 2 ^ m) + 2 * bitsToNat u) by ring,
    show inB + 2 * ((p : ℕ) * (2 * 2 ^ m) + 2 * bitsToNat u) + 2 =
      inB + 2 * (p * (2 * 2 ^ m) + (1 + 2 * bitsToNat u)) by ring, h0, h1]
  rfl

theorem coord0_E2 (z : E2) : basisE2.coord 0 z = z.re := by
  simp [basisE2, Module.Basis.coord_apply]

theorem coord1_E2 (z : E2) : basisE2.coord 1 z = z.im := by
  simp [basisE2, Module.Basis.coord_apply]

/-- **The loader's lane values on a position-major word**: with round `r`'s table entry `(buf, 2^(m+1))`, lane
`2⟨u⟩ + i` at position `p` is component `i` of `W u p`. -/
theorem ysF_coord {M₀ : Mem} {tb r buf h m : ℕ} {W : Wd E2 (2 ^ h) m} (hW : HoldsW M₀ buf h m W)
    (hb : tbBase M₀ tb r = buf) (ho : tbOcc M₀ tb r = 2 * 2 ^ m) (u : Fin m → Bool) (p : Fin (2 ^ h)) :
    ysF M₀ tb r (2 * bitsToNat u) p = basisE2.coord 0 (W u p) ∧
      ysF M₀ tb r (2 * bitsToNat u + 1) p = basisE2.coord 1 (W u p) := by
  have h0 := hW p u
  rw [coord0_E2, coord1_E2, ← h0]
  simp only [ysF, hb, ho, rdE2]
  constructor
  · congr 1; ring
  · congr 1; ring

end Lvm6.X

end ScopeLvm6XDescFold

section ScopeSubfield32XDescDec





set_option autoImplicit false
set_option maxRecDepth 6000
namespace Lvm6.Subfield32.X
open Lvm6.X

open RecursionFast Polynomial Finset Lvm.Nb Lvm.X LeanVM.Parameters LeanVM.Protocol.Whir

/-! ## The two Lvm6.Subfield32.Whir.novel bases -/

theorem subW_ptK (v : ℕ) : subW Lvm6.Subfield32.point v = Lvm6.Subfield32.Whir.vanishing v := by
  rw [subW, Lvm6.Subfield32.Whir.vanishing]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [sub_eq_add_neg, ← C_neg, CharTwo.neg_eq]
  all_goals rfl

theorem normW_ptK (v : ℕ) : Lvm.Nb.normW Lvm6.Subfield32.point v = Lvm6.Subfield32.Whir.normVanishing v := by
  rw [Lvm.Nb.normW, Lvm6.Subfield32.Whir.normVanishing, subW_ptK]
  congr 3
  rw [Lvm6.Subfield32.Whir.vanishing, eval_prod, Lvm6.Subfield32.Whir.vanishingAt]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  simp only [eval_add, eval_X, eval_C]
  all_goals rfl

/-- **X's Lvm6.Subfield32.Whir.novel basis at `Lvm6.Subfield32.point` is leanVM's.** -/
theorem novelX_ptK {x : ℕ} (hx : x < 2 ^ 64) : novelX Lvm6.Subfield32.point x = Lvm6.Subfield32.Whir.novel x := by
  rw [novelX_eq_bitProd Lvm6.Subfield32.point hx, bitProd, bitSel, Lvm6.Subfield32.Whir.novel]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  split_ifs
  · exact normW_ptK i
  · rfl

/-- **X4's `novM Lvm6.Subfield32.point` is W1's `Lvm6.Subfield32.Deployed.novelF`.** -/
theorem novM_eq_novelF {F : Type} [Field F] [Algebra K F] {x : ℕ} (hx : x < 2 ^ 64) :
    (novM Lvm6.Subfield32.point x : F[X]) = Lvm6.Subfield32.Deployed.novelF x := by
  rw [novM, novelX_ptK hx]

theorem novel_two_pow_add {κ y : ℕ} (hκ : κ < 64) (hy : y < 2 ^ κ) :
    Lvm6.Subfield32.Whir.novel (2 ^ κ + y) = Lvm6.Subfield32.Whir.novel y * Lvm6.Subfield32.Whir.normVanishing κ := by
  have hyκ : y.testBit κ = false := Nat.testBit_lt_two_pow hy
  have hb : ∀ i, i ≠ κ → (2 ^ κ + y).testBit i = y.testBit i := by
    intro i hi
    rcases Nat.lt_or_gt_of_ne hi with h | h
    · exact Nat.testBit_two_pow_add_gt h y
    · have h2 : 2 ^ (κ + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) h
      rw [pow_succ] at h2
      have h3 : y < 2 ^ i := by omega
      rw [Nat.testBit_lt_two_pow (show 2 ^ κ + y < 2 ^ i by omega), Nat.testBit_lt_two_pow h3]
  have hk : (2 ^ κ + y).testBit κ = true := by rw [Nat.testBit_two_pow_add_eq, hyκ]; rfl
  rw [Lvm6.Subfield32.Whir.novel, Lvm6.Subfield32.Whir.novel, ← Finset.mul_prod_erase _ _ (mem_range.2 hκ),
    ← Finset.mul_prod_erase (range 64) _ (mem_range.2 hκ), if_pos hk, hyκ, if_neg Bool.false_ne_true, one_mul,
    mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun i hi ↦ by rw [hb i (Finset.ne_of_mem_erase hi)]

section Msg

variable {F : Type} [Field F] [Algebra K F]

theorem novelF_two_pow_add {κ y : ℕ} (hκ : κ < 64) (hy : y < 2 ^ κ) :
    (Lvm6.Subfield32.Deployed.novelF (2 ^ κ + y) : F[X]) =
      Lvm6.Subfield32.Deployed.vanF κ * (C (algebraMap K F (Lvm6.Subfield32.Whir.vanishingAt κ (Lvm6.Subfield32.Whir.basisVec κ))⁻¹) * Lvm6.Subfield32.Deployed.novelF y) := by
  simp only [Lvm6.Subfield32.Deployed.novelF, Lvm6.Subfield32.Deployed.vanF, novel_two_pow_add hκ hy, Lvm6.Subfield32.Whir.normVanishing, Polynomial.map_mul,
    Polynomial.map_C]
  ring

/-- **The low message of a polynomial in the Lvm6.Subfield32.Whir.novel basis**: its coefficients below `2^κ`. -/
theorem lowMsgF_sum_novelF {κ m : ℕ} (hκ : κ < 64) (hm : m ≤ 2 ^ κ) (c : ℕ → F) (u : Fin κ → Bool) :
    Lvm6.Subfield32.Deployed.lowMsgF κ (∑ x ∈ range (2 ^ κ + m), C (c x) * Lvm6.Subfield32.Deployed.novelF x) u = c (bitsToNat u) := by
  rw [Finset.sum_range_add]
  have hlow : ∑ x ∈ range (2 ^ κ), C (c x) * (Lvm6.Subfield32.Deployed.novelF x : F[X]) =
      Lvm6.Subfield32.Deployed.msgPolyF κ (fun v ↦ c (bitsToNat v)) := by
    show _ = ∑ v, c (bitsToNat v) • Lvm6.Subfield32.Deployed.novelF (bitsToNat v)
    rw [← Fin.sum_univ_eq_sum_range (fun x ↦ C (c x) * (Lvm6.Subfield32.Deployed.novelF x : F[X])),
      ← (bitsEquiv κ).sum_comp]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [bitsEquiv_val, Polynomial.smul_eq_C_mul]
  have hhigh : ∑ x ∈ range m, C (c (2 ^ κ + x)) * (Lvm6.Subfield32.Deployed.novelF (2 ^ κ + x) : F[X]) =
      Lvm6.Subfield32.Deployed.vanF κ * ∑ x ∈ range m, C (c (2 ^ κ + x)) *
        (C (algebraMap K F (Lvm6.Subfield32.Whir.vanishingAt κ (Lvm6.Subfield32.Whir.basisVec κ))⁻¹) * Lvm6.Subfield32.Deployed.novelF x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [novelF_two_pow_add hκ (lt_of_lt_of_le (mem_range.1 hx) hm)]
    ring
  rw [hlow, hhigh, Lvm6.Subfield32.Deployed.lowMsgF_msgPolyF_add hκ.le]

end Msg
end Lvm6.Subfield32.X

end ScopeSubfield32XDescDec
end BroadPackedBundle0220

section BroadPackedBundle0224Part1
section ScopeLvm6XGlueRep
-- lvm6 EXG (DP6 §2 item 2, the algebra): the start of a level's descent as novel-basis coefficients. A mid level
-- starts from W1's candidate `cand hi U` of the next level's decoded tuple `U` (`TailIface.cand` of `tailE2`): its
-- coefficients are `U`'s lanes' low parts interleaved (coefficient `L + 2^ℓ'·y` is lane `L`'s coefficient `y`), then
-- the high part `hi` (`candC`, `rep_cand`); the final level starts from `fpolyE κ ℓ s`, whose coefficients are `s`
-- (`rep_fpoly`). New.


/-!
# The level glue's algebra

* `laneOf ℓ' x`: the lane of coefficient `x` (its low `ℓ'` bits); **`candC κ ℓ' Tc hi`**: below `2^κ`, coefficient
  `x` is `Tc (laneOf ℓ' x) (x / 2^ℓ')`; then `hi`.
* **`rep_cand`**: `RepT d' Tc U` (`d' = 2^κ' − 1 + ℓ'`) ⟹ `RepT (2^κ − 1 + ℓ) (candC κ ℓ' Tc hi) (cand hi U)` for
  W1's `tailE2` (`κ = ko + 1 = ℓ' + κ'`).
* **`rep_fpoly`**: `RepT (2^κ − 1 + ℓ) (fun _ x ↦ s.getD x 0) (fpolyE κ ℓ s)`.
-/

set_option autoImplicit false

namespace Lvm6.X

open Polynomial Finset LeanVM.Parameters LeanVM.Protocol.Whir Lvm6.Whir Lvm.X

/-- The lane of coefficient `x`: its low `ℓ'` bits. -/
def laneOf (ℓ' x : ℕ) : Fin ℓ' → Bool := fun j ↦ x.testBit j

theorem bitsToNat_laneOf (ℓ' x : ℕ) : bitsToNat (laneOf ℓ' x) = x % 2 ^ ℓ' := by
  have h := bitsToNat_testBit (κ := ℓ') (j := x % 2 ^ ℓ') (Nat.mod_lt _ (Nat.two_pow_pos ℓ'))
  rw [← h]
  congr 1
  funext j
  rw [laneOf, Nat.testBit_mod_two_pow, decide_eq_true j.isLt, Bool.true_and]

/-- **The candidate's coefficients**: lane `x mod 2^ℓ'`'s coefficient `x / 2^ℓ'` below `2^κ`, then the high part. -/
def candC {ℓ' : ℕ} (κ : ℕ) (Tc : CT E2 ℓ') (hi : List E2) : CT E2 0 := fun _ x ↦
  if x < 2 ^ κ then Tc (laneOf ℓ' x) (x / 2 ^ ℓ') else hi.getD (x - 2 ^ κ) 0

/-- Reindexing a cube point along `n = n'`. -/
theorem bitsToNat_cast {n n' : ℕ} (h : n = n') (w : Fin n' → Bool) :
    bitsToNat (fun i : Fin n ↦ w (Fin.cast h i)) = bitsToNat w := by
  unfold bitsToNat
  exact Fintype.sum_equiv (finCongr h) _ _ fun i ↦ by simp

/-- **A cube point split**: `⟨w⟩ = ⟨w|_{< a}⟩ + 2^a·⟨w|_{≥ a}⟩`. -/
theorem bitsToNat_split {a b : ℕ} (w : Fin (a + b) → Bool) :
    bitsToNat w = bitsToNat (fun i : Fin a ↦ w (Fin.castAdd b i)) +
      2 ^ a * bitsToNat (fun j : Fin b ↦ w (Fin.natAdd a j)) := by
  unfold bitsToNat
  rw [Fin.sum_univ_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Fin.coe_natAdd, pow_add]
  ring

/-- A polynomial held as coefficients below `d + 1 = 2^κ + m` (X's `novM ptK`) as W1's `novelF` sum. -/
theorem rep_sum_novelF {m d : ℕ} {Tc : CT E2 m} {T : Tup E2 m} (hR : RepT d Tc T) (u : Fin m → Bool)
    (hd : d + 1 ≤ 2 ^ 64) :
    T u = ∑ x ∈ range (d + 1), C (Tc u x) * Lvm6.Whir.novelF x := by
  have hR' : ∀ u, T u = ∑ x : Fin (d + 1), C (Tc u x) * (Lvm.Nb.novM ptK x : E2[X]) := hR
  rw [hR' u, Fin.sum_univ_eq_sum_range (fun x : ℕ ↦ C (Tc u x) * (Lvm.Nb.novM ptK x : E2[X])) (d + 1)]
  exact Finset.sum_congr rfl fun x hx ↦ by
    rw [novM_eq_novelF (F := E2) (lt_of_lt_of_le (mem_range.1 hx) hd)]

/-- **The low part of a decoded lane** is its first `2^κ'` coefficients. -/
theorem lowMsg_rep {m κ' ℓ' : ℕ} {Tc : CT E2 m} {U : Tup E2 m} (hκ : κ' < 64) (hℓ : ℓ' ≤ 2 ^ κ')
    (hR : RepT (2 ^ κ' - 1 + ℓ') Tc U) (u : Fin m → Bool) (v : Fin κ' → Bool) :
    lowMsgF κ' (U u) v = Tc u (bitsToNat v) := by
  have h1 : 1 ≤ 2 ^ κ' := Nat.one_le_two_pow
  have h64 : 2 ^ κ' + ℓ' ≤ 2 ^ 64 := by
    have : 2 ^ κ' ≤ 2 ^ 63 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e : (2 : ℕ) ^ 64 = 2 * 2 ^ 63 := by norm_num
    omega
  rw [rep_sum_novelF hR u (by omega), show 2 ^ κ' - 1 + ℓ' + 1 = 2 ^ κ' + ℓ' by omega,
    lowMsgF_sum_novelF hκ hℓ]

/-- The message polynomial of `v ↦ c ⟨v⟩` is the novel-basis sum of `c` below `2^κ`. -/
theorem msgPolyF_eq_sum (κ : ℕ) (c : ℕ → E2) :
    Lvm6.Whir.msgPolyF κ (fun v ↦ c (bitsToNat v)) = ∑ x ∈ range (2 ^ κ), C (c x) * Lvm6.Whir.novelF x := by
  show ∑ v, c (bitsToNat v) • Lvm6.Whir.novelF (bitsToNat v) = _
  rw [← Fin.sum_univ_eq_sum_range (fun x ↦ C (c x) * (Lvm6.Whir.novelF x : E2[X])),
    ← (bitsEquiv κ).sum_comp]
  exact Finset.sum_congr rfl fun v _ ↦ by rw [bitsEquiv_val, Polynomial.smul_eq_C_mul]

/-- The high part as novel-basis coefficients `2^κ … 2^κ + ℓ − 1`. -/
theorem highF_eq_sum {κ ℓ : ℕ} (hκ : κ < 64) (hℓ : ℓ ≤ 2 ^ κ) (c : ℕ → E2) :
    highF κ ℓ (List.ofFn fun s : Fin ℓ ↦ c (2 ^ κ + s)) =
      ∑ s ∈ range ℓ, C (c (2 ^ κ + s)) * Lvm6.Whir.novelF (2 ^ κ + s) := by
  rw [highF, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs' := mem_range.1 hs
  have e : (List.ofFn fun s : Fin ℓ ↦ c (2 ^ κ + s)).getD s 0 = c (2 ^ κ + s) := by
    rw [List.getD_eq_getElem _ _ (by simpa using hs'), List.getElem_ofFn]
  rw [e, Lvm6.Whir.novelF, Lvm6.Whir.novelF, novel_two_pow_add hκ (by omega), Polynomial.map_mul, vanNF]
  ring

/-- `highF` reads only the first `ℓ` entries. -/
theorem highF_take (κ ℓ : ℕ) (hi : List E2) :
    highF κ ℓ hi = highF κ ℓ (List.ofFn fun s : Fin ℓ ↦ hi.getD s 0) := by
  unfold highF
  refine congrArg (vanNF κ * ·) (Finset.sum_congr rfl fun s hs ↦ ?_)
  have hs' := mem_range.1 hs
  rw [List.getD_eq_getElem (List.ofFn fun s : Fin ℓ ↦ hi.getD s 0) 0 (by simpa using hs'), List.getElem_ofFn]

/-- **A polynomial `P_g + Ŵ_κ·Σ hi_s X_s`** as novel-basis coefficients: `g` below `2^κ`, then `hi`. -/
theorem msg_high_rep {κ ℓ : ℕ} (hκ : κ < 64) (hℓ : ℓ ≤ 2 ^ κ) (c : ℕ → E2) (hi : List E2)
    (hc : ∀ s < ℓ, c (2 ^ κ + s) = hi.getD s 0) :
    Lvm6.Whir.msgPolyF κ (fun v ↦ c (bitsToNat v)) + highF κ ℓ hi =
      ∑ x : Fin (2 ^ κ - 1 + ℓ + 1), C (c x) * (Lvm.Nb.novM ptK x : E2[X]) := by
  have h1 : 1 ≤ 2 ^ κ := Nat.one_le_two_pow
  have h64 : 2 ^ κ + ℓ ≤ 2 ^ 64 := by
    have : 2 ^ κ ≤ 2 ^ 63 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e : (2 : ℕ) ^ 64 = 2 * 2 ^ 63 := by norm_num
    omega
  rw [Fin.sum_univ_eq_sum_range (fun x : ℕ ↦ C (c x) * (Lvm.Nb.novM ptK x : E2[X])) (2 ^ κ - 1 + ℓ + 1),
    show 2 ^ κ - 1 + ℓ + 1 = 2 ^ κ + ℓ by omega, Finset.sum_range_add, msgPolyF_eq_sum]
  have hhi : highF κ ℓ hi = highF κ ℓ (List.ofFn fun s : Fin ℓ ↦ c (2 ^ κ + s)) := by
    rw [highF_take]; exact congrArg (highF κ ℓ) (List.ofFn_inj.2 (funext fun s ↦ (hc s s.isLt).symm))
  rw [hhi, highF_eq_sum hκ hℓ]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact Finset.sum_congr rfl fun x hx ↦ by
      rw [novM_eq_novelF (F := E2) (lt_of_lt_of_le (mem_range.1 hx) (by omega))]
  · exact Finset.sum_congr rfl fun x hx ↦ by
      rw [novM_eq_novelF (F := E2) (by have := mem_range.1 hx; omega)]

/-- **The final level's start**: the coefficients of `fpolyE κ ℓ s` are `s`. -/
theorem rep_fpoly {κ ℓ : ℕ} (hκ : κ < 64) (hℓ : ℓ ≤ 2 ^ κ) (s : List E2) :
    RepT (2 ^ κ - 1 + ℓ) (fun _ x ↦ s.getD x 0) (fpolyE κ ℓ s) := by
  intro u
  show Lvm6.Whir.msgPolyF κ (fun v ↦ s.getD (bitsToNat v) 0) + highF κ ℓ (s.drop (2 ^ κ)) = _
  exact msg_high_rep hκ hℓ (fun x ↦ s.getD x 0) _ fun j _ ↦ by simp [List.getD_eq_getElem?_getD]

/-- **A mid level's start**: `RepT` of the next level's decoded tuple `U` gives `RepT` of `cand hi U` with the
interleaved coefficients `candC`. -/
theorem rep_cand {ko ℓ h κ' ℓ' h' kq t c : ℕ} (hκ : 0 + ℓ' + κ' = ko + 1) (hko : ko + 1 < 64) (hℓ : 1 ≤ ℓ)
    (hℓ' : ℓ ≤ 64) (hh : h ≤ 64) (hh' : h' ≤ 64) (hc : 0 < c) (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c)
    (hℓκ : ℓ ≤ 2 ^ (ko + 1)) (hℓ'κ : ℓ' ≤ 2 ^ κ') {Tc : CT E2 (0 + ℓ')} {U : Tup E2 (0 + ℓ')}
    (hR : RepT (2 ^ κ' - 1 + ℓ') Tc U) (hi : List E2) :
    RepT (2 ^ (ko + 1) - 1 + ℓ) (candC (ko + 1) Tc hi)
      ((tailE2 ko ℓ h κ' ℓ' h' kq t c hκ hko hℓ hℓ' hh hh' hc hch ht).cand hi U) := by
  intro u
  show Lvm6.Whir.msgPolyF (ko + 1) (keyE κ' ℓ' ko hκ U) + highF (ko + 1) ℓ hi = _
  have hk : keyE κ' ℓ' ko hκ U = fun v ↦ candC (ko + 1) Tc hi u (bitsToNat v) := by
    funext w
    have hlt := bitsToNat_lt w
    have hsplit := bitsToNat_split (fun i : Fin (0 + ℓ' + κ') ↦ w (Fin.cast hκ i))
    rw [bitsToNat_cast hκ w] at hsplit
    have hlane : laneOf (0 + ℓ') (bitsToNat w) = fun j ↦ w (finCongr hκ (finSumFinEquiv (Sum.inl j))) := by
      funext j
      rw [laneOf, finSumFinEquiv_apply_left, finCongr_apply]
      exact testBit_bitsToNat w (Fin.cast hκ (Fin.castAdd κ' j))
    have hlow : bitsToNat w / 2 ^ (0 + ℓ') =
        bitsToNat fun j : Fin κ' ↦ w (finCongr hκ (finSumFinEquiv (Sum.inr j))) := by
      rw [hsplit, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt (bitsToNat_lt _), zero_add]
      rfl
    simp only [candC, hlt, ↓reduceIte, hlane, hlow]
    exact lowMsg_rep (by omega) hℓ'κ hR _ _
  rw [hk]
  exact msg_high_rep hko hℓκ (candC (ko + 1) Tc hi u) hi fun s hs ↦ by
    simp only [candC, show ¬ 2 ^ (ko + 1) + s < 2 ^ (ko + 1) by omega, ↓reduceIte, Nat.add_sub_cancel_left]

end Lvm6.X

end ScopeLvm6XGlueRep

section ScopeLvm6XDescBuild
-- lvm6 X7b (X6b §4 item 1): the descent's agreement-set builder. Per round: encode the previous round's
-- decoded coefficients (every `K`-lane `q` of the folded word, column `colB + str·q`) at the `2^ℓ` points with the
-- forward NTT, compare with the folded word (a round table gives its base and row stride, as for the loaders),
-- and list the first `d + 3` agreeing positions at `sA B`. New.


/-!
# The agreement-set builder

* **`sbIR N ℓ B colB str d tS K`**: the round `r` (register 248) names, at `tS + 2r`, the folded word's base and
  row stride `occ` (= its `K`-lane count, `≤ K`); the builder builds the basis table, clears a flag row, and per
  lane `q < occ` copies column `q`'s first `d + 1` coefficients into a zero-padded row, runs `fwdNIR` and ORs
  `row[j] ⊕ word(q, j)` into flag `j`; then it lists the positions `j < 2^ℓ` with flag `0`, at most `d + 3` of them,
  at `sA B`. Scratch: the FD1 workspace `[yA, fdEnd)` (flags, row, table), which `lamIR`/`laneIR` overwrite.
* **F-X7b-1**: X6b's `SbOk` lets the builder write `S` only: no heap scratch, so no encoder (an NTT needs a row).
  **`SbOkW`** also lets it write `[sA + |S|, fdEnd B ℓ)`; **`roundX_semW`** is X6b's `roundX_semB` with `SbOkW`
  (same conclusion: the round reads `S` and the heap below `B` only).
* **`sbSpec`**: the list the builder writes (the first `d + 3` positions where every lane's encoding agrees with
  the word), `sbSpec_eq_agreeS`-ready form; structure (`wf`, `noLoopT`, `outs`, `AllBelow 248`), exact cost
  `cost_sbIR`, size `sizeIR_sbIR`.
-/

set_option autoImplicit false

namespace Lvm6.X

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset

attribute [local irreducible] entryK storeM

/-! ## The weak builder specification and the round with it -/

/-- **The agreement-set builder, with scratch**: from a state satisfying `Pre` (heap of `fdEnd B ℓ` words), it writes
`S` at `sA B`, may change `[sA B + |S|, fdEnd B ℓ)`, and keeps every other heap word, `Inv` and the output. -/
def SbOkW (I : Array Word) (sb : XIR) (B ℓ : ℕ) (S : List ℕ) (Pre : St → Prop) : Prop :=
  ∀ s : St, Pre s → Inv s.M → fdEnd B ℓ ≤ s.M.size →
    (∀ i < S.length, rd (semXIR I sb s).M (sA B + i) = toWord (S.getD i 0)) ∧
    Inv (semXIR I sb s).M ∧ (semXIR I sb s).o = s.o ∧
    ∀ x, regs ≤ x → (x < sA B ∨ fdEnd B ℓ ≤ x) → rd (semXIR I sb s).M x = rd s.M x

theorem SbOk.sbOkW {I : Array Word} {sb : XIR} {B ℓ : ℕ} {S : List ℕ} {Pre : St → Prop}
    (h : SbOk I sb B S Pre) (hS : S.length ≤ 2 ^ ℓ) : SbOkW I sb B ℓ S Pre := by
  intro s hP hM _
  obtain ⟨a1, a2, a3, a4⟩ := h s hP hM
  have eS : sA B = B + 4096 := rfl
  have eE : fdEnd B ℓ = B + 4096 + 11 * 2 ^ ℓ := rfl
  exact ⟨a1, a2, a3, fun x hx hx' ↦ a4 x hx (by omega)⟩

/-- **A round of `descX6` on the machine** with a builder that uses the FD1 workspace (`SbOkW`). -/
theorem roundX_semW (I : Array Word) (s : St) (hM : Inv s.M) {N ℓ B colB str : ℕ} {r : RoundX} {S : List ℕ}
    {Pre : St → Prop} (hP : Pre s) (hsb : SbOkW I r.sb B ℓ S Pre) (hmS : S.length = r.m) (M₀ : Mem)
    (ys : ℕ → ℕ → BF64) (hN : ℓ + 1 ≤ N) (hN64 : N ≤ 64) (hB : regs ≤ B) (hm : S.length ≤ 2 ^ ℓ)
    (hSn : ∀ j ∈ S, j < 2 ^ ℓ) (hcol : fdEnd B ℓ ≤ colB) (hstr : 2 ^ ℓ ≤ str) (h64 : colB + str * r.n < 2 ^ 64)
    (hsz : colB + str * r.n ≤ s.M.size) (h0 : ∀ x, regs ≤ x → x < B → rd s.M x = rd M₀ x)
    (hld : ∀ q < r.n, LoadOkB I (r.ld q) ℓ B M₀ (ys q)) :
    (∀ q < r.n, ∀ x < 2 ^ ℓ, rdK (semXIR I (roundX N ℓ B colB str r) s).M (colB + str * q + x) =
        fd1 N ℓ S (ys q) x) ∧
      Inv (semXIR I (roundX N ℓ B colB str r) s).M ∧ (semXIR I (roundX N ℓ B colB str r) s).o = s.o ∧
      ∀ x, regs ≤ x → (x < B ∨ (fdEnd B ℓ ≤ x ∧ x < colB) ∨ colB + str * r.n ≤ x) →
        rd (semXIR I (roundX N ℓ B colB str r) s).M x = rd s.M x := by
  have eS : sA B = B + 4096 := rfl
  have eE : fdEnd B ℓ = B + 4096 + 11 * 2 ^ ℓ := rfl
  obtain ⟨a1, a2, a3, a4⟩ := hsb s hP hM (by omega)
  have z1 := size_sem I r.sb s
  have h01 : ∀ x, regs ≤ x → x < B → rd (semXIR I r.sb s).M x = rd M₀ x := fun x hx hxB ↦ by
    rw [a4 x hx (Or.inl (by omega)), h0 x hx hxB]
  rw [roundX, semXIR_seq, ← hmS]
  generalize semXIR I r.sb s = s1 at a1 a2 a3 a4 z1 h01
  obtain ⟨b1, b2, b3, b4⟩ := roundIR_semB I s1 a2 r.ld M₀ ys hN hN64 hB hm hSn a1 hcol hstr h64
    (by rw [z1]; exact hsz) h01 hld
  refine ⟨b1, b2, b3.trans a3, fun x hx hx' ↦ ?_⟩
  rw [b4 x hx (by omega), a4 x hx (by omega)]

/-! ## The program -/

/-- A builder register. -/ def bT : ℕ := 190
/-- A builder register. -/ def bU : ℕ := 191
/-- The folded word's base. -/ def bBase : ℕ := 192
/-- Its row stride (= its `K`-lane count). -/ def bOcc : ℕ := 193
/-- The lane `q`. -/ def bQ : ℕ := 194
/-- The word pointer. -/ def bP : ℕ := 195
/-- The row pointer. -/ def bR : ℕ := 196
/-- The flag pointer. -/ def bF : ℕ := 197
/-- A word. -/ def bv : ℕ := 198
/-- An encoded value. -/ def be : ℕ := 199
/-- A flag. -/ def bf : ℕ := 200
/-- The listing test. -/ def bz : ℕ := 201
/-- The count test. -/ def bl : ℕ := 202
/-- The list pointer. -/ def bS : ℕ := 203
/-- The position `j`. -/ def bJ : ℕ := 204
/-- The count of listed positions. -/ def bCnt : ℕ := 205
/-- The list's length bound `d + 3`. -/ def bDm : ℕ := 206
/-- Zero. -/ def bZ0 : ℕ := 207
/-- The lane loop's counter. -/ def bC1 : ℕ := 241
/-- The inner loops' counter. -/ def bC2 : ℕ := 242
/-- The inner loops' count. -/ def bN2 : ℕ := 243

/-- The flags (`2^ℓ` words). -/ def flA (B ℓ : ℕ) : ℕ := yA B ℓ
/-- The encoded row (`2^ℓ` words). -/ def rwA (B ℓ : ℕ) : ℕ := yA B ℓ + 2 ^ ℓ
/-- The basis table (`N²` words). -/ def tbA' (B ℓ : ℕ) : ℕ := yA B ℓ + 2 * 2 ^ ℓ

/-- One position of a lane: `flag[j] |= row[j] ⊕ word(q, j)`. -/
def cmpBody : XIR :=
  .seq (sIR [.ld bv bP, .ld be bR, .op .xor bv bv be, .ld bf bF, .op .or bf bf bv])
    (.seq (.store bF bf) (sIR [.op .add bP bP bOcc, .op .add bR bR cOne, .op .add bF bF cOne]))

/-- **One lane `q`**: column `q`'s first `d + 1` coefficients, zero-padded, encoded (`fwdNIR`), compared. -/
def laneB (N ℓ B colB str d : ℕ) : XIR :=
  .seq (sIR [.cst bU (toWord str), .op .mul bT bQ bU, .cst bU (toWord colB), .op .add ySr bT bU,
      .cst yStr (toWord 1), .cst yDs (toWord (rwA B ℓ))])
    (.seq (mcpLoop (d + 1))
    (.seq (zeroIR (2 ^ ℓ - (d + 1)) (rwA B ℓ + (d + 1)))
    (.seq (.blk [.const rA0 (toWord (rwA B ℓ))])
    (.seq (fwdNIR N ℓ (tbA' B ℓ))
    (.seq (sIR [.op .add bP bBase bQ, .cst bF (toWord (flA B ℓ)), .cst bR (toWord (rwA B ℓ)),
        .cst bN2 (toWord (2 ^ ℓ))])
    (.seq (.loopK bC2 bN2 (toWord (2 ^ ℓ)) cmpBody)
      (sIR [.op .add bQ bQ cOne])))))))

/-- One position of the listing: if `flag[j] = 0` and fewer than `d + 3` are listed, `M[sA + cnt] := j`. -/
def scanBody : XIR :=
  .seq (sIR [.ld bf bF, .op .eq bz bf bZ0, .op .ltu bl bCnt bDm, .op .and bz bz bl])
    (.seq (.ite bz (.seq (.store bS bJ) (sIR [.op .add bS bS cOne, .op .add bCnt bCnt cOne])) (.blk []))
      (sIR [.op .add bF bF cOne, .op .add bJ bJ cOne]))

/-- The listing of the agreeing positions. -/
def scanIR (ℓ B d : ℕ) : XIR :=
  .seq (sIR [.cst bF (toWord (flA B ℓ)), .cst bJ (toWord 0), .cst bCnt (toWord 0), .cst bS (toWord (sA B)),
      .cst bDm (toWord (d + 3)), .cst bZ0 (toWord 0), .cst bN2 (toWord (2 ^ ℓ))])
    (.loopK bC2 bN2 (toWord (2 ^ ℓ)) scanBody)

/-- The builder's prologue: round `r`'s word (`tS + 2r`: base, row stride), `q := 0`. -/
def sbPro (tS : ℕ) : List SOp :=
  [.op .add bT xR xR, .cst bU (toWord tS), .op .add bT bT bU, .ld bBase bT, .op .add bT bT cOne, .ld bOcc bT,
    .cst bQ (toWord 0)]

/-- **The agreement-set builder** (lanes `q < occ ≤ K`). -/
def sbIR (N ℓ B colB str d tS K : ℕ) : XIR :=
  .seq (sIR (sbPro tS)) (.seq (wtabNIR N (tbA' B ℓ)) (.seq (zeroIR (2 ^ ℓ) (flA B ℓ))
    (.seq (.loopK bC1 bOcc (toWord K) (laneB N ℓ B colB str d)) (scanIR ℓ B d))))

/-! ## Structure, cost, size -/

theorem allBelow_mcpLoop (n : ℕ) : AllBelow 80 (mcpLoop n) := by
  simp +decide [mcpLoop, mcpBody, AllBelow, Prim.dst, ySr, yDs, yV, yC, yN, cTmp]

theorem allBelow_zeroIR (n dst : ℕ) : AllBelow 80 (zeroIR n dst) := by
  simp +decide [zeroIR, zeroBody, AllBelow, Prim.dst, yDs, yV, yC, yN, cTmp]

theorem allBelow_sbIR (N ℓ B colB str d tS K : ℕ) : AllBelow 248 (sbIR N ℓ B colB str d tS K) := by
  have w := allBelow_mono (show 187 ≤ 248 by decide) (allBelow_wtabNIR N (tbA' B ℓ))
  have f := allBelow_mono (show 187 ≤ 248 by decide) (allBelow_fwdNIR N ℓ (tbA' B ℓ))
  refine ⟨allBelow_sIR (by norm_num) _ (by simp +decide [sbPro, SOp.dst, bT, bU, bBase, bOcc, bQ]), w,
    allBelow_mono (by decide) (allBelow_zeroIR _ _), ⟨by decide, by decide, ?_⟩, ?_⟩
  · refine ⟨allBelow_sIR (by norm_num) _ (by simp +decide [SOp.dst, bU, bT, ySr, yStr, yDs]),
      allBelow_mono (by decide) (allBelow_mcpLoop _), allBelow_mono (by decide) (allBelow_zeroIR _ _),
      by simp +decide [AllBelow, Prim.dst, rA0], f,
      allBelow_sIR (by norm_num) _ (by simp +decide [SOp.dst, bP, bF, bR, bN2]), ⟨by decide, by decide, ?_⟩,
      allBelow_sIR (by norm_num) _ (by simp +decide [SOp.dst, bQ])⟩
    exact ⟨allBelow_sIR (by norm_num) _ (by simp +decide [SOp.dst, bv, be, bf]), by simp [AllBelow, cTmp],
      allBelow_sIR (by norm_num) _ (by simp +decide [SOp.dst, bP, bR, bF])⟩
  · refine ⟨allBelow_sIR (by norm_num) _ (by simp +decide [SOp.dst, bF, bJ, bCnt, bS, bDm, bZ0, bN2]),
      by decide, by decide, ?_⟩
    exact ⟨allBelow_sIR (by norm_num) _ (by simp +decide [SOp.dst, bf, bz, bl]),
      ⟨⟨by simp [AllBelow, cTmp], allBelow_sIR (by norm_num) _ (by simp +decide [SOp.dst, bS, bCnt])⟩,
        by simp [AllBelow]⟩, allBelow_sIR (by norm_num) _ (by simp +decide [SOp.dst, bF, bJ])⟩

theorem noLoopT_sbIR (N ℓ B colB str d tS K : ℕ) : NoLoopT (sbIR N ℓ B colB str d tS K) := by
  simp [sbIR, laneB, scanIR, scanBody, cmpBody, NoLoopT, noLoopT_sIR, mcpLoop, mcpBody, zeroIR, zeroBody,
    noLoopT_wtabNIR, noLoopT_fwdNIR]

theorem outs_sbIR (N ℓ B colB str d tS K t : ℕ) : outs (sbIR N ℓ B colB str d tS K) t = 0 := by
  simp [sbIR, laneB, scanIR, scanBody, cmpBody, outs, outs_sIR, mcpLoop, mcpBody, zeroIR, zeroBody,
    outs_wtabNIR, outs_fwdNIR]

theorem wf_sbIR (N ℓ B colB str d tS K : ℕ) : WF (sbIR N ℓ B colB str d tS K) := by
  have nf1 : ¬ Writes (fwdNIR N ℓ (tbA' B ℓ)) bC1 := nw_of_allBelow (by decide) (allBelow_fwdNIR ..)
  have nm : ∀ n, ¬ Writes (mcpLoop n) bC1 := fun n ↦ nw_of_allBelow (by decide) (allBelow_mcpLoop n)
  have nz : ∀ n a, ¬ Writes (zeroIR n a) bC1 := fun n a ↦ nw_of_allBelow (by decide) (allBelow_zeroIR n a)
  refine ⟨wf_sIR _ (by simp +decide [sbPro, SOp.Ok, Trk, regs, bT, bU, bBase, bOcc, bQ, xR, cOne]),
    wf_wtabNIR .., wf_zeroIR .., ⟨⟨by decide, by decide, by decide⟩, by decide, ?_, ?_⟩, ?_⟩
  · simp only [laneB, Writes, writes_sIR_iff, not_or]
    refine ⟨by simp +decide [SOp.Wr, SOp.dst, SOp.isMul, bU, bT, ySr, yStr, yDs, bC1], nm _, nz _ _,
      by simp +decide [Prim.dst, rA0, bC1], nf1, by simp +decide [SOp.Wr, SOp.dst, SOp.isMul, bP, bF, bR, bN2, bC1],
      ⟨by decide, by decide, ?_⟩, by simp +decide [SOp.Wr, SOp.dst, SOp.isMul, bQ, bC1]⟩
    simp only [cmpBody, Writes, writes_sIR_iff, not_or]
    refine ⟨by simp +decide [SOp.Wr, SOp.dst, SOp.isMul, bv, be, bf, bC1], by decide,
      by simp +decide [SOp.Wr, SOp.dst, SOp.isMul, bP, bR, bF, bC1]⟩
  · refine ⟨wf_sIR _ (by simp +decide [SOp.Ok, Trk, regs, bU, bT, bQ, ySr, yStr, yDs]), wf_mcpLoop _,
      wf_zeroIR .., by simp +decide [WF, Prim.dst, rA0], wf_fwdNIR .., wf_sIR _ (by
        simp +decide [SOp.Ok, Trk, regs, bP, bBase, bQ, bF, bR, bN2]), ⟨⟨by decide, by decide, by decide⟩,
        by decide, ?_, ?_⟩, wf_sIR _ (by simp +decide [SOp.Ok, Trk, regs, bQ, cOne])⟩
    · simp only [cmpBody, Writes, writes_sIR_iff, not_or]
      refine ⟨by simp +decide [SOp.Wr, SOp.dst, SOp.isMul, bv, be, bf, bC2], by decide,
        by simp +decide [SOp.Wr, SOp.dst, SOp.isMul, bP, bR, bF, bC2]⟩
    · exact ⟨wf_sIR _ (by simp +decide [SOp.Ok, Trk, regs, bv, be, bf, bP, bR, bF]), by simp only [WF]; decide,
        wf_sIR _ (by simp +decide [SOp.Ok, Trk, regs, bP, bR, bF, bOcc, cOne])⟩
  · refine ⟨wf_sIR _ (by simp +decide [SOp.Ok, Trk, regs, bF, bJ, bCnt, bS, bDm, bZ0, bN2]),
      ⟨by decide, by decide, by decide⟩, by decide, ?_, ?_⟩
    · simp +decide [scanBody, Writes, writes_sIR_iff, SOp.Wr, SOp.dst, SOp.isMul, bf, bz, bl, bS, bCnt, bF, bJ,
        bC2, cTmp]
    · exact ⟨wf_sIR _ (by simp +decide [SOp.Ok, Trk, regs, bf, bF, bz, bZ0, bl, bCnt, bDm]),
        ⟨⟨by simp only [WF]; decide, wf_sIR _ (by simp +decide [SOp.Ok, Trk, regs, bS, bCnt, cOne])⟩,
          by simp [WF]⟩, wf_sIR _ (by simp +decide [SOp.Ok, Trk, regs, bF, bJ, cOne])⟩

/-- The cost of one lane. -/
def laneBCost (N ℓ d : ℕ) : ℕ :=
  13 + (10 + 13 * (d + 1)) + (14 + 9 * (2 ^ ℓ - (d + 1))) + 1 +
    (14 + ℓ * ((67 + 14 * N) * 2 ^ (ℓ - 1) + 27)) + 9 + (8 + 2 ^ ℓ * 27) + 3 + 7

/-- **The builder's cost** (exact): the table, the flag clear, `K` lanes, the listing. -/
def sbCost (N ℓ d K : ℕ) : ℕ :=
  15 + (29 + 13 * N + (N - 1) * (1077 + 45 * N)) + (14 + 9 * 2 ^ ℓ) + (8 + K * (laneBCost N ℓ d + 3)) +
    (15 + (8 + 2 ^ ℓ * 30)) + 5

theorem cost_sbIR (N ℓ B colB str d tS K t : ℕ) (hN : N < 2 ^ 64) (hℓ : 2 ^ ℓ < 2 ^ 64) (hd : d + 1 < 2 ^ 64)
    (hK : K < 2 ^ 64) :
    cost (sbIR N ℓ B colB str d tS K) t = sbCost N ℓ d K := by
  have h1 : 2 ^ (ℓ - 1) < 2 ^ 64 := lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le ℓ 1)) hℓ
  have hℓ' : ℓ < 2 ^ 64 := lt_of_lt_of_le (Nat.lt_two_pow_self) hℓ.le
  have h2 : 2 ^ ℓ - (d + 1) < 2 ^ 64 := lt_of_le_of_lt (Nat.sub_le _ _) hℓ
  simp only [sbIR, laneB, scanIR, scanBody, cmpBody, sbPro, cost, cost_sIR, sCost, cost_wtabNIR N _ t hN,
    cost_zeroIR _ _ t hℓ, cost_zeroIR _ _ t h2, cost_fwdNIR N ℓ _ t hN h1 hℓ', mcpLoop, mcpBody, blkSteps,
    List.length_cons, List.length_nil, toNat_toWord hℓ, toNat_toWord hd, toNat_toWord hK, sbCost, laneBCost]
  norm_num
  ring

/-- **The builder's size**: evaluated: `1,523` statements (the table `wtabNIR` and `fwdNIR` included); the lanes and
positions are loops, so the size does not grow with them. -/
theorem sizeIR_sbIR_le (N ℓ B colB str d tS K : ℕ) :
    sizeIR (sbIR N ℓ B colB str d tS K) ≤ 400 + sizeIR (wtabNIR N (tbA' B ℓ)) +
      sizeIR (fwdNIR N ℓ (tbA' B ℓ)) := by
  simp [sbIR, laneB, scanIR, scanBody, cmpBody, sbPro, sizeIR, sizeIR_sIR, sSize, zeroIR, zeroBody,
    mcpLoop, mcpBody, blkSteps]
  omega

/-! ## What the builder lists -/

/-- Lane `q`'s encoding: the forward NTT of column `q`'s first `d + 1` words, zero-padded. -/
noncomputable def encRow (M : Mem) (N ℓ colB str d q : ℕ) : ℕ → BF64 :=
  fwdRun ptK N ℓ (fun x ↦ if x < d + 1 then rdK M (colB + str * q + x) else 0)

/-- Position `j` agrees: every lane's encoding equals word `q` of row `j` of round `r`'s folded word. -/
def GoodB (M : Mem) (N ℓ colB str d tS r j : ℕ) : Prop :=
  ∀ q < tbOcc M tS r, encRow M N ℓ colB str d q j = rdK M (tbBase M tS r + q + tbOcc M tS r * j)

/-- **The list the builder writes**: the first `d + 3` agreeing positions below `2^ℓ`. -/
noncomputable def sbSpec (M : Mem) (N ℓ colB str d tS r : ℕ) : List ℕ := by
  classical
  exact ((List.range (2 ^ ℓ)).filter fun j ↦ decide (GoodB M N ℓ colB str d tS r j)).take (d + 3)

end Lvm6.X

end ScopeLvm6XDescBuild
end BroadPackedBundle0224Part1

section BroadPackedBundle0231
section ScopeLvm6XDescSbL
-- lvm6 X8a (X7b §3 item 1): the agreement-set builder's lanes on the machine. A `loopK` whose count
-- register holds `m ≤ K` runs `m` times (`loopK_runLe`); one lane `q` of `sbIR` ORs `word(q, j) ⊕ enc_q(j)` into
-- flag `j` (`laneB_sem`), so after `q` lanes flag `j` is zero iff lanes `< q` agree at `j` (`FlagInv`). New.


/-!
# The builder's lanes

* **`entryK_min`**, **`loopK_runLe`**: the `loopK` counter is `min(M[n], K)`; with `M[n] = m ≤ K` the loop runs
  `m` times (the builder's lane loop: `occ ≤ K` lanes, `K` charged).
* **`cmpLoop_sem`**: the comparison loop of a lane, `flag[j] := flag[j] ||| (word[j] ⊕ row[j])`.
* **`laneB_sem`**: one lane (copy of the column's `d + 1` coefficients, zero pad, `fwdNIR`, comparison) keeps
  `SrcEq` (the heap outside `[sA B, fdEnd B ℓ)`), the basis table, and advances `FlagInv` from `q` to `q + 1`.
-/

set_option autoImplicit false

namespace Lvm6.X

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset

/-! ## `loopK` with a count below its bound -/

/-- The `loopK` counter when the count register holds `m ≤ K`. -/
theorem entryK_min {c n m K : ℕ} {M : Mem} (hM : Inv M) (hc : 4 < c) (hcr : c < regs) (hn : n ≠ c)
    (hnT : n ≠ cTmp) (hN : rd M n = toWord m) (hmK : m ≤ K) (hK : K < 2 ^ 64) :
    rd (entryK c n (toWord K) M) c = toWord m := by
  have hs := hM.1
  simp only [regs] at hs hcr
  have hm : m < 2 ^ 64 := lt_of_le_of_lt hmK hK
  unfold entryK; dsimp only
  have h1 : rd (M.setIfInBounds c (toWord K)) n = toWord m := by rw [rd_set_ne (Ne.symm hn), hN]
  have h2 : rd (M.setIfInBounds c (toWord K)) c = toWord K := rd_set_self (by omega)
  rw [h1, h2]
  have hsz : cTmp < (M.setIfInBounds c (toWord K)).size := by simp only [size_set, cTmp]; omega
  rcases Nat.lt_or_ge m K with h | h
  · have hl : XOp.ltu.eval (toWord m) (toWord K) = 1 := by
      simp only [XOp.eval, (toWord_lt_toWord hm hK).2 h, if_true]
    have h3 : rd ((M.setIfInBounds c (toWord K)).setIfInBounds cTmp 1) cTmp = 1 := rd_set_self hsz
    have h4 : rd ((M.setIfInBounds c (toWord K)).setIfInBounds cTmp 1) n = toWord m := by
      rw [rd_set_ne (by simp only [cTmp] at hnT ⊢; omega), h1]
    rw [hl, h3, if_neg (by decide), h4, rd_set_self (by simp only [size_set]; omega)]
    simp only [XOp.eval, BitVec.or_self]
  · have e : m = K := le_antisymm hmK h
    subst e
    have hl : XOp.ltu.eval (toWord m) (toWord m) = 0 := by simp [XOp.eval]
    rw [hl, rd_set_self hsz, if_pos rfl, rd_set_ne (by simp only [cTmp]; omega), h2]

attribute [local irreducible] entryK storeM

/-- **A `loopK` run `m ≤ K` times**: an invariant preserved by the body for `j < m` holds after the loop. -/
theorem loopK_runLe (I : Array Word) {c n m K : ℕ} (b : XIR) (P : ℕ → St → Prop) (s : St)
    (hM : Inv s.M) (hc : 4 < c) (hcr : c < regs) (hn : n ≠ c) (hnT : n ≠ cTmp) (hN : rd s.M n = toWord m)
    (hmK : m ≤ K) (hK : K < 2 ^ 64) (h0 : P 0 ⟨entryK c n (toWord K) s.M, s.o⟩)
    (hstep : ∀ j s, j < m → P j s → P (j + 1) (decS c (semXIR I b s))) :
    P m (semXIR I (.loopK c n (toWord K) b) s) := by
  have e : semXIR I (.loopK c n (toWord K) b) s =
      iterL (semXIR I b) c m ⟨entryK c n (toWord K) s.M, s.o⟩ := by
    simp only [semXIR, entryK_min hM hc hcr hn hnT hN hmK hK, toNat_toWord (lt_of_le_of_lt hmK hK)]
  rw [e]
  simpa using iterL_ind P hstep m 0 _ (by omega) h0

/-! ## The kit: registers not written -/

theorem sRun_frame (H : ℕ → Word) : ∀ (os : List SOp) (f : ℕ → Word) (r : ℕ), (∀ o ∈ os, o.dst ≠ r) →
    sRun H os f r = f r
  | [], _, _, _ => rfl
  | o :: os, f, r, h => by
    rw [sRun, sRun_frame H os _ r (fun o' ho' ↦ h o' (List.mem_cons_of_mem _ ho'))]
    have := h o List.mem_cons_self
    cases o <;> simp only [SOp.step, SOp.dst] at this ⊢ <;> rw [Function.update_apply, if_neg (Ne.symm this)]

theorem trkB {r : ℕ} (h1 : 9 ≤ r) (h2 : r < 256) : Trk r := ⟨h2, Or.inr h1⟩

/-- A program writing only registers below `187` keeps the builder's registers. -/
theorem keepHi (I : Array Word) {P : XIR} (hw : WF P) (ha : AllBelow 187 P) (s : St) (hM : Inv s.M) {i : ℕ}
    (hi : 187 ≤ i) (hi2 : i < 256) : rd (semXIR I P s).M i = rd s.M i :=
  frame I P s hw hM i hi2 (nw_of_allBelow hi ha)

/-! ## The builder's state -/

/-- The heap outside the builder's scratch `[sA B, fdEnd B ℓ)` is `M₀`'s. -/
def SrcEq (M₀ : Mem) (B ℓ : ℕ) (M : Mem) : Prop :=
  ∀ x, regs ≤ x → (x < sA B ∨ fdEnd B ℓ ≤ x) → rd M x = rd M₀ x

/-- A source address: a heap word outside the scratch. -/
def OutB (B ℓ x : ℕ) : Prop := regs ≤ x ∧ (x < sA B ∨ fdEnd B ℓ ≤ x)

/-- The basis table at `tbA' B ℓ`. -/
def TabOk (N B ℓ : ℕ) (M : Mem) : Prop :=
  ∀ v < N, ∀ i < N, rdK M (tbA' B ℓ + N * v + i) = (wRow ptK N v).getD i 0

/-- **The flags after `q` lanes**: flag `j` is zero iff lanes `q' < q` agree with the word at `j`. -/
def FlagInv (M₀ : Mem) (N ℓ B colB str d tS r q : ℕ) (M : Mem) : Prop :=
  ∀ j < 2 ^ ℓ, (rd M (flA B ℓ + j) = 0 ↔
    ∀ q' < q, encRow M₀ N ℓ colB str d q' j = rdK M₀ (tbBase M₀ tS r + q' + tbOcc M₀ tS r * j))

/-! ## Pure runs of the lane's straight-line pieces -/

theorem lnPre_run (H f : ℕ → Word) {ℓ B colB str q : ℕ} (hQ : f bQ = toWord q) :
    let L : List SOp := [.cst bU (toWord str), .op .mul bT bQ bU, .cst bU (toWord colB), .op .add ySr bT bU,
      .cst yStr (toWord 1), .cst yDs (toWord (rwA B ℓ))]
    sLd H L f ∧ sRun H L f ySr = toWord (q * str + colB) ∧ sRun H L f yStr = toWord 1 ∧
      sRun H L f yDs = toWord (rwA B ℓ) := by
  intro L
  replace hQ : f 194 = toWord q := hQ
  refine ⟨by simp [L, sLd, SOp.LdOk], ?_, ?_, ?_⟩ <;>
    simp only [↓reduceIte, Nat.reduceEqDiff, L, sRun, SOp.step, Function.update_apply, bU, bT, bQ, ySr, yStr,
      yDs, hQ, mul_toWord, add_toWord]

theorem cmpPre_run (H f : ℕ → Word) {ℓ B base q : ℕ} (hQ : f bQ = toWord q) (hB : f bBase = toWord base) :
    let L : List SOp := [.op .add bP bBase bQ, .cst bF (toWord (flA B ℓ)), .cst bR (toWord (rwA B ℓ)),
      .cst bN2 (toWord (2 ^ ℓ))]
    sLd H L f ∧ sRun H L f bP = toWord (base + q) ∧ sRun H L f bF = toWord (flA B ℓ) ∧
      sRun H L f bR = toWord (rwA B ℓ) ∧ sRun H L f bN2 = toWord (2 ^ ℓ) := by
  intro L
  replace hQ : f 194 = toWord q := hQ
  replace hB : f 192 = toWord base := hB
  refine ⟨by simp [L, sLd, SOp.LdOk], ?_, ?_, ?_, ?_⟩ <;>
    simp only [↓reduceIte, Nat.reduceEqDiff, L, sRun, SOp.step, Function.update_apply, bP, bBase, bQ, bF, bR,
      bN2, hQ, hB, add_toWord]

/-- The comparison's loads and flag. -/
def cmpA : List SOp := [.ld bv bP, .ld be bR, .op .xor bv bv be, .ld bf bF, .op .or bf bf bv]

/-- The comparison's pointer steps. -/
def cmpB : List SOp := [.op .add bP bP bOcc, .op .add bR bR cOne, .op .add bF bF cOne]

theorem cmpBody_eq : cmpBody = .seq (sIR cmpA) (.seq (.store bF bf) (sIR cmpB)) := rfl

theorem cmpA_run (H f : ℕ → Word) {P R F : ℕ} (hP : f bP = toWord P) (hR : f bR = toWord R)
    (hF : f bF = toWord F) (hP2 : P < 2 ^ 64) (hR2 : R < 2 ^ 64) (hF2 : F < 2 ^ 64) (hPr : regs ≤ P)
    (hRr : regs ≤ R) (hFr : regs ≤ F) :
    sLd H cmpA f ∧ sRun H cmpA f bf = H F ||| (H P ^^^ H R) := by
  replace hP : f 195 = toWord P := hP
  replace hR : f 196 = toWord R := hR
  replace hF : f 197 = toWord F := hF
  simp only [regs] at hPr hRr hFr
  have t0 : (toWord P).toNat = P := toNat_toWord hP2
  have t1 : (toWord R).toNat = R := toNat_toWord hR2
  have t2 : (toWord F).toNat = F := toNat_toWord hF2
  refine ⟨?_, ?_⟩
  · simp only [↓reduceIte, Nat.reduceEqDiff, sLd, cmpA, SOp.LdOk, SOp.step, Function.update_apply, bv, bP, be,
      bR, bf, bF, hP, hR, hF, t0, t1, t2, regs]
    try simp
    try omega
  · simp only [↓reduceIte, Nat.reduceEqDiff, sRun, cmpA, SOp.step, Function.update_apply, bv, bP, be, bR, bf,
      bF, hP, hR, hF, t0, t1, t2, XOp.eval]

theorem cmpB_run (H f : ℕ → Word) {P R F occ : ℕ} (hP : f bP = toWord P) (hR : f bR = toWord R)
    (hF : f bF = toWord F) (hO : f bOcc = toWord occ) (h1 : f cOne = 1) :
    sLd H cmpB f ∧ sRun H cmpB f bP = toWord (P + occ) ∧ sRun H cmpB f bR = toWord (R + 1) ∧
      sRun H cmpB f bF = toWord (F + 1) := by
  replace hP : f 195 = toWord P := hP
  replace hR : f 196 = toWord R := hR
  replace hF : f 197 = toWord F := hF
  replace hO : f 193 = toWord occ := hO
  replace h1 : f 0 = 1 := h1
  refine ⟨by simp [sLd, cmpB, SOp.LdOk], ?_, ?_, ?_⟩ <;>
    simp only [↓reduceIte, Nat.reduceEqDiff, sRun, cmpB, SOp.step, Function.update_apply, bP, bR, bF, bOcc, cOne,
      hP, hR, hF, hO, h1, add_toWord, add_one_toWord]

theorem ok_cmpA : ∀ o ∈ cmpA, o.Ok := by
  simp +decide [cmpA, SOp.Ok, Trk, regs, bv, bP, be, bR, bf, bF]

theorem ok_cmpB : ∀ o ∈ cmpB, o.Ok := by
  simp +decide [cmpB, SOp.Ok, Trk, regs, bP, bR, bF, bOcc, cOne]

/-! ## The comparison loop -/

/-- **A lane's comparison loop**: `flag[j] := flag[j] ||| (word[j] ⊕ row[j])` for `j < 2^ℓ`, the word at
`P0 + occ·j`, the row at `rwA B ℓ`; the rest of the heap and the lane registers kept. -/
theorem cmpLoop_sem (I : Array Word) (s : St) (hM : Inv s.M) {ℓ B P0 occ : ℕ} (hB : regs ≤ B)
    (hE : fdEnd B ℓ < 2 ^ 64) (hsz : fdEnd B ℓ ≤ s.M.size) (hP0 : rd s.M bP = toWord P0)
    (hO : rd s.M bOcc = toWord occ) (hR0 : rd s.M bR = toWord (rwA B ℓ)) (hF0 : rd s.M bF = toWord (flA B ℓ))
    (hN2 : rd s.M bN2 = toWord (2 ^ ℓ))
    (hW : ∀ j < 2 ^ ℓ, regs ≤ P0 + occ * j ∧ P0 + occ * j < 2 ^ 64 ∧
      (P0 + occ * j < flA B ℓ ∨ flA B ℓ + 2 ^ ℓ ≤ P0 + occ * j)) :
    let s' := semXIR I (.loopK bC2 bN2 (toWord (2 ^ ℓ)) cmpBody) s
    Inv s'.M ∧ s'.M.size = s.M.size ∧
      (∀ j < 2 ^ ℓ, rd s'.M (flA B ℓ + j) = rd s.M (flA B ℓ + j) ||| (rd s.M (P0 + occ * j) ^^^
        rd s.M (rwA B ℓ + j))) ∧
      (∀ x, regs ≤ x → (x < flA B ℓ ∨ flA B ℓ + 2 ^ ℓ ≤ x) → rd s'.M x = rd s.M x) ∧
      rd s'.M bQ = rd s.M bQ ∧ rd s'.M bBase = rd s.M bBase ∧ rd s'.M bOcc = rd s.M bOcc := by
  intro s'
  have hs := hM.1
  have eF : flA B ℓ = B + 4096 + 2 ^ ℓ := rfl
  have eR : rwA B ℓ = B + 4096 + 2 ^ ℓ + 2 ^ ℓ := rfl
  have eE : fdEnd B ℓ = B + 4096 + 11 * 2 ^ ℓ := rfl
  have hL : 2 ^ ℓ < 2 ^ 64 := by omega
  simp only [regs] at hB hs
  let Pinv : ℕ → St → Prop := fun j t ↦ Inv t.M ∧ t.M.size = s.M.size ∧
    rd t.M bP = toWord (P0 + occ * j) ∧ rd t.M bR = toWord (rwA B ℓ + j) ∧ rd t.M bF = toWord (flA B ℓ + j) ∧
    rd t.M bOcc = toWord occ ∧ rd t.M bQ = rd s.M bQ ∧ rd t.M bBase = rd s.M bBase ∧
    (∀ j' < j, rd t.M (flA B ℓ + j') = rd s.M (flA B ℓ + j') ||| (rd s.M (P0 + occ * j') ^^^
      rd s.M (rwA B ℓ + j'))) ∧
    (∀ x, regs ≤ x → (x < flA B ℓ ∨ flA B ℓ + j ≤ x) → rd t.M x = rd s.M x)
  have hE0 : ∀ i, i ≠ bC2 → i ≠ cTmp → rd (entryK bC2 bN2 (toWord (2 ^ ℓ)) s.M) i = rd s.M i :=
    fun i h1 h2 ↦ entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have h0 : Pinv 0 ⟨entryK bC2 bN2 (toWord (2 ^ ℓ)) s.M, s.o⟩ := by
    refine ⟨inv_entryK hM (by decide), by simp only [size_entryK], ?_, ?_, ?_, ?_, ?_, ?_,
      fun j' hj' ↦ absurd hj' (Nat.not_lt_zero _), fun x hx _ ↦ ?_⟩ <;> dsimp only
    · rw [hE0 _ (by decide) (by decide), hP0, Nat.mul_zero, Nat.add_zero]
    · rw [hE0 _ (by decide) (by decide), hR0, Nat.add_zero]
    · rw [hE0 _ (by decide) (by decide), hF0, Nat.add_zero]
    · rw [hE0 _ (by decide) (by decide), hO]
    · rw [hE0 _ (by decide) (by decide)]
    · rw [hE0 _ (by decide) (by decide)]
    · simp only [regs] at hx
      rw [hE0 _ (by simp only [bC2]; omega) (by simp only [cTmp]; omega)]
  have hstep : ∀ j t, j < 2 ^ ℓ → Pinv j t → Pinv (j + 1) (decS bC2 (semXIR I cmpBody t)) := by
    rintro j t hj ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10⟩
    have ht := i1.1
    obtain ⟨w1, w2, w3⟩ := hW j hj
    simp only [regs] at w1 ht
    have hRj : rwA B ℓ + j < 2 ^ 64 := by omega
    have hFj : flA B ℓ + j < 2 ^ 64 := by omega
    obtain ⟨pr0, pr1⟩ := cmpA_run (rd t.M) (rd t.M) i3 i4 i5 w2 hRj hFj (by simp only [regs]; omega)
      (by simp only [regs]; omega) (by simp only [regs]; omega)
    rw [cmpBody_eq, semXIR_seq]
    obtain ⟨a1, a2, a3, -⟩ := sIR_sem I (rd t.M) cmpA t (rd t.M) i1 ok_cmpA (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) pr0
    have z1 := size_sIR I cmpA t
    generalize semXIR I (sIR cmpA) t = t1 at a1 a2 a3 z1
    have nA : ∀ r, Trk r → r ≠ bv → r ≠ be → r ≠ bf → rd t1.M r = rd t.M r := fun r hr h1 h2 h3 ↦ by
      rw [a1 r hr, sRun_frame _ _ _ _ (by simp [cmpA, SOp.dst]; omega)]
    rw [semXIR_seq]
    obtain ⟨c1, c2, hM2⟩ := store_sem I t1 a3 (p := bF) (v := bf) (x := flA B ℓ + j) (by decide) (by decide)
      ((nA _ (trkB (by decide) (by decide)) (by decide) (by decide) (by decide)).trans i5)
      (by simp only [regs]; omega) hFj (by rw [z1, i2]; omega)
    have z2 := size_sem I (.store bF bf) t1
    generalize semXIR I (.store bF bf) t1 = t2 at c1 c2 hM2 z2
    have r2 : ∀ r, Trk r → r ≠ bv → r ≠ be → r ≠ bf → rd t2.M r = rd t.M r := fun r hr h1 h2 h3 ↦ by
      have := hr.1
      simp only [regs] at this
      rw [c2 r (by omega) (by rcases hr.2 with h | h <;> simp only [cTmp] <;> omega), nA r hr h1 h2 h3]
    obtain ⟨po0, po1, po2, po3⟩ := cmpB_run (rd t2.M) (rd t2.M) (P := P0 + occ * j) (R := rwA B ℓ + j)
      (F := flA B ℓ + j) (occ := occ)
      ((r2 _ (trkB (by decide) (by decide)) (by decide) (by decide) (by decide)).trans i3)
      ((r2 _ (trkB (by decide) (by decide)) (by decide) (by decide) (by decide)).trans i4)
      ((r2 _ (trkB (by decide) (by decide)) (by decide) (by decide) (by decide)).trans i5)
      ((r2 _ (trkB (by decide) (by decide)) (by decide) (by decide) (by decide)).trans i6)
      (hM2.2 0 (by decide))
    obtain ⟨e1, e2, e3, -⟩ := sIR_sem I (rd t2.M) cmpB t2 (rd t2.M) hM2 ok_cmpB (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      po0
    have z3 := size_sIR I cmpB t2
    generalize semXIR I (sIR cmpB) t2 = t3 at e1 e2 e3 z3
    have hd : ∀ x, x ≠ bC2 → rd (decS bC2 t3).M x = rd t3.M x := fun x hx ↦ rd_decS (Ne.symm hx) _
    have nB : ∀ r, Trk r → r ≠ bP → r ≠ bR → r ≠ bF → rd t3.M r = rd t2.M r := fun r hr h1 h2 h3 ↦ by
      rw [e1 r hr, sRun_frame _ _ _ _ (by simp [cmpB, SOp.dst]; omega)]
    have hH : ∀ x, regs ≤ x → x ≠ flA B ℓ + j → rd (decS bC2 t3).M x = rd t.M x := fun x hx hx' ↦ by
      simp only [regs] at hx
      rw [hd x (by simp only [bC2]; omega), e2 x (by simp only [regs]; omega),
        c2 x hx' (by simp only [cTmp]; omega), a2 x (by simp only [regs]; omega)]
    have v0 : rd (decS bC2 t3).M (flA B ℓ + j) = rd t.M (flA B ℓ + j) |||
        (rd t.M (P0 + occ * j) ^^^ rd t.M (rwA B ℓ + j)) := by
      rw [hd _ (by simp only [bC2]; omega), e2 _ (by simp only [regs]; omega), c1, a1 _ (trkB (by decide)
        (by decide)), pr1]
    have g1 : rd t.M (flA B ℓ + j) = rd s.M (flA B ℓ + j) := i10 _ (by simp only [regs]; omega) (by omega)
    have g2 : rd t.M (P0 + occ * j) = rd s.M (P0 + occ * j) := i10 _ (by simp only [regs]; omega) (by omega)
    have g3 : rd t.M (rwA B ℓ + j) = rd s.M (rwA B ℓ + j) := i10 _ (by simp only [regs]; omega) (by omega)
    refine ⟨inv_decS e3 (by decide), by rw [size_decS, z3, z2, z1, i2], ?_, ?_, ?_, ?_, ?_, ?_,
      fun j' hj' ↦ ?_, fun x hx hx' ↦ ?_⟩
    · rw [hd _ (by decide), e1 _ (trkB (by decide) (by decide)), po1]; congr 1; ring
    · rw [hd _ (by decide), e1 _ (trkB (by decide) (by decide)), po2]; congr 1
    · rw [hd _ (by decide), e1 _ (trkB (by decide) (by decide)), po3]; congr 1
    · rw [hd _ (by decide), e1 _ (trkB (by decide) (by decide)),
        sRun_frame _ _ _ _ (by simp [cmpB, SOp.dst, bP, bR, bF, bOcc]),
        r2 _ (trkB (by decide) (by decide)) (by decide) (by decide) (by decide), i6]
    · rw [hd _ (by decide), nB _ (trkB (by decide) (by decide)) (by decide) (by decide) (by decide),
        r2 _ (trkB (by decide) (by decide)) (by decide) (by decide) (by decide), i7]
    · rw [hd _ (by decide), nB _ (trkB (by decide) (by decide)) (by decide) (by decide) (by decide),
        r2 _ (trkB (by decide) (by decide)) (by decide) (by decide) (by decide), i8]
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hj' | rfl
      · rw [hH _ (by simp only [regs]; omega) (by omega), i9 j' hj']
      · rw [v0, g1, g2, g3]
    · rw [hH x hx (by omega), i10 x hx (by omega)]
  have hfin := loopK_run I cmpBody Pinv s hM (c := bC2) (n := bN2) (K := 2 ^ ℓ) (by decide) (by decide)
    (by decide) hN2 hL h0 hstep
  obtain ⟨f1, f2, -, -, -, f6, f7, f8, f9, f10⟩ := hfin
  exact ⟨f1, f2, f9, fun x hx hx' ↦ f10 x hx hx', f7, f8, f6.trans hO.symm⟩

/-! ## One lane -/

theorem keepC_of {r : ℕ} (h : 80 ≤ r) : KeepC r := by
  simp only [KeepC, yV, ySr, yDs, yC, yN, cTmp]; omega

/-- The flag update: `a ||| (w ⊕ v)` is zero iff `a` is and the values agree. -/
theorem flag_step {a w v : Word} {A : Prop} {e c : BF64} (ha : a = 0 ↔ A) (he : wK v = e) (hc : wK w = c) :
    (a ||| (w ^^^ v)) = 0 ↔ A ∧ e = c := by
  rw [show ((a ||| (w ^^^ v)) = 0) ↔ (a = 0 ∧ (w ^^^ v) = 0) from BitVec.or_eq_zero_iff,
    show ((w ^^^ v) = 0) ↔ w = v from BitVec.xor_eq_zero_iff, ha, ← he, ← hc, wK_inj]
  exact and_congr_right fun _ ↦ eq_comm

theorem forall_lt_succ' {P : ℕ → Prop} {q : ℕ} : ((∀ q' < q, P q') ∧ P q) ↔ ∀ q' < q + 1, P q' :=
  ⟨fun ⟨h1, h2⟩ q' hq' ↦ (Nat.lt_succ_iff_lt_or_eq.1 hq').elim (h1 q') (fun e ↦ e ▸ h2),
    fun h ↦ ⟨fun q' hq' ↦ h q' (by omega), h q (by omega)⟩⟩

/-- The lane's prologue. -/
def lnPre (ℓ B colB str : ℕ) : List SOp := [.cst bU (toWord str), .op .mul bT bQ bU, .cst bU (toWord colB),
  .op .add ySr bT bU, .cst yStr (toWord 1), .cst yDs (toWord (rwA B ℓ))]

/-- The comparison's prologue. -/
def cmpPre (ℓ B : ℕ) : List SOp := [.op .add bP bBase bQ, .cst bF (toWord (flA B ℓ)), .cst bR (toWord (rwA B ℓ)),
  .cst bN2 (toWord (2 ^ ℓ))]

theorem laneB_eq (N ℓ B colB str d : ℕ) : laneB N ℓ B colB str d =
    .seq (sIR (lnPre ℓ B colB str)) (.seq (mcpLoop (d + 1)) (.seq (zeroIR (2 ^ ℓ - (d + 1)) (rwA B ℓ + (d + 1)))
      (.seq (SOp.cst rA0 (toWord (rwA B ℓ))).ir (.seq (fwdNIR N ℓ (tbA' B ℓ)) (.seq (sIR (cmpPre ℓ B))
      (.seq (.loopK bC2 bN2 (toWord (2 ^ ℓ)) cmpBody) (sIR [.op .add bQ bQ cOne]))))))) := rfl

theorem ok_lnPre (ℓ B colB str : ℕ) : ∀ o ∈ lnPre ℓ B colB str, o.Ok := by
  simp +decide [lnPre, SOp.Ok, Trk, regs, bU, bT, bQ, ySr, yStr, yDs]

theorem ok_cmpPre (ℓ B : ℕ) : ∀ o ∈ cmpPre ℓ B, o.Ok := by
  simp +decide [cmpPre, SOp.Ok, Trk, regs, bP, bBase, bQ, bF, bR, bN2]

theorem ok_incQ : ∀ o ∈ [SOp.op .add bQ bQ cOne], o.Ok := by
  simp +decide [SOp.Ok, Trk, regs, bQ, cOne]

/-- **One lane `q`** of the builder: flags advance from `q` to `q + 1` lanes; sources, table, the word's base and
row stride kept; `q` incremented. -/
theorem laneB_sem (I : Array Word) (s : St) (hM : Inv s.M) {N ℓ B colB str d tS r q : ℕ} (M₀ : Mem)
    (hN : N ≤ 64) (hℓN : ℓ ≤ N) (hB : regs ≤ B) (hE : fdEnd B ℓ < 2 ^ 64) (hsz : fdEnd B ℓ ≤ s.M.size)
    (hNN : N * N ≤ 8 * 2 ^ ℓ) (hd : d + 1 ≤ 2 ^ ℓ)
    (hW : ∀ j < 2 ^ ℓ, OutB B ℓ (tbBase M₀ tS r + q + tbOcc M₀ tS r * j) ∧
      tbBase M₀ tS r + q + tbOcc M₀ tS r * j < 2 ^ 64)
    (hC : ∀ x < d + 1, OutB B ℓ (colB + str * q + x)) (hC2 : colB + str * q + (d + 1) < 2 ^ 64)
    (hQ : rd s.M bQ = toWord q) (hBa : rd s.M bBase = toWord (tbBase M₀ tS r))
    (hO : rd s.M bOcc = toWord (tbOcc M₀ tS r))
    (hS : SrcEq M₀ B ℓ s.M) (hT : TabOk N B ℓ s.M) (hF : FlagInv M₀ N ℓ B colB str d tS r q s.M) :
    let s' := semXIR I (laneB N ℓ B colB str d) s
    Inv s'.M ∧ rd s'.M bQ = toWord (q + 1) ∧ rd s'.M bBase = rd s.M bBase ∧
      rd s'.M bOcc = rd s.M bOcc ∧ SrcEq M₀ B ℓ s'.M ∧ TabOk N B ℓ s'.M ∧
      FlagInv M₀ N ℓ B colB str d tS r (q + 1) s'.M := by
  intro s'
  have hs := hM.1
  have eS : sA B = B + 4096 := rfl
  have eF : flA B ℓ = B + 4096 + 2 ^ ℓ := rfl
  have eR : rwA B ℓ = B + 4096 + 2 ^ ℓ + 2 ^ ℓ := rfl
  have eT : tbA' B ℓ = B + 4096 + 2 ^ ℓ + 2 * 2 ^ ℓ := rfl
  have eE : fdEnd B ℓ = B + 4096 + 11 * 2 ^ ℓ := rfl
  have hL : 2 ^ ℓ < 2 ^ 64 := by omega
  simp only [regs] at hB hs
  have ec : q * str + colB = colB + str * q := by ring
  -- 1. the lane's prologue
  obtain ⟨p0, p1, p2, p3⟩ := lnPre_run (ℓ := ℓ) (B := B) (colB := colB) (str := str) (rd s.M) (rd s.M) hQ
  obtain ⟨a1, a2, a3, -⟩ := sIR_sem I (rd s.M) (lnPre ℓ B colB str) s (rd s.M) hM (ok_lnPre ℓ B colB str)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) p0
  have r1 : ∀ x, 190 ≤ x → x < 256 → x ≠ bU → x ≠ bT → rd (semXIR I (sIR (lnPre ℓ B colB str)) s).M x =
      rd s.M x := fun x h1 h2 h3 h4 ↦ by
    rw [a1 x (trkB (by omega) h2), sRun_frame _ _ _ _ (by
      simp only [lnPre, SOp.dst, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        ySr, yStr, yDs]; omega)]
  have y1 : rd (semXIR I (sIR (lnPre ℓ B colB str)) s).M ySr = toWord (colB + str * q) := by
    rw [a1 _ (trkB (by decide) (by decide))]; exact p1.trans (congrArg toWord ec)
  have y2 := (a1 _ (trkB (by decide) (by decide))).trans p2
  have y3 := (a1 _ (trkB (by decide) (by decide))).trans p3
  have z1 := size_sIR I (lnPre ℓ B colB str) s
  simp only [s', laneB_eq, semXIR_seq]
  generalize semXIR I (sIR (lnPre ℓ B colB str)) s = s1 at a1 a2 a3 r1 y1 y2 y3 z1
  -- 2. the column's `d + 1` coefficients to the row
  have hcR : ∀ i < d + 1, regs ≤ colB + str * q + 1 * i ∧
      (colB + str * q + 1 * i < rwA B ℓ ∨ rwA B ℓ + (d + 1) ≤ colB + str * q + 1 * i) := fun i hi ↦ by
    obtain ⟨h1, h2⟩ := hC i hi
    simp only [regs] at h1 ⊢
    omega
  obtain ⟨b1, b2, b3⟩ := mcpLoop_sem I s1 a3 (n := d + 1) (src := colB + str * q) (str := 1) (dst := rwA B ℓ)
    (by omega) (by omega) (by simp only [regs]; omega) (by omega) (by omega) (fun i hi ↦ (hcR i hi).2)
    (fun i hi ↦ (hcR i hi).1) y1 y3 y2
  have z2 := size_sem I (mcpLoop (d + 1)) s1
  generalize semXIR I (mcpLoop (d + 1)) s1 = s2 at b1 b2 b3 z2
  -- 3. the zero pad
  obtain ⟨c1, c2, c3⟩ := zeroIR_sem I s2 b3 (n := 2 ^ ℓ - (d + 1)) (dst := rwA B ℓ + (d + 1)) (by omega)
    (by simp only [regs]; omega) (by omega) (by omega)
  have k3 : ∀ x, 187 ≤ x → x < 256 → rd (semXIR I (zeroIR (2 ^ ℓ - (d + 1)) (rwA B ℓ + (d + 1))) s2).M x =
      rd s2.M x := fun x h1 h2 ↦
    keepHi I (wf_zeroIR ..) (allBelow_mono (by decide) (allBelow_zeroIR ..)) s2 b3 h1 h2
  have z3 := size_sem I (zeroIR (2 ^ ℓ - (d + 1)) (rwA B ℓ + (d + 1))) s2
  generalize semXIR I (zeroIR (2 ^ ℓ - (d + 1)) (rwA B ℓ + (d + 1))) s2 = s3 at c1 c2 c3 k3 z3
  -- 4. the row pointer
  obtain ⟨d1, d2, d3, -⟩ := sOp_sem I s3 c3 (.cst rA0 (toWord (rwA B ℓ))) (by simp +decide [SOp.Ok, rA0, regs])
    (rd s3.M) (rd s3.M) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) trivial
  have z4 := size_sem I (SOp.cst rA0 (toWord (rwA B ℓ))).ir s3
  generalize semXIR I (SOp.cst rA0 (toWord (rwA B ℓ))).ir s3 = s4 at d1 d2 d3 z4
  have k4 : ∀ x, 190 ≤ x → x < 256 → rd s4.M x = rd s3.M x := fun x h1 h2 ↦ by
    rw [d1 x (trkB (by omega) h2)]
    simp only [SOp.step]
    rw [Function.update_apply, if_neg (by simp only [rA0]; omega)]
  have hA0 : rd s4.M rA0 = toWord (rwA B ℓ) := by
    rw [d1 _ (trkB (by decide) (by decide))]
    simp only [SOp.step, Function.update_self]
  -- the heap of `s4` outside the row is `s`'s
  have h4 : ∀ x, regs ≤ x → (x < rwA B ℓ ∨ rwA B ℓ + 2 ^ ℓ ≤ x) → rd s4.M x = rd s.M x := fun x hx hx' ↦ by
    simp only [regs] at hx
    rw [d2 x (by simp only [regs]; omega), c2 x (by simp only [regs]; omega) (by omega),
      b2 x (keepC_of (by omega)) (by omega), a2 x (by simp only [regs]; omega)]
  have hY : ∀ i < 2 ^ ℓ, rdK s4.M (rwA B ℓ + i) =
      (fun x ↦ if x < d + 1 then rdK M₀ (colB + str * q + x) else 0) i := fun i hi ↦ by
    dsimp only
    by_cases hid : i < d + 1
    · rw [if_pos hid]
      obtain ⟨o1, o2⟩ := hC i hid
      simp only [rdK]
      rw [d2 _ (by simp only [regs]; omega), c2 _ (by simp only [regs]; omega) (by omega), b1 i hid,
        a2 _ (by simp only [regs] at o1 ⊢; omega), one_mul, hS _ o1 o2]
    · rw [if_neg hid]
      have e : rwA B ℓ + i = rwA B ℓ + (d + 1) + (i - (d + 1)) := by omega
      simp only [rdK]
      rw [d2 _ (by simp only [regs]; omega), e, c1 _ (by omega)]
      rfl
  -- 5. the encoding
  have hTab4 : ∀ v < N, ∀ i < N, rdK s4.M (tbA' B ℓ + N * v + i) = (wRow ptK N v).getD i 0 := fun v hv i hi ↦ by
    have := hT v hv i hi
    simp only [rdK] at this ⊢
    rw [h4 _ (by simp only [regs]; omega) (by omega), this]
  obtain ⟨f1, f2, f3⟩ := fwdNIR_sem I s4 d3 hN (A := rwA B ℓ) (tb := tbA' B ℓ)
    (Y := fun x ↦ if x < d + 1 then rdK M₀ (colB + str * q + x) else 0) hℓN (by simp only [regs]; omega)
    (by omega) (by omega) (by simp only [regs]; omega) (by have := Nat.mul_le_mul hN hN; omega) (Or.inr (by omega))
    hA0 hTab4 hY
  have k5 : ∀ x, 187 ≤ x → x < 256 → rd (semXIR I (fwdNIR N ℓ (tbA' B ℓ)) s4).M x = rd s4.M x := fun x h1 h2 ↦
    keepHi I (wf_fwdNIR ..) (allBelow_fwdNIR ..) s4 d3 h1 h2
  have z5 := size_sem I (fwdNIR N ℓ (tbA' B ℓ)) s4
  generalize semXIR I (fwdNIR N ℓ (tbA' B ℓ)) s4 = s5 at f1 f2 f3 k5 z5
  -- the lane registers of `s5`
  have g5 : ∀ x, 190 ≤ x → x < 256 → x ≠ bU → x ≠ bT → rd s5.M x = rd s.M x := fun x h1 h2 h3 h4' ↦ by
    rw [k5 x (by omega) h2, k4 x h1 h2, k3 x (by omega) h2, b2 x (keepC_of (by omega)) (Or.inl (by omega)),
      r1 x h1 h2 h3 h4']
  have q5 : rd s5.M bQ = toWord q := (g5 _ (by decide) (by decide) (by decide) (by decide)).trans hQ
  have ba5 : rd s5.M bBase = toWord (tbBase M₀ tS r) :=
    (g5 _ (by decide) (by decide) (by decide) (by decide)).trans hBa
  have oc5 : rd s5.M bOcc = toWord (tbOcc M₀ tS r) :=
    (g5 _ (by decide) (by decide) (by decide) (by decide)).trans hO
  -- 6. the comparison's prologue
  obtain ⟨e0, e1, e2, e3, e4⟩ := cmpPre_run (ℓ := ℓ) (B := B) (rd s5.M) (rd s5.M) q5 ba5
  obtain ⟨m1, m2, m3, -⟩ := sIR_sem I (rd s5.M) (cmpPre ℓ B) s5 (rd s5.M) f3 (ok_cmpPre ℓ B) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) e0
  have z6 := size_sIR I (cmpPre ℓ B) s5
  have r6 : ∀ x, x = bQ ∨ x = bBase ∨ x = bOcc → rd (semXIR I (sIR (cmpPre ℓ B)) s5).M x = rd s5.M x :=
    fun x hx ↦ by
      rw [m1 x (by rcases hx with rfl | rfl | rfl <;> exact trkB (by decide) (by decide)), sRun_frame _ _ _ _ (by
        rcases hx with rfl | rfl | rfl <;> simp +decide [cmpPre, SOp.dst, bP, bF, bR, bN2, bQ, bBase, bOcc])]
  have hP6 := (m1 _ (trkB (by decide) (by decide))).trans e1
  have hF6 := (m1 _ (trkB (by decide) (by decide))).trans e2
  have hR6 := (m1 _ (trkB (by decide) (by decide))).trans e3
  have hN6 := (m1 _ (trkB (by decide) (by decide))).trans e4
  generalize semXIR I (sIR (cmpPre ℓ B)) s5 = s6 at m1 m2 m3 z6 r6 hP6 hF6 hR6 hN6
  -- 7. the comparison loop
  obtain ⟨g1, -, g3, g4, g5', g6, g7⟩ := cmpLoop_sem I s6 m3 (ℓ := ℓ) (B := B) (P0 := tbBase M₀ tS r + q)
    (occ := tbOcc M₀ tS r) (by simp only [regs]; omega) hE (by omega) hP6 ((r6 _ (by simp)).trans oc5) hR6 hF6
    hN6 (fun j hj ↦ by
      obtain ⟨⟨o1, o2⟩, o3⟩ := hW j hj
      simp only [regs] at o1 ⊢
      exact ⟨o1, o3, by omega⟩)
  generalize semXIR I (.loopK bC2 bN2 (toWord (2 ^ ℓ)) cmpBody) s6 = s7 at g1 g3 g4 g5' g6 g7
  -- 8. `q + 1`
  have hQ7 : rd s7.M bQ = toWord q := by rw [g5', r6 _ (by simp), q5]
  obtain ⟨n1, n2, n3, -⟩ := sIR_sem I (rd s7.M) [.op .add bQ bQ cOne] s7 (rd s7.M) g1 ok_incQ (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (by simp [sLd, SOp.LdOk])
  -- the heap of `s6` outside the row and the flags is `s`'s
  have h6 : ∀ x, regs ≤ x → (x < rwA B ℓ ∨ rwA B ℓ + 2 ^ ℓ ≤ x) → rd s6.M x = rd s.M x := fun x hx hx' ↦ by
    rw [m2 x hx, f2 x hx (by omega), h4 x hx (by omega)]
  have h7 : ∀ x, regs ≤ x → (x < flA B ℓ ∨ rwA B ℓ + 2 ^ ℓ ≤ x) →
      rd (semXIR I (sIR [.op .add bQ bQ cOne]) s7).M x = rd s.M x := fun x hx hx' ↦ by
    rw [n2 x hx, g4 x hx (by omega), h6 x hx (by omega)]
  refine ⟨n3, ?_, ?_, ?_, fun x hx hx' ↦ ?_, fun v hv i hi ↦ ?_, fun j hj ↦ ?_⟩
  · rw [n1 _ (trkB (by decide) (by decide))]
    simp only [↓reduceIte, Nat.reduceEqDiff, sRun, SOp.step, Function.update_apply, bQ, cOne]
    rw [show (194 : ℕ) = bQ from rfl, hQ7, show rd s7.M 0 = 1 from g1.2 0 (by decide)]
    exact add_one_toWord q
  · rw [n1 _ (trkB (by decide) (by decide)), sRun_frame _ _ _ _ (by simp +decide [SOp.dst, bQ, bBase]),
      g6, r6 _ (by simp), g5 _ (by decide) (by decide) (by decide) (by decide)]
  · rw [n1 _ (trkB (by decide) (by decide)), sRun_frame _ _ _ _ (by simp +decide [SOp.dst, bQ, bOcc]),
      g7, r6 _ (by simp), g5 _ (by decide) (by decide) (by decide) (by decide)]
  · rw [h7 x hx (by omega), hS x hx hx']
  · have := hT v hv i hi
    simp only [rdK] at this ⊢
    rw [h7 _ (by simp only [regs]; omega) (by have := Nat.mul_le_mul hN hN; omega), this]
  · obtain ⟨⟨o1, o2⟩, o3⟩ := hW j hj
    have e7 : rd (semXIR I (sIR [.op .add bQ bQ cOne]) s7).M (flA B ℓ + j) = rd s7.M (flA B ℓ + j) :=
      n2 _ (by simp only [regs]; omega)
    rw [e7, g3 j hj, h6 _ (by simp only [regs]; omega) (by omega), h6 _ o1 (by omega), m2 _ (by
      simp only [regs]; omega)]
    refine (flag_step (hF j hj) (f1 j hj) ?_).trans forall_lt_succ'
    simp only [rdK]
    rw [hS _ o1 o2]

end Lvm6.X

end ScopeLvm6XDescSbL

section ScopeLvm6XDescLoop
-- lvm6 X7a (F-X6b-4): the semantics of the descent's loops (`Lvm6XDescProg`): the lanes of a round (`lanesX_sem`),
-- a round (`roundL_sem`) and a group of rounds (`groupX_sem`), each loop by an invariant per iteration, with X6b's
-- `LoadOkB` per lane and `SbOk` per round, read at the lane and round registers. New. X8a: the builder obligation is
-- X7b's `SbOkW` (the builder may use the FD1 workspace `[sA B + |S|, fdEnd B ℓ)` as scratch, F-X7b-1).


/-!
# The loops on the machine

* **The parts in a loop**: one loader `ld` serves every lane and one builder `sb` every round of a group; they read
  the round and lane from `rRd`, `rLn`. Their obligations are X6b's specifications at those register values:
  `LoadOkB I (rRd, rLn := r, q ; ld) ℓ B M₀ (ys r q)` (`sem_setRQ`: on a state holding `r`, `q` this is `ld`'s run) and
  `SbOkW I sb B ℓ (S r) (Q r ∧ rRd = r)` (X8a; was `SbOk`), and they write no register from `rRd` on (`AllBelow rRd`).
* **`cpyX_sem`**: the copy addressed by `rDs`, then `rDs += rSt`, `rLn += 1`.
* **`lanesX_sem`**: the lane loop's invariant after `j` lanes: `rLn = j`, `rDs = colB + str·j`, lanes `q < j` decoded
  at `colB + str·q` (`fd1 N ℓ S (ys q)`), `LamOk`, `rRd`, and the heap below `B`, in `[fdEnd, colB)` and from
  `colB + str·j` kept. **`roundL_sem`**: the builder, `Λ`, the lanes: `RoundPost` and `rRd + 1`.
* **`groupX_sem`**: for a heap predicate `Q j` per round (`HeapPred`) carried by every round
  (`Q j s → RoundPost … (Ss j) (ys j) s s' → Q (j + 1) s'`), the rounds' loop ends in `Q nr`; `Inv`, the output, the
  heap below `B` kept, `rRd = r0 + nr`.
-/

set_option autoImplicit false

namespace Lvm6.X

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset

theorem ne_of_regs {x c : ℕ} (hx : regs ≤ x) (hc : c < regs) : x ≠ c := (lt_of_lt_of_le hc hx).ne'

/-- **The register-indexed part**: on a state holding `r` in `rRd` and `q` in `rLn`, setting them is no step. -/
theorem sem_setRQ (I : Array Word) (ld : XIR) (s : St) {r q : ℕ} (hr : rd s.M rRd = toWord r)
    (hq : rd s.M rLn = toWord q) :
    semXIR I (.seq (.blk [.const rRd (toWord r), .const rLn (toWord q)]) ld) s = semXIR I ld s := by
  have e : (⟨runPrims [.const rRd (toWord r), .const rLn (toWord q)] s.M, s.o⟩ : St) = s := by
    obtain ⟨M, o⟩ := s
    simp only at hr hq
    simp only [runPrims, List.foldl, Prim.run]
    rw [← hr, set_rd_self, ← hq, set_rd_self]
  rw [semXIR_seq, sem_blk', e]

/-- Registers from `rRd` on survive a part that does not name them. -/
theorem rd_low (I : Array Word) {P : XIR} (hw : WF P) (hl : AllBelow rRd P) (s : St) (hM : Inv s.M) {x : ℕ}
    (h1 : rRd ≤ x) (h2 : x < regs) : rd (semXIR I P s).M x = rd s.M x :=
  frame I P s hw hM x h2 (nw_of_allBelow h1 hl)

/-! ## The copy -/

/-- **The copy addressed by `rDs`**: `2^ℓ` words from `outA B ℓ` to `d`, then `rDs := d + k`, `rLn := j + 1`. -/
theorem cpyX_sem (I : Array Word) (s : St) (hM : Inv s.M) {ℓ B d k j : ℕ} (hB : regs ≤ B)
    (hd : outA B ℓ + 2 ^ ℓ ≤ d) (h64 : d + k < 2 ^ 64) (hk : 2 ^ ℓ ≤ k) (hsz : d + 2 ^ ℓ ≤ s.M.size)
    (hD : rd s.M rDs = toWord d) (hK : rd s.M rSt = toWord k) (hQ : rd s.M rLn = toWord j) :
    (∀ x < 2 ^ ℓ, rd (semXIR I (cpyX ℓ B) s).M (d + x) = rd s.M (outA B ℓ + x)) ∧
    (∀ x, regs ≤ x → (x < d ∨ d + 2 ^ ℓ ≤ x) → rd (semXIR I (cpyX ℓ B) s).M x = rd s.M x) ∧
    Inv (semXIR I (cpyX ℓ B) s).M ∧ (semXIR I (cpyX ℓ B) s).o = s.o ∧
    rd (semXIR I (cpyX ℓ B) s).M rDs = toWord (d + k) ∧ rd (semXIR I (cpyX ℓ B) s).M rLn = toWord (j + 1) ∧
    ∀ r, rRd ≤ r → r < regs → r ≠ rDs → r ≠ rLn → rd (semXIR I (cpyX ℓ B) s).M r = rd s.M r := by
  have hs := hM.1
  have eO : outA B ℓ = B + 4096 + 3 * 2 ^ ℓ := rfl
  simp only [regs] at hs hB
  rw [cpyX, semXIR_seq]
  have w0 : WF (.blk [.const ySr (toWord (outA B ℓ)), .const yStr 1, .op .or yDs rDs rDs]) := by
    simp +decide [WF, Prim.dst, ySr, yStr, yDs]
  have hM0 := inv_sem I w0 hM
  have z0 := size_sem I (.blk [.const ySr (toWord (outA B ℓ)), .const yStr 1, .op .or yDs rDs rDs]) s
  have r0 : rd (semXIR I (.blk [.const ySr (toWord (outA B ℓ)), .const yStr 1, .op .or yDs rDs rDs]) s).M ySr =
        toWord (outA B ℓ) ∧
      rd (semXIR I (.blk [.const ySr (toWord (outA B ℓ)), .const yStr 1, .op .or yDs rDs rDs]) s).M yDs =
        toWord d ∧
      rd (semXIR I (.blk [.const ySr (toWord (outA B ℓ)), .const yStr 1, .op .or yDs rDs rDs]) s).M yStr =
        toWord 1 := by
    rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, ?_⟩ <;>
    simp (disch := first | decide | (simp only [size_set, ySr, yStr, yDs]; omega)) only [rd_set_self, rd_set_ne,
      or_self_eval, hD] <;> rfl
  have k0 : ∀ r, r ≠ ySr → r ≠ yStr → r ≠ yDs →
      rd (semXIR I (.blk [.const ySr (toWord (outA B ℓ)), .const yStr 1, .op .or yDs rDs rDs]) s).M r =
        rd s.M r := fun r h1 h2 h3 ↦ by
    refine rd_blk_of_not_dst I _ s ?_
    simp only [List.mem_cons, List.mem_nil_iff, or_false]
    rintro p (rfl | rfl | rfl) <;> simp only [Prim.dst] <;> exact Ne.symm (by assumption)
  have o0 : (semXIR I (.blk [.const ySr (toWord (outA B ℓ)), .const yStr 1, .op .or yDs rDs rDs]) s).o = s.o := rfl
  generalize semXIR I (.blk [.const ySr (toWord (outA B ℓ)), .const yStr 1, .op .or yDs rDs rDs]) s = s0
    at hM0 z0 r0 k0 o0
  rw [semXIR_seq]
  have hp : 2 ^ ℓ < 2 ^ 64 := by omega
  obtain ⟨a1, a2, a3⟩ := mcpLoop_sem I s0 hM0 (n := 2 ^ ℓ) (src := outA B ℓ) (str := 1) (dst := d) hp
    (by omega) (by simp only [regs]; omega) (by omega) (by omega) (fun i hi ↦ Or.inl (by omega))
    (fun i _ ↦ by simp only [regs]; omega) r0.1 r0.2.1 r0.2.2
  have a4 := sem_o I (mcpLoop (2 ^ ℓ)) s0 rfl
  have z1 := size_sem I (mcpLoop (2 ^ ℓ)) s0
  have kr : ∀ r, r < regs → KeepC r → rd (semXIR I (mcpLoop (2 ^ ℓ)) s0).M r = rd s0.M r := fun r hr hk ↦
    a2 r hk (Or.inl (by simp only [regs] at hr; omega))
  generalize semXIR I (mcpLoop (2 ^ ℓ)) s0 = s1 at a1 a2 a3 a4 z1 kr
  have kc : ∀ r, rRd ≤ r → r < regs → KeepC r := fun r h1 h2 ↦ by
    simp only [KeepC, rRd, regs, yV, ySr, yDs, yC, yN, cTmp] at h1 h2 ⊢
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  have q1 : ∀ r, rRd ≤ r → r < regs → rd s1.M r = rd s.M r := fun r h1 h2 ↦ by
    rw [kr r h2 (kc r h1 h2), k0 r (by simp only [rRd, ySr] at h1 ⊢; omega) (by simp only [rRd, yStr] at h1 ⊢; omega)
      (by simp only [rRd, yDs] at h1 ⊢; omega)]
  have h1 : rd s1.M cOne = 1 := a3.2 0 (by decide)
  have ws : WF (.blk [.op .add rDs rDs rSt, .op .add rLn rLn cOne]) := by simp +decide [WF]
  refine ⟨fun x hx ↦ ?_, fun x hx hx' ↦ ?_, inv_sem I ws a3, a4.trans o0, ?_, ?_, fun r h1 h2 h3 h4 ↦ ?_⟩
  · rw [rd_blk_of_not_dst I _ s1 (by simp [Prim.dst, rDs, rLn]; omega), a1 x hx, Nat.one_mul,
      k0 _ (by simp only [ySr]; omega) (by simp only [yStr]; omega) (by simp only [yDs]; omega)]
  · rw [rd_blk_of_not_dst I _ s1 (by simp [Prim.dst, rDs, rLn]; simp only [regs] at hx; omega),
      a2 x (keepC_of_regs hx) hx', k0 _ (by simp only [ySr, regs] at hx ⊢; omega) (by simp only [yStr, regs] at hx ⊢; omega)
        (by simp only [yDs, regs] at hx ⊢; omega)]
  · rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [size_set, rDs, rLn]; omega)) only [rd_set_self, rd_set_ne]
    rw [q1 rDs (by decide) (by decide), q1 rSt (by decide) (by decide), hD, hK, add_toWord]
  · rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [size_set, rDs, rLn]; omega)) only [rd_set_self, rd_set_ne]
    rw [h1, q1 rLn (by decide) (by decide), hQ, add_one_toWord]
  · rw [rd_blk_of_not_dst I _ s1 (by simp [Prim.dst]; exact ⟨Ne.symm h3, Ne.symm h4⟩), q1 r h1 h2]

/-! ## The lanes of a round -/

/-- **The lanes of a round on the machine**, a loop over the lanes: lane `q`'s decoded word is at `colB + str·q`. -/
theorem lanesX_sem (I : Array Word) {N ℓ B colB str n r : ℕ} {S : List ℕ} (ld : XIR) (M₀ : Mem)
    (ys : ℕ → ℕ → BF64) (hN : ℓ + 1 ≤ N) (hN64 : N ≤ 64) (hB : regs ≤ B) (hm : S.length ≤ 2 ^ ℓ)
    (hSn : ∀ j ∈ S, j < 2 ^ ℓ) (hcol : fdEnd B ℓ ≤ colB) (hstr : 2 ^ ℓ ≤ str) (h64 : colB + str * n < 2 ^ 64)
    (hw : WF ld) (hl : AllBelow rRd ld)
    (hld : ∀ q < n, LoadOkB I (.seq (.blk [.const rRd (toWord r), .const rLn (toWord q)]) ld) ℓ B M₀ (ys q))
    (s : St) (hM : Inv s.M) (hL : LamOk N ℓ B S s.M) (h0 : ∀ x, regs ≤ x → x < B → rd s.M x = rd M₀ x)
    (hsz : colB + str * n ≤ s.M.size) (hR : rd s.M rRd = toWord r) (hQ : rd s.M rLn = toWord 0)
    (hD : rd s.M rDs = toWord colB) (hK : rd s.M rSt = toWord str) (hn : rd s.M nLn = toWord n) :
    (∀ q < n, ∀ x < 2 ^ ℓ, rdK (semXIR I (lanesX N ℓ S.length B ld n) s).M (colB + str * q + x) =
        fd1 N ℓ S (ys q) x) ∧
      Inv (semXIR I (lanesX N ℓ S.length B ld n) s).M ∧ (semXIR I (lanesX N ℓ S.length B ld n) s).o = s.o ∧
      (semXIR I (lanesX N ℓ S.length B ld n) s).M.size = s.M.size ∧
      LamOk N ℓ B S (semXIR I (lanesX N ℓ S.length B ld n) s).M ∧
      rd (semXIR I (lanesX N ℓ S.length B ld n) s).M rRd = toWord r ∧
      ∀ x, regs ≤ x → (x < B ∨ (fdEnd B ℓ ≤ x ∧ x < colB) ∨ colB + str * n ≤ x) →
        rd (semXIR I (lanesX N ℓ S.length B ld n) s).M x = rd s.M x := by
  have hB' : 256 ≤ B := hB
  have eE : fdEnd B ℓ = B + 4096 + 11 * 2 ^ ℓ := rfl
  have eY : yA B ℓ = B + 4096 + 2 ^ ℓ := rfl
  have eG : gA B ℓ = B + 4096 + 2 * 2 ^ ℓ := rfl
  have eO : outA B ℓ = B + 4096 + 3 * 2 ^ ℓ := rfl
  have eT : tA B ℓ = B + 4096 + 4 * 2 ^ ℓ := rfl
  have hp1 : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
  have hnn : n ≤ str * n := Nat.le_mul_of_pos_left n (by omega)
  have hn64 : n < 2 ^ 64 := by omega
  let P : ℕ → St → Prop := fun j s' ↦ Inv s'.M ∧ s'.M.size = s.M.size ∧ s'.o = s.o ∧ LamOk N ℓ B S s'.M ∧
    rd s'.M rRd = toWord r ∧ rd s'.M rLn = toWord j ∧ rd s'.M rDs = toWord (colB + str * j) ∧
    rd s'.M rSt = toWord str ∧
    (∀ q < j, ∀ x < 2 ^ ℓ, rdK s'.M (colB + str * q + x) = fd1 N ℓ S (ys q) x) ∧
    ∀ x, regs ≤ x → (x < B ∨ (fdEnd B ℓ ≤ x ∧ x < colB) ∨ colB + str * j ≤ x) → rd s'.M x = rd s.M x
  have hE : ∀ x, x ≠ cLn → x ≠ cTmp → rd (entryK cLn nLn (toWord n) s.M) x = rd s.M x :=
    fun x h1 h2 ↦ entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have hEr : ∀ x, regs ≤ x → rd (entryK cLn nLn (toWord n) s.M) x = rd s.M x := fun x hx ↦
    hE x (ne_of_regs hx (by decide)) (ne_of_regs hx (by decide))
  have hP0 : P 0 ⟨entryK cLn nLn (toWord n) s.M, s.o⟩ := by
    refine ⟨inv_entryK hM (by decide), size_entryK .., rfl,
      lamOk_of_frame' hN64 hL (fun x hx _ _ ↦ hEr x hx) hB hm, ?_, ?_, ?_, ?_,
      fun q hq ↦ absurd hq (Nat.not_lt_zero _), fun x hx _ ↦ hEr x hx⟩ <;> dsimp only
    · rw [hE rRd (by decide) (by decide), hR]
    · rw [hE rLn (by decide) (by decide), hQ]
    · rw [hE rDs (by decide) (by decide), hD, Nat.mul_zero, Nat.add_zero]
    · rw [hE rSt (by decide) (by decide), hK]
  have hstep : ∀ j s', j < n → P j s' → P (j + 1) (decS cLn (semXIR I (laneX N ℓ S.length B ld) s')) := by
    rintro j s' hj ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10⟩
    have hsj : colB + str * j + str ≤ colB + str * n := by
      have := Nat.mul_le_mul_left str (show j + 1 ≤ n by omega); rw [Nat.mul_succ] at this; omega
    have h0' : ∀ x, regs ≤ x → x < B → rd s'.M x = rd M₀ x := fun x hx hxB ↦ by
      rw [i10 x hx (Or.inl hxB), h0 x hx hxB]
    simp only [laneX, semXIR_seq]
    -- the loader
    obtain ⟨a1, a2, a3, a4⟩ := hld j hj s' i1 (by omega) h0'
    rw [sem_setRQ I ld s' i5 i6] at a1 a2 a3 a4
    have r1 : ∀ x, rRd ≤ x → x < regs → rd (semXIR I ld s').M x = rd s'.M x := fun x h1 h2 ↦
      rd_low I hw hl s' i1 h1 h2
    have z1 := size_sem I ld s'
    have L1 : LamOk N ℓ B S (semXIR I ld s').M := lamOk_of_frame' hN64 i4
      (fun x hx _ hx' ↦ a4 x hx (by omega)) hB hm
    generalize semXIR I ld s' = s1 at a1 a2 a3 a4 r1 z1 L1
    -- the lane
    obtain ⟨b1, b2, b3, b4⟩ := laneIR_sem I s1 a2 (y := ys j) hN hN64 hB (by omega) (by omega) hm hSn L1 a1
    have r2 : ∀ x, rRd ≤ x → x < regs → rd (semXIR I (laneIR N ℓ S.length B) s1).M x = rd s1.M x :=
      fun x h1 h2 ↦ frame I _ s1 (wf_laneIR ..) a2 x h2 (nw_laneIR _ _ _ _ (by simp only [rRd] at h1; omega))
    have z2 := size_sem I (laneIR N ℓ S.length B) s1
    generalize semXIR I (laneIR N ℓ S.length B) s1 = s2 at b1 b2 b3 b4 r2 z2
    -- the copy
    obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := cpyX_sem I s2 b2 (ℓ := ℓ) (B := B) (d := colB + str * j) (k := str)
      (j := j) hB (by omega) (by omega) hstr (by omega)
      (by rw [r2 rDs (by decide) (by decide), r1 rDs (by decide) (by decide), i7])
      (by rw [r2 rSt (by decide) (by decide), r1 rSt (by decide) (by decide), i8])
      (by rw [r2 rLn (by decide) (by decide), r1 rLn (by decide) (by decide), i6])
    have z3 := size_sem I (cpyX ℓ B) s2
    generalize semXIR I (cpyX ℓ B) s2 = s3 at c1 c2 c3 c4 c5 c6 c7 z3
    have dS : ∀ x, x ≠ cLn → rd (decS cLn s3).M x = rd s3.M x := fun x hx ↦ rd_decS (Ne.symm hx) _
    have e1 : str * (j + 1) = str * j + str := Nat.mul_succ str j
    refine ⟨inv_decS c3 (by decide), by rw [size_decS]; omega, c4.trans (b3.trans (a3.trans i3)),
      lamOk_of_frame' hN64 L1 (fun x hx hxE hx' ↦ by
        rw [dS x (ne_of_regs hx (by decide)), c2 x hx (Or.inl (by omega)), b4 x hx (by omega)]) hB hm,
      ?_, ?_, ?_, ?_, fun q hq x hx ↦ ?_, fun x hx hx' ↦ ?_⟩
    · rw [dS rRd (by decide), c7 rRd (by decide) (by decide) (by decide) (by decide),
        r2 rRd (by decide) (by decide), r1 rRd (by decide) (by decide), i5]
    · rw [dS rLn (by decide), c6]
    · rw [dS rDs (by decide), c5, e1, Nat.add_assoc]
    · rw [dS rSt (by decide), c7 rSt (by decide) (by decide) (by decide) (by decide),
        r2 rSt (by decide) (by decide), r1 rSt (by decide) (by decide), i8]
    · by_cases hqj : q = j
      · subst hqj
        rw [← b1 x hx]
        exact rdK_eq ((dS _ (ne_of_regs (by simp only [regs]; omega) (by decide))).trans (c1 x hx))
      · have hq' : q < j := by omega
        have hlt : colB + str * q + x < colB + str * j := by
          have := Nat.mul_le_mul_left str (show q + 1 ≤ j by omega); rw [Nat.mul_succ] at this; omega
        rw [← i9 q hq' x hx]
        refine rdK_eq ?_
        have hx0 : regs ≤ colB + str * q + x := by simp only [regs]; omega
        rw [dS _ (ne_of_regs hx0 (by decide)), c2 _ hx0 (Or.inl hlt), b4 _ hx0 (by omega), a4 _ hx0 (by omega)]
    · rw [e1] at hx'
      rw [dS x (ne_of_regs hx (by decide)), c2 x hx (by omega), b4 x hx (by omega), a4 x hx (by omega),
        i10 x hx (by omega)]
  have hfin := loopK_run I (laneX N ℓ S.length B ld) P s hM (by decide : 4 < cLn) (by decide : cLn < regs)
    (by decide : nLn ≠ cLn) hn hn64 hP0 hstep
  obtain ⟨f1, f2, f3, f4, f5, -, -, -, f9, f10⟩ := hfin
  exact ⟨f9, f1, f3, f2, f4, f5, f10⟩

/-! ## A round -/

/-- What a round leaves: the lanes decoded against `S`, `Inv`, the output, the heap below `B`, in `[fdEnd, colB)`
and from `colB + str·n` kept. -/
def RoundPost (N ℓ B colB str n : ℕ) (S : List ℕ) (ys : ℕ → ℕ → BF64) (s s' : St) : Prop :=
  Inv s'.M ∧ s'.M.size = s.M.size ∧ s'.o = s.o ∧
    (∀ q < n, ∀ x < 2 ^ ℓ, rdK s'.M (colB + str * q + x) = fd1 N ℓ S (ys q) x) ∧
    ∀ x, regs ≤ x → (x < B ∨ (fdEnd B ℓ ≤ x ∧ x < colB) ∨ colB + str * n ≤ x) → rd s'.M x = rd s.M x

/-- **A round on the machine**: the builder writes `S`, `Λ` is built, the lane loop decodes every lane; the round
index moves on. -/
theorem roundL_sem (I : Array Word) {N ℓ B colB str r : ℕ} (g : GroupX) {S : List ℕ} {Pre : St → Prop}
    (M₀ : Mem) (ys : ℕ → ℕ → BF64) (hN : ℓ + 1 ≤ N) (hN64 : N ≤ 64) (hB : regs ≤ B) (hm : S.length ≤ 2 ^ ℓ)
    (hSn : ∀ j ∈ S, j < 2 ^ ℓ) (hcol : fdEnd B ℓ ≤ colB) (hstr : 2 ^ ℓ ≤ str) (h64 : colB + str * g.n < 2 ^ 64)
    (hmS : S.length = g.m) (hsw : WF g.sb) (hsl : AllBelow rRd g.sb) (hw : WF g.ld) (hl : AllBelow rRd g.ld)
    (hsb : SbOkW I g.sb B ℓ S Pre)
    (hld : ∀ q < g.n, LoadOkB I (.seq (.blk [.const rRd (toWord r), .const rLn (toWord q)]) g.ld) ℓ B M₀ (ys q))
    (s : St) (hM : Inv s.M) (hP : Pre s) (h0 : ∀ x, regs ≤ x → x < B → rd s.M x = rd M₀ x)
    (hsz : colB + str * g.n ≤ s.M.size) (hR : rd s.M rRd = toWord r) :
    RoundPost N ℓ B colB str g.n S ys s (semXIR I (roundL N ℓ B colB str g) s) ∧
      rd (semXIR I (roundL N ℓ B colB str g) s).M rRd = toWord (r + 1) := by
  have hB' : 256 ≤ B := hB
  have eE : fdEnd B ℓ = B + 4096 + 11 * 2 ^ ℓ := rfl
  have eS : sA B = B + 4096 := rfl
  have eT : tA B ℓ = B + 4096 + 4 * 2 ^ ℓ := rfl
  have hp1 : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
  have hnn : g.n ≤ str * g.n := Nat.le_mul_of_pos_left g.n (by omega)
  rw [roundL, ← hmS, semXIR_seq]
  -- the builder
  obtain ⟨a1, a2, a3, a4⟩ := hsb s hP hM (by omega)
  have z1 := size_sem I g.sb s
  have r1 : ∀ x, rRd ≤ x → x < regs → rd (semXIR I g.sb s).M x = rd s.M x := fun x h1 h2 ↦
    rd_low I hsw hsl s hM h1 h2
  have h01 : ∀ x, regs ≤ x → x < B → rd (semXIR I g.sb s).M x = rd M₀ x := fun x hx hxB ↦ by
    rw [a4 x hx (Or.inl (by omega)), h0 x hx hxB]
  generalize semXIR I g.sb s = s1 at a1 a2 a3 a4 z1 r1 h01
  rw [semXIR_seq]
  -- `Λ`
  obtain ⟨b1, b2, b3, b4⟩ := lamIR_sem I s1 a2 hN hN64 hB (by omega) (by omega) hm hSn a1
  have z2 := size_sem I (lamIR N ℓ S.length B) s1
  have r2 : ∀ x, rRd ≤ x → x < regs → rd (semXIR I (lamIR N ℓ S.length B) s1).M x = rd s1.M x :=
    fun x h1 h2 ↦ frame I _ s1 (wf_lamIR ..) a2 x h2 (nw_lamIR _ _ _ _ (by simp only [rRd] at h1; omega))
  have h02 : ∀ x, regs ≤ x → x < B → rd (semXIR I (lamIR N ℓ S.length B) s1).M x = rd M₀ x := fun x hx hxB ↦ by
    rw [b4 x hx (Or.inl hxB), h01 x hx hxB]
  generalize semXIR I (lamIR N ℓ S.length B) s1 = s2 at b1 b2 b3 b4 z2 r2 h02
  rw [semXIR_seq]
  -- the lane registers
  have hs2 : 256 ≤ s2.M.size := by have := b2.1; simpa only [regs] using this
  have w3 : WF (.blk [.const rLn 0, .const rDs (toWord colB), .const rSt (toWord str), .const nLn (toWord g.n)]) :=
    by simp +decide [WF, Prim.dst, rLn, rDs, rSt, nLn]
  have hM3 := inv_sem I w3 b2
  have z3 := size_sem I (.blk [.const rLn 0, .const rDs (toWord colB), .const rSt (toWord str),
    .const nLn (toWord g.n)]) s2
  have v3 : rd (semXIR I (.blk [.const rLn 0, .const rDs (toWord colB), .const rSt (toWord str),
        .const nLn (toWord g.n)]) s2).M rLn = toWord 0 ∧
      rd (semXIR I (.blk [.const rLn 0, .const rDs (toWord colB), .const rSt (toWord str),
        .const nLn (toWord g.n)]) s2).M rDs = toWord colB ∧
      rd (semXIR I (.blk [.const rLn 0, .const rDs (toWord colB), .const rSt (toWord str),
        .const nLn (toWord g.n)]) s2).M rSt = toWord str ∧
      rd (semXIR I (.blk [.const rLn 0, .const rDs (toWord colB), .const rSt (toWord str),
        .const nLn (toWord g.n)]) s2).M nLn = toWord g.n := by
    rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp (disch := first | decide | (simp only [size_set, rLn, rDs, rSt, nLn]; omega)) only [rd_set_self,
      rd_set_ne] <;> rfl
  have k3 : ∀ x, (x = rRd ∨ regs ≤ x) → rd (semXIR I (.blk [.const rLn 0, .const rDs (toWord colB),
      .const rSt (toWord str), .const nLn (toWord g.n)]) s2).M x = rd s2.M x := fun x hx ↦ by
    refine rd_blk_of_not_dst I _ s2 ?_
    simp only [List.mem_cons, List.mem_nil_iff, or_false]
    rintro p (rfl | rfl | rfl | rfl) <;> simp only [Prim.dst] <;> rcases hx with rfl | hx <;>
      first | decide | (simp only [regs, rLn, rDs, rSt, nLn] at hx ⊢; omega)
  have o3 : (semXIR I (.blk [.const rLn 0, .const rDs (toWord colB), .const rSt (toWord str),
    .const nLn (toWord g.n)]) s2).o = s2.o := rfl
  generalize semXIR I (.blk [.const rLn 0, .const rDs (toWord colB), .const rSt (toWord str),
    .const nLn (toWord g.n)]) s2 = s3 at hM3 z3 v3 k3 o3
  have L3 : LamOk N ℓ B S s3.M := lamOk_of_frame' hN64 b1 (fun x hx _ _ ↦ k3 x (Or.inr hx)) hB hm
  rw [semXIR_seq]
  -- the lanes
  obtain ⟨c1, c2, c3, c4, -, c6, c7⟩ := lanesX_sem I g.ld M₀ ys hN hN64 hB hm hSn hcol hstr h64 hw hl hld s3 hM3
    L3 (fun x hx hxB ↦ by rw [k3 x (Or.inr hx), h02 x hx hxB]) (by omega)
    (by rw [k3 rRd (Or.inl rfl), r2 rRd le_rfl (by decide), r1 rRd le_rfl (by decide), hR]) v3.1 v3.2.1 v3.2.2.1
    v3.2.2.2
  generalize semXIR I (lanesX N ℓ S.length B g.ld g.n) s3 = s4 at c1 c2 c3 c4 c6 c7
  -- the round index
  have h1 : rd s4.M cOne = 1 := c2.2 0 (by decide)
  have kb : ∀ x, regs ≤ x → rd (semXIR I (.blk [.op .add rRd rRd cOne]) s4).M x = rd s4.M x := fun x hx ↦
    rd_blk_of_not_dst I _ s4 (by simp only [List.mem_singleton, forall_eq, Prim.dst]; exact
      (ne_of_regs hx (by decide)).symm)
  refine ⟨⟨inv_sem I (P := .blk [.op .add rRd rRd cOne]) (by simp +decide [WF, Prim.dst, rRd]) c2,
    by rw [size_sem]; omega, c3.trans (o3.trans (b3.trans a3)), fun q hq x hx ↦ ?_, fun x hx hx' ↦ ?_⟩, ?_⟩
  · rw [← c1 q hq x hx]
    exact rdK_eq (kb _ (by simp only [regs]; omega))
  · rw [kb x hx, c7 x hx hx', k3 x (Or.inr hx), b4 x hx (by omega), a4 x hx (by omega)]
  · rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by simp only [rRd]; omega), h1, c6, add_one_toWord]

/-! ## A group of rounds -/

/-- A predicate of the heap (and the output): registers do not matter. -/
def HeapPred (Q : St → Prop) : Prop :=
  ∀ s s' : St, s'.M.size = s.M.size → s'.o = s.o → (∀ x, regs ≤ x → rd s'.M x = rd s.M x) → Q s → Q s'

/-- **A group of rounds on the machine**, a loop over the rounds: round `j` (index `r0 + j`) runs the builder of
`Ss j` and the lanes `ys j`; an invariant `Q` that every round carries holds after the group. -/
theorem groupX_sem (I : Array Word) {N ℓ B colB str r0 : ℕ} (g : GroupX) (M₀ : Mem) (Ss : ℕ → List ℕ)
    (ys : ℕ → ℕ → ℕ → BF64) (Q : ℕ → St → Prop) (hN : ℓ + 1 ≤ N) (hN64 : N ≤ 64) (hB : regs ≤ B)
    (hcol : fdEnd B ℓ ≤ colB) (hstr : 2 ^ ℓ ≤ str) (h64 : colB + str * g.n < 2 ^ 64) (hr64 : r0 + g.nr < 2 ^ 64)
    (hmS : ∀ j < g.nr, (Ss j).length = g.m) (hm : g.m ≤ 2 ^ ℓ) (hSn : ∀ j < g.nr, ∀ x ∈ Ss j, x < 2 ^ ℓ)
    (hsw : WF g.sb) (hsl : AllBelow rRd g.sb) (hw : WF g.ld) (hl : AllBelow rRd g.ld) (hQ : ∀ j, HeapPred (Q j))
    (hsb : ∀ j < g.nr, SbOkW I g.sb B ℓ (Ss j) (fun s ↦ Q j s ∧ rd s.M rRd = toWord (r0 + j)))
    (hld : ∀ j < g.nr, ∀ q < g.n,
      LoadOkB I (.seq (.blk [.const rRd (toWord (r0 + j)), .const rLn (toWord q)]) g.ld) ℓ B M₀ (ys j q))
    (hstep : ∀ j < g.nr, ∀ s s', Q j s → RoundPost N ℓ B colB str g.n (Ss j) (ys j) s s' → Q (j + 1) s')
    (s : St) (hM : Inv s.M) (hQ0 : Q 0 s) (hR : rd s.M rRd = toWord r0)
    (h0 : ∀ x, regs ≤ x → x < B → rd s.M x = rd M₀ x) (hsz : colB + str * g.n ≤ s.M.size) :
    Q g.nr (semXIR I (groupX N ℓ B colB str g) s) ∧ Inv (semXIR I (groupX N ℓ B colB str g) s).M ∧
      (semXIR I (groupX N ℓ B colB str g) s).o = s.o ∧
      (semXIR I (groupX N ℓ B colB str g) s).M.size = s.M.size ∧
      rd (semXIR I (groupX N ℓ B colB str g) s).M rRd = toWord (r0 + g.nr) ∧
      ∀ x, regs ≤ x → x < B → rd (semXIR I (groupX N ℓ B colB str g) s).M x = rd M₀ x := by
  have hs := hM.1
  simp only [regs] at hs
  rw [groupX, semXIR_seq]
  have w0 : WF (.blk [.const nRd (toWord g.nr)]) := by simp +decide [WF, Prim.dst, nRd]
  have hM0 := inv_sem I w0 hM
  have z0 := size_sem I (.blk [.const nRd (toWord g.nr)]) s
  have v0 : rd (semXIR I (.blk [.const nRd (toWord g.nr)]) s).M nRd = toWord g.nr := by
    rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by simp only [nRd]; omega)]
  have k0 : ∀ x, x ≠ nRd → rd (semXIR I (.blk [.const nRd (toWord g.nr)]) s).M x = rd s.M x := fun x hx ↦
    rd_blk_of_not_dst I _ s (by simp only [List.mem_singleton, forall_eq, Prim.dst]; exact Ne.symm hx)
  have Q0 : Q 0 (semXIR I (.blk [.const nRd (toWord g.nr)]) s) :=
    hQ 0 s _ z0 rfl (fun x hx ↦ k0 x (ne_of_regs hx (by decide))) hQ0
  have o0 : (semXIR I (.blk [.const nRd (toWord g.nr)]) s).o = s.o := rfl
  generalize semXIR I (.blk [.const nRd (toWord g.nr)]) s = s0 at hM0 z0 v0 k0 Q0 o0
  let P : ℕ → St → Prop := fun j s' ↦ Q j s' ∧ Inv s'.M ∧ s'.o = s.o ∧ s'.M.size = s.M.size ∧
    rd s'.M rRd = toWord (r0 + j) ∧ ∀ x, regs ≤ x → x < B → rd s'.M x = rd M₀ x
  have hE : ∀ x, x ≠ cRd → x ≠ cTmp → rd (entryK cRd nRd (toWord g.nr) s0.M) x = rd s0.M x :=
    fun x h1 h2 ↦ entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have hEr : ∀ x, regs ≤ x → rd (entryK cRd nRd (toWord g.nr) s0.M) x = rd s0.M x := fun x hx ↦
    hE x (ne_of_regs hx (by decide)) (ne_of_regs hx (by decide))
  have hP0 : P 0 ⟨entryK cRd nRd (toWord g.nr) s0.M, s0.o⟩ := by
    refine ⟨hQ 0 s0 _ (size_entryK ..) rfl hEr Q0, inv_entryK hM0 (by decide), o0, (size_entryK ..).trans z0,
      ?_, fun x hx hxB ↦ ?_⟩ <;> dsimp only
    · rw [hE rRd (by decide) (by decide), k0 rRd (by decide), hR, Nat.add_zero]
    · rw [hEr x hx, k0 x (ne_of_regs hx (by decide)), h0 x hx hxB]
  have hstep' : ∀ j s', j < g.nr → P j s' →
      P (j + 1) (decS cRd (semXIR I (roundL N ℓ B colB str g) s')) := by
    rintro j s' hj ⟨i1, i2, i3, i4, i5, i6⟩
    obtain ⟨⟨p1, p2, p3, p4, p5⟩, p6⟩ := roundL_sem I g (S := Ss j)
      (Pre := fun s ↦ Q j s ∧ rd s.M rRd = toWord (r0 + j)) M₀ (ys j) hN hN64 hB (by rw [hmS j hj]; exact hm)
      (hSn j hj) hcol hstr h64 (hmS j hj) hsw hsl hw hl (hsb j hj) (hld j hj) s' i2 ⟨i1, i5⟩ i6
      (by omega) i5
    have q1 := hstep j hj s' _ i1 ⟨p1, p2, p3, p4, p5⟩
    generalize semXIR I (roundL N ℓ B colB str g) s' = s'' at p1 p2 p3 p4 p5 p6 q1
    have dS : ∀ x, x ≠ cRd → rd (decS cRd s'').M x = rd s''.M x := fun x hx ↦ rd_decS (Ne.symm hx) _
    refine ⟨hQ (j + 1) s'' _ (size_decS ..) rfl (fun x hx ↦ dS x (ne_of_regs hx (by decide))) q1,
      inv_decS p1 (by decide), p3.trans i3, by rw [size_decS]; omega, ?_, fun x hx hxB ↦ ?_⟩
    · rw [dS rRd (by decide), p6, Nat.add_assoc]
    · rw [dS x (ne_of_regs hx (by decide)), p5 x hx (Or.inl hxB), i6 x hx hxB]
  have hfin := loopK_run I (roundL N ℓ B colB str g) P s0 hM0 (by decide : 4 < cRd) (by decide : cRd < regs)
    (by decide : nRd ≠ cRd) v0 (by omega) hP0 hstep'
  exact hfin

end Lvm6.X

end ScopeLvm6XDescLoop

section ScopeLvm6XDescSb
-- lvm6 X8a (X7b §3 items 1–2): toward `sbIR` meeting `SbOkW` with `S = sbSpec`: the
-- listing loop writes the first `d + 3` zero flags (`scanIR_sem`), the lane loop runs `occ ≤ K` lanes
-- (`loopK_runLe`, `laneB_sem`). New.


/-!
# The builder meets `SbOkW`

* **`take_filter_succ`**: the first `k` of a filtered range, one position further.
* **`scanIR_sem`**: from flags `flag[j] = 0 ↔ G j`, the listing loop writes `((range 2^ℓ).filter G).take (d + 3)`
  at `sA B` and no other heap word.
* **`PreB`**: the round register holds `r` and the heap outside the scratch `[sA B, fdEnd B ℓ)` is `M₀`'s; the
  pieces of `sbIR_okW` (`sbPro_run`, `sbSpec_eq`, the `of_heap` transfers); **`sbSpec_eq_agreeS`**. X8a's assembled
  `sbIR_okW` (prologue, table, flags, lane loop, listing) hit a `whnf` heartbeat timeout and is not in this module.
-/

set_option autoImplicit false

namespace Lvm6.X

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset

attribute [local irreducible] entryK storeM

/-! ## The listing -/

theorem take_filter_succ (g : ℕ → Bool) (k j : ℕ) :
    ((List.range (j + 1)).filter g).take k =
      if g j = true ∧ (((List.range j).filter g).take k).length < k then
        ((List.range j).filter g).take k ++ [j] else ((List.range j).filter g).take k := by
  rw [List.range_succ, List.filter_append, List.take_append]
  by_cases hg : g j = true
  · simp only [List.filter_cons, hg, ↓reduceIte, List.filter_nil, List.length_take, true_and]
    split_ifs with h
    · have e : k - ((List.range j).filter g).length = (k - ((List.range j).filter g).length - 1) + 1 := by omega
      rw [e, List.take_succ_cons, List.take_nil]
    · have e : k - ((List.range j).filter g).length = 0 := by omega
      rw [e, List.take_zero, List.append_nil]
  · simp [List.filter_cons, hg]

/-- The listing's prologue. -/
def scPre (ℓ B d : ℕ) : List SOp := [.cst bF (toWord (flA B ℓ)), .cst bJ (toWord 0), .cst bCnt (toWord 0),
  .cst bS (toWord (sA B)), .cst bDm (toWord (d + 3)), .cst bZ0 (toWord 0), .cst bN2 (toWord (2 ^ ℓ))]
/-- The test. -/
def scA : List SOp := [.ld bf bF, .op .eq bz bf bZ0, .op .ltu bl bCnt bDm, .op .and bz bz bl]
/-- The count step. -/
def scInc : List SOp := [.op .add bS bS cOne, .op .add bCnt bCnt cOne]
/-- The position step. -/
def scB : List SOp := [.op .add bF bF cOne, .op .add bJ bJ cOne]

theorem scanIR_eq (ℓ B d : ℕ) : scanIR ℓ B d = .seq (sIR (scPre ℓ B d)) (.loopK bC2 bN2 (toWord (2 ^ ℓ))
    (.seq (sIR scA) (.seq (.ite bz (.seq (.store bS bJ) (sIR scInc)) (.blk [])) (sIR scB)))) := rfl

theorem ok_scPre (ℓ B d : ℕ) : ∀ o ∈ scPre ℓ B d, o.Ok := by
  simp +decide [scPre, SOp.Ok, Trk, regs, bF, bJ, bCnt, bS, bDm, bZ0, bN2]
theorem ok_scA : ∀ o ∈ scA, o.Ok := by simp +decide [scA, SOp.Ok, Trk, regs, bf, bF, bz, bZ0, bl, bCnt, bDm]
theorem ok_scInc : ∀ o ∈ scInc, o.Ok := by simp +decide [scInc, SOp.Ok, Trk, regs, bS, bCnt, cOne]
theorem ok_scB : ∀ o ∈ scB, o.Ok := by simp +decide [scB, SOp.Ok, Trk, regs, bF, bJ, cOne]

theorem scPre_run (H f : ℕ → Word) (ℓ B d : ℕ) :
    sLd H (scPre ℓ B d) f ∧ sRun H (scPre ℓ B d) f bF = toWord (flA B ℓ) ∧ sRun H (scPre ℓ B d) f bJ = toWord 0 ∧
      sRun H (scPre ℓ B d) f bCnt = toWord 0 ∧ sRun H (scPre ℓ B d) f bS = toWord (sA B) ∧
      sRun H (scPre ℓ B d) f bDm = toWord (d + 3) ∧ sRun H (scPre ℓ B d) f bZ0 = toWord 0 ∧
      sRun H (scPre ℓ B d) f bN2 = toWord (2 ^ ℓ) := by
  refine ⟨by simp [scPre, sLd, SOp.LdOk], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [↓reduceIte, Nat.reduceEqDiff, scPre, sRun, SOp.step, Function.update_apply, bF, bJ, bCnt, bS, bDm,
      bZ0, bN2]

/-- The test word: `(flag = 0) ∧ (cnt < d + 3)`. -/
theorem and01 (p q : Prop) [Decidable p] [Decidable q] :
    XOp.and.eval (if p then (1 : Word) else 0) (if q then 1 else 0) = 0 ↔ ¬ (p ∧ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq, XOp.eval] <;> decide

theorem scA_run (H f : ℕ → Word) {F c dm : ℕ} (hF : f bF = toWord F) (hZ : f bZ0 = toWord 0)
    (hC : f bCnt = toWord c) (hD : f bDm = toWord dm) (hF2 : F < 2 ^ 64) (hFr : regs ≤ F) (hc : c < 2 ^ 64)
    (hdm : dm < 2 ^ 64) :
    sLd H scA f ∧ (sRun H scA f bz = 0 ↔ ¬ (H F = 0 ∧ c < dm)) := by
  replace hF : f 197 = toWord F := hF
  replace hZ : f 207 = toWord 0 := hZ
  replace hC : f 205 = toWord c := hC
  replace hD : f 206 = toWord dm := hD
  have t0 : (toWord F).toNat = F := toNat_toWord hF2
  simp only [regs] at hFr
  refine ⟨?_, ?_⟩
  · simp only [↓reduceIte, Nat.reduceEqDiff, sLd, scA, SOp.LdOk, SOp.step, Function.update_apply, bf, bF, bz,
      bZ0, bl, bCnt, bDm, hF, t0, regs]
    try simp
    try omega
  · simp only [↓reduceIte, Nat.reduceEqDiff, sRun, scA, SOp.step, Function.update_apply, bf, bF, bz, bZ0, bl,
      bCnt, bDm, hF, hZ, hC, hD, t0]
    rw [show XOp.eq.eval (H F) (toWord 0) = if H F = 0 then 1 else 0 from rfl,
      show XOp.ltu.eval (toWord c) (toWord dm) = if c < dm then 1 else 0 by
        simp only [XOp.eval, toWord_lt_toWord hc hdm]]
    exact and01 _ _

theorem scInc_run (H f : ℕ → Word) {S c : ℕ} (hS : f bS = toWord S) (hC : f bCnt = toWord c) (h1 : f cOne = 1) :
    sLd H scInc f ∧ sRun H scInc f bS = toWord (S + 1) ∧ sRun H scInc f bCnt = toWord (c + 1) := by
  replace hS : f 203 = toWord S := hS
  replace hC : f 205 = toWord c := hC
  replace h1 : f 0 = 1 := h1
  refine ⟨by simp [sLd, scInc, SOp.LdOk], ?_, ?_⟩ <;>
    simp only [↓reduceIte, Nat.reduceEqDiff, sRun, scInc, SOp.step, Function.update_apply, bS, bCnt, cOne, hS, hC,
      h1, add_one_toWord]

theorem scB_run (H f : ℕ → Word) {F j : ℕ} (hF : f bF = toWord F) (hJ : f bJ = toWord j) (h1 : f cOne = 1) :
    sLd H scB f ∧ sRun H scB f bF = toWord (F + 1) ∧ sRun H scB f bJ = toWord (j + 1) := by
  replace hF : f 197 = toWord F := hF
  replace hJ : f 204 = toWord j := hJ
  replace h1 : f 0 = 1 := h1
  refine ⟨by simp [sLd, scB, SOp.LdOk], ?_, ?_⟩ <;>
    simp only [↓reduceIte, Nat.reduceEqDiff, sRun, scB, SOp.step, Function.update_apply, bF, bJ, cOne, hF, hJ,
      h1, add_one_toWord]

theorem getD_append_one (L : List ℕ) (j i : ℕ) (hi : i < L.length + 1) :
    (L ++ [j]).getD i 0 = if i < L.length then L.getD i 0 else j := by
  split_ifs with h
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
  · have e : i = L.length := by omega
    subst e
    simp [List.getD_eq_getElem?_getD]

/-- **The listing**: from flags `flag[j] = 0 ↔ G j`, it writes the first `d + 3` positions with `G` at `sA B`. -/
theorem scanIR_sem (I : Array Word) (s : St) (hM : Inv s.M) {ℓ B d : ℕ} (g : ℕ → Bool) (hB : regs ≤ B)
    (hE : fdEnd B ℓ < 2 ^ 64) (hsz : fdEnd B ℓ ≤ s.M.size) (hd : d + 3 ≤ 2 ^ ℓ)
    (hG : ∀ j < 2 ^ ℓ, rd s.M (flA B ℓ + j) = 0 ↔ g j = true) :
    let s' := semXIR I (scanIR ℓ B d) s
    let S := ((List.range (2 ^ ℓ)).filter g).take (d + 3)
    Inv s'.M ∧ (∀ i < S.length, rd s'.M (sA B + i) = toWord (S.getD i 0)) ∧
      ∀ x, regs ≤ x → (x < sA B ∨ sA B + (d + 3) ≤ x) → rd s'.M x = rd s.M x := by
  intro s' S
  have hs := hM.1
  have eS : sA B = B + 4096 := rfl
  have eF : flA B ℓ = B + 4096 + 2 ^ ℓ := rfl
  have eE : fdEnd B ℓ = B + 4096 + 11 * 2 ^ ℓ := rfl
  have hL : 2 ^ ℓ < 2 ^ 64 := by omega
  simp only [regs] at hB hs
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7⟩ := scPre_run (rd s.M) (rd s.M) ℓ B d
  obtain ⟨a1, a2, a3, -⟩ := sIR_sem I (rd s.M) (scPre ℓ B d) s (rd s.M) hM (ok_scPre ℓ B d) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) p0
  have z1 := size_sIR I (scPre ℓ B d) s
  simp only [s', scanIR_eq, semXIR_seq]
  generalize semXIR I (sIR (scPre ℓ B d)) s = s1 at a1 a2 a3 z1
  let L : ℕ → List ℕ := fun j ↦ ((List.range j).filter g).take (d + 3)
  have hLl : ∀ j, (L j).length ≤ d + 3 := fun j ↦ by simp only [L, List.length_take]; omega
  let Pinv : ℕ → St → Prop := fun j t ↦ Inv t.M ∧ t.M.size = s.M.size ∧
    rd t.M bF = toWord (flA B ℓ + j) ∧ rd t.M bJ = toWord j ∧ rd t.M bCnt = toWord (L j).length ∧
    rd t.M bS = toWord (sA B + (L j).length) ∧ rd t.M bDm = toWord (d + 3) ∧ rd t.M bZ0 = toWord 0 ∧
    (∀ i < (L j).length, rd t.M (sA B + i) = toWord ((L j).getD i 0)) ∧
    (∀ x, regs ≤ x → (x < sA B ∨ sA B + (d + 3) ≤ x) → rd t.M x = rd s.M x)
  have hE0 : ∀ i, i ≠ bC2 → i ≠ cTmp → rd (entryK bC2 bN2 (toWord (2 ^ ℓ)) s1.M) i = rd s1.M i :=
    fun i h1 h2 ↦ entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have hL0 : L 0 = [] := by simp [L]
  have h0 : Pinv 0 ⟨entryK bC2 bN2 (toWord (2 ^ ℓ)) s1.M, s1.o⟩ := by
    refine ⟨inv_entryK a3 (by decide), by simp only [size_entryK, z1], ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      fun x hx _ ↦ ?_⟩ <;> dsimp only
    · rw [hE0 _ (by decide) (by decide), a1 _ (trkB (by decide) (by decide)), p1, Nat.add_zero]
    · rw [hE0 _ (by decide) (by decide), a1 _ (trkB (by decide) (by decide)), p2]
    · rw [hE0 _ (by decide) (by decide), a1 _ (trkB (by decide) (by decide)), p3, hL0, List.length_nil]
    · rw [hE0 _ (by decide) (by decide), a1 _ (trkB (by decide) (by decide)), p4, hL0, List.length_nil, Nat.add_zero]
    · rw [hE0 _ (by decide) (by decide), a1 _ (trkB (by decide) (by decide)), p5]
    · rw [hE0 _ (by decide) (by decide), a1 _ (trkB (by decide) (by decide)), p6]
    · rw [hL0]; intro i hi; exact absurd hi (Nat.not_lt_zero _)
    · simp only [regs] at hx
      rw [hE0 _ (by simp only [bC2]; omega) (by simp only [cTmp]; omega), a2 x (by simp only [regs]; omega)]
  have hstep : ∀ j t, j < 2 ^ ℓ → Pinv j t → Pinv (j + 1) (decS bC2 (semXIR I
      (.seq (sIR scA) (.seq (.ite bz (.seq (.store bS bJ) (sIR scInc)) (.blk [])) (sIR scB))) t)) := by
    rintro j t hj ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10⟩
    have ht := i1.1
    have hc := hLl j
    obtain ⟨q0, q1⟩ := scA_run (rd t.M) (rd t.M) (F := flA B ℓ + j) (c := (L j).length) (dm := d + 3) i3 i8 i5
      i7 (by omega) (by simp only [regs]; omega) (by omega) (by omega)
    rw [semXIR_seq]
    obtain ⟨a1', a2', a3', -⟩ := sIR_sem I (rd t.M) scA t (rd t.M) i1 ok_scA (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) q0
    have z1' := size_sIR I scA t
    have rz := a1' bz (trkB (by decide) (by decide))
    have nA : ∀ r, Trk r → r ≠ bf → r ≠ bz → r ≠ bl → rd (semXIR I (sIR scA) t).M r = rd t.M r :=
      fun r hr h1 h2 h3 ↦ by rw [a1' r hr, sRun_frame _ _ _ _ (by simp [scA, SOp.dst]; omega)]
    -- the flag of `j` is `t`'s, which is `s`'s
    have hfl : rd t.M (flA B ℓ + j) = rd s.M (flA B ℓ + j) := i10 _ (by simp only [regs]; omega) (by omega)
    generalize semXIR I (sIR scA) t = t1 at a1' a2' a3' z1' rz nA
    rw [semXIR_seq, semXIR_ite]
    have hLs := take_filter_succ g (d + 3) j
    have eL : L (j + 1) = ((List.range (j + 1)).filter g).take (d + 3) := rfl
    have eLj : L j = ((List.range j).filter g).take (d + 3) := rfl
    rw [← eL, ← eLj] at hLs
    -- after the branch: `t2`, with the count, the list and the heap
    obtain ⟨t2, ht2, hM2, z2, r2, c2, s2, l2, f2⟩ : ∃ t2, (if rd t1.M bz = 0 then semXIR I (.blk []) t1 else
        semXIR I (.seq (.store bS bJ) (sIR scInc)) t1) = t2 ∧ Inv t2.M ∧ t2.M.size = s.M.size ∧
        (∀ r, Trk r → r ≠ bS → r ≠ bCnt → rd t2.M r = rd t1.M r) ∧
        rd t2.M bCnt = toWord (L (j + 1)).length ∧ rd t2.M bS = toWord (sA B + (L (j + 1)).length) ∧
        (∀ i < (L (j + 1)).length, rd t2.M (sA B + i) = toWord ((L (j + 1)).getD i 0)) ∧
        (∀ x, regs ≤ x → (x < sA B ∨ sA B + (d + 3) ≤ x) → rd t2.M x = rd s.M x) := by
      refine ⟨_, rfl, ?_⟩
      have hgj : rd s.M (flA B ℓ + j) = 0 ↔ g j = true := hG j hj
      by_cases hz : rd t1.M bz = 0
      · rw [if_pos hz]
        have hn : ¬ (g j = true ∧ (L j).length < d + 3) := by
          rw [rz, q1, hfl] at hz; rwa [← hgj]
        rw [if_neg hn] at hLs
        refine ⟨a3', by rw [show semXIR I (.blk []) t1 = t1 from rfl, z1', i2], fun r _ _ _ ↦ rfl, ?_, ?_,
          fun i hi ↦ ?_, fun x hx hx' ↦ ?_⟩ <;> rw [show semXIR I (.blk []) t1 = t1 from rfl]
        · rw [hLs, nA _ (trkB (by decide) (by decide)) (by decide) (by decide) (by decide), i5]
        · rw [hLs, nA _ (trkB (by decide) (by decide)) (by decide) (by decide) (by decide), i6]
        · rw [hLs] at hi ⊢; rw [a2' _ (by simp only [regs]; omega), i9 i hi]
        · rw [a2' x hx, i10 x hx hx']
      · rw [if_neg hz]
        have hy : g j = true ∧ (L j).length < d + 3 := by
          rw [rz, q1, hfl] at hz; push_neg at hz; rwa [← hgj]
        rw [if_pos hy] at hLs
        have hlen : (L (j + 1)).length = (L j).length + 1 := by rw [hLs]; simp
        have hy2 := hy.2
        rw [semXIR_seq]
        obtain ⟨w1, w2, w3⟩ := store_sem I t1 a3' (p := bS) (v := bJ) (x := sA B + (L j).length) (by decide)
          (by decide) ((nA _ (trkB (by decide) (by decide)) (by decide) (by decide) (by decide)).trans i6)
          (by simp only [regs]; omega) (by omega) (by rw [z1', i2]; omega)
        have zw := size_sem I (.store bS bJ) t1
        generalize semXIR I (.store bS bJ) t1 = tw at w1 w2 w3 zw
        have rw' : ∀ r, Trk r → rd tw.M r = rd t1.M r := fun r hr ↦ by
          have := hr.1
          simp only [regs] at this
          exact w2 r (by omega) (by rcases hr.2 with h | h <;> simp only [cTmp] <;> omega)
        obtain ⟨u0, u1, u2⟩ := scInc_run (rd tw.M) (rd tw.M) (S := sA B + (L j).length) (c := (L j).length)
          ((rw' _ (trkB (by decide) (by decide))).trans ((nA _ (trkB (by decide) (by decide)) (by decide)
            (by decide) (by decide)).trans i6))
          ((rw' _ (trkB (by decide) (by decide))).trans ((nA _ (trkB (by decide) (by decide)) (by decide)
            (by decide) (by decide)).trans i5)) (w3.2 0 (by decide))
        obtain ⟨v1, v2, v3, -⟩ := sIR_sem I (rd tw.M) scInc tw (rd tw.M) w3 ok_scInc (fun _ _ ↦ rfl)
          (fun _ _ ↦ rfl) u0
        refine ⟨v3, by rw [size_sIR, zw, z1', i2], fun r hr h1 h2 ↦ ?_, ?_, ?_, fun i hi ↦ ?_,
          fun x hx hx' ↦ ?_⟩
        · rw [v1 r hr, sRun_frame _ _ _ _ (by simp [scInc, SOp.dst]; omega), rw' r hr]
        · rw [v1 _ (trkB (by decide) (by decide)), u2, hlen]
        · rw [v1 _ (trkB (by decide) (by decide)), u1, hlen, Nat.add_assoc]
        · rw [v2 _ (by simp only [regs]; omega)]
          rw [hlen] at hi
          rw [hLs, getD_append_one (L j) j i (by omega)]
          split_ifs with h
          · rw [w2 _ (by omega) (by simp only [cTmp]; omega), a2' _ (by simp only [regs]; omega), i9 i h]
          · have e : i = (L j).length := by omega
            subst e
            rw [w1, nA _ (trkB (by decide) (by decide)) (by decide) (by decide) (by decide), i4]
        · rw [v2 x hx, w2 x (by omega) (by simp only [regs] at hx; simp only [cTmp]; omega), a2' x hx,
            i10 x hx hx']
    rw [ht2]
    obtain ⟨b0, b1, b2⟩ := scB_run (rd t2.M) (rd t2.M) (F := flA B ℓ + j) (j := j)
      ((r2 _ (trkB (by decide) (by decide)) (by decide) (by decide)).trans
        ((nA _ (trkB (by decide) (by decide)) (by decide) (by decide) (by decide)).trans i3))
      ((r2 _ (trkB (by decide) (by decide)) (by decide) (by decide)).trans
        ((nA _ (trkB (by decide) (by decide)) (by decide) (by decide) (by decide)).trans i4)) (hM2.2 0 (by decide))
    obtain ⟨e1, e2, e3, -⟩ := sIR_sem I (rd t2.M) scB t2 (rd t2.M) hM2 ok_scB (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) b0
    have z3 := size_sIR I scB t2
    generalize semXIR I (sIR scB) t2 = t3 at e1 e2 e3 z3
    have hd : ∀ x, x ≠ bC2 → rd (decS bC2 t3).M x = rd t3.M x := fun x hx ↦ rd_decS (Ne.symm hx) _
    have nB : ∀ r, Trk r → r ≠ bF → r ≠ bJ → rd t3.M r = rd t2.M r := fun r hr h1 h2 ↦ by
      rw [e1 r hr, sRun_frame _ _ _ _ (by simp [scB, SOp.dst]; omega)]
    refine ⟨inv_decS e3 (by decide), by rw [size_decS, z3, z2], ?_, ?_, ?_, ?_, ?_, ?_, fun i hi ↦ ?_,
      fun x hx hx' ↦ ?_⟩
    · rw [hd _ (by decide), e1 _ (trkB (by decide) (by decide)), b1, Nat.add_assoc]
    · rw [hd _ (by decide), e1 _ (trkB (by decide) (by decide)), b2]
    · rw [hd _ (by decide), nB _ (trkB (by decide) (by decide)) (by decide) (by decide), c2]
    · rw [hd _ (by decide), nB _ (trkB (by decide) (by decide)) (by decide) (by decide), s2]
    · rw [hd _ (by decide), nB _ (trkB (by decide) (by decide)) (by decide) (by decide),
        r2 _ (trkB (by decide) (by decide)) (by decide) (by decide),
        nA _ (trkB (by decide) (by decide)) (by decide) (by decide) (by decide), i7]
    · rw [hd _ (by decide), nB _ (trkB (by decide) (by decide)) (by decide) (by decide),
        r2 _ (trkB (by decide) (by decide)) (by decide) (by decide),
        nA _ (trkB (by decide) (by decide)) (by decide) (by decide) (by decide), i8]
    · have := hLl (j + 1)
      rw [hd _ (by simp only [bC2]; omega), e2 _ (by simp only [regs]; omega), l2 i hi]
    · simp only [regs] at hx
      rw [hd _ (by simp only [bC2]; omega), e2 _ (by simp only [regs]; omega), f2 x (by simp only [regs]; omega) hx']
  have hfin := loopK_run I _ Pinv s1 a3 (c := bC2) (n := bN2) (K := 2 ^ ℓ) (by decide) (by decide) (by decide)
    ((a1 _ (trkB (by decide) (by decide))).trans p7) hL h0 hstep
  obtain ⟨f1, -, -, -, -, -, -, -, f9, f10⟩ := hfin
  exact ⟨f1, f9, f10⟩

/-! ## The builder -/

/-- **The builder's precondition**: the round register holds `r`, the heap outside the scratch is `M₀`'s. -/
def PreB (M₀ : Mem) (B ℓ r : ℕ) (s : St) : Prop := rd s.M xR = toWord r ∧ SrcEq M₀ B ℓ s.M

theorem ok_sbPro (tS : ℕ) : ∀ o ∈ sbPro tS, o.Ok := by
  simp +decide [sbPro, SOp.Ok, Trk, regs, bT, bU, bBase, bOcc, bQ, xR, cOne]

theorem sbPro_run (H f : ℕ → Word) {tS r : ℕ} (hR : f xR = toWord r) (h1 : f cOne = 1)
    (hT : r + r + tS + 1 < 2 ^ 64) (hTr : regs ≤ r + r + tS) :
    sLd H (sbPro tS) f ∧ sRun H (sbPro tS) f bBase = H (r + r + tS) ∧
      sRun H (sbPro tS) f bOcc = H (r + r + tS + 1) ∧ sRun H (sbPro tS) f bQ = toWord 0 := by
  replace hR : f 248 = toWord r := hR
  replace h1 : f 0 = 1 := h1
  simp only [regs] at hTr
  have t0 : (toWord (r + r + tS)).toNat = r + r + tS := toNat_toWord (by omega)
  have t1 : (toWord (r + r + tS + 1)).toNat = r + r + tS + 1 := toNat_toWord hT
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [↓reduceIte, Nat.reduceEqDiff, sLd, sbPro, SOp.LdOk, SOp.step, Function.update_apply, bT, bU, bBase,
      bOcc, bQ, xR, cOne, hR, h1, add_toWord, add_one_toWord, t0, t1, regs]
    try simp
    try omega
  all_goals simp only [↓reduceIte, Nat.reduceEqDiff, sRun, sbPro, SOp.step, Function.update_apply, bT, bU, bBase,
    bOcc, bQ, xR, cOne, hR, h1, add_toWord, add_one_toWord, t0, t1]

theorem SrcEq.of_heap {M₀ M M' : Mem} {B ℓ : ℕ} (h : SrcEq M₀ B ℓ M) (hh : ∀ x, regs ≤ x → rd M' x = rd M x) :
    SrcEq M₀ B ℓ M' := fun x hx hx' ↦ (hh x hx).trans (h x hx hx')

theorem TabOk.of_heap {N B ℓ : ℕ} {M M' : Mem} (h : TabOk N B ℓ M) (hB : regs ≤ B)
    (hh : ∀ x, regs ≤ x → rd M' x = rd M x) : TabOk N B ℓ M' := fun v hv i hi ↦ by
  have := h v hv i hi
  simp only [rdK] at this ⊢
  rw [hh _ (le_trans hB (by simp only [tbA', yA]; omega)), this]

theorem FlagInv.of_heap {M₀ M M' : Mem} {N ℓ B colB str d tS r q : ℕ} (h : FlagInv M₀ N ℓ B colB str d tS r q M)
    (hB : regs ≤ B) (hh : ∀ x, regs ≤ x → rd M' x = rd M x) : FlagInv M₀ N ℓ B colB str d tS r q M' :=
  fun j hj ↦ by rw [hh _ (le_trans hB (by simp only [flA, yA]; omega))]; exact h j hj

theorem hasOut_wtabNIR' (N tb : ℕ) : hasOut (wtabNIR N tb) = false := by
  simp [wtabNIR, row0NIR, row0Body, rowNIR, rowNBody, Lvm.X.mulK, Lvm.X.invK, hasOut]

theorem hasOut_fwdNIR' (N ℓ tb : ℕ) : hasOut (fwdNIR N ℓ tb) = false := by
  simp [fwdNIR, fStepN, flevelNIR, fpairNBody, farithIR, alphaNIR, alphaScanBit, Lvm.X.addK, Lvm.X.mulK, hasOut]

open Classical in
/-- `sbSpec` is the listing of the flags' predicate. -/
theorem sbSpec_eq (M₀ : Mem) (N ℓ colB str d tS r : ℕ) :
    sbSpec M₀ N ℓ colB str d tS r =
      ((List.range (2 ^ ℓ)).filter fun j ↦ decide (GoodB M₀ N ℓ colB str d tS r j)).take (d + 3) := by
  unfold sbSpec
  exact congrArg (List.take (d + 3)) (List.filter_congr fun j _ ↦ decide_eq_decide.2 Iff.rfl)

open Classical in
/-- **The bridge to X6b's extractor**: `sbSpec` is `agreeS ℓ (d + 1) good` for any `good` that agrees with `GoodB`
below `2^ℓ` (for the descent, `goodAt d Tc W` once the columns hold `Tc` and the table names `W`). -/
theorem sbSpec_eq_agreeS (M : Mem) (N ℓ colB str d tS r : ℕ) {good : ℕ → Prop}
    (hg : ∀ j < 2 ^ ℓ, GoodB M N ℓ colB str d tS r j ↔ good j) :
    sbSpec M N ℓ colB str d tS r = agreeS ℓ (d + 1) good := by
  classical
  rw [sbSpec_eq, agreeS]
  congr 1
  exact List.filter_congr fun j hj ↦ decide_eq_decide.2 (hg j (List.mem_range.1 hj))

end Lvm6.X

end ScopeLvm6XDescSb

section ScopeLvm6XDescGroups
-- lvm6 X8a (X7a's open item): a level's groups of rounds chained (`groupsX_sem`): group `k` starts at the level-wide
-- round `r` = the earlier groups' round count, its invariant and obligations are the level's at `r + j`; and a
-- level (`levelX_sem`): the transition, `rRd := 0`, the groups. New.


/-!
# A level's groups on the machine

* **`GroupSem … sz g r`**: group `g`'s obligations when its first round is the level's round `r` (X7a's
  `groupX_sem` hypotheses at `Ss (r + j)`, `ys (r + j)`, `Q (r + j)`; the copies fit a heap of `sz` words).
  **`GroupsSem`**: every group of the list at its offset (`r`, then `r + nr`, …).
* **`groupsX_sem`**: the groups run in order; the level's invariant `Q` holds at round `r + Σ nr`, `rRd = r + Σ nr`,
  `Inv`, the output, the size and the heap below `B` kept.
* **`levelX_sem`**: `levelX i L` = `L.tr ; rRd := 0 ; groups`: from a transition whose end state satisfies `Q 0`
  (and keeps the heap below `B` equal to `M₀`), the level ends in `Q (Σ nr)`.
-/

set_option autoImplicit false

namespace Lvm6.X

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset

/-- **Group `g`'s obligations** as the level's rounds `r, …, r + nr − 1`, the copies within `sz` words. -/
structure GroupSem (I : Array Word) (N ℓ B colB str : ℕ) (M₀ : Mem) (Ss : ℕ → List ℕ)
    (ys : ℕ → ℕ → ℕ → BF64) (Q : ℕ → St → Prop) (sz : ℕ) (g : GroupX) (r : ℕ) : Prop where
  h64 : colB + str * g.n < 2 ^ 64
  hsz : colB + str * g.n ≤ sz
  hr64 : r + g.nr < 2 ^ 64
  hmS : ∀ j < g.nr, (Ss (r + j)).length = g.m
  hm : g.m ≤ 2 ^ ℓ
  hSn : ∀ j < g.nr, ∀ x ∈ Ss (r + j), x < 2 ^ ℓ
  hsw : WF g.sb
  hsl : AllBelow rRd g.sb
  hw : WF g.ld
  hl : AllBelow rRd g.ld
  hsb : ∀ j < g.nr, SbOkW I g.sb B ℓ (Ss (r + j)) (fun s ↦ Q (r + j) s ∧ rd s.M rRd = toWord (r + j))
  hld : ∀ j < g.nr, ∀ q < g.n,
    LoadOkB I (.seq (.blk [.const rRd (toWord (r + j)), .const rLn (toWord q)]) g.ld) ℓ B M₀ (ys (r + j) q)
  hstep : ∀ j < g.nr, ∀ s s', Q (r + j) s → RoundPost N ℓ B colB str g.n (Ss (r + j)) (ys (r + j)) s s' →
    Q (r + (j + 1)) s'

/-- **Every group's obligations**, group `k` starting at the round count of the groups before it. -/
def GroupsSem (I : Array Word) (N ℓ B colB str : ℕ) (M₀ : Mem) (Ss : ℕ → List ℕ) (ys : ℕ → ℕ → ℕ → BF64)
    (Q : ℕ → St → Prop) (sz : ℕ) : List GroupX → ℕ → Prop
  | [], _ => True
  | g :: gs, r => GroupSem I N ℓ B colB str M₀ Ss ys Q sz g r ∧ GroupsSem I N ℓ B colB str M₀ Ss ys Q sz gs (r + g.nr)

/-- **A level's groups on the machine**, chained: the invariant moves from round `r` to `r + Σ nr`. -/
theorem groupsX_sem (I : Array Word) {N ℓ B colB str : ℕ} (M₀ : Mem) (Ss : ℕ → List ℕ)
    (ys : ℕ → ℕ → ℕ → BF64) (Q : ℕ → St → Prop) (hN : ℓ + 1 ≤ N) (hN64 : N ≤ 64) (hB : regs ≤ B)
    (hcol : fdEnd B ℓ ≤ colB) (hstr : 2 ^ ℓ ≤ str) (hQ : ∀ j, HeapPred (Q j)) :
    ∀ (gs : List GroupX) (r : ℕ) (s : St), GroupsSem I N ℓ B colB str M₀ Ss ys Q s.M.size gs r → Inv s.M →
      Q r s → rd s.M rRd = toWord r → (∀ x, regs ≤ x → x < B → rd s.M x = rd M₀ x) →
      Q (r + (gs.map GroupX.nr).sum) (semXIR I (groupsX N ℓ B colB str gs) s) ∧
        Inv (semXIR I (groupsX N ℓ B colB str gs) s).M ∧ (semXIR I (groupsX N ℓ B colB str gs) s).o = s.o ∧
        (semXIR I (groupsX N ℓ B colB str gs) s).M.size = s.M.size ∧
        rd (semXIR I (groupsX N ℓ B colB str gs) s).M rRd = toWord (r + (gs.map GroupX.nr).sum) ∧
        ∀ x, regs ≤ x → x < B → rd (semXIR I (groupsX N ℓ B colB str gs) s).M x = rd M₀ x
  | [], r, s, _, hM, hQ0, hR, h0 => by
    simp only [List.map_nil, List.sum_nil, Nat.add_zero]
    exact ⟨hQ0, hM, rfl, rfl, hR, h0⟩
  | g :: gs, r, s, ⟨hg, hgs⟩, hM, hQ0, hR, h0 => by
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := groupX_sem I (N := N) (ℓ := ℓ) (B := B) (colB := colB) (str := str)
      (r0 := r) g M₀ (fun j ↦ Ss (r + j)) (fun j ↦ ys (r + j)) (fun j ↦ Q (r + j)) hN hN64 hB hcol hstr hg.h64
      hg.hr64 hg.hmS hg.hm hg.hSn hg.hsw hg.hsl hg.hw hg.hl (fun j ↦ hQ (r + j)) hg.hsb hg.hld hg.hstep s hM
      (by simpa only [Nat.add_zero] using hQ0) hR h0 hg.hsz
    rw [groupsX, semXIR_seq]
    generalize semXIR I (groupX N ℓ B colB str g) s = s1 at a1 a2 a3 a4 a5 a6
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := groupsX_sem I M₀ Ss ys Q hN hN64 hB hcol hstr hQ gs (r + g.nr) s1
      (by rw [a4]; exact hgs) a2 a1 a5 a6
    have e : r + g.nr + (gs.map GroupX.nr).sum = r + ((g :: gs).map GroupX.nr).sum := by
      simp only [List.map_cons, List.sum_cons]; omega
    rw [e] at b1 b5
    exact ⟨b1, b2, b3.trans a3, b4.trans a4, b5, b6⟩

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

end Lvm6.X

end ScopeLvm6XDescGroups
end BroadPackedBundle0231
