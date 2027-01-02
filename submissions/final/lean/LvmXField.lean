import LvmXDsl
import CompPoly.Fields.Binary.BF64.Ext3
namespace Lvm.X
open RecursionFast Polynomial BinaryField CompPoly.Extension BF64
def wK (w : Word) : BF64 := BF64.ofBitVec w
def rdK (M : Mem) (a : ℕ) : BF64 := wK (rd M a)
theorem wK_xor (x y : Word) : wK (x ^^^ y) = wK x + wK y := rfl
def clo (a b : Word) : Word := XOp.clmul.eval a b
def chi (a b : Word) : Word := XOp.clmulh.eval a b
def redW (lo hi : Word) : Word := lo ^^^ clo hi 0x1B ^^^ clo (chi hi 0x1B) 0x1B
def mulKW (a b : Word) : Word := redW (clo a b) (chi a b)
noncomputable abbrev Qw (w : Word) : BF64Quot := AdjoinRoot.mk BF64.basePoly (toPoly w)
theorem toQuot_wK (w : Word) : BF64.toQuot (wK w) = Qw w := rfl
theorem wK_eq_of_Qw {v : Word} {x : BF64} (h : Qw v = BF64.toQuot x) : wK v = x :=
  BF64.toQuot_injective (by rw [toQuot_wK, h])
private theorem xf_poly : ∀ x a b : (ZMod 2)[X], a + x * b = b * x + a := fun _ _ _ => by
  rw [add_comm, mul_comm]
theorem clmul_poly (a b : Word) : toPoly (clo a b) + X ^ 64 * toPoly (chi a b) =
    toPoly a * toPoly b := by
  have h := BF64.toPoly_halves (RecursionFast.clmul a b)
  have hc : toPoly (RecursionFast.clmul a b) = toPoly a * toPoly b :=
    toPoly_carryLessMul a b (by norm_num)
  rw [hc] at h
  rw [h, BF64.highHalf, BF64.lowHalf, clo, chi, XOp.eval, XOp.eval]
  exact xf_poly _ _ _
theorem chi_red_lt (hi : Word) : (chi hi 0x1B).toNat < 2 ^ 5 :=
  BF64.highHalf_lt _ (BF64.carryLessMul_lt hi BF64.reductionConstant hi.isLt
    BF64.reductionConstant_lt (by norm_num))
theorem chi_chi_red (hi : Word) : chi (chi hi 0x1B) 0x1B = 0 := by
  have h : (chi (chi hi 0x1B) 0x1B).toNat < 2 ^ 0 := BF64.highHalf_lt (d := 0) _
    (lt_of_lt_of_le (BF64.carryLessMul_lt (w := 128) (chi hi 0x1B) BF64.reductionConstant
      (chi_red_lt hi) BF64.reductionConstant_lt (by norm_num)) (by norm_num))
  exact BitVec.eq_of_toNat_eq (by simpa using h)
theorem toPoly_red : toPoly (0x1B : Word) = BF64.baseTail := BF64.toPoly_reductionConstant
private theorem qw_red_ring {R : Type*} [CommRing R] (h2 : (2 : R) = 0) (x t lo hi c1 c2 c3 : R)
    (e1 : c1 + x * c2 = hi * t) (e3 : c3 + x * 0 = c2 * t) :
    lo + c1 + c3 - (lo + x * hi) = (x + t) * (hi + c2) := by
  linear_combination e1 + e3 - x * (hi + c2) * h2
private theorem mulEW_ring0 {R : Type*} [CommRing R] (x l1 l2 l3 h1 h2 h3 q1 q2 q3 : R)
    (e1 : l1 + x * h1 = q1) (e2 : l2 + x * h2 = q2) (e3 : l3 + x * h3 = q3) :
    l1 + (l2 + l3) + x * (h1 + (h2 + h3)) = q1 + (q2 + q3) := by
  linear_combination e1 + e2 + e3
private theorem mulEW_ring1 {R : Type*} [CommRing R] (x l1 l2 l3 l4 l5 h1 h2 h3 h4 h5 q1 q2 q3 q4 q5 : R)
    (e1 : l1 + x * h1 = q1) (e2 : l2 + x * h2 = q2) (e3 : l3 + x * h3 = q3) (e4 : l4 + x * h4 = q4)
    (e5 : l5 + x * h5 = q5) :
    l1 + l2 + (l3 + l4) + l5 + x * (h1 + h2 + (h3 + h4) + h5) = q1 + q2 + (q3 + q4) + q5 := by
  linear_combination e1 + e2 + e3 + e4 + e5
private theorem mulEW_ring2 {R : Type*} [CommRing R] (x l1 l2 l3 l4 h1 h2 h3 h4 q1 q2 q3 q4 : R)
    (e1 : l1 + x * h1 = q1) (e2 : l2 + x * h2 = q2) (e3 : l3 + x * h3 = q3) (e4 : l4 + x * h4 = q4) :
    l1 + l2 + l3 + l4 + x * (h1 + h2 + h3 + h4) = q1 + q2 + q3 + q4 := by
  linear_combination e1 + e2 + e3 + e4
private theorem poly_ids :
    (∀ x t lo hi c1 c2 c3 : (ZMod 2)[X], c1 + x * c2 = hi * t → c3 + x * 0 = c2 * t →
      lo + c1 + c3 - (lo + x * hi) = (x + t) * (hi + c2)) ∧
    (∀ x l1 l2 l3 h1 h2 h3 q1 q2 q3 : (ZMod 2)[X], l1 + x * h1 = q1 → l2 + x * h2 = q2 →
      l3 + x * h3 = q3 → l1 + (l2 + l3) + x * (h1 + (h2 + h3)) = q1 + (q2 + q3)) ∧
    (∀ x l1 l2 l3 l4 l5 h1 h2 h3 h4 h5 q1 q2 q3 q4 q5 : (ZMod 2)[X], l1 + x * h1 = q1 → l2 + x * h2 = q2 →
      l3 + x * h3 = q3 → l4 + x * h4 = q4 → l5 + x * h5 = q5 →
      l1 + l2 + (l3 + l4) + l5 + x * (h1 + h2 + (h3 + h4) + h5) = q1 + q2 + (q3 + q4) + q5) ∧
    (∀ x l1 l2 l3 l4 h1 h2 h3 h4 q1 q2 q3 q4 : (ZMod 2)[X], l1 + x * h1 = q1 → l2 + x * h2 = q2 →
      l3 + x * h3 = q3 → l4 + x * h4 = q4 →
      l1 + l2 + l3 + l4 + x * (h1 + h2 + h3 + h4) = q1 + q2 + q3 + q4) :=
  ⟨qw_red_ring ZMod2Poly.two_eq_zero, mulEW_ring0, mulEW_ring1, mulEW_ring2⟩
private theorem qw_mk : ∀ x t l h c1 c2 c3 : (ZMod 2)[X], BF64.basePoly = x + t → c1 + x * c2 = h * t →
    c3 + x * 0 = c2 * t →
      AdjoinRoot.mk BF64.basePoly (l + c1 + c3) = AdjoinRoot.mk BF64.basePoly (l + x * h) := by
  intro x t l h c1 c2 c3 hb e1 e3
  rw [AdjoinRoot.mk_eq_mk, hb]
  exact ⟨h + c2, poly_ids.1 x t l h c1 c2 c3 e1 e3⟩
theorem Qw_red (lo hi : Word) :
    Qw (redW lo hi) = AdjoinRoot.mk BF64.basePoly (toPoly lo + X ^ 64 * toPoly hi) := by
  have h1 := clmul_poly hi 0x1B
  have h3 := clmul_poly (chi hi 0x1B) 0x1B
  rw [chi_chi_red, show (0 : Word) = BitVec.ofNat 64 0 from rfl, toPoly_zero_eq_zero] at h3
  rw [toPoly_red] at h1 h3
  have hr : toPoly (redW lo hi) = toPoly lo + toPoly (clo hi 0x1B) + toPoly (clo (chi hi 0x1B) 0x1B) := by
    simp only [redW, toPoly_xor]
  have hb := BF64.basePoly_eq_add_tail
  rw [Qw, hr]
  generalize toPoly (clo (chi hi 0x1B) 0x1B) = c3 at h3 ⊢
  generalize toPoly (clo hi 0x1B) = c1 at h1 ⊢
  generalize toPoly (chi hi 0x1B) = c2 at h1 h3
  generalize toPoly lo = l
  generalize toPoly hi = h at h1 ⊢
  generalize BF64.baseTail = t at h1 h3 hb
  generalize (X ^ 64 : (ZMod 2)[X]) = x at h1 h3 hb ⊢
  exact qw_mk x t l h c1 c2 c3 hb h1 h3
theorem wK_red_of_poly {lo hi : Word} {x : BF64} {p : Polynomial (ZMod 2)}
    (hp : toPoly lo + X ^ 64 * toPoly hi = p) (hx : AdjoinRoot.mk BF64.basePoly p = BF64.toQuot x) :
    wK (redW lo hi) = x :=
  wK_eq_of_Qw (by rw [Qw_red, hp, hx])
theorem mulKW_spec (a b : Word) : wK (mulKW a b) = wK a * wK b :=
  wK_red_of_poly (clmul_poly a b) (by rw [BF64.toQuot_mul, toQuot_wK, toQuot_wK, map_mul])
@[simp] theorem eval_clmul (a b : Word) : XOp.clmul.eval a b = clo a b := rfl
@[simp] theorem eval_clmulh (a b : Word) : XOp.clmulh.eval a b = chi a b := rfl
theorem inv_consts {M : Mem} (h : Inv M) : 256 ≤ M.size ∧ rd M 0 = 1 ∧ rd M 2 = 0x1B ∧
    rd M 3 = 63 := ⟨h.1, h.2 0 (by decide), h.2 2 (by decide), h.2 3 (by decide)⟩
def redC (d lo hi u v : ℕ) : List Prim :=
  [.op .clmul u hi cRed, .op .clmulh v hi cRed, .op .clmul v v cRed, .op .xor u lo u,
    .op .xor d u v]
def mulKC (d a b : ℕ) : List Prim :=
  ([.op .clmul 5 a b, .op .clmulh 6 a b] : List Prim) ++ redC d 5 6 7 8
theorem mulKC_dst (d a b : ℕ) : ∀ p ∈ mulKC d a b, p.dst = d ∨ (5 ≤ p.dst ∧ p.dst < 9) := by
  simp [mulKC, redC, Prim.dst]
theorem mulKC_run {M : Mem} (hM : Inv M) {d a b : ℕ} (hd : 9 ≤ d) (hd' : d < regs)
    (ha : 9 ≤ a) (hb : 9 ≤ b) :
    rd (runPrims (mulKC d a b) M) d = mulKW (rd M a) (rd M b) := by
  obtain ⟨hs, h0, h2, h3⟩ := inv_consts hM
  simp only [regs] at hd'
  simp only [mulKC, redC, List.cons_append, List.nil_append, runPrims_cons, runPrims_nil,
    Prim.run, cRed, mulKW, redW]
  simp (disch := first | decide | ((try simp only [size_set]); omega)) only [rd_set_self, rd_set_ne, h2,
    eval_clmul, eval_clmulh, eval_xor]
theorem mulKC_frame (d a b : ℕ) {i : ℕ} (hi : i < 5 ∨ 9 ≤ i) (hd : i ≠ d) (M : Mem) :
    rd (runPrims (mulKC d a b) M) i = rd M i :=
  rd_runPrims_of_not_writes (fun p hp => by have := mulKC_dst d a b p hp; omega) M
theorem mulKC_inv (d a b : ℕ) (hd : 4 ≤ d) {M : Mem} (hM : Inv M) :
    Inv (runPrims (mulKC d a b) M) :=
  inv_runPrims (fun p hp => by have := mulKC_dst d a b p hp; omega) hM
theorem mulKC_spec {M : Mem} (hM : Inv M) {d a b : ℕ} (hd : 9 ≤ d) (hd' : d < regs)
    (ha : 9 ≤ a) (hb : 9 ≤ b) : rdK (runPrims (mulKC d a b) M) d = rdK M a * rdK M b := by
  rw [rdK, mulKC_run hM hd hd' ha hb, mulKW_spec]; rfl
def sqnC (r k : ℕ) : List Prim := (List.replicate k (mulKC r r r)).flatten
def stepC (r k y : ℕ) : List Prim := sqnC r k ++ mulKC r r y
def invKC (d a : ℕ) : List Prim :=
  ([.op .or 9 a a, .op .or 10 9 9] : List Prim) ++ stepC 10 1 9 ++ stepC 10 1 9 ++
  ([.op .or 11 10 10] : List Prim) ++ stepC 10 3 11 ++ stepC 10 1 9 ++
  ([.op .or 11 10 10] : List Prim) ++ stepC 10 7 11 ++ stepC 10 1 9 ++
  ([.op .or 11 10 10] : List Prim) ++ stepC 10 15 11 ++ stepC 10 1 9 ++
  ([.op .or 11 10 10] : List Prim) ++ stepC 10 31 11 ++ stepC 10 1 9 ++ mulKC d 10 10
def chainK (u1 : BF64) : BF64 :=
  let u2 := powTwoPow u1 1 * u1
  let u3 := powTwoPow u2 1 * u1
  let u6 := powTwoPow u3 3 * u3
  let u7 := powTwoPow u6 1 * u1
  let u14 := powTwoPow u7 7 * u7
  let u15 := powTwoPow u14 1 * u1
  let u30 := powTwoPow u15 15 * u15
  let u31 := powTwoPow u30 1 * u1
  let u62 := powTwoPow u31 31 * u31
  let u63 := powTwoPow u62 1 * u1
  u63 * u63
theorem inv_eq_chainK (x : BF64) : x⁻¹ = chainK x := by
  rw [BF64.inv_def, invItohTsujii]
  split
  · next h => subst h; simp [chainK]
  · rfl
def ChainSt (M : Mem) (x acc t : BF64) : Prop :=
  Inv M ∧ rdK M 9 = x ∧ rdK M 10 = acc ∧ rdK M 11 = t
theorem sqnC_dst (r k : ℕ) : ∀ p ∈ sqnC r k, p.dst = r ∨ (5 ≤ p.dst ∧ p.dst < 9) := by
  intro p hp
  simp only [sqnC, List.mem_flatten, List.mem_replicate] at hp
  obtain ⟨l, ⟨_, rfl⟩, hp⟩ := hp
  exact mulKC_dst r r r p hp
theorem sqnC_run {r : ℕ} (hr : 9 ≤ r) (hr' : r < regs) :
    ∀ (k : ℕ) {M : Mem}, Inv M → rdK (runPrims (sqnC r k) M) r = powTwoPow (rdK M r) k
  | 0, _, _ => rfl
  | k + 1, M, hM => by
    rw [show sqnC r (k + 1) = mulKC r r r ++ sqnC r k by simp [sqnC, List.replicate_succ],
      runPrims_append, sqnC_run hr hr' k (mulKC_inv r r r (by omega) hM),
      mulKC_spec hM hr hr' hr hr]
    rfl
theorem stepC_dst (r k y : ℕ) : ∀ p ∈ stepC r k y, p.dst = r ∨ (5 ≤ p.dst ∧ p.dst < 9) := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact sqnC_dst r k p hp
  · exact mulKC_dst r r y p hp
theorem stepC_chain {M : Mem} {x acc t : BF64} (h : ChainSt M x acc t) (k : ℕ) :
    ChainSt (runPrims (stepC 10 k 9) M) x (powTwoPow acc k * x) t ∧
      ChainSt (runPrims (stepC 10 k 11) M) x (powTwoPow acc k * t) t := by
  obtain ⟨hM, h9, h10, h11⟩ := h
  have hi := inv_runPrims (fun p hp => by have := sqnC_dst 10 k p hp; omega) hM
  have f9 := rd_runPrims_of_not_writes (i := 9) (fun p hp => by have := sqnC_dst 10 k p hp; omega) M
  have f11 := rd_runPrims_of_not_writes (i := 11)
    (fun p hp => by have := sqnC_dst 10 k p hp; omega) M
  have s10 := sqnC_run (r := 10) (by omega) (by simp [regs]) k hM
  refine ⟨⟨inv_runPrims (fun p hp => by have := stepC_dst 10 k 9 p hp; omega) hM, ?_, ?_, ?_⟩,
    ⟨inv_runPrims (fun p hp => by have := stepC_dst 10 k 11 p hp; omega) hM, ?_, ?_, ?_⟩⟩ <;>
    simp only [stepC, runPrims_append, rdK] at f9 f11 s10 h9 h10 h11 ⊢
  · rw [mulKC_frame _ _ _ (by omega) (by omega), f9, h9]
  · rw [mulKC_run hi (by omega) (by simp [regs]) (by omega) (by omega), mulKW_spec, s10, f9, h9,
      h10]
  · rw [mulKC_frame _ _ _ (by omega) (by omega), f11, h11]
  · rw [mulKC_frame _ _ _ (by omega) (by omega), f9, h9]
  · rw [mulKC_run hi (by omega) (by simp [regs]) (by omega) (by omega), mulKW_spec, s10, f11, h11,
      h10]
  · rw [mulKC_frame _ _ _ (by omega) (by omega), f11, h11]
theorem copy_chain {M : Mem} {x acc t : BF64} (h : ChainSt M x acc t) :
    ChainSt (runPrims [.op .or 11 10 10] M) x acc acc := by
  obtain ⟨hM, h9, h10, h11⟩ := h
  have hs : 11 < M.size := by have := hM.1; simp only [regs] at this; omega
  refine ⟨inv_runPrims (by simp [Prim.dst]) hM, ?_, ?_, ?_⟩ <;>
    simp only [runPrims_cons, runPrims_nil, Prim.run, rdK] at h9 h10 ⊢
  · rw [rd_set_ne (by decide), h9]
  · rw [rd_set_ne (by decide), h10]
  · rw [rd_set_self hs, eval_or, BitVec.or_self, h10]
theorem invKC_dst (d a : ℕ) : ∀ p ∈ invKC d a, p.dst = d ∨ (5 ≤ p.dst ∧ p.dst < 12) := by
  intro p hp
  delta invKC at hp
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with ((((((((((((((((hp | hp) | hp) | hp) | hp) | hp) | hp) | hp) | hp) | hp) | hp) |
      hp) |
    hp) | hp) | hp) | hp) | hp) <;>
    first
    | (subst hp; simp [Prim.dst])
    | (have := stepC_dst _ _ _ p hp; omega)
    | (have := mulKC_dst _ _ _ p hp; omega)
theorem invKC_spec {M : Mem} (hM : Inv M) {d a : ℕ} (hd : 12 ≤ d) (hd' : d < regs) :
    rdK (runPrims (invKC d a) M) d = (rdK M a)⁻¹ := by
  have hs : 11 < M.size := by have := hM.1; simp only [regs] at this; omega
  set x := rdK M a
  have h0 : ChainSt (runPrims [.op .or 9 a a, .op .or 10 9 9] M) x x (rdK M 11) := by
    refine ⟨inv_runPrims (by simp [Prim.dst]) hM, ?_, ?_, ?_⟩ <;>
      simp (disch := first | decide | ((try simp only [size_set]); omega)) only [runPrims_cons, runPrims_nil,
        Prim.run, rdK, x, rd_set_self, rd_set_ne, eval_or, BitVec.or_self]
  have h1 := (stepC_chain h0 1).1
  have h2 := (stepC_chain h1 1).1
  have h3 := (stepC_chain (copy_chain h2) 3).2
  have h4 := (stepC_chain h3 1).1
  have h5 := (stepC_chain (copy_chain h4) 7).2
  have h6 := (stepC_chain h5 1).1
  have h7 := (stepC_chain (copy_chain h6) 15).2
  have h8 := (stepC_chain h7 1).1
  have h9 := (stepC_chain (copy_chain h8) 31).2
  have h10 := (stepC_chain h9 1).1
  delta invKC
  simp only [runPrims_append]
  rw [mulKC_spec h10.1 (by omega) hd' (by omega) (by omega), inv_eq_chainK, h10.2.2.1]
  rfl
theorem invKC_frame (d a : ℕ) {i : ℕ} (hi : i < 5 ∨ 12 ≤ i) (hd : i ≠ d) (M : Mem) :
    rd (runPrims (invKC d a) M) i = rd M i :=
  rd_runPrims_of_not_writes (fun p hp => by have := invKC_dst d a p hp; omega) M
open scoped CompPoly.Extension.Ext
def addK (d a b : ℕ) : XIR := .blk [.op .xor d a b]
def mulK (d a b : ℕ) : XIR := .blk (mulKC d a b)
def invK (d a : ℕ) : XIR := .blk (invKC d a)
variable {I : Array Word} {s : St}
theorem sem_blk (ps : List Prim) : (semXIR I (.blk ps) s).M = runPrims ps s.M := rfl
theorem cost_blk (ps : List Prim) (t : ℕ) : cost (.blk ps) t = blkSteps ps.length := rfl
theorem addK_sem (hM : Inv s.M) {d a b : ℕ} (hd : d < regs) :
    rdK (semXIR I (addK d a b) s).M d = rdK s.M a + rdK s.M b := by
  have := hM.1
  simp only [regs] at hd this
  rw [addK, sem_blk, rdK, runPrims_cons, runPrims_nil, Prim.run, rd_set_self (by omega), eval_xor,
    wK_xor]; rfl
theorem mulK_sem (hM : Inv s.M) {d a b : ℕ} (hd : 9 ≤ d) (hd' : d < regs) (ha : 9 ≤ a)
    (hb : 9 ≤ b) : rdK (semXIR I (mulK d a b) s).M d = rdK s.M a * rdK s.M b := by
  rw [mulK, sem_blk]; exact mulKC_spec hM hd hd' ha hb
theorem invK_sem (hM : Inv s.M) {d a : ℕ} (hd : 12 ≤ d) (hd' : d < regs) :
    rdK (semXIR I (invK d a) s).M d = (rdK s.M a)⁻¹ := by
  rw [invK, sem_blk]; exact invKC_spec hM hd hd'
theorem len_mulKC (d a b : ℕ) : (mulKC d a b).length = 7 := rfl
theorem len_sqnC (r k : ℕ) : (sqnC r k).length = 7 * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show sqnC r (k + 1) = mulKC r r r ++ sqnC r k by simp [sqnC, List.replicate_succ],
      List.length_append, ih, len_mulKC]; ring
theorem len_stepC (r k y : ℕ) : (stepC r k y).length = 7 * k + 7 := by
  rw [stepC, List.length_append, len_sqnC, len_mulKC]
theorem len_invKC (d a : ℕ) : (invKC d a).length = 517 := by
  delta invKC
  simp only [List.length_append, len_stepC, len_mulKC, List.length_cons, List.length_nil]
@[simp] theorem cost_addK (d a b t : ℕ) : cost (addK d a b) t = 1 := rfl
@[simp] theorem cost_mulK (d a b t : ℕ) : cost (mulK d a b) t = 13 := by
  rw [mulK, cost_blk, len_mulKC]; rfl
@[simp] theorem cost_invK (d a t : ℕ) : cost (invK d a) t = 1033 := by
  rw [invK, cost_blk, len_invKC]; rfl
theorem wf_addK (d a b : ℕ) (hd : 4 ≤ d) : WF (addK d a b) := by
  intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact hd
theorem wf_mulK (d a b : ℕ) (hd : 4 ≤ d) : WF (mulK d a b) :=
  fun p hp => by have := mulKC_dst d a b p hp; omega
theorem wf_invK (d a : ℕ) (hd : 4 ≤ d) : WF (invK d a) :=
  fun p hp => by have := invKC_dst d a p hp; omega
end Lvm.X
