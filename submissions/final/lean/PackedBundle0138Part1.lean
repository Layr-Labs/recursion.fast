import LvmDecideBase
import PackedBundle0090Part2
import PackedBundle0121Part1
import LvmSelfEval
import PackedBundle0128Part1
import LvmE2QFieldCorrect
import LvmQSigSound
import PackedBundle0127
import LvmQSigPre
import LvmXLayout
import PackedBundle0090Part1
import LvmBits
section
section BroadPackedBundle0128
section ScopeLvmE2QGad
set_option autoImplicit false
namespace Lvm.Loop.Build
open Lvm.Loop
structure C2 where
  re : Cell
  im : Cell
  deriving DecidableEq, Repr, Inhabited
def C2.val (M : Mem) (a : C2) : FE2 := ⟨(a.re.val M).c₀, (a.im.val M).c₀⟩
def e2Args (xs : List C2) : List Addr := xs.flatMap fun a => [a.re.addr, a.im.addr]
def gE2 (f : E2Fn) (xs : List C2) : BM C2 := fun p =>
  (⟨kc p.k, kc (p.k + 1)⟩, [.row ⟨.e2 f false, .K, e2Args xs⟩, .row ⟨.e2 f true, .K, e2Args xs⟩])
def gE2mul (a b d : C2) : BM C2 := gE2 .mul [a, b, d]
def gE2lin (k : FK) (k' : FE2) (a b : C2) : BM C2 := gE2 (.lin k k'.re k'.im) [a, b]
theorem gE2_sem (c : Ctx) (M : Mem) (p : Ptr) (f : E2Fn) (xs : List C2) (h : SegsHold c M p (gE2 f xs p).2) :
    (gE2 f xs p).1.val M = f.val fun o => (M.arg (rowInst p ⟨.e2 f false, .K, e2Args xs⟩) o).c₀ := by
  obtain ⟨h0, h1, -⟩ := h
  have e0 : M.k p.k = (f.val fun o => (M.arg (rowInst p ⟨.e2 f false, .K, e2Args xs⟩) o).c₀).coord false :=
    congrArg FE.c₀ (show M.res (rowInst p ⟨.e2 f false, .K, e2Args xs⟩) = _ from h0)
  have e1 : M.k (p.k + 1) = (f.val fun o => (M.arg (rowInst p ⟨.e2 f false, .K, e2Args xs⟩) o).c₀).coord true :=
    congrArg FE.c₀ (show M.res (rowInst (p.adv [.row ⟨.e2 f false, .K, e2Args xs⟩]) ⟨.e2 f true, .K, e2Args xs⟩) = _
      from h1)
  exact FE2.ext_coord e0 e1
theorem gE2mul_sem (c : Ctx) (M : Mem) (p : Ptr) (a b d : C2) (h : SegsHold c M p (gE2mul a b d p).2) :
    (gE2mul a b d p).1.val M = a.val M * b.val M + d.val M :=
  gE2_sem c M p .mul [a, b, d] h
theorem gE2lin_sem (c : Ctx) (M : Mem) (p : Ptr) (k : FK) (k' : FE2) (a b : C2)
    (h : SegsHold c M p (gE2lin k k' a b p).2) :
    (gE2lin k k' a b p).1.val M = a.val M + FE2.ofK k * b.val M + k' :=
  gE2_sem c M p (.lin k k'.re k'.im) [a, b] h
end Lvm.Loop.Build
namespace Lvm.Typed
open Lvm.Loop
def powRangeRows (g : ℕ) (bit : ℕ → AOp) (v : AOp) : List ARow :=
  (List.range (64 - g)).map (fun i ↦ ⟨[(0, bit i, 1), (1, bit i, 1), (2, bit i, 1)]⟩) ++
    [⟨((List.range (64 - g)).map fun i ↦ (2, bit i, FE.ofK ⟨UInt64.ofNat (2 ^ i)⟩)) ++ [(3, v, 1)]⟩]
theorem pr_bit {b : FK} (h : b * b + b = 0) : b = 0 ∨ b = 1 := by
  have h' : b * (b + 1) = 0 := by rw [mul_add, mul_one]; exact h
  rcases mul_eq_zero.mp h' with h0 | h1
  · exact Or.inl h0
  · right; have := eq_neg_of_add_eq_zero_left h1; rw [this]; rfl
theorem pr_pow_val {i : ℕ} (hi : i < 64) : kToNat (⟨UInt64.ofNat (2 ^ i)⟩ : FK) = 2 ^ i := by
  simp only [kToNat, UInt64.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) hi)
theorem pr_sum_lt (b : ℕ → FK) (hb : ∀ i, b i = 0 ∨ b i = 1) :
    ∀ n ≤ 64, kToNat (((List.range n).map fun i ↦ (⟨UInt64.ofNat (2 ^ i)⟩ : FK) * b i).sum) < 2 ^ n
  | 0, _ => by simp [kToNat]; rfl
  | n + 1, hn => by
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have ih := pr_sum_lt b hb n (by (clear * - n hn; omega))
    have hpow : 2 ^ n < 2 ^ (n + 1) := Nat.pow_lt_pow_right (by norm_num) (by (clear * - n b; omega))
    rcases hb n with h | h
    · rw [h, mul_zero, add_zero]; exact ih.trans hpow
    · rw [h, mul_one]
      change ((_ : UInt64) ^^^ _).toNat < _
      rw [UInt64.toNat_xor]
      refine Nat.xor_lt_two_pow (ih.trans hpow) ?_
      have := pr_pow_val (i := n) (by (clear * - n b hn; omega))
      simp only [kToNat] at this
      rw [this]; exact hpow
theorem powRange_sem (lay : Lay) (z : ℕ → FK) (j g : ℕ) (hg : g ≤ 64) (bit : ℕ → AOp) (v : AOp)
    (hbit : ∀ i, ∃ b s, bit i = .word b s) (hv : FE.ofK (aopVal lay z j v).c₀ = aopVal lay z j v)
    (h : ∀ r ∈ powRangeRows g bit v, ARowHolds lay z j r) :
    kToNat (aopVal lay z j v).c₀ < 2 ^ (64 - g) := by
  set n := 64 - g with hn
  have hb : ∀ i < n, ∃ w : FK, aopVal lay z j (bit i) = FE.ofK w ∧ (w = 0 ∨ w = 1) := by
    intro i hi
    obtain ⟨bb, ss, hbi⟩ := hbit i
    have hr := h _ (List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))
    simp only [ARowHolds, aRowMat, List.filter_cons, List.filter_nil] at hr
    simp only [beq_self_eq_true, if_true, Nat.reduceBEq, Bool.false_eq_true, if_false, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul] at hr
    rw [hbi] at hr ⊢
    refine ⟨z (bb + ss * j), rfl, pr_bit ?_⟩
    have h2 : FE.ofKRingHom (z (bb + ss * j) * z (bb + ss * j) + z (bb + ss * j)) = FE.ofKRingHom 0 := by
      rw [map_add, map_mul, map_zero]; exact hr
    exact congrArg FE.c₀ h2
  choose! w hw hw01 using hb
  have hr := h _ (List.mem_append_right _ (List.mem_singleton_self _))
  simp only [ARowHolds, aRowMat, List.filter_append, List.filter_cons, List.filter_nil] at hr
  simp [List.filter_map, Function.comp_def, List.map_map] at hr
  have hV : aopVal lay z j v = ((List.range n).map fun x ↦
      FE.ofK ⟨UInt64.ofNat (2 ^ x)⟩ * aopVal lay z j (bit x)).sum := (lh_c2 hr).trans rfl
  set b : ℕ → FK := fun i ↦ if i < n then w i else 0 with hbdef
  have hsum : ((List.range n).map fun x ↦ FE.ofK ⟨UInt64.ofNat (2 ^ x)⟩ * aopVal lay z j (bit x)).sum =
      FE.ofKRingHom (((List.range n).map fun x ↦ (⟨UInt64.ofNat (2 ^ x)⟩ : FK) * b x).sum) := by
    rw [map_list_sum, List.map_map]
    congr 1
    apply List.map_congr_left
    intro x hx
    have hx' := List.mem_range.mp hx
    simp only [Function.comp_apply, map_mul, hbdef, if_pos hx', hw x hx']
    rfl
  rw [hV, hsum]
  exact pr_sum_lt b (fun i ↦ by
    simp only [hbdef]; split
    · exact hw01 i (by assumption)
    · exact Or.inl rfl) n (by (clear * - n g hg; omega))
end Lvm.Typed
end ScopeLvmE2QGad
section ScopeLvmE2QBuild
set_option autoImplicit false
namespace Lvm.Loop.Build
open Lvm.Loop
theorem fk_add_self (a : FK) : a + a = 0 := by
  cases a with
  | mk v => show FK.mk (v ^^^ v) = FK.mk 0; rw [UInt64.xor_self]
def add2 (a b : C2) : BM C2 := gE2lin 1 0 a b
def const2 (k : FE2) (x : C2) : BM C2 := gE2lin 1 k x x
theorem add2_sem (c : Ctx) (M : Mem) (p : Ptr) (a b : C2) (h : SegsHold c M p (add2 a b p).2) :
    (add2 a b p).1.val M = a.val M + b.val M := by
  rw [add2, gE2lin_sem c M p 1 0 a b h]
  rw [show FE2.ofK 1 = 1 from rfl, one_mul, add_zero]
theorem const2_sem (c : Ctx) (M : Mem) (p : Ptr) (k : FE2) (x : C2) (h : SegsHold c M p (const2 k x p).2) :
    (const2 k x p).1.val M = k := by
  rw [const2, gE2lin_sem c M p 1 k x x h, show FE2.ofK 1 = 1 from rfl, one_mul]
  have h2 : (x.val M) + x.val M = 0 := by
    apply FE2.ext_coord <;> simp only [FE2.add_def, FE2.coord_false, FE2.coord_true] <;>
      exact fk_add_self _
  rw [h2, zero_add]
end Lvm.Loop.Build
end ScopeLvmE2QBuild
end BroadPackedBundle0128
section BroadPackedBundle0138Part1
section ScopeLvmE2QPow
set_option autoImplicit false
namespace Lvm.Q2
open Lvm Lvm.Loop Lvm.Typed
def powBlk (g bw q : Nat) : ABlk :=
  ⟨0, powRangeRows g (fun i => .word (bw + i) 0) (.cell ⟨.K, q + 2, []⟩)⟩
end Lvm.Q2
end ScopeLvmE2QPow
section ScopeLvmE2QWKit
set_option autoImplicit false
namespace Lvm.Q2
open Lvm Lvm.Loop Lvm.Loop.Build
def ld2 (q : Nat) : C2 := ⟨kc q, kc (q + 1)⟩
def kC2 (b z : Cell) : C2 := ⟨b, z⟩
def g2Mul (a b d : C2) : BM C2 := gE2mul a b d
def g2Lin (k : FK) (k' : FE2) (a b : C2) : BM C2 := gE2lin k k' a b
def g2Add (a b : C2) : BM C2 := gE2lin 1 0 a b
def g2One (a : C2) : BM C2 := gE2lin 0 1 a a
def g2Zero (a : C2) : BM C2 := gE2lin 1 0 a a
def g2Const (k : FE2) (a : C2) : BM C2 := gE2lin 1 k a a
def mapB {α β : Type} (f : α → BM β) : List α → BM (List β)
  | [] => pure []
  | a :: as => f a >>= fun b => mapB f as >>= fun bs => pure (b :: bs)
def g2Sum : C2 → List C2 → BM C2
  | s, [] => pure s
  | s, c :: cs => g2Add s c >>= fun s' => g2Sum s' cs
def g2Dot : C2 → List (C2 × C2) → BM C2
  | acc, [] => pure acc
  | acc, (a, b) :: r => g2Mul a b acc >>= fun acc' => g2Dot acc' r
def g2Prod (z : C2) : C2 → List C2 → BM C2
  | acc, [] => pure acc
  | acc, x :: xs => g2Mul acc x z >>= fun acc' => g2Prod z acc' xs
def g2EqStep (z : C2) (tab : List C2) (r : C2) : BM (List C2) :=
  g2One r >>= fun r1 => mapB (fun e => g2Mul e r1 z) tab >>= fun lo =>
    mapB (fun e => g2Mul e r z) tab >>= fun hi => pure (lo ++ hi)
def g2EqTab (z : C2) : List C2 → List C2 → BM (List C2)
  | tab, [] => pure tab
  | tab, r :: rs => g2EqStep z tab r >>= fun t => g2EqTab z t rs
def g2Assert (a : C2) (gate : Cell) : BM Unit := assert0 a.re gate >>= fun _ => assert0 a.im gate
def roundLanes2 : Nat := 14
def scRound2 (q : Nat) (claim : C2) : BM (C2 × C2) :=
  let c0 := ld2 q
  let c2 := ld2 (q + 2)
  let r := ld2 (q + 5)
  g2Add claim c2 >>= fun c1 => g2Mul c2 r c1 >>= fun t => g2Mul t r c0 >>= fun nc => pure (r, nc)
def sc2 : Nat → Nat → C2 → BM (List C2 × C2)
  | 0, _, claim => pure ([], claim)
  | R + 1, q, claim => scRound2 q claim >>= fun rc => sc2 R (q + roundLanes2) rc.2 >>= fun res =>
    pure (rc.1 :: res.1, res.2)
def sc2Ans (R q : Nat) : List Nat := (List.range R).map fun k => q + roundLanes2 * k + 5
end Lvm.Q2
end ScopeLvmE2QWKit
section ScopeLvmE2QL
set_option autoImplicit false
namespace Lvm.Q2
open Lvm Lvm.Loop Lvm.Loop.Build
def g2PreLevel (z : C2) (h : Bool) (x0 y0 : C2) (r : C2 × C2 × C2) : BM (C2 × C2 × C2) :=
  g2One y0 >>= fun l0 => g2One x0 >>= fun l1 =>
  g2Mul l0 x0 z >>= fun l2 => g2Mul y0 l1 z >>= fun l3 => g2Mul l0 l1 z >>= fun l4 => g2Mul y0 x0 z >>= fun l5 =>
  g2Add r.2.1 (if h then r.2.2 else z) >>= fun l6 =>
  g2Mul l3 r.1 z >>= fun l7 => g2Mul l2 l6 l7 >>= fun npre =>
  g2Mul l5 r.2.1 z >>= fun l9 => g2Mul l4 l6 l9 >>= fun nE =>
  g2Mul (if h then l5 else l4) r.2.2 z >>= fun nPt => pure (npre, nE, nPt)
def g2PreRec (z : C2) : List C2 → List C2 → Nat → C2 × C2 × C2 → BM (C2 × C2 × C2)
  | x0 :: x, y0 :: y, H, base => g2PreRec z x y (H / 2) base >>= fun r => g2PreLevel z (H % 2 = 1) x0 y0 r
  | _, _, _, base => pure base
def g2EqEval (z : C2) : C2 → List C2 → List C2 → BM C2
  | acc, x :: xs, y :: ys => g2Lin 1 1 x y >>= fun f => g2Mul acc f z >>= fun acc' => g2EqEval z acc' xs ys
  | acc, _, _ => pure acc
def ksLinkQ1 (hk qa : Nat) : Nat := qa + 10 * hk + 49
def ksLinkQV (hk qa : Nat) : Nat := ksLinkQ1 hk qa + roundLanes2 * hk
end Lvm.Q2
end ScopeLvmE2QL
end BroadPackedBundle0138Part1
end
section
section ScopeLvmQAcc
section
set_option autoImplicit false
namespace Lvm.QAcc
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.QSig Lvm.Q1 DM
end Lvm.QAcc
end
set_option autoImplicit false
namespace Lvm.QAcc
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.QSig Lvm.Q1
structure AccIn where
  L : Nat
  dk : Nat
  la : Nat
  τp : Nat
  pb : Nat
  rc : List Cell
  ppt : List Cell
  pv : Cell
  fx : List Cell
namespace AccIn
variable (A : AccIn)
end AccIn
end Lvm.QAcc
end ScopeLvmQAcc
end
section
section ScopeLvmQLinkSound
section
set_option autoImplicit false
namespace Lvm.QLink
open RecursionFast Lvm Lvm.Replay
end Lvm.QLink
end
section
set_option autoImplicit false
namespace Lvm.Loop.Build
open Lvm.Loop
def chunksG : Nat → Nat → Nat → List (Nat × Nat)
  | 0, _, _ => []
  | fuel + 1, s, rem => if rem = 0 then [] else
      (s, rem.log2) :: chunksG fuel (s + 2 ^ rem.log2) (rem - 2 ^ rem.log2)
def chunks (n : Nat) : List (Nat × Nat) := chunksG n 0 n
theorem chunksG_cover : ∀ (fuel s rem k : Nat), rem ≤ fuel → s ≤ k → k < s + rem →
    ∃ c ∈ chunksG fuel s rem, c.1 ≤ k ∧ k < c.1 + 2 ^ c.2
  | 0, _, _, _, h, h1, h2 => by omega
  | fuel + 1, s, rem, k, h, h1, h2 => by
    have hr : rem ≠ 0 := by (clear * - h1 h2; omega)
    have hle := Nat.log2_self_le hr
    simp only [chunksG, hr, ite_false]
    by_cases hk : k < s + 2 ^ rem.log2
    · exact ⟨(s, rem.log2), by simp, h1, hk⟩
    · have hpos := Nat.two_pow_pos rem.log2
      obtain ⟨c, hc, hc1, hc2⟩ := chunksG_cover fuel (s + 2 ^ rem.log2) (rem - 2 ^ rem.log2) k (by (clear * - h hle hpos; omega))
        (by (clear * - hk; omega)) (by (clear * - h2 hle; omega))
      exact ⟨c, by simp [hc], hc1, hc2⟩
theorem chunks_cover {n k : Nat} (hk : k < n) : ∃ c ∈ chunks n, c.1 ≤ k ∧ k < c.1 + 2 ^ c.2 :=
  chunksG_cover n 0 n k le_rfl (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - k; omega))) (by (clear * - k n hk; omega))
def qltTpl (qt lo m : Nat) (gate : Cell) : List LRow :=
  let α : Opd := .abs ⟨.K, qt, [3]⟩
  let β : Opd := .abs ⟨.K, qt + 1, [3]⟩
  let v : Opd := .abs ⟨.K, qt + 2, [3]⟩
  [⟨.lin (gpow 1 + 1) 0, .K, [α, α]⟩, ⟨.lin (gpow 2 + 1) 0, .K, [α, α]⟩,
   ⟨.lin (gpow 3 + 1) 0, .K, [α, α]⟩, ⟨.lin (gpow 4 + 1) 0, .K, [α, α]⟩,
   ⟨.lin (gpow 1 + 1) 0, .K, [β, β]⟩, ⟨.lin (gpow 2 + 1) 0, .K, [β, β]⟩,
   ⟨.lin (gpow 3 + 1) 0, .K, [β, β]⟩,
   ⟨.readd lo m, .K, [α]⟩, ⟨.readd lo m, .K, [.cur 0]⟩, ⟨.readd lo m, .K, [.cur 1]⟩,
   ⟨.readd lo m, .K, [.cur 2]⟩, ⟨.readd lo m, .K, [.cur 3]⟩,
   ⟨.readd lo m, .K, [β]⟩, ⟨.readd lo m, .K, [.cur 4]⟩, ⟨.readd lo m, .K, [.cur 5]⟩,
   ⟨.readd lo m, .K, [.cur 6]⟩,
   ⟨.lin 1 0, .K, [.cur 7, v]⟩, ⟨.assert0, .K, [.cur 16, gate.opd]⟩,
   ⟨.lin 1 0, .K, [.cur 8, .cur 12]⟩, ⟨.assert0, .K, [.cur 18, gate.opd]⟩,
   ⟨.lin 1 0, .K, [.cur 9, .cur 13]⟩, ⟨.assert0, .K, [.cur 20, gate.opd]⟩,
   ⟨.lin 1 0, .K, [.cur 10, .cur 14]⟩, ⟨.assert0, .K, [.cur 22, gate.opd]⟩,
   ⟨.lin 1 0, .K, [.cur 11, .cur 15]⟩, ⟨.assert0, .K, [.cur 24, gate.opd]⟩]
def qltLoop (a qt lo m : Nat) (gate : Cell) : BM Unit := do
  let _ ← loop [a] (qltTpl qt lo m gate)
  pure ()
theorem unflat_one' {a jf : Nat} (h : jf < 2 ^ [a].sum) : unflat [a] jf = [jf] := by
  simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at h
  simp [unflat, Nat.mod_eq_of_lt h]
theorem gpow_scale (l x : Nat) : gpow x + (gpow l + 1) * gpow x + 0 = gpow (x + l) := by
  rw [gpow_add, add_zero]
  have : gpow x + (gpow l + 1) * gpow x = gpow l * gpow x + (gpow x + gpow x) := by ring
  rw [this, FK.add_self, add_zero, mul_comm]
theorem lreadd_spec {c : Ctx} {M : Mem} {o : LoopOut} {jf t lo m : Nat} {args : List Opd}
    (hr : o.tpl.getD t default = ⟨.readd lo m, .K, args⟩) (h : LRel c M o jf t) {N e : Nat}
    (hinj : GInj N) (hN : c.cells .K ≤ N) (he : e < N)
    (hα : ((args.getD 0 default).val M o jf).c₀ = gpow e) : (o.cell t jf).val M = FE.ofK (M.k e) := by
  obtain ⟨e', he', hx, hres⟩ := lrel_readd hr h
  rw [hα] at hx
  have := hinj e' e (by (clear * - hN he'; omega)) he hx
  subst this
  exact hres
theorem qltLoop_spec {c : Ctx} {M : Mem} {p : Ptr} {a qt lo m : Nat} {g : Nat}
    (h : SegsHold c M p (qltLoop a qt lo m (kc g) p).2) (hA : SegsAssert M p (qltLoop a qt lo m (kc g) p).2)
    (hg1 : M.k g = 1) {N : Nat} (hinj : GInj N) (hN : c.cells .K ≤ N)
    {jf e₁ e₂ : Nat} (hjf : jf < 2 ^ a) (he₁ : e₁ + 5 ≤ N) (he₂ : e₂ + 4 ≤ N)
    (hα : M.k (qt + 3 * jf) = gpow e₁) (hβ : M.k (qt + 1 + 3 * jf) = gpow e₂) :
    M.k e₁ = M.k (qt + 2 + 3 * jf) ∧ ∀ l < 4, M.k (e₁ + 1 + l) = M.k (e₂ + l) := by
  simp only [qltLoop, hold_bind, assert_bind] at h hA
  have hj : jf < 2 ^ [a].sum := by simpa using hjf
  set o := (loop [a] (qltTpl qt lo m (kc g)) p).1 with ho
  have hR := fun t (ht : t < 26) => loop_rel h.1 hj (t := t) (by simp [qltTpl]; (clear * - ht; omega))
  have hS := fun t (ht : t < 26) => loop_assert hA.1 hj (t := t) (by simp [qltTpl]; (clear * - ht; omega))
  have hu : unflat o.dims jf = [jf] := unflat_one' hj
  have vα : (Opd.abs ⟨.K, qt, [3]⟩).val M o jf = FE.ofK (gpow e₁) := by
    rw [Opd.val_absK, hu]; simp only [dot, Nat.add_zero]; rw [hα]
  have vβ : (Opd.abs ⟨.K, qt + 1, [3]⟩).val M o jf = FE.ofK (gpow e₂) := by
    rw [Opd.val_absK, hu]; simp only [dot, Nat.add_zero]; rw [hβ]
  have vv : (Opd.abs ⟨.K, qt + 2, [3]⟩).val M o jf = FE.ofK (M.k (qt + 2 + 3 * jf)) := by
    rw [Opd.val_absK, hu]; simp only [dot, Nat.add_zero]
  have hadr : ∀ (t l e : Nat) (x : Opd), o.tpl.getD t default = ⟨.lin (gpow l + 1) 0, .K, [x, x]⟩ →
      x.val M o jf = FE.ofK (gpow e) → t < 26 → (o.cell t jf).val M = FE.ofK (gpow (e + l)) := by
    intro t l e x hr hx ht
    rw [lrel_lin hr (hR t ht)]
    simp only [List.getD_cons_zero, List.getD_cons_succ, hx, ofK_zero, add_zero]
    rw [← ofK_mul, ← ofK_add, ← gpow_scale l e, add_zero]
  have a1 := hadr 0 1 e₁ _ rfl vα (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega))
  have a2 := hadr 1 2 e₁ _ rfl vα (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega))
  have a3 := hadr 2 3 e₁ _ rfl vα (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega))
  have a4 := hadr 3 4 e₁ _ rfl vα (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega))
  have b1 := hadr 4 1 e₂ _ rfl vβ (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega))
  have b2 := hadr 5 2 e₂ _ rfl vβ (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega))
  have b3 := hadr 6 3 e₂ _ rfl vβ (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega))
  have hrd : ∀ (t : Nat) (x : Opd) (e : Nat), o.tpl.getD t default = ⟨.readd lo m, .K, [x]⟩ →
      x.val M o jf = FE.ofK (gpow e) → e < N → t < 26 → (o.cell t jf).val M = FE.ofK (M.k e) := by
    intro t x e hr hx he ht
    exact lreadd_spec hr (hR t ht) hinj hN he (by simp [hx]; rfl)
  have r0 := hrd 7 _ e₁ rfl vα (by (clear * - he₁; omega)) (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega))
  have r1 := hrd 8 (.cur 0) (e₁ + 1) rfl (by rw [Opd.val_cur _ _ hj]; exact a1) (by (clear * - he₁; omega)) (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega))
  have r2 := hrd 9 (.cur 1) (e₁ + 2) rfl (by rw [Opd.val_cur _ _ hj]; exact a2) (by (clear * - he₁; omega)) (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega))
  have r3 := hrd 10 (.cur 2) (e₁ + 3) rfl (by rw [Opd.val_cur _ _ hj]; exact a3) (by (clear * - he₁; omega)) (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega))
  have r4 := hrd 11 (.cur 3) (e₁ + 4) rfl (by rw [Opd.val_cur _ _ hj]; exact a4) (by (clear * - he₁; omega)) (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega))
  have s0 := hrd 12 _ e₂ rfl vβ (by (clear * - he₂; omega)) (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega))
  have s1 := hrd 13 (.cur 4) (e₂ + 1) rfl (by rw [Opd.val_cur _ _ hj]; exact b1) (by (clear * - he₂; omega)) (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega))
  have s2 := hrd 14 (.cur 5) (e₂ + 2) rfl (by rw [Opd.val_cur _ _ hj]; exact b2) (by (clear * - he₂; omega)) (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega))
  have s3 := hrd 15 (.cur 6) (e₂ + 3) rfl (by rw [Opd.val_cur _ _ hj]; exact b3) (by (clear * - he₂; omega)) (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega))
  have hchk : ∀ (t : Nat) (x y : Opd) (X Y : FK), o.tpl.getD t default = ⟨.lin 1 0, .K, [x, y]⟩ →
      o.tpl.getD (t + 1) default = ⟨.assert0, .K, [.cur t, (kc g).opd]⟩ →
      x.val M o jf = FE.ofK X → y.val M o jf = FE.ofK Y → t + 1 < 26 → X = Y := by
    intro t x y X Y hr hr2 hx hy ht
    have hl := lrel_lin hr (hR t (by (clear * - ht; omega)))
    have ha := lassert_of hr2 (hS (t + 1) ht)
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hl ha
    rw [Cell.val_opd, Opd.val_cur _ _ hj, hl, hx, hy, Cell.val_K, hg1, ofK_one, one_mul,
      ofK_zero, add_zero, one_mul, ← ofK_add] at ha
    have := ofK_inj (ha.trans ofK_zero.symm)
    have e := congrArg (· + Y) this
    simpa [add_assoc, FK.add_self] using e
  refine ⟨hchk 16 (.cur 7) _ _ _ rfl rfl (by rw [Opd.val_cur _ _ hj]; exact r0) vv (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)), fun l hl => ?_⟩
  interval_cases l
  · exact hchk 18 (.cur 8) (.cur 12) _ _ rfl rfl (by rw [Opd.val_cur _ _ hj]; exact r1)
      (by rw [Opd.val_cur _ _ hj]; exact s0) (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega))
  · exact hchk 20 (.cur 9) (.cur 13) _ _ rfl rfl (by rw [Opd.val_cur _ _ hj]; exact r2)
      (by rw [Opd.val_cur _ _ hj]; exact s1) (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega))
  · exact hchk 22 (.cur 10) (.cur 14) _ _ rfl rfl (by rw [Opd.val_cur _ _ hj]; exact r3)
      (by rw [Opd.val_cur _ _ hj]; exact s2) (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega))
  · exact hchk 24 (.cur 11) (.cur 15) _ _ rfl rfl (by rw [Opd.val_cur _ _ hj]; exact r4)
      (by rw [Opd.val_cur _ _ hj]; exact s3) (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega))
def kOf (n : Nat) : FK := ⟨n.toUInt64⟩
def nodeLane (L R P : Nat) (s : List Nat) (β g : Opd) (l : Nat) : List LRow :=
  [⟨.lin 1 0, .K, [.abs ⟨.K, L + l, s⟩, .abs ⟨.K, R + l, s⟩]⟩,
   ⟨.muladd, .K, [β, .cur (2 + 4 * l), .abs ⟨.K, L + l, s⟩]⟩,
   ⟨.lin 1 0, .K, [.cur (3 + 4 * l), .abs ⟨.K, P + l, s⟩]⟩,
   ⟨.assert0, .K, [.cur (4 + 4 * l), g]⟩]
def nodeTpl (len L R P : Nat) (s : List Nat) (bt : Nat) (sb : List Nat) (z : Nat) (sz : List Nat) : List LRow :=
  let β : Opd := .abs ⟨.K, bt, sb⟩
  let g : Opd := .abs ⟨.K, z, sz⟩
  [⟨.lin 0 (kOf 64), .K, [.abs ⟨.K, len, s⟩, .abs ⟨.K, len, s⟩]⟩, ⟨.assert0, .K, [.cur 0, g]⟩] ++
    nodeLane L R P s β g 0 ++ nodeLane L R P s β g 1 ++ nodeLane L R P s β g 2 ++ nodeLane L R P s β g 3
def nodeLoop (dims : List Nat) (len L R P : Nat) (s : List Nat) (bt : Nat) (sb : List Nat) (z : Nat)
    (sz : List Nat) : BM Unit := do
  let _ ← loop dims (nodeTpl len L R P s bt sb z sz)
  pure ()
theorem char2_eq {a b : FK} (h : a + b = 0) : a = b := by
  have := congrArg (· + b) h; simpa [add_assoc, FK.add_self] using this
theorem gate_one {z d : FK} (h : FE.ofK z * FE.ofK d = 0) (hz : z = 1) : d = 0 := by
  rw [hz, ofK_one, one_mul, ← ofK_zero] at h; exact ofK_inj h
def capChain (bt : Nat) (sb : List Nat) (c : Nat) : List LRow :=
  (List.range (c - 1)).flatMap fun y =>
    [⟨.lin (gpow (4 * 2 ^ (y + 1))) 0, .K, [.cur (2 * (y + 1)), .cur (2 * (y + 1))]⟩,
     ⟨.muladd, .K, [.abs ⟨.K, bt + (y + 1), sb⟩, .cur (2 * (y + 1) + 1), .cur (2 * (y + 1))]⟩]
def capTpl (lenL row A lo rlo m : Nat) (s : List Nat) (bt : Nat) (sb : List Nat) (c z : Nat) (sz : List Nat) :
    List LRow :=
  let g : Opd := .abs ⟨.K, z, sz⟩
  let e := 2 * c
  [⟨.lin 0 (kOf row), .K, [.abs ⟨.K, lenL, s⟩, .abs ⟨.K, lenL, s⟩]⟩, ⟨.assert0, .K, [.cur 0, g]⟩,
   ⟨.lin (gpow lo * (gpow 4 + 1) + 1) (gpow lo), .K, [.abs ⟨.K, bt, sb⟩, .abs ⟨.K, bt, sb⟩]⟩] ++
  capChain bt sb c ++
  [⟨.lin (gpow 1 + 1) 0, .K, [.cur e, .cur e]⟩, ⟨.lin (gpow 2 + 1) 0, .K, [.cur e, .cur e]⟩,
   ⟨.lin (gpow 3 + 1) 0, .K, [.cur e, .cur e]⟩,
   ⟨.readd rlo m, .K, [.cur e]⟩, ⟨.readd rlo m, .K, [.cur (e + 1)]⟩, ⟨.readd rlo m, .K, [.cur (e + 2)]⟩,
   ⟨.readd rlo m, .K, [.cur (e + 3)]⟩,
   ⟨.lin 1 0, .K, [.cur (e + 4), .abs ⟨.K, A, s⟩]⟩, ⟨.assert0, .K, [.cur (e + 8), g]⟩,
   ⟨.lin 1 0, .K, [.cur (e + 5), .abs ⟨.K, A + 1, s⟩]⟩, ⟨.assert0, .K, [.cur (e + 10), g]⟩,
   ⟨.lin 1 0, .K, [.cur (e + 6), .abs ⟨.K, A + 2, s⟩]⟩, ⟨.assert0, .K, [.cur (e + 12), g]⟩,
   ⟨.lin 1 0, .K, [.cur (e + 7), .abs ⟨.K, A + 3, s⟩]⟩, ⟨.assert0, .K, [.cur (e + 14), g]⟩]
def capLoop (dims : List Nat) (lenL row A lo rlo m : Nat) (s : List Nat) (bt : Nat) (sb : List Nat) (c z : Nat)
    (sz : List Nat) : BM Unit := do
  let _ ← loop dims (capTpl lenL row A lo rlo m s bt sb c z sz)
  pure ()
def bitSum (M : Mem) (bt : Nat) (st J : List Nat) (n : Nat) : Nat :=
  ((List.range n).map fun y => if M.k (bt + y + dot st J) = 1 then 2 ^ y else 0).sum
theorem bitSum_succ (M : Mem) (bt : Nat) (st J : List Nat) (n : Nat) :
    bitSum M bt st J (n + 1) = bitSum M bt st J n + (if M.k (bt + n + dot st J) = 1 then 2 ^ n else 0) := by
  simp [bitSum, List.range_succ]
end Lvm.Loop.Build
end
section
set_option autoImplicit false
namespace Lvm.QLink
open RecursionFast Lvm Lvm.Replay Lvm.Loop Lvm.Loop.Build
def nBlk (L : Nat) : Nat := L / 136 + 1
def padAt (L p : Nat) : UInt8 :=
  if p = L then (if L % 136 = 136 - 1 then 0x81 else 0x01)
  else if p % 136 = 136 - 1 then 0x80 else 0
def PadOkB (B : List UInt8) (L : Nat) : Prop := ∀ q, L ≤ q → q < 136 * nBlk L → B.getD q 0 = padAt L q
def padLane (L q : Nat) : Nat := ofLE ((List.range 8).map fun b => padAt L (8 * q + b))
structure Layout where
  sb : Nat
  fg : Nat
  qt : Nat
  bb : Nat
  m : Nat
  K : Nat
  aQ : Nat
  fl : Nat
  pa : Nat
  deriving Repr, Inhabited
def pchunks (t : Nat) : List (Nat × Nat) :=
  if t = 2 ^ t.log2 then [(0, t.log2)] else [(0, t.log2), (2 ^ t.log2, (t - 2 ^ t.log2 - 1).log2 + 1)]
def padT (t : Nat) : Nat := ((pchunks t).map fun c => 2 ^ c.2).sum
def tblOf : List (Nat × Nat × Nat) → List FK
  | [] => []
  | e :: l => Build.gpow e.1 :: Build.gpow e.2.1 :: kOf e.2.2 :: tblOf l
def stepArr (K : Nat) (g : Cell) : BM Nat := do
  let pt ← getPtr
  let _ ← loop [K] [⟨.lin 0 0, .K, [g.opd, g.opd]⟩]
  let _ ← loop [K] [⟨.lin 1 0, .K, [g.opd, g.opd]⟩]
  pure pt.k
def realCount (t s a : Nat) : Nat := min (2 ^ a) (t - s)
end Lvm.QLink
end
set_option autoImplicit false
namespace Lvm.QLink
open RecursionFast Lvm Lvm.Replay Lvm.Loop Lvm.Loop.Build
def laneK (ws : List Word) (j : Nat) : FK := ⟨UInt64.ofBitVec (ws.getD j 0)⟩
theorem laneK_val (ws : List Word) (j : Nat) : (laneK ws j).val.toNat = lw ws j := rfl
theorem lw_of_laneK {ws : List Word} {j j' : Nat} (h : laneK ws j = laneK ws j') : lw ws j = lw ws j' := by
  rw [← laneK_val, h, laneK_val]
theorem kOf_toNat {v : Nat} (hv : v < 2 ^ 64) : (kOf v).val.toNat = v := by
  have : v < 18446744073709551616 := lt_of_lt_of_eq hv (by norm_num)
  simp [kOf, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt this]
theorem lw_of_kOf {ws : List Word} {j v : Nat} (hv : v < 2 ^ 64) (h : laneK ws j = kOf v) : lw ws j = v := by
  rw [← laneK_val, h, kOf_toNat hv]
theorem seqAll_both {c : Ctx} {M : Mem} {α : Type} :
    ∀ (ms : List (BM α)) (p : Ptr), SegsHold c M p (seqAll ms p).2 → SegsAssert M p (seqAll ms p).2 →
      ∀ m ∈ ms, ∃ q, SegsHold c M q (m q).2 ∧ SegsAssert M q (m q).2
  | [], _, _, _, _, h => by simp at h
  | m :: ms, p, h, hA, m', hm => by
    simp only [seqAll] at h hA
    rw [hold_bind] at h; rw [assert_bind] at hA
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨p, h.1, hA.1⟩
    · rw [hold_bind] at h; rw [assert_bind] at hA
      exact seqAll_both ms _ h.2.1 hA.2.1 m' hm
theorem tblOf_length : ∀ l : List (Nat × Nat × Nat), (tblOf l).length = 3 * l.length
  | [] => rfl
  | _ :: l => by simp [tblOf, tblOf_length l]; ring
theorem tblOf_getD : ∀ (l : List (Nat × Nat × Nat)) {k : Nat}, k < l.length →
      (tblOf l).getD (3 * k) 0 = Build.gpow (l.getD k (0, 0, 0)).1 ∧
      (tblOf l).getD (3 * k + 1) 0 = Build.gpow (l.getD k (0, 0, 0)).2.1 ∧
      (tblOf l).getD (3 * k + 2) 0 = kOf (l.getD k (0, 0, 0)).2.2
  | [], _, hk => by simp at hk
  | e :: l, 0, _ => by simp [tblOf]
  | e :: l, k + 1, hk => by
    have := tblOf_getD l (k := k) (by simpa using hk)
    rw [show 3 * (k + 1) = 3 * k + 1 + 1 + 1 by ring, show 3 * k + 1 + 1 + 1 + 1 = 3 * k + 1 + 1 + 1 + 1 from rfl,
      show 3 * k + 1 + 1 + 1 + 2 = 3 * k + 2 + 1 + 1 + 1 by ring]
    simp only [tblOf, List.getD_cons_succ, Nat.add_assoc] at this ⊢
    exact this
section
variable {p : Params} {lay : Layout} {ws : List Word} {c : Ctx} {M : Mem}
end
section
variable {p : Params} {lay : Layout} {ws : List Word} {c : Ctx} {M : Mem}
end
theorem byte_of_lane (ws : List Word) (q b : Nat) (hb : b < 8) :
    (wordsBytes ws).getD (8 * q + b) 0 = ((lw ws q) / 256 ^ b % 256).toUInt8 := by
  rw [← wordByte_eq_getD, wordByte, show (8 * q + b) / 8 = q by (clear * - q b hb; omega), show (8 * q + b) % 8 = b by (clear * - q b hb; omega),
    ← toUInt8_mod]
  rfl
theorem padLane_byte (L q b : Nat) (hb : b < 8) : (padLane L q / 256 ^ b % 256).toUInt8 = padAt L (8 * q + b) := by
  rw [padLane, ofLE_div_mod]
  simp [List.getD_eq_getElem?_getD, hb]
section
variable {p : Params} {lay : Layout} {ws : List Word} {c : Ctx} {M : Mem}
end
end Lvm.QLink
end ScopeLvmQLinkSound
section ScopeLvm6QStmt
set_option autoImplicit false
namespace Lvm6.Q
open RecursionFast Lvm Lvm.Replay Lvm.QLink
def decode6 (P : List PE6) (ws : List Word) : Trace := readEntries (wordsBytes ws) 1 (P.map PE6.len)
def hashedLen6 (P : List PE6) : ℕ := 1 + (P.map fun e => 40 + e.len).sum
def le8 (l : List UInt8) (o : ℕ) : ℕ := ((List.range 8).map fun t => (l.getD (o + t) 0).toNat * 2 ^ (8 * t)).sum
def dig32 (l : List UInt8) (o : ℕ) : Digest := Vector.ofFn fun x : Fin 32 => l.getD (o + x.val) 0
def hdrOf6 (tr : Trace) : List UInt8 := (bl (qOf tr 1)).drop 32
def seedW : ℕ := 7
def hdrW (k : ℕ) : ℕ := seedW + 4 + k
end Lvm6.Q
end ScopeLvm6QStmt
end
section
section
set_option autoImplicit false
namespace Lvm.Loop.Build.QB
open Lvm.Loop
section
variable {c : Ctx} {M : Mem}
end
section
variable {c : Ctx} {M : Mem}
end
end Lvm.Loop.Build.QB
end
section
set_option autoImplicit false
namespace Lvm.Loop.Build.QB
open Lvm.Loop
section
variable {c : Ctx} {M : Mem}
end
end Lvm.Loop.Build.QB
end
set_option autoImplicit false
namespace Lvm.Har
open Lvm Lvm.Loop Lvm.Loop.Build DM
section
variable {c : Ctx} {M : Mem}
end
section
variable {c : Ctx} {M : Mem} {sig : ByteArray} {T : Nat}
end
structure PD where
  yb : Nat
  ny : Nat
  xb : Nat
  L : Nat
  nx : Nat
namespace PD
variable (d : PD)
end PD
section
variable {c : Ctx} {M : Mem} {sig : ByteArray} {T : Nat}
end
section
variable {c : Ctx} {M : Mem} {sig : ByteArray} {T : Nat}
end
section
variable {c : Ctx} {M : Mem} {sig : ByteArray} {T : Nat}
end
section
variable {c : Ctx} {M : Mem} {sig : ByteArray} {T : Nat}
end
section
variable {c : Ctx} {M : Mem} {sig : ByteArray} {T : Nat}
end
section
variable {c : Ctx} {M : Mem} {sig : ByteArray} {T : Nat}
end
end Lvm.Har
end
section
section
set_option autoImplicit false
namespace Lvm.QB
open Lvm DM
end Lvm.QB
namespace Lvm.Loop.Build.QB
open Lvm.Loop Lvm.QB
section
variable {c : Ctx} {M : Mem}
end
end Lvm.Loop.Build.QB
end
section
set_option autoImplicit false
namespace Lvm.Har
open Lvm Lvm.M3 DM
end Lvm.Har
end
section
set_option autoImplicit false
namespace Lvm.Har
open Lvm Lvm.M3 Lvm.Loop Lvm.Loop.Build
section
variable {c : Ctx} {M : Mem} {z : Cell} {ev : Nat → Cell} {col : Nat → FE}
end
section
variable {c : Ctx} {M : Mem} {z : Cell} {sc : Nat → Cell} {col : Nat → FE}
end
section
variable {c : Ctx} {M : Mem} {z : Cell} {ev sc : Nat → Cell} {col : Nat → FE}
end
end Lvm.Har
end
section
set_option autoImplicit false
namespace Lvm.Har
open Lvm Lvm.M3 Lvm.Loop Lvm.Loop.Build
section
variable {c : Ctx} {M : Mem} {z o : Cell}
end
section
variable {c : Ctx} {M : Mem} {z o : Cell}
end
section
variable {c : Ctx} {M : Mem} {z o : Cell}
end
structure TK where
  F : Cell
  fb : Cell
  fa : List Cell
  gr : Cell
  gs0 : Cell
  gs1 : Cell
  cs : List (FK × Cell × Cell)
section
variable {c : Ctx} {M : Mem} {z : Cell}
end
section
variable {c : Ctx} {M : Mem} {z : Cell} {ev sc : Nat → Cell} {col : Nat → FE}
  {K : TK} {fp0 fp1 β : FE} {eqα : List FE}
end
section
variable {c : Ctx} {M : Mem} {z : Cell} {ev sc : Nat → Cell} {col : Nat → FE}
  {K : TK} {fp0 fp1 β : FE} {eqα : List FE}
end
end Lvm.Har
end
set_option autoImplicit false
namespace Lvm.Har
open Lvm Lvm.M3 Lvm.Loop Lvm.Loop.Build
section
variable {c : Ctx} {M : Mem} {z o : Cell}
end
section
variable {c : Ctx} {M : Mem} {z : Cell}
end
section
variable {c : Ctx} {M : Mem} {sig : ByteArray} {T : Nat}
end
section
variable {c : Ctx} {M : Mem} {sig : ByteArray} {T : Nat}
end
section
variable {c : Ctx} {M : Mem} {sig : ByteArray} {T : Nat}
end
section
variable {c : Ctx} {M : Mem} {sig : ByteArray} {T : Nat}
end
end Lvm.Har
end
