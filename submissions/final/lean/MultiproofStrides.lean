import LvmQLinkSound

set_option autoImplicit false

namespace Lvm.Loop.Build

open Lvm.Loop

/-! The predecessor or cap answer can have a different storage stride
from the incoming query when the signed trace groups queries by layer. -/

def priorBase (P projected l : Nat) : Nat := if l = 3 then projected else P + l

def priorStride (prior projection : List Nat) (l : Nat) : List Nat :=
  if l = 3 then projection else prior

def nodeLaneStrided (L R P projected : Nat) (s prior projection : List Nat) (β g : Opd) (l : Nat) : List LRow :=
  [⟨.lin 1 0, .K, [.abs ⟨.K, L + l, s⟩, .abs ⟨.K, R + l, s⟩]⟩,
   ⟨.muladd, .K, [β, .cur (2 + 4 * l), .abs ⟨.K, L + l, s⟩]⟩,
   ⟨.lin 1 0, .K, [.cur (3 + 4 * l), .abs ⟨.K, priorBase P projected l, priorStride prior projection l⟩]⟩,
   ⟨.assert0, .K, [.cur (4 + 4 * l), g]⟩]

/-- **The node template**: the length lane `len` is 64, and on each of the four lanes the previous
answer `P` is the half (`L` or `R`) the bit `β` selects; `z` gates every assertion. Lane operands move
with strides `s`, the bit with `sb`, the gate with `sz`. -/
def nodeTplStrided (len L R P projected : Nat) (s prior projection : List Nat) (bt : Nat) (sb : List Nat) (z : Nat) (sz : List Nat) : List LRow :=
  let β : Opd := .abs ⟨.K, bt, sb⟩
  let g : Opd := .abs ⟨.K, z, sz⟩
  [⟨.lin 0 (kOf 64), .K, [.abs ⟨.K, len, s⟩, .abs ⟨.K, len, s⟩]⟩, ⟨.assert0, .K, [.cur 0, g]⟩] ++
    nodeLaneStrided L R P projected s prior projection β g 0 ++ nodeLaneStrided L R P projected s prior projection β g 1 ++ nodeLaneStrided L R P projected s prior projection β g 2 ++ nodeLaneStrided L R P projected s prior projection β g 3

def nodeLoopStrided (dims : List Nat) (len L R P projected : Nat) (s prior projection : List Nat) (bt : Nat) (sb : List Nat) (z : Nat)
    (sz : List Nat) : BM Unit := do
  let _ ← loop dims (nodeTplStrided len L R P projected s prior projection bt sb z sz)
  pure ()

theorem nodeLoop_specStrided {c : Ctx} {M : Mem} {p : Ptr} {dims : List Nat} {len L R P projected bt z : Nat}
    {s prior projection sb sz : List Nat}
    (h : SegsHold c M p (nodeLoopStrided dims len L R P projected s prior projection bt sb z sz p).2)
    (hA : SegsAssert M p (nodeLoopStrided dims len L R P projected s prior projection bt sb z sz p).2) {jf : Nat} (hjf : jf < 2 ^ dims.sum)
    (hz : M.k (z + dot sz (unflat dims jf)) = 1)
    (hb : M.k (bt + dot sb (unflat dims jf)) = 0 ∨ M.k (bt + dot sb (unflat dims jf)) = 1) :
    M.k (len + dot s (unflat dims jf)) = kOf 64 ∧ ∀ l < 4, M.k (priorBase P projected l + dot (priorStride prior projection l) (unflat dims jf)) =
      if M.k (bt + dot sb (unflat dims jf)) = 1 then M.k (R + l + dot s (unflat dims jf))
      else M.k (L + l + dot s (unflat dims jf)) := by
  simp only [nodeLoopStrided, hold_bind, assert_bind] at h hA
  have hR := fun t (ht : t < 18) => loop_rel h.1 hjf (t := t) (by simp [nodeTplStrided, nodeLaneStrided]; (clear * - ht; omega))
  have hS := fun t (ht : t < 18) => loop_assert hA.1 hjf (t := t) (by simp [nodeTplStrided, nodeLaneStrided]; (clear * - ht; omega))
  have hd : (loop dims (nodeTplStrided len L R P projected s prior projection bt sb z sz) p).1.dims = dims := rfl
  have vK : ∀ (b : Nat) (st : List Nat), (Opd.abs ⟨.K, b, st⟩).val M (loop dims (nodeTplStrided len L R P projected s prior projection bt sb z sz) p).1 jf = FE.ofK (M.k (b + dot st (unflat dims jf))) :=
    fun b st => by rw [Opd.val_absK, hd]
  have vc : ∀ t, (Opd.cur t).val M (loop dims (nodeTplStrided len L R P projected s prior projection bt sb z sz) p).1 jf = ((loop dims (nodeTplStrided len L R P projected s prior projection bt sb z sz) p).1.cell t jf).val M := fun t => Opd.val_cur _ _ hjf t
  -- a gated zero
  have hzero : ∀ t, t + 1 < 18 → (loop dims (nodeTplStrided len L R P projected s prior projection bt sb z sz) p).1.tpl.getD (t + 1) default = ⟨.assert0, .K, [.cur t, .abs ⟨.K, z, sz⟩]⟩ →
      ∀ X : FK, ((loop dims (nodeTplStrided len L R P projected s prior projection bt sb z sz) p).1.cell t jf).val M = FE.ofK X → X = 0 := by
    intro t ht hr X hX
    have := lassert_of hr (hS (t + 1) ht)
    simp only [List.getD_cons_zero, List.getD_cons_succ, vK, vc, hX] at this
    exact gate_one this hz
  refine ⟨?_, fun l hl => ?_⟩
  · have h0 := lrel_lin (t := 0) rfl (hR 0 (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)))
    simp only [List.getD_cons_zero, List.getD_cons_succ, vK, ofK_zero, zero_mul, add_zero] at h0
    rw [← ofK_add] at h0
    exact char2_eq (hzero 0 (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)) rfl _ h0)
  · have key : ∀ (lv : Nat), lv < 4 →
        (loop dims (nodeTplStrided len L R P projected s prior projection bt sb z sz) p).1.tpl.getD (2 + 4 * lv) default = ⟨.lin 1 0, .K, [.abs ⟨.K, L + lv, s⟩, .abs ⟨.K, R + lv, s⟩]⟩ ∧
        (loop dims (nodeTplStrided len L R P projected s prior projection bt sb z sz) p).1.tpl.getD (3 + 4 * lv) default = ⟨.muladd, .K, [.abs ⟨.K, bt, sb⟩, .cur (2 + 4 * lv), .abs ⟨.K, L + lv, s⟩]⟩ ∧
        (loop dims (nodeTplStrided len L R P projected s prior projection bt sb z sz) p).1.tpl.getD (4 + 4 * lv) default = ⟨.lin 1 0, .K, [.cur (3 + 4 * lv), .abs ⟨.K, priorBase P projected lv, priorStride prior projection lv⟩]⟩ ∧
        (loop dims (nodeTplStrided len L R P projected s prior projection bt sb z sz) p).1.tpl.getD (4 + 4 * lv + 1) default = ⟨.assert0, .K, [.cur (4 + 4 * lv), .abs ⟨.K, z, sz⟩]⟩ := by
      intro lv hlv; interval_cases lv <;> exact ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨k1, k2, k3, k4⟩ := key l hl
    have e1 := lrel_lin k1 (hR _ (by (clear * - hl; omega)))
    have e2 := lrel_muladd k2 (hR _ (by (clear * - hl; omega)))
    have e3 := lrel_lin k3 (hR _ (by (clear * - hl; omega)))
    simp only [List.getD_cons_zero, List.getD_cons_succ, vK, vc, ofK_one, one_mul, ofK_zero, add_zero] at e1 e2 e3
    rw [e1] at e2; rw [e2] at e3
    rw [← ofK_add, ← ofK_mul, ← ofK_add, ← ofK_add] at e3
    have hd0 := hzero (4 + 4 * l) (by (clear * - hl; omega)) k4 _ e3
    have hP := (char2_eq hd0).symm
    rw [hP]
    rcases hb with h0 | h1
    · rw [h0]; simp [show (0 : FK) ≠ 1 from by decide]
    · rw [h1, if_pos rfl, one_mul]
      generalize M.k (L + l + dot s (unflat dims jf)) = a
      have : a + M.k (R + l + dot s (unflat dims jf)) + a = M.k (R + l + dot s (unflat dims jf)) + (a + a) := by ring
      rw [this, FK.add_self, add_zero]

def capTplStrided (lenL row A lo rlo m : Nat) (s answer : List Nat) (bt : Nat) (sb : List Nat) (c z : Nat) (sz : List Nat) :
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
   ⟨.lin 1 0, .K, [.cur (e + 4), .abs ⟨.K, A, answer⟩]⟩, ⟨.assert0, .K, [.cur (e + 8), g]⟩,
   ⟨.lin 1 0, .K, [.cur (e + 5), .abs ⟨.K, A + 1, answer⟩]⟩, ⟨.assert0, .K, [.cur (e + 10), g]⟩,
   ⟨.lin 1 0, .K, [.cur (e + 6), .abs ⟨.K, A + 2, answer⟩]⟩, ⟨.assert0, .K, [.cur (e + 12), g]⟩,
   ⟨.lin 1 0, .K, [.cur (e + 7), .abs ⟨.K, A + 3, answer⟩]⟩, ⟨.assert0, .K, [.cur (e + 14), g]⟩]

def capLoopStrided (dims : List Nat) (lenL row A lo rlo m : Nat) (s answer : List Nat) (bt : Nat) (sb : List Nat) (c z : Nat)
    (sz : List Nat) : BM Unit := do
  let _ ← loop dims (capTplStrided lenL row A lo rlo m s answer bt sb c z sz)
  pure ()

theorem capTpl_chainStrided (lenL row A lo rlo m : Nat) (s answer : List Nat) (bt : Nat) (sb : List Nat) (c z : Nat)
    (sz : List Nat) {i : Nat} (hi : i < 2 * (c - 1)) :
    (capTplStrided lenL row A lo rlo m s answer bt sb c z sz).getD (3 + i) default = (capChain bt sb c).getD i default := by
  simp only [capTplStrided]
  exact getD_app2 (l₁ := [_, _, _]) (by rw [capChain_length]; exact hi)

/-- **A cap check**: with the gate `1`, Boolean cap bits and `GInj`, the leaf's length lane is the row
length and the four answer lanes are the cap node's lanes `lo + 4 · idx + l`, `idx` the bits' number. -/
theorem capLoop_specStrided {cx : Ctx} {M : Mem} {p : Ptr} {dims : List Nat} {lenL row A lo rlo m bt c z : Nat}
    {s answer sb sz : List Nat}
    (h : SegsHold cx M p (capLoopStrided dims lenL row A lo rlo m s answer bt sb c z sz p).2)
    (hA : SegsAssert M p (capLoopStrided dims lenL row A lo rlo m s answer bt sb c z sz p).2) {jf : Nat} (hjf : jf < 2 ^ dims.sum)
    (hc : 1 ≤ c) (hz : M.k (z + dot sz (unflat dims jf)) = 1)
    (hb : ∀ y < c, M.k (bt + y + dot sb (unflat dims jf)) = 0 ∨ M.k (bt + y + dot sb (unflat dims jf)) = 1)
    {N : Nat} (hinj : GInj N) (hN : cx.cells .K ≤ N) (hlo : lo + 4 * 2 ^ c ≤ N) :
    M.k (lenL + dot s (unflat dims jf)) = kOf row ∧ ∀ l < 4, M.k (A + l + dot answer (unflat dims jf)) =
      M.k (lo + 4 * bitSum M bt sb (unflat dims jf) c + l) := by
  simp only [capLoopStrided, hold_bind, assert_bind] at h hA
  have hlen : (capTplStrided lenL row A lo rlo m s answer bt sb c z sz).length = 2 * c + 16 := by
    simp [capTplStrided, capChain_length]; (clear * - hc; omega)
  have hR := fun t (ht : t < 2 * c + 16) => loop_rel h.1 hjf (t := t) (by rw [hlen]; exact ht)
  have hS := fun t (ht : t < 2 * c + 16) => loop_assert hA.1 hjf (t := t) (by rw [hlen]; exact ht)
  generalize hJ : unflat dims jf = J at *
  have vK : ∀ (b : Nat) (st : List Nat),
      (Opd.abs ⟨.K, b, st⟩).val M (loop dims (capTplStrided lenL row A lo rlo m s answer bt sb c z sz) p).1 jf =
        FE.ofK (M.k (b + dot st J)) := fun b st => by rw [Opd.val_absK]; show _ = FE.ofK (M.k (b + dot st J)); rw [← hJ]; rfl
  have vc : ∀ t, (Opd.cur t).val M (loop dims (capTplStrided lenL row A lo rlo m s answer bt sb c z sz) p).1 jf =
      ((loop dims (capTplStrided lenL row A lo rlo m s answer bt sb c z sz) p).1.cell t jf).val M := fun t => Opd.val_cur _ _ hjf t
  have hzero : ∀ t, t + 1 < 2 * c + 16 →
      (loop dims (capTplStrided lenL row A lo rlo m s answer bt sb c z sz) p).1.tpl.getD (t + 1) default =
        ⟨.assert0, .K, [.cur t, .abs ⟨.K, z, sz⟩]⟩ →
      ∀ X : FK, ((loop dims (capTplStrided lenL row A lo rlo m s answer bt sb c z sz) p).1.cell t jf).val M = FE.ofK X → X = 0 := by
    intro t ht hr X hX
    have := lassert_of hr (hS (t + 1) ht)
    simp only [List.getD_cons_zero, List.getD_cons_succ, vK, vc, hX] at this
    exact gate_one this hz
  refine ⟨?_, ?_⟩
  · have h0 := lrel_lin (t := 0) rfl (hR 0 (by (clear * - hc; omega)))
    simp only [List.getD_cons_zero, List.getD_cons_succ, vK, ofK_zero, zero_mul, add_zero] at h0
    rw [← ofK_add] at h0
    exact char2_eq (hzero 0 (by (clear * - hc; omega)) rfl _ h0)
  · -- the rows past the chain
    have hpost : ∀ i, (capTplStrided lenL row A lo rlo m s answer bt sb c z sz).getD (2 * c + 1 + i) default =
        ([⟨.lin (gpow 1 + 1) 0, .K, [.cur (2 * c), .cur (2 * c)]⟩, ⟨.lin (gpow 2 + 1) 0, .K, [.cur (2 * c), .cur (2 * c)]⟩,
         ⟨.lin (gpow 3 + 1) 0, .K, [.cur (2 * c), .cur (2 * c)]⟩,
         ⟨.readd rlo m, .K, [.cur (2 * c)]⟩, ⟨.readd rlo m, .K, [.cur (2 * c + 1)]⟩, ⟨.readd rlo m, .K, [.cur (2 * c + 2)]⟩,
         ⟨.readd rlo m, .K, [.cur (2 * c + 3)]⟩,
         ⟨.lin 1 0, .K, [.cur (2 * c + 4), .abs ⟨.K, A, answer⟩]⟩, ⟨.assert0, .K, [.cur (2 * c + 8), .abs ⟨.K, z, sz⟩]⟩,
         ⟨.lin 1 0, .K, [.cur (2 * c + 5), .abs ⟨.K, A + 1, answer⟩]⟩, ⟨.assert0, .K, [.cur (2 * c + 10), .abs ⟨.K, z, sz⟩]⟩,
         ⟨.lin 1 0, .K, [.cur (2 * c + 6), .abs ⟨.K, A + 2, answer⟩]⟩, ⟨.assert0, .K, [.cur (2 * c + 12), .abs ⟨.K, z, sz⟩]⟩,
         ⟨.lin 1 0, .K, [.cur (2 * c + 7), .abs ⟨.K, A + 3, answer⟩]⟩, ⟨.assert0, .K, [.cur (2 * c + 14), .abs ⟨.K, z, sz⟩]⟩] :
          List LRow).getD i default := by
      intro i
      have e : 2 * c + 1 + i = [(default : LRow), default, default].length + (capChain bt sb c).length + i := by
        simp [capChain_length]; (clear * - hc; omega)
      rw [e]; exact getD_app3
    -- the address chain
    have chain : ∀ y < c, ((loop dims (capTplStrided lenL row A lo rlo m s answer bt sb c z sz) p).1.cell (2 * y + 2) jf).val M =
        FE.ofK (gpow (lo + 4 * bitSum M bt sb J (y + 1))) := by
      intro y
      induction y with
      | zero =>
        intro _
        have h2 := lrel_lin (t := 2) rfl (hR 2 (by (clear * - hc; omega)))
        simp only [List.getD_cons_zero, List.getD_cons_succ, vK] at h2
        rw [h2, ← ofK_mul, ← ofK_add, ← ofK_add]
        refine congrArg FE.ofK ?_
        rw [bitSum_succ, show bitSum M bt sb J 0 = 0 from rfl, Nat.zero_add, Nat.add_zero]
        rcases hb 0 hc with h0 | h1
        · simp only [Nat.add_zero] at h0; rw [h0]; simp [show (0 : FK) ≠ 1 from by decide, gpow]
        · simp only [Nat.add_zero] at h1
          rw [h1, if_pos rfl, mul_one]
          have e : (1 : FK) + (gpow lo * (gpow 4 + 1) + 1) + gpow lo =
              gpow lo * gpow 4 + ((1 + 1) + (gpow lo + gpow lo)) := by ring
          rw [e, FK.add_self, FK.add_self, add_zero, add_zero, ← gpow_add]
          simp
      | succ y ih =>
        intro hy
        have ihv := ih (by (clear * - hy; omega))
        obtain ⟨k1, k2⟩ := capChain_getD bt sb c y hy
        have r1 := capTpl_chainStrided lenL row A lo rlo m s answer bt sb c z sz (i := 2 * y) (by (clear * - hc hy; omega))
        have r2 := capTpl_chainStrided lenL row A lo rlo m s answer bt sb c z sz (i := 2 * y + 1) (by (clear * - hc hy; omega))
        rw [k1] at r1; rw [k2] at r2
        rw [show 3 + 2 * y = 2 * y + 3 by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)] at r1
        rw [show 3 + (2 * y + 1) = 2 * (y + 1) + 2 by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)] at r2
        have e1 := lrel_lin r1 (hR _ (by (clear * - hy; omega)))
        have e2 := lrel_muladd r2 (hR _ (by (clear * - hy; omega)))
        simp only [List.getD_cons_zero, List.getD_cons_succ, vK, vc, ofK_zero, add_zero] at e1 e2
        rw [show 2 * (y + 1) = 2 * y + 2 by ring] at e1 e2
        rw [show 2 * y + 2 + 1 = 2 * y + 3 by ring] at e2
        rw [show 2 * (y + 1) + 2 = 2 * y + 2 + 2 by ring, e2, e1, ihv]
        simp only [← ofK_mul, ← ofK_add]
        refine congrArg FE.ofK ?_
        have hsel := bit_select (gpow (lo + 4 * bitSum M bt sb J (y + 1))) (gpow (4 * 2 ^ (y + 1)))
          (M.k (bt + (y + 1) + dot sb J)) (hb (y + 1) hy)
        rw [add_zero] at hsel
        rw [hsel, bitSum_succ (n := y + 1)]
        split_ifs with hβ
        · rw [← gpow_add]; exact congrArg gpow (by ring)
        · simp
    have hα0 := chain (c - 1) (by (clear * - hc; omega))
    rw [show 2 * (c - 1) + 2 = 2 * c by (clear * - hc; omega), show c - 1 + 1 = c by (clear * - hc; omega)] at hα0
    have hidx := bitSum_lt M bt sb J c
    generalize bitSum M bt sb J c = idx at hα0 hidx ⊢
    have hfour : lo + 4 * idx + 4 ≤ N := by
      have : 4 * idx + 4 ≤ 4 * 2 ^ c := by (clear * - hidx; omega)
      (clear * - hlo hidx; omega)
    -- g^l·α
    have sc : ∀ i < 3, ((loop dims (capTplStrided lenL row A lo rlo m s answer bt sb c z sz) p).1.cell (2 * c + 1 + i) jf).val M = FE.ofK (gpow (lo + 4 * idx + (i + 1))) := by
      intro i hi
      have key : ∀ l, (loop dims (capTplStrided lenL row A lo rlo m s answer bt sb c z sz) p).1.tpl.getD (2 * c + 1 + i) default = ⟨.lin (gpow l + 1) 0, .K, [.cur (2 * c), .cur (2 * c)]⟩ →
          l = i + 1 → ((loop dims (capTplStrided lenL row A lo rlo m s answer bt sb c z sz) p).1.cell (2 * c + 1 + i) jf).val M = FE.ofK (gpow (lo + 4 * idx + (i + 1))) := by
        intro l hr hl
        have e := lrel_lin hr (hR _ (by (clear * - hi hl; omega)))
        simp only [List.getD_cons_zero, List.getD_cons_succ, vc, hα0, ofK_zero, add_zero] at e
        rw [e, ← ofK_mul, ← ofK_add, ← hl, ← gpow_scale l, add_zero]
      interval_cases i
      · exact key 1 (hpost 0) rfl
      · exact key 2 (hpost 1) rfl
      · exact key 3 (hpost 2) rfl
    have vcur : ∀ i < 4, (Opd.cur (2 * c + i)).val M (loop dims (capTplStrided lenL row A lo rlo m s answer bt sb c z sz) p).1 jf = FE.ofK (gpow (lo + 4 * idx + i)) := by
      intro i hi
      rw [vc]
      rcases i with _ | i
      · simpa using hα0
      · have := sc i (by (clear * - hi; omega)); rw [show 2 * c + (i + 1) = 2 * c + 1 + i by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega), this]
    -- the reads
    have rd : ∀ i < 4, ((loop dims (capTplStrided lenL row A lo rlo m s answer bt sb c z sz) p).1.cell (2 * c + 4 + i) jf).val M = FE.ofK (M.k (lo + 4 * idx + i)) := by
      intro i hi
      have hr : (loop dims (capTplStrided lenL row A lo rlo m s answer bt sb c z sz) p).1.tpl.getD (2 * c + 4 + i) default = ⟨.readd rlo m, .K, [.cur (2 * c + i)]⟩ := by
        rw [show 2 * c + 4 + i = 2 * c + 1 + (3 + i) by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)]
        interval_cases i
        · exact hpost 3
        · exact hpost 4
        · exact hpost 5
        · exact hpost 6
      exact lreadd_spec hr (hR _ (by (clear * - hi; omega))) hinj hN (by (clear * - hfour hi; omega))
        (by rw [List.getD_cons_zero, vcur i hi]; rfl)
    intro l hl
    have hr1 : (loop dims (capTplStrided lenL row A lo rlo m s answer bt sb c z sz) p).1.tpl.getD (2 * c + 8 + 2 * l) default = ⟨.lin 1 0, .K, [.cur (2 * c + 4 + l), .abs ⟨.K, A + l, answer⟩]⟩ := by
      rw [show 2 * c + 8 + 2 * l = 2 * c + 1 + (7 + 2 * l) by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)]
      interval_cases l
      · exact hpost 7
      · exact hpost 9
      · exact hpost 11
      · exact hpost 13
    have hr2 : (loop dims (capTplStrided lenL row A lo rlo m s answer bt sb c z sz) p).1.tpl.getD (2 * c + 8 + 2 * l + 1) default = ⟨.assert0, .K, [.cur (2 * c + 8 + 2 * l), .abs ⟨.K, z, sz⟩]⟩ := by
      rw [show 2 * c + 8 + 2 * l + 1 = 2 * c + 1 + (8 + 2 * l) by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)]
      interval_cases l
      · exact hpost 8
      · exact hpost 10
      · exact hpost 12
      · exact hpost 14
    have e := lrel_lin hr1 (hR _ (by (clear * - hl; omega)))
    simp only [List.getD_cons_zero, List.getD_cons_succ, vc, vK, rd l hl, ofK_one, one_mul, ofK_zero, add_zero] at e
    rw [← ofK_add] at e
    exact (char2_eq (hzero _ (by (clear * - hl; omega)) hr2 _ e)).symm

end Lvm.Loop.Build
