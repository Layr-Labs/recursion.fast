import LvmQSigPre
import PackedBundle0128Part1

section ScopeLvmQSigHdr

/-!
# `Q_sig`: the child's header checks and `σ_leaf' = b'·σ_leaf`

New for lvm (WP-12). `header_spec`, `gSl_spec`: in every memory where the gadget's rows and
assertions hold, with the gate (the node flag) `1`, `Z = 0`, `O = 1`, the equations below hold on
the input cells (BLUEPRINT §11 A2, A3).
-/

set_option autoImplicit false

namespace Lvm.QSig

open Lvm Lvm.Loop Lvm.Loop.Build

/-! ## Helpers: gadgets that hold, sequencing, `forN`, product chains -/

/-- A gadget's rows and assertions both hold at `q`. -/
def Ok (c : Ctx) (M : Mem) {α : Type} (m : BM α) (q : Ptr) : Prop :=
  SegsHold c M q (m q).2 ∧ SegsAssert M q (m q).2

theorem ok_bind {c : Ctx} {M : Mem} {α β : Type} {m : BM α} {f : α → BM β} {p : Ptr}
    (h : Ok c M (m >>= f) p) : ∃ q, Ok c M m p ∧ Ok c M (f (m p).1) q := by
  obtain ⟨h1, h2⟩ := h
  rw [hold_bind] at h1; rw [assert_bind] at h2
  exact ⟨_, ⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩

theorem seqAll_cons_apply {α : Type} (m : BM α) (ms : List (BM α)) (p : Ptr) :
    seqAll (m :: ms) p = ((m p).1 :: (seqAll ms (p.adv (m p).2)).1,
      (m p).2 ++ ((seqAll ms (p.adv (m p).2)).2 ++ [])) := rfl

theorem ok_seqAll {c : Ctx} {M : Mem} {α : Type} :
    ∀ (ms : List (BM α)) (p : Ptr), Ok c M (seqAll ms) p → ∀ m ∈ ms, ∃ q, Ok c M m q
  | [], _, _, _, hm => absurd hm (List.not_mem_nil)
  | m :: ms, p, h, m', hm => by
    obtain ⟨h1, h2⟩ := h
    rw [seqAll_cons_apply, segsHold_append, segsHold_append] at h1
    rw [seqAll_cons_apply, segsAssert_append, segsAssert_append] at h2
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨p, h1.1, h2.1⟩
    · exact ok_seqAll ms _ ⟨h1.2.1, h2.2.1⟩ m' hm

theorem ok_forN {c : Ctx} {M : Mem} {α : Type} {n : Nat} {f : Nat → BM α} {p : Ptr}
    (h : Ok c M (forN n f) p) : ∀ l < n, ∃ q, Ok c M (f l) q := fun l hl =>
  ok_seqAll _ p h (f l) (List.mem_map.mpr ⟨l, List.mem_range.mpr hl, rfl⟩)

theorem seqAll_res {c : Ctx} {M : Mem} {α : Type} {f : Nat → BM α} {P : Nat → α → Prop}
    (hf : ∀ z q, SegsHold c M q (f z q).2 → P z (f z q).1) :
    ∀ (l : List Nat) (p : Ptr), SegsHold c M p (seqAll (l.map f) p).2 →
      List.Forall₂ P l (seqAll (l.map f) p).1
  | [], _, _ => List.Forall₂.nil
  | z :: l, p, h => by
    rw [List.map_cons, seqAll_cons_apply, segsHold_append, segsHold_append] at h
    rw [List.map_cons, seqAll_cons_apply]
    exact List.Forall₂.cons (hf z p h.1) (seqAll_res hf l _ h.2.1)

theorem map_of_forall₂ {α β γ : Type} {f : α → γ} {g : β → γ} :
    ∀ {l : List α} {xs : List β}, List.Forall₂ (fun z x => g x = f z) l xs → xs.map g = l.map f
  | _, _, List.Forall₂.nil => rfl
  | _, _, List.Forall₂.cons h t => by simp [h, map_of_forall₂ t]

theorem prodChain_spec {c : Ctx} {M : Mem} {zn : Nat} (hZ : M.k zn = 0) :
    ∀ (qs : List Cell) (an : Nat) (p : Ptr), (∀ q ∈ qs, q.ty = .K) →
      SegsHold c M p (prodChain (kc zn) (kc an) qs p).2 →
      (prodChain (kc zn) (kc an) qs p).1.ty = .K ∧
        M.k (prodChain (kc zn) (kc an) qs p).1.n = M.k an * (qs.map fun q => M.k q.n).prod
  | [], an, p, _, _ => ⟨rfl, by simp [prodChain, pure_apply]⟩
  | ⟨ty, qn⟩ :: qs, an, p, hK, h => by
    have hty : ty = .K := hK _ List.mem_cons_self
    subst hty
    rw [prodChain, hold_bind] at h
    have e := mulAddK_spec (a := an) (b := qn) (d := zn) h.1
    have ih := prodChain_spec hZ qs p.k _ (fun q hq => hK q (List.mem_cons_of_mem _ hq)) h.2
    refine ⟨ih.1, ?_⟩
    show M.k (prodChain (kc zn) (kc p.k) qs _).1.n = _
    rw [ih.2, e, hZ, add_zero, List.map_cons, List.prod_cons, mul_assoc]

theorem forall₂_right {α β : Type} {P : β → Prop} {Q : α → β → Prop} :
    ∀ {l : List α} {xs : List β}, List.Forall₂ (fun z x => P x ∧ Q z x) l xs → ∀ x ∈ xs, P x
  | _, _, List.Forall₂.nil => fun _ hx => absurd hx List.not_mem_nil
  | _, _, List.Forall₂.cons h t => fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact forall₂_right t x hx

theorem ok_assert0 {c : Ctx} {M : Mem} {q : Ptr} {a : Cell} {g : Nat} (ha : a.ty = .K)
    (h : Ok c M (assert0 a (kc g)) q) : M.k g * M.k a.n = 0 := by
  obtain ⟨t, n⟩ := a
  simp only at ha; subst ha
  exact assert0K_spec h.2

theorem ok_assertEq {c : Ctx} {M : Mem} {q : Ptr} {a b g : Nat}
    (h : Ok c M (assertEq (kc a) (kc b) (kc g)) q) (hg : M.k g = 1) : M.k a = M.k b :=
  assertEqKK_spec h.1 h.2 hg

/-- The statement mux of the header: `c_L = b'·(yns + yls) + yls`. -/
theorem ok_sel {c : Ctx} {M : Mem} {q : Ptr} {I : SigIn} {l : Nat}
    (h : Ok c M (do
      let dl ← add (kc (I.yns + l)) (kc (I.yls + l))
      let sel ← mad (kc I.hd) dl (kc (I.yls + l))
      assertEq sel (kc (I.cL + l)) (kc I.flag)) q) (hg : M.k I.flag = 1) :
    M.k I.hd * (M.k (I.yns + l) + M.k (I.yls + l)) + M.k (I.yls + l) = M.k (I.cL + l) := by
  obtain ⟨q1, o1, h⟩ := ok_bind h
  obtain ⟨q2, o2, h⟩ := ok_bind h
  have e1 := linK_spec (k := 1) (k' := 0) (a := I.yns + l) (b := I.yls + l) o1.1
  have e2 := mulAddK_spec (a := I.hd) (b := q.k) (d := I.yls + l) o2.1
  have e3 := ok_assertEq (a := q1.k) (b := I.cL + l) h hg
  rw [← e3, e2, e1, one_mul, add_zero]

/-- **The header checks.** -/
theorem header_spec {c : Ctx} {M : Mem} {p : Ptr} {I : SigIn} {Z O : Cell} (hZt : Z.ty = .K)
    (hOt : O.ty = .K) (h : SegsHold c M p (header I Z O p).2) (hA : SegsAssert M p (header I Z O p).2)
    (hg : M.k I.flag = 1) (hZ : M.k Z.n = 0) (hO : M.k O.n = 1) :
    (∀ l < 4, M.k (I.hd + 1 + l) = M.k (I.vk + l)) ∧
      (∀ l < 4, M.k (I.yc + 64 + l) = M.k (I.vk + l)) ∧
      M.k I.hd * M.k I.hd + M.k I.hd = 0 ∧
      (M.k I.hd = 0 → ∀ l < 4, M.k (I.hd + 5 + l) = 0) ∧
      M.k (I.bn + 2 + I.ln + 1) = 0 ∧
      M.k (I.bn + 2 + I.ln) * M.k (I.bn + 2 + I.ln + 2) = 0 ∧
      ((List.range (I.ln + 1)).map fun z => M.k (I.bn + 2 + z) + 1).prod = 0 ∧
      (∀ l < 4, M.k I.hd * (M.k (I.yns + l) + M.k (I.yls + l)) + M.k (I.yls + l) = M.k (I.cL + l)) := by
  obtain ⟨zt, zn⟩ := Z
  obtain ⟨ot, on⟩ := O
  simp only at hZt hOt hZ hO
  subst hZt hOt
  have H : Ok c M (header I (kc zn) (kc on)) p := ⟨h, hA⟩
  clear h hA
  simp only [header] at H
  obtain ⟨q1, o1, H⟩ := ok_bind H
  obtain ⟨q2, o2, H⟩ := ok_bind H
  obtain ⟨q3, o3, H⟩ := ok_bind H
  obtain ⟨q4, o4, H⟩ := ok_bind H
  obtain ⟨q5, o5, H⟩ := ok_bind H
  obtain ⟨q6, o6, H⟩ := ok_bind H
  obtain ⟨q7, o7, H⟩ := ok_bind H
  obtain ⟨q8, o8, H⟩ := ok_bind H
  obtain ⟨q9, o9, H⟩ := ok_bind H
  obtain ⟨q10, o10, H⟩ := ok_bind H
  obtain ⟨q11, o11, H⟩ := ok_bind H
  -- the factors `b_z + 1`
  have hF : List.Forall₂ (fun z (x : Cell) => x.ty = .K ∧ M.k x.n = M.k (I.bn + 2 + z) + 1)
      (List.range (I.ln + 1)) (forN (I.ln + 1) (fun z => addK (kc (I.bn + 2 + z)) 1) q10).1 :=
    seqAll_res (fun z q hq => ⟨rfl, by
      have := linK_spec (k := 0) (k' := 1) (a := I.bn + 2 + z) (b := I.bn + 2 + z) hq
      rw [zero_mul, add_zero] at this; exact this⟩) _ q10 o11.1
  generalize (forN (I.ln + 1) (fun z => addK (kc (I.bn + 2 + z)) 1) q10).1 = qs at hF H
  rcases qs with _ | ⟨⟨qt, qn⟩, rest⟩
  · exact absurd hF (by simp)
  have hF' := hF
  rw [List.range_succ_eq_map] at hF'
  obtain ⟨⟨hqt, -⟩, -⟩ := List.forall₂_cons.mp hF'
  simp only at hqt; subst hqt
  obtain ⟨q12, o12, H⟩ := ok_bind H
  obtain ⟨q13, o13, H⟩ := ok_bind H
  obtain ⟨q14, o14, H⟩ := ok_bind H
  have hK : ∀ x ∈ rest, x.ty = .K := forall₂_right (List.forall₂_cons.mp hF').2
  have pc := prodChain_spec hZ rest qn q11 hK o12.1
  have e3 := mulAddK_spec (a := I.hd) (b := I.hd) (d := I.hd) o3.1
  have a4 := assert0K_spec (a := q2.k) (g := I.flag) o4.2
  have e5 := linK_spec (k := 0) (k' := 1) (a := I.hd) (b := I.hd) o5.1
  have e6 := mulAddK_spec (a := q4.k) (b := I.flag) (d := zn) o6.1
  have a8 := assert0K_spec (a := I.bn + 2 + I.ln + 1) (g := I.flag) o8.2
  have e9 := mulAddK_spec (a := I.bn + 2 + I.ln) (b := I.bn + 2 + I.ln + 2) (d := zn) o9.1
  have a10 := assert0K_spec (a := q8.k) (g := I.flag) o10.2
  have a13 := ok_assert0 pc.1 o13
  have hmap := map_of_forall₂ (g := fun x : Cell => M.k x.n)
    (f := fun z => M.k (I.bn + 2 + z) + 1) (hF.imp fun _ _ h => h.2)
  refine ⟨fun l hl => ?_, fun l hl => ?_, ?_, fun h0 l hl => ?_, ?_, ?_, ?_, fun l hl => ?_⟩
  · obtain ⟨q, hq⟩ := ok_forN o1 l hl
    exact ok_assertEq hq hg
  · obtain ⟨q, hq⟩ := ok_forN o2 l hl
    exact ok_assertEq hq hg
  · rw [hg, one_mul, e3] at a4; exact a4
  · obtain ⟨q, hq⟩ := ok_forN o7 l hl
    have := assert0K_spec (a := I.hd + 5 + l) (g := q5.k) hq.2
    rwa [e6, e5, h0, hg, hZ, zero_mul, zero_add, add_zero, zero_add, one_mul, one_mul] at this
  · rwa [hg, one_mul] at a8
  · rwa [hg, one_mul, e9, hZ, add_zero] at a10
  · rw [hg, one_mul, pc.2, ← List.prod_cons] at a13
    rw [← hmap]; exact a13
  · obtain ⟨q, hq⟩ := ok_forN o14 l hl
    exact ok_sel hq hg

end Lvm.QSig

end ScopeLvmQSigHdr

section ScopeLvmQTypedSWire
-- New for lvm2 (roll 8 = B1, B1-IX-S): the typed V_S's start-up. `Φ_Q`'s class check on the fast entries
-- (`K.FLF`, `LvmWiringKD`), equal to `PhiCache.okB`, and `deriveTerms`' value on the fast entries.

/-!
# The class check on the fast entries

`K.FL.rowEnts` recomputes `Block.tw` (a sum over the template) at every entry; `K.FLF` caches it per block. Here:

* **`flf_srcEnts`**: `FLF`'s entries are `FL`'s, at every row and iteration (no hypothesis);
* **`checkTermsF_eq`**: `K.checkTermsF = K.checkTerms` (both are `K.checkTermsG` on equal entry functions);
* **`PhiCache.okBF`**, **`okBF_eq`**: `PhiCache.okB` with `checkTermsF`; it *is* `okB`, so the guard's check
  gives `PhiQC_eq`'s `hc` unchanged;
* **`deriveTerms_eq`**: `K.deriveTerms` (on `FLF`'s entries) is `K.deriveTermsG` on `FL`'s, the original algorithm.
-/

set_option autoImplicit false

namespace Lvm.Typed

open Lvm.Loop

namespace K

theorem sw_getD_map {α : Type} [Inhabited α] (a : Array α) (f : α → ℕ) (hf : f default = 0) (b : ℕ) :
    (a.map f).getD b 0 = f (a.getD b default) := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases a[b]? with
  | none => exact hf.symm
  | some x => rfl

theorem sw_tw_default (τ : Ty) : (default : Block).tw τ = 0 := rfl

theorem bsRec_eq (a : Array (ℕ × ℕ × ℕ)) (n : ℕ) : ∀ (g lo hi : ℕ), FL.bsRec a n lo hi g = fl_bsLoop a n lo hi g
  | 0, lo, hi => by rw [fl_bsLoop_eq]; simp [FL.bsRec]
  | g + 1, lo, hi => by
    rw [fl_bsLoop_eq]
    unfold FL.bsRec
    by_cases h : lo < hi
    · simp only [h, true_and, Nat.zero_lt_succ, ite_true, Nat.add_sub_cancel, bsRec_eq a n g]
    · simp [h]

theorem ownerF_eq (F : FL) : F.ownerF = F.owner := by
  funext τ n
  rw [fl_owner_bs]
  exact bsRec_eq _ n _ 0 _

theorem wordKF_eq (F : FL) : F.wordKF = F.wordK := by
  funext n
  unfold FL.wordKF FL.wordK
  rw [ownerF_eq]

theorem wordE3_eq (F : FL) (n : ℕ) : F.wordE3 n = (F.wordE n 0, F.wordE n 1, F.wordE n 2) := by
  unfold FL.wordE3 FL.wordE
  rw [ownerF_eq, wordKF_eq]
  cases F.owner .E n with
  | none => rfl
  | some b =>
    dsimp only
    generalize ((F.srcEA.getD b #[]).getD ((n - (F.bl.getD b default).stE) % (F.bl.getD b default).twE) default) = cs
    cases cs <;> rfl

theorem cellEntsF_eq (F : FL) : F.cellEntsF = F.cellEnts := by
  funext τ n w
  cases τ with
  | K => simp only [FL.cellEntsF, FL.cellEnts, wordKF_eq]
  | E => simp only [FL.cellEntsF, FL.cellEnts, wordE3_eq]

/-- **`FLF`'s entries are `FL`'s.** -/
theorem flf_rowEnts (Q : Program) (lay : Lay) (b t jf : ℕ) :
    (FLF.ofLay Q lay).rowEnts b t jf = (FL.ofLay Q lay).rowEnts b t jf := by
  have hK : (FLF.ofLay Q lay).twK.getD b 0 = ((FL.ofLay Q lay).qb.getD b default).tw .K :=
    sw_getD_map _ _ (sw_tw_default .K) b
  have hE : (FLF.ofLay Q lay).twE.getD b 0 = ((FL.ofLay Q lay).qb.getD b default).tw .E :=
    sw_getD_map _ _ (sw_tw_default .E) b
  unfold FLF.rowEnts FL.rowEnts
  rw [hK, hE]
  simp only [cellEntsF_eq]
  rfl

theorem flf_srcEnts (Q : Program) (lay : Lay) : (FLF.ofLay Q lay).srcEnts = (FL.ofLay Q lay).srcEnts := by
  funext s jf
  cases s with
  | row b t => exact flf_rowEnts Q lay b t jf
  | aux k r =>
    show (FLF.ofLay Q lay).auxEnts k r jf = (FL.ofLay Q lay).auxEnts k r jf
    unfold FLF.auxEnts FL.auxEnts
    simp only [cellEntsF_eq]
    rfl

end K

end Lvm.Typed

end ScopeLvmQTypedSWire
