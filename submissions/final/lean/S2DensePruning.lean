import PackedBundle0312
import S2SharedDomain
import S2Layer

/-! ## S2DensePruning: 2-layer (`Fin 2`, `Tup E2 5` = 32 lanes) adaptive dense pruning & 5-fold list bounds.
Bridges `S2SharedDomain.lists32` (`ListLimit32`, `N0 = 2^24, d0 = 6673, m0 = 40960, r0 = 16`,
`N1 = 2^21, d1 = 213, m1 = 1500, r1 = 15`, `bits = 77`) directly into `Lvm6.Balanced.stack_le`
at `m = 5` (32 lanes), with ZERO 3-layer `ShortLayer*` imports! -/
namespace Packed674.S2.DensePruning2L
open RecursionFast Lvm Lvm6 Lvm6.Whir Lvm6.Balanced Finset Polynomial
open LeanVM.Parameters LeanVM.Protocol.Whir.AffineCombiner
open Packed674.S2 Packed674.S2.JointDomain2L
open Lvm6.Balanced.Adaptive.DensePruning
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 8192

def domainSize2L : Fin 2 → Nat | 0 => 27262976 | 1 => 10485760
def degree2L : Fin 2 → Nat | 0 => 11182 | 1 => 354
def agreement2L : Fin 2 → Nat | 0 => 62000 | 1 => 3000
def repeatMargin2L : Fin 2 → Nat | 0 => 18 | 1 => 15
def listBits2L : Fin 2 → Nat | 0 => 77 | 1 => 77

def domainWord2L (z : Completion []) : (l : Fin 2) → Fin (domainSize2L l) → BitVec 64
  | 0, i => (words z).1 i
  | 1, i => (words z).2 i

private def bits5Val (u : Fin 5 → Bool) : Nat :=
  (if u 0 then 1 else 0) + (if u 1 then 2 else 0) + (if u 2 then 4 else 0) +
  (if u 3 then 8 else 0) + (if u 4 then 16 else 0)

private theorem bits5Val_lt (u : Fin 5 → Bool) : bits5Val u < 32 := by
  unfold bits5Val
  cases u 0 <;> cases u 1 <;> cases u 2 <;> cases u 3 <;> cases u 4 <;> decide

private theorem bits5Val_testBit_aux : ∀ (a0 a1 a2 a3 a4 : Bool) (b : Fin 5),
    ((if a0 then 1 else 0) + (if a1 then 2 else 0) + (if a2 then 4 else 0) +
     (if a3 then 8 else 0) + (if a4 then 16 else 0)).testBit b.val =
    ![a0, a1, a2, a3, a4] b := by decide

private theorem bits5Val_testBit (u : Fin 5 → Bool) (b : Fin 5) :
    (bits5Val u).testBit b.val = u b := by
  have h := bits5Val_testBit_aux (u 0) (u 1) (u 2) (u 3) (u 4) b
  unfold bits5Val
  rw [h]
  fin_cases b <;> rfl

private theorem nat_bits5Val (i : Fin 32) :
    bits5Val (fun b : Fin 5 => i.val.testBit b.val) = i.val := by
  fin_cases i <;> decide

/-- Exact equivalence between `Fin 32` lanes and `Fin 5 → Bool` hypercube coordinates (`f = 2^5 = 32`). -/
def laneIdx32 : (Fin 5 → Bool) ≃ Fin 32 where
  toFun u := ⟨bits5Val u, bits5Val_lt u⟩
  invFun i := fun b => i.val.testBit b.val
  left_inv u := funext (bits5Val_testBit u)
  right_inv i := Fin.ext (nat_bits5Val i)

def toVec32 (P : Tup E2 5) : Fin 32 → E2[X] := fun i => P (laneIdx32.symm i)
def ofVec32 (P : Fin 32 → E2[X]) : Tup E2 5 := fun u => P (laneIdx32 u)

theorem ofVec32_toVec32 (P : Tup E2 5) : ofVec32 (toVec32 P) = P := by
  funext u; simp [ofVec32, toVec32]

theorem toVec32_ofVec32 (P : Fin 32 → E2[X]) : toVec32 (ofVec32 P) = P := by
  funext i; simp [ofVec32, toVec32]

theorem toVec32_inj : Function.Injective toVec32 :=
  Function.LeftInverse.injective ofVec32_toVec32

private theorem filter_card_mono {α : Type*} {s : Finset α} {p q : α → Prop}
    {ip : DecidablePred p} {iq : DecidablePred q} (h : ∀ a ∈ s, p a → q a) :
    (@Finset.filter α p ip s).card ≤ (@Finset.filter α q iq s).card :=
  Finset.card_le_card fun a ha =>
    (@Finset.mem_filter α q iq s a).mpr
      ⟨((@Finset.mem_filter α p ip s a).mp ha).1,
       h a ((@Finset.mem_filter α p ip s a).mp ha).1 ((@Finset.mem_filter α p ip s a).mp ha).2⟩

private theorem tup5_list_bound_aux {n d m r b : Nat} {w : Fin n → BitVec 64}
    (hl : JointPrice2L.ListLimit32 embed64 w d m r b)
    (e : (Fin 5 → Bool) ≃ Fin 32)
    (rows : Fin 32 → Fin n → E2) (cands : Finset (Tup E2 5))
    (hgood : ∀ P ∈ cands, DegLE d P ∧
      m + r ≤ (univ.filter fun i : Fin n =>
        ∀ u : Fin 5 → Bool, (P u).eval (embed64 (w i)) = rows (e u) i).card) :
    cands.card ≤ 2 ^ b := by
  let toV : Tup E2 5 → (Fin 32 → E2[X]) := fun P i => P (e.symm i)
  have hinj : Function.Injective toV := fun P Q h => by
    funext u
    have := congrFun h (e u)
    simpa [toV] using this
  let f : Tup E2 5 ↪ (Fin 32 → E2[X]) := ⟨toV, hinj⟩
  have hle : (cands.map f).card ≤ 2 ^ b := by
    refine hl rows (cands.map f) fun Q hQ => ?_
    obtain ⟨P, hP, rfl⟩ := mem_map.mp hQ
    obtain ⟨hd, ha⟩ := hgood P hP
    refine ⟨fun k => hd (e.symm k), ha.trans (filter_card_mono fun i _ hi k => ?_)⟩
    have h2 := hi (e.symm k)
    change (P (e.symm k)).eval (embed64 (w i)) = rows k i
    exact h2.trans (congrArg (fun idx => rows idx i) (e.apply_symm_apply k))
  exact (card_map f).symm.trans_le hle

/-- 32-lane `Tup E2 5` candidate-list bound for both S2 layers directly from `S2SharedDomain.lists32`. -/
theorem tup5_list_bound {z : Completion []} (hz : z ∉ excluded) (l : Fin 2)
    (rows : Fin 32 → Fin (domainSize2L l) → E2)
    (cands : Finset (Tup E2 5))
    (hgood : ∀ P ∈ cands, DegLE (degree2L l) P ∧
      agreement2L l + repeatMargin2L l ≤
        (univ.filter fun i : Fin (domainSize2L l) =>
          ∀ u : Fin 5 → Bool, (P u).eval (embed64 (domainWord2L z l i)) =
            rows (laneIdx32 u) i).card) :
    cands.card ≤ 2 ^ (listBits2L l) := by
  obtain ⟨h0, h1⟩ := lists32 hz
  match l with
  | 0 => exact tup5_list_bound_aux h0 laneIdx32 rows cands hgood
  | 1 => exact tup5_list_bound_aux h1 laneIdx32 rows cands hgood

/-- Single-step fold false-positive bound for `m`-lane tuples (`m ∈ {0..4}`) directly via `Lvm6.Balanced.stack_le`. -/
theorem fold_step_false_le {m : ℕ} {J : Type}
    (pairs : Finset (((Fin m → Bool) → E2[X]) × ((Fin m → Bool) → E2[X])))
    (samples : J → Lvm6.Balanced.Sample E2 (Fin m → Bool))
    (L R : ((Fin m → Bool) → E2[X]) →ₗ[E2] E2) (c u v x y : E2)
    (bad : ∀ p ∈ pairs, ¬ (L p.1 + R p.2 = c ∧ ∀ j, Lvm6.Balanced.Valid (samples j) p)) :
    (univ.filter fun t : E2 × E2 => ∃ p ∈ pairs,
      ClaimHolds L R t.1 t.2 c u v x y (fun r => p.2 r + lin t.1 t.2 * p.1 r) ∧
      ∀ j, Lvm6.Balanced.After (samples j) p t).card ≤ pairs.card * (2 * 2^128) := by
  have h := Lvm6.Balanced.stack_le pairs samples L R c u v x y bad
  simpa only [card_E2] using h

theorem list_bits_eq (l : Fin 2) : listBits2L l = JointPrice2L.bits l := by
  fin_cases l <;> rfl

theorem degree_eq (l : Fin 2) : degree2L l = JointPrice2L.degree l := by
  fin_cases l <;> rfl

end
end Packed674.S2.DensePruning2L
