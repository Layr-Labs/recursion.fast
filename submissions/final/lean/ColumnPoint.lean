import ColumnMask
import PackedBundle0212

namespace Packed674.Columns14
open LeanVM.Parameters Lvm Lvm.E2V Lvm6 Lvm6.V Finset
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192

/-- Challenges in interleaved order. Only the order of the coordinates
changes when the verifier evaluates a physical stack claim. -/
structure Point (F : Type) where
  limb : List F
  l0 : List F
  l12 : List F
  l3 : List F
  r07 : List F
  r812 : List F
  r1314 : List F
  sizes : limb.length = 2 ∧ l0.length = 1 ∧ l12.length = 2 ∧ l3.length = 1 ∧
    r07.length = 8 ∧ r812.length = 5 ∧ r1314.length = 2

namespace Point
variable {F : Type} (p : Point F)

def lanes := p.l0 ++ (p.l12 ++ p.l3)
def rows := p.r07 ++ (p.r812 ++ p.r1314)
def stack := p.limb ++ (p.r07 ++ (p.l0 ++ (p.r812 ++ (p.l12 ++ (p.r1314 ++ p.l3)))))

theorem length : p.stack.length = 21 := by
  obtain ⟨a,b,c,d,e,f,g⟩ := p.sizes
  simp [stack,a,b,c,d,e,f,g]

private theorem join [Field F] (u v : List F) (a b : Nat) (ha : a < 2^u.length) :
    eqAtF (u ++ v) (a+2^u.length*b) = eqAtF u a * eqAtF v b := by
  rw [eqAtF_append,eqAtF_mod u (a+_),Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,
    Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt ha,Nat.zero_add]

theorem factors [Field F] (i : Idx) (k : Fin 4) :
    eqAtF p.stack (layout (i,k)).val =
      eqAtF p.limb k * eqAtF p.lanes (i.val%16) * eqAtF p.rows (i.val/16) := by
  obtain ⟨a,b,c,d,e,f,g⟩ := p.sizes
  let l := i.val%16
  let r := i.val/16
  let t := r/256
  have laneSplit : l = l%2 + 2*(l/2%4 + 4*(l/8)) := by
    have := Nat.mod_add_div (l/2) 4
    rw [Nat.div_div_eq_div_mul] at this
    omega
  have rowSplit : r = r%256 + 256*(t%32 + 32*(t/32)) := by
    rw [Nat.mod_add_div]; exact (Nat.mod_add_div r 256).symm
  have addressSplit : addr l r k = k.val + 4*(r%256 + 256*(l%2 +
      2*(t%32 + 32*(l/2%4 + 4*(t/32 + 4*(l/8)))))) := by
    unfold addr tile
    dsimp [t]
    ring
  change eqAtF p.stack (addr l r k) = eqAtF p.limb k * eqAtF p.lanes l * eqAtF p.rows r
  rw [addressSplit,show eqAtF p.lanes l = _ from congrArg (eqAtF p.lanes) laneSplit,
      show eqAtF p.rows r = _ from congrArg (eqAtF p.rows) rowSplit]
  unfold stack lanes rows
  have j {u : List F} {n : Nat} (hu : 2^u.length = n) (v : List F) (x y : Nat)
      (hx : x < n) : eqAtF (u++v) (x+n*y) = eqAtF u x * eqAtF v y := by
    subst n; exact join u v x y hx
  have ar : 2^p.limb.length = 4 := by rw [a]; decide
  have br : 2^p.l0.length = 2 := by rw [b]; decide
  have cr : 2^p.l12.length = 4 := by rw [c]; decide
  have er : 2^p.r07.length = 256 := by rw [e]; decide
  have fr : 2^p.r812.length = 32 := by rw [f]; decide
  have gr : 2^p.r1314.length = 4 := by rw [g]; decide
  rw [j ar _ k _ k.isLt, j er _ (r%256) _ (by omega),j br _ (l%2) _ (by omega),
    j fr _ (t%32) _ (by omega),j cr _ (l/2%4) _ (by omega),j gr _ (t/32) _ (by
      have hi : i.val < 524288 := i.isLt
      unfold t r; omega), j br _ (l%2) _ (by omega),j cr _ (l/2%4) _ (by omega),
    j er _ (r%256) _ (by omega),j fr _ (t%32) _ (by omega)]
  ring

end Point

/-- The executable evaluator on a shuffled challenge point computes the
entire reindexed inner product in natural coefficient and limb order. -/
theorem interleaved_mle (c : FClaim) (hc : Ring.Claim.Mle 21 c.dec) (p : Point E2) :
    (physical c).dec.1 p.stack =
      ∑ x : Idx × Fin 4, place (fun j => c.dec.1 (boolPt 21 j)) (layout x).val *
        (eqAtF p.limb x.2 * eqAtF p.lanes (x.1.val%16) * eqAtF p.rows (x.1.val/16)) := by
  rw [physical_dec,eval_eq _ (Unified.Terminal.Grid.from_mle hc) _ p.length]
  refine Eq.trans (layout.sum_comp (fun i => place (fun j => c.dec.1 (boolPt 21 j)) i.val *
      eqPt (boolPt 21 i.val) p.stack)).symm ?_
  refine sum_congr rfl fun x _ => ?_
  rw [Ty.boolPt_eq_bitsF,C44.eqPt_bitsF',List.take_of_length_le p.length.le,p.factors]

end Packed674.Columns14
