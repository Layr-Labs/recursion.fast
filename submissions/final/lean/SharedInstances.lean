-- Adapted from zkfriendly, recursion.fast PR 1183 at ad8a6853 (Apache-2.0).
-- Compact experiment using substituted columns and the original witness point.
import SharedWire

/-! Instantiation with the deployed Keccak and arithmetic families. -/
namespace Packed674.Shared
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (States)
open Lvm.E2V Lvm6.KPack Lvm6.KBB Lvm.ASM Lvm.E2T Lvm6.Ty Lvm.Typed Lvm.Loop
open Lvm (FE2 FK)
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section

variable {β : Type}
variable (Q : Program) (ly : Lay) (z : β → ℕ → FK) (r tau : List E2)

def gates : Family β :=
  fun q => eqCubeSumF (r++tau) xVars (zeroGE Q ly (z q))

theorem gate_family (hr : r.length = 15) (ht : tau.length = 5) :
    EqFamilyF (gates Q ly z r tau) (r++tau) 2 :=
  eqCubeSumF_eqFamily _ _ _ (by rw [List.length_append,hr,ht])
    _ (fun q => polyLEF_zeroGE Q ly (z q))

theorem gate_finish (hr : r.length = 15) (ht : tau.length = 5) (q : β) (x u : List E2)
    (hx : x.length = 15) (hu : u.length = 5) :
    suffix (gates Q ly z r tau) tau x q u =
      eqPtPoly tau u * zfinE (vals3 Q ly (z q) (x++u)) := by
  unfold suffix gates
  rw [eqCubeSumF_full _ _ _ (by rw [List.length_append,hx,hu])
    (by rw [List.length_append,hr,ht])]
  rfl

open Packed674.Compact.Matrix Lvm6.PhB
theorem wire_finish (es : List EntT) (fit : ∀ e ∈ es, e.x < 2^xVars)
    (z : β → ℕ → LeanVM.Parameters.K) (g : E2)
    (rx : List E2) (hrx : rx.length = xVars) (q : β)
    (x u : List E2) (hu : u.length = 6) (nz : (changePoint r (x++u)).1 ≠ 0) :
    tCubeSumF 6 (fun y => wireTerm es g rx r (z q) (x++y)) u =
      (changePoint r (x++u)).1 * wireMES es xVars g rx (changePoint r (x++u)).2 *
        mleYE (x++u) (embed (z q)) := by
  rw [tCubeSumF_full _ _ hu,wireTerm,weighted_eq es fit _ _ _ _ hrx nz]

theorem restrictPlain {f : Family β} {d e n m : ℕ} (h : PlainFamilyF f d n)
    (degree : d ≤ e) (len : m ≤ n) : PlainFamilyF f e m :=
  fun q p hp => let a := h q p (hp.trans_le len)
                ⟨a.1.mono degree,a.2⟩

abbrev BlockOut := E2 × List E2 × List E2 × E2

variable [Finite β] {C : List Ev → Set β}
variable (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ 1)
include hst hcard

/-- Fifteen cubic rounds and five quartic rounds for the first overlap. -/
def topSpec (T S : β → States) (w rzy rc : List E2) (hr : r.length = 15)
    (ht : tau.length = 5) (hy : rzy.length = 9) (init : E2) :
    Spec (block r 3 3 4 5 init 0)
      (Doomed C fun q => init = FPMitm (T q) (S q) 12 w rzy rc r [] ∧
        0 = gates Q ly z r tau q [])
      (fun (b : BlockOut) h => b.2.1.length = r.length ∧ b.2.2.1.length = 5 ∧
        Doomed C (fun q => b.2.2.2 = FXMitm (T q) (S q) 12 w rzy rc b.2.1 b.2.2.1 +
          b.1 * suffix (gates Q ly z r tau) tau b.2.1 q b.2.2.1) h) εS 0 0 := by
  have hf := gate_family Q ly z r tau hr ht
  refine blockSpec hst hcard init 0 (FPMitm_eqFamily T S 12 w rzy rc r hr)
    (takePrefix hf)
    (l := fun x q => FXMitm (T q) (S q) 12 w rzy rc x)
    (j := suffix (gates Q ly z r tau) tau)
    (fun x _ => restrictPlain (FXMitm_plainFamily T S 12 w rzy rc x) le_rfl (by decide))
    (fun x hx => restrictPlain (ordinarySuffix hf hx) (by decide) (by omega))
    ?_ (by decide) (by decide) (by decide) errG_c3 errG_c4B
  intro x hx q
  rw [FPMitm_full _ _ _ _ _ _ _ _ hr (hx.trans hr),FXMitm_nil _ _ _ _ _ _ _ hy]
  simp [suffix,eqPtPoly]

/-- Fifteen quadratic rounds and six cubic rounds for the second overlap. -/
def midSpec (es : List EntT) (z : β → ℕ → LeanVM.Parameters.K) (T : β → States) (w : List E2) (hr : r.length = 15)
    (g : E2) (rx : List E2) (init value : E2) :
    Spec (block r 2 2 3 6 init value)
      (Doomed C fun q => init = FPB (T q) 12 w r [] ∧
        value = eqCubeSumF r yVars (wireTerm es g rx r (z q)) [])
      (fun (b : BlockOut) h => b.2.1.length = r.length ∧ b.2.2.1.length = 6 ∧
        Doomed C (fun q => b.2.2.2 = FXB9 (T q) 12 w b.2.1 1 b.2.2.1 +
          b.1 * tCubeSumF 6 (fun y => wireTerm es g rx r (z q) (b.2.1++y)) b.2.2.1) h)
      εS 0 0 := by
  refine blockSpec hst hcard init value (FPB_eqFamily 12 w T r hr)
    (wire_prefix es g rx r z hr)
    (l := fun x q => FXB9 (T q) 12 w x 1)
    (j := fun x q => tCubeSumF 6 (fun y => wireTerm es g rx r (z q) (x++y)))
    (fun x _ => restrictPlain (FXB9_plainFamily 12 w T x 1) le_rfl (by decide))
    (fun x _ => restrictPlain (wire_suffix es g rx r z x) (by decide) le_rfl)
    ?_ (by decide) (by decide) (by decide) errG_c2 errG_c3
  intro x hx q
  rw [FPB_full _ _ _ _ _ hr (hx.trans hr),FXB9_nil,one_mul]
  exact ⟨rfl,wire_switch es g rx r (z q) x hr (hx.trans hr)⟩
end
end Packed674.Shared
