import G3RSponge

set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 250000

namespace Lvm6.SP

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front (Doomed Stable)
open LeanVM.Protocol.KeccakGkr (RegionValid)
open Lvm Lvm.E2V Finset
open Lvm.ASM (εS)
open Lvm6.Node.T24 (placement24)
open scoped ENNReal

def spOf24 (q : Stack) (x : ℕ) : K := q (x + 6 * 2 ^ 19)

def yOf24 (q : Stack) (l x : ℕ) : K := q (x + 2 ^ 13 * (15 * 32 + l))

def mOf24 (q : Stack) (x l : ℕ) : K := q (17 * x + l + 14 * 2 ^ 18)

def xOf24 (q : Stack) (i l : ℕ) : K := q (i + 2 ^ 10 * (17 * 2 ^ 8 + l))

def LinkRel24 (q : Stack) : Prop :=
  Lvm.KG.SpongeLink 13 (contRowsP placement24) (spOf24 q) (fun i l ↦ yOf24 q l i)
    (Lvm.KG.ksMsg (Lvm.KG.ksSplitN 13 10) (mOf24 q) (xOf24 q))

def SGood24 (q : Stack) : Prop :=
  RegionValid 13 (spOf24 q) ∧ Lvm.KG.OutRel 13 25 (spOf24 q) (yOf24 q) ∧ LinkRel24 q

theorem contRows24_bounds : ∀ i ∈ contRowsP placement24, 1 ≤ i ∧ i < 2 ^ 13 :=
  contRowsP_bounds placement24 (by decide) (by decide) (by decide)

theorem contRows24_nodup : (contRowsP placement24).Nodup :=
  contRowsP_nodup placement24 (by decide) (by decide)

end Lvm6.SP
