import MiddleCore
import OuterLanes
import ProjectedSwitch
namespace ProjectedMiddleRecovery.Machine
open RecursionFast Lvm.X Finset Quad.Tasks.Inner.Physical
open Lvm6.ProjectedCode Lvm6.Hybrid.Decoder.Walk.Accum
open ProjectedOuterRecovery.Lanes (whole)
open LeanVM.Parameters (E2)
open Control.Trials
open ProjectedMatrix.Puncture
open scoped Classical
noncomputable section
set_option maxHeartbeats 620000
set_option maxRecDepth 8192
attribute [local irreducible] Fintype.card Finset.univ
def basis:E2 ≃ (Fin 2→K) :=
  Lvm6.ProjectedSwitch.coords.trans (Equiv.piCongrRight fun _ => whole.toEquiv)
def prepared (r:R) (a:Lvm6.ProjectedSwitch.Middle) :=
  ∀ j x,whole (a j x)=r j (fun i => whole (x i))
def lanes {n:ℕ} (m:Fin 16→Fin n→E2) (l:Fin 32) (i:Fin n):K :=
  split basis m i l
theorem projected (r:R) (a:Lvm6.ProjectedSwitch.Middle) (h:prepared r a)
    (x:Lvm6.ProjectedSwitch.Message) (j:J) (l:Fin 32) :
    lanes (Lvm6.ProjectedSwitch.encoded a x) l j=r j (lanes x l):=by
  let z:=finProdFinEquiv.symm (show Fin (16 * 2) from l)
  have e:Lvm6.ProjectedSwitch.encoded a x z.1 j =
      extendOne a Lvm6.ProjectedSwitch.coords (x z.1) j :=
    congrFun (congrFun (Lvm6.ProjectedSwitch.linear_eq a) (x z.1)) j
  change whole (Lvm6.ProjectedSwitch.coords
    (Lvm6.ProjectedSwitch.encoded a x z.1 j) z.2)=_
  rw [e,extendOne,Equiv.apply_symm_apply,h]
  rfl
def unpack (M:Mem):Lvm6.ProjectedSwitch.Message :=
  combine basis (fun i l => Control.Solve.X M i.val l.val)
theorem unpacked {M:Mem} (x:Lvm6.ProjectedSwitch.Message) (h:Output (lanes x) M) :
    unpack M=x:=by
  have he:(fun (i:Fin 4096) (l:Fin 32) => Control.Solve.X M i.val l.val)
      = split basis x:=funext fun i => funext fun l => h l i
  unfold unpack
  rw [he]
  exact combine_split _ _
def ready (r:R) (S:Support) (hS:12096≤S.card)
    (y:Lvm6.ProjectedSwitch.Word) (M:Mem) :=
  Input 7 1728 4096 (table r S hS) (obs (lanes y) S hS) M
theorem decode (r:R) (a:Lvm6.ProjectedSwitch.Middle) (h:prepared r a)
    (hr:Scalar r 12905 3367 5171) (x:Lvm6.ProjectedSwitch.Message)
    (y:Lvm6.ProjectedSwitch.Word) (Ω S:Support) (hS:12909≤S.card)
    (hd:(S \ agree Ω y (Lvm6.ProjectedSwitch.encoded a x)).card≤4)
    (I:Array Word) (s:St) (hi:Inv s.M) (hs:2^34≤s.M.size)
    (hin:ready r S (le_trans (by decide:12096≤12909) hS) y s.M) :
    let M:=(semXIR I solveMiddle s).M
    Inv M∧Frame s.M M∧unpack M=x:=by
  have hh (j:J) (hj:j∈agree Ω y (Lvm6.ProjectedSwitch.encoded a x)) (l:Fin 32) :
      lanes y l j=r j (lanes x l):=by
    rw [← projected r a h]
    simp only [lanes,split,agrees hj]
  obtain ⟨hv,hf,ho⟩:=solve r hr S _ (le_trans (by decide:12096≤12909) hS) hd
    (lanes x) (lanes y) hh I s hi hs hin
  exact ⟨hv,hf,unpacked x ho⟩
end
end ProjectedMiddleRecovery.Machine
