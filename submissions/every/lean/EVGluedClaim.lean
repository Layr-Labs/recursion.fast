import EVContinue

set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 24000
namespace Lvm6.Node2.EV.Row
open Lvm6.Node.Dep Lvm6.QC Lvm6.QC.PQ2 Lvm6.QC.L1PQ2
open LeanVM.Parameters LeanVM.Protocol.Compile
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK
open Lvm6.Node2.EV.OpenSlots
variable {c : Ctx} {M : Mem}

def shaped (k : C1) : Prop := k.1.length = 4 ∧ k.2.1.xi.length = 80 ∧
  k.2.1.alpha.length = 80 ∧ ∀ x ∈ k.2.1.xi, isKC2 x

theorem zeroShape (I : Inp) (B : ℕ) (gate : Cell) :
    HsA c M (levCall I B 0 gate) fun l => l.1.length = 5 := by
  unfold levCall levelGenW
  simp only [roundsGen_eq,reduceRoundBind]
  refine nextStep fun _ => nextStep fun _ => hsA_pure ?_
  simp only [roundsCells,List.length_map,List.length_range]
  rfl

theorem oneShape (a B : ℕ) (gate : Cell) :
    HsA c M (levCall1PQ2 B a gate) shaped := by
  unfold levCall1PQ2
  simp only [roundsGen_eq,reduceRoundBind]
  refine nextStep fun _ => nextStep fun _ => hsA_pure ?_
  simp only [shaped,roundsCells,List.length_map,List.length_range,true_and]
  intro x hx
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
  exact PQ2.isK_ansAt _ _

def sampleCells (k : C1) : PQ2SmpC := ⟨k.2.1.xi,k.2.1.alpha,k.2.1.v⟩
def samples (v : U1) : PQ2Smp :=
  ⟨List.ofFn fun j : Fin 80 => v.2.s ⟨2 * j.1,by omega⟩,
   List.ofFn fun j : Fin 80 => v.2.s ⟨2 * j.1 + 1,by omega⟩,v.2.v⟩

theorem listRepr (t : List C2) (ht : t.length = 80) (f : Fin 80 → E2)
    (h : ∀ j : Fin 80, ev2 M (t.getD j default) = f j) : t.map (ev2 M) = List.ofFn f := by
  apply List.ext_getElem
  · simp [ht]
  · intro i hi hj
    have hl : i < t.length := by simpa using hi
    have he := h ⟨i,by omega⟩
    rw [List.getElem_map,List.getElem_ofFn]
    simpa only [List.getD_eq_getElem _ _ hl] using he

theorem sampleRep (k : C1) (v : U1) (hk : shaped k) (hv : repOne M k v) :
    PQ2SmpRep M (sampleCells k) (samples v) :=
  ⟨listRepr _ hk.2.1 _ hv.2.2.1, listRepr _ hk.2.2.1 _ hv.2.2.2.1, hv.2.2.2.2.1⟩

noncomputable def claim0 (σ : E2) (u : U0) :=
  Whir.gluedC (Whir.foldsC 5 u.1 σ) u.2.y u.2.lam u.2.c
noncomputable def claim1 (σ : E2) (u : U0) (v : U1) :=
  Whir.PQ.gluedC0 (Whir.foldsC 4 v.1 (claim0 σ u)) v.2.lam v.2.c

theorem cell0 (l : C0) (u : U0) (hl : l.1.length = 5) (hu : repZero M l u)
    (σ : E2) (s : C2) (hs : ev2 M s = σ) :
    HsA c M (claimGlueG s l.1 l.2.1) fun r => ev2 M r = claim0 σ u := by
  have hn : u.1.length = 5 := hu.1.1.length_eq.symm.trans hl
  refine hsA_mono (claimGlueHar c M s l.1 u.1 l.2.1 u.2 hu.1.1 hu.1.2) fun r h => ?_
  rw [h,hn,hs]
  rfl

theorem cell1 (k : C1) (u : U0) (v : U1) (hk : shaped k) (hv : repOne M k v)
    (σ : E2) (r : C2) (hr : ev2 M r = claim0 σ u) :
    HsA c M (PQ2.claimGlueNoOodG r k.1 k.2.1.lam k.2.1.c) fun s => ev2 M s = claim1 σ u v := by
  have hn : v.1.length = 4 := hv.1.length_eq.symm.trans hk.1
  refine hsA_mono (PQ2.claimGlueNoOodHar r k.1 v.1 k.2.1.lam v.2.lam k.2.1.c v.2.c
    hv.1 hv.2.2.2.2.2.2.1 hv.2.2.2.2.2.2.2) fun s h => ?_
  rw [h,hn,hr]
  rfl
end Lvm6.Node2.EV.Row
