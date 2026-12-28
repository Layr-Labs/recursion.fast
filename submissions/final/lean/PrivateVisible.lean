import PrivateStart
namespace Packed674.Columns14.Input
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Machine RowFold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 10000

def Guarded (l : Fin 3) (p : Array FE2) := ∃ high : Proof,
  highBlock high (if l = 2 then 1552 else 0) = true ∧
  p = Array.ofFn fun i : Fin (highCount l) => readE high (16*i.val)

theorem Guarded.degree {l : Fin 3} {p : Array FE2} (g : Guarded l p) (lo : Nat → E2) :
    4 < (polynomial l lo (highE p)).natDegree ∧
      (polynomial l lo (highE p)).natDegree ≤ Recovery.degree l := by
  refine ⟨?_,Nat.le_of_lt_succ ((degree_bound l _ _).trans_le
    (show supplied l ≤ Recovery.degree l + 1 by fin_cases l <;> decide))⟩
  obtain ⟨high,hb,rfl⟩ := g
  let start := highCount l - 4
  rw [show (if l = 2 then 1552 else 0) = 16*start by unfold start; fin_cases l <;> decide] at hb
  obtain ⟨j,hj,nz⟩ := List.any_eq_true.mp hb
  have hj := List.mem_range.mp hj
  have nz := of_decide_eq_true nz
  have bounds : 4 ≤ highCount l ∧ 4 < lowCount l + start ∧ supplied l ≤ 2^64 := by
    unfold start; fin_cases l <;> decide
  have lt : start+j < highCount l := by unfold start; omega
  rw [polynomial_eq]
  refine lt_of_lt_of_le (show 4 < lowCount l + (start+j) by omega)
    (message_lower _ _ _ bounds.2.2 (by unfold supplied; omega) ?_)

  rw [messageInput,ite_eq_right (by omega),Nat.add_sub_cancel_left,highE,
    getElem!_pos _ _ (by rw [Array.size_ofFn]; exact lt),Array.getElem_ofFn]
  rw [show 16*(start+j) = 16*start + 16*j by omega]
  exact fun eq => nz (FE2.toE2_injective (eq.trans FE2.toE2_zero.symm))
end
end Packed674.Columns14.Input
/-! ## Hidden -/

section
namespace Packed674.Columns14.SharedChain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Layer
open Machine.Chain (piece queryAt queryAt_mem samplesAt seedFeed drawsAt seedBuffer)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
open Lvm.Replay Lvm6.V Lvm6.Subfield32.Snd Lvm6.Subfield32.Fast
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.EndToEnd.Front Adaptive PackedTable Table BEEP.Grid
open Packed674.Wire
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
variable {L t : Log} {π front v : Proof} {u : Assignment JointDomain.keys}
    {c w : Cursor} {initial : Digest × Array Packed674.Sample} {j : Fin L.length}
    {last : NS} {r : Compact.Result × Internal.Extra} {e : Execution} {eq : Equation}
variable {pi : Proof}
open Basis

def pick (k : Fin 3) (L : Log) (j : Fin L.length) (seed : Digest × Array Packed674.Sample)
    (u : Assignment JointDomain.keys) :=
  JointDomain.Seed.select (JointDomain.coordinates (Table.complete L u) k) (JointDomain.Seed.rowsBefore L k (j.val+1) seed.1) seed.2.toList


structure Guards (e : Execution) : Prop where
  high₀ : Input.Guarded 0 e.first.tail
  high₁ : Input.Guarded 1 e.middle.tail
  high₂ : Input.Guarded 2 e.poly

theorem Start.guards {vk stmt : Digest} {token : ByteArray} (h : Start vk stmt token L v π front c w initial last r eq e) :
    Guards e := by
  obtain ⟨_,_,_,_,_,_,first,middle,final⟩ := h.run.stages
  obtain ⟨_,_,high,_,_,_,_,_,_,guarded,poly,_⟩ := final.fold
  exact ⟨⟨_,first.guarded,rfl⟩,⟨_,middle.guarded,rfl⟩,⟨high,guarded,poly⟩⟩

def Roots.visible (h : Roots L initial e) (g : Guards e) :
    ∀ k, JointDomain.Visibility L k := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i)))
  · refine ⟨L.take (h.j₀.val+1),initial.1,e.first.block,
      fun u => Input.polynomial 0 (interleaved 1 (pick 1 L h.j₁ e.a.1 u)) (highE e.first.tail),
      rfl,fun _ => g.high₀.degree _,?_⟩
    intro u v eq
    unfold pick
    rw [eq 1 (by decide)]
  · refine ⟨L.take (h.j₁.val+1),e.a.1.1,e.middle.block,
      fun u => Input.polynomial 1 (interleaved 2 (pick 2 L h.j₂ e.b.1 u)) (highE e.middle.tail),
      rfl,fun _ => g.high₁.degree _,?_⟩
    intro u v eq
    unfold pick
    rw [eq 2 (by decide)]
  · exact ⟨L.take (h.j₂.val+1),e.b.1.1,e.last,fun _ => Input.polynomial 2 0 (highE e.poly),
      rfl,fun _ => g.high₂.degree _,fun _ _ _ => rfl⟩
attribute [local irreducible] JointDomain.keys JointDomain.coordinates Table.complete JointDomain.HiddenOK Input.polynomial
theorem Roots.unhide (h : Roots L initial e) (bytes : Guards e)
    (vis : ∀ k, (h.visible bytes k).visible u) :
    JointDomain.HiddenOK 0 (L.take (h.j₀.val+1)) L initial.1 (Table.complete L u) e.first.block
      (full (Input.shift 0) (interleaved 1 (pick 1 L h.j₁ e.a.1 u)) e.first.tail) ∧
    JointDomain.HiddenOK 1 (L.take (h.j₁.val+1)) L e.a.1.1 (Table.complete L u) e.middle.block
      (full (Input.shift 1) (interleaved 2 (pick 2 L h.j₂ e.b.1 u)) e.middle.tail) ∧
    JointDomain.HiddenOK 2 (L.take (h.j₂.val+1)) L e.b.1.1 (Table.complete L u) e.last
      (terminalPoly (terminalPad e.poly 101)) := by
  constructor
  · rw [← Input.polynomial_early 0 (by decide) (interleaved 1 (pick 1 L h.j₁ e.a.1 u)) e.first.tail]
    exact vis 0
  constructor
  · rw [← Input.polynomial_early 1 (by decide) (interleaved 2 (pick 2 L h.j₂ e.b.1 u)) e.middle.tail]
    exact vis 1
  · rw [← Input.polynomial_last 0 e.poly]
    exact vis 2
end
end Packed674.Columns14.SharedChain

end
