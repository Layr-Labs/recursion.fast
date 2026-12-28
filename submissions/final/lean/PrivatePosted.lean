import PrivateRoots
import PrivatePost
namespace Packed674.Columns14.SharedChain
open RecursionFast Lvm Lvm6 Lvm6.Balanced Table Machine LeanVM.Parameters
theorem completed_points (L : Log) (u : Assignment JointDomain.keys) (k : Fin 3) :
    PointsOK (Table.complete L u) L k := by
  intro j z log
  exact (JointDomain.logged_coordinate (tree k) k (by fin_cases k <;> decide) L u j z log).symm
end Packed674.Columns14.SharedChain
/-! ## WeightRead -/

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
variable {vk stmt : Digest} {token : ByteArray} {L t : Log} {π front v : Proof} {u : Assignment JointDomain.keys}
    {c w : Cursor} {initial : Digest × Array Packed674.Sample} {j : Fin L.length}
    {last : NS} {r : Compact.Result × Internal.Extra} {e : Execution} {eq : Equation}
variable {n : Nat} {s : Digest} {q : ByteArray}
attribute [local irreducible] JointDomain.Replay.mixInput exactInput Table.complete JointDomain.coordinates
theorem Start.weight_at (h : Start vk stmt token L v π front c w initial last r eq e)
    (tr : Trail L v t n s) (hi : 153 ≤ n) (hist : History L q t) :
    (firstWeightAt vk) t = (startWeight r front eq,(startState r front eq e initial).target.toE2) :=
  first_weight h.key tr hi hist h.clean h.view h.before h.buf h.stop h.drive h.cap h.empty h.run h.history

theorem Start.middle_input (h : Start vk stmt token L v π front c w initial last r eq e)
    (tr : Trail L v t n s) (hi : 204 ≤ n) (hist : History L q t) (u : Assignment JointDomain.keys) :
    JointDomain.Replay.mixInput (Table.complete L u) 0 1 (firstWeightAt vk) t (groupSeg e.first.groupStart e.i).query =
      exactInput e.first (startWeight r front eq) := by
  obtain ⟨_,_,_,_,_,_,first,_⟩ := h.run.stages
  refine tr.mix_input hist h.clean h.ver h.view (k := 0) (l := 1) (o := 4056) (by decide) (by decide)
    schedule_fit.first h.history.first h.history.cs₀ first (by decide) (completed_points L u 0)
    (le_trans (by decide) hi) (le_trans (by decide) hi) h.history.left.group
    (le_trans (by decide) hi) h.history.left.beforeDraw ?_ ?_
  · exact tr.seed_samples h.clean h.view (by change 32 < n; omega) h.seed h.before h.buf
  · exact h.weight_at tr (by omega) hist

theorem Start.middle_at (h : Start vk stmt token L v π front c w initial last r eq e)
    (tr : Trail L v t n s) (hi : 205 ≤ n) (hist : History L q t) (u : Assignment JointDomain.keys) :
    JointDomain.Replay.middleWeightAt vk (Table.complete L u) t = (weight₁ e (startWeight r front eq),e.a.2.1.toE2) := by
  obtain ⟨_,_,_,_,ea,_,first,_⟩ := h.run.stages
  rw [ea]
  exact tr.next_weight hist h.clean first hi h.history.middle.state (h.middle_input tr (by omega) hist u)

theorem Start.last_input (h : Start vk stmt token L v π front c w initial last r eq e)
    (tr : Trail L v t n s) (hi : 256 ≤ n) (hist : History L q t) (u : Assignment JointDomain.keys) :
    JointDomain.Replay.mixInput (Table.complete L u) 1 2 (JointDomain.Replay.middleWeightAt vk (Table.complete L u)) t
      (groupSeg e.middle.groupStart e.j).query = exactInput e.middle (weight₁ e (startWeight r front eq)) := by
  obtain ⟨_,_,_,_,ea,_,first,middle,_⟩ := h.run.stages
  refine tr.mix_input hist h.clean h.ver h.view (k := 1) (l := 2) (o := 8928) (by decide) (by decide)
    schedule_fit.middle h.history.middle h.history.cs₁ middle (by decide) (completed_points L u 1)
    (le_trans (by decide) hi) (le_trans (by decide) hi) h.history.right.group
    (le_trans (by decide) hi) h.history.right.beforeDraw ?_ ?_
  · exact tr.after_seed (p := JointDomain.seedAt 1) h.clean (lt_of_lt_of_le (by decide) hi)
      first h.history.left.beforeDraw h.history.left.draw
  · have hw := h.middle_at tr (by omega) hist u
    rw [ea] at hw
    exact hw

theorem Start.last_at (h : Start vk stmt token L v π front c w initial last r eq e)
    (tr : Trail L v t n s) (hi : 257 ≤ n) (hist : History L q t) (u : Assignment JointDomain.keys) :
    JointDomain.Replay.lastWeightAt vk (Table.complete L u) t = (weight₂ e (startWeight r front eq),e.b.2.1.toE2) := by
  obtain ⟨_,_,_,_,_,eb,_,middle,_⟩ := h.run.stages
  rw [eb]
  exact tr.next_weight hist h.clean middle hi h.history.last.state (h.last_input tr (by omega) hist u)
end
end Packed674.Columns14.SharedChain

end

/-! ## Posted -/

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
variable {vk stmt : Digest} {token : ByteArray} {L t : Log} {π front v : Proof} {u : Assignment JointDomain.keys}
    {c w : Cursor} {initial : Digest × Array Packed674.Sample} {j : Fin L.length}
    {last : NS} {r : Compact.Result × Internal.Extra} {e : Execution} {eq : Equation}
attribute [local irreducible] Table.complete JointDomain.coordinates startWeight weight₁ weight₂

theorem Start.posts (h : Start vk stmt token L v π front c w initial last r eq e)
    (roots : Roots L initial e) (u : Assignment JointDomain.keys) :
    let a := Table.complete L u
    let W := startWeight r front eq
    JointDomain.Posted (JointDomain.Replay.route vk) a L roots.j₀ 0 (Reader.state (startState r front eq e initial)) e.first.block W ∧
    JointDomain.Posted (JointDomain.Replay.route vk) a L roots.j₁ 1 e.a e.middle.block (weight₁ e W) ∧
    JointDomain.Posted (JointDomain.Replay.route vk) a L roots.j₂ 2 e.b e.last (weight₂ e W) := by
  intro A W
  obtain ⟨a,b,m,n,ea,eb,first,middle,final⟩ := h.run.stages
  have hv := h.size
  obtain ⟨_,_,f₀,_⟩ := first.link
  obtain ⟨_,_,f₁,_⟩ := middle.link
  obtain ⟨_,_,_,_,_,f₂,_⟩ := final.fold
  obtain ⟨⟨_,s₁,pin₁⟩,⟨_,s₂,pin₂⟩⟩ := h.run.seeds
  have m₁ := roots.middle
  have m₂ := roots.last
  rw [ea] at s₁ m₁
  rw [eb] at s₂ m₂
  constructor
  · refine post_layer (k := 0) (st := Reader.state (startState r front eq e initial)) (cur := e.v) (b := e.first.block) h.clean h.ver hv h.seed first.seedQuery h.before h.history.first.state
      (by simp [h.history.first.pending]) f₀ roots.first (firstWeightAt vk) W (fun _ => rfl) ?_ ?_
    · intro t tr
      exact tr.seed_samples h.clean h.view (by decide) h.seed h.before h.buf
    · intro t tr hist
      exact h.weight_at tr le_rfl hist
  constructor
  · rw [ea]
    refine post_layer (k := 1) (st := Reader.state a) (cur := e.i) (b := e.middle.block) h.clean h.ver hv s₁ pin₁ h.history.left.beforeDraw h.history.middle.state
      (by simp [h.history.middle.pending]) f₁ m₁ (JointDomain.Replay.middleWeightAt vk A) (weight₁ e W) (fun _ => rfl) ?_ ?_
    · intro t tr
      exact tr.after_seed (p := JointDomain.seedAt 1) h.clean (by decide) first
        h.history.left.beforeDraw h.history.left.draw
    · intro t tr hist
      have hw := h.middle_at tr le_rfl hist u
      rw [ea] at hw
      exact hw
  · rw [eb]
    refine post_layer (k := 2) (st := Reader.state b) (cur := e.j) (b := e.last) h.clean h.ver hv s₂ pin₂ h.history.right.beforeDraw h.history.last.state
      (by simp [h.history.last.pending]) f₂ m₂ (JointDomain.Replay.lastWeightAt vk A) (weight₂ e W) (fun _ => rfl) ?_ ?_
    · intro t tr
      exact tr.after_seed (p := JointDomain.seedAt 2) h.clean (by decide) middle
        h.history.right.beforeDraw h.history.right.draw
    · intro t tr hist
      have hw := h.last_at tr le_rfl hist u
      rw [eb] at hw
      exact hw
end
end Packed674.Columns14.SharedChain

end
