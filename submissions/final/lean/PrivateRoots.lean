import PrivateSwitch
import PrivateGood

/-! ## FrontFinish -/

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
open Finset
def startWeight (r : Compact.Result × Internal.Extra) (front : Proof) (eq : Equation) :=
  initialWeight (Internal.frontClaim r front) eq.lambda.toE2
def startState (r : Compact.Result × Internal.Extra) (front : Proof) (eq : Equation) (e : Execution)
    (initial : Digest × Array Packed674.Sample) :=
  Reader.start initial (Internal.frontClaim r front).v e.answers eq.lambda

theorem Start.first_query (h : Start vk stmt token L v π front c w initial last r eq e) :
    let q := (groupSeg e.u e.v).query
    q.size = 88 ∧ e.u.st = last.st ∧ q.extract 32 80 = e.answers := by
  obtain ⟨_,_,sz,hu⟩ := take_ok h.run.answers
  have clear : last.buf = .empty := by simpa [ByteArray.isEmpty] using h.empty
  have pending : e.u.pending = e.answers := by rw [hu]; simp [clear]
  have size : (digestBytes e.u.st).size = 32 := e.u.st.size_toArray
  have bound := (group_ok h.run.mix).1
  refine ⟨?_,by rw [hu],?_⟩
  · simp only [groupSeg,ByteArray.size_append,pending,sz,size,ByteArray.size_extract]
    omega
  · rw [groupSeg,ByteArray.extract_append_right_exact _ _ _ _ size.le,size,pending]
    change (e.answers ++ _).extract 0 48 = _
    rw [ByteArray.extract_append_left_exact _ _ _ _ sz.ge,← sz,ByteArray.extract_zero_size]

attribute [local irreducible] Table.complete JointDomain.coordinates JointDomain.Seed.select recover extend extract
  Transcript.firstLoss firstBatch initialWeight
theorem firstMix_eq {cl : FClaim} {q v : ByteArray} {pre : Log} {T : Tup E2 4}
    (data : FrontData vk t 152 cl) (msg : JointDomain.Replay.messageAt 0 (JointDomain.coordinates u 0) pre t = T)
    (payload : q.extract 32 80 = v) :
    ((JointDomain.Replay.route vk).mix u (JointDomain.primary u) 0 pre q t).val = Test.fields 4 (Transcript.firstLoss T cl v) (Transcript.firstPrice _ _ _) := by
  subst T v
  have ex : ∃ a, FrontData vk t 152 a := ⟨cl,data⟩
  have eq := ex.choose_spec.unique data le_rfl
  change (JointDomain.Replay.firstMix vk u pre q t).val = _
  rw [JointDomain.Replay.firstMix,dite_eq_left ex]
  subst cl
  rfl

theorem Start.first_clear (h : Start vk stmt token L v π front c w initial last r eq e)
    (entry : TrialRoot (tree 0) L initial.1 j) (sel : JointDomain.Selected (JointDomain.Replay.route vk).events L u) :
    let T := JointDomain.Seed.select (JointDomain.coordinates (Table.complete L u) 0) (JointDomain.Seed.rowsBefore L 0 (j.val+1) initial.1) initial.2.toList
    (fun _ => eq.lambda.toE2) ∉ Transcript.firstLoss T (Internal.frontClaim r front) e.answers := by
  intro T
  obtain ⟨size,st,payload⟩ := h.first_query
  have start : At L v 152 e.u.st := st.symm ▸ h.stop
  obtain ⟨t,hist,tr⟩ := start.trail_for (by decide) h.ver
    (e.u.pending ++ e.u.pi.extract e.u.k (e.u.k+8)) (by
      change (groupSeg e.u e.v).query.size ≤ queryCap
      rw [size]; decide)
  change History L (groupSeg e.u e.v).query t at hist
  have fd : FrontData vk t 152 (Internal.frontClaim r front) :=
    ⟨L,v,π,front,e.u.st,w,last,r,stmt,tr,h.view,h.key,⟨_,hist⟩,h.clean,h.before,h.buf,h.stop,h.drive,h.cap,rfl⟩
  refine assigned_group (vk := vk) (l := 0) h.run.mix h.clean (sel.1 (JointDomain.primary _)) hist tr.len
    (by rw [size]; decide) _ (Transcript.firstPrice _ _ _) ?_
  intro pre tail he hp
  have samples := tr.seed_samples h.clean h.view (by decide) h.seed h.before h.buf
  have msg := tr.messageAt h.clean (by decide) h.seed h.before he hp entry rfl
    (JointDomain.coordinates (Table.complete L u) 0) samples
  exact firstMix_eq fd msg payload

theorem Start.finish (h : Start vk stmt token L v π front c w initial last r eq e)
    (entry : TrialRoot (tree 0) L initial.1 j) (sel : JointDomain.Selected (JointDomain.Replay.route vk).events L u)
    {T : (Fin 4 → Bool) → Polynomial E2}
    (chosen : JointDomain.Seed.select (JointDomain.coordinates (Table.complete L u) 0) (JointDomain.Seed.rowsBefore L 0 (j.val+1) initial.1)
      initial.2.toList = T)
    (value : startWeight r front eq T = (startState r front eq e initial).target.toE2) :
    Packed674.Shared.PrivateGrid.good (Internal.headerView front) (recover (extend (extract T))) ∧
      stmt = Lvm.KSponge.stDigest (Unified.Terminal.Placement.st (recover (extend (extract T))) 2501) := by
  refine h.good entry sel (by rw [chosen]) ?_
  have clear := h.first_clear entry sel
  dsimp only at clear
  rw [chosen,Transcript.firstLoss] at clear
  split at clear
  next ok => exact ok
  next bad =>
    apply False.elim
    apply clear
    refine mem_image.mpr ⟨eq.lambda.toE2,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    unfold startState Reader.start at value
    exact (value.trans (initialBatch _ _ _)).symm
end
end Packed674.Columns14.SharedChain

end
