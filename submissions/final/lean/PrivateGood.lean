import PrivateEvents
import PrivateStart
import PrivateLater
import PrivateBind
import PrivateCoverage
import ParentSignature
section
namespace Packed674.Columns14.SharedChain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Layer
open Lvm.Replay Lvm6.V Lvm6.Subfield32.Snd Lvm6.Subfield32.Fast
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open LeanVM.Protocol.EndToEnd.Front Adaptive PackedTable Table BEEP.Grid Packed674.Wire
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
variable {L : Log} {π front v : Proof} {u : Assignment JointDomain.keys}
    {c w : Cursor} {initial : Digest × Array Packed674.Sample} {j : Fin L.length}
    {last : NS} {r : Compact.Result × Internal.Extra} {e : Execution} {eq : Equation}
    {token : ByteArray} {vk stmt : Digest}
attribute [local irreducible] JointDomain.Replay.route Table.complete JointDomain.coordinates
  JointDomain.Seed.select recover extend extract Internal.checkedData Unified.Terminal.liveOk
theorem Start.good (h : Start vk stmt token L v π front c w initial last r eq e)
    (entry : TrialRoot (tree 0) L initial.1 j)
    (sel : JointDomain.Selected (JointDomain.Replay.route vk).events L u)
    {s : Stack} (hs : s = recover (extend (extract (JointDomain.Seed.select
      (JointDomain.coordinates (Table.complete L u) 0)
      (JointDomain.Seed.rowsBefore L 0 (j.val+1) initial.1) initial.2.toList))))
    (holds : (Internal.frontClaim r front).dec.Holds 21 s) :
    Packed674.Shared.PrivateGrid.good (Internal.headerView front) s ∧
      stmt = Lvm.KSponge.stDigest (Unified.Terminal.Placement.st s 2501) := by
  let i := JointDomain.primary (Table.complete L u)
  have low : IsLowB s := by rw [hs]; exact low_recovered _
  obtain ⟨t,hist,tr⟩ := h.before.trail h.ver
  rw [target,ite_eq_right (by decide)] at hist
  have prior := prior_of hist tr.len
  have fixed := grid_start h.key h.clean h.seed h.view h.before entry tr i hs low h.live h.matrix
  exact BEEP.Grid.privateOpened
    (f := JointDomain.issue (JointDomain.Replay.route vk).events (Table.complete L u) i)
    h.clean (sel.1 i) low h.live h.matrix h.trace
    (BEEP.TrialProof.seed_run h.seed.source.1 h.seed.source.2).2.2.2 prior fixed h.cap h.flag holds
end
end Packed674.Columns14.SharedChain
end
section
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
end
section
namespace Packed674.Columns14.SharedChain
open RecursionFast Lvm Lvm6 Lvm6.Balanced Table Machine LeanVM.Parameters
theorem completed_points (L : Log) (u : Assignment JointDomain.keys) (k : Fin 3) :
    PointsOK (Table.complete L u) L k := by
  intro j z log
  exact (JointDomain.logged_coordinate (tree k) k (by fin_cases k <;> decide) L u j z log).symm
end Packed674.Columns14.SharedChain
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
end
section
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
open scoped NNReal
variable {pi : Proof}
attribute [local irreducible] Table.complete JointDomain.coordinates JointDomain.Seed.select weight₁ weight₂
  terminalPoly BEEP.projected
theorem Start.last_equations (h : Start vk stmt token L v π front c w initial last r eq e) :
    JointDomain.Seed.Equations L 2 e.b e.last (weight₂ e (startWeight r front eq))
      (terminalPoly (terminalPad e.poly 101)) ∧ e.last.first.data.cs = e.b.1.2.toList := by
  obtain ⟨_,b,_,_,_,eb,_,_,final⟩ := h.run.stages
  obtain ⟨_,ss,high,_,_,fold,_,_,_,_,poly,checks⟩ := final.fold
  rw [eb]
  have target : BEEP.projected e.last (weight₂ e (startWeight r front eq))
      (terminalPoly (terminalPad e.poly 101)) = e.z.2.1.toE2 :=
    endpoint (cl := Internal.frontClaim r front) (r.2.combined_mle _ (r.1.mle (Internal.headerView front))) h.run h.check
  refine ⟨⟨fold.seen,fold.probes,?_,target.trans fold.claim.symm⟩,fold.input⟩
  rw [fold.output]
  refine terminal_passes (poly := terminalPad e.poly 101) (by rw [terminalPad,Array.size_ofFn]) (Array.all_eq_true.mpr ?_)
  intro p hp
  rw [Execution.poly,poly]
  exact checks _ (Array.getElem_mem hp)
theorem Start.recover_last (h : Start vk stmt token L v π front c w initial last r eq e)
    (roots : Roots L initial e) (bytes : Trial.Bytes L pi initial e)
    (safe : ¬Packed674.JointLate.Bad L) (size : L.length ≤ logCap)
    (cost : JointLedger.bindingCost JointBinding.privateRetro L < 1) (sel : JointDomain.Selected (JointDomain.Replay.route vk).events L u)
    (vis : ∀ k, (roots.visible h.guards k).visible u) :
    let T := pick 2 L roots.j₂ e.b.1 u
    weight₂ e (startWeight r front eq) T = e.b.2.1.toE2 ∧
      Input.TrialLayerFacts pi L 2 e.last e.poly (terminalPoly (terminalPad e.poly 101)) T := by
  obtain ⟨_,b,_,_,_,eb,_,_,final⟩ := h.run.stages
  obtain ⟨t,dh,poly⟩ := final_draw_history h.view final h.history.last h.ver
  obtain ⟨_,auth⟩ := final.auth
  rw [← show e.b.1 = b.next from congrArg Prod.fst eb] at auth
  obtain ⟨_,seed,_⟩ := h.run.seeds.2
  obtain ⟨equations,cs⟩ := h.last_equations
  have post := (h.posts roots u).2.2
  have result := dh.recover (k := 2) (st := e.b) (b := e.last) h.clean safe size cost sel seed
    h.history.right.beforeDraw post h.history.cs₂ (terminalPoly (terminalPad e.poly 101))
    (fun _ _ _ _ => by
      change terminalPoly (terminalPad (drawTerminal t) 101) = _
      rw [poly]; rfl)
    auth (fun ne => False.elim (ne rfl))
    (fun _ z => eval132_spec z _ (by rw [terminalPad,Array.size_ofFn])) equations
    bytes.root₂ bytes.high₂ 0 (Input.polynomial_last _ _) (roots.unhide h.guards vis).2.2
  unfold selectedMessage at result
  rw [cs] at result
  exact result
end
end Packed674.Columns14.SharedChain
end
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
open scoped NNReal
variable {pi : Proof} {k l : Fin 3} {st z : Reader.PartialOpening} {i d p b : Cursor}
  {f : Early} {W : Weight} {idx : Fin L.length}
attribute [local irreducible] Table.complete JointDomain.coordinates JointDomain.Seed.select full interleaved BEEP.projected
  switchEvent JointDomain.Replay.mixInput exactInput
theorem recover_early (clean : ¬FullBad L) (ver : (piece v (span 1)).data.getD 7 0 = 3)
    (safe : ¬Packed674.JointLate.Bad L) (size : L.length ≤ logCap)
    (cost : JointLedger.bindingCost JointBinding.privateRetro L < 1) (sel : JointDomain.Selected (JointDomain.Replay.route vk).events L u)
    (run : Trial.EarlyAt L k l st z i d c w f) (early : k ≠ 2)
    (seed : BEEP.TrialProof.Seeded L k st.next p b) (atSeed : At L v (JointDomain.seedAt k+30) b.st)
    (posted : JointDomain.Posted (JointDomain.Replay.route vk) (Table.complete L u) L j k (Reader.state st) f.block W)
    (cap : Captured L v (JointDomain.blockAt k) f.block.challenges)
    (rootBytes : JointInput.RootBytes k pi st.next.1) (highBytes : JointInput.HighBytes k pi f.tail)
    (prior : Log → Weight × E2)
    (post : (JointDomain.Replay.route vk).mix (Table.complete L u) (JointDomain.primary (Table.complete L u)) l = JointDomain.Replay.laterMix (Table.complete L u) k l prior)
    (poly : JointDomain.Replay.polynomials (Table.complete L u) k = JointDomain.Replay.earlyPolyAt k l (JointDomain.coordinates (Table.complete L u) l))
    (index : JointDomain.drawAt k = JointDomain.seedAt l+30+1)
    (late : JointDomain.seedAt l+30 < JointDomain.mixAt l)
    (a : At L v (JointDomain.seedAt l+30) f.request.cursor.st)
    (draw : At L v (JointDomain.seedAt l+30+1) f.request.state)
    (g : At L v (JointDomain.mixAt l) f.groupStart.st)
    (entry : TrialRoot (tree l) L z.next.1 idx)
    (input : ∀ t, Trail L v t (JointDomain.mixAt l) f.groupStart.st → History L (groupSeg f.groupStart w).query t →
      JointDomain.Replay.mixInput (Table.complete L u) k l prior t (groupSeg f.groupStart w).query = exactInput f W)
    (ignore : IgnoresTail (97*2^(Input.shift k)) W)
    (next : Columns14.transmit (Input.shift k) l f.block W f.r f.samples (pick l L idx z.next u) =
      z.target.toE2)
    (visible : JointDomain.HiddenOK k (L.take (j.val+1)) L st.next.1 (Table.complete L u) f.block
      (full (Input.shift k) (interleaved l (pick l L idx z.next u)) f.tail)) :
    let T := pick k L j st.next u
    W T = st.target.toE2 ∧ Input.TrialLayerFacts pi L k f.block f.tail
      (full (Input.shift k) (interleaved l (pick l L idx z.next u)) f.tail) T := by
  let T := pick l L idx z.next u
  let P := full (Input.shift k) (interleaved l T) f.tail
  have ne : (tree k == .last) = false := by fin_cases k <;> first | decide | contradiction
  have outside := switch_clear14 clean ver sel prior W post run ne late a draw g entry input
  have shift : (if tree k == .first then 8 else 4) = Input.shift k := by fin_cases k <;> decide
  have htarget := congrArg Reader.PartialOpening.target run.claim
  simp only [Reader.advanceClaim,shift] at htarget
  rw [htarget] at next
  obtain ⟨eq,holds,rows⟩ := Columns14.lower_unbatch (Input.shift k) (by fin_cases k <;> decide)
    (by fin_cases k <;> decide) l f.block W ignore T f.r f.y f.tail st.terms f.ss f.rows outside next
  obtain ⟨_,_,fold,_⟩ := run.link
  have equations : JointDomain.Seed.Equations L k (Reader.state st) f.block W P :=
    ⟨fold.seen,fold.probes,by rw [fold.output]; exact holds,eq.trans fold.claim.symm⟩
  obtain ⟨t,dh⟩ := early_draw_history (req := f.request) early (by rw [index]; exact draw) ver
  have fixed : ∀ pre tail, L = pre ++ tail → History pre f.request.query t →
      JointDomain.Replay.polynomials (Table.complete L u) k pre t = P := by
    intro pre tail he hp
    obtain ⟨s,tr⟩ := dh.past
    rw [Machine.Chain.drawPast,drawSpan,ite_eq_right early,ite_eq_right early] at tr
    rw [poly]
    exact tr.earlyPolyAt clean (by rw [index]; omega) run a draw entry _ he hp
  have result := dh.recover (k := k) (st := Reader.state st) (b := f.block) clean safe size cost sel
    seed atSeed posted cap P fixed run.auth (fun _ => rows) (by simp [beq_eq_false_iff_ne.mp ne])
    equations rootBytes (by rw [PolyLog.Source,ite_eq_right early]; exact highBytes) (interleaved l T) (Input.polynomial_early k early _ _) visible
  unfold selectedMessage at result
  rw [fold.input] at result
  exact result
end
end Packed674.Columns14.SharedChain
end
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
open scoped NNReal
variable {pi : Proof}
attribute [local irreducible] Table.complete JointDomain.coordinates JointDomain.Seed.select full interleaved BEEP.projected
  switchEvent JointDomain.Replay.mixInput exactInput pick
theorem Start.recover_middle (h : Start vk stmt token L v π front c w initial last r eq e)
    (roots : Roots L initial e) (bytes : Trial.Bytes L pi initial e)
    (safe : ¬Packed674.JointLate.Bad L) (size : L.length ≤ logCap)
    (cost : JointLedger.bindingCost JointBinding.privateRetro L < 1) (sel : JointDomain.Selected (JointDomain.Replay.route vk).events L u)
    (vis : ∀ k, (roots.visible h.guards k).visible u)
    (value : weight₂ e (startWeight r front eq) (pick 2 L roots.j₂ e.b.1 u) = e.b.2.1.toE2) :
    let T := pick 1 L roots.j₁ e.a.1 u
    weight₁ e (startWeight r front eq) T = e.a.2.1.toE2 ∧
      Input.TrialLayerFacts pi L 1 e.middle.block e.middle.tail
        (full 4 (interleaved 2 (pick 2 L roots.j₂ e.b.1 u)) e.middle.tail) T := by
  obtain ⟨a,b,m,n,ea,eb,first,middle,final⟩ := h.run.stages
  obtain ⟨_,seed,_⟩ := h.run.seeds.1
  have post := (h.posts roots u).2.1
  have entry := roots.last
  have hidden := (roots.unhide h.guards vis).2.1
  have root := bytes.root₁
  rw [ea] at seed post root
  rw [eb] at entry value
  rw [ea,eb] at hidden ⊢
  refine recover_early (k := 1) (l := 2) (st := a) (z := b) (j := roots.j₁)
    h.clean h.ver safe size cost sel middle (by decide) seed h.history.left.beforeDraw post
    h.history.cs₁ root bytes.high₁ (JointDomain.Replay.middleWeightAt vk (Table.complete L u)) rfl rfl rfl (by decide)
    h.history.right.beforeDraw h.history.right.draw h.history.right.group entry
    (fun _ tr hist => h.last_input tr le_rfl hist u) ?_ value hidden
  exact switch_ignores (n := 1552) (b := 11) (by decide) (by decide) _ _ _
theorem Start.recover_first (h : Start vk stmt token L v π front c w initial last r eq e)
    (roots : Roots L initial e) (bytes : Trial.Bytes L pi initial e)
    (safe : ¬Packed674.JointLate.Bad L) (size : L.length ≤ logCap)
    (cost : JointLedger.bindingCost JointBinding.privateRetro L < 1) (sel : JointDomain.Selected (JointDomain.Replay.route vk).events L u)
    (vis : ∀ k, (roots.visible h.guards k).visible u)
    (value : weight₁ e (startWeight r front eq) (pick 1 L roots.j₁ e.a.1 u) = e.a.2.1.toE2) :
    let T := pick 0 L roots.j₀ initial u
    startWeight r front eq T = (startState r front eq e initial).target.toE2 ∧
      Input.TrialLayerFacts pi L 0 e.first.block e.first.tail
        (full 8 (interleaved 1 (pick 1 L roots.j₁ e.a.1 u)) e.first.tail) T := by
  obtain ⟨a,b,m,n,ea,eb,first,middle,final⟩ := h.run.stages
  have post := (h.posts roots u).1
  have entry := roots.middle
  have hidden := (roots.unhide h.guards vis).1
  rw [ea] at entry value hidden ⊢
  refine recover_early (k := 0) (l := 1) (st := startState r front eq e initial) (z := a) (j := roots.j₀)
    h.clean h.ver safe size cost sel first (by decide) h.seed h.before post
    h.history.cs₀ bytes.root₀ bytes.high₀ (firstWeightAt vk) rfl rfl rfl (by decide)
    h.history.left.beforeDraw h.history.left.draw h.history.left.group entry
    (fun _ tr hist => h.middle_input tr le_rfl hist u) ?_ value hidden
  exact Columns14.front_ignores _
theorem Start.rows (h : Start vk stmt token L v π front c w initial last r eq e)
    (roots : Roots L initial e) (bytes : Trial.Bytes L pi initial e)
    (history : Input.TrialCaptured stmt pi L e)
    (safe : ¬Packed674.JointLate.Bad L) (size : L.length ≤ logCap)
    (cost : JointLedger.bindingCost JointBinding.privateRetro L < 1) (sel : JointDomain.Selected (JointDomain.Replay.route vk).events L u)
    (vis : ∀ k, (roots.visible h.guards k).visible u) : ∃ b T₀ T₁ T₂, Input.TrialFacts stmt pi L b T₀ T₁ T₂ ∧
      Packed674.Shared.PrivateGrid.good (Internal.headerView front) (recover (extend (extract T₀))) ∧
      stmt = Lvm.KSponge.stDigest (Unified.Terminal.Placement.st (recover (extend (extract T₀))) 2501) := by
  obtain ⟨v₂,f₂⟩ := h.recover_last roots bytes safe size cost sel vis
  obtain ⟨v₁,f₁⟩ := h.recover_middle roots bytes safe size cost sel vis v₂
  obtain ⟨v₀,f₀⟩ := h.recover_first roots bytes safe size cost sel vis v₁
  refine ⟨e,pick 0 L roots.j₀ initial u,pick 1 L roots.j₁ e.a.1 u,pick 2 L roots.j₂ e.b.1 u,
    ⟨history,f₂,f₁,f₀⟩,?_⟩
  exact h.finish roots.first sel (T := pick 0 L roots.j₀ initial u) (by rw [pick]) v₀
end
end Packed674.Columns14.SharedChain
end
namespace Packed674.Columns14.PrivateEntry
open RecursionFast Lvm Lvm.FS Lvm.T Lvm6 Lvm6.UnifiedPot Machine Lvm.Bip
open Lvm6.CompactB
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
attribute [local irreducible] JointDomain.Replay.route JointDomain.price JointDomain.keys
  Compact.eval Internal.expand Internal.unpack Internal.verify JointDomain.plans JointDomain.coordinates
  Internal.checkedData layout Internal.frontClaim
theorem rows {vk c : Digest} {L : Log} {pi : Proof}
    (size : L.length ≤ logCap) (no : ¬ JointLate.Bad L) (clean : ¬FullBad L)
    (budget : JointDomain.price (JointDomain.Replay.route vk).events L < 1)
    (flag : V.flagB = true) (valid : layout vk c pi = true)
    (accepted : (Internal.verify vk c pi).runLog L = some true) (logical front : Proof)
    (unpack : Internal.unpack vk c pi = some logical) (expand : Internal.expand logical = some front) :
    Recovered L c pi front := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,guard,_⟩ := Internal.accepted_opening accepted
  have matrix := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp guard).1).2
  obtain ⟨len,logical',front',a,st,u,initial,last,r,eq,e,unpack',expand',_,hdr,first,second,anchor,
    seeded,view,_,al,walk,_,empty,live,capture,run,stop,history,inputs,_,_,_,check⟩ :=
    executed valid accepted clean
  have same := Option.some.inj (unpack'.symm.trans unpack)
  subst logical'
  have same := Option.some.inj (expand'.symm.trans expand)
  subst front'
  have uniq : (L.map Prod.fst).Nodup := Classical.byContradiction fun bad => clean (.inl bad)
  obtain ⟨before,buf⟩ := SharedChain.first_seed view uniq first second seeded
  let cursor : Packed674.Wire.Cursor :=
    {pi := logical,st,k := Internal.packedSize,path := Internal.packedSize+13768}
  have ver : (Machine.Chain.piece (logicalPrefix logical front) (SharedChain.span 1)).data.getD 7 0 = 3 := by
    change ((logicalPrefix logical front).extract 0 56).data.getD 7 0 = 3
    rw [view.header]
    exact Internal.seed_version expand
  have lenV := SharedChain.virtualPrefix_size (π := logical) (by have := view.hp; omega) view.hf
  have start : SharedChain.Start vk c (pi.extract PolyLog.tokenAt (PolyLog.tokenAt+32)) L (logicalPrefix logical front) logical front cursor u initial last r eq e :=
    ⟨hdr,matrix,lenV.ge,clean,view,ver,flag,live,⟨seeded,anchor⟩,by change 0+72 ≤ queryCap; decide,
      before,buf,stop,walk,capture,empty,run,history,check⟩
  obtain ⟨_,pu,ku,_⟩ := BEEP.TrialProof.seed_run seeded anchor
  have slices : JointInput.Slices pi logical := ⟨len,(layout_spec valid unpack expand).2.2⟩
  have bytes := Trial.Run.layout clean run slices start.seed rfl rfl al pu ku
  obtain ⟨roots⟩ := start.roots
  obtain ⟨cost,v,vis,sel⟩ := JointDomain.choose_visible (List.ne_nil_of_mem first) budget (roots.visible start.guards)
  exact ⟨start.rows roots bytes inputs no size cost sel vis⟩
end Packed674.Columns14.PrivateEntry
end
section
section ScopePrivateOutsidePaths
namespace Packed674.Columns14.Outside
open RecursionFast Lvm.FS Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Machine Machine.Cascade
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
variable {L R : Log} {l : Layer} {root : Digest} {p s d : Nat} {f : ByteArray × Digest → Bool}
def keep (D : List Digest) (e : ByteArray × Digest) := decide (e.2 ∈ D ∧ e.1.size ≤ 2^20)
theorem filtered_find {g : ByteArray × Digest → Bool}
    (h : ∀ e, L.find? f = some e → g e = true) :
    (L.filter g).find? f = L.find? f := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : f x = true
    · have gx := h x (by simp [hx])
      simp [gx,hx]
    · have eq := ih (fun e he => h e (by simpa [hx] using he))
      by_cases gx : g x = true <;> simp [hx,gx,eq]
def step (l : Layer) (L : Log) (p : Nat) (root : Digest) (s d : Nat) :=
  (l.trial_prefixWalk L p root s d).bind fun t => l.trial_firstKey L (Trial.leaf l p / 2^s) t
def path (l : Layer) (L : Log) (p : Nat) (root : Digest) :=
  (List.range 32).filterMap fun s => (step l L p root s ((Trial.leaf l p).log2 - s)).map Prod.snd
theorem walk_append {t : Digest} (h : l.trial_prefixWalk L p root s d = some t) :
    l.trial_prefixWalk (L ++ R) p root s d = some t := by
  induction d generalizing s t with
  | zero => exact h
  | succ d ih =>
    rw [trial_prefixWalk] at h ⊢
    obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨e,he,h⟩ := Option.bind_eq_some_iff.mp h
    rw [ih ha]
    simp only [bind,pure,Option.bind,trial_firstKey,List.find?_append] at he ⊢
    rw [he]
    exact h
theorem step_filter {D : List Digest} {t : Digest}
    (sub : path l (L ++ R) p root ⊆ D)
    (bound : s < 32) (dep : s + d = (Trial.leaf l p).log2)
    (h : l.trial_prefixWalk L p root s d = some t) :
    l.trial_firstKey (L.filter (keep D)) (Trial.leaf l p / 2^s) t =
    l.trial_firstKey L (Trial.leaf l p / 2^s) t := by
  apply filtered_find
  intro e he
  refine decide_eq_true ⟨sub (List.mem_filterMap.mpr ⟨s,List.mem_range.mpr bound,?_⟩),?_⟩
  · have eq : (Trial.leaf l p).log2 - s = d := by omega
    simp [step,eq,walk_append (R := R) h,trial_firstKey,List.find?_append,he]
  · have key := List.find?_some he
    simp only [trial_keyMatch,decide_eq_true_eq] at key
    have sz := key.1
    rw [sz]
    split <;> cases l <;> decide
theorem walk_filter {D : List Digest} (sub : path l (L ++ R) p root ⊆ D)
    (bound : (Trial.leaf l p).log2 < 32) (dep : s + d = (Trial.leaf l p).log2) :
    l.trial_prefixWalk (L.filter (keep D)) p root s d = l.trial_prefixWalk L p root s d := by
  induction d generalizing s with
  | zero => rfl
  | succ d ih =>
    rw [trial_prefixWalk,trial_prefixWalk,ih (s := s+1) (by omega)]
    cases h : l.trial_prefixWalk L p root (s+1) d with
    | none => rfl
    | some t =>
      simp only [bind,Option.bind]
      rw [step_filter sub (by omega) (by omega) h]
theorem row_filter {D : List Digest} (sub : path l (L ++ R) p root ⊆ D)
    (bound : (Trial.leaf l p).log2 < 32) :
    l.trial_prefixRow (L.filter (keep D)) root p = l.trial_prefixRow L root p := by
  unfold trial_prefixRow
  rw [walk_filter sub bound (Nat.zero_add _)]
  cases h : l.trial_prefixWalk L p root 0 (Trial.leaf l p).log2 with
  | none => rfl
  | some t =>
    have eq := step_filter sub (by decide) (Nat.zero_add _) h
    simp only [pow_zero,Nat.div_one] at eq
    simp [eq]
end Packed674.Columns14.Outside
end ScopePrivateOutsidePaths
section ScopePrivateOutsideSupport
namespace Packed674.Columns14.Outside
open RecursionFast Lvm.FS Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Machine Machine.Cascade
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
variable {L : Log} {pi : Proof} {c : Digest} {k : Fin 3}
def atBytes (pi : Proof) (p : Nat) : Digest :=
  Vector.ofFn fun i => (pi.extract p (p+32))[i.val]!
def one (L : Log) (l : Layer) (root : Digest) (p : Nat) :=
  path l L p root ++ ((L.find? fun e => e.1 = l.domainQuery p).map Prod.snd).toList
def layer (L : Log) (pi : Proof) (k : Fin 3) :=
  let r := atBytes pi (JointInput.rootOffset k)
  r :: (List.range (JointPrice.points k)).flatMap (one L (tree k) r)
def replay (L : Log) (c : Digest) (pi : Proof) :=
  (List.range 274).filterMap (fmAns (SharedChain.target (PrivateEntry.replayPrefix c pi)) zeroDL L)
def tailAnswer (L : Log) :=
  ((L.reverse.find? fun e => decide (e.1.size ≤ 2^20)).map Prod.snd).toList
def support (L : Log) (c : Digest) (pi : Proof) :=
  atBytes pi PolyLog.tokenAt :: (tailAnswer L ++ replay L c pi ++ (List.finRange 3).flatMap (layer L pi))
def short (L : Log) (c : Digest) (pi : Proof) := L.filter (keep (support L c pi))
theorem flat_bound {α β : Type} (xs : List α) (f : α → List β) (n : Nat)
    (bound : ∀ a, (f a).length ≤ n) : (xs.flatMap f).length ≤ xs.length * n := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    have := bound a
    omega
theorem support_bound (L : Log) (c : Digest) (pi : Proof) :
    (support L c pi).length ≤ 2^32 := by
  have one_bound (l : Layer) (r : Digest) (p : Nat) : (one L l r p).length ≤ 33 := by
    unfold one path
    rw [List.length_append]
    change _ ≤ 32 + 1
    apply Nat.add_le_add
    · exact (List.length_filterMap_le _ _).trans (by simp)
    · cases Option.map _ _ <;> simp
  have layer_bound (k : Fin 3) : (layer L pi k).length ≤ 2^30 := by
    have cap : JointPrice.points k ≤ 2^24 := by fin_cases k <;> decide
    unfold layer
    dsimp only [List.length_cons]
    have h := flat_bound (List.range (JointPrice.points k)) _ 33
      (one_bound (tree k) (atBytes pi (JointInput.rootOffset k)))
    rw [List.length_range] at h
    omega
  have h := flat_bound (List.finRange 3) _ _ layer_bound
  rw [List.length_finRange] at h
  have a : (tailAnswer L).length ≤ 1 := by unfold tailAnswer; cases Option.map _ _ <;> simp
  have b : (replay L c pi).length ≤ 274 := by
    unfold replay
    exact (List.length_filterMap_le _ _).trans (by simp)
  simp only [support,List.length_cons,List.length_append]
  omega
end Packed674.Columns14.Outside
end ScopePrivateOutsideSupport
end
section
namespace Packed674.Columns14.Outside
open RecursionFast Lvm.FS Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Machine Machine.Cascade
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
variable {L : Log} {pi : Proof} {c : Digest} {k : Fin 3} {r : Digest}
def Later (pi : Proof) (L : Log) : Prop :=
  ∀ (k : Fin 3) (r : Digest) (j : Fin L.length), JointInput.RootBytes k pi r →
    TrialRoot (tree k) L r j → ∃ i : Fin L.length, j.val < i.val ∧ L[i.val].1.size ≤ 2^20
theorem tail_kept (c : Digest) (pi : Proof) (j : Nat) (i : Fin L.length)
    (lt : j ≤ i.val) (cap : L[i.val].1.size ≤ 2^20) :
    0 < ((L.drop j).filter (keep (support L c pi))).length := by
  let f := fun e : ByteArray × Digest => decide (e.1.size ≤ 2^20)
  have mem : L[i.val] ∈ (L.drop j).reverse := by
    rw [List.mem_reverse]
    exact List.mem_iff_getElem.mpr ⟨i.val-j,by simp; omega,by simp only [List.getElem_drop,Nat.add_sub_of_le lt]⟩
  cases h : (L.drop j).reverse.find? f with
  | none => exact False.elim (List.find?_eq_none.mp h _ mem (decide_eq_true cap))
  | some e =>
    have eq : L.reverse.find? f = some e := by
      conv => lhs; rw [← List.take_append_drop j L,List.reverse_append,List.find?_append,h]
      rfl
    apply List.length_pos_of_mem (a := e)
    refine List.mem_filter.mpr ⟨List.mem_reverse.mp (List.mem_of_find?_eq_some h),?_⟩
    refine decide_eq_true ⟨List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ ?_)),
      by have key := List.find?_some h; simpa [f] using key⟩
    unfold tailAnswer
    rw [eq]
    simp
theorem root_eq (bytes : JointInput.RootBytes k pi r) : atBytes pi (JointInput.rootOffset k) = r := by
  obtain ⟨⟨u,uf,uk,_,rfl⟩⟩ := bytes
  simp only [atBytes,Wire.seedRoot,uf,uk]
theorem layer_sub (L : Log) (c : Digest) (pi : Proof) (k : Fin 3) : layer L pi k ⊆ support L c pi := by
  intro x hx
  exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k,List.mem_finRange _,hx⟩))
theorem root_filter (c : Digest) (later : Later pi L) (nd : (L.map Prod.snd).Nodup)
    {j : Fin L.length} (bytes : JointInput.RootBytes k pi r) (entry : TrialRoot (tree k) L r j) :
    ∃ u : Fin (short L c pi).length, TrialRoot (tree k) (short L c pi) r u ∧
      (short L c pi).take (u.val+1) = (L.take (j.val+1)).filter (keep (support L c pi)) := by
  let g := keep (support L c pi)
  let a := (L.take j.val).filter g
  let b := (L.drop (j.val+1)).filter g
  obtain ⟨x,y,hxy⟩ := entry.query
  obtain ⟨i,hi,cap⟩ := later k r j bytes entry
  have pos : 0 < b.length := tail_kept c pi _ i hi cap
  have hk : g L[j.val] = true := by
    rw [hxy]
    refine decide_eq_true ⟨layer_sub L c pi k (by simp [layer,root_eq bytes]),?_⟩
    have size (d : Digest) : (ByteArray.mk d.toArray).size = 32 := d.size_toArray
    have hsz : (Trial.header (tree k) 1).size = 5 := by simp [Trial.header,ByteArray.size]
    change (Trial.pair (tree k) 1 x y).size ≤ 2^20
    simp only [Trial.pair,ByteArray.size_append,size,hsz]
    decide
  have eq : short L c pi = a ++ L[j.val] :: b := by
    change L.filter g = _
    conv => lhs; arg 2; rw [← List.take_append_drop j.val L,List.drop_eq_getElem_cons j.isLt]
    rw [List.filter_append,List.filter_cons_of_pos hk]
  have len : a.length+1 < (short L c pi).length := by rw [eq,List.length_append,List.length_cons]; omega
  let u : Fin (short L c pi).length := ⟨a.length,by omega⟩
  have hit : (short L c pi)[u.val] = (Trial.pair (tree k) 1 x y,r) := by
    change (short L c pi)[a.length] = _
    simp [eq,hxy]
  refine ⟨u,⟨⟨x,y,hit⟩,len,?_⟩,?_⟩
  · intro z hz
    have sub : (short L c pi).Sublist L := List.filter_sublist
    apply Fin.ext
    apply ((nd.sublist (sub.map Prod.snd)).getElem_inj_iff (hi := by simp) (hj := by simp)).mp
    simp only [List.getElem_map,hit,hz]
  · change (short L c pi).take (a.length+1) = _
    rw [eq,List.take_add_one (l := L),List.getElem?_eq_getElem j.isLt,List.filter_append]
    simp [List.take_append,show keep (support L c pi) L[j.val] = true from hk,a,g]
end Packed674.Columns14.Outside
end
