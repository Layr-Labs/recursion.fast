import ExtractChild76Goal
import ExtractChild76Spec
import ExtractChild76Num
import ExtractChild76Ok
import Certificate76
import ExtractOpening76Choice
import OpeningTrace76Past
import Sponge76View
import Child76Reduce
import Child76Match
import Sponge76Patched
import OpeningTrace76Head
import GridStart76
import FrontBatch76Available
import Record76
import PublicFinish76
import PublicFacts76
import PublicOutside76Log
section
namespace Trial.Entry.Public
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CombinedCert
open Packed674 Packed674.Machine Lvm.Nb Lvm6.UnifiedPot Lvm6.Inner4Ary Lvm6.Inner4Ary.Whir4Ext
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000
variable (plan : Option Checked) (code : XIR) (projected : Extract)
open Opening76Domain
noncomputable local instance : ChildForest76.CheckedSpec :=
  ⟨ExtractChild76.program_spec, ExtractChild76.program_noGrind⟩
structure LiveRecovery (e : Events) (vk : Digest) : Prop where
  terminal : ∀ (t : Checked), plan = some t → ∀ L c pi, L.length ≤ logCap → ¬ BadOff L →
    ¬ FullBad L → μI_inner4 L < 1 →
    (L ≠ [] → Many e L) → isS pi = true → Cert.isB pi = true →
    Columns14.PublicPrefix.layout vk c (pi.extract 0 (pi.size-59)) = true →
    (verify t.val vk c pi).runLog L = some true →
    ∃ w, extract plan ExtractChild76.decoder code projected c pi L = some w ∧ Rel (accV (program plan) vk) c w
theorem live_recovery_log {e : Events} {vk : Digest}
    (recover : LiveRecovery plan code projected e vk)
    (L : Log) (c : Digest) (pi : Proof) (hl : L.length ≤ logCap)
    (ho : ¬ BadOff L) (clean : ¬FullBad L) (inner : μI_inner4 L < 1)
    (small : ChildForest76.jointPotential L < 1)
    (live : L ≠ [] → Many e L)
    (ok : (Vwith (program plan) vk c pi).runLog L = some true) :
    ∃ w, extract plan ExtractChild76.decoder code projected c pi L = some w ∧ Rel (accV (program plan) vk) c w := by
  cases hs : isS pi
  · exact witness plan ExtractChild76.decoder code projected vk c pi L hs ok
  cases hb : Cert.isB pi
  · by_cases tag : Unified.tag pi = true
    · rw [V_S _ _ _ _ hs,program,dispatch,ite_eq_right (by simp [hb]),ite_eq_left tag] at ok
      obtain ⟨h,_,_,_,_,_,_,accepted⟩ := child_header ok
      obtain ⟨_,_,_,_,_,_,guard,_⟩ := ExtractChild76.align_run h L accepted
      exact child_sound hs hb tag ok clean
        (ChildForest76.recovery_at guard (not_fullBad4_of_not_fullBad clean) small vk pi)
    · exact ordinary plan ExtractChild76.decoder code projected vk c pi L hl clean inner hs hb tag ok
  · obtain ⟨t,ht,layout,run⟩ := selected_layout hs hb ok
    exact recover.terminal t ht L c pi hl ho clean inner live hs hb layout run
theorem assemble_live (ht : PublicMachine.TerminalOk76 code)
    (size : sizeIR code ≤ 477799)
    (price : ListPrice) (events : Digest → Events)
    (recover : ∀ vk, LiveRecovery plan code projected (events vk) vk) :
    CertificateR PublicMachine.declared76 (candidate plan ExtractChild76.decoder code projected) := by
  unfold candidate
  let E := extract plan ExtractChild76.decoder code projected
  let ext := PublicMachine.machine ExtractChild76.decoder code
  have hε : (PublicMachine.submissionOf76 (program plan) E ext).ε = (2 : ℝ≥0)⁻¹ ^ 128 :=
    submissionOf_ε (program plan) E ext
  have hδ : (PublicMachine.submissionOf76 (program plan) E ext).δ = 0 := submissionOf_δ (program plan) E ext
  have run := PublicMachine.computes ExtractChild76.decoder code ExtractChild76.child_ok ht (outside plan code projected)
  refine ⟨⟨fun vk => ?_, fun vk => ?_, run, ?_⟩, ?_⟩
  · rw [hε,acc_eq (program plan) _ rfl rfl]
    exact Opening76Domain.secure_both price (events vk)
      (fun H c pi => bound plan vk c pi H) (live_recovery_log plan code projected (recover vk))
  · rw [hδ]
    exact fallback_ok plan _ rfl rfl rfl vk
  · refine ⟨by rw [hε]; rfl, by rw [hδ]; exact zero_le, show qVlvm ≤ 2 ^ 16 by decide,
      fun t => ?_, ?_⟩
    · simp only [PublicMachine.submissionOf76, submissionOf, PublicMachine.fuel76, extractorBudget]; omega
    · change (PublicMachine.machine ExtractChild76.decoder code).body.size ≤ progCap
      rw [PublicMachine.program_words,progCap,ExtractChild76.size]
      omega
  · refine ⟨?_, by simp [PublicMachine.submissionOf76, submissionOf, PublicMachine.declared76], le_rfl, fun t => ⟨le_of_eq ?_, ?_⟩⟩
    · simp only [PublicMachine.submissionOf76, submissionOf, PublicMachine.declared76]; push_cast; norm_num
    · simp [PublicMachine.submissionOf76, submissionOf, PublicMachine.declared76, PublicMachine.fuel76]
    · simp only [PublicMachine.declared76, extractorBudget]; omega
end Trial.Entry.Public
end
section
section
namespace Trial.Entry.DynamicMatrix.Child
open Lvm Lvm.E2V Lvm.E2T Lvm.Typed Lvm.Loop Lvm.Loop.Build Lvm6 Lvm6.V Lvm6.Ty Lvm6.PhB
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Q Lvm6.Node Lvm6.Node.Dep
open LeanVM.Parameters Packed674 Packed674.Shared
open Packed674.Unified Packed674.Unified.Terminal
open Packed674.Unified.Cost
open Symbolic Capture
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section
def clear (i : Nat) := i < publicStart+200 ∨ publicStart+512 ≤ i
def addSlot (ly : Lay) (ps : Array Nat) (slot start d n : Nat)
    (t : Slots) (i : Nat) :=
  let coeff := (coefficients ps[i]! d n).toArray
  (List.range' 0 2).foldl (fun (t : Slots) l =>
    t.insert (ly.wordK (pbC+slot+2*i+l)) (geometry.laneAt start+l,coeff)) t
def addSlots (ly : Lay) (ps : Array Nat) (slot start d n : Nat) (t : Slots) :=
  (List.range' 0 ps.size).foldl (addSlot ly ps slot start d n) t
theorem slots_def (ly : Lay) (pa pb : Array Nat) :
    slots ly pa pb = addSlots ly pb 400 (iopen+21+8+3*Replay.cfg.r) Replay.cfg.low Replay.cfg.nf
      (addSlots ly pa 200 (iopen+21) 15 7 {}) := by
  simp only [slots,Std.Legacy.Range.forIn_eq_forIn_range',List.forIn_pure_yield_eq_foldl,
    pure_bind,Id.run_pure,Std.Legacy.Range.size,Nat.div_one,
    Nat.add_sub_cancel,Nat.sub_zero]
  rfl
theorem pub_alias {ly : Lay} (ok : aliases ly = true) :
    cellsAtRB ly pbC publicStart 1024 = true ∧ ly.one = oneAt := by
  simp only [aliases,Bool.and_eq_true,Placement.aligned,beq_iff_eq] at ok
  exact ⟨ok.1.1.1.1.2,ok.2.1.2⟩
theorem slots_read {ly : Lay} (ok : aliases ly = true)
    (ps : Array Nat) (slot start d n : Nat) (t : Slots)
    (lo : 200 ≤ slot) (hi : slot+2*ps.size ≤ 512) (y : Nat) (hy : clear y) :
    (addSlots ly ps slot start d n t)[y]? = t[y]? := by
  have one (u : Slots) (i : Nat) (h : i < ps.size) :
      (addSlot ly ps slot start d n u i)[y]? = u[y]? := by
    have ne (l : Nat) (hl : l < 2) : ly.wordK (pbC+slot+2*i+l) ≠ y := by
      have e := (cellsAtRB_sound (pub_alias ok).1 (slot+2*i+l) (by omega)).2
      rw [show pbC+slot+2*i+l = pbC+(slot+2*i+l) by omega,e]
      unfold clear at hy
      omega
    simp only [addSlot,List.range',List.foldl_cons,List.foldl_nil,Std.HashMap.getElem?_insert,
      beq_iff_eq,ite_eq_right (ne 0 (by decide)),ite_eq_right (ne 1 (by decide))]
  unfold addSlots
  generalize eq : List.range' 0 ps.size = xs
  have h : ∀ i ∈ xs, i < ps.size := by simp [← eq,List.mem_range']
  clear eq
  induction xs generalizing t with
  | nil => rfl
  | cons i xs ih =>
    rw [List.foldl_cons,ih _ (fun j hj => h j (List.mem_cons_of_mem _ hj)),one _ _ (h i List.mem_cons_self)]
theorem restored_read (s : Inputs) (v : Values) (w : Sparse.Memory) (i : Nat) (hi : 2^20 ≤ i) :
    restored s v w i = w (relocate i) := by
  have step (p : Plan) (z : Sparse.Memory) : Sparse.lift (inv v p) z i = z i := by
    simp [Sparse.lift,inv,image,show 1048576 ≤ i from hi,readStep,resolve,Symbolic.factor]
  rw [restored,step,step,step]
  rfl
def memory (s : Inputs) (small : Bool) (a b : Array Nat) (ly : Lay) (w : Sparse.Memory) :=
  words (Sparse.lift (inverse (columns ly a b (move small))) (restored s (values a b) w))
variable (s : Inputs) (small : Bool) (a b : Array Nat) (ly : Lay)
    (q : Idx → E2) (f : ByteArray)
local notation "u" => memory s small a b ly (Capture.view q f)
theorem top_read (ok : aliases ly = true) (i : Nat) (hi : 2^20 ≤ i) (cl : clear i) :
    u i = FK.ofBF64 (Capture.view q f (relocate i)) := by
  have n₀ : (positions Auth.first a).size = 31 := by simp [positions,Auth.first]
  have n₁ : (positions Auth.second b).size = 20 := by simp [positions,Auth.second]
  have no : (slots ly (positions Auth.first a) (positions Auth.second b))[i]? = none := by
    rw [slots_def,slots_read ok _ _ _ _ _ _ (by decide) (by omega) i cl,
      slots_read ok _ _ _ _ _ _ (by decide) (by omega) i cl]
    simp
  have col : columns ly a b (move small) i = [(i,1)] := by
    simp [columns,no,move,show ¬ i < 786432 by omega]
  simp only [memory,words,Sparse.lift,inverse,col,List.map_cons,List.map_nil,List.sum_singleton,
    show (1 : FK).toBF64 = 1 by rfl,one_mul]
  exact congrArg FK.ofBF64 (restored_read _ _ _ _ hi)
theorem scalar_read (ok : aliases ly = true) : Sponge.readsScalar q u := by
  intro i h
  have off : Placement.trY = 1048576 ∧ Placement.sigY = 1114112 ∧ Placement.xsY = 1117184 ∧
      Placement.mdY = 1127936 ∧ publicStart = 1116160 := by decide
  have bounds := Sponge.scalar_bounds h
  have cond := h
  unfold Sponge.scalarAddress at cond
  have fixed : relocate i = i := by unfold relocate; split_ifs <;> omega
  rw [top_read _ _ _ _ _ _ _ ok i bounds.1 (by unfold clear; omega),fixed,Sponge.view_scalar q f h]
theorem one_read (ok : aliases ly = true) : u ly.one = 1 := by
  rw [(pub_alias ok).2,top_read _ _ _ _ _ _ _ ok oneAt (by decide)
    (Or.inr (by decide)),show relocate oneAt = oneAt by decide,view_one]
  rfl
end
end Trial.Entry.DynamicMatrix.Child
end
section
namespace Trial.Entry.DynamicMatrix.Child
open Lvm Lvm.E2V Lvm.E2T Lvm.Typed Lvm.Loop Lvm.Loop.Build Lvm6 Lvm6.V Lvm6.Ty Lvm6.PhB
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Q Lvm6.Node Lvm6.Node.Dep
open LeanVM.Parameters Packed674 Packed674.Shared
open Packed674.Unified Packed674.Unified.Terminal
open Packed674.Unified.Cost
open Symbolic Capture
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000
noncomputable section
open Lvm.Q2 Lvm.QLink Lvm6.QC Lvm6.QD Lvm6.Inner4Ary.Link4 RecursionFast Lvm.QSig Lvm.KSponge Lvm6.QK Lvm6.Inner4Ary.Node Lvm6.Inner4Ary.Ty2
open Columns14.Internal Packed674.Shared.PrivateGrid
variable (s : Inputs) (small : Bool) (a b : Array Nat) (ly : Lay)
    (q : Idx → E2) (f : ByteArray)
local notation "u" => memory s small a b ly (Capture.view q f)
local notation "M" => (memOf ly u)
local notation "z" => (stack q ∘ moved76)
theorem public_read (ok : aliases ly = true) (j : Nat) (hj : j < 105) :
    (M).k (pbC+j) = FK.ofBF64 (Capture.view q f (relocate (publicStart+j))) := by
  rw [Sponge.cell_of (pub_alias ok).1 _ (by omega : j < 1024)]
  exact top_read _ _ _ _ _ _ _ ok _ (by unfold publicStart; omega) (Or.inl (by omega))
theorem acc_read (ok : aliases ly = true) (j : Nat) (hj : j < 90) :
    (M).k (pbC+15+j) = FK.ofBF64 (z (accStart+j)) := by
  rw [Nat.add_assoc,public_read _ _ _ _ _ _ _ ok _ (by omega)]
  have addr : relocate (publicStart + (15+j)) = 152555+j := by
    unfold relocate publicStart
    split_ifs <;> omega
  rw [addr,Product.read _ _ _ (by omega)]
  simp only [Function.comp_apply,moved76,Nat.add_sub_cancel_left,LinkFold.inputWords,base76,Nat.add_assoc]
theorem own_read (ok : aliases ly = true) (x : Hdr)
    (h : phi x (acc z).1 = (acc z).2) : Child76.Refine.Own M := by
  have pair (j : Nat) (hj : j < 89) :
      ev2 M (ld2 (pbC+15+j)) = pairAt z (accStart+j) := by
    change FE2.toE2 ⟨(M).k (pbC+15+j),(M).k (pbC+15+j+1)⟩ = _
    rw [Nat.add_assoc (pbC+15),acc_read _ _ _ _ _ _ _ ok j (by omega),
      acc_read _ _ _ _ _ _ _ ok (j+1) (by omega)]
    have ep := pair_words z (accStart+j)
    simp only [e2WordsFK,List.cons.injEq,Nat.add_assoc] at ep
    rw [← ep.1,← ep.2.1]
    rfl
  have e : ownC44.map (ev2 M) = (acc z).1 := by
    simp only [ownC44,List.map_map,acc,Function.comp_def]
    apply List.map_congr_left
    intro i hi
    exact pair (2*i) (by have := List.mem_range.mp hi; omega)
  rw [Child76.Refine.Own,e,ownYC44,pair 88 (by decide)]
  exact h
theorem flag_read (ok : aliases ly = true)
    (h : (Layer.little f 8 8).toUInt64 = 1) : (M).k (pbC+1) = 1 := by
  rw [public_read _ _ _ _ _ _ _ ok 1 (by decide),
    show relocate (publicStart+1) = publicStart+1 by decide,
    view_public _ _ _ (by decide),ite_eq_left (by decide : 1 < 15),Nat.mul_one,h]
  rfl
theorem key_read (ok : aliases ly = true) (vk : Digest)
    (h : ∀ i < 4, (⟨(Layer.little f (8*(11+i)) 8).toUInt64⟩ : FK) = digWordK vk i) :
    digAt (M).k sigI4.vk = vk := by
  apply digAt_of_digWordK
  intro i hi
  change (M).k (pbC+11+i) = _
  have addr : relocate (publicStart+(11+i)) = publicStart+(11+i) := by
    unfold relocate publicStart
    split_ifs <;> omega
  rw [Nat.add_assoc,public_read _ _ _ _ _ _ _ ok _ (by omega),addr,
    view_public _ _ _ (by omega),ite_eq_left (show 11+i < 15 by omega)]
  exact h i hi
end
end Trial.Entry.DynamicMatrix.Child
end
section
namespace Trial.Entry.Child76
open RecursionFast LeanVM.Parameters Lvm Lvm.T Lvm.Loop Lvm.Loop.Build Lvm.QSig Lvm.KSponge Lvm.QLink
open Lvm.Typed Lvm.Bits Lvm.BitsTab Lvm6 Lvm6.Q Lvm6.Node Lvm6.Node.Dep Lvm6.Inner4Ary
open Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Node Lvm6.Inner4Ary.Link4
open Packed674 Packed674.Unified Packed674.Unified.Terminal Packed674.Columns14.Internal
open Lvm6.Inner4Ary.Ty2 Lvm6.Tower32 Lvm.E2V
open Capture.Sponge DynamicMatrix.Child
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 18000
attribute [local irreducible] packet stackPacket guardInner4All ksRegAffInner4B
theorem recover_node {a b : Array Nat} {vk c : Digest}
    (plan : Option Public.Checked) (S : Submission)
    (hv : S.V = Vwith (Public.program plan)) (hq : S.qV = qVlvm)
    (gs : guardInner4All = true) (ks : ksRegAffInner4B = true)
    (ha : a.size = 7) (hb : b.size = 4)
    (t : Public.Checked) (s : DynamicMatrix.Symbolic.Inputs) (small : Bool)
    (ly : DynamicMatrix.Child.Ready s t.val small a b)
    (guard : guarded a b ly.val.val = true) (ok : aliases ly.val.val = true)
    (slots_ok : Refine.SlotsOk ly.val.val)
    (q : Idx → E2) (f : ByteArray) (x : Lvm6.Hdr)
    (flagWord : (Layer.little f 8 8).toUInt64 = 1)
    (keyWords : ∀ i < 4, (⟨(Layer.little f (8*(11+i)) 8).toUInt64⟩ : FK) = digWordK vk i)
    (recov : Capture.recovered q f c x (DynamicMatrix.entries76 t.val a b)) :
    Rel (accV (Public.program plan) vk) c (stackWitness (Bridge.unpack q)) := by
  let w := Capture.view q f
  let u := memory s small a b ly.val.val w
  have wire : Ty.WiringRelE (child a b) ly.val.val u :=
    (ready_wiring s t.val small a b ly w recov.2.1).1
  have one : u ly.val.val.one = 1 := one_read s small a b _ q f ok
  have sat := guarded_sound guard one wire
  have flag := flag_read s small a b _ q f ok flagWord
  have key := key_read s small a b _ q f ok vk keyWords
  have own := own_read s small a b _ q f ok x recov.2.2.1
  have patch : Refine.Patched (memOf ly.val.val u) a b :=
    Refine.patched _ slots_ok a b (move small) (restored s (DynamicMatrix.values a b) w)
  have read := scalar_read s small a b _ q f ok
  have cells := cells_of q ok read
  obtain ⟨facts,node,signed⟩ := authenticate_of_cells q sat flag ha hb recov.1 cells.wire cells.trace
  have stmt := recov.2.2.2.trans node
  have arith := Refine.arithmetic_sound ha hb flag own patch sat gs ks
  have h := rel (M := memOf ly.val.val u) (vk := vk) (c := c) plan S hv hq gs ks
    (sat.trace flag ha hb) facts (facts.key.trans key) stmt signed arith
  rw [output_eq facts,packet_eq q cells] at h
  exact h
end Trial.Entry.Child76
end
section
namespace Trial.Entry.Public
open RecursionFast Lvm Lvm.FS Lvm.T Lvm6 Lvm6.V Lvm6.Inner4Ary Packed674
open LeanVM.Parameters Lvm.E2V LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner
open Packed674.BEEP Machine Machine.Future
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Whir.Sound
open Packed674.Unified.Terminal Lvm6.Inner4Ary.Ty2 Lvm6.Whir Basis
open Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Node Lvm6.Inner4Ary.Link4 Lvm6.Node.Dep Lvm6.Node Lvm6.Q
open Trial.Entry.Opening.Trace.Route
open DynamicMatrix.Child
open scoped ENNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 18000
theorem node_flow {vk c : Digest} {pi : Proof}
    (plan : Option Checked) (S : Submission)
    (hv : S.V = Vwith (program plan)) (hq : S.qV = qVlvm)
    (gs : guardInner4All = true) (ks : ksRegAffInner4B = true)
    (flag : Lvm6.V.flagB = true)
    (t : Checked) (s : DynamicMatrix.Symbolic.Inputs) (small : Bool)
    {p : PrefixData} {initialData : Initial.Data}
    (ly : DynamicMatrix.Child.Ready s t.val small p.left p.right)
    (guard : Child76.guarded p.left p.right ly.val.val = true) (ok : aliases ly.val.val = true)
    (slots_ok : Child76.Refine.SlotsOk ly.val.val)
    (T : Tup E2 4) (f : ByteArray) (x : Lvm6.Hdr)
    (hdr : Transcript.front vk c (pi.extract 0 (pi.size-59)) = some f)
    {L : Log} {z : NS} {r : Capture.Result} {base : Dispatch} {X : Coordinates} {poly : DrawPoly}
    (clean : ¬FullBad L)
    (live : (book (Opening.Trace.Route.plan X poly base) L).failed = false)
    (hp : Initial.recover c pi L = some (p,initialData))
    (ha : p.left.size = 7) (hb : p.right.size = 4)
    (tr : Grid.Trace L f (Transcript.start initialData) z (Columns14.Internal.schedule.flatMap Grid.atoms))
    (cap : Capture.shared (DynamicMatrix.evaluate t.val p.left p.right) f z.acc.reverse = some (r,[]))
    (sizes : Capture.shape r)
    (fixed : ∀ hist, hist.length = 37 → Grid.Prior76 L initialData.state hist →
      Grid.Fixed76 base (Grid.sampleTest
        (Capture.front76 (stackPacked T) (Transcript.head76 vk c) c x flag t p.left p.right s small ly))
        L hist Grid.privateGroups [] (Transcript.start initialData))
    (v : ByteArray) (lambda : E2)
    (safe : (fun _ => lambda) ∉ mixLoss T (Bridge.placed (allTerms r)) (Capture.target c f r).toE2 v)
    (eq : firstBatch (Capture.target c f r).toE2 v lambda = frontWeight (Bridge.placed (allTerms r)) lambda T) :
    Rel (accV (program plan) vk) c (Child76.stackWitness (Bridge.unpack (stackPacked T))) := by
  obtain ⟨len,hist,n,prior⟩ := prior_grid hp
  have satisfied := Capture.LinkFold.accepted_close f c r T v lambda sizes safe eq
  have normalized : Capture.LinkFold.holds (stackPacked T) (Transcript.head76 vk c) c r
      (Capture.LinkFold.result r) := by
    simp only [Capture.LinkFold.holds,Capture.LinkFold.residual,Capture.scalarDefect,
      Transcript.known_head hdr] at satisfied ⊢
    exact satisfied
  have valid := Grid.sharedFinish76 (q := stackPacked T) (x := x) (c := c) (a := p.left) (b := p.right) (raw := f) (t := t) (f := overlay X poly base) clean live
    (Capture.front76 (stackPacked T) (Transcript.head76 vk c) c x flag t p.left p.right s small ly)
    tr (by rw [len]) prior (fixed_overlay X poly n (fixed hist n prior)) cap sizes normalized
  exact Child76.recover_node plan S hv hq gs ks ha hb t s small ly guard ok slots_ok
    (stackPacked T) (Transcript.head76 vk c) x (Transcript.head_words hdr).1 (Transcript.head_words hdr).2 valid
end Trial.Entry.Public
end
section
namespace Trial.Entry.Public
open RecursionFast Lvm Lvm.FS Lvm.T Lvm6 Lvm6.V Lvm6.Inner4Ary Packed674
open LeanVM.Parameters Lvm.E2V LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner
open Packed674.BEEP Machine Machine.Future
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Whir.Sound
open Packed674.Unified.Terminal Lvm6.Inner4Ary.Ty2 Lvm6.Whir Basis
open Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Node Lvm6.Inner4Ary.Link4 Lvm6.Node.Dep Lvm6.Node Lvm6.Q
open Trial.Entry.Opening.Trace.Route
open DynamicMatrix.Child
open scoped ENNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 18000
open Opening76Domain (Live points primary Events)
open Lvm6.Balanced.Table (Assignment)
attribute [local irreducible] Opening76Domain.keys Opening76Domain.maskLimit
variable {L : Log} {d : Record76 L} {e : Events} {z : Assignment Opening76Domain.keys}
    {vk c : Digest} {pi : Proof} {t : Checked}
noncomputable def Record76.witness (r : Record76 L) (X : Coordinates) :=
  Child76.stackWitness (Bridge.unpack (stackPacked (r.message X)))
theorem Record76.Valid.relation
    (valid : d.Valid t vk c pi)
    (live : Live e L z)
    (S : Submission) (hv : S.V = Vwith (program (some t))) (hq : S.qV = qVlvm)
    (gs : guardInner4All = true) (ks : ksRegAffInner4B = true)
    (flag : Lvm6.V.flagB = true)
    (s : DynamicMatrix.Symbolic.Inputs) (small : Bool)
    (ly : DynamicMatrix.Child.Ready s t.val small d.p.left d.p.right)
    (guard : Child76.guarded d.p.left d.p.right ly.val.val = true)
    (ok : aliases ly.val.val = true) (slots_ok : Child76.Refine.SlotsOk ly.val.val)
    (x : Lvm6.Hdr)
    (fixed : ∀ hist, hist.length = 37 → Grid.Prior76 L d.s.state hist →
      Grid.Fixed76 (Opening76Domain.base e z (primary z)) (Grid.sampleTest
        (Capture.front76 (stackPacked (d.message (points z))) (Transcript.head76 vk c)
          c x flag t d.p.left d.p.right s small ly))
        L hist Grid.privateGroups [] (Transcript.start d.s))
    (batch : FirstBatch.Fixed vk t.val (points z) (Opening76Domain.base e z (primary z)))
    (issued : d.u.Issued L (points z) d.s (Capture.target c d.f d.r) d.v d.i d.j d.k d.weight) :
    Rel (accV (program (some t)) vk) c (d.witness (points z)) := by
  obtain ⟨_,_,_,_,auth,draw,poly⟩ := valid.tail
  have eq := valid.blocks.recover live valid.root₀ valid.root₁ valid.root₂ auth draw poly
    valid.tests d.r valid.front issued
  obtain ⟨_,_,read,run⟩ := valid.batch
  have safe := FirstBatch.clear live.safe.clean live.safe.live batch valid.prefixOk valid.hdr
    valid.grid valid.cap read run valid.root₀.atRoot
  exact node_flow (some t) S hv hq gs ks flag t s small ly guard ok slots_ok
    (d.message (points z)) d.f x valid.hdr live.safe.clean live.safe.live valid.prefixOk
    valid.left valid.right valid.grid valid.cap valid.shape fixed d.u.answers d.v.eq.lambda.toE2 safe eq.1
end Trial.Entry.Public
end
section
namespace Trial.Entry.Public
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CombinedCert
open Packed674 Packed674.Machine Columns14 Columns14.PublicTagged
open LeanVM.Parameters LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Opening.Trace Opening.Trace.Route
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 30000
structure PrefixLaws (pre : PublicChain.Prefix) : Prop where
  read : ∀ {c : Digest} {pi : Proof} {L : Log} {p : PrefixData},
    19638 ≤ pi.size → recoverPrefix true c pi L = some p →
    PublicChain.Tape c pi p (pre.replayPrefix c pi L)
  stable : ∀ {c : Digest} {pi : Proof} {L R : Log} {p : PrefixData},
    19638 ≤ pi.size → recoverPrefix true c pi L = some p → recoverPrefix true c pi R = some p →
    pre.replayPrefix c pi L = pre.replayPrefix c pi R
def terminalCode (pre : PublicChain.Prefix) := public_terminal pre PublicTagged.finish
def project (pre : PublicChain.Prefix) : Extract := fun c pi L =>
  let inp := extractorInput c pi (PublicOutside.short (pre.replayPrefix c pi L) L c pi)
  decodeWit (semXIR inp.toArray (terminalCode pre) (initStFinal inp)).o.toList
attribute [local irreducible] semXIR decodeWit PublicOutside.short
variable {pre : PublicChain.Prefix} {L : Log} {d : Record76 L} {t : Checked}
  {vk c : Digest} {pi : Proof} {X : Coordinates}
theorem projected (laws : PrefixLaws pre) (clean : ¬FullBad L) (len : 19638 ≤ pi.size)
    (cap : pi.size ≤ 8*outCap) (later : PublicOutside.Later pi L)
    {e : Input.PublicData} {T₁ T₂ : Tup E2 4}
    (h : Input.PublicFacts pre c pi L e (d.message X) T₁ T₂)
    (rel : RecursionFast.Rel (accV (program (some t)) vk) c (d.witness X)) :
    project pre c pi L = some (d.witness X) := by
  let v := pre.replayPrefix c pi L
  let R := PublicOutside.short v L c pi
  obtain ⟨p,hp⟩ := h.prior
  have hr := PublicOutside.prior v hp
  have nd : (L.map Prod.snd).Nodup := by by_contra hn; exact clean (.inr (.inl hn))
  have small : Input.PublicFacts pre c pi R e (d.message X) T₁ T₂ := by
    refine ⟨⟨p,hr⟩,?_,PublicOutside.layer_facts v c later nd h.last,
      PublicOutside.layer_facts v c later nd h.middle,
      PublicOutside.layer_facts v c later nd h.first⟩
    intro k
    rw [laws.stable len hr hp]
    exact PublicOutside.captured v k _ (h.history k)
  exact public_run_facts small len (PublicOutside.clean_short v clean)
    (PublicOutside.short_domain v c clean cap) rel
end Trial.Entry.Public
end
end
