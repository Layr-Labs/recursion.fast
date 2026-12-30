import PrivateRoute
import PrivateRun
section ScopePrivateExecuted

-- Adapted from SharedReplay for the statement-seeded opening.
namespace Packed674.Columns14.PrivateEntry
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Lvm6.Subfield32.Fast LeanVM.Parameters Lvm6.UnifiedPot
open Machine Unified.Terminal Unified.Emit Lvm.Bip Lvm.FS Lvm6.Inner4Ary.Whir4Ext
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 30000

open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir

-- A scanner run on any valid initial state installs all twelve
-- challenge pairs from the same execution used in the public check.
open RowFold in
def LoadedChallenges (c : Digest) (pi : Proof) (L : Log) (e : BEEP.Execution) : Prop :=
  ∀ s : St, pi.size ≤ 8*outCap → (∀ x ∈ L, x.1.size < 2 ^ 64) →
    (extractorInput c pi L).length ≤ 2 ^ 64 → X.Inv s.M → XB.mem6B ≤ s.M.size →
    rd s.M pLSlot = toWord (posL pi.size) →
    let t := semXIR (crTape c pi L) SharedChain.stage s
    X.Inv t.M ∧ (∀ k, Challenges k (Input.blocks e k) t.M) ∧
    ∀ z, regs ≤ z → (z < chB ∨ chEnd ≤ z) → (z < denseBase ∨ denseBase + 2236 ≤ z) →
      Machine.Chain.Outside z → rd t.M z = rd s.M z

theorem load_challenges {c : Digest} {pi : Proof} {L : Log} {e : BEEP.Execution}
    (room : 19638 ≤ pi.size) (clean : ¬FullBad L)
    (history : ∀ k, SharedChain.Captured L (replayPrefix c pi) (SharedChain.startAt k) (Input.blocks e k)) :
    LoadedChallenges c pi L e := by
  intro s hp hq ht hs hz slot
  exact SharedChain.stage_sem c pi L s hp hq ht hs hz slot room clean (Input.blocks e) history

open Lvm6.V in
/-- A single execution accounts for the public check and all six input slices. -/
def Executed (L : Log) (vk c : Digest) (pi : Proof) : Prop :=
  19638 ≤ pi.size ∧
  ∃ logical front a st u initial, ∃ last : NS, ∃ r : Compact.Result × Internal.Extra, ∃ eq e,
    Internal.unpack vk c pi = some logical ∧ Internal.expand logical = some front ∧
    front.size = Internal.logicalSize ∧
    Internal.matchesHeader vk c front = true ∧
    (q0Q,a) ∈ L ∧ (digestBytes a ++ (front.extract 0 120).extract 0 56,st) ∈ L ∧
    Packed674.Wire.Anchored L st ∧
    Packed674.Wire.Success L (Trial.trialSeed .first)
      {pi := logical,st,k := Internal.packedSize,path := Internal.packedSize+13256} initial u ∧
    SharedChain.View logical front (logicalPrefix logical front) ∧
    SharedChain.target (replayPrefix c pi) = SharedChain.target (logicalPrefix logical front) ∧
    let x := Internal.frontClaim r front
    Packed674.Wire.Anchored L last.st ∧
    (∀ k : NS → OProg Bool, (k last).runLog L = some true →
      (driveN front [] Internal.schedule (BEEP.Grid.privateStart u) k).runLog L = some true) ∧
    last.off = front.size ∧ last.buf.isEmpty = true ∧ liveOk = true ∧
    Internal.capture c front last.acc.reverse = some (r,[]) ∧
    Trial.Run (pi.extract PolyLog.tokenAt (PolyLog.tokenAt+32)) L {pi := logical,st,k := Internal.packedSize,path := Internal.packedSize+13256}
      u {u with st := last.st,pending := last.buf} x.v initial eq e ∧
    SharedChain.At L (logicalPrefix logical front) 152 last.st ∧
    SharedChain.HistoryAt L (logicalPrefix logical front) logical e ∧
    (∀ k, SharedChain.Captured L (replayPrefix c pi) (SharedChain.startAt k) (Input.blocks e k)) ∧
    LoadedChallenges c pi L e ∧
    eq.alphas.toList.length = 12 ∧ 97 ≤ eq.poly.size ∧
    project14 x eq = eq.required


attribute [local irreducible] Compact.eval liveOk Internal.expand Internal.unpack Trial.trialOpening14 Internal.capture Internal.schedule P17B Lvm6.V.driveN Trial.trialSeed Internal.OpeningTrace project14 Internal.frontClaim Internal.verify
theorem executed {L : Log} {vk c : Digest} {pi : Proof}
    (valid : layout vk c pi = true) (accepted : (Internal.verify vk c pi).runLog L = some true)
    (clean : ¬FullBad L) : Executed L vk c pi := by
  obtain ⟨_,logical,restore,run⟩ := Internal.unpacked accepted
  obtain ⟨room,front,a,st,u,initial,expand,size,hdr,q₀,q₁,anchor,seeded,rest⟩ := Internal.start_ok run
  obtain ⟨last,r,eq,t,anchored,walk,off,empty,live,capture,opened,check⟩ := Internal.after_seed rest
  obtain ⟨len,same,_⟩ := layout_spec valid restore expand
  have trace := Internal.opening_trace opened
  have al := anchored (BEEP.TrialProof.seed_run seeded anchor).1
  let i : Packed674.Wire.Cursor := {pi := logical,st,k := Internal.packedSize,path := Internal.packedSize+13256}
  let l := {u with st := last.st,pending := last.buf}
  have first : BEEP.TrialProof.Seeded L 0 initial i u := ⟨seeded,anchor⟩
  obtain ⟨e,run,_⟩ := Trial.execution (c := l) first al trace
  have room : 15080 ≤ logical.size := le_trans (by decide) room
  have view := SharedChain.virtual_view (π := logical) (front := front) (by omega) size
  have unique : (L.map Prod.fst).Nodup := Classical.byContradiction fun hn => clean (.inl hn)
  obtain ⟨mix,hv,atStart⟩ := SharedChain.starting view unique q₀ q₁ seeded walk empty al run
  have replay := SharedChain.history view run hv atStart
  have sameTarget := congrArg SharedChain.target same
  exact ⟨len,logical,front,a,st,u,initial,last,r,eq,e,restore,expand,size,hdr,q₀,q₁,
    anchor,seeded,view,sameTarget,
    al,walk,off,empty,(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp live).1).1,
    capture,run,mix,replay,replay.captured sameTarget,
    load_challenges len clean (replay.captured sameTarget),check⟩

end Packed674.Columns14.PrivateEntry
end ScopePrivateExecuted

section ScopePrivateBytes

-- Seed observations from SharedTrail.
namespace Packed674.BEEP.TrialProof
open RecursionFast Lvm Packed674.Wire Packed674.Columns14
variable {L : Log} {c t : Cursor}
theorem seed_logged {l : Layer} {initial : Digest × Array Sample}
    (h : Success L (Trial.trialSeed l) c initial t) :
    c.k + 40 ≤ c.pi.size ∧ ∃ i : Nat, ∃ d, L[i]? = some (seedQuery c,d) ∧ ticket d < fee (Trial.seedPrice l) := by
  unfold Trial.trialSeed at h
  obtain ⟨cap,u,hcap,h⟩ := success_bind h
  obtain ⟨z,v,hz,_⟩ := success_bind h
  obtain ⟨_,rfl,_,rfl⟩ := take_ok hcap
  obtain ⟨hn,mem,pass,_⟩ := group_ok hz
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp mem
  refine ⟨by simpa only [Nat.add_assoc] using hn,i,v.st,?_,?_⟩
  · simpa only [seedQuery,Nat.add_assoc] using hi
  · cases l <;> exact pass

theorem seed_root {l : Layer} {initial : Digest × Array Sample}
    (h : Success L (Trial.trialSeed l) c initial t) : initial.1 = seedRoot c := by
  unfold Trial.trialSeed at h
  obtain ⟨cap,u,hcap,h⟩ := success_bind h
  obtain ⟨_,_,_,h⟩ := success_bind h
  obtain ⟨_,_,_,h⟩ := success_bind h
  obtain ⟨_,_,_,h⟩ := success_bind h
  obtain ⟨ss,v,_,h⟩ := success_bind h
  have eq := (take_ok hcap).2.1
  change some (some ((Vector.ofFn fun i : Fin 32 => cap[i.val]!),ss),v) = some (some initial,t) at h
  have e := Option.some.inj (congrArg Prod.fst (Option.some.inj h))
  exact (congrArg Prod.fst e).symm.trans (by rw [eq]; rfl)

end Packed674.BEEP.TrialProof

-- Adapted from SharedBytes. The verifier restores 96 header bytes before decoding.
namespace Packed674.Columns14.JointInput
open RecursionFast Lvm Packed674.Wire Machine
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
variable {pi logical : Proof} {k : Fin 3}

def Slices (pi logical : Proof) := 19638 ≤ pi.size ∧ PrivateEntry.sameSlices pi logical = true

theorem Slices.eq (h : Slices pi logical) (k : Fin 3) :
    pi.extract (rootOffset k) (rootOffset k+32) = logical.extract (rootOffset k+96) (rootOffset k+96+32) ∧
    (k = 2 ∨ PrivateEntry.highSlice pi k = logical.extract (highOffset k+96) (highOffset k+96+64)) := by
  have ok := h.2
  simp only [PrivateEntry.sameSlices,PrivateEntry.slice,List.all_eq_true,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at ok
  exact ok k (List.mem_finRange k)
theorem high_view (k : Fin 3) (i : Nat) (hi : i < 4) (hp : 19638 ≤ pi.size) :
    readE (PrivateEntry.highSlice pi k) (16*i) = highDatum pi k i := by
  have len : highOffset k + 64 ≤ pi.size := le_trans (by fin_cases k <;> decide) hp
  unfold PrivateEntry.highSlice highDatum
  dsimp only
  by_cases mode : k = 0 ∧ PrivatePrefix.literalFlag pi ≠ 0
  · rw [ite_eq_left mode]
    let first := pi.extract (highOffset k) (highOffset k+48)
    let last := ByteArray.mk (Array.replicate 16 0)
    have n : first.size = 48 := by unfold first; rw [ByteArray.size_extract]; omega
    have m : last.size = 16 := rfl
    have t : (first ++ last).size = 64 := by rw [ByteArray.size_append,n,m]
    by_cases endWord : i = 3
    · subst i
      rw [ite_eq_left ⟨mode.1,mode.2,rfl⟩]
      have tail := readE_slice (first ++ last) 48 64 0 t.ge (by decide)
      rw [Lvm6.CompactB.ByteArray.extract_append_right_exact _ _ _ _ (by omega),n] at tail
      change readE (last.extract 0 16) 0 = readE (first ++ last) 48 at tail
      rw [← m,ByteArray.extract_zero_size] at tail
      exact tail.symm.trans (show readE last 0 = 0 by decide +kernel)
    · rw [ite_eq_right (fun h => endWord h.2.2)]
      have start := readE_slice (first ++ last) 0 48 (16*i) (by omega) (by omega)
      rw [Lvm6.CompactB.ByteArray.extract_append_left_exact _ _ _ _ n.ge,Nat.zero_add] at start
      have initialSlice : first.extract 0 48 = first := by rw [← n,ByteArray.extract_zero_size]
      rw [initialSlice] at start
      exact start.symm.trans (readE_slice pi (highOffset k) (highOffset k+48)
        (16*i) (by omega) (by omega))
  · rw [ite_eq_right mode,ite_eq_right (fun h => mode ⟨h.1,h.2.1⟩)]
    exact readE_slice pi (highOffset k) _ _ len (by omega)

theorem restored_high (h : Slices pi logical) (k : Fin 3) (early : k ≠ 2) :
    HighBytes k pi (BEEP.highFour (logical.extract (highOffset k+96) (highOffset k+96+64))) := by
  rw [← (h.eq k).2.resolve_left early]
  refine ⟨le_trans (by fin_cases k <;> decide) h.1,h.1,?_⟩
  intro i hi
  rw [highCount,ite_eq_right early] at hi
  unfold highE BEEP.highFour
  rw [getElem!_pos _ i (by rw [Array.size_ofFn]; exact hi),Array.getElem_ofFn,high_view k i hi h.1]

theorem restored_root (h : Slices pi logical) (u : Cursor)
    (hu : u.pi = logical) (off : u.k = rootOffset k+96) :
    RootBytes k pi (seedRoot u) := by
  refine ⟨⟨{u with pi := pi,k := rootOffset k},rfl,rfl,?_,?_⟩⟩
  · change rootOffset k + 32 ≤ pi.size
    exact le_trans (by fin_cases k <;> decide) h.1
  · simp only [seedRoot,hu,off,(h.eq k).1]
end Packed674.Columns14.JointInput

namespace Packed674.Columns14.Trial
open RecursionFast Lvm Lvm.FS Packed674.Wire Machine Machine.PolyLog
open Reader (PartialOpening rawTail tailPoly)
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
variable {L : Log} {i j c t : Cursor} {s z : PartialOpening} {k next : Fin 3}
  {e : BEEP.Early} {π logical : Proof}
theorem EarlyAt.layout (h : EarlyAt L k next s z i j c t e)
    (restore : JointInput.Slices π logical) (a : Anchored L c.st)
    (file : c.pi = logical) (offset : c.k + 816 = JointInput.highOffset k+96)
    (early : k ≠ 2) (link : JointInput.highOffset k + 64 = JointInput.rootOffset next) :
    JointInput.HighBytes k π e.tail ∧ JointInput.RootBytes next π z.next.1 ∧
    t.pi = logical ∧ Anchored L t.st ∧ t.k = c.k + (if k = 0 then 4360 else 4104) := by
  obtain ⟨u,v,fold,read,seed⟩ := h.link
  obtain ⟨au,pu,ku,_⟩ := BEEP.TrialProof.folds_run fold.run a
  obtain ⟨_,high,_,hv⟩ := take_ok read
  have off : u.k = JointInput.highOffset k+96 := ku.trans offset
  have fv : v.pi = logical := by rw [hv]; exact pu.trans file
  have ov : v.k = JointInput.rootOffset next+96 := by rw [hv]; dsimp; omega
  have root := JointInput.restored_root restore v fv ov
  rw [← BEEP.TrialProof.seed_root seed.source.1] at root
  obtain ⟨aw,pw,kw,_⟩ := BEEP.TrialProof.seed_run seed.source.1 seed.source.2
  obtain ⟨_,mem,_,_,pt,kt,_⟩ := group_ok h.group
  refine ⟨?_,root,?_,⟨_,h.auth.finish.extend _,mem⟩,?_⟩
  · have hi := JointInput.restored_high restore k early
    rw [pu,file,off] at high
    unfold BEEP.Early.tail BEEP.highFour
    rw [high]
    exact hi

  · obtain ⟨n,auth⟩ := h.auth.run
    have ne : (tree k == .last) = false := by fin_cases k <;> first | decide | contradiction
    rw [pt,← fv,← pw]
    exact (SharedChain.counters ne h.auth.anchor ⟨_,h.auth.mem,auth⟩).1
  · obtain ⟨n,auth⟩ := h.auth.run
    rw [hv] at kw
    change e.request.cursor.k = u.k + 64 + 136 at kw
    have ne : (tree k == .last) = false := by fin_cases k <;> first | decide | contradiction
    have step := (SharedChain.counters ne h.auth.anchor ⟨_,h.auth.mem,auth⟩).2.1
    fin_cases k
    · change e.groupStart.k = e.request.cursor.k + 8 + 13*256 at step
      change t.k = c.k + 4360
      omega
    · change e.groupStart.k = e.request.cursor.k + 8 + 12*256 at step
      change t.k = c.k + 4104
      omega
    · contradiction
structure Bytes (L : Log) (π : Proof) (initial : Digest × Array Sample) (e : BEEP.Execution) : Prop where
  root₀ : JointInput.RootBytes 0 π initial.1
  root₁ : JointInput.RootBytes 1 π e.a.1.1
  root₂ : JointInput.RootBytes 2 π e.b.1.1
  high₀ : JointInput.HighBytes 0 π e.first.tail
  high₁ : JointInput.HighBytes 1 π e.middle.tail
  high₂ : Source 2 π L e.poly

theorem Run.layout {initial : Digest × Array Sample} {target : FE2} {eq : Equation}
    {exec : BEEP.Execution} (clean : ¬FullBad L) (h : Run (π.extract tokenAt (tokenAt+32)) L i j c target initial eq exec)
    (restore : JointInput.Slices π logical) (seed : BEEP.TrialProof.Seeded L 0 initial i j)
    (fi : i.pi = logical) (oi : i.k = 3864)
    (a : Anchored L c.st) (file : c.pi = logical) (offset : c.k = 4000) :
    Bytes L π initial exec := by
  have root := JointInput.restored_root (k := 0) restore i fi oi
  rw [← BEEP.TrialProof.seed_root seed.source.1] at root
  obtain ⟨_,_,_,hu⟩ := take_ok h.answers
  obtain ⟨_,mem,_,_,pv,kv,_⟩ := group_ok h.mix
  have au : Anchored L exec.u.st := by rw [hu]; exact a
  have av : Anchored L exec.v.st := ⟨_,au.extend _,mem⟩
  rw [hu] at pv kv
  change exec.v.k = c.k + 48 + 8 at kv
  obtain ⟨x,y,m,n,ex,ey,first,middle,last⟩ := h.stages
  obtain ⟨high₀,root₁,pw,aw,kw⟩ := first.layout restore av (pv.trans file)
    (by change _ = 4872; omega) (by decide) rfl
  change exec.i.k = exec.v.k + 4360 at kw
  obtain ⟨high₁,root₂,pz,az,kz⟩ := middle.layout restore aw pw
    (by change _ = 9232; omega) (by decide) rfl
  change exec.j.k = exec.i.k + 4104 at kz

  obtain ⟨d,ss,high,raw,v,fold,read,cur,logged,_,poly,_⟩ := last.fold
  refine ⟨root,by rw [ex]; exact root₁,by rw [ey]; exact root₂,high₀,high₁,?_⟩
  unfold BEEP.Execution.poly
  rw [poly]
  have source := Internal.source_tail (le_trans (by decide) restore.1) clean logged
  rw [Source,ite_eq_left rfl] at source ⊢
  obtain ⟨len,nd,j,sz,tok,data⟩ := source
  refine ⟨len,nd,j,sz,tok,fun i hi => (data i hi).trans ?_⟩
  unfold highE tailPoly terminalPad rawTail
  rw [getElem!_pos _ i (by rw [Array.size_ofFn]; omega),Array.getElem_ofFn]
  simp only [hi,ite_true]
end Packed674.Columns14.Trial

namespace Packed674.Columns14.PrivateEntry
open RecursionFast Lvm Lvm.T Lvm.Bip Lvm.FS Machine
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 15000
attribute [local irreducible] Internal.verify layout Internal.unpack Internal.expand
  Internal.frontClaim Internal.capture SharedChain.stage

theorem accepted_inputs {vk c : Digest} {pi : Proof} {L : Log}
    (hb : Lvm6.Cert.isB pi = true) (accepted : (dispatch vk c pi).runLog L = some true)
    (clean : ¬FullBad L) :
    19638 ≤ pi.size ∧ ∃ initial e, Trial.Bytes L pi initial e ∧
      Input.TrialCaptured c pi L e ∧ LoadedChallenges c pi L e := by
  obtain ⟨_,_,valid,ok⟩ := terminal_accepted hb accepted
  obtain ⟨len,logical,front,a,st,u,initial,last,r,eq,e,dec,exp,_,_,_,_,anchor,
    seeded,_,_,al,_,_,_,_,_,run,_,_,history,loads,_⟩ := executed valid ok clean
  have slices : JointInput.Slices pi logical := ⟨len,(layout_spec valid dec exp).2.2⟩
  obtain ⟨_,pu,ku,_⟩ := BEEP.TrialProof.seed_run seeded anchor
  exact ⟨len,initial,e,Trial.Run.layout clean run slices ⟨seeded,anchor⟩ rfl rfl al pu ku,
    history,loads⟩

end Packed674.Columns14.PrivateEntry
end ScopePrivateBytes
