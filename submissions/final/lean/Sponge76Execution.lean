import Sponge76Decode
import Child76Facts
import BitValue76
section
namespace Trial.Entry.Capture.Sponge
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset
open LeanVM.Parameters Lvm6.Ring32 Lvm6.Ring Lvm6.KBB
open Packed674 Packed674.Columns14.Internal Packed674.Unified.Terminal
open Packed674.Unified.Terminal.Grid Tables Placement Packed674.BEEP
open Lvm6.K LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
noncomputable section
variable (z : Idx → E2)
open LeanVM.Semantics LeanVM.Protocol.KeccakGkr
open RecursionFast.Keccak Lvm.KSponge Lvm.KG
def valid : Prop :=
  RegionValidB 12 (spongeColumn z) ∧ OutRel29 12 25 (spongeColumn z) (outWord z)
def extendedOut (i l : Nat) : K :=
  if i < 2560 then outWord z l i
  else LeanVM.Protocol.KeccakGkr.laneWord (keccakF1600 (inState 12 (spongeColumn z) 0 i)) l
def rowState := yState (extendedOut z)
theorem relation (good : valid z) :
    SpongeRel 12 (spongeColumn z) (extendedOut z) (msgWord z) continuation where
  out i _ l hl := by
    unfold extendedOut
    split
    · exact good.2 l hl i (by omega)
    · rfl
  link i hi l hl := by
    rw [show 2^12=(4096:Nat) by decide,spongeColumn,inputCol_at _ _ _ _ hi,ite_eq_left hl]
    unfold inputWord previousWord
    by_cases h : continuation i = true
    · have lt : i-1 < 2560 := by
        simp only [continuation,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
        omega
      simp only [h,extendedOut,lt,↓reduceIte]
    · simp [h]
  cont0 := rfl
theorem signature_row (good : valid z) (r : Nat) (hr : r < 449) :
    BlockPerm (xorMsg (if 400 ≤ r ∧ r < 431 then rowState z (2038+r-1) else zeroSt)
      (msgBytes (msgWord z) (2038+r))) (rowState z (2038+r)) := by
  have h := row_perm 12 _ _ _ _ (relation z good) (i := 2038+r) (by omega)
  have hc : continuation (2038+r) = true ↔ 400 ≤ r ∧ r < 431 := by
    simp only [continuation,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    omega
  simpa only [prevState,hc,rowState] using h
theorem parent_message (l : Nat) : msgWord z 2487 l = parentInput z l := by
  have a : ¬ (0 ≤ 2487 ∧ 2487 < (if l < 14 then 2038 else 2037 : Nat)) := by
    split <;> decide
  simp only [msgWord,messageData,region,ite_eq_right a,
    ite_eq_right (by decide : ¬ (2038 ≤ 2487 ∧ 2487 < 2038+449)),
    ite_eq_right (by decide : ¬ (2037 ≤ 2487 ∧ 2487 < 2037+1)),
    ite_eq_left (by decide : 2487 ≤ 2487 ∧ 2487 < 2487+1),zero_add]
theorem state_shift (i : Nat) (hi : i < 2) :
    Placement.st (parentStack z) (2499+i) = rowState z (2485+i) := by
  apply Vector.ext
  intro l hl
  simp only [Placement.st,rowState,yState,Vector.getElem_ofFn,Placement.Y,
    ite_eq_left (by omega : 2499+i < 2560),extendedOut,ite_eq_left (by omega : 2485+i < 2560),
    outWord,stateWord,min_eq_left (by omega : 2485+i ≤ 2559)]
  unfold unpackStack32 parentStack yAddr states Placement.rows
  rw [show 2*((25*(6-1)+l)*2560+(2499+i))-28=2*(2560*(25*5+l)+(2485+i)) by omega,
    show 2*((25*(6-1)+l)*2560+(2499+i))+1-28=2*(2560*(25*5+l)+(2485+i))+1 by omega]
theorem parent_input (i : Nat) (hi : i < rate) :
    msgBytes (msgWord z) 2487 i =
      parentBytes (stDigest (rowState z 2485)) (stDigest (rowState z 2486)) i := by
  rw [← state_shift z 0 (by decide),← state_shift z 1 (by decide),
    ← Packed674.Shared.PrivateGrid.parent_input _ i hi,msgBytes,parent_message]
  rfl
theorem parent_node (good : valid z) :
    stDigest (rowState z 2487) =
      nodeStmt (stDigest (rowState z 2485)) (stDigest (rowState z 2486)) := by
  have perm := row_perm 12 _ _ _ _ (relation z good) (i := 2487) (by decide)
  rw [prevState,ite_eq_right (by decide : ¬ continuation 2487 = true)] at perm
  refine nodeStmt_block _ _ _ _ ?_ ?_ ?_ ?_ perm
  · rw [parent_input z 0 (by decide)]
    rfl
  · intro j hj
    rw [parent_input z _ (by unfold rate; omega),parentBytes,ite_eq_right (by omega),
      ite_eq_left (by omega)]
    simp only [show 1+j-1=j by omega,Nat.mod_eq_of_lt hj]
  · intro j hj
    rw [parent_input z _ (by unfold rate; omega),parentBytes,ite_eq_right (by omega),
      ite_eq_right (by omega),ite_eq_left (by omega)]
    simp only [show 33+j-33=j by omega,Nat.mod_eq_of_lt hj]
  · intro j hj h
    rw [parent_input z _ h,parentBytes,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
end
end Trial.Entry.Capture.Sponge
end
section
namespace Trial.Entry.Capture.Sponge
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset
open LeanVM.Parameters Lvm6.Ring32 Lvm6.Ring Lvm6.KBB
open Packed674 Packed674.Columns14.Internal Packed674.Unified.Terminal
open Packed674.Unified.Terminal.Grid Tables Placement Packed674.BEEP
open Lvm6.K LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
noncomputable section
variable (z : Idx → E2)
open Lvm.ASM Lvm.KG Lvm.KSponge RecursionFast.Keccak
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Whir.Sound
def protocol (R : Prop) :
    Spec SPB.spongeBodyB (fun _ => ¬ (valid z ∧ R))
      (fun sp _ => SpongeShapeB 12 sp ∧ ¬ (SpongeClaimsB 12 25 (spongeColumn z) (outWord z) sp ∧ R))
      Params17BS.εIB_enn 0 0 :=
  (spongeSpecMulti 12 25 (by decide) (by decide) (by decide)
    (fun _ => (Set.univ : Set Unit)) (fun _ _ _ => rfl) (fun _ => by simp)
    (fun _ => spongeColumn z) (fun _ => outWord z) (fun _ => R)).some.mono
    (fun _ hp _ _ ⟨mid,out,r⟩ => hp ⟨⟨mid,out⟩,r⟩)
    (fun _ _ hp => ⟨hp.1,hp.2 () (Set.mem_univ _)⟩)
    Params17BS.eps25_le_εIB le_rfl le_rfl
theorem trace_word (r l : Nat) (hl : l < 17) (h : 17*r+l < 34643) :
    msgWord z r l = unpackStack32 (Bridge.unpack z) (950272+17*r+l) := by
  have hr : r < (if l < 14 then 2038 else 2037 : Nat) := by split <;> omega
  unfold msgWord messageData region
  rw [ite_eq_left (by omega : 0 ≤ r ∧ r < 0+(if l < 14 then 2038 else 2037 : Nat)),
    ite_eq_right (by omega : ¬ (2038 ≤ r ∧ r < 2038+449)),
    ite_eq_right (by omega : ¬ (2487 ≤ r ∧ r < 2487+1)),Nat.sub_zero,add_zero,add_zero]
  split
  · rw [traceLane,ite_eq_right (by omega),ite_eq_right (by omega),add_zero]
  · rw [add_zero]
def traceWords (i : Nat) := K.lane (unpackStack32 (Bridge.unpack z) (950272+i))
def traceStream :=
  List.ofFn fun i : Fin 277144 =>
    (traceWords z (i.val/8) >>> (8*(i.val%8)).toUInt64).toUInt8
theorem trace_stream :
    streamOf (msgBytes (msgWord z)) 277144 = traceStream z := by
  unfold streamOf traceStream
  apply congrArg List.ofFn
  funext i
  have hi := i.isLt
  simp only [msgBytes,rate,traceWords]
  rw [trace_word z _ _ (by omega) (by omega),
    show 950272+17*(i.val/136)+i.val%136/8=950272+i.val/8 by omega,
    show i.val%136%8=i.val%8 by omega]
theorem trace_pad_word (l : Nat) (hl : 14 ≤ l) :
    msgWord z 2037 l = traceLane l := by
  simp only [msgWord,messageData,region,ite_eq_right (not_lt.mpr hl),
    ite_eq_right (by decide : ¬ (0 ≤ 2037 ∧ 2037 < 0+2037)),
    ite_eq_right (by decide : ¬ (2038 ≤ 2037 ∧ 2037 < 2038+449)),
    ite_eq_right (by decide : ¬ (2487 ≤ 2037 ∧ 2037 < 2487+1)),
    ite_eq_left (by decide : 2037 ≤ 2037 ∧ 2037 < 2037+1),zero_add,add_zero]
theorem trace_pad : PadOk (msgBytes (msgWord z)) 277144 := by
  have bytes : ∀ i : Fin 24, msgBytes (fun _ => traceLane) 2037 ((277144+i.val)%136) =
      padAt 277144 (277144+i.val) := by decide
  intro p lo hi
  change p < 277168 at hi
  have h := bytes ⟨p-277144,by omega⟩
  dsimp only at h
  rw [show 277144+(p-277144)=p by omega] at h
  rw [← h,show p/rate=2037 by unfold rate; omega,msgBytes,
    trace_pad_word z _ (by unfold rate; omega)]
  rfl
theorem trace_digest (good : valid z) (tr : Trace)
    (encoded : traceStream z = tagTrace :: traceBytes tr) :
    stDigest (rowState z 2037) = traceDigest tr := by
  refine traceDigest_of_KS 12 _ _ _ _ (relation z good) 277144 (by decide) ?_ (trace_pad z)
    tr ((trace_stream z).trans encoded)
  intro i hi hu
  change i < 2038 at hu
  simp [continuation,show 1 ≤ i by omega,hu]
end
end Trial.Entry.Capture.Sponge
end
section
namespace Trial.Entry.Capture.Sponge
open Packed674 Packed674.BEEP
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol hiding Digest
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Typed Lvm.Har Lvm.E2V Lvm.QSig Lvm.QLink
open Lvm.Bits Lvm.BitsTab Lvm.Wots Lvm.KSponge
open Lvm6 Lvm6.Q Lvm6.QK Lvm6.QC Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Node.Asm Lvm6.Node.BitsS
open Lvm6.Ty (TInst6 WiringRelE NoE3 wiringRelE_iff)
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Rel Lvm6.Inner4Ary.Phases
open Lvm6.Inner4Ary.Link4 Lvm6.Inner4Ary.SpD8 Lvm6.Inner4Ary.Ty2 Lvm6.Inner4Ary.Whir4Ext
open Lvm6.SPB Lvm6.Tower32 Lvm6.Inner4Ary.Node Lvm6.NodeB
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
noncomputable section
variable (z : Idx → E2)
theorem signature_message (r l : Nat) (hr : r < 449) :
    msgWord z (2038+r) l = unpackStack32 (Bridge.unpack z) (1015868+512*l+r) := by
  have h : ¬ (0 ≤ 2038+r ∧ 2038+r < 0+(if l < 14 then 2038 else 2037 : Nat)) := by
    split <;> omega
  unfold msgWord messageData region
  rw [ite_eq_right h,ite_eq_left (by omega : 2038 ≤ 2038+r ∧ 2038+r < 2038+449),
    ite_eq_right (by omega : ¬ (2037 ≤ 2038+r ∧ 2038+r < 2037+1)),
    ite_eq_right (by omega : ¬ (2487 ≤ 2038+r ∧ 2038+r < 2487+1)),Nat.add_sub_cancel_left,
    zero_add,add_zero,add_zero]
structure SignatureWiring (v : Nat → FK) : Prop where
  x : ∀ r < 449, ∀ l < 17,
    v (sigI4.xs + 17*r+l) = FK.ofBF64 (unpackStack32 (Bridge.unpack z) (1015868+512*l+r))
  y : ∀ r < 449, ∀ l < 4,
    v (sigI4.ys + 4*r+l) = FK.ofBF64 (outWord z l (2038+r))
  md : ∀ l < 4, v (sigI4.md+l) = FK.ofBF64 (outWord z l 2037)
variable {v : Nat → FK}
theorem md_eq (h : SignatureWiring z v) :
    digAt v sigI4.md = stDigest (rowState z 2037) := by
  apply Lvm6.QK.W.digAt_of_cells6 (Yt := extendedOut z) (i := 2037)
  simpa only [extendedOut,ite_eq_left (by decide : 2037 < 2560)] using h.md
theorem sig_inputs (s : valid z) (h : SignatureWiring z v) :
    SigKSin sigI4 v := by
  have hx : ∀ a r, r < 449 →
      xorMsg a (laneByte (lanesW v fun l => sigI4.xs + 17*r+l)) =
        xorMsg a (Lvm.KG.msgBytes (msgWord z) (2038 + r)) := by
    intro a r hr
    have e : rateArr (laneByte (lanesW v fun l => sigI4.xs + 17*r+l)) =
        rateArr (Lvm.KG.msgBytes (msgWord z) (2038 + r)) := by
      unfold rateArr
      refine congrArg Array.ofFn (funext fun j => ?_)
      have hj : j.val < 136 := j.2
      simp only [laneByte, lanesW, Lvm.KG.msgBytes, signature_message z r _ hr, h.x r hr (j.val / 8) (by omega)]
      rfl
    simp only [xorMsg, e]
  have dy : ∀ r < 449, digAt v (sigI4.ys + 4*r) = stDigest (rowState z (2038 + r)) := by
    intro r hr
    apply Lvm6.QK.W.digAt_of_cells6 (Yt := extendedOut z) (i := 2038 + r)
    simpa only [extendedOut, show 2038 + r < 2560 by omega, ↓reduceIte] using h.y r hr
  have single : ∀ r < 449, ¬ (400 ≤ r ∧ r < 431) →
      OneHash v (fun l => sigI4.xs + 17*r+l) (sigI4.ys + 4*r) := by
    intro r hr hn
    have hw := signature_row z s r hr
    rw [ite_eq_right hn] at hw
    exact ⟨_, by rw [hx _ _ hr]; exact hw, dy r hr⟩
  refine ⟨fun r hr => single r (by omega) (by omega), ?_, fun t ht => ?_,
    single 447 (by decide) (by decide), single 448 (by decide) (by decide)⟩
  · refine ⟨fun u => if u = 0 then zeroSt else rowState z (2038 + (399+u) - 1),
      fun u => rowState z (2038 + (399+u)), rfl, fun u hu => ?_, fun u hu => ?_, ?_⟩
    · have hw := signature_row z s (399+u) (by omega)
      rw [hx _ _ (by omega)]
      dsimp only
      by_cases h0 : u = 0
      · rw [ite_eq_left h0]
        rwa [ite_eq_right (by omega)] at hw
      · rw [ite_eq_right h0]
        rwa [ite_eq_left (by omega)] at hw
    · simp only [Nat.add_one_ne_zero, ↓reduceIte]
      exact congrArg (rowState z) (by omega)
    · exact dy 430 (by decide)
  · rw [show sigI4.yc + 4*(t+1) = sigI4.ys + 4*(431+t) by simp only [sigI4]; omega]
    exact single _ (by omega) (by omega)
theorem signature_inputs (s : valid z) (h : SignatureWiring z v) (tr : Trace)
    (enc : traceStream z = tagTrace :: traceBytes tr) :
    SigKSin sigI4 v ∧ digAt v sigI4.md = traceDigest tr :=
  ⟨sig_inputs z s h,(md_eq z h).trans (trace_digest z s tr enc)⟩
end
end Trial.Entry.Capture.Sponge
end
section
namespace Trial.Entry.Capture.Sponge
open RecursionFast LeanVM.Parameters Lvm Lvm.Loop Lvm.Loop.Build Lvm.QSig Lvm.KSponge Lvm.QLink
open Lvm.Typed Lvm.Bits Lvm.BitsTab Lvm6 Lvm6.Q Lvm6.Node Lvm6.Node.Dep Lvm6.Inner4Ary
open Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Node Lvm6.Inner4Ary.Link4 Lvm6.V
open Packed674 Packed674.Unified Packed674.Unified.Terminal Packed674.Columns14.Internal
open Lvm6.Inner4Ary.Ty2 Lvm6.Tower32 Lvm.E2V
set_option autoImplicit false
set_option maxHeartbeats 260000
set_option maxRecDepth 8192
noncomputable section
attribute [local irreducible] sigSpecsW gPre qsigW digWordK
variable (z : Idx → E2)
theorem digest_eq (stmt : Digest)
    (h : ∀ l < 4, unpackStack32 (Bridge.unpack z) (cell l 2487) = (digWordK stmt l).toBF64) :
    stmt = stDigest (rowState z 2487) := by
  let v := fun i => digWordK stmt i
  have a : digAt v 0 = stmt := by
    apply digAt_of_digWordK
    intro l _
    simp [v]
  rw [← a]
  apply Lvm6.QK.W.digAt_of_cells6 (Yt := extendedOut z) (i := 2487)
  intro l hl
  have e : extendedOut z 2487 l = unpackStack32 (Bridge.unpack z) (cell l 2487) := by
    rw [extendedOut,ite_eq_left (by decide : 2487 < 2560),outWord,stateWord,cell,
      Nat.mul_comm 2560]
    rfl
  simp [e,h l hl,v]
theorem child_outputs {v : Nat → FK} (w : SignatureWiring z v)
    (e : ∀ i < 8, v (12+i) = v (sigI4.ys+4*447+i)) :
    digAt v 12 = stDigest (rowState z 2485) ∧ digAt v 16 = stDigest (rowState z 2486) := by
  constructor
  · apply Lvm6.QK.W.digAt_of_cells6 (Yt := extendedOut z) (i := 2485)
    intro l hl
    rw [e _ (by omega)]
    exact w.y 447 (by decide) l hl
  · apply Lvm6.QK.W.digAt_of_cells6 (Yt := extendedOut z) (i := 2486)
    intro l hl
    rw [show 16+l = 12+(4+l) by omega,e _ (by omega),
      show sigI4.ys+4*447+(4+l) = sigI4.ys+4*448+l by omega]
    exact w.y 448 (by decide) l hl
theorem child_cells {c : Ctx} {M : Mem} {I : SigIn} {p : Ptr}
    (h : Ok c M (Trial.header Trial.Replay.cfg I) p) (flag : M.k I.flag = 1) :
    ∀ i < 8, M.k (12+i) = M.k (I.ys+4*447+i) := by
  unfold Trial.header at h
  obtain ⟨_,h,_⟩ := Lvm.QSig.ok_bind' h
  obtain ⟨_,h,_⟩ := Lvm.QSig.ok_bind' h
  obtain ⟨_,_,h⟩ := ok_bind h
  obtain ⟨_,_,h⟩ := ok_bind h
  obtain ⟨_,_,h⟩ := ok_bind h
  obtain ⟨_,_,h⟩ := ok_bind h
  obtain ⟨_,h,_⟩ := Lvm.QSig.ok_bind' h
  obtain ⟨_,h,_⟩ := Lvm.QSig.ok_bind' h
  obtain ⟨_,_,h⟩ := ok_bind h
  obtain ⟨_,_,h⟩ := ok_bind h
  obtain ⟨_,hy,_⟩ := ok_bind h
  intro i hi
  obtain ⟨_,e⟩ := ok_forN hy i hi
  simp only [hdrLaneC,← Nat.add_assoc] at e
  exact assertEqKK_spec e.1 e.2 flag
open Trial.Entry.DynamicMatrix.Child
open Trial.Entry.Child76 (Satisfied76 HeaderFacts76 head76 packet)
theorem authenticate {a b : Array Nat} {ly : Lay} {u : Nat → FK}
    (sat : Satisfied76 a b ly u)
    (flag : (memOf ly u).k (pbC+1) = 1)
    (s : valid z) (w : SignatureWiring z (memOf ly u).k)
    (enc : traceStream z = tagTrace :: traceBytes (packet (memOf ly u)).tr) :
    let M := memOf ly u
    HeaderFacts76 M sigI4 ∧
    stDigest (rowState z 2487) = nodeStmt (digAt M.k 12) (digAt M.k 16) ∧
    SigOk (head76 M).vk (traceDigest (packet M).tr) (packet M).σ = true := by
  obtain ⟨ks,md⟩ := signature_inputs z s w _ enc
  have facts := sat.header flag ks
  obtain ⟨_,_,⟨_,hs,_⟩,_⟩ := Child76.circuit sat.main
  obtain ⟨x,y⟩ := child_outputs z w (child_cells hs flag)
  exact ⟨facts,by rw [x,y,parent_node z s],Child76.signature facts md⟩
open Lvm6.QK Lvm6.QD
def StreamWiring (M : Mem) : Prop :=
  ∀ i < 34643, M.k (sbC+i) = FK.ofBF64 (unpackStack32 (Bridge.unpack z) (950272+i))
theorem byte_eq {M : Mem} (hw : StreamWiring z M) (p : Nat) (hp : p < 277144) :
    (traceWords z (p/8) >>> (8*(p%8)).toUInt64).toUInt8 = (wordsBytes (wsOf M)).getD p 0 := by
  have hb : p%8 < 8 := Nat.mod_lt _ (by decide)
  have hc := (laneK_wsOf M (j := p/8) (by omega)).trans (hw _ (by omega))
  have hl : lw (wsOf M) (p/8) =
      (unpackStack32 (Bridge.unpack z) (950272+p/8)).toBitVec.toNat := by
    rw [← laneK_val,hc]
    rfl
  conv_rhs => rw [← Nat.div_add_mod p 8]
  rw [byte_of_lane _ _ _ hb,toUInt8_mod,hl]
  exact Lvm6.QK.W.byteW_lane6 _ hb
theorem encoded {M : Mem} {a b : Array Nat} (h : Child76.Trace M a b) (hw : StreamWiring z M) :
    traceStream z = tagTrace :: traceBytes (packet M).tr := by
  refine Eq.trans ?_ h.auth.encoded
  have sz : 277144 ≤ (wordsBytes (wsOf M)).length := by
    rw [wordsBytes_length,wsOf_length]
    decide
  unfold traceStream
  refine List.ext_getElem (by rw [List.length_ofFn,List.length_take]; omega) fun p hp _ => ?_
  rw [List.length_ofFn] at hp
  rw [List.getElem_ofFn,List.getElem_take,byte_eq z hw _ hp,List.getD_eq_getElem _ _ (by omega)]
theorem authenticate_of_cells {a b : Array Nat} {ly : Lay} {u : Nat → FK}
    (sat : Satisfied76 a b ly u)
    (flag : (memOf ly u).k (pbC+1) = 1) (ha : a.size = 7) (hb : b.size = 4)
    (s : valid z) (w : SignatureWiring z (memOf ly u).k) (hw : StreamWiring z (memOf ly u)) :
    let M := memOf ly u
    HeaderFacts76 M sigI4 ∧
    stDigest (rowState z 2487) = nodeStmt (digAt M.k 12) (digAt M.k 16) ∧
    SigOk (head76 M).vk (traceDigest (packet M).tr) (packet M).σ = true :=
  authenticate z sat flag s w (encoded z (sat.trace flag ha hb) hw)
end
end Trial.Entry.Capture.Sponge
end
section
namespace Trial.Entry.Capture.Sponge
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset
open LeanVM.Parameters Lvm6.Ring32 Lvm6.Ring Lvm6.KBB
open Packed674 Packed674.Columns14.Internal Packed674.Unified.Terminal
open Packed674.Unified.Terminal.Grid Tables Placement Packed674.BEEP
open Lvm6.K LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
set_option autoImplicit false
set_option maxHeartbeats 75000
set_option maxRecDepth 8192
noncomputable section
variable (z : Idx → E2)
open Packed674.Halving Packed674.Compact.Batch
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Whir.Sound
open Lvm.ASM
open scoped ENNReal Classical
def actualBits (ry : List FE2) :=
  atPoint (2^21) (ry.map FE2.toE2) (bits (Bridge.unpack z))
def sliceAt (b t : KClaimF) (ry : List FE2) (mu : E2) (k : Fin 32) :=
  slices z b t mu k + invFrobE2 k.val (mu*mu) * bitSlice z ry k
theorem slice_result (r : Result) :
    sliceAt z r.core.sp.1 r.core.sp.2 r.core.wire.ry r.core.μ.toE2 = combinedSlice z r := rfl
theorem evaluate_slice (b t : KClaimF) (ry : List FE2) (mu : E2)
    (len : ry.length = 21) :
    evaluate (sliceAt z b t ry mu) = observed z b t (actualBits z ry) mu := by
  unfold sliceAt observed slices actualBits
  rw [evaluate_add,evaluate_mul,bit_value z _ len,evaluate_add,evaluate_mul]
def close (v : Fin 32 → E2) (shift : E2) (a : State E2) : Prop :=
  (∑ k, a.weights k * v k) + shift = a.target
def halfSpecUsing (v : Fin 32 → E2) (observedValue target shift : E2)
    (startEq : evaluate v = observedValue) :
    Spec (Packed674.Compact.Batch.program 5 (initial target))
      (fun _ => ¬ (observedValue = target ∧ shift = 0))
      (fun a _ => ¬ close v shift a) Params17BS.εIB_enn 0 0 := by
  let D := fun _ : List Ev => (Set.univ : Set Unit)
  have st : Stable D := fun _ _ _ => rfl
  have card : ∀ h, (D h).ncard ≤ 1 := fun _ => by simp [D]
  refine (Packed674.Compact.Batch.spec st card Grid.Compact.coin (fun _ => v)
    (fun _ => shift) 5 (initial target)).mono
    ?_ ?_ Params17BS.eps25_le_εIB le_rfl le_rfl
  · intro _ hd _ _ h
    have e : Halving.value σ v (2^5) (initial target) = observedValue :=
      (Halving.start σ v target).trans startEq
    exact hd ⟨e.symm.trans h.1,h.2⟩
  · intro _ _ hd h
    exact hd () (Set.mem_univ _) h
def halfSpec (r : Result) (shift : E2) (len : r.core.wire.ry.length = 21) :
    let b := r.core.sp.1
    let t := r.core.sp.2
    let mu := r.core.μ.toE2
    let target := incoming b t r.core.wire.wEval.toE2 mu
    Spec (Packed674.Compact.Batch.program 5 (initial target))
      (fun _ => ¬ (observed z b t (actualBits z r.core.wire.ry) mu = target ∧ shift = 0))
      (fun a _ => ¬ close (combinedSlice z r) shift a) Params17BS.εIB_enn 0 0 :=
  halfSpecUsing _ _ _ shift (combined_initial z r len)
def halfSpecAt (b t : KClaimF) (ry : List FE2) (claimedBits mu shift : E2)
    (len : ry.length = 21) :
    Spec (Packed674.Compact.Batch.program 5 (initial (incoming b t claimedBits mu)))
      (fun _ => ¬ (observed z b t (actualBits z ry) mu = incoming b t claimedBits mu ∧ shift = 0))
      (fun a _ => ¬ close (sliceAt z b t ry mu) shift a) Params17BS.εIB_enn 0 0 :=
  halfSpecUsing _ _ _ shift (evaluate_slice z b t ry mu len)
def batched (b t : KClaimF) (claimedBits : E2) : VerifierProgram (E2 × State E2) :=
  e2Sample 2 >>= fun mu =>
  Packed674.Compact.Batch.program 5 (initial (incoming b t claimedBits mu)) >>= fun a =>
  pure (mu,a)
def batchedSpec (b t : KClaimF) (ry : List FE2) (claimedBits shift : E2)
    (len : ry.length = 21) :
    Spec (batched b t claimedBits)
      (fun _ => ¬ (SpongeClaimsB 12 25 (spongeColumn z) (outWord z) (b.dec,t.dec) ∧
        actualBits z ry = claimedBits ∧ shift = 0))
      (fun e _ => ¬ close (sliceAt z b t ry e.1) shift e.2) Params17BS.εIB_enn 0 0 := by
  unfold batched
  refine (muSpec z b t (actualBits z ry) claimedBits (shift = 0)).bind' fun mu => ?_
  refine (halfSpecAt z b t ry claimedBits mu shift len).bind' fun a => ?_
  exact Spec.ret (εmax := Params17BS.εIB_enn) (T := 0)
    (Post := fun (e : E2 × State E2) _ => ¬ close (sliceAt z b t ry e.1) shift e.2) (mu,a)
end
end Trial.Entry.Capture.Sponge
end
