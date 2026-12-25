import PackedBundle0353
import PackedInner
import PackedCertificate
import Lvm6UnifiedPot
import PackedBundle0049
import Lvm6NodeBThm
import PackedBundle0124
import PackedBundle0296
import Joint
import RecursionFast.Library.Oracle

section ScopeSparseFast
namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.T Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced Packed674.Front
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000

private def stepFront (π : Proof) (x : Slot) (s : UnpackState) : Option (ForInStep UnpackState) :=
  match x with
  | (tag,n) =>
    if tag == 0 then
      pure (.yield (s.1 ++ π.extract s.2.1 (s.2.1+8*n),s.2.1+8*n,s.2.2))
    else do
      guard (tag = 3)
      pure (.yield (pushU64LE s.1 (extractBitsU64 (stream π) s.2.2 n),s.2.1,s.2.2+n))

private theorem expand_split (π : Proof) :
    expand π = (do
      guard (π.size ≥ packedSize)
      guard (π[0]! == 83 && π[7]! == 3 && π[packedSize-3]! < 32 &&
        π[packedSize-2]! == 0 && π[packedSize-1]! == 0)
      let s ← forIn unaryBody (frontHeader π,824,0) (stepFront π)
      guard (s.2.1 = dataEnd ∧ s.2.2 = 989 ∧ s.1.size = logicalSize)
      pure s.1) := by rfl

private theorem eq_loop {π ρ : Proof} (he : ∀ a b, b ≤ 6208 → π.extract a b = ρ.extract a b)
    (xs : List Slot) (w bit : Nat) (out : ByteArray) (ok : validBody xs w bit) :
    forIn xs (out,8*w,bit) (stepFront π) = forIn xs (out,8*w,bit) (stepFront ρ) := by
  have st : stream π = stream ρ := by
    rw [stream,stream,he 1 7 (by decide),he 6088 6208 (by decide)]
  induction xs generalizing w bit out with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨tag,n⟩ := x
    rw [List.forIn_cons,List.forIn_cons]
    simp only [validBody] at ok
    by_cases h : tag = 0
    · simp only [ite_eq_left h,Bool.and_eq_true,decide_eq_true_eq] at ok
      simp only [stepFront,h,beq_self_eq_true,ite_true,he (8*w) (8*(w+n)) (by omega),
        show 8*w+8*n = 8*(w+n) by omega]
      exact ih (w+n) bit _ ok.2
    · simp only [ite_eq_right h,Bool.and_eq_true,decide_eq_true_eq] at ok
      simp only [stepFront,beq_iff_eq,ite_eq_right h,st]
      by_cases good : tag = 3
      · simp only [guard,ite_eq_left good]
        exact ih w (bit+n) _ ok.2
      · simp [guard,good]

theorem expand_prefix_congr (π ρ : Proof) (hp : 6208 ≤ π.size) (hr : 6208 ≤ ρ.size)
    (eq : π.extract 0 6208 = ρ.extract 0 6208) : expand π = expand ρ := by
  have he (a b : Nat) (hb : b ≤ 6208) : π.extract a b = ρ.extract a b := by
    have := congrArg (fun p : ByteArray => p.extract a b) eq
    simpa only [ByteArray.extract_extract,Nat.zero_add,Nat.min_eq_left hb] using this
  have atEq (i : Nat) (hi : i < 6208) : π[i]! = ρ[i]! := by
    have := congrArg (fun p : ByteArray => p[i]!) eq
    simp only [getElem!_pos (π.extract 0 6208) i (by rw [ByteArray.size_extract]; omega),
      getElem!_pos (ρ.extract 0 6208) i (by rw [ByteArray.size_extract]; omega),
      ByteArray.getElem_eq_getElem_data,ByteArray.data_extract,Array.getElem_extract,Nat.zero_add] at this
    rw [getElem!_pos π i (by omega),getElem!_pos ρ i (by omega)]
    exact this
  have hlo : frontHeader π = frontHeader ρ := by
    unfold frontHeader
    rw [he 8 824 (by decide)]
  have hs : forIn unaryBody (frontHeader ρ,824,0) (stepFront π) =
      forIn unaryBody (frontHeader ρ,824,0) (stepFront ρ) := by
    rw [←Array.forIn_toList,←Array.forIn_toList]
    exact eq_loop he bodySpec 103 0 _ body_valid
  simp only [expand_split,packedSize,atEq 0 (by decide),atEq 7 (by decide),
    atEq (6208-3) (by decide),atEq (6208-2) (by decide),atEq (6208-1) (by decide),
    hlo,hs,show (π.size ≥ 6208) = True from propext (iff_true_intro hp),
    show (ρ.size ≥ 6208) = True from propext (iff_true_intro hr)]
  rfl
end Packed674.Machine.Chain

namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced

theorem sparse_front (π : Proof) (hp : 16992 ≤ π.size) :
    Front.expand π = Front.expand (sparseRestore π) := by
  obtain ⟨len,_,_⟩ := sparse_sizes π hp
  apply expand_prefix_congr π _ (by omega) ((by decide : 6208 ≤ 16992).trans (sparse_min π hp))
  rw [sparseRestore,ByteArray.extract_append_left_exact _ _ _ _ (by rw [ByteArray.size_append,ByteArray.size_append,len]; omega),
    ByteArray.extract_append_left_exact _ _ _ _ (by rw [ByteArray.size_append,len]; omega),
    ByteArray.extract_append_left_exact _ _ _ _ len.ge]
  conv => rhs; arg 3; rw [← len]
  rw [ByteArray.extract_zero_size]
end Packed674.Machine.Chain

namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.T Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000

private def copyEnd (π : Proof) (out : ByteArray) (a b : Nat) :=
  π.copySlice a out out.size (b-a) false

private theorem copyEnd_eq (π : Proof) (out : ByteArray) (a b : Nat) :
    copyEnd π out a b = out ++ π.extract a b := by
  rw [copyEnd,ByteArray.copySlice_eq_append,ByteArray.extract_zero_size,
    ByteArray.size_data,ByteArray.size_data,ByteArray.extract_add_left,ByteArray.append_empty]
  by_cases le : a ≤ b
  · rw [Nat.add_sub_of_le le]
  · rw [Nat.sub_eq_zero_of_le (by omega),Nat.add_zero,ByteArray.extract_same,
      ByteArray.extract_eq_empty_iff.mpr (by omega : min b π.size ≤ a)]

private def zeroRowTail := concatBytes (List.replicate 8 (putLE64 0))

private def emitPiece (π : Proof) (out : ByteArray) (s : PieceSpec) : ByteArray :=
  if s.2.1 = 64 then copyEnd π out (8*s.1) (8*s.1 + 8*s.2.2)
  else if s = (0,65,8) then out ++ zeroRowTail
  else if s.2.2 = 1 ∧ s.2.1 < 64 ∧ (s.1,s.2.1) ≠ (54,2) then
    pushU64LE out (extractBitsU64 π s.1 s.2.1)
  else out ++ pieceBytes π s

private theorem emit_eq (π : Proof) (out : ByteArray) (s : PieceSpec) :
    emitPiece π out s = out ++ pieceBytes π s := by
  unfold emitPiece
  split
  next h => rw [copyEnd_eq,pieceBytes,ite_eq_left h]
  next h =>
    split
    next hz => subst s; rfl
    next =>
      split
      next hn =>
        obtain ⟨len,hw,ne⟩ := hn
        rw [pushU64LE_eq,extractBitsU64_toNat _ _ _ hw,pieceBytes,ite_eq_right h,
          pieceSlots,ite_eq_right h,len]
        change _ = out ++ (unpack π (s.1,s.2.1) ++ ByteArray.empty)
        rw [ByteArray.append_empty,unpack,ite_eq_right ne,inflateWord]
        simp only [ite_eq_right (by omega : s.2.1 ≠ 65)]
      next => rfl

private theorem emit_all (π : Proof) (out : ByteArray) (xs : List PieceSpec) :
    xs.foldl (emitPiece π) out = out ++ sparseBytes π xs := by
  induction xs generalizing out with
  | nil => simp [sparseBytes,concatBytes]
  | cons x xs ih =>
    rw [List.foldl_cons,ih,emit_eq,ByteArray.append_assoc]
    rfl

private def copyAll (π : Proof) (out : ByteArray) (xs : List Nat) (a b : Nat → Nat) :=
  xs.foldl (fun acc x => copyEnd π acc (a x) (b x)) out

private theorem copy_all (π : Proof) (out : ByteArray) (xs : List Nat) (a b : Nat → Nat) :
    copyAll π out xs a b = out ++ concatBytes (xs.map fun x => π.extract (a x) (b x)) := by
  induction xs generalizing out with
  | nil => simp [copyAll,concatBytes]
  | cons x xs ih =>
    change copyAll π (copyEnd π out (a x) (b x)) xs a b = _
    rw [ih,copyEnd_eq,ByteArray.append_assoc]
    rfl

private def copySpill (π : Proof) (out : ByteArray) :=
  let slots := [6240,6392,6560,6760,6976,7208,7312,7416,11520,11688,11888,12104,
    12336,12440,12544,15368,15536,15736,15952,16184,18304]
  let out := copyAll π out slots id (fun p => p+8)
  let out := copyEnd π out 7664 7680
  copyAll π out (List.range 15) (fun i => 7872+256*i) (fun i => 7936+256*i)

private theorem copy_spill (π : Proof) (out : ByteArray) :
    copySpill π out = out ++ sparseSpill π := by
  simp only [copySpill,copy_all,copyEnd_eq,sparseSpill,id_eq,ByteArray.append_assoc]

def sparseRestoreFast (π : Proof) :=
  let out := copyEnd π (ByteArray.emptyWithCapacity (π.size+1144)) 0 6208
  let out := sparseSeed.foldl (emitPiece π) out
  let out := sparseDisk.foldl (emitPiece π) out
  let out := copyEnd π out 16992 18304
  let out := pushU64LE out (extractBitsU64 π (8*7616+350) 34)
  let out := copyEnd π out 18312 π.size
  copySpill π out

theorem sparseRestoreFast_eq (π : Proof) : sparseRestoreFast π = sparseRestore π := by
  have empty : ByteArray.emptyWithCapacity (π.size+1144) = ByteArray.empty := rfl
  have last : putLE64 (extractBitsNat π (8*7616+350) 34) = unpack π (8*7616+350,34) := rfl
  simp only [sparseRestoreFast,copy_spill,copyEnd_eq,emit_all,pushU64LE_eq,
    extractBitsU64_toNat _ _ _ (by decide : 34 < 64),empty,ByteArray.empty_append,last,
    sparseRestore,sparseTail,ByteArray.append_assoc]

end Packed674.Machine.Chain

namespace Packed674.Machine
open RecursionFast
set_option autoImplicit false

def sparseCheckFast (π logical : Proof) : Bool :=
  decide (20472 ≤ π.size) &&
  (List.finRange 3).all fun k =>
    (π.extract (rootOffset k) (rootOffset k+32) ==
      logical.extract (rootOffset k) (rootOffset k+32)) &&
    (π.extract (highOffset k) (highOffset k+16*highCount k) ==
      logical.extract (highOffset k) (highOffset k+16*highCount k))

theorem sparse_checked_fast (π : Proof) (h : sparseCheckFast π (Chain.sparseRestore π) = true) : SparseInput π := by
  simp only [sparseCheckFast,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at h
  exact ⟨h.1,Chain.sparse_front π ((by decide : 16992 ≤ 20472).trans h.1),fun k => (h.2 k (List.mem_finRange k)).1,
    fun k => (h.2 k (List.mem_finRange k)).2⟩

end Packed674.Machine
end ScopeSparseFast

section ScopeSparseDispatch
namespace Packed674
open RecursionFast Lvm Lvm.T Lvm6 Machine
set_option autoImplicit false

/-- Only the terminal path uses the sparse wire format. The bounded
    extractor receives the original input tape. The logical reader sees
    the restored rows, nonce words and authentication paths. -/
def sparseV : SProg := fun vk c pi =>
  if Cert.isB pi then
    let logical := Chain.sparseRestoreFast pi
    if V.flagB = true ∧ 0 < pi.size ∧ CompactB.hdrKey6BC pi = vk ∧
        sparseCheckFast pi logical = true ∧ isS logical = true ∧ Cert.isB logical = true ∧
        highGuard logical = true then
      limit qVlvm (Front.verify vk c logical)
    else .ret false
  else CombinedWire.VScFinal vk c pi

theorem sparse_unchanged (vk c : Digest) (pi : Proof) (h : Cert.isB pi = false) :
    sparseV vk c pi = CombinedWire.VScFinal vk c pi := by simp [sparseV, h]

theorem sparse_queries (H : ByteArray → Digest) (vk c : Digest) (pi : Proof) :
    ((sparseV vk c pi).queries H).length ≤ qVlvm := by
  unfold sparseV
  split
  · dsimp only
    split
    · exact limit_queries H _ _
    · exact Nat.zero_le _
  · exact CombinedWire.queries_VScFinal H vk c pi

end Packed674
end ScopeSparseDispatch

section ScopeSparseInner
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 100000
namespace Packed674.Machine
open Lvm6 Lvm6.CombinedCert
open Lvm6.UnifiedPot (not_fullBad4_of_not_fullBad)
open Lvm6.CombinedWire (VScFinal_notB)
-- Adapted from #674 CombinedCert for the packed parent and extractor.
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters
open RecursionFast.WitnessSending (decode)
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Inner4Ary (VInner4Fast guardGate4 modeHdrLen4 VInner4Fast_guardGate_accept
  magicInner4 hdrOkWith4 hdrLen4 walk4 stepItem4 repStep4 drawStep4 rdStep4 posRest4
  openN4W climbN4W absorbCapChunks4 capChunkCount4 capChunkRoots4 NS4 NV4 Lev4 Item4 NStep4
  AllLeavesFalse)
open Lvm6.Inner4Ary.Asm (tiPure4 tiLeaf4Copy1 tiPure4Of tiLeaf4Of layLeaf4 layPure4
  guardInner4All guardInner4All_ok tiPure4Of_ok)
open Lvm6.Inner4Ary.Rel (Inner4ModeWitness)
open Lvm6.Inner4Ary.Phases (FInner4)
open Lvm6.Inner4Ary.Whir4Ext (fLeaf4Concrete fPure4Concrete μI_inner4 μI_inner4_extract_rich)
open Lvm6.Inner4Ary.Node (FInner4Concrete VInner4Acc ksRegAffInner4B inner4B34Obligations)
open Lvm6.Inner4Ary.XDesc (decInner4 decInner4_sem)
open scoped NNReal ENNReal
private theorem extract_getBang_lt {π : ByteArray} {n i : ℕ} (hi : i < n) (hn : n ≤ π.size) :
    (π.extract 0 n).get! i = π.data.getD i 0 := by
  have h1 : (π.extract 0 n).size = n := by simp [ByteArray.size_extract, hn]
  have h2 : i < (π.extract 0 n).data.size := by change i < (π.extract 0 n).size; omega
  have h3 : i < π.data.size := by change i < π.size; omega
  show (π.extract 0 n).data.getD i 0 = π.data.getD i 0
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h2, Option.getD_some,
    Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h3, Option.getD_some]
  simp

private theorem isS_and_not_isB_of_hdrOkWith4 {vk c : Digest} {π : Proof}
    (hsz : modeHdrLen4 π ≤ π.size)
    (hhdr : hdrOkWith4 leafStmt nodeStmt (2 ^ 17) vk c (π.extract 0 (modeHdrLen4 π)) = true) :
    isS π = true ∧ Lvm6.Cert.isB π = false := by
  have h8 : 8 ≤ modeHdrLen4 π := by unfold modeHdrLen4 hdrLen4; split_ifs <;> decide
  unfold hdrOkWith4 at hhdr
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hhdr
  have hmag := hhdr.1.1
  have h0 : π.data.getD 0 0 = magicInner4.getD 0 0 := by
    have := hmag 0 (by decide)
    rwa [extract_getBang_lt (by omega) hsz] at this
  have h7 : π.data.getD 7 0 = magicInner4.getD 7 0 := by
    have := hmag 7 (by decide)
    rwa [extract_getBang_lt (by omega) hsz] at this
  constructor
  · simp [isS, h0, magicInner4, sByte]
  · simp [Lvm6.Cert.isB, h7, magicInner4]

private theorem vInner4_runSeq_accept_hdr {F : ByteArray → List NV4 → Bool} {vk c : Digest}
    {π : Proof} {tr : Trace} (h : (VInner4Fast F vk c π).runSeq tr = some true) :
    modeHdrLen4 π ≤ π.size ∧
      hdrOkWith4 leafStmt nodeStmt (2 ^ 17) vk c (π.extract 0 (modeHdrLen4 π)) = true := by
  have hretF : (OProg.ret false).runSeq tr ≠ some true := by
    cases tr <;> simp [OProg.runSeq]
  unfold VInner4Fast at h; dsimp only at h
  by_cases h16 : π.size < 16
  · rw [ite_eq_left h16] at h; exact absurd h hretF
  · simp only [ite_eq_right h16] at h
    have hml : (if (Lvm.u64At π 8 == 0) = true then hdrLen4 43 else hdrLen4 44) = modeHdrLen4 π := rfl
    rw [hml] at h
    by_cases hsz : π.size < modeHdrLen4 π
    · rw [ite_eq_left hsz] at h; exact absurd h hretF
    · rw [ite_eq_right hsz] at h
      cases hhdr : hdrOkWith4 leafStmt nodeStmt (2 ^ 17) vk c (π.extract 0 (modeHdrLen4 π))
      · rw [hhdr] at h; simp only [Bool.not_false, ↓reduceIte] at h; exact absurd h hretF
      · exact ⟨Nat.le_of_not_lt hsz, rfl⟩

/-- Every child proof accepted by `VInner4Acc vk` has magic `'S'`/`0x02`, hence is accepted by `accV sparseV vk`! -/
theorem accV_sparse_of_VInner4Acc (vk c : Digest) (p : Signed)
    (h : VInner4Acc vk c p = true) : accV sparseV vk c p = true := by
  have hseq : (VInner4Fast (guardGate4 FInner4Concrete) vk c p.π).runSeq p.tr = some true := by
    unfold VInner4Acc accWith at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2
  obtain ⟨hsz, hhdr⟩ := vInner4_runSeq_accept_hdr hseq
  obtain ⟨hS, hNotB⟩ := isS_and_not_isB_of_hdrOkWith4 hsz hhdr
  unfold accV
  have hVeq : Vwith sparseV vk c p.π = VInner4Fast (guardGate4 FInner4Concrete) vk c p.π := by
    rw [V_S sparseV vk c p.π hS, sparse_unchanged vk c p.π hNotB, VScFinal_notB vk c p.π hNotB]
  simpa only [VInner4Acc, hVeq] using h

private theorem allLeavesFalse_absorbCapChunks4' (π : ByteArray) :
    ∀ (rem : ℕ) (st : Digest) (off : ℕ) (k : Digest → ℕ → OProg Bool),
      (∀ s o, AllLeavesFalse (k s o)) → AllLeavesFalse (absorbCapChunks4 π rem st off k)
  | 0, st, off, k, hk => hk st off
  | rem + 1, st, off, k, hk => by
    unfold absorbCapChunks4; dsimp only; split
    · exact .ret
    · exact .query _ _ fun a => allLeavesFalse_absorbCapChunks4' π rem a (off + 32 * capChunkRoots4) k hk

private theorem allLeavesFalse_climbN4W' (π : ByteArray) :
    ∀ (rem : ℕ) (d : Digest) (q off : ℕ) (k : Digest → ℕ → OProg Bool),
      (∀ d' o, AllLeavesFalse (k d' o)) → AllLeavesFalse (climbN4W π rem d q off k)
  | 0, d, _, off, k, hk => hk d off
  | rem + 1, d, q, off, k, hk => by
    unfold climbN4W; split
    · exact .ret
    · exact .query _ _ fun a => allLeavesFalse_climbN4W' π rem a (q / 4) (off + 96) k hk

private theorem allLeavesFalse_openN4W' (π : ByteArray) (co ht lv lb : ℕ) :
    ∀ (ps : List ℕ) (off : ℕ) (k : ℕ → List ℕ → OProg Bool),
      (∀ o os, AllLeavesFalse (k o os)) → AllLeavesFalse (openN4W π co ht lv lb ps off k)
  | [], off, k, hk => hk off []
  | p :: ps, off, k, hk => by
    unfold openN4W; split
    · exact .ret
    · exact .query _ _ fun d₀ =>
        allLeavesFalse_climbN4W' π ((ht - lv) / 2) d₀ (p % 2 ^ ht) (off + lb) _ fun top off' => by
          split
          · exact allLeavesFalse_openN4W' π co ht lv lb ps off' _ fun off'' os => hk off'' (off :: os)
          · exact .ret

private theorem allLeavesFalse_posRest4' (π : ByteArray) (ht : ℕ) :
    ∀ (cs : List ℕ) (ns : NS4) (k : NS4 → OProg Bool),
      (∀ ns', AllLeavesFalse (k ns')) → AllLeavesFalse (posRest4 π ht cs ns k)
  | [], ns, k, hk => hk ns
  | c :: cs, ns, k, hk => by
    unfold posRest4; split
    · exact .query _ _ fun a => allLeavesFalse_posRest4' π ht cs _ k hk
    · exact .ret

private theorem allLeavesFalse_rdStep4' (π : ByteArray) (w : ℕ) (ns : NS4)
    (k : NS4 → OProg Bool) (hk : ∀ ns', AllLeavesFalse (k ns')) :
    AllLeavesFalse (rdStep4 π w ns k) := by
  unfold rdStep4; split; exact .ret; exact hk _

private theorem allLeavesFalse_drawStep4' (chk : ℕ → Bool) (upd : List ℕ → ℕ → List ℕ) (ns : NS4)
    (k : NS4 → OProg Bool) (hk : ∀ ns', AllLeavesFalse (k ns')) :
    AllLeavesFalse (drawStep4 chk upd ns k) := by
  unfold drawStep4; split
  · exact .query _ _ fun a => by dsimp only; split; exact hk _; exact .ret
  · exact .ret

private theorem allLeavesFalse_repStep4' (f : NStep4)
    (hf : ∀ ns k, (∀ ns', AllLeavesFalse (k ns')) → AllLeavesFalse (f ns k)) :
    ∀ (m : ℕ) (ns : NS4) (k : NS4 → OProg Bool),
      (∀ ns', AllLeavesFalse (k ns')) → AllLeavesFalse (repStep4 f m ns k)
  | 0, ns, _k, hk => hk ns
  | m + 1, ns, k, hk => hf ns _ fun ns' => allLeavesFalse_repStep4' f hf m ns' k hk

private theorem allLeavesFalse_stepItem4' (π : ByteArray) (L : List Lev4) (it : Item4) (ns : NS4)
    (k : NS4 → OProg Bool) (hk : ∀ ns', AllLeavesFalse (k ns')) :
    AllLeavesFalse (stepItem4 π L it ns k) := by
  cases it with
  | E m => exact allLeavesFalse_repStep4' _ (allLeavesFalse_rdStep4' π 16) m ns k hk
  | K m => exact allLeavesFalse_repStep4' _ (allLeavesFalse_rdStep4' π 8) m ns k hk
  | cap4 i =>
    unfold stepItem4; dsimp only; split
    · exact .ret
    · exact allLeavesFalse_absorbCapChunks4' π capChunkCount4 ns.st ns.off _ fun _ _ => hk _
  | G g =>
    exact allLeavesFalse_rdStep4' π 8 ns _ fun ns' => allLeavesFalse_drawStep4' (Lvm6.V.pw g) Lvm6.V.keepPs ns' k hk
  | D m => exact allLeavesFalse_repStep4' _ (allLeavesFalse_drawStep4' Lvm6.V.tt Lvm6.V.keepPs) m ns k hk
  | B => exact allLeavesFalse_drawStep4' Lvm6.V.tt Lvm6.V.keepPs ns k hk
  | pos i g =>
    unfold stepItem4; dsimp only
    exact allLeavesFalse_rdStep4' π 8 _ _ fun ns' =>
      allLeavesFalse_drawStep4' (Lvm6.V.pw g) _ ns' _ fun ns'' => allLeavesFalse_posRest4' π _ _ ns'' k hk
  | open4 i =>
    unfold stepItem4; dsimp only
    cases ns.caps[i]? with
    | none => exact .ret
    | some c =>
      rcases c with ⟨co, ht, lv, lb⟩; dsimp only; split
      · exact allLeavesFalse_openN4W' π co ht lv lb ns.ps ns.off _ fun _ _ => hk _
      · exact .ret

private theorem allLeavesFalse_walk4' (π : ByteArray) (L : List Lev4) :
    ∀ (s : List Item4) (ns : NS4) (k : NS4 → OProg Bool),
      (∀ ns', AllLeavesFalse (k ns')) → AllLeavesFalse (walk4 π L s ns k)
  | [], ns, _k, hk => hk ns
  | it :: r, ns, k, hk =>
    allLeavesFalse_stepItem4' π L it ns _ fun ns' => allLeavesFalse_walk4' π L r ns' k hk

private theorem ksRegAffInner4B_of_accept_final {vk c : Digest} {π : Proof} {L : Log}
    (h : (VInner4Fast (guardGate4 FInner4Concrete) vk c π).runLog L = some true) :
    ksRegAffInner4B = true := by
  by_contra hf
  have hfalse : ksRegAffInner4B = false := Bool.eq_false_iff.mpr hf
  have hleaf : AllLeavesFalse (VInner4Fast (guardGate4 FInner4Concrete) vk c π) := by
    unfold VInner4Fast; dsimp only
    by_cases h16 : π.size < 16
    · simp only [h16, ↓reduceIte]; exact .ret
    · simp only [h16, ↓reduceIte]
      set hlen := if (Lvm.u64At π 8 == 0) = true then hdrLen4 43 else hdrLen4 44
      by_cases hsz : π.size < hlen
      · simp only [hsz, ↓reduceIte]; exact .ret
      · simp only [hsz, ↓reduceIte]
        cases hhdr : hdrOkWith4 leafStmt nodeStmt (2 ^ 17) vk c (π.extract 0 hlen)
        · simp only [Bool.not_false, ↓reduceIte]; exact .ret
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          refine .query _ _ fun _ => .query _ _ fun _ => ?_
          have hfin : ∀ ns' : NS4, AllLeavesFalse (.ret (guardGate4 FInner4Concrete π ns'.acc && decide (π.size ≤ ns'.off))) :=
            fun ns' => by simp only [guardGate4, FInner4Concrete, hfalse, Bool.false_and, Bool.and_false]; exact .ret
          by_cases hb0 : (Lvm.u64At π 8 == 0) = true
          · simp only [ite_eq_left hb0]; exact allLeavesFalse_walk4' π _ _ _ _ hfin
          · simp only [ite_eq_right hb0]
            by_cases hb12 : (Lvm.u64At π 8 == 1 || Lvm.u64At π 8 == 2) = true
            · simp only [ite_eq_left hb12]; exact allLeavesFalse_walk4' π _ _ _ _ hfin
            · simp only [ite_eq_right hb12]; exact .ret
  exact hleaf.runLog_ne_true h

theorem sFits_accV_sparse {vk c : Digest} {p : Signed} (h : accV sparseV vk c p = true) :
    SFits p := by
  have hacc : (XB.submissionOfB sparseV (EXFinal (accV sparseV)) extXFinal).acc vk c p = true := by
    have heq : (XB.submissionOfB sparseV (EXFinal (accV sparseV)) extXFinal).acc = accV sparseV :=
      acc_eq sparseV _ rfl rfl
    rwa [heq]
  exact sFits_of_acc (by decide : qVlvm ≤ qMax) hacc

private theorem rel_of_inner4ModeWitness {vk c : Digest} {hdr : ByteArray} {b : ℕ} {w : Wit}
    (h : Inner4ModeWitness (VInner4Acc vk) c hdr b w) :
    Rel (accV sparseV vk) c w := by
  cases b with
  | zero =>
    cases w with
    | leaf xs => exact ⟨h.2.1, h.2.2.2⟩
    | node _ _ _ _ => exact h.elim
  | succ b' =>
    cases b' with
    | zero =>
      cases w with
      | leaf _ => exact h.elim
      | node c₁ c₂ p₁ p₂ =>
        exact ⟨h.2.2.1, accV_sparse_of_VInner4Acc vk c₁ p₁ h.2.2.2.1,
          accV_sparse_of_VInner4Acc vk c₂ p₂ h.2.2.2.2⟩
    | succ b'' =>
      cases b'' with
      | zero =>
        cases w with
        | leaf _ => exact h.elim
        | node c₁ c₂ p₁ p₂ =>
          exact ⟨h.2.2.1, accV_sparse_of_VInner4Acc vk c₁ p₁ h.2.2.2.1,
            accV_sparse_of_VInner4Acc vk c₂ p₂ h.2.2.2.2⟩
      | succ _ => cases w <;> exact h.elim

private theorem digestAt_88_extract {π : Proof} (hsz : modeHdrLen4 π ≤ π.size) :
    Lvm.digestAt (π.extract 0 (modeHdrLen4 π)) 88 = Lvm.digestAt π 88 := by
  have h120 : 120 ≤ modeHdrLen4 π := by unfold modeHdrLen4 hdrLen4; split_ifs <;> decide
  apply Vector.ext
  intro i hi
  simp only [Lvm.digestAt, Vector.getElem_ofFn]
  rw [extract_getBang_lt (by omega) hsz]
  rfl

theorem sparse_inner4_branch_extract (terminal : XIR) {vk c : Digest} {π : Proof} {L : Log}
    (hlen : L.length ≤ logCap) (hfb : ¬ FullBad L) (hμ4 : μI_inner4 L < 1)
    (hS : isS π = true) (hNotB : Lvm6.Cert.isB π = false)
    (hacc : (VInner4Fast (guardGate4 FInner4Concrete) vk c π).runLog L = some true) :
    ∃ w, extractor terminal (accV sparseV) c π L = some w ∧ Rel (accV sparseV vk) c w := by
  have hKs : ksRegAffInner4B = true := ksRegAffInner4B_of_accept_final hacc
  have hGateEq : guardGate4 FInner4Concrete = guardGate4 (FInner4 fLeaf4Concrete fPure4Concrete) := by
    funext π' acc; simp [guardGate4, FInner4Concrete, hKs]
  have hacc' : (VInner4Fast (guardGate4 (FInner4 fLeaf4Concrete fPure4Concrete)) vk c π).runLog L = some true := by
    have h := hacc
    rwa [hGateEq] at h
  obtain ⟨h16, hszHdr, hhdr, hbMode, hGuard⟩ := VInner4Fast_guardGate_accept hacc'
  have hfb4 := not_fullBad4_of_not_fullBad hfb
  obtain ⟨-, -, -, -, nsFin, hEv, hExt, hRG, hW⟩ := μI_inner4_extract_rich hfb4 hμ4 hacc'
  by_cases hD : InDomFinal c π L
  · rw [inner_eq terminal (accV sparseV) hS hNotB (by omega) hD]
    exact decInner4_sem (accV_sparse_of_VInner4Acc vk) hGuard hKs hbMode rfl h16 hszHdr hhdr
      hExt hRG hW hfb hD.2.1 hD.2.2 (initStFinal _) (initStFinal_inv _) (initStFinal_o _)
      (le_of_eq (initStFinal_size _).symm)
  · have hvk : hdrKeyFinal π = vk := by
      unfold hdrKeyFinal; rw [ite_eq_right (by simp [hNotB])]
      have hvkE : Lvm.digestAt (π.extract 0 (modeHdrLen4 π)) 88 = vk := by
        unfold hdrOkWith4 at hhdr
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hhdr
        exact hhdr.1.2
      exact (digestAt_88_extract hszHdr).symm.trans hvkE
    have hSL := (guardInner4All_ok hGuard).1
    have hSP := (guardInner4All_ok hGuard).2.1
    have hEx : ∃ w, Rel (accV sparseV vk) c w := by
      let hob := inner4B34Obligations vk
      rcases hbMode with hb0 | hb1 | hb2
      · have hhdr0 : hdrOkWith4 leafStmt nodeStmt (2 ^ 17) vk c (π.extract 0 (hdrLen4 43)) = true := by
          simpa [modeHdrLen4, hb0] using hhdr
        obtain ⟨w, -, hMw⟩ := hob.leafCase L c π hlen hfb4 hμ4 hSL hhdr0 hb0 hacc
        exact ⟨w, rel_of_inner4ModeWitness hMw⟩
      · have hhdr1 : hdrOkWith4 leafStmt nodeStmt (2 ^ 17) vk c (π.extract 0 (hdrLen4 44)) = true := by
          simpa [modeHdrLen4, hb1] using hhdr
        obtain ⟨w, -, hMw⟩ := hob.step2Case L c π hlen hfb4 hμ4 hSL hSP hhdr1 hb1 hacc
        exact ⟨w, rel_of_inner4ModeWitness hMw⟩
      · have hhdr2 : hdrOkWith4 leafStmt nodeStmt (2 ^ 17) vk c (π.extract 0 (hdrLen4 44)) = true := by
          simpa [modeHdrLen4, hb2] using hhdr
        obtain ⟨w, -, hMw⟩ := hob.recCase L c π hlen hfb4 hμ4 hSL hSP hhdr2 hb2 hacc
        exact ⟨w, rel_of_inner4ModeWitness hMw⟩
    rw [extractor, ite_eq_left hS, ite_eq_right hD, hvk]
    exact search_spec_acc (fun _ _ hp' => sFits_accV_sparse hp') hEx

end Packed674.Machine
end ScopeSparseInner

section ScopeJointInner
namespace Packed674.JointInner
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X Lvm6 Lvm6.X
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Node Lvm6.Inner4Ary.Whir4Ext Packed674.Machine
set_option autoImplicit false
set_option maxRecDepth 8000

structure Pair where
  left : Proof
  right : Proof

def Pair.a (p : Pair) : Digest := nodeStmt (digestAt p.left 56) (digestAt p.left 24)
def Pair.b (p : Pair) : Digest := leafStmt (digestAt p.right 24) (2^17)

def valid (p : Pair) : Bool :=
  isS p.left && !Cert.isB p.left && isS p.right && !Cert.isB p.right &&
  (u64At p.left 8 == 1 || u64At p.left 8 == 2) && u64At p.right 8 == 0

def parse (pi : Proof) : Option Pair :=
  if pi.size != 225256 || pi.extract 0 8 != "SJoint01".toUTF8 then none
  else
    let p : Pair := ⟨pi.extract 8 95808, pi.extract 95808 225256⟩
    if valid p then some p else none

def inner := VInner4Fast (guardGate4 FInner4Concrete)

/-- The requested statement selects a witness at extraction time only.
    Both paths verify the entire ordered pair with identical queries. -/
def core (vk : Digest) (p : Pair) : OProg Bool :=
  (inner vk p.a p.left).bind fun ok =>
    if ok then inner vk p.b p.right else .ret false

def verify (vk c : Digest) (pi : Proof) : OProg Bool :=
  match parse pi with
  | none => .ret false
  | some p => Joint.select p.a p.b c (core vk p)

theorem one_check (S : Submission) (vk : Digest) (s : Signed) (p : Pair)
    (read : parse s.π = some p) (dispatch : ∀ c, S.V vk c s.π = verify vk c s.π) :
    Rel (S.acc vk) (nodeStmt p.a p.b) (.node p.a p.b s s) ↔
      s.π.size < 2^64 ∧ s.tr.length ≤ S.qV ∧ (∀ e ∈ s.tr, e.1.size ≤ queryCap) ∧
      SigOk vk (traceDigest s.tr) s.σ = true ∧ (core vk p).runSeq s.tr = some true :=
  Joint.single_replay S vk p.a p.b s (core vk p) (fun c => by rw [dispatch, verify, read])

theorem cost (H : ByteArray → Digest) (vk c : Digest) (pi : Proof) :
    ((verify vk c pi).queries H).length ≤ 2880 := by
  unfold verify
  split
  · simp [OProg.queries]
  next p _ =>
    unfold Joint.select
    split
    · rw [core, OProg.queries_bind, List.length_append]
      refine Nat.add_le_add (VInner4Fast_queries_le (guardGate4 FInner4Concrete) H vk p.a p.left) (show _ ≤ 1440 from ?_)
      split
      · exact VInner4Fast_queries_le (guardGate4 FInner4Concrete) H vk p.b p.right
      · simp [OProg.queries]
    · simp [OProg.queries]

theorem core_log (vk : Digest) (p : Pair) (L : Log) :
    (core vk p).runLog L = some true ↔
      (inner vk p.a p.left).runLog L = some true ∧
      (inner vk p.b p.right).runLog L = some true := by
  rw [core, Lvm6.CompactB.OProg.runLog_bind]
  cases (inner vk p.a p.left).runLog L with
  | none => simp
  | some b => cases b <;> simp [OProg.runLog]

private theorem valid_of_filter (x p : Pair)
    (h : (if valid x then some x else none) = some p) : valid p = true := by
  split at h
  · rwa [← Option.some.inj h]
  · cases h

theorem parsed {pi : Proof} {p : Pair} (h : parse pi = some p) : valid p = true := by
  unfold parse at h
  split at h
  · cases h
  · exact valid_of_filter ⟨pi.extract 8 95808, pi.extract 95808 225256⟩ p h

/-- Only one component extractor is run. Its statement is the original
    request, so the extractor does not take vk or trust a signed trace. -/
noncomputable def extract (terminal : XIR) (c : Digest) (pi : Proof) (L : Log) : Option Wit :=
  match parse pi with
  | none => none
  | some p => extractor terminal (accV sparseV) c (if c = p.a then p.left else p.right) L

theorem extract_ok (terminal : XIR) {vk c : Digest} {pi : Proof} {L : Log}
    (cap : L.length ≤ logCap) (good : ¬ FullBad L) (budget : μI_inner4 L < 1)
    (ok : (verify vk c pi).runLog L = some true) :
    ∃ w, extract terminal c pi L = some w ∧ Rel (accV sparseV vk) c w := by
  unfold verify at ok
  cases h : parse pi with
  | none => simp [h, OProg.runLog] at ok
  | some p =>
    simp only [h] at ok
    have vi := parsed h
    simp only [valid, Bool.and_eq_true, Bool.not_eq_true'] at vi
    obtain ⟨⟨⟨⟨⟨hl,hnl⟩,hr⟩,hnr⟩,_⟩,_⟩ := vi
    unfold Joint.select at ok
    split at ok
    next member =>
      obtain ⟨l,r⟩ := (core_log vk p L).mp ok
      simp only [extract, h]
      by_cases first : c = p.a
      · subst c
        simpa only [ite_true] using sparse_inner4_branch_extract terminal cap good budget hl hnl l
      · have second := member.resolve_left first
        subst c
        simpa only [ite_eq_right first] using sparse_inner4_branch_extract terminal cap good budget hr hnr r
    · simp [OProg.runLog] at ok

open scoped NNReal Classical

/-- Both components use the same potential, which covers all statements on
    one log. No independence assumption or second error charge is needed. -/
noncomputable def state (terminal : XIR) (vk : Digest) :
    KState (Rel (accV sparseV vk)) (verify vk) (extract terminal)
      (ε4_nn + (fullBadCount4 logCap : ℝ≥0) / 2^256) where
  μ L := if FullBad4 L then 1 else μI_inner4 L
  empty := by simp [not_fullBad4_nil, μI_inner4_empty]
  step := (kstateInner4 (inner4B34Obligations vk).toBound).step
  final L c pi cap h ok := by
    have clean : ¬ FullBad4 L := by intro bad; simp [bad] at h
    have small : μI_inner4 L < 1 := by simpa [clean] using h
    exact extract_ok terminal cap (UnifiedPot.not_fullBad_of_not_fullBad4 clean) small ok

theorem secure (terminal : XIR) (vk : Digest) :
    KS (Rel (accV sparseV vk)) (verify vk) (extract terminal) errorCap 2880 := by
  have bound : ε4_nn + (fullBadCount4 logCap : ℝ≥0) / 2^256 ≤ errorCap := by
    apply UnifiedPot.ε4_plus_fullBad_le.trans
    unfold errorCap
    rw [← NNReal.coe_le_coe]
    push_cast
    norm_num
  exact ((state terminal vk).mono bound).ks (fun H => cost H vk)

end Packed674.JointInner
end ScopeJointInner

section ScopeJointWitness
namespace Packed674.JointInner
open RecursionFast Lvm6.Inner4Ary Lvm6.Inner4Ary.Link4
set_option autoImplicit false
set_option maxRecDepth 8000

/-- Ordered replay consumes exactly the two sections, including repeats. -/
theorem append_replay (left right : OProg Bool) (x y : Trace)
    (hx : left.runSeq x = some true) (hy : right.runSeq y = some true) :
    (left.bind fun b => if b then right else .ret false).runSeq (x ++ y) = some true := by
  induction left generalizing x with
  | ret b =>
    cases x <;> cases b <;> simp_all [OProg.runSeq, OProg.bind]
  | query q k ih =>
    cases x with
    | nil => simp [OProg.runSeq] at hx
    | cons e xs =>
      obtain ⟨q',a⟩ := e
      simp only [OProg.runSeq, Option.ite_none_right_eq_some] at hx
      obtain ⟨rfl,hx⟩ := hx
      simpa only [List.cons_append, OProg.bind, OProg.runSeq, ite_true] using ih a xs hx

/-- The outer circuit only needs two trace segments and one signature.
    The two argument bodies can be derived from the trace, with neither
    component signature in the witness. -/
def fromTrace (x y : Trace) (sig : Sig) : Signed :=
  ⟨"SJoint01".toUTF8 ++ reassemble4 planPure4_t7 x ++ reassemble4 planLeaf4_t8 y, x ++ y, sig⟩

theorem shared_witness (S : Submission) (vk : Digest) (p : Pair) (x y : Trace) (sig : Sig)
    (read : parse (fromTrace x y sig).π = some p)
    (dispatch : ∀ c, S.V vk c (fromTrace x y sig).π = verify vk c (fromTrace x y sig).π)
    (len : (x ++ y).length ≤ S.qV) (cap : ∀ e ∈ x ++ y, e.1.size ≤ queryCap)
    (signed : SigOk vk (traceDigest (x ++ y)) sig = true)
    (left : (inner vk p.a p.left).runSeq x = some true)
    (right : (inner vk p.b p.right).runSeq y = some true) :
    Rel (S.acc vk) (nodeStmt p.a p.b)
      (.node p.a p.b (fromTrace x y sig) (fromTrace x y sig)) := by
  apply (one_check S vk _ p read dispatch).mpr
  have n : (fromTrace x y sig).π.size = 225256 := by
    by_contra h
    simp [parse, h] at read
  exact ⟨by rw [n]; decide, len, cap, signed, append_replay _ _ x y left right⟩

end Packed674.JointInner
end ScopeJointWitness
