import PackedBundle0353
import Lvm6UnifiedPot
import PackedBundle0049
import Lvm6NodeBThm
import PackedBundle0124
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
      guard (π[0]! == 83 && π[7]! == 3 && π[packedSize-6]! == 0 && π[packedSize-5]! == 0 && π[packedSize-4]! == 0 && π[packedSize-3]! == 0 && π[packedSize-2]! == 0 && π[packedSize-1]! == 0)
      let s ← forIn unaryBody (frontHeader π,824,0) (stepFront π)
      guard (s.2.1 = dataEnd ∧ s.2.2 = 1024 ∧ s.1.size = logicalSize)
      pure s.1) := by rfl

private theorem eq_loop {π ρ : Proof} (he : ∀ a b, b ≤ 5800 → π.extract a b = ρ.extract a b)
    (xs : List Slot) (w bit : Nat) (out : ByteArray) (ok : validBody xs w bit) :
    forIn xs (out,8*w,bit) (stepFront π) = forIn xs (out,8*w,bit) (stepFront ρ) := by
  have st : stream π = stream ρ := by
    rw [stream,stream,he 1 7 (by decide),he 5672 5800 (by decide)]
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

theorem expand_prefix_congr (π ρ : Proof) (hp : 5800 ≤ π.size) (hr : 5800 ≤ ρ.size)
    (eq : π.extract 0 5800 = ρ.extract 0 5800) : expand π = expand ρ := by
  have he (a b : Nat) (hb : b ≤ 5800) : π.extract a b = ρ.extract a b := by
    have := congrArg (fun p : ByteArray => p.extract a b) eq
    simpa only [ByteArray.extract_extract,Nat.zero_add,Nat.min_eq_left hb] using this
  have atEq (i : Nat) (hi : i < 5800) : π[i]! = ρ[i]! := by
    have := congrArg (fun p : ByteArray => p[i]!) eq
    simp only [getElem!_pos (π.extract 0 5800) i (by rw [ByteArray.size_extract]; omega),
      getElem!_pos (ρ.extract 0 5800) i (by rw [ByteArray.size_extract]; omega),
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
    atEq (5800-6) (by decide),atEq (5800-5) (by decide),atEq (5800-4) (by decide),
    atEq (5800-3) (by decide),atEq (5800-2) (by decide),atEq (5800-1) (by decide),
    hlo,hs,show (π.size ≥ 5800) = True from propext (iff_true_intro hp),
    show (ρ.size ≥ 5800) = True from propext (iff_true_intro hr)]
  rfl
end Packed674.Machine.Chain

namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced

theorem sparse_front (π : Proof) (hp : 16840 ≤ π.size) :
    Front.expand π = Front.expand (sparseRestore π) := by
  obtain ⟨len,_,_⟩ := sparse_sizes π hp
  apply expand_prefix_congr π _ (by omega) ((by decide : 5800 ≤ 16840).trans (sparse_min π hp))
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
  let slots := [5832,5984,6152,6352,6568,6800,6904,7008,11368,11536,11736,11952,
    12184,12288,12392,15216,15384,15584,15800,16032,18152]
  let out := copyAll π out slots id (fun p => p+8)
  let out := copyEnd π out 7240 7272
  copyAll π out (List.range 16) (fun i => 7448+256*i) (fun i => 7528+256*i)

private theorem copy_spill (π : Proof) (out : ByteArray) :
    copySpill π out = out ++ sparseSpill π := by
  simp only [copySpill,copy_all,copyEnd_eq,sparseSpill,id_eq,ByteArray.append_assoc]

def sparseRestoreFast (π : Proof) :=
  let out := copyEnd π (ByteArray.emptyWithCapacity (π.size+1480)) 0 5800
  let out := sparseSeed.foldl (emitPiece π) out
  let out := sparseDisk.foldl (emitPiece π) out
  let out := copyEnd π out 16840 18152
  let out := pushU64LE out (extractBitsU64 π (8*7192+350) 34)
  let out := copyEnd π out 18160 π.size
  copySpill π out

theorem sparseRestoreFast_eq (π : Proof) : sparseRestoreFast π = sparseRestore π := by
  have empty : ByteArray.emptyWithCapacity (π.size+1480) = ByteArray.empty := rfl
  have last : putLE64 (extractBitsNat π (8*7192+350) 34) = unpack π (8*7192+350,34) := rfl
  simp only [sparseRestoreFast,copy_spill,copyEnd_eq,emit_all,pushU64LE_eq,
    extractBitsU64_toNat _ _ _ (by decide : 34 < 64),empty,ByteArray.empty_append,last,
    sparseRestore,sparseTail,ByteArray.append_assoc]

end Packed674.Machine.Chain

namespace Packed674.Machine
open RecursionFast
set_option autoImplicit false

def sparseCheckFast (π logical : Proof) : Bool :=
  decide (20320 ≤ π.size) &&
  (List.finRange 3).all fun k =>
    (π.extract (rootOffset k) (rootOffset k+32) ==
      logical.extract (rootOffset k) (rootOffset k+32)) &&
    (π.extract (highOffset k) (highOffset k+16*highCount k) ==
      logical.extract (highOffset k) (highOffset k+16*highCount k))

theorem sparse_checked_fast (π : Proof) (h : sparseCheckFast π (Chain.sparseRestore π) = true) : SparseInput π := by
  simp only [sparseCheckFast,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at h
  exact ⟨h.1,Chain.sparse_front π ((by decide : 16840 ≤ 20320).trans h.1),fun k => (h.2 k (List.mem_finRange k)).1,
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
theorem extract_getBang_lt {π : ByteArray} {n i : ℕ} (hi : i < n) (hn : n ≤ π.size) :
    (π.extract 0 n).get! i = π.data.getD i 0 := by
  have h1 : (π.extract 0 n).size = n := by simp [ByteArray.size_extract, hn]
  have h2 : i < (π.extract 0 n).data.size := by change i < (π.extract 0 n).size; omega
  have h3 : i < π.data.size := by change i < π.size; omega
  show (π.extract 0 n).data.getD i 0 = π.data.getD i 0
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h2, Option.getD_some,
    Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h3, Option.getD_some]
  simp

private theorem inner_header {vk c : Digest} {π : Proof}
    (hsz : modeHdrLen4 π ≤ π.size)
    (hhdr : hdrOkWith4 leafStmt nodeStmt (2 ^ 17) vk c (π.extract 0 (modeHdrLen4 π)) = true) :
    isS π = true ∧ π.data.getD 7 0 = 2 := by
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
  · simp [h7, magicInner4]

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

/-- The sparse verifier accepts only the inner and packed wire formats. -/
theorem sparse_tags {vk c : Digest} {π : Proof} {tr : Trace}
    (ok : (sparseV vk c π).runSeq tr = some true) :
    π.data.getD 7 0 = 2 ∨ π.data.getD 7 0 = 3 := by
  cases hb : Lvm6.Cert.isB π
  · rw [sparse_unchanged vk c π hb, VScFinal_notB vk c π hb] at ok
    obtain ⟨sz, hdr⟩ := vInner4_runSeq_accept_hdr ok
    exact .inl (inner_header sz hdr).2
  · exact .inr (by simpa [Lvm6.Cert.isB] using hb)

/-- Every child proof accepted by `VInner4Acc vk` has magic `'S'`/`0x02`, hence is accepted by `accV sparseV vk`! -/
theorem accV_sparse_of_VInner4Acc (vk c : Digest) (p : Signed)
    (h : VInner4Acc vk c p = true) : accV sparseV vk c p = true := by
  have hseq : (VInner4Fast (guardGate4 FInner4Concrete) vk c p.π).runSeq p.tr = some true := by
    unfold VInner4Acc accWith at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2
  obtain ⟨hsz, hhdr⟩ := vInner4_runSeq_accept_hdr hseq
  obtain ⟨hS, hTag⟩ := inner_header hsz hhdr
  have hNotB : Lvm6.Cert.isB p.π = false := by simp [Lvm6.Cert.isB, hTag]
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

theorem fits_inner (base : SProg) {vk c : Digest} {p : Signed} (h : accV base vk c p = true) :
    SFits p := by
  have hacc : (XB.submissionOfB base (EXFinal (accV base)) extXFinal).acc vk c p = true := by
    have heq : (XB.submissionOfB base (EXFinal (accV base)) extXFinal).acc = accV base :=
      acc_eq base _ rfl rfl
    rwa [heq]
  exact sFits_of_acc (by decide : qVlvm ≤ qMax) hacc

/-- Terminal formats may change independently of the inner child verifier. -/
structure InnerCompatible where
  verify : SProg
  accepts : ∀ vk c p, VInner4Acc vk c p = true → accV verify vk c p = true

def sparseInner : InnerCompatible := ⟨sparseV,accV_sparse_of_VInner4Acc⟩

private theorem rel_of_inner4ModeWitness (driver : InnerCompatible) {vk c : Digest} {hdr : ByteArray} {b : ℕ} {w : Wit}
    (h : Inner4ModeWitness (VInner4Acc vk) c hdr b w) :
    Rel (accV driver.verify vk) c w := by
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
        exact ⟨h.2.2.1, driver.accepts vk c₁ p₁ h.2.2.2.1,
          driver.accepts vk c₂ p₂ h.2.2.2.2⟩
    | succ b'' =>
      cases b'' with
      | zero =>
        cases w with
        | leaf _ => exact h.elim
        | node c₁ c₂ p₁ p₂ =>
          exact ⟨h.2.2.1, driver.accepts vk c₁ p₁ h.2.2.2.1,
            driver.accepts vk c₂ p₂ h.2.2.2.2⟩
      | succ _ => cases w <;> exact h.elim

private theorem digestAt_88_extract {π : Proof} (hsz : modeHdrLen4 π ≤ π.size) :
    Lvm.digestAt (π.extract 0 (modeHdrLen4 π)) 88 = Lvm.digestAt π 88 := by
  have h120 : 120 ≤ modeHdrLen4 π := by unfold modeHdrLen4 hdrLen4; split_ifs <;> decide
  apply Vector.ext
  intro i hi
  simp only [Lvm.digestAt, Vector.getElem_ofFn]
  rw [extract_getBang_lt (by omega) hsz]
  rfl

theorem sparse_inner4_branch_extract (driver : InnerCompatible) (terminal : XIR) {vk c : Digest} {π : Proof} {L : Log}
    (hlen : L.length ≤ logCap) (hfb : ¬ FullBad L) (hμ4 : μI_inner4 L < 1)
    (hS : isS π = true) (hNotB : Lvm6.Cert.isB π = false)
    (hacc : (VInner4Fast (guardGate4 FInner4Concrete) vk c π).runLog L = some true) :
    ∃ w, extractor terminal (accV driver.verify) c π L = some w ∧ Rel (accV driver.verify vk) c w := by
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
  · rw [inner_eq terminal (accV driver.verify) hS hNotB (by omega) hD]
    exact decInner4_sem (driver.accepts vk) hGuard hKs hbMode rfl h16 hszHdr hhdr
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
    have hEx : ∃ w, Rel (accV driver.verify vk) c w := by
      let hob := inner4B34Obligations vk
      rcases hbMode with hb0 | hb1 | hb2
      · have hhdr0 : hdrOkWith4 leafStmt nodeStmt (2 ^ 17) vk c (π.extract 0 (hdrLen4 43)) = true := by
          simpa [modeHdrLen4, hb0] using hhdr
        obtain ⟨w, -, hMw⟩ := hob.leafCase L c π hlen hfb4 hμ4 hSL hhdr0 hb0 hacc
        exact ⟨w, rel_of_inner4ModeWitness driver hMw⟩
      · have hhdr1 : hdrOkWith4 leafStmt nodeStmt (2 ^ 17) vk c (π.extract 0 (hdrLen4 44)) = true := by
          simpa [modeHdrLen4, hb1] using hhdr
        obtain ⟨w, -, hMw⟩ := hob.step2Case L c π hlen hfb4 hμ4 hSL hSP hhdr1 hb1 hacc
        exact ⟨w, rel_of_inner4ModeWitness driver hMw⟩
      · have hhdr2 : hdrOkWith4 leafStmt nodeStmt (2 ^ 17) vk c (π.extract 0 (hdrLen4 44)) = true := by
          simpa [modeHdrLen4, hb2] using hhdr
        obtain ⟨w, -, hMw⟩ := hob.recCase L c π hlen hfb4 hμ4 hSL hSP hhdr2 hb2 hacc
        exact ⟨w, rel_of_inner4ModeWitness driver hMw⟩
    rw [extractor, ite_eq_left hS, ite_eq_right hD, hvk]
    exact search_spec_acc (fun _ _ hp' => fits_inner driver.verify hp') hEx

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
noncomputable def extract (driver : InnerCompatible) (terminal : XIR) (c : Digest) (pi : Proof) (L : Log) : Option Wit :=
  match parse pi with
  | none => none
  | some p => extractor terminal (accV driver.verify) c (if c = p.a then p.left else p.right) L

theorem extract_ok (driver : InnerCompatible) (terminal : XIR) {vk c : Digest} {pi : Proof} {L : Log}
    (cap : L.length ≤ logCap) (good : ¬ FullBad L) (budget : μI_inner4 L < 1)
    (ok : (verify vk c pi).runLog L = some true) :
    ∃ w, extract driver terminal c pi L = some w ∧ Rel (accV driver.verify vk) c w := by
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
        simpa only [ite_true] using sparse_inner4_branch_extract driver terminal cap good budget hl hnl l
      · have second := member.resolve_left first
        subst c
        simpa only [ite_eq_right first] using sparse_inner4_branch_extract driver terminal cap good budget hr hnr r
    · simp [OProg.runLog] at ok

open scoped NNReal Classical

end Packed674.JointInner
end ScopeJointInner
