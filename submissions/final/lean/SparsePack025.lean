import SparsePack024
import JointXSelector
import JointXBudget

section ScopeJointDispatch
namespace Packed674.JointInner
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X Lvm6 Lvm6.X Lvm6.Inner4Ary
open Packed674.Machine RecursionFast.WitnessSending
open scoped NNReal
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

def tag (π : Proof) : Bool := π.data.getD 7 0 == 49

def dispatch : SProg := fun vk c π =>
  if tag π then verify vk c π else sparseV vk c π

-- Header lemmas from PackedInner, needed here for the disjoint dispatch.
private theorem extract_getBang_lt {π : ByteArray} {n i : ℕ} (hi : i < n) (hn : n ≤ π.size) :
    (π.extract 0 n).get! i = π.data.getD i 0 := by
  have h1 : (π.extract 0 n).size = n := by simp [ByteArray.size_extract, hn]
  have h2 : i < (π.extract 0 n).data.size := by change i < (π.extract 0 n).size; omega
  have h3 : i < π.data.size := by change i < π.size; omega
  show (π.extract 0 n).data.getD i 0 = π.data.getD i 0
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h2, Option.getD_some,
    Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h3, Option.getD_some]
  simp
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


theorem legacy_tag {vk c : Digest} {π : Proof} {tr : Trace}
    (ok : (sparseV vk c π).runSeq tr = some true) : tag π = false := by
  cases hb : Cert.isB π
  · rw [sparse_unchanged vk c π hb, CombinedWire.VScFinal_notB vk c π hb] at ok
    obtain ⟨sz,h⟩ := vInner4_runSeq_accept_hdr ok
    unfold hdrOkWith4 at h
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h
    have eight : 8 ≤ modeHdrLen4 π := by unfold modeHdrLen4 hdrLen4; split_ifs <;> decide
    have byte := h.1.1 7 (by decide)
    rw [extract_getBang_lt (by omega) sz] at byte
    simp [tag, byte, magicInner4]
  · simp only [Cert.isB, beq_iff_eq] at hb
    simp [tag, hb]

theorem preserve {vk c : Digest} {s : Signed} (accepted : accV sparseV vk c s = true) :
    accV dispatch vk c s = true := by
  unfold accV accWith at accepted ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at accepted ⊢
  refine ⟨accepted.1, ?_⟩
  have ok := accepted.2
  cases hs : isS s.π
  · have eq : Vwith sparseV vk c s.π = .ret true := by
      rw [V_W sparseV vk c s.π hs] at ok ⊢
      cases ht : s.tr <;> simp only [ht, OProg.runSeq, Option.some.injEq, reduceCtorEq] at ok
      · exact congrArg OProg.ret ok
    obtain ⟨w,_,enc,rel⟩ := V_W_sound sparseV vk c s.π hs eq
    have lifted : Rel (accV dispatch vk) c w := by
      cases w with
      | leaf xs => exact rel
      | node a b l r => exact ⟨rel.1, preserve rel.2.1, preserve rel.2.2⟩
    rw [← enc, V_encode dispatch lifted, ← eq]
    exact ok
  · rw [V_S sparseV vk c s.π hs] at ok
    rw [V_S dispatch vk c s.π hs, dispatch, ite_eq_right (by simp [legacy_tag ok])]
    exact ok
termination_by s.π.size
decreasing_by
  · rw [← enc]; exact (size_child_lt _ _ _ _).1
  · rw [← enc]; exact (size_child_lt _ _ _ _).2

theorem lift_rel {vk c : Digest} {w : Wit} (h : Rel (accV sparseV vk) c w) :
    Rel (accV dispatch vk) c w := by
  cases w with
  | leaf xs => exact h
  | node a b l r => exact ⟨h.1, preserve h.2.1, preserve h.2.2⟩

end Packed674.JointInner
end ScopeJointDispatch

section ScopeJointXSelectSem
namespace Packed674.JointInner.View
open RecursionFast Lvm Lvm.X Lvm.T Lvm6 Lvm6.X Lvm6.Inner4Ary
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

theorem request_eq (c : Digest) (π : Proof) (L : Log) :
    request (extractorInput c π L).toArray = packBytes c.toList := by
  have eq : request (extractorInput c π L).toArray =
      (List.range 4).map (fun i => (extractorInput c π L).toArray.getD i 0) := by rfl
  rw [eq]
  refine List.ext_getElem (by rw [List.length_map,List.length_range,packBytes_digest_length]) ?_
  intro i hi hj
  rw [List.getElem_map,List.getElem_range,getD_toArray,tape_prefix _ _ _ _ (by
    rw [packBytes_digest_length] at hj; exact hj),List.getD_eq_getElem _ _ hj]

private theorem prefix_eq (π : Proof) (n : Nat) :
    (⟨(π.data.toList.take n).toArray⟩ : ByteArray) = π.extract 0 n := by
  apply ByteArray.ext
  apply Array.ext'
  simp [List.extract_eq_take_drop]

private theorem mode_eq (π : Proof) (n : Nat) (hn : 16 ≤ n) :
    Lvm.u64At (π.extract 0 n) 8 = Lvm.u64At π 8 := by
  rw [← prefix_eq,← Lvm6.toNat_rdU64]
  have eq : (rdU64 π.data.toList 8).toNat = Lvm.u64At π 8 := by simp [Lvm6.toNat_rdU64]
  rw [← eq,toNat_rdU64',toNat_rdU64']
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [getD_take' _ (by omega)]

theorem hash_accept (vk b c : Digest) (π : Proof) (L : Log) (s : St) (hs : Inv s.M)
    (mode : Lvm.u64At π 8 = 0)
    (ok : (inner vk b π).runLog L = some true) :
    lanes (semXIR (extractorInput c π L).toArray leafHash s) = packBytes b.toList := by
  obtain ⟨_,size,hdr,_,_⟩ := VInner4Fast_guardGate_accept ok
  have hlen : 56 ≤ modeHdrLen4 π := by unfold modeHdrLen4; split <;> decide
  unfold hdrOkWith4 at hdr
  simp only [mode_eq _ _ (show 16 ≤ modeHdrLen4 π by omega),mode,beq_self_eq_true,
    ite_true,Bool.and_eq_true,decide_eq_true_eq] at hdr
  have eq := hdr.2.2.2
  rw [hdr.2.1] at eq
  rw [eq]
  apply hash_sem _ _ hs _ _ _ _ (by decide)
  · intro i hi
    have d := tape_digest (c := c) (L := L) (o := 24) (by decide) hlen size hi
    rw [rdD_eq,prefix_eq] at d
    exact d
  · have d := tape_u64 (c := c) (L := L) (o := 16) (by decide) (by omega) size
    rw [Lvm6.toNat_rdU64,prefix_eq,hdr.2.1] at d
    exact d

theorem select_sem (vk b c : Digest) (π : Proof) (L : Log) (s : St) (hs : Inv s.M)
    (size : π.size = 225256) (ht : (extractorInput c π L).length ≤ 2^64)
    (mode : Lvm.u64At (Front.component true π) 8 = 0)
    (ok : (inner vk b (Front.component true π)).runLog L = some true) :
    rd (semXIR (extractorInput c π L).toArray selector s).M 80 ≠ 0 ↔ c = b := by
  rw [selector,sem (tape_matches true c L size ht) _ selector_facts.2.2.2 s hs.1,
      semXIR_seq,compare_sem _ _ (by rw [size_sem]; exact hs.1),request_eq,
      hash_accept vk b c _ L s hs mode ok]
  exact ⟨packBytes_digest_inj,fun h => h ▸ rfl⟩

end Packed674.JointInner.View
end ScopeJointXSelectSem

section ScopeJointXBranch
/- Gate lemmas from PackedInner, specialized here so that the component
   decoder can start after a length test and a statement selection. -/
namespace Packed674.JointInner.View
open Packed674.Machine
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 100000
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

theorem branch {vk c : Digest} {π : Proof} {L : Log}
    (hfb : ¬ FullBad L) (hμ4 : μI_inner4 L < 1)
    (hacc : (VInner4Fast (guardGate4 FInner4Concrete) vk c π).runLog L = some true)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64)
    (s : St) (hs : Inv s.M) (ho : s.o = #[])
    (hm : XB.mem6B + mpwX * (extractorInput c π L).length ≤ s.M.size) :
    (π.size ≠ 225256 ∧ π.size ≠ 166408) ∧
    ∃ w, decodeWit (semXIR (extractorInput c π L).toArray decInner4 s).o.toList = some w ∧
      Rel (accV sparseV vk) c w := by
  have hKs : ksRegAffInner4B = true := ksRegAffInner4B_of_accept_final hacc
  have hGateEq : guardGate4 FInner4Concrete = guardGate4 (FInner4 fLeaf4Concrete fPure4Concrete) := by
    funext π' acc; simp [guardGate4, FInner4Concrete, hKs]
  have hacc' : (VInner4Fast (guardGate4 (FInner4 fLeaf4Concrete fPure4Concrete)) vk c π).runLog L = some true := by
    have h := hacc
    rwa [hGateEq] at h
  obtain ⟨h16, hszHdr, hhdr, hbMode, hGuard⟩ := VInner4Fast_guardGate_accept hacc'
  have hfb4 := not_fullBad4_of_not_fullBad hfb
  obtain ⟨-, -, -, -, nsFin, hEv, hExt, hRG, hW⟩ := μI_inner4_extract_rich hfb4 hμ4 hacc'
  have sz := (Lvm6.Inner4Ary.XSpec.walkHist4_align hbMode h16 hszHdr rfl hW).1
  refine ⟨by rw [sz]; split <;> decide,?_⟩
  exact decInner4_sem (accV_sparse_of_VInner4Acc vk) hGuard hKs hbMode rfl h16 hszHdr hhdr
    hExt hRG hW hfb hq ht s hs ho hm

theorem projection (r : Bool) {vk c : Digest} {π : Proof} {L : Log}
    (hfb : ¬ FullBad L) (hμ4 : μI_inner4 L < 1)
    (hacc : (inner vk c (Front.component r π)).runLog L = some true)
    (sz : π.size = 225256) (hd : InDomFinal c π L)
    (s : St) (hs : Inv s.M) (ho : s.o = #[])
    (hm : XB.mem6B + mpwX * (extractorInput c π L).length ≤ s.M.size) :
    ∃ w, decodeWit (semXIR (extractorInput c π L).toArray (lift r decInner4) s).o.toList = some w ∧
      Rel (accV sparseV vk) c w := by
  have short : (extractorInput c (Front.component r π) L).length ≤ (extractorInput c π L).length :=
    Nat.le.intro (tape_delta r c L sz)
  rw [sem (tape_matches r c L sz hd.2.2) _ ready_inner s hs.1]
  exact (branch hfb hμ4 hacc hd.2.1 (short.trans hd.2.2) s hs ho
      ((Nat.add_le_add_left (Nat.mul_le_mul_left _ short) _).trans hm)).2

end Packed674.JointInner.View
end ScopeJointXBranch

section ScopeJointXDecode
namespace Packed674.JointInner.View
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Packed674.Machine Lvm.Nb Lvm6.UnifiedPot Lvm6.Inner4Ary.Whir4Ext
open scoped NNReal Classical
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
attribute [local irreducible] semXIR initStFinal decoder selector checkLength projections lift

theorem parsed_pair {π : Proof} {p : Pair} (h : parse π = some p) :
    π.size = 225256 ∧ p.left = Front.component false π ∧ p.right = Front.component true π := by
  unfold parse at h
  split at h
  · cases h
  next ok =>
    have sz : π.size = 225256 := by
      by_contra hn
      simp [hn] at ok
    refine ⟨sz,?_⟩
    dsimp only at h
    split at h
    · cases h; exact ⟨rfl,rfl⟩
    · cases h

theorem joint_from {vk c : Digest} {π : Proof} {L : Log}
    (hfb : ¬ FullBad L) (hμ : μI_inner4 L < 1)
    (ok : (verify vk c π).runLog L = some true) (hd : InDomFinal c π L)
    (start : St) (inv : Inv start.M) (empty : start.o = #[])
    (space : XB.mem6B + mpwX * (extractorInput c π L).length ≤ start.M.size) :
    π.size ≠ 166408 ∧
    ∃ w, decodeWit (semXIR (extractorInput c π L).toArray decoder start).o.toList = some w ∧ Rel (accV sparseV vk) c w := by
  unfold verify at ok
  cases h : parse π with
  | none => simp [h,OProg.runLog] at ok
  | some p =>
    simp only [h,Joint.select] at ok
    split at ok
    · next member =>
      obtain ⟨sz,l,r⟩ := parsed_pair h
      refine ⟨by rw [sz]; decide, ?_⟩
      obtain ⟨a,b⟩ := (core_log vk p L).mp ok
      rw [l] at a
      rw [r] at b
      have mode : u64At (Front.component true π) 8 = 0 := by
        have v := parsed h
        simp only [valid,Bool.and_eq_true,beq_iff_eq] at v
        rw [← r]; exact v.2
      let inp := extractorInput c π L
      let s := semXIR inp.toArray checkLength start
      let z := semXIR inp.toArray selector s
      have hs : Inv s.M := inv_sem _ check_wf inv
      have hz : Inv z.M := inv_sem _ selector_wf hs
      have ho : z.o = #[] := by
        unfold z s
        rw [sem_o _ _ _ selector_facts.2.1,sem_o _ _ _ (by simp [checkLength,readAt,hasOut])]
        exact empty
      have hm : XB.mem6B + mpwX * inp.length ≤ z.M.size := by
        simpa only [z,s,size_sem] using space
      have hlen := (check_sem c π L start inv
        (by rw [sz]; decide)).mpr sz
      have hsB := select_sem vk p.b c π L s hs sz hd.2.2 mode b
      rw [decoder,semXIR_seq,semXIR_ite,ite_eq_right hlen,projections,semXIR_seq,semXIR_ite]
      by_cases hc : c = p.b
      · rw [ite_eq_right (hsB.mpr hc)]
        rw [← hc] at b
        exact projection true hfb hμ b sz hd z hz ho hm
      · have zero := not_ne_iff.mp (mt hsB.mp hc)
        rw [ite_eq_left zero]
        rw [← member.resolve_right hc] at a
        exact projection false hfb hμ a sz hd z hz ho hm
    · simp [OProg.runLog] at ok

theorem joint_in_domain {vk c : Digest} {π : Proof} {L : Log}
    (hfb : ¬ FullBad L) (hμ : μI_inner4 L < 1)
    (ok : (verify vk c π).runLog L = some true) (hd : InDomFinal c π L) :
    ∃ w, decodeWit (semXIR (extractorInput c π L).toArray decoder
      (initStFinal (extractorInput c π L))).o.toList = some w ∧ Rel (accV sparseV vk) c w :=
  (joint_from hfb hμ ok hd _ (initStFinal_inv _) (initStFinal_o _)
    (initStFinal_size _).symm.le).2

theorem ordinary_from {vk c : Digest} {π : Proof} {L : Log}
    (hfb : ¬ FullBad L) (hμ : μI_inner4 L < 1)
    (ok : (inner vk c π).runLog L = some true) (hd : InDomFinal c π L)
    (start : St) (inv : Inv start.M) (empty : start.o = #[])
    (space : XB.mem6B + mpwX * (extractorInput c π L).length ≤ start.M.size) :
    π.size ≠ 166408 ∧
    ∃ w, decodeWit (semXIR (extractorInput c π L).toArray decoder start).o.toList = some w ∧ Rel (accV sparseV vk) c w := by
  let inp := extractorInput c π L
  let s := semXIR inp.toArray checkLength start
  have hs : Inv s.M := inv_sem _ check_wf inv
  have ho : s.o = #[] := (sem_o _ checkLength start (by simp [checkLength,readAt,hasOut])).trans (empty)
  have hm : XB.mem6B + mpwX * inp.length ≤ s.M.size := by
    simpa only [s,size_sem] using space
  obtain ⟨ne,done⟩ := branch hfb hμ ok hd.2.1 hd.2.2 s hs ho hm
  refine ⟨ne.2, ?_⟩
  have zero := not_ne_iff.mp (mt (check_sem c π L start inv
    (lt_of_le_of_lt hd.1 (by unfold outCap; decide))).mp ne.1)
  rw [decoder,semXIR_seq,semXIR_ite,ite_eq_left zero]
  exact done

theorem ordinary_in_domain {vk c : Digest} {π : Proof} {L : Log}
    (hfb : ¬ FullBad L) (hμ : μI_inner4 L < 1)
    (ok : (inner vk c π).runLog L = some true) (hd : InDomFinal c π L) :
    ∃ w, decodeWit (semXIR (extractorInput c π L).toArray decoder
      (initStFinal (extractorInput c π L))).o.toList = some w ∧ Rel (accV sparseV vk) c w :=
  (ordinary_from hfb hμ ok hd _ (initStFinal_inv _) (initStFinal_o _)
    (initStFinal_size _).symm.le).2

end Packed674.JointInner.View
end ScopeJointXDecode
