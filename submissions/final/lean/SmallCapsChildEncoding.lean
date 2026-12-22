import Lvm6CertRead
import SmallCapsChildOut
import SmallCapsSignedChild
import SmallCapsWordMap
import SmallCapsReorder

section
-- SmallCapsExtractReaders
set_option autoImplicit false
set_option maxRecDepth 40000

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X Lvm6.Q
open Lvm.Replay Lvm6.Cert

def physicalLens := 856 :: blkLens physicalBlocks

theorem physicalLens_plan : signedPlan.map PE6.len = 7 :: physicalLens := by decide +kernel

theorem physicalLens_ok : physicalLens.all (fun n => decide (n % 8 = 0)) = true := by decide +kernel

theorem physicalLens_size : 6 + lanesOf physicalLens = 51352 := by decide +kernel

theorem physicalStackTrace (q : Stack) :
    Lvm6.Node.Asm.trOfS q = readTrace6 physicalLens (Ws q) := by
  rw [Lvm6.Node.Asm.trOfS, physicalPlan_eq, wsS_eq]
  apply decode6_readTrace _ physicalLens_plan
    (fun n h => of_decide_eq_true (List.all_eq_true.mp physicalLens_ok n h))
  change 6 + lanesOf physicalLens ≤ _
  rw [physicalLens_size]
  decide

theorem canonicalStackTrace (q : Stack) :
    semanticTrace (Lvm6.Node.Asm.wsS q) = readTrace6 lensD (fun j => Ws q (physicalWord j)) := by
  let ws := Lvm6.Node.Asm.wsS q
  have hLen : ws.length = 2^16 := by simp [ws, wsS_eq, nL]
  have hP : hashedLen6 signedPlan ≤ 8*ws.length := by rw [signedGeometry, hLen]; decide
  have hR : hashedLen6 planP17 ≤ 8*ws.length := by rw [hLen]; decide +kernel
  rw [← canonicalWords_decode _ hP hR]
  have eq : canonicalWords ws = (List.range nL).map (fun j => Ws q (physicalWord j)) := by
    unfold canonicalWords
    rw [hLen]
    apply List.map_congr_left
    intro j hj
    rw [show ws = (List.range nL).map (Ws q) by exact wsS_eq q]
    have fit := physicalWord_bounds (by decide : 51352 ≤ nL) (List.mem_range.mp hj)
    simp only [getD_toArray, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range fit, Option.map_some,
      Option.getD_some]
  change decode6 planP17 (canonicalWords ws) = _
  rw [eq]
  apply decode6_readTrace _
    (by rw [← planOf_P17_eq]; exact planOf_P_lens)
    (fun n h => (lensOK n h).1)
  change 6 + lanesOf lensD ≤ _
  rw [lanesD]
  decide

end Multiproof.SmallCaps

end

section
-- SmallCapsChildCopy
set_option autoImplicit false

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X Multiproof.Plan

/-- The scatter used by the extractor implements the same word permutation
as the verifier's canonical view. -/
theorem groupCopy_matches {o : Lvm6.Q.Open6Q} (ho : o ∈ Lvm6.opensTabP17)
    {span : CopySpan} (hm : span ∈ groupSpans (groupBase o) o.t (o.row/8) o.path)
    (k : Nat) (hk : k < span.len) :
    span.src+k = tB6 + physicalWord (span.dst-canonicalBase+k) := by
  unfold groupSpans at hm
  obtain ⟨row, hr, hm⟩ := List.mem_flatMap.mp hm
  obtain ⟨slot, hs, rfl⟩ := List.mem_map.mp hm
  have r := List.mem_range.mp hr
  have h := List.mem_range.mp hs
  have dst : (mkCopy
      (groupBase o + Geometry.layerWord o.t (o.row/8) row slot)
      (groupBase o + row*(5+o.row/8+o.path*13) +
        (if slot = 0 then 0 else 5+o.row/8+(slot-1)*13))
      (if slot = 0 then 5+o.row/8 else 13)).dst - canonicalBase =
      rawStart (groupBase o) o row slot := by
    simp only [mkCopy, Nat.add_sub_cancel_left, rawStart, rowStride]
    rw [Nat.mul_comm o.path 13, Nat.mul_comm (slot-1) 13]
  rw [dst]
  cases slot with
  | zero =>
    change k < 5+o.row/8 at hk
    rw [groupWord_leaf ho r hk]
    unfold entryStart mkCopy
    dsimp only
    omega
  | succ level =>
    change k < 13 at hk
    have depth : level < o.path := by omega
    rw [groupWord_node ho r depth hk]
    unfold entryStart mkCopy
    dsimp only
    omega

theorem fixedWord {j : Nat}
    (h0 : ¬ groupContains o0 j) (h1 : ¬ groupContains o1 j) (h2 : ¬ groupContains o2 j) :
    physicalWord j = j := by simp [physicalWord, h0, h1, h2]

theorem unchangedCopy_matches (lo hi : Nat) (k : Nat) (hk : k < hi-lo)
    (h0 : ¬ groupContains o0 (lo+k)) (h1 : ¬ groupContains o1 (lo+k)) (h2 : ¬ groupContains o2 (lo+k)) :
    (unchanged lo hi).src+k = tB6 + physicalWord ((unchanged lo hi).dst-canonicalBase+k) := by
  simp [unchanged, mkCopy, fixedWord h0 h1 h2, Nat.add_assoc]

theorem childCopy_matches {span : CopySpan} (hm : span ∈ childCopies)
    {k : Nat} (hk : k < span.len) :
    span.src+k = tB6 + physicalWord (span.dst-canonicalBase+k) := by
  simp only [childCopies, List.mem_append, List.mem_singleton, or_assoc] at hm
  rcases hm with rfl | h | rfl | h | rfl | h | rfl
  · simp only [unchanged, mkCopy] at hk
    apply unchangedCopy_matches _ _ k hk
    all_goals simp [groupContains, groupBase, rowStride, o0, o1, o2] <;> omega
  · exact groupCopy_matches (o := o0) (by simp [opensConcrete]) h k hk
  · simp only [unchanged, mkCopy] at hk
    apply unchangedCopy_matches _ _ k hk
    all_goals simp [groupContains, groupBase, rowStride, o0, o1, o2] <;> omega
  · exact groupCopy_matches (o := o1) (by simp [opensConcrete]) h k hk
  · simp only [unchanged, mkCopy] at hk
    apply unchangedCopy_matches _ _ k hk
    all_goals simp [groupContains, groupBase, rowStride, o0, o1, o2] <;> omega
  · exact groupCopy_matches (o := o2) (by simp [opensConcrete]) h k hk
  · simp only [unchanged, mkCopy] at hk
    apply unchangedCopy_matches _ _ k hk
    all_goals simp [groupContains, groupBase, rowStride, o0, o1, o2] <;> omega

theorem reorderChild_view (I : Array Word) (s : St) (hs : Inv s.M)
    (full : canonicalBase+streamWords ≤ s.M.size) {j : Nat} (hj : j < streamWords) :
    rd (semXIR I reorderChild s).M (canonicalBase+j) =
      rd s.M (tB6+physicalWord j) := by
  obtain ⟨_, reads, _⟩ := reorderChild_sem I s hs full
  obtain ⟨span, included, covers, _, value⟩ := reads (canonicalBase+j) (by omega) (by omega)
  have fit := of_decide_eq_true (List.all_eq_true.mp copySpans_good span included)
  unfold contains at covers
  unfold goodSpan at fit
  rw [value, childCopy_matches included (by omega : canonicalBase+j-span.dst < span.len)]
  have address : span.dst - canonicalBase + (canonicalBase+j-span.dst) = j := by omega
  rw [address]

end Multiproof.SmallCaps

end

set_option autoImplicit false
set_option maxRecDepth 25000

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X Lvm6.Cert

theorem concat_answers_bytes (tr : Trace) :
    (concat ((tr.map Prod.snd).map digestBytes)).data.toList =
      (tr.map fun e => e.2.toList).flatten := by
  induction tr with
  | nil => rfl
  | cons h tr ih =>
    change (digestBytes h.2 ++ concat ((tr.map Prod.snd).map digestBytes)).data.toList =
      h.2.toList ++ (tr.map fun e => e.2.toList).flatten
    rw [ByteArray.data_append, Array.toList_append, ih]
    rfl

theorem proofRun_equiv (W : Nat → Word) (leafLs : List Nat) (len0 : Nat)
    (bs : List (Nat × List (Nat × Nat))) :
    segOut W false 0 (pSeg6 leafLs (len0 :: blkLens bs)) =
      segOut W false 0 (pSegB leafLs len0 bs) := by
  rw [pSegB, pSeg6, segOut_cat, segOut_cat, segOut_blksF W (shift_pieceSeg W leafLs), pSegs6_eq]

theorem rawChildProof_bytes (W : Nat → Word) :
    (Lvm6.X.reassemble6 leafLsD (readTrace6 lensD W)).data.toList =
      wordsBytes (segOut W false 0 rawChildProof) := by
  rw [reassemble6_words W leafLsD lensD (fun n h => (lensOK n h).1)]
  rw [lensD_blocks, proofRun_equiv]
  rfl

theorem proofSegment_words (W : Nat → Word) :
    segOut W false 0 proofSegment =
      bytesWords (encodeFallback (Lvm6.X.reassemble6 leafLsD (readTrace6 lensD W))
        (readTrace6 lensD W)).data.toList := by
  unfold encodeFallback
  rw [ByteArray.data_append, Array.toList_append, concat_answers_bytes, rawChildProof_bytes, lensD_blocks,
    ← answerSegment_bytes, ← wordsBytes_append, bytesWords, packBytes_wordsBytes, wordsBytes_length,
    List.length_append, segOut_length, segOut_length]
  rfl

theorem segOut_reads {A B : Nat → Word} {seg : Seg}
    (eq : ∀ j, A j = B j) : segOut A false 0 seg = segOut B false 0 seg := by
  have e : A = B := funext eq
  rw [e]

def storedLeft (raw physical : Nat → Word) (σ : Sig) : Signed :=
  let l := readTrace6 lensD raw
  ⟨encodeFallback (Lvm6.X.reassemble6 leafLsD l) l, readTrace6 physicalLens physical, σ⟩

theorem storedLeft_stack (q : Stack) :
    storedLeft (fun j => Ws q (physicalWord j)) (Ws q) (Lvm6.Node.Asm.σOfS q) =
      childFromPhysical (Lvm6.Node.Asm.trOfS q) (Lvm6.Node.Asm.σOfS q) := by
  have canonical := canonicalStackTrace q
  have physical : physicalTrace (Lvm6.Node.Asm.wsS q) = Lvm6.Node.Asm.trOfS q := by
    rw [Lvm6.Node.Asm.trOfS,physicalTrace, physicalPlan_eq]
  have order := canonicalOrder_semantic (Lvm6.Node.Asm.wsS q)
  rw [physical] at order
  have reassembly := reassemble6_P (fun j => Ws q (physicalWord j))
  rw [← canonical] at reassembly
  have traceEq : readTrace6 physicalLens (Ws q) = Lvm6.Node.Asm.trOfS q := (physicalStackTrace q).symm
  unfold storedLeft childFromPhysical
  dsimp only
  rw [traceEq, order, ← canonical, reassembly]

end Multiproof.SmallCaps

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X Lvm6.Cert

theorem copySpans_noOut (xs : List CopySpan) : hasOut (copySpans xs) = false := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (false || hasOut (copySpans xs)) = false
    exact ih

attribute [local irreducible] semXIR reorderChild proofSegment traceSegment

theorem emitLeftChild_sem (I : Array Word) (s : St) (inv : Inv s.M)
    (room : canonicalBase+streamWords ≤ s.M.size) :
    let st := semXIR I emitLeftChild s
    st.o.toList = s.o.toList ++ RecursionFast.signedWords
      (storedLeft (fun j => rd s.M (tB6+physicalWord j)) (fun j => rd s.M (tB6+j)) (sigOf (rd s.M) sB6)) ∧
    (∀ j, regs ≤ j → j < canonicalBase → rd st.M j = rd s.M j) ∧ Inv st.M := by
  let u := semXIR I reorderChild s
  let v := semXIR I (emitSegment canonicalBase proofSegment) u
  let w := semXIR I (emitSegment tB6 traceSegment) v
  obtain ⟨iu, _, ku⟩ := reorderChild_sem I s inv room
  obtain ⟨ov, kv, iv⟩ := emitSegment_sem I u iu (base := canonicalBase) signed_segments.1 signed_segments.2.2.1 (by decide) (by decide)
  obtain ⟨ow, kw, iw⟩ := emitSegment_sem I v iv (base := tB6) signed_segments.2.1 signed_segments.2.2.2.1 (by decide) (by decide)
  obtain ⟨os, ks, is⟩ := outCpIR_sem I w iw (show regs ≤ sB6 by decide) (show sB6+597 < 2^64 by decide)
  have kv0 (j : Nat) (hr : regs ≤ j) (hh : j < canonicalBase) :
      rd v.M j = rd s.M j := (kv j hr).trans (ku j hr (Or.inl hh))
  have kw0 (j : Nat) (hr : regs ≤ j) (hh : j < canonicalBase) :
      rd w.M j = rd s.M j := (kw j hr).trans (kv0 j hr hh)
  have pTrace : readTrace6 lensD (src u.M apC canonicalBase) =
      readTrace6 lensD (fun j => rd s.M (tB6+physicalWord j)) := by
    apply readTrace6_congr
    intro j hj
    rw [show src u.M apC canonicalBase j = rd u.M (canonicalBase+j) by
      apply src_apC
      rw [lanesD] at hj
      change 2147352576+j < 2^40
      omega]
    exact reorderChild_view I s inv room (by rw [lanesD] at hj; exact hj)
  have tTrace : readTrace6 physicalLens (src v.M apC tB6) =
      readTrace6 physicalLens (fun j => rd s.M (tB6+j)) := by
    apply readTrace6_congr
    intro j hj
    rw [physicalLens_size] at hj
    rw [src_apC _ (by simp only [tB6]; omega)]
    exact kv0 _ (by change 256 ≤ 70057984+j; omega) (by simp only [canonicalBase,tB6]; omega)
  have sig : wsAt (rd w.M) sB6 597 = sigWords (sigOf (rd s.M) sB6) := by
    rw [sigWords_sigOf]
    unfold wsAt
    apply List.map_congr_left
    intro j hj
    exact kw0 _ (by simp only [regs,sB6]; omega) (by have := List.mem_range.mp hj; simp only [sB6,canonicalBase]; omega)
  -- F-p2: `semXIR_seq`/`semXIR_ite` as hypotheses, so that simp rewrites by proof terms instead of by unfolding `semXIR`.
  have sq : ∀ p q (t : St), semXIR I (.seq p q) t = semXIR I q (semXIR I p t) := fun p q t => semXIR_seq I p q t
  simp only [emitLeftChild, sq]
  change (semXIR I (outCpIR sB6 597) w).o.toList = _ ∧ _ ∧ _
  refine ⟨?_, fun j hr hb => (ks j hr).trans (kw0 j hr hb), is⟩
  rw [os, ow, ov, proofSegment_words, traceSegment_words, ← show physicalLens = 856 :: blkLens physicalBlocks from rfl,
    pTrace, tTrace, sig]
  simp only [RecursionFast.signedWords, storedLeft, List.append_assoc]
  have out : (semXIR I reorderChild s).o = s.o := by
    apply sem_o
    unfold reorderChild
    exact copySpans_noOut _
  rw [out]

end Multiproof.SmallCaps
