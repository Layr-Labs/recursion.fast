import SmallCapsNodeOutput
import SmallCapsFallback2

set_option autoImplicit false
set_option maxRecDepth 25000

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X Lvm6.Cert
open Lvm.Replay

theorem layeredWitFits (x : Hdr) (q : Stack) :
    (witOf6 x q (childFromPhysical (Node.Asm.trOfS q) (Node.Asm.σOfS q)) (Node.Asm.σlOfS q)).Fits := by
  have hl : (blocksOf q).length = 2^17 := length_blocksOfAt 17 q
  have sigFit (b : Nat) :
      (sigOf (stW q) b).idx < 2^64 ∧
      (sigOf (stW q) b).ots.length = wotsLen ∧ (sigOf (stW q) b).path.length = sigHeight := by
    simp only [sigOf, List.length_map, List.length_range]
    exact ⟨BitVec.isLt _,trivial,trivial⟩
  unfold witOf6
  split_ifs
  · change (blocksOf q).length < _
    rw [hl]
    decide
  · constructor
    · rw [← storedLeft_stack q, ← sigOf_child q]
      let W := fun j => Ws q (physicalWord j)
      let tr := readTrace6 lensD W
      have hraw : (Lvm6.X.reassemble6 leafLsD tr).size = 165408 := by
        have b := rawChildProof_bytes W
        have c := congrArg List.length b
        rw [Array.length_toList, wordsBytes_length, segOut_length] at c
        rw [signed_segments.2.2.2.2.1] at c
        exact c
      have hcanon : tr.length = 3217 := by
        simp only [tr, readTrace6, List.length_cons, List.length_map, length_walk, length_lensD]
      -- M-c7e: the fallback form at the stage-2 raw size (`SmallCapsFallback2`, 274080 bytes; OPEN row 15)
      have eqSize : (encodeFallback (Lvm6.X.reassemble6 leafLsD tr) tr).size = answerFallbackBytes2 :=
        (encodeFallback_shape2 hraw hcanon).1
      have gear : Node.Asm.trOfS q = physicalTrace (Node.Asm.wsS q) := by
        rw [Node.Asm.trOfS,physicalPlan_eq,physicalTrace]
      have bound := cappedPhysical (ws := Node.Asm.wsS q) (by
        rw [wsS_eq, List.length_map,List.length_range,signedGeometry]; decide)
      have len := physicalSize (Node.Asm.wsS q)
      have sigEq := sigFit (39*2^16+31*2^11)
      unfold Signed.Fits
      refine ⟨?_,?_,?_,sigEq.1,sigEq.2.1,sigEq.2.2⟩
      · change (encodeFallback (Lvm6.X.reassemble6 leafLsD tr) tr).size < _
        rw [eqSize]
        decide
      · change (readTrace6 physicalLens (Ws q)).length < _
        rw [← physicalStackTrace q,gear,len]
        decide
      · intro e he
        change e ∈ readTrace6 physicalLens (Ws q) at he
        rw [← physicalStackTrace q,gear] at he
        exact (bound e he).trans_lt (by decide)
    · rw [← sigLeaf6_eq q]
      have hh := sigFit (39*2^16+31*2^11+597)
      unfold Signed.Fits
      refine ⟨?_,by change 0 < 2^64; decide,fun _ he => False.elim (List.not_mem_nil he),hh.1,hh.2.1,hh.2.2⟩
      rw [WitnessSending.size_encode_leaf,hl]
      decide

theorem heldLeaf {M : Mem} {q : Stack} (held : HeapHolds M q) :
    xs6 nD (fun m r => rd M (treeColB6+m*treeStride6+r)) = blocksOf q := by
  rw [← xs6_blocksOf q, show nD = 2^17 from rfl]
  refine xs6_congr fun m hm i hi => ?_
  rw [show treeColB6+m*treeStride6+(2^17+i) = colB6+(m*treeStride6+(2^17+i))
    by simp only [treeColB6,colB6,treeStride6]; ring,
    held _ (by simp only [stride6,treeStride6]; omega),stW]
  congr 3
  simp only [treeStride6]
  ring

theorem heldLeft {M : Mem} {q : Stack} (held : HeapHolds M q) :
    storedLeft (fun j => rd M (tB6+physicalWord j)) (fun j => rd M (tB6+j)) (sigOf (rd M) sB6) =
      childFromPhysical (Node.Asm.trOfS q) (Node.Asm.σOfS q) := by
  rw [← storedLeft_stack q]
  have word (j : Nat) (hj : j < 2^16) : rd M (tB6+j) = Ws q j := by
    rw [show tB6+j = colB6+(39*2^16+j) by simp only [tB6,colB6]; ring,
      held _ (by simp only [stride6]; omega),Ws]
  have left : readTrace6 lensD (fun j => rd M (tB6+physicalWord j)) =
      readTrace6 lensD (fun j => Ws q (physicalWord j)) := by
    apply readTrace6_congr
    intro j hj
    rw [lanesD] at hj
    exact word _ (physicalWord_bounds (by decide) (by omega))
  have phys : readTrace6 physicalLens (fun j => rd M (tB6+j)) = readTrace6 physicalLens (Ws q) := by
    apply readTrace6_congr
    intro j hj
    rw [physicalLens_size] at hj
    exact word j (by omega)
  have sig : sigOf (rd M) sB6 = Node.Asm.σOfS q := by
    rw [← sigOf_child q]
    apply sigOf_congr
    intro j hj
    rw [show sB6+j = colB6+(39*2^16+31*2^11+j) by simp only [sB6,colB6]; ring,
      held _ (by simp only [stride6]; omega)]
  simp only [storedLeft,left,phys,sig]

theorem heldRight {M : Mem} {q : Stack} (held : HeapHolds M q) :
    rightOf nD (fun m r => rd M (treeColB6+m*treeStride6+r)) (sigOf (rd M) sLB6) =
      ⟨WitnessSending.encode (.leaf (blocksOf q)),[],Node.Asm.σlOfS q⟩ := by
  have sig : sigOf (rd M) sLB6 = Node.Asm.σlOfS q := by
    rw [← sigLeaf6_eq q]
    apply sigOf_congr
    intro j hj
    rw [show sLB6+j = colB6+(39*2^16+31*2^11+597+j) by simp only [sLB6,colB6]; ring,
      held _ (by simp only [stride6]; omega)]
  rw [rightOf,heldLeaf held,sig]

end Multiproof.SmallCaps

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X
open Lvm.Replay

theorem layeredOut_held (I : Array Word) (s : St) (inv : Inv s.M)
    (room : mem6 ≤ s.M.size) {q : Stack} (held : HeapHolds s.M q)
    (x : Hdr) (header : HdrTape I x) :
    (semXIR I layeredOut s).o.toList =
      s.o.toList ++ witWords (witOf6 x q (childFromPhysical (Node.Asm.trOfS q) (Node.Asm.σOfS q))
        (Node.Asm.σlOfS q)) := by
  obtain ⟨hb,hn,hh,hc⟩ := header
  obtain ⟨r1,f1,o1⟩ := readAt_sem I s inv rB6 6 (by decide) (by decide) (by decide) (by decide)
  have i1 := inv_sem I (P := readAt rB6 6) (by simp [readAt, WF, Prim.dst, rA, rB6]) inv
  let s1 := semXIR I (readAt rB6 6) s
  have h1 : HeapHolds s1.M q := fun j hj =>
    (f1 _ (by simp only [regs,colB6]; omega)).trans (held j hj)
  have room1 : canonicalBase+streamWords ≤ s1.M.size := by
    dsimp only [s1]
    rw [size_sem]
    exact (show canonicalBase+streamWords ≤ mem6 by decide).trans room
  -- M-hr (F-p2's fix): `semXIR_seq`/`semXIR_ite` as hypotheses, so that simp rewrites by proof terms instead of by unfolding `semXIR`.
  have sq : ∀ p q (t : St), semXIR I (.seq p q) t = semXIR I q (semXIR I p t) := fun p q t => semXIR_seq I p q t
  have si : ∀ c p q (t : St), semXIR I (.ite c p q) t = if rd t.M c = 0 then semXIR I q t else semXIR I p t :=
    fun c p q t => semXIR_ite I c p q t
  simp only [layeredOut, sq, si]
  change (if rd s1.M rB6 = 0 then semXIR I (leafOutIR nD treeColB6 treeStride6) s1
    else semXIR I layeredNodeOut s1).o.toList = _
  by_cases b : x.b = 0
  · have zero : rd s1.M rB6 = 0 := by rw [show rd s1.M rB6 = _ from r1,hb,b]; rfl
    rw [if_pos zero,(leafOutIR_sem I s1 i1 (by decide) (by decide)).1,o1,heldLeaf h1,witOf6,if_pos b]
  · have nz : rd s1.M rB6 ≠ 0 := by
      rw [show rd s1.M rB6 = _ from r1,hb]
      intro h
      have z := congrArg BitVec.toNat h
      rw [toNat_toWord (UInt64.toNat_lt x.b)] at z
      exact b (UInt64.toNat_inj.mp z)
    rw [if_neg nz,layeredNodeOut_sem I s1 i1 room1 x.c' x.h x.n.toNat hc hh hn (UInt64.toNat_lt _),
      o1,nodeOutputSpec,heldLeft h1,heldRight h1,witOf6,if_neg b]

end Multiproof.SmallCaps
