-- R15 H19 port of CryptoOps #140 G3C24Out.
import R15Tree
import Lvm6XExt
import R15NodeOut

set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 800000

namespace Lvm6.X

open RecursionFast Lvm Lvm.X Lvm.FS Lvm.T
open Lvm6.Node.R14 (recOff24)

attribute [local irreducible] Cert.lens24

def outIR24 : XIR := outIRG nodeOutIR24

theorem nodeWit24_frame (c' L : Digest) (M M' : Mem) (hf : ∀ x, regs ≤ x → rd M' x = rd M x) :
    nodeWit6 Cert.lens24 Cert.leafLs24 c' L nD (fun m r => rd M' (colB6 + m * stride6 + r)) (rd M') tB24 sB24 sLB24 =
      nodeWit6 Cert.lens24 Cert.leafLs24 c' L nD (fun m r => rd M (colB6 + m * stride6 + r)) (rd M) tB24 sB24 sLB24 := by
  have hq : (fun m r => rd M' (colB6 + m * stride6 + r)) = (fun m r => rd M (colB6 + m * stride6 + r)) :=
    funext fun m => funext fun r => hf (colB6 + m * stride6 + r) (by simp only [regs, colB6] <;> omega)
  have hl : leftOf6 Cert.lens24 Cert.leafLs24 (rd M') tB24 sB24 = leftOf6 Cert.lens24 Cert.leafLs24 (rd M) tB24 sB24 :=
    leftOf6_congr (fun u _ => hf (tB24 + u) (by simp only [regs, tB24, colB6, stride6] <;> omega))
      (fun j _ => hf (sB24 + j) (by simp only [regs, sB24, tB24, colB6, stride6, QD.sB] <;> omega))
  have hσ : sigOf (rd M') sLB24 = sigOf (rd M) sLB24 :=
    sigOf_congr fun j _ => hf (sLB24 + j) (by simp only [regs, sLB24, sB24, tB24, colB6, stride6, QD.sB] <;> omega)
  simp only [nodeWit6, hq, hl, hσ]

/-- **The output stage**: by header word `b`, the leaf witness or the node witness of the heap's columns. -/
theorem outIR24_sem (I : Array Word) (s : St) (hM : Inv s.M) {b : ℕ} (hb : I.getD 6 0 = toWord b)
    (hb64 : b < 2 ^ 64) (c' h : Digest) (n : ℕ)
    (hc : (List.range 4).map (fun j => I.getD (12 + j) 0) = packBytes c'.toList)
    (hh : ∀ i < 4, I.getD (8 + i) 0 = (packBytes h.toList).getD i 0) (hn : I.getD 7 0 = toWord n)
    (hn64 : n < 2 ^ 64) :
    (semXIR I outIR24 s).o.toList = s.o.toList ++ witWords (if b = 0 then
      .leaf (xs6 nD fun m r => rd s.M (colB6 + m * stride6 + r)) else nodeWit6 Cert.lens24 Cert.leafLs24 c' (leafStmt h n) nD
        (fun m r => rd s.M (colB6 + m * stride6 + r)) (rd s.M) tB24 sB24 sLB24) := by
  rw [outIR24]
  exact outIRG_sem (wn := fun M => nodeWit6 Cert.lens24 Cert.leafLs24 c' (leafStmt h n) nD
    (fun m r => rd M (colB6 + m * stride6 + r)) (rd M) tB24 sB24 sLB24) I
    (fun s hM => (nodeOutIR24_sem I s hM c' h n hc hh hn hn64).1) (nodeWit24_frame c' (leafStmt h n)) s hM hb hb64

-- Exactly 28 physical columns. The output reads no other heap data.
def HeapHoldsH (M : Mem) (p : Stack) : Prop := ∀ w < 28 * 131072, rd M (colB6 + w) = stW p w

theorem out_witOf24 {M : Mem} {q : Stack} (hH : HeapHoldsH M q) (x : Hdr) :
    (if x.b.toNat = 0 then .leaf (xs6 nD fun m r => rd M (colB6 + m * stride6 + r)) else nodeWit6 Cert.lens24 Cert.leafLs24
      x.c' (leafStmt x.h x.n.toNat) nD (fun m r => rd M (colB6 + m * stride6 + r)) (rd M) tB24 sB24 sLB24) =
      witOf6 x q (Cert.signedChild24 (H19.logical q)) (Cert.leafSig24 (H19.logical q)) := by
  have hx : xs6 nD (fun m r => rd M (colB6 + m * stride6 + r)) = blocksOf q := by
    rw [← xs6_blocksOf q, show nD = 2 ^ 17 from rfl]
    refine xs6_congr fun m hm i hi => ?_
    rw [Nat.add_assoc, hH _ (by simp only [stride6]; omega), stW]
    congr 3
    simp only [stride6]; ring
  have hb : (x.b.toNat = 0) ↔ x.b = 0 := by
    constructor
    · intro h; exact UInt64.toNat_inj.mp (by simpa using h)
    · intro h; simp [h]
  by_cases h0 : x.b = 0
  · rw [ite_eq_left (hb.mpr h0), witOf6, ite_eq_left h0, hx]
  · rw [ite_eq_right (fun h => h0 (hb.mp h)), witOf6, ite_eq_right h0, nodeWit6, rightOf, hx]
    have hl : leftOf6 Cert.lens24 Cert.leafLs24 (rd M) tB24 sB24 = Cert.signedChild24 (H19.logical q) := by
      rw [Cert.signedChild24_eq]
      refine leftOf6_congr (fun u hu => ?_) (fun j hj => ?_)
      ·
        change u < 6 + lanesOf Cert.lens24 at hu
        have hu' : u < 131072 := hu.trans_le Cert.laneLimit24
        rw [show tB24 + u = colB6 + (9*131072 + u) by unfold tB24 colB6; omega,
          hH _ (by omega), stW, stW, Nat.add_comm recOff24]
        exact congrArg (fun k ↦ (LeanVM.Parameters.K.lane k).toBitVec) (H19.trace_word q u hu').symm
      · rw [show sB24 + j = colB6 + (15*131072 + j) by unfold sB24 colB6; omega,
          hH _ (by omega), stW, stW, Nat.add_assoc recOff24, Nat.add_comm recOff24]
        exact congrArg (fun k ↦ (LeanVM.Parameters.K.lane k).toBitVec) (H19.signature_word q j (by omega)).symm
    have hσ : sigOf (rd M) sLB24 = Cert.leafSig24 (H19.logical q) := by
      rw [Cert.leafSig24_eq]
      apply sigOf_congr
      intro j hj
      rw [show sLB24 + j = colB6 + (15*131072 + (597 + j)) by unfold sLB24 sB24 colB6; omega,
        hH _ (by omega), stW, stW, Nat.add_assoc, Nat.add_assoc recOff24, Nat.add_comm recOff24]
      exact congrArg (fun k ↦ (LeanVM.Parameters.K.lane k).toBitVec) (H19.signature_word q (597+j) (by omega)).symm
    rw [hl, hσ]

theorem outputLens24 : Cert.lens24.length < 2 ^ 32 ∧
    segLen false (pSeg6 Cert.leafLs24 Cert.lens24) < 2 ^ 32 := by
  exact Cert.streamChecks24.2.2.2

theorem h19_walk_mem : ∀ (u : ℕ) (l : List ℕ), ∀ x ∈ walk u l, x.2 ∈ l
  | _, [], _, hx => by cases hx
  | u, len :: r, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (h19_walk_mem _ r x hx)

theorem childFits24 (q : Stack) : (Cert.signedChild24 q).Fits := by
  rw [Cert.signedChild24_eq]
  unfold leftOf6 Signed.Fits
  refine ⟨?_, ?_, ?_, (stW q _).isLt, by simp [sigOf], by simp [sigOf]⟩
  · show (reassemble6 Cert.leafLs24 (readTrace6 Cert.lens24 fun u => stW q (recOff24 + u))).data.size < 2 ^ 64
    rw [← Array.length_toList, reassemble6_words _ _ _ Cert.lens24_aligned, wordsBytes_length, segOut_length]
    have := outputLens24.2
    omega
  · simp only [readTrace6, List.length_cons, List.length_map, length_walk]
    have := outputLens24.1
    omega
  · intro e he
    simp only [readTrace6, List.mem_cons, List.mem_map] at he
    rcases he with rfl | ⟨x, hx, rfl⟩
    · simp only [q0Ent, bArr_size, List.length_drop, wordBytes, enc64_length]
      norm_num
    · have hl := List.all_eq_true.mp leftSeg24_facts.2.2 _ (h19_walk_mem _ _ x hx)
      simp only [decide_eq_true_eq] at hl
      simp only [entAt, bArr_size, wordsBytes_length, length_wsAt]
      omega

theorem fits_witOf24 (x : Hdr) (q : Stack) :
    (witOf6 x q (Cert.signedChild24 q) (Cert.leafSig24 q)).Fits := by
  have hlen : (blocksOf q).length = 2 ^ 17 := length_blocksOfAt 17 q
  unfold witOf6
  split_ifs
  · show (blocksOf q).length < 2 ^ 64
    rw [hlen]; norm_num
  · refine ⟨childFits24 q, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show (WitnessSending.encode (.leaf (blocksOf q))).size < 2 ^ 64
      rw [WitnessSending.size_encode_leaf, hlen]; norm_num
    · norm_num
    · intro e he; exact absurd he List.not_mem_nil
    · simp only [Cert.leafSig24_eq, sigOf]; exact BitVec.isLt _
    · simp only [Cert.leafSig24_eq, sigOf, List.length_map, List.length_range]
    · simp only [Cert.leafSig24_eq, sigOf, List.length_map, List.length_range]

#print axioms outIR24_sem
#print axioms out_witOf24
#print axioms childFits24
#print axioms fits_witOf24

end Lvm6.X
