import UnifiedBridge
import SparsePack006
import Lvm6Inner4XDesc

namespace Packed674.Unified
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open RecursionFast Lvm Lvm.X Lvm.FS Lvm.T Lvm.Nb Lvm6 Lvm6.FD Lvm6.X Lvm6.Whir
  Lvm6.Inner4Ary Lvm6.Inner4Ary.Link4 Lvm6.Inner4Ary.Phases
  Lvm6.Inner4Ary.Ty2 Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Rel
  Lvm6.Inner4Ary.Whir4Ext Lvm6.Inner4Ary.Node Lvm6.Inner4Ary.Out
  Lvm6.Inner4Ary.XSpec Lvm6.Inner4Ary.XFront
open LeanVM.Parameters LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Q (decode6)
open Lvm6.BipBridge (notStateHit_of_notFullBad)
open scoped ENNReal

private theorem z2Of4_0_t (lyL lyP : Lvm.Typed.Lay) (x : Hdr4) (q : Lvm6.Stack) :
    z2Of4 lyL lyP true x q 0 =
      zViewOf4 (tiPure4Of lyL lyP) (pwCopy0 true x.c' x.vk (accWordsOf4 x) (Lvm6.QD.pubBase (tiPure4Of lyL lyP))) q := rfl

private theorem z2Of4_1_d (lyL lyP : Lvm.Typed.Lay) (isB2 : Bool) (x : Hdr4) (q : Lvm6.Stack) :
    z2Of4 lyL lyP isB2 x q 1 =
      zViewOf4 (tiLeaf4At 1 lyL) (pwCopy1 x.h x.vk (Lvm6.QD.pubBase (tiLeaf4At 1 lyL))) q := rfl

private theorem guardGate4_eq_d (hKs : ksRegAffInner4B = true) :
    guardGate4 FInner4Concrete = guardGate4 (FInner4 fLeaf4Concrete fPure4Concrete) := by
  funext π acc; simp [guardGate4, FInner4Concrete, hKs]

def childrenOf (x : Hdr4) (q : Stack) : Children :=
  let t0 := decode6 planPure4_t7 (wsOfQ4 0 q)
  let t1 := decode6 planLeaf4_t8 (wsOfQ4 1 q)
  ⟨x.c', x.h, ⟨reassemble4 planPure4_t7 t0, t0, sigOfQ4 0 q⟩,
    ⟨reassemble4 planLeaf4_t8 t1, t1, sigOfQ4 1 q⟩⟩

def witnessOf (x : Hdr4) (q : Stack) : Witness :=
  ⟨childrenOf x (region 21 false q), blocksOfAt 17 (region 21 true q)⟩

theorem children_valid (S : Submission) (vk : Digest) (x : Hdr4) (q : Stack)
    (hMono : ∀ c p, VInner4Acc vk c p = true → S.acc vk c p = true)
    (hGuard : guardInner4All = true) (hKs : ksRegAffInner4B = true)
    (hxVk : x.vk = vk) (hxAccLen : x.accIn.1.length = 44) (ok : nodeOK x q) :
    (childrenOf x q).valid S vk := by
  obtain ⟨hS,hT⟩ := ok
  obtain ⟨hW0', hW1', hPhi⟩ := hT
  simp only [qCopy0, layCopy0, ↓reduceIte] at hW0'
  rw [z2Of4_0_t] at hW0'
  rw [z2Of4_1_d] at hW1'
  have htiP : tiPure4Of layLeaf4 layPure4 = tiPure4 := rfl
  rw [htiP] at hW0'
  have hpw0_1 : pwCopy0 true x.c' x.vk (accWordsOf4 x) (Lvm6.QD.pubBase tiPure4)
      (Lvm6.QD.pubBase tiPure4 + 1) = 1 := by unfold pwCopy0; rw [ite_eq_left rfl]
  have hpw0_C : ∀ l < 4, pwCopy0 true x.c' x.vk (accWordsOf4 x) (Lvm6.QD.pubBase tiPure4)
      (Lvm6.QD.pubBase tiPure4 + 7 + l) = digWordK x.c' l := fun l hl => by
    unfold pwCopy0; rw [ite_eq_right (by omega), ite_eq_left (by omega),
      show Lvm6.QD.pubBase tiPure4 + 7 + l - (Lvm6.QD.pubBase tiPure4 + 7) = l by omega]
  have hpw0_V : ∀ l < 4, pwCopy0 true x.c' x.vk (accWordsOf4 x) (Lvm6.QD.pubBase tiPure4)
      (Lvm6.QD.pubBase tiPure4 + 11 + l) = digWordK vk l := fun l hl => by
    unfold pwCopy0; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      show Lvm6.QD.pubBase tiPure4 + 11 + l - (Lvm6.QD.pubBase tiPure4 + 11) = l by omega, hxVk]
  have hpw0_Acc : ∀ j < 90, pwCopy0 true x.c' x.vk (accWordsOf4 x) (Lvm6.QD.pubBase tiPure4)
      (Lvm6.QD.pubBase tiPure4 + 15 + j) =
      (((List.range 44).flatMap fun i => e2WordsFK (x.accIn.1.getD i 0)) ++ e2WordsFK x.accIn.2).getD j 0 := fun j hj => by
    unfold pwCopy0; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by simp; omega),
      show Lvm6.QD.pubBase tiPure4 + 15 + j - (Lvm6.QD.pubBase tiPure4 + 15) = j by omega]; rfl
  have hCh0 := pure4_childOk_of_wiring_explicit hGuard hKs hxAccLen hPhi hS hpw0_1 hpw0_C hpw0_V hpw0_Acc hW0'
  have hpw1_1 : pwCopy1 x.h x.vk (Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4))
      (Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4) + 1) = 1 := by unfold pwCopy1; rw [ite_eq_left rfl]
  have hpw1_C : ∀ l < 4, pwCopy1 x.h x.vk (Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4))
      (Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4) + 7 + l) = digWordK x.h l := fun l hl => by
    unfold pwCopy1; rw [ite_eq_right (by omega), ite_eq_left (by omega),
      show Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4) + 7 + l - (Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4) + 7) = l by omega]
  have hpw1_V : ∀ l < 4, pwCopy1 x.h x.vk (Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4))
      (Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4) + 11 + l) = digWordK vk l := fun l hl => by
    unfold pwCopy1; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      show Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4) + 11 + l - (Lvm6.QD.pubBase (tiLeaf4At 1 layLeaf4) + 11) = l by omega, hxVk]
  have hCh1 := leaf4_childOk_of_wiring_explicit (copy := 1) (isB2 := true) (Or.inr rfl) hGuard hS
    (fun hc => by omega) hpw1_1 hpw1_C hpw1_V hW1'

  rw [← guardGate4_eq_d hKs] at hCh0 hCh1
  exact ⟨hMono _ _ (accWith_VInner4Fast_of_childOk4 hCh0),
    hMono _ _ (accWith_VInner4Fast_of_childOk4 hCh1)⟩

theorem witness_good (S : Submission) (h : Header) (x y : Hdr4) (q : Stack)
    (hMono : ∀ c p, VInner4Acc h.vk c p = true → S.acc h.vk c p = true)
    (hGuard : guardInner4All = true) (hKs : ksRegAffInner4B = true)
    (hxVk : x.vk = h.vk) (hxAccLen : x.accIn.1.length = 44)
    (ha : h.A = nodeStmt x.c' x.h) (hb : h.B = leafStmt y.h (2^17))
    (ok : jointOK x y q) : Good S h (witnessOf x q) := by
  have hr := Lvm6.K.treeOkG_sound (k := 17) (q := region 21 true q) (h := y.h) ok.1
  have hn : (blocksOfAt 17 (region 21 true q)).length = 2^17 := by simp [blocksOfAt]
  unfold Good witnessOf
  dsimp only
  refine ⟨ha,children_valid S h.vk x _ hMono hGuard hKs hxVk hxAccLen ok.2,hn,?_⟩
  rw [hr,hn]
  exact hb

end Packed674.Unified
