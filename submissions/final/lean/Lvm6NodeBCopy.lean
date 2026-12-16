-- Per-copy facts of a good shape-B `GF(2^32)` stack (`A3b`, `M = 21` / `M_32 = 22`):
-- `view_sOfB`, `childB0_view` (Copy 0 `P17` `childFromPhysical`), and `childB1_view` (Copy 1 `Pure-Leaf_16` `childLeaf`).
import Lvm6NodeBGood
import Lvm6NodeFinal
import Lvm6XBOut
import Lvm6LeafAsm

set_option autoImplicit false

namespace Lvm6.NodeB

open RecursionFast Lvm LeanVM.Protocol LeanVM.Parameters Lvm6.Ty Lvm6.Tower32
open Multiproof.SmallCaps
open LeanVM.Protocol.KeccakGkr (inState lane_eq lane_inState)
open Lvm6.Q (PE6 contrib6 bodyTo decode6)
open Lvm6.X (piece6 pieces6 readTrace6 leftOf6 sigOf)

theorem elim_congr {o : Option ℕ} {f g : ℕ → K} (h : ∀ i, o = some i → f i = g i) : o.elim 0 f = o.elim 0 g := by
  cases o with
  | none => rfl
  | some i => exact h i rfl

theorem viewB_congr {t : ℕ} (ht : t < 2) {s₁ s₂ : Stack} (hget : ∀ i < 2 ^ 21, s₁ i = s₂ i) :
    viewB t s₁ = viewB t s₂ := by
  funext w
  by_cases hsp : 2 ^ 21 ≤ w ∧ w < 2 ^ 21 + 200 * 2 ^ 12
  · unfold viewB
    rw [ite_eq_left hsp, ite_eq_left hsp]
    dsimp only
    split_ifs with hm ht0
    · have hmod : (w - 2 ^ 21) % 2 ^ 12 < 2 ^ 12 := Nat.mod_lt _ (by norm_num)
      have hdiv : (w - 2 ^ 21) / 2 ^ 12 % 25 < 25 := Nat.mod_lt _ (by norm_num)
      exact hget _ (by omega)
    · refine congrArg (fun st => KeccakGkr.laneWord (KeccakGkr.roundsFrom 0 (3 * ((w - 2 ^ 21) / 2 ^ 12 / 25)) st)
          ((w - 2 ^ 21) / 2 ^ 12 % 25)) (Vector.ext fun l hl ↦ ?_)
      rw [← lane_eq _ hl, ← lane_eq _ hl, lane_inState _ _ _ _ hl, lane_inState _ _ _ _ hl]
      have hmod : (w - 2 ^ 21) % 2 ^ 12 < 2 ^ 12 := Nat.mod_lt _ (by norm_num)
      unfold SPB.spOfB
      rw [hget _ (by omega)]
    · rfl
  · rw [viewB_eq_vB_add_wViewB t _ hsp, viewB_eq_vB_add_wViewB t _ hsp]
    refine congrArg₂ (· + ·) ?_ ?_
    · exact elim_congr fun i hv ↦ hget i (vB_lt ht hv)
    · unfold wViewB
      split_ifs with h
      · refine elim_congr fun j _ ↦ ?_
        unfold wBit
        have hlt : 31 * 2 ^ 16 + (w - 3 * 2 ^ 20) % 2 ^ 16 < 2 ^ 21 := by
          have := Nat.mod_lt (w - 3 * 2 ^ 20) (show 0 < 2 ^ 16 by norm_num)
          omega
        rw [hget _ hlt]
      · rfl

theorem view_sOfB {t : ℕ} (ht : t < 2) (q32 : Stack) :
    viewB t (PhB.sOfB (PhB.toPairBS q32)) = viewB t (unpackStack32 q32) :=
  viewB_congr ht fun i hi ↦ colOf_getD (unpackStack32 q32) hi

/-- **Copy 0 (`P17`) child of a `GF(2^32)` shape-B stack is `childFromPhysical` of Copy 0's view.** -/
theorem childB0_view (q32 : Stack) :
    XB.childB0 q32 =
      childFromPhysical (Lvm6.Node.Asm.trOfS (viewB 0 (unpackStack32 q32)))
        (Lvm6.Node.Asm.σOfS (viewB 0 (unpackStack32 q32))) := by
  set q := unpackStack32 q32
  rw [← storedLeft_stack (viewB 0 q)]
  have hw : ∀ j < 2 ^ 16, Lvm6.X.stW q (23 * XB.halfStrideB + j) = Lvm6.Cert.Ws (viewB 0 q) j := by
    intro j hj
    unfold Lvm6.Cert.Ws Lvm6.X.stW
    have e2 : 23 * XB.halfStrideB + j = stB 0 j := by
      simp [stB, SPB.streamSlotB, XB.halfStrideB]; ring
    rw [e2, ← viewB_rec 0 q hj]
  have hs : Lvm6.X.sigOf (Lvm6.X.stW q) (23 * XB.halfStrideB + 31 * 2 ^ 11) =
      Lvm6.Node.Asm.σOfS (viewB 0 q) := by
    rw [← Lvm6.Cert.sigOf_child (viewB 0 q)]
    refine Lvm6.X.sigOf_congr fun j hj ↦ ?_
    have e := hw (31 * 2 ^ 11 + j) (by omega)
    rw [← Nat.add_assoc] at e
    simpa only [Lvm6.Cert.Ws, Lvm6.X.stW, Nat.add_assoc] using e
  have hraw : Lvm6.X.readTrace6 Lvm6.X.lensD (fun j ↦ Lvm6.X.stW q (23 * XB.halfStrideB + physicalWord j)) =
      Lvm6.X.readTrace6 Lvm6.X.lensD (fun j ↦ Lvm6.Cert.Ws (viewB 0 q) (physicalWord j)) := by
    refine Lvm6.X.readTrace6_congr Lvm6.X.lensD fun j hj ↦ hw _ ?_
    exact physicalWord_bounds (size := 2 ^ 16) (j := j) (by decide) (by rw [Lvm6.X.lanesD] at hj; omega)
  have hphys : Lvm6.X.readTrace6 physicalLens (fun j ↦ Lvm6.X.stW q (23 * XB.halfStrideB + j)) =
      Lvm6.X.readTrace6 physicalLens (Lvm6.Cert.Ws (viewB 0 q)) := by
    refine Lvm6.X.readTrace6_congr physicalLens fun j hj ↦ hw _ ?_
    rw [physicalLens_size] at hj; omega
  unfold XB.childB0 storedLeft
  simp only [q, hraw, hphys, hs]

/-! ## Copy 1 (`Pure-Leaf_16`) reader equivalence (`childB1_view`) -/

private def entOkLeaf (e : PE6) : Bool :=
  e.len % 8 == 0 && match e.k with
  | .fs _ _ => !(e.len == 64) && !(decide (e.len ∈ XB.leafLsLeaf))
  | .leaf => decide (e.len ∈ XB.leafLsLeaf) && !(e.len == 64)
  | .node .. => e.len == 64
  | _ => false

private def entOkLeafF (e : PE6) : Bool :=
  Nat.beq (e.len % 8) 0 && match e.k with
  | .fs _ _ => !(Nat.beq e.len 64) && !(Nat.beq e.len 512 || Nat.beq e.len 1024)
  | .leaf => (Nat.beq e.len 512 || Nat.beq e.len 1024) && !(Nat.beq e.len 64)
  | .node .. => Nat.beq e.len 64
  | _ => false

private theorem entOkLeaf_eq_F (e : PE6) : entOkLeaf e = entOkLeafF e := by
  have hm : ∀ n : ℕ, decide (n ∈ XB.leafLsLeaf) = (Nat.beq n 512 || Nat.beq n 1024) := fun n ↦ by
    rw [Bool.eq_iff_iff]
    simp [XB.leafLsLeaf, Nat.beq_eq]
  rcases e with ⟨k, len⟩
  cases k <;> simp only [entOkLeaf, entOkLeafF, hm, Lvm6.Memo.beq_nat]

private theorem entOk_PL : (Lvm6.Q.PL.drop 2).all entOkLeaf = true := by
  rw [show entOkLeaf = entOkLeafF from funext entOkLeaf_eq_F]
  decide +kernel

private theorem PL_cons : Lvm6.Q.PL = ⟨.q0, 7⟩ :: ⟨.fs 0 0, Lvm6.seedLen P17L⟩ :: Lvm6.Q.PL.drop 2 := rfl

private theorem PL_lens : Lvm6.Q.PL.map PE6.len = 7 :: XB.lensLeaf := by
  unfold XB.lensLeaf
  rw [PL_cons]
  rfl

private theorem contrib6_eq_piece6_leaf {tr : Trace} {i : ℕ} {p : PE6} {e : ByteArray × RecursionFast.Digest}
    (hp : entOkLeaf p = true) (he : tr.getD i Lvm.Replay.dflt = e) (hs : e.1.data.toList.length = p.len) :
    contrib6 tr i p = piece6 XB.leafLsLeaf (Lvm.Replay.aOf tr (i - 1)) e := by
  have hq : Lvm.Replay.bl (Lvm.Replay.qOf tr i) = e.1.data.toList := by rw [Lvm.Replay.qOf, he]; rfl
  obtain ⟨k, len⟩ := p
  simp only at hs
  subst hs
  cases k with
  | q0 => simp [entOkLeaf] at hp
  | seed => simp [entOkLeaf] at hp
  | fs st g =>
    simp [entOkLeaf] at hp
    simp [contrib6, piece6, hq, hp]
  | leaf =>
    simp [entOkLeaf] at hp
    simp [contrib6, piece6, hq, hp]
  | node pd sh h lvl cap =>
    simp [entOkLeaf] at hp
    simp [contrib6, piece6, hq, hp]

private theorem bodyTo_walk_leaf (W : ℕ → RecursionFast.Word) (tr : Trace) :
    ∀ (Q : List PE6) (u k : ℕ) (prev : RecursionFast.Digest), (∀ p ∈ Q, entOkLeaf p = true) →
    (∀ j, tr.getD (k + 1 + j) Lvm.Replay.dflt =
      ((Lvm.X.walk u (Q.map PE6.len)).map fun x => Lvm.X.entAt W x.1 x.2).getD j Lvm.Replay.dflt) →
    Lvm.Replay.aOf tr k = prev →
    (List.range Q.length).flatMap (fun j => contrib6 tr (k + 1 + j) (Q.getD j default)) =
      pieces6 XB.leafLsLeaf prev ((Lvm.X.walk u (Q.map PE6.len)).map fun x => Lvm.X.entAt W x.1 x.2)
  | [], _, _, _, _, _, _ => rfl
  | p :: Q, u, k, prev, hQ, htr, hprev => by
    have hp := hQ p (by simp)
    have h8 : p.len % 8 = 0 := by
      simp only [entOkLeaf, Bool.and_eq_true, beq_iff_eq] at hp; exact hp.1
    have h0 := htr 0
    simp only [List.map_cons, Lvm.X.walk, List.getD_cons_zero, Nat.add_zero] at h0
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    simp only [List.map_cons, Lvm.X.walk, pieces6]
    congr 1
    · rw [List.getD_cons_zero, Nat.add_zero,
        contrib6_eq_piece6_leaf hp h0 (Lvm6.Cert.size_entAt W u h8),
        show k + 1 - 1 = k by omega, hprev]
    · have ih := bodyTo_walk_leaf W tr Q (u + 5 + p.len / 8) (k + 1) (Lvm.X.entAt W u p.len).2
        (fun p' hp' => hQ p' (by simp [hp'])) (fun j => by
          have := htr (j + 1)
          simp only [List.map_cons, Lvm.X.walk, List.getD_cons_succ] at this
          rw [show k + 1 + 1 + j = k + 1 + (j + 1) by omega]
          exact this)
        (by rw [Lvm.Replay.aOf, h0])
      rw [← ih]
      congr 1
      funext j
      simp only [List.getD_cons_succ, Nat.succ_eq_add_one]
      rw [show k + 1 + (j + 1) = k + 1 + 1 + j by omega]

private theorem reassemble6_walk_leaf (W : ℕ → RecursionFast.Word) {p0 p1 : PE6} {Q : List PE6}
    (h0 : p0.k = .q0) {st g : ℕ} (h1 : p1.k = .fs st g) (hQ : ∀ p ∈ Q, entOkLeaf p = true)
    (e0 e1 : ByteArray × RecursionFast.Digest) (u : ℕ) :
    Lvm6.Q.reassemble6 (p0 :: p1 :: Q)
        (e0 :: e1 :: (Lvm.X.walk u (Q.map PE6.len)).map fun x => Lvm.X.entAt W x.1 x.2) =
      Lvm6.X.reassemble6 XB.leafLsLeaf
        (e0 :: e1 :: (Lvm.X.walk u (Q.map PE6.len)).map fun x => Lvm.X.entAt W x.1 x.2) := by
  have hb := bodyTo_walk_leaf W (e0 :: e1 :: (Lvm.X.walk u (Q.map PE6.len)).map fun x => Lvm.X.entAt W x.1 x.2)
    Q u 1 e1.2 hQ (fun j => by rw [show 1 + 1 + j = j + 1 + 1 by omega]; rfl) rfl
  have c0 : contrib6 (e0 :: e1 :: (Lvm.X.walk u (Q.map PE6.len)).map fun x => Lvm.X.entAt W x.1 x.2) 0 p0 = [] := by
    simp only [contrib6, h0]
  have c1 : contrib6 (e0 :: e1 :: (Lvm.X.walk u (Q.map PE6.len)).map fun x => Lvm.X.entAt W x.1 x.2) 1 p1 =
      e1.1.data.toList.drop 32 := by
    simp only [contrib6, h1]
    rfl
  rw [Lvm6.Q.reassemble6, Lvm6.Cert.bodyTo_cons2, c0, c1, hb]
  rfl

private theorem reassemble6_PL (W : ℕ → RecursionFast.Word) :
    Lvm6.Q.reassemble6 Lvm6.Q.PL (readTrace6 XB.lensLeaf W) =
      Lvm6.X.reassemble6 XB.leafLsLeaf (readTrace6 XB.lensLeaf W) := by
  have hL : XB.lensLeaf = Lvm6.seedLen P17L :: (Lvm6.Q.PL.drop 2).map PE6.len := by
    have h := PL_lens
    rw [PL_cons] at h
    simp only [List.map_cons, List.cons.injEq, true_and] at h
    exact h.symm
  rw [readTrace6, hL]
  refine (congrArg (fun p => Lvm6.Q.reassemble6 p _) PL_cons).trans ?_
  exact reassemble6_walk_leaf W rfl rfl (List.all_eq_true.mp entOk_PL) (Lvm.X.q0Ent W)
    (Lvm.X.entAt W 6 (Lvm6.seedLen P17L)) (6 + 5 + Lvm6.seedLen P17L / 8)

/-- **Copy 1 (`Pure-Leaf_16`) child of a `GF(2^32)` shape-B stack is `childLeaf` of Copy 1's view.** -/
theorem childB1_view (q32 : Stack) :
    XB.childB1 q32 = Lvm6.Leaf.Asm.childLeaf (viewB 1 (unpackStack32 q32)) := by
  set q := unpackStack32 q32
  set q1 := viewB 1 q
  have hw : ∀ j < 2 ^ 16, Lvm6.X.stW q (24 * XB.halfStrideB + j) = Lvm6.Cert.Ws q1 j := by
    intro j hj
    unfold Lvm6.Cert.Ws Lvm6.X.stW
    have e2 : 24 * XB.halfStrideB + j = stB 1 j := by
      simp [stB, SPB.streamSlotB, XB.halfStrideB]; ring
    rw [e2, ← viewB_rec 1 q hj]
  have htr : Lvm6.Leaf.Asm.trOfSL q1 =
      readTrace6 XB.lensLeaf (fun u ↦ Lvm6.X.stW q (24 * XB.halfStrideB + u)) := by
    rw [Lvm6.Leaf.Asm.trOfSL, Lvm6.Cert.wsS_eq q1]
    have hdec : decode6 Lvm6.Q.PL ((List.range Lvm6.Cert.nL).map (Lvm6.Cert.Ws q1)) =
        readTrace6 XB.lensLeaf (Lvm6.Cert.Ws q1) := by
      apply Lvm6.Cert.decode6_readTrace _ PL_lens (fun len h ↦ (XB.lensLeafOK len h).1)
      have h := XB.lanesLeaf
      simp only [Lvm.X.lanesOf] at h
      rw [h]; norm_num
    rw [hdec]
    refine Lvm6.X.readTrace6_congr XB.lensLeaf fun j hj ↦ (hw j ?_).symm
    rw [XB.lanesLeaf] at hj; omega
  have hsig : sigOf (Lvm6.X.stW q) (24 * XB.halfStrideB + 35 * 2 ^ 10) = Lvm6.Leaf.Asm.σOfSL q1 := by
    rw [Lvm6.Leaf.Asm.σOfSL]
    refine Lvm6.Cert.sigOf_eq_sigAt' fun t ht ↦ ?_
    unfold Lvm6.Leaf.Asm.sigVL
    rw [show Lvm6.Node.Dep.sgC + t - Lvm6.Node.Dep.sgC = t by omega, Lvm6.Cert.stW_bridge q1,
      ← hw (35 * 2 ^ 10 + t) (by omega), Nat.add_assoc]
  unfold XB.childB1 leftOf6 Lvm6.Leaf.Asm.childLeaf
  simp only [q, htr, hsig]
  rw [← reassemble6_PL]

end Lvm6.NodeB
