import RecursionFast.Library.Tree
import Lvm6LeafBlock
import LvmKeccakRmfeLit
import LvmFrontMech
section
namespace Lvm6
open RecursionFast
structure HeapOk (xs : List Digest) (H : ℕ → Digest) : Prop where
  leaf : ∀ i (hi : i < xs.length), H (xs.length + i) = leafItem xs[i]
  node : ∀ i, 1 ≤ i → i < xs.length → H i = dataNode (H (2 * i)) (H (2 * i + 1))
abbrev d0 : Digest := Vector.replicate 32 0
theorem getD_dataLevel : ∀ (cs : List Digest) (j : ℕ), 2 * j + 1 < cs.length →
    (dataLevel cs).getD j d0 = dataNode (cs.getD (2 * j) d0) (cs.getD (2 * j + 1) d0)
  | a :: b :: t, 0, _ => by simp [dataLevel]
  | a :: b :: t, j + 1, h => by
    rw [dataLevel, List.getD_cons_succ,
      getD_dataLevel t j (by simp only [List.length_cons] at h; omega)]
    simp only [show 2 * (j + 1) = 2 * j + 1 + 1 by omega, List.getD_cons_succ]
  | [], _, h | [_], _, h => by simp at h
theorem heap_level {k : ℕ} {xs : List Digest} (hn : xs.length = 2 ^ k) {H : ℕ → Digest}
    (hH : HeapOk xs H) : ∀ e ≤ k,
      (dataLevel^[e] (xs.map leafItem)).length = 2 ^ (k - e) ∧
      ∀ j < 2 ^ (k - e), H (2 ^ (k - e) + j) = (dataLevel^[e] (xs.map leafItem)).getD j d0
  | 0, _ => by
    refine ⟨by simp [hn], fun j hj => ?_⟩
    rw [Nat.sub_zero, ← hn] at *
    rw [hH.leaf j hj]
    simp [List.getD_eq_getElem?_getD, hj]
  | e + 1, he => by
    obtain ⟨hl, hr⟩ := heap_level hn hH e (by omega)
    have hp : 2 ^ (k - e) = 2 * 2 ^ (k - (e + 1)) := by
      rw [← Nat.pow_succ']; congr 1; omega
    rw [Function.iterate_succ_apply']
    refine ⟨by rw [length_dataLevel, hl, hp]; omega, fun j hj => ?_⟩
    have hk : 2 ^ (k - e) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    rw [hH.node _ (by have := Nat.one_le_two_pow (n := k - (e + 1)); omega) (by omega),
      getD_dataLevel _ _ (by omega), ← hr _ (by omega), ← hr _ (by omega)]
    congr 2 <;> omega
theorem tree_sound {k : ℕ} {xs : List Digest} (hn : xs.length = 2 ^ k) {H : ℕ → Digest}
    (hH : HeapOk xs H) : H 1 = dataRoot xs := by
  obtain ⟨hl, hr⟩ := heap_level hn hH k (Nat.le_refl k)
  rw [Nat.sub_self, Nat.pow_zero] at hl hr
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hl
  have h1 := hr 0 Nat.one_pos
  rw [hx] at h1
  rw [dataRoot_eq, root_of_iterate dataNode k (by rw [← dataLevel_eq]; exact hx)]
  exact h1
end Lvm6
end
section
section ScopeLvm6LeafRows
namespace Lvm6
open RecursionFast RecursionFast.Keccak
def laneOf (a : State) (j : ℕ) : UInt64 := a.toArray.getD j 0
structure RowsOk (xs : List Digest) (In Out : ℕ → State) : Prop where
  perm : ∀ κ, 1 ≤ κ → κ < 2 * xs.length → Out κ = keccakF (In κ)
  node : ∀ k, 1 ≤ k → k < xs.length →
    In k = nodeLanes (laneOf (Out (2 * k))) (laneOf (Out (2 * k + 1)))
  leaf : ∀ i (hi : i < xs.length), In (xs.length + i) = itemLanes (dLane xs[i])
theorem nodeLanes_congr {l l' r r' : ℕ → UInt64} (hl : ∀ j < 4, l j = l' j)
    (hr : ∀ j < 4, r j = r' j) : nodeLanes l r = nodeLanes l' r' := by
  simp only [nodeLanes, hl 0 (by decide), hl 1 (by decide), hl 2 (by decide), hl 3 (by decide),
    hr 0 (by decide), hr 1 (by decide), hr 2 (by decide), hr 3 (by decide)]
theorem laneOf_eq (a : State) {j : ℕ} (hj : j < 4) : laneOf a j = dLane (outDigest a) j := by
  rw [dLane_outDigest _ hj, laneOf]
  simp [Array.getD_eq_getD_getElem?, show j < 25 by omega]
theorem heapOk_of_rows {xs : List Digest} {In Out : ℕ → State} (h : RowsOk xs In Out) :
    HeapOk xs (fun κ => outDigest (Out κ)) where
  leaf i hi := by
    rw [h.perm _ (by omega) (by omega), h.leaf i hi, ← leafItem_block]
  node k h1 h2 := by
    rw [h.perm _ h1 (by omega), h.node k h1 h2, dataNode_block]
    exact congrArg (fun s => outDigest (keccakF s))
      (nodeLanes_congr (fun j hj => laneOf_eq _ hj) (fun j hj => laneOf_eq _ hj))
theorem rows_sound {k : ℕ} {xs : List Digest} (hn : xs.length = 2 ^ k) {In Out : ℕ → State}
    (h : RowsOk xs In Out) : outDigest (Out 1) = dataRoot xs :=
  tree_sound hn (heapOk_of_rows h)
theorem rows_root {k : ℕ} {xs : List Digest} (hn : xs.length = 2 ^ k) {In Out : ℕ → State}
    (h : RowsOk xs In Out) {d : Digest} (hd : ∀ j < 4, laneOf (Out 1) j = dLane d j) :
    dataRoot xs = d := by
  rw [← rows_sound hn h]
  exact digest_ext_dLane fun j hj => by rw [← laneOf_eq _ hj, hd j hj]
end Lvm6
end ScopeLvm6LeafRows
section ScopeLvm6StmtTree
set_option autoImplicit false
namespace Lvm6
open RecursionFast RecursionFast.Keccak LeanVM.Parameters
abbrev Stack : Type := ℕ → K
variable (k : ℕ)
def slot (q : Stack) (r s : ℕ) : UInt64 := K.lane (q (r + 2 ^ (k + 1) * s))
def rowIn (q : Stack) (r : ℕ) : State :=
  if r < 2 ^ k then nodeLanes (fun m => slot k q r m) (fun m => slot k q r (4 + m))
  else itemLanes (fun m => slot k q r m)
def rowOut (q : Stack) (r m : ℕ) : UInt64 := laneOf (keccakF (rowIn k q r)) m
structure TreeOkAt (q : Stack) (h : Digest) : Prop where
  left : ∀ r, 1 ≤ r → r < 2 ^ k → ∀ m < 4, slot k q r m = rowOut k q (2 * r) m
  right : ∀ r < 2 ^ k, ∀ m < 4, slot k q r (4 + m) = rowOut k q (2 * r + 1) m
  root : ∀ m < 4, slot k q 0 (4 + m) = dLane h m
def blocksOfAt (q : Stack) : List Digest :=
  (List.range (2 ^ k)).map fun i => ofWords fun m => slot k q (2 ^ k + i) m
theorem itemLanes_congr {w w' : ℕ → UInt64} (hw : ∀ j < 4, w j = w' j) :
    itemLanes w = itemLanes w' := by
  simp only [itemLanes, hw 0 (by decide), hw 1 (by decide), hw 2 (by decide), hw 3 (by decide)]
theorem length_blocksOfAt (q : Stack) : (blocksOfAt k q).length = 2 ^ k := by simp [blocksOfAt]
theorem getElem_blocksOfAt (q : Stack) {i : ℕ} (hi : i < (blocksOfAt k q).length) :
    (blocksOfAt k q)[i] = ofWords fun m => slot k q (2 ^ k + i) m := by
  simp [blocksOfAt]
theorem rowsOk_of_treeOk {q : Stack} {h : Digest} (hT : TreeOkAt k q h) :
    RowsOk (blocksOfAt k q) (rowIn k q) (fun r => keccakF (rowIn k q r)) where
  perm _ _ _ := rfl
  node r h1 h2 := by
    rw [length_blocksOfAt] at h2
    rw [rowIn, ite_eq_left h2]
    exact nodeLanes_congr (fun j hj => hT.left r h1 h2 j hj) (fun j hj => hT.right r h2 j hj)
  leaf i hi := by
    have hi' : i < 2 ^ k := by rwa [length_blocksOfAt] at hi
    rw [getElem_blocksOfAt, length_blocksOfAt, rowIn, ite_eq_right (by omega)]
    exact itemLanes_congr fun j hj => (dLane_ofWords (fun m => slot k q (2 ^ k + i) m) hj).symm
theorem TreeOkAt.sound {q : Stack} {h : Digest} (hT : TreeOkAt k q h) :
    dataRoot (blocksOfAt k q) = h :=
  rows_root (length_blocksOfAt k q) (rowsOk_of_treeOk k hT) fun j hj => by
    have := hT.right 0 (by positivity) j hj
    rw [hT.root j hj] at this
    exact this.symm
end Lvm6
end ScopeLvm6StmtTree
end
section
set_option autoImplicit false
namespace Lvm6
open LeanVM.Parameters LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open scoped ENNReal
abbrev StackClaim6 : Type := (List E2 → E2) × E2
def boolPt (μ x : ℕ) : List E2 := (List.range μ).map fun i => if x.testBit i then 1 else 0
def StackClaim6.Holds (μ : ℕ) (c : StackClaim6) (q : Stack) : Prop :=
  ∑ x : Fin (2 ^ μ), c.1 (boolPt μ x) * algebraMap K E2 (q x) = c.2
def eqPt (a b : List E2) : E2 := (List.zipWith (fun r t => r * t + (1 + r) * (1 + t)) a b).prod
def StackClaim6.Multiaffine (μ : ℕ) (c : StackClaim6) : Prop :=
  ∀ pt : List E2, pt.length = μ → c.1 pt = ∑ x : Fin (2 ^ μ), c.1 (boolPt μ x) * eqPt (boolPt μ x) pt
def bitE (w : K) (z : ℕ) : E2 := if (K.lane w).toNat.testBit z then 1 else 0
structure SliceClaim where
  pt : List E2
  s : Fin 64 → E2
def SliceClaim.Holds (μ : ℕ) (c : SliceClaim) (q : Stack) : Prop :=
  ∀ z : Fin 64, ∑ x : Fin (2 ^ μ), eqPt c.pt (boolPt μ x) * bitE (q x) z = c.s z
noncomputable def εI : ℝ≥0∞ := 25 * (2 : ℝ≥0∞)⁻¹ ^ 133
def DoomSpec {α Cand : Type} (p : VerifierProgram α) (Good : Cand → Prop)
    (Holds : α → Cand → Prop) : Prop :=
  ∀ (C : List Ev → Set Cand) (R : Cand → Prop) (G : List Ev → Prop),
    (∀ h₀ l, G h₀ → C (h₀ ++ l) = C h₀) → (∀ h, G h → (C h).Subsingleton) →
    Nonempty (Spec p (fun h => G h ∧ Doomed C (fun q => Good q ∧ R q) h)
      (fun out h => Doomed C (fun q => Holds out q ∧ R q) h) εI 0 0)
structure TreeOut where
  slices : SliceClaim
  claims : List StackClaim6
def TreeOut.Holds (μ : ℕ) (o : TreeOut) (q : Stack) : Prop :=
  o.slices.Holds μ q ∧ ∀ c ∈ o.claims, c.Holds μ q
def Stmt.treeSpec (treeProg : Shape → Hdr → VerifierProgram TreeOut) : Prop :=
  ∀ sh x, DoomSpec (treeProg sh x) (fun q => TreeOkAt sh.logN q x.h) (fun o q => o.Holds sh.M q)
def Stmt.ringSpec6
    (ringProg : Shape → List SliceClaim → List StackClaim6 → VerifierProgram StackClaim6) : Prop :=
  ∀ sh sl st, sl.length ≤ 2 → sl.length + st.length ≤ sh.J₀ → (∀ c ∈ st, c.Multiaffine sh.M) →
    ∀ (C : List Ev → Set Stack) (G : List Ev → Prop), (∀ h₀ l, G h₀ → C (h₀ ++ l) = C h₀) →
      (∀ h, G h → (C h).Finite ∧ (C h).ncard ≤ sh.L₀) →
      Nonempty (Spec (ringProg sh sl st)
        (fun h => G h ∧ Doomed C (fun q => (∀ c ∈ sl, c.Holds sh.M q) ∧ ∀ c ∈ st, c.Holds sh.M q) h)
        (fun out h => out.Multiaffine sh.M ∧ Doomed C (fun q => out.Holds sh.M q) h) εI 0 0)
def Stmt.typedSpecE {ι : Type} (typedProgE : Shape → ι → VerifierProgram (List StackClaim6))
    (TGood : ι → Stack → Prop) : Prop :=
  ∀ sh i, DoomSpec (typedProgE sh i) (TGood i) (fun out q => ∀ c ∈ out, c.Holds sh.M q)
structure OpeningIface where
  cands : List Ev → Set Stack
  pinned : List Ev → Prop
  pinned_append : ∀ h l, pinned h → pinned (h ++ l)
  pinned_sub : ∀ h, pinned h → (cands h).Subsingleton
  ball : List Ev → Set Stack
  L₀ : ℕ
  ball_card : ∀ h, pinned h → (ball h).Finite ∧ (ball h).ncard ≤ L₀
  ball_append : ∀ h l, pinned h → ball (h ++ l) = ball h
  cands_append : ∀ h l, pinned h → cands (h ++ l) = cands h
  cands_sub : ∀ h, cands h ⊆ ball h
def OpeningIface.Tied (I : OpeningIface) (μ : ℕ) (c₀ : StackClaim6) (h : List Ev) : Prop :=
  ∀ q ∈ I.ball h, (c₀.Holds μ q ↔ q ∈ I.cands h)
def Stmt.noCommit {α : Type} (p : VerifierProgram α) : Prop :=
  ∀ h₀ l, p.Reach h₀ l → commits l = []
def OpeningIface.stackedSpec (I : OpeningIface) (μ : ℕ)
    (whirProg : StackClaim6 → VerifierProgram Bool) : Prop :=
  ∀ cl, cl.Multiaffine μ → Nonempty (Spec (whirProg cl)
    (fun h => (commits h).length = 1 ∧ Doomed I.ball (fun q => cl.Holds μ q) h)
    (fun b _ => b = false) εI 0 0)
def Stmt.commitSpec6 (I : Shape → OpeningIface)
    (commitProg : Shape → VerifierProgram StackClaim6) : Prop :=
  ∀ sh, Nonempty (Spec (commitProg sh) (fun h => h = [])
    (fun c₀ h => (I sh).pinned h ∧ (commits h).length = 1 ∧ (I sh).Tied sh.M c₀ h) εI 0 0)
def Stmt.openSpec6 (I : Shape → OpeningIface)
    (whirProg : Shape → StackClaim6 → VerifierProgram Bool) : Prop :=
  ∀ sh, (I sh).stackedSpec sh.M (whirProg sh)
end Lvm6
end
