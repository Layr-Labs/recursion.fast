import PackedBundle0131
import Subfield32NTT
import Lvm6FDCost
import Lvm6FDSemLam

section BroadPackedBundle0144
section ScopeSubfield32FDIR





set_option autoImplicit false
set_option maxRecDepth 6000
namespace Lvm6.Subfield32.FD
open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Lvm6.Subfield32.Machine
attribute [local irreducible] entryK storeM
def leafBody : XIR :=
  .seq (copyPoint zU zI) (.seq (.store zA zU) (.seq (.blk [.op .xor zT zU cOne, .op .add zB zA cOne])
    (.seq (.store zB zT) (.blk [.op .add zI zI cOne, .op .add zA zA cOne, .op .add zA zA cOne]))))

def leavesIR (ℓ B : ℕ) : XIR :=
  .seq (.blk [.const zI 0, .const zA (toWord (tA B ℓ)), .const zN1 (toWord (2 ^ ℓ))])
    (.loopK zC1 zN1 (toWord (2 ^ ℓ)) leafBody)

/-- Rolled `parentBodyS` loop counter (unused in NTT `< 187` and `Lvm6.FD` `190..207`, strictly `< 208`). -/
def zC3 : ℕ := 188
/-- Rolled `parentBodyS` loop count (`= 2`, strictly `< 208`). -/
def zN3 : ℕ := 189

/-- Inverse NTT for tree level `h`: `Block-16` for `h ≥ 5`, tight unblocked for `h < 5`. -/
def parentBfly (N h tb : ℕ) : XIR :=
  if 5 ≤ h then NTT.bfly16NIR N (h + 1) tb else NTT.bflyTightNIR N (h + 1) tb

/-- Forward NTT for tree level `h`: `Block-16` for `h ≥ 5`, tight unblocked for `h < 5`. -/
def parentFwd (N h tb : ℕ) : XIR :=
  if 5 ≤ h then NTT.fwd16NIR N (h + 2) tb else NTT.fwdTightNIR N (h + 2) tb

/-- One child-extension iteration inside rolled `parentBodyS`: extend row at `rA0`, then point `rA0` to `wA`. -/
def parentExtStep (N ℓ B h : ℕ) : XIR :=
  .seq (parentBfly N h (tbA B)) (.seq (parentFwd N h (tbA B)) (.blk [.const rA0 (toWord (wA B ℓ))]))

/-- **Rolled parent body**: 2-iteration loop over `(bfly; fwd)` for children `X` and `W`, halving `treeIR` size. -/
def parentBodyS (N ℓ B h : ℕ) : XIR :=
  .seq (.blk [.op .or zA zP zP, .const zD (toWord (2 ^ (h + 1))), .op .add zB zP zD,
      .const zC (toWord (xA B ℓ)), .const zE (toWord (wA B ℓ)), .const zN2 (toWord (2 ^ (h + 1)))])
    (.seq (.loopK zC2 zN2 (toWord (2 ^ (h + 1))) (copyBody (2 ^ (h + 1))))
    (.seq (.blk [.const rA0 (toWord (xA B ℓ)), .const zN3 (toWord 2)])
    (.seq (.loopK zC3 zN3 (toWord 2) (parentExtStep N ℓ B h))
    (.seq (.blk [.op .or zA zP zP, .const zC (toWord (xA B ℓ)), .const zE (toWord (wA B ℓ)),
      .const zN2 (toWord (2 ^ (h + 2)))])
    (.seq (.loopK zC2 zN2 (toWord (2 ^ (h + 2))) prodBody)
    (.blk [.const zD (toWord (2 ^ (h + 2))), .op .add zP zP zD]))))))

/-- Rolled tree level `h`: its `2^(ℓ − h − 1)` parents. -/
def tLevelIRS (N ℓ B h : ℕ) : XIR :=
  .seq (.blk [.const zP (toWord (tA B ℓ)), .const zN1 (toWord (2 ^ (ℓ - h - 1)))])
    (.loopK zC1 zN1 (toWord (2 ^ (ℓ - h - 1))) (parentBodyS N ℓ B h))

/-- Rolled tree levels `0 … h − 1`. -/
def treeIRS (N ℓ B : ℕ) : ℕ → XIR
  | 0 => .blk []
  | h + 1 => .seq (treeIRS N ℓ B h) (tLevelIRS N ℓ B h)

def lamIR (N ℓ m B : ℕ) : XIR :=
  .seq (NTT.wtabNIR N (tbA B)) (.seq (leavesIR ℓ B) (.seq (dummiesIR ℓ m B) (.seq (treeIRS N ℓ B ℓ) (invsIR ℓ B))))

def synBody (ℓ B : ℕ) : XIR :=
  .seq (.load zI zC) (.seq (.blk [.const zD (toWord (yA B ℓ)), .op .add zA zD zI,
    .const zD (toWord (tA B ℓ)), .op .add zB zD zI, .const zD (toWord (gA B ℓ)), .op .add zE zD zI])
    (.seq (.load zU zA) (.seq (.load zV zB) (.seq (mulK zW zU zV) (.seq (.store zE zW)
      (.seq (.blk [.op .xor zS0 zS0 zW]) (.seq mulPoint
        (.blk [.op .xor zS1 zS1 zU, .op .add zC zC cOne]))))))))

def synIR (ℓ m B : ℕ) : XIR :=
  .seq (.blk [.const zC (toWord (sA B)), .const zS0 0, .const zS1 0, .const zN1 (toWord m)])
    (.loopK zC1 zN1 (toWord m) (synBody ℓ B))

def corrIR (ℓ B : ℕ) : XIR :=
  .ite zS0 (.seq (invK zW zS0) (.seq mulIndex
      (.seq (.blk [.const zK (toWord (2 ^ ℓ)), .op .ltu zT zU zK])
        (.ite zT (.seq (.blk [.const zD (toWord (gA B ℓ)), .op .add zA zD zU])
            (.seq (.load zV zA) (.seq (.blk [.op .xor zV zV zS0]) (.store zA zV))))
          (.blk [])))))
    (.blk [])

def laneIR (N ℓ m B : ℕ) : XIR :=
  .seq (zeroGIR ℓ B) (.seq (synIR ℓ m B) (.seq (corrIR ℓ B)
    (.seq (.blk [.const rA0 (toWord (gA B ℓ))]) (.seq (NTT.bfly2NIR N ℓ (tbA B)) (.seq (NTT.fwd2NIR N (ℓ + 1) (tbA B))
    (.seq (cosIR ℓ B) (.seq (.blk [.const rA0 (toWord (gA B ℓ))]) (NTT.bfly2NIR N (ℓ + 1) (tbA B)))))))))

def LamOk (N ℓ B : ℕ) (S : List ℕ) (M : Mem) : Prop :=
  (∀ v < N, ∀ i < N, rdK M (tbA B + N * v + i) = (wRow point N v).getD i 0) ∧
  (∀ i < S.length, rd M (sA B + i) = toWord (S.getD i 0)) ∧
  (∀ i < 2 ^ (ℓ + 1), rdK M (tA B ℓ + i) = lam N S ℓ i) ∧
  (∀ j < 2 ^ ℓ, rdK M (iA B ℓ + j) = (lam N S ℓ (2 ^ ℓ + j))⁻¹)

end Lvm6.Subfield32.FD

end ScopeSubfield32FDIR

section ScopeSubfield32FDLeaves

set_option autoImplicit false
set_option maxRecDepth 6000
namespace Lvm6.Subfield32.FD
open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Lvm6.Subfield32.Machine
attribute [local irreducible] entryK storeM
theorem leavesIR_sem (I : Array Word) (s : St) (hM : Inv s.M) {ℓ B : ℕ} (hB : regs ≤ B)
    (hsz : fdEnd B ℓ ≤ s.M.size) (h64 : fdEnd B ℓ < 2 ^ 64) :
    (∀ i < 2 ^ (ℓ + 1), rdK (semXIR I (leavesIR ℓ B) s).M (tA B ℓ + i) = point (i / 2) + point (i % 2)) ∧
    (∀ x, regs ≤ x → (x < tA B ℓ ∨ tA B ℓ + 2 ^ (ℓ + 1) ≤ x) →
      rd (semXIR I (leavesIR ℓ B) s).M x = rd s.M x) ∧
    Inv (semXIR I (leavesIR ℓ B) s).M := by
  have hs := hM.1
  simp only [regs] at hs hB
  have hp : 2 ^ (ℓ + 1) = 2 * 2 ^ ℓ := by rw [pow_succ]; ring
  simp only [fdEnd, tA] at hsz h64 ⊢
  rw [leavesIR, semXIR_seq]
  set b0 : List Prim := [.const zI 0, .const zA (toWord (tA B ℓ)), .const zN1 (toWord (2 ^ ℓ))]
  have w0 : WF (.blk b0) := by simp +decide [b0, WF, Prim.dst, zI, zA, zN1]
  have hM0 := inv_sem I w0 hM
  have z0 := size_sem I (.blk b0) s
  have r0 : rd (semXIR I (.blk b0) s).M zI = toWord 0 ∧
      rd (semXIR I (.blk b0) s).M zA = toWord (B + 4096 + 4 * 2 ^ ℓ + 2 * 0) ∧
      rd (semXIR I (.blk b0) s).M zN1 = toWord (2 ^ ℓ) := by
    rw [semBlk]; simp only [b0, runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, ?_⟩ <;>
    simp (disch := first | decide | ((try simp only [size_set]); refine Nat.lt_of_lt_of_le (m := 256) (by decide) ?_; first | assumption | omega)) only
      [rd_set_self, rd_set_ne] <;> rfl
  have k0 : ∀ r, regs ≤ r → rd (semXIR I (.blk b0) s).M r = rd s.M r := fun r hr => by
    simp only [regs] at hr
    refine rdBlk_nw I _ s ?_
    simp only [b0, List.mem_cons, List.mem_nil_iff, or_false]
    rintro p (rfl | rfl | rfl) <;> simp only [Prim.dst, zI, zA, zN1] <;> first | decide | exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) hr)
  generalize semXIR I (.blk b0) s = s0 at hM0 z0 r0 k0
  obtain ⟨i0, a0, n0⟩ := r0
  let R : ℕ → Mem → Prop := fun j M => rd M zI = toWord j ∧
    rd M zA = toWord (B + 4096 + 4 * 2 ^ ℓ + 2 * j) ∧
    (∀ i < 2 * j, rdK M (B + 4096 + 4 * 2 ^ ℓ + i) = point (i / 2) + point (i % 2)) ∧
    (∀ x, regs ≤ x → (x < B + 4096 + 4 * 2 ^ ℓ ∨ B + 4096 + 4 * 2 ^ ℓ + 2 * j ≤ x) → rd M x = rd s.M x)
  have hR : ∀ j (M M' : Mem), (∀ i, i ≠ zC1 → i ≠ cTmp → rd M' i = rd M i) → R j M → R j M' := by
    rintro j M M' hMM ⟨r1, r2, r3, r4⟩
    have hx : ∀ x, regs ≤ x → x ≠ zC1 ∧ x ≠ cTmp := fun x hx => by
      simp only [regs, zC1, cTmp] at hx ⊢; (clear h64; omega)
    refine ⟨by rw [hMM _ (by decide) (by decide), r1], by rw [hMM _ (by decide) (by decide), r2],
      fun i hi => ?_, fun x hx' hx2 => ?_⟩
    · rw [← r3 i hi]; exact rdK_eq (hMM _ (hx _ (by simp only [regs]; (clear h64; omega))).1
        (hx _ (by simp only [regs]; (clear h64; omega))).2)
    · rw [hMM _ (hx x hx').1 (hx x hx').2, r4 x hx' hx2]
  have h0 : R 0 s0.M := ⟨i0, a0, fun i hi => absurd hi (by (clear h64; omega)), fun x hx _ => k0 x hx⟩
  have hb : ∀ j (s' : St), j < 2 ^ ℓ → Inv s'.M → s'.M.size = s0.M.size → R j s'.M →
      Inv (semXIR I leafBody s').M ∧
        R (j + 1) (semXIR I leafBody s').M := by
    rintro j s' hj i1 i2 ⟨r1, r2, r3, r4⟩
    have hs' := i1.1
    simp only [regs] at hs'
    have hX : B + 4096 + 4 * 2 ^ ℓ + 2 * j + 1 < s'.M.size := by (clear h64; omega)
    have rA : 256 ≤ B + 4096 + 4 * 2 ^ ℓ + 2 * j :=
      Nat.le_add_right_of_le (Nat.le_add_right_of_le (Nat.le_add_right_of_le hB))
    have rA1 : 256 ≤ B + 4096 + 4 * 2 ^ ℓ + 2 * j + 1 := Nat.le_add_right_of_le rA
    have hg : ∀ {u v : ℕ}, u < 256 → 256 ≤ v → v ≠ u := fun hu hv => Nat.ne_of_gt (Nat.lt_of_lt_of_le hu hv)
    have hl : ∀ {u v : ℕ}, u < 256 → 256 ≤ v → u ≠ v := fun hu hv => Nat.ne_of_lt (Nat.lt_of_lt_of_le hu hv)
    rw [leafBody, semXIR_seq]
    have ic := inv_sem I (copyPoint_wf zU zI (by decide)) i1
    have zc := size_sem I (copyPoint zU zI) s'
    have ec (q : Nat) (hq : q < 5 ∨ 9 ≤ q) (hn : q ≠ zU) :=
      copyPoint_frame zU zI q (by decide) (by decide) hq hn I s' i1
    have gh := copyPoint_eq zU zI (by decide) (by decide) I s' i1
    rw [r1, toNat_toWord (by omega)] at gh
    generalize semXIR I (copyPoint zU zI) s' = sc at ic zc ec gh ⊢
    rw [semXIR_seq]
    obtain ⟨c1, hM1⟩ := store_hp I sc ic (p := zA) (v := zU) (by decide) (by decide) ((ec zA (by decide) (by decide)).trans r2)
      rA (by omega) (by (clear h64; omega))
    have z1 := size_sem I (.store zA zU) sc
    generalize semXIR I (.store zA zU) sc = s1 at c1 hM1 z1
    rw [semXIR_seq]
    set b1 : List Prim := [.op .xor zT zU cOne, .op .add zB zA cOne]
    have hM2 := inv_sem I (P := .blk b1) (by simp +decide [b1, WF, Prim.dst, zT, zB]) hM1
    have z2 := size_sem I (.blk b1) s1
    have e2 : ∀ i, i ≠ zT → i ≠ zB → rd (semXIR I (.blk b1) s1).M i = rd s1.M i := fun i h1 h2 =>
      rdBlk_nw I _ _ (by simp [b1, Prim.dst]; exact ⟨Ne.symm h1, Ne.symm h2⟩)
    have hone : rd s1.M cOne = 1 := hM1.2 0 (by decide)
    have t2 : rd (semXIR I (.blk b1) s1).M zT  = toWord (encode j) ^^^ 1 ∧
        rd (semXIR I (.blk b1) s1).M zB = toWord (B + 4096 + 4 * 2 ^ ℓ + 2 * j + 1) := by
      rw [semBlk]; simp only [b1, runPrims, List.foldl, Prim.run]
      have hz1 := hM1.1; simp only [regs] at hz1
      refine ⟨?_, ?_⟩ <;>
      simp (disch := first | decide | ((try simp only [size_set]); refine Nat.lt_of_lt_of_le (m := 256) (by decide) ?_; first | assumption | omega)) only
        [rd_set_self, rd_set_ne]
      · rw [c1 _ (by decide), if_neg (hl (by decide) rA), gh, hone]; rfl
      · rw [c1 _ (by decide), if_neg (hl (by decide) rA), ec _ (by decide) (by decide), r2, hone, add_one_toWord]
    generalize semXIR I (.blk b1) s1 = s2 at hM2 z2 e2 t2
    rw [semXIR_seq]
    obtain ⟨c3, hM3⟩ := store_hp I s2 hM2 (p := zB) (v := zT) (by decide) (by decide) t2.2
      rA1 (by omega) (by (clear h64; omega))
    have z3 := size_sem I (.store zB zT) s2
    generalize semXIR I (.store zB zT) s2 = s3 at c3 hM3 z3
    set b3 : List Prim := [.op .add zI zI cOne, .op .add zA zA cOne, .op .add zA zA cOne]
    have hM4 := inv_sem I (P := .blk b3) (by simp +decide [b3, WF, Prim.dst, zI, zA]) hM3
    have e4 : ∀ i, i ≠ zI → i ≠ zA → rd (semXIR I (.blk b3) s3).M i = rd s3.M i := fun i h1 h2 =>
      rdBlk_nw I _ _ (by simp [b3, Prim.dst]; exact ⟨Ne.symm h1, Ne.symm h2⟩)
    have hone3 : rd s3.M cOne = 1 := hM3.2 0 (by decide)
    have hz3 := hM3.1; simp only [regs] at hz3
    -- the old value of a heap cell, through the two stores
    have old : ∀ x, regs ≤ x → x ≠ B + 4096 + 4 * 2 ^ ℓ + 2 * j →
        x ≠ B + 4096 + 4 * 2 ^ ℓ + 2 * j + 1 → rd s3.M x = rd s'.M x := fun x hx h1 h2 => by
      have hx' : x ≠ cTmp := hg (by decide) hx
      rw [c3 x hx', if_neg h2, e2 x (hg (by decide) hx)
        (hg (by decide) hx), c1 x hx', if_neg h1, ec _ (Or.inr (by unfold regs at hx; omega)) (hg (by decide) hx)]
    refine ⟨hM4, ?_, ?_, fun i hi => ?_, fun x hx hx2 => ?_⟩
    · rw [semBlk]; simp only [b3, runPrims, List.foldl, Prim.run]
      simp (disch := first | decide | ((try simp only [size_set]); refine Nat.lt_of_lt_of_le (m := 256) (by decide) ?_; first | assumption | omega)) only
        [rd_set_self, rd_set_ne]
      rw [c3 _ (by decide), if_neg (hl (by decide) rA1), e2 _ (by decide) (by decide),
        c1 _ (by decide), if_neg (hl (by decide) rA), ec _ (by decide) (by decide), r1, hone3, add_one_toWord]
    · rw [semBlk]; simp only [b3, runPrims, List.foldl, Prim.run]
      simp (disch := first | decide | ((try simp only [size_set]); refine Nat.lt_of_lt_of_le (m := 256) (by decide) ?_; first | assumption | omega)) only
        [rd_set_self, rd_set_ne]
      rw [c3 _ (by decide), if_neg (hl (by decide) rA1), e2 _ (by decide) (by decide),
        c1 _ (by decide), if_neg (hl (by decide) rA), ec _ (by decide) (by decide), r2, hone3, add_one_toWord,
        add_one_toWord]
      exact congrArg toWord (by ring)
    · have hxr : regs ≤ B + 4096 + 4 * 2 ^ ℓ + i := Nat.le_add_right_of_le (Nat.le_add_right_of_le (Nat.le_add_right_of_le hB))
      have hxT : B + 4096 + 4 * 2 ^ ℓ + i ≠ cTmp := hg (by decide) hxr
      rw [rdK_eq (e4 _ (hg (by decide) hxr) (hg (by decide) hxr))]
      by_cases h1 : i = 2 * j + 1
      · subst h1
        rw [rdK, c3 _ hxT, if_pos (by ring), t2.1, wK_xor, show wK (toWord (encode j)) = point j from rfl, wK_one]
        rw [show (2 * j + 1) / 2 = j by (clear h64; omega), show (2 * j + 1) % 2 = 1 by (clear h64; omega), point_one]
      by_cases h2 : i = 2 * j
      · subst h2
        rw [rdK, c3 _ hxT, if_neg (by (clear h64; omega)), e2 _ (hg (by decide) hxr) (hg (by decide) hxr),
          c1 _ hxT, if_pos rfl, gh, show wK (toWord (encode j)) = point j from rfl]
        rw [show 2 * j / 2 = j by (clear h64; omega), show 2 * j % 2 = 0 by (clear h64; omega), point_zero, add_zero]
      · rw [rdK_eq (old _ hxr (by omega) (by (clear h64; omega)))]
        exact r3 i (by (clear h64; omega))
    · rw [e4 x (hg (by decide) hx) (hg (by decide) hx),
        old x hx (by omega) (by (clear h64; omega)), r4 x hx (by (clear h64; omega))]
  have hfin := loopK_gen I leafBody s0 hM0 (by decide) (by decide) (by decide) n0
    (by omega) R hR h0
    (fun j s' hj i1 i2 i3 => hb j s' hj i1 i2 i3)
  obtain ⟨⟨_, _, f3, f4⟩, f5, _⟩ := hfin
  refine ⟨fun i hi => f3 i (by (clear h64; omega)), fun x hx hx2 => f4 x hx (by (clear h64; omega)), f5⟩

end Lvm6.Subfield32.FD

end ScopeSubfield32FDLeaves
end BroadPackedBundle0144

section BroadSubfield32FDLam
set_option autoImplicit false
set_option maxRecDepth 6000
namespace Lvm6.Subfield32.FD
open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Lvm6.Subfield32.Machine
attribute [local irreducible] entryK storeM
theorem basis_hasOutF (d : Nat) : ∀ gs, hasOutF (basisCode d gs) = false
  | [] => rfl
  | g::gs => by simp [basisCode, hasOutF, basis_hasOutF d gs]
theorem basis_hasOutL (d : Nat) : ∀ gs, hasOutL (basisCode d gs) = false
  | [] => rfl
  | g::gs => by simp [basisCode, hasOutL, basis_hasOutL d gs]
private theorem parentBody_arith {B n c q N h : ℕ} (hcn : c ≤ n) (hpq : q + 2 * c ≤ 2 * n)
    (h64 : B + 4096 + 11 * n < 2 ^ 64) (hB : 256 ≤ B) (hN : h + 2 ≤ N) (hNN : N * N ≤ 4096) :
    (2 * c < 2 ^ 64) ∧
    (c ≤ 2 * c) ∧
    (c < 2 ^ 64) ∧
    (B + 4096 + 7 * n + 2 * c < 2 ^ 64) ∧
    (B + 4096 + 9 * n + 2 * c < 2 ^ 64) ∧
    (B + 4096 + 4 * n + q + c < 2 ^ 64) ∧
    (B + 4096 + 4 * n + q + c + c < 2 ^ 64) ∧
    (B + 4096 + 4 * n + q + 2 * c < 2 ^ 64) ∧
    (B + 4096 + 7 * n + c < 2 ^ 64) ∧
    (B + 4096 + 9 * n + c < 2 ^ 64) ∧
    (B + 4096 + 7 * n + 2 * c ≤ B + 4096 + 11 * n) ∧
    (B + 4096 + 9 * n + 2 * c ≤ B + 4096 + 11 * n) ∧
    (B + 4096 + 7 * n + c ≤ B + 4096 + 11 * n) ∧
    (B + 4096 + 9 * n + c ≤ B + 4096 + 11 * n) ∧
    (B + 4096 + 4 * n + q + 2 * c ≤ B + 4096 + 11 * n) ∧
    (B + 4096 + 7 * n + 2 * c ≤ B + 4096 + 9 * n) ∧
    (B + 4096 + 4 * n + q + c ≤ B + 4096 + 7 * n) ∧
    (B + 4096 + 4 * n + q + c + c ≤ B + 4096 + 7 * n) ∧
    (B + 4096 + 4 * n + q + 2 * c ≤ B + 4096 + 7 * n) ∧
    (B + 4096 + 4 * n + q + 2 * c ≤ B + 4096 + 9 * n) ∧
    (B + N * N < 2 ^ 64) ∧
    (B + N * N ≤ B + 4096 + 7 * n) ∧
    (B + N * N ≤ B + 4096 + 9 * n) ∧
    (h + 1 ≤ N) ∧
    (∀ i < c, q + i < 2 * n) ∧
    (∀ i < c, q + c + i < 2 * n) ∧
    (∀ y, (y < B + 4096 + 4 * n + q ∨ (B + 4096 + 4 * n + (q + 2 * c) ≤ y ∧ y < B + 4096 + 7 * n) ∨ B + 4096 + 11 * n ≤ y) → y < B + 4096 + 7 * n ∨ B + 4096 + 7 * n + 2 * c ≤ y) ∧
    (∀ y, (y < B + 4096 + 4 * n + q ∨ (B + 4096 + 4 * n + (q + 2 * c) ≤ y ∧ y < B + 4096 + 7 * n) ∨ B + 4096 + 11 * n ≤ y) → y < B + 4096 + 9 * n ∨ B + 4096 + 9 * n + 2 * c ≤ y) ∧
    (∀ y, (y < B + 4096 + 4 * n + q ∨ (B + 4096 + 4 * n + (q + 2 * c) ≤ y ∧ y < B + 4096 + 7 * n) ∨ B + 4096 + 11 * n ≤ y) → y < B + 4096 + 4 * n + q ∨ B + 4096 + 4 * n + q + 2 * c ≤ y) ∧
    (∀ y, (y < B + 4096 + 4 * n + q ∨ (B + 4096 + 4 * n + (q + 2 * c) ≤ y ∧ y < B + 4096 + 7 * n) ∨ B + 4096 + 11 * n ≤ y) → y < B + 4096 + 7 * n ∨ B + 4096 + 9 * n + 2 * c ≤ y) ∧
    (∀ v < N, ∀ i < N, B + N * v + i < B + 4096 + 7 * n) :=
  ⟨Nat.lt_of_le_of_lt (by clear h64; omega : 2 * c ≤ B + 4096 + 11 * n) h64,
   by clear h64; omega,
   Nat.lt_of_le_of_lt (by clear h64; omega : c ≤ B + 4096 + 11 * n) h64,
   Nat.lt_of_le_of_lt (by clear h64; omega : B + 4096 + 7 * n + 2 * c ≤ B + 4096 + 11 * n) h64,
   Nat.lt_of_le_of_lt (by clear h64; omega : B + 4096 + 9 * n + 2 * c ≤ B + 4096 + 11 * n) h64,
   Nat.lt_of_le_of_lt (by clear h64; omega : B + 4096 + 4 * n + q + c ≤ B + 4096 + 11 * n) h64,
   Nat.lt_of_le_of_lt (by clear h64; omega : B + 4096 + 4 * n + q + c + c ≤ B + 4096 + 11 * n) h64,
   Nat.lt_of_le_of_lt (by clear h64; omega : B + 4096 + 4 * n + q + 2 * c ≤ B + 4096 + 11 * n) h64,
   Nat.lt_of_le_of_lt (by clear h64; omega : B + 4096 + 7 * n + c ≤ B + 4096 + 11 * n) h64,
   Nat.lt_of_le_of_lt (by clear h64; omega : B + 4096 + 9 * n + c ≤ B + 4096 + 11 * n) h64,
   by clear h64; omega,
   by clear h64; omega,
   by clear h64; omega,
   by clear h64; omega,
   by clear h64; omega,
   by clear h64; omega,
   by clear h64; omega,
   by clear h64; omega,
   by clear h64; omega,
   by clear h64; omega,
   Nat.lt_of_le_of_lt (by clear h64; omega : B + N * N ≤ B + 4096 + 11 * n) h64,
   by clear h64; omega,
   by clear h64; omega,
   by clear h64; omega,
   fun i hi => by clear h64; omega,
   fun i hi => by clear h64; omega,
   fun y hy => by clear h64; omega,
   fun y hy => by clear h64; omega,
   fun y hy => by clear h64; omega,
   fun y hy => by clear h64; omega,
   fun v hv i hi => by
    clear h64
    have := Nat.mul_le_mul_left N (show v + 1 ≤ N by omega); rw [Nat.mul_succ] at this; omega⟩

private theorem wf_parentBfly (N h tb : ℕ) : WF (parentBfly N h tb) := by
  unfold parentBfly; split
  · exact NTT.wf_bfly16NIR N (h + 1) tb
  · exact NTT.wf_bflyTightNIR N (h + 1) tb

private theorem wf_parentFwd (N h tb : ℕ) : WF (parentFwd N h tb) := by
  unfold parentFwd; split
  · exact NTT.wf_fwd16NIR N (h + 2) tb
  · exact NTT.wf_fwdTightNIR N (h + 2) tb

private theorem parentBfly_nw (N h tb : ℕ) {r : ℕ} (hr : r = rA0 ∨ 187 ≤ r) :
    ¬ Writes (parentBfly N h tb) r := by
  unfold parentBfly; split
  · exact NTT.bfly16NIR_nw N (h + 1) tb hr
  · exact NTT.bflyTightNIR_nw N (h + 1) tb hr

private theorem parentFwd_nw (N h tb : ℕ) {r : ℕ} (hr : r = rA0 ∨ 187 ≤ r) :
    ¬ Writes (parentFwd N h tb) r := by
  unfold parentFwd; split
  · exact NTT.fwd16NIR_nw N (h + 2) tb hr
  · exact NTT.fwdTightNIR_nw N (h + 2) tb hr

private theorem parentBfly_sem (I : Array Word) (s : St) (hM : Lvm.X.Inv s.M) {N A tb h : ℕ} (hN : N ≤ 64)
    {Y : ℕ → BF64} (hℓ : h + 1 ≤ N) (hA : regs ≤ A) (hA2 : A + 2 ^ (h + 1) < 2 ^ 64)
    (hsz : A + 2 ^ (h + 1) ≤ s.M.size) (htb : regs ≤ tb) (htb2 : tb + N * N < 2 ^ 64)
    (hdisj : tb + N * N ≤ A ∨ A + 2 ^ (h + 1) ≤ tb) (hA0 : rd s.M rA0 = toWord A)
    (hW : ∀ v < N, ∀ i < N, rdK s.M (tb + N * v + i) = (wRow point N v).getD i 0)
    (hY : ∀ i < 2 ^ (h + 1), rdK s.M (A + i) = Y i) :
    (∀ i < 2 ^ (h + 1), rdK (semXIR I (parentBfly N h tb) s).M (A + i) = bflyRun point N 0 (h + 1) Y i) ∧
    (∀ x, regs ≤ x → (x < A ∨ A + 2 ^ (h + 1) ≤ x) → rd (semXIR I (parentBfly N h tb) s).M x = rd s.M x) ∧
    Lvm.X.Inv (semXIR I (parentBfly N h tb) s).M := by
  unfold parentBfly; split
  · exact NTT.bfly16NIR_sem I s hM hN hℓ hA hA2 hsz htb htb2 hdisj hA0 hW hY
  · exact NTT.bflyTightNIR_sem I s hM hN hℓ hA hA2 hsz htb htb2 hdisj hA0 hW hY

private theorem parentFwd_sem (I : Array Word) (s : St) (hM : Lvm.X.Inv s.M) {N A tb h : ℕ} (hN : N ≤ 64)
    {Y : ℕ → BF64} (hℓ : h + 2 ≤ N) (hA : regs ≤ A) (hA2 : A + 2 ^ (h + 2) < 2 ^ 64)
    (hsz : A + 2 ^ (h + 2) ≤ s.M.size) (htb : regs ≤ tb) (htb2 : tb + N * N < 2 ^ 64)
    (hdisj : tb + N * N ≤ A ∨ A + 2 ^ (h + 2) ≤ tb) (hA0 : rd s.M rA0 = toWord A)
    (hW : ∀ v < N, ∀ i < N, rdK s.M (tb + N * v + i) = (wRow point N v).getD i 0)
    (hY : ∀ i < 2 ^ (h + 2), rdK s.M (A + i) = Y i) :
    (∀ i < 2 ^ (h + 2), rdK (semXIR I (parentFwd N h tb) s).M (A + i) = fwdRun point N (h + 2) Y i) ∧
    (∀ x, regs ≤ x → (x < A ∨ A + 2 ^ (h + 2) ≤ x) → rd (semXIR I (parentFwd N h tb) s).M x = rd s.M x) ∧
    Lvm.X.Inv (semXIR I (parentFwd N h tb) s).M := by
  unfold parentFwd; split
  · exact NTT.fwd16NIR_sem I s hM hN hℓ hA hA2 hsz htb htb2 hdisj hA0 hW hY
  · exact NTT.fwdTightNIR_sem I s hM hN hℓ hA hA2 hsz htb htb2 hdisj hA0 hW hY

theorem parentBody_sem (I : Array Word) (s : St) (hM : Lvm.X.Inv s.M) {N ℓ B h p : ℕ}
    {Tf : ℕ → BF64} (hN : h + 2 ≤ N) (hN64 : N ≤ 64) (hh : h < ℓ) (hB : regs ≤ B)
    (hsz : fdEnd B ℓ ≤ s.M.size) (h64 : fdEnd B ℓ < 2 ^ 64)
    (hp : (p + 1) * 2 ^ (h + 2) ≤ 2 ^ (ℓ + 1))
    (hP : rd s.M zP = toWord (tA B ℓ + p * 2 ^ (h + 2)))
    (hW : ∀ v < N, ∀ i < N, rdK s.M (tbA B + N * v + i) = (wRow point N v).getD i 0)
    (hT : ∀ i < 2 ^ (ℓ + 1), rdK s.M (tA B ℓ + i) = Tf i) :
    (∀ i < 2 ^ (h + 2), rdK (semXIR I (parentBodyS N ℓ B h) s).M (tA B ℓ + p * 2 ^ (h + 2) + i) =
      treeLevel N h Tf (p * 2 ^ (h + 2) + i)) ∧
    (∀ y, regs ≤ y → (y < tA B ℓ + p * 2 ^ (h + 2) ∨
        (tA B ℓ + (p + 1) * 2 ^ (h + 2) ≤ y ∧ y < xA B ℓ) ∨ fdEnd B ℓ ≤ y) →
      rd (semXIR I (parentBodyS N ℓ B h) s).M y = rd s.M y) ∧
    rd (semXIR I (parentBodyS N ℓ B h) s).M zP = toWord (tA B ℓ + (p + 1) * 2 ^ (h + 2)) ∧
    Lvm.X.Inv (semXIR I (parentBodyS N ℓ B h) s).M := by
  have hs := hM.1
  simp only [regs] at hs hB
  have hNN := NN_le hN64
  have hc2 : 2 ^ (h + 2) = 2 * 2 ^ (h + 1) := by rw [pow_succ]; ring
  have hn2 : 2 ^ (ℓ + 1) = 2 * 2 ^ ℓ := by rw [pow_succ]; ring
  have hcn : 2 ^ (h + 1) ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) hh
  have hpq : p * 2 ^ (h + 2) + 2 ^ (h + 2) ≤ 2 ^ (ℓ + 1) := by
    have := hp; rw [Nat.add_mul, one_mul] at this; exact this
  set c := 2 ^ (h + 1) with hcdef
  set q := p * 2 ^ (h + 2) with hqdef
  have hq1 : (p + 1) * 2 ^ (h + 2) = q + 2 * c := by rw [Nat.succ_mul, ← hqdef, hc2]
  simp only [fdEnd, tA, xA, wA, tbA] at hsz h64 hP hW hT ⊢
  rw [hq1]
  rw [hc2] at hpq ⊢
  rw [hn2] at hpq hT
  obtain ⟨hc64, hcc, pc64, pX64, pW64, pA64, pB64, pA264, pXc64, pWc64, pXE, pWE, pXcE, pWcE, pAE, pXW, pAX, pBX, pA2X, pA2W, pBNN, pBNNX, pBNNW, hN1, hqi, hqci, hyX, hyW, hyA, hyXW, htX⟩ :=
    parentBody_arith hcn hpq h64 hB hN hNN
  have hR3 : ∀ {k1 k2 : ℕ}, regs ≤ B + k1 + k2 := Nat.le_add_right_of_le (Nat.le_add_right_of_le hB)
  have hR4 : ∀ {k1 k2 k3 : ℕ}, regs ≤ B + k1 + k2 + k3 := Nat.le_add_right_of_le hR3
  have hR5 : ∀ {k1 k2 k3 k4 : ℕ}, regs ≤ B + k1 + k2 + k3 + k4 := Nat.le_add_right_of_le hR4
  have hR6 : ∀ {k1 k2 k3 k4 k5 : ℕ}, regs ≤ B + k1 + k2 + k3 + k4 + k5 := Nat.le_add_right_of_le hR5
  have htW : ∀ v < N, ∀ i < N, B + N * v + i < B + 4096 + 9 * 2 ^ ℓ := fun v hv i hi =>
    Nat.lt_of_lt_of_le (htX v hv i hi) (Nat.le_trans (Nat.le_add_right _ _) pXW)
  have hz : ∀ (M : Mem) (y : ℕ), rd M y = 0 → rdK M y = 0 := fun M y h => by rw [rdK, h]; rfl
  -- 1. the registers
  rw [parentBodyS, semXIR_seq]
  set b0 : List Prim := [.op .or zA zP zP, .const zD (toWord c), .op .add zB zP zD,
    .const zC (toWord (xA B ℓ)), .const zE (toWord (wA B ℓ)), .const zN2 (toWord c)]
  have hM0 := inv_sem I (P := .blk b0) (by simp +decide [b0, WF, Prim.dst, zA, zD, zB, zC, zE, zN2]) hM
  have z0 := size_sem I (.blk b0) s
  have k0 : ∀ r, (256 ≤ r ∨ r = zP) → rd (semXIR I (.blk b0) s).M r = rd s.M r := fun r hr => by
    refine rdBlk_nw I _ s ?_
    intro p' hp'; simp only [b0, List.mem_cons, List.mem_nil_iff, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Prim.dst] <;>
      rcases hr with hr | rfl <;> simp only [zA, zD, zB, zC, zE, zN2, zP] <;> first | decide | exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) hr)
  have r0 : rd (semXIR I (.blk b0) s).M zA = toWord (B + 4096 + 4 * 2 ^ ℓ + q) ∧
      rd (semXIR I (.blk b0) s).M zB = toWord (B + 4096 + 4 * 2 ^ ℓ + q + c) ∧
      rd (semXIR I (.blk b0) s).M zC = toWord (B + 4096 + 7 * 2 ^ ℓ) ∧
      rd (semXIR I (.blk b0) s).M zE = toWord (B + 4096 + 9 * 2 ^ ℓ) ∧
      rd (semXIR I (.blk b0) s).M zN2 = toWord c := by
    rw [semBlk]; simp only [b0, runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (disch := first | decide | ((try simp only [size_set]); refine Nat.lt_of_lt_of_le (m := 256) (by decide) ?_; first | assumption | omega)) only
      [rd_set_self, rd_set_ne] <;> (try simp only [xA, wA])
    · rw [hP]; exact BitVec.or_self
    · rw [hP, add_toWord]
  generalize semXIR I (.blk b0) s = s0 at hM0 z0 k0 r0
  obtain ⟨a0, b0', c0, e0, n0⟩ := r0
  have hs0 := hM0.1; simp only [regs] at hs0
  have hE0 := hsz.trans_eq z0.symm
  -- 2. copy and pad
  rw [semXIR_seq]
  obtain ⟨y1, y2, y3, y4, y5, y6, hM1⟩ := copyLoop_sem I s0 hM0 (a := B + 4096 + 4 * 2 ^ ℓ + q)
    (b := B + 4096 + 4 * 2 ^ ℓ + q + c) (x := B + 4096 + 7 * 2 ^ ℓ) (w := B + 4096 + 9 * 2 ^ ℓ)
    (c := c) pc64 hR4 hR5 hR3 hR3 ⟨pX64, pW64, pA64, pB64⟩
    ⟨le_trans pXE hE0, le_trans pWE hE0⟩ pXW (Or.inl pAX) (Or.inl pBX) a0 b0' c0 e0 n0
  have z1 := size_sem I (.loopK zC2 zN2 (toWord c) (copyBody c)) s0
  generalize semXIR I (.loopK zC2 zN2 (toWord c) (copyBody c)) s0 = s1 at y1 y2 y3 y4 y5 y6 hM1 z1
  have hs1 := hM1.1; simp only [regs] at hs1
  have hE1 := hE0.trans_eq z1.symm
  have ch0 : ∀ i < c, rdK s1.M (B + 4096 + 7 * 2 ^ ℓ + i) = Tf (q + i) := fun i hi => by
    rw [rdK_eq (y1 i hi), rdK_eq (k0 _ (Or.inl hR5)), show B + 4096 + 4 * 2 ^ ℓ + q + i =
      B + 4096 + 4 * 2 ^ ℓ + (q + i) by ring, hT _ (hqi i hi)]
  have ch1 : ∀ i < c, rdK s1.M (B + 4096 + 9 * 2 ^ ℓ + i) = Tf (q + c + i) := fun i hi => by
    rw [rdK_eq (y3 i hi), rdK_eq (k0 _ (Or.inl hR6)), show B + 4096 + 4 * 2 ^ ℓ + q + c + i =
      B + 4096 + 4 * 2 ^ ℓ + (q + c + i) by ring, hT _ (hqci i hi)]
  have tb1 : ∀ v < N, ∀ i < N, rdK s1.M (B + N * v + i) = (wRow point N v).getD i 0 := fun v hv i hi => by
    rw [rdK_eq (y5 _ hR3 (Or.inl (htX v hv i hi))), rdK_eq (k0 _ (Or.inl hR3)), hW v hv i hi]
  -- 3. setup rA0 := xA, zN3 := 2, then unroll 2 iterations of `parentExtStep`
  rw [semXIR_seq]
  set b2 : List Prim := [.const rA0 (toWord (xA B ℓ)), .const zN3 (toWord 2)]
  have hM2a := inv_sem I (P := .blk b2) (by simp +decide [b2, WF, Prim.dst, rA0, zN3]) hM1
  have k2a : ∀ r, r ≠ rA0 → r ≠ zN3 → rd (semXIR I (.blk b2) s1).M r = rd s1.M r := fun r h1 h2 =>
    rdBlk_nw I _ _ (by simp [b2, Prim.dst, Ne.symm h1, Ne.symm h2])
  have r2a : rd (semXIR I (.blk b2) s1).M rA0 = toWord (B + 4096 + 7 * 2 ^ ℓ) ∧
      rd (semXIR I (.blk b2) s1).M zN3 = toWord 2 := by
    rw [semBlk]; simp only [b2, runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_⟩ <;>
    simp (disch := first | decide | ((try simp only [size_set]); refine Nat.lt_of_lt_of_le (m := 256) (by decide) ?_; first | assumption | omega)) only
      [rd_set_self, rd_set_ne]
    rfl
  have z2a := size_sem I (.blk b2) s1
  generalize semXIR I (.blk b2) s1 = s2a at hM2a k2a r2a z2a
  rw [semXIR_seq, loopK_eq I (parentExtStep N ℓ B h) s2a hM2a (by decide) (by decide) (by decide) r2a.2,
    toNat_toWord (by decide : (2 : ℕ) < 2 ^ 64)]
  -- Unfold 2 iterations of `iterL`: `decS zC3 (step (decS zC3 (step s2)))`
  simp only [iterL]
  set s2 : St := ⟨entryK zC3 zN3 (toWord 2) s2a.M, s2a.o⟩
  have hM2 : Lvm.X.Inv s2.M := inv_entryK hM2a (by decide)
  have z2 : s2.M.size = s1.M.size := by simp [s2, size_entryK, z2a]
  have hE2 := hE1.trans_eq z2.symm
  have k2 : ∀ r, (256 ≤ r ∨ r = zP) → rd s2.M r = rd s1.M r := fun r hr => by
    have hne : r ≠ zC3 ∧ r ≠ cTmp ∧ r ≠ rA0 ∧ r ≠ zN3 := by
      rcases hr with hr | rfl
      · simp only [zC3, cTmp, rA0, zN3]; omega
      · simp only [zP, zC3, cTmp, rA0, zN3]; decide
    exact (entryK_frame s2a.M hne.1.symm hne.2.1.symm).trans (k2a r hne.2.2.1 hne.2.2.2)
  have hA1 : rd s2.M rA0 = toWord (B + 4096 + 7 * 2 ^ ℓ) :=
    (entryK_frame s2a.M (by decide) (by decide)).trans r2a.1
  -- Iteration 0: X child
  simp only [parentExtStep, semXIR_seq, show tbA B = B from rfl]
  obtain ⟨x3, f3, hM3⟩ := parentBfly_sem I s2 hM2 hN64 (A := B + 4096 + 7 * 2 ^ ℓ) (tb := B) (h := h)
    (Y := fun i => Tf (q + i)) hN1 hR3 pXc64 (le_trans pXcE hE2)
    hB pBNN (Or.inl pBNNX) hA1
    (fun v hv i hi => by rw [rdK_eq (k2 _ (Or.inl hR3)), tb1 v hv i hi])
    (fun i hi => by rw [rdK_eq (k2 _ (Or.inl hR4)), ch0 i hi])
  have g3 := frame I (parentBfly N h B) s2 (wf_parentBfly N h B) hM2 zP (by decide)
    (parentBfly_nw N h B (.inr (by decide)))
  have a3 := frame I (parentBfly N h B) s2 (wf_parentBfly N h B) hM2 rA0 (by decide)
    (parentBfly_nw N h B (.inl rfl))
  rw [hA1] at a3
  have z3 := size_sem I (parentBfly N h B) s2
  generalize semXIR I (parentBfly N h B) s2 = s3 at x3 f3 hM3 g3 z3 a3
  have hE3 := hE2.trans_eq z3.symm
  obtain ⟨x4, f4, hM4⟩ := parentFwd_sem I s3 hM3 hN64 (A := B + 4096 + 7 * 2 ^ ℓ) (tb := B) (h := h)
    (Y := fun i => if i < c then bflyRun point N 0 (h + 1) (fun i => Tf (q + i)) i else 0)
    hN hR3 (by rw [hc2]; exact pX64) (by rw [hc2]; exact le_trans pXE hE3)
    hB pBNN (Or.inl pBNNX) a3
    (fun v hv i hi => by
      rw [rdK_eq (f3 _ hR3 (Or.inl (htX v hv i hi))), rdK_eq (k2 _ (Or.inl hR3)), tb1 v hv i hi])
    (fun i hi => by
      rw [hc2] at hi
      by_cases hic : i < c
      · rw [if_pos hic, x3 i hic]
      · have hic' := Nat.le_of_not_lt hic
        rw [if_neg hic, rdK_eq (f3 _ hR4 (Or.inr (Nat.add_le_add_left hic' _))),
          rdK_eq (k2 _ (Or.inl hR4)), show B + 4096 + 7 * 2 ^ ℓ + i =
            B + 4096 + 7 * 2 ^ ℓ + c + (i - c) by rw [Nat.add_assoc _ c (i - c), Nat.add_sub_cancel' hic'],
          hz _ _ (y2 _ (Nat.sub_lt_left_of_lt_add hic' (hi.trans_eq (Nat.two_mul c))))])
  have g4 := frame I (parentFwd N h B) s3 (wf_parentFwd N h B) hM3 zP (by decide)
    (parentFwd_nw N h B (.inr (by decide)))
  have z4 := size_sem I (parentFwd N h B) s3
  generalize semXIR I (parentFwd N h B) s3 = s4 at x4 f4 hM4 g4 z4
  have hE4 := hE3.trans_eq z4.symm
  rw [hc2] at x4 f4
  -- Set rA0 := wA and decS zC3
  have hA5a : rd (semXIR I (.blk [.const rA0 (toWord (wA B ℓ))]) s4).M rA0 = toWord (B + 4096 + 9 * 2 ^ ℓ) := by
    rw [semBlk]; simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_self (Nat.lt_of_lt_of_le (m := 256) (by decide) hM4.1)]; rfl
  have hM5a := inv_sem I (P := .blk [.const rA0 (toWord (wA B ℓ))]) (by simp +decide [WF, Prim.dst, rA0]) hM4
  have k5a : ∀ r, r ≠ rA0 → rd (semXIR I (.blk [.const rA0 (toWord (wA B ℓ))]) s4).M r = rd s4.M r :=
    fun r hr => rdBlk_nw I _ _ (by simp [Prim.dst]; exact Ne.symm hr)
  have z5a := size_sem I (.blk [.const rA0 (toWord (wA B ℓ))]) s4
  set s5 : St := decS zC3 (semXIR I (.blk [.const rA0 (toWord (wA B ℓ))]) s4)
  have hM5 : Lvm.X.Inv s5.M := inv_decS hM5a (by decide)
  have z5 : s5.M.size = s4.M.size := by simp [s5, size_decS, z5a]
  have hE5 := hE4.trans_eq z5.symm
  have k5 : ∀ r, (256 ≤ r ∨ r = zP) → rd s5.M r = rd s4.M r := fun r hr => by
    have hne : r ≠ zC3 ∧ r ≠ rA0 := by
      rcases hr with hr | rfl
      · simp only [zC3, rA0]; omega
      · simp only [zP, zC3, rA0]; decide
    exact (rd_decS hne.1.symm _).trans (k5a r hne.2)
  have hA5 : rd s5.M rA0 = toWord (B + 4096 + 9 * 2 ^ ℓ) := (rd_decS (by decide) _).trans hA5a
  have back5 : ∀ y, 256 ≤ y → (y < B + 4096 + 7 * 2 ^ ℓ ∨ B + 4096 + 7 * 2 ^ ℓ + 2 * c ≤ y) →
      rd s5.M y = rd s1.M y := fun y hy hy2 => by
    rw [k5 _ (Or.inl hy), f4 _ hy hy2, f3 _ hy (hy2.imp_right (le_trans (Nat.add_le_add_left hcc _))), k2 _ (Or.inl hy)]
  have tb5 : ∀ v < N, ∀ i < N, rdK s5.M (B + N * v + i) = (wRow point N v).getD i 0 := fun v hv i hi => by
    rw [rdK_eq (back5 _ hR3 (Or.inl (htX v hv i hi))), tb1 v hv i hi]
  -- Iteration 1: W child
  obtain ⟨x6, f6, hM6⟩ := parentBfly_sem I s5 hM5 hN64 (A := B + 4096 + 9 * 2 ^ ℓ) (tb := B) (h := h)
    (Y := fun i => Tf (q + c + i)) hN1 hR3 pWc64 (le_trans pWcE hE5)
    hB pBNN (Or.inl pBNNW) hA5 tb5
    (fun i hi => by rw [rdK_eq (back5 _ hR4 (Or.inr (le_trans pXW (Nat.le_add_right _ _)))), ch1 i hi])
  have g6 := frame I (parentBfly N h B) s5 (wf_parentBfly N h B) hM5 zP (by decide)
    (parentBfly_nw N h B (.inr (by decide)))
  have a6 := frame I (parentBfly N h B) s5 (wf_parentBfly N h B) hM5 rA0 (by decide)
    (parentBfly_nw N h B (.inl rfl))
  rw [hA5] at a6
  have z6 := size_sem I (parentBfly N h B) s5
  generalize semXIR I (parentBfly N h B) s5 = s6 at x6 f6 hM6 g6 z6 a6
  have hE6 := hE5.trans_eq z6.symm
  obtain ⟨x7, f7, hM7a⟩ := parentFwd_sem I s6 hM6 hN64 (A := B + 4096 + 9 * 2 ^ ℓ) (tb := B) (h := h)
    (Y := fun i => if i < c then bflyRun point N 0 (h + 1) (fun i => Tf (q + c + i)) i else 0)
    hN hR3 (by rw [hc2]; exact pW64) (by rw [hc2]; exact le_trans pWE hE6)
    hB pBNN (Or.inl pBNNW) a6
    (fun v hv i hi => by rw [rdK_eq (f6 _ hR3 (Or.inl (htW v hv i hi))), tb5 v hv i hi])
    (fun i hi => by
      rw [hc2] at hi
      by_cases hic : i < c
      · rw [if_pos hic, x6 i hic]
      · have hic' := Nat.le_of_not_lt hic
        rw [if_neg hic, rdK_eq (f6 _ hR4 (Or.inr (Nat.add_le_add_left hic' _))),
          rdK_eq (back5 _ hR4 (Or.inr (le_trans pXW (Nat.le_add_right _ _)))),
          show B + 4096 + 9 * 2 ^ ℓ + i =
            B + 4096 + 9 * 2 ^ ℓ + c + (i - c) by rw [Nat.add_assoc _ c (i - c), Nat.add_sub_cancel' hic'],
          hz _ _ (y4 _ (Nat.sub_lt_left_of_lt_add hic' (hi.trans_eq (Nat.two_mul c))))])
  have g7a := frame I (parentFwd N h B) s6 (wf_parentFwd N h B) hM6 zP (by decide)
    (parentFwd_nw N h B (.inr (by decide)))
  have z7a := size_sem I (parentFwd N h B) s6
  generalize semXIR I (parentFwd N h B) s6 = s7a at x7 f7 hM7a g7a z7a
  rw [hc2] at x7 f7
  -- Trailing `.blk [.const rA0 (wA)]` and `decS zC3` of iteration 1
  have hM7b := inv_sem I (P := .blk [.const rA0 (toWord (wA B ℓ))]) (by simp +decide [WF, Prim.dst, rA0]) hM7a
  have k7b : ∀ r, r ≠ rA0 → rd (semXIR I (.blk [.const rA0 (toWord (wA B ℓ))]) s7a).M r = rd s7a.M r :=
    fun r hr => rdBlk_nw I _ _ (by simp [Prim.dst]; exact Ne.symm hr)
  have z7b := size_sem I (.blk [.const rA0 (toWord (wA B ℓ))]) s7a
  set s7 : St := decS zC3 (semXIR I (.blk [.const rA0 (toWord (wA B ℓ))]) s7a)
  have hM7 : Lvm.X.Inv s7.M := inv_decS hM7b (by decide)
  have z7 : s7.M.size = s6.M.size := by simp [s7, size_decS, z7b, z7a]
  have hE7 := hE6.trans_eq z7.symm
  have k7 : ∀ r, (256 ≤ r ∨ r = zP) → rd s7.M r = rd s7a.M r := fun r hr => by
    have hne : r ≠ zC3 ∧ r ≠ rA0 := by
      rcases hr with hr | rfl
      · simp only [zC3, rA0]; omega
      · simp only [zP, zC3, rA0]; decide
    exact (rd_decS hne.1.symm _).trans (k7b r hne.2)
  have xrow : ∀ i < 2 * c, rdK s7.M (B + 4096 + 7 * 2 ^ ℓ + i) = rdK s4.M (B + 4096 + 7 * 2 ^ ℓ + i) :=
    fun i hi => rdK_eq (by
      have hiW := Or.inl (b := B + 4096 + 9 * 2 ^ ℓ + 2 * c ≤ B + 4096 + 7 * 2 ^ ℓ + i)
        (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _) pXW)
      rw [k7 _ (Or.inl hR4), f7 _ hR4 hiW, f6 _ hR4 (hiW.imp_right (le_trans (Nat.add_le_add_left hcc _))),
        k5 _ (Or.inl hR4)])
  have wrow : ∀ i < 2 * c, rdK s7.M (B + 4096 + 9 * 2 ^ ℓ + i) = rdK s7a.M (B + 4096 + 9 * 2 ^ ℓ + i) :=
    fun i _ => rdK_eq (k7 _ (Or.inl hR4))
  have zP7 : rd s7.M zP = toWord (B + 4096 + 4 * 2 ^ ℓ + q) := by
    rw [k7 _ (Or.inr rfl), g7a, g6, k5 _ (Or.inr rfl), g4, g3, k2 _ (Or.inr rfl), y6, k0 _ (Or.inr rfl), hP]
  -- 9–10. the product
  set b9 : List Prim := [.op .or zA zP zP, .const zC (toWord (xA B ℓ)), .const zE (toWord (wA B ℓ)),
    .const zN2 (toWord (2 ^ (h + 2)))]
  have hM8 := inv_sem I (P := .blk b9) (by simp +decide [b9, WF, Prim.dst, zA, zC, zE, zN2]) hM7
  have z8 := size_sem I (.blk b9) s7
  have hs7 := hM7.1; simp only [regs] at hs7
  have k8 : ∀ r, (256 ≤ r ∨ r = zP) → rd (semXIR I (.blk b9) s7).M r = rd s7.M r := fun r hr => by
    refine rdBlk_nw I _ _ ?_
    intro p' hp'; simp only [b9, List.mem_cons, List.mem_nil_iff, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl <;> simp only [Prim.dst] <;>
      rcases hr with hr | rfl <;> simp only [zA, zC, zE, zN2, zP] <;> first | decide | exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) hr)
  have r8 : rd (semXIR I (.blk b9) s7).M zA = toWord (B + 4096 + 4 * 2 ^ ℓ + q) ∧
      rd (semXIR I (.blk b9) s7).M zC = toWord (B + 4096 + 7 * 2 ^ ℓ) ∧
      rd (semXIR I (.blk b9) s7).M zE = toWord (B + 4096 + 9 * 2 ^ ℓ) ∧
      rd (semXIR I (.blk b9) s7).M zN2 = toWord (2 * c) := by
    rw [semBlk]; simp only [b9, runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp (disch := first | decide | ((try simp only [size_set]); refine Nat.lt_of_lt_of_le (m := 256) (by decide) ?_; first | assumption | omega)) only
      [rd_set_self, rd_set_ne] <;> (try simp only [xA, wA])
    · rw [zP7]; exact BitVec.or_self
    · rw [hc2]
  generalize semXIR I (.blk b9) s7 = s8 at hM8 z8 k8 r8
  have hE8 := hE7.trans_eq z8.symm
  obtain ⟨a8, c8, e8, n8⟩ := r8
  rw [show (2 : ℕ) ^ (h + 2) = 2 * c from hc2]
  obtain ⟨p9, f9, g9, hM9⟩ := prodLoop_sem I s8 hM8 (p0 := B + 4096 + 4 * 2 ^ ℓ + q)
    (x := B + 4096 + 7 * 2 ^ ℓ) (w := B + 4096 + 9 * 2 ^ ℓ) (c := 2 * c) hc64
    hR4 hR3 hR3
    ⟨pA264, pX64, pW64⟩ (le_trans pAE hE8) (Or.inl pA2X) (Or.inl pA2W) a8 c8 e8 n8
  have z9 := size_sem I (.loopK zC2 zN2 (toWord (2 * c)) prodBody) s8
  generalize semXIR I (.loopK zC2 zN2 (toWord (2 * c)) prodBody) s8 = s9 at p9 f9 g9 hM9 z9
  -- 11. the next parent
  set b10 : List Prim := [.const zD (toWord (2 * c)), .op .add zP zP zD]
  have hM10 := inv_sem I (P := .blk b10) (by simp +decide [b10, WF, Prim.dst, zD, zP]) hM9
  have k10 : ∀ r, 256 ≤ r → rd (semXIR I (.blk b10) s9).M r = rd s9.M r := fun r hr => by
    refine rdBlk_nw I _ _ ?_
    intro p' hp'; simp only [b10, List.mem_cons, List.mem_nil_iff, or_false] at hp'
    rcases hp' with rfl | rfl <;> simp only [Prim.dst, zD, zP] <;> first | decide | exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) hr)
  have hs9 := hM9.1; simp only [regs] at hs9
  refine ⟨fun i hi => ?_, fun y hy hy2 => ?_, ?_, hM10⟩
  · rw [rdK_eq (k10 _ hR5), p9 i hi, rdK_eq (k8 _ (Or.inl hR4)),
      rdK_eq (k8 _ (Or.inl hR4)), xrow i hi, wrow i hi, x4 i hi, x7 i hi]
    have hdiv : (q + i) / 2 ^ (h + 2) = p := by
      rw [hc2, hqdef, hc2, Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity),
        Nat.div_eq_of_lt hi, Nat.zero_add]
    have hmod : (q + i) % 2 ^ (h + 2) = i := by
      rw [hc2, hqdef, hc2, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
    simp only [treeLevel, hdiv, hmod, ext, ← hqdef, ← hcdef]
  · simp only [regs] at hy
    have hy4 := hyW y hy2
    rw [k10 _ hy, f9 _ hy (hyA y hy2), k8 _ (Or.inl hy), k7 _ (Or.inl hy),
      f7 _ hy hy4, f6 _ hy (hy4.imp_right (le_trans (Nat.add_le_add_left hcc _))),
      back5 _ hy (hyX y hy2), y5 _ hy (hyXW y hy2), k0 _ (Or.inl hy)]
  · rw [semBlk]; simp only [b10, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | ((try simp only [size_set]); refine Nat.lt_of_lt_of_le (m := 256) (by decide) ?_; first | assumption | omega)) only
      [rd_set_self, rd_set_ne]
    rw [g9, k8 _ (Or.inr rfl), zP7, add_toWord]
    exact congrArg toWord (by ring)

theorem ext_congr (N h : ℕ) {A A' : ℕ → BF64} (hA : ∀ j < 2 ^ (h + 1), A j = A' j) :
    ext N h A = ext N h A' := by
  unfold ext
  congr 1
  funext i
  split_ifs with hi
  · rw [bflyRun_eq point N 0 (h + 1) A hi, bflyRun_eq point N 0 (h + 1) A' hi]
    exact coeffsAt_congr N (h + 1) 0 A A' hA i hi
  · rfl

theorem treeLevel_congr (N h p : ℕ) {T T' : ℕ → BF64}
    (hT : ∀ j < 2 ^ (h + 2), T (p * 2 ^ (h + 2) + j) = T' (p * 2 ^ (h + 2) + j)) {i : ℕ}
    (hi : i < 2 ^ (h + 2)) : treeLevel N h T (p * 2 ^ (h + 2) + i) = treeLevel N h T' (p * 2 ^ (h + 2) + i) := by
  have hc2 : 2 ^ (h + 2) = 2 * 2 ^ (h + 1) := by rw [pow_succ]; ring
  have hdiv : (p * 2 ^ (h + 2) + i) / 2 ^ (h + 2) = p := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hi, Nat.zero_add]
  simp only [treeLevel, hdiv]
  rw [ext_congr N h (A := fun j => T (p * 2 ^ (h + 2) + j)) (A' := fun j => T' (p * 2 ^ (h + 2) + j))
      (fun j hj => hT j (by omega)),
    ext_congr N h (A := fun j => T (p * 2 ^ (h + 2) + 2 ^ (h + 1) + j))
      (A' := fun j => T' (p * 2 ^ (h + 2) + 2 ^ (h + 1) + j))
      (fun j hj => by rw [Nat.add_assoc]; exact hT _ (by omega))]

theorem tLevelIR_sem (I : Array Word) (s : St) (hM : Lvm.X.Inv s.M) {N ℓ B h : ℕ}
    {Tf : ℕ → BF64} (hN : h + 2 ≤ N) (hN64 : N ≤ 64) (hh : h < ℓ) (hB : regs ≤ B)
    (hsz : fdEnd B ℓ ≤ s.M.size) (h64 : fdEnd B ℓ < 2 ^ 64)
    (hW : ∀ v < N, ∀ i < N, rdK s.M (tbA B + N * v + i) = (wRow point N v).getD i 0)
    (hT : ∀ i < 2 ^ (ℓ + 1), rdK s.M (tA B ℓ + i) = Tf i) :
    (∀ i < 2 ^ (ℓ + 1), rdK (semXIR I (tLevelIRS N ℓ B h) s).M (tA B ℓ + i) = treeLevel N h Tf i) ∧
    (∀ y, regs ≤ y → (y < tA B ℓ ∨ (tA B ℓ + 2 ^ (ℓ + 1) ≤ y ∧ y < xA B ℓ) ∨ fdEnd B ℓ ≤ y) →
      rd (semXIR I (tLevelIRS N ℓ B h) s).M y = rd s.M y) ∧
    Lvm.X.Inv (semXIR I (tLevelIRS N ℓ B h) s).M := by
  have hs := hM.1
  simp only [regs] at hs hB
  have hNN := NN_le hN64
  have hPP : 2 ^ (ℓ - h - 1) * 2 ^ (h + 2) = 2 ^ (ℓ + 1) := by
    rw [← pow_add]; exact congrArg (2 ^ ·) (by omega)
  have hn2 : 2 ^ (ℓ + 1) = 2 * 2 ^ ℓ := by rw [pow_succ]; ring
  simp only [fdEnd, tA, xA, tbA] at hsz h64 hW hT ⊢
  rw [tLevelIRS, semXIR_seq]
  set b0 : List Prim := [.const zP (toWord (tA B ℓ)), .const zN1 (toWord (2 ^ (ℓ - h - 1)))]
  have hM0 := inv_sem I (P := .blk b0) (by simp +decide [b0, WF, Prim.dst, zP, zN1]) hM
  have z0 := size_sem I (.blk b0) s
  have k0 : ∀ r, 256 ≤ r → rd (semXIR I (.blk b0) s).M r = rd s.M r := fun r hr => by
    refine rdBlk_nw I _ s ?_
    intro p' hp'; simp only [b0, List.mem_cons, List.mem_nil_iff, or_false] at hp'
    rcases hp' with rfl | rfl <;> simp only [Prim.dst, zP, zN1] <;> first | decide | exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) hr)
  have hPlt : 2 ^ (ℓ - h - 1) < 2 ^ 64 := by
    have : 2 ^ (ℓ - h - 1) ≤ 2 ^ (ℓ - h - 1) * 2 ^ (h + 2) := Nat.le_mul_of_pos_right _ (by positivity)
    omega
  have r0 : rd (semXIR I (.blk b0) s).M zP = toWord (B + 4096 + 4 * 2 ^ ℓ + 0 * 2 ^ (h + 2)) ∧
      rd (semXIR I (.blk b0) s).M zN1 = toWord (2 ^ (ℓ - h - 1)) := by
    rw [semBlk]; simp only [b0, runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_⟩ <;>
    simp (disch := first | decide | ((try simp only [size_set]); refine Nat.lt_of_lt_of_le (m := 256) (by decide) ?_; first | assumption | omega)) only
      [rd_set_self, rd_set_ne]
    simp [tA]
  generalize semXIR I (.blk b0) s = s0 at hM0 z0 k0 r0
  obtain ⟨p0, n0⟩ := r0
  let Tp : ℕ → ℕ → BF64 := fun p i => if i < p * 2 ^ (h + 2) then treeLevel N h Tf i else Tf i
  let R : ℕ → Mem → Prop := fun p M =>
    rd M zP = toWord (B + 4096 + 4 * 2 ^ ℓ + p * 2 ^ (h + 2)) ∧
    (∀ i < 2 ^ (ℓ + 1), rdK M (B + 4096 + 4 * 2 ^ ℓ + i) = Tp p i) ∧
    (∀ y, 256 ≤ y → (y < B + 4096 + 4 * 2 ^ ℓ ∨ (B + 4096 + 4 * 2 ^ ℓ + 2 ^ (ℓ + 1) ≤ y ∧
      y < B + 4096 + 7 * 2 ^ ℓ) ∨ B + 4096 + 11 * 2 ^ ℓ ≤ y) → rd M y = rd s.M y)
  have hR : ∀ j (M M' : Mem), (∀ i, i ≠ zC1 → i ≠ cTmp → rd M' i = rd M i) → R j M → R j M' := by
    rintro j M M' hMM ⟨r1, r2, r3⟩
    have hy : ∀ y, 256 ≤ y → y ≠ zC1 ∧ y ≠ cTmp := fun y hy => by simp only [zC1, cTmp]; (clear h64 hPlt; omega)
    refine ⟨by rw [hMM _ (by decide) (by decide), r1], fun i hi => ?_, fun y hy' hy2 => ?_⟩
    · rw [← r2 i hi]; have hv : 256 ≤ B + 4096 + 4 * 2 ^ ℓ + i :=
        Nat.le_add_right_of_le (Nat.le_add_right_of_le (Nat.le_add_right_of_le hB))
      exact rdK_eq (hMM _ (hy _ hv).1 (hy _ hv).2)
    · rw [hMM _ (hy _ hy').1 (hy _ hy').2, r3 y hy' hy2]
  have h0 : R 0 s0.M := ⟨p0, fun i hi => by
      simp only [Tp, Nat.zero_mul, Nat.not_lt_zero, if_false]
      rw [← hT i hi]; exact rdK_eq (k0 _ (Nat.le_add_right_of_le (Nat.le_add_right_of_le (Nat.le_add_right_of_le hB)))), fun y hy _ => k0 y hy⟩
  have hb : ∀ p (s' : St), p < 2 ^ (ℓ - h - 1) → Lvm.X.Inv s'.M → s'.M.size = s0.M.size → R p s'.M →
      Lvm.X.Inv (semXIR I (parentBodyS N ℓ B h) s').M ∧ R (p + 1) (semXIR I (parentBodyS N ℓ B h) s').M := by
    rintro p s' hp i1 i2 ⟨r1, r2, r3⟩
    have hp' : (p + 1) * 2 ^ (h + 2) ≤ 2 ^ (ℓ + 1) := by
      rw [← hPP]; exact Nat.mul_le_mul_right _ hp
    have hq : p * 2 ^ (h + 2) + 2 ^ (h + 2) ≤ 2 ^ (ℓ + 1) := by
      have := hp'; rw [Nat.add_mul, one_mul] at this; exact this
    obtain ⟨q1, q2, q3, q4⟩ := parentBody_sem I s' i1 (N := N) (ℓ := ℓ) (B := B) (h := h) (p := p)
      (Tf := Tp p) hN hN64 hh (by simp only [regs]; (clear h64 hPlt; omega))
      (by simp only [fdEnd]; (clear h64 hPlt; omega)) (by simp only [fdEnd]; omega) hp' (by simpa [tA] using r1)
      (fun v hv i hi => by
        have : N * v + i < 4096 := by
          have := Nat.mul_le_mul_left N (show v + 1 ≤ N by (clear h64 hPlt; omega)); rw [Nat.mul_succ] at this; (clear h64 hPlt; omega)
        rw [tbA, ← hW v hv i hi]; exact rdK_eq (r3 _ (by omega) (by (clear h64 hPlt; omega))))
      (fun i hi => by simpa [tA] using r2 i hi)
    simp only [tA, xA, fdEnd] at q1 q2 q3
    refine ⟨q4, by simpa using q3, fun i hi => ?_, fun y hy hy2 => ?_⟩
    · simp only [Tp]
      by_cases g1 : i < p * 2 ^ (h + 2)
      · rw [if_pos (Nat.lt_of_lt_of_le g1 (Nat.mul_le_mul_right _ (Nat.le_succ p))),
          rdK_eq (q2 _ (by simp only [regs]; (clear h64 hPlt; omega)) (Or.inl (by (clear h64 hPlt; omega)))), r2 i hi]
        simp only [Tp, if_pos g1]
      by_cases g2 : i < (p + 1) * 2 ^ (h + 2)
      · rw [if_pos g2]
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 g1)
        have hj : j < 2 ^ (h + 2) := by rw [Nat.add_mul, one_mul] at g2; (clear h64 hPlt; omega)
        rw [← Nat.add_assoc, q1 j hj]
        refine treeLevel_congr N h p (fun j' hj' => ?_) hj
        simp only [Tp, if_neg (show ¬ (p * 2 ^ (h + 2) + j' < p * 2 ^ (h + 2)) by (clear h64 hPlt; omega))]
      · rw [if_neg g2, rdK_eq (q2 _ (by simp only [regs]; (clear h64 hPlt; omega)) (Or.inr (Or.inl ⟨by (clear h64 hPlt; omega), by (clear h64 hPlt; omega)⟩))),
          r2 i hi]
        simp only [Tp, if_neg g1]
    · rw [q2 y (by simp only [regs]; (clear h64 hPlt; omega)) (by
        rcases hy2 with h1 | ⟨h1, h2⟩ | h1
        · left; (clear h64 hPlt; omega)
        · right; left; constructor <;> (clear h64 hPlt; omega)
        · right; right; (clear h64 hPlt; omega)), r3 y hy hy2]
  have hfin := loopK_gen I (parentBodyS N ℓ B h) s0 hM0 (by decide) (by decide) (by decide) n0 hPlt R hR h0
    (fun j s' hj i1 i2 i3 => hb j s' hj i1 i2 i3)
  obtain ⟨⟨_, f2, f3⟩, f4, _⟩ := hfin
  refine ⟨fun i hi => ?_, fun y hy hy2 => ?_, f4⟩
  · rw [f2 i hi]; simp only [Tp, hPP, if_pos hi]
  · simp only [regs] at hy
    exact f3 y hy hy2

theorem treeIR_sem (I : Array Word) {N ℓ B : ℕ} {S : List ℕ} (hN : ℓ + 1 ≤ N) (hN64 : N ≤ 64)
    (hB : regs ≤ B) : ∀ h ≤ ℓ, ∀ (s : St), Lvm.X.Inv s.M → fdEnd B ℓ ≤ s.M.size → fdEnd B ℓ < 2 ^ 64 →
    (∀ v < N, ∀ i < N, rdK s.M (tbA B + N * v + i) = (wRow point N v).getD i 0) →
    (∀ i < 2 ^ (ℓ + 1), rdK s.M (tA B ℓ + i) = lam N S 0 i) →
    (∀ i < 2 ^ (ℓ + 1), rdK (semXIR I (treeIRS N ℓ B h) s).M (tA B ℓ + i) = lam N S h i) ∧
    (∀ y, regs ≤ y → (y < tA B ℓ ∨ (tA B ℓ + 2 ^ (ℓ + 1) ≤ y ∧ y < xA B ℓ) ∨ fdEnd B ℓ ≤ y) →
      rd (semXIR I (treeIRS N ℓ B h) s).M y = rd s.M y) ∧
    Lvm.X.Inv (semXIR I (treeIRS N ℓ B h) s).M ∧ (semXIR I (treeIRS N ℓ B h) s).M.size = s.M.size
  | 0, _, s, hM, _, _, _, hT => ⟨hT, fun _ _ _ => rfl, hM, rfl⟩
  | h + 1, hh, s, hM, hsz, h64, hW, hT => by
    obtain ⟨t1, t2, t3, t4⟩ := treeIR_sem I hN hN64 hB h (by omega) s hM hsz h64 hW hT
    rw [treeIRS, semXIR_seq]
    have hNN := NN_le hN64
    simp only [regs] at hB
    obtain ⟨u1, u2, u3⟩ := tLevelIR_sem I (semXIR I (treeIRS N ℓ B h) s) t3 (N := N) (ℓ := ℓ) (B := B)
      (h := h) (Tf := lam N S h) (by omega) hN64 (by omega) (by simp only [regs]; omega)
      (by rw [t4]; exact hsz) h64
      (fun v hv i hi => by
        have : N * v + i < 4096 := by
          have := Nat.mul_le_mul_left N (show v + 1 ≤ N by omega); rw [Nat.mul_succ] at this; omega
        rw [← hW v hv i hi]
        exact rdK_eq (t2 _ (by simp only [regs, tbA]; omega) (Or.inl (by simp only [tbA, tA]; omega))))
      t1
    exact ⟨u1, fun y hy hy2 => (u2 y hy hy2).trans (t2 y hy hy2), u3, by rw [size_sem, t4]⟩

private theorem hasOutF_bflyRange (N ℓ k cnt : ℕ) : hasOutF (NTT.bflyRange N ℓ k cnt) = false := by
  unfold NTT.bflyRange; split
  · rfl
  · unfold NTT.lvlStepK; split <;>
      simp [hasOutF, lvlNStep, levelNIR, pairNBody, alphaNIR, alphaScanBit, arithIR, addK, mulK,
        NTT.levelBlockNIR, NTT.blockNBody, NTT.pairStepBody]

private theorem hasOutF_fwdRange (N ℓ k cnt : ℕ) : hasOutF (NTT.fwdRange N ℓ k cnt) = false := by
  unfold NTT.fwdRange; split
  · rfl
  · unfold NTT.fStepK; split <;>
      simp [hasOutF, fStepN, flevelNIR, fpairNBody, alphaNIR, alphaScanBit, farithIR, addK, mulK,
        NTT.flevelBlockNIR, NTT.fblockNBody, NTT.fpairStepBody]

private theorem hasOutF_parentBfly (N h tb : ℕ) : hasOutF (parentBfly N h tb) = false := by
  unfold parentBfly; split
  · simp [NTT.bfly16NIR, hasOutF, hasOutF_bflyRange]
  · simp [NTT.bflyTightNIR, hasOutF, hasOutF_bflyRange]

private theorem hasOutF_parentFwd (N h tb : ℕ) : hasOutF (parentFwd N h tb) = false := by
  unfold parentFwd; split
  · simp [NTT.fwd16NIR, hasOutF, hasOutF_fwdRange]
  · simp [NTT.fwdTightNIR, hasOutF, hasOutF_fwdRange]

private theorem hasOutF_treeIRS (N ℓ B : ℕ) : ∀ h, hasOutF (treeIRS N ℓ B h) = false
  | 0 => rfl
  | h + 1 => by
    simp [treeIRS, tLevelIRS, parentBodyS, parentExtStep, copyBody, prodBody, mulK,
      hasOutF, hasOutF_treeIRS N ℓ B h, hasOutF_parentBfly, hasOutF_parentFwd]

theorem lamIR_o (I : Array Word) (N ℓ m B : ℕ) (s : St) : (semXIR I (lamIR N ℓ m B) s).o = s.o := by
  refine sem_oF I _ s ?_
  simp [lamIR, hasOutF, hasOutF_treeIRS, NTT.wtabNIR, NTT.row0NIR, NTT.row0Body, rowNIR, rowNBody, mulK, invK,
    leavesIR, leafBody, dummiesIR, dummyBody, invsIR, invBody, NTT.rowFirst, copyPoint, basis_hasOutF]

theorem lamIR_sem (I : Array Word) (s : St) (hM : Lvm.X.Inv s.M) {N ℓ B : ℕ} {S : List ℕ}
    (hN : ℓ + 1 ≤ N) (hN64 : N ≤ 64) (hB : regs ≤ B) (hsz : fdEnd B ℓ ≤ s.M.size)
    (h64 : fdEnd B ℓ < 2 ^ 64) (hm : S.length ≤ 2 ^ ℓ) (hSn : ∀ j ∈ S, j < 2 ^ ℓ)
    (hS : ∀ i < S.length, rd s.M (sA B + i) = toWord (S.getD i 0)) :
    LamOk N ℓ B S (semXIR I (lamIR N ℓ S.length B) s).M ∧ Lvm.X.Inv (semXIR I (lamIR N ℓ S.length B) s).M ∧
    (semXIR I (lamIR N ℓ S.length B) s).o = s.o ∧
    ∀ x, regs ≤ x → (x < B ∨ (sA B ≤ x ∧ x < tA B ℓ) ∨ fdEnd B ℓ ≤ x) →
      rd (semXIR I (lamIR N ℓ S.length B) s).M x = rd s.M x := by
  have hs := hM.1
  have hB' := hB
  simp only [regs] at hs hB'
  have hNN := NN_le hN64
  have hN1 : 1 ≤ N := by (clear h64; omega)
  have hn2 : 2 ^ (ℓ + 1) = 2 * 2 ^ ℓ := by rw [pow_succ]; ring
  have hfd : fdEnd B ℓ = B + 4096 + 11 * 2 ^ ℓ := rfl
  have hto := lamIR_o I N ℓ S.length B s
  refine (fun (h : _ ∧ _ ∧ _) => ⟨h.1, h.2.1, hto, h.2.2⟩) ?_
  rw [lamIR, semXIR_seq]; (try rw [semXIR_seq]); (try rw [semXIR_seq]); (try rw [semXIR_seq])
  all_goals
    obtain ⟨w1, w2, w3, w4⟩ := NTT.wtabNIR_sem I s hM hN64 hN1 (tb := tbA B) hB (by simp only [tbA]; omega)
      (by simp only [tbA]; omega)
    generalize semXIR I (NTT.wtabNIR N (tbA B)) s = s1 at w1 w2 w3 w4
    obtain ⟨l1, l2, l3⟩ := leavesIR_sem I s1 w3 hB (by rw [w4]; exact hsz) h64
    have z2 := size_sem I (leavesIR ℓ B) s1
    generalize semXIR I (leavesIR ℓ B) s1 = s2 at l1 l2 l3 z2
    have hS2 : ∀ i < S.length, rd s2.M (sA B + i) = toWord (S.getD i 0) := fun i hi => by
      rw [l2 _ (by simp only [regs, sA]; (clear h64; omega)) (Or.inl (by simp only [sA, tA]; (clear h64; omega))),
        w2 _ (by simp only [regs, sA]; (clear h64; omega)) (Or.inr (by simp only [sA, tbA]; (clear h64; omega))), hS i hi]
    obtain ⟨d1, d2, d3⟩ := dummiesIR_sem I s2 l3 hB (by rw [z2, w4]; exact hsz) h64 hm hSn hS2 l1
    have z3 := size_sem I (dummiesIR ℓ S.length B) s2
    generalize semXIR I (dummiesIR ℓ S.length B) s2 = s3 at d1 d2 d3 z3
    have tb3 : ∀ v < N, ∀ i < N, rdK s3.M (tbA B + N * v + i) = (wRow point N v).getD i 0 :=
      fun v hv i hi => by
        have : N * v + i < 4096 := by
          have := Nat.mul_le_mul_left N (show v + 1 ≤ N by (clear h64; omega)); rw [Nat.mul_succ] at this; (clear h64; omega)
        rw [rdK_eq (d2 _ (by simp only [regs, tbA]; (clear h64; omega)) (Or.inl (by simp only [tbA, tA]; (clear h64; omega)))),
          rdK_eq (l2 _ (by simp only [regs, tbA]; (clear h64; omega)) (Or.inl (by simp only [tbA, tA]; (clear h64; omega)))),
          w1 v hv i hi]
    obtain ⟨t1, t2, t3, t4⟩ := treeIR_sem I (S := S) hN hN64 hB ℓ le_rfl s3 d3
      (by rw [z3, z2, w4]; exact hsz) h64 tb3 (fun i hi => by rw [d1 i hi]; rfl)
    generalize semXIR I (treeIRS N ℓ B ℓ) s3 = s4 at t1 t2 t3 t4
    obtain ⟨v1, v2, v3⟩ := invsIR_sem I s4 t3 hB (by rw [t4, z3, z2, w4]; exact hsz) h64
  refine ⟨?_, ?_, ?_⟩
  · -- `LamOk`
    refine ⟨fun v hv i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun j hj => ?_⟩
    · have : N * v + i < 4096 := by
        have := Nat.mul_le_mul_left N (show v + 1 ≤ N by (clear h64; omega)); rw [Nat.mul_succ] at this; (clear h64; omega)
      rw [rdK_eq (v2 _ (by simp only [regs, tbA]; (clear h64; omega)) (Or.inl (by simp only [tbA, iA]; (clear h64; omega)))),
        rdK_eq (t2 _ (by simp only [regs, tbA]; (clear h64; omega)) (Or.inl (by simp only [tbA, tA]; (clear h64; omega)))),
        tb3 v hv i hi]
    · rw [v2 _ (by simp only [regs, sA]; (clear h64; omega)) (Or.inl (by simp only [sA, iA]; (clear h64; omega))),
        t2 _ (by simp only [regs, sA]; (clear h64; omega)) (Or.inl (by simp only [sA, tA]; (clear h64; omega))),
        d2 _ (by simp only [regs, sA]; (clear h64; omega)) (Or.inl (by simp only [sA, tA]; (clear h64; omega))), hS2 i hi]
    · rw [rdK_eq (v2 _ (by simp only [regs, tA]; (clear h64; omega)) (Or.inl (by simp only [tA, iA]; (clear h64; omega)))), t1 i hi]
    · rw [v1 j hj, show tA B ℓ + 2 ^ ℓ + j = tA B ℓ + (2 ^ ℓ + j) by ring, t1 _ (by (clear h64; omega))]
  · exact v3
  · intro x hx hx2
    simp only [regs] at hx
    have hx3 : x < tbA B ∨ tbA B + N * N ≤ x := by
      rcases hx2 with h1 | h1 | h1
      · left; simp only [tbA]; (clear h64; omega)
      · right; simp only [tbA, sA] at *; (clear h64; omega)
      · right; simp only [tbA, fdEnd] at *; (clear h64; omega)
    rw [v2 x (by simp only [regs]; (clear h64; omega)) (by simp only [iA, sA, tA, fdEnd] at *; (clear h64; omega)),
      t2 x (by simp only [regs]; (clear h64; omega)) (by simp only [xA, sA, tA, fdEnd] at *; (clear h64; omega)),
      d2 x (by simp only [regs]; (clear h64; omega)) (by simp only [sA, tA, fdEnd] at *; (clear h64; omega)),
      l2 x (by simp only [regs]; (clear h64; omega)) (by simp only [sA, tA, fdEnd] at *; (clear h64; omega)),
      w2 x (by simp only [regs]; (clear h64; omega)) hx3]

end Lvm6.Subfield32.FD
end BroadSubfield32FDLam

section BroadSubfield32FDLane
set_option autoImplicit false
set_option maxRecDepth 6000
namespace Lvm6.Subfield32.FD
open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Lvm6.Subfield32.Machine
attribute [local irreducible] entryK storeM
theorem synBody_semL (I : Array Word) (s' : St) (i1 : Lvm.X.Inv s'.M) {ℓ B i j : ℕ} {a b : BF64}
    (hB : 256 ≤ B) (hsz : B + 4096 + 11 * 2 ^ ℓ ≤ s'.M.size) (h64 : B + 4096 + 11 * 2 ^ ℓ < 2 ^ 64)
    (hi : i < 2 ^ ℓ) (hj : j < 2 ^ ℓ) (r1 : rd s'.M zC = toWord (B + 4096 + i))
    (v1 : rd s'.M (B + 4096 + i) = toWord j)
    (hyj : rdK s'.M (B + 4096 + 2 ^ ℓ + j) = a) (hTj : rdK s'.M (B + 4096 + 4 * 2 ^ ℓ + j) = b) :
    Lvm.X.Inv (semXIR I (synBody ℓ B) s').M ∧
    rd (semXIR I (synBody ℓ B) s').M zC = toWord (B + 4096 + (i + 1)) ∧
    rdK (semXIR I (synBody ℓ B) s').M zS0 = rdK s'.M zS0 + a * b ∧
    rdK (semXIR I (synBody ℓ B) s').M zS1 = rdK s'.M zS1 + a * b * point j ∧
    rdK (semXIR I (synBody ℓ B) s').M (B + 4096 + 2 * 2 ^ ℓ + j) = a * b ∧
    (∀ x, regs ≤ x → x ≠ B + 4096 + 2 * 2 ^ ℓ + j → rd (semXIR I (synBody ℓ B) s').M x = rd s'.M x) := by
  have hs' := i1.1
  simp only [regs] at hs'
  have hR4 : ∀ {k1 k2 k3 : ℕ}, regs ≤ B + k1 + k2 + k3 :=
    Nat.le_add_right_of_le (Nat.le_add_right_of_le (Nat.le_add_right_of_le hB))
  have rE : 256 ≤ B + 4096 + 2 * 2 ^ ℓ + j := hR4
  have hEn : ∀ {u : ℕ}, u < 256 → u ≠ B + 4096 + 2 * 2 ^ ℓ + j := fun hu => Nat.ne_of_lt (Nat.lt_of_lt_of_le hu rE)
  rw [synBody, semXIR_seq]
  simp only [yA, tA, gA]
  -- s1: zI := S[i]
  obtain ⟨c1, hM1⟩ := load_hp I s' i1 (d := zI) (p := zC) (by decide) (by decide) r1 (by omega)
  have z1 := size_sem I (.load zI zC) s'
  generalize semXIR I (.load zI zC) s' = s1 at c1 hM1 z1 ⊢
  have hI1 : rd s1.M zI = toWord j := by rw [c1, if_pos rfl, v1]
  rw [semXIR_seq]
  -- s2: the addresses
  set b2 : List Prim := [.const zD (toWord (B + 4096 + 2 ^ ℓ)), .op .add zA zD zI,
    .const zD (toWord (B + 4096 + 4 * 2 ^ ℓ)), .op .add zB zD zI,
    .const zD (toWord (B + 4096 + 2 * 2 ^ ℓ)), .op .add zE zD zI]
  have hM2 := inv_sem I (P := .blk b2) (by simp +decide [b2, WF, Prim.dst, zD, zA, zB, zE]) hM1
  have e2 : ∀ r, r ≠ zD → r ≠ zA → r ≠ zB → r ≠ zE → rd (semXIR I (.blk b2) s1).M r = rd s1.M r :=
    fun r h1 h2 h3 h4 => rdBlk_nw I _ _ (by
      simp [b2, Prim.dst, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4])
  have hz1 := hM1.1; simp only [regs] at hz1
  have t2 : rd (semXIR I (.blk b2) s1).M zA = toWord (B + 4096 + 2 ^ ℓ + j) ∧
      rd (semXIR I (.blk b2) s1).M zB = toWord (B + 4096 + 4 * 2 ^ ℓ + j) ∧
      rd (semXIR I (.blk b2) s1).M zE = toWord (B + 4096 + 2 * 2 ^ ℓ + j) := by
    rw [semBlk]; simp only [b2, runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, ?_⟩ <;>
    simp (disch := first | decide | ((try simp only [size_set]); refine Nat.lt_of_lt_of_le (m := 256) (by decide) ?_; first | assumption | omega)) only
      [rd_set_self, rd_set_ne] <;> rw [hI1, add_toWord]
  have z2 := size_sem I (.blk b2) s1
  generalize semXIR I (.blk b2) s1 = s2 at hM2 e2 t2 z2 ⊢
  rw [semXIR_seq]
  -- s3: zU := y_j
  obtain ⟨c3, hM3⟩ := load_hp I s2 hM2 (d := zU) (p := zA) (by decide) (by decide) t2.1 (by omega)
  have z3 := size_sem I (.load zU zA) s2
  generalize semXIR I (.load zU zA) s2 = s3 at c3 hM3 z3 ⊢
  rw [semXIR_seq]
  -- s4: zV := Λ_j
  obtain ⟨c4, hM4⟩ := load_hp I s3 hM3 (d := zV) (p := zB) (by decide) (by decide)
    (by rw [c3, if_neg (by decide)]; exact t2.2.1) (by omega)
  have z4 := size_sem I (.load zV zB) s3
  generalize semXIR I (.load zV zB) s3 = s4 at c4 hM4 z4 ⊢
  -- heap through s1 … s4
  have hh2 : ∀ x, regs ≤ x → rd s2.M x = rd s'.M x := fun x hx => by
    have h := regs_neL hx
    rw [e2 _ h.2.2.2.2.2.2.2.2.2.2.2.1 h.2.1 h.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.1, c1, if_neg h.1]
  have hh3 : ∀ x, regs ≤ x → rd s3.M x = rd s'.M x := fun x hx => by
    rw [c3, if_neg (regs_neL hx).2.2.2.2.2.1, hh2 x hx]
  have hh4 : ∀ x, regs ≤ x → rd s4.M x = rd s'.M x := fun x hx => by
    rw [c4, if_neg (regs_neL hx).2.2.2.2.2.2.1, hh3 x hx]
  have u4 : rdK s4.M zU = a := by
    rw [rdK, c4, if_neg (by decide), c3, if_pos rfl, ← rdK,
      rdK_eq (hh2 _ hR4),
      hyj]
  have v4 : rdK s4.M zV = b := by
    rw [rdK, c4, if_pos rfl, ← rdK, rdK_eq (hh3 _ hR4),
      hTj]
  rw [semXIR_seq]
  -- s5: zW := y_j Λ_j
  have w5 := mulK_sem (I := I) (s := s4) hM4 (d := zW) (a := zU) (b := zV) (by decide) (by decide)
    (by decide) (by decide)
  have e5 : ∀ r, (r < 5 ∨ 9 ≤ r) → r ≠ zW → rd (semXIR I (mulK zW zU zV) s4).M r = rd s4.M r :=
    fun r h1 h2 => by rw [mulK, sem_blk]; exact mulKC_frame zW zU zV h1 h2 s4.M
  have hM5 := inv_sem I (wf_mulK zW zU zV (by decide)) hM4
  have z5 := size_sem I (mulK zW zU zV) s4
  rw [u4, v4] at w5
  generalize semXIR I (mulK zW zU zV) s4 = s5 at w5 e5 hM5 z5 ⊢
  rw [semXIR_seq]
  -- s6: G[j] := zW
  have zE5 : rd s5.M zE = toWord (B + 4096 + 2 * 2 ^ ℓ + j) := by
    rw [e5 _ (by decide) (by decide), c4, if_neg (by decide), c3, if_neg (by decide), t2.2.2]
  have hsz5 : s5.M.size = s'.M.size := by
    rw [z5, z4, z3, z2, z1]
  obtain ⟨c6, hM6⟩ := store_hp I s5 hM5 (p := zE) (v := zW) (by decide) (by decide) zE5
    rE (by omega) (by omega)
  generalize semXIR I (.store zE zW) s5 = s6 at c6 hM6 ⊢
  rw [semXIR_seq]
  -- s7: s₀ += zW
  set b7 : List Prim := [.op .xor zS0 zS0 zW]
  have hM7 := inv_sem I (P := .blk b7) (by simp +decide [b7, WF, Prim.dst, zS0]) hM6
  have e7 : ∀ r, r ≠ zS0 → rd (semXIR I (.blk b7) s6).M r = rd s6.M r :=
    fun r h1 => rdBlk_nw I _ _ (by simp [b7, Prim.dst]; exact Ne.symm h1)
  have hz6 := hM6.1; simp only [regs] at hz6
  have t7 : rd (semXIR I (.blk b7) s6).M zS0 = rd s6.M zS0 ^^^ rd s6.M zW := by
    rw [semBlk]; simp only [b7, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | ((try simp only [size_set]); refine Nat.lt_of_lt_of_le (m := 256) (by decide) ?_; first | assumption | omega)) only [rd_set_self]
    rfl
  generalize semXIR I (.blk b7) s6 = s7 at hM7 e7 t7 ⊢
  rw [semXIR_seq]
  -- s8: zU := zW · point j
  have u8 := mulPoint_eq I s7 hM7
  have e8 : ∀ r, (r < 5 ∨ 9 ≤ r) → r ≠ zU → rd (semXIR I mulPoint s7).M r = rd s7.M r :=
    fun r hr hne => mulPoint_frame r hr hne I s7 hM7
  have hM8 := inv_sem I mulPoint_wf hM7
  have zW7 : rdK s7.M zW = a * b := by
    rw [rdK, e7 _ (by decide), c6 _ (by decide), if_neg (hEn (by decide)), ← rdK, w5]
  have zI7 : (rd s7.M zI).toNat = j := by
    rw [e7 _ (by decide), c6 _ (by decide), if_neg (hEn (by decide)),
      e5 _ (by decide) (by decide), c4, if_neg (by decide), c3, if_neg (by decide),
      e2 _ (by decide) (by decide) (by decide) (by decide), hI1, toNat_toWord (by omega)]
  rw [zW7, zI7] at u8
  generalize semXIR I mulPoint s7 = s8 at u8 e8 hM8 ⊢
  -- s9: s₁ += zU, zC += 1
  set b9 : List Prim := [.op .xor zS1 zS1 zU, .op .add zC zC cOne]
  have hM9 := inv_sem I (P := .blk b9) (by simp +decide [b9, WF, Prim.dst, zS1, zC]) hM8
  have e9 : ∀ r, r ≠ zS1 → r ≠ zC → rd (semXIR I (.blk b9) s8).M r = rd s8.M r :=
    fun r h1 h2 => rdBlk_nw I _ _ (by simp [b9, Prim.dst]; exact ⟨Ne.symm h1, Ne.symm h2⟩)
  have hz8 := hM8.1; simp only [regs] at hz8
  have hone : rd s8.M cOne = 1 := hM8.2 0 (by decide)
  -- the registers' path back to `s'`
  have back : ∀ r, r ≠ zI → r ≠ zA → r ≠ zB → r ≠ zE → r ≠ zD → r ≠ zU → r ≠ zV → r ≠ zW →
      r ≠ zS0 → r ≠ cTmp → (r < 5 ∨ 9 ≤ r) → r ≠ B + 4096 + 2 * 2 ^ ℓ + j → rd s8.M r = rd s'.M r := by
    intro r h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    rw [e8 _ h11 h6, e7 _ h9, c6 _ h10, if_neg h12, e5 _ h11 h8, c4, if_neg h7, c3, if_neg h6,
      e2 _ h5 h2 h3 h4, c1, if_neg h1]
  have q1 : rd s6.M zS0 = rd s'.M zS0 := by
    rw [c6 _ (by decide), if_neg (hEn (by decide)), e5 _ (by decide) (by decide), c4,
      if_neg (by decide), c3, if_neg (by decide), e2 _ (by decide) (by decide) (by decide) (by decide),
      c1, if_neg (by decide)]
  have q2 : rdK s6.M zW = a * b := by
    rw [rdK, c6 _ (by decide), if_neg (hEn (by decide)), ← rdK, w5]
  refine ⟨hM9, ?_, ?_, ?_, ?_, fun x hx hxj => ?_⟩
  · rw [semBlk]; simp only [b9, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | ((try simp only [size_set]); refine Nat.lt_of_lt_of_le (m := 256) (by decide) ?_; first | assumption | omega)) only
      [rd_set_self, rd_set_ne]
    rw [hone, back _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (hEn (by decide)),
      r1, add_one_toWord]
    rfl
  · rw [rdK, e9 _ (by decide) (by decide), e8 _ (by decide) (by decide), t7, wK_xor, ← rdK, ← rdK,
      rdK_eq q1, q2]
  · rw [rdK, semBlk]; simp only [b9, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | ((try simp only [size_set]); refine Nat.lt_of_lt_of_le (m := 256) (by decide) ?_; first | assumption | omega)) only
      [rd_set_self, rd_set_ne]
    rw [eval_xor, wK_xor, ← rdK, ← rdK, u8, rdK_eq (back _ (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (hEn (by decide)))]
  · obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17⟩ :=
      regs_neL (show regs ≤ B + 4096 + 2 * 2 ^ ℓ + j from rE)
    rw [rdK_eq (e9 _ n10 n4), rdK_eq (e8 _ n16 n6), rdK_eq (e7 _ n9), rdK, c6 _ n15, if_pos rfl,
      ← rdK, w5]
  · obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17⟩ :=
      regs_neL hx
    rw [e9 _ n10 n4]
    exact back _ n1 n2 n3 n13 n12 n6 n7 n8 n9 n15 n16 hxj

theorem synIR_sem (I : Array Word) (s : St) (hM : Lvm.X.Inv s.M) {ℓ B : ℕ} {S : List ℕ}
    {y L : ℕ → BF64} (hB : regs ≤ B) (hsz : fdEnd B ℓ ≤ s.M.size) (h64 : fdEnd B ℓ < 2 ^ 64)
    (hm : S.length ≤ 2 ^ ℓ) (hSn : ∀ j ∈ S, j < 2 ^ ℓ)
    (hS : ∀ i < S.length, rd s.M (sA B + i) = toWord (S.getD i 0))
    (hy : ∀ j < 2 ^ ℓ, rdK s.M (yA B ℓ + j) = y j)
    (hT : ∀ j < 2 ^ ℓ, rdK s.M (tA B ℓ + j) = L j)
    (hG : ∀ i < 2 ^ (ℓ + 1), rd s.M (gA B ℓ + i) = 0) :
    (∀ i < 2 ^ (ℓ + 1), rdK (semXIR I (synIR ℓ S.length B) s).M (gA B ℓ + i) =
      if i ∈ S then y i * L i else 0) ∧
    rdK (semXIR I (synIR ℓ S.length B) s).M zS0 = (S.map fun j => y j * L j).sum ∧
    rdK (semXIR I (synIR ℓ S.length B) s).M zS1 = (S.map fun j => y j * L j * point j).sum ∧
    (∀ x, regs ≤ x → (x < gA B ℓ ∨ gA B ℓ + 2 ^ (ℓ + 1) ≤ x) →
      rd (semXIR I (synIR ℓ S.length B) s).M x = rd s.M x) ∧
    Lvm.X.Inv (semXIR I (synIR ℓ S.length B) s).M := by
  have hs := hM.1
  simp only [regs] at hs hB
  have hp : 2 ^ (ℓ + 1) = 2 * 2 ^ ℓ := by rw [pow_succ]; ring
  rw [synIR, semXIR_seq]
  simp only [fdEnd, gA, sA, yA, tA, hp] at hsz h64 hS hy hT hG ⊢
  set b0 : List Prim := [.const zC (toWord (B + 4096)), .const zS0 0, .const zS1 0,
    .const zN1 (toWord S.length)]
  have w0 : WF (.blk b0) := by simp +decide [b0, WF, Prim.dst, zC, zS0, zS1, zN1]
  have hM0 := inv_sem I w0 hM
  have r0 : rd (semXIR I (.blk b0) s).M zC = toWord (B + 4096 + 0) ∧
      rd (semXIR I (.blk b0) s).M zS0 = 0 ∧ rd (semXIR I (.blk b0) s).M zS1 = 0 ∧
      rd (semXIR I (.blk b0) s).M zN1 = toWord S.length := by
    rw [semBlk]; simp only [b0, runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp (disch := first | decide | ((try simp only [size_set]); refine Nat.lt_of_lt_of_le (m := 256) (by decide) ?_; first | assumption | omega)) only
      [rd_set_self, rd_set_ne] <;> rfl
  have k0 : ∀ r, regs ≤ r → rd (semXIR I (.blk b0) s).M r = rd s.M r := fun r hr => by
    simp only [regs] at hr
    refine rdBlk_nw I _ s ?_
    simp only [b0, List.mem_cons, List.mem_nil_iff, or_false]
    rintro p (rfl | rfl | rfl | rfl) <;> simp only [Prim.dst, zC, zS0, zS1, zN1] <;> first | decide | exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) hr)
  have z0 := size_sem I (.blk b0) s
  generalize semXIR I (.blk b0) s = s0 at hM0 r0 k0 z0 ⊢
  obtain ⟨c0, a0, b0', n0⟩ := r0
  set G := B + 4096 + 2 * 2 ^ ℓ with hG'
  let f0 : ℕ → BF64 := fun j => y j * L j
  let f1 : ℕ → BF64 := fun j => y j * L j * point j
  let R : ℕ → Mem → Prop := fun i M => rd M zC = toWord (B + 4096 + i) ∧
    rdK M zS0 = ((S.take i).map f0).sum ∧ rdK M zS1 = ((S.take i).map f1).sum ∧
    (∀ k < 2 * 2 ^ ℓ, rdK M (G + k) = if k ∈ S.take i then y k * L k else 0) ∧
    (∀ x, regs ≤ x → (x < G ∨ G + 2 * 2 ^ ℓ ≤ x) → rd M x = rd s.M x)
  have hR : ∀ j (M M' : Mem), (∀ i, i ≠ zC1 → i ≠ cTmp → rd M' i = rd M i) → R j M → R j M' := by
    rintro j M M' hMM ⟨r1, r2, r3, r4, r5⟩
    refine ⟨by rw [hMM _ (by decide) (by decide), r1],
      by rw [← r2]; exact rdK_eq (hMM _ (by decide) (by decide)),
      by rw [← r3]; exact rdK_eq (hMM _ (by decide) (by decide)), fun k hk => ?_, fun x hx hx2 => ?_⟩
    · have h := regs_neL (show regs ≤ G + k by simp only [regs]; omega)
      rw [← r4 k hk]; exact rdK_eq (hMM _ h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    · have h := regs_neL hx
      rw [hMM _ h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, r5 x hx hx2]
  have h0 : R 0 s0.M := by
    refine ⟨c0, by rw [rdK, a0]; rfl, by rw [rdK, b0']; rfl, fun k hk => ?_, fun x hx _ => k0 x hx⟩
    rw [rdK, k0 _ (by simp only [regs]; omega), hG k hk]
    simp only [List.take_zero, List.not_mem_nil, if_false]; rfl
  have hb : ∀ i (s' : St), i < S.length → Lvm.X.Inv s'.M → s'.M.size = s0.M.size → R i s'.M →
      Lvm.X.Inv (semXIR I (synBody ℓ B) s').M ∧ R (i + 1) (semXIR I (synBody ℓ B) s').M := by
    rintro i s' hi i1 i2 ⟨r1, r2, r3, r4, r5⟩
    set j := S.getD i 0 with hjdef
    have hjS : j ∈ S := getD_memL hi
    have hj : j < 2 ^ ℓ := hSn j hjS
    obtain ⟨d1, d2, d3, d4, d5, d6⟩ := synBody_semL I s' i1 (i := i) (j := j) (a := y j) (b := L j)
      hB (by omega) h64 (by omega) hj r1
      (by rw [r5 _ (by simp only [regs]; omega) (by omega), hS i hi])
      (by rw [rdK_eq (r5 _ (by simp only [regs]; omega) (by omega)), hy j hj])
      (by rw [rdK_eq (r5 _ (by simp only [regs]; omega) (by omega)), hT j hj])
    have hjm : S.take (i + 1) = S.take i ++ [j] := take_succL hi
    refine ⟨d1, d2, ?_, ?_, fun k hk => ?_, fun x hx hx2 => ?_⟩
    · rw [d3, r2, hjm, List.map_append, List.sum_append]; simp [f0]
    · rw [d4, r3, hjm, List.map_append, List.sum_append]; simp [f1]
    · simp only [hjm, List.mem_append, List.mem_singleton]
      by_cases hkj : k = j
      · subst hkj; rw [d5, if_pos (Or.inr rfl)]
      · rw [rdK_eq (d6 _ (by simp only [regs]; omega) (by omega)), r4 k hk]
        simp only [hkj, or_false]
    · rw [d6 x hx (by omega), r5 x hx hx2]
  have hfin := loopK_gen I (synBody ℓ B) s0 hM0 (by decide) (by decide) (by decide) n0 (by omega)
    R hR h0 (fun j s' hj i1 i2 i3 => hb j s' hj i1 i2 i3)
  obtain ⟨⟨_, f2, f3, f4, f5⟩, f6, _⟩ := hfin
  refine ⟨fun k hk => ?_, by rw [f2, List.take_length], by rw [f3, List.take_length],
    fun x hx hx2 => f5 x hx hx2, f6⟩
  rw [f4 k hk, List.take_length]

theorem corrIR_sem (I : Array Word) (s : St) (hM : Lvm.X.Inv s.M) {ℓ B : ℕ} {base : ℕ → BF64}
    {s0v s1v : BF64} (hB : regs ≤ B) (hsz : fdEnd B ℓ ≤ s.M.size) (h64 : fdEnd B ℓ < 2 ^ 64)
    (h0 : rdK s.M zS0 = s0v) (h1 : rdK s.M zS1 = s1v)
    (hG : ∀ j < 2 ^ ℓ, rdK s.M (gA B ℓ + j) = base j) :
    (∀ j < 2 ^ ℓ, rdK (semXIR I (corrIR ℓ B) s).M (gA B ℓ + j) = base j +
      if s0v ≠ 0 ∧ decode (s1v * s0v⁻¹).toBitVec.toNat < 2 ^ ℓ ∧ decode (s1v * s0v⁻¹).toBitVec.toNat = j
      then s0v else 0) ∧
    (∀ x, regs ≤ x → (x < gA B ℓ ∨ gA B ℓ + 2 ^ ℓ ≤ x) →
      rd (semXIR I (corrIR ℓ B) s).M x = rd s.M x) ∧
    Lvm.X.Inv (semXIR I (corrIR ℓ B) s).M := by
  have hs := hM.1
  have hsz' := hsz; have h64' := h64
  simp only [regs] at hs hB
  simp only [fdEnd] at hsz' h64'
  rw [corrIR, semXIR_ite]
  by_cases hz : rd s.M zS0 = 0
  · rw [if_pos hz, semXIR_nilL]
    have hs0 : s0v = 0 := by rw [← h0, rdK, hz]; exact wK_zeroL
    refine ⟨fun j hj => ?_, fun x _ _ => rfl, hM⟩
    rw [hG j hj, if_neg (by simp [hs0]), add_zero]
  rw [if_neg hz]
  have hs0 : s0v ≠ 0 := by rw [← h0, rdK]; exact fun h => hz (wK_eq_zeroL.1 h)
  rw [semXIR_seq]
  have w1 := invK_sem (I := I) (s := s) hM (d := zW) (a := zS0) (by decide) (by decide)
  have f1 : ∀ r, (r < 5 ∨ 12 ≤ r) → r ≠ zW → rd (semXIR I (invK zW zS0) s).M r = rd s.M r :=
    fun r h1 h2 => by rw [invK, sem_blk]; exact invKC_frame zW zS0 h1 h2 s.M
  have hM1 := inv_sem I (wf_invK zW zS0 (by decide)) hM
  have z1 := size_sem I (invK zW zS0) s
  rw [h0] at w1
  generalize semXIR I (invK zW zS0) s = s1 at w1 f1 hM1 z1 ⊢
  rw [semXIR_seq]
  have u2 := mulIndex_eq I s1 hM1
  have f2 : ∀ r, (r < 5 ∨ 9 ≤ r) → r ≠ zU → rd (semXIR I mulIndex s1).M r = rd s1.M r :=
    fun r h1 h2 => mulIndex_frame r h1 h2 I s1 hM1
  have hM2 := inv_sem I mulIndex_wf hM1
  have z2 := size_sem I mulIndex s1
  rw [w1, rdK_eq (f1 _ (by decide) (by decide)), h1] at u2
  generalize semXIR I mulIndex s1 = s2 at u2 f2 hM2 z2 ⊢
  have hidx : decode (s1v * s0v⁻¹).toBitVec.toNat = (rd s2.M zU).toNat := u2.symm
  rw [hidx]
  rw [semXIR_seq]
  set b3 : List Prim := [.const zK (toWord (2 ^ ℓ)), .op .ltu zT zU zK]
  have hM3 := inv_sem I (P := .blk b3) (by simp +decide [b3, WF, Prim.dst, zK, zT]) hM2
  have e3 : ∀ r, r ≠ zK → r ≠ zT → rd (semXIR I (.blk b3) s2).M r = rd s2.M r := fun r h1 h2 =>
    rdBlk_nw I _ _ (by simp [b3, Prim.dst, Ne.symm h1, Ne.symm h2])
  have hz2 := hM2.1; simp only [regs] at hz2
  have t3 : rd (semXIR I (.blk b3) s2).M zT =
      XOp.ltu.eval (rd s2.M zU) (toWord (2 ^ ℓ)) := by
    rw [semBlk]; simp only [b3, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | ((try simp only [size_set]); refine Nat.lt_of_lt_of_le (m := 256) (by decide) ?_; first | assumption | omega)) only
      [rd_set_self, rd_set_ne]
  have z3 := size_sem I (.blk b3) s2
  have hU3 : rd (semXIR I (.blk b3) s2).M zU = rd s2.M zU := e3 _ (by decide) (by decide)
  generalize semXIR I (.blk b3) s2 = s3 at hM3 e3 t3 z3 hU3 ⊢
  generalize hu : rd s2.M zU = u at t3 hU3 ⊢
  have hlt : u < toWord (2 ^ ℓ) ↔ u.toNat < 2 ^ ℓ := by
    rw [BitVec.lt_def, toNat_toWord (by omega)]
  have hgr : ∀ k, regs ≤ gA B ℓ + k := fun k => by simp only [regs, gA]; omega
  have hh3 : ∀ x, regs ≤ x → rd s3.M x = rd s.M x := fun x hx => by
    have h := regs_neL hx
    rw [e3 _ h.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.1, f2 _ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.1,
      f1 _ h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h.2.2.2.2.2.2.2.1]
  have hS03 : rd s3.M zS0 = rd s.M zS0 := by
    rw [e3 _ (by decide) (by decide), f2 _ (by decide) (by decide), f1 _ (by decide) (by decide)]
  rw [semXIR_ite]
  by_cases hn : u.toNat < 2 ^ ℓ
  · have hz3 : ¬ rd s3.M zT = 0 := by
      rw [t3]; simp only [XOp.eval]; rw [if_pos (hlt.2 hn)]; decide
    rw [if_neg hz3]
    obtain ⟨g1, g2, g3⟩ := corrFixL I s3 hM3 (k := u.toNat) hB (by rw [z3, z2, z1]; exact hsz) h64 hn
      (by rw [hU3, toWord_toNatL])
    refine ⟨fun j hj => ?_, fun x hx hx2 => ?_, g3⟩
    · by_cases hju : u.toNat = j
      · subst hju
        rw [rdK, g1, wK_xor, ← rdK, ← rdK, rdK_eq hS03, rdK_eq (hh3 _ (hgr _)), hG _ hj,
          h0, if_pos ⟨hs0, hn, rfl⟩]
      · rw [rdK_eq (g2 _ (hgr _) (by omega)),
          rdK_eq (hh3 _ (hgr _)), hG j hj, if_neg (fun h => hju h.2.2), add_zero]
    · rw [g2 x hx (by simp only [gA] at hx2 ⊢; omega), hh3 x hx]
  · have hz3 : rd s3.M zT = 0 := by
      rw [t3]; simp only [XOp.eval]; rw [if_neg (fun h => hn (hlt.1 h))]
    rw [if_pos hz3, semXIR_nilL]
    refine ⟨fun j hj => ?_, fun x hx _ => hh3 x hx, hM3⟩
    rw [rdK_eq (hh3 _ (hgr _)), hG j hj, if_neg (fun h => hn h.2.1), add_zero]

private theorem hasOutL_bflyRange (N ℓ k cnt : ℕ) : hasOutL (NTT.bflyRange N ℓ k cnt) = false := by
  unfold NTT.bflyRange; split
  · rfl
  · unfold NTT.lvlStepK; split <;>
      simp [hasOutL, lvlNStep, levelNIR, pairNBody, alphaNIR, alphaScanBit, arithIR, addK, mulK,
        NTT.levelBlockNIR, NTT.blockNBody, NTT.pairStepBody]

private theorem hasOutL_fwdRange (N ℓ k cnt : ℕ) : hasOutL (NTT.fwdRange N ℓ k cnt) = false := by
  unfold NTT.fwdRange; split
  · rfl
  · unfold NTT.fStepK; split <;>
      simp [hasOutL, fStepN, flevelNIR, fpairNBody, alphaNIR, alphaScanBit, farithIR, addK, mulK,
        NTT.flevelBlockNIR, NTT.fblockNBody, NTT.fpairStepBody]

theorem hasOut_laneIRL (N ℓ m B : ℕ) : hasOutL (laneIR N ℓ m B) = false := by
  simp [hasOutL, laneIR, zeroGIR, zeroBodyG, synIR, synBody, corrIR, cosIR, cosBody, mulK, invK,
    NTT.bfly2NIR, NTT.fwd2NIR, hasOutL_bflyRange, hasOutL_fwdRange, mulPoint, mulIndex, copyPoint, basis_hasOutL]

theorem laneFrontL (I : Array Word) (s : St) (hM : Lvm.X.Inv s.M) {N ℓ B : ℕ} {S : List ℕ} {y : ℕ → BF64}
    (hN : ℓ + 1 ≤ N) (hB : regs ≤ B) (hsz : fdEnd B ℓ ≤ s.M.size)
    (h64 : fdEnd B ℓ < 2 ^ 64) (hm : S.length ≤ 2 ^ ℓ) (hSn : ∀ j ∈ S, j < 2 ^ ℓ)
    (hL : LamOk N ℓ B S s.M) (hy : ∀ j < 2 ^ ℓ, rdK s.M (yA B ℓ + j) = y j) :
    (∀ j < 2 ^ ℓ, rdK (semXIR I (corrIR ℓ B) (semXIR I (synIR ℓ S.length B)
      (semXIR I (zeroGIR ℓ B) s))).M (gA B ℓ + j) = gIn N ℓ S y j) ∧
    (∀ j < 2 ^ ℓ, rd (semXIR I (corrIR ℓ B) (semXIR I (synIR ℓ S.length B)
      (semXIR I (zeroGIR ℓ B) s))).M (gA B ℓ + 2 ^ ℓ + j) = 0) ∧
    (∀ x, regs ≤ x → (x < gA B ℓ ∨ gA B ℓ + 2 ^ (ℓ + 1) ≤ x) → rd (semXIR I (corrIR ℓ B)
      (semXIR I (synIR ℓ S.length B) (semXIR I (zeroGIR ℓ B) s))).M x = rd s.M x) ∧
    Lvm.X.Inv (semXIR I (corrIR ℓ B) (semXIR I (synIR ℓ S.length B) (semXIR I (zeroGIR ℓ B) s))).M ∧
    (semXIR I (corrIR ℓ B) (semXIR I (synIR ℓ S.length B)
      (semXIR I (zeroGIR ℓ B) s))).M.size = s.M.size := by
  obtain ⟨L1, L2, L3, L4⟩ := hL
  have hp : 2 ^ (ℓ + 1) = 2 * 2 ^ ℓ := by rw [pow_succ]; ring
  have hsz' : B + 4096 + 11 * 2 ^ ℓ ≤ s.M.size := hsz
  have h64' : B + 4096 + 11 * 2 ^ ℓ < 2 ^ 64 := h64
  have hB' : 256 ≤ B := hB
  have hG : gA B ℓ = B + 4096 + 2 * 2 ^ ℓ := rfl
  have hT : tA B ℓ = B + 4096 + 4 * 2 ^ ℓ := rfl
  have hY : yA B ℓ = B + 4096 + 2 ^ ℓ := rfl
  have hS : sA B = B + 4096 := rfl
  have outG : ∀ x, x < B + 4096 + 2 * 2 ^ ℓ → x < gA B ℓ ∨ gA B ℓ + 2 ^ (ℓ + 1) ≤ x :=
    fun x hx => Or.inl (by rw [hG]; exact hx)
  have outG' : ∀ x, B + 4096 + 4 * 2 ^ ℓ ≤ x → x < gA B ℓ ∨ gA B ℓ + 2 ^ (ℓ + 1) ≤ x :=
    fun x hx => Or.inr (by rw [hG, hp]; omega)
  obtain ⟨z1, zf1, zi1⟩ := zeroGIR_sem I s hM hB hsz h64
  have q1 := size_sem I (zeroGIR ℓ B) s
  generalize semXIR I (zeroGIR ℓ B) s = s1 at z1 zf1 zi1 q1 ⊢
  obtain ⟨y2, a2, b2, zf2, zi2⟩ := synIR_sem I s1 zi1 (y := y) (L := lam N S ℓ) hB
    (by rw [q1]; exact hsz) h64 hm hSn
    (fun i hi => by rw [zf1 _ (by rw [hS]; simp only [regs]; omega) (outG _ (by rw [hS]; omega)), L2 i hi])
    (fun j hj => by
      rw [rdK_eq (zf1 _ (by rw [hY]; simp only [regs]; omega) (outG _ (by rw [hY]; omega))), hy j hj])
    (fun j hj => by
      rw [rdK_eq (zf1 _ (by rw [hT]; simp only [regs]; omega) (outG' _ (by rw [hT]; omega))),
        L3 j (by omega)])
    z1
  have q2 := size_sem I (synIR ℓ S.length B) s1
  generalize semXIR I (synIR ℓ S.length B) s1 = s2 at y2 a2 b2 zf2 zi2 q2 ⊢
  obtain ⟨y3, zf3, zi3⟩ := corrIR_sem I s2 zi2 (base := fun j => if j ∈ S then y j * lam N S ℓ j else 0)
    (s0v := syn0 N ℓ S y) (s1v := syn1 N ℓ S y) hB (by rw [q2, q1]; exact hsz) h64 a2 b2
    (fun j hj => y2 j (by omega))
  have q3 := size_sem I (corrIR ℓ B) s2
  generalize semXIR I (corrIR ℓ B) s2 = s3 at y3 zf3 zi3 q3 ⊢
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun x hx hx2 => ?_, zi3, by rw [q3, q2, q1]⟩
  · rw [y3 j hj, gIn]; rfl
  · have e := y2 (2 ^ ℓ + j) (by omega)
    rw [if_neg (fun h => absurd (hSn _ h) (by omega))] at e
    rw [zf3 _ (by rw [hG]; simp only [regs]; omega) (Or.inr (by omega))]
    rw [← Nat.add_assoc] at e
    exact wK_eq_zeroL.1 e
  · rw [zf3 x hx (by rcases hx2 with h | h <;> [left; right] <;> omega), zf2 x hx hx2, zf1 x hx hx2]

theorem laneTailL (I : Array Word) (t : St) (ht : Lvm.X.Inv t.M) {N ℓ B : ℕ} {S : List ℕ} {y : ℕ → BF64}
    (hN : ℓ + 1 ≤ N) (hN64 : N ≤ 64) (hB : regs ≤ B) (hsz : fdEnd B ℓ ≤ t.M.size)
    (h64 : fdEnd B ℓ < 2 ^ 64)
    (L1 : ∀ v < N, ∀ i < N, rdK t.M (tbA B + N * v + i) = (wRow point N v).getD i 0)
    (L4 : ∀ j < 2 ^ ℓ, rdK t.M (iA B ℓ + j) = (lam N S ℓ (2 ^ ℓ + j))⁻¹)
    (g3 : ∀ j < 2 ^ ℓ, rdK t.M (gA B ℓ + j) = gIn N ℓ S y j)
    (hi3 : ∀ j < 2 ^ ℓ, rd t.M (gA B ℓ + 2 ^ ℓ + j) = 0) :
    (∀ x < 2 ^ ℓ, rdK (semXIR I (.seq (.blk [.const rA0 (toWord (gA B ℓ))]) (.seq (NTT.bfly2NIR N ℓ (tbA B))
      (.seq (NTT.fwd2NIR N (ℓ + 1) (tbA B)) (.seq (cosIR ℓ B) (.seq (.blk [.const rA0 (toWord (gA B ℓ))])
      (NTT.bfly2NIR N (ℓ + 1) (tbA B))))))) t).M (outA B ℓ + x) = fd1 N ℓ S y x) ∧
    Lvm.X.Inv (semXIR I (.seq (.blk [.const rA0 (toWord (gA B ℓ))]) (.seq (NTT.bfly2NIR N ℓ (tbA B))
      (.seq (NTT.fwd2NIR N (ℓ + 1) (tbA B)) (.seq (cosIR ℓ B) (.seq (.blk [.const rA0 (toWord (gA B ℓ))])
      (NTT.bfly2NIR N (ℓ + 1) (tbA B))))))) t).M ∧
    (∀ x, regs ≤ x → (x < gA B ℓ ∨ gA B ℓ + 2 ^ (ℓ + 1) ≤ x) →
      rd (semXIR I (.seq (.blk [.const rA0 (toWord (gA B ℓ))]) (.seq (NTT.bfly2NIR N ℓ (tbA B))
      (.seq (NTT.fwd2NIR N (ℓ + 1) (tbA B)) (.seq (cosIR ℓ B) (.seq (.blk [.const rA0 (toWord (gA B ℓ))])
      (NTT.bfly2NIR N (ℓ + 1) (tbA B))))))) t).M x = rd t.M x) := by
  have hB' : 256 ≤ B := hB
  have hp : 2 ^ (ℓ + 1) = 2 * 2 ^ ℓ := by rw [pow_succ]; ring
  have hsz' : B + 4096 + 11 * 2 ^ ℓ ≤ t.M.size := hsz
  have h64' : B + 4096 + 11 * 2 ^ ℓ < 2 ^ 64 := h64
  have hNN : N * N ≤ 4096 := Nat.mul_le_mul hN64 hN64
  have htab : ∀ v < N, ∀ i < N, N * v + i < 4096 := fun v hv i hi => by
    have : N * v + N ≤ N * N := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left N hv
    omega
  have hG : gA B ℓ = B + 4096 + 2 * 2 ^ ℓ := rfl
  have hI : iA B ℓ = B + 4096 + 6 * 2 ^ ℓ := rfl
  have hO : outA B ℓ = B + 4096 + 3 * 2 ^ ℓ := rfl
  have hTb : tbA B = B := rfl
  have outG : ∀ x, x < B + 4096 + 2 * 2 ^ ℓ → x < gA B ℓ ∨ gA B ℓ + 2 ^ (ℓ + 1) ≤ x :=
    fun x hx => Or.inl (by rw [hG]; exact hx)
  have outG' : ∀ x, B + 4096 + 4 * 2 ^ ℓ ≤ x → x < gA B ℓ ∨ gA B ℓ + 2 ^ (ℓ + 1) ≤ x :=
    fun x hx => Or.inr (by rw [hG, hp]; omega)
  have hrA : ∀ x, regs ≤ x → x ≠ rA0 := fun x hx => Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) hx)
  have hTr : ∀ {k1 k2 : ℕ}, regs ≤ tbA B + k1 + k2 := Nat.le_add_right_of_le (Nat.le_add_right_of_le hB)
  have hGr : regs ≤ gA B ℓ := by rw [hG]; exact Nat.le_add_right_of_le (Nat.le_add_right_of_le hB)
  have hGr' : ∀ {k : ℕ}, regs ≤ gA B ℓ + k := Nat.le_add_right_of_le hGr
  rw [semXIR_seq]
  have hM4 := inv_sem I (P := .blk [.const rA0 (toWord (gA B ℓ))]) (by simp +decide [WF, Prim.dst, rA0]) ht
  have e4 : ∀ x, x ≠ rA0 → rd (semXIR I (.blk [.const rA0 (toWord (gA B ℓ))]) t).M x = rd t.M x :=
    fun x hx => rdBlk_nw I _ _ (by simp [Prim.dst, Ne.symm hx])
  have hz3 := ht.1; simp only [regs] at hz3
  have a4 : rd (semXIR I (.blk [.const rA0 (toWord (gA B ℓ))]) t).M rA0 = toWord (gA B ℓ) := by
    rw [semBlk]; simp only [runPrims, List.foldl, Prim.run]
    exact rd_set_self (Nat.lt_of_lt_of_le (m := 256) (by decide) (by assumption))
  have q4 := size_sem I (.blk [.const rA0 (toWord (gA B ℓ))]) t
  generalize semXIR I (.blk [.const rA0 (toWord (gA B ℓ))]) t = s4 at hM4 e4 a4 q4 ⊢
  have hW4 : ∀ v < N, ∀ i < N, rdK s4.M (tbA B + N * v + i) = (wRow point N v).getD i 0 :=
    fun v hv i hi => by
      have := htab v hv i hi
      rw [rdK_eq (e4 _ (hrA _ hTr)), L1 v hv i hi]
  rw [semXIR_seq]
  obtain ⟨n5, nf5, ni5⟩ := NTT.bfly2NIR_sem (N := N) I s4 hM4 hN64 (A := gA B ℓ) (tb := tbA B) (ℓ := ℓ)
    (Y := gIn N ℓ S y) (by omega) hGr (by rw [hG]; omega)
    (by rw [hG, q4]; omega) (by rw [hTb]; exact hB) (by rw [hTb]; omega)
    (Or.inl (by rw [hTb, hG]; omega)) a4 hW4
    (fun i hi => by rw [rdK_eq (e4 _ (hrA _ hGr')), g3 i hi])
  have a5 : rd (semXIR I (NTT.bfly2NIR N ℓ (tbA B)) s4).M rA0 = toWord (gA B ℓ) := by
    rw [frame I _ s4 (NTT.wf_bfly2NIR N ℓ _) hM4 rA0 (by decide) (NTT.bfly2NIR_nw N ℓ _ (.inl rfl)), a4]
  have q5 := size_sem I (NTT.bfly2NIR N ℓ (tbA B)) s4
  generalize semXIR I (NTT.bfly2NIR N ℓ (tbA B)) s4 = s5 at n5 nf5 ni5 a5 q5 ⊢
  have F5 : ∀ x, regs ≤ x → (x < gA B ℓ ∨ gA B ℓ + 2 ^ (ℓ + 1) ≤ x) → rd s5.M x = rd t.M x :=
    fun x hx hx2 => by
      rw [nf5 x hx (by rcases hx2 with h | h <;> [left; right] <;> omega), e4 _ (hrA x hx)]
  have hW5 : ∀ v < N, ∀ i < N, rdK s5.M (tbA B + N * v + i) = (wRow point N v).getD i 0 :=
    fun v hv i hi => by
      have := htab v hv i hi
      rw [rdK_eq (F5 _ hTr (outG _ (by rw [hTb]; omega))), L1 v hv i hi]
  rw [semXIR_seq]
  obtain ⟨n6, nf6, ni6⟩ := NTT.fwd2NIR_sem (N := N) I s5 ni5 hN64 (A := gA B ℓ) (tb := tbA B) (ℓ := ℓ + 1)
    (Y := fun i => if i < 2 ^ ℓ then bflyRun point N 0 ℓ (gIn N ℓ S y) i else 0) hN
    hGr (by rw [hG, hp]; omega)
    (by rw [hG, hp, q5, q4]; omega) (by rw [hTb]; exact hB) (by rw [hTb]; omega)
    (Or.inl (by rw [hTb, hG]; omega)) a5 hW5
    (fun i hi => by
      by_cases h : i < 2 ^ ℓ
      · rw [if_pos h, n5 i h]
      · obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
        rw [if_neg h, rdK_eq (nf5 _ hGr' (Or.inr (by omega))),
          rdK_eq (e4 _ (hrA _ hGr')), rdK, ← Nat.add_assoc,
          hi3 i' (by omega)]
        rfl)
  have q6 := size_sem I (NTT.fwd2NIR N (ℓ + 1) (tbA B)) s5
  generalize semXIR I (NTT.fwd2NIR N (ℓ + 1) (tbA B)) s5 = s6 at n6 nf6 ni6 q6 ⊢
  have F6 : ∀ x, regs ≤ x → (x < gA B ℓ ∨ gA B ℓ + 2 ^ (ℓ + 1) ≤ x) → rd s6.M x = rd t.M x :=
    fun x hx hx2 => by rw [nf6 x hx hx2, F5 x hx hx2]
  rw [semXIR_seq]
  obtain ⟨c7, cf7, ci7⟩ := cosIR_sem I s6 ni6 (E := gEval N ℓ S y)
    (Li := fun j => (lam N S ℓ (2 ^ ℓ + j))⁻¹) hB (by rw [q6, q5, q4]; exact hsz) h64
    (fun i hi => n6 i hi)
    (fun j hj => by rw [rdK_eq (F6 _ (by rw [hI]; simp only [regs]; omega) (outG' _ (by rw [hI]; omega))),
      L4 j hj])
  have q7 := size_sem I (cosIR ℓ B) s6
  generalize semXIR I (cosIR ℓ B) s6 = s7 at c7 cf7 ci7 q7 ⊢
  have F7 : ∀ x, regs ≤ x → (x < gA B ℓ ∨ gA B ℓ + 2 ^ (ℓ + 1) ≤ x) → rd s7.M x = rd t.M x :=
    fun x hx hx2 => by rw [cf7 x hx hx2, F6 x hx hx2]
  rw [semXIR_seq]
  have hM8 := inv_sem I (P := .blk [.const rA0 (toWord (gA B ℓ))]) (by simp +decide [WF, Prim.dst, rA0]) ci7
  have e8 : ∀ x, x ≠ rA0 → rd (semXIR I (.blk [.const rA0 (toWord (gA B ℓ))]) s7).M x = rd s7.M x :=
    fun x hx => rdBlk_nw I _ _ (by simp [Prim.dst, Ne.symm hx])
  have hz7 := ci7.1; simp only [regs] at hz7
  have a8 : rd (semXIR I (.blk [.const rA0 (toWord (gA B ℓ))]) s7).M rA0 = toWord (gA B ℓ) := by
    rw [semBlk]; simp only [runPrims, List.foldl, Prim.run]
    exact rd_set_self (Nat.lt_of_lt_of_le (m := 256) (by decide) (by assumption))
  have q8 := size_sem I (.blk [.const rA0 (toWord (gA B ℓ))]) s7
  generalize semXIR I (.blk [.const rA0 (toWord (gA B ℓ))]) s7 = s8 at hM8 e8 a8 q8 ⊢
  have hW8 : ∀ v < N, ∀ i < N, rdK s8.M (tbA B + N * v + i) = (wRow point N v).getD i 0 :=
    fun v hv i hi => by
      have := htab v hv i hi
      rw [rdK_eq (e8 _ (hrA _ hTr)),
        rdK_eq (F7 _ hTr (outG _ (by rw [hTb]; omega))), L1 v hv i hi]
  obtain ⟨n9, nf9, ni9⟩ := NTT.bfly2NIR_sem (N := N) I s8 hM8 hN64 (A := gA B ℓ) (tb := tbA B) (ℓ := ℓ + 1)
    (Y := fCos N ℓ S y) hN hGr (by rw [hG, hp]; omega)
    (by rw [hG, hp, q8, q7, q6, q5, q4]; omega) (by rw [hTb]; exact hB) (by rw [hTb]; omega)
    (Or.inl (by rw [hTb, hG]; omega)) a8 hW8
    (fun i hi => by
      rw [rdK_eq (e8 _ (hrA _ hGr')), c7 i hi, fCos]
      by_cases h : i < 2 ^ ℓ
      · rw [if_pos h, if_pos h]
      · rw [if_neg h, if_neg h, Nat.add_sub_cancel' (not_lt.1 h)])
  refine ⟨fun x hx => ?_, ni9, fun x hx hx2 => ?_⟩
  · rw [hO, show B + 4096 + 3 * 2 ^ ℓ + x = gA B ℓ + (2 ^ ℓ + x) by rw [hG]; omega, n9 _ (by omega)]
    rfl
  · rw [nf9 x hx (by rw [hp] at hx2; rcases hx2 with h | h <;> [left; right] <;> omega), e8 x (hrA x hx),
      F7 x hx hx2]

theorem laneIR_sem (I : Array Word) (s : St) (hM : Lvm.X.Inv s.M) {N ℓ B : ℕ} {S : List ℕ} {y : ℕ → BF64}
    (hN : ℓ + 1 ≤ N) (hN64 : N ≤ 64) (hB : regs ≤ B) (hsz : fdEnd B ℓ ≤ s.M.size)
    (h64 : fdEnd B ℓ < 2 ^ 64) (hm : S.length ≤ 2 ^ ℓ) (hSn : ∀ j ∈ S, j < 2 ^ ℓ)
    (hL : LamOk N ℓ B S s.M) (hy : ∀ j < 2 ^ ℓ, rdK s.M (yA B ℓ + j) = y j) :
    (∀ x < 2 ^ ℓ, rdK (semXIR I (laneIR N ℓ S.length B) s).M (outA B ℓ + x) = fd1 N ℓ S y x) ∧
    Lvm.X.Inv (semXIR I (laneIR N ℓ S.length B) s).M ∧ (semXIR I (laneIR N ℓ S.length B) s).o = s.o ∧
    ∀ x, regs ≤ x → (x < gA B ℓ ∨ tA B ℓ ≤ x) →
      rd (semXIR I (laneIR N ℓ S.length B) s).M x = rd s.M x := by
  have ho := sem_oL I _ s (hasOut_laneIRL N ℓ S.length B)
  have hB' : 256 ≤ B := hB
  have hp : 2 ^ (ℓ + 1) = 2 * 2 ^ ℓ := by rw [pow_succ]; ring
  have hNN : N * N ≤ 4096 := Nat.mul_le_mul hN64 hN64
  obtain ⟨g3, hi3, F3, zi3, q3⟩ := laneFrontL I s hM hN hB hsz h64 hm hSn hL hy
  have outG : ∀ x, x < B + 4096 + 2 * 2 ^ ℓ → x < gA B ℓ ∨ gA B ℓ + 2 ^ (ℓ + 1) ≤ x :=
    fun x hx => Or.inl (by show x < B + 4096 + 2 * 2 ^ ℓ; exact hx)
  obtain ⟨L1, L2, L3, L4⟩ := hL
  rw [laneIR, semXIR_seq, semXIR_seq, semXIR_seq]
  rw [laneIR, semXIR_seq, semXIR_seq, semXIR_seq] at ho
  generalize semXIR I (corrIR ℓ B) (semXIR I (synIR ℓ S.length B) (semXIR I (zeroGIR ℓ B) s)) = t
    at g3 hi3 F3 zi3 q3 ho ⊢
  have htab : ∀ v < N, ∀ i < N, N * v + i < 4096 := fun v hv i hi => by
    have : N * v + N ≤ N * N := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left N hv
    omega
  obtain ⟨o1, o2, o3⟩ := laneTailL I t zi3 (S := S) (y := y) hN hN64 hB (by rw [q3]; exact hsz) h64
    (fun v hv i hi => by
      have := htab v hv i hi
      rw [rdK_eq (F3 _ (by show 256 ≤ B + N * v + i; omega) (outG _ (by show B + N * v + i < _; omega))),
        L1 v hv i hi])
    (fun j hj => by
      rw [rdK_eq (F3 _ (by show 256 ≤ B + 4096 + 6 * 2 ^ ℓ + j; omega)
        (Or.inr (by show B + 4096 + 2 * 2 ^ ℓ + 2 ^ (ℓ + 1) ≤ B + 4096 + 6 * 2 ^ ℓ + j; omega))), L4 j hj])
    g3 hi3
  refine ⟨o1, o2, ho, fun x hx hx2 => ?_⟩
  rw [o3 x hx (by
    rcases hx2 with h | h
    · exact Or.inl h
    · exact Or.inr (by show B + 4096 + 2 * 2 ^ ℓ + 2 ^ (ℓ + 1) ≤ x; have : B + 4096 + 4 * 2 ^ ℓ ≤ x := h; omega)),
    F3 x hx (by
    rcases hx2 with h | h
    · exact Or.inl h
    · exact Or.inr (by show B + 4096 + 2 * 2 ^ ℓ + 2 ^ (ℓ + 1) ≤ x; have : B + 4096 + 4 * 2 ^ ℓ ≤ x := h; omega))]

end Lvm6.Subfield32.FD
end BroadSubfield32FDLane
