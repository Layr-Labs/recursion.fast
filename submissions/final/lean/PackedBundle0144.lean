import PackedBundle0131
import Subfield32NTT
import PackedBundle0111
import Lvm6FDSemLam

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
