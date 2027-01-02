import LvmGrandProductSecurity
import LvmKeccakCallerRing
import LvmFrontBusSpec
import LvmFrontMech
import PackedBundle0132
import PackedBundle0102
import PackedBundle0090Part1
import LvmQSigSound
import PackedBundle0112
import PackedBundle0010
import RecursionFast.Library.Fast
import PackedBundle0138Part1
import LvmQKeccakConst
import PackedBundle0090Part2
import LvmQSigPre
import LvmSelfEval
section
section BroadPackedBundle0146
section ScopeLvmAccSpec
namespace Lvm.Acc
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr CompPoly CMlPolynomialEval Polynomial Finset
open scoped ENNReal
section Bad
variable {dk D : ℕ} {ok : Bool} {yIn : E} {a : List E} {yOwn : List E → E}
  {bOf : List E → List E} {Φ : List E → E} {δ : ℕ → E} {εmax T : ℝ≥0∞}
abbrev unitC : List Ev → Set Unit := fun _ ↦ Set.univ
theorem stable_unitC : Stable unitC := fun _ _ _ ↦ rfl
theorem ncard_unitC (h : List Ev) : (unitC h).ncard ≤ 1 := by simp [unitC]
theorem doomed_unitC {A : Unit → Prop} {h : List Ev} : Doomed unitC A h ↔ ¬ A () := by
  constructor
  · intro hd ha; exact hd () (Set.mem_univ _) ha
  · intro hn q _ hq; exact hn hq
end Bad
section Spec
variable {dk D : ℕ} {ok : Bool} {yIn : E} {a : List E} {yOwn : List E → E}
  {bOf : List E → List E} {Φ : List E → E} {δ : ℕ → E} {εmax T : ℝ≥0∞}
end Spec
end Lvm.Acc
end ScopeLvmAccSpec
section ScopeLvmKeccakCaller
set_option autoImplicit false
namespace Lvm.KG
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr LeanVM.Protocol.EndToEnd.Front Finset
open scoped ENNReal
variable (h nt : ℕ) (col : ℕ → K) (Y : ℕ → ℕ → K)
def OutRel : Prop := ∀ l < nt, ∀ x < 2 ^ h, Y l x = laneWord (keccakF1600 (inState h col 0 x)) l
theorem lane_ofLane' (w : UInt64) : K.lane (K.ofLane w) = w := rfl
variable {β : Type} {C : List Ev → Set β} [Finite β] {L₀ : ℕ}
end Lvm.KG
end ScopeLvmKeccakCaller
section ScopeLvmSpongeTableLink
section
set_option autoImplicit false
namespace Lvm.KG
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front
open Finset
variable (h ys : ℕ) (col : ℕ → K)
theorem idx_div {x t : ℕ} (hx : x < 2 ^ h) : (x + 2 ^ h * t) / 2 ^ h = t := by
  rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos h), Nat.div_eq_of_lt hx, zero_add]
theorem idx_mod {x t : ℕ} (hx : x < 2 ^ h) : (x + 2 ^ h * t) % 2 ^ h = x := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
variable (lam zeta : List E)
end Lvm.KG
end
section
set_option autoImplicit false
namespace Lvm.KG
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front Finset
open scoped ENNReal
variable {β : Type} {C : List Ev → Set β}
variable [Finite β] {L₀ : ℕ} {εmax T : ℝ≥0∞}
end Lvm.KG
end
set_option autoImplicit false
namespace Lvm.KG
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front
open Finset
open scoped ENNReal
def ksMsg (s : ℕ) (M X : ℕ → ℕ → K) (i l : ℕ) : K := if i < s then M i l else X (i - s) l
def ksSplitN (hk xl : ℕ) : ℕ := 2 ^ hk - 2 ^ xl
theorem ksSplitN_add {hk xl : ℕ} (hxl : xl ≤ hk) : ksSplitN hk xl + 2 ^ xl = 2 ^ hk := by
  have := Nat.pow_le_pow_right two_pos hxl
  unfold ksSplitN; (clear * - this; omega)
def SpongeLink (hk : ℕ) (rows : List ℕ) (ks : ℕ → K) (Y msg : ℕ → ℕ → K) : Prop :=
  ∀ i < 2 ^ hk, ∀ l < 25,
    ks (i + 2 ^ hk * l) = (if i ∈ rows then Y (i - 1) l else 0) + (if l < 17 then msg i l else 0)
variable (hk xl : ℕ) (rows : List ℕ) (ks : ℕ → K) (Y M X : ℕ → ℕ → K) (lam : List E)
variable {β : Type} {C : List Ev → Set β} [Finite β] {L₀ : ℕ} {εmax T : ℝ≥0∞}
end Lvm.KG
end ScopeLvmSpongeTableLink
end BroadPackedBundle0146
section BroadPackedBundle0156
section ScopeLvmWireSpec
section
set_option autoImplicit false
namespace Lvm.KG
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakGkr Lvm.KSponge
def rowBits (F : ℕ → ℕ → K) (x j : ℕ) : Bool := (F x (j / 64)).toBitVec.getLsbD (j % 64)
def chainIn (s : RecursionFast.Digest) (n : ℕ) (D : ℕ → ℕ → K) (i : ℕ) : RecursionFast.Keccak.State :=
  if i = 0 then pad43St (digestBits s)
  else if i < n then pad43St (rowBits D (i - 1))
  else zeroSt
end Lvm.KG
end
set_option autoImplicit false
namespace Lvm.KG
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front
open Lvm.KSponge Lvm.WK Finset
open scoped ENNReal
variable {β : Type} {C : List Ev → Set β} [Finite β] {L₀ : ℕ} {εmax T : ℝ≥0∞}
def dOf (w dsel : ℕ) (col : ℕ → K) (x l : ℕ) : K := col (x + 2 ^ w * (l + 4 * dsel))
end Lvm.KG
end ScopeLvmWireSpec
end BroadPackedBundle0156
section BroadLvmKeccakCallerTape
set_option autoImplicit false
namespace Lvm.KG
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front
open Lvm.KSponge Lvm.WK Finset
open scoped ENNReal
def TapeOut (w : ℕ) (s : RecursionFast.Digest) (n : ℕ) (D : ℕ → ℕ → K) : Prop :=
  ∀ x < 2 ^ w, ∀ l < 4, D x l = laneWord (keccakF1600 (chainIn s n D x)) l
variable {β : Type} {C : List Ev → Set β} [Finite β] {L₀ : ℕ}
end Lvm.KG
end BroadLvmKeccakCallerTape
end
section
section BroadPackedBundle0151Part2
section ScopeLvmSigBits
set_option autoImplicit false
namespace Lvm.SigBits
open LeanVM.Parameters LeanVM.Protocol Lvm Lvm.Bits Lvm.BitsTab Lvm.M3 Lvm.Loop Lvm.QSig
section Specs
variable (I : SigIn) (o : SigOut) (pl : Nat → Bool × Nat)
def sIdx : BSpec :=
  ⟨0, 1, .shl 8 :: ((List.range 16).map .bit ++ [.shr 16]), true, fun _ => I.sg,
    fun j _ => I.bi + j, pl, 18, by intros; omega⟩
def sMd : BSpec :=
  ⟨2, 4, (List.range 64).map .bit, true, fun x => I.md + x, fun j x => I.bd + 64 * x + j, pl, 64,
    by intros; omega⟩
def sCs : BSpec :=
  ⟨0, 1, (List.range 10).map .bit, false, fun _ => 0, fun j _ => I.bc + j, pl, 10, by intros; omega⟩
def s24 : BSpec :=
  ⟨11, 1596, [.shl 24, .shr 40], true, fun x => xin I o (x / 12) (x / 4 % 3) (x % 4),
    fun j x => I.bx + 2 * x + j, pl, 2, by intros; omega⟩
def s8 : BSpec :=
  ⟨10, 672, [.shl 8, .shr 56], true,
    fun x => if x < 532 then endc o (x / 4) (x % 4)
      else if x < 660 then (o.pa.cell (4 + 4 * ((x - 532) / 4 % 2) + (x - 532) % 4) ((x - 532) / 8)).n
      else if x < 664 then I.hd + 14 + (x - 660)
      else if x < 668 then I.hd + 5 + (x - 664) else I.yls + (x - 668),
    fun j x => if x < 532 then I.be + 2 * x + j
      else if x < 660 then I.bp + 2 * (x - 532) + j
      else if x < 664 then I.bh + 2 * (x - 660) + j
      else if x < 668 then I.bcl + 2 * (x - 664) + j else I.bls + 2 * (x - 668) + j, pl, 2,
    by intros; split_ifs <;> omega⟩
def sN : BSpec :=
  ⟨0, 1, .shl 8 :: .shr 56 :: ((List.range (I.ln + 1)).map .bit ++ [.shr (I.ln + 1), .shl (64 - I.ln)]),
    true, fun _ => I.hd + 13, fun j _ => I.bn + j, pl, I.ln + 5, by intros; omega⟩
def sigSpecs (bpl : Nat → Nat → Bool × Nat) : List BSpec :=
  [sIdx I (bpl 0), sMd I (bpl 1), sCs I (bpl 2), s24 I o (bpl 3), s8 I o (bpl 4), sN I (bpl 5)]
end Specs
section Ok
variable (Q : Program) (pl : ℕ → Var → Bool × ℕ) (groups : List Grp) (arrs : List InArr)
  (aux : List Tab) (L : Lay) (hτ : ∀ t ∈ lvmTabs Q pl groups arrs aux, t.τ ≤ L.μ)
theorem getD_idx {z : Nat} (hz : z < 16) :
    (BOut.shl 8 :: ((List.range 16).map BOut.bit ++ [BOut.shr 16])).getD (1 + z) (.bit 0) = .bit z := by
  rw [show 1 + z = z + 1 by (clear * - z; omega)]
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; (clear * - hz; omega) : z < ((List.range 16).map BOut.bit).length), hz]
theorem getD_n {ln z : Nat} (hz : z ≤ ln) :
    (BOut.shl 8 :: BOut.shr 56 :: ((List.range (ln + 1)).map BOut.bit ++
      [BOut.shr (ln + 1), BOut.shl (64 - ln)])).getD (2 + z) (.bit 0) = .bit z := by
  rw [show 2 + z = z + 1 + 1 by (clear * - z ln; omega)]
  simp [List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simp; (clear * - hz; omega) : z < ((List.range (ln + 1)).map BOut.bit).length),
    show z < ln + 1 by (clear * - z ln hz; omega)]
theorem getD_n_top {ln : Nat} :
    (BOut.shl 8 :: BOut.shr 56 :: ((List.range (ln + 1)).map BOut.bit ++
      [BOut.shr (ln + 1), BOut.shl (64 - ln)])).getD (ln + 3) (.bit 0) = .shr (ln + 1) := by
  rw [show ln + 3 = (ln + 1) + 1 + 1 by (clear * - ln; omega)]
  simp [List.getD_eq_getElem?_getD]
theorem getD_n_low {ln : Nat} :
    (BOut.shl 8 :: BOut.shr 56 :: ((List.range (ln + 1)).map BOut.bit ++
      [BOut.shr (ln + 1), BOut.shl (64 - ln)])).getD (ln + 4) (.bit 0) = .shl (64 - ln) := by
  rw [show ln + 4 = ((ln + 1) + 1) + 1 + 1 by (clear * - ln; omega)]
  simp [List.getD_eq_getElem?_getD]
theorem getD_bit {n z : Nat} (hz : z < n) : ((List.range n).map BOut.bit).getD z (.bit 0) = .bit z := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hz]; rfl
end Ok
end Lvm.SigBits
end ScopeLvmSigBits
section ScopeLvmTypedSpecP
set_option autoImplicit false
namespace Lvm.Typed
open Lvm.Loop LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.KeccakGkr
open Polynomial Finset
open scoped ENNReal NNReal
section Eq
variable {β : Type} {C : List Ev → Set β} {εmax T : ℝ≥0∞}
variable [Finite β] {L₀ : ℕ}
end Eq
abbrev YReg.Has (r : YReg) (y : ℕ) : Prop := r.base ≤ y ∧ y < r.base + 2 ^ r.log
def ysrcL (L : List YReg) (y : ℕ) : Option YSrc :=
  (L.find? fun r ↦ decide (r.base ≤ y ∧ y < r.base + 2 ^ r.log)).map (·.src)
theorem yregsSorted_pairwise : ∀ L : List YReg, yregsSorted L = true →
    L.Pairwise (fun r r' ↦ r.base + 2 ^ r.log ≤ r'.base) ∧ ∀ r ∈ L, r.base + 2 ^ r.log ≤ 2 ^ yVars
  | [], _ => ⟨List.Pairwise.nil, by simp⟩
  | [r], h => by
    simp only [yregsSorted, decide_eq_true_eq] at h
    exact ⟨List.pairwise_singleton _ _, by simpa using h.2⟩
  | r :: r' :: rs, h => by
    simp only [yregsSorted, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hp, hb⟩ := yregsSorted_pairwise (r' :: rs) h.2
    have hr' : ∀ r'' ∈ r' :: rs, r'.base ≤ r''.base := by
      intro r'' hr''
      rcases List.mem_cons.mp hr'' with rfl | hr''
      · exact le_rfl
      · have := List.rel_of_pairwise_cons hp hr''
        have := Nat.two_pow_pos r'.log
        (clear h hb hp hr''; omega)
    refine ⟨List.Pairwise.cons (fun r'' hr'' ↦ (h.1.2.trans (hr' r'' hr''))) hp, fun x hx ↦ ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · have := hb r' (List.mem_cons_self ..)
      have := Nat.two_pow_pos r'.log
      (clear hb hp hr' hx; omega)
    · exact hb x hx
theorem ysrcL_of_mem {L : List YReg} (hP : L.Pairwise (fun r r' ↦ r.base + 2 ^ r.log ≤ r'.base))
    {reg : YReg} (hreg : reg ∈ L) {i : ℕ} (hi : i < 2 ^ reg.log) :
    ysrcL L (reg.base + i) = some reg.src := by
  induction L with
  | nil => simp at hreg
  | cons r rs ih =>
    unfold ysrcL
    by_cases hr : reg = r
    · subst hr
      rw [List.find?_cons_of_pos (by simp; omega)]
      rfl
    · have hreg' : reg ∈ rs := (List.mem_cons.mp hreg).resolve_left hr
      have hle := List.rel_of_pairwise_cons hP hreg'
      rw [List.find?_cons_of_neg (by simp; (clear * - hle; omega))]
      exact ih (List.Pairwise.of_cons hP) hreg'
theorem ysrcL_none {L : List YReg} {y : ℕ} (h : ∀ reg ∈ L, ¬ reg.Has y) : ysrcL L y = none := by
  unfold ysrcL
  rw [List.find?_eq_none.mpr fun r hr ↦ by simpa [YReg.Has] using h r hr]
  rfl
end Lvm.Typed
end ScopeLvmTypedSpecP
end BroadPackedBundle0151Part2
section BroadLvmQSigLeaf
set_option autoImplicit false
namespace Lvm.QSig
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Bits Lvm.BitsTab
def qsigNoSl (I : SigIn) : BM SigOut := do
  let pre ← gPre I
  let cm ← loop [7] (chainM I pre.1.n pre.2.1.n)
  let cc ← forN 5 fun u => loop [] (chainC I pre.1.n pre.2.1.n u)
  let ck ← gCheck I pre.1 pre.2.1
  let pa ← loop [4] (pathTpl I)
  header I pre.1 pre.2.1
  assert0 (kc (I.bi + 17)) (kc I.flag)
  let px ← getPtr
  let msg ← gMsg I pre.1.n (Tbase pre)
  gXeq I px.k
  pure ⟨pre, cm, cc, ck, pa, msg, px.k⟩
def gMsgW (I : SigIn) (Zn Tb : Nat) : BM MsgOut := do
  let xm ← loop [7] (stepsTpl I Zn (oS Tb 1) (fun s => (s.toUInt64 <<< (16 : Nat).toUInt64)) I.bx 24)
  let xc ← forN 5 fun u => loop [] (stepsTpl I Zn (oA Zn)
    (fun s => ((128 + u).toUInt64 <<< (8 : Nat).toUInt64) ^^^ (s.toUInt64 <<< (16 : Nat).toUInt64))
    (I.bx + 24 * (128 + u)) 0)
  let la ← loop [] (leafA I)
  let lb ← loop [9] (leafB I)
  let lc ← loop [] (leafC I Zn)
  let xp ← loop [4] (twoLanes Zn 0x4D I.bp (I.bp + 8) 16)
  pure ⟨xm, xc, la, lb, lc, xp, dLoop, dLoop⟩
def gXeqW (I : SigIn) (x0 : Nat) : BM Unit := do
  let _ ← loop [12] (xeqTpl I x0 0)
  let _ ← loop [11] (xeqTpl I x0 4096)
  let _ ← loop [10] (xeqTpl I x0 6144)
  let _ ← loop [8] (xeqTpl I x0 7168)
  let _ ← loop [7] (xeqTpl I x0 7424)
  let _ ← loop [5] (xeqTpl I x0 7552)
  let _ ← loop [3] (xeqTpl I x0 7584)
  let _ ← loop [2] (xeqTpl I x0 7592)
  let _ ← loop [1] (xeqTpl I x0 7596)
  let _ ← loop [0] (xeqTpl I x0 7598)
  pure ()
def qsigW (I : SigIn) (pre : Cell × Cell × List LoopOut) : BM SigOut := do
  let cm ← loop [7] (chainM I pre.1.n pre.2.1.n)
  let cc ← forN 5 fun u => loop [] (chainC I pre.1.n pre.2.1.n u)
  let ck ← gCheck I pre.1 pre.2.1
  let pa ← loop [4] (pathTpl I)
  let g := kc I.flag
  let _ ← forN 4 fun l => assertEq (kc (I.yc + 64 + l)) (kc (I.vk + l)) g
  assert0 (kc (I.bi + 17)) g
  let px ← getPtr
  let msg ← gMsgW I pre.1.n (Tbase pre)
  gXeqW I px.k
  pure ⟨pre, cm, cc, ck, pa, msg, px.k⟩
section Specs
variable (I : SigIn) (o : SigOut) (pl : Nat → Bool × Nat)
def s8W : BSpec :=
  ⟨10, 660, [.shl 8, .shr 56], true,
    fun x => if x < 532 then endc o (x / 4) (x % 4)
      else (o.pa.cell (4 + 4 * ((x - 532) / 4 % 2) + (x - 532) % 4) ((x - 532) / 8)).n,
    fun j x => if x < 532 then I.be + 2 * x + j else I.bp + 2 * (x - 532) + j, pl, 2,
    by intros; split_ifs <;> omega⟩
def sigSpecsW (bpl : Nat → Nat → Bool × Nat) : List BSpec :=
  [SigBits.sIdx I (bpl 0), SigBits.sMd I (bpl 1), SigBits.sCs I (bpl 2), SigBits.s24 I o (bpl 3), s8W I o (bpl 4)]
end Specs
def clogC (n : Nat) : Nat := if n ≤ 1 then 0 else (n - 1).log2 + 1
def gLogC (d : Nat) : Nat := clogC (grpC d).length
def gRowC (d : Nat) : Nat := ((List.range d).map fun e => 2 ^ gLogC e * (3 - e)).sum
def nStepRowsC : Nat := gRowC 3
def gBxC (d : Nat) : Nat := ((List.range d).map fun e => 2 ^ gLogC e * 8 * (3 - e)).sum
def gStepsTplC (I : SigIn) (Zn cT d : Nat) : List LRow :=
  (List.range (3 - d)).flatMap fun t =>
    stepLanes I Zn (oS (cT + gOffC d) 1) ((d + t).toUInt64 <<< (16 : Nat).toUInt64) (I.bx + gBxC d + 8 * t) (8 * (3 - d))
def gXeqN (I : SigIn) (x0 n : Nat) : BM Unit := do
  let bs := ((List.range 14).reverse).filter fun b => n / 2 ^ b % 2 == 1
  let _ ← forN bs.length fun q =>
    let b := bs.getD q 0
    let off := ((bs.take q).map fun c => 2 ^ c).sum
    loop [b] (xeqTpl I x0 off)
  pure ()
structure WalkC where
  cT : Nat
  pa : LoopOut
  gs : List LoopOut
  la : LoopOut
  lb : LoopOut
  lc : LoopOut
  xp : LoopOut
  x0 : Nat
def qsigC (I : SigIn) (Zn : Nat) : BM WalkC := do
  let tc ← forN 133 fun k => const .K (w64 ((permC.getD k 0).toUInt64 <<< (8 : Nat).toUInt64)) (kc I.flag)
  let cT := (tc.headD (kc 0)).n
  let pa ← loop [4] (pathTpl I)
  let g := kc I.flag
  let _ ← forN 4 fun l => assertEq (kc (I.yc + 64 + l)) (kc (I.vk + l)) g
  assert0 (kc (I.bi + 17)) g
  let px ← getPtr
  let gs ← forN 3 fun d => loop [gLogC d] (gStepsTplC I Zn cT d)
  let la ← loop [] (leafA I)
  let lb ← loop [9] (leafB I)
  let lc ← loop [] (leafC I Zn)
  let xp ← loop [4] (twoLanes Zn 0x4D I.bp (I.bp + 8) 16)
  gXeqN I px.k (17 * (nStepRowsC + 48))
  pure ⟨cT, pa, gs, la, lb, lc, xp, px.k⟩
def qsigSC (I I2 : SigIn) : BM (SigOut × WalkC) := do
  let o1 ← qsigNoSl I
  let o2 ← qsigC I2 o1.pre.1.n
  pure (o1, o2)
end Lvm.QSig
end BroadLvmQSigLeaf
end
section
set_option autoImplicit false
namespace Lvm.QSig
open RecursionFast RecursionFast.Keccak Lvm Lvm.Loop Lvm.Loop.Build Lvm.Bits Lvm.BitsTab Lvm.KSponge Lvm.Wots
def ChildOkS (I : SigIn) (v : Nat → FK) : Prop :=
  let b := (v I.hd).val.toNat
  let n := (v (I.hd + 13)).val.toNat
  (b = 0 ∨ b = 1) ∧ digAt v (I.hd + 1) = digAt v I.vk ∧ 1 ≤ n ∧ n ≤ 2 ^ I.ln ∧
    (b = 0 → digAt v (I.hd + 5) = zeroDig) ∧
    digAt v I.cL = (if b = 0 then leafStmt (digAt v (I.hd + 14)) n
      else nodeStmt (digAt v (I.hd + 5)) (leafStmt (digAt v (I.hd + 14)) n))
section NoSl
open Lvm.QSig.SigH
set_option maxRecDepth 100000 in
theorem qsigNoSl_parts {c : Ctx} {M : Mem} {p : Ptr} {I : SigIn} (h : Ok c M (qsigNoSl I) p) :
    let o := (qsigNoSl I p).1
    (∃ q, Ok c M (gPre I) q ∧ (gPre I q).1 = o.pre) ∧
    (∃ q, Ok c M (loop [7] (chainM I o.pre.1.n o.pre.2.1.n)) q ∧
      (loop [7] (chainM I o.pre.1.n o.pre.2.1.n) q).1 = o.cm) ∧
    (∀ u < 5, ∃ q, Ok c M (loop [] (chainC I o.pre.1.n o.pre.2.1.n u)) q ∧
      (loop [] (chainC I o.pre.1.n o.pre.2.1.n u) q).1 = o.cc.getD u dLoop) ∧
    (∃ q, Ok c M (gCheck I o.pre.1 o.pre.2.1) q) ∧
    (∃ q, Ok c M (loop [4] (pathTpl I)) q ∧ (loop [4] (pathTpl I) q).1 = o.pa) ∧
    (∃ q, Ok c M (header I o.pre.1 o.pre.2.1) q) ∧
    (∃ q, Ok c M (assert0 (kc (I.bi + 17)) (kc I.flag)) q) ∧
    (∃ q, Ok c M (gMsg I o.pre.1.n (Tbase o.pre)) q ∧ (gMsg I o.pre.1.n (Tbase o.pre) q).1 = o.msg) := by
  unfold qsigNoSl at h ⊢
  intro o
  obtain ⟨o1, h, e1⟩ := ok_bind' h
  obtain ⟨o2, h, e2⟩ := ok_bind' h
  obtain ⟨o3, h, e3⟩ := ok_bind' h
  obtain ⟨o4, h, e4⟩ := ok_bind' h
  obtain ⟨o5, h, e5⟩ := ok_bind' h
  obtain ⟨o6, h, e6⟩ := ok_bind' h
  obtain ⟨o7, h, e7⟩ := ok_bind' h
  obtain ⟨o8, h, e8⟩ := ok_bind' h
  obtain ⟨o9, h, e9⟩ := ok_bind' h
  refine ⟨⟨_, o1, rfl⟩, ⟨_, o2, rfl⟩, fun u hu => ?_, ⟨_, o4⟩, ⟨_, o5, rfl⟩, ⟨_, o6⟩, ⟨_, o7⟩,
    ⟨_, o9, ?_⟩⟩
  · obtain ⟨q, hq, e⟩ := ok_forN_get o3 u hu
    exact ⟨q, hq, e.symm⟩
  have E := e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans (e7.trans (e8.trans e9)))))))
  rw [show o.pre = (gPre I p).1 from congrArg SigOut.pre E]
  exact (congrArg SigOut.msg E).symm
theorem qsigNoSl_child {c : Ctx} {M : Mem} {p : Ptr} {I : SigIn} (hln : 1 ≤ I.ln ∧ I.ln ≤ 62) (h : Ok c M (qsigNoSl I) p)
    (hg : M.k I.flag = 1) (hks : SigKS I (qsigNoSl I p).1 M.k) (hbits : SigBits I (qsigNoSl I p).1 M.k) :
    ChildOkS I M.k := by
  obtain ⟨⟨qP, hP, eP⟩, -, -, -, -, ⟨qH, hH⟩, -, ⟨qM, hM, eM⟩⟩ := qsigNoSl_parts h
  have pre := gPre_spec hP.1
  rw [eP] at pre
  obtain ⟨tZ, tO, eZ, eO, -⟩ := pre
  obtain ⟨hvk, -, hbb, hb0, htop, hmul, hprod, hsel⟩ := header_spec tZ tO hH.1 hH.2 hg eZ eO
  obtain ⟨-, -, -, -, -, -, ⟨qls, hls, els⟩, ⟨qns, hns, ens⟩⟩ := gMsg_parts hM
  rw [eM] at els ens
  set o := (qsigNoSl I p).1 with ho
  have hLS : digAt M.k I.yls = leafStmt (digAt M.k (I.hd + 14)) (M.k (I.hd + 13)).val.toNat := by
    obtain ⟨s, hperm, hdig⟩ := hks.ls
    obtain ⟨L0, Lk, L4, L5, Lz, L16⟩ := leafStmt_spec hls.1 (jf := 0) (by simp) eZ
    beta_reduce at L0 Lk L4 L5 Lz L16
    have e : ∀ l, lanesW M.k (xcell o 447) l = V M ((loop [] (leafStmtLanes I o.pre.1.n) qls).1.cell l 0).n :=
      fun l => by rw [els]; simp [lanesW, xcell]
    have B := leafStmt_lanes (fun l => (M.k (I.hd + 14 + l)).val) (M.k (I.hd + 13)).val
      (lanesW M.k (xcell o 447)) ?_ ?_ ?_ ?_ ?_ ?_
    · rw [hdig]
      exact leafStmt_block _ _ _ s B.1 B.2.1 B.2.2.1 B.2.2.2 hperm
    · rw [e, L0]
      have := out1_val (hbits.h 0 (by decide)).1
      simp only [Nat.mul_zero, Nat.add_zero] at this
      exact congrArg (· ^^^ _) this
    · intro k hk1 hk2
      rw [e, Lk k hk1 hk2, show I.bh + 2 * k - 1 = I.bh + 2 * (k - 1) + 1 by (clear * - hk1 hk2; omega)]
      exact congrArg₂ (· ^^^ ·) (out1_val (hbits.h (k - 1) (by (clear * - hk1 hk2; omega))).2)
        (out1_val (hbits.h k hk2).1)
    · rw [e, L4]
      exact congrArg₂ (· ^^^ ·) (out1_val (hbits.h 3 (by decide)).2) (out1_val hbits.n_lo)
    · rw [e, L5]
      exact congrArg (· ^^^ _) (out1_val hbits.n_hi)
    · intro l hl1 hl2; rw [e, Lz l hl1 hl2]
    · rw [e, L16]
  have hNS : digAt M.k I.yns = nodeStmt (digAt M.k (I.hd + 5)) (digAt M.k I.yls) := by
    obtain ⟨s, hperm, hdig⟩ := hks.ns
    obtain ⟨L0, La, L4, Lb, L8, Lz, L16⟩ := two_spec hns.1 (jf := 0) (by simp) eZ
    beta_reduce at L0 La L4 Lb L8 Lz L16
    have e : ∀ l, lanesW M.k (xcell o 448) l = V M ((loop [] (twoLanes o.pre.1.n 0x4E I.bcl I.bls 0) qns).1.cell l 0).n :=
      fun l => by rw [ens]; simp [lanesW, xcell]
    have hA : ∀ n, OV M (loop [] (twoLanes o.pre.1.n 0x4E I.bcl I.bls 0) qns).1 0 (oS n 0) = V M n :=
      fun n => congrArg FK.val (ov_oS_nil M _ rfl n 0)
    simp only [hA] at L0 La L4 Lb L8
    have B := two_lanes tagNode (fun l => (M.k (I.hd + 5 + l)).val) (fun l => (M.k (I.yls + l)).val)
      (lanesW M.k (xcell o 448)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [hdig]
      exact nodeStmt_block _ _ _ s B.1 B.2.1 B.2.2.1 B.2.2.2 hperm
    · rw [e, L0]
      have := out1_val (hbits.cl 0 (by decide)).1
      simp only [Nat.mul_zero, Nat.add_zero] at this
      exact congrArg₂ (· ^^^ ·) this rfl
    · intro k hk1 hk2
      rw [e, La k hk1 hk2, show I.bcl + (2 * k - 1) = I.bcl + 2 * (k - 1) + 1 by (clear * - hk1 hk2; omega)]
      exact congrArg₂ (· ^^^ ·) (out1_val (hbits.cl (k - 1) (by (clear * - hk1 hk2; omega))).2)
        (out1_val (hbits.cl k hk2).1)
    · rw [e, L4]
      have := out1_val (hbits.ls 0 (by decide)).1
      simp only [Nat.mul_zero, Nat.add_zero] at this
      exact congrArg₂ (· ^^^ ·) (out1_val (hbits.cl 3 (by decide)).2) this
    · intro k hk1 hk2
      rw [e, Lb k hk1 hk2, show I.bls + (2 * k - 1) = I.bls + 2 * (k - 1) + 1 by (clear * - hk1 hk2; omega)]
      exact congrArg₂ (· ^^^ ·) (out1_val (hbits.ls (k - 1) (by (clear * - hk1 hk2; omega))).2)
        (out1_val (hbits.ls k hk2).1)
    · rw [e, L8]
      exact congrArg (· ^^^ _) (out1_val (hbits.ls 3 (by decide)).2)
    · intro l hl1 hl2; rw [e, Lz l hl1 hl2]
    · rw [e, L16]
  have hn : 1 ≤ (M.k (I.hd + 13)).val.toNat ∧ (M.k (I.hd + 13)).val.toNat ≤ 2 ^ I.ln := by
    refine n_range _ I.ln hln ?_ ?_ ?_
    · have := out1_val hbits.n_top
      rw [htop] at this
      exact this.symm
    · rw [hbits.n_bit I.ln le_rfl, hbits.n_low] at hmul
      exact hmul
    · obtain ⟨z, hz, h0⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp hprod)
      have hzl : z ≤ I.ln := by simp at hz; (clear * - hz; omega)
      refine ⟨z, hzl, ?_⟩
      have := FK.eq_neg_of_add h0
      rw [hbits.n_bit z hzl] at this
      exact w64_inj this
  have z0 : (0 : FK).val.toNat = 0 := rfl
  have z1 : (1 : FK).val.toNat = 1 := rfl
  dsimp only [ChildOkS]
  rcases bool_of_idem hbb with hb | hb
  · have hcl : digAt M.k I.cL = digAt M.k I.yls := digAt_congr fun l hl => by
      have := hsel l hl; rw [hb, zero_mul, zero_add] at this; exact this.symm
    rw [hb, z0, ite_eq_left rfl, hcl, hLS]
    exact ⟨Or.inl rfl, digAt_congr hvk, hn.1, hn.2, fun _ => digAt_zero (hb0 hb), rfl⟩
  · have hcl : digAt M.k I.cL = digAt M.k I.yns := digAt_congr fun l hl => by
      have := hsel l hl
      rw [hb, one_mul, add_assoc, FK.add_self, add_zero] at this; exact this.symm
    rw [hb, z1, ite_eq_right (by decide), hcl, hNS, hLS]
    exact ⟨Or.inr rfl, digAt_congr hvk, hn.1, hn.2, fun h => absurd h (by decide), rfl⟩
theorem qsigNoSl_sigOk {c : Ctx} {M : Mem} {p : Ptr} {I : SigIn} (h : Ok c M (qsigNoSl I) p)
    (hg : M.k I.flag = 1) (hks : SigKS I (qsigNoSl I p).1 M.k) (hbits : SigBits I (qsigNoSl I p).1 M.k)
    (hinj : ∀ a b, a < 1024 → b < 1024 → FK.x ^ a = FK.x ^ b → a = b) :
    SigOk (digAt M.k I.vk) (digAt M.k I.md) (sigAt' M.k I.sg) = true := by
  obtain ⟨⟨q1, hpre, epre⟩, ⟨q2, hcm, ecm⟩, hcc, ⟨q4, hck⟩, ⟨q5, hpa, epa⟩, ⟨q6, hhd⟩, ⟨q7, has⟩,
    ⟨q9, hmsg, emsg⟩⟩ := qsigNoSl_parts h
  obtain ⟨⟨r1, hxm, exm⟩, hxc, ⟨r3, hla, ela⟩, ⟨r4, hlb, elb⟩, ⟨r5, hlc, elc⟩, ⟨r6, hxp, exp⟩, -, -⟩ :=
    gMsg_parts hmsg
  rw [emsg] at exm hxc ela elb elc exp
  have pre := gPre_spec hpre.1
  rw [epre] at pre
  obtain ⟨hZt, hOt, hZ, hO, hT⟩ := pre
  clear h hpre epre hmsg emsg
  generalize (qsigNoSl I p).1 = o at *
  have hj := idx_lt has hg hbits
  have hbd : ∀ q < 256, M.k (I.bd + q) = 0 ∨ M.k (I.bd + q) = 1 := fun q hq => by
    rw [hbits.md q hq]; exact bit_bool _ (Nat.mod_lt _ (by norm_num))
  have hbc : ∀ k < 10, M.k (I.bc + k) = 0 ∨ M.k (I.bc + k) = 1 := by
    obtain ⟨w, hw⟩ := hbits.cs
    exact fun k hk => by rw [hw k hk]; exact bit_bool w (by (clear * - hk; omega))
  have hx := gCheck_spec hZt hOt hck.1 hck.2 hg hZ hO hbd hbc
  rw [range_mdig hbits] at hx
  have hC := checksum_of_pow _ _ hinj hx
  have hdr := header_spec hZt hOt hhd.1 hhd.2 hg hZ hO
  refine wots_sound (σ := sigAt' M.k I.sg) hj (by simp [sigAt']) (by simp [sigAt'])
    (ends := (List.range wotsLen).map fun i => digOfW (lanesW M.k (endc o i))) (by simp)
    (fun i hi => ?_) (cur := fun t => digAt M.k (I.yc + 4 * t)) ?_ (fun t ht => ?_) ?_
  ·
    simp only [sigAt', List.getElem_map, List.getElem_range]
    by_cases hi' : i < 128
    · rw [wdig_lt _ hi', ← mdig_eq hbits hi']
      obtain ⟨hm, he⟩ := sel_m hcm.1 ecm hZ hO hbd hi'
      have hle : mdig M I i ≤ 3 := by
        unfold mdig; have := bnat_le (M.k (I.bd + 2 * i)); have := bnat_le (M.k (I.bd + 2 * i + 1))
        (clear ecm ela elb elc epa exm exp hC hO hOt hT hZ hZt has hbc hbd hbits hcc hck hcm hdr he hg hhd hi hi' hinj hj hks hla hlb hlc hm hpa hx hxc hxm hxp; omega)
      exact chain_end hle (fun s hs => step_m hks hbits hZ hT hj hxm.1 exm hi' hs) hm he
    · obtain ⟨u, rfl⟩ : ∃ u, i = 128 + u := ⟨i - 128, by (clear * - hi'; omega)⟩
      have hu : u < 5 := by simp [wotsLen] at hi; (clear * - hi; omega)
      rw [← cdig_eq _ hC hu]
      obtain ⟨q, hq, eq⟩ := hcc u hu
      obtain ⟨r, hr, er⟩ := hxc u hu
      obtain ⟨hm, he⟩ := sel_c hq.1 eq hZ hO hbc hu
      have hle : cdig M I u ≤ 3 := by
        unfold cdig; have := bnat_le (M.k (I.bc + 2 * u)); have := bnat_le (M.k (I.bc + 2 * u + 1))
        (clear ecm ela elb elc epa eq er exm exp hC hO hOt hT hZ hZt has hbc hbd hbits hcc hck hcm hdr he hg hhd hi hi' hinj hj hks hla hlb hlc hm hpa hq hr hu hx hxc hxm hxp; omega)
      exact chain_end hle (fun s hs => step_c hks hbits hZ hj hu hr.1 er hs) hm he
  ·
    show digAt M.k (I.yc + 4 * 0) = _
    rw [Nat.mul_zero, Nat.add_zero]
    exact leaf_digest hks hbits hZ hj hla.1 ela hlb.1 elb hlc.1 elc
  ·
    have ht' : t < 16 := by simpa [sigAt', sigHeight] using ht
    show digAt M.k (I.yc + 4 * (t + 1)) = _
    rw [node_digest hks hbits hZ hxp.1 exp ht']
    have hb := hbits.idx_bit t ht'
    unfold Out1 at hb
    have hbool : M.k (I.bi + 1 + t) = 0 ∨ M.k (I.bi + 1 + t) = 1 := by
      rw [hb]; exact bit_bool _ (by (clear * - ht'; omega))
    have hA : (digOfW fun l => (M.k (o.pa.cell (4 + l) t).n).val) =
        if M.k (I.bi + 1 + t) = 1 then digAt M.k (I.sg + 533 + 4 * t) else digAt M.k (I.yc + 4 * t) :=
      digOfW_ite fun l hl => by
        rw [← epa, (path_spec hpa.1 ht' hl hbool).1]
        split_ifs <;> exact kval_congr M (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega))
    have hB : (digOfW fun l => (M.k (o.pa.cell (8 + l) t).n).val) =
        if M.k (I.bi + 1 + t) = 1 then digAt M.k (I.yc + 4 * t) else digAt M.k (I.sg + 533 + 4 * t) :=
      digOfW_ite fun l hl => by
        rw [← epa, (path_spec hpa.1 ht' hl hbool).2]
        split_ifs <;> exact kval_congr M (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega))
    have key : M.k (I.bi + 1 + t) = 1 ↔ ¬ ((M.k I.sg).val.toNat / 2 ^ t % 2 = 0) := by
      rw [hb, w64_bit _ (by (clear * - ht'; omega)), ubit_testBit, Nat.testBit_eq_decide_div_mod_eq]
      have h01 : ¬ ((0 : FK) = 1) := by decide
      by_cases hq : (M.k I.sg).val.toNat / 2 ^ t % 2 = 1
      · simp [hq]
      · simp [hq, h01]
    simp only [sigAt', List.getElem_map, List.getElem_range]
    rw [hA, hB]
    by_cases hc : M.k (I.bi + 1 + t) = 1
    · have := key.mp hc
      simp only [hc, ↓reduceIte, this]
    · have : (M.k I.sg).val.toNat / 2 ^ t % 2 = 0 := by
        by_contra hn; exact hc (key.mpr hn)
      simp only [hc, ↓reduceIte, this]
  ·
    show digAt M.k (I.yc + 4 * 16) = digAt M.k I.vk
    unfold digAt
    exact digOfW_congr fun l hl => by
      rw [show I.yc + 4 * 16 + l = I.yc + 64 + l by ring, hdr.2.1 l hl]
theorem qsigNoSl_msg (I : SigIn) (p : Ptr) : ∃ q : Ptr, (qsigNoSl I p).1.x0 = q.k ∧
    (qsigNoSl I p).1.msg = (gMsg I (qsigNoSl I p).1.pre.1.n (Tbase (qsigNoSl I p).1.pre) q).1 := by
  unfold qsigNoSl
  simp only [out_bind_eq, getPtr_apply_eq, pure_apply_eq, Ptr.adv_nil]
  exact ⟨_, rfl, rfl⟩
theorem xcell_eqN {I : SigIn} {p : Ptr} {r l : Nat} (hr : r < 449) (hl : l < 17) :
    xcell (qsigNoSl I p).1 r l = (qsigNoSl I p).1.x0 + 17 * r + l := by
  obtain ⟨q, e1, e2⟩ := qsigNoSl_msg I p
  rw [e1]
  exact gMsg_xcell e2 hr hl
set_option maxRecDepth 100000 in
theorem qsigNoSl_gXeq {c : Ctx} {M : Mem} {p : Ptr} {I : SigIn} (h : Ok c M (qsigNoSl I) p) :
    ∃ q, Ok c M (gXeq I (qsigNoSl I p).1.x0) q := by
  unfold qsigNoSl at h ⊢
  obtain ⟨-, h, -⟩ := ok_bind' h
  obtain ⟨-, h, -⟩ := ok_bind' h
  obtain ⟨-, h, -⟩ := ok_bind' h
  obtain ⟨-, h, -⟩ := ok_bind' h
  obtain ⟨-, h, -⟩ := ok_bind' h
  obtain ⟨-, h, -⟩ := ok_bind' h
  obtain ⟨-, h, -⟩ := ok_bind' h
  obtain ⟨-, h, -⟩ := ok_bind' h
  obtain ⟨-, h, -⟩ := ok_bind' h
  obtain ⟨o, -, -⟩ := ok_bind' h
  simp only [getPtr_apply_eq, Ptr.adv_nil] at o
  simp only [out_bind_eq, getPtr_apply_eq, pure_apply_eq, Ptr.adv_nil]
  exact ⟨_, o⟩
theorem qsigNoSl_xeq {c : Ctx} {M : Mem} {p : Ptr} {I : SigIn} (h : Ok c M (qsigNoSl I) p)
    (hg : M.k I.flag = 1) : ∀ j < 7633, M.k ((qsigNoSl I p).1.x0 + j) = M.k (I.xs + j) := by
  obtain ⟨q, hq⟩ := qsigNoSl_gXeq h
  exact gXeq_spec hq hg
theorem sigKS_of_inN {c : Ctx} {M : Mem} {p : Ptr} {I : SigIn} (h : Ok c M (qsigNoSl I) p)
    (hg : M.k I.flag = 1) (hks : SigKSin I M.k) : SigKS I (qsigNoSl I p).1 M.k := by
  have hx : ∀ r < 449, ∀ l < 17, M.k (xcell (qsigNoSl I p).1 r l) = M.k (I.xs + 17 * r + l) :=
    fun r hr l hl => by
      rw [xcell_eqN hr hl, Nat.add_assoc, qsigNoSl_xeq h hg _ (by (clear * - hr hl; omega)), Nat.add_assoc]
  obtain ⟨sIn, sOut, h0, h1, h2, h3⟩ := hks.leaf
  refine ⟨fun r hr => oneHash_lanes (hx r (by (clear * - hr; omega))) (hks.step r hr),
    ⟨sIn, sOut, h0, fun u hu => ?_, h2, h3⟩,
    fun t ht => oneHash_lanes (hx _ (by (clear * - ht; omega))) (hks.path t ht),
    oneHash_lanes (hx _ (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega))) hks.ls, oneHash_lanes (hx _ (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega))) hks.ns⟩
  rw [xorMsg_lanes (hx _ (by (clear * - hu; omega)))]
  exact h1 u hu
end NoSl
theorem qsigNoSl_sound {c : Ctx} {M : Mem} {p : Ptr} {I : SigIn} (hln : 1 ≤ I.ln ∧ I.ln ≤ 62)
    (h : Ok c M (qsigNoSl I) p) (hg : M.k I.flag = 1) (hks : SigKSin I M.k)
    (hbits : SigBits I (qsigNoSl I p).1 M.k) (hinj : ∀ a b, a < 1024 → b < 1024 → FK.x ^ a = FK.x ^ b → a = b) :
    SigOk (digAt M.k I.vk) (digAt M.k I.md) (sigAt' M.k I.sg) = true ∧ ChildOkS I M.k :=
  ⟨qsigNoSl_sigOk h hg (sigKS_of_inN h hg hks) hbits hinj, qsigNoSl_child hln h hg (sigKS_of_inN h hg hks) hbits⟩
section LeafC
open Lvm.QSig.SigH
end LeafC
end Lvm.QSig
end
section
set_option autoImplicit false
namespace Lvm.QAsm
open Lvm Lvm.Replay Lvm.Loop Lvm.Loop.Build Lvm.QLink Lvm.QSig Lvm.Bits Lvm.BitsTab
structure QCfg where
  p : Params
  rl : Nat
  ln : Nat
  aQ : Nat
  K : Nat
  m : Nat
  pa : Nat
  aQT : Nat
  bo : Nat
section Regions
variable (C : QCfg)
end Regions
section
variable (C : QCfg) (bpl : Nat → Nat → Bool × Nat) (l : Nat)
end
end Lvm.QAsm
end
section
section BroadPackedBundle0171
section ScopeLvm6QSig
set_option autoImplicit false
namespace Lvm6.Q
open RecursionFast Lvm Lvm.Loop Lvm.Loop.Build Lvm.QSig
def magicK : FK := w64 0x010000366D766C53
def nStarK : FK := w64 0x20000
def hdrPairs6 (hd sb : ℕ) : List (ℕ × ℕ) :=
  [(hd, sb + hdrW 1)] ++ (List.range 4).map (fun l => (hd + 1 + l, sb + hdrW 11 + l)) ++
    (List.range 4).map (fun l => (hd + 5 + l, sb + hdrW 7 + l)) ++ [(hd + 13, sb + hdrW 2)] ++
    (List.range 4).map (fun l => (hd + 14 + l, sb + hdrW 3 + l))
def hdrCopy6 (hd sb fg : ℕ) : BM Unit := do
  let _ ← seqAll ((hdrPairs6 hd sb).map fun pr => assertEq (kc pr.1) (kc pr.2) (kc fg))
  assertEqK (kc (sb + hdrW 0)) magicK (kc fg)
  assertEqK (kc (hd + 13)) nStarK (kc fg)
def qsig6 (I Il : SigIn) (sb : ℕ) : BM (SigOut × WalkC) := do
  hdrCopy6 I.hd sb I.flag
  qsigSC I Il
section
variable {c : Ctx} {M : Mem}
theorem assertEqK_spec' {a g : ℕ} {k : FK} {p : Ptr} (h : Ok c M (assertEqK (kc a) k (kc g)) p)
    (hg : M.k g = 1) : M.k a = k := by
  obtain ⟨h, hA⟩ := h
  rw [assertEqK, hold_bind] at h
  rw [assertEqK, assert_bind] at hA
  have h1 := linK_spec h.1
  have h2 := assert0K_spec (a := p.k) hA.2
  rw [hg, one_mul, h1, zero_mul, add_zero] at h2
  have := congrArg (· + k) h2
  simpa [add_assoc, FK.add_self] using this
end
end Lvm6.Q
end ScopeLvm6QSig
end BroadPackedBundle0171
section BroadPackedBundle0172Part2
section ScopeLvm6QSigHdr
set_option autoImplicit false
namespace Lvm6.Q
open RecursionFast Lvm Lvm.Loop Lvm.Replay Lvm.QLink Lvm.QSig Lvm.Wots
theorem slen1 {P : List PE6} (h0 : (P.getD 0 default).len = 7) (hP : 2 ≤ P.length) :
    slenS ((P.map PE6.len).take 1) = 47 := by
  cases P with
  | nil => simp at hP
  | cons e es => simp only [List.getD_cons_zero] at h0; simp [slenS, h0]
theorem lens1 {P : List PE6} (hP : 2 ≤ P.length) : (P.map PE6.len).getD 1 0 = (P.getD 1 default).len := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega)]
  simp
theorem seed_entry {P : List PE6} {ws : List Word} (h0 : (P.getD 0 default).len = 7) (hP : 2 ≤ P.length) :
    (decode6 P ws).getD 1 dflt = entryAt (wordsBytes ws) 48 (P.getD 1 default).len := by
  rw [decode6, readEntries_getD _ _ _ _ (by simp; omega), slen1 h0 hP, lens1 hP]
theorem hdr_getD {P : List PE6} {ws : List Word} (h0 : (P.getD 0 default).len = 7) (hP : 2 ≤ P.length)
    {j : ℕ} (hj : 32 + j < (P.getD 1 default).len) :
    (hdrOf6 (decode6 P ws)).getD j 0 = (wordsBytes ws).getD (88 + j) 0 := by
  rw [hdrOf6, qOf, seed_entry h0 hP, entryAt, bl_mk, List.getD_eq_getElem?_getD, List.getElem?_drop,
    List.getElem?_take, if_pos hj, List.getElem?_drop, ← List.getD_eq_getElem?_getD]
  congr 1
  omega
theorem le8_word (x : ℕ) (hx : x < 2 ^ 64) :
    ((List.range 8).map fun t => (x / 256 ^ t % 256).toUInt8.toNat * 2 ^ (8 * t)).sum = x := by
  have e : ∀ y : ℕ, y.toUInt8.toNat = y % 256 := fun y => by simp [Nat.toUInt8]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, List.map_append, List.sum_append, e]
  norm_num
  omega
theorem lw_lt64 (ws : List Word) (j : ℕ) : lw ws j < 2 ^ 64 := (ws.getD j 0).isLt
theorem le8_hdr {P : List PE6} {ws : List Word} (h0 : (P.getD 0 default).len = 7) (hP : 2 ≤ P.length)
    {k : ℕ} (hk : 32 + 8 * k + 8 ≤ (P.getD 1 default).len) :
    le8 (hdrOf6 (decode6 P ws)) (8 * k) = lw ws (hdrW k) := by
  unfold le8
  rw [← le8_word (lw ws (hdrW k)) (lw_lt64 _ _)]
  congr 1
  apply List.map_congr_left
  intro t ht
  have ht8 := List.mem_range.mp ht
  rw [hdr_getD h0 hP (by omega), show 88 + (8 * k + t) = 8 * hdrW k + t by simp [hdrW, seedW]; omega,
    byte_of_lane ws _ _ ht8]
theorem dig32_hdr {P : List PE6} {ws : List Word} (h0 : (P.getD 0 default).len = 7) (hP : 2 ≤ P.length)
    {k : ℕ} (hk : 32 + 8 * k + 32 ≤ (P.getD 1 default).len) {v : ℕ → FK} {a : ℕ}
    (hv : ∀ l < 4, v (a + l) = laneK ws (hdrW k + l)) :
    dig32 (hdrOf6 (decode6 P ws)) (8 * k) = digAt v a := by
  apply Vector.ext
  intro x hx
  simp only [dig32, Vector.getElem_ofFn, digAt]
  rw [digOfW_get _ hx, hdr_getD h0 hP (by omega),
    show 88 + (8 * k + x) = 8 * (hdrW k + x / 8) + x % 8 by simp [hdrW, seedW]; omega,
    byte_of_lane ws _ _ (Nat.mod_lt _ (by norm_num)), hv _ (by omega), byteW_toNat _ (Nat.mod_lt _ (by norm_num)),
    laneK_val]
  exact toUInt8_mod _
end Lvm6.Q
end ScopeLvm6QSigHdr
section ScopeLvmQTypedBits
set_option autoImplicit false
namespace Lvm.QTyped
open Lvm Lvm.Loop Lvm.Typed Lvm.BitsTab Lvm.Bits Lvm.QAsm
def affOn (f : Nat → Nat) (x₀ l : Nat) : Option (Nat × Nat) :=
  let b := f x₀
  let s := f (x₀ + 1) - b
  if l = 0 then some (b, 0)
  else if b ≤ f (x₀ + 1) ∧ (List.range (2 ^ l)).all (fun j => f (x₀ + j) == b + s * j) then some (b, s) else none
def cellAddr (f : Nat → Nat) (x₀ l : Nat) : Addr :=
  match affOn f x₀ l with
  | some (b, s) => ⟨.K, b, [s]⟩
  | none => ⟨.K, f x₀, [0]⟩
def bitOp (bw x₀ z : Nat) : AOp := .word (bw + 64 * x₀ + z) 64
def _root_.Lvm.BitsTab.BSpec.chunkRows (S : BSpec) (bw x₀ l : Nat) : List ARow :=
  ((List.range 64).map fun z => (⟨[(0, bitOp bw x₀ z, 1), (1, bitOp bw x₀ z, 1), (2, bitOp bw x₀ z, 1)]⟩ : ARow)) ++
  (if S.rd then [⟨(2, .cell (cellAddr S.wc x₀ l), 1) ::
      (List.range 64).map fun z => (2, bitOp bw x₀ z, FE.ofK (wt z))⟩] else []) ++
  (List.range S.outs.length).map fun j =>
    ⟨(2, .cell (cellAddr (S.oc j) x₀ l), 1) ::
      ((List.range 64).filter fun z => (S.out j).coef z != 0).map fun z => (2, bitOp bw x₀ z, FE.ofK ((S.out j).coef z))⟩
end Lvm.QTyped
end ScopeLvmQTypedBits
section ScopeLvm6NodeBitsBlk
set_option autoImplicit false
namespace Lvm6.Node.Dep
open Lvm Lvm.Loop Lvm.Typed Lvm.BitsTab Lvm.Bits
def rowRows6 (S : BSpec) (w x : ℕ) : List ARow :=
  BSpec.chunkRows ⟨S.τ, 1, S.outs, S.rd, fun _ ↦ S.wc x, fun j _ ↦ S.oc j x, S.pl, 0, by intros; omega⟩ w 0 0
def boolBlk6 (S : BSpec) (w x : ℕ) : ABlk := ⟨0, (rowRows6 S w x).take 64⟩
def outBlk6 (S : BSpec) (w x : ℕ) : ABlk := ⟨0, (rowRows6 S w x).drop 64⟩
end Lvm6.Node.Dep
end ScopeLvm6NodeBitsBlk
end BroadPackedBundle0172Part2
end
