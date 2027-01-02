import LvmXField
import LvmXLookup
import PackedBundle0046
import PackedBundle0043
import RecursionFast.Library.Words
import PackedBundle0138Part1
section
section BroadPackedBundle0073
section ScopeLvmXLoop
namespace Lvm.X
open RecursionFast
attribute [local irreducible] entryK storeM
theorem shr_toWord {a k : ℕ} (ha : a < 2 ^ 64) (hk : k < 64) :
    XOp.shr.eval (toWord a) (toWord k) = toWord (a / 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [XOp.eval]
  rw [BitVec.toNat_ushiftRight, toNat_toWord ha, toNat_toWord (by (clear * - hk; omega) : k < 2 ^ 64),
    Nat.mod_eq_of_lt hk, toNat_toWord (lt_of_le_of_lt (Nat.div_le_self _ _) ha),
    Nat.shiftRight_eq_div_pow]
theorem shl_toWord {a k : ℕ} (hk : k < 64) (hb : a * 2 ^ k < 2 ^ 64) :
    XOp.shl.eval (toWord a) (toWord k) = toWord (a * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [XOp.eval]
  have ha : a < 2 ^ 64 := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by positivity)) hb
  rw [BitVec.toNat_shiftLeft, toNat_toWord ha, toNat_toWord (by (clear * - hk; omega) : k < 2 ^ 64),
    Nat.mod_eq_of_lt hk, toNat_toWord hb, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hb]
theorem and_one_toWord {a : ℕ} (ha : a < 2 ^ 64) :
    XOp.and.eval (toWord a) 1 = toWord (a % 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [XOp.eval]
  rw [BitVec.toNat_and, toNat_toWord ha, show (1 : Word).toNat = 2 ^ 1 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, toNat_toWord (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - a; omega)))]
theorem bit_eq (p h : ℕ) : p / 2 ^ h % 2 = if p.testBit h then 1 else 0 := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  by_cases e : p / 2 ^ h % 2 = 1
  · simp [e]
  · simp [e]; (clear * - p h e; omega)
def LoK : XIR → Prop
  | .blk ps => ∀ p ∈ ps, p.dst < regs
  | .load d _ => d < regs
  | .input d _ => d < regs
  | .out _ => True
  | .seq p q => LoK p ∧ LoK q
  | .ite _ p q => LoK p ∧ LoK q
  | .loopK c _ _ b => c < regs ∧ LoK b
  | _ => False
theorem iterL_hframe {f : St → St} {c : ℕ} (hc : c < regs)
    (hf : ∀ s, ∀ x, regs ≤ x → rd (f s).M x = rd s.M x) :
    ∀ k s, ∀ x, regs ≤ x → rd (iterL f c k s).M x = rd s.M x
  | 0, _, _, _ => rfl
  | k + 1, s, x, hx => (iterL_hframe hc hf k _ x hx).trans
      ((rd_decS (by (clear * - hc hx; omega)) _).trans (hf s x hx))
theorem hframeK (I : Array Word) : ∀ (P : XIR) (s : St), LoK P → ∀ x, regs ≤ x →
    rd (semXIR I P s).M x = rd s.M x
  | .blk _, _, h, _, hx => rd_runPrims_of_not_writes (fun p hp he => by have := h p hp; (clear * - hx he this; omega)) _
  | .load _ _, _, h, _, hx => rd_set_ne (by simp only [LoK] at h; omega)
  | .input _ _, _, h, _, hx => rd_set_ne (by simp only [LoK] at h; omega)
  | .out _, _, _, _, _ => rfl
  | .seq p q, s, h, x, hx => (hframeK I q _ h.2 x hx).trans (hframeK I p s h.1 x hx)
  | .ite _ p q, s, h, x, hx => by
    simp only [semXIR]; split
    · exact hframeK I q s h.2 x hx
    · exact hframeK I p s h.1 x hx
  | .loopK c n K b, s, h, x, hx => by
    simp only [semXIR]
    rw [iterL_hframe h.1 (fun s' x' hx' => hframeK I b s' h.2 x' hx') _ _ x hx]
    exact entryK_frame _ (by have := h.1; (clear * - hx this; omega)) (by simp only [cTmp, regs] at *; (clear * - hx; omega))
  | .store .., _, h, _, _ => h.elim
  | .loopT .., _, h, _, _ => h.elim
theorem entryK_count {c n : ℕ} {K : Word} {M : Mem} (hM : Inv M) (hc : 4 < c) (hcr : c < regs)
    (hn : n ≠ c) (hN : rd M n = K) : rd (entryK c n K M) c = K := by
  have hs := hM.1
  unfold entryK
  dsimp only
  have h1 : rd (M.setIfInBounds c K) n = K := by rw [rd_set_ne (Ne.symm hn), hN]
  have h2 : rd (M.setIfInBounds c K) c = K := rd_set_self (by simp only [regs] at *; (clear * - hc hcr hs; omega))
  rw [h1, h2, rd_set_self (by simp only [size_set, cTmp, regs] at *; (clear * - hs; omega))]
  have : XOp.ltu.eval K K = 0 := by simp [XOp.eval]
  rw [this, if_pos rfl, rd_set_ne (by simp only [cTmp]; (clear * - hc; omega)), h2]
theorem inv_entryK {c n : ℕ} {K : Word} {M : Mem} (hM : Inv M) (hc : 4 < c) :
    Inv (entryK c n K M) :=
  inv_of_frame hM (size_entryK ..) fun i hi =>
    entryK_frame _ (by (clear * - hc hi; omega)) (by simp only [cTmp]; (clear * - hi; omega))
theorem inv_decS {c : ℕ} {s : St} (hM : Inv s.M) (hc : 4 ≤ c) : Inv (decS c s).M :=
  inv_of_frame hM (size_decS ..) fun i hi => rd_decS (by (clear * - hc hi; omega)) _
theorem iterL_ind {f : St → St} {c m : ℕ} (P : ℕ → St → Prop)
    (h : ∀ j s, j < m → P j s → P (j + 1) (decS c (f s))) :
    ∀ k j s, j + k ≤ m → P j s → P (j + k) (iterL f c k s)
  | 0, _, _, _, hP => hP
  | k + 1, j, s, hk, hP => by
    rw [show j + (k + 1) = (j + 1) + k by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)]
    exact iterL_ind P h k (j + 1) _ (by (clear * - hk; omega)) (h j s (by (clear * - hk; omega)) hP)
theorem loopK_eq (I : Array Word) {c n : ℕ} {K : Word} (b : XIR) (s : St) (hM : Inv s.M)
    (hc : 4 < c) (hcr : c < regs) (hn : n ≠ c) (hN : rd s.M n = K) :
    semXIR I (.loopK c n K b) s = iterL (semXIR I b) c K.toNat ⟨entryK c n K s.M, s.o⟩ := by
  simp only [semXIR, entryK_count hM hc hcr hn hN]
theorem divu_toWord {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    XOp.divu.eval (toWord a) (toWord b) = toWord (a / b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [XOp.eval]
  rw [BitVec.toNat_udiv, toNat_toWord ha, toNat_toWord hb,
    toNat_toWord (lt_of_le_of_lt (Nat.div_le_self _ _) ha)]
theorem remu_toWord {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    XOp.remu.eval (toWord a) (toWord b) = toWord (a % b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [XOp.eval]
  rw [BitVec.toNat_umod, toNat_toWord ha, toNat_toWord hb,
    toNat_toWord (lt_of_le_of_lt (Nat.mod_le _ _) ha)]
theorem mul_toWord (a b : ℕ) : XOp.mul.eval (toWord a) (toWord b) = toWord (a * b) :=
  (BitVec.ofNat_mul a b).symm
theorem xor_zero' (a : Word) : a ^^^ 0 = a := BitVec.eq_of_toNat_eq (by simp)
theorem loopK_run (I : Array Word) {c n K : ℕ} (b : XIR) (P : ℕ → St → Prop) (s : St)
    (hM : Inv s.M) (hc : 4 < c) (hcr : c < regs) (hn : n ≠ c) (hN : rd s.M n = toWord K)
    (hK : K < 2 ^ 64) (h0 : P 0 ⟨entryK c n (toWord K) s.M, s.o⟩)
    (hstep : ∀ j s, j < K → P j s → P (j + 1) (decS c (semXIR I b s))) :
    P K (semXIR I (.loopK c n (toWord K) b) s) := by
  rw [loopK_eq I b s hM hc hcr hn hN, toNat_toWord hK]
  simpa using iterL_ind P hstep K 0 _ (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - K; omega))) h0
theorem toWord_zero' : toWord 0 = (0 : Word) := rfl
theorem load_sem (I : Array Word) (s : St) (hM : Inv s.M) {d p x : ℕ} (hd : 4 ≤ d)
    (hdr : d < regs) (hP : rd s.M p = toWord x) (hx2 : x < 2 ^ 64) :
    rd (semXIR I (.load d p) s).M d = rd s.M x ∧
    (∀ i, i ≠ d → rd (semXIR I (.load d p) s).M i = rd s.M i) ∧
    Inv (semXIR I (.load d p) s).M := by
  have hs := hM.1
  have e : semXIR I (.load d p) s = ⟨s.M.setIfInBounds d (rd s.M (rd s.M p).toNat), s.o⟩ := rfl
  refine ⟨?_, fun i hi => ?_, inv_sem I (P := .load d p) hd hM⟩ <;> rw [e]
  · rw [rd_set_self (by simp only [regs] at *; (clear * - hd hdr hs; omega)), hP, toNat_toWord hx2]
  · exact rd_set_ne (Ne.symm hi)
theorem store_sem (I : Array Word) (s : St) (hM : Inv s.M) {p v x : ℕ} (hpT : p ≠ cTmp)
    (hvT : v ≠ cTmp) (hP : rd s.M p = toWord x) (hx : regs ≤ x) (hx2 : x < 2 ^ 64)
    (hxs : x < s.M.size) :
    rd (semXIR I (.store p v) s).M x = rd s.M v ∧
    (∀ i, i ≠ x → i ≠ cTmp → rd (semXIR I (.store p v) s).M i = rd s.M i) ∧
    Inv (semXIR I (.store p v) s).M := by
  have e : semXIR I (.store p v) s = ⟨storeM s.M p v, s.o⟩ := rfl
  have hxT : x ≠ cTmp := by simp only [regs, cTmp] at *; (clear * - hx hx2; omega)
  refine ⟨?_, fun i hi hiT => ?_, inv_sem I (P := .store p v) hpT hM⟩ <;> rw [e]
  · rw [rd_storeM hM hP hx hx2 hxs hpT hvT hxT, if_pos rfl]
  · rw [rd_storeM hM hP hx hx2 hxs hpT hvT hiT, if_neg hi]
end Lvm.X
end ScopeLvmXLoop
section ScopeLvmXAgree
namespace Lvm.X
open RecursionFast Finset Lvm.Nb CompPoly.Extension BF64
attribute [local irreducible] entryK storeM
theorem wK_inj {x y : Word} : wK x = wK y ↔ x = y :=
  ⟨fun h => by simpa [wK] using congrArg BF64.toBitVec h, fun h => h ▸ rfl⟩
theorem sem_blk' (I : Array Word) (ps : List Prim) (s : St) :
    semXIR I (.blk ps) s = ⟨runPrims ps s.M, s.o⟩ := rfl
theorem rd_blk_of_not_dst (I : Array Word) (ps : List Prim) (s : St) {r : ℕ}
    (h : ∀ p ∈ ps, p.dst ≠ r) : rd (semXIR I (.blk ps) s).M r = rd s.M r :=
  rd_runPrims_of_not_writes h s.M
end Lvm.X
end ScopeLvmXAgree
section ScopeLvmXNtt
namespace Lvm.X
open RecursionFast Finset Lvm.Nb
  def rQ : ℕ := 140
  def rLv : ℕ := 141
  def rP2 : ℕ := 142
  def rBs : ℕ := 143
  def uX : ℕ := 144
  def uT1 : ℕ := 145
  def uT2 : ℕ := 146
  def rAL : ℕ := 147
  def rAH : ℕ := 149
  def rTa : ℕ := 151
  def rBit : ℕ := 153
  def uI : ℕ := 154
  def rA0 : ℕ := 155
  def rTr : ℕ := 156
  def rC1 : ℕ := 157
  def rN1 : ℕ := 158
  def rC2 : ℕ := 159
  def rN2 : ℕ := 160
  def rC3 : ℕ := 161
  def rN3 : ℕ := 162
  def fAl : ℕ := 164
  def fU : ℕ := 166
  def fW : ℕ := 168
  def fH : ℕ := 170
  def fT : ℕ := 172
  def fN : ℕ := 174
  def fG : ℕ := 176
  def rKf : ℕ := 185
  def rTbf : ℕ := 186
def pairPs : List Prim :=
  [.op .divu uT1 rQ rP2, .op .remu uX rQ rP2, .op .add uT2 rP2 rP2, .op .mul rBs uT1 uT2,
   .op .add uT1 rBs uX, .op .add rAL rA0 uT1, .op .add rAH rAL rP2]
def arithIR : XIR :=
  .seq (.load fU rAL) (.seq (.load fW rAH) (.seq (addK fH fW fU) (.seq (mulK fT fAl fH)
    (addK fN fU fT))))
def row0Body : XIR :=
  .seq (.blk [.op .shl fG cOne uI]) (.seq (.store rTa fG)
    (.blk [.op .add rTa rTa cOne, .op .add uI uI cOne]))
def farithIR : XIR :=
  .seq (.load fU rAL) (.seq (.load fW rAH) (.seq (mulK fT fAl fW) (.seq (addK fN fU fT)
    (addK fH fN fW))))
theorem mulK_wf_iff {d a b : ℕ} (hd : 4 ≤ d) : WF (mulK d a b) ↔ True :=
  iff_true_intro (wf_mulK d a b hd)
theorem mulK_writes_iff {d a b c : ℕ} (hc : 9 ≤ c) (h0 : c ≠ d) :
    Writes (mulK d a b) c ↔ False :=
  ⟨fun ⟨p, hp, he⟩ => by rcases mulKC_dst d a b p hp with h | h <;> (clear * - h0 he h hc; omega), False.elim⟩
theorem invK_writes_iff {d a c : ℕ} (hc : 12 ≤ c) (h0 : c ≠ d) :
    Writes (invK d a) c ↔ False :=
  ⟨fun ⟨p, hp, he⟩ => by rcases invKC_dst d a p hp with h | h <;> (clear * - h0 he h hc; omega), False.elim⟩
theorem mulK_lo_iff {d a b : ℕ} (hd : d < 256) : Lo (mulK d a b) ↔ True :=
  iff_true_intro fun p hp => by have := mulKC_dst d a b p hp; simp only [regs] at *; (clear * - hd this; omega)
theorem wf_arithIR : WF arithIR := by
  simp +decide only [arithIR, addK, WF, Prim.dst, fU, fW, fH, fT, fN, mulK_wf_iff,
    List.mem_cons, List.mem_nil_iff, forall_eq, or_false, and_true]
theorem wf_farithIR : WF farithIR := by
  simp +decide only [farithIR, addK, WF, Prim.dst, fU, fW, fH, fT, fN, mulK_wf_iff,
    List.mem_cons, List.mem_nil_iff, forall_eq, or_false, and_true]
def baseP (l q : ℕ) : ℕ := q / 2 ^ l * 2 ^ (l + 1)
def loP (l q : ℕ) : ℕ := baseP l q + q % 2 ^ l
def hiP (l q : ℕ) : ℕ := loP l q + 2 ^ l
def pairOf (l i : ℕ) : ℕ := i / 2 ^ (l + 1) * 2 ^ l + i % 2 ^ l
theorem divmod_lin {a x P : ℕ} (hx : x < P) : (a * P + x) / P = a ∧ (a * P + x) % P = x := by
  have hP : 0 < P := by (clear * - P x hx; omega)
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt hx, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]
theorem two_pow_succ_eq (l : ℕ) : 2 ^ (l + 1) = 2 ^ l + 2 ^ l := by rw [pow_succ]; ring
theorem loP_div (l q : ℕ) : loP l q / 2 ^ (l + 1) = q / 2 ^ l ∧
    loP l q % 2 ^ (l + 1) = q % 2 ^ l := by
  have h := Nat.mod_lt q (show 0 < 2 ^ l by positivity)
  exact divmod_lin (by rw [two_pow_succ_eq]; (clear * - q l h; omega))
theorem hiP_div (l q : ℕ) : hiP l q / 2 ^ (l + 1) = q / 2 ^ l ∧
    hiP l q % 2 ^ (l + 1) = q % 2 ^ l + 2 ^ l := by
  have h := Nat.mod_lt q (show 0 < 2 ^ l by positivity)
  have := divmod_lin (a := q / 2 ^ l) (x := q % 2 ^ l + 2 ^ l) (P := 2 ^ (l + 1))
    (by rw [two_pow_succ_eq]; (clear * - q l h; omega))
  simpa [hiP, loP, baseP, Nat.add_assoc] using this
theorem pairOf_loP (l q : ℕ) : pairOf l (loP l q) = q := by
  have hb : loP l q = q % 2 ^ l + q / 2 ^ l * 2 * 2 ^ l := by rw [loP, baseP, pow_succ]; ring
  rw [pairOf, (loP_div l q).1, show loP l q % 2 ^ l = q % 2 ^ l by
    rw [hb, Nat.add_mul_mod_self_right, Nat.mod_mod]]
  exact Nat.div_add_mod' q _
theorem pairOf_hiP (l q : ℕ) : pairOf l (hiP l q) = q := by
  have hb : hiP l q = q % 2 ^ l + (q / 2 ^ l * 2 + 1) * 2 ^ l := by
    rw [hiP, loP, baseP, pow_succ]; ring
  rw [pairOf, (hiP_div l q).1, show hiP l q % 2 ^ l = q % 2 ^ l by
    rw [hb, Nat.add_mul_mod_self_right, Nat.mod_mod]]
  exact Nat.div_add_mod' q _
theorem pair_cases {l i q : ℕ} (h : pairOf l i = q) : i = loP l q ∨ i = hiP l q := by
  subst h
  have hP : 0 < 2 ^ l := by positivity
  have hi := Nat.div_add_mod' i (2 ^ (l + 1))
  have hr := Nat.mod_lt i (show 0 < 2 ^ (l + 1) by positivity)
  rw [two_pow_succ_eq] at hr
  have hm : i % 2 ^ l = i % 2 ^ (l + 1) % 2 ^ l := by
    rw [pow_succ, Nat.mod_mul_right_mod]
  by_cases hx : i % 2 ^ (l + 1) < 2 ^ l
  · left
    have e : i % 2 ^ l = i % 2 ^ (l + 1) := by rw [hm, Nat.mod_eq_of_lt hx]
    obtain ⟨d1, d2⟩ := divmod_lin (a := i / 2 ^ (l + 1)) hx
    rw [loP, baseP, pairOf, e, d1, d2]
    (clear * - hi; omega)
  · right
    have e : i % 2 ^ l = i % 2 ^ (l + 1) - 2 ^ l := by
      rw [hm, Nat.mod_eq_sub_mod (by (clear * - hx; omega)), Nat.mod_eq_of_lt (by (clear * - hx; omega))]
    obtain ⟨d1, d2⟩ := divmod_lin (a := i / 2 ^ (l + 1)) (P := 2 ^ l)
      (x := i % 2 ^ (l + 1) - 2 ^ l) (by (clear * - hm e; omega))
    rw [hiP, loP, baseP, pairOf, e, d1, d2]
    (clear * - hi hx d2; omega)
theorem hiP_lt {ℓ l q : ℕ} (hl : l < ℓ) (hq : q < 2 ^ (ℓ - 1)) : hiP l q < 2 ^ ℓ := by
  have hP : 0 < 2 ^ l := by positivity
  have e1 : 2 ^ (ℓ - 1) = 2 ^ (ℓ - 1 - l) * 2 ^ l := by rw [← pow_add]; congr 1; (clear * - hl; omega)
  have e2 : 2 ^ ℓ = 2 ^ (ℓ - 1 - l) * 2 ^ (l + 1) := by rw [← pow_add]; congr 1; (clear * - hl; omega)
  have hd : q / 2 ^ l < 2 ^ (ℓ - 1 - l) := by rw [Nat.div_lt_iff_lt_mul hP, ← e1]; exact hq
  have hm := Nat.mod_lt q hP
  have h3 : (q / 2 ^ l + 1) * 2 ^ (l + 1) ≤ 2 ^ (ℓ - 1 - l) * 2 ^ (l + 1) :=
    Nat.mul_le_mul_right _ hd
  have h2 := two_pow_succ_eq l
  rw [hiP, loP, baseP, e2]
  rw [Nat.add_mul, Nat.one_mul] at h3
  (clear * - hm h3; omega)
theorem loP_lt_hiP (l q : ℕ) : loP l q < hiP l q := by
  have : 0 < 2 ^ l := by positivity
  simp only [hiP]; (clear * - l q this; omega)
theorem pairOf_lt {ℓ l i : ℕ} (hl : l < ℓ) (hi : i < 2 ^ ℓ) : pairOf l i < 2 ^ (ℓ - 1) := by
  have hP : 0 < 2 ^ l := by positivity
  have e1 : 2 ^ (ℓ - 1) = 2 ^ (ℓ - 1 - l) * 2 ^ l := by rw [← pow_add]; congr 1; (clear * - hl; omega)
  have e2 : 2 ^ ℓ = 2 ^ (ℓ - 1 - l) * 2 ^ (l + 1) := by rw [← pow_add]; congr 1; (clear * - hl; omega)
  have hd : i / 2 ^ (l + 1) < 2 ^ (ℓ - 1 - l) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← e2]; exact hi
  have h3 : (i / 2 ^ (l + 1) + 1) * 2 ^ l ≤ 2 ^ (ℓ - 1 - l) * 2 ^ l := Nat.mul_le_mul_right _ hd
  have hm := Nat.mod_lt i hP
  rw [pairOf, e1]
  rw [Nat.add_mul, Nat.one_mul] at h3
  (clear * - h3 hm; omega)
theorem bflyLevel_lo (pt : ℕ → BF64) (N l q : ℕ) (Y : ℕ → BF64) :
    bflyLevel pt N 0 l Y (loP l q) =
      Y (loP l q) + wAt pt N l (baseP l q) * (Y (hiP l q) + Y (loP l q)) := by
  have hm := Nat.mod_lt q (show 0 < 2 ^ l by positivity)
  obtain ⟨d1, d2⟩ := loP_div l q
  simp only [bflyLevel, d1, d2, Nat.mod_mod, if_pos hm, Nat.zero_add]
  rw [show q / 2 ^ l * 2 ^ (l + 1) + 2 ^ l + q % 2 ^ l = hiP l q by
    simp only [hiP, loP, baseP]; (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)]
  rfl
theorem bflyLevel_hi (pt : ℕ → BF64) (N l q : ℕ) (Y : ℕ → BF64) :
    bflyLevel pt N 0 l Y (hiP l q) = Y (hiP l q) + Y (loP l q) := by
  have hm := Nat.mod_lt q (show 0 < 2 ^ l by positivity)
  obtain ⟨d1, d2⟩ := hiP_div l q
  simp only [bflyLevel, d1, d2, if_neg (show ¬ (q % 2 ^ l + 2 ^ l < 2 ^ l) by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - q l; omega))),
    Nat.add_mod_right, Nat.mod_mod]
  rw [show q / 2 ^ l * 2 ^ (l + 1) + 2 ^ l + q % 2 ^ l = hiP l q by
    simp only [hiP, loP, baseP]; (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)]
  rfl
theorem fwdLevel_lo (pt : ℕ → BF64) (N l q : ℕ) (Y : ℕ → BF64) :
    fwdLevel pt N l Y (loP l q) = Y (loP l q) + wAt pt N l (baseP l q) * Y (hiP l q) := by
  have hm := Nat.mod_lt q (show 0 < 2 ^ l by positivity)
  obtain ⟨d1, d2⟩ := loP_div l q
  simp only [fwdLevel, d1, d2, Nat.mod_mod, if_pos hm]
  rw [show q / 2 ^ l * 2 ^ (l + 1) + 2 ^ l + q % 2 ^ l = hiP l q by
    simp only [hiP, loP, baseP]; (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)]
  rfl
theorem fwdLevel_hi (pt : ℕ → BF64) (N l q : ℕ) (Y : ℕ → BF64) :
    fwdLevel pt N l Y (hiP l q) =
      Y (loP l q) + wAt pt N l (baseP l q) * Y (hiP l q) + Y (hiP l q) := by
  have hm := Nat.mod_lt q (show 0 < 2 ^ l by positivity)
  obtain ⟨d1, d2⟩ := hiP_div l q
  simp only [fwdLevel, d1, d2, if_neg (show ¬ (q % 2 ^ l + 2 ^ l < 2 ^ l) by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - q l; omega))),
    Nat.add_mod_right, Nat.mod_mod]
  rw [show q / 2 ^ l * 2 ^ (l + 1) + 2 ^ l + q % 2 ^ l = hiP l q by
    simp only [hiP, loP, baseP]; (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)]
  rfl
end Lvm.X
end ScopeLvmXNtt
end BroadPackedBundle0073
section BroadLvmMPXNtt
namespace Lvm.X
open RecursionFast Finset Lvm.Nb
def alphaScanBit : XIR :=
  .seq (.load fG rTa)
    (.blk [.op .and rBit uI cOne, .op .mul fG fG rBit, .op .xor fAl fAl fG,
      .op .add rTa rTa cOne, .op .shr uI uI cOne])
def alphaNIR (N : ℕ) : XIR :=
  .seq (.blk [.const fAl 0, .op .or uI rBs rBs, .op .or rTa rTr rTr, .const rN2 (toWord N)])
    (.loopK rC2 rN2 (toWord N) alphaScanBit)
def pairNBody (N : ℕ) : XIR :=
  .seq (.blk pairPs) (.seq (alphaNIR N) (.seq arithIR (.seq (.store rAL fN)
    (.seq (.store rAH fH) (.blk [.op .add rQ rQ cOne])))))
def levelNIR (N ℓ : ℕ) : XIR :=
  .seq (.blk [.const rQ 0, .op .shl rP2 cOne rLv, .const rN1 (toWord (2 ^ (ℓ - 1)))])
    (.loopK rC1 rN1 (toWord (2 ^ (ℓ - 1))) (pairNBody N))
def lvlNStep (N ℓ : ℕ) : XIR :=
  .seq (levelNIR N ℓ) (.blk [.op .add rLv rLv cOne, .const uT1 (toWord N), .op .add rTr rTr uT1])
def bflyNIR (N ℓ tb : ℕ) : XIR :=
  .seq (.blk [.const rLv 0, .const rTr (toWord tb), .const rN3 (toWord ℓ)])
    (.loopK rC3 rN3 (toWord ℓ) (lvlNStep N ℓ))
def row0NIR (N : ℕ) : XIR :=
  .seq (.blk [.const uI 0, .op .or rTa rTr rTr, .const rN2 (toWord N)]) (.loopK rC2 rN2 (toWord N) row0Body)
def rowNBody (N : ℕ) : XIR :=
  .seq (.load fU rTa) (.seq (.blk [.op .xor fW fU cOne])
    (.seq (mulK fH fU fW) (.seq (mulK fN fH fAl) (.seq (.blk [.const uT1 (toWord N), .op .add rAH rTa uT1])
      (.seq (.store rAH fN) (.blk [.op .add rTa rTa cOne]))))))
def rowNIR (N : ℕ) : XIR :=
  .seq (.blk [.op .add uT1 rLv cOne, .op .add rTa rTr uT1])
    (.seq (.load fU rTa) (.seq (.blk [.op .xor fW fU cOne])
      (.seq (mulK fH fU fW) (.seq (invK fAl fH) (.seq (.blk [.op .or rTa rTr rTr, .const rN2 (toWord N)])
        (.seq (.loopK rC2 rN2 (toWord N) (rowNBody N))
          (.blk [.op .add rLv rLv cOne, .const uT1 (toWord N), .op .add rTr rTr uT1])))))))
def wtabNIR (N tb : ℕ) : XIR :=
  .seq (.blk [.const rTr (toWord tb)]) (.seq (row0NIR N) (.seq (.blk [.const rLv 0, .const rN3 (toWord (N - 1))])
    (.loopK rC3 rN3 (toWord (N - 1)) (rowNIR N))))
def fpairNBody (N : ℕ) : XIR :=
  .seq (.blk pairPs) (.seq (alphaNIR N) (.seq farithIR (.seq (.store rAL fN)
    (.seq (.store rAH fH) (.blk [.op .add rQ rQ cOne])))))
def flevelNIR (N ℓ : ℕ) : XIR :=
  .seq (.blk [.const rQ 0, .op .shl rP2 cOne rLv, .const rN1 (toWord (2 ^ (ℓ - 1)))])
    (.loopK rC1 rN1 (toWord (2 ^ (ℓ - 1))) (fpairNBody N))
def fPreN (N : ℕ) : List Prim :=
  [.op .sub rLv rKf cOne, .const uT1 (toWord N), .op .mul rTr rLv uT1, .op .add rTr rTr rTbf]
def fStepN (N ℓ : ℕ) : XIR := .seq (.blk (fPreN N)) (.seq (flevelNIR N ℓ) (.blk [.op .sub rKf rKf cOne]))
def fwdNIR (N ℓ tb : ℕ) : XIR :=
  .seq (.blk [.const rKf (toWord ℓ), .const rTbf (toWord tb), .const rN3 (toWord ℓ)])
    (.loopK rC3 rN3 (toWord ℓ) (fStepN N ℓ))
theorem cost_alphaNIR (N t : ℕ) (hN : N < 2 ^ 64) : cost (alphaNIR N) t = 16 + 14 * N := by
  simp only [alphaNIR, alphaScanBit, cost, blkSteps, List.length_cons, List.length_nil, toNat_toWord hN]
  norm_num; ring
theorem cost_pairNBody (N t : ℕ) (hN : N < 2 ^ 64) : cost (pairNBody N) t = 64 + 14 * N := by
  simp only [pairNBody, pairPs, arithIR, cost, cost_alphaNIR N t hN, cost_addK, cost_mulK, blkSteps,
    List.length_cons, List.length_nil]
  norm_num; ring
theorem cost_fpairNBody (N t : ℕ) (hN : N < 2 ^ 64) : cost (fpairNBody N) t = 64 + 14 * N := by
  simp only [fpairNBody, pairPs, farithIR, cost, cost_alphaNIR N t hN, cost_addK, cost_mulK, blkSteps,
    List.length_cons, List.length_nil]
  norm_num; ring
theorem cost_bflyNIR (N ℓ tb t : ℕ) (hN : N < 2 ^ 64) (hℓ : 2 ^ (ℓ - 1) < 2 ^ 64) (hℓ' : ℓ < 2 ^ 64) :
    cost (bflyNIR N ℓ tb) t = 14 + ℓ * ((67 + 14 * N) * 2 ^ (ℓ - 1) + 23) := by
  simp only [bflyNIR, lvlNStep, levelNIR, cost, cost_pairNBody N t hN, blkSteps, List.length_cons,
    List.length_nil, toNat_toWord hℓ, toNat_toWord hℓ']
  norm_num; ring
theorem cost_fwdNIR (N ℓ tb t : ℕ) (hN : N < 2 ^ 64) (hℓ : 2 ^ (ℓ - 1) < 2 ^ 64) (hℓ' : ℓ < 2 ^ 64) :
    cost (fwdNIR N ℓ tb) t = 14 + ℓ * ((67 + 14 * N) * 2 ^ (ℓ - 1) + 27) := by
  simp only [fwdNIR, fStepN, fPreN, flevelNIR, cost, cost_fpairNBody N t hN, blkSteps, List.length_cons,
    List.length_nil, toNat_toWord hℓ, toNat_toWord hℓ']
  norm_num; ring
theorem cost_wtabNIR (N tb t : ℕ) (hN : N < 2 ^ 64) :
    cost (wtabNIR N tb) t = 29 + 13 * N + (N - 1) * (1077 + 45 * N) := by
  have h1 : N - 1 < 2 ^ 64 := lt_of_le_of_lt (Nat.sub_le N 1) hN
  simp only [wtabNIR, row0NIR, row0Body, rowNIR, rowNBody, cost, cost_mulK, cost_invK, blkSteps,
    List.length_cons, List.length_nil, toNat_toWord hN, toNat_toWord h1]
  norm_num; ring
theorem wf_alphaNIR (N : ℕ) : WF (alphaNIR N) := by
  simp +decide [alphaNIR, alphaScanBit, WF, Writes, Prim.dst, rBit, uT1, rTa, fG, fAl, uI, rN2, rC2, cTmp]
theorem wf_bflyNIR (N ℓ tb : ℕ) : WF (bflyNIR N ℓ tb) := by
  simp +decide only [bflyNIR, lvlNStep, levelNIR, pairNBody, pairPs, arithIR, alphaNIR, alphaScanBit,
    addK, WF, Writes, Prim.dst, rQ, rLv, rP2, rBs, uX, uT1, uT2, rAL, rAH, rTa, rBit, uI, rTr, rC1,
    rN1, rC2, rN2, rC3, rN3, fAl, fU, fW, fH, fT, fN, fG, cTmp, regs, mulK_wf_iff,
    mulK_writes_iff, List.mem_cons, List.mem_nil_iff, forall_eq_or_imp, exists_eq_or_imp,
    forall_eq, exists_eq_left, or_false, and_true]
theorem wf_fwdNIR (N ℓ tb : ℕ) : WF (fwdNIR N ℓ tb) := by
  simp +decide only [fwdNIR, fStepN, fPreN, flevelNIR, fpairNBody, pairPs, farithIR, alphaNIR, alphaScanBit,
    addK, WF, Writes, Prim.dst, rQ, rLv, rP2, rBs, uX, uT1, uT2, rAL, rAH, rTa, rBit, uI, rTr, rC1,
    rN1, rC2, rN2, rC3, rN3, fAl, fU, fW, fH, fT, fN, fG, rKf, rTbf, cTmp, regs, mulK_wf_iff,
    mulK_writes_iff, List.mem_cons, List.mem_nil_iff, forall_eq_or_imp, exists_eq_or_imp,
    forall_eq, exists_eq_left, or_false, and_true]
theorem wf_rowNIR (N : ℕ) : WF (rowNIR N) := by
  have m3 := wf_invK fAl fH (by decide)
  have n1 : ¬ Writes (mulK fH fU fW) rC2 := by rw [mulK_writes_iff (by decide) (by decide)]; simp
  have n2 : ¬ Writes (mulK fN fH fAl) rC2 := by rw [mulK_writes_iff (by decide) (by decide)]; simp
  simp only [rowNIR, rowNBody, WF, Writes, Prim.dst, List.mem_cons, List.mem_nil_iff, m3, n1, n2,
    mulK_wf_iff (show 4 ≤ fH by decide), mulK_wf_iff (show 4 ≤ fN by decide)]
  simp [rLv, uT1, rAH, rTa, rTr, rC2, rN2, fU, fW, cTmp, regs]
theorem wf_wtabNIR (N tb : ℕ) : WF (wtabNIR N tb) := by
  have n3 : ¬ Writes (mulK fH fU fW) rC3 := by rw [mulK_writes_iff (by decide) (by decide)]; simp
  have n4 : ¬ Writes (invK fAl fH) rC3 := by rw [invK_writes_iff (by decide) (by decide)]; simp
  have n5 : ¬ Writes (mulK fN fH fAl) rC3 := by rw [mulK_writes_iff (by decide) (by decide)]; simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, wf_rowNIR N⟩
  · simp [WF, Prim.dst, rTr]
  · simp +decide only [row0NIR, row0Body, WF, Writes, Prim.dst, uI, rTa, rN2, rC2, fG, cTmp, regs,
      List.mem_cons, List.mem_nil_iff, forall_eq_or_imp, exists_eq_or_imp, forall_eq,
      exists_eq_left, or_false, and_true]
  · simp [WF, Prim.dst, rLv, rN3]
  · decide
  · decide
  · simp only [rowNIR, rowNBody, Writes, Prim.dst, List.mem_cons, List.mem_nil_iff, n3, n4, n5]
    simp [rLv, uT1, rAH, rTa, rTr, rC2, rN2, rC3, fU, fW, cTmp]
theorem noLoopT_bflyNIR (N ℓ tb : ℕ) : NoLoopT (bflyNIR N ℓ tb) := by
  simp [bflyNIR, lvlNStep, levelNIR, pairNBody, arithIR, alphaNIR, alphaScanBit, addK, mulK, NoLoopT]
theorem noLoopT_fwdNIR (N ℓ tb : ℕ) : NoLoopT (fwdNIR N ℓ tb) := by
  simp [fwdNIR, fStepN, flevelNIR, fpairNBody, farithIR, alphaNIR, alphaScanBit, addK, mulK, NoLoopT]
theorem noLoopT_wtabNIR (N tb : ℕ) : NoLoopT (wtabNIR N tb) := by
  simp [wtabNIR, row0NIR, row0Body, rowNIR, rowNBody, mulK, invK, NoLoopT]
theorem outs_bflyNIR (N ℓ tb t : ℕ) : outs (bflyNIR N ℓ tb) t = 0 := by
  simp [bflyNIR, lvlNStep, levelNIR, pairNBody, arithIR, alphaNIR, alphaScanBit, addK, mulK, outs]
theorem outs_fwdNIR (N ℓ tb t : ℕ) : outs (fwdNIR N ℓ tb) t = 0 := by
  simp [fwdNIR, fStepN, flevelNIR, fpairNBody, farithIR, alphaNIR, alphaScanBit, addK, mulK, outs]
theorem outs_wtabNIR (N tb t : ℕ) : outs (wtabNIR N tb) t = 0 := by
  simp [wtabNIR, row0NIR, row0Body, rowNIR, rowNBody, mulK, invK, outs]
end Lvm.X
end BroadLvmMPXNtt
end
section
section ScopeLvmXRead2
section
namespace Lvm.X
open RecursionFast
def xQb (q : ByteArray) : List UInt8 := q.data.toList
def xDg (b : List UInt8) : Digest := Vector.ofFn fun i => b.getD i 0
def xWin (q : ByteArray) (k : ℕ) : Digest := xDg ((xQb q).drop k)
def xFindA (L : Log) (v : Digest) : Option (ByteArray × Digest) := L.find? fun e => e.2 = v
theorem xFindA_eq_ansIdx (L : Log) (d : Digest) :
    xFindA L d = (ansIdx L d).bind fun k => L[k]? := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    simp only [xFindA, ansIdx, List.find?_cons, List.findIdx?_cons] at ih ⊢
    by_cases h : e.2 = d
    · simp [h]
    · simp only [h, decide_false]
      rw [ih]
      cases L.findIdx? (fun e => decide (e.2 = d)) <;> simp
theorem xFindA_some {L : Log} {d : Digest} {k : ℕ} (h : ansIdx L d = some k) :
    ∃ hk : k < L.length, xFindA L d = some L[k] := by
  obtain ⟨hk, -⟩ := ansIdx_lt h
  exact ⟨hk, by rw [xFindA_eq_ansIdx, h, Option.bind_some, List.getElem?_eq_getElem hk]⟩
theorem xFindA_none {L : Log} {d : Digest} (h : ansIdx L d = none) : xFindA L d = none := by
  rw [xFindA_eq_ansIdx, h, Option.bind_none]
theorem cr_pk_getD (l : List UInt8) (j : ℕ) :
    (packBytes l).getD j 0 = if 8 * j < l.length then toWord (ofLE ((l.drop (8 * j)).take 8))
      else 0 := by
  by_cases h : 8 * j < l.length
  · rw [if_pos h, List.getD_eq_getElem _ _ (by rw [packBytes_length]; (clear * - j l h; omega))]
    simp [packBytes]
  · rw [if_neg h, List.getD_eq_default _ _ (by rw [packBytes_length]; (clear * - l j h; omega))]
theorem cr_pk_drop8 (l : List UInt8) (a j : ℕ) :
    (packBytes (l.drop (8 * a))).getD j 0 = (packBytes l).getD (a + j) 0 := by
  rw [cr_pk_getD, cr_pk_getD, List.length_drop, List.drop_drop]
  by_cases h : 8 * (a + j) < l.length
  · rw [if_pos (by (clear * - j l a h; omega)), if_pos h, show 8 * a + 8 * j = 8 * (a + j) by ring]
  · rw [if_neg (by (clear * - j l a h; omega)), if_neg h]
theorem cr_pk_take8 (l : List UInt8) {n j : ℕ} (hj : j < n) :
    (packBytes (l.take (8 * n))).getD j 0 = (packBytes l).getD j 0 := by
  rw [cr_pk_getD, cr_pk_getD, List.length_take, List.drop_take, List.take_take]
  by_cases h : 8 * j < l.length
  · rw [if_pos (by (clear * - j n l hj h; omega)), if_pos h, Nat.min_eq_left (by (clear * - hj; omega))]
  · rw [if_neg (by (clear * - h; omega)), if_neg h]
theorem cr_pk_getD' (l : List UInt8) (j : ℕ) :
    (packBytes l).getD j 0 = toWord (ofLE ((l.drop (8 * j)).take 8)) := by
  rw [cr_pk_getD]
  split
  · rfl
  · next h =>
    have h' : l.length ≤ 8 * j := by (clear * - l j h; omega)
    rw [List.drop_eq_nil_of_le h']; rfl
theorem cr_pk_digest_eq4 (d : Digest) : packBytes d.toList =
    [(packBytes d.toList).getD 0 0, (packBytes d.toList).getD 1 0, (packBytes d.toList).getD 2 0,
      (packBytes d.toList).getD 3 0] := by
  have h := packBytes_digest_length d
  match e : packBytes d.toList, h with
  | [a0, a1, a2, a3], _ => rfl
theorem cr_xDg_toList {b : List UInt8} (h : 32 ≤ b.length) : (xDg b).toList = b.take 32 := by
  apply List.ext_getElem (by simp only [xDg, Vector.toList_ofFn, List.length_ofFn, List.length_take]; (clear * - b h; omega))
  intro i h1 h2
  have hi : i < 32 := by simpa [xDg] using h1
  have hb : i < b.length := by (clear * - h hi; omega)
  simp [xDg, hb]
theorem cr_win_getD (q : ByteArray) {a : ℕ} (h : 8 * a + 32 ≤ q.size) {m : ℕ} (hm : m < 4) :
    (packBytes (xWin q (8 * a)).toList).getD m 0 = (packBytes q.data.toList).getD (a + m) 0 := by
  have hl : q.data.toList.length = q.size := Array.length_toList
  rw [xWin, xQb, cr_xDg_toList (b := q.data.toList.drop (8 * a)) (by rw [List.length_drop]; (clear * - h hl; omega)),
    show 32 = 8 * 4 from rfl,
    cr_pk_take8 _ hm, cr_pk_drop8]
def crLeafW (o : Option (List UInt8)) (t : ℕ) : Word := (packBytes (o.getD [])).getD t 0
theorem cr_size_toList (q : ByteArray) : q.data.toList.length = q.size := Array.length_toList
theorem cr_len_entries (L : Log) : 5 * L.length ≤ entryOff L L.length := by
  have := length_logEntries L
  rwa [entries_length, ← entryOff_length] at this
theorem cr_entries_getD_q : ∀ (L : Log) (k : ℕ) (hk : k < L.length) (j : ℕ),
    j < (L[k].1.size + 7) / 8 →
    (L.flatMap fun e => bytesWords e.1.data.toList ++ packBytes e.2.toList).getD
      (entryOff L k + 1 + j) 0 = (packBytes L[k].1.data.toList).getD j 0
  | e :: L, 0, _, j, hj => by
    have hl : (packBytes e.1.data.toList).length = (e.1.size + 7) / 8 := by
      rw [packBytes_length, cr_size_toList]
    simp only [List.getElem_cons_zero] at hj ⊢
    simp only [entryOff, List.take_zero, List.map_nil, List.sum_nil, List.flatMap_cons,
      Nat.zero_add, bytesWords, List.cons_append]
    rw [List.getD_eq_getElem?_getD, Nat.add_comm, List.getElem?_cons_succ,
      List.getElem?_append_left (by rw [List.length_append]; (clear * - j e L hj hl; omega)),
      List.getElem?_append_left (by (clear * - j e L hj hl; omega)), ← List.getD_eq_getElem?_getD]
  | e :: L, k + 1, hk, j, hj => by
    have ho : entryOff (e :: L) (k + 1) = qWords e + entryOff L k := by
      simp [entryOff, List.take_succ_cons]
    have ih := cr_entries_getD_q L k (by simp at hk; (clear * - hk; omega)) j hj
    rw [ho, List.flatMap_cons, List.getD_eq_getElem?_getD, List.getElem?_append_right
      (by rw [entry_length]; (clear * - hk; omega)), ← List.getD_eq_getElem?_getD, entry_length]
    simp only [List.getElem_cons_succ]
    rw [← ih]
    congr 1
    (clear * - hk; omega)
theorem cr_tape_query {pL : ℕ} (c : Digest) (π : Proof) (L : Log) (hs : 5 + (π.size + 7) / 8 = pL)
    {k : ℕ} (hk : k < L.length) {j : ℕ} (hj : j < (L[k].1.size + 7) / 8) :
    (extractorInput c π L).getD (posE4 pL L k + 1 + j) 0 =
      (packBytes L[k].1.data.toList).getD j 0 := by
  have hl : ((packBytes c.toList ++ [toWord π.size]) ++ packBytes π.data.toList ++
      [toWord L.length]).length = pL + 1 := by
    simp only [List.length_append, packBytes_length, ← WitnessSending.size_eq_length,
      Vector.length_toList, List.length_singleton] <;> (clear * - hs hk; omega)
  have e2 : extractorInput c π L = ((packBytes c.toList ++ [toWord π.size]) ++
      packBytes π.data.toList ++ [toWord L.length]) ++
      L.flatMap (fun e => bytesWords e.1.data.toList ++ packBytes e.2.toList) := by
    rw [tape_eq, logWords]; simp
  rw [e2, List.getD_eq_getElem?_getD, posE4, show pL + 1 + entryOff L k + 1 + j =
      (pL + 1) + (entryOff L k + 1 + j) by (clear * - hk; omega), ← hl, List.getElem?_append_right (by (clear * - hk; omega)),
    Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
  exact cr_entries_getD_q L k hk j hj
  def crP : ℕ := 117
  def crOk : ℕ := 118
  def crHc : ℕ := 119
  def crNH : ℕ := 120
  def crX : ℕ := 121
  def crQn : ℕ := 122
  def crB : ℕ := 123
  def crTA : ℕ := 124
  def crWA : ℕ := 125
  def cr8 : ℕ := 126
  def crMk : ℕ := 127
  def crCw : ℕ := 128
  def crNw : ℕ := 129
  def crCp : ℕ := 130
  def crNp : ℕ := 131
  def crV : ℕ := 132
  def crK : ℕ := 133
  def crQe : ℕ := 134
  def crAd : ℕ := 135
def crLd4 : XIR :=
  .seq (.input rQ0 crTA) (.seq (.blk [.op .add crTA crTA cOne]) (.seq (.input rQ1 crTA)
    (.seq (.blk [.op .add crTA crTA cOne]) (.seq (.input rQ2 crTA)
      (.seq (.blk [.op .add crTA crTA cOne]) (.input rQ3 crTA))))))
def crGet (bX : ℕ) : XIR :=
  .seq (.blk [.const crK (toWord bX), .op .add crAd rLo crK]) (.seq (.load crX crAd)
    (.input crQn crX))
def crChildPs : List Prim :=
  [.op .sub crB crHc cOne, .op .shr crB crP crB, .op .and crB crB cOne, .const crK 2,
   .op .shl crB crB crK, .op .add crTA crX crB, .op .add crTA crTA cOne]
def crCopyBody : XIR :=
  .seq (.input crV crTA) (.seq (.blk [.op .ltu crMk cr8 crQe, .const crK 0, .op .sub crMk crK crMk,
    .op .and crV crV crMk]) (.seq (.store crWA crV)
      (.blk [.op .add crWA crWA cOne, .op .add crTA crTA cOne, .const crK 8, .op .add cr8 cr8 crK])))
def crZeroBody : XIR := .seq (.store crWA crV) (.blk [.op .add crWA crWA cOne])
theorem cr_wf_look (bX pL : ℕ) : WF (lookIR4 bX pL) := by
  simp +decide [lookIR4, bsBody4, ansLtIR, cmpTWord, eqTWord, foundIR4, aposIR, ceil8Ps, readAt, WF,
    Writes, Prim.dst, rQ0, rQ1, rQ2, rQ3, rLo, rLn, rHf, rMd, rCB, rNB, rFd, rA, rN, rQL, rT2, rKc,
    rAd, rX, rPa, rKa, rG, rH, rF, cTmp, regs]
theorem cr_look_nw (bX pL : ℕ) {r : ℕ} (h : 117 ≤ r ∨ (5 ≤ r ∧ r < 64) ∨ (65 ≤ r ∧ r < 75)) :
    ¬ Writes (lookIR4 bX pL) r := by
  simp [lookIR4, bsBody4, ansLtIR, cmpTWord, eqTWord, foundIR4, aposIR, ceil8Ps, readAt, Writes,
    Prim.dst, rQ0, rQ1, rQ2, rQ3, rLo, rLn, rHf, rMd, rCB, rNB, rFd, rA, rN, rQL, rT2, rKc, rAd,
    rX, rPa, rKa, rG, rH, rF, cTmp]
  (clear * - r h; omega)
theorem cr_loK_look (bX pL : ℕ) : LoK (lookIR4 bX pL) := by
  simp +decide [lookIR4, bsBody4, ansLtIR, cmpTWord, eqTWord, foundIR4, aposIR, ceil8Ps, readAt,
    LoK, Prim.dst, regs, rQ0, rQ1, rQ2, rQ3, rLo, rLn, rHf, rMd, rCB, rNB, rFd, rA, rN, rQL, rT2,
    rKc, rAd, rX, rPa, rKa, rG, rH, rF, and_true, List.cons_append, List.nil_append]
theorem cr_cost_look (bX pL t : ℕ) : cost (lookIR4 bX pL) t = 6486 := by
  simp only [lookIR4, bsBody4, foundIR4, ansLtIR, cmpTWord, eqTWord, aposIR, ceil8Ps, readAt, cost,
    blkSteps, List.length_append, List.length_cons, List.length_nil]
  norm_num
end Lvm.X
end
section
namespace Lvm.X
open RecursionFast
attribute [local irreducible] entryK storeM
abbrev crTape (c : Digest) (π : Proof) (L : Log) : Array Word := (extractorInput c π L).toArray
structure RdDom (pL : ℕ) (c : Digest) (π : Proof) (L : Log) : Prop where
  hs : 5 + (π.size + 7) / 8 = pL
  hq : ∀ e ∈ L, e.1.size < 2 ^ 64
  ht : (extractorInput c π L).length ≤ 2 ^ 64
theorem cr_wf_ld4 : WF crLd4 := by
  simp +decide only [crLd4, WF, Prim.dst, rQ0, rQ1, rQ2, rQ3, crTA, and_true]
theorem cr_lo_ld4 : Lo crLd4 := by
  simp +decide only [crLd4, Lo, Prim.dst, regs, rQ0, rQ1, rQ2, rQ3, crTA, and_true]
theorem cr_ld4_sem (I : Array Word) (s : St) (hM : Inv s.M) {a : ℕ} (ha : a + 3 < 2 ^ 64)
    (hA : rd s.M crTA = toWord a) :
    [rd (semXIR I crLd4 s).M rQ0, rd (semXIR I crLd4 s).M rQ1, rd (semXIR I crLd4 s).M rQ2,
      rd (semXIR I crLd4 s).M rQ3] =
      [I.getD a 0, I.getD (a + 1) 0, I.getD (a + 2) 0, I.getD (a + 3) 0] := by
  have hs := hM.1
  have h1 : rd s.M cOne = 1 := hM.2 0 (by decide)
  simp only [regs] at hs
  simp only [crLd4, semXIR, runPrims, List.foldl, Prim.run]
  simp (disch := first | decide | (simp only [size_set, rQ0, rQ1, rQ2, rQ3, crTA]; (clear * - s a hs; omega))) only
    [rd_set_self, rd_set_ne]
  rw [hA, h1, add_one_toWord, add_one_toWord, add_one_toWord, toNat_toWord (by (clear * - ha; omega)),
    toNat_toWord (by (clear * - ha; omega)), toNat_toWord (by (clear * - ha; omega)), toNat_toWord (by omega)]
theorem cr_child_sem (I : Array Word) (s : St) (hM : Inv s.M) {x p h : ℕ} (hp : p < 2 ^ 64)
    (hh : h + 1 < 64) (hX : rd s.M crX = toWord x) (hP : rd s.M crP = toWord p)
    (hH : rd s.M crHc = toWord (h + 1)) :
    rd (semXIR I (.blk crChildPs) s).M crTA = toWord (x + 1 + 4 * (p / 2 ^ h % 2)) := by
  have hs := hM.1
  have h1 : rd s.M cOne = 1 := hM.2 0 (by decide)
  simp only [regs] at hs
  simp only [crChildPs, semXIR, runPrims, List.foldl, Prim.run]
  simp (disch := first | decide | (simp only [size_set, crK, crB, crTA]; (clear * - s p h hs; omega))) only
    [rd_set_self, rd_set_ne]
  have hb : p / 2 ^ h < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) hp
  have hbit : p / 2 ^ h % 2 ≤ 1 := by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - p h; omega))
  rw [hH, h1, hP, hX, show (1 : Word) = toWord 1 from rfl, sub_toWord (by (clear * - hh; omega)) (by (clear * - hh; omega)),
    Nat.add_sub_cancel, shr_toWord hp (by (clear * - hh; omega)), show (toWord 1 : Word) = 1 from rfl,
    and_one_toWord hb, show (2 : Word) = toWord 2 from rfl, shl_toWord (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)) (by (clear * - hbit; omega)),
    add_toWord, add_one_toWord]
  congr 1
  (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)
theorem cr_wf_child : WF (.blk crChildPs) := by
  simp +decide only [crChildPs, WF, Prim.dst, crK, crB, crTA]
def crCpW (I : Array Word) (x : Word) (ql t : ℕ) : Word :=
  if 8 * t < ql then I.getD (x + toWord (1 + t)).toNat 0 else 0
theorem crCpW_zero (I : Array Word) (x : Word) (t : ℕ) : crCpW I x 0 t = 0 := by simp [crCpW]
theorem cr_mask_ltu (v a b : Word) :
    XOp.and.eval v (XOp.sub.eval 0 (XOp.ltu.eval a b)) = if a < b then v else 0 := by
  by_cases h : a < b
  · have h1 : (0 : Word) - 1 = BitVec.allOnes 64 := by decide
    show v &&& (0 - (if a < b then 1 else 0)) = _
    rw [if_pos h, if_pos h, h1, BitVec.and_allOnes]
  · show v &&& (0 - (if a < b then 1 else 0)) = _
    rw [if_neg h, if_neg h, BitVec.sub_self, BitVec.and_zero]
    rfl
section Read
variable {c : Digest} {π : Proof} {L : Log} {bX pL : ℕ}
theorem RdDom.small (hD : RdDom pL c π L) : L.length < 2 ^ 62 := by
  have := tape_entries_end4 c π L hD.hs
  have := cr_len_entries L; have := hD.ht
  (clear hD; omega)
theorem RdDom.posE_lt (hD : RdDom pL c π L) {k : ℕ} (hk : k < L.length) :
    posE4 pL L k + 1 + (L[k].1.size + 7) / 8 + 4 ≤ 2 ^ 64 := by
  have hend := tape_entries_end4 c π L hD.hs
  have hk1 : entryOff L (k + 1) ≤ entryOff L L.length := by
    rcases Nat.lt_or_ge (k + 1) L.length with h | h
    · exact (entryOff_lt L h le_rfl).le
    · rw [show k + 1 = L.length by (clear * - hk h; omega)]
  rw [entryOff_succ L hk] at hk1
  have hqw : qWords L[k] = 5 + (L[k].1.size + 7) / 8 := rfl
  have := hD.ht
  simp only [posE4]; (clear * - hk hend hk1 hqw this; omega)
theorem cr_tp_posL (hD : RdDom pL c π L) : (crTape c π L).getD pL 0 = toWord L.length := by
  rw [crTape, getD_toArray, tape_getD_posL4 c π L hD.hs]
theorem cr_tp_len (hD : RdDom pL c π L) {k : ℕ} (hk : k < L.length) :
    (crTape c π L).getD (posE4 pL L k) 0 = toWord L[k].1.size := by
  rw [crTape, getD_toArray]; exact tape_entry4 c π L hD.hs hk
theorem cr_tp_q (hD : RdDom pL c π L) {k : ℕ} (hk : k < L.length) {j : ℕ}
    (hj : j < (L[k].1.size + 7) / 8) :
    (crTape c π L).getD (posE4 pL L k + 1 + j) 0 = (packBytes L[k].1.data.toList).getD j 0 := by
  rw [crTape, getD_toArray]; exact cr_tape_query c π L hD.hs hk hj
theorem cr_cpW_entry (hD : RdDom pL c π L) {k : ℕ} (hk : k < L.length) (t : ℕ) :
    crCpW (crTape c π L) (toWord (posE4 pL L k)) L[k].1.size t =
      crLeafW (some (xQb L[k].1)) t := by
  have hxl := hD.posE_lt hk
  rw [crCpW, crLeafW, Option.getD_some, xQb]
  by_cases ht : 8 * t < L[k].1.size
  · rw [if_pos ht, toWord_add, toNat_toWord (by (clear * - hk hxl ht; omega)),
      show posE4 pL L k + (1 + t) = posE4 pL L k + 1 + t by (clear * - hk; omega), cr_tp_q hD hk (by (clear * - hk ht; omega))]
  · rw [if_neg ht, cr_pk_getD, if_neg (by rw [cr_size_toList]; (clear * - ht; omega))]
theorem cr_wf_get : WF (crGet bX) := by
  simp +decide [crGet, WF, Prim.dst, crK, crAd, crX, crQn, and_true]
variable (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60) (hpL : pL ≤ 2 ^ 60)
include hbX hbX2 hpL
theorem cr_look_spec (hD : RdDom pL c π L) {Xi : ℕ → Word} (hX : Sorted4 pL (crTape c π L) L Xi)
    (s : St) (hM : Inv s.M) (hXs : ∀ a < L.length, rd s.M (bX + a) = Xi a) (t : Digest)
    (hT : [rd s.M rQ0, rd s.M rQ1, rd s.M rQ2, rd s.M rQ3] = packBytes t.toList) :
    (∀ k, ansIdx L t = some k → ∃ b < L.length,
      rd (semXIR (crTape c π L) (lookIR4 bX pL) s).M rLo = toWord b ∧
      rd (semXIR (crTape c π L) (lookIR4 bX pL) s).M rFd = 1 ∧ Xi b = toWord (posE4 pL L k)) ∧
    (ansIdx L t = none → rd (semXIR (crTape c π L) (lookIR4 bX pL) s).M rFd = 0) ∧
    (∀ x, regs ≤ x → rd (semXIR (crTape c π L) (lookIR4 bX pL) s).M x = rd s.M x) ∧
    Inv (semXIR (crTape c π L) (lookIR4 bX pL) s).M ∧
    (∀ r, 117 ≤ r → r < regs → rd (semXIR (crTape c π L) (lookIR4 bX pL) s).M r = rd s.M r) := by
  set I := crTape c π L with hI
  obtain ⟨l1, l2, l3⟩ := lookIR4_sem hbX hbX2 hpL I s hM (n := L.length) (X := Xi) (cr_tp_posL hD)
    hD.small hT hXs
  obtain ⟨hmono, hpure⟩ := lookup_pure4 c π L hD.hs hD.hq hD.ht hX t
  obtain ⟨b1, b2, b3⟩ := bsRun_spec (p := ltT I Xi (packBytes t.toList)) (n := L.length)
    (by have := hD.small; (clear * - this; omega)) hmono
  obtain ⟨hsome, hnone⟩ := hpure _ b1 b2 b3
  refine ⟨fun k hk => ?_, fun hk => ?_, l3, inv_sem I (cr_wf_look bX pL) hM,
    fun r hr hr2 => frame I _ s (cr_wf_look bX pL) hM r hr2 (cr_look_nw bX pL (.inl hr))⟩
  · obtain ⟨hb, e⟩ := hsome k hk
    obtain ⟨hkl, hkc⟩ := ansIdx_lt hk
    refine ⟨_, hb, l1, ?_, e⟩
    rw [l2, hXs _ hb, e, ansW_entry4 c π L hD.hs hD.hq hD.ht hkl, hkc]
    simp [hb, bW]
  · rw [l2]
    by_cases hb : (bsRun (ltT I Xi (packBytes t.toList)) 64 (0, L.length)).1 < L.length
    · rw [hXs _ hb]
      have := hnone hk _ hb
      simp [hb, bW]
      exact this
    · simp [hb, bW]
theorem cr_get_sem (I : Array Word) (s : St) (hM : Inv s.M) {b x : ℕ} (hb : b < 2 ^ 62)
    (hx : x < 2 ^ 64) (hL : rd s.M rLo = toWord b) (hX : rd s.M (bX + b) = toWord x) :
    rd (semXIR I (crGet bX) s).M crX = toWord x ∧ rd (semXIR I (crGet bX) s).M crQn = I.getD x 0 := by
  have hs := hM.1
  simp only [regs] at hs
  simp only [crGet, semXIR, runPrims, List.foldl, Prim.run]
  refine ⟨?_, ?_⟩ <;>
  simp (disch := first | decide | (simp only [size_set, crK, crAd, crX, crQn]; (clear * - s bX pL b x hs; omega)))
    only [rd_set_self, rd_set_ne]
  all_goals
    rw [hL, add_toWord, toNat_toWord (by (clear * - hbX2 hb; omega)), rd_set_ne (by simp only [crAd, regs] at hbX ⊢; (clear * - hbX hbX2 hb; omega)),
      rd_set_ne (by simp only [crK, regs] at hbX ⊢; (clear * - hbX hbX2 hb; omega)), show b + bX = bX + b by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega), hX]
  rw [toNat_toWord hx]
end Read
theorem cr_wf_copyBody : WF crCopyBody := by
  simp +decide only [crCopyBody, WF, Prim.dst, crV, crMk, crK, crWA, crTA, cr8, cTmp, and_true]
theorem cr_copyBody_sem (I : Array Word) (s : St) (hM : Inv s.M) {x : Word} {ql a j : ℕ}
    (hql : ql < 2 ^ 64) (ha : regs ≤ a + j) (ha2 : a + j + 1 < 2 ^ 64) (hj : 8 * (j + 1) < 2 ^ 64)
    (has : a + j < s.M.size) (hA : rd s.M crWA = toWord (a + j))
    (hT : rd s.M crTA = x + toWord (1 + j)) (h8 : rd s.M cr8 = toWord (8 * j))
    (hQ : rd s.M crQe = toWord ql) :
    rd (semXIR I crCopyBody s).M (a + j) = crCpW I x ql j ∧
    (∀ y, regs ≤ y → y ≠ a + j → rd (semXIR I crCopyBody s).M y = rd s.M y) ∧
    rd (semXIR I crCopyBody s).M crWA = toWord (a + (j + 1)) ∧
    rd (semXIR I crCopyBody s).M crTA = x + toWord (1 + (j + 1)) ∧
    rd (semXIR I crCopyBody s).M cr8 = toWord (8 * (j + 1)) ∧
    rd (semXIR I crCopyBody s).M crQe = toWord ql ∧
    rd (semXIR I crCopyBody s).M crP = rd s.M crP := by
  have hs := hM.1
  have h1 : rd s.M cOne = 1 := hM.2 0 (by decide)
  simp only [regs] at hs ha
  have wf1 : WF (.seq (.input crV crTA) (.blk [.op .ltu crMk cr8 crQe, .const crK 0,
      .op .sub crMk crK crMk, .op .and crV crV crMk])) := by
    simp +decide only [WF, Prim.dst, crV, crMk, crK, and_true]
  have v1 : rd (semXIR I (.seq (.input crV crTA) (.blk [.op .ltu crMk cr8 crQe, .const crK 0,
      .op .sub crMk crK crMk, .op .and crV crV crMk])) s).M crV = crCpW I x ql j := by
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [size_set, crV, crMk, crK]; (clear * - s ql a j hs; omega))) only
      [rd_set_self, rd_set_ne]
    rw [hT, h8, hQ, cr_mask_ltu, crCpW]
    by_cases hc : 8 * j < ql
    · rw [if_pos ((toWord_lt_toWord (by (clear * - hj; omega)) hql).2 hc), if_pos hc]
    · rw [if_neg (fun h => hc ((toWord_lt_toWord (by (clear * - hj; omega)) hql).1 h)), if_neg hc]
  have fr1 : ∀ r, r = crWA ∨ r = crTA ∨ r = cr8 ∨ r = crQe ∨ r = crP ∨ r = cOne →
      rd (semXIR I (.seq (.input crV crTA) (.blk [.op .ltu crMk cr8 crQe, .const crK 0,
        .op .sub crMk crK crMk, .op .and crV crV crMk])) s).M r = rd s.M r := fun r hr =>
    frame I _ s wf1 hM r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp +decide only [Writes, Prim.dst, crV, crMk, crK, crWA, crTA, cr8, crQe, crP, cOne,
          or_false])
  have hh1 : ∀ y, regs ≤ y → rd (semXIR I (.seq (.input crV crTA) (.blk [.op .ltu crMk cr8 crQe,
      .const crK 0, .op .sub crMk crK crMk, .op .and crV crV crMk])) s).M y = rd s.M y :=
    hframe I _ s (by simp +decide only [Lo, Prim.dst, regs, crV, crMk, crK, and_true])
  have hM1 := inv_sem I wf1 hM
  have hsz1 := size_sem I (.seq (.input crV crTA) (.blk [.op .ltu crMk cr8 crQe, .const crK 0,
      .op .sub crMk crK crMk, .op .and crV crV crMk])) s
  have e : semXIR I crCopyBody s = semXIR I (.seq (.store crWA crV) (.blk [.op .add crWA crWA cOne,
      .op .add crTA crTA cOne, .const crK 8, .op .add cr8 cr8 crK])) (semXIR I (.seq (.input crV crTA)
      (.blk [.op .ltu crMk cr8 crQe, .const crK 0, .op .sub crMk crK crMk, .op .and crV crV crMk]))
      s) := rfl
  rw [e]
  generalize semXIR I (.seq (.input crV crTA) (.blk [.op .ltu crMk cr8 crQe, .const crK 0,
    .op .sub crMk crK crMk, .op .and crV crV crMk])) s = s1 at v1 fr1 hh1 hM1 hsz1
  have hs1 := hM1.1
  simp only [regs] at hs1
  have hA1 : rd s1.M crWA = toWord (a + j) := (fr1 _ (.inl rfl)).trans hA
  have hsz : a + j < s1.M.size := by (clear * - has hsz1; omega)
  have st : ∀ i, i ≠ cTmp → rd (storeM s1.M crWA crV) i =
      if i = a + j then rd s1.M crV else rd s1.M i := fun i hi =>
    rd_storeM hM1 hA1 (by simp only [regs]; (clear * - ha; omega)) (by (clear * - ha ha2; omega)) hsz (by decide) (by decide) hi
  rw [semXIR_seq]
  have e2 : semXIR I (.store crWA crV) s1 = ⟨storeM s1.M crWA crV, s1.o⟩ := rfl
  rw [e2]
  have hc1 : rd s1.M cOne = 1 := (fr1 _ (.inr (.inr (.inr (.inr (.inr rfl)))))).trans h1
  have hM2 : Inv (storeM s1.M crWA crV) := inv_sem I (P := .store crWA crV)
    (by simp +decide only [WF, crWA, cTmp]) hM1
  have hs2 := hM2.1
  simp only [regs, size_storeM] at hs2
  have reg : ∀ r, r < 256 → r ≠ cTmp → rd (storeM s1.M crWA crV) r = rd s1.M r := fun r hr hrt => by
    rw [st r hrt, if_neg (by (clear * - ha ha2 hr; omega))]
  simp only [semXIR, runPrims, List.foldl, Prim.run]
  refine ⟨?_, fun y hy hne => ?_, ?_⟩
  · rw [rd_set_ne (by simp only [cr8]; (clear * - ha ha2; omega)), rd_set_ne (by simp only [crK]; (clear * - ha ha2; omega)),
      rd_set_ne (by simp only [crTA]; (clear * - ha ha2; omega)), rd_set_ne (by simp only [crWA]; (clear * - ha ha2; omega)),
      st _ (by simp only [cTmp]; (clear * - ha ha2; omega)), if_pos rfl, v1]
  · simp only [regs] at hy
    rw [rd_set_ne (by simp only [cr8]; (clear * - hy; omega)), rd_set_ne (by simp only [crK]; (clear * - hy; omega)),
      rd_set_ne (by simp only [crTA]; (clear * - hy; omega)), rd_set_ne (by simp only [crWA]; (clear * - hy; omega)),
      st _ (by simp only [cTmp]; (clear * - hy; omega)), if_neg hne, hh1 y (by simp only [regs]; omega)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  simp (disch := first | decide | (simp only [size_set, size_storeM, crWA, crTA, crK, cr8]; (clear * - s1 s ql a j hs hsz1; omega)))
    only [rd_set_self, rd_set_ne]
  · rw [reg _ (by decide) (by decide), reg _ (by decide) (by decide), hA1, hc1, add_one_toWord,
      Nat.add_assoc]
  · rw [reg _ (by decide) (by decide), reg _ (by decide) (by decide), fr1 _ (.inr (.inl rfl)), hT,
      hc1]
    show x + toWord (1 + j) + 1 = _
    rw [BitVec.add_assoc, toWord_add_one, Nat.add_assoc]
  · rw [reg _ (by decide) (by decide), fr1 _ (.inr (.inr (.inl rfl))), h8,
      show (8 : Word) = toWord 8 from rfl, add_toWord]
    congr 1
  · rw [reg _ (by decide) (by decide), fr1 _ (.inr (.inr (.inr (.inl rfl)))), hQ]
  · rw [reg _ (by decide) (by decide), fr1 _ (.inr (.inr (.inr (.inr (.inl rfl)))))]
theorem cr_copyLoop (I : Array Word) {x : Word} {ql a nw : ℕ} (hql : ql < 2 ^ 64) (ha : regs ≤ a)
    (ha2 : a + nw + 2 < 2 ^ 64) (hnw : nw < 2 ^ 60) :
    ∀ (m j : ℕ) (s : St), j + m ≤ nw → Inv s.M → a + nw ≤ s.M.size →
      rd s.M crWA = toWord (a + j) → rd s.M crTA = x + toWord (1 + j) →
      rd s.M cr8 = toWord (8 * j) → rd s.M crQe = toWord ql →
      (∀ i, j ≤ i → i < j + m →
        rd (iterL (semXIR I crCopyBody) crCw m s).M (a + i) = crCpW I x ql i) ∧
      (∀ y, regs ≤ y → (y < a + j ∨ a + j + m ≤ y) →
        rd (iterL (semXIR I crCopyBody) crCw m s).M y = rd s.M y) ∧
      Inv (iterL (semXIR I crCopyBody) crCw m s).M ∧
      rd (iterL (semXIR I crCopyBody) crCw m s).M crWA = toWord (a + (j + m)) ∧
      rd (iterL (semXIR I crCopyBody) crCw m s).M crP = rd s.M crP
  | 0, j, s, _, hM, _, hA, _, _, _ =>
    ⟨fun i h1 h2 => by (clear * - h1 h2; omega), fun _ _ _ => rfl, hM, by show rd s.M crWA = _; rw [hA, Nat.add_zero],
      rfl⟩
  | m + 1, j, s, hjm, hM, hsz, hA, hT, h8, hQ => by
    obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := cr_copyBody_sem I s hM hql
      (by simp only [regs] at *; (clear * - ha; omega)) (by (clear * - ha2 hjm; omega)) (by (clear * - hnw hjm; omega)) (by (clear * - hjm hsz; omega)) hA hT h8 hQ
    have hM1 := inv_sem I cr_wf_copyBody hM
    have hM' : Inv (decS crCw (semXIR I crCopyBody s)).M := inv_decS hM1 (by decide)
    have dk : ∀ r, r ≠ crCw → rd (decS crCw (semXIR I crCopyBody s)).M r =
        rd (semXIR I crCopyBody s).M r := fun r hr => rd_decS (Ne.symm hr) _
    have hsz' : a + nw ≤ (decS crCw (semXIR I crCopyBody s)).M.size := by
      rw [size_decS, size_sem]; exact hsz
    have hy : ∀ y, regs ≤ y → y ≠ crCw := fun y hy => by simp only [crCw, regs] at *; (clear * - hy; omega)
    obtain ⟨d1, d2, d3, d4, d5⟩ := cr_copyLoop I hql ha ha2 hnw m (j + 1) _ (by (clear * - hjm; omega)) hM' hsz'
      (by rw [dk _ (by decide), c3])
      (by rw [dk _ (by decide), c4]) (by rw [dk _ (by decide), c5]) (by rw [dk _ (by decide), c6])
    simp only [iterL]
    refine ⟨fun i h1 h2 => ?_, fun y hy1 hy2 => ?_, d3,
      by rw [d4, show j + 1 + m = j + (m + 1) by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)], ?_⟩
    · by_cases hij : i = j
      · subst hij
        rw [d2 _ (by simp only [regs] at *; (clear * - ha; omega)) (.inl (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - a i; omega)))), dk _ (hy _ (by
          simp only [regs] at *; (clear * - ha; omega))), c1]
      · exact d1 i (by (clear * - h1 hij; omega)) (by (clear * - h2; omega))
    · rw [d2 _ hy1 (by (clear * - hy2; omega)), dk _ (hy _ hy1), c2 _ hy1 (by (clear * - hy2; omega))]
    · rw [d5, dk _ (by decide), c7]
end Lvm.X
end
namespace Lvm.X
open RecursionFast
attribute [local irreducible] entryK storeM
section Read2
variable {c : Digest} {π : Proof} {L : Log} {bX pL : ℕ}
variable (hbX : regs ≤ bX) (hbX2 : bX ≤ 2 ^ 60) (hpL : pL ≤ 2 ^ 60)
include hbX hbX2 hpL
end Read2
end Lvm.X
end ScopeLvmXRead2
end
section
set_option autoImplicit false
namespace Multiproof.TruncatedMerkle
open RecursionFast Lvm.X
theorem ofLE_concat (a b : List UInt8) : ofLE (a ++ b) = ofLE a + 256 ^ a.length * ofLE b := by
  induction a with
  | nil => simp [ofLE]
  | cons x a ih =>
    rw [List.cons_append, ofLE_cons, ih, ofLE_cons, List.length_cons, Nat.pow_succ]
    ring
theorem ofLE_split (xs : List UInt8) (n : Nat) (h : n ≤ xs.length) :
    ofLE xs = ofLE (xs.take n) + 256 ^ n * ofLE (xs.drop n) := by
  conv_lhs => rw [← List.take_append_drop n xs]
  rw [ofLE_concat, List.length_take, Nat.min_eq_left h]
theorem ofLE_drop_div (xs : List UInt8) (n : Nat) (h : n ≤ xs.length) :
    ofLE xs / 256 ^ n = ofLE (xs.drop n) := by
  have small := ofLE_lt (xs.take n)
  rw [List.length_take, Nat.min_eq_left h] at small
  rw [ofLE_split xs n h, Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt small, Nat.zero_add]
def lanes (d : Digest) : List Word := packBytes d.toList
end Multiproof.TruncatedMerkle
end
section
section BroadPackedBundle0137Part1
section ScopeLvm6QLinkBridge
set_option autoImplicit false
namespace Lvm6.Q
open RecursionFast Lvm Lvm.Replay Lvm.QLink
def lens6 (P : List PE6) : List ℕ := P.map PE6.len
def bOff6 (P : List PE6) (i : ℕ) : ℕ := 1 + slenS ((lens6 P).take i)
def eLane6 (P : List PE6) (i : ℕ) : ℕ := bOff6 P i / 8
def ansLane6 (P : List PE6) (i : ℕ) : ℕ :=
  if i = 0 then 2 else eLane6 P i + 1 + (P.getD i default).len / 8
def ansBit6 (P : List PE6) (ws : List Word) (e n : ℕ) : Bool :=
  (lw ws (ansLane6 P e + n / 64)).testBit (n % 64)
def posL6 (P : List PE6) (ws : List Word) (e s h : ℕ) : ℕ :=
  ((List.range h).map fun z => if ansBit6 P ws e (s + z) then 2 ^ z else 0).sum
def lane1C6 : ℕ := ofLE (0 :: q06)
def entryOk6 (P : List PE6) (e : PE6) (i : ℕ) : Bool :=
  match e.k with
  | .q0 => i == 0 && e.len == 7
  | .seed => i == 1 && decide (64 ≤ e.len)
  | .fs st _ => decide (32 ≤ e.len) && decide (st < i) && decide (1 ≤ i)
  | .leaf => decide (1 ≤ i)
  | .node pd sh h lvl cap =>
    e.len == 64 && decide (2 ≤ i) && decide (lvl < h) && decide (sh + h ≤ 128) && decide (pd < i) &&
      decide (1 ≤ pd) &&
      (match cap with
       | none => true
       | some (ce, co, path) => co % 8 == 0 && decide (path ≤ h) && decide (32 ≤ co) &&
           decide (co + 32 * 2 ^ (h - path) ≤ (P.getD ce default).len) && decide (1 ≤ ce) && decide (ce < i))
def streamOkL6 (P : List PE6) : Bool :=
  (P.tail.all fun e => e.len % 8 == 0) && P.zipIdx.all fun x => entryOk6 P x.1 x.2
section
variable {P : List PE6}
theorem lens6_length (P : List PE6) : (lens6 P).length = P.length := by simp [lens6]
theorem lens6_getD (P : List PE6) (i : ℕ) : (lens6 P).getD i 0 = (P.getD i default).len := by
  simp only [lens6, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases P[i]? <;> rfl
theorem bOff6_succ (P : List PE6) {i : ℕ} (hi : i < P.length) :
    bOff6 P (i + 1) = bOff6 P i + 40 + (P.getD i default).len := by
  simp only [bOff6, slenS]
  rw [List.take_add_one, List.getElem?_eq_getElem (by rw [lens6_length]; exact hi)]
  simp only [Option.toList_some, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Nat.add_zero]
  rw [← lens6_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [lens6_length]; exact hi)]
  simp; omega
theorem hashedLen6_eq (P : List PE6) : hashedLen6 P = 1 + slenS (lens6 P) := by
  simp [hashedLen6, slenS, lens6, Function.comp_def]
theorem bOff6_end (P : List PE6) : bOff6 P P.length = hashedLen6 P := by
  simp only [bOff6, hashedLen6_eq]; rw [← lens6_length, List.take_length]
theorem bOff6_mono (P : List PE6) : ∀ {i j : ℕ}, i ≤ j → j ≤ P.length → bOff6 P i ≤ bOff6 P j
  | i, j, hij, hj => by
    induction j with
    | zero => have : i = 0 := by omega
              subst this; exact le_rfl
    | succ j ih =>
      rcases Nat.lt_or_ge i (j + 1) with h | h
      · rw [bOff6_succ P (by omega)]; have := ih (by omega) (by omega); omega
      · have : i = j + 1 := by omega
        subst this; exact le_rfl
theorem entry6_end (P : List PE6) {i : ℕ} (hi : i < P.length) :
    bOff6 P i + 40 + (P.getD i default).len ≤ hashedLen6 P := by
  rw [← bOff6_succ P hi, ← bOff6_end]; exact bOff6_mono P (by omega) le_rfl
end
section
variable {P : List PE6} {ws : List Word}
theorem decode6_getD (P : List PE6) (ws : List Word) {i : ℕ} (hi : i < P.length) :
    (decode6 P ws).getD i dflt = entryAt (wordsBytes ws) (bOff6 P i) (P.getD i default).len := by
  rw [decode6, show P.map PE6.len = lens6 P from rfl, readEntries_getD _ _ _ _ (by rw [lens6_length]; exact hi),
    lens6_getD]; rfl
theorem decode6_length (P : List PE6) (ws : List Word) : (decode6 P ws).length = P.length := by
  rw [decode6, readEntries_length, List.length_map]
theorem bl_qOf6 (P : List PE6) (ws : List Word) {i : ℕ} (hi : i < P.length) :
    bl (qOf (decode6 P ws) i) = ((wordsBytes ws).drop (bOff6 P i + 8)).take (P.getD i default).len := by
  simp only [qOf, decode6_getD P ws hi, entryAt]; rfl
theorem aOf_toList6 (P : List PE6) (ws : List Word) {i : ℕ} (hi : i < P.length)
    (hB : bOff6 P i + 40 + (P.getD i default).len ≤ (wordsBytes ws).length) :
    (aOf (decode6 P ws) i).toList = ((wordsBytes ws).drop (bOff6 P i + 8 + (P.getD i default).len)).take 32 := by
  simp only [aOf, decode6_getD P ws hi, entryAt, Vector.toList_ofFn]
  refine List.ext_getElem (by simp only [List.length_ofFn, List.length_take, List.length_drop]; omega)
    fun x h1 h2 => ?_
  simp only [List.length_ofFn] at h1
  rw [List.getElem_ofFn, List.getElem_take, List.getElem_drop, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega), Option.getD_some]
theorem qOf_size6 (P : List PE6) (ws : List Word) {i : ℕ} (hi : i < P.length)
    (hB : bOff6 P i + 40 + (P.getD i default).len ≤ (wordsBytes ws).length) :
    (qOf (decode6 P ws) i).size = (P.getD i default).len := by
  rw [size_bl, bl_qOf6 P ws hi, List.length_take, List.length_drop]; omega
theorem hB6 (hw : hashedLen6 P ≤ 8 * ws.length) {i : ℕ} (hi : i < P.length) :
    bOff6 P i + 40 + (P.getD i default).len ≤ (wordsBytes ws).length := by
  rw [wordsBytes_length]; have := entry6_end P hi; omega
end
theorem testBit_two (u0 u1 : ℕ) (h0 : u0 < 2 ^ 64) (n : ℕ) :
    (u0 + 2 ^ 64 * u1).testBit n = (if n < 64 then u0.testBit n else u1.testBit (n - 64)) := by
  rw [show u0 + 2 ^ 64 * u1 = 2 ^ 64 * u1 + u0 by ring, Nat.testBit_two_pow_mul_add _ h0]
theorem posOf_lt (tr : Trace) (pd sh h : ℕ) : posOf tr pd sh h < 2 ^ h := Nat.mod_lt _ (Nat.two_pow_pos h)
theorem posL6_eq (P : List PE6) (ws : List Word) (A e s : ℕ) :
    ∀ k, (∀ n, s ≤ n → n < s + k → ansBit6 P ws e n = A.testBit n) → posL6 P ws e s k = (A >>> s) % 2 ^ k
  | 0, _ => by simp [posL6, Nat.mod_one]
  | k + 1, hb => by
    have ih := posL6_eq P ws A e s k (fun n h1 h2 => hb n h1 (by omega))
    simp only [posL6, List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero] at ih ⊢
    rw [ih, Nat.mod_pow_succ, hb (s + k) (by omega) (by omega), Nat.shiftRight_eq_div_pow,
      Nat.div_div_eq_div_mul, ← Nat.pow_add, ← Nat.toNat_testBit]
    cases A.testBit (s + k) <;> simp
theorem posL6_lt (P : List PE6) (ws : List Word) (e s : ℕ) : ∀ h, posL6 P ws e s h < 2 ^ h
  | 0 => by simp [posL6]
  | h + 1 => by
    have : posL6 P ws e s (h + 1) = posL6 P ws e s h + (if ansBit6 P ws e (s + h) then 2 ^ h else 0) := by
      simp [posL6, List.range_succ]
    rw [this, Nat.pow_succ]; have := posL6_lt P ws e s h
    split <;> omega
section
variable {P : List PE6} {ws : List Word}
end
theorem first16_6 : enc64 lane0C ++ enc64 lane1C6 =
    [0x54, 7, 0, 0, 0, 0, 0, 0, 0, 0x6C, 0x76, 0x6D, 0x36, 0x2F, 0x31, 0] := by decide
section
variable {P : List PE6} {c : Digest} {ws : List Word}
end
end Lvm6.Q
end ScopeLvm6QLinkBridge
end BroadPackedBundle0137Part1
section BroadPackedBundle0154
section ScopeLvm6QLink
set_option autoImplicit false
namespace Lvm6.Q
open RecursionFast Lvm Lvm.Replay Lvm.QLink Lvm.Loop Lvm.Loop.Build
structure Open6Q where
  i0 : ℕ
  t : ℕ
  row : ℕ
  path : ℕ
  h : ℕ
  pd0 : ℕ
  per : ℕ
  ce : ℕ
  co : ℕ
  deriving DecidableEq, Repr, Inhabited
def opensGo (lv : ℕ → Lv) : WS6 → List It → List Open6Q
  | _, [] => []
  | w, it :: its =>
    (match it with
     | .open i =>
       let L := lv i
       match w.caps.find? (·.1 == i) with
       | none => []
       | some (_, ce, co, _) =>
         [⟨w.i, L.t, L.leaf, L.path, L.ht, w.i - 1 - L.gap - (L.d - 1), ppa L.ht, ce, co⟩]
     | _ => []) ++ opensGo lv (walkIt lv w it).2 its
def opens6 (lv : ℕ → Lv) (its : List It) : List Open6Q := opensGo lv w06 its
section
variable {P : List PE6} {os : List Open6Q}
def slotOff6 (o : Open6Q) (y : ℕ) : ℕ := if y = 0 then 0 else 5 + o.row / 8 + 13 * (y - 1)
def posStride6 (o : Open6Q) : ℕ := 5 + o.row / 8 + 13 * o.path
end
structure Layout6 where
  sb : ℕ
  fg : ℕ
  qt : ℕ
  bb : ℕ
  m : ℕ
  K : ℕ
  aQ : ℕ
  cp : ℕ
  deriving Repr, Inhabited
def bitBase6 (os : List Open6Q) (lay : Layout6) (k : ℕ) : ℕ :=
  lay.bb + ((os.take k).map fun o => padT o.t * o.h).sum
def qltEntries6 (P : List PE6) (lay : Layout6) : List (ℕ × ℕ × ℕ) :=
  [(lay.sb, lay.sb + 1, lane0C), (lay.sb + 1, lay.sb + 2, lane1C6)] ++
  (P.zipIdx.filterMap fun x => match x.1.k with
    | .fs st _ => some (lay.sb + eLane6 P x.2, lay.sb + ansLane6 P st, x.1.len)
    | .seed => some (lay.sb + eLane6 P x.2, lay.sb + ansLane6 P 0, x.1.len)
    | _ => none) ++
  ((List.range (17 * nBlk (hashedLen6 P) - hashedLen6 P / 8)).map fun k =>
    let q := hashedLen6 P / 8 + k
    (lay.sb + q, lay.sb + q + 1, padLane (hashedLen6 P) q))
def qltPadded6 (P : List PE6) (lay : Layout6) : List (ℕ × ℕ × ℕ) :=
  qltEntries6 P lay ++ List.replicate (2 ^ lay.aQ - (qltEntries6 P lay).length) (lay.sb, lay.sb + 1, lane0C)
def qltData6 (P : List PE6) (lay : Layout6) : List FK := tblOf (qltPadded6 P lay)
def openLoops6 (P : List PE6) (lay : Layout6) (zo bo : ℕ) (o : Open6Q) : BM Unit := do
  let ℓO := eLane6 P o.i0
  let Sj := posStride6 o
  let capL := eLane6 P o.ce + 1 + o.co / 8
  let _ ← seqAll ((pchunks o.t).map fun c => do
    let gz := zo + 2 ^ lay.K - realCount o.t c.1 c.2
    capLoop [c.2] (lay.sb + ℓO + Sj * c.1) o.row (lay.sb + ℓO + Sj * c.1 + slotOff6 o o.path + 9)
      (lay.sb + capL) lay.sb lay.m [Sj] (bo + o.h * c.1 + o.path) [o.h] (o.h - o.path) gz [1]
    let _ ← seqAll ((chunks o.path).map fun d =>
      nodeLoop [d.2, c.2] (lay.sb + ℓO + Sj * c.1 + slotOff6 o (d.1 + 1))
        (lay.sb + ℓO + Sj * c.1 + slotOff6 o (d.1 + 1) + 1) (lay.sb + ℓO + Sj * c.1 + slotOff6 o (d.1 + 1) + 5)
        (lay.sb + ℓO + Sj * c.1 + slotOff6 o (d.1 + 1) - 4) [13, Sj]
        (bo + o.h * c.1 + d.1) [1, o.h] gz [0, 1])
    pure ())
  pure ()
def seedChk (P : List PE6) (lay : Layout6) : BM Unit :=
  if (P.getD 1 default).k = .seed then do
    let _ ← forN 4 fun l => assertEq (kc (lay.sb + eLane6 P 1 + 5 + l)) (kc (lay.cp + l)) (kc lay.fg)
    pure ()
  else pure ()
def qlink6 (P : List PE6) (os : List Open6Q) (lay : Layout6) : BM Unit := do
  let zo ← stepArr lay.K (kc lay.fg)
  qltLoop lay.aQ lay.qt lay.sb lay.m (kc lay.fg)
  let _ ← seqAll ((List.range os.length).map fun k => openLoops6 P lay zo (bitBase6 os lay k) (os.getD k default))
  seedChk P lay
theorem qltPadded6_length (P : List PE6) (lay : Layout6) (h : (qltEntries6 P lay).length ≤ 2 ^ lay.aQ) :
    (qltPadded6 P lay).length = 2 ^ lay.aQ := by
  simp [qltPadded6]; omega
section
variable {P : List PE6} {os : List Open6Q} {lay : Layout6} {ws : List Word} {c : Ctx} {M : Mem}
end
section
variable {P : List PE6} {os : List Open6Q} {lay : Layout6} {ws : List Word} {c : Ctx} {M : Mem}
end
section
variable {P : List PE6} {os : List Open6Q} {lay : Layout6} {ws : List Word} {c : Ctx} {M : Mem}
end
end Lvm6.Q
end ScopeLvm6QLink
section ScopeLvm6QltF
set_option autoImplicit false
namespace Lvm6.Q
open RecursionFast Lvm Lvm.Replay Lvm.QLink Lvm.Loop Lvm.Loop.Build
def offsL : List PE6 → ℕ → List ℕ
  | [], a => [a]
  | e :: es, a => a :: offsL es (a + 40 + e.len)
theorem offsL_getD : ∀ (P : List PE6) (a i : ℕ),
    (offsL P a).getD (min i P.length) 0 = a + slenS ((lens6 P).take i)
  | [], a, i => by simp [offsL, lens6, slenS]
  | e :: es, a, 0 => by simp [offsL, slenS]
  | e :: es, a, i + 1 => by
    have h : min (i + 1) (e :: es).length = min i es.length + 1 := by simp [Nat.add_min_add_right]
    rw [h, offsL, List.getD_cons_succ, offsL_getD es]
    simp only [lens6, List.map_cons, List.take_succ_cons, slenS, List.sum_cons]
    omega
def eLaneF (A : Array ℕ) (n i : ℕ) : ℕ := A.getD (min i n) 0 / 8
def ansLaneF (A : Array ℕ) (PA : Array PE6) (n i : ℕ) : ℕ :=
  if i = 0 then 2 else eLaneF A n i + 1 + (PA.getD i default).len / 8
theorem eLaneF_eq (P : List PE6) (i : ℕ) : eLaneF (offsL P 1).toArray P.length i = eLane6 P i := by
  rw [eLaneF, Array.getD_eq_getD_getElem?, List.getElem?_toArray, ← List.getD_eq_getElem?_getD, offsL_getD]
  rfl
theorem ansLaneF_eq (P : List PE6) (i : ℕ) : ansLaneF (offsL P 1).toArray P.toArray P.length i = ansLane6 P i := by
  rw [ansLaneF, eLaneF_eq, Array.getD_eq_getD_getElem?, List.getElem?_toArray, ← List.getD_eq_getElem?_getD]
  rfl
def qltEntries6F (P : List PE6) (lay : Layout6) : List (ℕ × ℕ × ℕ) :=
  let A := (offsL P 1).toArray
  let PA := P.toArray
  let n := P.length
  let H := hashedLen6 P
  [(lay.sb, lay.sb + 1, lane0C), (lay.sb + 1, lay.sb + 2, lane1C6)] ++
  (P.zipIdx.filterMap fun x => match x.1.k with
    | .fs st _ => some (lay.sb + eLaneF A n x.2, lay.sb + ansLaneF A PA n st, x.1.len)
    | .seed => some (lay.sb + eLaneF A n x.2, lay.sb + ansLaneF A PA n 0, x.1.len)
    | _ => none) ++
  ((List.range (17 * nBlk H - H / 8)).map fun k =>
    let q := H / 8 + k
    (lay.sb + q, lay.sb + q + 1, padLane H q))
theorem qltEntries6F_eq (P : List PE6) (lay : Layout6) : qltEntries6F P lay = qltEntries6 P lay := by
  simp only [qltEntries6F, qltEntries6, ansLaneF_eq, eLaneF_eq] <;> rfl
def qltData6F (P : List PE6) (lay : Layout6) : List FK :=
  let E := qltEntries6F P lay
  tblOf (E ++ List.replicate (2 ^ lay.aQ - E.length) (lay.sb, lay.sb + 1, lane0C))
theorem qltData6F_eq (P : List PE6) (lay : Layout6) : qltData6F P lay = qltData6 P lay := by
  simp only [qltData6F, qltData6, qltPadded6, qltEntries6F_eq]
end Lvm6.Q
end ScopeLvm6QltF
end BroadPackedBundle0154
end
