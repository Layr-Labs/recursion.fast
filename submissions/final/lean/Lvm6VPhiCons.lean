import Lvm6VPhiRK
import PackedBundle0220Part1
import Lvm6PhBTyCheck
import PackedBundle0171Part2
import PackedBundle0205
section BroadPackedBundle0235
section ScopeLvm6VPhiPT
set_option autoImplicit false
namespace Lvm6.V
open LeanVM.Parameters Lvm Lvm.E2V Lvm.Typed Lvm.Loop
@[inline] def klG (t : Array FE2 × ℕ) (i : ℕ) (slow : Unit → FE2) : FE2 := if i < t.2 then t.1.getD i 0 else slow ()
theorem klG_eq (t : Array FE2 × ℕ) (ρ : List FE2) (h : (t.1 = eqKernelAF ρ ∧ t.2 = 2 ^ ρ.length) ∨ t.2 = 0)
    (i : ℕ) : klG t i (fun _ => eqAtF ρ i) = eqAtF ρ i :=
  klF_eq t.1 t.2 ρ h i
@[inline] def ktG (kt : Array (Array FE2 × ℕ)) (ρ : List FE2) (k i : ℕ) : FE2 :=
  klG (kt.getD k (#[], 0)) i fun _ => eqAtF (ρ.take k) i
theorem ktG_eq (kt : Array (Array FE2 × ℕ)) (ρ : List FE2) (k i : ℕ) : ktG kt ρ k i = ktF kt ρ k i := rfl
def segTab (f : ℕ → List FE2) (ks : List ℕ) : Array (Array FE2 × ℕ) :=
  ((List.range 22).map fun k => if k ∈ ks then (kerF (f k), 2 ^ (f k).length) else (#[], 0)).toArray
theorem segTab_ok (f : ℕ → List FE2) (ks : List ℕ) (k i : ℕ) :
    klG ((segTab f ks).getD k (#[], 0)) i (fun _ => eqAtF (f k) i) = eqAtF (f k) i := by
  apply klG_eq
  unfold segTab
  by_cases hk : k < 22
  · rw [getD_mapRange 22 _ _ k hk]
    split
    · exact Or.inl ⟨kerF_eq _, rfl⟩
    · exact Or.inr rfl
  · right
    simp [Array.getD, hk]
def kpair (ρ : List FE2) (K : Array FE2) : Array FE2 × ℕ := (K, 2 ^ ρ.length)
theorem kpair_ok (ρ : List FE2) (K : Array FE2) (hK : K = kerF ρ) (i : ℕ) :
    klG (kpair ρ K) i (fun _ => eqAtF ρ i) = eqAtF ρ i :=
  klG_eq _ ρ (Or.inl ⟨by rw [kpair, hK, kerF_eq], rfl⟩) i
def sfSeg (p : List FE2) (K : ℕ) : List FE2 := if K ≤ 11 then (p.drop K).take (11 - K) else p.drop K
@[inline] def sufT (p : List FE2) (st : Array (Array FE2 × ℕ)) (hi : Array FE2 × ℕ) (K v : ℕ) : FE2 :=
  let t := st.getD K (#[], 0)
  if K ≤ 11 then
    let s := 2 ^ (11 - K)
    mulE (klG t (v % s) fun _ => eqAtF (sfSeg p K) (v % s)) (klG hi (v / s) fun _ => eqAtF (p.drop 11) (v / s))
  else klG t v fun _ => eqAtF (sfSeg p K) v
def kerTabS2 (ρ : List FE2) (ks : List ℕ) (K11 : Array FE2) : Array (Array FE2 × ℕ) :=
  ((List.range 22).map fun k =>
    if k ∈ ks then (if k = 11 then K11 else if k = 12 ∧ 12 ≤ ρ.length then kerStep K11 (ρ.getD 11 0)
      else kerF (ρ.take k), 2 ^ (ρ.take k).length) else (#[], 0)).toArray
theorem kerF_take_succ (ρ : List FE2) (k : ℕ) (hk : k < ρ.length) :
    kerF (ρ.take (k + 1)) = kerStep (kerF (ρ.take k)) (ρ.getD k 0) := by
  unfold kerF
  rw [List.take_add_one, List.foldl_append, List.getElem?_eq_getElem hk, List.getD_eq_getElem _ _ hk]
  rfl
theorem ktFS2_eq (ρ : List FE2) (ks : List ℕ) (K11 : Array FE2) (hK : K11 = kerF (ρ.take 11)) (k i : ℕ) :
    ktF (kerTabS2 ρ ks K11) ρ k i = eqAtF (ρ.take k) i := by
  apply klF_eq
  unfold kerTabS2
  by_cases hk : k < 22
  · rw [getD_mapRange 22 _ _ k hk]
    split
    · left
      refine ⟨?_, rfl⟩
      split
      · rename_i h11; subst h11; rw [hK, kerF_eq]
      · split
        · rename_i h12
          obtain ⟨rfl, h12⟩ := h12
          rw [hK, ← kerF_take_succ ρ 11 (by omega), kerF_eq]
        · exact kerF_eq _
    · exact Or.inr rfl
  · right
    simp [Array.getD, hk]
def sufM (K : ℕ) : ℕ := if K ≤ 11 then 2 ^ (11 - K) else 1
@[inline] def sufL (p : List FE2) (st : Array (Array FE2 × ℕ)) (K u : ℕ) : FE2 :=
  if K ≤ 11 then klG (st.getD K (#[], 0)) u (fun _ => eqAtF (sfSeg p K) u) else 1
@[inline] def sufH (p : List FE2) (st : Array (Array FE2 × ℕ)) (hi : Array FE2 × ℕ) (K w : ℕ) : FE2 :=
  if K ≤ 11 then klG hi w (fun _ => eqAtF (p.drop 11) w) else klG (st.getD K (#[], 0)) w (fun _ => eqAtF (sfSeg p K) w)
theorem sufT_split (p : List FE2) (st : Array (Array FE2 × ℕ)) (hi : Array FE2 × ℕ) (K v : ℕ) :
    sufT p st hi K v = sufL p st K (v % sufM K) * sufH p st hi K (v / sufM K) := by
  unfold sufT sufL sufH sufM
  by_cases hK : K ≤ 11
  · simp only [hK, ↓reduceIte, mulE_eq]
  · simp only [hK, ↓reduceIte, Nat.div_one, one_mul]
theorem sufT_eq (p : List FE2) (ks : List ℕ) (H : Array FE2) (hp : 11 ≤ p.length) (hH : H = kerF (p.drop 11))
    (K v : ℕ) : sufT p (segTab (sfSeg p) ks) (kpair (p.drop 11) H) K v = eqAtF (p.drop K) v := by
  unfold sufT
  dsimp only
  simp only [segTab_ok (sfSeg p) ks K, kpair_ok _ H hH]
  split
  · rename_i hK
    rw [mulE_eq, show sfSeg p K = (p.drop K).take (11 - K) from if_pos hK]
    have hl : ((p.drop K).take (11 - K)).length = 11 - K := by simp; omega
    have hd : (p.drop K).drop (11 - K) = p.drop 11 := by simp only [List.drop_drop]; congr 1; omega
    conv_rhs => rw [← List.take_append_drop (11 - K) (p.drop K), eqAtF_append, hl, hd]
    rw [show v % 2 ^ (11 - K) = v % 2 ^ ((p.drop K).take (11 - K)).length by rw [hl], ← eqAtF_mod]
  · rename_i hK
    rw [show sfSeg p K = p.drop K from if_neg hK]
@[inline] def preB (b : List FE2) (kb : Array (Array FE2 × ℕ)) (e u : ℕ) : FE2 :=
  if e = 0 then 1
  else if e ≤ 12 then
    mulE (if u % 2 = 1 then b.headD 0 else 1 + b.headD 0) (klG (kb.getD e (#[], 0)) (u / 2) fun _ =>
      eqAtF (b.take e).tail (u / 2))
  else eqAtF (b.take e) u
theorem preB_eq (b : List FE2) (kb : Array (Array FE2 × ℕ)) (hb : b ≠ [])
    (hkb : ∀ j i, klF (kb.getD j (#[], 0)).1 (kb.getD j (#[], 0)).2 (b.take j).tail i = eqAtF (b.take j).tail i)
    (e u : ℕ) : preB b kb e u = eqAtF (b.take e) u := by
  have hkb' : klG (kb.getD e (#[], 0)) (u / 2) (fun _ => eqAtF (b.take e).tail (u / 2)) =
      eqAtF (b.take e).tail (u / 2) := hkb e (u / 2)
  unfold preB
  split
  · rename_i h; subst h; simp
  · split
    · rename_i h0 _
      rw [hkb', mulE_eq]
      obtain ⟨b0, bt, rfl⟩ := List.exists_cons_of_ne_nil hb
      rw [show e = (e - 1) + 1 by omega, List.take_succ_cons, eqAtF_succ]
      simp
    · rfl
def midSeg (b : List FE2) (e : ℕ) : List FE2 := (b.drop 11).take (e - 11)
@[inline] def preT (b : List FE2) (kb mt : Array (Array FE2 × ℕ)) (B11 : Array FE2) (e u : ℕ) : FE2 :=
  if e ≤ 12 then preB b kb e u
  else mulE (B11.getD (u % 2048) 0) (klG (mt.getD e (#[], 0)) (u / 2048) fun _ => eqAtF (midSeg b e) (u / 2048))
theorem preT_eq (b : List FE2) (kb : Array (Array FE2 × ℕ)) (es : List ℕ) (B11 : Array FE2) (hb : 11 ≤ b.length)
    (hkb : ∀ j i, klF (kb.getD j (#[], 0)).1 (kb.getD j (#[], 0)).2 (b.take j).tail i = eqAtF (b.take j).tail i)
    (hB : B11 = kerF (b.take 11)) (e u : ℕ) :
    preT b kb (segTab (midSeg b) es) B11 e u = eqAtF (b.take e) u := by
  have hbne : b ≠ [] := by intro h; rw [h] at hb; simp at hb
  unfold preT
  split
  · exact preB_eq b kb hbne hkb e u
  · rename_i he
    subst hB
    have hl : (b.take 11).length = 11 := by simp; omega
    rw [segTab_ok (midSeg b) es e, mulE_eq, kerF_getD _ _ (by rw [hl]; exact Nat.mod_lt _ (by norm_num))]
    have h1 : (b.take e).take 11 = b.take 11 := by rw [List.take_take]; congr 1; omega
    have h2 : (b.take e).drop 11 = midSeg b e := by rw [midSeg, List.drop_take]
    rw [← eq_ysplit (b.take e) 11 u (by simp; omega), h1, h2]
    rfl
structure PT where
  cls : Array CTpl
  rest : RCov
  ak : Array AK
  str : Array SRunF
  gk : Array GK
  bk : Array BKB
  rk : RK
def PT.kents (P : PT) : List Q4 :=
  P.ak.toList.flatMap AK.ents ++ P.str.toList.flatMap SRunF.ents ++ P.gk.toList.flatMap GK.ents ++
    P.bk.toList.flatMap BKB.ents
def PT.kok (P : PT) : Bool := P.ak.toList.all AK.okB && P.str.toList.all SRunF.okB && P.gk.toList.all GK.okB &&
  P.bk.toList.all BKB.okB
def PT.ents (P : PT) : List Q4 := P.cls.toList.flatMap CTpl.ents ++ P.kents ++ P.rest.ents ++ P.rk.ents
def PT.okB (P : PT) : Bool := P.cls.toList.all CTpl.okB && P.kok
def toIdx (q : Q4) : FE2 × ℕ := (q.1, idxOf q.2.1 q.2.2.1 q.2.2.2)
def twT (b : List FE2) : FE2 := (1 + b.headD 0) + xF * b.headD 0
theorem twin_al (l : List FE2) (hl : l ≠ []) (c : ℕ) :
    eqAtF l (2 * c) + xF * eqAtF l (2 * c + 1) = twT l * eqAtF l.tail c := by
  obtain ⟨b0, bt, rfl⟩ := List.exists_cons_of_ne_nil hl
  rw [eqAtF_succ, eqAtF_succ, if_neg (by omega), if_pos (by omega), show 2 * c / 2 = c by omega,
    show (2 * c + 1) / 2 = c by omega]
  simp only [twT, List.headD_cons, List.tail_cons]
  ring
def kbTabS (b : List FE2) (ks : List ℕ) (B12 : Array FE2) : Array (Array FE2 × ℕ) :=
  ((List.range 22).map fun k =>
    if k ∈ ks then (if k = 12 then B12 else kerF (b.take k).tail, 2 ^ (b.take k).tail.length) else (#[], 0)).toArray
theorem kbTabS_ok (b : List FE2) (ks : List ℕ) (B12 : Array FE2) (hB : B12 = kerF (b.take 12).tail) (k i : ℕ) :
    klF ((kbTabS b ks B12).getD k (#[], 0)).1 ((kbTabS b ks B12).getD k (#[], 0)).2 (b.take k).tail i =
      eqAtF (b.take k).tail i := by
  apply klF_eq
  unfold kbTabS
  by_cases hk : k < 22
  · rw [getD_mapRange 22 _ _ k hk]
    split
    · left
      refine ⟨?_, rfl⟩
      split
      · rename_i h12; subst h12; rw [hB, kerF_eq]
      · exact kerF_eq _
    · exact Or.inr rfl
  · right
    simp [Array.getD, hk]
def sumPre : List FE2 → ℕ → FE2 × FE2
  | m0 :: ms, e =>
    let r := sumPre ms (e / 2)
    (r.1 + (if e % 2 = 1 then mulE (1 + m0) r.2 else 0), mulE (if e % 2 = 1 then m0 else 1 + m0) r.2)
  | [], e => (if e = 0 then 0 else 1, 1)
theorem sumPre_eq : ∀ (ms : List FE2) (e : ℕ), e ≤ 2 ^ ms.length →
    sumPre ms e = (((List.range e).map (eqAtF ms)).sum, eqAtF ms e)
  | [], e, he => by
    have : e = 0 ∨ e = 1 := by simp at he; omega
    rcases this with rfl | rfl <;> simp [sumPre]
  | m0 :: ms, e, he => by
    have hq : e / 2 ≤ 2 ^ ms.length := by
      simp only [List.length_cons, pow_succ] at he; omega
    have h1 : (1 + m0) + m0 = 1 := by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
    rw [sumPre, sumPre_eq ms (e / 2) hq, show eqAtF (m0 :: ms) =
      (fun x => (if x % 2 = 1 then m0 else 1 + m0) * eqAtF ms (x / 2)) from funext fun x => eqAtF_succ m0 ms x]
    simp only [mulE_eq]
    obtain ⟨q, rfl | rfl⟩ : ∃ q, e = 2 * q ∨ e = 2 * q + 1 := ⟨e / 2, by omega⟩
    · have e1 : (2 * q) % 2 = 0 := by omega
      have e2 : (2 * q) / 2 = q := by omega
      rw [sum_range_pairG (eqAtF ms) (1 + m0) m0 q, h1, one_mul]
      simp only [e1, e2, show (0 : ℕ) ≠ 1 from by decide, ite_false, add_zero]
    · have e3 : (2 * q + 1) % 2 = 1 := by omega
      have e4 : (2 * q + 1) / 2 = q := by omega
      have e1 : (2 * q) % 2 = 0 := by omega
      have e2 : (2 * q) / 2 = q := by omega
      rw [range_add1 (2 * q), List.map_append, List.sum_append, sum_range_pairG (eqAtF ms) (1 + m0) m0 q, h1,
        one_mul]
      simp only [e1, e2, e3, e4, ite_true, show (0 : ℕ) ≠ 1 from by decide, ite_false, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero]
def clsCombF2 (n : ℕ) (XL YL : List FE2) (XH YH V0 V1 V2 : FE2) : FE2 :=
  let D0 := if XL.length = YL.length ∧ n ≤ 2 ^ XL.length then (wPreH (hzip XL YL) n).1
    else dotN (eqAtF XL) (eqAtF YL) n
  let D1 := if V1 = 0 then 0 else
    let XK := kerF XL
    let YK := kerF YL
    ((List.range' 1 (n - 1)).map fun j =>
      mulE (klF XK (2 ^ XL.length) XL j) (klF YK (2 ^ YL.length) YL (j - 1))).sum
  let D2 := if V2 = 0 then 0 else if n ≤ 2 ^ XL.length then (sumPre XL n).1 else sumN (eqAtF XL) n
  mulE XH (mulE YH (mulE D0 V0 + mulE D1 V1) + mulE D2 V2)
theorem clsCombF2_eq (n : ℕ) (XL YL : List FE2) (XH YH V0 V1 V2 : FE2) :
    clsCombF2 n XL YL XH YH V0 V1 V2 = clsCombF n XL YL XH YH V0 V1 V2 := by
  have hD2 : (if V2 = 0 then 0 else if n ≤ 2 ^ XL.length then (sumPre XL n).1 else sumN (eqAtF XL) n) =
      (if V2 = 0 then 0 else sumN (fun j => klF (kerF XL) (2 ^ XL.length) XL j) n) := by
    have hX : (fun j => klF (kerF XL) (2 ^ XL.length) XL j) = eqAtF XL :=
      funext fun j => klF_eq _ _ _ (Or.inl ⟨kerF_eq _, rfl⟩) j
    rw [hX]
    split
    · rfl
    · split
      · rename_i h; rw [sumPre_eq _ _ h]; rfl
      · rfl
  simp only [clsCombF2, clsCombF]
  rw [hD2]
@[specialize] def CTpl.val (k : CTpl) (fa : ℕ → FE2) (m b : List FE2) (ka kb : Array (Array FE2 × ℕ))
    (fcvR fwR : ℕ → FE2) : FE2 :=
  let T := twT b
  let bt := b.take k.bb
  let b0 := b.headD 0
  let xlo : ℕ → FE2 := fun i => ktF ka m k.a i
  let ytl : ℕ → FE2 := fun c => klF (kb.getD k.bb (#[], 0)).1 (kb.getD k.bb (#[], 0)).2 bt.tail c
  let ylo : ℕ → FE2 := fun w => mulE (if w % 2 = 1 then b0 else 1 + b0) (ytl (w / 2))
  let yod : ℕ → FE2 := fun c => ylo (2 * c + 1) + KT.mX (ylo (2 * c + 2))
  clsCombF2 k.n ((m.drop k.a).take k.L) ((b.drop k.bb).take k.L) (k.XH m) (k.YH b)
    (rsum k.t0 fa T xlo ytl yod ylo (m.take k.a) bt.tail) (rsum k.t1 fa T xlo ytl yod ylo (m.take k.a) bt.tail)
    (rsum k.t2 fa T xlo fcvR (fun c => fwR (2 * c + 1) + KT.mX (fwR (2 * c + 2))) fwR (m.take k.a) b.tail)
@[specialize] def CTpl.val2 (k : CTpl) (fa : ℕ → FE2) (m b : List FE2) (ka kb : Array (Array FE2 × ℕ))
    (fcvR fwR hwR lwR : ℕ → FE2) : FE2 :=
  let T := twT b
  let bt := b.take k.bb
  let b0 := b.headD 0
  let xt := ka.getD k.a (#[], 0)
  let yt := kb.getD k.bb (#[], 0)
  let xlo : ℕ → FE2 := fun i => klF xt.1 xt.2 (m.take k.a) i
  let ytl : ℕ → FE2 := fun c => klF yt.1 yt.2 bt.tail c
  let ylo : ℕ → FE2 := fun w => mulE (if w % 2 = 1 then b0 else 1 + b0) (ytl (w / 2))
  let yod : ℕ → FE2 := fun c => ylo (2 * c + 1) + KT.mX (ylo (2 * c + 2))
  let hw0 : ℕ → FE2 := fun q => if q = 1 then b0 else 1 + b0
  let lw0 : ℕ → FE2 := fun w => ytl (w / 2)
  clsCombF2 k.n ((m.drop k.a).take k.L) ((b.drop k.bb).take k.L) (k.XH m) (k.YH b)
    (rsumK k.t0 fa T xlo ytl yod ylo (m.take k.a) bt.tail (· % 2) hw0 lw0)
    (rsumK k.t1 fa T xlo ytl yod ylo (m.take k.a) bt.tail (· % 2) hw0 lw0)
    (rsumK k.t2 fa T xlo fcvR (fun c => fwR (2 * c + 1) + KT.mX (fwR (2 * c + 2))) fwR (m.take k.a) b.tail (· / 2048)
      hwR lwR)
theorem CTpl.val2_eq (k : CTpl) (fa : ℕ → FE2) (m b : List FE2) (ka kb : Array (Array FE2 × ℕ))
    (fcvR fwR hwR lwR : ℕ → FE2) (h : ∀ y, fwR y = hwR (y / 2048) * lwR y) :
    k.val2 fa m b ka kb fcvR fwR hwR lwR = k.val fa m b ka kb fcvR fwR := by
  unfold CTpl.val2 CTpl.val
  dsimp only
  rw [rsumK_eq k.t0 _ _ _ _ _ _ _ _ _ _ _ ?h0, rsumK_eq k.t1 _ _ _ _ _ _ _ _ _ _ _ ?h1,
    rsumK_eq k.t2 _ _ _ _ _ _ _ _ _ _ _ h]
  · rfl
  case h0 => exact fun w => mulE_eq _ _
  case h1 => exact fun w => mulE_eq _ _
@[inline] def hwB (b : List FE2) (BH : Array FE2) (q : ℕ) : FE2 :=
  klG (kpair (b.drop 11) BH) q (fun _ => eqAtF (b.drop 11) q)
@[inline] def lwB (B11 : Array FE2) (y : ℕ) : FE2 := B11.getD (y % 2048) 0
theorem eq_split11 (b : List FE2) (hb : 11 ≤ b.length) (B11 BH : Array FE2) (hB11 : B11 = kerF (b.take 11))
    (hBH : BH = kerF (b.drop 11)) (y : ℕ) : eqAtF b y = hwB b BH (y / 2048) * lwB B11 y := by
  have hl : (b.take 11).length = 11 := by simp; omega
  rw [hwB, lwB, kpair_ok _ _ hBH, hB11, kerF_getD _ _ (by rw [hl]; exact Nat.mod_lt _ (by norm_num)), mul_comm,
    ← eq_ysplit b 11 y hb]
  rfl
def AK.SF (k : AK) (m : List FE2) : FE2 :=
  if k.n = 2 ^ (k.XL m).length then 1
  else if k.n ≤ 2 ^ (k.XL m).length then (sumPre (k.XL m) k.n).1 else sumN (eqAtF (k.XL m)) k.n
theorem AK.SF_eq (k : AK) (m : List FE2) : k.SF m = k.S m := by
  by_cases h1 : k.n = 2 ^ (k.XL m).length
  · simp only [AK.SF, AK.S, h1, ↓reduceIte]
  · by_cases h2 : k.n ≤ 2 ^ (k.XL m).length
    · simp only [AK.SF, AK.S, h1, h2, ↓reduceIte]
      rw [sumPre_eq _ _ h2]
      rfl
    · simp only [AK.SF, AK.S, h1, h2, ↓reduceIte]
@[specialize] def AK.valK (k : AK) (fa : ℕ → FE2) (m b : List FE2) (fw : ℕ → FE2)
    (ka kb mt sm sb : Array (Array FE2 × ℕ)) (B11 : Array FE2) (MH BH : Array FE2 × ℕ) : FE2 :=
  let K := k.a + k.L
  k.valW fa fw (fun x => mulE (ktG ka m k.a (x % 2 ^ k.a)) (sufT m sm MH K (x / 2 ^ K)))
    (fun i y =>
      let e := k.ds.getD i 0
      mulE (preT b kb mt B11 e (y % 2 ^ e)) (sufT b sb BH (e + k.L) (y / 2 ^ (e + k.L))))
    (k.SF m) (k.ds.map (k.D m b)) (k.D m b)
theorem AK.valK_eq (k : AK) (hok : k.okB = true) (fa : ℕ → FE2) (m b : List FE2) (hm : m.length = 20)
    (hb : b.length = 21) (fw : ℕ → FE2) (hfw : ∀ y, fw y = eqAtF b y) (ka kb : Array (Array FE2 × ℕ))
    (hka : ∀ j i, ktF ka m j i = eqAtF (m.take j) i)
    (hkb : ∀ j i, klF (kb.getD j (#[], 0)).1 (kb.getD j (#[], 0)).2 (b.take j).tail i = eqAtF (b.take j).tail i)
    (kse ksm ksb : List ℕ) (B11 MH BH : Array FE2) (hB11 : B11 = kerF (b.take 11)) (hMH : MH = kerF (m.drop 11))
    (hBH : BH = kerF (b.drop 11)) :
    k.valK fa m b fw ka kb (segTab (midSeg b) kse) (segTab (sfSeg m) ksm) (segTab (sfSeg b) ksb) B11
      (kpair (m.drop 11) MH) (kpair (b.drop 11) BH) = (k.ents.map (qv fa (eqAtF m) (eqAtF b))).sum := by
  unfold AK.valK
  dsimp only
  refine k.valW_eq fa m b hok hm hb _ _ _ _ _ _ hfw (fun x => ?_) (fun i y => ?_) (k.SF_eq m) rfl rfl
  · rw [ktG_eq, hka, sufT_eq m ksm MH (by omega) hMH, mulE_eq]
    unfold AK.MX
    simp only [List.drop_drop]
  · rw [preT_eq b kb kse B11 (by omega) hkb hB11, sufT_eq b ksb BH (by omega) hBH, mulE_eq]
    unfold AK.WY
    simp only [List.drop_drop]
@[inline] def sufTs (p : List FE2) (st : Array (Array FE2 × ℕ)) (hi : Array FE2 × ℕ) (K s v : ℕ) : FE2 :=
  let t := st.getD K (#[], 0)
  if K ≤ 11 then
    mulE (klG t (v % s) fun _ => eqAtF (sfSeg p K) (v % s)) (klG hi (v / s) fun _ => eqAtF (p.drop 11) (v / s))
  else klG t v fun _ => eqAtF (sfSeg p K) v
structure AKS where
  e : ℕ
  pe : ℕ
  q : ℕ
  pq : ℕ
  s : ℕ
def AKS.of (L e : ℕ) : AKS := ⟨e, 2 ^ e, e + L, 2 ^ (e + L), 2 ^ (11 - (e + L))⟩
theorem getD_map_of {α β : Type} (a : Array α) (f : α → β) (i : ℕ) (d : α) :
    (a.map f).getD i (f d) = f (a.getD i d) := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map, Option.getD_map]
@[specialize] def AK.valK2 (k : AK) (fa : ℕ → FE2) (m b : List FE2) (fw : ℕ → FE2)
    (ka kb mt sm sb : Array (Array FE2 × ℕ)) (B11 : Array FE2) (MH BH : Array FE2 × ℕ) : FE2 :=
  let K := k.a + k.L
  let pa := 2 ^ k.a
  let pK := 2 ^ K
  let sK := 2 ^ (11 - K)
  let cs := k.ds.map (AKS.of k.L)
  let c0 := AKS.of k.L 0
  let Dv := k.ds.map (k.D m b)
  let nd := k.ds.size
  let fdw := ((List.range (4 * nd)).map fun j => mulE (fa (j % 4)) (rd Dv k.ds (k.D m b) (j / 4))).toArray
  k.valW2 fa fw (fun x => mul1 (ktG ka m k.a (x % pa)) (sufTs m sm MH K sK (x / pK)))
    (fun o i => if o < 4 ∧ i < nd then fdw.getD (4 * i + o) 0 else mulE (fa o) (rd Dv k.ds (k.D m b) i))
    (fun i y => let c := cs.getD i c0; preT b kb mt B11 c.e (y % c.pe))
    (fun i y => y / (cs.getD i c0).pq)
    (fun i h => let c := cs.getD i c0; sufTs b sb BH c.q c.s h)
    (k.SF m)
theorem AK.valK2_eq (k : AK) (fa : ℕ → FE2) (m b : List FE2) (fw : ℕ → FE2)
    (ka kb mt sm sb : Array (Array FE2 × ℕ)) (B11 : Array FE2) (MH BH : Array FE2 × ℕ) :
    k.valK2 fa m b fw ka kb mt sm sb B11 MH BH = k.valK fa m b fw ka kb mt sm sb B11 MH BH := by
  unfold AK.valK2 AK.valK
  dsimp only
  rw [AK.valW2_eq k _ _ _ _ (fun i y => mulE (preT b kb mt B11 (k.ds.getD i 0) (y % 2 ^ k.ds.getD i 0))
    (sufT b sb BH (k.ds.getD i 0 + k.L) (y / 2 ^ (k.ds.getD i 0 + k.L)))) _ _ _ _ _ _ ?hw ?hfaw]
  · congr 1
    funext x
    rw [mul1_eq, mulE_eq]
    rfl
  · intro i y
    simp only [getD_map_of]
    rw [mulE_eq]
    rfl
  · intro o i
    split
    · rename_i h
      rw [getD_mapRange _ _ _ _ (by omega), mulE_eq,
        show (4 * i + o) % 4 = o by omega, show (4 * i + o) / 4 = i by omega]
    · exact mulE_eq _ _
@[specialize] def PT.kval (P : PT) (fa : ℕ → FE2) (m b : List FE2) (fw : ℕ → FE2)
    (ka kb mt sm sb : Array (Array FE2 × ℕ)) (B11 MH BH : Array FE2) : FE2 :=
  let MHp := kpair (m.drop 11) MH
  let BHp := kpair (b.drop 11) BH
  P.ak.foldl (fun s k => s + k.valK fa m b fw ka kb mt sm sb B11 MHp BHp) 0 +
    P.str.foldl (fun s F => s + F.valGS fa (sufT m sm MHp (F.p + F.n)) (sufL b sb F.n) (sufH b sb BHp F.n)
      (sufM F.n) m b) 0 +
    P.gk.foldl (fun s g => s + g.valW fa (ktG ka m g.l) (sufT m sm MHp g.l) (fun w => B11.getD w 0)
      (fun v => klG BHp v fun _ => eqAtF (b.drop 11) v)) 0 +
    P.bk.foldl (fun s k => s + k.valW fa m b) 0
theorem kval_eq (P : PT) (hok : P.kok = true) (fa : ℕ → FE2) (m b : List FE2) (hm : m.length = 20)
    (hb : b.length = 21) (fw : ℕ → FE2) (hfw : ∀ y, fw y = eqAtF b y) (ka kb : Array (Array FE2 × ℕ))
    (hka : ∀ j i, ktF ka m j i = eqAtF (m.take j) i)
    (hkb : ∀ j i, klF (kb.getD j (#[], 0)).1 (kb.getD j (#[], 0)).2 (b.take j).tail i = eqAtF (b.take j).tail i)
    (kse ksm ksb : List ℕ) (B11 MH BH : Array FE2) (hB11 : B11 = kerF (b.take 11)) (hMH : MH = kerF (m.drop 11))
    (hBH : BH = kerF (b.drop 11)) :
    P.kval fa m b fw ka kb (segTab (midSeg b) kse) (segTab (sfSeg m) ksm) (segTab (sfSeg b) ksb) B11 MH BH =
      (P.kents.map (qv fa (eqAtF m) (eqAtF b))).sum := by
  simp only [PT.kok, Bool.and_eq_true, List.all_eq_true] at hok
  unfold PT.kval PT.kents
  dsimp only
  rw [← Array.foldl_toList, foldl_add_eq, zero_add, ← Array.foldl_toList, foldl_add_eq, zero_add,
    ← Array.foldl_toList, foldl_add_eq, zero_add, ← Array.foldl_toList, foldl_add_eq, zero_add, List.map_append,
    List.map_append, List.map_append, List.sum_append, List.sum_append, List.sum_append, sum_map_flatMap,
    sum_map_flatMap, sum_map_flatMap, sum_map_flatMap]
  obtain ⟨hok, hokB⟩ := hok
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (congrArg List.sum (List.map_congr_left fun k hk => ?_))
    (congrArg List.sum (List.map_congr_left fun F hF => ?_))) (congrArg List.sum (List.map_congr_left fun g hg => ?_)))
    (congrArg List.sum (List.map_congr_left fun k hk => k.valW_eq (hokB k hk) fa m b hm hb))
  · exact k.valK_eq (hok.1.1 k hk) fa m b hm hb fw hfw ka kb hka hkb kse ksm ksb B11 MH BH hB11 hMH hBH
  · exact (F.valGS_eq (hok.1.2 F hF) fa _ _ _ _ m b hm (fun z => sufT_eq m ksm MH (by omega) hMH _ z)).trans
      ((F.valG_eq fa _ _ (sufT b _ (kpair (b.drop 11) BH) F.n) _ m b (fun z => sufT_split b _ _ F.n z)).trans
      (F.valT_eq (hok.1.2 F hF) fa _ m b hm hb (fun z => sufT_eq b ksb BH (by omega) hBH F.n z)))
  · exact g.valW_eq (hok.2 g hg) fa m b hm hb _ _ _ _ (fun i => (ktG_eq ka m g.l i).trans (hka g.l i))
      (sufT_eq m ksm MH (by omega) hMH g.l) (fun w hw => by rw [hB11]; exact kerF_getD _ _ (by simpa [hb] using hw))
      (fun v => kpair_ok (b.drop 11) BH hBH v)
@[specialize] def PT.evalW (P : PT) (m b : List FE2) (fa fs fcv fw : ℕ → FE2) (K11 B12 B11 MH BH : Array FE2) :
    FE2 :=
  let ka := kerTabS2 m (P.cls.toList.map CTpl.a ++ (P.ak.toList.filterMap fun k => if k.a ≤ 11 then some k.a else none)
    ++ P.gk.toList.map GK.l) K11
  let kb := kbTabS b (P.cls.toList.map CTpl.bb ++ P.ak.toList.flatMap fun k => k.ds.toList.filter (· ≤ 12)) B12
  let mt := segTab (midSeg b) (P.ak.toList.flatMap fun k => k.ds.toList.filter (12 < ·))
  let sm := segTab (sfSeg m) ((P.ak.toList.map fun k => k.a + k.L) ++ P.gk.toList.map GK.l ++
    P.str.toList.map fun F => F.p + F.n)
  let sb := segTab (sfSeg b) (P.ak.toList.flatMap (fun k => k.ds.toList.map (· + k.L)) ++ P.str.toList.map SRunF.n)
  P.cls.foldl (fun s k => s + k.val fa m b ka kb fcv fw) 0 + P.kval fa m b fw ka kb mt sm sb B11 MH BH +
    rsum P.rest fa (twT b) fs fcv (fun c => fw (2 * c + 1) + KT.mX (fw (2 * c + 2))) fw m b.tail +
    P.rk.valW fa fs fw fcv (twT b)
def PT.eval (P : PT) (pt : List FE2) : FE2 :=
  if pt.length = 43 then
    let a := pt.take 2
    let m := (pt.drop 2).take 20
    let b := pt.drop 22
    let at4 := ((List.range 4).map fun o => eqAtF a o).toArray
    let sm := mkSEqF m
    let st := mkSEqF b.tail
    let sb := mkSEqF b
    P.evalW m b (fun o => if h : o < at4.size then at4[o] else eqAtF a o) (fun x => sm.atI m x)
      (fun c => st.atI b.tail c) (fun y => sb.atI b y) sm.lo st.lo sb.lo sm.hi sb.hi
  else ((P.ents.map toIdx).map fun e => e.1 * eqAtF pt e.2).sum
theorem mX_xF (a : FE2) : KT.mX a = xF * a := KT.mX_eq a
theorem class_val_fa (k : CTpl) (m b : List FE2) (hm : m.length = 20) (hb : b.length = 21) (hk : k.okB = true)
    (fa fcv fw : ℕ → FE2) (hfc : ∀ c, fcv c = eqAtF b.tail c) (hfw : ∀ y, fw y = eqAtF b y)
    (ka kb : Array (Array FE2 × ℕ))
    (hka : ∀ j i, ktF ka m j i = eqAtF (m.take j) i)
    (hkb : ∀ j i, klF (kb.getD j (#[], 0)).1 (kb.getD j (#[], 0)).2 (b.take j).tail i =
      eqAtF (b.take j).tail i) :
    k.val fa m b ka kb fcv fw = (k.ents.map (qv fa (eqAtF m) (eqAtF b))).sum := by
  obtain rfl : fcv = eqAtF b.tail := funext hfc
  obtain rfl : fw = eqAtF b := funext hfw
  have hk2 := hk
  simp only [CTpl.okB, Bool.and_eq_true, decide_eq_true_eq] at hk2
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨ha, hbb⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, h1⟩ := hk2
  rw [class_eq _ _ _ k (by omega) (by omega) hk]
  have hbne : b ≠ [] := by intro h; rw [h] at hb; simp at hb
  obtain ⟨b0, bt, hbe⟩ := List.exists_cons_of_ne_nil hbne
  have hbt : b.take k.bb ≠ [] := by
    rw [hbe, show k.bb = (k.bb - 1) + 1 by omega, List.take_succ_cons]; simp
  have hT : twT (b.take k.bb) = twT b := by
    rw [hbe, show k.bb = (k.bb - 1) + 1 by omega, List.take_succ_cons]; rfl
  have hylo : ∀ w, mulE (if w % 2 = 1 then b.headD 0 else 1 + b.headD 0)
      (eqAtF (b.take k.bb).tail (w / 2)) = eqAtF (b.take k.bb) w := by
    intro w
    rw [mulE_eq, hbe, show k.bb = (k.bb - 1) + 1 by omega, List.take_succ_cons, eqAtF_succ]
    simp
  have hal0 := twin_al (b.take k.bb) hbt
  rw [hT] at hal0
  unfold CTpl.val
  simp only [hka, hkb, hylo, mX_xF]
  rw [clsCombF2_eq, clsCombF_eq]
  rw [rsum_eq _ _ _ _ _ _ hal0 (fun c => rfl) _ _ (fun x => rfl) (fun c => rfl),
    rsum_eq _ _ _ _ _ _ hal0 (fun c => rfl) _ _ (fun x => rfl) (fun c => rfl),
    rsum_eq _ _ _ _ _ _ (twin_al _ hbne) (fun c => rfl) _ _ (fun x => rfl) (fun c => rfl)]
  rfl
theorem evalW_eq_fa (P : PT) (hok : P.okB = true) (m b : List FE2) (hm : m.length = 20) (hb : b.length = 21)
    (fa fs fcv fw : ℕ → FE2)
    (hfs : ∀ x, fs x = eqAtF m x) (hfc : ∀ c, fcv c = eqAtF b.tail c) (hfw : ∀ y, fw y = eqAtF b y)
    (K11 B12 B11 MH BH : Array FE2)
    (hK : K11 = kerF (m.take 11)) (hB : B12 = kerF (b.take 12).tail)
    (hB11 : B11 = kerF (b.take 11)) (hMH : MH = kerF (m.drop 11)) (hBH : BH = kerF (b.drop 11)) :
    P.evalW m b fa fs fcv fw K11 B12 B11 MH BH = (P.ents.map (qv fa (eqAtF m) (eqAtF b))).sum := by
  have hbne : b ≠ [] := by intro h; rw [h] at hb; simp at hb
  obtain rfl : fs = eqAtF m := funext hfs
  obtain rfl : fcv = eqAtF b.tail := funext hfc
  obtain rfl : fw = eqAtF b := funext hfw
  simp only [PT.okB, Bool.and_eq_true, List.all_eq_true] at hok
  obtain ⟨hokc, hokk⟩ := hok
  unfold PT.evalW PT.ents
  simp only
  rw [List.map_append, List.map_append, List.map_append, List.sum_append, List.sum_append, List.sum_append,
    sum_map_flatMap, ← Array.foldl_toList, foldl_add_eq, zero_add]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (congrArg List.sum (List.map_congr_left fun k hk => ?_)) ?_) ?_) ?_
  · exact class_val_fa k m b hm hb (hokc k hk) fa _ _ (fun _ => rfl) (fun _ => rfl) _ _
      (ktFS2_eq _ _ _ hK) (kbTabS_ok _ _ _ hB)
  · exact kval_eq P hokk _ _ _ hm hb _ (fun _ => rfl) _ _ (ktFS2_eq _ _ _ hK)
      (kbTabS_ok _ _ _ hB) _ _ _ _ _ _ hB11 hMH hBH
  · exact rsum_eq _ _ _ _ _ _ (twin_al _ hbne) (fun c => by rw [mX_xF]) _ _ (fun x => rfl) (fun c => rfl) _
  · exact P.rk.valW_eq _ _ _ _ _ (twin_al _ hbne)
theorem evalW_eq (P : PT) (hok : P.okB = true) (pt : List FE2) (hl : pt.length = 43) (fa fs fcv fw : ℕ → FE2)
    (hfa : ∀ o, fa o = eqAtF (pt.take 2) o) (hfs : ∀ x, fs x = eqAtF ((pt.drop 2).take 20) x)
    (hfc : ∀ c, fcv c = eqAtF (pt.drop 22).tail c) (hfw : ∀ y, fw y = eqAtF (pt.drop 22) y)
    (K11 B12 B11 MH BH : Array FE2)
    (hK : K11 = kerF (((pt.drop 2).take 20).take 11)) (hB : B12 = kerF ((pt.drop 22).take 12).tail)
    (hB11 : B11 = kerF ((pt.drop 22).take 11)) (hMH : MH = kerF (((pt.drop 2).take 20).drop 11)) (hBH : BH = kerF ((pt.drop 22).drop 11)) :
    P.evalW ((pt.drop 2).take 20) (pt.drop 22) fa fs fcv fw K11 B12 B11 MH BH =
      (P.ents.map (qv (eqAtF (pt.take 2)) (eqAtF ((pt.drop 2).take 20)) (eqAtF (pt.drop 22)))).sum := by
  obtain rfl : fa = eqAtF (pt.take 2) := funext hfa
  exact evalW_eq_fa P hok _ _ (by simp [hl]) (by simp [hl]) _ fs fcv fw hfs hfc hfw K11 B12 B11 MH BH hK hB hB11 hMH hBH
theorem eval_ents (P : PT) (hok : P.okB = true) (hb : P.ents.all (fun q => decide (q.2.1 < 4) && decide (q.2.2.1 < 2 ^ 20)) = true)
    (pt : List FE2) : P.eval pt = ((P.ents.map toIdx).map fun e => e.1 * eqAtF pt e.2).sum := by
  unfold PT.eval
  split
  · rename_i hl
    simp only
    refine (evalW_eq P hok pt hl _ _ _ _ ?_ ?_ ?_ ?_ _ _ _ _ _ rfl ?_ rfl rfl rfl).trans ?_
    · intro o; split <;> simp
    · intro x; rw [SEq.atI_eq, mkSEqF_eq, mkSEq_at]
    · intro c; rw [SEq.atI_eq, mkSEqF_eq, mkSEq_at]
    · intro y; rw [SEq.atI_eq, mkSEqF_eq, mkSEq_at]
    · show kerF ((pt.drop 22).tail.take 11) = kerF ((pt.drop 22).take 12).tail
      cases pt.drop 22 <;> simp
    · rw [List.map_map]
      refine congrArg List.sum (List.map_congr_left fun q hq => ?_)
      simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hb
      obtain ⟨ho, hx⟩ := hb q hq
      simp only [Function.comp_apply, toIdx, qv, eq3 pt hl _ _ _ ho hx]
  · rfl
@[specialize] def PT.kval7 (P : PT) (fa : ℕ → FE2) (m b : List FE2) (fw : ℕ → FE2)
    (ka kb mt sm sb : Array (Array FE2 × ℕ)) (B11 MH BH : Array FE2) : FE2 :=
  let MHp := kpair (m.drop 11) MH
  let BHp := kpair (b.drop 11) BH
  P.ak.foldl (fun s k => s + k.valK2 fa m b fw ka kb mt sm sb B11 MHp BHp) 0 +
    P.str.foldl (fun s F => s + F.valGS fa (sufT m sm MHp (F.p + F.n)) (sufL b sb F.n) (sufH b sb BHp F.n)
      (sufM F.n) m b) 0 +
    P.gk.foldl (fun s g => s + g.valW fa (ktG ka m g.l) (sufT m sm MHp g.l) (fun w => B11.getD w 0)
      (fun v => klG BHp v fun _ => eqAtF (b.drop 11) v)) 0 +
    P.bk.foldl (fun s k => s + k.valW fa m b) 0
theorem PT.kval7_eq (P : PT) (fa : ℕ → FE2) (m b : List FE2) (fw : ℕ → FE2)
    (ka kb mt sm sb : Array (Array FE2 × ℕ)) (B11 MH BH : Array FE2) :
    P.kval7 fa m b fw ka kb mt sm sb B11 MH BH = P.kval fa m b fw ka kb mt sm sb B11 MH BH := by
  unfold PT.kval7 PT.kval
  simp only [AK.valK2_eq]
@[specialize] def PT.evalW7 (P : PT) (m b : List FE2) (fa fs fcv fw : ℕ → FE2) (K11 B12 B11 MH BH : Array FE2) :
    FE2 :=
  let ka := kerTabS2 m (P.cls.toList.map CTpl.a ++ (P.ak.toList.filterMap fun k => if k.a ≤ 11 then some k.a else none)
    ++ P.gk.toList.map GK.l) K11
  let kb := kbTabS b (P.cls.toList.map CTpl.bb ++ P.ak.toList.flatMap fun k => k.ds.toList.filter (· ≤ 12)) B12
  let mt := segTab (midSeg b) (P.ak.toList.flatMap fun k => k.ds.toList.filter (12 < ·))
  let sm := segTab (sfSeg m) ((P.ak.toList.map fun k => k.a + k.L) ++ P.gk.toList.map GK.l ++
    P.str.toList.map fun F => F.p + F.n)
  let sb := segTab (sfSeg b) (P.ak.toList.flatMap (fun k => k.ds.toList.map (· + k.L)) ++ P.str.toList.map SRunF.n)
  P.cls.foldl (fun s k => s + k.val2 fa m b ka kb fcv fw (hwB b BH) (lwB B11)) 0 +
    P.kval7 fa m b fw ka kb mt sm sb B11 MH BH +
    rsumK P.rest fa (twT b) fs fcv (fun c => fw (2 * c + 1) + KT.mX (fw (2 * c + 2))) fw m b.tail (· / 2048) (hwB b BH)
      (lwB B11) +
    P.rk.valW fa fs fw fcv (twT b)
theorem PT.evalW7_eq (P : PT) (m b : List FE2) (fa fs fcv fw : ℕ → FE2) (K11 B12 B11 MH BH : Array FE2)
    (h : ∀ y, fw y = hwB b BH (y / 2048) * lwB B11 y) :
    P.evalW7 m b fa fs fcv fw K11 B12 B11 MH BH = P.evalW m b fa fs fcv fw K11 B12 B11 MH BH := by
  unfold PT.evalW7 PT.evalW
  simp only [CTpl.val2_eq _ _ _ _ _ _ _ _ _ _ h, PT.kval7_eq, rsumK_eq _ _ _ _ _ _ _ _ _ _ _ _ h]
def PT.eval7 (P : PT) (pt : List FE2) : FE2 :=
  if pt.length = 43 then
    let a := pt.take 2
    let m := (pt.drop 2).take 20
    let b := pt.drop 22
    let at4 := ((List.range 4).map fun o => eqAtF a o).toArray
    let sm := mkSEqF m
    let st := mkSEqF b.tail
    let sb := mkSEqF b
    P.evalW7 m b (fun o => if h : o < at4.size then at4[o] else eqAtF a o) (fun x => sm.atI m x)
      (fun c => st.atI b.tail c) (fun y => sb.atI b y) sm.lo st.lo sb.lo sm.hi sb.hi
  else ((P.ents.map toIdx).map fun e => e.1 * eqAtF pt e.2).sum
theorem PT.eval7_eq (P : PT) (pt : List FE2) : P.eval7 pt = P.eval pt := by
  unfold PT.eval7 PT.eval
  split
  · rename_i hl
    dsimp only
    refine PT.evalW7_eq _ _ _ _ _ _ _ _ _ _ _ _ fun y => ?_
    have hb : 11 ≤ (pt.drop 22).length := by simp [hl]
    have hat : (mkSEqF (pt.drop 22)).atI (pt.drop 22) y = eqAtF (pt.drop 22) y := by
      rw [SEq.atI_eq, mkSEqF_eq, mkSEq_at]
    rw [hat]
    exact eq_split11 _ hb _ _ rfl rfl y
  · rfl
def mkRCov (es : List EntT) (runs : Bool) : RCov := Id.run do
  if !runs then return ⟨FCov.ofCov (mkCov es), #[]⟩
  let key (o x y : ℕ) : ℕ × ℕ × ℕ := (o, x, y)
  let m : Std.HashMap (ℕ × ℕ × ℕ) FE2 := es.foldl (fun m e => m.insert (key e.o e.x e.y) e.c) {}
  let isW (x : ℕ) : Bool := m.get? (3, x, 2 * x) == some 1 && m.get? (3, x, 2 * x + 1) == some xF
  let ws := ((es.filterMap fun e => if e.o = 3 && e.y = 2 * e.x && isW e.x then some e.x else none).toArray.qsort
    (· < ·))
  let others := es.filter fun e => !(e.o = 3 && (e.y = 2 * e.x || e.y = 2 * e.x + 1) && isW e.x)
  let mut runs : Array (ℕ × ℕ) := #[]
  for x in ws do
    match runs.back? with
    | some (s, e) => if e = x then runs := runs.pop.push (s, x + 1) else if e < x + 1 then runs := runs.push (x, x + 1)
    | none => runs := runs.push (x, x + 1)
  return ⟨FCov.ofCov (mkCov others), runs⟩
end Lvm6.V
end ScopeLvm6VPhiPT
section ScopeLvm6NodeSplitSim
set_option autoImplicit false
namespace Lvm6.Node.Split
open RecursionFast Lvm Lvm.Replay Lvm6.Q Lvm6.QK Lvm6.Node
open Lvm.QLink (lw laneK slenS)
section Seg
variable (π : ByteArray) (L : List V.Lev) (tr : Trace)
end Seg
section Items
variable (π : ByteArray) (L : List V.Lev) (tr : Trace)
end Items
section Codec
end Codec
section Ev
variable {M : Lvm.Loop.Mem} {ws : List Word} (hM : ∀ j < ws.length, M.k j = laneK ws j)
include hM
end Ev
section Stream
variable {P : List PE6} {ws : List Word} (hS : streamOkL6 P = true) (hw : hashedLen6 P ≤ 8 * ws.length)
include hS hw
end Stream
section Walk
variable (lv : ℕ → Lv)
end Walk
section Sim
variable (P : List PE6) (ws : List Word) (lv : ℕ → Lv) (L : List V.Lev) (M : Lvm.Loop.Mem)
local notation "τP" => decode6 P ws
local notation "πP" => reassemble6 P (decode6 P ws)
variable {P ws} (hS : streamOkL6 P = true) (hw : hashedLen6 P ≤ 8 * ws.length)
  {M} (hM : ∀ j < ws.length, M.k j = laneK ws j) (hpow : PowLanes6 P ws)
end Sim
end Lvm6.Node.Split
end ScopeLvm6NodeSplitSim
section ScopeLvm6QCFinC
set_option autoImplicit false
namespace Lvm6.QC
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm6.QK
variable {c : Ctx} {M : Mem}
theorem eqPt_nil (y : List E2) : eqPt [] y = 1 := by simp [eqPt]
theorem eqPt_nil' (a : List E2) : eqPt a [] = 1 := by simp [eqPt]
theorem eqPt_cons (a b : E2) (x y : List E2) : eqPt (a :: x) (b :: y) = (1 + a + b) * eqPt x y := by
  unfold eqPt
  rw [List.zipWith_cons_cons, List.prod_cons]
  linear_combination (a * b * (List.zipWith (fun r t ↦ r * t + (1 + r) * (1 + t)) x y).prod) * two_E2
theorem eqPt_comm : ∀ (a b : List E2), eqPt a b = eqPt b a
  | [], _ => by simp [eqPt_nil, eqPt_nil']
  | _ :: _, [] => by simp [eqPt_nil, eqPt_nil']
  | a0 :: a, b0 :: b => by rw [eqPt_cons, eqPt_cons, eqPt_comm a b]; ring
theorem eqPt_append : ∀ (a b x : List E2),
    eqPt (a ++ b) x = eqPt a (x.take a.length) * eqPt b (x.drop a.length)
  | [], b, x => by simp [eqPt_nil]
  | _ :: _, _, [] => by simp [eqPt_nil']
  | a0 :: a, b, x0 :: x => by
    rw [List.cons_append, eqPt_cons, eqPt_append a b x, List.length_cons, List.take_succ_cons,
      List.drop_succ_cons, eqPt_cons, mul_assoc]
theorem eqPt_bitsF : ∀ (y : List E2) (w n : ℕ),
    eqPt y (E2V.bitsF w n) = E2V.eqAtF (y.take n) w
  | [], _, _ => by simp [eqPt_nil]
  | _ :: _, _, 0 => by simp [E2V.bitsF, eqPt_nil']
  | y0 :: y, w, n + 1 => by
    rw [E2V.bitsF, eqPt_cons, eqPt_bitsF y (w / 2) n, List.take_succ_cons, E2V.eqAtF]
    split_ifs
    · linear_combination (E2V.eqAtF (y.take n) (w / 2)) * two_E2
    · ring
theorem eqEvalF_eq_eqPt : ∀ (a b : List E2), E2V.eqEvalF a b = eqPt a b
  | [], _ => by simp [E2V.eqEvalF, eqPt_nil]
  | _ :: _, [] => by simp [E2V.eqEvalF, eqPt_nil']
  | a0 :: a, b0 :: b => by rw [E2V.eqEvalF_cons, eqPt_cons, eqEvalF_eq_eqPt a b]
theorem eqAtF_aligned {m t i : ℕ} (ht : t % 2 ^ m = 0) (hi : i < 2 ^ m) (X : List E2) :
    E2V.eqAtF X (t + i) = E2V.eqAtF (X.take m) i * E2V.eqAtF (X.drop m) (t / 2 ^ m) := by
  rcases le_or_gt m X.length with h | h
  · exact QD.eqAtF_block X ht hi h
  · rw [List.drop_eq_nil_of_le h.le, List.take_of_length_le h.le,
      show E2V.eqAtF ([] : List E2) (t / 2 ^ m) = 1 from rfl, mul_one]
    obtain ⟨k, hk⟩ := (Nat.pow_dvd_pow 2 h.le).trans (Nat.dvd_of_mod_eq_zero ht)
    rw [E2V.eqAtF_mod X (t + i), E2V.eqAtF_mod X i, hk, Nat.add_comm, Nat.add_mul_mod_self_left]
theorem sum_eqAtF_mul_le : ∀ (ρ Y : List E2), Y.length ≤ ρ.length →
    ∑ i ∈ Finset.range (2 ^ ρ.length), E2V.eqAtF ρ i * E2V.eqAtF Y i = E2V.eqEvalF ρ Y
  | [], [], _ => by simp [E2V.eqEvalF, E2V.eqAtF]
  | [], _ :: _, h => by simp at h
  | a :: ρ, [], _ => by
    have h0 : ∀ n, E2V.eqAtF ([] : List E2) n = 1 := fun _ ↦ rfl
    rw [List.length_cons, E2V.sum_cube_succW,
      show E2V.eqEvalF (a :: ρ) ([] : List E2) = E2V.eqEvalF ρ [] by simp [E2V.eqEvalF],
      ← sum_eqAtF_mul_le ρ [] (Nat.zero_le _)]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [E2V.eqAtF_even, E2V.eqAtF_odd]
    simp only [h0]
    linear_combination (a * E2V.eqAtF ρ w) * two_E2
  | a :: ρ, b :: Y, h => by
    simp only [List.length_cons, add_le_add_iff_right] at h
    rw [List.length_cons, E2V.sum_cube_succW, E2V.eqEvalF_cons, ← sum_eqAtF_mul_le ρ Y h,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [E2V.eqAtF_even, E2V.eqAtF_even, E2V.eqAtF_odd, E2V.eqAtF_odd]
    linear_combination (a * b * (E2V.eqAtF ρ w * E2V.eqAtF Y w)) * two_E2
def bitC (z one : C2) : ℕ → ℕ → List C2
  | _, 0 => []
  | w, n + 1 => (if w % 2 = 1 then one else z) :: bitC z one (w / 2) n
theorem bitC_map {z one : C2} (hz : ev2 M z = 0) (hone : ev2 M one = 1) :
    ∀ w n, (bitC z one w n).map (ev2 M) = (E2V.bitsF w n : List E2)
  | _, 0 => rfl
  | w, n + 1 => by
    rw [bitC, List.map_cons, bitC_map hz hone (w / 2) n, E2V.bitsF]
    split_ifs <;> simp [hz, hone]
def eqAtG (z one : C2) (ys : List C2) (w : ℕ) : BM C2 := eqPtG z one ys (bitC z one w ys.length)
theorem hs_eqAtG {z one : C2} (hz : z.val M = 0) (hone : ev2 M one = 1) (ys : List C2) (w : ℕ) :
    Hs c M (eqAtG z one ys w) fun r ↦ ev2 M r = E2V.eqAtF (ys.map (ev2 M)) w :=
  hs_mono (hs_eqPtG hz hone ys _) fun r hr ↦ by
    rw [hr, bitC_map (ev2_of_zero hz) hone, eqPt_bitsF, List.take_of_length_le (by simp)]
def eqBitsClaimG (a : List C2) (w n : ℕ) (x : List C2) (gate : Cell) : BM C2 :=
  g2Zero ⟨gate, gate⟩ >>= fun z ↦ g2Const 1 z >>= fun one ↦ eqPtG z one (a ++ bitC z one w n) x
theorem eqBitsClaim_ok (Pre : Mem → Prop) (a : List C2) (al : List E2) (w n : ℕ) (v : E2)
    (ha : ∀ M, Pre M → a.map (ev2 M) = al) :
    ClaimAt Pre ((fun pt ↦ eqPt (al ++ E2V.bitsF w n) pt), v) (eqBitsClaimG a w n) := by
  intro c M hP x gate _
  refine hsA_of_hs (hs_bind (hs_g2Zero _) fun z hz ↦ hs_bind (hs_g2Const 1 z) fun one hone ↦
    hs_mono (hs_eqPtG hz (ev2_one' hone) _ x) fun r hr ↦ ?_)
  rw [hr, List.map_append, ha M hP, bitC_map (ev2_of_zero hz) (ev2_one' hone)]
theorem regTerm_eq (r X : List E2) {lg b t : ℕ} (w : ℕ → ℕ) (hb : b % 2 ^ lg = 0)
    (ht : t % 2 ^ lg = 0) (hw : ∀ i < 2 ^ lg, w (b + i) = t + i) (hr : lg ≤ r.length) :
    ((List.range (2 ^ lg)).map fun i ↦ E2V.eqAtF r (b + i) * E2V.eqAtF X (w (b + i))).sum =
      E2V.eqAtF (r.drop lg) (b / 2 ^ lg) * E2V.eqAtF (X.drop lg) (t / 2 ^ lg) *
        E2V.eqEvalF (r.take lg) (X.take lg) := by
  have hl : (r.take lg).length = lg := by simp [hr]
  have hs := sum_eqAtF_mul_le (r.take lg) (X.take lg) (by rw [hl]; exact List.length_take_le _ _)
  rw [hl] at hs
  rw [lsum_range]
  have key : ∀ i ∈ Finset.range (2 ^ lg), E2V.eqAtF r (b + i) * E2V.eqAtF X (w (b + i)) =
      E2V.eqAtF (r.drop lg) (b / 2 ^ lg) * E2V.eqAtF (X.drop lg) (t / 2 ^ lg) *
        (E2V.eqAtF (r.take lg) i * E2V.eqAtF (X.take lg) i) := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [hw i hi', eqAtF_aligned hb hi', eqAtF_aligned ht hi']
    ring
  rw [Finset.sum_congr rfl key, ← Finset.mul_sum, hs]
def RegAff (Ti : Ty.TInst6) (s : Lvm.Typed.YSrc) (w : ℕ → ℕ)
    (regs : List (Lvm.Typed.YReg × ℕ)) : Prop :=
  (Ti.lay.yregs.filter fun r ↦ r.src == s) = regs.map Prod.fst ∧
    ∀ p ∈ regs, p.1.base % 2 ^ p.1.log = 0 ∧ p.2 % 2 ^ p.1.log = 0 ∧
      ∀ i < 2 ^ p.1.log, w (p.1.base + i) = p.2 + i
noncomputable def regT (r X : List E2) (q : ℕ × ℕ × ℕ) : E2 :=
  E2V.eqAtF (r.drop q.1) (q.2.1 / 2 ^ q.1) * E2V.eqAtF (X.drop q.1) (q.2.2 / 2 ^ q.1) *
    E2V.eqEvalF (r.take q.1) (X.take q.1)
def regQs (regs : List (Lvm.Typed.YReg × ℕ)) : List (ℕ × ℕ × ℕ) :=
  regs.map fun p ↦ (p.1.log, p.1.base, p.2)
theorem regClaimE_eq {Ti : Ty.TInst6} {s : Lvm.Typed.YSrc} {w : ℕ → ℕ}
    {regs : List (Lvm.Typed.YReg × ℕ)} (hA : RegAff Ti s w regs) {r : List E2}
    (hr : ∀ p ∈ regs, p.1.log ≤ r.length) (v : E2) (X : List E2) :
    (Ty.regClaimE Ti s w r v).1 X = ((regQs regs).map (regT r X)).sum := by
  obtain ⟨hf, ha⟩ := hA
  show Ty.regSumT Ti (fun s' ↦ s' == s) (fun y ↦ E2V.eqAtF X (w y)) r = _
  unfold Ty.regSumT
  rw [QD.regSumW_filter, hf, List.map_map, regQs, List.map_map]
  congr 1
  refine List.map_congr_left fun p hp ↦ ?_
  obtain ⟨hb, ht, hw⟩ := ha p hp
  exact regTerm_eq r X w hb ht hw (hr p hp)
def regionG (z one acc : C2) (rc : List C2) (q : ℕ × ℕ × ℕ) (x : List C2) : BM C2 :=
  eqAtG z one (rc.drop q.1) (q.2.1 / 2 ^ q.1) >>= fun s1 ↦
    eqAtG z one (x.drop q.1) (q.2.2 / 2 ^ q.1) >>= fun s2 ↦
      eqPtG z one (rc.take q.1) (x.take q.1) >>= fun s3 ↦ g2Mul s1 s2 z >>= fun u ↦ g2Mul u s3 acc
def regsG (z one : C2) (rc : List C2) : C2 → List (ℕ × ℕ × ℕ) → List C2 → BM C2
  | acc, [], _ => pure acc
  | acc, q :: qs, x => regionG z one acc rc q x >>= fun a ↦ regsG z one rc a qs x
theorem hs_regsG {z one : C2} (hz : z.val M = 0) (hone : ev2 M one = 1) (rc x : List C2) :
    ∀ (qs : List (ℕ × ℕ × ℕ)) (acc : C2), Hs c M (regsG z one rc acc qs x) fun o ↦
      ev2 M o = ev2 M acc + (qs.map (regT (rc.map (ev2 M)) (x.map (ev2 M)))).sum
  | [], acc => hs_pure (by simp)
  | q :: qs, acc => by
    refine hs_bind (hs_bind (hs_eqAtG hz hone _ _) fun s1 h1 ↦ hs_bind (hs_eqAtG hz hone _ _)
      fun s2 h2 ↦ hs_bind (hs_eqPtG hz hone _ _) fun s3 h3 ↦ hs_bind (hs_g2Mul s1 s2 z) fun u hu ↦
        hs_mono (hs_g2Mul u s3 acc) fun a ha ↦ (?_ : ev2 M a = ev2 M acc +
          regT (rc.map (ev2 M)) (x.map (ev2 M)) q)) fun a ha ↦
      hs_mono (hs_regsG hz hone rc x qs a) fun o ho ↦ ?_
    · rw [ev2_mul ha, ev2_mul hu, ev2_of_zero hz, add_zero, h1, h2, h3, regT,
        ← eqEvalF_eq_eqPt, List.map_drop, List.map_drop, List.map_take, List.map_take]
      ring
    · rw [ho, ha, List.map_cons, List.sum_cons, add_assoc]
def regClaimG (rc : List C2) (qs : List (ℕ × ℕ × ℕ)) (x : List C2) (gate : Cell) : BM C2 :=
  g2Zero ⟨gate, gate⟩ >>= fun z ↦ g2Const 1 z >>= fun one ↦ regsG z one rc z qs x
theorem regClaim_ok (Pre : Mem → Prop) (Ti : Ty.TInst6) (s : Lvm.Typed.YSrc) (w : ℕ → ℕ)
    (regs : List (Lvm.Typed.YReg × ℕ)) (hA : RegAff Ti s w regs) (rc : List C2) (ry : List E2)
    (v : E2) (hr : ∀ p ∈ regs, p.1.log ≤ ry.length) (h : ∀ M, Pre M → rc.map (ev2 M) = ry) :
    ClaimAt Pre (Ty.regClaimE Ti s w ry v) (regClaimG rc (regQs regs)) := by
  intro c M hP x gate _
  refine hsA_of_hs (hs_bind (hs_g2Zero _) fun z hz ↦ hs_bind (hs_g2Const 1 z) fun one hone ↦
    hs_mono (hs_regsG hz (ev2_one' hone) rc x _ z) fun o ho ↦ ?_)
  rw [ho, ev2_of_zero hz, zero_add, regClaimE_eq hA hr, h M hP]
def termP : List (E2 × E2) → ℕ → E2
  | [], _ => 1
  | f :: fs, l => (if l % 2 = 1 then f.2 else f.1) * termP fs (l / 2)
def fpE : List E2 → List E2 → List (E2 × E2)
  | a :: as, y :: ys => ((1 + a) * (1 + y), a * y) :: fpE as ys
  | a :: as, [] => (1 + a, a) :: fpE as []
  | [], ys => ys.map fun y ↦ (1 + y, y)
theorem termP_ones : ∀ (y : List E2) (l : ℕ), termP (y.map fun y ↦ (1 + y, y)) l = E2V.eqAtF y l
  | [], _ => rfl
  | y0 :: y, l => by
    rw [List.map_cons, termP, termP_ones y]
    rfl
theorem termP_fpE : ∀ (a y : List E2) (l : ℕ),
    termP (fpE a y) l = E2V.eqAtF a l * E2V.eqAtF y l
  | a0 :: a, y0 :: y, l => by
    simp only [fpE, termP, termP_fpE a y, E2V.eqAtF]
    split_ifs <;> ring
  | a0 :: a, [], l => by
    simp only [fpE, termP, termP_fpE a [], E2V.eqAtF]
    split_ifs <;> ring
  | [], y, l => by rw [fpE, termP_ones]; exact (one_mul _).symm
noncomputable def ltS (fs : List (E2 × E2)) (N : ℕ) : E2 := ∑ l ∈ Finset.range N, termP fs l
theorem natCast_E2 (N : ℕ) : (N : E2) = if N % 2 = 1 then 1 else 0 := by
  conv_lhs => rw [← Nat.div_add_mod N 2]
  push_cast
  rw [two_E2, zero_mul, zero_add]
  rcases Nat.mod_two_eq_zero_or_one N with h | h <;> simp [h]
theorem ltS_nil (N : ℕ) : ltS [] N = if N % 2 = 1 then 1 else 0 := by
  rw [ltS, ← natCast_E2]
  simp [termP]
theorem ltS_cons (f : E2 × E2) (fs : List (E2 × E2)) (N : ℕ) :
    ltS (f :: fs) N = (f.1 + f.2) * ltS fs (N / 2) +
      if N % 2 = 1 then f.1 * termP fs (N / 2) else 0 := by
  have hev : ∀ n, ∑ l ∈ Finset.range (2 * n), termP (f :: fs) l = (f.1 + f.2) * ltS fs n := by
    intro n
    rw [E2V.sum_range_two_mulW, ltS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [termP]
    rw [if_neg (by omega), if_pos (by omega), show 2 * w / 2 = w by omega,
      show (2 * w + 1) / 2 = w by omega]
    ring
  rcases Nat.mod_two_eq_zero_or_one N with h | h
  · obtain ⟨n, rfl⟩ : ∃ n, N = 2 * n := ⟨N / 2, by omega⟩
    rw [ltS, hev, if_neg (by omega), add_zero, show 2 * n / 2 = n by omega]
  · obtain ⟨n, rfl⟩ : ∃ n, N = 2 * n + 1 := ⟨N / 2, by omega⟩
    rw [ltS, Finset.sum_range_succ, hev, if_pos h, show (2 * n + 1) / 2 = n by omega]
    simp only [termP]
    rw [if_neg (by omega), show 2 * n / 2 = n by omega]
def fpG (z : C2) : List C2 → List C2 → BM (List (C2 × C2))
  | a :: as, y :: ys => g2One a >>= fun a1 ↦ g2One y >>= fun y1 ↦ g2Mul a1 y1 z >>= fun p0 ↦
      g2Mul a y z >>= fun p1 ↦ fpG z as ys >>= fun r ↦ pure ((p0, p1) :: r)
  | a :: as, [] => g2One a >>= fun a1 ↦ fpG z as [] >>= fun r ↦ pure ((a1, a) :: r)
  | [], ys => mapB (fun y ↦ g2One y >>= fun y1 ↦ pure (y1, y)) ys
def pairsV (M : Mem) (fs : List (C2 × C2)) : List (E2 × E2) := fs.map fun f ↦ (ev2 M f.1, ev2 M f.2)
theorem pairsV_cons (f : C2 × C2) (fs : List (C2 × C2)) :
    pairsV M (f :: fs) = (ev2 M f.1, ev2 M f.2) :: pairsV M fs := rfl
theorem pairsV_nil : pairsV M [] = [] := rfl
theorem ev2_onePlus {r a : C2} (h : r.val M = 1 + a.val M) : ev2 M r = 1 + ev2 M a := by
  simp [ev2, h, FE2.toE2_add]
theorem hs_onesG : ∀ (ys : List C2), Hs c M (mapB (fun y ↦ g2One y >>= fun y1 ↦ pure (y1, y)) ys)
    fun fs ↦ pairsV M fs = (ys.map (ev2 M)).map fun y ↦ (1 + y, y)
  | [] => hs_pure rfl
  | y :: ys => by
    refine hs_bind (P := fun b : C2 × C2 ↦ ev2 M b.1 = 1 + ev2 M y ∧ b.2 = y)
      (hs_bind (hs_g2One y) fun y1 hy1 ↦ hs_pure ⟨ev2_onePlus hy1, rfl⟩) fun b hb ↦
        hs_bind (hs_onesG ys) fun r hr ↦ hs_pure ?_
    rw [pairsV_cons, hr, hb.1, hb.2, List.map_cons, List.map_cons]
theorem hs_fpG {z : C2} (hz : z.val M = 0) : ∀ (as ys : List C2),
    Hs c M (fpG z as ys) fun fs ↦ pairsV M fs = fpE (as.map (ev2 M)) (ys.map (ev2 M))
  | a :: as, y :: ys => by
    rw [fpG]
    exact hs_bind (hs_g2One a) fun a1 ha1 ↦ hs_bind (hs_g2One y) fun y1 hy1 ↦
      hs_bind (hs_g2Mul a1 y1 z) fun p0 hp0 ↦ hs_bind (hs_g2Mul a y z) fun p1 hp1 ↦
        hs_bind (hs_fpG hz as ys) fun r hr ↦ hs_pure (by
          rw [pairsV_cons, hr, ev2_mul hp0, ev2_mul hp1, ev2_onePlus ha1, ev2_onePlus hy1,
            ev2_of_zero hz, add_zero, add_zero, List.map_cons, List.map_cons, fpE])
  | a :: as, [] => by
    rw [fpG]
    exact hs_bind (hs_g2One a) fun a1 ha1 ↦ hs_bind (hs_fpG hz as []) fun r hr ↦ hs_pure (by
      rw [pairsV_cons, hr, ev2_onePlus ha1, List.map_cons, List.map_nil, fpE])
  | [], ys => by
    rw [fpG]
    exact hs_mono (hs_onesG ys) fun fs h ↦ by rw [h, List.map_nil, fpE]
def ltG (z one : C2) : List (C2 × C2) → ℕ → BM (C2 × C2)
  | [], N => pure (if N % 2 = 1 then one else z, one)
  | f :: fs, N => ltG z one fs (N / 2) >>= fun tp ↦ g2Add f.1 f.2 >>= fun s ↦
      g2Mul s tp.1 z >>= fun t0 ↦
        if N % 2 = 1 then g2Mul f.1 tp.2 t0 >>= fun t ↦ g2Mul f.2 tp.2 z >>= fun p ↦ pure (t, p)
        else g2Mul f.1 tp.2 z >>= fun p ↦ pure (t0, p)
theorem hs_ltG {z one : C2} (hz : z.val M = 0) (hone : ev2 M one = 1) :
    ∀ (fs : List (C2 × C2)) (N : ℕ), Hs c M (ltG z one fs N) fun tp ↦
      ev2 M tp.1 = ltS (pairsV M fs) N ∧ ev2 M tp.2 = termP (pairsV M fs) N
  | [], N => hs_pure (by
      rw [pairsV_nil, ltS_nil]
      refine ⟨?_, by rw [hone]; rfl⟩
      split_ifs <;> simp [hone, ev2_of_zero hz])
  | f :: fs, N => by
    refine hs_bind (hs_ltG hz hone fs (N / 2)) fun tp htp ↦ hs_bind (hs_g2Add f.1 f.2) fun s hs ↦
      hs_bind (hs_g2Mul s tp.1 z) fun t0 ht0 ↦ ?_
    have e0 : ev2 M t0 = (ev2 M f.1 + ev2 M f.2) * ltS (pairsV M fs) (N / 2) := by
      rw [ev2_mul ht0, ev2_add hs, htp.1, ev2_of_zero hz, add_zero]
    by_cases hN : N % 2 = 1
    · simp only [hN, if_true]
      exact hs_bind (hs_g2Mul f.1 tp.2 t0) fun t ht ↦ hs_bind (hs_g2Mul f.2 tp.2 z) fun p hp ↦
        hs_pure ⟨by rw [ev2_mul ht, e0, htp.2, pairsV_cons, ltS_cons, if_pos hN]; ring,
          by rw [ev2_mul hp, htp.2, ev2_of_zero hz, add_zero, pairsV_cons, termP, if_pos hN]⟩
    · simp only [hN, if_false]
      exact hs_bind (hs_g2Mul f.1 tp.2 z) fun p hp ↦
        hs_pure ⟨by rw [e0, pairsV_cons, ltS_cons, if_neg hN, add_zero],
          by rw [ev2_mul hp, htp.2, ev2_of_zero hz, add_zero, pairsV_cons, termP, if_neg hN]⟩
theorem laneW_eq (lam p : List E2) {N t m : ℕ} (n : ℕ) (ht : t % 2 ^ m = 0) (hN : N ≤ 2 ^ m)
    (pt : List E2) :
    ∑ l ∈ Finset.range N, E2V.eqAtF lam l * eqPt (p ++ E2V.bitsF (t + l) n) pt =
      eqPt p (pt.take p.length) * E2V.eqAtF (((pt.drop p.length).take n).drop m) (t / 2 ^ m) *
        ltS (fpE lam (((pt.drop p.length).take n).take m)) N := by
  rw [ltS, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl' : l < 2 ^ m := lt_of_lt_of_le (Finset.mem_range.mp hl) hN
  rw [eqPt_append, eqPt_comm (E2V.bitsF (t + l) n), eqPt_bitsF, eqAtF_aligned ht hl', termP_fpE]
  ring
def laneSumG (lc pc : List C2) (N t m n : ℕ) (x : List C2) (gate : Cell) : BM C2 :=
  g2Zero ⟨gate, gate⟩ >>= fun z ↦ g2Const 1 z >>= fun one ↦
    eqPtG z one pc (x.take pc.length) >>= fun e1 ↦
      eqAtG z one (((x.drop pc.length).take n).drop m) (t / 2 ^ m) >>= fun e2 ↦
        fpG z lc (((x.drop pc.length).take n).take m) >>= fun fs ↦ ltG z one fs N >>= fun tp ↦
          g2Mul e1 e2 z >>= fun u ↦ g2Mul u tp.1 z
theorem laneClaim_ok (Pre : Mem → Prop) (lc pc : List C2) (lam p : List E2) {N t m : ℕ} (n : ℕ)
    (v : E2) (ht : t % 2 ^ m = 0) (hN : N ≤ 2 ^ m)
    (h : ∀ M, Pre M → lc.map (ev2 M) = lam ∧ pc.map (ev2 M) = p) :
    ClaimAt Pre ((fun pt ↦ ∑ l ∈ Finset.range N,
      E2V.eqAtF lam l * eqPt (p ++ E2V.bitsF (t + l) n) pt), v) (laneSumG lc pc N t m n) := by
  intro c M hP x gate _
  obtain ⟨hl, hp⟩ := h M hP
  have hlen : pc.length = p.length := by rw [← hp, List.length_map]
  refine hsA_of_hs (hs_bind (hs_g2Zero _) fun z hz ↦ hs_bind (hs_g2Const 1 z) fun one hone ↦
    hs_bind (hs_eqPtG hz (ev2_one' hone) _ _) fun e1 h1 ↦
      hs_bind (hs_eqAtG hz (ev2_one' hone) _ _) fun e2 h2 ↦ hs_bind (hs_fpG hz _ _) fun fs hfs ↦
        hs_bind (hs_ltG hz (ev2_one' hone) fs N) fun tp htp ↦ hs_bind (hs_g2Mul e1 e2 z)
          fun u hu ↦ hs_mono (hs_g2Mul u tp.1 z) fun o ho ↦ ?_)
  show ev2 M o = ∑ l ∈ Finset.range N, E2V.eqAtF lam l * eqPt (p ++ E2V.bitsF (t + l) n)
    (x.map (ev2 M))
  rw [laneW_eq lam p n ht hN, ev2_mul ho, ev2_mul hu, ev2_of_zero hz, add_zero, add_zero, h1, h2,
    htp.1, hfs, hl, hp, ← hlen]
  simp only [List.map_take, List.map_drop]
end Lvm6.QC
end ScopeLvm6QCFinC
end BroadPackedBundle0235
section BroadLvm6VPhiRows
set_option autoImplicit false
namespace Lvm6.V
open LeanVM.Parameters Lvm Lvm.E2V Lvm.Typed Lvm.Loop
def toQ (e : EntT) : Q4 := (e.c, e.o, e.x, e.y)
def qval (g : ℕ → ℕ → ℕ → FE2) (q : Q4) : FE2 := q.1 * g q.2.1 q.2.2.1 q.2.2.2
def phW (pt : List FE2) (o x y : ℕ) : FE2 := eqAtF pt (idxOf o x y)
theorem sum_getD {α : Type} [Inhabited α] (l : List α) (h : α → FE2) :
    ((List.range l.length).map fun i ↦ h (l.getD i default)).sum = (l.map h).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons, List.map_cons,
      List.sum_cons, ← ih]
    rfl
end Lvm6.V
end BroadLvm6VPhiRows
section BroadLvm6VPhiCons
end BroadLvm6VPhiCons
