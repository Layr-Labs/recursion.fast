import Lvm6VTwBFast
set_option autoImplicit false
namespace Lvm6.V.FastRegion
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V Lvm.Typed Lvm.Loop
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ty (TInst6 regSumW)

/-- Summing two Boolean equality factors over the full cube leaves one multiplication per coordinate. -/
def diagonal : Nat → List FE2 → List FE2 → FE2
  | n+1, a :: as, b :: bs => m2B (1+a+b) (diagonal n as bs)
  | _, _, _ => 1

private theorem factor (a b : FE2) : (1+a)*(1+b)+a*b = 1+a+b := by
  calc _ = 1+a+b+(a*b+a*b) := by ring
       _ = _ := by rw [CharTwo.add_self_eq_zero,add_zero]

private theorem diagonal_ok : ∀ (n : Nat) (a b : List FE2), n ≤ a.length → n ≤ b.length →
    diagonal n a b = (wPreH (hzip (a.take n) (b.take n)) (2^n)).1
  | 0,a,b,_,_ => by simp [diagonal,hzip,wPreH]
  | n+1,[],_,h,_ => by simp at h
  | n+1,_,[],_,h => by simp at h
  | n+1,a::as,b::bs,h,k => by
    have h' : n ≤ as.length := by simpa using h
    have k' : n ≤ bs.length := by simpa using k
    simp only [diagonal,List.take_succ_cons,hzip,wPreH, pow_succ,Nat.mul_div_cancel _ (by decide : 0<2),Nat.mul_mod_left, Nat.zero_ne_one, ite_false, add_zero, mulE_eq, m2B_eq, Lvm.Typed.KT.m2_eq, factor, diagonal_ok n as bs h' k']

private def scan : List FE2 → List FE2 → FE2 → List FE2
  | a :: as,b :: bs,c => c :: scan as bs (m2B c (1+a+b))
  | _,_,c => [c]

private theorem scan_ok : ∀ (n : Nat) (a b : List FE2) (c : FE2), n ≤ a.length → n ≤ b.length →
    (scan a b c).getD n 0 = c * diagonal n a b
  | 0,[],b,c,_,_ => by simp [scan,diagonal]
  | 0,a::as,[],c,_,_ => by simp [scan,diagonal]
  | 0,a::as,b::bs,c,_,_ => by simp [scan,diagonal]
  | n+1,[],_,c,h,_ => by simp at h
  | n+1,_,[],c,_,h => by simp at h
  | n+1,a::as,b::bs,c,h,k => by
    have h' : n ≤ as.length := by simpa using h
    have k' : n ≤ bs.length := by simpa using k
    simp only [scan,List.getD_cons_succ,scan_ok n as bs _ h' k',diagonal,m2B_eq,Lvm.Typed.KT.m2_eq,mul_assoc]

private def reg (pre : List FE2) (r X : List FE2) (w : ℕ → ℕ) (region : YReg) : FE2 :=
  let l := region.log
  let wb := w region.base
  let p := 1 <<< l
  if l ≤ r.length ∧ l ≤ X.length ∧ region.base % p = 0 ∧ wb % p = 0 then
    m2B (m2B (eqAtM (r.drop l) (region.base / p)) (eqAtM (X.drop l) (wb / p))) (pre.getD l 0)
  else ((List.range p).map fun i => m2B (eqAtM r (region.base + i)) (eqAtM X (w (region.base + i)))).sum

/-- Two small equality tables for the high coordinates of the many 64-word pieces. -/
private structure Window where
  low : Array FE2
  high : Array FE2
  lowSize : Nat
  highSize : Nat

private def window (xs : List FE2) : Option Window :=
  if xs.length ≤ 24 then
    let tail := xs.drop 6
    let lo := tail.take 8
    let hi := tail.drop 8
    some ⟨kerF lo, kerF hi, 2 ^ lo.length, 2 ^ hi.length⟩
  else none

private def readWindow (cache : Option Window) (xs : List FE2) (l w : Nat) : FE2 :=
  match cache with
  | some c => if l = 6 then
      m2B (c.low.getD (w % c.lowSize) 0) (c.high.getD (w / c.lowSize % c.highSize) 0)
    else eqAtM (xs.drop l) w
  | none => eqAtM (xs.drop l) w

private theorem ker_mod (xs : List FE2) (w : Nat) :
    (kerF xs).getD (w % 2^xs.length) 0 = eqAtF xs w :=
  (kerF_getD _ _ (Nat.mod_lt _ (by positivity))).trans (eqAtF_mod xs w).symm

private theorem readWindow_ok (xs : List FE2) (l w : Nat) :
    readWindow (window xs) xs l w = eqAtM (xs.drop l) w := by
  unfold window
  split
  · rename_i h
    by_cases hl : l = 6
    · subst l
      simp only [readWindow,if_pos rfl,ker_mod,m2B_eq,Lvm.Typed.KT.m2_eq,eqAtM_eq]
      rw [← eqAtF_append,List.take_append_drop]
      simp
    · simp [readWindow, hl]
  · rfl

private def regWindow (cr cx : Option Window) (pre : List FE2) (r X : List FE2) (w : ℕ → ℕ) (region : YReg) : FE2 :=
  let l := region.log
  let wb := w region.base
  let p := 1 <<< l
  if l ≤ r.length ∧ l ≤ X.length ∧ region.base % p = 0 ∧ wb % p = 0 then
    m2B (m2B (readWindow cr r l (region.base / p)) (readWindow cx X l (wb / p))) (pre.getD l 0)
  else ((List.range p).map fun i => m2B (eqAtM r (region.base + i)) (eqAtM X (w (region.base + i)))).sum

private theorem regWindow_ok (r X pre : List FE2) :
    regWindow (window r) (window X) pre r X = reg pre r X := by
  funext w region
  simp only [regWindow,reg,readWindow_ok]

private theorem reg_ok (r X : List FE2) : reg (scan r X 1) r X = regTermFM r X := by
  funext w region
  simp only [reg,regTermFM,Nat.one_shiftLeft]
  split
  next h => rw [scan_ok region.log r X 1 h.1 h.2.1,one_mul,diagonal_ok _ r X h.1 h.2.1]
  next => rfl

private def regionSum (term : (ℕ → ℕ) → YReg → FE2) (Ti : TInst6) (s : YSrc) (t : ℕ) : FE2 :=
  (Ti.lay.yregs.map fun region => if (region.src == s) = true then
    ((piecesB region).map fun p => match NodeB.vB t (PhB.pW Ti s p.base) with
      | none => 0
      | some _ => term (wB Ti s t) p).sum else 0).sum

private def total (Ti : TInst6) (ry2 X : List FE2) : FE2 :=
  let r := ry2.take yVars
  let pre := scan r X 1
  let term := regWindow (window r) (window X) pre r X
  let t := [ry2.getD yVars 0]
  let part := fun s => eqAtF t 0 * regionSum term Ti s 0 + eqAtF t 1 * regionSum term Ti s 1
  part .com + part .sflat + part .sigma + part .ks

private theorem total_ok (Ti : TInst6) (ry2 : List FE2) (v : FE2) : total Ti ry2 = (regionTotalF (regClaimBFF Ti) ry2 v).f := by
  funext X
  simp only [total, regWindow_ok, reg_ok]
  rfl

def ty (x : Hdr) (o : OutBF) : List FClaim := ⟨total base6.Ti o.ry2,sumF o.rv⟩ :: o.cl

theorem ty_eq : ty = tyFfastB := by
  funext x o
  unfold ty tyFfastB claimsBFFB claimsBFF
  rw [total_ok base6.Ti o.ry2 (sumF o.rv)]
  rfl

end Lvm6.V.FastRegion
