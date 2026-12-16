import FocusChain
import Joint
namespace Lvm6.FocusWire
open RecursionFast Weighted.Tree HashBits
set_option maxHeartbeats 250000
def little : List UInt8 → ℕ
 | [] => 0
 | a::xs => a.toNat + 256 * little xs

theorem little_bound (xs : List UInt8) : little xs < 2^(8*xs.length) := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    rw [little,List.length_cons,Nat.mul_add,pow_add]
    have := a.toNat_lt
    omega

theorem little_inj {xs ys : List UInt8} (len : xs.length = ys.length)
    (eq : little xs = little ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using len.symm
  | cons a xs ih =>
    cases ys with
    | nil => simp at len
    | cons b ys =>
      simp only [little] at eq
      have := a.toNat_lt
      have hb := b.toNat_lt
      exact congrArg₂ List.cons (UInt8.toNat_inj.mp (by omega)) (ih (by simpa using len) (by omega))

def cut (b : ℕ) (a : UInt8) : UInt8 :=
  if b ≥ 8 then a else a &&& ((1 <<< b.toUInt8) - 1)
def crop : ℕ → List UInt8 → List UInt8
 | _, [] => []
 | b, a::xs => cut b a :: crop (b-8) xs

theorem crop_len (b : ℕ) (xs : List UInt8) : (crop b xs).length = xs.length := by
  induction xs generalizing b <;> simp_all [crop]

theorem crop_get (b : ℕ) (xs : List UInt8) (i : ℕ) (h : i < (crop b xs).length) :
    (crop b xs)[i] = cut (b-8*i) (xs[i]'(by rwa [crop_len] at h)) := by
  induction xs generalizing b i with
  | nil => simp [crop] at h
  | cons a xs ih =>
    cases i with
    | zero => simp [crop]
    | succ i =>
      simp only [crop,List.getElem_cons_succ]
      rw [ih,show b-8*i.succ = b-8-8*i by omega]

theorem crop_masked (b : ℕ) (x : Digest) : (masked b x).toList = crop b x.toList := by
  apply List.ext_getElem (by simp [crop_len])
  intro i h k
  rw [crop_get]
  simp [masked,cut]

theorem little_crop (b : ℕ) (xs : List UInt8) : little (crop b xs) = little xs % 2^b := by
  induction xs generalizing b with
  | nil => simp [little,crop]
  | cons a xs ih =>
    rw [crop,little,little,ih]
    by_cases h : b ≥ 8
    · rw [cut,ite_eq_left h,show 2^b = 256*2^(b-8) by
        conv => lhs; rw [show b = 8+(b-8) by omega,pow_add]
        rfl]
      have := a.toNat_lt
      have e := Nat.mod_mul_right_div_self (a.toNat+256*little xs) 256 (2^(b-8))
      have f := Nat.mod_mul_right_mod (a.toNat+256*little xs) 256 (2^(b-8))
      rw [show (a.toNat+256*little xs)/256 = little xs by omega] at e
      omega
    · rw [cut,ite_eq_right h,UInt8.toNat_and, show ((1 <<< b.toUInt8) - 1 : UInt8).toNat = 2^b-1 by
        interval_cases b <;> decide, Nat.and_two_pow_sub_one_eq_mod,
        show b-8=0 by omega]
      have dv : 2^b ∣ 256 := pow_dvd_pow 2 (show b ≤ 8 by omega)
      rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left dv _)]
      simp; omega

def asWord (x : Digest) : HashBits.Word :=
  ⟨little x.toList,by simpa using little_bound x.toList⟩
theorem asWord_inj : Function.Injective asWord := by
  intro x y h
  exact Vector.toList_inj.mp (little_inj (by simp) (congrArg Fin.val h))
theorem mask_keep (b : ℕ) (x : Digest) :
    (asWord (masked b x)).val = keep b (asWord x) := by
  simp only [asWord,keep,crop_masked,little_crop]
#print axioms mask_keep
open Lvm.FS
def parseAddress (bs : List UInt8) : Address :=
  let n := little (bs.drop (bs.length-4))
  let x := n % 2^29
  let d := Nat.log 2 x
  ⟨n/2^29,d,x-2^d⟩
theorem parse_header (pre : List UInt8) {t d j : ℕ} (ht : t < 3) (hd : d ≤ 26)
    (hj : j < 2^d) (leaf : Bool) :
    parseAddress (pre ++ (header t d j leaf).data.toList) = ⟨t,d,j⟩ := by
  have hn := Lvm.Bip.mchgNodeId_lt t d j ht hd hj
  let n := Lvm.Bip.mchgNodeId t d j
  have enc : little [n.toUInt8,(n/256).toUInt8,(n/65536).toUInt8,(n/16777216).toUInt8] = n := by
    simp only [little,Nat.toUInt8,UInt8.toNat_ofNat']
    change n < 2^32 at hn
    omega
  have hh : little ((pre ++ (header t d j leaf).data.toList).drop
      ((pre ++ (header t d j leaf).data.toList).length-4)) = n := by
    rw [List.length_append,show (header t d j leaf).data.toList.length = 5 by rfl,
        show pre.length+5-4=pre.length+1 by omega,← List.drop_drop,List.drop_left]
    exact enc
  have hp : 2^d ≤ 2^26 := Nat.pow_le_pow_right (by omega) hd
  have hdv : n / 2^29 = t := by unfold n Lvm.Bip.mchgNodeId; omega
  have hm : n % 2^29 = 2^d+j := by unfold n Lvm.Bip.mchgNodeId; omega
  have hl : Nat.log 2 (2^d+j) = d := by
    apply le_antisymm
    · exact Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by omega) (by positivity)).mpr
        (by rw [Nat.pow_succ]; omega))
    · exact (Nat.le_log_iff_pow_le (by omega) (by positivity)).mpr (by omega)
  simp only [parseAddress,hh,hdv,hm,hl,Nat.add_sub_cancel_left]

def project (q : ByteArray × Digest) : Entry :=
  let bs := q.1.data.toList
  ⟨parseAddress bs,asWord (dg bs),asWord (dg (bs.drop 32)),bs,asWord q.2⟩

theorem dg_prefix (x : Digest) (bs : List UInt8) : dg (x.toList ++ bs) = x := by
  unfold dg
  ext i hi
  simp only [Vector.getElem_ofFn, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simpa using hi)]
  simp [hi]

theorem project_branch {t d j : ℕ} (ht : t < 3) (hd : d ≤ 26) (hj : j < 2^d)
    (x y a : Digest) (r : Bool) :
    let e := project (branchInputMchg t d j r x y,a)
    e.address = ⟨t,d,j⟩ ∧
      (if r then e.right else e.left) = asWord (masked (bits t (d+1)) x) := by
  let z := masked (bits t (d+1)) x
  let tail := (header t d j false).data.toList
  have hz : z.toArray.toList = z.toList := rfl
  have hy : y.toArray.toList = y.toList := rfl
  cases r
  · change parseAddress (branchInputMchg t d j false x y).data.toList = _ ∧
      asWord (dg (branchInputMchg t d j false x y).data.toList) = asWord z
    have hh : (branchInputMchg t d j false x y).data.toList = (z.toList ++ y.toList) ++ tail := by
      simp [branchInputMchg,Lvm.digestBytes,tail,z]; rfl
    rw [hh,parse_header (z.toList ++ y.toList) ht hd hj false,List.append_assoc,dg_prefix]
    exact ⟨rfl,rfl⟩
  · change parseAddress (branchInputMchg t d j true x y).data.toList = _ ∧
      asWord (dg ((branchInputMchg t d j true x y).data.toList.drop 32)) = asWord z
    have hh : (branchInputMchg t d j true x y).data.toList = (y.toList ++ z.toList) ++ tail := by
      simp [branchInputMchg,Lvm.digestBytes,tail,z]; rfl
    rw [hh,parse_header (y.toList ++ z.toList) ht hd hj false,List.append_assoc,
      List.drop_left' (by simp),dg_prefix]
    exact ⟨rfl,rfl⟩
#print axioms project_branch
end Lvm6.FocusWire
