import Lvm6XRead
import Lvm6FDCost
set_option autoImplicit false
namespace Lvm6.X
open RecursionFast Lvm.X Lvm6.FD
def rds:ℕ→ℕ
  | 0 => 5
  | _ => 4
def lns:ℕ→ℕ
  | 0 => 130
  | _ => 256
def descLvl (i m:ℕ):ℕ :=
  rds i * lamCost (ht6 i + 1) (ht6 i) m + lns i * laneCost (ht6 i + 1) (ht6 i) m
def descCost6:ℕ :=
  descLvl 0 (2 ^ ht6 0) + descLvl 1 (2 ^ ht6 1) + descLvl 2 (2 ^ ht6 2) + descLvl 3 (2 ^ ht6 3) +
    descLvl 4 (2 ^ ht6 4)
theorem descLvl_mono (i:ℕ) {m m':ℕ} (h:m≤m'):descLvl i m≤descLvl i m' :=
  Nat.add_le_add (Nat.mul_le_mul_left _ (lamCost_mono h)) (Nat.mul_le_mul_left _ (laneCost_mono h))
theorem descCost6_mono (m:ℕ→ℕ) (hm : ∀ i < 5,m i≤2 ^ ht6 i) :
    descLvl 0 (m 0) + descLvl 1 (m 1) + descLvl 2 (m 2) + descLvl 3 (m 3) + descLvl 4 (m 4)≤descCost6 :=
  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (descLvl_mono 0 (hm 0 (by norm_num)))
    (descLvl_mono 1 (hm 1 (by norm_num)))) (descLvl_mono 2 (hm 2 (by norm_num))))
    (descLvl_mono 3 (hm 3 (by norm_num)))) (descLvl_mono 4 (hm 4 (by norm_num)))
theorem descLvl_0:descLvl 0 (2 ^ ht6 0)≤13000000000000:=by
  simp only [descLvl,rds,lns,ht6,lamCost,laneCost,treeC,levelC,parentC,bflyC,fwdC,wtabC]
  norm_num
theorem descLvl_1:descLvl 1 (2 ^ ht6 1)≤8500000000000:=by
  simp only [descLvl,rds,lns,ht6,lamCost,laneCost,treeC,levelC,parentC,bflyC,fwdC,wtabC]
  norm_num
theorem descLvl_2:descLvl 2 (2 ^ ht6 2)≤2500000000000:=by
  simp only [descLvl,rds,lns,ht6,lamCost,laneCost,treeC,levelC,parentC,bflyC,fwdC,wtabC]
  norm_num
theorem descLvl_3:descLvl 3 (2 ^ ht6 3)≤850000000000:=by
  simp only [descLvl,rds,lns,ht6,lamCost,laneCost,treeC,levelC,parentC,bflyC,fwdC,wtabC]
  norm_num
theorem descLvl_4:descLvl 4 (2 ^ ht6 4)≤380000000000:=by
  simp only [descLvl,rds,lns,ht6,lamCost,laneCost,treeC,levelC,parentC,bflyC,fwdC,wtabC]
  norm_num
theorem descCost6_le:descCost6≤2 ^ 45:=by
  have:=descLvl_0; have:=descLvl_1; have:=descLvl_2; have:=descLvl_3; have:=descLvl_4
  simp only [descCost6]; omega
theorem budget6 (bX pL:ℕ) (capW wB:ℕ→ℕ) (t d x:ℕ) (hd:d≤descCost6) (hx:x≤2 ^ 44) :
    (List.range 3).foldr (fun i a => cost (read6IR i bX pL (capW i) (wB i)) t + a) 0 + d + x + 8000 * t ≤
      2 ^ 47 + 8192 * t:=by
  rw [cost6_reads]
  have:=descCost6_le
  omega
end Lvm6.X
