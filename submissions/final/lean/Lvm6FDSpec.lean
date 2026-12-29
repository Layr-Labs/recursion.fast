import LvmMPXNtt4
namespace Lvm6.FD
open Lvm.Nb Lvm.X Finset
def leafRow (S:List ℕ) (i:ℕ):BF64 :=
  if i / 2∈S then 1 else ptK (i / 2) + ptK (i % 2)
def ext (N h:ℕ) (A:ℕ→BF64):ℕ→BF64 :=
  fwdRun ptK N (h + 2) fun i => if i < 2 ^ (h + 1) then bflyRun ptK N 0 (h + 1) A i else 0
def treeLevel (N h:ℕ) (T:ℕ→BF64) (i:ℕ):BF64 :=
  ext N h (fun j => T (i / 2 ^ (h + 2) * 2 ^ (h + 2) + j)) (i % 2 ^ (h + 2)) *
    ext N h (fun j => T (i / 2 ^ (h + 2) * 2 ^ (h + 2) + 2 ^ (h + 1) + j)) (i % 2 ^ (h + 2))
def lam (N:ℕ) (S:List ℕ):ℕ→ℕ→BF64
  | 0 => leafRow S
  | h + 1 => treeLevel N h (lam N S h)
def syn0 (N ℓ:ℕ) (S:List ℕ) (y:ℕ→BF64):BF64 :=
  (S.map fun j => y j * lam N S ℓ j).sum
def syn1 (N ℓ:ℕ) (S:List ℕ) (y:ℕ→BF64):BF64 :=
  (S.map fun j => y j * lam N S ℓ j * ptK j).sum
def errIdx (N ℓ:ℕ) (S:List ℕ) (y:ℕ→BF64):ℕ :=
  (syn1 N ℓ S y * (syn0 N ℓ S y)⁻¹).toBitVec.toNat
def corrAt (N ℓ:ℕ) (S:List ℕ) (y:ℕ→BF64) (j:ℕ):Prop :=
  syn0 N ℓ S y≠0∧errIdx N ℓ S y < 2 ^ ℓ∧errIdx N ℓ S y=j
instance (N ℓ:ℕ) (S:List ℕ) (y:ℕ→BF64) (j:ℕ):Decidable (corrAt N ℓ S y j):=by
  unfold corrAt; infer_instance
def gIn (N ℓ:ℕ) (S:List ℕ) (y:ℕ→BF64) (j:ℕ):BF64 :=
  (if j∈S then y j * lam N S ℓ j else 0) + if corrAt N ℓ S y j then syn0 N ℓ S y else 0
def gEval (N ℓ:ℕ) (S:List ℕ) (y:ℕ→BF64):ℕ→BF64 :=
  fwdRun ptK N (ℓ + 1) fun i => if i < 2 ^ ℓ then bflyRun ptK N 0 ℓ (gIn N ℓ S y) i else 0
def fCos (N ℓ:ℕ) (S:List ℕ) (y:ℕ→BF64) (i:ℕ):BF64 :=
  if i < 2 ^ ℓ then 0 else gEval N ℓ S y i * (lam N S ℓ i)⁻¹
def fd1 (N ℓ:ℕ) (S:List ℕ) (y:ℕ→BF64) (x:ℕ):BF64 :=
  bflyRun ptK N 0 (ℓ + 1) (fCos N ℓ S y) (2 ^ ℓ + x)
def OneErr (ℓ k:ℕ) (S:List ℕ) (y:ℕ→BF64) (c:Fin k→BF64):Prop :=
  S.Nodup∧S.length=k + 2∧(∀ j∈S,j < 2 ^ ℓ) ∧
    ∃ e,∀ j∈S,j≠e→y j=encN ptK c j
theorem oneErr_example:OneErr 1 0 [0,1] (fun j => if j=0 then 1 else 0) Fin.elim0:=by
  refine ⟨by decide,rfl,by decide,0,fun j hj hj0 => ?_⟩
  simp [encN,hj0]
end Lvm6.FD
