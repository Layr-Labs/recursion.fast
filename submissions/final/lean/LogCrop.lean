import LogKeyGuard
import ProjectedRecodeFlags
namespace ProjectedRow.LogTree.Rows
open RecursionFast Lvm.X LogWords Channels Delivery
open Lvm6.Hybrid (Lut.table)
open Lvm6.ProjectedPack (low high)
open Lvm6.ProjectedParser (word8)
open Lvm6.ProjectedSwitch (bodyOf leafWidth)
open Lvm6.ProjectedLedger (Stage)
open Lvm (FK)
open Lvm.FS (Bytes)
open scoped Classical
noncomputable section
set_option maxRecDepth 6200
set_option maxHeartbeats 600000
theorem crop_linear (x y:Word):crop (x ^^^ y)=crop x ^^^ crop y:=by
  have hl (a b:LeanVM.Parameters.K) :
      (low (a + b)).val=(low a).val + (low b).val:=by
    simp only [low,high,map_add]
    ring
  let a:FK:=⟨UInt64.ofBitVec x⟩
  let b:FK:=⟨UInt64.ofBitVec y⟩
  change raw (low (FK.toBF64 (a+b))).val =
    raw (low (FK.toBF64 a)).val ^^^ raw (low (FK.toBF64 b)).val
  rw [FK.toBF64_add,hl]
  generalize (low (FK.toBF64 a)).val=u
  generalize (low (FK.toBF64 b)).val=v
  have he:FK.ofBF64 (u + v)=FK.ofBF64 u + FK.ofBF64 v:=FK.toBF64_injective (by simp)
  rw [raw,he]
  rfl
theorem bytes_to_nat (xs:List UInt8) (off n:Nat) :
    CompPoly.Bytes.ofListLE (List.ofFn (fun j:Fin n => xs[off+j.val]?.getD 0)) =
    ofLE ((xs.drop off).take n):=by
  induction n generalizing off with
  | zero => simp [ofLE,CompPoly.Bytes.ofListLE_nil]
  | succ n ih =>
    rw [List.ofFn_succ,CompPoly.Bytes.ofListLE_cons]
    simp only [Fin.val_zero,Nat.add_zero,Fin.val_succ]
    have e:(fun j:Fin n => xs[off+(j.val+1)]?.getD 0) =
        (fun j:Fin n => xs[off+1+j.val]?.getD 0):=by
      funext j
      rw [show off+(j.val+1)=off+1+j.val by omega]
    rw [e]
    rw [ih,← List.drop_drop]
    have hz:xs[off]? = (xs.drop off)[0]? := by simp
    rw [hz]
    cases xs.drop off <;> simp [ofLE]
theorem packed (b:Bytes) (i:ℕ):cell b i=(packBytes b).getD i 0:=by
  rw [Depth.cr_pk_getD']
  apply BitVec.eq_of_toNat_eq
  change (FK.ofBytes (word8 b (8*i))).val.toNat=_
  rw [FK.ofBytes_toNat,toNat_toWord (show ofLE ((b.drop (8*i)).take 8) < 2^64 from
    (ofLE_lt _).trans_le (Nat.pow_le_pow_right (by decide) (by simp):_≤256^8))]
  simp only [word8,List.getD_eq_getElem?_getD,CompPoly.Bytes.ofVecLE,Vector.toList_ofFn]
  exact bytes_to_nat _ _ _
def width:Stage→ℕ | .outer => 24 | .middle => 32
def rows:Stage→ℕ | .outer => 2^22 | .middle => 2^21
def start:Stage→ℕ | .outer => Recode.leaf .first | .middle => Recode.leaf .middle
def base:Stage→ℕ | .outer => bigMap.c | .middle => midMap.c
def addr (a:Stage) (i k:ℕ):=base a + i*width a + k
def trim (a:Stage) (k:ℕ) (w:Word) :=
  if a = .outer∧k=23 then crop w else w
def rawAt (I:Array Word) (ptr:Word) (k:ℕ) :=
  if toWord (8*(4+k)) < I.getD ptr.toNat 0 then Keys.arg I ptr (5+k) else 0
def value (a:Stage) (I:Array Word) (ptr:Word) (k:ℕ) :=
  trim a k (rawAt I ptr k)
variable {x:Digest} {π:Proof} {L:Log} {i k:ℕ} {a:Stage}
theorem raw_at (ht:RdDom (pos π) x π L) (hi:i < L.length) (hk:k < width a) :
    rawAt (crTape x π L) (Keys.cursor π L i) k=cell (bodyOf a L[i].1) k:=by
  have ht':=ht.posE_lt hi
  have hk':k < 32:=hk.trans_le (by cases a <;> decide)
  have hn:=ht.hq _ (List.getElem_mem hi)
  have hw:leafWidth a=8*width a:=by cases a <;> rfl
  rw [packed,bodyOf,hw,Depth.cr_pk_take8 _ hk,Depth.cr_pk_drop8 _ 4 k,
    rawAt,Keys.cursor,toNat_toWord (by omega),cr_tp_len ht hi]
  simp only [BitVec.lt_def,toNat_toWord (by omega:8*(4+k) < 2^64),toNat_toWord hn]
  by_cases h:8*(4+k) < L[i].1.size
  · rw [ite_eq_left h,Keys.arg,toWord_add,toNat_toWord (by omega),
      show posE4 (pos π) L i+(5+k)=posE4 (pos π) L i+1+(4+k) by omega]
    exact cr_tp_q ht hi (by omega)
  rw [ite_eq_right h,Depth.cr_pk_getD,Lvm.FS.qb,cr_size_toList,ite_eq_right h]
theorem limb_eq (d:Digest) (w:Nat) (hw:w < 4) :
    (packBytes d.toList).getD w 0=Tapping.limbAt d w:=by
  have hl:d.toList.length=32:=by simp
  have ha:ofLE (d.toList.drop (8*w))=ofLE d.toList / 2^(64*w):=by
    have h:=Output.ofLE_append (d.toList.take (8*w)) (d.toList.drop (8*w))
    have he:(d.toList.take (8*w)).length=8*w:=by rw [List.length_take,hl];omega
    have hh:=ofLE_lt (d.toList.take (8*w))
    have he':(256:Nat)^(8*w)=2^(64*w):=by rw [pow_mul,pow_mul 2];congr 1
    rw [List.take_append_drop,he,he'] at h
    rw [he,he'] at hh
    rw [h,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt hh,zero_add]
  have h:=(Depth.takeWord (d.toList.drop (8*w)) (by rw [List.length_drop,hl];omega)).1
  rw [ha,Depth.cr_pk_drop8,Nat.add_zero] at h
  rw [← BitVec.toNat_inj,Tapping.limbAt_nat d w hw,h]
end
end ProjectedRow.LogTree.Rows
