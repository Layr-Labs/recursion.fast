import DPackBWeight
import Lvm6XBInd
import Subfield32GlueXBClose

namespace Lvm6.Subfield32.XB.PackB
open Lvm6.XB
open Lvm6.Subfield32.XB
open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir
open Lvm6.X

def Pcol (m : ℕ) := 4*(m/2)+2+(1-m%2)
def fin : XIR := finIRB (fun m ↦ XGB.colBD 0 + XGB.strD 0 * Pcol m) 43

theorem fin_part : PartOk fin XGB.finCap := by
  obtain ⟨a,b,c,d⟩ := finIRB_part (fun m ↦ XGB.colBD 0 + XGB.strD 0 * Pcol m) 43 (by decide)
  exact ⟨a,b,c,fun t ↦ (d t).trans (by simp only [laneStrideB,XGB.finCap]; norm_num)⟩

theorem lowRep {Tc : Lvm6.Subfield32.X.CT E2 6} {U : Tup E2 6} (hR : Lvm6.Subfield32.X.RepT (2^17-1+6) Tc U)
    (u : Fin 6 → Bool) (a : Fin 17 → Bool) : Lvm6.Subfield32.Deployed.lowMsgF 17 (U u) a = Tc u (bitsToNat a) := by
  have hR' : ∀ v, U v = ∑ j : Fin (2^17-1+6+1), Polynomial.C (Tc v j) * (novM Lvm6.Subfield32.point j : Polynomial E2) := hR
  have hs : ∑ j ∈ range (2 ^ 17 + 6), Polynomial.C (Tc u j) * (novM Lvm6.Subfield32.point j : Polynomial E2) =
      ∑ j ∈ range (2 ^ 17 + 6), Polynomial.C (Tc u j)*Lvm6.Subfield32.Deployed.novelF j :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [Lvm6.Subfield32.X.novM_eq_novelF (F:=E2) (lt_of_lt_of_le (mem_range.1 hj) (by norm_num))]
  rw [hR' u,Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ Polynomial.C (Tc u j)*(novM Lvm6.Subfield32.point j : Polynomial E2))
    (2^17-1+6+1),show 2^17-1+6+1=2^17+6 by norm_num,hs,Lvm6.Subfield32.X.lowMsgF_sum_novelF (by norm_num) (by norm_num)]

noncomputable def extractTuple (U : Tup E2 6) : Tup E2 6 :=
  Lvm6.Subfield32.Deployed.PackB.unpack (fun u ↦ U (Fin.cons true u))

theorem low_extract (U : Tup E2 6) (v : Fin 6 → Bool) (a : Fin 17 → Bool) :
    (Lvm6.Subfield32.Deployed.lowMsgF 17 (extractTuple U v) a).re =
      let x := Lvm6.Subfield32.Deployed.lowMsgF 17 (U (Fin.cons true (Fin.tail v))) a
      if v 0 then x.re else x.im := by
  have h := Lvm6.Subfield32.Deployed.PackB.low_parts (U (Fin.cons true (Fin.tail v))) (κ:=17) (by decide) a
  unfold extractTuple Lvm6.Subfield32.Deployed.PackB.unpack joinT
  cases hv : v 0
  · simpa [Lvm6.Subfield32.Deployed.lowMsgF_map (by decide : 17≤64),Lvm6.Subfield32.Deployed.PackB.Y,QuadraticAlgebra.im_add,QuadraticAlgebra.im_mul] using
      (congrArg QuadraticAlgebra.im h).symm
  · simpa [Lvm6.Subfield32.Deployed.lowMsgF_map (by decide : 17≤64),Lvm6.Subfield32.Deployed.PackB.Y,QuadraticAlgebra.re_add,QuadraticAlgebra.re_mul] using
      (congrArg QuadraticAlgebra.re h).symm

theorem fin_out (L : LevelX) (hcol : L.colB=XGB.colBD 0) (hstr : L.str=XGB.strD 0)
    (I : Array Word) (s : St) (U : Tup E2 6) (hrep : Lvm6.Subfield32.X.RepAt s.M L (2^17-1+6) 100 U)
    (hI : Inv s.M) (hO : s.o=#[]) (hsz : 2^32≤s.M.size) :
    Inv (semXIR I fin s).M ∧ (semXIR I fin s).o=#[] ∧ HeapHoldsB (semXIR I fin s).M (Lvm6.Subfield32.Deployed.decDB (extractTuple U)) := by
  obtain ⟨Tc,hR,hC⟩ := hrep
  have hc0 : XGB.colBD 0 = 2885685328 := rfl
  have hs0 : XGB.strD 0 = 8388608 := by norm_num [XGB.strD,XGB.ht6]
  have hst : laneStrideB = 131072 := rfl
  have hsrc : ∀ m<43, regs≤XGB.colBD 0+XGB.strD 0*Pcol m ∧
      XGB.colBD 0+XGB.strD 0*Pcol m+laneStrideB<2^64 ∧
      (XGB.colBD 0+XGB.strD 0*Pcol m+laneStrideB≤colB6 ∨ colB6+43*laneStrideB≤XGB.colBD 0+XGB.strD 0*Pcol m) := by
    intro m hm
    have hpc : Pcol m<88 := by dsimp [Pcol]; omega
    rw [hc0,hs0,hst]; norm_num [regs,colB6]; omega
  obtain ⟨f1,_,f3,f4⟩ := finIRB_sem I _ hsrc 43 (by decide) s hI (by norm_num [colB6,laneStrideB] at *; omega)
  refine ⟨f3,f4.trans hO,fun w hw ↦ ?_⟩
  have hst' : 2^17=laneStrideB := rfl
  have hs : 0<laneStrideB := by decide
  have hw' : w=w/laneStrideB*laneStrideB+w%laneStrideB := by rw [Nat.mul_comm]; exact (Nat.div_add_mod _ _).symm
  have hm : w/laneStrideB<43 := (Nat.div_lt_iff_lt_mul hs).2 (by simpa [hst'] using hw)
  generalize w/laneStrideB=m at hm hw'
  generalize hh : w%laneStrideB=r at hw'
  have hr : r<laneStrideB := hh ▸ Nat.mod_lt _ hs
  subst hw'
  rw [←Nat.add_assoc,show fin=finIRB (fun m ↦ XGB.colBD 0+XGB.strD 0*Pcol m) 43 from rfl,f1 m hm r hr]
  let v : Fin 6 → Bool := fun i ↦ m.testBit i
  let u := Fin.cons true (Fin.tail v)
  have hv : bitsToNat v=m := bitsToNat_testBit (by omega : m<2^6)
  have hu : bitsToNat u = 2*(m/2)+1 := by
    have hd := bitsToNat_cons' (v 0) (Fin.tail v)
    rw [Fin.cons_self_tail,hv] at hd
    dsimp [u]; rw [bitsToNat_cons']; cases hv0 : v 0 <;> simp [hv0] at hd ⊢ <;> omega
  have e1 : (fun i : Fin 6 ↦ (m*laneStrideB+r).testBit (17+i))=v := funext fun i ↦ by
    rw [show 17+(i:ℕ)=i+17 by omega,←Nat.testBit_div_two_pow,show (m*laneStrideB+r)/2^17=m by rw [hst]; omega]
  have e2 : bitsToNat (fun i : Fin 17 ↦ (m*laneStrideB+r).testBit i)=r := by
    have he : (fun i : Fin 17 ↦ (m*laneStrideB+r).testBit i)=fun i : Fin 17 ↦ r.testBit i := funext fun i ↦ by
      have hr' : (m*laneStrideB+r)%2^17=r := by rw [hst]; omega
      conv_rhs => rw [←hr']
      rw [Nat.testBit_mod_two_pow,decide_eq_true i.isLt,Bool.true_and]
    rw [he]; exact bitsToNat_testBit (by rw [hst] at hr; omega)
  show _ = (K.lane (Lvm6.Subfield32.Deployed.decDB (extractTuple U) (m*laneStrideB+r))).toBitVec
  simp only [Lvm6.Subfield32.Deployed.decDB,e1,low_extract,lowRep hR,e2]
  have hbit : v 0 = decide (m%2=1) := by simp [v,Nat.testBit_zero,Nat.bodd]
  have hid (i : Fin 2) (hi : Pcol m=2*bitsToNat u+i.val) :
      rdK s.M (XGB.colBD 0+XGB.strD 0*Pcol m+r) = basisE2.coord i (Tc u r) := by
    have hh := hC u i (by rw [hu]; have := i.isLt; omega) r (by rw [hst] at hr; norm_num; omega)
    simpa only [hcol,hstr,←hi] using hh
  cases hpar : m%2 with
  | zero =>
    simp only [hbit,hpar,Nat.zero_ne_one,decide_false,Bool.false_eq_true,if_false]
    have hh := hid 1 (by rw [hu]; dsimp [Pcol]; omega)
    rw [coord1_E2] at hh; exact congrArg BF64.toBitVec hh
  | succ v' =>
    have he : m%2=1 := by omega
    simp only [hbit,he,decide_true,if_true]
    have hh := hid 0 (by rw [hu]; dsimp [Pcol]; omega)
    rw [coord0_E2] at hh; exact congrArg BF64.toBitVec hh

end Lvm6.Subfield32.XB.PackB
