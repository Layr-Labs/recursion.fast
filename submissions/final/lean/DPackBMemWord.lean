import PackBMemory
import DPackBSynth
import Subfield32GlueXBClose

namespace Lvm6.Subfield32.X.PackB
open Lvm6.X Lvm6.X.PackB
open Lvm6.Subfield32.X
open RecursionFast Lvm.X Lvm.Nb Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound

set_option maxRecDepth 4000 in
theorem perm_word (I : Array Word) (s : St) {h b t : ℕ} (hh : h ≤ 64) (hM : Inv s.M)
    (hb : regs≤b) (ht : regs≤t) (hb2 : b+4*(32*2^h)+3<2^64) (ht2 : t+32*2^h<2^64)
    (hbs : b+4*(32*2^h)≤s.M.size) (hts : t+32*2^h≤s.M.size)
    (hdis : b+4*(32*2^h)≤t ∨ t+32*2^h≤b)
    (W : Wd E2 (2^h) 6) (hw : HoldsW s.M b h 6 W) (him : ∀ u p, (W u p).im=0) :
    HoldsW (semXIR I (permIR (32*2^h) b t) s).M b h 6
      (Lvm6.Subfield32.Deployed.PackB.synQ (foldQ (Lvm6.Subfield32.Deployed.domE h hh) Lvm6.Subfield32.Deployed.PackB.Y 0 W)) := by
  let z := semXIR I (permIR (32*2^h) b t) s
  obtain ⟨hp,_,_⟩ := perm_sem I s hM hb ht hb2 ht2 hbs hts hdis
  intro p v
  have h : ∀ (x : Bool) (u : Fin 5 → Bool),
      rdE2 z.M (b+2*(p*2^6+bitsToNat (Fin.cons x u))) =
        Lvm6.Subfield32.Deployed.PackB.synQ (foldQ (Lvm6.Subfield32.Deployed.domE h hh) Lvm6.Subfield32.Deployed.PackB.Y 0 W) (Fin.cons x u) p := by
    intro x u
    let j := p.val*32 + bitsToNat u
    have hu : bitsToNat u<32 := bitsToNat_lt u
    have hj : j < 32*2^h := by dsimp [j]; have := p.isLt; omega
    have hidx (x : Bool) : b+2*(p*2^6+bitsToNat (Fin.cons x u)) = b+4*j+2*x.toNat := by
      rw [bitsToNat_cons']; dsimp [j]; omega
    have he := hw p (Fin.cons false u)
    have ho := hw p (Fin.cons true u)
    rw [hidx] at he ho ⊢
    simp only [Bool.toNat_false,mul_zero,add_zero] at he
    simp only [Bool.toNat_true,mul_one] at ho
    obtain ⟨h0,h1,h2,h3⟩ := hp j hj
    have heer : rdK s.M (b+4*j) = (W (Fin.cons false u) p).re := congrArg QuadraticAlgebra.re he
    have heei : rdK s.M (b+4*j+1) = 0 := (congrArg QuadraticAlgebra.im he).trans (him _ _)
    have hoor : rdK s.M (b+4*j+2) = (W (Fin.cons true u) p).re := congrArg QuadraticAlgebra.re ho
    cases x
    · simp only [Bool.toNat_false,mul_zero,add_zero,Lvm6.Subfield32.Deployed.PackB.syn_false]
      apply QuadraticAlgebra.ext
      · change wK (rd z.M (b+4*j))=0
        rw [h0]; rfl
      · change rdK z.M (b+4*j+1)=0
        exact (congrArg wK h1).trans heei
    · simp only [Bool.toNat_true,mul_one,Lvm6.Subfield32.Deployed.PackB.syn_true,foldQ,zero_mul,add_zero]
      apply QuadraticAlgebra.ext
      · change rdK z.M (b+4*j+2)=_
        refine ((congrArg wK h2).trans hoor).trans ?_
        simp [Lvm6.Subfield32.Deployed.PackB.Y,QuadraticAlgebra.re_add,QuadraticAlgebra.re_mul,him]
      · change rdK z.M (b+4*j+2+1)=_
        rw [show b+4*j+2+1=b+4*j+3 by omega]
        refine ((congrArg wK h3).trans heer).trans ?_
        simp [Lvm6.Subfield32.Deployed.PackB.Y,QuadraticAlgebra.im_add,QuadraticAlgebra.im_mul,him]
  simpa only [Fin.cons_self_tail] using h (v 0) (Fin.tail v)

end Lvm6.Subfield32.X.PackB
