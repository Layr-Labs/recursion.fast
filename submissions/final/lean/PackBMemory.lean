import Lvm6XGlueCp
import Lvm6XBTr0

namespace Lvm6.X.PackB
open RecursionFast Lvm.X

/-- Change the private interpolation input blocks (F,0,G,0) into (0,0,G,F).
The contiguous scratch range is an unused prefix of level-one's existing buffer. -/
def permIR (n b t : ℕ) : XIR :=
  .seq (mcpIR n b 4 t) (.seq (scpIR n t 4 (b+3)) (.seq (zeroIR n t) (scpIR n t 4 b)))

theorem perm_wf (n b t : ℕ) : WF (permIR n b t) :=
  ⟨wf_mcpIR ..,wf_scpIR ..,wf_zeroIR ..,wf_scpIR ..⟩

theorem perm_noloop (n b t : ℕ) : NoLoopT (permIR n b t) :=
  ⟨noLoopT_mcpIR ..,noLoopT_scpIR ..,noLoopT_zeroIR ..,noLoopT_scpIR ..⟩

theorem perm_outs (n b t g : ℕ) : outs (permIR n b t) g = 0 := by
  simp [permIR,outs,outs_mcpIR,outs_scpIR,outs_zeroIR]

theorem perm_sem (I : Array Word) (s : St) {n b t : ℕ} (hM : Inv s.M)
    (hb : regs≤b) (ht : regs≤t) (hb2 : b+4*n+3<2^64) (ht2 : t+n<2^64)
    (hbs : b+4*n≤s.M.size) (hts : t+n≤s.M.size) (hdis : b+4*n≤t ∨ t+n≤b) :
    let z := semXIR I (permIR n b t) s
    (∀ i<n, rd z.M (b+4*i)=0 ∧ rd z.M (b+4*i+1)=rd s.M (b+4*i+1) ∧
        rd z.M (b+4*i+2)=rd s.M (b+4*i+2) ∧ rd z.M (b+4*i+3)=rd s.M (b+4*i)) ∧
    (∀ x, regs≤x → (x<b ∨ b+4*n≤x) → (x<t ∨ t+n≤x) → rd z.M x = rd s.M x) ∧ Inv z.M := by
  have hn : n<2^64 := by omega
  obtain ⟨a1,a2,a3⟩ := mcpIR_sem I s hM (n:=n) (src:=b) (str:=4) (dst:=t) hn (by omega) (by decide)
    ht ht2 hts (fun i hi ↦ by omega) (fun i _ ↦ by omega)
  have za := size_sem I (mcpIR n b 4 t) s
  simp only [permIR,semXIR_seq]
  generalize semXIR I (mcpIR n b 4 t) s = sA at a1 a2 a3 za ⊢
  obtain ⟨f1,f2,f3⟩ := scpIR_sem I sA a3 (n:=n) (src:=t) (str:=4) (dst:=b+3)
    (by decide) hn ht2 ht (by omega) (by omega) (fun i hi ↦ by omega) (fun i hi j hj ↦ by omega)
  have zf := size_sem I (scpIR n t 4 (b+3)) sA
  generalize semXIR I (scpIR n t 4 (b+3)) sA = sF at f1 f2 f3 zf ⊢
  obtain ⟨z1,z2,z3⟩ := zeroIR_sem I sF f3 (n:=n) (dst:=t) hn ht ht2 (by omega)
  have zz := size_sem I (zeroIR n t) sF
  generalize semXIR I (zeroIR n t) sF = sZ at z1 z2 z3 zz ⊢
  obtain ⟨p1,p2,p3⟩ := scpIR_sem I sZ z3 (n:=n) (src:=t) (str:=4) (dst:=b)
    (by decide) hn ht2 ht hb (by omega) (fun i hi ↦ by omega) (fun i hi j hj ↦ by omega)
  refine ⟨?_,?_,p3⟩
  · intro i hi
    have hkeep (j : ℕ) (hj : j=1 ∨ j=2) :
        rd (semXIR I (scpIR n t 4 b) sZ).M (b+4*i+j)=rd s.M (b+4*i+j) := by
      rw [p2 _ (by omega) (fun k hk ↦ by omega), z2 _ (by omega) (by omega),
        f2 _ (by omega) (fun k hk ↦ by omega),a2 _ (by omega) (by omega)]
    refine ⟨(p1 i hi).trans (z1 i hi),hkeep 1 (by omega),hkeep 2 (by omega),?_⟩
    rw [p2 _ (by omega) (fun k hk ↦ by omega),z2 _ (by omega) (by omega),
      show b+4*i+3=b+3+4*i by omega,f1 i hi,a1 i hi]
  · intro x hx hxh hxt
    rw [p2 _ hx (fun k hk ↦ by omega),z2 _ hx hxt,f2 _ hx (fun k hk ↦ by omega),a2 _ hx hxt]

end Lvm6.X.PackB
