import JointXSelector

namespace Packed674.JointInner.View
open RecursionFast Lvm Lvm.X Lvm.T Lvm6 Lvm6.X Lvm6.Inner4Ary Lvm6.Inner4Ary.XDesc
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

/-- Only the proof length needs inspection before deciding whether the
    component views are safe. The soundness proof separates the two accepted
    ordinary proof lengths from the length of an accepted joint proof. -/
def checkLength : XIR :=
  .seq (readAt 80 4) (.blk [.const 81 (toWord 225256), .op .eq 80 80 81])

def projections : XIR :=
  .seq selector (.ite 80 (lift true decInner4) (lift false decInner4))

def decoder : XIR := .seq checkLength (.ite 80 projections decInner4)

theorem check_wf : WF checkLength := by simp +decide [checkLength,readAt,WF,rA]

theorem check_sem (c : Digest) (π : Proof) (L : Log) (s : St) (hs : Inv s.M)
    (hπ : π.size < 2^64) :
    rd (semXIR (extractorInput c π L).toArray checkLength s).M 80 ≠ 0 ↔ π.size = 225256 := by
  have hm := hs.1
  simp only [regs] at hm
  have ht : toWord π.size = toWord 225256 ↔ π.size = 225256 := by
    constructor
    · intro h
      simpa only [toNat_toWord hπ, toNat_toWord (by decide : 225256 < 2^64)] using congrArg BitVec.toNat h
    · intro h; rw [h]
  simp (disch := first | decide | omega | (simp only [size_set]; omega)) only
    [checkLength,readAt,rA,semXIR,runPrims,List.foldl,Prim.run,rd_set_self,rd_set_ne,
     BitVec.toNat_ofNat,Nat.reducePow,Nat.reduceMod,XOp.eval,getD_toArray,tape_getD4,ht]
  split <;> simp_all

private theorem seq_exact {p q : XIR} {n m : Nat}
    (hp : sizeIR p = n) (hq : sizeIR q = m) : sizeIR (.seq p q) = n + m + 1 := by
  simp only [sizeIR,hp,hq]

private theorem branch_exact {p q : XIR} {n m : Nat}
    (hp : sizeIR p = n) (hq : sizeIR q = m) : sizeIR (.ite 80 p q) = n + m + 1 := by
  simp only [sizeIR,hp,hq]

theorem decoder_size_exact : sizeIR decoder = 434900 := by
  have h : sizeIR selector = 10803 := by decide +kernel
  have g : sizeIR checkLength = 7 := by decide
  exact seq_exact g (branch_exact (seq_exact h (branch_exact
    (resources true).2.2.2 (resources false).2.2.2)) inner_size)

theorem decoder_size : sizeIR decoder ≤ 438000 := by
  rw [decoder_size_exact]
  decide

theorem proj_bounds (r : Bool) (c : Digest) (π : Proof) (L : Log) (s : St)
    (size : π.size = 225256) (hq : ∀ e ∈ L, e.1.size < 2^64)
    (ht : (extractorInput c π L).length ≤ 2^64) (hs : Inv s.M)
    (hm : XB.mem6B + mpwX * (extractorInput c π L).length ≤ s.M.size) :
    BoundsOk (extractorInput c π L).toArray (extractorInput c π L).length
      (lift r decInner4) s := by
  have short : (extractorInput c (Front.component r π) L).length ≤ (extractorInput c π L).length :=
    Nat.le.intro (tape_delta r c L size)
  exact bounds (tape_matches r c L size ht) _ ready_inner s hs.1 _ _ short
    (decOk4_main.bounds _ _ _ _ (by rw [len _ size]; cases r <;> decide) hq (short.trans ht) hs
      ((Nat.add_le_add_left (Nat.mul_le_mul_left _ short) _).trans hm))

theorem ordinary_cost (t : Nat) : Lvm.X.cost decInner4 t ≤ 2^47 + 6000*t := by
  exact (cost_le_lift decInner4 t).trans (upper true t)

private theorem decoder_bound (t a b c d e : Nat) (ha : a ≤ 11000)
    (hb : b ≤ 2^47 + 6000*t) (hc : c ≤ 2^47 + 6000*t)
    (hd : d ≤ 2^47 + 6000*t) (he : e ≤ 20) :
    e + (max (a + (max b c + 1) + 1) d + 1) + 1 ≤
      2^48 - 2^36 - 1000 + 8000*t := by omega

theorem decoder_ok : DecOk4 decoder where
  wf := ⟨check_wf,⟨selector_wf,wf _ _ decOk4_main.wf,wf _ _ decOk4_main.wf⟩,decOk4_main.wf⟩
  bounds c π L s hπ hq ht hs hm := by
    let I := (extractorInput c π L).toArray
    let z := semXIR I checkLength s
    have hz : Inv z.M := inv_sem _ check_wf hs
    have hz' : z.M.size = s.M.size := size_sem ..
    rw [decoder,boundsOk_seq]
    refine ⟨boundsOk_of_safe (safe_of_noLoopT (by simp [checkLength,readAt,NoLoopT])) check_wf s hs,?_⟩
    rw [boundsOk_ite]
    split
    · exact decOk4_main.bounds _ _ _ z hπ hq ht hz (by rw [hz']; exact hm)
    next yes =>
      have sz := (check_sem c π L s hs hπ).mp yes
      rw [projections,boundsOk_seq]
      refine ⟨boundsOk_of_safe (safe_of_noLoopT selector_facts.1) selector_wf z hz,?_⟩
      rw [boundsOk_ite]
      split <;> exact proj_bounds _ _ _ _ _ sz hq ht (inv_sem _ selector_wf hz)
        (by rw [size_sem,size_sem]; exact hm)
  cost t := by
    have a := selector_cost t
    have b := upper true t
    have c := upper false t
    have d := ordinary_cost t
    have e : Lvm.X.cost checkLength t ≤ 20 := by
      simp +decide [checkLength,readAt,Lvm.X.cost,blkSteps]
    exact decoder_bound t _ _ _ _ _ a b c d e
  outs t := by
    have e : outs checkLength t = 0 := by simp [checkLength,readAt,outs]
    simp only [decoder,projections,outs,e,selector_out,output,zero_add,max_self]
    exact decOk4_main.outs t

end Packed674.JointInner.View
