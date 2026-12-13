import Fill26
set_option autoImplicit false
set_option maxRecDepth 700000
set_option maxHeartbeats 5000000
namespace Wide.Priced
open RecursionFast Finset Lvm.Nb Lvm.X Lvm6.Subfield32
attribute [local irreducible] entryK storeM iterL
variable {N : ℕ}

def initRow : XIR := .blk [.const rQ 0, .const rN1 1536, .const fU 9, .const fW 9]
def advanceRow (N : ℕ) : XIR := .blk [.const uX (toWord N), .op .add rTr rTr uX]
theorem nwOne {r : ℕ} (h : r = rTr ∨ r = fU ∨ r = fW ∨ r = rC1 ∨ r = rC3) :
    ¬ Writes (fillOne N) r := by
  rcases h with rfl | rfl | rfl | rfl | rfl <;>
    simp +decide [fillOne,alphaNIR,alphaBody,Writes,Prim.dst,rBit,uT1,rTa,fG,fAl,uI,rN2,rC2,
      cTmp,rA0,rQ,rBs,uX,rTr,fU,fW,rC1,rC3]

theorem wfRow (N : ℕ) : WF (fillRow N) :=
  ⟨by simp +decide [WF,Prim.dst,rQ,rN1,fU,fW], ⟨by decide, by decide, nwOne (by simp), wfOne N⟩,
    by simp +decide [WF,Prim.dst,uX,rTr]⟩

theorem loopState (I : Array Word) {c n : ℕ} {K : Word} (b : XIR) (s : St) (hM : Inv s.M)
    (hc : 4 < c) (hcr : c < regs) (hn : n ≠ c) (hN : rd s.M n = K)
    {m : ℕ} (he : K.toNat = m) (P : ℕ → St → Prop)
    (step : ∀ j x, j < m → P j x → P (j + 1) (decS c (semXIR I b x)))
    (init : P 0 ⟨entryK c n K s.M,s.o⟩) :
    P m (semXIR I (.loopK c n K b) s) := by
  rw [loopK_eq I b s hM hc hcr hn hN,he]
  have fin := iterL_ind (f:=semXIR I b) (c:=c) (m:=m) P step m 0 _ (by omega) init
  rw [Nat.zero_add] at fin
  exact fin

theorem row_read (I : Array Word) (s : St) (hm : Inv s.M) (hn : N ≤ 27) {ta a v : ℕ}
    (hta : regs ≤ ta) (ht : ta + N ≤ a) (ha : regs ≤ a)
    (ha2 : a + 1536 < 2^64) (haz : a + 1536 ≤ s.M.size)
    (hTr : rd s.M rTr = toWord ta) (hA : rd s.M rA0 = toWord a)
    (hT : ∀ i < N, rdK s.M (ta + i) = (wRow point N v).getD i 0) :
    (∀ q < 1536, rdK (semXIR I (fillRow N) s).M (a+q) = wAt point N v (entryIndex q)) ∧
    rd (semXIR I (fillRow N) s).M rA0 = toWord (a+1536) ∧
    rd (semXIR I (fillRow N) s).M rTr = toWord (ta+N) ∧
    (∀ x, regs ≤ x → (x < a ∨ a + 1536 ≤ x) → rd (semXIR I (fillRow N) s).M x = rd s.M x) := by
  have hs := hm.1
  simp only [regs] at hs
  have w0 : WF initRow := (wfRow N).1
  have m0 := inv_sem I w0 hm
  have z0 := size_sem I initRow s
  have hr0 := hframe I initRow s (by simp +decide [initRow,Lo,Prim.dst,regs,rQ,rN1,fU,fW])
  have r0 : rd (semXIR I initRow s).M rQ = toWord 0 ∧ rd (semXIR I initRow s).M fU = toWord 9 ∧
      rd (semXIR I initRow s).M fW = toWord 9 ∧ rd (semXIR I initRow s).M rTr = toWord ta ∧
      rd (semXIR I initRow s).M rA0 = toWord a ∧ rd (semXIR I initRow s).M rN1 = 1536 := by
    simp only [initRow, semXIR, runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (disch := first | decide | (simp only [size_set, rQ, rN1, fU, fW]; clear * - hs; omega)) only
        [rd_set_self, rd_set_ne] <;> first | rfl | exact hA | exact hTr
  have eq : fillRow N = .seq initRow (.seq (.loopK rC1 rN1 1536 (fillOne N)) (advanceRow N)) := rfl
  rw [eq,semXIR_seq,semXIR_seq]
  generalize semXIR I initRow s = s0 at m0 z0 hr0 r0
  obtain ⟨q0,u0,w0',t0,a0,n0⟩ := r0
  have hE : ∀ i, i ≠ rC1 → i ≠ cTmp → rd (entryK rC1 rN1 1536 s0.M) i = rd s0.M i :=
    fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have hME := inv_entryK (c := rC1) (n := rN1) (K := 1536) m0 (by decide)
  let P : ℕ → St → Prop := fun j x => Inv x.M ∧ x.M.size = s.M.size ∧ rd x.M rQ = toWord j ∧
    rd x.M fU = toWord 9 ∧ rd x.M fW = toWord 9 ∧ rd x.M rTr = toWord ta ∧ rd x.M rA0 = toWord (a+j) ∧
    (∀ k, regs ≤ k → (k < a ∨ a + j ≤ k) → rd x.M k = rd s.M k) ∧
    ∀ q < j, rdK x.M (a+q) = wAt point N v (entryIndex q)
  have step : ∀ j x, j < 1536 → P j x → P (j + 1) (decS rC1 (semXIR I (fillOne N) x)) := by
    rintro j x hj ⟨m,z,q,u,w,t,ad,fr,doneQ⟩
    obtain ⟨h1,h2,h3,h4⟩ := one_read I x m hn hj hta (by omega) (by omega) (by omega) (by omega)
      q u w t ad (v:=v) (fun i hi => by rw [← hT i hi]; exact rdK_eq (fr _ (by omega) (by omega)))
    have nw : ∀ r, (r = rTr ∨ r = fU ∨ r = fW) → rd (semXIR I (fillOne N) x).M r = rd x.M r :=
      fun r hr => frame I _ x (wfOne N) m r (by rcases hr with rfl | rfl | rfl <;> decide)
        (nwOne (by rcases hr with rfl | rfl | rfl <;> simp))
    have hhi : ∀ k, regs ≤ k → rC1 ≠ k := by simp only [regs,rC1]; intro k hk; omega
    refine ⟨inv_decS (inv_sem I (wfOne N) m) (by decide), by rw [size_decS,size_sem,z],
      ?_, ?_, ?_, ?_, ?_, fun k hk ho => ?_, fun i hi => ?_⟩
    · rw [rd_decS (by decide), h3]
    · rw [rd_decS (by decide), nw _ (by simp), u]
    · rw [rd_decS (by decide), nw _ (by simp), w]
    · rw [rd_decS (by decide), nw _ (by simp), t]
    · rw [rd_decS (by decide), h2, Nat.add_assoc]
    · rw [rd_decS (hhi _ hk), h4 _ hk (by omega), fr _ hk (by omega)]
    · rw [rdK_decS _ (hhi _ (by omega))]
      by_cases h : i = j
      · subst i; exact h1
      · rw [rdK_eq (h4 _ (by omega) (by omega)), doneQ i (by omega)]
  have hP0 : P 0 ⟨entryK rC1 rN1 1536 s0.M, s0.o⟩ := by
    refine ⟨hME, by simp only [size_entryK,z0], ?_, ?_, ?_, ?_, ?_, fun k hk _ => ?_, fun i hi => by omega⟩
    · exact (hE _ (by decide) (by decide)).trans q0
    · exact (hE _ (by decide) (by decide)).trans u0
    · exact (hE _ (by decide) (by decide)).trans w0'
    · exact (hE _ (by decide) (by decide)).trans t0
    · exact (hE _ (by decide) (by decide)).trans a0
    · exact (hE _ (by simp only [rC1,regs] at *; clear * - hk; omega)
        (by simp only [cTmp,regs] at *; clear * - hk; omega)).trans (hr0 _ hk)
  have fin := loopState I (fillOne N) s0 m0 (c:=rC1) (by decide) (by decide) (by decide) n0
    (m:=1536) (by decide) P step hP0
  generalize semXIR I (.loopK rC1 rN1 1536 (fillOne N)) s0 = s1 at fin
  obtain ⟨m1,_,_,_,_,tr,ad,fr,qs⟩ := fin
  have hh := hframe I (advanceRow N) s1 (by simp +decide [advanceRow,Lo,Prim.dst,regs,uX,rTr])
  refine ⟨fun q hq => ?_, ?_, ?_, fun x hx ho => ?_⟩
  · rw [rdK_eq (hh _ (by omega)), qs q hq]
  · rw [frame I _ s1 (show WF (advanceRow N) from (wfRow N).2.2) m1 _ (by decide)
      (by simp +decide [advanceRow,Writes,Prim.dst,rA0,rTr,uX]), ad]
  · have hs1 := m1.1
    simp only [regs] at hs1
    simp only [advanceRow, semXIR, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [size_set,rTr,uX]; clear * - hs1; omega)) only [rd_set_self,rd_set_ne]
    rw [tr,add_toWord]
  · rw [hh x hx,fr _ hx ho]
end Wide.Priced
