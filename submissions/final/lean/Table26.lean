import Row26
set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 6000000
namespace Wide.Priced
open RecursionFast Finset Lvm.Nb Lvm.X Lvm6.Subfield32
attribute [local irreducible] entryK storeM
variable {N : ℕ}

def initCache (N tb : ℕ) : XIR :=
  .blk [.const rTr (toWord tb), .const rA0 (toWord (tb+extra)), .const rN3 (toWord N)]

def hasCache (M : Mem) (N tb : ℕ) : Prop :=
  ∀ v < N, ∀ b < 3, ∀ i < 512,
    rdK M (tb + extra + 1536 * v + b * 512 + i) = wAt point N v (i * 2^(9*b))

theorem sliced {b i : ℕ} (hi : i < 512) :
    entryIndex (b * 512 + i) = i * 2^(9*b) := by
  have h1 : (b * 512 + i) % 512 = i := by omega
  have h2 : (b * 512 + i) / 512 = b := by omega
  rw [entryIndex, h1, h2, Nat.mul_comm b 9]

theorem cache_read (I : Array Word) (s : St) (hm : Inv s.M) (hn : N ≤ 27) {tb : ℕ}
    (htb : regs ≤ tb) (ht2 : tb + extra + 1536 * N < 2^64) (hsz : tb + extra + 1536 * N ≤ s.M.size)
    (hT : ∀ v < N, ∀ i < N, rdK s.M (tb + N * v + i) = (wRow point N v).getD i 0) :
    let S := semXIR I (.seq (initCache N tb) (.loopK rC3 rN3 (toWord N) (fillRow N))) s
    hasCache S.M N tb ∧
    (∀ k, regs ≤ k → (k < tb + extra ∨ tb + extra + 1536 * N ≤ k) → rd S.M k = rd s.M k) ∧
    Inv S.M ∧ S.M.size = s.M.size := by
  have hs := hm.1
  simp only [regs] at hs
  have w0 : WF (initCache N tb) := by simp +decide [initCache,WF,Prim.dst,rA0,rTr,rN3]
  have m0 := inv_sem I w0 hm
  have z0 := size_sem I (initCache N tb) s
  have hr0 := hframe I (initCache N tb) s (by simp +decide [initCache,Lo,Prim.dst,regs,rA0,rTr,rN3])
  have r0 : rd (semXIR I (initCache N tb) s).M rTr = toWord tb ∧
      rd (semXIR I (initCache N tb) s).M rA0 = toWord (tb+extra) ∧
      rd (semXIR I (initCache N tb) s).M rN3 = toWord N := by
    simp only [initCache, semXIR, runPrims, List.foldl, Prim.run]
    refine ⟨?_, ?_, ?_⟩ <;>
      simp (disch := first | decide | (simp only [size_set,rTr,rA0,rN3]; clear * - hs; omega)) only
        [rd_set_self,rd_set_ne]
  dsimp only
  rw [semXIR_seq]
  generalize semXIR I (initCache N tb) s = s0 at m0 z0 hr0 r0
  obtain ⟨t0,a0,n0⟩ := r0
  have hE : ∀ i, i ≠ rC3 → i ≠ cTmp → rd (entryK rC3 rN3 (toWord N) s0.M) i = rd s0.M i :=
    fun i h1 h2 => entryK_frame _ (Ne.symm h1) (Ne.symm h2)
  have hME := inv_entryK (c:=rC3) (n:=rN3) (K:=toWord N) m0 (by decide)
  let P : ℕ → St → Prop := fun j x => Inv x.M ∧ x.M.size = s.M.size ∧
    rd x.M rTr = toWord (tb + N * j) ∧ rd x.M rA0 = toWord (tb + extra + 1536 * j) ∧
    (∀ k, regs ≤ k → (k < tb + extra ∨ tb + extra + 1536 * j ≤ k) → rd x.M k = rd s.M k) ∧
    ∀ v < j, ∀ b < 3, ∀ i < 512,
      rdK x.M (tb + extra + 1536 * v + b * 512 + i) = wAt point N v (i * 2^(9*b))
  have step : ∀ j x, j < N → P j x → P (j + 1) (decS rC3 (semXIR I (fillRow N) x)) := by
    rintro j x hj ⟨m,z,t,ad,fr,pre⟩
    have hn2 : N * j + N ≤ extra := by
      have htemp := Nat.mul_le_mul hn (show j ≤ 27 by omega)
      unfold extra
      omega
    obtain ⟨h1,h2,h3,h4⟩ := row_read I x m hn (by omega) (by omega) (by omega) (by omega) (by omega)
      t ad (v:=j) (fun i hi => by rw [← hT j hj i hi]; exact rdK_eq (fr _ (by omega) (by omega)))
    have hhi : ∀ k, regs ≤ k → rC3 ≠ k := by simp only [regs,rC3]; intro k hk; omega
    refine ⟨inv_decS (inv_sem I (wfRow N) m) (by decide), by rw [size_decS,size_sem,z],
      ?_, ?_, fun k hk ho => ?_, fun v hv b hb i hi => ?_⟩
    · rw [rd_decS (by decide),h3,Nat.mul_add,Nat.mul_one,Nat.add_assoc]
    · rw [rd_decS (by decide),h2,Nat.mul_add,Nat.mul_one,Nat.add_assoc]
    · rw [rd_decS (hhi _ hk),h4 _ hk (by omega),fr _ hk (by omega)]
    · rw [rdK_decS _ (hhi _ (by omega))]
      by_cases h : v = j
      · subst v
        rw [Nat.add_assoc (tb+extra+1536*j) (b*512) i,h1 _ (by omega), sliced hi]
      · rw [rdK_eq (h4 _ (by omega) (by omega)), pre v (by omega) b hb i hi]
  have hP0 : P 0 ⟨entryK rC3 rN3 (toWord N) s0.M, s0.o⟩ := by
    refine ⟨hME,by simp only [size_entryK,z0],?_,?_,fun k hk _ => ?_,fun v hv => by omega⟩
    · simpa using (hE _ (by decide) (by decide)).trans t0
    · simpa using (hE _ (by decide) (by decide)).trans a0
    · exact (hE _ (by simp only [rC3,regs] at *; clear * - hk; omega)
        (by simp only [cTmp,regs] at *; clear * - hk; omega)).trans (hr0 _ hk)
  have fin := loopState I (fillRow N) s0 m0 (c:=rC3) (by decide) (by decide) (by decide) n0
    (m:=N) (toNat_toWord (by omega)) P step hP0
  exact ⟨fin.2.2.2.2.2,fin.2.2.2.2.1,fin.1,fin.2.1⟩

theorem tables_sem (I : Array Word) (s : St) (hm : Inv s.M) (hn : N ≤ 27) (hn1 : 1 ≤ N) {tb : ℕ}
    (htb : regs ≤ tb) (ht2 : tb + extra + 1536 * N < 2^64) (hsz : tb + extra + 1536 * N ≤ s.M.size) :
    let S := semXIR I (tables N tb) s
    hasCache S.M N tb ∧
    (∀ k, regs ≤ k → (k < tb ∨ (tb + N*N ≤ k ∧ k < tb + extra) ∨ tb + extra + 1536 * N ≤ k) →
      rd S.M k = rd s.M k) ∧ Inv S.M ∧ S.M.size = s.M.size := by
  have hn2 : N*N ≤ extra := by have := Nat.mul_le_mul hn hn; unfold extra; omega
  obtain ⟨tab,frame0,m0,z0⟩ := NTT.wtabNIR_sem I s hm (N:=N) (by omega) hn1 htb (by omega) (by omega)
  obtain ⟨cache,fr,m,z⟩ := cache_read I _ m0 hn htb ht2 (by omega) tab
  have e : tables N tb = .seq (NTT.wtabNIR N tb) (.seq (initCache N tb) (.loopK rC3 rN3 (toWord N) (fillRow N))) := rfl
  dsimp only
  rw [e,semXIR_seq]
  exact ⟨cache,fun k hk ho => (fr _ hk (by omega)).trans (frame0 _ hk (by omega)),m,z.trans z0⟩

end Wide.Priced
