import Tree26
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 6500000
namespace Wide.Priced
open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Lvm6.Subfield32 Lvm6.Subfield32.Machine
attribute [local irreducible] entryK storeM
def LamReady (N ℓ B : ℕ) (S : List ℕ) (M : Mem) : Prop :=
  hasCache M N B ∧
  (∀ i < S.length, rd M (sA B + i) = toWord (S.getD i 0)) ∧
  (∀ i < 2 ^ (ℓ + 1), rdK M (tA B ℓ + i) = Lvm6.Subfield32.FD.lam N S ℓ i) ∧
  (∀ j < 2 ^ ℓ, rdK M (iA B ℓ + j) = (Lvm6.Subfield32.FD.lam N S ℓ (2 ^ ℓ + j))⁻¹)

theorem lamIR_o (I : Array Word) (N ℓ m B : ℕ) (s : St) : (semXIR I (lamIR N ℓ m B) s).o = s.o := by
  refine sem_oF I _ s ?_
  simp [lamIR, hasOutF, hasOutF_treeIR, mulK, invK,
    Lvm6.Subfield32.FD.leavesIR, Lvm6.Subfield32.FD.leafBody, dummiesIR, dummyBody, invsIR, invBody, NTT.rowFirst, copyPoint, Lvm6.Subfield32.FD.basis_hasOutF]

theorem lamIR_sem (I : Array Word) (s : St) (hM : Lvm.X.Inv s.M) {N ℓ B : ℕ} {S : List ℕ}
    (hN : ℓ + 1 ≤ N) (hN64 : N ≤ 27) (hRoom : extra + 1536 * N ≤ 4096 + 2^ℓ) (hB : regs ≤ B) (hsz : fdEnd B ℓ ≤ s.M.size)
    (h64 : fdEnd B ℓ < 2 ^ 64) (hm : S.length ≤ 2 ^ ℓ) (hSn : ∀ j ∈ S, j < 2 ^ ℓ)
    (hC : hasCache s.M N B) (hS : ∀ i < S.length, rd s.M (sA B + i) = toWord (S.getD i 0)) :
    LamReady N ℓ B S (semXIR I (lamIR N ℓ S.length B) s).M ∧ Lvm.X.Inv (semXIR I (lamIR N ℓ S.length B) s).M ∧
    (semXIR I (lamIR N ℓ S.length B) s).o = s.o ∧
    ∀ x, regs ≤ x → (x < B ∨ (sA B ≤ x ∧ x < tA B ℓ) ∨ fdEnd B ℓ ≤ x) →
      rd (semXIR I (lamIR N ℓ S.length B) s).M x = rd s.M x := by
  have hs := hM.1
  have hB' := hB
  simp only [regs] at hs hB'
  have hNN := NN_le (show N ≤ 64 by omega)
  have hN1 : 1 ≤ N := by (clear h64; omega)
  have hn2 : 2 ^ (ℓ + 1) = 2 * 2 ^ ℓ := by rw [pow_succ]; ring
  have hfd : fdEnd B ℓ = B + 4096 + 11 * 2 ^ ℓ := rfl
  have hto := lamIR_o I N ℓ S.length B s
  refine (fun (h : _ ∧ _ ∧ _) => ⟨h.1, h.2.1, hto, h.2.2⟩) ?_
  rw [lamIR, semXIR_seq]; (try rw [semXIR_seq]); (try rw [semXIR_seq]); (try rw [semXIR_seq])
  all_goals
    obtain ⟨l1, l2, l3⟩ := Lvm6.Subfield32.FD.leavesIR_sem I s hM hB hsz h64
    have z2 := size_sem I (Lvm6.Subfield32.FD.leavesIR ℓ B) s
    generalize semXIR I (Lvm6.Subfield32.FD.leavesIR ℓ B) s = s2 at l1 l2 l3 z2
    have hS2 : ∀ i < S.length, rd s2.M (sA B + i) = toWord (S.getD i 0) := fun i hi => by
      rw [l2 _ (by simp only [regs, sA]; (clear h64; omega)) (Or.inl (by simp only [sA, tA]; (clear h64; omega))),
        hS i hi]
    obtain ⟨d1, d2, d3⟩ := dummiesIR_sem I s2 l3 hB (by rw [z2]; exact hsz) h64 hm hSn hS2 l1
    have z3 := size_sem I (dummiesIR ℓ S.length B) s2
    generalize semXIR I (dummiesIR ℓ S.length B) s2 = s3 at d1 d2 d3 z3
    have hc : hasCache s.M N (tbA B) := hC
    have tb3 : ∀ v < N, ∀ b < 3, ∀ i < 512, rdK s3.M (tbA B + extra + 1536 * v + b * 512 + i) = wAt point N v (i * 2^(9*b)) :=
      fun v hv b hb i hi => by

        rw [rdK_eq (d2 _ (by simp only [regs, tbA]; (clear h64; omega)) (Or.inl (by simp only [tbA, tA]; (clear h64; omega)))),
          rdK_eq (l2 _ (by simp only [regs, tbA]; (clear h64; omega)) (Or.inl (by simp only [tbA, tA]; (clear h64; omega)))),
          hc v hv b hb i hi]
    obtain ⟨t1, t2, t3, t4⟩ := treeIR_sem I (S := S) hN hN64 hRoom hB ℓ le_rfl s3 d3
      (by rw [z3, z2]; exact hsz) h64 tb3 (fun i hi => by rw [d1 i hi]; rfl)
    generalize semXIR I (treeIR N ℓ B ℓ) s3 = s4 at t1 t2 t3 t4
    obtain ⟨v1, v2, v3⟩ := invsIR_sem I s4 t3 hB (by rw [t4, z3, z2]; exact hsz) h64
  refine ⟨?_, ?_, ?_⟩
  · -- `LamOk`
    refine ⟨fun v hv b hb i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun j hj => ?_⟩
    · rw [rdK_eq (v2 _ (by simp only [regs, tbA]; (clear h64; omega)) (Or.inl (by simp only [tbA, iA]; (clear h64; omega)))),
        rdK_eq (t2 _ (by simp only [regs, tbA]; (clear h64; omega)) (Or.inl (by simp only [tbA, tA]; (clear h64; omega))))]
      exact tb3 v hv b hb i hi
    · rw [v2 _ (by simp only [regs, sA]; (clear h64; omega)) (Or.inl (by simp only [sA, iA]; (clear h64; omega))),
        t2 _ (by simp only [regs, sA]; (clear h64; omega)) (Or.inl (by simp only [sA, tA]; (clear h64; omega))),
        d2 _ (by simp only [regs, sA]; (clear h64; omega)) (Or.inl (by simp only [sA, tA]; (clear h64; omega))), hS2 i hi]
    · rw [rdK_eq (v2 _ (by simp only [regs, tA]; (clear h64; omega)) (Or.inl (by simp only [tA, iA]; (clear h64; omega)))), t1 i hi]
    · rw [v1 j hj, show tA B ℓ + 2 ^ ℓ + j = tA B ℓ + (2 ^ ℓ + j) by ring, t1 _ (by (clear h64; omega))]
  · exact v3
  · intro x hx hx2
    simp only [regs] at hx
    rw [v2 x (by simp only [regs]; (clear h64; omega)) (by simp only [iA, sA, tA, fdEnd] at *; (clear h64; omega)),
      t2 x (by simp only [regs]; (clear h64; omega)) (by simp only [xA, sA, tA, fdEnd] at *; (clear h64; omega)),
      d2 x (by simp only [regs]; (clear h64; omega)) (by simp only [sA, tA, fdEnd] at *; (clear h64; omega)),
      l2 x (by simp only [regs]; (clear h64; omega)) (by simp only [sA, tA, fdEnd] at *; (clear h64; omega))]

end Wide.Priced
