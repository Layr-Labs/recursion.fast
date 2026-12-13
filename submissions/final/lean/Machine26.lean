import Shared26
import Lookup
set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 2500000
namespace Wide.Priced
open RecursionFast Finset Lvm.Nb Lvm.X
attribute [local irreducible] entryK storeM

theorem lookupWF : WF lookup9 := by
  simp +decide [lookup9, WF, rBit, rBs, rTa, fAl, fG]

theorem lookupLow : LoK lookup9 := by
  simp +decide [lookup9, LoK, rBit, rBs, rTa, fAl, fG]

theorem lookup_step (I : Array Word) (s : St) (hM : Inv s.M) {base ta : ℕ}
    (hb : base < 2^64) (hta : regs ≤ ta) (ht : ta + 512 < 2^64)
    (hBs : rd s.M rBs = toWord base) (hTa : rd s.M rTa = toWord ta)
    (hI : rd s.M uI = toWord 9) (hT : rd s.M uT2 = toWord 512) :
    rdK (semXIR I lookup9 s).M fAl = rdK s.M fAl + rdK s.M (ta + base % 512) ∧
    rd (semXIR I lookup9 s).M rBs = toWord (base / 512) ∧
    rd (semXIR I lookup9 s).M rTa = toWord (ta + 512) := by
  have hs := hM.1
  simp only [regs] at hs hta
  let addressBlock : XIR := .blk [.op .remu rBit rBs uT2, .op .add rBit rTa rBit]
  have hw : WF addressBlock := by simp +decide [addressBlock, WF, Prim.dst, rBit]
  have hM1 := inv_sem I hw hM
  have hH1 := hframe I addressBlock s (by simp +decide [addressBlock, Lo])
  have hreg : ∀ r, r < regs → r ≠ rBit → rd (semXIR I addressBlock s).M r = rd s.M r := by
    intro r hr hne
    exact frame I _ _ hw hM _ hr (by simp [addressBlock, Writes, Prim.dst, Ne.symm hne])
  have adr : rd (semXIR I addressBlock s).M rBit = toWord (ta + base % 512) := by
    simp only [addressBlock, semXIR, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | (simp only [size_set, rBit]; omega)) only [rd_set_self, rd_set_ne]
    rw [hBs, hTa, hT, remu_toWord hb (by decide), add_toWord]
  unfold lookup9
  rw [semXIR_seq]
  unfold addressBlock at *
  generalize semXIR I (.blk [.op .remu rBit rBs uT2, .op .add rBit rTa rBit]) s = s1 at hM1 hH1 hreg adr
  obtain ⟨l1,l2,hM2⟩ := load_sem I s1 hM1 (d := fG) (p := rBit) (x := ta + base % 512)
    (by decide) (by decide) adr (by omega)
  rw [semXIR_seq]
  generalize semXIR I (.load fG rBit) s1 = s2 at l1 l2 hM2
  have hs2 := hM2.1
  simp only [regs] at hs2
  have g2 : wK (rd s2.M fG) = rdK s.M (ta + base % 512) :=
    rdK_eq (l1.trans (hH1 _ (by simp only [regs]; omega)))
  have k2 : rd s2.M fAl = rd s.M fAl := (l2 _ (by decide)).trans (hreg _ (by decide) (by decide))
  have k3 : rd s2.M rBs = toWord base := (l2 _ (by decide)).trans ((hreg _ (by decide) (by decide)).trans hBs)
  have k4 : rd s2.M rTa = toWord ta := (l2 _ (by decide)).trans ((hreg _ (by decide) (by decide)).trans hTa)
  have k5 : rd s2.M uI = toWord 9 := (l2 _ (by decide)).trans ((hreg _ (by decide) (by decide)).trans hI)
  have k6 : rd s2.M uT2 = toWord 512 := (l2 _ (by decide)).trans ((hreg _ (by decide) (by decide)).trans hT)
  simp only [semXIR, runPrims, List.foldl, Prim.run, rdK]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp (disch := first | decide | (simp only [size_set, fAl, rTa, rBs]; clear * - hs2; omega)) only [rd_set_self, rd_set_ne]
  · rw [k2, eval_xor, wK_xor, g2]; rfl
  · rw [k3, k5, shr_toWord hb (by decide)]; rfl
  · rw [k4, k6, add_toWord]
end Wide.Priced
