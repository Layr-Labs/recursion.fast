import Lvm6XDescTr
import Subfield32Frame
import Subfield32Desc
import Subfield32XDesc
import Subfield32XDescDec
set_option autoImplicit false
set_option maxRecDepth 8000
set_option autoImplicit false

namespace Lvm6.Subfield32.X
open Lvm6.X

open Lvm6.FocusWire (fillIRBC fillTabBC)
open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir

attribute [local irreducible] entryK storeM

def ChainW (M : Mem) (h : ℕ) (hh : h ≤ 64) : (m j : ℕ) → (bf : ℕ → ℕ) → List (E2 × E2) →
    Wd E2 (2 ^ h) (m + j) → Prop
  | m, 0, bf, _, W => HoldsW M (bf 0) h m W
  | m, j + 1, bf, ch, W => HoldsW M (bf 0) h (m + j + 1) W ∧
      Lvm6.Subfield32.X.ChainW M h hh m j (fun k ↦ bf (k + 1)) ch.tail (foldQ (Lvm6.Subfield32.Deployed.domE h hh) (ch.headD (0, 0)).1 (ch.headD (0, 0)).2 W)

theorem foldsIR_sem (I : Array Word) {h : ℕ} (hh : h ≤ 64) (m : ℕ) :
    ∀ (j : ℕ) (bf ch : ℕ → ℕ) (l : List (E2 × E2)) (W : Wd E2 (2 ^ h) (m + j)) (s : St), Inv s.M →
      m + j < 64 →
      (∀ k ≤ j, regs ≤ bf k ∧ bf k + bsz h m j k < 2 ^ 64 ∧ bf k + bsz h m j k ≤ s.M.size) →
      (∀ k < j, regs ≤ ch k ∧ ch k + 4 < 2 ^ 64) →
      (∀ k ≤ j, ∀ k' ≤ j, k ≠ k' → bf k + bsz h m j k ≤ bf k' ∨ bf k' + bsz h m j k' ≤ bf k) →
      (∀ k < j, ∀ k', 1 ≤ k' → k' ≤ j → ch k + 4 ≤ bf k' ∨ bf k' + bsz h m j k' ≤ ch k) →
      HoldsW s.M (bf 0) h (m + j) W →
      (∀ k < j, rdE2 s.M (ch k) = (l.getD k (0, 0)).1 ∧ rdE2 s.M (ch k + 2) = (l.getD k (0, 0)).2) →
      Lvm6.Subfield32.X.ChainW (semXIR I (Lvm6.Subfield32.Desc.foldsIR h m j bf ch) s).M h hh m j bf l W ∧ Inv (semXIR I (Lvm6.Subfield32.Desc.foldsIR h m j bf ch) s).M ∧
        (semXIR I (Lvm6.Subfield32.Desc.foldsIR h m j bf ch) s).o = s.o ∧
        (semXIR I (Lvm6.Subfield32.Desc.foldsIR h m j bf ch) s).M.size = s.M.size ∧
        ∀ x, regs ≤ x → (∀ k, 1 ≤ k → k ≤ j → x < bf k ∨ bf k + bsz h m j k ≤ x) →
          rd (semXIR I (Lvm6.Subfield32.Desc.foldsIR h m j bf ch) s).M x = rd s.M x
  | 0, bf, ch, l, W, s, hM, _, _, _, _, _, hW, _ => ⟨hW, hM, rfl, rfl, fun _ _ _ ↦ rfl⟩
  | j + 1, bf, ch, l, W, s, hM, hm, hB, hC, hD, hDC, hW, hch => by
    have hs := hM.1
    simp only [regs] at hs
    obtain ⟨b0, b0', b0s⟩ := hB 0 (by omega)
    obtain ⟨b1, b1', b1s⟩ := hB 1 (by omega)
    rw [bsz_zero] at b0' b0s
    rw [bsz_one] at b1' b1s
    obtain ⟨c0, c0'⟩ := hC 0 (by omega)
    have d01 := hD 0 (by omega) 1 (by omega) (by omega)
    rw [bsz_zero, bsz_one] at d01
    have dc := hDC 0 (by omega) 1 le_rfl (by omega)
    rw [bsz_one] at dc
    obtain ⟨hα, hβ⟩ := hch 0 (by omega)
    rw [← headD_eq_getD] at hα hβ
    
    have H1 := Lvm6.Subfield32.Fold.foldIR_holds I s hM hh (m := m + j) (by omega) b0 (by omega) c0 c0' b1 b1' b1s (by omega) dc hW hα hβ
    obtain ⟨-, f2, f3, f4⟩ := Lvm6.Subfield32.Fold.foldIR_sem I s hM (h := h) (m := m + j) (inB := bf 0) (outB := bf 1) (chA := ch 0)
      (by omega) b0 (by omega) c0 c0' b1 b1' b1s (by omega) dc
    have z1 := size_sem I (Lvm6.Subfield32.Fold.foldIR h (m + j) (bf 0) (bf 1) (ch 0)) s
    simp only [Lvm6.Subfield32.Desc.foldsIR, semXIR_seq]
    generalize semXIR I (Lvm6.Subfield32.Fold.foldIR h (m + j) (bf 0) (bf 1) (ch 0)) s = s1 at H1 f2 f3 f4 z1
    
    obtain ⟨g1, g2, g3, g4, g5⟩ := Lvm6.Subfield32.X.foldsIR_sem I hh m j (fun k ↦ bf (k + 1)) (fun k ↦ ch (k + 1)) l.tail _ s1 f3
      (by omega)
      (fun k hk ↦ by
        obtain ⟨x1, x2, x3⟩ := hB (k + 1) (by omega)
        rw [bsz_succ] at x2 x3
        exact ⟨x1, x2, by rw [z1]; exact x3⟩)
      (fun k hk ↦ hC (k + 1) (by omega))
      (fun k hk k' hk' hne ↦ by
        have := hD (k + 1) (by omega) (k' + 1) (by omega) (by omega)
        rwa [bsz_succ, bsz_succ] at this)
      (fun k hk k' hk1 hk' ↦ by
        have := hDC (k + 1) (by omega) (k' + 1) (by omega) (by omega)
        rwa [bsz_succ] at this)
      H1
      (fun k hk ↦ by
        obtain ⟨e1, e2⟩ := hch (k + 1) (by omega)
        have hd := hDC (k + 1) (by omega) 1 le_rfl (by omega)
        rw [bsz_one] at hd
        obtain ⟨x1, -⟩ := hC (k + 1) (by omega)
        simp only [regs] at x1
        rw [getD_tail']
        refine ⟨(rdE2_of_frame (f2 _ (by simp only [regs]; omega) (by omega))
          (f2 _ (by simp only [regs]; omega) (by omega))).trans e1,
          (rdE2_of_frame (f2 _ (by simp only [regs]; omega) (by omega))
          (f2 _ (by simp only [regs]; omega) (by omega))).trans e2⟩)
    have hfr : ∀ x, regs ≤ x → (∀ k, 1 ≤ k → k ≤ j + 1 → x < bf k ∨ bf k + bsz h m (j + 1) k ≤ x) →
        rd (semXIR I (Lvm6.Subfield32.Desc.foldsIR h m j (fun k ↦ bf (k + 1)) (fun k ↦ ch (k + 1))) s1).M x = rd s.M x := by
      intro x hx hk
      rw [g5 x hx (fun k h1 h2 ↦ by have := hk (k + 1) (by omega) (by omega); rwa [bsz_succ] at this)]
      have := hk 1 le_rfl (by omega)
      rw [bsz_one] at this
      exact f2 x hx this
    have e2 : 2 ^ (h + (m + (j + 1))) = 2 * 2 ^ (h + (m + j)) := by
      rw [show h + (m + (j + 1)) = h + (m + j) + 1 by omega, pow_succ]; ring
    have hc : Lvm6.Subfield32.X.ChainW (semXIR I (Lvm6.Subfield32.Desc.foldsIR h m j (fun k ↦ bf (k + 1)) (fun k ↦ ch (k + 1))) s1).M h hh m (j + 1) bf l
        W := by
      rw [Lvm6.Subfield32.X.ChainW]
      refine ⟨hW.of_frame fun x h1 h2 ↦ hfr x (by simp only [regs] at b0 ⊢; omega) fun k hk1 hk2 ↦ ?_, g1⟩
      have := hD 0 (by omega) k (by omega) (by omega)
      rw [bsz_zero] at this
      rw [e2] at h2
      omega
    exact ⟨hc, g2, g3.trans f4, g4.trans (by rw [z1]), hfr⟩



 def tA : ℕ := 236
 def tV : ℕ := 237

theorem trIR_sem (I : Array Word) {h : ℕ} (hh : h ≤ 64) {m j : ℕ} {bf ch : ℕ → ℕ} {tb tS : ℕ}
    (l : List (E2 × E2)) (W : Wd E2 (2 ^ h) (m + j)) (s : St) (hM : Inv s.M) (hm : m + j < 64)
    (hB : ∀ k ≤ j, regs ≤ bf k ∧ bf k + bsz h m j k < 2 ^ 64 ∧ bf k + bsz h m j k ≤ s.M.size)
    (hC : ∀ k < j, regs ≤ ch k ∧ ch k + 4 < 2 ^ 64)
    (hD : ∀ k ≤ j, ∀ k' ≤ j, k ≠ k' → bf k + bsz h m j k ≤ bf k' ∨ bf k' + bsz h m j k' ≤ bf k)
    (hDC : ∀ k < j, ∀ k', 1 ≤ k' → k' ≤ j → ch k + 4 ≤ bf k' ∨ bf k' + bsz h m j k' ≤ ch k)
    (htb : regs ≤ tb) (htS : regs ≤ tS) (hd : tb + 2 * j ≤ tS ∨ tS + 2 * j ≤ tb) (h64 : tb + 2 * j < 2 ^ 64)
    (h64' : tS + 2 * j < 2 ^ 64) (hs1 : tb + 2 * j ≤ s.M.size) (hs2 : tS + 2 * j ≤ s.M.size)
    (hDT : ∀ k ≤ j, (tb + 2 * j ≤ bf k ∨ bf k + bsz h m j k ≤ tb) ∧
      (tS + 2 * j ≤ bf k ∨ bf k + bsz h m j k ≤ tS))
    (hW : HoldsW s.M (bf 0) h (m + j) W)
    (hch : ∀ k < j, rdE2 s.M (ch k) = (l.getD k (0, 0)).1 ∧ rdE2 s.M (ch k + 2) = (l.getD k (0, 0)).2) :
    let s' := semXIR I (Lvm6.Subfield32.Desc.trIR h m j bf ch tb tS) s
    Lvm6.Subfield32.X.ChainW s'.M h hh m j bf l W ∧ TabW s'.M j m tb tS bf j ∧ Inv s'.M ∧ s'.o = s.o ∧ s'.M.size = s.M.size ∧
      ∀ x, regs ≤ x → (∀ k, 1 ≤ k → k ≤ j → x < bf k ∨ bf k + bsz h m j k ≤ x) →
        (x < tb ∨ tb + 2 * j ≤ x) → (x < tS ∨ tS + 2 * j ≤ x) → rd s'.M x = rd s.M x := by
  intro s'
  obtain ⟨a1, a2, a3, a4, a5⟩ := Lvm6.Subfield32.X.foldsIR_sem I hh m j bf ch l W s hM hm hB hC hD hDC hW hch
  simp only [s', Lvm6.Subfield32.Desc.trIR, semXIR_seq]
  generalize semXIR I (Lvm6.Subfield32.Desc.foldsIR h m j bf ch) s = s1 at a1 a2 a3 a4 a5
  obtain ⟨b1, b2, b3, b4, b5⟩ := tabsIR_sem I (m := m) (bf := bf) htb htS hd h64 h64' j le_rfl s1 a2
    (by rw [a4]; exact hs1) (by rw [a4]; exact hs2)
  refine ⟨?_, b1, b2, b4.trans a3, b3.trans a4, fun x hx hk h1 h2 ↦ by rw [b5 x hx h1 h2, a5 x hx hk]⟩
  
  have keep : ∀ (j' : ℕ) (bf' : ℕ → ℕ) (l' : List (E2 × E2)) (W' : Wd E2 (2 ^ h) (m + j')),
      (∀ k ≤ j', ∀ x, bf' k ≤ x → x < bf' k + bsz h m j' k →
        rd (semXIR I (tabsIR j m tb tS bf j) s1).M x = rd s1.M x) →
      Lvm6.Subfield32.X.ChainW s1.M h hh m j' bf' l' W' → Lvm6.Subfield32.X.ChainW (semXIR I (tabsIR j m tb tS bf j) s1).M h hh m j' bf' l' W' := by
    intro j'
    induction j' with
    | zero =>
      intro bf' l' W' hk hc
      rw [Lvm6.Subfield32.X.ChainW] at hc ⊢
      exact HoldsW.of_frame hc fun x h1 h2 ↦ hk 0 le_rfl x h1 (by simpa [bsz] using h2)
    | succ j' ih =>
      intro bf' l' W' hk hc
      rw [Lvm6.Subfield32.X.ChainW] at hc ⊢
      refine ⟨HoldsW.of_frame hc.1 fun x h1 h2 ↦ hk 0 (by omega) x h1 ?_, ih _ _ _ (fun k hk' x h1 h2 ↦
        hk (k + 1) (by omega) x h1 (by rwa [bsz_succ])) hc.2⟩
      rw [bsz_zero]; rw [show h + (m + j' + 1) = h + (m + j') + 1 by omega, pow_succ] at h2; omega
  refine keep j bf l W (fun k hk x h1 h2 ↦ b5 x ?_ ?_ ?_) a1
  · have := (hB k hk).1; simp only [regs] at this ⊢; omega
  · have := (hDT k hk).1; omega
  · have := (hDT k hk).2; omega

end Lvm6.Subfield32.X
