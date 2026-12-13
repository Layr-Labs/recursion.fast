import Descend26
import Ladder26
import Full26
import Subfield32GlueFXBInd
set_option autoImplicit false
set_option maxRecDepth 65000
set_option maxHeartbeats 4600000
namespace Wide.Priced
open Lvm6.XGB

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner

open LeanVM.Protocol.Compile (Ev)

open Lvm6.X hiding dD rndD kapD

theorem glueWide (I : Array Word) (F : FrontA) (hF : Lvm6.XGB.CellsOK F) {i : ℕ} (hi : i < 2) (s : St) (hM : Inv s.M)
    (hsz : 2 ^ 35 ≤ s.M.size) {Tc' : CT E2 (rndD (i + 1))} {hv : List E2}
    (hsrc : ColsRepN (2 ^ kapD (i + 1) - 1 + rndD (i + 1)) (2 * 2 ^ rndD (i + 1))
      (fun q x ↦ rdK s.M (cols (i + 1) + stride (i + 1) * q + x)) Tc')
    (hhi : SclOK s.M (F.hi i) (rndD i) hv) :
    ColsRep (dD i) (fun q x ↦ rdK (semXIR I (glueIR (kapD (i + 1)) (rndD (i + 1)) (rndD i) (cols (i + 1)) (stride (i + 1))
        (F.hi i) (cols i) (stride i)) s).M (cols i + stride i * q + x)) (candC (kapD i) Tc' hv) ∧
      (∀ x, regs ≤ x → (x < cols i ∨ cols i + 2 * stride i ≤ x) →
        rd (semXIR I (glueIR (kapD (i + 1)) (rndD (i + 1)) (rndD i) (cols (i + 1)) (stride (i + 1)) (F.hi i) (cols i)
          (stride i)) s).M x = rd s.M x) ∧
      Inv (semXIR I (glueIR (kapD (i + 1)) (rndD (i + 1)) (rndD i) (cols (i + 1)) (stride (i + 1)) (F.hi i) (cols i)
        (stride i)) s).M ∧
      (semXIR I (glueIR (kapD (i + 1)) (rndD (i + 1)) (rndD i) (cols (i + 1)) (stride (i + 1)) (F.hi i) (cols i)
        (stride i)) s).o = s.o := by
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8⟩ := glueLayWide hi
  have hw0 : Lvm6.XGB.wB6 0 = 134217728 := rfl
  have e32 : (2 : ℕ) ^ 35 = 34359738368 := by norm_num
  have e64 : (2 : ℕ) ^ 64 = 18446744073709551616 := by norm_num
  have hcw : Lvm6.XGB.wB6 0 ≤ cols i := by interval_cases i <;> decide +kernel
  obtain ⟨hA1, hA2⟩ := hF.2.1 i hi
  obtain ⟨a1, a2, a3, a4⟩ := glueIR_cols I s hM (κ' := kapD (i + 1)) (ℓ' := rndD (i + 1)) (ℓ := rndD i)
    (colB' := cols (i + 1)) (str' := stride (i + 1)) (hA := F.hi i) (colB := cols i) (str := stride i)
    g1 g2 hA1 g3 g4 g5 g6 (by omega) (by omega) g8 (Or.inr (by omega)) (Tc := Tc') (hi := hv)
    (fun u i' y hy ↦ hsrc u i' (by have := bitsToNat_lt u; have := i'.isLt; omega) y
      (by have := Nat.one_le_two_pow (n := kapD (i + 1)); omega)) hhi
  refine ⟨fun u i' x hx ↦ ?_, a2, a3, a4⟩
  have hx' : x < 2 ^ (rndD (i + 1) + kapD (i + 1)) + rndD i := by
    have := Nat.one_le_two_pow (n := kapD i)
    simp only [dD] at hx; rw [g0] at hx this; omega
  rw [g0]
  exact a1 u i' x hx'

theorem lvRunD (I : Array Word) (F : FrontA) (hF : Lvm6.XGB.CellsOK F) {i : ℕ} (h1 : 1 ≤ i) (h3 : i < 3) (L : LevelX)
    (hL : L = ⟨L.tr, groupsAt i, scratch i, cols i, stride i⟩) {h : ℕ} (hh : ht i = h) (hh64 : h ≤ 64)
    (s s1 : St) (hsz : 2 ^ 35 ≤ s.M.size) (G : XIR)
    (htrE : L.tr = .seq G (Lvm6.Subfield32.Desc.trIR (ht i) 0 (Lvm6.XGB.rndD i) (buff i) (F.ch i) (tabA i) (statA i))) (hs1e : semXIR I G s = s1)
    (hG1 : Inv s1.M) (hG2 : s1.o = s.o) {Tc : Lvm6.Subfield32.X.CT E2 0}
    (hG3 : ColsRep (Lvm6.XGB.dD i) (fun q x ↦ rdK s1.M (cols i + stride i * q + x)) Tc)
    (hG4 : ∀ x, regs ≤ x → (x < cols i ∨ cols i + 2 * stride i ≤ x) → rd s1.M x = rd s.M x)
    {rs : List (Rnd E2)} {Q : Wd E2 (2 ^ h) (0 + Lvm6.XGB.rndD i)}
    (hW : HoldsW s.M (Wide.Front.wBBwide i) h (0 + Lvm6.XGB.rndD i) Q) (hch : Lvm6.XGB.ChOK s.M (F.ch i) (Lvm6.XGB.rndD i) rs) :
    LvRun I i L s h (Lvm6.XGB.dD i) (tabA i) (statA i) 0 (Lvm6.XGB.rndD i) (Lvm6.XGB.ncD i) (2 * 2 ^ Lvm6.XGB.rndD i) bound (Lvm6.Subfield32.Deployed.domE h hh64) rs Q Tc := by
  subst hh
  have htr : semXIR I L.tr s = semXIR I (Lvm6.Subfield32.Desc.trIR (ht i) 0 (Lvm6.XGB.rndD i) (buff i) (F.ch i) (tabA i) (statA i)) s1 := by
    rw [htrE, semXIR_seq, hs1e]
  obtain ⟨tr, gs, B, colB, str⟩ := L
  cases hL
  have hw0 : Lvm6.XGB.wB6 0 = 134217728 := rfl
  have hreg : regs = 256 := rfl
  have hb18 : bound = 4034920448 := rfl
  have e32 : (2 : ℕ) ^ 35 = 34359738368 := by norm_num
  have e64 : (2 : ℕ) ^ 64 = 18446744073709551616 := by norm_num
  obtain ⟨n2, n3, -, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17⟩ := num h1 h3
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, -, -, -⟩ := layoutWide h3
  have hs1 : s1.M.size = s.M.size := by
    have := congrArg (fun t : St ↦ t.M.size) htr
    simp only [size_sem] at this
    exact this.symm
  have hcF : ∀ k < Lvm6.XGB.rndD i, regs ≤ F.ch i k ∧ F.ch i k + 4 ≤ Lvm6.XGB.wB6 0 := fun k hk ↦ hF.1 i h3 k hk
  have hW1 : HoldsW s1.M (buff i 0) (ht i) (0 + Lvm6.XGB.rndD i) Q := by
    rw [n14]
    exact hW.of_frame fun x hx1 hx2 ↦ hG4 x (by omega) (Or.inl (by omega))
  have hch1 : ∀ k < Lvm6.XGB.rndD i, rdE2 s1.M (F.ch i k) = ((rs.map fun r ↦ (r.α, r.β)).getD k (0, 0)).1 ∧
      rdE2 s1.M (F.ch i k + 2) = ((rs.map fun r ↦ (r.α, r.β)).getD k (0, 0)).2 := fun k hk ↦ by
    obtain ⟨c1, c2⟩ := hcF k hk
    rw [rdE2_of_frame (hG4 _ c1 (Or.inl (by omega))) (hG4 _ (by omega) (Or.inl (by omega))),
      rdE2_of_frame (hG4 _ (by omega) (Or.inl (by omega))) (hG4 _ (by omega) (Or.inl (by omega)))]
    exact hch k hk
  obtain ⟨t1, t2, t3, t4, -, t6⟩ := Lvm6.Subfield32.X.trIR_sem I hh64 (m := 0) (j := Lvm6.XGB.rndD i) (bf := buff i) (ch := F.ch i)
    (tb := tabA i) (tS := statA i) (rs.map fun r ↦ (r.α, r.β)) Q s1 hG1 (by omega)
    (fun k hk ↦ ⟨(n5 k hk).1, by have := (n5 k hk).2.1; omega, by have := (n5 k hk).2.1; omega⟩)
    (fun k hk ↦ ⟨(hcF k hk).1, by have := (hcF k hk).2; omega⟩) n6
    (fun k hk k' hk1 hk2 ↦ Or.inl (le_trans (hcF k hk).2 (n5 k' hk2).2.2)) l8 l9 (Or.inl n10) (by omega)
    (by omega) (by omega) (by omega) n8 hW1 hch1
  rw [← htr] at t1 t2 t3 t4 t6
  have hM0 : 2 ^ 35 ≤ (semXIR I tr s).M.size := by rw [size_sem]; exact hsz
  refine lvRun_post I i ⟨tr, groupsAt i, scratch i, cols i, stride i⟩ s s1 rfl hh64
    (fun x ↦ (∀ k, 1 ≤ k → k ≤ Lvm6.XGB.rndD i → x < buff i k ∨ buff i k + bsz (ht i) 0 (Lvm6.XGB.rndD i) k ≤ x) ∧
      (x < tabA i ∨ tabA i + 2 * Lvm6.XGB.rndD i ≤ x) ∧ (x < statA i ∨ statA i + 2 * Lvm6.XGB.rndD i ≤ x))
    hG2 hG3 (fun x hx hlx ↦ hG4 x hx (Or.inl (by have := n9; omega))) t1 t2 t3 t4
    (fun x hx ho ↦ t6 x hx ho.1 ho.2.1 ho.2.2)
    (fun x (hx1 : cols i ≤ x) _ ↦ ⟨fun k k1 k2 ↦ Or.inr (by have := (n7 k k2 k1).2; omega), Or.inr (by omega),
      Or.inr (by omega)⟩) (show regs ≤ cols i by omega)
    (fun x hx ↦ ⟨fun k k1 k2 ↦ Or.inl (by have := (n7 k k2 k1).1; omega), Or.inl (by omega), Or.inl (by omega)⟩)
    (fun k hk ↦ by have := (n5 k hk).2.1; omega) n17 l1 l4 l2 l3 l5 (small i h3) l6 l7 l8 l9 n12
    (fun hL' ↦ grpsOK h1 h3 _ hM0 t2 hL') n2 n3

theorem lvRun_size (I : Array Word) (Lv : ℕ → LevelX) (s₀ : St) : ∀ j, (lvRun I Lv s₀ j).M.size = s₀.M.size
  | 0 => rfl
  | j + 1 => by simp only [lvRun, size_sem]; exact lvRun_size I Lv s₀ j

theorem glueRun (I : Array Word) (F : FrontA) (hF : Lvm6.XGB.CellsOK F) {i : ℕ} (h1 : 1 ≤ i) (hi : i < 2) {h : ℕ}
    (hh : ht i = h) (hh64 : h ≤ 64) (s₀ s : St) (hA : Agree s₀ s bound) (hI : Inv s.M) (hsz : 2 ^ 35 ≤ s.M.size)
    {Tc' : Lvm6.Subfield32.X.CT E2 (Lvm6.XGB.rndD (i + 1))} (hsrc : ColsRepN (2 ^ Lvm6.XGB.kapD (i + 1) - 1 + Lvm6.XGB.rndD (i + 1)) (2 * 2 ^ Lvm6.XGB.rndD (i + 1))
      (fun q x ↦ rdK s.M (cols (i + 1) + stride (i + 1) * q + x)) Tc')
    {hv : List E2} (hhi : SclOK s₀.M (F.hi i) (Lvm6.XGB.rndD i) hv) {rs : List (Rnd E2)} {Q : Wd E2 (2 ^ h) (0 + Lvm6.XGB.rndD i)}
    (hW : HoldsW s₀.M (Wide.Front.wBBwide i) h (0 + Lvm6.XGB.rndD i) Q) (hch : Lvm6.XGB.ChOK s₀.M (F.ch i) (Lvm6.XGB.rndD i) rs)
    (hL : wideLv F i = ⟨(wideLv F i).tr, groupsAt i, scratch i, cols i, stride i⟩)
    (htrE : (wideLv F i).tr = .seq (glueIR (Lvm6.XGB.kapD (i + 1)) (Lvm6.XGB.rndD (i + 1)) (Lvm6.XGB.rndD i) (cols (i + 1)) (stride (i + 1)) (F.hi i)
      (cols i) (stride i)) (Lvm6.Subfield32.Desc.trIR (ht i) 0 (Lvm6.XGB.rndD i) (buff i) (F.ch i) (tabA i) (statA i))) :
    LvRun I i (wideLv F i) s h (Lvm6.XGB.dD i) (tabA i) (statA i) 0 (Lvm6.XGB.rndD i) (Lvm6.XGB.ncD i) (2 * 2 ^ Lvm6.XGB.rndD i) bound (Lvm6.Subfield32.Deployed.domE h hh64) rs Q
      (candC (Lvm6.XGB.kapD i) Tc' hv) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, n15, n16, -⟩ := num h1 (by omega)
  have hw0 : Lvm6.XGB.wB6 0 = 134217728 := rfl
  have hreg : regs = 256 := rfl
  have hb18 : bound = 4034920448 := rfl
  have hhi' : SclOK s.M (F.hi i) (Lvm6.XGB.rndD i) hv := by
    have := hF.2.1 i hi
    exact hhi.agree hA this.1 (by omega)
  obtain ⟨g1, g2, g3, g4⟩ := glueWide I F hF hi s hI hsz hsrc hhi'
  subst hh
  exact lvRunD I F hF h1 (by omega) (wideLv F i) hL rfl hh64 s _ hsz _ htrE rfl g3 g4 g1 g2
    (hW.of_frame fun x hx1 hx2 ↦ hA x (by omega) (by omega))
    (hch.agree hA fun k hk ↦ by have := hF.1 i (by omega) k hk; omega)

end Wide.Priced
