import Lvm6XInd
import Subfield32Frame
import Subfield32Desc
import Subfield32XDesc
import Subfield32XDescDec
import Subfield32GlueXDescLv
import Subfield32GlueXDescTr
import Subfield32GlueXDescBack
import Lvm6XDescGood

/-! Merged from module `Subfield32GlueXDescGood` (formerly its own file; content unchanged). -/
section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option autoImplicit false

namespace Lvm6.Subfield32.X
open Lvm6.X

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir

theorem encN_pad (f : ℕ → BF64) {k n : ℕ} (hk : k ≤ n) (hf : ∀ x, k ≤ x → f x = 0) (j : ℕ) :
    encN Lvm6.Subfield32.point (fun x : Fin n ↦ f x) j = encN Lvm6.Subfield32.point (fun x : Fin k ↦ f x) j := by
  simp only [encN]
  rw [Fin.sum_univ_eq_sum_range (fun x ↦ f x * algebraMap BF64 BF64 ((novelX Lvm6.Subfield32.point x).eval (Lvm6.Subfield32.point j))) n,
    Fin.sum_univ_eq_sum_range (fun x ↦ f x * algebraMap BF64 BF64 ((novelX Lvm6.Subfield32.point x).eval (Lvm6.Subfield32.point j))) k,
    ← Finset.sum_range_add_sum_Ico _ hk,
    Finset.sum_eq_zero (s := Ico k n) (fun x hx ↦ by rw [hf x (Finset.mem_Ico.1 hx).1, zero_mul]), add_zero]

end Lvm6.Subfield32.X
end
/-! End of merged module `Subfield32GlueXDescGood`. -/

set_option autoImplicit false
set_option maxRecDepth 8000
set_option autoImplicit false

namespace Lvm6.Subfield32.X
open Lvm6.X

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner

theorem fd1_congr {N ℓ : ℕ} {S : List ℕ} {y y' : ℕ → BF64} (h : ∀ j ∈ S, y j = y' j) (x : ℕ) :
    Lvm6.Subfield32.FD.fd1 N ℓ S y x = Lvm6.Subfield32.FD.fd1 N ℓ S y' x := by
  have h0 : Lvm6.Subfield32.FD.syn0 N ℓ S y = Lvm6.Subfield32.FD.syn0 N ℓ S y' := by
    unfold Lvm6.Subfield32.FD.syn0; exact congrArg List.sum (List.map_congr_left fun j hj ↦ by rw [h j hj])
  have h1 : Lvm6.Subfield32.FD.syn1 N ℓ S y = Lvm6.Subfield32.FD.syn1 N ℓ S y' := by
    unfold Lvm6.Subfield32.FD.syn1; exact congrArg List.sum (List.map_congr_left fun j hj ↦ by rw [h j hj])
  have hc : ∀ j, Lvm6.Subfield32.FD.corrAt N ℓ S y j ↔ Lvm6.Subfield32.FD.corrAt N ℓ S y' j := fun j ↦ by
    simp only [Lvm6.Subfield32.FD.corrAt, Lvm6.Subfield32.FD.errIdx, h0, h1]
  have hg : Lvm6.Subfield32.FD.gIn N ℓ S y = Lvm6.Subfield32.FD.gIn N ℓ S y' := by
    funext j
    have e1 : (if j ∈ S then y j * Lvm6.Subfield32.FD.lam N S ℓ j else 0) = (if j ∈ S then y' j * Lvm6.Subfield32.FD.lam N S ℓ j else 0) := by
      by_cases hj : j ∈ S
      · rw [if_pos hj, if_pos hj, h j hj]
      · rw [if_neg hj, if_neg hj]
    have e2 : (if Lvm6.Subfield32.FD.corrAt N ℓ S y j then Lvm6.Subfield32.FD.syn0 N ℓ S y else 0) =
        (if Lvm6.Subfield32.FD.corrAt N ℓ S y' j then Lvm6.Subfield32.FD.syn0 N ℓ S y' else 0) := by
      by_cases hk : Lvm6.Subfield32.FD.corrAt N ℓ S y j
      · rw [if_pos hk, if_pos ((hc j).1 hk), h0]
      · rw [if_neg hk, if_neg (mt (hc j).2 hk)]
    unfold Lvm6.Subfield32.FD.gIn
    rw [e1, e2]
  unfold Lvm6.Subfield32.FD.fd1 Lvm6.Subfield32.FD.fCos Lvm6.Subfield32.FD.gEval
  rw [hg]

theorem coord_fd1F {N ℓ : ℕ} (S : List ℕ) (v : ℕ → E2) (x : ℕ) (i : Fin 2) :
    basisE2.coord i (Lvm6.Subfield32.X.fd1F basisE2 N ℓ S v x) = Lvm6.Subfield32.FD.fd1 N ℓ S (fun j ↦ basisE2.coord i (v j)) x := by
  rw [Lvm6.Subfield32.X.fd1F, Module.Basis.coord_apply]
  exact congrFun (basisE2.repr_sum_self _) i

theorem fwdRun_cols {N ℓ d : ℕ} (hN : ℓ ≤ N) (hN64 : N ≤ 64) (hd : d + 1 ≤ 2 ^ ℓ) (f : ℕ → BF64) {j : ℕ}
    (hj : j < 2 ^ ℓ) :
    fwdRun Lvm6.Subfield32.point N ℓ (fun x ↦ if x < d + 1 then f x else 0) j = encN Lvm6.Subfield32.point (fun x : Fin (d + 1) ↦ f x) j := by
  let g : ℕ → BF64 := fun x ↦ if x < d + 1 then f x else 0
  have e1 : fwdRun Lvm6.Subfield32.point N ℓ g j = encN Lvm6.Subfield32.point (fun x : Fin (2 ^ ℓ) ↦ g x) j := by
    refine fwdRun_enc Lvm6.Subfield32.point_xor (Lvm6.Subfield32.point_injOn_N hN64) le_rfl hN (fun x : Fin (2 ^ ℓ) ↦ g x) g (fun x ↦ ?_) hj
    by_cases h : x < 2 ^ ℓ
    · rw [dif_pos h]
    · rw [dif_neg h]; exact if_neg (by omega)
  show fwdRun Lvm6.Subfield32.point N ℓ g j = _
  rw [e1, Lvm6.Subfield32.X.encN_pad g hd (fun x hx ↦ if_neg (by omega))]
  exact congrArg (fun c : Fin (d + 1) → BF64 ↦ encN Lvm6.Subfield32.point c j) (funext fun x ↦ if_pos x.2)

open Classical in

theorem sbList_eq_agreeS {M₀ : Mem} {N ℓ d tS r m buf : ℕ} {W : Wd E2 (2 ^ ℓ) m} {Tc : Lvm6.Subfield32.X.CT E2 m}
    {C : ℕ → ℕ → BF64} (hN : ℓ ≤ N) (hN64 : N ≤ 64) (hd : d + 1 ≤ 2 ^ ℓ)
    (hW : HoldsW M₀ buf ℓ m W) (hb : tbBase M₀ tS r = buf) (ho : tbOcc M₀ tS r = 2 * 2 ^ m)
    (hC : ColsRep d C Tc) :
    Lvm6.Subfield32.X.sbList M₀ N ℓ d tS r C = Lvm6.Subfield32.X.agreeS ℓ (d + 1) (Lvm6.Subfield32.X.goodAt d Tc W) := by
  rw [Lvm6.Subfield32.X.sbList, Lvm6.Subfield32.X.agreeS]
  refine congrArg (List.take (d + 3)) (List.filter_congr fun j hj ↦ decide_eq_decide.2 ?_)
  have hj : j < 2 ^ ℓ := List.mem_range.1 hj
  have hE : ∀ (u : Fin m → Bool) (i : Fin 2),
      fwdRun Lvm6.Subfield32.point N ℓ (fun x ↦ if x < d + 1 then C (2 * bitsToNat u + i) x else 0) j =
        basisE2.coord i (encN Lvm6.Subfield32.point (fun x : Fin (d + 1) ↦ Tc u x) j) := fun u i ↦ by
    rw [Lvm6.Subfield32.X.fwdRun_cols hN hN64 hd _ hj, Lvm6.Subfield32.X.encN_coord basisE2]
    exact congrArg (fun c : Fin (d + 1) → BF64 ↦ encN Lvm6.Subfield32.point c j) (funext fun x ↦ hC u i x x.2)
  have hV : ∀ (u : Fin m → Bool) (i : Fin 2),
      rdK M₀ (tbBase M₀ tS r + (2 * bitsToNat u + i) + tbOcc M₀ tS r * j) = basisE2.coord i (Lvm6.Subfield32.X.wAtN (W u) j) :=
    fun u i ↦ by
      have h2 := ysF_coord hW hb ho u ⟨j, hj⟩
      rw [show Lvm6.Subfield32.X.wAtN (W u) j = W u ⟨j, hj⟩ from dif_pos hj]
      fin_cases i
      · show rdK M₀ (tbBase M₀ tS r + (2 * bitsToNat u + 0) + tbOcc M₀ tS r * j) = basisE2.coord 0 _
        rw [Nat.add_zero]; exact h2.1
      · show rdK M₀ (tbBase M₀ tS r + (2 * bitsToNat u + 1) + tbOcc M₀ tS r * j) = basisE2.coord 1 _
        exact h2.2
  constructor
  · intro hg u
    refine coord_ext fun i ↦ ?_
    have hq : 2 * bitsToNat u + (i : ℕ) < tbOcc M₀ tS r := by
      have := bitsToNat_lt u; have := i.2; rw [ho]; omega
    rw [← hE, ← hV]
    exact hg _ hq
  · intro hg q hq
    rw [ho] at hq
    have hq2 : q / 2 < 2 ^ m := by omega
    let u : Fin m → Bool := fun i ↦ (q / 2).testBit i
    have hu : bitsToNat u = q / 2 := bitsToNat_testBit hq2
    have eq : q = 2 * bitsToNat u + ((⟨q % 2, Nat.mod_lt _ (by norm_num)⟩ : Fin 2) : ℕ) := by
      simp only [hu]; omega
    rw [eq, hE, hV, hg u]

theorem chainW_head {M : Mem} {h : ℕ} {hh : h ≤ 64} {m : ℕ} :
    ∀ {j : ℕ} {bf : ℕ → ℕ} {l : List (E2 × E2)} {W : Wd E2 (2 ^ h) (m + j)},
      Lvm6.Subfield32.X.ChainW M h hh m j bf l W → HoldsW M (bf 0) h (m + j) W
  | 0, _, _, _, hc => hc
  | _ + 1, _, _, _, hc => hc.1

theorem tblOK_of_chain {M : Mem} {ℓ : ℕ} (hh : ℓ ≤ 64) {tb tS m : ℕ} :
    ∀ (j : ℕ) (bf : ℕ → ℕ) (l : List (E2 × E2)) (W : Wd E2 (2 ^ ℓ) (m + j)), Lvm6.Subfield32.X.ChainW M ℓ hh m j bf l W →
      (∀ r < j, tbBase M tb r = bf (j - 1 - r) ∧ tbOcc M tb r = 2 * 2 ^ (m + 1 + r) ∧
        tbBase M tS r = bf (j - r) ∧ tbOcc M tS r = 2 * 2 ^ (m + r)) →
      TblOK M ℓ tb tS (Lvm6.Subfield32.Deployed.domE ℓ hh) m j l W
  | 0, _, _, _, _, _ => trivial
  | j + 1, bf, l, W, hc, ht => by
    obtain ⟨h0, hc'⟩ := hc
    obtain ⟨e1, e2, e3, e4⟩ := ht j (by omega)
    refine ⟨⟨?_, ?_, ?_, e4⟩, Lvm6.Subfield32.X.tblOK_of_chain hh j (fun k ↦ bf (k + 1)) l.tail _ hc' fun r hr ↦ ?_⟩
    · rw [e1, show j + 1 - 1 - j = 0 by omega]; exact h0
    · rw [e2, show m + 1 + j = m + j + 1 by omega]
    · rw [e3, show j + 1 - j = 0 + 1 by omega]; exact Lvm6.Subfield32.X.chainW_head hc'
    · obtain ⟨f1, f2, f3, f4⟩ := ht r (by omega)
      refine ⟨?_, f2, ?_, f4⟩
      · rw [f1, show j + 1 - 1 - r = (j - 1 - r) + 1 by omega]
      · rw [f3, show j + 1 - r = (j - r) + 1 by omega]

theorem colsL_descD {M₀ : Mem} {N ℓ d tb tS : ℕ} {dom : Fin (2 ^ ℓ) ↪ E2} (hN : ℓ ≤ N) (hN64 : N ≤ 64)
    (hd : d + 1 ≤ 2 ^ ℓ) (C₀ : ℕ → ℕ → BF64) {m : ℕ} :
    ∀ (j : ℕ) (ch : List (E2 × E2)) (Q : Wd E2 (2 ^ ℓ) (m + j)) (Tc : Lvm6.Subfield32.X.CT E2 m),
      TblOK M₀ ℓ tb tS dom m j ch Q → ColsRep d C₀ Tc →
      ColsRep d (Lvm6.Subfield32.X.colsL M₀ N ℓ d tb tS C₀ j) (Lvm6.Subfield32.X.descD basisE2 N d dom j ch Q Tc)
  | 0, _, _, _, _, hC => hC
  | j + 1, ch, Q, Tc, hT, hC => by
    obtain ⟨⟨hWu, hou, hWf, hof⟩, hT'⟩ := hT
    have ih := Lvm6.Subfield32.X.colsL_descD hN hN64 hd C₀ j ch.tail _ Tc hT' hC
    have hS := Lvm6.Subfield32.X.sbList_eq_agreeS hN hN64 hd hWf rfl hof ih
    intro v i x _
    simp only [Lvm6.Subfield32.X.colsL, Lvm6.Subfield32.X.descD, Lvm6.Subfield32.X.stepD]
    rw [hS, Lvm6.Subfield32.X.coord_fd1F]
    refine Lvm6.Subfield32.X.fd1_congr (fun p hp ↦ ?_) x
    have hp' : p < 2 ^ ℓ := List.mem_range.1 (List.mem_filter.1 (List.mem_of_mem_take hp)).1
    rw [show Lvm6.Subfield32.X.wAtN (Q v) p = Q v ⟨p, hp'⟩ from dif_pos hp']
    have h2 := ysF_coord hWu rfl hou v ⟨p, hp'⟩
    fin_cases i
    · show ysF M₀ tb j (2 * bitsToNat v + 0) p = basisE2.coord 0 (Q v ⟨p, hp'⟩)
      rw [Nat.add_zero]; exact h2.1
    · show ysF M₀ tb j (2 * bitsToNat v + 1) p = basisE2.coord 1 (Q v ⟨p, hp'⟩)
      exact h2.2

theorem lens_back {M₀ : Mem} {N ℓ d tb tS : ℕ} {dom : Fin (2 ^ ℓ) ↪ E2} (hN : ℓ + 1 ≤ N) (hN64 : N ≤ 64)
    (hd : d + 1 ≤ 2 ^ ℓ) (hdom : ∀ j, dom j = algebraMap BF64 E2 (Lvm6.Subfield32.point j)) (C₀ : ℕ → ℕ → BF64)
    {Ar : ℕ → ℕ} {m : ℕ} :
    ∀ (j t : ℕ) (rs : List (Rnd E2)) (Q : Wd E2 (2 ^ ℓ) (m + j)) (W : Tup E2 (m + j) →ₗ[E2] E2) (σ : E2)
      (a : ℕ), GoodRs dom Ar d j t rs Q W σ →
      (∀ s, t ≤ s → s + 1 < t + j → Ar s ≤ Ar (s + 1) - 1) →
      (0 < j → a ≤ Ar t - 1) →
      (∀ s, t ≤ s → s < t + j → d + 3 ≤ Ar s) →
      ∀ (Tc : Lvm6.Subfield32.X.CT E2 m) (P : Tup E2 m), Lvm6.Subfield32.X.RepT d Tc P → DegLE d P →
        aOut Ar a t j ≤ (agree dom P (foldsQ dom j rs Q)).card →
        foldsW j rs W P = foldsC j rs σ →
        TblOK M₀ ℓ tb tS dom m j (rs.map fun r ↦ (r.α, r.β)) Q → ColsRep d C₀ Tc →
        ∀ r < j, (Lvm6.Subfield32.X.sbList M₀ N ℓ d tS r (Lvm6.Subfield32.X.colsL M₀ N ℓ d tb tS C₀ r)).length = d + 3
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r, hr => absurd hr (Nat.not_lt_zero _)
  | j + 1, t, rs, Q, W, σ, a, hG, hch, ha, h3, Tc, P, hR, hP, hA, hW, hT, hC, r, hr => by
    obtain ⟨-, hG'⟩ := hG
    obtain ⟨⟨-, -, hWf, hof⟩, hT'⟩ := tblOK_succ_map hT
    rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hr | hr
    · exact Lvm6.Subfield32.X.lens_back hN hN64 hd hdom C₀ j (t + 1) rs.tail _ _ _ (Ar t) hG'
        (fun s h1 h2 ↦ hch s (by omega) (by omega)) (fun _ ↦ hch t le_rfl (by omega))
        (fun s h1 h2 ↦ h3 s (by omega) (by omega)) Tc P hR hP hA hW hT' hC r hr
    · rw [hr]
      obtain ⟨T₁, hR₁, -, hA₁, -⟩ := Lvm6.Subfield32.X.roundsBackD basisE2 hN hN64 hd hdom j (t + 1) rs.tail _ _ _ (Ar t) hG'
        (fun s h1 h2 ↦ hch s (by omega) (by omega)) (fun _ ↦ hch t le_rfl (by omega))
        (fun s h1 h2 ↦ h3 s (by omega) (by omega)) Tc P hR hP hA hW
      have hcols := Lvm6.Subfield32.X.colsL_descD (N := N) (by omega) hN64 hd C₀ j _ _ Tc hT' hC
      rw [Lvm6.Subfield32.X.sbList_eq_agreeS (by omega) hN64 hd hWf rfl hof hcols]
      have h3t := h3 t le_rfl (by omega)
      exact (Lvm6.Subfield32.X.agreeS_spec (k := d + 1) (dom := dom) (T := T₁)
        (w := foldQ dom (rs.headD default).α (rs.headD default).β Q) (fun i h ↦ by
        have hR' : ∀ u, T₁ u = _ := hR₁
        simp only [Lvm6.Subfield32.X.goodAt, mem_agree, hR', Lvm6.Subfield32.X.eval_dom hdom, Lvm6.Subfield32.X.wAtN, h, ↓reduceDIte]) (by omega)).2.1

end Lvm6.Subfield32.X
