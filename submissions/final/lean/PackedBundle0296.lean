import PackedBundle0240Part1
import Subfield32Frame
import PackedBundle0293
import PackedBundle0181Part1
import PackedBundle0220
import PackedBundle0245Part1
import PackedBundle0248
import PackedBundle0216
import PackedBundle0200
import PackedBundle0273
import Lvm6XBFill
import Lvm6XBClose

section ScopeSubfield32GlueXInd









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

end ScopeSubfield32GlueXInd

section ScopeSubfield32GlueXLv18







set_option autoImplicit false
set_option maxRecDepth 8000
set_option autoImplicit false

namespace Lvm6.Subfield32.X
open Lvm6.X

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset

theorem grpOK_of {M₀ : Mem} {N ℓ B colB str d tb tS J : ℕ} {bf : ℕ → ℕ} {C₀ : ℕ → ℕ → BF64} {nc : ℕ → ℕ}
    {sz : ℕ} {g : GroupX} {r K : ℕ} (hT : TabW M₀ J 0 tb tS bf J) (hbf : ∀ k ≤ J, bf k < 2 ^ 64) (hJ : J < 63)
    (hsb : g.sb = Lvm6.Subfield32.Desc.sbIR N ℓ B colB str d tS K) (hld : g.ld = ldF tb B ℓ) (hm : g.m = d + 3) (hK : K < 2 ^ 64)
    (h64 : colB + str * g.n < 2 ^ 64) (hsz : colB + str * g.n ≤ sz) (hr : r + g.nr ≤ J)
    (hR : ∀ j < g.nr, tS + 2 * (r + j) + 1 < B ∧ tb + 2 * (r + j) + 2 ≤ B ∧ 2 * 2 ^ (r + j) ≤ K ∧
      2 * 2 ^ (r + j) ≤ nc (r + j) ∧ nc (r + j) ≤ g.n ∧ nc (r + (j + 1)) ≤ g.n ∧ 2 * 2 ^ (1 + (r + j)) ≤ 4096 ∧
      regs ≤ bf (J - (r + j)) ∧ bf (J - (r + j)) + 2 * 2 ^ (r + j) * 2 ^ ℓ ≤ B ∧
      regs ≤ bf (J - 1 - (r + j)) ∧ bf (J - 1 - (r + j)) + g.n + 2 * 2 ^ (1 + (r + j)) * (2 ^ ℓ - 1) ≤ B)
    (hL : ∀ j < g.nr, (Lvm6.Subfield32.X.sbList M₀ N ℓ d tS (r + j) (Lvm6.Subfield32.X.colsL M₀ N ℓ d tb tS C₀ (r + j))).length = d + 3) :
    Lvm6.Subfield32.X.GrpOK M₀ N ℓ B colB str d tb tS C₀ nc sz g r := by
  refine ⟨K, hsb, hld, hm, hK, h64, hsz, by omega, fun j hj ↦ ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := TabW.entries hT hbf (by omega) (r := r + j) (by omega) (by omega)
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := hR j hj
  rw [a1, a2, a3, a4]
  simp only [Nat.zero_add]
  refine ⟨b1, b2, b3, b4, b5, b6, b7, fun q hq p hp ↦ ?_, fun q hq ↦ ⟨by omega, fun p hp ↦ ?_⟩, hL j hj⟩
  · have := Nat.mul_le_mul_left (2 * 2 ^ (r + j)) (show p + 1 ≤ 2 ^ ℓ by omega)
    rw [Nat.mul_succ] at this
    omega
  · have := Nat.mul_le_mul_left (2 * 2 ^ (1 + (r + j))) (show p ≤ 2 ^ ℓ - 1 by omega)
    omega

section W1

open LeanVM.Parameters LeanVM.Protocol.Whir

end W1

end Lvm6.Subfield32.X

end ScopeSubfield32GlueXLv18

section ScopeSubfield32GlueFXBDesc











set_option autoImplicit false
set_option maxRecDepth 8000
set_option autoImplicit false

namespace Lvm6.Subfield32.XGB
open Lvm6.XGB

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner Polynomial

open LeanVM.Protocol.Compile (Ev)

open scoped ENNReal

open Lvm6.X

theorem levelX_sem (I : Array Word) (i : ℕ) (L : LevelX) (M₀ : Mem) (Ss : ℕ → List ℕ) (ys : ℕ → ℕ → ℕ → BF64)
    (Q : ℕ → St → Prop) (hN64 : Lvm6.XGB.ht6 i + 1 ≤ 64) (hB : regs ≤ L.B) (hcol : fdEnd L.B (Lvm6.XGB.ht6 i) ≤ L.colB)
    (hstr : 2 ^ Lvm6.XGB.ht6 i ≤ L.str) (hQ : ∀ j, HeapPred (Q j)) (s : St)
    (htr : Inv (semXIR I L.tr s).M ∧ Q 0 (semXIR I L.tr s) ∧
      (∀ x, regs ≤ x → x < L.B → rd (semXIR I L.tr s).M x = rd M₀ x))
    (hgs : Lvm6.Subfield32.X.GroupsSem I (Lvm6.XGB.ht6 i + 1) (Lvm6.XGB.ht6 i) L.B L.colB L.str M₀ Ss ys Q (semXIR I L.tr s).M.size L.gs 0) :
    Q (L.gs.map GroupX.nr).sum (semXIR I (Lvm6.Subfield32.Desc.levelX i L) s) ∧ Inv (semXIR I (Lvm6.Subfield32.Desc.levelX i L) s).M ∧
      (semXIR I (Lvm6.Subfield32.Desc.levelX i L) s).o = (semXIR I L.tr s).o ∧
      ∀ x, regs ≤ x → x < L.B → rd (semXIR I (Lvm6.Subfield32.Desc.levelX i L) s).M x = rd M₀ x := by
  obtain ⟨t1, t2, t3⟩ := htr
  rw [Lvm6.Subfield32.Desc.levelX, semXIR_seq, semXIR_seq]
  generalize semXIR I L.tr s = s1 at t1 t2 t3 hgs
  have hs := t1.1
  simp only [regs] at hs
  have w0 : WF (.blk [.const rRd 0]) := by simp +decide [WF, Prim.dst, rRd]
  have hM0 := inv_sem I w0 t1
  have z0 := size_sem I (.blk [.const rRd 0]) s1
  have v0 : rd (semXIR I (.blk [.const rRd 0]) s1).M rRd = toWord 0 := by
    rw [sem_blk']; simp only [runPrims, List.foldl, Prim.run]
    rw [rd_set_self (by simp only [rRd]; omega)]; rfl
  have k0 : ∀ x, regs ≤ x → rd (semXIR I (.blk [.const rRd 0]) s1).M x = rd s1.M x := fun x hx ↦
    rd_blk_of_not_dst I _ s1 (by simp only [List.mem_singleton, forall_eq, Prim.dst]; exact
      (ne_of_regs hx (by decide)).symm)
  have q0 : Q 0 (semXIR I (.blk [.const rRd 0]) s1) := hQ 0 s1 _ z0 rfl k0 t2
  have o0 : (semXIR I (.blk [.const rRd 0]) s1).o = s1.o := rfl
  generalize semXIR I (.blk [.const rRd 0]) s1 = s2 at hM0 z0 v0 k0 q0 o0
  obtain ⟨b1, b2, b3, -, -, b6⟩ := Lvm6.Subfield32.X.groupsX_sem I M₀ Ss ys Q (Nat.le_refl _) hN64 hB hcol hstr hQ L.gs 0 s2
    (by rw [z0]; exact hgs) hM0 q0 v0 (fun x hx hxB ↦ by rw [k0 x hx, t3 x hx hxB])
  rw [Nat.zero_add] at b1
  exact ⟨b1, b2, b3.trans o0, b6⟩

theorem levelX_cols (I : Array Word) (i : ℕ) (L : LevelX) (s : St) {d tb tS : ℕ} (nc : ℕ → ℕ)
    (hN64 : Lvm6.XGB.ht6 i + 1 ≤ 64) (hB : regs ≤ L.B) (hE : fdEnd L.B (Lvm6.XGB.ht6 i) < 2 ^ 64)
    (hNN : (Lvm6.XGB.ht6 i + 1) * (Lvm6.XGB.ht6 i + 1) ≤ 8 * 2 ^ Lvm6.XGB.ht6 i) (hd : d + 3 ≤ 2 ^ Lvm6.XGB.ht6 i) (hcol : fdEnd L.B (Lvm6.XGB.ht6 i) ≤ L.colB)
    (hstr : 2 ^ Lvm6.XGB.ht6 i ≤ L.str) (htb : regs ≤ tb) (htS : regs ≤ tS)
    (htr : Inv (semXIR I L.tr s).M)
    (hgs : Lvm6.Subfield32.X.GrpsOK (semXIR I L.tr s).M (Lvm6.XGB.ht6 i + 1) (Lvm6.XGB.ht6 i) L.B L.colB L.str d tb tS
      (fun q x ↦ rdK (semXIR I L.tr s).M (L.colB + L.str * q + x)) nc (semXIR I L.tr s).M.size L.gs 0) :
    let M₀ := (semXIR I L.tr s).M
    Lvm6.Subfield32.X.QL M₀ (Lvm6.XGB.ht6 i + 1) (Lvm6.XGB.ht6 i) L.B L.colB L.str d tb tS (fun q x ↦ rdK M₀ (L.colB + L.str * q + x)) nc
        (L.gs.map GroupX.nr).sum (semXIR I (Lvm6.Subfield32.Desc.levelX i L) s) ∧ Inv (semXIR I (Lvm6.Subfield32.Desc.levelX i L) s).M ∧
      (semXIR I (Lvm6.Subfield32.Desc.levelX i L) s).o = (semXIR I L.tr s).o ∧
      ∀ x, regs ≤ x → x < L.B → rd (semXIR I (Lvm6.Subfield32.Desc.levelX i L) s).M x = rd M₀ x := by
  intro M₀
  have hc : regs ≤ L.colB := le_trans hB (le_trans (by simp only [fdEnd]; omega) hcol)
  exact Lvm6.Subfield32.XGB.levelX_sem I i L M₀ _ _ (Lvm6.Subfield32.X.QL M₀ (Lvm6.XGB.ht6 i + 1) (Lvm6.XGB.ht6 i) L.B L.colB L.str d tb tS
      (fun q x ↦ rdK M₀ (L.colB + L.str * q + x)) nc) hN64 hB hcol hstr
    (fun j ↦ Lvm6.Subfield32.X.heapPred_QL M₀ _ nc hc j) s
    ⟨htr, ⟨fun _ _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩, fun _ _ _ ↦ rfl⟩
    (Lvm6.Subfield32.X.groupsSem_L I M₀ _ nc (by omega) (by omega) (by omega) hB hE hNN hd hcol hstr htb htS L.gs 0 hgs)

theorem levelX_back (I : Array Word) (i : ℕ) (L : LevelX) (s : St) {h d tb tS m J : ℕ} (nc : ℕ → ℕ)
    (hh : Lvm6.XGB.ht6 i = h) {dom : Fin (2 ^ h) ↪ E2} (hdom : ∀ j, dom j = algebraMap BF64 E2 (Lvm6.Subfield32.point j))
    (hN64 : Lvm6.XGB.ht6 i + 1 ≤ 64) (hB : regs ≤ L.B) (hE : fdEnd L.B (Lvm6.XGB.ht6 i) < 2 ^ 64)
    (hNN : (Lvm6.XGB.ht6 i + 1) * (Lvm6.XGB.ht6 i + 1) ≤ 8 * 2 ^ Lvm6.XGB.ht6 i) (hd : d + 3 ≤ 2 ^ Lvm6.XGB.ht6 i) (hcol : fdEnd L.B (Lvm6.XGB.ht6 i) ≤ L.colB)
    (hstr : 2 ^ Lvm6.XGB.ht6 i ≤ L.str) (htb : regs ≤ tb) (htS : regs ≤ tS)
    (htr : Inv (semXIR I L.tr s).M)
    (hlay : (∀ r < J, (Lvm6.Subfield32.X.sbList (semXIR I L.tr s).M (Lvm6.XGB.ht6 i + 1) (Lvm6.XGB.ht6 i) d tS r (Lvm6.Subfield32.X.colsL (semXIR I L.tr s).M (Lvm6.XGB.ht6 i + 1)
      (Lvm6.XGB.ht6 i) d tb tS (fun q x ↦ rdK (semXIR I L.tr s).M (L.colB + L.str * q + x)) r)).length = d + 3) →
      Lvm6.Subfield32.X.GrpsOK (semXIR I L.tr s).M (Lvm6.XGB.ht6 i + 1) (Lvm6.XGB.ht6 i) L.B L.colB L.str d tb tS
        (fun q x ↦ rdK (semXIR I L.tr s).M (L.colB + L.str * q + x)) nc (semXIR I L.tr s).M.size L.gs 0)
    (hJ : (L.gs.map GroupX.nr).sum = J)
    (rs : List (Rnd E2)) (Q : Wd E2 (2 ^ h) (m + J))
    (hT : TblOK (semXIR I L.tr s).M h tb tS dom m J (rs.map fun r ↦ (r.α, r.β)) Q)
    {Ar : ℕ → ℕ} {t : ℕ} {W : Tup E2 (m + J) →ₗ[E2] E2} {σ : E2} {a : ℕ}
    (hG : GoodRs dom Ar d J t rs Q W σ) (hch : ∀ s, t ≤ s → s + 1 < t + J → Ar s ≤ Ar (s + 1) - 1)
    (ha : 0 < J → a ≤ Ar t - 1) (h3 : ∀ s, t ≤ s → s < t + J → d + 3 ≤ Ar s)
    {Tc : Lvm6.Subfield32.X.CT E2 m} {P : Tup E2 m}
    (hC : ColsRep d (fun q x ↦ rdK (semXIR I L.tr s).M (L.colB + L.str * q + x)) Tc)
    (hR : Lvm6.Subfield32.X.RepT d Tc P) (hP : DegLE d P) (hA : aOut Ar a t J ≤ (agree dom P (foldsQ dom J rs Q)).card)
    (hW : foldsW J rs W P = foldsC J rs σ) :
    ∃ (T : Tup E2 (m + J)) (Tc' : Lvm6.Subfield32.X.CT E2 (m + J)), Lvm6.Subfield32.X.RepT d Tc' T ∧ DegLE d T ∧ a ≤ (agree dom T Q).card ∧
      W T = σ ∧ ColsRepN d (nc J) (fun q x ↦ rdK (semXIR I (Lvm6.Subfield32.Desc.levelX i L) s).M (L.colB + L.str * q + x)) Tc' ∧
      Inv (semXIR I (Lvm6.Subfield32.Desc.levelX i L) s).M ∧ (semXIR I (Lvm6.Subfield32.Desc.levelX i L) s).o = (semXIR I L.tr s).o ∧
      ∀ x, regs ≤ x → x < L.B → rd (semXIR I (Lvm6.Subfield32.Desc.levelX i L) s).M x = rd (semXIR I L.tr s).M x := by
  subst hh
  have hd1 : d + 1 ≤ 2 ^ Lvm6.XGB.ht6 i := by omega
  have hlens := Lvm6.Subfield32.X.lens_back (M₀ := (semXIR I L.tr s).M) (N := Lvm6.XGB.ht6 i + 1) (tb := tb) (tS := tS) le_rfl hN64 hd1 hdom
    (fun q x ↦ rdK (semXIR I L.tr s).M (L.colB + L.str * q + x)) J t rs Q W σ a hG hch ha h3 Tc P hR hP hA hW
    hT hC
  have hgs := hlay hlens
  obtain ⟨hQL, hI, hO, hF⟩ := Lvm6.Subfield32.XGB.levelX_cols I i L s nc hN64 hB hE hNN hd hcol hstr htb htS htr hgs
  obtain ⟨T, hRT, hTd, hTa, hTW⟩ := Lvm6.Subfield32.X.roundsBackD basisE2 (N := Lvm6.XGB.ht6 i + 1) le_rfl hN64 hd1 hdom J t rs Q W σ a
    hG hch ha h3 Tc P hR hP hA hW
  have hcols := Lvm6.Subfield32.X.colsL_descD (M₀ := (semXIR I L.tr s).M) (N := Lvm6.XGB.ht6 i + 1) (by omega) hN64 hd1
    (fun q x ↦ rdK (semXIR I L.tr s).M (L.colB + L.str * q + x)) J _ Q Tc hT hC
  refine ⟨T, _, hRT, hTd, hTa, hTW, fun u k hq x hx ↦ ?_, hI, hO, hF⟩
  rw [← hcols u k x hx]
  rw [hJ] at hQL
  exact hQL.1 _ hq x hx

structure LvRun (I : Array Word) (i : ℕ) (L : LevelX) (s : St) (h d tb tS m J : ℕ) (nc : ℕ → ℕ) (nO lo : ℕ)
    (dom : Fin (2 ^ h) ↪ E2) (rs : List (Rnd E2)) (Q : Wd E2 (2 ^ h) (m + J)) (Tc : Lvm6.Subfield32.X.CT E2 m) : Prop where
  hh : Lvm6.XGB.ht6 i = h
  hN64 : Lvm6.XGB.ht6 i + 1 ≤ 64
  hNN : (Lvm6.XGB.ht6 i + 1) * (Lvm6.XGB.ht6 i + 1) ≤ 8 * 2 ^ Lvm6.XGB.ht6 i
  hB : regs ≤ L.B
  hE : fdEnd L.B (Lvm6.XGB.ht6 i) < 2 ^ 64
  hd : d + 3 ≤ 2 ^ Lvm6.XGB.ht6 i
  hcol : fdEnd L.B (Lvm6.XGB.ht6 i) ≤ L.colB
  hstr : 2 ^ Lvm6.XGB.ht6 i ≤ L.str
  htb : regs ≤ tb
  htS : regs ≤ tS
  htr : Inv (semXIR I L.tr s).M
  hO : (semXIR I L.tr s).o = s.o
  hlay : (∀ r < J, (Lvm6.Subfield32.X.sbList (semXIR I L.tr s).M (Lvm6.XGB.ht6 i + 1) (Lvm6.XGB.ht6 i) d tS r (Lvm6.Subfield32.X.colsL (semXIR I L.tr s).M (Lvm6.XGB.ht6 i + 1)
      (Lvm6.XGB.ht6 i) d tb tS (fun q x ↦ rdK (semXIR I L.tr s).M (L.colB + L.str * q + x)) r)).length = d + 3) →
    Lvm6.Subfield32.X.GrpsOK (semXIR I L.tr s).M (Lvm6.XGB.ht6 i + 1) (Lvm6.XGB.ht6 i) L.B L.colB L.str d tb tS
      (fun q x ↦ rdK (semXIR I L.tr s).M (L.colB + L.str * q + x)) nc (semXIR I L.tr s).M.size L.gs 0
  hJ : (L.gs.map GroupX.nr).sum = J
  hnc : nO ≤ nc J
  hT : TblOK (semXIR I L.tr s).M h tb tS dom m J (rs.map fun r ↦ (r.α, r.β)) Q
  hC : ColsRep d (fun q x ↦ rdK (semXIR I L.tr s).M (L.colB + L.str * q + x)) Tc
  hlo : lo ≤ L.B
  hfr : ∀ x, regs ≤ x → x < lo → rd (semXIR I L.tr s).M x = rd s.M x

theorem levelX_run (I : Array Word) (i : ℕ) (L : LevelX) (s : St) {h d tb tS m J : ℕ} {nc : ℕ → ℕ} {nO lo : ℕ}
    {dom : Fin (2 ^ h) ↪ E2} (hdom : ∀ j, dom j = algebraMap BF64 E2 (Lvm6.Subfield32.point j)) {rs : List (Rnd E2)}
    {Q : Wd E2 (2 ^ h) (m + J)} {Tc : Lvm6.Subfield32.X.CT E2 m} (H : Lvm6.Subfield32.XGB.LvRun I i L s h d tb tS m J nc nO lo dom rs Q Tc)
    {Ar : ℕ → ℕ} {t : ℕ} {W : Tup E2 (m + J) →ₗ[E2] E2} {σ : E2} {a : ℕ}
    (hG : GoodRs dom Ar d J t rs Q W σ) (hch : ∀ s, t ≤ s → s + 1 < t + J → Ar s ≤ Ar (s + 1) - 1)
    (ha : 0 < J → a ≤ Ar t - 1) (h3 : ∀ s, t ≤ s → s < t + J → d + 3 ≤ Ar s) {P : Tup E2 m}
    (hR : Lvm6.Subfield32.X.RepT d Tc P) (hP : DegLE d P) (hA : aOut Ar a t J ≤ (agree dom P (foldsQ dom J rs Q)).card)
    (hW : foldsW J rs W P = foldsC J rs σ) :
    ∃ T : Tup E2 (m + J), DegLE d T ∧ a ≤ (agree dom T Q).card ∧ W T = σ ∧
      Lvm6.Subfield32.X.RepAt (semXIR I (Lvm6.Subfield32.Desc.levelX i L) s).M L d nO T ∧ Inv (semXIR I (Lvm6.Subfield32.Desc.levelX i L) s).M ∧
      (semXIR I (Lvm6.Subfield32.Desc.levelX i L) s).o = s.o ∧
      ∀ x, regs ≤ x → x < lo → rd (semXIR I (Lvm6.Subfield32.Desc.levelX i L) s).M x = rd s.M x := by
  obtain ⟨T, Tc', h1, h2, h3', h4, h5, h6, h7, h8⟩ := Lvm6.Subfield32.XGB.levelX_back I i L s nc H.hh hdom H.hN64 H.hB H.hE H.hNN H.hd
    H.hcol H.hstr H.htb H.htS H.htr H.hlay H.hJ rs Q H.hT hG hch ha h3 H.hC hR hP hA hW
  exact ⟨T, h2, h3', h4, ⟨Tc', h1, h5.mono H.hnc⟩, h6, h7.trans H.hO, fun x hx hlo ↦
    (h8 x hx (lt_of_lt_of_le hlo H.hlo)).trans (H.hfr x hx hlo)⟩

section Steps

variable {WI : WtIface E2} {εmax : ℝ≥0∞}

theorem fin_step (I : Array Word) (i : ℕ) (L : LevelX) (s : St) {h ℓ nO lo : ℕ} (V : FinLvS E2 WI (2 ^ h) ℓ) {a : ℕ}
    (hok : FinOKS εmax V a) (hdom : ∀ j, V.Fv.dom j = algebraMap BF64 E2 (Lvm6.Subfield32.point j)) (hd1 : 1 ≤ V.Fv.d)
    (w : WI.Wt (0 + ℓ)) (σ : E2) (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) (hw : V.WOK w) (rs : List (Rnd E2)) (sc : List E2)
    (hG : GoodRs V.Fv.dom (fun t ↦ (V.par t).A) V.Fv.d ℓ V.t₀ rs (V.word (cs.take (V.i + 1))) (WI.den w) σ)
    (hA : aOut (fun t ↦ (V.par t).A) a V.t₀ ℓ ≤
      (agree V.Fv.dom (V.Fv.fpoly sc) (foldsQ V.Fv.dom ℓ rs (V.word (cs.take (V.i + 1))))).card)
    (hC : V.WOK w → WI.den (wFolds WI ℓ rs w) (V.Fv.fpoly sc) = foldsC ℓ rs σ)
    (hM : ∃ tb tS nc Tc, Lvm6.Subfield32.X.RepT V.Fv.d Tc (V.Fv.fpoly sc) ∧
      Lvm6.Subfield32.XGB.LvRun I i L s h V.Fv.d tb tS 0 ℓ nc nO lo V.Fv.dom rs (V.word (cs.take (V.i + 1))) Tc) :
    ∃ U : Tup E2 (0 + ℓ), DegLE V.Fv.d U ∧ a ≤ (agree V.Fv.dom U (V.word (cs.take (V.i + 1)))).card ∧
      WI.den w U = σ ∧ Lvm6.Subfield32.X.RepAt (semXIR I (Lvm6.Subfield32.Desc.levelX i L) s).M L V.Fv.d nO U ∧ Inv (semXIR I (Lvm6.Subfield32.Desc.levelX i L) s).M ∧
      (semXIR I (Lvm6.Subfield32.Desc.levelX i L) s).o = s.o ∧
      ∀ x, regs ≤ x → x < lo → rd (semXIR I (Lvm6.Subfield32.Desc.levelX i L) s).M x = rd s.M x := by
  obtain ⟨tb, tS, nc, Tc, hR, H⟩ := hM
  have hC' := hC hw
  rw [den_wFolds] at hC'
  exact Lvm6.Subfield32.XGB.levelX_run I i L s hdom H hG hok.hchain hok.ha
    (fun t h1 h2 ↦ h3_of_round (hok.hpar t h1 h2).1 hd1 (H.hh ▸ H.hd)) hR (V.Fv.fdeg sc) hA hC'

theorem mid_step (I : Array Word) (i : ℕ) (L : LevelX) (s : St) {h ℓ n' ℓ' nO lo : ℕ}
    (M : MidLvS E2 WI (2 ^ h) ℓ n' ℓ') (rest : LadS E2 WI n' ℓ') {a : ℕ}
    (hok : MidOKS εmax M a rest.i rest.dom rest.d rest.WOK) (hdom : ∀ j, M.L.dom j = algebraMap BF64 E2 (Lvm6.Subfield32.point j))
    (hd1 : 1 ≤ M.L.d) (w : WI.Wt (0 + ℓ)) (σ : E2) (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) (hw : M.WOK w)
    (rs : List (Rnd E2)) (o : TailOut2 E2 M.L.ko M.L.t (2 ^ h))
    (hG : GoodRs M.L.dom (fun t ↦ (M.par t).A) M.L.d ℓ M.t₀ rs (M.word (cs.take (M.i + 1))) (WI.den w) σ)
    (htf : TailFacts2 M.L (foldsQ M.L.dom ℓ rs (M.word (cs.take (M.i + 1)))) (rest.word (cs.take (M.i + 2)))
      (WI.den (wFolds WI ℓ rs w)) (foldsC ℓ rs σ) (aOut (fun t ↦ (M.par t).A) a M.t₀ ℓ) M.A' o)
    (U : Tup E2 (0 + ℓ')) (hU : DegLE rest.d U)
    (hUa : M.A' ≤ (agree rest.dom U (rest.word (cs.take (rest.i + 1)))).card)
    (hUw : WI.den (M.wGlue (wFolds WI ℓ rs w) o) U = gluedCSum (foldsC ℓ rs σ) o.y o.y' o.lam o.cSum)
    (hM : ∃ tb tS nc Tc, Lvm6.Subfield32.X.RepT M.L.d Tc (M.L.cand o.hi U) ∧
      Lvm6.Subfield32.XGB.LvRun I i L s h M.L.d tb tS 0 ℓ nc nO lo M.L.dom rs (M.word (cs.take (M.i + 1))) Tc) :
    ∃ U₀ : Tup E2 (0 + ℓ), DegLE M.L.d U₀ ∧ a ≤ (agree M.L.dom U₀ (M.word (cs.take (M.i + 1)))).card ∧
      WI.den w U₀ = σ ∧ Lvm6.Subfield32.X.RepAt (semXIR I (Lvm6.Subfield32.Desc.levelX i L) s).M L M.L.d nO U₀ ∧ Inv (semXIR I (Lvm6.Subfield32.Desc.levelX i L) s).M ∧
      (semXIR I (Lvm6.Subfield32.Desc.levelX i L) s).o = s.o ∧
      ∀ x, regs ≤ x → x < lo → rd (semXIR I (Lvm6.Subfield32.Desc.levelX i L) s).M x = rd s.M x := by
  obtain ⟨-, htb⟩ := htf
  rw [hok.den_wGlue w hw rs o] at hUw
  have hi : rest.i + 1 = M.i + 2 := by rw [hok.hi']
  rw [hi, hok.hdom'] at hUa
  rw [hok.hd'] at hU
  obtain ⟨hq0, hA⟩ := htb U ((mem_tupleList _ _ _ _ _).mpr ⟨hU, hUa⟩) hUw
  have hWc : WI.den (wFolds WI ℓ rs w) (M.L.cand o.hi U) = foldsC ℓ rs σ := by
    rw [TailIface.cand, map_add, hok.hWH w hw rs o.hi, add_zero]
    exact hq0
  rw [den_wFolds] at hWc
  obtain ⟨tb, tS, nc, Tc, hR, H⟩ := hM
  exact Lvm6.Subfield32.XGB.levelX_run I i L s hdom H hG hok.hchain hok.ha
    (fun t h1 h2 ↦ h3_of_round (hok.hpar t h1 h2).1 hd1 (H.hh ▸ H.hd)) hR (M.L.cand_deg U o.hi hU) hA hWc

end Steps

def GlueIn (I : Array Word) (k : ℕ) (L Lp : LevelX) (s₀ : St) (b lo : ℕ) (s : St) {h ℓ n' ℓ' : ℕ}
    (M : MidLvS E2 Lvm6.Subfield32.Deployed.WtE (2 ^ h) ℓ n' ℓ') (d' nP nO : ℕ) (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word))
    (rs : List (Rnd E2)) (o : TailOut2 E2 M.L.ko M.L.t (2 ^ h)) : Prop :=
  ∀ U : Tup E2 (0 + ℓ'), Lvm6.Subfield32.X.RepAt s.M Lp d' nP U → Agree s₀ s b → Inv s.M → ∃ tb tS nc Tc, Lvm6.Subfield32.X.RepT M.L.d Tc (M.L.cand o.hi U) ∧
    Lvm6.Subfield32.XGB.LvRun I k L s h M.L.d tb tS 0 ℓ nc nO lo M.L.dom rs (M.word (cs.take (M.i + 1))) Tc

def FinIn (I : Array Word) (k : ℕ) (L : LevelX) (lo : ℕ) (s : St) {h ℓ : ℕ} (V : FinLvS E2 Lvm6.Subfield32.Deployed.WtE (2 ^ h) ℓ) (nO : ℕ)
    (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) (rs : List (Rnd E2)) (sc : List E2) : Prop :=
  ∃ tb tS nc Tc, Lvm6.Subfield32.X.RepT V.Fv.d Tc (V.Fv.fpoly sc) ∧
    Lvm6.Subfield32.XGB.LvRun I k L s h V.Fv.d tb tS 0 ℓ nc nO lo V.Fv.dom rs (V.word (cs.take (V.i + 1))) Tc

def RunMidS {n ℓ n' ℓ' : ℕ} (M : MidLvS E2 Lvm6.Subfield32.Deployed.WtE n ℓ n' ℓ') (l : List Ev) (rs : List (Rnd E2))
    (o : TailOut2 E2 M.L.ko M.L.t n) (l' : List Ev) : Prop :=
  ∃ l₁ l₃, l = l₁ ++ (l₃ ++ l') ∧ (roundsPT chalE2T M.Tf ℓ).after l₁ = some (.ret rs) ∧
    (tailP2 M.L chalE2T M.ht M.wd M.i M.TO M.TQ M.TLam M.nBind M.rowBind (M.vals rs)).after l₃ = some (.ret o)

def RunFinS {n ℓ : ℕ} (V : FinLvS E2 Lvm6.Subfield32.Deployed.WtE n ℓ) (l : List Ev) (rs : List (Rnd E2)) (sc : List E2) : Prop :=
  ∃ l₁ l₃ l₄, l = l₁ ++ (l₃ ++ l₄) ∧ (roundsPT chalE2T V.Tf ℓ).after l₁ = some (.ret rs) ∧
    (readFs chalE2T.toChalIface V.Fv.nf).after l₃ = some (.ret sc)

def lvRun (I : Array Word) (Lv : ℕ → LevelX) (s₀ : St) : ℕ → St
  | 0 => s₀
  | j + 1 => semXIR I (Lvm6.Subfield32.Desc.levelX (2 - j) (Lv (2 - j))) (Lvm6.Subfield32.XGB.lvRun I Lv s₀ j)

end Lvm6.Subfield32.XGB

end ScopeSubfield32GlueFXBDesc

section ScopeSubfield32GlueFXBLv









set_option autoImplicit false
set_option maxRecDepth 8000
set_option autoImplicit false

namespace Lvm6.Subfield32.XGB
open Lvm6.XGB

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner

open LeanVM.Protocol.Compile (Ev)

open Lvm6.X

theorem grpsOK {i : ℕ} (h1 : 1 ≤ i) (hi : i < 3) {M₀ : Mem} (C₀ : ℕ → ℕ → BF64) {sz : ℕ} (hsz : 2 ^ 36 ≤ sz)
    (hT : TabW M₀ (Lvm6.XGB.rndD i) 0 (Lvm6.XGB.tbD i) (Lvm6.XGB.tSD i) (Lvm6.XGB.bfD i) (Lvm6.XGB.rndD i))
    (hL : ∀ r < Lvm6.XGB.rndD i, (Lvm6.Subfield32.X.sbList M₀ (Lvm6.XGB.ht6 i + 1) (Lvm6.XGB.ht6 i) (Lvm6.XGB.dD i) (Lvm6.XGB.tSD i) r
      (Lvm6.Subfield32.X.colsL M₀ (Lvm6.XGB.ht6 i + 1) (Lvm6.XGB.ht6 i) (Lvm6.XGB.dD i) (Lvm6.XGB.tbD i) (Lvm6.XGB.tSD i) C₀ r)).length = Lvm6.XGB.dD i + 3) :
    Lvm6.Subfield32.X.GrpsOK M₀ (Lvm6.XGB.ht6 i + 1) (Lvm6.XGB.ht6 i) (Lvm6.XGB.BD i) (Lvm6.XGB.colBD i) (Lvm6.XGB.strD i) (Lvm6.XGB.dD i) (Lvm6.XGB.tbD i) (Lvm6.XGB.tSD i) C₀ (Lvm6.XGB.ncD i) sz
      (Lvm6.Subfield32.Desc.gsD i) 0 := by
  have hbf : ∀ k ≤ Lvm6.XGB.rndD i, Lvm6.XGB.bfD i k < 2 ^ 64 := fun k hk ↦ by
    interval_cases i <;> simp only [Lvm6.XGB.rndD] at hk <;> interval_cases k <;> decide +kernel
  have hR : Lvm6.XGB.rndD i < 63 := by interval_cases i <;> decide +kernel
  have hL' : ∀ r j, r + j < Lvm6.XGB.rndD i → (Lvm6.Subfield32.X.sbList M₀ (Lvm6.XGB.ht6 i + 1) (Lvm6.XGB.ht6 i) (Lvm6.XGB.dD i) (Lvm6.XGB.tSD i) (r + j)
      (Lvm6.Subfield32.X.colsL M₀ (Lvm6.XGB.ht6 i + 1) (Lvm6.XGB.ht6 i) (Lvm6.XGB.dD i) (Lvm6.XGB.tbD i) (Lvm6.XGB.tSD i) C₀ (r + j))).length = Lvm6.XGB.dD i + 3 :=
    fun r j h ↦ hL (r + j) h
  interval_cases i
  · simp only [Lvm6.Subfield32.Desc.gsD, Lvm6.Subfield32.X.GrpsOK]
    refine ⟨?_, ?_, ?_, trivial⟩ <;>
      refine Lvm6.Subfield32.X.grpOK_of hT hbf hR rfl rfl rfl (by decide) (by decide) (le_trans (by decide) hsz) (by decide)
        (fun j hj ↦ ?_) (fun j hj ↦ hL' _ _ (by simp only [Lvm6.Subfield32.Desc.grpD, Lvm6.XGB.rndD] at hj ⊢; omega)) <;>
      simp only [Lvm6.Subfield32.Desc.grpD] at hj <;> interval_cases j <;> decide +kernel
  · simp only [Lvm6.Subfield32.Desc.gsD, Lvm6.Subfield32.X.GrpsOK]
    refine ⟨?_, ?_, trivial⟩ <;>
      refine Lvm6.Subfield32.X.grpOK_of hT hbf hR rfl rfl rfl (by decide) (by decide) (le_trans (by decide) hsz) (by decide)
        (fun j hj ↦ ?_) (fun j hj ↦ hL' _ _ (by simp only [Lvm6.Subfield32.Desc.grpD, Lvm6.XGB.rndD] at hj ⊢; omega)) <;>
      simp only [Lvm6.Subfield32.Desc.grpD] at hj <;> interval_cases j <;> decide +kernel

section W1

open LeanVM.Parameters LeanVM.Protocol.Whir

theorem rep_start_1 {Tc : Lvm6.Subfield32.X.CT E2 (0 + 4)} {U : Lvm6.Whir.Tup E2 (0 + 4)} (hR : Lvm6.Subfield32.X.RepT (2 ^ 7 - 1 + 4) Tc U)
    (hi : List E2) : Lvm6.Subfield32.X.RepT (Lvm6.XGB.dD 1) (candC (Lvm6.XGB.kapD 1) Tc hi) (Lvm6.Subfield32.Deployed.midB1.L.cand hi U) :=
  Lvm6.Subfield32.X.rep_cand (ko := 10) (ℓ := 4) (h := 24) (κ' := 7) (ℓ' := 4) (h' := 24) (kq := 3) (t := 17) (c := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hR hi

theorem rep_start_2 (s : List E2) : Lvm6.Subfield32.X.RepT (Lvm6.XGB.dD 2) (fun _ x ↦ s.getD x 0) (Lvm6.Subfield32.Deployed.finB.Fv.fpoly s) := by
  have e : Lvm6.XGB.dD 2 = 2 ^ 7 - 1 + 4 := by decide
  rw [e]
  exact Lvm6.Subfield32.X.rep_fpoly (κ := 7) (ℓ := 4) (by norm_num) (by norm_num) s

end W1

end Lvm6.Subfield32.XGB

end ScopeSubfield32GlueFXBLv

section ScopeSubfield32GlueXBRunS







set_option autoImplicit false
set_option maxRecDepth 8000
set_option autoImplicit false

namespace Lvm6.Subfield32.X
open Lvm6.X

open RecursionFast Lvm Lvm.X Lvm.FS Lvm6.Whir

open LeanVM.Protocol.Compile (Ev VerifierProgram)

open LeanVM.Parameters (E E2 e2OfE)

theorem length_rounds : ∀ j : ℕ, (List.replicate j roundOps).flatten.length = 7 * j
  | 0 => rfl
  | j + 1 => by
    have hlen : roundOps.length = 7 := rfl
    rw [List.replicate_succ, List.flatten_cons, List.length_append, hlen, length_rounds j]
    omega

theorem roundsPT_run {T : ℕ} : ∀ (j : ℕ) {l : List Ev} {rs : List (Rnd E2)},
    (roundsPT chalE2T T j).after l = some (.ret rs) →
    rs.length = j ∧ ∀ k < j, ∃ c c' : E, l[7 * k + 5]? = some (Ev.sample c) ∧ l[7 * k + 6]? = some (Ev.sample c') ∧
      (rs.getD k default).α = e2OfE c ∧ (rs.getD k default).β = e2OfE c'
  | 0, l, rs, h => by
    obtain ⟨rfl, h2⟩ := after_ret_eq h
    have h3 : rs = [] := VerifierProgram.ret.inj h2
    exact ⟨by simp [h3], fun k hk => absurd hk (by omega)⟩
  | j + 1, l, rs, h => by
    obtain ⟨r, l₁, l₂, rfl, h1, hA⟩ := after_bind_ret h
    obtain ⟨rs', l₃, l₄, rfl, h3, h4⟩ := after_bind_ret hA
    obtain ⟨rfl, h5⟩ := after_ret_eq h4
    have h6 : rs = r :: rs' := VerifierProgram.ret.inj h5
    subst h6
    have hl1 : l₁.length = 7 := after_length _ (Lvm6.Subfield32.Deployed.follows_roundPT T) h1
    obtain ⟨hl, hv⟩ := Lvm6.Subfield32.X.roundsPT_run j h3
    refine ⟨by simp [hl], fun k hk => ?_⟩
    cases k with
    | zero =>
      obtain ⟨c, c', a1, a2, a3, a4⟩ := roundPT_run h1
      exact ⟨c, c', by rw [List.getElem?_append_left (by omega)]; exact a1,
        by rw [List.getElem?_append_left (by omega)]; exact a2, a3, a4⟩
    | succ k =>
      obtain ⟨c, c', a1, a2, a3, a4⟩ := hv k (by omega)
      refine ⟨c, c', ?_, ?_, by simpa using a3, by simpa using a4⟩
      · rw [List.getElem?_append_right (by omega), hl1, show 7 * (k + 1) + 5 - 7 = 7 * k + 5 by omega,
          List.append_nil]
        exact a1
      · rw [List.getElem?_append_right (by omega), hl1, show 7 * (k + 1) + 6 - 7 = 7 * k + 6 by omega,
          List.append_nil]
        exact a2

theorem mid_segS {n ℓ n' ℓ' : ℕ} (M : MidLvS E2 Lvm6.Subfield32.Deployed.WtE n ℓ n' ℓ') {h : List Ev} {N : ℕ} {rs : List (Rnd E2)}
    {o : TailOut2 E2 M.L.ko M.L.t n} {l' : List Ev} (hR : Lvm6.Subfield32.XGB.RunMidS M (h.drop N) rs o l') :
    l' = h.drop (N + 7 * ℓ + (Lvm6.Subfield32.Deployed.tailOps2 M.L.nh M.ht M.wd M.L.ko M.L.kq M.i M.nBind).length) ∧ rs.length = ℓ ∧
    (∀ k < ℓ, ∃ c c' : E, h[N + 7 * k + 5]? = some (Ev.sample c) ∧ h[N + 7 * k + 6]? = some (Ev.sample c') ∧
      (rs.getD k default).α = e2OfE c ∧ (rs.getD k default).β = e2OfE c') ∧
    (∀ k < M.L.nh, ∃ x, h[N + 7 * ℓ + k]? = some (Ev.read x) ∧ o.hi.getD k 0 = e2OfE x) := by
  obtain ⟨l₁, l₃, hl, h1, h3⟩ := hR
  have a1 : l₁.length = 7 * ℓ := (after_length _ (Lvm6.Subfield32.Deployed.follows_roundsPT M.Tf ℓ) h1).trans (length_rounds ℓ)
  have a3 := after_length _ (Lvm6.Subfield32.Deployed.follows_tailP2 M.L M.ht M.wd M.i M.TO M.TQ M.TLam M.nBind M.rowBind (M.vals rs)) h3
  obtain ⟨hlen, hr⟩ := Lvm6.Subfield32.X.roundsPT_run ℓ h1
  have hT := tailP2_hi M.L M.ht M.wd M.i M.TO M.TQ M.TLam M.nBind M.rowBind (M.vals rs) h3
  have hg : ∀ j, h[N + j]? = (l₁ ++ (l₃ ++ l'))[j]? := fun j => by rw [← hl, List.getElem?_drop]
  refine ⟨?_, hlen, fun k hk => ?_, fun k hk => ?_⟩
  · have e : l' = (h.drop N).drop (l₁.length + l₃.length) := by
      rw [hl, ← List.append_assoc, List.drop_left' (by simp)]
    rw [e, List.drop_drop]
    congr 1
    rw [a1, a3]
    omega
  · obtain ⟨c, c', b1, b2, b3, b4⟩ := hr k hk
    refine ⟨c, c', ?_, ?_, b3, b4⟩
    · rw [show N + 7 * k + 5 = N + (7 * k + 5) by ring, hg, List.getElem?_append_left (by omega)]; exact b1
    · rw [show N + 7 * k + 6 = N + (7 * k + 6) by ring, hg, List.getElem?_append_left (by omega)]; exact b2
  · obtain ⟨x, b1, b2⟩ := hT k hk
    refine ⟨x, ?_, b2⟩
    have hnh : M.L.nh ≤ (Lvm6.Subfield32.Deployed.tailOps2 M.L.nh M.ht M.wd M.L.ko M.L.kq M.i M.nBind).length := by simp [Lvm6.Subfield32.Deployed.tailOps2]
    rw [show N + 7 * ℓ + k = N + (7 * ℓ + k) by ring, hg, List.getElem?_append_right (by omega), a1,
      Nat.add_sub_cancel_left,
      List.getElem?_append_left (by omega)]
    exact b1

end Lvm6.Subfield32.X

end ScopeSubfield32GlueXBRunS

section ScopeSubfield32GlueFXBInd











set_option autoImplicit false
set_option maxRecDepth 8000
set_option autoImplicit false

namespace Lvm6.Subfield32.XGB
open Lvm6.XGB

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner

open LeanVM.Protocol.Compile (Ev)

open Lvm6.X

theorem lvRun_post (I : Array Word) (i : ℕ) (L : LevelX) (s s1 : St) {h d tb tS J : ℕ} {nc : ℕ → ℕ}
    {nO lo : ℕ} (hh : Lvm6.XGB.ht6 i = h) (hh64 : h ≤ 64) {bf : ℕ → ℕ} {rs : List (Rnd E2)} {Q : Wd E2 (2 ^ h) (0 + J)}
    {Tc : Lvm6.Subfield32.X.CT E2 0} (Out : ℕ → Prop) (hG2 : s1.o = s.o)
    (hG3 : ColsRep d (fun q x ↦ rdK s1.M (L.colB + L.str * q + x)) Tc)
    (hG4 : ∀ x, regs ≤ x → x < lo → rd s1.M x = rd s.M x)
    (hT1 : Lvm6.Subfield32.X.ChainW (semXIR I L.tr s).M h hh64 0 J bf (rs.map fun r ↦ (r.α, r.β)) Q)
    (hT2 : TabW (semXIR I L.tr s).M J 0 tb tS bf J) (hT3 : Inv (semXIR I L.tr s).M)
    (hT4 : (semXIR I L.tr s).o = s1.o)
    (hT5 : ∀ x, regs ≤ x → Out x → rd (semXIR I L.tr s).M x = rd s1.M x)
    (hcolO : ∀ x, L.colB ≤ x → x < L.colB + 2 * L.str → Out x) (hcolR : regs ≤ L.colB)
    (hloO : ∀ x, x < lo → Out x) (hbf : ∀ k ≤ J, bf k < 2 ^ 64) (hJ63 : J < 63)
    (hN64 : Lvm6.XGB.ht6 i + 1 ≤ 64) (hNN : (Lvm6.XGB.ht6 i + 1) * (Lvm6.XGB.ht6 i + 1) ≤ 8 * 2 ^ Lvm6.XGB.ht6 i) (hB : regs ≤ L.B)
    (hE : fdEnd L.B (Lvm6.XGB.ht6 i) < 2 ^ 64) (hd : d + 3 ≤ 2 ^ Lvm6.XGB.ht6 i) (hcol : fdEnd L.B (Lvm6.XGB.ht6 i) ≤ L.colB)
    (hstr : 2 ^ Lvm6.XGB.ht6 i ≤ L.str) (htb : regs ≤ tb) (htS : regs ≤ tS) (hlo : lo ≤ L.B)
    (hgs : (∀ r < J, (Lvm6.Subfield32.X.sbList (semXIR I L.tr s).M (Lvm6.XGB.ht6 i + 1) (Lvm6.XGB.ht6 i) d tS r (Lvm6.Subfield32.X.colsL (semXIR I L.tr s).M (Lvm6.XGB.ht6 i + 1)
      (Lvm6.XGB.ht6 i) d tb tS (fun q x ↦ rdK (semXIR I L.tr s).M (L.colB + L.str * q + x)) r)).length = d + 3) →
      Lvm6.Subfield32.X.GrpsOK (semXIR I L.tr s).M (Lvm6.XGB.ht6 i + 1) (Lvm6.XGB.ht6 i) L.B L.colB L.str d tb tS
        (fun q x ↦ rdK (semXIR I L.tr s).M (L.colB + L.str * q + x)) nc (semXIR I L.tr s).M.size L.gs 0)
    (hJ : (L.gs.map GroupX.nr).sum = J) (hnc : nO ≤ nc J) :
    Lvm6.Subfield32.XGB.LvRun I i L s h d tb tS 0 J nc nO lo (Lvm6.Subfield32.Deployed.domE h hh64) rs Q Tc := by
  refine ⟨hh, hN64, hNN, hB, hE, hd, hcol, hstr, htb, htS, hT3, hT4.trans hG2, hgs, hJ, hnc,
    Lvm6.Subfield32.X.tblOK_of_chain hh64 J bf _ Q hT1 fun r hr ↦ TabW.entries hT2 hbf (by omega) hr hr, ?_, hlo,
    fun x hx hlx ↦ (hT5 x hx (hloO x hlx)).trans (hG4 x hx hlx)⟩
  intro u i' x hx
  have hu : bitsToNat u = 0 := bitsToNat_fin0 u
  have hi2 := i'.isLt
  have hc : L.str * (2 * bitsToNat u + (i' : ℕ)) + x < 2 * L.str := by
    rw [hu]; rcases (show (i' : ℕ) = 0 ∨ (i' : ℕ) = 1 by omega) with e | e <;> rw [e] <;> omega
  show wK (rd (semXIR I L.tr s).M (L.colB + L.str * (2 * bitsToNat u + i') + x)) = _
  rw [hT5 _ (by omega) (hcolO _ (by omega) (by omega))]
  exact hG3 u i' x hx

theorem num {i : ℕ} (h1 : 1 ≤ i) (h3 : i < 3) :
    ((Lvm6.Subfield32.Desc.gsD i).map GroupX.nr).sum = Lvm6.XGB.rndD i ∧ 2 * 2 ^ Lvm6.XGB.rndD i ≤ Lvm6.XGB.ncD i (Lvm6.XGB.rndD i) ∧ 1 ≤ Lvm6.XGB.dD i ∧
    (∀ k ≤ Lvm6.XGB.rndD i, regs ≤ Lvm6.XGB.bfD i k ∧ Lvm6.XGB.bfD i k + bsz (Lvm6.XGB.ht6 i) 0 (Lvm6.XGB.rndD i) k ≤ 2 ^ 36 ∧ Lvm6.XGB.wB6 0 ≤ Lvm6.XGB.bfD i k) ∧
    (∀ k ≤ Lvm6.XGB.rndD i, ∀ k' ≤ Lvm6.XGB.rndD i, k ≠ k' → Lvm6.XGB.bfD i k + bsz (Lvm6.XGB.ht6 i) 0 (Lvm6.XGB.rndD i) k ≤ Lvm6.XGB.bfD i k' ∨
      Lvm6.XGB.bfD i k' + bsz (Lvm6.XGB.ht6 i) 0 (Lvm6.XGB.rndD i) k' ≤ Lvm6.XGB.bfD i k) ∧
    (∀ k ≤ Lvm6.XGB.rndD i, 1 ≤ k → Lvm6.XGB.bDep ≤ Lvm6.XGB.bfD i k ∧ Lvm6.XGB.bfD i k + bsz (Lvm6.XGB.ht6 i) 0 (Lvm6.XGB.rndD i) k ≤ Lvm6.XGB.colBD i) ∧
    (∀ k ≤ Lvm6.XGB.rndD i, (Lvm6.XGB.tbD i + 2 * Lvm6.XGB.rndD i ≤ Lvm6.XGB.bfD i k ∨ Lvm6.XGB.bfD i k + bsz (Lvm6.XGB.ht6 i) 0 (Lvm6.XGB.rndD i) k ≤ Lvm6.XGB.tbD i) ∧
      (Lvm6.XGB.tSD i + 2 * Lvm6.XGB.rndD i ≤ Lvm6.XGB.bfD i k ∨ Lvm6.XGB.bfD i k + bsz (Lvm6.XGB.ht6 i) 0 (Lvm6.XGB.rndD i) k ≤ Lvm6.XGB.tSD i)) ∧
    Lvm6.XGB.bDep ≤ Lvm6.XGB.tbD i ∧ Lvm6.XGB.tbD i + 2 * Lvm6.XGB.rndD i ≤ Lvm6.XGB.tSD i ∧ Lvm6.XGB.tSD i + 2 * Lvm6.XGB.rndD i ≤ Lvm6.XGB.colBD i ∧ Lvm6.XGB.bDep ≤ Lvm6.XGB.BD i ∧
    Lvm6.XGB.colBD i + 2 * Lvm6.XGB.strD i ≤ 2 ^ 36 ∧ Lvm6.XGB.bfD i 0 = Lvm6.XGB.wB6 i ∧ Lvm6.XGB.wB6 i + 2 * 2 ^ (Lvm6.XGB.ht6 i + (0 + Lvm6.XGB.rndD i)) ≤ Lvm6.XGB.bDep ∧
    Lvm6.XGB.wB6 0 ≤ Lvm6.XGB.wB6 i ∧ Lvm6.XGB.rndD i < 63 := by
  interval_cases i <;> decide +kernel

theorem lvRunD (I : Array Word) (F : FrontA) (hF : Lvm6.XGB.CellsOK F) {i : ℕ} (h1 : 1 ≤ i) (h3 : i < 3) (L : LevelX)
    (hL : L = ⟨L.tr, Lvm6.Subfield32.Desc.gsD i, Lvm6.XGB.BD i, Lvm6.XGB.colBD i, Lvm6.XGB.strD i⟩) {h : ℕ} (hh : Lvm6.XGB.ht6 i = h) (hh64 : h ≤ 64)
    (s s1 : St) (hsz : 2 ^ 36 ≤ s.M.size) (G : XIR)
    (htrE : L.tr = .seq G (Lvm6.Subfield32.Desc.trIR (Lvm6.XGB.ht6 i) 0 (Lvm6.XGB.rndD i) (Lvm6.XGB.bfD i) (F.ch i) (Lvm6.XGB.tbD i) (Lvm6.XGB.tSD i))) (hs1e : semXIR I G s = s1)
    (hG1 : Inv s1.M) (hG2 : s1.o = s.o) {Tc : Lvm6.Subfield32.X.CT E2 0}
    (hG3 : ColsRep (Lvm6.XGB.dD i) (fun q x ↦ rdK s1.M (Lvm6.XGB.colBD i + Lvm6.XGB.strD i * q + x)) Tc)
    (hG4 : ∀ x, regs ≤ x → (x < Lvm6.XGB.colBD i ∨ Lvm6.XGB.colBD i + 2 * Lvm6.XGB.strD i ≤ x) → rd s1.M x = rd s.M x)
    {rs : List (Rnd E2)} {Q : Wd E2 (2 ^ h) (0 + Lvm6.XGB.rndD i)}
    (hW : HoldsW s.M (Lvm6.XGB.wB6 i) h (0 + Lvm6.XGB.rndD i) Q) (hch : Lvm6.XGB.ChOK s.M (F.ch i) (Lvm6.XGB.rndD i) rs) :
    Lvm6.Subfield32.XGB.LvRun I i L s h (Lvm6.XGB.dD i) (Lvm6.XGB.tbD i) (Lvm6.XGB.tSD i) 0 (Lvm6.XGB.rndD i) (Lvm6.XGB.ncD i) (2 * 2 ^ Lvm6.XGB.rndD i) Lvm6.XGB.bDep (Lvm6.Subfield32.Deployed.domE h hh64) rs Q Tc := by
  subst hh
  have htr : semXIR I L.tr s = semXIR I (Lvm6.Subfield32.Desc.trIR (Lvm6.XGB.ht6 i) 0 (Lvm6.XGB.rndD i) (Lvm6.XGB.bfD i) (F.ch i) (Lvm6.XGB.tbD i) (Lvm6.XGB.tSD i)) s1 := by
    rw [htrE, semXIR_seq, hs1e]
  obtain ⟨tr, gs, B, colB, str⟩ := L
  cases hL
  have hw0 : Lvm6.XGB.wB6 0 = 134217728 := rfl
  have hreg : regs = 256 := rfl
  have hb18 : Lvm6.XGB.bDep = 5600000000 := rfl
  have e32 : (2 : ℕ) ^ 36 = 68719476736 := by norm_num
  have e64 : (2 : ℕ) ^ 64 = 18446744073709551616 := by norm_num
  obtain ⟨n2, n3, -, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17⟩ := Lvm6.Subfield32.XGB.num h1 h3
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, -, -, -⟩ := Lvm6.XGB.layoutD h3
  have hs1 : s1.M.size = s.M.size := by
    have := congrArg (fun t : St ↦ t.M.size) htr
    simp only [size_sem] at this
    exact this.symm
  have hcF : ∀ k < Lvm6.XGB.rndD i, regs ≤ F.ch i k ∧ F.ch i k + 4 ≤ Lvm6.XGB.wB6 0 := fun k hk ↦ hF.1 i h3 k hk
  have hW1 : HoldsW s1.M (Lvm6.XGB.bfD i 0) (Lvm6.XGB.ht6 i) (0 + Lvm6.XGB.rndD i) Q := by
    rw [n14]
    exact hW.of_frame fun x hx1 hx2 ↦ hG4 x (by omega) (Or.inl (by omega))
  have hch1 : ∀ k < Lvm6.XGB.rndD i, rdE2 s1.M (F.ch i k) = ((rs.map fun r ↦ (r.α, r.β)).getD k (0, 0)).1 ∧
      rdE2 s1.M (F.ch i k + 2) = ((rs.map fun r ↦ (r.α, r.β)).getD k (0, 0)).2 := fun k hk ↦ by
    obtain ⟨c1, c2⟩ := hcF k hk
    rw [rdE2_of_frame (hG4 _ c1 (Or.inl (by omega))) (hG4 _ (by omega) (Or.inl (by omega))),
      rdE2_of_frame (hG4 _ (by omega) (Or.inl (by omega))) (hG4 _ (by omega) (Or.inl (by omega)))]
    exact hch k hk
  obtain ⟨t1, t2, t3, t4, -, t6⟩ := Lvm6.Subfield32.X.trIR_sem I hh64 (m := 0) (j := Lvm6.XGB.rndD i) (bf := Lvm6.XGB.bfD i) (ch := F.ch i)
    (tb := Lvm6.XGB.tbD i) (tS := Lvm6.XGB.tSD i) (rs.map fun r ↦ (r.α, r.β)) Q s1 hG1 (by omega)
    (fun k hk ↦ ⟨(n5 k hk).1, by have := (n5 k hk).2.1; omega, by have := (n5 k hk).2.1; omega⟩)
    (fun k hk ↦ ⟨(hcF k hk).1, by have := (hcF k hk).2; omega⟩) n6
    (fun k hk k' hk1 hk2 ↦ Or.inl (le_trans (hcF k hk).2 (n5 k' hk2).2.2)) l8 l9 (Or.inl n10) (by omega)
    (by omega) (by omega) (by omega) n8 hW1 hch1
  rw [← htr] at t1 t2 t3 t4 t6
  have hM0 : 2 ^ 36 ≤ (semXIR I tr s).M.size := by rw [size_sem]; exact hsz
  refine Lvm6.Subfield32.XGB.lvRun_post I i ⟨tr, Lvm6.Subfield32.Desc.gsD i, Lvm6.XGB.BD i, Lvm6.XGB.colBD i, Lvm6.XGB.strD i⟩ s s1 rfl hh64
    (fun x ↦ (∀ k, 1 ≤ k → k ≤ Lvm6.XGB.rndD i → x < Lvm6.XGB.bfD i k ∨ Lvm6.XGB.bfD i k + bsz (Lvm6.XGB.ht6 i) 0 (Lvm6.XGB.rndD i) k ≤ x) ∧
      (x < Lvm6.XGB.tbD i ∨ Lvm6.XGB.tbD i + 2 * Lvm6.XGB.rndD i ≤ x) ∧ (x < Lvm6.XGB.tSD i ∨ Lvm6.XGB.tSD i + 2 * Lvm6.XGB.rndD i ≤ x))
    hG2 hG3 (fun x hx hlx ↦ hG4 x hx (Or.inl (by have := n9; omega))) t1 t2 t3 t4
    (fun x hx ho ↦ t6 x hx ho.1 ho.2.1 ho.2.2)
    (fun x (hx1 : Lvm6.XGB.colBD i ≤ x) _ ↦ ⟨fun k k1 k2 ↦ Or.inr (by have := (n7 k k2 k1).2; omega), Or.inr (by omega),
      Or.inr (by omega)⟩) (show regs ≤ Lvm6.XGB.colBD i by omega)
    (fun x hx ↦ ⟨fun k k1 k2 ↦ Or.inl (by have := (n7 k k2 k1).1; omega), Or.inl (by omega), Or.inl (by omega)⟩)
    (fun k hk ↦ by have := (n5 k hk).2.1; omega) n17 l1 l4 l2 l3 l5 l6 l7 l8 l9 n12
    (fun hL' ↦ Lvm6.Subfield32.XGB.grpsOK h1 h3 _ hM0 t2 hL') n2 n3

theorem lvRun_size (I : Array Word) (Lv : ℕ → LevelX) (s₀ : St) : ∀ j, (Lvm6.Subfield32.XGB.lvRun I Lv s₀ j).M.size = s₀.M.size
  | 0 => rfl
  | j + 1 => by simp only [Lvm6.Subfield32.XGB.lvRun, size_sem]; exact Lvm6.Subfield32.XGB.lvRun_size I Lv s₀ j

theorem glueRun (I : Array Word) (F : FrontA) (hF : Lvm6.XGB.CellsOK F) {i : ℕ} (h1 : 1 ≤ i) (hi : i < 2) {h : ℕ}
    (hh : Lvm6.XGB.ht6 i = h) (hh64 : h ≤ 64) (s₀ s : St) (hA : Agree s₀ s Lvm6.XGB.bDep) (hI : Inv s.M) (hsz : 2 ^ 36 ≤ s.M.size)
    {Tc' : Lvm6.Subfield32.X.CT E2 (Lvm6.XGB.rndD (i + 1))} (hsrc : ColsRepN (2 ^ Lvm6.XGB.kapD (i + 1) - 1 + Lvm6.XGB.rndD (i + 1)) (2 * 2 ^ Lvm6.XGB.rndD (i + 1))
      (fun q x ↦ rdK s.M (Lvm6.XGB.colBD (i + 1) + Lvm6.XGB.strD (i + 1) * q + x)) Tc')
    {hv : List E2} (hhi : SclOK s₀.M (F.hi i) (Lvm6.XGB.rndD i) hv) {rs : List (Rnd E2)} {Q : Wd E2 (2 ^ h) (0 + Lvm6.XGB.rndD i)}
    (hW : HoldsW s₀.M (Lvm6.XGB.wB6 i) h (0 + Lvm6.XGB.rndD i) Q) (hch : Lvm6.XGB.ChOK s₀.M (F.ch i) (Lvm6.XGB.rndD i) rs)
    (hL : Lvm6.Subfield32.Desc.LvD F i = ⟨(Lvm6.Subfield32.Desc.LvD F i).tr, Lvm6.Subfield32.Desc.gsD i, Lvm6.XGB.BD i, Lvm6.XGB.colBD i, Lvm6.XGB.strD i⟩)
    (htrE : (Lvm6.Subfield32.Desc.LvD F i).tr = .seq (glueIR (Lvm6.XGB.kapD (i + 1)) (Lvm6.XGB.rndD (i + 1)) (Lvm6.XGB.rndD i) (Lvm6.XGB.colBD (i + 1)) (Lvm6.XGB.strD (i + 1)) (F.hi i)
      (Lvm6.XGB.colBD i) (Lvm6.XGB.strD i)) (Lvm6.Subfield32.Desc.trIR (Lvm6.XGB.ht6 i) 0 (Lvm6.XGB.rndD i) (Lvm6.XGB.bfD i) (F.ch i) (Lvm6.XGB.tbD i) (Lvm6.XGB.tSD i))) :
    Lvm6.Subfield32.XGB.LvRun I i (Lvm6.Subfield32.Desc.LvD F i) s h (Lvm6.XGB.dD i) (Lvm6.XGB.tbD i) (Lvm6.XGB.tSD i) 0 (Lvm6.XGB.rndD i) (Lvm6.XGB.ncD i) (2 * 2 ^ Lvm6.XGB.rndD i) Lvm6.XGB.bDep (Lvm6.Subfield32.Deployed.domE h hh64) rs Q
      (candC (Lvm6.XGB.kapD i) Tc' hv) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, n15, n16, -⟩ := Lvm6.Subfield32.XGB.num h1 (by omega)
  have hw0 : Lvm6.XGB.wB6 0 = 134217728 := rfl
  have hreg : regs = 256 := rfl
  have hb18 : Lvm6.XGB.bDep = 5600000000 := rfl
  have hhi' : SclOK s.M (F.hi i) (Lvm6.XGB.rndD i) hv := by
    have := hF.2.1 i hi
    exact hhi.agree hA this.1 (by omega)
  obtain ⟨g1, g2, g3, g4⟩ := Lvm6.XGB.glueD I F hF hi s hI hsz hsrc hhi'
  subst hh
  exact Lvm6.Subfield32.XGB.lvRunD I F hF h1 (by omega) (Lvm6.Subfield32.Desc.LvD F i) hL rfl hh64 s _ hsz _ htrE rfl g3 g4 g1 g2
    (hW.of_frame fun x hx1 hx2 ↦ hA x (by omega) (by omega))
    (hch.agree hA fun k hk ↦ by have := hF.1 i (by omega) k hk; omega)

end Lvm6.Subfield32.XGB

end ScopeSubfield32GlueFXBInd

section ScopeSubfield32GlueXBInd















set_option autoImplicit false
set_option maxRecDepth 8000
set_option autoImplicit false

namespace Lvm6.Subfield32.XB
open Lvm6.XB

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner

open LeanVM.Protocol.Compile (Ev)

open Lvm6.X

noncomputable def midB0 : MidLvS E2 Lvm6.Subfield32.Deployed.WtE (2 ^ 25) 6 (2 ^ 24) 4 := Lvm6.Subfield32.Deployed.midB0L

theorem ladB_eq : Lvm6.Subfield32.Deployed.ladB = .mid Lvm6.Subfield32.XB.midB0 (.mid Lvm6.Subfield32.Deployed.midB1 (.fin Lvm6.Subfield32.Deployed.finB)) := rfl

theorem grpsOKB0 {M₀ : Mem} (C₀ : ℕ → ℕ → BF64) {sz : ℕ} (hsz : 2 ^ 36 ≤ sz)
    (hT : TabW M₀ 6 0 (XGB.tbD 0) (XGB.tSD 0) (XGB.bfD 0) 6)
    (hL : ∀ r < 6, (Lvm6.Subfield32.X.sbList M₀ (XGB.ht6 0 + 1) (XGB.ht6 0) (dB 0) (XGB.tSD 0) r
      (Lvm6.Subfield32.X.colsL M₀ (XGB.ht6 0 + 1) (XGB.ht6 0) (dB 0) (XGB.tbD 0) (XGB.tSD 0) C₀ r)).length = dB 0 + 3) :
    Lvm6.Subfield32.X.GrpsOK M₀ (XGB.ht6 0 + 1) (XGB.ht6 0) (XGB.BD 0) (XGB.colBD 0) (XGB.strD 0) (dB 0) (XGB.tbD 0) (XGB.tSD 0) C₀ ncB0 sz
      Lvm6.Subfield32.Desc.gsB0 0 := by
  have hbf : ∀ k ≤ 6, XGB.bfD 0 k < 2 ^ 64 := fun k hk ↦ by interval_cases k <;> decide +kernel
  have hL' : ∀ r j, r + j < 6 → (Lvm6.Subfield32.X.sbList M₀ (XGB.ht6 0 + 1) (XGB.ht6 0) (dB 0) (XGB.tSD 0) (r + j)
      (Lvm6.Subfield32.X.colsL M₀ (XGB.ht6 0 + 1) (XGB.ht6 0) (dB 0) (XGB.tbD 0) (XGB.tSD 0) C₀ (r + j))).length = dB 0 + 3 :=
    fun r j h ↦ hL (r + j) h
  simp only [Lvm6.Subfield32.Desc.gsB0, Lvm6.Subfield32.X.GrpsOK]
  refine ⟨?_, ?_, ?_, ?_, ?_, trivial⟩ <;>
    refine Lvm6.Subfield32.X.grpOK_of hT hbf (by norm_num) rfl rfl rfl (by decide) (by decide) (le_trans (by decide) hsz)
      (by decide) (fun j hj ↦ ?_) (fun j hj ↦ hL' _ _ (by simp only [Lvm6.Subfield32.Desc.grpB0] at hj ⊢; omega)) <;>
    simp only [Lvm6.Subfield32.Desc.grpB0] at hj <;> interval_cases j <;> decide +kernel

theorem numB0 :
    (∀ k ≤ 6, regs ≤ XGB.bfD 0 k ∧ XGB.bfD 0 k + bsz 25 0 6 k ≤ 2 ^ 36 ∧ XGB.wB6 0 + 1073741824 ≤ XGB.bfD 0 k ∧
      XGB.bfD 0 k + bsz 25 0 6 k ≤ XGB.colBD 0) ∧
    (∀ k ≤ 6, ∀ k' ≤ 6, k ≠ k' → XGB.bfD 0 k + bsz 25 0 6 k ≤ XGB.bfD 0 k' ∨
      XGB.bfD 0 k' + bsz 25 0 6 k' ≤ XGB.bfD 0 k) ∧
    (∀ k ≤ 6, (XGB.tbD 0 + 2 * 6 ≤ XGB.bfD 0 k ∨ XGB.bfD 0 k + bsz 25 0 6 k ≤ XGB.tbD 0) ∧
      (XGB.tSD 0 + 2 * 6 ≤ XGB.bfD 0 k ∨ XGB.bfD 0 k + bsz 25 0 6 k ≤ XGB.tSD 0)) ∧
    XGB.wB6 0 + 1073741824 ≤ XGB.tbD 0 ∧ XGB.tbD 0 + 2 * 6 ≤ XGB.tSD 0 ∧ XGB.tSD 0 + 2 * 6 ≤ XGB.colBD 0 ∧
    regs ≤ XGB.wB6 0 ∧ (Lvm6.Subfield32.Desc.gsB0.map GroupX.nr).sum = 6 ∧ 128 ≤ ncB0 6 := by
  decide +kernel

theorem rep_start_0B {Tc : Lvm6.Subfield32.X.CT E2 (0 + 4)} {U : Lvm6.Whir.Tup E2 (0 + 4)} (hR : Lvm6.Subfield32.X.RepT (2 ^ 11 - 1 + 4) Tc U)
    (hi : List E2) : Lvm6.Subfield32.X.RepT (dB 0) (candC (XGB.kapD 0) Tc hi) (Lvm6.Subfield32.XB.midB0.L.cand hi U) :=
  Lvm6.Subfield32.X.rep_cand (ko := 14) (ℓ := 6) (h := 25) (κ' := 11) (ℓ' := 4) (h' := 24) (kq := 4) (t := 22) (c := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hR hi

theorem midB0_word_take (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) :
    Lvm6.Subfield32.XB.midB0.word (cs.take (Lvm6.Subfield32.XB.midB0.i + 1)) = Lvm6.Subfield32.Deployed.wordE true 0 (0 + 6) 25 cs := by
  funext u p
  show Lvm6.Subfield32.Deployed.wordE true 0 (0 + 6) 25 (cs.take 1) u p = Lvm6.Subfield32.Deployed.wordE true 0 (0 + 6) 25 cs u p
  simp only [Lvm6.Subfield32.Deployed.wordE, List.getElem?_take, Nat.zero_lt_one, ite_true]

theorem lvRunD_0B (I : Array Word) (F : FrontA) (hF : XGB.CellsOK F) (L : LevelX)
    (hL : L = ⟨L.tr, Lvm6.Subfield32.Desc.gsB0, XGB.BD 0, XGB.colBD 0, XGB.strD 0⟩) (s s1 : St) (hsz : 2 ^ 36 ≤ s.M.size) (G : XIR)
    (htrE : L.tr = .seq G (Lvm6.Subfield32.Desc.tr0IRB 25 (XGB.wB6 0) (XGB.bfD 0) (F.ch 0) (XGB.tbD 0) (XGB.tSD 0))) (hs1e : semXIR I G s = s1)
    (hG1 : Inv s1.M) (hG2 : s1.o = s.o) {Tc : Lvm6.Subfield32.X.CT E2 0}
    (hG3 : ColsRep (dB 0) (fun q x ↦ rdK s1.M (XGB.colBD 0 + XGB.strD 0 * q + x)) Tc)
    (hG4 : ∀ x, regs ≤ x → (x < XGB.colBD 0 ∨ XGB.colBD 0 + 2 * XGB.strD 0 ≤ x) → rd s1.M x = rd s.M x)
    {cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)} {rs : List (Rnd E2)}
    (hrows : ∃ (row : ℕ → List BF64) (c : ℕ × ℕ × LeanVM.Protocol.Compile.Word), c.1 = 25 ∧
      (∀ p < 2 ^ 25, c.2.2 p = row p) ∧
      Lvm6.Subfield32.Deployed.wordE true 0 (0 + 6) 25 [c] = Lvm6.Subfield32.Deployed.wordE true 0 (0 + 6) 25 cs ∧
      ∀ p < 2 ^ 25, ∀ t < 32, rdK s.M (XGB.wB6 0 + 32 * p + t) = (row p).getD t 0)
    (hch : XGB.ChOK s.M (F.ch 0) 6 rs) :
    Lvm6.Subfield32.XGB.LvRun I 0 L s 25 (dB 0) (XGB.tbD 0) (XGB.tSD 0) 0 6 ncB0 128 0 (Lvm6.Subfield32.Deployed.domE 25 (by norm_num)) rs
      (Lvm6.Subfield32.XB.midB0.word (cs.take (Lvm6.Subfield32.XB.midB0.i + 1))) Tc := by
  have htr : semXIR I L.tr s = semXIR I (Lvm6.Subfield32.Desc.tr0IRB 25 (XGB.wB6 0) (XGB.bfD 0) (F.ch 0) (XGB.tbD 0) (XGB.tSD 0)) s1 := by
    rw [htrE, semXIR_seq, hs1e]
  obtain ⟨tr, gs, B, colB, str⟩ := L
  cases hL
  have hw0 : XGB.wB6 0 = 134217728 := rfl
  have hreg : regs = 256 := rfl
  have e32 : (2 : ℕ) ^ 36 = 68719476736 := by norm_num
  have e64 : (2 : ℕ) ^ 64 = 18446744073709551616 := by norm_num
  have hc0 : XGB.colBD 0 = 33500000000 := rfl
  have hs0 : XGB.strD 0 = 33554432 := by norm_num [XGB.strD, XGB.ht6]
  have e43 : 32 * 2 ^ 25 = 1073741824 := by norm_num
  obtain ⟨n1, n2, n3, -, n5, n6, -, -, -⟩ := Lvm6.Subfield32.XB.numB0
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, -, -, -⟩ := layB0
  have hs1 : s1.M.size = s.M.size := by
    have := congrArg (fun t : St ↦ t.M.size) htr
    simp only [size_sem] at this
    exact this.symm
  have hcF : ∀ k < 6, regs ≤ F.ch 0 k ∧ F.ch 0 k + 4 ≤ XGB.wB6 0 := fun k hk ↦
    hF.1 0 (by norm_num) k hk
  obtain ⟨row, c, hc1, hcr, hweq, hrow⟩ := hrows
  have hrow1 : ∀ p < 2 ^ 25, ∀ t < 32, rdK s1.M (XGB.wB6 0 + 32 * p + t) = (row p).getD t 0 := fun p hp t ht ↦ by
    rw [← hrow p hp t ht]
    simp only [rdK]
    rw [hG4 _ (by omega) (Or.inl (by omega))]
  have hch1 : ∀ k < 6, rdE2 s1.M (F.ch 0 k) = ((rs.map fun r ↦ (r.α, r.β)).getD k (0, 0)).1 ∧
      rdE2 s1.M (F.ch 0 k + 2) = ((rs.map fun r ↦ (r.α, r.β)).getD k (0, 0)).2 := fun k hk ↦ by
    obtain ⟨c1, c2⟩ := hcF k hk
    rw [rdE2_of_frame (hG4 _ c1 (Or.inl (by omega))) (hG4 _ (by omega) (Or.inl (by omega))),
      rdE2_of_frame (hG4 _ (by omega) (Or.inl (by omega))) (hG4 _ (by omega) (Or.inl (by omega)))]
    exact hch k hk
  obtain ⟨t1, t2, t3, t4, -, t6⟩ := Lvm6.Subfield32.XB.tr0IRB_sem I (h := 25) (by norm_num) (base := XGB.wB6 0) (bf := XGB.bfD 0)
    (ch := F.ch 0) (tb := XGB.tbD 0) (tS := XGB.tSD 0) (rs.map fun r ↦ (r.α, r.β)) s1 hG1 (by omega)
    (by rw [e43, hw0]; norm_num) (Or.inl (by rw [e43]; exact (n1 0 (by norm_num)).2.2.1)) row hrow1
    (cs := [c]) rfl hc1 hcr
    (fun k hk ↦ ⟨(n1 k hk).1, by have := (n1 k hk).2.1; omega, by have := (n1 k hk).2.1; omega⟩)
    (fun k hk ↦ ⟨(hcF k hk).1, by have := (hcF k hk).2; omega⟩) n2
    (fun k hk k' hk' ↦ Or.inl (by have := (hcF k hk).2; have := (n1 k' hk').2.2.1; omega)) l8 l9 (Or.inl n5)
    (by omega) (by omega) (by omega) (by omega) n3 hch1
  rw [hweq, ← Lvm6.Subfield32.XB.midB0_word_take cs] at t1
  rw [← htr] at t1 t2 t3 t4 t6
  have hM0 : 2 ^ 36 ≤ (semXIR I tr s).M.size := by rw [size_sem]; exact hsz
  refine Lvm6.Subfield32.XGB.lvRun_post I 0 ⟨tr, Lvm6.Subfield32.Desc.gsB0, XGB.BD 0, XGB.colBD 0, XGB.strD 0⟩ s s1 (h := 25) rfl (by norm_num)
    (fun x ↦ (∀ k ≤ 6, x < XGB.bfD 0 k ∨ XGB.bfD 0 k + bsz 25 0 6 k ≤ x) ∧
      (x < XGB.tbD 0 ∨ XGB.tbD 0 + 2 * 6 ≤ x) ∧ (x < XGB.tSD 0 ∨ XGB.tSD 0 + 2 * 6 ≤ x))
    hG2 hG3 (fun x _ hlx ↦ absurd hlx (Nat.not_lt_zero x)) t1 t2 t3 t4
    (fun x hx ho ↦ t6 x hx ho.1 ho.2.1 ho.2.2)
    (fun x (hx1 : XGB.colBD 0 ≤ x) _ ↦ ⟨fun k hk ↦ Or.inr (by have := (n1 k hk).2.2.2; omega), Or.inr (by omega),
      Or.inr (by omega)⟩) (show regs ≤ XGB.colBD 0 by omega) (fun x hx ↦ absurd hx (Nat.not_lt_zero x))
    (fun k hk ↦ by have := (n1 k hk).2.1; omega) (by norm_num) l1 l4 l2 l3 l5 l6 l7 l8 l9 (Nat.zero_le _)
    (fun hL' ↦ Lvm6.Subfield32.XB.grpsOKB0 _ hM0 t2 hL') Lvm6.Subfield32.XB.numB0.2.2.2.2.2.2.2.1 Lvm6.Subfield32.XB.numB0.2.2.2.2.2.2.2.2

theorem decDB_of_rep {Tc : Lvm6.Subfield32.X.CT E2 (0 + 6)} {U : Lvm6.Whir.Tup E2 (0 + 6)} (hR : Lvm6.Subfield32.X.RepT (2 ^ 15 - 1 + 6) Tc U)
    (x : ℕ) : Lvm6.Subfield32.Deployed.plainDecDB U x =
      (Tc (fun i ↦ x.testBit (15 + i)) (bitsToNat fun i : Fin 15 ↦ x.testBit i)).re := by
  have hR' : ∀ u, U u = ∑ j : Fin (2 ^ 15 - 1 + 6 + 1), Polynomial.C (Tc u j) * (novM Lvm6.Subfield32.point j : Polynomial E2) := hR
  set u : Fin (0 + 6) → Bool := fun i ↦ x.testBit (15 + i)
  have hs : ∑ j ∈ range (2 ^ 15 + 6), Polynomial.C (Tc u j) * (novM Lvm6.Subfield32.point j : Polynomial E2) =
      ∑ j ∈ range (2 ^ 15 + 6), Polynomial.C (Tc u j) * Lvm6.Subfield32.Deployed.novelF j :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [Lvm6.Subfield32.X.novM_eq_novelF (F := E2) (lt_of_lt_of_le (mem_range.1 hj) (by norm_num))]
  simp only [Lvm6.Subfield32.Deployed.plainDecDB]
  rw [hR' u, Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ Polynomial.C (Tc u j) * (novM Lvm6.Subfield32.point j : Polynomial E2))
    (2 ^ 15 - 1 + 6 + 1), show 2 ^ 15 - 1 + 6 + 1 = 2 ^ 15 + 6 by norm_num, hs,
    Lvm6.Subfield32.X.lowMsgF_sum_novelF (by norm_num) (by norm_num)]

def FinOutB (fin : XIR) (L0 : LevelX) (n₀ : ℕ) : Prop :=
  ∀ (I : Array Word) (s : St) (U : Whir.Tup E2 (0 + 6)), Lvm6.Subfield32.X.RepAt s.M L0 (2 ^ 15 - 1 + 6) n₀ U → Inv s.M →
    s.o = #[] → 2 ^ 36 ≤ s.M.size →
    Inv (semXIR I fin s).M ∧ (semXIR I fin s).o = #[] ∧ HeapHoldsB (semXIR I fin s).M (Lvm6.Subfield32.Deployed.decDB U)

theorem finOutB (F : FrontA) : Lvm6.Subfield32.XB.FinOutB finXB (Lvm6.Subfield32.Desc.LvB F 0) 128 := by
  intro I s U ⟨Tc, hR, hC⟩ hI hO hsz
  have hc0 : XGB.colBD 0 = 33500000000 := rfl
  have hs0 : XGB.strD 0 = 33554432 := by norm_num [XGB.strD, XGB.ht6]
  have hst : laneStrideB = 32768 := rfl
  have hhs : halfStrideB = 32768 := rfl
  have hcb : colB6 = 67108864 := rfl
  have hreg : regs = 256 := rfl
  have e64 : (2 : ℕ) ^ 64 = 18446744073709551616 := by norm_num
  have e32 : (2 : ℕ) ^ 36 = 68719476736 := by norm_num
  have hsrc : ∀ m, 58 ≤ m → m < 58 + 4 → regs ≤ XGB.colBD 0 + XGB.strD 0 * (2 * m) ∧
      XGB.colBD 0 + XGB.strD 0 * (2 * m) + laneStrideB < 2 ^ 64 ∧
      (XGB.colBD 0 + XGB.strD 0 * (2 * m) + laneStrideB ≤ colB6 + 58 * laneStrideB ∨
        colB6 + (58 + 4) * laneStrideB ≤ XGB.colBD 0 + XGB.strD 0 * (2 * m)) :=
    fun m hm1 hm2 ↦ by rw [hs0]; omega
  obtain ⟨f1, -, f3, f4⟩ := finIRB_sem I 58 4 (fun m ↦ XGB.colBD 0 + XGB.strD 0 * (2 * m)) hsrc 4 le_rfl s hI
    (by omega) (by omega)
  refine ⟨f3, f4.trans hO, fun w hw1 hw2 ↦ ?_⟩
  have hs : 0 < laneStrideB := by simp only [laneStrideB]; norm_num
  have hwlo : 58 * laneStrideB ≤ w := by rw [hhs] at hw1; rw [hst]; exact hw1
  have hwhi : w < 62 * laneStrideB := by rw [hhs] at hw2; rw [hst]; exact hw2
  have hm1 : 58 ≤ w / laneStrideB := (Nat.le_div_iff_mul_le hs).2 hwlo
  have hm2 : w / laneStrideB < 58 + 4 := (Nat.div_lt_iff_lt_mul hs).2 hwhi
  have hw' : w = w / laneStrideB * laneStrideB + w % laneStrideB := by
    rw [Nat.mul_comm]; exact (Nat.div_add_mod w laneStrideB).symm
  generalize w / laneStrideB = m at hm1 hm2 hw'
  generalize hr' : w % laneStrideB = r at hw'
  have hr : r < laneStrideB := by rw [← hr']; exact Nat.mod_lt _ hs
  subst hw'
  rw [← Nat.add_assoc, show finXB = finIRB 58 (fun m ↦ XGB.colBD 0 + XGB.strD 0 * (2 * m)) 4 from rfl,
    f1 m hm1 hm2 r hr]
  show _ = (K.lane (Lvm6.Subfield32.Deployed.decDB U (m * laneStrideB + r))).toBitVec
  let u : Fin (0 + 6) → Bool := fun i ↦ m.testBit i
  have hu : bitsToNat u = m := bitsToNat_testBit (κ := 0 + 6) (by norm_num; omega)
  have e1 : (fun i : Fin (0 + 6) ↦ (m * laneStrideB + r).testBit (15 + i)) = u := funext fun i ↦ by
    rw [show 15 + (i : ℕ) = i + 15 by omega, ← Nat.testBit_div_two_pow,
      show (m * laneStrideB + r) / 2 ^ 15 = m by rw [hst]; omega]
  have e2 : bitsToNat (fun i : Fin 15 ↦ (m * laneStrideB + r).testBit i) = r := by
    have : (fun i : Fin 15 ↦ (m * laneStrideB + r).testBit i) = fun i : Fin 15 ↦ r.testBit i := funext fun i ↦ by
      have hr' : (m * laneStrideB + r) % 2 ^ 15 = r := by rw [hst]; omega
      conv_rhs => rw [← hr']
      rw [Nat.testBit_mod_two_pow, decide_eq_true i.isLt, Bool.true_and]
    rw [this]
    exact bitsToNat_testBit (by rw [hst] at hr; omega)
  have hc := hC u 0 (by rw [hu]; show 2 * m + 0 < 128; omega) r (by rw [hst] at hr; norm_num; omega)
  rw [hu, coord0_E2] at hc
  have hc2 : rdK s.M (XGB.colBD 0 + XGB.strD 0 * (2 * m) + r) = (Tc u r).re := hc
  rw [Lvm6.Subfield32.Deployed.decDB, Lvm6.Subfield32.XB.decDB_of_rep hR, e1, e2]
  exact congrArg BF64.toBitVec hc2

structure FrontHeapB (F : FrontA) (M : Mem) (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word))
    (rs0 : List (Rnd E2)) (o0 : TailOut2 E2 Lvm6.Subfield32.XB.midB0.L.ko Lvm6.Subfield32.XB.midB0.L.t (2 ^ 25)) (rs1 : List (Rnd E2))
    (o1 : TailOut2 E2 Lvm6.Subfield32.Deployed.midB1.L.ko Lvm6.Subfield32.Deployed.midB1.L.t (2 ^ 24))
    (rs2 : List (Rnd E2)) (sc : List E2) : Prop where
  rows0 : ∃ (row : ℕ → List BF64) (c : ℕ × ℕ × LeanVM.Protocol.Compile.Word), c.1 = 25 ∧
    (∀ p < 2 ^ 25, c.2.2 p = row p) ∧
    Lvm6.Subfield32.Deployed.wordE true 0 (0 + 6) 25 [c] = Lvm6.Subfield32.Deployed.wordE true 0 (0 + 6) 25 cs ∧
    ∀ p < 2 ^ 25, ∀ t < 32, rdK M (XGB.wB6 0 + 32 * p + t) = (row p).getD t 0
  w1 : HoldsW M (XGB.wB6 1) 24 (0 + 4) (Lvm6.Subfield32.Deployed.midB1.word (cs.take (Lvm6.Subfield32.Deployed.midB1.i + 1)))
  w2 : HoldsW M (XGB.wB6 2) 24 (0 + 4) (Lvm6.Subfield32.Deployed.finB.word (cs.take (Lvm6.Subfield32.Deployed.finB.i + 1)))
  ch0 : XGB.ChOK M (F.ch 0) 6 rs0
  ch1 : XGB.ChOK M (F.ch 1) 4 rs1
  ch2 : XGB.ChOK M (F.ch 2) 4 rs2
  hi0 : SclOK M (F.hi 0) 6 o0.hi
  hi1 : SclOK M (F.hi 1) 4 o1.hi
  sc : SclOK M F.s (2 ^ 7 + 4) sc

def MachB (I : Array Word) (Lv : ℕ → LevelX) (n₀ b : ℕ) (s₀ : St)
    (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) (l : List Ev) : Prop :=
  ∀ rs0 o0 l1 rs1 o1 l2 rs2 sc,
    Lvm6.Subfield32.XGB.RunMidS Lvm6.Subfield32.XB.midB0 l rs0 o0 l1 → Lvm6.Subfield32.XGB.RunMidS Lvm6.Subfield32.Deployed.midB1 l1 rs1 o1 l2 → Lvm6.Subfield32.XGB.RunFinS Lvm6.Subfield32.Deployed.finB l2 rs2 sc →
    Lvm6.Subfield32.XGB.FinIn I 2 (Lv 2) b (Lvm6.Subfield32.XGB.lvRun I Lv s₀ 0) Lvm6.Subfield32.Deployed.finB (2 * 2 ^ 4) cs rs2 sc ∧
    Lvm6.Subfield32.XGB.GlueIn I 1 (Lv 1) (Lv 2) s₀ b b (Lvm6.Subfield32.XGB.lvRun I Lv s₀ 1) Lvm6.Subfield32.Deployed.midB1 Lvm6.Subfield32.Deployed.finB.Fv.d (2 * 2 ^ 4) (2 * 2 ^ 4) cs rs1 o1 ∧
    Lvm6.Subfield32.XGB.GlueIn I 0 (Lv 0) (Lv 1) s₀ b 0 (Lvm6.Subfield32.XGB.lvRun I Lv s₀ 2) Lvm6.Subfield32.XB.midB0 Lvm6.Subfield32.Deployed.midB1.L.d (2 * 2 ^ 4) n₀ cs rs0 o0

theorem chainDB (I : Array Word) (Lv : ℕ → LevelX) (n₀ b : ℕ) (s₀ : St) (cl : StackClaim6)
    (hma : cl.Multiaffine 21) (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) (l : List Ev)
    (hs : OpenSemS Lvm6.Subfield32.Deployed.WtE chalE2T Lvm6.Subfield32.Deployed.ladB (Lvm6.Subfield32.Deployed.w₀B cl) cl.2 (1055113 - 6) cs l) (hM : Lvm6.Subfield32.XB.MachB I Lv n₀ b s₀ cs l) :
    ∃ U : Tup E2 (0 + 6), DegLE (2 ^ 15 - 1 + 6) U ∧
      1055113 - 6 ≤ (agree (Lvm6.Subfield32.Deployed.domE 25 (by norm_num)) U (Lvm6.Subfield32.Deployed.wordE true 0 (0 + 6) 25 cs)).card ∧
      Lvm6.Subfield32.Deployed.WtE.den (Lvm6.Subfield32.Deployed.w₀B cl) U = cl.2 ∧ Lvm6.Subfield32.X.RepAt (Lvm6.Subfield32.XGB.lvRun I Lv s₀ 3).M (Lv 0) (2 ^ 15 - 1 + 6) n₀ U ∧
      Inv (Lvm6.Subfield32.XGB.lvRun I Lv s₀ 3).M ∧ (Lvm6.Subfield32.XGB.lvRun I Lv s₀ 3).o = s₀.o := by
  have hok := Lvm6.Subfield32.Deployed.ladB_ok'
  rw [Lvm6.Subfield32.XB.ladB_eq] at hok hs
  obtain ⟨k0, k1, k2⟩ := hok
  have hw0 : Lvm6.Subfield32.XB.midB0.WOK (Lvm6.Subfield32.Deployed.w₀B cl) := ⟨rfl, Lvm6.Subfield32.Deployed.MA_w₀B cl hma⟩
  obtain ⟨rs0, a0, b0, e0, hr0, hG0, o0, c0, l1, f0, ho0, htf0, hs1⟩ := hs
  obtain ⟨rs1, a1, b1, e1, hr1, hG1, o1, c1, l2, f1, ho1, htf1, hs2⟩ := hs1
  obtain ⟨rs2, a2, b2, e2, hr2, hG2, sc, c2, d2, f2, hsc, hA2, hC2⟩ := hs2
  obtain ⟨m2, m1, m0⟩ := hM rs0 o0 l1 rs1 o1 l2 rs2 sc
    ⟨a0, c0, by rw [e0, f0], hr0, ho0⟩ ⟨a1, c1, by rw [e1, f1], hr1, ho1⟩
    ⟨a2, c2, d2, by rw [e2, f2], hr2, hsc⟩
  have hw1 := k0.hglue _ hw0 rs0 o0
  have hw2 := k1.hglue _ hw1 rs1 o1
  have g0 : Agree s₀ (Lvm6.Subfield32.XGB.lvRun I Lv s₀ 0) b := fun _ _ _ ↦ rfl
  obtain ⟨U2, hU2, hA2', hW2, hR2, hI2, hO2, hF2⟩ := Lvm6.Subfield32.XGB.fin_step I 2 (Lv 2) (Lvm6.Subfield32.XGB.lvRun I Lv s₀ 0) Lvm6.Subfield32.Deployed.finB k2
    (fun _ ↦ rfl) (by show 1 ≤ 2 ^ 7 - 1 + 4; norm_num) _ _ cs hw2 rs2 sc hG2 hA2 hC2 m2
  have g1 : Agree s₀ (Lvm6.Subfield32.XGB.lvRun I Lv s₀ 1) b := g0.step hF2
  obtain ⟨U1, hU1, hA1', hW1, hR1, hI1, hO1, hF1⟩ := Lvm6.Subfield32.XGB.mid_step I 1 (Lv 1) (Lvm6.Subfield32.XGB.lvRun I Lv s₀ 1) Lvm6.Subfield32.Deployed.midB1 _ k1
    (fun _ ↦ rfl) (by show 1 ≤ 2 ^ (10 + 1) - 1 + 4; norm_num) _ _ cs hw1 rs1 o1 hG1 htf1 U2 hU2 hA2' hW2
    (m1 U2 hR2 g1 hI2)
  have g2 : Agree s₀ (Lvm6.Subfield32.XGB.lvRun I Lv s₀ 2) b := g1.step hF1
  obtain ⟨U0, hU0, hA0', hW0, hR0, hI0, hO0, -⟩ := Lvm6.Subfield32.XGB.mid_step I 0 (Lv 0) (Lvm6.Subfield32.XGB.lvRun I Lv s₀ 2) Lvm6.Subfield32.XB.midB0 _ k0
    (fun _ ↦ rfl) (by show 1 ≤ 2 ^ (14 + 1) - 1 + 6; norm_num) (Lvm6.Subfield32.Deployed.w₀B cl) cl.2 cs hw0 rs0 o0 hG0 htf0 U1 hU1 hA1'
    hW1 (m0 U1 hR1 g2 hI1)
  have e : Lvm6.Subfield32.XB.midB0.word (cs.take (Lvm6.Subfield32.XB.midB0.i + 1)) = Lvm6.Subfield32.Deployed.wordE true 0 (0 + 6) 25 cs := Lvm6.Subfield32.XB.midB0_word_take cs
  rw [e] at hA0'
  exact ⟨U0, hU0, hA0', hW0, hR0, hI0, hO0.trans (hO1.trans hO2)⟩

theorem mach_ofB (I : Array Word) (F : FrontA) (hF : XGB.CellsOK F) (s₀ : St) (hM : Inv s₀.M)
    (hsz : 2 ^ 36 ≤ s₀.M.size) (cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)) (l : List Ev)
    (hH : ∀ rs0 o0 l1 rs1 o1 l2 rs2 sc,
      Lvm6.Subfield32.XGB.RunMidS Lvm6.Subfield32.XB.midB0 l rs0 o0 l1 → Lvm6.Subfield32.XGB.RunMidS Lvm6.Subfield32.Deployed.midB1 l1 rs1 o1 l2 → Lvm6.Subfield32.XGB.RunFinS Lvm6.Subfield32.Deployed.finB l2 rs2 sc →
      Lvm6.Subfield32.XB.FrontHeapB F s₀.M cs rs0 o0 rs1 o1 rs2 sc) :
    Lvm6.Subfield32.XB.MachB I (Lvm6.Subfield32.Desc.LvB F) 128 XGB.bDep s₀ cs l := by
  intro rs0 o0 l1 rs1 o1 l2 rs2 sc r0 r1 r2
  have H := hH rs0 o0 l1 rs1 o1 l2 rs2 sc r0 r1 r2
  have hw0 : XGB.wB6 0 = 134217728 := rfl
  have hreg : regs = 256 := rfl
  have hb18 : XGB.bDep = 5600000000 := rfl
  have e32 : (2 : ℕ) ^ 36 = 68719476736 := by norm_num
  have e64 : (2 : ℕ) ^ 64 = 18446744073709551616 := by norm_num
  have hS : ∀ j, 2 ^ 36 ≤ (Lvm6.Subfield32.XGB.lvRun I (Lvm6.Subfield32.Desc.LvB F) s₀ j).M.size := fun j ↦ by rw [Lvm6.Subfield32.XGB.lvRun_size]; exact hsz
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, n15, n16, -⟩ := Lvm6.Subfield32.XGB.num (i := 2) (by norm_num) (by norm_num)
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, l12⟩ := XGB.layoutD (i := 2) (by norm_num)
    have hc2 : XGB.colBD 2 = 7500000000 := rfl
    have hs2 : XGB.strD 2 = 16777216 := by norm_num [XGB.strD, XGB.ht6]
    obtain ⟨hs1, hs2b⟩ := hF.2.2
    obtain ⟨a1, a2, a3, a4⟩ := startIR_cols I s₀ hM (κ := 7) (ℓ := 4) (sA := F.s) (colB := XGB.colBD 2)
      (str := XGB.strD 2) (by omega) hs1 (by norm_num [hs2]) (by omega) (by omega) (by omega) (Or.inr (by omega))
      H.sc
    refine ⟨XGB.tbD 2, XGB.tSD 2, XGB.ncD 2, fun _ x ↦ sc.getD x 0, Lvm6.Subfield32.XGB.rep_start_2 sc, ?_⟩
    exact Lvm6.Subfield32.XGB.lvRunD I F hF (i := 2) (by norm_num) (by norm_num) (Lvm6.Subfield32.Desc.LvB F 2) rfl rfl (by decide) s₀ _ hsz _ rfl rfl
      a3 a4 (fun u i' x hx ↦ a1 u i' x (by have : XGB.dD 2 = 2 ^ 7 - 1 + 4 := rfl; omega)) a2 H.w2 H.ch2
  · intro U ⟨Tc', hR', hcols⟩ hA hI
    exact ⟨XGB.tbD 1, XGB.tSD 1, XGB.ncD 1, candC (XGB.kapD 1) Tc' o1.hi, Lvm6.Subfield32.XGB.rep_start_1 hR' o1.hi,
      Lvm6.Subfield32.XGB.glueRun I F hF (i := 1) (by norm_num) (by norm_num) rfl (by decide) s₀ _ hA hI (hS 1) hcols H.hi1 H.w1
        H.ch1 rfl rfl⟩
  · intro U ⟨Tc', hR', hcols⟩ hA hI
    have hhb := (hF.2.1 0 (by norm_num)).2
    simp only [XGB.rndD] at hhb
    have hhi : SclOK (Lvm6.Subfield32.XGB.lvRun I (Lvm6.Subfield32.Desc.LvB F) s₀ 2).M (F.hi 0) 6 o0.hi :=
      H.hi0.agree hA (hF.2.1 0 (by norm_num)).1 (by omega)
    obtain ⟨g1, g2, g3, g4⟩ := glueDB0 I F hF _ hI (hS 2) hcols hhi
    obtain ⟨row, c, hc1, hcr, hweq, hrow⟩ := H.rows0
    refine ⟨XGB.tbD 0, XGB.tSD 0, ncB0, candC (XGB.kapD 0) Tc' o0.hi, Lvm6.Subfield32.XB.rep_start_0B hR' o0.hi, ?_⟩
    exact Lvm6.Subfield32.XB.lvRunD_0B I F hF (Lvm6.Subfield32.Desc.LvB F 0) rfl _ _ (hS 2) _ rfl rfl g3 g4 g1 g2
      ⟨row, c, hc1, hcr, hweq, fun p hp t ht ↦ by
        rw [← hrow p hp t ht]; simp only [rdK]; rw [hA _ (by omega) (by omega)]⟩
      (H.ch0.agree hA fun k hk ↦ by have := hF.1 0 (by norm_num) k hk; omega)

end Lvm6.Subfield32.XB

end ScopeSubfield32GlueXBInd

section ScopeSubfield32GlueXBFill









set_option autoImplicit false
set_option maxRecDepth 8000
set_option autoImplicit false

namespace Lvm6.Subfield32.XB
open Lvm6.XB

open RecursionFast Lvm Lvm.X Lvm.FS Lvm6.Whir

open LeanVM.Protocol.Compile (Ev VerifierProgram commits)

open LeanVM.Parameters (E E2 e2OfE)

open Lvm6.X

def tailsB : ℕ → List Op
  | 0 => Lvm6.Subfield32.Deployed.tailOps2 6 24 32 14 4 0 352
  | _ => Lvm6.Subfield32.Deployed.tailOps2 4 24 32 10 3 1 272

def opsB : List Op :=
  (List.replicate 6 roundOps).flatten ++ (Lvm6.Subfield32.XB.tailsB 0 ++
  ((List.replicate 4 roundOps).flatten ++ (Lvm6.Subfield32.XB.tailsB 1 ++
  ((List.replicate 4 roundOps).flatten ++ (List.replicate (2 ^ 7 + 4) .rd ++
    ([.smp] ++ ((.rd :: List.replicate (2 + 1) .smp) ++ [.opn 2])))))))

theorem opsDB_eq' : Lvm6.Subfield32.Deployed.opsDB = Lvm6.Subfield32.XB.opsB := rfl

def tlDB (i : ℕ) : ℕ := (Lvm6.Subfield32.XB.tailsB i).length

def baseDB : ℕ → ℕ
  | 0 => 0
  | i + 1 => Lvm6.Subfield32.XB.baseDB i + 7 * rndB i + Lvm6.Subfield32.XB.tlDB i

theorem NDB_eq : NDB = (opsOf (levsB P17B) (sched6B P17B)).length - Lvm6.Subfield32.XB.opsB.length :=
  Lvm6.XB.NDB_eq

def reqsB : List (ℕ × ℕ) :=
  ((List.range 3).flatMap fun i ↦ (List.range (rndB i)).flatMap fun k ↦
    [(NDB + Lvm6.Subfield32.XB.baseDB i + 7 * k + 5, FDep.ch i k), (NDB + Lvm6.Subfield32.XB.baseDB i + 7 * k + 6, FDep.ch i k + 2)]) ++
  ((List.range 2).flatMap fun i ↦ (List.range (rndB i)).map fun k ↦
    (NDB + Lvm6.Subfield32.XB.baseDB i + 7 * rndB i + k, FDep.hi i + 2 * k)) ++
  ((List.range 132).map fun k ↦ (NDB + Lvm6.Subfield32.XB.baseDB 2 + 7 * 4 + k, FDep.s + 2 * k))

def fillTabB : List (Bool × ℕ × ℕ) := Lvm6.Subfield32.XB.reqsB.flatMap fun r ↦ cpOf (srcsB.getD r.1 default) r.2

theorem fillTab_factsB : Lvm6.Subfield32.XB.fillTabB.all (cpOK 33554432 67108864) = true ∧
    sortedLt (Lvm6.Subfield32.XB.fillTabB.map fun e ↦ e.2.2) = true ∧ Lvm6.Subfield32.XB.reqsB.all reqOKB = true ∧ Lvm6.Subfield32.XB.fillTabB.length = 340 ∧
    0 < Lvm6.Subfield32.XB.opsB.length ∧ Lvm6.Subfield32.XB.opsB.length ≤ (opsOf (levsB P17B) (sched6B P17B)).length :=
  Lvm6.XB.fillTab_factsB

theorem fill_okB : Lvm6.Subfield32.XB.fillTabB.all (cpOK 33554432 67108864) = true ∧ (Lvm6.Subfield32.XB.fillTabB.map fun e ↦ e.2.2).Nodup ∧
    Lvm6.Subfield32.XB.reqsB.all reqOKB = true ∧ srcsB.length = (opsOf (levsB P17B) (sched6B P17B)).length ∧
    0 < Lvm6.Subfield32.XB.opsB.length ∧ Lvm6.Subfield32.XB.opsB.length ≤ (opsOf (levsB P17B) (sched6B P17B)).length ∧ Lvm6.Subfield32.XB.fillTabB.length = 340 := by
  obtain ⟨a, b, c, d, e, f⟩ := Lvm6.Subfield32.XB.fillTab_factsB
  exact ⟨a, nodup_of_sortedLt b, c, length_srcsOp _ _ _ _ _ _ _ _, e, f, d⟩

theorem n0_eqB {S : Scheme} {π : Proof} {L : Log} {h : List Ev} (hf : List.Forall₂ (EvSrcB S π L) srcsB h)
    {cl : StackClaim6} {N₀ : ℕ} {b : Bool} (hN : (Lvm6.Subfield32.Deployed.whirPB cl).after (h.drop N₀) = some (.ret b)) : N₀ = NDB := by
  have h1 := after_length _ (Lvm6.Subfield32.Deployed.whirPB_follows_opsDB cl) hN
  have h2 := hf.length_eq
  obtain ⟨-, -, -, h3, h4, h5, -⟩ := Lvm6.Subfield32.XB.fill_okB
  rw [List.length_drop] at h1
  rw [Lvm6.Subfield32.XB.opsDB_eq'] at h1
  rw [Lvm6.Subfield32.XB.NDB_eq]
  omega

def FrontSegB (M : Mem) (h : List Ev) : Prop :=
  ∀ rs0 o0 l1 rs1 o1 l2 rs2 sc,
    Lvm6.Subfield32.XGB.RunMidS Lvm6.Subfield32.XB.midB0 (h.drop NDB) rs0 o0 l1 → Lvm6.Subfield32.XGB.RunMidS Lvm6.Subfield32.Deployed.midB1 l1 rs1 o1 l2 →
    Lvm6.Subfield32.XGB.RunFinS Lvm6.Subfield32.Deployed.finB l2 rs2 sc →
    ChFB M 0 rs0 ∧ ChFB M 1 rs1 ∧ ChFB M 2 rs2 ∧
      HiFB M 0 o0.hi ∧ HiFB M 1 o1.hi ∧ SFB M sc

theorem mem_chB {i k : ℕ} (hi : i < 3) (hk : k < rndB i) :
    (NDB + Lvm6.Subfield32.XB.baseDB i + 7 * k + 5, FDep.ch i k) ∈ Lvm6.Subfield32.XB.reqsB ∧ (NDB + Lvm6.Subfield32.XB.baseDB i + 7 * k + 6, FDep.ch i k + 2) ∈ Lvm6.Subfield32.XB.reqsB := by
  unfold Lvm6.Subfield32.XB.reqsB
  constructor <;>
  exact List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi,
    List.mem_flatMap.2 ⟨k, List.mem_range.2 hk, by simp⟩⟩))))

theorem mem_hiB {i k : ℕ} (hi : i < 2) (hk : k < rndB i) :
    (NDB + Lvm6.Subfield32.XB.baseDB i + 7 * rndB i + k, FDep.hi i + 2 * k) ∈ Lvm6.Subfield32.XB.reqsB := by
  unfold Lvm6.Subfield32.XB.reqsB
  exact List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inr (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi,
    List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩⟩))))

theorem mem_sB {k : ℕ} (hk : k < 132) : (NDB + Lvm6.Subfield32.XB.baseDB 2 + 7 * 4 + k, FDep.s + 2 * k) ∈ Lvm6.Subfield32.XB.reqsB := by
  unfold Lvm6.Subfield32.XB.reqsB
  exact List.mem_append.2 (Or.inr (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩))

section Levels

variable {M : Mem} {h : List Ev}
  (hS : ∀ n dst, (n, dst) ∈ Lvm6.Subfield32.XB.reqsB → ∀ cc, h[n]? = some (Ev.sample cc) → Lvm6.X.rdE2 M dst = e2OfE cc)
  (hR : ∀ n dst, (n, dst) ∈ Lvm6.Subfield32.XB.reqsB → ∀ x, h[n]? = some (Ev.read x) → Lvm6.X.rdE2 M dst = e2OfE x)

include hS

theorem chF_ofB {i : ℕ} (hi : i < 3) {rs : List (Rnd E2)} (hl : rs.length = rndB i)
    (hr : ∀ k < rndB i, ∃ c c' : E, h[NDB + Lvm6.Subfield32.XB.baseDB i + 7 * k + 5]? = some (Ev.sample c) ∧
      h[NDB + Lvm6.Subfield32.XB.baseDB i + 7 * k + 6]? = some (Ev.sample c') ∧
      (rs.getD k default).α = e2OfE c ∧ (rs.getD k default).β = e2OfE c') : ChFB M i rs := by
  intro k hk
  obtain ⟨c, c', b1, b2, b3, b4⟩ := hr k hk
  obtain ⟨m1, m2⟩ := Lvm6.Subfield32.XB.mem_chB hi hk
  have e : (rs.map fun r ↦ (r.α, r.β)).getD k (0, 0) = ((rs.getD k default).α, (rs.getD k default).β) := by
    rw [show ((0 : E2), (0 : E2)) = (fun r : Rnd E2 ↦ (r.α, r.β)) default from rfl, List.getD_map]
  rw [e]
  exact ⟨by rw [hS _ _ m1 c b1, b3], by rw [hS _ _ m2 c' b2, b4]⟩

omit hS in
include hR in
theorem hiF_ofB {i : ℕ} (hi : i < 2) {hs : List E2}
    (hh : ∀ k < rndB i, ∃ x, h[NDB + Lvm6.Subfield32.XB.baseDB i + 7 * rndB i + k]? = some (Ev.read x) ∧ hs.getD k 0 = e2OfE x) :
    HiFB M i hs := fun k hk => by
  obtain ⟨x, b1, b2⟩ := hh k hk
  rw [hR _ _ (Lvm6.Subfield32.XB.mem_hiB hi hk) x b1, b2]

include hR in
theorem mid_levelB {n ℓ n' ℓ' : ℕ} (Md : MidLvS E2 Lvm6.Subfield32.Deployed.WtE n ℓ n' ℓ') {i : ℕ} (hi : i < 2) (hℓ : ℓ = rndB i)
    (hnh : Md.L.nh = rndB i) (hT : (Lvm6.Subfield32.Deployed.tailOps2 Md.L.nh Md.ht Md.wd Md.L.ko Md.L.kq Md.i Md.nBind).length = Lvm6.Subfield32.XB.tlDB i)
    {rs : List (Rnd E2)} {o : TailOut2 E2 Md.L.ko Md.L.t n} {l' : List Ev}
    (hRun : Lvm6.Subfield32.XGB.RunMidS Md (h.drop (NDB + Lvm6.Subfield32.XB.baseDB i)) rs o l') :
    l' = h.drop (NDB + Lvm6.Subfield32.XB.baseDB (i + 1)) ∧ ChFB M i rs ∧ HiFB M i o.hi := by
  obtain ⟨e1, e2, e3, e4⟩ := Lvm6.Subfield32.X.mid_segS Md hRun
  subst hℓ
  refine ⟨?_, Lvm6.Subfield32.XB.chF_ofB hS (by omega) e2 e3, Lvm6.Subfield32.XB.hiF_ofB hR hi fun k hk => e4 k (by omega)⟩
  rw [e1, hT, show Lvm6.Subfield32.XB.baseDB (i + 1) = Lvm6.Subfield32.XB.baseDB i + 7 * rndB i + Lvm6.Subfield32.XB.tlDB i from rfl, ← Nat.add_assoc, ← Nat.add_assoc]

omit hS in
theorem fin_segB {h : List Ev} {N : ℕ} {rs : List (Rnd E2)} {sc : List E2}
    (hR : Lvm6.Subfield32.XGB.RunFinS Lvm6.Subfield32.Deployed.finB (h.drop N) rs sc) :
    rs.length = 4 ∧
    (∀ k < 4, ∃ c c' : E, h[N + 7 * k + 5]? = some (Ev.sample c) ∧ h[N + 7 * k + 6]? = some (Ev.sample c') ∧
      (rs.getD k default).α = e2OfE c ∧ (rs.getD k default).β = e2OfE c') ∧
    (∀ k < 132, ∃ x, h[N + 7 * 4 + k]? = some (Ev.read x) ∧ sc.getD k 0 = e2OfE x) := by
  obtain ⟨l₁, l₃, l₄, hl, h1, h3⟩ := hR
  have a1 : l₁.length = 28 := (after_length _ (Lvm6.Subfield32.Deployed.follows_roundsPT Lvm6.Subfield32.Deployed.finB.Tf 4) h1).trans (Lvm6.Subfield32.X.length_rounds 4)
  obtain ⟨hlen, hr⟩ := Lvm6.Subfield32.X.roundsPT_run 4 h1
  have hnf : Lvm6.Subfield32.Deployed.finB.Fv.nf = 132 := rfl
  rw [hnf] at h3
  obtain ⟨a3, hv⟩ := readFs_run 132 h3
  have hg : ∀ j, h[N + j]? = (l₁ ++ (l₃ ++ l₄))[j]? := fun j => by rw [← hl, List.getElem?_drop]
  refine ⟨hlen, fun k hk => ?_, fun k hk => ?_⟩
  · obtain ⟨c, c', b1, b2, b3, b4⟩ := hr k hk
    refine ⟨c, c', ?_, ?_, b3, b4⟩
    · rw [show N + 7 * k + 5 = N + (7 * k + 5) by ring, hg, List.getElem?_append_left (by omega)]; exact b1
    · rw [show N + 7 * k + 6 = N + (7 * k + 6) by ring, hg, List.getElem?_append_left (by omega)]; exact b2
  · obtain ⟨x, b1, b2⟩ := hv k hk
    refine ⟨x, ?_, b2⟩
    rw [show N + 7 * 4 + k = N + (28 + k) by ring, hg, List.getElem?_append_right (by omega), a1,
      show 28 + k - 28 = k by omega, List.getElem?_append_left (by omega)]
    exact b1

include hR in
theorem fin_levelB {rs : List (Rnd E2)} {sc : List E2} (hRun : Lvm6.Subfield32.XGB.RunFinS Lvm6.Subfield32.Deployed.finB (h.drop (NDB + Lvm6.Subfield32.XB.baseDB 2)) rs sc) :
    ChFB M 2 rs ∧ SFB M sc := by
  obtain ⟨e1, e2, e3⟩ := Lvm6.Subfield32.XB.fin_segB hRun
  refine ⟨Lvm6.Subfield32.XB.chF_ofB hS (by norm_num) e1 e2, fun k hk => ?_⟩
  obtain ⟨x, b1, b2⟩ := e3 k hk
  rw [hR _ _ (Lvm6.Subfield32.XB.mem_sB hk) x b1, b2]

include hR in
theorem frontSeg_ofB : Lvm6.Subfield32.XB.FrontSegB M h := by
  intro rs0 o0 l1 rs1 o1 l2 rs2 sc r0 r1 r2
  have r0' : Lvm6.Subfield32.XGB.RunMidS Lvm6.Subfield32.XB.midB0 (h.drop (NDB + Lvm6.Subfield32.XB.baseDB 0)) rs0 o0 l1 := by simpa only [Lvm6.Subfield32.XB.baseDB, Nat.add_zero] using r0
  have n0 : Lvm6.Subfield32.XB.midB0.L.nh = rndB 0 := rfl
  have n1 : Lvm6.Subfield32.Deployed.midB1.L.nh = rndB 1 := rfl
  have t0 : (Lvm6.Subfield32.Deployed.tailOps2 Lvm6.Subfield32.XB.midB0.L.nh Lvm6.Subfield32.XB.midB0.ht Lvm6.Subfield32.XB.midB0.wd Lvm6.Subfield32.XB.midB0.L.ko Lvm6.Subfield32.XB.midB0.L.kq Lvm6.Subfield32.XB.midB0.i Lvm6.Subfield32.XB.midB0.nBind).length = Lvm6.Subfield32.XB.tlDB 0 := rfl
  have t1 : (Lvm6.Subfield32.Deployed.tailOps2 Lvm6.Subfield32.Deployed.midB1.L.nh Lvm6.Subfield32.Deployed.midB1.ht Lvm6.Subfield32.Deployed.midB1.wd Lvm6.Subfield32.Deployed.midB1.L.ko Lvm6.Subfield32.Deployed.midB1.L.kq Lvm6.Subfield32.Deployed.midB1.i Lvm6.Subfield32.Deployed.midB1.nBind).length = Lvm6.Subfield32.XB.tlDB 1 := rfl
  obtain ⟨q1, c0, h0⟩ := Lvm6.Subfield32.XB.mid_levelB hS hR Lvm6.Subfield32.XB.midB0 (i := 0) (by norm_num) rfl n0 t0 r0'
  rw [show (0 + 1 : ℕ) = 1 from rfl] at q1
  rw [q1] at r1
  obtain ⟨q2, c1, h1⟩ := Lvm6.Subfield32.XB.mid_levelB hS hR Lvm6.Subfield32.Deployed.midB1 (i := 1) (by norm_num) rfl n1 t1 r1
  rw [show (1 + 1 : ℕ) = 2 from rfl] at q2
  rw [q2] at r2
  obtain ⟨c2, s2⟩ := Lvm6.Subfield32.XB.fin_levelB hS hR r2
  exact ⟨c0, c1, c2, h0, h1, s2⟩

end Levels

end Lvm6.Subfield32.XB

end ScopeSubfield32GlueXBFill

section ScopeSubfield32GlueXBClose









set_option autoImplicit false
set_option maxRecDepth 8000
set_option autoImplicit false

namespace Lvm6.Subfield32.XB
open Lvm6.XB

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner

open LeanVM.Protocol.Compile (Ev VerifierProgram)

open Lvm6.X

theorem rows0_bridgeB {M : Mem} {cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)} (h0 : 0 < cs.length)
    (hc1 : (cs.getD 0 default).1 = 25)
    (hrow : ∀ p < 2 ^ 25, ∀ t < 32, rdK M (XGB.wB6 0 + 32 * p + t) = ((cs.getD 0 default).2.2 p).getD t 0) :
    ∃ (row : ℕ → List BF64) (c : ℕ × ℕ × LeanVM.Protocol.Compile.Word), c.1 = 25 ∧
      (∀ p < 2 ^ 25, c.2.2 p = row p) ∧
      Lvm6.Subfield32.Deployed.wordE true 0 (0 + 6) 25 [c] = Lvm6.Subfield32.Deployed.wordE true 0 (0 + 6) 25 cs ∧
      ∀ p < 2 ^ 25, ∀ t < 32, rdK M (XGB.wB6 0 + 32 * p + t) = (row p).getD t 0 := by
  let row : ℕ → List BF64 := fun p ↦ (cs.getD 0 default).2.2 p
  refine ⟨row, (25, (cs.getD 0 default).2.1, row), rfl, fun _ _ ↦ rfl, ?_, hrow⟩
  have e : cs[0]? = some (cs.getD 0 default) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0]; rfl
  funext u p
  simp only [Lvm6.Subfield32.Deployed.wordE, List.getElem?_cons_zero, e, hc1]
  rfl

theorem holdsW_rowsB {M : Mem} {cs : List (ℕ × ℕ × LeanVM.Protocol.Compile.Word)} {i h ℓ : ℕ}
    (hi : i < cs.length) (hc1 : (cs.getD i default).1 = h) (hz : zpB i = 0) (ho : occB i = 2 * 2 ^ ℓ)
    (hrow : ∀ p < 2 ^ h, ∀ t < occB i, rdK M (XGB.wB6 i + occB i * p + t) =
      ((cs.getD i default).2.2 p).getD (zpB i + t) 0) :
    HoldsW M (XGB.wB6 i) h (0 + ℓ) (Lvm6.Subfield32.Deployed.wordE false i (0 + ℓ) h (cs.take (i + 1))) := by
  intro p u
  have hu : bitsToNat u < 2 ^ ℓ := by simpa using bitsToNat_lt u
  have e : (cs.take (i + 1))[i]? = some (cs.getD i default) := by
    rw [List.getElem?_take, ite_eq_left (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  have hp := p.isLt
  have a0 := hrow p hp (2 * bitsToNat u) (by rw [ho]; omega)
  have a1 := hrow p hp (2 * bitsToNat u + 1) (by rw [ho]; omega)
  rw [ho, hz] at a0 a1
  rw [Nat.zero_add (2 * bitsToNat u)] at a0
  rw [Nat.zero_add (2 * bitsToNat u + 1)] at a1
  simp only [Lvm6.Subfield32.Deployed.wordE, e, Lvm6.Subfield32.Deployed.laneVal, Bool.false_eq_true, ↓reduceIte, hc1, Nat.mod_eq_of_lt hp, show Lvm6.Subfield32.Whir.bitsToNat u = LeanVM.Protocol.Whir.bitsToNat u from rfl]
  rw [show XGB.wB6 i + 2 * (↑p * 2 ^ (0 + ℓ) + bitsToNat u) = XGB.wB6 i + 2 * 2 ^ ℓ * ↑p + 2 * bitsToNat u by
      simp only [Nat.zero_add]; ring,
    ← a0, ← a1,
    show XGB.wB6 i + 2 * 2 ^ ℓ * ↑p + (2 * bitsToNat u + 1) = XGB.wB6 i + 2 * 2 ^ ℓ * ↑p + 2 * bitsToNat u + 1 by omega]
  rfl

theorem frontHeapB {M : Mem} {h : List Ev} (hR : RowsDB M h) (hS : Lvm6.Subfield32.XB.FrontSegB M h) :
    ∀ rs0 o0 l1 rs1 o1 l2 rs2 sc,
      Lvm6.Subfield32.XGB.RunMidS Lvm6.Subfield32.XB.midB0 (h.drop NDB) rs0 o0 l1 → Lvm6.Subfield32.XGB.RunMidS Lvm6.Subfield32.Deployed.midB1 l1 rs1 o1 l2 →
      Lvm6.Subfield32.XGB.RunFinS Lvm6.Subfield32.Deployed.finB l2 rs2 sc →
      Lvm6.Subfield32.XB.FrontHeapB FDep M (LeanVM.Protocol.Compile.commits h) rs0 o0 rs1 o1 rs2 sc := by
  intro rs0 o0 l1 rs1 o1 l2 rs2 sc r0 r1 r2
  obtain ⟨c0, c1, c2, i0, i1, s0⟩ := hS rs0 o0 l1 rs1 o1 l2 rs2 sc r0 r1 r2
  obtain ⟨hlen, hrows⟩ := hR
  obtain ⟨a1, -, a3, a4⟩ := hrows 0 (by norm_num)
  obtain ⟨b1, -, -, b4⟩ := hrows 1 (by norm_num)
  obtain ⟨d1, -, -, d4⟩ := hrows 2 (by norm_num)
  exact ⟨Lvm6.Subfield32.XB.rows0_bridgeB (by omega) a1 (by simpa [occB, zpB, htB, wBB, XGB.wB6] using a4),
    Lvm6.Subfield32.XB.holdsW_rowsB (i := 1) (h := 24) (ℓ := 4) (by omega) b1 rfl rfl (by simpa [htB, wBB, XGB.wB6] using b4),
    Lvm6.Subfield32.XB.holdsW_rowsB (i := 2) (h := 24) (ℓ := 4) (by omega) d1 rfl rfl (by simpa [htB, wBB, XGB.wB6] using d4),
    c0, c1, c2, i0, i1, s0⟩

def BackB (cl : StackClaim6) (h : List Ev) (U : Tup E2 (0 + 6)) : Prop :=
  DegLE (2 ^ 15 - 1 + 6) U ∧
    1055113 - 6 ≤ (agree (Lvm6.Subfield32.Deployed.domE 25 (by norm_num)) U (Lvm6.Subfield32.Deployed.wordE true 0 (0 + 6) 25 (LeanVM.Protocol.Compile.commits h))).card ∧
    Lvm6.Subfield32.Deployed.WtE.den (Lvm6.Subfield32.Deployed.w₀B cl) U = cl.2

theorem back_holdsB (cl : StackClaim6) (h : List Ev) (U : Tup E2 (0 + 6)) (hU : DegLE (2 ^ 15 - 1 + 6) U)
    (hA : 1055113 - 6 ≤
      (agree (Lvm6.Subfield32.Deployed.domE 25 (by norm_num)) U (Lvm6.Subfield32.Deployed.wordE true 0 (0 + 6) 25 (LeanVM.Protocol.Compile.commits h))).card)
    (hW : Lvm6.Subfield32.Deployed.WtE.den (Lvm6.Subfield32.Deployed.w₀B cl) U = cl.2) : Lvm6.Subfield32.Deployed.decDB U ∈ Lvm6.Subfield32.Deployed.ballDB h ∧ cl.Holds 21 (Lvm6.Subfield32.Deployed.decDB U) := by
  refine ⟨?_, Lvm6.Subfield32.Deployed.hholdDB cl (LeanVM.Protocol.Compile.commits h) U hU hA hW⟩
  rw [Lvm6.Subfield32.Deployed.ballDB_eq]
  exact ⟨U, (mem_tupleList _ _ _ _ _).mpr ⟨hU, hA⟩, rfl⟩

theorem pick6_eq_decDB {h : List Ev} {cl : StackClaim6} {U : Tup E2 (0 + 6)} (hp : Lvm6.Subfield32.Deployed.IDB.pinned h)
    (ht : ∀ q ∈ Lvm6.Subfield32.Deployed.IDB.ball h, cl.Holds 21 q → q ∈ Lvm6.Subfield32.Deployed.IDB.cands h) (hU : Lvm6.Subfield32.XB.BackB cl h U) :
    pick6 Lvm6.Subfield32.Deployed.IDB h = Lvm6.Subfield32.Deployed.decDB U := by
  obtain ⟨hb, hcl⟩ := Lvm6.Subfield32.XB.back_holdsB cl h U hU.1 hU.2.1 hU.2.2
  have hc : Lvm6.Subfield32.Deployed.decDB U ∈ Lvm6.Subfield32.Deployed.IDB.cands h := ht _ hb hcl
  exact Lvm6.Subfield32.Deployed.IDB.pinned_sub h hp (pick6_mem ⟨_, hc⟩) hc

end Lvm6.Subfield32.XB

end ScopeSubfield32GlueXBClose
