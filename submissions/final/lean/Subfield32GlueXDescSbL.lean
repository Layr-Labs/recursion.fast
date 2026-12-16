import Lvm6XDescSbL
import Subfield32Frame
import Subfield32Desc
import Subfield32XDesc
import Subfield32XDescDec
import Subfield32GlueXDescBuild
set_option autoImplicit false
set_option maxRecDepth 8000
set_option autoImplicit false

namespace Lvm6.Subfield32.X
open Lvm6.X

open Lvm6.FocusWire (fillIRBC fillTabBC)
open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset

attribute [local irreducible] entryK storeM

def TabOk (N B ℓ : ℕ) (M : Mem) : Prop :=
  ∀ v < N, ∀ i < N, rdK M (tbA' B ℓ + N * v + i) = (wRow Lvm6.Subfield32.point N v).getD i 0

def FlagInv (M₀ : Mem) (N ℓ B colB str d tS r q : ℕ) (M : Mem) : Prop :=
  ∀ j < 2 ^ ℓ, (rd M (flA B ℓ + j) = 0 ↔
    ∀ q' < q, Lvm6.Subfield32.X.encRow M₀ N ℓ colB str d q' j = rdK M₀ (tbBase M₀ tS r + q' + tbOcc M₀ tS r * j))

theorem laneB2_eq (N ℓ B colB str d : ℕ) : Lvm6.Subfield32.Desc.laneB2 N ℓ B colB str d =
    .seq (sIR (lnPre ℓ B colB str)) (.seq (mcpLoop (d + 1)) (.seq (zeroIR (2 ^ ℓ - (d + 1)) (rwA B ℓ + (d + 1)))
      (.seq (SOp.cst rA0 (toWord (rwA B ℓ))).ir (.seq (Lvm6.Subfield32.NTT.fwd2NIR N ℓ (tbA' B ℓ)) (.seq (sIR (cmpPre ℓ B))
      (.seq (.loopK Lvm6.X.bC2 Lvm6.X.bN2 (toWord (2 ^ ℓ)) cmpBody) (sIR [.op .add bQ bQ cOne]))))))) := rfl

theorem laneB_sem (I : Array Word) (s : St) (hM : Inv s.M) {N ℓ B colB str d tS r q : ℕ} (M₀ : Mem)
    (hN : N ≤ 64) (hℓN : ℓ ≤ N) (hB : regs ≤ B) (hE : fdEnd B ℓ < 2 ^ 64) (hsz : fdEnd B ℓ ≤ s.M.size)
    (hNN : N * N ≤ 8 * 2 ^ ℓ) (hd : d + 1 ≤ 2 ^ ℓ)
    (hW : ∀ j < 2 ^ ℓ, OutB B ℓ (tbBase M₀ tS r + q + tbOcc M₀ tS r * j) ∧
      tbBase M₀ tS r + q + tbOcc M₀ tS r * j < 2 ^ 64)
    (hC : ∀ x < d + 1, OutB B ℓ (colB + str * q + x)) (hC2 : colB + str * q + (d + 1) < 2 ^ 64)
    (hQ : rd s.M bQ = toWord q) (hBa : rd s.M bBase = toWord (tbBase M₀ tS r))
    (hO : rd s.M bOcc = toWord (tbOcc M₀ tS r))
    (hS : SrcEq M₀ B ℓ s.M) (hT : Lvm6.Subfield32.X.TabOk N B ℓ s.M) (hF : Lvm6.Subfield32.X.FlagInv M₀ N ℓ B colB str d tS r q s.M) :
    let s' := semXIR I (Lvm6.Subfield32.Desc.laneB2 N ℓ B colB str d) s
    Inv s'.M ∧ rd s'.M bQ = toWord (q + 1) ∧ rd s'.M bBase = rd s.M bBase ∧
      rd s'.M bOcc = rd s.M bOcc ∧ SrcEq M₀ B ℓ s'.M ∧ Lvm6.Subfield32.X.TabOk N B ℓ s'.M ∧
      Lvm6.Subfield32.X.FlagInv M₀ N ℓ B colB str d tS r (q + 1) s'.M := by
  intro s'
  have hs := hM.1
  have eS : sA B = B + 4096 := rfl
  have eF : flA B ℓ = B + 4096 + 2 ^ ℓ := rfl
  have eR : rwA B ℓ = B + 4096 + 2 ^ ℓ + 2 ^ ℓ := rfl
  have eT : tbA' B ℓ = B + 4096 + 2 ^ ℓ + 2 * 2 ^ ℓ := rfl
  have eE : fdEnd B ℓ = B + 4096 + 11 * 2 ^ ℓ := rfl
  have hL : 2 ^ ℓ < 2 ^ 64 := by omega
  simp only [regs] at hB hs
  have ec : q * str + colB = colB + str * q := by ring
  
  obtain ⟨p0, p1, p2, p3⟩ := lnPre_run (ℓ := ℓ) (B := B) (colB := colB) (str := str) (rd s.M) (rd s.M) hQ
  obtain ⟨a1, a2, a3, -⟩ := sIR_sem I (rd s.M) (lnPre ℓ B colB str) s (rd s.M) hM (ok_lnPre ℓ B colB str)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) p0
  have r1 : ∀ x, 190 ≤ x → x < 256 → x ≠ bU → x ≠ Lvm6.X.bT → rd (semXIR I (sIR (lnPre ℓ B colB str)) s).M x =
      rd s.M x := fun x h1 h2 h3 h4 ↦ by
    rw [a1 x (trkB (by omega) h2), sRun_frame _ _ _ _ (by
      simp only [lnPre, SOp.dst, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        ySr, yStr, yDs]; omega)]
  have y1 : rd (semXIR I (sIR (lnPre ℓ B colB str)) s).M ySr = toWord (colB + str * q) := by
    rw [a1 _ (trkB (by decide) (by decide))]; exact p1.trans (congrArg toWord ec)
  have y2 := (a1 _ (trkB (by decide) (by decide))).trans p2
  have y3 := (a1 _ (trkB (by decide) (by decide))).trans p3
  have z1 := size_sIR I (lnPre ℓ B colB str) s
  simp only [s', laneB2_eq, semXIR_seq]
  generalize semXIR I (sIR (lnPre ℓ B colB str)) s = s1 at a1 a2 a3 r1 y1 y2 y3 z1
  
  have hcR : ∀ i < d + 1, regs ≤ colB + str * q + 1 * i ∧
      (colB + str * q + 1 * i < rwA B ℓ ∨ rwA B ℓ + (d + 1) ≤ colB + str * q + 1 * i) := fun i hi ↦ by
    obtain ⟨h1, h2⟩ := hC i hi
    simp only [regs] at h1 ⊢
    omega
  obtain ⟨b1, b2, b3⟩ := mcpLoop_sem I s1 a3 (n := d + 1) (src := colB + str * q) (str := 1) (dst := rwA B ℓ)
    (by omega) (by omega) (by simp only [regs]; omega) (by omega) (by omega) (fun i hi ↦ (hcR i hi).2)
    (fun i hi ↦ (hcR i hi).1) y1 y3 y2
  have z2 := size_sem I (mcpLoop (d + 1)) s1
  generalize semXIR I (mcpLoop (d + 1)) s1 = s2 at b1 b2 b3 z2
  
  obtain ⟨c1, c2, c3⟩ := zeroIR_sem I s2 b3 (n := 2 ^ ℓ - (d + 1)) (dst := rwA B ℓ + (d + 1)) (by omega)
    (by simp only [regs]; omega) (by omega) (by omega)
  have k3 : ∀ x, 187 ≤ x → x < 256 → rd (semXIR I (zeroIR (2 ^ ℓ - (d + 1)) (rwA B ℓ + (d + 1))) s2).M x =
      rd s2.M x := fun x h1 h2 ↦
    keepHi I (wf_zeroIR ..) (allBelow_mono (by decide) (allBelow_zeroIR ..)) s2 b3 h1 h2
  have z3 := size_sem I (zeroIR (2 ^ ℓ - (d + 1)) (rwA B ℓ + (d + 1))) s2
  generalize semXIR I (zeroIR (2 ^ ℓ - (d + 1)) (rwA B ℓ + (d + 1))) s2 = s3 at c1 c2 c3 k3 z3
  
  obtain ⟨d1, d2, d3, -⟩ := sOp_sem I s3 c3 (.cst rA0 (toWord (rwA B ℓ))) (by simp +decide [SOp.Ok, rA0, regs])
    (rd s3.M) (rd s3.M) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) trivial
  have z4 := size_sem I (SOp.cst rA0 (toWord (rwA B ℓ))).ir s3
  generalize semXIR I (SOp.cst rA0 (toWord (rwA B ℓ))).ir s3 = s4 at d1 d2 d3 z4
  have k4 : ∀ x, 190 ≤ x → x < 256 → rd s4.M x = rd s3.M x := fun x h1 h2 ↦ by
    rw [d1 x (trkB (by omega) h2)]
    simp only [SOp.step]
    rw [Function.update_apply, if_neg (by simp only [rA0]; omega)]
  have hA0 : rd s4.M rA0 = toWord (rwA B ℓ) := by
    rw [d1 _ (trkB (by decide) (by decide))]
    simp only [SOp.step, Function.update_self]
  
  have h4 : ∀ x, regs ≤ x → (x < rwA B ℓ ∨ rwA B ℓ + 2 ^ ℓ ≤ x) → rd s4.M x = rd s.M x := fun x hx hx' ↦ by
    simp only [regs] at hx
    rw [d2 x (by simp only [regs]; omega), c2 x (by simp only [regs]; omega) (by omega),
      b2 x (keepC_of (by omega)) (by omega), a2 x (by simp only [regs]; omega)]
  have hY : ∀ i < 2 ^ ℓ, rdK s4.M (rwA B ℓ + i) =
      (fun x ↦ if x < d + 1 then rdK M₀ (colB + str * q + x) else 0) i := fun i hi ↦ by
    dsimp only
    by_cases hid : i < d + 1
    · rw [if_pos hid]
      obtain ⟨o1, o2⟩ := hC i hid
      simp only [rdK]
      rw [d2 _ (by simp only [regs]; omega), c2 _ (by simp only [regs]; omega) (by omega), b1 i hid,
        a2 _ (by simp only [regs] at o1 ⊢; omega), one_mul, hS _ o1 o2]
    · rw [if_neg hid]
      have e : rwA B ℓ + i = rwA B ℓ + (d + 1) + (i - (d + 1)) := by omega
      simp only [rdK]
      rw [d2 _ (by simp only [regs]; omega), e, c1 _ (by omega)]
      rfl
  
  have hTab4 : ∀ v < N, ∀ i < N, rdK s4.M (tbA' B ℓ + N * v + i) = (wRow Lvm6.Subfield32.point N v).getD i 0 := fun v hv i hi ↦ by
    have := hT v hv i hi
    simp only [rdK] at this ⊢
    rw [h4 _ (by simp only [regs]; omega) (by omega), this]
  obtain ⟨f1, f2, f3⟩ := Lvm6.Subfield32.NTT.fwd2NIR_sem I s4 d3 hN (A := rwA B ℓ) (tb := tbA' B ℓ)
    (Y := fun x ↦ if x < d + 1 then rdK M₀ (colB + str * q + x) else 0) hℓN (by simp only [regs]; omega)
    (by omega) (by omega) (by simp only [regs]; omega) (by have := Nat.mul_le_mul hN hN; omega) (Or.inr (by omega))
    hA0 hTab4 hY
  have k5 : ∀ x, 187 ≤ x → x < 256 → rd (semXIR I (Lvm6.Subfield32.NTT.fwd2NIR N ℓ (tbA' B ℓ)) s4).M x = rd s4.M x := fun x h1 h2 ↦
    keepHi I (Lvm6.Subfield32.NTT.wf_fwd2NIR ..) (Lvm6.Subfield32.Frame.allBelow_fwd2NIR ..) s4 d3 h1 h2
  have z5 := size_sem I (Lvm6.Subfield32.NTT.fwd2NIR N ℓ (tbA' B ℓ)) s4
  generalize semXIR I (Lvm6.Subfield32.NTT.fwd2NIR N ℓ (tbA' B ℓ)) s4 = s5 at f1 f2 f3 k5 z5
  
  have g5 : ∀ x, 190 ≤ x → x < 256 → x ≠ bU → x ≠ Lvm6.X.bT → rd s5.M x = rd s.M x := fun x h1 h2 h3 h4' ↦ by
    rw [k5 x (by omega) h2, k4 x h1 h2, k3 x (by omega) h2, b2 x (keepC_of (by omega)) (Or.inl (by omega)),
      r1 x h1 h2 h3 h4']
  have q5 : rd s5.M bQ = toWord q := (g5 _ (by decide) (by decide) (by decide) (by decide)).trans hQ
  have ba5 : rd s5.M bBase = toWord (tbBase M₀ tS r) :=
    (g5 _ (by decide) (by decide) (by decide) (by decide)).trans hBa
  have oc5 : rd s5.M bOcc = toWord (tbOcc M₀ tS r) :=
    (g5 _ (by decide) (by decide) (by decide) (by decide)).trans hO
  
  obtain ⟨e0, e1, e2, e3, e4⟩ := cmpPre_run (ℓ := ℓ) (B := B) (rd s5.M) (rd s5.M) q5 ba5
  obtain ⟨m1, m2, m3, -⟩ := sIR_sem I (rd s5.M) (cmpPre ℓ B) s5 (rd s5.M) f3 (ok_cmpPre ℓ B) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) e0
  have z6 := size_sIR I (cmpPre ℓ B) s5
  have r6 : ∀ x, x = bQ ∨ x = bBase ∨ x = bOcc → rd (semXIR I (sIR (cmpPre ℓ B)) s5).M x = rd s5.M x :=
    fun x hx ↦ by
      rw [m1 x (by rcases hx with rfl | rfl | rfl <;> exact trkB (by decide) (by decide)), sRun_frame _ _ _ _ (by
        rcases hx with rfl | rfl | rfl <;> simp +decide [cmpPre, SOp.dst, bP, bF, bR, Lvm6.X.bN2, bQ, bBase, bOcc])]
  have hP6 := (m1 _ (trkB (by decide) (by decide))).trans e1
  have hF6 := (m1 _ (trkB (by decide) (by decide))).trans e2
  have hR6 := (m1 _ (trkB (by decide) (by decide))).trans e3
  have hN6 := (m1 _ (trkB (by decide) (by decide))).trans e4
  generalize semXIR I (sIR (cmpPre ℓ B)) s5 = s6 at m1 m2 m3 z6 r6 hP6 hF6 hR6 hN6
  
  obtain ⟨g1, -, g3, g4, g5', g6, g7⟩ := cmpLoop_sem I s6 m3 (ℓ := ℓ) (B := B) (P0 := tbBase M₀ tS r + q)
    (occ := tbOcc M₀ tS r) (by simp only [regs]; omega) hE (by omega) hP6 ((r6 _ (by simp)).trans oc5) hR6 hF6
    hN6 (fun j hj ↦ by
      obtain ⟨⟨o1, o2⟩, o3⟩ := hW j hj
      simp only [regs] at o1 ⊢
      exact ⟨o1, o3, by omega⟩)
  generalize semXIR I (.loopK Lvm6.X.bC2 Lvm6.X.bN2 (toWord (2 ^ ℓ)) cmpBody) s6 = s7 at g1 g3 g4 g5' g6 g7
  
  have hQ7 : rd s7.M bQ = toWord q := by rw [g5', r6 _ (by simp), q5]
  obtain ⟨n1, n2, n3, -⟩ := sIR_sem I (rd s7.M) [.op .add bQ bQ cOne] s7 (rd s7.M) g1 ok_incQ (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (by simp [sLd, SOp.LdOk])
  
  have h6 : ∀ x, regs ≤ x → (x < rwA B ℓ ∨ rwA B ℓ + 2 ^ ℓ ≤ x) → rd s6.M x = rd s.M x := fun x hx hx' ↦ by
    rw [m2 x hx, f2 x hx (by omega), h4 x hx (by omega)]
  have h7 : ∀ x, regs ≤ x → (x < flA B ℓ ∨ rwA B ℓ + 2 ^ ℓ ≤ x) →
      rd (semXIR I (sIR [.op .add bQ bQ cOne]) s7).M x = rd s.M x := fun x hx hx' ↦ by
    rw [n2 x hx, g4 x hx (by omega), h6 x hx (by omega)]
  refine ⟨n3, ?_, ?_, ?_, fun x hx hx' ↦ ?_, fun v hv i hi ↦ ?_, fun j hj ↦ ?_⟩
  · rw [n1 _ (trkB (by decide) (by decide))]
    simp only [↓reduceIte, Nat.reduceEqDiff, sRun, SOp.step, Function.update_apply, bQ, cOne]
    rw [show (194 : ℕ) = bQ from rfl, hQ7, show rd s7.M 0 = 1 from g1.2 0 (by decide)]
    exact add_one_toWord q
  · rw [n1 _ (trkB (by decide) (by decide)), sRun_frame _ _ _ _ (by simp +decide [SOp.dst, bQ, bBase]),
      g6, r6 _ (by simp), g5 _ (by decide) (by decide) (by decide) (by decide)]
  · rw [n1 _ (trkB (by decide) (by decide)), sRun_frame _ _ _ _ (by simp +decide [SOp.dst, bQ, bOcc]),
      g7, r6 _ (by simp), g5 _ (by decide) (by decide) (by decide) (by decide)]
  · rw [h7 x hx (by omega), hS x hx hx']
  · have := hT v hv i hi
    simp only [rdK] at this ⊢
    rw [h7 _ (by simp only [regs]; omega) (by have := Nat.mul_le_mul hN hN; omega), this]
  · obtain ⟨⟨o1, o2⟩, o3⟩ := hW j hj
    have e7 : rd (semXIR I (sIR [.op .add bQ bQ cOne]) s7).M (flA B ℓ + j) = rd s7.M (flA B ℓ + j) :=
      n2 _ (by simp only [regs]; omega)
    rw [e7, g3 j hj, h6 _ (by simp only [regs]; omega) (by omega), h6 _ o1 (by omega), m2 _ (by
      simp only [regs]; omega)]
    refine (flag_step (hF j hj) (f1 j hj) ?_).trans forall_lt_succ'
    simp only [rdK]
    rw [hS _ o1 o2]

end Lvm6.Subfield32.X
