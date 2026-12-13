import Full26
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 500000
namespace Wide.Front
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.FST Lvm.X Lvm.Nb Lvm6 Lvm6.FD Lvm6.X LeanVM.Parameters
open Multiproof.TruncatedMerkle (projectedReadMIR cost_projectedReadMIR wf_projectedReadMIR)
open Lvm6.XB (occB)
open Lvm6.CompactB Wide.Priced
theorem count : tabBCwide.length = 1740 := by decide +kernel
theorem wf_chainBCwide (pL : Nat) : WF (chainBCwide pL) := wf_denseChain pL nChBwide tabBCwide

theorem wf_readsIRBCwide (pL : Nat) : WF (readsIRBCwide pL) :=
  ⟨wf_projectedReadMIR .., wf_projectedReadMIR .., wf_projectedReadMIR ..⟩

theorem wf_bodyIRBCwide (pL : Nat) : WF (bodyIRBCwide pL) :=
  ⟨wf_resetDenseB, wf_chainBCwide pL, wf_readsIRBCwide pL⟩

theorem wf_frontAllBCwide : WF frontAllBCwide :=
  ⟨wf_selBC _ (fun pL => wf_idxIR4 _ pL) _, wf_recoverPrefixB, wf_selBC _ wf_bodyIRBCwide _⟩

theorem cost_readsIRBCwide (pL t : Nat) : cost (readsIRBCwide pL) t ≤ 14000000000000 := by
  simp only [readsIRBCwide, readPBCwide, cost]
  rw [cost_projectedReadMIR _ _ _ _ _ _ _ _ _ (by norm_num [ht]) (by norm_num) (by norm_num [occB]),
      cost_projectedReadMIR _ _ _ _ _ _ _ _ _ (by norm_num [ht]) (by norm_num) (by norm_num [occB]),
      cost_projectedReadMIR _ _ _ _ _ _ _ _ _ (by norm_num [ht]) (by norm_num) (by norm_num [occB])]
  norm_num [ht, Lvm6.XB.lvB, occB]

theorem cost_bodyIRBCwide_le (pL t : Nat) :
    cost (bodyIRBCwide pL) t ≤ 14000000050000 + 240 * t := by
  have hr := cost_readsIRBCwide pL t
  have hres := cost_resetDenseB t
  have hc : cost (chainBCwide pL) t ≤ 128 + 9 * tabBCwide.length + 240 * t := cost_denseChain_le ..
  rw [count] at hc
  have e : cost (bodyIRBCwide pL) t =
      cost resetDenseB t + (cost (chainBCwide pL) t + cost (readsIRBCwide pL) t + 1) + 1 := rfl
  rw [e, hres]
  generalize cost (readsIRBCwide pL) t = cr at hr ⊢
  generalize cost (chainBCwide pL) t = cch at hc ⊢
  omega

theorem cost_frontAllBCwide_le (t : Nat) :
    cost frontAllBCwide t ≤ 42 * sizesBCwide.length + 14000000250000 + t / 5 * 11871 + 240 * t := by
  have h1 := cost_selBC_le (idxIR4 bXBwide) (2592 + t / 5 * 11871) t
    (fun pL => by rw [cost_idxIR4]) sizesBCwide
  have hrec := cost_recoverPrefixB t
  unfold denseWordsB at hrec
  have h2 := cost_selBC_le bodyIRBCwide (14000000050000 + 240 * t) t
    (fun pL => cost_bodyIRBCwide_le pL t) sizesBCwide
  have e : cost frontAllBCwide t =
      cost (selBC (idxIR4 bXBwide) sizesBCwide) t +
      (cost recoverPrefixB t + cost (selBC bodyIRBCwide sizesBCwide) t + 1) + 1 := rfl
  rw [e]
  generalize cost (selBC (idxIR4 bXBwide) sizesBCwide) t = c1 at h1 ⊢
  generalize cost recoverPrefixB t = crec at hrec ⊢
  generalize cost (selBC bodyIRBCwide sizesBCwide) t = c2 at h2 ⊢
  omega


theorem programFuel (h : ∀ t, cost dec t ≤ 215000000000000 + 8000*t) (t : ℕ) :
    2^35 + mpwX * t + cost fullIR t + 8 ≤ XB.fuel6B t := by
  have a : cost (dec6 Lvm6.Cert.DD) t ≤ 2^47 - 2^32 + 8000*t := cost_dec6_le X.descOk6_FDep t
  have b := h t
  have e : blkSteps 0 ≤ 8 := by simp [blkSteps]
  simp only [fullIR, extIRU3C, decUIR3C, elseBC, cost, cost_parseIR, cost_wIR, List.length_nil, mpwX, XB.fuel6B] at *
  generalize blkSteps 0 = z at e
  clear * - a b e
  omega

theorem programSize (h : sizeIR dec ≤ 761000) : extractor.body.size ≤ progCap := by
  have ha := sizeIR_dec6_DD
  have hb : sizeIR (.blk []) = 1 := rfl
  have hc : (extXU3C Lvm6.Cert.DD (.blk []) dec).body.size ≤ progCap := by
    apply sizeU3C_gen
    generalize sizeIR (dec6 Lvm6.Cert.DD) = a at ha ⊢
    generalize sizeIR dec = b at h ⊢
    omega
  exact hc
end Wide.Front
