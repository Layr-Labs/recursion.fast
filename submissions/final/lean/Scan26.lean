import Table26
import Static26
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 4000000
namespace Wide.Priced
open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Lvm6.X Lvm6.XB Lvm6.Subfield32
attribute [local irreducible] entryK storeM
variable {N tb : ℕ} {M M' : Mem}

theorem hasCache.transport (hc : hasCache M N tb)
    (h : ∀ x, tb + extra ≤ x → x < tb + extra + 1536 * N → rd M' x = rd M x) :
    hasCache M' N tb := by
  intro v hv b hb i hi
  rw [rdK_eq (h _ (by omega) (by omega)),hc v hv b hb i hi]

theorem hasCache.preserved (hc : hasCache M N tb) (hr : regs ≤ tb)
    {a n : ℕ} (hsep : a+n ≤ tb + extra ∨ tb + extra + 1536 * N ≤ a)
    (h : ∀ x, regs ≤ x → (x < a ∨ a+n ≤ x) → rd M' x = rd M x) :
    hasCache M' N tb :=
  hc.transport fun x hx hs => h x (by omega) (by omega)

theorem deployed_geometry (i : ℕ) (hi : i < 3) :
    let B := scratch i
    let ℓ := ht i
    let n := ℓ + 1
    (regs ≤ B ∧ n ≤ 27 ∧ sA B + (dB i + 3) ≤ B + extra ∧
      B + extra + 1536 * n ≤ flA B ℓ ∧ flA B ℓ + 2 ^ ℓ ≤ rwA B ℓ ∧
      rwA B ℓ = gA B ℓ ∧ fdEnd B ℓ = cols i ∧ cols i < 2 ^ 35 ∧
      dB i + 3 ≤ 2^ℓ ∧ n * n ≤ 4096) := by
  interval_cases i <;> decide +kernel

theorem readout (I : Array Word) (s : St) (i : ℕ) (hi : i < 3) (hm : Inv s.M)
    (hz : 2^35 ≤ s.M.size) (g : ℕ → Bool)
    (hG : ∀ j < 2 ^ ht i, rd s.M (flA (scratch i) (ht i) + j) = 0 ↔ g j = true)
    (hc : hasCache s.M (ht i+1) (scratch i)) :
    let z := semXIR I (scanIR (ht i) (scratch i) (dB i)) s
    let S := ((List.range (2 ^ ht i)).filter g).take (dB i + 3)
    Inv z.M ∧ (∀ j < S.length, rd z.M (sA (scratch i) + j) = toWord (S.getD j 0)) ∧
      hasCache z.M (ht i+1) (scratch i) := by
  obtain ⟨reg,_,lo,_,_,_,he,hu,hd,_⟩ := deployed_geometry i hi
  obtain ⟨m,h,f⟩ := Lvm6.X.scanIR_sem I s hm g reg (by omega) (by omega) hd hG
  exact ⟨m,h,hc.preserved reg (Or.inl lo) f⟩

theorem rows_fit :
    Wide.Front.wBBwide 0 + 46 * 2^26 = Wide.Front.wBBwide 1 ∧
    Wide.Front.wBBwide 1 + 2 * 32 * 2^23 = Wide.Front.wBBwide 2 ∧
    Wide.Front.wBBwide 2 + 64 * 2^22 = Wide.Front.bXBwide ∧
    Wide.Front.wBBwide 1 = buff 1 0 ∧ Wide.Front.wBBwide 2 = buff 2 0 ∧
    Wide.Front.wBBwide 0 + 46 * 2^26 = buff 0 0 := by decide +kernel
end Wide.Priced
