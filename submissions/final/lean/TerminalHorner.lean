import Lvm6QCFinE
import Lvm6XDescDec

section
-- TerminalPolynomial
namespace Lvm6.QC

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK

variable {c : Ctx} {M : Mem}

theorem hs_novG_bounded {z one : C2} (hz : ev2 M z = 0) (hone : ev2 M one = 1) (a : K) {n : ℕ}
    (nws : List C2) (hn : ∀ i < n, ev2 M (nws.getD i z) = algebraMap K E2 (normVanishingAt i a))
    (s : ℕ) (hs : s < 2 ^ n) :
    Hs c M (novG z one nws s) fun r ↦ ev2 M r = algebraMap K E2 (novelAt s a) :=
  hs_mono (hs2_prod hz one _) fun r hr ↦ by
    have e : ∀ i ∈ (List.range 64).filter (fun i ↦ s.testBit i),
        (ev2 M ∘ fun i ↦ nws.getD i z) i = algebraMap K E2 (normVanishingAt i a) := fun i hi ↦ by
      have hb : s.testBit i = true := (List.mem_filter.mp hi).2
      have hbit := Nat.ge_two_pow_of_testBit hb
      have hi' : i < n := by
        by_contra! hni
        have hp : 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hni
        exact (not_lt_of_ge (hp.trans hbit)) hs
      exact hn i hi'
    rw [hr, hone, one_mul, List.map_map, List.map_congr_left e, ← prod_map_ite_filter,
      ← prod_range_list, novelAt, map_prod]
    exact Finset.prod_congr rfl fun i _ ↦ by by_cases hb : s.testBit i <;> simp [hb]

def fpAtShort (z one : C2) (k : List C2 × List C2) (sc : List C2) (pc : Cell) : BM C2 :=
  vChain z k.1 ((7 : ℕ) - 1) 0 ⟨pc, z.re⟩ >>= fun ws ↦
  mapB (fun i ↦ nStep z (k.2.getD i z) (ws.getD i z)) (List.range ((7 : ℕ))) >>= fun nws ↦
  mapB (novG z one nws) (List.range 64) >>= fun novs ↦
  g2Dot z ((List.range 4).map fun j ↦ (sc.getD (64 + j) z, novs.getD j z)) >>= fun d ↦
  g2Mul (nws.getD 6 z) d z >>= fun hv ↦
  g2Dot hv ((List.range (64)).map fun j ↦ (sc.getD j z, novs.getD j z))

theorem hs_fpAtShort {z one : C2} (hz : ev2 M z = 0) (hone : ev2 M one = 1) (k : List C2 × List C2)
    (hk : ConstsOK M z ((7 : ℕ)) k) (sc : List C2) (pc : Cell) :
    Hs c M (fpAtShort z one k sc pc) fun o ↦ ev2 M o = fpV 6 4 (sc.map (ev2 M)) (kv M pc) := by
  have hzk := kv_re_zero hz
  have hx0 : ev2 M ⟨pc, z.re⟩ = algebraMap K E2 (vanishingAt 0 (kv M pc)) := by
    rw [ev2_mk, hzk, vanishingAt_zero_idx]
    rfl
  have hn1 : 0 + ((7 : ℕ) - 1) ≤ (7 : ℕ) := by omega
  refine hs_bind (hs_vChain hz k.1 _ (fun i hi ↦ (hk i hi).1) (kv M pc) _ 0 _ hn1 hx0) fun ws hws ↦
    hs_bind (hs2_mapB _ (fun i ↦ algebraMap K E2 (normVanishingAt i (kv M pc))) _ fun i hi ↦
      hs_nStep hz i _ _ _ (hk i (List.mem_range.mp hi)).2 (by
        have := List.mem_range.mp hi
        rw [hws i (by omega), zero_add])) fun nws hnws ↦ ?_
  have hn : ∀ i < (7 : ℕ), ev2 M (nws.getD i z) =
      algebraMap K E2 (normVanishingAt i (kv M pc)) := fun i hi ↦ by
    rw [ev2_getDz hnws hz, getD_range_map _ _ hi]
  refine hs_bind (hs2_mapB _ (fun s ↦ algebraMap K E2 (novelAt s (kv M pc))) _ fun s hs ↦
    hs_novG_bounded hz hone _ nws hn s (by have := List.mem_range.mp hs; norm_num; omega)) fun novs hnovs ↦
    hs_bind (hs2_dot z _) fun d hd ↦ hs_bind (hs2_mul _ d z) fun hv hhv ↦
    hs_mono (hs2_dot hv _) fun o ho ↦ ?_
  have hnv : ∀ j < 64, ev2 M (novs.getD j z) = algebraMap K E2 (novelAt j (kv M pc)) :=
    fun j hj ↦ by rw [ev2_getDz hnovs hz, getD_range_map _ _ hj]
  have hsc : ∀ j, ev2 M (sc.getD j z) = (sc.map (ev2 M)).getD j 0 := ev2_getDz (l := sc) rfl hz
  have e1 : (((List.range 4).map fun j ↦ (sc.getD (64 + j) z, novs.getD j z)).map
      fun e ↦ ev2 M e.1 * ev2 M e.2) = (List.range 4).map fun j ↦
        (sc.map (ev2 M)).getD (64 + j) 0 * algebraMap K E2 (novelAt j (kv M pc)) := by
    rw [List.map_map]
    refine List.map_congr_left fun j hj ↦ ?_
    simp only [Function.comp_apply]
    rw [hsc, hnv j (by have := List.mem_range.mp hj; omega)]
  have e2 : (((List.range (64)).map fun j ↦ (sc.getD j z, novs.getD j z)).map
      fun e ↦ ev2 M e.1 * ev2 M e.2) = (List.range (64)).map fun j ↦
        (sc.map (ev2 M)).getD j 0 * algebraMap K E2 (novelAt j (kv M pc)) := by
    rw [List.map_map]
    refine List.map_congr_left fun j hj ↦ ?_
    simp only [Function.comp_apply]
    rw [hsc, hnv j (by have := List.mem_range.mp hj; omega)]
  rw [ho, hhv, hd, e1, e2, hz, zero_add, add_zero, hn 6 (by decide), fpV]
  ring

def fpPreShort (gate : Cell) : BM (C2 × C2 × (List C2 × List C2)) :=
  g2Zero ⟨gate, gate⟩ >>= fun z ↦ g2Const 1 z >>= fun one ↦ wConsts z 7 >>= fun k ↦
    pure (z, one, k)

theorem hs_fpPreShort (gate : Cell) :
    Hs c M (fpPreShort gate) fun e ↦ ev2 M e.1 = 0 ∧ ev2 M e.2.1 = 1 ∧
      ConstsOK M e.1 7 e.2.2 :=
  hs_bind (hs_g2Zero _) fun z hz0 ↦ hs_bind (hs_g2Const 1 z) fun _ hone ↦
    hs_bind (hs_wConsts (ev2_zero hz0) _) fun _ hk ↦ hs_pure ⟨ev2_zero hz0, ev2_one' hone, hk⟩

def fpGenShort (sc : List C2) (ps : List Cell) (gate : Cell) : BM (List C2) :=
  fpPreShort gate >>= fun e ↦
    mapB (fun k ↦ fpAtShort e.1 e.2.1 e.2.2 sc (ps.getD k gate)) (List.range ps.length)

/-- **`FpAt` for the deployed final level.** -/
theorem fpGenShort_ok (h kq t cc : ℕ) (hh : h ≤ 64)
    (hc : 0 < cc) (hch : cc * h ≤ 128) (ht : t ≤ (kq + 1) * cc) :
    FpAt (Whir.finE2 6 4 h kq t cc (by decide) (by decide) (by decide) hh hc hch ht) (fpGenShort) := by
  intro c M sc ps gate _
  refine hsA_of_hs (hs_bind (hs_fpPreShort gate) fun e he ↦ ?_)
  obtain ⟨hz, hone, hk⟩ := he
  refine hs_mono (hs2_mapB _ (fun k ↦ fpV 6 4 (sc.map (ev2 M)) (kv M (ps.getD k gate))) _
    fun k _ ↦ hs_fpAtShort hz hone e.2.2 hk sc _) fun fs hfs p hp ↦ ?_
  have hlen : ps.length = (Whir.finE2 6 4 h kq t cc (by decide) (by decide) (by decide) hh hc hch ht).t := by
    simpa [posOf] using congrArg List.length hp
  rw [hfs]
  apply List.ext_getElem
  · simp [hlen]
  intro k h1 _
  have hk : k < (Whir.finE2 6 4 h kq t cc (by decide) (by decide) (by decide) hh hc hch ht).t := by simpa [hlen] using h1
  have hpk : kToNat (kv M ps[k]) = (p ⟨k, hk⟩ : ℕ) := by
    have e := congrArg (fun l ↦ l[k]?) hp
    simp only [posOf, List.getElem?_map, List.getElem?_eq_getElem (by omega : k < ps.length),
      List.getElem?_ofFn, Option.map_some] at e
    simp only [hk, ↓reduceDIte] at e
    exact Option.some.inj e
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  rw [List.getD_eq_getElem _ _ (by omega : k < ps.length)]
  show fpV 6 4 _ (kv M ps[k]) =
    (Whir.fpolyE 6 4 (sc.map (ev2 M)) Whir.lane0).eval (Whir.domE h hh (p ⟨k, hk⟩))
  rw [domE_apply, ← hpk, ofBits_kToNat, eval_fpolyE]

end Lvm6.QC

end

set_option maxRecDepth 1024

namespace Lvm6.QC

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK

variable {c : Ctx} {M : Mem}

/-- Evaluate one complete block of novel-basis coefficients by splitting its highest index bit. -/
def novelFoldG (z : C2) (factors coeffs : List C2) : ℕ → ℕ → BM C2
  | 0, base => pure (coeffs.getD base z)
  | bits + 1, base => do
    let low ← novelFoldG z factors coeffs bits base
    let high ← novelFoldG z factors coeffs bits (base + 2 ^ bits)
    g2Mul (factors.getD bits z) high low

theorem novelAt_two_pow_add (a : K) {bits j : ℕ} (hb : bits < 64) (hj : j < 2 ^ bits) :
    novelAt (2 ^ bits + j) a = novelAt j a * normVanishingAt bits a := by
  rw [← eval_novel, Lvm6.X.novel_two_pow_add hb hj, Polynomial.eval_mul, eval_novel]
  simp [normVanishing, normVanishingAt, mul_comm, mul_left_comm, mul_assoc]

theorem hs_novelFoldG {z : C2} (hz : ev2 M z = 0) (a : K) (factors coeffs : List C2)
    (bits base : ℕ) (hb : bits ≤ 64)
    (hf : ∀ i < bits, ev2 M (factors.getD i z) = algebraMap K E2 (normVanishingAt i a)) :
    Hs c M (novelFoldG z factors coeffs bits base) fun out ↦ ev2 M out =
      ∑ j ∈ Finset.range (2 ^ bits),
        (coeffs.map (ev2 M)).getD (base + j) 0 * algebraMap K E2 (novelAt j a) := by
  induction bits generalizing base with
  | zero =>
    simp only [novelFoldG]
    apply hs_pure
    have he : novelAt 0 a = 1 := by simp [novelAt]
    rw [ev2_getDz (l := coeffs) rfl hz]
    simp [he]
  | succ bits ih =>
    have hlt : bits < 64 := by omega
    have hf' : ∀ i < bits, ev2 M (factors.getD i z) = algebraMap K E2 (normVanishingAt i a) :=
      fun i hi ↦ hf i (by omega)
    unfold novelFoldG
    refine hs_bind (ih base (by omega) hf') fun low hlo ↦
      hs_bind (ih (base + 2 ^ bits) (by omega) hf') fun high hhi ↦
      hs_mono (hs2_mul _ _ _) fun out ho ↦ ?_
    rw [ho, hlo, hhi, hf bits (by omega), pow_succ, mul_two, Finset.sum_range_add, Finset.mul_sum, add_comm]
    apply congrArg (fun y : E2 ↦ (∑ j ∈ Finset.range (2 ^ bits),
      (coeffs.map (ev2 M)).getD (base + j) 0 * algebraMap K E2 (novelAt j a)) + y)
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [novelAt_two_pow_add a hlt (Finset.mem_range.mp hj), map_mul, Nat.add_assoc]
    ring

/-- Read just the seven normalized vanishing factors needed for 68 coefficients. -/
def fpAtHorner (z : C2) (k : List C2 × List C2) (sc : List C2) (pc : Cell) : BM C2 := do
  let ws ← vChain z k.1 6 0 ⟨pc, z.re⟩
  let factors ← mapB (fun i ↦ nStep z (k.2.getD i z) (ws.getD i z)) (List.range 7)
  let lo ← novelFoldG z factors sc 6 0
  let hi ← novelFoldG z factors sc 2 64
  g2Mul (factors.getD 6 z) hi lo

theorem hs_fpAtHorner {z : C2} (hz : ev2 M z = 0) (k : List C2 × List C2)
    (hk : ConstsOK M z 7 k) (sc : List C2) (pc : Cell) :
    Hs c M (fpAtHorner z k sc pc) fun o ↦ ev2 M o = fpV 6 4 (sc.map (ev2 M)) (kv M pc) := by
  have hzk := kv_re_zero hz
  have hx0 : ev2 M ⟨pc, z.re⟩ = algebraMap K E2 (vanishingAt 0 (kv M pc)) := by
    rw [ev2_mk, hzk, vanishingAt_zero_idx]
    rfl
  unfold fpAtHorner
  refine hs_bind (hs_vChain hz k.1 _ (fun i hi ↦ (hk i hi).1) (kv M pc) _ 0 _ (by decide) hx0) fun ws hws ↦
    hs_bind (hs2_mapB _ (fun i ↦ algebraMap K E2 (normVanishingAt i (kv M pc))) _ fun i hi ↦
      hs_nStep hz i _ _ _ (hk i (List.mem_range.mp hi)).2 (by
        have := List.mem_range.mp hi
        rw [hws i (by omega), zero_add])) fun factors hfs ↦ ?_
  have hf : ∀ i < 7, ev2 M (factors.getD i z) =
      algebraMap K E2 (normVanishingAt i (kv M pc)) := fun i hi ↦ by
    rw [ev2_getDz hfs hz, getD_range_map _ _ hi]
  refine hs_bind (hs_novelFoldG hz (kv M pc) factors sc 6 0 (by decide) (fun i h ↦ hf i (by omega))) fun lo hlo ↦
    hs_bind (hs_novelFoldG hz (kv M pc) factors sc 2 64 (by decide) (fun i h ↦ hf i (by omega))) fun hi hhi ↦
    hs_mono (hs2_mul _ _ _) fun o ho ↦ ?_
  rw [ho, hlo, hhi, hf 6 (by decide), fpV, sum_range_list, sum_range_list]
  simp only [zero_add, Nat.reducePow]
  ac_rfl

def fpGenHorner (sc : List C2) (ps : List Cell) (gate : Cell) : BM (List C2) :=
  fpPreShort gate >>= fun e ↦
    mapB (fun k ↦ fpAtHorner e.1 e.2.2 sc (ps.getD k gate)) (List.range ps.length)

/-- **`FpAt` for the deployed final level.** -/
theorem fpGenHorner_ok (h kq t cc : ℕ) (hh : h ≤ 64)
    (hc : 0 < cc) (hch : cc * h ≤ 128) (ht : t ≤ (kq + 1) * cc) :
    FpAt (Whir.finE2 6 4 h kq t cc (by decide) (by decide) (by decide) hh hc hch ht) (fpGenHorner) := by
  intro c M sc ps gate _
  refine hsA_of_hs (hs_bind (hs_fpPreShort gate) fun e he ↦ ?_)
  obtain ⟨hz, _, hk⟩ := he
  refine hs_mono (hs2_mapB _ (fun k ↦ fpV 6 4 (sc.map (ev2 M)) (kv M (ps.getD k gate))) _
    fun k _ ↦ hs_fpAtHorner hz e.2.2 hk sc _) fun fs hfs p hp ↦ ?_
  have hlen : ps.length = (Whir.finE2 6 4 h kq t cc (by decide) (by decide) (by decide) hh hc hch ht).t := by
    simpa [posOf] using congrArg List.length hp
  rw [hfs]
  apply List.ext_getElem
  · simp [hlen]
  intro k h1 _
  have hk : k < (Whir.finE2 6 4 h kq t cc (by decide) (by decide) (by decide) hh hc hch ht).t := by simpa [hlen] using h1
  have hpk : kToNat (kv M ps[k]) = (p ⟨k, hk⟩ : ℕ) := by
    have e := congrArg (fun l ↦ l[k]?) hp
    simp only [posOf, List.getElem?_map, List.getElem?_eq_getElem (by omega : k < ps.length),
      List.getElem?_ofFn, Option.map_some] at e
    simp only [hk, ↓reduceDIte] at e
    exact Option.some.inj e
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  rw [List.getD_eq_getElem _ _ (by omega : k < ps.length)]
  show fpV 6 4 _ (kv M ps[k]) =
    (Whir.fpolyE 6 4 (sc.map (ev2 M)) Whir.lane0).eval (Whir.domE h hh (p ⟨k, hk⟩))
  rw [domE_apply, ← hpk, ofBits_kToNat, eval_fpolyE]

end Lvm6.QC
