/-
  Stage 2D (`EV-HPQ2`): Fast `FE2`/`FK` twin `fWhirPQ2B` of the deployed 3-level H-PQ2 WHIR
  opening `Lvm6.Whir.PQ.TermP1.whirPPQ2` (`mid0 -> mid1PQ_17 -> V2 bFmt`), plus `tw_whirPQ2B`.
-/
import Lvm6PQ2Bridge
import Lvm6VM2W
import Lvm6VTwH

attribute [local instance high] Module.Flat.self
attribute [local instance high] kfix_normal_of_finite
attribute [local instance high] Field.instIsLocalRing PrincipalIdealRing.isNoetherianRing
  instFaithfulSMul_1 instIsTorsionFree DivisionSemiring.to_moduleIsTorsionFree

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 20000

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Whir Lvm6.Whir.PQ Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.TermP1 Lvm6.Whir.PQ.BLD Lvm6.Whir.PQ2Bridge
open Lvm6.QC.PQ2
open Finset

/-! ## 1. Helper combinators for invariants and `FK` reads -/

private theorem tw_guard' {α β : Type} {d : β → α} (c : Prop) [Decidable c] (fc : Bool) (hc : c ↔ fc = true)
    {k : VerifierProgram α} {fk : VF β} (hk : c → TwinF d k fk) :
    TwinF d (VerifierProgram.require c >>= fun _ => k) (VF.guard fc fk) := by
  intro π tr
  by_cases h : fc = true
  · have hc' : c := hc.mpr h
    have e : (VerifierProgram.require c >>= fun _ => k) = k := by
      show (VerifierProgram.require c).bind _ = _
      rw [VerifierProgram.require, if_pos hc']; rfl
    rw [e, VF.guard, if_pos h]
    exact hk hc' π tr
  · have e : (VerifierProgram.require c >>= fun _ => k) = VerifierProgram.fail := by
      show (VerifierProgram.require c).bind _ = _
      rw [VerifierProgram.require, if_neg (fun hc' => h (hc.mp hc'))]; rfl
    rw [e, VF.guard, if_neg h, replayP_fail]
    exact Option.Rel.none

private theorem tw_bind_inv {α β α' β' : Type} {d : β → α} {d' : β' → α'}
    {p : VerifierProgram α} {fp : VF β} {f : α → VerifierProgram α'} {fg : β → VF β'}
    {P : β → Prop} (hp : TwinF d p fp)
    (hP : ∀ π tr b tr', fp π tr = some (b, tr') → P b)
    (hf : ∀ b, P b → TwinF d' (f (d b)) (fg b)) :
    TwinF d' (p >>= f) (VF.bind fp fg) := by
  intro π tr
  change Option.Rel _ ((fp π tr).bind fun r => fg r.1 π r.2)
    (replayP (VerifierProgram.bind p f) (tr.map (NV.val π)))
  rw [replayP_bind]
  have h := hp π tr
  rcases h1 : fp π tr with _ | ⟨b, tr1⟩ <;>
    rcases h2 : replayP p (tr.map (NV.val π)) with _ | ⟨a, trE⟩ <;>
    rw [h1, h2] at h
  · exact Option.Rel.none
  · cases h
  · cases h
  · cases h with
    | some h =>
      obtain ⟨hd, htr⟩ := h
      dsimp only at hd htr ⊢
      rw [Option.bind_some, Option.bind_some, ← hd, htr]
      exact hf b (hP π tr b tr1 h1) π tr1

private theorem fE2Reads_len : ∀ n π tr l tr', fE2Reads n π tr = some (l, tr') → l.length = n
  | 0, _, _, _, _, h => by
      simp only [fE2Reads, VF.pure, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]; rfl
  | n + 1, π, tr, l, tr', h => by
      simp only [fE2Reads, VF.bind, VF.pure] at h
      cases h1 : fReadF π tr with
      | none => rw [h1] at h; cases h
      | some p1 =>
        rw [h1, Option.bind_some] at h
        cases h2 : fE2Reads n π p1.2 with
        | none => rw [h2] at h; cases h
        | some p2 =>
          rw [h2, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
          rw [← h.1, List.length_cons, fE2Reads_len n π p1.2 p2.1 p2.2 h2]

/-- Read lane 0 directly into `FK`. -/
def decFK (π : ByteArray) (o w : ℕ) : FK :=
  if 8 ≤ w then kAt π o else FK.ofBF64 ((eOfBytes (((bl π).drop o).take w)).limb 0)

theorem toBF64_decFK (π : ByteArray) (o w : ℕ) : FK.toBF64 (decFK π o w) = decK π o w := by
  unfold decFK decK
  split_ifs <;> rfl

/-- Fast `kRead` returning `FK`. -/
def fFKRead : VF FK := fun π tr => (fRead π tr).map fun r => (decFK π r.1.1 r.1.2, r.2)

theorem tw_fkRead : TwinF FK.toBF64 Lvm6.K.kRead fFKRead :=
  twin_map' (R := readR) (fun x => x.limb 0) (fun π ow => decFK π ow.1 ow.2) twin_read fun π ow x hR => by
    simp only [readR] at hR
    show FK.toBF64 (decFK π ow.1 ow.2) = _
    rw [toBF64_decFK, decK_eq, hR]

/-- Fast `kReads n` returning `List FK`. -/
def fFKReads : ℕ → VF (List FK)
  | 0 => VF.pure []
  | n + 1 => VF.bind fFKRead fun x => VF.bind (fFKReads n) fun xs => VF.pure (x :: xs)

theorem tw_fkReads : ∀ n, TwinF (List.map FK.toBF64) (Lvm6.K.kReads n) (fFKReads n)
  | 0 => tw_pure rfl
  | n + 1 => tw_bind (f := fun x => Lvm6.K.kReads n >>= fun xs => pure (x :: xs)) tw_fkRead fun x =>
      tw_bind (tw_fkReads n) fun xs => tw_pure rfl

private theorem fFKReads_len : ∀ n π tr l tr', fFKReads n π tr = some (l, tr') → l.length = n
  | 0, _, _, _, _, h => by
      simp only [fFKReads, VF.pure, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]; rfl
  | n + 1, π, tr, l, tr', h => by
      simp only [fFKReads, VF.bind, VF.pure] at h
      cases h1 : fFKRead π tr with
      | none => rw [h1] at h; cases h
      | some p1 =>
        rw [h1, Option.bind_some] at h
        cases h2 : fFKReads n π p1.2 with
        | none => rw [h2] at h; cases h
        | some p2 =>
          rw [h2, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
          rw [← h.1, List.length_cons, fFKReads_len n π p1.2 p2.1 p2.2 h2]

/-! ## 2. Native `FK`/`FE2` algebra for L2 (`unpackB32FK`, `xPrimeFF`, `wModNFF`, `gEAtFF`) -/

private theorem toBF64_getD (l : List FK) (i : ℕ) :
    FK.toBF64 (l.getD i 0) = (l.map FK.toBF64).getD i 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> simp

private theorem toBF64_list_sum : ∀ l : List FK, FK.toBF64 l.sum = (l.map FK.toBF64).sum
  | [] => FK.toBF64_zero
  | a :: l => by rw [List.sum_cons, FK.toBF64_add, toBF64_list_sum l, List.map_cons, List.sum_cons]

private theorem toE2_list_sum : ∀ l : List FE2, FE2.toE2 l.sum = (l.map FE2.toE2).sum
  | [] => FE2.toE2_zero
  | a :: l => by rw [List.sum_cons, FE2.toE2_add, toE2_list_sum l, List.map_cons, List.sum_cons]

private theorem toE2_zipWith_m2B : ∀ a b : List FE2,
    (List.zipWith m2B a b).map FE2.toE2 = List.zipWith (· * ·) (a.map FE2.toE2) (b.map FE2.toE2)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by
      simp only [List.zipWith_cons_cons, List.map_cons, m2B_mul, FE2.fe2_mul_eq, toE2_zipWith_m2B as bs]

private theorem toE2_zipWith_mulK : ∀ (a : List FE2) (b : List FK),
    (List.zipWith FE2.mulK a b).map FE2.toE2 =
      List.zipWith (fun e k => e * algebraMap K E2 k) (a.map FE2.toE2) (b.map FK.toBF64)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by
      simp only [List.zipWith_cons_cons, List.map_cons, FE2.toE2_mulK, toE2_zipWith_mulK as bs]
      rfl

private theorem toBF64_zipWith_mul : ∀ a b : List FK,
    (List.zipWith (· * ·) a b).map FK.toBF64 = List.zipWith (· * ·) (a.map FK.toBF64) (b.map FK.toBF64)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by
      simp only [List.zipWith_cons_cons, List.map_cons, FK.toBF64_mul, toBF64_zipWith_mul as bs]

/-- Native `FK` `unpackHi`. -/
@[inline] def unpackHiFK (w : FK) : FK := Lvm6.QC.PQ2.cXFK * (FK.frob 32 w + w)

/-- Native `FK` `unpackLo`. -/
@[inline] def unpackLoFK (w : FK) : FK := w + FK.x * unpackHiFK w

/-- Native `FE2 -> FK` coordinate-0 projection `τ`. -/
@[inline] def tauFE2 (e : FE2) : FK := unpackLoFK e.re

private theorem quadC_eq_alg (k : K) : Lvm.Quad.C k = algebraMap K E2 k := rfl

theorem toBF64_unpackHiFK (w : FK) : FK.toBF64 (unpackHiFK w) = unpackHi (FK.toBF64 w) := by
  simp only [unpackHiFK, unpackHi, FK.toBF64_mul, FK.toBF64_add, Lvm6.QC.PQ2.toBF64_frob]

theorem toBF64_unpackLoFK (w : FK) : FK.toBF64 (unpackLoFK w) = unpackLo (FK.toBF64 w) := by
  simp only [unpackLoFK, unpackLo, FK.toBF64_add, FK.toBF64_mul, toBF64_unpackHiFK]
  rfl

theorem toBF64_tauFE2 (e : FE2) : FK.toBF64 (tauFE2 e) = tauE2 (FE2.toE2 e) :=
  toBF64_unpackLoFK e.re

/-- Unpack 256 `K` words into 512 `B32` coefficients in `FK`. -/
def unpackB32FK : List FK → List FK
  | [] => []
  | w :: ws => unpackLoFK w :: unpackHiFK w :: unpackB32FK ws

theorem map_unpackB32FK : ∀ ws : List FK,
    (unpackB32FK ws).map FK.toBF64 = unpackB32K (ws.map FK.toBF64)
  | [] => rfl
  | w :: ws => by
      simp only [unpackB32FK, unpackB32K, List.map_cons, toBF64_unpackLoFK, toBF64_unpackHiFK,
        map_unpackB32FK ws]

/-- Native `FE2` `eqKernelF` using `m2B`. -/
def eqKernelFF (pt : List FE2) : List FE2 :=
  pt.foldl (fun acc r => acc.map (fun x => m2B x (1 + r)) ++ acc.map (fun x => m2B x r)) [1]

theorem map_eqKernelFF (pt : List FE2) :
    (eqKernelFF pt).map FE2.toE2 = eqKernelF (pt.map FE2.toE2) := by
  induction pt using List.reverseRecOn with
  | nil => simp [eqKernelFF, eqKernelF]
  | append_singleton pt r ih =>
    simp only [eqKernelFF, eqKernelF, List.map_append, List.map_cons, List.map_nil,
      List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
    rw [List.map_map, List.map_map, ← ih, List.map_map, List.map_map]
    refine congrArg₂ (· ++ ·) (List.map_congr_left fun x _ => ?_) (List.map_congr_left fun x _ => ?_)
    · simp only [Function.comp_def, m2B_mul, FE2.fe2_mul_eq, FE2.toE2_add, FE2.toE2_one]
    · simp only [Function.comp_def, m2B_mul, FE2.fe2_mul_eq]

/-- Fast carry-less `FK` product via `bmul64` (2 `bmul64` + 2 `rev64` instead of 3 `clmul32`). -/
@[inline] def fkMulB (a b : FK) : FK :=
  ⟨FK.reduce (bmul64 a.val b.val) (rev64 (bmul64 (rev64 a.val) (rev64 b.val)) >>> 1)⟩

private theorem fkMulB_eq (a b : FK) : fkMulB a b = a * b := by
  change (⟨FK.reduce (bmul64 a.val b.val) (rev64 (bmul64 (rev64 a.val) (rev64 b.val)) >>> 1)⟩ : FK) =
    ⟨FK.reduce (FK.clmul64 a.val b.val).lo (FK.clmul64 a.val b.val).hi⟩
  rw [bmul64_eq_lo, ← clmul64_hi_eq]

/-- Fast mixed `FE2 × FK` product via `fkMulB`. -/
@[inline] def mulKB (a : FE2) (k : FK) : FE2 := ⟨fkMulB a.re k, fkMulB a.im k⟩

private theorem mulKB_eq (a : FE2) (k : FK) : mulKB a k = FE2.mulK a k := by
  simp only [mulKB, FE2.mulK, fkMulB_eq]

/-- Native `FK` `novelK` using `fkMulB`. -/
def novelKFKGo : List FK → List FK → List FK
  | b, [] => b
  | b, v :: vs => novelKFKGo (b ++ b.map (fkMulB · v)) vs

def novelKFK (what : List FK) : List FK := novelKFKGo [1] what

private theorem map_novelKFKGo : ∀ (vs b : List FK),
    (novelKFKGo b vs).map FK.toBF64 = novelKGo (b.map FK.toBF64) (vs.map FK.toBF64)
  | [], _ => rfl
  | v :: vs, b => by
      simp only [novelKFKGo, novelKGo, List.map_cons]
      rw [map_novelKFKGo vs, List.map_append, List.map_map, List.map_map]
      congr 2
      refine List.map_congr_left fun x _ => ?_
      simp only [Function.comp_def, fkMulB_eq, FK.toBF64_mul]

theorem map_novelKFK (what : List FK) :
    (novelKFK what).map FK.toBF64 = novelK (what.map FK.toBF64) := by
  simpa [novelKFK, novelK] using map_novelKFKGo what [1]

/-- Native `FE2` `whatE` using precomputed inverse normalizers. -/
def whatEFKGo : List FK → List FK → FE2 → ℕ → List FE2
  | _, _, _, 0 => []
  | r :: rs, ri :: ris, w, n + 1 =>
      FE2.mulK w ri :: whatEFKGo rs ris (FE2.sq w + FE2.mulK w r) n
  | _, _, _, _ + 1 => []

private theorem map_whatEFKGo : ∀ (n : ℕ) (rs ris : List FK) (w : FE2),
    n ≤ rs.length → rs.length = ris.length → (∀ p ∈ rs.zip ris, p.1 * p.2 = 1) →
    (whatEFKGo rs ris w n).map FE2.toE2 = whatE (rs.map FK.toBF64) (FE2.toE2 w) n
  | 0, _, _, _, _, _, _ => by simp [whatEFKGo, whatE]
  | _ + 1, [], _, _, hn, _, _ => absurd hn (by simp)
  | _ + 1, _ :: _, [], _, _, hl, _ => absurd hl (by simp)
  | n + 1, r :: rs, ri :: ris, w, hn, hl, hinv => by
      have h1 : FK.toBF64 ri = (FK.toBF64 r)⁻¹ := by
        have hm := congrArg FK.toBF64 (hinv (r, ri) (by simp))
        rw [FK.toBF64_mul, FK.toBF64_one] at hm
        exact (inv_eq_of_mul_eq_one_right hm).symm
      have ih := map_whatEFKGo n rs ris (FE2.sq w + FE2.mulK w r)
        (by simp at hn; omega) (by simp at hl; omega)
        (fun p hp => hinv p (List.mem_cons_of_mem _ hp))
      simp only [whatEFKGo, whatE, List.map_cons]
      refine congrArg₂ List.cons ?_ ?_
      · rw [FE2.toE2_mulK, quadC_eq_alg, h1]
      · rw [FE2.toE2_add, FE2.toE2_sq, FE2.toE2_mulK, quadC_eq_alg, mul_comm (FE2.toE2 w) (algebraMap K E2 (FK.toBF64 r))] at ih
        exact ih

/-- Native `FE2` `novelE` using `m2B`. -/
def novelEFKGo : List FE2 → List FE2 → List FE2
  | b, [] => b
  | b, v :: vs => novelEFKGo (b ++ b.map (fun x => m2B x v)) vs

def novelEFK (what : List FE2) : List FE2 := novelEFKGo [1] what

private theorem map_novelEFKGo : ∀ (vs b : List FE2),
    (novelEFKGo b vs).map FE2.toE2 = novelEGo (b.map FE2.toE2) (vs.map FE2.toE2)
  | [], _ => rfl
  | v :: vs, b => by
      simp only [novelEFKGo, novelEGo, List.map_cons]
      rw [map_novelEFKGo vs, List.map_append, List.map_map, List.map_map]
      congr 2
      refine List.map_congr_left fun x _ => ?_
      simp only [Function.comp_def, m2B_mul, FE2.fe2_mul_eq]

/-- Native `FE2` `xPrimeE`: `X'_{c'}(ζ)` for `c' < 32`. -/
def xPrimeFF (ζ : FE2) : List FE2 :=
  novelEFK (whatEFKGo xPrimeRootsFK xPrimeRootsInvFK ζ 5)

theorem map_xPrimeFF (ζ : FE2) :
    (xPrimeFF ζ).map FE2.toE2 = xPrimeE (FE2.toE2 ζ) := by
  unfold xPrimeFF xPrimeE novelEFK novelE
  rw [map_novelEFKGo, map_whatEFKGo 5 xPrimeRootsFK xPrimeRootsInvFK ζ (by decide) (by decide)
    xPrimeRoots_inv_ok]
  rfl

/-- Native `FE2` 5-layer forward additive NTT. -/
def nttFwdFF : ℕ → ℕ → ℕ → List FE2 → List FE2
  | 0, _, _, l => l
  | d + 1, layer, blk, l =>
      let half := 2 ^ d
      let lo := l.take half
      let hi := l.drop half
      let t := ntt5TwFK layer blk
      let lo' := List.zipWith (fun a b => a + FE2.mulK b t) lo hi
      let hi' := List.zipWith (· + ·) lo' hi
      nttFwdFF d (layer + 1) (2 * blk) lo' ++ nttFwdFF d (layer + 1) (2 * blk + 1) hi'

private theorem toE2_zipWith_add : ∀ a b : List FE2,
    (List.zipWith (· + ·) a b).map FE2.toE2 = List.zipWith (· + ·) (a.map FE2.toE2) (b.map FE2.toE2)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by
      simp only [List.zipWith_cons_cons, List.map_cons, FE2.toE2_add, toE2_zipWith_add as bs]

private theorem toE2_zipWith_addMulK (t : FK) : ∀ a b : List FE2,
    (List.zipWith (fun u v => u + FE2.mulK v t) a b).map FE2.toE2 =
      List.zipWith (fun u v => u + algebraMap K E2 (FK.toBF64 t) * v)
        (a.map FE2.toE2) (b.map FE2.toE2)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by
      rw [List.zipWith_cons_cons, List.map_cons, List.map_cons, List.map_cons, List.zipWith_cons_cons,
        FE2.toE2_add, FE2.toE2_mulK, quadC_eq_alg, mul_comm (FE2.toE2 b), toE2_zipWith_addMulK t as bs]

theorem map_nttFwdFF : ∀ (d layer blk : ℕ) (l : List FE2),
    (nttFwdFF d layer blk l).map FE2.toE2 = nttFwdE d layer blk (l.map FE2.toE2)
  | 0, _, _, _ => rfl
  | d + 1, layer, blk, l => by
      simp only [nttFwdFF, nttFwdE, List.map_append]
      rw [map_nttFwdFF d, map_nttFwdFF d, toE2_zipWith_add, toE2_zipWith_addMulK,
        List.map_take, List.map_drop]

/-- Native `FE2` 5-layer inverse additive NTT. -/
def nttInvFF : ℕ → ℕ → ℕ → List FE2 → List FE2
  | 0, _, _, l => l
  | d + 1, layer, blk, l =>
      let half := 2 ^ d
      let lo1 := nttInvFF d (layer + 1) (2 * blk) (l.take half)
      let hi1 := nttInvFF d (layer + 1) (2 * blk + 1) (l.drop half)
      let t := ntt5TwFK layer blk
      let hi' := List.zipWith (· + ·) lo1 hi1
      let lo' := List.zipWith (fun a b => a + FE2.mulK b t) lo1 hi'
      lo' ++ hi'

theorem map_nttInvFF : ∀ (d layer blk : ℕ) (l : List FE2),
    (nttInvFF d layer blk l).map FE2.toE2 = nttInvE d layer blk (l.map FE2.toE2)
  | 0, _, _, _ => rfl
  | d + 1, layer, blk, l => by
      simp only [nttInvFF, nttInvE, List.map_append]
      rw [toE2_zipWith_addMulK, toE2_zipWith_add, map_nttInvFF d, map_nttInvFF d,
        List.map_take, List.map_drop]

/-- Native `FE2` `wModNE` via 5-layer additive NTT and `m2B`. -/
def wModNFF (gamma0 v : List FE2) (zeta : FE2) : List FE2 :=
  let g32 := nttFwdFF 4 1 0 gamma0 ++ nttFwdFF 4 1 1 gamma0
  let v32 := nttFwdFF 4 1 0 v ++ nttFwdFF 4 1 1 v
  let prod := List.zipWith m2B g32 v32
  let dd := nttInvFF 5 0 0 prod
  List.zipWith (fun lo hi => lo + m2B zeta hi) (dd.take 16) (dd.drop 16)

private theorem toE2_zipWith_lin (z : FE2) : ∀ a b : List FE2,
    (List.zipWith (fun lo hi => lo + m2B z hi) a b).map FE2.toE2 =
      List.zipWith (fun lo hi => lo + FE2.toE2 z * hi) (a.map FE2.toE2) (b.map FE2.toE2)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by
      rw [List.zipWith_cons_cons, List.map_cons, List.map_cons, List.map_cons, List.zipWith_cons_cons,
        FE2.toE2_add, m2B_mul, FE2.fe2_mul_eq, toE2_zipWith_lin z as bs]

theorem map_wModNFF (gamma0 v : List FE2) (zeta : FE2) :
    (wModNFF gamma0 v zeta).map FE2.toE2 =
      wModNE (gamma0.map FE2.toE2) (v.map FE2.toE2) (FE2.toE2 zeta) := by
  unfold wModNFF wModNE
  rw [toE2_zipWith_lin, List.map_take, List.map_drop, map_nttInvFF, toE2_zipWith_m2B,
    List.map_append, List.map_append, map_nttFwdFF, map_nttFwdFF, map_nttFwdFF, map_nttFwdFF]

/-- Zero-allocation tail-recursive Horner evaluation on a reversed coefficient list. -/
private def polyEvalRevGo (α acc : FE2) : List FE2 → FE2
  | [] => acc
  | c :: cs => polyEvalRevGo α (m2B acc α + c) cs

private theorem toE2_polyEvalRevGo : ∀ (cs : List FE2) (α acc : FE2),
    FE2.toE2 (polyEvalRevGo α acc cs) =
      cs.foldl (fun a c => a * FE2.toE2 α + FE2.toE2 c) (FE2.toE2 acc)
  | [], _, _ => rfl
  | c :: cs, α, acc => by
    simp only [polyEvalRevGo, List.foldl_cons, toE2_polyEvalRevGo cs, FE2.toE2_add, m2B_mul, FE2.fe2_mul_eq]

/-- Native `FE2` Horner evaluation (`polyEvalF` on `m2B`, zero `Array` allocation). -/
def polyEvalPQ2B (cs : List FE2) (α : FE2) : FE2 :=
  polyEvalRevGo α 0 cs.reverse

theorem toE2_polyEvalPQ2B (cs : List FE2) (α : FE2) :
    FE2.toE2 (polyEvalPQ2B cs α) = polyEvalF (cs.map FE2.toE2) (FE2.toE2 α) := by
  unfold polyEvalPQ2B polyEvalF
  rw [toE2_polyEvalRevGo, FE2.toE2_zero, List.foldl_reverse]
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [List.foldr_cons, List.map_cons, ih]

private def prodFE2B : List FE2 → FE2
  | [] => 1
  | d :: ds => m2B d (prodFE2B ds)

private theorem toE2_prodFE2B : ∀ ds : List FE2,
    FE2.toE2 (prodFE2B ds) = (ds.map FE2.toE2).prod
  | [] => FE2.toE2_one
  | d :: ds => by
    simp only [prodFE2B, List.map_cons, List.prod_cons, m2B_mul, FE2.fe2_mul_eq, toE2_prodFE2B ds]

private def batchInvAux (pref : FE2) : List FE2 → List FE2 × FE2
  | [] => ([], 1)
  | d :: ds =>
    let r := batchInvAux (m2B pref d) ds
    (m2B pref r.2 :: r.1, m2B d r.2)

private theorem toE2_batchInvAux : ∀ (ds : List FE2) (pref : FE2),
    FE2.toE2 (batchInvAux pref ds).2 = (ds.map FE2.toE2).prod ∧
    (FE2.toE2 pref * (ds.map FE2.toE2).prod = 1 →
      (batchInvAux pref ds).1.map FE2.toE2 = ds.map (fun d => (FE2.toE2 d)⁻¹))
  | [], pref => ⟨FE2.toE2_one, fun _ => rfl⟩
  | d :: ds, pref => by
    have ih := toE2_batchInvAux ds (m2B pref d)
    have h2 : FE2.toE2 (batchInvAux pref (d :: ds)).2 = ((d :: ds).map FE2.toE2).prod := by
      dsimp only [batchInvAux]
      rw [m2B_mul, FE2.fe2_mul_eq, ih.1, List.map_cons, List.prod_cons]
    refine ⟨h2, fun h1 => ?_⟩
    simp only [batchInvAux, List.map_cons, List.prod_cons] at h1 ⊢
    have h1' : FE2.toE2 (m2B pref d) * (ds.map FE2.toE2).prod = 1 := by
      rw [m2B_mul, FE2.fe2_mul_eq, mul_assoc]; exact h1
    rw [ih.2 h1']
    congr 1
    rw [m2B_mul, FE2.fe2_mul_eq, ih.1]
    have hd : FE2.toE2 d * (FE2.toE2 pref * (ds.map FE2.toE2).prod) = 1 := by
      calc FE2.toE2 d * (FE2.toE2 pref * (ds.map FE2.toE2).prod)
          = FE2.toE2 pref * (FE2.toE2 d * (ds.map FE2.toE2).prod) := by ring
        _ = 1 := h1
    exact (inv_eq_of_mul_eq_one_right hd).symm

/-- Montgomery single-inversion batch inverse on `FE2` (falls back elementwise if any entry is 0). -/
private def batchInvB (ds : List FE2) : List FE2 :=
  let p := prodFE2B ds
  if p == 0 then ds.map (·⁻¹)
  else (batchInvAux p⁻¹ ds).1

private theorem toE2_batchInvB (ds : List FE2) :
    (batchInvB ds).map FE2.toE2 = ds.map (fun d => (FE2.toE2 d)⁻¹) := by
  unfold batchInvB
  dsimp only
  split
  · rw [List.map_map]; exact List.map_congr_left fun _ _ => FE2.toE2_inv _
  · rename_i hne
    have hp0 : FE2.toE2 (prodFE2B ds) ≠ 0 := by
      intro hz
      apply hne
      rw [beq_iff_eq]
      exact FE2.toE2_injective (hz.trans FE2.toE2_zero.symm)
    have h1 : FE2.toE2 (prodFE2B ds)⁻¹ * (ds.map FE2.toE2).prod = 1 := by
      rw [FE2.toE2_inv, ← toE2_prodFE2B, inv_mul_cancel₀ hp0]
    exact (toE2_batchInvAux ds (prodFE2B ds)⁻¹).2 h1

private def gEAtDens (xk : FE2) : ℕ → List FE2 → List FE2
  | 0, _ => []
  | n + 1, xi :: xis => (xk + xi) :: gEAtDens xk n xis
  | n + 1, [] => xk :: gEAtDens xk n []

private theorem gEAtDens_eq (xk : FE2) : ∀ (n : ℕ) (xs : List FE2),
    gEAtDens xk n xs = (List.range n).map fun t => xk + xs.getD t 0
  | 0, _ => rfl
  | n + 1, xi :: xis => by
    rw [gEAtDens, List.range_succ_eq_map, List.map_cons, List.map_map]
    refine congrArg₂ List.cons (by simp [List.getD]) ?_
    rw [gEAtDens_eq xk n xis]
    exact List.map_congr_left fun t _ => by simp [List.getD]
  | n + 1, [] => by
    rw [gEAtDens, List.range_succ_eq_map, List.map_cons, List.map_map]
    refine congrArg₂ List.cons (by simp [List.getD]) ?_
    rw [gEAtDens_eq xk n []]
    exact List.map_congr_left fun t _ => by simp [List.getD]

private def gEAtSum (lanesRev : List FE2) :
    ℕ → List FE2 → List FE2 → List FE2 → List FE2 → FE2 → FE2
  | 0, _, _, _, _, acc => acc
  | n + 1, vs, as, gs, is, acc =>
    let v0 := match vs with | h :: _ => h | [] => 0
    let a0 := match as with | h :: _ => h | [] => 0
    let g0 := match gs with | h :: _ => h | [] => 0
    let i0 := match is with | h :: _ => h | [] => 0
    let st := v0 + polyEvalRevGo a0 0 lanesRev
    gEAtSum lanesRev n vs.tail as.tail gs.tail is.tail (acc + m2B (m2B g0 st) i0)

private theorem gEAtSum_eq (lanes : List FE2) :
    ∀ (n : ℕ) (vs as gs is : List FE2) (acc : FE2),
      gEAtSum lanes.reverse n vs as gs is acc =
        acc + ((List.range n).map fun t =>
          m2B (m2B (gs.getD t 0) (vs.getD t 0 + polyEvalPQ2B lanes (as.getD t 0))) (is.getD t 0)).sum
  | 0, _, _, _, _, acc => by simp [gEAtSum]
  | n + 1, vs, as, gs, is, acc => by
    dsimp only [gEAtSum]
    rw [gEAtSum_eq lanes n vs.tail as.tail gs.tail is.tail,
      List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    have hhd : ∀ l : List FE2, (match l with | h :: _ => h | [] => 0) = l.getD 0 0 := by
      intro l; cases l <;> rfl
    have htl : ∀ (l : List FE2) (t : ℕ), l.tail.getD t 0 = l.getD (t + 1) 0 := by
      intro l t; cases l <;> rfl
    simp only [hhd, htl, Function.comp_def, polyEvalPQ2B, add_assoc]

/-- Native `FE2` `gEAtE` at one domain point `x` (`w4 = Ŵ_4(x)`): batch-inverted, zero-`List.get?`, hoisted `lanesRev`. -/
def gEAtFF (lanes : List FE2) (x w4 : FK) (s_v s_alpha s_xi gamma_t eq4 : List FE2)
    (g0x wx zeta : FE2) : FE2 :=
  let invAll := batchInvB ((FE2.ofK w4 + zeta) :: gEAtDens (FE2.ofK x) 80 s_xi)
  let invW := invAll.headD 0
  let invS := invAll.tail
  let smpSum := gEAtSum lanes.reverse 80 s_v s_alpha gamma_t invS 0
  let lr := (List.zipWith m2B lanes eq4).sum
  smpSum + m2B (m2B g0x lr + wx) invW

theorem toE2_gEAtFF (lanes : List FE2) (x w4 : FK) (s_v s_alpha s_xi gamma_t eq4 : List FE2)
    (g0x wx zeta : FE2) :
    FE2.toE2 (gEAtFF lanes x w4 s_v s_alpha s_xi gamma_t eq4 g0x wx zeta) =
      gEAtE (lanes.map FE2.toE2) (FK.toBF64 x) (FK.toBF64 w4)
        (s_v.map FE2.toE2) (s_alpha.map FE2.toE2) (s_xi.map FE2.toE2)
        (gamma_t.map FE2.toE2) (eq4.map FE2.toE2)
        (FE2.toE2 g0x) (FE2.toE2 wx) (FE2.toE2 zeta) := by
  unfold gEAtFF gEAtE gEAtEN
  set invAll := batchInvB ((FE2.ofK w4 + zeta) :: gEAtDens (FE2.ofK x) 80 s_xi)
  have hinvAll : invAll.map FE2.toE2 =
      (FE2.toE2 (FE2.ofK w4 + zeta))⁻¹ :: (gEAtDens (FE2.ofK x) 80 s_xi).map (fun d => (FE2.toE2 d)⁻¹) := by
    simpa [invAll] using toE2_batchInvB ((FE2.ofK w4 + zeta) :: gEAtDens (FE2.ofK x) 80 s_xi)
  have hinvW : FE2.toE2 (invAll.headD 0) = (FE2.toE2 (FE2.ofK w4 + zeta))⁻¹ := by
    cases h : invAll with
    | nil => simp [h] at hinvAll
    | cons a as => simp [h] at hinvAll; exact hinvAll.1
  have hinvS : invAll.tail.map FE2.toE2 =
      (List.range 80).map (fun t => (FE2.toE2 (FE2.ofK x) + FE2.toE2 (s_xi.getD t 0))⁻¹) := by
    cases h : invAll with
    | nil => simp [h] at hinvAll
    | cons a as =>
      simp only [h, List.tail_cons, List.map_cons, List.cons.injEq, gEAtDens_eq, List.map_map] at hinvAll ⊢
      rw [hinvAll.2]
      refine List.map_congr_left fun t _ => ?_
      simp only [Function.comp_def, FE2.toE2_add]
  dsimp only
  rw [gEAtSum_eq, zero_add, FE2.toE2_add, toE2_list_sum, List.map_map, m2B_mul, FE2.fe2_mul_eq,
    FE2.toE2_add, m2B_mul, FE2.fe2_mul_eq, toE2_list_sum, toE2_zipWith_m2B, hinvW, FE2.toE2_add,
    toE2_ofK']
  refine congrArg₂ (· + ·) (congrArg List.sum (List.map_congr_left fun t ht => ?_)) rfl
  have hlt : t < 80 := List.mem_range.mp ht
  have hget : FE2.toE2 (invAll.tail.getD t 0) = (FE2.toE2 (FE2.ofK x) + FE2.toE2 (s_xi.getD t 0))⁻¹ := by
    rw [toE2_getD, hinvS, List.getD_eq_getElem _ 0 (by simp [hlt]), List.getElem_map, List.getElem_range]
  simp only [Function.comp_def, m2B_mul, FE2.fe2_mul_eq, FE2.toE2_add, toE2_polyEvalPQ2B,
    toE2_getD, hget, toE2_ofK']

/-! ## 3. Running power sum starting at `λ^1` (no-OOD L1 -> L2 glue) -/

/-- `(Σ_{k<n} λ^(k+1) f(k), λ^(n+1))`, with a running power (using `m2B`). -/
def psum1B (lam : FE2) (f : ℕ → FE2) : ℕ → FE2 × FE2
  | 0 => (0, lam)
  | n + 1 => let r := psum1B lam f n; (r.1 + m2B r.2 (f n), m2B r.2 lam)

theorem toE2_psum1B (lam : FE2) (f : ℕ → FE2) : ∀ n,
    FE2.toE2 (psum1B lam f n).1 = ∑ k ∈ range n, FE2.toE2 lam ^ (k + 1) * FE2.toE2 (f k) ∧
    FE2.toE2 (psum1B lam f n).2 = FE2.toE2 lam ^ (n + 1)
  | 0 => ⟨by simp [psum1B], by simp [psum1B]⟩
  | n + 1 => by
      obtain ⟨h1, h2⟩ := toE2_psum1B lam f n
      refine ⟨?_, ?_⟩
      · show FE2.toE2 ((psum1B lam f n).1 + m2B (psum1B lam f n).2 (f n)) = _
        rw [FE2.toE2_add, m2B_mul, FE2.fe2_mul_eq, h1, h2, sum_range_succ]
      · show FE2.toE2 (m2B (psum1B lam f n).2 lam) = _
        rw [m2B_mul, FE2.fe2_mul_eq, h2]; ring

/-- No-OOD L1 -> L2 glued weight (`mid1PQ_17.wGlue`). -/
def glue1PQ2B (t : ℕ) (φ : List FE2 → FE2) (lam : FE2) (pk : ℕ → ℕ) (y : List FE2) : FE2 :=
  φ y + (psum1B lam (fun k => colGoB 13 (nwFH (kOfNat (pk k))) y) t).1

/-- No-OOD L1 -> L2 glued claim (`gluedC0`). -/
def gluedC0FB (σ lam : FE2) (t : ℕ) (c : List FE2) : FE2 :=
  σ + (psum1B lam (fun k => c.getD k 0) t).1

theorem gluedC0FB_eq (t : ℕ) (σ lam : FE2) (c : List FE2) :
    gluedC0 (FE2.toE2 σ) (FE2.toE2 lam) (fun k : Fin t => FE2.toE2 (c.getD k 0)) =
      FE2.toE2 (gluedC0FB σ lam t c) := by
  unfold gluedC0 gluedC0FB
  rw [FE2.toE2_add, (toE2_psum1B lam (fun k => c.getD k 0) t).1,
    Fin.sum_univ_eq_sum_range (fun k => FE2.toE2 lam ^ (k + 1) * FE2.toE2 (c.getD k 0))]

theorem glue1PQ2B_eq (w : Whir.WtE.Wt 0) (φ : List FE2 → FE2)
    (hφ : ∀ x : List FE2, w.2 (x.map FE2.toE2) = FE2.toE2 (φ x))
    (o : TailOutPQ E2 159 46 (2 ^ 18)) (lam : FE2) (hlam : o.lam = FE2.toE2 lam)
    (pk : ℕ → ℕ) (hpk : ∀ k : Fin 46, (o.ps k : ℕ) = pk k) (x : List FE2) :
    (mid1PQ_17.wGlue w o).2 (x.map FE2.toE2) = FE2.toE2 (glue1PQ2B 46 φ lam pk x) := by
  show w.2 (x.map FE2.toE2) + ∑ k : Fin 46, o.lam ^ ((k : ℕ) + 1) * Whir.colL 13 (o.ps k) (x.map FE2.toE2) = _
  have hcol : ∀ k : Fin 46, Whir.colL 13 (o.ps k) (x.map FE2.toE2) =
      FE2.toE2 (colGoB 13 (nwFH (kOfNat (pk k))) x) := fun k => by
    rw [hpk k, colGoB_eq, nwFH_eq, colGo_eq, toE2_colLF 13 (pk k) (by norm_num) x]
  simp only [hcol]
  rw [hφ, hlam, Fin.sum_univ_eq_sum_range (fun k => FE2.toE2 lam ^ (k + 1) * FE2.toE2 (colGoB 13 (nwFH (kOfNat (pk k))) x)),
    ← (toE2_psum1B lam _ 46).1, ← FE2.toE2_add]
  rfl

/-! ## 4. L2 inner protocol (`fInnerPQ2B`) and terminal query check (`fTermPQ2B`) -/

/-- Fast `OutD` in the word field. -/
structure OutDF where
  rs : List FE2
  h : List FE2
  ζ : FE2
  V : List FE2

/-- Decoding `OutDF` to `OutD`. -/
def OutDF.dec (o : OutDF) : OutD :=
  ⟨o.rs.map FE2.toE2, o.h.map FE2.toE2, FE2.toE2 o.ζ, o.V.map FE2.toE2⟩

/-- One fast L2 sumcheck round (`roundD`). -/
def fRoundD (st : FE2 × List FE2) : VF (FE2 × List FE2) :=
  VF.bind (fE2Reads 2) fun m =>
  VF.bind (fGrp 2 0) fun rv =>
    let r := rv.getD 0 0
    let c0 := m.getD 0 0
    let c2 := m.getD 1 0
    VF.pure (c0 + m2B r (st.1 + c2) + m2B (m2B r r) c2, st.2 ++ [r])

private theorem tw_roundD (st : FE2 × List FE2) :
    TwinF (fun p : FE2 × List FE2 => (FE2.toE2 p.1, p.2.map FE2.toE2))
      (roundD (FE2.toE2 st.1, st.2.map FE2.toE2)) (fRoundD st) := by
  unfold roundD fRoundD
  refine tw_bind (tw_readFs 2) fun m => tw_bind (tw_grp 2 0) fun rv => tw_pure ?_
  refine Prod.ext ?_ ?_
  · show FE2.toE2 (m.getD 0 0 + m2B (rv.getD 0 0) (st.1 + m.getD 1 0) +
        m2B (m2B (rv.getD 0 0) (rv.getD 0 0)) (m.getD 1 0)) = _
    simp only [m2B_mul, FE2.toE2_add, FE2.fe2_mul_eq, toE2_getD, Whir.gv, Fin.val_zero, pow_two]
  · simp only [List.map_append, List.map_cons, List.map_nil, toE2_getD, Whir.gv, Fin.val_zero]

/-- `k` fast L2 sumcheck rounds (`roundsD`). -/
def fRoundsD : ℕ → FE2 × List FE2 → VF (FE2 × List FE2)
  | 0, st => VF.pure st
  | k + 1, st => VF.bind (fRoundD st) (fRoundsD k)

private theorem tw_roundsD : ∀ (k : ℕ) (st : FE2 × List FE2),
    TwinF (fun p : FE2 × List FE2 => (FE2.toE2 p.1, p.2.map FE2.toE2))
      (roundsD k (FE2.toE2 st.1, st.2.map FE2.toE2)) (fRoundsD k st)
  | 0, _ => tw_pure rfl
  | k + 1, st => tw_bind (tw_roundD st) fun st' => tw_roundsD k st'

private theorem fRoundD_len (st : FE2 × List FE2) π tr st' tr'
    (h : fRoundD st π tr = some (st', tr')) : st'.2.length = st.2.length + 1 := by
  simp only [fRoundD, VF.bind, VF.pure] at h
  cases h1 : fE2Reads 2 π tr with
  | none => rw [h1] at h; cases h
  | some p1 =>
    rw [h1, Option.bind_some] at h
    cases h2 : fGrp 2 0 π p1.2 with
    | none => rw [h2] at h; cases h
    | some p2 =>
      rw [h2, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]; simp

private theorem fRoundsD_len : ∀ (k : ℕ) (st : FE2 × List FE2) π tr st' tr',
    fRoundsD k st π tr = some (st', tr') → st'.2.length = st.2.length + k
  | 0, st, _, _, st', _, h => by
      simp only [fRoundsD, VF.pure, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]; omega
  | k + 1, st, π, tr, st', tr', h => by
      simp only [fRoundsD, VF.bind] at h
      cases h1 : fRoundD st π tr with
      | none => rw [h1] at h; cases h
      | some p1 =>
        rw [h1, Option.bind_some] at h
        have hlen1 := fRoundD_len st π tr p1.1 p1.2 h1
        have hlen2 := fRoundsD_len k p1.1 π p1.2 st' tr' h
        omega

/-- Native `FE2` `r58`. -/
def r58F (rs : List FE2) : FE2 :=
  m2B (m2B (m2B (rs.getD 4 0) (rs.getD 5 0)) (rs.getD 6 0)) (rs.getD 7 0)

theorem toE2_r58F (rs : List FE2) : FE2.toE2 (r58F rs) = r58 (rs.map FE2.toE2) := by
  simp only [r58F, r58, m2B_mul, FE2.fe2_mul_eq, toE2_getD]

/-- Native `FE2` `hAt` via `xPrimeFF`. -/
def hAtF (hv : List FE2) (ζ : FE2) : FE2 :=
  let xp := xPrimeFF ζ
  (List.zipWith m2B (hv.take 32) xp).sum

private theorem list_sum_getD' {α : Type*} [AddCommMonoid α] :
    ∀ (l : List α), l.sum = ∑ i ∈ range l.length, l.getD i 0
  | [] => by simp
  | a :: l => by
      rw [List.sum_cons, List.length_cons, sum_range_succ', List.getD_cons_zero,
        list_sum_getD' l, add_comm]
      rfl

theorem toE2_hAtF (hv : List FE2) (hhv : hv.length = 32) (ζ : FE2) :
    FE2.toE2 (hAtF hv ζ) = hAt (hv.map FE2.toE2) (FE2.toE2 ζ) := by
  unfold hAtF hAt
  have hxpLen : (xPrimeFF ζ).length = 32 := by
    have hgo : ∀ (vs b : List FE2), (novelEFKGo b vs).length = b.length * 2 ^ vs.length := by
      intro vs; induction vs with
      | nil => intro b; simp [novelEFKGo]
      | cons v vs ih => intro b; rw [novelEFKGo, ih, List.length_append, List.length_map, List.length_cons, pow_succ]; ring
    have hw : (whatEFKGo xPrimeRootsFK xPrimeRootsInvFK ζ 5).length = 5 := by
      simp [whatEFKGo, xPrimeRootsFK, xPrimeRootsInvFK]
    unfold xPrimeFF novelEFK
    rw [hgo, hw]; rfl
  have htk : hv.take 32 = hv := List.take_of_length_le (by omega)
  rw [htk, toE2_list_sum, toE2_zipWith_m2B, list_sum_getD', List.length_zipWith,
    List.length_map, List.length_map, hhv, hxpLen, min_self]
  refine sum_congr rfl fun c hc => ?_
  have hc32 : c < 32 := mem_range.1 hc
  rw [List.getD_eq_getElem _ 0 (by rw [List.length_zipWith, List.length_map, List.length_map, hhv, hxpLen, min_self]; exact hc32),
    List.getElem_zipWith,
    ← List.getD_eq_getElem (hv.map FE2.toE2) 0 (by rw [List.length_map, hhv]; exact hc32),
    ← List.getD_eq_getElem ((xPrimeFF ζ).map FE2.toE2) 0 (by rw [List.length_map, hxpLen]; exact hc32),
    map_xPrimeFF, xPrimeE_eq_Xp hc32]

/-- Native `FE2` `v15`. -/
def v15F (rs hv vv : List FE2) (ζ : FE2) : FE2 :=
  let eqm := eqKernelFF ((rs.drop 4).take 4)
  let midSum := (List.zipWith m2B (eqm.take 15) (vv.take 15)).sum
  m2B (hAtF hv ζ + midSum) (r58F rs)⁻¹

theorem toE2_v15F (rs hv vv : List FE2) (hrs : rs.length = 13) (hhv : hv.length = 32)
    (hvv : vv.length = 15) (ζ : FE2) :
    FE2.toE2 (v15F rs hv vv ζ) =
      v15 (rs.map FE2.toE2) (hv.map FE2.toE2) (vv.map FE2.toE2) (FE2.toE2 ζ) := by
  unfold v15F v15
  have hmidLen : ((rs.drop 4).take 4).length = 4 := by rw [List.length_take, List.length_drop, hrs]; decide
  have heqLen : (eqKernelFF ((rs.drop 4).take 4)).length = 16 := by
    have h := congrArg List.length (map_eqKernelFF ((rs.drop 4).take 4))
    rw [List.length_map, eqKernelF_length, List.length_map, hmidLen] at h
    norm_num at h; exact h
  have htk15 : vv.take 15 = vv := List.take_of_length_le (by omega)
  have htkEq : ((eqKernelFF ((rs.drop 4).take 4)).take 15).length = 15 := by
    rw [List.length_take, heqLen]; omega
  rw [m2B_mul, FE2.fe2_mul_eq, FE2.toE2_add, toE2_hAtF hv hhv ζ, FE2.toE2_inv, toE2_r58F,
    div_eq_mul_inv]
  congr 2
  rw [htk15, toE2_list_sum, toE2_zipWith_m2B, list_sum_getD', List.length_zipWith,
    List.length_map, List.length_map, htkEq, hvv, min_self]
  refine sum_congr rfl fun u hu => ?_
  have hu15 : u < 15 := mem_range.1 hu
  rw [List.getD_eq_getElem _ 0 (by rw [List.length_zipWith, List.length_map, List.length_map, htkEq, hvv, min_self]; exact hu15),
    List.getElem_zipWith,
    ← List.getD_eq_getElem (vv.map FE2.toE2) 0 (by rw [List.length_map, hvv]; exact hu15),
    List.getElem_map, List.getElem_take,
    ← List.getElem_map FE2.toE2 (h := by rw [List.length_map, heqLen]; omega),
    ← List.getD_eq_getElem ((eqKernelFF ((rs.drop 4).take 4)).map FE2.toE2) 0 (by rw [List.length_map, heqLen]; omega),
    map_eqKernelFF, eqKernelF_getD_eq_eqAt _ u (by rw [List.length_map, hmidLen]; omega),
    List.map_take, List.map_drop]

private theorem sum_eqAt_hv (rs hv : List FE2) (hrs : rs.length = 13) (hhv : hv.length = 32) :
    FE2.toE2 (List.zipWith m2B (eqKernelFF (rs.drop 8)) hv).sum =
      ∑ c ∈ range 32, eqAt ((rs.map FE2.toE2).drop 8) c * (hv.map FE2.toE2).getD c 0 := by
  have hdLen : (rs.drop 8).length = 5 := by simp [hrs]
  have heqLen : (eqKernelFF (rs.drop 8)).length = 32 := by
    have h := congrArg List.length (map_eqKernelFF (rs.drop 8))
    rw [List.length_map, eqKernelF_length, List.length_map, hdLen] at h
    norm_num at h; exact h
  rw [toE2_list_sum, toE2_zipWith_m2B, list_sum_getD', List.length_zipWith,
    List.length_map, List.length_map, heqLen, hhv, min_self]
  refine sum_congr rfl fun c hc => ?_
  have hc32 : c < 32 := mem_range.1 hc
  rw [List.getD_eq_getElem _ 0 (by rw [List.length_zipWith, List.length_map, List.length_map, heqLen, hhv, min_self]; exact hc32),
    List.getElem_zipWith,
    ← List.getD_eq_getElem ((eqKernelFF (rs.drop 8)).map FE2.toE2) 0 (by rw [List.length_map, heqLen]; exact hc32),
    ← List.getD_eq_getElem (hv.map FE2.toE2) 0 (by rw [List.length_map, hhv]; exact hc32),
    map_eqKernelFF, eqKernelF_getD_eq_eqAt _ c (by rw [List.length_map, hdLen]; exact hc32),
    List.map_drop]

/-- Fast L2 inner protocol (`innerD`): evaluates `φ st.2` ONCE (using `wTil_of_MA`). -/
def fInnerPQ2B (φ : List FE2 → FE2) (σ : FE2) : VF OutDF :=
  VF.bind (fRoundsD 13 (σ, [])) fun st =>
  VF.bind (fE2Reads 32) fun hv =>
  VF.guard (st.1 == m2B (φ st.2) (List.zipWith m2B (eqKernelFF (st.2.drop 8)) hv).sum) <|
  VF.bind (fGrp 6 0) fun zv =>
    let ζ := zv.getD 0 0
    VF.guard (ζ.im != 0) <|
    VF.bind (fE2Reads 15) fun vv =>
    VF.guard (r58F st.2 != 0) <|
      VF.pure ⟨st.2, hv, ζ, vv ++ [v15F st.2 hv vv ζ]⟩

/-- Fast L2 terminal check over all 17 queries (`termPQ (V2 bFmt)`). -/
def termPQ2Check (π : ByteArray) (sv v : List FE2) (bo : OutDF) (γv : List FE2)
    (rv : List FK) (qv : List FE2) (r : RowsF) : Bool :=
  let g0 := List.ofFn fun j : Fin 16 => γv.getD (80 + j.val) 0
  let gammaT := List.ofFn fun j : Fin 80 => γv.getD j.val 0
  let s_xi := List.ofFn fun j : Fin 80 => sv.getD (2 * j.val) 0
  let s_alpha := List.ofFn fun j : Fin 80 => sv.getD (2 * j.val + 1) 0
  let eq4 := eqKernelFF (bo.rs.take 4)
  let wMod := wModNFF g0 bo.V bo.ζ
  let unp := unpackB32FK rv
  (List.finRange 17).all fun q =>
    let p := posNF 17 7 qv q
    let xq := pointB32FK 17 p
    let wh := whatKFKGo domRootsFK domRootsInvFK xq 9
    let nov := novelKFK wh
    let nov4 := nov.take 16
    let lanes := (List.range 16).map fun u => laneF false π r r.os[(q : ℕ)]? u
    let g0x := (List.zipWith mulKB g0 nov4).sum
    let wx := (List.zipWith mulKB wMod nov4).sum
    let gp := (List.zipWith fkMulB unp nov).sum
    tauFE2 (gEAtFF lanes xq (wh.getD 4 0) v s_alpha s_xi gammaT eq4 g0x wx bo.ζ) == gp

/-- Fast L2 `respOKD` guard. -/
def respOKF (rv : List FK) : Bool := unpackHiFK (rv.getD 255 0) == 0

private theorem respOKF_iff (rv : List FK) :
    respOKD (rv.map FK.toBF64) = true ↔ respOKF rv = true := by
  unfold respOKD respOKF
  rw [decide_eq_true_iff, beq_iff_eq, ← toBF64_getD]
  have h : unpackHiK (FK.toBF64 (rv.getD 255 0)) = FK.toBF64 (unpackHiFK (rv.getD 255 0)) :=
    (toBF64_unpackHiFK _).symm
  rw [h, ← FK.toBF64_zero, FK.toBF64_inj]

/-- Fast L2 terminal protocol (`termPQ (V2 bFmt)`). -/
def fTermPQ2B (sv v : List FE2) (bo : OutDF) : VF Bool :=
  VF.bind (fGrp 4 95) fun γv =>
  VF.bind (fFKReads 256) fun rv =>
  VF.guard (respOKF rv) <|
  VF.bind fSep fun _ =>
  VF.bind (fGrp 17 2) fun qv =>
  VF.bind (fQuery 2 (posListF 17 7 17 qv)) fun r =>
    fun π tr => if termPQ2Check π sv v bo γv rv qv r then some (true, tr) else none

/-- Fast L2 `finPQP (V2 bFmt)`. -/
def fFinPQ2B (sv v : List FE2) (φ : List FE2 → FE2) (σ : FE2) : VF Bool :=
  VF.bind (fInnerPQ2B φ σ) (fTermPQ2B sv v)

private theorem toBF64_pointB32FK (h p : ℕ) :
    FK.toBF64 (pointB32FK h p) = pointB32 h p := by
  unfold pointB32FK pointB32
  rw [toBF64_list_sum, List.map_map, list_sum_getD', List.length_map, List.length_range]
  refine sum_congr rfl fun z hz => ?_
  have hzh : z < h := mem_range.1 hz
  rw [List.getD_eq_getElem _ 0 (by rw [List.length_map, List.length_range]; exact hzh),
    List.getElem_map, List.getElem_range]
  dsimp only [Function.comp_def]
  split_ifs <;> simp

private theorem termPQ2Check_iff (π : ByteArray) (sv v : List FE2) (bo : OutDF) (γv : List FE2)
    (rv : List FK) (qv : List FE2) (r : RowsF)
    (hsmp : smpOKD (Whir.gv (sv.map FE2.toE2)) = true)
    (hadm : admD bo.dec) (hrs : 4 ≤ bo.rs.length) (hVlen : bo.V.length = 16)
    (hrvLen : rv.length = 256) (hrvOk : respOKD (rv.map FK.toBF64) = true) :
    termPQ2Check π sv v bo γv rv qv r = true ↔
      ∀ q : Fin 17,
        pvD bFmt (Whir.gv (sv.map FE2.toE2)) (v.map FE2.toE2) bo.dec (Whir.gv (γv.map FE2.toE2))
          ((V2 bFmt).pos (Whir.gv (qv.map FE2.toE2))) (r.dec π) q =
          (RespD (rv.map FK.toBF64)).eval ((N2 bFmt).dom ((V2 bFmt).pos (Whir.gv (qv.map FE2.toE2)) q)) := by
  unfold termPQ2Check
  rw [List.all_eq_true]
  constructor
  · intro h q
    have hq := beq_iff_eq.mp (h q (List.mem_finRange q))
    have hp : (((V2 bFmt).pos (Whir.gv (qv.map FE2.toE2)) q : Fin (2 ^ 17)) : ℕ) = posNF 17 7 qv q :=
      posE2_val 17 7 3 17 (by decide) (by decide) qv q
    have hiff := termCheck_iff_gEAtE (Whir.gv (sv.map FE2.toE2)) (v.map FE2.toE2) bo.dec
      (Whir.gv (γv.map FE2.toE2)) bo.dec.V (rv.map FK.toBF64)
      ((V2 bFmt).pos (Whir.gv (qv.map FE2.toE2))) (r.dec π) q
      hsmp hadm (by simp [OutDF.dec]; exact hrs) (by simp [OutDF.dec]; exact hVlen)
      (fun _ _ => rfl) (by simp [hrvLen]) hrvOk
    refine hiff.mpr ?_
    have hqK := congrArg FK.toBF64 hq
    simp only [show mulKB = FE2.mulK from funext₂ mulKB_eq, show fkMulB = (· * ·) from funext₂ fkMulB_eq] at hqK
    rw [toBF64_tauFE2, toE2_gEAtFF, toBF64_list_sum, toBF64_zipWith_mul, map_unpackB32FK,
      map_novelKFK, toBF64_getD, map_eqKernelFF, List.map_take,
      toE2_list_sum, toE2_zipWith_mulK, toE2_list_sum, toE2_zipWith_mulK,
      map_wModNFF, List.map_take, map_novelKFK,
      whatKFKGo_eq_whatK 9 domRootsFK domRootsInvFK _ (by decide) (by decide) domRoots_inv_ok,
      toBF64_pointB32FK, ← hp] at hqK
    have hg0 : (List.ofFn fun j : Fin 16 => γv.getD (80 + j.val) 0).map FE2.toE2 =
        List.ofFn fun j : Fin 16 => Whir.gv (k := 96) (γv.map FE2.toE2) ⟨80 + j.val, by omega⟩ := by
      rw [List.map_ofFn]; congr 1; funext j; exact toE2_getD γv _
    have hgt : (List.ofFn fun j : Fin 80 => γv.getD j.val 0).map FE2.toE2 =
        List.ofFn fun j : Fin 80 => Whir.gv (k := 96) (γv.map FE2.toE2) ⟨j.val, by omega⟩ := by
      rw [List.map_ofFn]; congr 1; funext j; exact toE2_getD γv _
    have hxi : (List.ofFn fun j : Fin 80 => sv.getD (2 * j.val) 0).map FE2.toE2 =
        List.ofFn fun j : Fin 80 => Whir.gv (k := 160) (sv.map FE2.toE2) ⟨2 * j.val, by omega⟩ := by
      rw [List.map_ofFn]; congr 1; funext j; exact toE2_getD sv _
    have hal : (List.ofFn fun j : Fin 80 => sv.getD (2 * j.val + 1) 0).map FE2.toE2 =
        List.ofFn fun j : Fin 80 => Whir.gv (k := 160) (sv.map FE2.toE2) ⟨2 * j.val + 1, by omega⟩ := by
      rw [List.map_ofFn]; congr 1; funext j; exact toE2_getD sv _
    have hlan : ((List.range 16).map fun u => laneF false π r r.os[(q : ℕ)]? u).map FE2.toE2 =
        (List.range 16).map fun u => Whir.laneVal false (Whir.rowAt (r.dec π) q) u := by
      rw [List.map_map]; refine List.map_congr_left fun u _ => ?_
      exact (laneVal_eq false π r q u).symm
    rw [hg0, hgt, hxi, hal, hlan] at hqK
    exact hqK
  · intro h q _
    rw [beq_iff_eq]
    have hp : (((V2 bFmt).pos (Whir.gv (qv.map FE2.toE2)) q : Fin (2 ^ 17)) : ℕ) = posNF 17 7 qv q :=
      posE2_val 17 7 3 17 (by decide) (by decide) qv q
    have hiff := termCheck_iff_gEAtE (Whir.gv (sv.map FE2.toE2)) (v.map FE2.toE2) bo.dec
      (Whir.gv (γv.map FE2.toE2)) bo.dec.V (rv.map FK.toBF64)
      ((V2 bFmt).pos (Whir.gv (qv.map FE2.toE2))) (r.dec π) q
      hsmp hadm (by simp [OutDF.dec]; exact hrs) (by simp [OutDF.dec]; exact hVlen)
      (fun _ _ => rfl) (by simp [hrvLen]) hrvOk
    have hqK := hiff.mp (h q)
    apply FK.toBF64_injective
    simp only [show mulKB = FE2.mulK from funext₂ mulKB_eq, show fkMulB = (· * ·) from funext₂ fkMulB_eq]
    rw [toBF64_tauFE2, toE2_gEAtFF, toBF64_list_sum, toBF64_zipWith_mul, map_unpackB32FK,
      map_novelKFK, toBF64_getD, map_eqKernelFF, List.map_take,
      toE2_list_sum, toE2_zipWith_mulK, toE2_list_sum, toE2_zipWith_mulK,
      map_wModNFF, List.map_take, map_novelKFK,
      whatKFKGo_eq_whatK 9 domRootsFK domRootsInvFK _ (by decide) (by decide) domRoots_inv_ok,
      toBF64_pointB32FK, ← hp]
    have hg0 : (List.ofFn fun j : Fin 16 => γv.getD (80 + j.val) 0).map FE2.toE2 =
        List.ofFn fun j : Fin 16 => Whir.gv (k := 96) (γv.map FE2.toE2) ⟨80 + j.val, by omega⟩ := by
      rw [List.map_ofFn]; congr 1; funext j; exact toE2_getD γv _
    have hgt : (List.ofFn fun j : Fin 80 => γv.getD j.val 0).map FE2.toE2 =
        List.ofFn fun j : Fin 80 => Whir.gv (k := 96) (γv.map FE2.toE2) ⟨j.val, by omega⟩ := by
      rw [List.map_ofFn]; congr 1; funext j; exact toE2_getD γv _
    have hxi : (List.ofFn fun j : Fin 80 => sv.getD (2 * j.val) 0).map FE2.toE2 =
        List.ofFn fun j : Fin 80 => Whir.gv (k := 160) (sv.map FE2.toE2) ⟨2 * j.val, by omega⟩ := by
      rw [List.map_ofFn]; congr 1; funext j; exact toE2_getD sv _
    have hal : (List.ofFn fun j : Fin 80 => sv.getD (2 * j.val + 1) 0).map FE2.toE2 =
        List.ofFn fun j : Fin 80 => Whir.gv (k := 160) (sv.map FE2.toE2) ⟨2 * j.val + 1, by omega⟩ := by
      rw [List.map_ofFn]; congr 1; funext j; exact toE2_getD sv _
    have hlan : ((List.range 16).map fun u => laneF false π r r.os[(q : ℕ)]? u).map FE2.toE2 =
        (List.range 16).map fun u => Whir.laneVal false (Whir.rowAt (r.dec π) q) u := by
      rw [List.map_map]; refine List.map_congr_left fun u _ => ?_
      exact (laneVal_eq false π r q u).symm
    rw [hg0, hgt, hxi, hal, hlan]
    exact hqK

theorem tw_termPQ2B (sv v : List FE2) (bo : OutDF)
    (hsmp : smpOKD (Whir.gv (sv.map FE2.toE2)) = true)
    (hadm : admD bo.dec) (hrs : 4 ≤ bo.rs.length) (hVlen : bo.V.length = 16) :
    TwinF id (termPQ Whir.chalE2 (V2 bFmt) (Whir.gv (sv.map FE2.toE2)) (v.map FE2.toE2) bo.dec)
      (fTermPQ2B sv v bo) := by
  unfold termPQ fTermPQ2B
  refine tw_bind (tw_grp 4 95) fun γv => ?_
  refine tw_bind_inv (tw_fkReads 256) (fun π tr rv tr' h => fFKReads_len 256 π tr rv tr' h) fun rv hrvLen => ?_
  refine tw_guard' _ _ (respOKF_iff rv) fun hrvOk => ?_
  refine tw_bind tw_sep fun _ => tw_bind (tw_grp 17 2) fun qv => ?_
  have hps : (List.ofFn fun k : Fin (V2 bFmt).t => (((V2 bFmt).pos (Whir.gv (qv.map FE2.toE2)) k : Fin (2 ^ 17)) : ℕ)) =
      posListF 17 7 17 qv :=
    congrArg List.ofFn (funext fun k => posE2_val 17 7 3 17 (by decide) (by decide) qv k)
  rw [hps]
  refine tw_bindR (twin_query 2 (posListF 17 7 17 qv)) fun π r rows hr tr => ?_
  subst hr
  have hchk := termPQ2Check_iff π sv v bo γv rv qv r hsmp hadm hrs hVlen hrvLen hrvOk
  by_cases hok : termPQ2Check π sv v bo γv rv qv r = true
  · rw [ite_eq_left hok]
    split_ifs with hif
    · exact Option.Rel.some ⟨rfl, rfl⟩
    · exact absurd (hchk.mp hok) hif
  · rw [ite_eq_right hok]
    split_ifs with hif
    · exact absurd (hchk.mpr hif) hok
    · rw [replayP_fail]; exact Option.Rel.none

private theorem vf_bind_assoc {α β γ : Type} (p : VF α) (f : α → VF β) (g : β → VF γ) :
    VF.bind (VF.bind p f) g = VF.bind p fun a => VF.bind (f a) g := by
  funext π tr; simp only [VF.bind]; cases p π tr <;> rfl

private theorem vf_guard_bind {α β : Type} (c : Bool) (p : VF α) (g : α → VF β) :
    VF.bind (VF.guard c p) g = VF.guard c (VF.bind p g) := by
  funext π tr; simp only [VF.bind, VF.guard]; cases c <;> rfl

private theorem vf_pure_bind {α β : Type} (a : α) (g : α → VF β) :
    VF.bind (VF.pure a) g = g a := rfl

theorem tw_finPQ2B (sv v : List FE2) (hsmp : smpOKD (Whir.gv (sv.map FE2.toE2)) = true)
    (w : Lvm6.Subfield32.Deployed.WtEB32.Wt (0 + 4)) (φ : List FE2 → FE2) (σ : FE2)
    (hMA : Whir.MA 13 w.2) (hφ : ∀ x : List FE2, w.2 (x.map FE2.toE2) = FE2.toE2 (φ x)) :
    TwinF id (finPQP Whir.chalE2 (V2 bFmt) w (FE2.toE2 σ) (Whir.gv (sv.map FE2.toE2)) (v.map FE2.toE2))
      (fFinPQ2B sv v φ σ) := by
  unfold finPQP fFinPQ2B fInnerPQ2B
  show TwinF id (innerD w (FE2.toE2 σ) (Whir.gv (sv.map FE2.toE2)) (v.map FE2.toE2) >>=
      fun bo => termPQ Whir.chalE2 (V2 bFmt) (Whir.gv (sv.map FE2.toE2)) (v.map FE2.toE2) bo) _
  unfold innerD
  simp only [bind_assoc, pure_bind, vf_bind_assoc, vf_guard_bind, vf_pure_bind]
  refine tw_bind_inv (tw_roundsD 13 (σ, []))
    (fun π tr st tr' h => fRoundsD_len 13 (σ, []) π tr st tr' h) fun st hstLen => ?_
  have hrs13 : st.2.length = 13 := by simpa using hstLen
  refine tw_bind_inv (tw_readFs 32)
    (fun π tr hv tr' h => fE2Reads_len 32 π tr hv tr' h) fun hv hhvLen => ?_
  refine tw_guard' _ _ ?_ fun _ => ?_
  · rw [beq_iff_eq, wTil_of_MA hMA (by simp [hrs13]), hφ st.2, ← sum_eqAt_hv st.2 hv hrs13 hhvLen,
      ← FE2.fe2_mul_eq, ← m2B_mul]
    exact ⟨fun h => FE2.toE2_injective h, fun h => congrArg FE2.toE2 h⟩
  · refine tw_bind (tw_grp 6 0) fun zv => ?_
    have hζ : ((Whir.gv (k := 1) (zv.map FE2.toE2) 0).im ≠ 0) ↔ ((zv.getD 0 0).im != 0) = true := by
      simp only [Whir.gv, Fin.val_zero, ← toE2_getD, FE2.toE2_im, bne_iff_ne, ne_eq,
        ← FK.toBF64_zero, FK.toBF64_inj]
    refine tw_guard' _ _ hζ fun hζnz => ?_
    refine tw_bind_inv (tw_readFs 15)
      (fun π tr vv tr' h => fE2Reads_len 15 π tr vv tr' h) fun vv hvvLen => ?_
    have hr58 : (r58 (st.2.map FE2.toE2) ≠ 0) ↔ (r58F st.2 != 0) = true := by
      rw [← toE2_r58F, bne_iff_ne, ne_eq, ← FE2.toE2_zero, FE2.toE2_injective.eq_iff]
    refine tw_guard' _ _ hr58 fun _ => ?_
    set bo : OutDF := ⟨st.2, hv, zv.getD 0 0, vv ++ [v15F st.2 hv vv (zv.getD 0 0)]⟩
    have hbo : bo.dec = ⟨st.2.map FE2.toE2, hv.map FE2.toE2, Whir.gv (k := 1) (zv.map FE2.toE2) 0,
        vv.map FE2.toE2 ++ [v15 (st.2.map FE2.toE2) (hv.map FE2.toE2) (vv.map FE2.toE2)
          (Whir.gv (k := 1) (zv.map FE2.toE2) 0)]⟩ := by
      simp only [OutDF.dec, bo, List.map_append, List.map_cons, List.map_nil, Whir.gv, Fin.val_zero,
        toE2_getD, toE2_v15F st.2 hv vv hrs13 hhvLen hvvLen]
    have hadm : admD bo.dec := by
      unfold admD
      simp only [Whir.gv, Fin.val_zero, ← toE2_getD] at hζnz
      exact hζnz
    rw [← hbo]
    exact tw_termPQ2B sv v bo hsmp hadm (by simp [bo, hrs13]) (by simp [bo, hvvLen])

/-! ## 5. L1 (`mid1PQ_17`) and full 3-level `fWhirPQ2B` -/

/-- Fast `smpOKD` guard on 160 `FE2` draws (`80` pairs `(ξ_l, α_l)`). -/
def smpOKF (sv : List FE2) : Bool :=
  (List.range 80).all fun l => (sv.getD (2 * l) 0).im != 0

private theorem smpOKF_iff (sv : List FE2) :
    smpOKD (Whir.gv (sv.map FE2.toE2)) = true ↔ smpOKF sv = true := by
  unfold smpOKD smpOKF
  rw [decide_eq_true_iff, List.all_eq_true]
  constructor
  · intro h l hl
    have hl80 : l < 80 := List.mem_range.mp hl
    have h1 := h ⟨l, hl80⟩
    simp only [Whir.gv, ixi, ← toE2_getD, FE2.toE2_im, ne_eq, ← FK.toBF64_zero, FK.toBF64_inj] at h1
    exact bne_iff_ne.mpr h1
  · intro h l
    have h1 := bne_iff_ne.mp (h l.val (List.mem_range.mpr l.isLt))
    simp only [Whir.gv, ixi, ← toE2_getD, FE2.toE2_im, ne_eq, ← FK.toBF64_zero, FK.toBF64_inj]
    exact h1

/-- Fast L1 (`mid1PQ_17`) + L2 (`fFinPQ2B`). -/
def fMid1PQ2B (φ : List FE2 → FE2) (σ : FE2) : VF Bool :=
  VF.bind (fRounds (Lvm6.Params17.foldGrindAt 1) 4) fun rs =>
  VF.bind (fE2Reads 4) fun hi =>
  VF.bind fSep fun _ =>
  VF.bind (fCommit 17 32) fun _ =>
  VF.bind fSep fun _ =>
  VF.bind (fGrp 1 159) fun sv =>
  VF.guard (smpOKF sv) <|
  VF.bind (fE2Reads 80) fun v =>
  VF.bind fSep fun _ =>
  VF.bind (fGrp 16 7) fun qv =>
  VF.bind (fQuery 1 (posListF 18 7 46 qv)) fun r => fun π tr =>
    let c := valsMidFB false 13 4 18 7 46 rs π hi qv r
    let lam := qv.getD 7 0
    fFinPQ2B sv v (glue1PQ2B 46 (fun y => φ (alphasF 4 rs ++ y)) lam (posNF 18 7 qv))
      (gluedC0FB (foldsCF 4 rs σ) lam 46 c) π tr

theorem tw_mid1PQ2B (w : Whir.WtE.Wt (0 + 4)) (φ : List FE2 → FE2) (σ : FE2) (hw : WR 13 4 w φ) :
    TwinF id (ladPQP Whir.chalE2 (.last2 mid1PQ_17 (V2 bFmt)) w (FE2.toE2 σ)) (fMid1PQ2B φ σ) := by
  rw [ladPQP]
  unfold fMid1PQ2B tailPQ
  simp only [bind_assoc, pure_bind]
  have hps : ∀ qv : List FE2,
      (List.ofFn fun k : Fin mid1PQ_17.L.t => (Whir.qPos mid1PQ_17.L (qv.map FE2.toE2) k : ℕ)) =
        posListF 18 7 46 qv :=
    fun qv => congrArg List.ofFn (funext fun k => posE2_val 18 7 7 46 (by decide) (by decide) qv k)
  refine tw_bind (tw_rounds (Lvm6.Params17.foldGrindAt 1) 4) fun rs => ?_
  refine tw_bind (tw_readFs 4) fun hi => tw_bind tw_sep fun _ =>
    tw_bind (tw_commit 17 32) fun _ => tw_bind tw_sep fun _ =>
    tw_bind (tw_grp 1 159) fun sv => ?_
  refine tw_guard' _ _ (smpOKF_iff sv) fun hsmp => ?_
  refine tw_bind (tw_readFs 80) fun v => tw_bind tw_sep fun _ =>
    tw_bind (tw_grp 16 7) fun qv => ?_
  rw [hps qv]
  refine tw_bindR (twin_query 1 (posListF 18 7 46 qv)) fun π r rows hr tr => ?_
  subst hr
  set o : TailOutPQ E2 159 46 (2 ^ 18) :=
    ⟨hi.map FE2.toE2, Whir.gv (sv.map FE2.toE2), v.map FE2.toE2,
      Whir.qPos mid1PQ_17.L (qv.map FE2.toE2), Whir.qLam mid1PQ_17.L (qv.map FE2.toE2),
      mid1PQ_17.vals (rs.map RndF.dec) (hi.map FE2.toE2) (Whir.qPos mid1PQ_17.L (qv.map FE2.toE2)) (r.dec π)⟩
  have hc_eq : o.c = fun k : Fin 46 => FE2.toE2 ((valsMidFB false 13 4 18 7 46 rs π hi qv r).getD k 0) := by
    funext k
    rw [valsMidFB_eq, valsMidFH_eq, valsMidF, getD_ofFn (t := 46) _ k k.isLt]
    show Whir.valsE false 18 4 13 (by norm_num) (rs.map RndF.dec) (hi.map FE2.toE2)
      (Whir.qPos mid1PQ_17.L (qv.map FE2.toE2)) (r.dec π) k = _
    exact valsE_eq false 18 4 13 (by norm_num) (by norm_num) (by norm_num) rs hi _ (r.dec π) k
      (posNF 18 7 qv k) (posE2_val 18 7 7 46 (by decide) (by decide) qv k) _
      (fun s => laneVal_eq false π r k s)
  have hcl : gluedC0 (Whir.foldsC 4 (rs.map RndF.dec) (FE2.toE2 σ)) o.lam o.c =
      FE2.toE2 (gluedC0FB (foldsCF 4 rs σ) (qv.getD 7 0) 46 (valsMidFB false 13 4 18 7 46 rs π hi qv r)) := by
    rw [hc_eq, foldsC_eq]
    have hlam : o.lam = FE2.toE2 (qv.getD 7 0) := (toE2_getD qv 7).symm
    rw [hlam]
    exact gluedC0FB_eq 46 _ _ _
  have hMA : Whir.MA 13 (mid1PQ_17.wGlue (Whir.wFolds Whir.WtE 4 (rs.map RndF.dec) w) o).2 := by
    have hok := Lvm6.Subfield32.Deployed.hglue0_L1toL2 (ko := 12) (ℓ := 4) (κ' := 9) (ℓ' := 4)
      (t := 46) (h := 18) rfl w hw.1 (rs.map RndF.dec) o.lam o.ps
    exact hok.2
  have hφ' : ∀ x : List FE2,
      (mid1PQ_17.wGlue (Whir.wFolds Whir.WtE 4 (rs.map RndF.dec) w) o).2 (x.map FE2.toE2) =
        FE2.toE2 (glue1PQ2B 46 (fun y => φ (alphasF 4 rs ++ y)) (qv.getD 7 0) (posNF 18 7 qv) x) :=
    fun x => glue1PQ2B_eq _ (fun y => φ (alphasF 4 rs ++ y))
      (fun y => wFolds_val 4 rs w φ (MA_le 4 13 w.2 hw.1.2) hw.2 y)
      o (qv.getD 7 0) (toE2_getD qv 7).symm (posNF 18 7 qv)
      (fun k => posE2_val 18 7 7 46 (by decide) (by decide) qv k) x
  show Option.Rel _ _ (replayP (finPQP Whir.chalE2 (V2 bFmt)
      (mid1PQ_17.wGlue (Whir.wFolds Whir.WtE 4 (rs.map RndF.dec) w) o)
      (gluedC0 (Whir.foldsC 4 (rs.map RndF.dec) (FE2.toE2 σ)) o.lam o.c)
      (Whir.gv (sv.map FE2.toE2)) (v.map FE2.toE2)) (tr.map (NV.val π)))
  rw [hcl]
  exact tw_finPQ2B sv v hsmp _ _ _ hMA hφ' π tr

/-- **Fast deployed 3-level H-PQ2 WHIR opening** (`L0: fMidB` -> `L1: fMid1PQ2B` -> `L2: fFinPQ2B`). -/
def fWhirPQ2B (f : List FE2 → FE2) (v : FE2) : VF Bool :=
  fMidB 0 16 5 20 18 4 12 75 6 17 true
    fMid1PQ2B
    (fun y => f ((padF y).drop 5 ++ (padF y).take 5)) v

/-- Parametric `LadPQ.mid` twin (mirroring `tw_mid` in `Lvm6VTwO2` without unfolding concrete `2^20`). -/
private theorem tw_midPQ (i ko ℓ h κ' ℓ' h' kq t c gQ A' : ℕ) (z : Bool) (hκ : 0 + ℓ' + κ' = ko + 1)
    (hko : ko + 1 < 64) (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 64) (hh : h ≤ 64) (hh' : h' ≤ 64) (hc : 0 < c)
    (hch : c * h ≤ 128) (ht : t ≤ (kq + 1) * c) (hko20 : ko + 1 < 20) (hℓ8 : ℓ ≤ 8)
    (rest : LadPQ E2 Whir.WtE Lvm6.Subfield32.Deployed.WtEB32 (2 ^ h') ℓ')
    (frest : (List FE2 → FE2) → FE2 → VF Bool)
    (hrest : ∀ w φ σ, WR κ' ℓ' w φ → TwinF id (ladPQP Whir.chalE2 rest w (FE2.toE2 σ)) (frest φ σ))
    (w : Whir.WtE.Wt (0 + ℓ)) (φ : List FE2 → FE2) (σ : FE2) (hw : WR (ko + 1) ℓ w φ) :
    TwinF id (ladPQP Whir.chalE2
      (.mid (Whir.midE i ko ℓ h κ' ℓ' h' kq t c gQ A' z hκ hko hℓ hℓ' hh hh' hc hch ht) rest) w (FE2.toE2 σ))
      (fMid i ko ℓ h h' ℓ' kq t c gQ z frest φ σ) := by
  rw [ladPQP]
  unfold fMid
  have hps : ∀ qv : List FE2, (List.ofFn fun k => (Whir.qPos
      (Whir.midE i ko ℓ h κ' ℓ' h' kq t c gQ A' z hκ hko hℓ hℓ' hh hh' hc hch ht).L (qv.map FE2.toE2) k : ℕ)) =
      posListF h c t qv := fun qv => congrArg List.ofFn (funext fun k => posE2_val h c (kq + 1) t hc ht qv k)
  refine tw_bind (tw_rounds (Lvm6.Params17.foldGrindAt i) ℓ) fun rs =>
    tw_bind (tw_tail _ h' (2 * 2 ^ ℓ') i (Lvm6.Params17.midOodGrind i) gQ _ (posListF h c t) hps
      (valsMidF z (ko + 1) ℓ h c t rs) fun π hi qv r k => ?_) fun o => ?_
  · rw [valsMidF, getD_ofFn (t := t) _ k k.isLt]
    exact valsE_eq z h ℓ (ko + 1) hh hko20 hℓ8 rs hi _ (r.dec π) k (posNF h c qv k)
      (posE2_val h c (kq + 1) t hc ht qv k) _ (fun s => laneVal_eq z π r k s)
  · have hclaim : ∀ {w' : Whir.WtE.Wt (0 + ℓ')} {s s' : E2} {fp : VF Bool},
        s = s' → TwinF id (ladPQP Whir.chalE2 rest w' s') fp → TwinF id (ladPQP Whir.chalE2 rest w' s) fp :=
      fun h H => h ▸ H
    refine hclaim ?_ (hrest _ _ _ ⟨Whir.hglue_E hκ w hw.1 _ _, fun x => ?_⟩)
    · show Whir.gluedC (Whir.foldsC ℓ (rs.map RndF.dec) (FE2.toE2 σ)) (FE2.toE2 o.y)
        ((o.qv.map FE2.toE2).getD (kq + 1) 0) (fun k : Fin t => FE2.toE2 (o.c.getD k 0)) = _
      rw [foldsC_eq, ← toE2_getD]
      exact gluedC_eq t _ _ _ o.c
    · exact wGlueE_eq κ' ℓ' ko t h hko20.le (Whir.wFolds Whir.WtE ℓ (rs.map RndF.dec) w)
        (fun y => φ (alphasF ℓ rs ++ y))
        (fun y => wFolds_val ℓ rs w φ (MA_le ℓ (ko + 1) w.2 hw.1.2) hw.2 y)
        (o.dec (Whir.midE i ko ℓ h κ' ℓ' h' kq t c gQ A' z hκ hko hℓ hℓ' hh hh' hc hch ht).L)
        o.zv rfl (o.qv.getD (kq + 1) 0) (toE2_getD o.qv (kq + 1)).symm (posNF h c o.qv)
        (fun k => posE2_val h c (kq + 1) t hc ht o.qv k) x

/-- **`fWhirPQ2B` is a fast twin of `whirPPQ2`** for any multiaffine level-0 weight `w₀`. -/
theorem tw_whirPQ2B (f : List FE2 → FE2) (v : FE2) (hma : Whir.MA 22 (Whir.w₀ (clDec f v)).2) :
    TwinF id (Lvm6.Whir.PQ.TermP1.whirPPQ2 (clDec f v)) (fWhirPQ2B f v) := by
  unfold Lvm6.Whir.PQ.TermP1.whirPPQ2 fWhirPQ2B
  rw [fMidB_eq, fMidH_eq, ladPQ2_17, Whir.mid0_eq]
  have hval : ∀ x : List FE2, (Whir.w₀ (clDec f v)).2 (x.map FE2.toE2) =
      FE2.toE2 (f ((padF x).drop 5 ++ (padF x).take 5)) := fun x => by
    show FE2.toE2 (f (((Whir.padD (x.map FE2.toE2)).drop 5 ++ (Whir.padD (x.map FE2.toE2)).take 5).map FE2.ofE2)) = _
    rw [padD_map, ← List.map_drop, ← List.map_take, ← List.map_append, List.map_map]
    simp [Function.comp_def]
  exact tw_midPQ 0 16 5 20 13 4 18 12 75 6 17 (47749 - 4) true
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (.last2 mid1PQ_17 (V2 bFmt)) fMid1PQ2B tw_mid1PQ2B (Whir.w₀ (clDec f v))
    (fun y => f ((padF y).drop 5 ++ (padF y).take 5)) v ⟨⟨rfl, hma⟩, hval⟩

#print axioms tw_whirPQ2B

end Lvm6.V
