-- Three-shape union extractor for Shape B (B1, 3-level rate-jump WHIR):
-- uses `mem6B = 15,032,385,536` heap words and `fuel6B t = 2^48 + 8192 * t` (`declared6B`), with Shape B proof size
-- `pzB = 98,328` bytes.
import Lvm6FXUnion
import Lvm6XBOut

/-!
# The three-shape union extractor `extXU3` (at `mem6B = 15,032,385,536`, `fuel6B = 2^48 + 8192 * t`)

* `pzB = 98,328`, `mem6B = 15,032,385,536`, `fuel6B t = 2^48 + 8192 * t`, `declared6B`, `submissionOfB`, `EX6DB`.
* `extIRU3`, `extXU3 = toProg mem6B mpwX extIRU3`, `EXU3`, `DecOkB` (`cost ≤ 2^48 − 2^34 + 8000 * t`).
* `eden6_W_memB`, `edenU3_W`, `EXU3_P17`, `haltsU3`, `computesU3`, `sizeU3`.
* `decBOf`, `preOutB`, `extEqB_tape`.
-/

set_option autoImplicit false

namespace Lvm6.XB

open RecursionFast Lvm.X Lvm.Nb
open Lvm Lvm.T Lvm.FS
open RecursionFast.WitnessSending (decode)
open Lvm6.X
open scoped NNReal

/-! ## Constants & declared claim at `2^48` -/

/-- The `S` proof size of Shape B (B1, 3-level rate-jump WHIR, and C12's one-hot lookup in place of the mini-bus,
the slack package, l44 `R = [8, 10, 15]`, `q = [26, 21, 14]`: `|π| = 85,192`). -/
def pzB : ℕ := 82984

/-- Base heap size for the 3-level B1 extractor (`15,032,385,536` words for level 0's 2^25-row buffers). -/
def mem6B : ℕ := 15032385536

/-- Declared extractor fuel (`2^48 + 8192 * t`). -/
def fuel6B (t : ℕ) : ℕ := 281474976710656 + 8192 * t

/-- Declared claim with `fuel_base = 2^48` and `fuel_per_word = 8192`. -/
noncomputable def declared6B : Declared where
  ε := (1 : ℝ≥0) / 340282366920938463463374607431768211456
  δ := (0 : ℝ≥0) / 1
  qV := qVlvm
  fuel t := 281474976710656 + 8192 * t

/-- Submission wrapper with `fuel := fuel6B`. -/
def submissionOfB (VS : SProg) (EX : Digest → Proof → Log → Option Wit) (extX : XProg) : Submission :=
  { submissionOf VS EX extX with fuel := fuel6B }

/-- `P17` specification extractor at heap size `mem6B = 15,032,385,536`. -/
def EX6DB (A : Digest → Digest → Signed → Bool) (descX : XIR) (c : Digest) (π : Proof) (L : Log) : Option Wit :=
  if isS π = true then
    (if W.InDomW c π L then Eden mem6B mpwX (extIR6 descX) c π L else search A (hdrKey6 π) c)
  else decode π

theorem EX6DB_dom (A : Digest → Digest → Signed → Bool) (descX : XIR) {c : Digest} {π : Proof} {L : Log}
    (hS : isS π = true) (hD : W.InDomW c π L) :
    EX6DB A descX c π L = Eden mem6B mpwX (extIR6 descX) c π L := by
  rw [EX6DB, if_pos hS, if_pos hD]

theorem EX6DB_out (A : Digest → Digest → Signed → Bool) (descX : XIR) {c : Digest} {π : Proof} {L : Log}
    (hS : isS π = true) (hD : ¬ W.InDomW c π L) :
    EX6DB A descX c π L = search A (hdrKey6 π) c := by
  rw [EX6DB, if_pos hS, if_neg hD]

/-! ## The program -/

/-- The fallback after the `P17H` parse: a parse at `pzB` and the shape-B branch. -/
def elseB (decB : XIR) : XIR := .seq (parseIR pzB) (.ite rIsSz decB (.blk []))

/-- **The three-shape `S` dispatch.** -/
def decUIR3 (DD decG decB : XIR) : XIR :=
  .ite rIsSz (dec6 DD) (.seq (parseIR pzG) (.ite rIsSz decG (elseB decB)))

/-- **The three-shape union extractor's IR.** -/
def extIRU3 (DD decG decB : XIR) : XIR := .seq (parseIR pz6) (.ite rIsK (decUIR3 DD decG decB) wIR)

/-- **The three-shape union extractor program** (`15,032,385,536 + 3t` words). -/
def extXU3 (DD decG decB : XIR) : XProg := toProg mem6B mpwX (extIRU3 DD decG decB)

/-- **The three-shape union extractor's specification.** -/
def EXU3 (A : Digest → Digest → Signed → Bool) (DD decG decB : XIR) (c : Digest) (π : Proof) (L : Log) :
    Option Wit :=
  if isS π = true then
    (if W.InDomW c π L then Eden mem6B mpwX (extIRU3 DD decG decB) c π L else search A (hdrKey6 π) c)
  else decode π

/-- **The shape-B branch's obligations** (within `2^48 − 2^34 + 8000 * t`). -/
structure DecOkB (decB : XIR) : Prop where
  wf : WF decB
  safe : ∀ c (π : Proof) (L : Log), π.size = pzB → (∀ e ∈ L, e.1.size < 2 ^ 64) →
    (extractorInput c π L).length ≤ 2 ^ 64 →
    Safe (extractorInput c π L).toArray (extractorInput c π L).length decB
  cost : ∀ t, cost decB t ≤ 2 ^ 48 - 2 ^ 34 + 8000 * t
  outs : ∀ t, outs decB t ≤ outCap

/-! ## Structure, cost, size -/

theorem wf_extIRU3 {DD decG decB : XIR} (h6 : WF (dec6 DD)) (hG : WF decG) (hB : WF decB) :
    WF (extIRU3 DD decG decB) :=
  ⟨wf_parseIR _, ⟨h6, wf_parseIR _, hG, wf_parseIR _, hB, by simp [WF]⟩, wf_wIR⟩

theorem cost_extIRU3 (DD decG decB : XIR) (t : ℕ) :
    cost (extIRU3 DD decG decB) t =
      19 + (max (max (cost (dec6 DD) t) (19 + (max (cost decG t)
        (19 + (max (cost decB t) (blkSteps 0) + 1) + 1) + 1) + 1) + 1) (23 + 8 * t) + 1) + 1 := by
  simp only [extIRU3, decUIR3, elseB, cost, cost_parseIR, cost_wIR, List.length_nil]

/-- **The fuel `fuel6B` covers the three-shape program** at heap `mem6B = 15,032,385,536`. -/
theorem fuel_coversU3 {DD decG decB : XIR} (h6 : ∀ t, cost (dec6 DD) t ≤ 2 ^ 47 - 2 ^ 32 + 8000 * t)
    (hG : ∀ t, cost decG t ≤ 2 ^ 47 - 2 ^ 32 + 8000 * t) (hB : ∀ t, cost decB t ≤ 2 ^ 48 - 2 ^ 34 + 8000 * t)
    (t : ℕ) : mem6B + mpwX * t + cost (extIRU3 DD decG decB) t + 8 ≤ fuel6B t := by
  have a := h6 t
  have b := hG t
  have b' := hB t
  have e : blkSteps 0 ≤ 8 := by simp [blkSteps]
  rw [cost_extIRU3]
  simp only [mem6B, mpwX, fuel6B] at *
  generalize blkSteps 0 = z at e
  (clear * - a b b' e; omega)

/-- **The three-shape program's size.** -/
theorem sizeU3 {DD decG decB : XIR} (h : sizeIR (dec6 DD) + sizeIR decG + sizeIR decB ≤ 2 ^ 20 - 512) :
    (extXU3 DD decG decB).body.size ≤ progCap := by
  rw [extXU3, body_size_toProg]
  have e : sizeIR (extIRU3 DD decG decB) = 3 * sizeIR (parseIR 0) + sizeIR (dec6 DD) + sizeIR decG +
      sizeIR decB + sizeIR (.blk []) + sizeIR wIR + 7 := by
    simp only [extIRU3, decUIR3, elseB, sizeIR_seq, sizeIR, sizeIR_parseIR pzG, sizeIR_parseIR pz6,
      sizeIR_parseIR pzB]
    omega
  have hw : sizeIR wIR + sizeIR (parseIR 0) + 3 + sizeIR (.blk []) = 53 := by
    have := sizeIR_extIRWith 0 (.blk [])
    simp only [extIRWith, sizeIR_seq, sizeIR] at this ⊢
    omega
  have hp : sizeIR (parseIR 0) ≤ 53 := by omega
  rw [e]
  simp only [progCap]
  omega

/-! ## Off `pzB` the program is `extIRU`, and at `pz6` it is `extIR6` -/

theorem o_elseB (decB : XIR) (I : Array Word) (s : St) (hM : Inv s.M)
    (h : I.getD 4 0 ≠ BitVec.ofNat 64 pzB) : (semXIR I (elseB decB) s).o = s.o := by
  rw [elseB, semXIR_seq, semXIR_ite, parse_regs pzB I s hM, if_neg h, if_pos rfl]
  simp only [semXIR, runPrims_nil, parse_o]

theorem o_extIRU3 (DD decG decB : XIR) (I : Array Word) (s : St) (hM : Inv s.M)
    (h : I.getD 5 0 &&& 0xFF = kindS → I.getD 4 0 ≠ BitVec.ofNat 64 pzB) :
    (semXIR I (extIRU3 DD decG decB) s).o = (semXIR I (extIRU DD decG) s).o := by
  have hk5 := Lvm6.W.parse_isK pz6 I s hM
  have h1 : Inv (semXIR I (parseIR pz6) s).M := inv_sem I (wf_parseIR _) hM
  rw [extIRU3, extIRU, semXIR_seq, semXIR_seq, semXIR_ite, semXIR_ite]
  generalize semXIR I (parseIR pz6) s = s1 at hk5 h1
  by_cases hk : rd s1.M rIsK = 0
  · rw [if_pos hk, if_pos hk]
  · rw [if_neg hk, if_neg hk, decUIR3, decUIR, semXIR_ite, semXIR_ite]
    by_cases hz : rd s1.M rIsSz = 0
    · rw [if_pos hz, if_pos hz, semXIR_seq, semXIR_seq, semXIR_ite, semXIR_ite]
      have hK : I.getD 5 0 &&& 0xFF = kindS := by
        by_contra hn; rw [if_neg hn] at hk5; exact hk hk5
      have h2 : Inv (semXIR I (parseIR pzG) s1).M := inv_sem I (wf_parseIR _) h1
      generalize semXIR I (parseIR pzG) s1 = s2 at h2
      by_cases hz2 : rd s2.M rIsSz = 0
      · rw [if_pos hz2, if_pos hz2, o_elseB decB I s2 h2 (h hK)]
        simp only [semXIR, runPrims_nil]
      · rw [if_neg hz2, if_neg hz2]
    · rw [if_neg hz, if_neg hz]

/-- **At `P17` proof size `pz6`, `EXU3` is `EX6DB` (at heap `mem6B`).** -/
theorem EXU3_P17 (A : Digest → Digest → Signed → Bool) (DD decG decB : XIR) {c : Digest} {π : Proof} {L : Log}
    (hs : π.size = pz6) : EXU3 A DD decG decB c π L = EX6DB A DD c π L := by
  unfold EXU3 EX6DB
  by_cases hS : isS π = true
  · rw [if_pos hS, if_pos hS]
    by_cases hD : W.InDomW c π L
    · rw [if_pos hD, if_pos hD, Eden, Eden, den, den]
      have hreg : regs ≤ mem6B := by simp only [regs, mem6B]; norm_num
      have hInv := inv_initSt (Nat.le_trans hreg (Nat.le_add_right mem6B (mpwX * (extractorInput c π L).length)))
      have hneB : (extractorInput c π L).toArray.getD 4 0 ≠ BitVec.ofNat 64 pzB := by
        rw [getD_toArray, tape_getD4, hs]; decide
      have hneG : (extractorInput c π L).toArray.getD 4 0 ≠ BitVec.ofNat 64 pzG := by
        rw [getD_toArray, tape_getD4, hs]; decide
      rw [o_extIRU3 DD decG decB _ _ hInv (fun _ => hneB), o_extIRU DD decG _ _ hInv (fun _ => hneG)]
    · rw [if_neg hD, if_neg hD]
  · rw [if_neg hS, if_neg hS]

/-- **The `W` branch.** -/
theorem wBranchU3 (A : Digest → Digest → Signed → Bool) (DD decG decB : XIR) (c : Digest) (π : Proof) (L : Log)
    (hW : isS π = false) : EXU3 A DD decG decB c π L = decode π := by
  rw [EXU3, if_neg (by simp [hW])]

/-- **On a `W` proof, `extIR6` at `mem6B` decodes `π`** (`eden6_W` at heap `mem6B`). -/
theorem eden6_W_memB (descX : XIR) (c : Digest) (π : Proof) (L : Log) (hπ : π.size < 2 ^ 64)
    (hW : isS π = false) : Eden mem6B mpwX (extIR6 descX) c π L = decode π := by
  have hreg : regs ≤ mem6B := by simp only [regs, mem6B]; norm_num
  have h0 : Inv (initSt (mem6B + mpwX * (extractorInput c π L).length)).M :=
    inv_initSt (Nat.le_add_right_of_le hreg)
  have h4 : (extractorInput c π L).toArray.getD 4 0 = toWord π.size := by
    rw [getD_toArray, tape_getD4]
  have hw : (ceil8 ((extractorInput c π L).toArray.getD 4 0)).toNat = (π.size + 7) / 8 := by
    rw [h4, toNat_ceil8 hπ]
  have hso := initSt_o (mem6B + mpwX * (extractorInput c π L).length)
  rw [Eden, den, extIR6]
  generalize initSt (mem6B + mpwX * (extractorInput c π L).length) = s0 at h0 hso
  have hwp : WF (parseIR pz6) := (wf_extIRWith (pz := pz6) (dec := .blk []) (by simp [WF])).1
  have h1 : Inv (semXIR (extractorInput c π L).toArray (parseIR pz6) s0).M := inv_sem _ hwp h0
  have hk5 := Lvm6.W.parse_isK pz6 (extractorInput c π L).toArray s0 h0
  have hz5 := parse_regs pz6 (extractorInput c π L).toArray s0 h0
  have hpo : (semXIR (extractorInput c π L).toArray (parseIR pz6) s0).o = s0.o := parse_o _ _ _
  rw [extIRWith, semXIR_seq, semXIR_ite]
  generalize semXIR (extractorInput c π L).toArray (parseIR pz6) s0 = s1 at h1 hk5 hz5 hpo
  rw [hso] at hpo
  by_cases hk : rd s1.M rIsK = 0
  · rw [if_pos hk, wIR_sem _ _ h1 (by rw [hw]; (clear * - hπ; omega)), hpo, hw, WitnessSending.decode]
    congr 1
    refine List.ext_getElem (by
      simp only [List.nil_append, List.length_map, List.length_range, packBytes_length]
      rw [WitnessSending.size_eq_length]) fun j _ h2 => ?_
    simp only [List.nil_append, List.getElem_map, List.getElem_range, getD_toArray]
    exact tape_getD_proof c π L (by rwa [packBytes_length, ← WitnessSending.size_eq_length] at h2)
  · rw [if_neg hk, semXIR_ite]
    have he : π.data.toList = [] := by
      rcases h : π.data[0]? with _ | b
      · rw [Array.getElem?_eq_none_iff] at h
        exact List.eq_nil_of_length_eq_zero (by rw [Array.length_toList]; omega)
      · exfalso
        have hK : (extractorInput c π L).toArray.getD 5 0 &&& 0xFF = kindS := by
          by_contra hn; rw [if_neg hn] at hk5; exact hk hk5
        have h2 := congrArg BitVec.toNat hK
        rw [Lvm6.W.lowByte, getD_toArray, Lvm6.W.tape_byte0 c π L h] at h2
        have hb : b = sByte := UInt8.toNat_inj.mp h2
        have hg : π.data.getD 0 0 = b := by rw [Array.getD_eq_getD_getElem?, h]; rfl
        simp [isS, hg, hb] at hW
    have hsz : π.size = 0 := by
      rw [WitnessSending.size_eq_length, he]; rfl
    have hz : rd s1.M rIsSz = 0 := by
      rw [hz5, h4, hsz, if_neg (by simp only [pz6]; decide)]
    rw [if_pos hz]
    simp [semXIR, hpo, WitnessSending.decode, he, packBytes]

/-- **On a `W` proof the three-shape program's denotation at `mem6B` is the decoder's.** -/
theorem edenU3_W (DD decG decB : XIR) (c : Digest) (π : Proof) (L : Log) (hπ : π.size < 2 ^ 64)
    (hW : isS π = false) : Eden mem6B mpwX (extIRU3 DD decG decB) c π L = decode π := by
  rw [← eden6_W_memB DD c π L hπ hW, Eden, Eden, den, den]
  have hreg : regs ≤ mem6B := by simp only [regs, mem6B]; norm_num
  have hInv := inv_initSt (Nat.le_trans hreg (Nat.le_add_right mem6B (mpwX * (extractorInput c π L).length)))
  have hnotS : ∀ pz : ℕ, 0 < pz → pz < 2 ^ 64 →
      (extractorInput c π L).toArray.getD 5 0 &&& 0xFF = kindS →
      (extractorInput c π L).toArray.getD 4 0 ≠ BitVec.ofNat 64 pz := fun pz hpz hpz64 hK he => by
    rw [getD_toArray, tape_getD4] at he
    have hsz := toWord_inj_lt hπ hpz64 he
    have hpos : 0 < π.data.size := by
      have : π.size = π.data.size := rfl
      omega
    have h0 : π.data[0]? = some (π.data[0]) := Array.getElem?_eq_getElem hpos
    have h2 := congrArg BitVec.toNat hK
    rw [Lvm6.W.lowByte, getD_toArray, Lvm6.W.tape_byte0 c π L h0] at h2
    have hb : π.data[0] = sByte := UInt8.toNat_inj.mp h2
    have hg : π.data.getD 0 0 = sByte := by rw [Array.getD_eq_getD_getElem?, h0]; exact hb
    simp [isS, hg] at hW
  rw [o_extIRU3 DD decG decB _ _ hInv (hnotS pzB (by decide) (by decide)),
    o_extIRU DD decG _ _ hInv (hnotS pzG (by decide) (by decide))]

/-! ## Halting -/

/-- **The three-shape program halts within `fuel6B` with at most `outCap` words** on the domain. -/
theorem haltsU3 {DD decG decB : XIR} (hD : DescOk6 DD) (hG : DecOkG decG) (hB : DecOkB decB) (c : Digest)
    (π : Proof) (L : Log) (hπ : π.size ≤ 8 * outCap) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64) :
    ∃ o, (extXU3 DD decG decB).run (extractorInput c π L) (fuel6B (extractorInput c π L).length) = some o ∧
      o.length ≤ outCap := by
  set inp := extractorInput c π L
  have ha : π.size ≤ 8 * outCap := hπ
  rw [outCap] at ha
  have h4 : inp.toArray.getD 4 0 = toWord π.size := by rw [getD_toArray, tape_getD4]
  have hlen : (π.size + 7) / 8 + 6 ≤ inp.length := tape_length c π L
  have hwf := wf_extIRU3 (wf_dec6 hD) hG.wf hB.wf
  have hreg : regs ≤ mem6B := by simp only [regs, mem6B]; norm_num
  have h0 : Inv (initSt (mem6B + mpwX * inp.length)).M := inv_initSt (Nat.le_add_right_of_le hreg)
  generalize hs0 : initSt (mem6B + mpwX * inp.length) = s0 at h0
  generalize hI : inp.toArray = I at h4
  have hsz : ∀ (pz : ℕ) (s : St), Inv s.M → pz < 2 ^ 64 → rd (semXIR I (parseIR pz) s).M rIsSz ≠ 0 →
      π.size = pz := by
    intro pz s hs hpz h
    rw [parse_regs pz I s hs, h4] at h
    by_contra hne
    refine h (if_neg fun he => hne (toWord_inj_lt (by (clear * - ha; omega)) hpz he))
  have h1 : Inv (semXIR I (parseIR pz6) s0).M := inv_sem I (wf_parseIR _) h0
  have hpo : (semXIR I (parseIR pz6) s0).o = #[] := by rw [parse_o, ← hs0, initSt_o]
  have hpi := hsz pz6 s0 h0 (by simp only [pz6]; norm_num)
  generalize hs1 : semXIR I (parseIR pz6) s0 = s1 at h1 hpi hpo
  have h2 : Inv (semXIR I (parseIR pzG) s1).M := inv_sem I (wf_parseIR _) h1
  have hpG := hsz pzG s1 h1 (by simp only [pzG]; norm_num)
  have hpo2 : (semXIR I (parseIR pzG) s1).o = #[] := by rw [parse_o, hpo]
  generalize hs2 : semXIR I (parseIR pzG) s1 = s2 at h2 hpG hpo2
  have h3 : Inv (semXIR I (parseIR pzB) s2).M := inv_sem I (wf_parseIR _) h2
  have hpB := hsz pzB s2 h2 (by simp only [pzB]; norm_num)
  have hpo3 : (semXIR I (parseIR pzB) s2).o = #[] := by rw [parse_o, hpo2]
  generalize hs3 : semXIR I (parseIR pzB) s2 = s3 at h3 hpB hpo3
  have hB' : BoundsOk I inp.length (extIRU3 DD decG decB) s0 := by
    rw [extIRU3, boundsOk_seq]
    refine ⟨boundsOk_of_safe (safe_parseIR pz6 _ _) (wf_parseIR _) _ h0, ?_⟩
    rw [hs1, boundsOk_ite]
    by_cases hk : rd s1.M rIsK = 0
    · rw [if_pos hk]
      exact boundsOk_of_safe (safe_wIR (by (clear * - ha; omega)) h4 (by (clear * - hlen; omega))) wf_wIR _ h1
    · rw [if_neg hk, decUIR3, boundsOk_ite]
      by_cases hz : rd s1.M rIsSz = 0
      · rw [if_pos hz, boundsOk_seq]
        refine ⟨boundsOk_of_safe (safe_parseIR pzG _ _) (wf_parseIR _) _ h1, ?_⟩
        rw [hs2, boundsOk_ite]
        by_cases hz2 : rd s2.M rIsSz = 0
        · rw [if_pos hz2, elseB, boundsOk_seq]
          refine ⟨boundsOk_of_safe (safe_parseIR pzB _ _) (wf_parseIR _) _ h2, ?_⟩
          rw [hs3, boundsOk_ite]
          by_cases hz3 : rd s3.M rIsSz = 0
          · rw [if_pos hz3]; trivial
          · rw [if_neg hz3, ← hI]
            exact boundsOk_of_safe (hB.safe c π L (hpB hz3) hq ht) hB.wf _ h3
        · rw [if_neg hz2, ← hI]
          exact boundsOk_of_safe (hG.safe c π L (hpG hz2) hq ht) hG.wf _ h2
      · rw [if_neg hz, ← hI]
        exact boundsOk_of_safe (safe_dec6 hD c π L (hpi hz) hq ht) (wf_dec6 hD) _ h1
  have hrun := run_toProg (P := extIRU3 DD decG decB) (input := inp) (f := fuel6B inp.length) hreg hwf
    (by rw [hs0, hI]; exact hB') (fuel_coversU3 (cost_dec6_le hD) hG.cost hB.cost _)
  rw [hs0, hI] at hrun
  refine ⟨_, hrun, ?_⟩
  by_cases hk : rd s1.M rIsK = 0
  · have e : semXIR I (extIRU3 DD decG decB) s0 = semXIR I wIR s1 := by
      rw [extIRU3, semXIR_seq, hs1, semXIR_ite, if_pos hk]
    have hw : (ceil8 (I.getD 4 0)).toNat = (π.size + 7) / 8 := by rw [h4, toNat_ceil8 (by (clear * - ha; omega))]
    have := congrArg List.length ((congrArg (fun s' : St => s'.o.toList) e).trans
      (wIR_sem I _ h1 (by (clear * - ha hw; omega))))
    simp only [hpo, hw, Array.toList_empty, List.nil_append, List.length_map, List.length_range] at this
    rw [this, outCap]
    (clear * - ha hw this; omega)
  · by_cases hz : rd s1.M rIsSz = 0
    · by_cases hz2 : rd s2.M rIsSz = 0
      · by_cases hz3 : rd s3.M rIsSz = 0
        · have e : semXIR I (extIRU3 DD decG decB) s0 = semXIR I (.blk []) s3 := by
            rw [extIRU3, semXIR_seq, hs1, semXIR_ite, if_neg hk, decUIR3, semXIR_ite, if_pos hz, semXIR_seq, hs2,
              semXIR_ite, if_pos hz2, elseB, semXIR_seq, hs3, semXIR_ite, if_pos hz3]
          have hl : (semXIR I (extIRU3 DD decG decB) s0).o.toList.length = 0 := by
            rw [e]; simp [semXIR, hpo3]
          rw [hl]; exact Nat.zero_le _
        · have e : semXIR I (extIRU3 DD decG decB) s0 = semXIR I decB s3 := by
            rw [extIRU3, semXIR_seq, hs1, semXIR_ite, if_neg hk, decUIR3, semXIR_ite, if_pos hz, semXIR_seq, hs2,
              semXIR_ite, if_pos hz2, elseB, semXIR_seq, hs3, semXIR_ite, if_neg hz3]
          have := outs_le (I := I) inp.length decB _ hB.wf h3
            (boundsOk_of_safe (hI ▸ hB.safe c π L (hpB hz3) hq ht) hB.wf _ h3)
          rw [hpo3, ← e] at this
          have h3' := hB.outs inp.length
          simp only [Array.size_empty, Nat.zero_add] at this
          rw [Array.length_toList]; exact this.trans h3'
      · have e : semXIR I (extIRU3 DD decG decB) s0 = semXIR I decG s2 := by
          rw [extIRU3, semXIR_seq, hs1, semXIR_ite, if_neg hk, decUIR3, semXIR_ite, if_pos hz, semXIR_seq, hs2,
            semXIR_ite, if_neg hz2]
        have := outs_le (I := I) inp.length decG _ hG.wf h2
          (boundsOk_of_safe (hI ▸ hG.safe c π L (hpG hz2) hq ht) hG.wf _ h2)
        rw [hpo2, ← e] at this
        have h3' := hG.outs inp.length
        simp only [Array.size_empty, Nat.zero_add] at this
        rw [Array.length_toList]; exact this.trans h3'
    · have e : semXIR I (extIRU3 DD decG decB) s0 = semXIR I (dec6 DD) s1 := by
        rw [extIRU3, semXIR_seq, hs1, semXIR_ite, if_neg hk, decUIR3, semXIR_ite, if_neg hz]
      have := outs_le (I := I) inp.length (dec6 DD) _ (wf_dec6 hD) h1
        (boundsOk_of_safe (hI ▸ safe_dec6 hD c π L (hpi hz) hq ht) (wf_dec6 hD) _ h1)
      rw [hpo, ← e] at this
      have h3' := outs_dec6 hD inp.length
      simp only [Array.size_empty, Nat.zero_add] at this
      rw [Array.length_toList]; exact this.trans h3'

/-- **`computesU3`**: the three-shape extractor halts within `fuel6B` with at most `outCap` words on the contract's
domain, and its output denotes `EXU3`. -/
theorem computesU3 (A : Digest → Digest → Signed → Bool) {DD decG decB : XIR} (hD : DescOk6 DD)
    (hG : DecOkG decG) (hB : DecOkB decB) : Computes (extXU3 DD decG decB) (EXU3 A DD decG decB) fuel6B := by
  intro c π L h1 h2 h3
  obtain ⟨o, ho, hl⟩ := haltsU3 hD hG hB c π L h1 h2 h3
  have hwf := wf_extIRU3 (wf_dec6 hD) hG.wf hB.wf
  refine ⟨o, ho, hl, ?_⟩
  have hd := den_of_run (by simp only [regs, mem6B]; norm_num) hwf ho
  by_cases hS : isS π = true
  · rw [EXU3, if_pos hS, if_pos ⟨h1, h2, h3⟩, Eden, ← hd]
  · rw [EXU3, if_neg hS, ← edenU3_W DD decG decB c π L (lt_of_le_of_lt h1 (by simp only [outCap]; norm_num))
      (by simpa using hS), Eden, ← hd]

/-! ## The shape-B side -/

/-- The shape-B branch with front `frontB` and descent `descB`: the output is the two-child node witness. -/
def decBOf (frontB descB : XIR) : XIR := .seq frontB (.seq descB nodeOutIRB)

/-- **The state before the output on the shape-B branch**: the three parses, the front, the descent. -/
def preOutB (frontB descB : XIR) (inp : List Word) : St :=
  semXIR inp.toArray descB (semXIR inp.toArray frontB (semXIR inp.toArray (parseIR pzB)
    (semXIR inp.toArray (parseIR pzG) (semXIR inp.toArray (parseIR pz6) (initSt (mem6B + mpwX * inp.length))))))

theorem extEqB_tape (A : Digest → Digest → Signed → Bool) (DD decG : XIR) {frontB descB : XIR} (q : Stack)
    {c : Digest} {π : Proof} {L : Log} (x : Hdr)
    (hT : HdrTape (extractorInput c π L).toArray x) (hS : isS π = true)
    (hlen : π.size = pzB) (hD : W.InDomW c π L)
    (hI : Inv (preOutB frontB descB (extractorInput c π L)).M)
    (hO : (preOutB frontB descB (extractorInput c π L)).o = #[])
    (hH : HeapHoldsB (preOutB frontB descB (extractorInput c π L)).M q) :
    EXU3 A DD decG (decBOf frontB descB) c π L = some (witOfB x q) := by
  obtain ⟨-, t7, t8, t12⟩ := hT
  rw [EXU3, if_pos hS, if_pos hD, Eden, den]
  set inp := extractorInput c π L
  have hreg : regs ≤ mem6B := by simp only [regs, mem6B]; norm_num
  have h0 : Inv (initSt (mem6B + mpwX * inp.length)).M := inv_initSt (Nat.le_add_right_of_le hreg)
  have hk5 := Lvm6.W.parse_isK pz6 inp.toArray _ h0
  have hz5 := parse_regs pz6 inp.toArray _ h0
  have h1 := inv_sem inp.toArray (wf_parseIR pz6) h0
  have hzG := parse_regs pzG inp.toArray _ h1
  have h2 := inv_sem inp.toArray (wf_parseIR pzG) h1
  have hzB := parse_regs pzB inp.toArray _ h2
  have hpos : 0 < π.data.size := by
    have : π.size = π.data.size := rfl
    rw [← this, hlen]; simp only [pzB]; norm_num
  have hb0 : π.data[0]? = some sByte := by
    have hg : π.data.getD 0 0 = sByte := by simpa [isS] using hS
    rw [Array.getElem?_eq_getElem hpos]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hpos] at hg
    simpa using hg
  have hK5 : inp.toArray.getD 5 0 &&& 0xFF = kindS := by
    apply BitVec.eq_of_toNat_eq
    rw [Lvm6.W.lowByte, getD_toArray, Lvm6.W.tape_byte0 c π L hb0]
    rfl
  have hZ : inp.toArray.getD 4 0 = BitVec.ofNat 64 pzB := by
    rw [getD_toArray, tape_getD4, hlen]; rfl
  have hZ6 : ¬ inp.toArray.getD 4 0 = BitVec.ofNat 64 pz6 := by rw [hZ]; decide
  have hZG : ¬ inp.toArray.getD 4 0 = BitVec.ofNat 64 pzG := by rw [hZ]; decide
  rw [if_pos hK5] at hk5
  rw [if_neg hZ6] at hz5
  rw [if_neg hZG] at hzG
  rw [if_pos hZ] at hzB
  rw [extIRU3, semXIR_seq, semXIR_ite, if_neg (by rw [hk5]; decide), decUIR3, semXIR_ite, if_pos hz5, semXIR_seq,
    semXIR_ite, if_pos hzG, elseB, semXIR_seq, semXIR_ite, if_neg (by rw [hzB]; decide), decBOf, semXIR_seq,
    semXIR_seq]
  rw [show semXIR inp.toArray descB (semXIR inp.toArray frontB (semXIR inp.toArray (parseIR pzB)
    (semXIR inp.toArray (parseIR pzG) (semXIR inp.toArray (parseIR pz6) (initSt (mem6B + mpwX * inp.length))))))
      = preOutB frontB descB inp from rfl]
  rw [(nodeOutIRB_sem inp.toArray _ hI x.c' x.h x.n.toNat t12 t8 t7 (UInt64.toNat_lt _)).1, hO, Array.toList_empty,
    List.nil_append, out_witOfB hH]
  exact decodeWit_witOfB x q

end Lvm6.XB
