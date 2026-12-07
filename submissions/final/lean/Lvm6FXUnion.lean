-- New for P17F (LEAN stream, X): the union extractor. One program for both shapes: the parse at `pz6` (`P17`'s
-- `S` branch `dec6 DD` unchanged), and on any other size a second parse at `pzG = 168,024` (`P17H`) into the final
-- shape's `S` branch `decG`. `computesU`, `sizeU`, `wBranchU`, `EXU_P17` (the `P17` side transfers to `EX6D`) and
-- `extEqG_at` (the `P17H` side from the heap fact) over any `decG = frontG ; descG ; outIR6` with `DecOkG`.
import Lvm6XDom
import Lvm6FormatP17H

/-!
# The union extractor `extXU`

* **`extIRU DD decG`** `= parse pz6 ; if K then (if |π| = pz6 then dec6 DD else (parse pzG ; if |π| = pzG then decG))
  else W`. **`extXU`** `= toProg mem6 mpwX extIRU` (memory `2^30 + 3t`, as `extX6`).
* **`EXU A DD decG`**: a `W` proof decoded; an `S` proof on the domain: `Eden … extIRU`; outside: `search A (hdrKey6 π)`.
* **`DecOkG decG`**: the final shape's branch is well formed, safe on tapes of `pzG`-byte proofs, within the cost
  bound of `cost_dec6_le` (`2^47 − 2^32 + 8000 t`) and outputs at most `outCap` words.
* **`o_extIRU`**: off `pzG` sizes (or on non-`S` bytes) the output is `extIR6 DD`'s; **`EXU_P17`**, **`wBranchU`**.
* **`computesU`**: `Computes (extXU DD decG) (EXU A DD decG) fuel6`; **`sizeU`**.
* **`hdrTapeG`**, **`ExtSpec6G`**, **`preOutG`**, **`extEqG_at`**: on a `P17H` replay with `|π| = pzG`, on the domain,
  with the heap fact after `descG`, `EXU A DD decG c π L = some (ExtSpec6G I c x h)`.
-/

set_option autoImplicit false

namespace Lvm6.X

open RecursionFast Lvm.X Lvm.Nb
open LeanVM.Protocol.Compile (Ev)
open Lvm Lvm.T Lvm.FS
open RecursionFast.WitnessSending (decode)

/-! ## The program -/

/-- The `S` proof size at `P17H` (`piLen_P17H`). -/
def pzG : ℕ := 168024

/-- `pzG` is `P17H`'s proof length. -/
theorem pzG_eq : pzG = piLenOf P17H := piLen_P17H.symm

/-- **The `S` dispatch**: `P17`'s branch at `|π| = pz6`, else a parse at `pzG` and the final shape's branch. -/
def decUIR (DD decG : XIR) : XIR :=
  .ite rIsSz (dec6 DD) (.seq (parseIR pzG) (.ite rIsSz decG (.blk [])))

/-- **The union extractor's IR.** -/
def extIRU (DD decG : XIR) : XIR := .seq (parseIR pz6) (.ite rIsK (decUIR DD decG) wIR)

/-- **The union extractor program** (`2^30 + 3t` words). -/
def extXU (DD decG : XIR) : XProg := toProg mem6 mpwX (extIRU DD decG)

/-- **The union extractor's specification**: the denotation on the domain, the key search outside it, the decoder on
a `W` proof. -/
def EXU (A : Digest → Digest → Signed → Bool) (DD decG : XIR) (c : Digest) (π : Proof) (L : Log) : Option Wit :=
  if isS π = true then
    (if W.InDomW c π L then Eden mem6 mpwX (extIRU DD decG) c π L else search A (hdrKey6 π) c)
  else decode π

/-- **The final shape's branch obligations.** -/
structure DecOkG (decG : XIR) : Prop where
  wf : WF decG
  safe : ∀ c (π : Proof) (L : Log), π.size = pzG → (∀ e ∈ L, e.1.size < 2 ^ 64) →
    (extractorInput c π L).length ≤ 2 ^ 64 →
    Safe (extractorInput c π L).toArray (extractorInput c π L).length decG
  cost : ∀ t, cost decG t ≤ 2 ^ 47 - 2 ^ 32 + 8000 * t
  outs : ∀ t, outs decG t ≤ outCap

/-! ## Structure, cost, size -/

/-- The parse is well formed. -/
theorem wf_parseIR (pz : ℕ) : WF (parseIR pz) := (wf_extIRWith (pz := pz) (dec := .blk []) (by simp [WF])).1

/-- The `W` branch is well formed. -/
theorem wf_wIR : WF wIR := (wf_extIRWith (pz := 0) (dec := .blk []) (by simp [WF])).2.2

/-- The union program is well formed. -/
theorem wf_extIRU {DD decG : XIR} (h6 : WF (dec6 DD)) (hG : WF decG) : WF (extIRU DD decG) :=
  ⟨wf_parseIR _, ⟨h6, wf_parseIR _, hG, by simp [WF]⟩, wf_wIR⟩

/-- The parse costs `19` steps. -/
theorem cost_parseIR (pz t : ℕ) : cost (parseIR pz) t = 19 := by
  simp only [parseIR, readAt, kindPs, cost, blkSteps, List.length_cons, List.length_nil]
  norm_num

/-- The `W` branch's cost. -/
theorem cost_wIR (t : ℕ) : cost wIR t = 23 + 8 * t := by
  simp +decide only [wIR, wPre, wCntPs, wBody, readAt, cost, blkSteps,
    List.length_cons, List.length_nil, Aff.eval, Nat.div_one, ↓reduceIte, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub,
    Nat.zero_add, Nat.one_mul]
  omega

/-- The union program's cost bound, by branch. -/
theorem cost_extIRU (DD decG : XIR) (t : ℕ) :
    cost (extIRU DD decG) t =
      19 + (max (max (cost (dec6 DD) t) (19 + (max (cost decG t) (blkSteps 0) + 1) + 1) + 1) (23 + 8 * t) + 1) + 1 := by
  simp only [extIRU, decUIR, cost, cost_parseIR, cost_wIR, List.length_nil]

/-- **The fuel covers the union program** when both branches are within `cost_dec6_le`'s bound. -/
theorem fuel_coversU {DD decG : XIR} (h6 : ∀ t, cost (dec6 DD) t ≤ 2 ^ 47 - 2 ^ 32 + 8000 * t)
    (hG : ∀ t, cost decG t ≤ 2 ^ 47 - 2 ^ 32 + 8000 * t) (t : ℕ) :
    mem6 + mpwX * t + cost (extIRU DD decG) t + 8 ≤ fuel6 t := by
  have a := h6 t
  have b := hG t
  have e : blkSteps 0 ≤ 8 := by simp [blkSteps]
  rw [cost_extIRU]
  simp only [mem6, mpwX, fuel6] at *
  generalize blkSteps 0 = z at e
  (clear * - a b e; omega)

/-- The parse's size does not depend on the proof size. -/
theorem sizeIR_parseIR (pz : ℕ) : sizeIR (parseIR pz) = sizeIR (parseIR 0) := by
  simp only [parseIR, readAt, kindPs, sizeIR, blkSteps, List.length_cons, List.length_nil]

/-- **The union program's size** (`sizeIR (dec6 DD) + sizeIR decG` within `2^20 − 256`). -/
theorem sizeU {DD decG : XIR} (h : sizeIR (dec6 DD) + sizeIR decG ≤ 2 ^ 20 - 256) :
    (extXU DD decG).body.size ≤ progCap := by
  rw [extXU, body_size_toProg]
  have e : sizeIR (extIRU DD decG) = 2 * sizeIR (parseIR 0) + sizeIR (dec6 DD) + sizeIR decG +
      sizeIR (.blk []) + sizeIR wIR + 5 := by
    simp only [extIRU, decUIR, sizeIR_seq, sizeIR, sizeIR_parseIR pzG, sizeIR_parseIR pz6]
    omega
  have hw : sizeIR wIR + sizeIR (parseIR 0) + 3 + sizeIR (.blk []) = 53 := by
    have := sizeIR_extIRWith 0 (.blk [])
    simp only [extIRWith, sizeIR_seq, sizeIR] at this ⊢
    omega
  rw [e]
  simp only [progCap]
  omega

/-- `sizeIR (dec6 descX)` is the descent's and at most `112,285` more (`size_extX6`'s count). -/
theorem sizeIR_dec6_le (descX : XIR) : sizeIR (dec6 descX) ≤ sizeIR descX + 112285 := by
  have hc := sizeIR_chain6_le
  rw [dec6, frontIR6, sizeIR_seq, sizeIR_seq, sizeIR_seq, sizeIR_seq, sizeIR_readsIR6, sizeIR_outIR6,
    sizeIR_idxIR6]
  omega

/-- **`sizeU` at the deployed `P17` descent**: a final-shape branch of at most `400,000` statements fits. -/
theorem sizeU_FDep {decG : XIR} (h : sizeIR decG ≤ 400000) :
    (extXU (.seq fillIR (descX6 (LvD FDep) finX)) decG).body.size ≤ progCap := by
  refine sizeU ?_
  have h1 := sizeIR_dec6_le (.seq fillIR (descX6 (LvD FDep) finX))
  have h2 := sizeIR_F FDep
  generalize sizeIR (dec6 (.seq fillIR (descX6 (LvD FDep) finX))) = a at h1 ⊢
  generalize sizeIR (.seq fillIR (descX6 (LvD FDep) finX)) = b at h1 h2
  omega

/-! ## The parse's flags -/

/-- `toWord` is injective below `2^64`. -/
theorem toWord_inj_lt {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : toWord a = BitVec.ofNat 64 b) : a = b := by
  have := congrArg BitVec.toNat h
  rwa [toNat_toWord ha, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb] at this

/-- **Off size `pzG`, or on a non-`S` first byte, the union program outputs what `extIR6 DD` does.** -/
theorem o_extIRU (DD decG : XIR) (I : Array Word) (s : St) (hM : Inv s.M)
    (h : I.getD 5 0 &&& 0xFF = kindS → I.getD 4 0 ≠ BitVec.ofNat 64 pzG) :
    (semXIR I (extIRU DD decG) s).o = (semXIR I (extIR6 DD) s).o := by
  have hk5 := Lvm6.W.parse_isK pz6 I s hM
  have hz5 := parse_regs pz6 I s hM
  have h1 : Inv (semXIR I (parseIR pz6) s).M := inv_sem I (wf_parseIR _) hM
  rw [extIRU, extIR6, extIRWith, semXIR_seq, semXIR_seq, semXIR_ite, semXIR_ite]
  generalize semXIR I (parseIR pz6) s = s1 at hk5 hz5 h1
  by_cases hk : rd s1.M rIsK = 0
  · rw [if_pos hk, if_pos hk]
  · rw [if_neg hk, if_neg hk, decUIR, semXIR_ite, semXIR_ite]
    by_cases hz : rd s1.M rIsSz = 0
    · rw [if_pos hz, if_pos hz, semXIR_seq, semXIR_ite]
      have hK : I.getD 5 0 &&& 0xFF = kindS := by
        by_contra hn; rw [if_neg hn] at hk5; exact hk hk5
      have hzG := parse_regs pzG I s1 h1
      rw [if_neg (h hK)] at hzG
      rw [if_pos hzG]
      simp only [semXIR, runPrims_nil, parse_o]
    · rw [if_neg hz, if_neg hz]

/-- **`EXU` at `|π| = pz6` is `EX6D`** (the `P17` side transfers). -/
theorem EXU_P17 (A : Digest → Digest → Signed → Bool) (DD decG : XIR) {c : Digest} {π : Proof} {L : Log}
    (hs : π.size = pz6) : EXU A DD decG c π L = EX6D A DD c π L := by
  unfold EXU EX6D
  by_cases hS : isS π = true
  · rw [if_pos hS, if_pos hS]
    by_cases hD : W.InDomW c π L
    · rw [if_pos hD, if_pos hD, Eden, Eden, den, den]
      have hreg : regs ≤ mem6 := by simp only [regs, mem6]; norm_num
      rw [o_extIRU DD decG _ _ (inv_initSt (Nat.le_add_right_of_le hreg)) fun _ => by
        rw [getD_toArray, tape_getD4, hs]
        intro he
        have := toWord_inj_lt (by simp only [pz6]; norm_num) (by simp only [pzG]; norm_num) he
        simp only [pz6, pzG] at this
        omega]
    · rw [if_neg hD, if_neg hD]
  · rw [if_neg hS, if_neg hS]

/-- **On a `W` proof the union program's denotation is the decoder's.** -/
theorem edenU_W (DD decG : XIR) (c : Digest) (π : Proof) (L : Log) (hπ : π.size < 2 ^ 64) (hW : isS π = false) :
    Eden mem6 mpwX (extIRU DD decG) c π L = decode π := by
  rw [← eden6_W DD c π L hπ hW, Eden, Eden, den, den]
  have hreg : regs ≤ mem6 := by simp only [regs, mem6]; norm_num
  rw [o_extIRU DD decG _ _ (inv_initSt (Nat.le_add_right_of_le hreg)) fun hK he => ?_]
  rw [getD_toArray, tape_getD4] at he
  have hsz := toWord_inj_lt hπ (by simp only [pzG]; norm_num) he
  have hpos : 0 < π.data.size := by
    have : π.size = π.data.size := rfl
    rw [← this, hsz]; simp only [pzG]; norm_num
  have h0 : π.data[0]? = some (π.data[0]) := Array.getElem?_eq_getElem hpos
  have h2 := congrArg BitVec.toNat hK
  rw [Lvm6.W.lowByte, getD_toArray, Lvm6.W.tape_byte0 c π L h0] at h2
  have hb : π.data[0] = sByte := UInt8.toNat_inj.mp h2
  have hg : π.data.getD 0 0 = sByte := by
    rw [Array.getD_eq_getD_getElem?, h0]; exact hb
  simp [isS, hg] at hW

/-- **The `W` branch.** -/
theorem wBranchU (A : Digest → Digest → Signed → Bool) (DD decG : XIR) (c : Digest) (π : Proof) (L : Log)
    (hW : isS π = false) : EXU A DD decG c π L = decode π := by
  rw [EXU, if_neg (by simp [hW])]

/-! ## Halting -/

/-- **The union program halts within `fuel6` with at most `outCap` words** on the domain. -/
theorem haltsU {DD decG : XIR} (hD : DescOk6 DD) (hG : DecOkG decG) (c : Digest) (π : Proof) (L : Log)
    (hπ : π.size ≤ 8 * outCap) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64) :
    ∃ o, (extXU DD decG).run (extractorInput c π L) (fuel6 (extractorInput c π L).length) = some o ∧
      o.length ≤ outCap := by
  set inp := extractorInput c π L
  have ha : π.size ≤ 8 * outCap := hπ
  rw [outCap] at ha
  have h4 : inp.toArray.getD 4 0 = toWord π.size := by rw [getD_toArray, tape_getD4]
  have hlen : (π.size + 7) / 8 + 6 ≤ inp.length := tape_length c π L
  have hwf := wf_extIRU (wf_dec6 hD) hG.wf
  have hreg : regs ≤ mem6 := by simp only [regs, mem6]; norm_num
  have h0 : Inv (initSt (mem6 + mpwX * inp.length)).M := inv_initSt (Nat.le_add_right_of_le hreg)
  generalize hs0 : initSt (mem6 + mpwX * inp.length) = s0 at h0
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
  have hB : BoundsOk I inp.length (extIRU DD decG) s0 := by
    rw [extIRU, boundsOk_seq]
    refine ⟨boundsOk_of_safe (safe_parseIR pz6 _ _) (wf_parseIR _) _ h0, ?_⟩
    rw [hs1, boundsOk_ite]
    by_cases hk : rd s1.M rIsK = 0
    · rw [if_pos hk]
      exact boundsOk_of_safe (safe_wIR (by (clear * - ha; omega)) h4 (by (clear * - hlen; omega))) wf_wIR _ h1
    · rw [if_neg hk, decUIR, boundsOk_ite]
      by_cases hz : rd s1.M rIsSz = 0
      · rw [if_pos hz, boundsOk_seq]
        refine ⟨boundsOk_of_safe (safe_parseIR pzG _ _) (wf_parseIR _) _ h1, ?_⟩
        rw [hs2, boundsOk_ite]
        by_cases hz2 : rd s2.M rIsSz = 0
        · rw [if_pos hz2]; trivial
        · rw [if_neg hz2, ← hI]
          exact boundsOk_of_safe (hG.safe c π L (hpG hz2) hq ht) hG.wf _ h2
      · rw [if_neg hz, ← hI]
        exact boundsOk_of_safe (safe_dec6 hD c π L (hpi hz) hq ht) (wf_dec6 hD) _ h1
  have hrun := run_toProg (P := extIRU DD decG) (input := inp) (f := fuel6 inp.length) hreg hwf
    (by rw [hs0, hI]; exact hB) (fuel_coversU (cost_dec6_le hD) hG.cost _)
  rw [hs0, hI] at hrun
  refine ⟨_, hrun, ?_⟩
  by_cases hk : rd s1.M rIsK = 0
  · have e : semXIR I (extIRU DD decG) s0 = semXIR I wIR s1 := by
      rw [extIRU, semXIR_seq, hs1, semXIR_ite, if_pos hk]
    have hw : (ceil8 (I.getD 4 0)).toNat = (π.size + 7) / 8 := by rw [h4, toNat_ceil8 (by (clear * - ha; omega))]
    have := congrArg List.length ((congrArg (fun s' : St => s'.o.toList) e).trans
      (wIR_sem I _ h1 (by (clear * - ha hw; omega))))
    simp only [hpo, hw, Array.toList_empty, List.nil_append, List.length_map, List.length_range] at this
    rw [this, outCap]
    (clear * - ha hw this; omega)
  · by_cases hz : rd s1.M rIsSz = 0
    · by_cases hz2 : rd s2.M rIsSz = 0
      · have e : semXIR I (extIRU DD decG) s0 = semXIR I (.blk []) s2 := by
          rw [extIRU, semXIR_seq, hs1, semXIR_ite, if_neg hk, decUIR, semXIR_ite, if_pos hz, semXIR_seq, hs2,
            semXIR_ite, if_pos hz2]
        have hl : (semXIR I (extIRU DD decG) s0).o.toList.length = 0 := by
          rw [e]; simp [semXIR, hpo2]
        rw [hl]; exact Nat.zero_le _
      · have e : semXIR I (extIRU DD decG) s0 = semXIR I decG s2 := by
          rw [extIRU, semXIR_seq, hs1, semXIR_ite, if_neg hk, decUIR, semXIR_ite, if_pos hz, semXIR_seq, hs2,
            semXIR_ite, if_neg hz2]
        have := outs_le (I := I) inp.length decG _ hG.wf h2
          (boundsOk_of_safe (hI ▸ hG.safe c π L (hpG hz2) hq ht) hG.wf _ h2)
        rw [hpo2, ← e] at this
        have h3 := hG.outs inp.length
        simp only [Array.size_empty, Nat.zero_add] at this
        rw [Array.length_toList]; exact this.trans h3
    · have e : semXIR I (extIRU DD decG) s0 = semXIR I (dec6 DD) s1 := by
        rw [extIRU, semXIR_seq, hs1, semXIR_ite, if_neg hk, decUIR, semXIR_ite, if_neg hz]
      have := outs_le (I := I) inp.length (dec6 DD) _ (wf_dec6 hD) h1
        (boundsOk_of_safe (hI ▸ safe_dec6 hD c π L (hpi hz) hq ht) (wf_dec6 hD) _ h1)
      rw [hpo, ← e] at this
      have h3 := outs_dec6 hD inp.length
      simp only [Array.size_empty, Nat.zero_add] at this
      rw [Array.length_toList]; exact this.trans h3

/-- **`computesU`**: the union extractor halts within `fuel6` with at most `outCap` words on the contract's domain,
and its output denotes `EXU`. -/
theorem computesU (A : Digest → Digest → Signed → Bool) {DD decG : XIR} (hD : DescOk6 DD) (hG : DecOkG decG) :
    Computes (extXU DD decG) (EXU A DD decG) fuel6 := by
  intro c π L h1 h2 h3
  obtain ⟨o, ho, hl⟩ := haltsU hD hG c π L h1 h2 h3
  have hwf := wf_extIRU (wf_dec6 hD) hG.wf
  refine ⟨o, ho, hl, ?_⟩
  have hd := den_of_run (by simp only [regs, mem6]; norm_num) hwf ho
  by_cases hS : isS π = true
  · rw [EXU, if_pos hS, if_pos ⟨h1, h2, h3⟩, Eden, ← hd]
  · rw [EXU, if_neg hS, ← edenU_W DD decG c π L (lt_of_le_of_lt h1 (by simp only [outCap]; norm_num))
      (by simpa using hS), Eden, ← hd]

/-! ## The final shape's side -/

/-- The header bytes `Ex` replays are the first `hdrLen` bytes of the proof (any shape). -/
theorem Ex_hdrG {prog : Shape → Digest → List UInt8 → LeanVM.Protocol.Compile.VerifierProgram Bool} {sh : Shape}
    {vk : Digest} {c : Digest} {π : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hE : (schemeOf prog sh vk).Ex (fun _ x h => (x, h)) c π L = some (x, h)) :
    x = π.data.toList.take (V.hdrLen (toV sh)) ∧ V.hdrLen (toV sh) ≤ π.size := by
  unfold Scheme.Ex at hE
  have hh : (schemeOf prog sh vk).hdr π = V.hdr6 (toV sh) π := rfl
  rw [hh] at hE
  by_cases hs : V.hdrLen (toV sh) ≤ π.size
  · rw [V.hdr6, if_pos hs] at hE
    refine ⟨?_, hs⟩
    try dsimp only at hE
    split_ifs at hE
    obtain ⟨e₀, -, hE⟩ := Option.bind_eq_some_iff.mp hE
    obtain ⟨e₁, -, hE⟩ := Option.bind_eq_some_iff.mp hE
    obtain ⟨r, -, hr⟩ := Option.bind_eq_some_iff.mp hE
    split_ifs at hr
    cases hr
    rfl
  · rw [V.hdr6, if_neg hs] at hE
    cases hE

/-- **The replayed header's fields are on the tape** (any shape; `hdrTape6`'s twin). -/
theorem hdrTapeG {prog : Shape → Digest → List UInt8 → LeanVM.Protocol.Compile.VerifierProgram Bool} {sh : Shape}
    {vk : Digest} (c : Digest) (π : Proof) (L : Log) (x : List UInt8) (h : List Ev)
    (hE : (schemeOf prog sh vk).Ex (fun _ x h => (x, h)) c π L = some (x, h)) :
    HdrTape (extractorInput c π L).toArray (hdrView sh x) := by
  obtain ⟨rfl, hH⟩ := Ex_hdrG hE
  have h136 : 136 ≤ V.hdrLen (toV sh) := by simp only [V.hdrLen]; omega
  refine ⟨?_, ?_, fun i hi => ?_, ?_⟩
  · exact tape_u64 (o := 8) (by norm_num) (by omega) hH
  · exact tape_u64 (o := 16) (by norm_num) (by omega) hH
  · exact tape_digest (o := 24) (by norm_num) (by omega) hH hi
  · have hl : (packBytes (hdrView sh (π.data.toList.take (V.hdrLen (toV sh)))).c'.toList).length = 4 := by
      rw [packBytes_length, Vector.length_toList]
    refine List.ext_getElem (by rw [List.length_map, List.length_range, hl]) fun i h1 h2 => ?_
    rw [List.getElem_map, List.getElem_range, ← List.getD_eq_getElem _ 0 h2]
    exact tape_digest (o := 56) (by norm_num) (by omega) hH (by simpa using h1)

/-- **The extraction map at `P17H`** (`ExtSpec6`'s twin with `hdrView P17H`). -/
noncomputable def ExtSpec6G (I : OpeningIface) : Digest → List UInt8 → List Ev → Wit :=
  fun _ x h => witOf6 (hdrView P17H x) (pick6 I h) (child6 (pick6 I h)) (sigLeaf6 (pick6 I h))

/-- The final shape's branch with front `frontG` and descent `descG`. -/
def decGOf (frontG descG : XIR) : XIR := .seq frontG (.seq descG outIR6)

/-- **The state before the output on the final shape's branch**: both parses, the front, the descent. -/
def preOutG (frontG descG : XIR) (inp : List Word) : St :=
  semXIR inp.toArray descG (semXIR inp.toArray frontG (semXIR inp.toArray (parseIR pzG)
    (semXIR inp.toArray (parseIR pz6) (initSt (mem6 + mpwX * inp.length)))))

/-- **The final shape's output from the tape's header words**: on a `pzG`-byte `S` proof on the domain whose header
fields `hdrView P17H x` are on the tape, when the state before the output holds `pick6 I h`, the union extractor
returns `ExtSpec6G I c x h`. -/
theorem extEqG_tape (A : Digest → Digest → Signed → Bool) (DD : XIR) {frontG descG : XIR} (I : OpeningIface)
    {c : Digest} {π : Proof} {L : Log} {x : List UInt8} (h : List Ev)
    (hT : HdrTape (extractorInput c π L).toArray (hdrView P17H x)) (hS : isS π = true)
    (hlen : π.size = pzG) (hD : W.InDomW c π L)
    (hI : Inv (preOutG frontG descG (extractorInput c π L)).M)
    (hO : (preOutG frontG descG (extractorInput c π L)).o = #[])
    (hH : HeapHolds (preOutG frontG descG (extractorInput c π L)).M (pick6 I h)) :
    EXU A DD (decGOf frontG descG) c π L = some (ExtSpec6G I c x h) := by
  obtain ⟨t6, t7, t8, t12⟩ := hT
  rw [EXU, if_pos hS, if_pos hD, Eden, den]
  set inp := extractorInput c π L
  have hreg : regs ≤ mem6 := by simp only [regs, mem6]; norm_num
  have h0 : Inv (initSt (mem6 + mpwX * inp.length)).M := inv_initSt (Nat.le_add_right_of_le hreg)
  have hk5 := Lvm6.W.parse_isK pz6 inp.toArray _ h0
  have hz5 := parse_regs pz6 inp.toArray _ h0
  have h1 := inv_sem inp.toArray (wf_parseIR pz6) h0
  have hzG := parse_regs pzG inp.toArray _ h1
  have hpos : 0 < π.data.size := by
    have : π.size = π.data.size := rfl
    rw [← this, hlen]; simp only [pzG]; norm_num
  have hb0 : π.data[0]? = some sByte := by
    have hg : π.data.getD 0 0 = sByte := by simpa [isS] using hS
    rw [Array.getElem?_eq_getElem hpos]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hpos] at hg
    simpa using hg
  have hK5 : inp.toArray.getD 5 0 &&& 0xFF = kindS := by
    apply BitVec.eq_of_toNat_eq
    rw [Lvm6.W.lowByte, getD_toArray, Lvm6.W.tape_byte0 c π L hb0]
    rfl
  have hZ : inp.toArray.getD 4 0 = BitVec.ofNat 64 pzG := by
    rw [getD_toArray, tape_getD4, hlen]; rfl
  have hZ6 : ¬ inp.toArray.getD 4 0 = BitVec.ofNat 64 pz6 := by
    rw [hZ]; decide
  rw [if_pos hK5] at hk5
  rw [if_neg hZ6] at hz5
  rw [if_pos hZ] at hzG
  rw [extIRU, semXIR_seq, semXIR_ite, if_neg (by rw [hk5]; decide), decUIR, semXIR_ite, if_pos hz5, semXIR_seq,
    semXIR_ite, if_neg (by rw [hzG]; decide), decGOf, semXIR_seq, semXIR_seq]
  rw [show semXIR inp.toArray descG (semXIR inp.toArray frontG (semXIR inp.toArray (parseIR pzG)
    (semXIR inp.toArray (parseIR pz6) (initSt (mem6 + mpwX * inp.length))))) = preOutG frontG descG inp from rfl]
  rw [outIR6_sem inp.toArray _ hI t6 (UInt64.toNat_lt _) (hdrView P17H x).c' (hdrView P17H x).h
    (hdrView P17H x).n.toNat t12 t8 t7 (UInt64.toNat_lt _), hO, Array.toList_empty, List.nil_append,
    out_witOf6 hH]
  exact decodeWit_witWords _ (fits_witOf6 childFits6 _ _)

/-- **`extEqG_at`** (`extEq6_at`'s twin): on a `P17H` replay of a `pzG`-byte `S` proof on the domain, when the state
before the output holds `pick6 I h` (the descent's heap fact), the union extractor returns `ExtSpec6G I c x h`. -/
theorem extEqG_at {prog : Shape → Digest → List UInt8 → LeanVM.Protocol.Compile.VerifierProgram Bool} {vk : Digest}
    (A : Digest → Digest → Signed → Bool) (DD : XIR) {frontG descG : XIR} (I : OpeningIface)
    {c : Digest} {π : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hE : (schemeOf prog P17H vk).Ex (fun _ x h => (x, h)) c π L = some (x, h)) (hS : isS π = true)
    (hlen : π.size = pzG) (hD : W.InDomW c π L)
    (hI : Inv (preOutG frontG descG (extractorInput c π L)).M)
    (hO : (preOutG frontG descG (extractorInput c π L)).o = #[])
    (hH : HeapHolds (preOutG frontG descG (extractorInput c π L)).M (pick6 I h)) :
    EXU A DD (decGOf frontG descG) c π L = some (ExtSpec6G I c x h) :=
  extEqG_tape A DD I h (hdrTapeG c π L x h hE) hS hlen hD hI hO hH

/-- **`extEqG_at` against the ideal extractor**: on an available log of a knowledge certificate at `P17H` whose map is
`ExtSpec6G I`, given the length and the descent's heap fact on the replayed history. -/
theorem extEqG_ideal {prog : Shape → Digest → List UInt8 → LeanVM.Protocol.Compile.VerifierProgram Bool}
    {vk : Digest} {R : Digest → Wit → Prop} (K : KCert (schemeOf prog P17H vk) R) (I : OpeningIface)
    (A : Digest → Digest → Signed → Bool) (DD : XIR) {frontG descG : XIR} (hK : K.ext = ExtSpec6G I)
    {c : Digest} {π : Proof} {L : Log} (hA : Avail K c π L) (hlen : π.size = pzG) (hD : W.InDomW c π L)
    (descends : ∀ x h, (schemeOf prog P17H vk).Ex (fun _ x h => (x, h)) c π L = some (x, h) →
      Inv (preOutG frontG descG (extractorInput c π L)).M ∧ (preOutG frontG descG (extractorInput c π L)).o = #[] ∧
        HeapHolds (preOutG frontG descG (extractorInput c π L)).M (pick6 I h)) :
    EXU A DD (decGOf frontG descG) c π L = Eideal K c π L := by
  obtain ⟨hS, -, hμ, hacc⟩ := hA
  obtain ⟨w, hw, -⟩ := Scheme.final_law K L c π hμ hacc
  rw [Eideal, hw]
  rw [Ex_map] at hw
  obtain ⟨⟨x, h⟩, hp, rfl⟩ := Option.map_eq_some_iff.mp hw
  obtain ⟨hI, hO, hH⟩ := descends x h hp
  rw [extEqG_at A DD I hp hS hlen hD hI hO hH, hK]

end Lvm6.X
