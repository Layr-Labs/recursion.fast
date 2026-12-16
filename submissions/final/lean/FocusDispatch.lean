import FocusDriver
import FocusShape
set_option maxRecDepth 24000
set_option maxHeartbeats 8000000
namespace Lvm6.BipBridge

open RecursionFast Lvm Lvm.T Lvm.FS Lvm.Bip Lvm.X Lvm6 Lvm6.X LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Cert (scheme4 scheme0L schemeBU isBH isB isBH_of_isLeafH)
open Lvm6.Leaf (isLeaf isLeafH progLeaf schemeLeaf ExtLeaf RGLeaf specLeafG)
open Lvm6.Params17BS (mchgDrawC mchgDrawKq)
open Lvm6.Focus (queryT)
open Lvm6.Whir (drawDig)
open scoped NNReal ENNReal
section AgreeOnBip

variable {S S' : Scheme} {K : ℕ → ℕ → Prop}

theorem openOneBip_agreeOn (hA : Scheme.AgreeOn S S' K) (m : BipMode) (tree : ℕ) {ci : CapI}
    (hk : K ci.ht ci.wd) (p : ℕ) (body : Bytes) :
    openOneBip S m tree ci p body = openOneBip S' m tree ci p body := by
  cases m with
  | tag228 => exact Scheme.openOne_congr hA hk p body
  | mchg => simp only [openOneBip, Scheme.lb_congr hA hk, Scheme.padRow_congr hA hk]

theorem openAllBip_agreeOn (hA : Scheme.AgreeOn S S' K) (m : BipMode) (tree : ℕ) {ci : CapI}
    (hk : K ci.ht ci.wd) :
    ∀ (ps : List ℕ) (body : Bytes), openAllBip S m tree ci ps body = openAllBip S' m tree ci ps body
  | [], _ => rfl
  | p :: ps, body => by
    simp only [openAllBip, openOneBip_agreeOn hA m tree hk, openAllBip_agreeOn hA m tree hk ps]

theorem wordOfP17_agreeOn (hA : Scheme.AgreeOn S S' K) (L : Log) {ci : CapI}
    (hk : K ci.ht ci.wd) : wordOfP17 S L ci = wordOfP17 S' L ci := by
  funext p
  simp only [wordOfP17, Scheme.padRow_congr hA hk]

theorem wordOfMchg_agreeOn (hA : Scheme.AgreeOn S S' K) (Lc : Log) (tree : ℕ) {ci : CapI}
    (hk : K ci.ht ci.wd) : wordOfMchg S Lc tree ci = wordOfMchg S' Lc tree ci := by
  funext p
  simp only [wordOfMchg, Scheme.padRow_congr hA hk]

theorem runWBip_agreeOn (hA : Scheme.AgreeOn S S' K) (m : BipMode) :
    ∀ (p : VerifierProgram Bool), CommitsIn K p → ∀ (n : ℕ) (st : Digest) (buf : Bytes)
      (caps : List CapI) (body : Bytes), (∀ ci ∈ caps, K ci.ht ci.wd) →
      runWBip S m n p st buf caps body = runWBip S' m n p st buf caps body
  | .ret _, _, _, _, _, _, _, _ => rfl
  | .fail, _, _, _, _, _, _, _ => rfl
  | .grind _ _, _, _, _, _, _, _, _ => rfl
  | .read k, hp, n, st, buf, caps, body, hc => by
    simp only [runWBip, hA.rw, hA.decE]
    split
    · rfl
    · exact runWBip_agreeOn hA m _ (hp _) _ _ _ _ _ hc
  | .sample k, hp, n, st, buf, caps, body, hc => by
    simp only [runWBip, hA.chal]
    split
    · congr 1; funext a; exact runWBip_agreeOn hA m _ (hp _) _ _ _ _ _ hc
    · rfl
  | .commit ht w k, hp, n, st, buf, caps, body, hc => by
    simp only [runWBip, Scheme.capBytes_congr hA hp.1, Scheme.capI_congr hA hp.1]
    split
    · rfl
    · refine runWBip_agreeOn hA m _ hp.2 _ _ _ _ _ fun ci hci => ?_
      rcases List.mem_append.mp hci with h | h
      · exact hc ci h
      · rw [List.mem_singleton] at h; subst h; exact hp.1
  | .query i ps k, hp, n, st, buf, caps, body, hc => by
    simp only [runWBip]
    cases hci : caps[i]? with
    | none => rfl
    | some ci =>
      have hk : K ci.ht ci.wd := hc ci (List.mem_of_getElem? hci)
      simp only [openAllBip_agreeOn hA m i hk]
      congr 1; funext r
      rcases r with _ | ⟨rows, rest⟩
      · rfl
      · exact runWBip_agreeOn hA m _ (hp _) _ _ _ _ _ hc

theorem trunBip_agreeOn (hA : Scheme.AgreeOn S S' K) (m : BipMode) (L : Log) :
    ∀ (p : VerifierProgram Bool), CommitsIn K p → ∀ (st : Digest) (buf : Bytes) (caps : List CapI)
      (body : Bytes) (h : List Ev), (∀ ci ∈ caps, K ci.ht ci.wd) →
      trunBip S m L p st buf caps body h = trunBip S' m L p st buf caps body h
  | .ret _, _, _, _, _, _, _, _ => rfl
  | .fail, _, _, _, _, _, _, _ => rfl
  | .grind _ _, _, _, _, _, _, _, _ => rfl
  | .read k, hp, st, buf, caps, body, h, hc => by
    simp only [trunBip, hA.rw, hA.decE]
    split
    · rfl
    · exact trunBip_agreeOn hA m L _ (hp _) _ _ _ _ _ hc
  | .sample k, hp, st, buf, caps, body, h, hc => by
    simp only [trunBip, hA.chal]
    split
    · congr 1; funext e; exact trunBip_agreeOn hA m L _ (hp _) _ _ _ _ _ hc
    · rfl
  | .commit ht w k, hp, st, buf, caps, body, h, hc => by
    simp only [trunBip, Scheme.capBytes_congr hA hp.1, Scheme.capI_congr hA hp.1]
    split
    · rfl
    · cases m with
      | tag228 =>
        simp only
        rw [wordOfP17_agreeOn hA L (ci := S'.capI ht w body) (by simpa [Scheme.capI] using hp.1)]
        refine trunBip_agreeOn hA .tag228 L _ hp.2 _ _ _ _ _ fun ci hci => ?_
        rcases List.mem_append.mp hci with h | h
        · exact hc ci h
        · rw [List.mem_singleton] at h; subst h; simpa [Scheme.capI] using hp.1
      | mchg =>
        simp only
        have hcsb : commitSepBuf S k (buf ++ body.take (S'.capBytes ht w)) (body.drop (S'.capBytes ht w)) (nReads h) =
            commitSepBuf S' k (buf ++ body.take (S'.capBytes ht w)) (body.drop (S'.capBytes ht w)) (nReads h) := by
          cases k <;> simp [commitSepBuf, hA.rw]
        rw [hcsb, wordOfMchg_agreeOn hA _ caps.length (ci := S'.capI ht w body) (by simpa [Scheme.capI] using hp.1)]
        refine trunBip_agreeOn hA .mchg L _ hp.2 _ _ _ _ _ fun ci hci => ?_
        rcases List.mem_append.mp hci with h | h
        · exact hc ci h
        · rw [List.mem_singleton] at h; subst h; simpa [Scheme.capI] using hp.1
  | .query i ps k, hp, st, buf, caps, body, h, hc => by
    simp only [trunBip]
    cases hci : caps[i]? with
    | none => rfl
    | some ci =>
      have hk : K ci.ht ci.wd := hc ci (List.mem_of_getElem? hci)
      simp only [openAllBip_agreeOn hA m i hk]
      congr 1; funext r
      rcases r with _ | ⟨rows, rest⟩
      · rfl
      · exact trunBip_agreeOn hA m L _ (hp _) _ _ _ _ _ hc

end AgreeOnBip

theorem VBip_some (S : Scheme) (modeX : S.Stmt → BipMode) {π : Proof} {x : S.Stmt} {body : Bytes}
    (h : S.hdr π = some (x, body)) (c : Digest) :
    VBip S modeX c π = if S.preOk c x then
      OProg.query (toQ S.q0) fun a₀ => OProg.query (S.seedQ a₀ x) fun st =>
        runWBip (S.atS x) (modeX x) 0 (S.P x) st [] [] body
      else OProg.ret false := by
  unfold VBip; rw [h]

theorem VBip_none (S : Scheme) (modeX : S.Stmt → BipMode) {π : Proof} (h : S.hdr π = none)
    (c : Digest) : VBip S modeX c π = OProg.ret false := by
  unfold VBip; rw [h]

theorem ExBip_some (S : Scheme) (modeX : S.Stmt → BipMode) {W' : Type}
    (ext : Digest → S.Stmt → List Ev → W') {π : Proof} {x : S.Stmt} {body : Bytes}
    (h : S.hdr π = some (x, body)) (c : Digest) (L : Log) :
    ExBip S modeX ext c π L = if S.preOk c x then
      (L.find? fun e => e.1 = toQ S.q0).bind fun e₀ =>
      (L.find? fun e => e.1 = S.seedQ e₀.2 x).bind fun e₁ =>
      (trunBip (S.atS x) (modeX x) L (S.P x) e₁.2 [] [] body []).bind fun r =>
        if r.1 then some (ext c x r.2) else none
      else none := by
  unfold ExBip; rw [h]

theorem ExBip_none (S : Scheme) (modeX : S.Stmt → BipMode) {W' : Type}
    (ext : Digest → S.Stmt → List Ev → W') {π : Proof} (h : S.hdr π = none)
    (c : Digest) (L : Log) : ExBip S modeX ext c π L = none := by
  unfold ExBip; rw [h]

/-- Off versions 3 and 4, `VBip (scheme4 ...) mode4` equals `P17`'s compiled verifier `Scheme.V`. -/
theorem VBip4_off (Φ : Phases) (hF17 : PhasesFollow Φ P17) (vk : Digest)
    (P₂ : List UInt8 → VerifierProgram Bool) (ok₂ : Digest → List UInt8 → Bool)
    (c : Digest) (π : Proof) (hb : isB π = false) (hl : isLeaf π = false) :
    VBip (scheme4 Φ vk P₂ ok₂) mode4 c π = (schemeOf (prog6 Φ) P17 vk).V c π := by
  rcases e : (schemeOf (prog6 Φ) P17 vk).hdr π with _ | ⟨x, body⟩
  · exact (VBip_none (scheme4 Φ vk P₂ ok₂) mode4 (π := π) e c).trans
      (UB.V_none (schemeOf (prog6 Φ) P17 vk) e c).symm
  · obtain ⟨hxb, hxl, K, hK, hAg⟩ := Cert.agreeOff4 Φ hF17 vk P₂ ok₂ π hb hl x body e
    rw [VBip_some (scheme4 Φ vk P₂ ok₂) mode4 (π := π) (x := x) e,
      UB.V_some (schemeOf (prog6 Φ) P17 vk) e]
    have hpre : (scheme4 Φ vk P₂ ok₂).preOk c x = (schemeOf (prog6 Φ) P17 vk).preOk c x := by
      simp only [Scheme.preOk]
      show ((if isBH x = true then _ else if isLeafH x = true then _ else _) && _) = _
      simp only [hxb, hxl, Bool.false_eq_true, ↓reduceIte]; rfl
    have hP : (scheme4 Φ vk P₂ ok₂).P x = (schemeOf (prog6 Φ) P17 vk).P x := by
      show (if isBH x = true then _ else if isLeafH x = true then _ else _) = _
      simp only [hxb, hxl, Bool.false_eq_true, ↓reduceIte]
    have hm : mode4 x = .tag228 := by simp [mode4, hxb]
    rw [hpre, hP, hm]
    split
    · refine congrArg (OProg.query _) (funext fun a₀ => congrArg (OProg.query _) (funext fun st => ?_))
      rw [runWBip_tag228]
      exact Scheme.runW_congr hAg _ hK 0 st [] [] body (by simp)
    · rfl

/-- Off versions 3 and 4, `ExBip (scheme4 ...) mode4` equals `P17`'s tag-0 extractor `ExBip _ (fun _ => .tag228)`. -/
theorem ExBip4_off (Φ : Phases) (hF17 : PhasesFollow Φ P17) (vk : Digest)
    (P₂ : List UInt8 → VerifierProgram Bool) (ok₂ : Digest → List UInt8 → Bool)
    {W' : Type} (ext : Digest → List UInt8 → List Ev → W') (c : Digest) (π : Proof) (L : Log)
    (hb : isB π = false) (hl : isLeaf π = false) :
    ExBip (scheme4 Φ vk P₂ ok₂) mode4 ext c π L =
      ExBip (schemeOf (prog6 Φ) P17 vk) (fun _ => .tag228) ext c π L := by
  rcases e : (schemeOf (prog6 Φ) P17 vk).hdr π with _ | ⟨x, body⟩
  · exact (ExBip_none (scheme4 Φ vk P₂ ok₂) mode4 ext (π := π) e c L).trans
      (ExBip_none (schemeOf (prog6 Φ) P17 vk) (fun _ => .tag228) ext e c L).symm
  · obtain ⟨hxb, hxl, K, hK, hAg⟩ := Cert.agreeOff4 Φ hF17 vk P₂ ok₂ π hb hl x body e
    rw [ExBip_some (scheme4 Φ vk P₂ ok₂) mode4 ext (π := π) (x := x) e,
      ExBip_some (schemeOf (prog6 Φ) P17 vk) (fun _ => .tag228) ext e]
    have hpre : (scheme4 Φ vk P₂ ok₂).preOk c x = (schemeOf (prog6 Φ) P17 vk).preOk c x := by
      simp only [Scheme.preOk]
      show ((if isBH x = true then _ else if isLeafH x = true then _ else _) && _) = _
      simp only [hxb, hxl, Bool.false_eq_true, ↓reduceIte]; rfl
    have hP : (scheme4 Φ vk P₂ ok₂).P x = (schemeOf (prog6 Φ) P17 vk).P x := by
      show (if isBH x = true then _ else if isLeafH x = true then _ else _) = _
      simp only [hxb, hxl, Bool.false_eq_true, ↓reduceIte]
    have hm : mode4 x = .tag228 := by simp [mode4, hxb]
    rw [hpre, hP, hm]
    split
    · congr 1; funext e₀; congr 1; funext e₁
      rw [trunBip_agreeOn hAg .tag228 L _ hK e₁.2 [] [] body [] (by simp)]
    · rfl

/-- On version 4 (`Pure-Leaf_16`), `VBip (scheme4 ...) mode4` equals `(schemeLeaf vk).V`. -/
theorem VBip4_leaf (Φ : Phases) (vk : Digest)
    (P₂ : List UInt8 → VerifierProgram Bool) (ok₂ : Digest → List UInt8 → Bool)
    (c : Digest) (π : Proof) (hl : isLeaf π = true) :
    VBip (scheme4 Φ vk P₂ ok₂) mode4 c π = (schemeLeaf vk).V c π := by
  rcases e : (scheme0L Φ vk).hdr π with _ | ⟨x, body⟩
  · exact (VBip_none (scheme4 Φ vk P₂ ok₂) mode4 (π := π) e c).trans
      (UB.V_none (schemeLeaf vk) e c).symm
  · obtain ⟨hxb, hxl, K, hK, hAg⟩ := Cert.agreeLeaf4 Φ vk P₂ ok₂ π hl x body e
    rw [VBip_some (scheme4 Φ vk P₂ ok₂) mode4 (π := π) (x := x) e,
      UB.V_some (schemeLeaf vk) (π := π) (x := x) e]
    have hpre : (scheme4 Φ vk P₂ ok₂).preOk c x = (schemeLeaf vk).preOk c x := by
      have h1 : (scheme4 Φ vk P₂ ok₂).preOk c x =
          ((schemeLeaf vk).ok c x && decide (32 + x.length ≤ queryCap)) := by
        show ((if isBH x = true then _ else if isLeafH x = true then _ else _) &&
          decide (32 + x.length ≤ queryCap)) = _
        simp only [hxb, hxl, Bool.false_eq_true, ↓reduceIte]
      have h2 : ((schemeLeaf vk).ok c x && decide (32 + x.length ≤ queryCap)) =
          (schemeLeaf vk).preOk c x := rfl
      exact h1.trans h2
    have hP1 : (scheme4 Φ vk P₂ ok₂).P x = progLeaf x := by
      show (if isBH x = true then _ else if isLeafH x = true then _ else _) = _
      simp only [hxb, hxl, Bool.false_eq_true, ↓reduceIte]
    have hP2 : (schemeLeaf vk).P x = progLeaf x := rfl
    have hm : mode4 x = .tag228 := by simp [mode4, hxb]
    have henc : (scheme4 Φ vk P₂ ok₂).enc x = (schemeLeaf vk).enc x :=
      (rfl : (scheme4 Φ vk P₂ ok₂).enc x = x).trans (rfl : x = (schemeLeaf vk).enc x)
    have hq0 : (scheme4 Φ vk P₂ ok₂).q0 = (schemeLeaf vk).q0 :=
      (rfl : (scheme4 Φ vk P₂ ok₂).q0 = V.q06).trans (rfl : V.q06 = (schemeLeaf vk).q0)
    have hseed : ∀ a₀, (scheme4 Φ vk P₂ ok₂).seedQ a₀ x = (schemeLeaf vk).seedQ a₀ x := fun a₀ => by
      simp only [Scheme.seedQ, henc]
    rw [hpre, hP1, hP2, hm]
    split
    · rw [hq0]
      refine congrArg (OProg.query _) (funext fun a₀ => ?_)
      rw [hseed a₀]
      refine congrArg (OProg.query _) (funext fun st => ?_)
      rw [runWBip_tag228]
      exact Scheme.runW_congr hAg (progLeaf x) hK 0 st [] [] body (by simp)
    · rfl

/-- On version 4 (`Pure-Leaf_16`), `ExBip (scheme4 ...) mode4` equals `ExBip (schemeLeaf vk) (fun _ => .tag228)`. -/
theorem ExBip4_leaf (Φ : Phases) (vk : Digest)
    (P₂ : List UInt8 → VerifierProgram Bool) (ok₂ : Digest → List UInt8 → Bool)
    {W' : Type} (ext : Digest → List UInt8 → List Ev → W') (c : Digest) (π : Proof) (L : Log)
    (hl : isLeaf π = true) :
    ExBip (scheme4 Φ vk P₂ ok₂) mode4 ext c π L =
      ExBip (schemeLeaf vk) (fun _ => .tag228) ext c π L := by
  rcases e : (scheme0L Φ vk).hdr π with _ | ⟨x, body⟩
  · exact (ExBip_none (scheme4 Φ vk P₂ ok₂) mode4 ext (π := π) e c L).trans
      (ExBip_none (schemeLeaf vk) (fun _ => .tag228) ext (π := π) e c L).symm
  · obtain ⟨hxb, hxl, K, hK, hAg⟩ := Cert.agreeLeaf4 Φ vk P₂ ok₂ π hl x body e
    rw [ExBip_some (scheme4 Φ vk P₂ ok₂) mode4 ext (π := π) (x := x) e,
      ExBip_some (schemeLeaf vk) (fun _ => .tag228) ext (π := π) (x := x) e]
    have hpre : (scheme4 Φ vk P₂ ok₂).preOk c x = (schemeLeaf vk).preOk c x := by
      have h1 : (scheme4 Φ vk P₂ ok₂).preOk c x =
          ((schemeLeaf vk).ok c x && decide (32 + x.length ≤ queryCap)) := by
        show ((if isBH x = true then _ else if isLeafH x = true then _ else _) &&
          decide (32 + x.length ≤ queryCap)) = _
        simp only [hxb, hxl, Bool.false_eq_true, ↓reduceIte]
      have h2 : ((schemeLeaf vk).ok c x && decide (32 + x.length ≤ queryCap)) =
          (schemeLeaf vk).preOk c x := rfl
      exact h1.trans h2
    have hP1 : (scheme4 Φ vk P₂ ok₂).P x = progLeaf x := by
      show (if isBH x = true then _ else if isLeafH x = true then _ else _) = _
      simp only [hxb, hxl, Bool.false_eq_true, ↓reduceIte]
    have hP2 : (schemeLeaf vk).P x = progLeaf x := rfl
    have hm : mode4 x = .tag228 := by simp [mode4, hxb]
    have henc : (scheme4 Φ vk P₂ ok₂).enc x = (schemeLeaf vk).enc x :=
      (rfl : (scheme4 Φ vk P₂ ok₂).enc x = x).trans (rfl : x = (schemeLeaf vk).enc x)
    have hq0 : (scheme4 Φ vk P₂ ok₂).q0 = (schemeLeaf vk).q0 :=
      (rfl : (scheme4 Φ vk P₂ ok₂).q0 = V.q06).trans (rfl : V.q06 = (schemeLeaf vk).q0)
    have hseed : ∀ a₀, (scheme4 Φ vk P₂ ok₂).seedQ a₀ x = (schemeLeaf vk).seedQ a₀ x := fun a₀ => by
      simp only [Scheme.seedQ, henc]
    rw [hpre, hP1, hP2, hm]
    split
    · rw [hq0]
      refine congrArg (Option.bind _) (funext fun e₀ => ?_)
      rw [hseed e₀.2]
      refine congrArg (Option.bind _) (funext fun e₁ => ?_)
      exact congrArg (fun m => Option.bind m _)
        (trunBip_agreeOn hAg .tag228 L (progLeaf x) hK e₁.2 [] [] body [] (by simp))
    · rfl

/-- On version 3, `VBip (scheme4 ...) mode4` equals Shape B's `VBip (schemeBU ...) (fun _ => .mchg)`. -/
theorem VBip4_on (Φ : Phases) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool)
    (ok₂ : Digest → List UInt8 → Bool)
    (hFB : ∀ x, isBH x = true → CommitsIn (fun ht w => Op.cap ht w ∈ opsOf (levsB P17B) (sched6B P17B)) (P₂ x))
    (c : Digest) (π : Proof) (hb : isB π = true) :
    VBip (scheme4 Φ vk P₂ ok₂) mode4 c π =
      VBip (schemeBU Φ vk P₂ ok₂) (fun _ => .mchg) c π := by
  rcases e : (scheme0L Φ vk).hdr π with _ | ⟨x, body⟩
  · exact (VBip_none (scheme4 Φ vk P₂ ok₂) mode4 (π := π) e c).trans
      (VBip_none (schemeBU Φ vk P₂ ok₂) (fun _ => .mchg) (π := π) e c).symm
  · obtain ⟨hxb, K, hK, hAg⟩ := Cert.agreeOn4 Φ vk P₂ ok₂ hFB π hb x body e
    rw [VBip_some (scheme4 Φ vk P₂ ok₂) mode4 (π := π) (x := x) e,
      VBip_some (schemeBU Φ vk P₂ ok₂) (fun _ => .mchg) (π := π) (x := x) e]
    have hpre : (scheme4 Φ vk P₂ ok₂).preOk c x = (schemeBU Φ vk P₂ ok₂).preOk c x := by
      have h1 : (scheme4 Φ vk P₂ ok₂).preOk c x = (ok₂ c x && decide (32 + x.length ≤ queryCap)) := by
        show ((if isBH x = true then _ else _) && decide (32 + x.length ≤ queryCap)) = _
        simp only [hxb, ↓reduceIte]
      have h2 : (ok₂ c x && decide (32 + x.length ≤ queryCap)) = (schemeBU Φ vk P₂ ok₂).preOk c x := rfl
      exact h1.trans h2
    have hP : (scheme4 Φ vk P₂ ok₂).P x = P₂ x := by
      show (if isBH x = true then _ else _) = _
      simp only [hxb, ↓reduceIte]
    have hm : mode4 x = .mchg := by simp [mode4, hxb]
    rw [hpre, hP, hm]
    split
    · refine congrArg (OProg.query _) (funext fun a₀ => congrArg (OProg.query _) (funext fun st => ?_))
      exact runWBip_agreeOn hAg .mchg _ hK 0 st [] [] body (by simp)
    · rfl

/-- On version 3, `ExBip (scheme4 ...) mode4` equals Shape B's `ExBip (schemeBU ...) (fun _ => .mchg)`. -/
theorem ExBip4_on (Φ : Phases) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool)
    (ok₂ : Digest → List UInt8 → Bool)
    (hFB : ∀ x, isBH x = true → CommitsIn (fun ht w => Op.cap ht w ∈ opsOf (levsB P17B) (sched6B P17B)) (P₂ x))
    {W' : Type} (ext : Digest → List UInt8 → List Ev → W') (c : Digest) (π : Proof) (L : Log)
    (hb : isB π = true) :
    ExBip (scheme4 Φ vk P₂ ok₂) mode4 ext c π L =
      ExBip (schemeBU Φ vk P₂ ok₂) (fun _ => .mchg) ext c π L := by
  rcases e : (scheme0L Φ vk).hdr π with _ | ⟨x, body⟩
  · exact (ExBip_none (scheme4 Φ vk P₂ ok₂) mode4 ext (π := π) e c L).trans
      (ExBip_none (schemeBU Φ vk P₂ ok₂) (fun _ => .mchg) ext (π := π) e c L).symm
  · obtain ⟨hxb, K, hK, hAg⟩ := Cert.agreeOn4 Φ vk P₂ ok₂ hFB π hb x body e
    rw [ExBip_some (scheme4 Φ vk P₂ ok₂) mode4 ext (π := π) (x := x) e,
      ExBip_some (schemeBU Φ vk P₂ ok₂) (fun _ => .mchg) ext (π := π) (x := x) e]
    have hpre : (scheme4 Φ vk P₂ ok₂).preOk c x = (schemeBU Φ vk P₂ ok₂).preOk c x := by
      have h1 : (scheme4 Φ vk P₂ ok₂).preOk c x = (ok₂ c x && decide (32 + x.length ≤ queryCap)) := by
        show ((if isBH x = true then _ else _) && decide (32 + x.length ≤ queryCap)) = _
        simp only [hxb, ↓reduceIte]
      have h2 : (ok₂ c x && decide (32 + x.length ≤ queryCap)) = (schemeBU Φ vk P₂ ok₂).preOk c x := rfl
      exact h1.trans h2
    have hP : (scheme4 Φ vk P₂ ok₂).P x = P₂ x := by
      show (if isBH x = true then _ else _) = _
      simp only [hxb, ↓reduceIte]
    have hm : mode4 x = .mchg := by simp [mode4, hxb]
    rw [hpre, hP, hm]
    split
    · congr 1; funext e₀; congr 1; funext e₁
      rw [trunBip_agreeOn hAg .mchg L _ hK e₁.2 [] [] body [] (by simp)]
      rfl
    · rfl

end Lvm6.BipBridge
namespace Lvm6.FocusWire
open RecursionFast Lvm Lvm.T Lvm6 Lvm6.V Lvm.FS
open Lvm6.XB (pzB)
open LeanVM.Parameters Lvm.FS Lvm.Replay Lvm6.Cert in
theorem combined_schemeBU_eq (Φ : Phases) (vk : Digest) (c : Digest) (π : Proof)
    (hb : (Lvm.u64At π 8 == 1) = true) :
    Lvm.Bip.VBip (schemeBU Φ vk Lvm6.Subfield32.Snd.P₂ (Lvm6.Subfield32.Snd.ok₂ vk)) (fun _ => .mchg) c π =
      Lvm.Bip.VBip (schemePM Cert.magicB (toVB P17B) vk Lvm6.Subfield32.Snd.P₂) (fun _ => .mchg) c π := by
  unfold Lvm.Bip.VBip
  have hhdr : (schemeBU Φ vk Lvm6.Subfield32.Snd.P₂ (Lvm6.Subfield32.Snd.ok₂ vk)).hdr π =
      (schemePM Cert.magicB (toVB P17B) vk Lvm6.Subfield32.Snd.P₂).hdr π := rfl
  rw [hhdr]
  rcases e : (schemePM Cert.magicB (toVB P17B) vk Lvm6.Subfield32.Snd.P₂).hdr π with _ | ⟨x, body⟩
  · rfl
  · dsimp only
    have hx : x = π.data.toList.take 824 := Lvm6.Cert.hdr6_some e
    have hb' : Lvm.u64At ⟨x.toArray⟩ 8 = Lvm.u64At π 8 := by rw [hx, Lvm6.Subfield32.Snd.u64At_take]
    have hok : Lvm6.Subfield32.Snd.ok₂ vk c x =
        hdrOkWithM Cert.magicB leafStmt nodeStmt (2 ^ P17B.logN) vk c ⟨x.toArray⟩ := by
      unfold Lvm6.Subfield32.Snd.ok₂
      rw [hb', hb, Bool.true_and]
    have hpre : (schemeBU Φ vk Lvm6.Subfield32.Snd.P₂ (Lvm6.Subfield32.Snd.ok₂ vk)).preOk c x =
        (schemePM Cert.magicB (toVB P17B) vk Lvm6.Subfield32.Snd.P₂).preOk c x := by
      show (Lvm6.Subfield32.Snd.ok₂ vk c x && decide (32 + (enc6 x).length ≤ queryCap)) =
        (hdrOkWithM Cert.magicB leafStmt nodeStmt (2 ^ P17B.logN) vk c ⟨x.toArray⟩ &&
          decide (32 + (enc6 x).length ≤ queryCap))
      rw [hok]
    rw [hpre]
    split
    · refine congrArg (OProg.query _) (funext fun a₀ => congrArg (OProg.query _) (funext fun st => ?_))
      refine Lvm.Bip.runWBip_congr (S := (schemeBU Φ vk Lvm6.Subfield32.Snd.P₂ (Lvm6.Subfield32.Snd.ok₂ vk)).atS x)
        (T := (schemePM Cert.magicB (toVB P17B) vk Lvm6.Subfield32.Snd.P₂).atS x)
        (funext fun n => Nat.max_eq_right (V.rwOf_pos (sched6B P17B) n)) rfl rfl rfl rfl rfl .mchg _ _ _ _ _ _
    · rfl
def rawOf (vk c : Digest) (π : Proof) (L : Log) : Option Proof := do
  let front ← expandFront π
  let out ← (verifyCompactWith (toVB focusShape) arithmetic vk c front
    (π.extract shortFrontBytes π.size)).runLog L
  let dec ← out
  pure dec.1

theorem focus_dispatch (Φ : Phases) (L : Log) (vk c : Digest) (π : Proof)
    (hacc : (verify vk c π).runLog L = some true) :
    isSizeBC π.size = true ∧
      ∃ front raw : Proof, expandFront π = some front ∧ rawOf vk c π L = some raw ∧
        isS raw = true ∧ Cert.isB raw = true ∧ raw.size = pzB ∧
        FrontMatches front raw ∧
        (Lvm.Bip.VBip (Cert.scheme4 Φ vk Subfield32.Snd.P₂ (Subfield32.Snd.ok₂ vk)) BipBridge.mode4 c raw).runLog L = some true := by
  unfold verify at hacc
  split at hacc
  · rename_i hfl
    split at hacc
    · rename_i hszπ
      cases hexp : expandFront π with
      | none => rw [hexp] at hacc; simp [OProg.runLog] at hacc
      | some front =>
        rw [hexp] at hacc
        dsimp only at hacc
        rw [Lvm6.CompactB.OProg.runLog_bind] at hacc
        obtain ⟨res, hver, hret⟩ := Option.bind_eq_some_iff.mp hacc
        simp only [OProg.runLog, Option.some.injEq] at hret
        cases res with
        | none => cases hret
        | some dec =>
          have h := verifyCompactWith_replays L
            arithmetic vk c front
            (π.extract shortFrontBytes π.size) dec (expandedFront_hdrWord1 hexp) hver
          refine ⟨hszπ, front, dec.1, rfl, by simp [rawOf,arithmetic,hexp,hver], h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩

          have hspec : (VS6MBip Cert.magicB (toVB P17B) (Subfield32.SpecB.FBspec iBdep tyCdep) vk c dec.1).runLog L = some true := by
            rw [← FocusPhi.arithmetic_eq hfl]; exact h.2.2.2.2.2
          rw [Lvm.Bip.VS6MBip_eq Cert.magicB (toVB P17B) vk (fun x acc => V.replay (Subfield32.Snd.P₂ x) acc.reverse) (Subfield32.SpecB.FBspec iBdep tyCdep) (fun _ _ => rfl)] at hspec
          rw [BipBridge.VBip4_on Φ vk _ _ (fun x _ => Cert.commitsIn_of_follows _ _ (Subfield32.Snd.followsP₂ x) fun _ _ h => h) c dec.1 h.2.1,combined_schemeBU_eq Φ vk c dec.1 h.2.2.2.2.1]
          exact Lvm.Bip.replay_refinesMBip Cert.magicB (toVB P17B) vk Subfield32.Snd.P₂ L c dec.1 hspec
    · simp [OProg.runLog] at hacc
  · simp [OProg.runLog] at hacc
#print axioms focus_dispatch
end Lvm6.FocusWire
