import SmallCapsExtract2Facts
import SmallCapsS2Fast
import SmallCapsS2Restore
import Lvm6RideFinal
import SmallCapsHeaderTape
import SmallCapsFrontWords
import LvmXSearch
import Lvm6VS1W

/-!
# M-c7g: the stage-2 extractor's input relation, the descent law's statement and the stage-2 submission

* `RawOf2 p raw`: the raw stage-2 proof (165,408 bytes) a tape proof stands for (`RawOf`'s copy: a 146,132-byte
  compact proof expanded by `expandFrontW2`, filled (`Filled2`) and restored (`SmallCapsS2.Restored`), or a
  268,352-byte fallback proof whose first `rawBytes2` bytes are the raw proof); `RawOf2.header` (the 15 header words
  agree), `RawOf2.size`, `RawOf2.size_ge`.
* `LayeredEdenLaw2`: the descent's correctness at stage 2 (`LayeredEdenLaw`'s copy over `PhasesR`,
  `schemeOfT (fun _ ↦ vS2) (prog6R Φ)`, `RawOf2`, the stage-2 checkpoint and `layeredIR2`).
* `expanded_accepts2`: an accepting run of `fastVerifier2` gives `RawOf2`, the stage-2 `VSasmRT` run and the
  checkpoint (from `runSmallCaps2F_log`).
* `extractLayered2`, `canonicalSubmission2`, **`submissionLayered2`** (the stage-2 submission), `submissionLayered2_eq`.
-/

set_option autoImplicit false
set_option maxRecDepth 25000

namespace Multiproof.SmallCapsX2

open RecursionFast Lvm Lvm.X Lvm.T Lvm.FS Lvm6 Lvm6.X Lvm6.Cert Lvm6.V
open LeanVM.Protocol.Compile (Ev VerifierProgram)
open Multiproof.SmallCaps
open Multiproof.SmallCaps2 (vS2 packedBytes2 minPackedBytes2 isCompactSize2 expandFrontW2 expandFront2
  expandFrontW2_eq Filled2 frontSlots2 frontSlots2_length codedValues2 ckOf2 ckChain2 msg2)
open Multiproof.SmallCapsS2 (fastVerifier2 fastVerifier2_on layeredVS2 layeredVS2_eq runSmallCaps2F
  runSmallCaps2F_log fsQS2)

/-! ## The header words of a stage-2 compact proof -/

theorem header_slots2 : (frontSlots2.take 15).zipIdx.all
    (fun (f,j) => decide (f = (8*j,8))) = true := by decide +kernel

theorem frontSlots2_kind : frontSlots2.all
    (fun f => decide ((f.2 = 8 ∧ f.1 + 8 ≤ 55080) ∨ f.2 = 0 ∨ f.2 = 9)) = true := by
  rw [Multiproof.SmallCaps2.frontSlots2_eq]; decide +kernel

theorem frontPiece_size2 (p : Proof) (vals : List Word) (hs : isCompactSize2 p.size) {f : Nat × Nat}
    (kind : (f.2 = 8 ∧ f.1 + 8 ≤ 55080) ∨ f.2 = 0 ∨ f.2 = 9) :
    (frontPiece p vals f).size = 8 := by
  unfold frontPiece
  rcases kind with ⟨w, fit⟩ | w | w
  · rw [if_neg (by omega), if_neg (by omega)]
    have hmin : 76424 ≤ p.size := hs.1
    exact inflateWord_length p f (by omega) (by omega)
  · rw [if_pos w]
    change (wordBytes _).toArray.size = 8
    simp [wordBytes_length]
  · rw [if_neg (by omega), if_pos w]
    rfl

theorem compactHeaderWord2 (c : Digest) (p front0 front raw : Proof) (L : Log) (hs : isCompactSize2 p.size)
    (expanded : expandFrontW2 p = some front0) (filled : Filled2 front0 front)
    {op : List ByteArray} (restored : SmallCapsS2.Restored front raw op)
    {j : Nat} (hj : j < 15) :
    (extractorInput c p L).toArray.getD (5+j) 0 =
      (extractorInput c raw L).toArray.getD (5+j) 0 := by
  rw [expandFrontW2_eq] at expanded
  have f0 : front0 = Multiproof.SmallCaps.concat (frontSlots2.map (frontPiece p (codedValues2 p))) := by
    unfold expandFront2 at expanded
    rw [if_neg (fun h => h hs)] at expanded
    rw [← assemble_eq]
    exact (Option.some.inj expanded).symm
  have ix : j < frontSlots2.length := by rw [frontSlots2_length.1]; change j < 7776; omega
  have each : ∀ f ∈ frontSlots2, (frontPiece p (codedValues2 p) f).size = 8 := fun f hf =>
    frontPiece_size2 p _ hs (of_decide_eq_true (List.all_eq_true.mp frontSlots2_kind f hf))
  have e0 := extractPieces (frontPiece p (codedValues2 p)) frontSlots2 ix each
  have hK : (frontSlots2.take 15)[j]? = some frontSlots2[j] := by
    rw [List.getElem?_take, if_pos hj]
    exact List.getElem?_eq_getElem ix
  have slot : frontSlots2[j] = (8*j, 8) := of_decide_eq_true (List.all_eq_true.mp header_slots2 (frontSlots2[j], j)
    (List.mem_zipIdx_iff_getElem?.mpr hK))
  have rawEq : raw.extract (8*j) (8*j+8) = frontPiece p (codedValues2 p) (8*j, 8) := by
    have hit := SmallCapsS2.field_restored_at restored (i := 0) (start := 0) (stop := 52656) (dest := 0)
      (off := 8*j) (len := 8) (by decide) (by omega) (by omega)
    rw [show 0 + 8*j - 0 = 8*j by omega, filled.2.1 _ _ (by change _ ≤ 2048; omega), f0, e0, slot] at hit
    exact hit
  have hp : 8*j+8 ≤ p.size := by have hmin : 76424 ≤ p.size := hs.1; omega
  have hraw : 8*j+8 ≤ raw.size := by rw [SmallCapsS2.restored_size restored]; change _ ≤ 165408; omega
  have e (b : Proof) (bound : 8*j+8 ≤ b.size) :
      (extractorInput c b L).toArray.getD (5+j) 0 =
        toWord (ofLE (b.extract (8*j) (8*j+8)).data.toList) := by
    rw [getD_toArray,tape_getD_proof c b L (by omega),← List.getD_eq_getElem _ 0,alignedWord b bound]
  rw [e p hp,e raw hraw,rawEq]
  simp [frontPiece, inflateWord]

theorem fallbackHeaderWord2 (c : Digest) (p : Proof) (L : Log) (hs : p.size = answerFallbackBytes2)
    {j : Nat} (hj : j < 15) :
    (extractorInput c p L).toArray.getD (5+j) 0 =
      (extractorInput c (p.extract 0 rawBytes2) L).toArray.getD (5+j) 0 := by
  have len : 8*j+8 ≤ rawBytes2 := by change _ ≤ 165408; omega
  have ht : (p.extract 0 rawBytes2).size = rawBytes2 := by rw [ByteArray.size_extract,hs]; decide
  have e (b : Proof) (bound : 8*j+8 ≤ b.size) :
      (extractorInput c b L).toArray.getD (5+j) 0 =
        toWord (ofLE (b.extract (8*j) (8*j+8)).data.toList) := by
    rw [getD_toArray,tape_getD_proof c b L (by omega),← List.getD_eq_getElem _ 0,alignedWord b bound]
  rw [e p (by rw [hs]; exact len.trans (by decide)),e _ (ht.symm ▸ len),ByteArray.extract_extract]
  simp only [Nat.zero_add,Nat.min_eq_left len]

/-! ## The raw proof a stage-2 tape proof stands for -/

/-- `RawOf`'s copy at stage 2. -/
inductive RawOf2 (p : Proof) : Proof → Prop
  | compact {raw front0 front : Proof} {opened : List ByteArray}
      (size : isCompactSize2 p.size) (expanded : expandFrontW2 p = some front0)
      (filled : Filled2 front0 front)
      (restored : SmallCapsS2.Restored front raw opened) : RawOf2 p raw
  | fallback (size : p.size = answerFallbackBytes2) : RawOf2 p (p.extract 0 rawBytes2)

theorem RawOf2.size {p raw : Proof} (h : RawOf2 p raw) : raw.size = 165408 := by
  cases h with
  | compact _ _ _ h => exact SmallCapsS2.restored_size h
  | fallback size => rw [ByteArray.size_extract,size]; decide

theorem RawOf2.packed_or_fallback {p raw : Proof} (h : RawOf2 p raw) :
    isCompactSize2 p.size ∨ p.size = answerFallbackBytes2 := by
  cases h with
  | compact h _ _ _ => exact Or.inl h
  | fallback h => exact Or.inr h

theorem RawOf2.size_ge {p raw : Proof} (h : RawOf2 p raw) : 120 ≤ p.size := by
  rcases h.packed_or_fallback with a|a
  · have hmin : 76424 ≤ p.size := a.1
    omega
  · rw [a]; decide

theorem RawOf2.header {p raw : Proof} (h : RawOf2 p raw) (c : Digest) (L : Log) {j : Nat} (hj : j < 15) :
    (extractorInput c p L).toArray.getD (5+j) 0 =
      (extractorInput c raw L).toArray.getD (5+j) 0 := by
  cases h with
  | compact size expanded filled restored =>
    exact compactHeaderWord2 c p _ _ _ L size expanded filled restored hj
  | fallback size => exact fallbackHeaderWord2 c p L size hj

/-! ## The descent's correctness at stage 2 (the statement) -/

/-- **The stage-2 descent law** (`LayeredEdenLaw`'s copy): on an accepted stage-2 transcript whose replayed history
satisfies `G6`, the layered extractor program (`layeredIR2`) outputs the witness of the pinned candidate. -/
def LayeredEdenLaw2 : Prop :=
  ∀ {Φ : PhasesR} (hPF : PhasesFollowR Φ P17 (opsOf P17.levs K.RideP.rideItems))
    (hw : Φ.whir = whirAt Whir.whirP)
    {SGood TGood : Hdr → Stack → Prop} {vk c : Digest} {π raw : Proof} {L : Log}
    {x : List UInt8} {h : List Ev}
    (ex : (schemeOfT (fun _ ↦ vS2) (prog6R Φ) P17 vk).Ex (fun _ x h => (x,h)) c raw L = some (x,h))
    (input : RawOf2 π raw)
    (ck : isCompactSize2 π.size → fmAns (fsQS2 msg2 raw) zeroDL L ckChain2 = some (ckOf2 π))
    (is : isS π = true) (dom : W.InDomW c π L)
    (noBad : ¬ Lvm.FS.Bad L) (good : G6 SGood TGood x h),
    Eden mem6 mpwX (layeredIR2 descentBody) c π L = some (layeredWitness (Whir.I6 P17) c x h)

/-! ## The stage-2 decision depends only on the bytes it reads -/

private theorem map_slice_eq2 {α : Type} (g : List UInt8 → α) {π₁ π₂ : ByteArray} {lb : Nat} :
    ∀ {os₁ os₂ : List Nat},
      List.Forall₂ (fun o₁ o₂ => π₁.extract o₁ (o₁ + lb) = π₂.extract o₂ (o₂ + lb)) os₁ os₂ →
      os₁.map (fun o => g (((Lvm.Replay.bl π₁).drop o).take lb)) =
      os₂.map (fun o => g (((Lvm.Replay.bl π₂).drop o).take lb))
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons ho hr => by
    have hb := congrArg Lvm.Replay.bl ho
    rw [Lvm.Replay.bl_extract, Lvm.Replay.bl_extract, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left] at hb
    rw [List.map_cons, List.map_cons, hb, map_slice_eq2 g hr]

private theorem forall₂_map_eq2 {α β γ : Type} {R : α → β → Prop} {f₁ : α → γ} {f₂ : β → γ}
    (hR : ∀ a b, R a b → f₁ a = f₂ b) :
    ∀ {l₁ l₂}, List.Forall₂ R l₁ l₂ → l₁.map f₁ = l₂.map f₂
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons h hr => congrArg₂ List.cons (hR _ _ h) (forall₂_map_eq2 hR hr)

private theorem nv_val_eq2 {π₁ π₂ : ByteArray} {e₁ e₂ : NV}
    (h : match e₁, e₂ with
      | .rd o₁ w₁, .rd o₂ w₂ => w₁ = w₂ ∧ π₁.extract o₁ (o₁ + w₁) = π₂.extract o₂ (o₂ + w₂)
      | .draw a₁, .draw a₂ => a₁ = a₂
      | .cap ht₁ w₁, .cap ht₂ w₂ => ht₁ = ht₂ ∧ w₁ = w₂
      | .rows i₁ ps₁ wd₁ oc₁ lb₁ os₁, .rows i₂ ps₂ wd₂ oc₂ lb₂ os₂ =>
        i₁ = i₂ ∧ ps₁ = ps₂ ∧ wd₁ = wd₂ ∧ oc₁ = oc₂ ∧ lb₁ = lb₂ ∧
        List.Forall₂ (fun o₁ o₂ => π₁.extract o₁ (o₁ + lb₁) = π₂.extract o₂ (o₂ + lb₂)) os₁ os₂
      | _, _ => False) :
    NV.val π₁ e₁ = NV.val π₂ e₂ := by
  cases e₁ <;> cases e₂ <;> try exact False.elim h
  · obtain ⟨rfl, hex⟩ := h
    have hb := congrArg Lvm.Replay.bl hex
    rw [Lvm.Replay.bl_extract, Lvm.Replay.bl_extract, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left] at hb
    change Val.e _ = Val.e _
    rw [hb]
  · subst h; rfl
  · obtain ⟨rfl, rfl⟩ := h; rfl
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, hos⟩ := h
    exact congrArg (Val.rows _ _) (map_slice_eq2 (Lvm.FS.padRowOf Lvm.FS.kOfBytes _ _) hos)

theorem F6RT_valExt (tv : Shape → V.VShape) (Φ : PhasesR) (sh : Shape) (vk : Digest) :
    SmallCapsS2.ValExt (V.hdrLen (tv sh)) (F6RT tv Φ sh vk) := by
  intro π₁ π₂ acc₁ acc₂ ⟨hhdr, hacc⟩
  have h1 : (Lvm.Replay.bl π₁).take (V.hdrLen (tv sh)) = (Lvm.Replay.bl π₂).take (V.hdrLen (tv sh)) := by
    have := congrArg Lvm.Replay.bl hhdr
    simpa [Lvm.Replay.bl_extract] using this
  have h2 : acc₁.map (NV.val π₁) = acc₂.map (NV.val π₂) :=
    forall₂_map_eq2 (fun _ _ he => nv_val_eq2 he) hacc
  exact congrArg₂ (fun x y => V.replay (prog6R Φ sh vk x) y.reverse) h1 h2

/-! ## What an accepting run of the deployed stage-2 verifier gives -/

theorem expanded_accepts2 (guard : guard6 = true) {vk c : Digest} {π : Proof} {L : Log}
    (pass : (fastVerifier2 vk c π).runLog L = some true) :
    ∃ raw, RawOf2 π raw ∧
      (VSasmRT (fun _ ↦ vS2) (K.RideP.phasesRW (inst6 base6 guard)) P17 vk c raw).runLog L = some true ∧
      (isCompactSize2 π.size → fmAns (fsQS2 msg2 raw) zeroDL L ckChain2 = some (ckOf2 π)) := by
  rw [fastVerifier2_on guard, layeredVS2_eq] at pass
  obtain ⟨raw, accepted, short, long⟩ :=
    runSmallCaps2F_log _ (F6RT_valExt (fun _ ↦ vS2) _ P17 vk) vk c π L pass
  by_cases size : isCompactSize2 π.size
  · obtain ⟨front0, front, op, expanded, filled, restored, chain⟩ := short size
    exact ⟨raw, .compact size expanded filled restored, accepted, fun _ => chain⟩
  · obtain ⟨h, eq⟩ := long size
    subst raw
    exact ⟨_, .fallback h, accepted, fun hs => absurd hs size⟩

/-! ## Header facts of the stage-2 scheme -/

theorem Ex_hdr2 {prog : Shape → Digest → List UInt8 → VerifierProgram Bool} {vk : Digest}
    {c : Digest} {π : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hE : (schemeOfT (fun _ ↦ vS2) prog P17 vk).Ex (fun _ x h => (x, h)) c π L = some (x, h)) :
    x = π.data.toList.take (V.hdrLen vS2) ∧ V.hdrLen vS2 ≤ π.size := by
  unfold Scheme.Ex at hE
  have hh : (schemeOfT (fun _ ↦ vS2) prog P17 vk).hdr π = V.hdr6 vS2 π := rfl
  rw [hh] at hE
  by_cases hs : V.hdrLen vS2 ≤ π.size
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

theorem accepted_ex2 {S : Scheme} {c : Digest} {π : Proof} {L : Log} {x : S.Stmt} {h : List Ev}
    (hE : S.Ex (fun _ x h => (x, h)) c π L = some (x, h)) : S.ok c x = true := by
  unfold Scheme.Ex at hE
  rcases hh : S.hdr π with _ | ⟨x', body⟩
  · rw [hh] at hE
    cases hE
  · rw [hh] at hE
    dsimp only at hE
    by_cases hp : S.preOk c x' = true
    · rw [if_pos hp] at hE
      obtain ⟨e₀, -, hE⟩ := Option.bind_eq_some_iff.mp hE
      obtain ⟨e₁, -, hE⟩ := Option.bind_eq_some_iff.mp hE
      obtain ⟨r, -, hr⟩ := Option.bind_eq_some_iff.mp hE
      split_ifs at hr
      simp only [Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, -⟩ := hr
      simp only [Scheme.preOk, Bool.and_eq_true] at hp
      exact hp.1
    · rw [if_neg hp] at hE
      cases hE

theorem replay_header_key2 {prog : Shape → Digest → List UInt8 → VerifierProgram Bool}
    {vk c : Digest} {π : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (ex : (schemeOfT (fun _ ↦ vS2) prog P17 vk).Ex (fun _ x h => (x,h)) c π L = some (x,h))
    (ok : (schemeOfT (fun _ ↦ vS2) prog P17 vk).ok c x = true) :
    digestAt π 88 = vk := by
  obtain ⟨rfl,hH⟩ := Ex_hdr2 ex
  have k := (hdrView_ok vk c _ ok).2.2
  change rdD (π.data.toList.take (hdrLen P17)) 88 = vk at k
  rw [rdD_eq] at k
  convert k using 1
  apply Vector.ext
  intro i hi
  have wide : 824 ≤ π.data.size := hH
  have hdrSize : hdrLen P17 = 824 := rfl
  have inRaw : 88+i < π.data.size := by omega
  have inHdr : 88+i < (π.data.toList.take (hdrLen P17)).toArray.size := by
    rw [List.size_toArray,List.length_take,Array.length_toList,hdrSize]
    omega
  simp only [digestAt,Vector.getElem_ofFn,ByteArray.get!]
  rw [getElem!_pos π.data (88+i) inRaw,getElem!_pos (π.data.toList.take (hdrLen P17)).toArray (88+i) inHdr]
  simp only [List.getElem_toArray,List.getElem_take,Array.getElem_toList]

/-! ## The stage-2 submission -/

/-- `extractLayered`'s copy: the stage-2 program on the machine contract's domain, the relation search outside it. -/
def extractLayered2 (c : Digest) (p : Proof) (L : Log) : Option Wit :=
  if isS p = true then
    if W.InDomW c p L then Eden mem6 mpwX (layeredIR2 descentBody) c p L
    else search (accV fastVerifier2) (digestAt p 88) c
  else WitnessSending.decode p

def canonicalSubmission2 : Submission := submissionOf fastVerifier2 extractLayered2 (layeredExt2 descentBody)

/-- **The stage-2 submission** (to become `Solution.submission` in the merge). -/
def submissionLayered2 : Submission :=
  {canonicalSubmission2 with V := Lvm6.VTw.VwithS fastVerifier2}

theorem submissionLayered2_eq : submissionLayered2 = canonicalSubmission2 := by
  unfold submissionLayered2 canonicalSubmission2
  rw [Lvm6.VTw.VwithS_eq,Lvm6.VTw.VwithT_eq]
  rfl

end Multiproof.SmallCapsX2

#print axioms Multiproof.SmallCapsX2.RawOf2.header
#print axioms Multiproof.SmallCapsX2.expanded_accepts2
#print axioms Multiproof.SmallCapsX2.replay_header_key2
#print axioms Multiproof.SmallCapsX2.submissionLayered2_eq
