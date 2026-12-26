import SparsePack006
import SparsePack000

namespace Packed674.FiatShamir
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
open Lvm6.Inner4Ary.Whir4Ext
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner
open LeanVM.Protocol.EndToEnd.Front
open Lvm.FS Lvm.E2V
open Lvm.Replay hiding bl
open Lvm6.TwoLevel hiding wGlueE2_2L den_wGlueE2_2L hglue_E2_2L
open Lvm6.Whir hiding εW
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Rel Lvm6.Inner4Ary.Phases
open Lvm6.Inner4Ary.SpD8 Lvm6.Inner4Ary.Ty2
open Polynomial Finset
open scoped NNReal ENNReal

abbrev Pair := Hdr4 × Hdr4

def seedPair (hdr : ByteArray) : Pair :=
  let h : Unified.Header := ⟨Unified.readDigestAt hdr 8, Unified.readDigestAt hdr 40,
    Unified.readDigestAt hdr 72, hdr⟩
  (Unified.nodeHeader h, Unified.treeHeader h)

noncomputable def argument (_b : ℕ) (x : Pair) := Unified.program x.1 x.2

noncomputable def argumentSpec (hSL : StaticOkLeaf4) (hSP : StaticOkPure4) (b : ℕ) (x : Pair) :
    Spec (argument b x) (fun h => h = [])
      (fun ok h => ok = true → Unified.recovered x.1 x.2 h ∧ Unified.descentEvidence h) ε4 0 0 :=
  Unified.program_spec hSL hSP x.1 x.2

theorem no_grind (b : ℕ) (x : Pair) {h : List Ev}
    (hr : (argument b x).Reachable h) : grindBits h = 0 :=
  Lvm6.Whir.reach_noGrind_zero (Unified.program_noGrind x.1 x.2) [] h
    (VerifierProgram.reach_nil_iff.2 hr)

private theorem bl_len (b : ByteArray) : (Lvm.Replay.bl b).length = b.size := rfl

def rdWidths4 (_b : ℕ) : List ℕ := Unified.schedule.flatMap rdWidths4Item

theorem rdWidths4_pos (b n : ℕ) : 0 < (rdWidths4 b).getD n 16 := by
  rw [List.getD_eq_getElem?_getD]
  cases h : (rdWidths4 b)[n]? with
  | none => decide
  | some w =>
    have hmem : w ∈ rdWidths4 b := List.mem_of_getElem? h
    simp only [rdWidths4, List.mem_flatMap] at hmem
    obtain ⟨it, _, hw⟩ := hmem
    exact rdWidths4Item_pos it w hw

inductive Reads4 (b : ℕ) : VerifierProgram Bool → List Ev → Bytes → VerifierProgram Bool → List Ev → Prop where
  | nil {p : VerifierProgram Bool} {h : List Ev} : Reads4 b p h [] p h
  | step {k : E → VerifierProgram Bool} {h : List Ev} {msg : Bytes} {p' : VerifierProgram Bool} {h' : List Ev} :
      (rdWidths4 b).getD (nReads4 h) 16 ≤ msg.length →
      Reads4 b (k (eOfBytes (msg.take ((rdWidths4 b).getD (nReads4 h) 16))))
        (h ++ [Ev.read (eOfBytes (msg.take ((rdWidths4 b).getD (nReads4 h) 16)))])
        (msg.drop ((rdWidths4 b).getD (nReads4 h) 16)) p' h' →
      Reads4 b (.read k) h msg p' h'

private theorem reads4_nil_inv {b : ℕ} {p p' : VerifierProgram Bool} {h h' : List Ev}
    (hr : Reads4 b p h [] p' h') : p' = p ∧ h' = h := by
  cases hr with
  | nil => exact ⟨rfl, rfl⟩
  | step hle _ => have hpos := rdWidths4_pos b (nReads4 h); simp only [List.length_nil] at hle; omega

private theorem reads4_not_commit {b ht wd : ℕ} {k : VerifierProgram Bool} {h h' : List Ev} {msg : Bytes}
    {ks : E → VerifierProgram Bool} (hr : Reads4 b (.commit ht wd k) h msg (.sample ks) h') : False := by
  generalize hp : VerifierProgram.commit ht wd k = p at hr
  generalize hq : VerifierProgram.sample ks = q at hr
  cases hr with
  | nil => rw [← hp] at hq; cases hq
  | step => cases hp

theorem reads4_det {b : ℕ} {p : VerifierProgram Bool} {h : List Ev} {msg : Bytes}
    {p₁ p₂ : VerifierProgram Bool} {h₁ h₂ : List Ev}
    (r1 : Reads4 b p h msg p₁ h₁) (r2 : Reads4 b p h msg p₂ h₂) : p₁ = p₂ ∧ h₁ = h₂ := by
  induction r1 with
  | nil => exact (reads4_nil_inv r2).imp Eq.symm Eq.symm
  | @step k h0 msg0 p' h' hle _ ih =>
    have hpos := rdWidths4_pos b (nReads4 h0)
    cases r2 with
    | nil => simp only [List.length_nil] at hle; omega
    | step _ r2' => exact ih r2'

theorem reads4_inv {b : ℕ} {P : VerifierProgram Bool} {p p' : VerifierProgram Bool} {h h' : List Ev} {msg : Bytes}
    (hinv : P.Reachable h ∧ P.after h = some p) (hr : Reads4 b p h msg p' h') :
    (P.Reachable h' ∧ P.after h' = some p') ∧ (msg ≠ [] → Boundary h' ∧ ∃ k, p = .read k) := by
  induction hr with
  | nil => exact ⟨hinv, fun hne => absurd rfl hne⟩
  | @step k h0 msg0 p1 h1 hle hr' ih =>
    have ha' := Lvm.FS.Scheme.after_snoc hinv.2 (Ev.read (eOfBytes (msg0.take ((rdWidths4 b).getD (nReads4 h0) 16))))
    simp only [VerifierProgram.after] at ha'
    have hinv' : P.Reachable (h0 ++ [Ev.read (eOfBytes (msg0.take ((rdWidths4 b).getD (nReads4 h0) 16)))]) ∧
        P.after (h0 ++ [Ev.read (eOfBytes (msg0.take ((rdWidths4 b).getD (nReads4 h0) 16)))]) =
          some (k (eOfBytes (msg0.take ((rdWidths4 b).getD (nReads4 h0) 16)))) :=
      ⟨VerifierProgram.Reachable.read _ hinv.1 hinv.2, ha'⟩
    obtain ⟨hinv1, hbd1⟩ := ih hinv'
    refine ⟨hinv1, fun _ => ⟨?_, ⟨k, rfl⟩⟩⟩
    by_cases hd : msg0.drop ((rdWidths4 b).getD (nReads4 h0) 16) = []
    · rw [hd] at hr'
      obtain ⟨_, rfl⟩ := reads4_nil_inv hr'
      exact Lvm.FS.Scheme.boundary_snoc_read _ _
    · exact (hbd1 hd).1

theorem reads4_preserves_D {b : ℕ} {P : VerifierProgram Bool} {Post : Bool → List Ev → Prop}
    {εmax L T : ℝ≥0∞} (S : Spec P (fun h => h = []) Post εmax L T)
    {p p' : VerifierProgram Bool} {h h' : List Ev} {msg : Bytes}
    (hinv : P.Reachable h ∧ P.after h = some p) (hr : Reads4 b p h msg p' h') (hD : S.D [] h) :
    S.D [] h' := by
  induction hr with
  | nil => exact hD
  | @step k h0 msg0 p1 h1 _ _ ih =>
    have hD1 := S.read (eOfBytes (msg0.take ((rdWidths4 b).getD (nReads4 h0) 16)))
      (VerifierProgram.reach_nil_iff.2 hinv.1) hinv.2 hD
    have ha' := Lvm.FS.Scheme.after_snoc hinv.2 (Ev.read (eOfBytes (msg0.take ((rdWidths4 b).getD (nReads4 h0) 16))))
    simp only [VerifierProgram.after] at ha'
    exact ih ⟨VerifierProgram.Reachable.read _ hinv.1 hinv.2, ha'⟩ hD1

/-- Nodes in the 4-ary `lv = 6` FS transcript forest: either an active program state `.prog`
or an in-progress 4-chunk cap absorption `.cap` (`c ∈ {1, 2, 3}`). -/
inductive NI4 where
  | prog (b : ℕ) (x : Pair) (s : PS4)
  | cap (b : ℕ) (x : Pair) (h₀ : List Ev) (ht wd : ℕ) (k : VerifierProgram Bool) (c : ℕ) (accBytes : ByteArray)

def ValidSeedHdr4 (hdr : ByteArray) (b : ℕ) (x : Pair) : Prop :=
  hdr.data.getD 7 0 = 50 ∧ hdr.size = Unified.headerBytes ∧ b = 0 ∧ x = seedPair hdr

inductive IsNode4 (L : Log) : ℕ → NI4 → Prop where
  | seed {j i0 : ℕ} {a₀ st₀ : Digest} {hdr : ByteArray} {b : ℕ} {x : Pair} :
      i0 < j →
      L[i0]? = some (⟨q0Inner4.toArray⟩, a₀) →
      L[j]? = some (Lvm.digestBytes a₀ ++ hdr, st₀) →
      (Lvm.digestBytes a₀ ++ hdr).size ≤ queryCap →
      ValidSeedHdr4 hdr b x →
      IsNode4 L j (.prog b x ⟨argument b x, [], []⟩)
  | capStart {i j : ℕ} {b : ℕ} {x : Pair} {s₀ : PS4} {h₀ : List Ev} {ht wd : ℕ} {k : VerifierProgram Bool}
      {qi chunk : ByteArray} {ai a : Digest} :
      IsNode4 L i (.prog b x s₀) → i < j →
      L[i]? = some (qi, ai) →
      L[j]? = some (Lvm.digestBytes ai ++ chunk, a) →
      chunk.size = 32 * capChunkRoots4 →
      OpensTo4 s₀ h₀ (.commit ht wd k) →
      IsNode4 L j (.cap b x h₀ ht wd k 1 chunk)
  | capStep {i j : ℕ} {b : ℕ} {x : Pair} {h₀ : List Ev} {ht wd : ℕ} {k : VerifierProgram Bool}
      {c : ℕ} {accBytes qi chunk : ByteArray} {ai a : Digest} :
      IsNode4 L i (.cap b x h₀ ht wd k c accBytes) → i < j → c < 3 →
      L[i]? = some (qi, ai) →
      L[j]? = some (Lvm.digestBytes ai ++ chunk, a) →
      chunk.size = 32 * capChunkRoots4 →
      IsNode4 L j (.cap b x h₀ ht wd k (c + 1) (accBytes ++ chunk))
  | capFin {i j : ℕ} {b : ℕ} {x : Pair} {h₀ : List Ev} {ht wd : ℕ} {k : VerifierProgram Bool}
      {accBytes qi chunk : ByteArray} {ai a : Digest} :
      IsNode4 L i (.cap b x h₀ ht wd k 3 accBytes) → i < j →
      L[i]? = some (qi, ai) →
      L[j]? = some (Lvm.digestBytes ai ++ chunk, a) →
      chunk.size = 32 * capChunkRoots4 →
      IsNode4 L j (.prog b x ⟨k,
        h₀ ++ [Ev.commit ht wd (word4Of (L.take j) (accBytes ++ chunk) ht (8 * wd))],
        h₀ ++ [Ev.commit ht wd (word4Of (L.take j) (accBytes ++ chunk) ht (8 * wd))]⟩)
  | child {i j : ℕ} {b : ℕ} {x : Pair} {s₀ : PS4} {h₀ h₁ : List Ev} {p₀ : VerifierProgram Bool}
      {k : E → VerifierProgram Bool} {qi msg : ByteArray} {ai a : Digest} :
      IsNode4 L i (.prog b x s₀) → i < j →
      L[i]? = some (qi, ai) →
      L[j]? = some (Lvm.digestBytes ai ++ msg, a) →
      (Lvm.digestBytes ai ++ msg).size ≤ queryCap →
      OpensTo4 s₀ h₀ p₀ →
      Reads4 b p₀ h₀ (Lvm.Replay.bl msg) (.sample k) h₁ →
      IsNode4 L j (.prog b x ⟨k (chalOf a), h₁ ++ [Ev.sample (chalOf a)], if msg.size = 0 then s₀.hb else h₁⟩)

private theorem digestBytes_append_inj {d₁ d₂ : Digest} {m₁ m₂ : ByteArray}
    (h : Lvm.digestBytes d₁ ++ m₁ = Lvm.digestBytes d₂ ++ m₂) : d₁ = d₂ ∧ m₁ = m₂ := by
  have hdata := congrArg ByteArray.data h
  simp only [ByteArray.data_append] at hdata
  have h1 : (Lvm.digestBytes d₁).data = (Lvm.digestBytes d₂).data := by
    have hs1 : (Lvm.digestBytes d₁).data.size = 32 := d₁.size_toArray
    have hs2 : (Lvm.digestBytes d₂).data.size = 32 := d₂.size_toArray
    apply Array.ext (by omega)
    intro k hk1 hk2
    have hget := congrArg (fun a : Array UInt8 => a[k]?) hdata
    rw [Array.getElem?_append_left hk1, Array.getElem?_append_left hk2] at hget
    simpa [Array.getElem?_eq_getElem hk1, Array.getElem?_eq_getElem hk2] using hget
  have hd : d₁ = d₂ := by
    apply Vector.ext; intro k hk
    have := congrArg (fun a : Array UInt8 => a[k]?) h1
    simpa [Lvm.digestBytes, Array.getElem?_eq_getElem, hk] using this
  subst hd
  have hm : m₁.data = m₂.data := by
    have hsz : m₁.data.size = m₂.data.size := by
      have := congrArg Array.size hdata
      simp only [Array.size_append] at this; omega
    apply Array.ext hsz
    intro k hk1 hk2
    have hget := congrArg (fun a : Array UInt8 => a[(Lvm.digestBytes d₁).data.size + k]?) hdata
    rw [Array.getElem?_append_right (Nat.le_add_right _ _),
        Array.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left] at hget
    simpa [Array.getElem?_eq_getElem hk1, Array.getElem?_eq_getElem hk2] using hget
  exact ⟨rfl, ByteArray.ext hm⟩

theorem isNode4_query_ge32 {L : Log} {j : ℕ} {I : NI4} (h : IsNode4 L j I) :
    ∃ q a, L[j]? = some (q, a) ∧ 32 ≤ q.size := by
  have hsz32 : ∀ d : Digest, (Lvm.digestBytes d).size = 32 := fun d => d.size_toArray
  cases h with
  | seed _ _ hj _ _ | capStart _ _ _ hj _ _ | capStep _ _ _ _ hj _ | capFin _ _ _ hj _ | child _ _ _ hj _ _ _ =>
    refine ⟨_, _, hj, ?_⟩
    rw [ByteArray.size_append, hsz32]
    omega

private theorem rdWidths4_even (b k : ℕ) : (rdWidths4 b).getD k 16 % 2 = 0 := by
  have hItem : ∀ it : Item4, ∀ w ∈ rdWidths4Item it, w % 2 = 0 := fun it w hw => by
    cases it <;> simp [rdWidths4Item] at hw
    · exact hw.2 ▸ rfl
    · exact hw.2 ▸ rfl
    · exact hw ▸ rfl
    · exact hw ▸ rfl
  have hAll : ∀ l : List Item4, ∀ w ∈ l.flatMap rdWidths4Item, w % 2 = 0 := fun l w hw => by
    obtain ⟨it, _, hw'⟩ := List.mem_flatMap.mp hw
    exact hItem it w hw'
  cases hget : (rdWidths4 b)[k]? with
  | none => simp [List.getD_eq_getElem?_getD, hget]
  | some w =>
    simp only [List.getD_eq_getElem?_getD, hget, Option.getD_some]
    exact hAll Unified.schedule w (List.mem_of_getElem? hget)

private theorem reads4_length_even {b : ℕ} {p p' : VerifierProgram Bool} {h h' : List Ev} {bs : Bytes}
    (hr : Reads4 b p h bs p' h') : bs.length % 2 = 0 := by
  induction hr with
  | nil => rfl
  | @step p0 h0 bs0 p1 h1 hle _ ih =>
    have hw := rdWidths4_even b (nReads4 h0)
    rw [List.length_drop] at ih
    omega

/-- Every `IsNode4` query has even byte length (`≥ 32`), hence is strictly disjoint from all odd-length MCHG Merkle queries (`qTag = 1`)! -/
theorem isNode4_query_even {L : Log} {j : ℕ} {I : NI4} (h : IsNode4 L j I) :
    ∃ q a, L[j]? = some (q, a) ∧ 32 ≤ q.size ∧ q.size % 2 = 0 := by
  have hsz32 : ∀ d : Digest, (Lvm.digestBytes d).size = 32 := fun d => d.size_toArray
  cases h with
  | seed _ _ hj _ hv =>
    refine ⟨_, _, hj, by rw [ByteArray.size_append, hsz32]; omega, ?_⟩
    rw [ByteArray.size_append, hsz32]
    rw [hv.2.1]; decide
  | capStart _ _ _ hj hch _ | capStep _ _ _ _ hj hch | capFin _ _ _ hj hch =>
    refine ⟨_, _, hj, by rw [ByteArray.size_append, hsz32]; omega, ?_⟩
    rw [ByteArray.size_append, hsz32, hch]; decide
  | child _ _ _ hj _ _ hr =>
    refine ⟨_, _, hj, by rw [ByteArray.size_append, hsz32]; omega, ?_⟩
    rw [ByteArray.size_append, hsz32]
    have hev := reads4_length_even hr
    rw [bl_len] at hev
    omega

private theorem getElem?_eq_of_snd_eq {L : Log} (hb : ¬ FullBad4 L) {i₁ i₂ : ℕ} {q₁ q₂ : ByteArray} {a : Digest}
    (h1 : L[i₁]? = some (q₁, a)) (h2 : L[i₂]? = some (q₂, a)) : i₁ = i₂ ∧ q₁ = q₂ := by
  have hnd : (L.map Prod.snd).Nodup := by by_contra h; exact hb (Or.inr (Or.inl h))
  have hi1 : i₁ < L.length := by cases lt_or_ge i₁ L.length with | inl h => exact h | inr h => simp [List.getElem?_eq_none h] at h1
  have hi2 : i₂ < L.length := by cases lt_or_ge i₂ L.length with | inl h => exact h | inr h => simp [List.getElem?_eq_none h] at h2
  rw [List.getElem?_eq_getElem hi1, Option.some.injEq] at h1
  rw [List.getElem?_eq_getElem hi2, Option.some.injEq] at h2
  have hij : i₁ = i₂ := by
    have hp := List.pairwise_iff_getElem.mp hnd
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact hp i₁ i₂ (by simp [hi1]) (by simp [hi2]) hlt (by simp [h1, h2])
    · exact hp i₂ i₁ (by simp [hi2]) (by simp [hi1]) hgt (by simp [h1, h2])
  subst hij
  rw [h1] at h2
  exact ⟨rfl, congrArg Prod.fst h2⟩

private theorem isNode4_cap_c_pos {L : Log} {j b ht wd c : ℕ} {x : Pair} {h₀ : List Ev} {k : VerifierProgram Bool}
    {accBytes : ByteArray} (h : IsNode4 L j (.cap b x h₀ ht wd k c accBytes)) : 1 ≤ c ∧ c ≤ 3 := by
  cases h with
  | capStart => exact ⟨le_rfl, by decide⟩
  | capStep _ _ hc _ _ _ => omega

/-- **Uniqueness of nodes in the 4-ary FS forest** under `¬ FullBad4 L`! -/
theorem isNode4_unique {L : Log} (hb : ¬ FullBad4 L) : ∀ {j : ℕ} {I₁ I₂ : NI4},
    IsNode4 L j I₁ → IsNode4 L j I₂ → I₁ = I₂ := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro I₁ I₂ h1 h2
    have hnotSeed : ∀ {i i0 : ℕ} {I : NI4} {q₀ : ByteArray} {a₀ : Digest},
        IsNode4 L i I → L[i]? = some (q₀, a₀) → L[i0]? = some (⟨q0Inner4.toArray⟩, a₀) → False := by
      intro i i0 I q₀ a₀ hI hi hi0
      obtain ⟨_, hqEq⟩ := getElem?_eq_of_snd_eq hb hi hi0
      obtain ⟨q', a', hq', hge⟩ := isNode4_query_ge32 hI
      rw [hi, Option.some.injEq] at hq'
      have hq1 : q' = ⟨q0Inner4.toArray⟩ := (congrArg Prod.fst hq').symm.trans hqEq
      subst hq1
      exact absurd hge (by decide)
    cases h1 with
    | seed hi0_1 hq0_1 hj1 _ hv1 =>
      cases h2 with
      | seed hi0_2 hq0_2 hj2 _ hv2 =>
        rw [hj1, Option.some.injEq] at hj2
        obtain ⟨hqa, _⟩ := Prod.mk.inj hj2
        obtain ⟨_, hhdr⟩ := digestBytes_append_inj hqa
        subst hhdr
        rcases hv1 with ⟨_,_,rfl,rfl⟩
        rcases hv2 with ⟨_,_,rfl,rfl⟩
        rfl
      | capStart hI2 _ hi2 hj2 _ _ | capStep hI2 _ _ hi2 hj2 _ | capFin hI2 _ hi2 hj2 _ | child hI2 _ hi2 hj2 _ _ _ =>
        rw [hj1, Option.some.injEq] at hj2
        obtain ⟨haEq, _⟩ := digestBytes_append_inj (Prod.mk.inj hj2).1
        subst haEq
        exact False.elim (hnotSeed hI2 hi2 hq0_1)
    | capStart hI1 hij1 hi1 hj1 _ ho1 =>
      cases h2 with
      | seed _ hq0_2 hj2 _ _ =>
        rw [hj1, Option.some.injEq] at hj2
        obtain ⟨haEq, _⟩ := digestBytes_append_inj (Prod.mk.inj hj2).1
        subst haEq
        exact False.elim (hnotSeed hI1 hi1 hq0_2)
      | capStart hI2 _ hi2 hj2 _ ho2 =>
        rw [hj1, Option.some.injEq] at hj2
        obtain ⟨haEq, hchEq⟩ := digestBytes_append_inj (Prod.mk.inj hj2).1
        subst haEq; subst hchEq
        obtain ⟨rfl, _⟩ := getElem?_eq_of_snd_eq hb hi1 hi2
        have heqI := ih _ hij1 hI1 hI2
        cases heqI
        obtain ⟨rfl, hpeq⟩ := opensTo4_det ho1 ho2
        cases hpeq; rfl
      | capStep hI2 _ _ hi2 hj2 _ | capFin hI2 _ hi2 hj2 _ =>
        rw [hj1, Option.some.injEq] at hj2
        obtain ⟨haEq, _⟩ := digestBytes_append_inj (Prod.mk.inj hj2).1
        subst haEq
        obtain ⟨rfl, _⟩ := getElem?_eq_of_snd_eq hb hi1 hi2
        exact absurd (ih _ hij1 hI1 hI2) (by simp)
      | child hI2 _ hi2 hj2 _ ho2 hr2 =>
        rw [hj1, Option.some.injEq] at hj2
        obtain ⟨haEq, _⟩ := digestBytes_append_inj (Prod.mk.inj hj2).1
        subst haEq
        obtain ⟨rfl, _⟩ := getElem?_eq_of_snd_eq hb hi1 hi2
        have heqI := ih _ hij1 hI1 hI2
        cases heqI
        obtain ⟨rfl, hpeq⟩ := opensTo4_det ho1 ho2
        rw [← hpeq] at hr2
        exact False.elim (reads4_not_commit hr2)
    | capStep hI1 hij1 hc1 hi1 hj1 _ =>
      cases h2 with
      | seed _ hq0_2 hj2 _ _ =>
        rw [hj1, Option.some.injEq] at hj2
        obtain ⟨haEq, _⟩ := digestBytes_append_inj (Prod.mk.inj hj2).1
        subst haEq
        exact False.elim (hnotSeed hI1 hi1 hq0_2)
      | capStart hI2 _ hi2 hj2 _ _ | child hI2 _ hi2 hj2 _ _ _ =>
        rw [hj1, Option.some.injEq] at hj2
        obtain ⟨haEq, _⟩ := digestBytes_append_inj (Prod.mk.inj hj2).1
        subst haEq
        obtain ⟨rfl, _⟩ := getElem?_eq_of_snd_eq hb hi1 hi2
        exact absurd (ih _ hij1 hI1 hI2) (by simp)
      | capStep hI2 _ _ hi2 hj2 _ =>
        rw [hj1, Option.some.injEq] at hj2
        obtain ⟨haEq, hchEq⟩ := digestBytes_append_inj (Prod.mk.inj hj2).1
        subst haEq; subst hchEq
        obtain ⟨rfl, _⟩ := getElem?_eq_of_snd_eq hb hi1 hi2
        have heqI := ih _ hij1 hI1 hI2
        cases heqI; rfl
      | capFin hI2 _ hi2 hj2 _ =>
        rw [hj1, Option.some.injEq] at hj2
        obtain ⟨haEq, _⟩ := digestBytes_append_inj (Prod.mk.inj hj2).1
        subst haEq
        obtain ⟨rfl, _⟩ := getElem?_eq_of_snd_eq hb hi1 hi2
        have heqI := ih _ hij1 hI1 hI2
        cases heqI; omega
    | capFin hI1 hij1 hi1 hj1 _ =>
      cases h2 with
      | seed _ hq0_2 hj2 _ _ =>
        rw [hj1, Option.some.injEq] at hj2
        obtain ⟨haEq, _⟩ := digestBytes_append_inj (Prod.mk.inj hj2).1
        subst haEq
        exact False.elim (hnotSeed hI1 hi1 hq0_2)
      | capStart hI2 _ hi2 hj2 _ _ | child hI2 _ hi2 hj2 _ _ _ =>
        rw [hj1, Option.some.injEq] at hj2
        obtain ⟨haEq, _⟩ := digestBytes_append_inj (Prod.mk.inj hj2).1
        subst haEq
        obtain ⟨rfl, _⟩ := getElem?_eq_of_snd_eq hb hi1 hi2
        exact absurd (ih _ hij1 hI1 hI2) (by simp)
      | capStep hI2 _ hc2 hi2 hj2 _ =>
        rw [hj1, Option.some.injEq] at hj2
        obtain ⟨haEq, _⟩ := digestBytes_append_inj (Prod.mk.inj hj2).1
        subst haEq
        obtain ⟨rfl, _⟩ := getElem?_eq_of_snd_eq hb hi1 hi2
        have heqI := ih _ hij1 hI1 hI2
        cases heqI; omega
      | capFin hI2 _ hi2 hj2 _ =>
        rw [hj1, Option.some.injEq] at hj2
        obtain ⟨haEq, hchEq⟩ := digestBytes_append_inj (Prod.mk.inj hj2).1
        subst haEq; subst hchEq
        obtain ⟨rfl, _⟩ := getElem?_eq_of_snd_eq hb hi1 hi2
        have heqI := ih _ hij1 hI1 hI2
        cases heqI; rfl
    | child hI1 hij1 hi1 hj1 _ ho1 hr1 =>
      cases h2 with
      | seed _ hq0_2 hj2 _ _ =>
        rw [hj1, Option.some.injEq] at hj2
        obtain ⟨haEq, _⟩ := digestBytes_append_inj (Prod.mk.inj hj2).1
        subst haEq
        exact False.elim (hnotSeed hI1 hi1 hq0_2)
      | capStart hI2 _ hi2 hj2 _ ho2 =>
        rw [hj1, Option.some.injEq] at hj2
        obtain ⟨haEq, _⟩ := digestBytes_append_inj (Prod.mk.inj hj2).1
        subst haEq
        obtain ⟨rfl, _⟩ := getElem?_eq_of_snd_eq hb hi1 hi2
        have heqI := ih _ hij1 hI1 hI2
        cases heqI
        obtain ⟨rfl, hpeq⟩ := opensTo4_det ho1 ho2
        rw [hpeq] at hr1
        exact False.elim (reads4_not_commit hr1)
      | capStep hI2 _ _ hi2 hj2 _ | capFin hI2 _ hi2 hj2 _ =>
        rw [hj1, Option.some.injEq] at hj2
        obtain ⟨haEq, _⟩ := digestBytes_append_inj (Prod.mk.inj hj2).1
        subst haEq
        obtain ⟨rfl, _⟩ := getElem?_eq_of_snd_eq hb hi1 hi2
        exact absurd (ih _ hij1 hI1 hI2) (by simp)
      | child hI2 _ hi2 hj2 _ ho2 hr2 =>
        rw [hj1, Option.some.injEq] at hj2
        obtain ⟨haEq, hmsgEq⟩ := digestBytes_append_inj (Prod.mk.inj hj2).1
        have ha2 : _ = _ := (Prod.mk.inj hj2).2
        subst haEq; subst hmsgEq; subst ha2
        obtain ⟨rfl, _⟩ := getElem?_eq_of_snd_eq hb hi1 hi2
        have heqI := ih _ hij1 hI1 hI2
        cases heqI
        obtain ⟨rfl, rfl⟩ := opensTo4_det ho1 ho2
        obtain ⟨hkp, rfl⟩ := reads4_det hr1 hr2
        cases hkp; rfl

/-- Appending entries to `L` preserves `IsNode4` on every existing index `j < L.length`! -/
theorem isNode4_append {L L₂ : Log} {j : ℕ} (hj : j < L.length) (I : NI4) :
    IsNode4 (L ++ L₂) j I ↔ IsNode4 L j I := by
  constructor
  · intro h
    induction h with
    | seed hi0 hq0 hgj hsz hv =>
      rw [List.getElem?_append_left (by omega)] at hq0
      rw [List.getElem?_append_left hj] at hgj
      exact IsNode4.seed hi0 hq0 hgj hsz hv
    | capStart hI hij hi hgj hch ho ih =>
      rw [List.getElem?_append_left (by omega)] at hi
      rw [List.getElem?_append_left hj] at hgj
      exact IsNode4.capStart (ih (by omega)) hij hi hgj hch ho
    | capStep hI hij hc hi hgj hch ih =>
      rw [List.getElem?_append_left (by omega)] at hi
      rw [List.getElem?_append_left hj] at hgj
      exact IsNode4.capStep (ih (by omega)) hij hc hi hgj hch
    | capFin hI hij hi hgj hch ih =>
      rename_i i' j' b' x' h0' ht' wd' k' acc' qi' ch' ai' a'
      rw [List.getElem?_append_left (by omega)] at hi
      rw [List.getElem?_append_left hj] at hgj
      have htk : (L ++ L₂).take j' = L.take j' := List.take_append_of_le_length (Nat.le_of_lt hj)
      rw [htk]
      exact IsNode4.capFin (ih (by omega)) hij hi hgj hch
    | child hI hij hi hgj hsz ho hr ih =>
      rw [List.getElem?_append_left (by omega)] at hi
      rw [List.getElem?_append_left hj] at hgj
      exact IsNode4.child (ih (by omega)) hij hi hgj hsz ho hr
  · intro h
    induction h with
    | seed hi0 hq0 hgj hsz hv =>
      exact IsNode4.seed hi0 (by rw [List.getElem?_append_left (by omega)]; exact hq0)
        (by rw [List.getElem?_append_left hj]; exact hgj) hsz hv
    | capStart hI hij hi hgj hch ho ih =>
      exact IsNode4.capStart (ih (by omega)) hij (by rw [List.getElem?_append_left (by omega)]; exact hi)
        (by rw [List.getElem?_append_left hj]; exact hgj) hch ho
    | capStep hI hij hc hi hgj hch ih =>
      exact IsNode4.capStep (ih (by omega)) hij hc (by rw [List.getElem?_append_left (by omega)]; exact hi)
        (by rw [List.getElem?_append_left hj]; exact hgj) hch
    | capFin hI hij hi hgj hch ih =>
      rename_i i' j' b' x' h0' ht' wd' k' acc' qi' ch' ai' a'
      have htk : (L ++ L₂).take j' = L.take j' := List.take_append_of_le_length (Nat.le_of_lt hj)
      rw [← htk]
      exact IsNode4.capFin (ih (by omega)) hij (by rw [List.getElem?_append_left (by omega)]; exact hi)
        (by rw [List.getElem?_append_left hj]; exact hgj) hch
    | child hI hij hi hgj hsz ho hr ih =>
      exact IsNode4.child (ih (by omega)) hij (by rw [List.getElem?_append_left (by omega)]; exact hi)
        (by rw [List.getElem?_append_left hj]; exact hgj) hsz ho hr

/-- Every `.prog` node is reachable, and every `.cap` node's underlying `.commit` history is reachable! -/
theorem isNode4_inv {L : Log} {j : ℕ} {I : NI4} (h : IsNode4 L j I) :
    match I with
    | .prog b x s => (argument b x).Reachable s.h ∧ (argument b x).after s.h = some s.p
    | .cap b x h₀ ht wd k _ _ => (argument b x).Reachable h₀ ∧
        (argument b x).after h₀ = some (.commit ht wd k) := by
  induction h with
  | seed => exact ⟨VerifierProgram.Reachable.nil, Lvm.FS.Scheme.after_nil _⟩
  | capStart _ _ _ _ _ ho ih => exact opens4_inv ih ho.1
  | capStep _ _ _ _ _ _ ih => exact ih
  | @capFin i' j' b' x' h0' ht' wd' k' acc' qi' ch' ai' a' _ _ _ _ _ ih =>
    have hws : WellShaped wd' (word4Of (L.take j') (acc' ++ ch') ht' (8 * wd')) := by
      have h := wellShaped_word4Of (L.take j') (acc' ++ ch') ht' (8 * wd')
      rwa [Nat.mul_div_cancel_left wd' (by decide)] at h
    have ha' := Lvm.FS.Scheme.after_snoc ih.2 (Ev.commit ht' wd' (word4Of (L.take j') (acc' ++ ch') ht' (8 * wd')))
    simp only [VerifierProgram.after] at ha'
    exact ⟨VerifierProgram.Reachable.commit (word4Of (L.take j') (acc' ++ ch') ht' (8 * wd')) ih.1 ih.2 hws, ha'⟩
  | @child i' j' b' x' s0' h0' h1' p0' k' qi' msg' ai' a' _ _ _ _ _ ho hr ih =>
    have hinv0 := opens4_inv ih ho.1
    obtain ⟨hinv1, _⟩ := reads4_inv hinv0 hr
    have ha' := Lvm.FS.Scheme.after_snoc hinv1.2 (Ev.sample (chalOf a'))
    simp only [VerifierProgram.after] at ha'
    exact ⟨VerifierProgram.Reachable.sample _ hinv1.1 hinv1.2, ha'⟩

/-- Every `.cap` node's accumulated `512 * c` bytes have all `16 * c` cap roots tracked in `InWins4` of
earlier log queries at indices `≤ j`! -/
theorem isNode4_cap_inWins4 {L : Log} {j b ht wd c : ℕ} {x : Pair} {h₀ : List Ev} {k : VerifierProgram Bool}
    {accBytes : ByteArray} (h : IsNode4 L j (.cap b x h₀ ht wd k c accBytes)) :
    accBytes.size = 512 * c ∧
    ∀ m < 16 * c, ∃ i ≤ j, ∃ _ : i < L.length, InWins4 (win accBytes (32 * m)) L[i].1 := by
  generalize hI : NI4.cap b x h₀ ht wd k c accBytes = I at h
  induction h generalizing c accBytes with
  | seed | capFin | child => cases hI
  | @capStart i' j' b' x' s0' h0' ht' wd' k' qi' ch' ai' a' _ _ _ hj hch _ =>
    cases hI
    have hsz : ch'.size = 512 := hch
    have hjlt : j' < L.length := by
      cases lt_or_ge j' L.length with | inl h => exact h | inr h => simp [List.getElem?_eq_none h] at hj
    refine ⟨by omega, fun m hm => ⟨j', le_rfl, hjlt, ?_⟩⟩
    have hq : L[j'].1 = Lvm.digestBytes ai' ++ ch' := by
      rw [List.getElem?_eq_getElem hjlt, Option.some.injEq] at hj; exact congrArg Prod.fst hj
    rw [hq]
    have hdb : (Lvm.digestBytes ai').size = 32 := ai'.size_toArray
    have hqsz : (Lvm.digestBytes ai' ++ ch').size = 544 := by
      rw [ByteArray.size_append, hdb, hsz]
    refine ⟨by rw [hqsz]; decide, 32 * (m + 1), by rw [hqsz]; exact refOffsets4Ary_covers_capChunk 544 m hm,
      by rw [hqsz]; omega, ?_⟩
    unfold win
    have hqb : ∀ b : ByteArray, Lvm.FS.qb b = Lvm.Replay.bl b := fun _ => rfl
    simp_rw [hqb]
    conv_rhs =>
      rw [Lvm.Replay.bl_append, List.drop_append,
        List.drop_of_length_le (by rw [bl_len, hdb]; omega), List.nil_append,
        bl_len, hdb, show 32 * (m + 1) - 32 = 32 * m by omega]
  | @capStep i' j' b' x' h0' ht' wd' k' c' prev qi' ch' ai' a' _ hij hc _ hj hch ih =>
    cases hI
    obtain ⟨hpsz, hpin⟩ := ih rfl
    have hcsz : ch'.size = 512 := hch
    have hjlt : j' < L.length := by
      cases lt_or_ge j' L.length with | inl h => exact h | inr h => simp [List.getElem?_eq_none h] at hj
    have hqb : ∀ b : ByteArray, Lvm.FS.qb b = Lvm.Replay.bl b := fun _ => rfl
    refine ⟨by rw [ByteArray.size_append, hpsz, hcsz]; omega, fun m hm => ?_⟩
    by_cases hmPrev : m < 16 * c'
    · obtain ⟨t, hti, htlt, htin⟩ := hpin m hmPrev
      refine ⟨t, by omega, htlt, ?_⟩
      have hwinEq : win (prev ++ ch') (32 * m) = win prev (32 * m) := by
        unfold win
        simp_rw [hqb]
        apply Vector.ext; intro k hk
        simp only [dg, Vector.getElem_ofFn]
        rw [Lvm.Replay.bl_append, List.drop_append_of_le_length (by rw [bl_len, hpsz]; omega),
          List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by simp [bl_len, hpsz]; omega)]
      rwa [hwinEq]
    · have hm' : m - 16 * c' < 16 := by omega
      refine ⟨j', le_rfl, hjlt, ?_⟩
      have hq : L[j'].1 = Lvm.digestBytes ai' ++ ch' := by
        rw [List.getElem?_eq_getElem hjlt, Option.some.injEq] at hj; exact congrArg Prod.fst hj
      rw [hq]
      have hdb : (Lvm.digestBytes ai').size = 32 := ai'.size_toArray
      have hqsz : (Lvm.digestBytes ai' ++ ch').size = 544 := by
        rw [ByteArray.size_append, hdb, hcsz]
      refine ⟨by rw [hqsz]; decide, 32 * (m - 16 * c' + 1), by rw [hqsz]; exact refOffsets4Ary_covers_capChunk 544 _ hm',
        by rw [hqsz]; omega, ?_⟩
      have hwinL' : win (prev ++ ch') (32 * m) = win ch' (32 * (m - 16 * c')) := by
        unfold win
        simp_rw [hqb]
        rw [Lvm.Replay.bl_append, List.drop_append,
          List.drop_of_length_le (by rw [bl_len, hpsz]; omega), List.nil_append,
          bl_len, hpsz, show 32 * m - 512 * c' = 32 * (m - 16 * c') by omega]
      rw [hwinL']
      unfold win
      simp_rw [hqb]
      conv_rhs =>
        rw [Lvm.Replay.bl_append, List.drop_append,
          List.drop_of_length_le (by rw [bl_len, hdb]; omega), List.nil_append,
          bl_len, hdb, show 32 * (m - 16 * c' + 1) - 32 = 32 * (m - 16 * c') by omega]

/-! ### 5b. Interactive Potential `jointPotential` & Martingale Step Law (`ε4_nn = 1895 * 2^-139`) -/

section Potential4

variable (hSL : StaticOkLeaf4) (hSP : StaticOkPure4)

/-- Active invariant `D` of `argumentSpec hSL hSP b x` from the empty history. -/
def D4 (b : ℕ) (x : Pair) : List Ev → Prop :=
  (argumentSpec hSL hSP b x).D []

open Classical in
/-- Group charge of a node `I : NI4`: `0` on `.cap`, `[D4 hb] * escR D4 h p` on `.prog`. -/
noncomputable def gterm4 : NI4 → ℝ≥0
  | .cap .. => 0
  | .prog b x s => if D4 hSL hSP b x s.hb then escR (D4 hSL hSP b x) s.h s.p else 0

/-- A `.prog` node continues its open group iff `OpensTo4` reaches `.sample k`. -/
def Cont4 : NI4 → Prop
  | .cap .. => False
  | .prog _ _ s => ∃ h₀ k, OpensTo4 s h₀ (.sample k)

open Classical in
/-- Frontier contribution of node `j` with state `I`: `0` once its empty-message continuation is asked. -/
noncomputable def contrib4 (L : Log) (j : ℕ) (I : NI4) : ℝ≥0 :=
  if Cont4 I ∧ ∃ e, L[j]? = some e ∧ Lvm.digestBytes e.2 ∈ L.map Prod.fst then 0 else gterm4 hSL hSP I

open Classical in
/-- Charge of log entry `j`: its node's frontier contribution, or `0` if not a node. -/
noncomputable def term4 (L : Log) (j : ℕ) : ℝ≥0 :=
  if h : ∃ I, IsNode4 L j I then contrib4 hSL hSP L j h.choose else 0

/-- Sum of frontier charges across the entire log `L`. -/
noncomputable def sumT4 (L : Log) : ℝ≥0 :=
  ∑ j ∈ Finset.range L.length, term4 hSL hSP L j

theorem contrib4_le_gterm4 (L : Log) (j : ℕ) (I : NI4) :
    contrib4 hSL hSP L j I ≤ gterm4 hSL hSP I := by
  unfold contrib4; split_ifs <;> simp

theorem term4_of_node {L : Log} {j : ℕ} {I : NI4} (hb : ¬ FullBad4 L) (h : IsNode4 L j I) :
    term4 hSL hSP L j = contrib4 hSL hSP L j I := by
  unfold term4
  rw [dite_eq_left ⟨I, h⟩, isNode4_unique hb (Exists.choose_spec ⟨I, h⟩) h]

theorem term4_of_not_node {L : Log} {j : ℕ} (h : ¬ ∃ I, IsNode4 L j I) :
    term4 hSL hSP L j = 0 := by
  unfold term4; rw [dite_eq_right h]

open Classical in
/-- Charge given up by old entry `j` when fresh query `q` is its empty-message continuation. -/
noncomputable def tdrop4 (L : Log) (q : ByteArray) (j : ℕ) : ℝ≥0 :=
  if ∃ I, IsNode4 L j I ∧ Cont4 I ∧ ∃ e, L[j]? = some e ∧ Lvm.digestBytes e.2 = q then term4 hSL hSP L j else 0

theorem tdrop4_le (L : Log) (q : ByteArray) (j : ℕ) : tdrop4 hSL hSP L q j ≤ term4 hSL hSP L j := by
  unfold tdrop4; split_ifs <;> simp

theorem term4_old {L : Log} {q : ByteArray} {a : Digest}
    (hb : ¬ FullBad4 (L ++ [(q, a)])) (hq : q ∉ L.map Prod.fst) {j : ℕ} (hj : j < L.length) :
    term4 hSL hSP (L ++ [(q, a)]) j + tdrop4 hSL hSP L q j = term4 hSL hSP L j := by
  classical
  have hbL := not_fullBad4_of_append hb
  by_cases hn : ∃ I, IsNode4 L j I
  · obtain ⟨I, hI⟩ := hn
    have hI' := (isNode4_append (L₂ := [(q, a)]) hj I).mpr hI
    obtain ⟨e, he⟩ : ∃ e, L[j]? = some e := ⟨L[j], List.getElem?_eq_getElem hj⟩
    have hget : (L ++ [(q, a)])[j]? = some e := by rw [List.getElem?_append_left hj]; exact he
    have hmem : Lvm.digestBytes e.2 ∈ (L ++ [(q, a)]).map Prod.fst ↔
        Lvm.digestBytes e.2 ∈ L.map Prod.fst ∨ Lvm.digestBytes e.2 = q := by simp
    rw [term4_of_node hSL hSP hb hI', term4_of_node hSL hSP hbL hI]
    unfold tdrop4 contrib4
    simp only [hget, he, Option.some.injEq, exists_eq_left', hmem]
    by_cases hc : Cont4 I
    · by_cases heq : Lvm.digestBytes e.2 = q
      · have hnm : Lvm.digestBytes e.2 ∉ L.map Prod.fst := heq ▸ hq
        have hex : ∃ I', IsNode4 L j I' ∧ Cont4 I' ∧ Lvm.digestBytes e.2 = q := ⟨I, hI, hc, heq⟩
        rw [ite_eq_left hex, term4_of_node hSL hSP hbL hI]
        unfold contrib4
        simp only [he, Option.some.injEq, exists_eq_left']
        simp [hc, heq, hnm]
      · have hex : ¬ ∃ I', IsNode4 L j I' ∧ Cont4 I' ∧ Lvm.digestBytes e.2 = q := fun ⟨_, _, _, h⟩ => heq h
        rw [ite_eq_right hex]
        simp [hc, heq]
    · have hex : ¬ ∃ I', IsNode4 L j I' ∧ Cont4 I' ∧ Lvm.digestBytes e.2 = q := by
        rintro ⟨I', hI'', hc', -⟩
        rw [isNode4_unique hbL hI'' hI] at hc'
        exact hc hc'
      rw [ite_eq_right hex]
      simp [hc]
  · have hn' : ¬ ∃ I, IsNode4 (L ++ [(q, a)]) j I := fun ⟨I, hI⟩ => hn ⟨I, (isNode4_append hj I).mp hI⟩
    rw [term4_of_not_node hSL hSP hn', term4_of_not_node hSL hSP hn]
    unfold tdrop4
    rw [ite_eq_right (fun ⟨I, hI, _⟩ => hn ⟨I, hI⟩)]
    simp

theorem sumT4_good {L : Log} {q : ByteArray} {a : Digest}
    (hb : ¬ FullBad4 (L ++ [(q, a)])) (hq : q ∉ L.map Prod.fst) :
    sumT4 hSL hSP (L ++ [(q, a)]) + ∑ j ∈ Finset.range L.length, tdrop4 hSL hSP L q j =
      sumT4 hSL hSP L + term4 hSL hSP (L ++ [(q, a)]) L.length := by
  unfold sumT4
  rw [List.length_append, List.length_singleton, Finset.sum_range_succ, add_right_comm, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun j hj => term4_old hSL hSP hb hq (Finset.mem_range.mp hj)

open Classical in
private theorem inv_group_le_ε4 {b : ℕ} {x : Pair} {hb : List Ev} {pb : VerifierProgram Bool}
    (hr : (argument b x).Reachable hb) (hbd : Boundary hb)
    (ha : (argument b x).after hb = some pb) :
    (if D4 hSL hSP b x hb then escR (D4 hSL hSP b x) hb pb else 0) ≤ ε4_nn := by
  split_ifs with hD
  · have h1 := (argumentSpec hSL hSP b x).inv_group zero_le (fun _ hr' => no_grind b x hr') hr hbd ha hD
    rw [← Lvm.FS.coe_escR] at h1
    exact ENNReal.coe_le_coe.mp (h1.trans_eq ε4_coe.symm)
  · exact zero_le

open Classical in
private theorem sum_child4 (b : ℕ) (x : Pair) (k : E → VerifierProgram Bool) (h₁ hb : List Ev) :
    ∑ a : Digest, gterm4 hSL hSP (.prog b x ⟨k (chalOf a), h₁ ++ [Ev.sample (chalOf a)], hb⟩) =
      2 ^ 256 * (if D4 hSL hSP b x hb then escR (D4 hSL hSP b x) h₁ (.sample k) else 0) := by
  classical
  set F : E → ℝ≥0 := fun c => if D4 hSL hSP b x hb then escR (D4 hSL hSP b x) (h₁ ++ [Ev.sample c]) (k c) else 0
  have h1 : ∑ a : Digest, gterm4 hSL hSP (.prog b x ⟨k (chalOf a), h₁ ++ [Ev.sample (chalOf a)], hb⟩) =
      ∑ a : Digest, F (chalOf a) := Finset.sum_congr rfl fun _ _ => rfl
  rw [h1, Lvm.FS.chalOf_sum F, Lvm.FS.escR_sample, Lvm.FS.Scheme.card_E_nnreal]
  have h256 : (2 : ℝ≥0) ^ 256 = 2 ^ 64 * 2 ^ 192 := by norm_num
  have hinv : (2 : ℝ≥0) ^ 192 * ((2 : ℝ≥0) ^ 192)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  rw [h256]
  by_cases hD : D4 hSL hSP b x hb
  · simp only [F, hD, ↓reduceIte, mul_assoc]
    rw [← mul_assoc ((2 : ℝ≥0) ^ 192), hinv, one_mul]
  · simp [F, hD]

open Classical in
/-- **Per-query expected drift of `sumT4` on collision-free logs**: `≤ (sumT4 L + ε4_nn) * 2^256`! -/
theorem sumT4_step (L : Log) (q : ByteArray) (hbL : ¬ FullBad4 L) (hq : q ∉ L.map Prod.fst) :
    ∑ a : Digest, (if FullBad4 (L ++ [(q, a)]) then 0 else sumT4 hSL hSP (L ++ [(q, a)])) ≤
      (sumT4 hSL hSP L + ε4_nn) * 2 ^ 256 := by
  classical
  set D := ∑ j ∈ Finset.range L.length, tdrop4 hSL hSP L q j
  have hD : D ≤ sumT4 hSL hSP L := Finset.sum_le_sum fun j _ => tdrop4_le hSL hSP L q j
  set X := sumT4 hSL hSP L - D
  have hXD : X + D = sumT4 hSL hSP L := tsub_add_cancel_of_le hD
  have hgood : ∀ a, ¬ FullBad4 (L ++ [(q, a)]) →
      sumT4 hSL hSP (L ++ [(q, a)]) = X + term4 hSL hSP (L ++ [(q, a)]) L.length := by
    intro a ha
    have h1 := sumT4_good hSL hSP ha hq
    rw [← hXD, add_right_comm] at h1
    exact add_right_cancel h1
  suffices hsuff : ∀ newF : Digest → ℝ≥0,
      (∀ a, ¬ FullBad4 (L ++ [(q, a)]) → term4 hSL hSP (L ++ [(q, a)]) L.length ≤ newF a) →
      ∑ a : Digest, newF a ≤ 2 ^ 256 * (D + ε4_nn) →
      ∑ a : Digest, (if FullBad4 (L ++ [(q, a)]) then 0 else sumT4 hSL hSP (L ++ [(q, a)])) ≤
        (sumT4 hSL hSP L + ε4_nn) * 2 ^ 256 by
    have hnewCase : ∀ a, ¬ FullBad4 (L ++ [(q, a)]) → ∀ I, IsNode4 (L ++ [(q, a)]) L.length I →
        (∃ i0 < L.length, ∃ a₀ hdr b x, L[i0]? = some (⟨q0Inner4.toArray⟩, a₀) ∧
          q = Lvm.digestBytes a₀ ++ hdr ∧ q.size ≤ queryCap ∧ ValidSeedHdr4 hdr b x ∧
          I = .prog b x ⟨argument b x, [], []⟩) ∨
        (∃ i < L.length, ∃ b x s₀ h₀ ht wd k qi ai chunk, IsNode4 L i (.prog b x s₀) ∧
          L[i]? = some (qi, ai) ∧ q = Lvm.digestBytes ai ++ chunk ∧ chunk.size = 32 * capChunkRoots4 ∧
          OpensTo4 s₀ h₀ (.commit ht wd k) ∧ I = .cap b x h₀ ht wd k 1 chunk) ∨
        (∃ i < L.length, ∃ b x h₀ ht wd k c acc qi ai chunk, IsNode4 L i (.cap b x h₀ ht wd k c acc) ∧
          c < 3 ∧ L[i]? = some (qi, ai) ∧ q = Lvm.digestBytes ai ++ chunk ∧ chunk.size = 32 * capChunkRoots4 ∧
          I = .cap b x h₀ ht wd k (c + 1) (acc ++ chunk)) ∨
        (∃ i < L.length, ∃ b x h₀ ht wd k acc qi ai chunk, IsNode4 L i (.cap b x h₀ ht wd k 3 acc) ∧
          L[i]? = some (qi, ai) ∧ q = Lvm.digestBytes ai ++ chunk ∧ chunk.size = 32 * capChunkRoots4 ∧
          I = .prog b x ⟨k, h₀ ++ [Ev.commit ht wd (word4Of L (acc ++ chunk) ht (8 * wd))],
                            h₀ ++ [Ev.commit ht wd (word4Of L (acc ++ chunk) ht (8 * wd))]⟩) ∨
        (∃ i < L.length, ∃ b x s₀ h₀ h₁ p₀ k qi msg ai, IsNode4 L i (.prog b x s₀) ∧
          L[i]? = some (qi, ai) ∧ q = Lvm.digestBytes ai ++ msg ∧ q.size ≤ queryCap ∧
          OpensTo4 s₀ h₀ p₀ ∧ Reads4 b p₀ h₀ (Lvm.Replay.bl msg) (.sample k) h₁ ∧
          I = .prog b x ⟨k (chalOf a), h₁ ++ [Ev.sample (chalOf a)], if msg.size = 0 then s₀.hb else h₁⟩) := by
      intro a ha I hN
      cases hN with
      | seed hi0 hq0 hj hsz hv =>
        rw [List.getElem?_append_left hi0] at hq0
        rw [List.getElem?_append_right le_rfl, Nat.sub_self] at hj
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hj
        rcases hj with ⟨hq_eq, rfl⟩
        exact Or.inl ⟨_, hi0, _, _, _, _, hq0, hq_eq, hq_eq.symm ▸ hsz, hv, rfl⟩
      | capStart hI hij hi hj hch ho =>
        rw [List.getElem?_append_left hij] at hi
        rw [List.getElem?_append_right le_rfl, Nat.sub_self] at hj
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hj
        rcases hj with ⟨hq_eq, rfl⟩
        exact Or.inr (Or.inl ⟨_, hij, _, _, _, _, _, _, _, _, _, _, (isNode4_append hij _).mp hI,
          hi, hq_eq, hch, ho, rfl⟩)
      | capStep hI hij hc hi hj hch =>
        rw [List.getElem?_append_left hij] at hi
        rw [List.getElem?_append_right le_rfl, Nat.sub_self] at hj
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hj
        rcases hj with ⟨hq_eq, rfl⟩
        exact Or.inr (Or.inr (Or.inl ⟨_, hij, _, _, _, _, _, _, _, _, _, _, _, (isNode4_append hij _).mp hI,
          hc, hi, hq_eq, hch, rfl⟩))
      | capFin hI hij hi hj hch =>
        rw [List.getElem?_append_left hij] at hi
        rw [List.getElem?_append_right le_rfl, Nat.sub_self] at hj
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hj
        rcases hj with ⟨hq_eq, rfl⟩
        have htk : (L ++ [(q, a)]).take L.length = L := List.take_left
        rw [htk]
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, hij, _, _, _, _, _, _, _, _, _, _, (isNode4_append hij _).mp hI,
          hi, hq_eq, hch, rfl⟩)))
      | child hI hij hi hj hsz ho hr =>
        rw [List.getElem?_append_left hij] at hi
        rw [List.getElem?_append_right le_rfl, Nat.sub_self] at hj
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hj
        rcases hj with ⟨hq_eq, rfl⟩
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, hij, _, _, _, _, _, _, _, _, _, _, (isNode4_append hij _).mp hI,
          hi, hq_eq, hq_eq.symm ▸ hsz, ho, hr, rfl⟩)))
    by_cases hseed : ∃ i0 < L.length, ∃ a₀ hdr b x, L[i0]? = some (⟨q0Inner4.toArray⟩, a₀) ∧
        q = Lvm.digestBytes a₀ ++ hdr ∧ q.size ≤ queryCap ∧ ValidSeedHdr4 hdr b x
    · obtain ⟨i0, hi0, a₀, hdr, b, x, hq0, hqEq, hqSz, hv⟩ := hseed
      refine hsuff (fun _ => gterm4 hSL hSP (.prog b x ⟨argument b x, [], []⟩)) (fun a ha => ?_) ?_
      · have hN : IsNode4 (L ++ [(q, a)]) L.length (.prog b x ⟨argument b x, [], []⟩) :=
          IsNode4.seed hi0 (by rw [List.getElem?_append_left hi0]; exact hq0)
            (by rw [List.getElem?_append_right le_rfl, Nat.sub_self, hqEq]; rfl) (hqEq ▸ hqSz) hv
        rw [term4_of_node hSL hSP ha hN]
        exact contrib4_le_gterm4 hSL hSP _ _ _
      · rw [Finset.sum_const, Finset.card_univ, fintype_card_digest, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact (inv_group_le_ε4 hSL hSP VerifierProgram.Reachable.nil trivial (Lvm.FS.Scheme.after_nil _)).trans le_add_self
    · by_cases hcap0 : ∃ i < L.length, ∃ b x s₀ h₀ ht wd k qi ai chunk, IsNode4 L i (.prog b x s₀) ∧
          L[i]? = some (qi, ai) ∧ q = Lvm.digestBytes ai ++ chunk ∧ chunk.size = 32 * capChunkRoots4 ∧
          OpensTo4 s₀ h₀ (.commit ht wd k)
      · obtain ⟨i, hij, b, x, s₀, h₀, ht, wd, k, qi, ai, chunk, hI, hi, hqEq, hch, ho⟩ := hcap0
        refine hsuff (fun _ => 0) (fun a ha => ?_) (by simp)
        have hN : IsNode4 (L ++ [(q, a)]) L.length (.cap b x h₀ ht wd k 1 chunk) :=
          IsNode4.capStart ((isNode4_append (L₂ := [(q, a)]) hij _).mpr hI) hij
            (by rw [List.getElem?_append_left hij]; exact hi)
            (by rw [List.getElem?_append_right le_rfl, Nat.sub_self, hqEq]; rfl) hch ho
        rw [term4_of_node hSL hSP ha hN]
        exact (contrib4_le_gterm4 hSL hSP _ _ _).trans le_rfl
      · by_cases hcapS : ∃ i < L.length, ∃ b x h₀ ht wd k c acc qi ai chunk, IsNode4 L i (.cap b x h₀ ht wd k c acc) ∧
            c < 3 ∧ L[i]? = some (qi, ai) ∧ q = Lvm.digestBytes ai ++ chunk ∧ chunk.size = 32 * capChunkRoots4
        · obtain ⟨i, hij, b, x, h₀, ht, wd, k, c, acc, qi, ai, chunk, hI, hc, hi, hqEq, hch⟩ := hcapS
          refine hsuff (fun _ => 0) (fun a ha => ?_) (by simp)
          have hN : IsNode4 (L ++ [(q, a)]) L.length (.cap b x h₀ ht wd k (c + 1) (acc ++ chunk)) :=
            IsNode4.capStep ((isNode4_append (L₂ := [(q, a)]) hij _).mpr hI) hij hc
              (by rw [List.getElem?_append_left hij]; exact hi)
              (by rw [List.getElem?_append_right le_rfl, Nat.sub_self, hqEq]; rfl) hch
          rw [term4_of_node hSL hSP ha hN]
          exact (contrib4_le_gterm4 hSL hSP _ _ _).trans le_rfl
        · by_cases hcapF : ∃ i < L.length, ∃ b x h₀ ht wd k acc qi ai chunk, IsNode4 L i (.cap b x h₀ ht wd k 3 acc) ∧
              L[i]? = some (qi, ai) ∧ q = Lvm.digestBytes ai ++ chunk ∧ chunk.size = 32 * capChunkRoots4
          · obtain ⟨i, hij, b, x, h₀, ht, wd, k, acc, qi, ai, chunk, hI, hi, hqEq, hch⟩ := hcapF
            set w := word4Of L (acc ++ chunk) ht (8 * wd)
            set sNew : PS4 := ⟨k, h₀ ++ [Ev.commit ht wd w], h₀ ++ [Ev.commit ht wd w]⟩
            refine hsuff (fun _ => gterm4 hSL hSP (.prog b x sNew)) (fun a ha => ?_) ?_
            · have htk : (L ++ [(q, a)]).take L.length = L := List.take_left
              have hN : IsNode4 (L ++ [(q, a)]) L.length (.prog b x sNew) := by
                have h0 := IsNode4.capFin ((isNode4_append (L₂ := [(q, a)]) hij _).mpr hI) hij
                  (by rw [List.getElem?_append_left hij]; exact hi)
                  (by rw [List.getElem?_append_right le_rfl, Nat.sub_self, hqEq]; rfl) hch
                rwa [htk] at h0
              rw [term4_of_node hSL hSP ha hN]
              exact contrib4_le_gterm4 hSL hSP _ _ _
            · rw [Finset.sum_const, Finset.card_univ, fintype_card_digest, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have hinvCap := isNode4_inv hI
              have hws : WellShaped wd w := by
                have h := wellShaped_word4Of L (acc ++ chunk) ht (8 * wd)
                rwa [Nat.mul_div_cancel_left wd (by decide)] at h
              have ha' := Lvm.FS.Scheme.after_snoc hinvCap.2 (Ev.commit ht wd w)
              simp only [VerifierProgram.after] at ha'
              exact (inv_group_le_ε4 hSL hSP (VerifierProgram.Reachable.commit _ hinvCap.1 hinvCap.2 hws)
                (Lvm.FS.Scheme.boundary_snoc_commit _ _ _ _) ha').trans le_add_self
          · by_cases hchild : ∃ i < L.length, ∃ b x s₀ h₀ h₁ p₀ k qi msg ai, IsNode4 L i (.prog b x s₀) ∧
                L[i]? = some (qi, ai) ∧ q = Lvm.digestBytes ai ++ msg ∧ q.size ≤ queryCap ∧
                OpensTo4 s₀ h₀ p₀ ∧ Reads4 b p₀ h₀ (Lvm.Replay.bl msg) (.sample k) h₁
            · obtain ⟨i, hij, b, x, s₀, h₀, h₁, p₀, k, qi, msg, ai, hI, hi, hqEq, hqSz, ho, hr⟩ := hchild
              set hb' := if msg.size = 0 then s₀.hb else h₁
              refine hsuff (fun a => gterm4 hSL hSP (.prog b x ⟨k (chalOf a), h₁ ++ [Ev.sample (chalOf a)], hb'⟩))
                (fun a ha => ?_) ?_
              · have hN : IsNode4 (L ++ [(q, a)]) L.length
                    (.prog b x ⟨k (chalOf a), h₁ ++ [Ev.sample (chalOf a)], hb'⟩) :=
                  IsNode4.child ((isNode4_append (L₂ := [(q, a)]) hij _).mpr hI) hij
                    (by rw [List.getElem?_append_left hij]; exact hi)
                    (by rw [List.getElem?_append_right le_rfl, Nat.sub_self, hqEq]; rfl) (hqEq ▸ hqSz) ho hr
                rw [term4_of_node hSL hSP ha hN]
                exact contrib4_le_gterm4 hSL hSP _ _ _
              · rw [sum_child4]
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                by_cases hmsg : msg.size = 0
                · have hbl0 : Lvm.Replay.bl msg = [] := by
                    cases hbl : Lvm.Replay.bl msg with
                    | nil => rfl
                    | cons _ _ =>
                      have : (Lvm.Replay.bl msg).length = msg.size := bl_len msg
                      rw [hbl] at this; simp at this; omega
                  rw [hbl0] at hr
                  cases hr with
                  | nil =>
                    have hqD : Lvm.digestBytes ai = q := by
                      rw [hqEq]
                      have hm0 : msg = ByteArray.empty := by
                        rw [ByteArray.size] at hmsg
                        apply ByteArray.ext; apply Array.ext (by simp [hmsg])
                        intro t ht; omega
                      rw [hm0]; exact ByteArray.append_empty.symm
                    have hcont : Cont4 (.prog b x s₀) := ⟨h₀, k, ho⟩
                    have hdrop_i : tdrop4 hSL hSP L q i = gterm4 hSL hSP (.prog b x s₀) := by
                      unfold tdrop4
                      rw [ite_eq_left ⟨.prog b x s₀, hI, hcont, (qi, ai), hi, hqD⟩, term4_of_node hSL hSP hbL hI]
                      unfold contrib4
                      have hnm : ¬ (Cont4 (.prog b x s₀) ∧ ∃ e, L[i]? = some e ∧ Lvm.digestBytes e.2 ∈ L.map Prod.fst) := by
                        rintro ⟨_, e, he, hmem⟩
                        rw [hi, Option.some.injEq] at he; subst he; rw [hqD] at hmem; exact hq hmem
                      rw [ite_eq_right hnm]
                    have hleD : gterm4 hSL hSP (.prog b x s₀) ≤ D := by
                      rw [← hdrop_i]
                      exact Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_range.mpr hij)
                    have hescEq : (if D4 hSL hSP b x hb' then escR (D4 hSL hSP b x) h₀ (.sample k) else 0) =
                        gterm4 hSL hSP (.prog b x s₀) := by
                      simp only [hb', hmsg, ↓reduceIte, gterm4, opens4_escR (D4 hSL hSP b x) ho.1]
                    rw [hescEq]
                    exact hleD.trans le_self_add
                  | step hle _ => have := rdWidths4_pos b (nReads4 h₀); simp only [List.length_nil] at hle; omega
                · have hblNe : Lvm.Replay.bl msg ≠ [] := by
                    intro h0; have := bl_len msg; rw [h0] at this; simp at this; omega
                  have hinv0 := opens4_inv (isNode4_inv hI) ho.1
                  obtain ⟨hinv1, hbd1⟩ := reads4_inv hinv0 hr
                  have hhbEq : hb' = h₁ := ite_eq_right hmsg
                  rw [hhbEq]
                  exact (inv_group_le_ε4 hSL hSP hinv1.1 (hbd1 hblNe).1 hinv1.2).trans le_add_self
            · refine hsuff (fun _ => 0) (fun a ha => ?_) (by simp)
              rw [term4_of_not_node hSL hSP]
              rintro ⟨I, hN⟩
              rcases hnewCase a ha I hN with
                ⟨i0, hi0, a₀, hdr, b, x, hq0, hqEq, hqSz, hv, -⟩ |
                ⟨i, hij, b, x, s₀, h₀, ht, wd, k, qi, ai, chunk, hI, hi, hqEq, hch, ho, -⟩ |
                ⟨i, hij, b, x, h₀, ht, wd, k, c, acc, qi, ai, chunk, hI, hc, hi, hqEq, hch, -⟩ |
                ⟨i, hij, b, x, h₀, ht, wd, k, acc, qi, ai, chunk, hI, hi, hqEq, hch, -⟩ |
                ⟨i, hij, b, x, s₀, h₀, h₁, p₀, k, qi, msg, ai, hI, hi, hqEq, hqSz, ho, hr, -⟩
              · exact hseed ⟨i0, hi0, a₀, hdr, b, x, hq0, hqEq, hqSz, hv⟩
              · exact hcap0 ⟨i, hij, b, x, s₀, h₀, ht, wd, k, qi, ai, chunk, hI, hi, hqEq, hch, ho⟩
              · exact hcapS ⟨i, hij, b, x, h₀, ht, wd, k, c, acc, qi, ai, chunk, hI, hc, hi, hqEq, hch⟩
              · exact hcapF ⟨i, hij, b, x, h₀, ht, wd, k, acc, qi, ai, chunk, hI, hi, hqEq, hch⟩
              · exact hchild ⟨i, hij, b, x, s₀, h₀, h₁, p₀, k, qi, msg, ai, hI, hi, hqEq, hqSz, ho, hr⟩
  intro newF hle hsum
  calc ∑ a : Digest, (if FullBad4 (L ++ [(q, a)]) then 0 else sumT4 hSL hSP (L ++ [(q, a)]))
      ≤ ∑ a : Digest, (X + newF a) := Finset.sum_le_sum fun a _ => by
          split_ifs with hba
          · exact zero_le
          · rw [hgood a hba]; exact add_le_add le_rfl (hle a hba)
    _ = 2 ^ 256 * X + ∑ a : Digest, newF a := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, fintype_card_digest,
            nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ 2 ^ 256 * X + 2 ^ 256 * (D + ε4_nn) := add_le_add le_rfl hsum
    _ = (X + D + ε4_nn) * 2 ^ 256 := by ring
    _ = (sumT4 hSL hSP L + ε4_nn) * 2 ^ 256 := by rw [hXD]

/-- **Key extraction invariant on sub-1 logs**: if `¬ FullBad4 L` and `sumT4 L < 1`, then EVERY
`.prog` node `I` in the 4-ary FS forest has `D4 b x s.hb` TRUE, and every `.cap` node has `D4 b x h₀` TRUE! -/
theorem isNode4_D_of_lt_one {L : Log} (hb : ¬ FullBad4 L) (hμ : sumT4 hSL hSP L < 1) :
    ∀ {j : ℕ} {I : NI4}, IsNode4 L j I →
      match I with
      | .prog b x s => D4 hSL hSP b x s.hb
      | .cap b x h₀ _ _ _ _ _ => D4 hSL hSP b x h₀ := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro I hN
    have hterm_lt : ∀ i < L.length, term4 hSL hSP L i < 1 := fun i hi =>
      lt_of_le_of_lt (Finset.single_le_sum (f := term4 hSL hSP L) (fun _ _ => zero_le) (Finset.mem_range.mpr hi)) hμ
    have hlt_len : ∀ {k : ℕ} {I' : NI4}, IsNode4 L k I' → k < L.length := fun {k _} hI' => by
      obtain ⟨_, _, hk, _⟩ := isNode4_query_ge32 hI'
      cases lt_or_ge k L.length with | inl h => exact h | inr h => simp [List.getElem?_eq_none h] at hk
    cases hN with
    | seed => exact (argumentSpec hSL hSP _ _).start_D [] rfl
    | @capStart i' _ b' x' s0' h0' ht' wd' k' _ _ _ _ hI hij _ _ _ ho =>
      have hDb : D4 hSL hSP b' x' s0'.hb := ih i' hij hI
      have hnc : ¬ Cont4 (.prog b' x' s0') := by
        rintro ⟨_, _, ho'⟩; obtain ⟨_, hp⟩ := opensTo4_det ho ho'; cases hp
      have hti : term4 hSL hSP L i' = escR (D4 hSL hSP b' x') h0' (.commit ht' wd' k') := by
        rw [term4_of_node hSL hSP hb hI]
        unfold contrib4; rw [ite_eq_right (fun h => hnc h.1)]
        simp [gterm4, hDb, opens4_escR (D4 hSL hSP b' x') ho.1]
      have hlt := hterm_lt i' (hlt_len hI)
      rw [hti] at hlt
      by_contra hnD
      simp [escR, hnD] at hlt
    | capStep hI hij _ _ _ _ => exact ih _ hij hI
    | @capFin i' _ b' x' h0' ht' wd' k' acc' _ ch' _ _ hI hij _ _ _ =>
      have hD0 : D4 hSL hSP b' x' h0' := ih i' hij hI
      have hinv := isNode4_inv hI
      have hws : WellShaped wd' (word4Of (L.take j) (acc' ++ ch') ht' (8 * wd')) := by
        have h := wellShaped_word4Of (L.take j) (acc' ++ ch') ht' (8 * wd')
        rwa [Nat.mul_div_cancel_left wd' (by decide)] at h
      exact (argumentSpec hSL hSP b' x').commit (h₀ := []) _ (VerifierProgram.reach_nil_iff.2 hinv.1) hinv.2 hws hD0
    | @child i' _ b' x' s0' h0' h1' p0' k' _ msg' _ _ hI hij _ _ _ ho hr =>
      have hDb : D4 hSL hSP b' x' s0'.hb := ih i' hij hI
      by_cases hmsg : msg'.size = 0
      · simp [hmsg, hDb]
      · simp only [hmsg, ↓reduceIte]
        have hblNe : Lvm.Replay.bl msg' ≠ [] := by
          intro h0; have := bl_len msg'; rw [h0] at this; simp at this; omega
        have hinv0 := opens4_inv (isNode4_inv hI) ho.1
        obtain ⟨_, hread⟩ := reads4_inv hinv0 hr
        obtain ⟨kr, rfl⟩ := (hread hblNe).2
        have hnc : ¬ Cont4 (.prog b' x' s0') := by
          rintro ⟨_, _, ho'⟩; obtain ⟨_, hp⟩ := opensTo4_det ho ho'; cases hp
        have hti : term4 hSL hSP L i' = escR (D4 hSL hSP b' x') h0' (.read kr) := by
          rw [term4_of_node hSL hSP hb hI]
          unfold contrib4; rw [ite_eq_right (fun h => hnc h.1)]
          simp [gterm4, hDb, opens4_escR (D4 hSL hSP b' x') ho.1]
        have hlt := hterm_lt i' (hlt_len hI)
        rw [hti] at hlt
        have hD0 : D4 hSL hSP b' x' h0' := by
          by_contra hnD; simp [escR, hnD] at hlt
        exact reads4_preserves_D (argumentSpec hSL hSP b' x') hinv0 hr hD0

theorem of_return {L : Log} (hb : ¬ FullBad4 L) (hμ : sumT4 hSL hSP L < 1)
    {j b : ℕ} {x : Pair} {s : PS4} {h : List Ev}
    (hN : IsNode4 L j (.prog b x s)) (ho : OpensTo4 s h (.ret true)) :
    Unified.recovered x.1 x.2 h ∧ Unified.descentEvidence h := by
  have hDb : D4 hSL hSP b x s.hb := isNode4_D_of_lt_one hSL hSP hb hμ hN
  have hnc : ¬ Cont4 (.prog b x s) := by
    rintro ⟨_, _, ho'⟩; obtain ⟨_, hp⟩ := opensTo4_det ho ho'; cases hp
  obtain ⟨_, _, hj, _⟩ := isNode4_query_ge32 hN
  have hjlt : j < L.length := by
    cases lt_or_ge j L.length with | inl h => exact h | inr h => simp [List.getElem?_eq_none h] at hj
  have hti : term4 hSL hSP L j = escR (D4 hSL hSP b x) h (.ret true) := by
    rw [term4_of_node hSL hSP hb hN]
    unfold contrib4; rw [ite_eq_right (fun h => hnc h.1)]
    simp [gterm4, hDb, opens4_escR (D4 hSL hSP b x) ho.1]
  have hlt : term4 hSL hSP L j < 1 :=
    lt_of_le_of_lt (Finset.single_le_sum (f := term4 hSL hSP L) (fun _ _ => zero_le) (Finset.mem_range.mpr hjlt)) hμ
  rw [hti] at hlt
  have hD : D4 hSL hSP b x h := by by_contra hnD; simp [escR, hnD] at hlt
  have hinv := opens4_inv (isNode4_inv hN) ho.1
  exact (argumentSpec hSL hSP b x).post (h₀ := []) (VerifierProgram.reach_nil_iff.2 hinv.1) hinv.2 hD rfl

end Potential4

open Classical in
/-- **Concrete 4-ary `lv = 6` interactive potential `jointPotential : Log → ℝ≥0`**
(drift `ε4_nn = 1895 * 2^-139`, simultaneously valid for `logCap = 2^96` and `logCap = 2^120`!). -/
noncomputable def jointPotential (L : Log) : ℝ≥0 :=
  if FullBad4 L then 0
  else if h : StaticOkLeaf4 ∧ StaticOkPure4 then sumT4 h.1 h.2 L else 0

theorem jointPotential_empty : jointPotential [] = 0 := by
  unfold jointPotential
  split_ifs <;> simp [sumT4]

theorem jointPotential_step (L : Log) (q : ByteArray) (_hl : L.length < logCap) (hb : ¬ FullBad4 L)
    (_hμ : jointPotential L < 1) (hq : q ∉ L.map Prod.fst) :
    ∑ a : Digest, jointPotential (L ++ [(q, a)]) ≤ (jointPotential L + ε4_nn) * 2 ^ 256 := by
  classical
  unfold jointPotential
  rw [ite_eq_right hb]
  by_cases hS : StaticOkLeaf4 ∧ StaticOkPure4
  · rw [dite_eq_left hS]
    have hEq : ∀ a : Digest,
        (if FullBad4 (L ++ [(q, a)]) then (0 : ℝ≥0)
         else if h : StaticOkLeaf4 ∧ StaticOkPure4 then sumT4 h.1 h.2 (L ++ [(q, a)]) else 0) =
        (if FullBad4 (L ++ [(q, a)]) then 0 else sumT4 hS.1 hS.2 (L ++ [(q, a)])) := fun a => by
      split_ifs <;> simp [hS]
    simp_rw [hEq]
    exact sumT4_step hS.1 hS.2 L q hb hq
  · rw [dite_eq_right hS]
    have h0 : ∀ a : Digest,
        (if FullBad4 (L ++ [(q, a)]) then (0 : ℝ≥0)
         else if h : StaticOkLeaf4 ∧ StaticOkPure4 then sumT4 h.1 h.2 (L ++ [(q, a)]) else 0) = 0 := fun a => by
      split_ifs <;> simp [hS]
    simp_rw [h0]
    simp

end Packed674.FiatShamir
