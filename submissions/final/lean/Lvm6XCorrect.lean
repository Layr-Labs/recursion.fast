import Lvm6WhirBack
import Lvm6XExt
import LvmVEqCodec
import Lvm6XDescProg
import Lvm6AsmSpec
import LvmCompileFinal

section
-- Lvm6XFront
-- lvm6 X6a: the pure fields of X5's `SFront6`, proved: `childFits6` (the left child of every stack fits the output
-- format) and `hdrTape6` (the replayed header's `b, n, h, c'` are tape words 6, 7, 8–11, 12–15). New.

/-!
# The pure fields of `SFront6`

* **`childFits6`**: `(child6 q).Fits` for every stack `q`: the reassembled proof is `8 · 25,673` bytes (`pLen`, `P17`),
  the trace has `3,685` entries of fewer than `2^32` bytes, the signature's counts are fixed.
* **`hdrTape6`**: when the scheme's replay `Ex` returns the header bytes `x` (the first `hdrLen` bytes of `π`, V1's
  `hdr6`), the tape holds `hdrView P17 x`'s fields: `b` (offset 8) at word 6, `n` (16) at word 7, `h` (24) at words
  8–11, `c'` (56) at words 12–15 (the tape is `c`, `|π|`, then `π` packed from word 5).
* **`SFront6.ofOpen`**: `SFront6` from its three other fields (`len`, `goodL`, `descends`).
-/

set_option autoImplicit false

namespace Lvm6.X

open RecursionFast Lvm Lvm.X Lvm.FS

/-! ## `childFits6` -/

theorem length_lensD : lensD.length = P17.qS - 1 := by
  rw [lensD_blocks]; decide +kernel

theorem walk_snd_mem : ∀ (u : ℕ) (l : List ℕ), ∀ x ∈ walk u l, x.2 ∈ l
  | _, [], _, hx => by cases hx
  | u, len :: r, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (walk_snd_mem _ r x hx)

/-- **The left child of every stack fits the output format.** -/
theorem childFits6 (q : Stack) : (child6 q).Fits := by
  unfold child6 leftOf6 Signed.Fits
  refine ⟨?_, ?_, ?_, (stW q _).isLt, by simp [sigOf], by simp [sigOf]⟩
  · show (reassemble6 leafLsD (readTrace6 lensD fun u => stW q (45 * 2 ^ 16 + u))).data.size < 2 ^ 64
    rw [← Array.length_toList, reassemble6_words _ leafLsD lensD (fun l h => (lensOK l h).1),
      wordsBytes_length, segOut_length, pLen]
    norm_num
  · simp only [readTrace6, List.length_cons, List.length_map, length_walk, length_lensD, P17]
    norm_num
  · intro e he
    simp only [readTrace6, List.mem_cons, List.mem_map] at he
    rcases he with rfl | ⟨x, hx, rfl⟩
    · simp only [q0Ent, bArr_size, List.length_drop, wordBytes, enc64_length]
      norm_num
    · have := (lensOK _ (walk_snd_mem _ _ x hx)).2
      simp only [entAt, bArr_size, wordsBytes_length, length_wsAt]
      omega

/-! ## `hdrTape6` -/

theorem ofLE_take (l : List UInt8) : ∀ n, ofLE (l.take n) = ∑ i ∈ Finset.range n, (l.getD i 0).toNat * 256 ^ i := by
  induction l with
  | nil => intro n; simp [ofLE]
  | cons a r ih =>
    intro n
    cases n with
    | zero => simp [ofLE]
    | succ n =>
      rw [List.take_succ_cons, Finset.sum_range_succ', ofLE, List.foldr_cons, ← ofLE, ih n, Finset.mul_sum]
      simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, pow_succ]
      rw [add_comm]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring

theorem getD_drop' (l : List UInt8) (m k : ℕ) : (l.drop m).getD k 0 = l.getD (m + k) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem getD_take' (l : List UInt8) {n k : ℕ} (h : k < n) : (l.take n).getD k 0 = l.getD k 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, h, ite_true]

/-- Word `j` of packed bytes. -/
theorem packBytes_getElem (l : List UInt8) (j : ℕ) (hj : j < (packBytes l).length) :
    (packBytes l)[j] = toWord (∑ i ∈ Finset.range 8, (l.getD (8 * j + i) 0).toNat * 256 ^ i) := by
  simp only [packBytes, List.getElem_map, List.getElem_range, ofLE_take, getD_drop']

theorem toNat_rdU64' (x : List UInt8) (o : ℕ) :
    (rdU64 x o).toNat = ∑ i ∈ Finset.range 8, (x.getD (o + i) 0).toNat * 256 ^ i := by
  show (Lvm.FS.kOfBytes (x.drop o)).toBitVec.toNat = _
  rw [Lvm.VEq.toNat_kOfBytes, Fin.sum_univ_eq_sum_range (fun i => ((x.drop o).getD i 0).toNat * 256 ^ i)]
  exact Finset.sum_congr rfl fun i _ => by rw [getD_drop']

section Tape

variable {c : Digest} {π : Proof} {L : Log} {H j : ℕ}

/-- Tape word `5 + j` of a proof of at least `8 (j + 1)` bytes is its packed word `j`. -/
theorem tape_word (hH : 8 * (j + 1) ≤ π.size) :
    (extractorInput c π L).toArray.getD (5 + j) 0 =
      toWord (∑ i ∈ Finset.range 8, (π.data.toList.getD (8 * j + i) 0).toNat * 256 ^ i) := by
  have hj : j < (π.size + 7) / 8 := by omega
  rw [getD_toArray, tape_getD_proof c π L hj, packBytes_getElem]

/-- A `u64` header field at a word-aligned offset is its tape word. -/
theorem tape_u64 {o : ℕ} (ho : o % 8 = 0) (hoH : o + 8 ≤ H) (hH : H ≤ π.size) :
    (extractorInput c π L).toArray.getD (5 + o / 8) 0 = toWord (rdU64 (π.data.toList.take H) o).toNat := by
  rw [tape_word (by omega), toNat_rdU64']
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [getD_take' _ (by omega), show 8 * (o / 8) + i = o + i by omega]

/-- A digest's bytes. -/
theorem getD_rdD (x : List UInt8) (o : ℕ) {k : ℕ} (hk : k < 32) : (rdD x o).toList.getD k 0 = x.getD (o + k) 0 := by
  rw [rdD, Lvm.FS.dg, Vector.toList_ofFn, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp only [hk, dite_true, Option.getD_some]
  rw [getD_drop']

/-- A digest header field at a word-aligned offset is four tape words. -/
theorem tape_digest {o : ℕ} (ho : o % 8 = 0) (hoH : o + 32 ≤ H) (hH : H ≤ π.size) {i : ℕ} (hi : i < 4) :
    (extractorInput c π L).toArray.getD (5 + o / 8 + i) 0 =
      (packBytes (rdD (π.data.toList.take H) o).toList).getD i 0 := by
  have hl : (rdD (π.data.toList.take H) o).toList.length = 32 := by simp
  have hp : i < (packBytes (rdD (π.data.toList.take H) o).toList).length := by rw [packBytes_length, hl]; omega
  rw [List.getD_eq_getElem _ _ hp, packBytes_getElem, show 5 + o / 8 + i = 5 + (o / 8 + i) by omega,
    tape_word (by omega)]
  refine congrArg toWord (Finset.sum_congr rfl fun k hk => ?_)
  rw [Finset.mem_range] at hk
  rw [getD_rdD _ _ (by omega), getD_take' _ (by omega), show 8 * (o / 8 + i) + k = o + (8 * i + k) by omega]

end Tape

/-- The header bytes `Ex` replays are the first `hdrLen` bytes of the proof. -/
theorem Ex_hdr {prog : Shape → Digest → List UInt8 → LeanVM.Protocol.Compile.VerifierProgram Bool} {vk : Digest}
    {c : Digest} {π : Proof} {L : Log} {x : List UInt8} {h : List LeanVM.Protocol.Compile.Ev}
    (hE : (schemeOf prog P17 vk).Ex (fun _ x h => (x, h)) c π L = some (x, h)) :
    x = π.data.toList.take (V.hdrLen (toV P17)) ∧ V.hdrLen (toV P17) ≤ π.size := by
  unfold Scheme.Ex at hE
  have hh : (schemeOf prog P17 vk).hdr π = V.hdr6 (toV P17) π := rfl
  rw [hh] at hE
  by_cases hs : V.hdrLen (toV P17) ≤ π.size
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

/-- **`hdrTape6`**: the replayed header's fields are on the tape. -/
theorem hdrTape6 {prog : Shape → Digest → List UInt8 → LeanVM.Protocol.Compile.VerifierProgram Bool} {vk : Digest}
    (c : Digest) (π : Proof) (L : Log) (x : List UInt8) (h : List LeanVM.Protocol.Compile.Ev)
    (hE : (schemeOf prog P17 vk).Ex (fun _ x h => (x, h)) c π L = some (x, h)) :
    HdrTape (extractorInput c π L).toArray (hdrView P17 x) := by
  obtain ⟨rfl, hH⟩ := Ex_hdr hE
  have h136 : 136 ≤ V.hdrLen (toV P17) := by simp only [V.hdrLen]; omega
  refine ⟨?_, ?_, fun i hi => ?_, ?_⟩
  · exact tape_u64 (o := 8) (by norm_num) (by omega) hH
  · exact tape_u64 (o := 16) (by norm_num) (by omega) hH
  · exact tape_digest (o := 24) (by norm_num) (by omega) hH hi
  · have hl : (packBytes (hdrView P17 (π.data.toList.take (V.hdrLen (toV P17)))).c'.toList).length = 4 := by
      rw [packBytes_length, Vector.length_toList]
    refine List.ext_getElem (by rw [List.length_map, List.length_range, hl]) fun i h1 h2 => ?_
    rw [List.getElem_map, List.getElem_range, ← List.getD_eq_getElem _ 0 h2]
    exact tape_digest (o := 56) (by norm_num) (by omega) hH (by simpa using h1)

/-- **`SFront6` from its three non-pure fields**: `childFits6` and `hdrTape6` fill the pure ones. -/
theorem SFront6.ofOpen {prog : Shape → Digest → List UInt8 → LeanVM.Protocol.Compile.VerifierProgram Bool}
    {vk : Digest} {R : Digest → Wit → Prop} {K : KCert (schemeOf prog P17 vk) R} {I : OpeningIface} {descX : XIR}
    {G : List UInt8 → List LeanVM.Protocol.Compile.Ev → Prop}
    (len : ∀ c π L, Avail K c π L → π.size = pz6)
    (goodL : ∀ c π L, Avail K c π L → ∀ x h, (schemeOf prog P17 vk).Ex (fun _ x h => (x, h)) c π L = some (x, h) →
      G x h)
    (descends : ∀ c π L x h, (schemeOf prog P17 vk).Ex (fun _ x h => (x, h)) c π L = some (x, h) →
      π.size = pz6 → G x h → Inv (preOut6 descX (extractorInput c π L)).M ∧
        (preOut6 descX (extractorInput c π L)).o = #[] ∧
        HeapHolds (preOut6 descX (extractorInput c π L)).M (pick6 I h)) :
    SFront6 K I descX G :=
  ⟨len, fun c π L x h hE => hdrTape6 c π L x h hE, childFits6, goodL, descends⟩

end Lvm6.X

end

section
-- LvmCertSGood
-- WP-14 (ASM). New for lvm: WP-5's `final_law` (`LvmCompileFinal`, proof copied) with its
-- intermediate facts exposed: on a log of potential below `1`, an accepted proof's replayed history
-- is accepted, not lucky and outside doom at every boundary. Used for O5c (the extractor program
-- equals the specification extractor only where the decoder's hypotheses hold).

/-!
# The replayed history of a good log

**`final_good`**: `μ K L < 1` and `S.V` accepting `π` on `L` give the statement `x` of `π`'s header
(`S.ok c x`) and a history `h` with `(S.P x).Reachable h`, `after h = ret true`, not lucky at `h`
and at every boundary prefix, not doomed at every boundary prefix, and `S.Ex ext c π L =
some (ext c x h)` for every extraction map `ext` (the replay does not depend on it).
-/

namespace Lvm.FS

open LeanVM.Parameters RecursionFast
open LeanVM.Protocol.Compile hiding Proof
open scoped NNReal

namespace Scheme

variable {S : Scheme} {R : Digest → Wit → Prop}

/-- **The replayed history of an accepted proof on a log of potential below `1`.** -/
theorem final_good (K : KCert S R) (L : Log) (c : Digest) (π : Proof) (hμ : μ K L < 1)
    (hacc : (S.V c π).runLog L = some true) :
    ∃ x h, S.ok c x = true ∧ (S.P x).Reachable h ∧ (S.P x).after h = some (.ret true) ∧
      ¬ K.B x h ∧ (∀ h', h' <+: h → Boundary h' → ¬ K.B x h') ∧
      (∀ h', h' <+: h → Boundary h' → ¬ (K.cert x).D h') ∧
      ∀ {W' : Type} (ext : Digest → S.Stmt → List Ev → W'), S.Ex ext c π L = some (ext c x h) := by
  obtain ⟨hb, hS⟩ := mu_lt_one hμ
  rw [runLog_V] at hacc
  rcases hhdr : S.hdr π with _ | ⟨x, body⟩
  · rw [hhdr] at hacc; simp at hacc
  · rw [hhdr] at hacc
    simp only at hacc
    by_cases hpre : S.preOk c x
    · rw [ite_eq_left hpre] at hacc
      have hok : S.ok c x = true := by unfold preOk at hpre; simp at hpre; exact hpre.1
      have hcap : 32 + (S.enc x).length ≤ queryCap := by unfold preOk at hpre; simp at hpre; exact hpre.2
      cases h0 : L.find? (fun e => decide (e.1 = toQ S.q0)) with
      | none => rw [h0] at hacc; simp at hacc
      | some e₀ =>
        rw [h0, Option.bind_some] at hacc
        cases h1 : L.find? (fun e => decide (e.1 = S.seedQ e₀.2 x)) with
        | none => rw [h1] at hacc; simp at hacc
        | some e₁ =>
          rw [h1, Option.bind_some] at hacc
          cases hr : (S.atS x).trun L (S.P x) e₁.2 [] [] body [] with
          | none => rw [hr] at hacc; simp at hacc
          | some res =>
            rw [hr] at hacc
            obtain ⟨b, hf⟩ := res
            simp only [Option.map_some, Option.some.injEq] at hacc
            subst hacc
            obtain ⟨hp0, r, hrL, hLr, -⟩ := List.find?_eq_some_iff_getElem.mp h0
            obtain ⟨hp1, j₁, hj₁, hLj₁, -⟩ := List.find?_eq_some_iff_getElem.mp h1
            have he0 : e₀.1 = toQ S.q0 := by simpa using hp0
            have he1 : e₁.1 = S.seedQ e₀.2 x := by simpa using hp1
            have hgr : L[r]? = some (toQ S.q0, e₀.2) := by
              rw [List.getElem?_eq_some_iff]; exact ⟨hrL, by rw [hLr, ← he0]⟩
            have hgj : L[j₁]? = some (S.seedQ e₀.2 x, e₁.2) := by
              rw [List.getElem?_eq_some_iff]; exact ⟨hj₁, by rw [hLj₁, ← he1]⟩
            have hrj : r < j₁ := by
              by_contra hle
              refine not_tgt_of_not_bad hb (i := j₁) (j := r) (by omega) hgj hgr ?_
              refine Or.inl ⟨by rw [seedQ_size]; omega, by rw [seedQ_size]; exact hcap, ?_⟩
              unfold win seedQ
              rw [qb_toQ, List.drop_zero, dg_toList_append]
            have hN : S.IsNode L j₁ (S.seedNI x) := IsNode.seed x hrj hgr hgj hcap
            obtain ⟨hr', ha', hB', hBp, hD'⟩ := S.trun_accept K hb hS x (S.P x) e₁.2 [] [] body []
              [] j₁ (S.seedNI x) hf hN rfl ⟨_, hgj, rfl⟩ Relation.ReflTransGen.refl
              (fun h' hp' _ hD => by rw [List.prefix_nil.mp hp'] at hD; exact hD) (K.B_nil x)
              (fun h' hp' _ => by rw [List.prefix_nil.mp hp']; exact K.B_nil x)
              (by unfold Align; rfl) hr
            refine ⟨x, hf, hok, hr', ha', hB', hBp, hD', fun ext ↦ ?_⟩
            unfold Ex
            rw [hhdr]
            simp only
            rw [ite_eq_left hpre, h0, Option.bind_some, h1, Option.bind_some, hr]
            simp
    · rw [ite_eq_right hpre] at hacc; simp at hacc

end Scheme

end Lvm.FS

end

-- lvm6 X8b: the v6 extractor's correctness assembled. `goodL` from `kcertAsmG` (the replayed history of an available
-- log is outside `kcert6`'s luck, so `SI6G`'s postcondition `ExtAll ∧ RG` holds on it); `descends` from the opening
-- read backwards (`Lvm6WhirBack`), `RG`'s batching tie and the pin, given the descent program's fact `DescProg6`;
-- `ext_eq6`, and the extractor-side fields of `Open6` (`sound` with `kcertAsmG`, `wBranch`, `computes`, `size`). New.

/-!
# The extractor's correctness (X8b)

* `goodLv_goodL`: W1's `GoodLv` (from `GoodRs`, `goodRs_goodLv`) is X4's `GoodL` on the rounds' `(α, β)`.
* **`ext_of_avail`**: on an available log of `kcert6 … SI … X`, the replayed history satisfies `SI`'s `Ext`
  (`final_good`: not lucky, so inside `SI`'s doom, whose postcondition is `Ext`).
* `G6 SGood TGood x h := ExtAll I6 SGood TGood P17 x h ∧ RG I6 GWDc P17 h` (`kcertAsmG`'s `Ext` at W1's seam).
* **`pick6_eq_decD`**: on a pinned history, a level-0 tuple of the list satisfying a claim tied to the candidates
  (`BatchTie`) decodes to `pick6`.
* **`DescProg6 Φ descX`** (open, X8a with X2's front): on an `S` proof of `pz6` bytes whose replay has the opening's
  facts for a multiaffine claim `cl`, the state before the output holds `decD U` for a level-0 tuple `U` of the list
  satisfying `cl` (`Back`), with `Inv` and no output. **`Len6 Φ`** (open, F-X8b-1): an accepted `S` proof of the
  composed scheme has `pz6` bytes.
* **`descends6`**, **`sfront6`**, **`ext_eq6X`**, **`sound6X`**; **`open6X`**: `sound`, `wBranch`, `computes`, `size`
  of `Open6` for `EX6 (descX6 Lv fin)` / `extX6 (descX6 Lv fin)` from X7a's `LevelOk`/`LevelSz` of the descent.
-/

set_option autoImplicit false

namespace Lvm6.X

open RecursionFast Lvm Lvm.X Lvm.FS Lvm.T
open LeanVM.Protocol.Compile (Ev Spec)
open LeanVM.Parameters (E2)
open LeanVM.Protocol.Whir.AffineCombiner (DegLE agree)
open scoped NNReal ENNReal

/-! ## X4's `GoodL` from W1's `GoodLv` -/

theorem goodLv_goodL {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra BF64 F] {ℓ m d : ℕ}
    (dom : Fin (2 ^ ℓ) ↪ F) : ∀ (j : ℕ) (rs : List (Whir.Rnd F)) (Q : Whir.Wd F (2 ^ ℓ) (m + j)) (a : ℕ),
      Whir.GoodLv dom d j rs Q a → GoodL d dom j (rs.map fun r ↦ (r.α, r.β)) Q a
  | 0, _, _, _, _ => trivial
  | j + 1, rs, Q, a, h => by
    obtain ⟨h1, h2⟩ := h
    cases rs with
    | nil => exact ⟨goodLv_goodL dom j [] _ a h1, h2⟩
    | cons r rs => exact ⟨goodLv_goodL dom j rs _ a h1, h2⟩

/-! ## `goodL`: the postcondition on an available log -/

/-- **On an available log the replayed history satisfies `SI`'s `Ext`** (`kcert6`'s luck contains "outside
`SI`'s doom"; `final_good` puts the history outside luck). -/
theorem ext_of_avail {prog : Shape → Digest → List UInt8 → LeanVM.Protocol.Compile.VerifierProgram Bool}
    {sh : Shape} {vk : Digest} {R : Digest → Wit → Prop} {Ext : List UInt8 → List Ev → Prop} {L' : ℝ≥0∞}
    {SI : ∀ x, Spec ((schemeOf prog sh vk).P x) (fun h ↦ h = []) (fun b h ↦ b = true → Ext x h)
      (εI6 : ℝ≥0∞) L' 0}
    {hL : L' ≤ εI6} {hng : ∀ x, (prog sh vk x).NoGrind} {X : Ext6 (schemeOf prog sh vk) R Ext}
    {c : Digest} {π : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hA : Avail (kcert6 prog sh vk SI hL hng X) c π L)
    (hE : (schemeOf prog sh vk).Ex (fun _ x h ↦ (x, h)) c π L = some (x, h)) : Ext x h := by
  obtain ⟨-, -, hμ, hacc⟩ := hA
  obtain ⟨x', h', -, hr, ha, hB, -, -, hEx⟩ := Scheme.final_good _ L c π hμ hacc
  rw [hEx] at hE
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hE)
  have hD : (SI x').D [] h' := by
    by_contra hD
    exact hB (Or.inl hD)
  exact (SI x').post (LeanVM.Protocol.Compile.VerifierProgram.reach_nil_iff.2 hr) ha hD rfl

/-- **The extractor's `G`**: `kcertAsmG`'s `Ext` at W1's seam `I6` and facts `GWDc`. -/
def G6 (SGood TGood : Hdr → Stack → Prop) (x : List UInt8) (h : List Ev) : Prop :=
  ExtAll Whir.I6 SGood TGood P17 x h ∧ RG Whir.I6 Whir.GWDc P17 h

section Seam

variable {Φ : Phases} {SGood TGood : Hdr → Stack → Prop} (H : PhaseSpecs Φ Whir.I6 SGood TGood)
  (HG : Stmt.openGoodC Whir.GWDc Φ.whir) (hF : PhasesFollow Φ P17)

/-- **`SFront6.goodL`** for `kcertAsmG`. -/
theorem goodL6 (vk : Digest) {R : Digest → Wit → Prop}
    (X : Ext6 (schemeOf (prog6 Φ) P17 vk) R (G6 SGood TGood)) (c : Digest) (π : Proof) (L : Log)
    (hA : Avail (kcertAsmG H HG hF vk X) c π L) (x : List UInt8) (h : List Ev)
    (hE : (schemeOf (prog6 Φ) P17 vk).Ex (fun _ x h ↦ (x, h)) c π L = some (x, h)) : G6 SGood TGood x h :=
  ext_of_avail hA hE

end Seam

/-! ## `descends`: the pinned candidate is the decoded tuple's stack -/

/-- W1's seam at the deployed shape `P17` (the name is `P18`'s until the port's rename). -/
theorem I6_P : Whir.I6 P17 = Whir.ID := if_pos openKey_P17

/-- **The decoded tuple's stack is `pick6`**: on a pinned history, a level-0 tuple of the list satisfying a claim
tied to the candidates decodes to the pinned candidate. -/
theorem pick6_eq_decD {h : List Ev} {cl : StackClaim6} {U : Whir.Tup E2 (0 + 5)}
    (hp : (Whir.I6 P17).pinned h) (ht : BatchTie Whir.I6 P17 cl h) (hU : Whir.Back cl h U) :
    pick6 (Whir.I6 P17) h = Whir.decD U := by
  obtain ⟨hb, hcl⟩ := Whir.back_holds cl h U hU.1 hU.2.1 hU.2.2
  have hc : Whir.decD U ∈ (Whir.I6 P17).cands h := ht _ (by rw [I6_P]; exact hb) hcl
  exact (Whir.I6 P17).pinned_sub h hp (pick6_mem ⟨_, hc⟩) hc

/-- **The descent program's fact** (X8a, with X2's front; open): on an `S` proof of `pz6` bytes whose replayed
history carries the opening's facts for a multiaffine claim `cl`, the state before the output holds the stack of a
level-0 tuple of the list satisfying `cl` (from `colB6`), with `Inv` and no output. -/
def DescProg6 (Φ : Phases) (descX : XIR) : Prop :=
  ∀ vk c π L x h, (schemeOf (prog6 Φ) P17 vk).Ex (fun _ x h ↦ (x, h)) c π L = some (x, h) → π.size = pz6 →
    ∀ cl : StackClaim6, cl.Multiaffine 22 → Whir.GWDc P17 cl h →
      ∃ U, Whir.Back cl h U ∧ Inv (preOut6 descX (extractorInput c π L)).M ∧
        (preOut6 descX (extractorInput c π L)).o = #[] ∧
        HeapHolds (preOut6 descX (extractorInput c π L)).M (Whir.decD U)

/-- **The length fact** (open, F-X8b-1): an accepted `S` proof of the composed scheme has `pz6` bytes. -/
def Len6 (Φ : Phases) : Prop :=
  ∀ vk c π L, isS π = true → ((schemeOf (prog6 Φ) P17 vk).V c π).runLog L = some true → π.size = pz6

/-- **`SFront6.descends`** from the descent program's fact. -/
theorem descends6 {Φ : Phases} {descX : XIR} (hD : DescProg6 Φ descX) {SGood TGood : Hdr → Stack → Prop}
    (vk : Digest) (c : Digest) (π : Proof) (L : Log) (x : List UInt8) (h : List Ev)
    (hE : (schemeOf (prog6 Φ) P17 vk).Ex (fun _ x h ↦ (x, h)) c π L = some (x, h)) (hl : π.size = pz6)
    (hG : G6 SGood TGood x h) :
    Inv (preOut6 descX (extractorInput c π L)).M ∧ (preOut6 descX (extractorInput c π L)).o = #[] ∧
      HeapHolds (preOut6 descX (extractorInput c π L)).M (pick6 (Whir.I6 P17) h) := by
  obtain ⟨hX, hR⟩ := hG
  obtain ⟨cl, hma, hgw, ht⟩ := RG.mem_cands hR
  obtain ⟨U, hU, hI, hO, hH⟩ := hD vk c π L x h hE hl cl hma hgw
  rw [pick6_eq_decD hX.1 ht hU]
  exact ⟨hI, hO, hH⟩

/-! ## `ext_eq6` and `Open6`'s extractor fields -/

section Assembly

variable {Φ : Phases} {SGood TGood : Hdr → Stack → Prop} (H : PhaseSpecs Φ Whir.I6 SGood TGood)
  (HG : Stmt.openGoodC Whir.GWDc Φ.whir) (hF : PhasesFollow Φ P17) {VS : Shape → SProg}
  (X : ∀ vk, Ext6 (schemeOf (prog6 Φ) P17 vk) (Rel (accV (VS P17) vk)) (G6 SGood TGood))

/-- **`SFront6`** for `kcertAsmG`: `len`, `goodL`, `descends` (`hdrTape`, `childFits`: X6a). -/
theorem sfront6 {descX : XIR} (hlen : Len6 Φ) (hD : DescProg6 Φ descX) (vk : Digest) :
    SFront6 (kcertAsmG H HG hF vk (X vk)) (Whir.I6 P17) descX (G6 SGood TGood) :=
  SFront6.ofOpen (fun c π L hA ↦ hlen vk c π L hA.1 hA.2.2.2) (goodL6 H HG hF vk (X vk))
    (descends6 hD vk)

/-- **T8 `ext_eq6`** for `kcertAsmG` with the extraction map `ExtSpec6 (I6 P17)`. -/
theorem ext_eq6X {descX : XIR} (hX : ∀ vk, (X vk).ext = ExtSpec6 (Whir.I6 P17)) (hlen : Len6 Φ)
    (hD : DescProg6 Φ descX) (vk : Digest) : ExtEq6 (EX6 descX) (kcertAsmG H HG hF vk (X vk)) :=
  ext_eq6 _ (Whir.I6 P17) (hX vk) (sfront6 H HG hF X hlen hD vk)

include H HG hF in
/-- **`Open6.sound`** for `prog6 Φ` and the extractor `EX6 descX` (`sound_asmG`). -/
theorem sound6X {descX : XIR} (hX : ∀ vk, (X vk).ext = ExtSpec6 (Whir.I6 P17)) (hlen : Len6 Φ)
    (hD : DescProg6 Φ descX) :
    ∀ vk, ∃ K : KCert (schemeOf (prog6 Φ) P17 vk) (Rel (accV (VS P17) vk)),
      Scheme.εFS K ≤ (2 : ℝ≥0)⁻¹ ^ 128 ∧ ExtEq6 (EX6 descX) K :=
  sound_asmG H HG hF X (ext_eq6X H HG hF X hX hlen hD)

include H HG hF in
/-- **The extractor's fields of `Open6`** at the descent `descX6 Lv fin`: `sound` (with `kcertAsmG`), `wBranch`,
`computes` (fuel `2^47 + 8192·t`), `size` (`≤ progCap`), from the descent's structural and size budgets (X7a) and
the open facts `Len6`, `DescProg6`. -/
theorem open6X {Lv : ℕ → LevelX} {fin : XIR} (hX : ∀ vk, (X vk).ext = ExtSpec6 (Whir.I6 P17))
    (hlen : Len6 Φ) (hD : DescProg6 Φ (descX6 Lv fin)) (hL : ∀ i < 3, LevelOk i (Lv i))
    (hf : PartOk fin finCap) (hS : ∀ i < 3, LevelSz i (Lv i)) (hfs : sizeIR fin ≤ finSz) :
    (∀ vk, ∃ K : KCert (schemeOf (prog6 Φ) P17 vk) (Rel (accV (VS P17) vk)),
      Scheme.εFS K ≤ (2 : ℝ≥0)⁻¹ ^ 128 ∧ ExtEq6 (EX6 (descX6 Lv fin)) K) ∧
    (∀ c π L, isS π = false → EX6 (descX6 Lv fin) c π L = RecursionFast.WitnessSending.decode π) ∧
    Computes (extX6 (descX6 Lv fin)) (EX6 (descX6 Lv fin)) fuel6 ∧
    (extX6 (descX6 Lv fin)).body.size ≤ progCap :=
  ⟨sound6X H HG hF X hX hlen hD, wBranch6 _, computes6_descX6 hL hf, size_extX6 (sizeIR_descX6_le hS hfs)⟩

end Assembly

/-- W1's opening provides `HG` for phases whose opening is the deployed one. -/
theorem openGoodC_W1 : Stmt.openGoodC Whir.GWDc (whirAt Whir.whirP) := Whir.openGood_W1C

end Lvm6.X
