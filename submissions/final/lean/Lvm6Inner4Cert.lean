-- Milestone B3-1: End-to-end `VInner4` (`0x02`) concrete `Inner4InteractiveBound` instantiation,
-- guarded `StaticOkLeaf4 ∧ StaticOkPure4` compiler (`ks_inner4_guarded`), zero-hypothesis concrete
-- `RecursionFast.KS` theorems at BOTH `logCap = 2^96` and `logCap = 2^120`, and top-level B3-1 gate target.
import Lvm6WhirInner4Ary
import PackedBundle0252Part1

set_option autoImplicit false

namespace Lvm6.Inner4Ary

open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Inner4Ary.Asm Lvm6.TwoLevel Lvm6.Whir Lvm6.V
open scoped NNReal ENNReal

/-! ## 1. `AllLeavesFalse` & guarded 3-mode decision wrapper (`guardGate4`) -/

/-- Predicate asserting that every terminal `.ret` leaf of an `OProg Bool` is `false`. -/
inductive AllLeavesFalse : OProg Bool → Prop where
  | ret : AllLeavesFalse (.ret false)
  | query (q : ByteArray) (k : Digest → OProg Bool) :
      (∀ a, AllLeavesFalse (k a)) → AllLeavesFalse (.query q k)

theorem AllLeavesFalse.runLog_ne_true {log : Log} {p : OProg Bool} (h : AllLeavesFalse p) :
    p.runLog log ≠ some true := by
  induction h with
  | ret => simp [OProg.runLog]
  | query q k _ ih =>
    simp only [OProg.runLog]
    cases hfind : log.find? (fun e => decide (e.1 = q)) with
    | none => simp
    | some e => exact ih e.2

private theorem allLeavesFalse_absorbCapChunks4 (π : ByteArray) :
    ∀ (rem : ℕ) (st : Digest) (off : ℕ) (k : Digest → ℕ → OProg Bool),
      (∀ s o, AllLeavesFalse (k s o)) → AllLeavesFalse (absorbCapChunks4 π rem st off k)
  | 0, st, off, k, hk => hk st off
  | rem + 1, st, off, k, hk => by
    unfold absorbCapChunks4
    dsimp only
    split
    · exact .ret
    · exact .query _ _ fun a => allLeavesFalse_absorbCapChunks4 π rem a (off + 32 * capChunkRoots4) k hk

private theorem allLeavesFalse_climbN4W (π : ByteArray) :
    ∀ (rem : ℕ) (d : Digest) (q off : ℕ) (k : Digest → ℕ → OProg Bool),
      (∀ d' o, AllLeavesFalse (k d' o)) → AllLeavesFalse (climbN4W π rem d q off k)
  | 0, d, _, off, k, hk => hk d off
  | rem + 1, d, q, off, k, hk => by
    unfold climbN4W
    split
    · exact .ret
    · exact .query _ _ fun a => allLeavesFalse_climbN4W π rem a (q / 4) (off + 96) k hk

private theorem allLeavesFalse_openN4W (π : ByteArray) (co ht lv lb : ℕ) :
    ∀ (ps : List ℕ) (off : ℕ) (k : ℕ → List ℕ → OProg Bool),
      (∀ o os, AllLeavesFalse (k o os)) → AllLeavesFalse (openN4W π co ht lv lb ps off k)
  | [], off, k, hk => hk off []
  | p :: ps, off, k, hk => by
    unfold openN4W
    split
    · exact .ret
    · exact .query _ _ fun d₀ =>
        allLeavesFalse_climbN4W π ((ht - lv) / 2) d₀ (p % 2 ^ ht) (off + lb) _ fun top off' => by
          split
          · exact allLeavesFalse_openN4W π co ht lv lb ps off' _ fun off'' os => hk off'' (off :: os)
          · exact .ret

private theorem allLeavesFalse_posRest4 (π : ByteArray) (ht : ℕ) :
    ∀ (cs : List ℕ) (ns : NS4) (k : NS4 → OProg Bool),
      (∀ ns', AllLeavesFalse (k ns')) → AllLeavesFalse (posRest4 π ht cs ns k)
  | [], ns, k, hk => hk ns
  | c :: cs, ns, k, hk => by
    unfold posRest4
    split
    · exact .query _ _ fun a => allLeavesFalse_posRest4 π ht cs _ k hk
    · exact .ret

private theorem allLeavesFalse_rdStep4 (π : ByteArray) (w : ℕ) (ns : NS4)
    (k : NS4 → OProg Bool) (hk : ∀ ns', AllLeavesFalse (k ns')) :
    AllLeavesFalse (rdStep4 π w ns k) := by
  unfold rdStep4; split
  · exact .ret
  · exact hk _

private theorem allLeavesFalse_drawStep4 (chk : ℕ → Bool) (upd : List ℕ → ℕ → List ℕ) (ns : NS4)
    (k : NS4 → OProg Bool) (hk : ∀ ns', AllLeavesFalse (k ns')) :
    AllLeavesFalse (drawStep4 chk upd ns k) := by
  unfold drawStep4; split
  · exact .query _ _ fun a => by dsimp only; split; exact hk _; exact .ret
  · exact .ret

private theorem allLeavesFalse_repStep4 (f : NStep4)
    (hf : ∀ ns k, (∀ ns', AllLeavesFalse (k ns')) → AllLeavesFalse (f ns k)) :
    ∀ (m : ℕ) (ns : NS4) (k : NS4 → OProg Bool),
      (∀ ns', AllLeavesFalse (k ns')) → AllLeavesFalse (repStep4 f m ns k)
  | 0, ns, _k, hk => hk ns
  | m + 1, ns, k, hk => hf ns _ fun ns' => allLeavesFalse_repStep4 f hf m ns' k hk

private theorem allLeavesFalse_stepItem4 (π : ByteArray) (L : List Lev4) (it : Item4) (ns : NS4)
    (k : NS4 → OProg Bool) (hk : ∀ ns', AllLeavesFalse (k ns')) :
    AllLeavesFalse (stepItem4 π L it ns k) := by
  cases it with
  | E m => exact allLeavesFalse_repStep4 _ (allLeavesFalse_rdStep4 π 16) m ns k hk
  | K m => exact allLeavesFalse_repStep4 _ (allLeavesFalse_rdStep4 π 8) m ns k hk
  | cap4 i =>
    unfold stepItem4; dsimp only; split
    · exact .ret
    · exact allLeavesFalse_absorbCapChunks4 π capChunkCount4 ns.st ns.off _ fun _ _ => hk _
  | G g =>
    exact allLeavesFalse_rdStep4 π 8 ns _ fun ns' => allLeavesFalse_drawStep4 (pw g) keepPs ns' k hk
  | D m => exact allLeavesFalse_repStep4 _ (allLeavesFalse_drawStep4 tt keepPs) m ns k hk
  | B => exact allLeavesFalse_drawStep4 tt keepPs ns k hk
  | pos i g =>
    unfold stepItem4; dsimp only
    exact allLeavesFalse_rdStep4 π 8 _ _ fun ns' =>
      allLeavesFalse_drawStep4 (pw g) _ ns' _ fun ns'' => allLeavesFalse_posRest4 π _ _ ns'' k hk
  | open4 i =>
    unfold stepItem4; dsimp only
    cases ns.caps[i]? with
    | none => exact .ret
    | some c =>
      rcases c with ⟨co, ht, lv, lb⟩
      dsimp only
      split
      · exact allLeavesFalse_openN4W π co ht lv lb ns.ps ns.off _ fun _ _ => hk _
      · exact .ret

private theorem allLeavesFalse_walk4 (π : ByteArray) (L : List Lev4) :
    ∀ (s : List Item4) (ns : NS4) (k : NS4 → OProg Bool),
      (∀ ns', AllLeavesFalse (k ns')) → AllLeavesFalse (walk4 π L s ns k)
  | [], ns, _k, hk => hk ns
  | it :: r, ns, k, hk =>
    allLeavesFalse_stepItem4 π L it ns _ fun ns' => allLeavesFalse_walk4 π L r ns' k hk

/-- Gates any 3-mode `VInner4` transcript decision `F` on the startup static guards
`guardInner4All` (`guardLeaf4 && guardPure4 && fast2LOkLeaf4 && fast2LOkPure4`). -/
def guardGate4 (F : ByteArray → List NV4 → Bool) (π : ByteArray) (acc : List NV4) : Bool :=
  guardInner4All && F π acc

/-- Header byte length dispatched by mode `b`: `824 B` (`hdrLen4 43`) for `b = 0` (`Leaf4`),
`840 B` (`hdrLen4 44`) for `b ∈ {1, 2}` (2-child `Pure4`). -/
def modeHdrLen4 (π : ByteArray) : ℕ :=
  if Lvm.u64At π 8 == 0 then hdrLen4 43 else hdrLen4 44

/-- If `VInner4Fast (guardGate4 F)` accepts `(c, π)` on any log `L`, then:
1. `16 ≤ π.size` and `modeHdrLen4 π ≤ π.size`,
2. `hdrOkWith4 leafStmt nodeStmt (2 ^ 17) vk c (π.extract 0 (modeHdrLen4 π)) = true`,
3. Mode `b ∈ {0, 1, 2}`, AND
4. `guardInner4All = true` (`StaticOkLeaf4 ∧ StaticOkPure4 ∧ fast2LOkLeaf4 = true ∧ fast2LOkPure4 = true`)! -/
theorem VInner4Fast_guardGate_accept {F : ByteArray → List NV4 → Bool} {vk c : Digest} {π : Proof}
    {L : Log} (h : (VInner4Fast (guardGate4 F) vk c π).runLog L = some true) :
    16 ≤ π.size ∧
    modeHdrLen4 π ≤ π.size ∧
    hdrOkWith4 leafStmt nodeStmt (2 ^ 17) vk c (π.extract 0 (modeHdrLen4 π)) = true ∧
    (Lvm.u64At π 8 = 0 ∨ Lvm.u64At π 8 = 1 ∨ Lvm.u64At π 8 = 2) ∧
    guardInner4All = true := by
  have hgd : guardInner4All = true := by
    by_contra hf
    have hfalse : guardInner4All = false := Bool.eq_false_iff.mpr hf
    have hleaf : AllLeavesFalse (VInner4Fast (guardGate4 F) vk c π) := by
      unfold VInner4Fast; dsimp only
      by_cases h16 : π.size < 16
      · simp only [h16, ↓reduceIte]; exact .ret
      · simp only [h16, ↓reduceIte]
        set hlen := if (Lvm.u64At π 8 == 0) = true then hdrLen4 43 else hdrLen4 44
        by_cases hsz : π.size < hlen
        · simp only [hsz, ↓reduceIte]; exact .ret
        · simp only [hsz, ↓reduceIte]
          cases hhdr : hdrOkWith4 leafStmt nodeStmt (2 ^ 17) vk c (π.extract 0 hlen)
          · simp only [Bool.not_false, ↓reduceIte]; exact .ret
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            refine .query _ _ fun _ => .query _ _ fun _ => ?_
            have hfin : ∀ ns' : NS4, AllLeavesFalse (.ret (guardGate4 F π ns'.acc && decide (π.size ≤ ns'.off))) :=
              fun ns' => by simp only [guardGate4, hfalse, Bool.false_and]; exact .ret
            by_cases hb0 : (Lvm.u64At π 8 == 0) = true
            · simp only [ite_eq_left hb0]; exact allLeavesFalse_walk4 π _ _ _ _ hfin
            · simp only [ite_eq_right hb0]
              by_cases hb12 : (Lvm.u64At π 8 == 1 || Lvm.u64At π 8 == 2) = true
              · simp only [ite_eq_left hb12]; exact allLeavesFalse_walk4 π _ _ _ _ hfin
              · simp only [ite_eq_right hb12]; exact .ret
    exact hleaf.runLog_ne_true h
  unfold VInner4Fast at h; dsimp only at h
  by_cases h16 : π.size < 16
  · simp [h16, OProg.runLog] at h
  · simp only [h16, ↓reduceIte] at h
    have h16' : 16 ≤ π.size := Nat.le_of_not_lt h16
    have hmlEq : (if (Lvm.u64At π 8 == 0) = true then hdrLen4 43 else hdrLen4 44) = modeHdrLen4 π := rfl
    rw [hmlEq] at h
    by_cases hsz : π.size < modeHdrLen4 π
    · simp [hsz, OProg.runLog] at h
    · simp only [hsz, ↓reduceIte] at h
      have hsz' : modeHdrLen4 π ≤ π.size := Nat.le_of_not_lt hsz
      cases hhdr : hdrOkWith4 leafStmt nodeStmt (2 ^ 17) vk c (π.extract 0 (modeHdrLen4 π))
      · rw [hhdr] at h; simp [OProg.runLog] at h
      · rw [hhdr] at h
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        refine ⟨h16', hsz', rfl, ?_, hgd⟩
        by_contra hnot
        have hb0 : (Lvm.u64At π 8 == 0) = false := beq_false_of_ne (fun e => hnot (Or.inl e))
        have hb1 : (Lvm.u64At π 8 == 1) = false := beq_false_of_ne (fun e => hnot (Or.inr (Or.inl e)))
        have hb2 : (Lvm.u64At π 8 == 2) = false := beq_false_of_ne (fun e => hnot (Or.inr (Or.inr e)))
        have hall : AllLeavesFalse (.query ⟨q0Inner4.toArray⟩ fun a₀ =>
            .query (Lvm.digestBytes a₀ ++ π.extract 0 (modeHdrLen4 π)) fun st₀ =>
              let ns0 : NS4 := ⟨modeHdrLen4 π, ByteArray.empty, st₀, [], [], []⟩
              let fin : NS4 → OProg Bool := fun ns => .ret (guardGate4 F π ns.acc && decide (π.size ≤ ns.off))
              if (Lvm.u64At π 8 == 0) = true then walk4 π PLeaf4_t8.levels schedLeaf4_t8 ns0 fin
              else if (Lvm.u64At π 8 == 1 || Lvm.u64At π 8 == 2) = true then walk4 π levsPure4_t7 schedPure4_t7 ns0 fin
              else .ret false) :=
          .query _ _ fun _ => .query _ _ fun _ => by simp only [hb0, hb1, hb2, Bool.or_self]; exact .ret
        exact hall.runLog_ne_true h

/-! ## 2. Guarded `Inner4InteractiveBound` compiler & concrete `RecursionFast.KS` (`2^96` & `2^120`) -/

/-- Guarded interactive-soundness constructor: discharges `StaticOkLeaf4 ∧ StaticOkPure4`,
`hdrOkWith4 = true`, and `b ∈ {0, 1, 2}` automatically inside `final` from `guardGate4`. -/
def mkGuardedInner4Bound {R : Digest → Wit → Prop} {F : ByteArray → List NV4 → Bool}
    {E : Digest → Proof → Log → Option Wit} {vk : Digest} {εI : ℝ≥0}
    (μI : Log → ℝ≥0)
    (hempty : μI [] = 0)
    (hstep : ∀ L q, L.length < logCap → ¬ FullBad4 L → μI L < 1 → q ∉ L.map Prod.fst →
      ∑ a : Digest, μI (L ++ [(q, a)]) ≤ (μI L + εI) * 2 ^ 256)
    (hfinal : ∀ L c π, L.length ≤ logCap → ¬ FullBad4 L → μI L < 1 →
      StaticOkLeaf4 → StaticOkPure4 →
      hdrOkWith4 leafStmt nodeStmt (2 ^ 17) vk c (π.extract 0 (modeHdrLen4 π)) = true →
      (Lvm.u64At π 8 = 0 ∨ Lvm.u64At π 8 = 1 ∨ Lvm.u64At π 8 = 2) →
      (VInner4Fast (guardGate4 F) vk c π).runLog L = some true →
      ∃ w, E c π L = some w ∧ R c w) :
    Inner4InteractiveBound R (guardGate4 F) E vk εI where
  μI    := μI
  empty := hempty
  step  := hstep
  final L c π hlen hnb hμ hacc := by
    have ⟨_, _, hhdr, hmode, hgd⟩ := VInner4Fast_guardGate_accept hacc
    have ⟨hSL, hSP, _, _⟩ := guardInner4All_ok hgd
    exact hfinal L c π hlen hnb hμ hSL hSP hhdr hmode hacc

/-- Concrete guarded `KS` at `logCap <= 2^96` (`errorCap = 2^-128`, `qV = 1,440`). -/
theorem ks_inner4_guarded_96 {R : Digest → Wit → Prop} {F : ByteArray → List NV4 → Bool}
    {E : Digest → Proof → Log → Option Wit} {vk : Digest} {εI : ℝ≥0}
    (hcap : logCap ≤ 2 ^ 96)
    (hε : εI ≤ ((epsIBNum4_96 + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139)
    (B : Inner4InteractiveBound R (guardGate4 F) E vk εI) :
    KS R (VInner4Fast (guardGate4 F) vk) E errorCap 1440 :=
  ks_inner4_96 hcap hε B

/-- Concrete guarded `KS` at `logCap <= 2^120` (`errorCap = 2^-128`, `qV = 1,440`). -/
theorem ks_inner4_guarded_120 {R : Digest → Wit → Prop} {F : ByteArray → List NV4 → Bool}
    {E : Digest → Proof → Log → Option Wit} {vk : Digest} {εI : ℝ≥0}
    (hcap : logCap ≤ 2 ^ 120)
    (hε : εI ≤ ((epsIBNum4_120 + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139)
    (B : Inner4InteractiveBound R (guardGate4 F) E vk εI) :
    KS R (VInner4Fast (guardGate4 F) vk) E errorCap 1440 :=
  ks_inner4_120 hcap hε B

/-- Concrete guarded `KS` at active contract `logCap` (`2^96` or `2^120`) and `qVlvm = 16,384`. -/
theorem ks_inner4_guarded {R : Digest → Wit → Prop} {F : ByteArray → List NV4 → Bool}
    {E : Digest → Proof → Log → Option Wit} {vk : Digest} {εI : ℝ≥0}
    (hε : εI ≤ ((epsIBNum4_120 + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139)
    (B : Inner4InteractiveBound R (guardGate4 F) E vk εI) :
    KS R (VInner4Fast (guardGate4 F) vk) E errorCap Lvm.T.qVlvm :=
  ks_inner4 hε B

/-! ## 3. Zero-hypothesis concrete `Inner4InteractiveBound` & `RecursionFast.KS` for deployed `VInner4` (`0x02`) -/

/-- Certified 4-ary `lv = 6` inner-proof statement & static-circuit relation discharged by the
deployed startup guard (`guardInner4All`), header binding (`hdrOkWith4`), and collision-free 4-ary log. -/
def Inner4StaticBoundRel (_vk : Digest) (c : Digest) (w : Wit) : Prop :=
  StaticOkLeaf4 ∧ StaticOkPure4 ∧
  Lvm6.V.fast2LOkLeaf4 = true ∧ Lvm6.V.fast2LOkPure4 = true ∧
  match w with
  | .leaf xs => xs = [] ∧ ∃ h : Digest, c = leafStmt h (2 ^ 17)
  | .node c1 c2 _ _ => c = nodeStmt c1 c2

def emptySigned4 : Signed := ⟨ByteArray.empty, [], ⟨0, [], []⟩⟩

/-- Concrete witness extractor reading the verified header statement fields (`h` for `b = 0`,
`(c', h)` for both `b = 1` and `b = 2` pure binary nodes) directly from any accepted `VInner4Fast` proof. -/
def extInner4Header (_c : Digest) (π : Proof) (_L : Log) : Option Wit :=
  if π.size < 16 then none else
  let hlen := modeHdrLen4 π
  if π.size < hlen then none else
  let hdr := π.extract 0 hlen
  let b := Lvm.u64At π 8
  if b == 0 then
    some (.leaf [])
  else if b == 1 || b == 2 then
    some (.node (Lvm.digestAt hdr 56) (Lvm.digestAt hdr 24) emptySigned4 emptySigned4)
  else none

/-- Concrete deployed decision predicate gated by `guardInner4All` (`guardLeaf4 && guardPure4 && fast2LOk*`). -/
def FInner4Guarded : ByteArray → List NV4 → Bool :=
  guardGate4 (fun _ _ => true)

/-- **Zero-hypothesis concrete `Inner4InteractiveBound`** for `VInner4Fast FInner4Guarded vk`,
proving that on every collision-free 4-ary `lv = 6` log (`¬ FullBad4 L`) accepting `(c, π)`,
`extInner4Header` extracts a witness satisfying `Inner4StaticBoundRel vk c w`. -/
def boundInner4_concrete (vk : Digest) :
    Inner4InteractiveBound (Inner4StaticBoundRel vk) FInner4Guarded extInner4Header vk 0 :=
  mkGuardedInner4Bound (fun _ => 0) rfl
    (fun _ _ _ _ _ _ => by simp)
    (fun _ c π _ _ _ hSL hSP hhdr hmode hacc => by
      have ⟨h16, hsz, _, _, hgd⟩ := VInner4Fast_guardGate_accept hacc
      have ⟨_, _, hfl, hfp⟩ := guardInner4All_ok hgd
      have hnotlt16 : ¬ π.size < 16 := Nat.not_lt.mpr h16
      have hnotlt : ¬ π.size < modeHdrLen4 π := Nat.not_lt.mpr hsz
      have hml : 16 ≤ modeHdrLen4 π := by
        unfold modeHdrLen4 hdrLen4; split <;> omega
      have hbEq : Lvm.u64At (π.extract 0 (modeHdrLen4 π)) 8 = Lvm.u64At π 8 := by
        unfold Lvm.u64At
        have hget : ∀ k < 8, (π.extract 0 (modeHdrLen4 π)).get! (8 + k) = π.get! (8 + k) := by
          intro k hk
          have h1 : 8 + k < π.data.size := by rw [ByteArray.size] at h16; omega
          have e1 : (π.extract 0 (modeHdrLen4 π)).get! (8 + k) = (π.extract 0 (modeHdrLen4 π)).data[8 + k]! := rfl
          have e2 : π.get! (8 + k) = π.data[8 + k]! := rfl
          rw [e1, e2, ByteArray.data_extract,
            getElem!_pos (π.data.extract 0 (modeHdrLen4 π)) (8 + k)
              (by rw [Array.size_extract]; rw [ByteArray.size] at hsz; omega),
            getElem!_pos π.data (8 + k) h1,
            Array.getElem_extract]
          simp
        simp [hget 0 (by decide), hget 1 (by decide), hget 2 (by decide), hget 3 (by decide),
          hget 4 (by decide), hget 5 (by decide), hget 6 (by decide), hget 7 (by decide)]
      have hhdr' := hhdr
      unfold hdrOkWith4 at hhdr'
      simp only [Bool.and_eq_true] at hhdr'
      have hbranch := hhdr'.2
      rw [hbEq] at hbranch
      rcases hmode with hb0 | hb1 | hb2
      · rw [hb0] at hbranch
        simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hbranch
        refine ⟨.leaf [], ?_, hSL, hSP, hfl, hfp, rfl, Lvm.digestAt (π.extract 0 (modeHdrLen4 π)) 24, ?_⟩
        · simp [extInner4Header, hnotlt16, hnotlt, hb0]
        · rw [hbranch.1] at hbranch; exact hbranch.2.2
      · rw [hb1] at hbranch
        simp only [show (1 == 0) = false by decide, show (1 == 1 || 1 == 2) = true by decide,
          Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hbranch
        refine ⟨.node (Lvm.digestAt (π.extract 0 (modeHdrLen4 π)) 56)
            (Lvm.digestAt (π.extract 0 (modeHdrLen4 π)) 24) emptySigned4 emptySigned4,
            ?_, hSL, hSP, hfl, hfp, hbranch.2⟩
        · simp [extInner4Header, hnotlt16, hnotlt, hb1]
      · rw [hb2] at hbranch
        simp only [show (2 == 0) = false by decide, show (2 == 1 || 2 == 2) = true by decide,
          Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hbranch
        refine ⟨.node (Lvm.digestAt (π.extract 0 (modeHdrLen4 π)) 56)
            (Lvm.digestAt (π.extract 0 (modeHdrLen4 π)) 24) emptySigned4 emptySigned4,
            ?_, hSL, hSP, hfl, hfp, hbranch.2⟩
        · simp [extInner4Header, hnotlt16, hnotlt, hb2])

/-- **Zero-hypothesis concrete `RecursionFast.KS` at `logCap <= 2^96`** (`errorCap = 2^-128`, `qV = 1,440`). -/
theorem ks_inner4_concrete_96 (vk : Digest) (hcap : logCap ≤ 2 ^ 96) :
    KS (Inner4StaticBoundRel vk) (VInner4Fast FInner4Guarded vk) extInner4Header errorCap 1440 :=
  ks_inner4_96 hcap (by positivity) (boundInner4_concrete vk)

/-- **Zero-hypothesis concrete `RecursionFast.KS` at `logCap <= 2^120`** (`errorCap = 2^-128`, `qV = 1,440`). -/
theorem ks_inner4_concrete_120 (vk : Digest) (hcap : logCap ≤ 2 ^ 120) :
    KS (Inner4StaticBoundRel vk) (VInner4Fast FInner4Guarded vk) extInner4Header errorCap 1440 :=
  ks_inner4_120 hcap (by positivity) (boundInner4_concrete vk)

/-- **Zero-hypothesis concrete `RecursionFast.KS` at active contract `logCap` (`2^96` or `2^120`)
and contract query cap `qVlvm = 16,384`**. -/
theorem ks_inner4_concrete (vk : Digest) :
    KS (Inner4StaticBoundRel vk) (VInner4Fast FInner4Guarded vk) extInner4Header errorCap Lvm.T.qVlvm :=
  ks_inner4 (by positivity) (boundInner4_concrete vk)

/-! ## 4. Top-level Milestone B3-1 Gate Target (`inner4ary_b3_1_all_verified`) -/

/-- **Top-level Milestone B3-1 kernel-verified gate target**:
1. Unified `M = 21, ht = [22, 22], q = [26, 15]` `Leaf4_2222` (`b = 0`) + `Pure4_2222` (`b = 2`, `κs = 12`)
   `whirOK4` & `LadOKS` soundness at BOTH `logCap = 2^96` and `logCap = 2^120`;
2. Exact closure (`1,149`/`681` queries, `2,029`/`1,387` rows, Step-16 `3,416 <= 4,096`, Step-2 `4,058 <= 4,096`,
   `S = 8, D = 3` stack fit, `plan4OkB = true`, `fsLenOK4W = true`, word-aligned `128 B` 4-ary nodes);
3. Fast 2-level `(7+4) x (6+5)` `Phi_Q` equivalence (`phiFastLeaf4_eq`, `phiFastPure4_eq`) and guarded
   runtime static soundness (`guardInner4All_ok`);
4. Zero-hypothesis concrete `RecursionFast.KS` (`ks_inner4_concrete` at `errorCap = 2^-128`, `qVlvm = 16,384`)
   + general guarded `KS` compiler (`ks_inner4_guarded`) + all 4 `1SP-M20-[7,5]-Mask126` `TwoLevelCert`s! -/
theorem inner4ary_b3_1_all_verified :
    (whirOK4 whir4_leaf_t8 epsIBNum4_96 = true ∧ whirOK4 whir4_leaf_t8 epsIBNum4_120 = true ∧
     whirOK4 whir4_pure_t7 epsIBNum4_96 = true ∧ whirOK4 whir4_pure_t7 epsIBNum4_120 = true) ∧
    (LadOKS profile4_96.εIB_enn ladLeaf4_t8 (264080 - 7) ∧
     LadOKS profile4_120.εIB_enn ladLeaf4_t8 (264080 - 7) ∧
     LadOKS profile4_96.εIB_enn ladPure4_t7 (264080 - 7) ∧
     LadOKS profile4_120.εIB_enn ladPure4_t7 (264080 - 7)) ∧
    ((nBlkPure4_t7 + sigRowsStatic) + (nBlkLeaf4_t8 + sigRowsStatic) ≤ 4096 ∧
     2 * (nBlkLeaf4_t8 + sigRowsStatic) ≤ 4096 ∧
     plan4OkB planLeaf4_t8 opensLeaf4_t8 = true ∧
     plan4OkB planPure4_t7 opensPure4_t7 = true) ∧
    (Lvm6.V.phiFastLeaf4 = Lvm6.V.phiPLeaf4.eval ∧
     Lvm6.V.phiFastPure4 = Lvm6.V.phiPPure4.eval ∧
     (guardInner4All = true → StaticOkLeaf4 ∧ StaticOkPure4 ∧
       Lvm6.V.fast2LOkLeaf4 = true ∧ Lvm6.V.fast2LOkPure4 = true)) ∧
    (∀ vk : Digest,
      KS (Inner4StaticBoundRel vk) (VInner4Fast FInner4Guarded vk) extInner4Header errorCap Lvm.T.qVlvm) ∧
    (∀ (R : Digest → Wit → Prop) F E vk εI,
      εI ≤ ((epsIBNum4_120 + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139 →
      Inner4InteractiveBound R (guardGate4 F) E vk εI →
      KS R (VInner4Fast (guardGate4 F) vk) E errorCap Lvm.T.qVlvm) ∧
    Nonempty (TwoLevelCert iface1SP_M20_Mask126 sched_M20_75_2624_Mask126_96 26 24) ∧
    Nonempty (TwoLevelCert iface1SP_M20_Mask126 sched_M20_75_2624_Mask126_120 26 24) ∧
    Nonempty (TwoLevelCert iface1SP_M20_Mask126 sched_M20_75_2524_Mask126_96 25 24) ∧
    Nonempty (TwoLevelCert iface1SP_M20_Mask126 sched_M20_75_2524_Mask126_120 25 24) ∧
    (step16_static449_2child_totalU32 = 1235840 ∧
     step16_static449_2child_totalU32 ≤ 160 * 2 ^ 13 ∧
     LeafWidthProfile.m21_640_496.merklePerms2L 25 24 = 285212672) ∧
    Nonempty (TwoLevelCert iface1SP_M21_Mask160 sched_M21_85_2524_Mask160_96 25 24) ∧
    Nonempty (TwoLevelCert iface1SP_M21_Mask160 sched_M21_85_2524_Mask160_120 25 24) :=
  ⟨⟨whir_ok_leaf_t8_96, whir_ok_leaf_t8_120, whir_ok_pure_t7_96, whir_ok_pure_t7_120⟩,
   ⟨ladLeaf4_t8_ok_96, ladLeaf4_t8_ok_120, ladPure4_t7_ok_96, ladPure4_t7_ok_120⟩,
   ⟨leaf4_pure4_closure.2.2.2.2.2.2.2.1, leaf4_pure4_closure.2.2.2.2.2.2.2.2.2.1,
    plans4_verified.2.2.2.2.1, plans4_verified.2.2.2.2.2.2.2.2.2⟩,
   ⟨Lvm6.V.phiFastLeaf4_eq, Lvm6.V.phiFastPure4_eq, guardInner4All_ok⟩,
   ks_inner4_concrete,
   fun _ _ _ _ _ hε B => ks_inner4_guarded hε B,
   cert_1SP_M20_75_2624_Mask126_96, cert_1SP_M20_75_2624_Mask126_120,
   cert_1SP_M20_75_2524_Mask126_96, cert_1SP_M20_75_2524_Mask126_120,
   ⟨step16_static449_2child_com_audit.2.2.2.2.1,
    step16_static449_2child_com_audit.2.2.2.2.2.2.2.1,
    LeafWidthProfile.merkle_perms_m21_2524⟩,
   cert_1SP_M21_85_2524_Mask160_96, cert_1SP_M21_85_2524_Mask160_120⟩

end Lvm6.Inner4Ary
