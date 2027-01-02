-- Computable `FE2` (`m2B`) verifier twin of `FROB6` (`frobEnd6` + `batchOnly6S`) for `every` (`M = 22`).
-- No `Dup.pushR` (both tree and sponge bit claims sit on the same committed stack `q`).
import Lvm6AsmFrob6
import Lvm6VM2W

set_option autoImplicit false

namespace Lvm6.V.Frob6

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ring Lvm6.FrobK Lvm6.QC.Frob6 Lvm6.AsmFrob6 Lvm6.V
open Finset

/-! ## Fast `m2B` coefficient helpers -/

private theorem m2B_eq_mul : m2B = (· * ·) := funext₂ m2B_mul

/-- `cfListF` on `m2B`. -/
def cfListB : List FE2 → List FE2
  | [] => [1]
  | lam :: ls =>
      let L := cfListB ls
      L ++ List.zipWith m2B (frobPowsF L.length lam) L

theorem cfListB_eq : ∀ ls, cfListB ls = cfListF ls
  | [] => rfl
  | lam :: ls => by
      simp only [cfListB, cfListF, cfListB_eq ls, m2B_eq_mul]

/-- `upsF` on `FE2.mulK` (already `K × E2` word multiplication). -/
def upsFB (ws : List FE2) : List FE2 := upsF ws

/-- `List.zipWith (· * ·)` on `m2B`. -/
def zipMulB (a b : List FE2) : List FE2 := List.zipWith m2B a b

theorem zipMulB_eq (a b : List FE2) : zipMulB a b = List.zipWith (· * ·) a b := by
  simp only [zipMulB, m2B_eq_mul]

/-! ## Bit claims and the Frobenius stack claim in `FE2` -/

/-- A bit-linear claim (`Lvm6.BitClaim`) in the word field. -/
structure BitClaimF where
  pt : List FE2
  om : List FE2
  v : FE2

/-- Its decoding in `E2`. -/
def BitClaimF.dec (c : BitClaimF) : BitClaim :=
  ⟨c.pt.map FE2.toE2, c.om.map FE2.toE2, FE2.toE2 c.v⟩

/-- Ring weight over `ringWeightB` (whole stack): `x ↦ Σ_k cf_k · eq(pt^(2^k), x)`. -/
def ringWFnB (pt cf : List FE2) : List FE2 → FE2 :=
  fun x ↦ m2B (eqEvalF [] (x.drop pt.length)) (ringWeightB pt (x.take pt.length) cf)

private theorem eqPt_take' (a b : List E2) : eqPt a (b.take a.length) = eqPt a b := by
  unfold eqPt
  congr 1
  induction a generalizing b with
  | nil => simp
  | cons x a ih =>
    cases b with
    | nil => simp
    | cons y b => simp [ih]

theorem toE2_ringWFnB (pt cf : List FE2) (x : List E2) :
    FE2.toE2 (ringWFnB pt cf (x.map FE2.ofE2)) =
      ∑ k ∈ range cf.length, FE2.toE2 (cf.getD k 0) * eqPt ((pt.map FE2.toE2).map (frobE2 k)) x := by
  have h1 : FE2.toE2 (eqEvalF [] ((x.map FE2.ofE2).drop pt.length)) = 1 := by
    simp [eqEvalF]
  rw [ringWFnB, m2B_mul, ringWeightB_eq, toE2_mul', h1, one_mul, toE2_ringWeight, ringWeight_eqPt,
    List.length_map]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h2 := eqPt_take' ((pt.map FE2.toE2).map (frobE2 k)) x
  rw [List.length_map, List.length_map] at h2
  rw [← toE2_getD, List.map_take, map_toE2_ofE2, h2]

/-- The two 64-element coefficient lists `(cf ⊙ ups(omT), cf ⊙ φ^k(μ) ⊙ ups(omS))` built once per claim. -/
def frobCoefsFB (omT omS : List FE2) (μ : FE2) (rl : List (FE2 × FE2)) : List FE2 × List FE2 :=
  let cf := cfListB (rl.map Prod.snd)
  (zipMulB cf (upsFB omT), zipMulB (zipMulB cf (frobPowsF 64 μ)) (upsFB omS))

/-- **The merged Frobenius stack claim in `FE2`** (no `Dup.pushR`, coefficients precomputed once). -/
def frobClaimFB (tr sp : BitClaimF) (μ : FE2) (rl : List (FE2 × FE2)) : FClaim :=
  let cf := frobCoefsFB tr.om sp.om μ rl
  ⟨fun x ↦ ringWFnB tr.pt cf.1 x + ringWFnB sp.pt cf.2 x, valFoldF 64 rl (tr.v + m2B μ sp.v)⟩

private theorem getD_zipWith_mulF : ∀ (a b : List FE2) (k : ℕ), k < a.length → k < b.length →
    (List.zipWith (· * ·) a b).getD k 0 = a.getD k 0 * b.getD k 0
  | [], _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | _ :: _, [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _ :: _, 0, _, _ => rfl
  | _ :: a, _ :: b, k + 1, h1, h2 => by
      rw [List.zipWith_cons_cons, List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ]
      exact getD_zipWith_mulF a b k (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)

private theorem getD_map_rangeF (f : ℕ → E2) {n k : ℕ} (hk : k < n) :
    ((List.range n).map f).getD k 0 = f k := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_range hk]

/-- **`frobClaimFB` decodes to `(frobBundle ...).claim`.** -/
theorem frobClaimFB_dec (tr sp : BitClaimF) (μ : FE2) (rl : List (FE2 × FE2)) (hrl : rl.length = 6) :
    (frobClaimFB tr sp μ rl).dec =
      (frobBundle tr.dec.pt tr.dec.om tr.dec.v sp.dec.pt sp.dec.om sp.dec.v
        (FE2.toE2 μ) (rl.map fun p ↦ (FE2.toE2 p.1, FE2.toE2 p.2))).claim := by
  have hcfE : (cfListF (rl.map Prod.snd)).map FE2.toE2 =
      (List.range 64).map (cfL ((rl.map fun p ↦ (FE2.toE2 p.1, FE2.toE2 p.2)).map Prod.snd)) := by
    rw [toE2_cfListF, List.length_map, hrl]
    simp only [List.map_map, Function.comp_def]
    rfl
  have hcfLen : (cfListF (rl.map Prod.snd)).length = 64 := by
    have h := congrArg List.length hcfE; simpa using h
  have huTE : (upsF tr.om).map FE2.toE2 =
      (List.range 64).map (ups fun j ↦ (tr.om.map FE2.toE2).getD j 0) := by
    rw [toE2_upsF]
    refine List.map_congr_left fun k _ ↦ ?_
    simp only [ups, upsT]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases tr.om[j]? <;> simp
  have huTLen : (upsF tr.om).length = 64 := by
    have h := congrArg List.length huTE; simpa using h
  have huSE : (upsF sp.om).map FE2.toE2 =
      (List.range 64).map (ups fun j ↦ (sp.om.map FE2.toE2).getD j 0) := by
    rw [toE2_upsF]
    refine List.map_congr_left fun k _ ↦ ?_
    simp only [ups, upsT]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases sp.om[j]? <;> simp
  have huSLen : (upsF sp.om).length = 64 := by
    have h := congrArg List.length huSE; simpa using h
  have hfpE : (frobPowsF 64 μ).map FE2.toE2 = (List.range 64).map (fun k ↦ frobE2 k (FE2.toE2 μ)) :=
    toE2_frobPowsF 64 μ
  have hfpLen : (frobPowsF 64 μ).length = 64 := by
    have h := congrArg List.length hfpE; simpa using h
  apply Prod.ext
  · funext x
    show FE2.toE2 (ringWFnB tr.pt (frobCoefsFB tr.om sp.om μ rl).1 (x.map FE2.ofE2) +
        ringWFnB sp.pt (frobCoefsFB tr.om sp.om μ rl).2 (x.map FE2.ofE2)) = _
    rw [toE2_add', toE2_ringWFnB, toE2_ringWFnB]
    simp only [frobCoefsFB, cfListB_eq, upsFB, zipMulB_eq]
    have hlen1 : (List.zipWith (· * ·) (cfListF (rl.map Prod.snd)) (upsF tr.om)).length = 64 := by
      simp [hcfLen, huTLen]
    have hlen2 : (List.zipWith (· * ·)
        (List.zipWith (· * ·) (cfListF (rl.map Prod.snd)) (frobPowsF 64 μ)) (upsF sp.om)).length = 64 := by
      simp [hcfLen, hfpLen, huSLen]
    rw [hlen1, hlen2, ← Finset.sum_add_distrib]
    unfold frobBundle FrobB.claim
    dsimp only
    rw [FrobB.halves_C0 _ _ (by simp [FrobB.merge, sliceB, hrl])]
    simp only [FrobB.merge, sliceB, BitClaimF.dec]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk64 : k < 64 := Finset.mem_range.mp hk
    have hcfk : FE2.toE2 ((cfListF (rl.map Prod.snd)).getD k 0) =
        cfL ((rl.map fun p ↦ (FE2.toE2 p.1, FE2.toE2 p.2)).map Prod.snd) k := by
      rw [toE2_getD, hcfE, getD_map_rangeF _ hk64]
    have huTk : FE2.toE2 ((upsF tr.om).getD k 0) = ups (fun j ↦ (tr.om.map FE2.toE2).getD j 0) k := by
      rw [toE2_getD, huTE, getD_map_rangeF _ hk64]
    have huSk : FE2.toE2 ((upsF sp.om).getD k 0) = ups (fun j ↦ (sp.om.map FE2.toE2).getD j 0) k := by
      rw [toE2_getD, huSE, getD_map_rangeF _ hk64]
    have hfpk : FE2.toE2 ((frobPowsF 64 μ).getD k 0) = frobE2 k (FE2.toE2 μ) := by
      rw [toE2_getD, hfpE, getD_map_rangeF _ hk64]
    rw [getD_zipWith_mulF _ _ k (by omega) (by omega),
      getD_zipWith_mulF _ _ k (by simp [hcfLen, hfpLen]; omega) (by omega),
      getD_zipWith_mulF _ _ k (by omega) (by omega),
      toE2_mul', toE2_mul', toE2_mul', hcfk, huTk, huSk, hfpk]
    ring
  · show FE2.toE2 (valFoldF 64 rl (tr.v + m2B μ sp.v)) =
      (frobBundle tr.dec.pt tr.dec.om tr.dec.v sp.dec.pt sp.dec.om sp.dec.v
        (FE2.toE2 μ) (rl.map fun p ↦ (FE2.toE2 p.1, FE2.toE2 p.2))).claim.2
    unfold frobBundle FrobB.claim
    rw [FrobB.halves_c, m2B_mul, toE2_valFoldF, toE2_add', toE2_mul']
    rfl

/-! ## Fast twins of `frobEnd6` and `batchOnly6S` -/

/-- Fast halving rounds in `FE2`. -/
def fFrobRounds : ℕ → VF (List (FE2 × FE2))
  | 0 => VF.pure []
  | n + 1 =>
      VF.bind fReadF fun R ↦
      VF.bind (fE2Sample 1) fun lam ↦
      VF.bind (fFrobRounds n) fun rl ↦
      VF.pure ((R, lam) :: rl)

theorem tw_frobRounds : ∀ n,
    TwinF (List.map fun p : FE2 × FE2 ↦ (FE2.toE2 p.1, FE2.toE2 p.2))
      (frobRoundsP n) (fFrobRounds n)
  | 0 => tw_pure rfl
  | n + 1 =>
      tw_bind tw_e2Read fun _ ↦
      tw_bind (tw_e2Sample 1) fun _ ↦
      tw_bind (tw_frobRounds n) fun _ ↦
      tw_pure rfl

theorem fFrobRounds_len : ∀ n π tr rl tr', fFrobRounds n π tr = some (rl, tr') → rl.length = n
  | 0, _, _, _, _, h => by
      simp only [fFrobRounds, VF.pure, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]; rfl
  | n + 1, π, tr, rl, tr', h => by
      simp only [fFrobRounds, VF.bind, VF.pure] at h
      cases h1 : fReadF π tr with
      | none => rw [h1] at h; cases h
      | some p1 =>
        rw [h1, Option.bind_some] at h
        cases h2 : fE2Sample 1 π p1.2 with
        | none => rw [h2] at h; cases h
        | some p2 =>
          rw [h2, Option.bind_some] at h
          cases h3 : fFrobRounds n π p2.2 with
          | none => rw [h3] at h; cases h
          | some p3 =>
            rw [h3] at h; simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
            rw [← h.1, List.length_cons, fFrobRounds_len n π p2.2 p3.1 p3.2 h3]

/-- **Fast `frobEnd6`** in `FE2` (returns `(μ, rl, fcl)`). -/
def fFrobEnd6B (tr sp : BitClaimF) : VF (FE2 × List (FE2 × FE2) × FClaim) :=
  VF.bind (fE2Sample 1) fun μ ↦
  VF.bind (fFrobRounds 6) fun rl ↦
  VF.pure (μ, rl, frobClaimFB tr sp μ rl)

/-- **`fFrobEnd6B` is a twin of `frobEnd6`.** -/
theorem tw_frobEnd6B (tr sp : BitClaimF) :
    TwinF (fun o : FE2 × List (FE2 × FE2) × FClaim ↦
        (FE2.toE2 o.1, o.2.1.map (fun p ↦ (FE2.toE2 p.1, FE2.toE2 p.2)), o.2.2.dec))
      (frobEnd6 tr.dec.pt tr.dec.om tr.dec.v sp.dec.pt sp.dec.om sp.dec.v)
      (fFrobEnd6B tr sp) := by
  rw [frobEnd6_eq]
  unfold frobEnd6P fFrobEnd6B
  refine tw_bind (tw_e2Sample 1) fun μ ↦ ?_
  intro π tr0
  change Option.Rel _ ((fFrobRounds 6 π tr0).bind fun r ↦
      VF.pure (μ, r.1, frobClaimFB tr sp μ r.1) π r.2)
    (replayP (VerifierProgram.bind (frobRoundsP 6) fun rl ↦ VerifierProgram.ret (FE2.toE2 μ, rl,
      (frobBundle tr.dec.pt tr.dec.om tr.dec.v sp.dec.pt sp.dec.om sp.dec.v (FE2.toE2 μ) rl).claim))
      (tr0.map (NV.val π)))
  rw [replayP_bind]
  have h := tw_frobRounds 6 π tr0
  rcases hf : fFrobRounds 6 π tr0 with _ | ⟨rl, tr1⟩ <;>
    rcases hr : replayP (frobRoundsP 6) (tr0.map (NV.val π)) with _ | ⟨rlE, trE⟩ <;>
    rw [hf, hr] at h
  · exact Option.Rel.none
  · cases h
  · cases h
  · cases h with
    | some h =>
      obtain ⟨hd, hrest⟩ := h
      dsimp only at hd hrest
      have hlen : rl.length = 6 := fFrobRounds_len 6 π tr0 rl tr1 hf
      simp only [Option.bind_some, VF.pure, replayP]
      refine Option.Rel.some ⟨?_, hrest⟩
      dsimp only
      refine Prod.ext rfl (Prod.ext hd ?_)
      rw [← hd]
      exact frobClaimFB_dec tr sp μ rl hlen

/-- `placeCFrob` on `FClaim`. -/
theorem placeCFrob_dec (fcl : FClaim) (st : List FClaim) :
    (placeCFrob fcl st).map FClaim.dec = placeCFrob fcl.dec (st.map FClaim.dec) := by
  simp only [placeCFrob, List.map_append, List.map_cons, List.map_take, List.map_drop]

/-- `batchF` on `m2B`. -/
def batchFB (lam : FE2) (cs : List FClaim) : FClaim :=
  let ps := powersF lam cs.length
  ⟨fun x ↦ (List.zipWith m2B ps (cs.map fun c ↦ c.f x)).sum,
   (List.zipWith m2B ps (cs.map (·.v))).sum⟩

private theorem foldl_add_eq_add_sum (acc : FE2) (l : List FE2) :
    l.foldl (· + ·) acc = acc + l.sum := by
  induction l generalizing acc with
  | nil => simp
  | cons x l ih => simp [ih, add_assoc]

private theorem dotF_eq_sum_zipWith (a b : List FE2) :
    dotF a b = (List.zipWith (· * ·) a b).sum := by
  unfold dotF
  rw [foldl_add_eq_add_sum, zero_add]

theorem batchFB_eq (lam : FE2) (cs : List FClaim) : batchFB lam cs = batchF lam cs := by
  simp only [batchFB, batchF, m2B_eq_mul, dotF_eq_sum_zipWith]

/-- **Fast `batchOnly6S`** in `FE2` (precomputes `powersF lam`, uses `m2B`). -/
def fBatchOnly6B (sh : Lvm6.Shape) (fcl : FClaim) (st : List FClaim) : VF FClaim :=
  VF.guard (decide (Lvm6.Params.admits ((sh.J₀ - 1) * sh.L₀) sh.gRing = true ∧ sh.gRing ≤ 64)) <|
  VF.bind (VF.bind fSample fun _ ↦ VF.pure ()) fun _ ↦
  VF.bind (fE2Sample sh.gRing) fun lam ↦
  VF.pure (batchFB lam (placeCFrob fcl st))

/-- **`fBatchOnly6B` is a twin of `batchOnly6S`.** -/
theorem tw_batchOnly6B (sh : Lvm6.Shape) (fcl : FClaim) (st : List FClaim) :
    TwinF FClaim.dec (batchOnly6S sh fcl.dec (st.map FClaim.dec)) (fBatchOnly6B sh fcl st) := by
  unfold batchOnly6S fBatchOnly6B
  rw [batchOnly6_eq]
  simp only [bind_assoc, pure_bind]
  refine tw_guard _ _ (by simp [batchOK]) ?_
  refine tw_bind (d := fun _ ↦ ()) (tw_sample fun _ ↦ tw_pure rfl) fun _ ↦ ?_
  refine tw_bind (tw_e2Sample sh.gRing) fun lam ↦ ?_
  refine tw_pure ?_
  rw [batchFB_eq, batchF_dec, placeCFrob_dec]

#print axioms frobClaimFB_dec
#print axioms tw_frobEnd6B
#print axioms tw_batchOnly6B

end Lvm6.V.Frob6
