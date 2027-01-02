-- Soundness, schedule-following, no-commit, and multiaffinity of `FROB6` (`frobEnd6` + `batchOnly6S`)
-- for `every` (`M = 22`).
-- * `frobEnd6` runs BEFORE `.B` at `ncard ≤ 1` (`DoomSpec` with `G 1`, escape `errG 1 1 ≤ εS`).
-- * `batchOnly6S` runs AFTER `.B` at `ncard ≤ sh.L₀` (`ringSpecU`-form list Spec with `G sh.gRing`,
--   escape `sh.L₀ · errG sh.gRing (sh.J₀ - 1) ≤ εI`).
import Lvm6QCFrob6
import Lvm6AsmRing
import Lvm6KBridge
import LvmE2VGkrSpec

set_option autoImplicit false

namespace Lvm6.AsmFrob6

open RecursionFast LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open Lvm Lvm.E2V Lvm6 Lvm6.Ring Lvm6.FrobK Lvm6.QC.Frob6 Lvm6.K
open Finset Polynomial
open scoped ENNReal

/-! ## Bit-linear claims (`BitClaim`) -/

/-- A bit-linear claim `Σ_{z<64} om_z · s_z(pt) = v` on a stack (`sliceB_holds_iff`). -/
structure BitClaim where
  pt : List E2
  om : List E2
  v : E2

/-- `BitClaim` holds on stack `q` iff its weighted sum of true bit slices equals `v`. -/
def BitClaim.Holds (M : ℕ) (c : BitClaim) (q : Stack) : Prop :=
  ∑ z ∈ range 64, c.om.getD z 0 *
    (∑ x : Fin (2 ^ M), Lvm6.eqPt c.pt (Lvm6.boolPt M x) * Lvm6.bitE (q x) z) = c.v

/-! ## Bridge between `Lvm6.QC.Frob6` programs and `e2Read` / `e2Sample` / `e2Sep` -/

/-- `n` halving rounds written with `e2Read` / `e2Sample 1`. -/
def frobRoundsP : ℕ → VerifierProgram (List (E2 × E2))
  | 0 => pure []
  | n + 1 => e2Read >>= fun R ↦ e2Sample 1 >>= fun lam ↦ frobRoundsP n >>= fun rl ↦ pure ((R, lam) :: rl)

theorem frobHalveProg_eq : ∀ n, frobHalveProg n = frobRoundsP n
  | 0 => rfl
  | n + 1 => by
      simp only [frobHalveProg, frobRoundsP, Whir.readF, Whir.chalE2, e2Read, e2Sample, bind_assoc, pure_bind]
      congr 1; funext R; congr 1; funext _; congr 1; funext c; congr 1; funext _
      rw [frobHalveProg_eq n]

/-- `frobEnd6` written with `e2Sample 1` and `frobRoundsP 6`. -/
noncomputable def frobEnd6P (tr sp : BitClaim) : VerifierProgram (E2 × List (E2 × E2) × StackClaim6) :=
  e2Sample 1 >>= fun μ ↦ frobRoundsP 6 >>= fun rl ↦
    pure (μ, rl, (frobBundle tr.pt tr.om tr.v sp.pt sp.om sp.v μ rl).claim)

theorem frobEnd6_eq (tr sp : BitClaim) :
    frobEnd6 tr.pt tr.om tr.v sp.pt sp.om sp.v = frobEnd6P tr sp := by
  simp only [frobEnd6, frobEnd6P, e2Sample, frobHalveProg_eq, bind_assoc, pure_bind]

/-- The static check for §6.5 batch-only (`[.B, .G sh.gRing]`): `admits ((sh.J₀ - 1) * sh.L₀) sh.gRing`
and `sh.gRing ≤ 64`. -/
def batchOK (sh : Shape) : Prop :=
  Lvm6.Params.admits ((sh.J₀ - 1) * sh.L₀) sh.gRing = true ∧ sh.gRing ≤ 64

instance (sh : Shape) : Decidable (batchOK sh) := by
  unfold batchOK; infer_instance

/-- **§6.5 batch-only program** (after `frobEnd6` has produced the single Frobenius `StackClaim6` `fcl`):
checks `batchOK sh`, binds (`.B`), draws `λ₀` at grind `sh.gRing`, and batches `placeCFrob fcl st`. -/
noncomputable def batchOnly6S (sh : Shape) (fcl : StackClaim6) (st : List StackClaim6) :
    VerifierProgram StackClaim6 :=
  VerifierProgram.require (batchOK sh) >>= fun _ ↦
    batchOnly6 sh.gRing fcl st >>= fun o ↦ pure o.2

/-- `batchOnly6` written with `e2Sep` and `e2Sample`. -/
theorem batchOnly6_eq (gRing : ℕ) (fcl : StackClaim6) (st : List StackClaim6) :
    batchOnly6 gRing fcl st =
      e2Sep >>= fun _ ↦ e2Sample gRing >>= fun lam ↦ pure (lam, Ring.batch lam (placeCFrob fcl st)) := by
  simp only [batchOnly6, Whir.chalE2, e2Sep, e2Sample, bind_assoc, pure_bind]

/-! ## Schedule-following and no-commit -/

theorem follows_e2Read : Follows e2Read [.rd] :=
  ⟨rfl, fun _ ↦ rfl⟩

theorem follows_e2Sample (g : ℕ) : Follows (e2Sample g) [.rd, .smp] :=
  Follows.bind' (o₁ := [.rd]) (o₂ := [.smp]) ⟨rfl, fun _ ↦ rfl⟩ fun _ ↦
    Follows.bind' (o₁ := [.smp]) (o₂ := []) ⟨rfl, fun _ ↦ rfl⟩ fun c ↦
      Follows.bind' (o₁ := []) (o₂ := []) (follows_require (powOK g c)) fun _ ↦ rfl

theorem follows_e2Sep : Follows e2Sep [.smp] :=
  ⟨rfl, fun _ ↦ rfl⟩

theorem follows_frobRoundsP : ∀ n, Follows (frobRoundsP n) (List.replicate n [.rd, .rd, .smp]).flatten
  | 0 => rfl
  | n + 1 => by
      have h : (List.replicate (n + 1) [Op.rd, .rd, .smp]).flatten =
          [.rd] ++ ([.rd, .smp] ++ ((List.replicate n [.rd, .rd, .smp]).flatten ++ [])) := by
        simp [List.replicate_succ]
      rw [h]
      exact Follows.bind' follows_e2Read fun _ ↦
        Follows.bind' (follows_e2Sample 1) fun _ ↦
          Follows.bind' (follows_frobRoundsP n) fun _ ↦ rfl

def frobEndItems : List Lvm6.V.Item := [.G 1] ++ Lvm6.rep 6 [.E 1, .G 1]

theorem frobEndOps (levs : List Lvm6.V.Lev) :
    opsOf levs frobEndItems = [.rd, .smp] ++ ((List.replicate 6 [.rd, .rd, .smp]).flatten ++ []) := by
  rfl

/-- **`frobEnd6` follows `[.G 1] ++ rep 6 [.E 1, .G 1]`.** -/
theorem frobEnd6_follows (levs : List Lvm6.V.Lev) (tr sp : BitClaim) :
    Follows (frobEnd6 tr.pt tr.om tr.v sp.pt sp.om sp.v) (opsOf levs frobEndItems) := by
  rw [frobEnd6_eq, frobEndOps]
  exact Follows.bind' (follows_e2Sample 1) fun _ ↦
    Follows.bind' (follows_frobRoundsP 6) fun _ ↦ rfl

/-- **`frobEnd6` commits nothing.** -/
theorem frobEnd6_nc (tr sp : BitClaim) :
    Lvm6.Stmt.noCommit (frobEnd6 tr.pt tr.om tr.v sp.pt sp.om sp.v) := fun _ _ hr ↦
  VerifierProgram.NoCommit.reach_commits ((frobEnd6_follows [] tr sp).noCommit fun ht w hm ↦ by
    rw [frobEndOps] at hm; simp [List.replicate_succ] at hm) hr

theorem batchOnlyOps (sh : Shape) :
    opsOf sh.levs [.B, .G sh.gRing] = [] ++ (([.smp] ++ ([.rd, .smp] ++ [])) ++ []) := by
  rfl

/-- **`batchOnly6S` follows `[.B, .G sh.gRing]`.** -/
theorem batchOnly6S_follows (sh : Shape) (fcl : StackClaim6) (st : List StackClaim6) :
    Follows (batchOnly6S sh fcl st) (opsOf sh.levs [.B, .G sh.gRing]) := by
  unfold batchOnly6S
  rw [batchOnly6_eq, batchOnlyOps]
  exact Follows.bind' (follows_require _) fun _ ↦
    Follows.bind' (Follows.bind' follows_e2Sep fun _ ↦
      Follows.bind' (follows_e2Sample sh.gRing) fun _ ↦ rfl) fun _ ↦ rfl

/-- **`batchOnly6S` commits nothing.** -/
theorem batchOnly6S_nc (sh : Shape) (fcl : StackClaim6) (st : List StackClaim6) :
    Lvm6.Stmt.noCommit (batchOnly6S sh fcl st) := fun _ _ hr ↦
  VerifierProgram.NoCommit.reach_commits ((batchOnly6S_follows sh fcl st).noCommit fun ht w hm ↦ by
    rw [batchOnlyOps] at hm; simp at hm) hr

/-! ## Multiaffinity -/

theorem frobBundle_ma (M : ℕ) (tr sp : BitClaim) (μ : E2) (rl : List (E2 × E2)) :
    (frobBundle tr.pt tr.om tr.v sp.pt sp.om sp.v μ rl).claim.Multiaffine M :=
  FrobB.MA.claim (FrobB.MA.halves rl
    (FrobB.MA.merge (sliceB_ma M tr.pt _ tr.v) (sliceB_ma M sp.pt _ sp.v) μ))

/-- **The claim returned by `frobEnd6` is multiaffine on `M` variables.** -/
theorem frobEnd6_ma (M : ℕ) (tr sp : BitClaim) :
    RetAll (fun o : E2 × List (E2 × E2) × StackClaim6 ↦ o.2.2.Multiaffine M)
      (frobEnd6 tr.pt tr.om tr.v sp.pt sp.om sp.v) := by
  rw [frobEnd6_eq]
  unfold frobEnd6P
  refine RetAll.bind (RetAll.of_forall (fun μ ↦ ?_) _)
  refine RetAll.bind (RetAll.of_forall (fun rl ↦ ?_) _)
  exact frobBundle_ma M tr sp μ rl

/-! ## Soundness of `frobEnd6` (`DoomSpec` at `ncard ≤ 1`, `G 1`) -/

section FrobSpec
variable {β : Type} [Finite β] {C : List Ev → Set β}

theorem gC1_eq_one : gC1 = 1 := rfl

open Classical in
/-- Halving rounds preserve doom (`n` rounds of `E(1), G(1)`, each escaping at `errG 1 1 ≤ εS`). -/
noncomputable def frobRoundsSpec6 (M : ℕ) (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ 1)
    (stk : β → Stack) (R : β → Prop) : (n : ℕ) → (b : FrobB) → b.n = 2 ^ n →
      Spec (frobRoundsP n) (Doomed C (fun q ↦ b.Holds M (stk q) ∧ R q))
        (fun rl h ↦ rl.length = n ∧ Doomed C (fun q ↦ (b.halves rl).Holds M (stk q) ∧ R q) h)
        Lvm.ASM.εS 0 0
  | 0, b, _ =>
      (Spec.ret (Post := fun (rl : List (E2 × E2)) h ↦ rl.length = 0 ∧
          Doomed C (fun q ↦ (b.halves rl).Holds M (stk q) ∧ R q) h) []).mono
        (fun _ h ↦ ⟨rfl, h⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  | n + 1, b, hn =>
      (e2ReadSpec (T := 0) hst (fun q ↦ b.Holds M (stk q) ∧ R q) zero_le).bind' fun Rv ↦
        (doomE2SampleSpec (εmax := Lvm.ASM.εS) (T := 0) hst hcard (g := 1)
          (fun q ↦ b.Holds M (stk q) ∧ R q)
          (fun lam q ↦ (b.halve Rv lam).Holds M (stk q) ∧ R q) (errG 1 1)
          (fun q hq ↦ esc_and (g := 1) (A := b.Holds M (stk q)) (R := R q)
            (A' := fun lam ↦ (b.halve Rv lam).Holds M (stk q)) (e := errG 1 1)
            (fun hb ↦ FrobB.halve_escape (by norm_num) M b
              (by rw [hn, pow_succ, Nat.mul_div_cancel _ (by norm_num : 0 < 2)]; exact Nat.mul_comm _ _)
              (stk q) Rv hb) hq) errG_c1).bind' fun lam ↦
          (frobRoundsSpec6 M hst hcard stk R n (b.halve Rv lam)
            (by rw [FrobB.halve_n, hn, pow_succ, Nat.mul_div_cancel _ (by norm_num)])).bind' fun rl ↦
            (Spec.ret (Post := fun (rl' : List (E2 × E2)) h ↦ rl'.length = n + 1 ∧
                Doomed C (fun q ↦ (b.halves rl').Holds M (stk q) ∧ R q) h) ((Rv, lam) :: rl)).mono
              (fun _ h ↦ ⟨by simp [h.1], h.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

open Classical in
/-- **`frobEnd6` transfers doom** on `ncard ≤ 1` (`G 1` for merge `μ` + 6 halvings `(R_i, λ_i)`). -/
noncomputable def frobEnd6Spec (M : ℕ) (hst : Stable C) (hcard : ∀ hh, (C hh).ncard ≤ 1)
    (stk : β → Stack) (R : β → Prop) (tr sp : BitClaim) :
    Spec (frobEnd6 tr.pt tr.om tr.v sp.pt sp.om sp.v)
      (Doomed C (fun q ↦ (tr.Holds M (stk q) ∧ sp.Holds M (stk q)) ∧ R q))
      (fun out h ↦ Doomed C (fun q ↦ out.2.2.Holds M (stk q) ∧ R q) h) Lvm.ASM.εS 0 0 :=
  Spec.congr (frobEnd6_eq tr sp).symm <|
    (doomE2SampleSpec (εmax := Lvm.ASM.εS) (T := 0) hst hcard (g := 1)
      (fun q ↦ (tr.Holds M (stk q) ∧ sp.Holds M (stk q)) ∧ R q)
      (fun μ q ↦ (FrobB.merge μ (sliceB tr.pt (fun z ↦ tr.om.getD z 0) tr.v)
        (sliceB sp.pt (fun z ↦ sp.om.getD z 0) sp.v)).Holds M (stk q) ∧ R q)
      (errG 1 1)
      (fun q hq ↦ esc_and (g := 1) (A := tr.Holds M (stk q) ∧ sp.Holds M (stk q)) (R := R q)
        (A' := fun μ ↦ (FrobB.merge μ (sliceB tr.pt (fun z ↦ tr.om.getD z 0) tr.v)
          (sliceB sp.pt (fun z ↦ sp.om.getD z 0) sp.v)).Holds M (stk q)) (e := errG 1 1)
        (fun hb ↦ FrobB.merge_escape (by norm_num) M
          (sliceB tr.pt (fun z ↦ tr.om.getD z 0) tr.v)
          (sliceB sp.pt (fun z ↦ sp.om.getD z 0) sp.v) rfl (stk q)
          (fun h ↦ hb ⟨(sliceB_holds_iff M tr.pt _ tr.v _).mp h.1,
            (sliceB_holds_iff M sp.pt _ sp.v _).mp h.2⟩)) hq) errG_c1).bind' fun μ ↦
      (frobRoundsSpec6 M hst hcard stk R 6
        (FrobB.merge μ (sliceB tr.pt (fun z ↦ tr.om.getD z 0) tr.v)
          (sliceB sp.pt (fun z ↦ sp.om.getD z 0) sp.v)) rfl).bind' fun rl ↦
        if hl : rl.length = 6 then
          (Spec.ret (Post := fun (out : E2 × List (E2 × E2) × StackClaim6) h ↦
              Doomed C (fun q ↦ out.2.2.Holds M (stk q) ∧ R q) h)
            (μ, rl, (frobBundle tr.pt tr.om tr.v sp.pt sp.om sp.v μ rl).claim)).mono
            (fun _ h ↦ Doomed.mono h.2 fun q ⟨hc, hR⟩ ↦
              ⟨(FrobB.holds_one (b := frobBundle tr.pt tr.om tr.v sp.pt sp.om sp.v μ rl)
                (by unfold frobBundle; rw [FrobB.halves_n, hl]; show (64 : ℕ) / 2 ^ 6 = 1; norm_num)
                (stk q)).mpr hc, hR⟩)
            (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
        else Spec.dead.mono (fun _ h ↦ hl h.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end FrobSpec

/-- **`frobEnd6` in `DoomSpec` form** (on subsingleton candidate sets, any stack size `M`). -/
theorem frobEnd6_doom (M : ℕ) (tr sp : BitClaim) :
    DoomSpec (frobEnd6 tr.pt tr.om tr.v sp.pt sp.om sp.v)
      (fun q ↦ tr.Holds M q ∧ sp.Holds M q) (fun out q ↦ out.2.2.Holds M q) :=
  doomSpec_of fun _ hst hcard stk R ↦ ⟨frobEnd6Spec M hst hcard stk R tr sp⟩

/-! ## Soundness of `batchOnly6S` (list form at `ncard ≤ sh.L₀`, `G sh.gRing`) -/

private theorem mem_placeCFrob {α : Type} {rf : α} {st : List α} {x : α} :
    x ∈ placeCFrob rf st ↔ x = rf ∨ x ∈ st := by
  unfold placeCFrob
  constructor
  · intro hx
    simp only [List.mem_append, List.mem_cons] at hx
    rcases hx with h | rfl | h
    · exact Or.inr (List.mem_of_mem_take h)
    · exact Or.inl rfl
    · exact Or.inr (List.mem_of_mem_drop h)
  · intro hx
    have e : st = st.take 1 ++ st.drop 1 := (List.take_append_drop 1 st).symm
    rcases hx with rfl | h
    · simp
    · rw [e, List.mem_append] at h
      simp only [List.mem_append, List.mem_cons]
      tauto

private theorem length_placeCFrob {α : Type} (rf : α) (st : List α) :
    (placeCFrob rf st).length = st.length + 1 := by
  unfold placeCFrob
  rw [List.length_append, List.length_cons, List.length_take, List.length_drop]
  omega

/-- Polynomial with coefficients from a list: `Σ_i a_i X^i`. -/
private noncomputable def listPoly : List E2 → E2[X]
  | [] => 0
  | a :: as => Polynomial.C a + Polynomial.X * listPoly as

private theorem eval_listPoly : ∀ (l : List E2) (x : E2), (listPoly l).eval x = polyEvalF l x
  | [], _ => by simp [listPoly, polyEvalF]
  | a :: as, x => by
      simp only [listPoly, polyEvalF, List.foldr_cons, eval_add, eval_C, eval_mul, eval_X, eval_listPoly]
      ring

private theorem coeff_listPoly : ∀ (l : List E2) (i : ℕ), (listPoly l).coeff i = l.getD i 0
  | [], _ => by simp [listPoly]
  | a :: as, 0 => by simp [listPoly]
  | a :: as, i + 1 => by
      simp only [listPoly, coeff_add, coeff_C_succ, zero_add, coeff_X_mul, coeff_listPoly,
        List.getD_cons_succ]

private theorem natDegree_listPoly_le : ∀ (l : List E2), (listPoly l).natDegree ≤ l.length - 1
  | [] => by simp [listPoly]
  | [a] => by simp [listPoly]
  | a :: b :: bs => by
      have ih := natDegree_listPoly_le (b :: bs)
      have h1 : (Polynomial.X * listPoly (b :: bs)).natDegree ≤ (b :: bs).length := by
        calc (Polynomial.X * listPoly (b :: bs)).natDegree
            ≤ Polynomial.X.natDegree + (listPoly (b :: bs)).natDegree := natDegree_mul_le
          _ ≤ 1 + ((b :: bs).length - 1) := by rw [natDegree_X]; omega
          _ = (b :: bs).length := by simp; omega
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · rw [natDegree_C]; omega
      · simpa using h1

private theorem listPoly_ne_zero {l : List E2} {x : E2} (hx : x ∈ l) (hne : x ≠ 0) :
    listPoly l ≠ 0 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  intro hz
  have hc := congrArg (fun p : E2[X] ↦ p.coeff i) hz
  rw [coeff_listPoly, coeff_zero, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    Option.getD_some] at hc
  exact hne hc

/-- Single-candidate escape of `Ring.batch lam cs` when some `c ∈ cs` fails on `q`. -/
theorem batch_escape_single {g : ℕ} (hg : g ≤ 64) (M : ℕ) (cs : List StackClaim6) (q : Stack)
    (hbad : ¬ ∀ c ∈ cs, c.Holds M q) :
    avgE (fun c ↦ indE (powOK g c ∧ StackClaim6.Holds M (Ring.batch (e2OfE c) cs) q)) ≤
      errG g (cs.length - 1) := by
  have ⟨c0, hc0, hfail⟩ : ∃ c0 ∈ cs, ¬ c0.Holds M q := by
    by_contra hall
    exact hbad fun c hc ↦ by_contra fun hf ↦ hall ⟨c, hc, hf⟩
  let ds := cs.map fun c ↦ sdef M c q
  have hmem : sdef M c0 q ∈ ds := List.mem_map.mpr ⟨c0, hc0, rfl⟩
  have hne0 : sdef M c0 q ≠ 0 := fun h0 ↦ hfail ((holds_iff_sdef M c0 q).mpr h0)
  have hPne : listPoly ds ≠ 0 := listPoly_ne_zero hmem hne0
  have hPdeg : (listPoly ds).natDegree ≤ cs.length - 1 := by
    have h := natDegree_listPoly_le ds
    rwa [List.length_map] at h
  refine (avgE_mono fun c ↦ indE_mono fun hc ↦ ⟨hc.1, ?_⟩).trans
    (sampleG_escape (g := g) hg hPne hPdeg (by simp))
  rw [eval_listPoly, eval_zero, ← sdef_batch, ← holds_iff_sdef]
  exact hc.2

theorem batch_multiaffine (M : ℕ) (lam : E2) (cs : List StackClaim6)
    (hma : ∀ c ∈ cs, c.Multiaffine M) : StackClaim6.Multiaffine M (Ring.batch lam cs) := by
  have hmle : ∀ c ∈ cs, Claim.Mle M c := fun c hc ↦ (multiaffine_iff_mle M c).mp (hma c hc)
  exact (multiaffine_iff_mle M _).mpr (mle_batch M lam cs hmle)

theorem batchOnly6S_doom {β : Type} [Finite β] {C : List Ev → Set β} {L₀ : ℕ}
    (hst : Stable C) (hcard : ∀ h, (C h).ncard ≤ L₀) (sh : Shape)
    (fcl : StackClaim6) (st : List StackClaim6) (hJ : st.length + 1 ≤ sh.J₀) (hL : L₀ ≤ sh.L₀)
    (hmaF : fcl.Multiaffine sh.M) (hmaS : ∀ c ∈ st, c.Multiaffine sh.M)
    (stk : β → Stack) (R : β → Prop) :
    Nonempty (Spec (batchOnly6S sh fcl st)
      (Doomed C fun q ↦ (fcl.Holds sh.M (stk q) ∧ ∀ c ∈ st, c.Holds sh.M (stk q)) ∧ R q)
      (fun out h ↦ out.Multiaffine sh.M ∧ Doomed C (fun q ↦ out.Holds sh.M (stk q) ∧ R q) h)
      εI 0 0) := by
  classical
  let cs := placeCFrob fcl st
  have hcs_len : cs.length - 1 ≤ sh.J₀ - 1 := by rw [length_placeCFrob]; omega
  have hcs_ma : ∀ c ∈ cs, c.Multiaffine sh.M := fun c hc ↦ by
    rcases mem_placeCFrob.mp hc with rfl | h
    · exact hmaF
    · exact hmaS c h
  let A : β → Prop := fun q ↦ (fcl.Holds sh.M (stk q) ∧ ∀ c ∈ st, c.Holds sh.M (stk q)) ∧ R q
  have hprog : (VerifierProgram.require (batchOK sh) >>= fun _ ↦
      e2Sep >>= fun _ ↦ e2Sample sh.gRing >>= fun lam ↦ pure (Ring.batch lam cs : StackClaim6)) =
      batchOnly6S sh fcl st := by
    unfold batchOnly6S
    rw [batchOnly6_eq]
    simp only [bind_assoc, pure_bind, cs]
  refine ⟨Spec.congr hprog ?_⟩
  refine (Spec.require (c := batchOK sh) (Post := fun _ h ↦ Doomed C A h ∧ batchOK sh)
    fun _ hp hc ↦ ⟨hp, hc⟩).bind' fun _ ↦ ?_
  by_cases hok : batchOK sh
  swap
  · exact Spec.dead.mono (fun _ hp ↦ hok hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  obtain ⟨hadm, hg⟩ := hok
  have heI : (L₀ : ℝ≥0∞) * errG sh.gRing (cs.length - 1) + 0 ≤ εI := by
    rw [add_zero]
    have h1 : (L₀ : ℝ≥0∞) * errG sh.gRing (cs.length - 1) ≤ errG sh.gRing ((sh.J₀ - 1) * sh.L₀) := by
      unfold errG
      have hmul : ((L₀ : ℕ) : ℝ≥0∞) * ((cs.length - 1 : ℕ) : ℝ≥0∞) ≤
          (((sh.J₀ - 1) * sh.L₀ : ℕ) : ℝ≥0∞) := by
        rw [← Nat.cast_mul]
        exact_mod_cast (show L₀ * (cs.length - 1) ≤ (sh.J₀ - 1) * sh.L₀ by
          rw [mul_comm]; exact Nat.mul_le_mul hcs_len hL)
      calc (L₀ : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹ ^ sh.gRing * (((cs.length - 1 : ℕ) : ℝ≥0∞) *
              ((2 : ℝ≥0∞) ^ 128)⁻¹))
          = (2 : ℝ≥0∞)⁻¹ ^ sh.gRing * (((L₀ : ℝ≥0∞) * ((cs.length - 1 : ℕ) : ℝ≥0∞)) *
              ((2 : ℝ≥0∞) ^ 128)⁻¹) := by ring
        _ ≤ _ := by gcongr
    exact h1.trans ((errG_le_εI hadm).trans εI_coe.le)
  refine ((doomSep6 (εmax := εI) (T := 0) hst hcard A).mono (fun _ hp ↦ hp.1) (fun _ _ h ↦ h)
    le_rfl le_rfl le_rfl).bind' fun _ ↦ ?_
  refine (doomE2SampleSpec (εmax := εI) (T := 0) hst hcard (g := sh.gRing) A
    (fun lam q ↦ StackClaim6.Holds sh.M (Ring.batch lam cs) (stk q) ∧ R q) (errG sh.gRing (cs.length - 1))
    (fun q hq ↦ esc_and (g := sh.gRing)
      (A := fcl.Holds sh.M (stk q) ∧ ∀ c ∈ st, c.Holds sh.M (stk q)) (R := R q)
      (A' := fun lam ↦ StackClaim6.Holds sh.M (Ring.batch lam cs) (stk q)) (e := errG sh.gRing (cs.length - 1))
      (fun hbad ↦ batch_escape_single hg sh.M cs (stk q) fun hall ↦ hbad
        ⟨hall fcl (mem_placeCFrob.mpr (Or.inl rfl)),
          fun c hc ↦ hall c (mem_placeCFrob.mpr (Or.inr hc))⟩) hq) heI).bind' fun lam ↦ ?_
  exact (Spec.ret (Post := fun (out : StackClaim6) h ↦ out.Multiaffine sh.M ∧
      Doomed C (fun q ↦ out.Holds sh.M (stk q) ∧ R q) h) (Ring.batch lam cs : StackClaim6)).mono
    (fun _ hd ↦ ⟨batch_multiaffine sh.M lam cs hcs_ma, hd⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

open Classical in
/-- **`batchOnly6S` in `ringSpecU`'s list form** (at `ncard ≤ sh.L₀`): returns a multiaffine
`StackClaim6` such that every `q ∈ C h` satisfying it satisfies both `fcl` and every `c ∈ st`. -/
noncomputable def batchOnly6S_spec (sh : Shape) (fcl : StackClaim6) (st : List StackClaim6)
    (hJ : st.length + 1 ≤ sh.J₀) (hmaF : fcl.Multiaffine sh.M)
    (hmaS : ∀ c ∈ st, c.Multiaffine sh.M) (C : List Ev → Set Stack) (G : List Ev → Prop)
    (hC : ∀ h₀ l, G h₀ → C (h₀ ++ l) = C h₀)
    (hcard : ∀ h, G h → (C h).Finite ∧ (C h).ncard ≤ sh.L₀) :
    Spec (batchOnly6S sh fcl st) G
      (fun out h ↦ out.Multiaffine sh.M ∧
        ∀ q ∈ C h, out.Holds sh.M q → fcl.Holds sh.M q ∧ ∀ c ∈ st, c.Holds sh.M q) εI 0 0 :=
  let Cbad : List Ev → Set Stack :=
    fun h ↦ {q | q ∈ C h ∧ ¬ (fcl.Holds sh.M q ∧ ∀ c ∈ st, c.Holds sh.M q)}
  (listSpec_of (L₀ := sh.L₀) (Q := fun out : StackClaim6 ↦ out.Multiaffine sh.M)
    (Pre' := fun q ↦ fcl.Holds sh.M q ∧ ∀ c ∈ st, c.Holds sh.M q)
    (Post' := fun out q ↦ out.Holds sh.M q)
    (fun {β} _ C' hst hc' stk ↦
      batchOnly6S_doom hst hc' sh fcl st hJ le_rfl hmaF hmaS stk (fun _ ↦ True))
    Cbad G (fun h₀ l hg ↦ by simp only [Cbad, hC h₀ l hg])
    (fun h hg ↦ by
      have hsub : Cbad h ⊆ C h := fun _ hq ↦ hq.1
      exact ⟨(hcard h hg).1.subset hsub,
        (Set.ncard_le_ncard hsub (hcard h hg).1).trans (hcard h hg).2⟩)).some.mono
    (fun _ hg ↦ ⟨hg, fun _ hq ↦ hq.2⟩)
    (fun _ _ hp ↦ ⟨hp.1, fun q hq ho ↦ by_contra fun hn ↦ hp.2 q ⟨hq, hn⟩ ho⟩)
    le_rfl le_rfl le_rfl

#print axioms frobEnd6_follows
#print axioms frobEnd6_nc
#print axioms frobEnd6_ma
#print axioms frobEnd6_doom
#print axioms batchOnly6S_follows
#print axioms batchOnly6S_nc
#print axioms batchOnly6S_spec

end Lvm6.AsmFrob6
