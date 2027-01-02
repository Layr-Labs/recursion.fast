import PackedBundle0205
import Lvm6FSCert
import Lvm6MbProg
import LvmMPXNtt
import LvmKeccakCallerTape
import Lvm6LeafBlock
import PackedBundle0202
import PackedBundle0152
import LvmWhirWeights
import Lvm6VHdr
import Lvm6PhBTyCheck
section ScopeLvm6QDCompose
set_option autoImplicit false
namespace Lvm6.QD
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm.Typed
open Lvm6 (Item rep rnd)
open Lvm6.QK
open Lvm6.Ty (TInst6 typedProgE typedClaimsE zeroProgE wireProgE accProgE phiVarsE PhiQE)
variable {c : Ctx} {M : Mem}
def aW (a : ℕ) : ℕ := layEnd zeroItems a
def aA (a : ℕ) : ℕ := layEnd wireItems (aW a)
structure TyOutC where
  zero : ZeroOutC
  wire : WireOutC
def ty6 (Ti : TInst6) (pubC : ℕ → Cell) (ain : List C2) (yIn : C2) (own : List C2) (ownY : C2) (a : ℕ)
    (gate : Cell) : BM TyOutC :=
  zero6 a gate >>= fun zo ↦ wire6 Ti pubC zo.abc (aW a) gate >>= fun wo ↦
    qacc6 Ti.Q Ti.lay ain yIn (zo.rx ++ wo.ry) wo.vs own ownY (aA a) gate >>= fun _ ↦
      pure ⟨zo, wo⟩
end Lvm6.QD
end ScopeLvm6QDCompose
section ScopeLvm6VTwTTy
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace Lvm6.V
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V Lvm.Typed Lvm.Loop
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ty (TInst6 zeroProgE wireProgE accProgE virtE wBatchE wGE lineE hEvalE yOwnE
  PhiQE PhiQFE entsE gTau gZero gGamma gWire gKappa gT selBitsE phiVarsE)
open Lvm6.QD (TyLayOk pubBase onesOf)
open Finset
theorem tw_require (c : Prop) [Decidable c] (fc : Bool) (hc : c ↔ fc = true) :
    TwinF (fun _ : Unit => ()) (VerifierProgram.require c) (VF.guard fc (VF.pure ())) := by
  intro π tr
  by_cases h : fc = true
  · have e : VerifierProgram.require c = pure () := by
      rw [VerifierProgram.require, if_pos (hc.mpr h)]; rfl
    rw [e]
    show Option.Rel _ (if fc then VF.pure () π tr else none) _
    rw [if_pos h]
    exact tw_pure (d := fun _ : Unit => ()) rfl π tr
  · have e : VerifierProgram.require c = VerifierProgram.fail := by
      rw [VerifierProgram.require, if_neg (fun h' => h (hc.mp h'))]
    rw [e, replayP_fail]
    show Option.Rel _ (if fc then VF.pure () π tr else none) none
    rw [if_neg h]
    exact Option.Rel.none
theorem tw_guardG {α β : Type} {R : ByteArray → β → α → Prop} (c : Prop) [Decidable c] (fc : Bool)
    (hc : c ↔ fc = true) {k : VerifierProgram α} {fk : VF β} (hk : Twin R k fk) :
    Twin R (VerifierProgram.require c >>= fun _ => k) (VF.guard fc fk) := by
  intro π tr
  by_cases h : fc = true
  · have e : (VerifierProgram.require c >>= fun _ => k) = k := by
      show (VerifierProgram.require c).bind _ = _
      rw [VerifierProgram.require, if_pos (hc.mpr h)]
      rfl
    rw [e]
    show Option.Rel _ (if fc then fk π tr else none) _
    rw [if_pos h]
    exact hk π tr
  · have e : (VerifierProgram.require c >>= fun _ => k) = VerifierProgram.fail := by
      show (VerifierProgram.require c).bind _ = _
      rw [VerifierProgram.require, if_neg (fun h' => h (hc.mp h'))]
      rfl
    rw [e, replayP_fail]
    show Option.Rel _ (if fc then fk π tr else none) none
    rw [if_neg h]
    exact Option.Rel.none
theorem lsumR {M : Type} [AddCommMonoid M] (f : ℕ → M) : ∀ n, ((List.range n).map f).sum = ∑ i ∈ range n, f i
  | 0 => by simp
  | n + 1 => by rw [List.range_succ, List.map_append, List.sum_append, lsumR f n, sum_range_succ]; simp
theorem map_ofE2_toE2 (x : List FE2) : (x.map FE2.toE2).map FE2.ofE2 = x := by
  rw [List.map_map]; exact List.map_id'' (fun y => FE2.ofE2_toE2 y) x
theorem map_tofE2_toE2 (x : List FE2) : (x.map FE2.toE2).map Lvm.Typed.ofE2 = x := by
  rw [List.map_map]; exact List.map_id'' (fun _ => rfl) x
def fZero : VF (List FE2 × List FE2) :=
  VF.bind (fE2Samples gTau xVars) fun τ => VF.bind (fSumcheck gZero 0 3 (τ.map some)) fun rf =>
  VF.bind (fE2Reads 3) fun v =>
  VF.guard (decide (rf.2 = v.getD 0 0 * v.getD 1 0 + v.getD 2 0)) (VF.pure (rf.1, v))
def l2D (r : List FE2 × List FE2) : List E2 × List E2 := (r.1.map FE2.toE2, r.2.map FE2.toE2)
theorem tw_zero : TwinF l2D zeroProgE fZero := by
  unfold zeroProgE fZero
  refine tw_bind (tw_e2Samples _ _) fun τ => ?_
  have h := tw_sumcheck gZero 3 (τ.map some) 0
  rw [toE2_zero', List.map_map, show (Option.map FE2.toE2 ∘ some) = (some ∘ FE2.toE2) from rfl,
    ← List.map_map] at h
  refine tw_bind h fun rf => tw_bind (tw_e2Reads 3) fun v => tw_guard _ _ ?_ (tw_pure rfl)
  simp only [scD, ← toE2_getD, ← toE2_mul', ← toE2_add']
  exact toE2_eq_iff _ _
def wBatchF (γ : FE2) (v : List FE2) : FE2 := v.getD 0 0 + γ * v.getD 1 0 + γ ^ 2 * v.getD 2 0
def wGF (γ : FE2) (vs : List FE2) : FE2 := vs.getD 0 0 + γ * vs.getD 1 0 + γ ^ 2 * (vs.getD 2 0 + vs.getD 3 0)
theorem toE2_wBatchF (γ : FE2) (v : List FE2) : FE2.toE2 (wBatchF γ v) = wBatchE (FE2.toE2 γ) (v.map FE2.toE2) := by
  simp only [wBatchF, wBatchE, ← coe_tE, map_add, map_mul, map_pow, map_getD]
theorem toE2_wGF (γ : FE2) (v : List FE2) : FE2.toE2 (wGF γ v) = wGE (FE2.toE2 γ) (v.map FE2.toE2) := by
  simp only [wGF, wGE, ← coe_tE, map_add, map_mul, map_pow, map_getD]
def virtF (Ti : TInst6) (pw : ℕ → FK) (ry : List FE2) : FE2 :=
  let pb := pubBase Ti
  let t := eqKernelAF (ry.take 10)
  eqAtF (ry.drop 10) (pb / 2 ^ 10) * sumF ((List.range (2 ^ 10)).map fun j => FE2.mulK (t.getD j 0) (pw (pb + j))) +
    sumF ((onesOf Ti).map fun R => eqAtF (ry.drop R.log) (R.base / 2 ^ R.log))
theorem toE2_virtF {Ti : TInst6} (hok : Ti.Ok) (hlay : TyLayOk Ti) (pw : ℕ → FK) (ry : List FE2)
    (hry : ry.length = yVars) : FE2.toE2 (virtF Ti pw ry) = virtE Ti pw (ry.map FE2.toE2) := by
  rw [Lvm6.QD.virt_eq hok hlay pw _ (by simp [hry])]
  have ht : (ry.take 10).length = 10 := by simp [hry, yVars]
  have key : ∀ j < 2 ^ 10, FE2.toE2 (FE2.mulK ((eqKernelAF (ry.take 10)).getD j 0) (pw (pubBase Ti + j))) =
      eqAtF ((ry.map FE2.toE2).take 10) j * Lvm6.Mb.kG (pw (pubBase Ti + j)) := by
    intro j hj
    rw [FE2.toE2_mulK, ← FE2.toE2_ofK, eqKernelAF_getD, if_pos (by rw [ht]; exact hj), toE2_eqAtF, List.map_take]
    rfl
  simp only [virtF]
  rw [toE2_add', toE2_mul', toE2_eqAtF, toE2_sumF, toE2_sumF, sumF_eq_sum, sumF_eq_sum, List.map_map, List.map_map,
    lsumR, List.map_drop]
  refine congrArg₂ (· + ·) (congrArg₂ (· * ·) rfl (Finset.sum_congr rfl fun j hj => ?_)) ?_
  · exact key j (Finset.mem_range.mp hj)
  · refine congrArg List.sum (List.map_congr_left fun R _ => ?_)
    simp only [Function.comp_apply, toE2_eqAtF, List.map_drop]
def l3D (r : List FE2 × List FE2 × List FE2) : List E2 × List E2 × List E2 :=
  (r.1.map FE2.toE2, r.2.1.map FE2.toE2, r.2.2.map FE2.toE2)
def lineF (a b : List FE2) (t : FE2) : List FE2 := List.zipWith (fun x y => x + t * (x + y)) a b
def hEvalF (hs : List FE2) (t : FE2) : FE2 := hs.foldr (fun c acc => c + t * acc) 0
def yOwnF (vs κ : List FE2) : FE2 := dotF (eqKernelF κ) vs
theorem map_lineF (a b : List FE2) (t : FE2) :
    (lineF a b t).map FE2.toE2 = lineE (a.map FE2.toE2) (b.map FE2.toE2) (FE2.toE2 t) := by
  simp only [lineF, lineE, List.map_zipWith, List.zipWith_map, ← coe_tE, map_add, map_mul]
theorem toE2_hEvalF (hs : List FE2) (t : FE2) : FE2.toE2 (hEvalF hs t) = hEvalE (hs.map FE2.toE2) (FE2.toE2 t) := by
  unfold hEvalF hEvalE
  induction hs with
  | nil => rfl
  | cons c hs ih => simp only [List.foldr_cons, List.map_cons, toE2_add', toE2_mul', ih]
theorem toE2_yOwnF (vs κ : List FE2) : FE2.toE2 (yOwnF vs κ) = yOwnE (vs.map FE2.toE2) (κ.map FE2.toE2) := by
  simp only [yOwnF, yOwnE, ← coe_tE, map_dotF, map_eqKernelF]
def PhiOk (ev : List FE2 → FE2) (Q : Program) (lay : Lay) : Prop := ∀ pt, ev pt = PhiQFE Q lay pt
end Lvm6.V
end ScopeLvm6VTwTTy
section ScopeLvm6QKSpHead
set_option autoImplicit false
namespace Lvm6.QK
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr (Shape)
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.K Lvm6.KPack
open Lvm6 (Item rep rnd)
variable {c : Ctx} {M : Mem}
abbrev SpHeadV : Type := List E2 × List E2 × List E2 × E2
def sA1 (h a : ℕ) : ℕ := a + 10 * h
def sA2 (h a : ℕ) : ℕ := sA1 h a + 50
structure SpHeadC where
  r : List C2
  v : List C2
  sl : List C2
  cst : C2
  lanes : List C2
  mu : List C2
  value : C2
def spHeadItemsMulti (h : ℕ) : List Item := rep h [.G 1] ++ ([.E 25] ++ ([.G 4, .D 7] ++ [.E 1]))
def sA3Multi (h a : ℕ) : ℕ := sA2 h a + 73
def spHeadGMulti (h a : ℕ) : BM SpHeadC :=
  let r := (List.range h).map fun i ↦ ld2 (a + 1 + 10 * i)
  let v := (List.range 25).map fun i ↦ ld2 (sA1 h a + 2 * i)
  let sl := ld2 (sA2 h a + 1) :: (List.range 7).map fun i ↦ ld2 (sA2 h a + 10 + 9 * i)
  let cst := ld2 (sA3Multi h a)
  g2Zero cst >>= fun z ↦ g2One z >>= fun one ↦
  g2EqTab z [one] (sl.drop 3) >>= fun lanes ↦
  g2EqTab z [one] (sl.take 3) >>= fun segs ↦
  g2Dot z ((lanes.take 25).zip v) >>= fun dot ↦
  g2Mul (segs.getD 7 z) dot cst >>= fun value ↦
  pure ⟨r, v, sl, cst, lanes, [], value⟩
end Lvm6.QK
end ScopeLvm6QKSpHead
section ScopeLvm6QKWire
set_option autoImplicit false
namespace Lvm6.QK.W
open RecursionFast Lvm Lvm.Replay Lvm.QLink Lvm.QSig Lvm.KG Lvm6.Q
open LeanVM.Parameters LeanVM.Protocol
theorem byteW_lane6 (x : K) {k : ℕ} (hk : k < 8) :
    (x.lane >>> (8 * k).toUInt64).toUInt8 = (x.toBitVec.toNat / 256 ^ k).toUInt8 :=
  Lvm.Wots.byteW_toNat _ hk
theorem digAt_of_cells6 {v : ℕ → FK} {a : ℕ} {Yt : ℕ → ℕ → K} {i : ℕ}
    (h : ∀ l < 4, v (a + l) = FK.ofBF64 (Yt i l)) : digAt v a = Lvm.KSponge.stDigest (yState Yt i) := by
  apply Vector.ext
  intro e he
  rw [digAt, Lvm.Wots.digOfW_get _ he, Lvm.KSponge.stDigest_getElem _ he]
  simp only [yState, Vector.getElem_ofFn]
  rw [h _ (by omega)]
  rfl
variable {B : ℕ} {ks : ℕ → K} {Yl M X : ℕ → ℕ → K} {v : ℕ → FK}
end Lvm6.QK.W
end ScopeLvm6QKWire
section ScopeLvm6QKClaim
set_option autoImplicit false
namespace Lvm6.QK
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr (Shape)
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.K Lvm6.KPack
open Lvm6 (Item rep rnd)
inductive WRep where
  | first (rl : List C2)
  | lt (pos : List C2) (β : C2)
def wOf (M : Mem) : WRep → List E2
  | .first rl => firstWeightsF (rl.map (ev2 M))
  | .lt pos β => linearTransposeF (batchWF (pos.map (ev2 M)) (ev2 M β))
structure ClaimC where
  value : C2
  mu : List C2
  point : List C2
  w : WRep
def ClaimRep (M : Mem) (o : ClaimC) (cl : KClaim E2) : Prop :=
  ev2 M o.value = cl.value ∧ o.mu.map (ev2 M) = cl.mu ∧ o.point.map (ev2 M) = cl.point ∧
    wOf M o.w = cl.weights
def treeEndItems : List Item := rep 8 (rnd 2 2) ++ [.E 64]
def TreeEndHarStmt (G : ℕ → ℕ → ClaimC → Cell → BM (List C2 × List C2 × List C2)) : Prop :=
  ∀ κ, 5 ≤ κ → ∀ (q : ℕ) (claim : ClaimC) (gate : Cell) (c : Ctx) (M : Mem),
    gate.val M = 1 → claim.point.length = κ - 4 → (∃ pos β, claim.w = .lt pos β ∧ pos.length = 11) →
      ∀ cl : KClaim E2, ClaimRep M claim cl →
        HsA c M (G κ q claim gate) fun o ↦
          Runs M (layItems treeEndItems q) (treeEnd6 κ cl)
            (fun en ↦ o.1.map (ev2 M) = en.ϱ ∧ o.2.1.map (ev2 M) = en.pt ∧ o.2.2.map (ev2 M) = en.s)
end Lvm6.QK
end ScopeLvm6QKClaim
section ScopeLvm6QCFin
set_option autoImplicit false
namespace Lvm6.QC
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK
open Lvm6 (Item Level rep rnd)
variable {c : Ctx} {M : Mem}
theorem two_E2 : (2 : E2) = 0 := CharTwo.two_eq_zero
theorem ev2_of_zero {z : C2} (hz : z.val M = 0) : ev2 M z = 0 := by
  show FE2.ringEquivE2 (z.val M) = 0
  rw [hz, map_zero]
theorem ev2_getD {z : C2} (hz2 : ev2 M z = 0) : ∀ (l : List C2) (j : ℕ),
    ev2 M (l.getD j z) = (l.map (ev2 M)).getD j 0
  | [], j => by simp [hz2]
  | x :: l, j => by
    cases j with
    | zero => rfl
    | succ j => exact ev2_getD hz2 l j
theorem getD_of_map {l : List C2} {n : ℕ} {G : ℕ → FE2} (hl : l.map (C2.val M) = (List.range n).map G)
    {j : ℕ} (hj : j < n) (d : C2) : (l.getD j d).val M = G j := by
  have hlen : l.length = n := by simpa using congrArg List.length hl
  have h := List.getElem_of_eq hl (by simp only [List.length_map]; omega : j < (l.map (C2.val M)).length)
  simp only [List.getElem_map, List.getElem_range] at h
  rw [List.getD_eq_getElem _ _ (by omega)]
  exact h
theorem roundPoly_ev2 {claim c0 c2 r x : C2}
    (hx : x.val M = scStep2 (c0.val M) (c2.val M) (r.val M) (claim.val M)) :
    Whir.roundPoly (ev2 M claim) (ev2 M c0) (ev2 M c2) (ev2 M r) = ev2 M x := by
  have e : ev2 M x = ((ev2 M claim + ev2 M c2) + ev2 M c2 * ev2 M r) * ev2 M r + ev2 M c0 := by
    simp only [ev2, hx, scStep2, FE2.toE2_add, FE2.fe2_mul_eq]
  rw [e, Whir.roundPoly]
  linear_combination (-(ev2 M c0) - ev2 M c2) * ev2 M r * two_E2
theorem sc2_runsSum {g : ℕ} (hg : g ≤ 64) : ∀ (R q : ℕ) (claim : C2),
    Hs c M (sc2 R q claim) fun o ↦ ∀ (Φ Mf : List E2 → E2) (τ : List E2) (cl : E2),
      RunsO M (bl (layItems (Lvm6.rep R (rnd 2 g)) q)) (Whir.sumP Whir.chalE2 g Φ Mf R τ cl)
        fun b ↦ cl = ev2 M claim →
          b = decide (Φ (τ ++ o.1.map (ev2 M)) * Mf (τ ++ o.1.map (ev2 M)) = ev2 M o.2)
  | 0, q, claim => hs_pure fun Φ Mf τ cl ↦ runsO_of_eq rfl (runsO_pure fun hcl ↦ by
      subst hcl
      simp)
  | R + 1, q, claim => by
    refine hs_bind (hs_scRound2 q claim) fun rc ⟨h1, h2⟩ ↦
      hs_bind (sc2_runsSum hg R (q + 14) rc.2) fun res hres ↦ hs_pure fun Φ Mf τ cl ↦ ?_
    have hl : bl (layItems (Lvm6.rep (R + 1) (rnd 2 g)) q) = bl (layItems [.E 1] q) ++
        (bl (layItems [.E 1] (q + 2)) ++ (bl (layItems [.G g, .D 0] (q + 4)) ++
          bl (layItems (Lvm6.rep R (rnd 2 g)) (q + 14)))) := by
      rw [rep_succ, lay_rnd2]
      simp [layItems, bl]
    show RunsO M _ (Whir.readF Whir.chalE2 >>= fun c₀ ↦ Whir.readF Whir.chalE2 >>= fun c₂ ↦
      Whir.chalE2.grp g 0 >>= fun v ↦ Whir.sumP Whir.chalE2 g Φ Mf R (τ ++ [v.getD 0 0])
        (Whir.roundPoly cl c₀ c₂ (v.getD 0 0))) _
    refine runsO_bind' hl (runsO_readF M q) fun c0 hc0 ↦ runsO_bind' rfl (runsO_readF M (q + 2))
      fun c2 hc2 ↦ runsO_bind' rfl (runsO_ground M hg 0 (q + 4)) fun v hv ↦ ?_
    have hr : v.getD 0 0 = ev2 M (ld2 (q + 5)) := by rw [hv]; rfl
    rw [hr]
    refine runsO_mono (hres Φ Mf (τ ++ [ev2 M (ld2 (q + 5))]) _) fun b hb hcl ↦ ?_
    rw [hb (by rw [hcl, hc0, hc2]; exact roundPoly_ev2 h2), h1]
    simp only [List.map_cons, List.append_assoc, List.singleton_append]
theorem sc2_runsSumL {g : ℕ} (hg : g ≤ 64) (R q : ℕ) (claim : C2) :
    Hs c M (sc2 R q claim) fun o ↦ o.1.length = R ∧ ∀ (Φ Mf : List E2 → E2) (τ : List E2) (cl : E2),
      RunsO M (bl (layItems (Lvm6.rep R (rnd 2 g)) q)) (Whir.sumP Whir.chalE2 g Φ Mf R τ cl)
        fun b ↦ cl = ev2 M claim →
          b = decide (Φ (τ ++ o.1.map (ev2 M)) * Mf (τ ++ o.1.map (ev2 M)) = ev2 M o.2) :=
  fun p hp ↦ ⟨by rw [(hs_sc2 (c := c) (M := M) R q claim p hp).1]; simp [sc2Ans],
    sc2_runsSum hg R q claim p hp⟩
def foldCG (σ : C2) (r : RndC) : BM C2 :=
  g2Add σ r.u₀ >>= fun a1 ↦ g2Mul r.α r.w a1 >>= fun a2 ↦ g2Add r.c₁ r.c₀ >>= fun d ↦
    g2Mul r.α d r.c₀ >>= fun b1 ↦ g2Mul r.β b1 r.u₀ >>= fun b2 ↦ g2Mul r.α a2 b2
theorem hs_foldCG (σ : C2) (r : RndC) : Hs c M (foldCG σ r) fun x ↦ ∀ rr, RndRep M r rr →
    ev2 M x = Whir.foldClaim (ev2 M σ) rr.α rr.β rr.u₀ rr.w rr.c₀ rr.c₁ := by
  refine hs_bind (hs_g2Add _ _) fun a1 h1 ↦ hs_bind (hs_g2Mul _ _ _) fun a2 h2 ↦
    hs_bind (hs_g2Add _ _) fun d hd ↦ hs_bind (hs_g2Mul _ _ _) fun b1 hb1 ↦
    hs_bind (hs_g2Mul _ _ _) fun b2 hb2 ↦ hs_mono (hs_g2Mul _ _ _) fun x hx rr hr ↦ ?_
  obtain ⟨hu, hw, hc0, hc1, hα, hβ⟩ := hr
  rw [ev2_mul hx, ev2_mul hb2, ev2_mul hb1, ev2_add hd, ev2_mul h2, ev2_add h1, ← hu, ← hw, ← hc0,
    ← hc1, ← hα, ← hβ]
  simp only [Whir.foldClaim]
  linear_combination (ev2 M r.α * ev2 M r.u₀ + ev2 M r.α * ev2 M r.β * ev2 M r.c₀) * two_E2
def foldsCG : C2 → List RndC → BM C2
  | σ, [] => pure σ
  | σ, r :: rc => foldCG σ r >>= fun σ' ↦ foldsCG σ' rc
theorem hs_foldsCG : ∀ (rc : List RndC) (σ : C2), Hs c M (foldsCG σ rc) fun x ↦
    ∀ rs, RndsRep M rc rs → ev2 M x = Whir.foldsC rs.length rs (ev2 M σ)
  | [], σ => hs_pure fun rs hr ↦ by cases hr; rfl
  | r :: rc, σ => hs_bind (hs_foldCG σ r) fun σ' h' ↦ hs_mono (hs_foldsCG rc σ') fun x hx rs hr ↦ by
    cases hr with
    | cons hr1 hr2 =>
      rw [hx _ hr2, h' _ hr1]
      rfl
def chkEqG (x y : C2) (gate : Cell) : BM Unit := g2Add x y >>= fun d ↦ g2Assert d gate
def chkEqsG : List C2 → List C2 → Cell → BM Unit
  | x :: xs, y :: ys, gate => chkEqG x y gate >>= fun _ ↦ chkEqsG xs ys gate
  | _, _, _ => pure ()
theorem hsA_chkEqsG {gate : Cell} (hg : gate.val M = 1) : ∀ xs ys : List C2,
    HsA c M (chkEqsG xs ys gate) fun _ ↦ xs.length = ys.length → xs.map (ev2 M) = ys.map (ev2 M)
  | [], [] => hsA_pure fun _ ↦ rfl
  | [], _ :: _ => hsA_pure fun h ↦ absurd h (by simp)
  | _ :: _, [] => hsA_pure fun h ↦ absurd h (by simp)
  | x :: xs, y :: ys => by
    refine hsA_bind (hsA_bind (hsA_of_hs (hs_g2Add x y)) fun d hd ↦
      hsA_mono (hsA_g2Assert d gate hg) fun _ h0 ↦ (show ev2 M x = ev2 M y from ?_)) fun _ hxy ↦
      hsA_mono (hsA_chkEqsG hg xs ys) fun _ h hl ↦ ?_
    · have h3 : x.val M + y.val M = 0 := by rw [← hd]; exact h0
      simp only [ev2]
      congr 1
      linear_combination h3 - fe2_add_self (y.val M)
    · simp only [List.map_cons, hxy, h (by simpa using hl)]
theorem mleL_zero (f : ℕ → E2) (y : List E2) :
    Whir.mleL (κ := 0) (fun u ↦ f (bitsToNat u)) y = f 0 := by
  simp [Whir.mleL, Whir.prodL, bitsToNat]
theorem mleL_succ (κ : ℕ) (f : ℕ → E2) (y : List E2) :
    Whir.mleL (κ := κ + 1) (fun u ↦ f (bitsToNat u)) y =
      Whir.mleL (κ := κ) (fun u ↦ (1 - y.headD 0) * f (2 * bitsToNat u) +
        y.headD 0 * f (2 * bitsToNat u + 1)) y.tail := by
  have hP : ∀ (b : Bool) (u : Fin κ → Bool),
      Whir.prodL (fun i X ↦ if h : i < κ + 1 then
        (if (Fin.cons b u : Fin (κ + 1) → Bool) ⟨i, h⟩ then X else 1 - X) else 1) (κ + 1) y =
      (if b then y.headD 0 else 1 - y.headD 0) *
        Whir.prodL (fun i X ↦ if h : i < κ then (if u ⟨i, h⟩ then X else 1 - X) else 1) κ y.tail := by
    intro b u
    rw [Whir.prodL]
    congr 1
    congr 1
    funext i X
    by_cases hi : i < κ
    · rw [dif_pos (by omega : i + 1 < κ + 1), dif_pos hi]
      rfl
    · rw [dif_neg (by omega : ¬(i + 1 < κ + 1)), dif_neg hi]
  unfold Whir.mleL
  rw [Whir.sum_cube_succ, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  beta_reduce
  rw [hP false u, hP true u, LeanVM.Protocol.Whir.Sound.bitsToNat_cons,
    LeanVM.Protocol.Whir.Sound.bitsToNat_cons]
  simp only [Bool.toNat_false, Bool.toNat_true, Bool.false_eq_true, ↓reduceIte, zero_add]
  rw [add_comm 1 (2 * bitsToNat u)]
  ring
def mleStep (z r : C2) (tab : List C2) (j : ℕ) : BM C2 :=
  g2Add (tab.getD (2 * j) z) (tab.getD (2 * j + 1) z) >>= fun d ↦ g2Mul r d (tab.getD (2 * j) z)
def mleG (z : C2) : ℕ → List C2 → List C2 → BM C2
  | 0, tab, _ => pure (tab.getD 0 z)
  | κ + 1, tab, τ => mapB (mleStep z (τ.headD z) tab) (List.range (2 ^ κ)) >>= fun tab' ↦
      mleG z κ tab' τ.tail
theorem hs_mleG {z : C2} (hz : z.val M = 0) : ∀ (κ : ℕ) (tab τ : List C2) (f : ℕ → E2),
    (∀ j, j < 2 ^ κ → ev2 M (tab.getD j z) = f j) →
    Hs c M (mleG z κ tab τ) fun o ↦
      ev2 M o = Whir.mleL (κ := κ) (fun u ↦ f (bitsToNat u)) (τ.map (ev2 M))
  | 0, tab, τ, f, hf => hs_pure (by rw [mleL_zero]; exact hf 0 (by norm_num))
  | κ + 1, tab, τ, f, hf => by
    have hz2 := ev2_of_zero (M := M) hz
    refine hs_bind (hs_mapB _ (fun j ↦ (τ.headD z).val M * ((tab.getD (2 * j) z).val M +
        (tab.getD (2 * j + 1) z).val M) + (tab.getD (2 * j) z).val M)
      (fun j ↦ hs_bind (hs_g2Add _ _) fun d hd ↦ hs_mono (hs_g2Mul _ _ _) fun r hr ↦ by
        rw [hr, hd]) _) fun tab' ht ↦ ?_
    refine hs_mono (hs_mleG hz κ tab' τ.tail (fun j ↦ (1 - (τ.map (ev2 M)).headD 0) * f (2 * j) +
      (τ.map (ev2 M)).headD 0 * f (2 * j + 1)) fun j hj ↦ ?_) fun o ho ↦ ?_
    · have hv := getD_of_map ht hj z
      have h0 := hf (2 * j) (by rw [pow_succ]; omega)
      have h1 := hf (2 * j + 1) (by rw [pow_succ]; omega)
      have hτ : (τ.map (ev2 M)).headD 0 = ev2 M (τ.headD z) := by cases τ <;> simp [hz2]
      have e : ev2 M (tab'.getD j z) = ev2 M (τ.headD z) * (ev2 M (tab.getD (2 * j) z) +
          ev2 M (tab.getD (2 * j + 1) z)) + ev2 M (tab.getD (2 * j) z) := by
        simp only [ev2, hv, FE2.toE2_add, FE2.fe2_mul_eq]
      rw [hτ, ← h0, ← h1, e]
      linear_combination (ev2 M (τ.headD z) * ev2 M (tab.getD (2 * j) z)) * two_E2
    · have htl : (τ.map (ev2 M)).tail = τ.tail.map (ev2 M) := by cases τ <;> rfl
      rw [ho, mleL_succ, htl]
end Lvm6.QC
end ScopeLvm6QCFin
section ScopeLvm6QCRing6
set_option autoImplicit false
namespace Lvm6.QC
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK
open Lvm6.Ring (ringTarget)
def placeC {α : Type} (rt rs : α) (st : List α) : List α :=
  st.take 1 ++ rt :: (st.drop 1).take 12 ++ rs :: st.drop 13
theorem map_placeRing {β : Type} (f : StackClaim6 → β) (rt rs : StackClaim6) (st : List StackClaim6) :
    (placeRing rt rs st).map f = placeC (f rt) (f rs) (st.map f) := by
  simp [placeRing, placeC, List.map_append, List.map_take, List.map_drop]
theorem map_placeC {α β : Type} (f : α → β) (rt rs : α) (st : List α) :
    (placeC rt rs st).map f = placeC (f rt) (f rs) (st.map f) := by
  simp [placeC, List.map_append, List.map_take, List.map_drop]
def ring6Cells (a : ℕ) (val : C2) : RingPhC :=
  ⟨(List.range 8).map (ansAt a), (List.range 8).map fun j ↦ ansAt a (8 + j),
    (List.range 8).map fun j ↦ ansAt a (16 + j), (List.range 8).map fun j ↦ ansAt a (24 + j),
    ansAt a 32, val⟩
def ringPhaseGen (_g : ℕ) (svT svS vs : List C2) (a : ℕ) (_gate : Cell) : BM RingPhC :=
  let c := ring6Cells (a + 9) default
  g2Zero c.lam >>= fun z ↦ g2Const (FE2.ofK FK.x) c.lam >>= fun x ↦ tgtG z x svT c.ft c.gt >>= fun tT ↦
    tgtG z x svS c.fs c.gs >>= fun tS ↦ hornerG z c.lam (placeC tT tS vs) >>= fun v ↦
      pure (ring6Cells (a + 9) v)
theorem tgt_ev2 {c : Ctx} {M : Mem} {z x : C2} (hz : z.val M = 0) (hx : x.val M = FE2.ofK FK.x)
    (sv fs gs : List C2) :
    Hs c M (tgtG z x sv fs gs) fun r ↦
      ev2 M r = ringTarget Ring.genE2 (sv.map (ev2 M)) (fs.map (ev2 M)) (gs.map (ev2 M)) :=
  hs_mono (hs_tgtG hz hx sv fs gs) fun r hr ↦ by
    rw [ev2, hr, Ring.toE2_ringTarget, map_ev2, map_ev2, map_ev2]
theorem runsO_ringPhase6 (M : Mem) (sh : Shape) (sl : List SliceClaim) (st : List StackClaim6)
    (hok : ringOK sh sl) (svT svS vs : List C2) (a : ℕ) (v : C2)
    (hv : sl.map (fun c ↦ List.ofFn c.s) = [svT.map (ev2 M), svS.map (ev2 M)] →
      st.map (·.2) = vs.map (ev2 M) → ev2 M v = (claimOf6 sl st
        ((((ring6Cells (a + 9) v).ft.map (ev2 M), (ring6Cells (a + 9) v).gt.map (ev2 M)),
          ((ring6Cells (a + 9) v).fs.map (ev2 M), (ring6Cells (a + 9) v).gs.map (ev2 M))),
          ev2 M (ring6Cells (a + 9) v).lam)).2) :
    RunsO M (layRing6 sh.gRing a) (ringPhase6 sh sl st)
      (fun out ↦ sl.map (fun c ↦ List.ofFn c.s) = [svT.map (ev2 M), svS.map (ev2 M)] →
        st.map (·.2) = vs.map (ev2 M) → RingPhRep sl st M (ring6Cells (a + 9) v) out) := by
  intro hpw
  have hg : sh.gRing ≤ 64 := hok.2.1
  have e : layRing6 sh.gRing a = [] ++ ([.b (.d a 0)] ++ ([.b (.k (a + 9))] ++
      (([.b (.d (a + 9 + 1) sh.gRing)] ++
        (bl ((List.range 32).map fun i ↦ LEv.d (a + 9 + 10 + 9 * i) 0) ++ [])) ++ ([] ++ [])))) := by
    simp [layRing6, layItems, bl]
  have hpow : kToNat (lk M (a + 9 + 1 + 2)) < 2 ^ (64 - sh.gRing) :=
    hpw (a + 9 + 1) sh.gRing (by rw [e]; simp)
  rw [e] at hpw ⊢
  have hS : RunsO M ([.b (.d (a + 9 + 1) sh.gRing)] ++
      (bl ((List.range 32).map fun i ↦ LEv.d (a + 9 + 10 + 9 * i) 0) ++ []))
      (VerifierProgram.sampleChallenges 33) (fun cs ↦ cs.map e2OfE =
        ev2 M (ld2 (a + 9 + 1)) :: draws M (a + 9 + 10) 32 ∧ powOK sh.gRing (cs.headD 0)) := by
    show RunsO M _ (VerifierProgram.sampleChallenge >>= fun x ↦
      VerifierProgram.sampleChallenges 32 >>= fun xs ↦ pure (x :: xs)) _
    refine runsO_bind (runsO_sample M (a + 9 + 1) sh.gRing) fun x hx ↦
      runsO_bind (runsO_samples M 32 (a + 9 + 10)) fun xs hxs ↦ runsO_pure ⟨by rw [List.map_cons, hx.1, hxs], ?_⟩
    rw [List.headD_cons, powOK_iff_lane2 hg, hx.2]
    exact hpow
  unfold ringPhase6 ringBody
  refine runsO_bind (runsO_require hok) (fun _ _ ↦ runsO_bind (runsO_sep M a) fun _ _ ↦
    runsO_bind (p := VerifierProgram.readScalar) (runsO_readScalar M (a + 9)) fun _ _ ↦
    runsO_bind (p := VerifierProgram.sampleChallenges 33) hS fun cs hcs ↦
      runsO_bind (runsO_require hcs.2) fun _ _ ↦ runsO_pure ?_) hpw
  intro h1 h2
  have hO : ringOut6 cs = ((((ring6Cells (a + 9) v).ft.map (ev2 M), (ring6Cells (a + 9) v).gt.map (ev2 M)),
      ((ring6Cells (a + 9) v).fs.map (ev2 M), (ring6Cells (a + 9) v).gs.map (ev2 M))),
      ev2 M (ring6Cells (a + 9) v).lam) := by
    have b0 := ans_slice hcs.1 0 8 (by omega)
    have b1 := ans_slice hcs.1 8 8 (by omega)
    have b2 := ans_slice hcs.1 16 8 (by omega)
    have b3 := ans_slice hcs.1 24 8 (by omega)
    simp only [List.drop_zero, Nat.zero_add] at b0
    simp only [ringOut6, ring6Cells, List.map_map, Function.comp_def, b0, b1, b2, b3,
      List.drop_drop]
    rw [ground_ansE hcs.1 (j := 32) (by omega)]
  rw [hO]
  exact ⟨rfl, hv h1 h2⟩
theorem ringPhaseHar : RingPhaseHarStmt ringPhaseGen := by
  intro sh sl st hok hJ svT svS vs a gate c M _
  dsimp only [ringPhaseGen]
  have hlz : ∀ v : C2, (ring6Cells (a + 9) v).lam = ansAt (a + 9) 32 := fun _ ↦ rfl
  refine hsA_of_hs (hs_bind (hs_g2Zero _) fun z hz ↦ hs_bind (hs_g2Const (FE2.ofK FK.x) _)
    fun x hx ↦ hs_bind (tgt_ev2 hz hx svT _ _) fun tT hT ↦ hs_bind (tgt_ev2 hz hx svS _ _)
    fun tS hS' ↦ hs_bind (hs_hornerG hz _ (placeC tT tS vs)) fun v hvv ↦ hs_pure ?_)
  refine runsO_ringPhase6 M sh sl st hok svT svS vs a v fun h1 h2 ↦ ?_
  obtain ⟨cT, cS, rfl⟩ : ∃ cT cS, sl = [cT, cS] := by
    rcases sl with _ | ⟨cT, _ | ⟨cS, _ | ⟨c3, rest⟩⟩⟩ <;> simp at h1
    exact ⟨cT, cS, rfl⟩
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h1
  simp only [claimOf6, Ring.batch, List.getD_cons_zero, List.getD_cons_succ]
  rw [map_placeRing, ← List.length_map (f := fun c : StackClaim6 ↦ c.2), map_placeRing, dotF_powersF, h2]
  simp only [ringOf, Ring.ringClaim, h1.1, h1.2]
  dsimp only [ring6Cells] at hT hS' ⊢
  rw [← hT, ← hS', ← map_placeC]
  show FE2.toE2 (v.val M) = _
  rw [hvv, toE2_polyEvalF, ← map_ev2]
  rfl
end Lvm6.QC
end ScopeLvm6QCRing6
section ScopeLvm6VTwC
set_option autoImplicit false
namespace Lvm6.V.C44
open LeanVM.Parameters Lvm Lvm6
end Lvm6.V.C44
namespace Lvm6.V.C44
open LeanVM.Parameters Lvm Lvm6
theorem two_E2' : (2 : E2) = 0 := CharTwo.two_eq_zero
theorem eqPt_cons' (a b : E2) (x y : List E2) : eqPt (a :: x) (b :: y) = (1 + a + b) * eqPt x y := by
  unfold eqPt
  rw [List.zipWith_cons_cons, List.prod_cons]
  linear_combination (a * b * (List.zipWith (fun r t ↦ r * t + (1 + r) * (1 + t)) x y).prod) * two_E2'
theorem eqPt_bitsF' : ∀ (y : List E2) (w n : ℕ), eqPt (E2V.bitsF w n) y = E2V.eqAtF (y.take n) w
  | _, _, 0 => by simp [E2V.bitsF, eqPt]
  | [], _, _ + 1 => by simp [E2V.bitsF, eqPt]
  | y0 :: y, w, n + 1 => by
    rw [E2V.bitsF, eqPt_cons', eqPt_bitsF' y (w / 2) n, List.take_succ_cons, E2V.eqAtF_succ]
    split_ifs
    · linear_combination (E2V.eqAtF (y.take n) (w / 2)) * two_E2'
    · ring
end Lvm6.V.C44
namespace Lvm6.V
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Finset
end Lvm6.V
end ScopeLvm6VTwC
