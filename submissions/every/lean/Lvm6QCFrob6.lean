/-
  Stage 1 (`EV-HPQ2 + FROB6`): LoopIR `Q` circuit gadgets, verifier program, and HAR proofs for the
  logarithmic Frobenius ring switch (`FROB6` / `RF6`, `Lvm6.FrobK`) on `every` (`M = 22`).

  Replaces the two `64`-slice openings (`2 × E(64) = 2,048 B`) and the `33`-challenge `ringPhase6`
  (`2 × tgtG` + `2 × ringWeightGen`) with:
  * `frobPhase6` / `layFrob6`: bind `B`, merge challenge `μ` (`G 1`), `6` halvings (`E 1, G 1`),
    and single batch challenge `λ₀` (`G gRing`) — saving `-1,896 B` wire and `206` STREAM lanes.
  * `frobValG` (`valFoldG`), `frobPhaseGen`, `frobPhaseHar`: LoopIR gadget and HAR proving exact
    execution of `frobPhase6` and Horner batching over `placeCFrob vF vs`.
  * `frobPowsG`, `dotKG`, `upsGoG`, `upsG`, `mulPowsG`, `cfListG`, `zipMulG`, `frobWeightGen`,
    `frobWeightHar`, `frobClaimG`, `frobClaim_ok`: exact `ClaimAt` HAR matching
    `((FrobB.merge μ (sliceB ptT omT vT) (sliceB ptS omS vS)).halves rl).claim`, reusing `Lvm6.QC.wG`.
-/
import Lvm6FrobK
import Lvm6QCRing6
import Lvm6QCFinB

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Lvm6.QC.Frob6

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6 Lvm6.QK Lvm6.QC Lvm6.FrobK
open Lvm6.Ring (ringWeight)
open Finset

variable {c : Ctx} {M : Mem}

/-! ## Pure helper lemmas bridging `FE2` arithmetic, `frobFE2`, `ringWeight`, and `FrobB` -/

private theorem fe2_sq_eq (x : FE2) : FE2.sq x = x * x :=
  FE2.toE2_injective (by rw [FE2.toE2_sq, FE2.fe2_mul_eq])

private theorem fe2_mulK_eq (a : FE2) (k : FK) : FE2.mulK a k = FE2.ofK k * a :=
  FE2.toE2_injective (by rw [FE2.toE2_mulK, FE2.fe2_mul_eq, FE2.toE2_ofK, mul_comm])

private theorem sqN_foldl_eq_frobFE2 : ∀ (k : ℕ) (x : FE2),
    (List.range k).foldl (fun a _ ↦ a * a) x = frobFE2 k x
  | 0, x => rfl
  | k + 1, x => by
    rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
    simp only [frobFE2, fe2_sq_eq]
    exact sqN_foldl_eq_frobFE2 k (x * x)

private theorem zipFold_eqPt (y : List E2) : ∀ (a : E2) (r : List E2),
    (List.zip r y).foldl (fun product (p : E2 × E2) ↦ product * (1 + p.1 + p.2)) a = a * eqPt r y
  | a, [] => by simp [eqPt]
  | a, r₀ :: rs => by
    cases y with
    | nil => simp [eqPt]
    | cons y₀ ys =>
      simp only [List.zip_cons_cons, List.foldl_cons, eqPt, List.zipWith_cons_cons, List.prod_cons]
      rw [zipFold_eqPt ys _ rs]
      have h2 : (2 : E2) = 0 := CharP.cast_eq_zero E2 2
      have h1 : 1 + r₀ + y₀ = r₀ * y₀ + (1 + r₀) * (1 + y₀) := by
        linear_combination -(r₀ * y₀) * h2
      rw [h1, mul_assoc]
      rfl

private theorem ringWeight_foldE (y : List E2) : ∀ (cs : List E2) (a : E2) (r : List E2),
    (cs.foldl (fun (acc : E2 × List E2) cc ↦
      (acc.1 + (List.zip acc.2 y).foldl (fun product (p : E2 × E2) ↦ product * (1 + p.1 + p.2)) cc,
        acc.2.map fun value ↦ value * value)) (a, r)).1 =
      a + ∑ k ∈ range cs.length, cs.getD k 0 * eqPt (r.map (frobE2 k)) y
  | [], a, _ => by simp
  | cc :: cs, a, r => by
    rw [List.foldl_cons, ringWeight_foldE y cs, zipFold_eqPt, List.length_cons,
      Finset.sum_range_succ', add_assoc]
    refine congrArg (a + ·) ?_
    rw [add_comm]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ ?_) ?_
    · rw [List.getD_cons_succ, List.map_map]
      refine congrArg (fun l ↦ cs.getD k 0 * eqPt l y) (List.map_congr_left fun v _ ↦ ?_)
      rw [Function.comp_apply]
      unfold frobE2
      rw [pow_succ', pow_mul, sq]
    · rw [List.getD_cons_zero]
      refine congrArg (fun l ↦ cc * eqPt l y) ?_
      exact (List.map_id'' (fun v ↦ frobE2_zero_idx v) r).symm

/-- `ringWeight r y cs = Σ_{k < |cs|} cs[k] · eq(φ^k(r), y)`. -/
theorem ringWeight_eqPt (r y cs : List E2) :
    ringWeight r y cs = ∑ k ∈ range cs.length, cs.getD k 0 * eqPt (r.map (frobE2 k)) y :=
  (ringWeight_foldE y cs 0 r).trans (zero_add _)

private theorem map_zipWith_mul_ev2 : ∀ (xs ys : List C2),
    (List.zipWith (· * ·) (xs.map (C2.val M)) (ys.map (C2.val M))).map FE2.toE2 =
      List.zipWith (· * ·) (xs.map (ev2 M)) (ys.map (ev2 M))
  | [], _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    simp only [List.map_cons, List.zipWith_cons_cons, FE2.fe2_mul_eq]
    exact congrArg (List.cons _) (map_zipWith_mul_ev2 xs ys)

private theorem getD_zipWith_mul (xs ys : List E2) (k : ℕ) (hx : k < xs.length) (hy : k < ys.length) :
    (List.zipWith (· * ·) xs ys).getD k 0 = xs.getD k 0 * ys.getD k 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_zipWith,
    List.getElem?_eq_getElem hx, List.getElem?_eq_getElem hy, Option.getD_some]

private theorem zip_fst_snd {α β : Type} : ∀ (l : List (α × β)), List.zip (l.map Prod.fst) (l.map Prod.snd) = l
  | [] => rfl
  | _ :: xs => congrArg (List.cons _) (zip_fst_snd xs)

private theorem getD_map_range (f : ℕ → E2) {n k : ℕ} (hk : k < n) :
    ((List.range n).map f).getD k 0 = f k := by
  simp [List.getD_eq_getElem?_getD, hk]

/-! ## Low-level LoopIR `BM` gadgets for `Lvm6.FrobK` -/

/-- `x^(2^k)` (`frobFE2 k x`), via `k` squarings (`sqN`). -/
def frobG (z : C2) (k : ℕ) (v : C2) : BM C2 := sqN z v k

theorem hs_frobG {z : C2} (hz : z.val M = 0) (k : ℕ) (v : C2) :
    Hs c M (frobG z k v) fun r ↦ r.val M = frobFE2 k (v.val M) :=
  hs_mono (hs_sqN hz v k) fun _ hr ↦ hr.trans (sqN_foldl_eq_frobFE2 k (v.val M))

/-- `ψ^k(x) = x^(2^((128 - k % 128) % 128))` (`invFrobFE2 k x`). -/
def invFrobG (z : C2) (k : ℕ) (v : C2) : BM C2 := frobG z ((128 - k % 128) % 128) v

theorem hs_invFrobG {z : C2} (hz : z.val M = 0) (k : ℕ) (v : C2) :
    Hs c M (invFrobG z k v) fun r ↦ r.val M = invFrobFE2 k (v.val M) :=
  hs_frobG hz ((128 - k % 128) % 128) v

/-- `[x, x², x⁴, …]` (`n` entries, `frobPowsF`). -/
def frobPowsG (z : C2) : ℕ → C2 → BM (List C2)
  | 0, _ => pure []
  | n + 1, x => g2Mul x x z >>= fun x2 ↦ frobPowsG z n x2 >>= fun xs ↦ pure (x :: xs)

theorem hs_frobPowsG {z : C2} (hz : z.val M = 0) : ∀ (n : ℕ) (x : C2),
    Hs c M (frobPowsG z n x) fun rs ↦ rs.map (C2.val M) = frobPowsF n (x.val M)
  | 0, _ => hs_pure rfl
  | n + 1, x =>
    hs_bind (hs_g2Mul x x z) fun x2 hx2 ↦
    hs_bind (hs_frobPowsG hz n x2) fun xs hxs ↦ hs_pure (by
      rw [List.map_cons, hxs, hx2, hz, add_zero, frobPowsF, fe2_sq_eq])

/-- `Σ_z tab_z · w_z` (`dotKF`), using one `g2Lin` per term (no `E2 × E2` products). -/
def dotKG (z : C2) : List FK → List C2 → BM C2
  | t :: ts, w :: ws => dotKG z ts ws >>= fun acc ↦ g2Lin t 0 acc w
  | _, _ => pure z

theorem hs_dotKG {z : C2} (hz : z.val M = 0) : ∀ (tab : List FK) (ws : List C2),
    Hs c M (dotKG z tab ws) fun r ↦ r.val M = dotKF tab (ws.map (C2.val M))
  | [], _ => hs_pure (by simp [hz, dotKF])
  | _ :: _, [] => hs_pure (by simp [hz, dotKF])
  | t :: ts, w :: ws =>
    hs_bind (hs_dotKG hz ts ws) fun acc hacc ↦
    hs_mono (hs_g2Lin t 0 acc w) fun r hr ↦ by
      rw [hr, add_zero, hacc, List.map_cons, dotKF, fe2_mulK_eq, add_comm]

/-- `[Σ_z tab_z · φ^k(ws_z)]` for `k = 0 … n − 1` (`upsGoF`). -/
def upsGoG (z : C2) (tab : List FK) : ℕ → List C2 → BM (List C2)
  | 0, _ => pure []
  | 1, ws => dotKG z tab ws >>= fun d ↦ pure [d]
  | n + 2, ws =>
      dotKG z tab ws >>= fun d ↦
      mapB (fun w ↦ g2Mul w w z) ws >>= fun ws2 ↦
      upsGoG z tab (n + 1) ws2 >>= fun rest ↦ pure (d :: rest)

theorem hs_upsGoG {z : C2} (hz : z.val M = 0) (tab : List FK) : ∀ (n : ℕ) (ws : List C2),
    Hs c M (upsGoG z tab n ws) fun rs ↦ rs.map (C2.val M) = upsGoF tab n (ws.map (C2.val M))
  | 0, _ => hs_pure rfl
  | 1, ws => hs_bind (hs_dotKG hz tab ws) fun d hd ↦ hs_pure (by
      simp [upsGoF, hd])
  | n + 2, ws =>
    hs_bind (hs_dotKG hz tab ws) fun d hd ↦
    hs_bind (hs_mapB (fun w ↦ g2Mul w w z) (fun w ↦ FE2.sq (w.val M))
      (fun w ↦ hs_mono (hs_g2Mul w w z) fun r hr ↦ by rw [hr, hz, add_zero, fe2_sq_eq]) ws)
      fun ws2 hws2 ↦
    hs_bind (hs_upsGoG hz tab (n + 1) ws2) fun rest hrest ↦ hs_pure (by
      rw [List.map_cons, hd, hrest, hws2]
      simp only [upsGoF, List.map_map]
      rfl)

/-- `υ_0 … υ_63` of a 64-entry slice weight vector (`upsF`). -/
def upsG (z : C2) (ws : List C2) : BM (List C2) := upsGoG z tau64L 64 ws

theorem hs_upsG {z : C2} (hz : z.val M = 0) (ws : List C2) :
    Hs c M (upsG z ws) fun rs ↦ rs.map (C2.val M) = upsF (ws.map (C2.val M)) :=
  hs_upsGoG hz tau64L 64 ws

/-- `[x·l₀, x²·l₁, x⁴·l₂, …]` (`mulPowsF`). -/
def mulPowsG (z : C2) : C2 → List C2 → BM (List C2)
  | _, [] => pure []
  | x, [l] => g2Mul x l z >>= fun p ↦ pure [p]
  | x, l :: l2 :: ls =>
      g2Mul x l z >>= fun p ↦
      g2Mul x x z >>= fun x2 ↦
      mulPowsG z x2 (l2 :: ls) >>= fun rest ↦ pure (p :: rest)

theorem hs_mulPowsG {z : C2} (hz : z.val M = 0) : ∀ (x : C2) (ls : List C2),
    Hs c M (mulPowsG z x ls) fun rs ↦ rs.map (C2.val M) = mulPowsF (x.val M) (ls.map (C2.val M))
  | _, [] => hs_pure rfl
  | x, [l] => hs_bind (hs_g2Mul x l z) fun p hp ↦ hs_pure (by
      simp [mulPowsF, hp, hz])
  | x, l :: l2 :: ls =>
    hs_bind (hs_g2Mul x l z) fun p hp ↦
    hs_bind (hs_g2Mul x x z) fun x2 hx2 ↦
    hs_bind (hs_mulPowsG hz x2 (l2 :: ls)) fun rest hrest ↦ hs_pure (by
      rw [List.map_cons, List.map_cons, mulPowsF, hp, hz, add_zero, hrest, hx2, hz, add_zero, fe2_sq_eq])

/-- `cfListF`: the `2^|ls|` halving coefficients `[cfL λ 0, …, cfL λ (2^|ls| − 1)]`. -/
def cfListG (z one : C2) : List C2 → BM (List C2)
  | [] => pure [one]
  | lam :: ls =>
      cfListG z one ls >>= fun L ↦
      mulPowsG z lam L >>= fun R ↦ pure (L ++ R)

theorem hs_cfListG {z one : C2} (hz : z.val M = 0) (hone : one.val M = 1) : ∀ (ls : List C2),
    Hs c M (cfListG z one ls) fun rs ↦ rs.map (C2.val M) = cfListF (ls.map (C2.val M))
  | [] => hs_pure (by simp [cfListF, hone])
  | lam :: ls =>
    hs_bind (hs_cfListG hz hone ls) fun L hL ↦
    hs_bind (hs_mulPowsG hz lam L) fun R hR ↦ hs_pure (by
      rw [List.map_append, hR, hL, List.map_cons, cfListF_cons])

/-- Pairwise product `List.zipWith (· * ·)`. -/
def zipMulG (z : C2) : List C2 → List C2 → BM (List C2)
  | x :: xs, y :: ys => g2Mul x y z >>= fun p ↦ zipMulG z xs ys >>= fun rest ↦ pure (p :: rest)
  | _, _ => pure []

theorem hs_zipMulG {z : C2} (hz : z.val M = 0) : ∀ (xs ys : List C2),
    Hs c M (zipMulG z xs ys) fun rs ↦
      rs.map (C2.val M) = List.zipWith (· * ·) (xs.map (C2.val M)) (ys.map (C2.val M))
  | [], _ => hs_pure rfl
  | _ :: _, [] => hs_pure rfl
  | x :: xs, y :: ys =>
    hs_bind (hs_g2Mul x y z) fun p hp ↦
    hs_bind (hs_zipMulG hz xs ys) fun rest hrest ↦ hs_pure (by
      rw [List.map_cons, List.map_cons, List.map_cons, List.zipWith_cons_cons, hp, hz, add_zero, hrest])

/-- The value fold of the six Frobenius halvings (`valFoldF`). -/
def valFoldG (z : C2) : ℕ → List (C2 × C2) → C2 → BM C2
  | _, [], acc => pure acc
  | n, (R, lam) :: rls, acc =>
      invFrobG z (n / 2) R >>= fun rInv ↦
      g2Add acc rInv >>= fun left ↦
      g2Mul lam R left >>= fun next ↦
      valFoldG z (n / 2) rls next

theorem hs_valFoldG {z : C2} (hz : z.val M = 0) : ∀ (n : ℕ) (rls : List (C2 × C2)) (acc : C2),
    Hs c M (valFoldG z n rls acc) fun r ↦
      r.val M = valFoldF n (rls.map fun p ↦ (p.1.val M, p.2.val M)) (acc.val M)
  | _, [], acc => hs_pure rfl
  | n, (R, lam) :: rls, acc =>
    hs_bind (hs_invFrobG hz (n / 2) R) fun rInv hrInv ↦
    hs_bind (hs_g2Add acc rInv) fun left hleft ↦
    hs_bind (hs_g2Mul lam R left) fun next hnext ↦
    hs_mono (hs_valFoldG hz (n / 2) rls next) fun r hr ↦ by
      rw [hr, hnext, hleft, hrInv, List.map_cons, valFoldF]
      simp [add_comm]

/-! ## Frobenius weight gadget & `ClaimAt` HAR (replaces `2 × ringClaimG` in `Lvm6QCFinB`) -/

/-- The merged-and-halved Frobenius bundle of tree `(ptT, omT, vT)` and sponge `(ptS, omS, vS)`. -/
noncomputable def frobBundle (ptT : List E2) (omT : List E2) (vT : E2)
    (ptS : List E2) (omS : List E2) (vS : E2) (μ : E2) (rl : List (E2 × E2)) : FrobB :=
  (FrobB.merge μ (sliceB ptT (fun z ↦ omT.getD z 0) vT)
    (sliceB ptS (fun z ↦ omS.getD z 0) vS)).halves rl

/-- **Frobenius claim weight gadget** at point `x`: computes `csT = cf ⊙ ups(omT)` and
`csS = cf ⊙ (φ^k(μ) · ups(omS))`, evaluates both ring weights via `Lvm6.QC.wG`, and adds them. -/
def frobWeightGen (ptT omT ptS omS : List C2) (μ : C2) (lams : List C2) (x : List C2)
    (_gate : Cell) : BM C2 :=
  g2Zero μ >>= fun z ↦
  g2One z >>= fun one ↦
  cfListG z one lams >>= fun cf ↦
  upsG z omT >>= fun uT ↦
  upsG z omS >>= fun uS ↦
  mulPowsG z μ uS >>= fun muS ↦
  zipMulG z cf uT >>= fun csT ↦
  zipMulG z cf muS >>= fun csS ↦
  wG z x z ptT csT >>= fun wT ↦
  wG z x z ptS csS >>= fun wS ↦
  g2Add wT wS

/-- **HAR of `frobWeightGen`**: for 6 halving challenges `lams`, `frobWeightGen` evaluates the exact
weight `(frobBundle ...).C 0` at `x`. -/
theorem frobWeightHar (ptT omT ptS omS : List C2) (μ : C2) (lams : List C2) (x : List C2)
    (gate : Cell) (hlams : lams.length = 6) :
    Hs c M (frobWeightGen ptT omT ptS omS μ lams x gate) fun o ↦
      ∀ (vT vS : E2) (Rs : List E2), Rs.length = 6 →
        ev2 M o = (frobBundle (ptT.map (ev2 M)) (omT.map (ev2 M)) vT
          (ptS.map (ev2 M)) (omS.map (ev2 M)) vS (ev2 M μ)
          (List.zip Rs (lams.map (ev2 M)))).C 0 (x.map (ev2 M)) := by
  unfold frobWeightGen
  refine hs_bind (hs_g2Zero μ) fun z hz ↦
    hs_bind (hs_g2One z) fun one hone ↦ ?_
  have hone' : one.val M = 1 := by rw [hone, hz, add_zero]
  refine hs_bind (hs_cfListG hz hone' lams) fun cf hcf ↦
    hs_bind (hs_upsG hz omT) fun uT huT ↦
    hs_bind (hs_upsG hz omS) fun uS huS ↦
    hs_bind (hs_mulPowsG hz μ uS) fun muS hmuS ↦
    hs_bind (hs_zipMulG hz cf uT) fun csT hcsT ↦
    hs_bind (hs_zipMulG hz cf muS) fun csS hcsS ↦
    hs_bind (hs_wG hz x z ptT csT) fun wT hwT ↦
    hs_bind (hs_wG hz x z ptS csS) fun wS hwS ↦
    hs_mono (hs_g2Add wT wS) fun o ho vT vS Rs hRs ↦ ?_
  have hcfE : cf.map (ev2 M) = (List.range 64).map (cfL (lams.map (ev2 M))) := by
    rw [map_ev2, hcf, toE2_cfListF, List.length_map, hlams, ← map_ev2]
    rfl
  have huTE : uT.map (ev2 M) = (List.range 64).map (ups fun k ↦ (omT.map (ev2 M)).getD k 0) := by
    rw [map_ev2, huT, toE2_upsF]
    refine List.map_congr_left fun k _ ↦ ?_
    simp only [ups, upsT]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_map]
    cases omT[j]? <;> simp [ev2]
  have huSE : uS.map (ev2 M) = (List.range 64).map (ups fun k ↦ (omS.map (ev2 M)).getD k 0) := by
    rw [map_ev2, huS, toE2_upsF]
    refine List.map_congr_left fun k _ ↦ ?_
    simp only [ups, upsT]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_map]
    cases omS[j]? <;> simp [ev2]
  have hmuSE : muS.map (ev2 M) = (List.range 64).map fun k ↦
      frobE2 k (ev2 M μ) * ups (fun j ↦ (omS.map (ev2 M)).getD j 0) k := by
    rw [map_ev2, hmuS]
    exact toE2_mulPowsF 64 (μ.val M) _ (uS.map (C2.val M)) (by rwa [← map_ev2])
  have hcsTE : csT.map (ev2 M) = List.zipWith (· * ·) (cf.map (ev2 M)) (uT.map (ev2 M)) := by
    rw [map_ev2, hcsT, map_zipWith_mul_ev2]
  have hcsSE : csS.map (ev2 M) = List.zipWith (· * ·) (cf.map (ev2 M)) (muS.map (ev2 M)) := by
    rw [map_ev2, hcsS, map_zipWith_mul_ev2]
  have hcsT_len : (csT.map (ev2 M)).length = 64 := by
    rw [hcsTE, List.length_zipWith, hcfE, huTE, List.length_map, List.length_map, List.length_range]
    rfl
  have hcsS_len : (csS.map (ev2 M)).length = 64 := by
    rw [hcsSE, List.length_zipWith, hcfE, hmuSE, List.length_map, List.length_map, List.length_range]
    rfl
  have hwTE : ev2 M wT = ringWeight (ptT.map (ev2 M)) (x.map (ev2 M)) (csT.map (ev2 M)) := by
    rw [ev2, hwT, hz, map_ev2, map_ev2, map_ev2, ← Ring.toE2_ringWeight]
    rfl
  have hwSE : ev2 M wS = ringWeight (ptS.map (ev2 M)) (x.map (ev2 M)) (csS.map (ev2 M)) := by
    rw [ev2, hwS, hz, map_ev2, map_ev2, map_ev2, ← Ring.toE2_ringWeight]
    rfl
  have hzip_len : (List.zip Rs (lams.map (ev2 M))).length = 6 := by
    rw [List.length_zip, hRs, List.length_map, hlams, min_self]
  have hzip_snd : (List.zip Rs (lams.map (ev2 M))).map Prod.snd = lams.map (ev2 M) :=
    List.map_snd_zip (by rw [hRs, List.length_map, hlams])
  rw [ev2, ho, FE2.toE2_add]
  change ev2 M wT + ev2 M wS = _
  rw [hwTE, hwSE, ringWeight_eqPt, ringWeight_eqPt, hcsT_len, hcsS_len]
  unfold frobBundle
  rw [FrobB.halves_C0 _ _ (by simp [FrobB.merge, sliceB, hzip_len])]
  simp only [FrobB.merge, sliceB, hzip_snd]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk64 : k < 64 := Finset.mem_range.mp hk
  have hcT : (csT.map (ev2 M)).getD k 0 =
      cfL (lams.map (ev2 M)) k * ups (fun j ↦ (omT.map (ev2 M)).getD j 0) k := by
    rw [hcsTE, getD_zipWith_mul _ _ k (by rw [hcfE]; simp [hk64]) (by rw [huTE]; simp [hk64]),
      hcfE, huTE, getD_map_range _ hk64, getD_map_range _ hk64]
  have hcS : (csS.map (ev2 M)).getD k 0 =
      cfL (lams.map (ev2 M)) k * (frobE2 k (ev2 M μ) * ups (fun j ↦ (omS.map (ev2 M)).getD j 0) k) := by
    rw [hcsSE, getD_zipWith_mul _ _ k (by rw [hcfE]; simp [hk64]) (by rw [hmuSE]; simp [hk64]),
      hcfE, hmuSE, getD_map_range _ hk64, getD_map_range _ hk64]
  rw [hcT, hcS]
  ring

/-- **`ClaimAt` wrapper for `Lvm6QCFinB`** (`wBatchG` drop-in): replaces the two `ringClaimG`
entries with one single merged Frobenius stack claim. -/
def frobClaimG (ptT omT ptS omS : List C2) (μ : C2) (lams : List C2) (x : List C2) (gate : Cell) : BM C2 :=
  frobWeightGen ptT omT ptS omS μ lams x gate

theorem frobClaim_ok (Pre : Mem → Prop) (ptT omT ptS omS : List C2) (μ : C2) (lams : List C2)
    (hlams : lams.length = 6)
    (ptTv omTv ptSv omSv : List E2) (vT vS μv : E2) (rl : List (E2 × E2)) (hrl : rl.length = 6)
    (hpre : ∀ M, Pre M →
      ptT.map (ev2 M) = ptTv ∧ omT.map (ev2 M) = omTv ∧
      ptS.map (ev2 M) = ptSv ∧ omS.map (ev2 M) = omSv ∧
      ev2 M μ = μv ∧ lams.map (ev2 M) = rl.map Prod.snd) :
    ClaimAt Pre (frobBundle ptTv omTv vT ptSv omSv vS μv rl).claim
      (frobClaimG ptT omT ptS omS μ lams) := by
  intro c M hP x gate _
  refine hsA_of_hs (hs_mono (frobWeightHar ptT omT ptS omS μ lams x gate hlams) fun o ho ↦ ?_)
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hpre M hP
  have hRs : (rl.map Prod.fst).length = 6 := by simp [hrl]
  have hz := ho vT vS (rl.map Prod.fst) hRs
  rw [h1, h2, h3, h4, h5, h6, zip_fst_snd] at hz
  exact hz

/-! ## The `FROB6` phase oracle program, stream layout, cells, and `frobPhaseHar` -/

/-- `n` Frobenius halving rounds in the oracle program: read `R_i`, read nonce, draw `λ_i` at grind 1. -/
noncomputable def frobHalveProg : ℕ → VerifierProgram (List (E2 × E2))
  | 0 => pure []
  | n + 1 => do
      let R ← Whir.readF Whir.chalE2
      let _ ← VerifierProgram.readScalar
      let c ← VerifierProgram.sampleChallenge
      VerifierProgram.require (powOK 1 c)
      let rest ← frobHalveProg n
      pure ((R, e2OfE c) :: rest)

/-- Place the merged Frobenius claim at index 1 in the stack claim list. -/
def placeCFrob {α : Type} (rf : α) (st : List α) : List α :=
  st.take 1 ++ rf :: st.drop 1

/-- **The Frobenius switch program** (runs BEFORE `.B` under `ncard ≤ 1` `DoomSpec`!):
`G(1)` (`μ`), `6 × [E(1), G(1)]` (`(R_i, λ_i)`), returning `(μ, rls, fcl)`. -/
noncomputable def frobEnd6 (ptT omT : List E2) (vT : E2) (ptS omS : List E2) (vS : E2) :
    VerifierProgram (E2 × List (E2 × E2) × StackClaim6) := do
  let _ ← VerifierProgram.readScalar         -- μ nonce
  let cMu ← VerifierProgram.sampleChallenge  -- μ (G 1)
  VerifierProgram.require (powOK 1 cMu)
  let rls ← frobHalveProg 6
  let μ := e2OfE cMu
  pure (μ, rls, (frobBundle ptT omT vT ptS omS vS μ rls).claim)

/-- **The §6.5 batch-only program** (runs AFTER `.B` under `ncard ≤ L₀` `ringSpecU`!):
`B`, `G(gRing)` (`λ₀`), batching `placeCFrob fcl st`. -/
noncomputable def batchOnly6 (gRing : ℕ) (fcl : StackClaim6) (st : List StackClaim6) :
    VerifierProgram (E2 × StackClaim6) := do
  let _ ← Whir.chalE2.sep                    -- bind B
  let _ ← VerifierProgram.readScalar         -- λ₀ nonce
  let cLam ← VerifierProgram.sampleChallenge -- λ₀ (G gRing)
  VerifierProgram.require (powOK gRing cLam)
  let lam := e2OfE cLam
  pure (lam, Ring.batch lam (placeCFrob fcl st))

/-- **The combined `FROB6` + §6.5 oracle program** (`frobEnd6` followed by `batchOnly6`):
`G(1)` (`μ`), `6 × [E(1), G(1)]` (`(R_i, λ_i)`), `B`, `G(gRing)` (`λ₀`). -/
noncomputable def frobPhase6 (gRing : ℕ) (ptT omT : List E2) (vT : E2) (ptS omS : List E2) (vS : E2)
    (st : List StackClaim6) : VerifierProgram (E2 × List (E2 × E2) × E2 × StackClaim6) := do
  let (μ, rls, fcl) ← frobEnd6 ptT omT vT ptS omS vS
  let (lam, cl) ← batchOnly6 gRing fcl st
  pure (μ, rls, lam, cl)

/-- **The stream layout of `frobEnd6`** from lane `a`:
`G(1)` (`a`, +10), `6 × [E(1), G(1)]` (`a+10`, +72), end `a+82`. -/
def layFrobEnd6 (a : ℕ) : List OEv :=
  bl (layItems ([.G 1] ++ Lvm6.rep 6 [.E 1, .G 1]) a)

/-- **The stream layout of `batchOnly6`** from lane `b`:
`B` (`b`, +9), `G(gRing)` (`b+9`, +10), end `b+19`. -/
def layBatchOnly6 (gRing b : ℕ) : List OEv :=
  [.b (.d b 0)] ++ bl (layItems [.G gRing] (b + 9))

/-- **The stream layout of `frobPhase6`** from lane `a`:
`frobEnd6` (`a`, +82) then `batchOnly6` (`a+82`, +19). -/
def layFrob6 (gRing a : ℕ) : List OEv :=
  layFrobEnd6 a ++ layBatchOnly6 gRing (a + 82)

/-- The cells produced by `frobPhaseGen`. -/
structure FrobPhC where
  mu : C2
  rls : List (C2 × C2)
  lam : C2
  frobVal : C2
  batchVal : C2

/-- The cells read directly from stream lane `a` for `frobPhase6`. -/
def frob6Cells (a : ℕ) (frobVal batchVal : C2) : FrobPhC where
  mu := ld2 (a + 1)
  rls := (List.range 6).map fun i ↦ (ld2 (a + 10 + 12 * i), ld2 (a + 13 + 12 * i))
  lam := ld2 (a + 92)
  frobVal := frobVal
  batchVal := batchVal

/-- **The `FROB6` phase generator** in LoopIR `Q`: `c0 = vT + μ·vS`, `valFoldG 64 rls c0`,
then Horner at `λ₀` over `placeCFrob vF vs`. -/
def frobPhaseGen (_gRing : ℕ) (vT vS : C2) (vs : List C2) (a : ℕ) (_gate : Cell) : BM FrobPhC :=
  let mu := ld2 (a + 1)
  let rls := (List.range 6).map fun i ↦ (ld2 (a + 10 + 12 * i), ld2 (a + 13 + 12 * i))
  let lam := ld2 (a + 92)
  g2Zero lam >>= fun z ↦
  g2Mul mu vS vT >>= fun c0 ↦
  valFoldG z 64 rls c0 >>= fun vF ↦
  hornerG z lam (placeCFrob vF vs) >>= fun vB ↦
  pure (frob6Cells a vF vB)

/-- The `FrobPhC` cells represent the output of `frobPhase6`. -/
def FrobPhRep (ptT omT : List E2) (vT : E2) (ptS omS : List E2) (vS : E2)
    (st : List StackClaim6) (M : Mem) (o : FrobPhC)
    (out : E2 × List (E2 × E2) × E2 × StackClaim6) : Prop :=
  ev2 M o.mu = out.1 ∧
  o.rls.map (fun p ↦ (ev2 M p.1, ev2 M p.2)) = out.2.1 ∧
  ev2 M o.lam = out.2.2.1 ∧
  out.2.2.2 = Ring.batch out.2.2.1
    (placeCFrob (frobBundle ptT omT vT ptS omS vS out.1 out.2.1).claim st) ∧
  ev2 M o.frobVal = (frobBundle ptT omT vT ptS omS vS out.1 out.2.1).claim.2 ∧
  ev2 M o.batchVal = out.2.2.2.2

private theorem layFrobHalve_eq : ∀ (n b : ℕ),
    bl (layItems (Lvm6.rep n [.E 1, .G 1]) b) =
      match n with
      | 0 => []
      | m + 1 => bl (layItems [.E 1] b) ++
          ([.b (.k (b + 2))] ++ ([.b (.d (b + 3) 1)] ++
            ([] ++ (bl (layItems (Lvm6.rep m [.E 1, .G 1]) (b + 12)) ++ []))))
  | 0, _ => rfl
  | m + 1, b => by
    have hstep : Lvm6.rep (m + 1) [.E 1, .G 1] = [.E 1] ++ ([.G 1] ++ Lvm6.rep m [.E 1, .G 1]) := rfl
    rw [hstep, layItems_append, layItems_append]
    simp only [bl, List.map_append, layEnd, layItems, List.map_cons, List.append_nil,
      List.cons_append, List.nil_append]

private theorem runsO_frobHalveProg (M : Mem) : ∀ (n b : ℕ),
    RunsO M (bl (layItems (Lvm6.rep n [.E 1, .G 1]) b)) (frobHalveProg n)
      (fun rls ↦ rls = (List.range n).map fun i ↦ (ev2 M (ld2 (b + 12 * i)), ev2 M (ld2 (b + 12 * i + 3))))
  | 0, _ => runsO_pure rfl
  | n + 1, b => by
    intro hpw
    have hsplit := layFrobHalve_eq (n + 1) b
    have hpow : kToNat (lk M (b + 3 + 2)) < 2 ^ (64 - 1) :=
      hpw (b + 3) 1 (by rw [hsplit]; simp)
    rw [hsplit] at hpw ⊢
    refine runsO_bind (runsO_readF M b) (fun R hR ↦
      runsO_bind (runsO_readScalar M (b + 2)) fun _ _ ↦
      runsO_bind (runsO_sample M (b + 3) 1) fun c hc ↦
      runsO_bind (runsO_require (by rw [powOK_iff_lane2 (by omega), hc.2]; exact hpow)) fun _ _ ↦
      runsO_bind (runsO_frobHalveProg M n (b + 12)) fun rest hrest ↦
      runsO_pure ?_) hpw
    rw [hR, hc.1, hrest, List.range_succ_eq_map, List.map_cons, List.map_map]
    refine congrArg₂ List.cons rfl (List.map_congr_left fun i _ ↦ ?_)
    simp only [Function.comp_apply]
    have h1 : b + 12 + 12 * i = b + 12 * (i + 1) := by omega
    rw [h1]

private theorem layFrobEnd6_split (a : ℕ) :
    layFrobEnd6 a =
      [.b (.k a)] ++ ([.b (.d (a + 1) 1)] ++ ([] ++ (bl (layItems (Lvm6.rep 6 [.E 1, .G 1]) (a + 10)) ++ []))) := by
  simp only [layFrobEnd6, layItems_append, bl, List.map_append]
  have h1 : layItems [.G 1] a = [.k a, .d (a + 1) 1] := rfl
  have h2 : layEnd [.G 1] a = a + 10 := by simp [layEnd]
  rw [h1, h2]
  simp

private theorem layBatchOnly6_split (gRing b : ℕ) :
    layBatchOnly6 gRing b =
      [.b (.d b 0)] ++ ([.b (.k (b + 9))] ++ ([.b (.d (b + 10) gRing)] ++ ([] ++ []))) := by
  simp only [layBatchOnly6, bl]
  have h4 : layItems [.G gRing] (b + 9) = [.k (b + 9), .d (b + 10) gRing] := rfl
  rw [h4]
  simp

/-- **`frobEnd6` runs on `layFrobEnd6 a`.** -/
theorem runsO_frobEnd6 (M : Mem) (ptT omT : List E2) (vT : E2) (ptS omS : List E2) (vS : E2) (a : ℕ) :
    RunsO M (layFrobEnd6 a) (frobEnd6 ptT omT vT ptS omS vS)
      (fun out ↦ out.1 = ev2 M (ld2 (a + 1)) ∧
        out.2.1 = (List.range 6).map (fun i ↦ (ev2 M (ld2 (a + 10 + 12 * i)), ev2 M (ld2 (a + 13 + 12 * i)))) ∧
        out.2.2 = (frobBundle ptT omT vT ptS omS vS out.1 out.2.1).claim) := by
  intro hpw
  have hsplit := layFrobEnd6_split a
  have hpow1 : kToNat (lk M (a + 1 + 2)) < 2 ^ (64 - 1) :=
    hpw (a + 1) 1 (by rw [hsplit]; simp)
  rw [hsplit] at hpw ⊢
  unfold frobEnd6
  refine runsO_bind (runsO_readScalar M a) (fun _ _ ↦
    runsO_bind (runsO_sample M (a + 1) 1) fun cMu hcMu ↦
    runsO_bind (runsO_require (by rw [powOK_iff_lane2 (by omega), hcMu.2]; exact hpow1)) fun _ _ ↦
    runsO_bind (runsO_frobHalveProg M 6 (a + 10)) fun rls hrls ↦
    runsO_pure ?_) hpw
  refine ⟨hcMu.1, ?_, rfl⟩
  rw [hrls]
  refine List.map_congr_left fun i _ ↦ ?_
  have h1 : a + 10 + 12 * i + 3 = a + 13 + 12 * i := by omega
  rw [h1]

/-- **`batchOnly6` runs on `layBatchOnly6 gRing b`.** -/
theorem runsO_batchOnly6 (M : Mem) (gRing : ℕ) (hg : gRing ≤ 64)
    (fcl : StackClaim6) (st : List StackClaim6) (b : ℕ) :
    RunsO M (layBatchOnly6 gRing b) (batchOnly6 gRing fcl st)
      (fun out ↦ out.1 = ev2 M (ld2 (b + 10)) ∧
        out.2 = Ring.batch out.1 (placeCFrob fcl st)) := by
  intro hpw
  have hsplit := layBatchOnly6_split gRing b
  have hpowL : kToNat (lk M (b + 10 + 2)) < 2 ^ (64 - gRing) :=
    hpw (b + 10) gRing (by rw [hsplit]; simp)
  rw [hsplit] at hpw ⊢
  unfold batchOnly6
  refine runsO_bind (runsO_sep M b) (fun _ _ ↦
    runsO_bind (runsO_readScalar M (b + 9)) fun _ _ ↦
    runsO_bind (runsO_sample M (b + 10) gRing) fun cLam hcLam ↦
    runsO_bind (runsO_require (by rw [powOK_iff_lane2 hg, hcLam.2]; exact hpowL)) fun _ _ ↦
    runsO_pure ⟨hcLam.1, rfl⟩) hpw

/-- **`frobPhaseHar` (complete proof)**: LoopIR `frobPhaseGen` re-executes `frobPhase6`
(`frobEnd6` before `.B`, then `batchOnly6` from `.B`) and produces exact cells for `μ`,
`(R_i, λ_i)`, `λ₀`, `frobVal`, and the batched claim value. -/
theorem frobPhaseHar (gRing : ℕ) (hg : gRing ≤ 64)
    (ptT omT : List E2) (vT : E2) (ptS omS : List E2) (vS : E2)
    (st : List StackClaim6) (vTc vSc : C2) (vs : List C2) (a : ℕ) (gate : Cell) :
    HsA c M (frobPhaseGen gRing vTc vSc vs a gate) fun o ↦
      RunsO M (layFrob6 gRing a) (frobPhase6 gRing ptT omT vT ptS omS vS st)
        (fun out ↦ ev2 M vTc = vT → ev2 M vSc = vS → st.map (·.2) = vs.map (ev2 M) →
          FrobPhRep ptT omT vT ptS omS vS st M o out) := by
  unfold frobPhaseGen
  refine hsA_of_hs (hs_bind (hs_g2Zero _) fun z hz ↦
    hs_bind (hs_g2Mul _ vSc vTc) fun c0 hc0 ↦
    hs_bind (hs_valFoldG hz 64 _ c0) fun vF hvF ↦
    hs_bind (hs_hornerG hz _ (placeCFrob vF vs)) fun vB hvB ↦ hs_pure ?_)
  have hlay : layFrob6 gRing a = layFrobEnd6 a ++ (layBatchOnly6 gRing (a + 82) ++ []) := by
    simp [layFrob6]
  rw [hlay]
  unfold frobPhase6
  refine runsO_bind (runsO_frobEnd6 M ptT omT vT ptS omS vS a) fun ⟨μ, rls, fcl⟩ ⟨hμ, hrls, hfcl⟩ ↦
    runsO_bind (runsO_batchOnly6 M gRing hg fcl st (a + 82)) fun ⟨lam, cl⟩ ⟨hlam, hcl⟩ ↦
    runsO_pure ?_
  dsimp only at hμ hrls hfcl hlam hcl ⊢
  intro hvT hvS hst
  have h92 : a + 82 + 10 = a + 92 := by omega
  rw [h92] at hlam
  have hrls_eq : ((List.range 6).map fun i ↦ (ld2 (a + 10 + 12 * i), ld2 (a + 13 + 12 * i))).map
      (fun p ↦ (ev2 M p.1, ev2 M p.2)) = rls := by
    rw [hrls, List.map_map]; rfl
  have hvF_eq : ev2 M vF =
      (frobBundle ptT omT vT ptS omS vS μ rls).claim.2 := by
    unfold frobBundle FrobB.claim
    rw [FrobB.halves_c]
    simp only [FrobB.merge, sliceB]
    have hmap : (((List.range 6).map fun i ↦ (ld2 (a + 10 + 12 * i), ld2 (a + 13 + 12 * i))).map
        (fun p ↦ (p.1.val M, p.2.val M))).map (fun p ↦ (FE2.toE2 p.1, FE2.toE2 p.2)) = rls := by
      rw [← hrls_eq, List.map_map]; rfl
    show FE2.toE2 (vF.val M) = _
    rw [hvF, toE2_valFoldF, hmap, hc0, FE2.toE2_add, FE2.fe2_mul_eq]
    change valFold 64 rls (ev2 M (ld2 (a + 1)) * ev2 M vSc + ev2 M vTc) = _
    rw [← hμ, hvT, hvS, add_comm]
  have hvB_eq : ev2 M vB = (Ring.batch lam (placeCFrob fcl st)).2 := by
    simp only [Ring.batch]
    have hm : (placeCFrob fcl st).map (·.2) = (placeCFrob vF vs).map (ev2 M) := by
      simp only [placeCFrob, List.map_append, List.map_cons, List.map_take, List.map_drop, hfcl, hvF_eq, hst]
    rw [← List.length_map (f := fun x : StackClaim6 ↦ x.2), dotF_powersF, hm]
    show FE2.toE2 (vB.val M) = _
    rw [hvB, toE2_polyEvalF, ← map_ev2]
    change polyEvalF _ (ev2 M (ld2 (a + 92))) = _
    rw [← hlam]
  refine ⟨hμ.symm, hrls_eq, hlam.symm, ?_, hvF_eq, ?_⟩
  · rw [hcl, hfcl]
  · change ev2 M vB = cl.2; rw [hcl, hvB_eq]

#print axioms frobWeightHar
#print axioms frobClaim_ok
#print axioms runsO_frobEnd6
#print axioms runsO_batchOnly6
#print axioms frobPhaseHar

end Lvm6.QC.Frob6
