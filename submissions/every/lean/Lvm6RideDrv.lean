-- New for M-c3b (C7 stage 2, package 3, items A and B): the riders' driver (typed zerocheck and wiring, the sponge
-- core's layers, its input end and middle chain, the link), the joint stage-2 program, the sanity case without
-- riders, and the tie of the program to `stage2A`'s tree items.
import Lvm6RideProg
import Lvm6QKFollow
import Lvm6SpProg
import Lvm6TyStmt
import Lvm6KTreeSpec

/-!
# The drivers and the joint program

* **`drv Ti pw acc`** (`Driver RSt`): the riders' preamble (`τ`, the caller's `r` and `Y` values, the core head's
  `sl` and `c_st`, the link's 17 draws: `stage2A`'s `tauE ++ callerE ++ coreHeadE ++ linkDrawsE`), each sub-chain's
  start claim in plain form, and its end program (`Rider.ends`, `directions/M-c3/WIRE.md` §2):
  - `zc`: `A B C`, `γ`; `endF = eqPre(τ, r_x)·(A·B + C)` (start 0);
  - `wire`: `vs`, `rv`, A23 (`accProgE`, `κ`, `hs`, `t`); `endF = wGE γ vs·(Σ rv + virt(r_y))` (start `wBatchE γ v`);
  - `spL0..2`: `t₀ t₁ t₂`, `β`; `endF = eqPre(point, x_{<15})·⟨eq(x_{≥15}), w⟩·(t₀ + (1 + t₁)·t₂)`, the next layer's
    claim from `t` and `β` (start `value + ι`, `layer6Multi`'s);
  - `spEnd`: the 64 slices; `endF = Σ_z spWtB(…)·s_z` (start: the last layer's value);
  - `spOut`: `c_out`; `endF = midWtB(sl, ϱ)·c_out` (start `c_st`);
  - `link`: its four values; `endF` = `ksLinkProgE2`'s closing (start 0).
* **`rideProg`**, **`rideProgS`**: the tree phase hosting riders, then the sponge batch's `TreeOut` (`SP.spS`) and the
  typed claims (`claimsOnStack`) read off the driver's state: one program in place of `tree`, `sponge`, `typed`.
* **B, sanity**: `treeProgR_nil`: with no riders (`P = []`) and a preamble that only returns, `treeProgR` is
  today's `treeProg`.
* **B, tie**: `treeProgR_follows`: the program follows `treeItemsR P κ pre` for any driver whose preamble and end
  programs follow their items; `tie_P2`: at `κ = 18` those are `stage2A`'s tree items (`decide`), so
  `rideTree_follows_stage2A`: `treeProgR (drv …) P2 18` follows `opsOf L17 (itemsOf (treeEA P2 preE))`.
-/

set_option autoImplicit false

/-- **The continuation rows at stage 2** (the rider rounds' trace: `B = 2,934` blocks; `K₁ = 3,471`, `K₂ = 3,936`
unchanged). M-c7: the same list as `SP.contRows6`, switched in place. -/
abbrev Lvm6.SP.contRows2 : List ℕ := Lvm6.SP.contRows6  -- M-c7: `SP.contRows6` itself is at `B = 2,934` now

namespace Lvm6.K.RideP

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr (Shape)
open Lvm.E2V Lvm6.KPack
open Finset

/-! ## A. The driver -/

/-- The riders' state: what the typed and sponge chains have read and drawn so far. -/
structure RSt where
  τ : List E2 := []
  rx : List E2 := []
  abc : List E2 := []
  γ : E2 := 0
  ry : List E2 := []
  vs : List E2 := []
  rv : List E2 := []
  r : List E2 := []
  v : List E2 := []
  sl : List E2 := []
  cst : E2 := 0
  kchal : List E2 := []
  cl : KClaim E2 := ⟨0, [], [], []⟩
  ϱm : List E2 := []
  cout : E2 := 0
  en : EndOut := ⟨[], [], []⟩
  lpt : List E2 := []
  lfin : E2 := 0
  vals : List E2 := []

/-- The sponge's instance coordinates (`2^12` rows), the link's split. -/
abbrev hS : ℕ := 12

/-- The riders' preamble (`tauE ++ callerE ++ coreHeadE ++ linkDrawsE`). -/
def drvPre : VerifierProgram RSt :=
  e2Samples Ty.gTau Lvm.Typed.xVars >>= fun τ ↦ e2Samples gC1 hS >>= fun r ↦ e2Reads 25 >>= fun v ↦
  gPoint KB.gSegB 7 >>= fun sl ↦ e2Read >>= fun cst ↦ e2Samples gC1 (hS + 5) >>= fun kchal ↦
  pure { τ := τ, r := r, v := v, sl := sl, cst := cst, kchal := kchal, cl := KB.firstClaimB r (sl.take 3) (sl.drop 3) v cst }

/-- The layer index of a sponge-layer rider. -/
def spStep : Ride.Rider → ℕ
  | .spL1 => 1
  | .spL2 => 2
  | _ => 0

/-- Each sub-chain's start claim in plain form. -/
def drvStart (r : Ride.Rider) (d : RSt) : E2 :=
  match r with
  | .zc => 0
  | .wire => Ty.wBatchE d.γ d.abc
  | .spL0 | .spL1 | .spL2 => d.cl.value + KB.iotaSB hS (spStep r) d.cl
  | .spEnd => d.cl.value
  | .spOut => d.cst
  | .link => 0

/-- A sponge layer's end: `t`, `β`; `endF` in plain form and the next claim (`layerTailB`'s). -/
def spLayerEnd (pt : List E2) (d : RSt) : VerifierProgram (E2 × RSt) :=
  e2Reads 3 >>= fun t ↦ e2Sample gC2 >>= fun beta ↦
  let k := d.cl.point.length
  pure (RideS.eqPre d.cl.point (pt.take k) *
      (dotF ((eqKernelF (pt.drop k)).take keccakBits) d.cl.weights *
        (t.getD 0 0 + (1 + t.getD 1 0) * t.getD 2 0)),
    { d with cl := ⟨t.getD 0 0 + beta * (t.getD 1 0 + beta * t.getD 2 0), [], pt.take k,
      linearTransposeF (batchWF (pt.drop k) beta)⟩ })

/-- Each sub-chain's end program (`Rider.ends`). -/
def drvEnd (Ti : Ty.TInst6) (pw : ℕ → Lvm.FK) (acc : List E2 × E2) (r : Ride.Rider) (pt : List E2) (d : RSt) :
    VerifierProgram (E2 × RSt) :=
  match r with
  | .zc => e2Reads 3 >>= fun v ↦ e2Sample Ty.gGamma >>= fun γ ↦
      pure (RideS.eqPre d.τ pt * (v.getD 0 0 * v.getD 1 0 + v.getD 2 0), { d with rx := pt, abc := v, γ := γ })
  | .wire => e2Reads 4 >>= fun vs ↦ e2Reads 4 >>= fun rv ↦
      Ty.accProgE Ti.Q Ti.lay acc.2 acc.1 (d.rx ++ pt) vs >>= fun _ ↦
      pure (Ty.wGE d.γ vs * (sumF rv + Ty.virtE Ti pw pt), { d with ry := pt, vs := vs, rv := rv })
  | .spL0 | .spL1 | .spL2 => spLayerEnd pt d
  | .spEnd => e2Reads 64 >>= fun s ↦
      pure (∑ z ∈ range 64, KB.spWtB (d.cl.point.drop hS) d.cl.weights pt z * s.getD z 0,
        { d with en := ⟨pt, d.cl.point.take hS ++ pt, s⟩ })
  | .spOut => e2Read >>= fun cout ↦ pure (KB.midWtB (d.sl.take 3) (d.sl.drop 3) pt * cout, { d with ϱm := pt, cout := cout })
  | .link => e2Reads 4 >>= fun vals ↦
      let e := contShiftF SP.contRows2 (d.kchal.take hS) pt * vals.getD 0 0 +
        eqEvalF (d.kchal.take hS) pt * (vals.getD 1 0 + vals.getD 2 0 + selXF 10 pt * vals.getD 3 0)
      pure (e, { d with lpt := pt, lfin := e, vals := vals })

/-- **The driver** of stage 2's riders (typed instance `Ti`, public words `pw`, incoming accumulator `acc`). -/
def drv (Ti : Ty.TInst6) (pw : ℕ → Lvm.FK) (acc : List E2 × E2) : Driver RSt :=
  ⟨drvPre, drvStart, drvEnd Ti pw acc⟩

/-! ## The joint program -/

/-- The sponge caller's output read off the state. -/
def spOutOf (d : RSt) : SpOut := (d.r, d.v, (⟨d.sl, d.cst, d.cl, d.ϱm, d.cout⟩, d.en))

/-- The link's output read off the state. -/
def linkOf (d : RSt) : SP.LinkOut := (d.kchal, (d.lpt, d.lfin), d.vals)

/-- **The stage-2 tree, sponge and typed phases in one program**: the tree hosting riders, then the sponge
batch's `TreeOut` and the typed claims from the driver's state. -/
def rideProg (Ti : Ty.TInst6) (pw : ℕ → Lvm.FK) (acc : List E2 × E2) (κ : ℕ) :
    VerifierProgram (TreeOut × Lvm6.TreeOut × List Lvm6.StackClaim6) :=
  treeProgR (drv Ti pw acc) Ride.P2 κ >>= fun r ↦
    pure (r.1, SP.spS (spOutOf r.2) (linkOf r.2), Ty.claimsOnStack (Ty.typedClaimsE Ti r.2.ry r.2.rv))

/-- The shapes the joint program serves: the tree's (`treeProgS29`), the sponge's, the typed phase's. -/
def RideShapeOK (sh : Lvm6.Shape) : Prop :=
  (sh.M = sh.logN + 5 ∧ 4 ≤ sh.logN ∧ sh.logN ≤ 25) ∧ SP.SpShapeOK sh ∧ sh.M = Ty.L6.nuMain

instance (sh : Lvm6.Shape) : Decidable (RideShapeOK sh) := by unfold RideShapeOK; infer_instance

/-- **The joint program in WP S's form** (header view `x`, typed instance map `inst`). -/
noncomputable def rideProgS (inst : Lvm6.Hdr → Ty.TyInst6) (sh : Lvm6.Shape) (x : Lvm6.Hdr) :
    VerifierProgram (Lvm6.TreeOut × Lvm6.TreeOut × List Lvm6.StackClaim6) :=
  if RideShapeOK sh then
    rideProg (inst x).Ti (inst x).pw (inst x).acc (sh.logN + 1) >>= fun o ↦
      pure (toS (sh.logN + 1) x.h o.1, o.2.1, o.2.2)
  else VerifierProgram.fail

/-! ## B. Without riders the program is today's tree program -/

section Nil

variable {σ : Type}

theorem bindPt_nil (L h : ℕ) (x : E2) (st : St σ) : bindPt [] L h x st = st := by
  simp [bindPt, Ride.ridersAt]

theorem rideRounds_nil (D : Driver σ) (L : ℕ) : ∀ (hs : List ℕ) (c : E2) (acts : List (Ride.Rider × E2))
    (st : St σ), rideRounds D [] L hs c acts st =
      (sumcheckE2 gC3 c 4 (List.replicate hs.length none) >>= fun lv ↦ pure (lv.1, lv.2, acts, st))
  | [], c, acts, st => by simp [rideRounds, sumcheckE2]
  | h :: hs, c, acts, st => by
    simp only [rideRounds, startsAt, endingAt, List.filter_nil, joins, ends, bindPt_nil, List.length_cons,
      List.replicate_succ, sumcheckE2, bind_assoc, pure_bind]
    congr 1; funext msg; congr 1; funext x
    rw [rideRounds_nil D L hs]
    simp only [bind_assoc, pure_bind]

theorem closeR_nil (L : ℕ) (acts : List (Ride.Rider × E2)) (st : St σ) (claim : KClaim E2) (s : E2)
    (point : List E2) (lv : List E2 × E2) :
    closeR [] L acts st claim s point lv = (layerTailE2N claim s point lv >>= fun c ↦ pure (c, st)) := by
  simp only [closeR, layerTailE2N, inflightAt, Ride.Wire.inflightW, List.filter_nil, List.length_nil, bsum,
    List.zip_nil_left, List.find?_nil, bind_assoc, pure_bind]
  congr 1; funext t
  simp only [e2Reads, pure_bind, List.zipWith_nil_left, List.sum_nil, add_zero, VerifierProgram.require]
  all_goals first | rfl | (split <;> simp_all)

theorem layerR_nil (D : Driver σ) (κ L : ℕ) (claim : KClaim E2) (st : St σ) :
    layerR D [] κ L claim st =
      ((if L = 0 then layer6K κ L claim else layer6 κ L claim) >>= fun c ↦ pure (c, st)) := by
  by_cases hL : L = 0
  · subst hL
    simp only [layerR, ↓reduceIte, layer6K, sumcheckVacE2, rideRounds_nil, closeR_nil,
      bind_assoc, pure_bind, List.length_range]
  · simp only [layerR, if_neg hL, layer6, rideRounds_nil, closeR_nil, bind_assoc, pure_bind, List.length_range]
    all_goals rfl

theorem layersR_nil (D : Driver σ) (κ : ℕ) : ∀ (Ls : List ℕ) (claim : KClaim E2) (st : St σ),
    (∀ L ∈ Ls, L ≠ 0) → layersR D [] κ Ls claim st = (layers6 κ Ls claim >>= fun c ↦ pure (c, st))
  | [], claim, st, _ => by simp [layersR, layers6]
  | L :: Ls, claim, st, h => by
    simp only [layersR, layers6, layerR_nil, if_neg (h L (by simp)), bind_assoc, pure_bind]
    congr 1; funext c
    exact layersR_nil D κ Ls c st fun L' hL' ↦ h L' (by simp [hL'])

/-- **Sanity (B)**: with no riders and a preamble that only returns `d₀`, the tree phase hosting riders is
today's tree program. -/
theorem treeProgR_nil (D : Driver σ) (d₀ : σ) (hpre : D.pre = pure d₀) (κ : ℕ) :
    treeProgR D [] κ = (treeProg κ >>= fun o ↦ pure (o, d₀)) := by
  have hr : List.range 24 = 0 :: List.range' 1 23 := by decide
  have hl := fun c st ↦ layersR_nil D κ (List.range' 1 23) c st
    (by intro L hL; simp only [List.mem_range'_1] at hL; omega)
  simp only [treeProgR, treeProg, kHead6, hpre, hr, layersR, layerR_nil, ↓reduceIte, hl, bind_assoc, pure_bind]

end Nil

/-! ## B. The tie to the schedule -/

section Tie

open Lvm6 (Item rep rnd Op Follows opsOf opsOf_append)
open Lvm6.QK

variable {σ : Type} (L : List V.Lev)

theorem fq_mono {α : Type} {P Q : α → Prop} (hPQ : ∀ a, P a → Q a) :
    ∀ {p : VerifierProgram α} {os : List Op}, FollowsQ P p os → FollowsQ Q p os
  | .ret a, _, h => ⟨h.1, hPQ a h.2⟩
  | .fail, _, _ => trivial
  | .grind _ _, _, h => h.elim
  | .read _, _, h => ⟨h.1, fun x ↦ fq_mono hPQ (h.2 x)⟩
  | .sample _, _, h => ⟨h.1, fun c ↦ fq_mono hPQ (h.2 c)⟩
  | .commit _ _ _, _, h => ⟨h.1, fq_mono hPQ h.2⟩
  | .query _ _ _, _, h => ⟨h.1, fun r ↦ fq_mono hPQ (h.2 r)⟩

/-- The items of a sub-chain's end. -/
def endItems (r : Ride.Rider) : List Item := Ride.itemsOf r.ends

/-- The items of host round `h` of layer `Lh` with its joins and ends. -/
def roundItemsR (P : List Ride.Stretch) (Lh h : ℕ) : List Item :=
  (startsAt P Lh h).map (fun _ ↦ .G 1) ++ (rnd 3 2 ++ (endingAt P Lh h).flatMap (fun s ↦ endItems s.r))

/-- The items of a host layer: product, `s`, 14 equality rounds, the position rounds with riders (layer 0: 8,
then 3 vacuous), the close with the riders' claims, `β`. -/
def hostItemsR (P : List Ride.Stretch) (κ Lh : ℕ) : List Item :=
  [.E 47] ++ ([.G 6] ++ (rep (κ - 4) (rnd 2 2) ++
    ((if Lh = 0 then (List.range 8).flatMap (roundItemsR P Lh) ++ rep 3 (rnd 3 2)
      else (List.range 11).flatMap (roundItemsR P Lh)) ++
    ([.E (3 + (inflightAt P Lh).length)] ++ [.G 2]))))

/-- The items of the tree phase hosting riders, the preamble's `pre`. -/
def treeItemsR (P : List Ride.Stretch) (κ : ℕ) (pre : List Item) : List Item :=
  [.K 4] ++ ([.G 5, .D (κ - 2)] ++ ([.E 8] ++ ([.G 1] ++ ([.E 21] ++ ([.G 3, .D 4] ++ (pre ++
    ((List.range 24).flatMap (hostItemsR P κ) ++ (rep 8 (rnd 2 2) ++ [.E 64]))))))))

theorem fq_joins (D : Driver σ) (st : St σ) : ∀ (ss : List Ride.Stretch) (c : E2) (acts : List (Ride.Rider × E2)),
    FollowsQ (fun _ ↦ True) (joins D st ss c acts) (opsOf L (ss.map fun _ ↦ (.G 1 : Item)))
  | [], _, _ => ⟨rfl, trivial⟩
  | s :: ss, c, acts => by
    rw [List.map_cons, show (V.Item.G 1 :: ss.map fun _ ↦ V.Item.G 1) = [.G 1] ++ ss.map fun _ ↦ .G 1 from rfl,
      opsOf_append]
    simp only [joins]
    exact FollowsQ.bind (fq_e2Sample L _ 1) fun _ _ ↦ fq_joins D st ss _ _

theorem fq_ends (D : Driver σ) (hE : ∀ r pt d, FollowsQ (fun _ ↦ True) (D.endP r pt d) (opsOf L (endItems r)))
    (acts : List (Ride.Rider × E2)) : ∀ (ss : List Ride.Stretch) (c : E2) (st : St σ),
    FollowsQ (fun _ ↦ True) (ends D acts ss c st) (opsOf L (ss.flatMap fun s ↦ endItems s.r))
  | [], _, _ => ⟨rfl, trivial⟩
  | s :: ss, c, st => by
    rw [List.flatMap_cons, opsOf_append]
    simp only [ends]
    exact FollowsQ.bind (hE _ _ _) fun _ _ ↦ fq_ends D hE acts ss _ _

theorem fq_rideRounds (D : Driver σ)
    (hE : ∀ r pt d, FollowsQ (fun _ ↦ True) (D.endP r pt d) (opsOf L (endItems r)))
    (P : List Ride.Stretch) (Lh : ℕ) : ∀ (hs : List ℕ) (c : E2) (acts : List (Ride.Rider × E2)) (st : St σ),
    FollowsQ (fun _ ↦ True) (rideRounds D P Lh hs c acts st) (opsOf L (hs.flatMap (roundItemsR P Lh)))
  | [], _, _, _ => ⟨rfl, trivial⟩
  | h :: hs, c, acts, st => by
    rw [List.flatMap_cons, opsOf_append, show roundItemsR P Lh h = (startsAt P Lh h).map (fun _ ↦ (.G 1 : Item)) ++
      ([.E 3] ++ ([.G 2] ++ (endingAt P Lh h).flatMap (fun s ↦ endItems s.r))) from rfl, opsOf_append, opsOf_append,
      opsOf_append]
    simp only [List.append_assoc, rideRounds]
    refine FollowsQ.bind (fq_joins L D st _ _ _) fun ja _ ↦ ?_
    refine FollowsQ.bind (fq_roundNone L 4 (by norm_num) _) fun _ _ ↦ FollowsQ.bind (fq_e2Sample L _ 2)
      fun _ _ ↦ FollowsQ.bind (fq_ends L D hE _ _ _ _) fun _ _ ↦ ?_
    exact (fq_rideRounds D hE P Lh hs _ _ _).bind_ret fun _ _ ↦ trivial

theorem fq_closeR (P : List Ride.Stretch) (Lh : ℕ) (acts : List (Ride.Rider × E2)) (st : St σ)
    (claim : KClaim E2) (s : E2) (point : List E2) (lv : List E2 × E2) :
    FollowsQ (fun r : KClaim E2 × St σ ↦ r.1.point = point) (closeR P Lh acts st claim s point lv)
      (opsOf L [.E (3 + (inflightAt P Lh).length)] ++ opsOf L [.G 2]) := by
  rw [ops_E, List.replicate_add, ← ops_E L 3, ← ops_E L, List.append_assoc]
  unfold closeR
  exact FollowsQ.bind (fq_e2Reads L 3) fun _ _ ↦ FollowsQ.bind (fq_e2Reads L _) fun _ _ ↦
    FollowsQ.bind (o₁ := []) (fq_require _) fun _ _ ↦ (fq_e2Sample L _ 2).bind_ret fun _ _ ↦ rfl

theorem fq_layerR (D : Driver σ) (hE : ∀ r pt d, FollowsQ (fun _ ↦ True) (D.endP r pt d) (opsOf L (endItems r)))
    (P : List Ride.Stretch) (κ Lh : ℕ) (cl : KClaim E2) (st : St σ) (hpt : cl.point.length = κ - 4) :
    FollowsQ (fun r : KClaim E2 × St σ ↦ r.1.point.length = κ - 4) (layerR D P κ Lh cl st)
      (opsOf L (hostItemsR P κ Lh)) := by
  unfold hostItemsR
  simp only [opsOf_append]
  unfold layerR
  refine FollowsQ.bind (fq_e2Reads L 47) fun _ _ ↦ FollowsQ.bind (o₁ := []) (fq_require _) fun _ _ ↦
    FollowsQ.bind (fq_e2Sample L _ 6) fun s _ ↦ ?_
  refine FollowsQ.bind ((fq_pack L _ 2 cl.point _).congr (by rw [hpt])) fun vp hvp ↦ ?_
  have hc : ∀ rr : List E2 × E2 × List (Ride.Rider × E2) × St σ,
      FollowsQ (fun r : KClaim E2 × St σ ↦ r.1.point.length = κ - 4)
        (closeR P Lh rr.2.2.1 rr.2.2.2 cl s vp.2 (rr.1, rr.2.1))
        (opsOf L [.E (3 + (inflightAt P Lh).length)] ++ opsOf L [.G 2]) := fun rr ↦
    fq_mono (fun r hr ↦ by rw [hr, hvp, hpt]) (fq_closeR L P Lh _ _ cl s vp.2 _)
  by_cases hL : Lh = 0
  · simp only [if_pos hL, opsOf_append]
    refine FollowsQ.bind (Q := fun r : KClaim E2 × St σ ↦ r.1.point.length = κ - 4)
      (P := fun _ ↦ True) ?_ fun rr _ ↦ hc rr
    exact FollowsQ.bind (fq_rideRounds L D hE P Lh _ _ _ _) fun rr _ ↦
      (fq_vacRounds L _ 2 4 (by norm_num) _ 3).bind_ret fun _ _ ↦ trivial
  · simp only [if_neg hL]
    exact FollowsQ.bind (fq_rideRounds L D hE P Lh _ _ _ _) fun rr _ ↦ hc rr

theorem fq_layersR (D : Driver σ) (hE : ∀ r pt d, FollowsQ (fun _ ↦ True) (D.endP r pt d) (opsOf L (endItems r)))
    (P : List Ride.Stretch) (κ : ℕ) : ∀ (Ls : List ℕ) (cl : KClaim E2) (st : St σ), cl.point.length = κ - 4 →
    FollowsQ (fun r : KClaim E2 × St σ ↦ r.1.point.length = κ - 4) (layersR D P κ Ls cl st)
      (opsOf L (Ls.flatMap (hostItemsR P κ)))
  | [], _, _, hpt => ⟨rfl, hpt⟩
  | Lh :: Ls, cl, st, hpt => by
    rw [List.flatMap_cons, opsOf_append]
    exact FollowsQ.bind (fq_layerR L D hE P κ Lh cl st hpt) fun r hr ↦ fq_layersR D hE P κ Ls r.1 r.2 hr

/-- **The program follows its items (B)**, for any driver whose preamble follows `pre` and whose end programs
follow `Rider.ends`. -/
theorem treeProgR_follows (D : Driver σ) (pre : List Item)
    (hP : FollowsQ (fun _ ↦ True) D.pre (opsOf L pre))
    (hE : ∀ r pt d, FollowsQ (fun _ ↦ True) (D.endP r pt d) (opsOf L (endItems r)))
    (P : List Ride.Stretch) (κ : ℕ) (hκ : 4 ≤ κ) :
    Follows (treeProgR D P κ) (opsOf L (treeItemsR P κ pre)) := by
  refine FollowsQ.follows (Q := fun _ ↦ True) ?_
  unfold treeItemsR
  simp only [opsOf_append]
  unfold treeProgR
  refine FollowsQ.bind (fq_kReads L 4) fun _ _ ↦ FollowsQ.bind (fq_gPoint L _ 5 (κ - 2)) fun ρ hρ ↦
    FollowsQ.bind (fq_e2Reads L 8) fun _ _ ↦ FollowsQ.bind (fq_e2Sample L _ 1) fun u _ ↦
    FollowsQ.bind (fq_e2Reads L 21) fun _ _ ↦ FollowsQ.bind (fq_gPoint L _ 3 4) fun lanes _ ↦
    FollowsQ.bind hP fun d _ ↦ ?_
  refine FollowsQ.bind (fq_layersR L D hE P κ (List.range 24) _ _ ?_) fun r _ ↦
    (fq_treeEnd6 L _ _).bind_ret fun _ _ ↦ trivial
  show ((u :: ρ).drop 4).length = κ - 4
  rw [List.length_drop, List.length_cons, hρ]; omega

/-! ### The driver's items -/

/-- The preamble's items (`stage2A`'s `tauE ++ callerE ++ coreHeadE ++ linkDrawsE`). -/
def preE : List Ride.Ent := Ride.tauE ++ Ride.callerE ++ Ride.coreHeadE ++ Ride.linkDrawsE

theorem preE_items : Ride.itemsOf preE =
    rep 20 [.G 1] ++ (rep 12 [.G 1] ++ ([.E 25] ++ ([.G 4, .D 7] ++ ([.E 1] ++ rep 17 [.G 1])))) := by decide

theorem fq_drvPre : FollowsQ (fun _ ↦ True) drvPre (opsOf L (Ride.itemsOf preE)) := by
  rw [preE_items]
  simp only [opsOf_append]
  unfold drvPre
  refine FollowsQ.bind (fq_e2Samples L _ 1 20) fun _ _ ↦ FollowsQ.bind (fq_e2Samples L _ 1 12) fun _ _ ↦
    FollowsQ.bind (fq_e2Reads L 25) fun _ _ ↦ FollowsQ.bind (fq_gPoint L _ 4 7) fun _ _ ↦ ?_
  refine FollowsQ.bind (o₁ := opsOf L [.E 1]) (by rw [ops_E]; exact fq_e2Read) fun _ _ ↦ ?_
  exact (fq_e2Samples L _ 1 17).bind_ret fun _ _ ↦ trivial

theorem fq_drvEnd (Ti : Ty.TInst6) (pw : ℕ → Lvm.FK) (acc : List E2 × E2) (r : Ride.Rider) (pt : List E2)
    (d : RSt) : FollowsQ (fun _ ↦ True) (drvEnd Ti pw acc r pt d) (opsOf L (endItems r)) := by
  have hL : ∀ pt d, FollowsQ (fun _ ↦ True) (spLayerEnd pt d) (opsOf L (endItems .spL0)) := fun pt d ↦ by
    rw [show endItems .spL0 = [.E 3] ++ [.G 2] from rfl, opsOf_append]
    unfold spLayerEnd
    exact FollowsQ.bind (fq_e2Reads L 3) fun _ _ ↦ (fq_e2Sample L _ 2).bind_ret fun _ _ ↦ trivial
  cases r with
  | zc =>
    rw [show endItems .zc = [.E 3] ++ [.G 2] from rfl, opsOf_append]
    simp only [drvEnd]
    exact FollowsQ.bind (fq_e2Reads L 3) fun _ _ ↦ (fq_e2Sample L _ 2).bind_ret fun _ _ ↦ trivial
  | wire =>
    rw [show endItems .wire = [.E 4] ++ ([.E 4] ++ (rep 2 [.G 1] ++ ([.E (Ty.phiVarsE + 1)] ++ [.G 6]))) by
      decide, opsOf_append, opsOf_append, opsOf_append, opsOf_append]
    simp only [drvEnd, Ty.accProgE]
    refine FollowsQ.bind (fq_e2Reads L 4) fun _ _ ↦ FollowsQ.bind (fq_e2Reads L 4) fun _ _ ↦ ?_
    exact FollowsQ.bind_nil (FollowsQ.bind (fq_e2Samples L _ 1 _) fun _ _ ↦ FollowsQ.bind (fq_e2Reads L _)
      fun _ _ ↦ (fq_e2Sample L _ 6).bind_nil fun _ _ ↦ fq_require _) fun _ _ ↦ ⟨rfl, trivial⟩
  | spL0 => exact hL pt d
  | spL1 => exact hL pt d
  | spL2 => exact hL pt d
  | spEnd =>
    rw [show endItems .spEnd = [.E 64] from rfl]
    simp only [drvEnd]
    exact (fq_e2Reads L 64).bind_ret fun _ _ ↦ trivial
  | spOut =>
    rw [show endItems .spOut = [.E 1] from rfl, ops_E]
    simp only [drvEnd]
    exact fq_e2Read.bind_ret fun _ _ ↦ trivial
  | link =>
    rw [show endItems .link = [.E 4] from rfl]
    simp only [drvEnd]
    exact (fq_e2Reads L 4).bind_ret fun _ _ ↦ trivial

/-- **`stage2A`'s tree items are the program's** at `κ = 18` (`P17`: `logN = 17`). -/
theorem tie_P2 : Ride.itemsOf (Ride.treeEA Ride.P2 preE) = treeItemsR Ride.P2 18 (Ride.itemsOf preE) := by
  decide +kernel

/-- **The tie (B)**: the stage-2 tree phase with its driver follows `stage2A`'s tree part. -/
theorem rideTree_follows_stage2A (Ti : Ty.TInst6) (pw : ℕ → Lvm.FK) (acc : List E2 × E2) :
    Follows (treeProgR (drv Ti pw acc) Ride.P2 18) (opsOf L (Ride.itemsOf (Ride.treeEA Ride.P2 preE))) := by
  rw [tie_P2]
  exact treeProgR_follows L (drv Ti pw acc) _ (fq_drvPre L) (fq_drvEnd L Ti pw acc) Ride.P2 18 (by norm_num)

end Tie

#print axioms treeProgR_nil
#print axioms tie_P2
#print axioms rideTree_follows_stage2A

end Lvm6.K.RideP
