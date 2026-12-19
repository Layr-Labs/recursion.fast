-- New for M-c5c (C7 stage 2, package 5): the riders' preamble gadget, the top gadget `rideG` (tree head, preamble,
-- the 24 host layers with the circuit driver, the tree's input end) and its statement `RideHarStmt'`
-- (GADGETS.md G6, "changed by M-c5", the accumulator-deferred form).
import Lvm6QRideEndW
import Lvm6RideDrvK

/-!
# The top gadget of the tree phase hosting riders

* **`preG`**, **`preG_runs`**: the riders' preamble `drvPre` (items `preE`: `20×G1` for `τ`, the sponge head
  `spHeadGMulti 12`, `17×G1` for the link's challenges); the initial driver cells `pre0C` (unread scalars on a zero
  cell, `wired = false`).
* **`aWire a`**: the first lane of the wiring rider's end inside `layItems (treeItemsR P2 18 (itemsOf preE)) a`,
  computed by walking the layers' structure as `laysRG`/`layBodyR`/`roundsG`/`endsG` lay it (`laysLane`);
  `aAccR a := aWire a + 16` (A23's first lane).
* **`rideG`**: `treeHeadG 18`, `preG`, `laysRG (drvG …)` over the 24 layers, then `En.treeEndG 18`. Static check
  (as in `Lvm6QRideEnd`): after the layers the wiring record is set and the carried weights are `lt` with 11
  positions; the other branch asserts `1 = 0` (`failE`).
* **`rideHar : RideHarStmt' rideG`**.
-/

set_option autoImplicit false

namespace Lvm6.QR

open LeanVM.Parameters (E2)
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.K Lvm6.KPack Lvm6.QK
open Lvm6 (Item rep rnd)

variable {c : Ctx} {M : Mem}

theorem hs_and' {α : Type} {m : BM α} {P Q : α → Prop} (h1 : Hs c M m P) (h2 : Hs c M m Q) :
    Hs c M m fun o ↦ P o ∧ Q o := fun p h ↦ ⟨h1 p h, h2 p h⟩

theorem hs_bind_any {α β : Type} {m : BM α} {f : α → BM β} {Q : β → Prop} (hf : ∀ a, Hs c M (f a) Q) :
    Hs c M (m >>= f) Q := hs_bind (P := fun _ ↦ True) (fun _ _ ↦ trivial) fun a _ ↦ hf a

/-! ## The preamble -/

/-- The preamble's driver cells (`z` a zero cell for the scalars not read yet). -/
def pre0C (z : C2) (τ : List C2) (hd : SpHeadC) (kchal : List C2) : RStC where
  τ := τ
  rx := []
  abc := []
  γ := z
  ry := []
  vs := []
  rv := []
  r := hd.r
  v := hd.v
  sl := hd.sl
  cst := hd.cst
  kchal := kchal
  cl := claim0Multi hd.value hd.mu hd.r hd.sl
  ϱm := []
  cout := z
  enϱ := []
  enPt := []
  enS := []
  lpt := []
  lfin := z
  vals := []
  wired := false
  accRxy := []

/-- **The riders' preamble gadget** (`drvPre`), lanes from `a`, `z` a zero cell. -/
def preG (a : ℕ) (z : C2) : BM RStC :=
  let τ := (List.range 20).map fun i ↦ ld2 (a + 1 + 10 * i)
  let q := layEnd (spHeadItemsMulti 12) (a + 10 * 20)
  let kchal := (List.range 17).map fun i ↦ ld2 (q + 1 + 10 * i)
  spHeadGMulti 12 (a + 10 * 20) >>= fun hd ↦ pure (pre0C z τ hd kchal)

/-- The preamble's plain state from its reads. -/
def preV (τ : List E2) (x : SpHeadV) (kchal : List E2) : RideP.RSt :=
  { τ := τ, r := x.1, v := x.2.1, sl := x.2.2.1, cst := x.2.2.2, kchal := kchal,
    cl := Lvm6.KB.firstClaimB x.1 (x.2.2.1.take 2) (x.2.2.1.drop 2) x.2.1 x.2.2.2 }

theorem drvPre_split : RideP.drvPre = e2Samples Ty.gTau 20 >>= fun τ ↦ spHeadProgMulti 12 >>= fun x ↦
    e2Samples Lvm.E2V.gC1 17 >>= fun kchal ↦ pure (preV τ x kchal) := by
  (try simp only [RideP.drvPre, spHeadProgMulti, bind_assoc, pure_bind]) <;> rfl

theorem preE_items' : Ride.itemsOf RideP.preE = rep 20 [.G 1] ++ (spHeadItemsMulti 12 ++ rep 17 [.G 1]) := by
  decide

/-- **The preamble gadget re-executes `drvPre`.** -/
theorem preG_runs (a : ℕ) {z : C2} (hz : z.val M = 0) :
    Hs c M (preG a z) fun o ↦ o.wired = false ∧
      Runs M (layItems (Ride.itemsOf RideP.preE) a) RideP.drvPre (RStRep M o) := by
  unfold preG
  refine hs_bind (spHeadMulti_runs 12 (a + 10 * 20)) fun hd hhd ↦ hs_pure ⟨rfl, ?_⟩
  rw [preE_items', layItems_append, layItems_append, Lvm6.QK.layEnd_repG, drvPre_split]
  refine runs_bind (runs_e2Samples M (by decide) 20 a) fun τ hτ ↦
    runs_bind (runs_and hhd (runs_spHeadMulti M 12 _)) fun x hx ↦ ?_
  refine runs_bind' (List.append_nil _).symm (runs_e2Samples M (by decide) 17 _) fun k hk ↦
    runs_pure ⟨?_, Or.inr ⟨_, rfl⟩⟩
  obtain ⟨⟨hr, hv, hsl, hcst, -, hmu, hval⟩, -⟩ := hx
  have h0 := claim0Multi_rep (M := M) hd.value hd.mu hd.r hd.sl x.2.2.2 x.2.1
    (by rw [hr, hsl]; exact hmu) (by rw [hr, hsl]; exact hval)
  rw [hr, hsl] at h0
  have hz' := ev2_zero (M := M) hz
  have hτc : ((List.range 20).map fun i ↦ ld2 (a + 1 + 10 * i)).map (ev2 M) = τ := by
    rw [hτ]; simp [gdraws, List.map_map]
  have hkc : ((List.range 17).map fun i ↦ ld2 (layEnd (spHeadItemsMulti 12) (a + 10 * 20) + 1 + 10 * i)).map
      (ev2 M) = k := by
    rw [hk]; simp [gdraws, List.map_map]
  simp only [RStV, pre0C, preV, hτc, hkc, hr, hv, hsl, hcst, hz', List.map_nil, ← claimRep_eq h0]

/-! ## The wiring end's lane -/

/-- The first lane of rider `r`'s end among the ends of `ss` laid from `a`. -/
def endsLane (r : Ride.Rider) : List Ride.Stretch → ℕ → Option ℕ
  | [], _ => none
  | s :: ss, a => if s.r = r then some a else endsLane r ss (layEnd (RideP.endItems s.r) a)

/-- The same through host rounds `hs` of layer `L` from lane `a` (`roundG`'s ends start after the joins and the
round's `16` lanes). -/
def roundsLane (P : List Ride.Stretch) (r : Ride.Rider) (L : ℕ) : List ℕ → ℕ → Option ℕ
  | [], _ => none
  | h :: hs, a =>
    match endsLane r (RideP.endingAt P L h) (a + 10 * (RideP.startsAt P L h).length + 16) with
    | some x => some x
    | none => roundsLane P r L hs (layEnd (RideP.roundItemsR P L h) a)

/-- The same through host layers `Ls` from lane `q` (`laysRG`; a layer's rounds start at `lC κ q`). -/
def laysLane (P : List Ride.Stretch) (κ : ℕ) (r : Ride.Rider) : List ℕ → ℕ → Option ℕ
  | [], _ => none
  | L :: Ls, q =>
    match roundsLane P r L (if L = 0 then List.range 8 else List.range 11) (lC κ q) with
    | some x => some x
    | none => laysLane P κ r Ls (layEnd (RideP.hostItemsR P κ L) q)

/-- **The wiring end's first lane** in `layItems (treeItemsR P2 18 (itemsOf preE)) a`. -/
def aWire (a : ℕ) : ℕ :=
  (laysLane Ride.P2 18 .wire (List.range 24)
    (layEnd (Ride.itemsOf RideP.preE) (layEnd (headItems 18) a))).getD 0

/-- **A23's first lane** (GADGETS.md's `aAccR`). -/
abbrev aAccR (a : ℕ) : ℕ := aWire a + 16

/-! ## The top gadget -/

/-- The top gadget's outputs: the tree's, and the riders' final driver cells. -/
abbrev RideOutC : Type := TreeOutC × RStC

/-- The cells of `r_x ‖ r_y` (the zerocheck's and the wiring's bound challenges). -/
abbrev RideOutC.rxy (o : RideOutC) : List C2 := o.2.accRxy

/-- The static test of `LtS`. -/
def ltB : Lvm6.QK.WRep → Bool
  | .lt pos _ => pos.length == 11
  | .first _ => false
  | .ot _ _ => false

theorem ltS_of_ltB : ∀ {w : Lvm6.QK.WRep}, ltB w = true → LtS w
  | .lt pos β, h => ⟨pos, β, rfl, by simpa [ltB] using h⟩
  | .first _, h => by simp [ltB] at h
  | .ot _ _, h => by simp [ltB] at h

/-- **The top gadget**: tree head, riders' preamble, 24 host layers with the riders' driver, tree input end. -/
def rideG (Ti : Ty.TInst6) (pubC : ℕ → Cell) (ain : List C2) (yIn : C2) (own : List C2) (ownY : C2) (a : ℕ)
    (gate : Cell) : BM RideOutC :=
  let q0 := layEnd (headItems 18) a
  let q1 := layEnd (Ride.itemsOf RideP.preE) q0
  let q2 := layEnd ((List.range 24).flatMap (RideP.hostItemsR Ride.P2 18)) q1
  treeHeadG 18 a >>= fun hd ↦
  g2Zero hd.u >>= fun z ↦ g2One z >>= fun one ↦
  preG q0 z >>= fun d0 ↦
  laysRG (drvG Ti pubC ain yIn own ownY (aWire a) z one) Ride.P2 18 (List.range 24) q1
    (claim0 hd.value hd.mu (hd.u :: hd.ρ) hd.rlane) ⟨d0, fun _ ↦ [], fun _ ↦ z⟩ gate >>= fun o ↦
  if o.2.d.wired = true ∧ ltB o.1.w = true then
    En.treeEndG 18 q2 o.1 gate >>= fun en ↦ pure (⟨hd.δ, hd.ρ, hd.dd, hd.u, en.2.1, en.2.2⟩, o.2.d)
  else failE (⟨hd.δ, hd.ρ, hd.dd, hd.u, [], []⟩, o.2.d) one gate

/-- **The top gadget's cells represent `rideProg`'s output**: the tree's (`TreeRep`), the sponge batch's and the
typed claims from the state the final driver cells stand for. -/
def RideRep (Ti : Ty.TInst6) (M : Mem) (o : RideOutC)
    (out : Lvm6.K.TreeOut × Lvm6.TreeOut × List Lvm6.StackClaim6) : Prop :=
  TreeRep M o.1 out.1 ∧ out.2.1 = SP.spS (RideP.spOutOf (RStV M o.2)) (RideP.linkOf (RStV M o.2)) ∧
    out.2.2 = Ty.claimsOnStack (Ty.typedClaimsE Ti (RStV M o.2).ry (RStV M o.2).rv)

/-- **G6, the top statement** (GADGETS.md, "changed by M-c5"): accumulator-deferred, `ty6_har`'s form. -/
def RideHarStmt' (G : Ty.TInst6 → (ℕ → Cell) → List C2 → C2 → List C2 → C2 → ℕ → Cell → BM RideOutC) : Prop :=
  ∀ (Ti : Ty.TInst6), Ti.Ok → QD.TyLayOk Ti → ∀ (pubC : ℕ → Cell) (ain : List C2) (yIn : C2) (own : List C2)
    (ownY : C2), ain.length = Ty.phiVarsE → own.length = Ty.phiVarsE →
    ∀ (a : ℕ) (gate : Cell) (c : Ctx) (M : Mem), gate.val M = 1 →
      HsA c M (G Ti pubC ain yIn own ownY a gate) fun o ↦
        QD.accOut6 (ain.map (ev2 M), ev2 M yIn) (gdraws M (aAccR a) 2) (o.rxy.map (ev2 M))
            (scal M (aAccR a + 20) (Ty.phiVarsE + 1))
            (ev2 M (ld2 (aAccR a + 20 + 2 * (Ty.phiVarsE + 1) + 1))) =
          (own.map (ev2 M), ev2 M ownY) ∧
        (Ty.PhiQE Ti.Q Ti.lay (own.map (ev2 M)) = ev2 M ownY →
          Runs M (layItems (RideP.treeItemsR Ride.P2 18 (Ride.itemsOf RideP.preE)) a)
            (RideP.rideProgK Ride.kdK Ride.P2 Ti (fun y ↦ ((pubC y).val M).c₀) (ain.map (ev2 M), ev2 M yIn) 18)
            (RideRep Ti M o))

theorem treeItemsR_split (P : List Ride.Stretch) (κ : ℕ) (pre : List Item) :
    RideP.treeItemsR P κ pre =
      headItems κ ++ (pre ++ ((List.range 24).flatMap (RideP.hostItemsR P κ) ++ treeEndItems)) := by
  unfold RideP.treeItemsR headItems treeEndItems
  rfl

theorem rideProg_split (Ti : Ty.TInst6) (pw : ℕ → Lvm.FK) (acc : List E2 × E2) :
    RideP.rideProgK Ride.kdK Ride.P2 Ti pw acc 18 = treeHeadProg 18 >>= fun v ↦ RideP.drvPre >>= fun d ↦
      RideP.layersR (RideP.drv Ti pw acc) Ride.P2 18 (List.range 24)
        (firstClaimT (v.2.2.2.1 :: v.2.1) (v.2.2.2.2.2.take 2 ++ [0, 0, 0]) (oLow v.2.2.2.1 v.2.2.1 ++ v.2.2.2.2.1))
        ⟨d, fun _ ↦ [], fun _ ↦ 0⟩ >>= fun r ↦ treeEnd6 18 r.1 >>= fun en ↦
      pure ((⟨v.1, v.2.1, v.2.2.1, v.2.2.2.1, oLow v.2.2.2.1 v.2.2.1 ++ v.2.2.2.2.1, ⟨v.2.2.2.2.2, r.1⟩, en⟩ :
          Lvm6.K.TreeOut),
        SP.spS (RideP.spOutOf r.2.d) (RideP.linkOf r.2.d), Ty.claimsOnStack (Ty.typedClaimsE Ti r.2.d.ry r.2.d.rv)) := by
  (try simp only [RideP.rideProgK, RideP.treeProgRK_kdK, RideP.treeProgR, treeHeadProg, bind_assoc, pure_bind]) <;> rfl

/-- The tree head's `ρ` cells (`1 + (κ − 2)`). -/
theorem treeHeadG_len (κ a : ℕ) : Hs c M (treeHeadG κ a) fun o ↦ o.ρ.length = κ - 2 + 1 := by
  unfold treeHeadG
  exact hs_bind_any fun _ ↦ hs_bind_any fun _ ↦ hs_bind_any fun _ ↦ hs_bind_any fun _ ↦ hs_bind_any fun _ ↦
    hs_bind_any fun _ ↦ hs_bind_any fun _ ↦ hs_pure (by simp)

/-- **G6: the top gadget re-executes `rideProg`** (accumulator-deferred). -/
theorem rideHar : RideHarStmt' rideG := by
  intro Ti hok hlay pubC ain yIn own ownY hain hown a gate c M hg
  unfold rideG
  refine hsA_bind (hsA_of_hs (hs_and' (treeHead_runs (c := c) (M := M) 18 a) (treeHeadG_len 18 a)))
    fun hd hhd ↦ ?_
  refine hsA_bind (hsA_of_hs (hs_g2Zero _)) fun z hz ↦ hsA_bind (hsA_of_hs (hs_g2One z)) fun one hone ↦ ?_
  rw [hz, add_zero] at hone
  refine hsA_bind (hsA_of_hs (preG_runs (c := c) (M := M) _ hz)) fun d0 hd0 ↦ ?_
  have hpt0 : (claim0 hd.value hd.mu (hd.u :: hd.ρ) hd.rlane).point.length = 18 - 4 := by
    simp [claim0, hhd.2]
  refine hsA_bind (laysRG_runs (RideP.drv Ti (fun y ↦ ((pubC y).val M).c₀) (ain.map (ev2 M), ev2 M yIn))
    (drvG Ti pubC ain yIn own ownY (aWire a) z one) RStRep
    (fun z' _ ↦ drvG_start Ti pubC ain yIn own ownY (aWire a) hz hone z')
    (drvG_end Ti hok hlay pubC ain yIn own ownY hain hown (aWire a) hz hone hg) Ride.P2 18 hg (List.range 24) _
    (claim0 hd.value hd.mu (hd.u :: hd.ρ) hd.rlane) ⟨d0, fun _ ↦ [], fun _ ↦ z⟩
    (fun L hL ↦ List.mem_range.1 hL) hpt0 (Or.inr ⟨_, rfl⟩) (dcw_init hd0.1)) fun o ho ↦ ?_
  try dsimp only
  by_cases hif : o.2.d.wired = true ∧ ltB o.1.w = true
  · rw [if_pos hif]
    refine hsA_bind (En.treeEnd_har 18 (by norm_num) _ o.1 gate c M hg ho.2.1 (ltS_of_ltB hif.2) _
      (claimRep_V M o.1)) fun en hen ↦ hsA_pure ⟨ho.1 hif.1, fun hOk ↦ ?_⟩
    rw [treeItemsR_split, layItems_append, layItems_append, layItems_append, rideProg_split]
    refine runs_bind (runs_and hhd.1 (runs_treeHead M 18 a)) fun v hv ↦ runs_bind hd0.2 fun d hdd ↦ ?_
    obtain ⟨⟨hδ, hρ, hdd', hu, -, hrl, -, hmu, hval⟩, -⟩ := hv
    have hrep0 := claim0_rep (M := M) hd.value hd.mu (hd.u :: hd.ρ) hd.rlane
      (oLow v.2.2.2.1 v.2.2.1 ++ v.2.2.2.2.1)
      (by rw [hmu, List.map_cons, hu, hρ, hrl]) (by rw [hval, List.map_cons, hu, hρ, hrl])
    rw [List.map_cons, hu, hρ, hrl] at hrep0
    rw [claimRep_eq hrep0]
    refine runs_bind (ho.2.2.2 hOk (⟨d, fun _ ↦ [], fun _ ↦ 0⟩ : RideP.St RideP.RSt) ⟨hdd, fun _ ↦ rfl, fun _ ↦ ev2_zero hz⟩) fun res hres ↦ ?_
    rw [claimRep_eq hres.1]
    refine runs_bind' (List.append_nil _).symm hen fun e he ↦ runs_pure
      ⟨⟨hδ, hρ, hdd', hu, he.2.1, he.2.2⟩, ?_, ?_⟩
    · show _ = SP.spS (RideP.spOutOf (RStV M o.2.d)) (RideP.linkOf (RStV M o.2.d))
      rw [hres.2.1.1]
    · show _ = Ty.claimsOnStack (Ty.typedClaimsE Ti (RStV M o.2.d).ry (RStV M o.2.d).rv)
      rw [hres.2.1.1]
  · rw [if_neg hif]
    exact hsA_failE hone hg

end Lvm6.QR

#print axioms Lvm6.QR.preG_runs
#print axioms Lvm6.QR.rideHar

