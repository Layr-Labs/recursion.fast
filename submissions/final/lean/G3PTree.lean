import G3PHead
import G3PLayer
import G3PEnd
import T24Sched

set_option autoImplicit false

namespace R9T24

open LeanVM.Parameters LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakGkr (Shape)
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.K Lvm6.KPack Lvm6.QK
open Lvm6 (P18 rep)

variable {c : Ctx} {M : Mem}

/-- Induction over the same constant indices on the stream and in the gadget. -/
theorem lays24G_runs (mode : IotaMode) (hmode : mode ≠ .parentRC) (κ : ℕ) :
    ∀ (steps : List ℕ) (q : ℕ) (claim : ClaimC) (gate : Cell),
    (∀ s ∈ steps, s < 24) → gate.val M = 1 → claim.point.length = κ - 3 → LtS claim.w →
    ∀ cl : KClaim E2, ClaimRep M claim cl →
      HsA c M (lays24G mode κ steps q claim gate) fun os ↦
        Runs M (layItems (rep steps.length (P18.layer κ)) q) (layers6Sh Shape.tape (κ + 1) steps cl)
          (fun cl' ↦ ClaimRep M (os.getLastD claim) cl' ∧ (os.getLastD claim).point.length = κ - 3 ∧
            (LtS claim.w ∨ steps ≠ [] → LtS (os.getLastD claim).w))
  | [], _, _, _, _, _, hpt, _, _, hrep =>
    hsA_pure (runs_pure ⟨hrep, hpt, fun h ↦ h.elim id fun h' ↦ absurd rfl h'⟩)
  | step :: steps, q, claim, gate, hs, hg, hpt, hlt, cl, hrep => by
    simp only [lays24G]
    refine hsA_bind (layer24G_har mode hmode κ step (hs step (by simp)) q claim gate hg hpt cl hrep hlt) fun o ho ↦ ?_
    refine hsA_bind (hsA_forall (R := fun cl' ↦ ClaimRep M o cl' ∧ o.point.length = κ - 3 ∧ LtS o.w)
      fun cl' hc ↦ lays24G_runs mode hmode κ steps _ o gate
        (fun s hs' ↦ hs s (List.mem_cons_of_mem _ hs')) hg hc.2.1 hc.2.2 cl' hc.1) fun os hos ↦ hsA_pure ?_
    rw [List.length_cons, rep_succ, layItems_append]
    simp only [layers6Sh]
    refine runs_bind ho fun cl' hc ↦ runs_mono (hos cl' hc) fun cl'' hh ↦ ?_
    have hlast : (o :: os).getLastD claim = os.getLastD o := List.getLastD_cons
    rw [hlast]
    exact ⟨hh.1, hh.2.1, fun _ ↦ hh.2.2 (Or.inl hc.2.2)⟩

/-- Full representation at the interface of the R9 tree circuit and the logical verifier. -/
def TreeRep24 (M : Mem) (cells : TreeOut24C) (out : TreeOut24) : Prop :=
  HeadRep24 M cells.hd out.v ∧
  ClaimRep M (cells.claims.getLastD (claim24 cells.hd)) out.claim ∧
  cells.en.1.map (ev2 M) = out.en.ϱ ∧ cells.en.2.1.map (ev2 M) = out.en.pt ∧
  cells.en.2.2.map (ev2 M) = out.en.s

/-- The correspondence uses arbitrary event origins and either tape iota/end implementation. K1b: layer 0 (the first
claim) re-executes `layer6ShK`, layers 1–23 `layers6Sh`, the end `treeEnd6K`. -/
theorem treeHar24 (mode : IotaMode) (hmode : mode ≠ .parentRC) (slimEnd : Bool)
    (κ : ℕ) (hκ : 5 ≤ κ) (a : ℕ) (gate : Cell) :
    Har gate (treeG24 mode slimEnd (κ - 1) (List.range 24) κ a gate) (treeProg24 κ)
      (layItems (treeItems24 κ) a) TreeRep24 := by
  refine (har_iff _ _ _ _ _).2 fun c M hg ↦ ?_
  rw [show treeItems24 κ = headItems24 κ ++ (rep 24 (P18.layer (κ - 1)) ++ treeEndItems) by
    simp only [treeItems24, List.append_assoc]]
  rw [show List.range 24 = 0 :: List.range' 1 23 by decide]
  simp only [layItems_append, treeG24, treeProg24, List.length_cons, List.length_range', lays24G, bm_bind_assocK,
    bm_pure_bindK]
  refine hsA_bind (hsA_of_hs (treeHead24_runs (c := c) (M := M) κ a)) fun hd hhd ↦ ?_
  refine hsA_mono (hsA_forall (R := fun v ↦ HeadRep24 M hd v ∧ v = headVals24 M κ a) fun v hh ↦ ?_)
    fun _ h ↦ runs_bind (runs_and hhd (runs_treeHead24 M κ a)) h
  have hρ : hd.ρ.length = κ - 1 := by
    have h := congrArg List.length hh.1.2.1
    rw [List.length_map, hh.2] at h
    simp [headVals24, draws] at h
    omega
  have hpt : (claim24 hd).point.length = κ - 1 - 3 := by
    simp only [claim24, List.length_drop, List.length_cons, hρ]
    omega
  have h0 := layer24G_harF (c := c) mode hmode (κ - 1) 0 (by norm_num) (layEnd (headItems24 κ) a) (claim24 hd)
    gate hg hpt (firstClaim24 v) hh.1.2.2.2.2.2.2.2 hd.lp rfl
  rw [show κ - 1 + 1 = κ by omega] at h0
  refine hsA_bind h0 fun o0 ho0 ↦ ?_
  have hl := fun (cl : KClaim E2) (hc : ClaimRep M o0 cl ∧ o0.point.length = κ - 1 - 3 ∧ LtS o0.w) ↦
    lays24G_runs (c := c) mode hmode (κ - 1) (List.range' 1 23) (layEnd (P18.layer (κ - 1))
      (layEnd (headItems24 κ) a)) o0 gate (fun s hs ↦ by simp only [List.mem_range'] at hs; omega) hg hc.2.1 hc.2.2
      cl hc.1
  refine hsA_bind (hsA_forall (R := fun cl ↦ ClaimRep M o0 cl ∧ o0.point.length = κ - 1 - 3 ∧ LtS o0.w)
    fun cl hc ↦ hl cl hc) fun os hos ↦ ?_
  rw [List.getLastD_cons]
  let last := os.getLastD o0
  refine hsA_bind (hsA_forall
    (R := fun cl ↦ ClaimRep M last cl ∧ last.point.length = κ - 1 - 3 ∧ LtS last.w)
    fun cl hc ↦ treeEnd24_har slimEnd κ _ last gate hg
      (hc.2.1.trans (G3P.tapeWidth κ)) hc.2.2 cl hc.1) fun en hen ↦ hsA_pure ?_
  rw [show layItems (rep 24 (P18.layer (κ - 1))) (layEnd (headItems24 κ) a) =
      layItems (P18.layer (κ - 1)) (layEnd (headItems24 κ) a) ++
        layItems (rep 23 (P18.layer (κ - 1))) (layEnd (P18.layer (κ - 1)) (layEnd (headItems24 κ) a)) by
    rw [rep_succ, layItems_append], List.append_assoc]
  refine runs_bind ho0 fun c0 hc0 ↦ ?_
  have hos' := hos c0 hc0
  rw [show κ - 1 + 1 = κ by omega, List.length_range'] at hos'
  refine runs_bind hos' fun cl hc ↦ ?_
  refine runs_bind' (l₂ := []) (List.append_nil _).symm
    (hen cl ⟨hc.1, hc.2.1, hc.2.2 (Or.inr (by simp))⟩) fun out hout ↦ runs_pure ?_
  refine ⟨hh.1, ?_, hout⟩
  show ClaimRep M ((o0 :: os).getLastD (claim24 hd)) cl
  rw [List.getLastD_cons]
  exact hc.1

/-- Repack exactly the fields used by the node's tree claim assembly. -/
structure TreeClaimsC24 where
  δ : List Cell
  ρ : List C2
  dd : List C2
  u : C2
  pt : List C2
  s : List C2

def TreeOut24C.toClaims (t : TreeOut24C) : TreeClaimsC24 :=
  ⟨t.hd.δ, t.hd.ρ, t.hd.dd, t.hd.u, t.en.2.1, t.en.2.2⟩

def TreeClaimsRep24 (M : Mem) (t : TreeClaimsC24) (v : TreeOut24) : Prop :=
  t.δ.map (kv M) = v.v.1 ∧ t.ρ.map (ev2 M) = v.v.2.1 ∧ t.dd.map (ev2 M) = v.v.2.2.1 ∧
  ev2 M t.u = v.v.2.2.2.1 ∧ t.pt.map (ev2 M) = v.en.pt ∧ t.s.map (ev2 M) = v.en.s

/-- A drop-in HAR for the node's exposed fields, even if no intermediate claims are retained in the result. -/
theorem treeClaimsHar24 (mode : IotaMode) (hmode : mode ≠ .parentRC) (slimEnd : Bool)
    (κ : ℕ) (hκ : 5 ≤ κ) (a : ℕ) (gate : Cell) :
    Har gate (treeG24 mode slimEnd (κ - 1) (List.range 24) κ a gate >>= fun t ↦ pure t.toClaims)
      (treeProg24 κ) (layItems (treeItems24 κ) a) TreeClaimsRep24 := by
  refine (har_iff _ _ _ _ _).2 fun c M hg ↦ ?_
  have h := (har_iff _ _ _ _ _).1 (treeHar24 mode hmode slimEnd κ hκ a gate) c M hg
  refine hsA_bind h fun t ht ↦ hsA_pure (runs_mono ht fun v hv ↦ ?_)
  obtain ⟨⟨hδ, hρ, hdd, hu, _⟩, _, _, hpt, hs⟩ := hv
  exact ⟨hδ, hρ, hdd, hu, hpt, hs⟩

/-- The R8 schedule and the R9 HAR use identical tree event items at P17T24. -/
theorem treeItems24_P17T24 : treeItems24 18 = R8T24.treePartT24 R8T24.P17T24 := by
  decide +kernel

end R9T24
