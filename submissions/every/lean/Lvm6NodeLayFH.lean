-- Wave 1A: fast guard Bools and `Q_sig` pointer cache (`pSFH`, `pSCH`, `bitsAuxInBCH`, `nodeLayB3CH`).
import Lvm6NodeLayF
import Lvm6NodeAuxH
import Lvm6NodeBuildFH

set_option autoImplicit false

namespace Lvm6.Node.Dep

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Typed Lvm.BitsTab Lvm.QSig Lvm.Q2 Lvm6.BF Lvm6.Ty Lvm6.Node
open Lvm6.Q (qsig6)

/-- **`qltCstBH`, fast**: `cstOf6H` uses `qltData6F`. -/
def qltCstBFH (lay : Lay) : Bool := decide (lay.cst = cstOf6H)

theorem qltCstBFH_eq (lay : Lay) : qltCstBFH lay = qltCstBH lay := by
  simp only [qltCstBFH, qltCstBH, cstOf6H_eq]

/-- `node6EH` twin, then `Q_link` over the Wave 1A child. -/
def preSFH (lay : Lay) : FM Unit :=
  node6EHF (tiOfH lay) (pubCOfH lay) ainC yInC ownC ownYC gateC >>= fun _ ↦ lift layerLinkH

/-- **`Q_sig` pointer in the Wave 1A circuit, fast.** -/
def pSFH (lay : Lay) (p : Ptr) : Ptr := (preSFH lay ⟨p, #[], []⟩).2.p

theorem pSFH_eq (lay : Lay) (p : Ptr) : pSFH lay p = pSH lay p := by
  have h1 : (node6EHF (tiOfH lay) (pubCOfH lay) ainC yInC ownC ownYC gateC ⟨p, #[], []⟩).2.p = pLH lay p := by
    rw [rep_node6EH, pushAll_p]
    rfl
  rw [pSFH, preSFH, bind_def, lift_snd_p, h1]
  rfl

private theorem bm_bind_r {α β : Type} (m : BM α) {f g : α → BM β} (h : ∀ x, f x = g x) :
    (m >>= f) = (m >>= g) := by
  have : f = g := funext h
  rw [this]

private theorem bm_bind_l {α β : Type} {m₁ m₂ : BM α} (hm : m₁ = m₂) (f : α → BM β) :
    (m₁ >>= f) = (m₂ >>= f) := by
  rw [hm]

private theorem bm_bind_lr {α β : Type} {m₁ m₂ : BM α} {f g : α → BM β} (hm : m₁ = m₂) (hf : ∀ x, f x = g x) :
    (m₁ >>= f) = (m₂ >>= g) := by
  have : f = g := funext hf
  rw [hm, this]

private theorem endProg1G_congrY {Ti Ti' : TInst6} (h : Ti.lay.yregs = Ti'.lay.yregs)
    (pubC : ℕ → Cell) (ain : List C2) (yIn : C2) (own : List C2) (ownY : C2) (B K₁ K₂ : ℕ)
    (z one : C2) (r : Lvm6.RideH1.Rider1) (q : ℕ) (pt : List C2) (st : Lvm6.RideH1.Q.RSt1C) (gate : Cell) :
    Lvm6.RideH1.Q.endProg1G Ti pubC ain yIn own ownY B K₁ K₂ z one r q pt st gate =
      Lvm6.RideH1.Q.endProg1G Ti' pubC ain yIn own ownY B K₁ K₂ z one r q pt st gate := by
  cases r <;> simp only [Lvm6.RideH1.Q.endProg1G, Lvm6.QD.qacc6, Lvm6.QD.pubBase, Lvm6.QD.onesOf, h]

private theorem runSegsG_congrY {Ti Ti' : TInst6} (h : Ti.lay.yregs = Ti'.lay.yregs)
    (pubC : ℕ → Cell) (ain : List C2) (yIn : C2) (own : List C2) (ownY : C2) (B K₁ K₂ : ℕ)
    (z one : C2) (d : ℕ) : ∀ (ss : List Lvm6.RideH1.Seg) (q : ℕ) (cv : C2) (st : Lvm6.RideH1.Q.RSt1C) (gate : Cell),
    Lvm6.RideH1.Q.runSegsG Ti pubC ain yIn own ownY B K₁ K₂ z one d ss q cv st gate =
      Lvm6.RideH1.Q.runSegsG Ti' pubC ain yIn own ownY B K₁ K₂ z one d ss q cv st gate
  | [], _, _, _, _ => rfl
  | .plain _ :: rest, q, cv, st, gate => by
    unfold Lvm6.RideH1.Q.runSegsG
    exact bm_bind_r _ fun _ ↦ bm_bind_l (runSegsG_congrY h _ _ _ _ _ _ _ _ _ _ _ rest _ _ _ _) _
  | .ride _ _ _ false :: rest, q, cv, st, gate => by
    unfold Lvm6.RideH1.Q.runSegsG
    exact bm_bind_r _ fun _ ↦ bm_bind_r _ fun _ ↦ bm_bind_r _ fun _ ↦ bm_bind_r _ fun _ ↦
      bm_bind_l (runSegsG_congrY h _ _ _ _ _ _ _ _ _ _ _ rest _ _ _ _) _
  | .ride r _ _ true :: rest, q, cv, st, gate => by
    unfold Lvm6.RideH1.Q.runSegsG
    exact bm_bind_r _ fun _ ↦ bm_bind_r _ fun _ ↦ bm_bind_r _ fun _ ↦
      bm_bind_lr (endProg1G_congrY h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) fun _ ↦
        bm_bind_r _ fun _ ↦ bm_bind_l (runSegsG_congrY h _ _ _ _ _ _ _ _ _ _ _ rest _ _ _ _) _

private theorem layerHRGH1_congrY {Ti Ti' : TInst6} (h : Ti.lay.yregs = Ti'.lay.yregs)
    (pubC : ℕ → Cell) (ain : List C2) (yIn : C2) (own : List C2) (ownY : C2) (B K₁ K₂ : ℕ)
    (L q : ℕ) (cl : Lvm6.QK.ClaimCH) (st : Lvm6.RideH1.Q.RSt1C) (gate : Cell) :
    Lvm6.RideH1.Q.layerHRGH1 Ti pubC ain yIn own ownY B K₁ K₂ L q cl st gate =
      Lvm6.RideH1.Q.layerHRGH1 Ti' pubC ain yIn own ownY B K₁ K₂ L q cl st gate := by
  unfold Lvm6.RideH1.Q.layerHRGH1
  exact bm_bind_r _ fun _ ↦ bm_bind_r _ fun _ ↦ bm_bind_r _ fun _ ↦ bm_bind_r _ fun _ ↦
    bm_bind_r _ fun _ ↦ bm_bind_r _ fun _ ↦ bm_bind_r _ fun _ ↦
    (bm_bind_l (runSegsG_congrY h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) _).trans <|
    bm_bind_r _ fun _ ↦
    (bm_bind_l (runSegsG_congrY h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) _)

private theorem layersHRGH1_congrY {Ti Ti' : TInst6} (h : Ti.lay.yregs = Ti'.lay.yregs)
    (pubC : ℕ → Cell) (ain : List C2) (yIn : C2) (own : List C2) (ownY : C2) (B K₁ K₂ : ℕ) :
    ∀ (ls : List ℕ) (q : ℕ) (cl : Lvm6.QK.ClaimCH) (st : Lvm6.RideH1.Q.RSt1C) (gate : Cell),
    Lvm6.RideH1.Q.layersHRGH1 Ti pubC ain yIn own ownY B K₁ K₂ ls q cl st gate =
      Lvm6.RideH1.Q.layersHRGH1 Ti' pubC ain yIn own ownY B K₁ K₂ ls q cl st gate
  | [], _, _, _, _ => rfl
  | L :: rest, q, cl, st, gate => by
    unfold Lvm6.RideH1.Q.layersHRGH1
    exact (bm_bind_l (layerHRGH1_congrY h _ _ _ _ _ _ _ _ L q cl st gate) _).trans
      (bm_bind_r _ fun _ ↦ layersHRGH1_congrY h _ _ _ _ _ _ _ _ rest _ _ _ gate)

private theorem layer0RGH1_congrY {Ti Ti' : TInst6} (h : Ti.lay.yregs = Ti'.lay.yregs)
    (pubC : ℕ → Cell) (ain : List C2) (yIn : C2) (own : List C2) (ownY : C2) (B K₁ K₂ : ℕ)
    (q : ℕ) (cl : Lvm6.QK.ClaimC) (rl : List C2) (st : Lvm6.RideH1.Q.RSt1C) (gate : Cell) :
    Lvm6.RideH1.Q.layer0RGH1 Ti pubC ain yIn own ownY B K₁ K₂ q cl rl st gate =
      Lvm6.RideH1.Q.layer0RGH1 Ti' pubC ain yIn own ownY B K₁ K₂ q cl rl st gate := by
  unfold Lvm6.RideH1.Q.layer0RGH1
  exact bm_bind_r _ fun _ ↦ bm_bind_r _ fun _ ↦ bm_bind_r _ fun _ ↦ bm_bind_r _ fun _ ↦
    bm_bind_r _ fun _ ↦ bm_bind_r _ fun _ ↦ bm_bind_r _ fun _ ↦
    (bm_bind_l (runSegsG_congrY h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) _)

theorem ridePrefixGH1_congrY {Ti Ti' : TInst6} (h : Ti.lay.yregs = Ti'.lay.yregs)
    (pubC : ℕ → Cell) (ain : List C2) (yIn : C2) (own : List C2) (ownY : C2)
    (B K₁ K₂ a : ℕ) (gate : Cell) :
    Lvm6.RideH1.Q.ridePrefixGH1 Ti pubC ain yIn own ownY B K₁ K₂ a gate =
      Lvm6.RideH1.Q.ridePrefixGH1 Ti' pubC ain yIn own ownY B K₁ K₂ a gate := by
  unfold Lvm6.RideH1.Q.ridePrefixGH1
  exact bm_bind_r _ fun _ ↦ bm_bind_r _ fun _ ↦
    (bm_bind_l (layer0RGH1_congrY h _ _ _ _ _ _ _ _ _ _ _ _ _) _).trans <|
    bm_bind_r _ fun _ ↦
    (bm_bind_l (layersHRGH1_congrY h _ _ _ _ _ _ _ _ _ _ _ _ _) _)

theorem n6H_congrY {lay lay' : Lay} (h : lay.yregs = lay'.yregs) : n6H lay = n6H lay' := by
  have hb : Lvm6.QD.pubBase (tiOfH lay) = Lvm6.QD.pubBase (tiOfH lay') := by
    simp only [Lvm6.QD.pubBase, tiOfH, h]
  have hp : pubCOfH lay = pubCOfH lay' := by
    funext y; unfold pubCOfH; rw [hb]
  simp only [n6H, node6EH, hp]
  exact ridePrefixGH1_congrY h _ _ _ _ _ _ _ _ _ _

theorem pSH_congrY {lay lay' : Lay} (h : lay.yregs = lay'.yregs) (p : Ptr) : pSH lay p = pSH lay' p := by
  simp only [pSH, pLH, n6H_congrY h]

/-- **`pSH lay ⟨nK, 0⟩` with a cache.** -/
def pSCH (cl : Lay) (cp : Ptr) (lay : Lay) : Ptr := if lay.yregs = cl.yregs then cp else pSFH lay ⟨nK, 0⟩

theorem pSCH_eq {cl : Lay} {cp : Ptr} (hc : cp = pSH cl ⟨nK, 0⟩) (lay : Lay) :
    pSCH cl cp lay = pSH lay ⟨nK, 0⟩ := by
  unfold pSCH
  split
  · rename_i h
    rw [hc, pSH_congrY h]
  · exact pSFH_eq lay _

/-- **`bitsAuxInBH`, fast.** -/
def bitsAuxInBFH (lay : Lay) : Bool :=
  pairsBF (lay.aux.drop powAnsH.length) (bitsRowsSH (qsig6 sigI sigIl sbC (pSFH lay ⟨nK, 0⟩)).1)

theorem bitsAuxInBFH_eq (lay : Lay) : bitsAuxInBFH lay = bitsAuxInBH lay := by
  rw [bitsAuxInBFH, pSFH_eq, pairsBF_eq]
  rfl

/-- **`auxOf6H`, built directly.** -/
def auxOf6HF (so : SigOut × WalkC) (base : ℕ → ℕ) : List ABlk :=
  ((List.range powAnsH.length).map fun k ↦ powBlk (powAnsH.getD k (0, 0)).2 (base k) (powAnsH.getD k (0, 0)).1) ++
    ((bitsRowsSH so).zipIdx).flatMap fun (r, i) ↦
      [⟨0, boolRowsF (base (powAnsH.length + 2 * i))⟩, ⟨0, outRowsL r.1 (base (powAnsH.length + 2 * i)) r.2⟩]

theorem auxOf6HF_eq (so : SigOut × WalkC) (base : ℕ → ℕ) : auxOf6HF so base = auxOf6H so base := by
  simp only [auxOf6HF, auxOf6H, boolBlk6_eq, outBlk6_eq]

/-- **`bitsAuxInBH` with the pointer cache `(cl, cp)`.** -/
def bitsAuxInBCH (cl : Lay) (cp : Ptr) (lay : Lay) : Bool :=
  pairsBF (lay.aux.drop powAnsH.length) (bitsRowsSH (qsig6 sigI sigIl sbC (pSCH cl cp lay)).1)

theorem bitsAuxInBCH_eq {cl : Lay} {cp : Ptr} (hc : cp = pSH cl ⟨nK, 0⟩) (lay : Lay) :
    bitsAuxInBCH cl cp lay = bitsAuxInBH lay := by
  rw [bitsAuxInBCH, pSCH_eq hc, pairsBF_eq]
  rfl

/-- **`nodeLayB3H`, fast, with the pointer cache `(cl, cp)`.** -/
def nodeLayB3CH (cl : Lay) (cp : Ptr) (Ti : TInst6) : Bool :=
  powAuxInBH Ti.lay && qltCstBFH Ti.lay && pubCellsB Ti && noPubB Ti && bitsAuxInBCH cl cp Ti.lay && ccRegsRBH Ti

theorem nodeLayB3CH_eq {cl : Lay} {cp : Ptr} (hc : cp = pSH cl ⟨nK, 0⟩) (Ti : TInst6) :
    nodeLayB3CH cl cp Ti = nodeLayB3H Ti := by
  rw [nodeLayB3CH, nodeLayB3H, nodeLayBH, qltCstBFH_eq, bitsAuxInBCH_eq hc]

end Lvm6.Node.Dep
