import EVPhase

set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 1200000

namespace Lvm6.Node2.EV.CCHar

open RecursionFast Lvm Lvm.Replay Lvm6.Q Lvm6.QK Lvm6.Node Lvm6.Node.Dep
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V LeanVM.Parameters
open Lvm6.Node2.EV Lvm6.Node2.EV.OpenSlots Lvm6.Node2.EV.Row
open Lvm6.K.RideP.EV Lvm6.AsmFrob6 Lvm6.QC.Frob6 Lvm6.QC.L1PQ2 Lvm6.QC.PQ2
open Lvm6.Whir.PQ Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.TermP1 Lvm6.Whir.PQ.BLD Lvm6.Whir.PQ2Bridge
open Lvm6.PQ2Params17
open Multiproof.SmallCaps

theorem forall₂_app {α β : Type} {R : α → β → Prop} {l₁ l₂ : List α} {m₁ m₂ : List β}
    (h₁ : List.Forall₂ R l₁ m₁) (h₂ : List.Forall₂ R l₂ m₂) : List.Forall₂ R (l₁ ++ l₂) (m₁ ++ m₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons h _ ih => exact .cons h ih

theorem forall₂_map_map {α β γ : Type} {R : β → γ → Prop} (l : List α) (f : α → β) (g : α → γ)
    (h : ∀ a ∈ l, R (f a) (g a)) : List.Forall₂ R (l.map f) (l.map g) := by
  induction l with
  | nil => exact .nil
  | cons a l ih => exact .cons (h a List.mem_cons_self) (ih fun b hb ↦ h b (List.mem_cons_of_mem _ hb))

theorem bitsF_hi (a k n : ℕ) : (E2V.bitsF (a * 2 ^ k) (k + n) : List E2) = E2V.bitsF 0 k ++ E2V.bitsF a n := by
  rw [← List.take_append_drop k (E2V.bitsF (a * 2 ^ k) (k + n) : List E2), Mb.bitsF_take _ _ _ (by omega),
    Mb.bitsF_drop _ _ _ (by omega), Nat.add_sub_cancel_left, Nat.mul_div_cancel _ (by positivity),
    show a * 2 ^ k = 0 + 2 ^ k * a by ring, Ty.bitsF_add_mul]

theorem bitsF4_of_lt8 {m : ℕ} (hm : m < 8) : (E2V.bitsF m 4 : List E2) = E2V.bitsF m 3 ++ [0] := by
  rw [← List.take_append_drop 3 (E2V.bitsF m 4 : List E2), Mb.bitsF_take _ _ _ (by omega),
    Mb.bitsF_drop _ _ _ (by omega), show 4 - 3 = 1 by rfl, show m / 2 ^ 3 = 0 by omega]
  rfl

theorem four_getD {α : Type} (l : List α) (d : α) (hl : l.length = 4) :
    [l.getD 0 d, l.getD 1 d, l.getD 2 d, l.getD 3 d] = l := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨e, _ | ⟨f, l⟩⟩⟩⟩⟩ <;> simp_all

theorem hs_ccPre_ev {c : Ctx} {M : Mem} (o : NodeOutE) :
    Hs c M (Dep.ccPre o) fun pr ↦ ev2 M pr.1 = 0 ∧ ev2 M pr.2.1 = 1 ∧
      pr.2.2.map (ev2 M) = (List.range 4).map fun m ↦
        E2V.eqAtF (o.tree.ρ.map (ev2 M)) 0 * ev2 M ⟨o.tree.δ.getD m pr.1.re, pr.1.re⟩ +
          ev2 M (o.tree.dd.getD m pr.1) := by
  unfold Dep.ccPre
  refine hs_bind (hs_g2Zero _) fun z hz ↦ hs_bind (hs_g2Const 1 z) fun one hone ↦
    hs_bind (QC.hs_eqAtG hz (ev2_one' hone) o.tree.ρ 0) fun e he ↦
      hs_bind (QC.hs_mapB_eq (g := fun m ↦ E2V.eqAtF (o.tree.ρ.map (ev2 M)) 0 *
          ev2 M ⟨o.tree.δ.getD m z.re, z.re⟩ + ev2 M (o.tree.dd.getD m z)) (List.range 4)
        fun m _ ↦ hs_mono (hs_g2Mul _ _ _) fun r hr ↦ ?_) fun tv htv ↦
        hs_pure ⟨QC.ev2_of_zero hz, ev2_one' hone, htv⟩
  rw [ev2_mul hr, he]

theorem tree_ok_ev {M : Mem} {I : Dep.Inp} {ot : TreeOutFrob} (h : Digest)
    (eR : I.tRho.map (ev2 M) = ot.ρ) :
    List.Forall₂ (fun G cl ↦ QC.ClaimAt (· = M) cl G) (Dep.treeClaimGs I) (treeClaimsFrob 18 h ot) := by
  have e8 : List.range 8 = List.range 4 ++ (List.range 4).map (4 + ·) := List.range_add (n := 4) (m := 4)
  simp only [Dep.treeClaimGs, treeClaimsFrob, TreeOutFrob.toDummy, K.treeColsS, K.treeCols, e8,
    List.map_append, List.map_map, List.append_assoc]
  refine forall₂_app (forall₂_map_map _ _ _ fun m hm ↦ ?_)
    (forall₂_app (forall₂_map_map _ _ _ fun m hm ↦ ?_) (forall₂_map_map _ _ _ fun m hm ↦ ?_))
  · have hm' : m < 4 := List.mem_range.mp hm
    refine (QC.eqBitsClaim_ok (· = M) I.tRho ot.ρ (2 * m) 5 0 (fun _ hM ↦ by rw [hM]; exact eR)).congr
      fun X ↦ ?_
    show eqPt (ot.ρ ++ E2V.bitsF (2 * m) 5) X = eqPt (ot.ρ ++ ([0] ++ (E2V.bitsF m 3 ++ [0]))) X
    rw [show (5 : ℕ) = 4 + 1 from rfl, E2V.bitsF_two_mul, bitsF4_of_lt8 (by omega)]; rfl
  · have hm' : m < 4 := List.mem_range.mp hm
    refine (QC.eqBitsClaim_ok (· = M) I.tRho ot.ρ (2 * (4 + m)) 5 0
      (fun _ hM ↦ by rw [hM]; exact eR)).congr fun X ↦ ?_
    show eqPt (ot.ρ ++ E2V.bitsF (2 * (4 + m)) 5) X = eqPt (ot.ρ ++ ([0] ++ (E2V.bitsF (4 + m) 3 ++ [0]))) X
    rw [show (5 : ℕ) = 4 + 1 from rfl, E2V.bitsF_two_mul, bitsF4_of_lt8 (by omega)]; rfl
  · have hm' : m < 4 := List.mem_range.mp hm
    refine (QC.eqBitsClaim_ok (· = M) [] [] ((4 + m) * 2 ^ 18) 22 0 (fun _ _ ↦ rfl)).congr fun X ↦ ?_
    show eqPt ([] ++ E2V.bitsF ((4 + m) * 2 ^ 18) 22) X = eqPt (E2V.bitsF 0 18 ++ E2V.bitsF (4 + m) 3 ++ [0]) X
    rw [List.nil_append, show (22 : ℕ) = 18 + 4 from rfl, bitsF_hi, bitsF4_of_lt8 (by omega), List.append_assoc]


end Lvm6.Node2.EV.CCHar
