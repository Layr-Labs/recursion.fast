import DPackBShort
import Lvm6WhirWeights

namespace Lvm6.Subfield32.Deployed.PackB
open Lvm6.Whir
open Lvm6.Subfield32.Deployed

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound
  LeanVM.Protocol.Whir.AffineCombiner VerifierProgram Polynomial Finset

variable {n m : ℕ}

def synQ (Q : Wd E2 n m) : Wd E2 n (m+1) := fun b p ↦ if b 0 then Q (Fin.tail b) p else 0

@[simp] theorem syn_false (Q : Wd E2 n m) (x : Fin m → Bool) (p : Fin n) :
    synQ Q (Fin.cons false x) p=0 := by simp [synQ]
@[simp] theorem syn_true (Q : Wd E2 n m) (x : Fin m → Bool) (p : Fin n) :
    synQ Q (Fin.cons true x) p=Q x p := by simp [synQ]

@[simp] theorem fold_syn (D : Fin n ↪ E2) (α β : E2) (Q : Wd E2 n m) :
    foldQ D α β (synQ Q) = Q := by funext u p; simp [foldQ]

def synRnd (c : E2) (r : Rnd E2) : Rnd E2 := ⟨c,0,0,0,r.α,r.β⟩

def synTab (Φ : List E2 → E2) (x : List E2) : E2 := Φ x.tail

theorem ma_syn {q : ℕ} {Φ : List E2 → E2} (hm : MA q Φ) : MA (q+1) (synTab Φ) := by
  refine ⟨fun x y ↦ ?_,fun _ ↦ hm⟩
  simp only [synTab,List.tail_cons]; ring

@[simp] theorem fold_synTab (Φ : List E2 → E2) (a : E2) : Lvm6.Subfield32.Deployed.foldTab (synTab Φ) a = Φ := by
  funext x; simp only [Lvm6.Subfield32.Deployed.foldTab,synTab,List.tail_cons]; ring

theorem den_syn (κ : ℕ) (Φ : List E2 → E2) (P : Tup E2 m) :
    Lvm6.Subfield32.Deployed.denE κ (synTab Φ) (joinT 0 P)=Lvm6.Subfield32.Deployed.denE κ Φ P := by
  rw [Lvm6.Subfield32.Deployed.denE_join]
  simp [synTab, Lvm6.Subfield32.Deployed.denE]

theorem noExc_syn (D : Fin n ↪ E2) (Q : Wd E2 n m) (d A : ℕ) (a b : E2) :
    NoExc D (synQ Q) d A a b := by
  classical
  intro hm
  obtain ⟨P,hP,ha,hbad⟩ := (mem_excSet ..).mp hm
  apply hbad
  have hc : comb D (fun u ↦ synQ Q (Fin.cons true u)) (fun u ↦ synQ Q (Fin.cons false u)) a b = Q := by
    funext u p; simp [comb]
  refine ⟨P,0,hP,fun u ↦ by simp,fun u ↦ by simp,?_⟩
  rw [hc]
  apply le_trans (b:=0) _ (by decide)
  apply le_of_eq
  apply Finset.card_eq_zero.mpr
  ·
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    simp only [Finset.mem_filter] at hx
    obtain ⟨hx, u, hu⟩ := hx
    simpa [((mem_agree D P Q x).mp hx) u] using hu

theorem good_syn (D : Fin n ↪ E2) (Q : Wd E2 n m) (κ : ℕ) (Φ : List E2 → E2) (c : E2) (A d : ℕ) (r : Rnd E2) :
    RGood D (synQ Q) (Lvm6.Subfield32.Deployed.denE κ (synTab Φ)) c A d (synRnd c r) := by
  classical
  refine ⟨noExc_syn _ _ _ _ _ _,?_⟩
  intro P hP ha hw
  rw [←Lvm6.Subfield32.Deployed.denE_fold,fold_synTab] at hw
  simp only [synRnd,foldClaim,sub_self,mul_zero,add_zero] at hw
  refine ⟨joinT 0 P,⟨degLE_joinT (fun u ↦ by simp) hP,?_⟩,(den_syn _ _ _).trans hw⟩
  rw [fold_syn]
  apply le_trans (b:=0) _ (by decide)
  apply le_of_eq
  apply Finset.card_eq_zero.mpr
  ·
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    simp only [Finset.mem_filter] at hx
    obtain ⟨hx,v,hv⟩ := hx
    have h := (mem_agree D P Q x).mp hx
    apply hv
    simp only [joinT,synQ]; split <;> simp [h]

/-- A private six-round synthetic level whose first fold has zero even lanes,
and whose real query readings use the first public deterministic fold. -/
noncomputable def synMid : MidLv E2 Lvm6.Subfield32.Deployed.WtE (2^23) 6 (2^22) 4 :=
  { Lvm6.Subfield32.Deployed.midB0L with word := fun cs ↦ synQ (packed cs), vals := fun rs ↦ mid.vals rs.tail }

end Lvm6.Subfield32.Deployed.PackB
