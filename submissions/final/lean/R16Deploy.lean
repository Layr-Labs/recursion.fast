-- R16 deployment boundary. Uses R14Node's actual circuit, program and 76+32 tables.
-- Static checks are propositions from the success branch, never an evaluation oracle.
import R15Lookup
import R15Copy
import R16Data
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000

namespace Lvm6.H19.Deploy
open RecursionFast Lvm Lvm.Loop Lvm.Typed Lvm6.Node.Dep Lvm6.Node.R14
open Lvm6.Node.Mb Lvm6.H19.Terminal

structure Payload where
  lay : Lay
  pt : V.PT

def decode (lh ph : String) : Option Payload :=
  (LayData.LayP.ofHex lh).map fun p => ⟨layOfP24 p, V.PT.ofHex ph⟩

def actual := decode Data19.layout Data19.classes

def Payload.ti (d : Payload) := tiOfLM24 d.lay (progMbT24 d.lay)

def ptrOK (l : Lay) : Bool :=
  let p := pSF24 l ⟨nK, 0⟩
  decide (p.k = 1681612 ∧ p.e = 0)

def baseOK (d : Payload) : Bool :=
  ptrOK d.lay && staticOkT24 d.ti d.pt

theorem bound (d : Payload) (ok : baseOK d = true) :
    StaticFacts24 d.ti d.pt ∧ pSF24 d.lay ⟨nK, 0⟩ = ⟨1681612, 0⟩ := by
  obtain ⟨hp, hg⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨staticOkT24_sound _ _ _ hg, ?_⟩
  unfold ptrOK at hp
  cases h : pSF24 d.lay ⟨nK, 0⟩
  simp [h] at hp
  obtain ⟨rfl,rfl⟩ := hp
  rfl

theorem cached_sig (d : Payload) (ok : baseOK d = true) :
    soOf24 d.lay = (Q.qsig6 sigI sigIl sbC ⟨1681612, 0⟩).1 := by
  rw [soOf24, (bound d ok).2]

theorem seeds_in_trace : seedBlocks24.all (fun i => decide (i < 4352)) = true := by decide +kernel

def relocated (t w : Nat) := (addr page t w).getD 0

def rowCheck (t a n : Nat) : Bool :=
  let b := relocated t a
  decide (2097152 ≤ a ∧ a+n ≤ 3145728 ∧ b % n = 0 ∧ b+n ≤ 42*131072) &&
  (List.range n).all fun j => decide (addr page t (a+j) = some (b+j))

def pairCheck (l : Lay) (t τ : Nat) (p : Nat × Nat) : Bool :=
  rowCheck t (alignW (mbPar24 l) τ p.1) (2^τ) &&
  rowCheck t (alignW (mbPar24 l) τ p.2) (2^τ)

def hotOK (l : Lay) : Bool :=
  let words := copyWords24 l
  [0,1].all fun t => (List.range capTaus24.length).all fun k =>
    pairCheck l t (capTaus24.getD k 0) (words.getD k (0,0))

attribute [local irreducible] capTaus24 copyWords24

theorem pair_ok (l : Lay) (h : hotOK l = true) {t k : ℕ} (ht : t < 2)
    (hk : k < capTaus24.length) :
    rowCheck t (alignW (mbPar24 l) capTaus24[k] (pairFst (copyWords24 l) k)) (2^capTaus24[k]) = true ∧
    rowCheck t (alignW (mbPar24 l) capTaus24[k] (pairSnd (copyWords24 l) k)) (2^capTaus24[k]) = true := by
  have hm : t ∈ [0,1] := by simp; omega
  have a := List.all_eq_true.mp (List.all_eq_true.mp h _ hm) k (List.mem_range.mpr hk)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at a
  unfold pairCheck at a
  rw [← pairFst_eq (copyWords24 l) k, ← pairSnd_eq (copyWords24 l) k] at a
  exact Bool.and_eq_true_iff.mp a

theorem row_ok {t a n : Nat} (h : rowCheck t a n = true) :
    (2097152 ≤ a ∧ a+n ≤ 3145728 ∧ relocated t a % n = 0 ∧ relocated t a + n ≤ 42*131072) ∧
    ∀ j < n, addr page t (a+j) = some (relocated t a+j) := by
  obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨of_decide_eq_true h1, fun j hj => of_decide_eq_true (List.all_eq_true.mp h2 j (List.mem_range.mpr hj))⟩

#print axioms bound
#print axioms cached_sig
#print axioms seeds_in_trace
#print axioms pair_ok
end Lvm6.H19.Deploy
