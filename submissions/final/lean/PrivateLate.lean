import SharedLate

section ScopePackedLatePool

namespace Packed674.JointLate
open RecursionFast Lvm.Bip Lvm.FS Finset Machine Machine.Chain
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

variable {L : Log} {i : Nat}

/-- Recover the committed root from the statement-seeded query for each layer. -/
def privateChargedRoot (k : Fin 3) (t : Log) : Digest :=
  let q := queryAt (drawPast k t) (![2,170,222] k)
  win q (q.size-40)

def privateObligation (k : Fin 3) (target : Target) (L : Log) (i j : Nat) : Option Digest :=
  if hj : j < L.length then
    let root := privateChargedRoot k (history L L[j].1)
    target (frozenPrefix L root) root i
  else none

def privatePool (k : Fin 3) (target : Target) (L : Log) (i : Nat) : Finset Digest :=
  if Bad L then ∅ else
    (charges (tree k) L).biUnion fun j => (privateObligation k target L i j).toFinset

variable {l : Layer} {k : Fin 3} {target : Target}

theorem privatePool_bound (target : Target) (_hi : i ∈ band (tree k)) :
    (privatePool k target L i).card ≤ load (tree k) i.log2 := by
  unfold privatePool
  split
  next => simp
  next safe =>
    refine card_biUnion_le.trans (le_trans ?_ (charge_bound safe (tree k)))
    have one (j : Nat) : (privateObligation k target L i j).toFinset.card ≤ 1 := by
      cases privateObligation k target L i j <;> simp
    simpa using sum_le_sum (s := charges (tree k) L) (fun j _ => one j)

open Lvm.Bip Multiproof.TruncatedMerkle
open scoped NNReal
theorem privatePool_rate (target : Target) (hi : i ∈ band (tree k)) :
    ((satisfying fun a => trimMchg (Columns14.Trial.width (tree k) i) a ∈ privatePool k target L i).card : ℝ≥0) ≤
      ((BitLabels.retroShare (tree k).idx (Columns14.Trial.depth (tree k) - i.log2) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139) * 2^256 :=
  fiber_rate hi _ (privatePool_bound target hi)

end
end Packed674.JointLate

end ScopePackedLatePool

section ScopePackedRetro

namespace Packed674.JointBinding
open JointLedger
open RecursionFast Lvm.Bip Multiproof.TruncatedMerkle Machine Finset
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

def privateCharge (L : Log) (q : ByteArray) : Finset Digest :=
  match classify q with
  | some (_,t,d,j,w) =>
    if h : t < 3 ∧ w < 31 then
      let k : Fin 3 := ⟨t,h.1⟩
      let i := 2^d+j
      if i ∈ Packed674.JointLate.band (tree k) then
        satisfying fun a => trimMchg (Columns14.Trial.width (tree k) i) a ∈ Packed674.JointLate.privatePool k (canonical (tree k)) L i
      else ∅
    else ∅
  | none => ∅

def privateRetro (L : Log) : Prop :=
  ∃ t, ∃ h : t < L.length, 0 < t ∧ L[t].2 ∈ privateCharge (L.take t) L[t].1

variable {L pre tail : Log} {q : ByteArray} {a : Digest}

theorem privateRetro_of_charge (eq : L = (pre ++ [(q,a)]) ++ tail) (ne : pre ≠ [])
    (mem : a ∈ privateCharge pre q) : privateRetro L := by
  subst L
  have ht : pre.length < (pre ++ [(q,a)]).length := by simp
  refine ⟨pre.length,by simp,List.length_pos_iff.mpr ne,?_⟩
  rwa [List.take_append_of_le_length ht.le,List.getElem_append_left ht,
    List.take_left,List.getElem_concat_length rfl]

theorem privateRetro_last (safe : ¬privateRetro L) (bad : privateRetro (L ++ [(q,a)])) : a ∈ privateCharge L q := by
  obtain ⟨t,ht,pos,mem⟩ := bad
  have len : (L ++ [(q,a)]).length = L.length + 1 := by simp
  by_cases lt : t < L.length
  · rw [List.take_append_of_le_length lt.le,List.getElem_append_left lt] at mem
    exact (safe ⟨t,lt,pos,mem⟩).elim
  have : t = L.length := by omega
  subst t
  rwa [List.take_left,List.getElem_concat_length rfl] at mem

theorem privateRetro_bound (safe : ¬privateRetro L) :
    ((satisfying fun a => privateRetro (L ++ [(q,a)])).card : ℝ≥0) ≤ ((privateCharge L q).card : ℝ≥0) := by
  exact Nat.cast_le.mpr (card_le_card fun a ha => privateRetro_last safe ((mem_satisfying _ a).mp ha))

end
end Packed674.JointBinding

end ScopePackedRetro

section ScopePackedRetroLaw

namespace Packed674.JointBinding
open JointLedger
open RecursionFast Lvm Lvm.FS Lvm.Bip Multiproof.TruncatedMerkle Machine Machine.Chain BEEP Layer Finset
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

theorem privateRetro_law : JointLedger.RetroLaw privateRetro where
  empty := by rintro ⟨t,h,_⟩; simp at h
  first := by
    rintro q a ⟨t,h,pos,_⟩
    simp only [List.length_singleton] at h
    omega
  step := by
    intro L q _ _ _ safe _
    refine (privateRetro_bound safe).trans ?_
    unfold privateCharge JointLedger.retroUnits
    cases he : classify q with
    | none => simp
    | some info =>
      obtain ⟨b,t,d,j,w⟩ := info
      simp only
      split
      next h =>
        rw [ite_eq_left h.2]
        split
        next hi =>
          have hlog : (2^d + j).log2 = d := by
            have hj := (classify_bounds he).2.2.1
            exact (Nat.log2_eq_iff (by positivity)).mpr ⟨Nat.le_add_right _ _, by rw [Nat.pow_succ]; omega⟩
          have hidx : (tree ⟨t,h.1⟩).idx = t := by
            match t, h.1 with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
          have hdep : Columns14.Trial.depth (tree ⟨t,h.1⟩) = height t := by
            match t, h.1 with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
          have hr := Packed674.JointLate.privatePool_rate (L := L) (JointBinding.canonical (tree ⟨t,h.1⟩)) hi
          rw [hlog, hidx, hdep] at hr
          exact hr
        next => simp
      next => simp

end
end Packed674.JointBinding

end ScopePackedRetroLaw
