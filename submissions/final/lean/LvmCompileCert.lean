import Mathlib.Basic.ENNReal.BigOperators
import LvmLog
import Mathlib.Logic.Relation
import LvmFrontMech
section
section
namespace Lvm.FS
open LeanVM.Parameters LeanVM.Protocol.Compile RecursionFast
open scoped NNReal
open Multiproof.TruncatedMerkle (trimDigest trimDigest_idempotent logicalAnswer referenced)
structure PS where
  p : VerifierProgram Bool
  h : List Ev
  hb : List Ev
  caps : List CapI
namespace Scheme
variable (S : Scheme)
def msgHeadOffsets : List ℕ :=
  [0, 32, 64, 96, 128, 160, 192, 224, 256, 288, 320, 352, 384, 416, 448, 480]
end Scheme
namespace Scheme
variable (S : Scheme)
def InMsg (v : Digest) (m : Bytes) : Prop :=
  (40 ≤ m.length ∧ v = dg (m.drop (m.length - 40))) ∨
  (∃ k ∈ msgHeadOffsets, k + 32 ≤ m.length ∧ v = dg (m.drop k))
theorem inWins_of_inMsg {a : Digest} {m : Bytes} (hcap : 32 + m.length ≤ queryCap) {v : Digest}
    (h : InMsg v m) : InWins v (toQ (a.toList ++ m)) := by
  have hs : (toQ (a.toList ++ m)).size = 32 + m.length := by
    rw [size_toQ, List.length_append, Vector.length_toList]
  rcases h with ⟨h40, rfl⟩ | ⟨k, hk, hkm, rfl⟩
  · refine ⟨by rw [hs]; exact hcap, (toQ (a.toList ++ m)).size - 40, by simp [refOffsets], by rw [hs]; omega, ?_⟩
    unfold win
    rw [hs, qb_toQ, List.drop_append,
      List.drop_eq_nil_of_le (show a.toList.length ≤ 32 + m.length - 40 by rw [Vector.length_toList]; omega),
      List.nil_append, Vector.length_toList, show 32 + m.length - 40 - 32 = m.length - 40 by omega]
  · have hmem : 32 + k ∈ refOffsets (toQ (a.toList ++ m)).size := by
      simp only [msgHeadOffsets, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [refOffsets]
    refine ⟨by rw [hs]; exact hcap, 32 + k, hmem, by rw [hs]; omega, ?_⟩
    unfold win
    rw [qb_toQ, List.drop_append,
      List.drop_eq_nil_of_le (show a.toList.length ≤ 32 + k by rw [Vector.length_toList]; omega),
      List.nil_append, Vector.length_toList, Nat.add_sub_cancel_left]
theorem dg_toList_append (d : Digest) (s : Bytes) : dg (d.toList ++ s) = d := by
  unfold dg
  ext i hi
  simp only [Vector.getElem_ofFn, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simpa using hi)]
  simp [hi]
end Scheme
end Lvm.FS
end
namespace Lvm.FS
open LeanVM.Parameters LeanVM.Protocol.Compile RecursionFast
open scoped NNReal
open Multiproof.TruncatedMerkle (trimDigest trimDigest_idempotent logicalAnswer referenced)
noncomputable def escR (D : List Ev → Prop) : List Ev → VerifierProgram Bool → ℝ≥0
  | h, VerifierProgram.sample k
      => (Fintype.card E : ℝ≥0)⁻¹ * ∑ c : E, escR D (h ++ [Ev.sample c]) (k c)
  | h, VerifierProgram.query i ps k => match answer h i ps with
    | some rows => escR D (h ++ [Ev.query rows]) (k rows)
    | none => 0
  | _, VerifierProgram.fail => 0
  | _, VerifierProgram.ret false => 0
  | h, _ => by classical exact if D h then 0 else 1
theorem coe_escR (D : List Ev → Prop) (h : List Ev) (p : VerifierProgram Bool) :
    (escR D h p : ENNReal) = esc D h p := by
  classical
  induction p generalizing h with
  | ret b => cases b <;> simp only [escR, esc] <;> (try split_ifs) <;> simp
  | fail => simp [escR, esc]
  | read k ih => simp only [escR, esc]; split_ifs <;> simp
  | grind b k ih => simp only [escR, esc]; split_ifs <;> simp
  | commit ht w k ih => simp only [escR, esc]; split_ifs <;> simp
  | sample k ih =>
    simp only [escR, esc]
    rw [ENNReal.coe_mul, ENNReal.ofNNReal_finsetSum,
      ENNReal.coe_inv (by simp), ENNReal.coe_natCast]
    simp only [ih]
  | query i ps k ih =>
    simp only [escR, esc]
    cases answer h i ps with
    | none => simp
    | some rows => exact ih rows _
theorem escR_sample (D : List Ev → Prop) (h : List Ev) (k : E → VerifierProgram Bool) :
    escR D h (.sample k) = (Fintype.card E : ℝ≥0)⁻¹ * ∑ c : E, escR D (h ++ [Ev.sample c]) (k c) := by
  rw [escR]
end Lvm.FS
end
section
section ScopeLvmPotential
namespace Lvm.FS
open LeanVM.Parameters LeanVM.Protocol.Compile RecursionFast
open scoped NNReal
namespace Scheme
variable {S : Scheme} {R : Digest → Wit → Prop}
theorem after_append {α : Type} (p : VerifierProgram α) (h l : List Ev) :
    p.after (h ++ l) = (p.after h).bind fun p' => p'.after l := by
  induction h generalizing p with
  | nil => simp [VerifierProgram.after]
  | cons e h ih =>
    cases p <;> cases e <;> simp only [List.cons_append, VerifierProgram.after, ih,
      Option.bind_none] <;> split_ifs <;> simp
theorem after_nil {α : Type} (p : VerifierProgram α) : p.after [] = some p := by
  cases p <;> rfl
theorem after_snoc {P p : VerifierProgram Bool} {h : List Ev} (hp : P.after h = some p) (e : Ev) :
    P.after (h ++ [e]) = p.after [e] := by
  rw [after_append, hp, Option.bind_some]
theorem boundary_snoc_read (h : List Ev) (x : E) : Boundary (h ++ [Ev.read x]) := by
  cases h with
  | nil => simp [Boundary]
  | cons a t =>
    unfold Boundary
    simp only [List.cons_append]
    rw [← List.cons_append, List.getLast?_concat]
    trivial
theorem boundary_snoc_commit (h : List Ev) (ht w : ℕ) (word : Word) :
    Boundary (h ++ [Ev.commit ht w word]) := by
  cases h with
  | nil => simp [Boundary]
  | cons a t =>
    unfold Boundary
    simp only [List.cons_append]
    rw [← List.cons_append, List.getLast?_concat]
    trivial
theorem card_E_nnreal : (Fintype.card E : ℝ≥0) = 2 ^ 192 := by
  rw [BF64.card_ext3]; norm_num
end Scheme
end Lvm.FS
end ScopeLvmPotential
section ScopeLvmInvCert
set_option autoImplicit false
open LeanVM.Parameters LeanVM.Protocol.Compile RecursionFast VerifierProgram
open scoped NNReal ENNReal
namespace LeanVM.Protocol.Compile
namespace Spec
variable {P : VerifierProgram Bool} {Post : Bool → List Ev → Prop} {εmax L : ENNReal}
theorem esc_le_inv (S : Spec P (fun h ↦ h = []) Post εmax L 0) :
    ∀ (q : VerifierProgram Bool) {l : List Ev}, P.Reachable l → P.after l = some q →
      esc (S.D []) l q ≤ S.V [] l
  | .ret true, l, hl, ha => by
    simp only [esc]
    split_ifs with hD
    · exact zero_le
    · exact S.retEnd (reach_nil_iff.2 hl) ha hD
  | .ret false, l, _, _ => by simp [esc]
  | .fail, l, _, _ => by simp [esc]
  | .read k, l, hl, ha => by
    simp only [esc]
    split_ifs with hD
    · exact zero_le
    · exact S.moveEnd (reach_nil_iff.2 hl) ha trivial hD
  | .grind b k, l, hl, ha => by
    simp only [esc]
    split_ifs with hD
    · exact zero_le
    · exact S.moveEnd (reach_nil_iff.2 hl) ha trivial hD
  | .commit ht w k, l, hl, ha => by
    simp only [esc]
    split_ifs with hD
    · exact zero_le
    · exact S.moveEnd (reach_nil_iff.2 hl) ha trivial hD
  | .sample k, l, hl, ha => by
    simp only [esc]
    calc (Fintype.card E : ENNReal)⁻¹ * ∑ c : E, esc (S.D []) (l ++ [Ev.sample c]) (k c)
        ≤ (Fintype.card E : ENNReal)⁻¹ * ∑ c : E, S.V [] (l ++ [Ev.sample c]) := by
          gcongr with c
          exact esc_le_inv S (k c) (.sample c hl ha) (by rw [after_snoc _ ha]; simp [after])
      _ ≤ S.V [] l := S.sample (reach_nil_iff.2 hl) ha
  | .query i ps k, l, hl, ha => by
    simp only [esc]
    split
    · rename_i rows hans
      exact (esc_le_inv S (k rows) (.query hl ha hans) (by rw [after_snoc _ ha]; simp [after])).trans
        (S.query (reach_nil_iff.2 hl) ha (by simpa using hans))
    · exact zero_le
theorem inv_group (S : Spec P (fun h ↦ h = []) Post εmax L 0) (hL : L ≤ εmax)
    (hng : ∀ h, P.Reachable h → grindBits h = 0) {h : List Ev} {p : VerifierProgram Bool}
    (hr : P.Reachable h) (hb : Boundary h) (ha : P.after h = some p) (hD : S.D [] h) :
    esc (S.D []) h p ≤ εmax := by
  refine (esc_le_inv S p hr ha).trans ?_
  rcases eq_or_ne h [] with rfl | hne
  · exact (S.start_V [] rfl).trans hL
  · have := S.bound (reach_nil_iff.2 hr) hne ((endsMove_iff_boundary hne).2 hb) hD
    rwa [hng h hr, pow_zero, one_mul] at this
end Spec
end LeanVM.Protocol.Compile
namespace Lvm.FS
end Lvm.FS
end ScopeLvmInvCert
end
