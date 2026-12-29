import LvmWhirSpec
import LvmMcaUd
-- New for lvm (WP-7): the commitment-level doom of a unique-decoding root (lvm's `C_rec`) and the facts the
-- extractor (WP-13) and the certificate (WP-14) consume (BLUEPRINT §6.2 "Correctness", §7.2): not doomed after the
-- commitment and after the final residual `f`, the unique close codeword's message folds to `f`, and off the
-- luck event its agreement set is the one `E` computes. Built on WP-6's `LvmUdMany` (`foldAll`,
-- `agreeSet_foldAll_eq`) and `LvmRS` (`card_iList_le_one`), and leanVM's candidate bridge (`LvmWhirCandidates`).
/-
  LeanVM.Protocol.Whir.Sound (lvm: the extractor's doom facts)
  The doom of a committed level-0 word in the unique-decoding regime, the final residual's doom,
  and the extraction facts: under neither, the word's unique candidate satisfies the relation,
  its blocks fold to the residual, and the agreement set of the folded word with the residual's
  encoding is the word's agreement set with the candidate's encoding (off the luck event).
-/


section
-- WP-6 (UD). New: the fold by `ℓ` challenges at once, as `ℓ` one-coordinate folds (leanVM's row
-- convention: `Whir/Sound/Code.lean` `consRows`, `foldN`, bit `0` first), and its counts by
-- induction on `ℓ` from the per-round counts of `LvmMcaUd`.
/-!
# Mutual correlated agreement for `ℓ` challenges (unique decoding)
For an interleaved word `O` with rows `Fin ℓ → Bool` (row `u` is the word `f_u`) and challenges
`α : Fin ℓ → F`, `foldAll α O` folds bit `0` at `α 0`, then bit `1` at `α 1`, and so on
(leanVM's `foldsN` on `rowsOf`, first challenge on the low bit). `foldAll_eq_sum`: it is the
eq-weighted sum `Σ_u eq(α, u) f_u`, `eq(α, u) = Π_i (u_i ? α_i : 1 − α_i)`.
Given a per-round fold-list count `M` (`∀ ρ O, |foldBad C A O| ≤ |ρ| · M`, which
`CodeFacts.card_foldBad_le` provides, `M = mcaUd n k A` in the unique-decoding range):
* `card_foldAllBad_le`: the `α ∈ F^ℓ` with `Λ(foldAll α O) ≠ foldAll α '' Λ(O)` are at most a
  `(2^ℓ − 1) · M / |F|` fraction;
* **`nonempty_iList_of_card_close`** (mutual correlated agreement): if more than that fraction of
  the `α` make `Σ_u eq(α, u) f_u` close to the code at threshold `A`, then all rows `f_u` agree
  with codewords on one common set of at least `A` coordinates;
* `card_foldAllLuck_le`: the `α` for which a column on which `O` and `U` differ agrees after the
  fold are at most an `ℓ · n / |F|` fraction (Schwartz–Zippel for multilinear columns, the
  extractor's luck); `agreeSet_foldAll_eq` off that event.
WHIR's soundness analysis does not use these: its fold challenges are separate rounds
(`LvmMcaUd`). They are the statement over `α ∈ F^ℓ` for the extractor and for comparison.
-/
namespace LeanVM.Protocol.Whir.Ud
open Finset
variable {F:Type*} [Field F] {ι M:Type*}
/-- The rows of a word on `m + 1` bits, split on the low bit (leanVM `consRows`). -/
def splitLow {m:ℕ} (Q:(Fin (m + 1)→Bool)→ι→M):Bool × (Fin m→Bool)→ι→M :=
  fun r ↦ Q (Fin.cons r.1 r.2)
/-- Rejoin split rows (leanVM `unconsRows`). -/
def joinLow {m:ℕ} (Q:Bool × (Fin m→Bool)→ι→M):(Fin (m + 1)→Bool)→ι→M :=
  fun u ↦ Q (u 0,Fin.tail u)
section Reindex
variable [Fintype F] [Fintype ι] {ρ ρ':Type*} [Fintype ρ] [Fintype ρ']
theorem comp_mem_iList (C:Submodule F (ι→F)) {A:ℕ} {O U:ρ→ι→F} (f:ρ'→ρ)
    (hU:U∈iList C A O):(fun r ↦ U (f r))∈iList C A (fun r ↦ O (f r)):=by
  rw [mem_iList] at hU ⊢
  obtain ⟨hcw,S,hS,hag⟩:=hU
  exact ⟨fun r ↦ hcw (f r),S,hS,fun r x hx ↦ hag (f r) x hx⟩
omit [Field F] [Fintype F] in
theorem agreeSet_splitLow [DecidableEq F] {m:ℕ} (O U:(Fin (m + 1)→Bool)→ι→F) :
    agreeSet (splitLow O) (splitLow U)=agreeSet O U:=by
  ext x
  simp only [mem_agreeSet,splitLow]
  constructor
  · intro h u
    simpa [Fin.cons_self_tail] using h (u 0,Fin.tail u)
  · intro h r
    exact h _
end Reindex
def foldAll:{m:ℕ}→(Fin m→F)→((Fin m→Bool)→ι→F)→(Fin 0→Bool)→ι→F
  | 0,_,O => O
  | _ + 1,α,O => foldAll (Fin.tail α) (fold (α 0) (splitLow O))
theorem foldAll_zero (α:Fin 0→F) (O:(Fin 0→Bool)→ι→F):foldAll α O=O:=rfl
theorem foldAll_succ {m:ℕ} (α:Fin (m + 1)→F) (O:(Fin (m + 1)→Bool)→ι→F) :
    foldAll α O=foldAll (Fin.tail α) (fold (α 0) (splitLow O)):=rfl
theorem foldAll_cons {m:ℕ} (s:F) (α:Fin m→F) (O:(Fin (m + 1)→Bool)→ι→F) :
    foldAll (Fin.cons s α:Fin (m + 1)→F) O=foldAll α (fold s (splitLow O)):=by
  rw [foldAll_succ,Fin.tail_cons,Fin.cons_zero]
omit [Field F] in
theorem consEquiv_apply' {α:Type*} {m:ℕ} (p:α × (Fin m→α)) :
    (Fin.consEquiv fun _:Fin (m + 1) ↦ α) p=Fin.cons p.1 p.2:=rfl
def eqW {m:ℕ} (α:Fin m→F) (u:Fin m→Bool):F :=
  ∏ i,if u i then α i else 1 - α i
theorem foldAll_eq_sum : ∀ {m:ℕ} (α:Fin m→F) (O:(Fin m→Bool)→ι→F)
    (v:Fin 0→Bool) (x:ι),foldAll α O v x = ∑ u,eqW α u * O u x
  | 0,α,O,v,x => by
    rw [foldAll_zero,Fintype.sum_unique]
    simp only [eqW,Finset.univ_eq_empty,Finset.prod_empty,one_mul]
    exact congrArg (O · x) (Subsingleton.elim _ _)
  | m + 1,α,O,v,x => by
    rw [foldAll_succ,foldAll_eq_sum,← (Fin.consEquiv fun _ ↦ Bool).sum_comp,
      Fintype.sum_prod_type,Fintype.sum_bool,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [fold,splitLow,eqW,consEquiv_apply',Fin.prod_univ_succ,Fin.cons_zero,
      Fin.cons_succ,Fin.tail,ite_true,Bool.false_eq_true,ite_false]
    ring
section Counts
variable [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι]
omit [Fintype F] [DecidableEq ι] in
theorem agreeSet_subset_foldAll : ∀ {m:ℕ} (α:Fin m→F) (O U:(Fin m→Bool)→ι→F),
    agreeSet O U ⊆ agreeSet (foldAll α O) (foldAll α U)
  | 0,_,_,_ => subset_rfl
  | m + 1,α,O,U => by
    rw [foldAll_succ,foldAll_succ,← agreeSet_splitLow]
    exact (agreeSet_subset_agreeSet_fold _ _ _).trans (agreeSet_subset_foldAll _ _ _)
omit [Fintype F] [DecidableEq ι] in
theorem agreeSet_foldAll_eq {m:ℕ} {α:Fin m→F} {O U:(Fin m→Bool)→ι→F}
    (h:agreeSet (foldAll α O) (foldAll α U) ⊆ agreeSet O U) :
    agreeSet (foldAll α O) (foldAll α U)=agreeSet O U :=
  Finset.Subset.antisymm h (agreeSet_subset_foldAll α O U)
end Counts
end LeanVM.Protocol.Whir.Ud
end
namespace LeanVM.Protocol.Whir.Sound
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir LeanVM.Protocol.EndToEnd LeanVM.Protocol.Whir.Ud Finset
section
theorem foldAll_enc {m κ R:ℕ} (α:Fin m→E) (g:(Fin m→Bool)→(Fin κ→Bool)→E) :
    foldAll α (fun u ↦ enc κ R (g u))=fun _ ↦ enc κ R (∑ u,eqW α u • g u):=by
  funext v x
  rw [foldAll_eq_sum,map_sum,Finset.sum_apply]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [map_smul,Pi.smul_apply,smul_eq_mul]
theorem rowsOf_foldsN_eq_foldAll {ι:Type*} :
    ∀ (m:ℕ) (l:List E),l.length=m → ∀ (O:ℕ→ι→E),
      rowsOf 0 (foldsN l O)=foldAll (fun i:Fin m ↦ l.getD i 0) (rowsOf m O)
  | 0,l,hl,O => by
    obtain rfl:l=[]:=List.eq_nil_of_length_eq_zero hl
    rfl
  | m + 1,l,hl,O => by
    obtain ⟨s,l',rfl⟩ : ∃ s l',l=s :: l':=by
      cases l with
      | nil => simp at hl
      | cons s l' => exact ⟨s,l',rfl⟩
    have hl':l'.length=m:=by simpa using hl
    have h1:foldsN (s :: l') O=foldsN l' (foldN s O):=rfl
    rw [h1,rowsOf_foldsN_eq_foldAll m l' hl' (foldN s O),rowsOf_foldN,foldAll_succ]
    rfl
def laneRows (μ R:ℕ) (W:Word):(Fin laneBits→Bool)→Fin (2 ^ (μ - laneBits + R))→E :=
  fun u ↦ laneWord μ R W (bitsEquiv laneBits u)
noncomputable def encRows (μ R:ℕ) (q:Column μ) :
    (Fin laneBits→Bool)→Fin (2 ^ (μ - laneBits + R))→E :=
  fun u ↦ enc (μ - laneBits) R (blockOf q (bitsEquiv laneBits u))
noncomputable def foldMsg {μ:ℕ} (α:Fin laneBits→E) (q:Column μ) :
    (Fin (μ - laneBits)→Bool)→E :=
  ∑ u,eqW α u • blockOf q (bitsEquiv laneBits u)
def FoldAllLuck {ι:Type*} [Fintype ι] {m:ℕ} (α:Fin m→E)
    (O U:(Fin m→Bool)→ι→E):Prop :=
  ¬ agreeSet (foldAll α O) (foldAll α U) ⊆ agreeSet O U
theorem foldAllLuck_cons {ι:Type*} [Fintype ι] {m:ℕ} (s:E) (α:Fin m→E)
    (O U:(Fin (m + 1)→Bool)→ι→E)
    (h:FoldAllLuck (Fin.cons s α:Fin (m + 1)→E) O U) :
    ¬ agreeSet (fold s (splitLow O)) (fold s (splitLow U)) ⊆
        agreeSet (splitLow O) (splitLow U) ∨
      FoldAllLuck α (fold s (splitLow O)) (fold s (splitLow U)):=by
  simp only [FoldAllLuck] at h ⊢
  by_contra hgood
  push Not at hgood
  apply h
  rw [foldAll_cons,foldAll_cons,← agreeSet_splitLow]
  exact hgood.2.trans hgood.1
theorem encRows_eq {μ R:ℕ} (q:Column μ) :
    encRows μ R q=fun u ↦ encStack μ R q (bitsEquiv laneBits u):=rfl
theorem foldAll_encRows {μ R:ℕ} (α:Fin laneBits→E) (q:Column μ) :
    foldAll α (encRows μ R q)=fun _ ↦ enc (μ - laneBits) R (foldMsg α q) :=
  foldAll_enc α _
theorem not_finViol_of_not_resC {μ ℓ₀:ℕ} {w:List E→E} {i:ℕ} {P:LevelCode} {ℓ pre:ℕ}
    {r:WhirStateT × List E} {res:List E} {cs:List (ℕ × ℕ × Word)}
    (hbook:res.length=2 ^ (μ - r.1.folds.length)∧FinBook μ i P ℓ pre r cs)
    (h : ¬ ResC μ ℓ₀ w i P ℓ pre r res cs) :
    ¬ FinViol P (foldedW i P r cs) (runW w ℓ₀ r.1) r.1.target (resMsg res) :=
  fun hv ↦ h ⟨hbook,hv⟩
end
end LeanVM.Protocol.Whir.Sound
