import FocusRetro
namespace Lvm6.FocusWire.Frozen
noncomputable section
open RecursionFast Weighted.Tree HashBits Finset Classical Lvm Lvm.FS
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

-- A3b BipartiteMerkle, with the Focus thresholds and continuation counts.
def continuation (t : ℕ) (L : Log) : ℕ → ByteArray → Prop
  | 0, _ => False
  | 1, q => ∃ e ∈ L, powOK6T (Focus.queryT.getD t 0) e.2 = true ∧ q = toQ e.2.toList
  | m + 2, q => ∃ e ∈ L, continuation t L (m + 1) e.1 ∧ q = toQ e.2.toList

def follows (t : ℕ) (L : Log) (q : ByteArray) : Prop :=
  ∃ m, 1 ≤ m ∧ m ≤ CostBasis.mchgDrawKq t ∧ continuation t L m q

def draws (v : Address) (L : Log) : Finset ℕ :=
  (range L.length).filter fun k =>
    match L[k]? with
    | none => False
    | some (q,a) => Bip.drawHitsNode v.tree v.depth v.index a ∧
        (powOK6T (Focus.queryT.getD v.tree 0) a = true ∨ follows v.tree (L.take k) q)

-- A label at a prior draw may depend on the log only up to that draw.
abbrev Label := Log → Address → ℕ
def exposed (label : Label) (v : Address) (L : Log) :=
  (draws v L).image fun k => label (L.take (k+1)) v

def active (v : Address) (L : Log) (q : ByteArray) : Prop :=
  relevant q = true ∧ v.tree < 3 ∧ 0 < v.depth ∧ v.depth ≤ Focus.height v.tree ∧
  bits v.tree v.depth < 224 ∧ (draws v L).card ≤ Focus.mchgLMax v.tree v.depth

def struck (label : Label) (L : Log) (q : ByteArray) (a : Digest) : Prop :=
  let v := (project (q,default)).address
  active v L q ∧ keep (bits v.tree v.depth) (digestWord a) ∈ exposed label v L

def retro (label : Label) (L : Log) : Prop :=
  ∃ C D q a, L = C ++ (q,a) :: D ∧ struck label C q a

theorem fresh {label : Label} {L : Log} {q : ByteArray} {a : Digest}
    (ok : ¬ retro label L) (h : retro label (L ++ [(q,a)])) : struck label L q a := by
  obtain ⟨C,D,p,b,he,hs⟩ := h
  cases D using List.reverseRecOn with
  | nil =>
    have h := List.append_inj_left he (by have := congrArg List.length he; simp at this; omega)
    subst C
    simp at he
    obtain ⟨rfl,rfl⟩ := he
    exact hs
  | append_singleton D e =>
    rw [← List.cons_append,← List.append_assoc] at he
    have h := List.append_inj_left he (by have := congrArg List.length he; simp at this ⊢; omega)
    exact (ok ⟨C,D,p,b,h,hs⟩).elim

theorem covered_retro (label : Label) : Covered (retro label) := by
  intro L q _ ok _
  let v := (project (q,default)).address
  by_cases h : active v L q
  · obtain ⟨hr,ht,hd,hh,hl,cap⟩ := h
    refine .inr ⟨v.tree,v.depth-1,exposed label v L,hr,rfl,by change v.depth = _; omega,
      ht,by omega,?_,?_,?_⟩
    · rwa [Nat.sub_add_cancel hd]
    · rw [Nat.sub_add_cancel hd]
      exact card_image_le.trans cap
    · intro a ha
      rw [Nat.sub_add_cancel hd]
      exact (fresh ok ha).2
  · exact .inl fun a ha => h (fresh ok ha).1

theorem draw_security (label : Label) (ask : Log → Option ByteArray) (m : ℕ)
    (budget : m ≤ 2^96) :
    rowRisk (breach (retro label)) ask m [] ≤ m*(2045/2^139) := by
  apply adaptive_security (covered_retro label) _ ask m budget
  simp [retro]
#print axioms draw_security
end
end Lvm6.FocusWire.Frozen
