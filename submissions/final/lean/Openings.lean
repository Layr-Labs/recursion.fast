import Tree
/-!
Binding outside the leaves charged by the weighted potential.
For a fixed root and a common path of addresses, two log-backed openings
agree on the entire final leaf entry unless some hit covered the leaf.
The inherited full-root and 224-bit binding condition is an explicit premise.
-/
namespace Weighted.Tree
noncomputable section
open HashBits Finset
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096
variable {ws : Table} {i x : ℕ} {l : List Entry}

def eligible (ws : Table) (v : Address) : Prop :=
  1 ≤ v.depth ∧ v.depth ≤ height ws v.tree ∧
  v.index < 2^v.depth ∧ 1 ≤ width ws v ∧ width ws v < 224

lemma affected_cons (e : Entry) :
    affected ws i l ⊆ affected ws i (e::l) := by
  unfold affected
  rw [charged]
  cases action ws e.address l with
  | none => exact fun _ h => h
  | some u =>
    change _ ⊆ leaves (localRecords i (update u (charged ws l) e.answer))
    unfold update
    split
    · by_cases hi : u.move.tree = i
      · have h : localRecords i (u.move :: charged ws l) =
            u.move.record :: localRecords i (charged ws l) := by simp [localRecords,hi]
        rw [h]
        exact subset_union_right
      · simp [localRecords,hi]
    · exact fun _ h => h

lemma charged_hit (e : Entry) (hv : eligible ws e.address)
    (hit : keep (width ws e.address) e.answer ∈ targets e.address (width ws e.address) l) :
    descendants e.address (height ws e.address.tree) ⊆ affected ws e.address.tree (e::l) := by
  unfold eligible at hv
  rw [affected, charged, action, dite_eq_left hv]
  dsimp only [update]
  split
  · simp only [localRecords,List.filter_cons,beq_self_eq_true,↓reduceIte,List.map_cons]
    exact subset_union_left
  · contradiction

lemma older (e f : Entry) (hv : eligible ws e.address)
    (hf : f ∈ l) (ha : f.address = e.address)
    (he : keep (width ws e.address) e.answer = keep (width ws e.address) f.answer) :
    descendants e.address (height ws e.address.tree) ⊆ affected ws e.address.tree (e::l) := by
  apply charged_hit e hv
  exact (membership hv.1 _ _ _).mpr ⟨f,hf,Or.inl ⟨ha, he.symm⟩⟩

theorem collision (e f : Entry) (hv : eligible ws e.address)
    (ha : f.address = e.address)
    (he : keep (width ws e.address) e.answer = keep (width ws e.address) f.answer)
    (ne : e ≠ f) (h1 : e ∈ l) (h2 : f ∈ l) :
    descendants e.address (height ws e.address.tree) ⊆ affected ws e.address.tree l := by
  induction l with
  | nil => simp at h1
  | cons u l ih =>
    rcases List.mem_cons.mp h1 with rfl | ht1
    · exact older e f hv (List.mem_cons.mp h2 |>.resolve_left (Ne.symm ne)) ha he
    rcases List.mem_cons.mp h2 with rfl | ht2
    · rw [← ha] at hv he ⊢
      exact older f e hv ht1 ha.symm he.symm
    exact (ih ht1 ht2).trans (affected_cons u)

-- A trace query at a parent that exposes a child tag also suffices.
theorem parent_hit (e f : Entry) (hv : eligible ws e.address)
    (hf : f ∈ l) (ha : f.address = parent e.address)
    (he : keep (width ws e.address) e.answer =
      keep (width ws e.address) (childLabel e.address f)) :
    descendants e.address (height ws e.address.tree) ⊆ affected ws e.address.tree (e::l) := by
  apply charged_hit e hv
  exact (membership hv.1 _ _ _).mpr ⟨f,hf,Or.inr ⟨ha, he.symm⟩⟩

def label (ws : Table) (v : Address) (e : Entry) : ℕ :=
  if v.depth = 0 then e.answer.val else keep (width ws v) e.answer

def topBinding (ws : Table) (l : List Entry) : Prop :=
  ∀ v : Address, v.depth = 0 ∨ 224 ≤ width ws v →
    ∀ e ∈ l, ∀ f ∈ l, e.address = v → f.address = v →
      label ws v e = label ws v f → e = f

structure Path (ws : Table) (i x : ℕ) where
  addr : ℕ → Address
  tree : ∀ d ≤ height ws i, (addr d).tree = i
  depth : ∀ d ≤ height ws i, (addr d).depth = d
  idx : ∀ d ≤ height ws i, (addr d).index < 2^d
  below : ∀ d ≤ height ws i, x ∈ descendants (addr d) (height ws i)
  pos : ∀ d < height ws i, 1 ≤ width ws (addr (d+1))
  up : ∀ d < height ws i, parent (addr (d+1)) = addr d

structure Opening (p : Path ws i x) (l : List Entry) (root : Word) where
  entries : ℕ → Entry
  logged : ∀ d ≤ height ws i, entries d ∈ l
  atNode : ∀ d ≤ height ws i, (entries d).address = p.addr d
  committed : (entries 0).answer = root
  link : ∀ d < height ws i,
    label ws (p.addr (d+1)) (entries (d+1)) =
      keep (width ws (p.addr (d+1))) (childLabel (p.addr (d+1)) (entries d))

theorem binding (top : topBinding ws l) (p : Path ws i x) (root : Word)
    (a b : Opening p l root) (clean : x ∉ affected ws i l) :
    ∀ d ≤ height ws i, a.entries d = b.entries d := by
  intro d hd
  induction d with
  | zero =>
    apply top _ (.inl (p.depth 0 hd)) _ (a.logged 0 hd) _ (b.logged 0 hd)
      (a.atNode 0 hd) (b.atNode 0 hd)
    simp [label,p.depth 0 hd,a.committed,b.committed]
  | succ d ih =>
    have heq : label ws (p.addr (d+1)) (a.entries (d+1)) =
        label ws (p.addr (d+1)) (b.entries (d+1)) := by
      rw [a.link d hd,b.link d hd,ih (by omega)]
    by_cases hb : 224 ≤ width ws (p.addr (d+1))
    · exact top _ (.inr hb) _ (a.logged _ hd) _ (b.logged _ hd)
        (a.atNode _ hd) (b.atNode _ hd) heq
    have hv : eligible ws (a.entries (d+1)).address := by
      rw [eligible,a.atNode _ hd,p.tree _ hd,p.depth _ hd]
      exact ⟨by omega,hd,p.idx _ hd,p.pos _ hd,by omega⟩
    have ha := (b.atNode _ hd).trans (a.atNode _ hd).symm
    simp only [label,p.depth _ hd,Nat.add_one_ne_zero,↓reduceIte] at heq
    rw [← a.atNode _ hd] at heq
    by_contra hne
    have hbad := collision _ _ hv ha heq hne (a.logged _ hd) (b.logged _ hd)
    rw [a.atNode _ hd,p.tree _ hd] at hbad
    exact clean (hbad (p.below _ hd))

def conflicts (ws : Table) (i : ℕ) (l : List Entry) (x : ℕ) : Prop :=
  ∃ (p : Path ws i x) (root : Word) (a b : Opening p l root),
    (a.entries (height ws i)).body ≠ (b.entries (height ws i)).body

theorem conflict_subset (top : topBinding ws l) (xs : Finset ℕ)
    (h : ∀ x ∈ xs, conflicts ws i l x) : xs ⊆ affected ws i l := by
  intro x hx
  obtain ⟨p,r,a,b,hne⟩ := h x hx
  by_contra clean
  exact hne (congrArg Entry.body (binding top p r a b clean _ le_rfl))

open Lvm6.Focus in
theorem focus_conflicts (l : List Entry) (i : ℕ) (hi : i < 3)
    (size : l.length ≤ 2^96) (safe : risk mchgBitsList l < 1)
    (top : topBinding mchgBitsList l)
    (xs : Finset ℕ) (h : ∀ x ∈ xs, conflicts mchgBitsList i l x) :
    xs.card ≤ deltaA i :=
  (card_le_card (conflict_subset top xs h)).trans (focus_bound l i hi size safe)

open Lvm6.Dense in
theorem dense_conflicts (l : List Entry) (i : ℕ) (hi : i < 3)
    (size : l.length ≤ 2^96) (safe : risk mchgBitsList l < 1)
    (top : topBinding mchgBitsList l)
    (xs : Finset ℕ) (h : ∀ x ∈ xs, conflicts mchgBitsList i l x) :
    xs.card ≤ deltaA i :=
  (card_le_card (conflict_subset top xs h)).trans (dense_bound l i hi size safe)
#print axioms parent_hit
#print axioms binding
#print axioms dense_conflicts
#print axioms focus_conflicts
end
end Weighted.Tree
