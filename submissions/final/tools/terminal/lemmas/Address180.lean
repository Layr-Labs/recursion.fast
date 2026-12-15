import Risk180

open RecursionFast Addressed180 Risk180
open scoped NNReal
namespace Wire180
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

variable {A : Type} [Fintype A] [DecidableEq A]

def has (v : Label) (c : Cell) : Prop :=
  match c with
  | none => True
  | some s => v ∈ s

lemma has_ref (c : Cell) (v : Label) : has v (expose c v) := by
  cases c <;> simp [expose,has]

lemma has_ans (c : Cell) (a : Digest) : has (front a) (answer c a) := by
  cases c with
  | none => trivial
  | some s =>
    simp only [answer,Option.bind_some]
    split <;> simp [has]

lemma keepRef (c : Cell) (v u : Label) (h : has v c) : has v (expose c u) := by
  cases c with
  | none => trivial
  | some s => exact Finset.mem_insert_of_mem h

lemma keepAns (c : Cell) (v : Label) (a : Digest) (h : has v c) : has v (answer c a) := by
  cases c with
  | none => trivial
  | some s =>
    simp only [answer,Option.bind_some]
    split
    · trivial
    · exact Finset.mem_insert_of_mem h

omit [Fintype A] in
lemma pushOwn (d : DB A) (j : A × Label) : has j.2 (push d j j.1) := by
  rw [push,Function.update_self]
  exact has_ref _ _

omit [Fintype A] in
lemma pushKeep (d : DB A) (j : A × Label) (i : A) (v : Label) (h : has v (d i)) :
    has v (push d j i) := by
  by_cases eq : i = j.1
  · subst i; rw [push,Function.update_self]; exact keepRef _ _ _ h
  · rwa [push,Function.update_of_ne eq]

omit [Fintype A] in
lemma askKeep (d : DB A) (j i : A) (a : Digest) (v : Label) (h : has v (d i)) :
    has v (ask d j a i) := by
  by_cases eq : i = j
  · subst i; rw [ask,Function.update_self]; exact keepAns _ _ _ h
  · rwa [ask,Function.update_of_ne eq]

def Exposed (r : Route A) (q : ByteArray) (a : Digest) (u : A × Label) : Prop :=
  u = (r.atQ q, front a) ∨ u = r.left q ∨ u = r.right q

def Corrupted (r : Route A) (l : Log) (i : A) : Prop :=
  ∃ p q a m t b s, l = p ++ [(q,a)] ++ m ++ [(t,b)] ++ s ∧
      i = r.atQ t ∧ Exposed r q a (i, front b)

omit [Fintype A] in
lemma snoc (r : Route A) (l : Log) (q : ByteArray) (a : Digest) :
    state r (l ++ [(q,a)]) =
      ask (push (push (state r l) (r.left q)) (r.right q)) (r.atQ q) a := by
  simp [state,List.foldl_append]

omit [Fintype A] in
lemma remembers (r : Route A) (l : Log) (q : ByteArray) (a : Digest) (u : A × Label)
    (h : Exposed r q a u) : has u.2 (state r (l ++ [(q,a)]) u.1) := by
  rw [snoc]
  rcases h with h | h | h <;> subst u
  · simp only [ask,Function.update_self]; exact has_ans _ _
  · exact askKeep _ _ _ _ _ (pushKeep _ _ _ _ (pushOwn _ _))
  · exact askKeep _ _ _ _ _ (pushOwn _ _)

omit [Fintype A] in
lemma persists (r : Route A) (l m : Log) (i : A) (v : Label) (h : has v (state r l i)) :
    has v (state r (l ++ m) i) := by
  induction m using List.reverseRecOn with
  | nil => simpa
  | append_singleton m e ih =>
    obtain ⟨q,a⟩ := e
    rw [← List.append_assoc,snoc]
    exact askKeep _ _ _ _ _ (pushKeep _ _ _ _ (pushKeep _ _ _ _ ih))

omit [Fintype A] in
lemma falls (r : Route A) (l : Log) (t : ByteArray) (b : Digest)
    (h : has (front b) (state r l (r.atQ t))) : state r (l ++ [(t,b)]) (r.atQ t) = none := by
  have hm := pushKeep _ (r.right t) _ _ (pushKeep _ (r.left t) _ _ h)
  rw [snoc,ask,Function.update_self]
  cases he : push (push (state r l) (r.left t)) (r.right t) (r.atQ t) with
  | none => rfl
  | some s =>
    rw [he] at hm
    change front b ∈ s at hm
    simp [answer,hm]

omit [Fintype A] in
lemma pushGone (d : DB A) (i : A) (j : A × Label) (h : d i = none) : push d j i = none := by
  by_cases eq : i = j.1
  · subst i; rw [push,Function.update_self,h]; rfl
  · rwa [push,Function.update_of_ne eq]

omit [Fintype A] in
lemma gone (r : Route A) (l m : Log) (i : A) (h : state r l i = none) :
    state r (l ++ m) i = none := by
  induction m using List.reverseRecOn with
  | nil => simpa
  | append_singleton m e ih =>
    obtain ⟨q,a⟩ := e
    have hr := pushGone _ _ (r.right q) (pushGone _ _ (r.left q) ih)
    rw [← List.append_assoc,snoc,ask]
    by_cases eq : i = r.atQ q
    · subst i; rw [Function.update_self,hr]; rfl
    · rwa [Function.update_of_ne eq]

omit [Fintype A] in
lemma marked (r : Route A) (l : Log) (i : A) (h : Corrupted r l i) : state r l i = none := by
  obtain ⟨p,q,a,m,t,b,s,rfl,rfl,e⟩ := h
  apply gone
  apply falls
  apply persists
  exact remembers r p q a (r.atQ t,front b) e

open Classical in
def damaged (r : Route A) (l : Log) := Finset.univ.filter (Corrupted r l)
open Classical in
lemma fewer (r : Route A) (l : Log) : (damaged r l).card ≤ count (state r l) := by
  classical
  apply Finset.card_le_card
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,Option.isNone_iff_eq_none.mpr
      (marked r l i (Finset.mem_filter.mp hi).2)⟩

-- The 7-byte address is tag 0xb4, tree byte, height byte, LE32 index.
-- Extra high nibble of each 23-byte label is ignored when routing.
abbrev Address := Option (Fin 256 × Fin 256 × Fin (2^32))
def octet (q : ByteArray) (k : Nat) := (q.data[k]?.getD 0).toFin
def idx (q : ByteArray) := (octet q 3).val + 256 * ((octet q 4).val +
      256 * ((octet q 5).val + 256 * (octet q 6).val))
def key (q : ByteArray) (h i : Nat) : Address :=
  some (octet q 1, ⟨h%256, Nat.mod_lt _ (by decide)⟩, ⟨i%2^32,Nat.mod_lt _ (by decide)⟩)
def readLabel (q : ByteArray) (off : Nat) : Label :=
  (fun j => octet q (off + j.val),⟨(octet q (off+22)).val%16, Nat.mod_lt _ (by decide)⟩)
def refAt (q : ByteArray) (j : Nat) : Address × Label :=
  if octet q 0 = 180 ∧ q.size = 53 then
    (key q ((octet q 2).val-1) (2*idx q+j),readLabel q (7+23*j))
  else (none,readLabel q 0)
def wire : Route Address where
  atQ q := if octet q 0 = 180 ∧ (q.size = 53 ∨ q.size = 263 ∨ q.size = 375)
    then key q (octet q 2).val (idx q) else none
  left q := refAt q 0
  right q := refAt q 1

theorem wireBound {X : Type} (p : OProg X) (n : ℕ)
    (h : ∀ H, (p.queries H).length ≤ n) (hn : n ≤ logCap) :
    (prob (fun _ l => 240 ≤ (damaged wire l).card) p [] : ℝ) ≤ (n:ℝ)/2^135 := by
  apply le_trans _ (adaptive wire p n h hn)
  exact_mod_cast (prob_mono (B := fun (_ : X) l => 240 ≤ (damaged wire l).card)
    (B' := bad wire 240) (fun _ l hl => hl.trans (fewer wire l)) p [])
#print axioms Wire180.wireBound
end
end Wire180
