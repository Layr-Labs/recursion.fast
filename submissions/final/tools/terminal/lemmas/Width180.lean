import Pair180
import Address180

/- Follow every matching preimage at once. At each height remove just
   those entries used to expand that frontier. A repeated prefix can
   add a single new alternative, and cannot be charged at two heights. -/
open RecursionFast Addressed180 Risk180 Wire180 Excess180
open scoped NNReal
noncomputable section
namespace Width180
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
abbrev E := ByteArray × Digest

lemma len (l : Log) (p : E → Bool) :
    (l.filter p).length + (l.filter (fun e => !p e)).length = l.length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases hx : p x <;> simp [hx] <;> omega

lemma lbl {l : Log} {v : Label} : v ∈ labels l ↔ ∃ e ∈ l, front e.2 = v := by
  simp only [labels,List.mem_toFinset,List.mem_map]

lemma budget (l : Log) (p : E → Bool) :
    repeats (l.filter p) + repeats (l.filter (fun e => !p e)) ≤ repeats l := by
  have h : labels l ⊆ labels (l.filter p) ∪ labels (l.filter (fun e => !p e)) := by
    intro v hv
    obtain ⟨e,he,rfl⟩ := lbl.mp hv
    apply Finset.mem_union.mpr
    cases hp : p e with
    | true => exact Or.inl (lbl.mpr ⟨e,List.mem_filter.mpr ⟨he,hp⟩,rfl⟩)
    | false => exact Or.inr (lbl.mpr ⟨e,List.mem_filter.mpr ⟨he,by simp [hp]⟩,rfl⟩)
  have hc := (Finset.card_le_card h).trans (Finset.card_union_le _ _)
  have hm := len l p
  have decomp (s : Log) : s.length = repeats s + (labels s).card :=
    (Nat.sub_add_cancel (size s)).symm
  rw [decomp (l.filter p),decomp (l.filter (fun e => !p e)),decomp l] at hm
  linarith only [hm,hc]

abbrev Move := Address × Bool
def select (s : Finset Label) (a : Address) (e : E) : Bool :=
  decide (wire.atQ e.1 = a ∧ front e.2 ∈ s)
def child (b : Bool) (e : E) : Label := if b then (wire.right e.1).2 else (wire.left e.1).2

def reach (l : Log) (s : Finset Label) : List Move → Finset Label
  | [] => s
  | (a,b) :: ms =>
    let p := select s a
    let next := ((l.filter p).map (child b)).toFinset
    reach (l.filter (fun e => !p e)) next ms

theorem width (l : Log) (s : Finset Label) (path : List Move) :
    (reach l s path).card ≤ s.card + repeats l := by
  induction path generalizing l s with
  | nil => simp [reach]
  | cons m ms ih =>
    obtain ⟨a,b⟩ := m
    let p := select s a
    let nxt := ((l.filter p).map (child b)).toFinset
    have h1 : nxt.card ≤ (l.filter p).length := by
      simpa only [nxt,List.length_map] using List.toFinset_card_le ((l.filter p).map (child b))
    have h2 : labels (l.filter p) ⊆ s := by
      intro v hv
      obtain ⟨e,he,rfl⟩ := lbl.mp hv
      exact (of_decide_eq_true (List.mem_filter.mp he).2 : wire.atQ e.1 = a ∧ front e.2 ∈ s).2
    have h3 := Finset.card_le_card h2
    have h4 := budget l p
    apply (ih (l.filter (fun e => !p e)) nxt).trans
    unfold repeats at *
    omega

def follows (l : Log) (v : Label) : List Move → Label → Prop
  | [], z => v = z
  | (a,b)::ms,z => ∃ e ∈ l, wire.atQ e.1 = a ∧ front e.2 = v ∧ follows l (child b e) ms z

theorem allPaths (l j : Log) (s : Finset Label) (v z : Label) (path : List Move)
    (hd : (path.map Prod.fst).Nodup)
    (hj : ∀ e ∈ l, wire.atQ e.1 ∈ path.map Prod.fst → e ∈ j)
    (hv : v ∈ s) (h : follows l v path z) : z ∈ reach j s path := by
  induction path generalizing v s j with
  | nil => rw [← (show v = z from h)]; exact hv
  | cons m ms ih =>
    obtain ⟨a,b⟩ := m
    rw [List.map_cons, List.nodup_cons] at hd
    obtain ⟨e,he,ha,hv',ht⟩ := h
    let p := select s a
    have he' := hj e he (by rw [ha,List.map_cons];exact List.mem_cons_self)
    have hp : p e = true := by simp [p,select,ha,hv',hv]
    apply ih (j.filter (fun e => !p e)) ((j.filter p).map (child b)).toFinset (child b e) hd.2 _ _ ht
    · intro x hx hm
      have ne : wire.atQ x.1 ≠ a := by
        intro heq
        rw [heq] at hm
        exact hd.1 hm
      exact List.mem_filter.mpr ⟨hj x hx (by rw [List.map_cons];exact List.mem_cons_of_mem _ hm),
        by simp [p,select,ne]⟩
    · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨he',hp⟩,rfl⟩)

-- One deterministic route for each queried address, from the height of the
-- indexed root. A changing route is allowed at each fresh draw.
def route (r q : ByteArray) : List Move :=
  let h := (octet q 2).val
  ((List.range ((octet r 2).val - h)).reverse.map fun i =>
     (key q (h + i + 1) (idx q / 2^(i+1)), decide (idx q / 2^i % 2 = 1)))

def active (i : ℕ) (l : Log) (q : ByteArray) : Finset Label :=
  match l[i]? with
  | none => ∅
  | some e => reach l {front e.2} (route e.1 q)
def capped (i : ℕ) : Pair180.Plan := fun l q =>
  if repeats l < 8192 then active i l q else ∅

lemma bounded (i : ℕ) (l : Log) (q : ByteArray) : (capped i l q).card ≤ 8192 := by
  unfold capped active
  split
  · split
    · simp
    · rename_i e _
      apply (width l {front e.2} (route e.1 q)).trans
      rw [Finset.card_singleton]
      omega
  · simp

def overflow {X : Type} (x : X) (l : Log) := Excess180.bad x l ∨ Pair180.many capped x l

theorem adaptive {X : Type} (p : OProg X) (n : ℕ)
    (h : ∀ H, (p.queries H).length ≤ n) (hn : n ≤ logCap) :
    (prob overflow p [] : ℝ) ≤ (n:ℝ)/2^141 := by
  have h1 := Excess180.adaptive p n h hn
  have h2 := Pair180.adaptive capped bounded p n h hn
  have ho : (prob overflow p [] : ℝ) ≤ ((prob Excess180.bad p [] + prob (Pair180.many capped) p [] : ℝ≥0) : ℝ) := by
    exact_mod_cast prob_or_le Excess180.bad (Pair180.many capped) p []
  rw [NNReal.coe_add] at ho
  apply (ho.trans (add_le_add h1 h2)).trans
  norm_num
  linarith only [Nat.cast_nonneg (α:=ℝ) n]

#print axioms allPaths
#print axioms adaptive
end Width180
