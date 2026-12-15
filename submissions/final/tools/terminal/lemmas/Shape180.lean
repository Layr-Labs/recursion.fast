import Frontier180

/- Relate the first post-cut answer argument to a complete binary path,
   with one addressed node per height. -/
open RecursionFast Addressed180 Wire180 Width180 Late180 Frontier180
open scoped NNReal
namespace Shape180
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000

def addr (t : Fin 256) (h i : ℕ) : Address :=
  some (t,⟨h%256,Nat.mod_lt _ (by decide)⟩,⟨i%2^32,Nat.mod_lt _ (by decide)⟩)
def turn (p h : ℕ) : Bool := decide (p / 2^h % 2 = 1)
def leg (t : Fin 256) (p h : ℕ) : Move :=
  (addr t (h+1) (p / 2^(h+1)),turn p h)
def path (t : Fin 256) (p H h : ℕ) : List Move :=
  (List.range (H-h)).reverse.map (fun j => leg t p (h+j))

def located (t : Fin 256) (p h : ℕ) (e : E) : Prop :=
  octet e.1 1 = t ∧ (octet e.1 2).val = h ∧ idx e.1 = p / 2^h ∧
  wire.atQ e.1 = addr t h (p / 2^h) ∧
  (h ≠ 0 → octet e.1 0 = 180 ∧ e.1.size = 53)

lemma path_eq (r e : E) (t : Fin 256) (p h : ℕ) (hl : located t p h e) :
    route r.1 e.1 = path t p (octet r.1 2).val h := by
  obtain ⟨ht,hh,hi,_⟩ := hl
  simp only [route,path,leg,turn,key,addr,ht,hh,hi,Nat.div_div_eq_div_mul,
    ← pow_add,Nat.add_assoc]

lemma path_step {H h : ℕ} (hH : h+1 ≤ H) (t : Fin 256) (p : ℕ) :
    path t p H h = path t p H (h+1) ++ [leg t p h] := by
  unfold path
  rw [show H-h = H-(h+1)+1 by omega,List.range_succ_eq_map,List.reverse_cons,
    List.map_append,← List.map_reverse,List.map_map]
  simp only [List.map_cons,List.map_nil, Nat.add_zero]
  congr 1
  apply List.map_congr_left
  intro j _
  dsimp
  congr 1
  omega

lemma inside {t : Fin 256} {h p k : ℕ} {e : E}
    (hp : p < 2^32) (hl : located t p h e) (hk : h ≤ k) :
    p ∈ lost t k {wire.atQ e.1} := by
  have h8 : h < 256 := by rw [← hl.2.1]; exact (octet e.1 2).isLt
  have h32 := lt_of_le_of_lt (Nat.div_le_self p (2^h)) hp
  rw [hl.2.2.2.1]
  refine Finset.mem_biUnion.mpr ⟨_,Finset.mem_singleton_self _,?_⟩
  simp only [addr,Nat.mod_eq_of_lt h8,Nat.mod_eq_of_lt h32,
    hk, and_self,↓reduceIte]
  unfold span
  refine Finset.mem_image.mpr ⟨p%2^h,Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)),
    ?_⟩
  rw [Nat.mul_comm, Nat.div_add_mod]

/-- All node hashes along a path, from height h down to the leaf p.
    Each next label is computed from the preceding answer's query. -/
def opens (t : Fin 256) (p : ℕ) (v : Label) : ℕ → Log → Prop
  | _, [] => False
  | 0, e :: es => located t p 0 e ∧ front e.2 = v ∧ es = []
  | h+1, e :: es => located t p (h+1) e ∧ front e.2 = v ∧
      opens t p (child (turn p h) e) h es

theorem consistent (r : E) {t : Fin 256} {p h : ℕ} {v : Label} {xs : Log}
    (hh : h ≤ (octet r.1 2).val) (ho : opens t p v h xs) :
    chain r v (path t p (octet r.1 2).val h) xs ∧
    ∀ e ∈ xs, ∃ j, located t p j e := by
  induction h generalizing xs v with
  | zero =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨hl,hx,rfl⟩ := ho
      exact ⟨⟨path_eq r _ _ _ _ hl,hx,false,trivial⟩,
        fun e he => ⟨0,by rwa [List.mem_singleton.mp he]⟩⟩
  | succ h ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨hl,hx,ht⟩ := ho
      obtain ⟨hc,he⟩ := ih (by omega) ht
      refine ⟨⟨path_eq r _ _ _ _ hl,hx,turn p h,?_⟩,?_⟩
      · rw [path_step hh,leg,← hl.2.2.2.1] at hc
        exact hc
      · intro e hm
        rcases List.mem_cons.mp hm with rfl | hmem
        · exact ⟨h+1,hl⟩
        · exact he e hmem

/-- A full addressed branch for leaf p after the cut. The root is the
    exact indexed answer and every query above height k is in pre. -/
def extended (pre post : Log) (r : E) (t : Fin 256) (k p : ℕ) : Prop :=
  p < 2^32 ∧ ∃ xs : Log, (r::xs) ⊆ pre ++ post ∧
    opens t p (front r.2) (octet r.1 2).val (r::xs) ∧ (¬ (r::xs) ⊆ pre) ∧
    ∀ e ∈ r::xs, e ∈ post → (octet e.1 2).val ≤ k

lemma promote {pre post : Log} {r : E} {t : Fin 256} {k p : ℕ}
    (h : extended pre post r t k p) : newLeaves pre post r t k p := by
  obtain ⟨hp,xs,hm,ho,hnew,hk⟩ := h
  obtain ⟨hc,hl⟩ := consistent r le_rfl ho
  have hempty : path t p (octet r.1 2).val (octet r.1 2).val = [] := by simp [path]
  rw [hempty] at hc
  refine ⟨r :: xs,hm,hc,hnew,?_⟩
  intro e he he'
  obtain ⟨j,hj⟩ := hl e he
  exact inside hp hj (hj.2.1 ▸ hk e he he')

def excess (l : Log) : Prop :=
  ∃ (pre post : Log) (i : ℕ) (r : E) (t : Fin 256) (k : ℕ) (s : Finset ℕ),
    l = pre ++ post ∧ i < logCap ∧ pre[i]? = some r ∧
    (∀ p ∈ s, extended pre post r t k p) ∧ 2^k < s.card

theorem bound {X : Type} (p : OProg X) (n : ℕ)
    (h : ∀ H, (p.queries H).length ≤ n) (hn : n ≤ logCap) :
    (prob (fun _ l => excess l) p [] : ℝ) ≤ (n:ℝ)/2^141 := by
  apply le_trans _ (Frontier180.bound p n h hn)
  apply NNReal.coe_le_coe.mpr
  apply prob_mono
  rintro _ l ⟨pre,post,i,r,t,k,s,h1,h2,h3,h4,h5⟩
  exact ⟨pre,post,i,r,t,k,s,h1,h2,h3,fun a ha => promote (h4 a ha),h5⟩

#print axioms consistent
#print axioms bound
end
end Shape180
