import Std
/-!
A conditional size bound. The shape and label schedule describe the
three heaps in the final submission at ac56026f. No verifier is modified.
-/
namespace YukonRecord
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

inductive Tree where
  | leaf
  | node (width : Nat) (left right : Tree)

/-- A cut opens k distinct leaves and needs s authentication bits.
A repeated draw opens the same leaf. -/
inductive Opened : Tree → Nat → Nat → Prop
  | leaf : Opened .leaf 1 0
  | left {l r w k s} : Opened l k s → Opened (.node w l r) k (s+w)
  | right {l r w k s} : Opened r k s → Opened (.node w l r) k (s+w)
  | both {l r w k s j u} : Opened l k s → Opened r j u → Opened (.node w l r) (k+j) (s+u)

/-- Subtract p bits per opened leaf. The best adjusted score
is the maximum over opening the left, right, or both children. -/
def adjusted (p : Nat) : Tree → Int
  | .leaf => -(p : Int)
  | .node w l r =>
    let a := adjusted p l
    let b := adjusted p r
    max (max (a+w) (b+w)) (a+b)

theorem majorant {t k s} (p : Nat) (tr : Opened t k s) :
    (s : Int) ≤ adjusted p t + (↑(p*k) : Int) := by
  induction tr with
  | leaf => simp [adjusted]; omega
  | left _ ih => rw [adjusted]; omega
  | right _ ih => rw [adjusted]; omega
  | both _ _ ih ij => rw [adjusted, Nat.mul_add]; omega

def width (i r : Nat) :=
  let w := if i=0 then
    if r ≤ 3 then 4 else if r ≤ 13 then r+1 else if r ≤ 15 then 3*r-26 else 31
    else if i=1 then
    if r ≤ 1 then 5 else if r ≤ 9 then r+4 else if r ≤ 12 then 2*r-5 else 31
    else if r ≤ 6 then r+7 else if r ≤ 9 then 2*r+1 else 31
  if w < 23 then 225+w else 8*w

/-- At depth h-1 exactly the first n-2^(h-1) nodes have two leaves. -/
def heap (i : Nat) : Nat → Nat → Tree
  | 0, _ => .leaf
  | 1, n => if n ≤ 1 then .leaf else .node (width i 0) .leaf .leaf
  | h+2, n =>
    let a := min (2^(h+1)) (n-2^h)
    .node (width i (h+1)) (heap i (h+1) a) (heap i (h+1) (n-a))

/-- The arithmetic recurrence only evaluates an equal pair once. -/
def join (w : Nat) (a b : Int) : Int := max (max (a+w) (b+w)) (a+b)
def score (i p : Nat) : Nat → Nat → Int
  | 0, _ => -(p : Int)
  | 1, n => if n ≤ 1 then -(p : Int) else join (width i 0) (-(p : Int)) (-(p : Int))
  | h+2, n =>
    let a := min (2^(h+1)) (n-2^h)
    let x := score i p (h+1) a
    join (width i (h+1)) x (if a = n-a then x else score i p (h+1) (n-a))

theorem heapScore (i p : Nat) : ∀ h n, adjusted p (heap i h n) = score i p h n
  | 0, _ => by rw [heap, adjusted, score]
  | 1, n => by
    rw [heap, score]
    split <;> simp only [adjusted, join]
  | h+2, n => by
    rw [heap, adjusted, score]
    rw [heapScore i p (h+1) _, heapScore i p (h+1) _]
    split
    · next eq => simp only [← eq, join]
    · rfl

def t0 := heap 0 24 13631488
def t1 := heap 1 23 4980736
def t2 := heap 2 22 3407872

theorem prices :
    adjusted 4261 t0 + 4261*16 = 74434 ∧
    adjusted 4072 t1 + 4072*12 = 53522 ∧
    adjusted 4107 t2 + 4107*9 = 40235 := by
  unfold t0 t1 t2
  rw [heapScore,heapScore,heapScore]
  decide +kernel

theorem paths {i j k a b c : Nat} (x : Opened t0 i a) (y : Opened t1 j b)
    (z : Opened t2 k c) (hi : i ≤ 16) (hj : j ≤ 12) (hk : k ≤ 9) :
    a ≤ 74434 ∧ b ≤ 53522 ∧ c ≤ 40235 ∧
    (a+b+c+7)/8 ≤ 21024 ∧ (a+7)/8 + (b+7)/8 + (c+7)/8 ≤ 21026 := by
  have ha := majorant 4261 x
  have hb := majorant 4072 y
  have hc := majorant 4107 z
  have hp := prices
  omega

theorem shared_bound {i j k a b c : Nat} (x : Opened t0 i a)
    (y : Opened t1 j b) (z : Opened t2 k c)
    (hi : i ≤ 16) (hj : j ≤ 12) (hk : k ≤ 9) :
    4864 + 13264 + (a+b+c+7)/8 ≤ 39152 ∧
    4864 + 13264 + (a+7)/8 + (b+7)/8 + (c+7)/8 < 39160 := by
  have := paths x y z hi hj hk
  omega
end YukonRecord
