/-
  The linear step of the physical-stack reduction. No dependencies beyond Init.
  W and P are lists enumerating the logical and physical indices. No nodup or
  completeness assumption is needed for the transpose statement.
-/
import Init
set_option autoImplicit false
namespace R13

structure Ops (E : Type) where
  zero : E
  add : E → E → E
  mul : E → E → E
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  swap : ∀ a b c d, add (add a b) (add c d) = add (add a c) (add b d)
  mul_zero : ∀ a, mul a zero = zero
  zero_mul : ∀ a, mul zero a = zero
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  add_mul : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)

variable {E I J : Type} (o : Ops E)

def total (l : List I) (f : I → E) : E :=
  l.foldr (fun i s => o.add (f i) s) o.zero

theorem total_zero (l : List I) : total o l (fun _ => o.zero) = o.zero := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change o.add o.zero (total o l _) = _
    rw [o.zero_add, ih]

theorem total_add (l : List I) (f g : I → E) :
    total o l (fun i => o.add (f i) (g i)) = o.add (total o l f) (total o l g) := by
  induction l with
  | nil => exact (o.zero_add _).symm
  | cons i l ih =>
    change o.add (o.add (f i) (g i)) (total o l _) =
      o.add (o.add (f i) (total o l f)) (o.add (g i) (total o l g))
    rw [ih, o.swap]

theorem commute (W : List I) (P : List J) (f : I → J → E) :
    total o W (fun i => total o P (f i)) =
    total o P (fun j => total o W (fun i => f i j)) := by
  induction W with
  | nil => exact (total_zero o P).symm
  | cons i l ih =>
    change o.add (total o P (f i)) (total o l _) =
      total o P (fun j => o.add (f i j) (total o l (fun k => f k j)))
    rw [ih, total_add]

theorem distribute_left (l : List I) (a : E) (f : I → E) :
    o.mul a (total o l f) = total o l (fun i => o.mul a (f i)) := by
  induction l with
  | nil => exact o.mul_zero a
  | cons i l ih =>
    change o.mul a (o.add (f i) (total o l f)) = o.add (o.mul a (f i)) (total o l _)
    rw [o.mul_add, ih]

theorem distribute_right (l : List I) (a : E) (f : I → E) :
    o.mul (total o l f) a = total o l (fun i => o.mul (f i) a) := by
  induction l with
  | nil => exact o.zero_mul a
  | cons i l ih =>
    change o.mul (o.add (f i) (total o l f)) a = o.add (o.mul (f i) a) (total o l _)
    rw [o.add_mul, ih]

def dot (l : List I) (w p : I → E) : E := total o l (fun i => o.mul (w i) (p i))
def decode (P : List J) (D : I → J → E) (p : J → E) (i : I) := dot o P (D i) p
def pull (W : List I) (D : I → J → E) (w : I → E) (j : J) :=
  dot o W w (fun i => D i j)

theorem adjoint (W : List I) (P : List J) (D : I → J → E) (w : I → E) (p : J → E) :
    dot o W w (decode o P D p) = dot o P (pull o W D w) p := by
  unfold decode pull dot
  simp only [distribute_left, distribute_right, o.assoc]
  exact commute o W P (fun i j => o.mul (w i) (o.mul (D i j) (p j)))

-- b includes physical OOD, the physical tree ring and the twelve wiring/root terms.
-- w is the logical linear combination, with its original batch powers retained.
theorem mixed (W : List I) (P : List J) (D : I → J → E)
    (w : I → E) (b p : J → E) :
    dot o P (fun j => o.add (b j) (pull o W D w j)) p =
    o.add (dot o P b p) (dot o W w (decode o P D p)) := by
  rw [adjoint]
  unfold dot
  simp only [o.add_mul, total_add]

end R13
#print axioms R13.adjoint
#print axioms R13.mixed
