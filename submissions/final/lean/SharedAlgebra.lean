import SharedSpec
namespace SharedAlgebra
section Algebra
variable {F : Type} [Field F]

def mix (r u v : F) := (1-r)*u + r*v

/-- Two families with the same endpoint weights use one round message. -/
theorem merge (r b u v x y : F) :
    mix r (u+b*x) (v+b*y) = mix r u v + b * mix r x y := by
  unfold mix
  grind

/-- At most one batching challenge hides a nonzero pair of discrepancies. -/
theorem one_choice (u v b c : F) (bad : u ≠ 0 ∨ v ≠ 0)
    (e : u+b*v = 0) (f : u+c*v = 0) : b = c := by
  grind

/-- The gate phase can stop before the last four Keccak coordinates. -/
theorem detach (b g k z : F) (h : z = k + b*g) : z - b*g = k := by
  grind

/-- Multiplying the two matrix endpoints by complementary factors
converts an ordinary dot product to an equality-weighted one. -/
theorem wire (a m n x y : F) :
    mix a ((a*m)*x) (((1-a)*n)*y) = (a*(1-a))*(m*x+n*y) := by
  unfold mix
  grind

/-- The transformed matrix uses the old evaluator at one new coordinate. -/
theorem new_point (a s m n : F) (d : F)
    (hd : d = (1-s)*a+s*(1-a)) (hne : d ≠ 0) :
    mix s (a*m) ((1-a)*n) = d * mix (s*(1-a)/d) m n := by
  unfold mix
  have he : s*(1-a)/d*d = s*(1-a) := by grind
  grind

/-- The conversion applies to each coordinate of a tensor product. -/
def scaledSum : List F → (List Bool → F) → F
  | [], g => g []
  | a::r, g => mix a (scaledSum r fun i => a*g (false::i))
                     (scaledSum r fun i => (1-a)*g (true::i))

def total : Nat → (List Bool → F) → F
  | 0, g => g []
  | n+1, g => total n (fun i => g (false::i)) + total n (fun i => g (true::i))

theorem total_scale (n : Nat) (c : F) (g : List Bool → F) :
    total n (fun i => c*g i) = c*total n g := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    simp only [total]
    rw [ih (fun i => g (false::i)), ih (fun i => g (true::i))]
    grind

def scale : List F → F
  | [] => 1
  | a::r => a*(1-a)*scale r

theorem tensor (r : List F) (g : List Bool → F) :
    scaledSum r g = scale r * total r.length g := by
  induction r generalizing g with
  | nil => simp only [scaledSum, scale, List.length_nil, total]; grind
  | cons a r ih =>
    simp only [scaledSum, scale, List.length_cons, total, ih]
    rw [total_scale r.length a (fun i => g (false::i)),
        total_scale r.length (1-a) (fun i => g (true::i))]
    unfold mix
    grind

/-- A nonzero scale retains the original wiring test. -/
theorem preserve (r : List F) (g : List Bool → F) (t : F) (ok : scale r ≠ 0) :
    scaledSum r g = scale r*t ↔ total r.length g = t := by
  rw [tensor]
  grind

/-- The order of the pairs is (old weight, new challenge). -/
def eval : List F → (List Bool → F) → F
  | [], g => g []
  | s::r, g => mix s (eval r fun i => g (false::i)) (eval r fun i => g (true::i))

def factor (p : F × F) := (1-p.2)*p.1+p.2*(1-p.1)
def shift (p : F × F) := p.2*(1-p.1)/factor p

def reweighted : List (F × F) → (List Bool → F) → F
  | [], g => g []
  | p::r, g => mix p.2 (p.1 * reweighted r fun i => g (false::i))
                         ((1-p.1) * reweighted r fun i => g (true::i))

theorem shifted_matrix (r : List (F × F)) (g : List Bool → F)
    (ok : ∀ p ∈ r, factor p ≠ 0) :
    reweighted r g = (r.map factor).prod * eval (r.map shift) g := by
  induction r generalizing g with
  | nil => simp [reweighted, eval]
  | cons p r ih =>
    have hp := ok p (by simp)
    have hr : ∀ q ∈ r, factor q ≠ 0 := fun q h => ok q (by simp [h])
    simp only [reweighted, List.map_cons, List.prod_cons, eval, ih _ hr]
    rw [new_point _ _ _ _ (factor p) rfl hp]
    unfold mix shift
    grind

def quadratic (a b c t : F) := a + t*(b+t*c)
def cubic (a b c d t : F) := a + t*(b+t*(c+t*d))

/-- The last five gate coordinates fit the ordinary degree-four rounds. -/
theorem gate_suffix (a b c u v t : F) :
    (u+v*t)*quadratic a b c t =
    cubic (u*a) (u*b+v*a) (u*c+v*b) (v*c) t := by
  unfold quadratic cubic
  grind

/-- Adding an independent quadratic changes no cubic or quartic coefficient. -/
theorem add_wire (k₀ k₁ k₂ k₃ a b c η t : F) :
    cubic k₀ k₁ k₂ k₃ t + η*quadratic a b c t =
    cubic (k₀+η*a) (k₁+η*b) (k₂+η*c) k₃ t := by
  unfold quadratic cubic
  grind

theorem product_coeffs (a b c d e f t : F) :
    (a+b*t)*(c+d*t)+(e+f*t) = quadratic (a*c+e) (a*d+b*c+f) (b*d) t := by
  unfold quadratic
  grind

/-- The compressed round reconstructs the omitted coefficient in characteristic two. -/
theorem read_weighted (a p u : F) (two : (1:F)+1=0) :
    mix a p (p+u) + a*u = p := by
  unfold mix
  have hh : a*u+a*u=0 := by
    calc
      _ = (1+1)*(a*u) := by grind
      _ = 0 := by rw [two]; grind
  grind

theorem read_plain (p q u : F) (two : (1:F)+1=0) :
    p + (p+q+u) + u = q := by
  have dbl (a : F) : a+a=0 := by
    calc
      _ = (1+1)*a := by grind
      _ = 0 := by rw [two]; grind
  have := dbl p
  have := dbl u
  grind

end Algebra
end SharedAlgebra
