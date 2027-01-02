import LvmSchedule
section ScopeLvmFieldE
namespace Lvm
structure FE where
  c₀ : FK
  c₁ : FK
  c₂ : FK
  deriving DecidableEq, Inhabited, Hashable
namespace FE
instance : Zero FE := ⟨⟨0, 0, 0⟩⟩
instance : One FE := ⟨⟨1, 0, 0⟩⟩
@[inline] def ofK (c : FK) : FE := ⟨c, 0, 0⟩
@[inline] def add (x y : FE) : FE := ⟨x.c₀ + y.c₀, x.c₁ + y.c₁, x.c₂ + y.c₂⟩
instance : Add FE := ⟨add⟩
instance : Sub FE := ⟨add⟩
instance : Neg FE := ⟨fun x => x⟩
def mul (x y : FE) : FE :=
  let m0 := x.c₀ * y.c₀
  let m1 := x.c₁ * y.c₁
  let m2 := x.c₂ * y.c₂
  let m01 := (x.c₀ + x.c₁) * (y.c₀ + y.c₁)
  let m02 := (x.c₀ + x.c₂) * (y.c₀ + y.c₂)
  let m12 := (x.c₁ + x.c₂) * (y.c₁ + y.c₂)
  ⟨m0 + m12 + m1 + m2, m01 + m0 + m12, m02 + m0 + m1⟩
instance : Mul FE := ⟨mul⟩
@[inline] def smulBase (c : FK) (x : FE) : FE := ⟨c * x.c₀, c * x.c₁, c * x.c₂⟩
def sq (x : FE) : FE :=
  let s2 := FK.sq x.c₂
  ⟨FK.sq x.c₀, s2, FK.sq x.c₁ + s2⟩
@[inline] def adj (x : FE) : FE :=
  let s1 := FK.sq x.c₁
  let s2 := FK.sq x.c₂
  ⟨FK.sq x.c₀ + s1 + s2 + x.c₁ * x.c₂, x.c₀ * x.c₁ + s2, s1 + x.c₀ * x.c₂ + s2⟩
@[inline] def normOf (x : FE) (w : FE) : FK := x.c₀ * w.c₀ + x.c₂ * w.c₁ + x.c₁ * w.c₂
def inv (x : FE) : FE :=
  let w := adj x
  smulBase (normOf x w)⁻¹ w
instance : Inv FE := ⟨inv⟩
def powGo : Nat → FE → Nat → FE → FE
  | 0, _, _, acc => acc
  | k + 1, b, e, acc =>
    if e = 0 then acc else powGo k (sq b) (e / 2) (if e % 2 = 1 then acc * b else acc)
instance : Pow FE Nat := ⟨fun a n => powGo n a n 1⟩
def y : FE := ⟨0, 1, 0⟩
end FE
end Lvm
end ScopeLvmFieldE
section ScopeLvmFieldE2Fast
namespace Lvm
structure FE2 where
  re : FK
  im : FK
  deriving DecidableEq, Inhabited
namespace FE2
instance : Zero FE2 := ⟨⟨0, 0⟩⟩
instance : One FE2 := ⟨⟨1, 0⟩⟩
@[inline] def add (a b : FE2) : FE2 := ⟨a.re + b.re, a.im + b.im⟩
instance : Add FE2 := ⟨add⟩
instance : Sub FE2 := ⟨add⟩
instance : Neg FE2 := ⟨fun a => a⟩
@[inline] def mul (a b : FE2) : FE2 :=
  let p0 := a.re * b.re
  let p1 := a.im * b.im
  let m := (a.re + a.im) * (b.re + b.im)
  ⟨p0 + p1, m + p0 + p1 + FK.x * p1⟩
instance : Mul FE2 := ⟨mul⟩
@[inline] def mulK (a : FE2) (k : FK) : FE2 := ⟨a.re * k, a.im * k⟩
@[inline] def ofK (k : FK) : FE2 := ⟨k, 0⟩
@[inline] def sq (a : FE2) : FE2 :=
  let s0 := FK.sq a.re
  let s1 := FK.sq a.im
  ⟨s0 + s1, FK.x * s1⟩
def inv (a : FE2) : FE2 :=
  let n := (a.re * a.re + FK.x * a.re * a.im + a.im * a.im)⁻¹
  ⟨(a.re + FK.x * a.im) * n, a.im * n⟩
instance : Inv FE2 := ⟨inv⟩
def powGo : Nat → FE2 → Nat → FE2 → FE2
  | 0, _, _, acc => acc
  | k + 1, b, e, acc =>
    if e = 0 then acc else powGo k (sq b) (e / 2) (if e % 2 = 1 then acc * b else acc)
instance : Pow FE2 Nat := ⟨fun a n => powGo n a n 1⟩
end FE2
end Lvm
end ScopeLvmFieldE2Fast
section ScopeLvmM3Tab
namespace Lvm.M3
abbrev CPoly := List (FK × List Nat)
namespace CPoly
def var (i : Nat) : CPoly := [(1, [i])]
def const (c : FK) : CPoly := [(c, [])]
def Deg2 (P : CPoly) : Prop := ∀ m ∈ P, m.2.length ≤ 2
end CPoly
structure Key where
  sep : FK
  addr : CPoly
  val : List CPoly
def Key.Deg2 (k : Key) : Prop := k.addr.Deg2 ∧ ∀ P ∈ k.val, P.Deg2
inductive ColSrc where
  | com (rec : Bool) (off : Nat)
  | fix (f : Nat → FK) (ev : List FE → FE)
structure Tab where
  τ : Nat
  cols : List ColSrc
  cons : List CPoly
  reads : List (Key × Nat)
  seeds : List (Key × Nat)
  deg : (∀ C ∈ cons, C.Deg2) ∧ (∀ r ∈ reads, r.1.Deg2) ∧ ∀ s ∈ seeds, s.1.Deg2
namespace Tab
variable (t : Tab)
abbrev w : Nat := t.cols.length
def counts : List (Fin t.w) :=
  t.reads.filterMap fun r ↦ if h : r.2 < t.w then some ⟨r.2, h⟩ else none
def fixedOf (i : Nat) : Option (Nat → FK) :=
  match t.cols[i]? with
  | some (.fix f _) => some f
  | _ => none
end Tab
end Lvm.M3
end ScopeLvmM3Tab
section ScopeLvmE2QField
namespace Lvm
namespace FE2
def coord (v : FE2) (h : Bool) : FK := if h then v.im else v.re
theorem add_def (a b : FE2) : a + b = ⟨a.re + b.re, a.im + b.im⟩ := rfl
@[simp] theorem coord_false (v : FE2) : v.coord false = v.re := rfl
@[simp] theorem coord_true (v : FE2) : v.coord true = v.im := rfl
theorem ext_coord {a b : FE2} (h0 : a.coord false = b.coord false) (h1 : a.coord true = b.coord true) :
    a = b := by
  cases a; cases b; simp only [coord_false, coord_true] at h0 h1; subst h0; subst h1; rfl
end FE2
end Lvm
end ScopeLvmE2QField
