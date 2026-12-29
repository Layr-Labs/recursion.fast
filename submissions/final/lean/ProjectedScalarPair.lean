import ProjectedStageExit
import ProjectedScalarRound

namespace Lvm6.ProjectedRun

/-- The point block contains five tails. For each of the first four tails,
    the following coordinate completes an even-round probe. -/
structure PairData (F : Type) (m : ℕ) where
  pts : Fin (5*m+4) → F
  ae : Fin 4 → Fin 2 → F
  ge : Fin 2 → F
  xe : F
  βe : F
  deltas : Fin 4 → F
  extra : Fin 2 → F
  go : Fin 2 → F
  xo : F
  βo : F

namespace PairData
variable {F G : Type} {m : ℕ}

def map (f : F → G) (r : PairData F m) : PairData G m :=
  ⟨f ∘ r.pts, fun i => f ∘ r.ae i, f ∘ r.ge, f r.xe, f r.βe, f ∘ r.deltas,
    f ∘ r.extra, f ∘ r.go, f r.xo, f r.βo⟩

def tailIndex (i : Fin 5) (j : Fin m) : Fin (5*m+4) :=
  ⟨i.val*(m+1)+j.val,by
    have := Nat.mul_le_mul_right (m+1) (show i.val ≤ 4 by omega)
    omega⟩

def coordIndex (m : ℕ) (i : Fin 4) : Fin (5*m+4) :=
  ⟨i.val*(m+1)+m,by
    have := Nat.mul_le_mul_right (m+1) (show i.val ≤ 3 by omega)
    omega⟩

def oddPoint (v : Fin (5*m+4) → F) (i : Fin 5) (j : Fin m) := v (tailIndex i j)
def coord (v : Fin (5*m+4) → F) (i : Fin 4) := v (coordIndex m i)
def evenPoint (v : Fin (5*m+4) → F) (i : Fin 4) : Fin (m+1) → F :=
  Fin.cons (coord v i) (oddPoint v i.castSucc)

variable [Add F] [Mul F]
def saved (r : PairData F m) (i : Fin 4) := r.ae i 0 + r.xe * r.ae i 1

/-- Four differences recover the first four pairs. The fifth travels in full. -/
def oddAnswer (r : PairData F m) (i : Fin 5) (j : Fin 2) : F :=
  if h : i.val < 4 then
    let k : Fin 4 := ⟨i.val,h⟩
    let low := r.saved k + coord r.pts k * r.deltas k
    if j = 0 then low else low + r.deltas k
  else r.extra j

end PairData
end Lvm6.ProjectedRun

namespace ProjectedMatrix.Puncture
open Finset
variable {F : Type} [Field F] {b m d q n : ℕ}

def diag (b : ℕ) (x : F) (i j : Fin b) := if i=j then x else 0

/-- The row coordinates occupy the low bits of a probe index. -/
def probeBits (i : Fin b) (j : Fin (2^m)) (l : Fin d) :=
  (i.val + b*j.val).testBit l.val

noncomputable def scalarStep (S : State F (b*2) (2^m) n) (t : Fin q → Fin d → F)
    (a : Fin q → Fin 2 → F) (g : Fin 2 → F) (x β : F) : State F b (2^m) n where
  Y := projectRows (diag b x) S.Y
  a i j := S.a (finProdFinEquiv (i,0)) j + x * S.a (finProdFinEquiv (i,1)) j +
    ∑ h, β^(h.val+1) * ProjectedScalar.mleWeight (t h) (probeBits (m:=m) i j)
  σ := ProjectedScalar.stepTarget S.σ a g x β

end ProjectedMatrix.Puncture
