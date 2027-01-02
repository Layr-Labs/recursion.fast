import LvmSpineInstance
import PackedBundle0037
import LvmBusILookup
import LvmFieldCorrect
section ScopeLvmSpineKeccakZero
namespace LeanVM.Protocol
open LeanVM.Parameters LeanVM.Semantics
section
namespace KeccakZero
def eqAt : List E → ℕ → E
  | [], _ => 1
  | a :: acc, w => (if w % 2 = 1 then a else 1 - a) * eqAt acc (w / 2)
def foldHi (δ : ℕ → E) (n : ℕ) (acc : List E) (v : ℕ) : E :=
  ∑ w ∈ Finset.range (2 ^ acc.length), eqAt acc w * δ (v + 2 ^ (n - acc.length) * w)
def ZeroOnHi (δ : ℕ → E) (acc : List E) (n : ℕ) : Prop :=
  ∀ v < 2 ^ (n - acc.length), foldHi δ n acc v = 0
end KeccakZero
open KeccakZero
namespace KeccakRegion
variable {S : Shape} (r : KeccakRegion S)
def delta (c : Column (r.logSteps + 6)) (l : Fin 25) (x : ℕ) : E :=
  if hx : x < 2 ^ r.logSteps then
    ofK (stateLanes (keccakSegment 0 (r.state c 0 ⟨x, hx⟩)) l) - ofK (r.word c (25 + l) ⟨x, hx⟩)
  else 0
def HoldsOn (c : Column (r.logSteps + 6)) (acc : List E) : Prop :=
  ∀ l : Fin 25, ZeroOnHi (r.delta c l) acc r.logSteps
end KeccakRegion
namespace M3Instance
variable (I : M3Instance)
def auxAt (point : List E) (q : Column I.μ) : Prop :=
  ∀ r ∈ I.keccak, r.HoldsOn (I.keccakColumn r q) (point.take (min r.logSteps I.τmax))
end M3Instance
end
end LeanVM.Protocol
end ScopeLvmSpineKeccakZero
section ScopeLvmM3Inst
namespace Lvm.M3
open LeanVM.Parameters LeanVM.Protocol CompPoly CMlPolynomialEval
namespace CPoly
noncomputable def xv (w i : ℕ) : MvPolynomial (Fin w) K :=
  if h : i < w then MvPolynomial.X ⟨i, h⟩ else 0
noncomputable def toMv (w : ℕ) (P : CPoly) : MvPolynomial (Fin w) K :=
  (P.map fun m ↦ MvPolynomial.C (FK.toBF64 m.1) * (m.2.map (xv w)).prod).sum
theorem totalDegree_toMv {w : ℕ} {P : CPoly} {d : ℕ} (h : ∀ m ∈ P, m.2.length ≤ d) :
    (toMv w P).totalDegree ≤ d := by
  unfold toMv
  induction P with
  | nil => simp
  | cons m P ih =>
    simp only [List.map_cons, List.sum_cons]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (ih fun m' hm' ↦ h m'
      (List.mem_cons_of_mem _ hm')))
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (MvPolynomial.totalDegree_list_prod _).trans ?_
    have hle : ∀ x ∈ m.2.map (xv w), x.totalDegree ≤ 1 := by
      intro x hx
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
      unfold xv; split
      · exact (MvPolynomial.totalDegree_X _).le
      · simp
    calc ((m.2.map (xv w)).map MvPolynomial.totalDegree).sum
        ≤ ((m.2.map (xv w)).map fun _ ↦ 1).sum := List.sum_le_sum fun x hx ↦ hle x hx
      _ = m.2.length := by
          rw [List.map_map, show ((fun _ ↦ 1) ∘ xv w) = fun _ ↦ (1 : ℕ) from rfl]; simp
      _ ≤ d := h m (List.mem_cons_self ..)
end CPoly
noncomputable def Key.vec (w : ℕ) (k : Key) (cnt : CPoly) : Vector (MvPolynomial (Fin w) K) 16 :=
  Vector.ofFn fun i ↦
    if i.val = 0 then MvPolynomial.C (FK.toBF64 k.sep)
    else if i.val = 1 then k.addr.toMv w
    else if i.val = 2 then cnt.toMv w
    else (k.val.getD (i.val - 3) []).toMv w
namespace Tab
variable (t : Tab)
noncomputable def readVec (r : Key × ℕ) : Vector (MvPolynomial (Fin t.w) K) 16 :=
  r.1.vec t.w (CPoly.var r.2)
noncomputable def bumpVec (r : Key × ℕ) : Vector (MvPolynomial (Fin t.w) K) 16 :=
  r.1.vec t.w [(FK.x, [r.2])]
noncomputable def seedVec (s : Key × ℕ) : Vector (MvPolynomial (Fin t.w) K) 16 :=
  s.1.vec t.w (CPoly.const 1)
noncomputable def finVec (s : Key × ℕ) : Vector (MvPolynomial (Fin t.w) K) 16 :=
  s.1.vec t.w (CPoly.var s.2)
noncomputable def flushes : List (Side × Vector (MvPolynomial (Fin t.w) K) 16) :=
  t.reads.map (fun r ↦ (Side.pull, t.readVec r)) ++ t.reads.map (fun r ↦ (Side.push, t.bumpVec r)) ++
    t.seeds.map (fun s ↦ (Side.push, t.seedVec s)) ++ t.seeds.map (fun s ↦ (Side.pull, t.finVec s))
end Tab
structure Lay where
  nuMain : ℕ
  nuRec : ℕ
abbrev Lay.μ (L : Lay) : ℕ := L.nuMain + 1
def stackOff (L : Lay) (t : Tab) (i : ℕ) : ℕ :=
  match t.cols[i]? with
  | some (.com rec off) => off + if rec then 2 ^ L.nuMain else 0
  | _ => 0
def selOf (L : Lay) (t : Tab) (hτ : t.τ ≤ L.μ) (i : ℕ) : Fin (2 ^ (L.μ - t.τ)) :=
  if h : 2 ^ t.τ ∣ stackOff L t i ∧ stackOff L t i + 2 ^ t.τ ≤ 2 ^ L.μ then
    ⟨stackOff L t i / 2 ^ t.τ, by
      obtain ⟨⟨k, hk⟩, hle⟩ := h
      have hp : 0 < 2 ^ t.τ := Nat.two_pow_pos _
      rw [hk, Nat.mul_div_cancel_left _ hp]
      have h2 : 2 ^ L.μ = 2 ^ t.τ * 2 ^ (L.μ - t.τ) := by rw [← pow_add, Nat.add_sub_cancel' hτ]
      rw [hk, h2] at hle
      have : 2 ^ t.τ * (k + 1) ≤ 2 ^ t.τ * 2 ^ (L.μ - t.τ) := by rw [mul_add, mul_one]; exact hle
      have := Nat.le_of_mul_le_mul_left this hp
      omega⟩
  else 0
def liftAt {μ τ : ℕ} (h : τ ≤ μ) (sel : Fin (2 ^ (μ - τ))) (z : Vector E τ) : Vector E μ :=
  Vector.cast (Nat.add_sub_cancel' h) (z ++ (boolVec sel : Vector E (μ - τ)))
theorem readWith_liftAt {μ : ℕ} {ι : Type} {κ : ι → ℕ} (h : ∀ c, κ c ≤ μ)
    (sel : (c : ι) → Fin (2 ^ (μ - κ c))) (q : Column μ) (c : ι) :
    (Layout.readWith (fun c ↦ liftAt (h c) (sel c)) q c).values =
      slice (Vector.cast (congrArg (2 ^ ·) (Nat.add_sub_cancel' (h c)).symm) q.values) (sel c) := by
  apply Vector.ext
  intro x hx
  simp only [Layout.readWith, liftAt, Vector.getElem_ofFn, boolVec_append, boolVec_cast,
    slice, Vector.getElem_cast]
  rw [boolIndex_boolVec]
  rfl
theorem read_eval_liftAt {μ : ℕ} {ι : Type} {κ : ι → ℕ} (h : ∀ c, κ c ≤ μ)
    (sel : (c : ι) → Fin (2 ^ (μ - κ c))) (q : Column μ) (c : ι) (z : Vector E (κ c)) :
    eval₂Mle (Layout.readWith (fun c ↦ liftAt (h c) (sel c)) q c).values (algebraMap K E) z =
      eval₂Mle q.values (algebraMap K E) (liftAt (h c) (sel c) z) := by
  rw [readWith_liftAt h sel q c, liftAt]
  have e := Nat.add_sub_cancel' (h c)
  rw [← eval₂Mle_cast (algebraMap K E) e.symm q.values, Vector.cast_cast, Vector.cast_rfl]
  rw [eval₂Mle, eval₂Mle, slice_map, evalMle_append_boolVec]
def layout (L : Lay) (tabs : List Tab) (hτ : ∀ t ∈ tabs, t.τ ≤ L.μ) :
    Layout L.μ (Σ j : Fin tabs.length, Fin (tabs.get j).w) (fun c ↦ (tabs.get c.1).τ) where
  extend c := liftAt (hτ _ (List.get_mem _ _)) (selOf L (tabs.get c.1) (hτ _ (List.get_mem _ _)) c.2)
  read_eval q c z := by
    have h := read_eval_liftAt (ι := Σ j : Fin tabs.length, Fin (tabs.get j).w)
      (κ := fun c ↦ (tabs.get c.1).τ) (fun c ↦ hτ _ (List.get_mem _ c.1))
      (fun c ↦ selOf L (tabs.get c.1) (hτ _ (List.get_mem _ _)) c.2) q c z
    exact h
def fixedColumn (τ : ℕ) (f : ℕ → FK) : Column τ := ⟨Vector.ofFn fun x ↦ FK.toBF64 (f x)⟩
@[reducible] noncomputable def inst (L : Lay) (tabs : List Tab) (hτ : ∀ t ∈ tabs, t.τ ≤ L.μ) : M3Instance where
  ntab := tabs.length
  τ j := (tabs.get j).τ
  width j := (tabs.get j).w
  Stmt := Unit
  constraints j := (tabs.get j).cons.map (CPoly.toMv _)
  flushes j := (tabs.get j).flushes
  d := 2
  constraints_degree j C hC := by
    obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hC
    exact CPoly.totalDegree_toMv ((tabs.get j).deg.1 P hP)
  flushes_degree j f hf k := by
    have hkey : ∀ (key : Key), key.Deg2 → ∀ (cnt : CPoly), cnt.Deg2 →
        ((key.vec (tabs.get j).w cnt).get k).totalDegree ≤ 2 := by
      intro key hk cnt hc
      simp only [Key.vec, Vector.get_ofFn]
      split
      · simp
      split
      · exact CPoly.totalDegree_toMv hk.1
      split
      · exact CPoly.totalDegree_toMv hc
      · rcases Nat.lt_or_ge (k.val - 3) key.val.length with hl | hl
        · rw [List.getD_eq_getElem _ _ hl]
          exact CPoly.totalDegree_toMv (hk.2 _ (List.getElem_mem hl))
        · rw [List.getD_eq_default _ _ hl]; simp [CPoly.toMv]
    have hvar : ∀ i, CPoly.Deg2 (CPoly.var i) := fun i m hm ↦ by
      simp [CPoly.var] at hm; subst hm; simp
    have hgx : ∀ i, CPoly.Deg2 [(FK.x, [i])] := fun i m hm ↦ by
      simp at hm; subst hm; simp
    have hc1 : CPoly.Deg2 (CPoly.const 1) := fun m hm ↦ by
      simp [CPoly.const] at hm; subst hm; simp
    simp only [Tab.flushes, List.mem_append, List.mem_map] at hf
    rcases hf with (((⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩) | ⟨s, hs, rfl⟩) | ⟨s, hs, rfl⟩)
    · exact hkey _ ((tabs.get j).deg.2.1 r hr) _ (hvar _)
    · exact hkey _ ((tabs.get j).deg.2.1 r hr) _ (hgx _)
    · exact hkey _ ((tabs.get j).deg.2.2 s hs) _ hc1
    · exact hkey _ ((tabs.get j).deg.2.2 s hs) _ (hvar _)
  counts j := (tabs.get j).counts
  rows j := 2 ^ (tabs.get j).τ
  rows_le _ := le_rfl
  padRow _ _ := 0
  boundary := []
  μ := L.μ
  layout := layout L tabs hτ
  derived c := ((tabs.get c.1).fixedOf c.2).map fun f _ ↦ fixedColumn _ f
  nLines := 0
  publicLines _ := #v[]
  keccak := none
end Lvm.M3
end ScopeLvmM3Inst
section ScopeLvmSpineSeams
namespace LeanVM.Protocol
open LeanVM.Parameters CompPoly CMlPolynomialEval
section
structure ColumnClaim (I : M3Instance) where
  col : I.ColumnId
  point : Vector E (I.κ col)
  value : E
def ColumnClaim.Holds {I : M3Instance} (q : Column I.μ) (c : ColumnClaim I) : Prop :=
  eval₂Mle (I.column q c.col).values (algebraMap K E) c.point = c.value
namespace M3Instance
variable (I : M3Instance)
abbrev RowPoly (j : Fin I.ntab) : Type :=
  {p : MvPolynomial (Fin (I.width j)) K // p.totalDegree ≤ I.d}
abbrev Form (j : Fin I.ntab) : Type := List (E × I.RowPoly j)
def lowPoint (p : Vector E I.τmax) (j : I.SumcheckTables) : Vector E (I.τ j.1) :=
  Vector.cast (min_eq_left (I.τ_le_τmax j)) (p.take (I.τ j.1))
end M3Instance
structure BusOut (I : M3Instance) where
  point : Vector E I.τmax
  forms : Fin 3 → (j : I.SumcheckTables) → I.Form j.1
  totals : Fin 3 → E
  columns : Vector (ColumnClaim I) I.busClaims
structure TableOut (I : M3Instance) where
  columns : Vector (ColumnClaim I) I.tableClaims
  point : Vector E I.τmax
abbrev theStack {I : M3Instance} (o : ∀ i, TheOracle I i) : Column I.μ := o 0
namespace Seam
variable (I : M3Instance)
end Seam
end
end LeanVM.Protocol
end ScopeLvmSpineSeams
