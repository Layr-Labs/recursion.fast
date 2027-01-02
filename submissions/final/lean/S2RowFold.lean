import PackedBundle0315
import S2Layer

/-! ## S2RowFold: 2-layer (`Fin 2`, `5` fold rounds, `32` E2 lanes = `64` K-words) XIR row-fold & Horner check.
Reuses `Lvm6.Balanced.RowFold.{pair, pair_good, pair_cost, pair_sem, evaluateAt, at_static, at_sem, horner_sum,
compareBoth, compare_sem}` directly without touching any 3-layer `ShortLayer*` modules.
Row registers occupy `120..183` (64 contiguous words inside `[95, 186)`, 100% preserved by `Keep`). -/
namespace Packed674.S2.RowFold2L
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.X Lvm6.CompactB LeanVM.Parameters
open Lvm6.Balanced.RowFold (pair pair_good pair_cost pair_sem factor Good
  evaluateAt at_static at_sem horner horner_sum coeffBase compareBoth compare_sem)
open Lvm6 Lvm6.Balanced
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 10000

def degree2L : Fin 2 → Nat | 0 => Layer2L.first.degree | 1 => Layer2L.last.degree
def rounds2L (_ : Fin 2) : Nat := 5
def terms2L (l : Fin 2) : Nat := degree2L l + 1
def quota2L (l : Fin 2) : Nat := degree2L l + 2 * rounds2L l + 1
def width2L (_ : Fin 2) : Nat := 64

theorem quota2L_bound (l : Fin 2) : quota2L l ≤ 65554 ∧ terms2L l + 2 * rounds2L l = quota2L l := by
  fin_cases l <;> decide

/-- Five fold challenges per layer (4 words each = 20 words, stride 24 words per layer). -/
def challenge2L (l : Fin 2) (j : Nat) : Nat := 2^33 + 2^20 + 64 + 24 * l.val + 4 * j

theorem challenge2L_bounds (l : Fin 2) {k : Nat} (hk : k < rounds2L l) :
    regs ≤ challenge2L l k ∧ challenge2L l k + 3 < 2^64 ∧
    Rows.positions + 65554 ≤ challenge2L l k ∧ challenge2L l k + 3 < XB.mem6B := by
  fin_cases l
  all_goals
    unfold challenge2L regs Rows.positions Rows.coords Rows.countAddr XB.mem6B rounds2L at *
    omega

/-- 32 E2 lanes = 64 K-words stored in registers `120..183` (strictly inside `Keep`: `95 <= r < 186`). -/
def rowRegBase : Nat := 120

def source2L (j b : Nat) : Option Nat :=
  if j < 32 then some (2 * j + b) else none

def fetch2L (d : Nat) : Option Nat → Prim
  | none => .const d 0
  | some i => .op .or d (rowRegBase + i) (rowRegBase + i)

def access2L (f : Nat → Word) : Option Nat → Word
  | none => 0
  | some i => f i

def leaf2L (j d : Nat) : XIR :=
  .blk [fetch2L d (source2L j 0), fetch2L (d + 1) (source2L j 1)]

def lane2L (f : Nat → Word) (j : Nat) : E2 :=
  ⟨wK (access2L f (source2L j 0)), wK (access2L f (source2L j 1))⟩

theorem fetch2L_dst (d : Nat) (i : Option Nat) : (fetch2L d i).dst = d := by cases i <;> rfl

theorem leaf2L_good (j d : Nat) (hd : 16 ≤ d) (hb : d + 1 < 32) : Good d (leaf2L j d) := by
  refine ⟨?_, by simp [leaf2L, NoLoopT], by simp [leaf2L, hasOut], ?_⟩
  · simp [leaf2L, WF, fetch2L_dst]; omega
  · intro i hi; unfold Lvm6.Balanced.RowFold.Keep at hi; simp [leaf2L, Writes, fetch2L_dst]; omega

theorem source2L_bound (j b i : Nat) (hb : b ≤ 1) (h : source2L j b = some i) : i < 64 := by
  unfold source2L at h
  split_ifs at * ; simp_all ; omega

def Input2L (l : Fin 2) (f : Nat → Word) (c : Nat → E2) (M : Mem) : Prop :=
  (∀ i < 64, rd M (rowRegBase + i) = f i) ∧
  ∀ k < rounds2L l, factor M (challenge2L l k) = c k

theorem leaf2L_sem (j d : Nat) (hd : 16 ≤ d) (hb : d + 1 < 32)
    (I : Array Word) (s : St) (hs : Inv s.M) (f : Nat → Word)
    (hf : ∀ i < 64, rd s.M (rowRegBase + i) = f i) :
    rdE2 (semXIR I (leaf2L j d) s).M d = lane2L f j ∧
    ∀ i, regs ≤ i → rd (semXIR I (leaf2L j d) s).M i = rd s.M i := by
  constructor
  · have h0 := source2L_bound j 0
    have h1 := source2L_bound j 1
    unfold Lvm6.X.rdE2 Lvm.X.rdK
    rw [leaf2L, kc_blk_rd (by simp [fetch2L_dst]; omega) I s hs.1, lane2L]
    cases h : source2L j 0 <;> cases g : source2L j 1
    all_goals simp [fetch2L, access2L, kcEval, kcStep, upd, XOp.eval,
      show ∀ i, rowRegBase + i ≠ d by intro i; unfold rowRegBase; omega]
    all_goals first
      | rw [hf _ (h0 _ (by decide) h), hf _ (h1 _ (by decide) g)]
      | rw [hf _ (h0 _ (by decide) h)]
      | rw [hf _ (h1 _ (by decide) g)]
    simp
  · exact hframe I _ s (by simp [leaf2L, Lo, fetch2L_dst, regs]; omega)

def tree2L (l : Fin 2) : Nat → Nat → Nat → XIR
  | 0, j, d => leaf2L j d
  | k + 1, j, d => .seq (tree2L l k (2 * j) d)
      (.seq (tree2L l k (2 * j + 1) (d + 2)) (pair (challenge2L l k) d))

def value2L (f c : Nat → E2) : Nat → Nat → E2
  | 0, j => f j
  | k + 1, j => value2L f c k (2 * j + 1) + c k * value2L f c k (2 * j)

theorem tree2L_good (l : Fin 2) (k j d : Nat) (hd : 16 ≤ d) (hb : d + 2 * k + 1 < 32) :
    Good d (tree2L l k j d) := by
  induction k generalizing j d with
  | zero => exact leaf2L_good j d hd (by omega)
  | succ k ih =>
    obtain ⟨aw, an, ao, ak⟩ := ih (2 * j) d hd (by omega)
    obtain ⟨bw, bn, bo, bk⟩ := ih (2 * j + 1) (d + 2) (by omega) (by omega)
    obtain ⟨cw, cn, co, ck⟩ := pair_good (challenge2L l k) d hd (by omega)
    refine ⟨⟨aw, bw, cw⟩, ⟨an, bn, cn⟩, by simp [tree2L, hasOut, ao, bo, co], fun i hi => ?_⟩
    rw [tree2L, Writes, Writes]
    exact not_or.mpr ⟨ak i hi, not_or.mpr ⟨bk i (by unfold Lvm6.Balanced.RowFold.Keep at *; omega), ck i hi⟩⟩

theorem tree2L_cost (l : Fin 2) (k j d t : Nat) :
    sizeIR (tree2L l k j d) + 137 = 140 * 2 ^ k ∧ cost (tree2L l k j d) t + 137 = 140 * 2 ^ k := by
  induction k generalizing j d with
  | zero => simp [tree2L, leaf2L, sizeIR, cost, blkSteps]
  | succ k ih =>
    obtain ⟨a, b⟩ := ih (2 * j) d
    obtain ⟨e, g⟩ := ih (2 * j + 1) (d + 2)
    obtain ⟨u, v⟩ := pair_cost (challenge2L l k) d t
    simp only [tree2L, sizeIR, cost, pow_succ]; omega

theorem input2L_keep {l : Fin 2} {f : Nat → Word} {c : Nat → E2} {d : Nat} {a : XIR}
    (I : Array Word) (s : St) (hs : Inv s.M) (h : Input2L l f c s.M) (hg : Good d a)
    (hf : ∀ i, regs ≤ i → rd (semXIR I a s).M i = rd s.M i) :
    Input2L l f c (semXIR I a s).M := by
  have keep (i : Nat) (hi : 95 ≤ i) (hr : i < regs) :=
    frame I a s hg.1 hs i hr (hg.2.2.2 i ⟨by omega, Or.inr (Or.inr hi)⟩)
  constructor
  · intro i hi
    exact (keep _ (by unfold rowRegBase; omega) (by unfold rowRegBase regs; omega)).trans (h.1 i hi)
  · intro k hk
    have ha := (challenge2L_bounds l hk).1
    rw [← h.2 k hk]
    unfold factor Lvm6.X.rdE2 Lvm.X.rdK
    rw [hf _ ha, hf _ (by omega), hf _ (by omega), hf _ (by omega), keep 186 (by decide) (by decide)]

theorem tree2L_sem (l : Fin 2) (f : Nat → Word) (c : Nat → E2) (I : Array Word)
    (k j d : Nat) (hd : 16 ≤ d) (hb : d + 2 * k + 1 < 32) (hk : k ≤ rounds2L l)
    (s : St) (hs : Inv s.M) (h : Input2L l f c s.M) :
    let v := semXIR I (tree2L l k j d) s
    rdE2 v.M d = value2L (lane2L f) c k j ∧ ∀ i, regs ≤ i → rd v.M i = rd s.M i := by
  induction k generalizing j d s with
  | zero => exact leaf2L_sem j d hd (by omega) I s hs f h.1
  | succ k ih =>
    let u := semXIR I (tree2L l k (2 * j) d) s
    let v := semXIR I (tree2L l k (2 * j + 1) (d + 2)) u
    have ha := tree2L_good l k (2 * j) d hd (by omega)
    have hb' := tree2L_good l k (2 * j + 1) (d + 2) (by omega) (by omega)
    have hu : Inv u.M := inv_sem I ha.1 hs
    have hv : Inv v.M := inv_sem I hb'.1 hu
    obtain ⟨he, hf⟩ := ih (2 * j) d hd (by omega) (by omega) s hs h
    have hi : Input2L l f c u.M := input2L_keep I s hs h ha hf
    obtain ⟨ho, hg⟩ := ih (2 * j + 1) (d + 2) (by omega) (by omega) (by omega) u hu hi
    have hj : Input2L l f c v.M := input2L_keep I u hu hi hb' hg
    have hk' : k < rounds2L l := by omega
    obtain ⟨hp, hp', _⟩ := challenge2L_bounds l hk'
    obtain ⟨hr, ht⟩ := pair_sem _ d hd (by omega) hp hp' I v hv
    have keep (i : Nat) (hi' : d ≤ i) (hl : i ≤ d + 1) : rd v.M i = rd u.M i :=
      frame I _ u hb'.1 hu i (by unfold regs; omega) (hb'.2.2.2 i ⟨by omega, Or.inl (by omega)⟩)
    have low : rdE2 v.M d = rdE2 u.M d :=
      rdE2_of_frame (keep d le_rfl (by omega)) (keep (d + 1) (by omega) le_rfl)
    change rdE2 u.M d = _ at he
    change rdE2 v.M (d + 2) = _ at ho
    refine ⟨hr.trans ?_, fun i hi' => (ht i hi').trans ((hg i hi').trans (hf i hi'))⟩
    rw [ho, hj.2 k hk', low, he, value2L]

theorem value2L_shift (f c : Nat → E2) (k j : Nat) :
    value2L f c (k + 1) j = value2L (fun i => f (2 * i + 1) + c 0 * f (2 * i)) (fun t => c (t + 1)) k j := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih => rw [value2L, ih, ih]; rfl

/-- 5-round fold program for 32-lane `S2` rows (`16 + 2*5 + 1 = 27 < 32`, `sizeIR = 4,343`). -/
def program2L (l : Fin 2) : XIR := tree2L l (rounds2L l) 0 16

theorem program2L_good (l : Fin 2) : Good 16 (program2L l) :=
  tree2L_good _ _ _ _ (by decide) (by fin_cases l <;> decide)

theorem program2L_cost (l : Fin 2) (t : Nat) :
    sizeIR (program2L l) = 4343 ∧ cost (program2L l) t = 4343 := by
  have h := tree2L_cost l (rounds2L l) 0 16 t
  have hr : rounds2L l = 5 := rfl
  rw [hr] at h
  unfold program2L; rw [hr]; omega

def evaluate2L (l : Fin 2) : XIR := evaluateAt coeffBase (terms2L l)

theorem eval2L_static (l : Fin 2) : Rows.SafeTest (evaluate2L l) ∧ sizeIR (evaluate2L l) = 60 ∧
    (∀ t, cost (evaluate2L l) t = 16 + 44 * terms2L l) ∧
    ∀ i, 9 ≤ i → (i < 32 ∨ 38 < i) → ¬ Writes (evaluate2L l) i := by
  have hb : terms2L l < 2^64 := by fin_cases l <;> decide
  exact at_static coeffBase (terms2L l) hb

def Table2L (l : Fin 2) (P : Polynomial E2) (M : Mem) : Prop :=
  P.natDegree < terms2L l ∧ ∀ j < terms2L l, rdE2 M (coeffBase + 2 * j) = P.coeff (terms2L l - 1 - j)

theorem table2L_eval (l : Fin 2) (P : Polynomial E2) (M : Mem) (h : Table2L l P M) (z : E2) :
    horner (fun j => rdE2 M (coeffBase + 2 * j)) z (terms2L l) = P.eval z := by
  rw [horner_sum, Polynomial.eval_eq_sum_range' h.1]
  apply Finset.sum_congr rfl
  intro i hi
  have := Finset.mem_range.mp hi
  rw [h.2 _ (by omega), show terms2L l - 1 - (terms2L l - 1 - i) = i by omega]

theorem eval2L_sem (l : Fin 2) (I : Array Word) (s : St) (hs : Inv s.M)
    (P : Polynomial E2) (h : Table2L l P s.M) :
    let v := semXIR I (evaluate2L l) s
    Inv v.M ∧ rdE2 v.M 32 = P.eval (algebraMap K E2 (rdK s.M 186)) ∧
    ∀ i, regs ≤ i → rd v.M i = rd s.M i := by
  have hb : coeffBase + 2 * terms2L l < 2^64 := by
    fin_cases l <;> unfold coeffBase terms2L degree2L Layer2L.degree <;> decide
  obtain ⟨hv, _, _, he, hf⟩ := at_sem coeffBase (terms2L l) (by decide) hb I s hs
  exact ⟨hv, he.trans (table2L_eval l P _ h _), hf⟩

def checkRow2L (l : Fin 2) : XIR := .seq (program2L l) (.seq (evaluate2L l) compareBoth)

theorem checkRow2L_static (l : Fin 2) : Rows.SafeTest (checkRow2L l) ∧
    ∀ i, 95 ≤ i → i ≠ 207 → i ≠ 208 → ¬ Writes (checkRow2L l) i := by
  obtain ⟨hw, hn, ho, hk⟩ := program2L_good l
  obtain ⟨⟨aw, an, ao, _, _⟩, _, _, af⟩ := eval2L_static l
  have keep (i : Nat) (hi : 95 ≤ i) (h7 : i ≠ 207) (h8 : i ≠ 208) : ¬ Writes (checkRow2L l) i := by
    have ha := hk i (by unfold Lvm6.Balanced.RowFold.Keep; omega)
    have hb := af i (by omega) (by omega)
    simp [checkRow2L, compareBoth, Writes, Prim.dst, ha, hb, Ne.symm h7, Ne.symm h8]
  exact ⟨⟨⟨hw, aw, by simp [compareBoth, WF, Prim.dst]⟩, ⟨hn, an, by simp [compareBoth, NoLoopT]⟩,
      by simp [checkRow2L, compareBoth, hasOut, ho, ao], keep _ (by decide) (by decide) (by decide),
      keep _ (by decide) (by decide) (by decide)⟩, keep⟩

end Packed674.S2.RowFold2L
