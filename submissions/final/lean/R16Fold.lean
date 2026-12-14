-- Bind the H19 verifier to both projected copies. Adapted from #229 CombinedWire and the twin proofs.
import R16Bind
import Subfield32TwinVTwBFast
import Lvm6VPhiE8
import Lvm6VPhiChkG
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 14000
namespace Lvm6.V.Tiles

open LeanVM.Parameters Lvm Lvm.E2V Lvm.Typed Lvm.Loop

/-! Sparse grouping by an integer key. The denotation of a bucket array
is only used in the proof. The executable folds over the nonempty lists. -/

variable {α : Type}

def mass (f : ℕ → α → FE2) : ℕ → List (List α) → FE2
  | _, [] => 0
  | b, l :: ls => (l.map (f b)).sum + mass f (b + 1) ls

theorem mass_empty (f : ℕ → α → FE2) (n b : ℕ) :
    mass f b (List.replicate n []) = 0 := by
  induction n generalizing b with
  | zero => simp [mass]
  | succ n ih => simp [List.replicate_succ, mass, ih]

theorem mass_modify (f : ℕ → α → FE2) (b : ℕ) (ls : List (List α))
    (i : ℕ) (v : α) (h : i < ls.length) :
    mass f b (ls.modify i (v :: ·)) = f (b + i) v + mass f b ls := by
  induction ls generalizing b i with
  | nil => simp at h
  | cons l ls ih =>
    cases i with
    | zero => simp [mass, add_assoc]
    | succ i =>
      rw [show (l :: ls).modify (i+1) (v :: ·) = l :: ls.modify i (v :: ·) by rfl, mass, mass, ih _ _ (by simpa using h)]
      rw [show b + i.succ = b + 1 + i by omega]
      ac_rfl

abbrev Buckets (α : Type) := Array (List α)

@[inline] def addOne (a : Buckets α) (e : ℕ × α) : Buckets α :=
  a.modify e.1 (e.2 :: ·)

theorem size_add (a : Buckets α) (e : ℕ × α) : (addOne a e).size = a.size := by
  simp [addOne]

theorem mass_add (f : ℕ → α → FE2) (a : Buckets α) (e : ℕ × α) (h : e.1 < a.size) :
    mass f 0 (addOne a e).toList = f e.1 e.2 + mass f 0 a.toList := by
  rw [addOne, Array.toList_modify, mass_modify f 0 _ e.1 e.2 (by simpa using h), zero_add]

abbrev Group (α : Type) := ℕ × List α

@[inline] def gather (st : ℕ × List (Group α)) (l : List α) : ℕ × List (Group α) :=
  (st.1 + 1, if l.isEmpty then st.2 else (st.1, l) :: st.2)

def collect (a : Buckets α) : List (Group α) :=
  (a.foldl gather (0, [])).2

def evalGroup (f : ℕ → α → FE2) (g : Group α) : FE2 := (g.2.map (f g.1)).sum

theorem gather_eq (f : ℕ → α → FE2) (ls : List (List α)) (st : ℕ × List (Group α)) :
    ((ls.foldl gather st).2.map (evalGroup f)).sum =
      mass f st.1 ls + (st.2.map (evalGroup f)).sum := by
  induction ls generalizing st with
  | nil => simp [mass]
  | cons l ls ih =>
    rw [List.foldl_cons, ih, mass]
    cases l with
    | nil => simp [gather]
    | cons a l =>
      simp only [gather, List.isEmpty_cons, Bool.false_eq_true, ite_false, List.map_cons, List.sum_cons]
      simp only [evalGroup, List.map_cons, List.sum_cons]
      ac_rfl

theorem collect_eq (f : ℕ → α → FE2) (a : Buckets α) :
    ((collect a).map (evalGroup f)).sum = mass f 0 a.toList := by
  simp only [collect, ← Array.foldl_toList, gather_eq, List.map_nil, List.sum_nil, add_zero]

theorem mass_fold (f : ℕ → α → FE2) (a : Buckets α) (l : List (ℕ × α))
    (h : ∀ e ∈ l, e.1 < a.size) :
    mass f 0 (l.foldl addOne a).toList =
      (l.map (fun e => f e.1 e.2)).sum + mass f 0 a.toList := by
  induction l generalizing a with
  | nil => simp
  | cons e l ih =>
    rw [List.foldl_cons, ih _ (fun z hz => by rw [size_add]; exact h z (List.mem_cons_of_mem _ hz)),
      mass_add f _ _ (h e List.mem_cons_self), List.map_cons, List.sum_cons]
    ac_rfl

def group (n : ℕ) (l : List (ℕ × α)) : List (Group α) :=
  collect (l.foldl addOne (Array.replicate n []))

theorem group_eq (f : ℕ → α → FE2) (n : ℕ) (l : List (ℕ × α))
    (h : ∀ e ∈ l, e.1 < n) :
    ((group n l).map (evalGroup f)).sum = (l.map (fun e => f e.1 e.2)).sum := by
  rw [group, collect_eq, mass_fold f _ _ (by simpa using h)]
  simp [mass_empty]

end Lvm6.V.Tiles

namespace Lvm6.V.Tiles

open LeanVM.Parameters Lvm Lvm.E2V Lvm.Typed Lvm.Loop

/-- The two inner tables index pairs of low and middle coordinates.
The outer two tables index selector + high X, and high Y. -/
structure Weights where
  low : Array FE2
  mid : Array FE2
  sx : Array FE2
  y : Array FE2

def weights (pt : List FE2) : Weights :=
  let x := (pt.drop 2).take 20
  let y := pt.drop 22
  ⟨kerF (x.take 5 ++ y.take 6), kerF ((x.drop 5).take 5 ++ (y.drop 6).take 5),
   kerF (pt.take 2 ++ x.drop 10), kerF (y.drop 11)⟩

@[inline] def Weights.top (w : Weights) (h : ℕ) : FE2 :=
  mulE (w.sx.getD (h % 4096) 0) (w.y.getD (h / 4096) 0)

def hi (o x y : ℕ) := o + 4 * (x / 1024) + 4096 * (y / 2048)
def mi (x y : ℕ) := x / 32 % 32 + 32 * (y / 64 % 32)
def lo (x y : ℕ) := x % 32 + 32 * (y % 64)

theorem mi_lt (x y : ℕ) : mi x y < 1024 := by unfold mi; omega
theorem hi_lt (o x y : ℕ) (ho : o < 4) (hx : x < 2^20) (hy : y < 2^21) :
    hi o x y < 4194304 := by unfold hi; omega

theorem joined (a b : List FE2) (k i j : ℕ)
    (hk : a.length = k) (hi : i < 2 ^ k) (hj : j < 2 ^ b.length) :
    (kerF (a ++ b)).getD (i + 2 ^ k * j) 0 = eqAtF a i * eqAtF b j := by
  subst k
  rw [kerF_getD, eq_split _ a.length i j _ hi, List.take_left, List.drop_left]
  · simp
  · rw [List.length_append, pow_add]
    calc
      _ < 2 ^ a.length + 2 ^ a.length * j := by omega
      _ = 2 ^ a.length * (j + 1) := by ring
      _ ≤ 2 ^ a.length * 2 ^ b.length := Nat.mul_le_mul_left _ hj

theorem pieces (p : List FE2) (i k : ℕ) (h : k + 5 ≤ p.length) :
    eqAtF p i = eqAtF (p.take k) (i % 2 ^ k) *
      (eqAtF ((p.drop k).take 5) (i / 2 ^ k % 32) * eqAtF (p.drop (k + 5)) (i / (2 ^ k * 32))) := by
  have splitAt (s : List FE2) (j n : ℕ) (hs : n ≤ s.length) :
      eqAtF s j = eqAtF (s.take n) (j % 2 ^ n) * eqAtF (s.drop n) (j / 2 ^ n) := by
    have h₀ := eq_split s n (j % 2 ^ n) (j / 2 ^ n) hs (Nat.mod_lt j (by positivity))
    rwa [Nat.mod_add_div] at h₀
  rw [splitAt p i k (by omega), splitAt (p.drop k) _ 5 (by rw [List.length_drop]; omega),
    List.drop_drop, Nat.div_div_eq_div_mul]
  rfl

theorem term (pt : List FE2) (hl : pt.length = 43) (o x y : ℕ)
    (ho : o < 4) (hx : x < 2 ^ 20) (hy : y < 2 ^ 21) :
    (weights pt).top (hi o x y) * ((weights pt).mid.getD (mi x y) 0 *
      (weights pt).low.getD (lo x y) 0) = eqAtF pt (idxOf o x y) := by
  let a := pt.take 2
  let b := (pt.drop 2).take 20
  let c := pt.drop 22
  have ha : a.length = 2 := by simp [a, hl]
  have hb : b.length = 20 := by simp [b, hl]
  have hc : c.length = 21 := by simp [c, hl]
  have h₁ : (weights pt).low.getD (lo x y) 0 =
      eqAtF (b.take 5) (x % 32) * eqAtF (c.take 6) (y % 64) := by
    apply joined (b.take 5) (c.take 6) 5 (x % 32) (y % 64)
    · simp [hb]
    · omega
    · rw [List.length_take, hc]; exact Nat.mod_lt _ (by decide)
  have h₂ : (weights pt).mid.getD (mi x y) 0 =
      eqAtF ((b.drop 5).take 5) (x / 32 % 32) * eqAtF ((c.drop 6).take 5) (y / 64 % 32) := by
    apply joined ((b.drop 5).take 5) ((c.drop 6).take 5) 5 (x / 32 % 32) (y / 64 % 32)
    · simp [hb]
    · omega
    · rw [List.length_take, List.length_drop, hc]; exact Nat.mod_lt _ (by decide)
  have h₃ : (weights pt).top (hi o x y) =
      eqAtF a o * eqAtF (b.drop 10) (x / 1024) * eqAtF (c.drop 11) (y / 2048) := by
    rw [Weights.top, mulE_eq,
      show hi o x y % 4096 = o + 4 * (x / 1024) by unfold hi; omega,
      show hi o x y / 4096 = y / 2048 by unfold hi; omega]
    exact congrArg₂ (· * ·)
      (joined a (b.drop 10) 2 o (x / 1024) ha ho (by rw [List.length_drop, hb]; omega))
      (kerF_getD (c.drop 11) (y / 2048) (by rw [List.length_drop, hc]; omega))
  rw [h₁, h₂, h₃, eq3 pt hl o x y ho hx, pieces b x 5 (by omega), pieces c y 6 (by omega)]
  norm_num only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd]
  dsimp only [a]
  ac_rfl

end Lvm6.V.Tiles

namespace Lvm6.V.Tiles

open LeanVM.Parameters Lvm Lvm.E2V Lvm.Typed Lvm.Loop

/-- Store a list of columns with their coefficients at the innermost
level. Repeated coordinates are allowed. -/
abbrev Row (α : Type) := List (ℕ × α)
abbrev Low := Row FE2
abbrev Mid := Row Low
abbrev Raw := Row Mid
abbrev Item := Fin 1024 × ℕ × FE2

@[inline] def splitQ (q : Q4) : ℕ × Item :=
  let (c, o, x, y) := q
  (hi o x y, ⟨mi x y, mi_lt x y⟩, lo x y, c)

@[inline] def valid (q : Q4) : Bool :=
  decide (q.2.1 < 4) && decide (q.2.2.1 < 2 ^ 20) && decide (q.2.2.2 < 2 ^ 21)

def usable (P : PT) : Bool :=
  P.okBG && P.foldG (fun b q => b && valid q) true

theorem usable_iff (P : PT) : usable P = true ↔ P.okB = true ∧
    (∀ q ∈ P.ents, (q.2.1 < 4 ∧ q.2.2.1 < 2 ^ 20) ∧ q.2.2.2 < 2 ^ 21) := by
  have foldOK (xs : List Q4) (b : Bool) :
      xs.foldl (fun b q => b && valid q) b = (b && xs.all valid) := by
    induction xs generalizing b with
    | nil => simp
    | cons q xs ih => simp only [List.foldl_cons, ih, List.all_cons, Bool.and_assoc]
  rw [usable, PT.okBG_eq, PT.foldG_eq, foldOK]
  simp only [Bool.true_and, Bool.and_eq_true, List.all_eq_true, valid, decide_eq_true_eq]

def sortedLow (l : Low) : Low := l.mergeSort (fun a b => a.1 ≤ b.1)

def middle (l : List Item) : Mid :=
  let z := l.map fun e => (e.1.val, e.2)
  (group 1024 z).map fun g => (g.1, sortedLow g.2)

def raw (P : PT) : Raw :=
  let bins := P.foldG (fun a q => addOne a (splitQ q)) (Array.replicate 4194304 [])
  (collect bins).map fun g => (g.1, middle g.2)

def valueL (w : Weights) (l : Low) : FE2 :=
  (l.map fun t => w.low.getD t.1 0 * t.2).sum

def valueM (w : Weights) (m : Mid) : FE2 :=
  (m.map fun t => w.mid.getD t.1 0 * valueL w t.2).sum

def valueH (w : Weights) (r : Raw) : FE2 :=
  (r.map fun t => w.top t.1 * valueM w t.2).sum

def valueI (w : Weights) (e : Item) : FE2 :=
  w.mid.getD e.1.val 0 * (w.low.getD e.2.1 0 * e.2.2)

theorem sorted_eq (w : Weights) (l : Low) : valueL w (sortedLow l) = valueL w l := by
  unfold valueL sortedLow
  apply List.Perm.sum_eq
  apply List.Perm.map
  apply List.mergeSort_perm

theorem middle_eq (w : Weights) (l : List Item) :
    valueM w (middle l) = (l.map (valueI w)).sum := by
  let f := fun i (e : ℕ × FE2) => w.mid.getD i 0 * (w.low.getD e.1 0 * e.2)
  let z := l.map fun e => (e.1.val, e.2)
  have h : ∀ e ∈ z, e.1 < 1024 := by
    intro e he
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp he
    exact x.1.isLt
  have g (t : Group (ℕ × FE2)) :
      w.mid.getD t.1 0 * valueL w (sortedLow t.2) = evalGroup f t := by
    rw [sorted_eq, valueL, evalGroup, ← List.sum_map_mul_left]
  simp only [valueM, middle, List.map_map, Function.comp_def, g]
  rw [group_eq f 1024 z h]
  simp only [z, List.map_map]
  rfl

theorem raw_eq (P : PT) (h : usable P = true) (pt : List FE2) (hl : pt.length = 43) :
    valueH (weights pt) (raw P) = P.eval8 pt := by
  obtain ⟨hok, hb⟩ := (usable_iff P).mp h
  have h₀ : P.ents.all (fun q => decide (q.2.1 < 4) && decide (q.2.2.1 < 2 ^ 20)) = true := by
    simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact fun q hq => (hb q hq).1
  let w := weights pt
  let f := fun i e => w.top i * valueI w e
  let z := P.ents.map splitQ
  have hz : ∀ e ∈ z, e.1 < 4194304 := by
    intro e he
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
    obtain ⟨⟨ho, hx⟩, hy⟩ := hb q hq
    exact hi_lt _ _ _ ho hx hy
  have g (t : Group Item) : w.top t.1 * valueM w (middle t.2) = evalGroup f t := by
    rw [middle_eq, evalGroup, ← List.sum_map_mul_left]
  have hr : raw P = (group 4194304 z).map fun g => (g.1, middle g.2) := by
    rw [raw, PT.foldG_eq, group]
    simp only [z, List.foldl_map]
  rw [hr, PT.eval8_eq, eval_ents P hok h₀ pt]
  change valueH w _ = _
  simp only [valueH, List.map_map, Function.comp_def, g]
  rw [group_eq f 4194304 z hz]
  simp only [z, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun q hq => ?_)
  obtain ⟨⟨ho, hx⟩, hy⟩ := hb q hq
  simp only [f, w, Function.comp_apply, splitQ, valueI, toIdx]
  rw [← term pt hl _ _ _ ho hx hy]
  ac_rfl

end Lvm6.V.Tiles

namespace Lvm6.V.Tiles

open LeanVM.Parameters Lvm Lvm.E2V Lvm.Typed Lvm.Loop

/-! Two dictionaries of exact patterns. The dictionary builder is just a
candidate generator. Before using the result we require structural equality
of the full expansion, including every coefficient and repeated entry. -/

abbrev Terms := Array (ℕ × FE2)
abbrev Links := Array (ℕ × ℕ)

structure Plan where
  lows : Array Terms
  mids : Array Links
  top : Links

local instance : Hashable FE2 := ⟨fun t => mixHash t.re.val t.im.val⟩

def pack (r : Raw) : Plan := Id.run do
  let mut lows : Array Terms := #[]
  let mut seenL : Std.HashMap Low ℕ := {}
  let mut mids : Array Links := #[]
  let mut seenM : Std.HashMap Links ℕ := {}
  let mut top : Links := #[]
  for (h, m) in r do
    let mut links : Links := #[]
    for (i, l) in m do
      match seenL[l]? with
      | some j => links := links.push (i, j)
      | none =>
        let j := lows.size
        lows := lows.push l.toArray
        seenL := seenL.insert l j
        links := links.push (i, j)
    match seenM[links]? with
    | some j => top := top.push (h, j)
    | none =>
      let j := mids.size
      mids := mids.push links
      seenM := seenM.insert links j
      top := top.push (h, j)
  return ⟨lows, mids, top⟩

def Plan.expandM (d : Plan) (m : Links) : Mid :=
  m.toList.map fun t => (t.1, (d.lows.getD t.2 #[]).toList)

def Plan.expand (d : Plan) : Raw :=
  d.top.toList.map fun t => (t.1, d.expandM (d.mids.getD t.2 #[]))

def expandLinks {α : Type} (entries : Array (List α)) (links : Links) : Row (List α) :=
  links.toList.map fun entry => (entry.1, entries.getD entry.2 [])

def Plan.expandShared (plan : Plan) : Raw :=
  let lowRows := plan.lows.map Array.toList
  let midRows := plan.mids.map (expandLinks lowRows)
  expandLinks midRows plan.top

theorem expandLinks_map {α β : Type} (entries : Array (Array α)) (make : Array α → List β)
    (empty : make #[] = []) (links : Links) :
    expandLinks (entries.map make) links =
      links.toList.map (fun entry => (entry.1, make (entries.getD entry.2 #[]))) := by
  have lookup (index : ℕ) : (entries.map make).getD index [] = make (entries.getD index #[]) := by
    simp only [Array.getD, Array.size_map]
    split <;> simp_all
  simp only [expandLinks, lookup]

theorem Plan.expandShared_eq (plan : Plan) : plan.expandShared = plan.expand := by
  unfold Plan.expandShared
  rw [expandLinks_map _ _ (by simp [expandLinks])]
  simp only [expandLinks_map _ Array.toList (by simp), Plan.expand, Plan.expandM]

def prepare (P : PT) : Option Plan :=
  if usable P then
    let r := raw P
    let d := pack r
    if d.expandShared == r then some d else none
  else none

theorem prepare_sound (P : PT) (d : Plan) (h : prepare P = some d) :
    usable P = true ∧ d.expand = raw P := by
  unfold prepare at h
  split at h
  · rename_i hok
    dsimp only at h
    split at h
    · rename_i he
      rw [Plan.expandShared_eq] at he
      cases h
      exact ⟨hok, eq_of_beq he⟩
    · contradiction
  · contradiction

@[inline] def scaledU (c v : FE2) : U6 :=
  if c.im.val = 0 then
    if c.re.val = 1 then U6.ofE v else mKU c.re.val v
  else if c.re.val = 0 ∧ c.im.val = 1 then U6.ofE (KT.mX v)
  else m2U c v

theorem scaledU_fin (c v : FE2) : (scaledU c v).fin = v * c := by
  rw [mul_comm]
  obtain ⟨⟨r⟩, ⟨i⟩⟩ := c
  unfold scaledU
  dsimp only
  split
  · rename_i hi
    subst i
    split
    · rename_i hr
      subst r
      rw [fin_ofE, show (⟨⟨1⟩, ⟨0⟩⟩ : FE2) = 1 by rfl, one_mul]
    · rw [fin_mKU]
  · split
    · rename_i hx
      obtain ⟨hr, hi⟩ := hx
      subst r i
      rw [fin_ofE, KT.mX_eq]
      rfl
    · rw [fin_m2U_eq]

@[inline] def runL (w : Weights) (l : Terms) : FE2 :=
  sumArrU l fun t => scaledU t.2 (w.low.getD t.1 0)

@[inline] def runM (w : Weights) (u : Array FE2) (m : Links) : FE2 :=
  sumArrU m fun t => m2U (w.mid.getD t.1 0) (u.getD t.2 0)

def Plan.run (d : Plan) (w : Weights) : FE2 :=
  let u := d.lows.map (runL w)
  let v := d.mids.map (runM w u)
  sumArrU d.top fun t => m2U (w.top t.1) (v.getD t.2 0)

theorem getD_map {α : Type} (a : Array α) (f : α → FE2) (i : ℕ) (v : α) (hv : f v = 0) :
    (a.map f).getD i 0 = f (a.getD i v) := by
  simp only [Array.getD, Array.size_map]
  split <;> simp_all

theorem runL_eq (w : Weights) (l : Terms) : runL w l = valueL w l.toList := by
  simp only [runL, sumArrU_eq, scaledU_fin, valueL]

theorem runM_eq (w : Weights) (d : Plan) (m : Links) :
    runM w (d.lows.map (runL w)) m = valueM w (d.expandM m) := by
  have h (i : ℕ) : (d.lows.map (runL w)).getD i 0 = valueL w (d.lows.getD i #[]).toList := by
    rw [getD_map _ _ _ #[] (by simp [runL_eq, valueL]), runL_eq]
  simp only [runM, sumArrU_eq, fin_m2U_eq, h, valueM, Plan.expandM, List.map_map, Function.comp_def]

theorem run_eq (d : Plan) (w : Weights) : d.run w = valueH w d.expand := by
  have h (i : ℕ) :
      (d.mids.map (runM w (d.lows.map (runL w)))).getD i 0 = valueM w (d.expandM (d.mids.getD i #[])) := by
    rw [getD_map _ _ _ #[] (by simp [runM_eq, Plan.expandM, valueM]), runM_eq]
  simp only [Plan.run, sumArrU_eq, fin_m2U_eq, h, valueH, Plan.expand, List.map_map, Function.comp_def]

def eval (P : PT) (plan : Option Plan) (pt : List FE2) : FE2 :=
  match plan with
  | some d => if pt.length = 43 then d.run (weights pt) else P.eval8 pt
  | none => P.eval8 pt

theorem eval_eq (P : PT) : eval P (prepare P) = P.eval8 := by
  funext pt
  unfold eval
  cases h : prepare P with
  | none => rfl
  | some d =>
    dsimp only
    split
    · rename_i hl
      obtain ⟨hu, he⟩ := prepare_sound P d h
      rw [run_eq, he, raw_eq P hu pt hl]
    · rfl

end Lvm6.V.Tiles

namespace Lvm6.V.Tiles

open LeanVM.Parameters Lvm Lvm.E2V Lvm.Typed Lvm.Loop

/-! Most coefficients of a low pattern are either one or the extension
generator. Sum their indices using two word accumulators per group, then
apply multiplication by the generator once per group. -/

def addKeys (t : Array FE2) (a : Array ℕ) (i : ℕ) (r s : UInt64) : FE2 :=
  if h : i < a.size then
    let v := t.getD a[i] 0
    addKeys t a (i+1) (r ^^^ v.re.val) (s ^^^ v.im.val)
  else ⟨⟨r⟩, ⟨s⟩⟩
termination_by a.size - i

theorem addKeys_eq (t : Array FE2) (a : Array ℕ) : ∀ (d i : ℕ) (r s : UInt64),
    a.size - i = d → addKeys t a i r s =
      ⟨⟨r⟩, ⟨s⟩⟩ + ((a.toList.drop i).map (fun k => t.getD k 0)).sum
  | 0, i, r, s, hd => by
    rw [addKeys, dite_eq_right (by omega), List.drop_eq_nil_of_le (by simp; omega)]
    simp
  | d+1, i, r, s, hd => by
    have hi : i < a.size := by omega
    rw [addKeys, dite_eq_left hi]
    dsimp only
    rw [addKeys_eq t a d (i+1) _ _ (by omega),
      show (⟨⟨r ^^^ (t.getD a[i] 0).re.val⟩, ⟨s ^^^ (t.getD a[i] 0).im.val⟩⟩ : FE2) =
        ⟨⟨r⟩, ⟨s⟩⟩ + t.getD a[i] 0 from rfl]
    conv_rhs => rw [List.drop_eq_getElem_cons (by simpa using hi)]
    simp only [Array.getElem_toList, List.map_cons, List.sum_cons, add_assoc]

@[inline] def extend (t : Array FE2) (a : Array ℕ) (v : FE2) : FE2 :=
  addKeys t a 0 v.re.val v.im.val

theorem extend_eq (t : Array FE2) (a : Array ℕ) (v : FE2) :
    extend t a v = v + (a.toList.map fun k => t.getD k 0).sum := by
  rw [extend, addKeys_eq t a _ 0 _ _ rfl, List.drop_zero]

structure Chunk where
  units : Array ℕ
  gens : Array ℕ
  others : Terms

def splitL (l : Terms) : Chunk :=
  let a := l.filter fun e => e.2 == 1
  let b := l.filter fun e => e.2 != 1
  let c := b.filter fun e => e.2 == xF
  ⟨a.map Prod.fst, c.map Prod.fst, b.filter fun e => e.2 != xF⟩

@[inline] def runC (w : Weights) (c : Chunk) : FE2 :=
  let v := if c.others.size = 0 then 0 else runL w c.others
  let z := KT.mX (extend w.low c.gens 0)
  extend w.low c.units (v + z)

theorem partition (w : Weights) (l : Low) (k : FE2) :
    valueL w (l.filter fun e => e.2 != k) +
      k * (((l.filter fun e => e.2 == k).map Prod.fst).map fun i => w.low.getD i 0).sum = valueL w l := by
  induction l with
  | nil => simp [valueL]
  | cons e l ih =>
    by_cases h : e.2 = k
    · simp only [valueL, List.filter_cons, bne, h, beq_self_eq_true, Bool.not_true, Bool.false_eq_true,
        ite_false, ite_true, List.map_cons, List.sum_cons, mul_add] at ih ⊢
      rw [← ih]
      ac_rfl
    · have he : (e.2 == k) = false := by simpa using h
      simp only [valueL, List.filter_cons, bne, he, Bool.not_false, Bool.false_eq_true,
        ite_false, ite_true, List.map_cons, List.sum_cons] at ih ⊢
      rw [← ih, add_assoc]

theorem runC_eq (w : Weights) (l : Terms) : runC w (splitL l) = valueL w l.toList := by
  have z (a : Terms) : (if a.size = 0 then 0 else runL w a) = valueL w a.toList := by
    split
    · rename_i h
      have ha : a.toList = [] := by simpa using h
      simp [ha, valueL]
    · exact runL_eq w a
  rw [runC]
  rw [z]
  simp only [extend_eq, zero_add, mX_xF, splitL, Array.toList_filter, Array.toList_map]
  rw [partition]
  simpa only [one_mul] using partition w l.toList 1

structure FastPlan where
  lows : Array Chunk
  mids : Array Links
  top : Links

def speed (d : Plan) : FastPlan := ⟨d.lows.map splitL, d.mids, d.top⟩

def run (d : FastPlan) (w : Weights) : FE2 :=
  let u := d.lows.map (runC w)
  let v := d.mids.map (runM w u)
  sumArrU d.top fun t => m2U (w.top t.1) (v.getD t.2 0)

theorem speed_eq (d : Plan) (w : Weights) : run (speed d) w = d.run w := by
  have h : (d.lows.map splitL).map (runC w) = d.lows.map (runL w) := by
    rw [Array.map_map]
    congr 1
    exact funext fun l => (runC_eq w l).trans (runL_eq w l).symm
  simp only [run, speed, Plan.run, h]

def fast (P : PT) (plan : Option FastPlan) (pt : List FE2) : FE2 :=
  match plan with
  | some d => if pt.length = 43 then run d (weights pt) else P.eval8 pt
  | none => P.eval8 pt

theorem fast_eq (P : PT) : fast P ((prepare P).map speed) = P.eval8 := by
  rw [← eval_eq P]
  funext pt
  cases h : prepare P with
  | none => rfl
  | some d => simp only [fast, eval, Option.map_some, speed_eq]

end Lvm6.V.Tiles

namespace Lvm6.H19.Fold
open Lvm6.H19.Deploy Lvm6.V
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V Lvm.Typed Lvm.Loop Lvm.M3
open Lvm6.Ty (TInst6)
def fastClaims (Ti : TInst6) : OutBF → List FClaim :=
  let tab := (pieceTabB Ti .com).map pieceFastOf
  fun o =>
    let c := regClaimTabL Ti .com tab o.ry2 0
    let f := regGuardB Ti .sflat o.ry2 0
    let s := regGuardB Ti .sigma o.ry2 0
    let k := regGuardB Ti .ks o.ry2 0
    ⟨fun X => c.f X + f.f X + s.f X + k.f X, sumF o.rv⟩ :: o.cl

theorem fast_eq (Ti : TInst6) (h : regChkB Ti = true) (o : OutBF) :
    fastClaims Ti o = claimsBF Ti o := by
  have hcom : ∀ t ∈ [0,1], regPiecesB Ti .com t = true :=
    List.all_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp h).1).1 .com (by simp))
  rw [← claimsBFF_eq Ti h]
  simp only [fastClaims, claimsBFF, regionTotalF, regGuardB, regClaimTabL_eq, regClaimTabG_eq Ti .com hcom]

theorem fast_dec (Ti : TInst6) (h : regChkB Ti = true) (o : OutBF) :
    (fastClaims Ti o).map FClaim.dec = PhB.claimsOnStackB Ti (outBD o) :=
  (congrArg (List.map FClaim.dec) (fast_eq Ti h o)).trans (claimsBF_dec Ti o)

def moveCol (t : ℕ) : ColSrc → ColSrc
  | .com false off => .com false ((PhB.vB t off).getD 0)
  | .com true off => .com false ((PhB.vB t (Node.R14.recOff24 + off)).getD 0)
  | c => c

/-- **A P17 table relocated to copy `t`** (`r3mb::relocate_b`). -/
def moveTab (t : ℕ) (tb : Tab) : Tab where
  τ := tb.τ
  cols := tb.cols.map (moveCol t)
  cons := tb.cons
  reads := tb.reads.map fun r => (⟨sepMapB t r.1.sep, r.1.addr, r.1.val⟩, r.2)
  seeds := tb.seeds.map fun r => (⟨sepMapB t r.1.sep, r.1.addr, r.1.val⟩, r.2)
  deg := ⟨tb.deg.1, fun r hr => by
      obtain ⟨r0, h0, rfl⟩ := List.mem_map.mp hr
      exact tb.deg.2.1 r0 h0,
    fun r hr => by
      obtain ⟨r0, h0, rfl⟩ := List.mem_map.mp hr
      exact tb.deg.2.2 r0 h0⟩

def tabs (d : Payload) : List Tab :=
  d.ti.mbT.map (moveTab 0) ++ d.ti.mbT.map (moveTab 1)

def specInst (d : Payload) (x : Hdr) : ProgB.InstB :=
  ⟨d.ti, PhB.pwAOf d.ti x, PhB.pwBOf d.ti x, tabs d, accFix x⟩

def fastInst (d : Payload) (x : Hdr) : ProgB.InstB :=
  ⟨d.ti, Cert.pwOfW (QD.pubBase d.ti) (Lvm6.hdrBytes x).toArray,
    fun pB y => let a := (Lvm6.hdrBytes (PhB.hdrBOf x pB y)).toArray; Cert.pwOfW (QD.pubBase d.ti) a,
    tabs d, accFix x⟩

theorem inst_eq (d : Payload) : fastInst d = specInst d := by
  funext x
  simp only [fastInst, specInst, PhB.pwAOf, Cert.pwOfW_eq, Cert.pwOfA_toArray]
  rfl

def pw (d : Payload) (x : Hdr) (pB : List FE2) (y : FE2) : PwFn :=
  let a := (Lvm6.hdrBytes (PhB.hdrBOf x (pB.map FE2.toE2) (FE2.toE2 y))).toArray
  ⟨Cert.pwOfW (QD.pubBase d.ti) a⟩

theorem pw_eq (d : Payload) (x : Hdr) (pB : List FE2) (y : FE2) :
    (pw d x pB y).f = (specInst d x).pwB (pB.map FE2.toE2) (FE2.toE2 y) := by
  simp only [pw, specInst, PhB.pwBOf, Cert.pwOfW_eq, Cert.pwOfA_toArray]

noncomputable def ty (d : Payload) (_ : Hdr) := PhB.claimsOnStackB d.ti

def typed (d : Payload) (_ : Hdr) := fastClaims d.ti

def valid (d : Payload) := baseOK d && hotOK d.lay && regChkB d.ti

theorem parts {d : Payload} (h : valid d = true) :
    baseOK d = true ∧ hotOK d.lay = true ∧ regChkB d.ti = true := by
  simpa only [valid, Bool.and_eq_true, and_assoc] using h

theorem inst_ok (d : Payload) (h : valid d = true) (x : Hdr) :
    InstOkB (specInst d x) d.pt.eval8 := by
  have g := (bound d (parts h).1).1
  exact ⟨⟨g.layout,g.one⟩,g.tyLay,g.tyLay.1,
    fun pt => (PT.eval8_eq _ pt).trans (phiChk_ok g.layout g.phi pt)⟩

def eval (d : Payload) := Tiles.fast d.pt ((Tiles.prepare d.pt).map Tiles.speed)

theorem eval_eq (d : Payload) : eval d = d.pt.eval8 :=
  Tiles.fast_eq d.pt

noncomputable def program (d : Payload) := Subfield32.SpecB.progB (specInst d) (ty d)

def finish (d : Payload) :=
  Subfield32.Fast.FBcB (fastInst d) (eval d) (typed d) (pw d)

theorem refinement (d : Payload) (hg : valid d = true) (π : ByteArray) (acc : List NV) :
    finish d π acc = V.replay (program d ((bl π).take (V.hdrLen (toVB P17B))))
      (acc.map (NV.val π)).reverse := by
  rw [finish, inst_eq, eval_eq, Subfield32.Fast.FBcB_eq _ _ _ _ (pw_eq d)]
  exact Subfield32.Fast.FBc_eq (specInst d) (ty d) (maokB (specInst d)) d.pt.eval8
    (inst_ok d hg) (typed d) (fun _ o => fast_dec d.ti (parts hg).2.2 o) π acc

#print axioms inst_ok
#print axioms fast_dec
#print axioms refinement
end Lvm6.H19.Fold
