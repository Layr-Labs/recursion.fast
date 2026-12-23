import LvmWiringKC
import PackedBundle0121Part1
import PackedBundle0136Part1
import LvmE2QFieldCorrect

section ScopeLvmWiringKF
-- New for lvm2 (CT-FAST): fast versions of the compiler's slow phases, each proved equal to the original, and
-- `compileTF = compileT`. The originals (which L-A's/LA2's proofs mirror) are unchanged; the runtime cache
-- (`LvmQTypedInst.cacheOfTerms`) runs `compileTF` through the equality.



/-!
# The fast compiler `compileTF`

* `runMergeF`: the bucket push by `HashMap.modify` (in place) instead of `insert (getD …).push` (a copy per push:
  quadratic in a bucket; `runMergeF_eq`);
* `keysLtF`, `keysLtKF`: the key orders without building arrays (`keysLtF_eq`, `keysLtKF_eq`); `mergeAtomsF`;
* `bestLevelF`: a level's count of distinct nontrivial keys by a hash set, the runs built for the chosen level only
  (`bestLevelF_eq`); `genGF`, `atomCodeGF`, `initCodeGF`;
* `CS.rangeKeysG`/`CS.addAtomH`: an atom's key groups computed once per call site (`addAtomH_eq`); `CS.mkPassF`;
* **`compileTF_eq : compileTF = compileT`**.
-/

set_option autoImplicit false

namespace Lvm.Typed.K

open Lvm.Loop

/-! ## `limbOf` without the list -/

/-- `(List.range n).all f` is `Nat.all n` (no list built). -/
theorem range_all_eq (n : ℕ) (f : ℕ → Bool) : (List.range n).all f = Nat.all n (fun i _ ↦ f i) := by
  induction n with
  | zero => simp only [List.range_zero, List.all_nil, Nat.all_zero]
  | succ n ih => rw [List.range_succ, List.all_append, ih, Nat.all_succ]; simp only [List.all_cons,
      List.all_nil, Bool.and_true]

def limbOfF (t0 t1 t2 : CTerm) : Option ℕ :=
  let y0 := t0.cls.atF 0
  let y1 := t1.cls.atF 0
  if !(t0.wv.isEmpty && t1.wv.isEmpty && t2.wv.isEmpty && t1.src == t0.src && t2.src == t0.src && t1.idx == t0.idx + 1 && t2.idx == t0.idx + 2 &&
      t1.o == t0.o && t2.o == t0.o && t1.x0 == t0.x0 && t2.x0 == t0.x0 && t1.l == t0.l && t2.l == t0.l) then none
  else if y1 < y0 || !isPow2 (y1 - y0) then none else
  let d := y1 - y0
  let e := log2 d
  if e + 1 < yVars && t1.w == t0.w * FE.y && t2.w == t0.w * FE.y * FE.y &&
      t1.cls == OpClass.addY d t0.cls && t2.cls == OpClass.addY (2 * d) t0.cls &&
      Nat.all (2 ^ t0.l) (fun jf _ ↦ (t0.cls.atF jf >>> e) % 4 == 0 &&
        t1.cls.atF jf == t0.cls.atF jf + d && t2.cls.atF jf == t0.cls.atF jf + 2 * d) then some e else none

theorem limbOfF_eq : limbOfF = limbOf := by
  funext t0 t1 t2
  unfold limbOfF limbOf
  simp only [range_all_eq, opClass_atF]

def mergeLimbsF (ts : Array CTerm) : Array (CTerm × Option ℕ) := Id.run do
  let mut out : Array (CTerm × Option ℕ) := Array.mkEmpty ts.size
  let mut i := 0
  while i < ts.size do
    let t0 := ts.getD i default
    match (if i + 2 < ts.size then limbOfF t0 (ts.getD (i + 1) default) (ts.getD (i + 2) default) else none) with
    | some e =>
      out := out.push (t0, some e)
      i := i + 3
    | none =>
      out := out.push (t0, none)
      i := i + 1
  return out

theorem mergeLimbsF_eq : mergeLimbsF = mergeLimbs := by
  funext ts
  unfold mergeLimbsF mergeLimbs
  rw [limbOfF_eq]
  rfl

/-! ## `runMerge` -/

def runMergeF (ps : Array (CTerm × Option ℕ)) : Array (CTerm × Option ℕ) := Id.run do
  let mut grp : Std.HashMap (ℕ × FE × ℕ × List ℕ × Option ℕ) (Array (ℕ × ℕ × ℕ)) := {}
  let mut out : Array (CTerm × Option ℕ) := #[]
  for i in [0:ps.size] do
    let (t, lim) := ps.getD i default
    match t.cls with
    | .aff a =>
      if t.wv.isEmpty && termWFB t && a.coef.length == t.l then
        let key := (t.o, t.w, t.l, a.coef, lim)
        grp := if grp.contains key then grp.modify key (·.push (t.x0, a.y0, i)) else grp.insert key #[(t.x0, a.y0, i)]
      else out := out.push (t, lim)
    | _ => out := out.push (t, lim)
  for (_, g) in grp.toList do
    let g := g.qsort fun a b ↦ a.1 < b.1
    let mut i := 0
    while i < g.size do
      let (x0, y0, ix) := g.getD i (0, 0, 0)
      let (t, lim) := ps.getD ix default
      let a : Aff := match t.cls with | .aff a => a | _ => default
      let d := (g.getD (i + 1) (0, 0, 0)).2.1 - y0
      let ok (k : ℕ) : Bool :=
        x0 % 2 ^ (t.l + k) == 0 && i + 2 ^ k ≤ g.size && x0 + 2 ^ (t.l + k) ≤ 2 ^ xVars &&
          (List.range (2 ^ k)).all fun m ↦
            let (x', y', _) := g.getD (i + m) (0, 0, 0)
            x' == x0 + m * 2 ^ t.l && y' ≥ y0 && y' == y0 + m * d
      -- only when the merged map stays a bit injection (else the automaton would cost more than the atoms)
      let k1 (k : ℕ) : Bool := injOk y0 (a.coef ++ (List.range k).map (d * 2 ^ ·))
      let k := ((List.range 13).reverse.find? fun k ↦ ok k && k1 k).getD 0
      if k == 0 then out := out.push (t, lim)
      else
        out := out.push ({ t with l := t.l + k, cls := .aff ⟨y0, a.coef ++ (List.range k).map (d * 2 ^ ·)⟩ }, lim)
      i := i + 2 ^ k
  return out

theorem hm_assoc_replace_getD {α β : Type} [BEq α] (a : α) (f : β → β) (d : β)
    (l : Std.DHashMap.Internal.AssocList α (fun _ => β)) (h : l.contains a = true) :
    l.replace a (f (l.getD a d)) = Std.DHashMap.Internal.AssocList.Const.modify a f l := by
  induction l with
  | nil => simp only [Std.DHashMap.Internal.AssocList.contains, Bool.false_eq_true] at h
  | cons k v l ih =>
    cases hk : k == a
    · simp only [Std.DHashMap.Internal.AssocList.contains, hk, Bool.false_or] at h
      simp only [Std.DHashMap.Internal.AssocList.replace, Std.DHashMap.Internal.AssocList.getD,
        Std.DHashMap.Internal.AssocList.Const.modify, hk, Bool.cond_false, ih h]
      rfl
    · simp only [Std.DHashMap.Internal.AssocList.replace, Std.DHashMap.Internal.AssocList.getD,
        Std.DHashMap.Internal.AssocList.Const.modify, hk, Bool.cond_true]
      rfl

theorem hm_modify_or_insert {α β : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (m : Std.HashMap α β) (k : α) (f : β → β) (d : β) :
    (if m.contains k then m.modify k f else m.insert k (f d)) = m.insert k (f (m.getD k d)) := by
  split
  · rename_i h
    rcases m with ⟨⟨⟨size, buckets⟩, wf⟩⟩
    simp only [Std.HashMap.contains, Std.HashMap.modify, Std.HashMap.insert, Std.HashMap.getD,
      Std.DHashMap.contains, Std.DHashMap.Const.modify, Std.DHashMap.insert, Std.DHashMap.Const.getD,
      Std.DHashMap.Internal.Raw₀.contains, Std.DHashMap.Internal.Raw₀.Const.modify,
      Std.DHashMap.Internal.Raw₀.insert, Std.DHashMap.Internal.Raw₀.Const.getD] at h ⊢
    simp only [hm_assoc_replace_getD _ _ _ _ h]
    split <;> rfl
  · rename_i h
    rw [Std.HashMap.getD_eq_fallback_of_contains_eq_false (Bool.eq_false_iff.mpr h)]

theorem hm_push_step {α γ : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (m : Std.HashMap α (Array γ)) (k : α) (x : γ) :
    (if m.contains k then m.modify k (·.push x) else m.insert k #[x]) = m.insert k ((m.getD k #[]).push x) :=
  hm_modify_or_insert m k (·.push x) #[]

theorem runMergeF_eq : runMergeF = runMerge := by
  funext ps
  unfold runMergeF runMerge
  simp only [hm_push_step]
  rfl

/-! ## The key orders and `mergeAtoms` -/

/-- `keysLt` without the monadic loop. -/
def keysLtF (a b : Array (ℕ × ℕ)) : Bool := go 0
where
  /-- From position `i` on. -/
  go (i : ℕ) : Bool :=
    if h : i < a.size ∧ i < b.size then
      let x := a[i]
      let y := b[i]
      if x.1 < y.1 then true else if x.1 > y.1 then false else if x.2 < y.2 then true else if x.2 > y.2 then false
      else go (i + 1)
    else a.size < b.size
  termination_by a.size - i

/-- Key `j` of `keysLtK kl`'s permuted array of `k` (`n` its size): the keys but level `kl`, then level `kl`. -/
@[inline] def pkey (kl : ℕ) (k : Array (ℕ × ℕ)) (n j : ℕ) : ℕ × ℕ :=
  if j + 1 = n then k.getD kl (0, 0) else if j < kl then k.getD j (0, 0) else k.getD (j + 1) (0, 0)

/-- `keysLtK`'s comparison from position `i` on, on the permuted arrays' sizes `na`, `nb`. -/
def keysLtKGo (kl : ℕ) (a b : Array (ℕ × ℕ)) (na nb : ℕ) (i : ℕ) : Bool :=
  if _h : i < na ∧ i < nb then
    let x := pkey kl a na i
    let y := pkey kl b nb i
    if x.1 < y.1 then true else if x.1 > y.1 then false else if x.2 < y.2 then true else if x.2 > y.2 then false
    else keysLtKGo kl a b na nb (i + 1)
  else na < nb
  termination_by na - i

/-- `keysLtK` without building the permuted arrays. -/
def keysLtKF (kl : ℕ) (a b : Array (ℕ × ℕ)) : Bool :=
  keysLtKGo kl a b (if kl < a.size then a.size else a.size + 1) (if kl < b.size then b.size else b.size + 1) 0

theorem kl_go_iff (a b : Array (ℕ × ℕ)) (k : ℕ) : ∀ i, i + k = min a.size b.size →
    (keysLtF.go a b i = true ↔
      List.Lex (Prod.Lex (· < ·) (· < ·)) (a.toList.drop i) (b.toList.drop i)) := by
  induction k with
  | zero =>
    intro s hs
    have ha : (a.toList.drop s).length = a.size - s := by simp only [List.length_drop,
        Array.length_toList]
    have hb : (b.toList.drop s).length = b.size - s := by simp only [List.length_drop,
        Array.length_toList]
    rw [keysLtF.go, dite_eq_right_of_eq_false (eq_false (by (clear * - s a b hs; omega)))]
    cases hA : a.toList.drop s <;> cases hB : b.toList.drop s <;> simp only [hA, List.length_nil,
        hB, decide_eq_true_eq, List.not_lex_nil, iff_false, not_lt, ge_iff_le, List.length_cons,
        List.nil_lex_cons', iff_true, gt_iff_lt] at ha hb ⊢ <;> omega
  | succ k ih =>
    intro s hs
    have hsa : s < a.size := by (clear * - s a b k hs; omega)
    have hsb : s < b.size := by (clear * - s b a k hs hsa; omega)
    rw [keysLtF.go, dite_eq_left_of_eq_true (eq_true ⟨hsa, hsb⟩),
      List.drop_eq_getElem_cons (l := a.toList) (i := s) (by simpa using hsa),
      List.drop_eq_getElem_cons (l := b.toList) (i := s) (by simpa using hsb),
      List.cons_lex_cons_iff, ← ih (s + 1) (by (clear * - s k a b hs; omega))]
    simp only [Array.getElem_toList, Prod.lex_def]
    by_cases h1 : a[s].1 < b[s].1
    · simp only [h1, ↓reduceIte, true_or]
    by_cases h2 : a[s].1 > b[s].1
    · have hne : a[s] ≠ b[s] := fun e ↦ by rw [e] at h2; (clear * - a b k s hsa hsb h2; omega)
      simp only [h1, ↓reduceIte, gt_iff_lt, h2, Bool.false_eq_true, false_or, hne, false_and,
          or_false, false_iff, not_and, not_lt]; (clear * - a s hsa b hsb k h2; omega)
    by_cases h3 : a[s].2 < b[s].2
    · simp only [h1, ↓reduceIte, gt_iff_lt, h2, h3, and_true, false_or,
        true_iff]; (clear * - a s hsa b hsb k h1 h2; omega)
    by_cases h4 : a[s].2 > b[s].2
    · have hne : a[s] ≠ b[s] := fun e ↦ by rw [e] at h4; (clear * - a b k s hsa hsb h4; omega)
      simp only [h1, ↓reduceIte, gt_iff_lt, h2, h3, h4, Bool.false_eq_true, and_false, or_self, hne,
          false_and]
    have e : a[s] = b[s] := Prod.ext (by (clear * - a s hsa b hsb k h1 h2; omega)) (by (clear * - a s hsa b hsb k h3 h4; omega))
    simp only [e, lt_self_iff_false, ↓reduceIte, gt_iff_lt, and_false, or_self, true_and, false_or]

theorem keysLtF_eq : keysLtF = keysLt := by
  funext a b
  rw [Bool.eq_iff_iff, qs_keysLt_iff]
  simpa [keysLtF] using kl_go_iff a b (min a.size b.size) 0 (by (clear * - a b; omega))

/-- The permuted array of `keysLtK`. -/
theorem kl_perm_size (kl : ℕ) (k : Array (ℕ × ℕ)) :
    ((k.extract 0 kl ++ k.extract (kl + 1) k.size).push (k.getD kl (0, 0))).size =
      if kl < k.size then k.size else k.size + 1 := by
  simp only [Array.size_push, Array.size_append, Array.size_extract]
  split <;> omega

theorem kl_pkey (kl : ℕ) (k : Array (ℕ × ℕ)) (j : ℕ)
    (hj : j < ((k.extract 0 kl ++ k.extract (kl + 1) k.size).push (k.getD kl (0, 0))).size) :
    pkey kl k (if kl < k.size then k.size else k.size + 1) j =
      ((k.extract 0 kl ++ k.extract (kl + 1) k.size).push (k.getD kl (0, 0)))[j] := by
  have hA : (k.extract 0 kl ++ k.extract (kl + 1) k.size).size = min kl k.size + (k.size - (kl + 1)) := by
    simp only [Array.size_append, Array.size_extract]; (clear * - kl k j; omega)
  have hj' : j < (k.extract 0 kl ++ k.extract (kl + 1) k.size).size + 1 := by
    simpa only [Array.size_push] using hj
  unfold pkey
  rw [Array.getElem_push]
  have key : ∀ (hlt : j < (k.extract 0 kl ++ k.extract (kl + 1) k.size).size),
      (if j < kl then k.getD j (0, 0) else k.getD (j + 1) (0, 0)) =
        (k.extract 0 kl ++ k.extract (kl + 1) k.size)[j] := by
    intro hlt
    by_cases h2 : j < kl
    · rw [ite_eq_left h2, Array.getElem_append_left (by simp only [Array.size_extract]; (clear * - j kl k hA hlt h2; omega)),
        Array.getElem_extract, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by (clear * - j k kl hA hlt h2; omega))]
      simp only [Option.getD_some, zero_add]
    · rw [ite_eq_right h2, Array.getElem_append_right (by simp only [Array.size_extract]; (clear * - kl k j h2; omega)),
        Array.getElem_extract, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by (clear * - j k kl hA hlt h2; omega))]
      simp only [Option.getD_some, Array.size_extract]
      congr 1; (clear * - j kl k hA hlt h2; omega)
  by_cases hk : kl < k.size
  · simp only [hk, ite_true]
    by_cases h1 : j + 1 = k.size
    · rw [ite_eq_left h1, dite_eq_right_of_eq_false (eq_false (by (clear * - j k kl hA hk h1; omega)))]
    · rw [ite_eq_right h1, dite_eq_left_of_eq_true (eq_true (by (clear * - j k kl hA hj' hk h1; omega)))]; exact key (by (clear * - j k kl hA hj' hk h1; omega))
  · simp only [hk, ite_false]
    by_cases h1 : j + 1 = k.size + 1
    · rw [ite_eq_left h1, dite_eq_right_of_eq_false (eq_false (by (clear * - j k kl hA hk h1; omega)))]
    · rw [ite_eq_right h1, dite_eq_left_of_eq_true (eq_true (by (clear * - j k kl hA hj' hk h1; omega)))]; exact key (by (clear * - j k kl hA hj' hk h1; omega))

theorem kl_go_eq (kl : ℕ) (a b pa pb : Array (ℕ × ℕ)) (na nb : ℕ) (hna : pa.size = na) (hnb : pb.size = nb)
    (hpa : ∀ j (h : j < pa.size), pkey kl a na j = pa[j])
    (hpb : ∀ j (h : j < pb.size), pkey kl b nb j = pb[j]) (k : ℕ) :
    ∀ i, i + k = min na nb → keysLtKGo kl a b na nb i = keysLtF.go pa pb i := by
  induction k with
  | zero =>
    intro i hi
    rw [keysLtKGo, keysLtF.go, dite_eq_right_of_eq_false (eq_false (by (clear * - i na nb pa pb hi; omega))), dite_eq_right_of_eq_false (eq_false (by (clear * - i pa pb na nb hna hnb hi; omega))), hna, hnb]
  | succ k ih =>
    intro i hi
    rw [keysLtKGo, keysLtF.go, dite_eq_left_of_eq_true (eq_true (by (clear * - i na nb pa pb k hi; omega))), dite_eq_left_of_eq_true (eq_true (by (clear * - i pa pb na nb hna hnb k hi; omega))), ih (i + 1) (by (clear * - i k na nb pa pb hi; omega)),
      hpa i (by (clear * - i pa pb na nb hna k hi; omega)), hpb i (by (clear * - i pb pa na nb hnb k hi; omega))]

theorem keysLtKF_eq (kl : ℕ) : keysLtKF kl = keysLtK kl := by
  funext a b
  unfold keysLtKF keysLtK
  simp only
  rw [← keysLtF_eq, keysLtF]
  exact kl_go_eq kl a b _ _ _ _ (kl_perm_size kl a) (kl_perm_size kl b) (kl_pkey kl a) (kl_pkey kl b) _ 0
    (Nat.zero_add _)

def mergeAtomsF (kl : ℕ) (as : Array Atom) : Array Atom := Id.run do
  let srt := as.qsort fun a b ↦ keysLtKF kl a.keys b.keys
  let mut m1 : Array Atom := #[]
  for a in srt do
    match m1.back? with
    | some b =>
      if b.keys == a.keys then m1 := m1.modify (m1.size - 1) fun b ↦ { b with w := b.w + a.w }
      else m1 := m1.push a
    | none => m1 := m1.push a
  let m1f := m1.filter fun a ↦ !(a.w == 0)
  let without (k : Array (ℕ × ℕ)) : Array (ℕ × ℕ) := k.extract 0 kl ++ k.extract (kl + 1) k.size
  let mut m2 : Array Atom := #[]
  for a in m1f do
    match m2.back? with
    | some b =>
      let mb := (b.keys.getD kl (0, 0)).2
      let ma := (a.keys.getD kl (0, 0)).2
      if without b.keys == without a.keys && b.w == a.w && mb &&& ma == 0 then
        m2 := m2.modify (m2.size - 1) fun b ↦ { b with keys := b.keys.set! kl (1, mb ||| ma) }
      else m2 := m2.push a
    | none => m2 := m2.push a
  return m2.qsort fun a b ↦ keysLtF a.keys b.keys

theorem mergeAtomsF_eq : mergeAtomsF = mergeAtoms := by
  funext kl as
  unfold mergeAtomsF mergeAtoms
  rw [keysLtKF_eq, keysLtF_eq]
  rfl

open private Array.qpartition.loop from Init.Data.Array.QSort.Basic
open private Array.qsort.sort from Init.Data.Array.QSort.Basic


theorem qn_map_swap {α β : Type} {n : ℕ} (f : α → β) (v : Vector α n) (i k : ℕ) (hi : i < n) (hk : k < n) :
    (v.swap i k hi hk).map f = (v.map f).swap i k hi hk := by
  ext j hj
  simp only [Vector.getElem_map, Vector.getElem_swap]
  split_ifs <;> rfl

theorem qn_loop_map {α β : Type} {n : ℕ} (f : α → β) (lt : α → α → Bool) (lt' : β → β → Bool)
    (h : ∀ a b, lt' (f a) (f b) = lt a b) (lo hi : ℕ) (hhi : hi < n) (pivot : α)
    (as : Vector α n) (i k : ℕ) (ilo : lo ≤ i) (ik : i ≤ k) (w : k ≤ hi) :
    Array.qpartition.loop lt' lo hi hhi (f pivot) (as.map f) i k ilo ik w =
      ((Array.qpartition.loop lt lo hi hhi pivot as i k ilo ik w).1,
        (Array.qpartition.loop lt lo hi hhi pivot as i k ilo ik w).2.map f) := by
  rw [Array.qpartition.loop.eq_def, Array.qpartition.loop.eq_def lt]
  by_cases hk : k < hi
  · rw [dite_eq_left hk, dite_eq_left hk, Vector.getElem_map, h]
    by_cases hl : lt as[k] pivot = true
    · rw [ite_eq_left hl, ite_eq_left hl, ← qn_map_swap]
      exact qn_loop_map f lt lt' h lo hi hhi pivot _ (i + 1) (k + 1) _ _ _
    · rw [ite_eq_right hl, ite_eq_right hl]
      exact qn_loop_map f lt lt' h lo hi hhi pivot as i (k + 1) _ _ _
  · rw [dite_eq_right hk, dite_eq_right hk, ← qn_map_swap]
termination_by hi - k

theorem qn_qpartition_map {α β : Type} {n : ℕ} (f : α → β) (lt : α → α → Bool) (lt' : β → β → Bool)
    (h : ∀ a b, lt' (f a) (f b) = lt a b) (as : Vector α n) (lo hi : ℕ)
    (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n) :
    Array.qpartition (as.map f) lt' lo hi w hlo hhi =
      ((Array.qpartition as lt lo hi w hlo hhi).1, (Array.qpartition as lt lo hi w hlo hhi).2.map f) := by
  unfold Array.qpartition
  dsimp only
  have e : ∀ (c : Prop) [Decidable c] (i k : ℕ) (hi' : i < n) (hk : k < n) (v : Vector α n),
      (if c then (v.map f).swap i k hi' hk else v.map f) = (if c then v.swap i k hi' hk else v).map f := by
    intro c _ i k hi' hk v
    split_ifs
    · rw [qn_map_swap]
    · rfl
  simp only [Vector.getElem_map, h, e]
  rw [qn_loop_map f lt lt' h]

theorem qn_sort_map {α β : Type} (f : α → β) (lt : α → α → Bool) (lt' : β → β → Bool)
    (h : ∀ a b, lt' (f a) (f b) = lt a b) {n : ℕ} (as : Vector α n) (lo hi : ℕ) (w : lo ≤ hi)
    (hlo : lo < n) (hhi : hi < n) :
    Array.qsort.sort lt' (as.map f) lo hi w hlo hhi = (Array.qsort.sort lt as lo hi w hlo hhi).map f := by
  rw [Array.qsort.sort.eq_def, Array.qsort.sort.eq_def lt]
  by_cases h₁ : lo < hi
  · rw [dite_eq_left h₁, dite_eq_left h₁]
    rw [qn_qpartition_map f lt lt' h]
    generalize Array.qpartition as lt lo hi _ _ _ = r
    obtain ⟨⟨mid, hmid⟩, b⟩ := r
    dsimp only
    by_cases h₂ : mid ≥ hi
    · rw [dite_eq_left h₂, dite_eq_left h₂]
    · rw [dite_eq_right h₂, dite_eq_right h₂, qn_sort_map f lt lt' h b lo mid,
        qn_sort_map f lt lt' h _ (mid + 1) hi]
  · rw [dite_eq_right h₁, dite_eq_right h₁]
termination_by hi - lo

theorem qn_sort_map_toArray {α β : Type} (f : α → β) (lt : α → α → Bool) (lt' : β → β → Bool)
    (h : ∀ a b, lt' (f a) (f b) = lt a b) {n n' : ℕ} (v : Vector α n) (u : Vector β n')
    (lo hi lo' hi' : ℕ) (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n) (w' : lo' ≤ hi') (hlo' : lo' < n')
    (hhi' : hi' < n') (el : lo' = lo) (eh : hi' = hi) (eu : u.toArray = v.toArray.map f) :
    (Array.qsort.sort lt' u lo' hi' w' hlo' hhi').toArray =
      (Array.qsort.sort lt v lo hi w hlo hhi).toArray.map f := by
  have hn : n' = n := by rw [← u.size_toArray, eu, Array.size_map, v.size_toArray]
  subst hn el eh
  have : u = v.map f := Vector.toArray_inj.mp (by rw [eu, Vector.toArray_map])
  subst this
  rw [qn_sort_map f lt lt' h, Vector.toArray_map]

theorem qn_qsort_map {α β : Type} (xs : Array α) (f : α → β) (lt : α → α → Bool) (lt' : β → β → Bool)
    (h : ∀ a b, lt' (f a) (f b) = lt a b) : (xs.map f).qsort lt' = (xs.qsort lt).map f := by
  unfold Array.qsort
  by_cases h0 : xs.size = 0
  · have h0' : (xs.map f).size = 0 := by rw [Array.size_map, h0]
    rw [dite_eq_left h0, dite_eq_left h0']
  · have h0' : ¬ (xs.map f).size = 0 := by rw [Array.size_map]; exact h0
    rw [dite_eq_right h0, dite_eq_right h0']
    exact qn_sort_map_toArray f lt lt' h _ _ _ _ _ _ _ _ _ _ _ _ (by rw [Array.size_map])
      (by rw [Array.size_map]) rfl

theorem qn_qsort_map_mem {α β : Type} (xs : Array α) (f : α → β) (lt : α → α → Bool)
    (lt' : β → β → Bool) (h : ∀ a ∈ xs, ∀ b ∈ xs, lt' (f a) (f b) = lt a b) :
    (xs.map f).qsort lt' = (xs.qsort lt).map f := by
  have e1 : xs.map f = xs.attach.map (fun a ↦ f a.1) := (Array.attach_map_val xs f).symm
  have e2 : xs.qsort lt = (xs.attach.map Subtype.val).qsort lt := by rw [Array.attach_map_subtype_val]
  rw [e1, qn_qsort_map xs.attach (fun a ↦ f a.1) (fun a b ↦ lt a.1 b.1) lt' (fun a b ↦ h _ a.2 _ b.2), e2,
    qn_qsort_map xs.attach Subtype.val (fun a b ↦ lt a.1 b.1) lt (fun _ _ ↦ rfl), Array.map_map]
  rfl

theorem qn_mixed (x y i j N : ℕ) (hi : i < N) (hj : j < N) :
    x * N + i < y * N + j ↔ x < y ∨ (x = y ∧ i < j) := by
  rcases lt_trichotomy x y with hxy | rfl | hxy
  · have : (x + 1) * N ≤ y * N := Nat.mul_le_mul_right _ hxy
    constructor
    · intro; exact Or.inl hxy
    · intro; rw [Nat.succ_mul] at this; (clear * - x N i y j hi this; omega)
  · (clear * - x N i j; omega)
  · have : (y + 1) * N ≤ x * N := Nat.mul_le_mul_right _ hxy
    rw [Nat.succ_mul] at this
    constructor
    · intro; omega
    · rintro (h | ⟨h, _⟩) <;> (clear * - x N i y j hxy h; omega)

theorem qn_foldl_max (g : ℕ → ℕ) (l : List ℕ) (m : ℕ) :
    m ≤ l.foldl (fun m i ↦ max m (g i)) m ∧ ∀ i ∈ l, g i ≤ l.foldl (fun m i ↦ max m (g i)) m := by
  induction l generalizing m with
  | nil => simp only [List.foldl_nil, Std.le_refl, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_self]
  | cons a t ih =>
    obtain ⟨h1, h2⟩ := ih (max m (g a))
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    exact ⟨le_trans (le_max_left _ _) h1, le_trans (le_max_right _ _) h1, h2⟩

theorem qn_mixed_eq (x y i j N : ℕ) (hi : i < N) (hj : j < N) :
    x * N + i = y * N + j ↔ x = y ∧ i = j := by
  constructor
  · intro h
    have h1 := (qn_mixed x y i j N hi hj).not.mp (by (clear * - x N i y j h; omega))
    have h2 := (qn_mixed y x j i N hj hi).not.mp (by (clear * - y N j x i h; omega))
    rcases lt_trichotomy x y with hxy | rfl | hxy
    · exact absurd (Or.inl hxy) h1
    · (clear * - x i j N h; omega)
    · exact absurd (Or.inl hxy) h2
  · rintro ⟨rfl, rfl⟩; rfl

theorem qn_pack_lt (a b : ℕ × ℕ) (i j B N : ℕ) (ha2 : a.2 < B) (hb2 : b.2 < B) (hi : i < N) (hj : j < N) :
    decide ((a.1 * B + a.2) * N + i < (b.1 * B + b.2) * N + j) = (keyLt a b || (a == b && i < j)) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, qn_mixed _ _ _ _ _ hi hj, qn_mixed _ _ _ _ _ ha2 hb2,
    qn_mixed_eq _ _ _ _ _ ha2 hb2]
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  simp only [keyLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Prod.mk.injEq]

/-! ### Packed sorts (one `Nat` comparison per step when all key arrays have one size) -/

/-- A key array in `keysLtK kl`'s order as one number: digits `p.1·B1 + p.2` in base `B2`, most significant first. -/
def packK (kl B1 B2 : ℕ) (k : Array (ℕ × ℕ)) : ℕ :=
  let n := if kl < k.size then k.size else k.size + 1
  (List.range n).foldl (fun acc j ↦ let p := pkey kl k n j; acc * B2 + (p.1 * B1 + p.2)) 0

/-- A key array in `keysLt`'s order as one number. -/
def packL (B1 B2 : ℕ) (k : Array (ℕ × ℕ)) : ℕ :=
  k.foldl (fun acc p ↦ acc * B2 + (p.1 * B1 + p.2)) 0

/-- The digit bounds of a set of atoms: `B1` above every second component, `B2` above every digit. -/
def keyBounds (as : Array Atom) : ℕ × ℕ :=
  let B1 := as.foldl (fun m a ↦ a.keys.foldl (fun m p ↦ max m p.2) m) 0 + 1
  (B1, (as.foldl (fun m a ↦ a.keys.foldl (fun m p ↦ max m p.1) m) 0 + 1) * B1)

/-- `qsort` by `keysLtK kl` on the keys, packed when all key arrays have the first one's size. -/
def sortKF (kl : ℕ) (as : Array Atom) : Array Atom :=
  let kb := keyBounds as
  if as.all (·.keys.size == (as.getD 0 default).keys.size) then
    ((as.map fun a ↦ (packK kl kb.1 kb.2 a.keys, a)).qsort (fun x y ↦ x.1 < y.1)).map (·.2)
  else as.qsort fun a b ↦ keysLtKF kl a.keys b.keys

/-- `qsort` by `keysLt` on the keys, packed when all key arrays have the first one's size. -/
def sortLF (as : Array Atom) : Array Atom :=
  let kb := keyBounds as
  if as.all (·.keys.size == (as.getD 0 default).keys.size) then
    ((as.map fun a ↦ (packL kb.1 kb.2 a.keys, a)).qsort (fun x y ↦ x.1 < y.1)).map (·.2)
  else as.qsort fun a b ↦ keysLtF a.keys b.keys

/-- Base-`B2` numbers of digit sequences `p.1·B1 + p.2` (same length, `p.2 < B1`, digits `< B2`) compare as the
sequences compare in `List.Lex (Prod.Lex (· < ·) (· < ·))`. -/
theorem qn2_foldl_lt (B1 B2 : ℕ) (l1 l2 : List (ℕ × ℕ)) (hlen : l1.length = l2.length)
    (h1 : ∀ p ∈ l1, p.2 < B1 ∧ p.1 * B1 + p.2 < B2) (h2 : ∀ p ∈ l2, p.2 < B1 ∧ p.1 * B1 + p.2 < B2)
    (acc1 acc2 : ℕ) :
    l1.foldl (fun acc p ↦ acc * B2 + (p.1 * B1 + p.2)) acc1 <
        l2.foldl (fun acc p ↦ acc * B2 + (p.1 * B1 + p.2)) acc2 ↔
      acc1 < acc2 ∨ (acc1 = acc2 ∧ List.Lex (Prod.Lex (· < ·) (· < ·)) l1 l2) := by
  induction l1 generalizing l2 acc1 acc2 with
  | nil =>
    cases l2 with
    | nil => simp only [List.foldl_nil, List.not_lex_nil, and_false, or_false]
    | cons _ _ => simp only [List.length_nil, List.length_cons, Nat.right_eq_add,
        Nat.add_eq_zero_iff, List.length_eq_zero_iff, one_ne_zero, and_false] at hlen
  | cons p t ih =>
    cases l2 with
    | nil => simp only [List.length_cons, List.length_nil, Nat.add_eq_zero_iff,
        List.length_eq_zero_iff, one_ne_zero, and_false] at hlen
    | cons q u =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.mem_cons, forall_eq_or_imp] at h1 h2
      rw [List.foldl_cons, List.foldl_cons, ih u hlen h1.2 h2.2, qn_mixed _ _ _ _ _ h1.1.2 h2.1.2,
        qn_mixed_eq _ _ _ _ _ h1.1.2 h2.1.2, List.cons_lex_cons_iff,
        qn_mixed _ _ _ _ _ h1.1.1 h2.1.1, qn_mixed_eq _ _ _ _ _ h1.1.1 h2.1.1, Prod.lex_def, Prod.ext_iff]
      constructor
      · rintro ((h | ⟨rfl, h⟩) | ⟨⟨rfl, h⟩, h'⟩)
        · exact Or.inl h
        · exact Or.inr ⟨rfl, Or.inl h⟩
        · exact Or.inr ⟨rfl, Or.inr ⟨h, h'⟩⟩
      · rintro (h | ⟨rfl, h | ⟨h, h'⟩⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr ⟨rfl, h⟩)
        · exact Or.inr ⟨⟨rfl, h⟩, h'⟩

theorem qn2_foldl_max {γ : Type} (g : γ → ℕ) (l : List γ) (m : ℕ) :
    m ≤ l.foldl (fun m p ↦ max m (g p)) m ∧ ∀ p ∈ l, g p ≤ l.foldl (fun m p ↦ max m (g p)) m := by
  induction l generalizing m with
  | nil => simp only [List.foldl_nil, Std.le_refl, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_self]
  | cons a t ih =>
    obtain ⟨h1, h2⟩ := ih (max m (g a))
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    exact ⟨le_trans (le_max_left _ _) h1, le_trans (le_max_right _ _) h1, h2⟩

theorem qn2_foldl2_max (g : ℕ × ℕ → ℕ) (l : List Atom) (m : ℕ) :
    m ≤ l.foldl (fun m a ↦ a.keys.foldl (fun m p ↦ max m (g p)) m) m ∧
      ∀ a ∈ l, ∀ p ∈ a.keys, g p ≤ l.foldl (fun m a ↦ a.keys.foldl (fun m p ↦ max m (g p)) m) m := by
  induction l generalizing m with
  | nil => simp only [List.foldl_nil, Std.le_refl, List.not_mem_nil, Prod.forall,
      IsEmpty.forall_iff, implies_true, and_self]
  | cons a t ih =>
    have hin := qn2_foldl_max g a.keys.toList m
    rw [Array.foldl_toList] at hin
    obtain ⟨h1, h2⟩ := ih (a.keys.foldl (fun m p ↦ max m (g p)) m)
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    exact ⟨le_trans hin.1 h1, fun p hp ↦ le_trans (hin.2 p (Array.mem_toList_iff.mpr hp)) h1, h2⟩

/-- Every key of every atom satisfies `keyBounds`. -/
theorem qn2_keyBounds (as : Array Atom) (a : Atom) (ha : a ∈ as) (p : ℕ × ℕ) (hp : p ∈ a.keys) :
    p.2 < (keyBounds as).1 ∧ p.1 * (keyBounds as).1 + p.2 < (keyBounds as).2 := by
  have h1 := (qn2_foldl2_max (fun p ↦ p.2) as.toList 0).2 a (Array.mem_toList_iff.mpr ha) p hp
  have h2 := (qn2_foldl2_max (fun p ↦ p.1) as.toList 0).2 a (Array.mem_toList_iff.mpr ha) p hp
  simp only [Array.foldl_toList] at h1 h2
  unfold keyBounds
  dsimp only
  generalize as.foldl (fun m a ↦ a.keys.foldl (fun m p ↦ max m p.2) m) 0 = M1 at h1 ⊢
  generalize as.foldl (fun m a ↦ a.keys.foldl (fun m p ↦ max m p.1) m) 0 = M2 at h2 ⊢
  refine ⟨by (clear * - p M1 h1 M2; omega), ?_⟩
  have : (p.1 + 1) * (M1 + 1) ≤ (M2 + 1) * (M1 + 1) := Nat.mul_le_mul_right _ (by (clear * - p M2 M1 h2; omega))
  rw [Nat.succ_mul] at this
  (clear * - p M1 M2 h1 this; omega)

theorem qn2_keyBounds_zero (as : Array Atom) :
    (0, 0).2 < (keyBounds as).1 ∧ (0, 0).1 * (keyBounds as).1 + (0, 0).2 < (keyBounds as).2 := by
  unfold keyBounds
  dsimp only
  refine ⟨by (clear * - as; omega), ?_⟩
  simp only [Nat.zero_mul, Nat.add_zero]
  exact Nat.mul_pos (by (clear * - as; omega)) (by (clear * - as; omega))

theorem qn2_getD_bound (as : Array Atom) (a : Atom) (ha : a ∈ as) (i : ℕ) :
    (a.keys.getD i (0, 0)).2 < (keyBounds as).1 ∧
      (a.keys.getD i (0, 0)).1 * (keyBounds as).1 + (a.keys.getD i (0, 0)).2 < (keyBounds as).2 := by
  rw [Array.getD_eq_getD_getElem?]
  by_cases hi : i < a.keys.size
  · rw [Array.getElem?_eq_getElem hi, Option.getD_some]
    exact qn2_keyBounds as a ha _ (Array.getElem_mem hi)
  · rw [Array.getElem?_eq_none (by (clear * - a i hi; omega)), Option.getD_none]
    exact qn2_keyBounds_zero as

theorem qn2_all_size (as : Array Atom) (h : as.all (·.keys.size == (as.getD 0 default).keys.size) = true) :
    ∀ a ∈ as, a.keys.size = (as.getD 0 default).keys.size := by
  intro a ha
  have := Array.all_eq_true_iff_forall_mem.mp h a ha
  simpa using this

theorem qn2_packL_lt (as : Array Atom) (a b : Atom) (ha : a ∈ as) (hb : b ∈ as)
    (hs : a.keys.size = b.keys.size) :
    decide (packL (keyBounds as).1 (keyBounds as).2 a.keys < packL (keyBounds as).1 (keyBounds as).2 b.keys) =
      keysLt a.keys b.keys := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, qs_keysLt_iff]
  unfold packL
  rw [← Array.foldl_toList, ← Array.foldl_toList,
    qn2_foldl_lt _ _ _ _ (by simpa using hs) (fun p hp ↦ qn2_keyBounds as a ha p (Array.mem_toList_iff.mp hp))
      (fun p hp ↦ qn2_keyBounds as b hb p (Array.mem_toList_iff.mp hp))]
  simp only [lt_self_iff_false, true_and, false_or]

/-- `packK` is `packL`'s fold over `keysLtK`'s permuted array. -/
theorem qn2_packK_eq (kl B1 B2 : ℕ) (k : Array (ℕ × ℕ)) :
    packK kl B1 B2 k = ((k.extract 0 kl ++ k.extract (kl + 1) k.size).push (k.getD kl (0, 0))).toList.foldl
      (fun acc p ↦ acc * B2 + (p.1 * B1 + p.2)) 0 := by
  unfold packK
  dsimp only
  have e : (List.range (if kl < k.size then k.size else k.size + 1)).map
      (pkey kl k (if kl < k.size then k.size else k.size + 1)) =
      ((k.extract 0 kl ++ k.extract (kl + 1) k.size).push (k.getD kl (0, 0))).toList := by
    apply List.ext_getElem
    · rw [List.length_map, List.length_range, Array.length_toList, kl_perm_size]
    · intro j h1 h2
      rw [List.getElem_map, List.getElem_range, Array.getElem_toList]
      exact kl_pkey kl k j (by rw [← Array.length_toList]; exact h2)
  rw [← e, List.foldl_map]

theorem qn2_pkey_bound (as : Array Atom) (a : Atom) (ha : a ∈ as) (kl n j : ℕ) :
    (pkey kl a.keys n j).2 < (keyBounds as).1 ∧
      (pkey kl a.keys n j).1 * (keyBounds as).1 + (pkey kl a.keys n j).2 < (keyBounds as).2 := by
  unfold pkey
  split_ifs <;> exact qn2_getD_bound as a ha _

theorem qn2_packK_lt (kl : ℕ) (as : Array Atom) (a b : Atom) (ha : a ∈ as) (hb : b ∈ as)
    (hs : a.keys.size = b.keys.size) :
    decide (packK kl (keyBounds as).1 (keyBounds as).2 a.keys <
        packK kl (keyBounds as).1 (keyBounds as).2 b.keys) = keysLtK kl a.keys b.keys := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  unfold keysLtK
  dsimp only
  rw [qs_keysLt_iff, qn2_packK_eq, qn2_packK_eq, qn2_foldl_lt]
  · simp only [lt_self_iff_false, Array.getD_eq_getD_getElem?, Array.push_append,
      Array.toList_append, Array.toList_extract, List.extract_eq_take_drop, tsub_zero,
      List.drop_zero, Array.toList_push, true_and, false_or]
  · rw [Array.length_toList, Array.length_toList, kl_perm_size, kl_perm_size, hs]
  all_goals
    intro p hp
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    rw [Array.getElem_toList, ← kl_pkey _ _ _ (by rw [← Array.length_toList]; exact hj)]
    exact qn2_pkey_bound as _ (by assumption) _ _ _

theorem sortKF_eq (kl : ℕ) (as : Array Atom) : sortKF kl as = as.qsort fun a b ↦ keysLtK kl a.keys b.keys := by
  unfold sortKF
  dsimp only
  split_ifs with h
  · rw [qn_qsort_map_mem as _ (fun a b ↦ keysLtK kl a.keys b.keys) _ ?_, Array.map_map]
    · exact Array.map_id'' (fun _ ↦ rfl) _
    · intro a ha b hb
      have hs := qn2_all_size as h
      exact qn2_packK_lt kl as a b ha hb ((hs a ha).trans (hs b hb).symm)
  · rw [keysLtKF_eq]

theorem sortLF_eq (as : Array Atom) : sortLF as = as.qsort fun a b ↦ keysLt a.keys b.keys := by
  unfold sortLF
  dsimp only
  split_ifs with h
  · rw [qn_qsort_map_mem as _ (fun a b ↦ keysLt a.keys b.keys) _ ?_, Array.map_map]
    · exact Array.map_id'' (fun _ ↦ rfl) _
    · intro a ha b hb
      have hs := qn2_all_size as h
      exact qn2_packL_lt as a b ha hb ((hs a ha).trans (hs b hb).symm)
  · rw [keysLtF_eq]

def mergeAtomsF2 (kl : ℕ) (as : Array Atom) : Array Atom := Id.run do
  let srt := sortKF kl as
  let mut m1 : Array Atom := #[]
  for a in srt do
    match m1.back? with
    | some b =>
      if b.keys == a.keys then m1 := m1.modify (m1.size - 1) fun b ↦ { b with w := b.w + a.w }
      else m1 := m1.push a
    | none => m1 := m1.push a
  let m1f := m1.filter fun a ↦ !(a.w == 0)
  let without (k : Array (ℕ × ℕ)) : Array (ℕ × ℕ) := k.extract 0 kl ++ k.extract (kl + 1) k.size
  let mut m2 : Array Atom := #[]
  for a in m1f do
    match m2.back? with
    | some b =>
      let mb := (b.keys.getD kl (0, 0)).2
      let ma := (a.keys.getD kl (0, 0)).2
      if without b.keys == without a.keys && b.w == a.w && mb &&& ma == 0 then
        m2 := m2.modify (m2.size - 1) fun b ↦ { b with keys := b.keys.set! kl (1, mb ||| ma) }
      else m2 := m2.push a
    | none => m2 := m2.push a
  return sortLF m2

theorem mergeAtomsF2_eq : mergeAtomsF2 = mergeAtoms := by
  funext kl as
  unfold mergeAtomsF2 mergeAtoms
  rw [sortKF_eq]
  simp only [sortLF_eq]
  rfl


/-! ## The greedy code -/

/-- The number of distinct nontrivial level-`L` keys among `ix`. -/
def distinctNT (as : Array Atom) (L : ℕ) (ix : Array ℕ) : ℕ :=
  (ix.foldl (fun (h : Std.HashSet (ℕ × ℕ)) i ↦ let k := keyAt as L i; if k.1 != 0 then h.insert k else h) {}).size

/-- `sortAt` on packed keys `(k.1·B + k.2)·N + i` (`B`, `N` above every key component and index): one `Nat`
comparison per step. -/
def sortAtF (as : Array Atom) (L : ℕ) (ix : Array ℕ) : Array ℕ :=
  let B := ix.foldl (fun m i ↦ max m (max (keyAt as L i).1 (keyAt as L i).2)) 0 + 1
  let N := ix.foldl (fun m i ↦ max m i) 0 + 1
  ((ix.map fun i ↦ ((((keyAt as L i).1 * B + (keyAt as L i).2) * N + i), i)).qsort
    (fun x y ↦ x.1 < y.1)).map (·.2)


theorem sortAtF_eq : sortAtF = sortAt := by
  funext as L ix
  unfold sortAtF sortAt
  dsimp only
  rw [qn_qsort_map_mem ix _ (fun i j ↦ keyLt (keyAt as L i) (keyAt as L j) ||
    (keyAt as L i == keyAt as L j && decide (i < j))) _ ?_, Array.map_map]
  · exact Array.map_id'' (fun _ ↦ rfl) _
  · intro a ha b hb
    have hB := (qn_foldl_max (fun i ↦ max (keyAt as L i).1 (keyAt as L i).2) ix.toList 0).2
    have hN := (qn_foldl_max (fun i ↦ i) ix.toList 0).2
    simp only [Array.foldl_toList] at hB hN
    have hBa := hB a (Array.mem_toList_iff.mpr ha)
    have hBb := hB b (Array.mem_toList_iff.mpr hb)
    have hNa := hN a (Array.mem_toList_iff.mpr ha)
    have hNb := hN b (Array.mem_toList_iff.mpr hb)
    exact qn_pack_lt _ _ _ _ _ _ (by (clear * - as L a ix b hBa; omega)) (by (clear * - as L b ix a hBb; omega)) (by (clear * - a ix as L b hNa; omega)) (by (clear * - b ix as L a hNb; omega))

/-- `bestLevel`, counting each level's distinct nontrivial keys by a hash set and building the chosen level's runs
only. -/
def bestLevelF (as : Array Atom) (ix : Array ℕ) (levels : List ℕ) : ℕ × Array ((ℕ × ℕ) × Array ℕ) :=
  let L := (levels.foldl (fun (acc : ℕ × ℕ) L ↦
    let c := distinctNT as L ix
    if acc.2 ≤ c then acc else (L, c)) (0, ix.size + 1)).1
  (L, if levels.isEmpty then #[] else runsAt as L (sortAtF as L ix))

/-- Runs' keys inherit any pairwise relation of the input's keys. -/
theorem gg_runs_pairwise (as : Array Atom) (L : ℕ) (xs : Array ℕ) (R : ℕ × ℕ → ℕ × ℕ → Prop)
    (hs : xs.toList.Pairwise fun a b ↦ R (keyAt as L a) (keyAt as L b)) :
    ((runsAt as L xs).toList.map (·.1)).Pairwise R := by
  obtain ⟨h1, h2, -⟩ := greedy_runsAt_spec as L xs
  rw [← h1, List.pairwise_flatten, List.pairwise_map] at hs
  rw [List.pairwise_map]
  refine hs.2.imp_of_mem fun {r r'} hr hr' h ↦ ?_
  obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ (h2 r hr).1
  obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil _ (h2 r' hr').1
  have := h i hi j hj
  rwa [(h2 r hr).2 i hi, (h2 r' hr').2 j hj] at this

/-- A key list sorted (non-strictly) with consecutive entries distinct has no duplicates. -/
theorem gg_nodup (l : List (ℕ × ℕ)) (h1 : l.Pairwise fun a b ↦ keyLt b a = false) (h3 : greedy_adj l) :
    l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x l ih =>
    rw [List.pairwise_cons] at h1
    refine List.nodup_cons.2 ⟨?_, ih h1.2 (by cases l with | nil => trivial | cons y l => exact h3.2)⟩
    cases l with
    | nil => simp only [List.not_mem_nil, not_false_eq_true]
    | cons y l =>
      intro hx
      rcases List.mem_cons.1 hx with e | hx
      · exact h3.1 e
      · have a1 := (List.pairwise_cons.1 h1.2).1 x hx
        have a2 := h1.1 y List.mem_cons_self
        apply h3.1
        simp only [keyLt, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not,
          beq_eq_false_iff_ne, ne_eq] at a1 a2
        ext <;> (clear * - x y a1 a2; omega)

theorem gg_runs_keys_nodup (as : Array Atom) (L : ℕ) (ix : Array ℕ) :
    ((runsAt as L (sortAt as L ix)).toList.map (·.1)).Nodup :=
  gg_nodup _ (gg_runs_pairwise as L _ _ (greedy_sortAt_sorted as L ix))
    (greedy_runsAt_spec as L (sortAt as L ix)).2.2

theorem gg_runs_keys_mem (as : Array Atom) (L : ℕ) (xs : Array ℕ) (k : ℕ × ℕ) :
    k ∈ (runsAt as L xs).toList.map (·.1) ↔ ∃ i ∈ xs.toList, keyAt as L i = k := by
  obtain ⟨h1, h2, -⟩ := greedy_runsAt_spec as L xs
  constructor
  · intro hk
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hk
    obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ (h2 r hr).1
    refine ⟨i, ?_, (h2 r hr).2 i hi⟩
    rw [← h1]
    exact List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨r, hr, rfl⟩, hi⟩
  · rintro ⟨i, hi, rfl⟩
    rw [← h1] at hi
    obtain ⟨l, hl, hil⟩ := List.mem_flatten.1 hi
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hl
    rw [(h2 r hr).2 i hil]
    exact List.mem_map.2 ⟨r, hr, rfl⟩

theorem gg_hs_mem (as : Array Atom) (L : ℕ) (l : List ℕ) (h : Std.HashSet (ℕ × ℕ)) (k : ℕ × ℕ) :
    k ∈ l.foldl (fun (h : Std.HashSet (ℕ × ℕ)) i ↦ let k := keyAt as L i; if k.1 != 0 then h.insert k else h) h ↔
      k ∈ h ∨ (k.1 ≠ 0 ∧ ∃ i ∈ l, keyAt as L i = k) := by
  induction l generalizing h with
  | nil => simp only [bne_iff_ne, ne_eq, ite_not, List.foldl_nil, List.not_mem_nil, false_and,
      exists_const, and_false, or_false]
  | cons j l ih =>
    rw [List.foldl_cons, ih]
    dsimp only
    split_ifs with hc
    · rw [Std.HashSet.mem_insert]
      simp only [bne_iff_ne, ne_eq, beq_iff_eq, List.mem_cons] at hc ⊢
      constructor
      · rintro ((rfl | h1) | ⟨h1, i, h2, h3⟩)
        · exact Or.inr ⟨hc, j, Or.inl rfl, rfl⟩
        · exact Or.inl h1
        · exact Or.inr ⟨h1, i, Or.inr h2, h3⟩
      · rintro (h1 | ⟨h1, i, (rfl | h2), h3⟩)
        · exact Or.inl (Or.inr h1)
        · exact Or.inl (Or.inl h3)
        · exact Or.inr ⟨h1, i, h2, h3⟩
    · simp only [bne_iff_ne, ne_eq, not_not, List.mem_cons] at hc ⊢
      constructor
      · rintro (h1 | ⟨h1, i, h2, h3⟩)
        · exact Or.inl h1
        · exact Or.inr ⟨h1, i, Or.inr h2, h3⟩
      · rintro (h1 | ⟨h1, i, (rfl | h2), h3⟩)
        · exact Or.inl h1
        · exact absurd (h3 ▸ hc) h1
        · exact Or.inr ⟨h1, i, h2, h3⟩

/-- **The number of nontrivial runs is the number of distinct nontrivial keys.** -/
theorem gg_count (as : Array Atom) (L : ℕ) (ix : Array ℕ) :
    ((runsAt as L (sortAt as L ix)).filter fun r ↦ r.1.1 != 0).size = distinctNT as L ix := by
  unfold distinctNT
  rw [← Std.HashSet.length_toList, ← Array.foldl_toList, ← Array.length_toList, Array.toList_filter]
  have hnd : (((runsAt as L (sortAt as L ix)).toList.map (·.1)).filter fun k ↦ k.1 != 0).Nodup :=
    (gg_runs_keys_nodup as L ix).filter _
  have hnd2 := (Std.HashSet.distinct_toList (m := ix.toList.foldl
    (fun (h : Std.HashSet (ℕ × ℕ)) i ↦ let k := keyAt as L i; if k.1 != 0 then h.insert k else h) {}))
  have hnd2' : (ix.toList.foldl
      (fun (h : Std.HashSet (ℕ × ℕ)) i ↦ let k := keyAt as L i; if k.1 != 0 then h.insert k else h) {}).toList.Nodup :=
    hnd2.imp fun {a b} h e ↦ by simp only [e, BEq.rfl, Bool.true_eq_false] at h
  have hp := (List.perm_ext_iff_of_nodup hnd hnd2').2 fun k ↦ by
    rw [List.mem_filter, gg_runs_keys_mem, Std.HashSet.mem_toList, gg_hs_mem]
    simp only [Std.HashSet.not_mem_empty, false_or, bne_iff_ne, ne_eq]
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, h⟩
      exact ⟨h, i, (greedy_sortAt_perm as L ix).mem_iff.1 hi, rfl⟩
    · rintro ⟨h, i, hi, rfl⟩
      exact ⟨⟨i, (greedy_sortAt_perm as L ix).mem_iff.2 hi, rfl⟩, h⟩
  rw [← hp.length_eq, List.filter_map, List.length_map]
  rfl

theorem gg_fold (as : Array Atom) (ix : Array ℕ) (d : ℕ → ℕ) (l : List ℕ) :
    ∀ acc : ℕ × Array ((ℕ × ℕ) × Array ℕ) × ℕ, acc.2.1 = runsAt as acc.1 (sortAt as acc.1 ix) →
      (l.foldl (fun (acc : ℕ × Array ((ℕ × ℕ) × Array ℕ) × ℕ) L ↦
        if acc.2.2 ≤ d L then acc else (L, runsAt as L (sortAt as L ix), d L)) acc) =
      ((l.foldl (fun (acc : ℕ × ℕ) L ↦ if acc.2 ≤ d L then acc else (L, d L)) (acc.1, acc.2.2)).1,
        runsAt as (l.foldl (fun (acc : ℕ × ℕ) L ↦ if acc.2 ≤ d L then acc else (L, d L)) (acc.1, acc.2.2)).1
          (sortAt as (l.foldl (fun (acc : ℕ × ℕ) L ↦ if acc.2 ≤ d L then acc else (L, d L))
            (acc.1, acc.2.2)).1 ix),
        (l.foldl (fun (acc : ℕ × ℕ) L ↦ if acc.2 ≤ d L then acc else (L, d L)) (acc.1, acc.2.2)).2) := by
  induction l with
  | nil =>
    rintro ⟨a, b, c⟩ h
    simp only at h
    simp only [h, List.foldl_nil]
  | cons L l ih =>
    rintro ⟨a, b, c⟩ h
    rw [List.foldl_cons, List.foldl_cons]
    split_ifs with hc
    · exact ih _ h
    · exact ih _ rfl

theorem bestLevelF_eq : bestLevelF = bestLevel := by
  funext as ix levels
  unfold bestLevelF bestLevel
  simp only [sortAtF_eq, gg_count]
  cases levels with
  | nil => rfl
  | cons L0 t =>
    have hc : ¬ ix.size + 1 ≤ distinctNT as L0 ix := by
      have := greedy_runsAt_size as L0 (sortAt as L0 ix)
      have := Array.size_filter_le (p := fun r : (ℕ × ℕ) × Array ℕ ↦ r.1.1 != 0)
        (xs := runsAt as L0 (sortAt as L0 ix))
      rw [greedy_sortAt_size, gg_count] at *
      omega
    rw [List.foldl_cons, List.foldl_cons, ite_eq_right_of_eq_false _ _ (eq_false hc), ite_eq_right_of_eq_false _ _ (eq_false hc), gg_fold as ix _ t _ rfl]
    rfl

def genGF (as : Array Atom) : ℕ → Array ℕ → List ℕ → Code → Code
  | 0, _, _, c => c
  | fuel + 1, ix, levels, c0 =>
    match levels with
    | [] =>
      -- no level left (atoms without keys): one leaf of the trivial key with the weights summed
      let w := ix.foldl (fun acc i ↦ acc + (as.getD i default).w) 0
      if w == 0 then c0 else if w == 1 then c0.emit 2 0 0 0 else { c0.emit 2 0 0 c0.ws.size with ws := c0.ws.push w }
    | [L] => Id.run do
      let mut c := c0
      for (k, g) in runsAt as L (sortAtF as L ix) do
        let w := g.foldl (fun acc i ↦ acc + (as.getD i default).w) 0
        if !(w == 0) then
          if w == 1 then c := c.emit 2 k.1 k.2 0
          else c := { c.emit 2 k.1 k.2 c.ws.size with ws := c.ws.push w }
      return c
    | _ => Id.run do
      let (L, rs) := bestLevelF as ix levels
      let rest := levels.erase L
      let mut c := c0
      for (k, g) in rs do
        if k.1 == 0 then
          c := genGF as fuel g rest c
        else
          c := genGF as fuel g rest (c.emit 0 0 0 0)
          c := c.emit 1 k.1 k.2 0
      return c

def atomCodeGF (as : Array Atom) (D : ℕ) : Code :=
  genGF as (D + 1) (Array.range as.size) (List.range D) ⟨#[], #[], #[], #[], #[1]⟩

def initCodeGF (as : Array Atom) (D : ℕ) : Code := Id.run do
  let mut c : Code := ⟨#[], #[], #[], #[], #[1]⟩
  for (k, g) in runsAt as 0 (sortAtF as 0 (Array.range as.size)) do
    c := genGF as (D + 1) g ((List.range D).erase 0) (c.emit 0 0 0 0)
    c := c.emit 3 0 k.2 0
  return c

theorem genGF_eq : genGF = genG := by
  funext as fuel
  induction fuel with
  | zero => funext ix levels c; rfl
  | succ n ih =>
    funext ix levels c
    unfold genGF genG
    rw [ih, bestLevelF_eq, sortAtF_eq]
    rfl

theorem atomCodeGF_eq : atomCodeGF = atomCodeG := by
  funext as D
  unfold atomCodeGF atomCodeG
  rw [genGF_eq]

theorem initCodeGF_eq : initCodeGF = initCodeG := by
  funext as D
  unfold initCodeGF initCodeG
  rw [genGF_eq, sortAtF_eq]

/-! ## An atom's keys on precomputed groups -/

/-- The key groups of a mask (`rangeKeys`'s `groups`), each with its run start (`runOf`). -/
def groupsOf (N cut : ℕ) (mask : ℕ → Bool) : List (List ℕ × Option ℕ) :=
  let free := (List.range N).filter (!mask ·)
  ([free.filter (· < cut), free.filter (· ≥ cut)].filter (!·.isEmpty)).map fun bs ↦ (bs, runOf bs)

/-- `rangeKeys` on precomputed groups (a run is read by a shift). -/
def CS.rangeKeysG (s : CS) (isX : Bool) (groups : List (List ℕ × Option ℕ)) (v : ℕ) : CS × List (ℕ × ℕ) :=
  groups.foldl (fun (acc : CS × List (ℕ × ℕ)) g ↦
    let (s', t) := acc.1.tab (if isX then .eqx g.1 else .eqy g.1)
    (s', acc.2 ++ [(t, pextR g.2 (2 ^ g.1.length - 1) v g.1)])) (s, [])

/-- `addAtom` on precomputed groups (`fs` with the limb factor, `gx`/`gy` the `x`/`y` groups). -/
def CS.addAtomH (s : CS) (fs : List KF) (gx gy : List (List ℕ × Option ℕ)) (o x y : ℕ) (w : FE) : CS :=
  let (s, kid) := if fs.isEmpty then (s, 0) else s.ker fs
  let (s, xk) := s.rangeKeysG true gx x
  let (s, yk) := s.rangeKeysG false gy y
  let kk : ℕ × ℕ := if fs.isEmpty then (0, 0) else (2, kid)
  { s with atoms := s.atoms.push ⟨(([kk, (1, 1 <<< o)] : List (ℕ × ℕ)) ++ CS.interleave xk.reverse yk.reverse).toArray, w⟩ }

theorem rangeKeysG_eq (s : CS) (isX : Bool) (N cut : ℕ) (mask : ℕ → Bool) (v : ℕ) :
    s.rangeKeysG isX (groupsOf N cut mask) v = s.rangeKeys isX N cut mask v := by
  unfold CS.rangeKeysG groupsOf CS.rangeKeys
  simp only [List.foldl_map, la2_pextR]

theorem addAtomH_eq (s : CS) (fs : List KF) (o xm x : ℕ) (ym : List ℕ) (y : ℕ) (w : FE) (lim : Option ℕ) :
    s.addAtomH (ct_limFs fs lim) (groupsOf xVars xCut (fun b ↦ decide (b < xm)))
      (groupsOf yVars yCut (fun b ↦ (ct_limYm ym lim).contains b)) o x y w = s.addAtom fs o xm x ym y w lim := by
  cases lim <;> simp only [CS.addAtomH, CS.addAtom, rangeKeysG_eq, ct_limFs, ct_limYm] <;> rfl

/-! ## `mkPass` and the compiler -/

def CS.mkPassF (s : CS) (xs : List ℕ) (R : ℕ) (lim : Option ℕ) (raw : Array (ℕ × ℕ × ℕ × FE)) :
    CS × Option Pass :=
  let n := xs.length
  let sts := (raw.map (·.1)).qsort (· < ·)
  let dst := sts.foldl (fun (a : Array ℕ) c ↦ if a.back? == some c then a else a.push c) #[]
  let (ca, nf) := simAuto R n dst
  -- the points' exact cost: their atoms alone, merged and sorted, as code
  let gx := groupsOf xVars xCut (fun b ↦ decide (b < 0))
  let gy := groupsOf yVars yCut (fun b ↦ (ct_limYm [] lim).contains b)
  let fs := ct_limFs [] lim
  let pts (s : CS) : CS := raw.foldl (fun s (st, o, x, w) ↦
      (List.range (2 ^ n)).foldl (fun s j ↦
        let xx := x + ((List.range n).map fun k ↦ if j.testBit k then 2 ^ xs.getD k 0 else 0).sum
        s.addAtomH fs gx gy o xx (st + R * j) w) s) s
  let sp := pts { s with atoms := #[] }
  let pcost := if raw.size * 2 ^ n > 200000 then raw.size * 2 ^ n else
    let D := sp.atoms.foldl (fun d a ↦ max d a.keys.size) 0
    codeCost (atomCodeGF (mergeAtomsF2 1 (padTo D sp.atoms)) D)
  if ca + 2 * nf + raw.size > pcost then (pts s, none)
  else
  let masked (b : ℕ) : Bool := b < n || (match lim with | some e => b == e || b == e + 1 | none => false)
  let free := (List.range yVars).filter (!masked ·)
  let groups := [free.filter (· < yCut), free.filter (· ≥ yCut)].filter (!·.isEmpty)
  let (s, fin) := groups.foldl (fun (acc : CS × Array (ℕ × List ℕ)) bs ↦
    let (s', t) := acc.1.tab (.eqy bs)
    (s', acc.2.push (t, bs.map (· - n)))) (s, #[])
  let (s, mem) := raw.foldl (fun (acc : CS × Array Atom) (st, o, x, w) ↦
    let (s', xk) := acc.1.rangeKeys true xVars xCut (fun b ↦ xs.contains b) x
    (s', acc.2.push ⟨(#[(0, st), (1, 1 <<< o)] ++ xk.reverse.toArray), w⟩)) (s, #[])
  let D := mem.foldl (fun d a ↦ max d a.keys.size) 0
  let ms := mergeAtomsF2 1 (padTo D mem)
  (s, some ⟨xs.toArray, R, ms, D, fin, lim, initCodeGF ms D, none⟩)

theorem mkPassF_eq (s : CS) (xs : List ℕ) (R : ℕ) (lim : Option ℕ) (raw : Array (ℕ × ℕ × ℕ × FE)) :
    s.mkPassF xs R lim raw = s.mkPass xs R lim raw := by
  unfold CS.mkPassF CS.mkPass
  simp only [addAtomH_eq, mergeAtomsF2_eq, atomCodeGF_eq, initCodeGF_eq]
  rfl

def compileTF (ts : Array CTerm) : Comp :=
  let (rest, geos) := mergeGeo ts
  let s := geos.foldl CS.addGeo ({} : CS)
  let s := (runMergeF (mergeLimbsF rest)).foldl (fun s (t, lim) ↦ s.addTerm t lim) s
  let (s, ps) := s.pm.toList.foldl (fun (acc : CS × Array Pass) ((xs, R, lim), mem) ↦
    let (s', p) := acc.1.mkPassF xs R lim mem
    (s', match p with | some p => acc.2.push p | none => acc.2)) (s, #[])
  let D := s.atoms.foldl (fun d a ↦ max d a.keys.size) 0
  let as := mergeAtomsF2 1 (padTo D s.atoms)
  let tabs := ((s.tabs.set! 2 (.ker s.kers)).set! 3 (.prod s.xm)).set! 4 (.prod s.ym)
  let code := atomCodeGF as D
  { tabs, atoms := as, depth := D, passes := ps.map (fun p ↦ { p with fcode := fuse tabs p.code }), code,
    fcode := fuse tabs code }

set_option linter.auxLemma false in
/-- **The fast compiler is the compiler.** The two bodies differ only in the fast functions and in their
`Option` matchers (`hmt`: one `rfl` per case; a whole-body `rfl` spent 18 s in `isDefEq` across the two matchers). -/
theorem compileTF_eq : compileTF = compileT := by
  have hm : @CS.mkPassF = @CS.mkPass := by
    funext s xs R lim raw; exact mkPassF_eq s xs R lim raw
  have hmt : @compileTF.match_1.{1} = @compileT.match_1.{1} := by
    funext motive p h1 h2; cases p <;> rfl
  funext ts
  simp only [compileTF, compileT, runMergeF_eq, mergeLimbsF_eq, hm, mergeAtomsF2_eq, atomCodeGF_eq,
      hmt]

end Lvm.Typed.K

end ScopeLvmWiringKF

section ScopeLvm6LayP
-- New for lvm6 (WP ST-1, STARTUP-decision §2–§3): the layout as data. `LayP` (the layout's parameters, PFW style),
-- its byte codec (LEB128) and lowercase hex, `layOfP`, and the class hints `HintP`. The exporter writes the hex into
-- `Lvm6DataLay*` / `Lvm6DataHint` modules (`def … : String := "…"`); the node decodes them at start-up.


/-!
# The layout as data (`LayP`, ST-1)

`mkLayI` becomes an exporter-only tool: the exporter encodes the layout it found, the node decodes it. Nothing is
proved about the decoded layout; the guard's `lay.okB Q` decides it, as for `mkLayI`'s result.

* **`BlkP`**: a block's layout without what follows from its order: `dims`, `stK`, `stE`, `twK`, `twE`, per template
  row whether it is a constraint row (`con`; its rank is the number of earlier constraint rows), per `K` and `E`
  result in order `none` (a slot: numbered among the non-alias results) or `some tgt` (an alias), the word chunks.
  **`BlkP.toBLay`**, **`BlkP.ofBLay`** (`none` on a `load` source, which `mkLayI` never makes).
* **`LayP`**: `nInK`, `nInE`, `one`, the input and dense regions, the word regions, the constraint chunks, the
  blocks, and per auxiliary block its word base `auxBase` (the auxiliary blocks themselves and the constants are
  rebuilt from the generators' specifications: `layOfP p aux cst`). **`LayP.ofLay`**, **`layOfP`**, and
  **`LayP.sameB p lay`**: `layOfP p lay.aux lay.cst` agrees with `lay` field by field (the exporter's roundtrip).
* **The codec**: LEB128 natural numbers in a `ByteArray`, lists as length and elements, Booleans packed 8 a byte
  (the constraint-row and alias masks), the aliases' targets after their mask;
  lowercase hex (`toHexStr`, `ofHexStr`). **`LayP.toHex`**, **`LayP.ofHex`**; the decoder fails (`none`) on a short
  or malformed string.
* **`HintP`**: the class hints in the format agreed with PHIV6 for ST-4 (`HCls` over global row ranges, `HLoop` by
  block, `HSRun` by slot range, `HBlk` by slot window, `HGath`, `HBits`, `W` bases), with the same codec. **`writeDataModules`**: the exporter's writer of `def <name><k> : String := "…"` chunk modules and their
  concatenation module.
-/

set_option autoImplicit false

namespace Lvm6.LayData

open Lvm Lvm.Loop Lvm.Typed Lvm6.LayI

/-! ## Parameters -/

/-- **A block's layout parameters.** -/
structure BlkP where
  dims : List ℕ
  stK : ℕ
  stE : ℕ
  twK : ℕ
  twE : ℕ
  /-- Per template row: a constraint row. -/
  con : List Bool
  /-- Per `K` result in order: a slot (`none`) or an alias's targets. -/
  srcK : List (Option (List ℕ))
  /-- Per `E` result in order. -/
  srcE : List (Option (List ℕ))
  chK : List RChunk
  chE : List RChunk
  deriving DecidableEq, Repr, Inhabited

/-- **The layout's parameters.** -/
structure LayP where
  nInK : ℕ
  nInE : ℕ
  one : ℕ
  inp : List DReg
  dense : List DReg
  yregs : List YReg
  xs : List XChunk
  blocks : List BlkP
  /-- The word base of each auxiliary block (its first row's first word operand). -/
  auxBase : List ℕ
  deriving DecidableEq, Repr, Inhabited

/-- The constraint ranks of a template's rows (`some r` at the `r`-th constraint row). -/
def crOf (con : List Bool) : List (Option ℕ) :=
  (con.foldl (fun (acc : Array (Option ℕ) × ℕ) c ↦ if c then (acc.1.push (some acc.2), acc.2 + 1)
    else (acc.1.push none, acc.2)) (#[], 0)).1.toList

/-- The sources of a block's results (slots numbered among the non-alias results). -/
def srcOf (s : List (Option (List ℕ))) : List CSrc :=
  (s.foldl (fun (acc : Array CSrc × ℕ) o ↦ match o with
    | some t => (acc.1.push (.alias t), acc.2)
    | none => (acc.1.push (.slot acc.2), acc.2 + 1)) (#[], 0)).1.toList

/-- **A block's layout** from its parameters. -/
def BlkP.toBLay (b : BlkP) : BLay :=
  ⟨b.dims, b.stK, b.stE, b.twK, b.twE, srcOf b.srcK, srcOf b.srcE, b.chK, b.chE, crOf b.con⟩

/-- The source list as parameters (`none` on a `load`). -/
def srcP (s : List CSrc) : Option (List (Option (List ℕ))) :=
  s.mapM fun c ↦ match c with
    | .slot _ => some none
    | .alias t => some (some t)
    | .load _ => none

/-- **A block's parameters** (`none` on a `load` source). The roundtrip `sameB` checks the slot numbering. -/
def BlkP.ofBLay (B : BLay) : Option BlkP := do
  let sk ← srcP B.srcK
  let se ← srcP B.srcE
  pure ⟨B.dims, B.stK, B.stE, B.twK, B.twE, B.cr.map Option.isSome, sk, se, B.chK, B.chE⟩

/-- An auxiliary block's word base: its first row's first word operand. -/
def auxBw (b : ABlk) : ℕ :=
  match b.rows.head? with
  | some r => match r.ops.head? with
    | some (_, .word w _, _) => w
    | _ => 0
  | none => 0

/-- **The parameters of a layout.** -/
def LayP.ofLay (lay : Lay) : Except String LayP := do
  let bs ← match lay.blocks.mapM BlkP.ofBLay with
    | some bs => pure bs
    | none => throw "LayP.ofLay: a block has a load source"
  pure ⟨lay.nInK, lay.nInE, lay.one, lay.inp, lay.dense, lay.yregs, lay.xs, bs, lay.aux.map auxBw⟩

/-- **The layout of the parameters**, with the auxiliary blocks and the constants from the generators. -/
def layOfP (p : LayP) (aux : List ABlk) (cst : List (ℕ × List FK)) : Lay :=
  ⟨p.nInK, p.nInE, p.inp, p.dense, p.blocks.map BlkP.toBLay, aux, p.xs, p.one, p.yregs, cst⟩

/-- Entry `k` of an array of word bases (`0` past it). -/
def auxBaseArr (a : Array ℕ) (k : ℕ) : ℕ := a.getD k 0

/-- The word base of auxiliary block `k` (G0: an `Array`, built once per layout, not `List.getD` per block). -/
def auxBaseOfP (p : LayP) : ℕ → ℕ := auxBaseArr p.auxBase.toArray

/-- **The exporter's roundtrip**: the layout rebuilt from `p` (with `lay`'s own auxiliary blocks and constants) is
`lay`, field by field, and `p`'s bases are those of `lay`'s auxiliary blocks. -/
def LayP.sameB (p : LayP) (lay : Lay) : Bool :=
  let l := layOfP p lay.aux lay.cst
  l.nInK == lay.nInK && l.nInE == lay.nInE && l.one == lay.one && l.inp == lay.inp && l.dense == lay.dense &&
    l.yregs == lay.yregs && l.xs == lay.xs && l.blocks == lay.blocks && p.auxBase == lay.aux.map auxBw

/-! ## The codec -/

/-- A byte writer. -/
abbrev W := ByteArray

def wNat (w : W) (n : ℕ) : W := Id.run do
  let mut b := w
  let mut x := n
  for _ in [0:12] do
    if x < 128 then
      return b.push x.toUInt8
    b := b.push ((x % 128) + 128).toUInt8
    x := x / 128
  -- beyond 84 bits: the rest as one more group chain
  for _ in [0:64] do
    if x < 128 then
      return b.push x.toUInt8
    b := b.push ((x % 128) + 128).toUInt8
    x := x / 128
  return b.push 0

def wList {α : Type} (f : W → α → W) (w : W) (l : List α) : W := l.foldl f (wNat w l.length)

def wBools (w : W) (l : List Bool) : W := Id.run do
  let mut b := wNat w l.length
  let a := l.toArray
  for k in [0:(a.size + 7) / 8] do
    let mut v : ℕ := 0
    for i in [0:8] do
      if a.getD (8 * k + i) false then v := v + 2 ^ i
    b := b.push v.toUInt8
  return b

def wOpt {α : Type} (f : W → α → W) (w : W) : Option α → W
  | none => w.push 0
  | some a => f (w.push 1) a

def tyCode : Ty → ℕ | .K => 0 | .E => 1
def srcCode : YSrc → ℕ | .com => 0 | .sflat => 1 | .pub => 2 | .sigma => 3 | .ks => 4 | .qlt => 5 | .one => 6

def wDReg (w : W) (d : DReg) : W :=
  wList wNat (wNat (wList wNat (wNat (wNat (wNat w (tyCode d.ty)) d.lo) d.n) d.bases) d.lanes) d.laneBases
def wYReg (w : W) (r : YReg) : W := wNat (wNat (wNat w r.base) r.log) (srcCode r.src)
def wX (w : W) (c : XChunk) : W := wNat (wNat (wNat (wNat (wNat w c.blk) c.l) c.r0) c.n) c.base
def wR (w : W) (c : RChunk) : W := wList wNat (wNat (wNat w c.s0) c.n) c.bases
/-- A list of naturals as zigzag deltas (alias targets are mostly increasing by small steps). -/
def wDeltas (w : W) (l : List ℕ) : W :=
  (l.foldl (fun (acc : W × ℕ) x ↦ (wNat acc.1 (if x ≥ acc.2 then 2 * (x - acc.2) else 2 * (acc.2 - x) - 1), x))
    (wNat w l.length, 0)).1

/-- Result sources: a packed alias mask, then the aliases' targets in order (as deltas). -/
def wSrc (w : W) (s : List (Option (List ℕ))) : W :=
  wList wDeltas (wBools w (s.map Option.isSome)) (s.filterMap id)

def wBlk (w : W) (b : BlkP) : W :=
  let w := wNat (wNat (wNat (wNat (wList wNat w b.dims) b.stK) b.stE) b.twK) b.twE
  let w := wBools w b.con
  let w := wSrc w b.srcK
  let w := wSrc w b.srcE
  wList wR (wList wR w b.chK) b.chE

/-- **The parameters' bytes** (a format tag `1` first). -/
def LayP.bytes (p : LayP) : ByteArray :=
  let w := wNat (wNat (wNat (wNat ByteArray.empty 1) p.nInK) p.nInE) p.one
  let w := wList wDReg (wList wDReg w p.inp) p.dense
  let w := wList wYReg w p.yregs
  let w := wList wX w p.xs
  let w := wList wBlk w p.blocks
  wList wNat w p.auxBase

/-- A byte reader: the bytes and a position. -/
abbrev R := StateT ℕ (Except String)

def rByte (bs : ByteArray) : R ℕ := do
  let i ← get
  if h : i < bs.size then
    set (i + 1)
    pure bs[i].toNat
  else throw "short"

def rNat (bs : ByteArray) : R ℕ := do
  let mut x : ℕ := 0
  let mut sh : ℕ := 1
  for _ in [0:76] do
    let b ← rByte bs
    if b < 128 then
      return x + sh * b
    x := x + sh * (b - 128)
    sh := sh * 128
  throw "varint"

def rList {α : Type} (f : R α) (bs : ByteArray) : R (List α) := do
  let n ← rNat bs
  let mut out : Array α := Array.mkEmpty n
  for _ in [0:n] do
    out := out.push (← f)
  return out.toList

/-- SU2: the bits read at once (bit `k % 8` of byte `i + k / 8`), the same result and failure as a byte loop. -/
def rBools (bs : ByteArray) : R (List Bool) := do
  let n ← rNat bs
  let i ← get
  let nb := (n + 7) / 8
  if i + nb ≤ bs.size then
    set (i + nb)
    pure ((List.range n).map fun k ↦ (bs.get! (i + k / 8) >>> (k % 8).toUInt8) &&& 1 == 1)
  else throw "short"

def rOpt {α : Type} (f : R α) (bs : ByteArray) : R (Option α) := do
  let t ← rByte bs
  if t == 0 then pure none else some <$> f

def tyOf : ℕ → Ty | 0 => .K | _ => .E
def srcOfCode : ℕ → YSrc
  | 0 => .com | 1 => .sflat | 2 => .pub | 3 => .sigma | 4 => .ks | 5 => .qlt | _ => .one

def rDReg (bs : ByteArray) : R DReg := do
  let ty ← rNat bs
  let lo ← rNat bs
  let n ← rNat bs
  let bases ← rList (rNat bs) bs
  let lanes ← rNat bs
  let lb ← rList (rNat bs) bs
  pure ⟨tyOf ty, lo, n, bases, lanes, lb⟩
def rYReg (bs : ByteArray) : R YReg := do
  let b ← rNat bs
  let l ← rNat bs
  let s ← rNat bs
  pure ⟨b, l, srcOfCode s⟩
def rX (bs : ByteArray) : R XChunk := do
  let blk ← rNat bs
  let l ← rNat bs
  let r0 ← rNat bs
  let n ← rNat bs
  let base ← rNat bs
  pure ⟨blk, l, r0, n, base⟩
def rR (bs : ByteArray) : R RChunk := do
  let s0 ← rNat bs
  let n ← rNat bs
  let b ← rList (rNat bs) bs
  pure ⟨s0, n, b⟩
def rDeltas (bs : ByteArray) : R (List ℕ) := do
  let n ← rNat bs
  let mut out : Array ℕ := Array.mkEmpty n
  let mut prev : ℕ := 0
  for _ in [0:n] do
    let z ← rNat bs
    let x := if z % 2 == 0 then prev + z / 2 else prev - (z + 1) / 2
    out := out.push x
    prev := x
  return out.toList

def rSrc (bs : ByteArray) : R (List (Option (List ℕ))) := do
  let m ← rBools bs
  let al := (← rList (rDeltas bs) bs).toArray
  let mut out : Array (Option (List ℕ)) := Array.mkEmpty m.length
  let mut k := 0
  for b in m do
    if b then
      out := out.push (some (al.getD k []))
      k := k + 1
    else out := out.push none
  if k != al.size then throw "LayP: alias count"
  return out.toList

def rBlk (bs : ByteArray) : R BlkP := do
  let dims ← rList (rNat bs) bs
  let stK ← rNat bs
  let stE ← rNat bs
  let twK ← rNat bs
  let twE ← rNat bs
  let con ← rBools bs
  let sk ← rSrc bs
  let se ← rSrc bs
  let chK ← rList (rR bs) bs
  let chE ← rList (rR bs) bs
  pure ⟨dims, stK, stE, twK, twE, con, sk, se, chK, chE⟩

/-- **The parameters from their bytes.** -/
def LayP.ofBytes (bs : ByteArray) : Except String LayP := do
  let (p, _) ← (do
    let tag ← rNat bs
    if tag != 1 then throw "LayP: format tag"
    let nInK ← rNat bs
    let nInE ← rNat bs
    let one ← rNat bs
    let inp ← rList (rDReg bs) bs
    let dense ← rList (rDReg bs) bs
    let yregs ← rList (rYReg bs) bs
    let xs ← rList (rX bs) bs
    let blocks ← rList (rBlk bs) bs
    let ab ← rList (rNat bs) bs
    pure (⟨nInK, nInE, one, inp, dense, yregs, xs, blocks, ab⟩ : LayP) : R LayP).run 0
  pure p

/-! ## Hex -/

def hexDigit (v : ℕ) : Char := if v < 10 then Char.ofNat (48 + v) else Char.ofNat (87 + v)

/-- **Lowercase hex** of bytes. -/
def toHexStr (bs : ByteArray) : String := Id.run do
  let mut s : String := ""
  for i in [0:bs.size] do
    let b := bs.get! i
    s := (s.push (hexDigit (b.toNat / 16))).push (hexDigit (b.toNat % 16))
  return s

def nib (c : UInt8) : Option ℕ :=
  if 48 ≤ c && c ≤ 57 then some (c.toNat - 48) else if 97 ≤ c && c ≤ 102 then some (c.toNat - 87) else none

/-- `ofHexStr`'s loop (SU2: tail-recursive on the bytes left, `none` at the first non-hex character). -/
def ofHexGo (u : ByteArray) : ℕ → ℕ → ByteArray → Option ByteArray
  | 0, _, out => some out
  | fuel + 1, k, out =>
    match nib (u.get! k), nib (u.get! (k + 1)) with
    | some a, some b => ofHexGo u fuel (k + 2) (out.push (16 * a + b).toUInt8)
    | _, _ => none

/-- **Bytes of lowercase hex** (`none` on an odd length or another character). -/
def ofHexStr (s : String) : Option ByteArray :=
  let u := s.toUTF8
  if u.size % 2 != 0 then none else ofHexGo u (u.size / 2) 0 (ByteArray.emptyWithCapacity (u.size / 2))

def LayP.toHex (p : LayP) : String := toHexStr p.bytes

/-- **The parameters from their hex** (the node's start-up decode). -/
def LayP.ofHex (s : String) : Option LayP :=
  match ofHexStr s with
  | some bs => match LayP.ofBytes bs with
    | .ok p => some p
    | .error _ => none
  | none => none

/-! ## Class hints (the HINTS format agreed with PHIV6 for ST-4's `ptOfRows`) -/

/-- A class: instance `j` is the global template rows `[g0 + j·len, g0 + (j+1)·len)`, at the geometry
`xb a yb b` (`n` instances). -/
structure HCls where
  g0 : ℕ
  len : ℕ
  n : ℕ
  xb : ℕ
  a : ℕ
  yb : ℕ
  b : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- A loop class or affine kind: block `blk`'s loop geometry. -/
structure HLoop where
  blk : ℕ
  xb : ℕ
  l : ℕ
  nc : ℕ
  dims : List ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Strided runs on the slots `[x0, x1)`: `n` iteration bits at slot bit `p`, word stride `R`. -/
structure HSRun where
  x0 : ℕ
  x1 : ℕ
  p : ℕ
  n : ℕ
  R : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- A one-instance block class on the slot window `[xb, xb + 2^A)`. -/
structure HBlk where
  xb : ℕ
  A : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Gathers of block `blk`'s template rows `[r0, r1)` (`2^l` iterations). -/
structure HGath where
  blk : ℕ
  r0 : ℕ
  r1 : ℕ
  l : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- A `BITS`/PoW auxiliary class: aux blocks `[j0, j0 + n)`, `nb` bits. -/
structure HBits where
  blk : ℕ
  j0 : ℕ
  n : ℕ
  nb : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- **The class hints**: per kind its records; `w` the `W` runs' twin bases. -/
structure HintP where
  cls : List HCls
  loops : List HLoop
  sruns : List HSRun
  blks : List HBlk
  gaths : List HGath
  bits : List HBits
  w : List ℕ
  deriving DecidableEq, Repr, Inhabited

def wNats (w : W) (l : List ℕ) : W := l.foldl wNat w

def HintP.bytes (h : HintP) : ByteArray :=
  let w := wNat ByteArray.empty 2
  let w := wList (fun w c ↦ wNats w [c.g0, c.len, c.n, c.xb, c.a, c.yb, c.b]) w h.cls
  let w := wList (fun w c ↦ wList wNat (wNats w [c.blk, c.xb, c.l, c.nc]) c.dims) w h.loops
  let w := wList (fun w c ↦ wNats w [c.x0, c.x1, c.p, c.n, c.R]) w h.sruns
  let w := wList (fun w c ↦ wNats w [c.xb, c.A]) w h.blks
  let w := wList (fun w c ↦ wNats w [c.blk, c.r0, c.r1, c.l]) w h.gaths
  let w := wList (fun w c ↦ wNats w [c.blk, c.j0, c.n, c.nb]) w h.bits
  wList wNat w h.w

def HintP.ofBytes (bs : ByteArray) : Except String HintP := do
  let (h, _) ← (do
    let tag ← rNat bs
    if tag != 2 then throw "HintP: format tag"
    let cls ← rList (do pure (⟨← rNat bs, ← rNat bs, ← rNat bs, ← rNat bs, ← rNat bs, ← rNat bs, ← rNat bs⟩ : HCls)) bs
    let loops ← rList (do
      let blk ← rNat bs
      let xb ← rNat bs
      let l ← rNat bs
      let nc ← rNat bs
      let dims ← rList (rNat bs) bs
      pure (⟨blk, xb, l, nc, dims⟩ : HLoop)) bs
    let sruns ← rList (do pure (⟨← rNat bs, ← rNat bs, ← rNat bs, ← rNat bs, ← rNat bs⟩ : HSRun)) bs
    let blks ← rList (do pure (⟨← rNat bs, ← rNat bs⟩ : HBlk)) bs
    let gaths ← rList (do pure (⟨← rNat bs, ← rNat bs, ← rNat bs, ← rNat bs⟩ : HGath)) bs
    let bits ← rList (do pure (⟨← rNat bs, ← rNat bs, ← rNat bs, ← rNat bs⟩ : HBits)) bs
    let w ← rList (rNat bs) bs
    pure (⟨cls, loops, sruns, blks, gaths, bits, w⟩ : HintP) : R HintP).run 0
  pure h

/-- The loop hints of a solved layout (`L.loops`). The other kinds are the exporter's (`mkClsF`'s decisions). -/
def HintP.loopsOf (L : LayI) : List HLoop := L.loops.map fun g ↦ ⟨g.blk, g.xb, g.l, g.nc, g.dims⟩

def HintP.toHex (h : HintP) : String := toHexStr h.bytes

def HintP.ofHex (s : String) : Option HintP :=
  match ofHexStr s with
  | some bs => match HintP.ofBytes bs with
    | .ok h => some h
    | .error _ => none
  | none => none

/-! ## The data modules -/

/-- **Write `bs` in hex as data modules** `<dir>/<pfx><k>.lean` (`def <name><k> : String := "…"`, at most `chunk`
hex characters each, no imports) and `<dir>/<pfx>.lean` (`def <name> : String := <name>0 ++ …`). Returns the file
names. -/
def writeDataModules (dir pfx name : String) (bs : ByteArray) (chunk : ℕ := 512 * 1024) : IO (List String) := do
  let cb := chunk / 2
  let n := (bs.size + cb - 1) / cb
  let mut files : Array String := #[]
  for k in [0:max n 1] do
    let part := toHexStr (bs.extract (k * cb) (min bs.size ((k + 1) * cb)))
    let f := s!"{dir}/{pfx}{k}.lean"
    IO.FS.writeFile f s!"-- Generated by the lvm6 exporter (ST-1): layout data, lowercase hex. Do not edit.\n\nnamespace Lvm6.Data\n\ndef {name}{k} : String := \"{part}\"\n\nend Lvm6.Data\n"
    files := files.push f
  let imps := String.join ((List.range (max n 1)).map fun k ↦ s!"import {pfx}{k}\n")
  let body := String.intercalate " ++ " ((List.range (max n 1)).map fun k ↦ s!"{name}{k}")
  let f := s!"{dir}/{pfx}.lean"
  IO.FS.writeFile f s!"-- Generated by the lvm6 exporter (ST-1). Do not edit.\n{imps}\nnamespace Lvm6.Data\n\ndef {name} : String := {body}\n\nend Lvm6.Data\n"
  return (files.push f).toList

end Lvm6.LayData

end ScopeLvm6LayP

section ScopeLvmE2TWiring
-- New for lvm2 E2-FT (stage S2GT, E2F-T; E2AC-DES §1.2 with the roles of S1 swapped; transcript ref/s2gt.py,
-- AMENDMENTS 1-2): the typed zerocheck's relation at `E2`, `Φ_Q` at `E2` and its coordinate decomposition.
-- Frozen on day 0 (E2F-T); proofs E2F-T's.



-- ===== merged from `LvmE2TWiringL` (VQ module merge: `LvmE2TWiringL.lean` removed) =====
section
-- New for lvm2 E2-FT (stage S2GT, E2F-T-H1): proof helpers of `LvmE2TWiring` (`wiringRelT_iff`, `PhiQCT_eq`).

/-!
# Helpers of `LvmE2TWiring`

Lemmas that do not mention `LvmE2TWiring`'s definitions: `FE`'s coordinates of sums and products, numerals of
`FK` (characteristic `2`), sparse sums over lists (`foldr` over a filter as a sum of `if`s, sums over `flatMap`
and `filterMap`), and the matrices of S1's entries are below `8` on a checked layout (`tw_entsX_o`).
-/

set_option autoImplicit false

namespace Lvm.Typed

open Lvm.Loop

/-- A numeral of `FK` is its parity. -/
theorem tw_fk_ofNat (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : FK) = ((n % 2 : ℕ) : FK) := by
  rw [← CharP.cast_eq_mod FK 2 n]; rfl

theorem tw_fe_add_def (x y : FE) : x + y = ⟨x.c₀ + y.c₀, x.c₁ + y.c₁, x.c₂ + y.c₂⟩ := rfl

theorem tw_fe_mul_def (x y : FE) : x * y =
    ⟨x.c₀ * y.c₀ + (x.c₁ + x.c₂) * (y.c₁ + y.c₂) + x.c₁ * y.c₁ + x.c₂ * y.c₂,
      (x.c₀ + x.c₁) * (y.c₀ + y.c₁) + x.c₀ * y.c₀ + (x.c₁ + x.c₂) * (y.c₁ + y.c₂),
      (x.c₀ + x.c₂) * (y.c₀ + y.c₂) + x.c₀ * y.c₀ + x.c₁ * y.c₁⟩ := rfl

/-- On a checked layout every entry of S1 has a matrix below `8`. -/
theorem tw_entsX_o (Q : Program) (lay : Lay) (hlay : lay.Ok Q) : ∀ e ∈ entsX Q lay, e.o < 8 := by
  intro e he
  simp only [entsX, auxEnts, List.mem_append, List.mem_flatMap, List.mem_range] at he
  rcases he with ⟨i, -, he⟩ | ⟨k, -, j, -, r, -, he⟩
  · exact instEntsX_o Q lay i e he
  · have := auxRowEnts_o' hlay k r j e he; omega

theorem tw_foldr_sum {α β : Type} [AddCommMonoid β] (l : List α) (f : α → β) :
    l.foldr (fun e acc ↦ f e + acc) 0 = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.foldr_cons, ih, List.map_cons, List.sum_cons]

theorem tw_foldr_filter {α β : Type} [AddCommMonoid β] (l : List α) (p : α → Bool) (f : α → β) :
    (l.filter p).foldr (fun e acc ↦ f e + acc) 0 = (l.map fun e ↦ if p e then f e else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a <;> simp only [h, List.filter_cons_of_pos, List.foldr_cons, ih, List.map_cons, ↓reduceIte, List.sum_cons, Bool.false_eq_true, not_false_eq_true, List.filter_cons_of_neg, zero_add]

theorem tw_sum_filter_map {α β : Type} [AddCommMonoid β] (l : List α) (p : α → Bool) (f : α → β) :
    ((l.filter p).map f).sum = (l.map fun e ↦ if p e then f e else 0).sum := by
  rw [← tw_foldr_sum, tw_foldr_filter]

theorem tw_sum_flatMap {α β γ : Type} [AddCommMonoid γ] (l : List α) (f : α → List β) (h : β → γ) :
    ((l.flatMap f).map h).sum = (l.map fun a ↦ ((f a).map h).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]

/-- A sum over a `filterMap` dropping the zero coordinates is the sum over all (they contribute `0`). -/
theorem tw_sum_filterMap_ne {β γ : Type} [AddCommMonoid β] (l : List ℕ) (c : ℕ → FK) (F : ℕ → γ)
    (g : γ → β) (hg : ∀ j, c j = 0 → g (F j) = 0) :
    ((l.filterMap fun j ↦ if c j == 0 then none else some (F j)).map g).sum =
      (l.map fun j ↦ g (F j)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : c a = 0
    · rw [List.filterMap_cons_none (by simp only [h, BEq.rfl, ↓reduceIte])]
      simp only [ih, List.map_cons, List.sum_cons, hg a h, zero_add]
    · rw [List.filterMap_cons_some (b := F a) (by simp only [beq_iff_eq, h, ↓reduceIte])]
      simp only [List.map_cons, List.sum_cons, ih]

theorem tw_fe2_sum_mk {α : Type} (l : List α) (f g : α → FK) :
    (l.map fun a ↦ (⟨f a, g a⟩ : FE2)).sum = ⟨(l.map f).sum, (l.map g).sum⟩ := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; rfl

/-- Coordinate `0` of `A·B + D + W` in `E3 ⊗_K E2` is `(relX0, relX1)`'s coordinate `0` (`relT`'s algebra). -/
theorem tw_alg0 (a0 a1 b0 b1 d0 d1 w0 w1 : FE) :
    (⟨a0.c₀, a1.c₀⟩ : FE2) * (⟨b0.c₀, b1.c₀⟩ : FE2) + ((⟨a0.c₁, a1.c₁⟩ : FE2) * (⟨b0.c₂, b1.c₂⟩ : FE2) + (⟨a0.c₂, a1.c₂⟩ : FE2) * (⟨b0.c₁, b1.c₁⟩ : FE2)) +
        ((⟨d0.c₀, d1.c₀⟩ : FE2) + (⟨w0.c₀, w1.c₀⟩ : FE2)) =
      ⟨(a0 * b0 + a1 * b1 + d0 + w0).c₀, (a0 * b1 + a1 * b0 + FE.ofK FK.x * (a1 * b1) + d1 + w1).c₀⟩ := by
  simp only [tw_fe_mul_def, tw_fe_add_def, FE.ofK, FE2.mul_def, FE2.add_def, FE2.mk.injEq]
  constructor <;> ring_nf <;>
    simp only [tw_fk_ofNat, Nat.reduceMod, Nat.cast_zero, mul_zero, add_zero]

/-- Coordinate `1` of `A·B + D + W` in `E3 ⊗_K E2` is `(relX0, relX1)`'s coordinate `1` (`relT`'s algebra). -/
theorem tw_alg1 (a0 a1 b0 b1 d0 d1 w0 w1 : FE) :
    (⟨a0.c₀, a1.c₀⟩ : FE2) * (⟨b0.c₁, b1.c₁⟩ : FE2) + (⟨a0.c₁, a1.c₁⟩ : FE2) * (⟨b0.c₀, b1.c₀⟩ : FE2) + ((⟨a0.c₁, a1.c₁⟩ : FE2) * (⟨b0.c₂, b1.c₂⟩ : FE2) + (⟨a0.c₂, a1.c₂⟩ : FE2) * (⟨b0.c₁, b1.c₁⟩ : FE2)) + (⟨a0.c₂, a1.c₂⟩ : FE2) * (⟨b0.c₂, b1.c₂⟩ : FE2) +
        ((⟨d0.c₁, d1.c₁⟩ : FE2) + (⟨w0.c₁, w1.c₁⟩ : FE2)) =
      ⟨(a0 * b0 + a1 * b1 + d0 + w0).c₁, (a0 * b1 + a1 * b0 + FE.ofK FK.x * (a1 * b1) + d1 + w1).c₁⟩ := by
  simp only [tw_fe_mul_def, tw_fe_add_def, FE.ofK, FE2.mul_def, FE2.add_def, FE2.mk.injEq]
  constructor <;> ring_nf <;>
    simp only [tw_fk_ofNat, Nat.reduceMod, Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, add_zero]

/-- Coordinate `2` of `A·B + D + W` in `E3 ⊗_K E2` is `(relX0, relX1)`'s coordinate `2` (`relT`'s algebra). -/
theorem tw_alg2 (a0 a1 b0 b1 d0 d1 w0 w1 : FE) :
    (⟨a0.c₀, a1.c₀⟩ : FE2) * (⟨b0.c₂, b1.c₂⟩ : FE2) + (⟨a0.c₁, a1.c₁⟩ : FE2) * (⟨b0.c₁, b1.c₁⟩ : FE2) + (⟨a0.c₂, a1.c₂⟩ : FE2) * (⟨b0.c₀, b1.c₀⟩ : FE2) + (⟨a0.c₂, a1.c₂⟩ : FE2) * (⟨b0.c₂, b1.c₂⟩ : FE2) +
        ((⟨d0.c₂, d1.c₂⟩ : FE2) + (⟨w0.c₂, w1.c₂⟩ : FE2)) =
      ⟨(a0 * b0 + a1 * b1 + d0 + w0).c₂, (a0 * b1 + a1 * b0 + FE.ofK FK.x * (a1 * b1) + d1 + w1).c₂⟩ := by
  simp only [tw_fe_mul_def, tw_fe_add_def, FE.ofK, FE2.mul_def, FE2.add_def, FE2.mk.injEq]
  constructor <;> ring_nf <;>
    simp only [tw_fk_ofNat, Nat.reduceMod, Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, add_zero]

end Lvm.Typed
end
-- ===== end of `LvmE2TWiringL` =====

/-!
# The wiring at `E2`: `K` and `E2` rows executable, `E3` cells foreign by three coordinates

S2GT runs the typed zerocheck in `E2 = FK[X]/(X² + xX + 1)` (`FE2`). The entries of S1 (`LvmWiringX.entsX`: matrix
`o = m + 4s`, `m ∈ {A, B, D, W}`, `s` the `E2` coordinate, coefficient in `FE = FK[y]/(y³ + y + 1)`) are re-tagged:

* **`splitEnt`**: an entry `(m + 4s, x, y, c)` becomes, for each `E3` coordinate `j < 3` with `c_j ≠ 0`, the entry
  `(m + 4j, x, y, c_j·X^s)`. A `K` row's coefficient is in `K` (`j = 0` only); an `E2` twin row's are in `K` with
  `X^s` (executable: one `E2` value at `j = 0`); an `E3` row's (`Ty.E`, the WHIR gadget's cells) are the coordinates
  of `y^j` (foreign: three `K` coordinates, `s = 0`). Slots `o' = m + 4j`, 12 of 16 used, 4 selector bits.
* **The relation** (`relT`, `WiringRelT`): at every slot `x`, in `E3 ⊗_K E2 = E2[y]/(y³ + y + 1)`, with
  `A_j = (M_{0+4j} z)(x)`, `B_j = (M_{1+4j} z)(x)`, `C_k = (M_{2+4k} z)(x) + (M_{3+4k} z)(x)`: coordinate `k` of
  `A·B + C` is zero (`mulY3`: `FE.mul`'s formula over any ring). The verifier batches the three coordinates by `ω`
  (`R = rel₀ + ω·rel₁ + ω²·rel₂`, `LvmE2TSpec`).
* **`wiringRelT_iff`**: `WiringRelT ↔ WiringRelX` (`E3 ⊗_K E2` is free over `E3` on `1, X`: the `E2`-relation's
  `y`-coordinates are those of `relX0 + X·relX1`), so **`holds_of_wiringT`** is `holds_of_wiringX`.
* **`Φ_Q` at `E2`** (`PhiQFT`, `PhiQT`): the sparse extension of the 16 matrices in `phiVarsT = 4 + 20 + 21 = 45`
  variables, the selector lowest (`m`: 2 bits, then `j`: 2 bits), then `x`, then `y`.
* **`PhiQCT_eq`** (the decomposition the fast evaluator uses): `Φ_Q` at `E2` is
  `Σ_{s<2, j<3} X^s·sel_j(p₂, p₃)·Φ_{s,j}(p')`, `Φ_{s,j}` the 43-variable extension of S1's coordinate-`s` entries'
  `j`-th `K` coordinates (`PhiPieceFT`) at an `E2` point; the fast evaluator supplies the six pieces (E2F-Q).
-/

set_option autoImplicit false

namespace Lvm.Typed

open Lvm.Loop LeanVM.Parameters

/-! ## Entries at `E2` -/

/-- **An entry at `E2`**: matrix `o' = m + 4j`, slot `x`, word `y`, coefficient in `FE2`. -/
structure EntT where
  /-- The matrix `m + 4j` (`j` the `E3` coordinate of a foreign row; `0` for executable rows). -/
  o : ℕ
  /-- The slot. -/
  x : ℕ
  /-- The word. -/
  y : ℕ
  /-- The coefficient. -/
  c : FE2
  deriving Inhabited

/-- Coordinate `j` of `c₀ + c₁y + c₂y²` (`j ≥ 2`: `c₂`). -/
def feCoord (a : FE) : ℕ → FK
  | 0 => a.c₀
  | 1 => a.c₁
  | _ => a.c₂

/-- `X^s` for `s ∈ {0, 1}` (`s ≥ 1`: `X`). -/
def xPowT (s : ℕ) : FE2 := if s = 0 then 1 else ⟨0, 1⟩

/-- **The re-tagging of an S1 entry**: `(m + 4s, x, y, c)` ↦ `(m + 4j, x, y, c_j·X^s)` for the nonzero `c_j`. -/
def splitEnt (e : Ent) : List EntT :=
  (List.range 3).filterMap fun j ↦
    if feCoord e.c j == 0 then none
    else some ⟨e.o % 4 + 4 * j, e.x, e.y, FE2.ofK (feCoord e.c j) * xPowT (e.o / 4)⟩

/-- **The sixteen matrices' entries at `E2`** (12 used). -/
def entsT (Q : Program) (lay : Lay) : List EntT := (entsX Q lay).flatMap splitEnt

/-- **`(M_{o'} z)(x)`** at `E2`. -/
def matZT (Q : Program) (lay : Lay) (o : ℕ) (z : ℕ → FK) (x : ℕ) : FE2 :=
  ((entsT Q lay).filter fun e ↦ e.o == o && e.x == x).foldr (fun e acc ↦ e.c * FE2.ofK (z e.y) + acc) 0

/-! ## The relation -/

/-- **The product of `E3 = K[y]/(y³ + y + 1)` in coordinates over any ring** (`FE.mul`'s formula: with
`d_k = Σ_{i+j=k} a_i b_j`, `(d₀ + d₃, d₁ + d₃ + d₄, d₂ + d₄)`); coordinate `k`, `k ≥ 2` read as `2`. -/
def mulY3 {R : Type} [Add R] [Mul R] (a b : ℕ → R) : ℕ → R
  | 0 => a 0 * b 0 + (a 1 * b 2 + a 2 * b 1)
  | 1 => a 0 * b 1 + a 1 * b 0 + (a 1 * b 2 + a 2 * b 1) + a 2 * b 2
  | _ => a 0 * b 2 + a 1 * b 1 + a 2 * b 0 + a 2 * b 2

/-- **Coordinate `k` of `A·B + C` at slot `x`** in `E3 ⊗_K E2` (`A_j = M_{4j}`, `B_j = M_{1+4j}`,
`C_k = M_{2+4k} + M_{3+4k}`). -/
def relT (Q : Program) (lay : Lay) (z : ℕ → FK) (x k : ℕ) : FE2 :=
  mulY3 (fun j ↦ matZT Q lay (4 * j) z x) (fun j ↦ matZT Q lay (1 + 4 * j) z x) k +
    (matZT Q lay (2 + 4 * k) z x + matZT Q lay (3 + 4 * k) z x)

/-- **The wiring relation at `E2`**: all three coordinates of `A z·B z + D z + W z` vanish at every slot. -/
def WiringRelT (Q : Program) (lay : Lay) (z : ℕ → FK) : Prop :=
  ∀ x k, k < 3 → relT Q lay z x k = 0

/-- **The relation at `E2` is S1's coordinate-split relation** (`E3 ⊗_K E2` is free over `E3` on `1, X`). -/
theorem wiringRelT_iff (Q : Program) (lay : Lay) (hlay : lay.Ok Q) (z : ℕ → FK) :
    WiringRelT Q lay z ↔ WiringRelX Q lay z := by
  -- (A) `matZT` at `m + 4j` is the `j`-th coordinates of `matZX` at `m` and `m + 4`
  have cAdd : ∀ (a b : FE) (j : ℕ), feCoord (a + b) j = feCoord a j + feCoord b j := by
    intro a b j; rcases j with _ | _ | j <;> rfl
  have cZero : ∀ j, feCoord 0 j = 0 := by intro j; rcases j with _ | _ | j <;> rfl
  have cMul : ∀ (a : FE) (k : FK) (j : ℕ), feCoord (a * FE.ofK k) j = feCoord a j * k := by
    intro a k j
    rcases j with _ | _ | j <;> simp only [feCoord, tw_fe_mul_def, FE.ofK] <;> ring_nf <;>
      simp only [tw_fk_ofNat, Nat.reduceMod, Nat.cast_zero, mul_zero, zero_add]
  have cSum : ∀ {α : Type} (l : List α) (f : α → FE) (j : ℕ),
      feCoord (l.map f).sum j = (l.map fun a ↦ feCoord (f a) j).sum := by
    intro α l f j
    induction l with
    | nil => exact cZero j
    | cons a l ih => simp only [List.map_cons, List.sum_cons, cAdd, ih]
  have hEnt : ∀ e : Ent, e.o < 8 → ∀ m j, m < 4 → j < 3 → ∀ x,
      ((splitEnt e).map fun e' : EntT ↦
          if (e'.o == m + 4 * j && e'.x == x) = true then e'.c * FE2.ofK (z e'.y) else 0).sum =
        ⟨feCoord (if (e.o == m && e.x == x) = true then e.c * FE.ofK (z e.y) else 0) j,
         feCoord (if (e.o == m + 4 && e.x == x) = true then e.c * FE.ofK (z e.y) else 0) j⟩ := by
    intro e he m j hm hj x
    unfold splitEnt
    rw [tw_sum_filterMap_ne _ _ _ _ (fun j' hj' ↦ by simp only [Bool.and_eq_true, beq_iff_eq, hj', show FE2.ofK 0 = 0 from rfl, zero_mul, ite_self])]
    obtain ⟨o, ex, ey, c⟩ := e
    simp only at he ⊢
    have key : ∀ j', (o % 4 + 4 * j' == m + 4 * j) = (j' == j && o % 4 == m) := by
      intro j'
      apply Bool.eq_iff_iff.2
      simp only [beq_iff_eq, Bool.and_eq_true]
      exact ⟨fun h ↦ ⟨by omega, by omega⟩, fun h ↦ by omega⟩
    have k0 : (o == m) = (o / 4 == 0 && o % 4 == m) := by
      apply Bool.eq_iff_iff.2
      simp only [beq_iff_eq, Bool.and_eq_true]
      exact ⟨fun h ↦ ⟨by omega, by omega⟩, fun h ↦ by omega⟩
    have k1 : (o == m + 4) = (o / 4 == 1 && o % 4 == m) := by
      apply Bool.eq_iff_iff.2
      simp only [beq_iff_eq, Bool.and_eq_true]
      exact ⟨fun h ↦ ⟨by omega, by omega⟩, fun h ↦ by omega⟩
    rw [show List.range 3 = [0, 1, 2] from rfl]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, key, k0, k1]
    have hs : o / 4 = 0 ∨ o / 4 = 1 := by omega
    generalize o / 4 = s at hs ⊢
    generalize (o % 4 == m) = b1
    generalize (ex == x) = b2
    rcases hs with rfl | rfl <;> cases b1 <;> cases b2 <;> interval_cases j <;>
      simp only [BEq.rfl, Bool.and_false, Bool.and_self, Bool.false_eq_true, ↓reduceIte, Nat.reduceBEq, add_zero, cZero, Bool.and_true, FE2.ofK, xPowT, mul_one, FE2.mul_def, mul_zero, zero_mul, cMul, zero_add, one_ne_zero] <;> rfl
  have hA : ∀ m j, m < 4 → j < 3 → ∀ x,
      matZT Q lay (m + 4 * j) z x = ⟨feCoord (matZX Q lay m z x) j, feCoord (matZX Q lay (m + 4) z x) j⟩ := by
    intro m j hm hj x
    unfold matZT matZX entsT
    rw [tw_foldr_filter, tw_foldr_filter, tw_foldr_filter, tw_sum_flatMap, cSum, cSum, ← tw_fe2_sum_mk]
    apply congrArg
    apply List.map_congr_left
    intro e he
    exact hEnt e (tw_entsX_o Q lay hlay e he) m j hm hj x
  -- (B) the relation's coordinates are those of `relX0`, `relX1` (`E3 ⊗_K E2 = E3 ⊕ E3·X`)
  have hAlg : ∀ (a0 a1 b0 b1 d0 d1 w0 w1 : FE) (k : ℕ), k < 3 →
      mulY3 (fun j ↦ (⟨feCoord a0 j, feCoord a1 j⟩ : FE2)) (fun j ↦ (⟨feCoord b0 j, feCoord b1 j⟩ : FE2)) k +
          ((⟨feCoord d0 k, feCoord d1 k⟩ : FE2) + ⟨feCoord w0 k, feCoord w1 k⟩) =
        ⟨feCoord (a0 * b0 + a1 * b1 + d0 + w0) k,
          feCoord (a0 * b1 + a1 * b0 + FE.ofK FK.x * (a1 * b1) + d1 + w1) k⟩ := by
    intro a0 a1 b0 b1 d0 d1 w0 w1 k hk
    interval_cases k
    · exact tw_alg0 a0 a1 b0 b1 d0 d1 w0 w1
    · exact tw_alg1 a0 a1 b0 b1 d0 d1 w0 w1
    · exact tw_alg2 a0 a1 b0 b1 d0 d1 w0 w1
  have hCongr : ∀ (a a' b b' : ℕ → FE2), (∀ j < 3, a j = a' j) → (∀ j < 3, b j = b' j) →
      ∀ k, mulY3 a b k = mulY3 a' b' k := by
    intro a a' b b' ha hb k
    have a0 := ha 0 (by decide); have a1 := ha 1 (by decide); have a2 := ha 2 (by decide)
    have b0 := hb 0 (by decide); have b1 := hb 1 (by decide); have b2 := hb 2 (by decide)
    rcases k with _ | _ | k <;> simp only [mulY3, a0, a1, a2, b0, b1, b2]
  have hRel : ∀ x k, k < 3 → relT Q lay z x k = ⟨feCoord (relX0 Q lay z x) k, feCoord (relX1 Q lay z x) k⟩ := by
    intro x k hk
    unfold relT
    rw [hCongr _ (fun j ↦ ⟨feCoord (matZX Q lay 0 z x) j, feCoord (matZX Q lay 4 z x) j⟩) _
        (fun j ↦ ⟨feCoord (matZX Q lay 1 z x) j, feCoord (matZX Q lay 5 z x) j⟩)
        (fun j hj ↦ by have h := hA 0 j (by omega) hj x; rwa [Nat.zero_add] at h)
        (fun j hj ↦ hA 1 j (by omega) hj x),
      hA 2 k (by omega) hk x, hA 3 k (by omega) hk x]
    exact hAlg _ _ _ _ _ _ _ _ k hk
  -- (C) an `FE` value is zero iff its three coordinates are
  have hZero : ∀ a : FE, a = 0 ↔ ∀ k < 3, feCoord a k = 0 := by
    intro a
    constructor
    · rintro rfl k _
      exact cZero k
    · intro h
      obtain ⟨c0, c1, c2⟩ := a
      have h0 := h 0 (by omega)
      have h1 := h 1 (by omega)
      have h2 := h 2 (by omega)
      simp only [feCoord] at h0 h1 h2
      subst h0 h1 h2
      rfl
  unfold WiringRelT WiringRelX
  constructor
  · intro h x
    rw [hZero, hZero]
    exact ⟨fun k hk ↦ congrArg FE2.re ((hRel x k hk).symm.trans (h x k hk)),
      fun k hk ↦ congrArg FE2.im ((hRel x k hk).symm.trans (h x k hk))⟩
  · intro h x k hk
    have h' := h x
    rw [hZero, hZero] at h'
    rw [hRel x k hk, h'.1 k hk, h'.2 k hk]
    rfl

/-- **The circuit theorem at `E2`** (S2GT's `holds_of_wiringX`): with the program and twin checks, on a checked
layout, with `z(one) = 1`, the relation at `E2` and the mini-bus obligation give every row relation and every
gated assertion on the memory read off `z`. -/
theorem holds_of_wiringT (Q : Program) (lay : Lay) (z : ℕ → FK) (hwf : Q.wf = true) (htw : Q.twinsOk = true)
    (hlay : lay.Ok Q) (hone : z lay.one = 1) (h : WiringRelT Q lay z) (hrd : ReaddOk Q (memOf lay z)) :
    Q.Holds (memOf lay z) ∧ Q.Asserts (memOf lay z) :=
  holds_of_wiringX Q lay z hwf htw hlay hone ((wiringRelT_iff Q lay hlay z).mp h) hrd

/-! ## `Φ_Q` at `E2` in 45 variables -/

/-- The selector bits: `m` (2) then `j` (2). -/
abbrev selBitsT : ℕ := 4

/-- **`Φ_Q`'s variables at `E2`**: the selector (4), `x` (20), `y` (21). -/
abbrev phiVarsT : ℕ := selBitsT + xVars + yVars

/-- An entry's index on the 45-variable cube: `o'` the low 4 bits, then `x`, then `y`. -/
def EntT.idx (e : EntT) : ℕ := e.o + 16 * (e.x + 2 ^ xVars * e.y)

/-- `eq(r, ·)` at a cube point, over `FE2` (characteristic 2: `1 − r = 1 + r`). -/
def eqWT : List FE2 → ℕ → FE2
  | [], _ => 1
  | r :: rs, x => (if x % 2 = 1 then r else 1 + r) * eqWT rs (x / 2)

/-- **`Φ_Q` natively at `E2`**, at a point of `phiVarsT` coordinates (`o' ++ x ++ y`). -/
def PhiQFT (Q : Program) (lay : Lay) (pt : List FE2) : FE2 :=
  (entsT Q lay).foldr (fun e acc ↦ e.c * eqWT pt e.idx + acc) 0

/-- `E2` as machine words. -/
def ofE2 (a : E2) : FE2 := ⟨FK.ofBF64 a.re, FK.ofBF64 a.im⟩

/-- **`Φ_Q` over `E2`** (A23's `Φ` at S2GT, 45 variables). -/
def PhiQT (Q : Program) (lay : Lay) (pt : List E2) : E2 := FE2.toE2 (PhiQFT Q lay (pt.map ofE2))

/-- **Matrix `o'`'s extension at `(r_x, r_y)`** natively (`rxy = r_x ++ r_y`). -/
def matMleFT (Q : Program) (lay : Lay) (o : ℕ) (rxy : List FE2) : FE2 :=
  ((entsT Q lay).filter fun e ↦ e.o == o).foldr (fun e acc ↦ e.c * eqWT rxy (e.x + 2 ^ xVars * e.y) + acc) 0

/-- Matrix `o'`'s extension over `E2`. -/
def matMleT (Q : Program) (lay : Lay) (o : ℕ) (rxy : List E2) : E2 :=
  FE2.toE2 (matMleFT Q lay o (rxy.map ofE2))

/-! ## The decomposition the fast evaluator uses -/

/-- **Piece `(s, j)`**: S1's coordinate-`s` entries' `j`-th `K` coordinates, as roll 8's 43-variable `Φ` (matrix
`m` in 2 bits, `x`, `y`) at an `E2` point. -/
def PhiPieceFT (Q : Program) (lay : Lay) (s j : ℕ) (pt : List FE2) : FE2 :=
  ((entsX Q lay).filter fun e ↦ e.o / 4 == s).foldr
    (fun e acc ↦ FE2.ofK (feCoord e.c j) * eqWT pt (e.o % 4 + 4 * (e.x + 2 ^ xVars * e.y)) + acc) 0

/-- The `j` selector at bits `(p₂, p₃)`: `j = 0, 1, 2` is `(0,0), (1,0), (0,1)`. -/
def selJT (j : ℕ) (p₂ p₃ : FE2) : FE2 :=
  match j with
  | 0 => (1 + p₂) * (1 + p₃)
  | 1 => p₂ * (1 + p₃)
  | _ => (1 + p₂) * p₃

/-- **The fast evaluator's form**: `Σ_{s<2, j<3} X^s·sel_j(p₂, p₃)·ev s j (p')`, `p'` the point without bits 2–3;
`ev` the six pieces' evaluators (E2F-Q's compiled evaluator generic in the point field). -/
def PhiQCT (ev : ℕ → ℕ → List FE2 → FE2) (pt : List FE2) : FE2 :=
  let p' := pt.take 2 ++ pt.drop 4
  ((List.range 2).map fun s ↦ ((List.range 3).map fun j ↦
    xPowT s * selJT j (pt.getD 2 0) (pt.getD 3 0) * ev s j p').sum).sum

/-- **`PhiQCT_eq`**: on a checked layout, with evaluators that are the pieces, the fast form is `Φ_Q` at `E2`
(E2F-LEAD: stated by E2F-T on day 0; the pieces' evaluator and its equality are E2F-Q's). -/
theorem PhiQCT_eq (Q : Program) (lay : Lay) (hlay : lay.Ok Q) (ev : ℕ → ℕ → List FE2 → FE2)
    (hev : ∀ s j pt, s < 2 → j < 3 → pt.length = phiVars → ev s j pt = PhiPieceFT Q lay s j pt)
    (pt : List FE2) (hpt : pt.length = phiVarsT) :
    PhiQCT ev pt = PhiQFT Q lay pt := by
  -- the bits `(p₂, p₃)` of a split entry's index are its `j` selector
  have hSplit : ∀ (p0 p1 p2 p3 : FE2) (rest : List FE2) (m j R : ℕ), m < 4 → j < 3 →
      eqWT (p0 :: p1 :: p2 :: p3 :: rest) (m + 4 * j + 16 * R) =
        selJT j p2 p3 * eqWT (p0 :: p1 :: rest) (m + 4 * R) := by
    intro p0 p1 p2 p3 rest m j R hm hj
    have hstep : ∀ (r : FE2) (rs : List FE2) (b x : ℕ), b < 2 →
        eqWT (r :: rs) (b + 2 * x) = (if b = 1 then r else 1 + r) * eqWT rs x := by
      intro r rs b x hb
      rw [eqWT, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb, Nat.add_mul_div_left _ _ two_pos,
        Nat.div_eq_of_lt hb, Nat.zero_add]
    have hm2 : m % 2 < 2 := Nat.mod_lt _ two_pos
    have hj2 : j % 2 < 2 := Nat.mod_lt _ two_pos
    have hmd : m / 2 < 2 := by omega
    have hjd : j / 2 < 2 := by omega
    rw [show m + 4 * j + 16 * R = m % 2 + 2 * (m / 2 + 2 * (j % 2 + 2 * (j / 2 + 2 * R))) by omega,
      show m + 4 * R = m % 2 + 2 * (m / 2 + 2 * R) by omega,
      hstep p0 (p1 :: p2 :: p3 :: rest) _ _ hm2, hstep p1 (p2 :: p3 :: rest) _ _ hmd,
      hstep p2 (p3 :: rest) _ _ hj2, hstep p3 rest _ _ hjd, hstep p0 (p1 :: rest) _ _ hm2, hstep p1 rest _ _ hmd]
    generalize (if m % 2 = 1 then p0 else 1 + p0) = A
    generalize (if m / 2 = 1 then p1 else 1 + p1) = B
    generalize eqWT rest R = E
    interval_cases j <;> simp only [selJT, Nat.reduceMod, Nat.reduceDiv, Nat.reduceEqDiff, ↓reduceIte] <;> ring
  -- one S1 entry's split entries: `X^s` times the three coordinates' selected pieces
  have hEnt : ∀ (e : Ent) (p0 p1 p2 p3 : FE2) (rest : List FE2),
      ((splitEnt e).map fun e' ↦ e'.c * eqWT (p0 :: p1 :: p2 :: p3 :: rest) e'.idx).sum =
        xPowT (e.o / 4) *
          (selJT 0 p2 p3 * (FE2.ofK (feCoord e.c 0) *
              eqWT (p0 :: p1 :: rest) (e.o % 4 + 4 * (e.x + 2 ^ xVars * e.y))) +
            selJT 1 p2 p3 * (FE2.ofK (feCoord e.c 1) *
              eqWT (p0 :: p1 :: rest) (e.o % 4 + 4 * (e.x + 2 ^ xVars * e.y))) +
            selJT 2 p2 p3 * (FE2.ofK (feCoord e.c 2) *
              eqWT (p0 :: p1 :: rest) (e.o % 4 + 4 * (e.x + 2 ^ xVars * e.y)))) := by
    intro e p0 p1 p2 p3 rest
    unfold splitEnt
    rw [tw_sum_filterMap_ne _ _ _ _ (fun j' hj' ↦ by simp only [hj', show FE2.ofK 0 = 0 from rfl, zero_mul])]
    rw [show List.range 3 = [0, 1, 2] from rfl]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, EntT.idx]
    have hm : e.o % 4 < 4 := Nat.mod_lt _ (by decide)
    rw [hSplit p0 p1 p2 p3 rest (e.o % 4) 0 (e.x + 2 ^ xVars * e.y) hm (by decide),
      hSplit p0 p1 p2 p3 rest (e.o % 4) 1 (e.x + 2 ^ xVars * e.y) hm (by decide),
      hSplit p0 p1 p2 p3 rest (e.o % 4) 2 (e.x + 2 ^ xVars * e.y) hm (by decide)]
    ring
  obtain ⟨p0, p1, p2, p3, rest, rfl⟩ : ∃ p0 p1 p2 p3 rest, pt = p0 :: p1 :: p2 :: p3 :: rest := by
    match pt, hpt with
    | p0 :: p1 :: p2 :: p3 :: rest, _ => exact ⟨p0, p1, p2, p3, rest, rfl⟩
  have hrest : (p0 :: p1 :: rest).length = phiVars := by
    simp only [List.length_cons, phiVarsT, phiVars, selBitsT] at hpt ⊢; omega
  unfold PhiQCT
  simp only [List.getD_cons_succ, List.getD_cons_zero, List.take_succ_cons, List.take_zero,
    List.drop_succ_cons, List.drop_zero, List.cons_append, List.nil_append]
  rw [show List.range 2 = [0, 1] from rfl, show List.range 3 = [0, 1, 2] from rfl]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [hev 0 0 (p0 :: p1 :: rest) (by decide) (by decide) hrest, hev 0 1 (p0 :: p1 :: rest) (by decide) (by decide) hrest,
    hev 0 2 (p0 :: p1 :: rest) (by decide) (by decide) hrest, hev 1 0 (p0 :: p1 :: rest) (by decide) (by decide) hrest,
    hev 1 1 (p0 :: p1 :: rest) (by decide) (by decide) hrest, hev 1 2 (p0 :: p1 :: rest) (by decide) (by decide) hrest]
  unfold PhiPieceFT PhiQFT entsT
  simp only [tw_foldr_sum, tw_sum_filter_map, tw_sum_flatMap, ← List.sum_map_mul_left, ← List.sum_map_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  rw [hEnt]
  have hs : e.o / 4 = 0 ∨ e.o / 4 = 1 := by have := tw_entsX_o Q lay hlay e he; omega
  rcases hs with h | h <;> simp only [h] <;> norm_num [xPowT] <;> ring

/-- **The fast form at `E2`'s own type**: `Φ_Q` over `E2` (A23's `PhiQT`) is the fast form through the executable field,
under `PhiQCT_eq`'s hypotheses (the bridge an `ev`-based `V_S` needs). -/
theorem PhiQT_eq_fast (Q : Program) (lay : Lay) (hlay : lay.Ok Q) (ev : ℕ → ℕ → List FE2 → FE2)
    (hev : ∀ s j pt, s < 2 → j < 3 → pt.length = phiVars → ev s j pt = PhiPieceFT Q lay s j pt)
    (pt : List E2) (hpt : pt.length = phiVarsT) :
    PhiQT Q lay pt = FE2.toE2 (PhiQCT ev (pt.map ofE2)) := by
  rw [PhiQT, PhiQCT_eq Q lay hlay ev hev _ (by rw [List.length_map, hpt])]

end Lvm.Typed

end ScopeLvmE2TWiring
