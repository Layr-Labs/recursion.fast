import DynamicMatrix76Rows
import PrivateRows
import PhysicalBridge
import UnifiedFast
import DynamicMatrix76Fast
section
section
namespace Trial.Entry.DynamicMatrix.Symbolic
open Lvm Lvm.E2V Lvm.Typed Lvm.Loop.Build Lvm6 Lvm6.V
open LeanVM.Parameters LeanVM.Protocol.Whir
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
abbrev Address := Nat × Option Nat
abbrev Key := Address × List Nat
abbrev Term := Key × FE2
abbrev Form := List Term
def resolve (v : Values) (a : Address) : Nat :=
  a.1 + (a.2.map fun i => 1048576 + v.offsets.getD i 0).getD 0
noncomputable def factor (v : Values) (xs : List Nat) : K :=
  (xs.map fun i => FK.toBF64 (v.coeff.getD i 0)).prod
noncomputable def lower (v : Values) (f : Form) : Sparse.Form :=
  f.map fun t => (resolve v t.1.1,t.2.toE2 * algebraMap K E2 (factor v t.1.2))
noncomputable def value (v : Values) (z : Sparse.Memory) (t : Term) : E2 :=
  t.2.toE2 * algebraMap K E2 (factor v t.1.2) * algebraMap K E2 (z (resolve v t.1.1))
noncomputable def total (v : Values) (z : Sparse.Memory) (f : Form) : E2 :=
  (f.map (value v z)).sum
theorem lower_eval (v : Values) (z : Sparse.Memory) (f : Form) :
    Sparse.eval (lower v f) z = total v z f := by
  simp [Sparse.eval,lower,total,List.map_map,Function.comp_def]
  rfl
def tag (k : Key) := ((k.1.1 * 1757 + k.1.2.getD 1756) * 11138 + k.2.headD 11137)
def le (a b : Term) := decide (tag a.1 ≤ tag b.1)
def push (t : Term) (f : Form) :=
  if t.2 = 0 then f else
  match f with
  | [] => [t]
  | h :: l =>
    if t.1 = h.1 then
      if t.2 + h.2 = 0 then l else (h.1,t.2 + h.2) :: l
    else t :: f
def check (p m : Form) : Bool :=
  decide (p = m) || (((p ++ m).mergeSort le).foldr push []).isEmpty
theorem push_ok (v : Values) (z : Sparse.Memory) (t : Term) (f : Form) :
    total v z (push t f) = value v z t + total v z f := by
  unfold push
  split
  · rename_i h
    simp [value,h]
  · cases f with
    | nil => simp [total]
    | cons h l =>
      simp only
      split
      · rename_i eq
        have add : value v z (h.1,t.2 + h.2) = value v z t + value v z h := by
          simp [value,eq,FE2.toE2_add,add_mul]
        split
        · rename_i zero
          have e : value v z t + value v z h = 0 := by rw [← add,zero]; simp [value]
          simp [total,← add_assoc,e]
        · simp [total,add,add_assoc]
      · simp [total]
theorem check_ok (v : Values) (z : Sparse.Memory) (p m : Form) (h : check p m = true) :
    Sparse.eval (lower v p) z = Sparse.eval (lower v m) z := by
  rw [check,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with rfl | h
  · rfl
  have fold (l : Form) : total v z (l.foldr push []) = total v z l := by
    induction l with
    | nil => rfl
    | cons t l ih => rw [List.foldr_cons,push_ok,ih]; simp [total]
  have sorted : total v z ((p++m).mergeSort le) = total v z (p++m) :=
    ((List.mergeSort_perm (p++m) le).map (value v z)).sum_eq
  have zero := fold ((p++m).mergeSort le)
  rw [List.isEmpty_iff.mp h,sorted] at zero
  have e : 0 = total v z p + total v z m := by simpa [total] using zero
  rw [lower_eval,lower_eval]
  calc
    _ = total v z p + (total v z m + total v z m) := by rw [CharTwo.add_self_eq_zero,add_zero]
    _ = _ := by rw [← add_assoc,← e,zero_add]
abbrev Step := Key × FK
abbrev Plan := Nat → List Step
abbrev Rows := Nat → Fin 4 → Form
def image (s : Plan) (a : Address) : List Step :=
  if a.2.isSome || decide (1048576 ≤ a.1) then [((a,[]),1)] else s a.1
def scale (c : FE2) (x : FK) := if x = 1 then c else FE2.mulK c x
theorem scale_eq (c : FE2) (x : FK) : scale c x = c * FE2.ofK x := by
  by_cases h : x = 1
  · rw [h,scale,ite_eq_left rfl,show FE2.ofK 1 = 1 from rfl,mul_one]
  · rw [scale,ite_eq_right h,fe2MulK_eq]
def substTerm (t : Term) (u : Step) : Term :=
  ((u.1.1,t.1.2 ++ u.1.2),scale t.2 u.2)
def expand (s : Plan) (f : Form) :=
  f.flatMap fun t => (image s t.1.1).map (substTerm t)
def pass (s : Plan) (r : Rows) : Rows := fun i k => expand s (r i k)
noncomputable def readStep (v : Values) (t : Step) : Nat × K :=
  (resolve v t.1.1,t.2.toBF64 * factor v t.1.2)
noncomputable def inv (v : Values) (s : Plan) : Sparse.Inverse :=
  fun i => (image s (i,none)).map (readStep v)
noncomputable def rows (v : Values) (r : Rows) : Sparse.Rows :=
  fun i k => lower v (r i k)
theorem inv_ok (v : Values) (s : Plan) (a : Address) :
    inv v s (resolve v a) = (image s a).map (readStep v) := by
  obtain ⟨y,_|j⟩ := a
  · simp [resolve,inv]
  · have hi : 1048576 ≤ resolve v (y,some j) := by simp [resolve]; omega
    simp only [inv,image,hi,decide_true,Bool.or_true,Option.isSome_some,Bool.true_or,ite_true]
    simp [readStep,resolve]
theorem expand_ok (v : Values) (s : Plan) (f : Form) :
    lower v (expand s f) = Sparse.expand (inv v s) (lower v f) := by
  induction f with
  | nil => simp [lower,expand,Sparse.expand]
  | cons t l ih =>
    simp only [lower,expand,Sparse.expand,List.flatMap_cons,List.map_append,List.map_cons,
      inv_ok,List.map_map,Function.comp_def] at ih ⊢
    rw [ih]
    apply congrArg (· ++ _)
    apply List.map_congr_left
    intro u _
    simp [substTerm,scale_eq,readStep,factor,map_mul]
    ac_rfl
theorem pass_ok (v : Values) (s : Plan) (r : Rows) :
    rows v (pass s r) = Sparse.pass (inv v s) (rows v r) := by
  funext i k
  exact expand_ok _ _ _
def verify (p m : Rows) (i : Nat) :=
  check (p i 0) (m i 0) && check (p i 1) (m i 1) &&
  check (p i 2 ++ p i 3) (m i 2 ++ m i 3)
theorem verify_ok (v : Values) (p m : Rows) (a b c : Plan)
    (ok : ∀ i, verify p (pass c (pass b (pass a m))) i = true) :
    Sparse.Matches (rows v p)
      (Sparse.pass (inv v c) (Sparse.pass (inv v b) (Sparse.pass (inv v a) (rows v m)))) := by
  rw [← pass_ok,← pass_ok,← pass_ok]
  intro i w
  have h := ok i
  simp only [verify,Bool.and_eq_true] at h
  refine ⟨check_ok v w _ _ h.1.1,check_ok v w _ _ h.1.2,?_⟩
  simpa only [rows,lower,List.map_append] using check_ok v w _ _ h.2
def bounded (n : Nat) (r : Rows) : Rows :=
  fun i k => if i < n then r i k else []
@[inline] def through {α : Type} (s : Plan) (next : α → Term → α)
    (acc : α) (t : Term) : α :=
  (image s t.1.1).foldl (fun u x => next u (substTerm t x)) acc
theorem through_eq {α : Type} (s : Plan) (next : α → Term → α)
    (f : Form) (acc : α) :
    f.foldl (through s next) acc = (expand s f).foldl next acc := by
  induction f generalizing acc with
  | nil => rfl
  | cons t ts ih =>
    rw [List.foldl_cons,ih]
    simp only [expand,List.flatMap_cons,List.foldl_append,List.foldl_map,through]
def fused (a b c : Plan) (m : Rows) : Rows := fun i k =>
  ((m i k).foldl (through a (through b (through c (fun (ts : Form) t => t :: ts)))) []).reverse
theorem fused_eq (a b c : Plan) (m : Rows) :
    fused a b c m = pass c (pass b (pass a m)) := by
  funext i k
  rw [fused,through_eq,through_eq,through_eq]
  have rev (ts acc : Form) : ts.foldl (fun l t => t :: l) acc = ts.reverse ++ acc := by
    induction ts generalizing acc with
    | nil => rfl
    | cons t ts ih => simp only [List.foldl_cons,ih,List.reverse_cons,List.append_assoc,List.singleton_append]
  rw [rev,List.append_nil,List.reverse_reverse]
  rfl
def checkFinite (n : Nat) (p m : Rows) (a b c : Plan) : Bool :=
  (List.range n).all (verify p (fused a b c m))
theorem finite_ok (v : Values) (n : Nat) (p m : Rows) (a b c : Plan)
    (ok : checkFinite n p m a b c = true) :
    Sparse.Matches (rows v (bounded n p))
      (Sparse.pass (inv v c) (Sparse.pass (inv v b)
        (Sparse.pass (inv v a) (rows v (bounded n m))))) := by
  rw [checkFinite,fused_eq] at ok
  apply verify_ok
  intro i
  by_cases h : i < n
  · have eq := List.all_eq_true.mp ok i (List.mem_range.mpr h)
    simpa only [bounded,verify,pass,h,ite_true] using eq
  · simp [verify,bounded,pass,h,expand,check]
end Trial.Entry.DynamicMatrix.Symbolic
end
section
namespace Trial.Entry.DynamicMatrix.Symbolic
open Lvm Lvm.E2V Lvm.E2T Lvm.Typed Lvm.Loop Lvm.Loop.Build Lvm6 Lvm6.V Lvm6.Ty Lvm6.PhB
open LeanVM.Parameters Packed674.Shared
set_option autoImplicit false
set_option maxHeartbeats 140000
set_option maxRecDepth 8192
def fixed (e : EntT) : Term := (((e.y,none),[]),e.c)
def plain (p : Patch) : Bool :=
  if p.field = 0 then decide (1048576 ≤ p.base.y)
  else if p.field = 1 then p.base.c.im == 0 else p.base.c.re == 0
def atom (p : Patch) : Term :=
  if p.field = 0 then (((p.base.y-1048576,some p.idx),[]),p.base.c)
  else (((p.base.y,none),[p.idx]),if p.field = 1 then 1 else ⟨0,1⟩)
noncomputable def den (v : Values) (t : Term) :=
  (resolve v t.1.1,t.2.toE2 * algebraMap K E2 (factor v t.1.2))
theorem fixed_den (v : Values) (e : EntT) : den v (fixed e) = (e.y,cE e) := by
  simp [den,fixed,resolve,factor,cE]
theorem patch_den (v : Values) (p : Patch) (ok : validPatch p = true) (hp : plain p = true) :
    let e := unpackEntry (patchWord v p)
    e.x = p.base.x ∧ e.o = p.base.o ∧ den v (atom p) = (e.y,cE e) := by
  rcases p with ⟨⟨o,x,y,⟨a,b⟩⟩,field,i⟩
  simp only [validPatch,Bool.and_eq_true,decide_eq_true_eq] at ok
  have ho : o < 4 := by omega
  have hx : x < 1048576 := by omega
  by_cases h : field = 0
  · have hy : 1048576 ≤ y := by simpa [plain,h] using hp
    have e : patchWord v ⟨⟨o,x,y,⟨a,b⟩⟩,field,i⟩ =
        packEntry ⟨o,x,y+v.offsets.getD i 0,⟨a,b⟩⟩ := by
      simp only [patchWord,packEntry,h,ite_true,Nat.shiftLeft_eq]
      congr 1; omega
    rw [e,roundtrip _ ho hx]
    simp [atom,h,den,factor,cE,resolve]
    omega
  by_cases h1 : field = 1
  · have hb : b = 0 := by simpa [plain,h,h1] using hp
    subst b
    have e : patchWord v ⟨⟨o,x,y,⟨a,0⟩⟩,field,i⟩ =
        packEntry ⟨o,x,y,FE2.ofK (v.coeff.getD i 0)⟩ := by simp [patchWord,h1,packEntry,FE2.ofK]
    rw [e,roundtrip _ ho hx]
    simp [atom,h1,den,factor,cE,resolve]
    rfl
  · have ha : a = 0 := by simpa [plain,h,h1] using hp
    subst a
    have e : patchWord v ⟨⟨o,x,y,⟨0,b⟩⟩,field,i⟩ =
        packEntry ⟨o,x,y,⟨0,v.coeff.getD i 0⟩⟩ := by simp [patchWord,h,h1,packEntry]
    rw [e,roundtrip _ ho hx]
    have eq : (⟨0,v.coeff.getD i 0⟩ : FE2) = ⟨0,1⟩ * FE2.ofK (v.coeff.getD i 0) := by
      rw [mul_comm,show (⟨0,1⟩ : FE2) = xPowT 1 from rfl,ofK_mul_xPowT]
      rfl
    simp [atom,h,h1,den,factor,cE,resolve]
    rw [Array.getD_eq_getD_getElem?] at eq
    rw [eq]
    simp
    exact Or.inl rfl
def select {α : Type} (es : List α) (base : α → EntT) (term : α → Term) (i : Nat) (k : Fin 4) :=
  (es.filter fun e => decide (inOE k.val (base e).o ∧ (base e).x = i)).map term
theorem select_ok {α : Type} (v : Values) (es : List α) (base : α → EntT)
    (term : α → Term) (f : α → EntT) (i : Nat) (k : Fin 4)
    (ok : ∀ e ∈ es, (f e).x = (base e).x ∧ (f e).o = (base e).o ∧ den v (term e) = ((f e).y,cE (f e))) :
    lower v (select es base term i k) = formRows (es.map f) i k := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨hx,ho,eq⟩ := ok e List.mem_cons_self
    specialize ih fun u hu => ok u (List.mem_cons_of_mem _ hu)
    simp only [select,List.filter_cons,List.map_cons,formRows,hx,ho,lower,den] at *
    split <;> simp only [List.map_cons,eq,ih]
def packed (t : Template) : Rows := fun i k =>
  select (constantRows t) visible (fixed ∘ visible) i k ++ select t.patches.toList Patch.base atom i k
theorem packed_ok (t : Template) (ok : valid t = true)
    (hp : t.patches.toList.all plain = true) (a b : Array Nat) :
    rows (values a b) (packed t) = formRows (sourceRows t a b) := by
  funext i k
  simp only [valid,Bool.and_eq_true] at ok
  have h := ok.2
  have c := select_ok (values a b) (constantRows t) visible (fixed ∘ visible) visible i k
    (fun e _ => ⟨rfl,rfl,fixed_den _ _⟩)
  have p := select_ok (values a b) t.patches.toList Patch.base atom
    (fun p => unpackEntry (patchWord (values a b) p)) i k
    (fun e he => patch_den _ _ (List.all_eq_true.mp h e he) (List.all_eq_true.mp hp e he))
  simp only [rows,packed,lower,List.map_append,formRows,sourceRows,List.filter_append] at c p ⊢
  rw [c,p]
end Trial.Entry.DynamicMatrix.Symbolic
end
section
namespace Trial.Entry.DynamicMatrix.Symbolic
open Lvm Lvm.E2V Lvm.E2T Lvm.Typed Lvm.Loop Lvm.Loop.Build Lvm6 Lvm6.V Lvm6.Ty Lvm6.PhB
open LeanVM.Parameters Packed674.Shared
set_option autoImplicit false
set_option maxHeartbeats 140000
set_option maxRecDepth 8192
def index {α : Type} (n : Nat) (base : α → EntT) (es : List α) : Array (List α) :=
  es.foldr (fun e a => a.modify (base e).x (e :: ·)) (Array.replicate n [])
theorem lookup {α : Type} (n : Nat) (base : α → EntT) (es : List α)
    (i : Nat) (hi : i < n) :
    (index n base es)[i]? = some (es.filter fun e => (base e).x == i) := by
  induction es with
  | nil => simp [index,hi]
  | cons e es ih =>
    simp only [index,List.foldr_cons,Array.getElem?_modify] at ih ⊢
    by_cases h : (base e).x = i <;> simp [h,ih]
def indexed {α : Type} (n : Nat) (es : List α) (base : α → EntT) (term : α → Term) : Rows :=
  let cache := index n base es
  fun i k => select (cache.getD i []) base term i k
theorem indexed_ok {α : Type} (n : Nat) (es : List α) (base : α → EntT)
    (term : α → Term) (i : Nat) (hi : i < n) (k : Fin 4) :
    indexed n es base term i k = select es base term i k := by
  simp only [indexed,Array.getD_eq_getD_getElem?,lookup _ _ _ i hi]
  simp only [select,List.filter_filter,Option.getD_some]
  apply congrArg (List.map term)
  apply congrArg (fun f => es.filter f)
  funext e
  by_cases h : (base e).x = i <;> simp [h]
def fastPacked (t : Template) : Rows :=
  let cs := indexed 524288 (constantRows t) visible (fixed ∘ visible)
  let ps := indexed 524288 t.patches.toList Patch.base atom
  fun i k => cs i k ++ ps i k
theorem fast_ok (t : Template) (ok : valid t = true)
    (hp : t.patches.toList.all plain = true) (a b : Array Nat) :
    rows (values a b) (bounded 524288 (fastPacked t)) = formRows (sourceRows t a b) := by
  funext i k
  by_cases h : i < 524288
  · rw [← packed_ok t ok hp]
    simp only [rows,bounded,h,ite_true,fastPacked,indexed_ok _ _ _ _ i h,packed]
  · have empty : ((sourceRows t a b).filter fun e =>
        decide (inOE k.val e.o ∧ e.x = i)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro e he
      have := below t ok a b e he
      simp only [decide_eq_true_eq]
      omega
    simp only [rows,bounded,ite_eq_right h,formRows,empty,lower,List.map_nil]
def compare (t : Template) (raw : Rows) (release first second : Plan) : Bool :=
  t.patches.toList.all plain &&
  checkFinite 524288 (fastPacked t) raw release first second
theorem compare_ok (t : Template) (ok : valid t = true)
    (raw : Rows) (release first second : Plan)
    (test : compare t raw release first second = true) (a b : Array Nat) :
    let v := values a b
    Sparse.Matches (formRows (sourceRows t a b))
      (Sparse.pass (inv v second) (Sparse.pass (inv v first)
        (Sparse.pass (inv v release) (rows v (bounded 524288 raw))))) := by
  simp only [compare,Bool.and_eq_true] at test
  rw [← fast_ok t ok test.1]
  exact finite_ok _ _ _ _ _ _ _ test.2
open Packed674 Packed674.Columns14.Internal Packed674.Compact.Matrix in
theorem recover_compared (t : Template) (ok : checked t = true)
    (raw : Rows) (release first second : Plan)
    (test : compare t raw release first second = true) (a b : Array Nat) (z : Sparse.Memory)
    (sat : ZeroOnF (rawDelta (Shared.table (entries76 t a b) z)) [] xVars) :
    let v := values a b
    (∀ i, Sparse.row (rows v (bounded 524288 raw)) i
      (Sparse.lift (inv v release) (Sparse.lift (inv v first)
        (Sparse.lift (inv v second) (z ∘ relocate)))) = 0) ∧
    (∀ r ∈ physical, satisfied z (translate r)) := by
  obtain ⟨good,rev⟩ := checked_ok t ok
  let v := values a b
  exact lift_rows t good rev a b z (inv v release) (inv v first) (inv v second) (rows v (bounded 524288 raw))
    (compare_ok t good raw release first second test a b) sat
end Trial.Entry.DynamicMatrix.Symbolic
end
end
section
section
namespace Trial.Entry.DynamicMatrix.Child
open Lvm Lvm.E2V Lvm.E2T Lvm.Typed Lvm.Loop Lvm.Loop.Build Lvm6 Lvm6.V Lvm6.Ty Lvm6.PhB
open LeanVM.Parameters Packed674.Shared Packed674.Compact.Matrix
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
def decode (e : FE2 × Nat) : EntT := unpackEntry (e.2,e.1.re,e.1.im)
def generated (q : Program) (ly : Lay) :=
  (V.rowsKG q ly).toList.map decode
theorem decode_key (e : EntT) (ho : e.o < 4) (hx : e.x < 1048576) :
    decode (keyE e) = e := by
  have eq : ((keyE e).2,(keyE e).1.re,(keyE e).1.im) = packEntry e := by
    unfold keyE EntT.idxE packEntry
    change (e.o + 4*(e.x+1048576*e.y),e.c.re,e.c.im) = _
    congr 1; omega
  rw [decode,eq,roundtrip _ ho hx]
theorem generated_perm (q : Program) (ly : Lay) (ok : ly.Ok q) :
    (generated q ly).Perm (Ty.entsE q ly) := by
  have eq := Packed674.Compact.any_row_sum q ly (fun x => ({x} : Multiset EntT))
  rw [Packed674.Compact.singleton_sum,Packed674.Compact.singleton_sum] at eq
  have perm : ((rowIs q ly).flatMap (rowE q ly)).Perm (Ty.entsE q ly) := Quotient.exact eq.symm
  rw [generated,V.rowsKG_eq,V.rowsK_toList _ _ ok,List.map_map]
  apply (perm.map (decode ∘ keyE)).trans
  apply List.Perm.of_eq
  refine Eq.trans (List.map_congr_left (g := id) ?_) (List.map_id ..)
  intro e he
  obtain ⟨ho,hx,_⟩ := Ty.entsE_fit q ly ok e he
  exact decode_key e ho hx
noncomputable def words (z : Sparse.Memory) : Nat → FK := fun i => FK.ofBF64 (z i)
theorem wiring (q : Program) (ly : Lay) (ok : ly.Ok q)
    (z : Sparse.Memory) (sat : ∀ i, Sparse.row (formRows (generated q ly)) i z = 0) :
    WiringRelE q ly (words z) := by
  have same : Packed674.Shared.table (generated q ly) z = Packed674.Shared.table (Ty.entsE q ly) z := by
    funext k i
    exact ((generated_perm q ly ok).map _).sum_eq
  let cols : Columns := fun i => [i]
  have bound : ∀ i < 2^yVars, ∀ j ∈ cols i, j < 2^yVars := by
    intro i hi j hj
    have : j = i := by simpa [cols] using hj
    exact this ▸ hi
  have sub : Packed674.Compact.Matrix.substitute cols (Ty.entsE q ly) = Ty.entsE q ly := by
    simp [Packed674.Compact.Matrix.substitute,cols]
  have restoreZ : Packed674.Compact.Matrix.restore cols z = words z := by
    funext i; simp [Packed674.Compact.Matrix.restore,cols,words]
  apply wiringRelE_of_zeroOn q ly ok
  rw [zeroOnF_nil]
  intro i hi
  have h := sat i
  rw [form_delta,same,rawDelta] at h
  have wire (k : Nat) (hk : k < 3) : Packed674.Shared.table (Ty.entsE q ly) z k i = colE q ly (words z) k i :=
    by simpa only [sub,restoreZ] using base_table cols bound q ly ok z k i hk hi
  rw [wire 0 (by decide),wire 1 (by decide),wire 2 (by decide)] at h
  rw [← zeroGE_bits q ly _ hi]
  simpa only [zeroGE,zfinE,vals3,List.getD_cons_zero,List.getD_cons_succ,mleXE_bits hi] using h
end Trial.Entry.DynamicMatrix.Child
end
section
namespace Trial.Entry.DynamicMatrix.Child
open Packed674.Unified Packed674.Unified.Terminal Lvm Lvm.Typed Lvm6 Lvm6.Inner4Ary
open Lvm6.Inner4Ary.Asm Lvm6.Q Lvm6.QK Lvm6.QC Lvm6.QD Lvm6.Node Lvm6.Node.Dep Lvm6.Leaf.Dep
open Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm.QSig Lvm.Bits Lvm.BitsTab
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Cost
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
def schedule := items Replay.cfg.shape
def geometry := mkGeo4 Replay.cfg.shape.levels Replay.plan schedule
def openings := opensOnly4 Replay.cfg.shape.levels schedule
def before (a b : Array Nat) : BM (TreeOutC × PureOutE × SigOut) := do
  let (t,o) ← reduce
  publicLinks Replay.plan Auth.first Auth.second a b
  let so ← header Replay.cfg sigI4
  pure (t,o,so)
def code (a b : Array Nat) : BM Unit := do
  let (t,o,_) ← before a b
  finish Replay.cfg geometry Replay.plan openings (positions Auth.first a)
    (positions Auth.second b) t o layLeaf4 layPure4 ccbC gateC
def child (a b : Array Nat) := Lvm.VF.toProgramF nK 0 (code a b)
def spec (a b : Array Nat) : LSpec :=
  let so := (before a b ⟨nK,0⟩).1.2.2
  let sp := sigSpecsW sigI4 so (fun _ => noPl) ++ [digestParts sigI4]
  let powers := powAnsOf Replay.plan
  { specification with
    auxWords := auxWordsOfInner4 powers sp, auxOf := auxOfInner4 powers sp,
    cst := [(zC,[0]),(qtC,qltData6F Replay.plan layout)] }
def checkedLayout (q : Program) (s : LSpec) : Option {ly : Lay // ly.Ok q} :=
  match Matrix.solve q s with
  | .error _ => none
  | .ok l =>
    if h : Gsp.okBX l.lay q = true then
      some ⟨l.lay,by rw [Gsp.okBX_eq,Bool.and_eq_true] at h; exact h.1⟩
    else none
def solve (a b : Array Nat) := checkedLayout (child a b) (spec a b)
end Trial.Entry.DynamicMatrix.Child
end
section
namespace Trial.Entry.DynamicMatrix.Symbolic
open Lvm Lvm.E2V Lvm.E2T Lvm.Typed Lvm.Loop Lvm.Loop.Build Lvm6 Lvm6.V Lvm6.Ty Lvm6.PhB
open LeanVM.Parameters Packed674.Shared
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
inductive Raw where
  | constant : EntT → Raw
  | variableWord : Patch → Raw
def Raw.base : Raw → EntT
  | .constant e => e
  | .variableWord p => p.base
def Raw.symbol : Raw → Term
  | .constant e => fixed e
  | .variableWord p => atom p
def Raw.apply (v : Values) : Raw → EntT
  | .constant e => e
  | .variableWord p => unpackEntry (patchWord v p)
def Raw.good : Raw → Bool
  | .constant e => decide (e.x < 524288)
  | .variableWord p => validPatch p && plain p
theorem Raw.sound (v : Values) (r : Raw) (ok : r.good = true) :
    (r.apply v).x = r.base.x ∧ (r.apply v).o = r.base.o ∧
    den v r.symbol = ((r.apply v).y,cE (r.apply v)) ∧ (r.apply v).x < 524288 := by
  cases r with
  | constant e =>
    exact ⟨rfl,rfl,fixed_den v e,of_decide_eq_true ok⟩
  | variableWord p =>
    simp only [good,Bool.and_eq_true] at ok
    obtain ⟨x,o,d⟩ := patch_den v p ok.1 ok.2
    exact ⟨x,o,d,x.symm ▸ (by have q := ok.1; simp [validPatch] at q; exact q.1.1.1.2)⟩
def raw (es : List Raw) := indexed 524288 es Raw.base Raw.symbol
theorem raw_ok (v : Values) (es : List Raw) (ok : es.all Raw.good = true) :
    rows v (bounded 524288 (raw es)) = formRows (es.map (Raw.apply v)) := by
  funext i k
  by_cases h : i < 524288
  · simp only [rows,bounded,h,ite_true,raw,indexed_ok _ _ _ _ i h]
    apply select_ok
    intro e he
    obtain ⟨x,o,d,_⟩ := Raw.sound v e (List.all_eq_true.mp ok e he)
    exact ⟨x,o,d⟩
  · have empty : ((es.map (Raw.apply v)).filter fun e =>
        decide (inOE k.val e.o ∧ e.x = i)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro e he
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
      have := (Raw.sound v r (List.all_eq_true.mp ok r hr)).2.2.2
      simp only [decide_eq_true_eq]
      omega
    simp only [rows,bounded,ite_eq_right h,formRows,empty,lower,List.map_nil]
end Trial.Entry.DynamicMatrix.Symbolic
end
section
namespace Trial.Entry.DynamicMatrix.Child
open Lvm Lvm.E2V Lvm.E2T Lvm.Typed Lvm.Loop Lvm.Loop.Build Lvm6 Lvm6.V Lvm6.Ty Lvm6.PhB
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Q Lvm6.Node Lvm6.Node.Dep
open LeanVM.Parameters Packed674.Shared
open Packed674.Unified Packed674.Unified.Terminal
open Packed674.Unified.Cost
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
abbrev Forms := Nat → List (Nat × FK)
abbrev Slots := Std.HashMap Nat (Nat × Array FK)
def slots (ly : Lay) (pa pb : Array Nat) : Slots := Id.run do
  let cfg := Replay.cfg
  let mut forms : Slots := {}
  for (ps,slot,start,d,n) in [(pa,200,iopen+21,15,7),(pb,400,iopen+21+8+3*cfg.r,cfg.low,cfg.nf)] do
    for i in [0:ps.size] do
      let coeff := (coefficients ps[i]! d n).toArray
      for l in [0:2] do forms := forms.insert (ly.wordK (pbC+slot+2*i+l)) (geometry.laneAt start+l,coeff)
  return forms
def columns (ly : Lay) (a b : Array Nat) (move : Nat → Nat) : Forms :=
  let map := slots ly (positions Auth.first a) (positions Auth.second b)
  fun y =>
    match map[y]? with
    | none => [(move y,1)]
    | some (start,cs) =>
      (List.range cs.size).map fun i => (move (ly.wordK (start+2*i)),cs[i]!)
def distribute (f : Forms) (es : List EntT) : List EntT :=
  es.flatMap fun e => (f e.y).map fun u => {e with y := u.1,c := Symbolic.scale e.c u.2}
noncomputable def inverse (f : Forms) : Sparse.Inverse :=
  fun i => (f i).map fun u => (u.1,u.2.toBF64)
theorem distribute_ok (f : Forms) (es : List EntT) :
    formRows (distribute f es) = Sparse.pass (inverse f) (formRows es) := by
  funext i k
  induction es with
  | nil => simp [formRows,distribute,Sparse.pass,Sparse.expand]
  | cons e es ih =>
    simp only [formRows,distribute,Sparse.pass,Sparse.expand,List.flatMap_cons,
      List.filter_append,List.map_append,List.filter_map] at ih ⊢
    rw [ih]
    by_cases h : inOE k.val e.o ∧ e.x = i
    · simp [Function.comp_def,h,List.map_map,inverse,cE,Symbolic.scale_eq]
      intro _ _ _; exact Or.inl rfl
    · by_cases hx : e.x = i
      · have ho : ¬inOE k.val e.o := fun ho => h ⟨ho,hx⟩
        simp [Function.comp_def,ho]
      · simp [Function.comp_def,hx]
theorem distributed_wiring (q : Program) (ly : Lay) (ok : ly.Ok q)
    (f : Forms) (z : Sparse.Memory)
    (sat : ∀ i, Sparse.row (formRows (distribute f (generated q ly))) i z = 0) :
    WiringRelE q ly (words (Sparse.lift (inverse f) z)) := by
  apply wiring q ly ok
  simpa only [distribute_ok,Sparse.row_pass] using sat
end Trial.Entry.DynamicMatrix.Child
end
section
namespace Trial.Entry.DynamicMatrix
open Lvm Lvm.Typed Packed674
def loadTemplate (data : ByteArray) : Option Template := do
  let u32 := fun i => Layer.little data i 4
  guard (data.size = 3460456 ∧ u32 0 = 253 ∧ u32 4 = 16741 ∧
    u32 8 = 34442 ∧ u32 12 = 32812)
  let coeff := Array.ofFn fun i : Fin 253 => readE data (16+16*i.val)
  let mut cursor := 16+16*253
  let mut patterns := #[]
  for _ in [:16741] do
    let size := u32 cursor
    guard (size ≤ 264)
    cursor := cursor+4
    let mut pat := #[]
    for _ in [:size] do
      let code := u32 cursor
      let c ← coeff[code/8192]?
      pat := pat.push (code%8192,c)
      cursor := cursor+4
    patterns := patterns.push pat
  guard (cursor + 8*34442 + 32*32812 = data.size)
  let mut groups : Array Group := #[]
  let mut total := 0
  for _ in [:34442] do
    let n := Layer.little data cursor 8
    let o := n%65536
    let x := n/65536%65536
    let y := n/2^32%65536
    let key := n/2^48
    guard (o < 4 ∧ x < 4096 ∧ y < 32768)
    let pat ← patterns[key]?
    total := total + pat.size
    groups := groups.push ⟨o,x,y,key⟩
    cursor := cursor+8
  guard (total+32812 = 1648897)
  let mut patches : Array Patch := #[]
  for _ in [:32812] do
    let n := Layer.little data cursor 8
    let e : EntT := ⟨n%4,n/4%2^20,n/2^22,readE data (cursor+8)⟩
    let field := u32 (cursor+24)
    let idx := u32 (cursor+28)
    guard (field < 3 ∧ idx < (if field = 0 then 1756 else 11137) ∧ e.x < 524288 ∧
      e.y+279 < 2^21)
    patches := patches.push ⟨e,field,idx⟩
    cursor := cursor+32
  return ⟨patterns,groups,patches,scanPlan patterns,rfl,patchBatches patches,rfl,
    splitGroups groups.toList #[] #[],rfl⟩
end Trial.Entry.DynamicMatrix
end
section
namespace Trial.Entry.DynamicMatrix.Symbolic
open Lvm Lvm.Typed Packed674
open Lvm.Loop.Build Lvm6 Lvm6.V
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
structure Hint where
  data : ByteArray
  edits : ByteArray
structure Edit where
  field : Nat
  idx : Nat
  base : Nat
def Hint.edit (h : Hint) (record cursor : Nat) : Option (Option Edit × Nat) := do
  if cursor = h.edits.size then return (none,cursor)
  guard (cursor + 16 ≤ h.edits.size)
  let word := Layer.little h.edits cursor 4
  guard (3*record ≤ word)
  if word ≥ 3*record + 3 then return (none,cursor)
  let idx := Layer.little h.edits (cursor+4) 4
  let base := Layer.little h.edits (cursor+8) 8
  return (some ⟨word%3,idx,base⟩,cursor+16)
def Hint.entry (h : Hint) (i : Nat) (edit : Option Edit) : Option Raw := do
  let key := Layer.little h.data (24*i) 8
  let c := readE h.data (24*i+8)
  let mk := fun k : Nat => (⟨k%4,k/4%1048576,k/4194304,c⟩ : EntT)
  match edit with
  | none => return .constant (mk key)
  | some e =>
    if e.field = 0 then
      guard (2147483648 ≤ e.idx)
      return .variableWord ⟨mk e.base,0,e.idx-2147483648⟩
    if e.field = 1 then
      return .variableWord ⟨{mk key with c := ⟨0,c.im⟩},1,e.idx⟩
    return .variableWord ⟨{mk key with c := ⟨c.re,0⟩},2,e.idx⟩
def Hint.input (h : Hint) : Option (List Raw) := do
  let terms := Layer.little h.data 8 8
  let start := Layer.little h.data 16 8 + 1
  guard (terms = 1896644 ∧ start = 3293 ∧ h.data.size = 24*(start + terms))
  let mut cursor := 0
  let mut out := #[]
  for i in [start:start+terms] do
    let (e,next) ← h.edit i cursor
    cursor := next
    out := out.push (← h.entry i e)
  guard (cursor = h.edits.size)
  return out.toList
def Hint.step (h : Hint) (i : Nat) (edit : Option Edit) : Option Step := do
  let y := Layer.little h.data (24*i+8) 8
  let c := kOf (Layer.little h.data (24*i+16) 8)
  match edit with
  | none => return (((y,none),[]),c)
  | some e =>
    if e.field = 1 then
      guard (2147483648 ≤ e.idx ∧ e.base ≥ 1048576)
      return (((e.base-1048576,some (e.idx-2147483648)),[]),c)
    guard (e.field = 2 ∧ e.idx < 11137)
    return (((y,none),[e.idx]),1)
def identity (y : Nat) : List Step := [(((y,none),[]),1)]
def Hint.plan (h : Hint) (n : Nat) (gap : Bool) : Option Plan := do
  guard (h.data.size % 24 = 0)
  let mut cursor := 0
  let mut image : Array (List Step) := Array.replicate n []
  for i in [:h.data.size/24] do
    let y := Layer.little h.data (24*i) 8
    guard (y < n)
    let (e,next) ← h.edit i cursor
    cursor := next
    let term ← h.step i e
    image := image.modify y (term :: ·)
  guard (cursor = h.edits.size)
  return fun y =>
    if y ≥ n ∨ (gap = true ∧ 278528 ≤ y ∧ y < 786432) then identity y
    else image.getD y []
structure Inputs where
  terms : List Raw
  release : Plan
  first : Plan
  second : Plan
def inputs (r a b c : Hint) : Option Inputs := do
  return ⟨← r.input,← a.plan 868352 true,← b.plan 188718 false,← c.plan 163165 false⟩
def Inputs.accepts (s : Inputs) (t : Template) :=
  checked t && s.terms.all Raw.good && compare t (raw s.terms) s.release s.first s.second
end Trial.Entry.DynamicMatrix.Symbolic
end
section
namespace Trial.Entry.DynamicMatrix.Child
open Lvm Lvm.E2V Lvm.E2T Lvm.Typed Lvm.Loop Lvm.Loop.Build Lvm6 Lvm6.V Lvm6.Ty Lvm6.PhB
open LeanVM.Parameters Packed674 Packed674.Shared Packed674.Columns14.Internal
open Symbolic
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
def Represents (s : Inputs) (q : Program) (ly : Lay) (v : Values) (f : Forms) : Prop :=
  s.terms.map (Raw.apply v) = distribute f (generated q ly)
noncomputable def restored (s : Inputs) (v : Values) (z : Sparse.Memory) : Sparse.Memory :=
  Sparse.lift (inv v s.release) (Sparse.lift (inv v s.first)
    (Sparse.lift (inv v s.second) (z ∘ relocate)))
theorem recover (s : Inputs) (t : Template) (ok : s.accepts t = true)
    (a b : Array Nat) (q : Program) (ly : Lay) (valid : ly.Ok q)
    (f : Forms) (rep : Represents s q ly (values a b) f) (z : Sparse.Memory)
    (sat : ZeroOnF (rawDelta (Shared.table (entries76 t a b) z)) [] xVars) :
    WiringRelE q ly (words (Sparse.lift (inverse f) (restored s (values a b) z))) ∧
    (∀ r ∈ physical, satisfied z (translate r)) := by
  simp only [Inputs.accepts,Bool.and_eq_true] at ok
  have res := recover_compared t ok.1.1 (raw s.terms) s.release s.first s.second ok.2 a b z sat
  obtain ⟨eq,products⟩ := res
  unfold Represents at rep
  rw [raw_ok (values a b) s.terms ok.1.2,rep] at eq
  exact ⟨distributed_wiring q ly valid f _ eq,products⟩
def move (small : Bool) (y : Nat) :=
  if small = true ∧ 262144 ≤ y ∧ y < 786432 then y + 262144 else y
def RepresentsChild (s : Inputs) (small : Bool) (a b : Array Nat) (ly : Lay) :=
  Represents s (child a b) ly (values a b) (columns ly a b (move small))
theorem recover_child (s : Inputs) (t : Template) (ok : s.accepts t = true)
    (small : Bool) (a b : Array Nat) (ly : {l : Lay // l.Ok (child a b)})
    (rep : RepresentsChild s small a b ly.val) (z : Sparse.Memory)
    (sat : ZeroOnF (rawDelta (Shared.table (entries76 t a b) z)) [] xVars) :
    WiringRelE (child a b) ly.val (words (Sparse.lift (inverse (columns ly.val a b (move small)))
      (restored s (values a b) z))) ∧
    (∀ r ∈ physical, satisfied z (translate r)) :=
  recover s t ok a b (child a b) ly.val ly.property (columns ly.val a b (move small)) rep z sat
end Trial.Entry.DynamicMatrix.Child
end
section
namespace Trial.Entry.DynamicMatrix.Child
open Lvm Lvm.E2V Lvm.E2T Lvm.Typed Lvm.Loop Lvm.Loop.Build Lvm6 Lvm6.V Lvm6.Ty Lvm6.PhB
open LeanVM.Parameters Packed674 Packed674.Shared Packed674.Columns14.Internal
open Symbolic
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
def key (e : EntT) := (e.o,e.x,e.y,e.c)
theorem key_injective : Function.Injective key := by
  intro e f eq
  cases e; cases f; simp [key] at eq; simp [eq.1,eq.2.1,eq.2.2.1,eq.2.2.2]
def label (v : Values) (e : EntT) (hint : Raw) : Raw :=
  if key (Raw.apply v hint) = key e then hint else .constant e
theorem label_ok (v : Values) (e : EntT) (hint : Raw) :
    Raw.apply v (label v e hint) = e := by
  unfold label
  split
  · exact key_injective (by assumption)
  · rfl
def annotate (v : Values) (es : List EntT) (hints : List Raw) :=
  es.zipWith (label v) hints ++ (es.drop hints.length).map Raw.constant
theorem annotate_ok (v : Values) (es : List EntT) (hints : List Raw) :
    (annotate v es hints).map (Raw.apply v) = es := by
  induction es generalizing hints with
  | nil => simp [annotate]
  | cons e es ih =>
    cases hints with
    | nil =>
      change ((e :: es).map Raw.constant).map (Raw.apply v) = e :: es
      rw [List.map_map]; exact List.map_id ..
    | cons h hs =>
      specialize ih hs
      simp only [annotate,List.zipWith_cons_cons,List.length_cons,List.drop_succ_cons,
        List.cons_append,List.map_cons,label_ok] at ih ⊢
      rw [ih]
def derive (s : Inputs) (small : Bool) (a b : Array Nat) (ly : Lay) : Inputs :=
  let es := distribute (columns ly a b (move small)) (generated (child a b) ly)
  {s with terms := annotate (values a b) es s.terms}
theorem derive_ok (s : Inputs) (small : Bool) (a b : Array Nat) (ly : Lay) :
    RepresentsChild (derive s small a b ly) small a b ly :=
  annotate_ok _ _ _
theorem derive_eq (s : Inputs) (small : Bool) (a b : Array Nat) (ly : Lay)
    (h : RepresentsChild s small a b ly) : derive s small a b ly = s := by
  have same (es : List Raw) : annotate (values a b) (es.map (Raw.apply (values a b))) es = es := by
    induction es with
    | nil => rfl
    | cons x xs ih =>
      have e : label (values a b) (Raw.apply (values a b) x) x = x := by simp [label]
      simp only [annotate,List.map_cons,List.zipWith_cons_cons,List.length_cons,
        List.drop_succ_cons,List.cons_append,e] at ih ⊢
      rw [ih]
  unfold RepresentsChild Represents at h
  simp only [derive,← h,same]
theorem derive_wiring (s : Inputs) (t : Template) (small : Bool) (a b : Array Nat)
    (ly : {l : Lay // l.Ok (child a b)}) (ok : (derive s small a b ly.val).accepts t = true)
    (z : Sparse.Memory) (sat : ZeroOnF (rawDelta (Shared.table (entries76 t a b) z)) [] xVars) :
    WiringRelE (child a b) ly.val (words (Sparse.lift (inverse (columns ly.val a b (move small)))
      (restored s (values a b) z))) ∧
    (∀ r ∈ physical, satisfied z (translate r)) :=
  recover_child (derive s small a b ly.val) t ok small a b ly (derive_ok s small a b ly.val) z sat
abbrev Layout (a b : Array Nat) := {ly : Lay // ly.Ok (child a b)}
def prepare (s : Inputs) (t : Template) (small : Bool) (a b : Array Nat) :
    Option {ly : Layout a b // (derive s small a b ly.val).accepts t = true} := do
  let ly ← solve a b
  if h : (derive s small a b ly.val).accepts t = true then some ⟨ly,h⟩ else none
theorem prepared_wiring (s : Inputs) (t : Template) (small : Bool) (a b : Array Nat)
    (ly : {l : Layout a b // (derive s small a b l.val).accepts t = true})
    (z : Sparse.Memory) (sat : ZeroOnF (rawDelta (Shared.table (entries76 t a b) z)) [] xVars) :
    WiringRelE (child a b) ly.val.val
      (words (Sparse.lift (inverse (columns ly.val.val a b (move small)))
        (restored s (values a b) z))) ∧
    (∀ r ∈ physical, satisfied z (translate r)) :=
  derive_wiring s t small a b ly.val ly.property z sat
end Trial.Entry.DynamicMatrix.Child
end
end
