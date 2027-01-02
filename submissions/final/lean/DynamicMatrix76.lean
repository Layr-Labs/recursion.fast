import Capture76
import Route76
import Coefficients76
namespace Trial.Entry.DynamicMatrix
open Lvm Lvm.E2V Lvm.Typed Lvm.Loop.Build Lvm6 Lvm6.V Lvm6.Inner4Ary
open Packed674 Packed674.Columns14.Internal Packed674.Unified.Terminal
open LeanVM.Parameters Packed674.Compact.Matrix Lvm6.PhB Packed674.Shared Lvm6.Ty
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
def digestWords (ds : Array Nat) : List FK :=
  ds.toList.flatMap fun d => (List.range 4).map fun i => kOf (d >>> (64*i))
def firstCoeffs (x : Nat) : List FK :=
  kOf x :: ((List.range 15).map (fun i => 1 + (nwF (kOf x)).getD i 0) ++
    coefficients x 15 7)
def secondCoeffs (x : Nat) := kOf x :: coefficients x 9 518
def routeOffsets (depth x : Nat) : List Nat :=
  ((List.range depth).map (fun j => 4*((x >>> (2*j))%4)) ++
    [capChunkOffset4 (x >>> (2*depth))]).flatMap (List.replicate 4)
structure Values where
  coeff : Array FK
  offsets : Array Nat
def values (a b : Array Nat) : Values :=
  let pa := (positions Auth.first a).toList
  let pb := (positions Auth.second b).toList
  ⟨(digestWords (a++b) ++ pa.flatMap firstCoeffs ++ pb.flatMap secondCoeffs).toArray,
   (pa.flatMap (routeOffsets 8) ++ pb.flatMap (routeOffsets 7)).toArray⟩
private theorem fixed_sum {α β : Type} (l : List α) (f : α → List β)
    (n : Nat) (h : ∀ a, (f a).length = n) :
    (l.flatMap f).length = l.length*n := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.flatMap_cons,List.length_append,h,ih,List.length_cons,Nat.add_mul,one_mul]; omega
theorem sizes {a b : Array Nat} (ha : a.size = 7) (hb : b.size = 4) :
    (values a b).coeff.size = 11137 ∧ (values a b).offsets.size = 1756 := by
  have ds : (digestWords (a++b)).length = 44 := by
    unfold digestWords
    rw [fixed_sum _ _ 4 (by simp)]
    simp [ha,hb]
  have first (x : Nat) : (firstCoeffs x).length = 23 := by
    simp [firstCoeffs,(row_coefficients x []).1]
  have second (x : Nat) : (secondCoeffs x).length = 519 := by
    simp [secondCoeffs,(final_coefficients x []).1]
  have off (d x : Nat) : (routeOffsets d x).length = (d+1)*4 := by
    unfold routeOffsets
    rw [fixed_sum _ _ 4 (by simp)]
    simp
  simp only [values,List.size_toArray,List.length_append,ds,
    fixed_sum _ firstCoeffs 23 first, fixed_sum _ secondCoeffs 519 second,
    fixed_sum _ (routeOffsets 8) _ (off 8),fixed_sum _ (routeOffsets 7) _ (off 7)]
  simp [positions,Auth.first,Auth.second]
def relocate (i : Nat) : Nat :=
  if 1116163 ≤ i ∧ i < 1116171 then 154593+(i-1116163)
  else if 1116175 ≤ i ∧ i < 1116265 then 152555+(i-1116175)
  else i
def translate (r : ProductRow) : ProductRow :=
  let f := fun y => 152555 + (y-accStart)
  ⟨f r.left,f r.right,f r.out⟩
def extra := rows 524288 (physical.map translate)
private theorem product_rows (rs : List ProductRow) (h : rs.all inside = true)
    (x : Nat) (hx : x + rs.length ≤ 1048576) : Fits (rows x (rs.map translate)) := by
  induction rs generalizing x with
  | nil => simp [Fits,rows]
  | cons r rs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    rw [List.length_cons] at hx
    intro e he
    rw [List.map_cons,rows,List.mem_append] at he
    rcases he with he | he
    · have hr := h.1
      simp [inside,accStart] at hr
      simp only [entries,pairEntries,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at he
      change e.o < 4 ∧ e.x < 1048576 ∧ e.y < 2097152
      rcases he with ((h|h)|(h|h))|(h|h) <;> subst e <;> simp only [translate,accStart] <;> omega
    · exact ih h.2 (x+1) (by omega) e he
theorem product_fit : Fits extra :=
  product_rows physical physical_check.2 _ (by rw [physical_check.1]; decide)
structure Patch where
  base : EntT
  field : Nat
  idx : Nat
def materialize (v : Values) (p : Patch) : EntT :=
  let c := v.coeff.getD p.idx 0
  let y := p.base.y + if p.field = 0 then v.offsets.getD p.idx 0 else 0
  let z := if p.field = 1 then ⟨c,p.base.c.im⟩ else
           if p.field = 2 then ⟨p.base.c.re,c⟩ else p.base.c
  ⟨p.base.o,p.base.x,relocate y,z⟩
abbrev Tap := Nat × FE2
structure Group where
  o : Nat
  x : Nat
  y : Nat
  pat : Nat
def tapCode (i : Nat) (t : Tap) :=
  if t.1 < 8192 ∧ t.2 = 1 then t.1 else
  if t.1 < 8192 ∧ t.2 = (⟨0,1⟩ : FE2) then 8192+t.1 else 16384+i
abbrev PackedPattern := Array Nat × Array Tap
def rawPattern (ts : Array Tap) : PackedPattern :=
  (Array.ofFn (fun i : Fin ts.size => tapCode i.val ts[i]),ts)
def singleCode (i : Nat) := if i < 16384 then i else i+8064
def pairCodes : List Nat → List Nat
  | [] => []
  | [i] => [singleCode i]
  | i::j::is => if i < 8064 ∧ j = i+8320 then (16384+i)::pairCodes is
                else singleCode i :: pairCodes (j::is)
def packPattern (ts : Array Tap) : PackedPattern :=
  ((pairCodes (rawPattern ts).1.toList).toArray,ts)
inductive PatchOp where
  | one (p : Patch)
  | two (o x y idx lo hi : Nat)
def patchY (p : Patch) := relocate p.base.y + p.base.x/1048576
def patchLow (p : Patch) := p.base.x%128 + 128*(patchY p%64)
def compatible (p q : Patch) : Prop :=
  p.field = 1 ∧ p.base.c.im = 0 ∧ q.field = 2 ∧ q.base.c.re = 0 ∧
  q.idx = p.idx ∧ q.base.o = p.base.o ∧ q.base.x/128 = p.base.x/128 ∧
  patchY q/64 = patchY p/64
instance (p q : Patch) : Decidable (compatible p q) := by
  unfold compatible
  infer_instance
def packPatches : List Patch → Array PatchOp → Array PatchOp
  | [], a => a
  | [p], a => a.push (.one p)
  | p::q::ps, a =>
    if compatible p q then
      packPatches ps (a.push (.two p.base.o (p.base.x/128) (patchY p/64) p.idx (patchLow p) (patchLow q)))
    else packPatches (q::ps) (a.push (.one p))
abbrev Strips := List Tap × List Tap × List Tap
def stripAt (x : Nat) (ts : List Tap) : List Tap :=
  (ts.filter fun t => t.1%128 == x).map fun t => (t.1/128,t.2)
def strips (ps : Array (Array Tap)) (index : Nat) : Strips :=
  let ts := (ps.getD index #[]).toList
  let x := (ts.headD (0,0)).1%128
  (stripAt x ts,stripAt (x+1) ts,stripAt (x+2) ts)
def atX (x : Nat) (ts : List Tap) : List Tap :=
  ts.map fun t => (x+128*t.1,t.2)
def expandStrips (s : Strips) (x : Nat) :=
  atX x s.1 ++ atX (x+1) s.2.1 ++ atX (x+2) s.2.2
inductive ScanPlan where
  | plain (pat : PackedPattern)
  | shared (second : Bool) (x : Nat)
def planPattern (u v : Strips) (ts : Array Tap) : ScanPlan :=
  let x := (ts.getD 0 (0,0)).1%128
  if ts.size = 128 ∧ x+2 < 128 then
    if ts.toList = expandStrips u x then .shared false x
    else if ts.toList = expandStrips v x then .shared true x
    else .plain (packPattern ts)
  else .plain (packPattern ts)
def scanPlan (ps : Array (Array Tap)) :=
  ps.map (planPattern (strips ps 15847) (strips ps 16300))
def triple (a b c : Group) : Prop :=
  a.o = 0 ∧ b.o = 1 ∧ c.o = 2 ∧ b.x = a.x ∧ c.x = a.x ∧
  b.y = a.y ∧ c.y = a.y ∧ b.pat = a.pat ∧ c.pat = a.pat
instance (a b c : Group) : Decidable (triple a b c) := by
  unfold triple
  infer_instance
abbrev GroupPlan := Array Group × Array Group
def splitGroups : List Group → Array Group → Array Group → GroupPlan
  | [], u, v => (u,v)
  | [a], u, v => (u.push a,v)
  | [a,b], u, v => ((u.push a).push b,v)
  | a::b::c::gs, u, v =>
    if triple a b c then splitGroups gs u (v.push a)
    else splitGroups (b::c::gs) (u.push a) v
structure PatchTap where
  idx : Nat
  lo : Nat
  hi : Nat
inductive PatchBatch where
  | one (p : Patch)
  | row (o i j : Nat) (head : PatchTap) (tail : List PatchTap)
def prependPatch : PatchOp → List PatchBatch → List PatchBatch
  | .one p, rest => .one p :: rest
  | .two o i j idx lo hi, .row q u v h ts :: rest =>
    if o = q ∧ i = u ∧ j = v then .row o i j ⟨idx,lo,hi⟩ (h::ts) :: rest
    else .row o i j ⟨idx,lo,hi⟩ [] :: .row q u v h ts :: rest
  | .two o i j idx lo hi, rest => .row o i j ⟨idx,lo,hi⟩ [] :: rest
def patchBatches (ps : Array Patch) :=
  (packPatches ps.toList #[]).toList.foldr prependPatch []
structure Template where
  patterns : Array (Array Tap)
  groups : Array Group
  patches : Array Patch
  encoded : Array ScanPlan
  encoded_eq : encoded = scanPlan patterns
  batches : List PatchBatch
  batches_eq : batches = patchBatches patches
  plan : GroupPlan
  plan_eq : plan = splitGroups groups.toList #[] #[]
def combine (h : Group) (t : Tap) : EntT :=
  ⟨h.o,t.1%128 + 128*(h.x%8192),t.1/128%64 + 64*h.y,t.2⟩
def constantRows (t : Template) :=
  t.groups.toList.flatMap fun h =>
    (t.patterns.getD h.pat #[]).toList.map (combine h)
def variableRows (t : Template) (a b : Array Nat) :=
  let v := values a b
  t.patches.toList.map (materialize v) ++ extra
def entries76 (t : Template) (a b : Array Nat) :=
  constantRows t ++ variableRows t a b
end Trial.Entry.DynamicMatrix
