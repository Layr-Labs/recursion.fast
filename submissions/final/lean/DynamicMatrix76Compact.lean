import DynamicMatrix76Specialize
namespace Trial.Entry.DynamicMatrix.Compact
open Lvm Lvm.E2V Lvm.Typed Lvm.Loop.Build Lvm6 Lvm6.V Packed674
open Symbolic Child.Shape
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
private def digit (s : ByteArray) (i : Nat) : Nat :=
  let v := (s[i]?.getD 0).toNat
  if v ≥ 97 then v-71 else if v = 95 then 63 else if v ≥ 65 then v-65 else if v ≥ 48 then v+4
  else if v = 45 then 62 else 63
private def word (s : ByteArray) (i n : Nat) : Nat := Id.run do
  let mut v := 0
  for j in [i:i+n] do
    v := v*64+digit s j
  return v
private def template (s : ByteArray) : Option Template := do
  let coeff := Array.ofFn fun i : Fin 253 =>
    (⟨kOf (word s (22*i.val) 11),kOf (word s (22*i.val+11) 11)⟩ : FE2)
  let mut cursor := 22*253
  let mut patterns := #[]
  for _ in [:16741] do
    let size := word s cursor 2
    cursor := cursor+2
    let mut pat := #[]
    for _ in [:size] do
      let code := word s cursor 4
      let c ← coeff[code/8192]?
      pat := pat.push (code%8192,c)
      cursor := cursor+4
    patterns := patterns.push pat
  guard (cursor + 8*34442 + 10*32812 = s.size)
  let mut groups : Array Group := #[]
  for _ in [:34442] do
    let v := word s cursor 8
    groups := groups.push ⟨v%4,v/4%4096,v/16384%32768,v/536870912⟩
    cursor := cursor+8
  let mut patches : Array Patch := #[]
  for _ in [:32812] do
    let v := word s cursor 10
    let e : EntT := ⟨v%4,v/4%2^20,v/2^22%2^21,⟨kOf (v/2^43%2),0⟩⟩
    patches := patches.push ⟨e,v/2^44%4,v/2^46⟩
    cursor := cursor+10
  return ⟨patterns,groups,patches,scanPlan patterns,rfl,patchBatches patches,rfl,
    splitGroups groups.toList #[] #[],rfl⟩
private def plan (s : ByteArray) (n : Nat) (gap : Bool) : Option Plan := do
  let count := word s 0 2
  let coeff := Array.ofFn fun i : Fin count => kOf (word s (2+11*i.val) 11)
  let start := 2+11*count
  guard (start ≤ s.size ∧ (s.size-start)%12 = 0)
  let mut image : Array (List Symbolic.Step) := Array.replicate n []
  for i in [start:s.size:12] do
    let loc := word s i 6
    let code := word s (i+6) 6
    let x := loc%1048576
    let len := loc/1048576
    let y := code%2097152
    let tag := code/2097152
    guard (x+len ≤ n)
    let c ← if tag < 1024 then coeff[tag]? else some (1 : FK)
    let offset := if tag < 1024 ∨ tag ≥ 3072 then none else some (tag-1024)
    let labels := if tag < 3072 then [] else [tag-3072]
    for j in [:len] do
      let term : Symbolic.Step := (((y+j,offset),labels),c)
      image := image.modify (x+j) (term :: ·)
  return fun y =>
    if y ≥ n ∨ (gap = true ∧ 278528 ≤ y ∧ y < 786432) then identity y
    else image.getD y []
def setup (packed release first second : String) : Option Setup := do
  let t ← template packed.toUTF8
  let s : Inputs := ⟨[],← plan release.toUTF8 868352 true,
    ← plan first.toUTF8 188718 false,← plan second.toUTF8 163165 false⟩
  buildSetup s t true
end Trial.Entry.DynamicMatrix.Compact
