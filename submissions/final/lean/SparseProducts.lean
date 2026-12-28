import Lvm6VPhiInner4

namespace Lvm6.V.Products
open LeanVM.Parameters Lvm Lvm.E2V Lvm.Typed Lvm.Loop

abbrev Group := Array Nat

/-- Intern only the repeated, nontrivial dot products. The hash table is
used for construction only. Each proposed slot is checked independently. -/
def propose (groups : Array Group) : Array Group × Array Nat := Id.run do
  let mut count : Std.HashMap Group Nat := {}
  for g in groups do
    if 16 ≤ g.size then count := count.insert g (count.getD g 0 + 1)
  let mut pool := #[]
  let mut ids : Std.HashMap Group Nat := {}
  for g in groups do
    if 1 < count.getD g 0 && !(ids.contains g) then
      ids := ids.insert g pool.size
      pool := pool.push g
  return (pool, groups.map fun g => ids.getD g pool.size)

structure Bank (groups : Array Group) where
  pool : Array Group
  slots : Array Nat
  valid : ∀ i, ∀ h : slots.getD i pool.size < pool.size,
    pool[slots.getD i pool.size] = groups.getD i #[]

def check (groups pool : Array Group) (slots : Array Nat) : Bank groups :=
  let ids := Array.ofFn fun i : Fin groups.size =>
    let j := slots.getD i.val pool.size
    if h : j < pool.size then if pool[j] = groups[i] then j else pool.size else pool.size
  ⟨pool,ids,by
    intro i hi
    by_cases h : i < groups.size
    · simp only [ids, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, h, ↓reduceDIte,
        Option.getD_some] at hi ⊢
      split_ifs at hi ⊢ <;> simp_all
    · simp [ids,Array.getD_eq_getD_getElem?,h] at hi⟩

def prepare (groups : Array Group) : Bank groups :=
  let data := propose groups
  check groups data.1 data.2

@[inline] def atGroup {groups : Array Group} (bank : Bank groups) (f : Group → FE2)
    (vals : Array FE2) (i : Nat) : FE2 :=
  let j := bank.slots.getD i bank.pool.size
  if h : j < vals.size then vals[j] else f (groups.getD i #[])

theorem atGroup_eq {groups : Array Group} (bank : Bank groups) (f : Group → FE2) :
    atGroup bank f (bank.pool.map f) = fun i => f (groups.getD i #[]) := by
  funext i
  simp only [atGroup]
  split
  · rename_i h
    rw [Array.getElem_map,bank.valid i (by simpa using h)]
  · rfl

@[specialize] def evaluate (g : GK) (plan : GK2L) (bank : Bank plan.grpMid) (fa xhi yhi : Nat → FE2)
    (wMidP loVals : Array GatherFactor) : FE2 :=
  if hw : 512 ≤ wMidP.size then
    let f := evalGroup2LFast wMidP loVals hw
    let vals := bank.pool.map f
    sumArrU g.rows fun r => m2U (mulE (fa r.2.1) (xhi (r.1 / 2 ^ g.l)))
      (sumU (fun h => m2U (yhi (g.gh.getD h 0)) (atGroup bank f vals h)) r.2.2.1 r.2.2.2)
  else evalGK2LWithLoVals g plan fa xhi yhi wMidP loVals

theorem evaluate_eq (g : GK) (plan : GK2L) (bank : Bank plan.grpMid) (fa xhi yhi : Nat → FE2)
    (wMidP loVals : Array GatherFactor) :
    evaluate g plan bank fa xhi yhi wMidP loVals = evalGK2LWithLoVals g plan fa xhi yhi wMidP loVals := by
  unfold evaluate
  split
  · rename_i h
    simp only [atGroup_eq, evalGK2LWithLoVals, h, ↓reduceDIte]
  · rfl

end Lvm6.V.Products
