import OpeningLog76
namespace Trial.Entry.Opening.Trace
open RecursionFast Lvm Packed674 Packed674.Wire Columns14.Reader
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind
variable {L : Log} {c t : Cursor}
def priceAt (l : Layer) (j : Nat) := (trialPrices l)[j]?.getD 0
theorem price_list (l : Layer) :
    (trialPrices l).toList = [priceAt l 0,priceAt l 1,priceAt l 2,priceAt l 3] := by
  cases l <;> decide
def count (l : Layer) (j : Nat) := if l == .first then min (7+j) 9 else 6+j
def step (l : Layer) (price : Nat) (x : RState) : Read (ForInStep RState) := do
  let mut cs := x.1
  let mut ss := x.2.1
  let mut t := x.2.2.1
  match Std.Stream.next? x.2.2.2 with
  | none => return .done x
  | some (j,r) =>
    guard (ss.size = count l j)
    let v ← takeBytes ((4+ss.size)*16)
    let a ← group price
    let d ← advance
    let b := readE ⟨d.toArray⟩ 0
    cs := cs.push (a,b)
    t := updateTarget t a b (Array.ofFn fun i : Fin 4 => readE v (16*i.val))
    ss := ss.mapIdx fun i s => s.step a b (readE v (64+16*i))
    if ss.size < 9 then
      let fresh ← advance
      let s ← sample (readE ⟨fresh.toArray⟩ 0) (3-j)
      let y ← field
      ss := ss.push { s with target := y }
    return .yield (cs,ss,t,r)
def pairQuery (l : Layer) (j : Nat) (c : Cursor) :=
  let n := (4+count l j)*16
  digestBytes c.st ++ ((c.pending ++ c.pi.extract c.k (c.k+n)) ++
    c.pi.extract (c.k+n) (c.k+n+8))
def Seen (L : Log) (l : Layer) (j : Nat) (c : Cursor) (ab : FE2 × FE2) : Prop :=
  ∃ a b, (pairQuery l j c,a) ∈ L ∧ (digestBytes a ++ ByteArray.empty,b) ∈ L ∧
    Wire.ticket a < fee (priceAt l j) ∧ fieldOf a = ab.1.toE2 ∧ fieldOf b = ab.2.toE2
theorem one {l : Layer} {j : Nat} {s : RState} {out : ForInStep RState}
    (h : Success L (step l (priceAt l j) s) c out t)
    (range : s.2.2.2 = [j:4]) (small : j < 4) :
    ∃ z ab, out = .yield z ∧ z.2.2.2 = [j+1:4] ∧ z.1 = s.1.push ab ∧
      Seen L l j c ab ∧ s.2.1.size = count l j := by
  have nxt : Std.Stream.next? s.2.2.2 = some (j,[j+1:4]) := by
    rw [range]
    interval_cases j <;> rfl
  unfold step at h
  simp only [nxt] at h
  obtain ⟨_,u,guarded,h⟩ := success_bind h
  obtain ⟨size,hg⟩ := guard_ok guarded
  subst u
  obtain ⟨v,u,hu,h⟩ := success_bind h
  obtain ⟨a,w,hw,h⟩ := success_bind h
  obtain ⟨d,r,hd,h⟩ := success_bind h
  obtain ⟨_,rfl,_,rfl⟩ := take_ok hu
  obtain ⟨_,hm,paid,eq,_,_,he⟩ := group_ok hw
  obtain ⟨mem,rfl⟩ := advance_ok hd
  rw [he] at mem
  have pair : Seen L l j c (a,readE ⟨d.toArray⟩ 0) := by
    refine ⟨w.st,d,?_,mem,paid,eq,rfl⟩
    unfold pairQuery
    rw [← size]
    exact hm
  split at h
  · obtain ⟨_,_,_,h⟩ := success_bind h
    obtain ⟨_,_,_,h⟩ := success_bind h
    obtain ⟨_,_,_,ret⟩ := success_bind h
    obtain ⟨rfl,_⟩ := pure_ok ret
    exact ⟨_,_,rfl,rfl,rfl,pair,size⟩
  · obtain ⟨rfl,_⟩ := pure_ok h
    exact ⟨_,_,rfl,rfl,rfl,pair,size⟩
abbrev Pairs := Array (FE2 × FE2)
def Four (L : Log) (l : Layer) (c t : Cursor) (samples : Array Sample)
    (target : FE2) (cs : Pairs) (ss : Array Sample) (y : FE2) : Prop :=
  ∃ x₁ x₂ x₃ x₄ u v w,
    Success L (step l (priceAt l 0) (#[],samples,target,[:4])) c (.yield x₁) u ∧
    Success L (step l (priceAt l 1) x₁) u (.yield x₂) v ∧
    Success L (step l (priceAt l 2) x₂) v (.yield x₃) w ∧
    Success L (step l (priceAt l 3) x₃) w (.yield x₄) t ∧
    (cs,ss,y) = (x₄.1,x₄.2.1,x₄.2.2.1) ∧
    samples.size = count l 0 ∧ x₁.2.1.size = count l 1 ∧
    x₂.2.1.size = count l 2 ∧ x₃.2.1.size = count l 3 ∧ cs.size = 4 ∧
    Seen L l 0 c cs[0]! ∧ Seen L l 1 u cs[1]! ∧ Seen L l 2 v cs[2]! ∧ Seen L l 3 w cs[3]!
theorem four {l : Layer} {cs : Pairs} {ss samples : Array Sample} {y target : FE2}
    (h : Success L (trialFolds l samples target) c (cs,ss,y) t) :
    Four L l c t samples target cs ss y := by
  unfold trialFolds at h
  obtain ⟨out,last,loop,ret⟩ := success_bind h
  change Success L (forIn (trialPrices l) (#[],samples,target,[:4]) (step l)) c out last at loop
  rw [← Array.forIn_toList,price_list,List.forIn_cons] at loop
  obtain ⟨_,u,h₀,loop⟩ := success_bind loop
  obtain ⟨s₀,p₀,rfl,r₀,e₀,l₀,n₀⟩ := one h₀ (j:=0) rfl (by decide)
  dsimp only at loop
  rw [List.forIn_cons] at loop
  obtain ⟨_,v,h₁,loop⟩ := success_bind loop
  obtain ⟨s₁,p₁,rfl,r₁,e₁,l₁,n₁⟩ := one h₁ (j:=1) r₀ (by decide)
  dsimp only at loop
  rw [List.forIn_cons] at loop
  obtain ⟨_,w,h₂,loop⟩ := success_bind loop
  obtain ⟨s₂,p₂,rfl,r₂,e₂,l₂,n₂⟩ := one h₂ (j:=2) r₁ (by decide)
  dsimp only at loop
  rw [List.forIn_cons] at loop
  obtain ⟨_,f,h₃,loop⟩ := success_bind loop
  obtain ⟨s₃,p₃,rfl,_,e₃,l₃,n₃⟩ := one h₃ (j:=3) r₂ (by decide)
  dsimp only at loop
  rw [List.forIn_nil] at loop
  obtain ⟨eo,el⟩ := pure_ok loop
  subst out last
  obtain ⟨eq,et⟩ := pure_ok ret
  subst t
  refine ⟨s₀,s₁,s₂,s₃,u,v,w,h₀,h₁,h₂,h₃,eq,n₀,n₁,n₂,n₃,?_⟩
  have hc : cs = s₃.1 := congrArg Prod.fst eq
  rw [hc,e₃,e₂,e₁,e₀]
  exact ⟨rfl,l₀,l₁,l₂,l₃⟩
end Trial.Entry.Opening.Trace
