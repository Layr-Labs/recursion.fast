import PrivateStage
import SharedLate
import JointPrice
import ColumnCoverage
import ColumnLayers
/-! ## Forward -/

section
namespace Packed674.Columns14.JointDomain.Seed
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm6 Lvm6.UnifiedPot Lvm6.Balanced Adaptive Adaptive.DensePruning
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir LeanVM.Parameters Finset
open Machine Machine.Future
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 900000

set_option maxHeartbeats 1500000
open BEEP
set_option autoImplicit false
def priceAt (k : Fin 3) (i : Nat) := (Trial.trialPrices (tree k))[i]?.getD 0

theorem prices (k : Fin 3) (i : Fin 4) :
    priceAt k i.val = JointPrice.cuts k i + 2 + (if i.val < 3 then JointPrice.seed k else 0) := by
  fin_cases k <;> fin_cases i <;> decide
def Observed (b : BEEP.Block) (L : Log) (k : Fin 3) : Prop :=
  b.seed.Observed L (JointPrice.seed k) ∧
  b.first.segment.Observed L (priceAt k 0) ∧
  b.second.segment.Observed L (priceAt k 1) ∧
  b.third.segment.Observed L (priceAt k 2) ∧
  b.last.segment.Observed L (priceAt k 3)


end
end Packed674.Columns14.JointDomain.Seed
end
namespace Packed674.JointBinding
open RecursionFast
theorem Linked.positive {l : Layer} {L : Log} {root d : Digest} {i : Nat}
    (h : Linked l root L i d) : 0 < i := by
  induction h <;> omega


end Packed674.JointBinding
namespace Packed674.Layer
open RecursionFast Lvm.X Lvm.Bip Multiproof.TruncatedMerkle Lvm6.Params17BS
open Lvm.FS (Bytes toQ)
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
variable {c : Digest} {π : Proof} {L : Log}
theorem trial_merkleSize (l : Layer) (i : Nat) :
    IsMerkleSize ((if i < (Columns14.Trial.sites l) then 64 else l.payloadSize) + 5) := by
  split <;> cases l <;> decide

theorem trial_leaf_range (l : Layer) (p : Nat) (hp : p < (Columns14.Trial.sites l)) :
    (Columns14.Trial.sites l) ≤ (Columns14.Trial.leaf l) p ∧ (Columns14.Trial.leaf l) p < 2 * (Columns14.Trial.sites l) := by
  unfold Columns14.Trial.leaf; split <;> cases l <;> simp [Columns14.Trial.deep, Columns14.Trial.sites, Columns14.Trial.depth] at * <;> omega

theorem trial_sibling_width (l : Layer) {i : Nat} (hi : 0 < i) :
    (Columns14.Trial.width l) (2*i+1) = (Columns14.Trial.width l) (2*i) := by
  have same : Nat.log2 (2*i+1) = Nat.log2 (2*i) := by
    have hb := (Nat.log2_eq_iff (n := 2*i) (by omega)).mp rfl
    apply (Nat.log2_eq_iff (by omega)).mpr
    rw [pow_succ] at hb ⊢
    constructor <;> omega
  simp only [Columns14.Trial.width,same]

def trial_Opened (l : Layer) (root : Digest) (L : Log) (p : Nat) (row : ByteArray) :=
  p < (Columns14.Trial.sites l) ∧ l.ValidRow row ∧ ∃ d, (l.payload row ++ (Columns14.Trial.header l) ((Columns14.Trial.leaf l) p),d) ∈ L ∧
    JointBinding.Linked l root L ((Columns14.Trial.leaf l) p) d


end Packed674.Layer

namespace Packed674.BEEP.TrialProof
open RecursionFast Lvm Lvm.FS LeanVM.Parameters Lvm6 Lvm6.Balanced Adaptive
open Machine Wire Machine.Future Columns14
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 15000
local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind

variable {L : Log} {c t : Cursor}
theorem seed_run {l : Layer} {initial : Digest × Array Sample}
    (h : Success L (Trial.trialSeed l) c initial t) (a : Anchored L c.st) :
    Anchored L t.st ∧ t.pi = c.pi ∧ t.k = c.k+136 ∧ t.pending.size = 96 := by
  unfold Trial.trialSeed at h
  obtain ⟨cap,u,hcap,h⟩ := success_bind h
  obtain ⟨z,v,hz,h⟩ := success_bind h
  obtain ⟨s,w,hs,h⟩ := success_bind h
  obtain ⟨ss,r,loop,h⟩ := success_bind h
  obtain ⟨out,last,fields,ret⟩ := success_bind h
  rw [(pure_ok ret).2]
  obtain ⟨_,_,_,rfl⟩ := take_ok hcap
  obtain ⟨_,hm,_,_,hp,hk,he⟩ := group_ok hz
  obtain ⟨hw,pw,kw,ew⟩ := sample_run hs ⟨_,a.extend _,hm⟩ he
  have start : Anchored L r.st ∧ r.pi = c.pi ∧ r.k = c.k+40 ∧ r.pending = .empty := by
    refine range_ok loop (fun _ b => Anchored L b.st ∧ b.pi = c.pi ∧ b.k = c.k+40 ∧ b.pending = .empty)
      ⟨hw,pw.trans hp,kw.trans hk,ew⟩ ?_
    intro _ _ _ b e y hb run
    obtain ⟨d,p,hd,run⟩ := success_bind run
    obtain ⟨z,q,hq,ret⟩ := success_bind run
    obtain ⟨rfl,rfl⟩ := pure_ok ret
    obtain ⟨ha,_,empty⟩ := advance_chain hb.1 hd
    obtain ⟨hq,pq,kq,eq⟩ := sample_run hq ha empty
    rw [(advance_ok hd).2] at pq kq
    exact ⟨⟨_,rfl⟩,hq,pq.trans hb.2.1,kq.trans hb.2.2.1,eq⟩
  refine range_ok fields (fun i b => Anchored L b.st ∧ b.pi = c.pi ∧
    b.k = c.k+(40+i*16) ∧ b.pending.size = i*16)
    ⟨start.1,start.2.1,start.2.2.1,by rw [start.2.2.2]; rfl⟩ ?_
  intro i _ _ b e y hb run
  obtain ⟨f,p,hf,ret⟩ := success_bind run
  obtain ⟨rfl,rfl⟩ := pure_ok ret
  unfold field at hf
  obtain ⟨bytes,q,hq,ret⟩ := success_bind hf
  rw [(pure_ok ret).2,(take_ok hq).2.2.2]
  refine ⟨⟨_,rfl⟩,hb.1,hb.2.1,?_,?_⟩
  · dsimp; rw [hb.2.2.1]; omega
  · dsimp; rw [ByteArray.size_append,hb.2.2.2,(take_ok hq).2.2.1]; omega

def priceAt (l : Layer) (j : Nat) := (Trial.trialPrices l)[j]?.getD 0

theorem price_list (l : Layer) :
    (Trial.trialPrices l).toList = [priceAt l 0,priceAt l 1,priceAt l 2,priceAt l 3] := by
  cases l <;> decide

theorem folds_run {l : Layer} {cs : Array (FE2 × FE2)} {ss samples : Array Sample} {y target : FE2}
    (h : Success L (Trial.trialFolds l samples target) c (cs,ss,y) t) (ha : Anchored L c.st) :
    Anchored L t.st ∧ t.pi = c.pi ∧ t.k = c.k+816 ∧ t.pending = .empty ∧ cs.size = 4 ∧
    ∀ j : Fin 4, LoggedPair L (priceAt l j.val) cs[j.val]! := by
  unfold Trial.trialFolds at h
  obtain ⟨out,last,loop,ret⟩ := success_bind h
  change Success L (forIn (Trial.trialPrices l) (#[],samples,target,[:4]) roundStep) c out last at loop
  rw [← Array.forIn_toList,price_list,List.forIn_cons] at loop
  obtain ⟨x₀,u,h₀,loop⟩ := success_bind loop
  obtain ⟨s₀,p₀,rfl,r₀,e₀,l₀,a₀,b₀,k₀,_⟩ := round_run h₀ ha (j := 0) rfl (by decide)
  dsimp only at loop
  rw [List.forIn_cons] at loop
  obtain ⟨x₁,v,h₁,loop⟩ := success_bind loop
  obtain ⟨s₁,p₁,rfl,r₁,e₁,l₁,a₁,b₁,k₁,_⟩ := round_run h₁ a₀ r₀ (by decide)
  dsimp only at loop
  rw [List.forIn_cons] at loop
  obtain ⟨x₂,w,h₂,loop⟩ := success_bind loop
  obtain ⟨s₂,p₂,rfl,r₂,e₂,l₂,a₂,b₂,k₂,_⟩ := round_run h₂ a₁ r₁ (by decide)
  dsimp only at loop
  rw [List.forIn_cons] at loop
  obtain ⟨x₃,f,h₃,loop⟩ := success_bind loop
  obtain ⟨s₃,p₃,rfl,_,e₃,l₃,a₃,b₃,k₃,empty⟩ := round_run h₃ a₂ r₂ (by decide)
  dsimp only at loop
  rw [List.forIn_nil] at loop
  have eq : cs = out.1 := congrArg Prod.fst (pure_ok ret).1
  rw [eq,(pure_ok ret).2,(pure_ok loop).1,(pure_ok loop).2,e₃,e₂,e₁,e₀]
  refine ⟨a₃,b₃.trans (b₂.trans (b₁.trans b₀)),?_,empty rfl,rfl,?_⟩
  · rw [k₃,k₂,k₁,k₀]; rfl
  · intro j
    fin_cases j
    · exact l₀
    · exact l₁
    · exact l₂
    · exact l₃

theorem seed_capture {l : Layer} {initial : Digest × Array Packed674.Sample}
    (h : Success L (Trial.trialSeed l) c initial t) (ha : Anchored L c.st) :
    ∃ seg : Segment 30, seg.Observed L (Trial.seedPrice l) ∧ seg.query = Wire.seedQuery c ∧
      Machine.Chain L seg.query ∧ Finish L seg.query t.st seg.draw ∧
      initial.2 = seedSamples seg.draw t.pending ∧
      ∀ i, fullRead initial.2.toList (fullProbes seg.fields i) := by
  unfold Trial.trialSeed at h
  obtain ⟨cap,u,hcap,h⟩ := success_bind h
  obtain ⟨z,v,hz,h⟩ := success_bind h
  obtain ⟨s,w,hs,h⟩ := success_bind h
  obtain ⟨ss,r,loop,h⟩ := success_bind h
  obtain ⟨out,last,fields,ret⟩ := success_bind h
  obtain ⟨rfl,rfl⟩ := pure_ok ret
  obtain ⟨_,rfl,_,rfl⟩ := take_ok hcap
  obtain ⟨_,hm,paid,eq,_,_,empty⟩ := group_ok hz
  have mem : (Wire.seedQuery c,v.st) ∈ L := by simpa only [Wire.seedQuery,Nat.add_assoc] using hm
  obtain ⟨d₀,start,ew,head,first,raw⟩ := sample5 (c := v) (z := z) mem empty eq hs
  obtain ⟨ds,fin,empty,initialFact,raws,read⟩ := seed_loop start ew head raw loop
  change Success L (forIn [:6] ss putTarget) r out t at fields
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at fields
  obtain ⟨st,targets⟩ := put_targets _ _ _ fields
  obtain ⟨buf,pending,exactTargets⟩ := targets_exact _ _ _ fields
  rw [empty,ByteArray.empty_append] at pending
  rw [st]
  refine ⟨⟨Wire.seedQuery c,ds⟩,⟨fin.record,?_⟩,rfl,ha.extend _,fin,?_,?_⟩
  · change ticket (ds 0) < fee (Trial.seedPrice l)
    rw [initialFact,first]
    cases l <;> exact paid
  · rw [pending,exactTargets,raws]
    rfl
  · intro i
    obtain ⟨s,hs,eq⟩ := read i
    have mem : axes4 s ∈ out.toList.map axes4 := targets.symm ▸ List.mem_map_of_mem hs
    obtain ⟨a,ma,e⟩ := List.mem_map.mp mem
    exact ⟨a,ma,eq.trans e.symm⟩

theorem seed_size {l : Layer} {initial : Digest × Array Packed674.Sample}
    (h : Success L (Trial.trialSeed l) c initial t) : initial.2.size = 6 := by
  unfold Trial.trialSeed at h
  obtain ⟨_,_,_,h⟩ := success_bind h
  obtain ⟨_,_,_,h⟩ := success_bind h
  obtain ⟨a,_,_,h⟩ := success_bind h
  obtain ⟨ss,_,loop,h⟩ := success_bind h
  obtain ⟨out,_,fields,ret⟩ := success_bind h
  obtain ⟨rfl,_⟩ := pure_ok ret
  change Success L (forIn [:5] #[a] seedStep) _ ss _ at loop
  change Success L (forIn [:6] ss putTarget) _ out _ at fields
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at loop fields
  have count := seed_count _ _ _ loop
  have eq := congrArg List.length (put_targets _ _ _ fields).2
  simp only [List.length_map,Array.length_toList] at eq
  change out.size = 6
  rw [eq,count]
  rfl

theorem folds_count {l : Layer} {cs : Array (FE2 × FE2)} {ss samples : Array Packed674.Sample}
    {y target : FE2} (h : Success L (Trial.trialFolds l samples target) c (cs,ss,y) t) :
    ss.size = samples.size + 3 := by
  unfold Trial.trialFolds at h
  obtain ⟨out,last,loop,ret⟩ := success_bind h
  change Success L (forIn (Trial.trialPrices l) (#[],samples,target,[:4]) roundStep) c out last at loop
  rw [← Array.forIn_toList,price_list,List.forIn_cons] at loop
  obtain ⟨_,_,h₀,loop⟩ := success_bind loop
  obtain ⟨s₀,rfl,a₀,p₀⟩ := round_count h₀ (j:=0) rfl (by decide)
  dsimp only at loop
  rw [List.forIn_cons] at loop
  obtain ⟨_,_,h₁,loop⟩ := success_bind loop
  obtain ⟨s₁,rfl,a₁,p₁⟩ := round_count h₁ a₀ (by decide)
  dsimp only at loop
  rw [List.forIn_cons] at loop
  obtain ⟨_,_,h₂,loop⟩ := success_bind loop
  obtain ⟨s₂,rfl,a₂,p₂⟩ := round_count h₂ a₁ (by decide)
  dsimp only at loop
  rw [List.forIn_cons] at loop
  obtain ⟨_,_,h₃,loop⟩ := success_bind loop
  obtain ⟨s₃,rfl,_,p₃⟩ := round_count h₃ a₂ (by decide)
  dsimp only at loop
  rw [List.forIn_nil] at loop
  obtain ⟨rfl,_⟩ := pure_ok loop
  have st : ss = out.2.1 := congrArg (fun z => z.2.1) (pure_ok ret).1
  rw [st,p₃,p₂,p₁,p₀]
  rfl

theorem capture {L : Log} {c t : Cursor} {k : Fin 3}
    {cs : Array (FE2 × FE2)} {ss samples : Array Packed674.Sample} {y target : FE2}
    (h : Success L (Trial.trialFolds (Machine.tree k) samples target) c (cs,ss,y) t) (ha : Anchored L c.st)
    (seg : Segment 30) (seen : seg.Observed L (Trial.seedPrice (Machine.tree k)))
    (read : ∀ i, readIn samples.toList (packProbes 3 6 seg.fields i)) :
    ∃ b : Block, JointDomain.Seed.Observed b L k ∧ b.Layout L c t samples ∧ b.seed = seg ∧
      b.first.data.cs = samples.toList ∧ b.challenges = cs ∧
      b.last.out = ss.toList ∧ b.claim target.toE2 = y.toE2 := by
  rw [show Trial.seedPrice (Machine.tree k) = JointPrice.seed k by fin_cases k <;> decide] at seen
  let l := Machine.tree k
  unfold Trial.trialFolds at h
  obtain ⟨out,last,loop,ret⟩ := success_bind h
  change Success L (forIn (Trial.trialPrices l) (#[],samples,target,[:4]) roundStep) c out last at loop
  rw [← Array.forIn_toList,price_list,List.forIn_cons] at loop
  obtain ⟨x₀,u,h₀,loop⟩ := success_bind loop
  obtain ⟨s₀,e₀,rfl,a₀,f₀,p₀⟩ := live_round h₀ ha (j := 0) (m := 2) rfl (by decide) rfl
  dsimp only at loop
  rw [List.forIn_cons] at loop
  obtain ⟨x₁,v,h₁,loop⟩ := success_bind loop
  obtain ⟨s₁,e₁,rfl,a₁,f₁,p₁⟩ := live_round h₁ (a₀.layout.finish.anchor a₀.layout.chain)
    (j := 1) (m := 1) a₀.next (by decide) rfl
  dsimp only at loop
  rw [List.forIn_cons] at loop
  obtain ⟨x₂,w,h₂,loop⟩ := success_bind loop
  obtain ⟨s₂,e₂,rfl,a₂,f₂,p₂⟩ := live_round h₂ (a₁.layout.finish.anchor a₁.layout.chain)
    (j := 2) (m := 0) a₁.next (by decide) rfl
  dsimp only at loop
  rw [List.forIn_cons] at loop
  obtain ⟨x₃,f,h₃,loop⟩ := success_bind loop
  obtain ⟨s₃,e₃,rfl,a₃,end₃,p₃⟩ := last_round h₃ (a₂.layout.finish.anchor a₂.layout.chain) a₂.next
  dsimp only at loop
  rw [List.forIn_nil] at loop
  obtain ⟨eqOut,eqLast⟩ := pure_ok loop
  subst out last
  have cfg := (pure_ok ret).1
  have eq : cs = s₃.1 := congrArg Prod.fst cfg
  have st : ss = s₃.2.1 := congrArg (fun z => z.2.1) cfg
  have et : y = s₃.2.2.1 := congrArg (fun z => z.2.2) cfg
  rw [(pure_ok ret).2,eq,st,et]
  have probe : ∀ i, readAt e₀.data (packProbes 3 6 seg.fields i) := by
    intro i
    rw [readAt_iff,a₀.checks]
    exact read i
  have first : Joined (m := 2) e₀ e₁ := by rw [Joined,a₁.checks]; exact f₀
  have second : Joined (m := 1) e₁ e₂ := by rw [Joined,a₂.checks]; exact f₁
  have third : Joined (m := 0) e₂ e₃ := by rw [Joined,a₃.checks]; exact f₂
  let b : Block := ⟨seg,e₀,e₁,e₂,e₃,probe,first,second,third⟩
  refine ⟨b,⟨seen,a₀.seen,a₁.seen,a₂.seen,a₃.seen⟩,
    ⟨u,v,w,_,_,_,a₀.layout,a₁.layout,a₂.layout,a₃.layout,p₀.1,p₁.1,p₂.1,p₃,
     a₁.checks.trans p₀.2,a₂.checks.trans p₁.2,a₃.checks.trans p₂.2⟩,rfl,a₀.checks,?_,end₃.symm,?_⟩
  · rw [a₃.pair,a₂.pair,a₁.pair,a₀.pair]; rfl
  · rw [a₃.claim,a₂.claim,a₁.claim,a₀.claim]; rfl

structure Seeded (L : Log) (k : Fin 3) (init : Digest × Array Packed674.Sample) (c t : Cursor) : Prop where
  source : Success L (Trial.trialSeed (tree k)) c init t ∧ Anchored L c.st

structure Folded (L : Log) (k : Fin 3) (s : Wire.State) (c u : Cursor)
    (b : Block) (ss : Array Packed674.Sample) (y : FE2) : Prop where
  run : Success L (Trial.trialFolds (tree k) s.1.2 s.2.1) c (b.challenges,ss,y) u
  seen : JointDomain.Seed.Observed b L k
  layout : b.Layout L c u s.1.2
  seed : ∃ i j, Success L (Trial.trialSeed (tree k)) i s.1 j ∧ Anchored L i.st ∧
    b.seed.query = Wire.seedQuery i ∧ Chain L b.seed.query ∧ Finish L b.seed.query j.st b.seed.draw
  probes : ∀ i, fullRead b.first.data.cs (fullProbes b.seed.fields i)
  input : b.first.data.cs = s.1.2.toList
  output : b.last.out = ss.toList
  claim : b.claim s.2.1.toE2 = y.toE2
  size : ss.size = 9

variable {L : Log} {k : Fin 3} {s z : Wire.State} {c t u : Cursor}
    {cs : Array (FE2 × FE2)} {ss : Array Packed674.Sample} {y : FE2}

theorem folded_run {i j : Cursor} (seed : Seeded L k s.1 i j) (anchor : Anchored L c.st)
    (h : Success L (Trial.trialFolds (tree k) s.1.2 s.2.1) c (cs,ss,y) u) :
    ∃ b, Folded L k s c u b ss y ∧ b.challenges = cs ∧ b.seed.query = Wire.seedQuery i ∧
      s.1.2 = seedSamples b.seed.draw j.pending := by
  obtain ⟨hi,ai⟩ := seed.source
  obtain ⟨seg,seen,query,chain,finish,exactTargets,read⟩ := seed_capture hi ai
  obtain ⟨b,observed,layout,es,input,ch,out,claim⟩ := capture h anchor seg seen (fun i => full_to_read (read i))
  subst seg cs
  exact ⟨b,⟨h,observed,layout,⟨i,j,hi,ai,query,chain,finish⟩,by rw [input]; exact read,input,out,claim,
    by rw [folds_count h,seed_size hi]⟩,rfl,query,exactTargets⟩


end
end Packed674.BEEP.TrialProof
namespace Packed674.Columns14.Trial
open RecursionFast Lvm Packed674.Wire
open Layer (Live query_inv)
open JointBinding (Linked)
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 15000
def Valid (l : Layer) (root : Digest) (L : Log) (xs : Live) :=
  ∀ x ∈ xs, Linked l root L x.1 x.2

variable {l : Layer} {root : Digest} {L : Log} {i : Nat} {d : Digest} {xs ys : Live}

theorem insert_valid (e : Layer.insert i d xs = some ys) (v : Valid l root L ys) :
    Linked l root L i d ∧ Valid l root L xs := by
  induction xs generalizing ys with
  | nil => simp [Layer.insert] at e; subst ys; exact ⟨v (i,d) (.head _), by simp [Valid]⟩
  | cons x xs ih =>
    obtain ⟨j,a⟩ := x
    rw [Layer.insert] at e
    split at e
    · cases e; exact ⟨v _ (.head _),fun x hx => v x (.tail _ hx)⟩
    split at e
    · next eq =>
        split at e
        · next h => cases e; subst j; rw [beq_iff_eq.mp h]; exact ⟨v _ (.head _),v⟩
        · contradiction
    cases he : Layer.insert i d xs with
    | none => simp [he] at e
    | some zs =>
      simp [he] at e
      subst ys
      obtain ⟨hd,hxs⟩ := ih he (fun x hx => v x (.tail _ hx))
      refine ⟨hd, ?_⟩
      intro x hx
      cases hx with
      | head => exact v _ (.head _)
      | tail _ h => exact hxs _ h

theorem sibling_valid {w j k k' : Nat} {buf : ByteArray}
    (e : sibling w j xs buf k = some (d,ys,k'))
    (v : Valid l root L ys) (h : Linked l root L j d) : Valid l root L xs := by
  match xs with
  | [] => simp [Valid]
  | (u,a)::rest =>
    by_cases hj : u = j
    · subst u
      simp [sibling] at e
      obtain ⟨rfl,rfl,rfl⟩ := e
      simp [Valid,h] at v ⊢
      exact v
    · simp [sibling,hj,guard] at e
      split at e <;> simp_all

theorem ascend_valid {buf : ByteArray} {n k stop : Nat}
    (e : (ascend l root buf n xs k).runLog L = some (some stop)) :
    Valid l root L xs := by
  induction n generalizing xs k with
  | zero => cases xs <;> simp [ascend,OProg.runLog] at e
  | succ n ih =>
    match xs with
    | [] => simp [Valid]
    | (i,d)::rest =>
      rw [ascend] at e
      split at e
      · next hi =>
        simp [OProg.runLog] at e
        obtain ⟨⟨rfl,rfl⟩,_⟩ := e
        subst i
        simp [Valid, Linked.top]
      dsimp only at e
      split at e
      · simp [OProg.runLog] at e
      next s tail k' hs =>
        obtain ⟨h,hh,hr⟩ := query_inv e
        split at hr
        · simp [OProg.runLog] at hr
        next zs hz =>
          obtain ⟨hp,ht⟩ := insert_valid hz (ih hr)
          have pair : Linked l root L i d ∧
              Linked l root L (if i % 2 == 0 then i+1 else i-1) s := by
            split at hh <;> rename_i hm
            · simp [hm]; simp at hm
              convert And.intro (Linked.left hh hp) (Linked.right hh hp) using 2 <;> omega
            · simp [hm]; simp at hm
              convert And.intro (Linked.right hh hp) (Linked.left hh hp) using 2 <;> omega
          have hv := sibling_valid hs ht pair.2
          simp [Valid,pair.1] at hv ⊢
          exact hv

inductive Evidence (l : Layer) (root : Digest) (L : Log) (cs : Array (FE2 × FE2))
    (poly : Array FE2) : List Nat → Cursor → Array Sample → Array Sample → Prop
  | done {c rows} : Evidence l root L cs poly [] c rows rows
  | step {p ps c rows out x row c'} :
      (l.point p).runLog L = some x →
      readRow l cs poly x c = some (row,c') →
      l.trial_Opened root L p row →
      Evidence l root L cs poly ps c' (collect l cs x row rows) out →
      Evidence l root L cs poly (p::ps) c rows out


theorem read_trial_row {l : Layer} {cs : Array (FE2 × FE2)} {poly : Array FE2} {x : Nat}
    {c t : Cursor} {row : ByteArray}
    (h : (if l == .first then Reader.row14 c else readRow l cs poly x c) = some (row,t)) :
    readRow l cs poly x c = some (row,t) := by
  split at h
  · next he =>
    have : l = .first := beq_iff_eq.mp he
    subst l
    have hv : Layer.first.ValidRow row := Reader.row14_valid h
    simp [Reader.row14,guard] at h
    split at h <;> simp_all
    split at h <;> simp_all
    obtain ⟨rfl,rfl⟩ := h
    simp_all [Packed674.Wire.readRow,guard]
  · exact h

theorem payload_eq (l : Layer) (row : ByteArray) :
    row.extract 0 (if l == .first then 224 else 256) = l.payload row := by cases l <;> rfl
theorem trialOpenRows_valid {l : Layer} {root : Digest} {L : Log} {cs : Array (FE2 × FE2)}
    {poly : Array FE2} {start size : Nat} {ps : List Nat} {live : Layer.Live}
    {rows out : Array Sample} {c c' : Cursor}
    (e : (trialOpenRows l root cs poly start ps live rows c).runLog L = some (some (size,out),c')) :
    Valid l root L live ∧ Evidence l root L cs poly ps c rows out := by
  induction ps generalizing live rows c with
  | nil =>
    rw [trialOpenRows] at e
    obtain ⟨res,he,hr⟩ := bind_inv e
    cases res with
    | none => simp [OProg.runLog] at hr
    | some k =>
      simp [OProg.runLog] at hr
      exact ⟨ascend_valid he, by rw [← hr.1.2]; exact .done⟩
  | cons p ps ih =>
    rw [trialOpenRows] at e
    split at e
    · next hp =>
      obtain ⟨x,hx,hr⟩ := bind_inv e
      split at hr
      · simp [OProg.runLog] at hr
      next row cur hrow =>
        obtain ⟨d,hd,hs⟩ := Layer.query_inv hr
        split at hs
        · simp [OProg.runLog] at hs
        next ys hy =>
          obtain ⟨v,ev⟩ := ih hs
          obtain ⟨hl,vl⟩ := insert_valid hy v
          rw [payload_eq] at hd
          have hrow := read_trial_row hrow
          exact ⟨vl,.step hx hrow ⟨hp,readRow_size hrow,d,hd,hl⟩ ev⟩
    · simp [OProg.runLog] at e
variable {L : Log} {c t : Cursor} {l : Layer} {cs : Array (FE2 × FE2)} {poly : Array FE2}
    {root : Digest} {size : Nat} {out : Array Sample}

theorem trial_readRow_state {x : Nat} {row : ByteArray} (h : readRow l cs poly x c = some (row,t)) :
    t.st = c.st ∧ t.pi = c.pi := by
  cases l <;> simp [readRow,guard] at h <;> split at h <;> simp_all [Option.bind_eq_some_iff] <;> grind

theorem rows_state {start : Nat} {ps : List Nat} {live : Layer.Live} {rows : Array Sample}
    (e : (trialOpenRows l root cs poly start ps live rows c).runLog L = some (some (size,out),t)) :
    t.st = c.st ∧ t.pi = c.pi ∧ size = t.k-start := by
  induction ps generalizing live rows c with
  | nil =>
    rw [trialOpenRows] at e
    obtain ⟨res,_,hr⟩ := bind_inv e
    cases res with
    | none => cases hr
    | some k =>
      simp only [OProg.runLog,Option.some.injEq,Prod.mk.injEq] at hr
      rw [← hr.2,← hr.1.1]
      exact ⟨rfl,rfl,rfl⟩
  | cons p ps ih =>
    rw [trialOpenRows] at e
    split at e
    · obtain ⟨x,_,hr⟩ := bind_inv e
      split at hr
      · cases hr
      next row cur hrow =>
        obtain ⟨d,_,hs⟩ := Layer.query_inv hr
        split at hs
        · cases hs
        next =>
          obtain ⟨a,b,k⟩ := ih hs
          obtain ⟨f,g⟩ := readRow_state (read_trial_row hrow)
          exact ⟨a.trans f,b.trans g,k⟩
    · cases e


end Packed674.Columns14.Trial
namespace Packed674.Columns14.Trial
open Packed674.Columns14.Internal
open RecursionFast Lvm Packed674.Wire Machine
open Reader (PartialOpening state start advanceClaim equation rawTail tailPoly)
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
set_option linter.constructorNameAsVariable false
variable {L : Log} {c t i j : Cursor} {s z : PartialOpening} {l : Layer}
  {root : Digest} {cs : Array (FE2 × FE2)} {p : Array FE2} {n : Nat} {rows : Array Sample}

theorem expand_chain {L : Log} (l : Layer) (n : Nat) (a : Digest) (ps : List Nat)
    {out : List Nat} {d : Digest} (ha : Anchored L a)
    (h : (morePositions l n a ps).runLog L = some (out,d)) : Anchored L d := by
  induction n generalizing a ps with
  | zero =>
    simp [morePositions,OProg.runLog] at h
    exact h.2 ▸ ha
  | succ n ih =>
    rw [morePositions] at h
    obtain ⟨b,hb,hr⟩ := Layer.query_inv h
    have hc := ha.extend .empty
    rw [ByteArray.append_empty] at hc
    exact ih b _ ⟨_,hc,hb⟩ hr

theorem draw_chain {L : Log} {l : Layer} {a d : Digest} {nonce : ByteArray} {ps : List Nat}
    (ha : Anchored L a) (h : (trialDraw l a nonce).runLog L = some (some (ps,d))) :
    Anchored L d := by
  unfold trialDraw at h
  split at h
  · obtain ⟨b,hb,hr⟩ := Layer.query_inv h
    dsimp only at hr
    split at hr
    · obtain ⟨r,he,hr⟩ := bind_inv hr
      change some (some r) = some (some (ps,d)) at hr
      cases hr
      exact expand_chain l _ _ _ ⟨_,ha.extend nonce,hb⟩ he
    · cases hr
  · cases h
theorem take_raw {b : ByteArray} {n : Nat} (h : Success L (takeBytes n false) c b t) :
    c.k + n ≤ c.pi.size ∧ b = c.pi.extract c.k (c.k+n) ∧ b.size = n ∧
      t = {c with k := c.k+n,pending := c.pending} := by
  unfold takeBytes at h
  obtain ⟨x,u,hget,h⟩ := success_bind h
  change some (some c,c) = some (some x,u) at hget
  cases hget
  obtain ⟨a,v,hg,h⟩ := success_bind h
  by_cases hn : c.k+n ≤ c.pi.size
  · simp only [guard,hn,ite_true] at hg
    change some (some PUnit.unit,c) = some (some a,v) at hg
    cases hg
    obtain ⟨_,w,hset,h⟩ := success_bind h
    change some (some PUnit.unit,{c with k := c.k+n,pending := c.pending}) =
      some (some _,w) at hset
    cases hset
    change some (some (c.pi.extract c.k (c.k+n)),_) = some (some b,t) at h
    cases h
    exact ⟨hn,rfl,by rw [ByteArray.size_extract]; omega,rfl⟩
  · simp only [guard,hn,ite_false] at hg
    change some (none,c) = some (some a,v) at hg
    cases hg


structure AuthAt (L : Log) (l : Layer) (root : Digest) (cs : Array (FE2 × FE2))
    (p : Array FE2) (r : BEEP.Request) (rows : Array Sample) (t : Cursor) : Prop where
  anchor : Anchored L r.cursor.st
  mem : (digestBytes r.cursor.st ++ r.cursor.pending,r.state) ∈ L
  finish : Anchored L t.st
  draw : ∃ ps u, (trialDraw l r.state r.nonce).runLog L = some (some (ps,t.st)) ∧
    ps.length = queries l ∧ Evidence l root L cs p ps u #[] rows
  run : ∃ n, Success L (trialRows l root cs p) {r.cursor with st := r.state,pending := .empty} (n,rows) t

theorem auth_at {d : Digest} (a : Anchored L c.st)
    (mem : (digestBytes c.st ++ c.pending,d) ∈ L)
    (h : Success L (trialRows l root cs p) {c with st := d,pending := .empty} (n,rows) t) :
    AuthAt L l root cs p ⟨c,d⟩ rows t := by
  obtain ⟨nonce,u,ps,last,read,draw,len,opened⟩ := rows_trace h
  obtain ⟨_,rfl,_,rfl⟩ := take_raw read
  obtain ⟨st,_,_⟩ := rows_state opened
  refine ⟨a,mem,?_,⟨ps,_,?_,len,(trialOpenRows_valid opened).2⟩,n,h⟩
  · rw [st]
    exact draw_chain ⟨_,a.extend _,mem⟩ draw
  · rw [st]; exact draw

structure EarlyAt (L : Log) (k next : Fin 3) (s z : PartialOpening)
    (i j c t : Cursor) (e : BEEP.Early) : Prop where
  link : ∃ u v, BEEP.TrialProof.Folded L k (state s) c u e.block e.ss e.y ∧
    Success L (takeBytes 64) u e.high v ∧ BEEP.TrialProof.Seeded L next z.next v e.request.cursor
  seedQuery : e.block.seed.query = Packed674.Wire.seedQuery i
  samples : s.next.2 = BEEP.seedSamples e.block.seed.draw j.pending
  auth : AuthAt L (tree k) s.next.1 e.block.challenges #[] e.request e.rows e.groupStart
  group : Success L (group (9+queries (tree k))) e.groupStart e.r t
  guarded : highBlock e.high 0 = true
  claim : z = advanceClaim (tree k) s e.block.challenges e.ss e.y e.high z.next e.rows e.r

theorem early_at {k next : Fin 3}
    (step : (if tree k == .first then Layer.middle else .last) = tree next)
    (seeded : BEEP.TrialProof.Seeded L k s.next i j) (anchor : Anchored L c.st)
    (h : EarlyTrace L (tree k) s c z t) :
    ∃ e, EarlyAt L k next s z i j c t e ∧ Anchored L t.st ∧
      ∃ v, BEEP.TrialProof.Seeded L next z.next v e.request.cursor := by
  obtain ⟨a,ss,y,u,high,v,initialState,w,d,e,bytes,out,g,r,fold,read,guarded,seed,adv,auth,group,rfl⟩ := h
  obtain ⟨b,hb,rfl,query,samples⟩ := BEEP.TrialProof.folded_run (s := state s) seeded anchor fold
  obtain ⟨au,_⟩ := BEEP.TrialProof.folds_run hb.run anchor
  obtain ⟨_,_,_,rfl⟩ := take_ok read
  rw [step] at seed
  have nextSeed : BEEP.TrialProof.Seeded L next initialState _ w := ⟨seed,au⟩
  obtain ⟨mem,rfl⟩ := advance_ok adv
  have seen := auth_at (BEEP.TrialProof.seed_run seed au).1 mem auth
  obtain ⟨_,mem,_⟩ := group_ok group
  let e : BEEP.Early := ⟨b,ss,y,high,out,r,g,⟨w,d⟩⟩
  exact ⟨e,⟨⟨u,_,hb,read,nextSeed⟩,query,samples,seen,group,guarded,rfl⟩,
    ⟨_,seen.finish.extend _,mem⟩,_,nextSeed⟩


structure LastAt (token : ByteArray) (L : Log) (s : PartialOpening) (i j c t : Cursor) (lambda : FE2)
    (eq : Equation) (b : BEEP.Block) (r : BEEP.Request) (z : Packed674.Wire.State) : Prop where
  fold : ∃ u ss high raw v, BEEP.TrialProof.Folded L 2 (state s) c u b ss z.2.1 ∧
    Success L (takeBytes 1616 false) u raw v ∧ r.cursor = {v with pending := high} ∧
    (taggedQuery (digestBytes u.st ++ high) token).runLog L = some (some r.state) ∧
    highBlock high 1552 = true ∧ z.2.2.2.2.2 = rawTail high ∧
    ∀ a ∈ ss, terminalCheck a (tailPoly high) = true
  seedQuery : b.seed.query = Packed674.Wire.seedQuery i
  samples : s.next.2 = BEEP.seedSamples b.seed.draw j.pending
  auth : ∃ out, AuthAt L .last s.next.1 b.challenges (terminalPad z.2.2.2.2.2 101) r out t
  publicEq : eq = equation s lambda b.challenges z.2.1 (terminalPad z.2.2.2.2.2 101)

theorem last_at {token : ByteArray} {base : Nat} {lambda : FE2} {eq : Equation}
    (seeded : BEEP.TrialProof.Seeded L 2 s.next i j) (anchor : Anchored L c.st)
    (h : LastTrace token L base lambda s c eq t) :
    ∃ b r z, LastAt token L s i j c t lambda eq b r z := by
  obtain ⟨a,ss,y,u,raw,v,r,tag,⟨n,out⟩,fold,_,read,_,_,guarded,checks,logged,auth,_,_,rfl⟩ := h
  obtain ⟨b,hb,rfl,query,samples⟩ := BEEP.TrialProof.folded_run (s := state s) seeded anchor fold
  obtain ⟨au,_⟩ := BEEP.TrialProof.folds_run hb.run anchor
  have eq := (take_raw read).2.2.2
  subst v
  let high := restoredHigh raw r
  let cur : Cursor := {u with k := u.k+1616,pending := high}
  have seen := auth_at (c := cur) au (taggedQuery_log logged).1 auth
  exact ⟨b,⟨cur,tag⟩,(s.next,y,#[],s.alphas ++ b.challenges.map Prod.fst,s.terms,rawTail high),
    ⟨u,ss,high,raw,_,hb,read,rfl,logged,guarded,rfl,checks⟩,query,samples,⟨out,seen⟩,rfl⟩
structure Run (token : ByteArray) (L : Log) (i j c : Cursor) (target : FE2) (initial : Digest × Array Sample)
    (eq : Equation) (e : BEEP.Execution) : Prop where
  answers : Success L (takeBytes 48) c e.answers e.u
  mix : Success L (group 4) e.u eq.lambda e.v
  seeds : (∃ m, BEEP.TrialProof.Seeded L 1 e.a.1 m e.first.request.cursor ∧
      e.middle.block.seed.query = Packed674.Wire.seedQuery m) ∧
    (∃ n, BEEP.TrialProof.Seeded L 2 e.b.1 n e.middle.request.cursor ∧
      e.last.seed.query = Packed674.Wire.seedQuery n)
  stages : ∃ a b m n,
    e.a = state a ∧ e.b = state b ∧
    EarlyAt L 0 1 (start initial target e.answers eq.lambda) a i j e.v e.i e.first ∧
    EarlyAt L 1 2 a b m e.first.request.cursor e.i e.j e.middle ∧
    LastAt token L b n e.middle.request.cursor e.j e.k eq.lambda eq e.last e.request e.z

theorem execution {token : ByteArray} {base : Nat} {target : FE2} {initial : Digest × Array Sample} {eq : Equation}
    (seeded : BEEP.TrialProof.Seeded L 0 initial i j) (anchor : Anchored L c.st)
    (h : OpeningTrace token L base target initial c eq t) :
    ∃ e, Run token L i j c target initial eq e ∧ e.k = t := by
  obtain ⟨answers,u,lambda,v,x,w,y,z,read,g,first,middle,last⟩ := h
  obtain ⟨_,_,_,hu⟩ := take_ok read
  obtain ⟨_,mem,_⟩ := group_ok g
  have au : Anchored L u.st := by rw [hu]; exact anchor
  obtain ⟨a,ha,aw,m,sm⟩ := early_at (k := 0) (next := 1) rfl seeded ⟨_,au.extend _,mem⟩ first
  obtain ⟨b,hb,az,n,sn⟩ := early_at (k := 1) (next := 2) rfl sm aw middle
  obtain ⟨d,r,f,hf⟩ := last_at sn az last
  have he : eq.lambda = lambda := congrArg Equation.lambda hf.publicEq
  let e : BEEP.Execution := ⟨answers,u,v,w,z,t,a,b,d,r,state x,state y,f⟩
  refine ⟨e,⟨read,?_,⟨⟨m,sm,hb.seedQuery⟩,⟨n,sn,hf.seedQuery⟩⟩,x,y,m,n,rfl,rfl,?_,hb,?_⟩,rfl⟩
  · rw [he]; exact g
  · rw [he]; exact ha
  · rw [he]; exact hf


end Packed674.Columns14.Trial
