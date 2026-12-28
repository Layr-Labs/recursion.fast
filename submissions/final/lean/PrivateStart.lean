import PrivateFrontData

-- Use a single private opening execution for all three root cutoffs.
/-! ## Start -/

section
namespace Packed674.Columns14.SharedChain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Layer
open Machine.Chain (piece queryAt queryAt_mem samplesAt seedFeed drawsAt seedBuffer)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
open Lvm.Replay Lvm6.V Lvm6.Subfield32.Snd Lvm6.Subfield32.Fast
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.EndToEnd.Front Adaptive PackedTable Table BEEP.Grid
open Packed674.Wire
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
variable {L t : Log} {π front v : Proof} {u : Assignment JointDomain.keys}
    {c w : Cursor} {initial : Digest × Array Packed674.Sample} {j : Fin L.length}
    {last : NS} {r : Compact.Result × Internal.Extra} {e : Execution} {eq : Equation}

variable {token : ByteArray} {vk stmt : Digest}
structure Start (vk stmt : Digest) (token : ByteArray) (L : Log) (v π front : Proof) (c w : Cursor) (initial : Digest × Array Packed674.Sample)
    (last : NS) (r : Compact.Result × Internal.Extra) (eq : Equation) (e : Execution) : Prop where
  key : Internal.matchesHeader vk stmt front = true
  matrix : Internal.checkedData.1 = true
  size : 15592 ≤ v.size
  clean : ¬FullBad L
  view : View π front v
  ver : (piece v (span 1)).data.getD 7 0 = 3
  flag : V.flagB = true
  live : Packed674.Unified.Terminal.liveOk = true
  seed : BEEP.TrialProof.Seeded L 0 initial c w
  room : c.pending.size + 72 ≤ queryCap
  before : At L v 32 w.st
  buf : w.pending = π.extract 3904 4000
  stop : At L v 152 last.st
  drive : ∀ k : NS → OProg Bool, (k last).runLog L = some true →
      (driveN front [] Internal.schedule (privateStart w) k).runLog L = some true
  cap : Internal.capture stmt front last.acc.reverse = some (r,[])
  empty : last.buf.isEmpty = true
  run : Trial.Run token L c w {w with st := last.st,pending := last.buf}
      (Internal.frontClaim r front).v initial eq e
  history : HistoryAt L v π e
  check : project14 (Internal.frontClaim r front) eq = eq.required

theorem Start.trace (h : Start vk stmt token L v π front c w initial last r eq e) :
    BEEP.Grid.Trace L front (privateStart w) last (privateGroups.flatMap code) := by
  let k := fun z : NS => OProg.ret (decide (z = last))
  obtain ⟨z,ok,tr⟩ := walk_runs Internal.schedule Internal.simple_schedule (privateStart w) k
    (h.drive k (by simp [k,OProg.runLog]))
  simp [k,OProg.runLog] at ok
  subst z
  rwa [privateGrouped] at tr
end
end Packed674.Columns14.SharedChain
end

namespace Packed674.JointBinding
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
open RecursionFast
variable {l : Layer} {root : Digest} {L : Log}
theorem Linked.preimage {i : Nat} {d : Digest} (h : Linked l root L i d) :
    (i = 1 ∧ d = root) ∨ ∃ a b, (Columns14.Trial.pair l 1 a b,root) ∈ L := by
  induction h with
  | top => exact .inl ⟨rfl,rfl⟩
  | @left i a b d he _ ih | @right i a b d he _ ih =>
    right
    rcases ih with ⟨rfl,rfl⟩|h
    · exact ⟨a,b,he⟩
    · exact h

end Packed674.JointBinding
namespace Packed674.Columns14.SharedChain
open RecursionFast Lvm Lvm.FS Packed674.Wire Machine
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000

variable {L : Log} {c t : Cursor}
theorem trial_cutoff {l : Layer} {initial : Digest × Array Sample}
    (h : Success L (Trial.trialSeed l) c initial t) (ha : Anchored L c.st)
    (hu : (L.map Prod.fst).Nodup) :
    initial.1 = seedRoot c ∧ Chain L (seedQuery c) ∧ c.k + 40 ≤ c.pi.size ∧
    ∃ i : Fin L.length, L[i.val].1 = seedQuery c ∧ ticket L[i.val].2 < fee (Trial.seedPrice l) ∧
      ∀ j : Fin L.length, L[j.val].1 = seedQuery c → j = i := by
  obtain ⟨hn,i,d,hi,hp⟩ := BEEP.TrialProof.seed_logged h
  obtain ⟨lt,e⟩ := List.getElem?_eq_some_iff.mp hi
  refine ⟨BEEP.TrialProof.seed_root h,ha.extend _,hn,⟨i,lt⟩,congrArg Prod.fst e,?_,?_⟩
  · simpa only [e] using hp
  · intro j hj
    have eq : (L.map Prod.fst)[j.val]'(by simp) = (L.map Prod.fst)[i]'(by simpa using lt) := by
      simpa only [List.getElem_map,e] using hj
    exact Fin.ext (hu.getElem_inj_iff.mp eq)

structure TrialFrozenRoot (l : Layer) (L : Log) (root : Digest) (i : Fin L.length) : Prop where
  small : L[i.val].1.size ≤ queryCap
  chain : Chain L L[i.val].1
  paid : ticket L[i.val].2 < fee (Trial.seedPrice l)
  unique : ∀ j : Fin L.length, L[j.val].1 = L[i.val].1 → j = i
  early : ∀ q, (q,root) ∈ L → (q,root) ∈ L.take i.val

theorem frozen_seed {L : Log} {l : Layer} {initial : Digest × Array Sample}
    {c t : Cursor} (h : Success L (Trial.trialSeed l) c initial t) (ha : Anchored L c.st)
    (hb : ¬ FullBad L) (size : c.pending.size + 72 ≤ queryCap) :
    ∃ i : Fin L.length, TrialFrozenRoot l L initial.1 i := by
  obtain ⟨root,chain,hn,i,hi,paid,unique⟩ := trial_cutoff h ha (Classical.byContradiction fun e => hb (.inl e))
  have hs : (Wire.seedQuery c).size ≤ queryCap := by
    simp only [Wire.seedQuery,ByteArray.size_append,ByteArray.size_extract,
      show (digestBytes c.st).size = 32 from c.st.size_toArray]
    omega
  rw [root]
  refine ⟨i,by rwa [hi],?_,paid,?_,fun _ hq => seed_before c hn hs hb i hi hq⟩
  · rwa [hi]
  · rwa [hi]

end Packed674.Columns14.SharedChain
/-! ## Roots -/

section
namespace Packed674.Columns14.SharedChain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Layer
open Machine.Chain (piece queryAt queryAt_mem samplesAt seedFeed drawsAt seedBuffer)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
open Lvm.Replay Lvm6.V Lvm6.Subfield32.Snd Lvm6.Subfield32.Fast
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.EndToEnd.Front Adaptive PackedTable Table BEEP.Grid
open Packed674.Wire
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
variable {token : ByteArray} {vk stmt : Digest} {L t : Log} {π front v : Proof} {u : Assignment JointDomain.keys}
    {c w : Cursor} {initial : Digest × Array Packed674.Sample} {j : Fin L.length}
    {last : NS} {r : Compact.Result × Internal.Extra} {e : Execution} {eq : Equation}
theorem preimage14 {l : Layer} {root : Digest} {cs : Array (FE2 × FE2)}
    {poly : Array FE2} {out : Array Packed674.Sample} {req : Request}
    (h : Trial.AuthAt L l root cs poly req out w) :
    ∃ a b, (Columns14.Trial.pair l 1 a b,root) ∈ L := by
  obtain ⟨ps,z,_,len,ev⟩ := h.draw
  have evidence := ev
  cases evidence with
  | done => cases l <;> cases len
  | @step p _ _ _ _ _ _ _ _ _ op =>
    obtain ⟨hp,_,_,_,link⟩ := op
    have low := (l.trial_leaf_range p hp).1
    have big : 1 < Trial.sites l := by cases l <;> decide
    exact link.preimage.resolve_left (by rintro ⟨e,_⟩; omega)

theorem root14 {l : Layer} {root : Digest} {cs : Array (FE2 × FE2)}
    {poly : Array FE2} {out : Array Packed674.Sample} {req : Request} {i : Fin L.length}
    (h : Trial.AuthAt L l root cs poly req out w)
    (seed : TrialFrozenRoot l L root i) (clean : ¬FullBad L) :
    ∃ j, TrialRoot l L root j ∧ j.val < i.val := by
  obtain ⟨a,b,mem⟩ := preimage14 h
  obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp (seed.early _ mem)
  rw [List.length_take] at hj
  rw [List.getElem_take] at he
  have nd : (L.map Prod.snd).Nodup := Classical.byContradiction fun e => clean (.inr (.inl e))
  refine ⟨⟨j,by omega⟩,⟨⟨a,b,he⟩,by dsimp; omega,?_⟩,by dsimp; omega⟩
  intro k hk
  have eq : (L.map Prod.snd)[k.val]'(by simp) = (L.map Prod.snd)[j]'(by simp; omega) := by
    simpa only [List.getElem_map,he] using hk
  exact Fin.ext (nd.getElem_inj_iff.mp eq)

theorem frozen_next {k l : Fin 3} {st z : Reader.PartialOpening} {i d : Cursor} {f : Early}
    (run : Trial.EarlyAt L k l st z i d c w f) (clean : ¬FullBad L) :
    ∃ idx, TrialFrozenRoot (tree l) L z.next.1 idx := by
  obtain ⟨b,t,fold,read,seed⟩ := run.link
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,empty,_⟩ := fold.layout
  obtain ⟨_,_,size,rfl⟩ := take_ok read
  exact frozen_seed seed.source.1 seed.source.2 clean (by rw [ByteArray.size_append,empty,size]; decide)

structure Roots (L : Log) (initial : Digest × Array Packed674.Sample) (e : Execution) where
  j₀ : Fin L.length
  j₁ : Fin L.length
  j₂ : Fin L.length
  first : TrialRoot (tree 0) L initial.1 j₀
  middle : TrialRoot (tree 1) L e.a.1.1 j₁
  last : TrialRoot (tree 2) L e.b.1.1 j₂

theorem Start.roots (h : Start vk stmt token L v π front c w initial last r eq e) :
    Nonempty (Roots L initial e) := by
  obtain ⟨a,b,m,n,ea,eb,first,middle,final⟩ := h.run.stages
  obtain ⟨_,s₀⟩ := frozen_seed h.seed.source.1 h.seed.source.2 h.clean h.room
  obtain ⟨_,s₁⟩ := frozen_next first h.clean
  obtain ⟨_,s₂⟩ := frozen_next middle h.clean
  obtain ⟨_,auth⟩ := final.auth
  obtain ⟨j₀,e₀,_⟩ := root14 first.auth s₀ h.clean
  obtain ⟨j₁,e₁,_⟩ := root14 middle.auth s₁ h.clean
  obtain ⟨j₂,e₂,_⟩ := root14 auth s₂ h.clean
  exact ⟨⟨j₀,j₁,j₂,e₀,by rw [ea]; exact e₁,by rw [eb]; exact e₂⟩⟩
end
end Packed674.Columns14.SharedChain

end
