import PrivateRoute
section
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
end
section
namespace Packed674.Columns14.Input
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Machine RowFold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 10000
def Guarded (l : Fin 3) (p : Array FE2) := ∃ high : Proof,
  highBlock high (if l = 2 then 1552 else 0) = true ∧
  p = Array.ofFn fun i : Fin (highCount l) => readE high (16*i.val)
theorem Guarded.degree {l : Fin 3} {p : Array FE2} (g : Guarded l p) (lo : Nat → E2) :
    4 < (polynomial l lo (highE p)).natDegree ∧
      (polynomial l lo (highE p)).natDegree ≤ Recovery.degree l := by
  refine ⟨?_,Nat.le_of_lt_succ ((degree_bound l _ _).trans_le
    (show supplied l ≤ Recovery.degree l + 1 by fin_cases l <;> decide))⟩
  obtain ⟨high,hb,rfl⟩ := g
  let start := highCount l - 4
  rw [show (if l = 2 then 1552 else 0) = 16*start by unfold start; fin_cases l <;> decide] at hb
  obtain ⟨j,hj,nz⟩ := List.any_eq_true.mp hb
  have hj := List.mem_range.mp hj
  have nz := of_decide_eq_true nz
  have bounds : 4 ≤ highCount l ∧ 4 < lowCount l + start ∧ supplied l ≤ 2^64 := by
    unfold start; fin_cases l <;> decide
  have lt : start+j < highCount l := by unfold start; omega
  rw [polynomial_eq]
  refine lt_of_lt_of_le (show 4 < lowCount l + (start+j) by omega)
    (message_lower _ _ _ bounds.2.2 (by unfold supplied; omega) ?_)
  rw [messageInput,ite_eq_right (by omega),Nat.add_sub_cancel_left,highE,
    getElem!_pos _ _ (by rw [Array.size_ofFn]; exact lt),Array.getElem_ofFn]
  rw [show 16*(start+j) = 16*start + 16*j by omega]
  exact fun eq => nz (FE2.toE2_injective (eq.trans FE2.toE2_zero.symm))
end
end Packed674.Columns14.Input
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
variable {pi : Proof}
open Basis
def pick (k : Fin 3) (L : Log) (j : Fin L.length) (seed : Digest × Array Packed674.Sample)
    (u : Assignment JointDomain.keys) :=
  JointDomain.Seed.select (JointDomain.coordinates (Table.complete L u) k) (JointDomain.Seed.rowsBefore L k (j.val+1) seed.1) seed.2.toList
structure Guards (e : Execution) : Prop where
  high₀ : Input.Guarded 0 e.first.tail
  high₁ : Input.Guarded 1 e.middle.tail
  high₂ : Input.Guarded 2 e.poly
theorem Start.guards {vk stmt : Digest} {token : ByteArray} (h : Start vk stmt token L v π front c w initial last r eq e) :
    Guards e := by
  obtain ⟨_,_,_,_,_,_,first,middle,final⟩ := h.run.stages
  obtain ⟨_,_,high,_,_,_,_,_,_,guarded,poly,_⟩ := final.fold
  exact ⟨⟨_,first.guarded,rfl⟩,⟨_,middle.guarded,rfl⟩,⟨high,guarded,poly⟩⟩
def Roots.visible (h : Roots L initial e) (g : Guards e) :
    ∀ k, JointDomain.Visibility L k := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i)))
  · refine ⟨L.take (h.j₀.val+1),initial.1,e.first.block,
      fun u => Input.polynomial 0 (interleaved 1 (pick 1 L h.j₁ e.a.1 u)) (highE e.first.tail),
      rfl,fun _ => g.high₀.degree _,?_⟩
    intro u v eq
    unfold pick
    rw [eq 1 (by decide)]
  · refine ⟨L.take (h.j₁.val+1),e.a.1.1,e.middle.block,
      fun u => Input.polynomial 1 (interleaved 2 (pick 2 L h.j₂ e.b.1 u)) (highE e.middle.tail),
      rfl,fun _ => g.high₁.degree _,?_⟩
    intro u v eq
    unfold pick
    rw [eq 2 (by decide)]
  · exact ⟨L.take (h.j₂.val+1),e.b.1.1,e.last,fun _ => Input.polynomial 2 0 (highE e.poly),
      rfl,fun _ => g.high₂.degree _,fun _ _ _ => rfl⟩
attribute [local irreducible] JointDomain.keys JointDomain.coordinates Table.complete JointDomain.HiddenOK Input.polynomial
theorem Roots.unhide (h : Roots L initial e) (bytes : Guards e)
    (vis : ∀ k, (h.visible bytes k).visible u) :
    JointDomain.HiddenOK 0 (L.take (h.j₀.val+1)) L initial.1 (Table.complete L u) e.first.block
      (full (Input.shift 0) (interleaved 1 (pick 1 L h.j₁ e.a.1 u)) e.first.tail) ∧
    JointDomain.HiddenOK 1 (L.take (h.j₁.val+1)) L e.a.1.1 (Table.complete L u) e.middle.block
      (full (Input.shift 1) (interleaved 2 (pick 2 L h.j₂ e.b.1 u)) e.middle.tail) ∧
    JointDomain.HiddenOK 2 (L.take (h.j₂.val+1)) L e.b.1.1 (Table.complete L u) e.last
      (terminalPoly (terminalPad e.poly 101)) := by
  constructor
  · rw [← Input.polynomial_early 0 (by decide) (interleaved 1 (pick 1 L h.j₁ e.a.1 u)) e.first.tail]
    exact vis 0
  constructor
  · rw [← Input.polynomial_early 1 (by decide) (interleaved 2 (pick 2 L h.j₂ e.b.1 u)) e.middle.tail]
    exact vis 1
  · rw [← Input.polynomial_last 0 e.poly]
    exact vis 2
end
end Packed674.Columns14.SharedChain
end
end
section
namespace Packed674.Layer
open RecursionFast Lvm.X Lvm.Bip Multiproof.TruncatedMerkle Lvm6.Params17BS
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
def trial_NodeRequest (l : Layer) (i : Nat) (q : ByteArray) :=
  (∃ x y, q = (Columns14.Trial.pair l) i x y) ∨ ∃ row : ByteArray, row.size = l.payloadSize ∧ q = row ++ (Columns14.Trial.header l) i
def trial_LateEdge (l : Layer) (root : Digest) (L : Log) (cutoff child : Nat) :=
  ∃ i a b d q, l.trial_NodeRequest child q ∧ ((Columns14.Trial.pair l) i a b,d) ∈ L.take cutoff ∧ JointBinding.Linked l root (L.take cutoff) i d ∧
    ((child = 2*i ∧ (q,a) ∈ L ∧ (q,a) ∉ L.take cutoff) ∨
     (child = 2*i+1 ∧ (q,b) ∈ L ∧ (q,b) ∉ L.take cutoff))
variable {l : Layer} {root : Digest} {L : Log} {cutoff p i : Nat} {d : Digest}
theorem freeze_link (link : JointBinding.Linked l root L i d)
    (early : ∀ q, (q,root) ∈ L → (q,root) ∈ L.take cutoff)
    (clean : ∀ s j, (Columns14.Trial.leaf l) p / 2^s = j → 0 < j → ¬l.trial_LateEdge root L cutoff j)
    (shift : Nat) (hid : (Columns14.Trial.leaf l) p / 2^shift = i) :
    JointBinding.Linked l root (L.take cutoff) i d ∧ ∀ q, l.trial_NodeRequest i q → (q,d) ∈ L → (q,d) ∈ L.take cutoff := by
  induction link generalizing shift with
  | top => exact ⟨.top,fun q _ => early q⟩
  | @left i a b d he par ih =>
    have pos := par.positive
    obtain ⟨hp,hm⟩ := ih (shift+1) (parent_index (bit := 0) (by decide) hid)
    have mem := hm _ (.inl ⟨a,b,rfl⟩) he
    refine ⟨.left mem hp,fun q req hq => ?_⟩
    by_contra late
    exact clean shift _ hid (by omega) ⟨i,a,b,d,q,req,mem,hp,.inl ⟨rfl,hq,late⟩⟩
  | @right i a b d he par ih =>
    have pos := par.positive
    obtain ⟨hp,hm⟩ := ih (shift+1) (parent_index (bit := 1) (by decide) hid)
    have mem := hm _ (.inl ⟨a,b,rfl⟩) he
    refine ⟨.right mem hp,fun q req hq => ?_⟩
    by_contra late
    exact clean shift _ hid (by omega) ⟨i,a,b,d,q,req,mem,hp,.inr ⟨rfl,hq,late⟩⟩
theorem trial_Opened.freeze {row : ByteArray} (op : l.trial_Opened root L p row)
    (early : ∀ q, (q,root) ∈ L → (q,root) ∈ L.take cutoff)
    (clean : ∀ s j, (Columns14.Trial.leaf l) p / 2^s = j → 0 < j → ¬l.trial_LateEdge root L cutoff j) :
    l.trial_Opened root (L.take cutoff) p row := by
  obtain ⟨hp,hr,d,hm,hl⟩ := op
  obtain ⟨h,e⟩ := freeze_link hl early clean 0 (by simp)
  exact ⟨hp,hr,d,e _ (.inr ⟨_,l.payload_size hr.1,rfl⟩) hm,h⟩
end Packed674.Layer
section ScopePackedBinding
namespace Packed674.Layer
open RecursionFast Lvm.X Lvm.Bip Multiproof.TruncatedMerkle Lvm6.Params17BS
set_option maxRecDepth 5000
set_option maxHeartbeats 450000
variable {l : Layer} {pre : Log} {root : Digest} {p i : Nat}
def trial_Unambiguous (l : Layer) (pre : Log) (root : Digest) (p : Nat) : Prop :=
  ∀ shift i, (Columns14.Trial.leaf l) p / 2^shift = i → 0 < i →
    ∀ q a, JointBinding.Linked l root pre i a → (q ++ (Columns14.Trial.header l) i,a) ∈ pre →
      q.size = (if i < (Columns14.Trial.sites l) then 64 else l.payloadSize) →
      ¬ l.trial_Competing i pre (q ++ (Columns14.Trial.header l) i) a
theorem trial_Unambiguous.clear {c : Digest} {π : Proof} {L : Log} {r : Reader c π L}
    (h : l.trial_Unambiguous (L.take r.cutoff) root p) : l.trial_Clear r root p := by
  intro shift i hi hp q a link k hk eq len clash
  have he : (q ++ (Columns14.Trial.header l) i,a) ∈ L.take r.cutoff :=
    List.mem_iff_getElem.mpr ⟨k,by rw [List.length_take]; have := r.hc; omega,by rw [List.getElem_take,eq]⟩
  apply h shift i hi hp q a link he len
  obtain ⟨q',b,mem,rest⟩ := clash
  exact ⟨q',b,List.mem_of_mem_take (by
    rw [List.take_take,min_eq_left hk.le]; exact mem : (q',b) ∈ (L.take r.cutoff).take k),rest⟩
theorem trial_Unambiguous.key (h : l.trial_Unambiguous pre root p)
    (shift : Nat) (hid : (Columns14.Trial.leaf l) p / 2^shift = i) (pos : 0 < i) (hi : i < 2*(Columns14.Trial.sites l))
    (q : ByteArray) (a : Digest) (link : JointBinding.Linked l root pre i a)
    (mem : (q ++ (Columns14.Trial.header l) i,a) ∈ pre)
    (len : q.size = (if i < (Columns14.Trial.sites l) then 64 else l.payloadSize)) :
    ∃ b, l.trial_firstKey pre i (trimMchg ((Columns14.Trial.width l) i) a) = some (q ++ (Columns14.Trial.header l) i,b) := by
  have hdr := (trial_index_keys l i hi q).1
  have size : (q ++ (Columns14.Trial.header l) i).size = (if i < (Columns14.Trial.sites l) then 69 else l.payloadSize + 5) := by
    rw [ByteArray.size_append,len,show ((Columns14.Trial.header l) i).size = 5 by simp [Columns14.Trial.header,ByteArray.size]]
    split <;> cases l <;> decide
  unfold trial_firstKey
  cases he : pre.find? _ with
  | none =>
    have bad := List.find?_eq_none.mp he _ mem
    simp [trial_keyMatch,size,hdr,lanes] at bad
  | some e =>
    obtain ⟨z,b⟩ := e
    have test := List.find?_some he
    simp only [trial_keyMatch,decide_eq_true_eq] at test
    have eq : z = q ++ (Columns14.Trial.header l) i := by
      by_contra ne
      exact h shift i hid pos q a link mem len
        ⟨z,b,List.mem_of_find?_eq_some he,ne,test.1.trans size.symm,
          test.2.1.trans hdr.symm,packBytes_digest_inj test.2.2⟩
    exact ⟨b,by rw [eq]⟩
end Packed674.Layer
end ScopePackedBinding
section ScopePackedBindingRow
namespace Packed674.Layer
open Lvm6.CompactB RecursionFast Lvm.X Lvm.Bip Multiproof.TruncatedMerkle Lvm6.Params17BS
set_option maxRecDepth 5000
set_option maxHeartbeats 450000
variable {l : Layer} {pre : Log} {root : Digest} {p i : Nat}
theorem trial_Unambiguous.walk (h : l.trial_Unambiguous pre root p)
    {a : Digest} (link : JointBinding.Linked l root pre i a)
    (shift : Nat) (hid : (Columns14.Trial.leaf l) p / 2^shift = i) (hi : i < 2*(Columns14.Trial.sites l)) :
    l.trial_prefixWalk pre p root shift i.log2 = some (trimMchg ((Columns14.Trial.width l) i) a) := by
  induction link generalizing shift with
  | top => rw [show (1:Nat).log2 = 0 by decide,trial_prefixWalk,show (Columns14.Trial.width l) 1 = 32 from rfl,trimMchg_32]
  | @left i a b d he par ih =>
    have pos := par.positive
    have dep : (2*i).log2 = i.log2+1 := child_log i 0 pos (by decide)
    have eq := parent_index (p := (Columns14.Trial.leaf l) p) (shift := shift) (i := i) (bit := 0) (by decide) hid
    have prev := ih (shift+1) eq (by omega)
    let x := trimMchg ((Columns14.Trial.width l) (2*i)) a
    let y := trimMchg ((Columns14.Trial.width l) (2*i)) b
    let q := ByteArray.mk x.toArray ++ ByteArray.mk y.toArray
    have len : q.size = (if i < (Columns14.Trial.sites l) then 64 else l.payloadSize) := by
      rw [ite_eq_left (by omega)]
      unfold q
      rw [ByteArray.size_append]
      change x.toArray.size + y.toArray.size = 64
      rw [x.size_toArray,y.size_toArray]
    obtain ⟨z,key⟩ := h.key _ eq pos (by omega) q d par he len
    have half := halves x y ((Columns14.Trial.header l) i) ((Columns14.Trial.leaf l) p / 2^shift % 2)
    have branch : (Columns14.Trial.leaf l) p / 2^shift % 2 = 0 := by omega
    simp only [ite_eq_left branch] at half
    rw [dep,trial_prefixWalk,prev]
    simp only [bind,Option.bind_some,eq,key,pure,ite_eq_left branch]
    exact congrArg some (packBytes_digest_inj half)
  | @right i a b d he par ih =>
    have pos := par.positive
    have dep : (2*i+1).log2 = i.log2+1 := child_log i 1 pos (by decide)
    have eq := parent_index (p := (Columns14.Trial.leaf l) p) (shift := shift) (i := i) (bit := 1) (by decide) hid
    have prev := ih (shift+1) eq (by omega)
    let x := trimMchg ((Columns14.Trial.width l) (2*i)) a
    let y := trimMchg ((Columns14.Trial.width l) (2*i)) b
    let q := ByteArray.mk x.toArray ++ ByteArray.mk y.toArray
    have len : q.size = (if i < (Columns14.Trial.sites l) then 64 else l.payloadSize) := by
      rw [ite_eq_left (by omega)]
      unfold q
      rw [ByteArray.size_append]
      change x.toArray.size + y.toArray.size = 64
      rw [x.size_toArray,y.size_toArray]
    obtain ⟨z,key⟩ := h.key _ eq pos (by omega) q d par he len
    have half := halves x y ((Columns14.Trial.header l) i) ((Columns14.Trial.leaf l) p / 2^shift % 2)
    have branch : ¬ (Columns14.Trial.leaf l) p / 2^shift % 2 = 0 := by omega
    simp only [ite_eq_right branch] at half
    rw [dep,trial_prefixWalk,prev,trial_sibling_width l pos]
    simp only [bind,Option.bind_some,eq,key,pure,ite_eq_right branch]
    exact congrArg some (packBytes_digest_inj half)
theorem trial_Unambiguous.row (h : l.trial_Unambiguous pre root p) {row : ByteArray}
    (op : l.trial_Opened root pre p row) : l.trial_prefixRow pre root p = some row := by
  obtain ⟨hp,sz,d,mem,link⟩ := op
  obtain ⟨lo,hi⟩ := l.trial_leaf_range p hp
  obtain ⟨z,key⟩ := h.key 0 (by simp) link.positive hi (l.payload row) d link mem (by rw [ite_eq_right (not_lt.mpr lo),l.payload_size sz.1])
  rw [trial_prefixRow,h.walk link 0 (by simp) hi]
  simp only [bind,Option.bind_some,key,pure]
  rw [ByteArray.extract_append_eq_left (l.payload_size sz.1).symm,sz.2]
end Packed674.Layer
end ScopePackedBindingRow
end
