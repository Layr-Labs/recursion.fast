import PrivateHits
import PrivateRoot
import PrivateLater
import PrivateRoute
section
namespace Packed674.JointBinding
open RecursionFast Lvm Lvm.FS Lvm.Bip Multiproof.TruncatedMerkle Machine Machine.Chain BEEP Layer Finset
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
variable {L pre tail t : Log} {q : ByteArray} {a root : Digest} {k : Fin 3} {i : Nat}
    {req : Request} {v : Proof} {initial : Digest × Array Packed674.Sample} {c w : Wire.Cursor}
    {j : Fin L.length}
theorem request_ne (l : Layer) (req : Request) (node : l.trial_NodeRequest i q) : q ≠ req.query := by
  have sm : req.query.size ≤ 40 := by
    rw [Request.query,ByteArray.size_append,
      show (digestBytes req.state).size = 32 from req.state.size_toArray,Request.nonce,ByteArray.size_extract]
    omega
  have len : IsMerkleSize q.size := by
    rcases node with ⟨x,y,rfl⟩|⟨row,len,rfl⟩
    · exact .inl (pair_length l i x y)
    · right
      rw [ByteArray.size_append,len,show (Columns14.Trial.header l i).size = 5 by simp [Columns14.Trial.header,ByteArray.size]]
      cases l <;> decide
  intro eq
  rw [eq] at len
  exact (Nat.not_lt_of_ge sm) len.gt_request
theorem later {d : Digest} (clean : ¬FullBad L) (hist : History L req.query t)
    (mem : (req.query,d) ∈ L) (other : (q,a) ∈ L) (ne : q ≠ req.query)
    (absent : (q,a) ∉ drawPrefix L req) :
    ∃ pre tail, L = (pre ++ [(q,a)]) ++ tail ∧ (req.query,d) ∈ pre ∧ History pre req.query t := by
  obtain ⟨xs,ys,e⟩ := List.append_of_mem mem
  rw [← List.singleton_append,← List.append_assoc] at e
  rw [drawPrefix_eq clean e] at absent
  rw [e] at other
  have inside : (q,a) ∈ ys := (List.mem_append.mp other).resolve_left fun h =>
    (List.mem_append.mp h).elim absent fun hh => ne (Prod.mk.inj (List.mem_singleton.mp hh)).1
  obtain ⟨us,vs,ey⟩ := List.append_of_mem inside
  let pre := (xs ++ [(req.query,d)]) ++ us
  have eq : L = (pre ++ [(q,a)]) ++ vs := by simp [e,ey,pre]
  have present : (req.query,d) ∈ pre := by simp [pre]
  refine ⟨pre,vs,eq,present,?_⟩
  obtain ⟨z,hz,hget⟩ := List.mem_iff_getElem.mp present
  have hl : z < L.length := by rw [eq]; simp; omega
  have val : L[z].1 = req.query := by simp [eq,List.getElem_append_left hz,hget]
  have early := hist.earlier clean z hl val pre.length hz.le
  rwa [eq,List.append_assoc,List.take_left] at early
end
end Packed674.JointBinding
namespace Packed674.JointLate
open RecursionFast Lvm.FS Finset Machine Machine.Chain
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000
variable {k : Fin 3} {L t : Log} {i : Nat} {target : Target} {value : Digest}
theorem mem_pool (clean : ¬FullBad L) (safe : ¬Bad L) (cap : L.length ≤ logCap)
    {g : ByteArray} {d : Digest} (hist : History L g t)
    (mem : (g,d) ∈ L) (pay : paid (tree k) d)
    (canonical : let root := privateChargedRoot k t
                 target (frozenPrefix L root) root i = some value) :
    value ∈ privatePool k target L i := by
  obtain ⟨j,hj,e⟩ := List.mem_iff_getElem.mp mem
  have hc : j ∈ charges (tree k) L := ordinary_mem cap hj (by rw [e]; exact pay)
  rw [privatePool,ite_eq_right safe]
  refine mem_biUnion.mpr ⟨j,hc,?_⟩
  have he : privateObligation k target L i j = some value := by
    rw [privateObligation,dite_eq_left hj]
    simp only [e,hist.canonical clean]
    exact canonical
  simp [he]
end
end Packed674.JointLate
namespace Packed674.JointBinding
open RecursionFast Lvm Lvm.FS Lvm.Bip Multiproof.TruncatedMerkle Machine Machine.Chain BEEP Layer Finset
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
variable {L pre tail t : Log} {q : ByteArray} {a root : Digest} {k : Fin 3} {i : Nat}
    {req : Request} {v : Proof} {initial : Digest × Array Packed674.Sample} {c w : Wire.Cursor}
    {j : Fin L.length}
open Packed674.Columns14
theorem charged (pos : 0 < i) (hi : i < 2*(Trial.sites (tree k)))
    (node : (tree k).trial_NodeRequest i q) (short : Trial.width (tree k) i < 31)
    (mem : trimMchg (Trial.width (tree k) i) a ∈
      Packed674.JointLate.privatePool k (canonical (tree k)) L i) : a ∈ privateCharge L q := by
  have add : 2^i.log2 + offset i = i :=
    Nat.add_sub_of_le ((Nat.log2_eq_iff (Nat.ne_of_gt pos)).mp rfl).1
  have idx : (tree k).idx = k.val := by fin_cases k <;> rfl
  have band := Packed674.JointLate.band_mem pos hi short
  unfold privateCharge
  rw [classify_request pos hi node,node_width,idx]
  simp only [dite_eq_left (show k.val < 3 ∧ Trial.width (tree k) i < 31 from ⟨k.isLt,short⟩),
    Fin.eta,add,ite_eq_left band,mem_satisfying]
  exact mem
def extra (k : Fin 3) (pre : Log) (_ : Digest) := exceptions (tree k) pre
end
end Packed674.JointBinding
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
open Packed674.Wire Recovery Adaptive PackedTable Table Polynomial
open Machine.Chain (through through_history four)
open Machine.Chain (Four replayFour summary blockLog_history replayFour_eq)
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Machine.Chain (drawPast nonce_cap history_tail drawPrefix drawPrefix_eq)
def drawSpan (k : Fin 3) : Nat := if k = 2 then 274 else JointDomain.drawAt k
structure DrawHistory (L : Log) (v : Proof) (k : Fin 3) (req : Request) (t : Log) : Prop where
  hist : History L req.query t
  len : t.length = JointDomain.drawAt k
  past : ∃ s, Trail L v (drawPast k t) (drawSpan k) s
  prev : ∀ pre, History pre req.query t → ∃ q, History pre q (drawPast k t)
variable {L t : Log} {v π : Proof} {k : Fin 3} {req : Request} {u : Assignment JointDomain.keys}
    {initial : Digest × Array Packed674.Sample} {c w : Packed674.Wire.Cursor} {j : Fin L.length}
theorem draw_late (k : Fin 3) : JointDomain.seedAt k + 30 ≤ drawSpan k ∧ JointDomain.blockAt k + 17 ≤ drawSpan k := by
  fin_cases k <;> decide
variable {L t : Log} {v π front : Proof} {k : Fin 3} {req : Request}
theorem early_draw_history (ne : k ≠ 2) (a : At L v (JointDomain.drawAt k) req.state)
    (ver : (piece v (span 1)).data.getD 7 0 = 3) : ∃ t, DrawHistory L v k req t := by
  obtain ⟨t,h,tr⟩ := a.trail_for (by fin_cases k <;> decide) ver req.nonce (nonce_cap req)
  refine ⟨t,h,tr.len,⟨req.state,?_⟩,?_⟩
  · rw [drawPast,drawSpan,ite_eq_right ne,ite_eq_right ne]; exact tr
  · intro pre prev
    rw [drawPast,ite_eq_right ne]
    exact ⟨_,prev⟩
def drawTerminal (t : Log) :=
  let q := (t.head?.getD default).1
  Reader.rawTail (q.extract 32 (32+1616))
theorem final_draw_history {token : ByteArray} {st : Reader.PartialOpening} {z : Packed674.Wire.State} {b : BEEP.Block} {c w i j : Cursor} {r : FE2} {eqn : Equation}
    (h : View π front v) (run : Trial.LastAt token L st i j c w r eqn b req z)
    (a : CursorAt L v π 257 13032 0 c)
    (ver : (piece v (span 1)).data.getD 7 0 = 3) :
    ∃ t, DrawHistory L v 2 req t ∧ drawTerminal t = z.2.2.2.2.2 := by
  obtain ⟨u,ss,high,raw,vv,fold,read,cur,logged,_,poly,_⟩ := run.fold
  obtain ⟨_,endFold⟩ := folds_trace h fold.run (by decide) (by decide) schedule_fit.last a
  have eq := (Trial.take_raw read).2.2.2
  have len := (Trial.taggedQuery_log logged).2.1
  rw [ByteArray.size_append,show (digestBytes u.st).size = 32 from u.st.size_toArray] at len
  have len : high.size = 1616 := by omega
  have pen : req.cursor.pending = high := by rw [cur]
  obtain ⟨rows,au⟩ := run.auth
  have atEnd : At L v 274 req.cursor.st := by rw [cur,eq]; exact endFold.state
  have size : (digestBytes req.cursor.st).size = 32 := req.cursor.st.size_toArray
  have cap : (digestBytes req.cursor.st ++ req.cursor.pending).size ≤ queryCap := by
    rw [ByteArray.size_append,size,pen,len]; decide
  obtain ⟨t,hist,tr⟩ := atEnd.trail_for (by decide) ver _ cap
  let pair := (digestBytes req.cursor.st ++ req.cursor.pending,req.state)
  have he : History L req.query (pair::t) := .next hist au.mem (nonce_cap req)
  refine ⟨pair::t,⟨he,?_,⟨req.cursor.st,tr⟩,?_⟩,?_⟩
  · rw [List.length_cons,tr.len]; rfl
  · intro pre prev
    exact history_tail prev (history_nonempty hist)
  · simp only [drawTerminal,pair,List.head?_cons,Option.getD_some,pen,poly,
      ByteArray.extract_append_right_exact _ _ _ _ size.le,size]
    have slice : high.extract 0 1616 = high := by rw [← len,ByteArray.extract_zero_size]
    exact congrArg (fun x => Array.ofFn fun i : Fin 101 => readE x (16*i.val)) slice
end
end Packed674.Columns14.SharedChain
end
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
open Multiproof.TruncatedMerkle JointBinding Finset
open Machine.Chain (drawPast drawPrefix drawPrefix_eq Extras)
open scoped NNReal
variable {L pre tail t : Log} {q : ByteArray} {a root : Digest} {k : Fin 3} {i : Nat}
    {req : Request} {v : Proof} {initial : Digest × Array Packed674.Sample} {c w : Wire.Cursor}
    {j : Fin L.length}
theorem frozen_draw (clean : ¬FullBad L) (dh : DrawHistory L v k req t)
    (seed : BEEP.TrialProof.Seeded L k initial c w) (atSeed : At L v (JointDomain.seedAt k+30) w.st)
    (entry : TrialRoot (tree k) L initial.1 j)
    (eq : L = pre ++ tail) (hist : History pre req.query t) :
    rootAt (drawPast k t) k = initial.1 ∧ frozenPrefix pre initial.1 = L.take (j.val+1) := by
  obtain ⟨s,tr⟩ := dh.past
  obtain ⟨z,hz⟩ := dh.prev pre hist
  have hr := tr.rootAt clean (draw_late k).1 seed atSeed eq hz
  have hf := tr.frozen clean (draw_late k).1 seed atSeed eq hz entry
  rw [hr] at hf
  exact ⟨hr,hf⟩
attribute [local irreducible] JointBinding.canonical JointBinding.privateCharge JointLate.privatePool JointLate.Bad
theorem admit_late (clean : ¬FullBad L) (safe : ¬Packed674.JointLate.Bad L)
    (cap : L.length ≤ logCap) (dh : DrawHistory L v k req t)
    (seed : BEEP.TrialProof.Seeded L k initial c w) (atSeed : At L v (JointDomain.seedAt k+30) w.st)
    (entry : TrialRoot (tree k) L initial.1 j)
    {d : Digest} (draw : (req.query,d) ∈ L) (pay : Packed674.JointLate.paid (tree k) d)
    (pos : 0 < i) (hi : i < 2*(Trial.sites (tree k)))
    (node : (tree k).trial_NodeRequest i q) (mem : (q,a) ∈ L) (absent : (q,a) ∉ drawPrefix L req)
    (short : Trial.width (tree k) i < 31)
    (key : canonical (tree k) (L.take (j.val+1)) initial.1 i =
      some (trimMchg (Trial.width (tree k) i) a)) : privateRetro L := by
  obtain ⟨pre,tail,eq,early,hist⟩ := later clean dh.hist draw mem (request_ne _ _ node) absent
  refine privateRetro_of_charge eq (List.ne_nil_of_mem early) (charged pos hi node short ?_)
  rw [List.append_assoc] at eq
  have ok : ¬FullBad pre := not_fullBad_of_append (eq ▸ clean)
  have ss : ¬Packed674.JointLate.Bad pre := fun bad => safe (eq.symm ▸ Packed674.JointLate.bad_mono bad)
  have size : pre.length ≤ logCap := by rw [eq,List.length_append] at cap; omega
  obtain ⟨hr,hf⟩ := frozen_draw clean dh seed atSeed entry eq hist
  apply Packed674.JointLate.mem_pool ok ss size hist early pay
  have root : Packed674.JointLate.privateChargedRoot k t = rootAt (drawPast k t) k := by
    unfold Packed674.JointLate.privateChargedRoot
    rfl
  dsimp only
  rwa [root,hr,hf]
theorem paid14 {ps : List Nat} {last : Digest}
    (draw : (Trial.trialDraw (tree k) req.state req.nonce).runLog L = some (some (ps,last))) :
    ∃ d, (req.query,d) ∈ L ∧ Packed674.JointLate.paid (tree k) d := by
  unfold Trial.trialDraw at draw
  split at draw
  · obtain ⟨d,mem,h⟩ := Layer.query_inv draw
    dsimp only at h
    split at h
    next pay => exact ⟨d,mem,pay⟩
    next => cases h
  · cases draw
structure Bound (L : Log) (k : Fin 3) (root : Digest) (req : Request) (pre : Log)
    (extraSet : Extras) : Prop where
  small : (extraSet k (drawPrefix L req) root).card ≤ JointBinding.truncHitWeight (tree k).idx (drawPrefix L req)
  paths : ∀ {last : Digest} {ps : List Nat},
    Packed674.Wire.Anchored L req.state →
    (Trial.trialDraw (tree k) req.state req.nonce).runLog L = some (some (ps,last)) →
    ps.length = Trial.queries (tree k) → ∀ j : JointDomain.Position k, j.val ∈ ps → j.val ∉ extraSet k (drawPrefix L req) root →
    ∀ row, (tree k).trial_Opened root L j.val row →
    (tree k).trial_Opened root pre j.val row ∧ (tree k).trial_Unambiguous pre root j.val
theorem prefix_cut (clean : ¬FullBad L) (dh : DrawHistory L v k req t)
    (seed : BEEP.TrialProof.Seeded L k initial c w) (atSeed : At L v (JointDomain.seedAt k+30) w.st)
    (entry : TrialRoot (tree k) L initial.1 j)
    {d : Digest} (draw : (req.query,d) ∈ L) :
    j.val+1 ≤ (drawPrefix L req).length := by
  obtain ⟨xs,ys,e⟩ := List.append_of_mem draw
  rw [← List.singleton_append,← List.append_assoc] at e
  rw [drawPrefix_eq clean e]
  have hist := dh.hist.prefix clean e
  rw [List.append_assoc] at e
  obtain ⟨_,eq⟩ := frozen_draw clean dh seed atSeed entry e hist
  have h := congrArg List.length eq
  rw [frozenPrefix,List.length_take,List.length_take] at h
  omega
theorem bind_tree (clean : ¬FullBad L) (safe : ¬Packed674.JointLate.Bad L)
    (cap : L.length ≤ logCap) (dh : DrawHistory L v k req t)
    (seed : BEEP.TrialProof.Seeded L k initial c w) (atSeed : At L v (JointDomain.seedAt k+30) w.st)
    (entry : TrialRoot (tree k) L initial.1 j)
    (top : ¬ragBadTop28 L) (no : ¬privateRetro L) :
    Bound L k initial.1 req (L.take (j.val+1)) JointBinding.extra := by
  have sub : List.IsPrefix (drawPrefix L req) L := List.takeWhile_prefix _
  constructor
  · apply exceptions_le_truncHitWeight
    obtain ⟨ys,he⟩ := sub
    exact ragNot_badTop28_of_append (he.symm ▸ top)
  · intro last ps _ run _ p _ miss row op
    obtain ⟨d,draw,pay⟩ := paid14 run
    have le := prefix_cut clean dh seed atSeed entry draw
    have hp : p.val < (Trial.sites (tree k)) := op.1
    refine ⟨op.freeze entry.early ?_,unique_cut le sub clean hp miss initial.1⟩
    intro s i eq pos late
    obtain ⟨q,a,node,mem,absent,short,key⟩ := late_request le sub clean top hp miss eq pos late
    have hi : i < 2*(Trial.sites (tree k)) := by
      rw [← eq]
      exact lt_of_le_of_lt (Nat.div_le_self _ _) ((tree k).trial_leaf_range p.val hp).2
    exact no (admit_late clean safe cap dh seed atSeed entry draw pay pos hi node mem absent short key)
end
end Packed674.Columns14.SharedChain
end
end
section
section
namespace Packed674.Columns14.JointDomain
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm6 Lvm6.Balanced
open Machine Layer PackedTable Table Adaptive.DensePruning LeanVM.Parameters Polynomial
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
attribute [local irreducible] keys Table.complete issue
variable {L : Log} {k : Fin 3} {v : Wire.State} {b : BEEP.Block} {W : BEEP.Weight}
  {P : E2[X]} {u : Assignment keys} {r : Route} {j : Fin L.length}
theorem Good.repeats {u : Assignment keys} (good : Good u) (k : Fin 3) :
    ¬ Repeats 16 (coordinates u k) := by
  obtain ⟨a,b,c⟩ := few good
  fin_cases k
  · exact a
  · exact b
  · exact c
structure Posted (r : Route) (u : Assignment keys) (L : Log) (j : Fin L.length)
    (k : Fin 3) (v : Wire.State) (b : BEEP.Block) (W : BEEP.Weight) : Prop where
  root : TrialRoot (tree k) L v.1.1 j
  seeded : ∃ c : Packed674.Wire.Cursor, ∃ t,
    c.k + 40 ≤ c.pi.size ∧ ¬ IsMerkleSize b.seed.query.size ∧
    b.seed.query = Wire.seedQuery c ∧ Wire.seedRoot c = v.1.1 ∧
    History L b.seed.query t ∧ t.length = seedAt k
  rounds : ∃ c d : Packed674.Wire.Cursor, ∃ ss t,
    c.pending = .empty ∧ b.Layout L c d ss ∧ History L b.first.segment.query t ∧
    t.length = blockAt k ∧ ∀ i, ∀ hr : ¬ Repeats 16 (coordinates u k),
      Seed.Reads (coordinates u k) (r.feed u i k) b.first.segment.query t
        (Seed.initialLayer k (coordinates u k) (Seed.rowsBefore L k (j.val+1) v.1.1)
          W v.2.1.toE2 b.first.data.cs (Seed.chartAt u k i hr)) b.first.data.cs L
theorem Posted.assigned (h : Posted r u L j k v b W) (clean : ¬FullBad L)
    (good : Good u) (R : ↥(Charts.choices (coordinates u k))) :
    let hr := good.repeats k
    let i := (Seed.mask_slot k hr).some R
    let data := Seed.rowsBefore L k (j.val+1) v.1.1
    Seed.JointAssigned (coordinates u k) data L (plans r.events u i)
      (Seed.initialLayer k (coordinates u k) data W v.2.1.toE2 b.first.data.cs R.val) b := by
  let hr := good.repeats k
  let i := (Seed.mask_slot k hr).some R
  let g := issue r.events u i
  obtain ⟨c,t,size,sep,query,root,hist,len⟩ := h.seeded
  have entry := h.root
  rw [← root] at entry
  have seed := Seed.planned_joint_seed u clean size sep query hist entry rfl
    ⟨u,good,rfl⟩ hr R g (fun pre => r.seed u i k pre _ _ len)
  rw [root] at seed
  obtain ⟨a,d,ss,t',empty,layout,walk,count,ready⟩ := h.rounds
  have post := r.posts u i k
  rw [← count] at post
  have reads := ready i hr
  simp only [i,Seed.chartAt_slot] at reads
  exact ⟨seed,Seed.rounds_assigned _ clean empty layout walk post reads⟩
theorem Posted.recover (h : Posted r (Table.complete L u) L j k v b W)
    (sel : Selected r.events L u) (clean : ¬FullBad L)
    (eq : Seed.Equations L k v b W P) (deg : P.natDegree ≤ Seed.degree k)
    (large : Seed.threshold k + 21 ≤
      (trial_sites k (L.take (j.val+1)) v.1.1 (coordinates (Table.complete L u) k) b.challenges P).card)
    (visible : HiddenOK k (L.take (j.val+1)) L v.1.1 (Table.complete L u) b P) :
    let x := coordinates (Table.complete L u) k
    let T := Seed.select x (Seed.rowsBefore L k (j.val+1) v.1.1) b.first.data.cs
    W T = v.2.1.toE2 ∧ Input.TrialMatches k L (L.take (j.val+1)) v.1.1 b.challenges P T x := by
  let a := Table.complete L u
  let hr := sel.2.repeats k
  let ix (R : Finset (Position k)) : Fin (maskLimit a) :=
    if e : R ∈ Charts.choices (coordinates a k) then (Seed.mask_slot k hr).some ⟨R,e⟩ else primary a
  refine Seed.recover_rows eq deg clean (fun j z h => (logged_coordinate (tree k) k (by fin_cases k <;> decide) L u j z h).symm) hr large visible
    (fun R => plans r.events a (ix R)) (fun R _ => sel.1 _) ?_
  intro R mem
  rw [show ix R = (Seed.mask_slot k hr).some ⟨R,mem⟩ by unfold ix; exact dite_eq_left mem]
  exact h.assigned clean sel.2 ⟨R,mem⟩
end
end Packed674.Columns14.JointDomain
end
section
namespace Packed674.Columns14.SharedChain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open PackedTable Table
open Machine BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Layer
open Machine.Chain (piece queryAt queryAt_mem samplesAt drawsAt seedBuffer)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
variable {L : Log} {v : Proof} {k : Fin 3} {j : Fin L.length}
theorem post_layer {seedCur endSeed cur last : Packed674.Wire.Cursor} {b : BEEP.Block}
    {st : Packed674.Wire.State} {u : Assignment JointDomain.keys} {r : JointDomain.Route}
    (clean : ¬FullBad L) (ver : (piece v (span 1)).data.getD 7 0 = 3)
    (hv : 15592 ≤ v.size) (seed : BEEP.TrialProof.Seeded L k (st.1.1,st.1.2) seedCur endSeed)
    (pin : b.seed.query = Packed674.Wire.seedQuery seedCur)
    (seedAt : At L v (JointDomain.seedAt k+30) endSeed.st)
    (foldAt : At L v (JointDomain.blockAt k) cur.st) (empty : cur.pending = .empty)
    {ss : Array Packed674.Sample} {y : FE2} (fold : BEEP.TrialProof.Folded L k st cur last b ss y)
    (entry : TrialRoot (tree k) L st.1.1 j)
    (f : Log → Weight × E2) (W : Weight)
    (feed : ∀ i, r.feed u i k = JointDomain.Replay.seedFeed (JointDomain.coordinates u k) (JointDomain.seedAt k) (JointDomain.Replay.layerBase i k f))
    (readSamples : ∀ t, Trail L v t (JointDomain.blockAt k) cur.st →
      samplesAt t (JointDomain.seedAt k) = st.1.2)
    (value : ∀ t, Trail L v t (JointDomain.blockAt k) cur.st → History L b.first.segment.query t →
      f t = (W,st.2.1.toE2)) : JointDomain.Posted r u L j k st b W := by
  have layout := fold.layout
  obtain ⟨seg,_,query,_,fin,_⟩ := BEEP.TrialProof.seed_capture seed.source.1 seed.source.2
  have a : At L v (JointDomain.seedAt k+1) (seg.draw 0) := at_draw clean fin seedAt 0
  obtain ⟨z,prev,mem⟩ := a.prev
  rw [BEEP.Finish] at fin
  have nd : (L.map Prod.snd).Nodup := of_not_not fun bad => clean (.inr (.inl bad))
  have same := congrArg Prod.fst (List.inj_on_of_nodup_map nd mem fin.1 rfl)
  change target v (JointDomain.seedAt k) z = seg.query at same
  obtain ⟨t,hist,tr⟩ := At.trail (p := JointDomain.seedAt k) (s := z) (L := L) (v := v)
    ⟨a.unique,by fin_cases k <;> decide,prev⟩ ver
  rw [same,query,← pin] at hist
  have high : JointDomain.seedAt k+30 < JointDomain.blockAt k := by fin_cases k <;> decide
  refine ⟨entry,⟨seedCur,t,(BEEP.TrialProof.seed_logged seed.source.1).1,?_,pin,
    (BEEP.TrialProof.seed_root seed.source.1).symm,hist,tr.len⟩,?_⟩
  · rw [pin,← query,← same]
    exact target_separate hv (by fin_cases k <;> decide) _
  obtain ⟨w,walk,trail⟩ := foldAt.fold_history ver empty layout
  refine ⟨cur,last,st.1.2,w,empty,layout,walk,trail.len,?_⟩
  intro i hr pre tail eq prior
  rw [feed]
  simp only [JointDomain.Replay.seedFeed,JointDomain.Replay.layerBase,dite_eq_left hr,show JointDomain.Replay.dataAt pre w k = dataAt pre w k from rfl,trail.dataAt clean high.le seed seedAt eq prior entry rfl,
    value w trail walk,readSamples w trail,fold.input]
end
end Packed674.Columns14.SharedChain
end
end
