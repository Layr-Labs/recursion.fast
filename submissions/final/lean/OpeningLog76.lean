import Opening76
import PackedNodeReplay
import Capture76
import ColumnProjection
section
namespace Trial.Entry.Opening
open RecursionFast Lvm Packed674 Packed674.Wire Packed674.Columns14
open Packed674.Columns14.Reader (tailPoly)
open Packed674.BEEP.Grid (atoms)
open Packed674.Columns14.Internal (schedule logicalSize)
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 20000
theorem schedule_ok :
    schedule.all Packed674.Front.simple = true ∧
    ((schedule.flatMap atoms).filter (· == 0)).length = 120 ∧
    (schedule.flatMap atoms).sum + 120 = logicalSize := by decide +kernel
theorem accepted {capture : Capture} {vk c : Digest} {pi : Proof} {L : Log}
    (ok : (terminal true (reader capture) vk c pi).runLog L = some true) :
    let w := pi.extract 0 (pi.size-59)
    ∃ o p s f t target check, Transport.decode w = some o ∧
      Initial.recover c pi L = some (p,s) ∧ p.left.size = 7 ∧ p.right.size = 4 ∧
      Transcript.front vk c w = some f ∧
      Packed674.BEEP.Grid.Trace L f (Transcript.start s) t (schedule.flatMap atoms) ∧
      t.off = logicalSize ∧ t.buf.isEmpty = true ∧
      Packed674.Layer.little (digestBytes t.st) 16 8 < 1350901668993603 ∧
      capture vk c p.left p.right f t = some (target,check) ∧
      (run o s t.st target check).runLog L = some true := by
  obtain ⟨o,p,s,f,ho,hp,ha,hb,hf,h⟩ := Transport.decoded ok
  obtain ⟨t,ht,tr⟩ := Packed674.BEEP.Grid.walk_runs (L := L) (raw := f)
    schedule schedule_ok.1 _ _ h
  unfold Transcript.finish at ht
  split at ht
  · rename_i good
    unfold after at ht
    split at ht
    · simp [OProg.runLog] at ht
    · rename_i target check hc
      exact ⟨o,p,s,f,t,target,check,ho,hp,ha,hb,hf,tr,good.1,good.2.1,good.2.2,hc,ht⟩
  · simp [OProg.runLog] at ht
theorem rows_ok {v : Pending} {c : Cursor} {d : Digest} {check : Equation → Bool} {L : Log}
    (ok : (rows v c d check).runLog L = some true) :
    ∃ result stop, ((trialRows .last v.root v.cs (tailPoly v.high)).run.run
      {c with st := d, pending := .empty}).runLog L = some (some result,stop) ∧
      stop.k = Transport.paths ∧ stop.path = stop.pi.size ∧ check v.eq = true := by
  rw [rows,Lvm6.CompactB.OProg.runLog_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨a,stop⟩,h,g⟩ := ok
  cases a with
  | none => simp [OProg.runLog] at g
  | some a =>
    simp [OProg.runLog] at g
    exact ⟨a,stop,h,g.1.1,g.1.2,g.2⟩
theorem committed {o : Transport.Opening} {s : Initial.Data} {st : Digest} {target : FE2}
    {check : Equation → Bool} {L : Log}
    (ok : (run o s st target check).runLog L = some true) :
    ∃ v c d, ((prepare target (s.cap,s.samples)).run.run (initialCursor o st)).runLog L =
        some (some v,c) ∧
      v.high.size = 1616 ∧ v.samples.size = 9 ∧ highBlock v.high 1552 = true ∧
      (∀ a ∈ v.samples, terminalCheck a (tailPoly v.high) = true) ∧
      (digestBytes c.st ++ v.high,d) ∈ L ∧ digestBytes d = o.tag ∧
      (rows v c d check).runLog L = some true ∧ check v.eq = true := by
  rw [run,Lvm6.CompactB.OProg.runLog_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨a,c⟩,h,g⟩ := ok
  cases a with
  | none => simp [OProg.runLog] at g
  | some v =>
    change (commit o.tag v c check).runLog L = some true at g
    unfold commit at g
    split at g
    · rename_i hv
      rw [Lvm6.CompactB.OProg.runLog_bind,Option.bind_eq_some_iff] at g
      obtain ⟨tag,hq,hr⟩ := g
      cases tag with
      | none => simp [OProg.runLog] at hr
      | some d =>
        obtain ⟨mem,_,same⟩ := Packed674.Columns14.Trial.taggedQuery_log hq
        change (rows v c d check).runLog L = some true at hr
        obtain ⟨_,_,_,_,_,hc⟩ := rows_ok hr
        simp only [valid,Bool.and_eq_true,beq_iff_eq] at hv
        refine ⟨v,c,d,h,hv.1.1.1,hv.1.1.2,hv.1.2,?_,mem,same,hr,hc⟩
        intro a ha
        obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp ha
        exact Array.all_eq_true.mp hv.2 i hi
    · simp [OProg.runLog] at g
def missing (tag : Digest) (L : Log) : Option ByteArray := do
  let q ← Recover9.locate tag L
  return q.extract 1056 1200
theorem missing_eq {d st : Digest} {high : ByteArray} {L : Log}
    (mem : (digestBytes st ++ high,d) ∈ L) (size : high.size = 1616)
    (unique : ∀ a, (a,d) ∈ L → a = digestBytes st ++ high) :
    missing d L = some ((digestBytes st ++ high).extract 1056 1200) := by
  have len : (digestBytes st ++ high).size = 32 + 101*16 := by
    rw [ByteArray.size_append,show (digestBytes st).size = 32 from st.size_toArray,size]
  simp [missing,Recover9.locate_eq mem len unique]
def patch (data block : ByteArray) :=
  data.extract 0 Transport.tagAt ++ block ++ data.extract (Transport.tagAt+144) data.size
def recoverBody (stmt : Digest) (pi : Proof) (L : Log) :
    Option (PrefixData × Initial.Data × ByteArray) := do
  let (p,s) ← Initial.recover stmt pi L
  let o ← Transport.decode (pi.extract 0 (pi.size-59))
  if h : o.tag.data.size = 32 then
    let block ← missing ⟨o.tag.data,h⟩ L
    return (p,s,patch o.data block)
  else none
theorem recovered_or_collision {capture : Capture} {vk stmt : Digest} {pi : Proof} {L : Log}
    (ok : (terminal true (reader capture) vk stmt pi).runLog L = some true) :
    ∃ o p s, ∃ v : Pending, ∃ st d, Transport.decode (pi.extract 0 (pi.size-59)) = some o ∧
      Initial.recover stmt pi L = some (p,s) ∧ v.high.size = 1616 ∧
      v.samples.size = 9 ∧ (∀ a ∈ v.samples, terminalCheck a (tailPoly v.high) = true) ∧
      (digestBytes st ++ v.high,d) ∈ L ∧ digestBytes d = o.tag ∧
      (recoverBody stmt pi L = some (p,s,patch o.data (v.high.extract 1024 1168)) ∨
       ∃ q, (q,d) ∈ L ∧ q ≠ digestBytes st ++ v.high) := by
  obtain ⟨o,p,s,_,_,_,_,ho,hp,_,_,_,_,_,_,_,_,hr⟩ := accepted ok
  obtain ⟨v,c,d,_,hs,hn,_,tests,mem,same,_,_⟩ := committed hr
  refine ⟨o,p,s,v,c.st,d,ho,hp,hs,hn,tests,mem,same,?_⟩
  by_cases unique : ∀ q, (q,d) ∈ L → q = digestBytes c.st ++ v.high
  · left
    have hm := missing_eq mem hs unique
    have slice : (digestBytes c.st ++ v.high).extract 1056 1200 = v.high.extract 1024 1168 :=
      ByteArray.extract_append_size_add' (i := 1024) (j := 1168) (k := 32)
        (show 32 = (digestBytes c.st).size from c.st.size_toArray.symm)
    rw [slice] at hm
    have sz : o.tag.data.size = 32 := by rw [← same]; exact d.size_toArray
    have tag : (⟨o.tag.data,sz⟩ : Digest) = d := by
      have e := congrArg ByteArray.data same
      exact Vector.toArray_inj.mp e.symm
    simp [recoverBody,hp,ho,tag,hm]
    exact sz
  · right
    push Not at unique
    exact unique
end Trial.Entry.Opening
end
section
namespace Trial.Entry.Capture
open RecursionFast Lvm Packed674
open Lvm6.V (NS)
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 15000
def shape (r : Result) : Prop :=
  r.core.sp.1.point.length = 15 ∧ r.core.sp.2.point.length = 15 ∧
  r.core.wire.ry.length = 21 ∧ r.link.point.length = 44
theorem build_ok {m : Matrix} {proj : Project} {vk stmt : Digest}
    {a b : Array Nat} {f : ByteArray} {t : NS} {y : FE2} {test : Equation → Bool}
    (h : build m proj vk stmt a b f t = some (y,test)) :
    ∃ r, shared (m a b) f t.acc.reverse = some (r,[]) ∧
      shape r ∧ y = target stmt f r ∧
      ∀ e, test e = true ↔ e.alphas.size = 12 ∧ e.poly.size = 128 ∧ proj r e = e.required := by
  cases hs : shared (m a b) f t.acc.reverse with
  | none => simp [build,hs] at h
  | some value =>
    obtain ⟨r,events⟩ := value
    cases events with
    | cons => simp [build,hs] at h
    | nil =>
      by_cases good : shape r
      · have step := good
        unfold shape at step
        simp [build,hs,step] at h
        obtain ⟨rfl,rfl⟩ := h
        refine ⟨r,rfl,good,rfl,?_⟩
        intro e
        simp [and_assoc]
      · unfold shape at good
        simp [build,hs,guard,good] at h
theorem accepted {m : Matrix} {proj : Project} {vk stmt : Digest}
    {pi : Proof} {L : Log}
    (ok : (terminal true (Opening.reader (build m proj)) vk stmt pi).runLog L = some true) :
    ∃ o p s f t r v d tag, Transport.decode (pi.extract 0 (pi.size-59)) = some o ∧
      Initial.recover stmt pi L = some (p,s) ∧
      Transcript.front vk stmt (pi.extract 0 (pi.size-59)) = some f ∧
      BEEP.Grid.Trace L f (Transcript.start s) t
        (Columns14.Internal.schedule.flatMap BEEP.Grid.atoms) ∧
      shared (m p.left p.right) f t.acc.reverse = some (r,[]) ∧ shape r ∧
      ((Opening.prepare (target stmt f r) (s.cap,s.samples)).run.run
        (Opening.initialCursor o t.st)).runLog L =
        some (some v,d) ∧
      v.high.size = 1616 ∧ v.samples.size = 9 ∧ highBlock v.high 1552 = true ∧
      (∀ a ∈ v.samples, terminalCheck a (Columns14.Reader.tailPoly v.high) = true) ∧
      (digestBytes d.st ++ v.high,tag) ∈ L ∧ digestBytes tag = o.tag ∧
      (Opening.rows v d tag (fun e => e.alphas.size == 12 && e.poly.size == 128 &&
        proj r e == e.required)).runLog L = some true ∧
      v.eq.alphas.size = 12 ∧ v.eq.poly.size = 128 ∧ proj r v.eq = v.eq.required := by
  obtain ⟨o,p,s,f,t,y,test,ho,hp,_,_,hf,tr,_,_,_,hc,h⟩ := Opening.accepted ok
  obtain ⟨r,hr,good,hy,check⟩ := build_ok hc
  subst y
  obtain ⟨v,d,tag,hs,len,n,high,tests,mem,same,rows,he⟩ := Opening.committed h
  have eq : test = fun e => e.alphas.size == 12 && e.poly.size == 128 && proj r e == e.required := by
    funext e
    apply Bool.eq_iff_iff.mpr
    simpa [and_assoc] using check e
  rw [eq] at rows
  exact ⟨o,p,s,f,t,r,v,d,tag,ho,hp,hf,tr,hr,good,hs,len,n,high,tests,mem,same,rows,(check v.eq).mp he⟩
end Trial.Entry.Capture
end
section
section
namespace Trial.Entry.Bridge
set_option autoImplicit false
set_option maxHeartbeats 1300000
def live := 294842
def height := 24832
def capacity := 16 * height
def physical (j : Nat) : Nat :=
  if j < 192000 then j
  else if j < 269301 then 24 * 8192 + (j-192000)
  else if j < 286921 then 29 * 16384 + (j-269301)
  else if j < 290746 then
    992 * 512 + 30 + 256 * ((j-286921)/225) + (j-286921)%225
  else 127 * 4096 + (j-290746)
def rank (x : Nat) : Option Nat :=
  if x < 192000 then some x
  else if 196608 ≤ x ∧ x < 273909 then some (192000 + (x-196608))
  else if 475136 ≤ x ∧ x < 492756 then some (269301 + (x-475136))
  else if 507934 ≤ x ∧ x < 512286 ∧ (x-507934)%256 < 225 then
    some (286921 + 225*((x-507934)/256) + (x-507934)%256)
  else if 520192 ≤ x ∧ x < 524288 then some (290746 + (x-520192))
  else none
def slot (j : Nat) := 16 * (j%height) + j/height
def index (i : Nat) := i%16 * height + i/16
def route (x : Nat) := (rank x).map slot
def read (i : Nat) :=
  if i < capacity ∧ i%16 < 12 ∧ index i < live then some (physical (index i)) else none
theorem rank_physical {j : Nat} (h : j < live) :
    rank (physical j) = some j ∧ physical j < 2^19 := by
  unfold live at h
  unfold physical
  split_ifs <;> unfold rank <;> split_ifs <;> (try simp only [Option.some.injEq, true_and]) <;> omega
theorem physical_rank {x j : Nat} (h : rank x = some j) :
    j < live ∧ physical j = x := by
  unfold rank at h
  unfold live physical
  split_ifs at h <;> simp only [Option.some.injEq] at h <;>
    split_ifs <;> omega
theorem slot_ok {j : Nat} (h : j < live) :
    slot j < capacity ∧ slot j % 16 < 12 ∧ index (slot j) = j := by
  unfold live at h
  unfold index slot capacity height
  have hm : (16 * (j % 24832) + j / 24832) % 16 = j / 24832 := by
    rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  rw [hm]
  omega
theorem slot_index {i : Nat} (h : i < capacity) : slot (index i) = i := by
  unfold capacity height at h
  unfold slot index height
  omega
theorem route_iff (x i : Nat) : route x = some i ↔ read i = some x := by
  unfold route read
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨j,h,rfl⟩
    obtain ⟨hj,hx⟩ := physical_rank h
    obtain ⟨a,b,c⟩ := slot_ok hj
    simp [a,b,c,hj,hx]
  · split
    · rename_i h
      intro hx
      cases hx
      exact ⟨index i,(rank_physical h.2.2).1,slot_index h.1⟩
    · simp
theorem supported {x i : Nat} (h : route x = some i) :
    x < 2^19 ∧ i < capacity ∧ i%16 < 12 ∧ i/4096 < 97 := by
  rw [route_iff,read] at h
  split at h
  · rename_i hi
    cases h
    exact ⟨(rank_physical hi.2.2).2,hi.1,hi.2.1,by
      have := hi.1
      unfold capacity height at this
      omega⟩
  · contradiction
end Trial.Entry.Bridge
end
section
namespace Trial.Entry.Bridge
open Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm6.Balanced
open LeanVM.Parameters Lvm6.Subfield32.Fast Finset Packed674 Packed674.BEEP
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
abbrev Term := Nat × FE2
def coefficient (eq : Equation) (t : Term) : FE2 :=
  match route (t.1/4) with
  | none => 0
  | some i =>
    let d := eqAtFB [dualCoordinates.1,dualCoordinates.2.1] (t.1%4)
    sumFour (fun k => twist ((4-k)%4) t.2) eq.lambda dualCoordinates.2.2 * d *
      (eqAtFB eq.alphas.toList i * eq.poly.getD (i/4096) 0)
def project (eq : Equation) (ts : List Term) : FE2 :=
  ts.foldl (fun s t => s + coefficient eq t) 0
noncomputable section
def weight (ts : List Term) (i : Nat) (u : Fin 4) : E2 :=
  (ts.map fun t => if read i = some (t.1/4) ∧ u.val = t.1%4 then t.2.toE2 else 0).sum
def dense (eq : Equation) (ts : List Term) : E2 :=
  ∑ i ∈ range capacity, (∑ k : Fin 4, eq.lambda.toE2 ^ k.val *
    ∑ u : Fin 4, (twists k).symm (weight ts i u) * dual u) *
    (kernel eq.alphas.toList i * (eq.poly.getD (i/4096) 0).toE2)
theorem coefficient_eq (eq : Equation) (t : Term) :
    (coefficient eq t).toE2 = dense eq [t] := by
  let limb : Fin 4 := ⟨t.1%4,by omega⟩
  have hw (i : Nat) (u : Fin 4) : weight [t] i u =
      if route (t.1/4) = some i ∧ u = limb then t.2.toE2 else 0 := by
    simp [weight,route_iff,Fin.ext_iff,limb]
  unfold dense coefficient
  cases h : route (t.1/4) with
  | none => simp [hw,h]
  | some j =>
    rw [sum_eq_single j]
    · have inner (k : Fin 4) :
          (∑ u : Fin 4, (twists k).symm (weight [t] j u) * dual u) =
            (twists k).symm t.2.toE2 * dual limb := by
        rw [sum_eq_single limb]
        · simp [hw,h]
        · intro u _ ne; simp [hw,h,ne]
        · simp
      simp only [inner,FE2.fe2_mul_eq,sumFour_eq,eqAtFB_eq,toE2_eqAtF,
        ← Columns14.kernel_eq,twist_inverse]
      rw [← dual_spec limb,Finset.sum_mul]
      refine congrArg (fun x : E2 => x * (kernel eq.alphas.toList j * (eq.poly.getD (j/4096) 0).toE2)) ?_
      refine sum_congr rfl fun k _ => ?_
      rw [show limb.val = t.1%4 by rfl]
      ac_rfl
    · intro i _ ne
      simp [hw,h,Ne.symm ne]
    · intro hn
      exact False.elim (hn (mem_range.mpr (supported h).2.1))
theorem dense_cons (eq : Equation) (t : Term) (ts : List Term) :
    dense eq (t::ts) = dense eq [t] + dense eq ts := by
  have add (i : Nat) (u : Fin 4) :
      weight (t::ts) i u = weight [t] i u + weight ts i u := by simp [weight]
  simp only [dense,add,map_add,add_mul,mul_add,sum_add_distrib]
theorem project_eq (eq : Equation) (ts : List Term) :
    (project eq ts).toE2 = dense eq ts := by
  have go (xs : List Term) (s : FE2) :
      (xs.foldl (fun a t => a + coefficient eq t) s).toE2 = s.toE2 + dense eq xs := by
    induction xs generalizing s with
    | nil => simp [dense,weight]
    | cons t xs ih =>
      rw [List.foldl_cons,ih,FE2.toE2_add,coefficient_eq,dense_cons eq t xs,add_assoc]
  simpa [project] using go ts 0
end
end Trial.Entry.Bridge
end
section
namespace Trial.Entry.Capture
open RecursionFast Lvm Lvm.T Lvm6 Lvm6.V Lvm6.CompactB Lvm6.Balanced
open Packed674 Packed674.Columns14.Internal Packed674.Unified.Terminal
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 20000
def base76 := 152555
def moved76 (a : Nat) := 393216 + base76 + (a - accStart)
def emitWord (out : Array Bridge.Term) (addr : Nat) (w : FE2) :=
  (out.push (2*addr,w)).push (2*addr+1,w * FE2.ofK FK.x)
def emitPair (out : Array Bridge.Term) (addr : Nat) (w : FE2) :=
  emitWord (emitWord out addr w) (addr+1) (w*yUnit)
def linkTerms (l : Link) (rho : FE2) : Array Bridge.Term := Id.run do
  let mut terms := #[]
  let mut delta : FE2 := 1
  let mut scale := rho
  for b in blocks do
    scale := scale*rho
    let mut coeff : Array FE2 := #[1]
    for j in [b.offset:b.offset+b.width] do
      let u := l.point.getD j 0
      let w := if j < 15 then some (l.weights.getD j 0)
               else if 23 ≤ j ∧ j < 38 then some (l.weights.getD (j-8) 0) else none
      let c := (1+u)*w.getD 1
      let d := match w with | some t => t+u | none => (1:FE2)
      delta := delta*c
      coeff := coeff.map (· * c) ++ coeff.map (· * d)
    for m in [1:b.addr.size] do
      terms := emitPair terms (moved76 b.addr[m]!) (scale*coeff[m]!)
  terms := emitPair terms (moved76 (accStart+88)) (rho*delta)
  for i in [:4] do
    scale := scale*rho
    terms := emitWord terms (cell i 2487) scale
  return terms
def withLink (rest : Project) : Project := fun r eq =>
  rest r eq + Bridge.project eq (linkTerms r.link r.rho).toList
theorem withLink_eq (rest : Project) (r : Result) (eq : Equation) :
    (withLink rest r eq).toE2 = (rest r eq).toE2 +
      Bridge.dense eq (linkTerms r.link r.rho).toList := by
  rw [withLink,FE2.toE2_add,Bridge.project_eq]
theorem link_slots {a : Nat} (lo : accStart ≤ a) (hi : a + 1 < accStart + 2038)
    {j : Nat} (hj : j < 4) :
    ∃ i, Bridge.route ((2*moved76 a+j)/4) = some i := by
  unfold Bridge.route Bridge.rank moved76 base76
  unfold accStart at *
  split_ifs <;> first | omega | simp
end Trial.Entry.Capture
end
section
namespace Trial.Entry.Bridge
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm6.Balanced
open LeanVM.Parameters LeanVM.Protocol.Whir Lvm6.Subfield32.Fast Finset Packed674 Packed674.BEEP
open Packed674.Machine LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Basis
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section
def placed (ts : List Term) (a : Addr) :=
  weight ts (address.symm a).1.val (address.symm a).2
theorem placed_column (ts : List Term) (i : Idx) (k : Fin 4) :
    column (placed ts) i k = ∑ u : Fin 4, (twists k).symm (weight ts i.val u) * dual u := by
  simp only [column,placed,Equiv.symm_apply_apply]
theorem outside (ts : List Term) (i : Nat) (h : capacity ≤ i) (u : Fin 4) :
    weight ts i u = 0 := by
  have hr : read i = none := by simp [read, Nat.not_lt_of_le h]
  induction ts with
  | nil => simp [weight]
  | cons t ts ih => simp [weight,hr] at ih ⊢
theorem front_eq (eq : Equation) (ts : List Term) (a b c : Block)
    (len : eq.alphas.toList = a.alphas ++ b.alphas ++ c.alphas)
    (sz : eq.poly.size = 128) :
    (project eq ts).toE2 = frontWeight (placed ts) eq.lambda.toE2
      (fun x => laneProduct a.alphas x • baseView b c eq.poly) := by
  rw [project_eq,frontWeight_apply]
  simp only [lane_view,placed_column,← len]
  let term (i : Nat) := (∑ k : Fin 4, eq.lambda.toE2 ^ k.val *
    ∑ u : Fin 4, (twists k).symm (weight ts i u) * dual u) *
    (kernel eq.alphas.toList i * highE eq.poly (i/4096))
  change _ = ∑ i : Fin 524288, term i.val
  rw [Fin.sum_univ_eq_sum_range term]
  have sub : range capacity ⊆ range 524288 := range_mono (by decide)
  rw [← sum_subset sub (f := term) (by
    intro i _ hi
    have le : capacity ≤ i := Nat.le_of_not_gt (fun h => hi (mem_range.mpr h))
    simp [term,outside ts i le])]
  refine sum_congr rfl fun i hi => ?_
  have h := mem_range.mp hi
  unfold capacity height at h
  have hp : i/4096 < eq.poly.size := by omega
  simp only [term,highE,Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem hp,
    Option.getD_some,getElem!_pos eq.poly (i/4096) hp]
def unpack (z : Idx → E2) (n : Nat) : K :=
  match route (n/4) with
  | none => 0
  | some i => if h : i < 524288 then limbs (z ⟨i,h⟩) ⟨n%4,by omega⟩ else 0
theorem unpack_low (z : Idx → E2) (n : Nat) : unpack z n ∈ Lvm6.Subfield32.low := by
  unfold unpack
  split
  · exact zero_mem _
  · split
    · exact limbs_low _ _
    · exact zero_mem _
theorem unpack_read (z : Idx → E2) (i : Idx) (u : Fin 4) (x : Nat)
    (h : read i.val = some x) :
    unpack z (4*x+u.val) = Packed674.decode z (address (i,u)) := by
  have hr := (route_iff _ _).mpr h
  have hu := u.isLt
  simp only [unpack,show (4*x+u.val)/4=x by omega,hr,dite_eq_left i.isLt,
    show (4*x+u.val)%4=u.val by omega,Packed674.decode,Equiv.symm_apply_apply]
theorem stack_single (z : Idx → E2) (t : Term) :
    stackValue z (placed [t]) = t.2.toE2 * ofK2 (unpack z t.1) := by
  let limb : Fin 4 := ⟨t.1%4,by omega⟩
  have hw (i : Idx) (u : Fin 4) :
      placed [t] (address (i,u)) =
        if route (t.1/4) = some i.val ∧ u = limb then t.2.toE2 else 0 := by
    simp [placed,weight,route_iff,Fin.ext_iff,limb]
  rw [stackValue,address_sum]
  cases h : route (t.1/4) with
  | none => simp [hw,h,unpack]
  | some j =>
    have hj : j < 524288 := lt_of_lt_of_le (supported h).2.1 (by decide)
    let dest : Idx := ⟨j,hj⟩
    rw [sum_eq_single dest]
    · rw [sum_eq_single limb]
      · simp [hw,h,unpack,dest,limb,hj,Packed674.decode]
      · intro u _ ne
        simp [hw,ne]
      · simp
    · intro i _ ne
      have diff : j ≠ i.val := fun e => ne (Fin.ext e.symm)
      simp [hw,h,diff]
    · simp
theorem stack_eq (z : Idx → E2) (ts : List Term) :
    stackValue z (placed ts) =
      (ts.map fun t => t.2.toE2 * ofK2 (unpack z t.1)).sum := by
  induction ts with
  | nil => simp [stackValue,placed,weight]
  | cons t ts ih =>
    have add (i : Addr) : placed (t::ts) i = placed [t] i + placed ts i := by
      simp [placed,weight]
    rw [List.map_cons,List.sum_cons,← stack_single,← ih]
    simp only [stackValue,add,add_mul,sum_add_distrib]
theorem batch_sound (T : Tup E2 4) (ts : List Term) (t : E2) (v : ByteArray) (r : E2)
    (safe : (fun _ => r) ∉ mixLoss T (placed ts) t v)
    (holds : firstBatch t v r = frontWeight (placed ts) r T) :
    t = (ts.map fun u => u.2.toE2 * ofK2 (unpack (stackPacked T) u.1)).sum := by
  rw [← stack_eq]
  by_contra ne
  apply safe
  rw [mixLoss,ite_eq_right ne]
  exact mem_image.mpr ⟨r,mem_filter.mpr ⟨mem_univ _,holds⟩,rfl⟩
theorem link_front (rest : Capture.Project) (r : Capture.Result) (eq : Equation)
    (a b c : Block) (poly : Array FE2)
    (len : eq.alphas.toList = a.alphas ++ b.alphas ++ c.alphas)
    (low : eq.poly = poly.extract 0 128) (hp : 128 ≤ poly.size)
    (check : Capture.withLink rest r eq = eq.required) :
    (rest r eq).toE2 +
      projected a (frontWeight (placed (Capture.linkTerms r.link r.rho).toList) eq.lambda.toE2)
        (baseView b c poly) = eq.required.toE2 := by
  have size : eq.poly.size = 128 := by rw [low,Array.size_extract]; omega
  rw [← check,Capture.withLink,FE2.toE2_add,front_eq eq _ a b c len size,projected_expand]
  refine congrArg (fun y : E2 => (rest r eq).toE2 + y) ?_
  rw [frontWeight_apply,frontWeight_apply]
  refine sum_congr rfl fun i _ => ?_
  have hi : i.val/4096 < 128 := by have hi : i.val < 524288 := i.isLt; omega
  rw [lane_view,lane_view,low,extract_high _ hp _ hi]
end
end Trial.Entry.Bridge
end
section
namespace Trial.Entry.Bridge
open Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm6.Balanced
open LeanVM.Parameters Lvm6.Subfield32.Fast Finset Packed674 Packed674.BEEP
open Packed674.Unified.Terminal.Grid Tables
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
def lookup (p : List FE2) : Built (Nat → FE2) :=
  if p.length ≤ 14 then
    let a := eqKernelAFB p
    let n := 2^p.length
    ⟨fun i => a.getD (i%n) 0⟩
  else ⟨eqAtFB p⟩
theorem lookup_eq (p : List FE2) : (lookup p).read = eqAtFB p := by
  funext i
  rw [lookup]
  split
  · dsimp only
    rw [eqKernelAFB_eq,eqKernelAF_getD,ite_eq_left (Nat.mod_lt _ (by positivity)),
      eqAtFB_eq,← eqAtF_mod]
  · rfl
def pairTables (p q : List FE2) :=
  #[p,q].map lookup
theorem pair_lo (p q : List FE2) : ((pairTables p q).getD 0 ⟨fun _ => 0⟩).read = eqAtFB p := by
  rw [pairTables,Array.getD_eq_getD_getElem?,Array.getElem?_map]
  exact lookup_eq p
theorem pair_hi (p q : List FE2) : ((pairTables p q).getD 1 ⟨fun _ => 0⟩).read = eqAtFB q := by
  rw [pairTables,Array.getD_eq_getD_getElem?,Array.getElem?_map]
  exact lookup_eq q
def bank (eq : Equation) (k : Nat) : Built (Nat → FE2) :=
  let cache := pairTables ([dualCoordinates.1,dualCoordinates.2.1].map (twist k))
    (eq.alphas.toList.map (twist k))
  let d := (cache.getD 0 ⟨fun _ => 0⟩).read
  let a := (cache.getD 1 ⟨fun _ => 0⟩).read
  let p := eq.poly.map (twist k)
  ⟨fun n => match route (n/4) with
    | none => 0
    | some i => m2B (d (n%4)) (m2B (a i) (p.getD (i/4096) 0))⟩
def contribution (eq : Equation) (n : Nat) :=
  match route (n/4) with
  | none => (0 : FE2)
  | some i => eqAtFB [dualCoordinates.1,dualCoordinates.2.1] (n%4) *
      (eqAtFB eq.alphas.toList i * eq.poly.getD (i/4096) 0)
theorem bank_eq (eq : Equation) (k : Fin 4) (n : Nat) :
    ((bank eq k.val).read n).toE2 = twists k (contribution eq n).toE2 := by
  simp only [bank,pair_lo,pair_hi,contribution]
  cases route (n/4) with
  | none => simp
  | some i =>
    simp only [m2B_mul,FE2.fe2_mul_eq,eqAtFB_eq,toE2_eqAtF,← Columns14.kernel_eq,
      kernel_twist,map_mul,Array.getD_eq_getD_getElem?,Array.getElem?_map]
    cases eq.poly[i/4096]? <;> simp [twist_spec]
def aggregate (f : Nat → FE2) (ts : List Term) : FE2 :=
  ts.foldl (fun s t => s + m2B t.2 (f t.1)) 0
def fastProject (eq : Equation) (ts : List Term) :=
  sumFour (fun k => twist ((4-k)%4) (aggregate (bank eq k).read ts))
    eq.lambda dualCoordinates.2.2
theorem aggregate_cons (f : Nat → FE2) (t : Term) (ts : List Term) :
    aggregate f (t::ts) = t.2 * f t.1 + aggregate f ts := by
  have go (xs : List Term) (s : FE2) :
      xs.foldl (fun u x => u + m2B x.2 (f x.1)) s = s + aggregate f xs := by
    induction xs generalizing s with
    | nil => simp [aggregate]
    | cons x xs ih =>
      unfold aggregate
      rw [List.foldl_cons,List.foldl_cons,ih,ih (0 + _),zero_add,add_assoc]
  unfold aggregate
  rw [List.foldl_cons,go,zero_add,m2B_mul]
  rfl
theorem fastProject_eq (eq : Equation) (ts : List Term) :
    fastProject eq ts = project eq ts := by
  apply FE2.toE2_injective
  rw [project_eq]
  induction ts with
  | nil => simp [fastProject,sumFour_eq,aggregate,twist_inverse,dense,weight]
  | cons t ts ih =>
    rw [dense_cons,← coefficient_eq,← ih]
    have hc : coefficient eq t =
        sumFour (fun k => twist ((4-k)%4) t.2) eq.lambda dualCoordinates.2.2 *
          contribution eq t.1 := by
      unfold coefficient contribution
      cases route (t.1/4) <;> simp [mul_assoc]
    simp only [hc,fastProject,aggregate_cons,sumFour_eq,twist_inverse,FE2.toE2_add,
      FE2.fe2_mul_eq,bank_eq,map_add,map_mul,RingEquiv.symm_apply_apply,
      mul_add,sum_add_distrib,sum_mul]
    simp only [mul_assoc]
end Trial.Entry.Bridge
end
section
namespace Trial.Entry.Capture
open LeanVM.Parameters Lvm6.Ring Lvm6.Balanced
open Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast
open Packed674 Packed674.Unified.Terminal.Grid Tables Packed674.Columns14.Internal
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
structure Span where
  src : Nat
  dst : Nat
  count : Nat
  deriving Inhabited
def xsBase := publicStart + 1024
def ysBase := xsBase + 17 * 512
def mdBase := ysBase + 4 * 512
def spans : List Span :=
  [⟨0,393216,154602⟩,⟨1048576,950272,34643⟩,⟨1114112,950272+34643,597⟩] ++
  (List.range 17).map (fun i => ⟨xsBase + 512*i + 60,1015808 + 512*i + 60,449⟩) ++
  (List.range 4).flatMap (fun i =>
    [⟨ysBase + 512*i + 60,cell i 2038,449⟩,⟨mdBase+i,cell i 2037,1⟩])
def source (p : List FE2) : Built (Nat → FE2) :=
  let cache := Bridge.pairTables (p.take 10) (p.drop 10)
  let lo := (cache.getD 0 ⟨fun _ => 0⟩).read
  let hi := (cache.getD 1 ⟨fun _ => 0⟩).read
  let scale := 2^(p.take 10).length
  ⟨fun i => m2B (lo i) (hi (i/scale))⟩
theorem source_eq (p : List FE2) : (source p).read = eqAtFB p := by
  funext i
  simp only [source,Bridge.pair_lo,Bridge.pair_hi,m2B_mul,eqAtFB_eq,← eqAtF_append,List.take_append_drop]
def wordTerms (n : Nat) (x : FE2) : List Bridge.Term :=
  let y := m2B invOnePlusGFE2 x
  [(2*n,y),(2*n+1,x+y)]
def termsAt (f : Nat → FE2) (s : Span) :=
  (List.range s.count).flatMap fun j => wordTerms (s.dst+j) (f (s.src+j))
def typedTerms (p : List FE2) :=
  let f := (source p).read
  spans.flatMap (termsAt f)
def typed : Project := fun r eq =>
  Bridge.fastProject eq (typedTerms r.core.wire.ry)
theorem typed_eq (r : Result) (eq : Equation) :
    typed r eq = Bridge.project eq (spans.flatMap (termsAt (eqAtFB r.core.wire.ry))) := by
  rw [typed,Bridge.fastProject_eq,typedTerms,source_eq]
noncomputable def decodedWord (z : Idx → E2) (n : Nat) :=
  invOnePlusG * ofK2 (Bridge.unpack z (2*n)) +
    (1+invOnePlusG) * ofK2 (Bridge.unpack z (2*n+1))
noncomputable def spanValue (z : Idx → E2) (p : List FE2) (s : Span) :=
  ((List.range s.count).map fun j =>
    (eqAtFB p (s.src+j)).toE2 * decodedWord z (s.dst+j)).sum
theorem word_eq (z : Idx → E2) (n : Nat) (x : FE2) :
    ((wordTerms n x).map fun t => t.2.toE2 * ofK2 (Bridge.unpack z t.1)).sum =
      x.toE2 * decodedWord z n := by
  simp only [wordTerms,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    decodedWord,m2B_mul,FE2.fe2_mul_eq,FE2.toE2_add,toE2_invOnePlusGFE2]
  ring
theorem stack_typed (z : Idx → E2) (p : List FE2) :
    BEEP.stackValue z (Bridge.placed (typedTerms p)) =
      (spans.map (spanValue z p)).sum := by
  have distribute (ss : List Span) :
      ((ss.flatMap (termsAt (eqAtFB p))).map fun t =>
        t.2.toE2 * ofK2 (Bridge.unpack z t.1)).sum = (ss.map (spanValue z p)).sum := by
    induction ss with
    | nil => simp
    | cons s ss ih =>
      rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons]
      unfold termsAt spanValue
      induction List.range s.count with
      | nil => simp
      | cons j js step =>
        rw [List.flatMap_cons,List.map_append,List.sum_append,word_eq,List.map_cons,List.sum_cons]
        rw [add_assoc,step,← add_assoc]
  rw [Bridge.stack_eq,typedTerms,source_eq]
  exact distribute spans
theorem omitted_typed (i : Nat)
    (h : (154602 ≤ i ∧ i < 17*16384) ∨ (48*16384 ≤ i ∧ i < 53*16384)) :
    Bridge.route ((if i < 17*16384 then 393216+i else i-7*16384)/2) = none := by
  unfold Bridge.route Bridge.rank
  split_ifs <;> first | omega | rfl
end Trial.Entry.Capture
end
section
namespace Trial.Entry.Capture
open LeanVM.Parameters Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm6.Balanced
open Lvm6.Tower32 Lvm6.Subfield32.Fast Finset
open Packed674 Packed674.Unified.Terminal.Grid Tables Packed674.Unified.Terminal.Placement
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
def planeStart := 2 * (127 * 8192)
def planeRows (r : Result) : Array (FE2 × (Nat → FE2)) :=
  let ry := r.core.wire.ry
  let points := powerRows (ry.take 14).toArray
  let hi := powerRows (Array.ofFn fun i : Fin 13 => eqAtFB (ry.drop 14) (32+i.val))
  let mu := r.core.μ
  Array.ofFn fun k : Fin 32 =>
    let scale := r.core.state.weights k * invFrobFE2 k.val (mu*mu)
    (m2B scale (planeWeight (hi.getD k.val #[])),
     (Bridge.lookup (points.getD k.val #[]).toList).read)
def planeTerms (r : Result) : List Bridge.Term :=
  let rows := planeRows r
  (List.range 16384).map fun i =>
    (planeStart+i, ∑ k : Fin 32,
      let a := rows[k.val]'(by simp [rows,planeRows])
      m2B a.1 (a.2 i))
def planes : Project := fun r eq => Bridge.fastProject eq (planeTerms r)
def planeFactor (r : Result) (k : Fin 32) (i : Nat) :=
  let ry := r.core.wire.ry
  r.core.state.weights k * invFrobFE2 k.val (r.core.μ*r.core.μ) *
    sumRangeFE2 128 (planePage k (ry.drop 14)) *
    eqAtFB ((ry.take 14).map (invFrobFE2 k.val)) i
theorem planeTerms_eq (r : Result) :
    planeTerms r = (List.range 16384).map fun i =>
      (planeStart+i, ∑ k : Fin 32, planeFactor r k i) := by
  simp only [planeTerms,planeRows,planeFactor,Array.getElem_ofFn,powerRows_eq,
    Array.map_ofFn,Function.comp_def,planeWeight_eq,Bridge.lookup_eq,
    Array.toList_map,m2B_mul]
theorem planes_eq (r : Result) (eq : Equation) :
    planes r eq = Bridge.project eq ((List.range 16384).map fun i =>
      (planeStart+i, ∑ k : Fin 32, planeFactor r k i)) := by
  rw [planes,Bridge.fastProject_eq,planeTerms_eq]
theorem plane_route {i : Nat} (hi : i < 16384) :
    Bridge.route ((planeStart+i)/4) = some (Bridge.slot (290746 + i/4)) := by
  unfold Bridge.route Bridge.rank planeStart
  split_ifs <;> try omega
  rw [Option.map_some, show 290746 + ((2 * (127 * 8192)+i)/4-520192) = 290746+i/4 by omega]
theorem stack_planes (z : Idx → E2) (r : Result) :
    BEEP.stackValue z (Bridge.placed (planeTerms r)) =
      ∑ i ∈ range 16384, (∑ k : Fin 32, (planeFactor r k i).toE2) *
        ofK2 (Bridge.unpack z (planeStart+i)) := by
  rw [Bridge.stack_eq,planeTerms_eq,List.map_map]
  simp only [Function.comp_def, toE2_sum]
  rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
end Trial.Entry.Capture
end
end
