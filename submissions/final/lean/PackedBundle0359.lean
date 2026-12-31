import PackedBundle0354
import PackedBundle0356
import PackedBundle0323
import PackedBundle0346
import PackedBundle0345
import PackedBundle0304

section ScopePackedBEEPPureLayer

namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive.DensePruning Finset Polynomial LeanVM.Parameters Recovery Chain
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 7000

variable {L : Log} {k : Fin 3} {b : BEEP.Block} {pre : Log} {v : Wire.State}
    {P : E2[X]} {req : BEEP.Request} {W : BEEP.Weight}

theorem pure_layer (d : BEEP.Inputs) (data : d.data k = pureData k pre v.1.1) (clean : ¬FullBad L)
    (consistent : ∀ j : Position k, ∀ z, ((tree k).point j.val).runLog L = some z → z = (d.x k j).toNat)
    (hr : ¬ Repeats 16 (d.x k))
    (extra : Extras) (small : (extra k (drawPrefix L req) v.1.1).card ≤ Binding.truncHitWeight (tree k).idx (drawPrefix L req))
    {m : Nat} (plan : Fin m → Future.Plan) (ix : Fin m)
    (live : ∀ i, (Future.book (plan i) L).failed = false)
    (assigned : PositionsAssigned k L req (plan ix) pre v.1.1 (d.x k) b.challenges P extra)
    (early : ∀ {poly : Array FE2} {last : Digest} {ps : List Nat}
      {u : Wire.Cursor} {out : Array Sample},
      Wire.Anchored L req.state →
      ((tree k).draw req.state req.nonce).runLog L = some (some (ps,last)) → ps.length = (tree k).draws →
      Wire.Evidence (tree k) v.1.1 L b.challenges poly ps u #[] out →
      ∀ j : Position k, j.val ∈ ps → j.val ∉ extra k (drawPrefix L req) v.1.1 → ∀ row,
        (tree k).Opened v.1.1 L j.val row → (tree k).prefixRow pre v.1.1 j.val = some row)
    (each : ∀ R ∈ Charts.choices (d.x k), ∃ i : Fin m,
      BEEP.JointAssigned (d.x k) (pureData k pre v.1.1) L (plan i)
        (initialLayer k (d.x k) (pureData k pre v.1.1) W v.2.1.toE2 b.first.data.cs R) b) :
    BEEP.PureRecover d L k v b W P req := by
  intro settled deg
  unfold BEEP.PureObtained BEEP.Inputs.message
  rw [data]
  exact pure_recover_settled settled deg clean consistent hr _ _ small plan ix live assigned early each

end
end Packed674.Machine

end ScopePackedBEEPPureLayer

section ScopePackedLatePool

namespace Packed674.Late
open RecursionFast Lvm.Bip Lvm.FS Finset Machine Machine.Chain
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

abbrev Target := Log → Digest → Nat → Option Digest

def indices (test : Active) (h : Digest → Prop) (n : Nat) (L : Log) : Finset Nat :=
  (range L.length).filter fun t =>
    match L[t]? with
    | some (q,a) => test (L.take t) q ∧ activeCount test (L.take t) < n ∧ h a
    | none => false

variable {L : Log} {i n : Nat} {test : Active} {h : Digest → Prop}

theorem mem_indices (hi : i < L.length) :
    i ∈ indices test h n L ↔ test (L.take i) L[i].1 ∧ activeCount test (L.take i) < n ∧ h L[i].2 := by
  simp [indices,hi]

theorem active_mono (test : Active) (L R : Log) :
    activeCount test L ≤ activeCount test (L ++ R) := by
  induction R using List.reverseRecOn with
  | nil => simp
  | append_singleton R e ih => rw [←List.append_assoc,activeCount_snoc]; omega

theorem active_lt (hi : i < L.length) (ht : test (L.take i) L[i].1) :
    activeCount test (L.take i) < activeCount test L := by
  have hm := active_mono test (L.take i ++ [L[i]]) (L.drop (i+1))
  rw [←List.take_succ_eq_append_getElem hi,List.take_append_drop] at hm
  rw [List.take_succ_eq_append_getElem hi,← Prod.eta (p := L[i]),activeCount_snoc,ite_eq_left ht] at hm
  exact hm

theorem ordinary_mem (cap : L.length ≤ logCap) (hi : i < L.length) (ha : h L[i].2) :
    i ∈ indices always h logCap L := by
  refine (mem_indices hi).mpr ⟨trivial,?_,ha⟩
  apply lt_of_lt_of_le (active_lt hi (show always (L.take i) L[i].1 from trivial))
  exact (card_filter_le _ _).trans ((card_range _).le.trans cap)

def charges (l : Layer) (L : Log) := indices always (paid l) logCap L

/-- Both opening schedules have one possible seed per draw history.
The shortened schedule reaches its terminal draw one query earlier. -/
def chargedRoot (k : Fin 3) (t : Log) : Digest :=
  if k = 2 ∧ t.length = 326 then
    let q := queryAt (drawPast k t) 273
    win q (q.size-40)
  else rootAt (drawPast k t) k

def obligation (k : Fin 3) (target : Target) (L : Log) (i j : Nat) : Option Digest :=
  if hj : j < L.length then
    let root := chargedRoot k (history L L[j].1)
    target (frozenPrefix L root) root i
  else none

def pool (k : Fin 3) (target : Target) (L : Log) (i : Nat) : Finset Digest :=
  if Bad L then ∅ else
    (charges (tree k) L).biUnion fun j => (obligation k target L i j).toFinset

variable {l : Layer} {k : Fin 3} {target : Target}

theorem charge_bound (safe : ¬Bad L) (l : Layer) :
    (charges l L).card ≤ passing l :=
  le_of_not_gt fun h => safe ⟨l,layer_mem l,h⟩

theorem pool_bound (target : Target) (hi : i ∈ band (tree k)) :
    (pool k target L i).card ≤ load (tree k) i.log2 := by
  unfold pool
  split
  next => simp
  next safe =>
    refine card_biUnion_le.trans (le_trans ?_ (charge_bound safe (tree k)))
    have one (j : Nat) : (obligation k target L i j).toFinset.card ≤ 1 := by
      cases obligation k target L i j <;> simp
    simpa using sum_le_sum (s := charges (tree k) L) (fun j _ => one j)

open Lvm.Bip Multiproof.TruncatedMerkle
open scoped NNReal
theorem pool_rate (target : Target) (hi : i ∈ band (tree k)) :
    ((satisfying fun a => trimMchg ((tree k).width i) a ∈ pool k target L i).card : ℝ≥0) ≤
      (10 * (2 : ℝ≥0)⁻¹ ^ 139) * 2^256 :=
  fiber_rate hi _ (pool_bound target hi)

end
end Packed674.Late

end ScopePackedLatePool

section ScopePackedHistoryPost

namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Adaptive.DensePruning PackedTable Table BEEP LeanVM.Parameters Chain Layer
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

variable {L t pre tail : Log} {π v : Proof} {c : Digest} {q : ByteArray} {k : Fin 3}

theorem History.on_append (h : History pre q t) (eq : L = pre ++ tail) : History L q t := by
  subst L
  induction h with
  | start mem ver cap => exact .start (List.mem_append_left _ mem) ver cap
  | next _ mem cap ih => exact .next ih (List.mem_append_left _ mem) cap

variable {u : Assignment keys} {r : Nat} {root : Digest} {j : Fin L.length}

theorem layerBase_eq (hr : ¬Repeats 16 (coordinates u k)) (R : ↥(Charts.choices (coordinates u k)))
    (f : Log → Weight × E2) (W : Weight) (claim : E2) (cs : List Packed674.Sample)
    (data : dataAt pre t k = rowsBefore L k r root) (value : f t = (W,claim))
    (reads : (samplesAt t (seedIndex k)).toList = cs) :
    layerBase ((mask_slot k hr).some R) k f pre q t =
      initialLayer k (coordinates u k) (rowsBefore L k r root) W claim cs R.val := by
  simp only [layerBase,dite_eq_left hr,chartAt_slot,data,value,reads]

theorem post_layer {seedCur endSeed cur last : Wire.Cursor} {b : Block}
    {init : Digest × Array Packed674.Sample} (clean : ¬FullBad L)
    (ver : (piece v (span 1)).data.getD 7 0 = 3)
    (hv : 17888 ≤ v.size) (seed : Seeded L k init seedCur endSeed) (pin : b.seed.query = Wire.seedQuery seedCur)
    (seedAt : At L v (seedIndex k+30) endSeed.st)
    (foldAt : At L v (blockIndex k) cur.st) (empty : cur.pending = .empty)
    (layout : b.Layout L cur last init.2)
    (hm : ¬MarkedFamily (coordinates u k)) (hr : ¬Repeats 16 (coordinates u k))
    (entry : RootEntry (tree k) L init.1 j) (cut : r = j.val+1)
    (f : Log → Weight × E2) (W : Weight) (claim : E2)
    (value : ∀ t, Trail L v t (blockIndex k) cur.st →
      History L b.first.segment.query t → f t = (W,claim))
    (reads : ∀ t, Trail L v t (blockIndex k) cur.st →
      (samplesAt t (seedIndex k)).toList = b.first.data.cs)
    (p : Policies)
    (feed : ∀ i, (p u i).feed k = seedFeed (coordinates u k) (seedIndex k) (layerBase i k f)) :
    ∀ R ∈ Charts.choices (coordinates u k), ∃ i : Fin (maskLimit u),
      JointAssigned (coordinates u k) (rowsBefore L k r init.1) L (policies p u i)
        (initialLayer k (coordinates u k) (rowsBefore L k r init.1) W claim b.first.data.cs R) b := by
  intro R hR
  let i := (mask_slot k hr).some ⟨R,hR⟩
  obtain ⟨seg,_,query,_,fin,_⟩ := seed_capture seed.source.1 seed.source.2
  have a : At L v (seedIndex k+1) (seg.draw 0) := at_draw clean fin seedAt 0
  obtain ⟨z,prev,mem⟩ := a.prev
  rw [Finish] at fin
  have nd : (L.map Prod.snd).Nodup := of_not_not fun bad => clean (.inr (.inl bad))
  have same := congrArg Prod.fst (List.inj_on_of_nodup_map nd mem fin.1 rfl)
  change Chain.target v (seedIndex k) z = seg.query at same
  obtain ⟨t,hist,tr⟩ := At.trail (p := seedIndex k) (s := z) (L := L) (v := v)
    ⟨a.unique,by fin_cases k <;> decide,prev⟩ ver
  rw [same,query,← pin] at hist
  have high : seedIndex k+30 ≤ blockIndex k := by fin_cases k <;> decide
  refine ⟨i,?_,?_⟩
  · rw [Wire.seed_root seed.source.1] at entry
    have hz := planned_joint_seed u clean (Wire.seed_logged seed.source.1).1
      (by rw [pin,← query,← same]; exact Packet.target_separate hv (by fin_cases k <;> decide) _) pin hist entry cut hm hr
      ⟨R,hR⟩ ((p u i).issue i) (fun pre => (p u i).hit i (.seed k) pre _ _ tr.len)
    rw [← Wire.seed_root seed.source.1] at hz
    exact hz
  · refine (p u i).rounds i clean foldAt ver empty layout _ _ (feed i) reads ?_
    intro z trail pre tail eq prior
    exact layerBase_eq hr ⟨R,hR⟩ f W claim _ (trail.dataAt clean high seed seedAt eq prior entry cut)
      (value z trail (prior.on_append eq)) (reads z trail)
end
end Packed674.Machine

end ScopePackedHistoryPost

section ScopePackedBEEPGridTrace

namespace Packed674.BEEP.Grid
open RecursionFast Lvm Lvm.FS LeanVM.Parameters Lvm6 Lvm6.Balanced Lvm6.V
open Machine
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000

def pushRead (raw : ByteArray) (s : NS) (w : Nat) : NS :=
  {s with off := s.off+w,buf := s.buf ++ raw.extract s.off (s.off+w), acc := .rd s.off w :: s.acc,nr := s.nr+1}

def pushDraw (s : NS) (d : Digest) : NS :=
  {s with st := d,buf := .empty,acc := .draw d :: s.acc}

def query (s : NS) := digestBytes s.st ++ s.buf

inductive Trace (L : Log) (raw : ByteArray) : NS → NS → List Nat → Prop
  | nil {s} : Trace L raw s s []
  | rd {s z w ws} (nz : w ≠ 0) (bound : s.off+w ≤ raw.size)
      (next : Trace L raw (pushRead raw s w) z ws) : Trace L raw s z (w::ws)
  | draw {s z d ws} (cap : (query s).size ≤ queryCap) (mem : (query s,d) ∈ L)
      (next : Trace L raw (pushDraw s d) z ws) : Trace L raw s z (0::ws)

variable {L : Log} {raw : ByteArray} {s t z : NS} {ws vs : List Nat}

theorem Trace.append (h : Trace L raw s t ws) (g : Trace L raw t z vs) :
    Trace L raw s z (ws ++ vs) := by
  induction h with
  | nil => exact g
  | rd nz bound _ ih => exact .rd nz bound (ih g)
  | draw cap mem _ ih => exact .draw cap mem (ih g)

def Runs (L : Log) (raw : ByteArray) (f : NStep) (ws : List Nat) :=
  ∀ s k, (f s k).runLog L = some true → ∃ t, (k t).runLog L = some true ∧ Trace L raw s t ws

theorem seq_runs {f g : NStep} (a : Runs L raw f ws) (b : Runs L raw g vs) :
    Runs L raw ((PN raw []).seq f g) (ws ++ vs) := by
  intro s k h
  obtain ⟨t,ht,st⟩ := a s (fun t => g t k) h
  obtain ⟨z,hz,tz⟩ := b t k ht
  exact ⟨z,hz,st.append tz⟩

theorem rep_runs {f : NStep} {w : Nat} (a : Runs L raw f [w]) :
    ∀ n, Runs L raw ((PN raw []).rep f n) (List.replicate n w)
  | 0 => fun s _ h => ⟨s,h,.nil⟩
  | n+1 => by rw [List.replicate_succ]; exact seq_runs a (rep_runs a n)

theorem read_runs (w : Nat) (nz : w ≠ 0) : Runs L raw ((PN raw []).rd w) [w] := by
  intro s k h
  simp only [PN] at h
  split at h
  · cases h
  next ok => exact ⟨_,h,.rd nz (by omega) .nil⟩

theorem draw_runs (test) : Runs L raw ((PN raw []).draw test keepPs) [0] := by
  intro s k h
  simp only [PN] at h
  split at h
  next ok =>
    rw [OProg.runLog] at h
    cases he : L.find? (fun x => decide (x.1 = digestBytes s.st ++ s.buf)) with
    | none => simp [he] at h
    | some x =>
      have hm := List.mem_of_find?_eq_some he
      have eq := List.find?_some he
      simp at eq
      simp only [he,Option.bind_some] at h
      split at h
      next check =>
        refine ⟨_,h,.draw ?_ ?_ .nil⟩
        · rw [query,ByteArray.size_append,show (digestBytes s.st).size = 32 from s.st.size_toArray]; exact ok
        · rwa [query,← eq,Prod.mk.eta]
      next => cases h
  next => cases h

theorem item_runs (it : V.Item) (hi : Front.simple it) :
    Runs L raw ((PN raw []).item [] it) (atoms it) := by
  cases it with
  | E k => exact rep_runs (read_runs 16 (by decide)) k
  | K k => exact rep_runs (read_runs 8 (by decide)) k
  | G g => exact seq_runs (read_runs 8 (by decide)) (draw_runs (pw g))
  | D k => exact rep_runs (draw_runs tt) k
  | B => exact draw_runs tt
  | _ => cases hi

theorem walk_runs : ∀ items, items.all Front.simple → Runs L raw (driveN raw [] items) (items.flatMap atoms)
  | [],_ => fun s _ e => ⟨s,e,.nil⟩
  | i::is,h => by
    rw [List.all_cons] at h
    obtain ⟨hi,hs⟩ := Bool.and_eq_true_iff.mp h
    exact seq_runs (item_runs i hi) (walk_runs is hs)

end Packed674.BEEP.Grid

end ScopePackedBEEPGridTrace

section ScopePackedBEEPGridLayout

namespace Packed674.BEEP.Grid
open RecursionFast Lvm Lvm.FS LeanVM.Parameters Lvm6 Lvm6.Balanced Lvm6.V
open Machine
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 10000

def code (g : Group) : List Nat := g.1 ++ List.replicate (g.2+1) 0
def width (g : Group) : Nat := g.2+1

theorem grouped : Front.schedule.flatMap atoms = groups.flatMap code := by decide +kernel
theorem draws : (groups.map width).sum = 171 := by decide +kernel
theorem ok : groups.all (fun g => !g.1.isEmpty && g.1.all (· != 0)) := by decide +kernel

theorem aligned : groups.all (fun g => decide (g.1.sum % 8 = 0)) := by decide +kernel

theorem no_charge (j : Nat) (lo : 32 ≤ j) (hi : j < 203) :
    ¬ ∃ a : Charge, a.index = j := by
  rintro ⟨a,rfl⟩
  have bound : ∀ a : Charge, a.index < 32 ∨ 203 ≤ a.index := by
    intro b
    cases b <;> decide +revert
  exact (bound a).elim (Nat.not_lt_of_ge lo) (Nat.not_le_of_lt hi)

end Packed674.BEEP.Grid

end ScopePackedBEEPGridLayout

section ScopePackedBEEPFourAt

namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open BEEP Machine.Future Adaptive Adaptive.DensePruning LeanVM.Parameters Recovery Layer Polynomial Finset Wire
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
noncomputable section

def fourAt (t : Log) (k : Fin 3) : Four :=
  replayFour (through t (blockIndex k + 17)) (samplesAt t (seedIndex k)).toList

variable {L t : Log} {k : Fin 3} {b : Block} {st : Wire.State} {c u : Cursor}
    {ss : Array Packed674.Sample} {y : FE2} {m o : Nat} {s : Digest} {q : ByteArray} {π front v : Proof}

theorem Trail.fourAt (tr : Trail L v t m s) (h : History L q t)
    (clean : ¬FullBad L) (ver : (piece v (span 1)).data.getD 7 0 = 3)
    (late : blockIndex k+17 ≤ m)
    (fold : Folded L k st c u b ss y) (a : CursorAt L v π (blockIndex k) o 0 c)
    (view : View π front v) (lo : 5936 ≤ o) (hi : o+816 ≤ 16840)
    (fit : Fits (blockIndex k) (four (o+1048)))
    (samples : Chain.samplesAt t (seedIndex k) = st.1.2) : Chain.fourAt t k = summary b := by
  obtain ⟨_,endFold⟩ := folds_trace view fold.run lo hi fit a
  obtain ⟨prior,hist,_⟩ := a.state.fold_history ver (by simp [a.pending]) fold.layout
  have hh := tr.through (p := blockIndex k+16) h (by omega) late endFold.state
  have eq := History.unique clean hh (blockLog_history fold.layout hist) rfl
  rw [Chain.fourAt,eq,samples,← fold.input,replayFour_eq fold.layout]

end
end Packed674.Machine.Chain

end ScopePackedBEEPFourAt

section ScopePackedBEEPDrawPoly

namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Recovery Layer Polynomial Finset
open PackedTable Table
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
noncomputable section

def earlyPolyAt (k l : Fin 3) (x : Position l → Word) : DrawPoly := fun pre t =>
  polynomial k (interleaved l (Chain.messageAt l x pre t)) (highE (highFour (highAt t l)))

def terminalPolyAt : DrawPoly := fun _ t => terminalPoly (terminalAt t)

def drawPlan (u : Assignment keys) (extra : Extras) : Fin 3 → Dispatch :=
  ![drawTest 0 (coordinates u 0) extra (earlyPolyAt 0 1 (coordinates u 1)),
    drawTest 1 (coordinates u 1) extra (earlyPolyAt 1 2 (coordinates u 2)),
    drawTest 2 (coordinates u 2) extra terminalPolyAt]

variable {L t pre tail : Log} {m : Nat} {s : Digest} {v π : Proof} {q : ByteArray}
    {k l : Fin 3} {c : Wire.Cursor} {j : Fin L.length} {st z : Wire.State} {e : Early}

attribute [local irreducible] polynomial interleaved highE highFour rowsBefore select
theorem Trail.earlyPolyAt (h : Trail L v t m s) (clean : ¬FullBad L) (hi : seedIndex l+30 < m)
    {r : ByteArray} (seed : e.Seeds L k l st z c r)
    {root : Digest} {poly : Array FE2} (auth : Auth L k root e.block poly e.rows e.request)
    (a : At L v (seedIndex l+30) e.request.cursor.st)
    (b : At L v (seedIndex l+30+1) e.request.state)
    (entry : RootEntry (tree l) L z.1.1 j)
    {reader : Nat} (cut : reader = j.val+1)
    (x : Position l → Word) (eq : L = pre ++ tail) (hist : History pre q t) :
    Chain.earlyPolyAt k l x pre t =
      e.result k l (BEEP.select x (rowsBefore L l reader z.1.1) z.1.2.toList) := by
  have high := h.highAt clean hi.le seed a eq hist
  have samples := h.after_seed clean hi seed auth a b
  obtain ⟨_,_,_,_,run,_⟩ := seed
  have msg := h.messageAt clean hi.le run a eq hist entry cut x samples
  rw [Chain.earlyPolyAt,msg,high]
  rfl

end
end Packed674.Machine.Chain

end ScopePackedBEEPDrawPoly

section ScopePackedChronology

namespace Packed674.Binding
open RecursionFast Lvm Lvm.FS Lvm.Bip Multiproof.TruncatedMerkle Machine Machine.Chain BEEP Layer Finset
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
variable {L pre tail t : Log} {q : ByteArray} {a root : Digest} {k : Fin 3} {i : Nat}
    {req : Request} {v : Proof} {initial : Digest × Array Packed674.Sample} {c w : Wire.Cursor}
    {j : Fin L.length}

theorem request_ne (l : Layer) (req : Request) (node : l.NodeRequest i q) : q ≠ req.query := by
  have sm : req.query.size ≤ 40 := by
    rw [Request.query,ByteArray.size_append,
      show (digestBytes req.state).size = 32 from req.state.size_toArray,Request.nonce,ByteArray.size_extract]
    omega
  have len : IsMerkleSize q.size := by
    rcases node with ⟨x,y,rfl⟩|⟨row,len,rfl⟩
    · exact .inl (pair_length l i x y)
    · right
      rw [ByteArray.size_append,len,show (l.header i).size = 5 by simp [Layer.header,ByteArray.size]]
      cases l <;> decide
  intro eq
  rw [eq] at len
  exact (Nat.not_lt_of_ge sm) len.gt_request

theorem paid_draw {ps : List Nat} {last : Digest}
    (draw : ((tree k).draw req.state req.nonce).runLog L = some (some (ps,last))) :
    ∃ d, (req.query,d) ∈ L ∧ Wire.ticket d < (tree k).threshold := by
  unfold Layer.draw at draw
  split at draw
  next =>
    obtain ⟨d,mem,h⟩ := Layer.query_inv draw
    dsimp only at h
    split at h
    next paid => exact ⟨d,mem,paid⟩
    next => cases h
  next => cases draw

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
end Packed674.Binding

end ScopePackedChronology

section ScopePackedLateAdmission

namespace Packed674.Late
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
    (canonical : let root := chargedRoot k t
                 target (frozenPrefix L root) root i = some value) :
    value ∈ pool k target L i := by
  obtain ⟨j,hj,e⟩ := List.mem_iff_getElem.mp mem
  have hc : j ∈ charges (tree k) L := ordinary_mem cap hj (by rw [e]; exact pay)
  rw [pool,ite_eq_right safe]
  refine mem_biUnion.mpr ⟨j,hc,?_⟩
  have he : obligation k target L i j = some value := by
    rw [obligation,dite_eq_left hj]
    simp only [e,hist.canonical clean]
    exact canonical
  simp [he]

end
end Packed674.Late

end ScopePackedLateAdmission

section ScopePackedRetro

namespace Packed674.Binding
open RecursionFast Lvm.Bip Multiproof.TruncatedMerkle Machine Finset
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

def charge (L : Log) (q : ByteArray) : Finset Digest :=
  match classify q with
  | some (_,t,d,j,w) =>
    if h : t < 3 ∧ w < 31 then
      let k : Fin 3 := ⟨t,h.1⟩
      let i := 2^d+j
      if i ∈ Packed674.Late.band (tree k) then
        satisfying fun a => trimMchg ((tree k).width i) a ∈ Packed674.Late.pool k (canonical (tree k)) L i
      else ∅
    else ∅
  | none => ∅

def retro (L : Log) : Prop :=
  ∃ t, ∃ h : t < L.length, 0 < t ∧ L[t].2 ∈ charge (L.take t) L[t].1

variable {L pre tail : Log} {q : ByteArray} {a : Digest}

theorem retro_of_charge (eq : L = (pre ++ [(q,a)]) ++ tail) (ne : pre ≠ [])
    (mem : a ∈ charge pre q) : retro L := by
  subst L
  have ht : pre.length < (pre ++ [(q,a)]).length := by simp
  refine ⟨pre.length,by simp,List.length_pos_iff.mpr ne,?_⟩
  rwa [List.take_append_of_le_length ht.le,List.getElem_append_left ht,
    List.take_left,List.getElem_concat_length rfl]

theorem retro_last (safe : ¬retro L) (bad : retro (L ++ [(q,a)])) : a ∈ charge L q := by
  obtain ⟨t,ht,pos,mem⟩ := bad
  have len : (L ++ [(q,a)]).length = L.length + 1 := by simp
  by_cases lt : t < L.length
  · rw [List.take_append_of_le_length lt.le,List.getElem_append_left lt] at mem
    exact (safe ⟨t,lt,pos,mem⟩).elim
  have : t = L.length := by omega
  subst t
  rwa [List.take_left,List.getElem_concat_length rfl] at mem

theorem retro_bound (safe : ¬retro L) :
    ((satisfying fun a => retro (L ++ [(q,a)])).card : ℝ≥0) ≤ ((charge L q).card : ℝ≥0) := by
  exact Nat.cast_le.mpr (card_le_card fun a ha => retro_last safe ((mem_satisfying _ a).mp ha))

end
end Packed674.Binding

end ScopePackedRetro

section ScopePackedHistoryLayers

namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Adaptive.DensePruning PackedTable Table BEEP LeanVM.Parameters Chain Layer
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace Packet
variable {L : Log} {π : Proof} {a : Packet} {u : Assignment keys}
    {c : Digest} {r : Nat} {j : Fin L.length}

attribute [local irreducible] JointAssigned rowsBefore coordinates initialLayer BEEP.select

theorem Valid.first_posts (h : a.Valid L π) (p : Policies)
    (entry : RootEntry (tree 0) L a.initial.1 j) (cut : r = j.val+1)
    (hm : ¬MarkedFamily (coordinates u 0)) (hr : ¬Repeats 16 (coordinates u 0))
    (feed : ∀ i, (p u i).feed 0 =
      seedFeed (coordinates u 0) (seedIndex 0) (layerBase i 0 firstWeightAt)) :
    ∀ R ∈ Charts.choices (coordinates u 0), ∃ i : Fin (maskLimit u),
      JointAssigned (coordinates u 0) (rowsBefore L 0 r a.initial.1) L (policies p u i)
        (initialLayer 0 (coordinates u 0) (rowsBefore L 0 r a.initial.1) a.weight a.start.2.1.toE2
          a.exec.first.block.first.data.cs R) a.exec.first.block := by
  obtain ⟨_,_,folded,_⟩ := h.run.first.fold
  refine post_layer (k := 0) h.clean h.ver (h.view.size.symm ▸ h.view.hp) h.seeded h.pin h.before
    h.hist.first.state (Wire.group_ok h.run.mix).2.2.2.2.2.2 folded.layout hm hr entry cut
    firstWeightAt _ _ (fun t tr hist => h.weight_at tr (by decide) hist) ?_ p feed
  intro t tr
  rw [folded.input]
  exact congrArg Array.toList (tr.first_samples h.clean h.view (by decide) h.seeded h.before h.pending)

theorem Valid.middle_posts (h : a.Valid L π) (p : Policies)
    (entry : RootEntry (tree 1) L a.exec.a.1.1 j) (cut : r = j.val+1)
    (hm : ¬MarkedFamily (coordinates u 1)) (hr : ¬Repeats 16 (coordinates u 1))
    (f : Log → Weight × E2)
    (value : ∀ t, Trail L (a.tape π) t (blockIndex 1) a.exec.i.st →
      History L a.exec.middle.block.first.segment.query t → f t = ((a.exec.middleWeight a.weight),a.exec.a.2.1.toE2))
    (feed : ∀ i, (p u i).feed 1 =
      seedFeed (coordinates u 1) (seedIndex 1) (layerBase i 1 f)) :
    ∀ R ∈ Charts.choices (coordinates u 1), ∃ i : Fin (maskLimit u),
      JointAssigned (coordinates u 1) (rowsBefore L 1 r a.exec.a.1.1) L (policies p u i)
        (initialLayer 1 (coordinates u 1) (rowsBefore L 1 r a.exec.a.1.1) (a.exec.middleWeight a.weight) a.exec.a.2.1.toE2
          a.exec.middle.block.first.data.cs R) a.exec.middle.block := by
  obtain ⟨_,_,folded,_⟩ := h.run.middle.fold
  obtain ⟨_,_,_,_,seed,pin⟩ := h.run.middleSeed
  refine post_layer (k := 1) h.clean h.ver (h.view.size.symm ▸ h.view.hp) seed pin h.hist.left.beforeDraw
    h.hist.middle.state (Wire.group_ok h.run.first.group).2.2.2.2.2.2 folded.layout hm hr entry cut
    f _ _ value ?_ p feed
  intro t tr
  rw [folded.input]
  exact congrArg Array.toList (tr.after_seed (p := seedIndex 1) h.clean (by decide)
    h.run.middleSeed h.run.first.auth h.hist.left.beforeDraw h.hist.left.draw)

theorem Valid.last_posts (h : a.Valid L π) (p : Policies)
    (entry : RootEntry (tree 2) L a.exec.b.1.1 j) (cut : r = j.val+1)
    (hm : ¬MarkedFamily (coordinates u 2)) (hr : ¬Repeats 16 (coordinates u 2))
    (f : Log → Weight × E2)
    (value : ∀ t, Trail L (a.tape π) t (blockIndex 2) a.exec.j.st →
      History L a.exec.last.first.segment.query t → f t = ((a.exec.finalWeight a.weight),a.exec.b.2.1.toE2))
    (feed : ∀ i, (p u i).feed 2 =
      seedFeed (coordinates u 2) (seedIndex 2) (layerBase i 2 f)) :
    ∀ R ∈ Charts.choices (coordinates u 2), ∃ i : Fin (maskLimit u),
      JointAssigned (coordinates u 2) (rowsBefore L 2 r a.exec.b.1.1) L (policies p u i)
        (initialLayer 2 (coordinates u 2) (rowsBefore L 2 r a.exec.b.1.1) (a.exec.finalWeight a.weight) a.exec.b.2.1.toE2
          a.exec.last.first.data.cs R) a.exec.last := by
  obtain ⟨_,_,folded⟩ := h.run.last.fold
  obtain ⟨_,_,_,_,seed,pin⟩ := h.run.lastSeed
  refine post_layer (k := 2) h.clean h.ver (h.view.size.symm ▸ h.view.hp) seed pin h.hist.right.beforeDraw
    h.hist.last.state (Wire.group_ok h.run.middle.group).2.2.2.2.2.2 folded.layout hm hr entry cut
    f _ _ value ?_ p feed
  intro t tr
  rw [folded.input]
  exact congrArg Array.toList (tr.after_seed (p := seedIndex 2) h.clean (by decide)
    h.run.lastSeed h.run.middle.auth h.hist.right.beforeDraw h.hist.right.draw)

end Packet
end
end Packed674.Machine

end ScopePackedHistoryLayers

section ScopePackedBEEPEarlyDraw

namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Recovery Layer Polynomial Finset
open PackedTable Table
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 7000
noncomputable section

variable {L : Log} {v π : Proof} {k l : Fin 3} {u : Assignment keys}
    {st z : Wire.State} {c w start finish : Wire.Cursor} {j j' : Fin L.length} {e : Early}

attribute [local irreducible] PositionsAssigned BEEP.select rowsBefore coordinates Early.result
theorem early_positions_assigned (clean : ¬FullBad L) (ver : (piece v (span 1)).data.getD 7 0 = 3)
    (r : Routing u) (i : Fin (maskLimit u)) (extra : Extras)
    (post : r.draw k = drawTest k (coordinates u k) extra (earlyPolyAt k l (coordinates u l)))
    (ne : k ≠ 2) (late : seedIndex l+30 < drawIndex k)
    (seed : Seeded L k st.1 c w) (a : At L v (seedIndex k+30) w.st)
    (entry : RootEntry (tree k) L st.1.1 j)
    (cap : Captured L v (blockIndex k) e.block.challenges)
    (run : EarlyRun L k st z start finish e) {q : ByteArray} (seed' : e.Seeds L k l st z start q)
    (b : At L v (seedIndex l+30) e.request.cursor.st)
    (d : At L v (seedIndex l+30+1) e.request.state)
    (draw : At L v (drawIndex k) e.request.state)
    (entry' : RootEntry (tree l) L z.1.1 j')
    {reader : Nat} (cut : reader = j'.val+1) :
    PositionsAssigned k L e.request (Machine.schedule (demands (r.issue i))) (L.take (j.val+1))
      st.1.1 (coordinates u k) e.block.challenges
      (e.result k l (BEEP.select (coordinates u l) (rowsBefore L l reader z.1.1) z.1.2.toList)) extra := by
  obtain ⟨t,h⟩ := early_draw_history ne draw ver
  refine h.assigned clean r i extra _ post seed a entry cap _ ?_
  intro pre tail eq hist
  obtain ⟨s,tr⟩ := h.past
  rw [drawPast,drawSpan,ite_eq_right ne,ite_eq_right ne] at tr
  exact tr.earlyPolyAt clean late seed' run.auth b d entry' cut _ eq hist

end
end Packed674.Machine.Chain

end ScopePackedBEEPEarlyDraw

section ScopePackedAdmit

namespace Packed674.Binding
open RecursionFast Lvm Lvm.FS Lvm.Bip Multiproof.TruncatedMerkle Machine Machine.Chain BEEP Layer Finset
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
variable {L pre tail t : Log} {q : ByteArray} {a root : Digest} {k : Fin 3} {i : Nat}
    {req : Request} {v : Proof} {initial : Digest × Array Packed674.Sample} {c w : Wire.Cursor}
    {j : Fin L.length}

theorem charged (pos : 0 < i) (hi : i < 2*(tree k).count)
    (node : (tree k).NodeRequest i q) (short : (tree k).width i < 31)
    (mem : trimMchg ((tree k).width i) a ∈
      Packed674.Late.pool k (canonical (tree k)) L i) : a ∈ charge L q := by
  have add : 2^i.log2 + offset i = i :=
    Nat.add_sub_of_le ((Nat.log2_eq_iff (Nat.ne_of_gt pos)).mp rfl).1
  have idx : (tree k).idx = k.val := by fin_cases k <;> rfl
  have band := Packed674.Late.band_mem pos hi short
  unfold charge
  rw [classify_request pos hi node,node_width,idx]
  simp only [dite_eq_left (show k.val < 3 ∧ (tree k).width i < 31 from ⟨k.isLt,short⟩),
    Fin.eta,add,ite_eq_left band,mem_satisfying]
  exact mem

theorem frozen_draw (clean : ¬FullBad L) (dh : DrawHistory L v k req t)
    (seed : Seeded L k initial c w) (atSeed : At L v (seedIndex k+30) w.st)
    (entry : RootEntry (tree k) L initial.1 j)
    (eq : L = pre ++ tail) (hist : History pre req.query t) :
    rootAt (drawPast k t) k = initial.1 ∧ frozenPrefix pre initial.1 = L.take (j.val+1) := by
  obtain ⟨s,tr⟩ := dh.past
  obtain ⟨z,hz⟩ := dh.prev pre hist
  have hr := tr.rootAt clean (draw_late k).1 seed atSeed eq hz
  have hf := tr.frozen clean (draw_late k).1 seed atSeed eq hz entry
  rw [hr] at hf
  exact ⟨hr,hf⟩

theorem admit_late (clean : ¬FullBad L) (safe : ¬Packed674.Late.Bad L)
    (cap : L.length ≤ logCap) (dh : DrawHistory L v k req t)
    (seed : Seeded L k initial c w) (atSeed : At L v (seedIndex k+30) w.st)
    (entry : RootEntry (tree k) L initial.1 j)
    {d : Digest} (draw : (req.query,d) ∈ L) (pay : Wire.ticket d < (tree k).threshold)
    (pos : 0 < i) (hi : i < 2*(tree k).count)
    (node : (tree k).NodeRequest i q) (mem : (q,a) ∈ L) (absent : (q,a) ∉ drawPrefix L req)
    (short : (tree k).width i < 31)
    (key : canonical (tree k) (L.take (j.val+1)) initial.1 i =
      some (trimMchg ((tree k).width i) a)) : retro L := by
  obtain ⟨pre,tail,eq,early,hist⟩ := later clean dh.hist draw mem (request_ne _ _ node) absent
  refine retro_of_charge eq (List.ne_nil_of_mem early) (charged pos hi node short ?_)
  rw [List.append_assoc] at eq
  have ok : ¬FullBad pre := not_fullBad_of_append (eq ▸ clean)
  have ss : ¬Packed674.Late.Bad pre := fun bad => safe (eq.symm ▸ Packed674.Late.bad_mono bad)
  have size : pre.length ≤ logCap := by rw [eq,List.length_append] at cap; omega
  obtain ⟨hr,hf⟩ := frozen_draw clean dh seed atSeed entry eq hist
  apply Packed674.Late.mem_pool ok ss size hist early (lt_of_lt_of_le pay (Packed674.Late.threshold_le_paidLimit _))
  have legacy : ¬ (k = 2 ∧ t.length = 326) := by
    rw [dh.len]
    fin_cases k <;> decide
  dsimp only
  rwa [Packed674.Late.chargedRoot,ite_eq_right legacy,hr,hf]

end
end Packed674.Binding

end ScopePackedAdmit

section ScopePackedRetroLaw

namespace Packed674.Binding
open RecursionFast Lvm Lvm.FS Lvm.Bip Multiproof.TruncatedMerkle Machine Machine.Chain BEEP Layer Finset
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

theorem retro_law : RetroLaw retro where
  empty := by rintro ⟨t,h,_⟩; simp at h
  first := by
    rintro q a ⟨t,h,pos,_⟩
    simp only [List.length_singleton] at h
    omega
  step := by
    intro L q _ _ _ safe _
    refine (retro_bound safe).trans ?_
    unfold charge retroUnits
    cases he : classify q with
    | none => simp
    | some info =>
      obtain ⟨b,t,d,j,w⟩ := info
      simp only
      split
      next h =>
        rw [ite_eq_left h.2]
        split
        next hi =>
          simpa only [Nat.cast_ofNat] using
            (Packed674.Late.pool_rate (L := L) (canonical (tree ⟨t,h.1⟩)) hi)
        next => simp
      next => simp

end
end Packed674.Binding

end ScopePackedRetroLaw

section ScopePackedHistoryStack

namespace Packed674.Machine.Packet
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Adaptive.DensePruning PackedTable Table BEEP LeanVM.Parameters Chain Layer
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

variable {L : Log} {π : Proof} {a : Packet} {u : Assignment keys}
    {c : Digest} {r : Nat} {j : Fin L.length}

attribute [local irreducible] rowsBefore coordinates BEEP.select

theorem Valid.stack (h : a.Valid L π) (p : Routing u) (i : Fin (maskLimit u))
    (entry : RootEntry (tree 0) L a.initial.1 j) (cut : r = j.val+1)
    (live : (Future.book (Machine.schedule (demands (p.issue i))) L).failed = false)
    (route : p.mix 0 = firstMix (Chain.messageAt 0 (coordinates u 0)))
    (T : Tup E2 4)
    (chosen : BEEP.select (coordinates u 0) (rowsBefore L 0 r a.initial.1)
      a.exec.first.block.first.data.cs = T)
    (claim : a.weight T = a.start.2.1.toE2) :
    Ring.Claim.Holds 21 a.cl.dec (fun v => stackOf (stackPacked T) (bitsToNat v)) := by
  refine h.run.stack (cl := a.cl) rfl h.clean live T ?_ claim
  refine h.first_assigned p i (Chain.messageAt 0 (coordinates u 0)) route T ?_
  intro pre tail t eq hist tr
  obtain ⟨_,_,folded,_⟩ := h.run.first.fold
  rw [folded.input] at chosen
  exact (tr.messageAt h.clean (by decide) h.seeded h.before eq hist entry cut _
    (tr.first_samples h.clean h.view (by decide) h.seeded h.before h.pending)).trans chosen

end
end Packed674.Machine.Packet

end ScopePackedHistoryStack

section ScopePackedBEEPPacketDraw

namespace Packed674.Machine.Packet
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Recovery Layer Polynomial Finset
open PackedTable Table Chain
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 7000
noncomputable section

variable {L : Log} {a : Packet} {π : Proof} {u : Assignment keys}
    {j j' : Fin L.length} {stmt : Digest} {reader : Nat}

attribute [local irreducible] PositionsAssigned BEEP.select rowsBefore coordinates Early.result

theorem Valid.draw₀ (h : a.Valid L π) (r : Routing u) (i : Fin (maskLimit u))
    (extra : Extras) (post : r.draw = drawPlan u extra)
    (entry : RootEntry (tree 0) L a.initial.1 j)
    (entry' : RootEntry (tree 1) L a.exec.a.1.1 j') (cut : reader = j'.val+1) :
    PositionsAssigned 0 L a.exec.first.request (Machine.schedule (demands (r.issue i))) (L.take (j.val+1))
      a.initial.1 (coordinates u 0) a.exec.first.block.challenges
      (a.exec.first.result 0 1 (BEEP.select (coordinates u 1) (rowsBefore L 1 reader a.exec.a.1.1)
        a.exec.a.1.2.toList)) extra := by
  have seed : Seeded L 0 a.initial {pi := π,st := a.st,k := Front.packedSize} a.u :=
    ⟨⟨h.seed,h.anchored⟩⟩
  exact early_positions_assigned (k := 0) (l := 1) h.clean h.ver r i extra
    (by rw [post]; rfl) (by decide) (by decide) seed h.before entry h.hist.cs₀ h.run.first
    h.run.middleSeed h.hist.left.beforeDraw h.hist.left.draw h.hist.left.draw entry' cut

theorem Valid.draw₁ (h : a.Valid L π) (r : Routing u) (i : Fin (maskLimit u))
    (extra : Extras) (post : r.draw = drawPlan u extra)
    (entry : RootEntry (tree 1) L a.exec.a.1.1 j)
    (entry' : RootEntry (tree 2) L a.exec.b.1.1 j') (cut : reader = j'.val+1) :
    PositionsAssigned 1 L a.exec.middle.request (Machine.schedule (demands (r.issue i))) (L.take (j.val+1))
      a.exec.a.1.1 (coordinates u 1) a.exec.middle.block.challenges
      (a.exec.middle.result 1 2 (BEEP.select (coordinates u 2) (rowsBefore L 2 reader a.exec.b.1.1)
        a.exec.b.1.2.toList)) extra := by
  obtain ⟨_,_,_,_,seed,_⟩ := h.run.middleSeed
  exact early_positions_assigned (k := 1) (l := 2) h.clean h.ver r i extra
    (by rw [post]; rfl) (by decide) (by decide) seed h.hist.left.beforeDraw entry h.hist.cs₁ h.run.middle
    h.run.lastSeed h.hist.right.beforeDraw h.hist.right.draw h.hist.right.draw entry' cut

theorem Valid.draw₂ (h : a.Valid L π) (r : Routing u) (i : Fin (maskLimit u))
    (extra : Extras) (post : r.draw = drawPlan u extra) (entry : RootEntry (tree 2) L a.exec.b.1.1 j) :
    PositionsAssigned 2 L a.exec.request (Machine.schedule (demands (r.issue i))) (L.take (j.val+1))
      a.exec.b.1.1 (coordinates u 2) a.exec.last.challenges (terminalPoly a.exec.poly) extra := by
  obtain ⟨_,_,_,_,seed,_⟩ := h.run.lastSeed
  obtain ⟨t,dh,poly⟩ := final_draw_history h.view h.run.last h.hist.last h.ver
  refine dh.assigned h.clean r i extra terminalPolyAt (by rw [post]; rfl)
    seed h.hist.right.beforeDraw entry h.hist.cs₂ _ ?_
  intro pre tail eq hist
  rw [terminalPolyAt,poly]
  rfl

end
end Packed674.Machine.Packet

end ScopePackedBEEPPacketDraw

section ScopePackedBEEPLaterMix

namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open BEEP Machine.Future Adaptive Adaptive.DensePruning LeanVM.Parameters Recovery Layer Polynomial Finset Wire
open PackedTable Table Chain
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
noncomputable section

structure MixInput where
  proj : PolyWeight
  y : E2
  samples : List Packed674.Sample
  high : Array FE2

def mixInput (u : Assignment keys) (k l : Fin 3) (prior : Log → Weight × E2) (t : Log) (q : ByteArray) :
    MixInput :=
  let f := fourAt t k
  ⟨f.project (prior t).1,f.eval (prior t).2,
    f.d.out ++ (rowsAt k (coordinates u k) q t).toList,highFour (highAt t l)⟩

def exactInput (e : Early) (W : Weight) : MixInput :=
  ⟨BEEP.projected e.block W,e.y.toE2,e.samples,e.tail⟩

def MixInput.step (a : MixInput) (k l : Fin 3) (r : E2) : Weight × E2 :=
  let n := Basis.bits l
  (transfer (lowRecode 4 n (2^(4+n))) a.proj r a.samples,
    a.y + r * (batchPoly (valueTerm (Basis.bits k) a.high) a.samples).eval r)

def nextWeightAt (u : Assignment keys) (k l : Fin 3) (prior : Log → Weight × E2) (t : Log) :=
  (mixInput u k l prior t (queryAt t (mixIndex l))).step k l (Wire.fieldOf (digestAt t (mixIndex l)))

def middleWeightAt (u : Assignment keys) := nextWeightAt u 0 1 firstWeightAt
def lastWeightAt (u : Assignment keys) := nextWeightAt u 1 2 (middleWeightAt u)

def priceSwitch (price : Nat) (bad : Finset (Fin 1 → E2)) : Test :=
  if h : bad.card * 2^128 ≤ price * (2^128)^1 then Test.fields price bad h else Test.skip

theorem priceSwitch_eq (price : Nat) (bad : Finset (Fin 1 → E2))
    (h : bad.card * 2^128 ≤ price * (2^128)^1) :
    priceSwitch price bad = Test.fields price bad h := by rw [priceSwitch,dite_eq_left h]

def switchTest (k : Fin 3) (a : MixInput) (P : E2[X]) : Test :=
  let bad := switchEvent (a.proj P - a.y) P a.samples
  priceSwitch (9+(tree k).draws) bad

def laterMix (u : Assignment keys) (k l : Fin 3) (prior : Log → Weight × E2) : Dispatch :=
  fun pre q t => switchTest k (mixInput u k l prior t q) (earlyPolyAt k l (coordinates u l) pre t)

variable {L t : Log} {k l : Fin 3} {st z : Wire.State} {c w : Cursor} {e : Early}

theorem exactInput_step (run : EarlyRun L k st z c w e) (l : Fin 3) (W : Weight) :
    (exactInput e W).step k l e.r.toE2 =
      (transmit (Basis.bits l) W e.block e.r e.samples,z.2.1.toE2) := by
  refine Prod.ext rfl ?_
  rw [run.target]
  exact (mix_read (Basis.bits k) e.r e.tail e.samples (e.y,st.2.2.2.2.1,e.r) (fun _ _ => 0)).1.symm

theorem switchTest_exact (run : EarlyRun L k st z c w e) (l : Fin 3) (T : Tup E2 4) (W : Weight) :
    switchTest k (exactInput e W) (e.result k l T) =
      Test.fields (9+(tree k).draws) (e.event k l T W) (run.price l T W) := by
  exact priceSwitch_eq _ _ (run.price l T W)

end
end Packed674.Machine

end ScopePackedBEEPLaterMix

section ScopePackedBEEPMixInput

namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open BEEP Machine.Future Adaptive Adaptive.DensePruning LeanVM.Parameters Recovery Layer Polynomial Finset Wire
open PackedTable Table
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 7000
noncomputable section

variable {L t : Log} {k l : Fin 3} {st z : Wire.State} {c w : Cursor} {e : Early}
    {v π front : Proof} {n o : Nat} {s : Digest} {q : ByteArray} {u : Assignment keys}

def PointsOK (u : Assignment keys) (L : Log) (k : Fin 3) : Prop :=
  ∀ j : Position k, ∀ z, ((tree k).point j.val).runLog L = some z → z = (coordinates u k j).toNat

attribute [local irreducible] fourAt rowsAt highAt
theorem Trail.mix_input (tr : Trail L v t n s) (hist : History L q t) (clean : ¬FullBad L)
    (ver : (piece v (span 1)).data.getD 7 0 = 3)
    (view : View π front v) (lo : 5936 ≤ o) (hi : o+816 ≤ 16840)
    (fit : Fits (blockIndex k) (four (o+1048)))
    (a : CursorAt L v π (blockIndex k) o 0 c)
    (cap : Captured L v (blockIndex k) e.block.challenges)
    (run : EarlyRun L k st z c w e) {r : ByteArray} (seed : e.Seeds L k l st z c r)
    (early : (tree k == .last) = false) (consistent : PointsOK u L k)
    (late : blockIndex k+17 ≤ n) (afterDraw : drawIndex k+((tree k).extra+1) ≤ n)
    (endAt : At L v (drawIndex k+((tree k).extra+1)) e.groupStart.st)
    (afterSeed : seedIndex l+30 ≤ n) (before : At L v (seedIndex l+30) e.request.cursor.st)
    (samples : Chain.samplesAt t (seedIndex k) = st.1.2)
    {prior : Log → Weight × E2} {W : Weight} (value : prior t = (W,st.2.1.toE2)) :
    mixInput u k l prior t (groupSeg e.groupStart w).query = exactInput e W := by
  obtain ⟨_,_,fold,_⟩ := run.fold
  have f := tr.fourAt hist clean ver late fold a view lo hi fit samples
  have high := tr.highAt clean afterSeed seed before (List.append_nil _).symm hist
  have rows := tr.rowsAt clean _ early consistent cap late afterDraw endAt run
  rw [mixInput,f,high,value,rows]
  have claim : (summary e.block).eval st.2.1.toE2 = e.y.toE2 := fold.claim
  have output : (summary e.block).d.out = e.ss.toList := fold.output
  rw [claim,output,exactInput,Early.samples,Array.toList_append]
  rfl

theorem Trail.mix_data (tr : Trail L v t n s) (hist : History L q t) (clean : ¬FullBad L)
    (run : EarlyRun L k st z c w e)
    (hi : mixIndex l < n) (atEnd : At L v (mixIndex l+1) w.st) :
    queryAt t (mixIndex l) = (groupSeg e.groupStart w).query ∧
    Wire.fieldOf (Chain.digestAt t (mixIndex l)) = e.r.toE2 := by
  obtain ⟨z,d,get,ans⟩ := tr.data _ hi
  have eq : d = w.st := Option.some.inj (ans.symm.trans atEnd.answer)
  have mem := hist.sub _ (List.mem_reverse.mp (List.mem_iff_getElem?.mpr ⟨_,get⟩))
  obtain ⟨_,read,_,field,_⟩ := Wire.group_ok run.group
  have nd : (L.map Prod.snd).Nodup := of_not_not fun bad => clean (.inr (.inl bad))
  rw [queryAt,Chain.digestAt,get,Option.getD_some]
  exact ⟨congrArg Prod.fst (List.inj_on_of_nodup_map nd mem read eq),
    (congrArg Wire.fieldOf eq).trans field⟩

end
end Packed674.Machine.Chain

end ScopePackedBEEPMixInput
