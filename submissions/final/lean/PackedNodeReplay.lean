import PackedBundle0352
import SparseStack
import PackedBundle0354
import Lvm6KMultiTwB
import PackedBundle0348
import PackedBundle0341
import PackedBundle0323
import PackedBundle0346
import PackedBundle0345
import PackedBundle0304
section
namespace Packed674.BEEP
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm6.Balanced
open Lvm6.Subfield32.Fast Lvm6.PhB Lvm6.Tower32
open Lvm6.Inner4Ary.Asm (tiPure4 tiLeaf4Copy1)
open Lvm.FS Lvm.Replay
open LeanVM.Protocol.Compile hiding Proof Bytes Word
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
theorem frontWitness_replay {x : Hdr} {raw : ByteArray} {tr : List NV}
    {cl : FClaim} {dot : Dot7} (flag : Lvm6.V.flagB = true)
    (ok : frontWitness x raw tr = some ((cl,dot),[])) :
    ∃ c : FClaim, cl = Packed674.Unified.Terminal.Grid.physical c ∧
      replayP (frontProgram x) (tr.map (NV.val raw)) = some (c.dec,[]) := by
  have checked : Packed674.Unified.Terminal.liveOk = true := by
    unfold frontWitness Packed674.Compact.retained at ok
    exact Packed674.Front.live_guard ok
  obtain ⟨c,eq,fast⟩ := Packed674.Compact.retained_original checked ok
  refine ⟨c,eq,?_⟩
  change frontFast x raw tr = some (c,[]) at fast
  have rel := tw_front x flag checked raw tr
  rw [fast] at rel
  generalize replayP (frontProgram x) (tr.map (NV.val raw)) = out at rel ⊢
  cases out with
  | none => cases rel
  | some z =>
    cases rel with
    | some e => exact congrArg some (Prod.ext e.1.symm e.2)
end Packed674.BEEP
end
section
section ScopePackedHistoryMix
namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.V Lvm6.CompactB Lvm6.Balanced
open Adaptive.DensePruning PackedTable Table BEEP LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
def firstTest (T : Tup E2 4) (q : ByteArray) (cl : FClaim) :=
  Test.fields 4 (mixLoss T (frontWord cl) cl.v.toE2 (q.extract 32 80))
    (mixLoss_price T (frontWord cl) cl.v.toE2 _)
def firstMix (msg : Log → Log → Tup E2 4) : Dispatch := fun pre q t =>
  if h : ∃ cl, Chain.FrontData t 203 cl then firstTest (msg pre t) q h.choose else Test.skip
namespace Packet
variable {a : Packet} {L : Log} {π : Proof}
theorem target_separate {v : Proof} (hv : 17888 ≤ v.size) {p : Nat} (hp : 0 < p) (s : Digest) :
    ¬ IsMerkleSize (Chain.target v p s).size := by
  apply not_merkle_of_aligned
  obtain ⟨_,div,cap⟩ := Chain.span_valid p
  rw [Chain.target,ite_eq_right hp.ne',ByteArray.size_append,
    show (digestBytes s).size = 32 from s.size_toArray,Chain.piece,ByteArray.size_extract]
  omega
theorem Valid.mix_query (h : a.Valid L π) :
    let q := (groupSeg a.exec.u a.exec.v).query
    q = Chain.target (a.tape π) 203 a.last.st ∧ q.extract 32 80 = a.exec.answers := by
  obtain ⟨_,fp,kp,_⟩ := Wire.seed_run h.seed h.anchored
  change a.u.k = 5936 at kp
  change a.u.pi = π at fp
  obtain ⟨_,content,_,hu⟩ := Wire.take_ok h.run.answers
  have empty : a.last.buf = .empty := by simpa [ByteArray.isEmpty] using h.empty
  have head : (groupSeg a.exec.u a.exec.v).query =
      digestBytes a.last.st ++ π.extract 5936 5992 := by
    simp only [groupSeg,hu,content,empty,ByteArray.empty_append,kp,fp,ByteArray.extract_append_extract,
      Nat.min_eq_left (by decide : 5936 ≤ 5936+48),
      Nat.max_eq_right (by decide : 5936+48 ≤ 5936+48+8)]
  dsimp only
  rw [head]
  constructor
  · rw [Chain.target,ite_eq_right (by decide),Chain.schedule_fit.mix]
    exact congrArg (digestBytes a.last.st ++ ·) (Chain.on_disk h.view 5936 56 (by decide) (by decide)).symm
  · have size : (digestBytes a.last.st).size = 32 := a.last.st.size_toArray
    rw [ByteArray.extract_append_right_exact _ _ _ _ size.le,size,ByteArray.extract_extract,content]
    simp only [kp,fp]; rfl
attribute [local irreducible] mixLoss frontWord groupSeg Chain.target Routing.issue
theorem first_post {u : Assignment keys} (r : Routing u) (i : Fin (maskLimit u))
    {msg : Log → Log → Tup E2 4} (route : r.mix 0 = firstMix msg)
    {t pre : Log} {q : ByteArray} {cl : FClaim} {T : Tup E2 4} {v : ByteArray}
    (len : t.length = 203) (data : Chain.FrontData t 203 cl)
    (e : msg pre t = T) (eq : q.extract 32 80 = v) :
    r.issue i pre q t = Test.fields 4 (mixLoss T (frontWord cl) cl.v.toE2 v)
      (mixLoss_price T (frontWord cl) cl.v.toE2 v) := by
  subst v T
  have ex : ∃ c, Chain.FrontData t 203 c := ⟨cl,data⟩
  have slot : t.length = (Charge.mix 0).index := len.trans (by decide)
  exact (r.hit i (.mix 0) pre q t slot).trans (by
    change r.mix 0 pre q t = _
    rw [route,firstMix,dite_eq_left ex,ex.choose_spec.unique data le_rfl]
    rfl)
theorem Valid.first_assigned (h : a.Valid L π)
    {u : Assignment keys} (r : Routing u) (i : Fin (maskLimit u))
    (msg : Log → Log → Tup E2 4) (route : r.mix 0 = firstMix msg) (T : Tup E2 4)
    (chosen : ∀ pre tail t, L = pre ++ tail → History pre (groupSeg a.exec.u a.exec.v).query t →
      Chain.Trail L (a.tape π) t 203 a.last.st → msg pre t = T) :
    (groupSeg a.exec.u a.exec.v).Assigned L (Machine.schedule (demands (r.issue i))) 4
      (mixLoss T (frontWord a.cl) a.cl.v.toE2 a.exec.answers) := by
  obtain ⟨t,hist,tr⟩ := h.atMix.trail h.ver
  rw [← h.mix_query.1] at hist
  have data := h.frontData tr hist
  refine History.fields (n := 0) (s := groupSeg a.exec.u a.exec.v) hist h.clean (r.issue i)
    4 _ (by rw [h.mix_query.1]; exact target_separate (h.view.size.symm ▸ h.view.hp) (by decide) _)
    (mixLoss_price T (frontWord a.cl) a.cl.v.toE2 a.exec.answers) ?_
  intro pre tail eq
  let seg := groupSeg a.exec.u a.exec.v
  have e := chosen pre ([(seg.query,seg.draw 0)] ++ tail) t
    (by rw [← List.append_assoc]; exact eq) (hist.prefix h.clean eq) tr
  exact congrArg Test.run (first_post r i route tr.len data e h.mix_query.2)
end Packet
end
end Packed674.Machine
end ScopePackedHistoryMix
section ScopePackedNodePhase
namespace Packed674.Machine.Packet
open RecursionFast Lvm Lvm.FS Lvm.Replay Lvm6 Lvm6.V Lvm6.Subfield32.Fast
open LeanVM.Parameters LeanVM.Protocol.Whir Lvm6.Whir
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000
variable {a : Packet} {π : Proof} {L : Log}
theorem Valid.front_replay (h : a.Valid L π) (flag : V.flagB = true) :
    ∃ c : FClaim, a.cl = Packed674.Unified.Terminal.Grid.physical c ∧
      replayP (BEEP.frontProgram (hdrView P17B (hdrBytesB a.front)))
      (a.last.acc.reverse.map (NV.val a.front)) = some (c.dec,[]) :=
  BEEP.frontWitness_replay flag h.frontClaim
theorem cube_holds {q : Stack} {cl : StackClaim6}
    (h : Ring.Claim.Holds 21 cl (fun v => q (bitsToNat v))) :
    StackClaim6.Holds 21 cl q := by
  unfold Ring.Claim.Holds at h
  unfold StackClaim6.Holds
  rw [← h, ← (bitsEquiv 21).sum_comp]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [bitsEquiv_val, Subfield32.Deployed.boolPt_bitsB]
  rfl
theorem Valid.phase (h : a.Valid L π) (flag : V.flagB = true) {q : Stack}
    (holds : Ring.Claim.Holds 21 a.cl.dec (fun v => q (bitsToNat v))) :
    ∃ out, replayP (BEEP.frontProgram (hdrView P17B (hdrBytesB a.front)))
        (a.last.acc.reverse.map (NV.val a.front)) = some (out,[]) ∧
      StackClaim6.Holds 21 out (Packed674.Machine.Sparse.logical q) := by
  obtain ⟨c,eq,rep⟩ := h.front_replay flag
  rw [eq] at holds
  exact ⟨c.dec, rep, (Packed674.Machine.Sparse.logical_holds c q).mp (cube_holds holds)⟩
end Packed674.Machine.Packet
end ScopePackedNodePhase
section ScopePackedBEEPSeedAuth
namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000
noncomputable section
variable {L t : Log} {m p : Nat} {s : Digest} {v π front : Proof}
    {k l : Fin 3} {initial : Digest × Array Packed674.Sample} {c : Wire.Cursor}
attribute [local irreducible] span
theorem auth_piece {r : Request} {root : Digest} {b : Block}
    {poly : Array FE2} {rows : Array Packed674.Sample}
    (clean : ¬FullBad L) (a : At L v (p+30+1) r.state)
    (auth : Auth L k root b poly rows r) :
    piece v (span (p+30)) = r.cursor.pending := by
  obtain ⟨z,_,mem⟩ := a.prev
  have nd : (L.map Prod.snd).Nodup := of_not_not fun bad => clean (.inr (.inl bad))
  have eq := congrArg Prod.fst (List.inj_on_of_nodup_map nd mem auth.mem rfl)
  change target v (p+30) z = digestBytes r.cursor.st ++ r.cursor.pending at eq
  rw [target,ite_eq_right (by omega)] at eq
  exact (previous_eq eq).2
theorem Trail.after_seed {e : Early} {st z : Wire.State} {q : ByteArray}
    {root : Digest} {poly : Array FE2}
    (h : Trail L v t m s) (clean : ¬FullBad L) (hi : p+30 < m)
    (seed : e.Seeds L k l st z c q) (auth : Auth L k root e.block poly e.rows e.request)
    (a : At L v (p+30) e.request.cursor.st) (b : At L v (p+30+1) e.request.state) :
    Chain.samplesAt t p = z.1.2 := by
  obtain ⟨_,_,_,_,run,_⟩ := seed
  refine h.samplesAt clean hi run a ?_
  rw [auth_piece clean b auth,← (Wire.seed_run run.source.1 run.source.2).2.2.2,ByteArray.extract_zero_size]
theorem Trail.first_samples {u : Wire.Cursor}
    (h : Trail L v t m s) (clean : ¬FullBad L) (view : View π front v)
    (hi : 32 < m) (seed : Seeded L 0 initial c u) (a : At L v 32 u.st)
    (buf : u.pending = π.extract 5840 5936) :
    Chain.samplesAt t 2 = initial.2 :=
  by
    have hp : seedIndex 0 = 2 := rfl
    have hs : sampleOffset 0 = 5840 := rfl
    rw [← hp]
    exact h.seed_samples (k := 0) clean view (by rw [hp]; exact hi) seed
      (by rw [hp]; exact a) (by rw [hs]; exact buf)
end
end Packed674.Machine.Chain
end ScopePackedBEEPSeedAuth
section ScopePackedBEEPFoldHistory
namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000
noncomputable section
variable {L t : Log} {p : Nat} {s : Digest} {v : Proof}
    {k : Fin 3} {b : Block} {c u : Wire.Cursor} {ss : Array Packed674.Sample}
theorem At.trail_for (a : At L v p s) (hp : 2 ≤ p)
    (ver : (piece v (span 1)).data.getD 7 0 = 3)
    (buf : ByteArray) (cap : (digestBytes s ++ buf).size ≤ queryCap) :
    ∃ t, History L (digestBytes s ++ buf) t ∧ Trail L v t p s := by
  obtain ⟨t,h,tr⟩ := a.trail ver
  have two : 2 ≤ t.length := tr.len.symm ▸ hp
  refine ⟨t,?_,tr⟩
  rw [target,ite_eq_right a.pos.ne'] at h
  generalize eq : digestBytes s ++ piece v (span p) = q at h
  cases h with
  | start => simp at two
  | next past mem _ =>
    rw [(previous_eq eq).1] at cap ⊢
    exact .next past mem cap
theorem At.fold_history (a : At L v (blockIndex k) c.st)
    (ver : (piece v (span 1)).data.getD 7 0 = 3)
    (empty : c.pending = .empty) (layout : b.Layout L c u ss) :
    ∃ t, History L b.first.segment.query t ∧ Trail L v t (blockIndex k) c.st := by
  obtain ⟨_,_,_,_,_,_,h,_⟩ := layout
  obtain ⟨x,n,hx,hn,e,_⟩ := h.payload
  rw [e,empty,ByteArray.empty_append]
  apply a.trail_for (by fin_cases k <;> decide) ver
  rw [ByteArray.size_append,ByteArray.size_append,hx,hn,
    show (digestBytes c.st).size = 32 from c.st.size_toArray]
  decide
end
end Packed674.Machine.Chain
end ScopePackedBEEPFoldHistory
section ScopePackedBEEPRootTrail
namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000
noncomputable section
variable {L t pre tail : Log} {m p : Nat} {s : Digest} {v : Proof} {q : ByteArray}
    {k : Fin 3} {initial : Digest × Array Packed674.Sample} {c u : Wire.Cursor}
def queryAt (t : Log) (p : Nat) := (t.reverse[p]?.getD default).1
def rootAt (t : Log) (k : Fin 3) : Digest :=
  let q := queryAt t (seedIndex k)
  win q (q.size-40)
def dataAt (pre t : Log) (k : Fin 3) := seedData k pre (rootAt t k)
theorem queryAt_mem (hi : p < t.length) : ∃ d, (queryAt t p,d) ∈ t := by
  have h : p < t.reverse.length := by simpa
  let d := t.reverse[p]
  have hd : t.reverse[p]? = some d := List.getElem?_eq_getElem h
  exact ⟨d.2,by rw [queryAt,hd,Option.getD_some]; exact List.mem_reverse.mp (List.mem_iff_getElem?.mpr ⟨_,hd⟩)⟩
theorem Trail.seed_query (h : Trail L v t m s) (clean : ¬FullBad L) (hi : p+30 ≤ m)
    (seed : Seeded L k initial c u) (a : At L v (p+30) u.st)
    (eq : L = pre ++ tail) (hist : History pre q t) :
    queryAt t p = Wire.seedQuery c := by
  obtain ⟨run,anchor⟩ := seed.source
  obtain ⟨seg,_,query,_,fin,_⟩ := seed_capture run anchor
  obtain ⟨z,d,hz,hd⟩ := h.data p (by omega)
  have he : d = seg.draw 0 := Option.some.inj (hd.symm.trans (at_draw clean fin a 0).answer)
  have mem := hist.sub _ (List.mem_reverse.mp (List.mem_iff_getElem?.mpr ⟨p,hz⟩))
  have sub : (target v p z,d) ∈ L := by rw [eq]; exact List.mem_append_left _ mem
  rw [Finish] at fin
  have nd : (L.map Prod.snd).Nodup := of_not_not fun bad => clean (.inr (.inl bad))
  rw [queryAt,hz,Option.getD_some]
  exact (congrArg Prod.fst (List.inj_on_of_nodup_map nd sub fin.1 he)).trans query
theorem Trail.rootAt (h : Trail L v t m s) (clean : ¬FullBad L) (hi : seedIndex k+30 ≤ m)
    (seed : Seeded L k initial c u) (a : At L v (seedIndex k+30) u.st)
    (eq : L = pre ++ tail) (hist : History pre q t) :
    Chain.rootAt t k = initial.1 := by
  have size := (Wire.seed_logged seed.source.1).1
  simp only [Chain.rootAt,h.seed_query clean hi seed a eq hist,Wire.seed_suffix c size,
    Wire.seed_root seed.source.1]
end
end Packed674.Machine.Chain
end ScopePackedBEEPRootTrail
section ScopePackedBEEPCut
namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Recovery Layer Polynomial Finset Wire
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
noncomputable section
variable {L t : Log} {q r : ByteArray} {p m : Nat} {s d : Digest} {v : Proof}
def through (t : Log) (p : Nat) := t.drop (t.length-p)
theorem through_history (h : History L q t) (hp : 0 < p) (e : t.reverse[p]? = some (r,d)) :
    History L (digestBytes d) (through t (p+1)) := by
  induction h with
  | start =>
    have := (List.getElem?_eq_some_iff.mp e).1
    simp at this; omega
  | @next z a u buf past mem size ih =>
    rw [List.reverse_cons] at e
    have le : p ≤ u.length := by
      have := (List.getElem?_eq_some_iff.mp e).1
      simp only [List.length_append,List.length_reverse,List.length_singleton] at this
      omega
    by_cases he : p < u.length
    · rw [List.getElem?_append_left (by simpa using he)] at e
      have hh := ih e
      unfold through at hh ⊢
      rw [List.length_cons,show u.length+1-(p+1) = (u.length-(p+1))+1 by omega,List.drop_succ_cons]
      exact hh
    · have eq : p = u.length := by omega
      rw [List.getElem?_append_right (by rw [List.length_reverse,eq]),List.length_reverse,eq,Nat.sub_self] at e
      change some (z,a) = some (r,d) at e
      cases e
      rw [through,List.length_cons,eq,Nat.sub_self,List.drop_zero]
      have cap : (digestBytes d ++ ByteArray.empty).size ≤ queryCap := by
        rw [ByteArray.append_empty,show (digestBytes d).size = 32 from d.size_toArray]; decide
      simpa only [ByteArray.append_empty] using History.next past mem cap
theorem Trail.through (tr : Trail L v t m s) (h : History L q t) (hp : 0 < p) (hi : p+1 ≤ m)
    (a : At L v (p+1) d) : History L (digestBytes d) (Chain.through t (p+1)) := by
  obtain ⟨z,u,hz,hu⟩ := tr.data p hi
  have eq : u = d := Option.some.inj (hu.symm.trans a.answer)
  subst u
  exact through_history h hp hz
end
end Packed674.Machine.Chain
end ScopePackedBEEPCut
section ScopePackedBEEPRouting
namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Chain PackedTable Table
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
noncomputable section
variable {L : Log} {v : Proof} {k : Fin 3} {b : Block} {c z : Wire.Cursor}
    {ss : Array Packed674.Sample} {u : Assignment keys}
theorem Routing.rounds (r : Routing u) (i : Fin (maskLimit u))
    (clean : ¬FullBad L) (a : At L v (blockIndex k) c.st)
    (ver : (piece v (span 1)).data.getD 7 0 = 3)
    (empty : c.pending = .empty) (layout : b.Layout L c z ss)
    (state : LayerState (coordinates u k) 4)
    (base : Base (coordinates u k)) (feed : r.feed k = seedFeed (coordinates u k) (seedIndex k) base)
    (samples : ∀ t, Trail L v t (blockIndex k) c.st → (samplesAt t (seedIndex k)).toList = b.first.data.cs)
    (fixed : ∀ t, Trail L v t (blockIndex k) c.st → ∀ pre tail, L = pre ++ tail →
      History pre b.first.segment.query t → base pre b.first.segment.query t = state) :
    RoundsAssigned (coordinates u k) L (Machine.schedule (demands (r.issue i))) state b := by
  obtain ⟨t,hist,tr⟩ := a.fold_history ver empty layout
  refine rounds_assigned _ clean empty layout hist (f := r.feed k) ?_ ?_
  · rw [tr.len]
    exact r.posts i k
  · rw [feed]
    exact seedFeed_reads _ _ (samples t tr) (fixed t tr)
end
end Packed674.Machine
end ScopePackedBEEPRouting
section ScopePackedBEEPFrozen
namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Recovery Layer
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000
noncomputable section
variable {L t pre tail : Log} {m p : Nat} {s : Digest} {v : Proof} {q : ByteArray}
    {k : Fin 3} {initial : Digest × Array Packed674.Sample} {c u : Wire.Cursor}
    {j : Fin L.length} {root : Digest} {l : Layer}
theorem frozen_sub (e : RootEntry l L root j) (eq : L = pre ++ tail)
    (early : j.val < pre.length) : frozenPrefix pre root = L.take (j.val+1) := by
  have sub : pre = L.take pre.length := by rw [eq,List.take_left]
  have mem : root ∈ pre.map Prod.snd := by
    obtain ⟨x,y,h⟩ := e.query
    rw [sub]
    exact List.mem_map.mpr ⟨_,List.mem_iff_getElem.mpr ⟨j.val,by simp; omega,
      by rw [List.getElem_take,h]⟩,rfl⟩
  let i := (pre.map Prod.snd).idxOf root
  have hi : i < pre.length := by simpa [i] using List.idxOf_lt_length_iff.mpr mem
  have val : pre[i].2 = root := by
    simpa only [List.getElem_map] using List.getElem_idxOf (List.idxOf_lt_length_iff.mpr mem)
  have get : pre[i] = L[i]'(by rw [eq]; simp; omega) := by
    have h : (L.take pre.length)[i]'(by rw [← sub]; exact hi) = pre[i] := by simp only [← sub]
    rw [← h]
    rw [List.getElem_take]
  rw [get] at val
  have same := congrArg Fin.val (e.unique ⟨i,by rw [eq]; simp; omega⟩ val)
  change pre.take (i+1) = _
  change i = j.val at same
  rw [same,sub,List.take_take,min_eq_left early]
theorem capped_entry (hist : History pre q t) {x : ByteArray} {d : Digest} (h : (x,d) ∈ t) :
    x.size ≤ queryCap := by
  induction hist with
  | start =>
    have e := (Prod.mk.inj (List.mem_singleton.mp h)).1
    rw [e]; decide
  | next past _ _ ih =>
    rcases List.mem_cons.mp h with e|e
    · rw [(Prod.mk.inj e).1]; exact past.capped
    · exact ih e
theorem Trail.frozen (h : Trail L v t m s) (clean : ¬FullBad L) (hi : seedIndex k+30 ≤ m)
    (seed : Seeded L k initial c u) (a : At L v (seedIndex k+30) u.st)
    (eq : L = pre ++ tail) (hist : History pre q t) (entry : RootEntry (tree k) L initial.1 j) :
    frozenPrefix pre (Chain.rootAt t k) = L.take (j.val+1) := by
  rw [h.rootAt clean hi seed a eq hist]
  refine frozen_sub entry eq ?_
  obtain ⟨d,mem⟩ := queryAt_mem (t := t) (p := seedIndex k) (by rw [h.len]; omega)
  rw [h.seed_query clean hi seed a eq hist] at mem
  obtain ⟨i,lt,get⟩ := List.mem_iff_getElem.mp (hist.sub _ mem)
  have size := (Wire.seed_logged seed.source.1).1
  obtain ⟨x,y,hxy⟩ := entry.query
  have large : i < L.length := by rw [eq,List.length_append]; omega
  have get' : L[i].1 = Wire.seedQuery c := by simp only [eq,List.getElem_append_left lt,get]
  have present : ((tree k).pair 1 x y,Wire.seedRoot c) ∈ L := by
    rw [← Wire.seed_root seed.source.1]
    exact List.mem_iff_getElem.mpr ⟨j.val,j.isLt,hxy⟩
  have early := Wire.seed_before c size (capped_entry hist mem) clean ⟨i,large⟩ get' present
  rw [← Wire.seed_root seed.source.1] at early
  obtain ⟨z,hz,hget⟩ := List.mem_iff_getElem.mp early
  rw [List.length_take] at hz
  change z < min i L.length at hz
  rw [List.getElem_take] at hget
  have same := congrArg Fin.val (entry.unique ⟨z,by omega⟩ (congrArg Prod.snd hget))
  change z = j.val at same
  omega
theorem Trail.dataAt (h : Trail L v t m s) (clean : ¬FullBad L) (hi : seedIndex k+30 ≤ m)
    (seed : Seeded L k initial c u) (a : At L v (seedIndex k+30) u.st)
    (eq : L = pre ++ tail) (hist : History pre q t) (entry : RootEntry (tree k) L initial.1 j)
    {r : Nat} (cut : r = j.val+1) :
    Chain.dataAt pre t k = rowsBefore L k r initial.1 := by
  funext i
  unfold Chain.dataAt seedData rowsBefore
  rw [h.frozen clean hi seed a eq hist entry,h.rootAt clean hi seed a eq hist,cut]
end
end Packed674.Machine.Chain
end ScopePackedBEEPFrozen
section ScopePackedBEEPChallenge
namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Recovery
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000
noncomputable section
variable {L t : Log} {m p : Nat} {s : Digest} {v : Proof}
def digestAt (t : Log) (p : Nat) : Digest := (t.reverse[p]?.getD default).2
def pairAt (t : Log) (p : Nat) : FE2 × FE2 :=
  (val (digestAt t p),val (digestAt t (p+1)))
def challengesAt (t : Log) (p : Nat) :=
  Array.ofFn fun i : Fin 4 => pairAt t (p+delta i.val)
theorem Trail.digestAt (h : Trail L v t m s) (hi : p < m) {d : Digest}
    (a : fmAns (target v) zeroDL L p = some d) : Chain.digestAt t p = d := by
  obtain ⟨z,u,hz,hu⟩ := h.data p hi
  rw [Chain.digestAt,hz,Option.getD_some]
  exact Option.some.inj (hu.symm.trans a)
theorem Trail.pairAt (h : Trail L v t m s) (hi : p+1 < m) {ab : FE2 × FE2}
    (a : Queried L v p ab) : Chain.pairAt t p = ab := by
  obtain ⟨d,e,hd,he,ha,hb⟩ := a
  rw [Chain.pairAt,h.digestAt (by omega) hd,h.digestAt hi he]
  exact Prod.ext (FE2.toE2_injective ha) (FE2.toE2_injective hb)
theorem Trail.challengesAt (h : Trail L v t m s) (hi : p+17 ≤ m)
    {cs : Array (FE2 × FE2)} (a : Captured L v p cs) : Chain.challengesAt t p = cs := by
  apply Array.ext
  · rw [Chain.challengesAt,Array.size_ofFn,a.1]
  intro i _ hi'
  let j : Fin 4 := ⟨i,by rw [← a.1]; exact hi'⟩
  have small : delta j.val ≤ 15 := by generalize j = j'; fin_cases j' <;> decide
  have e := h.pairAt (p := p+delta j.val) (by omega) (a.2 j)
  simp only [Chain.challengesAt,Array.getElem_ofFn]
  exact e.trans (getElem!_pos cs i hi')
end
end Packed674.Machine.Chain
end ScopePackedBEEPChallenge
section ScopePackedBEEPFour
namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open BEEP Machine.Future Adaptive Adaptive.DensePruning LeanVM.Parameters Recovery Layer Polynomial Finset Wire
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
noncomputable section
structure Four where
  a : Round 4
  b : Round 3
  c : Round 2
  d : Round 0
def summary (b : Block) : Four := ⟨b.first,b.second,b.third,b.last⟩
def Four.eval (f : Four) (init : E2) :=
  let step := fun {n : Nat} (e : Round n) σ => e.data.next σ (e.a.toE2,e.b.toE2)
  step f.d (step f.c (step f.b (step f.a init)))
def Four.project (f : Four) (W : Weight) : PolyWeight :=
  (foldFn (foldFn (foldFn (foldFn W f.a.a.toE2) f.b.a.toE2) f.c.a.toE2)
    f.d.a.toE2).comp constantTuple
def blockLog (b : Block) (t : Log) : Log :=
  let go := fun {n : Nat} (r : Round n) t => trail r.segment.query t r.segment.draw
  go b.last (go b.third (go b.second (go b.first t)))
def replayFour (t : Log) (ss : List Packed674.Sample) : Four :=
  let d := behind 2 t
  let c := behind 4 d.2
  let b := behind 5 c.2
  let a := behind 6 b.2
  let r := BEEP.restore 0 ss a.1
  let s := BEEP.restore 1 (r.out ++ [r.fresh (BEEP.pending 1 b.1.query)]) b.1
  let u := BEEP.restore 2 (s.out ++ [s.fresh (BEEP.pending 2 c.1.query)]) c.1
  let v := BEEP.restore 3 (u.out ++ [u.fresh (BEEP.pending 3 d.1.query)]) d.1
  ⟨r,s,u,v⟩
variable {L t : Log} {k : Fin 3} {b : Block} {st : Wire.State} {c u : Cursor}
    {ss : Array Packed674.Sample} {y : FE2}
theorem replayFour_eq (layout : b.Layout L c u ss) :
    replayFour (blockLog b t) b.first.data.cs = summary b := by
  obtain ⟨i,j,l,ss₁,ss₂,ss₃,r₀,r₁,r₂,r₃,_,_,_,_,e₁,e₂,e₃⟩ := layout
  simp only [replayFour,blockLog,behind_trail,r₀.restores,r₁.decode.1,r₂.decode.1,r₃.decode.1,
    ← e₁,← e₂,← e₃,r₁.restores,r₂.restores,r₃.restores]
  rfl
theorem blockLog_history (layout : b.Layout L c u ss) (hist : History L b.first.segment.query t) :
    History L (digestBytes u.st) (blockLog b t) := by
  obtain ⟨i,j,l,ss₁,ss₂,ss₃,r₀,r₁,r₂,r₃,i16,j16,l16,_⟩ := layout
  have h₁ := r₁.later i16 (by decide) (prev := b.first.segment) r₀.finish hist
  have h₂ := r₂.later j16 (by decide) (prev := b.second.segment) r₁.finish h₁
  have h₃ := r₃.later l16 (by decide) (prev := b.third.segment) r₂.finish h₂
  have cap : (digestBytes u.st ++ ByteArray.empty).size ≤ queryCap := by
    rw [ByteArray.append_empty,show (digestBytes u.st).size = 32 from u.st.size_toArray]; decide
  simpa only [ByteArray.append_empty,blockLog] using r₃.finish.history h₃ cap (by decide)
end
end Packed674.Machine.Chain
end ScopePackedBEEPFour
section ScopePackedBEEPNextMessage
namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Recovery Layer
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
noncomputable section
variable {L t pre tail : Log} {m p : Nat} {s : Digest} {v : Proof} {q : ByteArray}
    {k l : Fin 3} {initial : Digest × Array Packed674.Sample} {c u : Wire.Cursor}
    {j : Fin L.length} {root : Digest} {b : Block} {st z : Wire.State} {e : Early}
def highAt (t : Log) (l : Fin 3) := (queryAt t (seedIndex l)).extract 32 96
theorem Trail.highAt (h : Trail L v t m s) (clean : ¬FullBad L) (hi : seedIndex l+30 ≤ m)
    {r : ByteArray} (seed : e.Seeds L k l st z c r)
    (a : At L v (seedIndex l+30) e.request.cursor.st)
    (eq : L = pre ++ tail) (hist : History pre q t) :
    Chain.highAt t l = e.high := by
  obtain ⟨i,w,fold,read,run,_⟩ := seed
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,empty,_⟩ := fold.layout
  obtain ⟨_,_,sz,hw⟩ := Wire.take_ok read
  have pen : w.pending = e.high := by rw [hw]; exact (congrArg (· ++ e.high) empty).trans ByteArray.empty_append
  have size : (digestBytes w.st).size = 32 := w.st.size_toArray
  rw [Chain.highAt,h.seed_query clean hi run a eq hist,Wire.seedQuery,
    ByteArray.extract_append_right_exact _ _ _ _ size.le,size,pen]
  change ((e.high ++ _) ++ _).extract 0 64 = _
  rw [ByteArray.extract_append_left_exact _ _ _ _ (by rw [ByteArray.size_append]; omega),
    ByteArray.extract_append_left_exact _ _ _ _ sz.ge,← sz,ByteArray.extract_zero_size]
def messageAt (k : Fin 3) (x : Position k → Word) (pre t : Log) : Tup E2 4 :=
  BEEP.select x (dataAt pre t k) (samplesAt t (seedIndex k)).toList
attribute [local irreducible] BEEP.select rowsBefore samplesAt dataAt
theorem Trail.messageAt (h : Trail L v t m s) (clean : ¬FullBad L) (hi : seedIndex k+30 ≤ m)
    (seed : Seeded L k initial c u) (a : At L v (seedIndex k+30) u.st)
    (eq : L = pre ++ tail) (hist : History pre q t) (entry : RootEntry (tree k) L initial.1 j)
    {r : Nat} (cut : r = j.val+1)
    (x : Position k → Word) (samples : Chain.samplesAt t (seedIndex k) = initial.2) :
    Chain.messageAt k x pre t = BEEP.select x (rowsBefore L k r initial.1) initial.2.toList := by
  rw [Chain.messageAt,h.dataAt clean hi seed a eq hist entry cut,samples]
end
end Packed674.Machine.Chain
end ScopePackedBEEPNextMessage
section ScopePackedBEEPPositions
namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Recovery Layer Polynomial Finset Wire
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
noncomputable section
variable {L t : Log} {p n m : Nat} {s : Digest} {v : Proof} {l : Layer} {a d : Digest}
    {nonce : ByteArray} {ps out : List Nat}
def morePos (l : Layer) : {n : Nat} → Draw n → List Nat → List Nat
  | 0,_,ps => ps.take l.draws
  | _+1,x,ps => morePos l (Fin.tail x) (ps ++ l.positions ⟨(x 0).toArray⟩ 6)
def drawPos (l : Layer) (x : Draw (l.extra+1)) :=
  let b := digestBytes (x 0)
  morePos l (Fin.tail x) (l.positions (b.extract 0 16 ++ b.extract 24 32) 4)
theorem expand_pos (h : (l.expand n a ps).runLog L = some (out,d)) :
    ∃ x : Draw n, Finish L (digestBytes a) d x ∧ morePos l x ps = out := by
  induction n generalizing a ps with
  | zero =>
    simp [Layer.expand,OProg.runLog] at h
    exact ⟨fun i => Fin.elim0 i,by rw [Finish,h.2],h.1⟩
  | succ n ih =>
    rw [Layer.expand] at h
    obtain ⟨b,hb,hr⟩ := Layer.query_inv h
    obtain ⟨x,fin,eq⟩ := ih hr
    refine ⟨consDraw b x,finish_cons hb fin,?_⟩
    rw [morePos,consDraw,Fin.cons_zero,Fin.tail_cons]
    exact eq
theorem draw_pos (h : (l.draw a nonce).runLog L = some (some (ps,d))) :
    ∃ x : Draw (l.extra+1), Finish L (digestBytes a ++ nonce) d x ∧ drawPos l x = ps := by
  unfold Layer.draw at h
  split at h
  · obtain ⟨b,hb,hr⟩ := Layer.query_inv h
    dsimp only at hr
    split at hr
    · obtain ⟨r,he,hr⟩ := bind_inv hr
      change some (some r) = some (some (ps,d)) at hr
      cases hr
      obtain ⟨x,fin,eq⟩ := expand_pos he
      refine ⟨consDraw b x,finish_cons hb fin,?_⟩
      simp only [drawPos,consDraw,Fin.cons_zero,Fin.tail_cons]
      exact eq
    · cases hr
  · cases h
def positionsAt (t : Log) (p : Nat) (l : Layer) := drawPos l (drawsAt t p (l.extra+1))
theorem Trail.positionsAt (h : Trail L v t m s) (clean : ¬FullBad L) (hi : p+(l.extra+1) ≤ m)
    (endAt : At L v (p+(l.extra+1)) d) (run : (l.draw a nonce).runLog L = some (some (ps,d))) :
    Chain.positionsAt t p l = ps := by
  obtain ⟨x,fin,eq⟩ := draw_pos run
  rw [Chain.positionsAt,h.drawsAt clean fin endAt hi,eq]
end
end Packed674.Machine.Chain
end ScopePackedBEEPPositions
section ScopePackedBEEPRows
namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Recovery Layer Polynomial Finset Wire
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
noncomputable section
variable {L : Log} {k : Fin 3} {l : Layer} {root : Digest} {cs : Array (FE2 × FE2)}
    {poly : Array FE2} {c t : Cursor} {ps : List Nat} {rows out : Array Packed674.Sample}
def rowInputs (x : Position k → Word) (cs : Array (FE2 × FE2)) :
    List Nat → ByteArray → Array Packed674.Sample → Array Packed674.Sample
  | [],_,rs => rs
  | p::rest,v,rs =>
      let point := if hp : p < domainSize k then (x ⟨p,hp⟩).toNat else 0
      rowInputs x cs rest (v.extract 256 (256+rest.length*256)) (collect (tree k) cs point (v.extract 0 256) rs)
theorem early_row {x : Nat} {row : ByteArray} (early : (l == .last) = false)
    (h : readRow l cs poly x c = some (row,t)) : row = c.pi.extract c.k (c.k+256) := by
  simp only [Wire.readRow,early,Bool.false_eq_true,ite_false,guard,bind,Option.bind_eq_some_iff] at h
  split at h <;> simp_all
theorem row_slices (π : Proof) (p n : Nat) :
    let v := π.extract p (p+(n+1)*256)
    v.extract 0 256 = π.extract p (p+256) ∧ v.extract 256 (256+n*256) = π.extract (p+256) (p+256+n*256) := by
  dsimp only
  constructor
  · rw [ByteArray.extract_extract,Nat.add_zero,Nat.min_eq_left (by omega)]
  · rw [ByteArray.extract_extract]
    congr 1; omega
theorem rowInputs_eq (x : Position k → Word) (early : (tree k == .last) = false)
    (consistent : ∀ j : Position k, ∀ z, ((tree k).point j.val).runLog L = some z → z = (x j).toNat)
    (ev : Evidence (tree k) root L cs poly ps c rows out) :
    rowInputs x cs ps (c.pi.extract c.k (c.k+ps.length*256)) rows = out := by
  induction ev with
  | done => rfl
  | @step p ps c rows out y row u read raw op rest ih =>
    have hp : p < domainSize k := lt_of_lt_of_eq op.1 (by fin_cases k <;> decide)
    have hy := consistent ⟨p,hp⟩ _ read
    have hr := early_row early raw
    have pos := (readRow_offsets raw).1
    rw [rowBytes,early,ite_eq_right (by decide : ¬ false = true)] at pos
    obtain ⟨a,b⟩ := row_slices c.pi c.k ps.length
    rw [rowInputs,List.length_cons,a,b,dite_eq_left hp,← hy,← hr]
    rw [(readRow_state raw).2,pos] at ih
    exact ih
end
end Packed674.Machine.Chain
end ScopePackedBEEPRows
section ScopePackedBEEPDrawSites
namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Recovery Layer Polynomial Finset
open PackedTable Table
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
noncomputable section
abbrev Extras := Fin 3 → Log → Digest → Finset Nat
abbrev DrawPoly := Log → Log → E2[X]
def drawPast (k : Fin 3) (t : Log) : Log := if k = 2 then t.tail else t
def drawSpan (k : Fin 3) : Nat := if k = 2 then 326 else drawIndex k
def drawTest (k : Fin 3) (x : Position k → Word) (extra : Extras) (poly : DrawPoly) : Dispatch :=
  fun pre _ t =>
    let past := drawPast k t
    let root := rootAt past k
    let pre₀ := frozenPrefix pre root
    let cs := challengesAt past (blockIndex k)
    Test.positionsMc (tree k) pre ((sites k pre₀ root x cs (poly pre t)).image Fin.val ∪ extra k pre root)
structure DrawHistory (L : Log) (v : Proof) (k : Fin 3) (req : Request) (t : Log) : Prop where
  hist : History L req.query t
  len : t.length = drawIndex k
  past : ∃ s, Trail L v (drawPast k t) (drawSpan k) s
  prev : ∀ pre, History pre req.query t → ∃ q, History pre q (drawPast k t)
variable {L t : Log} {v π : Proof} {k : Fin 3} {req : Request} {u : Assignment keys}
    {initial : Digest × Array Packed674.Sample} {c w : Wire.Cursor} {j : Fin L.length}
def drawPrefix (L : Log) (req : Request) : Log :=
  L.takeWhile (fun e => decide (e.1 ≠ req.query))
theorem drawPrefix_eq {pre tail : Log} {a : Digest} (clean : ¬FullBad L)
    (eq : L = (pre ++ [(req.query,a)]) ++ tail) : drawPrefix L req = pre := by
  have nd : (L.map Prod.fst).Nodup := of_not_not fun h => clean (.inl h)
  rw [eq,List.append_assoc,List.map_append,List.nodup_append] at nd
  have absent : req.query ∉ pre.map Prod.fst := fun mem => nd.2.2 _ mem req.query (by simp) rfl
  have aux (xs : Log) (miss : req.query ∉ xs.map Prod.fst) :
      drawPrefix (xs ++ (req.query,a)::tail) req = xs := by
    induction xs with
    | nil => simp [drawPrefix]
    | cons hd tl ih =>
      have ne : hd.1 ≠ req.query := by intro e; exact miss (by simp [e])
      have rest := ih (fun m => miss (by simp [m]))
      simpa [drawPrefix,ne] using congrArg (List.cons hd) rest
  rw [eq,List.append_assoc]
  exact aux pre absent
def PositionsAssigned (k : Fin 3) (L : Log) (req : Request) (plan : Future.Plan)
    (pre₀ : Log) (root : Digest) (x : Position k → Word) (cs : Array (FE2 × FE2))
    (P : E2[X]) (extra : Extras) :=
  ∀ pre a tail, L = (pre ++ [(req.query,a)]) ++ tail →
    pre ≠ [] ∧ plan.issue pre req.query =
      Future.testMc (tree k) (Binding.truncHitWeight (tree k).idx (drawPrefix L req))
        ((sites k pre₀ root x cs P).image Fin.val ∪ extra k (drawPrefix L req) root)
theorem draw_late (k : Fin 3) : seedIndex k + 30 ≤ drawSpan k ∧ blockIndex k + 17 ≤ drawSpan k := by
  fin_cases k <;> decide
attribute [local irreducible] sites rootAt challengesAt frozenPrefix Routing.issue
theorem DrawHistory.assigned (h : DrawHistory L v k req t) (clean : ¬FullBad L)
    (r : Routing u) (i : Fin (maskLimit u)) (extra : Extras) (poly : DrawPoly)
    (post : r.draw k = drawTest k (coordinates u k) extra poly)
    (seed : Seeded L k initial c w) (a : At L v (seedIndex k+30) w.st)
    (entry : RootEntry (tree k) L initial.1 j)
    {cs : Array (FE2 × FE2)} (cap : Captured L v (blockIndex k) cs) (P : E2[X])
    (fixed : ∀ pre tail, L = pre ++ tail → History pre req.query t → poly pre t = P) :
    PositionsAssigned k L req (Machine.schedule (demands (r.issue i))) (L.take (j.val+1))
      initial.1 (coordinates u k) cs P extra := by
  intro pre d tail eq
  rw [drawPrefix_eq clean eq]
  obtain ⟨ne,issue⟩ := h.hist.issued clean (r.issue i) eq (by
    rw [Request.query,ByteArray.size_append,
      show (digestBytes req.state).size = 32 from req.state.size_toArray,Request.nonce,ByteArray.size_extract]
    intro hm
    have := hm.gt_request
    omega)
  obtain ⟨s,tr⟩ := h.past
  have hist := h.hist.prefix clean eq
  obtain ⟨q,hq⟩ := h.prev pre hist
  rw [List.append_assoc] at eq
  have hp := fixed _ _ eq hist
  have hr := tr.rootAt clean (draw_late k).1 seed a eq hq
  have hf := tr.frozen clean (draw_late k).1 seed a eq hq entry
  have hc := tr.challengesAt (draw_late k).2 cap
  rw [hr] at hf
  refine ⟨ne,issue.trans ?_⟩
  rw [r.hit i (.draw k) _ _ _ h.len]
  change (r.draw k pre req.query t).run = _
  rw [post]
  simp only [drawTest,hp,hf,hr,hc,Test.positionsMc]
end
end Packed674.Machine.Chain
end ScopePackedBEEPDrawSites
section ScopePackedHistoryWeight
namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Adaptive.DensePruning PackedTable Table BEEP LeanVM.Parameters Chain
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
def firstWeightAt (t : Log) : Weight × E2 :=
  if h : ∃ cl, FrontData t t.length cl then
    let r := Wire.fieldOf (Chain.digestAt t 203)
    (frontWeight (frontWord h.choose) r, firstBatch h.choose.v.toE2 ((queryAt t 203).extract 32 80) r)
  else (0,0)
def layerBase {u : Assignment keys} (i : Fin (maskLimit u)) (k : Fin 3)
    (input : Log → Weight × E2) : Base (coordinates u k) := fun pre _ t =>
  let x := coordinates u k
  let R := if hr : ¬ Repeats 16 x then chartAt u k i hr else ∅
  initialLayer k x (dataAt pre t k) (input t).1 (input t).2 (samplesAt t (seedIndex k)).toList R
namespace Packet
variable {a : Packet} {L t : Log} {π : Proof} {n : Nat} {s : Digest} {q : ByteArray}
theorem Valid.seeded (h : a.Valid L π) :
    Seeded L 0 a.initial {pi := π,st := a.st,k := Front.packedSize} a.u :=
  ⟨⟨h.seed,h.anchored⟩⟩
theorem Valid.mix_at (h : a.Valid L π) (tr : Trail L (a.tape π) t n s) (hi : 204 ≤ n)
    (hist : History L q t) :
    queryAt t 203 = (groupSeg a.exec.u a.exec.v).query ∧
    Wire.fieldOf (Chain.digestAt t 203) = a.eq.lambda.toE2 := by
  obtain ⟨z,d,get,ans⟩ := tr.data 203 hi
  have eq : d = a.exec.v.st := Option.some.inj (ans.symm.trans h.hist.first.state.answer)
  have mem := hist.sub _ (List.mem_reverse.mp (List.mem_iff_getElem?.mpr ⟨203,get⟩))
  obtain ⟨_,read,_,field,_⟩ := Wire.group_ok h.run.mix
  have nd : (L.map Prod.snd).Nodup := of_not_not fun bad => h.clean (.inr (.inl bad))
  rw [queryAt,Chain.digestAt,get,Option.getD_some]
  exact ⟨congrArg Prod.fst (List.inj_on_of_nodup_map nd mem read eq),
    (congrArg Wire.fieldOf eq).trans field⟩
theorem Valid.weight_at (h : a.Valid L π) (tr : Trail L (a.tape π) t n s) (hi : 204 ≤ n)
    (hist : History L q t) : firstWeightAt t = (a.weight,a.start.2.1.toE2) := by
  have fd : FrontData t t.length a.cl := by rw [tr.len]; exact h.frontData tr hist
  have ex : ∃ cl, FrontData t t.length cl := ⟨a.cl,fd⟩
  obtain ⟨query,field⟩ := h.mix_at tr hi hist
  rw [firstWeightAt,dite_eq_left ex,ex.choose_spec.unique fd (by rw [tr.len]; omega),query,field,
    h.mix_query.2]
  exact Prod.ext rfl (initialBatch a.cl.v a.exec.answers a.eq.lambda).symm
end Packet
end
end Packed674.Machine
end ScopePackedHistoryWeight
section ScopePackedBEEPGridDispatch
namespace Packed674.BEEP.Grid
open RecursionFast Lvm Lvm.FS Lvm.Replay LeanVM.Parameters Lvm6 Lvm6.Balanced
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.EndToEnd.Front Adaptive Machine Machine.Future
open PackedTable Table Chain Lvm6.V Lvm6.Subfield32.Snd
open scoped NNReal ENNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 10000
noncomputable section
def atoms : V.Item → List Nat
  | .E k => List.replicate k 16
  | .K k => List.replicate k 8
  | .G _ => [8,0]
  | .D k => List.replicate k 0
  | .B => [0]
  | _ => []
abbrev Group := List Nat × Nat
def addAtom (w : Nat) (groups : List Group) : List Group :=
  match groups with
  | [] => if w = 0 then [([],0)] else []
  | (rs,n)::gs =>
    if w = 0 then
      if rs.isEmpty then ([],n+1)::gs else ([],0)::groups
    else (w::rs,n)::gs
def groups : List Group := (Front.schedule.flatMap atoms).foldr addAtom []
def reads : List Nat → List UInt8 → List Ev
  | [],_ => []
  | w::ws,xs => .read (eOfBytes (xs.take w)) :: reads ws (xs.drop w)
def parse (test : List Ev → Nat → Test) : List Group → List Ev → Nat → Log → ByteArray → Test
  | [],_,_,_,_ => .skip
  | (rs,n)::gs,h,k,xs,q =>
    let h' := h ++ reads rs ((bl (xs.headD (q,default)).1).drop k)
    if xs.isEmpty then test h' n
    else parse test gs (h' ++ (xs.take (n+1)).map fun p => Ev.sample (chalOf p.2)) 32 (xs.drop (n+1)) q
def choose (x : Hdr) (s : Stack) : List Ev → Nat → Test :=
  if hs : Packed674.Unified.Terminal.liveOk = true then
    if low : IsLowB s then sampleTest (gridSpec x s low hs) else fun _ _ => .skip
  else fun _ _ => .skip
def header (t : Log) : Hdr :=
  hdrView P17B (bl ((queryAt t 1).extract 32 872))
def selected (u : Assignment keys) (pre t : Log) (q : ByteArray) : Stack :=
  stackOf (stackPacked (messageAt 0 (coordinates u 0) pre ((q,default)::t)))
def dispatch (u : Assignment keys) : Dispatch := fun pre q t =>
  parse (choose (header t) (Packed674.Machine.Sparse.logical (selected u pre t q))) groups [] 128 (t.reverse.drop 32) q
end
end Packed674.BEEP.Grid
end ScopePackedBEEPGridDispatch
section ScopePackedBEEPRowsAt
namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Recovery Layer Polynomial Finset Wire
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
noncomputable section
def absorbed (q : ByteArray) := q.extract 32 (q.size-8)
theorem absorbed_group {L : Log} {c t : Cursor} {price : Nat} {r : FE2}
    (h : Success L (Wire.group price) c r t) : absorbed (groupSeg c t).query = c.pending := by
  have hn := (group_ok h).1
  have hs : (digestBytes c.st).size = 32 := c.st.size_toArray
  have sz : (c.pi.extract c.k (c.k+8)).size = 8 := by rw [ByteArray.size_extract]; omega
  simp only [absorbed,groupSeg,ByteArray.size_append,hs,sz]
  rw [ByteArray.extract_append_right_exact _ _ _ _ hs.le,hs,Nat.sub_self,
    show 32+(c.pending.size+8)-8-32 = c.pending.size by omega,
    ByteArray.extract_append_left_exact _ _ _ _ le_rfl,ByteArray.extract_zero_size]
variable {L t : Log} {p m : Nat} {k : Fin 3} {s : Digest} {v : Proof}
    {st z : Wire.State} {c w : Cursor} {e : Early}
def rowsAt (k : Fin 3) (x : Position k → Word) (q : ByteArray) (t : Log) :=
  rowInputs x (challengesAt t (blockIndex k)) (positionsAt t (drawIndex k) (tree k)) (absorbed q) #[]
theorem Trail.rowsAt (h : Trail L v t m s) (clean : ¬FullBad L)
    (x : Position k → Word) (early : (tree k == .last) = false)
    (consistent : ∀ j : Position k, ∀ z, ((tree k).point j.val).runLog L = some z → z = (x j).toNat)
    (cap : Captured L v (blockIndex k) e.block.challenges)
    (late : blockIndex k+17 ≤ m) (afterDraw : drawIndex k+((tree k).extra+1) ≤ m)
    (endAt : At L v (drawIndex k+((tree k).extra+1)) e.groupStart.st)
    (run : EarlyRun L k st z c w e) :
    Chain.rowsAt k x (groupSeg e.groupStart w).query t = e.rows := by
  obtain ⟨n,auth⟩ := run.authLink
  obtain ⟨_,_,_,d,ps,u,_,draw,len,uk,up,ev⟩ := auth_rows auth run.auth.anchor
  obtain ⟨pos,buf⟩ := auth_offsets auth
  rw [rowBytes,early,ite_eq_right (by decide : ¬ false = true)] at pos
  rw [early,ite_eq_right (by decide : ¬ false = true),pos] at buf
  have read := rowInputs_eq x early consistent ev
  rw [up,uk,len] at read
  rw [Chain.rowsAt,h.challengesAt late cap,h.positionsAt clean afterDraw endAt draw,
    absorbed_group run.group,buf]
  exact read
end
end Packed674.Machine.Chain
end ScopePackedBEEPRowsAt
section ScopePackedBEEPDrawHistory
namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Recovery Layer Polynomial Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
noncomputable section
variable {L t : Log} {v π front : Proof} {k : Fin 3} {req : Request}
theorem nonce_cap (req : Request) : req.query.size ≤ queryCap := by
  rw [Request.query,ByteArray.size_append,
    show (digestBytes req.state).size = 32 from req.state.size_toArray,Request.nonce,ByteArray.size_extract]
  unfold queryCap
  omega
theorem early_draw_history (ne : k ≠ 2) (a : At L v (drawIndex k) req.state)
    (ver : (piece v (span 1)).data.getD 7 0 = 3) : ∃ t, DrawHistory L v k req t := by
  obtain ⟨t,h,tr⟩ := a.trail_for (by fin_cases k <;> decide) ver req.nonce (nonce_cap req)
  refine ⟨t,h,tr.len,⟨req.state,?_⟩,?_⟩
  · rw [drawPast,drawSpan,ite_eq_right ne,ite_eq_right ne]; exact tr
  · intro pre prev
    rw [drawPast,ite_eq_right ne]
    exact ⟨_,prev⟩
def terminalAt (t : Log) : Array FE2 :=
  let q := (t.head?.getD default).1
  Array.ofFn fun i : Fin 132 => readE (q.extract 32 (32+2112)) (16*i.val)
theorem history_tail {q : ByteArray} {pair : ByteArray × Digest} (h : History L q (pair::t))
    (ne : t ≠ []) : ∃ z, History L z t := by
  cases h with
  | start => contradiction
  | next past _ _ => exact ⟨_,past⟩
theorem final_draw_history {st z : Wire.State} {b : Block} {c w : Wire.Cursor}
    (h : View π front v) (run : FinalRun L st z c w b req)
    (a : CursorAt L v π 309 15224 0 c)
    (ver : (piece v (span 1)).data.getD 7 0 = 3) :
    ∃ t, DrawHistory L v 2 req t ∧ terminalAt t = z.2.2.2.2.2 := by
  obtain ⟨ss,u,high,fold,read,poly⟩ := run.terminalLink
  obtain ⟨_,endFold⟩ := folds_trace h fold.run (by decide) (by decide) schedule_fit.last a
  obtain ⟨_,_,len,eq⟩ := Wire.take_ok read
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,empty,_⟩ := fold.layout
  have pen : req.cursor.pending = high := by
    rw [eq]; exact (congrArg (· ++ high) empty).trans ByteArray.empty_append
  obtain ⟨rows,au⟩ := run.auth
  have atEnd : At L v 326 req.cursor.st := by rw [eq]; exact endFold.state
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
  · simp only [terminalAt,pair,List.head?_cons,Option.getD_some,pen,poly,
      ByteArray.extract_append_right_exact _ _ _ _ size.le,size]
    have slice : high.extract 0 2112 = high := by rw [← len,ByteArray.extract_zero_size]
    exact congrArg (fun x => Array.ofFn fun i : Fin 132 => readE x (16*i.val)) slice
end
end Packed674.Machine.Chain
end ScopePackedBEEPDrawHistory
end
section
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
end
