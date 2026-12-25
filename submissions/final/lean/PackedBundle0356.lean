import SparseHolds
import PackedBundle0354
import PackedNodeReplay
import Lvm6VBRing
import PackedBundle0348
import PackedBundle0341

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
  if h : ∃ cl, Chain.FrontData t 211 cl then firstTest (msg pre t) q h.choose else Test.skip

namespace Packet
variable {a : Packet} {L : Log} {π : Proof}

theorem target_separate {v : Proof} (hv : 18264 ≤ v.size) {p : Nat} (hp : 0 < p) (s : Digest) :
    (Chain.target v p s).size ≠ 69 ∧ (Chain.target v p s).size ≠ 261 := by
  obtain ⟨_,div,cap⟩ := Chain.span_valid p
  rw [Chain.target,ite_eq_right hp.ne',ByteArray.size_append,
    show (digestBytes s).size = 32 from s.size_toArray,Chain.piece,ByteArray.size_extract]
  omega

theorem Valid.mix_query (h : a.Valid L π) :
    let q := (groupSeg a.exec.u a.exec.v).query
    q = Chain.target (a.tape π) 211 a.last.st ∧ q.extract 32 80 = a.exec.answers := by
  obtain ⟨_,fp,kp,_⟩ := Wire.seed_run h.seed h.anchored
  change a.u.k = 6344 at kp
  change a.u.pi = π at fp
  obtain ⟨_,content,_,hu⟩ := Wire.take_ok h.run.answers
  have empty : a.last.buf = .empty := by simpa [ByteArray.isEmpty] using h.empty
  have head : (groupSeg a.exec.u a.exec.v).query =
      digestBytes a.last.st ++ π.extract 6344 6400 := by
    simp only [groupSeg,hu,content,empty,ByteArray.empty_append,kp,fp,ByteArray.extract_append_extract,
      Nat.min_eq_left (by decide : 6344 ≤ 6344+48),
      Nat.max_eq_right (by decide : 6344+48 ≤ 6344+48+8)]
  dsimp only
  rw [head]
  constructor
  · rw [Chain.target,ite_eq_right (by decide),Chain.schedule_fit.mix]
    exact congrArg (digestBytes a.last.st ++ ·) (Chain.on_disk h.view 6344 56 (by decide) (by decide)).symm
  · have size : (digestBytes a.last.st).size = 32 := a.last.st.size_toArray
    rw [ByteArray.extract_append_right_exact _ _ _ _ size.le,size,ByteArray.extract_extract,content]
    simp only [kp,fp]; rfl

attribute [local irreducible] mixLoss frontWord groupSeg Chain.target Routing.issue
theorem first_post {u : Assignment keys} (r : Routing u) (i : Fin (maskLimit u))
    {msg : Log → Log → Tup E2 4} (route : r.mix 0 = firstMix msg)
    {t pre : Log} {q : ByteArray} {cl : FClaim} {T : Tup E2 4} {v : ByteArray}
    (len : t.length = 211) (data : Chain.FrontData t 211 cl)
    (e : msg pre t = T) (eq : q.extract 32 80 = v) :
    r.issue i pre q t = Test.fields 4 (mixLoss T (frontWord cl) cl.v.toE2 v)
      (mixLoss_price T (frontWord cl) cl.v.toE2 v) := by
  subst v T
  have ex : ∃ c, Chain.FrontData t 211 c := ⟨cl,data⟩
  have slot : t.length = (Charge.mix 0).index := len.trans (by decide)
  exact (r.hit i (.mix 0) pre q t slot).trans (by
    change r.mix 0 pre q t = _
    rw [route,firstMix,dite_eq_left ex,ex.choose_spec.unique data le_rfl]
    rfl)

theorem Valid.first_assigned (h : a.Valid L π)
    {u : Assignment keys} (r : Routing u) (i : Fin (maskLimit u))
    (msg : Log → Log → Tup E2 4) (route : r.mix 0 = firstMix msg) (T : Tup E2 4)
    (chosen : ∀ pre tail t, L = pre ++ tail → History pre (groupSeg a.exec.u a.exec.v).query t →
      Chain.Trail L (a.tape π) t 211 a.last.st → msg pre t = T) :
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
    (buf : u.pending = π.extract 6248 6344) :
    Chain.samplesAt t 2 = initial.2 :=
  by
    have hp : seedIndex 0 = 2 := rfl
    have hs : sampleOffset 0 = 6248 := rfl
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
def drawSpan (k : Fin 3) : Nat := if k = 2 then 334 else drawIndex k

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

-- Collision exceptions are known when the draw starts. The row data
-- must remain fixed at the earlier root commitment.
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

def PositionsAssigned (k : Fin 3) (L : Log) (req : Request) (plan : Plan)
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
    let r := Wire.fieldOf (Chain.digestAt t 211)
    (frontWeight (frontWord h.choose) r, firstBatch h.choose.v.toE2 ((queryAt t 211).extract 32 80) r)
  else (0,0)

def messageAt {k : Fin 3} (x : Position k → Word) (pre t : Log) :=
  BEEP.select x (dataAt pre t k) (samplesAt t (seedIndex k)).toList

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

theorem Valid.mix_at (h : a.Valid L π) (tr : Trail L (a.tape π) t n s) (hi : 212 ≤ n)
    (hist : History L q t) :
    queryAt t 211 = (groupSeg a.exec.u a.exec.v).query ∧
    Wire.fieldOf (Chain.digestAt t 211) = a.eq.lambda.toE2 := by
  obtain ⟨z,d,get,ans⟩ := tr.data 211 hi
  have eq : d = a.exec.v.st := Option.some.inj (ans.symm.trans h.hist.first.state.answer)
  have mem := hist.sub _ (List.mem_reverse.mp (List.mem_iff_getElem?.mpr ⟨211,get⟩))
  obtain ⟨_,read,_,field,_⟩ := Wire.group_ok h.run.mix
  have nd : (L.map Prod.snd).Nodup := of_not_not fun bad => h.clean (.inr (.inl bad))
  rw [queryAt,Chain.digestAt,get,Option.getD_some]
  exact ⟨congrArg Prod.fst (List.inj_on_of_nodup_map nd mem read eq),
    (congrArg Wire.fieldOf eq).trans field⟩

theorem Valid.weight_at (h : a.Valid L π) (tr : Trail L (a.tape π) t n s) (hi : 212 ≤ n)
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
    (a : CursorAt L v π 317 15632 0 c)
    (ver : (piece v (span 1)).data.getD 7 0 = 3) :
    ∃ t, DrawHistory L v 2 req t ∧ terminalAt t = z.2.2.2.2.2 := by
  obtain ⟨ss,u,high,fold,read,poly⟩ := run.terminalLink
  obtain ⟨_,endFold⟩ := folds_trace h fold.run (by decide) (by decide) schedule_fit.last a
  obtain ⟨_,_,len,eq⟩ := Wire.take_ok read
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,empty,_⟩ := fold.layout
  have pen : req.cursor.pending = high := by
    rw [eq]; exact (congrArg (· ++ high) empty).trans ByteArray.empty_append
  obtain ⟨rows,au⟩ := run.auth
  have atEnd : At L v 334 req.cursor.st := by rw [eq]; exact endFold.state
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
