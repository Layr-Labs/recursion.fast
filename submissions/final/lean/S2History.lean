import S2Block
import S2Outside
import S2Run

/-! ## S2History: 2-layer (`S2`, `schedule2L` len `248`, `13,056 B` virtual prefix) replay view,
front/fold/bridge route tracking, `HistoryAt2L`, `Bytes2L`, `Executed2L`, `Trail2L`,
`TrialFrozenRoot2L`, `Roots2L`, and `later_small2L`. -/

namespace Packed674.S2.History2L
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.V Lvm6.CompactB Lvm6.Balanced
open LeanVM.Parameters Packed674 Packed674.Wire Packed674.BEEP
open Packed674.Machine Packed674.Machine.Future
open Packed674.Machine.Chain (Span first_match piece piece_empty queryAt queryAt_mem)
open Packed674.S2 Packed674.S2.Layer2L Packed674.S2.TrialReader2L Packed674.S2.TrialDraw2L
open Packed674.S2.Recover10 Packed674.S2.Verifier2L Packed674.S2.Replay2L
open Packed674.S2.Prefix2L Packed674.S2.Pipeline2L
open Packed674.S2.SharedChain2L Packed674.S2.JointInput2L Packed674.S2.PolyLog2L
open Packed674.S2.Root2L Packed674.S2.Run2L Packed674.S2.Outside2L
open Packed674.S2.Accepted2L Packed674.S2.Exec2L Packed674.S2.JointDomain2L
open Packed674.S2.Projection2L
open Lvm6.Balanced.Adaptive.DensePruning Lvm6.Subfield32.Fast
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000

local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind

/-! ### 1. `View2L` and virtual prefix slice lemmas -/

structure View2L (π front v : Proof) : Prop where
  hp : 12368 ≤ π.size
  hf : front.size = 4552
  header : v.extract 0 56 = (front.extract 0 120).extract 0 56
  seed : ∀ a b, 3864 ≤ a → a ≤ b → b ≤ 4000 →
    v.extract (a - 3744) (b - 3744) = π.extract a b
  body : ∀ a b, 120 ≤ a → a ≤ b → b ≤ 4552 →
    v.extract (a + 136) (b + 136) = front.extract a b
  disk : ∀ a b, 4000 ≤ a → a ≤ b → b ≤ 12368 →
    v.extract (a + 688) (b + 688) = π.extract a b

theorem extract_inside2L (π : Proof) (a b x y : Nat) (h1 : a ≤ x) (h2 : x ≤ y) (h3 : y ≤ b)
    (_h4 : b ≤ π.size) : (π.extract a b).extract (x - a) (y - a) = π.extract x y := by
  rw [ByteArray.extract_extract, Nat.add_sub_of_le h1, Nat.add_sub_of_le (h1.trans h2),
      Nat.min_eq_left h3]

theorem virtualPrefix2L_size {π front : Proof} (hp : 12368 ≤ π.size) (hf : front.size = 4552) :
    (logicalPrefix2L π front).size = 13056 := by
  simp only [logicalPrefix2L, ByteArray.size_append, ByteArray.size_extract]
  change _ + 64 + _ + _ + _ = _
  omega

theorem virtual_view2L {π front : Proof} (hp : 12368 ≤ π.size) (hf : front.size = 4552) :
    View2L π front (logicalPrefix2L π front) := by
  let a := front.extract 0 56 ++ ByteArray.mk (Array.replicate 64 0)
  let b := π.extract 3864 4000
  let c := front.extract 120 4552
  let d := π.extract 4000 12368
  have ha : a.size = 120 := by
    unfold a; rw [ByteArray.size_append, ByteArray.size_extract]; change _ + 64 = _; omega
  have hb : (a ++ b).size = 256 := by
    unfold b; rw [ByteArray.size_append, ha, ByteArray.size_extract]; omega
  have hc : (a ++ b ++ c).size = 4688 := by
    unfold c; rw [ByteArray.size_append, hb, ByteArray.size_extract]; omega
  change View2L π front (a ++ b ++ c ++ d)
  refine ⟨hp, hf, ?_, ?_, ?_, ?_⟩
  · rw [ByteArray.extract_append_left_exact _ _ _ _ (by omega),
        ByteArray.extract_append_left_exact _ _ _ _ (by omega),
        ByteArray.extract_append_left_exact _ _ _ _ (by omega)]
    have n : (front.extract 0 56).size = 56 := by rw [ByteArray.size_extract]; omega
    unfold a
    rw [ByteArray.extract_append_left_exact _ _ _ _ n.ge,
        ByteArray.extract_extract, ByteArray.extract_extract]
    rfl
  · intro x y lo xy hi
    rw [ByteArray.extract_append_left_exact _ _ _ _ (by omega),
        ByteArray.extract_append_left_exact _ _ _ _ (by omega),
        ByteArray.extract_append_right_exact _ _ _ _ (by omega), ha,
        show x - 3744 - 120 = x - 3864 by omega, show y - 3744 - 120 = y - 3864 by omega]
    exact extract_inside2L π _ _ _ _ lo xy hi (by omega)
  · intro x y lo xy hi
    rw [ByteArray.extract_append_left_exact _ _ _ _ (by omega),
        ByteArray.extract_append_right_exact _ _ _ _ (by omega), hb,
        show x + 136 - 256 = x - 120 by omega, show y + 136 - 256 = y - 120 by omega]
    exact extract_inside2L front _ _ _ _ lo xy hi (by omega)
  · intro x y lo xy hi
    rw [ByteArray.extract_append_right_exact _ _ _ _ (by omega), hc,
        show x + 688 - 4688 = x - 4000 by omega, show y + 688 - 4688 = y - 4000 by omega]
    exact extract_inside2L π _ _ _ _ lo xy hi (by omega)

theorem on_disk2L {π front v : Proof} (h : View2L π front v) (a n : Nat)
    (lo : 4000 ≤ a) (hi : a + n ≤ 12368) :
    piece v (a + 688, n) = π.extract a (a + n) := by
  dsimp only [piece]
  rw [show a + 688 + n = a + n + 688 by omega, h.disk _ _ lo (by omega) hi]

/-! ### 2. `Fits2L`, `At2L`, `Route2L`, `Buffered2L`, `front_route2L`, `schedule2L_fit` -/

def Fits2L (p : Nat) (xs : List Span) : Prop :=
  ∀ i m, xs[i]? = some m → span2L (p + i) = m

theorem Fits2L.left {p : Nat} {xs ys : List Span} (h : Fits2L p (xs ++ ys)) : Fits2L p xs := by
  intro i m hi
  apply h
  rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1]

theorem Fits2L.right {p : Nat} {xs ys : List Span} (h : Fits2L p (xs ++ ys)) :
    Fits2L (p + xs.length) ys := by
  intro i m hi
  rw [Nat.add_assoc]
  apply h
  rwa [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

theorem Fits2L.head {p : Nat} {m : Span} {xs : List Span} (h : Fits2L p (m :: xs)) :
    span2L p = m := h 0 m rfl

theorem Fits2L.tail {p : Nat} {m : Span} {xs : List Span} (h : Fits2L p (m :: xs)) :
    Fits2L (p + 1) xs := Fits2L.right (xs := [m]) h

theorem fits_all2L : Fits2L 0 schedule2L := by
  intro i m hi
  rw [span2L, Nat.zero_add, List.getD_eq_getElem?_getD, hi]; rfl

structure At2L (L : Log) (v : Proof) (p : Nat) (d : Digest) : Prop where
  unique : (L.map Prod.fst).Nodup
  pos : 0 < p
  answer : fmPrev (target2L v) zeroDL L p = some d

theorem At2L.step {L : Log} {v : Proof} {p : Nat} {s t : Digest} {m : Span}
    (a : At2L L v p s) (h : span2L p = m) (mem : (digestBytes s ++ piece v m, t) ∈ L) :
    At2L L v (p + 1) t := by
  refine ⟨a.unique, by omega, ?_⟩
  rw [fmPrev, fmAns_eq, a.answer, Option.bind_some, target2L, ite_eq_right a.pos.ne', h,
      first_match a.unique mem]
  rfl

def Route2L (L : Log) (v : Proof) (xs : List Span) (s t : Digest) : Prop :=
  ∀ p, Fits2L p xs → At2L L v p s → At2L L v (p + xs.length) t

theorem Route2L.empty {L : Log} {v : Proof} {s : Digest} : Route2L L v [] s s :=
  fun _ _ h => h

theorem Route2L.one {L : Log} {v : Proof} {s t : Digest} {m : Span}
    (mem : (digestBytes s ++ piece v m, t) ∈ L) : Route2L L v [m] s t :=
  fun _ h a => a.step h.head mem

theorem Route2L.append {L : Log} {v : Proof} {xs ys : List Span} {s t u : Digest}
    (a : Route2L L v xs s t) (b : Route2L L v ys t u) : Route2L L v (xs ++ ys) s u := by
  intro p h e
  rw [List.length_append, ← Nat.add_assoc]
  exact b _ h.right (a _ h.left e)

theorem Route2L.cons {L : Log} {v : Proof} {m : Span} {xs : List Span} {s t u : Digest}
    (mem : (digestBytes s ++ piece v m, t) ∈ L) (r : Route2L L v xs t u) :
    Route2L L v (m :: xs) s u := (Route2L.one mem).append r

theorem Route2L.blank {L : Log} {v : Proof} {s t : Digest} (o : Nat)
    (mem : (digestBytes s, t) ∈ L) : Route2L L v [(o, 0)] s t :=
  Route2L.one (by simp only [piece_empty, ByteArray.append_empty]; exact mem)

theorem at_header2L {L : Log} {v : Proof} {a st : Digest}
    (h : (L.map Prod.fst).Nodup) (first : (V.q0Q, a) ∈ L)
    (second : (digestBytes a ++ piece v (0, 56), st) ∈ L)
    (atOne : span2L 1 = (0, 56)) : At2L L v 2 st := by
  have one : At2L L v 1 a := by
    refine ⟨h, by decide, ?_⟩
    rw [fmPrev, fmAns, target2L, ite_eq_left rfl, first_match h first]
    rfl
  exact one.step atOne second

def privateSpans2L : List Span := msgsAux [] Columns14.Internal.schedule 256 96

theorem privateSpans2L_length : privateSpans2L.length = 120 := by decide +kernel

structure ScheduleFit2L : Prop where
  header : span2L 1 = (0, 56)
  seed : Fits2L 2 (Machine.Chain.draws 120 40 35)
  front : Fits2L 38 privateSpans2L
  mix : span2L 158 = (4688, 56)
  first : Fits2L 159 (five2L 4744)
  bridge : Fits2L 183 (bridge2L 5808 2 5952)
  last : Fits2L 224 (five2L 11992)

theorem schedule2L_fit : ScheduleFit2L := by
  have all := fits_all2L
  unfold schedule2L at all
  have hd35 : (Machine.Chain.draws 120 40 35).length = 36 := by decide
  have hps : (msgsAux [] Columns14.Internal.schedule 256 96).length = 120 := privateSpans2L_length
  have hf5 : (five2L 4744).length = 24 := by decide
  have hb : (bridge2L 5808 2 5952).length = 41 := by decide
  have h1 : Fits2L 0 [(0, 0), (0, 56)] := all.left.left.left.left.left.left
  have hseed : Fits2L 2 (Machine.Chain.draws 120 40 35) := all.left.left.left.left.left.right
  have hfront : Fits2L 38 privateSpans2L := by
    have hr := all.left.left.left.left.right
    simp only [List.length_append, List.length_cons, List.length_nil, hd35] at hr
    exact hr
  have hmix_list : Fits2L 158 [(4688, 56)] := by
    have hr := all.left.left.left.right
    simp only [List.length_append, List.length_cons, List.length_nil, hd35, hps] at hr
    exact hr
  have hfirst : Fits2L 159 (five2L 4744) := by
    have hr := all.left.left.right
    simp only [List.length_append, List.length_cons, List.length_nil, hd35, hps] at hr
    exact hr
  have hbridge : Fits2L 183 (bridge2L 5808 2 5952) := by
    have hr := all.left.right
    simp only [List.length_append, List.length_cons, List.length_nil, hd35, hps, hf5] at hr
    exact hr
  have hlast : Fits2L 224 (five2L 11992) := by
    have hr := all.right
    simp only [List.length_append, List.length_cons, List.length_nil, hd35, hps, hf5, hb] at hr
    exact hr
  exact ⟨h1.tail.head, hseed, hfront, hmix_list.head, hfirst, hbridge, hlast⟩

/-! ### 3. Front buffering and `front_route2L` -/

structure Buffered2L (v : Proof) (s : NS) (o b : Nat) : Prop where
  offset : o = s.off + 136
  start : 120 ≤ s.off
  bound : s.off ≤ 4552
  len : b ≤ o
  buf : s.buf = v.extract (o - b) o

theorem read_one2L {L : Log} {π front v : Proof} {s : NS} {k : NS → OProg Bool} {o b : Nat}
    (h : View2L π front v) (hs : Buffered2L v s o b) (n : Nat)
    (run : ((PN front []).rd n s k).runLog L = some true) :
    ∃ t, (k t).runLog L = some true ∧ Buffered2L v t (o + n) (b + n) ∧ t.st = s.st := by
  simp only [PN] at run
  split at run
  · cases run
  next room =>
    obtain ⟨eq, start, bound, len, buf⟩ := hs
    have fit : s.off + n ≤ 4552 := by have := h.hf; omega
    refine ⟨_, run, ⟨by dsimp; omega, by dsimp; omega, fit, by omega, ?_⟩, rfl⟩
    dsimp only
    rw [buf, ← h.body s.off (s.off + n) start (by omega) fit, ← eq,
        show s.off + n + 136 = o + n by omega, Nat.add_sub_add_right,
        ByteArray.extract_append_extract,
        Nat.min_eq_left (by omega), Nat.max_eq_right (by omega)]

theorem read_many2L {L : Log} {π front v : Proof} {s : NS} {k : NS → OProg Bool} {o b : Nat}
    (h : View2L π front v) (hs : Buffered2L v s o b) (n count : Nat)
    (run : ((PN front []).rep ((PN front []).rd n) count s k).runLog L = some true) :
    ∃ t, (k t).runLog L = some true ∧ Buffered2L v t (o + n * count) (b + n * count) ∧
      t.st = s.st := by
  induction count generalizing o b s with
  | zero => exact ⟨s, run, by simpa using hs, rfl⟩
  | succ count ih =>
    let f := (PN front []).rd n
    obtain ⟨u, hu, bu, su⟩ := read_one2L (k := fun t => (PN front []).rep f count t k) h hs n run
    obtain ⟨t, ht, bt, st⟩ := ih bu hu
    refine ⟨t, ht, ?_, st.trans su⟩
    rw [Nat.mul_succ, ← Nat.add_assoc, ← Nat.add_assoc, Nat.add_right_comm o, Nat.add_right_comm b]
    exact bt

theorem draw_one2L {L : Log} {v : Proof} {s : NS} {k : NS → OProg Bool} {o b : Nat}
    (front : Proof) (hs : Buffered2L v s o b) (test upd)
    (run : ((PN front []).draw test upd s k).runLog L = some true) :
    ∃ t, (k t).runLog L = some true ∧ Buffered2L v t o 0 ∧ Route2L L v [(o - b, b)] s.st t.st := by
  simp only [PN] at run
  split at run
  next ok =>
    rw [OProg.runLog] at run
    cases he : L.find? (fun x => decide (x.1 = digestBytes s.st ++ s.buf)) with
    | none => simp [he] at run
    | some x =>
      have hm := List.mem_of_find?_eq_some he
      have eq := List.find?_some he
      simp at eq
      simp only [he, Option.bind_some] at run
      split at run
      next check =>
        refine ⟨_, run, ⟨hs.offset, hs.start, hs.bound, Nat.zero_le _, by simp⟩, Route2L.one ?_⟩
        have hpiece : piece v (o - b, b) = s.buf := by
          simp only [piece, Nat.sub_add_cancel hs.len, hs.buf]
        rw [hpiece, ← eq]
        exact hm
      next => cases run
  next => cases run

theorem draw_rest2L {L : Log} {v : Proof} {s : NS} {k : NS → OProg Bool} {o : Nat}
    (front : Proof) (hs : Buffered2L v s o 0) (n : Nat)
    (run : ((PN front []).rep ((PN front []).draw tt keepPs) n s k).runLog L = some true) :
    ∃ t, (k t).runLog L = some true ∧ Buffered2L v t o 0 ∧
      Route2L L v (List.replicate n (o, 0)) s.st t.st := by
  induction n generalizing s with
  | zero => exact ⟨_, run, hs, Route2L.empty⟩
  | succ n ih =>
    let f := (PN front []).draw tt keepPs
    obtain ⟨u, hu, bu, ru⟩ := draw_one2L (k := fun t => (PN front []).rep f n t k) front hs tt keepPs run
    obtain ⟨t, ht, bt, rt⟩ := ih bu hu
    rw [List.replicate_succ]
    exact ⟨t, ht, bt, ru.append rt⟩

theorem drive_route2L {L : Log} {π front v : Proof} {s : NS} {k : NS → OProg Bool} {o b : Nat}
    (h : View2L π front v) (items : List V.Item) (simple : items.all Front.simple)
    (hs : Buffered2L v s o b) (run : (driveN front [] items s k).runLog L = some true) :
    ∃ t, (k t).runLog L = some true ∧ Route2L L v (msgsAux [] items o b) s.st t.st := by
  induction items generalizing s o b with
  | nil => exact ⟨s, run, Route2L.empty⟩
  | cons i items ih =>
    rw [List.all_cons, Bool.and_eq_true] at simple
    obtain ⟨hi, tail⟩ := simple
    let later := fun t => driveN front [] items t k
    cases i with
    | E n =>
      obtain ⟨u, hu, bu, su⟩ := read_many2L (k := later) h hs 16 n run
      rw [msgsAux, ← su]; exact ih tail bu hu
    | K n =>
      obtain ⟨u, hu, bu, su⟩ := read_many2L (k := later) h hs 8 n run
      rw [msgsAux, ← su]; exact ih tail bu hu
    | G g =>
      obtain ⟨u, hu, bu, su⟩ := read_one2L (k := fun t => (PN front []).draw (pw g) keepPs t later) h hs 8 run
      obtain ⟨a, ha, ba, ra⟩ := draw_one2L (k := later) front bu (pw g) keepPs hu
      obtain ⟨t, ht, rt⟩ := ih tail ba ha
      rw [Nat.add_sub_add_right, su] at ra
      rw [msgsAux]
      exact ⟨t, ht, ra.append rt⟩
    | B =>
      obtain ⟨a, ha, ba, ra⟩ := draw_one2L (k := later) front hs tt keepPs run
      obtain ⟨t, ht, rt⟩ := ih tail ba ha
      rw [msgsAux]
      exact ⟨t, ht, ra.append rt⟩
    | D n =>
      cases n with
      | zero => rw [msgsAux]; exact ih tail hs run
      | succ n =>
        let f := (PN front []).draw tt keepPs
        obtain ⟨a, ha, ba, ra⟩ := draw_one2L (k := fun t => (PN front []).rep f n t later) front hs tt keepPs run
        obtain ⟨u, hu, bu, ru⟩ := draw_rest2L (k := later) front ba n ha
        obtain ⟨t, ht, rt⟩ := ih tail bu hu
        rw [msgsAux]
        exact ⟨t, ht, ra.append (ru.append rt)⟩
    | _ => cases hi

theorem simple_schedule2L : Columns14.Internal.schedule.all Front.simple = true := by decide +kernel

theorem front_route2L {L : Log} {π front v : Proof} (h : View2L π front v)
    {u : Cursor} {last : NS}
    (pending : u.pending = π.extract 3904 4000)
    (drive : ∀ k : NS → OProg Bool, (k last).runLog L = some true →
      (driveN front [] Columns14.Internal.schedule (BEEP.Grid.privateStart u) k).runLog L = some true) :
    Route2L L v privateSpans2L u.st last.st := by
  let k := fun t : NS => OProg.ret (decide (t.st = last.st))
  have run := drive k (by simp [k, OProg.runLog])
  have hs : Buffered2L v (BEEP.Grid.privateStart u) 256 96 :=
    ⟨rfl, le_rfl, by change 120 ≤ 4552; decide, by decide,
     pending.trans (h.seed 3904 4000 (by decide) (by decide) (by decide)).symm⟩
  obtain ⟨t, ht, rt⟩ := drive_route2L h _ simple_schedule2L hs run
  simp [k, OProg.runLog] at ht
  rw [← ht]
  exact rt

/-! ### 4. Seed, 5-round fold, draw, and bridge routes (`CursorAt2L`, `HistoryAt2L`, `history2L`) -/

structure CursorAt2L (L : Log) (v π : Proof) (p o b : Nat) (c : Cursor) : Prop where
  state : At2L L v p c.st
  file : c.pi = π
  pos : c.k = o + b
  pending : c.pending = π.extract o (o + b)

theorem sample_route2L {L : Log} {v : Proof} {c t : Cursor} {z : FE2} {bits : Nat} {s : Sample}
    (h : Success L (Wire.sample z bits) c s t) (empty : c.pending = .empty) (o : Nat) :
    Route2L L v (List.replicate bits (o, 0)) c.st t.st ∧
      t.pi = c.pi ∧ t.k = c.k ∧ t.pending = .empty := by
  unfold Wire.sample at h
  obtain ⟨ws, u, loop, ret⟩ := success_bind h
  rw [(pure_ok ret).2]
  refine range_ok loop (fun i a => Route2L L v (List.replicate i (o, 0)) c.st a.st ∧
    a.pi = c.pi ∧ a.k = c.k ∧ a.pending = .empty) ⟨Route2L.empty, rfl, rfl, empty⟩ ?_
  intro i _ _ a b y ha run
  obtain ⟨d, w, hd, ret⟩ := success_bind run
  obtain ⟨rfl, rfl⟩ := pure_ok ret
  obtain ⟨mem, rfl⟩ := advance_ok hd
  rw [ha.2.2.2, ByteArray.append_empty] at mem
  rw [List.replicate_add]
  exact ⟨⟨_, rfl⟩, ha.1.append (Route2L.blank o mem), ha.2.1, ha.2.2.1, rfl⟩

theorem seed_route2L {L : Log} {v : Proof} {c t : Cursor} {l : Layer2L}
    {initial : Digest × Array Sample}
    (h : Success L (trialSeed2L l) c initial t) (o n : Nat)
    (q : Wire.seedQuery c = digestBytes c.st ++ piece v (o, n)) :
    Route2L L v (Machine.Chain.draws o n 35) c.st t.st ∧ t.pi = c.pi ∧ t.k = c.k + 136 ∧
      t.pending = c.pi.extract (c.k + 40) (c.k + 136) := by
  unfold trialSeed2L at h
  obtain ⟨cap, u, hcap, h⟩ := success_bind h
  obtain ⟨z, a, hz, h⟩ := success_bind h
  obtain ⟨s₀, w, hs, h⟩ := success_bind h
  obtain ⟨acc, r, loop, h⟩ := success_bind h
  obtain ⟨ss, f, fields, ret⟩ := success_bind h
  rw [(pure_ok ret).2]
  obtain ⟨_, rfl, _, rfl⟩ := take_ok hcap
  obtain ⟨_, hm, _, _, hp, hk, he⟩ := group_ok hz
  have mem : (Wire.seedQuery c, a.st) ∈ L := by
    simpa only [Wire.seedQuery, Nat.add_assoc] using hm
  rw [q] at mem
  obtain ⟨hw, pw, kw, ew⟩ := sample_route2L (v := v) hs he (o + n)
  have initialFact : Route2L L v (List.replicate 35 (o + n, 0)) a.st r.st ∧
      r.pi = c.pi ∧ r.k = c.k + 40 ∧ r.pending = .empty := by
    refine range_ok loop (fun i b => Route2L L v (List.replicate (5 + 6 * i) (o + n, 0)) a.st b.st ∧
      b.pi = c.pi ∧ b.k = c.k + 40 ∧ b.pending = .empty) ⟨hw, pw.trans hp, kw.trans hk, ew⟩ ?_
    intro i _ _ b e y hb run
    obtain ⟨d, p, hd, run⟩ := success_bind run
    obtain ⟨z', q', hq, ret⟩ := success_bind run
    obtain ⟨rfl, rfl⟩ := pure_ok ret
    obtain ⟨m, rfl⟩ := advance_ok hd
    rw [hb.2.2.2, ByteArray.append_empty] at m
    obtain ⟨hq, pq, kq, eq⟩ := sample_route2L (v := v) hq rfl (o + n)
    rw [show 5 + 6 * (i + 1) = (5 + 6 * i) + 6 by omega, List.replicate_add]
    exact ⟨⟨_, rfl⟩, hb.1.append ((Route2L.blank (o + n) m).append hq),
      pq.trans hb.2.1, kq.trans hb.2.2.1, eq⟩
  refine range_ok fields (fun i b => Route2L L v (Machine.Chain.draws o n 35) c.st b.st ∧ b.pi = c.pi ∧
      b.k = c.k + (40 + i * 16) ∧ b.pending = c.pi.extract (c.k + 40) (c.k + (40 + i * 16)))
    ⟨Route2L.cons mem initialFact.1, initialFact.2.1, initialFact.2.2.1, by simp [initialFact.2.2.2]⟩ ?_
  intro i _ _ b e y hb run
  obtain ⟨f', p, hf, ret⟩ := success_bind run
  obtain ⟨rfl, rfl⟩ := pure_ok ret
  unfold Wire.field at hf
  obtain ⟨bytes, q', hq, ret⟩ := success_bind hf
  rw [(pure_ok ret).2, (take_ok hq).2.2.2]
  refine ⟨⟨_, rfl⟩, hb.1, hb.2.1, ?_, ?_⟩
  · dsimp; rw [hb.2.2.1]; omega
  · dsimp
    rw [(take_ok hq).2.1, hb.2.2.2, hb.2.1, hb.2.2.1, ByteArray.extract_append_extract,
        Nat.min_eq_left (by omega), Nat.max_eq_right (by omega)]
    congr 1; omega

def restCount2L (j : Nat) : Nat := if j < 4 then 1 + (4 - j) else 0
def payload2L (j b : Nat) : Nat := b + (10 + j) * 16 + 8

theorem round_trace2L {L : Log} {c t : Cursor} {π front v : Proof} {p o b price j : Nat}
    {s : RState} {out : ForInStep RState}
    (h : View2L π front v) (run : Success L (roundStep2L price s) c out t)
    (range : s.2.2.2 = [j : 5]) (small : j < 5)
    (low : 4000 ≤ o) (high : o + payload2L j b ≤ 12368)
    (fit : Fits2L p (Machine.Chain.draws (o + 688) (payload2L j b) (1 + restCount2L j)))
    (a : CursorAt2L L v π p o b c) :
    ∃ z ab, out = .yield z ∧ z.2.2.2 = [j + 1 : 5] ∧ z.1 = s.1.push ab ∧
      Queried2L L v p ab ∧
      CursorAt2L L v π (p + 2 + restCount2L j) (o + payload2L j b) (if j < 4 then 16 else 0) t := by
  have nxt : Std.Stream.next? s.2.2.2 = some (j, [j + 1 : 5]) := by
    rw [range]; interval_cases j <;> rfl
  unfold roundStep2L at run
  simp only [nxt] at run
  obtain ⟨msg, u, hu, run⟩ := success_bind run
  obtain ⟨alpha, w, hw, run⟩ := success_bind run
  obtain ⟨d, r, hd, run⟩ := success_bind run
  obtain ⟨_, rfl, _, rfl⟩ := take_ok hu
  obtain ⟨_, hm, _, eq, hp, hk, he⟩ := group_ok hw
  obtain ⟨mem, rfl⟩ := advance_ok hd
  rw [he, ByteArray.append_empty] at mem
  have body : piece v (o + 688, payload2L j b) =
      (c.pending ++ c.pi.extract c.k (c.k + (10 + j) * 16)) ++
        c.pi.extract (c.k + (10 + j) * 16) (c.k + (10 + j) * 16 + 8) := by
    rw [on_disk2L h o (payload2L j b) low high, a.pending, a.file, a.pos,
        ByteArray.extract_append_extract, Nat.min_eq_left (by omega), Nat.max_eq_right (by omega),
        ByteArray.extract_append_extract, Nat.min_eq_left (by omega), Nat.max_eq_right (by omega)]
    unfold payload2L; congr 1; omega
  have start := a.state.step fit.head (t := w.st) (by rw [body]; exact hm)
  rw [Machine.Chain.draws, Nat.add_comm 1 (restCount2L j), List.replicate_succ] at fit
  have second := start.step fit.tail.head (t := d) (by rw [piece_empty, ByteArray.append_empty]; exact mem)
  have pair : Queried2L L v p (alpha, readE ⟨d.toArray⟩ 0) :=
    ⟨w.st, d, start.answer, second.answer, eq, rfl⟩
  have pos : w.k = o + payload2L j b := by
    dsimp only at hk; unfold payload2L; rw [hk, a.pos]; omega
  have file : w.pi = π := hp.trans a.file
  split at run
  next lt =>
    obtain ⟨f, x, hx, run⟩ := success_bind run
    obtain ⟨s', e, hs, run⟩ := success_bind run
    obtain ⟨y, q, hy, ret⟩ := success_bind run
    obtain ⟨rfl, rfl⟩ := pure_ok ret
    obtain ⟨logged, rfl⟩ := advance_ok hx
    dsimp only at logged
    rw [ByteArray.append_empty] at logged
    rw [restCount2L, ite_eq_left lt, Nat.add_comm 1 (4 - j), List.replicate_succ] at fit
    have third := second.step fit.tail.tail.head (t := f)
      (by rw [piece_empty, ByteArray.append_empty]; exact logged)
    obtain ⟨route, pe, ke, empty⟩ := sample_route2L (v := v) hs rfl (o + 688 + payload2L j b)
    have endAt := route _ fit.tail.tail.tail third
    rw [List.length_replicate] at endAt
    unfold Wire.field at hy
    obtain ⟨_, _, read, ret⟩ := success_bind hy
    rw [(pure_ok ret).2, (take_ok read).2.2.2]
    refine ⟨_, _, rfl, rfl, rfl, pair, ?_⟩
    rw [restCount2L, ite_eq_left lt, ite_eq_left lt,
        show p + 2 + (1 + (4 - j)) = p + 2 + 1 + (4 - j) by omega]
    have ep : e.pi = π := pe.trans file
    have ek : e.k = o + payload2L j b := ke.trans pos
    refine ⟨endAt, ep, by dsimp; rw [ek], ?_⟩
    dsimp only
    rw [empty, ByteArray.empty_append, (take_ok read).2.1, ep, ek]
  next ge =>
    obtain ⟨rfl, rfl⟩ := pure_ok run
    refine ⟨_, _, rfl, rfl, rfl, pair, ?_⟩
    rw [restCount2L, ite_eq_right ge, ite_eq_right ge]
    exact ⟨second, file, pos, by simp⟩

theorem folds_trace2L {L : Log} {c t : Cursor} {π front v : Proof} {p o : Nat}
    {l : Layer2L} {cs : Array (FE2 × FE2)} {ss samples : Array Sample} {y goal : FE2}
    (h : View2L π front v) (run : Success L (trialFolds2L l samples goal) c (cs, ss, y) t)
    (low : 4000 ≤ o) (high : o + 1064 ≤ 12368)
    (fit : Fits2L p (five2L (o + 688))) (a : CursorAt2L L v π p o 0 c) :
    Captured2L L v p cs ∧ CursorAt2L L v π (p + 24) (o + 1064) 0 t := by
  unfold five2L at fit
  have fit₀ : Fits2L p (Machine.Chain.draws (o + 688) 168 6) := fit.left.left.left.left
  have fit₁ : Fits2L (p + 7) (Machine.Chain.draws (o + 168 + 688) 200 5) := by
    rw [show o + 168 + 688 = o + 688 + 168 by omega]; exact fit.left.left.left.right
  have fit₂ : Fits2L (p + 13) (Machine.Chain.draws (o + 368 + 688) 216 4) := by
    rw [show o + 368 + 688 = o + 688 + 368 by omega]; exact fit.left.left.right
  have fit₃ : Fits2L (p + 18) (Machine.Chain.draws (o + 584 + 688) 232 3) := by
    rw [show o + 584 + 688 = o + 688 + 584 by omega]; exact fit.left.right
  have fit₄ : Fits2L (p + 22) (Machine.Chain.draws (o + 816 + 688) 248 1) := by
    rw [show o + 816 + 688 = o + 688 + 816 by omega]; exact fit.right
  unfold trialFolds2L at run
  obtain ⟨out, last, loop, ret⟩ := success_bind run
  change Success L (forIn l.trialPrices (#[], samples, goal, [:5]) roundStep2L) c out last at loop
  rw [← Array.forIn_toList, price_list2L, List.forIn_cons] at loop
  obtain ⟨x₀, u, h₀, loop⟩ := success_bind loop
  obtain ⟨s₀, p₀, rfl, r₀, e₀, l₀, a₀⟩ := round_trace2L (j := 0) h h₀ rfl (by decide)
    low (by change o + 168 ≤ _; omega) fit₀ a
  change CursorAt2L L v π (p + 7) (o + 168) 16 u at a₀
  dsimp only at loop; rw [List.forIn_cons] at loop
  obtain ⟨x₁, v₁, h₁, loop⟩ := success_bind loop
  obtain ⟨s₁, p₁, rfl, r₁, e₁, l₁, a₁⟩ := round_trace2L (j := 1) (b := 16) (o := o + 168) h h₁ r₀
    (by decide) (by omega) (by change o + 168 + 200 ≤ _; omega) fit₁ a₀
  change CursorAt2L L v π (p + 13) (o + 368) 16 v₁ at a₁
  dsimp only at loop; rw [List.forIn_cons] at loop
  obtain ⟨x₂, w, h₂, loop⟩ := success_bind loop
  obtain ⟨s₂, p₂, rfl, r₂, e₂, l₂, a₂⟩ := round_trace2L (j := 2) (b := 16) (o := o + 368) h h₂ r₁
    (by decide) (by omega) (by change o + 368 + 216 ≤ _; omega) fit₂ a₁
  change CursorAt2L L v π (p + 18) (o + 584) 16 w at a₂
  dsimp only at loop; rw [List.forIn_cons] at loop
  obtain ⟨x₃, x, h₃, loop⟩ := success_bind loop
  obtain ⟨s₃, p₃, rfl, r₃, e₃, l₃, a₃⟩ := round_trace2L (j := 3) (b := 16) (o := o + 584) h h₃ r₂
    (by decide) (by omega) (by change o + 584 + 232 ≤ _; omega) fit₃ a₂
  change CursorAt2L L v π (p + 22) (o + 816) 16 x at a₃
  dsimp only at loop; rw [List.forIn_cons] at loop
  obtain ⟨x₄, f, h₄, loop⟩ := success_bind loop
  obtain ⟨s₄, p₄, rfl, _, e₄, l₄, a₄⟩ := round_trace2L (j := 4) (b := 16) (o := o + 816) h h₄ r₃
    (by decide) (by omega) (by change o + 816 + 248 ≤ _; omega) fit₄ a₃
  dsimp only at loop; rw [List.forIn_nil] at loop
  have eq : cs = out.1 := congrArg Prod.fst (pure_ok ret).1
  rw [eq, (pure_ok ret).2, (pure_ok loop).1, (pure_ok loop).2, e₄, e₃, e₂, e₁, e₀]
  refine ⟨⟨rfl, ?_⟩, a₄⟩
  intro j
  fin_cases j
  · exact l₀
  · exact l₁
  · exact l₂
  · exact l₃
  · exact l₄

theorem expand_route2L {L : Log} {v : Proof} (l : Layer2L) (n : Nat) (a : Digest) (ps : List Nat)
    {out : List Nat} {d : Digest}
    (h : (morePositions l n a ps).runLog L = some (out, d)) (o : Nat) :
    Route2L L v (List.replicate n (o, 0)) a d := by
  induction n generalizing a ps with
  | zero =>
    simp [morePositions, OProg.runLog] at h
    rw [h.2]; exact Route2L.empty
  | succ n ih =>
    rw [morePositions] at h
    obtain ⟨b, hb, hr⟩ := Layer.query_inv h
    rw [List.replicate_succ]
    exact (Route2L.blank o hb).append (ih b _ hr)

theorem draw_route2L {L : Log} {v : Proof} {o : Nat} {l : Layer2L} {a d : Digest} {ps : List Nat}
    (h : (trialDraw l a (piece v (o, 8))).runLog L = some (some (ps, d))) :
    Route2L L v (Machine.Chain.draws o 8 (TrialDraw2L.extra l)) a d := by
  unfold trialDraw at h
  split at h
  · obtain ⟨b, hb, hr⟩ := Layer.query_inv h
    dsimp only at hr
    split at hr
    · obtain ⟨r, he, hr⟩ := bind_inv hr
      change some (some r) = some (some (ps, d)) at hr
      cases hr
      exact Route2L.cons hb (expand_route2L l _ _ _ he _)
    · cases hr
  · cases h

theorem high_seed2L {L : Log} {c t u : Cursor} {π front v : Proof} {p o : Nat}
    {l : Layer2L} {initial : Digest × Array Sample} {high : ByteArray}
    (h : View2L π front v) (low : 4000 ≤ o) (hi : o + 216 ≤ 12368)
    (a : CursorAt2L L v π p o 0 c) (read : Success L (takeBytes 80) c high u)
    (seeded : Success L (trialSeed2L l) u initial t) :
    Route2L L v (Machine.Chain.draws (o + 688) 120 35) c.st t.st ∧ t.pi = π ∧ t.k = o + 216 ∧
      t.pending = π.extract (o + 120) (o + 216) := by
  obtain ⟨_, rfl, _, rfl⟩ := take_ok read
  have empty : c.pending = .empty := by simp [a.pending]
  have q : Wire.seedQuery { c with k := c.k + 80, pending := c.pending ++ c.pi.extract c.k (c.k + 80) } =
      digestBytes c.st ++ piece v (o + 688, 120) := by
    rw [on_disk2L h _ _ low (by omega)]
    simp only [Wire.seedQuery, empty, ByteArray.empty_append, a.file, a.pos, Nat.add_zero,
      ByteArray.extract_append_extract, Nat.min_eq_left (show o ≤ o + 80 by omega),
      Nat.max_eq_right (show o + 80 ≤ o + 80 + 32 by omega)]
    rw [Nat.min_eq_left (by omega), Nat.max_eq_right (by omega)]
  obtain ⟨route, fp, kp, bp⟩ := seed_route2L seeded _ _ q
  exact ⟨route, fp.trans a.file, by dsimp only at kp; rw [kp, a.pos],
    by dsimp only at bp; rw [bp, a.file, a.pos]⟩

theorem counters2L {L : Log} {c t : Cursor} {root : Digest} {cs : Array (FE2 × FE2)}
    {poly : Array FE2} {n : Nat} {out : Array Sample}
    (auth : ∃ d, (digestBytes c.st ++ c.pending, d) ∈ L ∧
      Success L (trialRows2L .first root cs poly) { c with st := d, pending := .empty } (n, out) t) :
    t.pi = c.pi ∧ t.k = c.k + 8 + 5952 ∧ t.pending = c.pi.extract (c.k + 8) t.k ∧
    ∃ d ps, (digestBytes c.st ++ c.pending, d) ∈ L ∧
      (trialDraw .first d (c.pi.extract c.k (c.k + 8))).runLog L = some (some (ps, t.st)) := by
  obtain ⟨d, mem, run⟩ := auth
  obtain ⟨nonce, u, ps, last, read, draw, len, opened⟩ := rows_trace2L run
  obtain ⟨_, rfl, _, rfl⟩ := take_raw2L read
  obtain ⟨st, file, pos, pend⟩ := trialOpenRows_state2L opened
  have hlen : ps.length = 12 := len
  rw [hlen] at pos pend
  dsimp only at st file pos pend
  rw [ByteArray.empty_append] at pend
  exact ⟨file, pos, by rw [pos]; exact pend, d, ps, mem, by rw [st]; exact draw⟩

theorem auth_route2L {L : Log} {c t r : Cursor} {π front v : Proof} {o : Nat}
    {root : Digest} {cs : Array (FE2 × FE2)} {poly : Array FE2} {n : Nat} {out : Array Sample}
    {mix : FE2} {price : Nat}
    (h : View2L π front v) (lo : 4000 ≤ o) (hi : o + 224 + 5952 + 8 ≤ 12368)
    (file : c.pi = π) (pos : c.k = o + 216) (pending : c.pending = π.extract (o + 120) (o + 216))
    (auth : ∃ d, (digestBytes c.st ++ c.pending, d) ∈ L ∧
      Success L (trialRows2L .first root cs poly) { c with st := d, pending := .empty } (n, out) r)
    (grouped : Success L (group price) r mix t) :
    Route2L L v ([(o + 688 + 120, 96)] ++ Machine.Chain.draws (o + 688 + 216) 8 2 ++
      [(o + 688 + 224, 5952 + 8)]) c.st t.st ∧
    Route2L L v ([(o + 688 + 120, 96)] ++ Machine.Chain.draws (o + 688 + 216) 8 2) c.st r.st ∧
    t.pi = π ∧ t.k = o + 224 + 5952 + 8 ∧ t.pending = .empty := by
  obtain ⟨pr, kr, br, d, ps, mem, draw⟩ := counters2L auth
  obtain ⟨_, mg, _, _, pt, kt, bt⟩ := group_ok grouped
  have head : Route2L L v [(o + 688 + 120, 96)] c.st d := by
    apply Route2L.one
    rw [show o + 688 + 120 = o + 120 + 688 by omega, on_disk2L h _ _ (by omega) (by omega)]
    rw [pending] at mem
    exact mem
  have mid : Route2L L v (Machine.Chain.draws (o + 688 + 216) 8 2) d r.st := by
    apply draw_route2L (l := .first) (ps := ps)
    rw [show o + 688 + 216 = o + 216 + 688 by omega, on_disk2L h _ _ (by omega) (by omega)]
    rwa [file, pos] at draw
  have tail : Route2L L v [(o + 688 + 224, 5952 + 8)] r.st t.st := by
    apply Route2L.one
    rw [show o + 688 + 224 = o + 224 + 688 by omega, on_disk2L h _ _ (by omega) (by omega)]
    rw [br, pr, file, kr, pos] at mg
    rw [ByteArray.extract_append_extract, Nat.min_eq_left (by omega), Nat.max_eq_right (by omega)] at mg
    rwa [show o + 224 + (5952 + 8) = o + 216 + 8 + 5952 + 8 by omega]
  exact ⟨(head.append mid).append tail, head.append mid, pt.trans (pr.trans file),
    by rw [kt, kr, pos], bt⟩

theorem starting2L {L : Log} {π front v : Proof} {a st : Digest} {u : Cursor}
    {initial : Digest × Array Sample} {last : NS} {goal : FE2} {eq : Equation} {e : Execution2L}
    (h : View2L π front v) (nd : (L.map Prod.fst).Nodup)
    (q₀ : (V.q0Q, a) ∈ L) (q₁ : (digestBytes a ++ (front.extract 0 120).extract 0 56, st) ∈ L)
    (seeded : Success L (trialSeed2L .first)
      { pi := π, st := st, k := frontPackedSize, path := pathStart2L } initial u)
    (drive : ∀ k : NS → OProg Bool, (k last).runLog L = some true →
      (driveN front [] Columns14.Internal.schedule (BEEP.Grid.privateStart u) k).runLog L = some true)
    (empty : last.buf.isEmpty = true)
    (run : Run2L L { pi := π, st := st, k := frontPackedSize, path := pathStart2L }
      u { u with st := last.st, pending := last.buf } goal initial eq e)
    (anchor : Anchored L last.st) :
    At2L L v 38 u.st ∧ At2L L v 158 last.st ∧ Anchored L e.v.st ∧
      CursorAt2L L v π 159 4056 0 e.v := by
  have sf := schedule2L_fit
  have at2 : At2L L v 2 st := at_header2L nd q₀ (by
    change (digestBytes a ++ v.extract 0 56, st) ∈ L; rwa [h.header]) sf.header
  have sq : Wire.seedQuery { pi := π, st := st, k := frontPackedSize, path := pathStart2L } =
      digestBytes st ++ piece v (120, 40) := by
    simp only [Wire.seedQuery, frontPackedSize, Columns14.Internal.packedSize, ByteArray.empty_append, piece]
    change digestBytes st ++ (π.extract 3864 3896 ++ π.extract 3896 3904) = digestBytes st ++ v.extract 120 160
    rw [ByteArray.extract_append_extract, Nat.min_eq_left (by decide), Nat.max_eq_right (by decide),
        ← h.seed 3864 3904 (by decide) (by decide) (by decide)]
  obtain ⟨rseed, fp, kp, bp⟩ := seed_route2L seeded 120 40 sq
  have at38 : At2L L v 38 u.st := by
    have h38 := rseed 2 sf.seed at2
    have hlen : (Machine.Chain.draws 120 40 35).length = 36 := by decide
    rw [hlen] at h38
    exact h38
  have hbp : u.pending = π.extract 3904 4000 := by
    simpa only [frontPackedSize, Columns14.Internal.packedSize] using bp
  have rfront := front_route2L h hbp drive
  have at158 : At2L L v 158 last.st := by
    have h158 := rfront 38 sf.front at38
    rw [privateSpans2L_length] at h158
    exact h158
  have hbuf : last.buf = .empty := by
    cases hb : last.buf with
    | mk d =>
      simp only [ByteArray.isEmpty, ByteArray.size, hb, beq_iff_eq, Array.size_eq_zero_iff] at empty
      subst empty; rfl
  have hk4000 : u.k = 4000 := by
    rw [kp]; dsimp only; rw [frontPackedSize, Columns14.Internal.packedSize]
  obtain ⟨_, hans_eq, _, hu⟩ := take_ok run.answers
  obtain ⟨_, mem, _, _, file, pos, buf⟩ := group_ok run.mix
  have query : (digestBytes last.st ++ piece v (4688, 56), e.v.st) ∈ L := by
    rw [hu] at mem
    dsimp only at mem
    rw [hans_eq] at mem
    dsimp only at mem
    rw [hbuf, ByteArray.empty_append, fp, hk4000] at mem
    rw [ByteArray.extract_append_extract,
        Nat.min_eq_left (by omega : 4000 ≤ 4000 + 48),
        Nat.max_eq_right (by omega : 4000 + 48 ≤ 4000 + 48 + 8)] at mem
    rw [show piece v (4688, 56) = π.extract 4000 4056 from on_disk2L h 4000 56 (by omega) (by omega)]
    exact mem
  refine ⟨at38, at158, ⟨_, anchor.extend _, query⟩, at158.step sf.mix query, ?_, ?_, by simp [buf]⟩
  · rw [file, hu]; exact fp
  · rw [pos, hu]; dsimp only; rw [hk4000]

structure Milestones2L (L : Log) (v π : Proof) (e : Early2L) : Prop where
  seedCur : CursorAt2L L v π 183 5120 80 e.seedCur
  beforeDraw : At2L L v 219 e.request.cursor.st
  draw : At2L L v 220 e.request.state
  group : At2L L v 223 e.groupStart.st

structure HistoryAt2L (L : Log) (v π : Proof) (e : Execution2L) : Prop where
  first : CursorAt2L L v π 159 4056 0 e.v
  milestones : Milestones2L L v π e.first
  last : CursorAt2L L v π 224 11304 0 e.i
  tagCur : CursorAt2L L v π 248 12368 0 e.last.tagCur
  cs₀ : Captured2L L v 159 e.first.block.challenges
  cs₁ : Captured2L L v 224 e.last.block.challenges

theorem history2L {L : Log} {π front v : Proof} {i j c : Cursor} {goal : FE2}
    {initial : Digest × Array Sample} {eq : Equation} {e : Execution2L}
    (h : View2L π front v) (run : Run2L L i j c goal initial eq e)
    (a : CursorAt2L L v π 159 4056 0 e.v) :
    HistoryAt2L L v π e := by
  have sf := schedule2L_fit
  -- L0 5-round fold (159..182)
  obtain ⟨u0, hfold0, hread0, hseed1⟩ := run.first.link
  obtain ⟨cs₀, au0⟩ := folds_trace2L h hfold0.run (by decide) (by decide) sf.first a
  change CursorAt2L L v π 183 5120 0 u0 at au0
  obtain ⟨_, hbytes, _, hv0⟩ := take_ok hread0
  have seedCur : CursorAt2L L v π 183 5120 80 e.first.seedCur := by
    rw [hv0]
    refine ⟨au0.state, au0.file, by dsimp; rw [au0.pos], ?_⟩
    dsimp only
    rw [hbytes, au0.pending, au0.file, au0.pos]
    simp
  -- Bridge: high0 + seed1 (183..218) + OOD1 (219) + draw0 (220..222) + rows0+r0 (223)
  have hb := sf.bridge
  unfold bridge2L at hb
  have hfit_seed1 : Fits2L 183 (Machine.Chain.draws 5808 120 35) := hb.left.left.left
  have hfit_rest : Fits2L 219 ([(5928, 96)] ++ Machine.Chain.draws 6024 8 2 ++ [(6032, 5952 + 8)]) := by
    have hr := hb.left.left.right
    have hr2 := hb.left.right
    have hr3 := hb.right
    have hs1 : (Machine.Chain.draws 5808 120 35).length = 36 := by decide
    have h1 : Fits2L 219 [(5928, 96)] := by simpa [hs1] using hr
    have h2 : Fits2L 220 (Machine.Chain.draws 6024 8 2) := by simpa [hs1] using hr2
    have h3 : Fits2L 223 [(6032, 5952 + 8)] := by
      have hd : (Machine.Chain.draws 6024 8 2).length = 3 := by decide
      simpa [hs1, hd] using hr3
    intro idx m hm
    rcases idx with _ | _ | _ | _ | _ | idx
    · exact h1 0 m hm
    · exact h2 0 m hm
    · exact h2 1 m hm
    · exact h2 2 m hm
    · exact h3 0 m hm
    · cases hm
  obtain ⟨rseed1, fp1, kp1, bp1⟩ := high_seed2L h (by decide) (by decide) au0 hread0 hseed1.source.1
  have at219 : At2L L v 219 e.first.request.cursor.st := by
    have h219 := rseed1 183 hfit_seed1 au0.state
    have hs1 : (Machine.Chain.draws 5808 120 35).length = 36 := by decide
    rw [hs1] at h219
    exact h219
  obtain ⟨n0, hrows0⟩ := run.first.auth.run
  obtain ⟨rauth, rdraw, fpi, kpi, bpi⟩ := auth_route2L h (by decide) (by decide) fp1 kp1 bp1
    ⟨e.first.request.state, run.first.auth.mem, hrows0⟩ run.first.group
  have at220 : At2L L v 220 e.first.request.state := by
    have h219 : span2L 219 = (5928, 96) := hfit_rest 0 _ rfl
    apply at219.step h219
    rw [show (5928 : Nat) = 5240 + 688 by decide, on_disk2L h 5240 96 (by decide) (by decide)]
    have hmem := run.first.auth.mem
    rw [bp1] at hmem
    exact hmem
  have at223 : At2L L v 223 e.first.groupStart.st := by
    have h223 := rdraw 219 hfit_rest.left at219
    have hd : ([(5928, 96)] ++ Machine.Chain.draws 6024 8 2).length = 4 := by decide
    rw [hd] at h223
    exact h223
  have at224 : At2L L v 224 e.i.st := by
    have h224 := rauth 219 hfit_rest at219
    have hd : ([(5928, 96)] ++ Machine.Chain.draws 6024 8 2 ++ [(6032, 5952 + 8)]).length = 5 := by decide
    rw [hd] at h224
    exact h224
  have ai : CursorAt2L L v π 224 11304 0 e.i := ⟨at224, fpi, kpi, by simp [bpi]⟩
  -- L1 5-round fold (224..247)
  obtain ⟨cs₁, atag⟩ := folds_trace2L h run.last.fold.run (by decide) (by decide) sf.last ai
  exact ⟨a, ⟨seedCur, at219, at220, at223⟩, ai, atag, cs₀, cs₁⟩

theorem HistoryAt2L.captured2L {L : Log} {v π : Proof} {c : Digest} {pi : Proof} {e : Execution2L}
    (h : HistoryAt2L L v π e) (same : target2L (replayPrefix2L c pi) = target2L v) :
    TrialCaptured2L c pi L e.blocks := by
  intro k
  unfold Captured2L Queried2L
  rw [same]
  fin_cases k
  · exact h.cs₀
  · exact h.cs₁

/-! ### 5. `seed_logged2L`, `seed_root2L`, `Bytes2L`, `LoadedChallenges2L`, `Executed2L`, `executed2L` -/

theorem seed_logged2L {L : Log} {c t : Cursor} {l : Layer2L} {initial : Digest × Array Sample}
    (h : Success L (trialSeed2L l) c initial t) :
    c.k + 40 ≤ c.pi.size ∧ ∃ i : Nat, ∃ d, L[i]? = some (Wire.seedQuery c, d) ∧
      Wire.ticket d < fee l.seedPrice := by
  unfold trialSeed2L at h
  obtain ⟨cap, u, hcap, h⟩ := success_bind h
  obtain ⟨z, v, hz, _⟩ := success_bind h
  obtain ⟨_, rfl, _, rfl⟩ := take_ok hcap
  obtain ⟨hn, mem, pass, _⟩ := group_ok hz
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp mem
  exact ⟨by simpa only [Nat.add_assoc] using hn, i, v.st,
    by simpa only [Wire.seedQuery, Nat.add_assoc] using hi, pass⟩

theorem seed_root2L {L : Log} {c t : Cursor} {l : Layer2L} {initial : Digest × Array Sample}
    (h : Success L (trialSeed2L l) c initial t) : initial.1 = Wire.seedRoot c := by
  unfold trialSeed2L at h
  obtain ⟨cap, u, hcap, h⟩ := success_bind h
  obtain ⟨_, _, _, h⟩ := success_bind h
  obtain ⟨_, _, _, h⟩ := success_bind h
  obtain ⟨_, _, _, h⟩ := success_bind h
  obtain ⟨ss, v, _, h⟩ := success_bind h
  have eq := (take_ok hcap).2.1
  change some (some ((Vector.ofFn fun i : Fin 32 => cap[i.val]!), ss), v) = some (some initial, t) at h
  have e := Option.some.inj (congrArg Prod.fst (Option.some.inj h))
  exact (congrArg Prod.fst e).symm.trans (by rw [eq]; rfl)

private theorem foldl_set_ne (xs : List Nat) (f : Nat → FE2) (a : Array FE2) (k : Nat)
    (h : ∀ i ∈ xs, omittedOffset + i ≠ k) :
    (xs.foldl (fun arr i => arr.set! (omittedOffset + i) (f i)) a)[k]! = a[k]! := by
  induction xs generalizing a with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.foldl_cons]
    rw [ih _ (fun j hj => h j (.tail _ hj))]
    have hne : omittedOffset + i ≠ k := h i (.head _)
    by_cases hk : k < a.size
    · rw [getElem!_pos (a.set! (omittedOffset + i) (f i)) k (by rw [Array.size_set!]; exact hk),
          getElem!_pos a k hk]
      simp only [Array.set!_eq_setIfInBounds, Array.setIfInBounds]
      split
      · exact Array.getElem_set_ne _ hk (by omega)
      · rfl
    · rw [getElem!_neg (a.set! (omittedOffset + i) (f i)) k (by rw [Array.size_set!]; exact hk),
          getElem!_neg a k hk]

theorem checked_preserve {ss : Array Sample} {p r : Array FE2}
    (h : Recover10.checked ss p = some r) (k : Nat)
    (hk : k < omittedOffset ∨ omittedOffset + omittedCount ≤ k) :
    r[k]! = p[k]! := by
  simp only [Recover10.checked, Recover10.fill10, bind, Option.bind_eq_some_iff] at h
  obtain ⟨a, ha, hcond⟩ := h
  split at hcond
  · cases Option.some.inj hcond
    obtain ⟨_, _, ha⟩ := ha
    obtain ⟨v, _, hr⟩ := ha
    cases Option.some.inj hr
    have hne : ∀ i ∈ List.range omittedCount, omittedOffset + i ≠ k := by
      intro i hi; rw [List.mem_range] at hi; omega
    rw [foldl_set_ne _ _ _ k hne, foldl_set_ne _ _ _ k hne]
  · cases hcond

structure Bytes2L (L : Log) (pi : Proof) (initial : Digest × Array Sample) (e : Execution2L) : Prop where
  root₀ : RootBytes2L 0 pi initial.1
  root₁ : RootBytes2L 1 pi e.a.next.1
  high₀ : PolyLog2L.Source 0 pi L e.first.tail
  high₁ : PolyLog2L.Source 1 pi L e.last.rPoly

theorem restored_root2L {vk c : Digest} {pi : Proof} (hlen : minPhysicalSize ≤ pi.size)
    (k : Fin 2) (u : Cursor) (hu : u.pi = Columns14.Internal.unpackHeader vk c pi)
    (off : u.k = rootOffset2L k + 96) :
    RootBytes2L k pi (Wire.seedRoot u) := by
  have h8 : 8 ≤ rootOffset2L k := by fin_cases k <;> decide
  have hfit : rootOffset2L k + 32 ≤ pi.size := by
    have hle : rootOffset2L k + 32 ≤ minPhysicalSize := by fin_cases k <;> decide
    omega
  refine ⟨⟨{ u with pi := pi, k := rootOffset2L k }, rfl, rfl, hfit, ?_⟩⟩
  simp only [Wire.seedRoot, hu, off, unpack_slice2L h8 hfit]

attribute [local irreducible] Recover10.checked Recover10.taggedQuery354

theorem run_bytes2L {L : Log} {vk c : Digest} {pi front : Proof} {i j cur : Cursor} {goal : FE2}
    {initial : Digest × Array Sample} {eq : Equation} {e : Execution2L}
    (hlen : minPhysicalSize ≤ pi.size) (clean : ¬ FullBad L)
    (run : Run2L L i j cur goal initial eq e)
    (fi : i.pi = Columns14.Internal.unpackHeader vk c pi) (oi : i.k = 3864)
    (hist : HistoryAt2L L (logicalPrefix2L (Columns14.Internal.unpackHeader vk c pi) front)
      (Columns14.Internal.unpackHeader vk c pi) e) :
    Bytes2L L pi initial e := by
  -- root₀ (physical 3768, logical 3864)
  have hroot0 : RootBytes2L 0 pi initial.1 := by
    have hsr : initial.1 = Wire.seedRoot i := seed_root2L run.first.seed.source.1
    rw [hsr]
    exact restored_root2L hlen 0 i fi oi
  -- root₁ (physical 5104, logical 5200)
  obtain ⟨u0, hfold0, hread0, hseed1⟩ := run.first.link
  have hroot1 : RootBytes2L 1 pi e.a.next.1 := by
    rw [seed_root2L hseed1.source.1]
    exact restored_root2L hlen 1 e.first.seedCur hist.milestones.seedCur.file
      (by have := hist.milestones.seedCur.pos; change e.first.seedCur.k = 5104 + 96; omega)
  -- high₀ (physical 5024..5104, logical 5120..5200)
  have hhigh0 : PolyLog2L.Source 0 pi L e.first.tail := by
    rw [PolyLog2L.Source, ite_eq_right (by decide : (0 : Fin 2) ≠ 1)]
    have hfit : highOffset2L 0 + 16 * highCount2L 0 ≤ pi.size := by
      have : highOffset2L 0 + 16 * highCount2L 0 ≤ minPhysicalSize := by decide
      omega
    obtain ⟨_, hbytes, _, hv0⟩ := take_ok hread0
    have hu0_pi : u0.pi = Columns14.Internal.unpackHeader vk c pi := by
      have := hist.milestones.seedCur.file; rw [hv0] at this; exact this
    have hu0_k : u0.k = 5120 := by
      have := hist.milestones.seedCur.pos; rw [hv0] at this; dsimp at this; omega
    have hslice : e.first.highBytes = pi.extract 5024 5104 := by
      rw [hbytes, hu0_pi, hu0_k]
      exact unpack_slice2L (off := 5024) (n := 80) (by decide)
        (by unfold minPhysicalSize pathStart2L at hlen; omega)
    refine ⟨hfit, ?_⟩
    intro idx hidx
    change idx < 5 at hidx
    unfold highE
    rw [e.first.highValid.2, getElem!_pos _ idx (by rw [Array.size_ofFn]; exact hidx),
        Array.getElem_ofFn, hslice]
    have h80 : 5024 + 80 ≤ pi.size := by unfold minPhysicalSize pathStart2L at hlen; omega
    exact congrArg FE2.toE2 (readE_slice pi 5024 5104 (16 * idx) h80 (by omega)).symm
  -- high₁ (via source_tail2L)
  have hhigh1 : PolyLog2L.Source 1 pi L e.last.rPoly := by
    obtain ⟨u1, u2, htag, hraw0, hraw1⟩ := run.last.reads
    obtain ⟨_, htag_eq, _, hu1⟩ := take_raw2L htag
    obtain ⟨_, _, hraw0_sz, _⟩ := take_raw2L hraw0
    obtain ⟨_, _, hraw1_sz, _⟩ := take_raw2L hraw1
    have hptag := physical_tag2L (vk := vk) (stmt := c) hlen
    have htag_pi : e.last.tag = pi.extract PolyLog2L.tokenAt (PolyLog2L.tokenAt + 32) := by
      rw [htag_eq, hist.tagCur.file, hist.tagCur.pos]
      simpa [tagOffset] using hptag.2
    have hlogged := run.last.logged
    rw [htag_pi] at hlogged
    have hrsz := (Recover10.checked_sound run.last.checked).1
    refine source_tail2L hptag.1 clean hraw0_sz hraw1_sz hrsz ?_ ?_ hlogged
    · intro idx hidx
      rw [checked_preserve run.last.checked idx (.inl hidx),
          getElem!_pos _ idx (by rw [Array.size_ofFn]; unfold omittedOffset terminalSize at *; omega),
          Array.getElem_ofFn, ite_eq_left hidx]
    · intro idx hlo hhi
      have hnot1 : ¬ idx < omittedOffset := by unfold omittedOffset omittedCount at *; omega
      have hnot2 : ¬ idx < omittedOffset + omittedCount := by omega
      rw [checked_preserve run.last.checked idx (.inr hlo),
          getElem!_pos _ idx (by rw [Array.size_ofFn]; exact hhi),
          Array.getElem_ofFn, ite_eq_right hnot1, ite_eq_right hnot2]
  exact ⟨hroot0, hroot1, hhigh0, hhigh1⟩

def LoadedChallenges2L (c : Digest) (pi : Proof) (L : Log) (e : Execution2L) : Prop :=
  ∀ s : X.St, pi.size ≤ 8 * outCap → (∀ x ∈ L, x.1.size < 2 ^ 64) →
    (extractorInput c pi L).length ≤ 2 ^ 64 → X.Inv s.M → XB.mem6B ≤ s.M.size →
    rd s.M pLSlot = toWord (posL pi.size) →
    let t := semXIR (crTape c pi L) stage2L s
    X.Inv t.M ∧ (∀ k, Input2L.Challenges2L k (e.blocks k) t.M) ∧
    ∀ z, regs ≤ z → (z < chB ∨ chEnd ≤ z) → (z < denseBase ∨ denseBase + 1632 ≤ z) →
      Outside2L z → rd t.M z = rd s.M z

theorem load_challenges2L {c : Digest} {pi : Proof} {L : Log} {e : Execution2L}
    (room : minPhysicalSize ≤ pi.size) (clean : ¬ FullBad L)
    (history : TrialCaptured2L c pi L e.blocks) :
    LoadedChallenges2L c pi L e :=
  fun s hp hq ht hs hz slot =>
    stage2L_sem c pi L s hp hq ht hs hz slot room clean e.blocks history

def Executed2L (L : Log) (vk c : Digest) (pi : Proof) : Prop :=
  minPhysicalSize ≤ pi.size ∧
  let packed := Columns14.Internal.unpackHeader vk c pi
  ∃ front a st u initial, ∃ last : NS, ∃ r : Compact.Result × Columns14.Internal.Extra, ∃ eq e,
    Columns14.Internal.expand packed = some front ∧
    front.size = Columns14.Internal.logicalSize ∧
    matchesHeader2L vk c front = true ∧
    (q0Q, a) ∈ L ∧ (digestBytes a ++ (front.extract 0 120).extract 0 56, st) ∈ L ∧
    Anchored L st ∧
    Success L (trialSeed2L .first)
      { pi := packed, st := st, k := frontPackedSize, path := pathStart2L } initial u ∧
    View2L packed front (logicalPrefix2L packed front) ∧
    replayPrefix2L c pi = logicalPrefix2L packed front ∧
    let x := r.2.combined (r.1.claim (Columns14.Internal.headerView front))
    Anchored L last.st ∧
    (∀ k : NS → OProg Bool, (k last).runLog L = some true →
      (driveN front [] Columns14.Internal.schedule (BEEP.Grid.privateStart u) k).runLog L = some true) ∧
    last.off = front.size ∧ last.buf.isEmpty = true ∧
    (Unified.Terminal.liveOk && Columns14.Internal.checkedData.1 && flagB) = true ∧
    Columns14.Internal.capture c front last.acc.reverse = some (r, []) ∧
    Run2L L { pi := packed, st := st, k := frontPackedSize, path := pathStart2L }
      u { u with st := last.st, pending := last.buf } x.v initial eq e ∧
    At2L L (logicalPrefix2L packed front) 38 u.st ∧
    At2L L (logicalPrefix2L packed front) 158 last.st ∧
    HistoryAt2L L (logicalPrefix2L packed front) packed e ∧
    TrialCaptured2L c pi L e.blocks ∧
    LoadedChallenges2L c pi L e ∧
    Bytes2L L pi initial e ∧
    eq.alphas.toList.length = 10 ∧ numBands ≤ eq.poly.size ∧
    project2LSpec x eq = eq.required.toE2

attribute [local irreducible] Compact.eval Unified.Terminal.liveOk Columns14.Internal.expand
  Columns14.Internal.capture Columns14.Internal.schedule P17B Lvm6.V.driveN trialSeed2L
  OpeningTrace2L verify2L layout2L stage2L

theorem executed2L {L : Log} {vk c : Digest} {pi : Proof}
    (valid : layout2L vk c pi = true) (accepted : (verify2L vk c pi).runLog L = some true)
    (clean : ¬ FullBad L) : Executed2L L vk c pi := by
  obtain ⟨hsz, hflag, front, a, st, u, initial, last, r, eq, t, hf, hfsz, hhdr,
    q₀, q₁, anchor, seeded, hanchL, hdrive, hoff, hbuf, hlive, hcap, hopen, hchk⟩ :=
    accepted_opening2L accepted
  obtain ⟨hlo, _, _, hpre⟩ := layout2L_replay valid hf
  have hal := hanchL (seed_run2L seeded anchor).1
  let packed := Columns14.Internal.unpackHeader vk c pi
  let iCur : Cursor := { pi := packed, st := st, k := frontPackedSize, path := pathStart2L }
  have hseed0 : Seeded2L L 0 initial iCur u := ⟨seeded, anchor⟩
  obtain ⟨e, hrun, _⟩ := execution2L hseed0 hal hopen
  have hp12 : 12368 ≤ packed.size := by
    change 12368 ≤ (Columns14.Internal.unpackHeader vk c pi).size
    have := (pieces2L vk c pi (by unfold minPhysicalSize pathStart2L at hlo; omega)).1
    unfold minPhysicalSize pathStart2L at hlo; omega
  have hview : View2L packed front (logicalPrefix2L packed front) := virtual_view2L hp12 hfsz
  have hnd : (L.map Prod.fst).Nodup := of_not_not fun h => clean (.inl h)
  obtain ⟨at38, at158, _, av⟩ := starting2L hview hnd q₀ q₁ seeded hdrive hbuf hrun hal
  have hhist : HistoryAt2L L (logicalPrefix2L packed front) packed e := history2L hview hrun av
  have hcap2 : TrialCaptured2L c pi L e.blocks := hhist.captured2L (by rw [hpre])
  have hload : LoadedChallenges2L c pi L e := load_challenges2L hlo clean hcap2
  have hbytes : Bytes2L L pi initial e := run_bytes2L hlo clean hrun rfl rfl hhist
  exact ⟨hlo, front, a, st, u, initial, last, r, eq, e, hf, hfsz, hhdr, q₀, q₁, anchor, seeded,
    hview, hpre, hal, hdrive, hoff, hbuf, hlive, hcap, hrun, at38, at158, hhist, hcap2, hload,
    hbytes, hchk⟩

theorem accepted_inputs2L {vk c : Digest} {pi : Proof} {L : Log}
    (hb : Cert.isB pi = true) (accepted : (dispatch2L vk c pi).runLog L = some true)
    (clean : ¬ FullBad L) :
    minPhysicalSize ≤ pi.size ∧ ∃ initial e, Bytes2L L pi initial e ∧
      TrialCaptured2L c pi L e.blocks ∧ LoadedChallenges2L c pi L e := by
  obtain ⟨_, _, valid, ok⟩ := terminal_accepted2L hb accepted
  obtain ⟨hlo, _, _, _, _, initial, _, _, _, e, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, hcap2, hload, hbytes, _⟩ := executed2L valid ok clean
  exact ⟨hlo, initial, e, hbytes, hcap2, hload⟩

/-! ### 6. `Trail2L`, `TrialFrozenRoot2L`, `Roots2L`, and `later_small2L` -/

theorem At2L.prev {L : Log} {v : Proof} {p : Nat} {s : Digest} (a : At2L L v (p + 1) s) :
    ∃ d, fmPrev (target2L v) zeroDL L p = some d ∧ (target2L v p d, s) ∈ L := by
  have h := a.answer
  rw [fmPrev, fmAns_eq, Option.bind_eq_some_iff] at h
  obtain ⟨d, hd, found⟩ := h
  obtain ⟨⟨q, x⟩, eq, rfl⟩ := Option.map_eq_some_iff.mp found
  have same := List.find?_some eq
  simp only [decide_eq_true_eq] at same
  change q = target2L v p d at same
  subst q
  exact ⟨d, hd, List.mem_of_find?_eq_some eq⟩

theorem size_target2L (v : Proof) (p : Nat) (s : Digest) :
    (digestBytes s ++ piece v (span2L p)).size ≤ queryCap := by
  have limit := (span2L_valid p).2.2
  have h : (digestBytes s).size = 32 := s.size_toArray
  rw [ByteArray.size_append, h, piece, ByteArray.size_extract]
  unfold queryCap
  omega

theorem target2L_separate {v : Proof} (hv : 13056 ≤ v.size) {p : Nat} (hp : 0 < p) (s : Digest) :
    ¬ Layer2L.IsMerkleSize (target2L v p s).size := by
  apply Layer2L.not_merkle_of_aligned
  obtain ⟨_, hdiv, _⟩ := span2L_valid p
  have cap := live_span2L p
  rw [target2L, ite_eq_right hp.ne', ByteArray.size_append,
      show (digestBytes s).size = 32 from s.size_toArray, piece, ByteArray.size_extract]
  omega

structure Trail2L (L : Log) (v : Proof) (t : Log) (p : Nat) (s : Digest) : Prop where
  len : t.length = p
  last : ∃ q, t.head? = some (q, s)
  data : ∀ i < p, ∃ d a, t.reverse[i]? = some (target2L v i d, a) ∧
    fmAns (target2L v) zeroDL L i = some a

attribute [local irreducible] span2L

theorem At2L.trail {L : Log} {v : Proof} {p : Nat} {s : Digest} (a : At2L L v p s)
    (ver : (piece v (span2L 1)).data.getD 7 0 = 3) :
    ∃ t, History L (target2L v p s) t ∧ Trail2L L v t p s := by
  induction p generalizing s with
  | zero => exact False.elim (Nat.lt_irrefl _ a.pos)
  | succ p ih =>
    obtain ⟨d, prev, mem⟩ := a.prev
    rw [target2L, ite_eq_right (Nat.succ_ne_zero _)]
    cases p with
    | zero =>
      rw [target2L, ite_eq_left rfl] at mem
      refine ⟨_, .start mem ver (size_target2L v 1 s), rfl, ⟨_, rfl⟩, ?_⟩
      intro i hi
      have : i = 0 := by omega
      subst i
      exact ⟨d, s, rfl, a.answer⟩
    | succ p =>
      obtain ⟨t, h, tr⟩ := ih (s := d) ⟨a.unique, Nat.succ_pos _, prev⟩
      refine ⟨_, .next h mem (size_target2L v _ s), congrArg Nat.succ tr.len, ⟨_, rfl⟩, ?_⟩
      intro i hi
      rw [List.reverse_cons]
      by_cases lt : i < p + 1
      · rw [List.getElem?_append_left (by rw [List.length_reverse, tr.len]; exact lt)]
        exact tr.data i lt
      · have : i = p + 1 := by omega
        subst i
        refine ⟨d, s, ?_, a.answer⟩
        rw [List.getElem?_append_right (by rw [List.length_reverse, tr.len]), List.length_reverse,
            tr.len, Nat.sub_self]; rfl

theorem Trail2L.pieces {L R t : Log} {v w : Proof} {p q : Nat} {s d : Digest}
    (a : Trail2L L v t p s) (b : Trail2L R w t q d) {i : Nat} (lo : 0 < i) (hi : i < p) :
    piece v (span2L i) = piece w (span2L i) := by
  obtain ⟨x, y, h, _⟩ := a.data i hi
  obtain ⟨z, u, g, _⟩ := b.data i (by rw [← b.len, a.len]; exact hi)
  rw [h, Option.some.injEq, Prod.mk.injEq] at g
  have eq := g.1
  rw [target2L, target2L, ite_eq_right lo.ne', ite_eq_right lo.ne'] at eq
  exact (previous_eq eq).2

theorem At2L.trail_for {L : Log} {v : Proof} {p : Nat} {s : Digest} (a : At2L L v p s)
    (hp : 2 ≤ p) (ver : (piece v (span2L 1)).data.getD 7 0 = 3)
    (buf : ByteArray) (cap : (digestBytes s ++ buf).size ≤ queryCap) :
    ∃ t, History L (digestBytes s ++ buf) t ∧ Trail2L L v t p s := by
  obtain ⟨t, h, tr⟩ := a.trail ver
  have two : 2 ≤ t.length := tr.len.symm ▸ hp
  refine ⟨t, ?_, tr⟩
  rw [target2L, ite_eq_right a.pos.ne'] at h
  generalize eq : digestBytes s ++ piece v (span2L p) = q at h
  cases h with
  | start => simp at two
  | next past mem _ =>
    rw [(previous_eq eq).1] at cap ⊢
    exact .next past mem cap

theorem At2L.fold_history {L : Log} {v : Proof} {k : Fin 2} {b : Block2L} {c u : Cursor}
    {ss : Array Sample} (a : At2L L v (startAt2L k) c.st)
    (ver : (piece v (span2L 1)).data.getD 7 0 = 3)
    (empty : c.pending = .empty) (layout : b.Layout L c u ss) :
    ∃ t, History L b.first.segment.query t ∧ Trail2L L v t (startAt2L k) c.st := by
  obtain ⟨_, _, _, _, _, _, _, _, h, _⟩ := layout
  obtain ⟨x, n, hx, hn, e, _⟩ := h.payload
  rw [e, empty, ByteArray.empty_append]
  apply a.trail_for (by fin_cases k <;> decide) ver
  rw [ByteArray.size_append, ByteArray.size_append, hx, hn,
      show (digestBytes c.st).size = 32 from c.st.size_toArray]
  decide

theorem prior_at2L {L : Log} {v : Proof} {p : Nat} {s d : Digest} (clean : ¬ FullBad L)
    (a : At2L L v (p + 1 + 1) d) (h : (digestBytes s, d) ∈ L) : At2L L v (p + 1) s := by
  obtain ⟨z, e, mem⟩ := a.prev
  have nd : (L.map Prod.snd).Nodup := of_not_not fun bad => clean (.inr (.inl bad))
  have eq := congrArg Prod.fst (List.inj_on_of_nodup_map nd mem h rfl)
  change target2L v (p + 1) z = digestBytes s at eq
  rw [target2L, ite_eq_right (Nat.succ_ne_zero _)] at eq
  have same := (previous_eq (eq.trans (ByteArray.append_empty (b := digestBytes s)).symm)).1
  subst s
  exact ⟨a.unique, by omega, e⟩

theorem at_draw2L {L : Log} {v : Proof} {q : ByteArray} {n p : Nat} {d : Digest}
    (clean : ¬ FullBad L) {x : Draw n} (fin : BEEP.Finish L q d x)
    (a : At2L L v (p + n) d) (i : Fin n) : At2L L v (p + i.val + 1) (x i) := by
  induction n generalizing p q with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [BEEP.Finish] at fin
    cases i using Fin.cases with
    | zero =>
      cases n with
      | zero =>
        have e := fin.2
        rw [BEEP.Finish] at e
        have h : digestBytes (x 0) ++ ByteArray.empty = digestBytes d ++ ByteArray.empty := by rw [e]
        rw [(previous_eq h).1]
        exact a
      | succ n =>
        have h := ih (p := p + 1) fin.2 (by rwa [show p + 1 + (n + 1) = p + (n + 1 + 1) by omega]) 0
        have g := fin.2
        rw [BEEP.Finish] at g
        exact prior_at2L clean h g.1
    | succ i =>
      have h := ih (p := p + 1) fin.2 (by rwa [show p + 1 + n = p + (n + 1) by omega]) i
      rw [Fin.val_succ, show p + (i.val + 1) + 1 = p + 1 + i.val + 1 by omega]
      exact h

def drawsAt2L (t : Log) (p n : Nat) : Draw n := fun i => Machine.Chain.digestAt t (p + i.val)
def seedBuffer2L (t : Log) (p : Nat) : ByteArray := (queryAt t (p + 36)).extract 32 128
def samplesAt2L (t : Log) (p : Nat) : Array Sample := seedSamples2L (drawsAt2L t p 36) (seedBuffer2L t p)
def rootAt2L (t : Log) (k : Fin 2) : Digest :=
  let q := queryAt t (seedRootAt2L k)
  win q (q.size - 40)
def highAt2L (t : Log) : ByteArray := (queryAt t 183).extract 32 112

theorem Trail2L.drawsAt {L t : Log} {v : Proof} {m p n : Nat} {s d : Digest} {q : ByteArray}
    (h : Trail2L L v t m s) (clean : ¬ FullBad L) {x : Draw n}
    (fin : BEEP.Finish L q d x) (a : At2L L v (p + n) d) (hi : p + n ≤ m) :
    drawsAt2L t p n = x := by
  funext i
  obtain ⟨z, u, hz, hu⟩ := h.data (p + i.val) (by omega)
  have e : u = x i := Option.some.inj (hu.symm.trans (at_draw2L clean fin a i).answer)
  rw [drawsAt2L, Machine.Chain.digestAt, hz, e]
  rfl

theorem Trail2L.seedBuffer {L t : Log} {v : Proof} {m p : Nat} {s : Digest}
    (h : Trail2L L v t m s) (hi : p + 36 < m) :
    seedBuffer2L t p = (piece v (span2L (p + 36))).extract 0 96 := by
  obtain ⟨z, u, hz, _⟩ := h.data (p + 36) hi
  rw [seedBuffer2L, queryAt, hz, Option.getD_some, target2L, ite_eq_right (by omega)]
  have hs : (digestBytes z).size = 32 := z.size_toArray
  rw [ByteArray.extract_append_right_exact _ _ _ _ hs.le, hs]

theorem Trail2L.samplesAt {L t : Log} {v : Proof} {m p : Nat} {s : Digest}
    {k : Fin 2} {initial : Digest × Array Sample} {c u : Cursor}
    (h : Trail2L L v t m s) (clean : ¬ FullBad L) (hi : p + 36 < m)
    (seed : Seeded2L L k initial c u) (a : At2L L v (p + 36) u.st)
    (buf : (piece v (span2L (p + 36))).extract 0 96 = u.pending) :
    samplesAt2L t p = initial.2 := by
  obtain ⟨run, anchor⟩ := seed.source
  obtain ⟨seg, _, _, _, fin, samples, _⟩ := seed_capture2L run anchor
  rw [samplesAt2L, h.drawsAt clean fin a hi.le, h.seedBuffer hi, buf, samples]

theorem Trail2L.seed_query {L t pre tail : Log} {v : Proof} {m p : Nat} {s : Digest}
    {q : ByteArray} {k : Fin 2} {initial : Digest × Array Sample} {c u : Cursor}
    (h : Trail2L L v t m s) (clean : ¬ FullBad L) (hi : p + 36 ≤ m)
    (seed : Seeded2L L k initial c u) (a : At2L L v (p + 36) u.st)
    (eq : L = pre ++ tail) (hist : History pre q t) :
    queryAt t p = Wire.seedQuery c := by
  obtain ⟨run, anchor⟩ := seed.source
  obtain ⟨seg, _, query, _, fin, _⟩ := seed_capture2L run anchor
  obtain ⟨z, d, hz, hd⟩ := h.data p (by omega)
  have he : d = seg.draw 0 := Option.some.inj (hd.symm.trans (at_draw2L clean fin a 0).answer)
  have mem := hist.sub _ (List.mem_reverse.mp (List.mem_iff_getElem?.mpr ⟨p, hz⟩))
  have sub : (target2L v p z, d) ∈ L := by rw [eq]; exact List.mem_append_left _ mem
  rw [BEEP.Finish] at fin
  have nd : (L.map Prod.snd).Nodup := of_not_not fun bad => clean (.inr (.inl bad))
  rw [queryAt, hz, Option.getD_some]
  exact (congrArg Prod.fst (List.inj_on_of_nodup_map nd sub fin.1 he)).trans query

theorem Trail2L.rootAt {L t pre tail : Log} {v : Proof} {m : Nat} {s : Digest}
    {q : ByteArray} {k : Fin 2} {initial : Digest × Array Sample} {c u : Cursor}
    (h : Trail2L L v t m s) (clean : ¬ FullBad L) (hi : seedRootAt2L k + 36 ≤ m)
    (seed : Seeded2L L k initial c u) (a : At2L L v (seedRootAt2L k + 36) u.st)
    (eq : L = pre ++ tail) (hist : History pre q t) :
    rootAt2L t k = initial.1 := by
  have size := (seed_logged2L seed.source.1).1
  simp only [rootAt2L, h.seed_query clean hi seed a eq hist, Wire.seed_suffix c size,
    seed_root2L seed.source.1]

def sampleOffset2L : Fin 2 → Nat := ![3904, 5240]
def virtualSamples2L : Fin 2 → Nat := ![160, 5928]

theorem sample_span2L (k : Fin 2) :
    (span2L (seedRootAt2L k + 36)).1 = virtualSamples2L k ∧
    96 ≤ (span2L (seedRootAt2L k + 36)).2 := by
  fin_cases k <;> decide +kernel

theorem sample_piece2L {π front v : Proof} (h : View2L π front v) (k : Fin 2) :
    (piece v (span2L (seedRootAt2L k + 36))).extract 0 96 =
      π.extract (sampleOffset2L k) (sampleOffset2L k + 96) := by
  obtain ⟨eq, size⟩ := sample_span2L k
  rw [piece, eq, ByteArray.extract_extract, Nat.add_zero, Nat.min_eq_left (by omega)]
  fin_cases k
  · exact h.seed 3904 4000 (by decide) (by decide) (by decide)
  · exact h.disk 5240 5336 (by decide) (by decide) (by decide)

theorem Trail2L.seed_samples {L t : Log} {π front v : Proof} {m : Nat} {s : Digest}
    {k : Fin 2} {initial : Digest × Array Sample} {c u : Cursor}
    (h : Trail2L L v t m s) (clean : ¬ FullBad L) (view : View2L π front v)
    (hi : seedRootAt2L k + 36 < m) (seed : Seeded2L L k initial c u)
    (a : At2L L v (seedRootAt2L k + 36) u.st)
    (buf : u.pending = π.extract (sampleOffset2L k) (sampleOffset2L k + 96)) :
    samplesAt2L t (seedRootAt2L k) = initial.2 :=
  h.samplesAt clean hi seed a ((sample_piece2L view k).trans buf.symm)

theorem Trail2L.digestAt {L t : Log} {v : Proof} {m p : Nat} {s d : Digest}
    (h : Trail2L L v t m s) (hi : p < m) (a : fmAns (target2L v) zeroDL L p = some d) :
    Machine.Chain.digestAt t p = d := by
  obtain ⟨z, u, hz, hu⟩ := h.data p hi
  rw [Machine.Chain.digestAt, hz, Option.getD_some]
  exact Option.some.inj (hu.symm.trans a)

theorem Trail2L.pairAt {L t : Log} {v : Proof} {m p : Nat} {s : Digest} {ab : FE2 × FE2}
    (h : Trail2L L v t m s) (hi : p + 1 < m) (a : Queried2L L v p ab) :
    Machine.Chain.pairAt t p = ab := by
  obtain ⟨d, e, hd, he, ha, hb⟩ := a
  rw [Machine.Chain.pairAt, h.digestAt (by omega) hd, h.digestAt hi he]
  exact Prod.ext (FE2.toE2_injective ha) (FE2.toE2_injective hb)

def challengesAt2L (t : Log) (p : Nat) : Array (FE2 × FE2) :=
  Array.ofFn fun j : Fin 5 => Machine.Chain.pairAt t (p + delta2L j.val)

theorem Trail2L.challengesAt {L t : Log} {v : Proof} {m p : Nat} {s : Digest}
    {cs : Array (FE2 × FE2)} (h : Trail2L L v t m s) (hi : p + 24 ≤ m)
    (a : Captured2L L v p cs) : challengesAt2L t p = cs := by
  apply Array.ext
  · rw [challengesAt2L, Array.size_ofFn, a.1]
  intro i _ hi'
  let j : Fin 5 := ⟨i, by rw [← a.1]; exact hi'⟩
  have small : delta2L j.val ≤ 22 := by generalize j = j'; fin_cases j' <;> decide
  have e := h.pairAt (p := p + delta2L j.val) (by omega) (a.2 j)
  simp only [challengesAt2L, Array.getElem_ofFn]
  exact e.trans (getElem!_pos cs i hi')

theorem Trail2L.highAt {L t pre tail : Log} {v : Proof} {m : Nat} {s : Digest}
    {q : ByteArray} {st z : PartialOpening2L} {c : Cursor} {e : Early2L}
    (h : Trail2L L v t m s) (clean : ¬ FullBad L) (hi : 219 ≤ m)
    (seed : ∃ u, Folded2L L 0 st c u e.block e.ss e.y ∧
      Success L (takeBytes 80) u e.highBytes e.seedCur ∧
      Seeded2L L 1 z.next e.seedCur e.request.cursor)
    (a : At2L L v 219 e.request.cursor.st)
    (eq : L = pre ++ tail) (hist : History pre q t) :
    highAt2L t = e.highBytes := by
  obtain ⟨u, fold, read, run⟩ := seed
  have empty := fold.pending
  obtain ⟨_, _, sz, hw⟩ := take_ok read
  have pen : e.seedCur.pending = e.highBytes := by
    rw [hw]; exact (congrArg (· ++ e.highBytes) empty).trans ByteArray.empty_append
  have size : (digestBytes e.seedCur.st).size = 32 := e.seedCur.st.size_toArray
  rw [highAt2L, h.seed_query (p := 183) clean hi run a eq hist, Wire.seedQuery,
      ByteArray.extract_append_right_exact _ _ _ _ size.le, size, pen]
  change ((e.highBytes ++ _) ++ _).extract 0 80 = _
  rw [ByteArray.extract_append_left_exact _ _ _ _ (by rw [ByteArray.size_append]; omega),
      ByteArray.extract_append_left_exact _ _ _ _ sz.ge, ← sz, ByteArray.extract_zero_size]

/-! ### 7. `trial_frozen_sub2L`, `TrialFrozenRoot2L`, `Roots2L`, `later_small2L` -/

theorem trial_frozen_sub2L {L pre tail : Log} {l : Layer2L} {root : Digest} {j : Fin L.length}
    (e : TrialRoot2L l L root j) (eq : L = pre ++ tail) (early : j.val < pre.length) :
    Machine.frozenPrefix pre root = L.take (j.val + 1) := by
  have sub : pre = L.take pre.length := by rw [eq, List.take_left]
  have mem : root ∈ pre.map Prod.snd := by
    obtain ⟨x, y, h⟩ := e.query
    rw [sub]
    exact List.mem_map.mpr ⟨_, List.mem_iff_getElem.mpr ⟨j.val, by simp; omega,
      by rw [List.getElem_take, h]⟩, rfl⟩
  let i := (pre.map Prod.snd).idxOf root
  have hi : i < pre.length := by simpa [i] using List.idxOf_lt_length_iff.mpr mem
  have val : pre[i].2 = root := by
    simpa only [List.getElem_map] using List.getElem_idxOf (List.idxOf_lt_length_iff.mpr mem)
  have get : pre[i] = L[i]'(by rw [eq]; simp; omega) := by
    have h : (L.take pre.length)[i]'(by rw [← sub]; exact hi) = pre[i] := by simp only [← sub]
    rw [← h, List.getElem_take]
  rw [get] at val
  have same := congrArg Fin.val (e.unique ⟨i, by rw [eq]; simp; omega⟩ val)
  change pre.take (i + 1) = _
  change i = j.val at same
  rw [same, sub, List.take_take, min_eq_left early]

theorem Trail2L.frozen {L t pre tail : Log} {v : Proof} {m : Nat} {s : Digest}
    {q : ByteArray} {k : Fin 2} {initial : Digest × Array Sample} {c u : Cursor}
    {j : Fin L.length}
    (h : Trail2L L v t m s) (clean : ¬ FullBad L) (hi : seedRootAt2L k + 36 ≤ m)
    (seed : Seeded2L L k initial c u) (a : At2L L v (seedRootAt2L k + 36) u.st)
    (eq : L = pre ++ tail) (hist : History pre q t) (entry : TrialRoot2L (tree2L k) L initial.1 j) :
    Machine.frozenPrefix pre (rootAt2L t k) = L.take (j.val + 1) := by
  rw [h.rootAt clean hi seed a eq hist]
  refine trial_frozen_sub2L entry eq ?_
  obtain ⟨d, mem⟩ := queryAt_mem (t := t) (p := seedRootAt2L k) (by rw [h.len]; omega)
  rw [h.seed_query clean hi seed a eq hist] at mem
  obtain ⟨i, lt, get⟩ := List.mem_iff_getElem.mp (hist.sub _ mem)
  have size := (seed_logged2L seed.source.1).1
  obtain ⟨x, y, hxy⟩ := entry.query
  have large : i < L.length := by rw [eq, List.length_append]; omega
  have get' : L[i].1 = Wire.seedQuery c := by simp only [eq, List.getElem_append_left lt, get]
  have present : ((tree2L k).pair 1 x y, Wire.seedRoot c) ∈ L := by
    rw [← seed_root2L seed.source.1]
    exact List.mem_iff_getElem.mpr ⟨j.val, j.isLt, hxy⟩
  have early := Wire.seed_before c size (Machine.Chain.capped_entry hist mem) clean ⟨i, large⟩ get' present
  rw [← seed_root2L seed.source.1] at early
  obtain ⟨z, hz, hget⟩ := List.mem_iff_getElem.mp early
  rw [List.length_take] at hz
  change z < min i L.length at hz
  rw [List.getElem_take] at hget
  have same := congrArg Fin.val (entry.unique ⟨z, by omega⟩ (congrArg Prod.snd hget))
  change z = j.val at same
  omega

theorem linked_preimage2L {l : Layer2L} {root : Digest} {L : Log} {i : Nat} {d : Digest}
    (h : Linked2L l root L i d) :
    (i = 1 ∧ d = root) ∨ ∃ a b, (l.pair 1 a b, root) ∈ L := by
  induction h with
  | top => exact .inl ⟨rfl, rfl⟩
  | @left i a b d he _ ih | @right i a b d he _ ih =>
    right
    rcases ih with ⟨rfl, rfl⟩ | h
    · exact ⟨a, b, he⟩
    · exact h

theorem trial_cutoff2L {L : Log} {c t : Cursor} {l : Layer2L} {initial : Digest × Array Sample}
    (h : Success L (trialSeed2L l) c initial t) (ha : Anchored L c.st)
    (hu : (L.map Prod.fst).Nodup) :
    initial.1 = Wire.seedRoot c ∧ Machine.Chain L (Wire.seedQuery c) ∧ c.k + 40 ≤ c.pi.size ∧
    ∃ i : Fin L.length, L[i.val].1 = Wire.seedQuery c ∧ Wire.ticket L[i.val].2 < fee l.seedPrice ∧
      ∀ j : Fin L.length, L[j.val].1 = Wire.seedQuery c → j = i := by
  obtain ⟨hn, i, d, hi, hp⟩ := seed_logged2L h
  obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.mp hi
  refine ⟨seed_root2L h, ha.extend _, hn, ⟨i, lt⟩, congrArg Prod.fst e, ?_, ?_⟩
  · simpa only [e] using hp
  · intro j hj
    have eq : (L.map Prod.fst)[j.val]'(by simp) = (L.map Prod.fst)[i]'(by simpa using lt) := by
      simpa only [List.getElem_map, e] using hj
    exact Fin.ext (hu.getElem_inj_iff.mp eq)

structure TrialFrozenRoot2L (l : Layer2L) (L : Log) (root : Digest) (i : Fin L.length) : Prop where
  small : L[i.val].1.size ≤ queryCap
  chain : Machine.Chain L L[i.val].1
  paid : Wire.ticket L[i.val].2 < fee l.seedPrice
  unique : ∀ j : Fin L.length, L[j.val].1 = L[i.val].1 → j = i
  early : ∀ q, (q, root) ∈ L → (q, root) ∈ L.take i.val

theorem frozen_seed2L {L : Log} {l : Layer2L} {initial : Digest × Array Sample} {c t : Cursor}
    (h : Success L (trialSeed2L l) c initial t) (ha : Anchored L c.st)
    (hb : ¬ FullBad L) (size : c.pending.size + 72 ≤ queryCap) :
    ∃ i : Fin L.length, TrialFrozenRoot2L l L initial.1 i := by
  obtain ⟨root, chain, hn, i, hi, paid, unique⟩ :=
    trial_cutoff2L h ha (of_not_not fun e => hb (.inl e))
  have hs : (Wire.seedQuery c).size ≤ queryCap := by
    simp only [Wire.seedQuery, ByteArray.size_append, ByteArray.size_extract,
      show (digestBytes c.st).size = 32 from c.st.size_toArray]
    omega
  rw [root]
  refine ⟨i, by rwa [hi], ?_, paid, ?_, fun _ hq => Wire.seed_before c hn hs hb i hi hq⟩
  · rwa [hi]
  · rwa [hi]

theorem frozen_next2L {L : Log} {st z : PartialOpening2L} {i d c w : Cursor} {f : Early2L}
    (run : EarlyAt2L L st z i d c w f) (clean : ¬ FullBad L) :
    ∃ idx, TrialFrozenRoot2L .last L z.next.1 idx := by
  obtain ⟨u, fold, read, seed⟩ := run.link
  have empty := fold.pending
  obtain ⟨_, _, size, hw⟩ := take_ok read
  have hpen : f.seedCur.pending.size = 80 := by
    rw [hw]; simp [empty, size]
  exact frozen_seed2L seed.source.1 seed.source.2 clean (by rw [hpen]; decide)

theorem preimage_of_evidence2L {L : Log} {l : Layer2L} {root : Digest} {cs : Array (FE2 × FE2)}
    {poly : Array FE2} {ps : List Nat} {u : Cursor} {out : Array Sample}
    (hlen : ps.length = l.draws) (ev : Evidence2L l root L cs poly ps u #[] out) :
    ∃ a b, (l.pair 1 a b, root) ∈ L := by
  cases ev with
  | done => cases l <;> cases hlen
  | @step p _ _ _ _ _ _ _ _ _ op =>
    obtain ⟨hp, _, _, _, link⟩ := op
    have low := (l.leaf_range p hp).1
    have big : 1 < l.sites := by cases l <;> decide
    exact (linked_preimage2L link).resolve_left (by rintro ⟨e, _⟩; omega)

theorem root_of_evidence2L {L : Log} {l : Layer2L} {root : Digest} {cs : Array (FE2 × FE2)}
    {poly : Array FE2} {ps : List Nat} {u : Cursor} {out : Array Sample} {i : Fin L.length}
    (hlen : ps.length = l.draws) (ev : Evidence2L l root L cs poly ps u #[] out)
    (seed : TrialFrozenRoot2L l L root i) (clean : ¬ FullBad L) :
    ∃ j, TrialRoot2L l L root j ∧ j.val < i.val := by
  obtain ⟨a, b, mem⟩ := preimage_of_evidence2L hlen ev
  obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp (seed.early _ mem)
  rw [List.length_take] at hj
  rw [List.getElem_take] at he
  have nd : (L.map Prod.snd).Nodup := of_not_not fun e => clean (.inr (.inl e))
  refine ⟨⟨j, by omega⟩, ⟨⟨a, b, he⟩, by dsimp; omega, ?_⟩, by dsimp; omega⟩
  intro k hk
  have eq : (L.map Prod.snd)[k.val]'(by simp) = (L.map Prod.snd)[j]'(by simp; omega) := by
    simpa only [List.getElem_map, he] using hk
  exact Fin.ext (nd.getElem_inj_iff.mp eq)

structure Roots2L (L : Log) (initial : Digest × Array Sample) (e : Execution2L) where
  j₀ : Fin L.length
  j₁ : Fin L.length
  first : TrialRoot2L .first L initial.1 j₀
  last : TrialRoot2L .last L e.a.next.1 j₁

theorem roots_of_run2L {L : Log} {i j c : Cursor} {goal : FE2}
    {initial : Digest × Array Sample} {eq : Equation} {e : Execution2L}
    (run : Run2L L i j c goal initial eq e) (clean : ¬ FullBad L)
    (room : i.pending.size + 72 ≤ queryCap) :
    Nonempty (Roots2L L initial e) := by
  obtain ⟨_, s₀⟩ := frozen_seed2L run.first.seed.source.1 run.first.seed.source.2 clean room
  obtain ⟨_, s₁⟩ := frozen_next2L run.first clean
  obtain ⟨_, _, _, hlen0, hev0⟩ := run.first.auth.draw
  obtain ⟨_, _, _, _, _, _, hlen1, hev1⟩ := run.last.drawn
  obtain ⟨j₀, e₀, _⟩ := root_of_evidence2L hlen0 hev0 s₀ clean
  obtain ⟨j₁, e₁, _⟩ := root_of_evidence2L hlen1 hev1 s₁ clean
  exact ⟨⟨j₀, j₁, e₀, e₁⟩⟩

private theorem after_root2L {pi : Proof} {L : Log} {k : Fin 2} {r d : Digest}
    {j i : Fin L.length} (bytes : RootBytes2L k pi r)
    (entry : TrialRoot2L (tree2L k) L r j)
    (actual : RootBytes2L k pi d) (seed : TrialFrozenRoot2L (tree2L k) L d i) :
    ∃ n : Fin L.length, j.val < n.val ∧ L[n.val].1.size ≤ 2 ^ 20 := by
  have same := (root_eq2L bytes).symm.trans (root_eq2L actual)
  subst d
  obtain ⟨a, b, h⟩ := entry.query
  obtain ⟨n, hn, eq⟩ := List.mem_iff_getElem.mp (seed.early _ (List.mem_iff_getElem.mpr ⟨j.val, j.isLt, h⟩))
  rw [List.length_take] at hn
  rw [List.getElem_take] at eq
  have hj := congrArg Fin.val (entry.unique ⟨n, by omega⟩ (congrArg Prod.snd eq))
  change n = j.val at hj
  exact ⟨i, by omega, seed.small⟩

theorem later_small2L {vk c : Digest} {pi : Proof} {L : Log} (clean : ¬ FullBad L)
    (hb : Cert.isB pi = true) (accepted : (dispatch2L vk c pi).runLog L = some true) :
    Later2L pi L := by
  intro k r j bytes entry
  obtain ⟨_, _, valid, ok⟩ := terminal_accepted2L hb accepted
  obtain ⟨_, _, _, _, _, initial, _, _, _, e, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hrun, _, _, _, _, _, hbytes, _⟩ := executed2L valid ok clean
  fin_cases k
  · obtain ⟨i, s₀⟩ := frozen_seed2L hrun.first.seed.source.1 hrun.first.seed.source.2 clean (by unfold queryCap; change 0 + 72 ≤ 2 ^ 20; omega)
    exact after_root2L bytes entry hbytes.root₀ s₀
  · obtain ⟨i, s₁⟩ := frozen_next2L hrun.first clean
    exact after_root2L bytes entry hbytes.root₁ s₁

end
end Packed674.S2.History2L
