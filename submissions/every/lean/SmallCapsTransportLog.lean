import SmallCapsRestore
import SmallCapsOpenLog
import SmallCapsDense

set_option autoImplicit false

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm6.V
open RecursionFast.Multiproof

namespace Schedule
variable {A B : Type} (P : Prims A) (Q : Prims B) (levs : List Lev)
variable (R : A → B → Prop)
variable (skip : R P.skip Q.skip)
variable (seq : ∀ a b x y, R a x → R b y → R (P.seq a b) (Q.seq x y))
variable (rd : ∀ w, R (P.rd w) (Q.rd w))
variable (draw : ∀ chk upd, R (P.draw chk upd) (Q.draw chk upd))
variable (cap : ∀ ht wd, R (P.cap ht wd) (Q.cap ht wd))
variable (reset : R P.reset Q.reset)
variable (opn : ∀ i, R (P.opn i) (Q.opn i))

include skip seq in
theorem repeats (a : A) (b : B) (h : R a b) (n : Nat) :
    R (P.rep a n) (Q.rep b n) := by
  induction n with
  | zero => exact skip
  | succ n ih => exact seq _ _ _ _ h ih

include skip seq draw in
theorem positions (ht : Nat) (cs : List Nat) :
    R (P.posRest ht cs) (Q.posRest ht cs) := by
  induction cs with
  | nil => exact skip
  | cons c cs ih => exact seq _ _ _ _ (draw _ _) ih

include skip seq rd draw cap reset opn in
theorem item (a : Lvm6.V.Item) : R (P.item levs a) (Q.item levs a) := by
  cases a with
  | E n => exact repeats P Q R skip seq _ _ (rd 16) n
  | K n => exact repeats P Q R skip seq _ _ (rd 8) n
  | cap i => exact cap _ _
  | G g => exact seq _ _ _ _ (rd 8) (draw _ _)
  | D n => exact repeats P Q R skip seq _ _ (draw _ _) n
  | B => exact draw _ _
  | pos i g =>
    exact seq _ _ _ _ reset (seq _ _ _ _ (rd 8)
      (seq _ _ _ _ (draw _ _) (positions P Q R skip seq draw _ _)))
  | «open» i => exact opn i

include skip seq rd draw cap reset opn in
theorem walk (actions : List Lvm6.V.Item) : R (P.walk levs actions) (Q.walk levs actions) := by
  induction actions with
  | nil => exact skip
  | cons a actions ih => exact seq _ _ _ _ (item P Q levs R skip seq rd draw cap reset opn a) ih

end Schedule

/-- A successful opening driver reaches a successful continuation. -/
def Forwards (p : Step) : Prop :=
  ∀ s k log out, (p s k).runLog log = some (some out) →
    ∃ s', (k s').runLog log = some (some out)

theorem walk_forwards (front : Proof) (levs : List Lev) (actions : List Lvm6.V.Item) :
    Forwards ((primitives front levs).walk levs actions) := by
  let P := primitives front levs
  refine Schedule.walk P P levs (fun a _ => Forwards a) ?_ ?_ ?_ ?_ ?_ ?_ ?_ actions
  · intro s k log out h
    exact ⟨s, h⟩
  · intro a b _ _ ha hb s k log out h
    obtain ⟨s', tail⟩ := ha _ _ _ _ h
    exact hb _ _ _ _ tail
  · intro w s k log out h
    simp only [P, primitives] at h
    split at h
    · simp [OProg.runLog] at h
    · exact ⟨_, h⟩
  · intro chk upd s k log out h
    simp only [P, primitives] at h
    split at h
    · rw [log_query] at h
      cases e : logDigest log (digestBytes s.cursor.st ++ s.cursor.buf) with
      | none => simp [e] at h
      | some d =>
        simp only [e, Option.bind] at h
        split at h
        · exact ⟨_, h⟩
        · simp [OProg.runLog] at h
    · simp [OProg.runLog] at h
  · intro ht wd s k log out h
    simp only [P, primitives] at h
    split at h
    · simp [OProg.runLog] at h
    · exact ⟨_, h⟩
  · intro s k log out h
    exact ⟨_, h⟩
  · intro i s k log out h
    simp only [P, primitives] at h
    split at h
    · rename_i co ht wd f _ _
      split at h
      · simp [OProg.runLog] at h
      · rw [RecursionFast.Multiproof.runLog_bind] at h
        cases e : (openCompressed (ht-capOfL levs ht wd) (if i = 0 then 24 else 0)
            (rowTailOf front s.cursor.acc i).bytes (8*min (occL levs ht wd) wd)
            (rowTailOf front s.cursor.acc i).fill s.cursor.ps s.read).runLog log with
        | none => simp [e] at h
        | some result =>
          cases result with
          | none => simp [e, Option.bind, OProg.runLog] at h
          | some batch =>
            obtain ⟨opened, next⟩ := batch
            simp only [e, Option.bind] at h
            split at h
            · split at h
              · simp [OProg.runLog] at h
              · exact ⟨_, h⟩
            · simp [OProg.runLog] at h
    · simp [OProg.runLog] at h

/-- A successful continuation consumes a prefix of the restored opening list
and also accepts with the row-major reader. -/
def Supports (raw : Proof) (opened : List ByteArray)
    (compactK : Driver → OProg (Option Decoded)) (rawK : NS → OProg Bool) : Prop :=
  ∀ s log, (compactK s).runLog log = some (some (raw, opened)) →
    s.openings.toList <+: opened ∧ (rawK s.cursor).runLog log = some true

def Refines (raw : Proof) (opened : List ByteArray) (p : Step) (q : NStep) : Prop :=
  ∀ k k', Supports raw opened k k' →
    Supports raw opened (fun s => p s k) (fun s => q s k')

theorem skip_refines (front raw : Proof) (opened : List ByteArray) (levs : List Lev) :
    Refines raw opened (primitives front levs).skip (PN raw levs).skip := by
  intro k k' hk
  exact hk

theorem seq_refines (front raw : Proof) (opened : List ByteArray) (levs : List Lev)
    (p q : Step) (p' q' : NStep)
    (hp : Refines raw opened p p') (hq : Refines raw opened q q') :
    Refines raw opened ((primitives front levs).seq p q) ((PN raw levs).seq p' q') := by
  intro k k' hk
  exact hp _ _ (hq _ _ hk)

theorem read_refines {front raw : Proof} {opened : List ByteArray}
    (restored : Restored front raw opened) (levs : List Lev) (w : Nat) :
    Refines raw opened ((primitives front levs).rd w) ((PN raw levs).rd w) := by
  intro k k' hk s log h
  simp only [primitives] at h
  cases bytes : readField front s.cursor.off w with
  | none => simp [bytes, OProg.runLog] at h
  | some b =>
    simp only [bytes] at h
    obtain ⟨rfl, fit⟩ := field_restored restored bytes
    simp only [PN, if_neg (show ¬raw.size - s.cursor.off < w by omega)]
    exact hk _ log h

theorem cap_refines {front raw : Proof} {opened : List ByteArray}
    (restored : Restored front raw opened) (levs : List Lev) (ht w : Nat) :
    Refines raw opened ((primitives front levs).cap ht w) ((PN raw levs).cap ht w) := by
  intro k k' hk s log h
  simp only [primitives] at h
  cases bytes : readField front s.cursor.off (32 * 2 ^ capOfL levs ht w) with
  | none => simp [bytes, OProg.runLog] at h
  | some b =>
    simp only [bytes] at h
    obtain ⟨rfl, fit⟩ := field_restored restored bytes
    simp only [PN, if_neg (show ¬raw.size < s.cursor.off + 32 * 2 ^ capOfL levs ht w by omega)]
    exact hk _ log h

theorem reset_refines (front raw : Proof) (opened : List ByteArray) (levs : List Lev) :
    Refines raw opened (primitives front levs).reset (PN raw levs).reset := by
  intro k k' hk s log h
  exact hk _ log h

theorem draw_refines (front raw : Proof) (opened : List ByteArray) (levs : List Lev)
    (chk : Nat → Bool) (upd : List Nat → Nat → List Nat) :
    Refines raw opened ((primitives front levs).draw chk upd) ((PN raw levs).draw chk upd) := by
  intro k k' hk s log h
  simp only [primitives] at h
  by_cases fit : 32 + s.cursor.buf.size ≤ queryCap
  · rw [if_pos fit, log_query] at h
    simp only [PN, if_pos fit, log_query]
    cases hd : logDigest log (digestBytes s.cursor.st ++ s.cursor.buf) with
    | none => simp [hd] at h
    | some d =>
      simp only [hd, Option.bind] at h ⊢
      by_cases good : chk (answerBits d) = true
      · simp only [if_pos good] at h ⊢
        exact hk _ log h
      · simp [if_neg good, OProg.runLog] at h
  · simp [if_neg fit, OProg.runLog] at h

private theorem byte_get_in_bounds (b : ByteArray) (i : Nat) (hi : i < b.size) :
    b.get! i = b[i] := by
  rcases b with ⟨data⟩
  exact getElem!_pos data i hi

theorem capHit_of_packed {front raw : Proof} {opened : List ByteArray}
    (restored : Restored front raw opened) (co ht lv p : Nat) (top : Digest)
    (hc : capHit front co ht lv p top = true) :
    Lvm6.V.capHit raw co ht lv p top = true := by
  unfold capHit at hc
  dsimp only at hc
  split at hc
  · rename_i hIdx
    split at hc
    · contradiction
    · rename_i bytes hf
      obtain ⟨eq, fits⟩ := field_restored restored hf
      have hBytes : bytes = digestBytes top := of_decide_eq_true hc
      rw [eq] at hBytes
      unfold Lvm6.V.capHit
      simp only [hIdx, decide_true, Bool.true_and, decide_eq_true_eq]
      apply Vector.ext
      intro j hj
      let start :=  co + 32 * (p % 2 ^ ht / 2 ^ (ht - lv))
      simp only [digestAt, Vector.getElem_ofFn]
      change raw.get! (start + j) = top[j]
      have hb : start + j < raw.size := by dsimp only [start]; omega
      have hSlice : j < (raw.extract start (start + 32)).size := by
        rw [ByteArray.size_extract, Nat.min_eq_left fits, Nat.add_sub_cancel_left]
        exact hj
      have hTop : j < (digestBytes top).size := by simpa [digestBytes, ByteArray.size] using hj
      have he := congrArg (fun b : ByteArray => b[j]!) hBytes
      change (raw.extract start (start + 32))[j]! = (digestBytes top)[j]! at he
      rw [getElem!_pos (raw.extract start (start + 32)) j hSlice, ByteArray.getElem_extract, getElem!_pos (digestBytes top) j hTop] at he
      rw [byte_get_in_bounds _ _ hb]
      exact he
  · contradiction

theorem prefix_push {α : Type} (items : Array α) (x : α) (frames : List α)
    (hp : (items.push x).toList <+: frames) :
    items.toList <+: frames ∧ frames[items.size]? = some x := by
  refine ⟨?_, ?_⟩
  · apply List.IsPrefix.trans _ hp
    exact ⟨[x], by simp⟩
  · have hget := List.prefix_iff_getElem?.mp hp
    have he := hget items.size (by simp)
    rw [Array.getElem_toList, Array.getElem_push_eq] at he
    exact he

theorem open_refines {front raw : Proof} {opened : List ByteArray}
    (restored : Restored front raw opened) (levs : List Lev) (i : Nat) :
    Refines raw opened ((primitives front levs).opn i) ((PN raw levs).opn i) := by
  intro k k' hk s log run
  simp only [primitives] at run
  split at run
  · rename_i co ht wd frame hc hf
    split at run
    · simp [OProg.runLog] at run
    · rename_i fits
      rw [RecursionFast.Multiproof.runLog_bind] at run
      let lv := capOfL levs ht wd
      let oc := occL levs ht wd
      let lb := 8 * min oc wd
      let tail := rowTailOf front s.cursor.acc i
      cases hp : (openCompressed (ht-lv) (if i = 0 then 24 else 0)
          tail.bytes lb tail.fill s.cursor.ps s.read).runLog log with
      | none => simp [lv, oc, lb, tail] at hp; simp [hp] at run
      | some result =>
        cases result with
        | none =>
          simp [lv, oc, lb, tail] at hp
          simp [hp, Option.bind, OProg.runLog] at run
        | some batch =>
          obtain ⟨paths, next⟩ := batch
          have hRun : (openCompressed (ht - capOfL levs ht wd) (if i = 0 then 24 else 0)
              (rowTailOf front s.cursor.acc i).bytes (8 * min (occL levs ht wd) wd)
              (rowTailOf front s.cursor.acc i).fill s.cursor.ps s.read).runLog log =
              some (some (paths, next)) := hp
          simp only [hRun, Option.bind] at run
          split at run
          · rename_i capPass
            split at run
            · simp [OProg.runLog] at run
            · obtain ⟨pref, cont⟩ := hk _ log run
              obtain ⟨pre, elem⟩ := prefix_push s.openings (encodeOpenings paths) opened pref
              have start : s.cursor.off = frame.start := by tauto
              have idx : s.openings.size = i := by tauto
              rw [idx] at elem
              obtain ⟨data, bounds⟩ := payload_restored restored i hf elem
              have pos := openCompressed_positions _ _ _ _ _ _ _ _ _ _ hp
              have valid : ∀ p ∈ paths, ValidOpening log raw co ht lv lb p := by
                intro p hm
                have h := Bool.and_eq_true_iff.mp (List.all_eq_true.mp capPass p hm)
                exact ⟨(of_decide_eq_true h.1).1, (of_decide_eq_true h.1).2, openCompressed_good _ _ _ _ _ _ _ _ _ _ hp p hm,
                  capHit_of_packed restored _ _ _ _ _ h.2⟩
              refine ⟨pre, ?_⟩
              simp only [PN, hc]
              rw [← pos]
              apply open_replayLog _ _ _ _ _ _ paths
              · exact valid
              · rw [← encodeOpenings_eq, start]; exact bounds
              · rw [← encodeOpenings_eq, start]; exact data
              · rw [← encodeOpenings_eq]
                simpa only [← pos, List.length_map, Slices.offsets] using cont
          · simp [OProg.runLog] at run
  · simp [OProg.runLog] at run

theorem walk_refines {front raw : Proof} {opened : List ByteArray}
    (restored : Restored front raw opened) (levs : List Lev) (actions : List Lvm6.V.Item) :
    Refines raw opened ((primitives front levs).walk levs actions) ((PN raw levs).walk levs actions) :=
  Schedule.walk _ _ levs _ (skip_refines front raw opened levs) (seq_refines front raw opened levs)
    (read_refines restored levs) (draw_refines front raw opened levs) (cap_refines restored levs)
    (reset_refines front raw opened levs) (open_refines restored levs) actions

theorem finish_good {front raw : Proof} {opened : List ByteArray} {s : Driver}
    {log : Log} {F : ByteArray → List NV → Bool}
    (h : (finish front F s).runLog log = some (some (raw, opened))) :
    opened = s.openings.toList ∧ s.openings.toList.map ByteArray.size = [73200,37440,28768] ∧
      raw = weave front s.openings ∧ s.cursor.off = rawBytes ∧ F raw s.cursor.acc = true := by
  unfold finish at h
  split at h
  · simp [OProg.runLog] at h
  · rename_i good
    simp only [OProg.runLog] at h
    split at h
    · rename_i accepted
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, by tauto, rfl, by tauto, accepted⟩
    · simp at h

theorem finish_supports {front raw : Proof} {opened : List ByteArray}
    (restored : Restored front raw opened) (F : ByteArray → List NV → Bool) :
    Supports raw opened (finish front F)
      (fun ns => .ret (F raw ns.acc && decide (raw.size ≤ ns.off))) := by
  intro s log h
  obtain ⟨rfl, _, _, off, good⟩ := finish_good h
  refine ⟨⟨[], by simp⟩, ?_⟩
  simp [OProg.runLog, restored_size restored, off, good]

theorem verifyWith_restored {shape : VShape} {F : ByteArray → List NV → Bool}
    {vk c : Digest} {front payload raw : Proof} {log : Log} {opened : List ByteArray}
    (ok : (verifyWith shape F vk c front payload).runLog log = some (some (raw, opened))) :
    Restored front raw opened := by
  unfold verifyWith at ok
  split at ok
  · rename_i size
    dsimp only at ok
    split at ok
    · rw [log_query, Option.bind_eq_some_iff] at ok
      obtain ⟨a, ha, ok⟩ := ok
      rw [log_query, Option.bind_eq_some_iff] at ok
      obtain ⟨st, hs, ok⟩ := ok
      let initial : Driver := ⟨⟨hdrLen shape, ByteArray.empty, st, [], [], [], 0⟩, ⟨payload, 0⟩, #[]⟩
      obtain ⟨last, done⟩ := walk_forwards front shape.levs shape.sched initial _ log _ ok
      obtain ⟨eqOpen, sizes, eqRaw, _, _⟩ := finish_good done
      refine ⟨size, eqOpen ▸ sizes, ?_⟩
      simpa [eqOpen] using eqRaw
    · simp [OProg.runLog] at ok
  · simp [OProg.runLog] at ok

theorem verifyWith_replays (shape : VShape) (F : ByteArray → List NV → Bool)
    (hk : hdrLen shape ≤ 60064) (vk c : Digest) (front payload : Proof)
    (log : Log) (raw : Proof) (opened : List ByteArray)
    (ok : (verifyWith shape F vk c front payload).runLog log = some (some (raw, opened))) :
    (VS6 shape F vk c raw).runLog log = some true := by
  unfold verifyWith at ok
  split at ok
  · rename_i size
    dsimp only at ok
    split at ok
    · rename_i good
      rw [log_query, Option.bind_eq_some_iff] at ok
      obtain ⟨a, ha, ok⟩ := ok
      rw [log_query, Option.bind_eq_some_iff] at ok
      obtain ⟨st, hs, ok⟩ := ok
      let initial : Driver := ⟨⟨hdrLen shape, ByteArray.empty, st, [], [], [], 0⟩, ⟨payload, 0⟩, #[]⟩
      obtain ⟨last, done⟩ := walk_forwards front shape.levs shape.sched initial _ log _ ok
      obtain ⟨eqOpen, sizes, eqRaw, _, _⟩ := finish_good done
      have restored : Restored front raw opened := by
        refine ⟨size, eqOpen ▸ sizes, ?_⟩
        simpa [eqOpen] using eqRaw
      have hdr := field_restored_at restored (i := 0) (start := 0) (stop := 60064)
        (dest := 0) (off := 0) (len := hdrLen shape) (by simp [fieldSites]) (by decide) (by simpa using hk)
      simp only [Nat.zero_add, Nat.sub_zero] at hdr
      have fit : hdrLen shape ≤ raw.size := by
        rw [restored_size restored]
        unfold rawBytes
        omega
      have goodRaw : hdrOkWith leafStmtF nodeStmtF shape.nStar vk c (raw.extract 0 (hdrLen shape)) &&
          decide (32 + hdrLen shape ≤ queryCap) := by simpa only [hdr] using good
      have replay := walk_refines restored shape.levs shape.sched _ _ (finish_supports restored F) initial log ok
      unfold VS6 driveN
      rw [if_pos fit, if_pos goodRaw, log_query, ha]
      simp only [Option.bind]
      rw [hdr, log_query, hs]
      exact replay.2
    · simp [OProg.runLog] at ok
  · simp [OProg.runLog] at ok

theorem verifyCompact_replays (shape : VShape) (F : ByteArray → List NV → Bool)
    (h : hdrLen shape ≤ 60064) (vk c : Digest) (packed : Proof) (log : Log)
    (raw : Proof) (openings : List ByteArray)
    (ok : (verifyCompact shape F vk c packed).runLog log = some (some (raw, openings))) :
    (VS6 shape F vk c raw).runLog log = some true := by
  cases hh : expandFront packed with
  | none => simp [verifyCompact, hh, OProg.runLog] at ok
  | some front =>
    have read : (verifyWith shape F vk c front (packed.extract shortFrontBytes packed.size)).runLog log =
        some (some (raw, openings)) := by simpa only [verifyCompact, hh] using ok
    exact verifyWith_replays shape F h vk c front _ log raw openings read

end Multiproof.SmallCaps
