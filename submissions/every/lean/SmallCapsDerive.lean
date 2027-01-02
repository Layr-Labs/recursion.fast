import SmallCapsCosts
import DriverChainDraws

/-!
# Derived front words

A compact proof omits front words that the verifier can compute from the transcript it has
replayed so far. `walkFill` walks the leading segments of the schedule with the fast driver; after
each segment it asks an untrusted advice function for the next bytes of the front (one or two
scalars) and writes them at the current offset; the walk rejects a write that does not lie inside
`[fillLo, fillHi)`, and an empty answer writes nothing. Nothing here trusts the advice: `verifyFill_log` shows that an accepting run is an
accepting run of the plain fast verifier on the final front, whatever was written. The segment
lengths are data too: `splitLens` cuts with `take`/`drop`, and any list of lengths gives a walk of
the whole schedule (`splitLens_flatten`).
-/

set_option autoImplicit false

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm6.V
open RecursionFast.Multiproof

/-- A segment without openings. -/
def noOpen : List Lvm6.V.Item → Bool
  | [] => true
  | .open _ :: _ => false
  | _ :: r => noOpen r

/-- Cut a schedule into leading segments of the given lengths and the rest. -/
def splitLens : List Nat → List Lvm6.V.Item → List (List Lvm6.V.Item) × List Lvm6.V.Item
  | [], s => ([], s)
  | n :: ns, s =>
    let rest := splitLens ns (s.drop n)
    (s.take n :: rest.1, rest.2)

theorem splitLens_flatten : ∀ (ns : List Nat) (s : List Lvm6.V.Item),
    (splitLens ns s).1.flatten ++ (splitLens ns s).2 = s
  | [], s => rfl
  | n :: ns, s => by
    simp only [splitLens, List.flatten_cons, List.append_assoc]
    rw [splitLens_flatten ns (s.drop n), List.take_append_drop]

/-- Overwrite the bytes at `off` with `d` (nothing unless they fit): one copy of the front. -/
def putAt (front : ByteArray) (off : Nat) (d : ByteArray) : ByteArray :=
  if off + d.size ≤ front.size then ByteArray.copySlice d 0 front off d.size else front

/-- `putAt` as the bytes below, `d`, and the bytes above. -/
theorem putAt_eq (front : ByteArray) (off : Nat) (d : ByteArray) :
    putAt front off d =
      if off + d.size ≤ front.size then
        front.extract 0 off ++ d ++ front.extract (off + d.size) front.size
      else front := by
  unfold putAt
  split
  · apply ByteArray.ext
    simp only [ByteArray.copySlice, ByteArray.data_append, ByteArray.data_extract, Nat.zero_add, Nat.sub_zero,
      ← ByteArray.size_data, Nat.min_self, Array.extract_size]
  · rfl

/-- `ff` is `f` with bytes changed only inside `[lo, fillHi)`. -/
def FillOK (lo : Nat) (f ff : ByteArray) : Prop :=
  ff.size = f.size ∧ (∀ a b, b ≤ lo → ff.extract a b = f.extract a b) ∧
    (∀ a b, fillHi ≤ a → ff.extract a b = f.extract a b)

theorem FillOK.refl (lo : Nat) (f : ByteArray) : FillOK lo f f :=
  ⟨rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem FillOK.mono {lo lo' : Nat} {f ff : ByteArray} (h : FillOK lo f ff) (hl : lo' ≤ lo) :
    FillOK lo' f ff :=
  ⟨h.1, fun a b hb => h.2.1 a b (Nat.le_trans hb hl), h.2.2⟩

theorem FillOK.trans {lo : Nat} {f g h : ByteArray} (a : FillOK lo f g) (b : FillOK lo g h) :
    FillOK lo f h :=
  ⟨b.1.trans a.1, fun x y hy => (b.2.1 x y hy).trans (a.2.1 x y hy),
    fun x y hx => (b.2.2 x y hx).trans (a.2.2 x y hx)⟩

private theorem toList_extract (x : ByteArray) (a b : Nat) :
    (x.extract a b).data.toList = (x.data.toList.take b).drop a := by
  simp only [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]
  rw [List.drop_take]

private theorem ext_list {x y : ByteArray} (h : x.data.toList = y.data.toList) : x = y :=
  ByteArray.ext (Array.toList_inj.mp h)

theorem putAt_ok (f : ByteArray) (o : Nat) (d : ByteArray) (ho : o + d.size ≤ fillHi) :
    FillOK o f (putAt f o d) := by
  rw [putAt_eq]
  split
  · rename_i hfit
    have hl : f.data.toList.length = f.size := Array.length_toList
    have hdl : d.data.toList.length = d.size := Array.length_toList
    have lst : (f.extract 0 o ++ d ++ f.extract (o + d.size) f.size).data.toList =
        f.data.toList.take o ++ d.data.toList ++ f.data.toList.drop (o + d.size) := by
      simp only [ByteArray.data_append, Array.toList_append, toList_extract, List.drop_zero]
      rw [← hl, List.take_length]
    refine ⟨?_, fun a b hb => ?_, fun a b ha => ?_⟩
    · simp only [ByteArray.size_append, ByteArray.size_extract]
      omega
    · apply ext_list
      rw [toList_extract, toList_extract, lst, List.append_assoc,
        List.take_append_of_le_length (by rw [List.length_take]; omega), List.take_take,
        Nat.min_eq_left hb]
    · apply ext_list
      rw [toList_extract, toList_extract, lst, List.drop_take, List.drop_take]
      congr 1
      have e : (f.data.toList.take o ++ d.data.toList).length = o + d.size := by
        rw [List.length_append, List.length_take, hdl]; omega
      rw [List.drop_append, List.drop_eq_nil_of_le (by rw [e]; omega), List.nil_append,
        List.drop_drop, e]
      congr 1
      omega
  · exact FillOK.refl _ _

/-! ## The fast walk is deterministic on a log and blind to the front above the offset it reached -/

/-- A read that ends inside the first region is at its own offset. -/
theorem readFieldPos_low {n off w pos : Nat} (h : off + w ≤ 65520)
    (hp : readFieldPos n off w = some pos) : pos = off := by
  unfold readFieldPos at hp
  have e : (0 ≤ off && off + w ≤ 65520) = true := by simp [h]
  simp only [List.find?, e] at hp
  split at hp
  · simp only [Option.some.injEq] at hp
    omega
  · cases hp

/-- A step of the fast driver, as a function of the front, that reaches one state on a log
whatever its continuation, and reaches the same state on any front that agrees below the offset
reached. -/
def Det (f : ByteArray) (a : ByteArray → StepFast) : Prop :=
  ∀ (s : DriverFast) (k0 : DriverFast → OProg Bool) (log : Log),
    (a f s k0).runLog log = some true →
    ∃ s' : DriverFast, s.off ≤ s'.off ∧ s'.view = s.view ∧
      (∀ k : DriverFast → OProg Bool, (a f s k).runLog log = (k s').runLog log) ∧
      (∀ (f' : ByteArray) (hi : Nat) (v' : ByteArray), s'.off ≤ hi → hi ≤ 65520 →
        f'.size = f.size → (∀ x y, y ≤ hi → f'.extract x y = f.extract x y) →
        ∀ k : DriverFast → OProg Bool,
          (a f' {s with view := v'} k).runLog log = (k {s' with view := v'}).runLog log)

section Det
variable (f : ByteArray) (levs : List Lev)

theorem det_skip : Det f (fun g => (primitivesFast g levs).skip) :=
  fun s _ _ _ => ⟨s, Nat.le_refl _, rfl, fun _ => rfl, fun _ _ _ _ _ _ _ _ => rfl⟩

theorem det_seq {a b : ByteArray → StepFast} (ha : Det f a) (hb : Det f b) :
    Det f (fun g => (primitivesFast g levs).seq (a g) (b g)) := by
  intro s k0 log h
  obtain ⟨s1, o1, v1, e1, g1⟩ := ha s (fun s' => b f s' k0) log h
  have h2 : (b f s1 k0).runLog log = some true := (e1 (fun s' => b f s' k0)).symm.trans h
  obtain ⟨s2, o2, v2, e2, g2⟩ := hb s1 k0 log h2
  refine ⟨s2, Nat.le_trans o1 o2, v2.trans v1, fun k => ?_, fun f' hi v' hhi h6 hs hx k => ?_⟩
  · exact (e1 (fun s' => b f s' k)).trans (e2 k)
  · exact (g1 f' hi v' (Nat.le_trans o2 hhi) h6 hs hx (fun t => b f' t k)).trans
      (g2 f' hi v' hhi h6 hs hx k)

theorem det_rd (w : Nat) : Det f (fun g => (primitivesFast g levs).rd w) := by
  intro s k0 log h
  cases hp : readFieldPos f.size s.off w with
  | none => simp [primitivesFast, hp, OProg.runLog] at h
  | some pos =>
    refine ⟨{ s with
        off := s.off + w
        nr := s.nr + 1
        buf := pushSlice f pos w s.buf
        fastAcc := .rd pos w :: s.fastAcc }, Nat.le_add_right _ _, rfl, fun k => ?_,
      fun f' hi v' hhi h6 hs hx k => ?_⟩
    · simp only [primitivesFast, hp]
    · have hpos : pos = s.off := readFieldPos_low (Nat.le_trans hhi h6) hp
      have hp' : readFieldPos f'.size s.off w = some pos := by rw [hs]; exact hp
      simp only [primitivesFast, hp']
      rw [pushSlice_eq, pushSlice_eq, hx pos (pos + w) (by rw [hpos]; exact hhi)]

theorem det_cap (ht w : Nat) : Det f (fun g => (primitivesFast g levs).cap ht w) := by
  intro s k0 log h
  cases hp : readFieldPos f.size s.off (32 * 2 ^ capOfL levs ht w) with
  | none => simp [primitivesFast, hp, OProg.runLog] at h
  | some pos =>
    refine ⟨{ s with
        off := s.off + 32 * 2 ^ capOfL levs ht w
        buf := pushSlice f pos (32 * 2 ^ capOfL levs ht w) s.buf
        caps := s.caps ++ [(s.off, ht, w)]
        fastAcc := .cap ht w :: s.fastAcc },
      Nat.le_add_right _ _, rfl, fun k => ?_, fun f' hi v' hhi h6 hs hx k => ?_⟩
    · simp only [primitivesFast, hp]
    · have hpos : pos = s.off := readFieldPos_low (Nat.le_trans hhi h6) hp
      have hp' : readFieldPos f'.size s.off (32 * 2 ^ capOfL levs ht w) = some pos := by
        rw [hs]; exact hp
      simp only [primitivesFast, hp']
      rw [pushSlice_eq, pushSlice_eq, hx pos (pos + 32 * 2 ^ capOfL levs ht w) (by rw [hpos]; exact hhi)]

theorem det_reset : Det f (fun g => (primitivesFast g levs).reset) :=
  fun s _ _ _ => ⟨{ s with ps := [] }, Nat.le_refl _, rfl, fun _ => rfl,
    fun _ _ _ _ _ _ _ _ => rfl⟩

theorem det_draw (chk : Nat → Bool) (upd : List Nat → Nat → List Nat) :
    Det f (fun g => (primitivesFast g levs).draw chk upd) := by
  intro s k0 log h
  simp only [primitivesFast] at h
  by_cases fit : 32 + s.buf.size ≤ queryCap
  · rw [if_pos fit, log_query] at h
    cases hd : logDigest log (digestBytes s.st ++ s.buf) with
    | none => simp [hd] at h
    | some d =>
      simp only [hd, Option.bind] at h
      by_cases good : chk (answerBits d) = true
      · refine ⟨{ s with
            st := d
            buf := ByteArray.empty
            ps := upd s.ps (answerBits d)
            fastAcc := .draw d :: s.fastAcc }, Nat.le_refl _, rfl, fun k => ?_,
          fun f' hi v' _ _ _ _ k => ?_⟩
        · simp only [primitivesFast, if_pos fit, log_query, hd, Option.bind, if_pos good]
        · simp only [primitivesFast, if_pos fit, log_query, hd, Option.bind, if_pos good]
      · simp [if_neg good, OProg.runLog] at h
  · simp [if_neg fit, OProg.runLog] at h

theorem det_rep {a : ByteArray → StepFast} (ha : Det f a) :
    ∀ n, Det f (fun g => (primitivesFast g levs).rep (a g) n)
  | 0 => det_skip f levs
  | n + 1 => det_seq f levs ha (det_rep ha n)

theorem det_posRest (ht : Nat) : ∀ cs, Det f (fun g => (primitivesFast g levs).posRest ht cs)
  | [] => det_skip f levs
  | c :: cs => det_seq f levs (det_draw f levs tt (addPs ht c)) (det_posRest ht cs)

theorem det_item : ∀ it : Lvm6.V.Item, noOpen [it] = true →
    Det f (fun g => (primitivesFast g levs).item levs it)
  | .E k, _ => det_rep f levs (det_rd f levs 16) k
  | .K k, _ => det_rep f levs (det_rd f levs 8) k
  | .cap _, _ => det_cap f levs _ _
  | .G g, _ => det_seq f levs (det_rd f levs 8) (det_draw f levs (pw g) keepPs)
  | .D k, _ => det_rep f levs (det_draw f levs tt keepPs) k
  | .B, _ => det_draw f levs tt keepPs
  | .pos _ _, _ => det_seq f levs (det_reset f levs) (det_seq f levs (det_rd f levs 8)
      (det_seq f levs (det_draw f levs _ _) (det_posRest f levs _ _)))
  | .open _, h => by simp [noOpen] at h

theorem det_walk : ∀ seg : List Lvm6.V.Item, noOpen seg = true →
    Det f (fun g => (primitivesFast g levs).walk levs seg)
  | [], _ => det_skip f levs
  | it :: r, h => by
    have h1 : noOpen [it] = true := by cases it <;> simp_all [noOpen]
    have h2 : noOpen r = true := by cases it <;> simp_all [noOpen]
    exact det_seq f levs (det_item f levs it h1) (det_walk r h2)

end Det

/-! ## The walk with fills -/

/-- Walk the segments; after each, write the advice's bytes at the offset reached. -/
def walkFill {σ : Type} (levs : List Lev) (adv : σ → ByteArray → Nat → List NV → σ × ByteArray) :
    List (List Lvm6.V.Item) → σ → ByteArray → DriverFast →
      (ByteArray → DriverFast → OProg Bool) → OProg Bool
  | [], _, front, s, k => k front s
  | seg :: more, st, front, s, k =>
    if noOpen seg then
      (primitivesFast front levs).walk levs seg s fun s' =>
        let r := adv st front s'.off s'.fastAcc
        if fillLo ≤ s'.off ∧ s'.off + r.2.size ≤ fillHi then
          let filled := putAt front s'.off r.2
          walkFill levs adv more r.1 filled { s' with view := filled } k
        else .ret false
    else .ret false

theorem walkFast_append (front : ByteArray) (levs : List Lev) :
    ∀ (a b : List Lvm6.V.Item) (s : DriverFast) (k : DriverFast → OProg Bool),
      (primitivesFast front levs).walk levs (a ++ b) s k =
        (primitivesFast front levs).walk levs a s fun t => (primitivesFast front levs).walk levs b t k
  | [], _, _, _ => rfl
  | it :: a, b, s, k => by
    show (primitivesFast front levs).item levs it s
        (fun s' => (primitivesFast front levs).walk levs (a ++ b) s' k) =
      (primitivesFast front levs).item levs it s
        (fun s' => (primitivesFast front levs).walk levs a s' fun t =>
          (primitivesFast front levs).walk levs b t k)
    exact congrArg (fun K => (primitivesFast front levs).item levs it s K)
      (funext fun s' => walkFast_append front levs a b s' k)

theorem walkFill_log {σ : Type} (levs : List Lev)
    (adv : σ → ByteArray → Nat → List NV → σ × ByteArray)
    (K : ByteArray → DriverFast → OProg Bool) (log : Log) :
    ∀ (segs : List (List Lvm6.V.Item)) (st : σ) (front : ByteArray) (s : DriverFast),
      s.view = front → (walkFill levs adv segs st front s K).runLog log = some true →
      ∃ ff, FillOK (max s.off fillLo) front ff ∧
        ((primitivesFast ff levs).walk levs segs.flatten { s with view := ff } (K ff)).runLog log =
          some true
  | [], _, front, s, hv, h => by
    subst hv
    exact ⟨s.view, FillOK.refl _ _, h⟩
  | seg :: more, st, front, s, _, h => by
    simp only [walkFill] at h
    by_cases hno : noOpen seg = true
    · rw [if_pos hno] at h
      obtain ⟨s', o1, _, e1, g1⟩ := det_walk front levs seg hno s _ log h
      have h' := (e1 _).symm.trans h
      by_cases hg : fillLo ≤ s'.off ∧ s'.off + (adv st front s'.off s'.fastAcc).2.size ≤ fillHi
      · rw [if_pos hg] at h'
        obtain ⟨ff, ok, run⟩ := walkFill_log levs adv K log more _
          (putAt front s'.off (adv st front s'.off s'.fastAcc).2)
          { s' with view := putAt front s'.off (adv st front s'.off s'.fastAcc).2 } rfl h'
        have ok1 : FillOK s'.off front (putAt front s'.off (adv st front s'.off s'.fastAcc).2) :=
          putAt_ok _ _ _ hg.2
        have ok2 : FillOK s'.off front ff := ok1.trans (ok.mono (Nat.le_max_left _ _))
        refine ⟨ff, ok2.mono (Nat.max_le.mpr ⟨o1, hg.1⟩), ?_⟩
        rw [List.flatten_cons, walkFast_append]
        have hi61 : s'.off ≤ 65520 := by
          have e : fillHi ≤ 65520 := by decide
          omega
        exact (g1 ff s'.off ff (Nat.le_refl _) hi61 ok2.1 ok2.2.1 _).trans run
      · rw [if_neg hg] at h'
        simp [OProg.runLog] at h'
    · rw [if_neg hno] at h
      simp [OProg.runLog] at h

/-! ## Weakening the continuation -/

def Mono (a : StepFast) : Prop :=
  ∀ (s : DriverFast) (k k' : DriverFast → OProg Bool) (log : Log),
    (a s k).runLog log = some true →
    (∀ t, (k t).runLog log = some true → (k' t).runLog log = some true) →
    (a s k').runLog log = some true

theorem walk_mono (front : ByteArray) (levs : List Lev) (actions : List Lvm6.V.Item) :
    Mono ((primitivesFast front levs).walk levs actions) := by
  let P := primitivesFast front levs
  refine Schedule.walk P P levs (fun a _ => Mono a) ?_ ?_ ?_ ?_ ?_ ?_ ?_ actions
  · intro s k k' log h hk
    exact hk s h
  · intro a b _ _ ha hb s k k' log h hk
    exact ha s _ _ log h fun t ht => hb t k k' log ht hk
  · intro w s k k' log h hk
    simp only [P, primitivesFast] at h ⊢
    cases hp : readFieldPos front.size s.off w with
    | none => simp [hp, OProg.runLog] at h
    | some pos =>
      simp only [hp] at h ⊢
      exact hk _ h
  · intro chk upd s k k' log h hk
    simp only [P, primitivesFast] at h ⊢
    by_cases fit : 32 + s.buf.size ≤ queryCap
    · rw [if_pos fit, log_query] at h ⊢
      cases hd : logDigest log (digestBytes s.st ++ s.buf) with
      | none => simp [hd] at h
      | some d =>
        simp only [hd, Option.bind] at h ⊢
        by_cases good : chk (answerBits d) = true
        · rw [if_pos good] at h ⊢
          exact hk _ h
        · simp [if_neg good, OProg.runLog] at h
    · simp [if_neg fit, OProg.runLog] at h
  · intro ht w s k k' log h hk
    simp only [P, primitivesFast] at h ⊢
    cases hp : readFieldPos front.size s.off (32 * 2 ^ capOfL levs ht w) with
    | none => simp [hp, OProg.runLog] at h
    | some pos =>
      simp only [hp] at h ⊢
      exact hk _ h
  · intro s k k' log h hk
    exact hk _ h
  · intro i s k k' log h hk
    simp only [P, primitivesFast] at h ⊢
    cases hc : s.caps[i]? with
    | none => simp [hc, OProg.runLog] at h
    | some cap =>
      obtain ⟨co, ht, wd⟩ := cap
      cases hf : frames[i]? with
      | none => simp [hc, hf, OProg.runLog] at h
      | some fr =>
        simp only [hc, hf] at h ⊢
        split at h
        · simp [OProg.runLog] at h
        · rename_i hcond
          rw [if_neg hcond]
          rw [RecursionFast.Multiproof.runLog_bind] at h ⊢
          generalize (openCompressed _ _ _ _ _ _ _).runLog log = R at h ⊢
          cases R with
          | none => simp at h
          | some result =>
            cases result with
            | none => simp [OProg.runLog] at h
            | some batch =>
              obtain ⟨opened, next⟩ := batch
              simp only [Option.bind] at h ⊢
              split at h
              · rename_i hall
                rw [if_pos hall]
                split at h
                · simp [OProg.runLog] at h
                · rename_i hsz
                  rw [if_neg hsz]
                  exact hk _ h
              · simp [OProg.runLog] at h

theorem verifyWithFast_mono (shape : VShape) (F F' : ByteArray → List NV → Bool)
    (hF : ∀ π acc, F π acc = true → F' π acc = true) (vk c : Digest) (front payload : Proof) (log : Log)
    (h : (verifyWithFast shape F vk c front payload).runLog log = some true) :
    (verifyWithFast shape F' vk c front payload).runLog log = some true := by
  unfold verifyWithFast at h ⊢
  by_cases hsize : front.size = frontBytes
  · rw [if_pos hsize] at h ⊢
    dsimp only at h ⊢
    split at h
    · rename_i hok
      rw [if_pos hok]
      rw [log_query] at h ⊢
      cases ha : logDigest log q0Q with
      | none => simp [ha] at h
      | some a₀ =>
        simp only [ha, Option.bind] at h ⊢
        rw [log_query] at h ⊢
        cases hs : logDigest log (digestBytes a₀ ++ front.extract 0 (hdrLen shape)) with
        | none => simp [hs] at h
        | some st =>
          simp only [hs, Option.bind] at h ⊢
          refine walk_mono front shape.levs shape.sched _ _ _ log h fun t ht => ?_
          unfold finishFast at ht ⊢
          split at ht
          · simp [OProg.runLog] at ht
          · rename_i hc
            rw [if_neg hc]
            simp only [OProg.runLog, Option.some.injEq] at ht ⊢
            exact hF _ _ ht
    · simp [OProg.runLog] at h
  · rw [if_neg hsize] at h
    simp [OProg.runLog] at h

/-! ## The verifier that fills -/

/-- The decision with the checkpoint: the draw at chain position `ckChain` answered `ck`. -/
def Fck (ck : Digest) (F : ByteArray → List NV → Bool) : ByteArray → List NV → Bool :=
  fun π acc => F π acc && decide ((Lvm6.DriverChain.drawsOf acc)[ckChain - 2]? = some ck)

def verifyFill {σ : Type} (shape : VShape) (lens : List Nat)
    (adv : σ → ByteArray → Nat → List NV → σ × ByteArray) (st0 : σ)
    (F : ByteArray → List NV → Bool) (vk c : Digest) (front0 payload : Proof) : OProg Bool :=
  if front0.size = frontBytes then
    let header := front0.extract 0 (hdrLen shape)
    if hdrOkWith leafStmtF nodeStmtF shape.nStar vk c header && decide (32 + hdrLen shape ≤ queryCap) then
      .query q0Q fun a₀ =>
        .query (digestBytes a₀ ++ header) fun st =>
          walkFill shape.levs adv (splitLens lens shape.sched).1 st0 front0
            ⟨hdrLen shape, ByteArray.empty, st, [], [], 0, ⟨payload, 0, none⟩, #[], front0, []⟩
            fun front s =>
              (primitivesFast front shape.levs).walk shape.levs (splitLens lens shape.sched).2 s
                (finishFast F)
    else .ret false
  else .ret false

theorem verifyFill_log {σ : Type} (shape : VShape) (lens : List Nat)
    (adv : σ → ByteArray → Nat → List NV → σ × ByteArray) (st0 : σ)
    (F : ByteArray → List NV → Bool) (vk c : Digest) (front0 payload : Proof) (log : Log)
    (h : (verifyFill shape lens adv st0 F vk c front0 payload).runLog log = some true) :
    ∃ ff, FillOK (max (hdrLen shape) fillLo) front0 ff ∧
      (verifyWithFast shape F vk c ff payload).runLog log = some true := by
  unfold verifyFill at h
  by_cases hsize : front0.size = frontBytes
  · rw [if_pos hsize] at h
    dsimp only at h
    split at h
    · rename_i hok
      rw [log_query] at h
      cases ha : logDigest log q0Q with
      | none => simp [ha] at h
      | some a₀ =>
        simp only [ha, Option.bind] at h
        rw [log_query] at h
        cases hs : logDigest log (digestBytes a₀ ++ front0.extract 0 (hdrLen shape)) with
        | none => simp [hs] at h
        | some st =>
          simp only [hs, Option.bind] at h
          obtain ⟨ff, ok, run⟩ := walkFill_log shape.levs adv _ log _ st0 front0 _ rfl h
          refine ⟨ff, ok, ?_⟩
          have hdr : ff.extract 0 (hdrLen shape) = front0.extract 0 (hdrLen shape) :=
            ok.2.1 _ _ (Nat.le_max_left _ _)
          have e := walkFast_append ff shape.levs (splitLens lens shape.sched).1.flatten
            (splitLens lens shape.sched).2
            ⟨hdrLen shape, ByteArray.empty, st, [], [], 0, ⟨payload, 0, none⟩, #[], ff, []⟩ (finishFast F)
          rw [splitLens_flatten] at e
          unfold verifyWithFast
          rw [if_pos (ok.1.trans hsize)]
          dsimp only
          rw [hdr, if_pos hok, log_query, ha]
          simp only [Option.bind]
          rw [log_query, hs]
          simp only [Option.bind]
          rw [e]
          exact run
    · simp [OProg.runLog] at h
  · rw [if_neg hsize] at h
    simp [OProg.runLog] at h

/-! ## Query cost -/

def withinF (step : StepFast) (extra : Nat) : Prop :=
  ∀ H b k, (∀ s : DriverFast, ((k s).queries H).length ≤ b) →
    ∀ s : DriverFast, ((step s k).queries H).length ≤ extra + b

theorem walk_withinF (front : Proof) (levs : List Lev) (actions : List Lvm6.V.Item) :
    withinF ((primitivesFast front levs).walk levs actions) (queryCosts.walk levs actions) := by
  let P := primitivesFast front levs
  refine Schedule.walk P queryCosts levs withinF ?_ ?_ ?_ ?_ ?_ ?_ ?_ actions
  · intro H b k hk s
    simpa only [P, primitivesFast, queryCosts, Nat.zero_add] using hk s
  · intro f g a c hf hg H b k hk s
    have ht := hf H (c + b) _ (hg H b k hk) s
    simpa only [P, primitivesFast, queryCosts, Nat.add_assoc] using ht
  · intro width H b k hk s
    simp only [P, primitivesFast, queryCosts, Nat.zero_add]
    split
    · simp [OProg.queries]
    · exact hk _
  · intro chk upd H b k hk s
    simp only [P, primitivesFast, queryCosts]
    split
    · simp only [OProg.queries, List.length_cons]
      split
      · have hn := hk { s with
            st := H (Lvm.digestBytes s.st ++ s.buf)
            buf := ByteArray.empty
            ps := upd s.ps (Lvm.answerBits (H (Lvm.digestBytes s.st ++ s.buf)))
            fastAcc := .draw (H (Lvm.digestBytes s.st ++ s.buf)) :: s.fastAcc }
        simpa only [Nat.add_comm 1 b] using Nat.add_le_add_right hn 1
      · simp [OProg.queries]
    · simp [OProg.queries]
  · intro ht wd H b k hk s
    simp only [P, primitivesFast, queryCosts, Nat.zero_add]
    split
    · simp [OProg.queries]
    · exact hk _
  · intro H b k hk s
    simpa only [P, primitivesFast, queryCosts, Nat.zero_add] using hk { s with ps := [] }
  · intro i H b k hk s
    simp only [P, primitivesFast, queryCosts]
    split
    · rename_i co ht wd frame hc hf
      split
      · simp [OProg.queries]
      · rename_i okay
        rw [OProg.queries_bind, List.length_append]
        have once := openCompressed_queries_le H (ht - capOfL levs ht wd)
          0 (rowTailOf front s.fastAcc i).bytes
          (8 * min (occL levs ht wd) wd) (rowTailOf front s.fastAcc i).fill s.ps s.read
        have bounded : s.ps.length * (ht - capOfL levs ht wd + 1) ≤ 2816 := by
          have h₁ : s.ps.length ≤ 128 := by omega
          have h₂ : ht - capOfL levs ht wd + 1 ≤ 22 := by omega
          exact Nat.mul_le_mul h₁ h₂
        apply Nat.add_le_add (once.trans bounded)
        split
        · simp [OProg.queries]
        · split
          · split
            · simp [OProg.queries]
            · exact hk _
          · simp [OProg.queries]
    · simp [OProg.queries]

theorem queryCosts_append (levs : List Lev) : ∀ a b : List Lvm6.V.Item,
    queryCosts.walk levs (a ++ b) = queryCosts.walk levs a + queryCosts.walk levs b
  | [], b => (Nat.zero_add _).symm
  | it :: a, b => by
    show queryCosts.item levs it + queryCosts.walk levs (a ++ b) =
      queryCosts.item levs it + queryCosts.walk levs a + queryCosts.walk levs b
    rw [queryCosts_append levs a b, Nat.add_assoc]

theorem walkFill_cost {σ : Type} (levs : List Lev)
    (adv : σ → ByteArray → Nat → List NV → σ × ByteArray) (H : ByteArray → Digest) (b : Nat)
    (K : ByteArray → DriverFast → OProg Bool) (hK : ∀ ff t, ((K ff t).queries H).length ≤ b) :
    ∀ (segs : List (List Lvm6.V.Item)) (st : σ) (front : ByteArray) (s : DriverFast),
      ((walkFill levs adv segs st front s K).queries H).length ≤ queryCosts.walk levs segs.flatten + b
  | [], _, front, s => by
    have := hK front s
    simpa only [walkFill, List.flatten_nil, Prims.walk, queryCosts, Nat.zero_add] using this
  | seg :: more, st, front, s => by
    simp only [walkFill]
    split
    · rw [List.flatten_cons, queryCosts_append, Nat.add_assoc]
      refine walk_withinF front levs seg H _ _ (fun s' => ?_) s
      split
      · exact walkFill_cost levs adv H b K hK more _ _ _
      · simp [OProg.queries]
    · simp [OProg.queries]

theorem finishFast_cost (F : ByteArray → List NV → Bool) (H : ByteArray → Digest) (s : DriverFast) :
    ((finishFast F s).queries H).length ≤ 0 := by
  unfold finishFast
  split <;> rfl

theorem verifyFill_cost {σ : Type} (shape : VShape) (lens : List Nat)
    (adv : σ → ByteArray → Nat → List NV → σ × ByteArray) (st0 : σ)
    (F : ByteArray → List NV → Bool) (vk c : Digest) (front0 payload : Proof) (H : ByteArray → Digest) :
    ((verifyFill shape lens adv st0 F vk c front0 payload).queries H).length ≤
      queryCosts.walk shape.levs shape.sched + 2 := by
  unfold verifyFill
  split
  · dsimp only
    split
    · simp only [OProg.queries, List.length_cons]
      refine Nat.add_le_add_right ?_ 2
      have inner := walkFill_cost shape.levs adv H (queryCosts.walk shape.levs (splitLens lens shape.sched).2)
        (fun front s => (primitivesFast front shape.levs).walk shape.levs (splitLens lens shape.sched).2 s
          (finishFast F))
        (fun ff t => by
          simpa only [Nat.add_zero] using walk_withinF ff shape.levs _ H 0 (finishFast F)
            (finishFast_cost F H) t)
        (splitLens lens shape.sched).1 st0 front0
      rw [← queryCosts_append, splitLens_flatten] at inner
      exact inner _
    · simp [OProg.queries]
  · simp [OProg.queries]

/-! ## From the fast run to the specified verifier, with the checkpoint -/

theorem draws_congr : ∀ {acc₁ acc₂ : List NV} {π₁ π₂ : ByteArray},
    List.Forall₂ (fun e₁ e₂ => match e₁, e₂ with
      | .rd o₁ w₁, .rd o₂ w₂ => w₁ = w₂ ∧ π₁.extract o₁ (o₁ + w₁) = π₂.extract o₂ (o₂ + w₂)
      | .draw a₁, .draw a₂ => a₁ = a₂
      | .cap ht₁ w₁, .cap ht₂ w₂ => ht₁ = ht₂ ∧ w₁ = w₂
      | .rows i₁ ps₁ wd₁ oc₁ lb₁ os₁, .rows i₂ ps₂ wd₂ oc₂ lb₂ os₂ =>
        i₁ = i₂ ∧ ps₁ = ps₂ ∧ wd₁ = wd₂ ∧ oc₁ = oc₂ ∧ lb₁ = lb₂ ∧
        List.Forall₂ (fun o₁ o₂ => π₁.extract o₁ (o₁ + lb₁) = π₂.extract o₂ (o₂ + lb₂)) os₁ os₂
      | _, _ => False) acc₁ acc₂ →
    Lvm6.DriverChain.drawsOf acc₁ = Lvm6.DriverChain.drawsOf acc₂
  | [], [], _, _, .nil => rfl
  | e₁ :: _, e₂ :: _, _, _, .cons h hr => by
    have ih := draws_congr hr
    unfold Lvm6.DriverChain.drawsOf at ih ⊢
    rw [List.reverse_cons, List.reverse_cons, List.filterMap_append, List.filterMap_append, ih]
    congr 1
    cases e₁ <;> cases e₂ <;> first | exact False.elim h | (subst h; rfl) | rfl

theorem Fck_valExt (hdr : Nat) (ck : Digest) (F : ByteArray → List NV → Bool) (h : ValExt hdr F) :
    ValExt hdr (Fck ck F) := by
  intro π₁ π₂ acc₁ acc₂ hs
  unfold Fck
  rw [h π₁ π₂ acc₁ acc₂ hs, draws_congr hs.2]

theorem fast_to_spec (shape : VShape) (hhdr : hdrLen shape ≤ 65520)
    (F : ByteArray → List NV → Bool) (hExt : ValExt (hdrLen shape) F)
    (vk c : Digest) (front payload : Proof) (log : Log)
    (h : (verifyWithFast shape F vk c front payload).runLog log = some true) :
    ∃ raw opened, (verifyWith shape F vk c front payload).runLog log = some (some (raw, opened)) := by
  rw [← verifyWithFast_eq shape hhdr F hExt, RecursionFast.Multiproof.runLog_bind] at h
  cases hr : (verifyWith shape F vk c front payload).runLog log with
  | none => simp [hr] at h
  | some r =>
    cases r with
    | none => simp [hr, OProg.runLog] at h
    | some d => exact ⟨d.1, d.2, rfl⟩

theorem fmAns_congr {T T' : ℕ → Digest → ByteArray} (st : Digest) (L : Log) :
    ∀ n, (∀ p ≤ n, ∀ a, T p a = T' p a) → Lvm.X.fmAns T st L n = Lvm.X.fmAns T' st L n
  | 0, h => by simp only [Lvm.X.fmAns, h 0 (Nat.le_refl _)]
  | n + 1, h => by
    simp only [Lvm.X.fmAns]
    rw [fmAns_congr st L n fun p hp => h p (Nat.le_succ_of_le hp)]
    congr 1
    funext a
    rw [h (n + 1) (Nat.le_refl _)]

open Lvm6 Lvm6.X in
theorem msgs_low : ((msgs6 P17).take ckChain).all (fun m => decide (m.1 + m.2 ≤ 65520)) = true := by
  decide +kernel

open Lvm6 Lvm6.X in
theorem msg_low {p : Nat} (hp : p ≤ ckChain) : (msg6 P17 p).1 + (msg6 P17 p).2 ≤ 65520 := by
  unfold msg6
  rw [List.getD_eq_getElem?_getD]
  cases hm : (msgs6 P17)[p - 1]? with
  | none => simp
  | some m =>
    have hm' : ((msgs6 P17).take ckChain)[p - 1]? = some m := by
      have e : ckChain = 1022 := rfl
      rw [List.getElem?_take, if_pos (by omega), hm]
    exact of_decide_eq_true (List.all_eq_true.mp msgs_low m (List.mem_of_getElem? hm'))

open Lvm6 Lvm6.X Lvm.X in
/-- **An accepting run of the filling verifier**: some filled front restores a raw proof that the
specified verifier accepts on the same log, and the checkpoint is the first-match chain's answer at
position `ckChain`. -/
theorem verifyFill_sound {σ : Type} (lens : List Nat)
    (adv : σ → ByteArray → Nat → List NV → σ × ByteArray) (st0 : σ)
    (F : ByteArray → List NV → Bool) (hExt : ValExt (hdrLen (toV P17)) F)
    (ck vk c : Digest) (front0 payload : Proof) (log : Log)
    (h : (verifyFill (toV P17) lens adv st0 (Fck ck F) vk c front0 payload).runLog log = some true) :
    ∃ ff raw opened, Filled front0 ff ∧ Restored ff raw opened ∧
      (VS6 (toV P17) F vk c raw).runLog log = some true ∧
      fmAns (fsQ6 P17 raw) zeroDL log ckChain = some ck := by
  have hhdr : hdrLen (toV P17) ≤ 65520 := by decide
  obtain ⟨ff, ok, hFck⟩ := verifyFill_log (toV P17) lens adv st0 (Fck ck F) vk c front0 payload log h
  have hF := verifyWithFast_mono (toV P17) (Fck ck F) F
    (fun π acc hh => (Bool.and_eq_true_iff.mp hh).1) vk c ff payload log hFck
  obtain ⟨raw, opened, run⟩ := fast_to_spec (toV P17) hhdr F hExt vk c ff payload log hF
  obtain ⟨raw', opened', run'⟩ := fast_to_spec (toV P17) hhdr (Fck ck F)
    (Fck_valExt _ ck F hExt) vk c ff payload log hFck
  have restored := verifyWith_restored run
  have restored' := verifyWith_restored run'
  have accepts := verifyWith_replays (toV P17) F hhdr vk c ff payload log raw opened run
  have accepts' := verifyWith_replays (toV P17) (Fck ck F) hhdr vk c ff payload log raw' opened' run'
  obtain ⟨acc, hacc, _, hdraws⟩ := Lvm6.DriverChain.driver_chain_of P17 Lvm6.DriverChain.walkOK_P17
    (Fck ck F) vk c raw' log accepts'
  have hck := of_decide_eq_true (Bool.and_eq_true_iff.mp hacc).2
  obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hck
  have chain' : fmAns (fsQ6 P17 raw') zeroDL log ckChain = some ck := by
    have := hdraws (ckChain - 2) hlt
    rw [hget] at this
    exact this
  refine ⟨ff, raw, opened, ⟨ok.1, fun a b hb => ok.2.1 a b (Nat.le_trans hb (Nat.le_max_right _ _)),
      fun a b ha _ => ok.2.2 a b ha⟩,
    restored, accepts, ?_⟩
  rw [← chain']
  refine fmAns_congr zeroDL log ckChain fun p hp a => ?_
  unfold fsQ6
  split
  · rfl
  · have low := msg_low hp
    have e1 := field_restored_at restored (i := 0) (start := 0) (stop := 65520) (dest := 0)
      (off := (msg6 P17 p).1) (len := (msg6 P17 p).2) (by simp [fieldSites]) (Nat.zero_le _) low
    have e2 := field_restored_at restored' (i := 0) (start := 0) (stop := 65520) (dest := 0)
      (off := (msg6 P17 p).1) (len := (msg6 P17 p).2) (by simp [fieldSites]) (Nat.zero_le _) low
    rw [e1, e2]

end Multiproof.SmallCaps
