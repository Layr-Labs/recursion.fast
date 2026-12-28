-- R15 H19 port of CryptoOps #140 G3R24ChainProof.
import R15Chain

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

namespace Lvm6.X.ScheduleChain

open RecursionFast Lvm Lvm.X Lvm.FS
open LeanVM.Protocol.Compile (Ev)

def msgsOfV (sh : V.VShape) : List (ℕ × ℕ) :=
  (0, V.hdrLen sh) :: msgsAux sh.levs sh.sched (V.hdrLen sh) 0

def msgOfV (sh : V.VShape) (p : ℕ) : ℕ × ℕ :=
  (msgsOfV sh).getD (p - 1) (0, 0)

def fsQuery (sh : V.VShape) (π : Proof) (p : ℕ) (a : Digest) : ByteArray :=
  if p = 0 then toQ V.q06 else digestBytes a ++ π.extract (msgOfV sh p).1 ((msgOfV sh p).1 + (msgOfV sh p).2)

section Inv

variable (sh : V.VShape) (π : Proof) (L : Log)

/-- **The replay's invariant** at chain position `p`, π offset `o`, a buffer of `b` bytes. -/
structure RS (p o b : ℕ) (st : Digest) (buf body : List UInt8) (h : List Ev) : Prop where
  body : body = π.data.toList.drop o
  buf : buf = (π.data.toList.drop (o - b)).take b
  bo : b ≤ o
  fm : fmAns (fsQuery sh π) zeroDL L p = some st
  len : (samples h).length + 1 = p
  hist : ∀ j (hj : j < (samples h).length),
    ∃ a, fmAns (fsQuery sh π) zeroDL L (j + 2) = some a ∧ (samples h)[j] = Lvm.FS.chalOf a

variable {sh π L}

/-- Absorbing `n` body bytes. -/
theorem RS.absorb {p o b : ℕ} {st : Digest} {buf body : List UInt8} {h : List Ev}
    (hR : RS sh π L p o b st buf body h) (n : ℕ) (h' : List Ev) (hs : samples h' = samples h) :
    RS sh π L p (o + n) (b + n) st (buf ++ body.take n) (body.drop n) h' := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hR
  refine ⟨by rw [e1, List.drop_drop], ?_, by omega, e4, by rw [hs]; exact e5, by rw [hs]; exact e6⟩
  rw [e2, e1, show o + n - (b + n) = o - b by omega, List.take_add, List.drop_drop,
    show o - b + b = o by omega]

theorem msgs_cons {p : ℕ} {m : ℕ × ℕ} {M : List (ℕ × ℕ)} (hm : (msgsOfV sh).drop p = m :: M) :
    msgOfV sh (p + 1) = m ∧ (msgsOfV sh).drop (p + 1) = M := by
  constructor
  · have h0 := congrArg (fun l => l[0]?) hm
    simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero] at h0
    rw [msgOfV, show p + 1 - 1 = p by omega, List.getD_eq_getElem?_getD, h0] <;> rfl
  · rw [← List.drop_drop, hm] <;> rfl

theorem fsQuery_msg {p u n : ℕ} (hm : msgOfV sh (p + 1) = (u, n)) (a : Digest) :
    fsQuery sh π (p + 1) a = toQ (a.toList ++ (π.data.toList.drop u).take n) := by
  rw [fsQuery, if_neg (by omega), hm]
  apply ByteArray.ext
  simp only [ByteArray.data_append, ByteArray.data_extract, toQ, digestBytes]
  apply Array.ext'
  simp [Array.toList_append, Array.toList_extract, List.extract_eq_take_drop] <;> rfl

/-- The specified scheme at a shape. -/
abbrev S6 (sh : V.VShape) (vk : Digest) (dec : List UInt8 → List V.Val → Bool) : Scheme :=
  V.scheme6V sh vk dec

variable {vk : Digest} {dec : List UInt8 → List V.Val → Bool}

/-- **A draw** at a buffer `π[o − b, o)`: it asks `fsQuery (p + 1)`, the chain's next query. -/
theorem draw_step {p o b : ℕ} {st : Digest} {buf body : List UInt8} {h H : List Ev} {caps : List CapI}
    {chk : ℕ → Bool} {upd : List ℕ → ℕ → List ℕ} {ps : List ℕ} {acc : List V.Val} {K : V.Kt}
    {M : List (ℕ × ℕ)} (hR : RS sh π L p o b st buf body h) (hm : (msgsOfV sh).drop p = (o - b, b) :: M)
    (hT : (S6 sh vk dec).trun L (V.PS.draw chk upd ps acc K) st buf caps body h = some (true, H)) :
    ∃ st' h' acc' N, RS sh π L (p + 1) o 0 st' [] body h' ∧ nReads h' = nReads h ∧ (msgsOfV sh).drop (p + 1) = M ∧
      (S6 sh vk dec).trun L (K (upd ps N) acc') st' [] caps body h' = some (true, H) := by
  obtain ⟨hm1, hm2⟩ := msgs_cons hm
  rw [ps_draw] at hT
  obtain ⟨e, hf, hT'⟩ := trun_sample _ _ hT
  have hfm : fmAns (fsQuery sh π) zeroDL L (p + 1) = some e.2 := by
    simp only [fmAns, hR.fm, Option.bind_some]
    rw [fsQuery_msg hm1, ← hR.buf, hf] <;> rfl
  by_cases hc : chk (LeanVM.Protocol.Verifier.eToNat ((S6 sh vk dec).chal e.2)) = true
  · simp only [hc, ↓reduceIte] at hT'
    refine ⟨e.2, _, _, _, ⟨hR.body, by simp, Nat.zero_le _, hfm, ?_, ?_⟩, nReads_sample _ _, hm2, hT'⟩
    · rw [samples_sample, List.length_append, List.length_singleton, hR.len]
    · intro j hj
      rw [samples_sample, List.length_append, List.length_singleton] at hj
      by_cases hjl : j < (samples h).length
      · obtain ⟨a, ha1, ha2⟩ := hR.hist j hjl
        refine ⟨a, ha1, ?_⟩
        simp only [samples_sample, List.getElem_append_left hjl, ha2]
      · have hj' : j = (samples h).length := by omega
        subst hj'
        refine ⟨e.2, by rw [show (samples h).length + 2 = p + 1 by have := hR.len; omega]; exact hfm, ?_⟩
        simp [samples_sample]
        rfl
  · simp only [hc, ↓reduceIte] at hT'
    exact (trun_fail _ _ hT').elim

/-- **`m` reads of `w` bytes**: `w·m` bytes absorbed. -/
theorem rds_step {p : ℕ} {caps : List CapI} {ps : List ℕ} {K : V.Kt} {H : List Ev} (w : ℕ) {ws : List ℕ} :
    ∀ (m : ℕ) {o b : ℕ} {st : Digest} {buf body : List UInt8} {h : List Ev} {acc : List V.Val},
    RS sh π L p o b st buf body h → RdW (S6 sh vk dec) h (List.replicate m w ++ ws) →
    (S6 sh vk dec).trun L (V.PS.rep (V.PS.rd w) m ps acc K) st buf caps body h = some (true, H) →
    ∃ acc' buf' body' h', RS sh π L p (o + w * m) (b + w * m) st buf' body' h' ∧ RdW (S6 sh vk dec) h' ws ∧
      (S6 sh vk dec).trun L (K ps acc') st buf' caps body' h' = some (true, H)
  | 0, o, b, st, buf, body, h, acc, hR, hW, hT => ⟨acc, buf, body, h, hR, hW, hT⟩
  | m + 1, o, b, st, buf, body, h, acc, hR, hW, hT => by
    rw [ps_rep_succ, ps_rd] at hT
    have hT' := trun_read _ _ hT
    rw [List.replicate_succ, List.cons_append] at hW
    rw [hW.head] at hT'
    have hR' := hR.absorb w (h ++ [Ev.read ((S6 sh vk dec).decE (body.take w))]) (samples_read _ _)
    obtain ⟨acc', buf', body', h', hR'', hW'', hT''⟩ := rds_step w m hR' (hW.read _) hT'
    refine ⟨acc', buf', body', h', ?_, hW'', hT''⟩
    rw [show o + w * (m + 1) = o + w + w * m by ring, show b + w * (m + 1) = b + w + w * m by ring]
    exact hR''

/-- **`k` draws** on an empty buffer. -/
theorem draws_step {o : ℕ} {body : List UInt8} {caps : List CapI} {ps : List ℕ} {K : V.Kt} {H : List Ev}
    {M : List (ℕ × ℕ)} :
    ∀ (k : ℕ) {p : ℕ} {st : Digest} {h : List Ev} {acc : List V.Val},
    RS sh π L p o 0 st [] body h → (msgsOfV sh).drop p = List.replicate k (o, 0) ++ M →
    (S6 sh vk dec).trun L (V.PS.rep (V.PS.draw V.tt V.keepPs) k ps acc K) st [] caps body h = some (true, H) →
    ∃ st' h' acc', RS sh π L (p + k) o 0 st' [] body h' ∧ nReads h' = nReads h ∧ (msgsOfV sh).drop (p + k) = M ∧
      (S6 sh vk dec).trun L (K ps acc') st' [] caps body h' = some (true, H)
  | 0, p, st, h, acc, hR, hm, hT => ⟨st, h, acc, hR, rfl, hm, hT⟩
  | k + 1, p, st, h, acc, hR, hm, hT => by
    rw [ps_rep_succ] at hT
    obtain ⟨st', h', acc', N, hR', hn', hm', hT'⟩ :=
      draw_step (M := List.replicate k (o, 0) ++ M) hR (by rw [hm, Nat.sub_zero] <;> rfl) hT
    obtain ⟨st'', h'', acc'', hR'', hn'', hm'', hT''⟩ := draws_step k hR' hm' hT'
    refine ⟨st'', h'', acc'', ?_, hn''.trans hn', ?_, hT''⟩
    · rw [show p + (k + 1) = p + 1 + k by ring]; exact hR''
    · rw [show p + (k + 1) = p + 1 + k by ring]; exact hm''

theorem posRest_step {o : ℕ} {body : List UInt8} {caps : List CapI} {K : V.Kt} {H : List Ev}
    {M : List (ℕ × ℕ)} (ht : ℕ) :
    ∀ (cs : List ℕ) {p : ℕ} {st : Digest} {h : List Ev} {ps : List ℕ} {acc : List V.Val},
    RS sh π L p o 0 st [] body h → (msgsOfV sh).drop p = List.replicate cs.length (o, 0) ++ M →
    (S6 sh vk dec).trun L (V.PS.posRest ht cs ps acc K) st [] caps body h = some (true, H) →
    ∃ st' h' ps' acc', RS sh π L (p + cs.length) o 0 st' [] body h' ∧ nReads h' = nReads h ∧
      (msgsOfV sh).drop (p + cs.length) = M ∧
      ps'.length = ps.length + cs.sum ∧ (S6 sh vk dec).trun L (K ps' acc') st' [] caps body h' = some (true, H)
  | [], p, st, h, ps, acc, hR, hm, hT => ⟨st, h, ps, acc, hR, rfl, hm, by simp, hT⟩
  | c :: cs, p, st, h, ps, acc, hR, hm, hT => by
    rw [ps_posRest_cons] at hT
    obtain ⟨st', h', acc', N, hR', hn', hm', hT'⟩ :=
      draw_step (M := List.replicate cs.length (o, 0) ++ M) hR (by rw [hm, Nat.sub_zero] <;> rfl) hT
    obtain ⟨st'', h'', ps'', acc'', hR'', hn'', hm'', hl'', hT''⟩ := posRest_step ht cs hR' hm' hT'
    refine ⟨st'', h'', ps'', acc'', ?_, hn''.trans hn', ?_, ?_, hT''⟩
    · rw [List.length_cons, show p + (cs.length + 1) = p + 1 + cs.length by ring]; exact hR''
    · rw [List.length_cons, show p + (cs.length + 1) = p + 1 + cs.length by ring]; exact hm''
    · simp only [hl'', V.addPs, List.length_append, length_posList, List.sum_cons] <;> omega

theorem item_step (it : V.Item) (r : List V.Item) {p o b : ℕ} {st : Digest} {buf body : List UInt8}
    {h H : List Ev} {caps : List CapI} {ps : List ℕ} {acc : List V.Val} {K : V.Kt}
    (hR : RS sh π L p o b st buf body h) (hC : CapsOK sh.levs caps)
    (hok : walkOK sh.levs (it :: r) caps.length ps.length b = true)
    (hm : (msgsOfV sh).drop p = msgsAux sh.levs (it :: r) o b) (hW : RdW (S6 sh vk dec) h (V.widths (it :: r)))
    (hT : (S6 sh vk dec).trun L (V.PS.item sh.levs it ps acc K) st buf caps body h = some (true, H)) :
    ∃ p' o' b' st' buf' body' h' caps' ps' acc', RS sh π L p' o' b' st' buf' body' h' ∧
      RdW (S6 sh vk dec) h' (V.widths r) ∧
      CapsOK sh.levs caps' ∧ walkOK sh.levs r caps'.length ps'.length b' = true ∧
      (msgsOfV sh).drop p' = msgsAux sh.levs r o' b' ∧
      (S6 sh vk dec).trun L (K ps' acc') st' buf' caps' body' h' = some (true, H) := by
  cases it with
  | E k =>
    rw [ps_item_E] at hT
    rw [V.widths, V.widthsI, flatten_replicate_single] at hW
    obtain ⟨acc', buf', body', h', hR', hW', hT'⟩ := rds_step 16 k hR hW hT
    exact ⟨p, _, _, st, buf', body', h', caps, ps, acc', hR', hW', hC, hok, hm, hT'⟩
  | K k =>
    rw [ps_item_K] at hT
    rw [V.widths, V.widthsI, flatten_replicate_single] at hW
    obtain ⟨acc', buf', body', h', hR', hW', hT'⟩ := rds_step 8 k hR hW hT
    exact ⟨p, _, _, st, buf', body', h', caps, ps, acc', hR', hW', hC, hok, hm, hT'⟩
  | cap i =>
    simp only [walkOK, Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨hi, hlv⟩, hok⟩ := hok
    rw [ps_item_cap] at hT
    have hT' := trun_commit _ _ hT
    have hcb : (S6 sh vk dec).capBytes (sh.levs.getD i default).ht (sh.levs.getD i default).wd =
        32 * 2 ^ (sh.levs.getD i default).lv := by
      show 32 * 2 ^ V.capOfL sh.levs _ _ = _
      rw [hlv]
    rw [hcb] at hT'
    have hR' := hR.absorb (32 * 2 ^ (sh.levs.getD i default).lv)
      (h ++ [Ev.commit (sh.levs.getD i default).ht (sh.levs.getD i default).wd
        ((S6 sh vk dec).wordOf L ((S6 sh vk dec).capI (sh.levs.getD i default).ht (sh.levs.getD i default).wd body))])
      (samples_commit _ _ _ _)
    refine ⟨p, _, _, st, _, _, _, _, ps, _, hR', hW.congr (nReads_commit _ _ _ _), fun k hk => ?_,
      by rw [List.length_append, List.length_singleton]; exact hok, hm, hT'⟩
    rw [List.length_append, List.length_singleton] at hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | hk
    · rw [List.getElem_append_left hk]; exact hC k hk
    · subst hk
      simp only [List.getElem_concat_length]
      rw [← hi]
      exact ⟨rfl, rfl, hlv⟩
  | G g =>
    rw [ps_item_G, ps_rd] at hT
    have hT' := trun_read _ _ hT
    have hW8 : RdW (S6 sh vk dec) h (8 :: V.widths r) := hW
    rw [hW8.head] at hT'
    have hR' := hR.absorb 8 (h ++ [Ev.read ((S6 sh vk dec).decE (body.take 8))]) (samples_read _ _)
    obtain ⟨st', h', acc', N, hR'', hn'', hm'', hT''⟩ :=
      draw_step (M := msgsAux sh.levs r (o + 8) 0) hR'
        (by rw [hm, show o + 8 - (b + 8) = o - b by omega] <;> rfl) hT'
    exact ⟨_, _, _, st', _, _, h', caps, ps, acc', hR'', (hW8.read _).congr hn'', hC, hok, hm'', hT''⟩
  | D k =>
    cases k with
    | zero => exact ⟨p, o, b, st, buf, body, h, caps, ps, acc, hR, hW, hC, hok, hm, hT⟩
    | succ k =>
      rw [ps_item_D, ps_rep_succ] at hT
      obtain ⟨st', h', acc', N, hR', hn', hm', hT'⟩ :=
        draw_step (M := List.replicate k (o, 0) ++ msgsAux sh.levs r o 0) hR (by rw [hm] <;> rfl) hT
      obtain ⟨st'', h'', acc'', hR'', hn'', hm'', hT''⟩ := draws_step k hR' hm' hT'
      exact ⟨_, _, _, st'', _, _, h'', caps, ps, acc'', hR'', hW.congr (hn''.trans hn'), hC, hok, hm'', hT''⟩
  | B =>
    rw [ps_item_B] at hT
    obtain ⟨st', h', acc', N, hR', hn', hm', hT'⟩ :=
      draw_step (M := msgsAux sh.levs r o 0) hR (by rw [hm] <;> rfl) hT
    exact ⟨_, _, _, st', _, _, h', caps, ps, acc', hR', hW.congr hn', hC, hok, hm', hT'⟩
  | pos i g =>
    rw [ps_item_pos, ps_rd] at hT
    have hT' := trun_read _ _ hT
    have hW8 : RdW (S6 sh vk dec) h (8 :: V.widths r) := hW
    rw [hW8.head] at hT'
    have hR' := hR.absorb 8 (h ++ [Ev.read ((S6 sh vk dec).decE (body.take 8))]) (samples_read _ _)
    obtain ⟨st', h', acc', N, hR'', hn'', hm'', hT''⟩ :=
      draw_step (M := List.replicate ((sh.levs.getD i default).draws - 1) (o + 8, 0) ++
        msgsAux sh.levs r (o + 8) 0) hR' (by rw [hm, show o + 8 - (b + 8) = o - b by omega] <;> rfl) hT'
    have hcl : (sh.levs.getD i default).cnts.tail.length = (sh.levs.getD i default).draws - 1 := by
      rw [List.length_tail, length_cnts]
    rw [← hcl] at hm''
    obtain ⟨st₃, h₃, ps₃, acc₃, hR₃, hn₃, hm₃, hl₃, hT₃⟩ :=
      posRest_step (sh.levs.getD i default).ht (sh.levs.getD i default).cnts.tail hR'' hm'' hT''
    refine ⟨_, _, _, st₃, _, _, h₃, caps, ps₃, acc₃, hR₃, (hW8.read _).congr (hn₃.trans hn''), hC, ?_, hm₃, hT₃⟩
    have hl : ps₃.length = (sh.levs.getD i default).cnts.sum := by
      simp only [hl₃, V.addPs, List.length_append, length_posList, List.length_nil, Nat.zero_add,
        headD_add_sum_tail]
    rw [hl]
    exact hok
  | «open» i =>
    simp only [walkOK, Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨hb, hpl⟩, hoc⟩, hok⟩ := hok
    subst hb
    rw [ps_item_open] at hT
    obtain ⟨ci, rows, rest, hci, ho, hT'⟩ := trun_query _ _ hT
    have hrest := openAll_rest _ _ ci ps body rest rows ho
    obtain ⟨hi, hci'⟩ := List.getElem?_eq_some_iff.mp hci
    obtain ⟨c1, c2, c3⟩ := hC i hi
    rw [hci'] at c1 c2 c3
    have hlb : (S6 sh vk dec).lb ci + 32 * (ci.ht - ci.lv) =
        (sh.levs.getD i default).lb + 32 * (sh.levs.getD i default).path := by
      show 8 * min (V.occL sh.levs ci.ht ci.wd) ci.wd + 32 * (ci.ht - ci.lv) = _
      rw [c1, c2, c3, hoc]; rfl
    rw [hlb, hpl] at hrest
    have hbuf : buf = [] := by rw [hR.buf]; simp
    refine ⟨p, o + (sh.levs.getD i default).t * ((sh.levs.getD i default).lb + 32 * (sh.levs.getD i default).path),
      0, st, buf, rest, _, caps, ps, _, ⟨?_, ?_, Nat.zero_le _, hR.fm, ?_, ?_⟩, hW.congr (nReads_query _ _), hC, hok,
      hm, hT'⟩
    · rw [hrest, hR.body, List.drop_drop]
    · rw [hbuf]; simp
    · rw [samples_query]; exact hR.len
    · rw [samples_query]; exact hR.hist

/-- **The walk**: along an accepting replay, the history's challenges are the chain's. -/
theorem walk_run (x : List UInt8) :
    ∀ (s : List V.Item) {p o b : ℕ} {st : Digest} {buf body : List UInt8} {h H : List Ev} {caps : List CapI}
      {ps : List ℕ} {acc : List V.Val},
    RS sh π L p o b st buf body h → CapsOK sh.levs caps → walkOK sh.levs s caps.length ps.length b = true →
    (msgsOfV sh).drop p = msgsAux sh.levs s o b → RdW (S6 sh vk dec) h (V.widths s) →
    (S6 sh vk dec).trun L (V.PS.walk sh.levs s ps acc fun _ acc => .ret (dec x acc)) st buf caps body h =
      some (true, H) →
    ∀ j (hj : j < (samples H).length),
      ∃ a, fmAns (fsQuery sh π) zeroDL L (j + 2) = some a ∧ (samples H)[j] = Lvm.FS.chalOf a
  | [], p, o, b, st, buf, body, h, H, caps, ps, acc, hR, _, _, _, _, hT => by
    rw [ps_walk_nil] at hT
    have hH := trun_ret _ _ hT
    subst hH
    exact hR.hist
  | it :: r, p, o, b, st, buf, body, h, H, caps, ps, acc, hR, hC, hok, hm, hW, hT => by
    rw [ps_walk_cons] at hT
    obtain ⟨p', o', b', st', buf', body', h', caps', ps', acc', hR', hW', hC', hok', hm', hT'⟩ :=
      item_step it r hR hC hok hm hW hT
    exact walk_run x r hR' hC' hok' hm' hW' hT'

end Inv

/-- The parent's first-match replay argument over the actual verifier schedule. -/
theorem chainSpecOfV (sh : V.VShape) (hw : walkOK sh.levs sh.sched 0 0 0 = true)
    (vk : Digest) (dec : List UInt8 → List V.Val → Bool) (π : Proof) (L : Log)
    (x body : List UInt8) (a₁ : Digest) (H : List Ev)
    (hh : (V.scheme6V sh vk dec).hdr π = some (x, body))
    (h1 : fmAns (fsQuery sh π) zeroDL L 1 = some a₁)
    (hT : (V.scheme6V sh vk dec).trun L ((V.scheme6V sh vk dec).P x) a₁ [] [] body [] = some (true, H)) :
    ∀ j (hj : j < (samples H).length),
      ∃ a, fmAns (fsQuery sh π) zeroDL L (j + 2) = some a ∧ (samples H)[j] = Lvm.FS.chalOf a := by
  have hh' : V.hdr6 sh π = some (x, body) := hh
  have hb : body = π.data.toList.drop (V.hdrLen sh) := by
    rw [V.hdr6] at hh'
    by_cases hz : V.hdrLen sh ≤ π.size
    · rw [if_pos hz] at hh'
      simp only [Option.some.injEq, Prod.mk.injEq] at hh'
      exact hh'.2.symm
    · rw [if_neg hz] at hh'
      exact absurd hh' (by simp)
  have hR : RS sh π L 1 (V.hdrLen sh) 0 a₁ [] body [] :=
    ⟨hb, by simp, Nat.zero_le _, h1, rfl, fun j hj => absurd hj (by simp [samples])⟩
  exact walk_run (vk := vk) (dec := dec) x sh.sched (caps := []) (ps := []) (acc := []) hR
    (fun k hk => absurd hk (by simp)) hw rfl (fun j => by simp [nReads]; rfl) hT

open Lvm6.Node.R14 (shV24)

theorem fsQuery_shV24 : fsQuery shV24 = fsQ24 := rfl

theorem chainSpec24 (vk : Digest) (dec : List UInt8 → List V.Val → Bool) (π : Proof) (L : Log)
    (x body : List UInt8) (a₁ : Digest) (H : List Ev)
    (hh : (V.scheme6V shV24 vk dec).hdr π = some (x, body))
    (h1 : fmAns (fsQ24 π) zeroDL L 1 = some a₁)
    (hT : (V.scheme6V shV24 vk dec).trun L ((V.scheme6V shV24 vk dec).P x) a₁ [] [] body [] = some (true, H)) :
    ∀ j (hj : j < (samples H).length),
      ∃ a, fmAns (fsQ24 π) zeroDL L (j + 2) = some a ∧ (samples H)[j] = Lvm.FS.chalOf a := by
  rw [← fsQuery_shV24] at h1 ⊢
  exact chainSpecOfV shV24 walkOK24 vk dec π L x body a₁ H hh h1 hT

#print axioms chainSpecOfV
#print axioms chainSpec24

end Lvm6.X.ScheduleChain
