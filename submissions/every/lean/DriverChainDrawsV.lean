-- New for M-c3x (C7 stage 2, item 1): `DriverChainDraws` over any transcript shape `v : V.VShape`, with the
-- message map `msgsV v` read off `v`'s own schedule. Lets the stage-2 shape `vS2` (whose schedule no `Shape`
-- gives through `toV`) use the driver chain. Generated from `DriverChainDraws` lines 82–414 by renaming
-- (perl: `fsQ6`→`fsQV`, `msgs6`→`msgsV`, `msgs_cons`→`msgsV_cons`, `sh : Shape`→`v : V.VShape`),
-- plus `msgsV_cons` and `driver_chain_ofV`.
import DriverChainDraws

/-!
# The driver's draws are the chain's answers, at any transcript shape

* **`msgsV v`**, **`msgV v`**, **`nChV v`**, **`fsQV v π`**: `msgs6`/`msg6`/`nCh6`/`fsQ6` with `v.levs`, `v.sched`
  and `V.hdrLen v` in place of a `Shape`'s; `msgsV (toV sh) = msgs6 sh` for every `Shape` (not needed here).
* **`DS`** and the steps `rds_fw` … `walk_fw`: copies over `v`.
* **`driver_chain_ofV v hw`**: an accepting run of `V.VS6 v F vk c π` on a log gives a transcript `F` accepted
  whose `j`-th draw is the first-match chain's answer of `fsQV v π` at position `j + 2`.
-/

set_option autoImplicit false

namespace Lvm6.DriverChainV

open RecursionFast Lvm Lvm.X Lvm6.X
open Lvm6.DriverChain (drawsOf drawsOf_draw drawsOf_rd drawsOf_cap drawsOf_rows ite_t ite_f runLog_ret_false
  runLog_query CapsN)

/-- **The chain's messages** at a transcript shape: the seed `π[0, hdrLen)`, then the schedule's draws. -/
def msgsV (v : V.VShape) : List (ℕ × ℕ) := (0, V.hdrLen v) :: msgsAux v.levs v.sched (V.hdrLen v) 0

/-- The message of chain position `p ≥ 1`. -/
def msgV (v : V.VShape) (p : ℕ) : ℕ × ℕ := (msgsV v).getD (p - 1) (0, 0)

/-- The scan's targets `0 … nChV − 1`. -/
def nChV (v : V.VShape) : ℕ := (msgsV v).length + 1

/-- **The query of chain position `p`**, the previous answer being `a`. -/
def fsQV (v : V.VShape) (π : Proof) (p : ℕ) (a : Digest) : ByteArray :=
  if p = 0 then Lvm.FS.toQ V.q06 else digestBytes a ++ π.extract (msgV v p).1 ((msgV v p).1 + (msgV v p).2)

theorem msgsV_cons {v : V.VShape} {p : ℕ} {m : ℕ × ℕ} {M : List (ℕ × ℕ)} (hm : (msgsV v).drop p = m :: M) :
    msgV v (p + 1) = m ∧ (msgsV v).drop (p + 1) = M := by
  constructor
  · have h0 := congrArg (fun l => l[0]?) hm
    simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero] at h0
    rw [msgV, show p + 1 - 1 = p by omega, List.getD_eq_getElem?_getD, h0] <;> rfl
  · rw [← List.drop_drop, hm] <;> rfl

/-- **The driver's invariant** at chain position `p`, the buffer holding `b` bytes: the buffer is
`π[off − b, off)`, the state is the chain's answer at `p`, and the transcript's draws are the chain's answers at
positions `2 … p`. -/
structure DS (v : V.VShape) (π : Proof) (L : Log) (p b : ℕ) (ns : V.NS) : Prop where
  bo : b ≤ ns.off
  buf : ns.buf = π.extract (ns.off - b) ns.off
  fm : fmAns (fsQV v π) zeroDL L p = some ns.st
  ple : p ≤ (msgsV v).length
  len : (drawsOf ns.acc).length + 1 = p
  hist : ∀ j (hj : j < (drawsOf ns.acc).length),
    fmAns (fsQV v π) zeroDL L (j + 2) = some ((drawsOf ns.acc)[j])


section Steps

variable {v : V.VShape} {π : Proof} {L : Log} {Lv : List V.Lev}

theorem extract_self (π : ByteArray) (o : ℕ) : π.extract o o = ByteArray.empty :=
  ByteArray.extract_eq_empty_iff.mpr (Nat.min_le_left _ _)

/-- Absorbing the next `n` bytes of `π`. -/
theorem DS.absorb {p b : ℕ} {ns : V.NS} (hR : DS v π L p b ns) (n : ℕ) (caps' : List (ℕ × ℕ × ℕ))
    (ps' : List ℕ) (acc' : List V.NV) (nr' : ℕ) (ha : drawsOf acc' = drawsOf ns.acc) :
    DS v π L p (b + n) ⟨ns.off + n, ns.buf ++ π.extract ns.off (ns.off + n), ns.st, caps', ps', acc', nr'⟩ := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hR
  refine ⟨Nat.add_le_add_right e1 n, ?_, e3, e4, by rw [ha]; exact e5, by rw [ha]; exact e6⟩
  show ns.buf ++ π.extract ns.off (ns.off + n) = π.extract (ns.off + n - (b + n)) (ns.off + n)
  rw [e2, ByteArray.extract_append_extract, Nat.min_eq_left (Nat.sub_le _ _),
    Nat.max_eq_right (Nat.le_add_right _ _), show ns.off + n - (b + n) = ns.off - b by omega]

/-- Moving in `π` on an empty buffer. -/
theorem DS.move {p : ℕ} {ns : V.NS} (hR : DS v π L p 0 ns) (o : ℕ) (caps' : List (ℕ × ℕ × ℕ))
    (ps' : List ℕ) (acc' : List V.NV) (nr' : ℕ) (ha : drawsOf acc' = drawsOf ns.acc) :
    DS v π L p 0 ⟨o, ns.buf, ns.st, caps', ps', acc', nr'⟩ := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hR
  refine ⟨Nat.zero_le _, ?_, e3, e4, by rw [ha]; exact e5, by rw [ha]; exact e6⟩
  show ns.buf = π.extract (o - 0) o
  rw [e2, Nat.sub_zero, Nat.sub_zero, extract_self, extract_self]

/-- **`m` reads of `w` bytes**: `w·m` bytes absorbed. -/
theorem rds_fw {p : ℕ} (w : ℕ) :
    ∀ (m : ℕ) {b : ℕ} {ns : V.NS} {k : V.NS → OProg Bool}, DS v π L p b ns →
    ((V.PN π Lv).rep ((V.PN π Lv).rd w) m ns k).runLog L = some true →
    ∃ ns', DS v π L p (b + w * m) ns' ∧ ns'.off = ns.off + w * m ∧ ns'.caps = ns.caps ∧ ns'.ps = ns.ps ∧
      (k ns').runLog L = some true
  | 0, b, ns, k, hR, hT => ⟨ns, hR, rfl, rfl, rfl, hT⟩
  | m + 1, b, ns, k, hR, hT => by
    have hT1 : (if π.size - ns.off < w then OProg.ret false else
        (V.PN π Lv).rep ((V.PN π Lv).rd w) m
          { ns with off := ns.off + w, buf := ns.buf ++ π.extract ns.off (ns.off + w),
                    acc := .rd ns.off w :: ns.acc, nr := ns.nr + 1 } k).runLog L = some true := hT
    by_cases hz : π.size - ns.off < w
    · rw [ite_t hz] at hT1; exact (runLog_ret_false hT1).elim
    · rw [ite_f hz] at hT1
      obtain ⟨ns', hR', ho', hc', hp', hT'⟩ :=
        rds_fw w m (hR.absorb w _ _ _ _ (drawsOf_rd _ _ _)) hT1
      refine ⟨ns', ?_, ?_, hc', hp', hT'⟩
      · rw [show b + w * (m + 1) = b + w + w * m by ring]; exact hR'
      · rw [ho']; show ns.off + w + w * m = _; ring

/-- **A draw** at a buffer `π[off − b, off)`: it asks `fsQV (p + 1)`, the chain's next query. -/
theorem draw_fw {p b : ℕ} {ns : V.NS} {k : V.NS → OProg Bool} {chk : ℕ → Bool} {upd : List ℕ → ℕ → List ℕ}
    {M : List (ℕ × ℕ)} (hR : DS v π L p b ns) (hm : (msgsV v).drop p = (ns.off - b, b) :: M)
    (hT : ((V.PN π Lv).draw chk upd ns k).runLog L = some true) :
    ∃ ns' N, DS v π L (p + 1) 0 ns' ∧ ns'.off = ns.off ∧ ns'.caps = ns.caps ∧ ns'.ps = upd ns.ps N ∧
      (msgsV v).drop (p + 1) = M ∧ (k ns').runLog L = some true := by
  obtain ⟨hm1, hm2⟩ := msgsV_cons hm
  have hpl : p < (msgsV v).length := by
    by_contra hc
    rw [List.drop_eq_nil_of_le (by omega)] at hm
    exact absurd hm (by simp)
  have hT1 : (if 32 + ns.buf.size ≤ queryCap then
      OProg.query (digestBytes ns.st ++ ns.buf) fun a =>
        if chk (answerBits a) then
          k { ns with st := a, buf := ByteArray.empty, ps := upd ns.ps (answerBits a), acc := .draw a :: ns.acc }
        else OProg.ret false
      else OProg.ret false).runLog L = some true := hT
  by_cases hq : 32 + ns.buf.size ≤ queryCap
  · rw [ite_t hq] at hT1
    obtain ⟨e, hf, hT2⟩ := runLog_query hT1
    have hfm : fmAns (fsQV v π) zeroDL L (p + 1) = some e.2 := by
      have hq' : fsQV v π (p + 1) ns.st = digestBytes ns.st ++ ns.buf := by
        rw [fsQV, ite_f (by omega), hm1, hR.buf]
        show _ ++ π.extract (ns.off - b) (ns.off - b + b) = _
        rw [Nat.sub_add_cancel hR.bo]
      simp only [fmAns, hR.fm, Option.bind_some]
      rw [hq', hf]; rfl
    by_cases hc : chk (answerBits e.2) = true
    · rw [ite_t hc] at hT2
      refine ⟨{ ns with st := e.2, buf := ByteArray.empty, ps := upd ns.ps (answerBits e.2), acc := .draw e.2 :: ns.acc },
        answerBits e.2, ⟨Nat.zero_le _, ?_, hfm, hpl, ?_, ?_⟩, rfl, rfl, rfl, hm2, hT2⟩
      · show ByteArray.empty = π.extract (ns.off - 0) ns.off
        rw [Nat.sub_zero, extract_self]
      · show (drawsOf (.draw e.2 :: ns.acc)).length + 1 = p + 1
        rw [drawsOf_draw, List.length_append, List.length_singleton, hR.len]
      · intro j hj
        have hj' : j < (drawsOf (.draw e.2 :: ns.acc)).length := hj
        show fmAns (fsQV v π) zeroDL L (j + 2) = some ((drawsOf (.draw e.2 :: ns.acc))[j])
        rw [drawsOf_draw, List.length_append, List.length_singleton] at hj'
        simp only [drawsOf_draw]
        by_cases hjl : j < (drawsOf ns.acc).length
        · rw [List.getElem_append_left hjl]; exact hR.hist j hjl
        · have hje : j = (drawsOf ns.acc).length := by omega
          subst hje
          rw [List.getElem_concat_length rfl, show (drawsOf ns.acc).length + 2 = p + 1 by have := hR.len; omega]
          exact hfm
    · rw [ite_f hc] at hT2; exact (runLog_ret_false hT2).elim
  · rw [ite_f hq] at hT1; exact (runLog_ret_false hT1).elim

/-- **`n` draws** on an empty buffer. -/
theorem draws_fw :
    ∀ (n : ℕ) {p : ℕ} {ns : V.NS} {k : V.NS → OProg Bool} {M : List (ℕ × ℕ)}, DS v π L p 0 ns →
    (msgsV v).drop p = List.replicate n (ns.off, 0) ++ M →
    ((V.PN π Lv).rep ((V.PN π Lv).draw V.tt V.keepPs) n ns k).runLog L = some true →
    ∃ ns', DS v π L (p + n) 0 ns' ∧ ns'.off = ns.off ∧ ns'.caps = ns.caps ∧ ns'.ps = ns.ps ∧
      (msgsV v).drop (p + n) = M ∧ (k ns').runLog L = some true
  | 0, p, ns, k, M, hR, hm, hT => ⟨ns, hR, rfl, rfl, rfl, hm, hT⟩
  | n + 1, p, ns, k, M, hR, hm, hT => by
    have hT1 : ((V.PN π Lv).draw V.tt V.keepPs ns fun ns' =>
        (V.PN π Lv).rep ((V.PN π Lv).draw V.tt V.keepPs) n ns' k).runLog L = some true := hT
    obtain ⟨ns₁, N, hR₁, ho₁, hc₁, hp₁, hm₁, hT₁⟩ :=
      draw_fw (M := List.replicate n (ns.off, 0) ++ M) hR (by rw [hm, Nat.sub_zero]; rfl) hT1
    obtain ⟨ns₂, hR₂, ho₂, hc₂, hp₂, hm₂, hT₂⟩ := draws_fw n hR₁ (by rw [hm₁, ho₁]) hT₁
    refine ⟨ns₂, ?_, ho₂.trans ho₁, hc₂.trans hc₁, hp₂.trans hp₁, ?_, hT₂⟩
    · rw [show p + (n + 1) = p + 1 + n by ring]; exact hR₂
    · rw [show p + (n + 1) = p + 1 + n by ring]; exact hm₂

/-- **A level's further draws**: one per count, each adding its positions. -/
theorem posRest_fw (ht : ℕ) :
    ∀ (cs : List ℕ) {p : ℕ} {ns : V.NS} {k : V.NS → OProg Bool} {M : List (ℕ × ℕ)}, DS v π L p 0 ns →
    (msgsV v).drop p = List.replicate cs.length (ns.off, 0) ++ M →
    ((V.PN π Lv).posRest ht cs ns k).runLog L = some true →
    ∃ ns', DS v π L (p + cs.length) 0 ns' ∧ ns'.off = ns.off ∧ ns'.caps = ns.caps ∧
      ns'.ps.length = ns.ps.length + cs.sum ∧ (msgsV v).drop (p + cs.length) = M ∧
      (k ns').runLog L = some true
  | [], p, ns, k, M, hR, hm, hT => ⟨ns, hR, rfl, rfl, by simp, hm, hT⟩
  | c :: cs, p, ns, k, M, hR, hm, hT => by
    have hT1 : ((V.PN π Lv).draw V.tt (V.addPs ht c) ns fun ns' =>
        (V.PN π Lv).posRest ht cs ns' k).runLog L = some true := hT
    obtain ⟨ns₁, N, hR₁, ho₁, hc₁, hp₁, hm₁, hT₁⟩ :=
      draw_fw (M := List.replicate cs.length (ns.off, 0) ++ M) hR (by rw [hm, Nat.sub_zero]; rfl) hT1
    obtain ⟨ns₂, hR₂, ho₂, hc₂, hp₂, hm₂, hT₂⟩ := posRest_fw ht cs hR₁ (by rw [hm₁, ho₁]) hT₁
    refine ⟨ns₂, ?_, ho₂.trans ho₁, hc₂.trans hc₁, ?_, ?_, hT₂⟩
    · rw [List.length_cons, show p + (cs.length + 1) = p + 1 + cs.length by ring]; exact hR₂
    · rw [hp₂, hp₁, V.addPs, List.length_append, length_posList, List.sum_cons]; omega
    · rw [List.length_cons, show p + (cs.length + 1) = p + 1 + cs.length by ring]; exact hm₂

/-! ## Openings -/

/-- An accepted climb of `n` levels consumes `32` bytes a level. -/
theorem climbN_fw (π : ByteArray) (L : Log) :
    ∀ (n : ℕ) (d : Digest) (q off : ℕ) (k : Digest → ℕ → OProg Bool),
    (V.climbN π n d q off k).runLog L = some true → ∃ top, (k top (off + 32 * n)).runLog L = some true
  | 0, d, q, off, k, h => ⟨d, h⟩
  | n + 1, d, q, off, k, h => by
    rw [V.climbN] at h
    by_cases hz : π.size < off + 32
    · rw [ite_t hz] at h; exact (runLog_ret_false h).elim
    · rw [ite_f hz] at h
      obtain ⟨e, -, h'⟩ := runLog_query h
      obtain ⟨top, ht⟩ := climbN_fw π L n _ _ _ _ h'
      exact ⟨top, by rw [show off + 32 * (n + 1) = off + 32 + 32 * n by ring]; exact ht⟩

/-- **An accepted opening consumes `|ps| · (lb + 32 · (ht − lv))` bytes.** -/
theorem openN_fw (π : ByteArray) (L : Log) (co ht lv lb : ℕ) :
    ∀ (ps : List ℕ) (off : ℕ) (k : ℕ → List ℕ → OProg Bool),
    (V.openN π co ht lv lb ps off k).runLog L = some true →
    ∃ os, (k (off + ps.length * (lb + 32 * (ht - lv))) os).runLog L = some true
  | [], off, k, h => ⟨[], by simpa [V.openN] using h⟩
  | p :: ps, off, k, h => by
    rw [V.openN] at h
    by_cases hz : π.size - off < lb
    · rw [ite_t hz] at h; exact (runLog_ret_false h).elim
    · rw [ite_f hz] at h
      obtain ⟨e, -, h'⟩ := runLog_query h
      obtain ⟨top, ht'⟩ := climbN_fw π L _ _ _ _ _ h'
      by_cases hc : V.capHit π co ht lv p top = true
      · rw [ite_t hc] at ht'
        obtain ⟨os, ho⟩ := openN_fw π L co ht lv lb ps _ _ ht'
        refine ⟨off :: os, ?_⟩
        rw [List.length_cons,
          show off + (ps.length + 1) * (lb + 32 * (ht - lv)) =
            off + lb + 32 * (ht - lv) + ps.length * (lb + 32 * (ht - lv)) by ring]
        exact ho
      · rw [ite_f hc] at ht'; exact (runLog_ret_false ht').elim

/-! ## Items and the walk -/

/-- **One item** of the schedule. -/
theorem item_fw (it : V.Item) (r : List V.Item) {p b : ℕ} {ns : V.NS} {k : V.NS → OProg Bool}
    (hR : DS v π L p b ns) (hC : CapsN v.levs ns.caps)
    (hok : walkOK v.levs (it :: r) ns.caps.length ns.ps.length b = true)
    (hm : (msgsV v).drop p = msgsAux v.levs (it :: r) ns.off b)
    (hT : ((V.PN π v.levs).item v.levs it ns k).runLog L = some true) :
    ∃ p' b' ns', DS v π L p' b' ns' ∧ CapsN v.levs ns'.caps ∧
      walkOK v.levs r ns'.caps.length ns'.ps.length b' = true ∧
      (msgsV v).drop p' = msgsAux v.levs r ns'.off b' ∧ (k ns').runLog L = some true := by
  cases it with
  | E n =>
    obtain ⟨ns', hR', ho', hc', hp', hT'⟩ := rds_fw 16 n hR hT
    exact ⟨p, _, ns', hR', by rw [hc']; exact hC, by rw [hc', hp']; exact hok, by rw [ho']; exact hm, hT'⟩
  | K n =>
    obtain ⟨ns', hR', ho', hc', hp', hT'⟩ := rds_fw 8 n hR hT
    exact ⟨p, _, ns', hR', by rw [hc']; exact hC, by rw [hc', hp']; exact hok, by rw [ho']; exact hm, hT'⟩
  | cap i =>
    simp only [walkOK, Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨hi, hlv⟩, hok⟩ := hok
    have hT1 : (if π.size < ns.off + 32 * 2 ^ V.capOfL v.levs (v.levs.getD i default).ht (v.levs.getD i default).wd
        then OProg.ret false else
        k { ns with off := ns.off + 32 * 2 ^ V.capOfL v.levs (v.levs.getD i default).ht (v.levs.getD i default).wd,
                    buf := ns.buf ++ π.extract ns.off
                      (ns.off + 32 * 2 ^ V.capOfL v.levs (v.levs.getD i default).ht (v.levs.getD i default).wd),
                    caps := ns.caps ++ [(ns.off, (v.levs.getD i default).ht, (v.levs.getD i default).wd)],
                    acc := .cap (v.levs.getD i default).ht (v.levs.getD i default).wd :: ns.acc }).runLog L =
          some true := hT
    by_cases hz : π.size < ns.off + 32 * 2 ^ V.capOfL v.levs (v.levs.getD i default).ht (v.levs.getD i default).wd
    · rw [ite_t hz] at hT1; exact (runLog_ret_false hT1).elim
    · rw [ite_f hz] at hT1
      rw [hlv] at hT1
      refine ⟨p, _, _, hR.absorb (32 * 2 ^ (v.levs.getD i default).lv) _ _ _ _ (drawsOf_cap _ _ _),
        fun j hj => ?_, ?_, hm, hT1⟩
      · have hj' : j < (ns.caps ++ [(ns.off, (v.levs.getD i default).ht, (v.levs.getD i default).wd)]).length := hj
        show (ns.caps ++ [(ns.off, (v.levs.getD i default).ht, (v.levs.getD i default).wd)])[j].2.1 = _ ∧
          (ns.caps ++ [(ns.off, (v.levs.getD i default).ht, (v.levs.getD i default).wd)])[j].2.2 = _ ∧ _
        rw [List.length_append, List.length_singleton] at hj'
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hj'' | hj''
        · rw [List.getElem_append_left hj'']; exact hC j hj''
        · subst hj''
          simp only [List.getElem_concat_length]
          rw [← hi]
          exact ⟨rfl, rfl, hlv⟩
      · show walkOK v.levs r
          (ns.caps ++ [(ns.off, (v.levs.getD i default).ht, (v.levs.getD i default).wd)]).length ns.ps.length _ = true
        rw [List.length_append, List.length_singleton]; exact hok
  | G g =>
    have hT1 : ((V.PN π v.levs).rep ((V.PN π v.levs).rd 8) 1 ns fun ns' =>
        (V.PN π v.levs).draw (V.pw g) V.keepPs ns' k).runLog L = some true := hT
    obtain ⟨ns₁, hR₁, ho₁, hc₁, hp₁, hT₁⟩ := rds_fw 8 1 hR hT1
    rw [Nat.mul_one] at hR₁ ho₁
    obtain ⟨ns₂, N, hR₂, ho₂, hc₂, hp₂, hm₂, hT₂⟩ :=
      draw_fw (M := msgsAux v.levs r (ns.off + 8) 0) hR₁
        (by rw [hm, ho₁, show ns.off + 8 - (b + 8) = ns.off - b by omega]; rfl) hT₁
    refine ⟨_, _, ns₂, hR₂, by rw [hc₂, hc₁]; exact hC, ?_, by rw [ho₂, ho₁]; exact hm₂, hT₂⟩
    rw [hc₂, hc₁, hp₂, hp₁]; exact hok
  | D n =>
    cases n with
    | zero => exact ⟨p, b, ns, hR, hC, hok, hm, hT⟩
    | succ n =>
      have hT1 : ((V.PN π v.levs).draw V.tt V.keepPs ns fun ns' =>
          (V.PN π v.levs).rep ((V.PN π v.levs).draw V.tt V.keepPs) n ns' k).runLog L = some true := hT
      obtain ⟨ns₁, N, hR₁, ho₁, hc₁, hp₁, hm₁, hT₁⟩ :=
        draw_fw (M := List.replicate n (ns.off, 0) ++ msgsAux v.levs r ns.off 0) hR (by rw [hm]; rfl) hT1
      obtain ⟨ns₂, hR₂, ho₂, hc₂, hp₂, hm₂, hT₂⟩ := draws_fw n hR₁ (by rw [hm₁, ho₁]) hT₁
      refine ⟨_, _, ns₂, hR₂, by rw [hc₂, hc₁]; exact hC, ?_, by rw [ho₂, ho₁]; exact hm₂, hT₂⟩
      rw [hc₂, hc₁, hp₂, hp₁]; exact hok
  | B =>
    obtain ⟨ns₁, N, hR₁, ho₁, hc₁, hp₁, hm₁, hT₁⟩ :=
      draw_fw (M := msgsAux v.levs r ns.off 0) hR (by rw [hm]; rfl) hT
    refine ⟨_, _, ns₁, hR₁, by rw [hc₁]; exact hC, ?_, by rw [ho₁]; exact hm₁, hT₁⟩
    rw [hc₁, hp₁]; exact hok
  | pos i g =>
    have hT1 : ((V.PN π v.levs).rep ((V.PN π v.levs).rd 8) 1 { ns with ps := [] } fun ns' =>
        (V.PN π v.levs).draw (V.pw g) (V.addPs (v.levs.getD i default).ht ((v.levs.getD i default).cnts.headD 0))
          ns' fun ns'' =>
            (V.PN π v.levs).posRest (v.levs.getD i default).ht (v.levs.getD i default).cnts.tail ns'' k).runLog L =
        some true := hT
    have hR0 : DS v π L p b { ns with ps := [] } := ⟨hR.bo, hR.buf, hR.fm, hR.ple, hR.len, hR.hist⟩
    obtain ⟨ns₁, hR₁, ho₁, hc₁, hp₁, hT₁⟩ := rds_fw 8 1 hR0 hT1
    rw [Nat.mul_one] at hR₁ ho₁
    have ho₁' : ns₁.off = ns.off + 8 := ho₁
    have hc₁' : ns₁.caps = ns.caps := hc₁
    have hp₁' : ns₁.ps = [] := hp₁
    obtain ⟨ns₂, N, hR₂, ho₂, hc₂, hp₂, hm₂, hT₂⟩ :=
      draw_fw (M := List.replicate ((v.levs.getD i default).draws - 1) (ns.off + 8, 0) ++
        msgsAux v.levs r (ns.off + 8) 0) hR₁
        (by rw [hm, ho₁', show ns.off + 8 - (b + 8) = ns.off - b by omega]; rfl) hT₁
    have hcl : (v.levs.getD i default).cnts.tail.length = (v.levs.getD i default).draws - 1 := by
      rw [List.length_tail, length_cnts]
    rw [← hcl] at hm₂
    obtain ⟨ns₃, hR₃, ho₃, hc₃, hp₃, hm₃, hT₃⟩ :=
      posRest_fw (v.levs.getD i default).ht (v.levs.getD i default).cnts.tail hR₂ (by rw [hm₂, ho₂, ho₁']) hT₂
    refine ⟨_, _, ns₃, hR₃, by rw [hc₃, hc₂, hc₁']; exact hC, ?_, by rw [ho₃, ho₂, ho₁']; exact hm₃, hT₃⟩
    have hl : ns₃.ps.length = (v.levs.getD i default).cnts.sum := by
      rw [hp₃, hp₂, hp₁', V.addPs, List.length_append, length_posList, List.length_nil, Nat.zero_add,
        headD_add_sum_tail]
    rw [hc₃, hc₂, hc₁', hl]
    exact hok
  | «open» i =>
    simp only [walkOK, Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨hb, hpl⟩, hoc⟩, hok⟩ := hok
    subst hb
    have hT1 : (match ns.caps[i]? with
      | none => OProg.ret false
      | some (co, ht, w) =>
        V.openN π co ht (V.capOfL v.levs ht w) (8 * min (V.occL v.levs ht w) w) ns.ps ns.off fun off' os =>
          k { ns with off := off',
                      acc := .rows i ns.ps w (V.occL v.levs ht w) (8 * min (V.occL v.levs ht w) w) os ::
                        ns.acc }).runLog L = some true := hT
    cases hci : ns.caps[i]? with
    | none => rw [hci] at hT1; exact (runLog_ret_false hT1).elim
    | some ci =>
      obtain ⟨co, ht, w⟩ := ci
      rw [hci] at hT1
      obtain ⟨hi, hci'⟩ := List.getElem?_eq_some_iff.mp hci
      obtain ⟨c1, c2, c3⟩ := hC i hi
      rw [hci'] at c1 c2
      have c1' : ht = (v.levs.getD i default).ht := c1
      have c2' : w = (v.levs.getD i default).wd := c2
      subst c1' c2'
      obtain ⟨os, hT2⟩ := openN_fw π L _ _ _ _ _ _ _ hT1
      rw [c3, hoc, hpl] at hT2
      exact ⟨p, 0, _, hR.move _ _ _ _ _ (drawsOf_rows _ _ _ _ _ _ _), hC, hok, hm, hT2⟩

/-- **The walk**: an accepting run of the driver on a schedule reaches the continuation at a state with the
invariant. -/
theorem walk_fw :
    ∀ (s : List V.Item) {p b : ℕ} {ns : V.NS} {k : V.NS → OProg Bool}, DS v π L p b ns →
    CapsN v.levs ns.caps → walkOK v.levs s ns.caps.length ns.ps.length b = true →
    (msgsV v).drop p = msgsAux v.levs s ns.off b →
    (V.driveN π v.levs s ns k).runLog L = some true →
    ∃ p' b' ns', DS v π L p' b' ns' ∧ (msgsV v).drop p' = [] ∧ (k ns').runLog L = some true
  | [], p, b, ns, k, hR, _, _, hm, hT => ⟨p, b, ns, hR, hm, hT⟩
  | it :: r, p, b, ns, k, hR, hC, hok, hm, hT => by
    have hT1 : ((V.PN π v.levs).item v.levs it ns fun ns' => V.driveN π v.levs r ns' k).runLog L =
        some true := hT
    obtain ⟨p', b', ns', hR', hC', hok', hm', hT'⟩ := item_fw it r hR hC hok hm hT1
    exact walk_fw r hR' hC' hok' hm' hT'

end Steps

/-! ## The verifier -/

/-- **The driver's draws are the chain's answers**, at a transcript shape whose walk has the static facts:
`DriverChain.driver_chain_of` with `v` in place of `toV sh`. -/
theorem driver_chain_ofV (v : V.VShape) (hw : walkOK v.levs v.sched 0 0 0 = true)
    (F : ByteArray → List V.NV → Bool) (vk c : Digest) (π : Proof) (L : Log)
    (h : (V.VS6 v F vk c π).runLog L = some true) :
    ∃ acc : List V.NV, F π acc = true ∧ (drawsOf acc).length + 2 = nChV v ∧
      ∀ j (hj : j < (drawsOf acc).length),
        fmAns (fsQV v π) zeroDL L (j + 2) = some ((drawsOf acc)[j]) := by
  have h1 : (if V.hdrLen v ≤ π.size then
      if V.hdrOkWith leafStmtF nodeStmtF v.nStar vk c (π.extract 0 (V.hdrLen v)) &&
          decide (32 + V.hdrLen v ≤ queryCap) then
        OProg.query V.q0Q fun a₀ =>
          OProg.query (digestBytes a₀ ++ π.extract 0 (V.hdrLen v)) fun st =>
            V.driveN π v.levs v.sched ⟨V.hdrLen v, ByteArray.empty, st, [], [], [], 0⟩ fun ns =>
              OProg.ret (F π ns.acc && decide (π.size ≤ ns.off))
      else OProg.ret false
    else OProg.ret false).runLog L = some true := h
  by_cases hz : V.hdrLen v ≤ π.size
  · rw [ite_t hz] at h1
    by_cases hk : (V.hdrOkWith leafStmtF nodeStmtF v.nStar vk c (π.extract 0 (V.hdrLen v)) &&
        decide (32 + V.hdrLen v ≤ queryCap)) = true
    · rw [ite_t hk] at h1
      obtain ⟨e₀, hf₀, h2⟩ := runLog_query h1
      obtain ⟨e₁, hf₁, h3⟩ := runLog_query h2
      have hfm0 : fmAns (fsQV v π) zeroDL L 0 = some e₀.2 := by
        have hq : fsQV v π 0 zeroDL = V.q0Q := by rw [fsQV, ite_t rfl]; rfl
        simp only [fmAns]
        rw [hq, hf₀]; rfl
      have hfm1 : fmAns (fsQV v π) zeroDL L 1 = some e₁.2 := by
        have hq : fsQV v π 1 e₀.2 = digestBytes e₀.2 ++ π.extract 0 (V.hdrLen v) := by
          rw [fsQV, ite_f (by decide), show msgV v 1 = (0, V.hdrLen v) from rfl]
          show _ ++ π.extract 0 (0 + V.hdrLen v) = _
          rw [Nat.zero_add]
        simp only [fmAns] at hfm0 ⊢
        rw [hfm0, Option.bind_some, hq, hf₁]; rfl
      have hR : DS v π L 1 0 ⟨V.hdrLen v, ByteArray.empty, e₁.2, [], [], [], 0⟩ :=
        ⟨Nat.zero_le _, (extract_self π _).symm, hfm1, by simp [msgsV], rfl,
          fun j hj => absurd hj (by simp [drawsOf])⟩
      obtain ⟨p', b', ns', hR', hm', hT'⟩ :=
        walk_fw v.sched hR (fun k hk => absurd hk (by simp)) hw rfl h3
      have hacc : F π ns'.acc = true := by
        simp only [OProg.runLog, Option.some.injEq, Bool.and_eq_true] at hT'
        exact hT'.1
      refine ⟨ns'.acc, hacc, ?_, hR'.hist⟩
      have hl : (msgsV v).length ≤ p' := List.drop_eq_nil_iff.mp hm'
      have := hR'.ple
      have := hR'.len
      simp only [nChV]
      omega
    · rw [ite_f hk] at h1; exact (runLog_ret_false h1).elim
  · rw [ite_f hz] at h1; exact (runLog_ret_false h1).elim

end Lvm6.DriverChainV
