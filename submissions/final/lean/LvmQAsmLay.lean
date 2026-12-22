import LvmQLinkSigma
import LvmQBuildWf
import LvmReplay
import LvmSpongeTable
import LvmQLinkBridge
import LvmSchedLit
import LvmQSigLeaf

section
-- LvmQLinkMain
section
-- LvmPlanP20
-- New for lvm (WP-16b, kernel time): the static facts of the plan at `P20` from one kernel
-- evaluation of the plan (it was evaluated once per fact: `streamOk_P20`, `planCap_P20`,
-- `plan_static_P20`).

/-!
# The plan at `P20`, checked in one pass

`passR` walks the plan once (a `List.rec`: one iota step per entry) and checks at every entry `i`
`elemF`: `entryOk` (QL's stream facts; the cap entry's length from a table `lk`), the length
`≡ 0 mod 8` after `q₀`, the length `≤ queryCap`. A cursor over the table checks its entries'
lengths on the way, and at the end the count and two sums: `Σ clenC` (the reassembled body) and
`Σ (40 + len)` (`slenS`). **`passR_P20`** is the one decision; **`streamOkL_P20`**, `slen_P20`,
`cap_P20`, `node_P20`, `clen_P20` are read off it (`passR_sound`, `entF_sound`).
-/

set_option autoImplicit false

namespace Lvm.PlanChk

open RecursionFast Lvm Lvm.Replay Lvm.QLink

/-- The length of an entry's contribution to the reassembled proof (node queries 64 bytes; as
`NS.clen`). -/
def clenC (e : PE) : ℕ :=
  match e.k with
  | .q0 => 0
  | .leaf => e.len
  | _ => e.len - 32

/-- A table lookup: the length of entry `c`, `0` if `c` is not in the table. -/
def capLk : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (k, l) :: r, c => bif Nat.beq k c then l else capLk r c

/-- `entryOk` with the cap entry's length from `lk` (and the comparisons as `Nat.ble`/`Nat.beq`). -/
def entF (lk : ℕ → ℕ) (e : PE) (i : ℕ) : Bool :=
  match e.k with
  | .q0 => Nat.beq i 0 && Nat.beq e.len 7
  | .fs st => Nat.ble 32 e.len && Nat.blt st i && Nat.ble 1 i
  | .leaf => Nat.ble 1 i
  | .node pe h j lvl cap =>
    Nat.beq e.len 64 && Nat.ble 2 i && Nat.blt lvl h && Nat.ble (j % 8 * h + h) 192 &&
      Nat.blt (pe + j / 8) i && Nat.ble 1 (pe + j / 8) &&
      (match cap with
       | none => true
       | some (ce, co, path) => Nat.beq (co % 8) 0 && Nat.ble path h && Nat.ble 32 co &&
           Nat.ble (co + 32 * 2 ^ (h - path)) (lk ce) && Nat.ble 1 ce && Nat.blt ce i)

/-- The checks at entry `i`. -/
def elemF (lk : ℕ → ℕ) (e : PE) (i : ℕ) : Bool :=
  (Nat.beq i 0 || Nat.beq (e.len % 8) 0) && entF lk e i && Nat.ble e.len queryCap

/-- **The one pass** from entry `i` (sums `s1`, `s2` so far, cursor `cur` into the table). -/
noncomputable def passR (lk : ℕ → ℕ) (n t1 t2 : ℕ) (P : List PE) : List (ℕ × ℕ) → ℕ → ℕ → ℕ → Bool :=
  P.rec (fun cur i s1 s2 => cur.isEmpty && Nat.beq i n && Nat.beq s1 t1 && Nat.beq s2 t2)
    (fun e _ ih cur i s1 s2 => elemF lk e i &&
      cur.casesOn (ih [] (i + 1) (s1 + clenC e) (s2 + (40 + e.len)))
        (fun c rest => bif Nat.beq c.1 i then Nat.beq e.len c.2 && ih rest (i + 1) (s1 + clenC e) (s2 + (40 + e.len))
          else ih (c :: rest) (i + 1) (s1 + clenC e) (s2 + (40 + e.len))))

/-! ## Soundness -/

section
variable (lk : ℕ → ℕ) (n t1 t2 : ℕ)

theorem passR_sound : ∀ (P : List PE) (cur : List (ℕ × ℕ)) (i s1 s2 : ℕ),
    passR lk n t1 t2 P cur i s1 s2 = true →
    (∀ k (hk : k < P.length), elemF lk P[k] (i + k) = true) ∧
    (∀ x ∈ cur, i ≤ x.1 ∧ (P.getD (x.1 - i) default).len = x.2) ∧
    i + P.length = n ∧ s1 + (P.map clenC).sum = t1 ∧ s2 + (P.map fun e => 40 + e.len).sum = t2
  | [], cur, i, s1, s2, h => by
    change (cur.isEmpty && Nat.beq i n && Nat.beq s1 t1 && Nat.beq s2 t2) = true at h
    simp only [Bool.and_eq_true, List.isEmpty_iff, Nat.beq_eq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h
    simp
  | e :: es, cur, i, s1, s2, h => by
    change (elemF lk e i && cur.casesOn (passR lk n t1 t2 es [] (i + 1) (s1 + clenC e) (s2 + (40 + e.len)))
        (fun c rest => bif Nat.beq c.1 i then Nat.beq e.len c.2 &&
            passR lk n t1 t2 es rest (i + 1) (s1 + clenC e) (s2 + (40 + e.len))
          else passR lk n t1 t2 es (c :: rest) (i + 1) (s1 + clenC e) (s2 + (40 + e.len)))) = true at h
    rw [Bool.and_eq_true] at h
    obtain ⟨he, h⟩ := h
    -- the rest of the pass, from `i + 1`, with the cursor it continues with
    have key : ∃ cur', passR lk n t1 t2 es cur' (i + 1) (s1 + clenC e) (s2 + (40 + e.len)) = true ∧
        ∀ x ∈ cur, (x.1 = i ∧ e.len = x.2) ∨ x ∈ cur' := by
      rcases cur with _ | ⟨c, rest⟩
      · exact ⟨[], h, fun x hx => absurd hx List.not_mem_nil⟩
      · by_cases hc : c.1 = i
        · have h' : (Nat.beq e.len c.2 && passR lk n t1 t2 es rest (i + 1) (s1 + clenC e)
              (s2 + (40 + e.len))) = true := by
            simpa [hc, Nat.beq_refl] using h
          rw [Bool.and_eq_true, Nat.beq_eq] at h'
          refine ⟨rest, h'.2, fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx
          · exact Or.inl ⟨hc, h'.1⟩
          · exact Or.inr hx
        · have hb : Nat.beq c.1 i = false := by
            cases hq : Nat.beq c.1 i
            · rfl
            · exact absurd (Nat.eq_of_beq_eq_true hq) hc
          have h' : passR lk n t1 t2 es (c :: rest) (i + 1) (s1 + clenC e) (s2 + (40 + e.len)) = true := by
            simpa [hb] using h
          exact ⟨c :: rest, h', fun x hx => Or.inr hx⟩
    obtain ⟨cur', hr, hcur⟩ := key
    obtain ⟨h1, h2, h3, h4, h5⟩ := passR_sound es cur' (i + 1) _ _ hr
    refine ⟨fun k hk => ?_, fun x hx => ?_, by simp only [List.length_cons]; (clear * - i es n t1 t2 e s1 s2 h3; omega),
      by simp only [List.map_cons, List.sum_cons]; (clear * - s1 e es t1 n t2 i s2 h4; omega), by simp only [List.map_cons, List.sum_cons]; (clear * - s2 e es t2 n t1 i s1 h5; omega)⟩
    · cases k with
      | zero => simpa using he
      | succ k =>
        have := h1 k (by simpa using hk)
        rwa [show i + 1 + k = i + (k + 1) by (clear * - i k n t1 t2 e es s1 s2; omega)] at this
    · rcases hcur x hx with ⟨hxi, hxl⟩ | hx'
      · refine ⟨hxi.ge, ?_⟩
        rw [hxi, Nat.sub_self, List.getD_cons_zero, hxl]
      · obtain ⟨hle, hl⟩ := h2 x hx'
        refine ⟨by (clear * - i x n t1 t2 e es s1 s2 h3 hle; omega), ?_⟩
        rw [show x.1 - i = (x.1 - (i + 1)) + 1 by (clear * - x i n t1 t2 e es s1 s2 h3 hle; omega), List.getD_cons_succ, hl]

end

theorem capLk_spec (P : List PE) : ∀ (tbl : List (ℕ × ℕ)), (∀ x ∈ tbl, (P.getD x.1 default).len = x.2) →
    ∀ c, capLk tbl c = (P.getD c default).len ∨ capLk tbl c = 0
  | [], _, _ => Or.inr rfl
  | (k, l) :: r, h, c => by
    by_cases hk : k = c
    · subst hk
      left
      simp only [capLk, Nat.beq_refl, Bool.cond_true]
      exact (h (k, l) (List.mem_cons_self ..)).symm
    · have hb : Nat.beq k c = false := by
        cases hq : Nat.beq k c
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hq) hk
      simp only [capLk, hb, Bool.cond_false]
      exact capLk_spec P r (fun x hx => h x (List.mem_cons_of_mem _ hx)) c

/-- `entF` with a lookup that is the plan's (where it is not `0`) is `entryOk`. -/
theorem entF_sound (P : List PE) (lk : ℕ → ℕ) (hlk : ∀ c, lk c = (P.getD c default).len ∨ lk c = 0)
    (e : PE) (i : ℕ) (h : entF lk e i = true) : entryOk P e i = true := by
  rcases e with ⟨k, len⟩
  cases k with
  | q0 =>
    simp only [entF, entryOk, Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at h ⊢
    exact h
  | fs st =>
    simp only [entF, entryOk, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, decide_eq_true_eq] at h ⊢
    exact h
  | leaf =>
    simp only [entF, entryOk, Nat.ble_eq, decide_eq_true_eq] at h ⊢
    exact h
  | node pe hh j lvl cap =>
    rcases cap with _ | ⟨ce, co, path⟩
    · simp only [entF, entryOk, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq,
        decide_eq_true_eq, beq_iff_eq] at h ⊢
      exact h
    · simp only [entF, entryOk, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq,
        decide_eq_true_eq, beq_iff_eq] at h ⊢
      obtain ⟨hA, ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩⟩ := h
      refine ⟨hA, ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, ?_⟩, h5⟩, h6⟩⟩
      rcases hlk ce with hl | hl
      · rwa [← hl]
      · rw [hl] at h4
        exfalso
        (clear * - lk i len pe hh j lvl ce co path h4 h3 h1; omega)

/-! ## The decision at `P20` -/

/-- The cap entries at `P20` and their lengths (the FS queries that absorb the caps). -/
def tbl20 : List (ℕ × ℕ) := [(2, 8224), (1250, 4176), (2669, 4176)]

set_option maxRecDepth 200000 in
/-- **The one decision**: the plan at `P20` passes, with 3,895 entries, `Σ clenC = 332328`,
`Σ (40 + len) = 604743`. -/
theorem passR_P20 : passR (capLk tbl20) 3895 332328 604743 (plan P20) tbl20 0 0 0 = true := by
  -- the schedule from `phases_P20_lit` (GOLF-MID's literal), not rebuilt here (GOLF-DEC3)
  rw [plan, planAll, schedule, phases_P20_lit, P20_eq]; decide +kernel

section Generic

variable {P : List PE} {tbl : List (ℕ × ℕ)} {n c sl : ℕ}

/-- **What the one decision gives** for any plan `P` and cap table `tbl` (lvm2 E2-FT: any stage). -/
theorem sound_of (h : passR (capLk tbl) n c sl P tbl 0 0 0 = true) :
    (∀ k (hk : k < P.length), elemF (capLk tbl) P[k] k = true) ∧
    (∀ x ∈ tbl, (P.getD x.1 default).len = x.2) ∧
    P.length = n ∧ (P.map clenC).sum = c ∧ (P.map fun e => 40 + e.len).sum = sl := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := passR_sound _ _ _ _ _ _ _ _ _ h
  refine ⟨fun k hk => ?_, fun x hx => ?_, by rw [Nat.zero_add] at h3; exact h3,
    by rw [Nat.zero_add] at h4; exact h4, by rw [Nat.zero_add] at h5; exact h5⟩
  · have := h1 k hk
    rwa [Nat.zero_add] at this
  · have := (h2 x hx).2
    rwa [Nat.sub_zero] at this

/-- **QL's stream facts** (the first half of `StreamOk`) from the decision. -/
theorem streamOkL_of (h : passR (capLk tbl) n c sl P tbl 0 0 0 = true) : streamOkL P = true := by
  have hlk := capLk_spec P tbl (sound_of h).2.1
  simp only [streamOkL, Bool.and_eq_true, List.all_eq_true]
  refine ⟨fun e he => ?_, fun x hx => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
    have hk' : k + 1 < P.length := by rw [List.length_tail] at hk; (clear * - k P hk; omega)
    have h := (sound_of h).1 _ hk'
    simp only [elemF, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at h
    simp only [List.getElem_tail, beq_iff_eq]
    (clear * - P k hk tbl hk' h; omega)
  · obtain ⟨hk, he⟩ : ∃ hk : x.2 < P.length, P[x.2] = x.1 := by
      have := List.mem_zipIdx_iff_getElem?.mp hx
      rw [List.getElem?_eq_some_iff] at this
      exact this
    have h := (sound_of h).1 _ hk
    simp only [elemF, Bool.and_eq_true] at h
    rw [← he]
    exact entF_sound _ _ hlk _ _ h.1.2

/-- Every planned query is within `queryCap`. -/
theorem cap_of (h : passR (capLk tbl) n c sl P tbl 0 0 0 = true) : ∀ e ∈ P, e.len ≤ queryCap := by
  intro e he
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
  have h := (sound_of h).1 k hk
  simp only [elemF, Bool.and_eq_true, Nat.ble_eq] at h
  exact h.2

/-- Node queries are 64 bytes. -/
theorem node_of (h : passR (capLk tbl) n c sl P tbl 0 0 0 = true) :
    ∀ e ∈ P, ∀ pe h j lvl cap, e.k = .node pe h j lvl cap → e.len = 64 := by
  intro e he pe hh j lvl cap hk
  obtain ⟨k, hk', rfl⟩ := List.getElem_of_mem he
  have h := (sound_of h).1 k hk'
  simp only [elemF, entF, Bool.and_eq_true] at h
  have h2 := h.1.2
  rw [hk] at h2
  simp only [Bool.and_eq_true, Nat.beq_eq] at h2
  exact h2.1.1.1.1.1.1

end Generic

theorem sound_P20 :
    (∀ k (hk : k < (plan P20).length), elemF (capLk tbl20) (plan P20)[k] k = true) ∧
    (∀ x ∈ tbl20, ((plan P20).getD x.1 default).len = x.2) ∧
    (plan P20).length = 3895 ∧ ((plan P20).map clenC).sum = 332328 ∧
    ((plan P20).map fun e => 40 + e.len).sum = 604743 :=
  sound_of passR_P20

theorem elem_P20 {k : ℕ} (hk : k < (plan P20).length) : elemF (capLk tbl20) (plan P20)[k] k = true :=
  sound_P20.1 k hk

/-- **QL's stream facts** at `P20` (the first half of `StreamOk P20`). -/
theorem streamOkL_P20 : streamOkL (plan P20) = true := streamOkL_of passR_P20

/-- `Σ (40 + len)` over the plan's lengths at `P20` (the second half of `StreamOk P20`). -/
theorem slen_P20 : slenS (lens P20) = 604743 := by
  rw [slenS, lens, List.map_map]
  exact sound_P20.2.2.2.2

theorem length_P20 : (plan P20).length = 3895 := sound_P20.2.2.1

theorem clen_P20 : ((plan P20).map clenC).sum = 332328 := sound_P20.2.2.2.1

/-- Every planned query is within `queryCap`. -/
theorem cap_P20 : ∀ e ∈ plan P20, e.len ≤ queryCap := cap_of passR_P20

/-- Node queries are 64 bytes. -/
theorem node_P20 : ∀ e ∈ plan P20, ∀ pe h j lvl cap, e.k = .node pe h j lvl cap → e.len = 64 := node_of passR_P20

end Lvm.PlanChk

end

-- New for lvm (WP-11b-QL): Q_link end to end — its static checks as one Boolean, replay from Q_link's
-- rows, the bridge to WP-8's sponge hypotheses, and the instances at P20 and P8.

-- (GOLF2: 13 declarations that `certified` does not use moved verbatim to `LvmE2QNodeFOff`, outside its import closure.)

/-!
# Q_link end to end

* `qOk_of`: Q_link's static conditions `QOk` from one decidable Boolean `qOkB` (the bounds of the
  QLT entries are proved, not checked).
* **`qlink_replay`**: where Q_link's rows and assertions hold (any memory: the committed one by
  `loopir_sound`, or the interpreter's), with its inputs in place, `V_S` on the proof the stream's
  trace reassembles runs exactly that trace and returns `V_S`'s decision `F` on the hashed bytes `Σ`
  of the stream; and the padding of `Σ`'s last sponge block is pinned.
  `qlink_interp_replay`: the same from `interp (Q_link) = ok` (BLUEPRINT §4.6's `replay`).
* **`padOk_KS`, `streamOf_KS`**: WP-8's `traceDigest_of_KS` hypotheses `PadOk (msgBytes msg) L` and
  `streamOf (msgBytes msg) L = tagTrace :: traceBytes tr`, for `KS` message lanes holding the stream
  (`msg i l` = lane `17 i + l`).
* At `P20`/`P8`: the layouts `lay20`/`lay8`, `StreamOk`, `QOk` and the program check (`segsOk`, hence
  `wf`) decided; `ksLog = recRowsLog + 1` at `P8`, `ksLog = recRowsLog` at `P20` (KS14).
-/

set_option autoImplicit false

namespace Lvm.QLink

open RecursionFast Lvm Lvm.Replay Lvm.Loop Lvm.Loop.Build

/-! ## The static conditions as one Boolean -/

/-- Q_link's static conditions, decidable (the QLT bounds follow from `StreamOk`). -/
def qOkB (p : Params) (lay : Layout) : Bool :=
  decide ((qltEntries p lay).length ≤ 2 ^ lay.aQ) && decide (hashedLen p / 8 + 17 ≤ 2 ^ lay.m) &&
    decide (17 * nBlk (hashedLen p) + 4 ≤ 2 ^ lay.m) && decide (hashedLen p < 2 ^ 64) &&
    ((opens p).all fun o => decide (1 ≤ o.L.path) && decide (o.L.path < o.L.height) &&
      (pchunks o.L.t).all (fun c => decide (c.2 ≤ lay.K)) &&
      decide (eLane p o.ce + 1 + o.co / 8 + 4 * 2 ^ (o.L.height - o.L.path) ≤ 2 ^ lay.m) &&
      decide (o.L.row < 2 ^ 64)) &&
    decide (((opens p).map fun o => o.L.t).sum ≤ 2 ^ lay.pa)

theorem lane1C_lt : lane1C < 2 ^ 64 := lt_of_lt_of_le (ofLE_lt _) (by simp [q0Bytes])

theorem padLane_lt (L q : Nat) : padLane L q < 2 ^ 64 := lt_of_lt_of_le (ofLE_lt _) (by simp)

section
variable {p : Params} {lay : Layout}

theorem hashedLen_mod (hS : StreamOk p) : hashedLen p % 8 = 0 := by
  have := bOff_mod hS.1 (plan p).length (by have := plan_length_ge p; (clear * - p this; omega)) le_rfl
  rw [bOff_end, ← hS.2] at this; exact this

/-- **The QLT entries' bounds**, from the plan's stream facts. -/
theorem qbound_of (hS : StreamOk p) (hT2 : 17 * nBlk (hashedLen p) + 4 ≤ 2 ^ lay.m) (h64 : hashedLen p < 2 ^ 64) :
    ∀ e ∈ qltEntries p lay, lay.sb ≤ e.1 ∧ lay.sb ≤ e.2.1 ∧ e.1 + 5 ≤ lay.sb + 2 ^ lay.m ∧
      e.2.1 + 4 ≤ lay.sb + 2 ^ lay.m ∧ e.2.2 < 2 ^ 64 := by
  have hL8 := hashedLen_mod hS
  have hL48 := hashedLen_ge hS
  have hLb : hashedLen p / 8 + 5 ≤ 2 ^ lay.m := by simp only [nBlk] at hT2; (clear * - p lay hT2 hL8; omega)
  intro e he
  simp only [qltEntries, List.mem_append] at he
  rcases he with (h01 | hmid) | hpad
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h01
    rcases h01 with rfl | rfl <;> dsimp only
    · exact ⟨le_rfl, by (clear * - lay p; omega), by (clear * - lay p h64 hL8 hL48 hLb; omega), by (clear * - lay p h64 hL8 hL48 hLb; omega), by simp [lane0C]⟩
    · exact ⟨by (clear * - lay p; omega), by (clear * - lay p; omega), by (clear * - lay p h64 hL8 hL48 hLb; omega), by (clear * - lay p h64 hL8 hL48 hLb; omega), lane1C_lt⟩
  · obtain ⟨⟨pe, i⟩, hx, hf⟩ := List.mem_filterMap.mp hmid
    have hgi := List.mem_zipIdx_iff_getElem?.mp hx
    simp only at hgi hf
    have hi : i < (plan p).length := by
      by_contra hc; rw [List.getElem?_eq_none (by (clear * - p i lay hc; omega))] at hgi; cases hgi
    have hpe : (plan p).getD i default = pe := by
      rw [List.getD_eq_getElem?_getD, hgi, Option.getD_some]
    split at hf
    · next st hk =>
      cases hf
      have hok := streamOk_entry hS.1 hi
      rw [hpe] at hok
      simp only [entryOk, hk, Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨h32, hst⟩, h1⟩ := hok
      have hin := lanes_in hS h1 hi
      rw [hpe] at hin
      have h8 := streamOk_len hS.1 h1 hi
      rw [hpe] at h8
      have hans : ansLane p st + 4 ≤ hashedLen p / 8 := by
        by_cases h0 : st = 0
        · subst h0; simp only [ansLane, ite_true]; (clear * - p lay h64 hL8 hL48 pe i; omega)
        · have := lanes_in hS (i := st) (by (clear * - st p lay pe i h0; omega)) (by (clear * - st p lay pe i hi hst; omega))
          simp only [ansLane, h0, ite_false]; (clear * - p st lay pe i this; omega)
      dsimp only
      exact ⟨by (clear * - lay p i pe st; omega), by (clear * - lay p st pe i; omega), by (clear * - lay p i hLb pe st h32 hin h8; omega), by (clear * - lay p st hLb pe i hans; omega), by (clear * - pe p lay h64 hL8 hL48 i st hin h8; omega)⟩
    · cases hf
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hpad
    rw [List.mem_range] at hk
    simp only [nBlk] at hT2 hk ⊢
    exact ⟨by (clear * - lay p k h64 hL8 hL48; omega), by (clear * - lay p k h64 hL8 hL48; omega), by (clear * - lay p k hT2 hL8 hk; omega), by (clear * - lay p k hT2 hL8 hk; omega), padLane_lt _ _⟩

theorem qOk_of (hS : StreamOk p) (h : qOkB p lay = true) : QOk p lay := by
  simp only [qOkB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨h1, qbound_of hS h3 h4, h2, fun o ho => ?_, h6⟩
  obtain ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩ := h5 o ho
  exact ⟨a1, a2, a3, a4, a5⟩

end

/-! ## Replay from Q_link's rows -/

-- `sigma` (`Σ`, the hashed bytes of the stream) is in `LvmQLinkSigma` (lvm2 roll 8: off the B program's build path).

theorem traceBytesB_decode {p : Params} {ws : List Word} (hS : StreamOk p) (hL : LaneLink p ws) :
    traceBytesB (decode p ws) = sigma p ws := by
  apply ba_ext
  rw [sigma, bl_mk, stream_of_laneLink hS hL]
  exact traceBytesB_data _

theorem ctxOf_cells (Q : Program) : (ctxOf Q).cells = Q.cells := rfl

section
variable {p : Params} {lay : Layout} {ws : List Word} {c : Ctx} {M : Mem}

end

/-! ## WP-8's sponge hypotheses (`traceDigest_of_KS`) -/

section
variable {ws : List Word} {msg : ℕ → ℕ → LeanVM.Parameters.K}

end

/-! ## The instances at `P20` and `P8` -/

/-- WP-16b: from the plan's one-pass decision (`LvmPlanP20`) and `sizes_P20`'s hashed length. -/
theorem streamOk_P20 : StreamOk P20 :=
  ⟨Lvm.PlanChk.streamOkL_P20, by rw [sizes_P20.2.2.2.2.2.1, Lvm.PlanChk.slen_P20]⟩

-- (lvm2 GOLF: `streamOk_P8`, `qOk_P20`/`qOk_P8`, `segsOk_P20`/`segsOk_P8` and the replays `qlink20_replay`/
-- `qlink8_replay` moved to `LvmQLinkMainP`, outside `Solution`'s import closure: nothing in it uses them, and their
-- kernel decisions cost ≈ 49 s of the certificate's build.)

end Lvm.QLink

end

-- New for lvm (WP-16a): the input map of the assembled node program (BLUEPRINT A19) and Q_link's
-- position `BITS` classes (WP-11b-QL §2, A20).

/-!
# The input map and the position `BITS` classes

The node program's `K` input cells, in order (every region an input array, the arrays tiling
`[0, nK)`, WP-9b's `inOkB`):

| region | cells | array |
|---|---|---|
| stream `Σ` (lane `j` at `j`) | `17·2^rl` | 17-bundle, stride 17, aliased on `C_rec` columns 0–16 |
| `σ'` (`I.sg`) | `2^10` | aliased on `C_rec` column 17 |
| `KS` messages from the split `ksSplit` (`I.xs`) | `17·2^9` | 17-bundle, aliased on `KS`'s `X` columns |
| `KS` digests from the split (`I.ys`) | `4·2^9` | 4-bundle, aliased on `KS`'s `Y` lanes 0–3 |
| trace digest (`I.md`) | `4` | 4-bundle `τ = 0`, `KS` row `B − 1` |
| `PUB` (`pb`) | `2^10` | public: the header's 615 lanes (`b, vk, c_L, s, n, h, σ_leaf`) |
| `QLT` (`qt`) | `2^aQT` | public: Q_link's static table `qltData` |
| `BITS` outputs (`ob`) | `2^bo` | written: Q_sig's regions, the position bits, fields and spares, `s'`'s bits, the PoW fields, the lane classes' spares (`nsB … spEnd`) |

`Q_sig`'s flag, `vk`, `c_L`, `σ_leaf` are `PUB` lanes `0`, `1`, `5`, `18`; Q_link's flag is `PUB`
lane `0`. The position classes (`posSpecs`; lvm2 EV-DIET B: one class per answer lane, shared by all
openings): an opening's row per positions answer and lane `l` writes the bits of the lane that belong to
positions (`bit`, into Q_link's bit region, the form of `LvmQLinkBits.PosBits`; every padded position of
Q_link's bit region, `nRows`) and the fields of the positions that start or end in the lane (`fld`, A20:
`lo` at `fl + g`, `hi` at `fl + 2^pa + g`; positions past `t` write two spare cells, bits past the padded
region spare cells, `spOf`): its `laneOuts`. Lane `l`'s class has the rows of every opening that uses the
lane (in `opens` order) and the union of their outputs (`lnOuts`); a row's output that is not one of its
opening's goes to a spare cell of its own (`posOc`, the region `nsB` after the PoW fields).
-/

set_option autoImplicit false

namespace Lvm.QAsm

open Lvm Lvm.Replay Lvm.Loop Lvm.Loop.Build Lvm.QLink Lvm.QSig Lvm.Bits Lvm.BitsTab

/-- The configuration of a parameter set's node program. -/
structure QCfg where
  /-- The parameter record. -/
  p : Params
  /-- `log₂` of `C_rec`'s rows (`R = 2^rl`). -/
  rl : Nat
  /-- The child's chain-length bound `n' ≤ 2^ln` (`logN`). -/
  ln : Nat
  /-- Q_link's QLT loop (`2^aQ` entries), step array (`2^K`), `readd` region (`2^m`), positions (`2^pa`). -/
  aQ : Nat
  K : Nat
  m : Nat
  pa : Nat
  /-- The QLT array's log-height (`3·2^aQ ≤ 2^aQT`). -/
  aQT : Nat
  /-- The BITS output region's log-size. -/
  bo : Nat

/-- `P20`'s node program. -/
def cfg20 : QCfg := ⟨P20, 14, 20, 11, 8, 18, 10, 13, 15⟩

/-- `P8`'s node program (the test parameter set; `readd` region 2^17 lanes: the stream passes 2^16). -/
def cfg8 : QCfg := ⟨P8, 14, 9, 11, 5, 17, 8, 13, 16⟩

section Regions

variable (C : QCfg)

/-- The stream's cells. -/
def nStream : Nat := 17 * 2 ^ C.rl
/-- `σ'`. -/
def sgB : Nat := nStream C
/-- `σ'`'s region (log): `11` with `leafOut` (lvm2 σ_LEAF: the node's own `σ_leaf` from word `2^10`), else `10`. -/
def sgLog : Nat := if C.p.leafOut then 11 else 10
/-- The `KS` messages from the split (`ksSplit`, KS14). -/
def xsB : Nat := sgB C + 2 ^ sgLog C
/-- The `KS` digests from the split (lvm2 σ_LEAF, `C.p.leafOut`: from `ksSplit − 2^9`, `2^10` rows: the node's own
leaf walk's rows `ksSplit − 2^9 …`, then `Q_sig`'s from the split). -/
def ysB : Nat := xsB C + 17 * 2 ^ 9
/-- The `KS` digests' rows (log): `10` with `leafOut`, else `9`. -/
def ysLog : Nat := if C.p.leafOut then 10 else 9
/-- The first `KS` row of the digest region: `ksSplit − 2^9` with `leafOut`, else `ksSplit`. -/
def ysRow0 : Nat := if C.p.leafOut then ksSplit C.p - 2 ^ 9 else ksSplit C.p
/-- `Q_sig`'s first digest cell (`ksSplit`'s row). -/
def ysQ : Nat := ysB C + 4 * (ksSplit C.p - ysRow0 C)
/-- The trace digest. -/
def mdB : Nat := ysB C + 4 * 2 ^ ysLog C
/-- `PUB`. -/
def pbB : Nat := mdB C + 4
/-- `QLT`. -/
def qtB : Nat := pbB C + 2 ^ 10
/-- The `BITS` outputs. -/
def obB : Nat := qtB C + 2 ^ C.aQT
/-- The `K` input cells. -/
def nK : Nat := obB C + 2 ^ C.bo

/-! Q_sig's output regions (sizes as `SigRegLt`), then the position bits, fields and spares (then `s'`'s
bits `bsB`, the PoW fields `pwB` and the lane classes' spares `nsB`, below). -/
def biB : Nat := obB C
def bdB : Nat := biB C + 18
def bcB : Nat := bdB C + 256
def bxB : Nat := bcB C + 10
def beB : Nat := bxB C + 3192
def bpB : Nat := beB C + 1064
def bhB : Nat := bpB C + 256
def bclB : Nat := bhB C + 8
def blsB : Nat := bclB C + 8
def bnB : Nat := blsB C + 8
/-- The position bits (Q_link's `bb`). -/
def bbB : Nat := bnB C + C.ln + 5
/-- The position bit region's size (every opening's padded positions, `H` bits each). -/
def bbN : Nat := ((opens C.p).map fun o => padT o.L.t * o.L.height).sum
/-- The position fields (Q_link's `fl`). -/
def flB : Nat := bbB C + bbN C
/-- The spare cells (fields of the positions past `t` in an opening's last answer). -/
def spB : Nat := flB C + 2 * 2 ^ C.pa

/-- **Q_link's layout** in the node program. -/
def lay : Layout := ⟨0, pbB C, qtB C, bbB C, C.m, C.K, C.aQ, flB C, C.pa⟩

/-- **Q_sig's input cells** in the node program. -/
def sigIn : SigIn where
  flag := pbB C
  vk := pbB C + 1
  cL := pbB C + 5
  sl := pbB C + 18
  hd := 11
  sg := sgB C
  md := mdB C
  ys := ysQ C
  yc := ysQ C + 4 * 430
  yls := ysQ C + 4 * 447
  yns := ysQ C + 4 * 448
  bi := biB C
  bd := bdB C
  bc := bcB C
  bx := bxB C
  be := beB C
  bp := bpB C
  bn := bnB C
  bh := bhB C
  bcl := bclB C
  bls := blsB C
  xs := xsB C
  ln := C.ln

/-- The node's own leaf walk's `BITS` outputs (lvm2 σ_LEAF): the upper half of the `BITS` region (`idx` 18, `md` 256,
`cs` 10, step inputs 3,192, chain ends 1,064, path halves 256). -/
def lbB : Nat := obB C + 2 ^ (C.bo - 1)

/-- The leaf walk's first `KS` row: its 447 rows end at the split (`ksSplit − 447`). -/
def w2Row : Nat := ksSplit C.p - 447

/-- **The node's own leaf walk's input cells** (lvm2 σ_LEAF; `md` is set by `qsigS`): `σ_leaf` at `σ'`'s region's
word `2^10` (`C_main`: the stream block's column 17 from row `2^10`), its `KS` rows `w2Row …` (messages: those stream
rows; digests: the `ys` region's rows from `w2Row`); flag, `vk` and the unused header fields as `sigIn`'s. -/
def sigInL : SigIn :=
  { sigIn C with
    sg := sgB C + 2 ^ 10
    md := 0
    ys := ysB C + 4 * (w2Row C - ysRow0 C)
    yc := ysB C + 4 * (w2Row C - ysRow0 C) + 4 * 430
    bi := lbB C
    bd := lbB C + 18
    bc := lbB C + 274
    bx := lbB C + 284
    be := lbB C + 3476
    bp := lbB C + 4540
    xs := 17 * w2Row C }

/-- Variant C (DEV): the specialised leaf walk's first `KS` row (its padded steps, key leaf and path end at the
split). -/
def w2RowC : Nat := ksSplit C.p - (nStepRowsC + 48)

/-- **Variant C's input cells** (DEV): `sigInL`'s with the rows from `w2RowC`, the step inputs' outputs from
`lbB + 18` (padded per group), then the chain ends and path halves. -/
def sigInLC : SigIn :=
  { sigInL C with
    ys := ysB C + 4 * (w2RowC C - ysRow0 C)
    yc := ysB C + 4 * (w2RowC C - ysRow0 C) + 4 * (nStepRowsC + 31)
    bx := lbB C + 18
    be := lbB C + 18 + gBxC 3
    bp := lbB C + 18 + gBxC 3 + 1064
    xs := 17 * w2RowC C }
end Regions

/-! ## The position classes -/

/-- An opening's positions answers. -/
def nAns (o : OpenInfo) : Nat := (o.L.t + 7) / 8

/-- The rows of an opening's position classes: every padded position (Q_link's bit region holds
`padT t` positions; the padded chunks' loops read their bits too, INB), 8 per row. Rows past `nAns`
read the stream lanes after the positions answers (any word: their bits are bits). -/
def nRows (o : OpenInfo) : Nat := (padT o.L.t + 7) / 8

/-- The fields of position `i < 8` of an answer (`s = i·H`): `(lane, z, m, d)` of `lo` and of `hi`. -/
def fields (H i : Nat) : (Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Nat) :=
  let s := i * H
  let m₁ := if s / 64 = (s + H - 1) / 64 then H - 1 else 64 - s % 64
  ((s / 64, s % 64, m₁, 0), ((s + m₁) / 64, (s + m₁) % 64, H - m₁, m₁))

/-- The field outputs of lane `l`'s row: the fields of the positions with a part in the lane (`lo`
before `hi`, positions in order), tagged `(out, kind, i)`, kind `1` field `lo` of position `i`, `2` its
`hi`. -/
def laneFlds (H l : Nat) : List (BOut × Nat × Nat) :=
  (List.range 8).flatMap fun i =>
    let f := fields H i
    (if f.1.1 = l then [(.fld f.1.2.1 f.1.2.2.1 f.1.2.2.2, 1, i)] else []) ++
    (if f.2.1 = l then [(.fld f.2.2.1 f.2.2.2.1 f.2.2.2.2, 2, i)] else [])

/-- The outputs of lane `l`'s row: the bits `n ∈ [64 l, min (64 l + 64) (8 H))`, then the fields
(`laneFlds`). Each output is tagged: `(out, kind, n or i)` with kind `0` bit `n`, `1` field `lo` of
position `i`, `2` its `hi`. -/
def laneOuts (H l : Nat) : List (BOut × Nat × Nat) :=
  ((List.range 64).filter (fun z => 64 * l + z < 8 * H)).map (fun z => (.bit z, 0, 64 * l + z)) ++
    laneFlds H l

/-- The number of bit outputs of lane `l`'s row (`laneOuts`' first outputs). -/
def laneBits (H l : Nat) : Nat := min 64 (8 * H - 64 * l)

/-- The lanes an opening's position bits occupy (`8 H ≤ 192`: lanes `0..2`). -/
def nLanes (H : Nat) : Nat := (8 * H + 63) / 64

/-- An opening's spare cells: two fields per row position past `t`, the bits of the row positions past
`padT t`. -/
def spOf (o : OpenInfo) : Nat := 2 * (8 * nRows o - o.L.t) + o.L.height * (8 * nRows o - padT o.L.t)

/-- The spare cells before opening `k`. -/
def spBefore (p : Params) (k : Nat) : Nat := (((opens p).take k).map spOf).sum

/-- The cell of output `(kind, v)` of answer `x` of opening `k` (`o` its info). -/
def posCell (C : QCfg) (k : Nat) (o : OpenInfo) (x : Nat) : BOut × Nat × Nat → Nat
  | (_, 0, n) =>
    let j := 8 * x + n / o.L.height
    if j < padT o.L.t then bitBase C.p (lay C) k + o.L.height * j + n % o.L.height
    else spB C + spBefore C.p k + 2 * (8 * nRows o - o.L.t) + o.L.height * (j - padT o.L.t) + n % o.L.height
  | (_, kind, i) =>
    let j := 8 * x + i
    if j < o.L.t then flB C + (if kind = 1 then 0 else 2 ^ C.pa) + posIdx C.p k j
    else spB C + spBefore C.p k + 2 * (j - o.L.t) + (kind - 1)

/-- `⌈log₂ n⌉`. -/
def clog2 (n : Nat) : Nat := if n ≤ 1 then 0 else (n - 1).log2 + 1

/-- The bit outputs of the child's chain start `s'` (lvm2 S2: the wiring target's `⟨ω, Pad43(s')⟩`):
256 cells after the spares, bit `z` of lane `l` at `bsB + 64 l + z`. -/
def bsB (C : QCfg) : Nat := spB C + spBefore C.p (opens C.p).length

/-- **The `s'` bit class** (lvm2 S2; replaces v1's byte shifts, which served only the deleted `CH`
start claims): 4 rows, row `l` reads the stream lane `hd + 9 + l` (the child's header lane `s_l`),
outputs its 64 bits (`.bit z`). -/
def sSpec (C : QCfg) (pl : Nat → Bool × Nat) : BSpec :=
  ⟨2, 4, (List.range 64).map BOut.bit, true, fun x => (sigIn C).hd + 9 + x, fun j x => bsB C + 64 * x + j, pl,
    64, by intros; omega⟩

/-- The PoW fields (PI-GRIND): one `K` cell per opening after `s'`'s 256 bits. -/
def pwB (C : QCfg) : Nat := bsB C + 256

/-- **The PoW class** (PI-GRIND; T-Q step B): one row per opening `x` (`opens`: `C_rec`'s level, then
`C_main`'s), reading lane 2 of its PoW challenge's answer (the entry before its first positions entry) and
writing the field of its low `64 − g` bits at `pwB + x`: the circuit asserts that the lane equals it, so the
lane is below `2^(64−g)`. -/
def powSpec (C : QCfg) (pl : Nat → Bool × Nat) : BSpec :=
  ⟨clog2 (opens C.p).length, (opens C.p).length, [BOut.fld 0 (64 - C.p.grind) 0], true,
    fun x => ansLane C.p (((opens C.p).getD x default).pe - 1) + 2, fun _ x => pwB C + x, pl, 0,
    fun _ h => absurd h (Nat.not_lt_zero _)⟩

/-! ## The lane classes (lvm2 EV-DIET B)

Lane `l`'s class: the rows of every opening whose positions use lane `l` (`lnOps`, in `opens` order;
`nRows o` rows each), the outputs `lnOuts` (bits `0 … nb − 1`, `nb` the most bits any of them has in the
lane, then every field output of theirs once). Output `j` of a row of opening `k` goes to `posCell` of the
opening's output with the same word function (`laneOuts` has no two outputs with one word function), else
to the row's spare cell `sb + j − laneBits` (`posOc`): a row of `o` has `|lnOuts| − laneBits` spare cells
from `sb`, the openings' rows one after the other from `spBase l` (`posRowsAux`), the classes one after
the other from `nsB` (after the PoW fields). -/

/-- The openings whose positions use lane `l`, with their index (in `opens` order). -/
def lnOps (p : Params) (l : Nat) : List (Nat × OpenInfo) :=
  ((List.range (opens p).length).map fun k => (k, (opens p).getD k default)).filter
    fun ko => decide (l < nLanes ko.2.L.height)

/-- The number of lane classes: the most lanes an opening uses. -/
def nPosCls (C : QCfg) : Nat := ((opens C.p).map fun o => nLanes o.L.height).foldl max 0

/-- `u` appended unless present. -/
def addNew (a : List BOut) (u : BOut) : List BOut := if u ∈ a then a else a ++ [u]

/-- The bit outputs of lane `l`'s class: the most bits any of its openings has in the lane. -/
def lnBits (p : Params) (l : Nat) : Nat := ((lnOps p l).map fun ko => laneBits ko.2.L.height l).foldl max 0

/-- **Lane `l`'s class outputs**: `bit 0 … bit (lnBits − 1)`, then the field outputs of its openings,
each once, in order of first appearance. -/
def lnOuts (p : Params) (l : Nat) : List BOut :=
  (List.range (lnBits p l)).map BOut.bit ++
    (lnOps p l).foldl (fun a ko => (laneFlds ko.2.L.height l).foldl (fun a e => addNew a e.1) a) []

/-- The rows of a lane class from spare cell `b` on (`u` the class's outputs): per opening `(k, o)` of
`ops`, its rows `(k, o, x, sb)`, `x < nRows o`, `sb` the row's first spare cell (`u − laneBits` per row). -/
def posRowsAux (u l : Nat) : Nat → List (Nat × OpenInfo) → List (Nat × OpenInfo × Nat × Nat)
  | _, [] => []
  | b, (k, o) :: r =>
    (List.range (nRows o)).map (fun x => (k, o, x, b + x * (u - laneBits o.L.height l))) ++
      posRowsAux u l (b + nRows o * (u - laneBits o.L.height l)) r

/-- The spare cells of a lane class's rows (`posRowsAux`). -/
def spTot (u l : Nat) (ops : List (Nat × OpenInfo)) : Nat :=
  (ops.map fun ko => nRows ko.2 * (u - laneBits ko.2.L.height l)).sum

/-- The lane classes' spare cells: after the PoW fields. -/
def nsB (C : QCfg) : Nat := pwB C + (opens C.p).length

/-- Where lane class `l`'s spare cells start. -/
def spBase (C : QCfg) : Nat → Nat
  | 0 => nsB C
  | l + 1 => spBase C l + spTot (lnOuts C.p l).length l (lnOps C.p l)

/-- **Lane class `l`'s rows** `(k, o, x, sb)`. -/
def posRows (C : QCfg) (l : Nat) : List (Nat × OpenInfo × Nat × Nat) :=
  posRowsAux (lnOuts C.p l).length l (spBase C l) (lnOps C.p l)

/-- **Output `j`'s cell at a class row** `r = (k, o, x, sb)` of lane `l` (`U` the class's outputs): the
`posCell` of the opening's output with `U[j]`'s word function, else the spare cell `sb + j − laneBits`. -/
def posOc (C : QCfg) (l : Nat) (U : List BOut) (r : Nat × OpenInfo × Nat × Nat) (j : Nat) : Nat :=
  match (laneOuts r.2.1.L.height l).find? (fun e => e.1 == U.getD j (.bit 0)) with
  | some e => posCell C r.1 r.2.1 r.2.2.1 e
  | none => r.2.2.2 + (j - laneBits r.2.1.L.height l)

theorem filter_range_lt : ∀ (n m : Nat),
    (List.range n).filter (fun z => decide (z < m)) = List.range (min n m)
  | 0, m => by simp
  | n + 1, m => by
    rw [List.range_succ, List.filter_append, filter_range_lt n m]
    by_cases h : n < m
    · rw [show min (n + 1) m = min n m + 1 by (clear * - n m h; omega), List.range_succ, show min n m = n by (clear * - n m h; omega)]
      simp [h]
    · rw [show min (n + 1) m = min n m by (clear * - n m h; omega)]; simp [h]

/-- The bit outputs of lane `l`'s row: `bit 0 … bit (laneBits − 1)`. -/
theorem laneOuts_bits (H l : Nat) :
    ((List.range 64).filter (fun z => decide (64 * l + z < 8 * H))).map
      (fun z => ((BOut.bit z, 0, 64 * l + z) : BOut × Nat × Nat)) =
      (List.range (laneBits H l)).map (fun z => ((BOut.bit z, 0, 64 * l + z) : BOut × Nat × Nat)) := by
  have hf : (List.range 64).filter (fun z => decide (64 * l + z < 8 * H)) = List.range (min 64 (8 * H - 64 * l)) := by
    rw [← filter_range_lt]
    congr 1; funext y; exact decide_eq_decide.mpr (by (clear * - l y H; omega))
  rw [hf]; rfl

theorem mem_posRowsAux (u l : Nat) :
    ∀ (b : Nat) (ops : List (Nat × OpenInfo)) {r : Nat × OpenInfo × Nat × Nat}, r ∈ posRowsAux u l b ops →
      (r.1, r.2.1) ∈ ops ∧ r.2.2.1 < nRows r.2.1 ∧ b ≤ r.2.2.2 ∧
        r.2.2.2 + (u - laneBits r.2.1.L.height l) ≤ b + spTot u l ops
  | b, [], r, h => by cases h
  | b, (k, o) :: ops, r, h => by
    simp only [posRowsAux, List.mem_append, List.mem_map, List.mem_range] at h
    simp only [spTot, List.map_cons, List.sum_cons] at *
    rcases h with ⟨x, hx, rfl⟩ | h
    · dsimp only
      refine ⟨List.mem_cons_self .., hx, by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - b x u o l; omega)), ?_⟩
      have : x * (u - laneBits o.L.height l) + (u - laneBits o.L.height l) ≤
          nRows o * (u - laneBits o.L.height l) := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hx
      (clear * - this; omega)
    · obtain ⟨h1, h2, h3, h4⟩ := mem_posRowsAux u l _ ops h
      exact ⟨List.mem_cons_of_mem _ h1, h2, by (clear * - h3; omega), by unfold spTot at h4; (clear * - h4; omega)⟩

/-- **Shared bit addresses** (lvm2 EVD2): every opening of lane `l`'s class has a padded position count
`≡ 0 (mod 8)`, so each row's bit outputs below its opening's `laneBits` sit at consecutive cells
(`posOc_bit`); the first `lnMin` of them (the fewest bits an opening has in the lane) share one address
column. -/
def lnShB (p : Params) (l : Nat) : Bool := (lnOps p l).all fun ko => padT ko.2.L.t % 8 == 0

/-- The fewest bits an opening of lane `l`'s class has in the lane (`64` if none). -/
def lnMin (p : Params) (l : Nat) : Nat := ((lnOps p l).map fun ko => laneBits ko.2.L.height l).foldl min 64

/-- The number of lane `l`'s outputs whose addresses are shared. -/
def lnSh (p : Params) (l : Nat) : Nat := if lnShB p l then min (lnMin p l) (lnBits p l) else 0

theorem foldl_min_le_init : ∀ (L : List Nat) (a : Nat), L.foldl min a ≤ a
  | [], _ => le_refl _
  | b :: L, a => le_trans (foldl_min_le_init L (min a b)) (min_le_left a b)

theorem foldl_min_le : ∀ {L : List Nat} {x : Nat} (a : Nat), x ∈ L → L.foldl min a ≤ x
  | b :: L, x, a, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact le_trans (foldl_min_le_init L _) (min_le_right a x)
    · exact foldl_min_le (L := L) (min a b) h

theorem find?_bit {H l j : Nat} (hj : j < laneBits H l) :
    (laneOuts H l).find? (fun e => e.1 == BOut.bit j) = some (.bit j, 0, 64 * l + j) := by
  have hm : ((BOut.bit j, 0, 64 * l + j) : BOut × Nat × Nat) ∈ laneOuts H l := by
    unfold laneOuts; rw [laneOuts_bits]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
  cases hf : (laneOuts H l).find? (fun e => e.1 == BOut.bit j) with
  | none => exact absurd (List.find?_eq_none.mp hf _ hm) (by simp)
  | some e =>
    have he := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [beq_iff_eq] at hp
    unfold laneOuts at he; rw [laneOuts_bits, List.mem_append] at he
    rcases he with he | he
    · obtain ⟨z, -, rfl⟩ := List.mem_map.mp he
      simp only [BOut.bit.injEq] at hp; subst hp; rfl
    · exfalso
      obtain ⟨i, -, he⟩ := List.mem_flatMap.mp he
      rw [List.mem_append] at he
      rcases he with he | he <;> split at he <;> simp only [List.mem_singleton, List.not_mem_nil] at he <;>
        (subst he; simp at hp)

/-- A class row's bit output `j` (its opening has the bit, `padT ≡ 0 (mod 8)`) is at `bitBase + 8 H x + 64 l + j`. -/
theorem posOc_bit (C : QCfg) (l : Nat) {r : Nat × OpenInfo × Nat × Nat} (hx : r.2.2.1 < nRows r.2.1)
    (hpad : padT r.2.1.L.t % 8 = 0) {j : Nat} (hj : j < laneBits r.2.1.L.height l)
    (hU : (lnOuts C.p l).getD j (.bit 0) = .bit j) :
    posOc C l (lnOuts C.p l) r j = bitBase C.p (lay C) r.1 + r.2.1.L.height * (8 * r.2.2.1) + 64 * l + j := by
  unfold posOc
  rw [hU, find?_bit hj]
  have hn : 64 * l + j < 8 * r.2.1.L.height := by unfold laneBits at hj; (clear * - hj; omega)
  have hH : 0 < r.2.1.L.height := by (clear * - hn; omega)
  have hq : (64 * l + j) / r.2.1.L.height < 8 := (Nat.div_lt_iff_lt_mul hH).mpr (by (clear * - hn; omega))
  have hr := Nat.div_add_mod (64 * l + j) r.2.1.L.height
  unfold nRows at hx
  simp only [posCell]
  rw [if_pos (by (clear * - hx hpad hq; omega)), Nat.mul_add]
  (clear * - hr; omega)

theorem lnOuts_bit {p : Params} {l j : Nat} (hj : j < lnBits p l) : (lnOuts p l).getD j (.bit 0) = .bit j := by
  unfold lnOuts
  rw [List.getD_append _ _ _ _ (by simpa using hj)]
  simp [hj]

attribute [local irreducible] Lvm.schedule in
/-- **The shared outputs' cells are consecutive** at every row of lane `l`'s class. -/
theorem posOc_sh (C : QCfg) (l : Nat) : ∀ j < lnSh C.p l, ∀ y < (posRows C l).length,
    posOc C l (lnOuts C.p l) ((posRows C l).getD y default) j =
      posOc C l (lnOuts C.p l) ((posRows C l).getD y default) 0 + j := by
  intro j hj y hy
  unfold lnSh at hj
  split at hj
  · rename_i hB
    have hr : (posRows C l).getD y default ∈ posRows C l := by
      rw [List.getD_eq_getElem _ _ hy]; exact List.getElem_mem hy
    obtain ⟨hko, hx, -, -⟩ := mem_posRowsAux _ l _ _ (show _ ∈ posRowsAux _ l _ _ from hr)
    have h := List.all_eq_true.mp hB _ hko
    simp only [beq_iff_eq] at h
    have hm : lnMin C.p l ≤ laneBits ((posRows C l).getD y default).2.1.L.height l :=
      foldl_min_le 64 (List.mem_map.mpr ⟨_, hko, rfl⟩)
    rw [posOc_bit C l hx h (by (clear * - hj hm; omega)) (lnOuts_bit (by (clear * - hj; omega))), posOc_bit C l hx h (by (clear * - hj hm; omega)) (lnOuts_bit (by (clear * - hj; omega)))]
    (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)
  · (clear * - hj; omega)

/-- **Lane class `l`**: row `y` is the class row `r = posRows[y]`, reading the opening's answer lane
`ansLane (pe + x) + l`, writing `lnOuts` to `posOc`; placed by `bpl l`. -/
def posSpec (C : QCfg) (bpl : Nat → Nat → Bool × Nat) (l : Nat) : BSpec :=
  let U := lnOuts C.p l
  let R := posRows C l
  ⟨clog2 R.length, R.length, U, true, fun y => ansLane C.p ((R.getD y default).2.1.pe + (R.getD y default).2.2.1) + l,
    fun j y => posOc C l U (R.getD y default) j, bpl l, lnSh C.p l, posOc_sh C l⟩

/-- **The position classes**: one per lane `l < nPosCls` (`posSpec`). -/
def posSpecs (C : QCfg) (bpl : Nat → Nat → Bool × Nat) : List BSpec :=
  (List.range (nPosCls C)).map (posSpec C bpl)

section
variable (C : QCfg) (bpl : Nat → Nat → Bool × Nat) (l : Nat)
attribute [local irreducible] Lvm.schedule in
theorem posSpec_τ : (posSpec C bpl l).τ = clog2 (posRows C l).length := rfl
attribute [local irreducible] Lvm.schedule in
theorem posSpec_n : (posSpec C bpl l).n = (posRows C l).length := rfl
theorem posSpec_outs : (posSpec C bpl l).outs = lnOuts C.p l := rfl
theorem posSpec_rd : (posSpec C bpl l).rd = true := rfl
theorem posSpec_wc (y : Nat) : (posSpec C bpl l).wc y =
    ansLane C.p (((posRows C l).getD y default).2.1.pe + ((posRows C l).getD y default).2.2.1) + l := rfl
theorem posSpec_oc (j y : Nat) : (posSpec C bpl l).oc j y = posOc C l (lnOuts C.p l) ((posRows C l).getD y default) j := by
  dsimp only [posSpec]
theorem posSpec_pl : (posSpec C bpl l).pl = bpl l := rfl
end

/-- The end of the lane classes' spare cells. -/
def spEnd (C : QCfg) : Nat := spBase C (nPosCls C)

end Lvm.QAsm
