-- Modified by the submitting authors to add the offset case for the revised domain layout.
-- lvm6 C4 (CERT-plan §1 link 9, §2 C4): the extractor specification split at the contract's `Computes` domain,
-- as season 1 (`LvmXTop.EX`: `EdX` on `InDomE`, `EoutX` outside) and A0 (`Lvm6WOnly.EW`) do. On the domain an `S`
-- proof gets the program's denotation (`EX6`'s branch); outside it, the search of `LvmXSearch` under the key in
-- the proof's header. `open6XD`: `open6XC`'s conclusions in `Open6D`'s form, without `hlog`.
import Lvm6CertOpen
import Lvm6XIndOk18
import Lvm6VHdr
import LvmXSearch
import Lvm6AsmProg
import LvmFSGen
import Lvm6FormatP17B

-- Folded in from the former module `Lvm6Fmt` (upstream 87c9dacb), to stay within the entry's 1,024 Lean files:
-- The message format (`Fmt`) of a scheme whose programs follow operation lists, and the deployed lists' check
-- (kernel).

/-!
# Message formats from operation lists

`Fmt K` (`LvmPotential`) bounds where node messages put their caps. A program that follows an operation list
(`Follows`) reads, from a node to its next draw, a fixed sequence of reads and caps: the message has a fixed
length and its caps sit at fixed offsets.

* **`segOf g d cO os ws`**: the segment of `os` up to its first draw, with the remaining read widths `ws` (a read
  takes `g (ws.headD d)` bytes, a cap `32·2^(cO ht w)`): its byte length and its caps `(offset, lv, ht)`; `none`
  when no draw ends it.
* **`segOk`**: caps below their trees, every digest at an offset of `offs` at the segment's length, 32 bytes only
  when allowed. **`fmtOk`**: the list opens with a read or a cap (`startOk`), and the first segment and those after
  the draws are allowed.
* `segOf_sound` (a node's message to its next draw is its segment), `walk_after` (a history leaves the program
  following the rest of the list, at a segment start after a draw); **`fmtOfOps`**: the format of a scheme whose
  statements follow checked lists.
* **`capsOK_ofOps`**: the cap part alone, for any scheme (the MCHG certificate's `capsOK`).
* **`offsF`** (`N = capNF = 32`) and the kernel checks `fmt_P17`, `fmt_P17L`, `fmt_P17B` of the deployed lists.
-/

set_option autoImplicit false

namespace Lvm6

open RecursionFast Lvm Lvm.FS LeanVM.Parameters LeanVM.Protocol.Compile

/-! ## The checker -/

/-- The segment of `os` up to its first draw, read with the widths `ws`: its length and caps `(offset, lv, ht)`. -/
def segOf (g : ℕ → ℕ) (d : ℕ) (cO : ℕ → ℕ → ℕ) : List Op → List ℕ → Option (ℕ × List (ℕ × ℕ × ℕ))
  | [], _ => none
  | .smp :: _, _ => some (0, [])
  | .rd :: os, ws => (segOf g d cO os ws.tail).map fun r =>
      (g (ws.headD d) + r.1, r.2.map fun c => (g (ws.headD d) + c.1, c.2))
  | .cap ht w :: os, ws => (segOf g d cO os ws).map fun r =>
      (32 * 2 ^ cO ht w + r.1, (0, cO ht w, ht) :: r.2.map fun c => (32 * 2 ^ cO ht w + c.1, c.2))
  | .opn _ :: os, ws => segOf g d cO os ws

/-- `segOf` with the offset and the caps accumulated (the kernel's form): `segAcc_eq`. -/
def segAcc (g : ℕ → ℕ) (d : ℕ) (cO : ℕ → ℕ → ℕ) :
    ℕ → List (ℕ × ℕ × ℕ) → List Op → List ℕ → Option (ℕ × List (ℕ × ℕ × ℕ))
  | _, _, [], _ => none
  | b, cs, .smp :: _, _ => some (b, cs)
  | b, cs, .rd :: os, [] => segAcc g d cO (b + g d) cs os []
  | b, cs, .rd :: os, w :: ws => segAcc g d cO (b + g w) cs os ws
  | b, cs, .cap ht w :: os, ws => segAcc g d cO (b + 32 * 2 ^ cO ht w) ((b, cO ht w, ht) :: cs) os ws
  | b, cs, .opn _ :: os, ws => segAcc g d cO b cs os ws

/-- An allowed segment: caps below their trees, digests at the offsets `offs` of its length, 32 bytes if `a32`. -/
def segOk (offs : ℕ → List ℕ) (a32 : Bool) : Option (ℕ × List (ℕ × ℕ × ℕ)) → Bool
  | none => true
  | some (n, cs) => (a32 || n != 32) && cs.all fun c =>
      decide (c.2.1 < c.2.2) && (List.range (2 ^ c.2.1)).all fun i => (offs n).contains (c.1 + 32 * i)

/-- The segments after the draws of `os` are allowed. -/
def walkF (g : ℕ → ℕ) (d : ℕ) (cO : ℕ → ℕ → ℕ) (offs : ℕ → List ℕ) (a32 : Bool) : List Op → List ℕ → Bool
  | [], _ => true
  | .smp :: os, ws => segOk offs a32 (segAcc g d cO 0 [] os ws) && walkF g d cO offs a32 os ws
  | .rd :: os, [] => walkF g d cO offs a32 os []
  | .rd :: os, _ :: ws => walkF g d cO offs a32 os ws
  | .cap _ _ :: os, ws => walkF g d cO offs a32 os ws
  | .opn _ :: os, ws => walkF g d cO offs a32 os ws

/-- The list opens with a read or a cap. -/
def startOk : List Op → Bool
  | .rd :: _ => true
  | .cap _ _ :: _ => true
  | _ => false

/-- **`os` opens with a read or a cap and every node segment of it is allowed**: the first one and those after
the draws. -/
def fmtOk (g : ℕ → ℕ) (d : ℕ) (cO : ℕ → ℕ → ℕ) (offs : ℕ → List ℕ) (a32 : Bool) (os : List Op)
    (ws : List ℕ) : Bool :=
  startOk os && segOk offs a32 (segAcc g d cO 0 [] os ws) && walkF g d cO offs a32 os ws

/-! ## Soundness -/

theorem segAcc_eq {g : ℕ → ℕ} {d : ℕ} {cO : ℕ → ℕ → ℕ} :
    ∀ (os : List Op) (b : ℕ) (cs : List (ℕ × ℕ × ℕ)) (ws : List ℕ), segAcc g d cO b cs os ws =
      (segOf g d cO os ws).map fun r => (b + r.1, (r.2.map fun c => (b + c.1, c.2)).reverse ++ cs)
  | [], _, _, _ => rfl
  | .smp :: _, _, _, _ => by simp [segAcc, segOf]
  | .rd :: os, b, cs, [] => by
    simp only [segAcc, segOf, segAcc_eq os, Option.map_map, List.headD_nil, List.tail_nil]
    congr 1; funext r; simp [Function.comp_def, Nat.add_assoc]
  | .rd :: os, b, cs, w :: ws => by
    simp only [segAcc, segOf, segAcc_eq os, Option.map_map, List.headD_cons, List.tail_cons]
    congr 1; funext r; simp [Function.comp_def, Nat.add_assoc]
  | .cap ht w :: os, b, cs, ws => by
    simp only [segAcc, segOf, segAcc_eq os, Option.map_map]
    congr 1; funext r; simp [Function.comp_def, Nat.add_assoc]
  | .opn _ :: os, b, cs, ws => by simp only [segAcc, segOf, segAcc_eq os]

theorem startOk_head {os : List Op} (h : startOk os = true) :
    os.head? ≠ some .smp ∧ ∀ i, os.head? ≠ some (.opn i) := by
  cases os with
  | nil => simp [startOk] at h
  | cons o os => cases o <;> simp [startOk] at h ⊢

theorem walkF_rd {g : ℕ → ℕ} {d : ℕ} {cO : ℕ → ℕ → ℕ} {offs : ℕ → List ℕ} {a32 : Bool} (os : List Op)
    (ws : List ℕ) : walkF g d cO offs a32 (.rd :: os) ws = walkF g d cO offs a32 os ws.tail := by
  cases ws <;> rfl

section Sound

variable {g : ℕ → ℕ} {d : ℕ} {offs : ℕ → List ℕ} {a32 : Bool}

theorem headD_drop (l : List ℕ) (d r : ℕ) : (l.drop r).headD d = l.getD r d := by
  induction r generalizing l with
  | zero => cases l <;> rfl
  | succ r => cases l <;> simp

/-- **A node's message to its next draw is its segment**: from a program following `os` after `nReads h` reads, a run
of the scheme `S'` (widths `g (ws₀.getD n d)`) to a draw that uses the message up reads `segOf`'s length, and every
cap it appends has a shape of `segOf`'s, with its digests at the cap's offset. -/
theorem segOf_sound (S' : Scheme) (ws₀ : List ℕ) (hrw : ∀ n, S'.rw n = g (ws₀.getD n d))
    {W : CapI → LeanVM.Protocol.Compile.Word} {k : E → VerifierProgram Bool} {hs hb : List Ev}
    {caps : List CapI} {y : PS × Bytes} (hst : S'.Steps W y (⟨.sample k, hs, hb, caps⟩, [])) :
    ∀ {os : List Op}, Follows y.1.p os → ∃ n cs, segOf g d S'.capOf os (ws₀.drop (nReads y.1.h)) = some (n, cs) ∧
      y.2.length = n ∧ ∀ ci ∈ caps.drop y.1.caps.length, ∃ c ∈ cs, ci.lv = c.2.1 ∧ ci.ht = c.2.2 ∧
        ∀ v ∈ ci.cap, ∃ i < 2 ^ c.2.1, v = dg (y.2.drop (c.1 + 32 * i)) := by
  induction hst using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro os hF
    obtain ⟨h1, -⟩ := hF
    cases os with
    | nil => simp at h1
    | cons o os =>
      simp only [List.head?_cons, Option.some.injEq] at h1
      subst h1
      exact ⟨0, [], rfl, rfl, by simp⟩
  | head hstep hrest ih =>
    intro os hF
    cases hstep with
    | @read k' h hb' caps' msg hl =>
      dsimp only at hF ih ⊢
      obtain ⟨h1, h2⟩ := hF
      cases os with
      | nil => simp at h1
      | cons o os =>
        simp only [List.head?_cons, Option.some.injEq] at h1
        subst h1
        simp only [List.tail_cons] at h2
        obtain ⟨n, cs, hseg, hlen, hcs⟩ := ih (h2 _)
        rw [nReads_read, ← List.tail_drop] at hseg
        have hw : S'.rw (nReads h) = g ((ws₀.drop (nReads h)).headD d) := by rw [headD_drop, hrw]
        refine ⟨S'.rw (nReads h) + n, cs.map fun c => (S'.rw (nReads h) + c.1, c.2), ?_, ?_, ?_⟩
        · rw [segOf, hseg, Option.map_some, hw]
        · rw [List.length_drop] at hlen; omega
        · intro ci hci
          obtain ⟨c, hc, hlv, hht, hv⟩ := hcs ci hci
          refine ⟨_, List.mem_map.2 ⟨c, hc, rfl⟩, hlv, hht, fun v hv' => ?_⟩
          obtain ⟨i, hi, rfl⟩ := hv v hv'
          refine ⟨i, hi, ?_⟩
          rw [List.drop_drop]; dsimp only; rw [Nat.add_assoc]
    | @commit ht w k' h hb' caps' msg hl =>
      dsimp only at hF ih ⊢
      obtain ⟨h1, h2⟩ := hF
      cases os with
      | nil => simp at h1
      | cons o os =>
        simp only [List.head?_cons, Option.some.injEq] at h1
        subst h1
        simp only [List.tail_cons] at h2
        obtain ⟨n, cs, hseg, hlen, hcs⟩ := ih h2
        rw [nReads_commit] at hseg
        have hcb : S'.capBytes ht w = 32 * 2 ^ S'.capOf ht w := rfl
        refine ⟨S'.capBytes ht w + n, (0, S'.capOf ht w, ht) ::
          cs.map fun c => (S'.capBytes ht w + c.1, c.2), ?_, ?_, ?_⟩
        · rw [segOf, hseg, Option.map_some, hcb]
        · rw [List.length_drop] at hlen; omega
        · obtain ⟨new, hnew⟩ := S'.steps_caps hrest
          dsimp only at hnew
          have e1 : caps.drop caps'.length = S'.capI ht w msg :: new := by
            rw [hnew, List.append_assoc, List.drop_left]; rfl
          have e2 : caps.drop (caps' ++ [S'.capI ht w msg]).length = new := by
            rw [List.length_append, List.length_singleton, ← List.drop_drop, e1]; rfl
          rw [e2] at hcs
          intro ci hci
          rw [e1] at hci
          rcases List.mem_cons.1 hci with rfl | hci
          · refine ⟨_, List.mem_cons_self .., rfl, rfl, fun v hv => ?_⟩
            simp only [Scheme.capI, digestsOf, List.mem_map, List.mem_range] at hv
            obtain ⟨i, hi, rfl⟩ := hv
            refine ⟨i, hi, ?_⟩
            rw [Scheme.dg_take_drop _ _ _ (by rw [hcb]; (clear * - hi; omega)), Nat.zero_add]
          · obtain ⟨c, hc, hlv, hht, hv⟩ := hcs ci hci
            refine ⟨_, List.mem_cons_of_mem _ (List.mem_map.2 ⟨c, hc, rfl⟩), hlv, hht, fun v hv' => ?_⟩
            obtain ⟨i, hi, rfl⟩ := hv v hv'
            refine ⟨i, hi, ?_⟩
            rw [List.drop_drop]; dsimp only; rw [Nat.add_assoc]
    | @«open» i ps k' h hb' caps' msg rows hr =>
      dsimp only at hF ih ⊢
      obtain ⟨h1, h2⟩ := hF
      cases os with
      | nil => simp at h1
      | cons o os =>
        simp only [List.head?_cons, Option.some.injEq] at h1
        subst h1
        simp only [List.tail_cons] at h2
        obtain ⟨n, cs, hseg, hlen, hcs⟩ := ih (h2 _)
        rw [nReads_query] at hseg
        exact ⟨n, cs, hseg, hlen, hcs⟩

/-- **A history leaves the program following the rest of the list**: after `h`, the program follows `os` past
`h.length` operations with the widths past `nReads h`, and after a draw its segment is allowed. -/
theorem walk_after {cO : ℕ → ℕ → ℕ} {P : VerifierProgram Bool} {os : List Op} {ws : List ℕ}
    (hF : Follows P os) (hw : walkF g d cO offs a32 os ws = true) {h : List Ev} :
    ∀ {p : VerifierProgram Bool}, P.after h = some p →
      Follows p (os.drop h.length) ∧ walkF g d cO offs a32 (os.drop h.length) (ws.drop (nReads h)) = true ∧
      ∀ h' c, h = h' ++ [.sample c] →
        segOk offs a32 (segAcc g d cO 0 [] (os.drop h.length) (ws.drop (nReads h))) = true := by
  induction h using List.reverseRecOn with
  | nil =>
    intro p hp
    rw [Scheme.after_nil, Option.some.injEq] at hp
    subst hp
    exact ⟨hF, by simpa using hw, fun h' c he => by simp at he⟩
  | append_singleton h e ih =>
    intro p' hp'
    rw [Scheme.after_append] at hp'
    obtain ⟨p, hp, he⟩ := Option.bind_eq_some_iff.mp hp'
    obtain ⟨hF', hw', -⟩ := ih hp
    have hO : os.drop (h ++ [e]).length = (os.drop h.length).tail := by
      rw [List.length_append, List.length_singleton, List.tail_drop]
    rw [hO]
    generalize os.drop h.length = O at hF' hw'
    have hlast : ∀ h' c, h ++ [e] = h' ++ [.sample c] → e = .sample c := fun h' c he' => by
      have := (List.append_inj' he' rfl).2
      simpa using this
    cases p with
    | ret b => cases e <;> simp [VerifierProgram.after] at he
    | fail => cases e <;> simp [VerifierProgram.after] at he
    | grind b k => exact hF'.elim
    | read k =>
      cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at he
      rename_i x
      have he' : k x = p' := by simpa [VerifierProgram.after] using he
      subst he'
      obtain ⟨h1, h2⟩ := hF'
      cases O with
      | nil => simp at h1
      | cons o O =>
        simp only [List.head?_cons, Option.some.injEq] at h1
        subst h1
        refine ⟨h2 x, ?_, fun h' c he' => by cases hlast h' c he'⟩
        simpa [walkF_rd, nReads_read, List.tail_drop] using hw'
    | sample k =>
      cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at he
      rename_i x
      have he' : k x = p' := by simpa [VerifierProgram.after] using he
      subst he'
      obtain ⟨h1, h2⟩ := hF'
      cases O with
      | nil => simp at h1
      | cons o O =>
        simp only [List.head?_cons, Option.some.injEq] at h1
        subst h1
        simp only [walkF, Bool.and_eq_true] at hw'
        exact ⟨h2 x, by simpa using hw'.2, fun _ _ _ => by simpa using hw'.1⟩
    | commit ht w k =>
      cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at he
      rename_i ht' w' word
      split_ifs at he with hc
      obtain ⟨rfl, rfl⟩ := hc
      have he' : k = p' := by simpa [VerifierProgram.after] using he
      subst he'
      obtain ⟨h1, h2⟩ := hF'
      cases O with
      | nil => simp at h1
      | cons o O =>
        simp only [List.head?_cons, Option.some.injEq] at h1
        subst h1
        refine ⟨h2, ?_, fun h' c he' => by cases hlast h' c he'⟩
        simpa [walkF, nReads_commit] using hw'
    | query i ps k =>
      cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at he
      rename_i rows
      have he' : k rows = p' := by simpa [VerifierProgram.after] using he
      subst he'
      obtain ⟨h1, h2⟩ := hF'
      cases O with
      | nil => simp at h1
      | cons o O =>
        simp only [List.head?_cons, Option.some.injEq] at h1
        subst h1
        refine ⟨h2 rows, ?_, fun h' c he' => by cases hlast h' c he'⟩
        simpa [walkF, nReads_query] using hw'

end Sound

/-- **The caps of checked operation lists**: when every statement's program follows `os x` and the list's node
segments, read at the statement's widths, are allowed under `offs`, the scheme's node messages append caps below
their height with their digests at `offs` of the message's length. -/
theorem capsOK_ofOps {S : Scheme} (offs : ℕ → List ℕ) (g : S.Stmt → ℕ → ℕ) (d : ℕ)
    (os : S.Stmt → List Op) (ws : S.Stmt → List ℕ) (a32 : S.Stmt → Bool)
    (hF : ∀ x, Follows (S.P x) (os x)) (hrw : ∀ x n, (S.atS x).rw n = g x ((ws x).getD n d))
    (hok : ∀ x, fmtOk (g x) d S.capOf offs (a32 x) (os x) (ws x) = true) : S.CapsOK offs := by
  intro x st W m k hs hb caps ha hn hst ci hci
  have hx := hok x
  simp only [fmtOk, Bool.and_eq_true] at hx
  obtain ⟨hF', -, hs'⟩ := walk_after (hF x) hx.2 ha
  have hseg : segOk offs (a32 x)
      (segAcc (g x) d S.capOf 0 [] ((os x).drop st.h.length) ((ws x).drop (nReads st.h))) = true := by
    rcases hn with h0 | ⟨h', c, he⟩
    · rw [h0]; simpa using hx.1.2
    · exact hs' h' c he
  obtain ⟨n, cs, hsome, hlen, hcs⟩ := segOf_sound (S.atS x) (ws x) (hrw x) hst hF'
  have hsome' : segOf (g x) d S.capOf ((os x).drop st.h.length) ((ws x).drop (nReads st.h)) =
    some (n, cs) := hsome
  rw [segAcc_eq, hsome', Option.map_some] at hseg
  simp only [segOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range,
    List.contains_iff_mem, List.append_nil, List.mem_reverse, List.mem_map, Nat.zero_add,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hseg
  obtain ⟨c, hcm, hlv, hht, hv⟩ := hcs ci hci
  refine ⟨by rw [hlv, hht]; exact (hseg.2 c hcm).1, fun v hv' => ?_⟩
  obtain ⟨i, hi, rfl⟩ := hv v hv'
  exact ⟨_, hlen ▸ (hseg.2 c hcm).2 i hi, rfl⟩

/-- **The message format from checked operation lists**: every statement's program follows `os x`, which opens with
a read or a cap and whose node segments read at the statement's widths `g x ((ws x).getD n d)` are allowed; 32-byte
segments only on statements (`a32`) the certificate never charges. -/
def fmtOfOps {S : Scheme} {R : Digest → Wit → Prop} (K : KCert S R) (offs : ℕ → List ℕ) (N : ℕ)
    (offs_le : ∀ n, (offs n).length ≤ N) (N_le : N ≤ 205) (g : S.Stmt → ℕ → ℕ) (d : ℕ)
    (os : S.Stmt → List Op) (ws : S.Stmt → List ℕ) (a32 : S.Stmt → Bool)
    (hF : ∀ x, Follows (S.P x) (os x)) (hrw : ∀ x n, (S.atS x).rw n = g x ((ws x).getD n d))
    (hok : ∀ x, fmtOk (g x) d S.capOf offs (a32 x) (os x) (ws x) = true)
    (h32 : ∀ x, a32 x = true → (∀ h, ¬ (K.cert x).D h) ∧ ∀ h, ¬ K.B x h) : Scheme.Fmt K :=
  have seg : ∀ {x : S.Stmt} {st : PS} {W : CapI → LeanVM.Protocol.Compile.Word} {m : Bytes}
      {k : E → VerifierProgram Bool} {hs hb : List Ev} {caps : List CapI}, (S.P x).after st.h = some st.p →
      Scheme.NodeHist st.h → (S.atS x).Steps W (st, m) (⟨.sample k, hs, hb, caps⟩, []) →
      ∃ (n : ℕ) (cs : List (ℕ × ℕ × ℕ)), m.length = n ∧ (a32 x || n != 32) = true ∧
        (∀ c ∈ cs, c.2.1 < c.2.2 ∧ ∀ i < 2 ^ c.2.1, c.1 + 32 * i ∈ offs n) ∧
        ∀ ci ∈ caps.drop st.caps.length, ∃ c ∈ cs, ci.lv = c.2.1 ∧ ci.ht = c.2.2 ∧
          ∀ v ∈ ci.cap, ∃ i < 2 ^ c.2.1, v = dg (m.drop (c.1 + 32 * i)) := by
    intro x st W m k hs hb caps ha hn hst
    have hx := hok x
    simp only [fmtOk, Bool.and_eq_true] at hx
    obtain ⟨hF', -, hs'⟩ := walk_after (hF x) hx.2 ha
    have hseg : segOk offs (a32 x)
        (segAcc (g x) d S.capOf 0 [] ((os x).drop st.h.length) ((ws x).drop (nReads st.h))) = true := by
      rcases hn with h0 | ⟨h', c, he⟩
      · rw [h0]; simpa using hx.1.2
      · exact hs' h' c he
    obtain ⟨n, cs, hsome, hlen, hcs⟩ := segOf_sound (S.atS x) (ws x) (hrw x) hst hF'
    have hsome' : segOf (g x) d S.capOf ((os x).drop st.h.length) ((ws x).drop (nReads st.h)) =
      some (n, cs) := hsome
    rw [segAcc_eq, hsome', Option.map_some] at hseg
    simp only [segOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range,
      List.contains_iff_mem, List.append_nil, List.mem_reverse, List.mem_map, Nat.zero_add,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hseg
    exact ⟨n, cs, hlen, hseg.1, fun c hc => ⟨(hseg.2 c hc).1, fun i hi => (hseg.2 c hc).2 i hi⟩, hcs⟩
  { offs := offs
    N := N
    offs_le := offs_le
    N_le := N_le
    capsOK := by
      intro x st W m k hs hb caps ha hn hst ci hci
      obtain ⟨n, cs, hlen, -, hc, hcs⟩ := seg ha hn hst
      obtain ⟨c, hcm, hlv, hht, hv⟩ := hcs ci hci
      refine ⟨by rw [hlv, hht]; exact (hc c hcm).1, fun v hv' => ?_⟩
      obtain ⟨i, hi, rfl⟩ := hv v hv'
      exact ⟨_, hlen ▸ (hc c hcm).2 i hi, rfl⟩
    start := by
      rintro x (⟨k, hk⟩ | ⟨i, ps, k, hk⟩) <;> have h := hF x <;> rw [hk] at h
      all_goals
        have hs := hok x
        simp only [fmtOk, Bool.and_eq_true] at hs
      · exact (startOk_head hs.1.1).1 h.1
      · exact (startOk_head hs.1.1).2 i h.1
    short := by
      intro x st W m k hs hb caps ha hn hst h32'
      obtain ⟨n, cs, hlen, ha32, -, -⟩ := seg ha hn hst
      refine h32 x ?_
      subst hlen
      rw [h32'] at ha32
      simpa using ha32 }

/-! ## The deployed lists -/

/-- **The node segments' cap offsets** by length, from the walker over the lists the final union accepts
(`P17`: one cap of `2^5`, `2^4`, `2^3` digests in segments of `1024`, `512`, `256` bytes; shape B: one root in
segments of `48`, `128`, `96` bytes, at offsets `16`, `96`, `64`). At most `32` a segment. -/
def offsF : ℕ → List ℕ
  | 1024 => (List.range 32).map (32 * ·)
  | 512 => (List.range 16).map (32 * ·)
  | 256 => (List.range 8).map (32 * ·)
  | 48 => [16]
  | 40 => [8]
  | 128 => [96]
  | 96 => [64]
  | _ => []

/-- The largest number of cap digests in one node message of the final union. -/
def capNF : ℕ := 32

theorem offsF_le (n : ℕ) : (offsF n).length ≤ capNF := by
  unfold offsF capNF; split <;> simp

/-- `P17` at the final union's caps (`P17.levs ++ levsB P17B`) and its own widths. -/
theorem fmt_P17 : fmtOk id 8 (V.capOfL (P17.levs ++ levsB P17B)) offsF false (opsOf P17.levs (sched6 P17))
    (V.widths (sched6 P17)) = true := by
  rw [opsOf_P17, sched6_P17_eq]
  decide +kernel

/-- `P17` at its own caps (`schemeOf`). -/
theorem fmt_P17L : fmtOk id 8 (V.capOfL P17.levs) offsF false (opsOf P17.levs (sched6 P17))
    (V.widths (sched6 P17)) = true := by
  decide +kernel

/-- Shape B at the final union's caps, its widths at least one byte. -/
theorem fmt_P17B : fmtOk (max 1) 8 (V.capOfL (P17.levs ++ levsB P17B)) offsF false
    (opsOf (levsB P17B) (sched6B P17B)) (V.widths (sched6B P17B)) = true := by
  decide +kernel

/-- **Negative control** (`fmtOk`, `offsF`): a table missing one of `P17`'s cap offsets (the last digest of the
1024-byte segment's cap) fails the walker. -/
theorem ctl_fmt_P17L_missing : fmtOk id 8 (V.capOfL P17.levs)
    (fun n => if n = 1024 then (List.range 31).map (32 * ·) else offsF n) false (opsOf P17.levs (sched6 P17))
    (V.widths (sched6 P17)) = false := by
  decide +kernel

/-- **The format of `schemeOf (prog6 Φ) P17`** under any certificate: `P17`'s list at its own caps (no 32-byte
segment). -/
def fmtP17 {Φ : Phases} (hPF : PhasesFollow Φ P17) (vk : Digest) {R : Digest → Wit → Prop}
    (K : KCert (schemeOf (prog6 Φ) P17 vk) R) : Scheme.Fmt K :=
  fmtOfOps K offsF capNF offsF_le (by decide) (fun _ => id) 8 (fun _ => opsOf P17.levs (sched6 P17))
    (fun _ => V.widths (sched6 P17)) (fun _ => false) (fun x => prog6_sched Φ hPF vk x) (fun _ _ => rfl)
    (fun _ => fmt_P17L) fun _ h => by cases h

end Lvm6


-- The extractor domain split (this module's own content) follows.

/-!
# The extractor's domain split: `EX6D`, `open6XD`

**Why.** `open6XC` needs `hlog`: every available log has entries below `2^64` bytes and a tape of at most `2^64`
words. `Avail` bounds the log only by `logCap = 2^120` entries, so `hlog` is false. The contract's `Computes` asks
for the program's output only on its domain (`W.InDomW`: `|π| ≤ 8·outCap`, entries below `2^64` bytes, tape at most
`2^64` words), so the specification may differ from the denotation outside it.

* **`EX6D A descX`**: a `W` proof decoded; an `S` proof on the domain: `Eden mem6 mpwX (extIR6 descX)` (`EX6`'s
  branch); an `S` proof outside it: `search A (hdrKey6 π) c`, the first witness of `Rel (A vk) c` under the key
  `vk` in π's header. `EX6D_dom`: on the domain `EX6D A descX = EX6 descX`.
* **Fuel and `progCap`**: the program is still `extX6 descX`. `computes6D` is `computes6` through `EX6D_dom`, since
  `Computes` only reads the domain; the search is a specification term, not part of the program.
* **`extEq6_at`**: `ext_eq6A` for one available log (its `descends` for that log only).
* **`hdrKey6_of_Ex`**: on a replayed log the header key is the scheme's `vk` (`Ex_ok`, `Ex_hdr`, `hdrView_okV`).
* **`open6XD`**: `XOpen6D` at `prog6 Φ` for `EX6D (accV (VS P17)) DD` and `extX6 DD`. On the domain the right
  disjunct (`extEq6_at` with `descendsD`, whose tape facts are now `InDomW`'s); outside it the left one
  (`final_law` gives a witness, `search_spec_acc` finds one).
-/

set_option autoImplicit false

namespace Lvm6.X

open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner
open LeanVM.Protocol.Compile (Ev)
open Lvm Lvm.T Lvm.FS
open RecursionFast.WitnessSending (decode)
open scoped NNReal ENNReal

/-! ## The specification -/

/-- **The key in π's header**: `hdrView`'s `vk` of the first `hdrLen P17` bytes. -/
def hdrKey6 (π : Proof) : Digest := (hdrView P17 (π.data.toList.take (hdrLen P17))).vk

/-- **The extractor specification, split at the contract's domain**: a `W` proof decoded; an `S` proof on the
domain: the program's denotation; outside it: the search of `Rel (A vk) c` under the header's key `vk`. -/
def EX6D (A : Digest → Digest → Signed → Bool) (descX : XIR) (c : Digest) (π : Proof) (L : Log) :
    Option Wit :=
  if isS π = true then
    (if W.InDomW c π L then Eden mem6 mpwX (extIR6 descX) c π L else search A (hdrKey6 π) c)
  else decode π

section Spec

variable (A : Digest → Digest → Signed → Bool) (descX : XIR)

/-- On the domain, `EX6D` is `EX6`. -/
theorem EX6D_dom {c : Digest} {π : Proof} {L : Log} (hD : W.InDomW c π L) :
    EX6D A descX c π L = EX6 descX c π L := by
  by_cases hS : isS π = true
  · rw [EX6D, if_pos hS, if_pos hD, EX6, if_pos hS]
  · rw [EX6D, if_neg hS, EX6, if_neg hS]

/-- Outside the domain, an `S` proof is searched. -/
theorem EX6D_out {c : Digest} {π : Proof} {L : Log} (hS : isS π = true) (hD : ¬ W.InDomW c π L) :
    EX6D A descX c π L = search A (hdrKey6 π) c := by
  rw [EX6D, if_pos hS, if_neg hD]

/-- **The `W` branch** (`XOpen6D.wBranch`). -/
theorem wBranch6D (c : Digest) (π : Proof) (L : Log) (hW : isS π = false) : EX6D A descX c π L = decode π := by
  rw [EX6D, if_neg (by simp [hW])]

/-- **`computes6` for `EX6D`**: the same program, the same fuel; `Computes` reads only the domain. -/
theorem computes6D (hD : DescOk6 descX) : Computes (extX6 descX) (EX6D A descX) fuel6 :=
  fun c π L h1 h2 h3 => by
    obtain ⟨o, ho, hl, hd⟩ := computes6 hD c π L h1 h2 h3
    exact ⟨o, ho, hl, hd.trans (EX6D_dom A descX ⟨h1, h2, h3⟩).symm⟩

end Spec

/-! ## The header key of an accepted proof -/

/-- The replayed header passes the scheme's check. -/
theorem Ex_ok {S : Scheme} {c : Digest} {π : Proof} {L : Log} {x : S.Stmt} {h : List Ev}
    (hE : S.Ex (fun _ x h => (x, h)) c π L = some (x, h)) : S.ok c x = true := by
  unfold Scheme.Ex at hE
  rcases hh : S.hdr π with _ | ⟨x', body⟩
  · rw [hh] at hE
    cases hE
  · rw [hh] at hE
    dsimp only at hE
    by_cases hp : S.preOk c x' = true
    · rw [if_pos hp] at hE
      obtain ⟨e₀, -, hE⟩ := Option.bind_eq_some_iff.mp hE
      obtain ⟨e₁, -, hE⟩ := Option.bind_eq_some_iff.mp hE
      obtain ⟨r, -, hr⟩ := Option.bind_eq_some_iff.mp hE
      split_ifs at hr
      simp only [Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, -⟩ := hr
      simp only [Scheme.preOk, Bool.and_eq_true] at hp
      exact hp.1
    · rw [if_neg hp] at hE
      cases hE

/-- **The header key is the scheme's key** on every replayed log. -/
theorem hdrKey6_of_Ex {prog : Shape → Digest → List UInt8 → LeanVM.Protocol.Compile.VerifierProgram Bool}
    {vk c : Digest} {π : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hE : (schemeOf prog P17 vk).Ex (fun _ x h => (x, h)) c π L = some (x, h)) : hdrKey6 π = vk := by
  have hok := Ex_ok hE
  obtain ⟨rfl, hH⟩ := Ex_hdr hE
  have hH' : V.hdrLen (toV P17) ≤ π.data.size := hH
  have hlen : (π.data.toList.take (hdrLen P17)).length = hdrLen P17 := by
    rw [List.length_take, Array.length_toList]
    exact Nat.min_eq_left hH'
  exact (hdrView_okV vk c _ hlen hok).2.2

/-- A signed proof `accV VS` accepts is within the search's bounds. -/
theorem sFits_accV {VS : SProg} {vk c : Digest} {p : Signed} (h : accV VS vk c p = true) : SFits p :=
  sFits_of_acc (S := submissionOf VS (fun _ _ _ => none) (extX6 (.blk []))) (show qVlvm ≤ qMax by decide)
    (by rw [submissionOf_acc]; exact h)

/-! ## `ext_eq6` on one log -/

/-- **`ext_eq6A` for one available log**: the descent's fact for this log gives `EX6 = Eideal` on it. -/
theorem extEq6_at {prog : Shape → Digest → List UInt8 → LeanVM.Protocol.Compile.VerifierProgram Bool}
    {vk : Digest} {R : Digest → Wit → Prop} (K : KCert (schemeOf prog P17 vk) R) (I : OpeningIface)
    {descX : XIR} (hK : K.ext = ExtSpec6 I) {c : Digest} {π : Proof} {L : Log} (hA : Avail K c π L)
    (hlen : π.size = pz6)
    (descends : ∀ x h, (schemeOf prog P17 vk).Ex (fun _ x h => (x, h)) c π L = some (x, h) →
      Inv (preOut6 descX (extractorInput c π L)).M ∧ (preOut6 descX (extractorInput c π L)).o = #[] ∧
        HeapHolds (preOut6 descX (extractorInput c π L)).M (pick6 I h)) :
    EX6 descX c π L = Eideal K c π L := by
  obtain ⟨hS, -, hμ, hacc⟩ := hA
  obtain ⟨w, hw, -⟩ := Scheme.final_law K L c π hμ hacc
  rw [Eideal, hw]
  rw [Ex_map] at hw
  obtain ⟨⟨x, h⟩, hp, rfl⟩ := Option.map_eq_some_iff.mp hw
  obtain ⟨hI, hO, hH⟩ := descends x h hp
  obtain ⟨t6, t7, t8, t12⟩ := hdrTape6 c π L x h hp
  rw [EX6, if_pos hS, Eden, den, extIR6, hK]
  set inp := extractorInput c π L
  -- the parse takes the `S` branch at `|π| = pz6`
  have hreg : regs ≤ mem6 := by simp only [regs, mem6]; norm_num
  have h0 : Inv (initSt (mem6 + mpwX * inp.length)).M := inv_initSt (Nat.le_add_right_of_le hreg)
  have hk5 := Lvm6.W.parse_isK pz6 inp.toArray _ h0
  have hz5 := parse_regs pz6 inp.toArray _ h0
  have hb0 : π.data[0]? = some sByte := by
    have hpos : 0 < π.data.size := by
      have : π.size = π.data.size := rfl
      rw [← this, hlen]; simp only [pz6]; norm_num
    have hg : π.data.getD 0 0 = sByte := by simpa [isS] using hS
    rw [Array.getElem?_eq_getElem hpos]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hpos] at hg
    simpa using hg
  have hK5 : inp.toArray.getD 5 0 &&& 0xFF = kindS := by
    apply BitVec.eq_of_toNat_eq
    rw [Lvm6.W.lowByte, getD_toArray, Lvm6.W.tape_byte0 c π L hb0]
    rfl
  have hZ : inp.toArray.getD 4 0 = BitVec.ofNat 64 pz6 := by
    rw [getD_toArray, tape_getD4, hlen]; rfl
  rw [if_pos hK5] at hk5
  rw [if_pos hZ] at hz5
  rw [extIRWith, semXIR_seq, semXIR_ite, if_neg (by rw [hk5]; decide), semXIR_ite,
    if_neg (by rw [hz5]; decide), dec6, semXIR_seq, semXIR_seq]
  rw [show semXIR inp.toArray descX (semXIR inp.toArray frontIR6 (semXIR inp.toArray (parseIR pz6)
    (initSt (mem6 + mpwX * inp.length)))) = preOut6 descX inp from rfl]
  rw [outIR6_sem inp.toArray _ hI t6 (UInt64.toNat_lt _) (hdrView P17 x).c' (hdrView P17 x).h
    (hdrView P17 x).n.toNat t12 t8 t7 (UInt64.toNat_lt _), hO, Array.toList_empty, List.nil_append,
    out_witOf6 hH]
  exact decodeWit_witWords _ (fits_witOf6 childFits6 _ _)

/-! ## The extractor's obligations at `P17` -/

section Assembly

variable {Φ : Phases} {SGood TGood : Hdr → Stack → Prop} (H : PhaseSpecs Φ Whir.I6 SGood TGood)
  (HG : Stmt.openGoodC Whir.GWDc Φ.whir) (hPF : PhasesFollow Φ P17) {VS : Shape → SProg}
  (Xe : ∀ vk, Ext6 (schemeOf (prog6 Φ) P17 vk) (Rel (accV (VS P17) vk)) (G6 SGood TGood))

include H HG hPF in
/-- **The extractor's obligations at `P17`** for `front6 ; fillIR ; descX6 (LvD FDep) finX` with the
specification `EX6D (accV (VS P17))`: `open6XC`'s conclusions without `hlog` (only the deployed opening `hw` and
the extraction map `hX`, beside the certificate inputs `H HG hPF Xe`). -/
theorem open6XD (hw : Φ.whir = whirAt Whir.whirP) (hX : ∀ vk, (Xe vk).ext = ExtSpec6 (Whir.I6 P17)) :
    XOpen6D (VS P17) (prog6 Φ) (EX6D (accV (VS P17)) (.seq fillIR (descX6 (LvD FDep) finX)))
      (extX6 (.seq fillIR (descX6 (LvD FDep) finX))) where
  sound vk := by
    refine ⟨kcertAsmG H HG hPF vk (Xe vk), ⟨fmtP17 hPF vk _⟩, εFS_kcert6, fun c π L hA => ?_⟩
    have hlen : π.size = pz6 := len6_whirAt hPF hw vk c π L hA.1 hA.2.2.2
    by_cases hD : W.InDomW c π L
    · right
      rw [EX6D_dom _ _ hD]
      exact extEq6_at _ (Whir.I6 P17) (hX vk) hA hlen fun x h hE =>
        descendsD hPF hw hE hlen hD.2.1 hD.2.2 (Scheme.mu_lt_one hA.2.2.1).1
          (goodL6 H HG hPF vk (Xe vk) c π L hA x h hE)
    · left
      rw [EX6D_out _ _ hA.1 hD]
      obtain ⟨w, hw', hR⟩ := Scheme.final_law (kcertAsmG H HG hPF vk (Xe vk)) L c π hA.2.2.1 hA.2.2.2
      rw [Ex_map] at hw'
      obtain ⟨⟨x, h⟩, hp, -⟩ := Option.map_eq_some_iff.mp hw'
      rw [hdrKey6_of_Ex hp]
      exact search_spec_acc (fun _ _ hp' => sFits_accV hp') ⟨w, hR⟩
  wBranch := wBranch6D _ _
  computes := computes6D _ _ descOk6_FDep
  size := size_extX6 (sizeIR_F FDep)

include H HG hPF in
/-- **`Open6D` at `P17`**: `open6XD` with the verifier's two obligations (`queries`, `refines`). -/
theorem open6D (hw : Φ.whir = whirAt Whir.whirP) (hX : ∀ vk, (Xe vk).ext = ExtSpec6 (Whir.I6 P17))
    (hq : ∀ vk c π (H' : ByteArray → Digest), ((VS P17 vk c π).queries H').length ≤ P17.qS)
    (hr : Refines (VS P17) (schemeV (schemeOf (prog6 Φ) P17))) :
    Open6D VS (prog6 Φ) (EX6D (accV (VS P17)) (.seq fillIR (descX6 (LvD FDep) finX)))
      (extX6 (.seq fillIR (descX6 (LvD FDep) finX))) :=
  { open6XD H HG hPF Xe hw hX with queries := hq, refines := hr }

end Assembly

end Lvm6.X
