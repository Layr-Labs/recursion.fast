-- New for every H(0) (Δ6 step 6): the H(0) left child's output (← `SmallCapsExtractReaders`, `SmallCapsChildEncoding`,
-- `SmallCapsChildCopy`, gate-tainted): the trace and proof readers of `Lvm6CertRead` (copies), the H(0) stack traces
-- (`physicalStackTraceH`, `canonicalStackTraceH`, `storedLeft_stackH`), the H(0) reorder (`reorderH_view`), the
-- emitter's law `emitLawH : EmitLawH emitLeftChildH`, and the H(0) extraction law `layeredEdenLawH_proof`.
-- Δ6 swap: the leader modules named here as sources (`SmallCapsExtractReaders`, `SmallCapsChildEncoding`,
-- `SmallCapsChildCopy`, `Lvm6CertRead`) were removed in the swap.
import SmallCapsOutputH
import SmallCapsOutH
import SmallCapsIrOkH
import SmallCapsCertPfH
import SmallCapsWordCopy
import Lvm6XLeft
import Lvm6XP18

set_option autoImplicit false
set_option maxRecDepth 25000

/-! ## The trace and proof readers (copies of `Lvm6CertRead`'s) -/

namespace Lvm6.Cert

open RecursionFast Lvm Lvm.Replay Lvm.QLink Lvm.QSig Lvm.Wots
open Lvm6.Q (PE6 EK6 planOf contrib6 bodyTo decode6)
open Lvm6.X (leafLsD piece6 pieces6 readTrace6)

section Trace

variable (W : ℕ → Word)

/-- A window of the stream words (`ws_slice`, a copy). -/
theorem ws_sliceH {a n : ℕ} (h : a + n ≤ 2 ^ 16) :
    (((List.range (2 ^ 16)).map W).drop a).take n = Lvm.X.wsAt W a n := by
  have h' : a + n ≤ 65536 := h
  refine List.ext_getElem (by simp [Lvm.X.wsAt]; omega) fun i h1 h2 => ?_
  simp [Lvm.X.wsAt]

/-- A window of the stream's bytes (`bytes_slice`, a copy). -/
theorem bytes_sliceH {a n : ℕ} (h : a + n ≤ 2 ^ 16) :
    ((wordsBytes ((List.range (2 ^ 16)).map W)).drop (8 * a)).take (8 * n) = wordsBytes (Lvm.X.wsAt W a n) := by
  rw [wordsBytes_slice, ws_sliceH W h]

/-- A digest's bytes in the stream (`getD_bytes`, a copy). -/
theorem getD_bytesH {a i : ℕ} (hi : i < 32) (h : a + 4 ≤ 2 ^ 16) :
    (wordsBytes ((List.range (2 ^ 16)).map W)).getD (8 * a + i) 0 = (wordsBytes (Lvm.X.wsAt W a 4)).getD i 0 := by
  rw [← bytes_sliceH W h]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop,
    show i < 8 * 4 from by omega, ite_true]

/-- A lane-aligned entry read off the bytes is the lane reader's (`entryAt_eq`, a copy). -/
theorem entryAt_eqH {u len : ℕ} (h8 : len % 8 = 0) (hr : u + 1 + len / 8 + 4 ≤ 2 ^ 16) :
    entryAt (wordsBytes ((List.range (2 ^ 16)).map W)) (8 * u) len = Lvm.X.entAt W u len := by
  have hdv : 8 * (len / 8) = len := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h8)
  have hq := bytes_sliceH W (a := u + 1) (n := len / 8) (by omega)
  rw [hdv, show 8 * (u + 1) = 8 * u + 8 by ring] at hq
  unfold entryAt Lvm.X.entAt
  refine Prod.ext ?_ ?_
  · show (⟨((wordsBytes ((List.range (2 ^ 16)).map W)).drop (8 * u + 8)).take len |>.toArray⟩ : ByteArray) =
      Lvm.X.bArr _
    rw [hq]; rfl
  · simp only [Lvm.X.digW]
    refine Vector.ext fun i hi => ?_
    simp only [Vector.getElem_ofFn]
    rw [show 8 * u + 8 + len + i = 8 * (u + 1 + len / 8) + i by omega]
    exact getD_bytesH W hi (by omega)

/-- The entries along a walk (`readEntries_walk`, a copy). -/
theorem readEntries_walkH : ∀ (l : List ℕ) (u : ℕ), (∀ len ∈ l, len % 8 = 0) →
    u + (l.map fun len => 5 + len / 8).sum ≤ 2 ^ 16 →
    readEntries (wordsBytes ((List.range (2 ^ 16)).map W)) (8 * u) l =
      (Lvm.X.walk u l).map fun x => Lvm.X.entAt W x.1 x.2
  | [], _, _, _ => rfl
  | len :: r, u, h8, hN => by
    have h0 := h8 len (by simp)
    simp only [List.map_cons, List.sum_cons] at hN
    simp only [readEntries, Lvm.X.walk, List.map_cons]
    rw [entryAt_eqH W h0 (by omega)]
    congr 1
    rw [show 8 * u + 40 + len = 8 * (u + 5 + len / 8) by omega]
    exact readEntries_walkH r _ (fun l hl => h8 l (by simp [hl])) (by omega)

/-- `q₀`'s entry (`entryAt_q0`, a copy). -/
theorem entryAt_q0H : entryAt (wordsBytes ((List.range (2 ^ 16)).map W)) 1 7 = Lvm.X.q0Ent W := by
  unfold entryAt Lvm.X.q0Ent
  refine Prod.ext ?_ ?_
  · have h1 := bytes_sliceH W (a := 1) (n := 1) (by norm_num)
    have hw : wordsBytes (Lvm.X.wsAt W 1 1) = wordBytes (W 1) := by
      simp [Lvm.X.wsAt, wordsBytes]
    rw [hw] at h1
    show (⟨((wordsBytes ((List.range (2 ^ 16)).map W)).drop (1 + 8)).take 7 |>.toArray⟩ : ByteArray) =
      Lvm.X.bArr _
    rw [← h1, List.drop_take, show 1 + 8 = 8 * 1 + 1 by rfl, List.drop_drop]
    rfl
  · simp only [Lvm.X.digW]
    refine Vector.ext fun i hi => ?_
    simp only [Vector.getElem_ofFn]
    rw [show 1 + 8 + 7 + i = 8 * 2 + i by omega]
    exact getD_bytesH W hi (by norm_num)

end Trace

/-- Decode a trace whose query lengths determine the entry positions (`decode6_readTrace`, a copy). -/
theorem decode6_readTraceH {P : List PE6} {lens : List ℕ} (W : ℕ → Word)
    (hP : P.map PE6.len = 7 :: lens)
    (h8 : ∀ len ∈ lens, len % 8 = 0)
    (hN : 6 + (lens.map fun len => 5 + len / 8).sum ≤ 2 ^ 16) :
    decode6 P ((List.range (2 ^ 16)).map W) = readTrace6 lens W := by
  have hr : ∀ (B : List UInt8) (l : List ℕ), readEntries B 1 (7 :: l) = entryAt B 1 7 :: readEntries B (8 * 6) l :=
    fun _ _ => rfl
  rw [decode6, hP, hr, entryAt_q0H, readEntries_walkH W lens 6 h8 hN]
  rfl

/-- An entry after the seed whose kind the extractor's length classifier recovers (`entOk`, a copy): a chain query
is not 64 bytes and not a leaf length, a leaf has a leaf length, a node query is 64 bytes; lengths lane-aligned. -/
def entOkH (e : PE6) : Bool :=
  e.len % 8 == 0 && match e.k with
  | .fs _ _ => !(e.len == 64) && !(decide (e.len ∈ leafLsD))
  | .leaf => decide (e.len ∈ leafLsD) && !(e.len == 64)
  | .node .. => e.len == 64
  | _ => false

/-- `entOkH` with `Nat.beq` (`leafLsD = [216, 256]`), for the kernel (`entOkF`, a copy). -/
def entOkFH (e : PE6) : Bool :=
  Nat.beq (e.len % 8) 0 && match e.k with
  | .fs _ _ => !(Nat.beq e.len 64) && !(Nat.beq e.len 208 || (Nat.beq e.len 256 || Nat.beq e.len 512))
  | .leaf => (Nat.beq e.len 208 || (Nat.beq e.len 256 || Nat.beq e.len 512)) && !(Nat.beq e.len 64)
  | .node .. => Nat.beq e.len 64
  | _ => false

/-- The two classifiers agree (`entOk_eq_F`, a copy). -/
theorem entOk_eq_FH (e : PE6) : entOkH e = entOkFH e := by
  have hm : ∀ n : ℕ, decide (n ∈ leafLsD) = (Nat.beq n 208 || (Nat.beq n 256 || Nat.beq n 512)) := fun n ↦ by
    rw [Bool.eq_iff_iff]
    simp [leafLsD, Nat.beq_eq]
  rcases e with ⟨k, len⟩
  cases k <;> simp only [entOkH, entOkFH, hm, Lvm6.Memo.beq_nat]

/-- A lane-read entry's bytes (`size_entAt`, a copy). -/
theorem size_entAtH (W : ℕ → Word) (u : ℕ) {len : ℕ} (h8 : len % 8 = 0) :
    (Lvm.X.entAt W u len).1.data.toList.length = len := by
  simp only [Lvm.X.entAt, Lvm.X.bArr_data, wordsBytes_length, Lvm.X.length_wsAt]
  omega

/-- One entry: the plan's contribution is the classifier's piece (`contrib6_eq_piece6`, a copy). -/
theorem contrib6_eq_piece6H {tr : Trace} {i : ℕ} {p : PE6} {e : ByteArray × Digest} (hp : entOkH p = true)
    (he : tr.getD i dflt = e) (hs : e.1.data.toList.length = p.len) :
    contrib6 tr i p = piece6 leafLsD (aOf tr (i - 1)) e := by
  have hq : bl (qOf tr i) = e.1.data.toList := by rw [qOf, he]; rfl
  obtain ⟨k, len⟩ := p
  simp only at hs
  subst hs
  cases k with
  | q0 => simp [entOkH] at hp
  | seed => simp [entOkH] at hp
  | fs st g =>
    simp [entOkH] at hp
    simp [contrib6, piece6, hq, hp]
  | leaf =>
    simp [entOkH] at hp
    simp [contrib6, piece6, hq, hp]
  | node pd sh h lvl cap =>
    simp [entOkH] at hp
    simp [contrib6, piece6, hq, hp]

/-- The entries along a walk: the plan's contributions are the classifier's pieces (`bodyTo_walk`, a copy). -/
theorem bodyTo_walkH (W : ℕ → Word) (tr : Trace) :
    ∀ (Q : List PE6) (u k : ℕ) (prev : Digest), (∀ p ∈ Q, entOkH p = true) →
    (∀ j, tr.getD (k + 1 + j) dflt =
      ((Lvm.X.walk u (Q.map PE6.len)).map fun x => Lvm.X.entAt W x.1 x.2).getD j dflt) →
    aOf tr k = prev →
    (List.range Q.length).flatMap (fun j => contrib6 tr (k + 1 + j) (Q.getD j default)) =
      pieces6 leafLsD prev ((Lvm.X.walk u (Q.map PE6.len)).map fun x => Lvm.X.entAt W x.1 x.2)
  | [], _, _, _, _, _, _ => rfl
  | p :: Q, u, k, prev, hQ, htr, hprev => by
    have hp := hQ p (by simp)
    have h8 : p.len % 8 = 0 := by
      simp only [entOkH, Bool.and_eq_true, beq_iff_eq] at hp; exact hp.1
    have h0 := htr 0
    simp only [List.map_cons, Lvm.X.walk, List.getD_cons_zero, Nat.add_zero] at h0
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    simp only [List.map_cons, Lvm.X.walk, pieces6]
    congr 1
    · rw [List.getD_cons_zero, Nat.add_zero, contrib6_eq_piece6H hp h0 (size_entAtH W u h8),
        show k + 1 - 1 = k by omega, hprev]
    · have ih := bodyTo_walkH W tr Q (u + 5 + p.len / 8) (k + 1) (Lvm.X.entAt W u p.len).2
        (fun p' hp' => hQ p' (by simp [hp'])) (fun j => by
          have := htr (j + 1)
          simp only [List.map_cons, Lvm.X.walk, List.getD_cons_succ] at this
          rw [show k + 1 + 1 + j = k + 1 + (j + 1) by omega]
          exact this)
        (by rw [aOf, h0])
      rw [← ih]
      congr 1
      funext j
      simp only [List.getD_cons_succ, Nat.succ_eq_add_one]
      rw [show k + 1 + (j + 1) = k + 1 + 1 + j by omega]

/-- The plan's contributions over `q₀`, the seed and the rest (`bodyTo_cons2`, a copy). -/
theorem bodyTo_cons2H (tr : Trace) (p0 p1 : PE6) (Q : List PE6) :
    bodyTo tr (p0 :: p1 :: Q) (p0 :: p1 :: Q).length = contrib6 tr 0 p0 ++ (contrib6 tr 1 p1 ++
      (List.range Q.length).flatMap (fun j => contrib6 tr (1 + 1 + j) (Q.getD j default))) := by
  rw [bodyTo, List.length_cons, List.length_cons, show Q.length + 1 + 1 = 2 + Q.length by omega, List.range_add,
    List.flatMap_append, List.flatMap_map, show List.range 2 = [0, 1] from rfl]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.getD_cons_zero, List.append_assoc]
  congr 2
  refine congrArg (fun f => List.flatMap f (List.range Q.length)) (funext fun j => ?_)
  rw [show 2 + j = j + 1 + 1 by omega]
  rfl

/-- **The proof readers agree** on a lane-read trace: `q₀`, a chain-query seed, then `entOkH` entries
(`reassemble6_walk`, a copy). -/
theorem reassemble6_walkH (W : ℕ → Word) {p0 p1 : PE6} {Q : List PE6} (h0 : p0.k = .q0) {st g : ℕ}
    (h1 : p1.k = .fs st g) (hQ : ∀ p ∈ Q, entOkH p = true) (e0 e1 : ByteArray × Digest) (u : ℕ) :
    Lvm6.Q.reassemble6 (p0 :: p1 :: Q)
        (e0 :: e1 :: (Lvm.X.walk u (Q.map PE6.len)).map fun x => Lvm.X.entAt W x.1 x.2) =
      Lvm6.X.reassemble6 leafLsD
        (e0 :: e1 :: (Lvm.X.walk u (Q.map PE6.len)).map fun x => Lvm.X.entAt W x.1 x.2) := by
  have hb := bodyTo_walkH W (e0 :: e1 :: (Lvm.X.walk u (Q.map PE6.len)).map fun x => Lvm.X.entAt W x.1 x.2)
    Q u 1 e1.2 hQ (fun j => by rw [show 1 + 1 + j = j + 1 + 1 by omega]; rfl) rfl
  have c0 : contrib6 (e0 :: e1 :: (Lvm.X.walk u (Q.map PE6.len)).map fun x => Lvm.X.entAt W x.1 x.2) 0 p0 = [] := by
    simp only [contrib6, h0]
  have c1 : contrib6 (e0 :: e1 :: (Lvm.X.walk u (Q.map PE6.len)).map fun x => Lvm.X.entAt W x.1 x.2) 1 p1 =
      e1.1.data.toList.drop 32 := by
    simp only [contrib6, h1]
    rfl
  rw [Lvm6.Q.reassemble6, bodyTo_cons2H, c0, c1, hb]
  rfl

end Lvm6.Cert

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X Lvm6.Cert Lvm6.Q
open Lvm.Replay

/-! ## The H(0) child's lengths and stack traces -/

/-- **The H(0) plan's lengths past `q₀`** (`lensD` at H(0), as `blocksDH`'s). -/
def lensDH : List ℕ := 856 :: blkLens blocksDH

/-- **The H(0) physical trace's lengths past `q₀`** (`physicalLens` at H(0)): the blocks with the openings' leaf
layers merged. -/
def physicalLensH : List ℕ := 856 :: blkLens (blocksDH.map layerBlockH)

/-- The H(0) lengths' kernel facts: the plan's and the signed plan's lengths, lane alignment, the lanes. -/
theorem lensH_facts : planP17H.map PE6.len = 7 :: lensDH ∧ signedPlanH.map PE6.len = 7 :: physicalLensH ∧
    lensDH.all (fun n => decide (n % 8 = 0)) = true ∧ physicalLensH.all (fun n => decide (n % 8 = 0)) = true ∧
    6 + lanesOf lensDH = 34457 ∧ 6 + lanesOf physicalLensH = 34457 := by
  decide +kernel

/-- `lensDH` is lane-aligned. -/
theorem lensDH_ok (n : ℕ) (h : n ∈ lensDH) : n % 8 = 0 :=
  of_decide_eq_true (List.all_eq_true.mp lensH_facts.2.2.1 n h)

/-- `physicalLensH` is lane-aligned. -/
theorem physicalLensH_ok (n : ℕ) (h : n ∈ physicalLensH) : n % 8 = 0 :=
  of_decide_eq_true (List.all_eq_true.mp lensH_facts.2.2.2.1 n h)

/-- **The H(0) physical trace off a stack** is the lane reader's over `physicalLensH` (`physicalStackTrace`). -/
theorem physicalStackTraceH (q : Stack) :
    Lvm6.Node.Asm.trOfSH q = readTrace6 physicalLensH (WsH q) := by
  rw [trOfSH_eq, physicalTraceH, wsS_eqH]
  apply decode6_readTraceH _ lensH_facts.2.1 physicalLensH_ok
  change 6 + lanesOf physicalLensH ≤ _
  rw [lensH_facts.2.2.2.2.2]
  decide

/-- **The H(0) semantic trace off a stack** is the lane reader's over `lensDH` at the H(0) word map
(`canonicalStackTrace`). -/
theorem canonicalStackTraceH (q : Stack) :
    semanticTraceH (Lvm6.Node.Asm.wsS q) = readTrace6 lensDH (fun j => WsH q (physicalWordH j)) := by
  let ws := Lvm6.Node.Asm.wsS q
  have hLen : ws.length = 2^16 := by simp [ws, wsS_eqH]
  have hP : hashedLen6 signedPlanH ≤ 8*ws.length := by rw [signedGeometryH, hLen]; decide
  have hR : hashedLen6 planP17H ≤ 8*ws.length := by rw [hLen]; decide +kernel
  rw [← canonicalWordsH_decode _ hP hR]
  have eq : canonicalWordsH ws = (List.range (2^16)).map (fun j => WsH q (physicalWordH j)) := by
    unfold canonicalWordsH
    rw [hLen]
    apply List.map_congr_left
    intro j hj
    rw [show ws = (List.range (2^16)).map (WsH q) from wsS_eqH q]
    have fit := physicalWordH_bounds (by decide : 34457 ≤ 2^16) (List.mem_range.mp hj)
    simp only [getD_toArray, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range fit,
      Option.map_some, Option.getD_some]
  rw [eq]
  apply decode6_readTraceH _ lensH_facts.1 lensDH_ok
  change 6 + lanesOf lensDH ≤ _
  rw [lensH_facts.2.2.2.2.1]
  decide

/-- Every entry of the H(0) plan after the seed is `entOkH` (one kernel pass over the memo `planP17H`). -/
theorem entOk_PH : ((planOfH P17H).drop 2).all entOkH = true := by
  rw [planOfH_P17H_eq, show entOkH = entOkFH from funext entOk_eq_FH]
  decide +kernel

/-- **The proof readers agree at H(0)** on any lane-read trace (`reassemble6_P` at H(0)). -/
theorem reassemble6_PH (W : ℕ → Word) :
    Lvm6.Q.reassemble6 Lvm6.Node.P6H (readTrace6 lensDH W) = Lvm6.X.reassemble6 leafLsD (readTrace6 lensDH W) := by
  have hc : planOfH P17H = ⟨.q0, 7⟩ :: ⟨.fs 0 0, 856⟩ :: (planOfH P17H).drop 2 := by
    rw [planOfH_P17H_eq]
    decide +kernel
  have hL : lensDH = 856 :: ((planOfH P17H).drop 2).map PE6.len := by
    have h := lensH_facts.1
    rw [← planOfH_P17H_eq, hc] at h
    simp only [List.map_cons, List.cons.injEq, true_and] at h
    exact h.symm
  rw [readTrace6, hL, show Lvm6.Node.P6H = _ from hc]
  exact reassemble6_walkH W rfl rfl (List.all_eq_true.mp entOk_PH) (Lvm.X.q0Ent W)
    (Lvm.X.entAt W 6 856) (6 + 5 + 856 / 8)

/-- **The H(0) left child as the extractor stores it** (`storedLeft` at H(0)): the fallback encoding of the proof
reassembled from the trace read at `raw` over `lensDH`, the trace read at `physical` over `physicalLensH`, `σ`. -/
def storedLeftH (raw physical : Nat → Word) (σ : Sig) : Signed :=
  let l := readTrace6 lensDH raw
  ⟨encodeFallback (Lvm6.X.reassemble6 leafLsD l) l, readTrace6 physicalLensH physical, σ⟩

/-- **The stored H(0) child of a stack is the H(0) child read off it** (`storedLeft_stack` at H(0)). -/
theorem storedLeft_stackH (q : Stack) :
    storedLeftH (fun j => WsH q (physicalWordH j)) (WsH q) (Lvm6.Node.Asm.σOfS q) =
      childFromPhysicalH (Lvm6.Node.Asm.trOfSH q) (Lvm6.Node.Asm.σOfS q) := by
  have order : canonicalOrderH (Lvm6.Node.Asm.trOfSH q) = semanticTraceH (Lvm6.Node.Asm.wsS q) := by
    rw [trOfSH_eq]; rfl
  unfold storedLeftH childFromPhysicalH
  dsimp only
  rw [order, canonicalStackTraceH, reassemble6_PH, ← physicalStackTraceH]

/-! ## The H(0) reorder -/

/-- The H(0) copies tile the H(0) stream and stay inside it (`copySpans_contiguous`, `copySpans_good` at H(0)). -/
theorem childCopiesH_facts :
    contiguous canonicalBase childCopiesH (canonicalBase+streamWordsH) = true ∧
    (childCopiesH.all fun c => decide (goodSpan canonicalBase (canonicalBase+streamWordsH) c)) = true := by
  decide +kernel

/-- **The H(0) reorder's effect** (`reorderChild_sem` at H(0)): `Inv`, every stream word from its span's source,
the heap outside the stream unchanged. -/
theorem reorderH_sem (I : Array Word) (s : St) (hs : Inv s.M) (hsize : canonicalBase+streamWordsH ≤ s.M.size) :
    let after := semXIR I (copySpans childCopiesH) s
    Inv after.M ∧
    (∀ address, canonicalBase ≤ address → address < canonicalBase+streamWordsH →
      ∃ span ∈ childCopiesH, contains span address ∧ lastSpan childCopiesH address = some span ∧
        rd after.M address = rd s.M (span.src + (address-span.dst))) ∧
    (∀ address, regs ≤ address → (address < canonicalBase ∨ canonicalBase+streamWordsH ≤ address) →
      rd after.M address = rd s.M address) := by
  have hgood : ∀ c ∈ childCopiesH, goodSpan canonicalBase (canonicalBase+streamWordsH) c :=
    fun c hc => of_decide_eq_true (List.all_eq_true.mp childCopiesH_facts.2 c hc)
  obtain ⟨inv, sem⟩ := copySpans_sem I childCopiesH canonicalBase (canonicalBase+streamWordsH)
    hgood (by decide) (by decide) s hs hsize
  refine ⟨inv, ?_, ?_⟩
  · intro a ha hb
    obtain ⟨c, hmem, loc, last⟩ := contiguous_lookup childCopiesH_facts.1 ⟨ha, hb⟩
    refine ⟨c, hmem, loc, last, ?_⟩
    have e := sem a (Nat.le_trans (by decide) ha)
    rwa [last] at e
  · intro a hr ha
    have hn : lastSpan childCopiesH a = none := by
      cases h : lastSpan childCopiesH a with
      | none => rfl
      | some c =>
        obtain ⟨hm, hc⟩ := lastSpan_bounds h
        have g := hgood c hm
        unfold goodSpan at g
        unfold contains at hc
        omega
    have v := sem a hr
    rwa [hn] at v

/-- A group's copies implement the H(0) word map (`groupCopy_matches` at H(0)). -/
theorem groupCopy_matchesH {o : Open6Q} (ho : o ∈ opensTabP17H)
    {span : CopySpan} (hm : span ∈ groupSpans (groupBaseH o) o.t (o.row/8) o.path)
    (k : Nat) (hk : k < span.len) :
    span.src+k = tB6 + physicalWordH (span.dst-canonicalBase+k) := by
  unfold groupSpans at hm
  obtain ⟨row, hr, hm⟩ := List.mem_flatMap.mp hm
  obtain ⟨slot, hs, rfl⟩ := List.mem_map.mp hm
  have r := List.mem_range.mp hr
  have h := List.mem_range.mp hs
  have dst : (mkCopy
      (groupBaseH o + Geometry.layerWord o.t (o.row/8) row slot)
      (groupBaseH o + row*(5+o.row/8+o.path*13) +
        (if slot = 0 then 0 else 5+o.row/8+(slot-1)*13))
      (if slot = 0 then 5+o.row/8 else 13)).dst - canonicalBase =
      rawStart (groupBaseH o) o row slot := by
    simp only [mkCopy, Nat.add_sub_cancel_left, rawStart, rowStride]
    rw [Nat.mul_comm o.path 13, Nat.mul_comm (slot-1) 13]
  rw [dst]
  cases slot with
  | zero =>
    change k < 5+o.row/8 at hk
    rw [groupWord_leafH ho r hk]
    unfold Multiproof.Plan.entryStart mkCopy
    dsimp only
    omega
  | succ level =>
    change k < 13 at hk
    have depth : level < o.path := by omega
    rw [groupWord_nodeH ho r depth hk]
    unfold Multiproof.Plan.entryStart mkCopy
    dsimp only
    omega

/-- Outside the groups the H(0) word map is the identity (`fixedWord` at H(0)). -/
theorem fixedWordH {j : Nat}
    (h0 : ¬ groupContainsH o0H j) (h1 : ¬ groupContainsH o1H j) (h2 : ¬ groupContainsH o2H j) :
    physicalWordH j = j := by simp [physicalWordH, h0, h1, h2]

/-- An unchanged span implements the H(0) word map outside the groups (`unchangedCopy_matches` at H(0)). -/
theorem unchangedCopy_matchesH (lo hi : Nat) (k : Nat) (hk : k < hi-lo)
    (h0 : ¬ groupContainsH o0H (lo+k)) (h1 : ¬ groupContainsH o1H (lo+k)) (h2 : ¬ groupContainsH o2H (lo+k)) :
    (unchanged lo hi).src+k = tB6 + physicalWordH ((unchanged lo hi).dst-canonicalBase+k) := by
  simp [unchanged, mkCopy, fixedWordH h0 h1 h2, Nat.add_assoc]

/-- **Every H(0) copy implements the H(0) word map** (`childCopy_matches` at H(0)). -/
theorem childCopy_matchesH {span : CopySpan} (hm : span ∈ childCopiesH) {k : Nat} (hk : k < span.len) :
    span.src+k = tB6 + physicalWordH (span.dst-canonicalBase+k) := by
  simp only [childCopiesH, childCopiesAt, List.mem_append, List.mem_singleton, or_assoc] at hm
  rcases hm with rfl | h | rfl | h | rfl | h | rfl
  · simp only [unchanged, mkCopy] at hk
    apply unchangedCopy_matchesH _ _ k hk
    all_goals simp [groupContainsH, groupBaseH, rowStride, o0H, o1H, o2H] at hk ⊢ <;> omega
  · exact groupCopy_matchesH (o := o0H) (by simp [opensConcreteH]) h k hk
  · simp only [unchanged, mkCopy] at hk
    apply unchangedCopy_matchesH _ _ k hk
    all_goals simp [groupContainsH, groupBaseH, rowStride, o0H, o1H, o2H] at hk ⊢ <;> omega
  · exact groupCopy_matchesH (o := o1H) (by simp [opensConcreteH]) h k hk
  · simp only [unchanged, mkCopy] at hk
    apply unchangedCopy_matchesH _ _ k hk
    all_goals simp [groupContainsH, groupBaseH, rowStride, o0H, o1H, o2H] at hk ⊢ <;> omega
  · exact groupCopy_matchesH (o := o2H) (by simp [opensConcreteH]) h k hk
  · simp only [unchanged, mkCopy] at hk
    apply unchangedCopy_matchesH _ _ k hk
    all_goals simp [groupContainsH, groupBaseH, rowStride, o0H, o1H, o2H, streamWordsH] at hk ⊢
      <;> omega

/-- **The H(0) reorder's view** (`reorderChild_view` at H(0)): stream word `j` is the child's physical word
`physicalWordH j`. -/
theorem reorderH_view (I : Array Word) (s : St) (hs : Inv s.M)
    (full : canonicalBase+streamWordsH ≤ s.M.size) {j : Nat} (hj : j < streamWordsH) :
    rd (semXIR I (copySpans childCopiesH) s).M (canonicalBase+j) = rd s.M (tB6+physicalWordH j) := by
  obtain ⟨_, reads, _⟩ := reorderH_sem I s hs full
  obtain ⟨span, included, covers, _, value⟩ := reads (canonicalBase+j) (by omega) (by omega)
  have fit := of_decide_eq_true (List.all_eq_true.mp childCopiesH_facts.2 span included)
  unfold contains at covers
  unfold goodSpan at fit
  rw [value, childCopy_matchesH included (by omega : canonicalBase+j-span.dst < span.len)]
  have address : span.dst - canonicalBase + (canonicalBase+j-span.dst) = j := by omega
  rw [address]

/-! ## The H(0) left child's output -/

/-- The H(0) segments are well formed and shallow (`signed_segments` at H(0)). -/
theorem segmentsH_ok : okX (proofSegmentOf blocksDH) = true ∧ okX (traceSegmentOf blocksDH) = true ∧
    depthSeg (proofSegmentOf blocksDH) ≤ 9 ∧ depthSeg (traceSegmentOf blocksDH) ≤ 9 := by
  decide +kernel

/-- The answers' bytes are the trace's (`concat_answers_bytes`, a copy). -/
theorem concat_answers_bytesH (tr : Trace) :
    (concat ((tr.map Prod.snd).map digestBytes)).data.toList = (tr.map fun e => e.2.toList).flatten := by
  induction tr with
  | nil => rfl
  | cons h tr ih =>
    change (digestBytes h.2 ++ concat ((tr.map Prod.snd).map digestBytes)).data.toList =
      h.2.toList ++ (tr.map fun e => e.2.toList).flatten
    rw [ByteArray.data_append, Array.toList_append, ih]
    rfl

/-- The raw proof's segment over blocks is its segment over their lengths (`proofRun_equiv`, a copy). -/
theorem proofRun_equivH (W : Nat → Word) (leafLs : List Nat) (len0 : Nat) (bs : List (Nat × List (Nat × Nat))) :
    segOut W false 0 (pSeg6 leafLs (len0 :: blkLens bs)) = segOut W false 0 (pSegB leafLs len0 bs) := by
  rw [pSegB, pSeg6, segOut_cat, segOut_cat, segOut_blksF W (shift_pieceSeg W leafLs), pSegs6_eq]

/-- **The H(0) child proof's segment** is the fallback encoding of the trace read over `lensDH`
(`proofSegment_words` at H(0)). -/
theorem proofSegment_wordsH (W : Nat → Word) :
    segOut W false 0 (proofSegmentOf blocksDH) =
      bytesWords (encodeFallback (Lvm6.X.reassemble6 leafLsD (readTrace6 lensDH W))
        (readTrace6 lensDH W)).data.toList := by
  have raw : (Lvm6.X.reassemble6 leafLsD (readTrace6 lensDH W)).data.toList =
      wordsBytes (segOut W false 0 (rawChildProofOf blocksDH)) := by
    rw [reassemble6_words W leafLsD lensDH lensDH_ok, lensDH, proofRun_equivH]
    rfl
  have ans : wordsBytes (segOut W false 0 (answerSegmentOf blocksDH)) =
      ((readTrace6 lensDH W).map fun e => e.2.toList).flatten := answerSpec W blocksDH 856
  unfold encodeFallback
  rw [ByteArray.data_append, Array.toList_append, concat_answers_bytesH, raw, ← ans, ← wordsBytes_append,
    bytesWords, packBytes_wordsBytes, wordsBytes_length, List.length_append, segOut_length, segOut_length]
  rfl

/-- **The H(0) child trace's segment** is the trace read over `physicalLensH` (`traceSegment_words` at H(0)). -/
theorem traceSegment_wordsH (W : Nat → Word) :
    segOut W false 0 (traceSegmentOf blocksDH) = logWords (readTrace6 physicalLensH W) := by
  rw [logWords_readTrace6 W _ physicalLensH_ok]
  simp only [traceSegmentOf, physicalLensH, trSegB, trSeg6, segOut_cat, trSegs6_eq, segsF,
    segOut_blksF W (shift_entSeg W)]

/-- A list of copies outputs nothing (`copySpans_noOut`, a copy). -/
theorem copySpans_noOutH (xs : List CopySpan) : hasOut (copySpans xs) = false := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (false || hasOut (copySpans xs)) = false
    exact ih

section Emit

attribute [local irreducible] semXIR childCopiesH proofSegmentOf traceSegmentOf

/-- **The H(0) left child's output** (`emitLeftChild_sem` at H(0)): it appends the stored H(0) child read from the
heap, keeps the heap below `canonicalBase`, and keeps `Inv`. -/
theorem emitLeftChildH_sem (I : Array Word) (s : St) (inv : Inv s.M)
    (room : canonicalBase+streamWordsH ≤ s.M.size) :
    let st := semXIR I emitLeftChildH s
    st.o.toList = s.o.toList ++ RecursionFast.signedWords
      (storedLeftH (fun j => rd s.M (tB6+physicalWordH j)) (fun j => rd s.M (tB6+j)) (sigOf (rd s.M) sB6)) ∧
    (∀ j, regs ≤ j → j < canonicalBase → rd st.M j = rd s.M j) ∧ Inv st.M := by
  let u := semXIR I (copySpans childCopiesH) s
  let v := semXIR I (emitSegment canonicalBase (proofSegmentOf blocksDH)) u
  let w := semXIR I (emitSegment tB6 (traceSegmentOf blocksDH)) v
  obtain ⟨iu, _, ku⟩ := reorderH_sem I s inv room
  obtain ⟨ov, kv, iv⟩ := emitSegment_sem I u iu (base := canonicalBase) segmentsH_ok.1 segmentsH_ok.2.2.1
    (by decide) (by decide)
  obtain ⟨ow, kw, iw⟩ := emitSegment_sem I v iv (base := tB6) segmentsH_ok.2.1 segmentsH_ok.2.2.2
    (by decide) (by decide)
  obtain ⟨os, ks, is⟩ := outCpIR_sem I w iw (show regs ≤ sB6 by decide) (show sB6+597 < 2^64 by decide)
  have kv0 (j : Nat) (hr : regs ≤ j) (hh : j < canonicalBase) :
      rd v.M j = rd s.M j := (kv j hr).trans (ku j hr (Or.inl hh))
  have kw0 (j : Nat) (hr : regs ≤ j) (hh : j < canonicalBase) :
      rd w.M j = rd s.M j := (kw j hr).trans (kv0 j hr hh)
  have pTrace : readTrace6 lensDH (src u.M apC canonicalBase) =
      readTrace6 lensDH (fun j => rd s.M (tB6+physicalWordH j)) := by
    apply readTrace6_congr
    intro j hj
    rw [lensH_facts.2.2.2.2.1] at hj
    rw [show src u.M apC canonicalBase j = rd u.M (canonicalBase+j) by
      apply src_apC
      change 34359607296+j < 2^40
      omega]
    exact reorderH_view I s inv room (by change j < 34457; exact hj)
  have tTrace : readTrace6 physicalLensH (src v.M apC tB6) =
      readTrace6 physicalLensH (fun j => rd s.M (tB6+j)) := by
    apply readTrace6_congr
    intro j hj
    rw [lensH_facts.2.2.2.2.2] at hj
    rw [src_apC _ (by simp only [tB6]; omega)]
    exact kv0 _ (by change 256 ≤ 70057984+j; omega) (by simp only [canonicalBase, tB6]; omega)
  have sig : wsAt (rd w.M) sB6 597 = sigWords (sigOf (rd s.M) sB6) := by
    rw [sigWords_sigOf]
    unfold wsAt
    apply List.map_congr_left
    intro j hj
    exact kw0 _ (by simp only [regs, sB6]; omega)
      (by have := List.mem_range.mp hj; simp only [sB6, canonicalBase]; omega)
  simp only [emitLeftChildH, emitLeftChildWith, semXIR_seq]
  change (semXIR I (outCpIR sB6 597) w).o.toList = _ ∧ _ ∧ _
  refine ⟨?_, fun j hr hb => (ks j hr).trans (kw0 j hr hb), is⟩
  rw [os, ow, ov, proofSegment_wordsH, traceSegment_wordsH, pTrace, tTrace, sig]
  simp only [RecursionFast.signedWords, storedLeftH, List.append_assoc]
  have out : (semXIR I (copySpans childCopiesH) s).o = s.o := sem_o _ _ _ (copySpans_noOutH _)
  rw [out]

end Emit

/-- **The stored H(0) child on a held stack is the H(0) child read off it** (`heldLeft` at H(0)). -/
theorem heldLeftH {M : Mem} {q : Stack} (held : HeapHolds M q) :
    storedLeftH (fun j => rd M (tB6+physicalWordH j)) (fun j => rd M (tB6+j)) (sigOf (rd M) sB6) =
      childFromPhysicalH (Lvm6.Node.Asm.trOfSH q) (Lvm6.Node.Asm.σOfS q) := by
  rw [← storedLeft_stackH q]
  have word (j : Nat) (hj : j < 2^16) : rd M (tB6+j) = WsH q j := by
    rw [show tB6+j = colB6+(45*2^16+j) by simp only [tB6, colB6]; ring,
      held _ (by simp only [stride6]; omega), WsH]
  have left : readTrace6 lensDH (fun j => rd M (tB6+physicalWordH j)) =
      readTrace6 lensDH (fun j => WsH q (physicalWordH j)) := by
    apply readTrace6_congr
    intro j hj
    rw [lensH_facts.2.2.2.2.1] at hj
    exact word _ (physicalWordH_bounds (by decide : 34457 ≤ 2^16) (by omega))
  have phys : readTrace6 physicalLensH (fun j => rd M (tB6+j)) = readTrace6 physicalLensH (WsH q) := by
    apply readTrace6_congr
    intro j hj
    rw [lensH_facts.2.2.2.2.2] at hj
    exact word j (by omega)
  have sig : sigOf (rd M) sB6 = Lvm6.Node.Asm.σOfS q := by
    rw [← sigOf_childH q]
    apply sigOf_congr
    intro j hj
    rw [show sB6+j = colB6+(45*2^16+31*2^11+j) by simp only [sB6, colB6]; ring,
      held _ (by simp only [stride6]; omega)]
  simp only [storedLeftH, left, phys, sig]

/-- **The H(0) left child's output meets `EmitLawH`.** -/
theorem emitLawH : EmitLawH emitLeftChildH := by
  intro I s q inv room held
  have room' : canonicalBase+streamWordsH ≤ s.M.size := (show canonicalBase+streamWordsH ≤ mem6 by decide).trans room
  obtain ⟨o, k, i⟩ := emitLeftChildH_sem I s inv room'
  exact ⟨by rw [o, heldLeftH held], k, i⟩

/-! ## The H(0) extraction law -/

/-- **The H(0) fill meets `FillLawAt NDH`** (track A's `fillFromReadyH`). -/
theorem fillLawH : FillLawAt NDH layeredFillH := by
  intro Φ hF hW vk c π raw L x h hE hs front m1 m2 ready hsz
  exact fillFromReadyH hF hW hE hs front m1 m2 ready hsz

/-- **R-C, the H(0) extraction law** (`edenLayered_of_ex` at H(0)): the H(0) extractor IR `irH` meets
`LayeredEdenLawH`. -/
theorem layeredEdenLawH_proof : LayeredEdenLawH irH :=
  layeredEdenLawH_of NDH layeredFillH layeredOutH fillLawH (outLawH_of emitLeftChildH emitLawH)

/-! ## The ship's obligations at H(0) -/

/-- **The H(0) extractor IR meets the ship's obligations** (`ShipObligH irH`): its named hypotheses (`irH_ok`, track A)
and its extraction law (`layeredEdenLawH_proof`). -/
theorem shipObligH_irH : ShipObligH irH := ⟨irH_ok, layeredEdenLawH_proof⟩

/-- **The H(0) ship certificate** (`Stmt.shipCertifiedH irH`): the contract's `CertificateR declared6` for the H(0)
submission at `irH` (`shipCertifiedH_proof`, step 5, at `shipObligH_irH`). -/
theorem shipCertifiedH_irH : Stmt.shipCertifiedH irH := shipCertifiedH_proof irH shipObligH_irH

end Multiproof.SmallCaps
