-- Concrete `VInner4` (`0x02`) extractor specification, FS chain alignment (`WalkHist4 -> EvSrc4`),
-- `qTag ≠ 1` & zero-drift interop lemmas for the unified `1-SP` martingale, and WHIR opening segment
-- indices (`Leaf4` `N0 = 4179`, `Pure4` `N0 = 1543`).
import Lvm6Inner4Whir4Ext
import BipartiteMerkle
import PackedBundle0156Part1
import PackedBundle0200

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 1500000

namespace Lvm6.Inner4Ary.XSpec

open RecursionFast Lvm Lvm.X Lvm.FS Lvm.T Lvm6 Lvm6.X Lvm6.Whir Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Whir4Ext
open LeanVM.Parameters LeanVM.Protocol.Whir
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open scoped NNReal ENNReal

/-! ## 1. Exact Wire Sizes & FS Chain Messages (`Leaf4` & `Pure4`) -/

/-- Exact wire size of a `Leaf4` (`b = 0`) proof (`129,448` bytes). -/
def pzLeaf4 : ℕ := 129448

/-- Exact wire size of a `Pure4` (`b ∈ {1, 2}`) proof (`95,800` bytes). -/
def pzPure4 : ℕ := 95800

/-- Log-length tape word for `Leaf4` (`5 + 129448 / 8 = 16,186`). -/
def pLLeaf4 : ℕ := 16186

/-- Log-length tape word for `Pure4` (`5 + 95800 / 8 = 11,980`). -/
def pLPure4 : ℕ := 11980

theorem pLLeaf4_eq : pLLeaf4 = posL pzLeaf4 := rfl
theorem pLPure4_eq : pLPure4 = posL pzPure4 := rfl

theorem q0Inner4_eq_toQ : (⟨q0Inner4.toArray⟩ : ByteArray) = Lvm.FS.toQ V.q06 := rfl

/-- Exact 4-ary FS chain messages after the seed (`(offset, length)` in `π`) for `sched`. -/
def msgsAux4 (L : List Lev4) : List Item4 → ℕ → ℕ → List (ℕ × ℕ)
  | [], _, _ => []
  | .E k :: r, o, b => msgsAux4 L r (o + 16 * k) (b + 16 * k)
  | .K k :: r, o, b => msgsAux4 L r (o + 8 * k) (b + 8 * k)
  | .cap4 _ :: r, o, _ =>
      [(o, 512), (o + 512, 512), (o + 1024, 512), (o + 1536, 512)] ++ msgsAux4 L r (o + 2048) 0
  | .G _ :: r, o, b => (o - b, b + 8) :: msgsAux4 L r (o + 8) 0
  | .D 0 :: r, o, b => msgsAux4 L r o b
  | .D (k + 1) :: r, o, b => (o - b, b) :: List.replicate k (o, 0) ++ msgsAux4 L r o 0
  | .B :: r, o, b => (o - b, b) :: msgsAux4 L r o 0
  | .pos i _ :: r, o, b =>
      (o - b, b + 8) :: List.replicate ((L.getD i default).draws - 1) (o + 8, 0) ++ msgsAux4 L r (o + 8) 0
  | .open4 i :: r, o, b =>
      let l := L.getD i default
      let rem := (l.ht - l.lv) / 2
      msgsAux4 L r (o + l.nOpen * (l.leafB + 96 * rem)) b

def msgsLeaf4 : List (ℕ × ℕ) :=
  (0, hdrLen4 43) :: msgsAux4 PLeaf4_t8.levels schedLeaf4_t8 (hdrLen4 43) 0

def msgsPure4 : List (ℕ × ℕ) :=
  (0, hdrLen4 44) :: msgsAux4 levsPure4_t7 schedPure4_t7 (hdrLen4 44) 0

def msgLeaf4 (p : ℕ) : ℕ × ℕ := msgsLeaf4.getD (p - 1) (0, 0)
def msgPure4 (p : ℕ) : ℕ × ℕ := msgsPure4.getD (p - 1) (0, 0)

def nChLeaf4 : ℕ := msgsLeaf4.length + 1
def nChPure4 : ℕ := msgsPure4.length + 1

def fsQLeaf4 (π : Proof) (p : ℕ) (a : Digest) : ByteArray :=
  if p = 0 then Lvm.FS.toQ V.q06
  else Lvm.digestBytes a ++ π.extract (msgLeaf4 p).1 ((msgLeaf4 p).1 + (msgLeaf4 p).2)

def fsQPure4 (π : Proof) (p : ℕ) (a : Digest) : ByteArray :=
  if p = 0 then Lvm.FS.toQ V.q06
  else Lvm.digestBytes a ++ π.extract (msgPure4 p).1 ((msgPure4 p).1 + (msgPure4 p).2)

def msgOk4 (pz : ℕ) (m : ℕ × ℕ) : Bool :=
  m.1 % 8 == 0 && m.2 % 8 == 0 && m.1 + m.2 ≤ pz && 32 + m.2 ≤ queryCap

theorem chainOKLeaf4 : msgsLeaf4.all (msgOk4 pzLeaf4) = true ∧ nChLeaf4 = 823 ∧ pzLeaf4 < 2 ^ 32 := by
  refine ⟨?_, ?_, by decide⟩
  · unfold msgsLeaf4 msgOk4; decide +kernel
  · unfold nChLeaf4 msgsLeaf4; decide +kernel

theorem chainOKPure4 : msgsPure4.all (msgOk4 pzPure4) = true ∧ nChPure4 = 483 ∧ pzPure4 < 2 ^ 32 := by
  refine ⟨?_, ?_, by decide⟩
  · unfold msgsPure4 msgOk4; decide +kernel
  · unfold nChPure4 msgsPure4; decide +kernel

/-! ## 2. Martingale Interop (`isNode4_size_mod8`, `isNode4_qTag_ne_1`, `μI_inner4_step_noNode`) -/

private theorem rdWidths4Item_mod8 (it : Item4) : ∀ w ∈ rdWidths4Item it, w % 8 = 0 := by
  cases it <;> simp [rdWidths4Item]

private theorem rdWidths4_mod8 (b n : ℕ) : (rdWidths4 b).getD n 16 % 8 = 0 := by
  rw [List.getD_eq_getElem?_getD]
  cases h : (rdWidths4 b)[n]? with
  | none => decide
  | some w =>
    have hmem : w ∈ rdWidths4 b := List.mem_of_getElem? h
    simp only [rdWidths4, List.mem_flatMap] at hmem
    obtain ⟨it, _, hw⟩ := hmem
    exact rdWidths4Item_mod8 it w hw

private theorem reads4_len_mod8 {b : ℕ} {p p' : VerifierProgram Bool} {h h' : List Ev} {msg : Bytes}
    (hr : Reads4 b p h msg p' h') : msg.length % 8 = 0 := by
  induction hr with
  | nil => rfl
  | @step k h0 msg0 p1 h1 hle _ ih =>
    have hw := rdWidths4_mod8 b (nReads4 h0)
    have hdrop : (msg0.drop ((rdWidths4 b).getD (nReads4 h0) 16)).length =
        msg0.length - (rdWidths4 b).getD (nReads4 h0) 16 := List.length_drop ..
    rw [hdrop] at ih
    omega

/-- Every query of an `IsNode4` node has byte length divisible by `8` (`q.size % 8 = 0`). -/
theorem isNode4_size_mod8 {L : Log} {j : ℕ} {I : NI4} (hN : IsNode4 L j I) :
    ∃ q a, L[j]? = some (q, a) ∧ q.size % 8 = 0 := by
  have h32 : ∀ d : Digest, (Lvm.digestBytes d).size = 32 := fun d => d.size_toArray
  cases hN with
  | seed _ _ hj _ hv =>
    refine ⟨_, _, hj, ?_⟩
    rw [ByteArray.size_append, h32]
    rcases hv.2 with ⟨_, hsz, _, _⟩ | ⟨_, hsz, _, _⟩
    · rw [hsz]; decide
    · rw [hsz]; decide
  | capStart _ _ _ hj hch _ | capStep _ _ _ _ hj hch | capFin _ _ _ hj hch =>
    refine ⟨_, _, hj, ?_⟩
    rw [ByteArray.size_append, h32, hch]; decide
  | child _ _ _ hj _ _ hr =>
    refine ⟨_, _, hj, ?_⟩
    rw [ByteArray.size_append, h32]
    have hml : (Lvm.Replay.bl _).length % 8 = 0 := reads4_len_mod8 hr
    have hsz : ∀ m : ByteArray, (Lvm.Replay.bl m).length = m.size := fun _ => rfl
    rw [hsz] at hml
    omega

/-- Every `IsNode4` query has even byte length, hence NEVER collides with MCHG Merkle bucket `qTag q = 1`! -/
theorem isNode4_qTag_ne_1 {L : Log} {j : ℕ} {I : NI4} (hN : IsNode4 L j I) :
    ∃ q a, L[j]? = some (q, a) ∧ Lvm.Bip.qTag q ≠ 1 := by
  obtain ⟨q, a, hj, hmod⟩ := isNode4_size_mod8 hN
  refine ⟨q, a, hj, ?_⟩
  intro h1
  unfold Lvm.Bip.qTag Lvm.Bip.qTagLen at h1
  split_ifs at h1 with h0 ho
  · cases h1
  · rcases ho with h | h | h | h | h | h | h | h <;> omega
  · cases h1

/-- **Zero-drift step lemma for `μI_inner4`**: when a fresh query `q` creates NO `IsNode4` node
at index `L.length`, `∑ a, μI_inner4 (L ++ [(q, a)]) ≤ μI_inner4 L * 2 ^ 256`! -/
theorem μI_inner4_step_noNode (L : Log) (q : ByteArray) (hb : ¬ FullBad4 L) (hq : q ∉ L.map Prod.fst)
    (hno : ∀ a : Digest, ¬ ∃ I, IsNode4 (L ++ [(q, a)]) L.length I) :
    ∑ a : Digest, μI_inner4 (L ++ [(q, a)]) ≤ μI_inner4 L * 2 ^ 256 := by
  classical
  unfold μI_inner4
  rw [ite_eq_right hb]
  by_cases hS : StaticOkLeaf4 ∧ StaticOkPure4
  · rw [dif_pos hS]
    have hle : ∀ a : Digest,
        (if FullBad4 (L ++ [(q, a)]) then (0 : ℝ≥0)
         else if h : StaticOkLeaf4 ∧ StaticOkPure4 then sumT4 h.1 h.2 (L ++ [(q, a)]) else 0) ≤
        sumT4 hS.1 hS.2 L := fun a => by
      split_ifs with hba
      · exact zero_le
      · have hgood := sumT4_good hS.1 hS.2 hba hq
        rw [term4_of_not_node hS.1 hS.2 (hno a), add_zero] at hgood
        have hsum_le : sumT4 hS.1 hS.2 (L ++ [(q, a)]) ≤
            sumT4 hS.1 hS.2 (L ++ [(q, a)]) + ∑ j ∈ Finset.range L.length, tdrop4 hS.1 hS.2 L q j :=
          le_self_add
        exact hsum_le.trans (le_of_eq hgood)
    calc ∑ a : Digest, (if FullBad4 (L ++ [(q, a)]) then (0 : ℝ≥0)
            else if h : StaticOkLeaf4 ∧ StaticOkPure4 then sumT4 h.1 h.2 (L ++ [(q, a)]) else 0)
        ≤ ∑ _a : Digest, sumT4 hS.1 hS.2 L := Finset.sum_le_sum fun a _ => hle a
      _ = sumT4 hS.1 hS.2 L * 2 ^ 256 := by
          rw [Finset.sum_const, Finset.card_univ, fintype_card_digest, nsmul_eq_mul, mul_comm,
            Nat.cast_pow, Nat.cast_ofNat]
  · rw [dif_neg hS]
    have h0 : ∀ a : Digest,
        (if FullBad4 (L ++ [(q, a)]) then (0 : ℝ≥0)
         else if h : StaticOkLeaf4 ∧ StaticOkPure4 then sumT4 h.1 h.2 (L ++ [(q, a)]) else 0) = 0 := fun a => by
      split_ifs <;> simp [hS]
    simp_rw [h0]; simp

/-! ## 3. Deterministic Schedule-to-Trace Alignment (`Src4`, `walk4_align`, `EvSrc4`) -/

inductive Src4 where
  | rd (o w : ℕ)
  | smp (p : ℕ)
  | cap (i co ht lb : ℕ)
  | open4 (i : ℕ)
deriving Repr, DecidableEq

/-- Exact sequence of `Src4` entries produced by `walk4` along `sched` starting at offset `o`,
chain index `p` (where `p = 1` right after seed `a₀ ‖ HDR`). -/
def srcsAux4 (L : List Lev4) : List Item4 → ℕ → ℕ → List Src4
  | [], _, _ => []
  | .E k :: r, o, p =>
      ((List.range k).map fun j => .rd (o + 16 * j) 16) ++ srcsAux4 L r (o + 16 * k) p
  | .K k :: r, o, p =>
      ((List.range k).map fun j => .rd (o + 8 * j) 8) ++ srcsAux4 L r (o + 8 * k) p
  | .cap4 i :: r, o, p =>
      let l := L.getD i default
      .cap i o l.ht l.leafB :: srcsAux4 L r (o + 2048) (p + 4)
  | .G _ :: r, o, p =>
      .rd o 8 :: .smp (p + 1) :: srcsAux4 L r (o + 8) (p + 1)
  | .D 0 :: r, o, p => srcsAux4 L r o p
  | .D (k + 1) :: r, o, p =>
      ((List.range (k + 1)).map fun j => .smp (p + 1 + j)) ++ srcsAux4 L r o (p + k + 1)
  | .B :: r, o, p =>
      .smp (p + 1) :: srcsAux4 L r o (p + 1)
  | .pos i _ :: r, o, p =>
      let dr := (L.getD i default).draws
      .rd o 8 :: ((List.range dr).map fun j => .smp (p + 1 + j)) ++ srcsAux4 L r (o + 8) (p + dr)
  | .open4 i :: r, o, p =>
      let l := L.getD i default
      let rem := (l.ht - l.lv) / 2
      .open4 i :: srcsAux4 L r (o + l.nOpen * (l.leafB + 96 * rem)) p

/-- Exact final byte offset reached by `walk4` along `sched` starting from `o`. -/
def endOff4 (L : List Lev4) : List Item4 → ℕ → ℕ
  | [], o => o
  | .E k :: r, o => endOff4 L r (o + 16 * k)
  | .K k :: r, o => endOff4 L r (o + 8 * k)
  | .cap4 _ :: r, o => endOff4 L r (o + 2048)
  | .G _ :: r, o => endOff4 L r (o + 8)
  | .D _ :: r, o => endOff4 L r o
  | .B :: r, o => endOff4 L r o
  | .pos _ _ :: r, o => endOff4 L r (o + 8)
  | .open4 i :: r, o =>
      let l := L.getD i default
      let rem := (l.ht - l.lv) / 2
      endOff4 L r (o + l.nOpen * (l.leafB + 96 * rem))

/-- Exact cap list `(co, ht, lv, lb)` produced by `walk4` along `sched` starting from `o`. -/
def capsAux4 (L : List Lev4) : List Item4 → ℕ → List (ℕ × ℕ × ℕ × ℕ)
  | [], _ => []
  | .E k :: r, o => capsAux4 L r (o + 16 * k)
  | .K k :: r, o => capsAux4 L r (o + 8 * k)
  | .cap4 i :: r, o =>
      let l := L.getD i default
      (o, l.ht, l.lv, l.leafB) :: capsAux4 L r (o + 2048)
  | .G _ :: r, o => capsAux4 L r (o + 8)
  | .D _ :: r, o => capsAux4 L r o
  | .B :: r, o => capsAux4 L r o
  | .pos _ _ :: r, o => capsAux4 L r (o + 8)
  | .open4 i :: r, o =>
      let l := L.getD i default
      let rem := (l.ht - l.lv) / 2
      capsAux4 L r (o + l.nOpen * (l.leafB + 96 * rem))

def srcsLeaf4 : List Src4 := srcsAux4 PLeaf4_t8.levels schedLeaf4_t8 (hdrLen4 43) 1
def srcsPure4 : List Src4 := srcsAux4 levsPure4_t7 schedPure4_t7 (hdrLen4 44) 1

/-- Check that every `.open4 i` in `sched` immediately follows a `.pos i _` with `ns.buf = empty`
and `ns.ps.length = l.nOpen` (so `ns.off` advances by the exact constant `l.nOpen * (l.leafB + 96 * rem)`). -/
def schedAlignOk4 (L : List Lev4) : List Item4 → Bool → Option ℕ → Bool
  | [], _, _ => true
  | .E _ :: r, _, curPos => schedAlignOk4 L r false curPos
  | .K _ :: r, _, curPos => schedAlignOk4 L r false curPos
  | .cap4 _ :: r, bEmpty, curPos => bEmpty && schedAlignOk4 L r true curPos
  | .G _ :: r, _, curPos => schedAlignOk4 L r true curPos
  | .D 0 :: r, bEmpty, curPos => schedAlignOk4 L r bEmpty curPos
  | .D (_ + 1) :: r, _, curPos => schedAlignOk4 L r true curPos
  | .B :: r, _, curPos => schedAlignOk4 L r true curPos
  | .pos i _ :: r, _, _ => decide (i < L.length) && schedAlignOk4 L r true (some i)
  | .open4 i :: r, bEmpty, curPos => bEmpty && (curPos == some i) && schedAlignOk4 L r true curPos

theorem schedAlignOk4_leaf : schedAlignOk4 PLeaf4_t8.levels schedLeaf4_t8 true none = true := by decide +kernel
theorem schedAlignOk4_pure : schedAlignOk4 levsPure4_t7 schedPure4_t7 true none = true := by decide +kernel

theorem endOff4_leaf : endOff4 PLeaf4_t8.levels schedLeaf4_t8 (hdrLen4 43) = pzLeaf4 := by decide +kernel
theorem endOff4_pure : endOff4 levsPure4_t7 schedPure4_t7 (hdrLen4 44) = pzPure4 := by decide +kernel

theorem capsAux4_leaf : capsAux4 PLeaf4_t8.levels schedLeaf4_t8 (hdrLen4 43) =
    [(824, 22, 6, 768), (53200, 20, 6, 512)] := by decide +kernel

theorem capsAux4_pure : capsAux4 levsPure4_t7 schedPure4_t7 (hdrLen4 44) =
    [(840, 22, 6, 784), (19120, 20, 6, 512)] := by decide +kernel

/-- Exact match between an `NV4` transcript entry and a `Src4` specification entry. -/
def NV4MatchesSrc4 (fsQ : Proof → ℕ → Digest → ByteArray) (π : Proof) (L : Log) : NV4 → Src4 → Prop
  | .rd o w, .rd o' w' => o = o' ∧ w = w'
  | .draw a, .smp p => fmAns (fsQ π) zeroDL L p = some a
  | .cap4 i co ht lb, .cap i' co' ht' lb' => i = i' ∧ co = co' ∧ ht = ht' ∧ lb = lb'
  | .rows4 i _ _ _, .open4 i' => i = i'
  | _, _ => False

/-- Direct match between a `Src4` entry and a `VerifierProgram` history event `Ev`. -/
def EvSrc4 (fsQ : Proof → ℕ → Digest → ByteArray) (π : Proof) (L : Log) : Src4 → Ev → Prop
  | .rd o w, .read e => e = eOfBytes (((Lvm.Replay.bl π).drop o).take w)
  | .smp p, .sample c => ∃ a, fmAns (fsQ π) zeroDL L p = some a ∧ c = Lvm.FS.chalOf a
  | .cap _ _ ht lb, .commit ht' wd' _ => ht' = ht ∧ wd' = lb / 8
  | .open4 _, .query _ => True
  | _, _ => False

private theorem forall₂_append4 {α β : Type} {R : α → β → Prop} {l₁ l₂ : List α} {r₁ r₂ : List β}
    (h1 : List.Forall₂ R l₁ r₁) (h2 : List.Forall₂ R l₂ r₂) : List.Forall₂ R (l₁ ++ l₂) (r₁ ++ r₂) := by
  induction h1 with
  | nil => exact h2
  | cons ha _ ih => exact List.Forall₂.cons ha ih

private theorem forall₂_getElem4 {α β : Type} {R : α → β → Prop} {l : List α} {r : List β}
    (h : List.Forall₂ R l r) : ∀ i (hi1 : i < l.length) (hi2 : i < r.length), R l[i] r[i] := by
  induction h with
  | nil => intro i hi1 _; exact absurd hi1 (Nat.not_lt_zero _)
  | cons hab _ ih =>
    intro i hi1 hi2
    cases i with
    | zero => exact hab
    | succ i => exact ih i (by simpa using hi1) (by simpa using hi2)

private theorem range_succ_cons (n : ℕ) : List.range (n + 1) = 0 :: (List.range n).map (· + 1) :=
  List.range_succ_eq_map

theorem evSrc4_of_matches {fsQ : Proof → ℕ → Digest → ByteArray} {π : Proof} {L : Log}
    {h : List Ev} {acc : List NV4} {srcs : List Src4}
    (h1 : List.Forall₂ (EvMatchesNV4 π) h acc)
    (h2 : List.Forall₂ (NV4MatchesSrc4 fsQ π L) acc srcs) :
    List.Forall₂ (EvSrc4 fsQ π L) srcs h := by
  induction h1 generalizing srcs with
  | nil => cases h2; exact List.Forall₂.nil
  | @cons e nv _ _ he _ ih =>
    cases h2 with
    | @cons _ s _ _ hs h2' =>
      refine List.Forall₂.cons ?_ (ih h2')
      cases e <;> cases nv <;> cases s <;>
        simp only [EvMatchesNV4, NV4MatchesSrc4, EvSrc4] at he hs ⊢ <;>
        try exact False.elim he <;> try exact False.elim hs
      · rcases hs with ⟨rfl, rfl⟩; exact he
      · exact ⟨_, hs, he⟩
      · rcases hs with ⟨_, _, rfl, rfl⟩; exact he

private theorem extract_append_adjacent (π : ByteArray) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ π.size) :
    π.extract a b ++ π.extract b c = π.extract a c := by
  apply ByteArray.ext
  simp only [ByteArray.data_append, ByteArray.data_extract]
  have h1 : b ≤ π.data.size := Nat.le_trans hbc hc
  have h2 : c ≤ π.data.size := hc
  apply Array.ext
  · simp only [Array.size_append, Array.size_extract]; omega
  · intro i hi1 hi2
    simp only [Array.size_append, Array.size_extract] at hi1 hi2
    by_cases hlt : i < b - a
    · rw [Array.getElem_append_left (by simp only [Array.size_extract]; omega),
        Array.getElem_extract, Array.getElem_extract]
    · rw [Array.getElem_append_right (by simp only [Array.size_extract]; omega),
        Array.getElem_extract, Array.getElem_extract]
      simp only [Array.size_extract]
      congr 1; omega

private theorem posList_length (ht : ℕ) : ∀ (c N : ℕ), (Lvm6.V.posList ht c N).length = c
  | 0, _ => rfl
  | c + 1, N => by simp [Lvm6.V.posList, posList_length ht c]

private theorem addPs_length (ht c : ℕ) (ps : List ℕ) (N : ℕ) :
    (Lvm6.V.addPs ht c ps N).length = ps.length + c := by
  simp [Lvm6.V.addPs, posList_length]

private theorem cnts4_sum (l : Lev4) (hper : 0 < l.per) : (cnts4 l).sum = l.nOpen := by
  unfold cnts4 Lev4.draws
  set q := (l.nOpen + l.per - 1) / l.per
  have hgen : ∀ k : ℕ, ((List.range k).map fun j => min l.per (l.nOpen - j * l.per)).sum = min l.nOpen (k * l.per) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ih]
      rw [Nat.succ_mul]
      omega
  rw [hgen]
  have h1 : q * l.per + (l.nOpen + l.per - 1) % l.per = l.nOpen + l.per - 1 := by
    have := Nat.div_add_mod (l.nOpen + l.per - 1) l.per
    rwa [Nat.mul_comm] at this
  have h2 : (l.nOpen + l.per - 1) % l.per < l.per := Nat.mod_lt _ hper
  have hge : l.nOpen ≤ q * l.per := by omega
  exact min_eq_left (le_trans hge (Nat.mul_le_mul_right _ (le_max_right 1 q)))

private theorem climbN4W_off_le {L : Log} (π : ByteArray) :
    ∀ (rem : ℕ) (d : Digest) (q off : ℕ) (k : Digest → ℕ → OProg Bool),
      off ≤ π.size →
      (climbN4W π rem d q off k).runLog L = some true →
      ∃ top off', off' = off + 96 * rem ∧ off' ≤ π.size ∧ (k top off').runLog L = some true
  | 0, d, _, off, k, hoff, hr => ⟨d, off, by simp, hoff, hr⟩
  | rem + 1, d, q, off, k, _, hr => by
    unfold climbN4W at hr
    split at hr
    · simp [OProg.runLog] at hr
    · rename_i hge
      simp only [OProg.runLog] at hr
      cases hf : L.find? (fun e => decide (e.1 = nodeQuery4W (q % 4) d
          (Lvm.digestAt π off) (Lvm.digestAt π (off + 32)) (Lvm.digestAt π (off + 64)))) with
      | none => simp [hf] at hr
      | some e =>
        rw [hf] at hr
        obtain ⟨top, off', heq, hle, hk⟩ := climbN4W_off_le π rem e.2 (q / 4) (off + 96) k (by omega) hr
        exact ⟨top, off', by omega, hle, hk⟩

private theorem openN4W_off_le {L : Log} (π : ByteArray) (co ht lv lb : ℕ) :
    ∀ (ps : List ℕ) (off : ℕ) (k : ℕ → List ℕ → OProg Bool),
      off ≤ π.size →
      (openN4W π co ht lv lb ps off k).runLog L = some true →
      ∃ off' os, off' = off + ps.length * (lb + 96 * ((ht - lv) / 2)) ∧ off' ≤ π.size ∧ (k off' os).runLog L = some true
  | [], off, k, hoff, hr => ⟨off, [], by simp, hoff, hr⟩
  | p :: ps, off, k, _, hr => by
    unfold openN4W at hr
    split at hr
    · simp [OProg.runLog] at hr
    · rename_i hge
      simp only [OProg.runLog] at hr
      cases hf : L.find? (fun e => decide (e.1 = π.extract off (off + lb))) with
      | none => simp [hf] at hr
      | some e =>
        rw [hf] at hr
        obtain ⟨top, off1, heq1, hle1, hk1⟩ :=
          climbN4W_off_le π ((ht - lv) / 2) e.2 (p % 2 ^ ht) (off + lb) _ (by omega) hr
        split at hk1
        · obtain ⟨off2, os2, heq2, hle2, hk2⟩ := openN4W_off_le π co ht lv lb ps off1 _ hle1 hk1
          refine ⟨off2, off :: os2, ?_, hle2, hk2⟩
          rw [heq2, heq1, List.length_cons, Nat.succ_mul]
          ring
        · simp [OProg.runLog] at hk1

private theorem extract_empty_eq (π : ByteArray) (o : ℕ) : π.extract o o = ByteArray.empty := by
  apply ByteArray.ext; simp [ByteArray.data_extract, Array.extract_empty]

private theorem fmAns_succ_of_find {T : ℕ → Digest → ByteArray} {st₀ : Digest} {L : Log} {p : ℕ}
    {st : Digest} {e : ByteArray × Digest}
    (hp : fmAns T st₀ L p = some st)
    (hf : L.find? (fun x => decide (x.1 = T (p + 1) st)) = some e) :
    fmAns T st₀ L (p + 1) = some e.2 := by
  simp only [fmAns, hp, Option.bind_some, Option.map_eq_some_iff]
  exact ⟨e, hf, rfl⟩

/-- Walk alignment state: exact correspondence between `walk4` runtime state `ns`, static
`msgsAux4`/`srcsAux4`/`capsAux4`/`endOff4`, and `fmAns`. -/
private structure AlignSt4 (fsQ : Proof → ℕ → Digest → ByteArray) (msgs : List (ℕ × ℕ))
    (π : Proof) (L : Log) (levs : List Lev4) (sched : List Item4)
    (o b p : ℕ) (bEmpty : Bool) (curPos : Option ℕ) (ns : NS4) : Prop where
  hoff : ns.off = o
  hle : o ≤ π.size
  hbo : b ≤ o
  hbuf : ns.buf = π.extract (o - b) o
  hbE : bEmpty = true → b = 0
  hst : fmAns (fsQ π) zeroDL L p = some ns.st
  hmsgs : msgs.drop p = msgsAux4 levs sched o b
  hpos : ∀ i, curPos = some i → ns.ps.length = (levs.getD i default).nOpen

private theorem repRd_align
    {π : Proof} {L : Log} (w : ℕ) :
    ∀ (m o b : ℕ) (ns : NS4) (k : NS4 → OProg Bool),
      ns.off = o → o ≤ π.size → b ≤ o → ns.buf = π.extract (o - b) o →
      (repStep4 (rdStep4 π w) m ns k).runLog L = some true →
      ∃ ns', (k ns').runLog L = some true ∧
        ns'.off = o + w * m ∧ ns'.off ≤ π.size ∧
        ns'.buf = π.extract (o + w * m - (b + w * m)) (o + w * m) ∧
        ns'.st = ns.st ∧ ns'.ps = ns.ps ∧ ns'.caps = ns.caps ∧
        ns'.acc.reverse = ns.acc.reverse ++ (List.range m).map (fun j => NV4.rd (o + w * j) w)
  | 0, o, b, ns, k, ho, hle, _, hbuf, hr =>
    ⟨ns, hr, by simp [ho], by omega, by simpa using hbuf, rfl, rfl, rfl, by simp⟩
  | m + 1, o, b, ns, k, ho, hle, hbo, hbuf, hr => by
    unfold repStep4 rdStep4 at hr
    split at hr
    · simp [OProg.runLog] at hr
    · rename_i hge
      let ns1 : NS4 := ⟨ns.off + w, ns.buf ++ π.extract ns.off (ns.off + w), ns.st, ns.caps, ns.ps,
        .rd ns.off w :: ns.acc⟩
      have hbuf1 : ns1.buf = π.extract (o + w - (b + w)) (o + w) := by
        simp only [ns1, hbuf, ho, show o + w - (b + w) = o - b by omega]
        exact extract_append_adjacent π (by omega) (by omega) (by omega)
      obtain ⟨ns', hk', ho', hle', hbuf', hst', hps', hcaps', hacc'⟩ :=
        repRd_align w m (o + w) (b + w) ns1 k (by simp [ns1, ho]) (by omega) (by omega) hbuf1 hr
      have h1 : o + w + w * m = o + w * (m + 1) := by ring
      have h2 : b + w + w * m = b + w * (m + 1) := by ring
      refine ⟨ns', hk', by rw [ho', h1], hle', by rwa [h1, h2] at hbuf', hst', hps', hcaps', ?_⟩
      rw [hacc']; simp only [ns1, ho, List.reverse_cons, List.append_assoc, List.singleton_append]
      congr 1
      rw [range_succ_cons, List.map_cons, List.map_map]
      congr 1
      refine List.map_congr_left fun j _ => ?_
      simp only [Function.comp_def]; congr 1; ring

private theorem draw_align {fsQ : Proof → ℕ → Digest → ByteArray} {msgs : List (ℕ × ℕ)}
    {π : Proof} {L : Log}
    (hfsQ : ∀ p ≥ 1, ∀ a, fsQ π p a = Lvm.digestBytes a ++
      π.extract (msgs.getD (p - 1) (0, 0)).1 ((msgs.getD (p - 1) (0, 0)).1 + (msgs.getD (p - 1) (0, 0)).2))
    {chk : ℕ → Bool} {upd : List ℕ → ℕ → List ℕ} {o b p : ℕ} {restM : List (ℕ × ℕ)} {ns : NS4}
    {k : NS4 → OProg Bool}
    (ho : ns.off = o) (hle : o ≤ π.size) (hbo : b ≤ o) (hbuf : ns.buf = π.extract (o - b) o)
    (hst : fmAns (fsQ π) zeroDL L p = some ns.st)
    (hmsgs : msgs.drop p = (o - b, b) :: restM)
    (hr : (drawStep4 chk upd ns k).runLog L = some true) :
    ∃ a ns', (k ns').runLog L = some true ∧
      fmAns (fsQ π) zeroDL L (p + 1) = some a ∧
      ns'.off = o ∧ ns'.buf = ByteArray.empty ∧ ns'.st = a ∧
      ns'.ps = upd ns.ps (Lvm.answerBits a) ∧ ns'.caps = ns.caps ∧
      ns'.acc.reverse = ns.acc.reverse ++ [.draw a] ∧
      msgs.drop (p + 1) = restM := by
  unfold drawStep4 at hr; split at hr
  · simp only [OProg.runLog] at hr
    cases hf : L.find? (fun e => decide (e.1 = Lvm.digestBytes ns.st ++ ns.buf)) with
    | none => simp [hf] at hr
    | some e =>
      rw [hf] at hr; simp only [Option.bind_some] at hr
      split at hr
      · have hget : msgs.getD p (0, 0) = (o - b, b) := by
          rw [List.getD_eq_getElem?_getD, ← List.head?_drop, hmsgs]; rfl
        have hqEq : fsQ π (p + 1) ns.st = Lvm.digestBytes ns.st ++ ns.buf := by
          rw [hfsQ (p + 1) (by omega), Nat.add_sub_cancel, hget, hbuf, show o - b + b = o by omega]
        have hf' : L.find? (fun x => decide (x.1 = fsQ π (p + 1) ns.st)) = some e := by
          rwa [hqEq]
        have hfm := fmAns_succ_of_find hst hf'
        have hdrop : msgs.drop (p + 1) = restM := by
          rw [← List.tail_drop, hmsgs]; rfl
        exact ⟨e.2, _, hr, hfm, ho, rfl, rfl, rfl, rfl, by simp, hdrop⟩
      · simp [OProg.runLog] at hr
  · simp [OProg.runLog] at hr

private theorem repDraw_align {fsQ : Proof → ℕ → Digest → ByteArray} {msgs : List (ℕ × ℕ)}
    {π : Proof} {L : Log}
    (hfsQ : ∀ p ≥ 1, ∀ a, fsQ π p a = Lvm.digestBytes a ++
      π.extract (msgs.getD (p - 1) (0, 0)).1 ((msgs.getD (p - 1) (0, 0)).1 + (msgs.getD (p - 1) (0, 0)).2)) :
    ∀ (m o p : ℕ) (restM : List (ℕ × ℕ)) (ns : NS4) (k : NS4 → OProg Bool),
      ns.off = o → o ≤ π.size → ns.buf = ByteArray.empty →
      fmAns (fsQ π) zeroDL L p = some ns.st →
      msgs.drop p = List.replicate m (o, 0) ++ restM →
      (repStep4 (drawStep4 Lvm6.V.tt Lvm6.V.keepPs) m ns k).runLog L = some true →
      ∃ ns' evs, (k ns').runLog L = some true ∧
        fmAns (fsQ π) zeroDL L (p + m) = some ns'.st ∧
        ns'.off = o ∧ ns'.buf = ByteArray.empty ∧ ns'.ps = ns.ps ∧ ns'.caps = ns.caps ∧
        ns'.acc.reverse = ns.acc.reverse ++ evs ∧
        List.Forall₂ (NV4MatchesSrc4 fsQ π L) evs ((List.range m).map fun j => .smp (p + 1 + j)) ∧
        msgs.drop (p + m) = restM
  | 0, o, p, restM, ns, k, ho, _, hbuf, hst, hmsgs, hr =>
    ⟨ns, [], hr, by simpa using hst, ho, hbuf, rfl, rfl, by simp, .nil, by simpa using hmsgs⟩
  | m + 1, o, p, restM, ns, k, ho, hle, hbuf, hst, hmsgs, hr => by
    unfold repStep4 at hr
    have hbuf' : ns.buf = π.extract (o - 0) o := by rw [Nat.sub_zero, extract_empty_eq, hbuf]
    have hmsgs' : msgs.drop p = (o - 0, 0) :: (List.replicate m (o, 0) ++ restM) := by
      simpa [List.replicate_succ] using hmsgs
    obtain ⟨a, ns1, hr1, hfm1, ho1, hbuf1, hst1, hps1, hcaps1, hacc1, hdrop1⟩ :=
      draw_align hfsQ ho hle (Nat.zero_le o) hbuf' hst hmsgs' hr
    obtain ⟨ns', evs, hk', hfm', ho', hbuf', hps', hcaps', hacc', hfor', hdrop'⟩ :=
      repDraw_align hfsQ m o (p + 1) restM ns1 k ho1 hle hbuf1 (hst1 ▸ hfm1) hdrop1 hr1
    refine ⟨ns', .draw a :: evs, hk', by rwa [show p + (m + 1) = p + 1 + m by omega],
      ho', hbuf', hps'.trans hps1, hcaps'.trans hcaps1,
      by rw [hacc', hacc1, List.append_assoc]; rfl, ?_, by rwa [show p + (m + 1) = p + 1 + m by omega]⟩
    rw [range_succ_cons, List.map_cons, List.map_map]
    refine List.Forall₂.cons hfm1 ?_
    simpa [Function.comp_def, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hfor'

private theorem posRest_align {fsQ : Proof → ℕ → Digest → ByteArray} {msgs : List (ℕ × ℕ)}
    {π : Proof} {L : Log} (ht : ℕ)
    (hfsQ : ∀ p ≥ 1, ∀ a, fsQ π p a = Lvm.digestBytes a ++
      π.extract (msgs.getD (p - 1) (0, 0)).1 ((msgs.getD (p - 1) (0, 0)).1 + (msgs.getD (p - 1) (0, 0)).2)) :
    ∀ (cs : List ℕ) (o p : ℕ) (restM : List (ℕ × ℕ)) (ns : NS4) (k : NS4 → OProg Bool),
      ns.off = o → o ≤ π.size → ns.buf = ByteArray.empty →
      fmAns (fsQ π) zeroDL L p = some ns.st →
      msgs.drop p = List.replicate cs.length (o, 0) ++ restM →
      (posRest4 π ht cs ns k).runLog L = some true →
      ∃ ns' evs, (k ns').runLog L = some true ∧
        fmAns (fsQ π) zeroDL L (p + cs.length) = some ns'.st ∧
        ns'.off = o ∧ ns'.buf = ByteArray.empty ∧ ns'.ps.length = ns.ps.length + cs.sum ∧ ns'.caps = ns.caps ∧
        ns'.acc.reverse = ns.acc.reverse ++ evs ∧
        List.Forall₂ (NV4MatchesSrc4 fsQ π L) evs ((List.range cs.length).map fun j => .smp (p + 1 + j)) ∧
        msgs.drop (p + cs.length) = restM
  | [], o, p, restM, ns, k, ho, _, hbuf, hst, hmsgs, hr =>
    ⟨ns, [], hr, by simpa using hst, ho, hbuf, by simp, rfl, by simp, .nil, by simpa using hmsgs⟩
  | c :: cs, o, p, restM, ns, k, ho, hle, hbuf, hst, hmsgs, hr => by
    unfold posRest4 at hr; split at hr
    · simp only [OProg.runLog] at hr
      cases hf : L.find? (fun e => decide (e.1 = Lvm.digestBytes ns.st ++ ns.buf)) with
      | none => simp [hf] at hr
      | some e =>
        rw [hf] at hr; simp only [Option.bind_some] at hr
        have hmsgs' : msgs.drop p = (o, 0) :: (List.replicate cs.length (o, 0) ++ restM) := by
          simpa [List.length_cons, List.replicate_succ] using hmsgs
        have hget : msgs.getD p (0, 0) = (o, 0) := by
          rw [List.getD_eq_getElem?_getD, ← List.head?_drop, hmsgs']; rfl
        have hqEq : fsQ π (p + 1) ns.st = Lvm.digestBytes ns.st ++ ns.buf := by
          rw [hfsQ (p + 1) (by omega), Nat.add_sub_cancel, hget, hbuf, Nat.add_zero, extract_empty_eq]
        have hfm1 := fmAns_succ_of_find hst (by rwa [hqEq])
        have hdrop1 : msgs.drop (p + 1) = List.replicate cs.length (o, 0) ++ restM := by
          rw [← List.tail_drop, hmsgs']; rfl
        let ns1 : NS4 := ⟨ns.off, ByteArray.empty, e.2, ns.caps,
          Lvm6.V.addPs ht c ns.ps (Lvm.answerBits e.2), .draw e.2 :: ns.acc⟩
        obtain ⟨ns', evs, hk', hfm', ho', hbuf', hps', hcaps', hacc', hfor', hdrop'⟩ :=
          posRest_align ht hfsQ cs o (p + 1) restM ns1 k ho hle rfl hfm1 hdrop1 hr
        refine ⟨ns', .draw e.2 :: evs, hk', by rwa [show p + (c :: cs).length = p + 1 + cs.length by simp; omega],
          ho', hbuf', ?_, hcaps', by rw [hacc']; simp [ns1], ?_,
          by rwa [show p + (c :: cs).length = p + 1 + cs.length by simp; omega]⟩
        · rw [hps']; simp [ns1, addPs_length]; omega
        · rw [List.length_cons, range_succ_cons, List.map_cons, List.map_map]
          refine List.Forall₂.cons hfm1 ?_
          simpa [Function.comp_def, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hfor'
    · simp [OProg.runLog] at hr

private theorem absorbCap4_align {fsQ : Proof → ℕ → Digest → ByteArray} {msgs : List (ℕ × ℕ)}
    {π : Proof} {L : Log}
    (hfsQ : ∀ p ≥ 1, ∀ a, fsQ π p a = Lvm.digestBytes a ++
      π.extract (msgs.getD (p - 1) (0, 0)).1 ((msgs.getD (p - 1) (0, 0)).1 + (msgs.getD (p - 1) (0, 0)).2)) :
    ∀ (rem o p : ℕ) (restM : List (ℕ × ℕ)) (st : Digest) (k : Digest → ℕ → OProg Bool),
      o ≤ π.size →
      fmAns (fsQ π) zeroDL L p = some st →
      msgs.drop p = ((List.range rem).map fun j => (o + 512 * j, 512)) ++ restM →
      (absorbCapChunks4 π rem st o k).runLog L = some true →
      ∃ st', (k st' (o + 512 * rem)).runLog L = some true ∧
        o + 512 * rem ≤ π.size ∧
        fmAns (fsQ π) zeroDL L (p + rem) = some st' ∧
        msgs.drop (p + rem) = restM
  | 0, o, p, restM, st, k, hle, hst, hmsgs, hr =>
    ⟨st, by simpa [absorbCapChunks4] using hr, by omega, by simpa using hst, by simpa using hmsgs⟩
  | rem + 1, o, p, restM, st, k, hle, hst, hmsgs, hr => by
    unfold absorbCapChunks4 at hr; dsimp only at hr
    split at hr
    · simp [OProg.runLog] at hr
    · rename_i hge
      simp only [OProg.runLog] at hr
      cases hf : L.find? (fun e => decide (e.1 = capChunkQuery4 st (π.extract o (o + 32 * capChunkRoots4)))) with
      | none => simp [hf] at hr
      | some e =>
        rw [hf] at hr; simp only [Option.bind_some] at hr
        have hch : 32 * capChunkRoots4 = 512 := rfl
        have hmsgs' : msgs.drop p = (o, 512) :: (((List.range rem).map fun j => (o + 512 + 512 * j, 512)) ++ restM) := by
          rw [range_succ_cons, List.map_cons, List.map_map, List.cons_append] at hmsgs
          rw [hmsgs]
          congr 2
          refine List.map_congr_left fun j _ => ?_
          simp only [Function.comp_def]
          congr 1; omega
        have hget : msgs.getD p (0, 0) = (o, 512) := by
          rw [List.getD_eq_getElem?_getD, ← List.head?_drop, hmsgs']; rfl
        have hqEq : fsQ π (p + 1) st = capChunkQuery4 st (π.extract o (o + 32 * capChunkRoots4)) := by
          rw [hfsQ (p + 1) (by omega), Nat.add_sub_cancel, hget, hch]; rfl
        have hfm1 := fmAns_succ_of_find hst (by rwa [hqEq])
        have hdrop1 : msgs.drop (p + 1) = ((List.range rem).map fun j => (o + 512 + 512 * j, 512)) ++ restM := by
          rw [← List.tail_drop, hmsgs']; rfl
        obtain ⟨st', hk', hle', hfm', hdrop'⟩ :=
          absorbCap4_align hfsQ rem (o + 512) (p + 1) restM e.2 k (by omega) hfm1 hdrop1 (by simpa [hch] using hr)
        have h512 : o + 512 + 512 * rem = o + 512 * (rem + 1) := by ring
        refine ⟨st', by rwa [h512] at hk', by omega,
          by rwa [show p + (rem + 1) = p + 1 + rem by omega],
          by rwa [show p + (rem + 1) = p + 1 + rem by omega]⟩

/-- **Full schedule alignment theorem (`walk4_align`)**: every accepting `walk4` run along an aligned
schedule produces exact `endOff4`, exact `capsAux4`, and `List.Forall₂ (NV4MatchesSrc4 fsQ π L)` against `srcsAux4`! -/
theorem walk4_align {fsQ : Proof → ℕ → Digest → ByteArray} {msgs : List (ℕ × ℕ)}
    {π : Proof} {L : Log} {levs : List Lev4}
    (hfsQ : ∀ p ≥ 1, ∀ a, fsQ π p a = Lvm.digestBytes a ++
      π.extract (msgs.getD (p - 1) (0, 0)).1 ((msgs.getD (p - 1) (0, 0)).1 + (msgs.getD (p - 1) (0, 0)).2))
    (hlevs : ∀ l ∈ levs, 0 < l.per ∧ l.lv = capLog4) :
    ∀ (sched : List Item4) (o b p : ℕ) (bEmpty : Bool) (curPos : Option ℕ) (ns : NS4) (k : NS4 → OProg Bool),
      schedAlignOk4 levs sched bEmpty curPos = true →
      AlignSt4 fsQ msgs π L levs sched o b p bEmpty curPos ns →
      (walk4 π levs sched ns k).runLog L = some true →
      ∃ ns' evs, (k ns').runLog L = some true ∧
        ns'.off = endOff4 levs sched o ∧ ns'.off ≤ π.size ∧
        ns'.caps = ns.caps ++ capsAux4 levs sched o ∧
        ns'.acc.reverse = ns.acc.reverse ++ evs ∧
        List.Forall₂ (NV4MatchesSrc4 fsQ π L) evs (srcsAux4 levs sched o p)
  | [], o, _, _, _, _, ns, k, _, hA, hr =>
    ⟨ns, [], hr, hA.hoff, hA.hoff ▸ hA.hle, by simp [capsAux4], by simp, .nil⟩
  | it :: rest, o, b, p, bEmpty, curPos, ns, k, hal, hA, hr => by
    unfold walk4 at hr
    have hboA := hA.hbo
    have hleA := hA.hle
    have hoffA := hA.hoff
    cases it with
    | E m =>
      obtain ⟨ns1, hr1, ho1, hle1, hbuf1, hst1, hps1, hcaps1, hacc1⟩ :=
        repRd_align 16 m o b ns _ hA.hoff hA.hle hA.hbo hA.hbuf hr
      have hA1 : AlignSt4 fsQ msgs π L levs rest (o + 16 * m) (b + 16 * m) p false curPos ns1 :=
        ⟨ho1, ho1 ▸ hle1, by omega, hbuf1, (fun h => by cases h), hst1 ▸ hA.hst, hA.hmsgs,
         fun i hi => by rw [hps1]; exact hA.hpos i hi⟩
      obtain ⟨ns', evs, hk', ho', hle', hcaps', hacc', hfor'⟩ :=
        walk4_align hfsQ hlevs rest (o + 16 * m) (b + 16 * m) p false curPos ns1 k hal hA1 hr1
      refine ⟨ns', ((List.range m).map fun j => .rd (o + 16 * j) 16) ++ evs, hk', ho', hle',
        by rw [hcaps', hcaps1]; rfl, by rw [hacc', hacc1, List.append_assoc], ?_⟩
      refine forall₂_append4 ?_ hfor'
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact List.forall₂_iff_get.mpr ⟨rfl, fun _ _ _ => ⟨rfl, rfl⟩⟩
    | K m =>
      obtain ⟨ns1, hr1, ho1, hle1, hbuf1, hst1, hps1, hcaps1, hacc1⟩ :=
        repRd_align 8 m o b ns _ hA.hoff hA.hle hA.hbo hA.hbuf hr
      have hA1 : AlignSt4 fsQ msgs π L levs rest (o + 8 * m) (b + 8 * m) p false curPos ns1 :=
        ⟨ho1, ho1 ▸ hle1, by omega, hbuf1, (fun h => by cases h), hst1 ▸ hA.hst, hA.hmsgs,
         fun i hi => by rw [hps1]; exact hA.hpos i hi⟩
      obtain ⟨ns', evs, hk', ho', hle', hcaps', hacc', hfor'⟩ :=
        walk4_align hfsQ hlevs rest (o + 8 * m) (b + 8 * m) p false curPos ns1 k hal hA1 hr1
      refine ⟨ns', ((List.range m).map fun j => .rd (o + 8 * j) 8) ++ evs, hk', ho', hle',
        by rw [hcaps', hcaps1]; rfl, by rw [hacc', hacc1, List.append_assoc], ?_⟩
      refine forall₂_append4 ?_ hfor'
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact List.forall₂_iff_get.mpr ⟨rfl, fun _ _ _ => ⟨rfl, rfl⟩⟩
    | cap4 i =>
      simp only [schedAlignOk4, Bool.and_eq_true] at hal
      unfold stepItem4 at hr; dsimp only at hr
      split at hr
      · simp [OProg.runLog] at hr
      · have hmsgs4 : msgs.drop p = ((List.range 4).map fun j => (o + 512 * j, 512)) ++
            msgsAux4 levs rest (o + 2048) 0 := by
          simpa [msgsAux4, List.range_succ, Nat.mul_add] using hA.hmsgs
        have hhr4 : (absorbCapChunks4 π 4 ns.st o fun st' off' =>
            walk4 π levs rest ⟨off', ByteArray.empty, st',
              ns.caps ++ [(o, (levs.getD i default).ht, (levs.getD i default).lv, (levs.getD i default).leafB)],
              ns.ps, .cap4 i o (levs.getD i default).ht (levs.getD i default).leafB :: ns.acc⟩ k).runLog L = some true := by
          dsimp only [capChunkCount4] at hr
          rw [hoffA] at hr
          exact hr
        obtain ⟨st1, hr1, hle1, hfm1, hdrop1⟩ :=
          absorbCap4_align hfsQ 4 o p (msgsAux4 levs rest (o + 2048) 0) ns.st _ hA.hle hA.hst hmsgs4 hhr4
        set l := levs.getD i default
        let ns1 : NS4 := ⟨o + 2048, ByteArray.empty, st1,
          ns.caps ++ [(o, l.ht, l.lv, l.leafB)], ns.ps, .cap4 i o l.ht l.leafB :: ns.acc⟩
        have hA1 : AlignSt4 fsQ msgs π L levs rest (o + 2048) 0 (p + 4) true curPos ns1 :=
          ⟨rfl, by omega, Nat.zero_le _, by rw [Nat.sub_zero, extract_empty_eq], fun _ => rfl,
           hfm1, hdrop1, fun idx hidx => hA.hpos idx hidx⟩
        obtain ⟨ns', evs, hk', ho', hle', hcaps', hacc', hfor'⟩ :=
          walk4_align hfsQ hlevs rest (o + 2048) 0 (p + 4) true curPos ns1 k hal.2 hA1
            (by simpa [ns1, l] using hr1)
        refine ⟨ns', .cap4 i o l.ht l.leafB :: evs, hk', ho', hle',
          by rw [hcaps']; simp only [ns1, capsAux4, List.append_assoc, List.singleton_append]; rfl,
          by rw [hacc']; simp [ns1],
          List.Forall₂.cons ⟨rfl, rfl, rfl, rfl⟩ hfor'⟩
    | G g =>
      unfold stepItem4 rdStep4 at hr; dsimp only at hr
      split at hr
      · simp [OProg.runLog] at hr
      · rename_i hge
        let ns1 : NS4 := ⟨ns.off + 8, ns.buf ++ π.extract ns.off (ns.off + 8), ns.st, ns.caps, ns.ps,
          .rd ns.off 8 :: ns.acc⟩
        have hbuf1 : ns1.buf = π.extract (o + 8 - (b + 8)) (o + 8) := by
          simp only [ns1, hA.hbuf, hA.hoff, show o + 8 - (b + 8) = o - b by omega]
          exact extract_append_adjacent π (by omega) (by omega) (by omega)
        have hmsgs1 : msgs.drop p = (o + 8 - (b + 8), b + 8) :: msgsAux4 levs rest (o + 8) 0 := by
          simpa [msgsAux4, show o + 8 - (b + 8) = o - b by omega] using hA.hmsgs
        obtain ⟨a, ns2, hr2, hfm2, ho2, hbuf2, hst2, hps2, hcaps2, hacc2, hdrop2⟩ :=
          draw_align hfsQ (o := o + 8) (b := b + 8) (by simp [ns1, hA.hoff]) (by omega) (by omega)
            hbuf1 hA.hst hmsgs1 hr
        have hA2 : AlignSt4 fsQ msgs π L levs rest (o + 8) 0 (p + 1) true curPos ns2 :=
          ⟨ho2, by omega, Nat.zero_le _, by rw [Nat.sub_zero, extract_empty_eq, hbuf2], fun _ => rfl,
           hst2 ▸ hfm2, hdrop2, fun i hi => by rw [hps2]; exact hA.hpos i hi⟩
        obtain ⟨ns', evs, hk', ho', hle', hcaps', hacc', hfor'⟩ :=
          walk4_align hfsQ hlevs rest (o + 8) 0 (p + 1) true curPos ns2 k hal hA2 hr2
        refine ⟨ns', .rd o 8 :: .draw a :: evs, hk', ho', hle',
          by rw [hcaps', hcaps2]; rfl,
          by rw [hacc', hacc2]; simp [ns1, hA.hoff],
          List.Forall₂.cons ⟨rfl, rfl⟩ (List.Forall₂.cons hfm2 hfor')⟩
    | D m =>
      cases m with
      | zero =>
        dsimp only [stepItem4, repStep4] at hr
        exact walk4_align hfsQ hlevs rest o b p bEmpty curPos ns k hal
          ⟨hA.hoff, hA.hle, hA.hbo, hA.hbuf, hA.hbE, hA.hst, hA.hmsgs, hA.hpos⟩ hr
      | succ k0 =>
        dsimp only [stepItem4, repStep4] at hr
        obtain ⟨a, ns1, hr1, hfm1, ho1, hbuf1, hst1, hps1, hcaps1, hacc1, hdrop1⟩ :=
          draw_align hfsQ hA.hoff hA.hle hA.hbo hA.hbuf hA.hst hA.hmsgs hr
        obtain ⟨ns2, evs2, hr2, hfm2, ho2, hbuf2, hps2, hcaps2, hacc2, hfor2, hdrop2⟩ :=
          repDraw_align hfsQ k0 o (p + 1) (msgsAux4 levs rest o 0) ns1 _ ho1 hA.hle hbuf1 (hst1 ▸ hfm1) hdrop1 hr1
        have hA2 : AlignSt4 fsQ msgs π L levs rest o 0 (p + k0 + 1) true curPos ns2 :=
          ⟨ho2, hA.hle, Nat.zero_le _, by rw [Nat.sub_zero, extract_empty_eq, hbuf2], fun _ => rfl,
           by rwa [show p + k0 + 1 = p + 1 + k0 by omega],
           by rwa [show p + k0 + 1 = p + 1 + k0 by omega],
           fun i hi => by rw [hps2, hps1]; exact hA.hpos i hi⟩
        obtain ⟨ns', evs, hk', ho', hle', hcaps', hacc', hfor'⟩ :=
          walk4_align hfsQ hlevs rest o 0 (p + k0 + 1) true curPos ns2 k hal hA2 hr2
        refine ⟨ns', .draw a :: evs2 ++ evs, hk', ho', hle',
          by rw [hcaps', hcaps2, hcaps1]; rfl,
          by rw [hacc', hacc2, hacc1]; simp [List.append_assoc], ?_⟩
        simp only [srcsAux4, range_succ_cons, List.map_cons, List.map_map, List.cons_append]
        refine List.Forall₂.cons hfm1 (forall₂_append4 ?_ hfor')
        simpa [Function.comp_def, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hfor2
    | B =>
      unfold stepItem4 at hr
      obtain ⟨a, ns1, hr1, hfm1, ho1, hbuf1, hst1, hps1, hcaps1, hacc1, hdrop1⟩ :=
        draw_align hfsQ hA.hoff hA.hle hA.hbo hA.hbuf hA.hst hA.hmsgs hr
      have hA1 : AlignSt4 fsQ msgs π L levs rest o 0 (p + 1) true curPos ns1 :=
        ⟨ho1, hA.hle, Nat.zero_le _, by rw [Nat.sub_zero, extract_empty_eq, hbuf1], fun _ => rfl,
         hst1 ▸ hfm1, hdrop1, fun i hi => by rw [hps1]; exact hA.hpos i hi⟩
      obtain ⟨ns', evs, hk', ho', hle', hcaps', hacc', hfor'⟩ :=
        walk4_align hfsQ hlevs rest o 0 (p + 1) true curPos ns1 k hal hA1 hr1
      refine ⟨ns', .draw a :: evs, hk', ho', hle',
        by rw [hcaps', hcaps1]; rfl,
        by rw [hacc', hacc1, List.append_assoc]; rfl,
        List.Forall₂.cons hfm1 hfor'⟩
    | pos i g =>
      simp only [schedAlignOk4, Bool.and_eq_true, decide_eq_true_eq] at hal
      unfold stepItem4 rdStep4 at hr; dsimp only at hr
      split at hr
      · simp [OProg.runLog] at hr
      · rename_i hge
        set l := levs.getD i default
        let ns1 : NS4 := ⟨ns.off + 8, ns.buf ++ π.extract ns.off (ns.off + 8), ns.st, ns.caps, [],
          .rd ns.off 8 :: ns.acc⟩
        have hbuf1 : ns1.buf = π.extract (o + 8 - (b + 8)) (o + 8) := by
          simp only [ns1, hA.hbuf, hA.hoff, show o + 8 - (b + 8) = o - b by omega]
          exact extract_append_adjacent π (by omega) (by omega) (by omega)
        have hmsgs1 : msgs.drop p = (o + 8 - (b + 8), b + 8) ::
            (List.replicate (l.draws - 1) (o + 8, 0) ++ msgsAux4 levs rest (o + 8) 0) := by
          simpa [msgsAux4, l, show o + 8 - (b + 8) = o - b by omega] using hA.hmsgs
        obtain ⟨a, ns2, hr2, hfm2, ho2, hbuf2, hst2, hps2, hcaps2, hacc2, hdrop2⟩ :=
          draw_align hfsQ (o := o + 8) (b := b + 8) (by simp [ns1, hA.hoff]) (by omega) (by omega)
            hbuf1 hA.hst hmsgs1 hr
        have htlLen : (cnts4 l).tail.length = l.draws - 1 := by rw [List.length_tail, cnts4_length]
        obtain ⟨ns3, evs3, hr3, hfm3, ho3, hbuf3, hps3, hcaps3, hacc3, hfor3, hdrop3⟩ :=
          posRest_align l.ht hfsQ (cnts4 l).tail (o + 8) (p + 1) (msgsAux4 levs rest (o + 8) 0) ns2 _
            ho2 (by omega) hbuf2 (hst2 ▸ hfm2) (by rwa [htlLen]) hr2
        have hdrawsPos : 0 < l.draws := by unfold Lev4.draws; omega
        have hsumCnt : ((cnts4 l).headD 0) + (cnts4 l).tail.sum = l.nOpen := by
          have hne : (cnts4 l) ≠ [] := by
            intro he; have := cnts4_length l; rw [he] at this; simp at this; omega
          cases hc : cnts4 l with
          | nil => exact absurd hc hne
          | cons hd tl =>
            have hm : l ∈ levs := by simp only [l, List.getD_eq_getElem _ _ hal.1]; exact List.getElem_mem hal.1
            have hper : 0 < l.per := (hlevs l hm).1
            have hs := cnts4_sum l hper
            rw [hc] at hs; simpa using hs
        have hpsLen : ns3.ps.length = l.nOpen := by
          rw [hps3, hps2, addPs_length]; simp only [ns1, List.length_nil, Nat.zero_add]
          simpa [List.headD_eq_head?] using hsumCnt
        have hle8 : o + 8 ≤ π.size := by omega
        have hA3 : AlignSt4 fsQ msgs π L levs rest (o + 8) 0 (p + l.draws) true (some i) ns3 :=
          ⟨ho3, ho3 ▸ hle8, Nat.zero_le _, by rw [Nat.sub_zero, extract_empty_eq, hbuf3], fun _ => rfl,
           by rwa [show p + l.draws = p + 1 + (cnts4 l).tail.length by omega],
           by rwa [show p + l.draws = p + 1 + (cnts4 l).tail.length by omega],
           fun idx hidx => by cases hidx; exact hpsLen⟩
        obtain ⟨ns', evs, hk', ho', hle', hcaps', hacc', hfor'⟩ :=
          walk4_align hfsQ hlevs rest (o + 8) 0 (p + l.draws) true (some i) ns3 k hal.2 hA3 hr3
        refine ⟨ns', .rd o 8 :: .draw a :: evs3 ++ evs, hk', ho', hle',
          by rw [hcaps', hcaps3, hcaps2]; rfl,
          by rw [hacc', hacc3, hacc2]; simp [ns1, hA.hoff, List.append_assoc], ?_⟩
        simp only [srcsAux4]
        refine List.Forall₂.cons ⟨rfl, rfl⟩ ?_
        have hrg : (List.range l.draws).map (fun j => Src4.smp (p + 1 + j)) =
            .smp (p + 1) :: ((List.range (cnts4 l).tail.length).map fun j => .smp (p + 1 + 1 + j)) := by
          have : l.draws = (cnts4 l).tail.length + 1 := by omega
          rw [this, range_succ_cons, List.map_cons, List.map_map]
          congr 1; refine List.map_congr_left fun j _ => ?_; simp [Function.comp_def]; omega
        change List.Forall₂ (NV4MatchesSrc4 fsQ π L) ((NV4.draw a :: evs3) ++ evs)
          (((List.range l.draws).map fun j => Src4.smp (p + 1 + j)) ++
            srcsAux4 levs rest (o + 8) (p + l.draws))
        rw [hrg, List.cons_append, List.cons_append]
        exact List.Forall₂.cons hfm2 (forall₂_append4 hfor3 hfor')
    | open4 i =>
      simp only [schedAlignOk4, Bool.and_eq_true, beq_iff_eq] at hal
      unfold stepItem4 at hr; dsimp only at hr
      cases hc : ns.caps[i]? with
      | none => rw [hc] at hr; simp [OProg.runLog] at hr
      | some cap =>
        rw [hc] at hr; rcases cap with ⟨co, ht, lv, lb⟩; dsimp only at hr
        split at hr
        · rename_i hok
          obtain ⟨_, rfl, rfl, rfl⟩ := hok
          set l := levs.getD i default
          obtain ⟨off1, os1, hoff1, hle1, hr1⟩ :=
            openN4W_off_le π co l.ht l.lv l.leafB ns.ps ns.off _ (hA.hoff ▸ hA.hle) hr
          have hpsLen : ns.ps.length = l.nOpen := hA.hpos i hal.1.2
          have hoff1' : off1 = o + l.nOpen * (l.leafB + 96 * ((l.ht - l.lv) / 2)) := by
            rw [hoff1, hA.hoff, hpsLen]
          let ns1 : NS4 := ⟨off1, ns.buf, ns.st, ns.caps, ns.ps, .rows4 i ns.ps l.leafB os1 :: ns.acc⟩
          have hb0 : b = 0 := hA.hbE hal.1.1
          have hA1 : AlignSt4 fsQ msgs π L levs rest (o + l.nOpen * (l.leafB + 96 * ((l.ht - l.lv) / 2)))
              0 p true curPos ns1 :=
            ⟨hoff1', hoff1' ▸ hle1, Nat.zero_le _, by
               simp only [ns1, hA.hbuf, hb0, Nat.sub_zero, extract_empty_eq],
             fun _ => rfl, hA.hst, by simpa [msgsAux4, hb0, l, List.getD_eq_getElem?_getD] using hA.hmsgs, hA.hpos⟩
          obtain ⟨ns', evs, hk', ho', hle', hcaps', hacc', hfor'⟩ :=
            walk4_align hfsQ hlevs rest _ 0 p true curPos ns1 k hal.2 hA1 hr1
          refine ⟨ns', .rows4 i ns.ps l.leafB os1 :: evs, hk', ho', hle',
            by rw [hcaps']; rfl, by rw [hacc']; simp [ns1],
            List.Forall₂.cons rfl hfor'⟩
        · simp [OProg.runLog] at hr

/-- **Top-level `WalkHist4` alignment**: from `WalkHist4 L π b nsFin h`, proves exact wire size
(`pzLeaf4` if `b = 0`, `pzPure4` if `b ∈ {1, 2}`), exact `commits h`, and `List.Forall₂ (EvSrc4 ...)`! -/
theorem walkHist4_align {L : Log} {π : Proof} {b : ℕ} {nsFin : NS4} {h : List Ev}
    (hbMode : b = 0 ∨ b = 1 ∨ b = 2)
    (h16 : 16 ≤ π.size) (hszHdr : modeHdrLen4 π ≤ π.size) (hbEq : Lvm.u64At π 8 = b)
    (hW : WalkHist4 L π b nsFin h) :
    π.size = (if b = 0 then pzLeaf4 else pzPure4) ∧
    List.Forall₂ (EvSrc4 (if b = 0 then fsQLeaf4 else fsQPure4) π L)
      (if b = 0 then srcsLeaf4 else srcsPure4) h ∧
    commits h = (if b = 0 then
      [(22, 96, word4Of L (π.extract 824 2872) 22 768), (20, 64, word4Of L (π.extract 53200 55248) 20 512)]
    else
      [(22, 98, word4Of L (π.extract 840 2888) 22 784), (20, 64, word4Of L (π.extract 19120 21168) 20 512)]) := by
  obtain ⟨⟨e0, e1, hq0, hst, hdet⟩, hleFin, hEvAcc, hComLen, hCapEq⟩ := hW
  have hml : modeHdrLen4 π = if b = 0 then hdrLen4 43 else hdrLen4 44 := by
    unfold modeHdrLen4; rw [hbEq]; split_ifs with h0 h1 <;> simp_all
  classical
  have hrun : (walk4 π (if b == 0 then PLeaf4_t8.levels else levsPure4_t7)
      (if b == 0 then schedLeaf4_t8 else schedPure4_t7)
      ⟨modeHdrLen4 π, ByteArray.empty, e1.2, [], [], []⟩
      (fun ns => .ret (decide (ns = nsFin)))).runLog L = some true := by
    rw [hdet]; simp [OProg.runLog]
  by_cases hb0 : b = 0
  · subst hb0
    simp only [↓reduceIte, beq_self_eq_true] at hrun hml ⊢
    have hfm0 : fmAns (fsQLeaf4 π) zeroDL L 0 = some e0.2 := by
      simp only [fmAns, fsQLeaf4, ↓reduceIte, ← q0Inner4_eq_toQ, hq0]; rfl
    have hfm1 : fmAns (fsQLeaf4 π) zeroDL L 1 = some e1.2 := by
      have hf1 : L.find? (fun x => decide (x.1 = fsQLeaf4 π 1 e0.2)) = some e1 := by
        simpa [fsQLeaf4, msgLeaf4, msgsLeaf4, hml] using hst
      exact fmAns_succ_of_find hfm0 hf1
    have hA0 : AlignSt4 fsQLeaf4 msgsLeaf4 π L PLeaf4_t8.levels schedLeaf4_t8 (hdrLen4 43) 0 1 true none
        ⟨modeHdrLen4 π, ByteArray.empty, e1.2, [], [], []⟩ :=
      ⟨hml, hml ▸ hszHdr, Nat.zero_le _, by rw [Nat.sub_zero, extract_empty_eq], fun _ => rfl,
       hfm1, rfl, fun _ h => by cases h⟩
    obtain ⟨ns', evs, hk', ho', hle', hcaps', hacc', hfor'⟩ :=
      walk4_align (fun p hp a => by simp [fsQLeaf4, msgLeaf4, show p ≠ 0 by omega])
        (fun l hl => by simp [PLeaf4_t8] at hl; rcases hl with rfl | rfl <;> decide)
        schedLeaf4_t8 (hdrLen4 43) 0 1 true none _ _ schedAlignOk4_leaf hA0 hrun
    simp only [OProg.runLog, Option.some.injEq, decide_eq_true_eq] at hk'
    subst hk'
    rw [endOff4_leaf] at ho'
    rw [capsAux4_leaf, List.nil_append] at hcaps'
    have hpiSz : π.size = pzLeaf4 := by omega
    refine ⟨hpiSz, evSrc4_of_matches hEvAcc (by simpa [hacc', srcsLeaf4] using hfor'), ?_⟩
    have hcl2 : (commits h).length = 2 := by rw [hComLen, hcaps']; rfl
    obtain ⟨co0, ht0, lv0, lb0, h0a, _, _, _, h0b⟩ := hCapEq 0 (by rw [hcaps']; decide)
    obtain ⟨co1, ht1, lv1, lb1, h1a, _, _, _, h1b⟩ := hCapEq 1 (by rw [hcaps']; decide)
    rw [hcaps'] at h0a h1a; simp at h0a h1a
    rcases h0a with ⟨rfl, rfl, rfl, rfl⟩; rcases h1a with ⟨rfl, rfl, rfl, rfl⟩
    cases hcm : commits h with
    | nil => simp [hcm] at hcl2
    | cons x0 rest =>
      cases rest with
      | nil => simp [hcm] at hcl2
      | cons x1 rest2 =>
        cases rest2 with
        | cons _ _ => simp [hcm] at hcl2
        | nil =>
          rw [hcm] at h0b h1b; simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at h0b h1b
          rw [h0b, h1b]
  · simp only [hb0, ↓reduceIte, beq_iff_eq] at hrun hml ⊢
    have hfm0 : fmAns (fsQPure4 π) zeroDL L 0 = some e0.2 := by
      simp only [fmAns, fsQPure4, ↓reduceIte, ← q0Inner4_eq_toQ, hq0]; rfl
    have hfm1 : fmAns (fsQPure4 π) zeroDL L 1 = some e1.2 := by
      have hf1 : L.find? (fun x => decide (x.1 = fsQPure4 π 1 e0.2)) = some e1 := by
        simpa [fsQPure4, msgPure4, msgsPure4, hml] using hst
      exact fmAns_succ_of_find hfm0 hf1
    have hA0 : AlignSt4 fsQPure4 msgsPure4 π L levsPure4_t7 schedPure4_t7 (hdrLen4 44) 0 1 true none
        ⟨modeHdrLen4 π, ByteArray.empty, e1.2, [], [], []⟩ :=
      ⟨hml, hml ▸ hszHdr, Nat.zero_le _, by rw [Nat.sub_zero, extract_empty_eq], fun _ => rfl,
       hfm1, rfl, fun _ h => by cases h⟩
    obtain ⟨ns', evs, hk', ho', hle', hcaps', hacc', hfor'⟩ :=
      walk4_align (fun p hp a => by simp [fsQPure4, msgPure4, show p ≠ 0 by omega])
        (fun l hl => by simp [levsPure4_t7] at hl; rcases hl with rfl | rfl <;> decide)
        schedPure4_t7 (hdrLen4 44) 0 1 true none _ _ schedAlignOk4_pure hA0 hrun
    simp only [OProg.runLog, Option.some.injEq, decide_eq_true_eq] at hk'
    subst hk'
    rw [endOff4_pure] at ho'
    rw [capsAux4_pure, List.nil_append] at hcaps'
    have hpiSz : π.size = pzPure4 := by omega
    refine ⟨hpiSz, evSrc4_of_matches hEvAcc (by simpa [hacc', srcsPure4] using hfor'), ?_⟩
    have hcl2 : (commits h).length = 2 := by rw [hComLen, hcaps']; rfl
    obtain ⟨co0, ht0, lv0, lb0, h0a, _, _, _, h0b⟩ := hCapEq 0 (by rw [hcaps']; decide)
    obtain ⟨co1, ht1, lv1, lb1, h1a, _, _, _, h1b⟩ := hCapEq 1 (by rw [hcaps']; decide)
    rw [hcaps'] at h0a h1a; simp at h0a h1a
    rcases h0a with ⟨rfl, rfl, rfl, rfl⟩; rcases h1a with ⟨rfl, rfl, rfl, rfl⟩
    cases hcm : commits h with
    | nil => simp [hcm] at hcl2
    | cons x0 rest =>
      cases rest with
      | nil => simp [hcm] at hcl2
      | cons x1 rest2 =>
        cases rest2 with
        | cons _ _ => simp [hcm] at hcl2
        | nil =>
          rw [hcm] at h0b h1b; simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at h0b h1b
          rw [h0b, h1b]

/-! ## 4. WHIR Opening Segment Indices (`N0 = 4179` Leaf4, `N0 = 1543` Pure4) -/

def N0Leaf4 : ℕ := 4179
def N0Pure4 : ℕ := 1543

private theorem roundPT_len {T : ℕ} {l : List Ev} {r : Rnd E2}
    (h : (roundPT chalE2T T).after l = some (.ret r)) : l.length = 7 := by
  obtain ⟨_, l1, _, rfl, h1, hA⟩ := after_bind_ret h
  obtain ⟨_, rfl, -⟩ := readF_run h1
  obtain ⟨_, l2, _, rfl, h2, hB⟩ := after_bind_ret hA
  obtain ⟨_, rfl, -⟩ := readF_run h2
  obtain ⟨_, l3, _, rfl, h3, hC⟩ := after_bind_ret hB
  obtain ⟨_, rfl, -⟩ := readF_run h3
  obtain ⟨_, l4, _, rfl, h4, hD⟩ := after_bind_ret hC
  obtain ⟨_, rfl, -⟩ := readF_run h4
  obtain ⟨_, l5, _, rfl, h5, hE⟩ := after_bind_ret hD
  obtain ⟨_, _, cs, rfl, hlen, -⟩ := grpT_run h5
  obtain ⟨rfl, _⟩ := after_ret_eq hE
  simp [hlen]

private theorem roundsPT_run4 {T : ℕ} :
    ∀ (n : ℕ) {l : List Ev} {rs : List (Rnd E2)},
      (roundsPT chalE2T T n).after l = some (.ret rs) →
      l.length = 7 * n ∧
      ∀ k < n, ∃ c c' : E, l[7 * k + 5]? = some (.sample c) ∧ l[7 * k + 6]? = some (.sample c') ∧
        (rs.getD k default).α = e2OfE c ∧ (rs.getD k default).β = e2OfE c'
  | 0, l, rs, h => by
    obtain ⟨rfl, _⟩ := after_ret_eq h
    exact ⟨rfl, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
  | n + 1, l, rs, h => by
    obtain ⟨r, l1, l2, rfl, h1, hA⟩ := after_bind_ret h
    obtain ⟨rs', l3, l4, rfl, h3, hB⟩ := after_bind_ret hA
    obtain ⟨rfl, hret⟩ := after_ret_eq hB
    have hrs : rs = r :: rs' := VerifierProgram.ret.inj hret
    subst hrs
    have hl1 := roundPT_len h1
    obtain ⟨c0, c1, hc0, hc1, ha0, hb0⟩ := roundPT_run h1
    obtain ⟨hl3, ihr⟩ := roundsPT_run4 n h3
    refine ⟨by simp [hl1, hl3]; omega, fun k hk => ?_⟩
    cases k with
    | zero =>
      exact ⟨c0, c1, by rw [List.getElem?_append_left (by omega)]; exact hc0,
        by rw [List.getElem?_append_left (by omega)]; exact hc1, ha0, hb0⟩
    | succ k =>
      obtain ⟨c, c', hck, hck', hak, hbk⟩ := ihr k (by omega)
      refine ⟨c, c', ?_, ?_, hak, hbk⟩
      · rw [List.getElem?_append_right (by omega), hl1, show 7 * (k + 1) + 5 - 7 = 7 * k + 5 by omega,
          List.getElem?_append_left (by omega)]; exact hck
      · rw [List.getElem?_append_right (by omega), hl1, show 7 * (k + 1) + 6 - 7 = 7 * k + 6 by omega,
          List.getElem?_append_left (by omega)]; exact hck'

private theorem tailP2_4ary_hi_and_cap {M : MidLvS E2 WtE (2 ^ 22) 7 (2 ^ 20) 5}
    (hnh : M.L.nh = 7) (hko : M.L.ko = 13) (hkq : M.L.kq = 5) (ht : M.L.t = 27)
    (hht : M.ht = 20) (hwd : M.wd = 64) (hi : M.i = 0)
    {rs : List (Rnd E2)} {l : List Ev} {o : TailOut2 E2 M.L.ko M.L.t (2 ^ 22)}
    (h : (tailP2_4ary M.L chalE2T M.ht M.wd M.i M.TQ M.TLam (M.vals rs)).after l = some (.ret o)) :
    l.length = 49 ∧
    (∃ w, l[8]? = some (.commit 20 64 w)) ∧
    ∀ k < 7, ∃ x, l[k]? = some (.read x) ∧ o.hi.getD k 0 = e2OfE x := by
  unfold tailP2_4ary at h
  obtain ⟨hiV, l1, l2, rfl, ha1, hA⟩ := after_bind_ret h
  obtain ⟨_, l3, l4, rfl, ha3, hB⟩ := after_bind_ret hA
  obtain ⟨_, l5, l6, rfl, ha5, hC⟩ := after_bind_ret hB
  obtain ⟨zv, l7, l8, rfl, ha7, hD⟩ := after_bind_ret hC
  obtain ⟨y, l9, l10, rfl, ha9, hE⟩ := after_bind_ret hD
  obtain ⟨y', l11, l12, rfl, ha11, hF⟩ := after_bind_ret hE
  obtain ⟨qv, l13, l14, rfl, ha13, hG⟩ := after_bind_ret hF
  obtain ⟨lv, l15, l16, rfl, ha15, hH⟩ := after_bind_ret hG
  obtain ⟨rows, l17, l18, rfl, ha17, hI⟩ := after_bind_ret hH
  obtain ⟨rfl, hret⟩ := after_ret_eq hI
  have ho : o.hi = hiV := congrArg TailOut2.hi (VerifierProgram.ret.inj hret)
  obtain ⟨hl1, hhi⟩ := readFs_run 7 (hnh ▸ ha1)
  have hl3 : l3.length = 1 := by
    change (VerifierProgram.sampleChallenge >>= fun _ => VerifierProgram.ret ()).after l3 = some (.ret _) at ha3
    obtain ⟨_, ls, lr, rfl, hs, hr⟩ := after_bind_ret ha3
    obtain ⟨rfl, _⟩ := after_ret_eq hr
    unfold VerifierProgram.sampleChallenge at hs
    cases ls with
    | nil => simp [VerifierProgram.after] at hs
    | cons e r =>
      cases e <;> simp [VerifierProgram.after] at hs
      obtain ⟨rfl, _⟩ := after_ret_eq hs; rfl
  have h5 : ∃ w, l5 = [.commit 20 64 w] := by
    rw [hht, hwd] at ha5
    unfold VerifierProgram.readCommitment at ha5
    cases l5 with
    | nil => simp [VerifierProgram.after] at ha5
    | cons e r =>
      cases e <;> simp [VerifierProgram.after] at ha5
      rename_i ht' wd' w
      obtain ⟨⟨rfl, rfl⟩, ha5'⟩ := ha5
      obtain ⟨rfl, _⟩ := after_ret_eq ha5'
      exact ⟨w, rfl⟩
  obtain ⟨w, rfl⟩ := h5
  have hl7 : l7.length = 28 := by
    rw [hko, draws4E2_eq_drawN] at ha7
    obtain ⟨cs, l7', hcs, rfl, ha7'⟩ := drawN_run 28 l7 ha7
    obtain ⟨rfl, _⟩ := after_ret_eq ha7'
    simp [hcs]
  obtain ⟨_, rfl, -⟩ := readF_run ha9
  obtain ⟨_, rfl, -⟩ := readF_run ha11
  obtain ⟨_, _, cs13, rfl, hcs13, -⟩ := grpT_run (hkq ▸ ha13)
  obtain ⟨_, _, cs15, rfl, hcs15, -⟩ := grpT_run ha15
  have hl17 : l17.length = 1 := by
    unfold VerifierProgram.queryOpenings at ha17
    cases l17 with
    | nil => simp [VerifierProgram.after] at ha17
    | cons e r =>
      cases e <;> simp [VerifierProgram.after] at ha17
      obtain ⟨rfl, _⟩ := after_ret_eq ha17; rfl
  refine ⟨by simp [hl1, hl3, hl7, hcs13, hcs15, hl17], ⟨w, ?_⟩, fun k hk => ?_⟩
  · rw [List.getElem?_append_right (by omega), hl1, show 8 - 7 = 1 by decide,
      List.getElem?_append_right (by omega), hl3, show 1 - 1 = 0 by decide,
      List.getElem?_append_left (by simp)]; rfl
  · obtain ⟨x, hxk, hxv⟩ := hhi k hk
    exact ⟨x, by rw [List.getElem?_append_left (by omega)]; exact hxk, by rw [ho]; exact hxv⟩

theorem open4_seg {M : MidLvS E2 WtE (2 ^ 22) 7 (2 ^ 20) 5}
    {cl : StackClaim6} {h : List Ev} {N₀ : ℕ}
    (hnh : M.L.nh = 7) (hko : M.L.ko = 13) (hkq : M.L.kq = 5) (ht : M.L.t = 27)
    (hht : M.ht = 20) (hwd : M.wd = 64) (hi : M.i = 0)
    (hO : OpenSem4 M finLeaf4Std (w₀4 cl) cl.2 (264080 - 7) (commits h) (h.drop N₀)) :
    ∃ (rs0 : List (Rnd E2)) (o0 : TailOut2 E2 M.L.ko M.L.t (2 ^ 22))
      (rs1 : List (Rnd E2)) (sc : List E2) (w1 : LeanVM.Protocol.Compile.Word),
      (h[N₀ + 57]? = some (.commit 20 64 w1)) ∧
      GoodRs M.L.dom (fun t => (M.par t).A) M.L.d 7 M.t₀ rs0 (M.word ((commits h).take (M.i + 1)))
        (WtE.den (w₀4 cl)) cl.2 ∧
      TailFacts2 M.L
        (foldsQ M.L.dom 7 rs0 (M.word ((commits h).take (M.i + 1))))
        (finLeaf4Std.word ((commits h).take (M.i + 2)))
        (WtE.den (wFolds WtE 7 rs0 (w₀4 cl))) (foldsC 7 rs0 cl.2)
        (aOut (fun t => (M.par t).A) (264080 - 7) M.t₀ 7) M.A' o0 ∧
      GoodRs finLeaf4Std.Fv.dom (fun t => (finLeaf4Std.par t).A) finLeaf4Std.Fv.d 5 finLeaf4Std.t₀ rs1
        (finLeaf4Std.word ((commits h).take (finLeaf4Std.i + 1)))
        (WtE.den (M.wGlue (wFolds WtE 7 rs0 (w₀4 cl)) o0))
        (gluedCSum (foldsC 7 rs0 cl.2) o0.y o0.y' o0.lam o0.cSum) ∧
      aOut (fun t => (finLeaf4Std.par t).A) M.A' finLeaf4Std.t₀ 5 ≤
        (LeanVM.Protocol.Whir.AffineCombiner.agree finLeaf4Std.Fv.dom (finLeaf4Std.Fv.fpoly sc)
          (foldsQ finLeaf4Std.Fv.dom 5 rs1 (finLeaf4Std.word ((commits h).take (finLeaf4Std.i + 1))))).card ∧
      (finLeaf4Std.WOK (M.wGlue (wFolds WtE 7 rs0 (w₀4 cl)) o0) →
        WtE.den (wFolds WtE 5 rs1 (M.wGlue (wFolds WtE 7 rs0 (w₀4 cl)) o0))
          (finLeaf4Std.Fv.fpoly sc) =
        foldsC 5 rs1 (gluedCSum (foldsC 7 rs0 cl.2) o0.y o0.y' o0.lam o0.cSum)) ∧
      (∀ k < 7, ∃ c c' : E, h[N₀ + 7 * k + 5]? = some (.sample c) ∧ h[N₀ + 7 * k + 6]? = some (.sample c') ∧
        (rs0.getD k default).α = e2OfE c ∧ (rs0.getD k default).β = e2OfE c') ∧
      (∀ k < 7, ∃ x : E, h[N₀ + 49 + k]? = some (.read x) ∧ o0.hi.getD k 0 = e2OfE x) ∧
      (∀ k < 5, ∃ c c' : E, h[N₀ + 98 + 7 * k + 5]? = some (.sample c) ∧ h[N₀ + 98 + 7 * k + 6]? = some (.sample c') ∧
        (rs1.getD k default).α = e2OfE c ∧ (rs1.getD k default).β = e2OfE c') ∧
      (∀ k < 517, ∃ x : E, h[N₀ + 98 + 35 + k]? = some (.read x) ∧ sc.getD k 0 = e2OfE x) := by
  obtain ⟨rs0, l1, l2, e1, ha1, hG0, o0, l3, l4, e2, ha3, htf0, hfin⟩ := hO
  obtain ⟨rs1, l5, l6, e5, ha5, hG1, sc, l7, l8, e7, ha7, hA1, hC1⟩ := hfin
  obtain ⟨hl1, hrs0⟩ := roundsPT_run4 7 ha1
  obtain ⟨hl3, ⟨w1, hcap1⟩, hhi0⟩ := tailP2_4ary_hi_and_cap hnh hko hkq ht hht hwd hi ha3
  obtain ⟨hl5, hrs1⟩ := roundsPT_run4 5 ha5
  have hnf : finLeaf4Std.Fv.nf = 517 := rfl
  obtain ⟨_, hsc1⟩ := readFs_run 517 (hnf ▸ ha7)
  have hg : ∀ j, h[N₀ + j]? = (l1 ++ (l3 ++ (l5 ++ (l7 ++ l8))))[j]? := fun j => by
    rw [← e7, ← e5, ← e2, ← e1, List.getElem?_drop]
  refine ⟨rs0, o0, rs1, sc, w1, ?_, hG0, htf0, hG1, hA1, hC1, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · rw [hg 57, List.getElem?_append_right (by omega), hl1, show 57 - 49 = 8 by decide,
      List.getElem?_append_left (by omega)]
    exact hcap1
  · obtain ⟨c, c', b1, b2, b3, b4⟩ := hrs0 k hk
    exact ⟨c, c', by rw [show N₀ + 7 * k + 5 = N₀ + (7 * k + 5) by omega, hg, List.getElem?_append_left (by omega)]; exact b1,
      by rw [show N₀ + 7 * k + 6 = N₀ + (7 * k + 6) by omega, hg, List.getElem?_append_left (by omega)]; exact b2, b3, b4⟩
  · obtain ⟨x, b1, b2⟩ := hhi0 k hk
    exact ⟨x, by rw [show N₀ + 49 + k = N₀ + (49 + k) by omega, hg, List.getElem?_append_right (by omega), hl1,
      show 49 + k - 49 = k by omega, List.getElem?_append_left (by omega)]; exact b1, b2⟩
  · obtain ⟨c, c', b1, b2, b3, b4⟩ := hrs1 k hk
    exact ⟨c, c',
      by rw [show N₀ + 98 + 7 * k + 5 = N₀ + (98 + 7 * k + 5) by omega, hg,
          List.getElem?_append_right (by omega), hl1, show 98 + 7 * k + 5 - 49 = 49 + 7 * k + 5 by omega,
          List.getElem?_append_right (by omega), hl3, show 49 + 7 * k + 5 - 49 = 7 * k + 5 by omega,
          List.getElem?_append_left (by omega)]; exact b1,
      by rw [show N₀ + 98 + 7 * k + 6 = N₀ + (98 + 7 * k + 6) by omega, hg,
          List.getElem?_append_right (by omega), hl1, show 98 + 7 * k + 6 - 49 = 49 + 7 * k + 6 by omega,
          List.getElem?_append_right (by omega), hl3, show 49 + 7 * k + 6 - 49 = 7 * k + 6 by omega,
          List.getElem?_append_left (by omega)]; exact b2, b3, b4⟩
  · obtain ⟨x, b1, b2⟩ := hsc1 k hk
    exact ⟨x,
      by rw [show N₀ + 98 + 35 + k = N₀ + (98 + 35 + k) by omega, hg,
          List.getElem?_append_right (by omega), hl1, show 98 + 35 + k - 49 = 49 + 35 + k by omega,
          List.getElem?_append_right (by omega), hl3, show 49 + 35 + k - 49 = 35 + k by omega,
          List.getElem?_append_right (by omega), hl5, show 35 + k - 35 = k by omega,
          List.getElem?_append_left (by omega)]; exact b1, b2⟩

private def capIdxOk4 (tgt : ℕ) : ℕ → List Src4 → Bool
  | _, [] => true
  | j, s :: r =>
    (match s with | .cap _ _ 20 _ => j == tgt | _ => true) && capIdxOk4 tgt (j + 1) r

private theorem capIdxOk4_spec (tgt : ℕ) :
    ∀ (base : ℕ) (xs : List Src4), capIdxOk4 tgt base xs = true →
      ∀ k (hk : k < xs.length), match xs[k] with | .cap _ _ 20 _ => base + k = tgt | _ => True
  | _, [], _, _, hk => absurd hk (Nat.not_lt_zero _)
  | base, s :: r, h, 0, _ => by
      simp only [capIdxOk4, Bool.and_eq_true] at h
      cases s with
      | cap i co ht lb =>
        by_cases h20 : ht = 20
        · subst h20; simpa using h.1
        · cases ht with
          | zero => trivial
          | succ n =>
            match n with
            | 19 => exact absurd rfl h20
            | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | _ + 20 => trivial
      | rd _ _ | smp _ | open4 _ => trivial
  | base, _ :: r, h, k + 1, hk => by
      simp only [capIdxOk4, Bool.and_eq_true] at h
      have ih := capIdxOk4_spec tgt (base + 1) r h.2 k (by simpa using hk)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih

theorem n0_eq4_leaf {π : Proof} {L : Log} {h : List Ev} {N₀ : ℕ} {w1 : LeanVM.Protocol.Compile.Word}
    (hfor : List.Forall₂ (EvSrc4 fsQLeaf4 π L) srcsLeaf4 h)
    (hcap : h[N₀ + 57]? = some (.commit 20 64 w1)) : N₀ = N0Leaf4 := by
  have hall : capIdxOk4 4236 0 srcsLeaf4 = true := by decide +kernel
  have hlt : N₀ + 57 < h.length := by
    cases lt_or_ge (N₀ + 57) h.length with
    | inl h' => exact h'
    | inr h' => simp [List.getElem?_eq_none h'] at hcap
  have hlen : srcsLeaf4.length = h.length := hfor.length_eq
  have hrel := forall₂_getElem4 hfor (N₀ + 57) (by omega) hlt
  rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hcap
  rw [hcap] at hrel
  have hsp := capIdxOk4_spec 4236 0 srcsLeaf4 hall (N₀ + 57) (by omega)
  cases hs : srcsLeaf4[N₀ + 57] with
  | cap i co ht lb =>
    rw [hs] at hrel hsp
    rcases hrel with ⟨hht, _⟩
    subst hht
    simp only [Nat.zero_add] at hsp
    unfold N0Leaf4; omega
  | rd _ _ | smp _ | open4 _ => rw [hs] at hrel; exact False.elim hrel

theorem n0_eq4_pure {π : Proof} {L : Log} {h : List Ev} {N₀ : ℕ} {w1 : LeanVM.Protocol.Compile.Word}
    (hfor : List.Forall₂ (EvSrc4 fsQPure4 π L) srcsPure4 h)
    (hcap : h[N₀ + 57]? = some (.commit 20 64 w1)) : N₀ = N0Pure4 := by
  have hall : capIdxOk4 1600 0 srcsPure4 = true := by decide +kernel
  have hlt : N₀ + 57 < h.length := by
    cases lt_or_ge (N₀ + 57) h.length with
    | inl h' => exact h'
    | inr h' => simp [List.getElem?_eq_none h'] at hcap
  have hlen : srcsPure4.length = h.length := hfor.length_eq
  have hrel := forall₂_getElem4 hfor (N₀ + 57) (by omega) hlt
  rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hcap
  rw [hcap] at hrel
  have hsp := capIdxOk4_spec 1600 0 srcsPure4 hall (N₀ + 57) (by omega)
  cases hs : srcsPure4[N₀ + 57] with
  | cap i co ht lb =>
    rw [hs] at hrel hsp
    rcases hrel with ⟨hht, _⟩
    subst hht
    simp only [Nat.zero_add] at hsp
    unfold N0Pure4; omega
  | rd _ _ | smp _ | open4 _ => rw [hs] at hrel; exact False.elim hrel

end Lvm6.Inner4Ary.XSpec
