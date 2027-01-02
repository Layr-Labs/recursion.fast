import S2History
import S2Unified
import PrivateFlow
import PrivateOpening
import Batteries.Tactic.OpenPrivate

open private Packed674.S2.JointDomain2L.event from S2SharedDomain

/-! ## S2Events: Complete 2-layer (`S2`, `Fin 2`, 5-round BEEP, `32` E2 lanes, `H0=25/H1=23`)
event schedule, 5-round row-fold pulls, visibility loss, seed/fold plans, Merkle exceptions,
five-round transcript replay, front-data extraction, concrete `route2L`, `grid_start2L`,
and `quota2L_bound`. Zero 3-layer PCS imports. -/

namespace Packed674.S2.Events2L
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm.Replay
open Lvm6 Lvm6.X Lvm6.V Lvm6.CompactB Lvm6.Balanced Lvm6.Balanced.Table Lvm6.Params17BS
open Lvm6.Balanced.Adaptive Lvm6.Balanced.Adaptive.DensePruning
open Lvm6.Subfield32.Snd Lvm6.Subfield32.Fast
open LeanVM.Parameters LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.EndToEnd.Front
open Packed674 Packed674.Wire Packed674.BEEP Packed674.Machine Packed674.Machine.Future Packed674.Front
open Packed674.Machine.Chain (Span piece queryAt queryAt_mem through absorbed)
open Packed674.S2 Packed674.S2.Layer2L Packed674.S2.TrialReader2L Packed674.S2.TrialDraw2L
open Packed674.S2.Recover10 Packed674.S2.Verifier2L Packed674.S2.Replay2L
open Packed674.S2.SharedChain2L Packed674.S2.RowFold2L Packed674.S2.Install2L Packed674.S2.Pipeline2L
open Packed674.S2.Path2L Packed674.S2.Terminal2L Packed674.S2.Exec2L
open Packed674.S2.History2L Packed674.S2.JointDomain2L Packed674.S2.JointBinding2L
open Packed674.S2.JointLedger2L Packed674.S2.JointLate2L Packed674.S2.Accepted2L
open PackedTable LatePoint Polynomial Finset
open scoped NNReal ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 24000
set_option exponentiation.threshold 2048
set_option linter.constructorNameAsVariable false

/-! ### 1. 2-layer `demands2L` issue, fields, and front-grid flow (`privateOpened2L`) -/

theorem issued2L {L t : Log} {q : ByteArray} {a : Digest} (h : History L q t)
    (clean : ¬ FullBad L) (f : Dispatch)
    {pre tail : Log} (eq : L = (pre ++ [(q, a)]) ++ tail)
    (size : ¬ Layer2L.IsMerkleSize q.size) :
    pre ≠ [] ∧ (Machine.schedule (demands2L f)).issue pre q = (f pre q t).run := by
  have hp := h.prefix clean eq
  subst L
  have ok := not_fullBad_of_append (not_fullBad_of_append clean)
  refine ⟨hp.ne, schedule_issues ?_ hp.chain ok⟩
  have e : demands2L f pre q (f pre q t) := by
    unfold demands2L
    rw [hp.canonical ok, ite_eq_right size, ite_eq_left hp.chain]
  exact ⟨e, fun _ e' => congrArg Test.run (Eq.trans e' (Eq.symm e))⟩

theorem fields2L {n : Nat} {L t : Log} {s : BEEP.Segment (n + 1)} (h : History L s.query t)
    (clean : ¬ FullBad L) (f : Dispatch) (price : Nat) (bad : Finset (Fin (n + 1) → E2))
    (size : ¬ Layer2L.IsMerkleSize s.query.size)
    (bound : bad.card * 2 ^ 128 ≤ price * (2 ^ 128) ^ (n + 1))
    (fixed : ∀ pre tail, L = (pre ++ [(s.query, s.draw 0)]) ++ tail →
      (f pre s.query t).run = (Test.fields price bad bound).run) :
    s.Assigned L (Machine.schedule (demands2L f)) price bad := by
  intro pre tail eq
  obtain ⟨ne, iss⟩ := issued2L h clean f eq size
  exact ⟨ne, iss.trans (fixed pre tail eq)⟩

theorem protected_draw2L {α : Type} {P : VerifierProgram α} {pre : List Ev → Prop}
    {post : α → List Ev → Prop} (S : Spec P pre post Lvm6.Params17BS.εIB_enn 0 0)
    {f : Dispatch} {L t : Log} {gs : List BEEP.Grid.Group}
    {h : List Ev} {s : NS} {rs : List Nat} {n : Nat} {q bs : ByteArray}
    (clean : ¬ FullBad L) (live : (book (Machine.schedule (demands2L f)) L).failed = false)
    (fixed : BEEP.Grid.Fixed f (BEEP.Grid.sampleTest S) L t ((rs, n) :: gs) h s)
    (size : ¬ Layer2L.IsMerkleSize q.size)
    (eq : q = digestBytes s.st ++ (s.buf ++ bs)) (hist : History L q t)
    {x : Draw (n + 1)} (seen : Machine.Future.Recorded L q x)
    (hr : P.Reach BEEP.Grid.initial (h ++ BEEP.Grid.reads rs (bl bs)))
    (low : S.V BEEP.Grid.initial (h ++ BEEP.Grid.reads rs (bl bs)) ≤ Lvm6.Params17BS.εIB_enn)
    (valid : P.after ((h ++ BEEP.Grid.reads rs (bl bs)) ++ BEEP.Grid.phaseSamples (chalOf ∘ x)) ≠ none) :
    S.V BEEP.Grid.initial ((h ++ BEEP.Grid.reads rs (bl bs)) ++ BEEP.Grid.phaseSamples (chalOf ∘ x)) ≠ 1 := by
  have a := seen
  rw [Machine.Future.Recorded] at a
  obtain ⟨beg, tail, split⟩ := List.append_of_mem a.1
  rw [show (q, x 0) :: tail = [(q, x 0)] ++ tail from rfl, ← List.append_assoc] at split
  obtain ⟨ne, iss⟩ := issued2L hist clean f split size
  rw [fixed.now eq (split.trans (List.append_assoc ..)) (hist.prefix clean split)] at iss
  rw [split] at live clean seen
  have miss := Future.vector_escape (BEEP.Grid.window S (h ++ BEEP.Grid.reads rs (bl bs)) n) ne clean live iss seen
  intro one
  rw [BEEP.Grid.window, ite_eq_left (And.intro hr low)] at miss
  exact miss (mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, valid, one⟩⟩)

theorem flow2L {α : Type} {P : VerifierProgram α} {pre : List Ev → Prop}
    {post : α → List Ev → Prop} (S : Spec P pre post Lvm6.Params17BS.εIB_enn 0 0)
    {f : Dispatch} {L t : Log} {gs : List BEEP.Grid.Group} {s z : NS} {raw : ByteArray}
    (clean : ¬ FullBad L) (live : (book (Machine.schedule (demands2L f)) L).failed = false)
    (tr : BEEP.Grid.Trace L raw s z (gs.flatMap BEEP.Grid.code))
    (well : gs.all (fun g => !g.1.isEmpty && g.1.all (· != 0)))
    (aligned : gs.all (fun g => decide (g.1.sum % 8 = 0))) (pending : s.buf.size % 8 = 0)
    (fixed : BEEP.Grid.Fixed f (BEEP.Grid.sampleTest S) L t gs (BEEP.Grid.evs raw s) s)
    (prior : BEEP.Grid.Prior L s.st t) (reach : P.Reach BEEP.Grid.initial (BEEP.Grid.evs raw s))
    (safe : S.V BEEP.Grid.initial (BEEP.Grid.evs raw s) ≠ 1) (valid : P.after (BEEP.Grid.evs raw z) ≠ none) :
    S.V BEEP.Grid.initial (BEEP.Grid.evs raw z) ≠ 1 := by
  induction gs generalizing s t with
  | nil =>
    rw [List.flatMap_nil] at tr
    cases tr
    exact safe
  | cons g gs ih =>
    obtain ⟨rs, n⟩ := g
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at well
    rw [List.flatMap_cons, BEEP.Grid.code, List.append_assoc] at tr
    obtain ⟨a, readsTr, cont⟩ := tr.split
    obtain ⟨b, drawsTr, rest⟩ := cont.split
    obtain ⟨bs, st, buf, eq⟩ := readsTr.chunks well.1.2
    have qa : BEEP.Grid.query a = digestBytes s.st ++ (s.buf ++ bs) := by rw [BEEP.Grid.query, st, buf]
    obtain ⟨x, tail, hist, seen, len, val, ev, empty, past⟩ := drawsTr.spell (st.symm ▸ prior)
    obtain ⟨suffix, finish⟩ := rest.evs_prefix
    rw [finish] at valid
    have defB := BEEP.Grid.phase_defined valid
    rw [ev, eq] at defB
    obtain ⟨hr, small⟩ := BEEP.Grid.read_bound S reach safe well.1.1 (BEEP.Grid.phase_defined defB)
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at aligned
    have size : ¬ Layer2L.IsMerkleSize (BEEP.Grid.query a).size := by
      rw [BEEP.Grid.query, ByteArray.size_append, show (digestBytes a.st).size = 32 from a.st.size_toArray,
        readsTr.sum_read well.1.2]
      have ha : rs.sum % 8 = 0 := aligned.1
      have zero : (32 + (s.buf.size + rs.sum)) % 8 = 0 := by
        rw [Nat.add_mod, Nat.add_mod s.buf.size, pending, ha]
      exact Layer2L.not_merkle_of_aligned zero
    have safeB := protected_draw2L S clean live fixed size qa hist seen hr small defB
    refine ih rest well.2 aligned.2 (by rw [empty]; decide) ?_ past ?_ ?_
    · rw [ev, eq]
      exact fixed.later qa len val empty
    · rw [ev, eq]
      exact BEEP.Grid.samples_reachable _ (List.ofFn (chalOf ∘ x)) hr defB
    · rwa [ev, eq]

theorem privateOpened2L {f : Dispatch} {L t : Log} (clean : ¬ FullBad L)
    (live : (book (Machine.schedule (demands2L f)) L).failed = false)
    {x : Hdr} {s : Stack} {stmt : Digest} (low : IsLowB s)
    (valid : Unified.Terminal.liveOk = true) (check : Columns14.Internal.checkedData.1 = true)
    {b : Wire.Cursor} {z : NS} {raw : ByteArray}
    (tr : BEEP.Grid.Trace L raw (BEEP.Grid.privateStart b) z (BEEP.Grid.privateGroups.flatMap BEEP.Grid.code))
    (pending : b.pending.size = 96) (prior : BEEP.Grid.Prior L b.st t)
    (fixed : BEEP.Grid.Fixed f (BEEP.Grid.sampleTest (Shared.PrivateGrid.frontSpec valid check x stmt s low))
      L t BEEP.Grid.privateGroups [] (BEEP.Grid.privateStart b))
    {r : Compact.Result × Columns14.Internal.Extra}
    (cap : Columns14.Internal.capture stmt raw z.acc.reverse = some (r, []))
    (flag : Lvm6.V.flagB = true)
    (opened : (r.2.combined (r.1.claim x)).dec.Holds 21 s) :
    Shared.PrivateGrid.good x s ∧ stmt = Lvm.KSponge.stDigest (Unified.Terminal.Placement.st s 2501) := by
  obtain ⟨e, eq, rep⟩ := BEEP.Grid.privateReplay valid cap
  have holds := Shared.PrivateGrid.final_opening x flag stmt s raw r opened
  by_contra bad
  let S := Shared.PrivateGrid.frontSpec valid check x stmt s low
  have simple : ∀ a ∈ z.acc.reverse, BEEP.Grid.simpleNV a :=
    fun a ha => tr.simple (by simp [BEEP.Grid.privateStart]) a (List.mem_reverse.mp ha)
  obtain ⟨hr, he⟩ := BEEP.Grid.reach_simple Shared.PrivateGrid.front raw e _ simple [] _ .nil
    (by rw [VerifierProgram.after]) rep
  rw [List.nil_append] at hr he
  have endV : S.V BEEP.Grid.initial (BEEP.Grid.evs raw z) = 1 :=
    le_antisymm (S.le_one _ _) (S.retEnd hr he (fun hd =>
      (S.post hr he hd).2 (holds e eq (S.post hr he hd).1)))
  have startV : S.V BEEP.Grid.initial [] = 0 := le_bot_iff.mp (S.start_V BEEP.Grid.initial bad)
  have miss := flow2L S clean live tr BEEP.Grid.privateOk BEEP.Grid.privateAligned
    (by change b.pending.size % 8 = 0; rw [pending]) fixed prior .nil
    (show S.V BEEP.Grid.initial [] ≠ 1 by rw [startV]; exact zero_ne_one)
    (show Shared.PrivateGrid.front.after (BEEP.Grid.evs raw z) ≠ none from he ▸ by simp)
  exact miss endV

/-! ### 2. 5-round row-fold algebra (`lanesWord2L`, `packed_fold2L`, `restrict_five`, `row_agreement_bound2L`) -/

def lanesWord2L {n : Nat} (rows : Fin n → ByteArray) : Wd E2 n 5 :=
  fun u i => (readE (rows i) (16 * bitsToNat u)).toE2

theorem bitsToNat_laneBits5 (j : Fin 32) : bitsToNat (BEEP.laneBits 5 j.val) = j.val :=
  BEEP.lane_number 5 j.val j.isLt

theorem laneBits5_bitsToNat (u : Fin 5 → Bool) : BEEP.laneBits 5 (bitsToNat u) = u := by
  apply (bitsEquiv 5).injective
  exact Fin.ext ((bitsEquiv_val _).trans
    ((BEEP.lane_number 5 (bitsToNat u) (bitsToNat_lt u)).trans (bitsEquiv_val u).symm))

theorem lanes_agree2L {n : Nat} (D : Fin n ↪ E2) (T : Tup E2 5) (rows : Fin n → ByteArray) :
    agree2L D T (values2L rows) = agree D T (lanesWord2L rows) := by
  ext i
  rw [agree2L, Finset.mem_filter, mem_agree]
  simp only [Finset.mem_univ, true_and, lanesPoly2L, values2L, lanesWord2L]
  constructor
  · intro h u
    have hlt : bitsToNat u < 32 := bitsToNat_lt u
    have hu := h ⟨bitsToNat u, hlt⟩
    rwa [laneBits5_bitsToNat u] at hu
  · intro h j
    have hj := h (BEEP.laneBits 5 j.val)
    rwa [bitsToNat_laneBits5 j] at hj

theorem packed_fold2L {n : Nat} (dom : Fin n ↪ E2) (rows : Fin n → ByteArray)
    (i : Fin n) (x : FK) (hx : dom i = Quad.C x.toBF64)
    (cs : Array (FE2 × FE2)) (count : cs.size = 5) :
    (foldRow x cs (Array.ofFn fun b : Fin 32 => readE (rows i) (16 * b.val))).toE2 =
      foldsQ dom (m := 0) 5 (cs.toList.map roundOf) (lanesWord2L rows) lane0 i := by
  rw [row_eq, row_fold x _ 5 (by simpa using count) _ (by simp), foldsQ_eq_foldRowE, hx]
  refine congrArg (fun f => Whir.foldRowE (m := 0) (Quad.C x.toBF64) 5 (cs.toList.map roundOf) f lane0) ?_
  funext u
  rw [getElem!_pos _ _ (by simpa using bitsToNat_lt u), Array.getElem_ofFn]
  rfl

theorem five_lift {n : Nat} (dom : Fin n ↪ E2) (rows : Fin n → ByteArray)
    (d : Nat) (B : Tup E2 5 → Prop) (A : Nat → Nat) (cs : Array (FE2 × FE2)) :
    Locate.Lift dom (lanesWord2L rows) d B
      (foldsQ dom (m := 0) 5 (cs.toList.map roundOf) (lanesWord2L rows))
      (pulls dom (m := 0) A d 0 5 (cs.toList.map roundOf) (lanesWord2L rows) B) 5 :=
  pulls_lift dom _ d B A 5 0 _ _ _ (Locate.lift_start dom _ d B)

theorem restrict_five {n m d : Nat} (D : Fin n ↪ E2) (rows : Fin n → ByteArray)
    (dom : Fin m ↪ K) (small : Fin m → ByteArray)
    (B : Tup E2 5 → Prop) (A : Nat → Nat) (cs : Array (FE2 × FE2)) (U : Tup E2 0)
    (hd : DegLE d U)
    (good : ¬ pulls D (m := 0) A d 0 5 (cs.toList.map roundOf) (lanesWord2L rows) B U)
    (hit : ∀ j, ∃ i, D i = Recovery.extension dom j ∧ rows i = small j ∧
      i ∈ agree D U (foldsQ D (m := 0) 5 (cs.toList.map roundOf) (lanesWord2L rows))) :
    ∃ T : Tup E2 5, DegLE d T ∧ ¬ B T ∧
      (univ \ agree2L (fun j => algebraMap K E2 (dom j)) T (values2L small)).card ≤ 5 := by
  choose ix hx hy ha using hit
  let pick : Fin m ↪ Fin n := ⟨ix, fun a b e =>
    (Recovery.extension dom).injective ((hx a).symm.trans ((congrArg D e).trans (hx b)))⟩
  have lift := five_lift D rows d B A cs
  have sub : univ.map pick ⊆ agree D U
      (foldsQ D (m := 0) 5 (cs.toList.map roundOf) (lanesWord2L rows)) := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := mem_map.mp hi
    exact ha j
  obtain ⟨T, ht, miss, hb⟩ := lift U (univ.map pick) 0 hd
    (by rw [sdiff_eq_empty_iff_subset.mpr sub]; simp) good
  refine ⟨T, ht, hb, ?_⟩
  have hExt : (fun j => algebraMap K E2 (dom j)) = Recovery.extension dom := rfl
  rw [hExt, lanes_agree2L (Recovery.extension dom) T small, ← card_map pick]
  refine le_trans (card_le_card ?_) miss
  intro i hi
  obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
  refine mem_sdiff.mpr ⟨mem_map.mpr ⟨j, mem_univ _, rfl⟩, fun hg => (mem_sdiff.mp hj).2 ?_⟩
  apply (mem_agree _ _ _ _).mpr
  intro b
  have he := (mem_agree _ _ _ _).mp hg b
  change (T b).eval (D (ix j)) = (readE (rows (ix j)) (16 * bitsToNat b)).toE2 at he
  rw [hx, hy] at he
  exact he

theorem row_polynomial2L (cs : Array (FE2 × FE2)) (hc : cs.size = 5) (row : ByteArray) :
    ∃ Q : E2[X], Q.natDegree ≤ 5 ∧ ∀ x : Word, Q.eval (embed x) = result2L x cs row := by
  let vs := Array.ofFn fun i : Fin 32 => readE row (16 * i.val)
  obtain ⟨Q, hQ, ev⟩ := Machine.folded_polynomial 5 (cs.toList.map roundOf)
    (fun u => C vs[bitsToNat u]!.toE2) 0 (by intro i; simp)
  refine ⟨Q, hQ, fun x => ?_⟩
  rw [ev, result2L, row_eq, row_fold _ _ 5 (by simpa using hc) _ (by simp)]
  simp only [eval_C, vs]
  rfl

theorem row_agreement_bound2L (cs : Array (FE2 × FE2)) (hc : cs.size = 5)
    (P : E2[X]) (hn : 5 < P.natDegree) (row : ByteArray) :
    (univ.filter fun z : Fin (2 ^ 64) =>
      result2L (BitVec.ofFin z) cs row = P.eval (embed (BitVec.ofFin z))).card ≤ P.natDegree := by
  obtain ⟨Q, hQ, ev⟩ := row_polynomial2L cs hc row
  let d : Fin (2 ^ 64) ↪ E2 := wordEquiv.symm.toEmbedding.trans embed
  have hnz : Q - P ≠ 0 := sub_ne_zero.mpr fun h => by rw [h] at hQ; omega
  refine (card_filter_eval_eq_zero_le d hnz _ ?_).trans
    ((natDegree_sub_le _ _).trans (max_le (by omega) le_rfl))
  intro i hi
  rw [eval_sub]
  exact sub_eq_zero.mpr ((ev _).trans (mem_filter.mp hi).2)

/-! ### 3. 2-layer `Visibility2L`, `HiddenOK2L`, and `choose_visible2L` (`slack2L = 24`) -/

def slack2L : Nat := 24

namespace TrialHiddenCount2L

theorem tail (k : Fin 2) (S : JointDomain2L.Position k → Finset Coordinate) (b : Nat)
    (hs : ∀ i, (S i).card ≤ 2 ^ 16) (A : Finset (JointDomain2L.Position k → Coordinate))
    (ha : ∀ x ∈ A, b ≤ (univ.filter fun i => x i ∈ S i).card) :
    A.card * 2 ^ (23 * b) ≤ Fintype.card (JointDomain2L.Position k → Coordinate) := by
  let n := Fintype.card (JointDomain2L.Position k)
  have hn : n ≤ 2 ^ 25 := by
    unfold n JointDomain2L.Position
    rw [Fintype.card_fin]
    fin_cases k <;> decide
  have h := Machine.HiddenCount.completion_count S b (2 ^ 16) hs A ha
  rw [Fintype.card_fun, Fintype.card_fin]
  refine (Nat.mul_le_mul_right _ h).trans ?_
  change n.choose b * ((2 ^ 16) ^ b * (2 ^ 64) ^ (n - b)) * 2 ^ (23 * b) ≤ (2 ^ 64) ^ n
  by_cases hb : b ≤ n
  · have hc := (Nat.choose_le_pow n b).trans (Nat.pow_le_pow_left hn b)
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)).trans ?_
    rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul, zero_mul]
    exact Nat.zero_le _

attribute [local irreducible] JointDomain2L.keys JointDomain2L.projected

def uniform (k : Fin 2) : JointDomain2L.Block k [] ≃ (JointDomain2L.Position k → Coordinate) :=
  (JointDomain2L.iid k).trans ((Equiv.refl _).arrowCongr wordEquiv)

theorem lift (k : Fin 2) (A : Finset (Assignment JointDomain2L.keys))
    (B : Finset (JointDomain2L.Position k → Coordinate))
    (b : Nat) (hb : B.card * b ≤ Fintype.card (JointDomain2L.Position k → Coordinate))
    (h : ∀ u ∈ A, (fun i => (JointDomain2L.coordinates u k i).toFin) ∈ B) :
    A.card * b ≤ Fintype.card (Assignment JointDomain2L.keys) := by
  let key : JointDomain2L.HiddenGroup k [] → ↥JointDomain2L.keys := JointDomain2L.groupKey
  have hinj : Function.Injective key := fun _ _ he =>
    JointDomain2L.hiddenKey_injective (congrArg Subtype.val he)
  let f : (↥A × JointDomain2L.Block k []) → Assignment JointDomain2L.keys × ↥B :=
    fun p => (PackedTable.overlay key p.1.val p.2,
      ⟨fun i => (JointDomain2L.coordinates p.1.val k i).toFin, h _ p.1.property⟩)
  have fi : Function.Injective f := by
    rintro ⟨⟨u, hu⟩, x⟩ ⟨⟨v, hv⟩, y⟩ he
    have q : PackedTable.overlay key u x = PackedTable.overlay key v y := congrArg Prod.fst he
    have e : uniform k (JointDomain2L.block k (JointDomain2L.projected [] u)) =
        uniform k (JointDomain2L.block k (JointDomain2L.projected [] v)) :=
      congrArg (fun p => p.2.val) he
    have same := (uniform k).injective e
    have uv : u = v := by
      funext a
      by_cases ha : ∃ i, key i = a
      · obtain ⟨i, rfl⟩ := ha
        exact (JointDomain2L.block_projected k u i).symm.trans
          ((congrFun same i).trans (JointDomain2L.block_projected k v i))
      · simpa only [PackedTable.overlay, dite_eq_right ha] using congrFun q a
    have xy : x = y := by
      rw [← PackedTable.overlay_apply key hinj u x, ← PackedTable.overlay_apply key hinj v y, q]
    subst v y
    rfl
  have cnt := Fintype.card_le_of_injective f fi
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_coe, Fintype.card_coe,
    Fintype.card_congr (uniform k)] at cnt
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := JointDomain2L.Position k → Coordinate))
  rw [Nat.mul_right_comm]
  exact (Nat.mul_le_mul_right _ cnt).trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hb)

abbrev Domain := Assignment JointDomain2L.keys

def owns (k : Fin 2) (a : ↥JointDomain2L.keys) : Prop :=
  ∃ g : JointDomain2L.HiddenGroup k [], JointDomain2L.groupKey g = a

def exchange (k : Fin 2) (u v : Domain) : Domain := fun a => if owns k a then v a else u a

theorem twice (k : Fin 2) (u v : Domain) : exchange k (exchange k u v) (exchange k v u) = u := by
  funext a
  by_cases h : owns k a <;> simp only [exchange, h, ite_false, ite_true]

theorem coordinates_ext (l : Fin 2) (L : Log) (u v : Domain)
    (h : ∀ g : JointDomain2L.HiddenGroup l [], u (JointDomain2L.groupKey g) = v (JointDomain2L.groupKey g)) :
    JointDomain2L.coordinates (Table.complete L u) l = JointDomain2L.coordinates (Table.complete L v) l := by
  unfold JointDomain2L.coordinates
  apply congrArg (JointDomain2L.iid l)
  funext g
  rw [JointDomain2L.block_projected, JointDomain2L.block_projected, Table.complete, Table.complete, h]

theorem here (k : Fin 2) (L : Log) (u v : Domain) :
    JointDomain2L.coordinates (Table.complete L (exchange k u v)) k =
      JointDomain2L.coordinates (Table.complete L v) k :=
  coordinates_ext _ _ _ _ fun g => ite_eq_left (show owns k (JointDomain2L.groupKey g) from ⟨g, rfl⟩)

theorem elsewhere (k : Fin 2) (L : Log) (u v : Domain) (l : Fin 2) (ne : l ≠ k) :
    JointDomain2L.coordinates (Table.complete L (exchange k u v)) l =
      JointDomain2L.coordinates (Table.complete L u) l := by
  apply coordinates_ext
  intro g
  exact ite_eq_right (show ¬ owns k (JointDomain2L.groupKey g) from
    fun ⟨_, eq⟩ => ne (JointDomain2L.group_level eq).symm)

theorem conditional {α : Type} [Fintype α] [Nonempty α] (swap : α → α → α)
    (undo : ∀ u v, swap (swap u v) (swap v u) = u) (A : Finset α) (B : α → Finset α)
    (b : Nat) (hb : ∀ u, (B u).card * b ≤ Fintype.card α)
    (h : ∀ u ∈ A, ∀ v, swap v u ∈ B (swap u v)) :
    A.card * b ≤ Fintype.card α := by
  let f : (↥A × α) → (Σ u, ↥(B u)) :=
    fun p => ⟨swap p.1.val p.2, swap p.2 p.1.val, h _ p.1.property p.2⟩
  let g : (Σ u, ↥(B u)) → α × α :=
    fun p => (swap p.1 p.2.val, swap p.2.val p.1)
  have fi : Function.Injective f := by
    rintro ⟨⟨u, hu⟩, x⟩ ⟨⟨v, hv⟩, y⟩ he
    have e := congrArg g he
    simp only [g, f, undo, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    rfl
  have cnt := Fintype.card_le_of_injective f fi
  simp only [Fintype.card_prod, Fintype.card_sigma, Fintype.card_coe] at cnt
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := α))
  rw [Nat.mul_right_comm]
  refine (Nat.mul_le_mul_right _ cnt).trans ?_
  rw [Finset.sum_mul]
  exact (Finset.sum_le_sum (fun u _ => hb u)).trans (by rw [sum_const, card_univ, smul_eq_mul])

end TrialHiddenCount2L

attribute [local irreducible] JointDomain2L.keys JointDomain2L.projected JointDomain2L.coordinates Table.complete

theorem hidden_coordinate2L (k : Fin 2) (L : Log) (u : Assignment JointDomain2L.keys)
    (i : JointDomain2L.Position k)
    (miss : ((Replay2L.tree2L k).point2L i.val).runLog L = none) :
    JointDomain2L.coordinates (Table.complete L u) k i = JointDomain2L.coordinates u k i := by
  apply BitVec.eq_of_toNat_eq
  rw [JointDomain2L.coordinates, JointDomain2L.coordinates, JointDomain2L.iid_apply,
    JointDomain2L.iid_apply, JointDomain2L.block_projected, JointDomain2L.block_projected]
  rw [Layer2L.point2L, OProg.runLog] at miss
  let g := (JointDomain2L.hiddenSplit k [] ((JointDomain2L.positions k).symm i)).1
  have eq : (JointDomain2L.groupKey g).val = DomainLog.request (Replay2L.tree2L k).idx (i.val / 4) := by
    change DomainLog.request k.val (i.val / 4) = _
    rw [show (Replay2L.tree2L k).idx = k.val by fin_cases k <;> decide]
  have no : Table.answer L (JointDomain2L.groupKey g).val = none := by
    rw [eq, Table.answer]
    cases e : L.find? (fun x => decide (x.1 = DomainLog.request (Replay2L.tree2L k).idx (i.val / 4))) with
    | none => rfl
    | some x => simp [e, OProg.runLog] at miss
  have fix : Table.complete L u (JointDomain2L.groupKey g) = u (JointDomain2L.groupKey g) := by
    simp [Table.complete, no]
  rw [fix]

def hiddenBad2L (k : Fin 2) (pre : Log) (root : Digest) (cs : Array (FE2 × FE2))
    (P : E2[X]) (L : Log) : Finset (Assignment JointDomain2L.keys) :=
  univ.filter fun u => slack2L <
    ((sites2L k pre root (JointDomain2L.coordinates (Table.complete L u) k) cs P).filter fun j =>
      ((Replay2L.tree2L k).point2L j.val).runLog L = none).card

theorem hidden_tail2L (k : Fin 2) (pre : Log) (root : Digest) (cs : Array (FE2 × FE2))
    (P : E2[X]) (L : Log) (hc : cs.size = 5) (hd : P.natDegree ≤ RowFold2L.degree2L k)
    (hn : 5 < P.natDegree) :
    (hiddenBad2L k pre root cs P L).card * 2 ^ (23 * (slack2L + 1)) ≤
      Fintype.card (Assignment JointDomain2L.keys) := by
  let row (i : JointDomain2L.Position k) := (prefixRow2L (Replay2L.tree2L k) pre root i.val).getD .empty
  let S (i : JointDomain2L.Position k) := univ.filter fun z : Coordinate =>
    result2L (BitVec.ofFin z) cs (row i) = P.eval (embed (BitVec.ofFin z))
  let b := slack2L + 1
  let A := univ.filter fun x : JointDomain2L.Position k → Coordinate =>
    b ≤ (univ.filter fun i => x i ∈ S i).card
  have hs : ∀ i, (S i).card ≤ 2 ^ 16 := fun i =>
    (row_agreement_bound2L cs hc P hn (row i)).trans (hd.trans (by fin_cases k <;> decide))
  refine TrialHiddenCount2L.lift k _ A _ (TrialHiddenCount2L.tail k S b hs A (fun _ hx => (mem_filter.mp hx).2)) ?_
  intro u hu
  unfold hiddenBad2L at hu
  refine mem_filter.mpr ⟨mem_univ _, (Nat.succ_le_of_lt (mem_filter.mp hu).2).trans ?_⟩
  apply card_le_card
  intro i hi
  obtain ⟨site, miss⟩ := mem_filter.mp hi
  obtain ⟨v, hv, hit⟩ := (mem_filter.mp site).2
  rw [hidden_coordinate2L k L u i miss] at hit
  refine mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
  have hof : BitVec.ofFin (JointDomain2L.coordinates u k i).toFin = JointDomain2L.coordinates u k i :=
    BitVec.ofFin_toFin _
  rw [hof]
  change result2L (JointDomain2L.coordinates u k i) cs (row i) =
    P.eval (algebraMap K E2 (wK (JointDomain2L.coordinates u k i)))
  simpa only [row, hv, Option.getD_some] using hit

def hiddenAdaptiveBad2L (k : Fin 2) (pre : Log) (root : Digest) (cs : Array (FE2 × FE2))
    (P : TrialHiddenCount2L.Domain → E2[X]) (L : Log) : Finset TrialHiddenCount2L.Domain :=
  univ.filter fun u => 5 < (P u).natDegree ∧ (P u).natDegree ≤ RowFold2L.degree2L k ∧
    u ∈ hiddenBad2L k pre root cs (P u) L

theorem hidden_adaptive_tail2L (k : Fin 2) (pre : Log) (root : Digest) (cs : Array (FE2 × FE2))
    (P : TrialHiddenCount2L.Domain → E2[X]) (L : Log) (hc : cs.size = 5)
    (stable : ∀ u v, (∀ l : Fin 2, l ≠ k →
        JointDomain2L.coordinates (Table.complete L u) l = JointDomain2L.coordinates (Table.complete L v) l) →
        P u = P v) :
    (hiddenAdaptiveBad2L k pre root cs P L).card * 2 ^ (23 * (slack2L + 1)) ≤
      Fintype.card TrialHiddenCount2L.Domain := by
  let B (u : TrialHiddenCount2L.Domain) :=
    if 5 < (P u).natDegree ∧ (P u).natDegree ≤ RowFold2L.degree2L k
    then hiddenBad2L k pre root cs (P u) L else ∅
  refine TrialHiddenCount2L.conditional (TrialHiddenCount2L.exchange k)
    (TrialHiddenCount2L.twice k) _ B _ ?_ ?_
  · intro u
    unfold B
    split
    next h => exact hidden_tail2L k pre root cs _ L hc h.2 h.1
    next => simp
  · intro u hu v
    unfold hiddenAdaptiveBad2L at hu
    obtain ⟨lo, hi, bad⟩ := (mem_filter.mp hu).2
    have e := stable (TrialHiddenCount2L.exchange k u v) u (TrialHiddenCount2L.elsewhere k L u v)
    unfold B
    rw [e, ite_eq_left ⟨lo, hi⟩, hiddenBad2L, mem_filter, TrialHiddenCount2L.here]
    exact ⟨mem_univ _, (mem_filter.mp bad).2⟩

def HiddenOK2L (k : Fin 2) (pre L : Log) (root : Digest) (u : Assignment JointDomain2L.keys)
    (b : Exec2L.Block2L) (P : E2[X]) : Prop :=
  ((sites2L k pre root (JointDomain2L.coordinates u k) b.challenges P).filter fun j =>
    ((Replay2L.tree2L k).point2L j.val).runLog L = none).card ≤ slack2L

theorem layer_hidden_count2L (k : Fin 2) (pre L : Log) (root : Digest)
    (b : Exec2L.Block2L) (P : TrialHiddenCount2L.Domain → E2[X]) (hc : b.challenges.size = 5)
    (deg : ∀ u, 5 < (P u).natDegree ∧ (P u).natDegree ≤ RowFold2L.degree2L k)
    (stable : ∀ u v, (∀ l : Fin 2, l ≠ k →
        JointDomain2L.coordinates (Table.complete L u) l = JointDomain2L.coordinates (Table.complete L v) l) →
        P u = P v) :
    (univ.filter fun u : TrialHiddenCount2L.Domain =>
      ¬ HiddenOK2L k pre L root (Table.complete L u) b (P u)).card * 2 ^ 528 ≤
      Fintype.card TrialHiddenCount2L.Domain := by
  refine le_trans ?_ (hidden_adaptive_tail2L k pre root b.challenges P L hc stable)
  apply Nat.mul_le_mul
  · apply card_le_card
    intro u hu
    unfold hiddenAdaptiveBad2L hiddenBad2L
    exact mem_filter.mpr ⟨mem_univ _, (deg u).1, (deg u).2,
      mem_filter.mpr ⟨mem_univ _, lt_of_not_ge (mem_filter.mp hu).2⟩⟩
  · exact Nat.pow_le_pow_right (by decide) (by decide)

set_option exponentiation.threshold 600 in
theorem two_loss2L (X Y W : Assignment JointDomain2L.keys → Prop)
    (hx : (univ.filter fun u => ¬ X u).card * 2 ^ 528 ≤ Fintype.card (Assignment JointDomain2L.keys))
    (hy : (univ.filter fun u => ¬ Y u).card * 2 ^ 528 ≤ Fintype.card (Assignment JointDomain2L.keys))
    (all : ∀ u, X u → Y u → W u) :
    JointDomain2L.lossOf2L (univ.filter fun u => ¬ W u) ≤ 3 / 2 ^ 528 := by
  have hp : (0 : ℝ≥0) < Fintype.card (Assignment JointDomain2L.keys) := by
    exact_mod_cast Fintype.card_pos
  rw [JointDomain2L.lossOf2L, div_le_div_iff₀ hp (by positivity)]
  have hsub : (univ.filter fun u => ¬ W u) ⊆
      (univ.filter fun u => ¬ X u) ∪ (univ.filter fun u => ¬ Y u) := by
    intro u hu
    by_cases h1 : X u
    · by_cases h2 : Y u
      · exact False.elim ((mem_filter.mp hu).2 (all u h1 h2))
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h2⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h1⟩)
  have hnat : (univ.filter fun u => ¬ W u).card * 2 ^ 528 ≤
      3 * Fintype.card (Assignment JointDomain2L.keys) := by
    have hu := (card_le_card hsub).trans (card_union_le _ _)
    have h2 : (univ.filter fun u => ¬ W u).card * 2 ^ 528 ≤
        2 * Fintype.card (Assignment JointDomain2L.keys) := by
      calc (univ.filter fun u => ¬ W u).card * 2 ^ 528
          ≤ ((univ.filter fun u => ¬ X u).card + (univ.filter fun u => ¬ Y u).card) * 2 ^ 528 :=
            Nat.mul_le_mul_right _ hu
        _ = (univ.filter fun u => ¬ X u).card * 2 ^ 528 +
              (univ.filter fun u => ¬ Y u).card * 2 ^ 528 := Nat.add_mul ..
        _ ≤ Fintype.card (Assignment JointDomain2L.keys) +
              Fintype.card (Assignment JointDomain2L.keys) := Nat.add_le_add hx hy
        _ = 2 * Fintype.card (Assignment JointDomain2L.keys) := (Nat.two_mul _).symm
    exact h2.trans (Nat.mul_le_mul_right _ (by decide))
  exact_mod_cast hnat

structure Visibility2L (L : Log) (k : Fin 2) where
  pre : Log
  root : Digest
  block : Exec2L.Block2L
  poly : Assignment JointDomain2L.keys → E2[X]
  count : block.challenges.size = 5
  degree : ∀ u, 5 < (poly u).natDegree ∧ (poly u).natDegree ≤ RowFold2L.degree2L k
  stable : ∀ u v, (∀ l : Fin 2, l ≠ k → JointDomain2L.coordinates (Table.complete L u) l =
    JointDomain2L.coordinates (Table.complete L v) l) → poly u = poly v

def Visibility2L.visible {L : Log} {k : Fin 2} (a : Visibility2L L k)
    (u : Assignment JointDomain2L.keys) : Prop :=
  HiddenOK2L k a.pre L a.root (Table.complete L u) a.block (a.poly u)

theorem choose_visible2L {e : Events2L} {L : Log} (ne : L ≠ []) (budget : price2L e L < 1)
    (a : ∀ k, Visibility2L L k) :
    JointLedger2L.bindingCost privateRetro2L L < 1 ∧ ∃ u : Assignment JointDomain2L.keys,
      (∀ k, (a k).visible u) ∧
      (∀ i, (Future.book (plans2L e (Table.complete L u) i) L).failed = false) ∧
      Good2L (Table.complete L u) := by
  let W := fun u => ∀ k, (a k).visible u
  have loss (k : Fin 2) :
      (univ.filter fun u => ¬ (a k).visible u).card * 2 ^ 528 ≤
        Fintype.card (Assignment JointDomain2L.keys) :=
    layer_hidden_count2L k _ _ _ _ _ (a k).count (a k).degree (a k).stable
  have bound := two_loss2L _ _ W (loss 0) (loss 1)
    (fun u x y k => by fin_cases k; exact x; exact y)
  obtain ⟨cost, u, mem, paid, good⟩ := choose2L (e := e) ne budget _ bound
  simp only [mem_filter, mem_univ, true_and, not_not] at mem
  exact ⟨cost, u, mem, paid, good⟩

/-! ### 4. 2-layer `TrialCharts2L`, `candidates2L`, `ProbePath` bridge, 5-round BEEP forward & select -/

def repeatBound2L : Fin 2 → Nat := ![19, 16]
def repeatMargin2L : Fin 2 → Nat := ![18, 15]

theorem not_repeats_mono {n r s : Nat} {S : Type} {x : Fin n → S}
    (hrs : r ≤ s) (h : ¬ Lvm6.Balanced.Repeats r x) : ¬ Lvm6.Balanced.Repeats s x := by
  rintro ⟨a, b, hinj, hlt⟩
  exact h ⟨fun i => a (Fin.castLE hrs i), fun i => b (Fin.castLE hrs i),
    fun i j he => Fin.castLE_injective hrs (hinj he), fun i => hlt (Fin.castLE hrs i)⟩

namespace TrialCharts2L
open Charts
variable {k : Fin 2} (x : Fin (JointPrice2L.points k) → Word)

def index (j : Fin (JointPrice2L.points k)) : Fin (univ.image x).card :=
  coords x ⟨x j, mem_image_of_mem x (mem_univ _)⟩

theorem at_index (j : Fin (JointPrice2L.points k)) : domain x (index x j) = embed (x j) := by
  change embed ((coords x).symm (coords x ⟨x j, _⟩)).val = _
  rw [Equiv.symm_apply_apply]

theorem section_exists : ∃ f : Fin (univ.image x).card ↪ Fin (JointPrice2L.points k),
    ∀ i, index x (f i) = i := by
  have sur : Function.Surjective (index x) := by
    intro i
    obtain ⟨j, _, hj⟩ := mem_image.mp ((coords x).symm i).property
    refine ⟨j, (coords x).symm.injective ?_⟩
    rw [index, Equiv.symm_apply_apply]
    exact Subtype.ext hj
  choose f hf using sur
  exact ⟨⟨f, Function.RightInverse.injective hf⟩, hf⟩

def representative (R : Finset (Fin (JointPrice2L.points k))) (i : Fin (univ.image x).card) :=
  chooseRow x R ((coords x).symm i)

theorem index_rep (R : Finset (Fin (JointPrice2L.points k))) (i : Fin (univ.image x).card) :
    index x (representative x R i) = i := by
  apply (coords x).symm.injective
  rw [index, Equiv.symm_apply_apply]
  apply Subtype.ext
  change x (chooseRow x R _) = _
  unfold chooseRow
  split
  next h => exact h.choose_spec.2
  next => exact (mem_filter.mp (min'_mem _ (exists_row x ((coords x).symm i)))).2

theorem retained (hr : ¬ Lvm6.Balanced.Repeats (repeatBound2L k) x)
    (R S : Finset (Fin (JointPrice2L.points k))) :
    S.card ≤ (univ.filter fun i => representative x R i ∈ S).card + repeatMargin2L k := by
  let f := representative x R
  let hit := univ.filter fun i => f i ∈ S
  have hrpos : 0 < repeatBound2L k := by fin_cases k <;> decide
  have hrm : repeatBound2L k - 1 = repeatMargin2L k := by fin_cases k <;> decide
  have large : (univ : Finset (Fin (JointPrice2L.points k))).card ≤
      (univ \ JointPrice2L.redundant x).card + repeatMargin2L k := by
    simpa only [hrm] using JointPrice2L.agreement_allowance x hrpos hr univ
  have small : (univ \ JointPrice2L.redundant x).card ≤ (univ.image x).card := by
    rw [← card_image_of_injOn (f := x) (s := univ \ JointPrice2L.redundant x)
      (fun i hi j hj => JointPrice2L.representative_inj x (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).2)]
    exact card_le_card (image_mono x (subset_univ _))
  have inj : Function.Injective f := Function.LeftInverse.injective (index_rep x R)
  have miss : (univ \ hit).image f ⊆ univ \ S := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    exact mem_sdiff.mpr ⟨mem_univ _, fun h =>
      (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _, h⟩)⟩
  have b := card_le_card miss
  rw [card_image_of_injective _ inj, card_sdiff_of_subset (subset_univ _),
    card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at b
  have c := card_le_univ S
  rw [← card_univ] at c
  change S.card ≤ hit.card + repeatMargin2L k
  omega

end TrialCharts2L

def trialRowData2L (k : Fin 2) (pre : Log) (root : Digest) (j : JointDomain2L.Position k) :=
  (prefixRow2L (Replay2L.tree2L k) pre root j.val).getD ByteArray.empty

theorem trial_folded_at2L {k : Fin 2} (x : JointDomain2L.Position k → Word)
    (hr : ¬ Lvm6.Balanced.Repeats (repeatBound2L k) x)
    (R S : Finset (JointDomain2L.Position k)) (threshold : Nat)
    (large : threshold + (JointPrice2L.pad k + 1) ≤ S.card)
    (data : JointDomain2L.Position k → ByteArray)
    (cs : Array (FE2 × FE2)) (count : cs.size = 5) (P : E2[X])
    (hit : ∀ j ∈ S, result2L (x j) cs (data j) = P.eval (embed (x j))) :
    threshold + 6 ≤ (agree (Charts.domain x) (fun _ => P)
      (foldsQ (Charts.domain x) (m := 0) 5 (cs.toList.map roundOf)
        (lanesWord2L (Charts.rows x data R)))).card := by
  have h := TrialCharts2L.retained x hr R S
  have hgap : JointPrice2L.pad k + 1 = repeatMargin2L k + 6 := by fin_cases k <;> decide
  refine le_trans (b := (univ.filter fun i => TrialCharts2L.representative x R i ∈ S).card)
    (by omega) (card_le_card ?_)
  intro i hi
  have e := (TrialCharts2L.at_index x (TrialCharts2L.representative x R i)).symm
  rw [TrialCharts2L.index_rep] at e
  apply (mem_agree _ _ _ _).mpr
  intro b
  rw [lane0_eq b, ← packed_fold2L _ _ _ (RowFold.pointK (x (TrialCharts2L.representative x R i))) e.symm cs count]
  rw [← e]
  exact (hit _ (mem_filter.mp hi).2).symm

theorem trial_matches_of_pulls2L {k : Fin 2} {L pre : Log} {root : Digest} {cs : Array (FE2 × FE2)}
    {P : E2[X]} {T : Tup E2 5} {x : JointDomain2L.Position k → Word} {d : Nat} {A : Nat → Nat}
    (deg : DegLE (RowFold2L.degree2L k) T)
    (pts : ∀ j : JointDomain2L.Position k, ∀ z, ((Replay2L.tree2L k).point2L j.val).runLog L = some z → z = (x j).toNat)
    (hr : ¬ Lvm6.Balanced.Repeats (repeatBound2L k) x)
    (hidden : ((sites2L k pre root x cs P).filter fun j =>
      ((Replay2L.tree2L k).point2L j.val).runLog L = none).card ≤ slack2L)
    (large : JointPrice2L.agree k + (JointPrice2L.pad k + 1) ≤ (sites2L k pre root x cs P).card)
    (count : cs.size = 5) (hd : DegLE d (fun _ : Fin 0 → Bool => P))
    (B : Tup E2 5 → Prop) (unique : ∀ Q, DegLE d Q → ¬ B Q → Q = T)
    (good : ∀ R ∈ Charts.choices x, JointPrice2L.agree k + 6 ≤ (agree (Charts.domain x) (fun _ => P)
      (foldsQ (Charts.domain x) (m := 0) 5 (cs.toList.map roundOf)
        (lanesWord2L (Charts.rows x (trialRowData2L k pre root) R)))).card →
      ¬ pulls (Charts.domain x) (m := 0) A d 0 5 (cs.toList.map roundOf)
        (lanesWord2L (Charts.rows x (trialRowData2L k pre root) R)) B (fun _ => P)) :
    TrialMatches2L k L pre root cs P T x := by
  have enough : quota2L k + 18 + slack2L ≤ (sites2L k pre root x cs P).card :=
    le_trans (by fin_cases k <;> decide) large
  have hr19 : ¬ Lvm6.Balanced.Repeats 19 x :=
    not_repeats_mono (by fin_cases k <;> decide) hr
  refine ⟨deg, pts, hr19, ⟨slack2L, enough, hidden⟩, ?_⟩
  intro pos dom hp hx
  let data := trialRowData2L k pre root
  have hit : ∀ j ∈ sites2L k pre root x cs P,
      result2L (x j) cs (data j) = P.eval (embed (x j)) := by
    intro j hj
    obtain ⟨row, r, eq⟩ := (mem_filter.mp hj).2
    change result2L (x j) cs (data j) = P.eval (algebraMap K E2 (wK (x j)))
    simpa only [data, trialRowData2L, r, Option.getD_some] using eq
  have inj : Function.Injective (fun j => x (pos j)) := by
    intro i j e
    exact dom.injective ((hx i).trans ((congrArg wK e).trans (hx j).symm))
  obtain ⟨R, hR, chosen⟩ := Charts.selected x data pos inj
  let D := Charts.domain x
  let rows := Charts.rows x data R
  have ha := trial_folded_at2L x hr R _ (JointPrice2L.agree k) large data cs count P hit
  obtain ⟨Q, hq, hb, err⟩ := restrict_five D rows dom (fun j => data (pos j))
    B A cs (fun _ => P) hd (good R hR ha) (fun j => by
      obtain ⟨i, hi, he⟩ := chosen j
      refine ⟨i, hi.trans (congrArg (algebraMap K E2) (hx j).symm), he, ?_⟩
      change D i = _ at hi
      change rows i = _ at he
      apply (mem_agree _ _ _ _).mpr
      intro b
      rw [lane0_eq b, ← packed_fold2L D rows i (RowFold.pointK (x (pos j))) hi cs count, he, hi]
      exact (hit _ (hp j)).symm)
  rw [unique Q hq hb] at err
  exact err

abbrev degree2L' := JointPrice2L.degree
abbrev threshold2L := JointPrice2L.agree
abbrev capBits2L := JointPrice2L.bits

theorem degree2L'_eq (k : Fin 2) : degree2L' k = RowFold2L.degree2L k := by fin_cases k <;> decide

theorem chart_list2L {k : Fin 2} {u : Assignment JointDomain2L.keys} (good : Good2L u)
    {m : Nat} (hm : m ≤ 6)
    (W : Wd E2 (univ.image (JointDomain2L.coordinates u k)).card m) (C : Finset (Tup E2 m))
    (ok : ∀ P ∈ C, DegLE (degree2L' k) P ∧
      threshold2L k ≤ (agree (Charts.domain (JointDomain2L.coordinates u k)) P W).card) :
    C.card ≤ 2 ^ capBits2L k := by
  have hm' : ¬ ∃ m ≤ 6, ∃ P : Fin (2 ^ capBits2L k + 1) ↪ Tup E2 m,
      ∃ W : Wd E2 (JointDomain2L.domainSize k) m, ∃ D : Finset (JointDomain2L.Position k),
      ∃ S : Fin (2 ^ capBits2L k + 1) → Finset (JointDomain2L.Position k),
        Set.InjOn (JointDomain2L.coordinates u k) ↑D ∧ ∀ t, DegLE (degree2L' k) (P t) ∧ S t ⊆ D ∧
          (S t).card = threshold2L k ∧ ∀ i ∈ S t, ∀ b,
            (P t b).eval (embed (JointDomain2L.coordinates u k i)) = W b i := by
    have h := mt (Packed674.S2.JointDomain2L.event.choose_spec.2 (JointDomain2L.projected [] u)) good
    simp only [JointPrice2L.excluded_2L, JointPrice2L.badProduct2L, JointPrice2L.exceptional,
      mem_union, mem_product, mem_univ, mem_filter, true_and, and_true, not_or] at h
    fin_cases k
    · have hc : (JointDomain2L.words (JointDomain2L.projected [] u)).1 = JointDomain2L.coordinates u 0 := by
        unfold JointDomain2L.words JointDomain2L.coordinates; rfl
      rw [hc] at h
      exact h.1.1
    · have hc : (JointDomain2L.words (JointDomain2L.projected [] u)).2 = JointDomain2L.coordinates u 1 := by
        unfold JointDomain2L.words JointDomain2L.coordinates; rfl
      rw [hc] at h
      exact h.2.1
  let x := JointDomain2L.coordinates u k
  by_contra! h
  obtain ⟨pick⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (2 ^ capBits2L k + 1)) ≤ Fintype.card ↥C by
      rw [Fintype.card_coe, Fintype.card_fin]; exact h)
  obtain ⟨f, hf⟩ := TrialCharts2L.section_exists x
  choose S sub count using fun t => exists_subset_card_eq (ok _ (pick t).property).2
  apply hm'
  refine ⟨m, hm, pick.trans (Function.Embedding.subtype _),
    fun b j => W b (TrialCharts2L.index x j), univ.map f, fun t => (S t).map f, ?_, ?_⟩
  · intro i hi j hj he
    obtain ⟨a, _, rfl⟩ := mem_map.mp hi
    obtain ⟨b, _, rfl⟩ := mem_map.mp hj
    have e : TrialCharts2L.index x (f a) = TrialCharts2L.index x (f b) :=
      congrArg (Charts.coords x) (Subtype.ext he)
    rw [hf, hf] at e
    exact congrArg f e
  · intro t
    refine ⟨(ok _ (pick t).property).1, map_subset_map.mpr (subset_univ _),
      (card_map _).trans (count t), ?_⟩
    intro i hi b
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
    change ((pick t).val b).eval (embed (x (f j))) = W b (TrialCharts2L.index x (f j))
    rw [← TrialCharts2L.at_index, hf]
    exact (mem_agree _ _ _ _).mp (sub t hj) b

def Regular2L {k : Fin 2} (x : JointDomain2L.Position k → Word) : Prop :=
  ∃ v, Good2L v ∧ x = JointDomain2L.coordinates v k

def candidates2L {k : Fin 2} (x : JointDomain2L.Position k → Word)
    (data : JointDomain2L.Position k → ByteArray) : Finset (Tup E2 5) :=
  (Charts.choices x).biUnion fun R =>
    tupleList (Charts.domain x) (lanesWord2L (Charts.rows x data R)) (threshold2L k) (degree2L' k)

theorem candidate_deg2L {k : Fin 2} (x : JointDomain2L.Position k → Word)
    (data : JointDomain2L.Position k → ByteArray) {T : Tup E2 5}
    (h : T ∈ candidates2L x data) : DegLE (degree2L' k) T := by
  obtain ⟨R, _, mem⟩ := mem_biUnion.mp h
  exact ((mem_tupleList _ _ _ _ _).mp mem).1

theorem choices_card_le2L {k : Fin 2} (x : JointDomain2L.Position k → Word)
    (hr : ¬ Lvm6.Balanced.Repeats 19 x) : (Charts.choices x).card ≤ 2 ^ 18 := by
  have h : (Lvm6.Balanced.redundant x).card ≤ 18 :=
    Nat.le_of_lt_succ (JointDomain2L.few_redundant x hr)
  simpa only [Charts.choices, Finset.card_powerset] using Nat.pow_le_pow_right (by decide : 0 < 2) h

theorem candidate_count2L {k : Fin 2} (x : JointDomain2L.Position k → Word)
    (data : JointDomain2L.Position k → ByteArray)
    (hm : Regular2L x) (hr : ¬ Lvm6.Balanced.Repeats 19 x) :
    (candidates2L x data).card ≤ 2 ^ 95 := by
  obtain ⟨v, hv, rfl⟩ := hm
  refine le_trans (card_biUnion_le_card_mul _ _ (2 ^ capBits2L k) ?_)
    ((Nat.mul_le_mul_right _ (choices_card_le2L (JointDomain2L.coordinates v k) hr)).trans
      (by fin_cases k <;> decide))
  exact fun R _ => chart_list2L (k := k) hv (by decide : 5 ≤ 6)
    (lanesWord2L (Charts.rows (JointDomain2L.coordinates v k) data R)) _
    (fun P hp => (mem_tupleList _ _ _ _ _).mp hp)

def conflicts2L {k : Fin 2} (x : JointDomain2L.Position k → Word)
    (data : JointDomain2L.Position k → ByteArray) : Finset (ProbeVector 5 6) :=
  (((candidates2L x data) ×ˢ (candidates2L x data)).filter fun p => p.1 ≠ p.2).biUnion
    fun p => Fintype.piFinset fun _ => collisionsAt p.1 p.2

theorem conflict_count2L {k : Fin 2} (x : JointDomain2L.Position k → Word)
    (data : JointDomain2L.Position k → ByteArray)
    (hm : Regular2L x) (hr : ¬ Lvm6.Balanced.Repeats 19 x) :
    (conflicts2L x data).card ≤ (2 ^ 95 * 2 ^ 95) * ((2 ^ 16) * Fintype.card E2 ^ 5) ^ 6 := by
  have cap := candidate_count2L x data hm hr
  have prod : ((candidates2L x data) ×ˢ (candidates2L x data)).card ≤ 2 ^ 95 * 2 ^ 95 := by
    rw [card_product]
    exact Nat.mul_le_mul cap cap
  refine le_trans (card_biUnion_le_card_mul _ _ _ ?_)
    (Nat.mul_le_mul_right _ ((card_filter_le _ _).trans prod))
  intro p hp
  obtain ⟨mem, ne⟩ := mem_filter.mp hp
  obtain ⟨left, right⟩ := mem_product.mp mem
  rw [Fintype.card_piFinset_const]
  exact Nat.pow_le_pow_left ((collision_bound _ _ (candidate_deg2L x data left)
    (candidate_deg2L x data right) ne).trans (Nat.mul_le_mul_right _ (by fin_cases k <;> decide))) _

theorem distinguish2L {k : Fin 2} (x : JointDomain2L.Position k → Word)
    (data : JointDomain2L.Position k → ByteArray)
    {t : ProbeVector 5 6} (safe : t ∉ conflicts2L x data)
    {P Q : Tup E2 5} (hp : P ∈ candidates2L x data) (hq : Q ∈ candidates2L x data)
    (eq : ∀ i, probeValue P (t i) = probeValue Q (t i)) : P = Q := by
  by_contra ne
  exact safe (mem_biUnion.mpr ⟨(P, Q), mem_filter.mpr ⟨mem_product.mpr ⟨hp, hq⟩, ne⟩,
    Fintype.mem_piFinset.mpr fun i => mem_filter.mpr ⟨mem_univ _, eq i⟩⟩)

theorem dimensions2L {k : Fin 2} (x : JointDomain2L.Position k → Word)
    (hr : ¬ Lvm6.Balanced.Repeats 19 x) :
    RowFold2L.degree2L k + 3 ≤ (univ.image x).card ∧
    (univ.image x).card * (univ.image x).card ≤ 2 * Fintype.card E2 := by
  have large : (univ : Finset (JointDomain2L.Position k)).card ≤
      (univ \ JointPrice2L.redundant x).card + 18 :=
    JointPrice2L.agreement_allowance x (by decide) hr univ
  have small : (univ \ JointPrice2L.redundant x).card ≤ (univ.image x).card := by
    rw [← card_image_of_injOn (f := x) (s := univ \ JointPrice2L.redundant x)
      (fun i hi j hj => JointPrice2L.representative_inj x (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).2)]
    exact card_le_card (image_mono x (subset_univ _))
  have base : RowFold2L.degree2L k + 3 + 18 ≤ JointDomain2L.domainSize k := by fin_cases k <;> decide
  rw [card_univ, Fintype.card_fin] at large
  refine ⟨by omega, ?_⟩
  have sz : (univ.image x).card ≤ JointDomain2L.domainSize k :=
    card_image_le.trans (by rw [card_univ, Fintype.card_fin])
  exact (Nat.mul_le_mul sz sz).trans (by rw [card_E2]; fin_cases k <;> decide)

theorem path_lists2L {k : Fin 2} (x : JointDomain2L.Position k → Word)
    (hm : Regular2L x) {m t : Nat} (p : ProbePath m t) (h : m ≤ 6)
    (Q : Wd E2 (univ.image x).card (m + 1)) (A : Nat) (ha : threshold2L k ≤ A) :
    ProbePath.lists (Charts.domain x) (degree2L' k) (2 ^ capBits2L k) p Q A := by
  have bound {r : Nat} (hr : r ≤ 6) (V : Wd E2 (univ.image x).card (r + 1))
      (a : Nat) (hh : threshold2L k ≤ a) (t : ChallengePair) :
      (foldList (Charts.domain x) V a (degree2L' k) t).card ≤ 2 ^ capBits2L k := by
    obtain ⟨v, hv, rfl⟩ := hm
    refine chart_list2L (k := k) hv hr (foldQ (Charts.domain (JointDomain2L.coordinates v k)) t.1 t.2 V) _ ?_
    intro P hp
    obtain ⟨deg, count⟩ := (mem_tupleList _ _ _ _ _).mp hp
    exact ⟨deg, hh.trans count⟩
  induction p generalizing A with
  | last c => exact bound h Q A ha
  | step j c g tail ih => exact ⟨bound h Q A ha, fun _ => ih (by omega) _ _ (by omega)⟩

def toBEEPPath : {m k : Nat} → JointPrice2L.ProbePath2L m k → ProbePath m k
  | _, _, .last c => .last c
  | _, _, .step j c g tail => .step j c g (toBEEPPath tail)

theorem toBEEPPath_valid {m k : Nat} (p : JointPrice2L.ProbePath2L m k)
    (h : JointPrice2L.ProbePath2L.valid p) : ProbePath.valid (toBEEPPath p) := by
  induction p with
  | last c => exact h
  | step j c g tail ih => exact ⟨h.1, h.2.1, ih h.2.2⟩

theorem toBEEPPath_reserve (g : Nat) :
    ProbePath.reserve g = JointPrice2L.ProbePath2L.reserve g := by
  simp only [ProbePath.reserve, JointPrice2L.ProbePath2L.reserve, card_E2, JointPrice2L.cardE2]

theorem toBEEPPath_mass (d L : Nat) {m k : Nat} (p : JointPrice2L.ProbePath2L m k) :
    ProbePath.mass d L (toBEEPPath p) = JointPrice2L.ProbePath2L.mass d L p := by
  have hsr (m' k' c : Nat) :
      Adaptive.seedRate d m' k' L (ProbePath.cutoff c) =
        JointPrice2L.seedRate d m' k' L (JointPrice2L.ProbePath2L.cutoff c) := by
    simp only [Adaptive.seedRate, JointPrice2L.seedRate, ProbePath.cutoff,
      JointPrice2L.ProbePath2L.cutoff, Adaptive.tripleCount, JointPrice2L.tripleCount,
      Adaptive.tripleFloor, JointPrice2L.tripleFloor, card_E2, JointPrice2L.cardE2]
  induction p with
  | last c => exact hsr _ _ c
  | step j c g tail ih =>
    simp only [toBEEPPath, ProbePath.mass, JointPrice2L.ProbePath2L.mass, hsr, ih, toBEEPPath_reserve]

def beepProbes2L (k : Fin 2) : ProbePath 4 6 := toBEEPPath (JointPrice2L.probes k)

theorem valid_beepProbes2L (k : Fin 2) : ProbePath.valid (beepProbes2L k) :=
  toBEEPPath_valid _ (JointPrice2L.valid_probes_2L k)

theorem spare_beep2L (k : Fin 2) :
    ProbePath.mass (degree2L' k) (2 ^ capBits2L k) (beepProbes2L k) + 1 / (2 ^ 256 : ℝ≥0) ≤
      ProbePath.reserve (JointPrice2L.seed k) := by
  rw [beepProbes2L, toBEEPPath_mass, toBEEPPath_reserve]
  exact JointPrice2L.spare_2L k

def seedWindow2L {k : Fin 2} (x : JointDomain2L.Position k → Word)
    (Q : Wd E2 (univ.image x).card 5) (A : Nat) : Finset (Fin 36 → E2) :=
  BEEP.window (BEEP.packProbes 4 6) (ProbePath.bad (Charts.domain x) (degree2L' k) (beepProbes2L k) Q A)

theorem fullProbes2L_inj : Function.Injective fullProbes2L := by
  intro d e h
  apply BEEP.pack_inj 4 6
  refine Prod.ext (funext fun i => Prod.ext ?_ (funext fun j => ?_)) (funext fun i => ?_)
  · simpa only [fullProbes2L] using congrArg Prod.fst (congrFun h i)
  · simpa only [fullProbes2L, Fin.cons_succ] using congrFun (congrArg Prod.snd (congrFun h i)) j.succ
  · simpa only [fullProbes2L, Fin.cons_zero] using congrFun (congrArg Prod.snd (congrFun h i)) 0

theorem conflict_rate2L {k : Fin 2} (x : JointDomain2L.Position k → Word)
    (data : JointDomain2L.Position k → ByteArray)
    (hm : Regular2L x) (hr : ¬ Lvm6.Balanced.Repeats 19 x) :
    density (BEEP.window fullProbes2L (conflicts2L x data)) ≤ 1 / 2 ^ 256 := by
  have bound : (BEEP.window fullProbes2L (conflicts2L x data)).card ≤ (conflicts2L x data).card :=
    card_le_card_of_injOn _ (fun d hd => (BEEP.window_mem _ _ _).mp hd) fullProbes2L_inj.injOn
  rw [density, Fintype.card_fun, Fintype.card_fin, card_E2,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have h := bound.trans (conflict_count2L x data hm hr)
  rw [card_E2] at h
  have hpow : (2 ^ 95 * 2 ^ 95) * (2 ^ 16 * (2 ^ 128) ^ 5) ^ 6 * 2 ^ 256 ≤ (2 ^ 128) ^ 36 := by
    rw [← pow_add, ← pow_mul 2 128 5, ← pow_add, ← pow_mul, ← pow_add, ← pow_add, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact_mod_cast (Nat.mul_le_mul_right (2 ^ 256) h).trans hpow

def jointWindow2L {k : Fin 2} (x : JointDomain2L.Position k → Word)
    (data : JointDomain2L.Position k → ByteArray)
    (Q : Wd E2 (univ.image x).card 5) (A : Nat) : Finset (Fin 36 → E2) :=
  seedWindow2L x Q A ∪ BEEP.window fullProbes2L (conflicts2L x data)

theorem joint_card2L {k : Fin 2} (x : JointDomain2L.Position k → Word)
    (data : JointDomain2L.Position k → ByteArray)
    (hm : Regular2L x) (hr : ¬ Lvm6.Balanced.Repeats 19 x)
    (Q : Wd E2 (univ.image x).card 5) (A : Nat) (ha : threshold2L k ≤ A) :
    (jointWindow2L x data Q A).card * 2 ^ 128 ≤ JointPrice2L.seed k * (2 ^ 128) ^ 36 := by
  have rate : density (jointWindow2L x data Q A) ≤ ProbePath.reserve (JointPrice2L.seed k) := by
    obtain ⟨big, size⟩ := dimensions2L x hr
    refine (union_density _ _).trans ((add_le_add ?_ (conflict_rate2L x data hm hr)).trans (spare_beep2L k))
    exact (BEEP.density_window _ _ _ (BEEP.pack_inj 4 6) (BEEP.pack_card 4 6).symm).trans
      (ProbePath.path_bound _ _ _ _ (by rw [degree2L'_eq]; exact big) size
        (valid_beepProbes2L k) (path_lists2L x hm _ (by decide) Q A ha))
  rw [density, ProbePath.reserve, Fintype.card_fun, Fintype.card_fin, card_E2,
    div_le_div_iff₀ (by positivity) (by positivity)] at rate
  exact_mod_cast rate

abbrev LayerState2L {k : Fin 2} (x : JointDomain2L.Position k → Word) (m : Nat) :=
  BEEP.State (univ.image x).card m

def tail₃ (k : Fin 2) : ProbePath 0 10 := .last (JointPrice2L.cuts k 4)
def tail₂ (k : Fin 2) : ProbePath 1 9 := .step 1 (JointPrice2L.cuts k 3) (JointPrice2L.seed k) (tail₃ k)
def tail₁ (k : Fin 2) : ProbePath 2 8 := .step 1 (JointPrice2L.cuts k 2) (JointPrice2L.seed k) (tail₂ k)
def tail₀ (k : Fin 2) : ProbePath 3 7 := .step 1 (JointPrice2L.cuts k 1) (JointPrice2L.seed k) (tail₁ k)

theorem beepProbes2L_eq (k : Fin 2) :
    beepProbes2L k = .step 1 (JointPrice2L.cuts k 0) (JointPrice2L.seed k) (tail₀ k) := rfl

def floor2L (k : Fin 2) (i : Nat) : Nat := threshold2L k + 2 + i

def next2L {k : Fin 2} (x : JointDomain2L.Position k → Word) {m n : Nat} (i : Nat)
    (s : LayerState2L x (m + 1)) (r : BEEP.Round n) : LayerState2L x m :=
  BEEP.shift (Charts.domain x) (degree2L' k) (floor2L k i) s r.data r.a r.b

def event₀ {k : Fin 2} (x : JointDomain2L.Position k → Word) (s : LayerState2L x 5) (r : RoundData) :=
  BEEP.stepWindow (Charts.domain x) (degree2L' k) (floor2L k 0)
    (JointPrice2L.cuts k 0) (JointPrice2L.seed k) (k := 6) (tail₀ k) s r
def event₁ {k : Fin 2} (x : JointDomain2L.Position k → Word) (s : LayerState2L x 4) (r : RoundData) :=
  BEEP.stepWindow (Charts.domain x) (degree2L' k) (floor2L k 1)
    (JointPrice2L.cuts k 1) (JointPrice2L.seed k) (k := 7) (tail₁ k) s r
def event₂ {k : Fin 2} (x : JointDomain2L.Position k → Word) (s : LayerState2L x 3) (r : RoundData) :=
  BEEP.stepWindow (Charts.domain x) (degree2L' k) (floor2L k 2)
    (JointPrice2L.cuts k 2) (JointPrice2L.seed k) (k := 8) (tail₂ k) s r
def event₃ {k : Fin 2} (x : JointDomain2L.Position k → Word) (s : LayerState2L x 2) (r : RoundData) :=
  BEEP.stepWindow (Charts.domain x) (degree2L' k) (floor2L k 3)
    (JointPrice2L.cuts k 3) (JointPrice2L.seed k) (k := 9) (tail₃ k) s r
def event₄ {k : Fin 2} (x : JointDomain2L.Position k → Word) (s : LayerState2L x 1) (r : RoundData) :=
  BEEP.finalWindow (Charts.domain x) (degree2L' k) (floor2L k 4) 10 (JointPrice2L.cuts k 4) s r

def Assigned2L {k : Fin 2} (x : JointDomain2L.Position k → Word) (L : Log) (p : Plan)
    (s : LayerState2L x 5) (b : Exec2L.Block2L) : Prop :=
  let t := next2L x 0 s b.first
  let u := next2L x 1 t b.second
  let v := next2L x 2 u b.third
  let w := next2L x 3 v b.fourth
  (∃ events, seedWindow2L x s.word (floor2L k 0) ⊆ events ∧
    b.seed.Assigned L p (JointPrice2L.seed k) events) ∧
  b.first.segment.Assigned L p (priceAt2L (Replay2L.tree2L k) 0) (event₀ x s b.first.data) ∧
  b.second.segment.Assigned L p (priceAt2L (Replay2L.tree2L k) 1) (event₁ x t b.second.data) ∧
  b.third.segment.Assigned L p (priceAt2L (Replay2L.tree2L k) 2) (event₂ x u b.third.data) ∧
  b.fourth.segment.Assigned L p (priceAt2L (Replay2L.tree2L k) 3) (event₃ x v b.fourth.data) ∧
  b.last.segment.Assigned L p (priceAt2L (Replay2L.tree2L k) 4) (event₄ x w b.last.data)

def endpoint2L {k : Fin 2} (x : JointDomain2L.Position k → Word) (s : LayerState2L x 5)
    (b : Exec2L.Block2L) : LayerState2L x 0 :=
  next2L x 4 (next2L x 3 (next2L x 2 (next2L x 1 (next2L x 0 s b.first) b.second) b.third) b.fourth) b.last

theorem seed_clear2L (A : Nat) {l : Fin 2} (x : JointDomain2L.Position l → Word)
    (s : BEEP.State (univ.image x).card 5) (r : RoundData) (v : Fin 36 → E2)
    (read : ∀ i, readAt r (BEEP.packProbes 4 6 v i)) (clear : v ∉ seedWindow2L x s.word A) :
    BEEP.prepared (Charts.domain x) (degree2L' l) A s r (beepProbes2L l) := by
  rw [seedWindow2L, BEEP.mem_window] at clear
  exact ⟨_, clear, read⟩

theorem event₀_card {k : Fin 2} (x : JointDomain2L.Position k → Word) (s : LayerState2L x 5) (r : RoundData) :
    (event₀ x s r).card * 2 ^ 128 ≤ priceAt2L (Replay2L.tree2L k) 0 * (2 ^ 128) ^ 7 := by
  have hp := Exec2L.price_eq_cuts2L k 0
  change priceAt2L (Replay2L.tree2L k) 0 = JointPrice2L.cuts k 0 + 2 + JointPrice2L.seed k at hp
  rw [hp]; exact BEEP.step_card _ _ _ _ _ _ _ _

theorem event₁_card {k : Fin 2} (x : JointDomain2L.Position k → Word) (s : LayerState2L x 4) (r : RoundData) :
    (event₁ x s r).card * 2 ^ 128 ≤ priceAt2L (Replay2L.tree2L k) 1 * (2 ^ 128) ^ 6 := by
  have hp := Exec2L.price_eq_cuts2L k 1
  change priceAt2L (Replay2L.tree2L k) 1 = JointPrice2L.cuts k 1 + 2 + JointPrice2L.seed k at hp
  rw [hp]; exact BEEP.step_card _ _ _ _ _ _ _ _

theorem event₂_card {k : Fin 2} (x : JointDomain2L.Position k → Word) (s : LayerState2L x 3) (r : RoundData) :
    (event₂ x s r).card * 2 ^ 128 ≤ priceAt2L (Replay2L.tree2L k) 2 * (2 ^ 128) ^ 5 := by
  have hp := Exec2L.price_eq_cuts2L k 2
  change priceAt2L (Replay2L.tree2L k) 2 = JointPrice2L.cuts k 2 + 2 + JointPrice2L.seed k at hp
  rw [hp]; exact BEEP.step_card _ _ _ _ _ _ _ _

theorem event₃_card {k : Fin 2} (x : JointDomain2L.Position k → Word) (s : LayerState2L x 2) (r : RoundData) :
    (event₃ x s r).card * 2 ^ 128 ≤ priceAt2L (Replay2L.tree2L k) 3 * (2 ^ 128) ^ 4 := by
  have hp := Exec2L.price_eq_cuts2L k 3
  change priceAt2L (Replay2L.tree2L k) 3 = JointPrice2L.cuts k 3 + 2 + JointPrice2L.seed k at hp
  rw [hp]; exact BEEP.step_card _ _ _ _ _ _ _ _

theorem event₄_card {k : Fin 2} (x : JointDomain2L.Position k → Word) (s : LayerState2L x 1) (r : RoundData) :
    (event₄ x s r).card * 2 ^ 128 ≤ priceAt2L (Replay2L.tree2L k) 4 * (2 ^ 128) ^ 2 := by
  have hp := Exec2L.price_eq_cuts2L k 4
  change priceAt2L (Replay2L.tree2L k) 4 = JointPrice2L.cuts k 4 + 2 at hp
  rw [hp]; exact BEEP.final_card _ _ _ _ _ _ _

theorem forward2L {k : Fin 2} (x : JointDomain2L.Position k → Word) (s : LayerState2L x 5)
    (b : Exec2L.Block2L) {L : Log} {p : Plan}
    (obs : b.Observed L k) (clean : ¬ FullBad L) (live : (book p L).failed = false)
    (scheduled : Assigned2L x L p s b)
    (start : BEEP.safe (Charts.domain x) (degree2L' k) (threshold2L k + 1) s b.first.data.cs) :
    BEEP.safe (Charts.domain x) (degree2L' k) (threshold2L k + 6) (endpoint2L x s b) b.last.out := by
  obtain ⟨seed, first, second, third, fourth, last⟩ := obs
  obtain ⟨⟨events, sub, initialFact⟩, test₀, test₁, test₂, test₃, test₄⟩ := scheduled
  have ready := seed_clear2L (floor2L k 0) x s b.first.data b.seed.fields b.probes
    (fun h => Segment.clear seed clean live initialFact (sub h))
  rw [beepProbes2L_eq] at ready
  obtain ⟨cs₁, add₁, new₁⟩ := b.link₀
  obtain ⟨cs₂, add₂, new₂⟩ := b.link₁
  obtain ⟨cs₃, add₃, new₃⟩ := b.link₂
  obtain ⟨cs₄, add₄, new₄⟩ := b.link₃
  let D := Charts.domain x
  let d := degree2L' k
  let g := JointPrice2L.seed k
  let t := next2L x 0 s b.first
  let u := next2L x 1 t b.second
  let v := next2L x 2 u b.third
  let w := next2L x 3 v b.fourth
  obtain ⟨i₁, h₁⟩ := BEEP.step_clear D d (floor2L k 0) (k := 6) (JointPrice2L.cuts k 0) g (tail₀ k) s
    b.first.data b.second.data _ _ _ b.first.pair cs₁ add₁ new₁ start ready
    (Segment.clear first clean live test₀)
  obtain ⟨i₂, h₂⟩ := BEEP.step_clear D d (floor2L k 1) (k := 7) (JointPrice2L.cuts k 1) g (tail₁ k) t
    b.second.data b.third.data _ _ _ b.second.pair cs₂ add₂ new₂ i₁ h₁
    (Segment.clear second clean live test₁)
  obtain ⟨i₃, h₃⟩ := BEEP.step_clear D d (floor2L k 2) (k := 8) (JointPrice2L.cuts k 2) g (tail₂ k) u
    b.third.data b.fourth.data _ _ _ b.third.pair cs₃ add₃ new₃ i₂ h₂
    (Segment.clear third clean live test₂)
  obtain ⟨i₄, h₄⟩ := BEEP.step_clear D d (floor2L k 3) (k := 9) (JointPrice2L.cuts k 3) g (tail₃ k) v
    b.fourth.data b.last.data _ _ _ b.fourth.pair cs₄ add₄ new₄ i₃ h₃
    (Segment.clear fourth clean live test₃)
  exact BEEP.final_clear D d (floor2L k 4) 10 (JointPrice2L.cuts k 4) w b.last.data _ _ _ b.last.pair
    i₄ h₄ (Segment.clear last clean live test₄)

theorem good2L {k : Fin 2} (x : JointDomain2L.Position k → Word) (s : LayerState2L x 5)
    (b : Exec2L.Block2L) {L : Log} {p : Plan}
    (obs : b.Observed L k) (clean : ¬ FullBad L) (live : (book p L).failed = false)
    (scheduled : Assigned2L x L p s b)
    (start : BEEP.safe (Charts.domain x) (degree2L' k) (threshold2L k + 1) s b.first.data.cs)
    (P : Tup E2 0) (deg : DegLE (degree2L' k) P) (holds : Adaptive.passes b.last.out P)
    (eq : (endpoint2L x s b).weight P = (endpoint2L x s b).claim)
    (enough : threshold2L k + 6 ≤ (agree (Charts.domain x) P
      (foldsQ (Charts.domain x) (m := 0) 5 (b.challenges.toList.map roundOf) s.word)).card) :
    ¬ pulls (Charts.domain x) (m := 0) (floor2L k) (degree2L' k) 0 5
        (b.challenges.toList.map roundOf) s.word s.reject P := by
  have inv := forward2L x s b obs clean live scheduled start
  exact BEEP.close _ _ _ (endpoint2L x s b) b.last.out P inv deg enough holds eq

def pureData2L (k : Fin 2) (pre : Log) (root : Digest) (j : JointDomain2L.Position k) :=
  (prefixRow2L (Replay2L.tree2L k) pre root j.val).getD .empty

theorem sites_pure2L {k : Fin 2} {pre : Log} {root : Digest} {x : JointDomain2L.Position k → Word}
    {b : Exec2L.Block2L} {P : E2[X]}
    (j : JointDomain2L.Position k) (h : j ∈ sites2L k pre root x b.challenges P) :
    result2L (x j) b.challenges (pureData2L k pre root j) = P.eval (embed (x j)) := by
  obtain ⟨row, hit, eq⟩ := (mem_filter.mp h).2
  change result2L (x j) b.challenges (pureData2L k pre root j) = P.eval (algebraMap K E2 (wK (x j)))
  rw [pureData2L, hit, Option.getD_some, eq]

def blockAlphas2L (b : Exec2L.Block2L) : Terminal2L.Block2L :=
  ![b.first.a, b.second.a, b.third.a, b.fourth.a, b.last.a]

structure Equations2L (L : Log) (k : Fin 2) (s : PartialOpening2L) (b : Exec2L.Block2L)
    (W : Tup E2 5 →ₗ[E2] E2) (P : E2[X]) : Prop where
  observed : b.Observed L k
  probes : ∀ i, fullRead2L b.first.data.cs (fullProbes2L b.seed.fields i)
  holds : Adaptive.passes b.last.out (m := 0) (fun _ => P)
  target : Terminal2L.projected2L (blockAlphas2L b) W P = b.claim s.target.toE2

theorem Equations2L.endpoint {L : Log} {k : Fin 2} {s : PartialOpening2L} {b : Exec2L.Block2L}
    {W : Tup E2 5 →ₗ[E2] E2} {P : E2[X]}
    (h : Equations2L L k s b W P) (x : JointDomain2L.Position k → Word)
    (a : LayerState2L x 5) (hw : a.weight = W) (hc : a.claim = s.target.toE2) :
    (endpoint2L x a b).weight (fun _ => P) = (endpoint2L x a b).claim := by
  have hw' : (endpoint2L x a b).weight (fun _ => P) = Terminal2L.projected2L (blockAlphas2L b) a.weight P := by
    simp only [endpoint2L, next2L, BEEP.shift, Terminal2L.projected2L, blockAlphas2L,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, LinearMap.comp_apply]
    exact congrArg _ (rfl : (fun _ : Fin 0 → Bool => P) = BEEP.constantTuple P)
  have hc' : (endpoint2L x a b).claim = b.claim a.claim := by
    simp only [endpoint2L, next2L, BEEP.shift, Exec2L.Block2L.claim]
  rw [hw', hc', hw, hc, h.target]

def Candidate2L (k : Fin 2) (x : JointDomain2L.Position k → Word)
    (data : JointDomain2L.Position k → ByteArray)
    (W : Tup E2 5 →ₗ[E2] E2) (claim : E2) (cs : List Sample) (T : Tup E2 5) : Prop :=
  W T = claim ∧ Adaptive.passes cs T ∧ ∃ R ∈ Charts.choices x,
    threshold2L k + 1 ≤ (agree (Charts.domain x) T (lanesWord2L (Charts.rows x data R))).card

def initialLayer2L (k : Fin 2) (x : JointDomain2L.Position k → Word)
    (data : JointDomain2L.Position k → ByteArray)
    (W : Tup E2 5 →ₗ[E2] E2) (claim : E2) (cs : List Sample)
    (R : Finset (JointDomain2L.Position k)) : LayerState2L x 5 :=
  ⟨lanesWord2L (Charts.rows x data R), W, claim, fun T => ¬ Candidate2L k x data W claim cs T⟩

theorem initial_safe2L (k : Fin 2) (x : JointDomain2L.Position k → Word)
    (data : JointDomain2L.Position k → ByteArray)
    (W : Tup E2 5 →ₗ[E2] E2) (claim : E2) (cs : List Sample)
    (R : Finset (JointDomain2L.Position k)) (h : R ∈ Charts.choices x) :
    BEEP.safe (Charts.domain x) (degree2L' k) (threshold2L k + 1)
      (initialLayer2L k x data W claim cs R) cs := by
  intro T _ enough bad eq
  exact bad.1 ⟨eq, bad.2, R, h, enough⟩

def JointAssigned2L {k : Fin 2} (x : JointDomain2L.Position k → Word)
    (data : JointDomain2L.Position k → ByteArray)
    (L : Log) (p : Plan) (s : LayerState2L x 5) (b : Exec2L.Block2L) : Prop :=
  let t := next2L x 0 s b.first
  let u := next2L x 1 t b.second
  let v := next2L x 2 u b.third
  let w := next2L x 3 v b.fourth
  b.seed.Assigned L p (JointPrice2L.seed k) (jointWindow2L x data s.word (floor2L k 0)) ∧
  b.first.segment.Assigned L p (priceAt2L (Replay2L.tree2L k) 0) (event₀ x s b.first.data) ∧
  b.second.segment.Assigned L p (priceAt2L (Replay2L.tree2L k) 1) (event₁ x t b.second.data) ∧
  b.third.segment.Assigned L p (priceAt2L (Replay2L.tree2L k) 2) (event₂ x u b.third.data) ∧
  b.fourth.segment.Assigned L p (priceAt2L (Replay2L.tree2L k) 3) (event₃ x v b.fourth.data) ∧
  b.last.segment.Assigned L p (priceAt2L (Replay2L.tree2L k) 4) (event₄ x w b.last.data)

theorem JointAssigned2L.assigned {k : Fin 2} {x : JointDomain2L.Position k → Word}
    {data : JointDomain2L.Position k → ByteArray} {L : Log} {p : Plan}
    {s : LayerState2L x 5} {b : Exec2L.Block2L}
    (h : JointAssigned2L x data L p s b) : Assigned2L x L p s b :=
  ⟨⟨_, fun _ m => mem_union_left _ m, h.1⟩, h.2⟩

def select2L {k : Fin 2} (x : JointDomain2L.Position k → Word)
    (data : JointDomain2L.Position k → ByteArray) (cs : List Sample) : Tup E2 5 :=
  if h : ∃ T ∈ candidates2L x data, Adaptive.passes cs T then h.choose else 0

theorem select_eq2L {k : Fin 2} (x : JointDomain2L.Position k → Word)
    (data : JointDomain2L.Position k → ByteArray)
    {L : Log} {b : Exec2L.Block2L} {s : PartialOpening2L} {W : Tup E2 5 →ₗ[E2] E2} {P : E2[X]}
    (h : Equations2L L k s b W P) {T : Tup E2 5} (deg : DegLE (degree2L' k) T)
    (cand : Candidate2L k x data W s.target.toE2 b.first.data.cs T)
    {p : Plan} (clean : ¬ FullBad L) (live : (book p L).failed = false)
    (Q : Wd E2 (univ.image x).card 5)
    (assigned : b.seed.Assigned L p (JointPrice2L.seed k) (jointWindow2L x data Q (floor2L k 0))) :
    select2L x data b.first.data.cs = T := by
  obtain ⟨_, checks, R, hR, large⟩ := cand
  have mem : T ∈ candidates2L x data := mem_biUnion.mpr ⟨R, hR, (mem_tupleList _ _ _ _ _).mpr
    ⟨deg, (Nat.le_add_right _ _).trans large⟩⟩
  have ex : ∃ U ∈ candidates2L x data, Adaptive.passes b.first.data.cs U := ⟨T, mem, checks⟩
  have bound := Segment.clear h.observed.1 clean live assigned
  have safe : fullProbes2L b.seed.fields ∉ conflicts2L x data :=
    fun m => bound (mem_union_right _ ((BEEP.window_mem _ _ _).mpr m))
  rw [select2L, dite_eq_left ex]
  apply distinguish2L x data safe ex.choose_spec.1 mem
  intro i
  obtain ⟨check, read, eq⟩ := h.probes i
  rw [eq]
  exact (ex.choose_spec.2 check read).trans (checks check read).symm

theorem pure_candidate2L {L : Log} {k : Fin 2} {b : Exec2L.Block2L} {pre : Log} {v : PartialOpening2L}
    {x : JointDomain2L.Position k → Word} {P : E2[X]} {W : Tup E2 5 →ₗ[E2] E2}
    (settled : Equations2L L k v b W P) (deg : P.natDegree ≤ degree2L' k) (clean : ¬ FullBad L)
    (hr : ¬ Lvm6.Balanced.Repeats (repeatBound2L k) x)
    (large : threshold2L k + (JointPrice2L.pad k + 1) ≤ (sites2L k pre v.next.1 x b.challenges P).card)
    {p : Plan} (live : (book p L).failed = false)
    (scheduled : JointAssigned2L x (pureData2L k pre v.next.1) L p
      (initialLayer2L k x (pureData2L k pre v.next.1) W v.target.toE2 b.first.data.cs ∅) b) :
    let T := select2L x (pureData2L k pre v.next.1) b.first.data.cs
    DegLE (degree2L' k) T ∧ Candidate2L k x (pureData2L k pre v.next.1) W v.target.toE2 b.first.data.cs T := by
  let data := pureData2L k pre v.next.1
  let S := sites2L k pre v.next.1 x b.challenges P
  let A := initialLayer2L k x data W v.target.toE2 b.first.data.cs ∅
  have enough := trial_folded_at2L x hr ∅ S (threshold2L k) large data b.challenges rfl P
    (sites_pure2L (b := b))
  have hd : DegLE (degree2L' k) (fun _ : Fin 0 → Bool => P) := fun _ => deg
  have g := good2L x A b settled.observed clean live scheduled.assigned
    (initial_safe2L _ _ _ _ _ _ _ (Finset.empty_mem_powerset _)) _ hd settled.holds
    (settled.endpoint x A rfl rfl) enough
  let B := fun T => ¬ Candidate2L k x data W v.target.toE2 b.first.data.cs T
  have lift := five_lift (Charts.domain x) (Charts.rows x data ∅) (degree2L' k) B (floor2L k) b.challenges
  obtain ⟨T, ht, _, hb⟩ := lift (fun _ => P) ∅ 0 hd (by simp) g
  have cand := not_not.mp hb
  have eq := select_eq2L x data settled ht cand clean live
    (lanesWord2L (Charts.rows x data ∅)) scheduled.1
  subst T
  exact ⟨ht, cand⟩

theorem recover_rows2L {L : Log} {k : Fin 2} {b : Exec2L.Block2L} {pre : Log} {v : PartialOpening2L}
    {x : JointDomain2L.Position k → Word} {P : E2[X]} {W : Tup E2 5 →ₗ[E2] E2}
    (settled : Equations2L L k v b W P) (deg : P.natDegree ≤ degree2L' k) (clean : ¬ FullBad L)
    (pts : ∀ j : JointDomain2L.Position k, ∀ z, ((Replay2L.tree2L k).point2L j.val).runLog L = some z → z = (x j).toNat)
    (hr : ¬ Lvm6.Balanced.Repeats (repeatBound2L k) x)
    (large : threshold2L k + (JointPrice2L.pad k + 1) ≤ (sites2L k pre v.next.1 x b.challenges P).card)
    (hidden : ((sites2L k pre v.next.1 x b.challenges P).filter fun j =>
      ((Replay2L.tree2L k).point2L j.val).runLog L = none).card ≤ slack2L)
    (plan : Finset (JointDomain2L.Position k) → Plan)
    (live : ∀ R ∈ Charts.choices x, (book (plan R) L).failed = false)
    (scheduled : ∀ R ∈ Charts.choices x, JointAssigned2L x (pureData2L k pre v.next.1) L (plan R)
      (initialLayer2L k x (pureData2L k pre v.next.1) W v.target.toE2 b.first.data.cs R) b) :
    let T := select2L x (pureData2L k pre v.next.1) b.first.data.cs
    W T = v.target.toE2 ∧ TrialMatches2L k L pre v.next.1 b.challenges P T x := by
  let data := pureData2L k pre v.next.1
  have empty : ∅ ∈ Charts.choices x := Finset.empty_mem_powerset _
  obtain ⟨ht, cand⟩ := pure_candidate2L settled deg clean hr large (live _ empty) (scheduled _ empty)
  have hd : DegLE (degree2L' k) (fun _ : Fin 0 → Bool => P) := fun _ => deg
  refine ⟨cand.1, trial_matches_of_pulls2L (A := floor2L k)
    (fun i => (ht i).trans (le_of_eq (degree2L'_eq k)))
    pts hr hidden large rfl hd
    (fun Q => ¬ Candidate2L k x data W v.target.toE2 b.first.data.cs Q) ?_ ?_⟩
  · intro Q hq ok
    exact (select_eq2L x data settled hq (not_not.mp ok) clean (live _ empty)
      (lanesWord2L (Charts.rows x data ∅)) (scheduled _ empty).1).symm
  · intro R hR enough
    let A := initialLayer2L k x data W v.target.toE2 b.first.data.cs R
    exact good2L x A b settled.observed clean (live R hR) (scheduled R hR).assigned
      (initial_safe2L _ _ _ _ _ _ _ hR) _ hd settled.holds (settled.endpoint x A rfl rfl) enough

/-! ### 5. 2-layer `SeedPlan2L`, `Feed2L` (5 rounds), `Route2L`, and `exceptions2L` -/

attribute [local irreducible] JointDomain2L.maskLimit

def rowsBefore2L (L : Log) (k : Fin 2) (cutoff : Nat) (root : Digest) (j : JointDomain2L.Position k) :=
  (prefixRow2L (Replay2L.tree2L k) (L.take cutoff) root j.val).getD .empty

def seedData2L (k : Fin 2) (pre : Log) (root : Digest) (j : JointDomain2L.Position k) :=
  (prefixRow2L (Replay2L.tree2L k) (frozenPrefix pre root) root j.val).getD .empty

theorem mask_slot2L {u : Assignment JointDomain2L.keys} (k : Fin 2)
    (hr : ¬ Lvm6.Balanced.Repeats 19 (JointDomain2L.coordinates u k)) :
    Nonempty (↥(Charts.choices (JointDomain2L.coordinates u k)) ↪ Fin (JointDomain2L.maskLimit u)) := by
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_coe, Fintype.card_fin]
  exact JointDomain2L.choices_le k hr

def chartAt2L (u : Assignment JointDomain2L.keys) (k : Fin 2) (i : Fin (JointDomain2L.maskLimit u))
    (hr : ¬ Lvm6.Balanced.Repeats 19 (JointDomain2L.coordinates u k)) :
    Finset (JointDomain2L.Position k) :=
  if h : ∃ R, (mask_slot2L k hr).some R = i then h.choose.val else ∅

theorem chartAt_slot2L (u : Assignment JointDomain2L.keys) (k : Fin 2)
    (hr : ¬ Lvm6.Balanced.Repeats 19 (JointDomain2L.coordinates u k))
    (R : ↥(Charts.choices (JointDomain2L.coordinates u k))) :
    chartAt2L u k ((mask_slot2L k hr).some R) hr = R.val := by
  let f := (mask_slot2L k hr).some
  have ex : ∃ S, f S = f R := ⟨R, rfl⟩
  rw [chartAt2L, dite_eq_left ex]
  exact congrArg Subtype.val (f.injective ex.choose_spec)

attribute [local irreducible] seedData2L jointWindow2L lanesWord2L Charts.rows rowsBefore2L
  Wire.seedRoot Wire.seedQuery

def jointSeedTest2L {k : Fin 2} (x : JointDomain2L.Position k → Word)
    (hm : Regular2L x) (hr : ¬ Lvm6.Balanced.Repeats 19 x)
    (R : Finset (JointDomain2L.Position k)) : Dispatch := fun pre q _ =>
  let data := seedData2L k pre (win q (q.size - 40))
  let word := lanesWord2L (Charts.rows x data R)
  Test.fields (JointPrice2L.seed k) (jointWindow2L x data word (floor2L k 0))
    (joint_card2L x data hm hr word _ (by unfold floor2L; omega))

theorem joint_seed_assigned2L {k : Fin 2} (x : JointDomain2L.Position k → Word)
    (hm : Regular2L x) (hr : ¬ Lvm6.Balanced.Repeats 19 x) (R : Finset (JointDomain2L.Position k))
    {L : Log} {j : Fin L.length} {c : Wire.Cursor} {s : BEEP.Segment 36} {r : Nat}
    (clean : ¬ FullBad L) (size : c.k + 40 ≤ c.pi.size)
    (sep : ¬ Layer2L.IsMerkleSize s.query.size) (query : s.query = Wire.seedQuery c)
    {t : Log} (hist : History L s.query t)
    (root : Root2L.TrialRoot2L (Replay2L.tree2L k) L (Wire.seedRoot c) j) (cut : r = j.val + 1)
    (f : Dispatch)
    (select : ∀ pre tail, L = (pre ++ [(s.query, s.draw 0)]) ++ tail →
      (∃ a b, ((Replay2L.tree2L k).pair 1 a b, Wire.seedRoot c) ∈ pre) →
      f pre s.query t = jointSeedTest2L x hm hr R pre s.query t) :
    s.Assigned L (Machine.schedule (demands2L f)) (JointPrice2L.seed k)
      (jointWindow2L x (rowsBefore2L L k r (Wire.seedRoot c))
        (lanesWord2L (Charts.rows x (rowsBefore2L L k r (Wire.seedRoot c)) R)) (floor2L k 0)) := by
  refine fields2L (n := 35) (s := s) hist clean f (JointPrice2L.seed k) _ sep
    (joint_card2L x (rowsBefore2L L k r (Wire.seedRoot c)) hm hr
      (lanesWord2L (Charts.rows x (rowsBefore2L L k r (Wire.seedRoot c)) R)) (floor2L k 0)
      (by unfold floor2L; omega)) ?_
  intro pre tail eq
  have cap : s.query.size ≤ queryCap := hist.capped
  have here : pre.length < L.length := by rw [eq]; simp
  have get : L[pre.length].1 = Wire.seedQuery c := by
    have e : L[pre.length]? = some (s.query, s.draw 0) := by rw [eq]; simp
    rw [List.getElem?_eq_getElem here, Option.some.injEq] at e
    rw [e, query]
  obtain ⟨a, b, e⟩ := root.query
  have mem := Wire.seed_before c size (query ▸ cap) clean ⟨pre.length, here⟩ get
    (List.mem_iff_getElem.mpr ⟨j.val, j.isLt, e⟩)
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp mem
  rw [List.length_take] at hi
  change i < min pre.length L.length at hi
  rw [List.getElem_take] at he
  have same := congrArg Fin.val (root.unique ⟨i, by omega⟩ (congrArg Prod.snd he))
  change i = j.val at same
  have early : j.val < pre.length := by omega
  have word : seedData2L k pre (win s.query (s.query.size - 40)) = rowsBefore2L L k r (Wire.seedRoot c) := by
    rw [query, Wire.seed_suffix c size]
    funext idx
    unfold seedData2L rowsBefore2L
    rw [cut, trial_frozen_sub2L root (by rw [eq, List.append_assoc]) early]
  have sub : L.take pre.length = pre := by rw [eq, List.append_assoc, List.take_left]
  have hearly : ((Replay2L.tree2L k).pair 1 a b, Wire.seedRoot c) ∈ pre := by
    rw [← sub]
    exact List.mem_iff_getElem.mpr ⟨j.val, by rw [List.length_take]; omega, by rw [List.getElem_take, e]⟩
  rw [select _ _ eq ⟨a, b, hearly⟩]
  simp only [jointSeedTest2L, word]

def trialRootLayer2L (pre : Log) (root : Digest) : Fin 2 :=
  if ∃ a b, (Layer2L.last.pair 1 a b, root) ∈ pre then 1 else 0

theorem trialRootLayer2L_classify {pre : Log} {k : Fin 2} {root a b : Digest}
    (mem : ((Replay2L.tree2L k).pair 1 a b, root) ∈ pre) (clean : ¬ FullBad pre) :
    trialRootLayer2L pre root = k := by
  have nd : (pre.map Prod.snd).Nodup := of_not_not fun bad => clean (.inr (.inl bad))
  have hneq : ∀ a' b' a'' b'', Layer2L.first.pair 1 a' b' ≠ Layer2L.last.pair 1 a'' b'' := by
    intro a' b' a'' b'' heq
    have hw1 : Layer2L.first.width (2 * 1) = 31 := by decide
    have hw2 : Layer2L.last.width (2 * 1) = 31 := by decide
    have hsz1 : (ByteArray.mk (trimMchg 31 a').toArray ++ ByteArray.mk (trimMchg 31 b').toArray).size = 64 := by
      rw [ByteArray.size_append]; simp [ByteArray.size]
    have hsz2 : (ByteArray.mk (trimMchg 31 a'').toArray ++ ByteArray.mk (trimMchg 31 b'').toArray).size = 64 := by
      rw [ByteArray.size_append]; simp [ByteArray.size]
    have hhdr := congrArg (fun x : ByteArray => x.extract 64 69) heq
    dsimp only [Layer2L.pair] at hhdr
    rw [hw1, hw2] at hhdr
    rw [ByteArray.extract_append_right_exact _ _ _ _ hsz1.le, hsz1,
        ByteArray.extract_append_right_exact _ _ _ _ hsz2.le, hsz2] at hhdr
    have hs1 : (Layer2L.first.header 1).size = 5 := by decide
    have hs2 : (Layer2L.last.header 1).size = 5 := by decide
    have hsub : 69 - 64 = 5 := rfl
    rw [Nat.sub_self, hsub,
        show (Layer2L.first.header 1).extract 0 5 = Layer2L.first.header 1 from hs1 ▸ ByteArray.extract_zero_size,
        show (Layer2L.last.header 1).extract 0 5 = Layer2L.last.header 1 from hs2 ▸ ByteArray.extract_zero_size] at hhdr
    exact (by decide : Layer2L.first.header 1 ≠ Layer2L.last.header 1) hhdr
  fin_cases k
  · unfold trialRootLayer2L
    rw [ite_eq_right (by
      rintro ⟨a', b', mem'⟩
      have eq := congrArg Prod.fst (List.inj_on_of_nodup_map nd mem mem' rfl)
      exact hneq a b a' b' eq)]
    rfl
  · unfold trialRootLayer2L
    rw [ite_eq_left ⟨a, b, mem⟩]
    rfl

def jointSeedPlan2L (u : Assignment JointDomain2L.keys) (i : Fin (JointDomain2L.maskLimit u)) :
    Dispatch := fun pre q t =>
  let k := trialRootLayer2L pre (win q (q.size - 40))
  if hm : Regular2L (JointDomain2L.coordinates u k) then
    if hr : ¬ Lvm6.Balanced.Repeats 19 (JointDomain2L.coordinates u k) then
      jointSeedTest2L (JointDomain2L.coordinates u k) hm hr (chartAt2L u k i hr) pre q t
    else Test.skip
  else Test.skip

theorem planned_joint_seed2L (u : Assignment JointDomain2L.keys)
    {k : Fin 2} {L : Log} {j : Fin L.length} {c : Wire.Cursor} {s : BEEP.Segment 36} {r : Nat}
    (clean : ¬ FullBad L) (size : c.k + 40 ≤ c.pi.size)
    (sep : ¬ Layer2L.IsMerkleSize s.query.size) (query : s.query = Wire.seedQuery c)
    {t : Log} (hist : History L s.query t)
    (root : Root2L.TrialRoot2L (Replay2L.tree2L k) L (Wire.seedRoot c) j) (cut : r = j.val + 1)
    (hm : Regular2L (JointDomain2L.coordinates u k))
    (hr : ¬ Lvm6.Balanced.Repeats 19 (JointDomain2L.coordinates u k))
    (R : ↥(Charts.choices (JointDomain2L.coordinates u k)))
    (f : Dispatch)
    (select : ∀ pre, f pre s.query t = jointSeedPlan2L u ((mask_slot2L k hr).some R) pre s.query t) :
    s.Assigned L (Machine.schedule (demands2L f)) (JointPrice2L.seed k)
      (jointWindow2L (JointDomain2L.coordinates u k) (rowsBefore2L L k r (Wire.seedRoot c))
        (lanesWord2L (Charts.rows (JointDomain2L.coordinates u k) (rowsBefore2L L k r (Wire.seedRoot c)) R.val))
        (floor2L k 0)) := by
  refine joint_seed_assigned2L (JointDomain2L.coordinates u k) hm hr R.val clean size sep query hist root cut f ?_
  intro pre tail eq mem
  have hp := not_fullBad_of_append (not_fullBad_of_append (eq ▸ clean :
    ¬ FullBad ((pre ++ [(s.query, s.draw 0)]) ++ tail)))
  obtain ⟨a, b, hab⟩ := mem
  have tag := trialRootLayer2L_classify (k := k) hab hp
  rw [select, jointSeedPlan2L, query, Wire.seed_suffix c size, tag]
  rw [dite_eq_left hm, dite_eq_left hr, chartAt_slot2L]

theorem later4 {n j m : Nat} {L t : Log} {c u : Wire.Cursor} {ss : Array Sample}
    {e : BEEP.Round n} (h : e.Layout L j c u ss) (hsize : c.pending.size = 16) (hj : j ≤ 4)
    {prev : BEEP.Segment (m + 1)} (fin : BEEP.Finish L prev.query c.st prev.draw)
    (hist : History L prev.query t) :
    History L e.segment.query (BEEP.trail prev.query t prev.draw) := by
  obtain ⟨v, r, hv, hr, he, _⟩ := h.payload
  rw [he]
  refine fin.history hist ?_ (by omega)
  simp only [ByteArray.size_append, hsize, hv, hr,
    show (digestBytes c.st).size = 32 from c.st.size_toArray, queryCap]
  omega

theorem round_separate2L {n j : Nat} {L : Log} {c u : Wire.Cursor} {ss : Array Sample}
    {e : BEEP.Round n} (h : e.Layout L j c u ss) (len : c.pending.size % 8 = 0) :
    ¬ Layer2L.IsMerkleSize e.segment.query.size := by
  apply Layer2L.not_merkle_of_aligned
  obtain ⟨v, a, hv, ha, eq, _⟩ := h.payload
  simp only [eq, ByteArray.size_append, hv, ha, show (digestBytes c.st).size = 32 from c.st.size_toArray]
  omega

abbrev Feed2L {k : Fin 2} (x : JointDomain2L.Position k → Word) (m : Nat) :=
  Log → ByteArray → Log → LayerState2L x m × List Sample

def advanceFeed2L {k : Fin 2} (x : JointDomain2L.Position k → Word) {m : Nat} (j n : Nat)
    (f : Feed2L x (m + 1)) : Feed2L x m := fun pre q t =>
  let z := BEEP.behind (n + 4) t
  let a := f pre z.1.query z.2
  let r : BEEP.Round (n + 2) := BEEP.restore j a.2 z.1
  (next2L x j a.1 r, r.out ++ [r.fresh (BEEP.pending (j + 1) q)])

theorem advanceFeed2L_eq {k : Fin 2} (x : JointDomain2L.Position k → Word) {m j n : Nat}
    {f : Feed2L x (m + 1)} {s : LayerState2L x (m + 1)}
    {r : BEEP.Round (n + 2)} {u v : Wire.Cursor} {L pre t : Log} {ss : Array Sample}
    (h : r.Layout L j u v ss) (a : f pre r.segment.query t = (s, r.data.cs))
    {q : ByteArray} (b : BEEP.pending (j + 1) q = v.pending) :
    advanceFeed2L x j n f pre q (BEEP.trail r.segment.query t r.segment.draw) =
      (next2L x j s r, r.out ++ [r.fresh v.pending]) := by
  unfold advanceFeed2L
  rw [BEEP.behind_trail]
  simp only [a, h.restores, b]

def feed₁ {k : Fin 2} (x : JointDomain2L.Position k → Word) (f : Feed2L x 5) :=
  advanceFeed2L x 0 3 f
def feed₂ {k : Fin 2} (x : JointDomain2L.Position k → Word) (f : Feed2L x 5) :=
  advanceFeed2L x 1 2 (feed₁ x f)
def feed₃ {k : Fin 2} (x : JointDomain2L.Position k → Word) (f : Feed2L x 5) :=
  advanceFeed2L x 2 1 (feed₂ x f)
def feed₄ {k : Fin 2} (x : JointDomain2L.Position k → Word) (f : Feed2L x 5) :=
  advanceFeed2L x 3 0 (feed₃ x f)

def foldTest₀ {k : Fin 2} (x : JointDomain2L.Position k → Word) (f : Feed2L x 5) : Dispatch :=
  fun pre q t =>
    let a := f pre q t
    let d := BEEP.data a.2.toArray (BEEP.payload 0 q)
    Test.fields (priceAt2L (Replay2L.tree2L k) 0) (event₀ x a.1 d) (event₀_card x _ _)

def foldTest₁ {k : Fin 2} (x : JointDomain2L.Position k → Word) (f : Feed2L x 5) : Dispatch :=
  fun pre q t =>
    let a := feed₁ x f pre q t
    let d := BEEP.data a.2.toArray (BEEP.payload 1 q)
    Test.fields (priceAt2L (Replay2L.tree2L k) 1) (event₁ x a.1 d) (event₁_card x _ _)

def foldTest₂ {k : Fin 2} (x : JointDomain2L.Position k → Word) (f : Feed2L x 5) : Dispatch :=
  fun pre q t =>
    let a := feed₂ x f pre q t
    let d := BEEP.data a.2.toArray (BEEP.payload 2 q)
    Test.fields (priceAt2L (Replay2L.tree2L k) 2) (event₂ x a.1 d) (event₂_card x _ _)

def foldTest₃ {k : Fin 2} (x : JointDomain2L.Position k → Word) (f : Feed2L x 5) : Dispatch :=
  fun pre q t =>
    let a := feed₃ x f pre q t
    let d := BEEP.data a.2.toArray (BEEP.payload 3 q)
    Test.fields (priceAt2L (Replay2L.tree2L k) 3) (event₃ x a.1 d) (event₃_card x _ _)

def foldTest₄ {k : Fin 2} (x : JointDomain2L.Position k → Word) (f : Feed2L x 5) : Dispatch :=
  fun pre q t =>
    let a := feed₄ x f pre q t
    let d := BEEP.data a.2.toArray (BEEP.payload 4 q)
    Test.fields (priceAt2L (Replay2L.tree2L k) 4) (event₄ x a.1 d) (event₄_card x _ _)

def foldTest2L {k : Fin 2} (x : JointDomain2L.Position k → Word) (f : Feed2L x 5)
    (j : Fin 5) : Dispatch :=
  ![foldTest₀ x f, foldTest₁ x f, foldTest₂ x f, foldTest₃ x f, foldTest₄ x f] j

def roundStart2L : Fin 5 → Nat
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 7
  | ⟨2, _⟩ => 13
  | ⟨3, _⟩ => 18
  | ⟨4, _⟩ => 22

def Posts2L {k : Fin 2} (z : JointDomain2L.Position k → Word) (f : Feed2L z 5)
    (g : Dispatch) (start : Nat) : Prop :=
  ∀ (i : Fin 5) pre q t, t.length = start + roundStart2L i →
    g pre q t = foldTest2L z f i pre q t

def Reads2L {k : Fin 2} (z : JointDomain2L.Position k → Word) {m : Nat} (a : Feed2L z m)
    (q : ByteArray) (t : Log) (s : LayerState2L z m) (cs : List Sample) (L : Log) : Prop :=
  ∀ pre tail, L = pre ++ tail → History pre q t → a pre q t = (s, cs)

theorem Reads2L.nextRound {k : Fin 2} (z : JointDomain2L.Position k → Word) {m j n : Nat}
    {a : Feed2L z (m + 1)} {s : LayerState2L z (m + 1)}
    {r : BEEP.Round (n + 2)} {u v : Wire.Cursor} {ss : Array Sample} {L t : Log}
    (h : Reads2L z a r.segment.query t s r.data.cs L) (layout : r.Layout L j u v ss)
    (ne : t ≠ []) {q : ByteArray} (b : BEEP.pending (j + 1) q = v.pending) :
    Reads2L z (advanceFeed2L z j n a) q (BEEP.trail r.segment.query t r.segment.draw)
      (next2L z j s r) (r.out ++ [r.fresh v.pending]) L := by
  intro pre tail eq hist
  exact advanceFeed2L_eq z layout (h _ _ eq (BEEP.prior_history hist ne (by omega))) b

def RoundsAssigned2L {k : Fin 2} (x : JointDomain2L.Position k → Word) (L : Log) (p : Plan)
    (s : LayerState2L x 5) (b : Exec2L.Block2L) : Prop :=
  let v₁ := next2L x 0 s b.first
  let v₂ := next2L x 1 v₁ b.second
  let v₃ := next2L x 2 v₂ b.third
  let v₄ := next2L x 3 v₃ b.fourth
  b.first.segment.Assigned L p (priceAt2L (Replay2L.tree2L k) 0) (event₀ x s b.first.data) ∧
  b.second.segment.Assigned L p (priceAt2L (Replay2L.tree2L k) 1) (event₁ x v₁ b.second.data) ∧
  b.third.segment.Assigned L p (priceAt2L (Replay2L.tree2L k) 2) (event₂ x v₂ b.third.data) ∧
  b.fourth.segment.Assigned L p (priceAt2L (Replay2L.tree2L k) 3) (event₃ x v₃ b.fourth.data) ∧
  b.last.segment.Assigned L p (priceAt2L (Replay2L.tree2L k) 4) (event₄ x v₄ b.last.data)

theorem rounds_assigned2L {k : Fin 2} (x : JointDomain2L.Position k → Word)
    {f : Feed2L x 5} {g : Dispatch} {L t : Log} {c u : Wire.Cursor} {ss : Array Sample}
    {b : Exec2L.Block2L} {s : LayerState2L x 5}
    (clean : ¬ FullBad L) (empty : c.pending = .empty) (layout : b.Layout L c u ss)
    (hist : History L b.first.segment.query t) (post : Posts2L x f g t.length)
    (ready : Reads2L x f b.first.segment.query t s b.first.data.cs L) :
    RoundsAssigned2L x L (Machine.schedule (demands2L g)) s b := by
  obtain ⟨u₁, u₂, u₃, u₄, s₁, s₂, s₃, s₄, r₀, r₁, r₂, r₃, r₄, p₁, p₂, p₃, p₄, _, e₁, e₂, e₃, e₄⟩ := layout
  have h₁ := later4 r₁ p₁ (by decide) (prev := b.first.segment) r₀.finish hist
  have h₂ := later4 r₂ p₂ (by decide) (prev := b.second.segment) r₁.finish h₁
  have h₃ := later4 r₃ p₃ (by decide) (prev := b.third.segment) r₂.finish h₂
  have h₄ := later4 r₄ p₄ (by decide) (prev := b.fourth.segment) r₃.finish h₃
  have a₁ := Reads2L.nextRound x (n := 3) (r := b.first) ready r₀ (BEEP.history_nonempty hist) r₁.decode.1
  rw [← e₁] at a₁
  have a₂ := Reads2L.nextRound x (n := 2) (r := b.second) a₁ r₁ (BEEP.history_nonempty h₁) r₂.decode.1
  rw [← e₂] at a₂
  have a₃ := Reads2L.nextRound x (n := 1) (r := b.third) a₂ r₂ (BEEP.history_nonempty h₂) r₃.decode.1
  rw [← e₃] at a₃
  have a₄ := Reads2L.nextRound x (n := 0) (r := b.fourth) a₃ r₃ (BEEP.history_nonempty h₃) r₄.decode.1
  rw [← e₄] at a₄
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine fields2L (n := 6) (s := b.first.segment) hist clean g _ _
      (round_separate2L r₀ (by rw [empty]; decide)) (event₀_card x _ _) ?_
    intro pre tail eq
    have read := ready pre ([(b.first.segment.query, b.first.segment.draw 0)] ++ tail)
      (by rw [← List.append_assoc]; exact eq) (hist.prefix clean eq)
    rw [post 0 _ _ _ (by simp [roundStart2L])]
    change (foldTest₀ x f _ _ _).run = _
    simp only [foldTest₀, read, r₀.decode.2]
  · refine fields2L (n := 5) (s := b.second.segment) h₁ clean g _ _
      (round_separate2L r₁ (by rw [p₁])) (event₁_card x _ _) ?_
    intro pre tail eq
    have read := a₁ pre ([(b.second.segment.query, b.second.segment.draw 0)] ++ tail)
      (by rw [← List.append_assoc]; exact eq) (h₁.prefix clean eq)
    rw [post 1 _ _ _ (by simp only [roundStart2L, BEEP.trail_length]; omega)]
    change (foldTest₁ x f _ _ _).run = _
    simp only [foldTest₁, feed₁, read, r₁.decode.2]
  · refine fields2L (n := 4) (s := b.third.segment) h₂ clean g _ _
      (round_separate2L r₂ (by rw [p₂])) (event₂_card x _ _) ?_
    intro pre tail eq
    have read := a₂ pre ([(b.third.segment.query, b.third.segment.draw 0)] ++ tail)
      (by rw [← List.append_assoc]; exact eq) (h₂.prefix clean eq)
    rw [post 2 _ _ _ (by simp only [roundStart2L, BEEP.trail_length]; omega)]
    change (foldTest₂ x f _ _ _).run = _
    simp only [foldTest₂, feed₂, feed₁, read, r₂.decode.2]
  · refine fields2L (n := 3) (s := b.fourth.segment) h₃ clean g _ _
      (round_separate2L r₃ (by rw [p₃])) (event₃_card x _ _) ?_
    intro pre tail eq
    have read := a₃ pre ([(b.fourth.segment.query, b.fourth.segment.draw 0)] ++ tail)
      (by rw [← List.append_assoc]; exact eq) (h₃.prefix clean eq)
    rw [post 3 _ _ _ (by simp only [roundStart2L, BEEP.trail_length]; omega)]
    change (foldTest₃ x f _ _ _).run = _
    simp only [foldTest₃, feed₃, feed₂, feed₁, read, r₃.decode.2]
  · refine fields2L (n := 1) (s := b.last.segment) h₄ clean g _ _
      (round_separate2L r₄ (by rw [p₄])) (event₄_card x _ _) ?_
    intro pre tail eq
    have read := a₄ pre ([(b.last.segment.query, b.last.segment.draw 0)] ++ tail)
      (by rw [← List.append_assoc]; exact eq) (h₄.prefix clean eq)
    rw [post 4 _ _ _ (by simp only [roundStart2L, BEEP.trail_length]; omega)]
    change (foldTest₄ x f _ _ _).run = _
    simp only [foldTest₄, feed₄, feed₃, feed₂, feed₁, read, r₄.decode.2]

theorem follow_away2L {n : Nat} (A : Finset (Draw n)) (d : Digest) :
    JointDomain2L.Away (Future.follow A d) := by
  induction n generalizing d with
  | zero => rw [Future.follow, JointDomain2L.Away]; trivial
  | succ n ih => rw [Future.follow, JointDomain2L.Away]; exact ⟨digest_away _, fun a => ih _ a⟩

def OrdinaryTest2L (t : Test) : Prop := t.excess = 0 ∧ ∀ a, JointDomain2L.Away (t.run a)

theorem skip_ok2L : OrdinaryTest2L Test.skip := by
  refine ⟨rfl, fun a => ?_⟩
  rw [Test.skip]
  exact trivial

def mixAt2L : Fin 2 → Nat := ![158, 223]

inductive Charge2L where
  | seed (k : Fin 2)
  | mix (k : Fin 2)
  | fold (k : Fin 2) (j : Fin 5)
  | draw (k : Fin 2)
  deriving DecidableEq

def slot2L : Charge2L → Nat
  | .seed k => seedRootAt2L k
  | .mix k => mixAt2L k
  | .fold k j => SharedChain2L.startAt2L k + roundStart2L j
  | .draw k => drawAt2L k

private def unslot2L : Nat → Option Charge2L
  | 2 => some (.seed 0)
  | 183 => some (.seed 1)
  | 158 => some (.mix 0)
  | 223 => some (.mix 1)
  | 159 => some (.fold 0 0)
  | 166 => some (.fold 0 1)
  | 172 => some (.fold 0 2)
  | 177 => some (.fold 0 3)
  | 181 => some (.fold 0 4)
  | 224 => some (.fold 1 0)
  | 231 => some (.fold 1 1)
  | 237 => some (.fold 1 2)
  | 242 => some (.fold 1 3)
  | 246 => some (.fold 1 4)
  | 220 => some (.draw 0)
  | 249 => some (.draw 1)
  | _ => none

private theorem unslot2L_slot2L (a : Charge2L) : unslot2L (slot2L a) = some a := by
  rcases a with k | k | ⟨k, j⟩ | k
  · fin_cases k <;> rfl
  · fin_cases k <;> rfl
  · fin_cases k <;> fin_cases j <;> rfl
  · fin_cases k <;> rfl

theorem slot2L_injective : Function.Injective slot2L := by
  intro a b eq
  have h := congrArg unslot2L eq
  rw [unslot2L_slot2L, unslot2L_slot2L] at h
  exact Option.some.inj h

abbrev Ordinary2L := Log → ByteArray → Log → {t : Test // t.excess = 0 ∧ ∀ a, JointDomain2L.Away (t.run a)}

structure Route2L where
  feed : ∀ u : Assignment JointDomain2L.keys, Fin (JointDomain2L.maskLimit u) →
    ∀ k, Feed2L (JointDomain2L.coordinates u k) 5
  mix : ∀ u : Assignment JointDomain2L.keys, Fin (JointDomain2L.maskLimit u) → Fin 2 → Ordinary2L
  grid : ∀ u : Assignment JointDomain2L.keys, Fin (JointDomain2L.maskLimit u) → Ordinary2L
  sites : Assignment JointDomain2L.keys → Fin 2 → Log → ByteArray → Log → Finset Nat

theorem seed_zero2L (u : Assignment JointDomain2L.keys) (i : Fin (JointDomain2L.maskLimit u))
    (pre : Log) (q : ByteArray) (t : Log) :
    OrdinaryTest2L (jointSeedPlan2L u i pre q t) := by
  unfold jointSeedPlan2L
  dsimp only
  split
  · split
    · exact ⟨rfl, fun a => follow_away2L _ a⟩
    · exact skip_ok2L
  · exact skip_ok2L

def Route2L.test (r : Route2L) (u : Assignment JointDomain2L.keys)
    (i : Fin (JointDomain2L.maskLimit u)) : Charge2L → Ordinary2L
  | .seed _ => fun pre q t => ⟨jointSeedPlan2L u i pre q t, seed_zero2L u i pre q t⟩
  | .mix k => r.mix u i k
  | .fold k j => fun pre q t =>
      ⟨foldTest2L (JointDomain2L.coordinates u k) (r.feed u i k) j pre q t,
        by fin_cases j <;> exact ⟨rfl, fun a => follow_away2L _ a⟩⟩
  | .draw _ => fun _ _ _ => ⟨Test.skip, skip_ok2L⟩

def Route2L.events (r : Route2L) : Events2L where
  ordinary u i pre q t := if h : ∃ a : Charge2L, slot2L a = t.length then
    r.test u i h.choose pre q t else r.grid u i pre q t
  sites := r.sites

theorem Route2L.hit (r : Route2L) (u : Assignment JointDomain2L.keys)
    (i : Fin (JointDomain2L.maskLimit u)) (a : Charge2L) (other : ∀ k, a ≠ .draw k)
    (pre : Log) (q : ByteArray) (t : Log) (len : t.length = slot2L a) :
    issue2L r.events u i pre q t = (r.test u i a pre q t).val := by
  have no : ¬ ∃ k, drawAt2L k = t.length := by
    rintro ⟨k, h⟩
    exact other k (slot2L_injective (len.symm.trans h.symm))
  have h : ∃ b : Charge2L, slot2L b = t.length := ⟨a, len.symm⟩
  rw [issue2L, dite_eq_right no]
  simp only [Route2L.events, dite_eq_left h, slot2L_injective (h.choose_spec.trans len)]

theorem Route2L.posts (r : Route2L) (u : Assignment JointDomain2L.keys)
    (i : Fin (JointDomain2L.maskLimit u)) (k : Fin 2) :
    Posts2L (JointDomain2L.coordinates u k) (r.feed u i k) (issue2L r.events u i) (SharedChain2L.startAt2L k) :=
  fun j pre q t len => r.hit u i (.fold k j) (by simp) pre q t len

theorem Route2L.seed (r : Route2L) (u : Assignment JointDomain2L.keys)
    (i : Fin (JointDomain2L.maskLimit u)) (k : Fin 2)
    (pre : Log) (q : ByteArray) (t : Log) (len : t.length = seedRootAt2L k) :
    issue2L r.events u i pre q t = jointSeedPlan2L u i pre q t :=
  r.hit u i (.seed k) (by simp) pre q t len

/-! ### 6. 2-layer Merkle `exceptions2L` (perfect binary tree `l.sites = 2^l.depth`) -/

def offset2L (i : Nat) : Nat := i - 2 ^ i.log2

theorem node_level2L (l : Layer2L) (i : Nat) (pos : 0 < i) (hi : i < 2 * l.sites) :
    i.log2 ≤ height l.idx ∧ offset2L i < 2 ^ i.log2 := by
  have ⟨le, lt⟩ := (Nat.log2_eq_iff (Nat.ne_of_gt pos)).mp rfl
  have bound : i < 2 ^ (height l.idx + 1) := by
    cases l <;> simp [Layer2L.sites, height, Layer2L.idx] at * <;> omega
  rw [pow_succ] at lt
  unfold offset2L
  exact ⟨Nat.le_of_lt_succ (Nat.lt_of_not_ge (fun h => (Nat.not_le_of_lt bound)
    ((Nat.pow_le_pow_right (by decide : 0 < 2) h).trans le))), by omega⟩

def Hit2L (l : Layer2L) (L : Log) (i : Nat) : Prop :=
  offset2L i ∈ ragMchgHitNodes l.idx i.log2 L

def leafSlot2L (l : Layer2L) (p : Nat) : Nat :=
  if p < l.deep then l.leaf p else 2 * l.leaf p

theorem leafSlot_inj2L (l : Layer2L) : Function.Injective (leafSlot2L l) := by
  intro p q eq
  unfold leafSlot2L Layer2L.leaf at eq
  split_ifs at eq <;> cases l <;> simp [Layer2L.deep, Layer2L.sites, Layer2L.depth] at * <;> omega

theorem leaf_log2_2L (l : Layer2L) {p : Nat} (hp : p < l.sites) :
    (l.leaf p).log2 = if p < l.deep then l.depth else l.depth - 1 :=
  Packed674.S2.Path2L.leaf_depth2L l p hp

theorem depth_div2L {n i s : Nat} (h : n / 2 ^ s = i) (hi : 0 < i) : n.log2 = i.log2 + s := by
  have pos : 0 < 2 ^ s := by positivity
  have hn : n ≠ 0 := by intro e; rw [e, Nat.zero_div] at h; omega
  have ⟨le, lt⟩ := (Nat.log2_eq_iff (Nat.ne_of_gt hi)).mp rfl
  apply (Nat.log2_eq_iff hn).mpr
  rw [show i.log2 + s + 1 = i.log2 + 1 + s by omega, pow_add, pow_add]
  exact ⟨(Nat.le_div_iff_mul_le pos).mp (by rwa [h]), (Nat.div_lt_iff_lt_mul pos).mp (by rwa [h])⟩

theorem leafSlot_div2L {l : Layer2L} {p i s : Nat} (hp : p < l.sites) (h : l.leaf p / 2 ^ s = i)
    (hi : 0 < i) : leafSlot2L l p / 2 ^ (height l.idx - i.log2) = i := by
  have dep := depth_div2L h hi
  rw [leaf_log2_2L l hp] at dep
  have lev : height l.idx = l.depth := by cases l <;> decide
  unfold leafSlot2L
  split_ifs at dep ⊢
  · rw [show height l.idx - i.log2 = s by omega]; exact h
  · have large : 1 ≤ l.depth := by cases l <;> decide
    rw [show height l.idx - i.log2 = 1 + s by omega, pow_add, pow_one, ← Nat.div_div_eq_div_mul,
      Nat.mul_div_cancel_left _ (by decide : 0 < 2), h]

def expandedHits2L (l : Layer2L) (L : Log) : Finset Nat :=
  (range (height l.idx)).biUnion fun k =>
    (ragMchgHitNodes l.idx (k + 1) L).biUnion fun j =>
      (range (2 ^ (height l.idx - (k + 1)))).image fun r =>
        (2 ^ (k + 1) + j) * 2 ^ (height l.idx - (k + 1)) + r

def exceptions2L (l : Layer2L) (L : Log) : Finset Nat :=
  (range l.sites).filter fun p => leafSlot2L l p ∈ expandedHits2L l L

theorem except_hit2L {l : Layer2L} {L : Log} {p i s : Nat} (hp : p < l.sites)
    (h : l.leaf p / 2 ^ s = i) (hi : 1 < i) (hit : Hit2L l L i) : p ∈ exceptions2L l L := by
  have pos : 0 < i := by omega
  have bound : i < 2 * l.sites := by
    rw [← h]
    exact lt_of_le_of_lt (Nat.div_le_self _ _) (l.leaf_range p hp).2
  have lev := (node_level2L l i pos bound).1
  have ⟨le, lt⟩ := (Nat.log2_eq_iff (Nat.ne_of_gt pos)).mp rfl
  have nonzero : i.log2 ≠ 0 := by intro e; rw [e] at lt; omega
  refine mem_filter.mpr ⟨mem_range.mpr hp, mem_biUnion.mpr
    ⟨i.log2 - 1, mem_range.mpr (by omega), ?_⟩⟩
  rw [Nat.sub_add_cancel (by omega : 1 ≤ i.log2)]
  let n := 2 ^ (height l.idx - i.log2)
  refine mem_biUnion.mpr ⟨offset2L i, hit, mem_image.mpr
    ⟨leafSlot2L l p % n, mem_range.mpr (Nat.mod_lt _ (by unfold n; positivity)), ?_⟩⟩
  rw [show 2 ^ i.log2 + offset2L i = i by unfold offset2L; omega]
  have eq := Nat.div_add_mod (leafSlot2L l p) n
  rw [show leafSlot2L l p / n = i from leafSlot_div2L hp h pos, mul_comm n] at eq
  exact eq

theorem exceptions2L_le_truncHitWeight (l : Layer2L) {L : Log} (top : ¬ ragBadTop28 L) :
    (exceptions2L l L).card ≤ truncHitWeight l.idx L := by
  have sub : (exceptions2L l L).image (leafSlot2L l) ⊆ expandedHits2L l L := by
    intro x h
    obtain ⟨p, hp, rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hp).2
  rw [← card_image_of_injective _ (leafSlot_inj2L l)]
  refine (card_le_card sub).trans ?_
  have ht : l.idx < 2 := by cases l <;> decide
  have htop_zero : ∀ k ∈ range (height l.idx), ¬ bytes l.idx (k + 1) < 31 →
      ragMchgNodeHits l.idx (k + 1) L = 0 := by
    intro k hk hge
    have lt := mem_range.mp hk
    have h31eq : bytes l.idx (k + 1) = mchgTopBytes := by
      have hle : bytes l.idx (k + 1) ≤ mchgTopBytes := by
        have hcheck : (List.range 2).all (fun t =>
            (List.range (height t)).all (fun r => decide (bytes t (r + 1) ≤ mchgTopBytes))) = true := by
          decide +kernel
        have h1 := List.all_eq_true.mp hcheck l.idx (List.mem_range.mpr ht)
        exact of_decide_eq_true (List.all_eq_true.mp h1 k (List.mem_range.mpr lt))
      change ¬ bytes l.idx (k + 1) < 31 at hge
      have hm : mchgTopBytes = 31 := by decide
      omega
    have hempty : ragMchgHitNodes l.idx (k + 1) L = ∅ := by
      unfold ragMchgHitNodes
      rw [Finset.filter_eq_empty_iff]
      intro j _ ⟨t, htl, hm⟩
      rw [List.getElem?_eq_getElem htl] at hm
      obtain ⟨isInt, hmq, hmem⟩ := hm
      exact top ⟨t, htl, l.idx, k + 1, by omega, h31eq, isInt, j, hmq, hmem⟩
    simp [ragMchgNodeHits, hempty]
  unfold expandedHits2L truncHitWeight
  have hz : ∑ k ∈ (range (height l.idx)).filter (fun k => ¬ bytes l.idx (k + 1) < 31),
      ((ragMchgHitNodes l.idx (k + 1) L).biUnion fun j =>
        (range (2 ^ (height l.idx - (k + 1)))).image fun r =>
          (2 ^ (k + 1) + j) * 2 ^ (height l.idx - (k + 1)) + r).card = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    obtain ⟨hk_r, hk_nb⟩ := Finset.mem_filter.mp hk
    have h0 := htop_zero k hk_r hk_nb
    have hemp : ragMchgHitNodes l.idx (k + 1) L = ∅ := Finset.card_eq_zero.mp h0
    simp [hemp]
  refine card_biUnion_le.trans ?_
  rw [← Finset.sum_filter_add_sum_filter_not (range (height l.idx)) (fun k => bytes l.idx (k + 1) < 31)]
  rw [hz, add_zero]
  refine Finset.sum_le_sum fun k hk => ?_
  refine (card_biUnion_le_card_mul _ _ (2 ^ (height l.idx - (k + 1))) fun _ _ => ?_).trans le_rfl
  exact card_image_le.trans (by rw [card_range])

/-! ### 7. 5-round `Five2L`, `FrontData2L`, `firstWeightAt2L`, `header_read2L`, `route2L`, `grid_start2L`, `quota2L_bound` -/

structure Five2L where
  a : BEEP.Round 5
  b : BEEP.Round 4
  c : BEEP.Round 3
  d : BEEP.Round 2
  e : BEEP.Round 0

def summary2L (b : Exec2L.Block2L) : Five2L := ⟨b.first, b.second, b.third, b.fourth, b.last⟩

def Five2L.eval (f : Five2L) (init : E2) : E2 :=
  let step := fun {n : Nat} (r : BEEP.Round n) σ => r.data.next σ (r.a.toE2, r.b.toE2)
  step f.e (step f.d (step f.c (step f.b (step f.a init))))

def Five2L.project (f : Five2L) (W : Tup E2 5 →ₗ[E2] E2) : E2[X] →ₗ[E2] E2 :=
  (foldFn (foldFn (foldFn (foldFn (foldFn W f.a.a.toE2) f.b.a.toE2) f.c.a.toE2)
    f.d.a.toE2) f.e.a.toE2).comp constantTuple

def blockLog2L (b : Exec2L.Block2L) (t : Log) : Log :=
  let go := fun {n : Nat} (r : BEEP.Round n) t => BEEP.trail r.segment.query t r.segment.draw
  go b.last (go b.fourth (go b.third (go b.second (go b.first t))))

def replayFive2L (t : Log) (ss : List Sample) : Five2L :=
  let e := BEEP.behind 2 t
  let d := BEEP.behind 4 e.2
  let c := BEEP.behind 5 d.2
  let b := BEEP.behind 6 c.2
  let a := BEEP.behind 7 b.2
  let r₀ := BEEP.restore 0 ss a.1
  let r₁ := BEEP.restore 1 (r₀.out ++ [r₀.fresh (BEEP.pending 1 b.1.query)]) b.1
  let r₂ := BEEP.restore 2 (r₁.out ++ [r₁.fresh (BEEP.pending 2 c.1.query)]) c.1
  let r₃ := BEEP.restore 3 (r₂.out ++ [r₂.fresh (BEEP.pending 3 d.1.query)]) d.1
  let r₄ := BEEP.restore 4 (r₃.out ++ [r₃.fresh (BEEP.pending 4 e.1.query)]) e.1
  ⟨r₀, r₁, r₂, r₃, r₄⟩

theorem replayFive2L_eq {L t : Log} {b : Exec2L.Block2L} {c u : Wire.Cursor} {ss : Array Sample}
    (layout : b.Layout L c u ss) :
    replayFive2L (blockLog2L b t) b.first.data.cs = summary2L b := by
  obtain ⟨u₁, u₂, u₃, u₄, s₁, s₂, s₃, s₄, r₀, r₁, r₂, r₃, r₄, _, _, _, _, _, e₁, e₂, e₃, e₄⟩ := layout
  simp only [replayFive2L, blockLog2L, BEEP.behind_trail, r₀.restores, r₁.decode.1, r₂.decode.1,
    r₃.decode.1, r₄.decode.1, ← e₁, ← e₂, ← e₃, ← e₄, r₁.restores, r₂.restores, r₃.restores,
    r₄.restores]
  rfl

theorem blockLog2L_history {L t : Log} {b : Exec2L.Block2L} {c u : Wire.Cursor} {ss : Array Sample}
    (layout : b.Layout L c u ss) (hist : History L b.first.segment.query t) :
    History L (digestBytes u.st) (blockLog2L b t) := by
  obtain ⟨u₁, u₂, u₃, u₄, s₁, s₂, s₃, s₄, r₀, r₁, r₂, r₃, r₄, p₁, p₂, p₃, p₄, _⟩ := layout
  have h₁ := later4 r₁ p₁ (by decide) (prev := b.first.segment) r₀.finish hist
  have h₂ := later4 r₂ p₂ (by decide) (prev := b.second.segment) r₁.finish h₁
  have h₃ := later4 r₃ p₃ (by decide) (prev := b.third.segment) r₂.finish h₂
  have h₄ := later4 r₄ p₄ (by decide) (prev := b.fourth.segment) r₃.finish h₃
  have cap : (digestBytes u.st ++ ByteArray.empty).size ≤ queryCap := by
    rw [ByteArray.append_empty, show (digestBytes u.st).size = 32 from u.st.size_toArray]; decide
  simpa only [ByteArray.append_empty, blockLog2L] using r₄.finish.history h₄ cap (by decide)

theorem earlier2L {pre more t : Log} {q : ByteArray} {m : Nat}
    (hist : History pre q (more ++ t)) (hm : 0 < m) (len : t.length = m) :
    ∃ r, History pre r t := by
  induction more generalizing q with
  | nil => exact ⟨q, hist⟩
  | cons e rest ih =>
    generalize hlist : (e :: rest) ++ t = l at hist
    cases hist with
    | start =>
      simp only [List.cons_append, List.cons.injEq, List.append_eq_nil_iff] at hlist
      rw [hlist.2.2] at len; simp at len; omega
    | next prev _ _ =>
      simp only [List.cons_append, List.cons.injEq] at hlist
      exact ih (hlist.2 ▸ prev)

theorem lookup2L {more t : Log} {m : Nat} (len : t.length = m) (i : Nat) (lt : i < m) :
    (more ++ t).reverse[i]? = t.reverse[i]? := by
  rw [List.reverse_append, List.getElem?_append_left (by rw [List.length_reverse, len]; exact lt)]

theorem draws_read2L {more t : Log} {m p n : Nat} (len : t.length = m) (hpn : p + n ≤ m) :
    drawsAt2L (more ++ t) p n = drawsAt2L t p n := by
  funext i
  unfold drawsAt2L Machine.Chain.digestAt
  rw [lookup2L len (p + i.val) (by omega)]

def privateBytes2L (vk : Digest) (t : Log) : ByteArray :=
  restoredHeader2L vk ((queryAt t 1).extract 32 88)

def privateHeader2L (vk : Digest) (t : Log) : Hdr :=
  hdrView P17B (hdrBytesB (privateBytes2L vk t ++ ByteArray.mk (Array.replicate 720 0)))

def privateStatement2L (vk : Digest) (t : Log) : Digest :=
  Lvm.digestAt (privateBytes2L vk t) 24

theorem header_read2L {vk stmt st : Digest} {π front v : Proof} {L more t : Log}
    (view : View2L π front v) (tr : Trail2L L v t 38 st)
    (key : matchesHeader2L vk stmt front = true) :
    privateHeader2L vk (more ++ t) = Columns14.Internal.headerView front ∧
    privateStatement2L vk (more ++ t) = stmt := by
  obtain ⟨d, y, get, _⟩ := tr.data 1 (by decide)
  have size : (digestBytes d).size = 32 := d.size_toArray
  have hdr : privateBytes2L vk (more ++ t) = front.extract 0 120 := by
    rw [privateBytes2L, queryAt, lookup2L tr.len 1 (by decide), get, Option.getD_some,
      target2L, ite_eq_right (by decide), piece, schedule2L_fit.header]
    change restoredHeader2L vk ((digestBytes d ++ v.extract 0 56).extract 32 88) = _
    rw [view.header, ByteArray.extract_append_right_exact _ _ _ _ size.le, size]
    change restoredHeader2L vk (((front.extract 0 120).extract 0 56).extract 0 56) = _
    rw [ByteArray.extract_extract]
    exact (restore_header2L view.hf key).symm
  rw [privateHeader2L, privateStatement2L, hdr]
  simp only [matchesHeader2L, Bool.and_eq_true, beq_iff_eq] at key
  exact ⟨rfl, key.1.1⟩

theorem drive_replay2L {L R : Log} {q : ByteArray} (π : ByteArray)
    (hist : History L q R) (clean : ¬ FullBad L)
    {s last : NS} (seen : Seen R last.st)
    (drive : ∀ k : NS → OProg Bool, (k last).runLog L = some true →
      (driveN π [] Columns14.Internal.schedule s k).runLog L = some true) :
    Seen R s.st ∧ ∀ k : NS → OProg Bool,
      (driveN π [] Columns14.Internal.schedule s k).runLog R = (k last).runLog R := by
  let k := fun t : NS => OProg.ret (decide (t = last))
  obtain ⟨v, hv, hr⟩ := walk_replays π Columns14.Internal.schedule simple_schedule2L s k
    (drive k (by simp [k, OProg.runLog]))
  simp [k, OProg.runLog] at hv
  subst v
  exact hr R q hist clean seen

private def spansConnected : List Span → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => (a.1 + a.2 == b.1) && spansConnected (b :: rest)

private theorem spansConnected_getD {xs : List Span} (h : spansConnected xs = true)
    (i : Nat) (hi : i + 1 < xs.length) :
    (xs.getD i (0, 0)).1 + (xs.getD i (0, 0)).2 = (xs.getD (i + 1) (0, 0)).1 := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a rest ih =>
    cases rest with
    | nil => simp at hi
    | cons b tail =>
      simp only [spansConnected, Bool.and_eq_true, beq_iff_eq] at h
      cases i with
      | zero => exact h.1
      | succ i => exact ih h.2 i (by simp at hi ⊢; omega)

private theorem schedule2L_payload_connected :
    spansConnected ((schedule2L.drop 2).take 157) = true := by decide +kernel

theorem payload_connected2L (i : Nat) (hi : i < 156) :
    (span2L (i + 2)).1 + (span2L (i + 2)).2 = (span2L (i + 3)).1 := by
  have hlen : ((schedule2L.drop 2).take 157).length = 157 := by decide +kernel
  have h1 := spansConnected_getD schedule2L_payload_connected i (by rw [hlen]; omega)
  have hget (j : Nat) (hj : j < 157) :
      ((schedule2L.drop 2).take 157).getD j (0, 0) = span2L (j + 2) := by
    simp only [span2L, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj, List.getElem?_drop,
      Nat.add_comm 2 j]
  rwa [hget i (by omega), hget (i + 1) (by omega), show i + 1 + 2 = i + 3 by omega] at h1

theorem _root_.Packed674.S2.History2L.Trail2L.payload {L R t : Log} {v w : Proof} {p q : Nat} {s d : Digest}
    (a : Trail2L L v t p s) (b : Trail2L R w t q d) (hi : 158 ≤ p) :
    v.extract 120 4688 = w.extract 120 4688 := by
  have aux (i : Nat) (bound : i ≤ 156) :
      120 ≤ (span2L (i + 2)).1 ∧ v.extract 120 (span2L (i + 2)).1 = w.extract 120 (span2L (i + 2)).1 := by
    induction i with
    | zero =>
      rw [show span2L (0 + 2) = (120, 40) from schedule2L_fit.seed.head]
      simp
    | succ i ih =>
      obtain ⟨le, prev⟩ := ih (by omega)
      have next := payload_connected2L i (by omega)
      have data := a.pieces b (i := i + 2) (by omega) (by omega)
      unfold piece at data
      have eq := congrArg₂ (fun x y : ByteArray => x ++ y) prev data
      rw [ByteArray.extract_append_extract, ByteArray.extract_append_extract, Nat.min_eq_left le,
        Nat.max_eq_right (Nat.le_add_right ..), next] at eq
      exact ⟨le.trans ((Nat.le_add_right ..).trans next.le), eq⟩
  have pre := (aux 156 le_rfl).2
  rw [show 156 + 2 = 158 by rfl, schedule2L_fit.mix] at pre
  exact pre

theorem _root_.Packed674.S2.History2L.Trail2L.answer {L R t : Log} {v w : Proof} {p q : Nat} {s d : Digest}
    (a : Trail2L L v t p s) (b : Trail2L R w t q d) {i : Nat} (hi : i < p) :
    fmAns (target2L v) zeroDL L i = fmAns (target2L w) zeroDL R i := by
  obtain ⟨x, y, h, hx⟩ := a.data i hi
  obtain ⟨z, u, g, hz⟩ := b.data i (by rw [← b.len, a.len]; exact hi)
  rw [h, Option.some.injEq, Prod.mk.injEq] at g
  rw [hx, hz, g.2]

theorem _root_.Packed674.S2.History2L.Trail2L.state {L R t : Log} {v w : Proof} {p q : Nat} {s d : Digest}
    (a : Trail2L L v t p s) (b : Trail2L R w t q d) {i : Nat} (hi : i ≤ p)
    {x y : Digest} (h : At2L L v i x) (g : At2L R w i y) : x = y := by
  cases i with
  | zero => exact False.elim (Nat.lt_irrefl _ h.pos)
  | succ i =>
    have eq := a.answer b (i := i) hi
    exact Option.some.inj (h.answer.symm.trans (eq.trans g.answer))

theorem _root_.Packed674.S2.History2L.Trail2L.front_eq {vk c c' : Digest} {L R t : Log} {π ρ front other v w : Proof}
    {p q : Nat} {s d : Digest}
    (a : Trail2L L v t p s) (b : Trail2L R w t q d)
    (view : View2L π front v) (otherView : View2L ρ other w) (hi : 158 ≤ p)
    (key : matchesHeader2L vk c front = true) (key' : matchesHeader2L vk c' other = true) :
    front = other ∧ c = c' := by
  have pre := a.payload b hi
  have head := a.pieces b (i := 1) (by decide) (by omega)
  rw [piece, piece, schedule2L_fit.header] at head
  change v.extract 0 56 = w.extract 0 56 at head
  rw [view.header, otherView.header] at head
  have hdr := (restore_header2L view.hf key).trans
    ((congrArg (restoredHeader2L vk) head).trans (restore_header2L otherView.hf key').symm)
  simp only [matchesHeader2L, Bool.and_eq_true, beq_iff_eq] at key key'
  refine ⟨?_, key.1.1.symm.trans ((congrArg (fun z : Proof => Lvm.digestAt z 24) hdr).trans key'.1.1)⟩
  have body := congrArg (fun z : Proof => z.extract (120 + 136 - 120) (4552 + 136 - 120)) pre
  rw [ByteArray.extract_extract, ByteArray.extract_extract] at body
  change v.extract (120 + 136) (4552 + 136) = w.extract (120 + 136) (4552 + 136) at body
  rw [view.body 120 4552 le_rfl (by decide) le_rfl,
    otherView.body 120 4552 le_rfl (by decide) le_rfl] at body
  have eq := congrArg₂ (fun x y : ByteArray => x ++ y) hdr body
  rw [ByteArray.extract_append_extract, ByteArray.extract_append_extract,
    Nat.min_eq_left (by decide : 0 ≤ 120), Nat.max_eq_right (by decide : 120 ≤ 4552)] at eq
  rw [← view.hf, ByteArray.extract_zero_size,
    show front.size = other.size from view.hf.trans otherView.hf.symm,
    ByteArray.extract_zero_size] at eq
  exact eq

theorem _root_.Packed674.S2.History2L.Trail2L.seen {L t : Log} {v : Proof} {p : Nat} {s : Digest}
    (a : Trail2L L v t p s) {i : Nat} (hi : i < p) {x : Digest}
    (h : At2L L v (i + 1) x) : Seen t x := by
  obtain ⟨z, u, g, hz⟩ := a.data i hi
  have eq : u = x := Option.some.inj (hz.symm.trans h.answer)
  subst u
  exact ⟨_, List.mem_reverse.mp (List.mem_iff_getElem?.mpr ⟨i, g⟩)⟩

structure FrontData2L (vk : Digest) (t : Log) (p : Nat) (cl : FClaim) : Prop where
  source : ∃ (L : Log) (v π front : Proof) (s : Digest) (u : Wire.Cursor) (last : NS)
    (r : Compact.Result × Columns14.Internal.Extra) (stmt : Digest),
    Trail2L L v t p s ∧ View2L π front v ∧ matchesHeader2L vk stmt front = true ∧
    (∃ q, History L q t) ∧ ¬ FullBad L ∧
    At2L L v 38 u.st ∧ u.pending = π.extract 3904 4000 ∧ At2L L v 158 last.st ∧
    (∀ k : NS → OProg Bool, (k last).runLog L = some true →
      (driveN front [] Columns14.Internal.schedule (BEEP.Grid.privateStart u) k).runLog L = some true) ∧
    Columns14.Internal.capture stmt front last.acc.reverse = some (r, []) ∧
    cl = r.2.combined (r.1.claim (Columns14.Internal.headerView front))

attribute [local irreducible] Columns14.Internal.capture Columns14.Internal.schedule driveN

theorem FrontData2L.unique {vk : Digest} {t : Log} {p : Nat} {x y : FClaim}
    (a : FrontData2L vk t p x) (b : FrontData2L vk t p y) (hi : 158 ≤ p) : x = y := by
  obtain ⟨L, v, π, front, s, u, last, dot, stmt, tr, view, key, ⟨q, h⟩, clean,
    initialFact, buf, stop, drive, read, rfl⟩ := a.source
  obtain ⟨R, w, ρ, other, d, j, z, dt, stmt', ts, vs, key', ⟨r, g⟩, ok,
    start, bj, fin, drv, res, rfl⟩ := b.source
  obtain ⟨same, rfl⟩ := tr.front_eq ts view vs hi key key'
  subst other
  have seed := tr.state ts (by omega) initialFact start
  have pre := tr.payload ts hi
  have msg : u.pending = j.pending := by
    rw [buf, bj, ← view.seed 3904 4000 (by decide) (by decide) (by decide),
      ← vs.seed 3904 4000 (by decide) (by decide) (by decide)]
    have eq := congrArg (fun z : Proof => z.extract 40 136) pre
    rw [ByteArray.extract_extract, ByteArray.extract_extract] at eq
    exact eq
  have beginEq : BEEP.Grid.privateStart u = BEEP.Grid.privateStart j := by
    rw [BEEP.Grid.privateStart, BEEP.Grid.privateStart, seed, msg]
  have left := (drive_replay2L front h clean (tr.seen (by omega) stop) drive).2
  have right := (drive_replay2L front g ok (ts.seen (by omega) fin) drv).2
  let k := fun z : NS => OProg.ret (decide (z = last))
  have eq := left k
  rw [beginEq, right] at eq
  simp [k, OProg.runLog] at eq
  subst z
  rw [read, Option.some.injEq, Prod.mk.injEq] at res
  rw [res.1]

def firstWeightAt2L (vk : Digest) (t : Log) : (Tup E2 5 →ₗ[E2] E2) × E2 :=
  if h : ∃ cl, FrontData2L vk t t.length cl then
    let r := Wire.fieldOf (Machine.Chain.digestAt t 158)
    (initialWeight2L h.choose r, BEEP.firstBatch h.choose.v.toE2 ((queryAt t 158).extract 32 80) r)
  else (0, 0)

theorem first_weight2L {vk stmt : Digest} {L t : Log} {π front v : Proof} {n : Nat} {s : Digest}
    {q : ByteArray} {initial : Digest × Array Sample} {u : Wire.Cursor} {last : NS}
    {r : Compact.Result × Columns14.Internal.Extra} {i : Wire.Cursor} {eq : Equation} {e : Execution2L}
    (key : matchesHeader2L vk stmt front = true)
    (tr : Trail2L L v t n s) (hi : 159 ≤ n) (hist : History L q t)
    (clean : ¬ FullBad L) (view : View2L π front v)
    (seedAt : At2L L v 38 u.st) (buf : u.pending = π.extract 3904 4000)
    (stop : At2L L v 158 last.st)
    (drive : ∀ k : NS → OProg Bool, (k last).runLog L = some true →
      (driveN front [] Columns14.Internal.schedule (BEEP.Grid.privateStart u) k).runLog L = some true)
    (cap : Columns14.Internal.capture stmt front last.acc.reverse = some (r, []))
    (empty : last.buf.isEmpty = true)
    (run : Run2L L i u { u with st := last.st, pending := last.buf }
      (r.2.combined (r.1.claim (Columns14.Internal.headerView front))).v initial eq e)
    (history : HistoryAt2L L v π e) :
    let x := r.2.combined (r.1.claim (Columns14.Internal.headerView front))
    firstWeightAt2L vk t = (initialWeight2L x e.lambda.toE2,
      (start2L initial x.v e.answers e.lambda).target.toE2) := by
  intro x
  have fd : FrontData2L vk t t.length x := by
    rw [tr.len]
    exact ⟨⟨L, v, π, front, s, u, last, r, stmt, tr, view, key, ⟨q, hist⟩, clean,
      seedAt, buf, stop, drive, cap, rfl⟩⟩
  have ex : ∃ cl, FrontData2L vk t t.length cl := ⟨_, fd⟩
  obtain ⟨z, a, get, ans⟩ := tr.data 158 hi
  have same : a = e.v.st := Option.some.inj (ans.symm.trans history.first.state.answer)
  have mem := hist.sub _ (List.mem_reverse.mp (List.mem_iff_getElem?.mpr ⟨158, get⟩))
  obtain ⟨_, read, _, field, _⟩ := group_ok run.mix
  have nd : (L.map Prod.snd).Nodup := of_not_not fun bad => clean (.inr (.inl bad))
  have msg : target2L v 158 z = (BEEP.groupSeg e.u e.v).query :=
    congrArg Prod.fst (List.inj_on_of_nodup_map nd mem read same)
  obtain ⟨_, content, sz, hu⟩ := take_ok run.answers
  have clear : last.buf = .empty := by simpa [ByteArray.isEmpty] using empty
  have pending : e.u.pending = e.answers := by rw [hu]; simp [clear]
  have size : (digestBytes e.u.st).size = 32 := e.u.st.size_toArray
  have payload : (BEEP.groupSeg e.u e.v).query.extract 32 80 = e.answers := by
    rw [BEEP.groupSeg, ByteArray.extract_append_right_exact _ _ _ _ size.le, size, pending]
    change (e.answers ++ _).extract 0 48 = _
    rw [ByteArray.extract_append_left_exact _ _ _ _ sz.ge, ← sz, ByteArray.extract_zero_size]
  rw [firstWeightAt2L, dite_eq_left ex, ex.choose_spec.unique fd (by rw [tr.len]; omega),
    queryAt, Machine.Chain.digestAt, get, Option.getD_some]
  simp only [msg, same, field, payload]
  exact Prod.ext rfl (BEEP.initialBatch _ _ _).symm

def firstLoss2L (T : Tup E2 5) (cl : FClaim) (v : ByteArray) : Finset (Fin 1 → E2) :=
  if cl.dec.Holds 21 (recover2L T) then ∅ else
    (univ.filter fun r : E2 => BEEP.firstBatch cl.v.toE2 v r = initialWeight2L cl r T).image (fun r _ => r)

theorem firstPrice2L (T : Tup E2 5) (cl : FClaim) (v : ByteArray) :
    (firstLoss2L T cl v).card * 2 ^ 128 ≤ 4 * (2 ^ 128) ^ 1 := by
  unfold firstLoss2L
  split
  · simp
  next hbad =>
    have hcard : (univ.filter fun r : E2 =>
        BEEP.firstBatch cl.v.toE2 v r = initialWeight2L cl r T).card ≤ 3 :=
      recovery_bound2L cl T (readE v 0) (readE v 16) (readE v 32) hbad
    exact (Nat.mul_le_mul_right _ (card_image_le.trans hcard)).trans (by decide)

def fiveAt2L (t : Log) (k : Fin 2) : Five2L :=
  replayFive2L (through t (SharedChain2L.startAt2L k + 24)) (samplesAt2L t (seedRootAt2L k)).toList

def dataAt2L (pre t : Log) (k : Fin 2) := seedData2L k pre (rootAt2L t k)

def morePos2L (l : Layer2L) : {n : Nat} → Draw n → List Nat → List Nat
  | 0, _, ps => ps.take l.draws
  | _ + 1, x, ps => morePos2L l (Fin.tail x) (ps ++ TrialDraw2L.positions l ⟨(x 0).toArray⟩ 6)

def drawPos2L (l : Layer2L) (x : Draw (TrialDraw2L.extra l + 1)) : List Nat :=
  let b := digestBytes (x 0)
  morePos2L l (Fin.tail x) (TrialDraw2L.positions l (b.extract 0 16 ++ b.extract 24 32) 4)

def positionsAt2L (t : Log) (p : Nat) (l : Layer2L) : List Nat :=
  drawPos2L l (drawsAt2L t p (TrialDraw2L.extra l + 1))

def rowInputs2L (x : JointDomain2L.Position 0 → Word) (cs : Array (FE2 × FE2)) :
    List Nat → ByteArray → Array Sample → Array Sample
  | [], _, rs => rs
  | p :: rest, v, rs =>
      let point : FK := if hp : p < JointDomain2L.domainSize 0 then ⟨UInt64.ofBitVec (x ⟨p, hp⟩)⟩ else 0
      rowInputs2L x cs rest (v.extract 496 (496 + rest.length * 496))
        (TrialReader2L.collectRow cs point (Layer2L.first.expandPayload (v.extract 0 496)) rs)

def rowsAt2L (x : JointDomain2L.Position 0 → Word) (q : ByteArray) (t : Log) : Array Sample :=
  rowInputs2L x (challengesAt2L t (SharedChain2L.startAt2L 0))
    (positionsAt2L t (drawAt2L 0) Layer2L.first) (absorbed q) #[]

def highFive2L (b : ByteArray) : Array FE2 := Array.ofFn fun i : Fin 5 => readE b (16 * i.val)

structure MixInput2L where
  proj : E2[X] →ₗ[E2] E2
  y : E2
  samples : List Sample
  high : Array FE2

def mixInput2L (u : Assignment JointDomain2L.keys)
    (prior : Log → (Tup E2 5 →ₗ[E2] E2) × E2) (t : Log) (q : ByteArray) : MixInput2L :=
  let f := fiveAt2L t 0
  ⟨f.project (prior t).1, f.eval (prior t).2,
    f.e.out ++ (rowsAt2L (JointDomain2L.coordinates u 0) q t).toList, highFive2L (highAt2L t)⟩

def step2L (a : MixInput2L) (r : E2) : (Tup E2 5 →ₗ[E2] E2) × E2 :=
  (transfer2L (lowRecode2L 9 11168) a.proj r a.samples,
    a.y + r * (Adaptive.batchPoly (valueTerm2L a.high) a.samples).eval r)

def lastWeightAt2L (vk : Digest) (u : Assignment JointDomain2L.keys) (t : Log) :=
  step2L (mixInput2L u (firstWeightAt2L vk) t (queryAt t (mixAt2L 1)))
    (Wire.fieldOf (Machine.Chain.digestAt t (mixAt2L 1)))

def messageAt2L (k : Fin 2) (x : JointDomain2L.Position k → Word) (pre t : Log) : Tup E2 5 :=
  select2L x (dataAt2L pre t k) (samplesAt2L t (seedRootAt2L k)).toList

abbrev Base2L {k : Fin 2} (x : JointDomain2L.Position k → Word) :=
  Log → ByteArray → Log → LayerState2L x 5

def seedFeed2L {k : Fin 2} (x : JointDomain2L.Position k → Word) (p : Nat) (f : Base2L x) :
    Feed2L x 5 := fun pre q t => (f pre q t, (samplesAt2L t p).toList)

def layerBase2L {u : Assignment JointDomain2L.keys} (i : Fin (JointDomain2L.maskLimit u)) (k : Fin 2)
    (input : Log → (Tup E2 5 →ₗ[E2] E2) × E2) : Base2L (JointDomain2L.coordinates u k) :=
  fun pre _ t =>
    let x := JointDomain2L.coordinates u k
    let R := if hr : ¬ Lvm6.Balanced.Repeats 19 x then chartAt2L u k i hr else ∅
    initialLayer2L k x (dataAt2L pre t k) (input t).1 (input t).2
      (samplesAt2L t (seedRootAt2L k)).toList R

private theorem sampleTest_ok2L {α : Type} {P : VerifierProgram α} {pre : List Ev → Prop}
    {post : α → List Ev → Prop} (S : Spec P pre post Lvm6.Params17BS.εIB_enn 0 0) (h : List Ev) (n : Nat) :
    OrdinaryTest2L (BEEP.Grid.sampleTest S h n) := ⟨rfl, fun a => follow_away2L _ a⟩

attribute [local irreducible] Columns14.Internal.checkedData Unified.Terminal.liveOk

def privateChoose2L (x : Hdr) (stmt : Digest) (s : Stack) : List Ev → Nat → Test :=
  if valid : Unified.Terminal.liveOk = true then
    if check : Columns14.Internal.checkedData.1 = true then
      if low : IsLowB s then BEEP.Grid.sampleTest (Shared.PrivateGrid.frontSpec valid check x stmt s low)
      else fun _ _ => .skip
    else fun _ _ => .skip
  else fun _ _ => .skip

private theorem grid_choose_ordinary2L (x : Hdr) (stmt : Digest) (s : Stack) (h' : List Ev) (n : Nat) :
    OrdinaryTest2L (privateChoose2L x stmt s h' n) := by
  unfold privateChoose2L
  split
  · split
    · split
      · exact sampleTest_ok2L _ _ _
      · exact skip_ok2L
    · exact skip_ok2L
  · exact skip_ok2L

private theorem grid_parse_ordinary2L (test : List Ev → Nat → Test)
    (ht : ∀ h' n, OrdinaryTest2L (test h' n)) :
    ∀ (gs : List BEEP.Grid.Group) h k xs q, OrdinaryTest2L (BEEP.Grid.parse test gs h k xs q)
  | [], _, _, _, _ => skip_ok2L
  | (_, n) :: gs, h, k, xs, q => by
      unfold BEEP.Grid.parse
      dsimp only
      split
      · exact ht _ _
      · exact grid_parse_ordinary2L test ht gs _ _ _ _

def firstMix2L (vk : Digest) (u : Assignment JointDomain2L.keys) : Ordinary2L := fun pre q t =>
  if h : ∃ cl, FrontData2L vk t 158 cl then
    let T := messageAt2L 0 (JointDomain2L.coordinates u 0) pre t
    ⟨Test.fields 4 (firstLoss2L T h.choose (q.extract 32 80)) (firstPrice2L _ _ _),
      ⟨rfl, fun a => follow_away2L _ a⟩⟩
  else ⟨Test.skip, skip_ok2L⟩

def earlyPolyAt2L (x : JointDomain2L.Position 1 → Word) (pre t : Log) : E2[X] :=
  full2L (interleaved2L 9 (messageAt2L 1 x pre t)) (highFive2L (highAt2L t))

def terminalAt2L (t : Log) : Array FE2 :=
  let q := (t.head?.getD default).1
  let raw := q.extract 32 (32 + 5664)
  Array.ofFn fun i : Fin Recover10.terminalSize => readE raw (16 * i.val)

def polynomials2L (u : Assignment JointDomain2L.keys) : Fin 2 → Log → Log → E2[X] :=
  ![earlyPolyAt2L (JointDomain2L.coordinates u 1),
    fun _ t => Basis.message Recover10.terminalSize (highE (terminalAt2L t))]

theorem switch_ok2L (price : Nat) (bad : Finset (Fin 1 → E2)) :
    OrdinaryTest2L (Machine.priceSwitch price bad) := by
  unfold Machine.priceSwitch
  split
  · exact ⟨rfl, fun a => follow_away2L _ a⟩
  · exact skip_ok2L

def ordinarySwitch2L (price : Nat) (bad : Finset (Fin 1 → E2)) :
    {t : Test // t.excess = 0 ∧ ∀ a, JointDomain2L.Away (t.run a)} :=
  ⟨Machine.priceSwitch price bad, switch_ok2L price bad⟩

def laterMix2L (vk : Digest) (u : Assignment JointDomain2L.keys) : Ordinary2L := fun pre q t =>
  let a := mixInput2L u (firstWeightAt2L vk) t q
  let P := earlyPolyAt2L (JointDomain2L.coordinates u 1) pre t
  let bad := BEEP.switchEvent (a.proj P - a.y) P a.samples
  ordinarySwitch2L (10 + Layer2L.first.draws) bad

def grid2L (vk : Digest) (u : Assignment JointDomain2L.keys) : Ordinary2L := fun pre q t =>
  let T := messageAt2L 0 (JointDomain2L.coordinates u 0) pre ((q, default) :: t)
  let test := privateChoose2L (privateHeader2L vk t) (privateStatement2L vk t) (recover2L T)
  ⟨BEEP.Grid.parse test BEEP.Grid.privateGroups [] 128 (t.reverse.drop 38) q,
    grid_parse_ordinary2L _ (grid_choose_ordinary2L _ _ _) _ _ _ _ _⟩

def drawSites2L (u : Assignment JointDomain2L.keys) (k : Fin 2) (pre : Log) (_ : ByteArray) (t : Log) :=
  let past := drawPast2L k t
  let root := rootAt2L past k
  let cs := challengesAt2L past (SharedChain2L.startAt2L k)
  (sites2L k (frozenPrefix pre root) root (JointDomain2L.coordinates u k) cs (polynomials2L u k pre t)).image Fin.val ∪
    exceptions2L (Replay2L.tree2L k) pre

def route2L (vk : Digest) : Route2L where
  feed u i k := seedFeed2L (JointDomain2L.coordinates u k) (seedRootAt2L k)
    (layerBase2L i k (![firstWeightAt2L vk, lastWeightAt2L vk u] k))
  mix u _ := ![firstMix2L vk u, laterMix2L vk u]
  grid u _ := grid2L vk u
  sites := drawSites2L

theorem buffer_read2L {more t : Log} {q : ByteArray} {w : Wire.Cursor}
    (len : t.length = 38) (size : w.pending.size = 96)
    (eq : ∃ b : ByteArray, (more.headD (q, default)).1 = digestBytes w.st ++ (w.pending ++ b)) :
    seedBuffer2L ((q, default) :: (more.reverse ++ t)) 2 = w.pending := by
  obtain ⟨b, hb⟩ := eq
  have hd : (digestBytes w.st).size = 32 := w.st.size_toArray
  rw [seedBuffer2L, queryAt, List.reverse_cons, List.reverse_append, List.reverse_reverse,
    List.append_assoc, List.getElem?_append_right (by rw [List.length_reverse, len]),
    List.length_reverse, len]
  have first : (((more ++ [(q, default)])[0]?).getD default).1 = (more.headD (q, default)).1 := by
    cases more <;> rfl
  change (((more ++ [(q, default)])[0]?).getD default).1.extract 32 128 = _
  rw [first, hb, ByteArray.extract_append_right_exact _ _ _ _ hd.le, hd]
  change (w.pending ++ b).extract 0 96 = _
  rw [ByteArray.extract_append_left_exact _ _ _ _ size.ge, ← size, ByteArray.extract_zero_size]

theorem selected_read2L {L t more pre tail : Log} {q : ByteArray} {v : Proof}
    {u : Assignment JointDomain2L.keys} {c w : Wire.Cursor} {initial : Digest × Array Sample}
    {j : Fin L.length}
    (clean : ¬ FullBad L) (seed : Seeded2L L 0 initial c w)
    (before : At2L L v 38 w.st) (entry : Root2L.TrialRoot2L (Replay2L.tree2L 0) L initial.1 j)
    (tr : Trail2L L v t 38 w.st) (eq : L = pre ++ tail) (hist : History pre q (more.reverse ++ t))
    (msg : ∃ b : ByteArray, (more.headD (q, default)).1 = digestBytes w.st ++ (w.pending ++ b)) :
    messageAt2L 0 (JointDomain2L.coordinates u 0) pre ((q, default) :: (more.reverse ++ t)) =
      select2L (JointDomain2L.coordinates u 0) (rowsBefore2L L 0 (j.val + 1) initial.1) initial.2.toList := by
  obtain ⟨r, hist₀⟩ := earlier2L hist (by decide) tr.len
  have hfrz := tr.frozen clean (by decide) seed before eq hist₀ entry
  have hdata : dataAt2L pre t 0 = rowsBefore2L L 0 (j.val + 1) initial.1 := by
    funext idx
    unfold dataAt2L seedData2L rowsBefore2L
    rw [hfrz, tr.rootAt clean (by decide) seed before eq hist₀]
  have len := (seed_run2L seed.source.1 seed.source.2).2.2.2.1
  obtain ⟨seg, _, _, _, fin, samples, _⟩ := seed_capture2L seed.source.1 seed.source.2
  have ds₀ := tr.drawsAt clean fin before (by decide)
  have ss : samplesAt2L ((q, default) :: (more.reverse ++ t)) 2 = initial.2 := by
    have ds := draws_read2L (more := (q, default) :: more.reverse) tr.len (p := 2) (n := 36) (by decide)
    rw [samplesAt2L, buffer_read2L tr.len len msg, ← List.cons_append, ds, ds₀, samples]
  rw [messageAt2L, show seedRootAt2L 0 = 2 from rfl, ss]
  have same : dataAt2L pre (((q, default) :: more.reverse) ++ t) 0 = dataAt2L pre t 0 := by
    unfold dataAt2L rootAt2L queryAt
    rw [lookup2L tr.len _ (by decide)]
  change select2L _ (dataAt2L pre (((q, default) :: more.reverse) ++ t) 0) _ = _
  rw [same, hdata]

theorem grid_issue2L (vk : Digest) (a : Assignment JointDomain2L.keys)
    (i : Fin (JointDomain2L.maskLimit a)) {pre t : Log} {q : ByteArray}
    (lo : 38 ≤ t.length) (hi : t.length < 158) :
    issue2L (route2L vk).events a i pre q t = (grid2L vk a pre q t).val := by
  have free : ¬ ∃ x : Charge2L, slot2L x = t.length := by
    rintro ⟨x, h⟩
    have bound : ∀ x : Charge2L, slot2L x < 38 ∨ 158 ≤ slot2L x := by
      intro b
      rcases b with k | k | ⟨k, j⟩ | k
      · fin_cases k <;> decide
      · fin_cases k <;> decide
      · fin_cases k <;> fin_cases j <;> decide
      · fin_cases k <;> decide
    have := bound x
    omega
  have notDraw : ¬ ∃ k, drawAt2L k = t.length := by
    rintro ⟨k, h⟩
    exact free ⟨.draw k, h⟩
  rw [issue2L, dite_eq_right notDraw]
  simp only [Route2L.events, dite_eq_right free]
  rfl

attribute [local irreducible] BEEP.Grid.privateGroups BEEP.Grid.parse privateHeader2L privateStatement2L
  messageAt2L select2L recover2L

theorem grid_start2L {vk stmt : Digest} {L t : Log} {π front v : Proof}
    {u : Assignment JointDomain2L.keys} {c w : Wire.Cursor} {initial : Digest × Array Sample}
    {j : Fin L.length}
    (key : matchesHeader2L vk stmt front = true)
    (clean : ¬ FullBad L) (seed : Seeded2L L 0 initial c w)
    (view : View2L π front v) (before : At2L L v 38 w.st)
    (entry : Root2L.TrialRoot2L (Replay2L.tree2L 0) L initial.1 j)
    (tr : Trail2L L v t 38 w.st) (i : Fin (JointDomain2L.maskLimit u))
    {s : Stack} (hs : s = recover2L (select2L (JointDomain2L.coordinates u 0)
      (rowsBefore2L L 0 (j.val + 1) initial.1) initial.2.toList))
    (low : IsLowB s) (st : Unified.Terminal.liveOk = true)
    (check : Columns14.Internal.checkedData.1 = true) :
    BEEP.Grid.Fixed (issue2L (route2L vk).events u i)
      (BEEP.Grid.sampleTest (Shared.PrivateGrid.frontSpec st check (Columns14.Internal.headerView front) stmt s low))
      L t BEEP.Grid.privateGroups [] (BEEP.Grid.privateStart w) := by
  intro more y prefixLog suffix eq hist msg lt
  rw [BEEP.Grid.privateDraws] at lt
  have len := (seed_run2L seed.source.1 seed.source.2).2.2.2.1
  have hdrop : (more.reverse ++ t).reverse.drop 38 = more := by
    rw [List.reverse_append, List.reverse_reverse]
    exact (show t.reverse.length = 38 from (List.length_reverse.trans tr.len)) ▸ List.drop_left
  rw [grid_issue2L vk _ _ (by rw [List.length_append, List.length_reverse, tr.len]; omega)
    (by rw [List.length_append, List.length_reverse, tr.len]; omega)]
  change BEEP.Grid.parse (privateChoose2L _ _ _) BEEP.Grid.privateGroups [] 128 _ _ = _
  obtain ⟨headerEq, stmtEq⟩ := header_read2L (more := more.reverse) view tr key
  rw [hdrop, headerEq, stmtEq,
    selected_read2L (u := u) clean seed before entry tr eq hist msg, ← hs,
    privateChoose2L, dite_eq_left st, dite_eq_left check, dite_eq_left low,
    show (BEEP.Grid.privateStart w).buf.size = 96 from len]

def Selected2L (e : Events2L) (L : Log) (u : Assignment JointDomain2L.keys) : Prop :=
  (∀ i, (Future.book (plans2L e (Table.complete L u) i) L).failed = false) ∧
  Good2L (Table.complete L u)

theorem more_run2L {l : Layer2L} {pre tail : Log} {q : ByteArray} {a : Digest}
    (bad : List Nat → Prop) (n : Nat) (ps : List Nat) {out : List Nat} {last : Digest}
    (clean : ¬ FullBad ((pre ++ [(q, a)]) ++ tail))
    (h : (TrialDraw2L.morePositions l n a ps).runLog ((pre ++ [(q, a)]) ++ tail) = some (out, last)) :
    Future.run (TrialDraw2L.more l bad n a ps) tail = .done (decide (bad out)) := by
  induction n generalizing pre tail q a ps with
  | zero =>
    rw [TrialDraw2L.morePositions, OProg.runLog] at h
    cases h
    rw [TrialDraw2L.more, Future.run_done]
  | succ n ih =>
    rw [TrialDraw2L.morePositions] at h
    obtain ⟨b, mem, hb⟩ := Layer.query_inv h
    have later := Machine.answer_later clean (b := b) (by rw [ByteArray.append_empty]; exact mem)
    obtain ⟨xs, ys, rfl⟩ := List.append_of_mem later
    have unique : (((pre ++ [(q, a)]) ++ (xs ++ (digestBytes a ++ ByteArray.empty, b) :: ys)).map Prod.fst).Nodup :=
      Classical.byContradiction fun e => clean (.inl e)
    rw [List.map_append, List.nodup_append] at unique
    rw [TrialDraw2L.more, ByteArray.append_empty,
      Future.run_answer _ _ _ _ _ (by simpa only [ByteArray.append_empty] using unique.2.1)]
    rw [← List.append_assoc, show (digestBytes a ++ ByteArray.empty, b) :: ys =
      [(digestBytes a ++ ByteArray.empty, b)] ++ ys from rfl, ← List.append_assoc] at clean hb
    exact ih _ clean hb

theorem draw_run2L {l : Layer2L} {pre tail : Log} {q : ByteArray} {a : Digest}
    (S : Finset Nat) {out : List Nat} {last state : Digest} {nonce : ByteArray}
    (clean : ¬ FullBad ((pre ++ [(q, a)]) ++ tail))
    (hq : q = digestBytes state ++ nonce)
    (h : (trialDraw l state nonce).runLog ((pre ++ [(q, a)]) ++ tail) = some (some (out, last))) :
    Future.run (TrialDraw2L.drawFuture l S a) tail = .done (decide (Future.inside S out)) := by
  subst q
  unfold trialDraw at h
  split at h
  next =>
    obtain ⟨b, mem, hb⟩ := Layer.query_inv h
    have equal : a = b := by
      have uniq : (((pre ++ [(digestBytes state ++ nonce, a)]) ++ tail).map Prod.fst).Nodup :=
        Classical.byContradiction fun e => clean (.inl e)
      have m : (digestBytes state ++ nonce, a) ∈ (pre ++ [(digestBytes state ++ nonce, a)]) ++ tail := by simp
      obtain ⟨i, hi, ei⟩ := List.mem_iff_getElem.mp m
      obtain ⟨j, hj, ej⟩ := List.mem_iff_getElem.mp mem
      let log := (pre ++ [(digestBytes state ++ nonce, a)]) ++ tail
      have same : (log.map Prod.fst)[i]'(by simpa [log] using hi) =
          (log.map Prod.fst)[j]'(by simpa [log] using hj) := by
        unfold log
        rw [List.getElem_map, List.getElem_map, ei, ej]; rfl
      have ij := uniq.getElem_inj_iff.mp same
      subst j
      rw [ei] at ej
      exact (Prod.mk.inj ej).2
    subst b
    dsimp only at hb
    split at hb
    next paid =>
      obtain ⟨v, hv, ret⟩ := Wire.bind_inv hb
      change some (some v) = some (some (out, last)) at ret
      cases ret
      unfold TrialDraw2L.drawFuture
      rw [ite_eq_left (show Wire.ticket a < l.ticket from paid)]
      exact more_run2L (Future.inside S) _ _ clean hv
    next => cases hb
  next => cases h

theorem pricedDraw_live2L {l : Layer2L} {L pre tail : Log} {S : Finset Nat}
    {out : List Nat} {last state a : Digest} {q nonce : ByteArray}
    (size : S.card ≤ TrialDraw2L.allowance l + truncHitWeight l.idx L)
    (clean : ¬ FullBad ((pre ++ [(q, a)]) ++ tail))
    (hq : q = digestBytes state ++ nonce)
    (h : (trialDraw l state nonce).runLog ((pre ++ [(q, a)]) ++ tail) = some (some (out, last))) :
    Future.run ((TrialDraw2L.pricedDraw l L S).run a) tail = .done (decide (Future.inside S out)) := by
  change Future.run (TrialDraw2L.drawFuture l (TrialDraw2L.drawSet l L S) a) tail = _
  rw [TrialDraw2L.drawSet, ite_eq_left size]
  exact draw_run2L S clean hq h

theorem quota2L_bound {e : Events2L} {u : Assignment JointDomain2L.keys} {L pre tail t : Log}
    {k : Fin 2} {state a last : Digest} {nonce : ByteArray} {ps : List Nat}
    (clean : ¬ FullBad L) (sel : Selected2L e L u)
    (hist : History L (digestBytes state ++ nonce) t) (len : t.length = drawAt2L k)
    (sep : ¬ Layer2L.IsMerkleSize (digestBytes state ++ nonce).size)
    (eq : L = (pre ++ [(digestBytes state ++ nonce, a)]) ++ tail)
    (draw : (trialDraw (Replay2L.tree2L k) state nonce).runLog L = some (some (ps, last)))
    (S : Finset (JointDomain2L.Position k)) (extra : Finset Nat)
    (small : extra.card ≤ truncHitWeight (Replay2L.tree2L k).idx pre)
    (posted : e.sites (Table.complete L u) k pre (digestBytes state ++ nonce) t = S.image Fin.val ∪ extra)
    (covered : ∀ j ∈ ps, j ∈ S.image Fin.val ∪ extra) :
    JointPrice2L.agree k + (JointPrice2L.pad k + 1) ≤ S.card := by
  let v := Table.complete L u
  let i := primary v
  let p := plans2L e v i
  have live : (book p L).failed = false := sel.1 i
  obtain ⟨ne, iss⟩ := issued2L hist clean (issue2L e v i) eq sep
  rw [show i = primary v from rfl, draw_hit2L e v k pre t _ len, posted] at iss
  by_contra! h
  have limit : TrialDraw2L.allowance (Replay2L.tree2L k) = JointPrice2L.agree k + JointPrice2L.pad k := by
    fin_cases k <;> decide
  have low : (S.image Fin.val ∪ extra).card ≤
      TrialDraw2L.allowance (Replay2L.tree2L k) + truncHitWeight (Replay2L.tree2L k).idx pre := by
    have := card_union_le (S.image Fin.val) extra
    have : (S.image Fin.val).card ≤ S.card := card_image_le
    omega
  rw [eq] at clean draw live
  have safeDraw := Future.safe ne live
  have htree : layerOf k = Replay2L.tree2L k := by fin_cases k <;> rfl
  change p.issue pre _ = (TrialDraw2L.pricedDraw (layerOf k) pre (S.image Fin.val ∪ extra)).run at iss
  rw [htree] at iss
  rw [iss, pricedDraw_live2L low clean rfl draw, Future.hit] at safeDraw
  exact of_decide_eq_false safeDraw covered

theorem concrete_law2L (vk : Digest) :
    MaskLaw2L (FiatShamir.combined (price2L (route2L vk).events)) :=
  unifiedLaw2L (route2L vk).events

end
end Packed674.S2.Events2L
