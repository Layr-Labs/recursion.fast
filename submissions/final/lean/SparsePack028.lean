import UnifiedForest
import UnifiedDecoderSound
import UnifiedSeed
import UnifiedRefinement
import UnifiedEntry

section ScopeUnifiedSimulation
namespace Packed674.FiatShamir
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
open Lvm6.Inner4Ary.Whir4Ext
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner
open LeanVM.Protocol.EndToEnd.Front
open Lvm.FS Lvm.E2V
open Lvm.Replay hiding bl
open Lvm6.TwoLevel hiding wGlueE2_2L den_wGlueE2_2L hglue_E2_2L
open Lvm6.Whir hiding εW
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Rel Lvm6.Inner4Ary.Phases
open Lvm6.Inner4Ary.SpD8 Lvm6.Inner4Ary.Ty2
open Polynomial Finset
open scoped NNReal ENNReal

private theorem bl_len (b : ByteArray) : (Lvm.Replay.bl b).length = b.size := rfl
open Lvm6.V (Val replay replayP tt keepPs addPs)

private theorem digestBytes_size (d : Digest) : (Lvm.digestBytes d).size = 32 := d.size_toArray

private theorem win_digestBytes_append (d : Digest) (rest : ByteArray) :
    win (Lvm.digestBytes d ++ rest) 0 = d := by
  have hqb : ∀ b : ByteArray, Lvm.FS.qb b = Lvm.Replay.bl b := fun _ => rfl
  unfold win; simp only [hqb, Lvm.Replay.bl_append, List.drop_zero]
  apply Vector.ext; intro t ht
  have hdl : (Lvm.Replay.bl (Lvm.digestBytes d)).length = 32 := by rw [bl_len, digestBytes_size]
  simp only [dg, Vector.getElem_ofFn, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by omega : t < (Lvm.Replay.bl (Lvm.digestBytes d)).length)]
  simp [Lvm.Replay.bl, Lvm.digestBytes, Vector.getElem?_eq_getElem ht]

private theorem find_index_of_find?_some {α : Type} {l : List α} {p : α → Bool} {e : α}
    (h : l.find? p = some e) : ∃ i < l.length, l[i]? = some e ∧ p e = true := by
  obtain ⟨i, hi, hei⟩ := List.getElem_of_mem (List.mem_of_find?_eq_some h)
  exact ⟨i, hi, by rw [List.getElem?_eq_getElem hi, hei], List.find?_some h⟩

private theorem idx_lt_of_inWins4 {L : Log} (hb : ¬ FullBad4 L) {i j : ℕ} {qi qj : ByteArray} {ai aj : Digest}
    (hi : L[i]? = some (qi, ai)) (hj : L[j]? = some (qj, aj)) (hin : InWins4 ai qj) : i < j := by
  have hilt : i < L.length := by cases lt_or_ge i L.length with | inl h => exact h | inr h => simp [List.getElem?_eq_none h] at hi
  have hjlt : j < L.length := by cases lt_or_ge j L.length with | inl h => exact h | inr h => simp [List.getElem?_eq_none h] at hj
  rw [List.getElem?_eq_getElem hilt, Option.some.injEq] at hi
  rw [List.getElem?_eq_getElem hjlt, Option.some.injEq] at hj
  by_contra hge
  have hji : j ≤ i := Nat.le_of_not_lt hge
  exact hb (Or.inr (Or.inr ⟨j, i, hji, hilt, by rw [hi, hj]; exact hin⟩))

private theorem reads4_of_list {b : ℕ} : ∀ (rds : List (ℕ × Bytes)) (p : VerifierProgram Bool) (h : List Ev)
    (tr : List Val),
    (∀ pr ∈ rds, pr.2.length = pr.1) →
    (∀ k < rds.length, (rdWidths4 b).getD (nReads4 h + k) 16 = (rds.map Prod.fst).getD k 0) →
    replayP p (rds.map (fun pr => Val.e (eOfBytes pr.2)) ++ tr) = some (true, []) →
    ∃ p' h', Reads4 b p h (rds.flatMap Prod.snd) p' h' ∧
      h' = h ++ rds.map (fun pr => Ev.read (eOfBytes pr.2)) ∧
      replayP p' tr = some (true, [])
  | [], p, h, tr, _, _, hrep => ⟨p, h, Reads4.nil, by simp, hrep⟩
  | (w, bs) :: rest, p, h, tr, hlen, hwd, hrep => by
    have hbs : bs.length = w := hlen (w, bs) List.mem_cons_self
    have hw0 : (rdWidths4 b).getD (nReads4 h) 16 = w := by
      have := hwd 0 (by simp); simpa using this
    cases p with
    | read k =>
      simp only [List.map_cons, List.cons_append, Lvm6.V.replayP] at hrep
      have hwd' : ∀ j < rest.length,
          (rdWidths4 b).getD (nReads4 (h ++ [Ev.read (eOfBytes bs)]) + j) 16 = (rest.map Prod.fst).getD j 0 := by
        intro j hj
        have h1 := hwd (j + 1) (by simp; omega)
        rw [nReads4_append, show nReads4 [Ev.read (eOfBytes bs)] = 1 from rfl,
          show nReads4 h + 1 + j = nReads4 h + (j + 1) by omega]
        simpa using h1
      obtain ⟨p', h', hr', hh', hrep'⟩ := reads4_of_list rest (k (eOfBytes bs)) (h ++ [Ev.read (eOfBytes bs)]) tr
        (fun pr hp => hlen pr (List.mem_cons_of_mem _ hp)) hwd' hrep
      refine ⟨p', h', ?_, by simpa [List.append_assoc] using hh', hrep'⟩
      have htake : (bs ++ rest.flatMap Prod.snd).take ((rdWidths4 b).getD (nReads4 h) 16) = bs := by
        rw [hw0, List.take_left' hbs]
      have hdrop : (bs ++ rest.flatMap Prod.snd).drop ((rdWidths4 b).getD (nReads4 h) 16) = rest.flatMap Prod.snd := by
        rw [hw0, List.drop_left' hbs]
      have hle : (rdWidths4 b).getD (nReads4 h) 16 ≤ (bs ++ rest.flatMap Prod.snd).length := by
        rw [hw0, List.length_append, hbs]; omega
      exact Reads4.step hle (by simp only [List.flatMap_cons]; rwa [htake, hdrop])
    | ret _ | fail | sample _ | grind _ _ | commit _ _ _ | query _ _ _ =>
      simp [Lvm6.V.replayP] at hrep

private theorem replayP_no_query_of_non_rows {p : VerifierProgram Bool} {v : Val} {tr : List Val}
    (hrep : replayP p (v :: tr) = some (true, [])) (hnr : ∀ i ps rows, v ≠ Val.rows i ps rows) :
    ∀ i ps k, p ≠ .query i ps k := by
  intro i ps k heq; subst heq
  cases v with
  | rows i' ps' rows' => exact hnr i' ps' rows' rfl
  | e _ | c _ | cap _ _ => simp [Lvm6.V.replayP] at hrep

private theorem bl_extract_eq (π : ByteArray) (o w : ℕ) (h : o + w ≤ π.size) :
    Lvm.Replay.bl (π.extract o (o + w)) = ((Lvm.Replay.bl π).drop o).take w := by
  apply List.ext_getElem
  · simp [bl_len, ByteArray.size_extract]; omega
  · intro i h1 h2
    simp only [Lvm.Replay.bl, ByteArray.data_extract, Array.toList_extract,
      List.getElem_take, List.getElem_drop]

private theorem win_extract_2048 (π : ByteArray) (co idx : ℕ) (hco : co + 2048 ≤ π.size) (hidx : idx < 64) :
    win (π.extract co (co + 2048)) (32 * idx) = Lvm.digestAt π (co + 32 * idx) := by
  apply Vector.ext; intro k hk
  unfold win Lvm.digestAt
  have hqb : ∀ b : ByteArray, Lvm.FS.qb b = Lvm.Replay.bl b := fun _ => rfl
  simp only [dg, hqb, Vector.getElem_ofFn, bl_extract_eq π co 2048 hco,
    List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop]
  have h1 : 32 * idx + k < 2048 := by omega
  have h2 : co + 32 * idx + k < π.size := by omega
  have h2' : co + (32 * idx + k) < (Lvm.Replay.bl π).length := by rw [bl_len]; omega
  simp only [↓reduceIte, h1, List.getElem?_eq_getElem h2', Option.getD_some]
  have h3 : co + (32 * idx + k) = co + 32 * idx + k := by omega
  show π.data[co + (32 * idx + k)] = π.get! (co + 32 * idx + k)
  have h4 : π.data[co + (32 * idx + k)] = π.data[co + 32 * idx + k] := by congr 1
  rw [h4]
  symm; exact getElem!_pos π.data (co + 32 * idx + k) h2

private theorem forall₂_snoc4 {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β} {a : α} {b : β}
    (h : List.Forall₂ R l₁ l₂) (hab : R a b) : List.Forall₂ R (l₁ ++ [a]) (l₂ ++ [b]) := by
  induction h with
  | nil => exact List.Forall₂.cons hab List.Forall₂.nil
  | cons h1 _ ih => exact List.Forall₂.cons h1 ih

-- Helper: simulate one `rdStep4`, `drawStep4`, `absorbCapChunks4`, `openN4W`, `stepItem4`, `walk4`!
-- To keep proofs modular and fast-elaborating, we pass `remWidths` explicitly instead of `remSched`!
private structure WalkSim4WData (L : Log) (π : ByteArray) (b : ℕ) (x : Pair) (ns : NS4)
    (remW : List ℕ) (trRem : List Val) : Type where
  j        : ℕ
  s        : PS4
  h_cur    : List Ev
  p_cur    : VerifierProgram Bool
  rds      : List (ℕ × Bytes)
  capBytes : List (ℕ × ByteArray)
  hNode    : IsNode4 L j (.prog b x s)
  hj       : ∃ q, L[j]? = some (q, ns.st)
  hOpens   : Opens4 (s.p, s.h) (p_cur, h_cur)
  hRds     : Lvm.Replay.bl ns.buf = rds.flatMap Prod.snd
  hRdsLen  : ∀ p ∈ rds, p.2.length = p.1
  hWidths  : (rdWidths4 b).drop (nReads4 h_cur) = rds.map Prod.fst ++ remW
  hCapsLen : ns.caps.length = capBytes.length
  hCommits : (commits h_cur).length = ns.caps.length
  hCapEq   : ∀ idx < ns.caps.length,
    ∃ co ht lv lb cb,
      ns.caps[idx]? = some (co, ht, lv, lb) ∧
      capBytes[idx]? = some (ht, cb) ∧
      co + 2048 ≤ π.size ∧
      cb = π.extract co (co + 2048) ∧
      lv = capLog4 ∧
      (ht = 22 ∨ ht = 20) ∧
      (commits h_cur)[idx]? = some (ht, lb / 8, word4Of L cb ht lb)
  hEvAcc   : List.Forall₂ (EvMatchesNV4 π) (h_cur ++ rds.map (fun pr => Ev.read (eOfBytes pr.2))) ns.acc.reverse
  hReplay  : replayP p_cur (rds.map (fun pr => Val.e (eOfBytes pr.2)) ++ trRem) = some (true, [])

private abbrev WalkSim4W (L : Log) (π : ByteArray) (b : ℕ) (x : Pair) (ns : NS4)
    (remW : List ℕ) (trRem : List Val) : Prop :=
  Nonempty (WalkSim4WData L π b x ns remW trRem)

private theorem rdStep4_walkSim {L : Log} {π : ByteArray} {b : ℕ} {x : Pair} {w : ℕ} (hw : 0 < w)
    {ns : NS4} {remW : List ℕ} {trRem : List Val} {k : NS4 → OProg Bool}
    (hsim : WalkSim4W L π b x ns (w :: remW) (Val.e (eOfBytes (((Lvm.Replay.bl π).drop ns.off).take w)) :: trRem))
    (hrun : (rdStep4 π w ns k).runLog L = some true) :
    let ns' := { ns with off := ns.off + w, buf := ns.buf ++ π.extract ns.off (ns.off + w), acc := .rd ns.off w :: ns.acc }
    WalkSim4W L π b x ns' remW trRem ∧ (k ns').runLog L = some true := by
  obtain ⟨hsim⟩ := hsim
  unfold rdStep4 at hrun
  split at hrun
  · simp [OProg.runLog] at hrun
  · rename_i hge
    have hle : ns.off + w ≤ π.size := by omega
    set bs := ((Lvm.Replay.bl π).drop ns.off).take w
    have hbs : Lvm.Replay.bl (π.extract ns.off (ns.off + w)) = bs := bl_extract_eq π ns.off w hle
    have hbsLen : bs.length = w := by simp [bs, bl_len]; omega
    refine ⟨⟨{
      j := hsim.j, s := hsim.s, h_cur := hsim.h_cur, p_cur := hsim.p_cur,
      rds := hsim.rds ++ [(w, bs)], capBytes := hsim.capBytes,
      hNode := hsim.hNode, hj := hsim.hj, hOpens := hsim.hOpens,
      hRds := by rw [Lvm.Replay.bl_append, hsim.hRds, hbs, List.flatMap_append]; simp,
      hRdsLen := fun p hp => by
        rcases List.mem_append.mp hp with hp | hp
        · exact hsim.hRdsLen p hp
        · simp at hp; subst hp; exact hbsLen
      hWidths := by rw [hsim.hWidths, List.map_append]; simp
      hCapsLen := hsim.hCapsLen, hCommits := hsim.hCommits, hCapEq := hsim.hCapEq,
      hEvAcc := by
        simp only [List.map_append, List.map_singleton, ← List.append_assoc, List.reverse_cons]
        exact forall₂_snoc4 hsim.hEvAcc rfl,
      hReplay := by
        rw [List.map_append, List.append_assoc]
        simpa using hsim.hReplay }⟩, hrun⟩

private theorem drawStep4_walkSim {L : Log} (hb : ¬ FullBad4 L) {π : ByteArray} {b : ℕ} {x : Pair}
    {chk : ℕ → Bool} {upd : List ℕ → ℕ → List ℕ}
    {ns : NS4} {remW : List ℕ} {trRem : List Val} {k : NS4 → OProg Bool}
    (hrun : (drawStep4 chk upd ns k).runLog L = some true) :
    ∃ a, L.find? (fun e => decide (e.1 = Lvm.digestBytes ns.st ++ ns.buf)) = some (Lvm.digestBytes ns.st ++ ns.buf, a) ∧
      32 + ns.buf.size ≤ queryCap ∧
      chk (Lvm.answerBits a) = true ∧
      let ns' := { ns with st := a, buf := ByteArray.empty, ps := upd ns.ps (Lvm.answerBits a), acc := .draw a :: ns.acc }
      (k ns').runLog L = some true ∧
      (WalkSim4W L π b x ns remW (Val.c (chalOf a) :: trRem) → WalkSim4W L π b x ns' remW trRem) := by
  unfold drawStep4 at hrun
  split at hrun
  · rename_i hcap
    simp only [OProg.runLog] at hrun
    cases hf : L.find? (fun e => decide (e.1 = Lvm.digestBytes ns.st ++ ns.buf)) with
    | none => simp [hf] at hrun
    | some e =>
      rw [hf] at hrun; simp only [Option.bind_some] at hrun
      split at hrun
      · rename_i hchk
        have hqeq : e.1 = Lvm.digestBytes ns.st ++ ns.buf := by simpa using List.find?_some hf
        rcases e with ⟨qe, a⟩; simp only at hqeq; subst hqeq
        refine ⟨a, rfl, hcap, hchk, hrun, fun hsim => ?_⟩
        obtain ⟨hsim⟩ := hsim
        obtain ⟨j', hj'lt, hj'get, _⟩ := find_index_of_find?_some hf
        obtain ⟨qi, hi⟩ := hsim.hj
        have hqsz : (Lvm.digestBytes ns.st ++ ns.buf).size ≤ queryCap := by
          rw [ByteArray.size_append, digestBytes_size]; exact hcap
        have hqlo : 32 ≤ (Lvm.digestBytes ns.st ++ ns.buf).size := by
          rw [ByteArray.size_append, digestBytes_size]; omega
        have hin : InWins4 ns.st (Lvm.digestBytes ns.st ++ ns.buf) := by
          have h0 := inWins4_fs_state hqlo hqsz
          rwa [win_digestBytes_append] at h0
        have hij : hsim.j < j' := idx_lt_of_inWins4 hb hi hj'get hin
        have hwdMatch : ∀ idx < hsim.rds.length,
            (rdWidths4 b).getD (nReads4 hsim.h_cur + idx) 16 = (hsim.rds.map Prod.fst).getD idx 0 := by
          intro idx hidx
          have hdrop := hsim.hWidths
          have h1 : (rdWidths4 b).getD (nReads4 hsim.h_cur + idx) 16 =
              ((rdWidths4 b).drop (nReads4 hsim.h_cur)).getD idx 16 := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
          rw [h1, hdrop, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hidx])]
          simp [List.getD_eq_getElem?_getD, hidx]
        obtain ⟨p1, h1, hr1, hh1, hrep1⟩ := reads4_of_list hsim.rds hsim.p_cur hsim.h_cur
          (Val.c (chalOf a) :: trRem) hsim.hRdsLen hwdMatch hsim.hReplay
        have hcm1 : commits h1 = commits hsim.h_cur := by
          have hgen : ∀ {p0 p' : VerifierProgram Bool} {h0 h' : List Ev} {bs : Bytes},
              Reads4 b p0 h0 bs p' h' → commits h' = commits h0 := by
            intro p0 p' h0 h' bs hr0
            induction hr0 with
            | nil => rfl
            | step _ _ ih => rw [ih, commits_append_read]
          exact hgen hr1
        have hnr1 : nReads4 h1 = nReads4 hsim.h_cur + hsim.rds.length := by
          have hgen : ∀ (rds : List (ℕ × Bytes)) (p p' : VerifierProgram Bool) (h h' : List Ev),
              (∀ pr ∈ rds, pr.2.length = pr.1) →
              (∀ idx < rds.length, (rdWidths4 b).getD (nReads4 h + idx) 16 = (rds.map Prod.fst).getD idx 0) →
              Reads4 b p h (rds.flatMap Prod.snd) p' h' → nReads4 h' = nReads4 h + rds.length := by
            intro rds
            induction rds with
            | nil =>
              intro p p' h h' _ _ hr0
              cases hr0 with
              | nil => simp
              | step hle _ => have := rdWidths4_pos b (nReads4 h); simp only [List.flatMap_nil, List.length_nil] at hle; omega
            | cons pr rest ih =>
              intro p p' h h' hl hw hr0
              rcases pr with ⟨w, bs⟩
              have hbs := hl (w, bs) List.mem_cons_self
              have hw0 : (rdWidths4 b).getD (nReads4 h) 16 = w := by simpa using hw 0 (by simp)
              simp only [List.flatMap_cons] at hr0
              generalize hbyt : bs ++ rest.flatMap Prod.snd = byt at hr0
              cases hr0 with
              | nil =>
                have := rdWidths4_pos b (nReads4 h)
                have hlen0 : (bs ++ rest.flatMap Prod.snd).length = 0 := by rw [hbyt]; rfl
                rw [List.length_append, hbs] at hlen0; omega
              | step hle hrTail =>
                subst hbyt
                have htake : (bs ++ rest.flatMap Prod.snd).take ((rdWidths4 b).getD (nReads4 h) 16) = bs := by
                  rw [hw0, List.take_left' hbs]
                have hdrop : (bs ++ rest.flatMap Prod.snd).drop ((rdWidths4 b).getD (nReads4 h) 16) = rest.flatMap Prod.snd := by
                  rw [hw0, List.drop_left' hbs]
                rw [htake, hdrop] at hrTail
                have ih' := ih _ p' _ h' (fun q hq => hl q (List.mem_cons_of_mem _ hq)) (fun idx hidx => by
                  have h1' := hw (idx + 1) (by simp; omega)
                  rw [nReads4_append, show nReads4 [Ev.read (eOfBytes bs)] = 1 from rfl,
                    show nReads4 h + 1 + idx = nReads4 h + (idx + 1) by omega]
                  simpa using h1') hrTail
                rw [ih', nReads4_append]; simp [nReads4]; omega
          exact hgen hsim.rds hsim.p_cur p1 hsim.h_cur h1 hsim.hRdsLen hwdMatch hr1
        cases p1 with
        | sample k' =>
          simp only [Lvm6.V.replayP] at hrep1
          have hnoQ : ∀ i ps k0, hsim.p_cur ≠ .query i ps k0 := by
            cases hre : hsim.rds with
            | nil =>
              have hrep0 := hsim.hReplay; rw [hre] at hrep0
              exact replayP_no_query_of_non_rows hrep0 (fun _ _ _ h => by cases h)
            | cons pr _ =>
              have hrep0 := hsim.hReplay; rw [hre] at hrep0
              exact replayP_no_query_of_non_rows hrep0 (fun _ _ _ h => by cases h)
          have hN' : IsNode4 L j' (.prog b x ⟨k' (chalOf a), h1 ++ [Ev.sample (chalOf a)],
              if ns.buf.size = 0 then hsim.s.hb else h1⟩) :=
            IsNode4.child hsim.hNode hij hi hj'get hqsz ⟨hsim.hOpens, hnoQ⟩ (by rwa [hsim.hRds])
          exact ⟨{
            j := j', s := ⟨k' (chalOf a), h1 ++ [Ev.sample (chalOf a)], if ns.buf.size = 0 then hsim.s.hb else h1⟩,
            h_cur := h1 ++ [Ev.sample (chalOf a)], p_cur := k' (chalOf a),
            rds := [], capBytes := hsim.capBytes,
            hNode := hN', hj := ⟨_, hj'get⟩, hOpens := Relation.ReflTransGen.refl,
            hRds := rfl, hRdsLen := fun _ hp => (by cases hp),
            hWidths := by
              rw [nReads4_append, show nReads4 [Ev.sample (chalOf a)] = 0 from rfl, add_zero, hnr1,
                ← List.drop_drop, hsim.hWidths, List.drop_left' (by simp)]; rfl
            hCapsLen := hsim.hCapsLen,
            hCommits := by rw [commits_append_sample, hcm1]; exact hsim.hCommits,
            hCapEq := fun idx hidx => by
              rw [commits_append_sample, hcm1]; exact hsim.hCapEq idx hidx,
            hEvAcc := by
              simp only [List.map_nil, List.append_nil, List.reverse_cons, hh1]
              exact forall₂_snoc4 hsim.hEvAcc rfl,
            hReplay := hrep1 }⟩
        | ret _ | fail | read _ | grind _ _ | commit _ _ _ | query _ _ _ =>
          simp [Lvm6.V.replayP] at hrep1
      · simp [OProg.runLog] at hrun
  · simp [OProg.runLog] at hrun

-- Clean direct 4-chunk cap unroll (`capStart` -> `capStep 2` -> `capStep 3` -> `capFin`):
private theorem absorbCap4_walkSim {L : Log} (hb : ¬ FullBad4 L) (π : ByteArray)
    {b : ℕ} {x : Pair} {s₀ : PS4} {h₀ : List Ev} {ht wd : ℕ} {kProg : VerifierProgram Bool}
    (hht : ht = 22 ∨ ht = 20)
    {j₀ : ℕ} {st₀ : Digest} {co : ℕ} {k : Digest → ℕ → OProg Bool}
    (hj₀ : ∃ q, L[j₀]? = some (q, st₀))
    (hN₀ : IsNode4 L j₀ (.prog b x s₀))
    (ho : OpensTo4 s₀ h₀ (.commit ht wd kProg))
    (hrun : (absorbCapChunks4 π 4 st₀ co k).runLog L = some true) :
    ∃ st' jFin, co + 2048 ≤ π.size ∧ (∃ q, L[jFin]? = some (q, st')) ∧
      (k st' (co + 2048)).runLog L = some true ∧
      let w := word4Of L (π.extract co (co + 2048)) ht (8 * wd)
      IsNode4 L jFin (.prog b x ⟨kProg, h₀ ++ [Ev.commit ht wd w], h₀ ++ [Ev.commit ht wd w]⟩) := by
  have hstep : ∀ {st : Digest} {off : ℕ} {r : ℕ} {k1 : Digest → ℕ → OProg Bool},
      (absorbCapChunks4 π (r + 1) st off k1).runLog L = some true →
      off + 512 ≤ π.size ∧ ∃ a j', j' < L.length ∧
        L[j']? = some (Lvm.digestBytes st ++ π.extract off (off + 512), a) ∧
        (absorbCapChunks4 π r a (off + 512) k1).runLog L = some true := by
    intro st off r k1 hr
    unfold absorbCapChunks4 at hr; dsimp only at hr
    split at hr
    · simp [OProg.runLog] at hr
    · rename_i hge
      have hle : off + 512 ≤ π.size := by unfold capChunkRoots4 at hge; omega
      simp only [OProg.runLog] at hr
      cases hf : L.find? (fun e => decide (e.1 = capChunkQuery4 st (π.extract off (off + 32 * capChunkRoots4)))) with
      | none => simp [hf] at hr
      | some e =>
        rw [hf] at hr; simp only [Option.bind_some] at hr
        obtain ⟨j', hj'lt, hj'get, hpred⟩ := find_index_of_find?_some hf
        have hqeq : e.1 = Lvm.digestBytes st ++ π.extract off (off + 512) :=
          of_decide_eq_true hpred
        rcases e with ⟨qe, a⟩; simp only at hqeq; subst hqeq
        exact ⟨hle, a, j', hj'lt, hj'get, hr⟩
  have hlt_step : ∀ {i j : ℕ} {qi ch : ByteArray} {ai a : Digest},
      L[i]? = some (qi, ai) → L[j]? = some (Lvm.digestBytes ai ++ ch, a) → ch.size = 512 → i < j := by
    intro i j qi ch ai a hi hj hch
    have hqsz : (Lvm.digestBytes ai ++ ch).size = 544 := by rw [ByteArray.size_append, digestBytes_size, hch]
    have hin : InWins4 ai (Lvm.digestBytes ai ++ ch) := by
      have h0 := inWins4_fs_state (by rw [hqsz]; decide) (by rw [hqsz]; decide)
      rwa [win_digestBytes_append] at h0
    exact idx_lt_of_inWins4 hb hi hj hin
  have hex_sz : ∀ {o : ℕ}, o + 512 ≤ π.size → (π.extract o (o + 512)).size = 512 := fun {o} h => by
    rw [ByteArray.size_extract]; omega
  have hex_cat : ∀ {a b c : ℕ}, a ≤ b → b ≤ c → c ≤ π.size →
      π.extract a b ++ π.extract b c = π.extract a c := fun {a b c} h1 h2 h3 => by
    rw [ByteArray.size] at h3
    apply ByteArray.ext; simp only [ByteArray.data_append, ByteArray.data_extract]
    apply Array.ext (by simp [Array.size_extract]; omega)
    intro i hi1 hi2
    simp only [Array.getElem_append, Array.size_extract, Array.getElem_extract]
    split_ifs with hlt
    · rfl
    · congr 1; omega
  obtain ⟨q0, hq0⟩ := hj₀
  obtain ⟨hle1, a1, j1, _, hj1, hr1⟩ := hstep hrun
  obtain ⟨hle2, a2, j2, _, hj2, hr2⟩ := hstep hr1
  obtain ⟨hle3, a3, j3, _, hj3, hr3⟩ := hstep hr2
  obtain ⟨hle4, a4, j4, hj4lt, hj4, hr4⟩ := hstep hr3
  have hco2048 : co + 2048 ≤ π.size := by omega
  have h01 : j₀ < j1 := hlt_step hq0 hj1 (hex_sz hle1)
  have h12 : j1 < j2 := hlt_step hj1 hj2 (hex_sz hle2)
  have h23 : j2 < j3 := hlt_step hj2 hj3 (hex_sz hle3)
  have h34 : j3 < j4 := hlt_step hj3 hj4 (hex_sz hle4)
  have hN1 := IsNode4.capStart hN₀ h01 hq0 hj1 (hex_sz hle1) ho
  have hN2 := IsNode4.capStep hN1 h12 (by decide) hj1 hj2 (hex_sz hle2)
  have hN3 := IsNode4.capStep hN2 h23 (by decide) hj2 hj3 (hex_sz hle3)
  have hN4 := IsNode4.capFin hN3 h34 hj3 hj4 (hex_sz hle4)
  have hcat12 : π.extract co (co + 512) ++ π.extract (co + 512) (co + 512 + 512) = π.extract co (co + 1024) :=
    hex_cat (by omega) (by omega) (by omega)
  have hcat123 : π.extract co (co + 1024) ++ π.extract (co + 512 + 512) (co + 512 + 512 + 512) = π.extract co (co + 1536) :=
    hex_cat (by omega) (by omega) (by omega)
  have hcat1234 : π.extract co (co + 1536) ++ π.extract (co + 512 + 512 + 512) (co + 512 + 512 + 512 + 512) =
      π.extract co (co + 2048) := hex_cat (by omega) (by omega) (by omega)
  have hfullCat : π.extract co (co + 512) ++ π.extract (co + 512) (co + 512 + 512) ++
      π.extract (co + 512 + 512) (co + 512 + 512 + 512) ++
      π.extract (co + 512 + 512 + 512) (co + 512 + 512 + 512 + 512) = π.extract co (co + 2048) := by
    rw [hcat12, hcat123, hcat1234]
  have hqb : ∀ b : ByteArray, Lvm.FS.qb b = Lvm.Replay.bl b := fun _ => rfl
  have hcapRoots : ∀ m < 64, ∃ i, ∃ _ : i < L.length, i ≤ j4 ∧
      InWins4 (win (π.extract co (co + 2048)) (32 * m)) L[i].1 := by
    obtain ⟨h3sz, h3in⟩ := isNode4_cap_inWins4 hN3
    rw [hcat12, hcat123] at h3in
    intro m hm
    by_cases hm48 : m < 48
    · obtain ⟨t, hti, htlt, htin⟩ := h3in m hm48
      have hwinEq : win (π.extract co (co + 2048)) (32 * m) = win (π.extract co (co + 1536)) (32 * m) := by
        rw [← hcat1234]; unfold win; simp only [hqb]
        rw [Lvm.Replay.bl_append, List.drop_append_of_le_length (by rw [bl_len, ByteArray.size_extract]; omega)]
        apply Vector.ext; intro k hk
        have hlenD : k < (List.drop (32 * m) (Lvm.Replay.bl (π.extract co (co + 1536)))).length := by
          rw [List.length_drop, bl_len, ByteArray.size_extract]; omega
        simp only [dg, Vector.getElem_ofFn, List.getD_eq_getElem?_getD, List.getElem?_append_left hlenD]
      exact ⟨t, htlt, by omega, by rwa [hwinEq]⟩
    · refine ⟨j4, hj4lt, le_rfl, ?_⟩
      have hq4 : L[j4].1 = Lvm.digestBytes a3 ++ π.extract (co + 1536) (co + 2048) := by
        rw [List.getElem?_eq_getElem hj4lt, Option.some.injEq] at hj4
        have h1 := congrArg Prod.fst hj4
        simpa only [show co + 512 + 512 + 512 = co + 1536 by omega,
                    show co + 512 + 512 + 512 + 512 = co + 2048 by omega] using h1
      rw [hq4]
      have hch4sz : (π.extract (co + 1536) (co + 2048)).size = 512 := by rw [ByteArray.size_extract]; omega
      have hq4sz : (Lvm.digestBytes a3 ++ π.extract (co + 1536) (co + 2048)).size = 544 := by
        rw [ByteArray.size_append, digestBytes_size, hch4sz]
      refine ⟨by rw [hq4sz]; decide, 32 * (m - 48 + 1), by rw [hq4sz]; exact refOffsets4Ary_covers_capChunk 544 (m - 48) (by unfold capChunkRoots4; omega),
        by rw [hq4sz]; omega, ?_⟩
      have hwinL : win (π.extract co (co + 2048)) (32 * m) =
          win (π.extract (co + 1536) (co + 2048)) (32 * (m - 48)) := by
        rw [← hcat1234]; unfold win; simp only [hqb]
        rw [Lvm.Replay.bl_append, List.drop_append,
          List.drop_of_length_le (l := Lvm.Replay.bl (π.extract co (co + 1536))) (by rw [bl_len, ByteArray.size_extract]; omega),
          List.nil_append, bl_len, ByteArray.size_extract]
        have he1 : min (co + 1536) π.size - co = 1536 := by omega
        rw [he1, show 32 * m - 1536 = 32 * (m - 48) by omega]
      rw [hwinL]; unfold win; simp only [hqb]
      have hdl : (Lvm.Replay.bl (Lvm.digestBytes a3)).length = 32 := by rw [bl_len, digestBytes_size]
      rw [Lvm.Replay.bl_append, List.drop_append,
        List.drop_of_length_le (l := Lvm.Replay.bl (Lvm.digestBytes a3)) (by rw [hdl]; omega),
        List.nil_append, hdl, show 32 * (m - 48 + 1) - 32 = 32 * (m - 48) by omega]
  have hhtEq : 2 ^ ht = 64 * 4 ^ ((ht - capLog4) / 2) := by rcases hht with rfl | rfl <;> decide
  have hwEq := word4Of_take hb hj4lt hhtEq hcapRoots (lb := 8 * wd)
  rw [hfullCat, ← hwEq] at hN4
  refine ⟨a4, j4, hco2048, ⟨_, hj4⟩, ?_, hN4⟩
  simpa only [absorbCapChunks4, show co + 512 + 512 + 512 + 512 = co + 2048 by omega] using hr4

private theorem openN4W_walkSim_binds {L : Log} (hb : ¬ FullBad4 L) (π : ByteArray)
    (co ht lb : ℕ) (hco : co + 2048 ≤ π.size) (hht : ht = 22 ∨ ht = 20) (hlb : 0 < lb) :
    ∀ (ps : List ℕ) (off : ℕ) (k : ℕ → List ℕ → OProg Bool),
      (openN4W π co ht capLog4 lb ps off k).runLog L = some true →
      ∃ off' os, (k off' os).runLog L = some true ∧
        os.map (fun o => padRowOf kOfBytes (lb / 8) (lb / 8) (((Lvm.Replay.bl π).drop o).take lb)) =
          ps.map (fun p => word4Of L (π.extract co (co + 2048)) ht lb (p % 2 ^ ht))
  | [], off, k, hrun => ⟨off, [], hrun, rfl⟩
  | p :: ps, off, k, hrun => by
    unfold openN4W at hrun
    split at hrun
    · simp [OProg.runLog] at hrun
    · rename_i hsz
      have hle : off + lb ≤ π.size := by omega
      simp only [OProg.runLog] at hrun
      cases hf : L.find? (fun e => decide (e.1 = π.extract off (off + lb))) with
      | none => simp [hf] at hrun
      | some e =>
        rw [hf] at hrun
        have hfind := findA4_of_find_query hb hf
        obtain ⟨top, off', hwalk, hk1⟩ := climbN4W_runLog_bindsS hb π ((ht - capLog4) / 2) e.2 (p % 2 ^ ht) (off + lb) _ hrun
        split at hk1
        · rename_i hcap
          obtain ⟨off'', os, hk2, hmap⟩ := openN4W_walkSim_binds hb π co ht lb hco hht hlb ps off' _ hk1
          refine ⟨off'', off :: os, hk2, ?_⟩
          simp only [List.map_cons, List.cons.injEq]
          refine ⟨?_, hmap⟩
          simp only [capHit4, Bool.and_eq_true, decide_eq_true_eq] at hcap
          obtain ⟨hidxLt, hdig⟩ := hcap
          have hpow : 2 ^ (ht - capLog4) = 4 ^ ((ht - capLog4) / 2) := by rcases hht with rfl | rfl <;> decide
          have hwinCap : win (π.extract co (co + 2048)) (32 * (p % 2 ^ ht / 4 ^ ((ht - capLog4) / 2))) = top := by
            rw [← hpow, win_extract_2048 π co _ hco (by simpa [capLog4] using hidxLt), hdig]
          have hmodEq : (p % 2 ^ ht) % 2 ^ ht = p % 2 ^ ht := Nat.mod_mod _ _
          have hleafSz : (π.extract off (off + lb)).size = lb := by rw [ByteArray.size_extract]; omega
          unfold word4Of
          simp only [hmodEq, hwinCap, hwalk, hfind, hleafSz, ↓reduceIte, bl_extract_eq π off lb hle]
        · simp [OProg.runLog] at hk1

private theorem absorbCapChunks4_det {L : Log} (π : ByteArray) :
    ∀ (r : ℕ) (st : Digest) (off : ℕ) (k : Digest → ℕ → OProg Bool),
      (absorbCapChunks4 π r st off k).runLog L = some true →
      ∃ st', (k st' (off + 512 * r)).runLog L = some true ∧
        ∀ k' : Digest → ℕ → OProg Bool, (absorbCapChunks4 π r st off k').runLog L = (k' st' (off + 512 * r)).runLog L
  | 0, st, off, k, hr => ⟨st, by simpa [absorbCapChunks4] using hr, fun _ => by simp [absorbCapChunks4]⟩
  | r + 1, st, off, k, hr => by
    unfold absorbCapChunks4 at hr; dsimp only at hr
    split at hr
    · simp [OProg.runLog] at hr
    · rename_i hge
      simp only [OProg.runLog] at hr
      cases hf : L.find? (fun e => decide (e.1 = capChunkQuery4 st (π.extract off (off + 32 * capChunkRoots4)))) with
      | none => simp [hf] at hr
      | some e =>
        rw [hf] at hr
        obtain ⟨st', hk', hall⟩ := absorbCapChunks4_det π r e.2 (off + 32 * capChunkRoots4) k hr
        have hoff : off + 32 * capChunkRoots4 + 512 * r = off + 512 * (r + 1) := by unfold capChunkRoots4; omega
        rw [hoff] at hk' hall
        refine ⟨st', hk', fun k' => ?_⟩
        unfold absorbCapChunks4; dsimp only
        rw [ite_eq_right hge]; simp only [OProg.runLog, hf, Option.bind_some]
        exact hall k'

private theorem openN4W_det {L : Log} (π : ByteArray) (co ht lv lb : ℕ) :
    ∀ (ps : List ℕ) (off : ℕ) (k : ℕ → List ℕ → OProg Bool),
      (openN4W π co ht lv lb ps off k).runLog L = some true →
      ∃ off' os, (k off' os).runLog L = some true ∧
        ∀ k' : ℕ → List ℕ → OProg Bool, (openN4W π co ht lv lb ps off k').runLog L = (k' off' os).runLog L := by
  have hclimb : ∀ (rem : ℕ) (d : Digest) (q off : ℕ) (k : Digest → ℕ → OProg Bool),
      (climbN4W π rem d q off k).runLog L = some true →
      ∃ top off', (k top off').runLog L = some true ∧
        ∀ k' : Digest → ℕ → OProg Bool, (climbN4W π rem d q off k').runLog L = (k' top off').runLog L := by
    intro rem
    induction rem with
    | zero => intro d _ off k hr; exact ⟨d, off, hr, fun _ => rfl⟩
    | succ rem ih =>
      intro d q off k hr
      unfold climbN4W at hr
      split at hr
      · simp [OProg.runLog] at hr
      · rename_i hge
        simp only [OProg.runLog] at hr
        cases hf : L.find? (fun e => decide (e.1 = nodeQuery4W (q % 4) d (Lvm.digestAt π off) (Lvm.digestAt π (off + 32)) (Lvm.digestAt π (off + 64)))) with
        | none => rw [hf] at hr; simp at hr
        | some e =>
          rw [hf] at hr
          obtain ⟨top, off', hk', hall⟩ := ih e.2 (q / 4) (off + 96) k hr
          refine ⟨top, off', hk', fun k' => ?_⟩
          unfold climbN4W; rw [ite_eq_right hge]; simp only [OProg.runLog, hf, Option.bind_some]
          exact hall k'
  intro ps
  induction ps with
  | nil => intro off k hr; exact ⟨off, [], hr, fun _ => rfl⟩
  | cons p ps ih =>
    intro off k hr
    unfold openN4W at hr
    split at hr
    · simp [OProg.runLog] at hr
    · rename_i hge
      simp only [OProg.runLog] at hr
      cases hf : L.find? (fun e => decide (e.1 = π.extract off (off + lb))) with
      | none => rw [hf] at hr; simp at hr
      | some e =>
        rw [hf] at hr
        obtain ⟨top, off1, hk1, hall1⟩ := hclimb ((ht - lv) / 2) e.2 (p % 2 ^ ht) (off + lb) _ hr
        split at hk1
        · rename_i hcap
          obtain ⟨off', os, hk2, hall2⟩ := ih off1 (fun o os => k o (off :: os)) hk1
          refine ⟨off', off :: os, hk2, fun k' => ?_⟩
          unfold openN4W; rw [ite_eq_right hge]; simp only [OProg.runLog, hf, Option.bind_some]
          rw [hall1]; simp only [hcap, ↓reduceIte]
          exact hall2 (fun o os => k' o (off :: os))
        · simp [OProg.runLog] at hk1


private theorem rds_nil_of_buf_zero {L : Log} {π : ByteArray} {b : ℕ} {x : Pair} {ns : NS4}
    {remW : List ℕ} {trRem : List Val} (hs : WalkSim4WData L π b x ns remW trRem) (hbuf0 : ns.buf.size = 0) :
    hs.rds = [] := by
  have hbl0 : Lvm.Replay.bl ns.buf = [] := by
    cases hbl : Lvm.Replay.bl ns.buf with
    | nil => rfl
    | cons _ _ => have := bl_len ns.buf; rw [hbl] at this; simp at this; omega
  have hrds := hs.hRds
  rw [hbl0] at hrds
  cases hr : hs.rds with
  | nil => rfl
  | cons pr tl =>
    rw [hr] at hrds
    simp only [List.flatMap_cons, List.nil_eq, List.append_eq_nil_iff] at hrds
    have h1 := hs.hRdsLen pr (by rw [hr]; exact List.mem_cons_self ..)
    rw [hrds.1] at h1
    simp only [List.length_nil] at h1
    have hw0 : (rdWidths4 b).getD (nReads4 hs.h_cur) 16 = pr.1 := by
      have hdrop := hs.hWidths; rw [hr] at hdrop
      have h2 := congrArg (fun ll => ll.getD 0 16) hdrop
      simpa [List.getD_eq_getElem?_getD, List.getElem?_drop] using h2
    have hpos := rdWidths4_pos b (nReads4 hs.h_cur)
    omega

private theorem stepItem4_walkSim {L : Log} (hb : ¬ FullBad4 L) (π : ByteArray) (levs : List Lev4)
    (hlevs : ∀ l ∈ levs, l.lv = capLog4 ∧ (l.ht = 22 ∨ l.ht = 20) ∧ 0 < l.leafB ∧ 8 * (l.leafB / 8) = l.leafB)
    {b : ℕ} {x : Pair} (it : Item4) (ns : NS4) (remW : List ℕ) (k : NS4 → OProg Bool)
    (hopenBuf : ∀ i, it = .open4 i → ns.buf.size = 0)
    (hrun : (stepItem4 π levs it ns k).runLog L = some true) :
    ∃ ns' trMid, (k ns').runLog L = some true ∧
      valsOfNV4 π ns'.acc = valsOfNV4 π ns.acc ++ trMid ∧
      ((match it with | .E _ | .K _ | .D 0 => False | _ => True) → ns'.buf.size = 0) ∧
      (it = .D 0 → ns'.buf = ns.buf) ∧
      ∀ trRest, WalkSim4W L π b x ns (rdWidths4Item it ++ remW) (trMid ++ trRest) →
        WalkSim4W L π b x ns' remW trRest := by
  have hrepRd : ∀ (w : ℕ), 0 < w → ∀ (m : ℕ) (ns0 : NS4) (k0 : NS4 → OProg Bool),
      (repStep4 (rdStep4 π w) m ns0 k0).runLog L = some true →
      ∃ ns' trM, (k0 ns').runLog L = some true ∧
        valsOfNV4 π ns'.acc = valsOfNV4 π ns0.acc ++ trM ∧
        ∀ rw trR, WalkSim4W L π b x ns0 (List.replicate m w ++ rw) (trM ++ trR) →
          WalkSim4W L π b x ns' rw trR := by
    intro w hw m
    induction m with
    | zero => intro ns0 k0 hr; exact ⟨ns0, [], hr, by simp, fun _ _ hs => hs⟩
    | succ m ih =>
      intro ns0 k0 hr
      unfold repStep4 at hr; unfold rdStep4 at hr
      split at hr
      · simp [OProg.runLog] at hr
      · rename_i hge
        set ns1 := { ns0 with off := ns0.off + w, buf := ns0.buf ++ π.extract ns0.off (ns0.off + w),
                              acc := .rd ns0.off w :: ns0.acc }
        obtain ⟨ns', trM, hk', hvals', hsim'⟩ := ih ns1 k0 hr
        refine ⟨ns', Val.e (eOfBytes (((Lvm.Replay.bl π).drop ns0.off).take w)) :: trM, hk', ?_, fun rw trR hs => ?_⟩
        · rw [hvals', valsOfNV4_cons, List.append_assoc]; rfl
        · have hs1 := (rdStep4_walkSim hw (k := fun _ => .ret true) hs (by unfold rdStep4; simp [hge, OProg.runLog])).1
          exact hsim' rw trR hs1
  have hrepDraw : ∀ (m : ℕ) (ns0 : NS4) (k0 : NS4 → OProg Bool),
      (m = 0 → ns0.buf.size = 0) →
      (repStep4 (drawStep4 tt keepPs) m ns0 k0).runLog L = some true →
      ∃ ns' trM, (k0 ns').runLog L = some true ∧
        valsOfNV4 π ns'.acc = valsOfNV4 π ns0.acc ++ trM ∧
        ns'.buf.size = 0 ∧
        ∀ rw trR, WalkSim4W L π b x ns0 rw (trM ++ trR) →
          WalkSim4W L π b x ns' rw trR := by
    intro m
    induction m with
    | zero => intro ns0 k0 hb0 hr; exact ⟨ns0, [], hr, by simp, hb0 rfl, fun _ _ hs => hs⟩
    | succ m ih =>
      intro ns0 k0 _ hr
      unfold repStep4 at hr
      obtain ⟨a, hf, hcap, hchk, hr1, _⟩ := drawStep4_walkSim hb hr (π := π) (b := b) (x := x) (remW := []) (trRem := [])
      set ns1 := { ns0 with st := a, buf := ByteArray.empty, ps := keepPs ns0.ps (Lvm.answerBits a), acc := .draw a :: ns0.acc }
      obtain ⟨ns', trM, hk', hvals', hbf', hsim'⟩ := ih ns1 k0 (fun _ => rfl) hr1
      refine ⟨ns', Val.c (chalOf a) :: trM, hk', ?_, hbf', fun rw trR hs => ?_⟩
      · rw [hvals', valsOfNV4_cons, List.append_assoc]; rfl
      · obtain ⟨a', hf', _, _, _, hstep⟩ := drawStep4_walkSim hb (chk := tt) (upd := keepPs) (k := fun _ => .ret true)
          (by unfold drawStep4; rw [ite_eq_left hcap]; simp [OProg.runLog, hf, hchk]) (b := b) (x := x)
          (remW := rw) (trRem := trM ++ trR)
        rw [hf, Option.some.injEq, Prod.mk.injEq] at hf'
        have haEq : a' = a := hf'.2.symm; subst haEq
        exact hsim' rw trR (hstep hs)
  cases it with
  | E m =>
    obtain ⟨ns', trM, hk', hvals', hsim'⟩ := hrepRd 16 (by decide) m ns k hrun
    exact ⟨ns', trM, hk', hvals', fun h => False.elim h, fun h => (by cases h), fun trR hs => hsim' remW trR hs⟩
  | K m =>
    obtain ⟨ns', trM, hk', hvals', hsim'⟩ := hrepRd 8 (by decide) m ns k hrun
    exact ⟨ns', trM, hk', hvals', fun h => False.elim h, fun h => (by cases h), fun trR hs => hsim' remW trR hs⟩
  | D m =>
    cases m with
    | zero =>
      exact ⟨ns, [], hrun, by simp, fun h => False.elim h, fun _ => rfl, fun _ hs => hs⟩
    | succ m' =>
      obtain ⟨ns', trM, hk', hvals', hbf', hsim'⟩ := hrepDraw (m' + 1) ns k (fun h => by omega) hrun
      exact ⟨ns', trM, hk', hvals', fun _ => hbf', fun h => (by cases h), fun trR hs => hsim' remW trR hs⟩
  | B =>
    obtain ⟨a, hf, hcap, hchk, hk', _⟩ := drawStep4_walkSim hb hrun (π := π) (b := b) (x := x) (remW := []) (trRem := [])
    set ns' := { ns with st := a, buf := ByteArray.empty, ps := keepPs ns.ps (Lvm.answerBits a), acc := .draw a :: ns.acc }
    refine ⟨ns', [Val.c (chalOf a)], hk', by rw [valsOfNV4_cons]; rfl, fun _ => rfl, fun h => (by cases h), fun trR hs => ?_⟩
    obtain ⟨a', hf', _, _, _, hstep⟩ := drawStep4_walkSim hb (chk := tt) (upd := keepPs) (k := fun _ => .ret true)
      (by unfold drawStep4; rw [ite_eq_left hcap]; simp [OProg.runLog, hf, hchk]) (b := b) (x := x)
      (remW := remW) (trRem := trR)
    rw [hf, Option.some.injEq, Prod.mk.injEq] at hf'
    have haEq : a' = a := hf'.2.symm; subst haEq
    exact hstep hs
  | G g =>
    unfold stepItem4 at hrun; dsimp only at hrun; unfold rdStep4 at hrun
    split at hrun
    · simp [OProg.runLog] at hrun
    · rename_i hge
      set ns1 := { ns with off := ns.off + 8, buf := ns.buf ++ π.extract ns.off (ns.off + 8), acc := .rd ns.off 8 :: ns.acc }
      obtain ⟨a, hf, hcap, hchk, hk', _⟩ := drawStep4_walkSim hb hrun (π := π) (b := b) (x := x) (remW := []) (trRem := [])
      set ns' := { ns1 with st := a, buf := ByteArray.empty, ps := keepPs ns1.ps (Lvm.answerBits a), acc := .draw a :: ns1.acc }
      refine ⟨ns', [Val.e (eOfBytes (((Lvm.Replay.bl π).drop ns.off).take 8)), Val.c (chalOf a)], hk',
        by rw [valsOfNV4_cons, valsOfNV4_cons, List.append_assoc]; rfl, fun _ => rfl, fun h => (by cases h), fun trR hs => ?_⟩
      have hs1 := (rdStep4_walkSim (by decide) (k := fun _ => .ret true) hs (by unfold rdStep4; simp [hge, OProg.runLog])).1
      obtain ⟨a', hf', _, _, _, hstep⟩ := drawStep4_walkSim hb (chk := Lvm6.V.pw g) (upd := keepPs) (k := fun _ => .ret true)
        (by unfold drawStep4; rw [ite_eq_left hcap]; simp [OProg.runLog, hf, hchk]) (b := b) (x := x)
        (remW := remW) (trRem := trR)
      rw [hf, Option.some.injEq, Prod.mk.injEq] at hf'
      have haEq : a' = a := hf'.2.symm; subst haEq
      exact hstep hs1
  | pos i g =>
    unfold stepItem4 at hrun; dsimp only at hrun; unfold rdStep4 at hrun
    split at hrun
    · simp [OProg.runLog] at hrun
    · rename_i hge
      set l := levs.getD i default
      set cs := cnts4 l
      set ns0p : NS4 := { ns with ps := [] }
      set ns1 : NS4 := { ns0p with off := ns.off + 8, buf := ns.buf ++ π.extract ns.off (ns.off + 8), acc := .rd ns.off 8 :: ns.acc }
      obtain ⟨a0, hf0, hcap0, hchk0, hrRest, _⟩ := drawStep4_walkSim hb hrun (π := π) (b := b) (x := x) (remW := []) (trRem := [])
      set ns2 : NS4 := { ns1 with st := a0, buf := ByteArray.empty, ps := addPs l.ht (cs.headD 0) [] (Lvm.answerBits a0), acc := .draw a0 :: ns1.acc }
      have hposRest : ∀ (cs' : List ℕ) (nsC : NS4), nsC.buf.size = 0 → (posRest4 π l.ht cs' nsC k).runLog L = some true →
          ∃ ns' trM, (k ns').runLog L = some true ∧
            valsOfNV4 π ns'.acc = valsOfNV4 π nsC.acc ++ trM ∧
            ns'.buf.size = 0 ∧
            ∀ rw trR, WalkSim4W L π b x nsC rw (trM ++ trR) → WalkSim4W L π b x ns' rw trR := by
        intro cs'
        induction cs' with
        | nil => intro nsC hb0 hr; exact ⟨nsC, [], hr, by simp, hb0, fun _ _ hs => hs⟩
        | cons c ctl ih =>
          intro nsC _ hr
          unfold posRest4 at hr
          split at hr
          · rename_i hcapC
            simp only [OProg.runLog] at hr
            cases hfC : L.find? (fun e => decide (e.1 = Lvm.digestBytes nsC.st ++ nsC.buf)) with
            | none => simp [hfC] at hr
            | some eC =>
              rw [hfC] at hr; simp only [Option.bind_some] at hr
              have hqeq : eC.1 = Lvm.digestBytes nsC.st ++ nsC.buf := by simpa using List.find?_some hfC
              rcases eC with ⟨qe, aC⟩; simp only at hqeq; subst hqeq
              set nsN := { nsC with st := aC, buf := ByteArray.empty, ps := addPs l.ht c nsC.ps (Lvm.answerBits aC), acc := .draw aC :: nsC.acc }
              obtain ⟨ns', trM, hk', hvals', hbf', hsim'⟩ := ih nsN rfl hr
              refine ⟨ns', Val.c (chalOf aC) :: trM, hk', by rw [hvals', valsOfNV4_cons, List.append_assoc]; rfl, hbf', fun rw trR hs => ?_⟩
              obtain ⟨a', hf', _, _, _, hstep⟩ := drawStep4_walkSim hb (chk := tt) (upd := addPs l.ht c) (k := fun _ => .ret true)
                (by unfold drawStep4; rw [ite_eq_left hcapC]; simp [OProg.runLog, hfC, tt]) (b := b) (x := x)
                (remW := rw) (trRem := trM ++ trR)
              rw [hfC, Option.some.injEq, Prod.mk.injEq] at hf'
              have haEq : a' = aC := hf'.2.symm; subst haEq
              obtain ⟨hd⟩ := hstep hs
              exact hsim' rw trR ⟨{ hd with }⟩
          · simp [OProg.runLog] at hr
      obtain ⟨ns', trM, hk', hvals', hbf', hsim'⟩ := hposRest cs.tail ns2 rfl hrRest
      refine ⟨ns', Val.e (eOfBytes (((Lvm.Replay.bl π).drop ns.off).take 8)) :: Val.c (chalOf a0) :: trM, hk',
        by rw [hvals', valsOfNV4_cons, valsOfNV4_cons]; simp only [List.append_assoc]; rfl, fun _ => hbf', fun h => (by cases h), fun trR hs => ?_⟩
      obtain ⟨hsd⟩ := hs
      have hs0p : WalkSim4W L π b x ns0p (8 :: remW)
          (Val.e (eOfBytes (((Lvm.Replay.bl π).drop ns.off).take 8)) :: Val.c (chalOf a0) :: (trM ++ trR)) := ⟨{ hsd with }⟩
      have hs1 := (rdStep4_walkSim (by decide) (k := fun _ => .ret true) hs0p (by unfold rdStep4; simp [hge, OProg.runLog])).1
      obtain ⟨a', hf', _, _, _, hstep⟩ := drawStep4_walkSim hb (chk := Lvm6.V.pw g) (upd := addPs l.ht (cs.headD 0)) (k := fun _ => .ret true)
        (by unfold drawStep4; rw [ite_eq_left hcap0]; simp [OProg.runLog, hf0, hchk0]) (b := b) (x := x)
        (remW := remW) (trRem := trM ++ trR)
      rw [hf0, Option.some.injEq, Prod.mk.injEq] at hf'
      have haEq : a' = a0 := hf'.2.symm; subst haEq
      obtain ⟨hd⟩ := hstep hs1
      exact hsim' remW trR ⟨{ hd with }⟩
  | cap4 i =>
    unfold stepItem4 at hrun; dsimp only at hrun
    set l := levs.getD i default
    split at hrun
    · simp [OProg.runLog] at hrun
    · rename_i hok
      push Not at hok
      obtain ⟨hbuf0, hlv⟩ := hok
      have hlMem : l ∈ levs := by
        cases lt_or_ge i levs.length with
        | inl hi => simp only [l, List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
        | inr hi =>
          have hdef : l = default := by simp [l, List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]
          rw [hdef] at hlv; exact absurd hlv (by decide)
      obtain ⟨_, hht, _, hlb8⟩ := hlevs l hlMem
      obtain ⟨st', hk', hall⟩ := absorbCapChunks4_det π capChunkCount4 ns.st ns.off _ hrun
      set ns' := { ns with off := ns.off + 2048, st := st', buf := ByteArray.empty,
                           caps := ns.caps ++ [(ns.off, l.ht, l.lv, l.leafB)],
                           acc := .cap4 i ns.off l.ht l.leafB :: ns.acc }
      refine ⟨ns', [Val.cap l.ht (l.leafB / 8)], hk', by rw [valsOfNV4_cons]; rfl, fun _ => rfl, fun h => (by cases h), fun trR hs => ?_⟩
      obtain ⟨hs⟩ := hs
      have hrds0 : hs.rds = [] := rds_nil_of_buf_zero hs hbuf0
      have hrep0 := hs.hReplay
      rw [hrds0] at hrep0; simp only [List.map_nil, List.nil_append, List.cons_append] at hrep0
      cases hp : hs.p_cur with
      | commit ht' wd' kProg =>
        rw [hp] at hrep0; simp only [Lvm6.V.replayP] at hrep0
        split_ifs at hrep0 with hc
        · obtain ⟨rfl, rfl⟩ := hc
          have ho : OpensTo4 hs.s hs.h_cur (.commit l.ht (l.leafB / 8) kProg) :=
            ⟨hp ▸ hs.hOpens, fun _ _ _ h => by cases h⟩
          have hr2 : (absorbCapChunks4 π capChunkCount4 ns.st ns.off (fun a _ => .ret (decide (a = st')))).runLog L = some true := by
            rw [hall]; simp [OProg.runLog]
          obtain ⟨st2, jF, hco2, hjF, hk2, hNF⟩ := absorbCap4_walkSim hb π hht hs.hj hs.hNode ho hr2
          simp only [OProg.runLog, Option.some.injEq, decide_eq_true_eq] at hk2
          subst hk2
          rw [hlb8] at hNF
          exact ⟨{
            j := jF,
            s := ⟨kProg, hs.h_cur ++ [Ev.commit l.ht (l.leafB / 8) (word4Of L (π.extract ns.off (ns.off + 2048)) l.ht l.leafB)],
                         hs.h_cur ++ [Ev.commit l.ht (l.leafB / 8) (word4Of L (π.extract ns.off (ns.off + 2048)) l.ht l.leafB)]⟩,
            h_cur := hs.h_cur ++ [Ev.commit l.ht (l.leafB / 8) (word4Of L (π.extract ns.off (ns.off + 2048)) l.ht l.leafB)],
            p_cur := kProg, rds := [], capBytes := hs.capBytes ++ [(l.ht, π.extract ns.off (ns.off + 2048))],
            hNode := hNF, hj := hjF, hOpens := Relation.ReflTransGen.refl,
            hRds := rfl, hRdsLen := fun _ hp => (by cases hp),
            hWidths := by
              rw [nReads4_append, show nReads4 [Ev.commit l.ht (l.leafB / 8) _] = 0 from rfl, add_zero]
              simpa [hrds0, rdWidths4Item] using hs.hWidths,
            hCapsLen := by simp [ns', hs.hCapsLen],
            hCommits := by rw [commits_append_commit]; simp [ns', hs.hCommits],
            hCapEq := fun idx hidx => by
              simp only [ns', List.length_append, List.length_singleton] at hidx
              by_cases hlt : idx < ns.caps.length
              · obtain ⟨co, ht0, lv0, lb0, cb0, h1, h2, h3, h4, h5, h6, h7⟩ := hs.hCapEq idx hlt
                refine ⟨co, ht0, lv0, lb0, cb0, by rw [List.getElem?_append_left hlt]; exact h1,
                  by rw [List.getElem?_append_left (hs.hCapsLen ▸ hlt)]; exact h2, h3, h4, h5, h6,
                  by rw [commits_append_commit, List.getElem?_append_left (hs.hCommits.symm ▸ hlt)]; exact h7⟩
              · have heq : idx = ns.caps.length := by omega
                subst heq
                refine ⟨ns.off, l.ht, l.lv, l.leafB, π.extract ns.off (ns.off + 2048),
                  by simp [ns'], by rw [hs.hCapsLen]; simp, hco2, rfl, hlv, hht,
                  by rw [commits_append_commit, ← hs.hCommits]; simp⟩,
            hEvAcc := by
              have hE0 := hs.hEvAcc
              rw [hrds0] at hE0; simp only [List.map_nil, List.append_nil] at hE0
              simp only [ns', List.map_nil, List.append_nil, List.reverse_cons]
              exact forall₂_snoc4 hE0 ⟨rfl, rfl⟩,
            hReplay := hrep0 }⟩
      | ret _ | fail | read _ | sample _ | grind _ _ | query _ _ _ =>
        rw [hp] at hrep0; simp [Lvm6.V.replayP] at hrep0
  | open4 i =>
    unfold stepItem4 at hrun; dsimp only at hrun
    set l := levs.getD i default
    cases hc : ns.caps[i]? with
    | none => rw [hc] at hrun; simp [OProg.runLog] at hrun
    | some cap =>
      rw [hc] at hrun
      rcases cap with ⟨co, ht, lv, lb⟩
      dsimp only at hrun
      split at hrun
      · rename_i hok
        obtain ⟨_, rfl, rfl, rfl⟩ := hok
        obtain ⟨off', os, hk', hall⟩ := openN4W_det π co l.ht l.lv l.leafB ns.ps ns.off _ hrun
        set ns' := { ns with off := off', acc := .rows4 i ns.ps l.leafB os :: ns.acc }
        have hbuf0 : ns.buf.size = 0 := hopenBuf i rfl
        refine ⟨ns', [NV4.val π (.rows4 i ns.ps l.leafB os)], hk', by rw [valsOfNV4_cons], fun _ => hbuf0, fun h => (by cases h), fun trR hs => ?_⟩
        obtain ⟨hs⟩ := hs
        have hilt : i < ns.caps.length := by
          cases lt_or_ge i ns.caps.length with | inl h => exact h | inr h => simp [List.getElem?_eq_none h] at hc
        obtain ⟨co0, ht0, lv0, lb0, cb0, h1, h2, hco2048, hcbEq, hlv0, hht0, hcm0⟩ := hs.hCapEq i hilt
        rw [hc, Option.some.injEq] at h1
        obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj h1
        have hlMem : l ∈ levs := by
          cases lt_or_ge i levs.length with
          | inl hi => simp only [l, List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
          | inr hi =>
            have hdef : l = default := by simp [l, List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]
            rw [hdef] at hlv0; exact absurd hlv0 (by decide)
        obtain ⟨_, _, hlbPos, _⟩ := hlevs l hlMem
        have hr2 : (openN4W π co l.ht capLog4 l.leafB ns.ps ns.off
            (fun o' os' => .ret (decide (o' = off' ∧ os' = os)))).runLog L = some true := by
          rw [← hlv0, hall]; simp [OProg.runLog]
        obtain ⟨off2, os2, hk2, hrowsEq⟩ := openN4W_walkSim_binds hb π co l.ht l.leafB hco2048 hht0 hlbPos ns.ps ns.off _ hr2
        simp only [OProg.runLog, Option.some.injEq, decide_eq_true_eq] at hk2
        rw [hk2.2] at hrowsEq
        have hrds0 : hs.rds = [] := rds_nil_of_buf_zero hs hbuf0
        have hrep0 := hs.hReplay
        rw [hrds0] at hrep0; simp only [List.map_nil, List.nil_append, List.cons_append] at hrep0
        cases hp : hs.p_cur with
        | query qi qps qk =>
          rw [hp] at hrep0; simp only [Lvm6.V.replayP, NV4.val] at hrep0
          split_ifs at hrep0 with hqeq
          obtain ⟨hqi, hqps⟩ := hqeq
          have hans : answer hs.h_cur qi qps = some (os.map fun o =>
              padRowOf kOfBytes (l.leafB / 8) (l.leafB / 8) (((Lvm.Replay.bl π).drop o).take l.leafB)) := by
            rw [hqi, hqps]; unfold answer; rw [hcm0, hcbEq, hrowsEq]; rfl
          have ho' : Opens4 (hs.s.p, hs.s.h) (qk _, hs.h_cur ++ [Ev.query _]) :=
            hs.hOpens.tail (hp ▸ OpenStep4.mk hans)
          exact ⟨{
            j := hs.j, s := hs.s,
            h_cur := hs.h_cur ++ [Ev.query (os.map fun o =>
              padRowOf kOfBytes (l.leafB / 8) (l.leafB / 8) (((Lvm.Replay.bl π).drop o).take l.leafB))],
            p_cur := qk (os.map fun o =>
              padRowOf kOfBytes (l.leafB / 8) (l.leafB / 8) (((Lvm.Replay.bl π).drop o).take l.leafB)),
            rds := [], capBytes := hs.capBytes,
            hNode := hs.hNode, hj := hs.hj, hOpens := ho',
            hRds := by simpa [ns', hrds0] using hs.hRds, hRdsLen := fun _ hp => (by cases hp),
            hWidths := by
              rw [nReads4_append, show nReads4 [Ev.query _] = 0 from rfl, add_zero]
              simpa [hrds0, rdWidths4Item] using hs.hWidths,
            hCapsLen := hs.hCapsLen,
            hCommits := by rw [commits_append_query]; exact hs.hCommits,
            hCapEq := fun idx hidx => by rw [commits_append_query]; exact hs.hCapEq idx hidx,
            hEvAcc := by
              have hE0 := hs.hEvAcc
              rw [hrds0] at hE0; simp only [List.map_nil, List.append_nil] at hE0
              simp only [ns', List.map_nil, List.append_nil, List.reverse_cons]
              exact forall₂_snoc4 hE0 rfl,
            hReplay := hrep0 }⟩
        | ret _ | fail | read _ | sample _ | grind _ _ | commit _ _ _ =>
          rw [hp] at hrep0; simp [Lvm6.V.replayP, NV4.val] at hrep0
      · simp [OProg.runLog] at hrun

private theorem walk4_walkSim {L : Log} (hb : ¬ FullBad4 L) (π : ByteArray) (levs : List Lev4)
    (hlevs : ∀ l ∈ levs, l.lv = capLog4 ∧ (l.ht = 22 ∨ l.ht = 20) ∧ 0 < l.leafB ∧ 8 * (l.leafB / 8) = l.leafB)
    {b : ℕ} {x : Pair} :
    ∀ (sched : List Item4) (bufEmpty : Bool) (ns : NS4) (k : NS4 → OProg Bool),
      openBufAlignedAux4 sched bufEmpty = true →
      (bufEmpty = true → ns.buf.size = 0) →
      (walk4 π levs sched ns k).runLog L = some true →
      ∃ nsFin trMid, (k nsFin).runLog L = some true ∧
        valsOfNV4 π nsFin.acc = valsOfNV4 π ns.acc ++ trMid ∧
        nsFin.buf.size = 0 ∧
        (WalkSim4W L π b x ns (sched.flatMap rdWidths4Item) trMid → WalkSim4W L π b x nsFin [] [])
  | [], bufEmpty, ns, k, hal, hbuf, hrun => by
    simp only [openBufAlignedAux4] at hal
    exact ⟨ns, [], hrun, by simp, hbuf hal, fun hs => hs⟩
  | it :: rest, bufEmpty, ns, k, hal, hbuf, hrun => by
    unfold walk4 at hrun
    have hopenBuf : ∀ i, it = .open4 i → ns.buf.size = 0 := by
      intro i heq; subst heq; simp only [openBufAlignedAux4, Bool.and_eq_true] at hal; exact hbuf hal.1
    obtain ⟨ns1, tr1, hr1, hv1, hbf1, hbd0, hsim1⟩ :=
      stepItem4_walkSim hb π levs hlevs it ns (rest.flatMap rdWidths4Item) _ hopenBuf hrun
    have hnext : ∃ b1 : Bool, openBufAlignedAux4 rest b1 = true ∧ (b1 = true → ns1.buf.size = 0) := by
      cases it with
      | E _ | K _ => exact ⟨false, hal, fun h => by cases h⟩
      | cap4 _ | open4 _ =>
        simp only [openBufAlignedAux4, Bool.and_eq_true] at hal
        exact ⟨true, hal.2, fun _ => hbf1 trivial⟩
      | G _ | B | pos _ _ => exact ⟨true, hal, fun _ => hbf1 trivial⟩
      | D m =>
        cases m with
        | zero => exact ⟨bufEmpty, hal, fun h => by rw [hbd0 rfl]; exact hbuf h⟩
        | succ _ => exact ⟨true, hal, fun _ => hbf1 trivial⟩
    obtain ⟨b1, hal1, hb1⟩ := hnext
    obtain ⟨nsFin, tr2, hkFin, hv2, hbfFin, hsim2⟩ := walk4_walkSim hb π levs hlevs rest b1 ns1 k hal1 hb1 hr1
    refine ⟨nsFin, tr1 ++ tr2, hkFin, by rw [hv2, hv1, List.append_assoc], hbfFin, fun hs => ?_⟩
    simp only [List.flatMap_cons] at hs
    exact hsim2 (hsim1 tr2 hs)

/-- Both reductions and the machine history come from the same verifier
    run in the actual oracle log, independently of any signing key. -/
theorem recovery_at {L : Log} (hb : ¬ FullBad4 L) (small : jointPotential L < 1)
    (vk : Digest) (π : Proof) : Unified.Machine.RecoveryAt vk π L := by
  classical
  intro h read _key valid ns det check _off _caps _sources
  obtain ⟨run,guard,_⟩ := Unified.decision_checks check
  obtain ⟨hSL,hSP,_,_⟩ := guardInner4All_ok guard
  have low : sumT4 hSL hSP L < 1 := by
    unfold jointPotential at small
    rw [ite_eq_right hb,dite_eq_left ⟨hSL,hSP⟩] at small
    exact small
  have seed := seed_valid read valid
  let x : Pair := (Unified.nodeHeader h, Unified.treeHeader h)
  obtain ⟨e0,e1,q0,q1,all⟩ := det
  obtain ⟨i,_,hi,eq0⟩ := find_index_of_find?_some q0
  obtain ⟨j,_,hj,eq1⟩ := find_index_of_find?_some q1
  simp only [decide_eq_true_eq] at eq0 eq1
  rcases e0 with ⟨_,a0⟩
  rcases e1 with ⟨_,a1⟩
  simp only at eq0 eq1
  subst eq0
  subst eq1
  have sz : (Lvm.digestBytes a0 ++ Unified.transcriptHeader h).size ≤ queryCap := by
    rw [ByteArray.size_append,digestBytes_size,seed.2.1]; decide
  have lo : 32 ≤ (Lvm.digestBytes a0 ++ Unified.transcriptHeader h).size := by
    rw [ByteArray.size_append,digestBytes_size]; omega
  have win := inWins4_fs_state lo sz
  rw [win_digestBytes_append] at win
  have root : IsNode4 L j (.prog 0 x ⟨argument 0 x, [], []⟩) :=
    IsNode4.seed (idx_lt_of_inWins4 hb hi hj win) hi hj sz seed
  let start : NS4 := ⟨Unified.headerBytes,ByteArray.empty,a1,[],[],[]⟩
  have walk : (walk4 h.wire Unified.shape.levels Unified.schedule start
      (fun s => .ret (decide (s = ns)))).runLog L = some true := by
    unfold start
    rw [all]; simp [OProg.runLog]
  have aligned : openBufAlignedAux4 Unified.schedule true = true := by decide +kernel
  obtain ⟨nsFin,mid,eq,vals,buf,simulate⟩ :=
    walk4_walkSim (b := 0) (x := x) hb h.wire Unified.shape.levels
      (fun l hl => by simp [Unified.shape] at hl; rcases hl with rfl | rfl <;> decide)
      Unified.schedule true start _ aligned (fun _ => rfl) walk
  simp only [OProg.runLog,Option.some.injEq,decide_eq_true_eq] at eq
  subst nsFin
  have replayed : replay (argument 0 x) (valsOfNV4 h.wire ns.acc) = true := by
    rw [argument,← runVF4_eq_replay (Unified.twin hSL hSP x.1 x.2)]
    exact run
  rw [vals,show valsOfNV4 h.wire start.acc = [] from rfl,List.nil_append,Lvm6.V.replay_eq] at replayed
  have trace : replayP (argument 0 x) mid = some (true,[]) := by
    cases hr : replayP (argument 0 x) mid with
    | none => rw [hr] at replayed; simp at replayed
    | some pr =>
      rw [hr] at replayed
      rcases pr with ⟨ok,rst⟩
      cases rst with
      | cons _ _ => simp at replayed
      | nil => simp at replayed; subst replayed; rfl
  have init : WalkSim4W L h.wire 0 x start (Unified.schedule.flatMap rdWidths4Item) mid := ⟨{
    j := j, s := ⟨argument 0 x,[],[]⟩, h_cur := [], p_cur := argument 0 x,
    rds := [], capBytes := [], hNode := root, hj := ⟨_,hj⟩,
    hOpens := Relation.ReflTransGen.refl, hRds := rfl, hRdsLen := fun _ h => (by cases h),
    hWidths := rfl, hCapsLen := rfl, hCommits := rfl, hCapEq := fun _ h => (by simp [start] at h),
    hEvAcc := List.Forall₂.nil, hReplay := trace }⟩
  obtain ⟨last⟩ := simulate init
  have done := rds_nil_of_buf_zero last buf
  have rep := last.hReplay
  rw [done] at rep
  simp only [List.map_nil,List.nil_append] at rep
  cases terminal : last.p_cur with
  | ret ok =>
    rw [terminal] at rep
    simp only [Lvm6.V.replayP,Option.some.injEq,Prod.mk.injEq] at rep
    obtain ⟨rfl,_⟩ := rep
    have result := of_return hSL hSP hb low last.hNode
      (h := last.h_cur) ⟨terminal ▸ last.hOpens,fun _ _ _ a => by cases a⟩
    refine ⟨last.h_cur,⟨?_,last.hCommits,?_⟩,result⟩
    · have corr := last.hEvAcc
      rw [done] at corr
      simpa using corr
    · intro idx hi
      obtain ⟨co,ht,lv,lb,cb,cap,_,_,wire,_,_,word⟩ := last.hCapEq idx hi
      exact ⟨co,ht,lv,lb,cap,wire ▸ word⟩
  | fail | read _ | sample _ | grind _ _ | commit _ _ _ | query _ _ _ =>
    rw [terminal] at rep; simp [Lvm6.V.replayP] at rep

end Packed674.FiatShamir
end ScopeUnifiedSimulation

section ScopeUnifiedLogSound
namespace Packed674.FiatShamir
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X Lvm6 Lvm6.X Lvm6.Inner4Ary
open RecursionFast.WitnessSending Lvm6.UnifiedPot
open Packed674.Unified
set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- On every actual log below the collision and potential thresholds the
    combined extractor returns the requested witness, for any public key. -/
theorem extract_log (S : Submission) (hv : S.V = Vwith dispatch) (qv : S.qV = qVlvm)
    (terminal : XIR) (legacy : Digest → Proof → Log → Option Wit)
    (vk c : Digest) (π : Proof) (L : Log)
    (hs : isS π = true) (tagged : tag π = true)
    (clean : ¬ FullBad L) (small : jointPotential L < 1)
    (ok : (S.V vk c π).runLog L = some true) :
    ∃ w, Unified.Machine.E terminal (Unified.Machine.outside legacy) c π L = some w ∧
      Rel (S.acc vk) c w := by
  rw [hv,V_S dispatch vk c π hs,dispatch,ite_eq_left tagged] at ok
  exact Unified.Machine.entry_sound S hv qv terminal legacy vk c π L hs tagged
    (BipBridge.notStateHit_of_notFullBad clean)
    (recovery_at (not_fullBad4_of_not_fullBad clean) small vk π) ok

end Packed674.FiatShamir
end ScopeUnifiedLogSound
