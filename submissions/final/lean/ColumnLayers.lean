import ColumnInputs
import ColumnSubmission
import ColumnLaw

/-! ## RecoveryLaw -/

section
namespace Packed674.Columns14
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Lvm6.Subfield32.Fast LeanVM.Parameters Lvm6.UnifiedPot
open Machine Unified.Terminal Unified.Emit Lvm.Bip Lvm.FS Lvm6.Inner4Ary.Whir4Ext
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 30000

attribute [local irreducible] packet semXIR decodeWit Input.terminal Install.finish

theorem child_route (pi : Proof) (h : Unified.Header) (read : Unified.parse pi = some h)
    (c : Digest) : Vwith dispatch h.vk c pi = Unified.verifier h.vk c pi := by
  unfold Unified.parse at read
  split_ifs at read with bad
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, not_or, not_not] at bad
  have byte (i : Nat) (hi : i < 8) : pi.data.getD i 0 = "SUniWH02".toUTF8.get! i := by
    rw [← bad.2, extract_getBang_lt hi (by omega)]
  have hs : isS pi = true := by rw [isS,byte 0 (by decide)]; decide
  have ht : Unified.tag pi = true := by rw [Unified.tag,byte 7 (by decide)]; decide
  have hb : Cert.isB pi = false := by rw [Cert.isB,byte 7 (by decide)]; decide
  rw [V_S dispatch _ _ _ hs,unchanged _ _ _ hb,Unified.dispatch,ite_eq_left ht]

theorem checked_rel {vk c : Digest} {q : Stack} {h : Unified.Header} (ok : Checked vk c q h) :
    Rel (accV dispatch vk) c (output q h) := by
  let S := XB.submissionOfB dispatch machineExtract (Unified.Machine.machine Input.terminal)
  have eq : S.acc = accV dispatch := acc_eq dispatch _ rfl rfl
  rw [← eq,ok.statement,← ok.key]
  exact (Unified.outer S _ h _ ok.read (child_route _ h ok.read)).mpr
    ⟨ok.size,ok.count,ok.cap,by rw [ok.key]; exact ok.signed,ok.replayed⟩

namespace Input

def beforeEmit : XIR :=
  let loadRows := indexedIngest (ingest (stagedSetup (prepareInputs (.seq setLimits Transcript.stage))))
  .seq (Machine.level 2 (loadRows 2)) (.seq (Machine.level 1 (loadRows 1)) (Machine.level 0 (loadRows 0)))

theorem terminal_eq_of_seq (run : XIR → St → St)
    (seq : ∀ a b s, run (.seq a b) s = run b (run a s)) (s : St) :
    run terminal s = run Install.finish (run beforeEmit s) := by
  simp only [terminal,indexed,pipeline,beforeEmit,seq]

theorem terminal_eq (I : Array Word) (s : St) :
    semXIR I terminal s = semXIR I Install.finish (semXIR I beforeEmit s) :=
  terminal_eq_of_seq (semXIR I) (semXIR_seq I) s

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem prefix_quiet : hasOut beforeEmit = false := by decide +kernel

end Input

open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir

open Lvm6.V in
/-- The three opening traces and the public equation checked by the verifier. -/
def Receipt (L : Log) (vk c : Digest) (pi : Proof) : Prop :=
  shortFrontBytes + 16 ≤ pi.size ∧ Input.HighGuards pi ∧
  ∃ logical front a st u initial, ∃ last : NS, ∃ r : Compact.Result, ∃ eq t,
    Input.restore pi = some logical ∧ Front.expand pi = some front ∧
    front.size = Front.logicalSize ∧
    hdrOkWithM Cert.magicB leafStmtF nodeStmtF (toVB P17B).nStar vk c (front.extract 0 840) = true ∧
    (q0Q,a) ∈ L ∧ (digestBytes a ++ front.extract 0 840,st) ∈ L ∧
    Packed674.Wire.Anchored L st ∧
    Packed674.Wire.Success L (Packed674.Wire.seed .first)
      {pi := logical,st,k := Front.packedSize,path := Front.packedSize+13768} initial u ∧
    Extractor.replayPrefix pi = Machine.Chain.virtualPrefix logical front ∧
    let x := hdrView P17B (hdrBytesB front)
    Packed674.Wire.Anchored L last.st ∧
    (∀ k : NS → OProg Bool, (k last).runLog L = some true →
      (driveN front [] Front.schedule (Front.startState u) k).runLog L = some true) ∧
    last.off = front.size ∧ last.buf.isEmpty = true ∧ liveOk = true ∧
    Compact.capture Compact.eval x front last.acc.reverse = some (r,[]) ∧
    Reader.OpeningTrace L Front.packedSize (r.outputs x).1 initial
      {u with st := last.st,pending := last.buf} eq t ∧
    eq.alphas.toList.length = 12 ∧ 97 ≤ eq.poly.size ∧
    project14 (r.claim x) eq = eq.required

attribute [local irreducible] Compact.eval liveOk Front.expand Input.restore Reader.opening14 Compact.capture Front.schedule P17B Lvm6.V.driveN Packed674.Wire.seed Reader.OpeningTrace project14 fastCheck
theorem Accepted.receipt {L : Log} {vk c : Digest} {pi : Proof}
    (ok : Accepted L vk c pi fastCheck) : Receipt L vk c pi := by
  obtain ⟨logical,front,a,st,u,initial,restore,expand,len,hdr,q₀,q₁,anchor,seeded,same,h⟩ := ok.start
  obtain ⟨last,r,eq,t,anchored,walk,off,empty,live,capture,opening,check⟩ :=
    after_seed liveOk (Compact.capture Compact.eval) h
  obtain ⟨au,pu,ku,_⟩ := Packed674.Wire.seed_run seeded anchor
  have al := anchored au
  have trace := Reader.opening_trace opening
  have guards := Input.high_guards restore trace al pu ku
  exact ⟨ok.window,guards,logical,front,a,st,u,initial,last,r,eq,t,restore,expand,len,hdr,q₀,q₁,
    anchor,seeded,same,al,walk,off,empty,live,capture,trace,
    fastCheck_spec check⟩

/-- Recover the witness before the final emission stage. -/
def Recovered (off : Log → Prop) (f : Log → ℝ≥0) (vk : Digest) : Prop :=
  ∀ L c pi, L.length ≤ logCap → ¬ off L → ¬ FullBad L → f L < 1 →
    isS pi = true → Cert.isB pi = true → V.flagB = true → Receipt L vk c pi →
    ∃ (front : Proof) (T : Tup E2 4), Front.expand pi = some front ∧
      Grid.Compact.good Compact.columns liveLay (hdrView P17B (hdrBytesB front))
        (recover (extend (extract T))) ∧ DegLE (Recovery.degree 0) T ∧
      (InDomFinal c pi L →
        let inp := extractorInput c pi L
        let s := semXIR inp.toArray Input.beforeEmit (initStFinal inp)
        X.Inv s.M ∧ DecodedAt 0 T s.M)

theorem finish_prefix (pre program : XIR) (quiet : hasOut pre = false)
    (seq : ∀ I s, semXIR I program s = semXIR I Install.finish (semXIR I pre s))
    (inp : List Word) (T : Tup E2 4) (hd : DegLE (Recovery.degree 0) T)
    {vk c : Digest} {h : Unified.Header} (checked : Checked vk c (recover (extend (extract T))) h)
    (got : let s := semXIR inp.toArray pre (initStFinal inp)
           X.Inv s.M ∧ DecodedAt 0 T s.M) :
    decodeWit (semXIR inp.toArray program (initStFinal inp)).o.toList =
      some (output (recover (extend (extract T))) h) := by
  let s := semXIR inp.toArray pre (initStFinal inp)
  have size : XB.mem6B ≤ s.M.size := by unfold s; rw [size_sem,initStFinal_size]; omega
  have empty : s.o = #[] := (sem_o _ _ _ quiet).trans (initStFinal_o inp)
  rw [seq]
  exact Install.finish_sem inp.toArray s got.1 size empty T hd got.2 checked

theorem finish_of_recovered {off : Log → Prop} {f : Log → ℝ≥0} {vk : Digest}
    (law : Recovered off f vk) : Finish off f vk := by
  intro L c pi cap no clean budget signed tagged flag ok
  obtain ⟨front,T,expanded,good,hd,got⟩ := law L c pi cap no clean budget signed tagged flag ok.receipt
  obtain ⟨hdr,checked⟩ := checked14 ok flag expanded good
  refine ⟨_,checked_rel checked,?_⟩
  intro dom
  exact finish_prefix Input.beforeEmit Input.terminal Input.prefix_quiet Input.terminal_eq
    (extractorInput c pi L) T hd checked (got dom)

end Packed674.Columns14

end

/-! ## Cascade -/

section
namespace Packed674.Columns14.Input
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm.FS Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive.DensePruning DomainLog
open Machine Machine.Cascade RowFold Extractor
open LeanVM.Parameters Polynomial LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 850000
set_option linter.constructorNameAsVariable false

def init14 := XIR.seq logIndex (.seq setLimits Transcript.stage)

def blocks (e : BEEP.Execution) : Fin 3 → Array (FE2 × FE2) :=
  ![e.first.block.challenges,e.middle.block.challenges,e.last.challenges]

def Captured (π : Proof) (L : Log) (e : BEEP.Execution) :=
  ∀ k, Transcript.Captured L (virtual14 π) (Transcript.startAt k) (blocks e k)

attribute [local irreducible] Transcript.stage semXIR

theorem init14_sem (c : Digest) (π : Proof) (L : Log) (s : St) {e : BEEP.Execution}
    (hp : π.size ≤ 8*outCap) (hq : ∀ x ∈ L, x.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64) (hs : X.Inv s.M)
    (hz : XB.mem6B + mpwX * (extractorInput c π L).length ≤ s.M.size)
    (len : 19638 ≤ π.size) (clean : ¬ FullBad L) (pos : 0 < L.length)
    (hist : Captured π L e) :
    let t := semXIR (crTape c π L) init14 s
    X.Inv t.M ∧ (∃ r : Reader c π L, r.cutoff = L.length-1 ∧ ∀ k, BeforeRoot k r t.M) ∧
    Challenges 0 e.first.block.challenges t.M ∧ Challenges 1 e.middle.block.challenges t.M ∧
    Challenges 2 e.last.challenges t.M ∧ InitFrame s.M t.M := by
  rw [init14,semXIR_seq,semXIR_seq]
  let I := crTape c π L
  let u := semXIR I logIndex s
  let v := semXIR I setLimits u
  have hu : X.Inv u.M := inv_sem I index_safe.wf hs
  have zu : XB.mem6B ≤ u.M.size := by unfold u; rw [size_sem]; omega
  have zv : XB.mem6B ≤ v.M.size := by unfold v; rw [size_sem]; exact zu
  obtain ⟨_,hv,pl,_,fv⟩ := setLimits_run c π L u hp hq ht hu zu
  have result := Transcript.stage_sem c π L v hp hq ht hv zv pl len clean (blocks e) hist
  have room : XB.mem6B ≤ (semXIR I Transcript.stage v).M.size := by rw [size_sem]; exact zv
  dsimp only at result ⊢
  generalize semXIR I Transcript.stage v = finalState at room result ⊢
  obtain ⟨hi,ch,fr⟩ := result
  have keep := across_chain fr
  obtain ⟨r,cut,roots⟩ := readers hp hq ht hs hz pos (of_not_not fun h => clean (.inl h))
  refine ⟨hi,⟨r,cut,fun k => ?_⟩,ch 0,ch 1,ch 2,?_⟩
  · have pre : BeforeRoot k r v.M := roots k
    refine ⟨?_,pre.base,pre.slot,?_,?_,?_⟩
    · exact room
    · exact (keep r.slot (.inl pre.slot)).trans pre.ptr
    · intro a ha
      exact (keep (r.base+a) (.inr (.inr (by rw [pre.base]; omega)))).trans (pre.index a ha)
    · exact (keep (headerAddr k) (.inr (.inl (by fin_cases k <;> decide)))).trans pre.sep
  · intro z hlo hhi
    have low : regs ≤ 2^32 ∧ pLSlot < 2^32 ∧ 2^33 ≤ XB.mem6B ∧ 2^33 ≤ challenge 0 0 := by decide
    have sep (k : Fin 3) : z ≠ headerAddr k := by
      have hk : 2^33 ≤ headerAddr k := by fin_cases k <;> decide
      omega
    exact (keep z (.inr (.inl ⟨hlo,by omega⟩))).trans
      ((fv z (by omega) (by omega) sep).trans
        (index_below c π L s hp hq ht hs hz z (by omega) (by omega) (by omega)))

-- The terminal pipeline scans layer 2 before building the sorted index.
-- Its domain survives setup, and the unused domains still have zero flags.
theorem init14_scan (c : Digest) (π : Proof) (L : Log) {e : BEEP.Execution}
    (hp : π.size ≤ 8*outCap) (hq : ∀ x ∈ L, x.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64)
    (len : 19638 ≤ π.size) (clean : ¬ FullBad L) (pos : 0 < L.length)
    (hist : Captured π L e) :
    let s := semXIR (crTape c π L) (scan 2) (initStFinal (extractorInput c π L))
    let t := semXIR (crTape c π L) init14 s
    X.Inv t.M ∧ (∃ r : Reader c π L, r.cutoff = L.length-1 ∧ ∀ k, BeforeRoot k r t.M) ∧
    Challenges 0 e.first.block.challenges t.M ∧ Challenges 1 e.middle.block.challenges t.M ∧
    Challenges 2 e.last.challenges t.M ∧
    (∀ j : Position 2, DomainLog.point t.M 2 j.val = ((Machine.tree 2).point j.val).runLog L) ∧
    (∀ k : Fin 3, k.val < 2 → ∀ g < groups k.val, rd t.M (DomainLog.slot k.val g + 4) = 0) := by
  let I := crTape c π L
  let x := extractorInput c π L
  let initialState := initStFinal x
  let s := semXIR I (scan 2) initialState
  obtain ⟨hi,hz,h0⟩ := initial_spec x
  have inv : X.Inv s.M := inv_sem I (scan_static 2).1 hi
  have sz : XB.mem6B + mpwX * x.length ≤ s.M.size := by
    unfold s; rw [size_sem]; exact (initStFinal_size x).ge
  obtain ⟨ok,⟨r,cut,roots⟩,a,b,d,f⟩ := init14_sem c π L s hp hq ht inv sz len clean pos hist
  refine ⟨ok,⟨r,cut,roots⟩,a,b,d,fun j => (f.points 2 j).trans ?_,?_⟩
  · refine scan_exact r (by unfold outCap at hp; omega) (of_not_not fun h => clean (.inl h)) initialState hi hz ?_ j
    intro g _
    exact h0 _ (by unfold DomainLog.slot DomainLog.base regs; omega)
  · intro k hk g hg
    have hg' := lt_of_lt_of_le hg (groups_le _)
    have h : 2^32 ≤ DomainLog.slot k.val g + 4 ∧ DomainLog.slot k.val g + 4 < base 2 := by
      unfold DomainLog.slot DomainLog.base; omega
    have hr : regs ≤ DomainLog.slot k.val g + 4 := le_trans (by decide) h.1
    exact (f _ h.1 (lt_trans h.2 (by decide))).trans
      ((scan_frame I initialState hi hz (by decide : 2 < 3) ⟨hr,.inl h.2⟩).trans (h0 _ hr))

variable {c : Digest} {π : Proof} {L : Log} {r : Reader c π L} {e : BEEP.Execution}
  {k : Fin 3}

structure Loaded14 (k : Fin 3) (r : Reader c π L) (e : BEEP.Execution)
    (u : Reader c π L) (root : Digest) (p : Array FE2) (M : Mem) : Prop where
  carry : Carry k.val k.val r e M
  points : Points k L M
  staged : Staged k u root M
  high : ∀ i < highCount k, rdE2 M (highBase k+2*i) = highE p i

theorem read14 {j : Fin L.length} {p : Array FE2} {root : Digest}
    (bytes : RootBytes k π root) (high : HighBytes k π p) (entry : RootEntry (Machine.tree k) L root j)
    (bound : j.val < r.cutoff) (s : St) (inv : X.Inv s.M) (a : Start k r e s.M) :
    let t := semXIR (crTape c π L) (stageInputs k) s
    X.Inv t.M ∧ Loaded14 k r e (prefixReader r j entry.successor) root p t.M ∧
      OutputFrame s.M t.M := by
  obtain ⟨hi,st,hp,f⟩ := stageInputs_sem bytes high entry bound s inv (a.carry.roots k (by omega))
  have b : pLSlot < 2^32 ∧ DomainLog.base k.val ≤ 2^33 ∧
      2^33 ≤ headerAddr k ∧ headerAddr k+5 ≤ challenge 0 0 ∧
      challenge 0 0 < RowFold.coeffBase ∧ RowFold.coeffBase ≤ Decoder.outputBase ∧
      Decoder.outputBase < 2^33+2^30 ∧ 2^33+2^30 ≤ highBase k ∧
      highBase k+2*highCount k ≤ XB.mem6B ∧ regs ≤ 2^32 := by fin_cases k <;> decide
  have df : InitFrame s.M (semXIR (crTape c π L) (stageInputs k) s).M :=
    fun z lo up => f z (by omega) (.inl (by omega)) (.inl (by omega))
  refine ⟨hi,⟨a.carry.keep (by omega) le_rfl (size_sem ..) ?_,
    fun i => (df.points k i).trans (a.points i),st,hp⟩,?_⟩
  · intro z hz
    have hr := (hz.bounds k.isLt.le k.isLt.le).1
    have eq : headerAddr 0 + 8*k.val = headerAddr k := by unfold headerAddr; simp
    unfold Held at hz
    exact f z hr (by omega) (by omega)
  · intro z hl hu
    exact f z (by omega) (.inr (by omega)) (.inl (by omega))

end Packed674.Columns14.Input

end

/-! ## Decode -/

section
namespace Packed674.Columns14.Input
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Machine Machine.Cascade
open Recovery (extension values)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8000
set_option linter.constructorNameAsVariable false

/-- Conditions on the committed rows only. These cover any selection of
distinct visible points that the machine can make, including duplicates
in the projected domain before selection. -/
structure Matches (k : Fin 3) (L pre : Log) (root : Digest)
    (cs : Array (FE2 × FE2)) (P : E2[X]) (T : Tup E2 4) (x : Position k → Word) : Prop where
  degree : DegLE (Recovery.degree k) T
  points : ∀ j : Position k, ∀ z, ((tree k).point j.val).runLog L = some z → z = (x j).toNat
  distinct : ¬ Repeats 16 x
  enough : Rows.quota k + 15 + Future.slack (tree k) ≤ (sites k pre root x cs P).card
  hidden : ((sites k pre root x cs P).filter fun j =>
    ((tree k).point j.val).runLog L = none).card ≤ Future.slack (tree k)
  errors : ∀ (pos : Fin (Rows.quota k) → Position k) (dom : Fin (Rows.quota k) ↪ K),
    (∀ i, pos i ∈ sites k pre root x cs P) → (∀ i, dom i = wK (x (pos i))) →
    (univ \ agree (extension dom) (lanesPoly T)
      (values fun i => ((tree k).prefixRow pre root (pos i).val).getD .empty)).card ≤ 4

variable {c : Digest} {π : Proof} {L : Log} {k : Fin 3} {r : Reader c π L}
  {root : Digest} {cs : Array (FE2 × FE2)} {P : E2[X]} {T : Tup E2 4} {x : Position k → Word}

theorem Matches.decode (h : Matches k L (L.take r.cutoff) root cs P T x)
    (s : St) (hs : X.Inv s.M) (st : Staged k r root s.M) (pts : Points k L s.M)
    (tb : Tables k cs P s.M) :
    let t := semXIR (crTape c π L) (decodeLayer k) s
    X.Inv t.M ∧ Retains s.M t.M ∧ DecodedAt k T t.M := by
  let S := sites k (L.take r.cutoff) root x cs P
  let ok := accepts (present k r root s.M) x (rawRow k r root) cs P
  have cov := coverage (x := x) st fun j z eq => h.points j z ((pts j).symm.trans eq)
  have miss : (S \ ((List.finRange _).filter ok).toFinset).card ≤ Future.slack (tree k) := by
    refine le_trans (card_le_card (sdiff_subset_sdiff (Subset.refl _) ?_))
      (show (S \ S.filter (fun j => present k r root s.M j = true)).card ≤ _ from ?_)
    · intro j hj
      obtain ⟨mem,vis⟩ := mem_filter.mp hj
      exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_finRange _,
        Bool.and_eq_true_iff.mpr ⟨vis,decide_eq_true (sites_hit (r := r) mem).2⟩⟩)
    · unfold S
      rw [sites_hidden]
      have eq : ∀ j : Position k, DomainLog.point s.M k.val j.val = ((tree k).point j.val).runLog L := pts
      simp_rw [eq]
      exact h.hidden
  have reads : ∀ i, ok i = true → (tree k).Reads r root i.val (rawRow k r root i) :=
    fun i hi => (cov.hit i (Bool.and_eq_true_iff.mp hi).1).2
  let I := crTape c π L
  let v := semXIR I (.seq (Rows.collect k (probe k)) (Machine.restore k)) s
  obtain ⟨hv,f,pos,dom,hp,input⟩ := select_batch k r root s hs st x ok (rawRow k r root)
    _ (probe_static k 0).1 (probe_ok cov tb) h.distinct S _ miss h.enough reads
  have selected (i) : pos i ∈ S := by
    have facts := Bool.and_eq_true_iff.mp (hp i).1
    have read := of_decide_eq_true (Bool.and_eq_true_iff.mp facts.1).2
    unfold readable at read
    obtain ⟨row,hr⟩ := Option.isSome_iff_exists.mp read
    have eq := of_decide_eq_true facts.2
    rw [rawRow,hr,Option.getD_some] at eq
    exact mem_filter.mpr ⟨mem_univ _,row,hr,eq⟩
  have err := h.errors pos dom selected (fun i => (hp i).2.2)
  obtain ⟨hi,g,hvals⟩ := batch_decode input v hv rfl dom (fun j => (hp j).2.1)
    (lanesPoly T) (fun b => h.degree (PackedTable.laneIndex.symm b)) err
  simp only [v,I,semXIR_seq,st.base,st.slot] at hi g hvals
  simp only [decodeLayer,load,semXIR_seq]
  exact ⟨hi,fun z hz => (g z hz).trans (f z hz),hvals⟩

end
end Packed674.Columns14.Input

end

/-! ## Layers -/

section
namespace Packed674.Columns14.Input
open RecursionFast Lvm.FS Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Machine Machine.Cascade
open RowFold (Challenges)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 20000
set_option linter.constructorNameAsVariable false


variable {c : Digest} {π : Proof} {L : Log} {r u : Reader c π L} {e : BEEP.Execution}
  {k : Fin 3} {root : Digest} {cs : Array (FE2 × FE2)} {P : E2[X]}
  {T : Tup E2 4} {x : Position k → Word}

def body14 (k : Fin 3) := XIR.seq (stageInputs k) (.seq (rebuild k) (decodeLayer k))
def next14 (k : Fin 3) := XIR.seq (DomainLog.scan k.val) (body14 k)
def layers14 := XIR.seq (body14 2) (.seq (next14 1) (next14 0))

/-- The layer reads only its own root prefix. The following layer's
coefficients still occupy the shared output region until reconstruction. -/
def LayerFacts (π : Proof) (L : Log) (k : Fin 3) (b : BEEP.Block) (p : Array FE2)
    (P : E2[X]) (T : Tup E2 4) : Prop :=
  ∃ j : Fin L.length, ∃ root x, RootBytes k π root ∧ HighBytes k π p ∧
    RootEntry (tree k) L root j ∧ Matches k L (L.take (j.val+1)) root b.challenges P T x

theorem LayerFacts.degree {b : BEEP.Block} {p : Array FE2} (h : LayerFacts π L k b p P T) :
    DegLE (Recovery.degree k) T := by
  obtain ⟨_,_,_,_,_,_,m⟩ := h
  exact m.degree

theorem Matches.after {s t : St} {p : Array FE2}
    (h : Matches k L (L.take u.cutoff) root cs P T x)
    (a : Loaded14 k r e u root p s.M)
    (inv : X.Inv t.M) (sz : t.M.size = s.M.size) (tb : Tables k cs P t.M)
    (fr : ∀ z, regs ≤ z → (z < RowFold.coeffBase ∨ 2^33+2^30 ≤ z) → rd t.M z = rd s.M z) :
    let w := semXIR (crTape c π L) (decodeLayer k) t
    X.Inv w.M ∧ DecodedAt k T w.M ∧ Carry k.val k.val r e w.M := by
  have far : 2^33+2^30 ≤ XB.mem6B := by decide
  have st := a.staged.keep sz fun z hr ha => fr z hr (by omega)
  have f : InitFrame s.M t.M := fun z hl hu =>
    fr z (le_trans (by decide) hl) (.inl (lt_of_lt_of_le hu (by decide)))
  have carry : Carry k.val k.val r e t.M := a.carry.keep le_rfl le_rfl sz fun z hz => by
    obtain ⟨hr,ha,_⟩ := hz.bounds k.isLt.le k.isLt.le
    exact fr z hr (by omega)

  obtain ⟨ok,frame,atMem⟩ := h.decode t inv st (fun j => (f.points k j).trans (a.points j)) tb
  exact ⟨ok,atMem,carry.retain (size_sem ..) frame⟩

theorem last14 (cut : r.cutoff = L.length-1)
    (h : LayerFacts π L 2 e.last e.poly (BEEP.terminalPoly (terminalPad e.poly 101)) T)
    (s : St) (inv : X.Inv s.M) (a : Start 2 r e s.M) :
    let t := semXIR (crTape c π L) (body14 2) s
    X.Inv t.M ∧ DecodedAt 2 T t.M ∧ Carry 2 2 r e t.M := by
  obtain ⟨j,root,x,bytes,high,entry,matched⟩ := h
  have bound : j.val < r.cutoff := by have := entry.successor; omega
  let I := crTape c π L
  let v := semXIR I (stageInputs 2) s
  let y := semXIR I (build 2) v
  obtain ⟨ix,loaded,_⟩ := read14 bytes high entry bound s inv a
  obtain ⟨iy,tb,fr⟩ := rebuild_last e.last e.poly I v ix loaded.carry.mem loaded.carry.last loaded.high
  have hr : rebuild 2 = build 2 := rfl
  simp only [body14,semXIR_seq,hr]
  exact Matches.after (s := v) (t := y) matched loaded iy (size_sem ..) tb
    (fun z hz h => fr z hz (by omega))

theorem early14 {l : Fin 3} (next : k.val+1 = l.val) (cut : r.cutoff = L.length-1)
    (block : BEEP.Early) (prev : Tup E2 4)
    (h : LayerFacts π L k block.block block.tail (full (shift k) (interleaved l prev) block.tail) T)
    (ch : ∀ M, Carry k.val k.val r e M → Challenges k block.block.challenges M)
    (s : St) (inv : X.Inv s.M) (a : Carry l.val l.val r e s.M)
    (deg : DegLE (Recovery.degree l) prev) (atMem : DecodedAt l prev s.M) (hp : π.size < 2^64) :
    let t := semXIR (crTape c π L) (next14 k) s
    X.Inv t.M ∧ DecodedAt k T t.M ∧ Carry k.val k.val r e t.M := by
  obtain ⟨j,root,coords,bytes,high,entry,matched⟩ := h
  have bound : j.val < r.cutoff := by have := entry.successor; omega
  let I := crTape c π L
  let x := semXIR I (DomainLog.scan k.val) s
  let y := semXIR I (stageInputs k) x
  let z := semXIR I (.seq (lower l) (build k)) y
  have arr : Carry (k.val+1) (k.val+1) r e s.M := by rw [next]; exact a
  obtain ⟨ix,st,fx⟩ := scan_layer k s inv hp arr
  obtain ⟨iy,loaded,fy⟩ := read14 bytes high entry bound x ix st
  obtain ⟨iz,tb,fr⟩ := rebuild_after_lower k l next block.block block.tail prev I y iy loaded.carry.mem deg
    (fy.decoded (fx.decoded atMem)) (ch _ loaded.carry) loaded.high
  have hr : rebuild k = .seq (lower l) (build k) := by
    fin_cases k <;> fin_cases l <;> first | rfl | (revert next; decide)
  simp only [next14,body14,semXIR_seq,hr]
  exact Matches.after (s := y) (t := z) matched loaded iz (size_sem ..) tb fr

structure Facts (π : Proof) (L : Log) (e : BEEP.Execution) (T₀ T₁ T₂ : Tup E2 4) : Prop where
  history : Captured π L e
  last : LayerFacts π L 2 e.last e.poly (BEEP.terminalPoly (terminalPad e.poly 101)) T₂
  middle : LayerFacts π L 1 e.middle.block e.middle.tail
    (full (shift 1) (interleaved 2 T₂) e.middle.tail) T₁
  first : LayerFacts π L 0 e.first.block e.first.tail
    (full (shift 0) (interleaved 1 T₁) e.first.tail) T₀

attribute [local irreducible] semXIR Transcript.stage setLimits logIndex decodeLayer
  stageInputs rebuild DomainLog.scan Decoder.columns load

theorem beforeEmit_layers_of_seq (run : XIR → St → St)
    (seq : ∀ a b s, run (.seq a b) s = run b (run a s)) (s : St) :
    run beforeEmit s = run layers14 (run init14 (run (DomainLog.scan 2) s)) := by
  simp only [beforeEmit,layers14,next14,body14,init14,Machine.level,indexedIngest,ingest,
    stagedSetup,prepareInputs,decodeLayer,seq,show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 2 by decide,↓reduceIte]
  rfl

theorem beforeEmit_layers (I : Array Word) (s : St) :
    semXIR I beforeEmit s = semXIR I layers14
      (semXIR I init14 (semXIR I (DomainLog.scan 2) s)) :=
  beforeEmit_layers_of_seq (semXIR I) (semXIR_seq I) s

theorem Facts.run {T₀ T₁ T₂ : Tup E2 4} (h : Facts π L e T₀ T₁ T₂)
    (len : 19638 ≤ π.size) (pos : 0 < L.length) (clean : ¬FullBad L) (dom : InDomFinal c π L) :
    let inp := extractorInput c π L
    let s := semXIR inp.toArray beforeEmit (initStFinal inp)
    X.Inv s.M ∧ DecodedAt 0 T₀ s.M := by
  obtain ⟨hp,hq,ht⟩ := dom
  have prep := init14_scan c π L hp hq ht len clean pos h.history
  change X.Inv (semXIR (crTape c π L) beforeEmit (initStFinal (extractorInput c π L))).M ∧ DecodedAt 0 T₀ (semXIR (crTape c π L) beforeEmit (initStFinal (extractorInput c π L))).M
  rw [beforeEmit_layers,layers14,semXIR_seq,semXIR_seq]
  dsimp only at prep
  generalize semXIR (crTape c π L) init14
    (semXIR (crTape c π L) (DomainLog.scan 2) (initStFinal (extractorInput c π L))) = s at prep ⊢
  obtain ⟨inv,⟨r,cut,roots⟩,ch₀,ch₁,ch₂,points,clear⟩ := prep
  have ready : Start 2 r e s.M :=
    ⟨⟨(roots 0).mem,fun i _ => roots i,clear,ch₀,ch₁,ch₂⟩,points⟩
  have cap : π.size < 2^64 := by unfold outCap at hp; omega
  obtain ⟨iv₂,d₂,c₂⟩ := last14 cut h.last s inv ready
  obtain ⟨iv₁,d₁,c₁⟩ := early14 (k := 1) (l := 2) rfl cut e.middle T₂ h.middle
    (fun _ x => x.middle) _ iv₂ c₂ h.last.degree d₂ cap
  obtain ⟨iv₀,d₀,_⟩ := early14 (k := 0) (l := 1) rfl cut e.first T₁ h.first
    (fun _ x => x.first) _ iv₁ c₁ h.middle.degree d₁ cap
  exact ⟨iv₀,d₀⟩

end
end Packed674.Columns14.Input

end
