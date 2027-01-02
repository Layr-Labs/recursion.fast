import ExtractChild76Align
import Cantor
import SparsePack011
import Child76Arithmetic
import Joint
import OpeningTrace76Events
import UnifiedSeparation
import OpeningTrace76Chain
import PackedBundle0343
import UnifiedDecoderSound
import UnifiedEntry
import ExtractOpening76Choice
section
section
namespace Packed674.ExtractChild76
open Lvm6.Inner4Ary.XDesc
open RecursionFast Lvm Lvm.X Lvm.FS Lvm.T Lvm.Nb Lvm6 Lvm6.FD Lvm6.X Lvm6.Whir
  Lvm6.Inner4Ary Lvm6.Inner4Ary.Link4 Lvm6.Inner4Ary.Phases
  Lvm6.Inner4Ary.Ty2 Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Rel
  Lvm6.Inner4Ary.Whir4Ext Lvm6.Inner4Ary.Node Lvm6.Inner4Ary.Out
  Lvm6.Inner4Ary.XSpec Lvm6.Inner4Ary.XFront
open LeanVM.Parameters LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Q (decode6)
set_option autoImplicit false
set_option maxRecDepth 18000
noncomputable def dec4 (U : Tup E2 (0 + 7)) : Stack := fun x =>
  (lowMsgF 15 (U fun i => x.testBit (15 + i)) fun i => x.testBit i).re
def Agrees (ev : List Ev) (w : WtE.Wt (0 + 7)) (σ : E2) (q : Stack) :=
  ∀ U : Tup E2 (0 + 7), DegLE (2^15 - 1 + 7) U →
    373500 - 7 ≤ (agree (domE 22 (by norm_num)) U
      (word4K Trial.Ladder.lane 0 (0+7) 22 (commits ev))).card →
    WtE.den w U = σ → q = dec4 U
def Goal (vk : Digest) (pi : Proof) (L : Log) : Prop :=
  ∀ h, Unified.parse pi = some h → h.wire = pi → h.vk = vk →
    h.wire.size = 161872 → ∀ ns : NS4, WalkEnd h L ns →
    runVF4 (ofVF (Trial.Replay.program76 (Unified.nodeHeader h) (Unified.treeHeader h))) h.wire ns.acc = true →
    ns.off = 161872 → ns.caps = [(952,22,6,776),(68904,20,6,1024)] →
    List.Forall₂ (XSpec.NV4MatchesSrc4 ExtractChild76.query h.wire L) ns.acc.reverse sources →
    ∃ ev, Unified.Machine.History pi L ns ev ∧
      ∃ q, Unified.jointOK (Unified.nodeHeader h) (Unified.treeHeader h) q ∧
      ∃ (w : WtE.Wt (0 + 7)) (σ : E2) (N : Nat), Trial.Ladder.initial.WOK w ∧
        OpenSem4 Trial.Ladder.initial Trial.Ladder.lastStd w σ (373500 - 7) (commits ev) (ev.drop N) ∧
        Agrees ev w σ q
end Packed674.ExtractChild76
end
section
namespace Packed674.ExtractChild76
open Lvm6.Inner4Ary.XDesc
open RecursionFast Lvm Lvm.X Lvm.FS Lvm.T Lvm.Nb Lvm6 Lvm6.FD Lvm6.X Lvm6.Whir
  Lvm6.Inner4Ary Lvm6.Inner4Ary.Link4 Lvm6.Inner4Ary.Phases
  Lvm6.Inner4Ary.Ty2 Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Rel
  Lvm6.Inner4Ary.Whir4Ext Lvm6.Inner4Ary.Node Lvm6.Inner4Ary.Out
  Lvm6.Inner4Ary.XSpec Lvm6.Inner4Ary.XFront
open LeanVM.Parameters LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Q (decode6)
set_option autoImplicit false
set_option maxRecDepth 18000
def Ready (x y : Hdr4) (h : List Ev) : Prop :=
  ∃ q, Unified.jointOK x y q ∧
  ∃ (w : WtE.Wt (0 + 7)) (σ : E2) (N : Nat), Trial.Ladder.initial.WOK w ∧
    OpenSem4 Trial.Ladder.initial Trial.Ladder.lastStd w σ (373500 - 7) (commits h) (h.drop N) ∧
    Agrees h w σ q
end Packed674.ExtractChild76
end
section
namespace Packed674.ChildForest76
set_option autoImplicit false
set_option maxHeartbeats 3000000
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
abbrev Pair := Hdr4 × Hdr4
def seedPair (hdr : ByteArray) : Pair :=
  let h : Unified.Header := ⟨Unified.readDigestAt hdr 8, Unified.readDigestAt hdr 40,
    Unified.readDigestAt hdr 72, hdr⟩
  (Unified.nodeHeader h, Unified.treeHeader h)
noncomputable def argument (_b : ℕ) (x : Pair) := Trial.Entry.Child76.Refine.programHigh x.1 x.2
class CheckedSpec where
  spec : ∀ (_ : StaticOkLeaf4) (_ : StaticOkPure4) (x y : Hdr4),
    Spec (Trial.Entry.Child76.Refine.programHigh x y) (fun h => h = [])
      (fun ok h => ok = true → ExtractChild76.Ready x y h) ε4 0 0
  grind : ∀ (x y : Hdr4), (Trial.Entry.Child76.Refine.programHigh x y).NoGrind
variable [checked : CheckedSpec]
noncomputable def argumentSpec (hSL : StaticOkLeaf4) (hSP : StaticOkPure4) (b : ℕ) (x : Pair) :
    Spec (argument b x) (fun h => h = [])
      (fun ok h => ok = true → ExtractChild76.Ready x.1 x.2 h) ε4 0 0 :=
  CheckedSpec.spec hSL hSP x.1 x.2
include checked in
theorem no_grind (b : ℕ) (x : Pair) {h : List Ev}
    (hr : (argument b x).Reachable h) : grindBits h = 0 :=
  Lvm6.Whir.reach_noGrind_zero (CheckedSpec.grind x.1 x.2) [] h
    (VerifierProgram.reach_nil_iff.2 hr)
def ValidSeedHdr4 (hdr : ByteArray) (b : ℕ) (x : Pair) : Prop :=
  hdr.data.getD 7 0 = 50 ∧ hdr.size = Unified.headerBytes ∧ b = 0 ∧ x = seedPair hdr
noncomputable abbrev terminalFormat : TranscriptFormat where
  Header := Pair
  program := argument
  postcondition := fun _ x h => ExtractChild76.Ready x.1 x.2 h
  spec := argumentSpec
  noGrind := no_grind
  valid := ValidSeedHdr4
  tag := 50
  seedTag := fun h => h.1
  schedule := fun _ => ExtractChild76.schedule
  seedEven := by
    intro hdr b x h
    rw [h.2.1]
    decide
  unique := by
    intro hdr b x b' x' h h'
    exact ⟨h.2.2.1.trans h'.2.2.1.symm, h.2.2.2.trans h'.2.2.2.symm⟩
abbrev NI4 := Transcript.NI4 terminalFormat
abbrev IsNode4 := Transcript.IsNode4 terminalFormat
noncomputable abbrev jointPotential := Transcript.potential terminalFormat
theorem jointPotential_empty : jointPotential [] = 0 := Transcript.potential_empty terminalFormat
theorem jointPotential_step (L : Log) (q : ByteArray) (hl : L.length < logCap) (hb : ¬ FullBad4 L)
    (small : jointPotential L < 1) (hq : q ∉ L.map Prod.fst) :
    ∑ a : Digest, jointPotential (L ++ [(q, a)]) ≤ (jointPotential L + ε4_nn) * 2 ^ 256 :=
  Transcript.potential_step terminalFormat L q hl hb small hq
end Packed674.ChildForest76
end
section
namespace Packed674.ChildForest76
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm6 Lvm6.UnifiedPot
open Lvm6.Inner4Ary.Asm
open Lvm6.Inner4Ary.Whir4Ext
open Packed674.Machine (clean)
open Packed674.Opening76Domain (maskRate mask_min MaskLaw)
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Packed674.FiatShamir (Path transcript_path)
variable [CheckedSpec]
theorem terminal_path {L : Log} {q : ByteArray} (hc : Trial.Entry.Opening.Trace.Route.Chain L q) : Path L 54 q := by
  induction hc with
  | start h v => exact .seed h v
  | next _ h s ih => exact .next ih h s
def Quiet (L : Log) (q : ByteArray) : Prop :=
  ∀ a I, ¬ IsNode4 (L ++ [(q,a)]) L.length I
theorem quiet_of_path {L : Log} {q : ByteArray} {tag : UInt8}
    (clean : ¬ FullBad L) (path : Path L tag q) (other : tag ≠ 50) : Quiet L q := by
  intro a I hi
  obtain ⟨x,_,found,p⟩ := transcript_path hi le_rfl
  simp only [List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero,
    Option.some.injEq,Prod.mk.injEq] at found
  exact other (path.unique clean (found.1.symm ▸ p))
theorem exclusive {L : Log} (clean : ¬ FullBad L) (q : ByteArray) :
    Machine.Quiet L q ∨ Quiet L q := by
  classical
  by_cases h : Machine.Quiet L q
  · exact .inl h
  unfold Machine.Quiet at h
  push Not at h
  obtain ⟨a,I,hi⟩ := h
  obtain ⟨x,_,found,p⟩ := transcript_path hi le_rfl
  simp only [List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero,
    Option.some.injEq,Prod.mk.injEq] at found
  exact .inr (quiet_of_path clean (tag := 2) (found.1.symm ▸ p) (by decide))
theorem quiet_short (L : Log) (q : ByteArray) (short : q.size < 32) : Quiet L q := by
  intro a I hi
  obtain ⟨q',_,he,hge⟩ := isNode4_query_ge32 hi
  simp only [List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero,
    Option.some.injEq,Prod.mk.injEq] at he
  rw [← he.1] at hge
  exact Nat.not_le.mpr short hge
theorem quiet_odd (L : Log) (q : ByteArray) (odd : q.size % 2 = 1) : Quiet L q := by
  intro a I hi
  obtain ⟨q',_,he,_,even⟩ := isNode4_query_even hi
  simp only [List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero,
    Option.some.injEq,Prod.mk.injEq] at he
  rw [← he.1,odd] at even
  contradiction
theorem quiet_terminal {L : Log} (hf : ¬ FullBad L) {q : ByteArray}
    (chain : Trial.Entry.Opening.Trace.Route.Chain L q) : Quiet L q :=
  quiet_of_path hf (terminal_path chain) (by decide)
theorem quiet_first (q : ByteArray) : Quiet [] q := by
  intro a I hi
  obtain ⟨_,_,_,p⟩ := transcript_path hi le_rfl
  cases p with
  | seed h _ | next _ h _ => simp at h
theorem no_charge {L : Log} {q : ByteArray} (hf : ¬ FullBad L)
    (fresh : q ∉ L.map Prod.fst) (quiet : Quiet L q) :
    ∑ a : Digest, clean jointPotential (L ++ [(q,a)]) ≤ jointPotential L * 2^256 := by
  calc
    _ ≤ ∑ _ : Digest, jointPotential L := by
      refine Finset.sum_le_sum fun a _ => ?_
      unfold clean
      split
      · exact zero_le
      next good =>
        have hb := not_fullBad4_of_not_fullBad good
        unfold jointPotential Transcript.potential
        rw [ite_eq_right hb,ite_eq_right (not_fullBad4_of_not_fullBad hf)]
        split_ifs with h
        · have step := Transcript.sumT4_good terminalFormat h.1 h.2 hb fresh
          have last := Transcript.term4_of_not_node terminalFormat h.1 h.2 (L := L ++ [(q,a)]) (j := L.length)
            (fun ⟨n,hn⟩ => quiet a n hn)
          rw [last,add_zero] at step
          exact le_trans le_self_add (le_of_eq step)
        · exact le_rfl
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,fintype_card_digest,nsmul_eq_mul,
        Nat.cast_pow,Nat.cast_ofNat,mul_comm]
def TerminalSeparate (f : Log → ℝ≥0) : Prop :=
  ∀ L q, L.length < logCap → ¬ FullBad L → f L < 1 → q ∉ L.map Prod.fst →
    ¬ Quiet L q → ∑ a : Digest, clean f (L ++ [(q,a)]) ≤ f L * 2^256
def combined (f : Log → ℝ≥0) (L : Log) := f L + jointPotential L
theorem combine {f : Log → ℝ≥0} (law : MaskLaw f) (sep : TerminalSeparate f) :
    MaskLaw (combined f) where
  empty := by rw [combined,law.empty,jointPotential_empty,zero_add]
  step := by
    intro L q hl hf small fresh
    have left : f L < 1 := lt_of_le_of_lt le_self_add small
    have right : jointPotential L < 1 := lt_of_le_of_lt le_add_self small
    have eq (M : Log) : clean (combined f) M = clean f M + clean jointPotential M := by
      unfold clean combined; split <;> simp
    simp_rw [eq]
    rw [Finset.sum_add_distrib,combined]
    by_cases quiet : Quiet L q
    · refine (add_le_add (law.step L q hl hf left fresh) (no_charge hf fresh quiet)).trans ?_
      rw [← add_mul,add_right_comm]
    · have old := (exclusive hf q).resolve_right quiet
      have step := jointPotential_step L q hl (not_fullBad4_of_not_fullBad hf) right fresh
      have price : ∑ a : Digest, clean jointPotential (L ++ [(q,a)]) ≤
          (jointPotential L + maskRate L) * 2^256 := by
        refine le_trans (Finset.sum_le_sum fun a _ => ?_) (step.trans
          (mul_le_mul_of_nonneg_right (add_le_add le_rfl (mask_min L)) zero_le))
        unfold clean; split
        · exact zero_le
        · exact le_rfl
      rw [ite_eq_left old,add_assoc,add_mul]
      exact add_le_add (sep L q hl hf left fresh quiet) price
end
end Packed674.ChildForest76
end
end
section
section
namespace Packed674.ChildForest76
open RecursionFast Lvm6 Lvm6.Inner4Ary Packed674.Unified
set_option autoImplicit false
set_option maxHeartbeats 1500000
theorem header_read (p : Proof) (sz : headerBytes ≤ p.size) (i : ℕ) (bound : i+32 ≤ headerBytes) :
    readDigestAt (p.extract 0 headerBytes) i = readDigestAt p i := by
  apply Vector.ext
  intro k hk
  have limit : i + k < min headerBytes p.data.size - 0 := by
    change headerBytes ≤ p.data.size at sz
    omega
  simp only [readDigestAt,Vector.getElem_ofFn,ByteArray.data_extract,Array.getD_eq_getD_getElem?,
    Array.getElem?_extract,limit,↓reduceIte,Nat.zero_add]
theorem seed_valid {π : Proof} {h : Header} (read : parse π = some h)
    (valid : h.wire.size = 161872) :
    ValidSeedHdr4 (transcriptHeader h) 0 (nodeHeader h,treeHeader h) := by
  unfold parse at read
  split_ifs at read with bad
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, not_or, not_not] at bad
  cases Option.some.inj read
  change π.size = 161872 at valid
  have sz : headerBytes ≤ π.size := by rw [valid]; decide
  have bound : 7 < min headerBytes π.data.size - 0 := by
    change headerBytes ≤ π.data.size at sz
    have : headerBytes = 952 := rfl
    omega
  refine ⟨?_,?_,rfl,?_⟩
  · have eq : (π.extract 0 8).data.getD 7 0 = 50 := by rw [bad.2]; decide
    have b : 7 < min 8 π.data.size - 0 := by
      change headerBytes ≤ π.data.size at sz
      have : headerBytes = 952 := rfl
      omega
    simpa only [transcriptHeader,ByteArray.data_extract,Array.getD_eq_getD_getElem?,
      Array.getElem?_extract,b,bound,↓reduceIte] using eq
  · simp only [transcriptHeader,ByteArray.size_extract,min_eq_left sz,Nat.sub_zero]
  · simp only [seedPair,transcriptHeader,nodeHeader,treeHeader,ByteArray.extract_extract,
      Nat.zero_add,min_eq_left (by decide : 920 ≤ headerBytes),
      header_read π sz 72 (by decide),header_read π sz 104 (by decide),
      header_read π sz 136 (by decide),header_read π sz 168 (by decide)]
end Packed674.ChildForest76
section ScopeUnifiedSimulation
namespace Packed674.ChildForest76
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 60000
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
open Lvm6.V (Val replay replayP tt keepPs addPs)
open Transcript (digestBytes_size win_digestBytes_append find_index_of_find?_some idx_lt_of_inWins4)
theorem recovery_at [CheckedSpec] (guard : guardInner4All = true) {L : Log} (hb : ¬ FullBad4 L) (small : jointPotential L < 1)
    (vk : Digest) (π : Proof) : ExtractChild76.Goal vk π L := by
  classical
  intro h read same _key valid ns det run _off _caps _sources
  subst π
  obtain ⟨hSL,hSP,_,_⟩ := guardInner4All_ok guard
  have low : Transcript.sumT4 terminalFormat hSL hSP L < 1 := by
    unfold jointPotential Transcript.potential at small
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
    Transcript.IsNode4.seed (idx_lt_of_inWins4 hb hi hj win) hi hj sz seed
  let start : NS4 := ⟨Unified.headerBytes,ByteArray.empty,a1,[],[],[]⟩
  have walk : (walk4 h.wire Trial.Replay.cfg.shape.levels ExtractChild76.schedule start
      (fun s => .ret (decide (s = ns)))).runLog L = some true := by
    unfold start
    rw [all]; simp [OProg.runLog]
  have aligned : openBufAlignedAux4 ExtractChild76.schedule true = true := by decide +kernel
  obtain ⟨nsFin,mid,eq,vals,buf,simulate⟩ :=
    Transcript.walk4_walkSim (fmt := terminalFormat) (b := 0) (x := x) hb h.wire Trial.Replay.cfg.shape.levels
      (fun l hl => by simp [Trial.Replay.cfg,Trial.Config.shape] at hl; rcases hl with rfl | rfl <;> decide)
      ExtractChild76.schedule true start _ aligned (fun _ => rfl) walk
  simp only [OProg.runLog,Option.some.injEq,decide_eq_true_eq] at eq
  subst nsFin
  have replayed : replay (argument 0 x) (valsOfNV4 h.wire ns.acc) = true := by
    rw [argument,← runVF4_eq_replay (Trial.Entry.Child76.Refine.twin hSL hSP x.1 x.2)]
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
  have init : Transcript.WalkSim4W terminalFormat L h.wire 0 x start (ExtractChild76.schedule.flatMap rdWidths4Item) mid := ⟨{
    j := j, s := ⟨argument 0 x,[],[]⟩, h_cur := [], p_cur := argument 0 x,
    rds := [], capBytes := [], hNode := root, hj := ⟨_,hj⟩,
    hOpens := Relation.ReflTransGen.refl, hRds := rfl, hRdsLen := fun _ h => (by cases h),
    hWidths := rfl, hCapsLen := rfl, hCommits := rfl, hCapEq := fun _ h => (by simp [start] at h),
    hEvAcc := List.Forall₂.nil, hReplay := trace }⟩
  obtain ⟨last⟩ := simulate init
  have done := Transcript.rds_nil_of_buf_zero last buf
  have rep := last.hReplay
  rw [done] at rep
  simp only [List.map_nil,List.nil_append] at rep
  cases terminal : last.p_cur with
  | ret ok =>
    rw [terminal] at rep
    simp only [Lvm6.V.replayP,Option.some.injEq,Prod.mk.injEq] at rep
    obtain ⟨rfl,_⟩ := rep
    have result := Transcript.of_return terminalFormat hSL hSP hb low last.hNode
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
end Packed674.ChildForest76
end ScopeUnifiedSimulation
end
section
namespace Packed674.Opening76Domain
open RecursionFast RecursionFast.PaperTheorem Lvm Lvm.FS Lvm.Bip Lvm.T Lvm.X Lvm6 Lvm6.UnifiedPot
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Whir4Ext
open CombinedCert Lvm.Nb Finset
open Machine (clean Quiet withDomain quiet_first joint_small variable_bound LoadBudget joint_arithmetic joint_release_arithmetic)
open Opening76Bank Opening76Ledger
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
set_option exponentiation.threshold 1024
set_option linter.constructorNameAsVariable false
local notation "N" => ((2 : ℝ≥0)^256)
open Machine (merkle_plan)
open Lvm6.Balanced.Table
attribute [local irreducible] keys maskLimit
open _root_.Trial.Entry.Opening.Trace
open Machine (selectTest chooseTest Dispatch schedule)
variable {L : Log} {q : ByteArray}
theorem unchained_skip (f : Dispatch) (h : ¬ Route.Chain L q) (a : Digest) :
    (schedule (Route.dispatch f)).issue L q a = .done false := by
  change (selectTest (Route.dispatch f) L q).run a = _
  unfold selectTest chooseTest
  split_ifs with hq ex
  · have eq := ex.choose_spec
    simp only [Route.dispatch,ite_eq_right h] at eq
    rw [eq]; rfl
  · rfl
  · rfl
theorem unchained_plans (e : Events) (ne : L ≠ []) (h : ¬ Route.Chain L q) (long : 32 ≤ q.size) :
    ∑ d : Digest, Plans.value (plans e) (L ++ [(q,d)]) = Plans.value (plans e) L * 2^256 := by
  have hk : q ∉ keys := fun hk => by have := key_length hk; omega
  have step (u : Assignment keys) : ∑ d : Digest, Plans.funds (plans e) u (L ++ [(q,d)]) =
      Plans.funds (plans e) u L * 2^256 := by
    unfold Plans.funds
    rw [sum_comm,sum_mul]
    apply sum_congr rfl
    intro i _
    exact merkle_plan _ (unchained_skip (issue e u i) h) ne
  unfold Plans.value
  simp only [complete_other L _ _ hk]
  rw [← sum_div,sum_comm]
  simp only [step,← sum_mul,mul_div_right_comm]
attribute [local irreducible] plans Plans.value bindingCost risk14
variable [ChildForest76.CheckedSpec]
theorem terminal_separate (e : Events) {retro : Log → Prop} (hr : RetroLaw retro) :
    ChildForest76.TerminalSeparate (potential (Plans.value (plans e)) (bindingCost retro)) := by
    intro L q hl hb hs hf active
    have ne : L ≠ [] := by rintro rfl; exact active (ChildForest76.quiet_first q)
    have long : 32 ≤ q.size := le_of_not_gt (fun h => active (ChildForest76.quiet_short L q h))
    have noChain : ¬ Route.Chain L q := fun h => active (ChildForest76.quiet_terminal hb h)
    have none : classify q = none := by
      by_contra h
      exact active (ChildForest76.quiet_odd L q (by rcases merkle_size h with t|t|t <;> rw [t] <;> decide))
    have hc : bindingCost retro L < 1 := lt_of_le_of_lt le_add_self hs
    have mean : ∑ d : Digest, risk14 (L ++ [(q,d)]) = risk14 L * 2^256 := by
      rw [← step L q hf,mul_comm _ ((2:ℝ≥0)^256),mul_inv_cancel_left₀ (by positivity)]
    have flat : ∑ _ : Digest, (3 / 2^528 : ℝ≥0) = (3 / 2^528 : ℝ≥0) * 2^256 := by
      rw [sum_const,card_univ,fintype_card_digest,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_comm]
    apply le_trans (b := ∑ d : Digest, (Plans.value (plans e) (L ++ [(q,d)]) +
      risk14 (L ++ [(q,d)]) + 3 / 2^528 + bindingCost retro (L ++ [(q,d)])))
    · apply sum_le_sum
      intro d _
      unfold clean
      split
      · exact zero_le
      · simp [potential,withDomain]
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,mean,flat]
    rw [unchained_plans e ne noChain long]
    have cost := binding_step hr hl hb hc hf
    rw [jointUnits_none L none,Nat.cast_zero,zero_mul,add_zero] at cost
    rw [potential,withDomain,ite_eq_right ne,ite_eq_right ne,add_mul,add_mul,add_mul]
    exact add_le_add le_rfl cost
theorem combined_law (price : ListPrice) (e : Events) :
    MaskLaw (ChildForest76.combined (total e)) :=
  ChildForest76.combine (priced price e) (terminal_separate e (retro_law _))
theorem secure_both (price : ListPrice) (e : Events)
    {R : Digest → Wit → Prop} {V : Digest → Proof → OProg Bool}
    {E : Digest → Proof → Log → Option Wit} {qV : Nat}
    (cap : ∀ H c π, ((V c π).queries H).length ≤ qV)
    (extract : ∀ L c π, L.length ≤ logCap → ¬ BadOff L → ¬ FullBad L →
      μI_inner4 L < 1 → ChildForest76.jointPotential L < 1 → (L ≠ [] → Many e L) →
      (V c π).runLog L = some true → ∃ w, E c π L = some w ∧ R c w) :
    KS R V E ((2 : ℝ≥0)⁻¹ ^ 128) qV := by
  refine variable_ks (Machine.load_budget (off := _root_.Trial.Entry.Opening.Trace.Late.Bad) small) (combined_law price e) cap ?_
  intro L c π len no low acc
  obtain ⟨legacy,late⟩ := not_or.mp no
  obtain ⟨clean,both,inner⟩ := Machine.joint_small low
  have child : ChildForest76.jointPotential L < 1 := lt_of_le_of_lt le_add_self both
  exact extract L c π len legacy clean inner child (fun ne => many ne len late (by
    unfold Machine.joint at low ⊢
    rw [ite_eq_right clean] at low ⊢
    exact lt_of_le_of_lt (add_le_add le_self_add le_rfl) low)) acc
end
end Packed674.Opening76Domain
end
end
