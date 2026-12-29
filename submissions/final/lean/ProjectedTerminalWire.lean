import ProjectedTerminalWeights
import ProjectedShort
import ProjectedReplay
namespace Lvm6.ProjectedTerminalWire
open RecursionFast Lvm Lvm.FS ProjectedTranscript ProjectedParser ProjectedTerminal
open LeanVM.Parameters LeanVM.Protocol.Verifier Lvm6.V
open Lvm6.Subfield32.Fast (smpOKF smpOKF_eq)
open Lvm6.Whir (gv)
open Lvm.Replay (bl)
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
def headerBytes (s:Samples):ByteArray :=
  ⟨(s.root.toList ++ enc64 0 ++ s.values).toArray⟩
def draws (s:Samples):List Digest:=(s.replies.drop 1).take 160
def values (s:Samples):List FE2:=(draws s).map fe2OfAns
def readNV:ℕ→ℕ→List NV
  | 0,_ => []
  | k+1,off => .rd off 16 :: readNV k (off+16)
def readPairs (π:ByteArray):ℕ→ℕ→List FE2
  | 0,_ => []
  | k+1,off => fe2At π off :: readPairs π k (off+16)
def answers (s:Samples):=readPairs (headerBytes s) 80 40
def tape (s:Samples):List NV :=
  .cap 22 32 :: .draw (s.replies.getD 0 default) :: .rd 32 8 ::
    ((draws s).map NV.draw ++ (readNV 80 40 ++ [.draw s.binding]))
theorem reads (π:ByteArray) (k off:ℕ) (tail:List NV) :
    fE2Reads k π (readNV k off ++ tail)=some (readPairs π k off,tail):=by
  induction k generalizing off with
  | zero => rfl
  | succ k ih =>
    rw [readNV,List.cons_append,fE2Reads,VF.bind]
    simp only [fReadF,fRead,Option.map_some,Option.bind_some,VF.bind,ih,VF.pure,
      decRd,ite_true,readPairs]
theorem drawRun (π:ByteArray) (ds:List Digest) (tail:List NV) :
    fDraws ds.length π (ds.map NV.draw ++ tail)=some (ds.map fe2OfAns,tail):=by
  induction ds with
  | nil => rfl
  | cons a ds ih =>
    simp only [List.length_cons,List.map_cons,List.cons_append,fDraws,fDraw1,VF.bind,
      fSample,VF.pure,Option.bind_some,ih]
theorem full_gate (a:Digest):powOK6T (2 ^ 64) a=true:=by
  rw [powOK6T,decide_eq_true_iff]
  exact (powLane a).toNat_lt
theorem groupRun (π:ByteArray) (T:ℕ) (hT : ∀ a,powOK6T T a=true)
    (k:ℕ) {ds:List Digest} (hn:ds.length=k+1) (tail:List NV) :
    fGrpT T k π (.rd 32 8 :: (ds.map NV.draw ++ tail)) =
      some (ds.map fe2OfAns,tail):=by
  cases ds with
  | nil => simp at hn
  | cons a rest =>
    have hr:rest.length=k:=Nat.succ.inj hn
    have hr':=drawRun π rest tail
    rw [hr] at hr'
    simp only [List.map_cons,List.cons_append,fGrpT,fE2SampleT,VF.bind,fRead,fSample,
      Option.bind_some,VF.guard,hT,ite_true,VF.pure,hr']
theorem readPairs_len (π:ByteArray) (n off:ℕ):(readPairs π n off).length=n:=by
  induction n generalizing off with
  | zero => rfl
  | succ n ih => rw [readPairs,List.length_cons,ih]
theorem answers_len (s:Samples):(answers s).length=80:=readPairs_len _ _ _
theorem readPairs_get (π:ByteArray) {i n:ℕ} (hi:i < n) (off:ℕ) :
    (readPairs π n off).getD i 0=fe2At π (off + 16 * i):=by
  induction n generalizing off i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [readPairs,List.getD_cons_succ,ih (Nat.lt_of_succ_lt_succ hi),Nat.mul_succ]
      congr 1
      omega
theorem answer_decode (s:Samples) {i:ℕ} (hi:i < 80) :
    FE2.toE2 ((answers s).getD i 0) =
      e2OfE (eOfBytes ((s.values.drop (16*i)).take 16)):=by
  rw [answers,readPairs_get _ hi,← e2OfE_read16]
  have hx:bl (headerBytes s)=s.root.toList ++ enc64 0 ++ s.values:=by
    simp [headerBytes,bl]
  rw [hx,← List.drop_drop,List.drop_left' (by simp:(s.root.toList ++ enc64 0).length=40)]
theorem draws_len {s:Samples} (h:xiOK s.replies=true):(draws s).length=160:=by
  have hl:s.replies.length=162:=eq_of_beq (Bool.and_eq_true _ _ |>.mp h).1
  rw [draws,List.length_take,List.length_drop,hl]
  rfl
theorem runHeader {s:Samples} (h:xiOK s.replies=true)
    (ha:smpOKF (values s)=true) (tail:List NV) :
    fastHeader (headerBytes s) (tape s ++ tail)=some ((values s,answers s),tail):=by
  have hg:=groupRun (headerBytes s) _ full_gate 159 (draws_len h)
    (readNV 80 40 ++ .draw s.binding :: tail)
  change _=some (values s,_) at hg
  simp only [tape,List.cons_append,List.append_assoc,List.nil_append,fastHeader,
    VF.bind,fCommit,and_self,ite_true,Option.bind_some,fSep,fSample,VF.pure,hg,
    VF.guard,ha,reads,answers]
theorem limb_eq (d:Digest) (i:Fin 3) :
    limb64 d i.val=kToNat ((chalOf d).limb i):=by
  rw [Lvm6.chalOf_limb,ProjectedShort.limb_le]
  rfl
theorem sample_imaginary {d:Digest} (h:limb64 d 1≠0) :
    (fe2OfAns d).im≠0:=by
  apply (Subfield32.Fast.toE2_im_ne_zero _).mp
  rw [← e2OfE_chal]
  intro he
  apply h
  rw [show limb64 d 1=kToNat ((chalOf d).limb 1) from limb_eq d 1]
  change (chalOf d).limb 1=0 at he
  rw [he]
  rfl
theorem passed_refusal {s:Samples} (h:xiOK s.replies=true) :
    smpOKF (values s)=true:=by
  apply List.all_eq_true.mpr
  intro i hi
  have hi':i < 80:=List.mem_range.mp hi
  have hall:=(Bool.and_eq_true _ _ |>.mp h).2
  have ht:=List.all_eq_true.mp hall i hi
  cases hd:s.replies[1+2*i]? with
  | none => simp [hd] at ht
  | some d =>
    simp only [hd,bne_iff_ne] at ht
    have hv:(values s)[2*i]? = some (fe2OfAns d):=by
      rw [values,List.getElem?_map,draws,List.getElem?_take_of_lt (by omega:2*i < 160),
        List.getElem?_drop,hd]
      rfl
    rw [decide_eq_true_iff,List.getD_eq_getElem?_getD,hv]
    exact sample_imaginary ht
theorem bind_last (H:ByteArray→Digest) (ps:List Bytes) (d:Digest) :
    (runChain H ps d).1.getLastD d=(runChain H ps d).2:=by
  induction ps generalizing d with
  | nil => rfl
  | cons p ps ih =>
    rw [runChain]
    change (_ :: _).getLastD d=_
    rw [List.getLastD_cons]
    exact ih _
theorem sample_binding {r:CompactB.Reader} {d:Digest} {H:ByteArray→Digest} {s:Samples}
    (h:(readSamples r d).run H=some s):s.replies.getLastD d=s.binding:=by
  obtain ⟨-,-,-,he,-⟩:=samples_spec h
  have hl:=bind_last H (terminalPayloads s.root s.values) d
  rw [← he] at hl
  exact hl
theorem sample_run {r:CompactB.Reader} {d:Digest} {H:ByteArray→Digest} {s:Samples}
    (h:(readSamples r d).run H=some s) (tail:List NV) :
    fastHeader (headerBytes s) (tape s ++ tail)=some ((values s,answers s),tail):=by
  have ht:=(samples_spec h).2.2.2.2
  exact runHeader ht (passed_refusal ht) tail
def replies (s:Samples):List E2 × List E2 :=
  ((values s).map FE2.toE2,(answers s).map FE2.toE2)
theorem replay_header {s:Samples} (hx:xiOK s.replies=true) (tail:List NV) :
    replayP ProjectedTerminal.header ((tape s ++ tail).map (NV.val (headerBytes s))) =
      some (replies s,tail.map (NV.val (headerBytes s))):=by
  have hu:=fastHeader_eq (headerBytes s) (tape s ++ tail)
  rw [runHeader hx (passed_refusal hx) tail] at hu
  generalize replayP _ _=r at hu ⊢
  cases hu with
  | some h =>
    exact congrArg some (Prod.ext h.1.1.symm h.2)
theorem rust_end {L:Log} {d f:Digest} {ps:List Bytes} {is:List (Fin L.length)}
    (ht:rustTrace L d ps is f):(ProjectedParser.answers L is).getLastD d=f:=by
  induction ps generalizing d is with
  | nil =>
    cases is with
    | nil => exact ht
    | cons => exact False.elim ht
  | cons p ps ih =>
    cases is with
    | nil => exact False.elim ht
    | cons i is =>
      rw [rustTrace] at ht
      rw [ProjectedParser.answers,List.map_cons,List.getLastD_cons]
      exact ih ht.2
theorem logged_end {L:Log} {r:CompactB.Reader} {d:Digest} {s:Samples}
    (h:SampleLog L d r s):s.replies.getLastD d=s.binding:=by
  obtain ⟨is,ht,he⟩:=h.tape
  rw [he]
  exact rust_end ht
theorem logged_header {L:Log} {r:CompactB.Reader} {d:Digest} {s:Samples}
    (h:SampleLog L d r s) (tail:List NV) :
    replayP ProjectedTerminal.header ((tape s ++ tail).map (NV.val (headerBytes s))) =
      some (replies s,tail.map (NV.val (headerBytes s))):=replay_header h.checked tail
open LeanVM.Protocol.Compile (Ev commits)
open Lvm6.Whir.PQ Lvm6.Subfield32.Deployed
open Lvm6.Whir.PQ.BLD (bFmt)
open Lvm6.Whir (ASpecFam chalE2T)
open Lvm6.Params17BS
noncomputable section
def word (h:List Ev):=(CNPD2.V2 bFmt).word (commits h)
def wireBad (s:Samples) (h:List Ev) (a:WireRows) (ys:ℕ→FE2) (j:ℕ) :=
  terminalBad (word h) (gv (replies s).1) (replies s).2 a ys j
def program (p:Parsed) (a:WireRows) (ys:ℕ→FE2) (j:ℕ) :=
  let z:=readProjected (carryPair p.second.carry.draw)
  finPQP chalE2T (CNPD2.V2 bFmt) (weight (combine (wireTables a j) z))
    (batch (wireValues ys j) z) (gv (replies p.samples).1) (replies p.samples).2
theorem wireBad_bound (s:Samples) (h:List Ev) (a:WireRows) (ys:ℕ→FE2)
    (j:ℕ) (hj:j≤15):2048 * (wireBad s h a ys j).card≤1840 * 2 ^ 128 :=
  terminalBad_bound _ _ _ a ys j hj
variable {L:Log} {pub:Public} {prev:Digest} {front:Bytes} {p:Parsed}
theorem wire_gate (hc:CoreLog L pub prev front p) :
    kToNat (kOfBytes p.second.carry.draw.toList) < cutoff 15:=by
  obtain ⟨d,r,-,-,ho⟩:=hc.stage
  rw [ProjectedShort.limb_le,carry_cutoffs.2]
  exact lt_of_lt_of_le ho.last.gate (by decide +kernel)
theorem wire_twin (hc:CoreLog L pub prev front p) (a:WireRows) (ys:ℕ→FE2) (j:ℕ) :
    TwinF id (program p a ys j)
      (terminalVerifier a ys (carryPair p.second.carry.draw) j
        (values p.samples) (answers p.samples)):=by
  obtain ⟨d,r,-,hs,-⟩:=hc.stage
  exact terminalVerifier_eq a ys _ j _ _ (passed_refusal hs.checked)
theorem wire_readout (hc:CoreLog L pub prev front p) (a:WireRows) (ys:ℕ→FE2)
    (j Nl:ℕ) (h₀:List Ev) (hh:headerPost (replies p.samples) h₀)
    (hb:p.second.carry.draw∉wireBad p.samples h₀ a ys j) :
    Nonempty (ASpecFam (program p a ys j)
      (fun h => commits h=commits h₀∧h.length=Nl)
      (fun ok h => ok=true→frozen bFmt (word h₀) h ∧
        Readout (word h₀) (gv (replies p.samples).1) (replies p.samples).2 a ys j Nl h)
      εIB_enn):=by
  obtain ⟨spec⟩:=readout_spec (word h₀) (gv (replies p.samples).1) (replies p.samples).2
    a ys j Nl p.second.carry.draw (wire_gate hc) hb
  refine ⟨spec.mono ?_ (fun _ _ h => h) le_rfl⟩
  intro h he
  rw [he.1]
  obtain ⟨W,hW⟩:=hh.1.2
  exact ⟨hh.1.1,⟨32,W,hW⟩,he.2,rfl,hh.2.2.2.2⟩
end
theorem pass_gate {ds:List Digest} {i bits:ℕ} (h:atGate ds i bits=true) :
    ∃ d,ds[i]? = some d∧powOK6T (2 ^ (64-bits)) d=true:=by
  unfold atGate at h
  split at h
  · contradiction
  · rename_i d hd
    refine ⟨d,hd,?_⟩
    rw [powOK6T_iff,powOKT,← limb_eq]
    exact of_decide_eq_true h
theorem tail_gates {ds:List Digest} (h:tailPass ds=true) :
    ds.length=112 ∧
    (∀ i < 12,∃ d,ds[i]? = some d∧powOK6T (2^62) d=true) ∧
    (∃ d,ds[12]? = some d∧powOK6T (2^59) d=true∧(fe2OfAns d).im≠0) ∧
    (∃ d,ds[13]? = some d∧powOK6T (2^60) d=true) ∧
    (∃ d,ds[110]? = some d∧powOK6T (2^49) d=true):=by
  simp only [tailPass,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hl,hi⟩,hh⟩,hne⟩,hg⟩,ht⟩:=h
  obtain ⟨d,hd,hp⟩:=pass_gate hh
  simp only [hd,Option.any_some,bne_iff_ne] at hne
  exact ⟨hl,fun i hlt => pass_gate (List.all_eq_true.mp hi i (List.mem_range.mpr hlt)),
    ⟨d,hd,hp,sample_imaginary hne⟩,pass_gate hg,pass_gate ht⟩
noncomputable section
def tailDraws (ds:List Digest):Fin 2→E2 :=
  gv ((ds.drop 110).map ProjectedSampling.low)
private theorem digits (x y:E2) :
    (((List.range 5).map (fun i => Whir.e2Nat x / (2^22)^i % (2^22))) ++
      ((List.range 5).map (fun i => Whir.e2Nat y / (2^22)^i % (2^22)))).take 9 =
    List.ofFn (fun i:Fin 9 =>
      (Whir.posE2 22 5 2 9 (by decide) (by decide) (gv [x,y]) i).val):=by
  rfl
theorem terminal_positions {ds:List Digest} (hl:ds.length=112) :
    terminalPos ds =
      List.ofFn (fun i:Fin 9 => ((CNPD2.V2 bFmt).pos (tailDraws ds) i).val):=by
  have hx:(ds.drop 110).length=2:=by rw [List.length_drop,hl]
  obtain ⟨d₀,d₁,he⟩:=List.length_eq_two.mp hx
  have hi (d:Digest):indexAt .outer d =
      fun i => Whir.e2Nat (ProjectedSampling.low d) / (2^22)^i % (2^22) :=
    funext (ProjectedShort.index_eq .outer d)
  simp only [terminalPos,positions,tailDraws,he,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,List.map_cons,List.map_nil,hi]
  exact digits _ _
theorem tail_positions {L:Log} {r:CompactB.Reader} {d cap:Digest}
    {ds:List Digest} {rows:List CompactB.Prefix} (ht:TailLog L r d ds)
    (hp:FinalPaths L ds cap rows) :
    rows.map CompactB.Prefix.position =
      List.ofFn (fun i:Fin 9 => ((CNPD2.V2 bFmt).pos (tailDraws ds) i).val) :=
  hp.indices.trans (terminal_positions (tail_gates ht.passes).1)
end
def responses (k off:ℕ):List NV :=
  (List.range k).map fun i => .rd (off + 8*i) 8
def rounds:ℕ→List Digest→List NV
  | _,[] => []
  | off,d::ds => .rd off 16 :: .rd (off+16) 16 :: .rd (off+32) 8 :: .draw d ::
      rounds (off+40) ds
def quotientTape (ds:List Digest):List NV :=
  rounds 8 (ds.take 12) ++ readNV 16 488 ++
    [.rd 744 8,.draw (ds.getD 12 default)] ++ readNV 15 752 ++
    [.rd 992 8] ++ ((ds.drop 13).take 96).map NV.draw ++ responses 128 1000
def suffixBytes (o:Opening):ByteArray :=
  ⟨((tailPayloads o.core.suffix).flatten ++
    o.terminalRows.flatMap fun p => p.row.data.toList).toArray⟩
def suffixTape (o:Opening):List NV :=
  quotientTape o.terminalDraws ++
    [.draw (o.terminalDraws.getD 109 default),.rd 2024 8] ++
    (o.terminalDraws.drop 110).map NV.draw ++
    [.rows 2 (o.terminalRows.map CompactB.Prefix.position) 32 32 256
      ((List.range 9).map fun i => 2032 + 256*i)]
def verifySuffix (o:Opening) (a:WireRows) (ys:ℕ→FE2) (j:ℕ) :=
  terminalVerifier a ys (carryPair o.core.second.carry.draw) j
    (values o.core.samples) (answers o.core.samples) (suffixBytes o) (suffixTape o)
def check (o:Opening) (a:WireRows) (ys:ℕ→FE2) (j:ℕ):Bool :=
  match verifySuffix o a ys j with
  | some (true,[]) => true
  | _ => false
theorem check_success (o:Opening) (a:WireRows) (ys:ℕ→FE2) (j:ℕ) :
    check o a ys j=true↔verifySuffix o a ys j=some (true,[]):=by
  unfold check
  cases verifySuffix o a ys j with
  | none => simp
  | some x =>
    rcases x with ⟨b,tr⟩
    cases b <;> cases tr <;> simp
variable {L:Log} {pub:Public} {prev:Digest} {o:Opening} {packet:ByteArray}
theorem check_replay (h:ParsedLog L pub prev packet o)
    (a:WireRows) (ys:ℕ→FE2) (j:ℕ) :
    check o a ys j=true↔replayP (program o.core a ys j)
      ((suffixTape o).map (NV.val (suffixBytes o)))=some (true,[]):=by
  have hu:=wire_twin h.core a ys j (suffixBytes o) (suffixTape o)
  rw [check_success,verifySuffix]
  generalize terminalVerifier _ _ _ _ _ _ _ _=f at hu ⊢
  generalize replayP _ _=v at hu ⊢
  cases hu with
  | none => simp
  | @some x y hxy =>
    rcases x with ⟨b,tr⟩
    rcases y with ⟨b',tr'⟩
    change b=b'∧tr'=tr.map (NV.val (suffixBytes o)) at hxy
    obtain ⟨rfl,rfl⟩:=hxy
    simp
theorem reads_length (k off:ℕ):(readNV k off).length=k:=by
  induction k generalizing off with
  | zero => rfl
  | succ k ih => rw [readNV,List.length_cons,ih]
theorem rounds_length (ds:List Digest) (off:ℕ) :
    (rounds off ds).length=4 * ds.length:=by
  induction ds generalizing off with
  | nil => rfl
  | cons d ds ih =>
    simp only [rounds,List.length_cons,ih]
    omega
theorem quotient_length {ds:List Digest} (hd:ds.length=112) :
    (quotientTape ds).length=306:=by
  simp only [quotientTape,List.length_append,rounds_length,List.length_take,List.length_drop,
    hd,reads_length,List.length_map,List.length_cons,List.length_nil,responses,List.length_range]
  rfl
theorem suffix_shape (h:ParsedLog L pub prev packet o) :
    (suffixTape o).take 306=quotientTape o.terminalDraws ∧
    (suffixTape o).length=311:=by
  have hd:=(tail_gates h.terminal.passes).1
  have hn:=quotient_length hd
  constructor
  · simp only [suffixTape,List.append_assoc]
    exact List.take_left' hn
  · rw [suffixTape,List.length_append,List.length_append,List.length_append,hn,
      List.length_map,List.length_drop,hd]
    rfl
theorem payload_length (r:CompactB.Reader):(tailPayloads r).flatten.length=2032:=by
  have hv : ∀ ps:List Bytes,(ps.map (fun p => 32+p.length)).sum =
      32*ps.length + ps.flatten.length:=by
    intro ps
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      rw [List.map_cons,List.sum_cons,ih,List.length_cons,List.flatten_cons,List.length_append]
      omega
  have hs:=hv (tailPayloads r)
  rw [tail_lengths,tail_count] at hs
  have hc:continuationLengths.sum=5616:=by decide +kernel
  omega
private theorem blocks (ps:List CompactB.Prefix) (h : ∀ p∈ps,p.row.size=256) :
    (List.range ps.length).map (fun i =>
      (((ps.flatMap fun p => p.row.data.toList).drop (256*i)).take 256)) =
    ps.map (fun p => p.row.data.toList):=by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have hp:p.row.data.toList.length=256:=by
      rw [Array.length_toList]
      exact h p (by simp)
    have ht:=ih (fun x hx => h x (List.mem_cons_of_mem p hx))
    rw [List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_cons,
      List.flatMap_cons,List.map_map,Nat.mul_zero,List.drop_zero,List.take_left' hp]
    apply congrArg (List.cons _)
    simp only [Function.comp_def,Nat.mul_succ,Nat.add_comm _ 256,← List.drop_drop,
      List.drop_left' hp]
    exact ht
theorem decoded_rows (h:ParsedLog L pub prev packet o) :
    (List.range 9).map (fun i => ((bl (suffixBytes o)).drop (2032+256*i)).take 256) =
      o.terminalRows.map (fun p => p.row.data.toList):=by
  have hp:=blocks o.terminalRows fun p hp => (h.paths.auth p hp).2.1
  rw [h.paths.size] at hp
  simp only [Lvm.Replay.bl,suffixBytes,List.toList_toArray,← List.drop_drop,List.drop_left' (payload_length _)]
  exact hp
def rowEvent (o:Opening):NV :=
  .rows 2 (o.terminalRows.map CompactB.Prefix.position) 32 32 256
    ((List.range 9).map fun i => 2032 + 256*i)
theorem rows_replay (h:ParsedLog L pub prev packet o) :
    NV.val (suffixBytes o) (rowEvent o) =
      Val.rows 2 (List.ofFn (fun i:Fin 9 =>
        ((CNPD2.V2 bFmt).pos (tailDraws o.terminalDraws) i).val))
        (o.terminalRows.map fun p => padRowOf kOfBytes 32 32 p.row.data.toList):=by
  have hp:=congrArg (List.map (padRowOf kOfBytes 32 32)) (decoded_rows h)
  rw [List.map_map,List.map_map] at hp
  rw [rowEvent,NV.val,tail_positions h.terminal h.paths,List.map_map]
  exact congrArg (Val.rows _ _) hp
def draw? : NV→Option Digest
  | .draw d => some d
  | _ => none
private theorem rounds_draw (ds:List Digest) (off:ℕ) :
    (rounds off ds).filterMap draw? = ds:=by
  induction ds generalizing off with
  | nil => rfl
  | cons d ds ih =>
    rw [rounds]
    exact congrArg (List.cons d) (ih _)
private theorem reads_draw (k off:ℕ):(readNV k off).filterMap draw? = []:=by
  induction k generalizing off with
  | zero => rfl
  | succ k ih => exact ih _
private theorem nonces_draw (ds:List Digest) :
    (ds.map NV.draw).filterMap draw? = ds:=by
  induction ds with
  | nil => rfl
  | cons d ds ih => exact congrArg (List.cons d) ih
private theorem join_draw (ds:List Digest) (i:ℕ) (hi:i < ds.length) :
    ds.take i ++ [ds.getD i default]=ds.take (i+1):=by
  rw [List.take_add_one,List.getElem?_eq_getElem hi,List.getD_eq_getElem _ _ hi]
  rfl
theorem quotient_order {ds:List Digest} (hl:ds.length=112) :
    (quotientTape ds).filterMap draw? = ds.take 109:=by
  have h₁:([NV.rd 744 8,.draw (ds.getD 12 default)]).filterMap draw? =
      [ds.getD 12 default]:=rfl
  have h₂:[NV.rd 992 8].filterMap draw? = []:=rfl
  have h₃:(responses 128 1000).filterMap draw? = []:=by decide +kernel
  simp only [quotientTape,List.filterMap_append,rounds_draw,reads_draw,nonces_draw,
    h₁,h₂,h₃,List.append_nil]
  rw [join_draw _ _ (by omega),← List.take_add]
theorem suffix_order (h:ParsedLog L pub prev packet o) :
    (suffixTape o).filterMap draw? = o.terminalDraws:=by
  have hl:=(tail_gates h.terminal.passes).1
  have h₁:[NV.draw (o.terminalDraws.getD 109 default),.rd 2024 8].filterMap draw? =
      [o.terminalDraws.getD 109 default]:=rfl
  simp only [suffixTape,List.filterMap_append,quotient_order hl,nonces_draw,h₁]
  change (_ ++ _ ++ _ ++ [])=_
  rw [List.append_nil,join_draw _ _ (by omega)]
  exact List.take_append_drop _ _
theorem header_order {r:CompactB.Reader} {d:Digest} {s:Samples}
    (h:SampleLog L d r s):(tape s).filterMap draw? = s.replies:=by
  have hl:s.replies.length=162:=eq_of_beq (Bool.and_eq_true _ _ |>.mp h.checked).1
  have he:s.replies.drop 161=[s.binding]:=by
    have hd:(s.replies.drop 161).length=1:=by rw [List.length_drop,hl]
    obtain ⟨x,hx⟩:=List.length_eq_one_iff.mp hd
    have hc:=List.take_append_drop 161 s.replies
    have hb:=logged_end h
    rw [hx] at hc
    rw [← hc] at hb
    simp at hb
    rw [hx,hb]
  have hf:s.replies.take 1=[s.replies.getD 0 default] :=
    (join_draw _ 0 (by omega)).symm
  simp only [tape,List.filterMap_cons,draw?,List.filterMap_append,nonces_draw,reads_draw,
    List.filterMap_nil,List.nil_append]
  change [s.replies.getD 0 default] ++ ((s.replies.drop 1).take 160 ++ [s.binding])=_
  rw [← hf,← he,← List.append_assoc,← List.take_add]
  exact List.take_append_drop _ _
def span? : NV→Option (Option (ℕ × ℕ))
  | .rd off w => some (some (off,w))
  | .cap _ _ => some (some (0,32))
  | .draw _ => some none
  | .rows _ _ _ _ _ _ => none
abbrev Spans:=List (Option (ℕ × ℕ))
def assemble (π:Bytes):Spans→Bytes→List Bytes
  | [],_ => []
  | none::ss,pending => pending :: assemble π ss []
  | some (o,w)::ss,pending => assemble π ss (pending ++ (π.drop o).take w)
def fits:Spans→ℕ→ℕ→List ℕ→Bool
  | [],_,n,sizes => sizes.isEmpty && n == 0
  | none::ss,off,n,k::ks => n+32 == k && fits ss off 0 ks
  | some (o,w)::ss,off,n,k::ks =>
    o == off && decide (n+w+32≤k) && fits ss (off+w) (n+w) (k::ks)
  | _,_,_,[] => false
theorem assemble_eq {π pending suffix:Bytes} {ss:Spans} {off:ℕ} {ps:List Bytes}
    (hs:fits ss off pending.length (ps.map fun p => 32+p.length)=true)
    (he:pending ++ π.drop off=ps.flatten ++ suffix) :
    assemble π ss pending=ps:=by
  induction ss generalizing pending ps off with
  | nil =>
    cases ps with
    | nil => rfl
    | cons => simp [fits] at hs
  | cons token ss ih =>
    cases ps with
    | nil => cases token <;> simp [fits] at hs
    | cons p ps =>
      rw [List.flatten_cons,List.append_assoc] at he
      cases token with
      | none =>
        simp only [List.map_cons,fits,Bool.and_eq_true,beq_iff_eq] at hs
        obtain ⟨h₁,h₂⟩:=List.append_inj he (by omega)
        exact congrArg₂ List.cons h₁ (ih (pending:=[]) hs.2 h₂)
      | some p' =>
        rcases p' with ⟨o,w⟩
        simp only [List.map_cons,fits,Bool.and_eq_true,beq_iff_eq,decide_eq_true_iff] at hs
        obtain ⟨⟨rfl,hw⟩,hs⟩:=hs
        have h:=congrArg List.length he
        simp only [List.length_append] at h
        have ht:((π.drop o).take w).length=w:=by
          rw [List.length_take,Nat.min_eq_left (by omega)]
        rw [assemble]
        apply ih (off:=o+w)
        · rw [List.length_append,ht]
          exact hs
        · rw [List.append_assoc,← List.drop_drop,List.take_append_drop,
            List.flatten_cons,List.append_assoc]
          exact he
def roundSpans:ℕ→ℕ→Spans
  | _,0 => []
  | off,n+1 => some (off,16) :: some (off+16,16) :: some (off+32,8) :: none ::
      roundSpans (off+40) n
theorem rounds_spans (ds:List Digest) (off:ℕ) :
    (rounds off ds).filterMap span? = roundSpans off ds.length:=by
  induction ds generalizing off with
  | nil => rfl
  | cons d ds ih =>
    rw [rounds,List.length_cons,roundSpans]
    simp only [List.filterMap_cons,span?,ih]
theorem draw_spans (ds:List Digest) :
    (ds.map NV.draw).filterMap span? = List.replicate ds.length none:=by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [List.length_cons,List.replicate_succ]
    exact congrArg (List.cons none) ih
theorem header_fits {s:Samples} (h:xiOK s.replies=true) :
    fits ((tape s).filterMap span?) 0 8 terminalLengths=true:=by
  have hx:(draws s).length=160:=draws_len h
  rw [tape,List.filterMap_cons,List.filterMap_cons,List.filterMap_cons]
  simp only [List.filterMap_append,draw_spans,hx,span?,List.filterMap_cons,List.filterMap_nil]
  decide +kernel
theorem suffix_fits (h:ParsedLog L pub prev packet o) :
    fits ((suffixTape o).filterMap span?) 8 8 continuationLengths=true:=by
  have hl:=(tail_gates h.terminal.passes).1
  rw [suffixTape,quotientTape]
  simp only [List.filterMap_append,rounds_spans,draw_spans,List.length_take,List.length_drop,hl,
    List.filterMap_cons,List.filterMap_nil,span?]
  decide +kernel
theorem header_payloads {r:CompactB.Reader} {d:Digest} {s:Samples}
    (h:SampleLog L d r s) :
    assemble (Lvm.Replay.bl (headerBytes s)) ((tape s).filterMap span?) pqDomain =
      terminalPayloads s.root s.values:=by
  apply assemble_eq (suffix:=[]) (off:=0)
  · rw [terminal_sizes s.root h.size]
    exact header_fits h.checked
  · simp [Lvm.Replay.bl,headerBytes,terminalPayloads]
theorem suffix_payloads (h:ParsedLog L pub prev packet o) :
    assemble (Lvm.Replay.bl (suffixBytes o)) ((suffixTape o).filterMap span?) finalDomain =
      tailPayloads o.core.suffix:=by
  apply assemble_eq (suffix:=o.terminalRows.flatMap fun p => p.row.data.toList) (off:=8)
  · rw [tail_lengths]
    exact suffix_fits h
  · rw [suffixBytes,Lvm.Replay.bl,List.toList_toArray,tailPayloads,List.flatten_cons,
      List.append_assoc,List.append_assoc,List.drop_left' (by rfl:finalDomain.length=8)]
def LoggedTape (L:Log) (d:Digest) (π:ByteArray) (tr:List NV)
    (domain:Bytes) (last:Digest):Prop :=
  ∃ is:List (Fin L.length),rustTrace L d
    (assemble (Lvm.Replay.bl π) (tr.filterMap span?) domain) is last ∧
    tr.filterMap draw? = ProjectedParser.answers L is
theorem logged_header_tape {r:CompactB.Reader} {d:Digest} {s:Samples}
    (h:SampleLog L d r s) :
    LoggedTape L d (headerBytes s) (tape s) pqDomain s.binding:=by
  unfold LoggedTape
  rw [header_order h,header_payloads h]
  exact h.tape
theorem logged_suffix_tape (h:ParsedLog L pub prev packet o) :
    ∃ last,LoggedTape L o.core.second.carry.draw (suffixBytes o) (suffixTape o)
      finalDomain last:=by
  unfold LoggedTape
  rw [suffix_order h,suffix_payloads h]
  exact h.terminal.tape
open scoped NNReal
theorem wire_charge (s:Samples) (h:List Ev) (a:WireRows) (ys:ℕ→FE2)
    (j:ℕ) (hj:j≤15) {seen:ℕ} (hs:seen≤logCap) :
    ProjectedSampling.mass (wireBad s h a ys j) + (seen:ℝ≥0) / 2^256 ≤
      1856 / (2048 * 2^128):=by
  have hb:=wireBad_bound s h a ys j hj
  have hn:2048 * ((wireBad s h a ys j).card + seen)≤1856 * 2^128:=by
    unfold logCap at hs
    omega
  have hr:2048 * (((wireBad s h a ys j).card:ℝ≥0) + seen)≤1856 * 2^128:=by
    exact_mod_cast hn
  rw [ProjectedSampling.mass,fintype_card_digest,Nat.cast_pow,Nat.cast_ofNat,
    ← add_div,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _=2048 * (((wireBad s h a ys j).card:ℝ≥0) + seen) * 2^128:=by ring
    _≤1856 * 2^128 * 2^128:=mul_le_mul_of_nonneg_right hr zero_le
    _=_:=by ring
abbrev CommittedWord:=LeanVM.Protocol.Compile.Word
def event (W:CommittedWord):Val→Ev
  | .e x => .read x
  | .c x => .sample x
  | .cap ht w => .commit ht w W
  | .rows _ _ rows => .query rows
theorem replay_after {α:Type} {p:LeanVM.Protocol.Compile.VerifierProgram α}
    {tr:List Val} {x:α} (W:CommittedWord) (h:replayP p tr=some (x,[])) :
    p.after (tr.map (event W))=some (.ret x):=by
  induction p generalizing tr with
  | ret y =>
    rw [replayP] at h
    obtain ⟨rfl,rfl⟩:=Prod.mk.inj (Option.some.inj h)
    rfl
  | fail => simp [replayP] at h
  | grind => simp [replayP] at h
  | read k ih =>
    cases tr with
    | nil => contradiction
    | cons v tr =>
      cases v with
      | e a => exact ih a h
      | _ => contradiction
  | sample k ih =>
    cases tr with
    | nil => contradiction
    | cons v tr =>
      cases v with
      | c a => exact ih a h
      | _ => contradiction
  | commit ht w k ih =>
    cases tr with
    | nil => contradiction
    | cons v tr =>
      cases v with
      | cap ht' w' =>
        rw [replayP] at h
        split at h
        · rename_i hh
          rw [List.map_cons,event,LeanVM.Protocol.Compile.VerifierProgram.after,ite_eq_left hh]
          exact ih h
        · contradiction
      | _ => contradiction
  | query i ps k ih =>
    cases tr with
    | nil => contradiction
    | cons v tr =>
      cases v with
      | rows j js rows =>
        rw [replayP] at h
        split at h
        · exact ih rows h
        · contradiction
      | _ => contradiction
def events (W:CommittedWord) (π:ByteArray) (tr:List NV):List Ev :=
  (tr.map (NV.val π)).map (event W)
def suffixEvents (o:Opening):List Ev :=
  events (fun _ => []) (suffixBytes o) (suffixTape o)
theorem header_after {r:CompactB.Reader} {d:Digest} {s:Samples}
    (h:SampleLog L d r s) (W:CommittedWord) :
    ProjectedTerminal.header.after (events W (headerBytes s) (tape s)) =
      some (.ret (replies s)):=by
  have hu:=logged_header h []
  rw [List.append_nil,List.map_nil] at hu
  exact replay_after W hu
theorem suffix_after (h:ParsedLog L pub prev packet o)
    {a:WireRows} {ys:ℕ→FE2} {j:ℕ} (hc:check o a ys j=true) :
    (program o.core a ys j).after (suffixEvents o)=some (.ret true) :=
  replay_after _ ((check_replay h a ys j).mp hc)
end Lvm6.ProjectedTerminalWire
