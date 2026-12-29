import ProjectedTerminalWire
/- The copy schedule is derived from the terminal verifier tape. The first
   four words of each digest are stored together. Only the first two enter
   the field. For a one-word read the high limb is the zero sample nonce. -/
namespace Lvm6.ProjectedTerminalPrep
open RecursionFast Lvm.FS Lvm.X Lvm6.X
open LeanVM.Protocol.Compile (Ev)
open LeanVM.Parameters
open Lvm6.ProjectedTerminalWire Lvm6.ProjectedTerminal Lvm6.ProjectedParser
open Lvm6.Whir.PQ.Rep (bS bV bL2 EvCell)
open Lvm6.V (NV e2OfE_read16 e2OfE_chal)
open Lvm6.Whir (gv)
open Lvm.Replay (bl)
set_option maxRecDepth 12000
set_option maxHeartbeats 850000
inductive Source where
  | draw (header:Bool) (idx:ℕ)
  | read (header:Bool) (off count:ℕ)
  deriving Inhabited
def sources:ℕ→List NV→List Source
  | _,[] => []
  | k,.draw _::tr => .draw false k :: sources (k+1) tr
  | k,.rd off w::tr => .read false off w :: sources k tr
  | k,.cap _ _::tr => .read false 0 8 :: sources k tr
  | k,.rows _ _ _ _ _ _::tr => .read false 0 8 :: sources k tr
def clear:NV→NV
  | .draw _ => .draw default
  | e => e
theorem sources_clear (tr:List NV) (k:ℕ) :
    sources k (tr.map clear)=sources k tr:=by
  induction tr generalizing k with
  | nil => rfl
  | cons e tr ih =>
    cases e <;> simp only [List.map_cons,clear,sources,ih]
theorem rounds_clear (ds:List Digest) (k:ℕ) :
    (rounds k ds).map clear=rounds k (List.replicate ds.length default):=by
  induction ds generalizing k with
  | nil => rfl
  | cons d ds ih =>
    rw [List.length_cons,List.replicate_succ,rounds,rounds]
    simp only [List.map_cons,clear,ih]
theorem draws_clear (ds:List Digest) :
    (ds.map NV.draw).map clear=List.replicate ds.length (.draw default):=by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [List.length_cons,List.replicate_succ,List.map_cons,List.map_cons,ih]
    rfl
def schedule:=sources 0 (quotientTape (List.replicate 112 default))
theorem schedule_eq {ds:List Digest} (hl:ds.length=112) :
    schedule=sources 0 (quotientTape ds):=by
  unfold schedule
  rw [← sources_clear,← sources_clear (quotientTape ds)]
  simp only [quotientTape,List.map_append,rounds_clear,draws_clear,List.map_cons,List.map_nil,
    clear,List.length_take,List.length_drop,List.length_replicate,hl]
def scalar (π:ByteArray) (ds:List Digest):Source→E2
  | .draw _ i => e2OfE (chalOf (ds.getD i default))
  | .read _ off w => e2OfE (eOfBytes (((bl π).drop off).take w))
def agrees (u:E2):Ev→Prop
  | .read x => u=e2OfE x
  | .sample c => u=e2OfE c
  | _ => True
theorem source_event (π:ByteArray) (W:CommittedWord) (ds:List Digest)
    (tr:List NV) (start:ℕ) (rest:List Digest)
    (h:tr.filterMap draw? ++ rest=ds.drop start)
    {i:ℕ} {e:Ev} (he:(events W π tr)[i]? = some e) :
    agrees (scalar π ds ((sources start tr).getD i default)) e:=by
  induction tr generalizing i start with
  | nil => simp [events] at he
  | cons v tr ih =>
    change (event W (NV.val π v) :: events W π tr)[i]? = some e at he
    cases v with
    | draw d =>
      change d :: (tr.filterMap draw? ++ rest)=ds.drop start at h
      cases i with
      | zero =>
        have hh:ds.getD start default=d:=by
          have h0:=congrArg (fun xs:List Digest => xs[0]?) h
          simp only [List.getElem?_cons_zero,List.getElem?_drop,Nat.add_zero] at h0
          rw [List.getD_eq_getElem?_getD,← h0]
          rfl
        rw [← Option.some.inj he]
        simp only [sources,List.getD_cons_zero,scalar,hh,NV.val,event,agrees]
      | succ i =>
        rw [sources,List.getD_cons_succ]
        exact ih (start+1) (by rw [← List.drop_drop,← h]; rfl) he
    | _ =>
      cases i with
      | zero =>
        rw [← Option.some.inj he]
        simp only [sources,List.getD_cons_zero,scalar,NV.val,event,agrees]
      | succ i =>
        rw [sources,List.getD_cons_succ]
        exact ih start h he
theorem schedule_event {L:Log} {pub:Public} {prev:Digest} {packet:ByteArray}
    {o:Opening} (h:ParsedLog L pub prev packet o) {i:ℕ} (hi:i < 306)
    {e:Ev} (he:(suffixEvents o)[i]? = some e) :
    agrees (scalar (suffixBytes o) o.terminalDraws (schedule.getD i default)) e:=by
  have hl:=(tail_gates h.terminal.passes).1
  rw [schedule_eq hl]
  apply source_event _ (fun _ => []) _ _ _ (o.terminalDraws.drop 109)
  · rw [quotient_order hl,List.take_append_drop,List.drop_zero]
  · rw [← (suffix_shape h).1,events,List.map_take,List.map_take,
      List.getElem?_take_of_lt hi]
    exact he
structure Offsets where
  data:Bool→ℕ
  digests:Bool→ℕ→ℕ
def words (header:Bool):ℕ:=if header then 165 else 254
def count (header:Bool):ℕ:=if header then 162 else 112
def Offsets.OK (b:Offsets):Prop :=
  ∀ h,regs≤b.data h∧b.data h + words h≤33554432 ∧
        ∀ i < count h,regs≤b.digests h i∧b.digests h i + 4≤33554432
def Source.valid:Source→Bool
  | .draw h i => decide (i < count h)
  | .read h off w => decide (off % 8=0∧(w=8∨w=16)∧off+w≤8*words h)
def Source.pair (b:Offsets):Source→ℕ × ℕ
  | .draw h i => (b.digests h i,b.digests h i + 1)
  | .read h off w => (b.data h + off/8,if w=8 then b.data true + 4 else b.data h + off/8 + 1)
def requests:List (Source × ℕ) :=
  ((List.range 160).map fun k => (Source.draw true (1+k),Whir.PQ.Rep.bS + 2*k)) ++
  ((List.range 80).map fun k => (Source.read true (40+16*k) 16,bV + 2*k)) ++
  ((List.range 306).map fun k => (schedule.getD k default,bL2 + 2*k))
def valid (r:Source × ℕ):Bool :=
  r.1.valid && decide (33554432≤r.2∧r.2+1 < 67108864)
def dests (r:Source × ℕ):List ℕ:=[r.2,r.2+1]
private theorem schedule_length:schedule.length=306:=by decide +kernel
private theorem schedule_pairs (xs:List Source) (h:xs.length=306) :
    ((List.range 306).map fun k => (xs.getD k default,bL2 + 2*k)) =
    xs.zip ((List.range 306).map fun k => bL2 + 2*k):=by
  apply List.ext_getElem
  · simp only [List.length_map,List.length_zip,List.length_range,h,min_self]
  · intro i hi _
    have hi':i < xs.length:=by rw [h]; rwa [List.length_map,List.length_range] at hi
    simp only [List.getElem_map,List.getElem_range,List.getElem_zip,List.getD_eq_getElem _ _ hi']
set_option maxHeartbeats 5000000 in
theorem requests_ok :
    requests.all valid=true∧sortedLt (requests.flatMap dests)=true ∧
    requests.length=546:=by
  rw [requests,schedule_pairs schedule schedule_length]
  decide +kernel
abbrev Copy:=Bool × ℕ × ℕ
def copies (b:Offsets) (r:Source × ℕ):List Copy :=
  [(true,(r.1.pair b).1,r.2),(true,(r.1.pair b).2,r.2+1)]
def table (b:Offsets):=requests.flatMap (copies b)
theorem table_length (b:Offsets):(table b).length=1092:=by
  have hl (rs:List (Source × ℕ)):(rs.flatMap (copies b)).length=2 * rs.length:=by
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]
      rfl
  rw [table,hl,requests_ok.2.2]
theorem table_sorted (b:Offsets) :
    sortedLt ((table b).map (fun e => e.2.2))=true:=by
  have he (rs:List (Source × ℕ)) :
      (rs.flatMap (copies b)).map (fun e => e.2.2)=rs.flatMap dests:=by
    induction rs with
    | nil => rfl
    | cons r rs ih => rw [List.flatMap_cons,List.map_append,ih,List.flatMap_cons]; rfl
  rw [table,he]
  exact requests_ok.2.1
variable {b:Offsets}
theorem table_valid (hb:b.OK):(table b).all (cpOK 33554432 67108864)=true:=by
  apply List.all_eq_true.mpr
  intro e he
  obtain ⟨⟨src,dst⟩,hr,hm⟩:=List.mem_flatMap.mp he
  have hv:=List.all_eq_true.mp requests_ok.1 _ hr
  have hu:=hb true
  simp only [words,ite_true] at hu
  simp only [valid,Bool.and_eq_true,decide_eq_true_iff] at hv
  have hs:(regs≤(src.pair b).1∧(src.pair b).1 < 33554432) ∧
      (regs≤(src.pair b).2∧(src.pair b).2 < 33554432):=by
    cases src with
    | draw h i =>
      simp only [Source.valid,decide_eq_true_iff] at hv
      have h0:=(hb h).2.2 i hv.1
      simp only [Source.pair]
      omega
    | read h off w =>
      have h0:=hb h
      simp only [Source.valid,decide_eq_true_iff] at hv
      simp only [Source.pair]
      split <;> omega
  simp only [copies,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl <;> simp only [cpOK,Bool.and_eq_true,Bool.or_eq_true,
    decide_eq_true_iff,Bool.not_true,Bool.false_eq_true,false_or] <;> omega
def fill (b:Offsets):=cpsIR (table b)
theorem fill_checked (b:Offsets):Whir.PQ.BLD.Checked (fill b) 22936 22936:=by
  refine ⟨(Subfield32.Static.wellFormed_iff _).mpr (wf_cpsIR _),
    (Subfield32.Static.fixed_iff _).mpr (noLoopT_cpsIR _),
    Subfield32.hasOutF_cpsIR _,?_,?_⟩
  · exact (cost_cpsIR 0 (table b)).trans (by rw [table_length])
  · exact (sizeIR_cpsIR (table b)).trans (by rw [table_length])
def raw (o:Opening) (h:Bool):ByteArray :=
  if h then headerBytes o.core.samples else suffixBytes o
def oracle (o:Opening) (h:Bool):List Digest :=
  if h then o.core.samples.replies else o.terminalDraws
structure Packed (o:Opening) (b:Offsets) (M:Mem):Prop where
  data : ∀ h i,i < words h→ rd M (b.data h + i)=(packBytes (bl (raw o h))).getD i 0
  digests : ∀ h i,i < count h → ∀ m < 4,rd M (b.digests h i + m) =
    (packBytes ((oracle o h).getD i default).toList).getD m 0
variable {L:Log} {pub:Public} {prev:Digest} {packet:ByteArray}
  {o:Opening} {M M':Mem}
theorem raw_length (h:ParsedLog L pub prev packet o) (phase:Bool) :
    words phase≤(packBytes (bl (raw o phase))).length:=by
  rw [packBytes_length]
  cases phase with
  | false =>
    simp only [words,raw,Bool.false_eq_true,ite_false,Lvm.Replay.bl,suffixBytes,
      List.toList_toArray,List.length_append,payload_length]
    omega
  | true =>
    obtain ⟨d,r,-,hs,-⟩:=h.core.stage
    simp [raw,Lvm.Replay.bl,headerBytes,hs.size,words]
theorem Packed.lane (hp:Packed o b M) (h:ParsedLog L pub prev packet o)
    (phase:Bool) (i:ℕ) (hi:i < words phase) :
    rdK M (b.data phase + i)=kOfBytes ((bl (raw o phase)).drop (8*i)):=by
  rw [rdK,hp.data _ _ hi,wK_packBytes6 _ (hi.trans_le (raw_length h phase))]
theorem Packed.zero (hp:Packed o b M) (h:ParsedLog L pub prev packet o) :
    rdK M (b.data true + 4)=0:=by
  rw [hp.lane h _ _ (by decide),kOfBytes_decLE]
  simp only [raw,ite_true,Lvm.Replay.bl,headerBytes,List.toList_toArray,List.append_assoc,
    List.drop_left' (show o.core.samples.root.toList.length=8*4 from Vector.length_toList),
    List.take_left' (by rfl:(enc64 0).length=8)]
  rfl
theorem Packed.digest (hp:Packed o b M) (phase:Bool) (i:ℕ) (hi:i < count phase) :
    Lvm6.X.rdE2 M (b.digests phase i) =
      e2OfE (chalOf ((oracle o phase).getD i default)):=by
  have h0:=hp.digests phase i hi 0 (by decide)
  have h1:=hp.digests phase i hi 1 (by decide)
  rw [Nat.add_zero] at h0
  have hl:(packBytes ((oracle o phase).getD i default).toList).length=4:=by
    rw [packBytes_length,Vector.length_toList]
  rw [e2OfE_chalOf]
  unfold Lvm6.X.rdE2 rdK
  rw [h0,h1,wK_packBytes6 _ (by omega),wK_packBytes6 _ (by omega)]
  rfl
def Source.value (o:Opening) (src:Source):E2 :=
  match src with
  | .draw h _ | .read h _ _ => scalar (raw o h) (oracle o h) src
theorem Packed.source (hp:Packed o b M) (h:ParsedLog L pub prev packet o)
    {src:Source} (hv:src.valid=true) :
    (⟨rdK M (src.pair b).1,rdK M (src.pair b).2⟩:E2)=src.value o:=by
  cases src with
  | draw phase i => exact hp.digest phase i (of_decide_eq_true hv)
  | read phase off w =>
    simp only [Source.valid,decide_eq_true_iff] at hv
    let xs:=bl (raw o phase)
    have k0:kOfBytes ((xs.drop off).take w)=kOfBytes (xs.drop off):=by
      rw [kOfBytes_decLE,kOfBytes_decLE,List.take_take]
      rcases hv.2.1 with rfl | rfl <;> rfl
    simp only [Source.pair,Source.value,scalar,e2OfE,eOfBytes_limb0,eOfBytes_limb1]
    rw [hp.lane h _ _ (by omega),show 8*(off/8)=off by omega,k0]
    rcases hv.2.1 with rfl|rfl
    · rw [ite_eq_left rfl,hp.zero h,show ((bl (raw o phase)).drop off |>.take 8).drop 8=[]
        by simp,Whir.PQ.Rep.kOfBytes_nil]
    · rw [ite_eq_right (by decide),Nat.add_assoc (b.data phase),
        hp.lane h phase (off/8+1) (by omega),show 8*(off/8+1)=off+8 by omega]
      have k1:kOfBytes (((xs.drop off).take 16).drop 8)=kOfBytes (xs.drop (off+8)):=by
        rw [kOfBytes_decLE,kOfBytes_decLE]
        simp [List.drop_take,List.take_take,List.drop_drop]
      rw [k1]
def Copied (b:Offsets) (M M':Mem):Prop :=
  ∀ e∈table b,rd M' e.2.2=rd M e.2.1
theorem Copied.value (hc:Copied b M M') (hp:Packed o b M)
    (h:ParsedLog L pub prev packet o) {src:Source} {dst:ℕ}
    (hr:(src,dst)∈requests) :
    Lvm6.X.rdE2 M' dst=src.value o:=by
  have hv:=(Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp requests_ok.1 _ hr)).1
  have h0:=hc (true,(src.pair b).1,dst)
    (List.mem_flatMap.mpr ⟨(src,dst),hr,by simp [copies]⟩)
  have h1:=hc (true,(src.pair b).2,dst+1)
    (List.mem_flatMap.mpr ⟨(src,dst),hr,by simp [copies]⟩)
  dsimp only at h0 h1
  unfold Lvm6.X.rdE2 rdK
  rw [h0,h1]
  exact hp.source h hv
def later:Source→Bool
  | .draw h _ | .read h _ _ => !h
set_option maxHeartbeats 3000000 in
theorem later_ok:(List.range 306).all (fun i => later (schedule.getD i default))=true:=by
  have hs:schedule.all later=true:=by decide +kernel
  apply List.all_eq_true.mpr
  intro i hi
  have hi':i < schedule.length:=by rw [schedule_length]; exact List.mem_range.mp hi
  rw [List.getD_eq_getElem schedule default hi']
  exact List.all_eq_true.mp hs _ (List.getElem_mem hi')
theorem later_scalar (o:Opening) {i:ℕ} (hi:i < 306) :
    (schedule.getD i default).value o =
      scalar (suffixBytes o) o.terminalDraws (schedule.getD i default):=by
  have ht:=List.all_eq_true.mp later_ok i (List.mem_range.mpr hi)
  generalize schedule.getD i default=src at *
  cases src with
  | draw h j => cases h <;> first | rfl | contradiction
  | read h off w => cases h <;> first | rfl | contradiction
theorem Copied.quotient (hc:Copied b M M') (hp:Packed o b M)
    (h:ParsedLog L pub prev packet o) {i:ℕ} (hi:i < 306)
    {e:Ev} (he:(suffixEvents o)[i]? = some e):EvCell M' (bL2 + 2*i) e:=by
  have hr:(schedule.getD i default,bL2 + 2*i)∈requests :=
    List.mem_append_right _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)
  have hv:=hc.value hp h hr
  rw [later_scalar o hi] at hv
  have hg:=schedule_event h hi he
  cases e <;> simp only [EvCell,hv] <;> exact hg
theorem Copied.sample (hc:Copied b M M') (hp:Packed o b M)
    (h:ParsedLog L pub prev packet o) (i:Fin 160) :
    Lvm6.X.rdE2 M' (Whir.PQ.Rep.bS + 2*i.val)=gv (replies o.core.samples).1 i:=by
  have hr:(Source.draw true (1+i.val),Whir.PQ.Rep.bS + 2*i.val)∈requests :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,rfl⟩))
  obtain ⟨d,r,-,hs,-⟩:=h.core.stage
  have hl:o.core.samples.replies.length=162 :=
    eq_of_beq (Bool.and_eq_true _ _ |>.mp hs.checked).1
  rw [hc.value hp h hr]
  change e2OfE (chalOf (o.core.samples.replies.getD (1+i.val) default)) =
    ((values o.core.samples).map Lvm.FE2.toE2).getD i.val 0
  rw [values,List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,
    List.getElem?_map,List.getElem?_map,draws,List.getElem?_take_of_lt i.isLt,
    List.getElem?_drop,List.getElem?_eq_getElem (by omega:1+i.val < o.core.samples.replies.length)]
  exact (e2OfE_chal _)
theorem Copied.answer (hc:Copied b M M') (hp:Packed o b M)
    (h:ParsedLog L pub prev packet o) {i:ℕ} (hi:i < 80) :
    Lvm6.X.rdE2 M' (bV + 2*i)=(replies o.core.samples).2.getD i 0:=by
  have hr:(Source.read true (40+16*i) 16,bV + 2*i)∈requests :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩))
  rw [hc.value hp h hr]
  have hn:i < (ProjectedTerminalWire.answers o.core.samples).length:=by rw [answers_len]; exact hi
  change e2OfE (eOfBytes (((bl (headerBytes o.core.samples)).drop (40+16*i)).take 16)) =
    ((ProjectedTerminalWire.answers o.core.samples).map Lvm.FE2.toE2).getD i 0
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hn),List.getElem_map,
    ← List.getD_eq_getElem _ 0 hn,ProjectedTerminalWire.answers,readPairs_get _ hi]
  exact e2OfE_read16 _ _
theorem fill_sem (hb:b.OK) (I:Array RecursionFast.Word) (st:St)
    (hi:Inv st.M) (hsize:67108864≤st.M.size) :
    Copied b st.M (semXIR I (fill b) st).M ∧
    (∀ x,regs≤x→(x < 33554432∨67108864≤x) →
      rd (semXIR I (fill b) st).M x=rd st.M x) ∧
    Inv (semXIR I (fill b) st).M∧(semXIR I (fill b) st).o=st.o ∧
    (semXIR I (fill b) st).M.size=st.M.size:=by
  obtain ⟨hcopy,hframe,hrest⟩:=cpsIR_sem I _ _ (table b) st hi hsize
    (table_valid hb) (nodup_of_sortedLt (table_sorted b))
  refine ⟨?_,?_,hrest⟩
  · intro e he
    rw [fill,hcopy e he]
    obtain ⟨r,_,hm⟩:=List.mem_flatMap.mp he
    simp only [copies,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl <;> rfl
  · intro x hx hbound
    apply hframe x hx
    intro hm
    obtain ⟨e,he,rfl⟩:=List.mem_map.mp hm
    have hk:=List.all_eq_true.mp (table_valid hb) e he
    simp only [cpOK,Bool.and_eq_true,decide_eq_true_iff] at hk
    omega
def Rows (M:Mem) (cs:List (ℕ × ℕ × CommittedWord)):Prop :=
  ∀ p < 2 ^ 22,∀ t < 32,rdK M (XGB.wB6 2 + 32 * p + t) =
    ((cs.getD 2 default).2.2 p).getD t 0
theorem prepare (h:ParsedLog L pub prev packet o)
    {cs:List (ℕ × ℕ × CommittedWord)} (hc:hasThird cs)
    (hb:b.OK) (I:Array RecursionFast.Word) (st:St)
    (hi:Inv st.M) (hsize:2^34≤st.M.size) (hw:Rows st.M cs) (hp:Packed o b st.M) :
    Prepared (semXIR I (fill b) st).M cs (gv (replies o.core.samples).1)
      (replies o.core.samples).2 (suffixEvents o) ∧
    Inv (semXIR I (fill b) st).M∧2^34≤(semXIR I (fill b) st).M.size ∧
    (semXIR I (fill b) st).o=st.o ∧
    (∀ x,regs≤x→(x < 33554432∨67108864≤x) →
      rd (semXIR I (fill b) st).M x=rd st.M x):=by
  obtain ⟨hf,hframe,hI,ho,hs⟩:=fill_sem hb I st hi (by omega)
  refine ⟨?_,hI,hs.ge.trans' hsize,ho,hframe⟩
  refine prepared_of_rows _ _ (by rw [hc.1]; decide) ?_ ?_ (hf.sample hp h)
    (fun k hk => hf.answer hp h hk) (fun _ hk _ he => hf.quotient hp h hk he)
  · obtain ⟨W,hW⟩:=hc.2
    rw [List.getD_eq_getElem?_getD,hW]
    rfl
  · intro p hpp t ht
    have hr:regs≤XGB.wB6 2:=by decide +kernel
    have hv:67108864≤XGB.wB6 2:=by decide +kernel
    rw [rdK,hframe _ (by omega) (Or.inr (by omega))]
    exact hw p hpp t ht
def recover (b:Offsets):XIR := .seq (fill b) terminalExtractor
theorem recover_checked (b:Offsets) :
    Whir.PQ.BLD.Checked (recover b) 37496401610816 246432 :=
  Whir.PQ.BLD.checked_seq (fill_checked b) terminalExtractor_checked
open LeanVM.Protocol.Compile (commits)
open Lvm6.Whir.PQ
open Lvm6.Whir.PQ.BLD (bFmt)
open Lvm6.Whir.PQ.Int (layD)
def cap? (W:CommittedWord):NV→Option (ℕ × ℕ × CommittedWord)
  | .cap ht w => some (ht,w,W)
  | _ => none
private theorem caps (W:CommittedWord) (π:ByteArray) (tr:List NV) :
    commits (events W π tr)=tr.filterMap (cap? W):=by
  induction tr with
  | nil => rfl
  | cons v tr ih =>
    change commits (event W (NV.val π v) :: events W π tr)=_
    cases v <;> simp only [event,NV.val,commits,List.filterMap_cons,cap?,ih]
private theorem rounds_caps (W:CommittedWord) (ds:List Digest) (k:ℕ) :
    (rounds k ds).filterMap (cap? W)=[]:=by
  induction ds generalizing k with
  | nil => rfl
  | cons d ds ih => exact ih (k+40)
private theorem reads_caps (W:CommittedWord) (n off:ℕ) :
    (readNV n off).filterMap (cap? W)=[]:=by
  induction n generalizing off with
  | zero => rfl
  | succ n ih => exact ih (off+16)
private theorem draws_caps (W:CommittedWord) (ds:List Digest) :
    (ds.map NV.draw).filterMap (cap? W)=[]:=by
  induction ds with
  | nil => rfl
  | cons d ds ih => exact ih
theorem header_commits (h:List Ev) (W:CommittedWord) (s:Samples) :
    commits (h ++ events W (headerBytes s) (tape s))=commits h ++ [(22,32,W)]:=by
  rw [Scheme.commits_append,caps]
  simp only [tape,List.filterMap_cons,List.filterMap_append,List.filterMap_nil,
    cap?,draws_caps,reads_caps,List.nil_append]
theorem suffix_commits (h:List Ev) (o:Opening) :
    commits (h ++ suffixEvents o)=commits h:=by
  rw [Scheme.commits_append,suffixEvents,caps]
  simp only [suffixTape,quotientTape,List.filterMap_append,List.filterMap_cons,cap?,
    List.filterMap_nil,rounds_caps,reads_caps,draws_caps,List.nil_append]
  exact List.append_nil _
theorem recover_spec (h:ParsedLog L pub prev packet o)
    (h₀ pre:List Ev) (hh:headerPost (replies o.core.samples) h₀)
    (he:commits pre=commits h₀) (a:WireRows) (ys:ℕ→Lvm.FE2) (j:ℕ)
    (hr:Readout (ProjectedTerminalWire.word h₀) (gv (replies o.core.samples).1)
      (replies o.core.samples).2 a ys j pre.length (pre ++ suffixEvents o))
    (hb:b.OK) (I:Array RecursionFast.Word) (st:St)
    (hi:Inv st.M) (hsize:2^34≤st.M.size) (hw:Rows st.M (commits h₀))
    (hp:Packed o b st.M) :
    ∃ U∈PT.namedU (CNPD2.V2 bFmt) (ProjectedTerminalWire.word h₀)
        (gv (replies o.core.samples).1) (replies o.core.samples).2,
      (∀ i:Fin (j + 1),∑ x:Fin (2 ^ 12),readProjected (a i.val x) * flatKey U x =
        readProjected (ys i.val)) ∧
      keyCells (semXIR I (recover b) st).M U∧Inv (semXIR I (recover b) st).M ∧
      (semXIR I (recover b) st).o=st.o ∧
      ∀ x,regs≤x→x < layD.mA→(x < 33554432∨67108864≤x) →
        rd (semXIR I (recover b) st).M x=rd st.M x:=by
  obtain ⟨U,hU,ha,hrun⟩:=hr
  obtain ⟨hprep,hI,hn,ho,hframe⟩:=prepare h hh.1 hb I st hi hsize hw hp
  rw [suffix_commits,he,List.drop_left] at hrun
  obtain ⟨hk,hI',ho',hframe'⟩:=hrun I _ hI hn hprep
  rw [recover,semXIR_seq]
  exact ⟨U,hU,ha,hk,hI',ho'.trans ho,fun x hx hy hz => (hframe' x hx hy).trans (hframe x hx hz)⟩
end Lvm6.ProjectedTerminalPrep
