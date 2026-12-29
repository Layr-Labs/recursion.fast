import ProjectedTerminalTrace
import ProjectedSwitchRecover

-- ProjectedTerminalShapes.lean
section
namespace Lvm6.ProjectedTerminalShapes
open RecursionFast
open Lvm.FS (Scheme Bytes chalOf)
open Lvm.Replay (bl)
open LeanVM.Parameters
open LeanVM.Protocol.Compile (Ev VerifierProgram EndsMove)
open Lvm6.Whir Lvm6.Params17BS Lvm6.ProjectedTerminalSnap Lvm6.ProjectedTerminalSpec
open ProjectedTranscript ProjectedTerminalReceipt ProjectedTerminalIssue
open ProjectedTerminalBank ProjectedTerminalClaims ProjectedTerminalGroups
open ProjectedTerminalWire Lvm6.V ProjectedParser ProjectedTerminalTrace
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
def headSketch:Spans :=
  some (0,32) :: none :: some (32,8) ::
    (List.replicate 160 none ++ ((readNV 80 40).filterMap span? ++ [none]))
def tailSketch:Spans :=
  (roundSpans 8 12 ++ (readNV 16 488).filterMap span? ++
      [some (744,8),none] ++ (readNV 15 752).filterMap span? ++
      [some (992,8)] ++ List.replicate 96 none ++ (responses 128 1000).filterMap span?) ++
    [none,some (2024,8)] ++ [none,none]
variable {L:Log} {r:CompactB.Reader} {d:Digest} {s:Samples}
  {pub:Public} {prev:Digest} {packet:ByteArray} {o:Opening}
theorem head_spans (h:SampleLog L d r s):(tape s).filterMap span? = headSketch:=by
  simp only [tape,List.filterMap_cons,List.filterMap_nil,List.filterMap_append,
    draw_spans,draws_len h.checked,span?]
  rfl
theorem tail_spans (h:ParsedLog L pub prev packet o) :
    (suffixTape o).filterMap span? = (beforeTape o).filterMap span? ++ [none,none]:=by
  have hl:=(tail_gates h.terminal.passes).1
  simp only [beforeTape,suffixTape,List.filterMap_append,draw_spans,
    List.length_drop,hl,List.filterMap_cons,List.filterMap_nil,span?,List.append_nil]
  rfl
theorem tail_before (h:ParsedLog L pub prev packet o) :
    (beforeTape o).filterMap span? ++ [none,none]=tailSketch:=by
  have hl:=(tail_gates h.terminal.passes).1
  simp only [beforeTape,quotientTape,List.filterMap_append,rounds_spans,draw_spans,
    List.length_take,List.length_drop,hl,List.filterMap_cons,List.filterMap_nil,span?]
  rfl
theorem good_reads (k off:ℕ) : ∀ e∈readNV k off,good e:=by
  induction k generalizing off with
  | zero => simp [readNV]
  | succ k ih =>
    rw [readNV,List.forall_mem_cons]
    exact ⟨⟨by decide,by decide⟩,ih _⟩
theorem head_good (s:Samples) : ∀ e∈tape s,good e:=by
  simp only [tape,List.forall_mem_cons,List.forall_mem_append,List.forall_mem_map]
  exact ⟨⟨rfl,rfl⟩,trivial,⟨by decide,by decide⟩,fun _ _ => trivial,good_reads _ _,trivial,by simp⟩
theorem good_rounds (ds:List Digest) (off:ℕ) : ∀ e∈rounds off ds,good e:=by
  induction ds generalizing off with
  | nil => simp [rounds]
  | cons d ds ih =>
    simp only [rounds,List.forall_mem_cons]
    exact ⟨⟨by decide,by decide⟩,⟨by decide,by decide⟩,⟨by decide,by decide⟩,trivial,ih _⟩
theorem before_good (o:Opening) : ∀ e∈beforeTape o,good e:=by
  simp only [beforeTape,quotientTape,List.forall_mem_append,List.forall_mem_cons,
    List.forall_mem_map,responses,good]
  simp
  exact ⟨⟨good_rounds _ _,good_reads _ _⟩,good_reads _ _⟩
theorem before_first (h:ParsedLog L pub prev packet o) :
    ∀ a tr',beforeTape o ≠ .draw a :: tr':=by
  have hl:=(tail_gates h.terminal.passes).1
  have hx:(o.terminalDraws.take 12).length=12:=by simp [hl]
  unfold beforeTape quotientTape
  cases he:o.terminalDraws.take 12 with
  | nil => rw [he] at hx; contradiction
  | cons => simp [rounds]
theorem before_order (h:ParsedLog L pub prev packet o) :
    (beforeTape o).filterMap draw? = o.terminalDraws.take 110:=by
  have hl:=(tail_gates h.terminal.passes).1
  simp only [beforeTape,List.filterMap_append,quotient_order hl,List.filterMap_cons,
    List.filterMap_nil,draw?]
  conv_rhs => rw [show 110=109+1 from rfl,List.take_add_one,List.getElem?_eq_getElem (by omega)]
  rw [List.getD_eq_getElem _ _ (by omega)]
  rfl
def header (S:Scheme) (L:Log) (j:ℕ) (s:Samples)
    (d:Digest) (is:List (Fin L.length)):Context L :=
  ⟨d,s.binding,canonical S L s.root j,headerBytes s,[],
    terminalPayloads s.root s.values,is,headSketch,162⟩
def tail (L:Log) (o:Opening) (last:Digest) (is:List (Fin L.length)):Context L :=
  ⟨o.core.second.carry.draw,last,fun _ => [],suffixBytes o,
    o.terminalRows.flatMap (fun r => r.row.data.toList),tailPayloads o.core.suffix,
    is,tailSketch,110⟩
end
end Lvm6.ProjectedTerminalShapes
end

-- ProjectedTerminalPlan.lean
section
namespace Lvm6.ProjectedTerminalPlan
open RecursionFast Lvm Lvm.Bip
open Lvm.FS hiding Bad
open LeanVM.Parameters
open LeanVM.Protocol.Compile (Ev VerifierProgram EndsMove)
open Lvm6.Whir Lvm6.Params17BS Lvm6.ProjectedTerminalSnap Lvm6.ProjectedTerminalSpec
open ProjectedTranscript ProjectedTerminalReceipt ProjectedTerminalIssue
open ProjectedTerminalBank ProjectedTerminalClaims ProjectedTerminalGroups
open ProjectedTerminalWire Lvm6.V ProjectedParser ProjectedTerminalTrace ProjectedTerminalShapes
open ProjectedLedger ProjectedMatrix ProjectedMatrix.Puncture
open ProjectedTerminalLabel ProjectedOrigin ProjectedTerminalDates
open ProjectedTerminal ProjectedSwitch
open ProjectedFront (Input Verified)
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
variable {S:Scheme} {P L:Log} {q:ByteArray} {n j:ℕ}
  {root d:Digest} {l:List Ev} {i:Fin L.length}
def Θ (S:Scheme) (root:Digest) (j:ℕ) (L:Log) :=
  rootAmb S L (caps root) (cuts j)
def historyAt (P:Log) (q:ByteArray) (n:ℕ) (W:CommittedWord) (ss:Spans) :=
  let ds:=(walk P (previous q) n).2
  let earlier:=(ds.map fun a => (ProjectedPending.prevKey P a).data.toList.drop 32).flatten
  render W ss ds ((earlier ++ q.data.toList.drop 32).drop 8)
def chooseAt (S:Scheme) (pre:Headers) (draw:Digest)
    (l:List Ev) (n:ℕ) (s:Samples) (j:ℕ) (a:WireRows) (ys:ℕ→FE2) (b:ℕ) :
    Option Group :=
    if h:headerPost (replies s) pre∧LeanVM.Protocol.Verifier.kToNat (kOfBytes draw.toList) < cutoff 15 ∧
        draw∉wireBad s pre a ys b then
      some (record (suffixFamily s pre a ys b pre.length draw h.1 h.2.1 h.2.2) pre l
        (if n=110 then fun M => snapshot S M s.root j else fun _ => blank))
    else none
def chooseTail (S:Scheme) (base:Headers) (P:Log) (draw:Digest)
    (l:List Ev) (n:ℕ):SuffixData→Option Group
  | (s,j,a,ys,b) => chooseAt S (start S P j s base) draw l n s j a ys b
def labelAt (S:Scheme) (P:Log) (tag:ℕ × Digest)
    (choose:ProjectedPending.Past P→Option Group):Option (Receipt S P) :=
  if h:tag.1≤P.length∧Frozen P tag.2 tag.1 then
    some ⟨⟨tag.2,tag.1,h.1,h.2⟩,choose⟩
  else none
def selectAt (S:Scheme) (base:Headers) (R:Outer) (r:Middle)
    (P:Log) (q:ByteArray) (t:Ticket) (n:ℕ):Option (Receipt S P) :=
  if t = .middleB3 then
    let tag:=headerStamp P q n
    let W:=canonical S P tag.2 tag.1
    labelAt S P tag (fun _ => some (record headerFamily base
      (historyAt P q n W headSketch) (fun _ => blank)))
  else
    let draw:=(walk P (previous q) n).1
    labelAt S P (ProjectedSwitch.stamp P draw) (fun v =>
      chooseTail S base P draw (historyAt P q n (fun _ => []) tailSketch) n
        (ProjectedSwitch.earlier S base R r P v draw))
def plan (S:Scheme) (base:Headers) (R:Outer) (r:Middle):Plan S :=
  fun P q =>
    if h : ∃ tag:Ticket × ℕ,terminal P q tag.1 tag.2 then
      selectAt S base R r P q h.choose.1 h.choose.2
    else none
variable (S:Scheme) (base:Headers) (R:Outer) (r:Middle)
theorem plan_eq {t:Ticket} (hc : ¬Bad P) (ht:terminal P q t n) :
    plan S base R r P q=selectAt S base R r P q t n:=by
  have h : ∃ tag:Ticket × ℕ,terminal P q tag.1 tag.2:=⟨(t,n),ht⟩
  obtain ⟨he,hn⟩:=terminal_unique hc h.choose_spec ht
  rw [plan,dite_eq_left h,he,hn]
theorem at_cut (L:Log) (i:Fin L.length) :
    L=L.take i.val ++ (L[i.val].1,L[i.val].2)::L.drop (i.val+1):=by
  rw [Prod.mk.eta,← List.drop_eq_getElem_cons i.isLt,List.take_append_drop]
theorem at_clean (hc : ¬Bad L) (i:Fin L.length) : ¬Bad (L.take i.val):=by
  apply clean_prefix (tail:=L.drop i.val)
  rwa [List.take_append_drop]
theorem start_at (s:Samples) (hj:j≤ i.val) :
    start S (L.take i.val) j s base=start S L j s base:=by
  unfold start headEvents
  rw [canonical_at S hj]
theorem label_issue {f:Plan S} {α:Type} {p:VerifierProgram α} {Pre Post}
    {A:ASpecFam p Pre Post εIB_enn} {h₀:List Ev} {snap:Log→Snap}
    (ha:allowed (L.take i.val) L[i.val].1) (hf:Frozen L root j) (hj:j≤ i.val)
    {choose:ProjectedPending.Past (L.take i.val)→Option Group}
    (he:f (L.take i.val) L[i.val].1=labelAt S (L.take i.val) (j,root) choose)
    (hs : ∀ v,ProjectedSetup.agrees (ProjectedPending.earlierKeys (L.take i.val)) L v →
      choose v=some (record A h₀ l snap)) :
    Issued A h₀ f L (Θ S root j) i l snap:=by
  have hlen:j≤(L.take i.val).length:=by rw [List.length_take]; have:=i.isLt; omega
  let z:Label S (L.take i.val):=⟨root,j,hlen,hf.take hj⟩
  refine ⟨ha,z,⟨⟨z,choose⟩,?_,rfl,hs⟩,hf,rfl⟩
  have hv:(j,root).1≤(L.take i.val).length∧Frozen (L.take i.val) (j,root).2 (j,root).1 :=
    ⟨hlen,hf.take hj⟩
  rw [he,labelAt,dite_eq_left hv]
variable {s:Samples} {rd:CompactB.Reader} {is:List (Fin L.length)}
theorem head_schedule (hc : ¬Bad L) (hs:SampleLog L d rd s)
    (hj:j < L.length) (hk:L[j].1=rustKey d (pqDomain ++ s.root.toList))
    (hf:Frozen L s.root j)
    (hz:Labels L .middleB3 0 is) :
    Scheduled headerFamily base (plan S base R r) (Θ S s.root j) (header S L j s d is):=by
  intro i n l _ hi hframe hlen
  have ht:terminal (L.take i.val) L[i.val].1 .middleB3 n:=by
    simpa only [Nat.zero_add] using hz n i hi
  have ha:allowed (L.take i.val) L[i.val].1:=hz.fresh (.inl rfl) hi hlen
  change Frame L i d (terminalPayloads s.root s.values) (canonical S L s.root j)
    headSketch n l at hframe
  obtain ⟨ps,b,us,js,e,hp,rfl,hr,he,hm⟩:=hframe
  have hl (p:Bytes) (h:p∈ps):32+p.length∈terminalLengths ++ continuationLengths:=by
    apply List.mem_append_left
    rw [← terminal_sizes s.root hs.size,hp]
    exact List.mem_map_of_mem (List.mem_append_left _ h)
  obtain ⟨htag,hji⟩:=headerStamp_eq (at_cut L i) hc hr hl he ht.1 hp.symm hj hk
  obtain ⟨_,hd,hu,_⟩:=replay_preceding (at_cut L i) hc hr hl he ht.1
  have hj':j≤ i.val:=by rw [List.length_take] at hji; omega
  have hh:historyAt (L.take i.val) L[i.val].1 ps.length
      (canonical S L s.root j) headSketch=l:=by
    unfold historyAt
    dsimp only
    rw [hu,hd]
    exact hm
  refine label_issue S ha hf hj' (choose:=fun _ => some (record headerFamily base l
      (fun _ => blank))) ?_ (fun _ _ => rfl)
  rw [plan_eq S base R r (at_clean hc i) ht,selectAt,ite_eq_left rfl]
  simp only [htag,canonical_at S hj',hh]
variable {vk c last:Digest} {packet:ByteArray} {x:Input}
  {a:WireRows} {ys:ℕ→FE2} {b:ℕ}
def snapFor (S:Scheme) (s:Samples) (j n:ℕ):Log→Snap :=
  if n=110 then fun M => snapshot S M s.root j else fun _ => blank
theorem tail_issue (hc : ¬Bad L)
    (hv:Verified L vk c packet x) (hj:DateAt L packet x j)
    (hy:suffixData S base R r hv j=(x.opening.core.samples,j,a,ys,b))
    (hf:Frozen L x.opening.core.samples.root j)
    (hh:headerPost (replies x.opening.core.samples)
      (start S L j x.opening.core.samples base))
    (hb:x.opening.core.second.carry.draw∉wireBad x.opening.core.samples
      (start S L j x.opening.core.samples base) a ys b)
    (ht:terminal (L.take i.val) L[i.val].1 .middleCarry n)
    (hlen:32 < L[i.val].1.size)
    (hframe:Frame L i x.opening.core.second.carry.draw (tailPayloads x.opening.core.suffix)
      (fun _ => []) tailSketch n l) :
    let o:=x.opening
    let s:=o.core.samples
    let pre:=start S L j s base
    let A:=suffixFamily s pre a ys b pre.length o.core.second.carry.draw
      hh (wire_gate hv.opening.core) hb
    Issued A pre (plan S base R r) L (Θ S s.root j) i l (snapFor S s j n):=by
  have ha:allowed (L.take i.val) L[i.val].1:=⟨hlen,_,n,.inr rfl,ht⟩
  obtain ⟨ps,u,us,js,e,hp,rfl,hr,he,hm⟩:=hframe
  have hl (p:Bytes) (h:p∈ps):32+p.length∈terminalLengths ++ continuationLengths:=by
    apply List.mem_append_right
    rw [← tail_lengths x.opening.core.suffix,hp]
    exact List.mem_map_of_mem (List.mem_append_left _ h)
  obtain ⟨hd,hd',hu,hx⟩:=replay_preceding (at_cut L i) hc hr hl he ht.1
  obtain ⟨htag,hji⟩:=stamp_eq (at_cut L i) hc hv hj (Nat.succ_pos _) hx
  have hj':j≤ i.val:=by rw [List.length_take] at hji; omega
  have hL:historyAt (L.take i.val) L[i.val].1 ps.length (fun _ => []) tailSketch=l:=by
    unfold historyAt
    dsimp only
    rw [hu,hd']
    exact hm
  let draw:=x.opening.core.second.carry.draw
  let choose:=fun v => chooseTail S base (L.take i.val) draw l ps.length
      (ProjectedSwitch.earlier S base R r (L.take i.val) v draw)
  refine label_issue S ha hf hj' (choose:=choose) ?_ ?_
  · rw [plan_eq S base R r (at_clean hc i) ht,selectAt,ite_eq_right (by intro heq; cases heq)]
    simp only [hd,htag,hL]
    rfl
  · intro v hag
    have hr':=earlier_eq S base R r (at_cut L i) hc hag hv hj (Nat.succ_pos _) hx
    unfold choose draw
    rw [hr',hy,chooseTail,start_at S base _ hj',chooseAt,dite_eq_left (And.intro hh
      (And.intro (wire_gate hv.opening.core) hb))]
    rfl
end
end Lvm6.ProjectedTerminalPlan
end

-- ProjectedTerminalPrefix.lean
section
namespace Lvm6.ProjectedTerminalPrefix
open RecursionFast Lvm Lvm.Bip
open Lvm.FS hiding Bad
open LeanVM.Parameters
open LeanVM.Protocol.Compile (Ev VerifierProgram EndsMove commits)
open Lvm6.Whir Lvm6.Params17BS Lvm6.ProjectedTerminalSnap Lvm6.ProjectedTerminalSpec
open ProjectedTranscript ProjectedTerminalReceipt ProjectedTerminalIssue
open ProjectedTerminalBank ProjectedTerminalClaims ProjectedTerminalGroups
open ProjectedTerminalWire Lvm6.V ProjectedParser ProjectedTerminalTrace ProjectedTerminalShapes
open ProjectedLedger ProjectedMatrix ProjectedMatrix.Puncture
open ProjectedTerminalLabel ProjectedOrigin ProjectedTerminalDates
open ProjectedTerminal
open ProjectedSwitch ProjectedTerminalPlan
open ProjectedFront (Input Verified)
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
variable {L:Log} {S:Scheme} {f:Plan S} {θ:Log→Amb}
  {α:Type} {p:VerifierProgram α} {Pre:List Ev→Prop} {Post:α→List Ev→Prop}
  {A:ASpecFam p Pre Post εIB_enn} {h₀:List Ev} {C:Context L}
  {l:List Ev} {d a₀ a₁:Digest}
  {off:ℕ} {b:Bytes} {ps us:List Bytes} {is js:List (Fin L.length)}
  {g₀ g₁:Fin L.length}
structure Final (C:Context L) (l:List Ev) (a₀ a₁:Digest)
    (g₀ g₁:Fin L.length):Prop where
  first:L[g₀.val].2=a₀
  second:L[g₁.val].2=a₁
  key:L[g₁.val].1=rustKey L[g₀.val].2 []
  bytes:32 < L[g₀.val].1.size
  frame:Frame L g₀ C.init C.payloads C.W C.shape 110 l
theorem finish
    (h:Progress A h₀ f θ C [] [none,none] [a₀,a₁] l d off b ps us is js)
    (h₀':C.indices[110]? = some g₀) (h₁':C.indices[111]? = some g₁)
    (hl:C.limit=110) (hm:EndsMove l):Final C l a₀ a₁ g₀ g₁:=by
  have hlen:ps.length=110:=by simpa only [List.filterMap_nil,List.length_nil,
    Nat.add_zero,hl] using h.left
  have hlen':=(rustTrace_length h.prior).trans hlen
  have hjs:js=[g₀,g₁]:=by
    have hh:=congrArg List.length h.draws
    simp only [List.filterMap_nil,List.nil_append,ProjectedParser.answers,List.length_cons,
      List.length_nil,List.length_map] at hh
    have h0:js[0]? = some g₀:=by
      rw [h.path,List.getElem?_append_right hlen'.le,hlen'] at h₀'
      exact h₀'
    have h1:js[1]? = some g₁:=by
      rw [h.path,List.getElem?_append_right (by omega),hlen'] at h₁'
      exact h₁'
    cases js with
    | nil => contradiction
    | cons i js =>
      cases js with
      | nil => contradiction
      | cons k js =>
        have hz:js=[]:=List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hh; omega)
        rw [hz,Option.some.inj (show some i=some g₀ from h0),
          Option.some.inj (show some k=some g₁ from h1)]
  have ha:=h.draws
  have ht:=h.future
  have he:=h.bytes
  have hs:=h.lengths
  have n₀:b≠[]:=(h.mode (by intro h'; rw [h'] at hm; exact hm)).mp hm
  rw [hjs] at ha ht
  change [a₀,a₁]=[L[g₀.val].2,L[g₁.val].2] at ha
  simp only [List.cons.injEq] at ha
  cases us with
  | nil => contradiction
  | cons u us =>
    cases us with
    | nil => exact False.elim ht.2
    | cons v us =>
      have n:=rustTrace_length ht
      have hz:us=[]:=List.length_eq_zero_iff.mp (by simp only [List.length_cons,List.length_nil] at n; omega)
      subst us
      simp only [List.filterMap_nil,List.nil_append,List.map_cons,List.map_nil,fits,
        Bool.and_eq_true,beq_iff_eq] at hs
      have hv:v=[]:=List.length_eq_zero_iff.mp (by omega)
      subst v
      rw [List.flatten_cons,List.append_assoc] at he
      obtain ⟨rfl,he⟩:=List.append_inj he (by omega)
      have hq:32 < L[g₀.val].1.size:=by
        rw [ht.1,rust_size]
        exact Nat.lt_add_of_pos_right (List.length_pos_iff.mpr n₀)
      refine ⟨ha.1.symm,ha.2.1.symm,ht.2.1,hq,?_⟩
      rw [← hlen]
      exact clear_move (C:=C) h.pieces h.prior ht.1 h.shape
variable {pub:Public} {prev:Digest} {packet:ByteArray} {o:Opening}
  {last:Digest}
theorem pair (h:ParsedLog L pub prev packet o) :
    o.terminalDraws.drop 110 =
      [o.terminalDraws.getD 110 default,o.terminalDraws.getD 111 default]:=by
  have hl:=(tail_gates h.terminal.passes).1
  apply List.ext_getElem
  · simp [hl]
  · intro i hi hi'
    simp only [List.length_cons,List.length_nil] at hi'
    interval_cases i <;> simp [List.getD_eq_getElem?_getD,hl]
theorem reach {q:VerifierProgram α}
    (h:ParsedLog L pub prev packet o) (hc : ¬Bad L)
    (hb:bank f L < 1) (hv:valid L) (hp:Pre h₀)
    (ht:rustTrace L o.core.second.carry.draw (tailPayloads o.core.suffix) is last)
    (hr:o.terminalDraws=ProjectedParser.answers L is)
    (h₀':is[110]? = some g₀) (h₁':is[111]? = some g₁)
    (hz:Scheduled A h₀ f θ (ProjectedTerminalShapes.tail L o last is))
    (ha:p.after (before o)=some q)
    (he:EndsMove (before o)) :
    (∃ d,State A h₀ f L θ (before o) d) ∧
      Final (ProjectedTerminalShapes.tail L o last is) (before o) (o.terminalDraws.getD 110 default)
        (o.terminalDraws.getD 111 default) g₀ g₁:=by
  let C:=ProjectedTerminalShapes.tail L o last is
  let ds:=[o.terminalDraws.getD 110 default,o.terminalDraws.getD 111 default]
  have hh:(beforeTape o).filterMap draw? ++ ds=ProjectedParser.answers L C.indices:=by
    unfold ds
    rw [before_order h,← pair h,List.take_append_drop]
    exact hr
  have hl:fits ((beforeTape o).filterMap span? ++ [none,none]) 8 8
      (C.payloads.map fun p => 32+p.length)=true:=by
    change fits _ _ _ ((tailPayloads o.core.suffix).map _)=true
    rw [tail_lengths,← tail_spans h]
    exact suffix_fits h
  have hx:(List.filterMap draw? (beforeTape o)).length=C.limit:=by
    rw [before_order h,List.length_take,(tail_gates h.terminal.passes).1]
    rfl
  have hm:finalDomain ++ (Lvm.Replay.bl C.π).drop 8=C.payloads.flatten ++ C.suffix:=by
    change finalDomain ++ (Lvm.Replay.bl (suffixBytes o)).drop 8 =
      (tailPayloads o.core.suffix).flatten ++ _
    rw [suffixBytes,Lvm.Replay.bl,List.toList_toArray,tailPayloads,List.flatten_cons,
      List.append_assoc,List.append_assoc,List.drop_left' (by rfl:finalDomain.length=8)]
    simp only [List.append_assoc]
    rfl
  obtain ⟨d',_,_,_,_,_,_,hdone⟩:=launch (C:=C) (tr:=beforeTape o) (off:=8)
    finalDomain rfl hp ht hh hl hm (before_first h) (tail_before h).symm hx hc hz hb hv ha
    (quiet_before o) (before_good o)
  exact ⟨⟨d',hdone.state⟩,finish hdone h₀' h₁' rfl he⟩
end
end Lvm6.ProjectedTerminalPrefix
end

-- ProjectedTerminalAccepted.lean
section
namespace Lvm6.ProjectedTerminalAccepted
open RecursionFast Lvm Lvm.Bip
open Lvm.FS hiding Bad
open LeanVM.Parameters
open LeanVM.Protocol.Compile (Ev VerifierProgram EndsMove commits)
open Lvm6.Whir Lvm6.Params17BS Lvm6.ProjectedTerminalSnap Lvm6.ProjectedTerminalSpec
open ProjectedTranscript ProjectedTerminalReceipt ProjectedTerminalIssue
open ProjectedTerminalBank ProjectedTerminalClaims ProjectedTerminalGroups
open ProjectedTerminalWire Lvm6.V ProjectedParser ProjectedTerminalTrace ProjectedTerminalShapes
open ProjectedLedger ProjectedMatrix ProjectedMatrix.Puncture
open ProjectedTerminalLabel ProjectedOrigin ProjectedTerminalDates
open ProjectedTerminal
open ProjectedSwitch ProjectedTerminalPlan
open ProjectedFront (Input Verified)
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
variable {L:Log} {j:ℕ} {d:Digest} {rd:CompactB.Reader}
  {x:Input} {vk c:Digest} {packet:ByteArray}
  {S:Scheme} {base:Headers} {R:Outer} {r:Middle}
theorem header_ok (hc : ¬Bad L) (hv:valid L)
    (hb:bank (plan S base R r) L < 1)
    (hp:(commits base).length=2)
    (h:Verified L vk c packet x) (hj:DateAt L packet x j) :
    headerPost (replies x.opening.core.samples) (fullHeader S base L x j):=by
  obtain ⟨d,rd,hi,hs,_,hj',hk⟩:=hj.ready
  obtain ⟨is,ht,ha⟩:=hs.tape
  let s:=x.opening.core.samples
  let C:=ProjectedTerminalShapes.header S L j s d is
  have hf:Frozen L s.root j:=freeze (i:=⟨j,hj'⟩) hc hk
  have hz:=head_schedule S base R r hc hs hj' hk hf (header_labels hc hi hs ht)
  have hw:=wellShaped_wordOfMchg S (L.take j) 2 (ci s.root)
  have ha':=header_after hs C.W
  have hq:=quiet_header hw s
  have hd:(tape s).filterMap draw? ++ []=ProjectedParser.answers L C.indices:=by
    rw [List.append_nil,header_order hs,ha]
    rfl
  have hn:(tape s).filterMap span? ++ []=headSketch:=by
    rw [List.append_nil,head_spans hs]
  have hl:fits ((tape s).filterMap span? ++ []) 0 8
      (C.payloads.map fun p => 32+p.length)=true:=by
    change fits _ _ _ ((terminalPayloads s.root s.values).map _)=true
    rw [List.append_nil,terminal_sizes s.root hs.size]
    exact header_fits hs.checked
  have hx:(List.filterMap draw? (tape s)).length=C.limit:=by
    rw [header_order hs]
    exact eq_of_beq (Bool.and_eq_true _ _ |>.mp hs.checked).1
  have hm:pqDomain ++ (Lvm.Replay.bl C.π).drop 0=C.payloads.flatten ++ C.suffix:=by
    simp [C,ProjectedTerminalShapes.header,Lvm.Replay.bl,ProjectedTerminalWire.headerBytes,terminalPayloads]
  obtain ⟨d',_,_,_,_,_,_,hdone⟩:=launch (C:=C) (tr:=tape s) (off:=0) pqDomain rfl hp
    ht hd hl hm (by simp [tape]) hn.symm hx hc hz hb hv ha' hq (head_good s)
  exact hdone.state.finish hb hv hq ha'
variable {pub:Public} {prev:Digest} {o:Opening}
  {a:WireRows} {ys:ℕ→FE2} {b:ℕ} {g₀ g₁:Fin L.length} {f:Plan S}
  {pre:List Ev}
theorem end_before (o:Opening):EndsMove (before o):=by
  simp [EndsMove,ProjectedTerminalSpec.before,beforeTape,events,NV.val,event]
theorem snap_live {i:Fin L.length} (hs:LastLayout S)
    (hf:Frozen L o.core.samples.root j) (hj:j≤ i.val)
    (hc:(commits pre)[2]? = some (22,32,canonical S L o.core.samples.root j)) :
    SnapOKθ (Θ S o.core.samples.root j (L.take i.val)) pre
      (snapshot S (L.take i.val) o.core.samples.root j):=by
  have hl:j≤(L.take i.val).length:=by rw [List.length_take]; have:=i.isLt; omega
  exact snap_ok hs hl (hf.take hj) (by rwa [canonical_at S hj])
theorem two_draws {Pre Post} {A:ASpecFam (program o.core a ys b) Pre Post εIB_enn}
    (hs:LastLayout S) (h:ParsedLog L pub prev packet o)
    (hc : ¬Bad L) (hv:valid L) (hb:bank f L < 1)
    (hd:Dates L o j g₀.val g₁.val)
    (hy:(commits pre)[2]? = some (22,32,canonical S L o.core.samples.root j))
    (ht:check o a ys b=true)
    (he:L[g₁.val].1=rustKey L[g₀.val].2 [])
    (h₀:chalOf L[g₀.val].2=first o) (h₁:chalOf L[g₁.val].2=second o)
    (hstate:State A pre f L (Θ S o.core.samples.root j) (before o) d)
    (hi:Issued A pre f L (Θ S o.core.samples.root j) g₀ (before o)
      (fun M => snapshot S M o.core.samples.root j)) :
    Post true (pre ++ suffixEvents o):=by
  let c₀:=Ev.sample (chalOf L[g₀.val].2)
  let c₁:=Ev.sample (chalOf L[g₁.val].2)
  let sn:=fun M => snapshot S M o.core.samples.root j
  let M₀:=L.take g₀.val
  let M₁:=L.take g₁.val
  let Θ':=Θ S o.core.samples.root j
  obtain ⟨k,hk⟩:=just_before h ht
  rw [← h₀,← h₁] at hk
  change (program o.core a ys b).after (before o ++ [c₀,c₁])=_ at hk
  rw [show before o ++ [c₀,c₁]=(before o ++ [c₀]) ++ [c₁] by simp] at hk
  obtain ⟨k₁,hk₁⟩:=unstep hk
  obtain ⟨k₀,hk₀⟩:=unstep hk₁
  have hm:=before_commits h pre
  have hm₁:commits (pre ++ (before o ++ [c₀]))=commits pre:=by
    rw [← List.append_assoc,Scheme.commits_append (pre ++ before o),hm]
    exact List.append_nil _
  have hm₂:commits (pre ++ (before o ++ [c₀] ++ [c₁]))=commits pre:=by
    rw [← List.append_assoc,Scheme.commits_append (pre ++ (before o ++ [c₀])),hm₁]
    exact List.append_nil _
  have hstart:=hstate.begin_draw (end_before o) hi (quiet_before o) hk₀
    (snap_transport hm (snap_live hs hd.frozen hd.earlier hy))
  have hreach (θ:Amb) (h₀:SnapOKθ θ pre (sn M₀)) :
      AReachθ θ (program o.core a ys b) pre [] (before o ++ [c₀]) [sn M₀]:=by
    have hr:=quiet_reach θ pre (quiet_before o) hk₀
    rw [before_trail] at hr
    exact hr.sample _ _ hk₀ (snap_transport hm h₀)
  have hs₀:SnapOKθ (Θ' M₁) pre (sn M₀):=by
    have hℓ:g₀.val≤M₁.length:=by
      change _≤(L.take _).length
      rw [List.length_take,Nat.min_eq_left g₁.isLt.le]
      exact hd.later.le
    have hj:=hd.earlier.trans hd.later.le
    have ha:=snapshot_at hs hd.earlier hℓ (hd.frozen.take hj)
      (h:=pre) (by rwa [canonical_at S hj])
    unfold M₁ at ha
    rw [List.take_take,Nat.min_eq_left hd.later.le] at ha
    exact ha
  have hstep:=ProjectedTerminalClaims.step hstart hc (cont_order hc rfl he) he
    ⟨⟨_,hk₁⟩,hreach _ hs₀,snap_transport hm₁
      (snap_live hs hd.frozen (hd.earlier.trans hd.later.le) hy)⟩
  have hlt:potential A (Θ' L) pre (before o ++ [c₀] ++ [c₁]) [sn M₀,sn M₁] < 1:=by
    refine get_bound hstep hb hv (List.take_prefix ..) ?_
    change ¬∃ v,(program o.core a ys b).after (before o ++ [c₀] ++ [c₁])=some (.sample v)
    rw [hk]
    simp
  have hfull:=hreach (Θ' L)
    (snapshot_at hs hd.earlier (hd.later.le.trans hd.len.le) hd.frozen hy)
  have hr:=hfull.sample (sn M₁) (chalOf L[g₁.val].2) hk₁
    (snap_transport hm₁ (snapshot_at hs (hd.earlier.trans hd.later.le) hd.len.le hd.frozen hy))
  have ha:AnsOK (pre ++ (before o ++ [c₀] ++ [c₁])) [sn M₀,sn M₁] 2 (ps o) (rows o):=by
    unfold AnsOK
    rw [hm₂]
    exact answer_mem hs h hv.2.1 hd hy
  have hfinal:=lt_of_le_of_lt (answer_price A hr hk ha) hlt
  have heq:before o ++ [c₀] ++ [c₁] ++ [.query (rows o)]=suffixEvents o:=by
    rw [split_events h,← h₀,← h₁]
    simp [c₀,c₁]
  have hr':=hr.query hk ha
  change AReachθ _ _ _ _ (before o ++ [c₀] ++ [c₁] ++ [.query (rows o)]) _ at hr'
  change potential A (Θ' L) pre (before o ++ [c₀] ++ [c₁] ++ [.query (rows o)]) _ < 1 at hfinal
  rw [heq] at hr' hfinal
  exact (post_or_paid A hr' (suffix_after h ht)).resolve_right (ne_of_lt hfinal)
end
end Lvm6.ProjectedTerminalAccepted
end

-- ProjectedTerminalFinal.lean
section
namespace Lvm6.ProjectedTerminalFinal
open RecursionFast Lvm Lvm.Bip
open Lvm.FS hiding Bad
open LeanVM.Parameters
open LeanVM.Protocol.Compile (Ev VerifierProgram EndsMove commits)
open Lvm6.Whir Lvm6.Params17BS Lvm6.ProjectedTerminalSnap Lvm6.ProjectedTerminalSpec
open ProjectedTranscript ProjectedTerminalReceipt ProjectedTerminalIssue
open ProjectedTerminalBank ProjectedTerminalClaims ProjectedTerminalGroups
open ProjectedTerminalWire Lvm6.V ProjectedParser ProjectedTerminalTrace ProjectedTerminalShapes
open ProjectedLedger ProjectedMatrix ProjectedMatrix.Puncture
open ProjectedTerminalLabel (Labels suffix_labels)
open ProjectedOrigin ProjectedTerminalDates
open ProjectedTerminal ProjectedTerminalAccepted
open ProjectedSwitch ProjectedTerminalPlan
open ProjectedFront (Input Verified)
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
variable {L:Log} {j:ℕ} {d:Digest} {rd:CompactB.Reader}
  {x:Input} {vk c:Digest} {packet:ByteArray}
  {S:Scheme} {base:Headers} {R:Outer} {r:Middle}
variable {is:List (Fin L.length)} {last:Digest} {g₀ g₁:Fin L.length}
  {a:WireRows} {ys:ℕ→FE2} {b:ℕ}
theorem times (h:Verified L vk c packet x) (hj:DateAt L packet x j)
    (hc : ¬Bad L) (hr : ¬ProjectedRetro.Retro L)
    (ht:rustTrace L x.opening.core.second.carry.draw
      (tailPayloads x.opening.core.suffix) is last)
    (ha:x.opening.terminalDraws=ProjectedParser.answers L is) :
    ∃ g₀ g₁:Fin L.length,is[110]? = some g₀∧is[111]? = some g₁ ∧
      Dates L x.opening j g₀.val g₁.val:=by
  obtain ⟨_,_,_,hs,_,hj',hk⟩:=hj.ready
  obtain ⟨j',g₀,g₁,hk',h₀,h₁,hd⟩:=ProjectedTerminalStamp.draw_dates hs h.opening hc ht
    (fun i _ hg => ProjectedRetro.early (i:=i) h.opening hc ht ha hg hr)
  have hh:(L.map Prod.fst).Nodup:=by by_contra hn; exact hc (.inl hn)
  have he:j=j'.val:=(hh.getElem_inj_iff (hi:=by simpa using hj')
      (hj:=by simpa using j'.isLt)).mp (by simpa only [List.getElem_map] using hk.trans hk'.symm)
  rw [he]
  exact ⟨g₀,g₁,h₀,h₁,hd⟩
theorem end_of_tape {Pre Post}
    {p:VerifierProgram Bool} {A:ASpecFam p Pre Post εIB_enn}
    {pre:List Ev} {f:Plan S}
    (h:Verified L vk c packet x) (hc : ¬Bad L)
    (hv:valid L) (hb:bank f L < 1)
    (ht:rustTrace L x.opening.core.second.carry.draw
      (tailPayloads x.opening.core.suffix) is last)
    (ha:x.opening.terminalDraws=ProjectedParser.answers L is)
    (h₀:is[110]? = some g₀) (h₁:is[111]? = some g₁)
    (hp:Pre pre)
    (hIss : ∀ (i:Fin L.length) (n:ℕ) (l:List Ev),is[n]? = some i →
      Frame L i x.opening.core.second.carry.draw (tailPayloads x.opening.core.suffix)
        (fun _ => []) tailSketch n l→32 < L[i.val].1.size →
      Issued A pre f L (Θ S x.opening.core.samples.root j) i l
        (snapFor S x.opening.core.samples j n))
    {q:VerifierProgram Bool} (hq:p.after (before x.opening)=some q) :
    let o:=x.opening
    let θ:=Θ S o.core.samples.root j
    (∃ d,State A pre f L θ (before o) d) ∧
    Issued A pre f L θ g₀ (before o) (fun M => snapshot S M o.core.samples.root j) ∧
    L[g₁.val].1=rustKey L[g₀.val].2 [] ∧
    chalOf L[g₀.val].2=first o∧chalOf L[g₁.val].2=second o:=by
  let C:=ProjectedTerminalShapes.tail L x.opening last is
  have hz:Scheduled A pre f (Θ S x.opening.core.samples.root j) C:=by
    intro i n l hn hi hf hlen
    have h':=hIss i n l hi hf hlen
    change n < 110 at hn
    rwa [snapFor,ite_eq_right (ne_of_lt hn)] at h'
  obtain ⟨st,fin⟩:=ProjectedTerminalPrefix.reach h.opening hc hb hv hp ht ha h₀ h₁ hz hq
    (end_before x.opening)
  have hi:=hIss g₀ 110 _ h₀ fin.frame fin.bytes
  rw [snapFor,ite_eq_left rfl] at hi
  exact ⟨st,hi,fin.key,congrArg chalOf fin.first,congrArg chalOf fin.second⟩
theorem readout
    (hs:LastLayout S) (hp:(commits base).length=2)
    (h:Verified L vk c packet x) (hj:DateAt L packet x j)
    (hc : ¬Bad L) (hv:valid L) (hr : ¬ProjectedRetro.Retro L)
    (hpaid:bank (plan S base R r) L < 1)
    (hy:suffixData S base R r h j=(x.opening.core.samples,j,a,ys,b))
    (hb:x.opening.core.second.carry.draw∉wireBad x.opening.core.samples
      (fullHeader S base L x j) a ys b)
    (ht:check x.opening a ys b=true) :
    let s:=x.opening.core.samples
    let pre:=fullHeader S base L x j
    Readout (ProjectedTerminalWire.word pre) (gv (replies s).1) (replies s).2
      a ys b pre.length (pre ++ suffixEvents x.opening):=by
  let o:=x.opening
  let s:=o.core.samples
  let pre:=fullHeader S base L x j
  have hh:=header_ok hc hv hpaid hp h hj
  let A:=suffixFamily s pre a ys b pre.length o.core.second.carry.draw hh
    (wire_gate h.opening.core) hb
  obtain ⟨last,is,hTape,hAnswers⟩:=h.opening.terminal.tape
  obtain ⟨u,v,hu,hv',hd⟩:=times h hj hc hr hTape hAnswers
  obtain ⟨_,_,_,_,ho,_,_⟩:=hj.ready
  have hz:=suffix_labels hc h.opening (payload_span ho).1 hTape
  obtain ⟨k,hk⟩:=just_before h.opening ht
  rw [show before o ++ [.sample (first o),.sample (second o)] =
      (before o ++ [.sample (first o)]) ++ [.sample (second o)] by simp] at hk
  obtain ⟨_,hk₁⟩:=unstep hk
  obtain ⟨_,hk₀⟩:=unstep hk₁
  have hi (i:Fin L.length) (n:ℕ) (l:List Ev) (hm:is[n]? = some i)
      (hf:Frame L i o.core.second.carry.draw (tailPayloads o.core.suffix)
        (fun _ => []) tailSketch n l) (hlen:32 < L[i.val].1.size) :
      Issued A pre (plan S base R r) L (Θ S s.root j) i l (snapFor S s j n):=by
    have hterm:=hz n i hm
    rw [Nat.zero_add] at hterm
    exact tail_issue S base R r hc h hj hy hd.frozen hh hb hterm hlen hf
  obtain ⟨⟨d,st⟩,he,hkey,h₀,h₁⟩:=end_of_tape (p:=program o.core a ys b)
    (A:=A) (pre:=pre) h hc hv hpaid hTape hAnswers hu hv' ⟨rfl,rfl⟩ hi hk₀
  have hz':=two_draws (A:=A) hs h.opening hc hv hpaid hd (start_commit S L j s hp)
    ht hkey h₀ h₁ st he
  exact (hz' rfl).2
open ProjectedRun (lastTape lastRead Terms auth₁ terminalCheck)
open ProjectedPending (Decide)
theorem checked (hs:LastLayout S) (hp:(commits base).length=2)
    (h:Verified L vk c packet x) (hj:DateAt L packet x j)
    (hc : ¬Bad L) (hv:valid L) (hr : ¬ProjectedRetro.Retro L)
    (hpaid:bank (plan S base R r) L < 1) {hvalid:ProjectedSwitch.Valid r}
    {fallback:Decide} (hcarry:Covered S base R hvalid fallback L)
    (ht:terminalCheck x.opening r (nextLog R h) (auth₁ h.opening)=true) :
    let z:=secondLog R h (fullHeader S base L x j)
    Last.result z.s z.header r z.weight z.score (Last.uniq (lastTape x.opening.core))
      (Last.answers (lastRead (Terms.middle x.opening.core)) (auth₁ h.opening))
      z.header.length (z.header ++ suffixEvents x.opening):=by
  let z:=secondLog R h (fullHeader S base L x j)
  let t:=lastTape x.opening.core
  let y:=Last.answers (lastRead (Terms.middle x.opening.core)) (auth₁ h.opening)
  let a:=Last.rows r z.weight (Last.uniq t)
  let ys:=Last.ys z.score y
  have hb:=paid_middle_carry S base R hvalid fallback hc hcarry h hj
  exact readout (a:=a) (ys:=ys) (b:=(Last.querySet t).card)
    hs hp h hj hc hv hr hpaid rfl hb ht
end
end Lvm6.ProjectedTerminalFinal
end
