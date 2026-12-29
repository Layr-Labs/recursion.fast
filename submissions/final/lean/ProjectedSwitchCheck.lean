import ProjectedSwitchRun

-- ProjectedSwitchOpened.lean
section
namespace Lvm6.ProjectedRun
open LeanVM.Parameters Finset RecursionFast
open ProjectedLedger ProjectedParser ProjectedMatrix ProjectedMatrix.Puncture
open ProjectedTerminal (fromProjected readProjected fromProjected_eq)
open Lvm (FE2 FK)
open Lvm.FS (Bytes)
open Lvm6.V (FClaim fe2OfAns)
open ProjectedSwitch (Outer Middle)
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
noncomputable section
open ProjectedTranscript
variable {b:ℕ} {cfg:Config} {R:Outer} {r:Middle}
  {A:Fin (2^22)→Fin 3→Digest} {B:Fin (2^21)→Digest}
  {L:Log} {root:Digest} {rs:List OpenRow}
structure Setup (L:Log) (A:Fin (2^22)→Fin 3→Digest) (B:Fin (2^21)→Digest):Prop where
  outer : ∀ (i:Fin (2^22)) (j:Fin 3) d,(setupKey .outer i.val j.val,d)∈L→d=A i j
  middle : ∀ (i:Fin (2^21)) d,(setupKey .middle i.val 0,d)∈L→d=B i
private theorem three {x y z:ByteArray} {ds:List Digest}
    (h:List.Forall₂ (fun k d => (k,d)∈L) [x,y,z] ds) :
    ∃ a b c,ds=[a,b,c]∧(x,a)∈L∧(y,b)∈L∧(z,c)∈L:=by
  cases h with
  | cons ha h =>
    cases h with
    | cons hb h =>
      cases h with
      | cons hc h =>
        cases h
        exact ⟨_,_,_,rfl,ha,hb,hc⟩
theorem outerSetup (h:Setup L A B) (j:Fin (2^22)) (row:OpenRow)
    (hj:row.index=j.val) (hr:LeafLog L .outer row) :
    row.setup=List.ofFn (A j):=by
  have ht:=hr.setup
  rw [hj] at ht
  obtain ⟨a,b,c,he,ha,hb,hc⟩:=three (x:=setupKey .outer j.val 0)
    (y:=setupKey .outer j.val 1) (z:=setupKey .outer j.val 2) ht
  rw [he,h.outer j 0 a ha,h.outer j 1 b hb,h.outer j 2 c hc]
  rfl
theorem middleSetup (h:Setup L A B) (j:Fin (2^21)) (row:OpenRow)
    (hj:row.index=j.val) (hr:LeafLog L .middle row):row.setup=[B j]:=by
  have ht:=hr.setup
  rw [hj] at ht
  change List.Forall₂ _ [setupKey .middle j.val 0] row.setup at ht
  have ht' : ∃ d,row.setup=[d]∧(setupKey .middle j.val 0,d)∈L:=by
    generalize row.setup=ds at ht ⊢
    cases ht with
    | cons hd ht =>
      cases ht
      exact ⟨_,rfl,hd⟩
  obtain ⟨d,he,hd⟩:=ht'
  rw [he,h.middle j d hd]
theorem outerTable_eq {v:ProjectedSwitch.Tape}
    (hc:Aligned cfg A B R r) (hs:Setup L A B)
    (hm:Authenticated L .outer root (List.ofFn v) rs)
    (i:Fin (ProjectedSwitch.querySet v).card) :
    decode (outerTable cfg (ProjectedSwitch.openedRows hm) i) =
      ProjectedSwitch.opening R (ProjectedSwitch.uniq v i):=by
  have hh:=ProjectedSwitch.Query.openedRows_index hm i
  have hrow:ProjectedSwitch.openedRows hm i∈rs:=List.get_mem ..
  have he:=outerSetup hs _ (ProjectedSwitch.openedRows hm i) hh (hm.paths _ hrow).1
  have hj:rowIndex 22 (ProjectedSwitch.openedRows hm i)=ProjectedSwitch.uniq v i:=by
    apply Fin.ext
    simp only [rowIndex,ProjectedSwitch.openedRows,hh]
    exact Nat.mod_eq_of_lt (ProjectedSwitch.uniq v i).isLt
  rw [outerTable,store_id]
  rw [he,hj]
  exact funext (hc.outer _)
theorem middleTable_eq {v:ProjectedSwitch.Last.Tape}
    (hc:Aligned cfg A B R r) (hs:Setup L A B)
    (hm:Authenticated L .middle root (List.ofFn v) rs)
    (i:Fin (ProjectedSwitch.Last.querySet v).card) :
    decode (middleTable cfg (ProjectedSwitch.Query.openedRows hm) i) =
      ProjectedSwitch.coefs r (ProjectedSwitch.Last.uniq v i):=by
  have hh:=ProjectedSwitch.Query.openedRows_index hm i
  have hrow:ProjectedSwitch.Query.openedRows hm i∈rs:=List.get_mem ..
  have he:=middleSetup hs _ _ hh (hm.paths _ hrow).1
  have hj:rowIndex 21 (ProjectedSwitch.Query.openedRows hm i)=ProjectedSwitch.Last.uniq v i:=by
    apply Fin.ext
    simp only [rowIndex,hh]
    exact Nat.mod_eq_of_lt (ProjectedSwitch.Last.uniq v i).isLt
  rw [middleTable,store_id]
  rw [he,hj]
  exact funext (hc.middle _)
def firstRead (f:Terms 60 16) :=
  ProjectedSwitch.readQuery (decode f.t₀) (FE2.toE2 f.x₀) (decode f.t₁) (FE2.toE2 f.x₁)
    (decode f.t₂) (FE2.toE2 f.x)
def lastRead (f:Terms 0 12) :=
  ProjectedSwitch.Last.readQuery (decode f.t₀) (FE2.toE2 f.x₀) (decode f.t₁) (FE2.toE2 f.x₁)
    (decode f.t₂) (FE2.toE2 f.x)
theorem firstAnswers_eq {v:ProjectedSwitch.Tape}
    (hm:Authenticated L .outer root (List.ofFn v) rs) (f:Terms 60 16) :
    decode (firstAnswers f (ProjectedSwitch.openedRows hm)) =
      firstRead f ∘ ProjectedSwitch.openedRows hm:=by
  funext i
  have hrow:ProjectedSwitch.openedRows hm i∈rs:=List.get_mem ..
  simp only [firstAnswers,store_id]
  change FE2.toE2 (f.query (leaf (ProjectedSwitch.openedRows hm i)))=_
  rw [Terms.query_eq,leaf_eq _ (hm.paths _ hrow).1.body]
  rfl
theorem lastAnswers_eq {v:ProjectedSwitch.Last.Tape}
    (hm:Authenticated L .middle root (List.ofFn v) rs) (f:Terms 0 12) :
    decode (lastAnswers f (ProjectedSwitch.Query.openedRows hm)) =
      ProjectedSwitch.Last.answers (lastRead f) hm:=by
  funext i
  let row:=ProjectedSwitch.Query.openedRows hm i
  have hv:decode (fun j:Fin 16 => read row.body j.val)=ProjectedSwitch.Last.decode row.body :=
    funext (fun j => read_eq row.body j)
  simp only [lastAnswers,store_id]
  change FE2.toE2 (f.query (fun j:Fin 16 => read row.body j.val))=_
  rw [Terms.query_eq,hv]
  rfl
end
end Lvm6.ProjectedRun
end

-- ProjectedSwitchLinks.lean
section
namespace Lvm6.ProjectedRun
open LeanVM.Parameters Finset RecursionFast
open ProjectedLedger ProjectedParser ProjectedMatrix ProjectedMatrix.Puncture
open ProjectedTerminal (fromProjected readProjected fromProjected_eq)
open Lvm (FE2 FK)
open Lvm.FS (Bytes)
open Lvm6.V (FClaim fe2OfAns)
open ProjectedSwitch (Outer Middle)
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
noncomputable section
variable {b k:ℕ}
structure Matches (c:Claim k) (w:Fin k→E2) (σ:E2):Prop where
  weight:decode c.w=w
  value:FE2.toE2 c.v=σ
def initial (q:Parsed) (c:FClaim) (Y:ProjectedPack.WireWord) :=
  ProjectedPack.initial Y (ProjectedPack.weights c.dec) c.dec.2
    (FE2.toE2 (packReply q)) (FE2.toE2 (packDraw q))
theorem first_eq (q:Parsed) (c:FClaim) (Y:ProjectedPack.WireWord) :
    Matches (first q c)
      (ProjectedSwitch.flatWeight (Terms.weightSpec (s:=.outer) (Terms.outer q) (initial q c Y)))
      (Terms.targetSpec (s:=.outer) (Terms.outer q) (initial q c Y)):=by
  constructor
  · funext j
    exact Terms.weight_eq (s:=.outer) (Terms.outer q) (initial q c Y) j _ (packed_eq c (packDraw q) j)
  · exact Terms.target_eq (s:=.outer) (Terms.outer q) (initial q c Y) _
      (target_eq c (packReply q) (packDraw q))
def probePoints (q:Parsed):=ProjectedSwitch.order (decode (probeValues q))
def probeYs (q:Parsed):=(FE2.toE2 (probeReplies q).1,FE2.toE2 (probeReplies q).2)
theorem probePoints_eq {q:Parsed} {v:Fin 32→Digest}
    (h:q.switch.extensions=List.ofFn v):probePoints q=ProjectedSwitch.probes v:=by
  unfold probePoints ProjectedSwitch.probes
  apply congrArg ProjectedSwitch.order
  funext i
  simp only [decode,probeValues,store_id,h,List.getD_eq_getElem?_getD,List.getElem?_ofFn,
    dite_eq_left i.isLt,Option.getD_some,expand_eq]
theorem bind_eq (v:Vec 32) (j:Fin 65536) :
    (FE2.toE2 (bind v j).1,FE2.toE2 (bind v j).2) =
    (ProjectedSwitch.probe (ProjectedSwitch.order (decode v)).1 j,
     ProjectedSwitch.probe (ProjectedSwitch.order (decode v)).2 j):=by
  simp only [bind,mle_eq]
  rfl
theorem series_eq (w:FE2) (y:Vec b) (a:FE2 × FE2) :
    decode (series w y a)=ProjectedSwitch.sequence (FE2.toE2 w) (decode y)
      (FE2.toE2 a.1,FE2.toE2 a.2):=by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [decode,series,ProjectedSwitch.sequence_zero,Fin.cons_zero]
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simp only [decode,series,ProjectedSwitch.sequence_query,Fin.cons_succ,Fin.append_left]
    · simp only [decode,series,ProjectedSwitch.sequence_bind,Fin.cons_succ,Fin.append_right]
      fin_cases k <;> rfl
theorem batch_eq (z:FE2) (d:Vec (b+1)) :
    FE2.toE2 (batch z d)=ProjectedTerminal.batch (decode d) (FE2.toE2 z):=by
  simp only [batch,total_eq,FE2.fe2_mul_eq,FE2.toE2_npow,ProjectedTerminal.batch,decode]
theorem weight_at (R:Outer) (w:ProjectedSwitch.Row) (J:Fin b→ProjectedSwitch.Site)
    (u:ProjectedSwitch.Points) (j:Fin 65536) :
    ProjectedSwitch.sequence (w j) (fun i => ProjectedSwitch.opening R (J i) j)
      (ProjectedSwitch.probe u.1 j,ProjectedSwitch.probe u.2 j) =
        fun i => ProjectedSwitch.weights R w J u i j:=by
  funext i
  refine Fin.cases ?_ (fun k => ?_) i
  · simp only [ProjectedSwitch.weights,ProjectedSwitch.sequence_zero]
  · refine Fin.addCases (fun l => ?_) (fun l => ?_) k
    · simp only [ProjectedSwitch.weights,ProjectedSwitch.sequence_query]
    · simp only [ProjectedSwitch.weights,ProjectedSwitch.sequence_bind]
      fin_cases l <;> rfl
theorem carry_eq {c:Claim 65536} {w:ProjectedSwitch.Row} {σ:E2} (hc:Matches c w σ)
    (v:Vec 32) (a:FE2 × FE2) (z:FE2)
    {A:Fin b→Vec 65536} {R:Outer} {J:Fin b→ProjectedSwitch.Site}
    (ha : ∀ i,decode (A i)=ProjectedSwitch.opening R (J i)) (y:Vec b) :
    Matches (carry c v a z A y)
      (ProjectedSwitch.combine (ProjectedSwitch.weights R w J
        (ProjectedSwitch.order (decode v))) (FE2.toE2 z))
      (ProjectedTerminal.batch (ProjectedSwitch.sequence σ (decode y)
        (FE2.toE2 a.1,FE2.toE2 a.2)) (FE2.toE2 z)):=by
  constructor
  · funext j
    have hw:FE2.toE2 (c.w j)=w j:=congrFun hc.weight j
    have ht:decode (fun i => A i j)=fun i => ProjectedSwitch.opening R (J i) j :=
      funext fun i => congrFun (ha i) j
    change FE2.toE2 (batch z (series (c.w j) (fun i => A i j) (bind v j)))=_
    rw [batch_eq,series_eq,hw,ht,bind_eq,weight_at]
    rfl
  · change FE2.toE2 (batch z (series c.v y a))=_
    rw [batch_eq,series_eq,hc.value]
theorem second_eq {c:Claim 65536} {w:ProjectedSwitch.Row} {σ:E2} (hc:Matches c w σ)
    (q:Parsed) (Y:ProjectedSwitch.Partial) :
    Matches (second q c)
      (ProjectedSwitch.Last.flatWeight (Terms.weightSpec (s:=.middle) (Terms.middle q)
        (ProjectedSwitch.initial Y w σ)))
      (Terms.targetSpec (s:=.middle) (Terms.middle q) (ProjectedSwitch.initial Y w σ)):=by
  constructor
  · funext j
    let v:=store fun i:Fin 16 => c.w ⟨i.val+16*j.val,by omega⟩
    have he:decode v=column (ProjectedSwitch.initial Y w σ) j:=by
      funext i
      simp only [v,store_id]
      exact congrFun hc.weight ⟨i.val + 16*j.val,by omega⟩
    exact Terms.weight_eq (s:=.middle) (Terms.middle q) (ProjectedSwitch.initial Y w σ) j v he
  · exact Terms.target_eq (s:=.middle) (Terms.middle q) (ProjectedSwitch.initial Y w σ) _ hc.value
end
end Lvm6.ProjectedRun
end

-- ProjectedSwitchOutput.lean
section
namespace Lvm6.ProjectedRun
open LeanVM.Parameters Finset RecursionFast
open ProjectedLedger ProjectedParser ProjectedMatrix ProjectedMatrix.Puncture
open ProjectedTerminal (fromProjected readProjected fromProjected_eq)
open Lvm (FE2 FK)
open Lvm.FS (Bytes)
open Lvm6.V (FClaim fe2OfAns)
open ProjectedSwitch (Outer Middle)
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
noncomputable section
open ProjectedSwitch.Last (toWire rows ys weightTable)
variable {b:ℕ} {w:ProjectedSwitch.Last.Test} {σ:E2} {c:Claim 4096}
  {J:Fin b→Fin (2^21)} {r:Middle} {A:Fin b→Vec 4096}
theorem wire_zero:toWire 0=0:=by
  simp only [toWire,QuadraticAlgebra.re_zero,QuadraticAlgebra.im_zero,mul_zero]
  rfl
theorem table_eq (hc:Matches c (ProjectedSwitch.Last.flatWeight w) σ)
    (hA : ∀ i,decode (A i)=ProjectedSwitch.coefs r (J i)) :
    table c A=rows r w J:=by
  let a:Fin (b+1)→Vec 4096:=Fin.cons c.w A
  have he (i:Fin (b+1)):decode (a i)=weightTable r w J i:=by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [a,weightTable,Fin.cons_zero,hc.weight]
    · simp only [a,weightTable,Fin.cons_succ,hA]
  funext i j
  change table c A i j =
    toWire ((if h:i < b+1 then weightTable r w J ⟨i,h⟩ else (0:Fin 4096→E2)) j)
  simp only [table,store_id]
  split
  · rename_i hi
    change wire (a ⟨i,hi⟩ j)=_
    rw [wire_eq,← he]
    rfl
  · exact wire_zero.symm
theorem values_eq (hc:Matches c (ProjectedSwitch.Last.flatWeight w) σ)
    (y:Vec b):values c y=ys σ (decode y):=by
  let a:Vec (b+1):=Fin.cons c.v y
  have he (i:Fin (b+1)):FE2.toE2 (a i)=(Fin.cons σ (decode y):Fin (b+1)→E2) i:=by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [a,Fin.cons_zero,hc.value]
    · simp only [a,Fin.cons_succ,decode]
  funext i
  change values c y i=toWire (if h:i < b+1 then
    (Fin.cons σ (decode y):Fin (b+1)→E2) ⟨i,h⟩ else 0)
  simp only [values]
  split
  · rename_i hi
    change wire (a ⟨i,hi⟩)=_
    rw [wire_eq,he]
  · exact wire_zero.symm
theorem endCheck_eq (hc:Matches c (ProjectedSwitch.Last.flatWeight w) σ)
    (hA : ∀ i,decode (A i)=ProjectedSwitch.coefs r (J i)) (y:Vec b) (o:Opening) :
    endCheck o c A y =
      ProjectedTerminalWire.check o (rows r w J) (ys σ (decode y)) b:=by
  rw [endCheck,table_eq hc hA,values_eq hc]
end
end Lvm6.ProjectedRun
end

-- ProjectedSwitchCheck.lean
section
namespace Lvm6.ProjectedRun
open LeanVM.Parameters Finset RecursionFast
open ProjectedLedger ProjectedParser ProjectedMatrix ProjectedMatrix.Puncture
open ProjectedTerminal (fromProjected readProjected fromProjected_eq)
open Lvm (FE2 FK)
open Lvm.FS (Bytes)
open Lvm6.V (FClaim fe2OfAns)
open ProjectedSwitch (Outer Middle)
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
noncomputable section
open ProjectedTranscript
variable {cfg:Config} {R:Outer} {r:Middle}
  {A:Fin (2^22)→Fin 3→Digest} {B:Fin (2^21)→Digest}
  {L:Log} {root₀ root₁:Digest}
  {v:ProjectedSwitch.Tape} {t:ProjectedSwitch.Last.Tape}
private theorem cast_rows {X:Type} {b:ℕ} (f : ∀ n,(Fin n→OpenRow)→X)
    (rs:List OpenRow) (h:b=rs.length) :
    f rs.length rs.get=f b (fun i => rs.get (Fin.cast h i)):=by
  subst b
  rfl
def handoff (q:Parsed) (c:FClaim) (R:Outer)
    (Y:ProjectedPack.WireWord) (V:ProjectedSwitch.Partial)
    (h₀:Authenticated L .outer root₀ (List.ofFn v) q.first.rows) :=
  let T:=initial q c Y
  let w:=ProjectedSwitch.flatWeight (Terms.weightSpec (s:=.outer) (Terms.outer q) T)
  let σ:=Terms.targetSpec (s:=.outer) (Terms.outer q) T
  let y:=firstRead (Terms.outer q) ∘ ProjectedSwitch.openedRows h₀
  ProjectedSwitch.carried V R w σ (ProjectedSwitch.uniq v) y (probePoints q) (probeYs q)
    (ProjectedCoins.scalarValue q.first.carry.draw)
theorem switched_eq (hc:Aligned cfg A B R r) (hs:Setup L A B)
    (q:Parsed) (c:FClaim) (Y:ProjectedPack.WireWord) (V:ProjectedSwitch.Partial)
    (h₀:Authenticated L .outer root₀ (List.ofFn v) q.first.rows) :
    Matches (second q (switched cfg q c q.first.rows.get))
      (ProjectedSwitch.Last.flatWeight (Terms.weightSpec (s:=.middle) (Terms.middle q)
        (handoff q c R Y V h₀)))
      (Terms.targetSpec (s:=.middle) (Terms.middle q) (handoff q c R Y V h₀)):=by
  have he:=carry_eq (first_eq q c Y) (probeValues q) (probeReplies q)
    (direct q.first.carry.draw) (outerTable_eq hc hs h₀)
    (firstAnswers (Terms.outer q) (ProjectedSwitch.openedRows h₀))
  rw [firstAnswers_eq h₀,direct_eq] at he
  have hh:switched cfg q c q.first.rows.get =
      switched cfg q c (ProjectedSwitch.openedRows h₀) :=
    cast_rows (fun n rs => switched (b:=n) cfg q c rs) _ (ProjectedSwitch.Query.rows_len h₀)
  rw [hh]
  exact second_eq he q V
def terminalCheck (o:Opening) (r:Middle) (S:ProjectedSwitch.Last.Start)
    (h₁:Authenticated L .middle root₁ (List.ofFn t) o.core.second.rows):Bool :=
  let f:=Terms.middle o.core
  let a:=ProjectedSwitch.Last.rows r (Terms.weightSpec (s:=.middle) f S) (ProjectedSwitch.Last.uniq t)
  let y:=ProjectedSwitch.Last.answers (lastRead f) h₁
  ProjectedTerminalWire.check o a (ProjectedSwitch.Last.ys (Terms.targetSpec (s:=.middle) f S) y)
    (ProjectedSwitch.Last.querySet t).card
theorem finish_eq (hc:Aligned cfg A B R r) (hs:Setup L A B)
    (o:Opening) (S:ProjectedSwitch.Last.Start) (c:Claim 4096)
    (hm:Matches c
      (ProjectedSwitch.Last.flatWeight (Terms.weightSpec (s:=.middle) (Terms.middle o.core) S))
      (Terms.targetSpec (s:=.middle) (Terms.middle o.core) S))
    (h₁:Authenticated L .middle root₁ (List.ofFn t) o.core.second.rows) :
    finish cfg o c o.core.second.rows.get=terminalCheck o r S h₁:=by
  have hh:finish cfg o c o.core.second.rows.get =
      finish cfg o c (ProjectedSwitch.Query.openedRows h₁) :=
    cast_rows (fun n rs => finish (b:=n) cfg o c rs) _ (ProjectedSwitch.Query.rows_len h₁)
  rw [hh,finish,endCheck_eq hm (middleTable_eq hc hs h₁),lastAnswers_eq h₁]
  rfl
theorem accept_eq (hc:Aligned cfg A B R r) (hs:Setup L A B)
    (x:ProjectedFront.Input) (Y:ProjectedPack.WireWord) (V:ProjectedSwitch.Partial)
    (h₀:Authenticated L .outer root₀ (List.ofFn v) x.opening.core.first.rows)
    (h₁:Authenticated L .middle root₁ (List.ofFn t) x.opening.core.second.rows) :
    accept cfg x=terminalCheck x.opening r
      (handoff x.opening.core x.front.claim R Y V h₀) h₁ :=
  finish_eq hc hs x.opening (handoff x.opening.core x.front.claim R Y V h₀) _
    (switched_eq hc hs _ _ _ _ h₀) h₁
end
end Lvm6.ProjectedRun
end
