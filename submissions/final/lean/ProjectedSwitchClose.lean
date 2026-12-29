import ProjectedSwitchMiddle
import ProjectedTerminalWire

-- ProjectedSwitchEnd.lean
section
namespace Lvm6.ProjectedSwitch.Last
open LeanVM.Parameters Finset ProjectedMatrix.Puncture
open ProjectedSampling ProjectedLedger ProjectedParser ProjectedTranscript RecursionFast
open ProjectedShort (named BoundRoot Plan answer Wide)
open Lvm (FE2 FK)
open Lvm.FS (Bytes)
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 8192
open ProjectedTerminal (Reading WireRows readProjected flatKey Readout)
open ProjectedTerminalWire (wireBad replies)
open Lvm6.Whir (gv)
open Lvm6.Whir.PQ Lvm6.Subfield32.Deployed
open Lvm6.Whir.PQ.BLD (bFmt)
open LeanVM.Protocol.Compile (Ev)
def readings (s:Samples) (h:List Ev):Finset Reading :=
  PT.namedU (CNPD2.V2 bFmt) (ProjectedTerminalWire.word h)
    (gv (replies s).1) (replies s).2
theorem readings_card (s:Samples) (h:List Ev):(readings s h).card≤1 :=
  PT.card_namedU_le _ _ _ _
def message (U:Reading):Data:=flatKey U
def bits:(Fin 12→Bool) ≃ Fin 4096:=LeanVM.Protocol.Whir.bitsEquiv 12
def tab (x:Data) (i:Fin 12→Bool):=x (bits i)
def flatWeight (w:Test):Data:=w ∘ bits.symm
def product (w x:Data):E2 := ∑ j,w j * x j
theorem restore (x:Data):tab x ∘ bits.symm=x:=by
  funext j
  simp only [tab,Function.comp_apply,Equiv.apply_symm_apply]
theorem score_dot (w:Test) (x:Data) :
    product (flatWeight w) x=ProjectedScalar.dot w (tab x):=by
  rw [product,← bits.sum_comp]
  simp only [ProjectedScalar.dot,tab,flatWeight,Function.comp_apply,Equiv.symm_apply_apply]
def toWire (x:E2):FE2:=⟨FK.ofBF64 x.re,FK.ofBF64 (g*x.im)⟩
theorem read_wire (x:E2):readProjected (toWire x)=x:=by
  simp [toWire,readProjected,ProjectedTerminal.generator_ne_zero]
private def pad {α:Type} [Zero α] {b:ℕ} (u:Fin b→α) (i:ℕ):α :=
  if h:i < b then u ⟨i,h⟩ else 0
private theorem pad_eq {α:Type} [Zero α] {b:ℕ} (u:Fin b→α) (i:Fin b) :
    pad u i.val=u i:=by simp [pad,i.isLt]
variable {b:ℕ}
def weightTable (r:Middle) (w:Test) (J:Fin b→Index):Fin (b+1)→Data :=
  Fin.cons (flatWeight w) (fun i => coefs r (J i))
def rows (r:Middle) (w:Test) (J:Fin b→Index):WireRows :=
  fun i j => toWire (pad (weightTable r w J) i j)
def ys (σ:E2) (y:Fin b→E2) (i:ℕ):FE2:=toWire (pad (Fin.cons σ y) i)
theorem rows_eq (r:Middle) (w:Test) (J:Fin b→Index) (i:Fin (b+1)) (j:Fin (2^12)) :
    readProjected (rows r w J i.val j)=weightTable r w J i j:=by
  rw [rows,pad_eq,read_wire]
theorem values_eq (σ:E2) (y:Fin b→E2) (i:Fin (b+1)) :
    readProjected (ys σ y i.val)=(Fin.cons σ y:Fin (b+1)→E2) i:=by
  rw [ys,pad_eq,read_wire]
private theorem linear_sum {n k:ℕ} (r:ProjectedCode.Rows K n k) (j:Fin n)
    (x:Fin k→E2) :
    (∑ i,coefs r j i * x i)=linear r x j:=rfl
theorem opened (r:Middle) (j:Index) (x:Data) :
    product (coefs r j) x=linear r x j:=linear_sum r j x
def result (s:Samples) (h₀:List Ev) (r:Middle) (w:Test) (σ:E2)
    (J:Fin b→Index) (y:Fin b→E2) (Nl:ℕ) (h:List Ev) :=
  Readout (ProjectedTerminalWire.word h₀) (gv (replies s).1) (replies s).2
    (rows r w J) (ys σ y) b Nl h
theorem decode_result {s:Samples} {h₀ h:List Ev} {r:Middle} {w:Test} {σ:E2}
    {J:Fin b→Index} {y:Fin b→E2} {Nl:ℕ}
    (hread:result s h₀ r w σ J y Nl h) :
    ∃ U∈readings s h₀,ProjectedScalar.dot w (tab (message U))=σ ∧
      ∀ i,linear r (message U) (J i)=y i:=by
  obtain ⟨U,hu,hrow,_⟩:=hread
  have he (i:Fin (b+1)):product (weightTable r w J i) (message U)=(Fin.cons σ y:Fin (b+1)→E2) i:=by
    have hi:=hrow i
    simp only [rows_eq,values_eq] at hi
    exact hi
  refine ⟨U,hu,?_,?_⟩
  · have hh:=he 0
    rw [weightTable,Fin.cons_zero,Fin.cons_zero,score_dot] at hh
    exact hh
  intro i
  have hh:=he i.succ
  rw [weightTable,Fin.cons_succ,Fin.cons_succ,opened] at hh
  exact hh
end
end Lvm6.ProjectedSwitch.Last
end

-- ProjectedSwitchTerminal.lean
section
namespace Lvm6.ProjectedSwitch.Last
open LeanVM.Parameters Finset ProjectedMatrix.Puncture
open ProjectedSampling ProjectedLedger ProjectedParser ProjectedTranscript RecursionFast
open ProjectedShort (named BoundRoot Plan answer Wide)
open Lvm (FE2 FK)
open Lvm.FS (Bytes)
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 8192
open ProjectedTerminal (Reading)
open ProjectedTerminalWire (wireBad)
open LeanVM.Protocol.Compile (Ev)
open ProjectedScalar.Gain (child)
open ProjectedScalar.SoundFold (Draws)
open ProjectedScalar (stepWeight stepTarget)
def support (r:Middle) (Ω:Finset Index) (f:Index→E2) (U:Reading) :=
  scalarAgree Ω f (linear r (message U))
def protectedSet (s:Samples) (h₀:List Ev) (r:Middle) (Ω:Finset Index) (f:Index→E2) :=
  (readings s h₀).biUnion fun U =>
    if (support r Ω f U).card < 12909 then support r Ω f U else ∅
theorem protected_size (s:Samples) (h₀:List Ev) (r:Middle) (Ω:Finset Index)
    (f:Index→E2) :
    (protectedSet s h₀ r Ω f).card < Stage.middle.threshold:=by
  unfold protectedSet
  refine lt_of_le_of_lt (card_biUnion_le_card_mul _ _ 12908 ?_) ?_
  · intro U _
    split
    · omega
    · simp
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (readings_card s h₀)) (by decide)
variable {s:Samples} {h₀ h:List Ev} {r:Middle} {Ω:Finset Index} {f:Index→E2}
  {L tail:Log} {key:ByteArray} {d root p:Digest} {c n:ℕ}
  {Z:Later n} {v:Tape} {t:Fin n→Digest} {rs:List OpenRow} {read:OpenRow→E2}
def oldBad (s:Samples) (h₀:List Ev) (r:Middle) (Ω:Finset Index) (f:Index→E2)
    (L:Log) (key:ByteArray) (root:Digest) (Z:Later n) :=
  (badAnswers L key ×ˢ (univ:Finset Tape)) ×ˢ (univ:Finset (Fin n→Digest)) ∪
    ProjectedShort.forged (P:=L) (a:=.middle) root Z (protectedSet s h₀ r Ω f)
theorem old_bound (hc : ¬Bad L) (hq:coinKey d c∉L.map Prod.fst)
    (hl:L.length < logCap) (hn:n≤logCap) (hp:ProjectedShort.potential L < 1) :
    mass (oldBad s h₀ r Ω f L (coinKey d c) root Z) ≤
      nn (charge (.projected .middleQueries)) + 1/2^153 :=
  ProjectedShort.forged_bound (a:=.middle) hc hq hl hn root _ Z
    (protected_size s h₀ r Ω f) hp
def answers (read:OpenRow→E2) (hm:Authenticated L .middle root (List.ofFn v) rs) :=
  read ∘ Query.openedRows hm
theorem carry_charge (s:Samples) (h₀:List Ev) (r:Middle) (w:Test) (σ:E2)
    (v:Tape) (y:Fin (querySet v).card→E2) :
    mass (wireBad s h₀ (rows r w (uniq v)) (ys σ y) (querySet v).card) +
      (logCap:ℝ≥0) / 2^256≤1856 / (2048 * 2^128) :=
  ProjectedTerminalWire.wire_charge s h₀ _ _ _ (Query.uniq_bound v) le_rfl
private theorem match_mem {I α:Type} {X:Finset I} {f g:I→α} {j:I}
    (h:j∈X) (he:g j=f j):j∈scalarAgree X f g:=mem_filter.mpr ⟨h,he⟩
theorem old_support {U:Reading}
    (hn:((p,v),t)∉oldBad s h₀ r Ω f L key root Z)
    (hp:p∈accepted .middle) (hu:U∈readings s h₀)
    (hi:ProjectedShort.Includes tail (answer (Z p v) t))
    (hc : ¬ Bad (L ++ tail)) (hw : ¬ Wide (L ++ tail))
    (hr:BoundRoot L root)
    (hm:Authenticated (L ++ tail) .middle root (List.ofFn v) rs)
    (hf:canonical L root Ω f read)
    (hy : ∀ k,linear r (message U) (uniq v k)=answers read hm k) :
    12909≤(support r Ω f U).card:=by
  by_contra! hs
  refine hn ?_
  simp only [oldBad,mem_union,ProjectedShort.forged,mem_filter,mem_univ,true_and]
  refine Or.inr ⟨hp,?_⟩
  intro i
  refine (ProjectedShort.sampled_support hc hw hr hm (protectedSet s h₀ r Ω f) (· ∈ rs)
    (fun _ hrow => hrow) ?_ i).imp_right (ProjectedShort.change_suffix hi)
  intro j row hi hrow d hd
  obtain ⟨k,hk,he⟩:=Query.all_rows hm row hrow
  have hj:j=uniq v k:=Fin.ext (hi.trans hk.symm)
  obtain ⟨hjΩ,hh⟩:=hf j row hi (hm.paths row hrow).1.body d hd
  refine mem_biUnion.mpr ⟨U,hu,?_⟩
  rw [ite_eq_left hs]
  exact match_mem hjΩ ((congrArg (linear r (message U)) hj).trans
    ((hy k).trans ((congrArg read he).trans hh)))
private theorem child_eq {k n m:ℕ} (E:Encoder E2 k n) (e:Fin k ≃ (Fin m→Bool))
    (Ω:Finset (Fin n)) (T:State E2 2 k n) (x:E2) (v:ProjectedScalar.Probe.Table E2 m) :
    scalarAgree Ω (fun j => T.Y 0 j + x * T.Y 1 j) (E (v ∘ e)) =
      child (terminalRow E e Ω T) x v:=by
  ext j
  simp only [scalarAgree,child,mem_filter]
  rfl
theorem support_child (r:Middle) (Ω:Finset Index) (T:Folds) (x:E2) (U:Reading) :
    support r Ω (folded T x) U =
      child (terminalRow (linear r) bits.symm Ω T) x (tab (message U)):=by
  rw [← child_eq,restore]
  rfl
theorem step {Q:Folds} {x:E2}
    (hn:((p,v),t)∉oldBad s h₀ r Ω (folded Q x) L key root Z)
    (hp:p∈accepted .middle)
    (hi:ProjectedShort.Includes tail (answer (Z p v) t))
    (hc : ¬ Bad (L ++ tail)) (hw : ¬ Wide (L ++ tail))
    (hr:BoundRoot L root)
    (hm:Authenticated (L ++ tail) .middle root (List.ofFn v) rs)
    (hf:canonical L root Ω (folded Q x) read)
    {w:Test} {σ:E2} {Nl:ℕ}
    (hread:result s h₀ r w σ (uniq v) (answers read hm) Nl h) :
    ∃ U∈readings s h₀,12909 ≤
      (child (terminalRow (linear r) bits.symm Ω Q) x (tab (message U))).card ∧
      ProjectedScalar.dot w (tab (message U))=σ:=by
  obtain ⟨U,hu,hσ,hy⟩:=decode_result hread
  have hs:=old_support (s:=s) (h₀:=h₀) (r:=r) (Ω:=Ω) (f:=folded Q x) (L:=L) (key:=key)
    (root:=root) (Z:=Z) (v:=v) (p:=p) (t:=t) (rs:=rs) (read:=read)
    hn hp hu hi hc hw hr hm hf hy
  rw [support_child] at hs
  exact ⟨U,hu,hs,hσ⟩
end
end Lvm6.ProjectedSwitch.Last
end

-- ProjectedSwitchClose.lean
section
namespace Lvm6.ProjectedSwitch.Last
open LeanVM.Parameters Finset ProjectedMatrix.Puncture
open ProjectedSampling ProjectedLedger ProjectedParser ProjectedTranscript RecursionFast
open ProjectedShort (named BoundRoot Plan answer Wide)
open Lvm (FE2 FK)
open Lvm.FS (Bytes)
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 8192
open LeanVM.Protocol.Compile (Ev commits)
open ProjectedTerminal (Reading keyCells Prepared terminalExtractor flatKey flatKey_eq frozen headerPost)
open ProjectedTerminalWire (wireBad replies program)
open Lvm6.Whir (ASpecFam gv)
open Lvm6.Whir.PQ.BLD (bFmt)
open Lvm6.Whir.PQ.Int (layD)
open Lvm6.Subfield32.Deployed (splitE)
open LeanVM.Protocol.Whir (bitsToNat)
open Lvm6.Params17BS
open Lvm.X
open Lvm6.X (basisE2)
open ProjectedScalar.Gain (child)
open ProjectedScalar.SoundFold (Draws)
open ProjectedScalar (stepWeight stepTarget)
variable {s:Samples} {h₀ h:List Ev} {r:Middle} {Ω:Finset Index}
  {L tail:Log} {key:ByteArray} {root p:Digest} {n:ℕ}
  {Z:Later n} {v:Tape} {t:Fin n→Digest} {rs:List OpenRow} {read:OpenRow→E2}
  {b:ℕ} {J:Fin b→Index} {y:Fin b→E2} {Nl:ℕ}
theorem from_header {pub:Public} {prev:Digest} {front:Lvm.FS.Bytes} {q:Parsed}
    (hc:CoreLog L pub prev front q) (r:Middle) (w:Test) (σ:E2)
    (J:Fin b→Index) (y:Fin b→E2) (Nl:ℕ)
    (hh:headerPost (replies q.samples) h₀)
    (hb:q.second.carry.draw∉wireBad q.samples h₀ (rows r w J) (ys σ y) b) :
    Nonempty (ASpecFam (program q (rows r w J) (ys σ y) b)
      (fun h => commits h=commits h₀∧h.length=Nl)
      (fun ok h => ok=true→frozen bFmt (ProjectedTerminalWire.word h₀) h ∧
        result q.samples h₀ r w σ J y Nl h) εIB_enn) :=
  ProjectedTerminalWire.wire_readout hc _ _ _ Nl h₀ hh hb
def machine (s:Samples) (h:List Ev) (Nl:ℕ) (U:Reading):Prop :=
  ∀ (I:Array RecursionFast.Word) (st:St),Inv st.M→2 ^ 34≤st.M.size →
    Prepared st.M (commits h) (gv (replies s).1) (replies s).2 (h.drop Nl) →
    keyCells (semXIR I terminalExtractor st).M U∧Inv (semXIR I terminalExtractor st).M ∧
    (semXIR I terminalExtractor st).o=st.o ∧
    ∀ x,regs≤x→x < layD.mA→ rd (semXIR I terminalExtractor st).M x=rd st.M x
theorem machine_of_result {w:Test} {σ:E2} {U:Reading}
    (hr:result s h₀ r w σ J y Nl h) (hu:U∈readings s h₀) :
    machine s h Nl U:=by
  obtain ⟨V,hv,_,hm⟩:=hr
  have he:U=V:=card_le_one.mp (readings_card s h₀) U hu V hv
  exact he.symm ▸ hm
def addressOf (i:Fin (2^12)) (j:Fin 2):ℕ :=
  let u:=(splitE 8 4 11 rfl).symm ((Subfield32.Whir.bitsEquiv 12).symm i)
  layD.L2.colB + layD.L2.str * (2*bitsToNat u.1 + j) + bitsToNat u.2
theorem message_cell {M:Mem} {U:Reading} (h:keyCells M U)
    (i:Fin (2^12)) (j:Fin 2) :
    rdK M (addressOf i j)=basisE2.coord j (message U i):=by
  let u:=(splitE 8 4 11 rfl).symm ((Subfield32.Whir.bitsEquiv 12).symm i)
  have he:=h u.1 j u.2
  rw [Prod.mk.eta,show (splitE 8 4 11 rfl) u =
      (Subfield32.Whir.bitsEquiv 12).symm i from Equiv.apply_symm_apply _ _,flatKey_eq] at he
  exact he
theorem across {Q:Folds} {S:Start} {x β:E2} {D:Decoder}
    {fold:Word→Group E2 2 (2^21)}
    {e:Draws E2 12 5} {a:Fin 5→Fin 2→E2} {g:Fin 2→E2}
    (hfour : ∀ m:Test,12909≤(child (terminalRow (linear r) bits.symm Ω Q) x m).card →
      ProjectedScalar.dot (stepWeight e (weightRow bits.symm Q 0) (weightRow bits.symm Q 1) x β) m =
        stepTarget Q.σ a g x β→ repaired (linear r) D bits.symm Ω 12905 4 S Q fold x m)
    (hn:((p,v),t)∉oldBad s h₀ r Ω (folded Q x) L key root Z)
    (hp:p∈accepted .middle)
    (hi:ProjectedShort.Includes tail (answer (Z p v) t))
    (hc : ¬ Bad (L ++ tail)) (hw : ¬ Wide (L ++ tail))
    (hr:BoundRoot L root)
    (hm:Authenticated (L ++ tail) .middle root (List.ofFn v) rs)
    (hf:canonical L root Ω (folded Q x) read)
    (hread:result s h₀ r
      (stepWeight e (weightRow bits.symm Q 0) (weightRow bits.symm Q 1) x β)
      (stepTarget Q.σ a g x β) (uniq v) (answers read hm) Nl h) :
    ∃ U∈readings s h₀,machine s h Nl U∧12909≤(support r Ω (folded Q x) U).card ∧
    ∃ W,valid (code r) Ω 12905 D S W∧agree Ω S.Y W ⊆ support r Ω (folded Q x) U ∧
      (support r Ω (folded Q x) U \ agree Ω S.Y W).card≤4 ∧
      message U=D (fold W 0) + x • D (fold W 1):=by
  obtain ⟨U,hu,hs,hσ⟩:=step (s:=s) (h₀:=h₀) (h:=h) (r:=r) (Ω:=Ω) (Q:=Q)
    (x:=x) (L:=L) (key:=key) (root:=root) (Z:=Z) (v:=v) (p:=p) (t:=t) (rs:=rs)
    (read:=read) (tail:=tail) hn hp hi hc hw hr hm hf hread
  have hfix:=hfour _ hs hσ
  unfold repaired at hfix
  simp only [restore,← support_child] at hs hfix
  exact ⟨U,hu,machine_of_result hread hu,hs,hfix⟩
end
end Lvm6.ProjectedSwitch.Last
end
