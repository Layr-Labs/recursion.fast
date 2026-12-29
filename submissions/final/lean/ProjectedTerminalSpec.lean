import ProjectedTerminalPrep
import ProjectedLedger
/- The inherited adaptive specification for the terminal code, with the
   physical tape interpreted as a verifier history. -/
namespace Lvm6.ProjectedTerminalSpec
open LeanVM.Parameters LeanVM.Protocol
open LeanVM.Protocol.Compile hiding Opening
open LeanVM.Protocol.Verifier Lvm6.Whir Lvm6.Params17BS
open Lvm6.ProjectedTerminalWire Lvm6.ProjectedTerminal Lvm6.ProjectedParser
open RecursionFast Lvm.FS Lvm6.V
open scoped Classical ENNReal NNReal
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 12000
def quiet:Ev→Prop
  | .commit _ w W => WellShaped w W
  | .query _ => False
  | _ => True
def blank:Snap:=fun _ _ => ∅
theorem blank_ok (θ:Amb) (h:List Ev):SnapOKθ θ h blank:=by
  intro i ht wd W _
  simp [blank]
def trail (l:List Ev):List Snap :=
  l.foldl (fun σs e => match e with | .sample _ => σs ++ [blank] | _ => []) []
theorem quiet_reach (θ:Amb) (h₀:List Ev) {α:Type} {p q:VerifierProgram α}
    {l:List Ev} (hquiet : ∀ e∈l,quiet e) (h:p.after l=some q) :
    AReachθ θ p h₀ [] l (trail l):=by
  induction l using List.reverseRecOn generalizing q with
  | nil => exact .nil
  | append_singleton l e ih =>
    rw [VerifierProgram.after_append] at h
    cases hp:p.after l with
    | none => simp [hp] at h
    | some z =>
      rw [hp,Option.bind_some] at h
      have hl:=ih (fun v hv => hquiet v (List.mem_append_left _ hv)) hp
      have he:=hquiet e (by simp)
      simp only [trail,List.foldl_append,List.foldl_cons,List.foldl_nil]
      cases e <;> cases z <;> try contradiction
      · exact .read _ hl hp
      · exact .sample blank _ hl hp (blank_ok _ _)
      · simp only [VerifierProgram.after] at h
        split at h
        · rename_i hb
          subst_vars
          exact .grind hl hp
        · contradiction
      · simp only [VerifierProgram.after] at h
        split at h
        · rename_i hb
          obtain ⟨rfl,rfl⟩:=hb
          exact .commit _ hl hp he
        · contradiction
theorem post_or_paid {α:Type} {p:VerifierProgram α} {Pre Post ε}
    (S:ASpecFam p Pre Post ε) {θ:Amb} {h₀ l:List Ev} {σs₀ σs:List Snap} {a:α}
    (hr:AReachθ θ p h₀ σs₀ l σs) (ha:p.after l=some (.ret a)) :
    Post a (h₀ ++ l)∨((S.S θ).V h₀ l σs).toNNReal=1:=by
  by_cases hd:(S.S θ).D h₀ l σs
  · exact .inl ((S.S θ).post hr ha hd)
  · exact .inr (by rw [le_antisymm ((S.S θ).le_one _ _ _) ((S.S θ).retEnd hr ha hd),
      ENNReal.toNNReal_one])
theorem quiet_simple {α:Type} {p:VerifierProgram α} {θ:Amb}
    {h₀ l:List Ev} {σs₀ σs:List Snap} (hr:AReachθ θ p h₀ σs₀ l σs)
    (hquiet : ∀ e∈l,quiet e):p.Reach h₀ l:=by
  induction hr with
  | nil => exact .nil
  | read x _ ha ih => exact .read x (ih (fun e he => hquiet e (List.mem_append_left _ he))) ha
  | grind _ ha ih => exact .grind (ih (fun e he => hquiet e (List.mem_append_left _ he))) ha
  | commit W _ ha hw ih =>
    exact .commit W (ih (fun e he => hquiet e (List.mem_append_left _ he))) ha hw
  | sample _ c _ ha _ ih =>
    exact .sample c (ih (fun e he => hquiet e (List.mem_append_left _ he))) ha
  | @query _ _ _ _ _ rows _ _ _ _ => exact False.elim (hquiet (.query rows) (by simp))
theorem quiet_reach_simple (h₀:List Ev) {α:Type} {p q:VerifierProgram α}
    {l:List Ev} (hquiet : ∀ e∈l,quiet e) (h:p.after l=some q) :
    p.Reach h₀ l :=
  quiet_simple (quiet_reach (fun _ => (0,0)) h₀ hquiet h) hquiet
variable {L:Log} {r:CompactB.Reader} {d:RecursionFast.Digest} {s:Samples}
theorem quiet_reads (W:CommittedWord) (π:ByteArray) (k off:ℕ) :
    ∀ v∈readNV k off,quiet (event W (NV.val π v)):=by
  induction k generalizing off with
  | zero => simp [readNV]
  | succ k ih =>
    rw [readNV,List.forall_mem_cons]
    exact ⟨True.intro,ih _⟩
theorem quiet_header {W:CommittedWord} (hw:WellShaped 32 W) (s:Samples) :
    ∀ e∈events W (headerBytes s) (tape s),quiet e:=by
  simp only [events,tape,List.forall_mem_map,List.forall_mem_cons,List.forall_mem_append]
  exact ⟨hw,trivial,trivial,(fun _ _ => trivial),quiet_reads _ _ _ _,trivial,by simp⟩
theorem header_reach (θ:Amb) (h₀:List Ev) {W:CommittedWord}
    (hw:WellShaped 32 W) (h:SampleLog L d r s) :
    AReachθ θ ProjectedTerminal.header h₀ [] (events W (headerBytes s) (tape s))
      (trail (events W (headerBytes s) (tape s))) :=
  quiet_reach θ h₀ (quiet_header hw s) (header_after h W)
def headerFamily:ASpecFam ProjectedTerminal.header (fun h => (commits h).length=2)
    headerPost εIB_enn:=Classical.choice header_spec
theorem header_end (θ:Amb) (h₀:List Ev) {W:CommittedWord}
    (hw:WellShaped 32 W) (h:SampleLog L d r s) :
    let l:=events W (headerBytes s) (tape s)
    headerPost (replies s) (h₀ ++ l)∨((headerFamily.S θ).V h₀ l (trail l)).toNNReal=1 :=
  post_or_paid headerFamily (header_reach θ h₀ hw h) (header_after h W)
open Lvm Lvm6.Whir.PQ
open Lvm6.Whir.PQ.BLD (bFmt)
theorem query_before {α:Type} {p:VerifierProgram α} {tr:List Val} {x:α}
    {i:ℕ} {ps:List ℕ} {rows:List (List K)} (W:CommittedWord)
    (h:replayP p (tr ++ [.rows i ps rows])=some (x,[])) :
    ∃ k,p.after (tr.map (event W))=some (.query i ps k):=by
  induction p generalizing tr with
  | ret y =>
    rw [replayP] at h
    simp at h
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
        rw [List.cons_append,replayP] at h
        split at h
        · rename_i hh
          rw [List.map_cons,event,VerifierProgram.after,ite_eq_left hh]
          exact ih h
        · contradiction
      | _ => contradiction
  | query j js k ih =>
    cases tr with
    | nil =>
      rw [List.nil_append,replayP] at h
      split at h
      · rename_i he
        obtain ⟨rfl,rfl⟩:=he
        exact ⟨k,rfl⟩
      · contradiction
    | cons v tr =>
      cases v with
      | rows j' js' rows' =>
        rw [List.cons_append,replayP] at h
        split at h
        · exact ih rows' h
        · contradiction
      | _ => contradiction
def beforeTape (o:Opening):List NV :=
  quotientTape o.terminalDraws ++ [.draw (o.terminalDraws.getD 109 default),.rd 2024 8]
def before (o:Opening):List Ev :=
  events (fun _ => []) (suffixBytes o) (beforeTape o)
def ps (o:Opening) :=
  List.ofFn (fun i:Fin 9 => ((CNPD2.V2 bFmt).pos (tailDraws o.terminalDraws) i).val)
def rows (o:Opening) :=
  o.terminalRows.map fun p => padRowOf kOfBytes 32 32 p.row.data.toList
def first (o:Opening):=chalOf (o.terminalDraws.getD 110 default)
def second (o:Opening):=chalOf (o.terminalDraws.getD 111 default)
variable {pub:Public} {prev:RecursionFast.Digest} {o:Opening} {packet:ByteArray}
theorem split_tape (h:ParsedLog L pub prev packet o) :
    (suffixTape o).map (NV.val (suffixBytes o)) =
      (beforeTape o).map (NV.val (suffixBytes o)) ++
        [.c (first o),.c (second o),.rows 2 (ps o) (rows o)]:=by
  have hl:=(tail_gates h.terminal.passes).1
  have hd:o.terminalDraws.drop 110 =
      [o.terminalDraws.getD 110 default,o.terminalDraws.getD 111 default]:=by
    apply List.ext_getElem
    · simp [hl]
    · intro i hi hi'
      simp only [List.length_cons,List.length_nil] at hi'
      interval_cases i <;> simp [List.getD_eq_getElem?_getD,hl]
  change ((beforeTape o ++ (o.terminalDraws.drop 110).map NV.draw ++ [rowEvent o]).map _)=_
  rw [hd,List.map_append,List.map_append,List.map_singleton,rows_replay h,List.append_assoc]
  rfl
theorem split_events (h:ParsedLog L pub prev packet o) :
    suffixEvents o =
      before o ++ [.sample (first o),.sample (second o),.query (rows o)]:=by
  rw [suffixEvents,events,split_tape h,List.map_append]
  rfl
theorem just_before (h:ParsedLog L pub prev packet o) {a:WireRows}
    {ys:ℕ→FE2} {j:ℕ} (hc:check o a ys j=true) :
    ∃ k,(program o.core a ys j).after
      (before o ++ [.sample (first o),.sample (second o)]) =
      some (.query 2 (ps o) k):=by
  have hv:=(check_replay h a ys j).mp hc
  rw [split_tape h] at hv
  let tr:=(beforeTape o).map (NV.val (suffixBytes o)) ++ [.c (first o),.c (second o)]
  have hq:=query_before (tr:=tr) (i:=2) (ps:=ps o) (rows:=rows o)
    (p:=program o.core a ys j) (x:=true) (fun _ => [])
    (by unfold tr; rw [List.append_assoc]; exact hv)
  unfold tr at hq
  rw [List.map_append] at hq
  exact hq
theorem quiet_rounds (W:CommittedWord) (π:ByteArray)
    (ds:List RecursionFast.Digest) (off:ℕ) :
    ∀ v∈rounds off ds,quiet (event W (NV.val π v)):=by
  induction ds generalizing off with
  | nil => simp [rounds]
  | cons d ds ih =>
    simp only [rounds,List.forall_mem_cons]
    exact ⟨trivial,trivial,trivial,trivial,ih _⟩
theorem quiet_before (o:Opening) : ∀ e∈before o,quiet e:=by
  simp only [before,events,beforeTape,quotientTape,responses,List.forall_mem_map,
    List.forall_mem_cons,List.forall_mem_append]
  simp only [List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨⟨⟨⟨⟨⟨⟨quiet_rounds _ _ _ _,quiet_reads _ _ _ _⟩,trivial,trivial⟩,
    quiet_reads _ _ _ _⟩,trivial⟩,fun _ _ => trivial⟩,fun _ _ => trivial⟩,trivial,trivial⟩
theorem before_trail (o:Opening):trail (before o)=[]:=by
  simp only [trail,before,events,beforeTape,List.map_append,List.foldl_append,
    List.map_cons,List.map_nil,List.foldl_cons,List.foldl_nil]
  rfl
theorem unstep {α:Type} {p q:VerifierProgram α} {l:List Ev} {c:E}
    (ha:p.after (l ++ [.sample c])=some q) :
    ∃ k,p.after l=some (.sample k):=by
  rw [VerifierProgram.after_append] at ha
  cases h:p.after l with
  | none => simp [h] at ha
  | some z =>
    rw [h,Option.bind_some] at ha
    cases z <;> try contradiction
    exact ⟨_,rfl⟩
theorem before_commits (h:ParsedLog L pub prev packet o) (pre:List Ev) :
    commits (pre ++ before o)=commits pre:=by
  have hv:=ProjectedTerminalPrep.suffix_commits pre o
  rw [split_events h,← List.append_assoc,Scheme.commits_append (pre ++ before o)] at hv
  change commits (pre ++ before o) ++ []=_ at hv
  rwa [List.append_nil] at hv
theorem snap_transport {θ:Amb} {l l':List Ev} {σ:Snap}
    (he:commits l=commits l') (h:SnapOKθ θ l' σ):SnapOKθ θ l σ:=by
  intro i ht wd W hc
  rw [he] at hc
  exact h i ht wd W hc
theorem suffix_reach (h:ParsedLog L pub prev packet o)
    {a:WireRows} {ys:ℕ→FE2} {j:ℕ} (hc:check o a ys j=true)
    {pre:List Ev} {θ:Amb} {σ₀ σ₁:Snap}
    (h₀:SnapOKθ θ pre σ₀) (h₁:SnapOKθ θ pre σ₁)
    (ha:AnsOK pre [σ₀,σ₁] 2 (ps o) (rows o)) :
    AReachθ θ (program o.core a ys j) pre [] (suffixEvents o) [σ₀,σ₁]:=by
  let c₀:=Ev.sample (first o)
  let c₁:=Ev.sample (second o)
  obtain ⟨k,hk⟩:=just_before h hc
  change (program o.core a ys j).after (before o ++ [c₀,c₁])=_ at hk
  rw [show before o ++ [c₀,c₁]=(before o ++ [c₀]) ++ [c₁] by simp] at hk
  obtain ⟨k₁,hk₁⟩:=unstep hk
  obtain ⟨k₀,hk₀⟩:=unstep hk₁
  have hr:=quiet_reach θ pre (quiet_before o) hk₀
  rw [before_trail] at hr
  have hm:=before_commits h pre
  have hs₀:=hr.sample σ₀ (first o) hk₀ (snap_transport hm h₀)
  have hm₁:commits (pre ++ (before o ++ [c₀]))=commits pre:=by
    rw [← List.append_assoc,Scheme.commits_append (pre ++ before o),hm]
    exact List.append_nil _
  have hs₁:=hs₀.sample σ₁ (second o) hk₁ (snap_transport hm₁ h₁)
  have hm₂:commits (pre ++ (before o ++ [c₀] ++ [c₁]))=commits pre:=by
    rw [← List.append_assoc,Scheme.commits_append (pre ++ (before o ++ [c₀])),hm₁]
    exact List.append_nil _
  have ha':AnsOK (pre ++ (before o ++ [c₀] ++ [c₁])) [σ₀,σ₁] 2 (ps o) (rows o):=by
    unfold AnsOK
    rw [hm₂]
    exact ha
  have hx:=hs₁.query hk ha'
  rw [split_events h]
  simp only [List.append_assoc,List.cons_append,List.nil_append] at hx
  exact hx
def phase (s:Samples) (a:WireRows) (ys:ℕ→FE2) (j:ℕ) (d:RecursionFast.Digest) :=
  let z:=readProjected (carryPair d)
  finPQP chalE2T (CNPD2.V2 bFmt) (weight (combine (wireTables a j) z))
    (batch (wireValues ys j) z) (gv (replies s).1) (replies s).2
def suffixFamily (s:Samples) (h₀:List Ev) (a:WireRows) (ys:ℕ→FE2)
    (j Nl:ℕ) (d:RecursionFast.Digest)
    (hh:headerPost (replies s) h₀) (hp:kToNat (kOfBytes d.toList) < cutoff 15)
    (hb:d∉wireBad s h₀ a ys j) :
    ASpecFam (phase s a ys j d)
      (fun h => commits h=commits h₀∧h.length=Nl)
      (fun ok h => ok=true→frozen bFmt (ProjectedTerminalWire.word h₀) h ∧
        Readout (ProjectedTerminalWire.word h₀) (gv (replies s).1) (replies s).2 a ys j Nl h)
      εIB_enn:=by
  let S:=Classical.choice (readout_spec (ProjectedTerminalWire.word h₀) (gv (replies s).1)
    (replies s).2 a ys j Nl d hp hb)
  refine S.mono ?_ (fun _ _ h => h) le_rfl
  intro h he
  rw [he.1]
  obtain ⟨W,hW⟩:=hh.1.2
  exact ⟨hh.1.1,⟨32,W,hW⟩,he.2,rfl,hh.2.2.2.2⟩
theorem suffix_end (h:ParsedLog L pub prev packet o)
    {a:WireRows} {ys:ℕ→FE2} {j:ℕ} (hc:check o a ys j=true)
    {start pre:List Ev} (hh:headerPost (replies o.core.samples) start)
    (hb:o.core.second.carry.draw∉wireBad o.core.samples start a ys j)
    {θ:Amb} {σ₀ σ₁:Snap}
    (h₀:SnapOKθ θ pre σ₀) (h₁:SnapOKθ θ pre σ₁)
    (ha:AnsOK pre [σ₀,σ₁] 2 (ps o) (rows o)) :
    let S:=suffixFamily o.core.samples start a ys j pre.length o.core.second.carry.draw
      hh (wire_gate h.core) hb
    Readout (ProjectedTerminalWire.word start) (gv (replies o.core.samples).1)
      (replies o.core.samples).2 a ys j pre.length (pre ++ suffixEvents o) ∨
    ((S.S θ).V pre (suffixEvents o) [σ₀,σ₁]).toNNReal=1:=by
  let S:=suffixFamily o.core.samples start a ys j pre.length o.core.second.carry.draw
    hh (wire_gate h.core) hb
  exact (post_or_paid S (suffix_reach h hc h₀ h₁ ha) (suffix_after h hc)).imp_left
    (fun hz => (hz rfl).2)
section Price
open Lvm.Bip (mchgX_ne_top bankMchg ambOfLog bank_split)
variable {α:Type} {p:VerifierProgram α} {Pre:List Ev→Prop}
  {Post:α→List Ev→Prop} {θ:Amb} {h₀ l:List Ev} {σs₀ σs:List Snap}
  (S:ASpecFam p Pre Post εIB_enn)
def potential (θ:Amb) (h₀ l:List Ev) (σs:List Snap):ℝ≥0 :=
  ((S.S θ).V h₀ l σs).toNNReal
theorem potential_start (θ:Amb) (h₀:List Ev) (hp:Pre h₀) :
    potential S θ h₀ [] []=0:=by
  rw [potential,(S.S θ).start_V _ _ hp,ENNReal.toNNReal_zero]
theorem draw_price (σ:Snap) {k} (hr:AReachθ θ p h₀ σs₀ l σs)
    (ha:p.after l=some (.sample k)) (hs:SnapOKθ θ (h₀ ++ l) σ) :
    ∑ a:RecursionFast.Digest,potential S θ h₀ (l ++ [.sample (chalOf a)]) (σs ++ [σ]) ≤
      2 ^ 256 * potential S θ h₀ l σs:=by
  have hv : ∀ c∈(Finset.univ:Finset E),(S.S θ).V h₀ (l ++ [.sample c]) (σs ++ [σ]) ≠ ⊤ :=
    fun _ _ => ne_top_of_le_ne_top ENNReal.one_ne_top ((S.S θ).le_one _ _ _)
  have hp:(S.S θ).V h₀ l σs ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((S.S θ).le_one _ _ _)
  have notTop:(2:ENNReal)^192 * (S.S θ).V h₀ l σs ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top (by simp)) hp
  have hx:=mul_le_mul_of_nonneg_left ((S.S θ).sample σ hr ha hs)
    (show (0:ENNReal)≤(Fintype.card E:ENNReal) from zero_le)
  rw [← mul_assoc,ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_ne_zero)
    (ENNReal.natCast_ne_top _),one_mul,BF64.card_ext3,Nat.cast_pow,Nat.cast_ofNat] at hx
  have hy:=ENNReal.toNNReal_mono notTop hx
  rw [ENNReal.toNNReal_mul,ENNReal.toNNReal_pow,ENNReal.toNNReal_ofNat] at hy
  rw [chalOf_sum (fun c => potential S θ h₀ (l ++ [Ev.sample c]) (σs ++ [σ]))]
  unfold potential
  rw [← ENNReal.toNNReal_sum hv]
  refine (mul_le_mul_of_nonneg_left hy zero_le).trans_eq ?_
  rw [← mul_assoc,← pow_add,show (64:ℕ) + 192=256 from rfl]
theorem answer_price {i ps k rows} (hr:AReachθ θ p h₀ σs₀ l σs)
    (ha:p.after l=some (.query i ps k)) (hs:AnsOK (h₀ ++ l) σs i ps rows) :
    potential S θ h₀ (l ++ [.query rows]) σs≤potential S θ h₀ l σs :=
  ENNReal.toNNReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top ((S.S θ).le_one _ _ _))
    ((S.S θ).query hr ha hs)
theorem raised_price {θ':Amb} (hle:θ≤θ') :
    potential S θ' h₀ l σs≤(mchgM θ' / mchgM θ).toNNReal * potential S θ h₀ l σs:=by
  have hV:(S.S θ).V h₀ l σs ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((S.S θ).le_one _ _ _)
  have hM0:mchgM θ≠0:=(zero_lt_one.trans_le (one_le_mchgM _)).ne'
  unfold potential
  rw [← ENNReal.toNNReal_mul]
  refine ENNReal.toNNReal_mono (ENNReal.mul_ne_top
    (ENNReal.div_ne_top (mchgM_ne_top _) hM0) hV) ?_
  rw [mul_comm,← mul_div_assoc,ENNReal.le_div_iff_mul_le (Or.inl hM0)
    (Or.inl (mchgM_ne_top _)),mul_comm,mul_comm ((S.S θ).V h₀ l σs)]
  exact S.raise θ θ' hle h₀ l σs
theorem group_price (hr:AReachθ θ p h₀ σs₀ l []) (hne:l≠[])
    (hm:EndsMove l) (hd:(S.S θ).D h₀ l []) :
    potential S θ h₀ l []≤εIB + (mchgX θ).toNNReal:=by
  have hu:=(S.S θ).bound hr hne hm hd
  conv at hu => rhs; rw [← εIB_coe]
  have hv:=ENNReal.toNNReal_mono
    (ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top,mchgX_ne_top θ⟩) hu
  rwa [ENNReal.toNNReal_add ENNReal.coe_ne_top (mchgX_ne_top θ),ENNReal.toNNReal_coe] at hv
theorem inherited_price :
    εIB + 3 * ((logCap:ℝ≥0) / 2^256)=ProjectedLedger.nn (ProjectedLedger.charge .inherited):=by
  unfold ProjectedLedger.charge ProjectedLedger.unitCost ProjectedLedger.q
    ProjectedLedger.previous ProjectedLedger.nn
  rw [← NNReal.coe_inj]
  push_cast [εIB]
  rw [Real.coe_toNNReal _ (by positivity)]
  norm_num [εIBU]
theorem released_price (hl:L.length < logCap) (hθ:θ≤ambOfLog L)
    (hr:AReachθ θ p h₀ σs₀ l []) (hne:l≠[])
    (hm:EndsMove l) (hd:(S.S θ).D h₀ l []) :
    potential S θ h₀ l [] + 3 * ((L.length:ℝ≥0) / 2^256) +
      ((logCap - (L.length + 1):ℕ):ℝ≥0) * (mchgX (ambOfLog L)).toNNReal ≤
      ProjectedLedger.nn (ProjectedLedger.charge .inherited) + bankMchg L:=by
  have hu:=(group_price S hr hne hm hd).trans (add_le_add_right
    (ENNReal.toNNReal_mono (mchgX_ne_top _) (mchgX_mono hθ)) εIB)
  have hf:3 * ((L.length:ℝ≥0) / 2^256)≤3 * ((logCap:ℝ≥0) / 2^256):=by
    gcongr
  rw [← inherited_price,bankMchg,← bank_split hl]
  exact (add_le_add_left (add_le_add hu hf) _).trans_eq (by ac_rfl)
open ProjectedTranscript
theorem chain_meta {q:ByteArray} (h:select q = .chain):Lvm.Bip.mchgMeta q=none:=by
  cases ht:Lvm.Bip.mchgMeta q with
  | none => rfl
  | some x =>
    obtain ⟨i,t,j,p,b⟩:=x
    have hx:=(class_auth q).2.mp (Lvm.Bip.mchgMeta_qTag ht)
    rw [h] at hx
    contradiction
theorem released_price_primary {q:ByteArray} (hq:select q = .chain)
    (d:RecursionFast.Digest) (hl:L.length < logCap) (hθ:θ≤ambOfLog L)
    (hr:AReachθ θ p h₀ σs₀ l []) (hne:l≠[])
    (hm:EndsMove l) (hd:(S.S θ).D h₀ l []) :
    potential S θ h₀ l [] + bankMchg (L ++ [(q,d)])≤εIB + bankMchg L:=by
  have hu:=(group_price S hr hne hm hd).trans (add_le_add_right
    (ENNReal.toNNReal_mono (mchgX_ne_top _) (mchgX_mono hθ)) εIB)
  rw [Lvm.Bip.bankMchg_snoc_eq (Lvm.Bip.noHit_of_meta_none (chain_meta hq)),
    bankMchg,← bank_split hl]
  exact (add_le_add_left hu _).trans_eq (by ac_rfl)
theorem chain_budget {q:ByteArray} (hq:select q = .chain) :
    εIB + (24 + 8 * (fee q:ℝ≥0)) / (2048 * 2^128) =
      ProjectedLedger.nn (ProjectedLedger.charge .inherited):=by
  rw [fee_rust hq,← inherited_price,← NNReal.coe_inj]
  push_cast [logCap]
  norm_num
theorem chain_fresh {q:ByteArray} (ht:q.size∈terminalLengths ++ continuationLengths)
    (d:RecursionFast.Digest) (hl:L.length < logCap) (hθ:θ≤ambOfLog L)
    (hr:AReachθ θ p h₀ σs₀ l []) (hne:l≠[])
    (hm:EndsMove l) (hd:(S.S θ).D h₀ l []) :
    potential S θ h₀ l [] + bankMchg (L ++ [(q,d)]) +
      (24 + 8 * (fee q:ℝ≥0)) / (2048 * 2^128) ≤
      ProjectedLedger.nn (ProjectedLedger.charge .inherited) + bankMchg L:=by
  have hq:=chain_select ht
  rw [← chain_budget hq]
  exact (add_le_add_left
    (released_price_primary S hq d hl hθ hr hne hm hd) _).trans_eq (by ac_rfl)
end Price
def Early (L:Log) (gj:ℕ) (root:RecursionFast.Digest) (p:ℕ):Prop :=
  ∀ d:ℕ,1≤d→d≤22 →
    ∀ (t:ℕ) (et:ByteArray × RecursionFast.Digest),
      gj < t→t < L.length→ L[t]? = some et →
      ∀ (isInt:Bool) (bw:ℕ),
        Lvm.Bip.mchgMeta et.1=some (isInt,2,d,p / 2^(22-d),bw) →
        bw < 248 →
        Lvm.Bip.trimMchg bw et.2∉Lvm.Bip.reachDigestsAt (L.take gj) 2 root d (p / 2^(22-d))
end
end Lvm6.ProjectedTerminalSpec
