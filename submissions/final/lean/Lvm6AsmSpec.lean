import Lvm6AsmRing
import Lvm6FSCert
set_option autoImplicit false
namespace Lvm6
open LeanVM.Parameters LeanVM.Protocol.Compile Lvm.FS RecursionFast Lvm.T
open LeanVM.Protocol.EndToEnd.Front (Doomed)
open scoped ENNReal NNReal
def specTriv {α:Type} (p:VerifierProgram α) {εmax:ℝ≥0∞} :
    Spec p (fun _ ↦ True) (fun _ _ ↦ True) εmax 0 0 where
  D _ _:=True
  V _ _:=0
  le_one _ _:=zero_le_one
  start_D _ _:=trivial
  start_V _ _:=le_rfl
  read _ _ _ _:=trivial
  grind _ _ _:=trivial
  commit _ _ _ _ _:=trivial
  sample _ _:=by simp
  query _ _ _:=le_rfl
  moveEnd _ _ _ hD:=(hD trivial).elim
  retEnd _ _ hD:=(hD trivial).elim
  retDoom _ _ _:=by simp
  post _ _ _:=trivial
  bound _ _ _ _:=by simp
def Stmt.spongeSpec6 (spongeProg:Shape→Hdr→VerifierProgram TreeOut)
    (SGood:Hdr→Stack→Prop):Prop :=
  ∀ sh x,DoomSpec (spongeProg sh x) (SGood x) (fun o q ↦ o.Holds sh.M q)
def GoodAll (SGood TGood:Hdr→Stack→Prop) (sh:Shape) (x:Hdr) (q:Stack):Prop :=
  TreeOkAt sh.logN q x.h∧SGood x q∧TGood x q
def ExtAll (I:Shape→OpeningIface) (SGood TGood:Hdr→Stack→Prop) (sh:Shape)
    (x:List UInt8) (h:List Ev):Prop :=
  (I sh).pinned h ∧ ∃ q∈(I sh).cands h,GoodAll SGood TGood sh (hdrView sh x) q
def Stmt.commitMA (commitProg:Shape→VerifierProgram StackClaim6):Prop :=
  ∀ sh,RetAll (fun c0:StackClaim6 ↦ c0.Multiaffine sh.M) (commitProg sh)
def Stmt.treeMA (treeProg:Shape→Hdr→VerifierProgram TreeOut):Prop :=
  ∀ sh x,RetAll (fun o:TreeOut ↦ ∀ c∈o.claims,c.Multiaffine sh.M) (treeProg sh x)
def Stmt.spongeMA (spongeProg:Shape→Hdr→VerifierProgram TreeOut):Prop :=
  ∀ sh x,RetAll (fun o:TreeOut ↦ ∀ c∈o.claims,c.Multiaffine sh.M) (spongeProg sh x)
def Stmt.typedMA (typedProg:Shape→Hdr→VerifierProgram (List StackClaim6)):Prop :=
  ∀ sh x,RetAll (fun ty:List StackClaim6 ↦ ∀ c∈ty,c.Multiaffine sh.M) (typedProg sh x)
structure PhaseSpecs (Φ:Phases) (I:Shape→OpeningIface) (SGood TGood:Hdr→Stack→Prop) :
    Prop where
  commit:Stmt.commitSpec6 I Φ.commit
  tree:Stmt.treeSpec Φ.tree
  sponge:Stmt.spongeSpec6 Φ.sponge SGood
  typed:Stmt.typedSpecE Φ.typed TGood
  ring:Stmt.ringSpec6 Φ.ring
  opening:Stmt.openSpec6 I Φ.whir
  listL : ∀ sh,(I sh).L₀≤sh.L₀
  ncTree : ∀ sh x,Stmt.noCommit (Φ.tree sh x)
  ncSponge : ∀ sh x,Stmt.noCommit (Φ.sponge sh x)
  ncTyped : ∀ sh x,Stmt.noCommit (Φ.typed sh x)
  ncRing : ∀ sh sl st,Stmt.noCommit (Φ.ring sh sl st)
  maCommit:Stmt.commitMA Φ.commit
  maTree:Stmt.treeMA Φ.tree
  maSponge:Stmt.spongeMA Φ.sponge
  maTyped:Stmt.typedMA Φ.typed
theorem stackedOf_ma {μ:ℕ} {c0:StackClaim6} {t s:TreeOut} {ty:List StackClaim6}
    (h0:c0.Multiaffine μ) (ht : ∀ c∈t.claims,c.Multiaffine μ)
    (hs : ∀ c∈s.claims,c.Multiaffine μ) (hty : ∀ c∈ty,c.Multiaffine μ) :
    ∀ c∈stackedOf c0 t s ty,c.Multiaffine μ:=by
  intro c hc
  simp only [stackedOf,List.mem_cons,List.mem_append] at hc
  rcases hc with rfl | hc | hc | hc
  · exact h0
  · exact ht c hc
  · exact hs c hc
  · exact hty c hc
section Chain
variable {Φ:Phases} {I:Shape→OpeningIface} {SGood TGood:Hdr→Stack→Prop}
  (H:PhaseSpecs Φ I SGood TGood) (sh:Shape)
def JT (I:Shape→OpeningIface) (sh:Shape) (c0:StackClaim6) (h:List Ev):Prop :=
  (I sh).pinned h∧(commits h).length=1∧(I sh).Tied sh.M c0 h
theorem jt_append {c0:StackClaim6} {h₀ l:List Ev} (hl:commits l=[]) (h:JT I sh c0 h₀) :
    JT I sh c0 (h₀ ++ l) :=
  ⟨(I sh).pinned_append h₀ l h.1,
    (by rw [VerifierProgram.commits_app,hl,List.append_nil]; exact h.2.1),
    OpeningIface.Tied.append l h.1 h.2.2⟩
noncomputable def phaseSpec {α:Type} {p:VerifierProgram α} {Good:Stack→Prop}
    {Holds:α→Stack→Prop} (hD:DoomSpec p Good Holds) (hnc:Stmt.noCommit p)
    (c0:StackClaim6) (R:Stack→Prop) :
    Spec p (fun h ↦ JT I sh c0 h∧Doomed (I sh).cands (fun q ↦ Good q∧R q) h)
      (fun out h ↦ Doomed (I sh).cands (fun q ↦ Holds out q∧R q) h∧JT I sh c0 h) εI 0 0 :=
  ((hD (I sh).cands R (I sh).pinned (I sh).cands_append (I sh).pinned_sub).some.frame (JT I sh c0)
    (fun h₀ l hr hj ↦ jt_append sh (hnc h₀ l hr) hj)).mono (fun _ hp ↦ ⟨⟨hp.1.1,hp.2⟩,hp.1⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
noncomputable def batchSpec (sl:List SliceClaim) (st:List StackClaim6) (hsl:sl.length≤2)
    (hma : ∀ c∈st,c.Multiaffine sh.M) :
    Spec (batchJ Φ sh sl st)
      (fun h ↦ ((I sh).pinned h∧(commits h).length=1)∧Doomed (I sh).ball
        (fun q ↦ (∀ c∈sl,c.Holds sh.M q) ∧ ∀ c∈st,c.Holds sh.M q) h)
      (fun cl h ↦ (cl.Multiaffine sh.M∧Doomed (I sh).ball (fun q ↦ cl.Holds sh.M q) h) ∧
        ((I sh).pinned h∧(commits h).length=1)) εI 0 0 :=
  (Spec.require (c:=sl.length + st.length≤sh.J₀) (Post:=fun _ h ↦ (((I sh).pinned h ∧
      (commits h).length=1)∧Doomed (I sh).ball
        (fun q ↦ (∀ c∈sl,c.Holds sh.M q) ∧ ∀ c∈st,c.Holds sh.M q) h) ∧
      sl.length + st.length≤sh.J₀) fun _ hp hc ↦ ⟨hp,hc⟩).bind' fun _ ↦
    if hc:sl.length + st.length≤sh.J₀ then
      ((H.ring sh sl st hsl hc hma (I sh).ball (I sh).pinned (I sh).ball_append fun h hp ↦
          ⟨((I sh).ball_card h hp).1,((I sh).ball_card h hp).2.trans (H.listL sh)⟩).some.frame
        (fun h ↦ (I sh).pinned h∧(commits h).length=1) (fun h₀ l hr hj ↦
          ⟨(I sh).pinned_append h₀ l hj.1,by
            rw [VerifierProgram.commits_app,H.ncRing sh sl st h₀ l hr,List.append_nil]
            exact hj.2⟩)).mono
        (fun _ hp ↦ ⟨⟨hp.1.1.1,hp.1.2⟩,hp.1.1⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hp ↦ hc hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
open Classical in
noncomputable def doomChain (x:Hdr) (c0:StackClaim6) (h0:c0.Multiaffine sh.M) :
    Spec (rest6 Φ sh x c0)
      (fun h ↦ JT I sh c0 h∧Doomed (I sh).cands (fun q ↦ TreeOkAt sh.logN q x.h ∧
        SGood x q∧TGood x q) h) (fun b _ ↦ b=false) εI 0 0 :=
  ((phaseSpec sh (H.tree sh x) (H.ncTree sh x) c0 (fun q ↦ SGood x q∧TGood x q)).retInv
    (fun t ↦ ∀ c∈t.claims,c.Multiaffine sh.M) (H.maTree sh x).ret).bind' fun t ↦
  if ht : ∀ c∈t.claims,c.Multiaffine sh.M then
  (((phaseSpec sh (H.sponge sh x) (H.ncSponge sh x) c0
    (fun q ↦ t.Holds sh.M q∧TGood x q)).retInv
    (fun s ↦ ∀ c∈s.claims,c.Multiaffine sh.M) (H.maSponge sh x).ret).mono
    (fun _ hp ↦ ⟨hp.1.2,hp.1.1.mono fun _ hq ↦ ⟨hq.2.1,hq.1,hq.2.2⟩⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun s ↦
  if hs : ∀ c∈s.claims,c.Multiaffine sh.M then
  (((phaseSpec sh (H.typed sh x) (H.ncTyped sh x) c0
    (fun q ↦ s.Holds sh.M q∧t.Holds sh.M q)).retInv
    (fun ty ↦ ∀ c∈ty,c.Multiaffine sh.M) (H.maTyped sh x).ret).mono
    (fun _ hp ↦ ⟨hp.1.2,hp.1.1.mono fun _ hq ↦ ⟨hq.2.1,hq.2.2,hq.1⟩⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun ty ↦
  if hty : ∀ c∈ty,c.Multiaffine sh.M then
  ((batchSpec H sh [t.slices,s.slices] (stackedOf c0 t s ty) (by simp)
      (stackedOf_ma h0 ht hs hty)).mono
    (fun _ hp ↦ ⟨⟨hp.1.2.1,hp.1.2.2.1⟩,(OpeningIface.doomed_ball hp.1.2.2.2 hp.1.1).mono
      fun q hq ↦ by
      obtain ⟨hsl,hst⟩:=hq
      simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at hsl
      simp only [stackedOf,List.mem_cons,List.mem_append,forall_eq_or_imp] at hst
      exact ⟨hst.1,fun c hc ↦ hst.2 c (Or.inr (Or.inr hc)),⟨hsl.2,fun c hc ↦ hst.2 c (Or.inr
        (Or.inl hc))⟩,⟨hsl.1,fun c hc ↦ hst.2 c (Or.inl hc)⟩⟩⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun cl ↦
  if hcl:cl.Multiaffine sh.M then
    (H.opening sh cl hcl).some.mono (fun _ hp ↦ ⟨hp.2.2,hp.1.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl
      le_rfl
  else Spec.dead.mono (fun _ hp ↦ hcl hp.1.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hty hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hs hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ ht hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
theorem extAll_append (x:List UInt8) (h₀ l:List Ev) (h:ExtAll I SGood TGood sh x h₀) :
    ExtAll I SGood TGood sh x (h₀ ++ l) :=
  ⟨(I sh).pinned_append h₀ l h.1,by rw [(I sh).cands_append h₀ l h.1]; exact h.2⟩
noncomputable def extSpec {α:Type} (p:VerifierProgram α) (x:List UInt8) :
    Spec p (ExtAll I SGood TGood sh x) (fun _ h ↦ ExtAll I SGood TGood sh x h) εI 0 0 :=
  ((specTriv p).frame (ExtAll I SGood TGood sh x) fun h₀ l _ h ↦ extAll_append sh x h₀ l h).mono
    (fun _ h ↦ ⟨trivial,h⟩) (fun _ _ h ↦ h.2) le_rfl le_rfl le_rfl
def casePre (A B:List Ev→Prop):Bool→List Ev→Prop
  | true => A
  | false => B
noncomputable def restSpec (x:List UInt8) (c0:StackClaim6) (h0:c0.Multiaffine sh.M) :
    Spec (rest6 Φ sh (hdrView sh x) c0)
      (fun h ↦ (I sh).pinned h∧(commits h).length=1∧(I sh).Tied sh.M c0 h)
      (fun b h ↦ b=true→ExtAll I SGood TGood sh x h) εI 0 0:=by
  classical
  refine (Spec.exPre (ι:=Bool) (Pre:=casePre (ExtAll I SGood TGood sh x)
    (fun h ↦ JT I sh c0 h∧Doomed (I sh).cands (fun q ↦ GoodAll SGood TGood sh
      (hdrView sh x) q) h)) fun i ↦ ?_).mono (fun h hp ↦ ?_) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  · cases i
    · exact (doomChain H sh (hdrView sh x) c0 h0).mono (fun _ h ↦ h) (fun b _ hb hb' ↦ by
        simp [hb] at hb') le_rfl le_rfl le_rfl
    · exact (extSpec sh _ x).mono (fun _ h ↦ h) (fun _ _ h _ ↦ h) le_rfl le_rfl le_rfl
  · by_cases he:ExtAll I SGood TGood sh x h
    · exact ⟨true,he⟩
    · exact ⟨false,hp,fun q hq hg ↦ he ⟨hp.1,q,hq,hg⟩⟩
open Classical in
noncomputable def spec6 (vk:Digest) (x:List UInt8) :
    Spec (prog6 Φ sh vk x) (fun h ↦ h=[]) (fun b h ↦ b=true→ExtAll I SGood TGood sh x h)
      εI 0 0 :=
  ((H.commit sh).some.retInv (fun c0 ↦ c0.Multiaffine sh.M) (H.maCommit sh).ret).bind' fun c0 ↦
    if h0:c0.Multiaffine sh.M then
      (restSpec H sh x c0 h0).mono (fun _ hp ↦ hp.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hp ↦ h0 hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
end Chain
def Stmt.openGood6 (GW:Shape→List Ev→Prop)
    (whirProg:Shape→StackClaim6→VerifierProgram Bool):Prop :=
  ∀ sh cl,Nonempty (Spec (whirProg sh cl) (fun h ↦ (commits h).length=1)
    (fun b h ↦ b=true→GW sh h) εI 0 0)
def Stmt.openGoodC (GWc:Shape→StackClaim6→List Ev→Prop)
    (whirProg:Shape→StackClaim6→VerifierProgram Bool):Prop :=
  ∀ sh cl,Nonempty (Spec (whirProg sh cl) (fun h ↦ (commits h).length=1)
    (fun b h ↦ b=true→GWc sh cl h) εI 0 0)
theorem Stmt.openGoodC_of {GW:Shape→List Ev→Prop}
    {whirProg:Shape→StackClaim6→VerifierProgram Bool} (HG:Stmt.openGood6 GW whirProg) :
    Stmt.openGoodC (fun sh _ h ↦ GW sh h) whirProg:=HG
open Classical in
noncomputable def ringSpecU {ringProg:Shape→List SliceClaim→List StackClaim6 →
      VerifierProgram StackClaim6} (HR:Stmt.ringSpec6 ringProg) (sh:Shape) (sl:List SliceClaim)
    (st:List StackClaim6) (hsl:sl.length≤2) (hc:sl.length + st.length≤sh.J₀)
    (hma : ∀ c∈st,c.Multiaffine sh.M) (C:List Ev→Set Stack) (G:List Ev→Prop)
    (hC : ∀ h₀ l,G h₀→C (h₀ ++ l)=C h₀) (hcard : ∀ h,G h→(C h).Finite∧(C h).ncard≤sh.L₀) :
    Spec (ringProg sh sl st) G (fun out h ↦ out.Multiaffine sh.M ∧ ∀ q∈C h,out.Holds sh.M q →
      (∀ c∈sl,c.Holds sh.M q) ∧ ∀ c∈st,c.Holds sh.M q) εI 0 0 :=
  (HR sh sl st hsl hc hma
    (fun h ↦ {q | q∈C h ∧ ¬ ((∀ c∈sl,c.Holds sh.M q) ∧ ∀ c∈st,c.Holds sh.M q)}) G
    (fun h₀ l hg ↦ by simp only [hC h₀ l hg])
    (fun h hg ↦ by
      have hsub:=Set.sep_subset (C h) fun q ↦ ¬ ((∀ c∈sl,c.Holds sh.M q) ∧ ∀ c∈st,c.Holds sh.M q)
      exact ⟨(hcard h hg).1.subset hsub,(Set.ncard_le_ncard hsub (hcard h hg).1).trans (hcard h hg).2⟩)).some.mono
    (fun _ hg ↦ ⟨hg,fun _ hq ↦ hq.2⟩)
    (fun _ _ hp ↦ ⟨hp.1,fun q hq ho ↦ by_contra fun hn ↦ hp.2 q ⟨hq,hn⟩ ho⟩) le_rfl le_rfl le_rfl
noncomputable def ringPhase6U (sh:Shape) (sl:List SliceClaim) (st:List StackClaim6)
    (hsl:sl.length≤2) (hc:sl.length + st.length≤sh.J₀) (hma : ∀ c∈st,c.Multiaffine sh.M)
    (C:List Ev→Set Stack) (G:List Ev→Prop) (hC : ∀ h₀ l,G h₀→C (h₀ ++ l)=C h₀)
    (hcard : ∀ h,G h→(C h).Finite∧(C h).ncard≤sh.L₀) :
    Spec (ringPhase6 sh sl st) G (fun out h ↦ out.Multiaffine sh.M ∧ ∀ q∈C h,out.Holds sh.M q →
      (∀ c∈sl,c.Holds sh.M q) ∧ ∀ c∈st,c.Holds sh.M q) εI 0 0 :=
  ringSpecU ringSpec6_asm sh sl st hsl hc hma C G hC hcard
def BatchTie (I:Shape→OpeningIface) (sh:Shape) (cl:StackClaim6) (h:List Ev):Prop :=
  ∀ q∈(I sh).ball h,cl.Holds sh.M q→q∈(I sh).cands h
def RG (I:Shape→OpeningIface) (GWc:Shape→StackClaim6→List Ev→Prop) (sh:Shape)
    (h:List Ev):Prop :=
  ∃ cl:StackClaim6,cl.Multiaffine sh.M∧BatchTie I sh cl h∧GWc sh cl h
theorem batchTie_append {I:Shape→OpeningIface} {sh:Shape} {cl:StackClaim6} {h₀:List Ev}
    (l:List Ev) (hp:(I sh).pinned h₀) (ht:BatchTie I sh cl h₀):BatchTie I sh cl (h₀ ++ l):=by
  intro q hq hcl
  rw [(I sh).cands_append h₀ l hp]
  exact ht q (by rwa [(I sh).ball_append h₀ l hp] at hq) hcl
theorem RG.mem_cands {I:Shape→OpeningIface} {GWc:Shape→StackClaim6→List Ev→Prop}
    {sh:Shape} {h:List Ev} (hr:RG I GWc sh h) :
    ∃ cl:StackClaim6,cl.Multiaffine sh.M∧GWc sh cl h ∧
      ∀ q∈(I sh).ball h,cl.Holds sh.M q→q∈(I sh).cands h :=
  let ⟨cl,hm,ht,hg⟩:=hr; ⟨cl,hm,hg,ht⟩
section ChainG
variable {Φ:Phases} {I:Shape→OpeningIface} {SGood TGood:Hdr→Stack→Prop}
  (H:PhaseSpecs Φ I SGood TGood) {GWc:Shape→StackClaim6→List Ev→Prop}
  (HG:Stmt.openGoodC GWc Φ.whir) (sh:Shape)
def ExtC (I:Shape→OpeningIface) (SGood TGood:Hdr→Stack→Prop) (sh:Shape) (x:List UInt8)
    (h:List Ev):Prop :=
  ExtAll I SGood TGood sh x h∧(commits h).length=1
theorem extC_append (x:List UInt8) {h₀ l:List Ev} (hl:commits l=[])
    (h:ExtC I SGood TGood sh x h₀):ExtC I SGood TGood sh x (h₀ ++ l) :=
  ⟨extAll_append sh x h₀ l h.1,by rw [VerifierProgram.commits_app,hl,List.append_nil]; exact h.2⟩
def ExtT (I:Shape→OpeningIface) (SGood TGood:Hdr→Stack→Prop) (sh:Shape) (x:List UInt8)
    (c0:StackClaim6) (h:List Ev):Prop :=
  ExtC I SGood TGood sh x h∧(I sh).Tied sh.M c0 h
theorem extT_append (x:List UInt8) (c0:StackClaim6) {h₀ l:List Ev} (hl:commits l=[])
    (h:ExtT I SGood TGood sh x c0 h₀):ExtT I SGood TGood sh x c0 (h₀ ++ l) :=
  ⟨extC_append sh x hl h.1,OpeningIface.Tied.append l h.1.1.1 h.2⟩
noncomputable def extTSpec {α:Type} (p:VerifierProgram α) (hnc:Stmt.noCommit p) (x:List UInt8)
    (c0:StackClaim6) :
    Spec p (ExtT I SGood TGood sh x c0) (fun _ h ↦ ExtT I SGood TGood sh x c0 h) εI 0 0 :=
  ((specTriv p).frame (ExtT I SGood TGood sh x c0) fun h₀ l hr h ↦
    extT_append sh x c0 (hnc h₀ l hr) h).mono
    (fun _ h ↦ ⟨trivial,h⟩) (fun _ _ h ↦ h.2) le_rfl le_rfl le_rfl
open Classical in
noncomputable def extChainG (x:List UInt8) (c0:StackClaim6) (h0:c0.Multiaffine sh.M) :
    Spec (rest6 Φ sh (hdrView sh x) c0) (ExtT I SGood TGood sh x c0)
      (fun b h ↦ b=true→ExtAll I SGood TGood sh x h∧RG I GWc sh h) εI 0 0 :=
  ((extTSpec sh (Φ.tree sh (hdrView sh x)) (H.ncTree sh _) x c0).retInv
    (fun t ↦ ∀ c∈t.claims,c.Multiaffine sh.M) (H.maTree sh _).ret).bind' fun t ↦
  if ht : ∀ c∈t.claims,c.Multiaffine sh.M then
  (((extTSpec sh (Φ.sponge sh (hdrView sh x)) (H.ncSponge sh _) x c0).retInv
    (fun s ↦ ∀ c∈s.claims,c.Multiaffine sh.M) (H.maSponge sh _).ret).mono
    (fun _ hp ↦ hp.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun s ↦
  if hs : ∀ c∈s.claims,c.Multiaffine sh.M then
  (((extTSpec sh (Φ.typed sh (hdrView sh x)) (H.ncTyped sh _) x c0).retInv
    (fun ty ↦ ∀ c∈ty,c.Multiaffine sh.M) (H.maTyped sh _).ret).mono
    (fun _ hp ↦ hp.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun ty ↦
  if hty : ∀ c∈ty,c.Multiaffine sh.M then
  ((Spec.require (c:=[t.slices,s.slices].length + (stackedOf c0 t s ty).length≤sh.J₀)
      (Post:=fun _ h ↦ ExtT I SGood TGood sh x c0 h ∧
        [t.slices,s.slices].length + (stackedOf c0 t s ty).length≤sh.J₀)
      fun _ hp hc ↦ ⟨hp.1,hc⟩).bind' fun _ ↦
    if hc:[t.slices,s.slices].length + (stackedOf c0 t s ty).length≤sh.J₀ then
      ((ringSpecU H.ring sh [t.slices,s.slices] (stackedOf c0 t s ty) (by simp) hc
          (stackedOf_ma h0 ht hs hty) (I sh).ball (I sh).pinned (I sh).ball_append fun h hp ↦
          ⟨((I sh).ball_card h hp).1,((I sh).ball_card h hp).2.trans (H.listL sh)⟩).frame
        (ExtT I SGood TGood sh x c0) fun h₀ l hr hj ↦
          extT_append sh x c0 (H.ncRing sh _ _ h₀ l hr) hj).mono
        (fun _ hp ↦ ⟨hp.1.1.1.1,hp.1⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hp ↦ hc hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun cl ↦
  ((HG sh cl).some.frame
    (fun h ↦ ExtAll I SGood TGood sh x h∧cl.Multiaffine sh.M∧BatchTie I sh cl h)
    fun h₀ l _ h ↦ ⟨extAll_append sh x h₀ l h.1,h.2.1,batchTie_append l h.1.1 h.2.2⟩).mono
    (fun _ hp ↦ ⟨hp.2.1.2,hp.2.1.1,hp.1.1,fun q hq hcl ↦
      (hp.2.2 q hq).1 ((hp.1.2 q hq hcl).2 c0 (by simp [stackedOf]))⟩)
    (fun _ _ hp hb ↦ ⟨hp.2.1,cl,hp.2.2.1,hp.2.2.2,hp.1 hb⟩) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hty hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hs hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ ht hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
noncomputable def restSpecG (x:List UInt8) (c0:StackClaim6) (h0:c0.Multiaffine sh.M) :
    Spec (rest6 Φ sh (hdrView sh x) c0)
      (fun h ↦ (I sh).pinned h∧(commits h).length=1∧(I sh).Tied sh.M c0 h)
      (fun b h ↦ b=true→ExtAll I SGood TGood sh x h∧RG I GWc sh h) εI 0 0:=by
  classical
  refine (Spec.exPre (ι:=Bool) (Pre:=casePre (ExtT I SGood TGood sh x c0)
    (fun h ↦ JT I sh c0 h∧Doomed (I sh).cands (fun q ↦ GoodAll SGood TGood sh
      (hdrView sh x) q) h)) fun i ↦ ?_).mono (fun h hp ↦ ?_) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  · cases i
    · exact (doomChain H sh (hdrView sh x) c0 h0).mono (fun _ h ↦ h) (fun b _ hb hb' ↦ by
        simp [hb] at hb') le_rfl le_rfl le_rfl
    · exact extChainG H HG sh x c0 h0
  · by_cases he:ExtAll I SGood TGood sh x h
    · exact ⟨true,⟨he,hp.2.1⟩,hp.2.2⟩
    · exact ⟨false,hp,fun q hq hg ↦ he ⟨hp.1,q,hq,hg⟩⟩
open Classical in
noncomputable def spec6G (vk:Digest) (x:List UInt8) :
    Spec (prog6 Φ sh vk x) (fun h ↦ h=[])
      (fun b h ↦ b=true→ExtAll I SGood TGood sh x h∧RG I GWc sh h) εI 0 0 :=
  ((H.commit sh).some.retInv (fun c0 ↦ c0.Multiaffine sh.M) (H.maCommit sh).ret).bind' fun c0 ↦
    if h0:c0.Multiaffine sh.M then
      (restSpecG H HG sh x c0 h0).mono (fun _ hp ↦ hp.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hp ↦ h0 hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
end ChainG
theorem εI6_eq:((εI6:ℝ≥0):ℝ≥0∞)=εI:=by
  simp [εI6,εI,ENNReal.coe_mul,ENNReal.coe_pow,ENNReal.coe_inv,ENNReal.inv_pow]
theorem zero_le_εI6:(0:ℝ≥0∞)≤(εI6:ℝ≥0):=zero_le
noncomputable def SI6 {Φ:Phases} {I:Shape→OpeningIface} {SGood TGood:Hdr→Stack→Prop}
    (H:PhaseSpecs Φ I SGood TGood) (sh:Shape) (vk:Digest) (x:List UInt8) :
    Spec ((schemeOf (prog6 Φ) sh vk).P x) (fun h ↦ h=[])
      (fun b h ↦ b=true→ExtAll I SGood TGood sh x h) ((εI6:ℝ≥0):ℝ≥0∞) 0 0 :=
  (spec6 H sh vk x).mono (fun _ h ↦ h) (fun _ _ h ↦ h) εI6_eq.ge le_rfl le_rfl
noncomputable def kcertAsm {Φ:Phases} {sh:Shape} {I:Shape→OpeningIface}
    {SGood TGood:Hdr→Stack→Prop} {R:Digest→Wit→Prop}
    (H:PhaseSpecs Φ I SGood TGood) (hF:PhasesFollow Φ sh) (vk:Digest)
    (X:Ext6 (schemeOf (prog6 Φ) sh vk) R (ExtAll I SGood TGood sh)) :
    KCert (schemeOf (prog6 Φ) sh vk) R :=
  kcert6 (prog6 Φ) sh vk (SI6 H sh vk) zero_le_εI6 (prog6_noGrind Φ hF vk) X
theorem sound_asm {VS:Shape→SProg} {EX:Digest→RecursionFast.Proof→Log→Option Wit}
    {Φ:Phases} {sh:Shape}
    {I:Shape→OpeningIface} {SGood TGood:Hdr→Stack→Prop}
    (H:PhaseSpecs Φ I SGood TGood) (hF:PhasesFollow Φ sh)
    (X : ∀ vk,Ext6 (schemeOf (prog6 Φ) sh vk) (Rel (accV (VS sh) vk))
      (ExtAll I SGood TGood sh))
    (hE : ∀ vk,ExtEq6 EX (kcertAsm H hF vk (X vk))) :
    ∀ vk,∃ K:KCert (schemeOf (prog6 Φ) sh vk) (Rel (accV (VS sh) vk)),
      Scheme.εFS K≤(2:ℝ≥0)⁻¹ ^ 128∧ExtEq6 EX K :=
  sound6 (Ext:=fun _ ↦ ExtAll I SGood TGood sh) (fun vk ↦ SI6 H sh vk) zero_le_εI6
    (fun vk ↦ prog6_noGrind Φ hF vk) X hE
noncomputable def SI6G {Φ:Phases} {I:Shape→OpeningIface} {SGood TGood:Hdr→Stack→Prop}
    (H:PhaseSpecs Φ I SGood TGood) {GWc:Shape→StackClaim6→List Ev→Prop}
    (HG:Stmt.openGoodC GWc Φ.whir) (sh:Shape) (vk:Digest) (x:List UInt8) :
    Spec ((schemeOf (prog6 Φ) sh vk).P x) (fun h ↦ h=[])
      (fun b h ↦ b=true→ExtAll I SGood TGood sh x h∧RG I GWc sh h) ((εI6:ℝ≥0):ℝ≥0∞) 0 0 :=
  (spec6G H HG sh vk x).mono (fun _ h ↦ h) (fun _ _ h ↦ h) εI6_eq.ge le_rfl le_rfl
noncomputable def kcertAsmG {Φ:Phases} {sh:Shape} {I:Shape→OpeningIface}
    {SGood TGood:Hdr→Stack→Prop} {R:Digest→Wit→Prop}
    {GWc:Shape→StackClaim6→List Ev→Prop}
    (H:PhaseSpecs Φ I SGood TGood) (HG:Stmt.openGoodC GWc Φ.whir) (hF:PhasesFollow Φ sh)
    (vk:Digest)
    (X:Ext6 (schemeOf (prog6 Φ) sh vk) R (fun x h ↦ ExtAll I SGood TGood sh x h∧RG I GWc sh h)) :
    KCert (schemeOf (prog6 Φ) sh vk) R :=
  kcert6 (prog6 Φ) sh vk (SI6G H HG sh vk) zero_le_εI6 (prog6_noGrind Φ hF vk) X
theorem sound_asmG {VS:Shape→SProg} {EX:Digest→RecursionFast.Proof→Log→Option Wit}
    {Φ:Phases} {sh:Shape}
    {I:Shape→OpeningIface} {SGood TGood:Hdr→Stack→Prop}
    {GWc:Shape→StackClaim6→List Ev→Prop}
    (H:PhaseSpecs Φ I SGood TGood) (HG:Stmt.openGoodC GWc Φ.whir) (hF:PhasesFollow Φ sh)
    (X : ∀ vk,Ext6 (schemeOf (prog6 Φ) sh vk) (Rel (accV (VS sh) vk))
      (fun x h ↦ ExtAll I SGood TGood sh x h∧RG I GWc sh h))
    (hE : ∀ vk,ExtEq6 EX (kcertAsmG H HG hF vk (X vk))) :
    ∀ vk,∃ K:KCert (schemeOf (prog6 Φ) sh vk) (Rel (accV (VS sh) vk)),
      Scheme.εFS K≤(2:ℝ≥0)⁻¹ ^ 128∧ExtEq6 EX K :=
  sound6 (Ext:=fun _ x h ↦ ExtAll I SGood TGood sh x h∧RG I GWc sh h)
    (fun vk ↦ SI6G H HG sh vk) zero_le_εI6 (fun vk ↦ prog6_noGrind Φ hF vk) X hE
def F6 (Φ:Phases) (sh:Shape) (vk:Digest) (π:ByteArray) (acc:List V.NV):Bool :=
  V.replay (prog6 Φ sh vk ((Lvm.Replay.bl π).take (V.hdrLen (toV sh))))
    (acc.map (V.NV.val π)).reverse
def VSasm (Φ:Phases) (sh:Shape):SProg:=fun vk c π ↦ V.VS6 (toV sh) (F6 Φ sh vk) vk c π
theorem refines6_asm (Φ:Phases):Stmt.refines6 (VSasm Φ) (prog6 Φ):=by
  intro sh vk L c π _ h
  rw [VSasm,V.VS6_refines (toV sh) vk (fun x acc ↦ V.replay (prog6 Φ sh vk x) acc.reverse)
    (F6 Φ sh vk) (fun _ _ ↦ rfl)] at h
  exact V.replay_refines (toV sh) vk (prog6 Φ sh vk) L c π h
end Lvm6
