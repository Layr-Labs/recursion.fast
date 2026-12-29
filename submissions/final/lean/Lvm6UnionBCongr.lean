import LvmCompile
import LvmPotential

-- Lvm6UnionCongr.lean
section
set_option autoImplicit false
namespace Lvm.FS
open LeanVM.Parameters RecursionFast
open LeanVM.Protocol.Compile hiding Proof
def CommitsIn (K:ℕ→ℕ→Prop):VerifierProgram Bool→Prop
  | .ret _ => True
  | .fail => True
  | .read k => ∀ x,CommitsIn K (k x)
  | .sample k => ∀ c,CommitsIn K (k c)
  | .grind _ k => CommitsIn K k
  | .commit ht w k => K ht w∧CommitsIn K k
  | .query _ _ k => ∀ r,CommitsIn K (k r)
namespace Scheme
structure AgreeOn (S S':Scheme) (K:ℕ→ℕ→Prop):Prop where
  decE:S.decE=S'.decE
  decK:S.decK=S'.decK
  chal:S.chal=S'.chal
  rw:S.rw=S'.rw
  cap : ∀ ht w,K ht w→S.capOf ht w=S'.capOf ht w
  occ : ∀ ht w,K ht w→S.occ ht w=S'.occ ht w
variable {S S':Scheme} {K:ℕ→ℕ→Prop}
theorem capI_congr (hA:AgreeOn S S' K) {ht w:ℕ} (hk:K ht w) (b:Bytes) :
    S.capI ht w b=S'.capI ht w b:=by
  simp only [capI,capBytes,hA.cap ht w hk]
theorem capBytes_congr (hA:AgreeOn S S' K) {ht w:ℕ} (hk:K ht w):S.capBytes ht w=S'.capBytes ht w:=by
  simp only [capBytes,hA.cap ht w hk]
theorem lb_congr (hA:AgreeOn S S' K) {ci:CapI} (hk:K ci.ht ci.wd):S.lb ci=S'.lb ci:=by
  simp only [lb,hA.occ _ _ hk]
theorem padRow_congr (hA:AgreeOn S S' K) {ci:CapI} (hk:K ci.ht ci.wd) (b:Bytes) :
    S.padRow ci b=S'.padRow ci b:=by
  simp only [padRow,hA.occ _ _ hk,hA.decK]
theorem openOne_congr (hA:AgreeOn S S' K) {ci:CapI} (hk:K ci.ht ci.wd) (p:ℕ) (body:Bytes) :
    S.openOne ci p body=S'.openOne ci p body:=by
  simp only [openOne,lb_congr hA hk,padRow_congr hA hk]
theorem openAll_congr (hA:AgreeOn S S' K) {ci:CapI} (hk:K ci.ht ci.wd) :
    ∀ (ps:List ℕ) (body:Bytes),S.openAll ci ps body=S'.openAll ci ps body
  | [],_ => rfl
  | p :: ps,body => by
    simp only [openAll,openOne_congr hA hk,openAll_congr hA hk ps]
theorem runW_congr (hA:AgreeOn S S' K) :
    ∀ (p:VerifierProgram Bool),CommitsIn K p → ∀ (n:ℕ) (st:Digest) (buf:Bytes) (caps:List CapI)
      (body:Bytes),(∀ ci∈caps,K ci.ht ci.wd) →
      S.runW n p st buf caps body=S'.runW n p st buf caps body
  | .ret _,_,_,_,_,_,_,_ => rfl
  | .fail,_,_,_,_,_,_,_ => rfl
  | .grind _ _,_,_,_,_,_,_,_ => rfl
  | .read k,hp,n,st,buf,caps,body,hc => by
    simp only [runW,hA.rw,hA.decE]
    split
    · rfl
    · exact runW_congr hA _ (hp _) _ _ _ _ _ hc
  | .sample k,hp,n,st,buf,caps,body,hc => by
    simp only [runW,hA.chal]
    split
    · congr 1
      funext a
      exact runW_congr hA _ (hp _) _ _ _ _ _ hc
    · rfl
  | .commit ht w k,hp,n,st,buf,caps,body,hc => by
    simp only [runW,capBytes_congr hA hp.1,capI_congr hA hp.1]
    split
    · rfl
    · refine runW_congr hA _ hp.2 _ _ _ _ _ fun ci hci => ?_
      rcases List.mem_append.mp hci with h | h
      · exact hc ci h
      · rw [List.mem_singleton] at h
        subst h
        exact hp.1
  | .query i ps k,hp,n,st,buf,caps,body,hc => by
    simp only [runW]
    cases hci:caps[i]? with
    | none => rfl
    | some ci =>
      have hk:K ci.ht ci.wd:=hc ci (List.mem_of_getElem? hci)
      simp only [openAll_congr hA hk]
      congr 1
      funext r
      rcases r with _ | ⟨rows,rest⟩
      · rfl
      · exact runW_congr hA _ (hp _) _ _ _ _ _ hc
theorem wordOf_congr (hA:AgreeOn S S' K) (L:Log) {ci:CapI} (hk:K ci.ht ci.wd) :
    S.wordOf L ci=S'.wordOf L ci:=by
  funext p
  simp only [wordOf,padRow_congr hA hk]
theorem trun_congr (hA:AgreeOn S S' K) (L:Log) :
    ∀ (p:VerifierProgram Bool),CommitsIn K p → ∀ (st:Digest) (buf:Bytes) (caps:List CapI)
      (body:Bytes) (h:List Ev),(∀ ci∈caps,K ci.ht ci.wd) →
      S.trun L p st buf caps body h=S'.trun L p st buf caps body h
  | .ret _,_,_,_,_,_,_,_ => rfl
  | .fail,_,_,_,_,_,_,_ => rfl
  | .grind _ _,_,_,_,_,_,_,_ => rfl
  | .read k,hp,st,buf,caps,body,h,hc => by
    simp only [trun,hA.rw,hA.decE]
    split
    · rfl
    · exact trun_congr hA L _ (hp _) _ _ _ _ _ hc
  | .sample k,hp,st,buf,caps,body,h,hc => by
    simp only [trun,hA.chal]
    split
    · congr 1
      funext e
      exact trun_congr hA L _ (hp _) _ _ _ _ _ hc
    · rfl
  | .commit ht w k,hp,st,buf,caps,body,h,hc => by
    simp only [trun,capBytes_congr hA hp.1,capI_congr hA hp.1]
    split
    · rfl
    · rw [wordOf_congr hA L (ci:=S'.capI ht w body) (by simpa [capI] using hp.1)]
      refine trun_congr hA L _ hp.2 _ _ _ _ _ fun ci hci => ?_
      rcases List.mem_append.mp hci with h | h
      · exact hc ci h
      · rw [List.mem_singleton] at h
        subst h
        simpa [capI] using hp.1
  | .query i ps k,hp,st,buf,caps,body,h,hc => by
    simp only [trun]
    cases hci:caps[i]? with
    | none => rfl
    | some ci =>
      have hk:K ci.ht ci.wd:=hc ci (List.mem_of_getElem? hci)
      simp only [openAll_congr hA hk]
      congr 1
      funext r
      rcases r with _ | ⟨rows,rest⟩
      · rfl
      · exact trun_congr hA L _ (hp _) _ _ _ _ _ hc
end Scheme
end Lvm.FS
end

-- Lvm6UnionBCases.lean
section
set_option autoImplicit false
namespace Lvm6.UB
open RecursionFast Lvm Lvm.FS LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open scoped NNReal ENNReal
variable {R:Digest→Wit→Prop}
def ifS (S:Scheme) (p:S.Stmt→Bool) (P₂:S.Stmt→VerifierProgram Bool) (ok₂:Digest→S.Stmt→Bool) :
    Scheme :=
  { S with P:=fun x => if p x then P₂ x else S.P x,ok:=fun c x => if p x then ok₂ c x else S.ok c x }
def altS (S:Scheme) (P₂:S.Stmt→VerifierProgram Bool) (ok₂:Digest→S.Stmt→Bool):Scheme :=
  { S with P:=P₂,ok:=ok₂ }
def certIf {P₁ P₂:VerifierProgram Bool}:(b:Bool)→Cert P₁→Cert P₂→Cert (if b then P₂ else P₁)
  | true,_,c₂ => c₂
  | false,c₁,_ => c₁
noncomputable def kcertIf {S:Scheme} {p:S.Stmt→Bool} {P₂:S.Stmt→VerifierProgram Bool}
    {ok₂:Digest→S.Stmt→Bool} (K₁:KCert S R) (K₂:KCert (altS S P₂ ok₂) R):KCert (ifS S p P₂ ok₂) R where
  cert x:=certIf (p x) (K₁.cert x) (K₂.cert x)
  ε:=max K₁.ε K₂.ε
  cert_ε x h hr hb hd:=by
    change (if p x then P₂ x else S.P x).Reachable h at hr
    change (certIf (p x) (K₁.cert x) (K₂.cert x)).D h at hd
    change (certIf (p x) (K₁.cert x) (K₂.cert x)).ε h≤((max K₁.ε K₂.ε:ℝ≥0):ℝ≥0∞)
    generalize p x=b at hr hd ⊢
    cases b
    · exact (K₁.cert_ε x h hr hb hd).trans (ENNReal.coe_le_coe.mpr (le_max_left _ _))
    · exact (K₂.cert_ε x h hr hb hd).trans (ENNReal.coe_le_coe.mpr (le_max_right _ _))
  ε_lt_one:=max_lt K₁.ε_lt_one K₂.ε_lt_one
  B x h:=if p x then K₂.B x h else K₁.B x h
  εB:=max K₁.εB K₂.εB
  εB_lt_one:=max_lt K₁.εB_lt_one K₂.εB_lt_one
  B_nil x:=by
    show ¬ (if p x then K₂.B x [] else K₁.B x [])
    cases p x
    · exact K₁.B_nil x
    · exact K₂.B_nil x
  B_read {x h k} y hr ha hB:=by
    change (if p x then P₂ x else S.P x).Reachable h at hr
    change (if p x then P₂ x else S.P x).after h=some (.read k) at ha
    change ¬ (if p x then K₂.B x h else K₁.B x h) at hB
    show ¬ (if p x then K₂.B x (h ++ [Ev.read y]) else K₁.B x (h ++ [Ev.read y]))
    generalize p x=b at hr ha hB ⊢
    cases b
    · exact K₁.B_read y hr ha hB
    · exact K₂.B_read y hr ha hB
  B_commit {x h ht w k} word hr ha hw hB:=by
    change (if p x then P₂ x else S.P x).Reachable h at hr
    change (if p x then P₂ x else S.P x).after h=some (.commit ht w k) at ha
    change ¬ (if p x then K₂.B x h else K₁.B x h) at hB
    show ¬ (if p x then K₂.B x (h ++ [Ev.commit ht w word]) else K₁.B x (h ++ [Ev.commit ht w word]))
    generalize p x=b at hr ha hB ⊢
    cases b
    · exact K₁.B_commit word hr ha hw hB
    · exact K₂.B_commit word hr ha hw hB
  B_group {x h q} hr hb ha hq hB:=by
    change (if p x then P₂ x else S.P x).Reachable h at hr
    change (if p x then P₂ x else S.P x).after h=some q at ha
    change ¬ (if p x then K₂.B x h else K₁.B x h) at hB
    show esc (fun h' => ¬ (if p x then K₂.B x h' else K₁.B x h')) h q≤((max K₁.εB K₂.εB:ℝ≥0):ℝ≥0∞)
    generalize p x=b at hr ha hB ⊢
    cases b
    · exact (K₁.B_group hr hb ha hq hB).trans (ENNReal.coe_le_coe.mpr (le_max_left _ _))
    · exact (K₂.B_group hr hb ha hq hB).trans (ENNReal.coe_le_coe.mpr (le_max_right _ _))
  ext c x h:=if p x then K₂.ext c x h else K₁.ext c x h
  extract {c x h} hok hr ha hB hB' hD:=by
    change (if p x then ok₂ c x else S.ok c x)=true at hok
    change (if p x then P₂ x else S.P x).Reachable h at hr
    change (if p x then P₂ x else S.P x).after h=some (.ret true) at ha
    change ¬ (if p x then K₂.B x h else K₁.B x h) at hB
    change ∀ h',h' <+: h→Boundary h' → ¬ (if p x then K₂.B x h' else K₁.B x h') at hB'
    change ∀ h',h' <+: h→Boundary h' → ¬ (certIf (p x) (K₁.cert x) (K₂.cert x)).D h' at hD
    show R c (if p x then K₂.ext c x h else K₁.ext c x h)
    generalize p x=b at hok hr ha hB hB' hD ⊢
    cases b
    · exact K₁.extract hok hr ha hB hB' hD
    · exact K₂.extract hok hr ha hB hB' hD
theorem kcertIf_ε {S:Scheme} {p:S.Stmt→Bool} {P₂:S.Stmt→VerifierProgram Bool}
    {ok₂:Digest→S.Stmt→Bool} (K₁:KCert S R) (K₂:KCert (altS S P₂ ok₂) R) :
    (kcertIf (p:=p) K₁ K₂).ε=max K₁.ε K₂.ε:=rfl
theorem kcertIf_εB {S:Scheme} {p:S.Stmt→Bool} {P₂:S.Stmt→VerifierProgram Bool}
    {ok₂:Digest→S.Stmt→Bool} (K₁:KCert S R) (K₂:KCert (altS S P₂ ok₂) R) :
    (kcertIf (p:=p) K₁ K₂).εB=max K₁.εB K₂.εB:=rfl
theorem kcertIf_ext {S:Scheme} {p:S.Stmt→Bool} {P₂:S.Stmt→VerifierProgram Bool}
    {ok₂:Digest→S.Stmt→Bool} (K₁:KCert S R) (K₂:KCert (altS S P₂ ok₂) R) (c:Digest) (x:S.Stmt)
    (h:List Ev):(kcertIf (p:=p) K₁ K₂).ext c x h=if p x then K₂.ext c x h else K₁.ext c x h:=rfl
theorem εFS_kcertIf_le {S:Scheme} {p:S.Stmt→Bool} {P₂:S.Stmt→VerifierProgram Bool}
    {ok₂:Digest→S.Stmt→Bool} (K₁:KCert S R) (K₂:KCert (altS S P₂ ok₂) R) {e eB:ℝ≥0}
    (h1:K₁.ε≤e) (h2:K₂.ε≤e) (h3:K₁.εB≤eB) (h4:K₂.εB≤eB) :
    Scheme.εFS (kcertIf (p:=p) K₁ K₂)≤e + eB + (badCount:ℝ≥0) / 2 ^ 256:=by
  unfold Scheme.εFS
  rw [kcertIf_ε,kcertIf_εB]
  gcongr
  · exact max_le h1 h2
  · exact max_le h3 h4
end Lvm6.UB
end

-- Lvm6UnionBCongr.lean
section
set_option autoImplicit false
namespace Lvm6.UB
open RecursionFast Lvm Lvm.FS LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open scoped NNReal ENNReal
variable {R:Digest→Wit→Prop}
def mk3 (S₀:Scheme) (p:S₀.Stmt→Bool) (P₂:S₀.Stmt→VerifierProgram Bool) (ok₂:Digest→S₀.Stmt→Bool)
    (c₃ o₃:ℕ→ℕ→ℕ) (r₃:S₀.Stmt→Option (ℕ→ℕ)):Scheme :=
  { ifS S₀ p P₂ ok₂ with capOf:=c₃,occ:=o₃,rwX:=r₃ }
def mkB (S₀:Scheme) (P₂:S₀.Stmt→VerifierProgram Bool) (ok₂:Digest→S₀.Stmt→Bool)
    (cB oB:ℕ→ℕ→ℕ) (rB:S₀.Stmt→Option (ℕ→ℕ)):Scheme :=
  { altS S₀ P₂ ok₂ with capOf:=cB,occ:=oB,rwX:=rB }
def kcertOfB {S₀:Scheme} {P₂:S₀.Stmt→VerifierProgram Bool} {ok₂:Digest→S₀.Stmt→Bool}
    {cB oB:ℕ→ℕ→ℕ} {rB:S₀.Stmt→Option (ℕ→ℕ)} (KB:KCert (mkB S₀ P₂ ok₂ cB oB rB) R) :
    KCert (altS S₀ P₂ ok₂) R :=
  ⟨KB.cert,KB.ε,KB.cert_ε,KB.ε_lt_one,KB.B,KB.εB,KB.εB_lt_one,KB.B_nil,KB.B_read,KB.B_commit,KB.B_group,
    KB.ext,KB.extract⟩
def kcertTo3 {S₀:Scheme} {p:S₀.Stmt→Bool} {P₂:S₀.Stmt→VerifierProgram Bool}
    {ok₂:Digest→S₀.Stmt→Bool} {c₃ o₃:ℕ→ℕ→ℕ} {r₃:S₀.Stmt→Option (ℕ→ℕ)}
    (K:KCert (ifS S₀ p P₂ ok₂) R):KCert (mk3 S₀ p P₂ ok₂ c₃ o₃ r₃) R :=
  ⟨K.cert,K.ε,K.cert_ε,K.ε_lt_one,K.B,K.εB,K.εB_lt_one,K.B_nil,K.B_read,K.B_commit,K.B_group,
    K.ext,K.extract⟩
noncomputable def kcert3 {S₀:Scheme} {p:S₀.Stmt→Bool} {P₂:S₀.Stmt→VerifierProgram Bool}
    {ok₂:Digest→S₀.Stmt→Bool} {c₃ o₃ cB oB:ℕ→ℕ→ℕ} {r₃ rB:S₀.Stmt→Option (ℕ→ℕ)}
    (K₀:KCert S₀ R) (KB:KCert (mkB S₀ P₂ ok₂ cB oB rB) R):KCert (mk3 S₀ p P₂ ok₂ c₃ o₃ r₃) R :=
  kcertTo3 (kcertIf (p:=p) K₀ (kcertOfB KB))
theorem kcert3_ext {S₀:Scheme} {p:S₀.Stmt→Bool} {P₂:S₀.Stmt→VerifierProgram Bool}
    {ok₂:Digest→S₀.Stmt→Bool} {c₃ o₃ cB oB:ℕ→ℕ→ℕ} {r₃ rB:S₀.Stmt→Option (ℕ→ℕ)}
    (K₀:KCert S₀ R) (KB:KCert (mkB S₀ P₂ ok₂ cB oB rB) R) (c:Digest) (x:S₀.Stmt) (h:List Ev) :
    (kcert3 (p:=p) (c₃:=c₃) (o₃:=o₃) (r₃:=r₃) K₀ KB).ext c x h =
      if p x then KB.ext c x h else K₀.ext c x h:=rfl
theorem εFS_kcert3_le {S₀:Scheme} {p:S₀.Stmt→Bool} {P₂:S₀.Stmt→VerifierProgram Bool}
    {ok₂:Digest→S₀.Stmt→Bool} {c₃ o₃ cB oB:ℕ→ℕ→ℕ} {r₃ rB:S₀.Stmt→Option (ℕ→ℕ)}
    (K₀:KCert S₀ R) (KB:KCert (mkB S₀ P₂ ok₂ cB oB rB) R) {e eB:ℝ≥0}
    (h1:K₀.ε≤e) (h2:KB.ε≤e) (h3:K₀.εB≤eB) (h4:KB.εB≤eB) :
    Scheme.εFS (kcert3 (p:=p) (c₃:=c₃) (o₃:=o₃) (r₃:=r₃) K₀ KB)≤e + eB + (badCount:ℝ≥0) / 2 ^ 256 :=
  εFS_kcertIf_le (p:=p) K₀ (kcertOfB KB) h1 h2 h3 h4
section Congr
variable {S₀:Scheme} {p:S₀.Stmt→Bool} {P₂:S₀.Stmt→VerifierProgram Bool} {ok₂:Digest→S₀.Stmt→Bool}
  {c₃ o₃ cB oB:ℕ→ℕ→ℕ} {r₃ rB:S₀.Stmt→Option (ℕ→ℕ)}
theorem V_some (S:Scheme) {π:Proof} {x:S.Stmt} {body:Bytes} (h:S.hdr π=some (x,body)) (c:Digest) :
    S.V c π=if S.preOk c x then
      OProg.query (toQ S.q0) fun a₀ => OProg.query (S.seedQ a₀ x) fun st => (S.atS x).runW 0 (S.P x) st [] [] body
      else OProg.ret false:=by
  unfold Scheme.V; rw [h]
theorem V_none (S:Scheme) {π:Proof} (h:S.hdr π=none) (c:Digest):S.V c π=OProg.ret false:=by
  unfold Scheme.V; rw [h]
theorem Ex_some (S:Scheme) {W':Type} (ext:Digest→S.Stmt→List Ev→W') {π:Proof} {x:S.Stmt}
    {body:Bytes} (h:S.hdr π=some (x,body)) (c:Digest) (L:Log):S.Ex ext c π L=if S.preOk c x then
      (L.find? fun e => e.1=toQ S.q0).bind fun e₀ =>
      (L.find? fun e => e.1=S.seedQ e₀.2 x).bind fun e₁ =>
      ((S.atS x).trun L (S.P x) e₁.2 [] [] body []).bind fun r => if r.1 then some (ext c x r.2) else none
      else none:=by
  unfold Scheme.Ex; rw [h]
theorem Ex_none (S:Scheme) {W':Type} (ext:Digest→S.Stmt→List Ev→W') {π:Proof}
    (h:S.hdr π=none) (c:Digest) (L:Log):S.Ex ext c π L=none:=by
  unfold Scheme.Ex; rw [h]
theorem V_mk3_off (c:Digest) (π:Proof)
    (hA : ∀ x body,S₀.hdr π=some (x,body)→p x=false ∧ ∃ K:ℕ→ℕ→Prop,CommitsIn K (S₀.P x) ∧
      Scheme.AgreeOn ((mk3 S₀ p P₂ ok₂ c₃ o₃ r₃).atS x) (S₀.atS x) K) :
    (mk3 S₀ p P₂ ok₂ c₃ o₃ r₃).V c π=S₀.V c π:=by
  rcases e:S₀.hdr π with _ | ⟨x,body⟩
  · exact (V_none (mk3 S₀ p P₂ ok₂ c₃ o₃ r₃) (π:=π) e c).trans (V_none S₀ e c).symm
  · obtain ⟨hpx,K,hK,hAg⟩:=hA x body e
    rw [V_some (mk3 S₀ p P₂ ok₂ c₃ o₃ r₃) (π:=π) (x:=x) e,V_some S₀ e]
    have hpre:(mk3 S₀ p P₂ ok₂ c₃ o₃ r₃).preOk c x=S₀.preOk c x:=by
      simp only [Scheme.preOk]
      show ((if p x=true then _ else _) && _)=_
      rw [hpx]; try rfl
    have hP:(mk3 S₀ p P₂ ok₂ c₃ o₃ r₃).P x=S₀.P x:=by
      show (if p x=true then _ else _)=_
      rw [hpx]; try rfl
    rw [hpre,hP]
    split
    · refine congrArg (OProg.query _) (funext fun a₀ => congrArg (OProg.query _) (funext fun st => ?_))
      exact Scheme.runW_congr hAg _ hK 0 st [] [] body (by simp)
    · rfl
theorem Ex_mk3_off {W':Type} (ext:Digest→S₀.Stmt→List Ev→W') (c:Digest) (π:Proof) (L:Log)
    (hA : ∀ x body,S₀.hdr π=some (x,body)→p x=false ∧ ∃ K:ℕ→ℕ→Prop,CommitsIn K (S₀.P x) ∧
      Scheme.AgreeOn ((mk3 S₀ p P₂ ok₂ c₃ o₃ r₃).atS x) (S₀.atS x) K) :
    (mk3 S₀ p P₂ ok₂ c₃ o₃ r₃).Ex ext c π L=S₀.Ex ext c π L:=by
  rcases e:S₀.hdr π with _ | ⟨x,body⟩
  · exact (Ex_none (mk3 S₀ p P₂ ok₂ c₃ o₃ r₃) ext (π:=π) e c L).trans (Ex_none S₀ ext e c L).symm
  · obtain ⟨hpx,K,hK,hAg⟩:=hA x body e
    rw [Ex_some (mk3 S₀ p P₂ ok₂ c₃ o₃ r₃) ext (π:=π) (x:=x) e,Ex_some S₀ ext e]
    have hpre:(mk3 S₀ p P₂ ok₂ c₃ o₃ r₃).preOk c x=S₀.preOk c x:=by
      simp only [Scheme.preOk]
      show ((if p x=true then _ else _) && _)=_
      rw [hpx]; try rfl
    have hP:(mk3 S₀ p P₂ ok₂ c₃ o₃ r₃).P x=S₀.P x:=by
      show (if p x=true then _ else _)=_
      rw [hpx]; try rfl
    rw [hpre,hP]
    split
    · congr 1; funext e₀; congr 1; funext e₁
      rw [Scheme.trun_congr hAg L _ hK e₁.2 [] [] body [] (by simp)]
      try rfl
    · rfl
theorem V_mk3_on (c:Digest) (π:Proof)
    (hA : ∀ x body,S₀.hdr π=some (x,body)→p x=true ∧ ∃ K:ℕ→ℕ→Prop,CommitsIn K (P₂ x) ∧
      Scheme.AgreeOn ((mk3 S₀ p P₂ ok₂ c₃ o₃ r₃).atS x) ((mkB S₀ P₂ ok₂ cB oB rB).atS x) K) :
    (mk3 S₀ p P₂ ok₂ c₃ o₃ r₃).V c π=(mkB S₀ P₂ ok₂ cB oB rB).V c π:=by
  rcases e:S₀.hdr π with _ | ⟨x,body⟩
  · exact (V_none (mk3 S₀ p P₂ ok₂ c₃ o₃ r₃) (π:=π) e c).trans
      (V_none (mkB S₀ P₂ ok₂ cB oB rB) (π:=π) e c).symm
  · obtain ⟨hpx,K,hK,hAg⟩:=hA x body e
    rw [V_some (mk3 S₀ p P₂ ok₂ c₃ o₃ r₃) (π:=π) (x:=x) e,V_some (mkB S₀ P₂ ok₂ cB oB rB) (π:=π) (x:=x) e]
    have hpre:(mk3 S₀ p P₂ ok₂ c₃ o₃ r₃).preOk c x=(mkB S₀ P₂ ok₂ cB oB rB).preOk c x:=by
      simp only [Scheme.preOk]
      show ((if p x=true then _ else _) && _)=_
      rw [hpx]; try rfl
    have hP:(mk3 S₀ p P₂ ok₂ c₃ o₃ r₃).P x=P₂ x:=by
      show (if p x=true then _ else _)=_
      rw [hpx]; try rfl
    rw [hpre,hP]
    split
    · refine congrArg (OProg.query _) (funext fun a₀ => congrArg (OProg.query _) (funext fun st => ?_))
      exact Scheme.runW_congr hAg _ hK 0 st [] [] body (by simp)
    · rfl
theorem Ex_mk3_on {W':Type} (ext:Digest→S₀.Stmt→List Ev→W') (c:Digest) (π:Proof) (L:Log)
    (hA : ∀ x body,S₀.hdr π=some (x,body)→p x=true ∧ ∃ K:ℕ→ℕ→Prop,CommitsIn K (P₂ x) ∧
      Scheme.AgreeOn ((mk3 S₀ p P₂ ok₂ c₃ o₃ r₃).atS x) ((mkB S₀ P₂ ok₂ cB oB rB).atS x) K) :
    (mk3 S₀ p P₂ ok₂ c₃ o₃ r₃).Ex ext c π L=(mkB S₀ P₂ ok₂ cB oB rB).Ex ext c π L:=by
  rcases e:S₀.hdr π with _ | ⟨x,body⟩
  · exact (Ex_none (mk3 S₀ p P₂ ok₂ c₃ o₃ r₃) ext (π:=π) e c L).trans
      (Ex_none (mkB S₀ P₂ ok₂ cB oB rB) ext (π:=π) e c L).symm
  · obtain ⟨hpx,K,hK,hAg⟩:=hA x body e
    rw [Ex_some (mk3 S₀ p P₂ ok₂ c₃ o₃ r₃) ext (π:=π) (x:=x) e,
      Ex_some (mkB S₀ P₂ ok₂ cB oB rB) ext (π:=π) (x:=x) e]
    have hpre:(mk3 S₀ p P₂ ok₂ c₃ o₃ r₃).preOk c x=(mkB S₀ P₂ ok₂ cB oB rB).preOk c x:=by
      simp only [Scheme.preOk]
      show ((if p x=true then _ else _) && _)=_
      rw [hpx]; try rfl
    have hP:(mk3 S₀ p P₂ ok₂ c₃ o₃ r₃).P x=P₂ x:=by
      show (if p x=true then _ else _)=_
      rw [hpx]; try rfl
    rw [hpre,hP]
    split
    · congr 1; funext e₀; congr 1; funext e₁
      rw [Scheme.trun_congr hAg L _ hK e₁.2 [] [] body [] (by simp)]
      try rfl
    · rfl
end Congr
end Lvm6.UB
end
