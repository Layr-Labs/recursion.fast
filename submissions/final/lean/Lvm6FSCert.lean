import Lvm6Stmt
import LvmCertSFrame
import Lvm6FSGroup
import LvmInvCert

-- Lvm6FSScheme.lean
section
set_option autoImplicit false
namespace Lvm6
open RecursionFast LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word
variable {prog:Shape→Digest→List UInt8→VerifierProgram Bool} {sh:Shape} {vk:Digest}
theorem seedQ6 {c:Digest} {x:List UInt8} (_h:(schemeOf prog sh vk).ok c x=true) (a₀:Digest) :
    (schemeOf prog sh vk).seedQ a₀ x=Lvm.FS.toQ (a₀.toList ++ x):=by
  simp [Lvm.FS.Scheme.seedQ,schemeOf,V.schemeP,V.scheme6V,V.enc6]
theorem seed_length (a₀:Digest) {x:List UInt8} (hx:x.length=hdrLen sh) :
    (a₀.toList ++ x).length=168 + 16 * sh.phiVars:=by
  simp only [List.length_append,Vector.length_toList,hx,hdrLen]
  omega
theorem leaf_P17 :
    [(20,32),(18,32),(17,32)].map (fun p:ℕ × ℕ ↦
        (V.capOfL P17.levs p.1 p.2,8 * min (V.occL P17.levs p.1 p.2) p.2,
          p.1 - V.capOfL P17.levs p.1 p.2)) =
      [(5,216,15),(4,256,14),(3,256,14)]:=by decide +kernel
def NGSt (f:V.St):Prop :=
  ∀ ps acc (k:V.Kt),(∀ ps' acc',(k ps' acc').NoGrind)→(f ps acc k).NoGrind
theorem ngSt_seq {f g:V.St} (hf:NGSt f) (hg:NGSt g):NGSt (V.PS.seq f g) :=
  fun ps acc k hk ↦ hf ps acc _ fun ps' acc' ↦ hg ps' acc' k hk
theorem ngSt_skip:NGSt V.PS.skip:=fun ps acc _ hk ↦ hk ps acc
theorem ngSt_rd (w:ℕ):NGSt (V.PS.rd w):=fun ps _ _ hk ↦ fun _ ↦ hk ps _
theorem ngSt_draw (chk:ℕ→Bool) (upd:List ℕ→ℕ→List ℕ):NGSt (V.PS.draw chk upd) :=
  by
    intro ps acc k hk c
    show LeanVM.Protocol.Compile.VerifierProgram.NoGrind
      (if chk (LeanVM.Protocol.Verifier.eToNat c) then
        k (upd ps (LeanVM.Protocol.Verifier.eToNat c)) (.c c :: acc) else .fail)
    split
    · exact hk _ _
    · trivial
theorem ngSt_cap (ht w:ℕ):NGSt (V.PS.cap ht w):=fun ps acc _ hk ↦ hk ps _
theorem ngSt_reset:NGSt V.PS.reset:=fun _ acc _ hk ↦ hk [] acc
theorem ngSt_opn (i:ℕ):NGSt (V.PS.opn i):=fun ps _ _ hk ↦ fun _ ↦ hk ps _
theorem ngSt_rep {f:V.St} (hf:NGSt f) : ∀ m,NGSt (V.PS.rep f m)
  | 0 => ngSt_skip
  | m + 1 => ngSt_seq hf (ngSt_rep hf m)
theorem ngSt_posRest (ht:ℕ) : ∀ cs,NGSt (V.PS.posRest ht cs)
  | [] => ngSt_skip
  | _ :: cs => ngSt_seq (ngSt_draw _ _) (ngSt_posRest ht cs)
theorem ngSt_item (L:List V.Lev) (it:V.Item):NGSt (V.PS.item L it):=by
  cases it with
  | E k => exact ngSt_rep (ngSt_rd _) _
  | K k => exact ngSt_rep (ngSt_rd _) _
  | cap i => exact ngSt_cap _ _
  | G g => exact ngSt_seq (ngSt_rd _) (ngSt_draw _ _)
  | D k => exact ngSt_rep (ngSt_draw _ _) _
  | B => exact ngSt_draw _ _
  | pos i g => exact ngSt_seq ngSt_reset (ngSt_seq (ngSt_rd _) (ngSt_seq (ngSt_draw _ _)
      (ngSt_posRest _ _)))
  | «open» i => exact ngSt_opn _
theorem ngSt_walk (L:List V.Lev) : ∀ items,NGSt (V.PS.walk L items)
  | [] => ngSt_skip
  | it :: r => ngSt_seq (ngSt_item L it) (ngSt_walk L r)
theorem walk_noGrind (dec:List UInt8→List V.Val→Bool) (x:List UInt8) :
    ((V.scheme6V (toV sh) vk dec).P x).NoGrind :=
  ngSt_walk _ _ [] [] _ fun _ _ ↦ trivial
end Lvm6
end

-- Lvm6FSCert.lean
section
set_option autoImplicit false
namespace Lvm6
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.T
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open scoped NNReal ENNReal
section NoGrind
variable {α:Type}
theorem reach_noGrind {p:VerifierProgram α} (hp:p.NoGrind) {h:List Ev}
    (hr:p.Reachable h) : ∀ e∈h,∀ b,e≠Ev.grind b:=by
  induction hr with
  | nil => simp
  | read x _ _ ih | sample x _ _ ih =>
    intro e he b; rcases List.mem_append.1 he with he | he
    · exact ih e he b
    · simp at he; subst he; simp
  | query _ _ _ ih =>
    intro e he b; rcases List.mem_append.1 he with he | he
    · exact ih e he b
    · simp at he; subst he; simp
  | commit word _ _ _ ih =>
    intro e he b; rcases List.mem_append.1 he with he | he
    · exact ih e he b
    · simp at he; subst he; simp
  | grind _ ha _ => exact ((VerifierProgram.NoGrind.after hp ha):False).elim
theorem reach_grindBits {p:VerifierProgram α} (hp:p.NoGrind) {h:List Ev}
    (hr:p.Reachable h):grindBits h=0:=by
  have hn:=reach_noGrind hp hr
  unfold grindBits
  split
  · rename_i b hb
    exact absurd rfl (hn _ (List.mem_of_getLast? hb) b)
  · rfl
end NoGrind
noncomputable abbrev εI6:ℝ≥0:=25 * (2:ℝ≥0)⁻¹ ^ 133
noncomputable abbrev εL6:ℝ≥0:=0
structure Ext6 (S:Scheme) (R:Digest→Wit→Prop) (Ext:S.Stmt→List Ev→Prop) where
  BL:S.Stmt→List Ev→Prop
  BL_nil : ∀ x,¬ BL x []
  BL_read : ∀ {x h k} (y:E),(S.P x).Reachable h→(S.P x).after h=some (.read k) →
    ¬ BL x h → ¬ BL x (h ++ [Ev.read y])
  BL_commit : ∀ {x h ht w k} (word:LeanVM.Protocol.Compile.Word),(S.P x).Reachable h →
    (S.P x).after h=some (.commit ht w k)→WellShaped w word → ¬ BL x h →
    ¬ BL x (h ++ [Ev.commit ht w word])
  BL_group : ∀ {x h p},(S.P x).Reachable h→Boundary h→(S.P x).after h=some p →
    ((∃ k,p = .sample k)∨(∃ i ps k,p = .query i ps k)) → ¬ BL x h →
    esc (fun h' => ¬ BL x h') h p≤(εL6:ℝ≥0∞)
  ext:Digest→S.Stmt→List Ev→Wit
  extract : ∀ {c x h},S.ok c x=true→(S.P x).Reachable h →
    (S.P x).after h=some (.ret true)→Ext x h → ¬ BL x h →
    (∀ h',h' <+: h→Boundary h' → ¬ BL x h')→R c (ext c x h)
theorem εI6_add_εL6_lt_one:εI6 + εL6 < 1:=by
  rw [← NNReal.coe_lt_coe]; push_cast; norm_num
variable {R:Digest→Wit→Prop} {Ext:List UInt8→List Ev→Prop} {L:ℝ≥0∞}
set_option maxRecDepth 4000 in
noncomputable def kcert6 (prog:Shape→Digest→List UInt8→VerifierProgram Bool) (sh:Shape)
    (vk:Digest)
    (SI : ∀ x,Spec ((schemeOf prog sh vk).P x) (fun h ↦ h=[]) (fun b h ↦ b=true→Ext x h)
      (εI6:ℝ≥0∞) L 0)
    (hL:L≤εI6) (hng : ∀ x,(prog sh vk x).NoGrind) (X:Ext6 (schemeOf prog sh vk) R Ext) :
    KCert (schemeOf prog sh vk) R :=
  kcertOfInv (S:=schemeOf prog sh vk) (εI:=εI6) (εL:=εL6) SI hL
    (fun x _ hr ↦ reach_grindBits (hng x) hr) X.BL X.BL_nil X.BL_read X.BL_commit
    X.BL_group εI6_add_εL6_lt_one X.ext X.extract
section
variable {prog:Shape→Digest→List UInt8→VerifierProgram Bool} {sh:Shape} {vk:Digest}
  {SI : ∀ x,Spec ((schemeOf prog sh vk).P x) (fun h ↦ h=[]) (fun b h ↦ b=true→Ext x h)
    (εI6:ℝ≥0∞) L 0}
  {hL:L≤εI6} {hng : ∀ x,(prog sh vk x).NoGrind} {X:Ext6 (schemeOf prog sh vk) R Ext}
set_option maxRecDepth 4000 in
theorem εFS_kcert6:Scheme.εFS (kcert6 prog sh vk SI hL hng X)≤(2:ℝ≥0)⁻¹ ^ 128 :=
  Scheme.εFS_le_of _ (by
    show (0:ℝ≥0) + (εI6 + εL6) + 7 * (2:ℝ≥0)⁻¹ ^ 133≤(2:ℝ≥0)⁻¹ ^ 128
    exact Params17.ledger_total)
theorem ks6 (F:Scheme.Fmt (kcert6 prog sh vk SI hL hng X))
    (hq : ∀ H c π,(((schemeOf prog sh vk).V c π).queries H).length≤Params17.qV) :
    KS R (schemeOf prog sh vk).V ((schemeOf prog sh vk).Ex (kcert6 prog sh vk SI hL hng X).ext)
      ((2:ℝ≥0)⁻¹ ^ 128) Params17.qV :=
  ((Scheme.kstate_of_kcert _ F).mono (max_le εFS_kcert6 F.εCap_le)).ks hq
end
theorem sound6 {VS:Shape→SProg} {sh:Shape}
    {prog:Shape→Digest→List UInt8→VerifierProgram Bool}
    {EX:Digest→RecursionFast.Proof→Log→Option Wit}
    {Ext:Digest→List UInt8→List Ev→Prop}
    (SI : ∀ vk x,Spec ((schemeOf prog sh vk).P x) (fun h ↦ h=[])
      (fun b h ↦ b=true→Ext vk x h) (εI6:ℝ≥0∞) L 0)
    (hL:L≤εI6) (hng : ∀ vk x,(prog sh vk x).NoGrind)
    (X : ∀ vk,Ext6 (schemeOf prog sh vk) (Rel (accV (VS sh) vk)) (Ext vk))
    (hE : ∀ vk,ExtEq6 EX (kcert6 prog sh vk (SI vk) hL (hng vk) (X vk))) :
    ∀ vk,∃ K:KCert (schemeOf prog sh vk) (Rel (accV (VS sh) vk)),
      Scheme.εFS K≤(2:ℝ≥0)⁻¹ ^ 128∧ExtEq6 EX K :=
  fun vk ↦ ⟨_,εFS_kcert6,hE vk⟩
theorem qS_eq_params:qSOf P17=Params17.qS:=qS_eq_params17
end Lvm6
end
