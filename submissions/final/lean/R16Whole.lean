-- H19 specialization of Mickey Johnnysson / CryptoOps #140. Original upstream credits in the package.
import R16Lift
import Lvm6TyFollows
import Lvm6TyNoCommit
import Lvm6CertExt
import Lvm6WhirCommit
set_option autoImplicit false
set_option maxRecDepth 4000

namespace Lvm6.V.T24N

open RecursionFast Lvm LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.Verifier
open Lvm6.Ty Lvm6.V.T24

theorem typedPhase24_follows (sh : Shape) (hsub : sh.subT = subT17)
    (Ti : TInst6) (pw : ℕ → FK) (acc : List E2 × E2) :
    Follows (typedPhase24 sh Ti pw acc) (opsOf sh.levs (sh.subT.typed ++ sh.subT.bus)) := by
  unfold typedPhase24
  split
  · rw [hsub, ← List.append_nil (opsOf sh.levs (subT17.typed ++ subT17.bus))]
    exact Follows.bind' (typedProgE_follows Ti L6 pw acc sh.levs) fun _ ↦ rfl
  · trivial

theorem spongePhase24_follows (sh : Shape) :
    Follows (spongePhase24 sh) (opsOf sh.levs sh.spongePart) := by
  unfold spongePhase24
  split_ifs with hs
  · rw [hs.2, SP.spongePart_P18, opsOf_append, ← List.append_nil (opsOf sh.levs (QK.linkItems 13))]
    exact Follows.bind' (QK.spCaller6_follows sh.levs 13 (by norm_num)) fun _ ↦
      Follows.bind' (QK.ksLink_follows sh.levs 13 10 (SP.contRowsP Node.R14.placement24)) fun _ ↦ rfl
  · trivial

theorem sp_nc (sh : Shape) : Stmt.noCommit (H19.sp sh) := by
  have h : (spongePhase24 sh).NoCommit := by
    unfold spongePhase24 SP.spongeBodyP
    split
    · refine K.nc_bind' (K.nc_spCaller6 13) fun _ ↦ K.nc_bind' ?_ fun _ ↦ K.nc_ret _
      unfold Lvm.E2V.ksLinkProgE2
      exact K.nc_bind' (K.nc_e2Samples _ _) fun _ ↦ K.nc_bind' (K.nc_sumcheckE2 _ _ _ _) fun _ ↦
        K.nc_bind' (K.nc_e2Reads _) fun _ ↦ K.nc_bind' (K.nc_require _) fun _ ↦ K.nc_ret _
    · trivial
  exact fun _ _ hr ↦ (K.nc_bind' h (fun a => K.nc_ret (H19.mapped a))).reach_commits hr

theorem ty_nc (sh : Shape) (Ti : TInst6) (pw : ℕ → FK) (acc : List E2 × E2) :
    Stmt.noCommit (typedPhase24 sh Ti pw acc >>= fun cs => pure (cs.map H19.cut)) := by
  have h : (typedPhase24 sh Ti pw acc).NoCommit := by
    unfold typedPhase24
    split
    · exact K.nc_bind' (nc_typedProgE Ti L6 pw acc) fun _ ↦ K.nc_ret _
    · trivial
  exact fun _ _ hr ↦ (K.nc_bind' h (fun a => K.nc_ret (a.map H19.cut))).reach_commits hr

theorem ringPhase24_noCommit (sh : Shape) (sl : List SliceClaim) (st : List StackClaim6) :
    Stmt.noCommit (ringPhase24 sh sl st) :=
  QK.nc_of_follows (ringPhase24_follows sh sl st) fun ht w hm ↦ by
    rw [ringOps] at hm
    simp at hm

end Lvm6.V.T24N

namespace Lvm6.H19
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.T
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ty V.T24 V.T24N

noncomputable def child (i : Hdr → TyInst6) : Phases where
  commit := commit6
  tree := treeProgS24
  sponge sh _ := sp sh
  typed sh x := ty sh (i x)
  ring := ringPhase24
  whir := Whir.H19.whirAt24

theorem ma_mapped (sh : Shape) :
    RetAll (fun o : TreeOut => ∀ c ∈ o.claims, c.Multiaffine sh.M) (sp sh) := by
  by_cases h : sh.M = 24
  · refine RetAll.bind (RetAll.mono (fun o ho => ?_) (spongePhase24_ma sh))
    show ∀ c ∈ o.claims.map cut, c.Multiaffine sh.M
    rw [h] at ho ⊢
    exact List.forall_mem_map.mpr fun c hc => cut_ma c (ho c hc)
  · have hh : ¬SP.SpShapeOK sh := fun hx => h hx.1
    simp only [sp, spongePhase24,ite_eq_right hh]
    trivial

theorem ma_ty (sh : Shape) (i : TyInst6) :
    RetAll (fun cs : List StackClaim6 => ∀ c ∈ cs, c.Multiaffine sh.M) (ty sh i) := by
  by_cases h : sh.M = 24
  · refine RetAll.bind (RetAll.mono (fun cs ho => ?_) (typedPhase24_ma sh i.Ti i.pw i.acc))
    show ∀ c ∈ cs.map cut, c.Multiaffine sh.M
    rw [h] at ho ⊢
    exact List.forall_mem_map.mpr fun c hc => cut_ma c (ho c hc)
  · have hh : sh.M ≠ L6.nuMain := h
    simp only [ty,typedPhase24,ite_eq_right hh]
    trivial

def spGood (_ : Hdr) (q : Stack) := SP.SGood24 (logical q)
def tyGood (i : Hdr → TyInst6) (x : Hdr) (q : Stack) := TGoodAt 14 (i x) (logical q)

theorem phaseSpecs (i : Hdr → TyInst6) :
    PhaseSpecs (child i) Whir.H19.iface24 spGood (tyGood i) :=
  ⟨Whir.H19.commitSpec24, treeSpecS24, SP.mappedSpec, fun sh x => tySpec sh (i x),
    ringSpec24, Whir.H19.openSpec24, Whir.H19.iface24_list, treeProgS24_noCommit,
    fun sh _ => sp_nc sh, fun sh x => ty_nc sh _ _ _, ringPhase24_noCommit,
    (maok24 (fun x => ((i x).Ti,(i x).pw,(i x).acc))).commit,
    treeProgS24_ma, fun sh _ => ma_mapped sh, fun sh x => ma_ty sh (i x)⟩

abbrev post (i : Hdr → TyInst6) (x : List UInt8) (h : List Ev) :=
  ExtAll Whir.H19.iface24 spGood (tyGood i) P17T24 x h ∧ RG Whir.H19.iface24 Whir.H19.GWDc P17T24 h

open scoped ENNReal NNReal
noncomputable def integrated (i : Hdr → TyInst6) (vk : Digest) (x : List UInt8) :
    Spec (prog6 (child i) P17T24 vk x) (fun h => h = [])
      (fun b h => b = true → post i x h) (εI6 : ℝ≥0∞) 0 0 :=
  SI6G (phaseSpecs i) Whir.H19.openingGood24_spec P17T24 vk x

theorem sp_follows (sh : Shape) :
    Follows (sp sh) (opsOf sh.levs sh.spongePart) := by
  rw [← List.append_nil (opsOf sh.levs sh.spongePart)]
  exact Follows.bind' (spongePhase24_follows sh) fun _ => rfl

theorem ty_follows (sh : Shape) (hh : sh.subT = subT17) (i : TyInst6) :
    Follows (ty sh i) (opsOf sh.levs (sh.subT.typed ++ sh.subT.bus)) := by
  rw [← List.append_nil (opsOf sh.levs (sh.subT.typed ++ sh.subT.bus))]
  exact Follows.bind' (typedPhase24_follows sh hh i.Ti i.pw i.acc) fun _ => rfl

theorem prog6_sched24 (i : Hdr → TyInst6) (vk : Digest) (x : List UInt8) :
    Follows (prog6 (child i) P17T24 vk x) (opsOf P17T24.levs (sched6T24 P17T24)) := by
  have htree : R9T24.treeItems24 (P17T24.logN + 1) = treePartT24 P17T24 := by decide +kernel
  have hr sl st := Follows.bind' (o₁ := []) (o₂ := opsOf P17T24.levs P17T24.ringPart)
    (follows_require (sl.length + st.length ≤ P17T24.J₀)) fun _ ↦ ringPhase24_follows P17T24 sl st
  simp only [sched6T24, Node.R14.sched6T24, opsOf_append, List.append_assoc]
  rw [← List.append_assoc (opsOf P17T24.levs P17T24.subT.typed) (opsOf P17T24.levs P17T24.subT.bus),
    ← opsOf_append P17T24.levs P17T24.subT.typed P17T24.subT.bus]
  exact Follows.bind' (commit6_follows P17T24) fun c0 ↦
    Follows.bind' (treeProgS24_follows P17T24 _ htree) fun t ↦
    Follows.bind' (sp_follows P17T24) fun s ↦
    Follows.bind' (ty_follows P17T24 rfl (i _)) fun ty ↦
    Follows.bind' (hr [t.slices, s.slices] (stackedOf c0 t s ty)) fun cl ↦ by
      change Follows (Whir.H19.whirAt24 P17T24 cl) _
      rw [Whir.H19.opening24_actual]
      exact Whir.H19.whirP_follows cl

theorem prog6_noGrind24 (i : Hdr → TyInst6) (vk : Digest) (x : List UInt8) :
    (prog6 (child i) P17T24 vk x).NoGrind :=
  (prog6_sched24 i vk x).noGrind


#print axioms phaseSpecs
#print axioms integrated
#print axioms prog6_sched24
end Lvm6.H19
