-- Connect the exact H19 schedule and invariant to the R15 machine. Based on #140.
import R16Child
import R15Dispatch
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000
namespace Lvm6.H19
open RecursionFast Lvm Lvm.X Lvm.FS Lvm.T LeanVM.Parameters
open LeanVM.Protocol.Compile (Ev VerifierProgram)
open Lvm6.Node.R14 (P17T24 shV24)
open Lvm6.Ty Lvm6.X Lvm6.X.Wide Lvm6.X.ScheduleChain V.T24N
open scoped ENNReal NNReal

theorem qlen_program (i : Hdr → TyInst6) (vk : Digest) (x : List UInt8) :
    QLen tPH (family i vk x) := by
  have hn : noOpnB (opsOf P17T24.levs P17T24.commitPart) = true ∧
      noOpnB (opsOf P17T24.levs (V.T24.treePartT24 P17T24)) = true ∧
      noOpnB (opsOf P17T24.levs P17T24.spongePart) = true ∧
      noOpnB (opsOf P17T24.levs (P17T24.subT.typed ++ P17T24.subT.bus)) = true ∧
      noOpnB (opsOf P17T24.levs P17T24.ringPart) = true := by decide +kernel
  have ht : R9T24.treeItems24 (P17T24.logN + 1) = V.T24.treePartT24 P17T24 := by decide +kernel
  obtain ⟨n1,n2,n3,n4,n5⟩ := hn
  unfold family prog6 rest6 batchJ
  exact QLen.bind' (qlen_of_follows (commit6_follows _) (noOpn_of _ n1)) fun _ ↦
    QLen.bind' (qlen_of_follows (V.T24.treeProgS24_follows _ _ ht) (noOpn_of _ n2)) fun _ ↦
    QLen.bind' (qlen_of_follows (sp_follows P17T24) (noOpn_of _ n3)) fun _ ↦
    QLen.bind' (qlen_of_follows (ty_follows P17T24 rfl (i (hdrView P17T24 x))) (noOpn_of _ n4)) fun _ ↦
    QLen.bind' (QLen.bind' (qlen_of_follows (follows_require _) (noOpn_of [] rfl)) fun _ ↦
      qlen_of_follows (ringPhase24_follows _ _ _) (noOpn_of _ n5)) fun cl ↦ by
        change QLen tPH (Whir.H19.whirAt24 P17T24 cl)
        rw [Whir.H19.opening24_actual]
        exact Whir.H19.qlen_whirP _

def NodeSound (VS : SProg) (i : Hdr → TyInst6) : Prop :=
  ∀ (vk c : Digest) (x : Hdr) (q : Stack), HdrWF P17T24 x →
    stmtOk c x = true → x.vk = vk →
    Good6 (fun x p => SP.SGood24 p ∧ TGoodAt 14 (i x) p) x q →
      Rel (accV VS vk) c (witOf6 x q (Cert.signedChild24 q) (Cert.leafSig24 q))

variable {VS : SProg} {i : Hdr → TyInst6}

theorem extracted (hn : NodeSound VS i) {vk c : Digest} {x : List UInt8} {h : List Ev}
    (hok : (scheme i vk).ok c x = true) (hg : post i x h) :
    Rel (accV VS vk) c (extract24 x h) := by
  obtain ⟨⟨hp,q,hq,ht,hs,hty⟩,-⟩ := hg
  have hh := hdrView_of_ok P17T24 vk c x hok
  unfold extract24
  rw [Cert.pick6_eq hp hq]
  exact hn vk c _ _ hh.1 hh.2.1 hh.2.2 ⟨(tree_iff q _).mpr ht,hs,hty⟩

noncomputable def key (hn : NodeSound VS i) (vk : Digest) :
    KCert (scheme i vk) (Rel (accV VS vk)) :=
  kcertOfInv (S := scheme i vk) (εI := εI6) (εL := 0) (Ext := post i) (integrated i vk)
    zero_le_εI6 (fun x _ hr => reach_grindBits (prog6_noGrind24 i vk x) hr)
    (fun _ _ => False) (fun _ => not_false) (fun _ _ _ _ => not_false) (fun _ _ _ _ _ => not_false)
    (fun _ _ _ _ _ => by rw [Cert.esc_of_forall (fun _ => not_false)]; exact zero_le)
    ((add_zero εI6).trans_lt εI6_lt_one) (fun _ => extract24)
    (fun hok _ _ hg _ _ => extracted hn hok hg)

theorem errors (hn : NodeSound VS i) (vk : Digest) :
    (key hn vk).ε = 0 ∧ (key hn vk).εB = εI6 := ⟨rfl,add_zero _⟩

theorem history (hn : NodeSound VS i)
    {vk c : Digest} {π : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hA : Avail (key hn vk) c π L)
    (hE : (scheme i vk).Ex (fun _ x h => (x,h)) c π L = some (x,h)) : post i x h := by
  obtain ⟨x',h',-,hr,ha,hB,-,-,hEx⟩ :=
    Scheme.final_good (key hn vk) L c π hA.2.2.1 hA.2.2.2
  rw [hEx] at hE
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hE)
  have hD : (integrated i vk x').D [] h' := by
    by_contra hD
    exact hB (Or.inl hD)
  exact (integrated i vk x').post (VerifierProgram.reach_nil_iff.2 hr) ha hD rfl

open Linked
theorem installed (hn : NodeSound VS i) (vk : Digest) (other : Outside) :
    ExtEq6 (joined (family i) other) (key hn vk) :=
  joined_child (family i) other vk (key hn vk) (prog6_sched24 i vk) (qlen_program i vk) rfl
    (fun ha he => let h := history hn ha he; ⟨h.1.1,h.2⟩)

theorem installedD (hn : NodeSound VS i) (vk : Digest) (other : Outside) :
    ExtEqD (joined (family i) other) (key hn vk) :=
  (installed hn vk other).toD

#print axioms qlen_program
#print axioms extracted
#print axioms key
#print axioms errors
#print axioms history
#print axioms installed
#print axioms installedD
end Lvm6.H19
