import Child76Guard
import Child76Header
namespace Trial.Entry.Child76
open RecursionFast LeanVM.Parameters Lvm Lvm.Loop Lvm.Loop.Build Lvm.QSig Lvm.KSponge Lvm.QLink
open Lvm.Typed Lvm.Bits Lvm.BitsTab Lvm6 Lvm6.Q Lvm6.Node Lvm6.Node.Dep Lvm6.Inner4Ary
open Lvm6.QK Lvm6.QC Lvm6.QD Lvm6.Leaf.Dep
open Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Node Lvm6.Inner4Ary.Link4
open Packed674.Unified Packed674.Unified.Terminal
open Trial.Entry.DynamicMatrix.Child
open Trial.Replay (plan)
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 30000
attribute [local irreducible] reduce publicLinks Trial.header finish
variable {M : Mem}
private theorem parts {α β γ : Type} {c : Ctx} {p : Ptr}
    (r : BM (α × β)) (ln : BM Unit) (sg : BM γ) (op : α → β → BM Unit)
    (u : BM (α × β × γ)) (hu : u = (do
      let (t,o) ← r
      ln
      let so ← sg
      pure (t,o,so)))
    (h : Ok c M (do let (t,o,_) ← u; op t o) p) :
    Ok c M r p ∧ (∃ d, Ok c M ln d) ∧ (∃ a, Ok c M sg a ∧ (u p).1.2.2 = (sg a).1) ∧
    ∃ b, Ok c M (op (r p).1.1 (r p).1.2) b := by
  subst u
  obtain ⟨hb,ho,_⟩ := Lvm.QSig.ok_bind' h
  obtain ⟨hr,hd,e₀⟩ := Lvm.QSig.ok_bind' hb
  generalize (r p).1 = z at hd e₀ ⊢
  cases z
  obtain ⟨hl,hh,e₁⟩ := Lvm.QSig.ok_bind' hd
  obtain ⟨hs,_,e₂⟩ := Lvm.QSig.ok_bind' hh
  have eq := e₀.trans (e₁.trans e₂)
  rw [pure_apply_eq] at eq
  rw [eq] at ho ⊢
  exact ⟨hr,⟨_,hl⟩,⟨_,hs,rfl⟩,⟨_,ho⟩⟩
def endCode (a b : Array Nat) (t : TreeOutC) (o : PureOutE) :=
  finish Replay.cfg DynamicMatrix.Child.geometry plan DynamicMatrix.Child.openings
    (positions Auth.first a) (positions Auth.second b) t o layLeaf4 layPure4 ccbC gateC
theorem circuit {c : Ctx} {p : Ptr} {a b : Array Nat} (h : Ok c M (DynamicMatrix.Child.code a b) p) :
    Ok c M reduce p ∧ (∃ d, Ok c M (publicLinks plan Auth.first Auth.second a b) d) ∧
    (∃ u, Ok c M (Trial.header Replay.cfg sigI4) u ∧
      (before a b p).1.2.2 = (Trial.header Replay.cfg sigI4 u).1) ∧
    ∃ r, Ok c M (endCode a b (reduce p).1.1 (reduce p).1.2) r := by
  exact parts reduce (publicLinks plan Auth.first Auth.second a b)
    (Trial.header Replay.cfg sigI4) (endCode a b) (before a b) rfl h
structure Trace (M : Mem) (a b : Array Nat) : Prop where
  auth : Auth.Authenticated M a b
  first : Auth.DrawsMatch M Auth.first a
  second : Auth.DrawsMatch M Auth.second b
  pow : PowLanes6 plan (wsOf M)
variable {a b : Array Nat} {ly : Lay} {z : Nat → FK}
attribute [local irreducible] before sigSpecsW
theorem Satisfied76.trace (sat : Satisfied76 a b ly z)
    (flag : (memOf ly z).k (pbC+1) = 1) (ha : a.size = 7) (hb : b.size = 4) :
    Trace (memOf ly z) a b := by
  obtain ⟨_,⟨d,h⟩,_⟩ := circuit sat.main
  have gen : Ok (ctxOf (child a b)) (memOf ly z) (Auth.generated a b) d := by
    rw [Auth.generated,Auth.schedule]
    exact h
  obtain ⟨auth,x,y⟩ := Auth.generated_sound gen flag ha hb
  exact ⟨auth,x,y,powLanes4_of_rows Auth.geometry.1 Auth.schedule_checks.2.2.2.2.2
    sat.pow sat.rows auth.chain.size⟩
theorem Satisfied76.header (sat : Satisfied76 a b ly z)
    (flag : (memOf ly z).k (pbC+1) = 1) (ks : SigKSin sigI4 (memOf ly z).k) :
    HeaderFacts76 (memOf ly z) sigI4 := by
  obtain ⟨_,_,⟨_,hs,eq⟩,_⟩ := circuit sat.main
  have bits := bitsOuts4 sat.bits sat.rows
  refine header_sound hs flag ks rfl rfl (bits _ ?_) ?_
  · exact List.mem_append_right _ (List.mem_singleton_self _)
  · intro S h
    rw [← eq] at h
    exact bits S (List.mem_append_left _ h)
def packet (M : Mem) : Signed :=
  let tr := decode6 plan (wsOf M)
  ⟨reassemble4 plan tr,tr,sigAt' M.k sigI4.sg⟩
def head76 (M : Mem) : Header :=
  ⟨digAt M.k 12,digAt M.k 16,digAt M.k 20,(packet M).π⟩
theorem signature (h : HeaderFacts76 M sigI4)
    (md : digAt M.k sigI4.md = traceDigest (packet M).tr) :
    SigOk (head76 M).vk (traceDigest (packet M).tr) (packet M).σ = true := by
  change SigOk (digAt M.k 20) _ (sigAt' M.k sigI4.sg) = true
  rw [h.key,← md]
  exact h.signed
end Trial.Entry.Child76
