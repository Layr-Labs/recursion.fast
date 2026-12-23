-- Machine realization of H19 descent. Derived from #140 and #229 Lvm6XInd18.
import R15Extract
import Lvm6CertOpen
import Lvm6VHdr
set_option maxRecDepth 6000
set_option maxHeartbeats 3000000
set_option autoImplicit false
namespace Lvm6.X.Wide
open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner
open LeanVM.Protocol.Compile (Ev)
open scoped ENNReal
open Lvm Lvm.FS
open LeanVM.Protocol.Compile (commits VerifierProgram)
open Lvm.T
open Lvm6.Node.R14 (P17T24 shV24)
open Lvm6.X.ScheduleChain
open RecursionFast.WitnessSending (decode)
/-- `¬ Bad` gives no state hit (season 1's `notStateHit_of_notBad`, `LvmXSpec`, ported). -/
theorem notStateHit_of_notBad6 {L : Log} (h : ¬ Lvm.FS.Bad L) : ¬ StateHit L := by
  rintro ⟨i, j, hij, hj, hs⟩
  refine h (Or.inr (Or.inr ⟨i, j, hij, hj, ?_⟩))
  unfold stateIn at hs
  split_ifs at hs with hc
  refine Or.inl ⟨hc.1, hc.2, ?_⟩
  have e := (Option.some.inj hs).symm
  rw [e]
  apply Vector.ext
  intro k hk
  simp [Lvm.FS.win, Lvm.FS.dg, Lvm.FS.qb]

abbrev Family24 := Digest → List UInt8 → VerifierProgram Bool

noncomputable def EX24 (mem : ℕ) (prog : Family24) (c : Digest) (π : Proof) (L : Log) : Option Wit :=
  if isS π = true then
    if W.InDomW c π L then Eden mem mpwX extIR24 c π L
    else (V.schemeP shV24 (hdrKey24 π) (prog (hdrKey24 π))).Ex (fun _ => extract24) c π L
  else decode π

section Relation

variable {R : Digest → Wit → Prop} (prog : Family24)
    (mem : ℕ) (hm : mem6 ≤ mem) (vk : Digest)
    (K : KCert (V.schemeP shV24 vk (prog vk)) R)
    (hop : ∀ x, Follows (prog vk x) ops24) (hql : ∀ x, QLen tPH (prog vk x))
    (hK : K.ext = fun _ => extract24)
    (hg : ∀ {c π L x h}, Avail K c π L →
      (V.schemeP shV24 vk (prog vk)).Ex (fun _ x h => (x, h)) c π L = some (x, h) →
      (H19.iface24 P17T24).pinned h ∧ RG H19.iface24 H19.GWDc P17T24 h)

include hm hop hql hK hg

theorem extEq6_24 : ExtEq6 (EX24 mem prog) K := by
  intro c π L hA
  obtain ⟨w, hw, -⟩ := Scheme.final_law K L c π hA.2.2.1 hA.2.2.2
  rw [EX24, ite_eq_left hA.1, Eideal, hw]
  rw [Ex_map] at hw
  obtain ⟨⟨x,h⟩, hp, rfl⟩ := Option.map_eq_some_iff.mp hw
  rw [hK]
  by_cases hD : W.InDomW c π L
  · obtain ⟨hp0, hr⟩ := hg hA hp
    rw [ite_eq_left hD]
    exact eden24_S _ hop hql mem hm hp hD.2.1 hD.2.2
      (notStateHit_of_notBad6 (Scheme.mu_lt_one hA.2.2.1).1) hp0 hr hA.1
  · rw [ite_eq_right hD, hdrKey24_of_Ex hp, Ex_map (S := V.schemeP shV24 vk (prog vk)) (fun _ => extract24), hp]
    rfl

theorem extEqD_24 : ExtEqD (EX24 mem prog) K :=
  (extEq6_24 prog mem hm vk K hop hql hK hg).toD

end Relation

theorem computes24 (mem : ℕ) (hm : mem6 ≤ mem) (hm32 : mem ≤ 2 ^ 32) (prog : Family24) :
    Computes (extX24 mem) (EX24 mem prog) fuel24 := by
  intro c π L hp hq ht
  obtain ⟨o, ho, hl⟩ := halts24 mem hm hm32 c π L hp hq ht
  refine ⟨o, ho, hl, ?_⟩
  have hwf := wf_extIRWith (pz := pz24) wf_dec24
  have hd := den_of_run (P := extIR24) ((show regs ≤ mem6 by decide).trans hm) hwf ho
  by_cases hS : isS π = true
  · rw [EX24, ite_eq_left hS, ite_eq_left (show W.InDomW c π L from ⟨hp, hq, ht⟩), Eden, ← hd]
  · rw [EX24, ite_eq_right hS, ← eden24_W mem hm c π L (lt_of_le_of_lt hp (by simp only [outCap]; norm_num))
      (by simpa using hS), Eden, ← hd]


#print axioms extEq6_24
#print axioms extEqD_24
#print axioms computes24
end Lvm6.X.Wide
