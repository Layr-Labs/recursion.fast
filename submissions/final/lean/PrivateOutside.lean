import PrivateOutsideLog
import PrivateOutsideFacts
import PrivateOutsideReplay

namespace Packed674.Columns14.PrivateEntry
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Lvm6.Subfield32.Fast LeanVM.Parameters Lvm6.UnifiedPot
open Machine Unified.Terminal Unified.Emit Lvm.Bip Lvm.FS Lvm6.Inner4Ary.Whir4Ext
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Packed674.Shared.PrivateGrid (good checked_packet)
open Internal
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 30000

/-- For oversized logs, first keep the bounded set of entries read by
the terminal decoder. This function needs neither a verification key
nor a choice of field-valued messages. -/
def projected (c : Digest) (pi : Proof) (L : Log) : Option Wit :=
  let inp := extractorInput c pi (Outside.short L c pi)
  decodeWit (semXIR inp.toArray Tagged.trial_terminal (initStFinal inp)).o.toList

attribute [local irreducible] packet semXIR decodeWit Tagged.trial_terminal Install.finish
  liveOk checkedData Internal.expand Internal.unpack Internal.verify V.flagB
  good recover extend extract Outside.short

theorem projected_rel (outside : Digest → Proof → Log → Option Wit)
    {vk c : Digest} {pi : Proof} {L : Log} (clean : ¬ FullBad L) (hb : Cert.isB pi = true)
    (accepted : (dispatch vk c pi).runLog L = some true) (later : Outside.Later pi L)
    (recovered : ∀ logical front, Internal.unpack vk c pi = some logical → Internal.expand logical = some front →
      Recovered L c pi front) :
    ∃ w, Rel (accV dispatch vk) c w ∧ projected c pi L = some w := by
  obtain ⟨flag,_,valid,ok⟩ := terminal_accepted hb accepted
  obtain ⟨_,logical,front,a,st,u,initial,last,r,eq,t,dec,exp,hdr,_,_,_,_,_,guard,_⟩ :=
    accepted_opening ok
  obtain ⟨len,_⟩ := layout_spec valid dec exp
  obtain ⟨e,T₀,T₁,T₂,facts,grid,result⟩ := (recovered logical front dec exp).rows
  have live := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp guard).1).1
  simp only [V.flagB, Bool.and_eq_true] at flag
  obtain ⟨⟨⟨⟨⟨⟨gs,ks⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := flag
  obtain ⟨h,checked⟩ := checked_packet live gs ks (header_key (expand_size exp) hdr) result grid
  have nd : (L.map Prod.snd).Nodup := by by_contra hn; exact clean (.inr (.inl hn))
  have small : Input.TrialFacts c pi (Outside.short L c pi) e T₀ T₁ T₂ :=
    ⟨Outside.history facts.history,Outside.layer_facts c later nd facts.last,
      Outside.layer_facts c later nd facts.middle,Outside.layer_facts c later nd facts.first⟩
  have pos : 0 < (Outside.short L c pi).length := by
    obtain ⟨j,_⟩ := small.first
    exact Nat.zero_lt_of_lt j.isLt
  refine ⟨_,checked_rel outside checked,?_⟩
  exact finish_prefix Input.TrialBeforeEmit Tagged.trial_terminal prefix_quiet terminal_eq
    (extractorInput c pi (Outside.short L c pi)) T₀ facts.first.degree checked
    (small.run len pos (Outside.clean_short clean) (Outside.short_domain c clean (layout_upper valid)))

end Packed674.Columns14.PrivateEntry
