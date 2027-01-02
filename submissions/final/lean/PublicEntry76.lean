import PublicRecover76
import ExtractOpening76Prefix
import PublicSize76
namespace Trial.Entry.Public
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CombinedCert
open Packed674 Packed674.Machine Columns14 Columns14.PublicTagged
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 30000
def entry (p : Option ReadyPlan) : Submission :=
  candidate (p.map fun a => a.u.template) ExtractChild76.decoder
    (terminalCode PublicPrefix.pre) (project PublicPrefix.pre)
theorem extractor_size :
    (PublicMachine.machine ExtractChild76.decoder (terminalCode PublicPrefix.pre)).body.size =
      1031029 := by
  rw [PublicMachine.program_words,ExtractChild76.size,terminalCode,terminal_size,PublicPrefix.pre_size]
theorem certify (p : Option ReadyPlan) (price : Opening76Domain.ListPrice) :
    CertificateR PublicMachine.declared76 (entry p) := by
  have ht := (public_resources PublicPrefix.pre PublicTagged.finish finish_static).1
  have size := terminal_bound PublicPrefix.pre (by rw [PublicPrefix.pre_size]; decide)
  have laws : PrefixLaws PublicPrefix.pre :=
    ⟨PublicPrefix.replayPrefix_eq,PublicPrefix.replayPrefix_same⟩
  cases p with
  | none =>
    refine assemble_live none (terminalCode PublicPrefix.pre) (project PublicPrefix.pre)
      ht size price (fun _ _ _ _ _ _ => Opening76Domain.skip) ?_
    intro vk
    constructor
    intro t ht
    exact nomatch ht
  | some p =>
    let x : Digest → Lvm6.Hdr := fun vk => ⟨0,0,vk,vk,vk,([],0)⟩
    refine assemble_live (some p.u.template) (terminalCode PublicPrefix.pre) (project PublicPrefix.pre)
      ht size price (fun vk => openingEvents vk (x vk) p.flag p.u.template p.u.s p.u.small) ?_
    exact fun vk => ready_live p laws (entry (some p)) rfl rfl vk (x vk)
end Trial.Entry.Public
