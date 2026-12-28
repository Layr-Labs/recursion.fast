import PrivateRun
import PrivateKey
import PrivateEmit

-- Adapted from SharedFinish. The private circuit supplies both child
-- statements and the parent hash, while the verifier supplies the key.
namespace Packed674.Columns14.PrivateEntry
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Lvm6.Subfield32.Fast LeanVM.Parameters Lvm6.UnifiedPot
open Machine Unified.Terminal Unified.Emit Lvm.Bip Lvm.FS Lvm6.Inner4Ary.Whir4Ext
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 30000
set_option linter.constructorNameAsVariable false
attribute [local irreducible] packet semXIR decodeWit Tagged.trial_terminal Install.finish
theorem child_route (pi : Proof) (h : Unified.Header) (read : Unified.parse pi = some h)
    (c : Digest) : Vwith dispatch h.vk c pi = Unified.verifier h.vk c pi := by
  unfold Unified.parse at read
  split_ifs at read with bad
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, not_or, not_not] at bad
  have byte (i : Nat) (hi : i < 8) : pi.data.getD i 0 = "SUniWH02".toUTF8.get! i := by
    rw [← bad.2, extract_getBang_lt hi (by omega)]
  have hs : isS pi = true := by rw [isS,byte 0 (by decide)]; decide
  have ht : Unified.tag pi = true := by rw [Unified.tag,byte 7 (by decide)]; decide
  have hb : Cert.isB pi = false := by rw [Cert.isB,byte 7 (by decide)]; decide
  rw [V_S dispatch _ _ _ hs,unchanged _ _ _ hb,Unified.dispatch,ite_eq_left ht]

theorem checked_rel (outside : Digest → Proof → Log → Option Wit) {vk c : Digest} {q : Stack} {h : Unified.Header} (ok : Checked vk c q h) :
    Rel (accV dispatch vk) c (output q h) := by
  let S := XB.submissionOfB dispatch (Unified.Machine.E Tagged.trial_terminal outside) (Unified.Machine.machine Tagged.trial_terminal)
  have eq : S.acc = accV dispatch := acc_eq dispatch _ rfl rfl
  rw [← eq,ok.statement,← ok.key]
  exact (Unified.outer S _ h _ ok.read (child_route _ h ok.read)).mpr
    ⟨ok.size,ok.count,ok.cap,by rw [ok.key]; exact ok.signed,ok.replayed⟩

theorem terminal_eq_of_seq (run : XIR → St → St)
    (seq : ∀ a b s, run (.seq a b) s = run b (run a s)) (s : St) :
    run Tagged.trial_terminal s = run Install.finish (run Input.TrialBeforeEmit s) := by
  simp only [Tagged.trial_terminal,trial_indexed,trial_pipeline,Input.TrialBeforeEmit,seq]

theorem terminal_eq (I : Array Word) (s : St) :
    semXIR I Tagged.trial_terminal s = semXIR I Install.finish (semXIR I Input.TrialBeforeEmit s) :=
  terminal_eq_of_seq (semXIR I) (semXIR_seq I) s

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem prefix_quiet : hasOut Input.TrialBeforeEmit = false := by
  let setup := Input.stagedSetup (Tagged.bitPrepare (.seq setLimits SharedChain.stage))
  have quiet (i : Fin 3) :
      hasOut (trial_level i (indexedIngest (trial_ingest setup) i)) = false := by
    have h := (trial_ingest_static setup i (Tagged.private_setup i).1 (Tagged.private_setup i).2).2.1
    unfold trial_level indexedIngest
    split <;> simp only [hasOut, (JointScan.scan_static i.val).2.1, (Decoder.columns_static i).2.2.1,
      (index_static 0).2.1, h, Bool.or_self]
  unfold setup at quiet
  simp only [Input.TrialBeforeEmit, hasOut, quiet, Bool.or_self]

open Packed674.Shared.PrivateGrid (good checked_packet)
open Internal

structure Recovered (L : Log) (c : Digest) (pi front : Proof) : Prop where
  rows : ∃ e T₀ T₁ T₂, Input.TrialFacts c pi L e T₀ T₁ T₂ ∧
    good (headerView front) (recover (extend (extract T₀))) ∧
    c = Lvm.KSponge.stDigest (Placement.st (recover (extend (extract T₀))) 2501)

attribute [local irreducible] liveOk checkedData Internal.expand Internal.unpack Internal.verify V.flagB
  good recover extend extract

theorem finish (outside : Digest → Proof → Log → Option Wit)
    {vk c : Digest} {pi : Proof} {L : Log} (clean : ¬ FullBad L) (hb : Cert.isB pi = true)
    (accepted : (dispatch vk c pi).runLog L = some true)
    (recovered : ∀ logical front, Internal.unpack vk c pi = some logical → Internal.expand logical = some front →
      Recovered L c pi front) :
    ∃ w, Rel (accV dispatch vk) c w ∧
      (InDomFinal c pi L →
        decodeWit (semXIR (extractorInput c pi L).toArray Tagged.trial_terminal
          (initStFinal (extractorInput c pi L))).o.toList = some w) := by
  obtain ⟨flag,_,valid,ok⟩ := terminal_accepted hb accepted
  obtain ⟨_,logical,front,a,st,u,initial,last,r,eq,t,dec,exp,hdr,first,_,_,_,_,guard,_⟩ :=
    accepted_opening ok
  obtain ⟨len,_⟩ := layout_spec valid dec exp
  obtain ⟨e,T₀,T₁,T₂,facts,grid,result⟩ := (recovered logical front dec exp).rows
  have live := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp guard).1).1
  simp only [V.flagB, Bool.and_eq_true] at flag
  obtain ⟨⟨⟨⟨⟨⟨gs,ks⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := flag
  obtain ⟨h,checked⟩ := checked_packet live gs ks (header_key (expand_size exp) hdr) result grid
  refine ⟨_,checked_rel outside checked,?_⟩
  intro dom
  exact finish_prefix Input.TrialBeforeEmit Tagged.trial_terminal prefix_quiet terminal_eq
    (extractorInput c pi L) T₀ facts.first.degree checked (facts.run len (List.length_pos_of_mem first) clean dom)

end Packed674.Columns14.PrivateEntry
