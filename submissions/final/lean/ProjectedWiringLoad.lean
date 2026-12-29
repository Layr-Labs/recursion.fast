import ProjectedExecution
import LvmXCopy
import ProjectedRecodeRun
import ProjectedWiringData
import ProjectedFrontLoad
import LogLoad

-- ProjectedReset.lean
section
namespace Lvm6.ProjectedWorker.Core
open RecursionFast Lvm.X Lvm6.X CompactB ProjectedRow.LogTree
open Lvm6.Hybrid.Decoder ProjectedRow.Recode
set_option maxHeartbeats 600000
set_option maxRecDepth 1200
attribute [local irreducible] semXIR rd
/-- The terminal reader writes rows inside the area later used to
    authenticate the two projected roots. Erase these cells before
    starting a new scan. The decoded message has already been copied
    into the lower area containing the middle transform inputs. -/
def clear:XIR:=zeroIR (2^32 - 2^30) (2^30)
def reset:XIR := .seq clear Entry.start
theorem clear_fixed:Fixed clear 28991029262 0 24 :=
  ⟨wf_zeroIR _ _,fun _ _ => boundsOk_of_noLoopT' (noLoopT_zeroIR _ _),
    fun _ => cost_zeroIR _ _ _ (by decide),fun _ => outs_zeroIR _ _ _,rfl⟩
theorem reset_fixed:Fixed reset 28991029280 0 42 :=
  clear_fixed.seq Entry.fixed
variable {p q:XIR} {a b c₁ d e f:ℕ} {π:Proof} {x:Digest} {L:Log}
  {s:St} {v:Input .middle}
theorem Budget.restart (hp:Budget p a b c₁) (hq:Budget q d e f) :
    Budget (.seq p (.seq reset q)) (a+(28991029280+d+1)+1) (b+e) (c₁+(42+f+1)+1):=by
  refine ⟨⟨hp.wf,reset_fixed.wf,hq.wf⟩,?_,?_,?_,?_⟩
  · intro x π L s hd hs
    let I:=(extractorInput x π L).toArray
    have hi:=inv_sem I clear_fixed.wf (inv_sem I hp.wf hs.1)
    refine ⟨hp.bounds x π L s hd hs,reset_fixed.loops _ _ _,hq.bounds x π L _ hd ?_⟩
    rw [reset,semXIR_seq]
    exact (Entry.launch x L hi hd.1).1
  · intro t;rw [cost,cost,reset_fixed.cost_eq,Nat.add_mul]
    have:=hp.price t;have:=hq.price t;omega
  · intro t;rw [outs,outs,reset_fixed.outs_eq,hp.zero,hq.zero]
  rw [sizeIR,sizeIR,reset_fixed.size_eq];have:=hp.space;have:=hq.space;omega
theorem reset_sem (hd:W.InDomW x π L) (hi:Inv s.M) (hr:2^34≤s.M.size)
    (hv:Seeds .middle v s.M) :
    let t:=semXIR (extractorInput x π L).toArray reset s
    Ptr (pos π) t∧rd t.M 248=toWord L.length ∧
      (∀ i,2^30≤ i→i < 2^32→ rd t.M i=0)∧Seeds .middle v t.M:=by
  let I:=(extractorInput x π L).toArray
  let u:=semXIR I clear s
  obtain ⟨hz,hf,hu⟩:=zeroIR_sem I s hi (n:=2^32-2^30) (dst:=2^30)
    (by decide) (by decide) (by decide) (by omega)
  have ha (i:ℕ) (h:regs≤ i):rd (semXIR I Entry.start u).M i=rd u.M i :=
    hframe I Entry.start u (by simp +decide [Entry.start,locateLog,readAt,Lo]) i h
  obtain ⟨hp,hL⟩:=Entry.launch x L (s:=u) hu hd.1
  rw [reset,semXIR_seq]
  refine ⟨hp,hL,?_,?_⟩
  · intro i hl hh
    exact (ha i (by unfold regs;omega)).trans (by
      rw [show i=2^30 + (i-2^30) by omega]
      exact hz _ (by omega))
  intro l i
  have hb:regs≤sourceAt .middle l.val i.val∧sourceAt .middle l.val i.val < 2^30:=by
    have h₁:l.val < 2:=l.isLt
    have h₂:i.val < 4096:=i.isLt
    change 256≤2^29 + 48*2^21 + 5*2^20 + l.val*2^12+i.val ∧
      2^29 + 48*2^21 + 5*2^20 + l.val*2^12+i.val < 2^30
    omega
  exact (hv l i).move ((ha _ hb.1).trans (hf _ hb.1 (.inl hb.2)))
end Lvm6.ProjectedWorker.Core
end

-- ProjectedWiringLoad.lean
section
namespace Lvm6.ProjectedWorker.Core
open RecursionFast Lvm.X Lvm6.X Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk
open SuffixCheckBridge.Matrix SuffixCheckBridge.Matrix.X
open ProjectedRow ProjectedRow.Recode ProjectedRow.Channels
open ProjectedRow.Delivery (bigMap midMap)
open ProjectedOuterRecovery hiding source
open ProjectedFront ProjectedActual ProjectedSetup
open ProjectedSwitch (First Second firstLog secondLog fullHeader DateAt)
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
attribute [local irreducible] semXIR rd Fintype.card Finset.univ
noncomputable section
open scoped Classical
open LogTree
variable {s:St} {t:Both} {L:Log} {x:ProjectedFront.Input}
  {vk c:Digest} {π:Proof} {v:Recode.Input .middle}
def reload:XIR := .seq Tape.readTape LogTree.load
theorem preserved_seeds {M N:Mem} (hs:Seeds .middle v M)
    (hf : ∀ k,source .middle≤k→k < 2^30→ rd N k=rd M k) :
    Seeds .middle v N:=by
  intro l i
  have h₁:l.val < 2:=l.isLt
  have h₂:i.val < 4096:=i.isLt
  apply (hs l i).move
  apply hf
  · unfold sourceAt
    omega
  change 2^29 + 48*2^21 + 5*2^20 + l.val*2^12+i.val < 2^30
  omega
private theorem reloaded {a b:St} {N:Mem} {z:First} {y:Second}
    (hb:Tape.Loaded π L a b x) (hs':Seeds .middle v a.M)
    (h:LogTree.Loaded t L z y b.M N) (hu:Inv N) (hu':2^34≤N.size) :
    Inv N∧2^34≤N.size∧Seeds .middle v N ∧MiddleData t L y x N∧OuterData t L z x N:=by
  have keep:Above b.M N:=fun k hk _ =>
    h.keep k (by unfold regs;omega) (.inr (.inr hk))
  have sv:Seeds .middle v N:=by
    apply preserved_seeds hs'
    intro k hk hu
    have hh:2^27≤k:=le_trans (by decide:2^27≤source .middle) hk
    exact (h.keep k (by unfold regs;omega) (.inr (.inl ⟨hk,hu⟩))).trans
      (hb.frame k hh (by omega))
  exact ⟨hu,hu',sv,⟨h.middle_present,h.middle_setup,h.middle_cache,keep.draws (hb.raw _)⟩,
    ⟨h.outer_present,h.outer_setup,h.outer_cache,keep.draws (hb.raw _),keep.probes hb.probes⟩⟩
private theorem reload_seq (I:Array Word) (a:St) (P:Mem→Prop)
    (h:P (semXIR I LogTree.load (semXIR I Tape.readTape a)).M) :
    P (semXIR I reload a).M:=by rw [reload,semXIR_seq]; exact h
theorem reload_spec (hd:W.InDomW c π L) (hc : ¬ProjectedTranscript.Bad L)
    (ht:ProjectedSetup.Ready t L) (hv:Verified L vk c (restoreMagic π) x)
    (hl:location π x=true) (header:ProjectedSwitch.Headers)
    (hi:Inv s.M) (hr:2^34≤s.M.size) (hs:Seeds .middle v s.M) :
    let I:=crTape c π L
    let a:=semXIR I reset s
    let b:=semXIR I reload a
    Inv b.M∧2^34≤b.M.size∧Seeds .middle v b.M ∧
    MiddleData t L (secondLog (Probe.code t) hv header) x b.M ∧
    OuterData t L (firstLog L (restoreMagic π) x) x b.M:=by
  let I:=crTape c π L
  let a:=semXIR I reset s
  let b:=semXIR I Tape.readTape a
  let u:=semXIR I LogTree.load b
  obtain ⟨hp,hL,hz,hs'⟩:=reset_sem hd hi hr hs
  have ha:Tape.Ready π L a:=⟨hp,hL,by unfold a;rw [size_sem];exact hr⟩
  have hb:Tape.Loaded π L a b x:=Tape.readTape_spec hd hc hv hl ha
  have bb:Keys.Blank b.M:=fun k hk hu =>
    (hb.frame k (by omega) hu).trans (hz _ hk hu)
  have h:=load_sem hd hc ht hv header hb.ready.ptr
    ⟨hb.ready.len,hb.left,hb.right⟩ hb.ready.room bb
  have hu:Inv u.M:=inv_sem _ load_budget.wf hb.ready.inv
  have hu':2^34≤u.M.size:=by unfold u;rw [size_sem];exact hb.ready.room
  exact reload_seq I a (fun N => Inv N∧2^34≤N.size∧Seeds .middle v N ∧
    MiddleData t L (secondLog (Probe.code t) hv header) x N ∧
    OuterData t L (firstLog L (restoreMagic π) x) x N) (reloaded hb hs' h hu hu')
end
end Lvm6.ProjectedWorker.Core
end
