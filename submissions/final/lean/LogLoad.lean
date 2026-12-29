import LogIndex
import ProjectedExecution
namespace ProjectedRow.LogTree
open RecursionFast Lvm.X Depth Delivery Channels
open Lvm6.ProjectedFront (Verified Input)
open Lvm6.ProjectedSwitch (First Second firstLog secondLog root_entry)
open Lvm6.ProjectedSetup (Both Ready)
open Lvm6.ProjectedWorker.Core (Budget)
open LeanVM.Protocol.Compile (Ev)
open ProjectedTranscript (Bad)
open scoped Classical
noncomputable section
set_option maxRecDepth 8500
set_option maxHeartbeats 1100000
attribute [local irreducible] semXIR rd runPrims Fintype.card Finset.univ
def load:XIR := .seq Keys.setup (.seq Depth.tree Rows.cache)
theorem load_ptr : ¬Writes load 255 :=
  not_or.mpr ⟨Keys.run_ptr _,not_or.mpr ⟨Depth.tree_keeps 23,Rows.cache_program.2.2.1⟩⟩
theorem load_budget:Budget load 12000000000 4904 30000:=by
  have hs:Budget Keys.setup 350 460 2660 :=
    ⟨Keys.setup_program.1,fun _ _ _ _ h hp => Keys.setup_bound h hp,
      fun t => (Keys.setup_program.2.2 t).1,fun t => (Keys.setup_program.2.2 t).2,
      Keys.setup_program.2.1⟩
  obtain ⟨hw,hn,hp,hsize,ht⟩:=Rows.cache_program
  have hc:Budget Rows.cache 11000000000 0 4300:=by
    refine ⟨hw,fun _ _ _ _ _ h => boundsOk_of_safe (safe_of_noLoopT hn) hw _ h.1,
      fun t => ?_,fun t => (ht t).2,hsize⟩
    simpa only [Nat.zero_mul,Nat.add_zero] using (ht t).1
  have h:=hs.chain (Lvm6.ProjectedWorker.Core.tree.chain hc (Depth.tree_keeps 23)) (Keys.run_ptr _)
  exact ⟨h.wf,h.bounds,fun t => (h.price t).trans (by omega),h.zero,h.space.trans (by decide)⟩
structure Loaded (t:Both) (L:Log) (z:First) (y:Second) (M N:Mem):Prop where
  outer_present:Recode.Present .first (z.available L) N
  outer_setup:outerSeeds bigMap (Lvm6.ProjectedSetup.outer t) (z.available L) N
  outer_cache : ∀ i∈z.available L,∀ k < 24,rd N (bigMap.c + i.val*24 + k)=bigCache z.Y i k
  middle_present:Recode.Present .middle (y.available L) N
  middle_setup:middleSeeds midMap (Lvm6.ProjectedSetup.middle t) (y.available L) N
  middle_cache : ∀ i∈y.available L,∀ k < 32,rd N (midMap.c + i.val*32 + k)=midCache y.init.Y i k
  keep : ∀ k,regs≤k →
    (k < 2^27∨2^29 + 48*2^21 + 5*2^20≤k∧k < 2^30∨2^32≤k)→ rd N k=rd M k
variable {c vk:Digest} {L:Log} {π:Proof} {packet:ByteArray} {x:Input} {s:St}
  {t:Both} {M N Q:Mem} {b:Snapshot} {r:St}
theorem Indexed.keep (h:Indexed c π b M N r Q) (k:ℕ) (hk:regs≤k)
    (hb:k < 2^27∨2^29 + 48*2^21 + 5*2^20≤k∧k < 2^30∨2^32≤k) :
    rd Q k=rd M k:=by
  unfold regs at hk
  rw [h.rows.keep k hk (Rows.outside (by unfold Rows.high;omega)),h.tree.keep _ hk (by omega)]
  apply (h.keys k (by omega)).1
  rintro ⟨u,w⟩ _ i hi ⟨j,hj,_,he⟩
  cases u <;> simp only [Keys.Tag.rows,Keys.Tag.cell,Keys.Tag.mark,Keys.Tag.digest,
    bigMap,midMap,defaultMap] at * <;> split at he <;> omega
theorem Indexed.run (h:Compiled.Admissible c π b.log) (hc : ¬Bad b.log)
    (hv : ∀ a,rootValid b a) (hr : ∀ a,Lvm6.ProjectedSwitch.present b.log (chosen b a))
    (hp:Ptr (pos π) s) (hd:Params b s) (hm:2^34≤s.M.size) (hz:Keys.Blank s.M) :
    let I:=crTape c π b.log
    let u:=semXIR I Keys.setup s
    let v:=semXIR I Depth.tree u
    Indexed c π b s.M u.M v (semXIR I load s).M:=by
  intro I u v
  have hk:Keys.All π b.log Keys.jobs s.M u.M:=Keys.run_sem _ h hc hp hd.1 hm
  have hp':Ptr (pos π) u:=preserve _ _ hp (Keys.run_wf _) (Keys.run_ptr _)
  have hs:2^34≤u.M.size:=by unfold u;rw [size_sem];exact hm
  have hf (k:ℕ) (hl:240≤k) (hb:k < 2^27∨2^31≤k) :
      rd u.M k=rd s.M k:=by
    apply (hk k hl).1
    rintro j _ i hi ⟨r,hr,_,he⟩
    have:=j.1.safe j.2 r hr
    omega
  have hd':Params b u:=hd.move (fun k hl hu => hf k hl (.inl (by unfold regs at hu;omega)))
  have hi:Represents c π b.log u.M (fun _ => none) u:=by
    refine ⟨h,hp',by omega,?_,fun _ _ he => by contradiction,fun _ _ _ => rfl⟩
    intro z hv
    have:=slot_range hv
    exact (hf _ (by omega) (.inr this.1)).trans (hz _ (by omega) this.2)
  have ht:Represents c π b.log u.M (scan b 23) v :=
    (treeRead_sem 23 ⟨rfl,Keys.clean hc⟩ hi hd').1
  have hv':2^34≤v.M.size:=by unfold v;rw [size_sem];exact hs
  rw [load,Lvm.X.semXIR_seq,Lvm.X.semXIR_seq]
  exact ⟨hc,hz,hk,ht,Rows.cache_sem I ht.ptr.1 hv',hv,hr⟩
theorem load_sem (h:Compiled.Admissible c π L) (hc : ¬Bad L) (hr:Ready t L)
    (hv:Verified L vk c packet x) (header:List Ev) (hp:Ptr (pos π) s)
    (hd:Params ⟨⟨L,(firstLog L packet x).root,Lvm.FS.dg x.opening.core.switch.payload⟩⟩ s)
    (hm:2^34≤s.M.size) (hz:Keys.Blank s.M) :
    Loaded t L (firstLog L packet x) (secondLog (Lvm6.ProjectedFront.Probe.code t) hv header)
      s.M (semXIR (crTape c π L) load s).M:=by
  let b:Snapshot:=⟨⟨L,(firstLog L packet x).root,Lvm.FS.dg x.opening.core.switch.payload⟩⟩
  have ho:=root_entry hc (Lvm6.ProjectedRun.auth₀ hv.opening)
  have hm':=root_entry hc (Lvm6.ProjectedRun.auth₁ hv.opening)
  have hroot : ∀ a,Lvm6.ProjectedSwitch.present b.log (chosen b a):=by
    rintro (_|_)
    · exact ho.1
    exact hm'.1
  have hvalid : ∀ a,rootValid b a:=by
    rintro (_|_) e he hq
    · exact (parse_iff ..).mpr (ho.2 e he hq)
    exact (parse_iff ..).mpr (hm'.2 e he hq)
  have hi:=Indexed.run (b:=b) h hc hvalid hroot hp hd hm hz
  exact ⟨hi.outer_present,hi.outer_setup hr,hi.outer_cache,
    hi.middle_present,hi.middle_setup hr,hi.middle_cache,hi.keep⟩
end
end ProjectedRow.LogTree
