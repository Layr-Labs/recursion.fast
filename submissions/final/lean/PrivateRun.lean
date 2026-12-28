import PrivateTerminal
import PrivateCarry
section
namespace Packed674.Columns14.Input
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm.FS Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive.DensePruning JointScan
open Machine Machine.Cascade RowFold Extractor
open LeanVM.Parameters Polynomial LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 850000
set_option linter.constructorNameAsVariable false

def TrialInit14 := XIR.seq logIndex (.seq setLimits SharedChain.stage)

def TrialCaptured (c : Digest) (π : Proof) (L : Log) (e : BEEP.Execution) :=
  ∀ k, SharedChain.Captured L (PrivateEntry.replayPrefix c π) (SharedChain.startAt k) (blocks e k)

attribute [local irreducible] SharedChain.stage semXIR

theorem TrialInit14_sem (c : Digest) (π : Proof) (L : Log) (s : St) {e : BEEP.Execution}
    (hp : π.size ≤ 8*outCap) (hq : ∀ x ∈ L, x.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64) (hs : X.Inv s.M)
    (hz : XB.mem6B + mpwX * (extractorInput c π L).length ≤ s.M.size)
    (len : 19638 ≤ π.size) (clean : ¬ FullBad L) (pos : 0 < L.length)
    (hist : TrialCaptured c π L e) :
    let t := semXIR (crTape c π L) TrialInit14 s
    X.Inv t.M ∧ (∃ r : Reader c π L, r.cutoff = L.length-1 ∧ ∀ k, BeforeRoot k r t.M) ∧
    Challenges 0 e.first.block.challenges t.M ∧ Challenges 1 e.middle.block.challenges t.M ∧
    Challenges 2 e.last.challenges t.M ∧ InitFrame s.M t.M := by
  rw [TrialInit14,semXIR_seq,semXIR_seq]
  let I := crTape c π L
  let u := semXIR I logIndex s
  let v := semXIR I setLimits u
  have hu : X.Inv u.M := inv_sem I index_safe.wf hs
  have zu : XB.mem6B ≤ u.M.size := by unfold u; rw [size_sem]; omega
  have zv : XB.mem6B ≤ v.M.size := by unfold v; rw [size_sem]; exact zu
  obtain ⟨_,hv,pl,_,fv⟩ := setLimits_run c π L u hp hq ht hu zu
  have result := SharedChain.stage_sem c π L v hp hq ht hv zv pl len clean (blocks e) hist
  have room : XB.mem6B ≤ (semXIR I SharedChain.stage v).M.size := by rw [size_sem]; exact zv
  dsimp only at result ⊢
  generalize semXIR I SharedChain.stage v = finalState at room result ⊢
  obtain ⟨hi,ch,fr⟩ := result
  have keep := across_chain fr
  obtain ⟨r,cut,roots⟩ := readers hp hq ht hs hz pos (of_not_not fun h => clean (.inl h))
  refine ⟨hi,⟨r,cut,fun k => ?_⟩,ch 0,ch 1,ch 2,?_⟩
  · have pre : BeforeRoot k r v.M := roots k
    refine ⟨?_,pre.base,pre.slot,?_,?_,?_⟩
    · exact room
    · exact (keep r.slot (.inl pre.slot)).trans pre.ptr
    · intro a ha
      exact (keep (r.base+a) (.inr (.inr (by rw [pre.base]; omega)))).trans (pre.index a ha)
    · exact (keep (headerAddr k) (.inr (.inl (by fin_cases k <;> decide)))).trans pre.sep
  · intro z hlo hhi
    have low : regs ≤ 2^32 ∧ pLSlot < 2^32 ∧ 2^33 ≤ XB.mem6B ∧ 2^33 ≤ challenge 0 0 := by decide
    have sep (k : Fin 3) : z ≠ headerAddr k := by
      have hk : 2^33 ≤ headerAddr k := by fin_cases k <;> decide
      omega
    exact (keep z (.inr (.inl ⟨hlo,by omega⟩))).trans
      ((fv z (by omega) (by omega) sep).trans
        (index_below c π L s hp hq ht hs hz z (by omega) (by omega) (by omega)))

-- The terminal pipeline scans layer 2 before building the sorted index.
-- Its domain survives setup, and the unused domains still have zero flags.
theorem TrialInit14_scan (c : Digest) (π : Proof) (L : Log) {e : BEEP.Execution}
    (hp : π.size ≤ 8*outCap) (hq : ∀ x ∈ L, x.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64)
    (len : 19638 ≤ π.size) (clean : ¬ FullBad L) (pos : 0 < L.length)
    (hist : TrialCaptured c π L e) :
    let s := semXIR (crTape c π L) (scan 2) (initStFinal (extractorInput c π L))
    let t := semXIR (crTape c π L) TrialInit14 s
    X.Inv t.M ∧ (∃ r : Reader c π L, r.cutoff = L.length-1 ∧ ∀ k, BeforeRoot k r t.M) ∧
    Challenges 0 e.first.block.challenges t.M ∧ Challenges 1 e.middle.block.challenges t.M ∧
    Challenges 2 e.last.challenges t.M ∧
    (∀ j : JointDomain.Position 2, JointScan.point t.M 2 j.val = ((Machine.tree 2).point j.val).runLog L) ∧
    (∀ k : Fin 3, k.val < 2 → ∀ g < groups k.val, rd t.M (JointScan.slot k.val g + 4) = 0) := by
  let I := crTape c π L
  let x := extractorInput c π L
  let initialState := initStFinal x
  let s := semXIR I (scan 2) initialState
  obtain ⟨hi,hz,h0⟩ := initial_spec x
  have inv : X.Inv s.M := inv_sem I (scan_static 2).1 hi
  have sz : XB.mem6B + mpwX * x.length ≤ s.M.size := by
    unfold s; rw [size_sem]; exact (initStFinal_size x).ge
  obtain ⟨ok,⟨r,cut,roots⟩,a,b,d,f⟩ := TrialInit14_sem c π L s hp hq ht inv sz len clean pos hist
  refine ⟨ok,⟨r,cut,roots⟩,a,b,d,fun j => (Machine.Cascade.InitFrame.trial_points f 2 j).trans ?_,?_⟩
  · refine trial_scan_exact r (by unfold outCap at hp; omega) (of_not_not fun h => clean (.inl h)) initialState hi hz ?_ j
    intro g _
    exact h0 _ (by unfold JointScan.slot JointScan.base regs; omega)
  · intro k hk g hg
    have hg' := lt_of_lt_of_le hg (groups_le _)
    have h : 2^32 ≤ JointScan.slot k.val g + 4 ∧ JointScan.slot k.val g + 4 < base 2 := by
      unfold JointScan.slot JointScan.base; omega
    have hr : regs ≤ JointScan.slot k.val g + 4 := le_trans (by decide) h.1
    exact (f _ h.1 (lt_trans h.2 (by decide))).trans
      ((scan_frame I initialState hi hz (by decide : 2 < 3) ⟨hr,.inl h.2⟩).trans (h0 _ hr))

variable {c : Digest} {π : Proof} {L : Log} {r : Reader c π L} {e : BEEP.Execution}
  {k : Fin 3}

structure TrialLoaded14 (k : Fin 3) (r : Reader c π L) (e : BEEP.Execution)
    (u : Reader c π L) (root : Digest) (p : Array FE2) (M : Mem) : Prop where
  carry : trial_Carry k.val k.val r e M
  points : trial_Points k L M
  staged : Staged k u root M
  high : ∀ i < JointInput.highCount k, rdE2 M (highBase k+2*i) = highE p i

theorem TrialRead14 {j : Fin L.length} {p : Array FE2} {root : Digest}
    (bytes : JointInput.RootBytes k π root) (high : PolyLog.Source k π L p) (entry : TrialRoot (Machine.tree k) L root j)
    (bound : j.val < r.cutoff) (s : St) (inv : X.Inv s.M) (a : trial_Start k r e s.M) :
    let t := semXIR (crTape c π L) (Tagged.bitInputs k) s
    X.Inv t.M ∧ TrialLoaded14 k r e (prefixReader r j entry.successor) root p t.M ∧
      OutputFrame s.M t.M := by
  obtain ⟨hi,st,hp,f⟩ := Tagged.bitInputs_sem bytes high entry bound s inv (a.carry.roots k (by omega))
  have b : pLSlot < 2^32 ∧ JointScan.base k.val ≤ 2^33 ∧
      2^33 ≤ headerAddr k ∧ headerAddr k+5 ≤ challenge 0 0 ∧
      challenge 0 0 < RowFold.coeffBase ∧ RowFold.coeffBase ≤ Decoder.outputBase ∧
      Decoder.outputBase < 2^33+2^30 ∧ 2^33+2^30 ≤ highBase k ∧
      highBase k+2*JointInput.highCount k ≤ XB.mem6B ∧ regs ≤ 2^32 := by fin_cases k <;> decide
  have df : InitFrame s.M (semXIR (crTape c π L) (Tagged.bitInputs k) s).M :=
    fun z lo up => f z (by omega) (.inl (by omega)) (.inl (by omega))
  refine ⟨hi,⟨a.carry.keep (by omega) le_rfl (size_sem ..) ?_,
    fun i => (Machine.Cascade.InitFrame.trial_points df k i).trans (a.points i),st,hp⟩,?_⟩
  · intro z hz
    have hr := (hz.bounds k.isLt.le k.isLt.le).1
    have eq : headerAddr 0 + 8*k.val = headerAddr k := by unfold headerAddr; simp
    unfold trial_Held at hz
    exact f z hr (by omega) (by omega)
  · intro z hl hu
    exact f z (by omega) (.inr (by omega)) (.inl (by omega))

end Packed674.Columns14.Input
end
/-! ## Layers -/

section
namespace Packed674.Columns14.Input
open RecursionFast Lvm.FS Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Machine Machine.Cascade
open RowFold (Challenges)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 20000
set_option linter.constructorNameAsVariable false


variable {c : Digest} {π : Proof} {L : Log} {r u : Reader c π L} {e : BEEP.Execution}
  {k : Fin 3} {root : Digest} {cs : Array (FE2 × FE2)} {P : E2[X]}
  {T : Tup E2 4} {x : JointDomain.Position k → Word}

def TrialBeforeEmit : XIR :=
  let loadRows := indexedIngest (trial_ingest (stagedSetup (Tagged.bitPrepare (.seq setLimits SharedChain.stage))))
  .seq (Machine.trial_level 2 (loadRows 2)) (.seq (Machine.trial_level 1 (loadRows 1)) (Machine.trial_level 0 (loadRows 0)))

def TrialBody14 (k : Fin 3) := XIR.seq (Tagged.bitInputs k) (.seq (rebuild k) (trial_decodeLayer k))
def TrialNext14 (k : Fin 3) := XIR.seq (JointScan.scan k.val) (TrialBody14 k)
def TrialLayers14 := XIR.seq (TrialBody14 2) (.seq (TrialNext14 1) (TrialNext14 0))

/-- The layer reads only its own root prefix. The following layer's
coefficients still occupy the shared output region until reconstruction. -/
def TrialLayerFacts (π : Proof) (L : Log) (k : Fin 3) (b : BEEP.Block) (p : Array FE2)
    (P : E2[X]) (T : Tup E2 4) : Prop :=
  ∃ j : Fin L.length, ∃ root x, JointInput.RootBytes k π root ∧ PolyLog.Source k π L p ∧
    TrialRoot (tree k) L root j ∧ TrialMatches k L (L.take (j.val+1)) root b.challenges P T x

theorem TrialLayerFacts.degree {b : BEEP.Block} {p : Array FE2} (h : TrialLayerFacts π L k b p P T) :
    DegLE (Recovery.degree k) T := by
  obtain ⟨_,_,_,_,_,_,m⟩ := h
  exact m.degree

theorem TrialMatches.after {s t : St} {p : Array FE2}
    (h : TrialMatches k L (L.take u.cutoff) root cs P T x)
    (a : TrialLoaded14 k r e u root p s.M)
    (inv : X.Inv t.M) (sz : t.M.size = s.M.size) (tb : Tables k cs P t.M)
    (fr : ∀ z, regs ≤ z → (z < RowFold.coeffBase ∨ 2^33+2^30 ≤ z) → rd t.M z = rd s.M z) :
    let w := semXIR (crTape c π L) (trial_decodeLayer k) t
    X.Inv w.M ∧ DecodedAt k T w.M ∧ trial_Carry k.val k.val r e w.M := by
  have far : 2^33+2^30 ≤ XB.mem6B := by decide
  have st := a.staged.keep sz fun z hr ha => fr z hr (by omega)
  have f : InitFrame s.M t.M := fun z hl hu =>
    fr z (le_trans (by decide) hl) (.inl (lt_of_lt_of_le hu (by decide)))
  have carry : trial_Carry k.val k.val r e t.M := a.carry.keep le_rfl le_rfl sz fun z hz => by
    obtain ⟨hr,ha,_⟩ := hz.bounds k.isLt.le k.isLt.le
    exact fr z hr (by omega)

  obtain ⟨ok,frame,atMem⟩ := h.decode t inv st (fun j => (Machine.Cascade.InitFrame.trial_points f k j).trans (a.points j)) tb
  exact ⟨ok,atMem,carry.retain (size_sem ..) frame⟩

theorem TrialLast14 (cut : r.cutoff = L.length-1)
    (h : TrialLayerFacts π L 2 e.last e.poly (BEEP.terminalPoly (terminalPad e.poly 101)) T)
    (s : St) (inv : X.Inv s.M) (a : trial_Start 2 r e s.M) :
    let t := semXIR (crTape c π L) (TrialBody14 2) s
    X.Inv t.M ∧ DecodedAt 2 T t.M ∧ trial_Carry 2 2 r e t.M := by
  obtain ⟨j,root,x,bytes,high,entry,matched⟩ := h
  have bound : j.val < r.cutoff := by have := entry.successor; omega
  let I := crTape c π L
  let v := semXIR I (Tagged.bitInputs 2) s
  let y := semXIR I (build 2) v
  obtain ⟨ix,loaded,_⟩ := TrialRead14 bytes high entry bound s inv a
  obtain ⟨iy,tb,fr⟩ := rebuild_last e.last e.poly I v ix loaded.carry.mem loaded.carry.last loaded.high
  have hr : rebuild 2 = build 2 := rfl
  simp only [TrialBody14,semXIR_seq,hr]
  exact TrialMatches.after (s := v) (t := y) matched loaded iy (size_sem ..) tb
    (fun z hz h => fr z hz (by omega))

theorem TrialEarly14 {l : Fin 3} (next : k.val+1 = l.val) (cut : r.cutoff = L.length-1)
    (block : BEEP.Early) (prev : Tup E2 4)
    (h : TrialLayerFacts π L k block.block block.tail (full (shift k) (interleaved l prev) block.tail) T)
    (ch : ∀ M, trial_Carry k.val k.val r e M → Challenges k block.block.challenges M)
    (s : St) (inv : X.Inv s.M) (a : trial_Carry l.val l.val r e s.M)
    (deg : DegLE (Recovery.degree l) prev) (atMem : DecodedAt l prev s.M) (hp : π.size < 2^64) :
    let t := semXIR (crTape c π L) (TrialNext14 k) s
    X.Inv t.M ∧ DecodedAt k T t.M ∧ trial_Carry k.val k.val r e t.M := by
  obtain ⟨j,root,coords,bytes,high,entry,matched⟩ := h
  have bound : j.val < r.cutoff := by have := entry.successor; omega
  let I := crTape c π L
  let x := semXIR I (JointScan.scan k.val) s
  let y := semXIR I (Tagged.bitInputs k) x
  let z := semXIR I (.seq (lower l) (build k)) y
  have arr : trial_Carry (k.val+1) (k.val+1) r e s.M := by rw [next]; exact a
  obtain ⟨ix,st,fx⟩ := trial_scan_layer k s inv hp arr
  obtain ⟨iy,loaded,fy⟩ := TrialRead14 bytes high entry bound x ix st
  obtain ⟨iz,tb,fr⟩ := rebuild_after_lower k l next block.block block.tail prev I y iy loaded.carry.mem deg
    (fy.decoded (fx.decoded atMem)) (ch _ loaded.carry) loaded.high
  have hr : rebuild k = .seq (lower l) (build k) := by
    fin_cases k <;> fin_cases l <;> first | rfl | (revert next; decide)
  simp only [TrialNext14,TrialBody14,semXIR_seq,hr]
  exact TrialMatches.after (s := y) (t := z) matched loaded iz (size_sem ..) tb fr

structure TrialFacts (c : Digest) (π : Proof) (L : Log) (e : BEEP.Execution) (T₀ T₁ T₂ : Tup E2 4) : Prop where
  history : TrialCaptured c π L e
  last : TrialLayerFacts π L 2 e.last e.poly (BEEP.terminalPoly (terminalPad e.poly 101)) T₂
  middle : TrialLayerFacts π L 1 e.middle.block e.middle.tail
    (full (shift 1) (interleaved 2 T₂) e.middle.tail) T₁
  first : TrialLayerFacts π L 0 e.first.block e.first.tail
    (full (shift 0) (interleaved 1 T₁) e.first.tail) T₀

attribute [local irreducible] semXIR SharedChain.stage setLimits logIndex trial_decodeLayer
  Tagged.bitInputs rebuild JointScan.scan Decoder.columns trial_load

theorem TrialBeforeEmit_layers_of_seq (run : XIR → St → St)
    (seq : ∀ a b s, run (.seq a b) s = run b (run a s)) (s : St) :
    run TrialBeforeEmit s = run TrialLayers14 (run TrialInit14 (run (JointScan.scan 2) s)) := by
  simp only [TrialBeforeEmit,TrialLayers14,TrialNext14,TrialBody14,TrialInit14,Machine.trial_level,indexedIngest,trial_ingest,
    stagedSetup,Tagged.bitPrepare,trial_decodeLayer,seq,show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 2 by decide,↓reduceIte]
  rfl

theorem TrialBeforeEmit_layers (I : Array Word) (s : St) :
    semXIR I TrialBeforeEmit s = semXIR I TrialLayers14
      (semXIR I TrialInit14 (semXIR I (JointScan.scan 2) s)) :=
  TrialBeforeEmit_layers_of_seq (semXIR I) (semXIR_seq I) s

theorem TrialFacts.run {T₀ T₁ T₂ : Tup E2 4} (h : TrialFacts c π L e T₀ T₁ T₂)
    (len : 19638 ≤ π.size) (pos : 0 < L.length) (clean : ¬FullBad L) (dom : InDomFinal c π L) :
    let inp := extractorInput c π L
    let s := semXIR inp.toArray TrialBeforeEmit (initStFinal inp)
    X.Inv s.M ∧ DecodedAt 0 T₀ s.M := by
  obtain ⟨hp,hq,ht⟩ := dom
  have prep := TrialInit14_scan c π L hp hq ht len clean pos h.history
  change X.Inv (semXIR (crTape c π L) TrialBeforeEmit (initStFinal (extractorInput c π L))).M ∧ DecodedAt 0 T₀ (semXIR (crTape c π L) TrialBeforeEmit (initStFinal (extractorInput c π L))).M
  rw [TrialBeforeEmit_layers,TrialLayers14,semXIR_seq,semXIR_seq]
  dsimp only at prep
  generalize semXIR (crTape c π L) TrialInit14
    (semXIR (crTape c π L) (JointScan.scan 2) (initStFinal (extractorInput c π L))) = s at prep ⊢
  obtain ⟨inv,⟨r,cut,roots⟩,ch₀,ch₁,ch₂,points,clear⟩ := prep
  have ready : trial_Start 2 r e s.M :=
    ⟨⟨(roots 0).mem,fun i _ => roots i,clear,ch₀,ch₁,ch₂⟩,points⟩
  have cap : π.size < 2^64 := by unfold outCap at hp; omega
  obtain ⟨iv₂,d₂,c₂⟩ := TrialLast14 cut h.last s inv ready
  obtain ⟨iv₁,d₁,c₁⟩ := TrialEarly14 (k := 1) (l := 2) rfl cut e.middle T₂ h.middle
    (fun _ x => x.middle) _ iv₂ c₂ h.last.degree d₂ cap
  obtain ⟨iv₀,d₀,_⟩ := TrialEarly14 (k := 0) (l := 1) rfl cut e.first T₁ h.first
    (fun _ x => x.first) _ iv₁ c₁ h.middle.degree d₁ cap
  exact ⟨iv₀,d₀⟩

end
end Packed674.Columns14.Input
end
