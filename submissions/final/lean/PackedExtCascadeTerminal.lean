import PackedBundle0354


namespace Packed674.Machine.Cascade
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive.DensePruning BEEP LeanVM.Parameters
open Lvm6.Whir LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 16000
open Lvm6.Subfield32.Fast

variable {c : Digest} {π : Proof} {L : Log} {a : Packet}

def beforeFinish := XIR.seq (DomainLog.scan 2) (.seq initStage layers)

theorem beforeFinish_quiet : hasOut beforeFinish = false := by
  have quiet (k : Fin 3) : hasOut (nextLayer k) = false ∧ hasOut (body k) = false := by
    obtain ⟨sr,orr,_⟩ := restore_static k
    have load := (load_static probe restore k (probe_static k 0).1 sr orr).2.1
    simp only [nextLayer,body,decodeLayer,hasOut,(DomainLog.scan_static k.val).2.1,
      (stageInputs_static k 0).2.1,(rebuild_static k 0).2.1,load,(Decoder.columns_static k).2.2.1,
      Bool.or_self,and_self]
  simp only [beforeFinish,layers,initStage,hasOut,(DomainLog.scan_static 2).2.1,
    (index_static 0).2.1,(setLimits_static 0).2.1,chainStage_static.2.1,(quiet 2).2,
    (quiet 1).1,(quiet 0).1,Bool.or_self]

private theorem reassociate (I : Array Word) (s : St)
    (scan₂ scan₁ scan₀ index limits chain read₂ read₁ read₀ replay₂ replay₁ replay₀
      load₂ load₁ load₀ decode₂ decode₁ decode₀ out : XIR) :
    semXIR I
      (.seq (.seq scan₂ (.seq (.seq index (.seq (.seq (.seq (.seq limits chain) read₂) replay₂) load₂)) decode₂))
        (.seq (.seq scan₁ (.seq (.seq (.seq read₁ replay₁) load₁) decode₁))
          (.seq (.seq scan₀ (.seq (.seq (.seq read₀ replay₀) load₀) decode₀)) out))) s =
    semXIR I out (semXIR I
      (.seq scan₂ (.seq (.seq index (.seq limits chain))
        (.seq (.seq read₂ (.seq replay₂ (.seq load₂ decode₂)))
          (.seq (.seq scan₁ (.seq read₁ (.seq replay₁ (.seq load₁ decode₁))))
            (.seq scan₀ (.seq read₀ (.seq replay₀ (.seq load₀ decode₀)))))))) s) := by
  simp only [semXIR_seq]

theorem terminal_eq (I : Array Word) (s : St) :
    semXIR I (terminalProgram chainStage) s = semXIR I finish (semXIR I beforeFinish s) := by
  have i₁ : (1 : Fin 3) ≠ 2 := by decide
  have i₀ : (0 : Fin 3) ≠ 2 := by decide
  simp only [terminalProgram,indexed,pipeline,level,indexedIngest,ingest,stagedSetup,prepareInputs,
    ite_true,show (2 : Fin 3).val = 2 from rfl,ite_eq_right i₁,ite_eq_right i₀,beforeFinish,initStage,layers,nextLayer,body,
    decodeLayer]
  exact reassociate I s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem obtained {ρ : Proof} (h : a.Valid L ρ) (wire : PolyInput π ρ L) (hp : π.size ≤ 8*outCap)
    (hq : ∀ x ∈ L, x.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64)
    (T : Tup E2 4)
    (assign : ∀ r : Reader c π L, r.cutoff = L.length-1 →
      ∃ d j₀ j₁ j₂, Scheduled a r d j₀ j₁ j₂ ∧ d.message 0 a.exec.first.block = T) :
    let t := semXIR (crTape c π L) beforeFinish (initStFinal (extractorInput c π L))
    ∃ d : Inputs, d.message 0 a.exec.first.block = T ∧ Obtained d 0 a.start a.exec.first.block a.weight t := by
  rw [beforeFinish,semXIR_seq,semXIR_seq]
  obtain ⟨orig,exp,_,eq⟩ := wire.transport _ h.expanded
  have prep := initStage_scan c π a.front L hp hq ht
    ((by decide : 19638 ≤ 20728).trans wire.fits)
    h.clean exp eq h.hist
  dsimp only at prep ⊢
  generalize semXIR (crTape c π L) initStage
    (semXIR (crTape c π L) (DomainLog.scan 2) (initStFinal (extractorInput c π L))) = s at prep ⊢
  obtain ⟨inv,⟨r,cut,roots⟩,ch₀,ch₁,ch₂,points,clear⟩ := prep
  obtain ⟨d,j₀,j₁,j₂,sched,msg⟩ := assign r cut
  have ready : Start 2 r a.exec s.M :=
    ⟨⟨(roots 0).mem,fun i _ => roots i,clear,ch₀,ch₁,ch₂⟩,points⟩
  exact ⟨d,msg,sched.run h wire cut (by unfold outCap at hp; omega) s inv ready⟩

theorem finish_obtained {ρ : Proof} (h : a.Valid L ρ) (wire : PolyInput π ρ L) (s : St) (d : Inputs) (T : Tup E2 4)
    (got : Obtained d 0 a.start a.exec.first.block a.weight s)
    (msg : d.message 0 a.exec.first.block = T) (sz : XB.mem6B ≤ s.M.size) (empty : s.o = #[]) :
    decodeWit (semXIR (crTape c π L) finish s).o.toList =
      some (NodeB.witOfB (hdrView P17B (hdrBytesB a.front)) (stackOf (stackPacked T))) := by
  subst T
  obtain ⟨orig,exp,hdr,_⟩ := wire.transport _ h.expanded
  rw [←hdr]
  exact Front.output_witness (c := c) (L := L) exp s got.1 sz empty _ got.2.1 got.2.2.2

theorem output_witness {ρ : Proof} (h : a.Valid L ρ) (wire : PolyInput π ρ L) (hp : π.size ≤ 8*outCap)
    (hq : ∀ x ∈ L, x.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64)
    (T : Tup E2 4)
    (assign : ∀ r : Reader c π L, r.cutoff = L.length-1 →
      ∃ d j₀ j₁ j₂, Scheduled a r d j₀ j₁ j₂ ∧ d.message 0 a.exec.first.block = T) :
    decodeWit (semXIR (crTape c π L) (terminalProgram chainStage)
      (initStFinal (extractorInput c π L))).o.toList =
      some (NodeB.witOfB (hdrView P17B (hdrBytesB a.front)) (stackOf (stackPacked T))) := by
  have result := obtained h wire hp hq ht T assign
  have sz : XB.mem6B ≤ (semXIR (crTape c π L) beforeFinish (initStFinal (extractorInput c π L))).M.size := by
    rw [size_sem,initStFinal_size]; omega
  have empty : (semXIR (crTape c π L) beforeFinish (initStFinal (extractorInput c π L))).o = #[] := by
    rw [sem_o _ _ _ beforeFinish_quiet,initStFinal_o]
  rw [terminal_eq]
  generalize semXIR (crTape c π L) beforeFinish (initStFinal (extractorInput c π L)) = s at result sz empty ⊢
  obtain ⟨d,msg,got⟩ := result
  exact finish_obtained (c := c) h wire s d T got msg sz empty

end
end Packed674.Machine.Cascade
