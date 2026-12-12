import Subfield32LadderStages
import DPackBGeometry

namespace Lvm6.Subfield32.Deployed.PackB
open Lvm6.Whir
open Lvm6.Subfield32.Deployed

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound
  LeanVM.Protocol.Whir.AffineCombiner VerifierProgram

noncomputable def marker : Rnd E2 := ⟨0,0,0,0,Y,0⟩

/-- Keep the old six-coefficient high part, with a five-round suffix and the
packed word as its first word. The old query code gets the deterministic fold
in front of the five fresh affine challenges. -/
noncomputable def mid : MidLv E2 Lvm6.Subfield32.Deployed.WtE (2^23) 5 (2^22) 4 where
  L := Lvm6.Subfield32.Deployed.midB0L.L
  g := Lvm6.Subfield32.Deployed.midB0L.g
  gO := Lvm6.Subfield32.Deployed.midB0L.gO
  gQ := Lvm6.Subfield32.Deployed.midB0L.gQ
  ht := Lvm6.Subfield32.Deployed.midB0L.ht
  wd := Lvm6.Subfield32.Deployed.midB0L.wd
  i := Lvm6.Subfield32.Deployed.midB0L.i
  t₀ := 2
  par := Lvm6.Subfield32.Deployed.midB0L.par
  A' := Lvm6.Subfield32.Deployed.midB0L.A'
  vals := fun rs ↦ Lvm6.Subfield32.Deployed.midB0L.vals (marker::rs)
  wGlue := Lvm6.Subfield32.Deployed.midB0L.wGlue
  word := packed
  WOK := Lvm6.Subfield32.Deployed.wokE 17 5

noncomputable abbrev rest : Lad E2 Lvm6.Subfield32.Deployed.WtE (2^22) 4 := .mid Lvm6.Subfield32.Deployed.midB1 (.fin Lvm6.Subfield32.Deployed.finB)
noncomputable def shortLad : Lad E2 Lvm6.Subfield32.Deployed.WtE (2^23) 5 := .mid mid rest

/-- Reuse the admitted budgets and the unchanged two-level suffix.
The numeric start threshold is that of the original *second* affine fold. -/
theorem shortOK : LadOK chalE2Q Lvm6.Subfield32.Deployed.εW shortLad (1061674-5) := by
  have hbase : MidOK chalE2Q Lvm6.Subfield32.Deployed.εW Lvm6.Subfield32.Deployed.midB0L (1061674-6) rest.i rest.dom rest.d rest.WOK ∧
    LadOK chalE2Q Lvm6.Subfield32.Deployed.εW rest Lvm6.Subfield32.Deployed.midB0L.A' := Lvm6.Subfield32.Deployed.ladB_ok'
  obtain ⟨h,hr⟩ := hbase
  refine ⟨?_,hr⟩
  refine {
    hg:=h.hg, hgO:=h.hgO, hgQ:=h.hgQ
    hpar:=fun s h₁ h₂ ↦ h.hpar s (by change 2 ≤ s at h₁; change 1 ≤ s; omega) h₂
    he:=fun s h₁ h₂ ↦ h.he s (by change 2 ≤ s at h₁; change 1 ≤ s; omega) h₂
    heT:=fun s h₁ h₂ ↦ h.heT s (by change 2 ≤ s at h₁; change 1 ≤ s; omega) h₂
    hchain:=fun s h₁ h₂ ↦ h.hchain s (by change 2 ≤ s at h₁; change 1 ≤ s; omega) h₂
    ha:=fun _ ↦ by decide +kernel
    hstab:=?_, hread:=?_, hgap:=h.hgap, heO:=h.heO, heOT:=h.heOT, heQ:=h.heQ,
    heQT:=h.heQT, hi':=h.hi', hdom':=h.hdom', hd':=h.hd', hWH:=?_, hglue:=?_, den_wGlue:=?_
  }
  · intro cs c hcs
    exact congrArg (foldQ dom Y 0) (Lvm6.Subfield32.Deployed.wordE_append true 0 (0+6) 23 cs c hcs)
  · intro rs hst hLen ps rows hans hi
    exact h.hread (marker::rs) hst hLen ps rows hans hi
  · intro w hw rs hi
    change Lvm6.Subfield32.Deployed.denE _ _ _ = 0
    rw [Lvm6.Subfield32.Deployed.wFolds_fst,hw.1]
    change Lvm6.Subfield32.Deployed.denE 17 _ (fun _ ↦ Lvm6.Subfield32.Deployed.highF 17 6 hi) = 0
    simp [Lvm6.Subfield32.Deployed.denE, Lvm6.Subfield32.Deployed.lowMsgF_highF (by decide : 17 ≤ 64)]
  · intro w hw rs o
    exact Lvm6.Subfield32.Deployed.hglue_E (by decide : 0+4+13=16+1) w hw rs o
  · intro w hw rs o
    exact Lvm6.Subfield32.Deployed.den_wGlueE 16 6 23 13 4 22 6 35 5 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (wFolds Lvm6.Subfield32.Deployed.WtE 5 rs w) (by rw [Lvm6.Subfield32.Deployed.wFolds_fst]; exact hw.1) o

end Lvm6.Subfield32.Deployed.PackB
