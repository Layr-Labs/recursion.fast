import G3RAssembly
import Lvm6WhirCommit
import Lvm6WhirGW

set_option autoImplicit false
set_option maxRecDepth 5000

namespace Lvm6.V.T24N

open RecursionFast LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word

noncomputable def iface24 (sh : Shape) : OpeningIface :=
  if openKeyAt T24.P17T24 sh = true then Whir.ID else Whir.Itriv

noncomputable def whirAt24 (sh : Shape) (cl : StackClaim6) : VerifierProgram Bool :=
  if openKeyAt T24.P17T24 sh = true then Whir.whirP cl else .fail

noncomputable def keyedPhases24 (inst : T24.Inst24) : Phases :=
  { phases24 inst with whir := whirAt24 }

theorem keyedProg24_eq (inst : T24.Inst24) (vk : Digest) (x : List UInt8) :
    prog6 (keyedPhases24 inst) T24.P17T24 vk x = prog6 (phases24 inst) T24.P17T24 vk x := by
  simp only [prog6, rest6, batchJ, keyedPhases24, whirAt24, openKeyAt_self, if_true] <;> rfl

theorem commitSpec24 : Stmt.commitSpec6 iface24 commit6 := by
  intro sh
  by_cases h : openKeyAt T24.P17T24 sh = true
  · have hk := openKeyAt_iff.mp h
    have hM : sh.M = 24 := hk.1
    have hg : (sh.lvl 0).gOod = 16 := by
      unfold Shape.lvl
      rw [hk.2.2.1]
      rfl
    have hp : commit6 sh = Whir.commitPD (sh.levs.getD 0 default).ht (sh.levs.getD 0 default).wd := by
      unfold commit6 Whir.commitPD
      rw [hM, hg]
    rw [iface24, if_pos h, hp, hM]
    exact ⟨Whir.commitSpecKey _ _⟩
  · rw [iface24, if_neg h]
    exact ⟨Whir.commitSpecTriv sh⟩

theorem openSpec24 : Stmt.openSpec6 iface24 whirAt24 := by
  intro sh cl hcl
  by_cases h : openKeyAt T24.P17T24 sh = true
  · have hM : sh.M = 24 := (openKeyAt_iff.mp h).1
    have hma : cl.Multiaffine 24 := hM ▸ hcl
    simp only [iface24, whirAt24, if_pos h]
    rw [hM]
    exact Whir.openSpecD cl (Whir.MA_w₀ cl hma)
  · simp only [iface24, whirAt24, if_neg h]
    exact ⟨Spec.fail⟩

theorem iface24_list (sh : Shape) : (iface24 sh).L₀ ≤ sh.L₀ := by
  unfold iface24
  split
  · rename_i h
    have hh := (openKeyAt_iff.mp h).2.2.2.2.2.2
    rw [hh]
    decide
  · exact Nat.zero_le _

abbrev openingGood24 (_ : Shape) (cl : StackClaim6) (h : List Ev) : Prop :=
  Whir.GWDc P17 cl h

theorem openingGood24_spec : Stmt.openGoodC openingGood24 whirAt24 := by
  intro sh cl
  by_cases h : openKeyAt T24.P17T24 sh = true
  · have hG := Whir.openGood_W1C P17 cl
    simpa only [openingGood24, whirAt24, if_pos h, whirAt, openKey_P17, if_true] using hG
  · simp only [whirAt24, if_neg h]
    exact ⟨Spec.fail⟩

end Lvm6.V.T24N
