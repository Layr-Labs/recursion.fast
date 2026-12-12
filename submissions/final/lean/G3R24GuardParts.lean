import G3R24GuardBridge
import G3RAssembly

set_option autoImplicit false
set_option maxRecDepth 5000

namespace Lvm6.V

open Lvm Lvm.Loop Lvm.Typed

/-- The cancellation fold and the two zero passes are precisely the deployed phi guard. -/
theorem phiChkG_parts (Q : Program) (lay : Lay) (P : PT) :
    phiChkG Q lay P = true ↔
      let ka := rowsKG Q lay
      let ks := ka.map (·.2)
      let ix := mkIx ka
      let st := P.foldG (stepK ks ix) ⟨true, ka.map (·.1), []⟩
      let sa := st.side.toArray
      P.okBG = true ∧ st.ok = true ∧
        (zpassK ks ix st.D).all (· == 0) = true ∧
        (zpassF sa (mkIx sa) (sa.map (·.1))).all (· == 0) = true := by
  simp only [phiChkG, Bool.and_eq_true, and_assoc]

/-- Feed independently checked cancellation components to the parent's semantic theorem. -/
theorem phiOk_of_parts (Q : Program) (lay : Lay) (P : PT) (hLay : lay.Ok Q)
    (h : let ka := rowsKG Q lay
         let ks := ka.map (·.2)
         let ix := mkIx ka
         let st := P.foldG (stepK ks ix) ⟨true, ka.map (·.1), []⟩
         let sa := st.side.toArray
         P.okBG = true ∧ st.ok = true ∧
         (zpassK ks ix st.D).all (· == 0) = true ∧
         (zpassF sa (mkIx sa) (sa.map (·.1))).all (· == 0) = true) :
    PhiOk P.eval Q lay := by
  apply phiChk_ok hLay
  rw [← phiChkG_eq]
  exact (phiChkG_parts Q lay P).2 h

end Lvm6.V

namespace Lvm6.Node.T24

open Lvm Lvm.Typed Lvm.Loop.Build Lvm6.BF Lvm6.Node.Dep Lvm6.V.T24N

/-- At the actual layout constructor the candidate-derived pointer supplies the deployed BITS rows. -/
theorem deployedBitsCheck24 (p : LayData.LayP) :
    bitsAuxInB24 (layOfP24 p) =
      pairsB ((layOfP24 p).aux.drop powAns24.length)
        (bitsRowsS24 (Lvm6.Q.qsig6 sigI sigIl sbC
          ((⟨nK, 0⟩ : Ptr).adv ((preSB24 (layOfP24 p)) ⟨nK, 0⟩).2)).1) :=
  bitsAuxInB24_eq (layOfP24 p)

#print axioms Lvm6.V.phiOk_of_parts
#print axioms deployedBitsCheck24

end Lvm6.Node.T24
