import DPackBSynth

namespace Lvm6.Subfield32.Deployed.PackB
open Lvm6.Whir
open Lvm6.Subfield32.Deployed
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound
  LeanVM.Protocol.Whir.AffineCombiner VerifierProgram

private theorem replaceWord {n ℓ n' ℓ' a i' d' : ℕ} (M : MidLv E2 Lvm6.Subfield32.Deployed.WtE n ℓ n' ℓ')
    (dom' : Fin n' ↪ E2) (WOK' : Lvm6.Subfield32.Deployed.WtE.Wt (0+ℓ') → Prop)
    (w : List (ℕ × ℕ × Word) → Wd E2 n (0+ℓ))
    (v : List (Rnd E2) → List E2 → (Fin M.L.t → Fin n) → List (List K) → Fin M.L.t → E2)
    (h : MidOK chalE2 Lvm6.Subfield32.Deployed.εW M a i' dom' d' WOK')
    (hst : ∀ cs c, cs.length=M.i+1 → w (cs++[c])=w cs)
    (hr : ∀ rs h, (commits h).length=M.i+2 → ∀ ps rows,
      answer h M.i (List.ofFn fun k ↦ (ps k : ℕ))=some rows → ∀ hi, v rs hi ps rows =
        fun k ↦ foldsQ M.L.dom ℓ rs (w (commits h)) lane0 (ps k) - (M.L.hp hi lane0).eval (M.L.dom (ps k))) :
    MidOK chalE2 Lvm6.Subfield32.Deployed.εW {M with word:=w,vals:=v} a i' dom' d' WOK' :=
  {hg:=h.hg,hgO:=h.hgO,hgQ:=h.hgQ,hpar:=h.hpar,he:=h.he,heT:=h.heT,hchain:=h.hchain,ha:=h.ha,
   hstab:=hst,hread:=hr,hgap:=h.hgap,heO:=h.heO,heOT:=h.heOT,heQ:=h.heQ,heQT:=h.heQT,
   hi':=h.hi',hdom':=h.hdom',hd':=h.hd',hWH:=h.hWH,hglue:=h.hglue,den_wGlue:=h.den_wGlue}

set_option maxRecDepth 3000 in
theorem synOK : MidOK chalE2 Lvm6.Subfield32.Deployed.εW synMid (1056873-6) rest.i rest.dom rest.d rest.WOK := by
  have hbase : MidOK chalE2 Lvm6.Subfield32.Deployed.εW Lvm6.Subfield32.Deployed.midB0L (1056873-6) rest.i rest.dom rest.d rest.WOK ∧
      LadOK chalE2 Lvm6.Subfield32.Deployed.εW rest Lvm6.Subfield32.Deployed.midB0L.A' := Lvm6.Subfield32.Deployed.ladder_ok
  refine replaceWord Lvm6.Subfield32.Deployed.midB0L _ _ (fun cs ↦ synQ (packed cs)) (fun rs ↦ mid.vals rs.tail) hbase.1 ?_ ?_
  · intro cs c hcs
    exact congrArg (fun q ↦ synQ (foldQ dom Y 0 q)) (Lvm6.Subfield32.Deployed.wordE_append true 0 6 23 cs c hcs)
  · intro rs hst hlen ps rows hans hi
    have hp := shortOK.1.hread rs.tail hst hlen ps rows hans hi
    change mid.vals rs.tail hi ps rows = fun k ↦ foldsQ dom 5 rs.tail
      (foldQ dom _ _ (synQ (packed (commits hst)))) lane0 (ps k) - _
    rw [fold_syn]
    exact hp

end Lvm6.Subfield32.Deployed.PackB
