import RowsWide26
set_option maxHeartbeats 6500000
set_option maxRecDepth 120000
set_option autoImplicit false
namespace Wide.Priced
open Lvm6 Lvm.FS RecursionFast Lvm.X Lvm.Nb Lvm6.FD LeanVM.Parameters
open LeanVM.Protocol.Compile (Ev commits)
open Lvm6.XB Lvm6.X Wide.Front
open Lvm6.Subfield32.Deployed.B26

theorem opsLength :
    srcsBwide.length = NDB + opsDB.length ∧ 0 < opsDB.length := by
  rw [srcsBwide, length_srcsOp]
  decide +kernel

theorem firstOp {h : List Ev} {cl : StackClaim6} {n : ℕ}
    (hlen : srcsBwide.length = h.length) (hw : (whirPB cl).after (h.drop n) = some (.ret true)) : n = NDB := by
  have h1 := after_length _ (whirPB_follows_opsDB cl) hw
  rw [List.length_drop] at h1
  obtain ⟨h2, h3⟩ := opsLength
  omega

theorem descentSound (I : Array Word) (s : St) {h : List Ev} {cl : StackClaim6}
    (hlen : srcsBwide.length = h.length)
    (hp : IDB.pinned h) (hma : cl.Multiaffine 23)
    (ht : ∀ q ∈ IDB.ball h, cl.Holds 23 q → q ∈ IDB.cands h)
    (hgw : GWB cl h)
    (hinv : Inv (semXIR I fillIRBCwide s).M) (hout : (semXIR I fillIRBCwide s).o = #[])
    (hsz : 2 ^ 35 ≤ s.M.size)
    (hrows : RowsWide (semXIR I fillIRBCwide s).M h)
    (hs : ∀ n dst, (n, dst) ∈ Lvm6.Subfield32.XB.reqsB →
      ∀ cc, h[n]? = some (Ev.sample cc) → rdE2 (semXIR I fillIRBCwide s).M dst = e2OfE cc)
    (hr : ∀ n dst, (n, dst) ∈ Lvm6.Subfield32.XB.reqsB →
      ∀ x, h[n]? = some (Ev.read x) → rdE2 (semXIR I fillIRBCwide s).M dst = e2OfE x) :
    Inv (semXIR I descent s).M ∧ (semXIR I descent s).o = #[] ∧
      HeapHoldsB (semXIR I descent s).M (pick6 IDB h) := by
  obtain ⟨n, -, h1, hsem⟩ := hgw
  rw [firstOp hlen h1] at hsem
  have hsz' : 2 ^ 35 ≤ (semXIR I fillIRBCwide s).M.size := by rw [size_sem]; exact hsz
  have hMach := mach_ofB I FDep Lvm6.XGB.cellsOK _ hinv hsz' _ _
    (frontHeapB hrows (frontSeg_ofB hs hr))
  obtain ⟨U, hU, hA, hW, hRep, hI, hO⟩ := chainDB I (wideLv FDep) 92 bound _ cl hma _ _ hsem hMach
  obtain ⟨y1, y2, y3⟩ := finOutB FDep I _ U hRep hI (hO.trans hout)
    (by rw [lvRun_size]; exact hsz')
  rw [pick6_eq_decDB hp ht ⟨hU, hA, hW⟩]
  simp only [descent, semXIR_seq, actualLevel]
  exact ⟨y1, y2, y3⟩

end Wide.Priced
