import SmallCapsResumeReady

set_option autoImplicit false
set_option maxRecDepth 1800

namespace Multiproof.SmallCaps

open RecursionFast Lvm Lvm.X Lvm.T Lvm.FS Lvm6 Lvm6.X Lvm6.Whir Lvm6.Cert
open LeanVM.Protocol.Compile (Ev)

attribute [local irreducible] semXIR

theorem descend_from_ready_front {Φ : Phases} (hPF : PhasesFollow Φ P17)
    (hw : Φ.whir = whirAt Whir.whirP)
    {SGood TGood : Hdr → Stack → Prop} {vk c : Digest} {p raw : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (ex : (schemeOf (prog6 Φ) P17 vk).Ex (fun _ x h => (x,h)) c raw L = some (x,h))
    (hs : raw.size = 176496) (good : G6 SGood TGood x h)
    (F : XIR) (s : St) (empty : s.o = #[]) (room : mem6 ≤ s.M.size)
    (ready :
      let I := (extractorInput c p L).toArray
      let front := semXIR I F s
      Inv front.M ∧ front.o = s.o ∧ FrontReady front.M raw L) :
    let I := (extractorInput c p L).toArray
    let front := semXIR I F s
    let filled := semXIR I layeredFill front
    Descended (semXIR I descentBody filled) h := by
  let I := (extractorInput c p L).toArray
  let front := semXIR I F s
  have remaining : mem6 ≤ front.M.size := by
    change mem6 ≤ (semXIR I F s).M.size
    rw [size_sem I F s]
    exact room
  exact resume_ready hPF hw (p := p) ex hs good front ready.1 (ready.2.1.trans empty) ready.2.2 remaining

theorem layeredDescends {Φ : Phases} (hPF : PhasesFollow Φ P17)
    (hw : Φ.whir = whirAt Whir.whirP)
    {SGood TGood : Hdr → Stack → Prop} {vk c : Digest} {p raw : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (ex : (schemeOf (prog6 Φ) P17 vk).Ex (fun _ x h => (x,h)) c raw L = some (x,h))
    (input : RawOf p raw)
    (ck : p.size = packedBytes → fmAns (fsQ6 P17 raw) zeroDL L ckChain = some (ckOf p))
    (hq : ∀ e ∈ L, e.1.size < 2^64) (ht : (extractorInput c p L).length ≤ 2^64)
    (noBad : ¬ Lvm.FS.Bad L) (good : G6 SGood TGood x h)
    (s : St) (inv : Inv s.M) (empty : s.o = #[]) (room : bX6+L.length+L.length ≤ s.M.size)
    (sel : rd s.M rIsSz ≠ 0 ↔ p.size = packedBytes) :
    let I := (extractorInput c p L).toArray
    let front := semXIR I (.ite rIsSz compactFront fallbackFront) s
    let filled := semXIR I layeredFill front
    let after := semXIR I descentBody filled
    Descended after h :=
  descend_from_ready_front hPF hw (p := p) ex input.size good (.ite rIsSz compactFront fallbackFront)
    s empty ((show mem6 ≤ bX6+L.length+L.length by change 2147483648 ≤ 2147483648 + L.length + L.length; exact Nat.le_add_right_of_le (Nat.le_add_right _ _)).trans room)
    (frontOfRaw input c L ck s hq ht (notStateHit_of_notBad6 noBad) (Lvm.FS.Scheme.nodup_logical_of_not_bad noBad) inv room sel)

end Multiproof.SmallCaps
