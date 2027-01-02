import OpeningTrace76GridHeader
namespace Trial.Entry.Opening.Trace.Route
open RecursionFast Lvm Lvm.FS Lvm.T Lvm6 Lvm6.Balanced Adaptive
open Packed674 Packed674.Wire BEEP Columns14.Reader Machine.Future
open LeanVM.Parameters LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Polynomial
open Machine (Dispatch frozenPrefix)
open Machine.Chain (digestAt queryAt samplesAt drawsAt absorbed)
open _root_.Trial.Entry.Opening.Trace.Auth
open Opening76Domain (Ordinary fields)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 9000
attribute [local irreducible] gridSpan Columns14.Internal.schedule
private def blank {n m : Nat} : State n m := ⟨0,0,0,fun _ => False⟩
variable {n : Nat} (D : Fin n ↪ E2) (d A : Nat)
def firstPulse  (a : Feed n 4) (q : ByteArray) (t : Log) : Fin 4 → Ordinary
  | 0 =>
    let f := a
    let r := roundData (.first) 0 f.2 q
    fields (n := 5) _ (First.loss0 D d A f.1 r)
      (First.cards D d A f.1 blank blank blank r).1
  | 1 =>
    let f := feed1 D (.first) d A a q t
    let r := roundData (.first) 1 f.2 q
    fields (n := 4) _ (First.loss1 D d A f.1 r)
      (First.cards D d A blank f.1 blank blank r).2.1
  | 2 =>
    let f := feed2 D (.first) d A a q t
    let r := roundData (.first) 2 f.2 q
    fields (n := 1) _ (First.loss2 D d A f.1 r)
      (First.cards D d A blank blank f.1 blank r).2.2.1
  | 3 =>
    let f := feed3 D (.first) d A a q t
    let r := roundData (.first) 3 f.2 q
    fields (n := 1) _ (First.loss3 D d A f.1 r)
      (First.cards D d A blank blank blank f.1 r).2.2.2
def laterPulse (k : Later.Stage) (a : Feed n 4) (q : ByteArray) (t : Log) : Fin 4 → Ordinary
  | 0 =>
    let f := a
    let r := roundData (Later.layer k) 0 f.2 q
    fields (n := 5) _ (Later.loss0 k D d A f.1 r)
      (Later.cards k D d A f.1 blank blank blank r).1
  | 1 =>
    let f := feed1 D (Later.layer k) d A a q t
    let r := roundData (Later.layer k) 1 f.2 q
    fields (n := 4) _ (Later.loss1 k D d A f.1 r)
      (Later.cards k D d A blank f.1 blank blank r).2.1
  | 2 =>
    let f := feed2 D (Later.layer k) d A a q t
    let r := roundData (Later.layer k) 2 f.2 q
    fields (n := 3) _ (Later.loss2 k D d A f.1 r)
      (Later.cards k D d A blank blank f.1 blank r).2.2.1
  | 3 =>
    let f := feed3 D (Later.layer k) d A a q t
    let r := roundData (Later.layer k) 3 f.2 q
    fields (n := 1) _ (Later.loss3 k D d A f.1 r)
      (Later.cards k D d A blank blank blank f.1 r).2.2.2
end
end Trial.Entry.Opening.Trace.Route
