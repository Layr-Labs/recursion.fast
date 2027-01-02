import OpeningTrace76Security
import OpeningTrace76Average
namespace Packed674.Opening76Domain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm6 Lvm6.V Lvm6.Balanced Table BEEP
open _root_.Trial.Entry _root_.Trial.Entry.Opening _root_.Trial.Entry.Opening.Trace
open _root_.Trial.Entry.Opening.Trace.Route
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Machine (Test)
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
attribute [local irreducible] keys maskLimit
abbrev GridSource := Coordinates → Log → ByteArray → Log → List Ev → Nat → Ordinary
private theorem parse_ok (test : List Ev → Nat → Ordinary) :
    ∀ (gs : List Grid.Group) (h : List Ev) (k : Nat) (xs : Log) (q : ByteArray),
      let t := Grid.parse (fun es n => (test es n).val) gs h k xs q
      t.excess = 0 ∧ ∀ a, Away (t.run a)
  | [], _, _, _, _ => skip.property
  | (_,n)::gs, h,k,xs,q => by
      unfold Grid.parse
      dsimp only
      split
      · exact (test _ _).property
      · exact parse_ok test gs _ _ _ _
def gridEvent (test : List Ev → Nat → Ordinary) (hist : Log) (q : ByteArray) : Ordinary :=
  ⟨_,parse_ok test Grid.privateGroups [] 144 (hist.reverse.drop 37) q⟩
def frontEvents (vk : Digest) (t : DynamicMatrix.Template) (grid : GridSource)
    (rest : Events) : Events := fun u i pre q hist =>
  if hist.length = 37+gridSpan then FirstBatch.test vk t (points u) pre q hist
  else if 37 ≤ hist.length ∧ hist.length < 37+gridSpan then
    gridEvent (grid (points u) pre q hist) hist q
  else rest u i pre q hist
theorem aligned {q : ByteArray} (size : q.size % 8 = 0) : Opening76Bank.classify q = none := by
  by_contra h
  rcases merkle_size h with e|e|e <;> rw [e] at size <;> omega
variable {vk : Digest} {t : DynamicMatrix.Template} {grid : GridSource} {rest : Events}
    {u : Assignment keys} {i : Fin (maskLimit u)} {pre : Log} {q : ByteArray} {hist : Log}
theorem firstBatch_fixed (n : hist.length = 37+gridSpan) (hq : q.size = 88) :
    base (frontEvents vk t grid rest) u i pre q hist =
      (FirstBatch.test vk t (points u) pre q hist).val := by
  rw [base,ite_eq_left (aligned (by rw [hq])),frontEvents,ite_eq_left n]
theorem grid_fixed {L : Log} {s : Initial.Data} {test : List Ev → Nat → Test}
    (len : hist.length = 37) (sz : s.pending.size = 112)
    (ok : ∀ (more : Log) (q : ByteArray) (pre tail : Log),
      L = pre ++ tail → Route.History pre q (more.reverse ++ hist) →
      (∃ b : ByteArray, (more.headD (q,default)).1 = digestBytes s.state ++ (s.pending ++ b)) →
      more.length < gridSpan →
      (fun es n => (grid (points u) pre q (more.reverse ++ hist) es n).val) = test) :
    Grid.Fixed76 (base (frontEvents vk t grid rest) u i) test L hist Grid.privateGroups []
      (Transcript.start s) := by
  intro more y pre tail eq prior head lt even
  have count : (Grid.privateGroups.map Grid.width).sum = gridSpan := by decide +kernel
  rw [count] at lt
  have n : (more.reverse ++ hist).length = more.length + 37 := by simp only [List.length_append,List.length_reverse,len]
  have drop : (more.reverse ++ hist).reverse.drop 37 = more := by
    rw [List.reverse_append,List.reverse_reverse]
    exact (show hist.reverse.length = 37 from List.length_reverse.trans len) ▸ List.drop_left
  rw [base,ite_eq_left (aligned even),frontEvents,ite_eq_right (by omega),ite_eq_left (by omega)]
  change Grid.parse _ Grid.privateGroups [] 144 _ y = Grid.parse test _ _ (32+s.pending.size) more y
  rw [drop,ok more y pre tail eq prior head lt,sz]
end
end Packed674.Opening76Domain
