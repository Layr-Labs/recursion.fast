import Log76
namespace Trial.Entry
open RecursionFast Lvm Lvm6.Inner4Ary
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 512
def firstAnswer (L : Log) (q : ByteArray) : Option Digest :=
  (L.find? (fun e => decide (e.1 = q))).map Prod.snd
def follow (L : Log) : Nat → Nat → Option (List Nat)
  | 0, x => some [x]
  | n+1, x => do
    let d ← firstAnswer L (bytes 32 x)
    return x :: (← follow L n (number ⟨d.toArray⟩))
theorem follow_exact {L : Log} (x : Nat) (ds : List Digest)
    (h : ∀ e ∈ links x ds, recorded L e.1 e.2) :
    follow L ds.length x = some (expanded x ds) := by
  induction ds generalizing x with
  | nil => rfl
  | cons d ds ih =>
    have hd : firstAnswer L (bytes 32 x) = some d := by
      unfold firstAnswer
      have e : recorded L (bytes 32 x) d := h _ (List.mem_cons_self ..)
      rw [show L.find? (fun e => decide (e.1 = bytes 32 x)) = _ from e]
      rfl
    have ht := ih (number ⟨d.toArray⟩) (fun e he => h e (List.mem_cons_of_mem _ he))
    rw [List.length_cons,follow,hd]
    change (follow L ds.length (number ⟨d.toArray⟩)).bind (fun ys => some (x :: ys)) = _
    rw [ht]
    rfl
structure PrefixData where
  left : Array Nat
  right : Array Nat
  state : Digest
def recoverPrefix (b : Bool) (c : Digest) (pi : Proof) (L : Log) : Option PrefixData := do
  let w := pi.extract (pi.size - 59) pi.size
  guard (w.size = 59 ∧ number w < 2^472)
  let p := unpack 20 20 (number w)
  let x ← follow L 6 p.1
  let y ← follow L 3 p.2
  let d ← firstAnswer L ⟨q0Inner4.toArray⟩
  let st ← firstAnswer L (digestBytes d ++ boundSeed b c w x.toArray y.toArray)
  return ⟨x.toArray,y.toArray,st⟩
private theorem found {L : Log} {q : ByteArray} {d : Digest} (h : recorded L q d) :
    firstAnswer L q = some d := by
  unfold recorded at h
  simp [firstAnswer,h]
theorem recoverPrefix_complete {b : Bool} {r : Reader} {vk c : Digest} {pi : Proof} {L : Log}
    (ok : (terminal b r vk c pi).runLog L = some true) :
    ∃ t, recoverPrefix b c pi L = some t ∧
      t.left.size = 7 ∧ t.right.size = 4 ∧
      (r vk c (pi.extract 0 (pi.size-59)) t.left t.right t.state).runLog L = some true := by
  obtain ⟨sz,lt,x,y,d,st,hx,hy,both,hd,hs,last⟩ := terminal_log ok
  let p := unpack 20 20 (number (pi.extract (pi.size-59) pi.size))
  have a := follow_exact (L := L) p.1 x (fun e he => both e (List.mem_append_left _ he))
  have z := follow_exact (L := L) p.2 y (fun e he => both e (List.mem_append_right _ he))
  rw [hx] at a
  rw [hy] at z
  refine ⟨⟨(expanded p.1 x).toArray,(expanded p.2 y).toArray,st⟩, ?_, ?_, ?_, last⟩
  · unfold recoverPrefix
    dsimp only [p] at a z ⊢
    simp only [guard,ite_eq_left (And.intro sz lt)]
    simp [a,z,found hd,found hs]
  · simp [expanded,hx]
  · simp [expanded,hy]
end Trial.Entry
