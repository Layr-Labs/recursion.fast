import BitLabels
namespace Trial.Entry
open RecursionFast Lvm Lvm6.Inner4Ary
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 512
def recorded (L : Log) (q : ByteArray) (d : Digest) :=
  L.find? (fun e => decide (e.1 = q)) = some (q,d)
private theorem next {α : Type} {q : ByteArray} {L : Log} {f : Digest → OProg α} {v : α}
    (h : (OProg.query q f).runLog L = some v) :
    ∃ d, recorded L q d ∧ (f d).runLog L = some v := by
  rw [OProg.runLog] at h
  cases e : L.find? (fun x => decide (x.1 = q)) with
  | none => simp [e] at h
  | some p =>
    obtain ⟨x,d⟩ := p
    have eq : x = q := by simpa using List.find?_some e
    subst x
    exact ⟨d,e,by simpa [e] using h⟩
private theorem chain_log {L : Log} (x n : Nat) (k : List Nat → OProg Bool)
    (ok : ((chain n x).bind k).runLog L = some true) :
    ∃ ds, ds.length = n ∧ (∀ e ∈ links x ds, recorded L e.1 e.2) ∧
      (k (expanded x ds)).runLog L = some true := by
  induction n generalizing x k with
  | zero => exact ⟨[],rfl,by simp [links],ok⟩
  | succ n ih =>
    rw [chain,OProg.bind] at ok
    obtain ⟨d,hd,h⟩ := next ok
    rw [OProg.bind_assoc] at h
    obtain ⟨ds,len,rec',tail⟩ := ih _ (fun ys => k (x::ys)) h
    refine ⟨d :: ds,by simp [len],?_,tail⟩
    intro e he
    rw [links,List.mem_cons] at he
    rcases he with rfl | he
    · exact hd
    · exact rec' _ he
theorem terminal_log {b : Bool} {r : Reader} {vk c : Digest} {pi : Proof} {L : Log}
    (ok : (terminal b r vk c pi).runLog L = some true) :
    let cut := pi.size - 59
    let w := pi.extract cut pi.size
    let p := unpack 20 20 (number w)
    w.size = 59 ∧ number w < 2^472 ∧
    ∃ (x y : List Digest) (d st : Digest),
      x.length = 6 ∧ y.length = 3 ∧
      (∀ e ∈ links p.1 x ++ links p.2 y, recorded L e.1 e.2) ∧
      recorded L ⟨q0Inner4.toArray⟩ d ∧ recorded L (digestBytes d ++ boundSeed b c w
        (expanded p.1 x).toArray (expanded p.2 y).toArray) st ∧
      (r vk c (pi.extract 0 cut) (expanded p.1 x).toArray
        (expanded p.2 y).toArray st).runLog L = some true := by
  dsimp only [terminal,Auth.disclosed,reveal] at ok
  split at ok
  · simp [OProg.bind,OProg.runLog] at ok
  rename_i valid
  simp only [Bool.or_eq_true,bne_iff_ne,decide_eq_true_eq,not_or,not_not,ge_iff_le,
    Nat.not_le] at valid
  rw [OProg.bind_assoc] at ok
  obtain ⟨x,hx,ax,rest⟩ := chain_log _ _ _ ok
  rw [OProg.bind_assoc] at rest
  obtain ⟨y,hy,ay,rest⟩ := chain_log _ _ _ rest
  simp only [OProg.bind] at rest
  obtain ⟨d,hd,rest⟩ := next rest
  obtain ⟨st,hs,last⟩ := next rest
  refine ⟨valid.1,valid.2,x,y,d,st,hx,hy,?_,hd,hs,budget_log _ _ _ last⟩
  intro e he
  exact (List.mem_append.mp he).elim (ax e) (ay e)
end Trial.Entry
