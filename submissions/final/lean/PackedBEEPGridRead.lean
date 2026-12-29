import PackedBundle0356

-- The field-vector escape argument follows #901 BalancedProof7.
namespace Packed674.BEEP.Grid
open RecursionFast Lvm Lvm.FS Lvm.Replay LeanVM.Parameters Lvm6 Lvm6.Balanced Lvm6.V Finset
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.EndToEnd.Front
open Lvm6.Balanced.Adaptive (density)
open Packed674.Machine.Future (Draw)
open scoped NNReal ENNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 10000
noncomputable section

def simpleNV : NV → Prop
  | .rd _ _ | .draw _ => True
  | _ => False
def phaseEvent (raw : ByteArray) : NV → Ev
  | .rd o w => .read (eOfBytes (((Lvm.Replay.bl raw).drop o).take w))
  | .draw d => .sample (chalOf d)
  | _ => .grind 0
theorem reach_simple {α : Type} (P : VerifierProgram α) (raw : ByteArray)
    (out : α) (ns : List NV) (simple : ∀ n ∈ ns, simpleNV n)
    (h : List Ev) (Q : VerifierProgram α) (hr : P.Reach initial h) (atQ : P.after h = some Q)
    (rep : replayP Q (ns.map (NV.val raw)) = some (out,[])) :
    P.Reach initial (h ++ ns.map (phaseEvent raw)) ∧
    P.after (h ++ ns.map (phaseEvent raw)) = some (.ret out) := by
  induction ns generalizing h Q with
  | nil =>
    cases Q <;> simp only [List.map_nil,replayP,Option.some.injEq,Prod.mk.injEq,
      and_true,reduceCtorEq] at rep
    subst out
    simpa using And.intro hr atQ
  | cons n ns ih =>
    obtain ⟨hn,hs⟩ := List.forall_mem_cons.mp simple
    rw [List.map_cons,← List.singleton_append,← List.append_assoc]
    cases n with
    | rd o w =>
      cases Q <;> simp only [List.map_cons,NV.val,replayP,reduceCtorEq,Option.some.injEq,
        Prod.mk.injEq,List.cons_ne_nil,and_false] at rep
      exact ih hs _ _ (.read _ hr atQ) (by rw [VerifierProgram.after_append_single _ atQ]; simp only [phaseEvent,VerifierProgram.after]) rep
    | draw d =>
      cases Q <;> simp only [List.map_cons,NV.val,replayP,reduceCtorEq,Option.some.injEq,
        Prod.mk.injEq,List.cons_ne_nil,and_false] at rep
      exact ih hs _ _ (.sample _ hr atQ) (by rw [VerifierProgram.after_append_single _ atQ]; simp only [phaseEvent,VerifierProgram.after]) rep
    | _ => exact False.elim hn
variable {α : Type} {P : VerifierProgram α} {pre : List Ev → Prop}
    {post : α → List Ev → Prop} (S : Spec P pre post Params17BS.εIB_enn 0 0)

private theorem phase_read_head {h tail : List Ev} {x : E}
    (valid : P.after (h ++ (Ev.read x :: tail)) ≠ none) :
    ∃ k, P.after h = some (.read k) := by
  rw [VerifierProgram.after_append] at valid
  cases he : P.after h with
  | none =>
    rw [he] at valid
    exact (valid rfl).elim
  | some q =>
    rw [he,Option.bind_some] at valid
    cases q <;> first | exact ⟨_,rfl⟩ | exact (valid rfl).elim

/-- After the first read, carry doom itself through the remaining reads.
The final read is a move with zero grinding bits. -/
private theorem phase_reads_aux (h : List Ev) (rs : List E) (ne : rs ≠ [])
    (hr : P.Reach initial h) (valid : P.after (h ++ rs.map Ev.read) ≠ none)
    (start : S.D initial h ∨ S.V initial h ≠ 1) :
    P.Reach initial (h ++ rs.map Ev.read) ∧ S.V initial (h ++ rs.map Ev.read) ≤ Params17BS.εIB_enn := by
  induction rs generalizing h with
  | nil => exact (ne rfl).elim
  | cons x xs ih =>
    rw [List.map_cons] at valid ⊢
    obtain ⟨k,hk⟩ := phase_read_head valid
    have doomed : S.D initial h := by
      rcases start with hd | hv
      · exact hd
      · by_contra hn
        exact hv (le_antisymm (S.le_one initial h) (S.moveEnd hr hk trivial hn))
    have reach : P.Reach initial (h ++ [Ev.read x]) := .read x hr hk
    have nextD := S.read x hr hk doomed
    cases xs with
    | nil =>
      have bound := S.bound reach (by simp) (by simp [EndsMove]) nextD
      exact ⟨reach,by simpa [grindBits] using bound⟩
    | cons y ys =>
      have step := ih (h ++ [Ev.read x]) (by simp) reach
        (by simpa only [List.append_assoc,List.singleton_append] using valid) (.inl nextD)
      simpa only [List.append_assoc,List.singleton_append] using step

theorem phase_reads (h : List Ev) (rs : List E) (ne : rs ≠ [])
    (hr : P.Reach initial h) (valid : P.after (h ++ rs.map Ev.read) ≠ none)
    (low : S.V initial h ≠ 1) :
    P.Reach initial (h ++ rs.map Ev.read) ∧ S.V initial (h ++ rs.map Ev.read) ≤ Params17BS.εIB_enn :=
  phase_reads_aux S h rs ne hr valid (.inr low)
theorem phase_defined {h t : List Ev} (he : P.after (h ++ t) ≠ none) :
    P.after h ≠ none := by
  intro hn
  apply he
  rw [VerifierProgram.after_append,hn,Option.bind_none]

theorem samples_reachable (h : List Ev) (xs : List E) (hr : P.Reach initial h)
    (valid : P.after (h ++ xs.map Ev.sample) ≠ none) :
    P.Reach initial (h ++ xs.map Ev.sample) := by
  induction xs generalizing h with
  | nil => simpa
  | cons x xs ih =>
    rw [List.map_cons,← List.singleton_append,← List.append_assoc] at valid ⊢
    apply ih _ _ valid
    have head := phase_defined valid
    rw [VerifierProgram.after_append] at head
    cases he : P.after h with
    | none => simp [he] at head
    | some q =>
      cases q <;> first | exact .sample x hr he | simp [he,VerifierProgram.after] at head

end
end Packed674.BEEP.Grid
