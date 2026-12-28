import PrivateOutsideSupport
namespace Packed674.Columns14.Outside
open RecursionFast Lvm.FS Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Machine Machine.Cascade
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
open SharedChain
variable {L : Log} {pi : Proof} {c : Digest}

theorem replay_eq (n : Nat) (hn : n < 274) :
    fmAns (SharedChain.target (PrivateEntry.replayPrefix c pi)) zeroDL (short L c pi) n =
      fmAns (SharedChain.target (PrivateEntry.replayPrefix c pi)) zeroDL L n := by
  let T := SharedChain.target (PrivateEntry.replayPrefix c pi)
  have size (i : Nat) (s : Digest) : (T i s).size ≤ 2^20 := by
    unfold T SharedChain.target
    split
    · decide
    · obtain ⟨_,_,cap⟩ := span_valid i
      rw [ByteArray.size_append,show (digestBytes s).size = 32 from s.size_toArray,
        Machine.Chain.piece, ByteArray.size_extract]
      omega
  have retain (i : Nat) (hi : i < 274) (e : ByteArray × Digest) (sz : e.1.size ≤ 2^20)
      (ans : fmAns T zeroDL L i = some e.2) : keep (support L c pi) e = true := by
    refine decide_eq_true ⟨List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ ?_)),sz⟩
    exact List.mem_filterMap.mpr ⟨i,List.mem_range.mpr hi,ans⟩
  induction n with
  | zero =>
    rw [fmAns,fmAns]
    apply congrArg (Option.map Prod.snd)
    apply filtered_find
    intro e he
    have eq := List.find?_some he
    simp only [decide_eq_true_eq] at eq
    exact retain 0 hn e (by rw [eq]; exact size ..) (by rw [fmAns,he]; rfl)
  | succ n ih =>
    rw [fmAns,fmAns,ih (by omega)]
    cases a : fmAns (SharedChain.target (PrivateEntry.replayPrefix c pi)) zeroDL L n with
    | none => rfl
    | some s =>
      simp only [Option.bind]
      apply congrArg (Option.map Prod.snd)
      apply filtered_find
      intro e he
      have eq := List.find?_some he
      simp only [decide_eq_true_eq] at eq
      refine retain _ hn e (by rw [eq]; exact size ..) ?_
      unfold T
      rw [fmAns,a]
      simp only [Option.bind,he,Option.map_some]

theorem history {e : BEEP.Execution} (h : Input.TrialCaptured c pi L e) :
    Input.TrialCaptured c pi (short L c pi) e := by
  intro k
  refine ⟨(h k).1,fun j => ?_⟩
  obtain ⟨a,b,ha,hb,ea,eb⟩ := (h k).2 j
  have d : Machine.Chain.delta j.val ≤ 15 := by unfold Machine.Chain.delta; split <;> decide
  have top : startAt k ≤ 257 := by fin_cases k <;> decide
  exact ⟨a,b,(replay_eq (startAt k + Machine.Chain.delta j.val) (by omega)).trans ha,(replay_eq (startAt k + Machine.Chain.delta j.val+1) (by omega)).trans hb,ea,eb⟩

end Packed674.Columns14.Outside
