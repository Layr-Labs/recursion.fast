import OpeningTrace76Past
import OpeningTrace76RowsTrack
namespace Trial.Entry.Opening.Trace.Route
open RecursionFast Lvm Lvm.FS Lvm6 Lvm6.V Packed674 BEEP
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open BEEP.Grid
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 40000
noncomputable section
variable {L t : Log} {stmt : Digest} {pi : Proof} {p : PrefixData} {s : Initial.Data}
private theorem pending_length {w : ByteArray} {ds : Array Digest} {last : Digest}
    (h : ¬ w.size < Initial.table+3) (eq : s = Initial.build w ds last) :
    s.pending.size = 112 := by
  subst s
  change (Initial.targets w).size = 112
  rw [Initial.targets,ByteArray.size_extract]
  unfold Initial.table at h
  omega
theorem prior_grid (hp : Initial.recover stmt pi L = some (p,s)) :
    s.pending.size = 112 ∧ ∃ t, t.length = 37 ∧ Prior76 L s.state t := by
  obtain ⟨_,_,_,sz⟩ := recovered_anchor hp
  obtain ⟨_,_,_,_,eq,_⟩ := recovered_seed hp
  obtain ⟨t,n,tr,_⟩ := first_track hp
  exact ⟨pending_length sz eq,t,n,fun buf h => tr.atQuery (buf := buf) h⟩
theorem fixed_overlay (X : Coordinates) (poly : DrawPoly) {base : Machine.Dispatch}
    {test : List Ev → Nat → Machine.Test} (n : t.length = 37)
    (fixed : Fixed76 base test L t privateGroups [] (Transcript.start s)) :
    Fixed76 (overlay X poly base) test L t privateGroups [] (Transcript.start s) := by
  intro more y pre tail eq hist head lt aligned
  have h := fixed more y pre tail eq hist head lt aligned
  rw [privateDraws] at lt
  have first : (more.reverse ++ t).length < drawIndex .first := by
    rw [List.length_append,List.length_reverse,n]
    have e : 157 ≤ drawIndex .first := by decide +kernel
    omega
  have ⟨a,b⟩ := order
  have n₀ := first.ne
  have n₁ := (first.trans a).ne
  have n₂ := ((first.trans a).trans b).ne
  simp only [overlay,n₀,n₁,n₂,↓reduceIte,ite_self]
  exact h
end
end Trial.Entry.Opening.Trace.Route
