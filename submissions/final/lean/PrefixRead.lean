import PrivatePrefix

namespace Packed674.Columns14.PrivatePrefix
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Machine Machine.Chain
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 850000

theorem statement_copy (I : Array Word) (s : St) (hs : X.Inv s.M)
    (hz : denseBase + 1949 ≤ s.M.size) :
    let t := semXIR I (cpsIR statementCopies) s
    X.Inv t.M ∧ (∀ i < 4, rd t.M (denseBase+3+i) = I.getD i 0) ∧
      ∀ z, regs ≤ z → (z < denseBase+3 ∨ denseBase+7 ≤ z) → rd t.M z = rd s.M z := by
  have ok : statementCopies.all (cpOK (denseBase+3) (denseBase+7)) = true := by decide
  have nd : (statementCopies.map fun e => e.2.2).Nodup := by decide
  obtain ⟨out,frame,inv,_⟩ := cpsIR_sem I (denseBase+3) (denseBase+7) statementCopies s hs
    (by omega) ok nd
  refine ⟨inv,fun i hi => out (false,i,denseBase+3+i) ?_,fun z hz h => frame z hz ?_⟩
  · exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
  · rw [statementCopies,List.map_map]
    intro mem
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
    rw [List.mem_range] at hi
    simp only [Function.comp_apply] at h
    omega

private theorem statement_select (I : Array Word) (u : St) (hu : Inv u.M)
    (hz : denseBase + 1949 ≤ u.M.size) (j : Nat) (x y : Word)
    (hx : 3 ≤ j ∧ j < 7 → I.getD (j-3) 0 = x)
    (hy : rd u.M (denseBase+j) = y) :
    rd (semXIR I (cpsIR statementCopies) u).M (denseBase+j) =
      if 3 ≤ j ∧ j < 7 then x else y := by
  obtain ⟨_,get,frame⟩ := statement_copy I u hu hz
  split
  · rename_i h
    rw [show denseBase+j = denseBase+3+(j-3) by omega,get _ (by omega),hx h]
  · exact (frame _ (denseRegion_high _) (by omega)).trans hy

/-- Only the four statement words come from the contract input. Each
    other word is a constant or is reconstructed from the proof. -/
theorem code_read (c : Digest) (π : Proof) (L : Log) (s : St)
    (hp : shortFrontBytes + 16 ≤ π.size) (hs : Inv s.M) (hz : denseBase + 1949 ≤ s.M.size)
    {j : Nat} (hj : j < 1949) :
    let v := semXIR (extractorInput c π L).toArray code s
    rd v.M (denseBase+j) =
      if 3 ≤ j ∧ j < 7 then (packBytes c.toList).getD (j-3) 0
      else toWord (ofLE ((chosen π).read π ((decodedFields π)[j]'(by rw [decoded_length]; exact hj))).data.toList) := by
  dsimp only
  rw [code,semXIR_seq]
  refine statement_select (extractorInput c π L).toArray
    (semXIR (extractorInput c π L).toArray decodedCode s)
    (inv_sem _ decoded_resources.1 hs) (by rw [size_sem]; exact hz)
    j _ _ ?_ (decoded_read c π L s hp hs hz hj)
  intro h
  have len : (packBytes c.toList).length = 4 := by
    rw [packBytes_length,Vector.length_toList]
  simp only [extractorInput,Array.getD_eq_getD_getElem?,List.getElem?_toArray,
    List.getD_eq_getElem?_getD,List.append_assoc,List.getElem?_append_left (show j-3 <
      (packBytes c.toList).length by omega)]

end Packed674.Columns14.PrivatePrefix
