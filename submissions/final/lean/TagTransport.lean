import RiceMachine
import TagLoad
import PackedBundle0349

namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm6 Lvm6.Balanced
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8000

/-- The physical tape must agree with the input to the original verifier
    everywhere directly read by the extractor. The last polynomial is
    available as the payload of the query identified by its answer. -/
structure PolyInput (π ρ : Proof) (L : Log) : Prop where
  fits : 20728 ≤ π.size
  transport : ∀ front, Front.expand ρ = some front → ∃ orig,
    Front.expand π = some orig ∧
    Subfield32.Fast.hdrBytesB orig = Subfield32.Fast.hdrBytesB front ∧
    Nonce.restored (Chain.virtualPrefix (Chain.sparseRestore π) orig) = Chain.virtualPrefix ρ front
  roots : ∀ k : Fin 3, π.extract (rootOffset k) (rootOffset k+32) =
    ρ.extract (rootOffset k) (rootOffset k+32)
  tails : ∀ k : Fin 3, k ≠ 2 → π.extract (highOffset k) (highOffset k+16*highCount k) =
    ρ.extract (highOffset k) (highOffset k+16*highCount k)
  unique : (L.map Prod.snd).Nodup
  tag : ∃ q d, (q,d) ∈ L ∧ q.size = 2144 ∧
    π.extract PolyLog.tokenAt (PolyLog.tokenAt+32) = ⟨d.toArray⟩ ∧
    q.extract 32 2144 = ρ.extract (highOffset 2) (highOffset 2 + 2112)

theorem PolyInput.root {π ρ : Proof} {L : Log} (s : PolyInput π ρ L) {k : Fin 3} {r : Digest}
    (h : RootBytes k ρ r) : RootBytes k π r := by
  obtain ⟨u,ep,ek,_,er⟩ := h.bytes
  refine ⟨{u with pi := π},rfl,ek,?_,?_⟩
  · change u.k+32 ≤ π.size
    rw [ek]
    exact (by fin_cases k <;> decide : rootOffset k+32 ≤ 20728).trans s.fits
  · rw [←er]
    simp only [Wire.seedRoot,ek,ep,s.roots]

theorem PolyInput.high {π ρ : Proof} {L : Log} (s : PolyInput π ρ L) {k : Fin 3} {p : Array FE2}
    (h : HighBytes k ρ p) : PolyLog.Source k π L p := by
  by_cases last : k = 2
  · subst k
    rw [PolyLog.Source,ite_eq_left rfl]
    obtain ⟨q,d,mem,len,tag,slice⟩ := s.tag
    obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp mem
    refine ⟨(by decide : PolyLog.tokenAt+32 ≤ 20728).trans s.fits,s.unique,⟨j,hj⟩,?_⟩
    dsimp only
    rw [he]
    refine ⟨len,tag,fun i hi => ?_⟩
    have fit : highOffset 2 + 2112 ≤ ρ.size := h.len
    rw [←readE_slice q 32 2144 (16*i) len.ge (by omega),slice,
      readE_slice _ _ _ (16*i) fit (by omega)]
    exact h.data i hi
  · rw [PolyLog.Source,ite_eq_right last]
    have len : highOffset k + 16 * highCount k ≤ π.size :=
      (by fin_cases k <;> decide : highOffset k + 16 * highCount k ≤ 20728).trans s.fits
    refine ⟨len,?_⟩
    intro i hi
    rw [←readE_slice π _ _ (16*i) len (by omega),s.tails k last,
      readE_slice _ _ _ (16*i) h.len (by omega)]
    exact h.data i hi

end Packed674.Machine
