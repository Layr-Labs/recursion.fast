import Run26
import Region26
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 12000000
namespace Wide.Front
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.FST Lvm.X Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters Lvm6
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.XB (occB zpB lvB reqsB)
open Lvm6.CompactB Wide.Priced
open Multiproof.TruncatedMerkle (projectedReadMIR projectedReadMIR_sem logicalAnswer)
theorem hdrTail_eq_of_front {π front raw : Proof}
    (hexp : expandFront π = some front) (hM : Lvm6.CompactB.B26.FrontMatches front raw) :
    π.extract 8 808 = raw.extract 24 824 := by
  have hreg : inRegion8 24 800 = true := by unfold inRegion8; decide
  have hex := extract_eq_of_front hM hreg (by decide)
  have hmap : mapRawOffwide 24 = 24 := by decide
  rw [hmap] at hex
  exact (expandedFront_hdrTail hexp).symm.trans hex

theorem hdrByte_shift {π front raw : Proof} (hπ : SizeBC π.size)
    (hexp : expandFront π = some front) (hM : Lvm6.CompactB.B26.FrontMatches front raw) {k : Nat} (hk : k < 800) :
    π.data.getD (8 + k) 0 = raw.data.getD (24 + k) 0 := by
  have heq := hdrTail_eq_of_front hexp hM
  have hget := congrArg (fun b : ByteArray => b.data[k]?) heq
  have hpSz : 2000 ≤ π.data.size := le_trans (by decide) hπ.1
  have hrSz : raw.data.size = 84392 := hM.2.1
  have hkP : k < (π.extract 8 808).data.size := by
    rw [ByteArray.data_extract, Array.size_extract]; omega
  have hkR : k < (raw.extract 24 824).data.size := by
    rw [ByteArray.data_extract, Array.size_extract, hrSz]; omega
  rw [Array.getElem?_eq_getElem hkP, Array.getElem?_eq_getElem hkR] at hget
  have hval := Option.some.inj hget
  simp only [ByteArray.data_extract, Array.getElem_extract] at hval
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega : 8 + k < π.data.size),
    Array.getElem?_eq_getElem (by rw [hrSz]; omega : 24 + k < raw.data.size), Option.getD_some]
  exact hval

theorem hdrTapeBC {c : Digest} {π front raw : Proof} {L : Log} {x : List UInt8}
    (hπ : SizeBC π.size) (hexp : expandFront π = some front) (hM : Lvm6.CompactB.B26.FrontMatches front raw)
    (hx : x = raw.data.toList.take (V.hdrLen (toV P17))) :
    HdrTapeC (extractorInput c π L).toArray (hdrView P17Bwide x) := by
  have hhl : V.hdrLen (toV P17) = 824 := rfl
  have hrSz : raw.data.size = 84392 := hM.2.1
  have hpSz : 2000 ≤ π.size := le_trans (by decide) hπ.1
  -- 1. `n = 131072` from `expandedFront_hdrWord2`
  have hrawN : raw.extract 16 24 = putLE64 131072 := by
    have hreg : inRegion8 16 8 = true := by unfold inRegion8; decide
    have hex := extract_eq_of_front hM hreg (by decide)
    have hmap : mapRawOffwide 16 = 16 := by decide
    rw [hmap] at hex
    exact hex.symm.trans (expandedFront_hdrWord2 hexp)
  have hN : (hdrView P17Bwide x).n.toNat = 131072 := by
    have hbyteN (k : Nat) (hk : k < 8) : x.getD (16 + k) 0 = (putLE64 131072).data.getD k 0 := by
      have hget := congrArg (fun b : ByteArray => b.data[k]?) hrawN
      have hkR : k < (raw.extract 16 24).data.size := by
        rw [ByteArray.data_extract, Array.size_extract, hrSz]; omega
      have hkC : k < (putLE64 131072).data.size := by simp [putLE64]; omega
      rw [Array.getElem?_eq_getElem hkR, Array.getElem?_eq_getElem hkC] at hget
      have hval := Option.some.inj hget
      simp only [ByteArray.data_extract, Array.getElem_extract] at hval
      rw [hx, hhl, List.getD_eq_getElem?_getD, List.getElem?_take]
      simp only [show 16 + k < 824 by omega, ↓reduceIte,
          Array.getElem?_toList, Array.getElem?_eq_getElem (by rw [hrSz]; omega : 16 + k < raw.data.size),
          Option.getD_some, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hkC]
      exact hval
    change (rdU64 x 16).toNat = 131072
    rw [toNat_rdU64']
    have hsum : (∑ i ∈ Finset.range 8, (x.getD (16 + i) 0).toNat * 256 ^ i) =
        ∑ i ∈ Finset.range 8, ((putLE64 131072).data.getD i 0).toNat * 256 ^ i :=
      Finset.sum_congr rfl fun i hi => by
        rw [Finset.mem_range] at hi; rw [hbyteN i hi]
    rw [hsum]
    decide
  have hdig (o off : Nat) (ho : 8 * o = 8 + off) (hoff : off + 32 ≤ 800) {i : Nat} (hi : i < 4) :
      (extractorInput c π L).toArray.getD (5 + o + i) 0 =
        (packBytes (rdD x (24 + off)).toList).getD i 0 := by
    have hl : (rdD x (24 + off)).toList.length = 32 := by simp
    have hp : i < (packBytes (rdD x (24 + off)).toList).length := by rw [packBytes_length, hl]; omega
    rw [List.getD_eq_getElem _ _ hp, packBytes_getElem, show 5 + o + i = 5 + (o + i) by omega,
        tape_word (by omega)]
    refine congrArg toWord (Finset.sum_congr rfl fun k hk => ?_)
    rw [Finset.mem_range] at hk
    rw [getD_rdD _ _ (by omega), hx, hhl, getD_take' _ (by omega)]
    have hsh := hdrByte_shift hπ hexp hM (k := off + (8 * i + k)) (by omega)
    rw [show 8 * (o + i) + k = 8 + (off + (8 * i + k)) by omega,
        show 24 + off + (8 * i + k) = 24 + (off + (8 * i + k)) by omega]
    simp only [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, Array.getElem?_toList] at hsh ⊢
    rw [hsh]
  refine ⟨hN, fun i hi => ?_, ?_⟩
  · simpa [hdrView, Nat.add_assoc] using hdig 1 0 rfl (by decide) hi
  · have hl : (packBytes (hdrView P17Bwide x).c'.toList).length = 4 := by
      rw [packBytes_length, Vector.length_toList]
    refine List.ext_getElem (by rw [List.length_map, List.length_range, hl]) fun i h1 h2 => ?_
    rw [List.getElem_map, List.getElem_range, ← List.getD_eq_getElem _ 0 h2]
    simpa [hdrView, Nat.add_assoc] using hdig 5 32 rfl (by decide) (by simpa using h1)

theorem hdrKeyWide_eq_of_front {π front raw : Proof} (hπ : π.size ∈ sizesBCwide)
    (hexp : expandFront π = some front) (hM : Lvm6.CompactB.B26.FrontMatches front raw) :
    hdrKeyWide π = X.hdrKey6 raw := by
  unfold hdrKeyWide X.hdrKey6
  rw [if_pos hπ]
  apply Vector.ext
  intro i hi
  have hhl : hdrLen P17 = 824 := rfl
  have hrSz : raw.data.size = 84392 := hM.2.1
  have hsh := hdrByte_shift (sizesBCwide_ok _ hπ).1 hexp hM (k := 64 + i) (by omega)
  simp only [hdrView, rdD, Lvm.FS.dg, Vector.getElem_ofFn, hhl,
    List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_take,
    show 88 + i < 824 by omega, ↓reduceIte, Array.getElem?_toList,
    Array.getElem?_eq_getElem (by rw [hrSz]; omega : 88 + i < raw.data.size),
    Option.getD_some]
  rw [show 72 + i = 8 + (64 + i) by omega, hsh, show 24 + (64 + i) = 88 + i by omega,
    Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [hrSz]; omega : 88 + i < raw.data.size),
    Option.getD_some]

end Wide.Front
