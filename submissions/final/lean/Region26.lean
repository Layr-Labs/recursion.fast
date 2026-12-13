import Full26
import Replay26
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 12000000
namespace Wide.Front
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.FST Lvm.X Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters Lvm6
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.XB (occB zpB lvB reqsB)
open Lvm6.CompactB Wide.Priced
open Multiproof.TruncatedMerkle (projectedReadMIR projectedReadMIR_sem logicalAnswer)
def inRegion8 (off size : Nat) : Bool :=
  regionswide.any fun (start, stop, _) =>
    decide (start ≤ off ∧ off + size ≤ stop ∧ off % 8 = 0 ∧ size % 8 = 0)
theorem msgsB_inRegion : msgsBwide.all (fun m => inRegion8 m.1 m.2) = true := by
  unfold msgsBwide inRegion8
  decide +kernel

theorem srcsB_inRegion :
    srcsBwide.all (fun s => match s with | .rd off w => inRegion8 off w | _ => true) = true := by
  decide +kernel

theorem fillReqs_inRegion :
    reqsB.all (fun r =>
      match srcsBwide.getD r.1 default with
      | .rd off w => inRegion8 off w
      | _ => true) = true := by
  rw [List.all_eq_true]
  intro r _
  rw [List.getD_eq_getElem?_getD]
  cases h : srcsBwide[r.1]? with
  | none => rfl
  | some s =>
    have hmem := List.mem_of_getElem? h
    exact List.all_eq_true.mp srcsB_inRegion s hmem

theorem tabEntBC_length (p : Nat) : (tabEntBCwide p).length = 4 := by unfold tabEntBCwide; split <;> rfl

theorem tabBC_length : tabBCwide.length = 4 * (nChBwide + 1) := by
  have h : ∀ n : Nat, ((List.range n).flatMap tabEntBCwide).length = 4 * n := fun n => by
    rw [List.length_flatMap]
    have e : ∀ p, (tabEntBCwide p).length = 4 := tabEntBC_length
    simp only [e, List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]
    ring
  exact h _

theorem tabBC_getD {p k : Nat} (hp : p ≤ nChBwide) (hk : k < 4) :
    tabBCwide.getD (4 * p + k) 0 = (tabEntBCwide p).getD k 0 :=
  getD_flatMap4 tabEntBCwide tabEntBC_length _ p k (by omega) hk

theorem mapRawOff_spec_pos {off size : Nat} (h : inRegion8 off size = true) (hpos : 0 < size) :
    ∃ r ∈ regionswide, r.1 ≤ off ∧ off + size ≤ r.2.1 ∧ off % 8 = 0 ∧ size % 8 = 0 ∧
      mapRawOffwide off = r.2.2 + (off - r.1) ∧ mapRawOffwide off % 8 = 0 ∧
      mapRawOffwide off + size ≤ frontBytes := by
  unfold inRegion8 at h
  obtain ⟨r, hmem, hp⟩ := List.any_eq_true.mp h
  obtain ⟨start, stop, dest⟩ := r
  simp only [decide_eq_true_eq] at hp
  obtain ⟨h1, h2, h3, h4⟩ := hp
  have hlt : off < stop := by omega
  have hdisj : ∀ r' ∈ regionswide, r'.1 ≤ off → off < r'.2.1 → r' = (start, stop, dest) := by
    intro ⟨s', e', d'⟩ hr' a b
    dsimp only at a b
    simp only [regionswide, List.mem_cons, List.not_mem_nil, or_false] at hmem hr'
    rcases hmem with hE | hE | hE | hE <;> cases hE <;>
    rcases hr' with hF | hF | hF | hF <;> cases hF <;> first | rfl | omega
  have hdest : dest % 8 = 0 ∧ start % 8 = 0 ∧ dest + (stop - start) ≤ frontBytes := by
    simp only [regionswide, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hE | hE | hE | hE <;> cases hE <;> decide
  have hfind : regionswide.find? (fun (s, e, _) => decide (s ≤ off ∧ off < e)) = some (start, stop, dest) := by
    cases hf : regionswide.find? (fun (s, e, _) => decide (s ≤ off ∧ off < e)) with
    | none =>
      have hnone := List.find?_eq_none.mp hf (start, stop, dest) hmem
      simp [h1, hlt] at hnone
    | some r' =>
      have hm' := List.mem_of_find?_eq_some hf
      have hp' := List.find?_some hf
      simp only [decide_eq_true_eq] at hp'
      rw [hdisj r' hm' hp'.1 hp'.2]
  have hmap : mapRawOffwide off = dest + (off - start) := by unfold mapRawOffwide; rw [hfind]
  refine ⟨(start, stop, dest), hmem, h1, h2, h3, h4, hmap, ?_, ?_⟩
  · rw [hmap]; omega
  · rw [hmap]; unfold frontBytes logicalFrontB at *; omega

theorem extract_eq_of_front {front raw : Proof} (hM : Lvm6.CompactB.B26.FrontMatches front raw) {off size : Nat}
    (hreg : inRegion8 off size = true) (hpos : 0 < size) :
    front.extract (mapRawOffwide off) (mapRawOffwide off + size) = raw.extract off (off + size) := by
  obtain ⟨⟨start, stop, dest⟩, hmem, h1, h2, -, -, hmap, -, hfb⟩ := mapRawOff_spec_pos hreg hpos
  dsimp only at h1 h2 hmap
  have hstop : stop ≤ Lvm6.CompactB.B26.wideRawBytes := by
    simp only [regionswide, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hE | hE | hE | hE <;> cases hE <;> decide
  have hdest : dest + (stop - start) ≤ frontBytes := by
    simp only [regionswide, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hE | hE | hE | hE <;> cases hE <;> decide
  have heq := hM.2.2 (start, stop, dest) hmem
  have hex1 : (raw.extract start stop).extract (off - start) (off - start + size) = raw.extract off (off + size) := by
    have := Lvm6.CompactB.ByteArray.extract_extract raw start (off - start) stop size (by omega) (by rw [hM.2.1]; exact hstop)
    simpa [Nat.add_sub_of_le h1] using this
  have hex2 : (front.extract dest (dest + (stop - start))).extract (off - start) (off - start + size) =
      front.extract (dest + (off - start)) (dest + (off - start) + size) := by
    have := Lvm6.CompactB.ByteArray.extract_extract front dest (off - start) (dest + (stop - start)) size
      (by omega) (by rw [hM.1]; exact hdest)
    simpa [Nat.add_assoc] using this
  rw [hmap, ← hex2, ← heq, hex1]

theorem front_word_eq_raw {front raw : Proof} (hM : Lvm6.CompactB.B26.FrontMatches front raw)
    {off size : Nat} (hreg : inRegion8 off size = true) (hpos : 0 < size)
    {k : Nat} (hk : 8 * k < size) :
    (packBytes front.data.toList).getD (mapRawOffwide off / 8 + k) 0 =
      (packBytes raw.data.toList).getD (off / 8 + k) 0 := by
  obtain ⟨⟨start, stop, dest⟩, hmem, h1, h2, ho8, hs8, hmap, hm8, hfb⟩ := mapRawOff_spec_pos hreg hpos
  dsimp only at h1 h2 hmap
  have hstop : stop ≤ Lvm6.CompactB.B26.wideRawBytes := by
    simp only [regionswide, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hE | hE | hE | hE <;> cases hE <;> decide
  have hex := extract_eq_of_front hM hreg hpos
  have hf8 : 8 * (mapRawOffwide off / 8 + k) + 8 ≤ front.size := by rw [hM.1]; omega
  have hr8 : 8 * (off / 8 + k) + 8 ≤ raw.size := by rw [hM.2.1]; omega
  rw [alignedWord front hf8, alignedWord raw hr8]
  have hL := Lvm6.CompactB.ByteArray.extract_extract front (mapRawOffwide off) (8 * k) (mapRawOffwide off + size) 8
    (by omega) (by rw [hM.1]; exact hfb)
  have hR := Lvm6.CompactB.ByteArray.extract_extract raw off (8 * k) (off + size) 8
    (by omega) (by rw [hM.2.1]; omega)
  have eL : mapRawOffwide off + 8 * k = 8 * (mapRawOffwide off / 8 + k) := by omega
  have eR : off + 8 * k = 8 * (off / 8 + k) := by omega
  rw [eL] at hL
  rw [eR] at hR
  rw [← hL, hex, hR]

def msgOkB (m : ℕ × ℕ) : Bool := m.1 % 8 == 0 && m.2 % 8 == 0 && m.1 + m.2 ≤ Lvm6.CompactB.B26.wideRawBytes && 32 + m.2 ≤ queryCap
theorem chainOKB : msgsBwide.all msgOkB = true ∧ nChBwide = 434 ∧ Lvm6.CompactB.B26.wideRawBytes < 2 ^ 32 := by
  refine ⟨?_, ?_, by decide⟩
  · unfold msgsBwide msgOkB; decide +kernel
  · unfold nChBwide msgsBwide; decide +kernel
def reqOKB (r : ℕ × ℕ) : Bool :=
  match srcsBwide.getD r.1 default with
  | .smp p => decide (p < nChBwide)
  | .rd off w => decide (w = 16) && decide (off % 8 = 0) && decide (off + 16 ≤ Lvm6.CompactB.B26.wideRawBytes)
  | _ => false

theorem fillChecks : fillTabBCwide.all (cpOK 33554432 67108864) = true ∧
    sortedLt (fillTabBCwide.map fun e ↦ e.2.2) = true ∧ reqsB.all reqOKB = true ∧ fillTabBCwide.length = 602 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem fillTabBC_facts : fillTabBCwide.all (cpOK 33554432 67108864) = true ∧
    (fillTabBCwide.map fun e ↦ e.2.2).Nodup ∧ reqsB.all reqOKB = true ∧ fillTabBCwide.length = 602 :=
  ⟨fillChecks.1, nodup_of_sortedLt fillChecks.2.1, fillChecks.2.2⟩

end Wide.Front
