import History26
import Cap26
import UnionReplay26
set_option autoImplicit false
set_option maxRecDepth 300000
set_option maxHeartbeats 12000000
namespace Wide.Front
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.FST Lvm.X Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters Lvm6
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.XB (occB zpB lvB reqsB)
open Lvm6.CompactB Wide.Priced
open Multiproof.TruncatedMerkle (projectedReadMIR projectedReadMIR_sem logicalAnswer)
open Multiproof.TruncatedMerkle (trimDigest projectedRead projectedRow)
theorem fmAnsB_zero (π : Proof) (L : Log) :
    fmAns (fsQB π) zeroDL L 0 = (L.find? fun e => e.1 = Lvm.FS.toQ V.q06).map Prod.snd := by
  simp only [fmAns, fsQB, if_pos]

theorem fsQB_one (π : Proof) (a : Digest) :
    fsQB π 1 a = Lvm.FS.toQ (a.toList ++ π.data.toList.take 824) := by
  have hm : msgBwide 1 = (0, 824) := rfl
  rw [fsQB, if_neg (by decide), hm]
  apply ByteArray.ext
  simp only [ByteArray.data_append, ByteArray.data_extract, Lvm.FS.toQ, digestBytes]
  apply Array.ext'
  simp [Array.toList_append, Array.toList_extract, List.extract_eq_take_drop]
  rfl
theorem capEntBT (Φ : Phases) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool)
    (ok₂ : Digest → List UInt8 → Bool) (x : List UInt8) (L : Log) (π : Proof) {i : Nat} (hi : i < 3) :
    capEntT ((Lvm6.Cert.B26.schemeBU Φ vk P₂ ok₂).atS x) L π (Wide.Priced.ht i, zpB i + occB i, 8 * (capWB i - 5)) =
      (Wide.Priced.ht i, zpB i + occB i, fun p => List.replicate (zpB i) 0 ++ rowsBT i L (capB π i) p) := by
  obtain ⟨hcO, hoc, -⟩ := levDB hi
  have hcO' : ((Lvm6.Cert.B26.schemeBU Φ vk P₂ ok₂).atS x).capOf (Wide.Priced.ht i) (zpB i + occB i) = XB.lvB i := hcO
  have hoc' : ((Lvm6.Cert.B26.schemeBU Φ vk P₂ ok₂).atS x).occ (Wide.Priced.ht i) (zpB i + occB i) = occB i := hoc
  have hci : ((Lvm6.Cert.B26.schemeBU Φ vk P₂ ok₂).atS x).capI (Wide.Priced.ht i) (zpB i + occB i)
      (π.data.toList.drop (8 * (capWB i - 5))) = ⟨Wide.Priced.ht i, zpB i + occB i, XB.lvB i, capB π i⟩ := by
    simp only [Scheme.capI, Scheme.capBytes, hcO']
    rw [digestsOf_capOf6]; rfl
  simp only [capEntT, hci]
  congr 2; funext p
  unfold wordOfTrunc Scheme.padRow padRowOf rowsBT projectedRow
  rw [hoc', Nat.min_eq_left (by omega : occB i ≤ zpB i + occB i), Nat.add_sub_cancel,
    ← projectedRead_eq_leafBytesTrunc L ⟨Wide.Priced.ht i, zpB i + occB i, XB.lvB i, capB π i⟩ p]
  simp only [List.replicate_zero, List.nil_append]
  congr 1
  unfold rowOf xRowOf
  apply List.map_congr_left
  intro j _
  show kOfBytes _ = decLE _
  rw [kOfBytes_decLE, List.take_take, Nat.min_self]

theorem exT_runB (Φ : Phases) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool)
    (ok₂ : Digest → List UInt8 → Bool) {c : Digest} {π : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hE : ExT (Lvm6.Cert.B26.schemeBU Φ vk P₂ ok₂) (fun _ => true) (fun _ x h => (x, h)) c π L = some (x, h)) :
    x = π.data.toList.take 824 ∧ ∃ a₁, fmAns (fsQB π) zeroDL L 1 = some a₁ ∧
      trunT ((Lvm6.Cert.B26.schemeBU Φ vk P₂ ok₂).atS x) true L (P₂ x) a₁ [] [] (π.data.toList.drop 824) [] = some (true, h) := by
  unfold ExT at hE
  have hh : (Lvm6.Cert.B26.schemeBU Φ vk P₂ ok₂).hdr π = V.hdr6 (toV P17) π := rfl
  rw [hh] at hE
  by_cases hs : V.hdrLen (toV P17) ≤ π.size
  · rw [V.hdr6, if_pos hs] at hE
    try dsimp only at hE
    split_ifs at hE
    obtain ⟨e₀, h0, hE⟩ := Option.bind_eq_some_iff.mp hE
    obtain ⟨e₁, h1, hE⟩ := Option.bind_eq_some_iff.mp hE
    obtain ⟨⟨b, h'⟩, hr, hE⟩ := Option.bind_eq_some_iff.mp hE
    split_ifs at hE with hr1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hE)
    have hb : b = true := hr1; subst hb
    refine ⟨rfl, e₁.2, ?_, hr⟩
    show ((fmAns (fsQB π) zeroDL L 0).bind fun st => (L.find? fun e => e.1 = fsQB π 1 st).map Prod.snd) = _
    rw [fmAnsB_zero]
    have h0' : L.find? (fun e => decide (e.1 = Lvm.FS.toQ V.q06)) = some e₀ := h0
    rw [h0', Option.map_some, Option.bind_some, fsQB_one]
    have h1' : L.find? (fun e => decide (e.1 = Lvm.FS.toQ (e₀.2.toList ++ π.data.toList.take 824))) = some e₁ := h1
    rw [h1', Option.map_some]
  · rw [V.hdr6, if_neg hs] at hE; cases hE

theorem front_histBT (Φ : Phases) (vk : Digest) (P₂ : List UInt8 → VerifierProgram Bool)
    (ok₂ : Digest → List UInt8 → Bool) {c : Digest} {π : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hF : Follows (P₂ x) (opsOf (levsB P17Bwide) (sched6B P17Bwide))) (hQ : QLen tPBwide (P₂ x))
    (hE : ExT (Lvm6.Cert.B26.schemeBU Φ vk P₂ ok₂) (fun _ => true) (fun _ x h => (x, h)) c π L = some (x, h)) :
    ChainHistB π L h ∧
      commits h = (List.range 3).map (fun i =>
        (Wide.Priced.ht i, zpB i + occB i, fun p => List.replicate (zpB i) 0 ++ rowsBT i L (capB π i) p)) ∧
      List.Forall₂ (EvSrcB ((Lvm6.Cert.B26.schemeBU Φ vk P₂ ok₂).atS x) π L) srcsBwide h := by
  obtain ⟨-, a₁, hfm, hT⟩ := exT_runB Φ vk P₂ ok₂ hE
  have hR : RSB π L 1 824 0 a₁ [] (π.data.toList.drop 824) [] :=
    ⟨rfl, by simp, Nat.zero_le _, hfm, rfl, fun j hj => absurd hj (by simp [samples])⟩
  obtain ⟨hm, hct, hcaps, -⟩ := frontDB
  have hw : ∀ k, ((Lvm6.Cert.B26.schemeBU Φ vk P₂ ok₂).atS x).rw (Lvm.FS.nReads [] + k) =
      (V.widths (sched6B P17Bwide)).getD k 8 := fun k => by
    show max 1 (V.rwOf (sched6B P17Bwide) (Lvm.FS.nReads [] + k)) = _
    rw [Nat.max_eq_right (V.rwOf_pos _ _), V.rwOf, Lvm.FS.nReads_nil, Nat.zero_add]
  obtain ⟨hc, hcm, evs, he1, he2⟩ := trunT_frontB ((Lvm6.Cert.B26.schemeBU Φ vk P₂ ok₂).atS x) (fun _ => rfl) π L tPBwide
    (P₂ x) (opsOf (levsB P17Bwide) (sched6B P17Bwide)) (V.widths (sched6B P17Bwide)) 1 824 0 a₁ [] [] _ [] h hF hQ hw hR
    (by simp [msgsBwide]) hm hct hT
  refine ⟨hc, ?_, by rw [he1, List.nil_append]; exact he2⟩
  rw [hcm, show commits ([] : List Ev) = [] from rfl, List.nil_append]
  have hcaps' : capsOp ((Lvm6.Cert.B26.schemeBU Φ vk P₂ ok₂).atS x).capOf ((Lvm6.Cert.B26.schemeBU Φ vk P₂ ok₂).atS x).occ tPBwide
      (([] : List CapI).map shp) (V.widths (sched6B P17Bwide)) 824 (opsOf (levsB P17Bwide) (sched6B P17Bwide)) =
      (List.range 3).map (fun i => (Wide.Priced.ht i, zpB i + occB i, 8 * (capWB i - 5))) := hcaps
  rw [hcaps', List.map_map]
  refine List.map_congr_left fun i hi => capEntBT Φ vk P₂ ok₂ x L π (List.mem_range.1 hi)

end Wide.Front
