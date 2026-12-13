import Queries26
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 100000
namespace Wide.Front
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X Lvm.Nb Lvm6 Lvm6.X Lvm6.CompactB
open RecursionFast.WitnessSending (decode)
open scoped NNReal
theorem edenBasic (descX : XIR) (c : Digest) (π : Proof) (L : Log) (hπ : π.size < 2 ^ 64)
    (hW : isS π = false) : Eden (2^35) mpwX (extIR6 descX) c π L = decode π := by
  have hreg : regs ≤ (2^35) := by simp only [regs]; norm_num
  have h0 : Inv (initSt ((2^35) + mpwX * (extractorInput c π L).length)).M :=
    inv_initSt (Nat.le_add_right_of_le hreg)
  have h4 : (extractorInput c π L).toArray.getD 4 0 = toWord π.size := by
    rw [getD_toArray, tape_getD4]
  have hw : (ceil8 ((extractorInput c π L).toArray.getD 4 0)).toNat = (π.size + 7) / 8 := by
    rw [h4, toNat_ceil8 hπ]
  have hso := initSt_o ((2^35) + mpwX * (extractorInput c π L).length)
  rw [Eden, den, extIR6]
  generalize initSt ((2^35) + mpwX * (extractorInput c π L).length) = s0 at h0 hso
  have hwp : WF (parseIR pz6) := (wf_extIRWith (pz := pz6) (dec := .blk []) (by simp [WF])).1
  have h1 : Inv (semXIR (extractorInput c π L).toArray (parseIR pz6) s0).M := inv_sem _ hwp h0
  have hk5 := Lvm6.W.parse_isK pz6 (extractorInput c π L).toArray s0 h0
  have hz5 := parse_regs pz6 (extractorInput c π L).toArray s0 h0
  have hpo : (semXIR (extractorInput c π L).toArray (parseIR pz6) s0).o = s0.o := parse_o _ _ _
  rw [extIRWith, semXIR_seq, semXIR_ite]
  generalize semXIR (extractorInput c π L).toArray (parseIR pz6) s0 = s1 at h1 hk5 hz5 hpo
  rw [hso] at hpo
  by_cases hk : rd s1.M rIsK = 0
  · rw [ite_eq_left hk, wIR_sem _ _ h1 (by rw [hw]; (clear * - hπ; omega)), hpo, hw, WitnessSending.decode]
    congr 1
    refine List.ext_getElem (by
      simp only [List.nil_append, List.length_map, List.length_range, packBytes_length]
      rw [WitnessSending.size_eq_length]) fun j _ h2 => ?_
    simp only [List.nil_append, List.getElem_map, List.getElem_range, getD_toArray]
    exact tape_getD_proof c π L (by rwa [packBytes_length, ← WitnessSending.size_eq_length] at h2)
  · rw [ite_eq_right hk, semXIR_ite]
    have he : π.data.toList = [] := by
      rcases h : π.data[0]? with _ | b
      · rw [Array.getElem?_eq_none_iff] at h
        exact List.eq_nil_of_length_eq_zero (by rw [Array.length_toList]; omega)
      · exfalso
        have hK : (extractorInput c π L).toArray.getD 5 0 &&& 0xFF = kindS := by
          by_contra hn; rw [ite_eq_right hn] at hk5; exact hk hk5
        have h2 := congrArg BitVec.toNat hK
        rw [Lvm6.W.lowByte, getD_toArray, Lvm6.W.tape_byte0 c π L h] at h2
        have hb : b = sByte := UInt8.toNat_inj.mp h2
        have hg : π.data.getD 0 0 = b := by rw [Array.getD_eq_getD_getElem?, h]; rfl
        simp [isS, hg, hb] at hW
    have hsz : π.size = 0 := by
      rw [WitnessSending.size_eq_length, he]; rfl
    have hz : rd s1.M rIsSz = 0 := by
      rw [hz5, h4, hsz, ite_eq_right (by simp only [pz6]; decide)]
    rw [ite_eq_left hz]
    simp [semXIR, hpo, WitnessSending.decode, he, packBytes]

theorem edenFull (DD decG decB : XIR) (c : Digest) (π : Proof) (L : Log) (hπ : π.size < 2 ^ 64)
    (hW : isS π = false) : Eden (2^35) mpwX (extIRU3C DD decG decB) c π L = decode π := by
  rw [← edenBasic DD c π L hπ hW, Eden, Eden, den, den]
  have hreg : regs ≤ (2^35) := by simp only [regs]; norm_num
  have hInv := inv_initSt (Nat.le_trans hreg (Nat.le_add_right (2^35) (mpwX * (extractorInput c π L).length)))
  have hnotS : ∀ pz : Nat, 0 < pz → pz < 2 ^ 64 →
      (extractorInput c π L).toArray.getD 5 0 &&& 0xFF = kindS →
      (extractorInput c π L).toArray.getD 4 0 ≠ BitVec.ofNat 64 pz := fun pz hpz hpz64 hK he => by
    rw [getD_toArray, tape_getD4] at he
    have hsz := toWord_inj_lt hπ hpz64 he
    have hpos : 0 < π.data.size := by
      have : π.size = π.data.size := rfl
      omega
    have h0 : π.data[0]? = some (π.data[0]) := Array.getElem?_eq_getElem hpos
    have h2 := congrArg BitVec.toNat hK
    rw [Lvm6.W.lowByte, getD_toArray, Lvm6.W.tape_byte0 c π L h0] at h2
    have hb : π.data[0] = sByte := UInt8.toNat_inj.mp h2
    have hg : π.data.getD 0 0 = sByte := by rw [Array.getD_eq_getD_getElem?, h0]; exact hb
    simp [isS, hg] at hW
  have hS0 : (extractorInput c π L).toArray.getD 5 0 &&& 0xFF = kindS →
      (extractorInput c π L).toArray.getD 4 0 = BitVec.ofNat 64 0 := fun hK => by
    rw [getD_toArray, tape_getD4]
    by_cases hpos : 0 < π.data.size
    · exfalso
      have h0 : π.data[0]? = some (π.data[0]) := Array.getElem?_eq_getElem hpos
      have h2 := congrArg BitVec.toNat hK
      rw [Lvm6.W.lowByte, getD_toArray, Lvm6.W.tape_byte0 c π L h0] at h2
      have hb : π.data[0] = sByte := UInt8.toNat_inj.mp h2
      have hg : π.data.getD 0 0 = sByte := by rw [Array.getD_eq_getD_getElem?, h0]; exact hb
      simp [isS, hg] at hW
    · have hz : π.size = 0 := by
        have : π.size = π.data.size := rfl
        omega
      rw [hz]; rfl
  rw [o_extIRU3C DD decG decB _ _ hInv (fun hK => Or.inr (hS0 hK)),
    o_extIRU DD decG _ _ hInv (hnotS pzG (by decide) (by decide))]


theorem witness (c : Digest) (π : Proof) (L : Log) (hW : isS π = false) : extract c π L = decode π := by
  unfold extract
  split
  · rename_i h
    exact edenFull _ _ _ c π L (lt_of_le_of_lt h.1 (by simp only [outCap]; norm_num)) hW
  · simp [hW]
theorem off (h : ¬ V.guard6 = true) : vs = W.VSoff := by
  apply Cert.VScU3_off _ h
  funext vk c π
  have hfl : V.flagB = false := by
    unfold V.flagB
    cases hg : V.guard6
    · rfl
    · exact (h hg).elim
  simp [VSBcompactRawwide, W.VSoff, hfl]
theorem secure_off (h : ¬ V.guard6 = true) : SecureWide := by
  unfold SecureWide
  rw [candidate_eq]
  intro vk
  rw [off h]
  exact ks_subWith W.VSoff extract extractor
    (fun H vk' c π _ => by simp [W.VSoff, OProg.queries]) witness vk (W.sSound_off extract vk)

theorem open_case : SecureWide ↔ (V.guard6 = true → SecureWide) :=
  ⟨fun hs _ => hs, fun on => by
    by_cases h : V.guard6 = true
    · exact on h
    · exact secure_off h⟩
end Wide.Front
