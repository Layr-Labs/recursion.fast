import G3C24Exec
import G3R24Closure

set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 900000

namespace Lvm6.X

open RecursionFast Lvm Lvm.X Lvm.FS Lvm.T LeanVM.Parameters
open RecursionFast.WitnessSending (decode)
open LeanVM.Protocol.Compile (Ev VerifierProgram)
open Lvm6.V.T24 (P17T24 shV24)
open Lvm6.V.T24N
open Lvm6.Ty
open scoped ENNReal NNReal

theorem ex_hdr24 {inst : V.T24.Inst24} {vk : Digest}
    {c : Digest} {π : Proof} {L : Log} {x : List UInt8} {h : List LeanVM.Protocol.Compile.Ev}
    (hE : (scheme24 inst vk).Ex (fun _ x h => (x, h)) c π L = some (x, h)) :
    x = π.data.toList.take (V.hdrLen shV24) ∧ V.hdrLen shV24 ≤ π.size := by
  unfold Scheme.Ex at hE
  have hh : (scheme24 inst vk).hdr π = V.hdr6 shV24 π := rfl
  rw [hh] at hE
  by_cases hs : V.hdrLen shV24 ≤ π.size
  · rw [V.hdr6, ite_eq_left hs] at hE
    refine ⟨?_, hs⟩
    dsimp only at hE
    split_ifs at hE
    obtain ⟨e₀, -, hE⟩ := Option.bind_eq_some_iff.mp hE
    obtain ⟨e₁, -, hE⟩ := Option.bind_eq_some_iff.mp hE
    obtain ⟨r, -, hr⟩ := Option.bind_eq_some_iff.mp hE
    split_ifs at hr
    cases hr
    rfl
  · rw [V.hdr6, ite_eq_right hs] at hE
    cases hE

/-- **`hdrTape24`**: the replayed header's fields are on the tape. -/
theorem hdrTape24 {inst : V.T24.Inst24} {vk : Digest}
    (c : Digest) (π : Proof) (L : Log) (x : List UInt8) (h : List LeanVM.Protocol.Compile.Ev)
    (hE : (scheme24 inst vk).Ex (fun _ x h => (x, h)) c π L = some (x, h)) :
    HdrTape (extractorInput c π L).toArray (hdrView P17T24 x) := by
  obtain ⟨rfl, hH⟩ := ex_hdr24 hE
  have h136 : 136 ≤ V.hdrLen shV24 := by simp only [V.hdrLen]; omega
  refine ⟨?_, ?_, fun i hi => ?_, ?_⟩
  · exact tape_u64 (o := 8) (by norm_num) (by omega) hH
  · exact tape_u64 (o := 16) (by norm_num) (by omega) hH
  · exact tape_digest (o := 24) (by norm_num) (by omega) hH hi
  · have hl : (packBytes (hdrView P17T24 (π.data.toList.take (V.hdrLen shV24))).c'.toList).length = 4 := by
      rw [packBytes_length, Vector.length_toList]
    refine List.ext_getElem (by rw [List.length_map, List.length_range, hl]) fun i h1 h2 => ?_
    rw [List.getElem_map, List.getElem_range, ← List.getD_eq_getElem _ 0 h2]
    exact tape_digest (o := 56) (by norm_num) (by omega) hH (by simpa using h1)


def hdrKey24 (π : Proof) : Digest := (hdrView P17T24 (π.data.toList.take (V.hdrLen shV24))).vk

theorem hdrKey24_of_Ex {inst : V.T24.Inst24} {vk c : Digest} {π : Proof} {L : Log}
    {x : List UInt8} {h : List Ev}
    (hE : (scheme24 inst vk).Ex (fun _ x h => (x, h)) c π L = some (x, h)) :
    hdrKey24 π = vk := by
  have hok := Ex_ok hE
  obtain ⟨rfl, _⟩ := ex_hdr24 hE
  exact (hdrView_of_ok P17T24 vk c _ hok).2.2

theorem extGood24_of_avail {VS : SProg} {i : Hdr → TyInst6} (hn : NodeSound24 VS i)
    {vk c : Digest} {π : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hA : Avail (childCertificate24 hn vk) c π L)
    (hE : (scheme24 (instOfTy24 i) vk).Ex (fun _ x h => (x, h)) c π L = some (x, h)) :
    ExtGood24 i iface24 openingGood24 x h := by
  obtain ⟨x', h', -, hr, ha, hB, -, -, hEx⟩ :=
    Scheme.final_good (childCertificate24 hn vk) L c π hA.2.2.1 hA.2.2.2
  rw [hEx] at hE
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hE)
  have hD : (childStepSpec24 i vk x').D [] h' := by
    by_contra hD
    exact hB (Or.inl hD)
  exact (childStepSpec24 i vk x').post (VerifierProgram.reach_nil_iff.2 hr) ha hD rfl

/-- On the machine's domain its exact T24 dispatch gives the ideal child witness. -/
theorem extEq6_at24 (mem : ℕ) (hm : mem6 ≤ mem) {VS : SProg} {i : Hdr → TyInst6}
    (hn : NodeSound24 VS i) {vk c : Digest} {π : Proof} {L : Log}
    (hA : Avail (childCertificate24 hn vk) c π L) (hD : W.InDomW c π L) :
    Eden mem mpwX extIR24 c π L = Eideal (childCertificate24 hn vk) c π L := by
  have hS := hA.1
  obtain ⟨w, hw, -⟩ := Scheme.final_law (childCertificate24 hn vk) L c π hA.2.2.1 hA.2.2.2
  rw [Eideal, hw]
  rw [Ex_map] at hw
  obtain ⟨⟨x, h⟩, hp, rfl⟩ := Option.map_eq_some_iff.mp hw
  obtain ⟨a, _, hr⟩ := ex_run24 hp
  have hlen : π.size = pz24 := ScheduleChain.replaySize24 _ vk π L x a h hr
  have hG := extGood24_of_avail hn hA hp
  obtain ⟨hI, hO, hH⟩ := descends24 mem hm hp hD.2.1 hD.2.2 (Scheme.mu_lt_one hA.2.2.1).1 hG
  have hK : (childCertificate24 hn vk).ext = extractMap24 (iface24 P17T24) := rfl
  obtain ⟨t6, t7, t8, t12⟩ := hdrTape24 c π L x h hp
  rw [Eden, den, extIR24, hK]
  set inp := extractorInput c π L
  -- the parse takes the `S` branch at `|π| = pz24`
  have hreg : regs ≤ mem := (show regs ≤ mem6 by decide).trans hm
  have h0 : Inv (initSt (mem + mpwX * inp.length)).M := inv_initSt (Nat.le_add_right_of_le hreg)
  have hk5 := Lvm6.W.parse_isK pz24 inp.toArray _ h0
  have hz5 := parse_regs pz24 inp.toArray _ h0
  have hb0 : π.data[0]? = some sByte := by
    have hpos : 0 < π.data.size := by
      have : π.size = π.data.size := rfl
      rw [← this, hlen, pz24_value]
      decide
    have hg : π.data.getD 0 0 = sByte := by simpa [isS] using hS
    rw [Array.getElem?_eq_getElem hpos]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hpos] at hg
    simpa using hg
  have hK5 : inp.toArray.getD 5 0 &&& 0xFF = kindS := by
    apply BitVec.eq_of_toNat_eq
    rw [Lvm6.W.lowByte, getD_toArray, Lvm6.W.tape_byte0 c π L hb0]
    rfl
  have hZ : inp.toArray.getD 4 0 = BitVec.ofNat 64 pz24 := by
    rw [getD_toArray, tape_getD4, hlen]; rfl
  rw [ite_eq_left hK5] at hk5
  rw [ite_eq_left hZ] at hz5
  rw [extIRWith, semXIR_seq, semXIR_ite, ite_eq_right (by rw [hk5]; decide), semXIR_ite,
    ite_eq_right (by rw [hz5]; decide), dec24, semXIR_seq, semXIR_seq]
  have hpre : semXIR inp.toArray descentIR24 (semXIR inp.toArray frontIR24 (semXIR inp.toArray (parseIR pz24)
      (initSt (mem + mpwX * inp.length)))) = preOut24 mem c π L := by
    rw [descentIR24, semXIR_seq]
    rfl
  rw [hpre]
  rw [outIR24_sem inp.toArray _ hI t6 (UInt64.toNat_lt _) (hdrView P17T24 x).c' (hdrView P17T24 x).h
    (hdrView P17T24 x).n.toNat t12 t8 t7 (UInt64.toNat_lt _), hO, Array.toList_empty, List.nil_append,
    out_witOf24 hH]
  exact decodeWit_witWords _ (fits_witOf24 _ _)

/-- The exact specification uses replay outside the machine's declared input domain. -/
noncomputable def EX24 (mem : ℕ) (inst : V.T24.Inst24) (c : Digest) (π : Proof) (L : Log) : Option Wit :=
  if isS π = true then
    if W.InDomW c π L then Eden mem mpwX extIR24 c π L
    else (scheme24 inst (hdrKey24 π)).Ex (extractMap24 (iface24 P17T24)) c π L
  else decode π

theorem extEq6_24 (mem : ℕ) (hm : mem6 ≤ mem) {VS : SProg} {i : Hdr → TyInst6}
    (hn : NodeSound24 VS i) (vk : Digest) :
    ExtEq6 (EX24 mem (instOfTy24 i)) (childCertificate24 hn vk) := by
  intro c π L hA
  rw [EX24, ite_eq_left hA.1]
  by_cases hD : W.InDomW c π L
  · rw [ite_eq_left hD]
    exact extEq6_at24 mem hm hn hA hD
  · obtain ⟨w, hw, -⟩ := Scheme.final_law (childCertificate24 hn vk) L c π hA.2.2.1 hA.2.2.2
    rw [Ex_map] at hw
    obtain ⟨⟨x, h⟩, hp, _⟩ := Option.map_eq_some_iff.mp hw
    rw [ite_eq_right hD, hdrKey24_of_Ex hp]
    rfl

theorem extEqD_24 (mem : ℕ) (hm : mem6 ≤ mem) {VS : SProg} {i : Hdr → TyInst6}
    (hn : NodeSound24 VS i) (vk : Digest) :
    ExtEqD (EX24 mem (instOfTy24 i)) (childCertificate24 hn vk) :=
  (extEq6_24 mem hm hn vk).toD

theorem computes24 (mem : ℕ) (hm : mem6 ≤ mem) (hm32 : mem ≤ 2 ^ 32) (inst : V.T24.Inst24) :
    Computes (extX24 mem) (EX24 mem inst) fuel24 := by
  intro c π L hp hq ht
  obtain ⟨o, ho, hl⟩ := halts24 mem hm hm32 c π L hp hq ht
  refine ⟨o, ho, hl, ?_⟩
  have hwf := wf_extIRWith (pz := pz24) wf_dec24
  have hd := den_of_run (P := extIR24) ((show regs ≤ mem6 by decide).trans hm) hwf ho
  by_cases hS : isS π = true
  · rw [EX24, ite_eq_left hS, ite_eq_left (show W.InDomW c π L from ⟨hp, hq, ht⟩), Eden, ← hd]
  · rw [EX24, ite_eq_right hS, ← eden24_W mem hm c π L (lt_of_le_of_lt hp (by simp only [outCap]; norm_num))
      (by simpa using hS), Eden, ← hd]

#print axioms extGood24_of_avail
#print axioms extEq6_at24
#print axioms extEq6_24
#print axioms extEqD_24
#print axioms computes24

end Lvm6.X
