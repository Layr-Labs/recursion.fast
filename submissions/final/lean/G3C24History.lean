import G3C24Front
import G3R24Fill
import Lvm6XIndOpen18

set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 800000

namespace Lvm6.X

open RecursionFast Lvm Lvm.X Lvm.FS Lvm6.Whir LeanVM.Parameters
open LeanVM.Protocol.Compile (Ev VerifierProgram commits)
open Lvm6.X.ScheduleChain
open Lvm6.V.T24 (P17T24 shV24)
open Lvm6.V.T24N (scheme24)

theorem ex_run24 {inst : V.T24.Inst24} {vk c : Digest} {π : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hE : (scheme24 inst vk).Ex (fun _ x h => (x, h)) c π L = some (x, h)) :
    ∃ a₁, fmAns (fsQ24 π) zeroDL L 1 = some a₁ ∧
      (scheme24 inst vk).trun L ((scheme24 inst vk).P x) a₁ [] []
        (π.data.toList.drop (V.hdrLen shV24)) [] = some (true, h) := by
  unfold Scheme.Ex at hE
  have hh : (scheme24 inst vk).hdr π = V.hdr6 shV24 π := rfl
  rw [hh] at hE
  by_cases hs : V.hdrLen shV24 ≤ π.size
  · rw [V.hdr6, ite_eq_left hs] at hE
    dsimp only at hE
    split_ifs at hE
    obtain ⟨e₀, h0, hE⟩ := Option.bind_eq_some_iff.mp hE
    obtain ⟨e₁, h1, hE⟩ := Option.bind_eq_some_iff.mp hE
    obtain ⟨⟨b, h'⟩, hr, hE⟩ := Option.bind_eq_some_iff.mp hE
    split_ifs at hE with hr1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hE)
    have hb : b = true := hr1
    subst hb
    refine ⟨e₁.2, ?_, hr⟩
    change ((fmAns (fsQ24 π) zeroDL L 0).bind fun a =>
      (L.find? fun e => e.1 = fsQ24 π 1 a).map Prod.snd) = some e₁.2
    change L.find? (fun e => decide (e.1 = toQ V.q06)) = some e₀ at h0
    rw [firstAnswer24, h0, Option.map_some, Option.bind_some, fsQ24_seed]
    have h1' : L.find? (fun e => decide (e.1 = Lvm.FS.toQ
      (e₀.2.toList ++ π.data.toList.take (hdrLen P17T24)))) = some e₁ := h1
    rw [h1', Option.map_some]
  · rw [V.hdr6, ite_eq_right hs] at hE
    cases hE

theorem ev_at24 {S : Scheme} {π : Proof} {L : Log} {h : List Ev}
    (hf : List.Forall₂ (ScheduleChain.EvSrc S shV24 π L) srcs24 h)
    {n : ℕ} {e : Ev} (he : h[n]? = some e) :
    ScheduleChain.EvSrc S shV24 π L (srcs24.getD n default) e := by
  obtain ⟨a, ha, hR⟩ := forall₂_getElem? hf n e he
  rw [List.getD_eq_getElem?_getD, ha, Option.getD_some]
  exact hR

section Values

variable {I : Array Word} {Mf M : Mem} {S : Scheme} {c : Digest} {π : Proof} {L : Log} {h : List Ev}

theorem req_smp24 (hf : List.Forall₂ (ScheduleChain.EvSrc S shV24 π L) srcs24 h)
    (hfill : ∀ e ∈ fillTab24, rd M e.2.2 = cpV I Mf e)
    (hch : ∀ p < nch24, ∀ a, fmAns (fsQ24 π) zeroDL L p = some a → ∀ m < 4,
      rd Mf (ansB + 4 * p + m) = (packBytes a.toList).getD m 0)
    {n dst : ℕ} (hr : (n, dst) ∈ reqs24) {cc : E} (he : h[n]? = some (Ev.sample cc)) :
    rdE2 M dst = e2OfE cc := by
  have hev := ev_at24 hf he
  have hok := List.all_eq_true.1 fill24_ok.2.2.1 _ hr
  unfold srcOKAt at hok
  have hmem : ∀ e ∈ cpOf (srcs24.getD n default) dst, e ∈ fillTab24 := fun e he' =>
    List.mem_flatMap.2 ⟨(n, dst), hr, he'⟩
  revert hev hok hmem
  cases srcs24.getD n default with
  | smp p =>
    intro hev hok hmem
    obtain ⟨a, ha, rfl⟩ := hev
    simp only [decide_eq_true_eq] at hok
    have w0 := hfill _ (hmem (true, ansB + 4 * p, dst) (by simp [cpOf]))
    have w1 := hfill _ (hmem (true, ansB + 4 * p + 1, dst + 1) (by simp [cpOf]))
    simp only [cpV, ite_true] at w0 w1
    have hl : (packBytes a.toList).length = 4 := by rw [packBytes_length, Vector.length_toList]
    rw [e2OfE_chalOf]
    unfold rdE2 rdK
    rw [w0, w1]
    have c0 := hch p hok a ha 0 (by norm_num)
    have c1 := hch p hok a ha 1 (by norm_num)
    rw [Nat.add_zero] at c0
    rw [c0, c1, wK_packBytes6 _ (by omega), wK_packBytes6 _ (by omega)]
    rfl
  | rd off w => intro hev; exact hev.elim
  | cap => intro hev; exact hev.elim
  | opn => intro hev; exact hev.elim

theorem req_rd24 (hI : I = (extractorInput c π L).toArray) (hS : S.decE = Lvm.FS.eOfBytes) (hs : π.size = pz24)
    (hf : List.Forall₂ (ScheduleChain.EvSrc S shV24 π L) srcs24 h) (hfill : ∀ e ∈ fillTab24, rd M e.2.2 = cpV I Mf e)
    {n dst : ℕ} (hr : (n, dst) ∈ reqs24) {x : E} (he : h[n]? = some (Ev.read x)) :
    rdE2 M dst = e2OfE x := by
  have hev := ev_at24 hf he
  have hok := List.all_eq_true.1 fill24_ok.2.2.1 _ hr
  unfold srcOKAt at hok
  have hmem : ∀ e ∈ cpOf (srcs24.getD n default) dst, e ∈ fillTab24 := fun e he' =>
    List.mem_flatMap.2 ⟨(n, dst), hr, he'⟩
  revert hev hok hmem
  cases srcs24.getD n default with
  | rd off w =>
    intro hev hok hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨rfl, ho8⟩, hoz⟩ := hok
    change off + 16 ≤ pz24 at hoz
    have hx : x = Lvm.FS.eOfBytes ((π.data.toList.drop off).take 16) := by rw [← hS]; exact hev
    subst hx
    have w0 := hfill _ (hmem (false, 5 + off / 8, dst) (by simp [cpOf]))
    have w1 := hfill _ (hmem (false, 5 + off / 8 + 1, dst + 1) (by simp [cpOf]))
    simp only [cpV, Bool.false_eq_true, ite_false] at w0 w1
    have hpl : (packBytes π.data.toList).length = (π.size + 7) / 8 := by
      rw [packBytes_length, ← WitnessSending.size_eq_length]
    have t0 : I.getD (5 + off / 8) 0 = (packBytes π.data.toList).getD (off / 8) 0 := by
      rw [hI, getD_toArray, tape_getD_proof c π L (by omega), ← List.getD_eq_getElem _ 0]
    have t1 : I.getD (5 + off / 8 + 1) 0 = (packBytes π.data.toList).getD (off / 8 + 1) 0 := by
      rw [hI, getD_toArray, show 5 + off / 8 + 1 = 5 + (off / 8 + 1) by omega,
        tape_getD_proof c π L (by omega), ← List.getD_eq_getElem _ 0]
    have k0 : Lvm.FS.kOfBytes ((π.data.toList.drop off).take 16) = Lvm.FS.kOfBytes (π.data.toList.drop off) := by
      rw [kOfBytes_decLE, kOfBytes_decLE, List.take_take]; rfl
    have k1 : Lvm.FS.kOfBytes (((π.data.toList.drop off).take 16).drop 8) =
        Lvm.FS.kOfBytes (π.data.toList.drop (off + 8)) := by
      rw [kOfBytes_decLE, kOfBytes_decLE]
      congr 1
      simp [List.drop_take, List.take_take, List.drop_drop]
    unfold rdE2 rdK e2OfE
    rw [w0, w1, t0, t1, wK_packBytes6 _ (by omega), wK_packBytes6 _ (by omega), eOfBytes_limb0, eOfBytes_limb1,
      k0, k1, show 8 * (off / 8) = off by omega, show 8 * (off / 8 + 1) = off + 8 by omega]
  | smp p => intro hev; exact hev.elim
  | cap => intro hev; exact hev.elim
  | opn => intro hev; exact hev.elim


end Values

theorem reqs24_shift : reqs24 = reqs.map (fun r => (r.1 + (firstOpenEvent24 - ND), r.2)) := by
  rw [reqs_eq]
  have hn := srcs17_facts.1
  change N17 = 4983 at hn
  simp only [reqs24, reqs17, fg17, fg24, ND_eq, hn, firstOpenEvent24]
  decide +kernel

theorem reqs_ge_ND : reqs.all (fun r => decide (ND ≤ r.1)) = true := by
  rw [reqs_eq, ND_eq]
  exact reqs17_ge

def openingHistory24 (h : List Ev) : List Ev :=
  List.replicate ND (Ev.commit 0 0 (fun _ => [])) ++ h.drop firstOpenEvent24

attribute [local irreducible] reqs reqs24 ND firstOpenEvent24 in
theorem frontSeg24_of {M : Mem} {h : List Ev}
    (hS : ∀ n dst, (n, dst) ∈ reqs24 → ∀ cc, h[n]? = some (Ev.sample cc) → rdE2 M dst = e2OfE cc)
    (hR : ∀ n dst, (n, dst) ∈ reqs24 → ∀ x, h[n]? = some (Ev.read x) → rdE2 M dst = e2OfE x) :
    FrontSeg M (openingHistory24 h) := by
  have hk : ND ≤ firstOpenEvent24 := by
    rw [ND_eq]
    unfold firstOpenEvent24
    decide
  have hge : ∀ r ∈ reqs, decide (ND ≤ r.1) = true := List.all_eq_true.mp reqs_ge_ND
  have hreq : ∀ {n dst}, (n, dst) ∈ reqs → (n + (firstOpenEvent24 - ND), dst) ∈ reqs24 := by
    intro n dst h
    rw [reqs24_shift]
    exact List.mem_map.mpr ⟨(n, dst), h, rfl⟩
  have he : ∀ {n dst}, (n, dst) ∈ reqs →
      (openingHistory24 h)[n]? =
        h[n + (firstOpenEvent24 - ND)]? := by
    intro n dst hr
    have hn : ND ≤ n := of_decide_eq_true (hge (n, dst) hr)
    rw [openingHistory24, List.getElem?_append_right (by simpa using hn),
      List.length_replicate, List.getElem?_drop]
    rw [show firstOpenEvent24 + (n - ND) = n + (firstOpenEvent24 - ND) by omega]
  exact frontSeg_of (h := openingHistory24 h) (fun n dst hr cc hc => hS _ _ (hreq hr) cc ((he hr).symm ▸ hc))
    (fun n dst hr x hx => hR _ _ (hreq hr) x ((he hr).symm ▸ hx))

theorem rows24_wordOf (inst : V.T24.Inst24) (vk : Digest) (π : Proof) (L : Log) {i : ℕ} (hi : i < 5) (p : ℕ) :
    (scheme24 inst vk).wordOf L ⟨ht6 i, zp6 i + occ6 i, lv6 i, cap24 π i⟩ p =
      List.replicate (zp6 i) 0 ++ rows24 i L (cap24 π i) p := by
  have hdec : (scheme24 inst vk).decK = Lvm.FS.kOfBytes := rfl
  have hw : zp6 i + readPad24 i + readOcc24 i = zp6 i + occ6 i := by rw [Nat.add_assoc, padWidth24]
  have ho : (scheme24 inst vk).occ (ht6 i) (zp6 i + readPad24 i + readOcc24 i) = readOcc24 i := by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;> rfl
  conv_lhs => rw [← hw]
  rw [← readRowG_wordOf6 _ hdec ho]
  simp only [rows24, readRowG, List.replicate_add, List.append_assoc]

theorem capEnt24_eq (inst : V.T24.Inst24) (vk : Digest) (π : Proof) (L : Log) {i : ℕ} (hi : i < 5) :
    capEnt (scheme24 inst vk) L π (ht6 i, zp6 i + occ6 i, 8 * (capW24 i - 5)) =
      (ht6 i, zp6 i + occ6 i, fun p => List.replicate (zp6 i) 0 ++ rows24 i L (cap24 π i) p) := by
  have hC : (scheme24 inst vk).capOf (ht6 i) (zp6 i + occ6 i) = lv6 i := by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;> rfl
  have hcap : (scheme24 inst vk).capI (ht6 i) (zp6 i + occ6 i)
      (π.data.toList.drop (8 * (capW24 i - 5))) = ⟨ht6 i, zp6 i + occ6 i, lv6 i, cap24 π i⟩ := by
    unfold Scheme.capI Scheme.capBytes
    rw [hC]
    simp only [cap24, digestsOf_capOf6]
  unfold capEnt
  rw [hcap]
  congr 2
  funext p
  exact rows24_wordOf inst vk π L hi p

def fillSt24 (mem : ℕ) (c : Digest) (π : Proof) (L : Log) : St :=
  semXIR (extractorInput c π L).toArray fillIR24 (frontSt24 mem (extractorInput c π L))

theorem fill24_preservesRows {I : Array Word} {s : St} (hM : Inv s.M) (hsz : 67108864 ≤ s.M.size)
    {i : ℕ} (hi : i < 5) (p t : ℕ) :
    rdK (semXIR I fillIR24 s).M (wB6 i + occ6 i * p + t) =
      rdK s.M (wB6 i + occ6 i * p + t) := by
  have hlo : 67108864 ≤ wB6 i + occ6 i * p + t := by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;>
      simp only [wB6] <;> omega
  have hhi : wB6 i + occ6 i * p + t ∉ fillTab24.map (fun e => e.2.2) := by
    intro h
    obtain ⟨e, he, heq⟩ := List.mem_map.mp h
    have hf := List.all_eq_true.mp fill24_ok.1 e he
    simp only [cpOK, Bool.and_eq_true, decide_eq_true_eq] at hf
    omega
  unfold rdK
  rw [(fillIR24_sem I s hM hsz).2.1 _ (by simp only [regs]; omega) hhi]

theorem frontIn24 (mem : ℕ) (hm : mem6 ≤ mem) {inst : V.T24.Inst24} {vk c : Digest} {π : Proof} {L : Log}
    {x : List UInt8} {h : List Ev}
    (hE : (scheme24 inst vk).Ex (fun _ x h => (x, h)) c π L = some (x, h))
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64) (hB : ¬ Lvm.FS.Bad L) :
    Inv (fillSt24 mem c π L).M ∧ (fillSt24 mem c π L).o = #[] ∧
      RowsD (fillSt24 mem c π L).M h ∧
      FrontSeg (fillSt24 mem c π L).M (openingHistory24 h) ∧
      (∀ cl N₀ b, (whirP cl).after (h.drop N₀) = some (.ret b) → N₀ = firstOpenEvent24) := by
  obtain ⟨a, ha, hr⟩ := ex_run24 hE
  have hs := replaySize24 inst vk π L x a h hr
  obtain ⟨_, hc, hh⟩ := frontHist24 inst vk π L x a h ha hr
  obtain ⟨i0, o0, hw, hch⟩ := front24_sem (c := c) mem hm hs hq ht (notStateHit_of_notBad6 hB)
  have hsz : 67108864 ≤ (frontSt24 mem (extractorInput c π L)).M.size := by
    simp only [frontSt24, size_sem, initSt_M, size_runPrims, Array.size_replicate, mem6] at hm ⊢
    omega
  have hf := fillIR24_sem (extractorInput c π L).toArray _ i0 hsz
  have hw' : RowsD (fillSt24 mem c π L).M h := by
    unfold RowsD
    rw [hc, caps24_geometry, List.map_map]
    refine ⟨by simp, fun i hi => ?_⟩
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
    dsimp only [Function.comp_apply]
    rw [capEnt24_eq inst vk π L hi]
    refine ⟨rfl, rfl, fun p t htz => ?_, fun p hp t htt => ?_⟩
    · rw [List.getD_append _ _ _ _ (by simpa using htz), List.getD_replicate]
      simp [htz]
    · rw [fillSt24, fill24_preservesRows i0 hsz hi, hw i hi p hp t htt,
        List.getD_append_right _ _ _ _ (by simp), List.length_replicate, Nat.add_sub_cancel_left]
  refine ⟨hf.2.2.1, hf.2.2.2.1.trans o0, hw', frontSeg24_of ?_ ?_, ?_⟩
  · exact fun n dst hr cc he => req_smp24 hh hf.1 hch hr he
  · exact fun n dst hr x he => req_rd24 rfl rfl hs hh hf.1 hr he
  · intro cl N₀ b hN₀
    have ha := after_length _ (whirP_follows_opsD cl) hN₀
    have hl := hh.length_eq
    rw [List.length_drop, opsD_eq_ops17] at ha
    have hh' := openingSourceTable24.1
    have he := fill24_ok.2.2.2.1
    have hp := openingSourceTable24.2.2.2.1
    omega

#print axioms frontIn24

end Lvm6.X
