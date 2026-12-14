-- Port of #140 G3C24History with XFrontIn's event and limb helpers.
import R15Machine
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2200000

namespace Lvm6.X.Wide
open RecursionFast Lvm Lvm.X Lvm.FS Lvm6.Whir LeanVM.Parameters
open LeanVM.Protocol.Compile (Ev VerifierProgram commits)
open Lvm6.X.ScheduleChain
open Lvm6.Node.R14 (P17T24 shV24)

theorem forall₂_getElem? {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ (n : ℕ) (b : β), l₂[n]? = some b →
      ∃ a, l₁[n]? = some a ∧ R a b
  | _, _, .nil, n, b, h => by simp at h
  | _, _, .cons hab hr, 0, b, h => by simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; exact ⟨_, rfl, hab⟩
  | _, _, .cons _ hr, n + 1, b, h => by simpa using forall₂_getElem? hr n b (by simpa using h)

theorem eOfBytes_limb (b : List UInt8) (j : Fin 3) :
    (Lvm.FS.eOfBytes b).limb j = Lvm.FS.kOfBytes (b.drop (8 * j)) := by
  simp only [Lvm.FS.eOfBytes, LeanVM.Parameters.E.limb]
  exact congrFun ((CompPoly.Extension.Ext.equivFn BF64.ext3Params).apply_symm_apply _) j

theorem eOfBytes_limb0 (b : List UInt8) : (Lvm.FS.eOfBytes b).limb 0 = Lvm.FS.kOfBytes b := by
  simpa using eOfBytes_limb b 0

theorem eOfBytes_limb1 (b : List UInt8) : (Lvm.FS.eOfBytes b).limb 1 = Lvm.FS.kOfBytes (b.drop 8) := by
  simpa using eOfBytes_limb b 1

theorem ex_run24 {prog : List UInt8 → VerifierProgram Bool} {vk c : Digest} {π : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hE : (V.schemeP shV24 vk prog).Ex (fun _ x h => (x, h)) c π L = some (x, h)) :
    ∃ a₁, fmAns (fsQ24 π) zeroDL L 1 = some a₁ ∧
      (V.schemeP shV24 vk prog).trun L ((V.schemeP shV24 vk prog).P x) a₁ [] []
        (π.data.toList.drop (V.hdrLen shV24)) [] = some (true, h) := by
  unfold Scheme.Ex at hE
  have hh : (V.schemeP shV24 vk prog).hdr π = V.hdr6 shV24 π := rfl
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
  have hok := List.all_eq_true.1 fill24_checked.2.2.2.1 _ hr
  unfold srcOKAt at hok
  have hmem : ∀ e ∈ cpOf (srcs24.getD n default) dst, e ∈ fillTab24 := fun e he' => by
    rw [fillTab24_eq]
    exact List.mem_flatMap.2 ⟨(n, dst), hr, he'⟩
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
    rw [nch24_exact] at hch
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
  have hok := List.all_eq_true.1 fill24_checked.2.2.2.1 _ hr
  unfold srcOKAt at hok
  have hmem : ∀ e ∈ cpOf (srcs24.getD n default) dst, e ∈ fillTab24 := fun e he' => by
    rw [fillTab24_eq]
    exact List.mem_flatMap.2 ⟨(n, dst), hr, he'⟩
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

theorem rows24_wordOf (prog : List UInt8 → VerifierProgram Bool) (vk : Digest) (π : Proof) (L : Log) {i : ℕ} (hi : i < 4) (p : ℕ) :
    (V.schemeP shV24 vk prog).wordOf L ⟨htH i, zpH i + occH i, lvH i, cap24 π i⟩ p =
      List.replicate (zpH i) 0 ++ rows24 i L (cap24 π i) p := by
  have hdec : (V.schemeP shV24 vk prog).decK = Lvm.FS.kOfBytes := rfl
  have hw : zpH i + readPad24 i + readOcc24 i = zpH i + occH i := by rw [Nat.add_assoc, padWidth24]
  have ho : (V.schemeP shV24 vk prog).occ (htH i) (zpH i + readPad24 i + readOcc24 i) = readOcc24 i := by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> rfl
  conv_lhs => rw [← hw]
  rw [← readRowG_wordOf6 _ hdec ho]
  simp only [rows24, readRowG, List.replicate_add, List.append_assoc]

theorem capEnt24_eq (prog : List UInt8 → VerifierProgram Bool) (vk : Digest) (π : Proof) (L : Log) {i : ℕ} (hi : i < 4) :
    capEnt (V.schemeP shV24 vk prog) L π (htH i, zpH i + occH i, 8 * (capW24 i - 5)) =
      (htH i, zpH i + occH i, fun p => List.replicate (zpH i) 0 ++ rows24 i L (cap24 π i) p) := by
  have hC : (V.schemeP shV24 vk prog).capOf (htH i) (zpH i + occH i) = lvH i := by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> rfl
  have hcap : (V.schemeP shV24 vk prog).capI (htH i) (zpH i + occH i)
      (π.data.toList.drop (8 * (capW24 i - 5))) = ⟨htH i, zpH i + occH i, lvH i, cap24 π i⟩ := by
    unfold Scheme.capI Scheme.capBytes
    rw [hC]
    simp only [cap24, digestsOf_capOf6]
  unfold capEnt
  rw [hcap]
  congr 2
  funext p
  exact rows24_wordOf prog vk π L hi p

def fillSt24 (mem : ℕ) (c : Digest) (π : Proof) (L : Log) : St :=
  semXIR (extractorInput c π L).toArray fillIR24 (frontSt24 mem (extractorInput c π L))

theorem fill24_preservesRows {I : Array Word} {s : St} (hM : Inv s.M) (hsz : 67108864 ≤ s.M.size)
    {i : ℕ} (hi : i < 4) (p t : ℕ) :
    rdK (semXIR I fillIR24 s).M (wB6 i + occH i * p + t) =
      rdK s.M (wB6 i + occH i * p + t) := by
  have hlo : 67108864 ≤ wB6 i + occH i * p + t := by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      simp only [wB6] <;> omega
  have hhi : wB6 i + occH i * p + t ∉ fillTab24.map (fun e => e.2.2) := by
    intro h
    obtain ⟨e, he, heq⟩ := List.mem_map.mp h
    have hf := List.all_eq_true.mp fill24_checked.2.2.2.2.1 e he
    simp only [cpOK, Bool.and_eq_true, decide_eq_true_eq] at hf
    omega
  unfold rdK
  rw [(fillIR24_sem I s hM hsz).2.1 _ (by simp only [regs]; omega) hhi]


def capRows (π : Proof) (L : Log) (i : ℕ) : ℕ × ℕ × LeanVM.Protocol.Compile.Word :=
  (htH i, zpH i + occH i, fun p => List.replicate (zpH i) 0 ++ rows24 i L (cap24 π i) p)

def RowHeap (M : Mem) (π : Proof) (L : Log) : Prop :=
  ∀ i < 4, ∀ p < 2 ^ htH i, ∀ t < occH i, rdK M (wB6 i + occH i * p + t) = (rows24 i L (cap24 π i) p).getD t 0

def FillHistory (M : Mem) (h : List Ev) : Prop :=
  (∀ n dst, (n, dst) ∈ reqs24 → ∀ cc, h[n]? = some (Ev.sample cc) → rdE2 M dst = e2OfE cc) ∧
  (∀ n dst, (n, dst) ∈ reqs24 → ∀ x, h[n]? = some (Ev.read x) → rdE2 M dst = e2OfE x)

theorem frontIn24 (prog : List UInt8 → VerifierProgram Bool)
    (hprog : ∀ x, Follows (prog x) ops24)
    (hqlen : ∀ x, QLen tPH (prog x))
    (mem : ℕ) (hm : mem6 ≤ mem) {vk c : Digest} {π : Proof} {L : Log}
    {x : List UInt8} {h : List Ev}
    (hE : (V.schemeP shV24 vk prog).Ex (fun _ x h => (x, h)) c π L = some (x, h))
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64) (hB : ¬ StateHit L) :
    Inv (fillSt24 mem c π L).M ∧ (fillSt24 mem c π L).o = #[] ∧
      mem6 ≤ (fillSt24 mem c π L).M.size ∧
      commits h = (List.range 4).map (capRows π L) ∧
      RowHeap (fillSt24 mem c π L).M π L ∧ FillHistory (fillSt24 mem c π L).M h ∧
      (∀ cl N₀ b, (H19.whirP cl).after (h.drop N₀) = some (.ret b) → N₀ = firstOpenEvent24) := by
  obtain ⟨a, ha, hr⟩ := ex_run24 hE
  have hs := replaySize24 prog hprog hqlen vk π L x a h hr
  obtain ⟨_, hc, hh⟩ := frontHist24 prog hprog hqlen vk π L x a h ha hr
  obtain ⟨i0, o0, hw, hch⟩ := front24_sem (c := c) mem hm hs hq ht hB
  have hsz0 : mem6 ≤ (frontSt24 mem (extractorInput c π L)).M.size := by
    simp only [frontSt24, size_sem, initSt_M, size_runPrims, Array.size_replicate]
    omega
  have hsz := (by decide : 67108864 ≤ mem6).trans hsz0
  have hf := fillIR24_sem (extractorInput c π L).toArray _ i0 hsz
  refine ⟨hf.2.2.1, hf.2.2.2.1.trans o0, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · rw [fillSt24, hf.2.2.2.2]; exact hsz0
  · rw [hc, caps24_geometry, List.map_map]
    exact List.map_congr_left fun i hi => capEnt24_eq prog vk π L (List.mem_range.mp hi)
  · intro i hi p hp t htt
    rw [fillSt24, fill24_preservesRows i0 hsz hi, hw i hi p hp t htt]
  · exact fun n dst hr cc he => req_smp24 hh hf.1 hch hr he
  · exact fun n dst hr x he => req_rd24 rfl rfl hs hh hf.1 hr he
  · intro cl N₀ b hN₀
    have ha := after_length _ (H19.whirP_follows_opsD cl) hN₀
    have hl := hh.length_eq
    rw [List.length_drop] at ha
    have h0 : 0 < H19.opsD.length := by decide +kernel
    have he := fill24_checked.2.1
    have hv := openingSourceTable24.1
    omega

#print axioms rows24_wordOf
#print axioms req_smp24
#print axioms req_rd24
#print axioms frontIn24
end Lvm6.X.Wide
