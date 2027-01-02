-- Stage 2D (EV-HPQ2 + FROB6): EV10 replayed history + `EVBldWords.fillBld` -> `EVDescent.FrontPQ2`.
import EVBldTransport
import EVDescent
import SmallCapsHistM
import Lvm6RideFrobEV
import EVRegisters

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 1500000

namespace EVHistFill

open RecursionFast Lvm Lvm.X Lvm.FS Lvm6 Lvm6.X Lvm6.Whir
open Lvm6.Whir.PQ Lvm6.Whir.PQ.CNPD Lvm6.Whir.PQ.TermP1 Lvm6.Whir.PQ.BLD Lvm6.Whir.PQ.Rep Lvm6.Whir.PQ2Iface Lvm6.Whir.PQ.Inner17
open LeanVM.Protocol.Compile (Ev VerifierProgram commits)
open LeanVM.Parameters (E E2 e2OfE)
open Multiproof.SmallCaps2 (vS2 msgs2 msg2 nCh2 ckChain2)
open EVFullFill EVFullFill.Recovery EVFill2 EVFillWire EVBldWords EVBldTransport EVDescent

/-! ## Header & accepting replay for `prog6F` -/

theorem Ex_hdrEV {prog : Shape → Digest → List UInt8 → VerifierProgram Bool} {vk : Digest}
    {c : Digest} {π : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hE : (schemeOfT (fun _ ↦ vS2) prog P17 vk).Ex (fun _ x h => (x, h)) c π L = some (x, h)) :
    x = π.data.toList.take (V.hdrLen vS2) ∧ V.hdrLen vS2 ≤ π.size := by
  unfold Scheme.Ex at hE
  have hh : (schemeOfT (fun _ ↦ vS2) prog P17 vk).hdr π = V.hdr6 vS2 π := rfl
  rw [hh] at hE
  by_cases hs : V.hdrLen vS2 ≤ π.size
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

theorem fmAnsM_zeroEV (ms : List (ℕ × ℕ)) (π : Proof) (L : Log) :
    fmAns (fsQM ms π) zeroDL L 0 = (L.find? fun e => e.1 = Lvm.FS.toQ V.q06).map Prod.snd := by
  simp only [fmAns, fsQM, ite_eq_left]

theorem fsQM2_oneEV (π : Proof) (a : Digest) :
    fsQM msgs2 π 1 a = Lvm.FS.toQ (a.toList ++ π.data.toList.take (Lvm6.V.hdrLen vS2)) := by
  have hm : msgM msgs2 1 = (0, Lvm6.V.hdrLen vS2) := rfl
  rw [fsQM, ite_eq_right (by decide), hm]
  apply ByteArray.ext
  simp only [ByteArray.data_append, ByteArray.data_extract, Lvm.FS.toQ, digestBytes]
  apply Array.ext'
  simp [Array.toList_append, Array.toList_extract, List.extract_eq_take_drop]
  rfl

theorem fmAns2_oneEV (vk : Digest) (dec : List UInt8 → List V.Val → Bool) (π : Proof) (L : Log) :
    fmAns (fsQM msgs2 π) zeroDL L 1 = (fmAns (fsQM msgs2 π) zeroDL L 0).bind fun a₀ =>
      (L.find? fun e => e.1 = (V.scheme6V vS2 vk dec).seedQ a₀ (π.data.toList.take (Lvm6.V.hdrLen vS2))).map
        Prod.snd := by
  show ((fmAns (fsQM msgs2 π) zeroDL L 0).bind fun st => (L.find? fun e => e.1 = fsQM msgs2 π 1 st).map Prod.snd) = _
  congr 1
  funext a₀
  rw [fsQM2_oneEV]
  rfl

theorem ex_runEV {prog : Shape → Digest → List UInt8 → VerifierProgram Bool} {vk c : Digest} {π : Proof}
    {L : Log} {x : List UInt8} {h : List Ev}
    (hE : (schemeOfT (fun _ ↦ vS2) prog P17 vk).Ex (fun _ x h => (x, h)) c π L = some (x, h)) :
    ∃ a₁, fmAns (fsQM msgs2 π) zeroDL L 1 = some a₁ ∧
      (schemeOfT (fun _ ↦ vS2) prog P17 vk).trun L (prog P17 vk x) a₁ [] []
        (π.data.toList.drop (Lvm6.V.hdrLen vS2)) [] = some (true, h) := by
  obtain ⟨hx, hs⟩ := Ex_hdrEV hE
  subst hx
  unfold Scheme.Ex at hE
  have hh : (schemeOfT (fun _ ↦ vS2) prog P17 vk).hdr π = V.hdr6 vS2 π := rfl
  rw [hh] at hE
  rw [V.hdr6, ite_eq_left hs] at hE
  dsimp only at hE
  split_ifs at hE
  obtain ⟨e₀, h0, hE⟩ := Option.bind_eq_some_iff.mp hE
  obtain ⟨e₁, h1, hE⟩ := Option.bind_eq_some_iff.mp hE
  obtain ⟨⟨b, h'⟩, hr, hE⟩ := Option.bind_eq_some_iff.mp hE
  split_ifs at hE with hr1
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hE)
  have hb : b = true := hr1
  subst hb
  refine ⟨e₁.2, ?_, hr⟩
  rw [fmAns2_oneEV vk (fun _ _ => true), fmAnsM_zeroEV]
  have h0' : L.find? (fun e => decide (e.1 = Lvm.FS.toQ V.q06)) = some e₀ := h0
  rw [h0', Option.map_some, Option.bind_some]
  have h1' : L.find? (fun e => decide (e.1 = (V.scheme6V vS2 vk fun _ _ => true).seedQ e₀.2
      (π.data.toList.take (Lvm6.V.hdrLen vS2)))) = some e₁ := h1
  rw [h1', Option.map_some]

/-! ## Schedule walk, `QLen`, and `front6_histEV` -/

theorem tPQ2_eq_tEV : tPQ2 = (fun i => (vS2.levs.getD i default).t) := by
  funext i
  rcases i with _ | _ | _ | i <;> rfl

private theorem frontD2_EV_raw :
    let ops := opsOf vS2.levs vS2.sched
    let ws := V.widths vS2.sched
    msgs2.drop 1 = msgsOp (V.capOfL vS2.levs) (V.occL vS2.levs) tPQ2 [] ws (Lvm6.V.hdrLen vS2) 0 ops ∧
    contigOp (V.capOfL vS2.levs) [] ws 0 ops = true ∧
    capsOp (V.capOfL vS2.levs) (V.occL vS2.levs) tPQ2 [] ws (Lvm6.V.hdrLen vS2) ops =
      [(20, 32, 8 * (108 - 5)), (18, 32, 8 * (6188 - 5)), (17, 32, 8 * (13168 - 5))] := by
  decide +kernel

theorem frontD2_EV :
    msgs2.drop 1 = msgsOp (V.capOfL vS2.levs) (V.occL vS2.levs) tPQ2 [] (V.widths vS2.sched)
      (Lvm6.V.hdrLen vS2) 0 (opsOf vS2.levs vS2.sched) ∧
    contigOp (V.capOfL vS2.levs) [] (V.widths vS2.sched) 0 (opsOf vS2.levs vS2.sched) = true ∧
    capsOp (V.capOfL vS2.levs) (V.occL vS2.levs) tPQ2 [] (V.widths vS2.sched) (Lvm6.V.hdrLen vS2)
      (opsOf vS2.levs vS2.sched) = (List.range 3).map (fun i => (ht6 i, zp6 i + occ6 i, 8 * (capW2 i - 5))) := by
  obtain ⟨h1, h2, h3⟩ := frontD2_EV_raw
  refine ⟨h1, h2, h3.trans ?_⟩
  have ⟨c0, c1, c2⟩ := capW2_eq
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons, List.map_nil,
    c0, c1, c2]
  rfl

theorem noOpn_ev_parts :
    noOpnB (opsOf Lvm6.PQ2Params17.levsPQ2 P17.commitPart) = true ∧
    noOpnB (opsOf Lvm6.PQ2Params17.levsPQ2 K.RideP.EV.rideItemsEV) = true ∧
    noOpnB (opsOf Lvm6.PQ2Params17.levsPQ2 [.B, .G P17.gRing]) = true := by
  decide +kernel

theorem fillSources2_valid :
    fillSources2.all (fun s => match s with
      | .smp p => decide (ckChain2 < p ∧ p < EvChain.chainCut2)
      | .rd o w => decide ((w = 8 ∨ w = 16) ∧ o % 8 = 0 ∧ o + w ≤ 156920)
      | _ => true) = true := by decide +kernel

theorem qlen_prog6F {Φ : PhasesF}
    (hF : PhasesFollowF Φ P17 Lvm6.PQ2Params17.levsPQ2 K.RideP.EV.rideItemsEV (Lvm6.Ride.itemsOf Lvm6.PQ2Params17.s66PQ2))
    (hW : ∀ cl, QLen tPQ2 (Φ.whir P17 cl)) (vk : Digest) (x : List UInt8) :
    QLen tPQ2 (prog6F Φ P17 vk x) := by
  obtain ⟨n1, n2, n3⟩ := noOpn_ev_parts
  unfold prog6F rest6F batchJF
  exact QLen.bind' (qlen_of_follows hF.commit (noOpn_of _ n1)) fun _ ↦
    QLen.bind' (qlen_of_follows (hF.ride _) (noOpn_of _ n2)) fun _ ↦
    QLen.bind' (QLen.bind' (qlen_of_follows (follows_require _) (noOpn_of [] rfl)) fun _ ↦
      qlen_of_follows (hF.ring _ _) (noOpn_of _ n3)) fun _ ↦ hW _

theorem prog6F_schedEV {Φ : PhasesF}
    (hF : PhasesFollowF Φ P17 Lvm6.PQ2Params17.levsPQ2 K.RideP.EV.rideItemsEV (Lvm6.Ride.itemsOf Lvm6.PQ2Params17.s66PQ2))
    (vk : Digest) (x : List UInt8) :
    Follows (prog6F Φ P17 vk x) (opsOf vS2.levs vS2.sched) := by
  have h := prog6F_sched hF vk x
  rw [Lvm6.sched2EV_items] at h
  exact h

theorem qlen_whirAtEV {Φ : PhasesF} (hw : Φ.whir = whirAt whirPPQ2) (cl : StackClaim6) :
    QLen tPQ2 (Φ.whir P17 cl) := by
  rw [hw]
  exact qlen_whirPPQ2 cl

open Multiproof.TruncatedMerkle in
theorem capEntEV (prog : Shape → Digest → List UInt8 → VerifierProgram Bool) (vk : Digest) (L : Log)
    (π : Proof) {i : ℕ} (hi : i < 3) :
    capEnt (schemeOfT (fun _ ↦ vS2) prog P17 vk) L π (ht6 i, zp6 i + occ6 i, 8 * (capW2 i - 5)) =
      (ht6 i, zp6 i + occ6 i, fun p => List.replicate (zp6 i) 0 ++ rows6 i L (cap2 π i) p) := by
  have hlev : V.capOfL vS2.levs (ht6 i) (zp6 i + occ6 i) = lv6 i ∧
      V.occL vS2.levs (ht6 i) (zp6 i + occ6 i) = occ6 i := by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> decide
  have hcO' : (schemeOfT (fun _ ↦ vS2) prog P17 vk).capOf (ht6 i) (zp6 i + occ6 i) = lv6 i := hlev.1
  have hoc' : (schemeOfT (fun _ ↦ vS2) prog P17 vk).occ (ht6 i) (zp6 i + occ6 i) = occ6 i := hlev.2
  have hci : (schemeOfT (fun _ ↦ vS2) prog P17 vk).capI (ht6 i) (zp6 i + occ6 i)
      (π.data.toList.drop (8 * (capW2 i - 5))) = ⟨ht6 i, zp6 i + occ6 i, lv6 i, cap2 π i⟩ := by
    simp only [Scheme.capI, Scheme.capBytes, hcO']
    rw [digestsOf_capOf6]
    rfl
  simp only [capEnt, hci]
  congr 2
  funext p
  rw [← projectedRow_wordOf6 _ rfl hoc', rows6, projectedRow, projectedRow, List.replicate_zero, List.nil_append]

private theorem srcsOp_eq_sourceList :
    srcsOp (V.capOfL vS2.levs) (V.occL vS2.levs) tPQ2 [] (V.widths vS2.sched)
      (Lvm6.V.hdrLen vS2) 1 (opsOf vS2.levs vS2.sched) = sourceList :=
  congrArg (fun f => srcsOp (V.capOfL vS2.levs) (V.occL vS2.levs) f [] (V.widths vS2.sched)
    (Lvm6.V.hdrLen vS2) 1 (opsOf vS2.levs vS2.sched)) tPQ2_eq_tEV

attribute [local irreducible] sourceList fillSources2 fillBld actualCopies copiesEV expected EVBldWords.fillTab semXIR

theorem front6_histEV {Φ : PhasesF}
    (hF : PhasesFollowF Φ P17 Lvm6.PQ2Params17.levsPQ2 K.RideP.EV.rideItemsEV (Lvm6.Ride.itemsOf Lvm6.PQ2Params17.s66PQ2))
    (hW : ∀ cl, QLen tPQ2 (Φ.whir P17 cl))
    {vk c : Digest} {π : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hE : (schemeOfT (fun _ ↦ vS2) (prog6F Φ) P17 vk).Ex (fun _ x h => (x, h)) c π L = some (x, h)) :
    ChainHistM msgs2 π L h ∧
      commits h = (List.range 3).map (fun i =>
        (ht6 i, zp6 i + occ6 i, fun p => List.replicate (zp6 i) 0 ++ rows6 i L (cap2 π i) p)) ∧
      List.Forall₂ (EvSrcM (schemeOfT (fun _ ↦ vS2) (prog6F Φ) P17 vk) msgs2 π L) sourceList h := by
  obtain ⟨a₁, hfm, hT⟩ := ex_runEV hE
  have hR : RSM msgs2 π L 1 (Lvm6.V.hdrLen vS2) 0 a₁ [] (π.data.toList.drop (Lvm6.V.hdrLen vS2)) [] :=
    ⟨rfl, by simp, Nat.zero_le _, hfm, rfl, fun j hj => absurd hj (by simp [samples])⟩
  obtain ⟨⟨hm, hct, hcaps⟩⟩ := (⟨frontD2_EV⟩ : Nonempty _)
  obtain ⟨hc, hcm, evs, he1, he2⟩ := trunM_front (schemeOfT (fun _ ↦ vS2) (prog6F Φ) P17 vk) (fun _ => rfl)
    msgs2 π L tPQ2 (prog6F Φ P17 vk x) (opsOf vS2.levs vS2.sched) (V.widths vS2.sched) 1 (Lvm6.V.hdrLen vS2) 0 a₁
    [] [] _ [] h (prog6F_schedEV hF vk x) (qlen_prog6F hF hW vk x)
    (fun k => by rw [nReads_nil, Nat.zero_add]; rfl) hR
    (by rw [msgs2, List.length_cons]; exact Nat.le_add_left 1 _) hm hct hT
  have hsrc : srcsOp (schemeOfT (fun _ ↦ vS2) (prog6F Φ) P17 vk).capOf
      (schemeOfT (fun _ ↦ vS2) (prog6F Φ) P17 vk).occ tPQ2 [] (V.widths vS2.sched)
      (Lvm6.V.hdrLen vS2) 1 (opsOf vS2.levs vS2.sched) = sourceList := srcsOp_eq_sourceList
  refine ⟨hc, ?_, by rw [he1, List.nil_append]; rw [List.map_nil, hsrc] at he2; exact he2⟩
  rw [hcm, show commits ([] : List Ev) = [] from rfl, List.nil_append]
  have hcaps' : capsOp (schemeOfT (fun _ ↦ vS2) (prog6F Φ) P17 vk).capOf
      (schemeOfT (fun _ ↦ vS2) (prog6F Φ) P17 vk).occ tPQ2
      (([] : List CapI).map shp) (V.widths vS2.sched) (Lvm6.V.hdrLen vS2) (opsOf vS2.levs vS2.sched) =
      (List.range 3).map (fun i => (ht6 i, zp6 i + occ6 i, 8 * (capW2 i - 5))) := hcaps
  rw [hcaps', List.map_map]
  refine List.map_congr_left fun i hi => ?_
  exact capEntEV (prog6F Φ) vk L π (List.mem_range.1 hi)

theorem n0_eqEV {S : Scheme} {ms : List (ℕ × ℕ)} {π : Proof} {L : Log} {h : List Ev}
    (hf : List.Forall₂ (EvSrcM S ms π L) sourceList h)
    {cl : StackClaim6} {N₀ : ℕ} {b : Bool} (hN : (whirPPQ2 cl).after (h.drop N₀) = some (.ret b)) :
    N₀ = 4127 := by
  have h1 := after_length _ (whirPPQ2_follows cl) hN
  have h2 := hf.length_eq
  have h3 := source_extent
  have h4 := fill_checks.1
  have hdrop : (sourceList.drop startEV).length = fillSources2.length := by
    rw [sources_match, fill_checks.2.1]
  rw [List.length_drop, fill_checks.2.2.1, h4] at hdrop
  have hpq : (opsOf Lvm6.PQ2Params17.levsPQ2 (Lvm6.Ride.itemsOf Lvm6.PQ2Params17.s66PQ2)).length = 825 := by
    decide +kernel
  rw [List.length_drop, hpq] at h1
  omega

/-! ## Level 1 (`tailPQ`) event positions -/

private theorem drawN_samples {γ : Type} {f : List E → VerifierProgram γ} {c : γ} :
    ∀ (n : ℕ) (l : List Ev), (Lvm6.drawN n f).after l = some (.ret c) →
      ∃ cs l', cs.length = n ∧ l = cs.map Ev.sample ++ l' ∧ (f cs).after l' = some (.ret c)
  | 0, l, h => ⟨[], l, rfl, rfl, h⟩
  | n + 1, l, h => by
    rcases l with _ | ⟨e, es⟩
    · simp [Lvm6.drawN, VerifierProgram.after] at h
    · cases e <;> simp [Lvm6.drawN, VerifierProgram.after] at h
      rename_i c₀
      obtain ⟨cs, l', hlen, rfl, hf⟩ := drawN_samples (f := fun cs ↦ f (c₀ :: cs)) n es h
      exact ⟨c₀ :: cs, l', by simp [hlen], rfl, hf⟩

private theorem readScalar_ev {l : List Ev} {x : E} (h : VerifierProgram.readScalar.after l = some (.ret x)) :
    l = [Ev.read x] := by
  rcases l with _ | ⟨e, es⟩
  · simp [VerifierProgram.readScalar, VerifierProgram.after] at h
  · cases e <;> simp [VerifierProgram.readScalar, VerifierProgram.after] at h
    obtain ⟨rfl, hret⟩ := after_ret_eq h
    cases hret
    rfl

private theorem sep_len {l : List Ev} {u : Unit} (h : chalE2.sep.after l = some (.ret u)) :
    l.length = 1 := by
  change (VerifierProgram.sampleChallenge.bind fun _ => VerifierProgram.ret ()).after l = some (.ret u) at h
  obtain ⟨c, l1, l2, rfl, h1, h2⟩ := after_bind_ret h
  obtain ⟨rfl, -⟩ := after_ret_eq h2
  rcases l1 with _ | ⟨e, es⟩
  · simp [VerifierProgram.sampleChallenge, VerifierProgram.after] at h1
  · cases e <;> simp [VerifierProgram.sampleChallenge, VerifierProgram.after] at h1
    obtain ⟨rfl, -⟩ := after_ret_eq h1
    rfl

private theorem commit_len {ht wd : ℕ} {l : List Ev} {u : Unit}
    (h : (VerifierProgram.readCommitment ht wd).after l = some (.ret u)) :
    l.length = 1 := by
  rcases l with _ | ⟨e, es⟩
  · simp [VerifierProgram.readCommitment, VerifierProgram.after] at h
  · cases e <;> simp [VerifierProgram.readCommitment, VerifierProgram.after] at h
    obtain ⟨rfl, -⟩ := after_ret_eq h.2
    rfl

private theorem require_len {P : Prop} [Decidable P] {l : List Ev} {u : Unit}
    (h : (VerifierProgram.require P).after l = some (.ret u)) :
    l = [] := by
  simp only [VerifierProgram.require] at h
  split_ifs at h
  · exact (after_ret_eq h).1
  · rcases l with _ | ⟨e, es⟩ <;> simp [VerifierProgram.after] at h

private theorem grp_samples (g k : ℕ) {l : List Ev} {xs : List E2}
    (h : (chalE2.grp g k).after l = some (.ret xs)) :
    l.length = k + 2 ∧ ∀ i : Fin (k + 1), ∃ c : E, l[(i : ℕ) + 1]? = some (Ev.sample c) ∧ gv xs i = e2OfE c := by
  change (Lvm6.grp6 g k).after l = some (.ret xs) at h
  unfold Lvm6.grp6 at h
  obtain ⟨x, l₁, l₂, rfl, h1, h2⟩ := after_bind_ret h
  obtain rfl := readScalar_ev h1
  rcases l₂ with _ | ⟨e, es⟩
  · simp [Lvm6.draws6, VerifierProgram.after] at h2
  · cases e <;> simp [Lvm6.draws6, VerifierProgram.after] at h2
    rename_i c0
    split_ifs at h2 with hpow
    · obtain ⟨cs, l', hlen, rfl, hf⟩ := drawN_samples k es h2
      obtain ⟨rfl, hret⟩ := after_ret_eq hf
      cases hret
      simp only [List.append_nil, List.singleton_append]
      refine ⟨by simp [hlen], fun i => ?_⟩
      cases hj : (i : ℕ) with
      | zero =>
        refine ⟨c0, by simp, ?_⟩
        simp [gv, hj]
      | succ j =>
        have hjl : j < cs.length := by omega
        refine ⟨cs[j], ?_, ?_⟩
        · simp [hjl]
        · simp [gv, hj, List.getD_eq_getElem?_getD, hjl]
    · rcases es with _ | ⟨e', es'⟩ <;> simp [VerifierProgram.after] at h2

private theorem query_len {i : ℕ} {ps : List ℕ} {l : List Ev} {rows : List (List BF64)}
    (h : (VerifierProgram.query i ps VerifierProgram.ret).after l = some (.ret rows)) :
    l.length = 1 := by
  rcases l with _ | ⟨e, es⟩
  · simp [VerifierProgram.after] at h
  · cases e <;> simp [VerifierProgram.after] at h
    obtain ⟨rfl, -⟩ := after_ret_eq h
    rfl

theorem tailPQ_ev_gen {n n' m' : ℕ} (L : TailIface E2 n n' m') (ks na ht wd i gs gQ : ℕ)
    (ok : (Fin (ks + 1) → E2) → Bool) (vals : List E2 → (Fin L.t → Fin n) → List (List BF64) → Fin L.t → E2)
    {l : List Ev} {o : TailOutPQ E2 ks L.t n}
    (h : (tailPQ L chalE2 ks na ht wd i gs gQ ok vals).after l = some (.ret o)) :
    l.length = L.nh + ks + na + L.kq + 10 ∧
    (∀ k < L.nh, ∃ x, l[k]? = some (Ev.read x) ∧ o.hi.getD k 0 = e2OfE x) ∧
    (∀ k : Fin (ks + 1), ∃ c, l[L.nh + 4 + (k : ℕ)]? = some (Ev.sample c) ∧ o.s k = e2OfE c) ∧
    (∀ k < na, ∃ x, l[L.nh + ks + 5 + k]? = some (Ev.read x) ∧ o.v.getD k 0 = e2OfE x) := by
  obtain ⟨hi, l1, r1, rfl, h1, hA⟩ := after_bind_ret h
  obtain ⟨_, l2, r2, rfl, h2, hB⟩ := after_bind_ret hA
  obtain ⟨_, l3, r3, rfl, h3, hC⟩ := after_bind_ret hB
  obtain ⟨_, l4, r4, rfl, h4, hD⟩ := after_bind_ret hC
  obtain ⟨sv, l5, r5, rfl, h5, hE⟩ := after_bind_ret hD
  obtain ⟨_, l6, r6, rfl, h6, hF⟩ := after_bind_ret hE
  obtain ⟨v, l7, r7, rfl, h7, hG⟩ := after_bind_ret hF
  obtain ⟨_, l8, r8, rfl, h8, hH⟩ := after_bind_ret hG
  obtain ⟨qv, l9, r9, rfl, h9, hI⟩ := after_bind_ret hH
  obtain ⟨rows, l10, r10, rfl, h10, hJ⟩ := after_bind_ret hI
  obtain ⟨rfl, hret⟩ := after_ret_eq hJ
  cases hret
  obtain ⟨hl1, hv1⟩ := readFs_run L.nh h1
  have hl2 : l2.length = 1 := sep_len h2
  have hl3 : l3.length = 1 := commit_len h3
  have hl4 : l4.length = 1 := sep_len h4
  obtain ⟨hl5, hv5⟩ := grp_samples gs ks h5
  have hl6 : l6 = [] := require_len h6
  obtain ⟨hl7, hv7⟩ := readFs_run na h7
  have hl8 : l8.length = 1 := sep_len h8
  obtain ⟨hl9, -⟩ := grp_samples gQ (L.kq + 1) h9
  have hl10 : l10.length = 1 := query_len h10
  subst hl6
  refine ⟨by simp [hl1, hl2, hl3, hl4, hl5, hl7, hl8, hl9, hl10]; omega, ?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨x, hx1, hx2⟩ := hv1 k hk
    exact ⟨x, by rw [List.getElem?_append_left (by omega)]; exact hx1, hx2⟩
  · intro k
    obtain ⟨c, hc1, hc2⟩ := hv5 k
    refine ⟨c, ?_, hc2⟩
    have hpre : (l1 ++ (l2 ++ (l3 ++ l4))).length = L.nh + 3 := by simp [hl1, hl2, hl3, hl4]
    have hidx : L.nh + 4 + (k : ℕ) = (l1 ++ (l2 ++ (l3 ++ l4))).length + ((k : ℕ) + 1) := by omega
    rw [show l1 ++ (l2 ++ (l3 ++ (l4 ++ (l5 ++ ([] ++ (l7 ++ (l8 ++ (l9 ++ (l10 ++ []))))))))) =
        (l1 ++ (l2 ++ (l3 ++ l4))) ++ (l5 ++ (l7 ++ (l8 ++ (l9 ++ l10)))) by simp [List.append_assoc]]
    rw [hidx, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left (by omega)]
    exact hc1
  · intro k hk
    obtain ⟨x, hx1, hx2⟩ := hv7 k hk
    refine ⟨x, ?_, hx2⟩
    have hpre : (l1 ++ (l2 ++ (l3 ++ (l4 ++ l5)))).length = L.nh + ks + 5 := by
      simp [hl1, hl2, hl3, hl4, hl5]; omega
    have hidx : L.nh + ks + 5 + k = (l1 ++ (l2 ++ (l3 ++ (l4 ++ l5)))).length + k := by omega
    rw [show l1 ++ (l2 ++ (l3 ++ (l4 ++ (l5 ++ ([] ++ (l7 ++ (l8 ++ (l9 ++ (l10 ++ []))))))))) =
        (l1 ++ (l2 ++ (l3 ++ (l4 ++ l5)))) ++ (l7 ++ (l8 ++ (l9 ++ l10))) by simp [List.append_assoc]]
    rw [hidx, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left (by omega)]
    exact hx1

theorem mid_seg_pq {h : List Ev} {N : ℕ} {rs : List (Rnd E2)}
    {o : TailOutPQ E2 159 mid1PQ_17.L.t (2 ^ 18)} {l' : List Ev}
    (hR : RunMidPQ (h.drop N) rs o l') :
    l' = h.drop (N + 28 + 259) ∧ rs.length = 4 ∧
    (∀ k < 4, ∃ c c' : E, h[N + 7 * k + 5]? = some (Ev.sample c) ∧ h[N + 7 * k + 6]? = some (Ev.sample c') ∧
      (rs.getD k default).α = e2OfE c ∧ (rs.getD k default).β = e2OfE c') ∧
    (∀ k < 4, ∃ x, h[N + 28 + k]? = some (Ev.read x) ∧ o.hi.getD k 0 = e2OfE x) ∧
    (∀ k : Fin 160, ∃ c, h[N + 36 + (k : ℕ)]? = some (Ev.sample c) ∧ o.s k = e2OfE c) ∧
    (∀ k < 80, ∃ x, h[N + 196 + k]? = some (Ev.read x) ∧ o.v.getD k 0 = e2OfE x) := by
  obtain ⟨l1, l3, hl, h1, h3⟩ := hR
  have a1 : l1.length = 28 := (after_length _ (follows_roundsP mid1PQ_17.g 4) h1).trans (by decide)
  obtain ⟨hlr, hrr⟩ := roundsP_run 4 h1
  obtain ⟨a3, hhi, hsmp, hv⟩ := tailPQ_ev_gen mid1PQ_17.L 159 (V2 bFmt).N.na mid1PQ_17.ht mid1PQ_17.wd
    mid1PQ_17.i mid1PQ_17.gs mid1PQ_17.gQ (V2 bFmt).N.smpOK (mid1PQ_17.vals rs) h3
  have hnh : mid1PQ_17.L.nh = 4 := rfl
  have hkq : mid1PQ_17.L.kq = 6 := rfl
  have hna : (V2 bFmt).N.na = 80 := rfl
  rw [hnh, hkq, hna] at a3
  rw [hnh] at hhi hsmp
  rw [hnh, hna] at hv
  have hg : ∀ j, h[N + j]? = (l1 ++ (l3 ++ l'))[j]? := fun j => by rw [← hl, List.getElem?_drop]
  refine ⟨?_, hlr, fun k hk => ?_, fun k hk => ?_, fun k => ?_, fun k hk => ?_⟩
  · have e : l' = (h.drop N).drop (l1.length + l3.length) := by
      rw [hl, ← List.append_assoc, List.drop_left' (by simp)]
    rw [e, List.drop_drop, a1, a3, Nat.add_assoc]
  · obtain ⟨c, c', hc1, hc2, hα, hβ⟩ := hrr k hk
    refine ⟨c, c', ?_, ?_, hα, hβ⟩
    · rw [Nat.add_assoc, hg, List.getElem?_append_left (by omega)]; exact hc1
    · rw [Nat.add_assoc, hg, List.getElem?_append_left (by omega)]; exact hc2
  · obtain ⟨x, hx1, hx2⟩ := hhi k hk
    refine ⟨x, ?_, hx2⟩
    rw [Nat.add_assoc, hg, List.getElem?_append_right (by omega), a1,
      show 28 + k - 28 = k by omega, List.getElem?_append_left (by omega)]
    exact hx1
  · obtain ⟨c, hc1, hc2⟩ := hsmp k
    refine ⟨c, ?_, hc2⟩
    rw [Nat.add_assoc, hg, List.getElem?_append_right (by omega), a1,
      show 36 + (k : ℕ) - 28 = 8 + (k : ℕ) by omega, List.getElem?_append_left (by omega)]
    exact hc1
  · obtain ⟨x, hx1, hx2⟩ := hv k hk
    refine ⟨x, ?_, hx2⟩
    rw [Nat.add_assoc, hg, List.getElem?_append_right (by omega), a1,
      show 196 + k - 28 = 168 + k by omega, List.getElem?_append_left (by omega)]
    exact hx1

/-! ## Bridging `EVBldTransport` & `EVBldWords.fillBld` to `FrontPQ2` -/

private theorem ev_atEV {S : Scheme} {π : Proof} {L : Log} {h : List Ev}
    (hf : List.Forall₂ (EvSrcM S msgs2 π L) sourceList h) {n : ℕ} {e : Ev} (he : h[n]? = some e) :
    EvSrcM S msgs2 π L (sourceList.getD n default) e := by
  obtain ⟨a, ha, hR⟩ := forall₂_getElem? hf n e he
  rw [List.getD_eq_getElem?_getD, ha, Option.getD_some]
  exact hR

private theorem sourceList_at_fill {j : ℕ} (_hj : j < 825) :
    sourceList[4127 + j]? = fillSources2[j]? := by
  have h1 : sourceList.drop 4127 = fillSources2 := by
    rw [sources_match, ← fill_checks.1, fill_checks.2.1]
  rw [← h1, List.getElem?_drop]

private theorem rawPair_eq_e2 {raw : Proof} (hsz : raw.size = 156920) {o : ℕ}
    (ho8 : o % 8 = 0) (ho : o + 16 ≤ 156920) :
    rawPair raw o = e2OfE (Lvm.FS.eOfBytes ((raw.data.toList.drop o).take 16)) := by
  have hpl : (packBytes raw.data.toList).length = (raw.size + 7) / 8 := by
    rw [packBytes_length, ← WitnessSending.size_eq_length]
  have k0 : Lvm.FS.kOfBytes ((raw.data.toList.drop o).take 16) = Lvm.FS.kOfBytes (raw.data.toList.drop o) := by
    rw [kOfBytes_decLE, kOfBytes_decLE, List.take_take]; rfl
  have k1 : Lvm.FS.kOfBytes (((raw.data.toList.drop o).take 16).drop 8) =
      Lvm.FS.kOfBytes (raw.data.toList.drop (o + 8)) := by
    rw [kOfBytes_decLE, kOfBytes_decLE]
    congr 1
    simp [List.drop_take, List.take_take, List.drop_drop]
  have h0 : wK (rawAt raw o) = Lvm.FS.kOfBytes (raw.data.toList.drop o) := by
    rw [rawAt, wK_packBytes6 _ (by omega), show 8 * (o / 8) = o by omega]
  have h1 : wK (rawAt raw (o + 8)) = Lvm.FS.kOfBytes (raw.data.toList.drop (o + 8)) := by
    rw [rawAt, wK_packBytes6 _ (by omega), show 8 * ((o + 8) / 8) = o + 8 by omega]
  unfold rawPair e2OfE
  rw [eOfBytes_limb0, eOfBytes_limb1, k0, k1, h0, h1]

private theorem rawSingle_eq_e2 {raw : Proof} (hsz : raw.size = 156920) {o : ℕ}
    (ho8 : o % 8 = 0) (ho : o + 8 ≤ 156920) :
    rawSingle raw o = e2OfE (Lvm.FS.eOfBytes ((raw.data.toList.drop o).take 8)) := by
  have hpl : (packBytes raw.data.toList).length = (raw.size + 7) / 8 := by
    rw [packBytes_length, ← WitnessSending.size_eq_length]
  have k0 : Lvm.FS.kOfBytes ((raw.data.toList.drop o).take 8) = Lvm.FS.kOfBytes (raw.data.toList.drop o) := by
    rw [kOfBytes_decLE, kOfBytes_decLE, List.take_take]; rfl
  have k1 : Lvm.FS.kOfBytes (((raw.data.toList.drop o).take 8).drop 8) = 0 := by
    rw [List.drop_take, show 8 - 8 = 0 by rfl, List.take_zero]
    rfl
  have h0 : wK (rawAt raw o) = Lvm.FS.kOfBytes (raw.data.toList.drop o) := by
    rw [rawAt, wK_packBytes6 _ (by omega), show 8 * (o / 8) = o by omega]
  have h1 : wK (0 : RecursionFast.Word) = 0 := rfl
  unfold rawSingle e2OfE
  rw [eOfBytes_limb0, eOfBytes_limb1, k0, k1, h0, h1]

private theorem smp_mem_eq_e2 {M : Mem} {raw : Proof} {L : Log}
    (hch : ∀ p, ckChain2 < p → p < EvChain.chainCut2 → ∀ a, fmAns (fsQM msgs2 raw) zeroDL L p = some a →
      ∀ m < 4, rd M (ansB + 4 * p + m) = (packBytes a.toList).getD m 0)
    {p : ℕ} (hp1 : ckChain2 < p) (hp2 : p < EvChain.chainCut2) {a : Digest}
    (ha : fmAns (fsQM msgs2 raw) zeroDL L p = some a) :
    Lvm6.X.rdE2 M (16793600 + 4 * p) = e2OfE (Lvm.FS.chalOf a) := by
  have hl : (packBytes a.toList).length = 4 := by rw [packBytes_length, Vector.length_toList]
  have c0 := hch p hp1 hp2 a ha 0 (by norm_num)
  have c1 := hch p hp1 hp2 a ha 1 (by norm_num)
  rw [Nat.add_zero] at c0
  rw [e2OfE_chalOf]
  unfold Lvm6.X.rdE2 rdK
  change (⟨wK (rd M (ansB + 4 * p)), wK (rd M (ansB + 4 * p + 1))⟩ : E2) = _
  rw [c0, c1, wK_packBytes6 _ (by omega), wK_packBytes6 _ (by omega)]
  rfl

private theorem restoreRowsEV {raw : Proof} {L : Log} {h : List Ev} {A B : Mem}
    (source : FrontReady2 A raw L)
    (comm : commits h = (List.range 3).map fun i =>
      (ht6 i, zp6 i + occ6 i, fun p => List.replicate (zp6 i) 0 ++ rows6 i L (cap2 raw i) p))
    (keep : ∀ y, 67108864 ≤ y → rd B y = rd A y) :
    RowsD B h := by
  unfold RowsD
  constructor
  · rw [comm, List.length_map, List.length_range]
  · intro i hi
    have q : (commits h).getD i default =
        (ht6 i, zp6 i + occ6 i, fun p => List.replicate (zp6 i) 0 ++ rows6 i L (cap2 raw i) p) := by
      rw [comm, List.getD_eq_getElem _ _ (by simpa only [List.length_map, List.length_range] using hi),
        List.getElem_map, List.getElem_range]
    rw [q]
    refine ⟨rfl, rfl, fun p t hz => ?_, fun p hp t ht => ?_⟩
    · rw [List.getD_append _ _ _ _ (by simpa only [List.length_replicate] using hz), List.getD_replicate]
      simp [hz]
    · have high : 67108864 ≤ wB6 i := by
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> decide
      let a := wB6 i + occ6 i * p + t
      have hA : rdK B a = rdK A a := by
        unfold rdK
        rw [keep a (by unfold a; omega)]
      change rdK B a = _
      rw [hA, source.1 i hi p hp t ht, List.getD_append_right _ _ _ _ (by simp only [List.length_replicate]; omega),
        List.length_replicate, Nat.add_sub_cancel_left]

private theorem mem_expected_ch {i k : ℕ} (hi : i < 2) (hk : k < if i = 0 then 5 else 4) :
    (4127 + baseD i + 7 * k + 5, FDep.ch i k) ∈ expected ∧
    (4127 + baseD i + 7 * k + 6, FDep.ch i k + 2) ∈ expected := by
  have hst : startEV = 4127 := fill_checks.1
  unfold expected
  rw [hst]
  constructor <;>
    exact List.mem_append.2 (Or.inl (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi,
      List.mem_flatMap.2 ⟨k, List.mem_range.2 hk, by simp⟩⟩))

private theorem mem_expected_hi {i k : ℕ} (hi : i < 2) (hk : k < if i = 0 then 5 else 4) :
    (4127 + baseD i + 7 * (if i = 0 then 5 else 4) + k, FDep.hi i + 2 * k) ∈ expected := by
  have hst : startEV = 4127 := fill_checks.1
  unfold expected
  rw [hst]
  exact List.mem_append.2 (Or.inr (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi,
    List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩⟩))

private theorem copies_of_fillBld (I : Array RecursionFast.Word) (c : Digest) (raw : Proof) (L : Log)
    (s : St) (sz : raw.size = 156920) (ready : FrontWordsReady s.M raw)
    (inv : Inv s.M) (space : 67108864 ≤ s.M.size)
    (e : Bool × ℕ × ℕ) (he : e ∈ actualCopies) :
    rd (semXIR I fillBld s).M e.2.2 = cpV (extractorInput c raw L).toArray s.M e := by
  have hmem : relocated e ∈ EVBldWords.fillTab := by
    have h1 : relocated e ∈ copiesEV := by rw [← deployed_map]; exact List.mem_map.mpr ⟨e, he, rfl⟩
    unfold EVBldWords.fillTab
    exact List.mem_append_left _ h1
  have hw := (fillFrame I s inv space).1 _ hmem
  rw [relocation_dst] at hw
  exact hw.trans (relocation_read I c raw L s sz ready e he)

private theorem req_smp_ev {M Mf : Mem} {S : Scheme} {c : Digest} {raw : Proof} {L : Log} {h : List Ev}
    (hf : List.Forall₂ (EvSrcM S msgs2 raw L) sourceList h)
    (hcopy : ∀ e ∈ actualCopies, rd M e.2.2 = cpV (extractorInput c raw L).toArray Mf e)
    (hch : ∀ p, ckChain2 < p → p < EvChain.chainCut2 → ∀ a, fmAns (fsQM msgs2 raw) zeroDL L p = some a →
      ∀ m < 4, rd Mf (ansB + 4 * p + m) = (packBytes a.toList).getD m 0)
    {n dst : ℕ} (hr : (n, dst) ∈ expected) {cc : E} (he : h[n]? = some (Ev.sample cc)) :
    Lvm6.X.rdE2 M dst = e2OfE cc := by
  have hev := ev_atEV hf he
  have hmem : ∀ e ∈ cpOf (sourceList.getD n default) dst, e ∈ actualCopies := fun e he' => by
    unfold actualCopies
    exact List.mem_flatMap.2 ⟨(n, dst), hr, he'⟩
  have hnr : 4127 ≤ n ∧ n < 4952 := by
    rw [fill_checks.2.2.2.1] at hr
    exact of_decide_eq_true (List.all_eq_true.mp fill_checks.2.2.2.2.2 _ hr)
  have hs_mem : sourceList.getD n default ∈ fillSources2 := by
    have h1 := sourceList_at_fill (j := n - 4127) (by omega)
    rw [show 4127 + (n - 4127) = n by omega] at h1
    have hlt : n - 4127 < fillSources2.length := by rw [fill_checks.2.2.1]; omega
    rw [List.getD_eq_getElem?_getD, h1, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact List.getElem_mem hlt
  have hval := List.all_eq_true.mp fillSources2_valid _ hs_mem
  revert hev hmem hval
  cases sourceList.getD n default with
  | smp p =>
    intro hev hmem hval
    obtain ⟨a, ha, rfl⟩ := hev
    obtain ⟨hp1, hp2⟩ := of_decide_eq_true hval
    have w0 := hcopy _ (hmem (true, ansB + 4 * p, dst) (by simp [cpOf]))
    have w1 := hcopy _ (hmem (true, ansB + 4 * p + 1, dst + 1) (by simp [cpOf]))
    simp only [cpV, ↓reduceIte] at w0 w1
    have hcell : Lvm6.X.rdE2 M dst = Lvm6.X.rdE2 Mf (16793600 + 4 * p) :=
      cellPair w0 w1
    exact hcell.trans (smp_mem_eq_e2 hch hp1 hp2 ha)
  | rd _ _ => intro hev; exact hev.elim
  | cap => intro hev; exact hev.elim
  | opn => intro hev; exact hev.elim

private theorem req_rd_ev {M Mf : Mem} {S : Scheme} {c : Digest} {raw : Proof} {L : Log} {h : List Ev}
    (hS : S.decE = Lvm.FS.eOfBytes) (hsz : raw.size = 156920)
    (hf : List.Forall₂ (EvSrcM S msgs2 raw L) sourceList h)
    (hcopy : ∀ e ∈ actualCopies, rd M e.2.2 = cpV (extractorInput c raw L).toArray Mf e)
    {n dst : ℕ} (hr : (n, dst) ∈ expected) {x : E} (he : h[n]? = some (Ev.read x)) :
    Lvm6.X.rdE2 M dst = e2OfE x := by
  have hev := ev_atEV hf he
  have hok := List.all_eq_true.mp requests_valid _ hr
  have hmem : ∀ e ∈ cpOf (sourceList.getD n default) dst, e ∈ actualCopies := fun e he' => by
    unfold actualCopies
    exact List.mem_flatMap.2 ⟨(n, dst), hr, he'⟩
  revert hev hok hmem
  cases sourceList.getD n default with
  | rd off w =>
    intro hev hok hmem
    simp only [srcOKAt, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨rfl, ho8⟩, hoz⟩ := hok
    have hx : x = Lvm.FS.eOfBytes ((raw.data.toList.drop off).take 16) := by rw [← hS]; exact hev
    subst hx
    have w0 := hcopy _ (hmem (false, 5 + off / 8, dst) (by simp [cpOf]))
    have w1 := hcopy _ (hmem (false, 5 + off / 8 + 1, dst + 1) (by simp [cpOf]))
    simp only [cpV, Bool.false_eq_true, ↓reduceIte] at w0 w1
    have hpl : (packBytes raw.data.toList).length = (raw.size + 7) / 8 := by
      rw [packBytes_length, ← WitnessSending.size_eq_length]
    have t0 : (extractorInput c raw L).toArray.getD (5 + off / 8) 0 = rawAt raw off := by
      rw [getD_toArray, tape_getD_proof c raw L (by omega), ← List.getD_eq_getElem _ 0]; rfl
    have t1 : (extractorInput c raw L).toArray.getD (5 + off / 8 + 1) 0 = rawAt raw (off + 8) := by
      rw [getD_toArray, show 5 + off / 8 + 1 = 5 + (off / 8 + 1) by omega,
        tape_getD_proof c raw L (by omega), ← List.getD_eq_getElem _ 0,
        show off / 8 + 1 = (off + 8) / 8 by omega]; rfl
    have hp : Lvm6.X.rdE2 M dst = rawPair raw off := by
      simp only [Lvm6.X.rdE2, rdK, w0, w1, t0, t1, rawPair]
    exact hp.trans (rawPair_eq_e2 hsz ho8 hoz)
  | smp _ => intro hev; exact hev.elim
  | cap => intro hev; exact hev.elim
  | opn => intro hev; exact hev.elim

/-- **Complete EV10 fill bridge**: running `EVBldWords.fillBld` on a `FrontReady2` state yields `FrontPQ2` and `n0_eqEV`. -/
theorem fillBld_of_frontReady {Φ : PhasesF}
    (hF : PhasesFollowF Φ P17 Lvm6.PQ2Params17.levsPQ2 K.RideP.EV.rideItemsEV (Lvm6.Ride.itemsOf Lvm6.PQ2Params17.s66PQ2))
    (hw : Φ.whir = whirAt whirPPQ2)
    {vk c : Digest} {raw : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hE : (schemeOfT (fun _ ↦ vS2) (prog6F Φ) P17 vk).Ex (fun _ x h => (x, h)) c raw L = some (x, h))
    (hsz : raw.size = 156920)
    (I : Array RecursionFast.Word) (front : St)
    (invF : Inv front.M) (outF : front.o = #[])
    (ready : FrontReady2 front.M raw L)
    (space : 67108864 ≤ front.M.size) :
    let filled := semXIR I fillBld front
    Inv filled.M ∧ filled.o = #[] ∧ filled.M.size = front.M.size ∧
    FrontPQ2 filled.M h ∧
    ∀ (cl : StackClaim6) (n : ℕ) (b : Bool), (whirPPQ2 cl).after (h.drop n) = some (.ret b) → n = 4127 := by
  dsimp only
  obtain ⟨-, comm, hist⟩ := front6_histEV hF (qlen_whirAtEV hw) hE
  obtain ⟨-, -, hInv, hOut, hSz⟩ := fillFrame I front invF space
  have hCopy : ∀ e ∈ actualCopies, rd (semXIR I fillBld front).M e.2.2 =
      cpV (extractorInput c raw L).toArray front.M e :=
    copies_of_fillBld I c raw L front hsz ready.2.2 invF space
  have hRows : RowsD (semXIR I fillBld front).M h :=
    restoreRowsEV ready comm (fun y hy => rowsPreserved I front invF space y hy)
  refine ⟨hInv, hOut.trans outF, hSz, ⟨hRows, ?_⟩, fun cl n b hN => n0_eqEV hist hN⟩
  intro rs0 o0 l1 rs1 o1 l2 hrm0 hrm1
  obtain ⟨hl1, hlen0, hrc0, hhi0⟩ := mid_seg mid0 hrm0
  have hl1' : l1 = h.drop 4205 := by
    rw [hl1]
    congr 1
  rw [hl1'] at hrm1
  obtain ⟨hl2, hlen1, hrc1, hhi1, hs1, hv1⟩ := mid_seg_pq hrm1
  have hl2' : l2 = h.drop 4492 := by rw [hl2]
  have hCh0 : ChF (semXIR I fillBld front).M 0 rs0 := by
    intro k hk
    change k < 5 at hk
    obtain ⟨c1, c2, h1, h2, hα, hβ⟩ := hrc0 k hk
    have hm := mem_expected_ch (i := 0) (k := k) (by norm_num) hk
    have hidx1 : 4127 + baseD 0 + 7 * k + 5 = 4127 + 7 * k + 5 := by simp [baseD]
    have hidx2 : 4127 + baseD 0 + 7 * k + 6 = 4127 + 7 * k + 6 := by simp [baseD]
    rw [hidx1] at hm; rw [hidx2] at hm
    have hget : ((rs0.map fun r => (r.α, r.β)).getD k (0, 0)) = ((rs0.getD k default).α, (rs0.getD k default).β) := by
      rw [List.getD_eq_getElem _ _ (by simp [hlen0]; exact hk), List.getElem_map,
        List.getD_eq_getElem _ _ (by omega)]
    rw [hget, hα, hβ]
    exact ⟨req_smp_ev hist hCopy ready.2.1 hm.1 h1, req_smp_ev hist hCopy ready.2.1 hm.2 h2⟩
  have hCh1 : ChF (semXIR I fillBld front).M 1 rs1 := by
    intro k hk
    change k < 4 at hk
    obtain ⟨c1, c2, h1, h2, hα, hβ⟩ := hrc1 k hk
    have hm := mem_expected_ch (i := 1) (k := k) (by norm_num) hk
    have hb1 : baseD 1 = 78 := rfl
    have hidx1 : 4127 + baseD 1 + 7 * k + 5 = 4205 + 7 * k + 5 := by rw [hb1]
    have hidx2 : 4127 + baseD 1 + 7 * k + 6 = 4205 + 7 * k + 6 := by rw [hb1]
    rw [hidx1] at hm; rw [hidx2] at hm
    have hget : ((rs1.map fun r => (r.α, r.β)).getD k (0, 0)) = ((rs1.getD k default).α, (rs1.getD k default).β) := by
      rw [List.getD_eq_getElem _ _ (by simp [hlen1]; exact hk), List.getElem_map,
        List.getD_eq_getElem _ _ (by omega)]
    rw [hget, hα, hβ]
    exact ⟨req_smp_ev hist hCopy ready.2.1 hm.1 h1, req_smp_ev hist hCopy ready.2.1 hm.2 h2⟩
  have hHi0 : HiF (semXIR I fillBld front).M 0 o0.hi := by
    intro k hk
    obtain ⟨x0, hx1, hx2⟩ := hhi0 k hk
    have hm := mem_expected_hi (i := 0) (k := k) (by norm_num) hk
    have hidx : 4127 + baseD 0 + 7 * 5 + k = 4127 + 7 * 5 + k := by simp [baseD]
    rw [show (if (0 : ℕ) = 0 then 5 else 4) = 5 from rfl, hidx] at hm
    rw [hx2]
    exact req_rd_ev rfl hsz hist hCopy hm hx1
  have hHi1 : HiF (semXIR I fillBld front).M 1 o1.hi := by
    intro k hk
    obtain ⟨x1, hx1, hx2⟩ := hhi1 k hk
    have hm := mem_expected_hi (i := 1) (k := k) (by norm_num) hk
    have hb1 : baseD 1 = 78 := rfl
    have hidx : 4127 + baseD 1 + 7 * 4 + k = 4205 + 28 + k := by rw [hb1]
    rw [show (if (1 : ℕ) = 0 then 5 else 4) = 4 from rfl, hidx] at hm
    rw [hx2]
    exact req_rd_ev rfl hsz hist hCopy hm hx1
  refine ⟨hCh0, hCh1, hHi0, hHi1, ?_⟩
  have ⟨hlenC, hC⟩ := hRows
  obtain ⟨c2_1, -, -, c2_4⟩ := hC 2 (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact holdsW_rows (i := 2) (h := 17) (by omega) c2_1 rfl rfl c2_4
  · intro k
    obtain ⟨cc, hcc1, hcc2⟩ := hs1 k
    have hidx : 4205 + (36 + (k : ℕ)) = 4127 + (sLocal + (k : ℕ)) := by simp [sLocal]; omega
    rw [Nat.add_assoc, hidx] at hcc1
    have hev' := ev_atEV hist hcc1
    have hs_eq : sourceList.getD (4127 + (sLocal + (k : ℕ))) default = Src.smp (823 + (k : ℕ)) := by
      have h1 := sourceList_at_fill (j := sLocal + (k : ℕ)) (by simp [sLocal]; omega)
      rw [List.getD_eq_getElem?_getD, h1]
      let L := (fillSources2.drop sLocal).take 160
      have hlen : L.length = 160 := by simp [L, fill_checks.2.2.1, sLocal]
      have hklt : (k : ℕ) < L.length := by omega
      have hm : (L[(k : ℕ)], (k : ℕ)) ∈ L.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hklt)
      have ha : L[(k : ℕ)] = Src.smp (823 + (k : ℕ)) := of_decide_eq_true (List.all_eq_true.mp l1Samples _ hm)
      have hget : fillSources2[sLocal + (k : ℕ)]? = some L[(k : ℕ)] := by
        have := List.getElem?_eq_getElem hklt
        rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop] at this
        exact this
      rw [hget, ha, Option.getD_some]
    rw [hs_eq] at hev'
    obtain ⟨a, ha, rfl⟩ := hev'
    rw [hcc2]
    exact (allSamples I front invF space k k.isLt).trans
      (smp_mem_eq_e2 ready.2.1 (by unfold ckChain2; omega) (by unfold EvChain.chainCut2; omega) ha)
  · intro k hk
    obtain ⟨xx, hxx1, hxx2⟩ := hv1 k hk
    have hidx : 4205 + (196 + k) = 4127 + (vLocal + k) := by simp [vLocal]; omega
    rw [Nat.add_assoc, hidx] at hxx1
    have hev' := ev_atEV hist hxx1
    have hs_eq : sourceList.getD (4127 + (vLocal + k)) default = Src.rd (105376 + 16 * k) 16 := by
      have h1 := sourceList_at_fill (j := vLocal + k) (by simp [vLocal]; omega)
      rw [List.getD_eq_getElem?_getD, h1]
      let L := (fillSources2.drop vLocal).take 80
      have hlen : L.length = 80 := by simp [L, fill_checks.2.2.1, vLocal]
      have hklt : k < L.length := by omega
      have hm : (L[k], k) ∈ L.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hklt)
      have ha : L[k] = Src.rd (105376 + 16 * k) 16 := of_decide_eq_true (List.all_eq_true.mp l1Values _ hm)
      have hget : fillSources2[vLocal + k]? = some L[k] := by
        have := List.getElem?_eq_getElem hklt
        rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop] at this
        exact this
      rw [hget, ha, Option.getD_some]
    rw [hs_eq] at hev'
    have hxx : xx = Lvm.FS.eOfBytes ((raw.data.toList.drop (105376 + 16 * k)).take 16) := hev'
    rw [hxx2, hxx]
    exact (allAnswers I front invF space ready.2.2 k hk).trans
      (rawPair_eq_e2 hsz (by omega) (by omega))
  · intro k hk ev hev_l2
    have hkn : k < 454 := hk
    rw [hl2', List.getElem?_drop] at hev_l2
    have hidx : 4492 + k = 4127 + (365 + k) := by omega
    rw [hidx] at hev_l2
    have hev := ev_atEV hist hev_l2
    have hfs : fillSources2[365 + k]? = some (fillSources2[365 + k]'(by rw [fill_checks.2.2.1]; omega)) :=
      List.getElem?_eq_getElem (by rw [fill_checks.2.2.1]; omega)
    set src := fillSources2[365 + k]'(by rw [fill_checks.2.2.1]; omega)
    have hsrc_eq : sourceList.getD (4127 + (365 + k)) default = src := by
      have h1 := sourceList_at_fill (j := 365 + k) (by omega)
      rw [List.getD_eq_getElem?_getD, h1, hfs, Option.getD_some]
    have hval := List.all_eq_true.mp fillSources2_valid src (List.getElem_mem _)
    have hcell := allEvents I front invF space ready.2.2 k hkn src hfs
    rw [hsrc_eq] at hev
    cases ev with
    | read x =>
      cases hsc : src with
      | rd o w =>
        rw [hsc] at hev hval hcell
        obtain ⟨hw816, ho8, how⟩ := of_decide_eq_true hval
        have hx : x = Lvm.FS.eOfBytes ((raw.data.toList.drop o).take w) := hev
        subst hx
        change Lvm6.X.rdE2 (semXIR I fillBld front).M (33602000 + 2 * k) = _
        rw [hcell]
        rcases hw816 with rfl | rfl
        · exact rawSingle_eq_e2 hsz ho8 how
        · exact rawPair_eq_e2 hsz ho8 how
      | smp _ => rw [hsc] at hev; exact hev.elim
      | cap => rw [hsc] at hev; exact hev.elim
      | opn => rw [hsc] at hev; exact hev.elim
    | sample c0 =>
      cases hsc : src with
      | smp p =>
        rw [hsc] at hev hval hcell
        obtain ⟨hp1, hp2⟩ := of_decide_eq_true hval
        obtain ⟨a, ha, rfl⟩ := hev
        change Lvm6.X.rdE2 (semXIR I fillBld front).M (33602000 + 2 * k) = _
        rw [hcell]
        exact smp_mem_eq_e2 ready.2.1 hp1 hp2 ha
      | rd _ _ => rw [hsc] at hev; exact hev.elim
      | cap => rw [hsc] at hev; exact hev.elim
      | opn => rw [hsc] at hev; exact hev.elim
    | commit _ _ _ => trivial
    | query _ => trivial
    | grind _ => trivial

end EVHistFill

#print axioms EVHistFill.front6_histEV
#print axioms EVHistFill.n0_eqEV
#print axioms EVHistFill.fillBld_of_frontReady
