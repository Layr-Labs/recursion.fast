-- M-c7k: step 1 of `LayeredEdenLaw2`, the scheme layer: the replayed history of the stage-2 scheme
-- `schemeOfT (fun _ ↦ vS2) (prog6R Φ) P17` (`Lvm6XFront6.front6_hist`'s copy over `vS2`, `msgs2`, `PhasesR`). New.
import SmallCapsHistM
import SmallCapsEden2
import Lvm6XFrontIn
import Lvm6RideSched2
/-!
# The replayed history at stage 2

Stage 1's descent uses the replay `ex` only through `front6_hist` (in `SmallCapsFillFacts.fillFacts`): the history's
challenges are the chain's, its commitments are the caps' rows, and every event is its source's (`srcsD`). Here the
same at stage 2, where the scheme is `schemeOfT (fun _ ↦ vS2) (prog6R Φ) P17`:
* **`fsQS2_eqM`**: the stage-2 query map `fsQS2 msg2` is `fsQM msgs2`; **`nCh2_eqM`**.
* **`fmAns2_one`**, **`ex_run2`**: `Ex` returns `(x, h)` after an accepting replay from chain position 1 on the body
  `π[hdrLen vS2, |π|)`.
* **`frontD2`** (`decide +kernel`): the walk over `vS2`'s schedule has `msgs2`'s messages, no opening splits a buffer,
  and the three caps are at π offsets `8 (capW2 i − 5)`.
* **`qlen_prog6R`**, **`prog6R_sched2`**: the stage-2 program opens `tPD i` positions and follows `vS2.sched`.
* **`cap2`**, **`capEnt2`**, **`front6_hist2`** (the history), **`n0_eq2`** (the opening starts at `ND2`).
-/

set_option autoImplicit false

namespace Multiproof.SmallCapsX2

open RecursionFast Lvm Lvm.X Lvm.FS Lvm6 Lvm6.X
open LeanVM.Protocol.Compile (Ev VerifierProgram commits)
open Multiproof.SmallCaps2 (vS2 msgs2 msg2 nCh2)
open Multiproof.SmallCapsS2 (fsQS2)

/-- The stage-2 query map is `fsQM msgs2`. -/
theorem fsQS2_eqM : fsQS2 msg2 = fsQM msgs2 := rfl

theorem nCh2_eqM : nCh2 = nChM msgs2 := rfl

theorem fmAnsM_zero (ms : List (ℕ × ℕ)) (π : Proof) (L : Log) :
    fmAns (fsQM ms π) zeroDL L 0 = (L.find? fun e => e.1 = Lvm.FS.toQ V.q06).map Prod.snd := by
  simp only [fmAns, fsQM, if_pos]

/-- **The seed query** at stage 2: the previous answer, then the header `π[0, hdrLen vS2)`. -/
theorem fsQM2_one (π : Proof) (a : Digest) :
    fsQM msgs2 π 1 a = Lvm.FS.toQ (a.toList ++ π.data.toList.take (Lvm6.V.hdrLen vS2)) := by
  have hm : msgM msgs2 1 = (0, Lvm6.V.hdrLen vS2) := rfl
  rw [fsQM, if_neg (by decide), hm]
  apply ByteArray.ext
  simp only [ByteArray.data_append, ByteArray.data_extract, Lvm.FS.toQ, digestBytes]
  apply Array.ext'
  simp [Array.toList_append, Array.toList_extract, List.extract_eq_take_drop]
  all_goals rfl

/-- **Position 1 is the seed's first answer** at stage 2. -/
theorem fmAns2_one (vk : Digest) (dec : List UInt8 → List V.Val → Bool) (π : Proof) (L : Log) :
    fmAns (fsQM msgs2 π) zeroDL L 1 = (fmAns (fsQM msgs2 π) zeroDL L 0).bind fun a₀ =>
      (L.find? fun e => e.1 = (V.scheme6V vS2 vk dec).seedQ a₀ (π.data.toList.take (Lvm6.V.hdrLen vS2))).map
        Prod.snd := by
  show ((fmAns (fsQM msgs2 π) zeroDL L 0).bind fun st => (L.find? fun e => e.1 = fsQM msgs2 π 1 st).map Prod.snd) = _
  congr 1
  funext a₀
  rw [fsQM2_one]
  rfl

/-- **`Ex` returns `(x, h)` after an accepting replay** at stage 2 (`ex_run`'s copy). -/
theorem ex_run2 {prog : Shape → Digest → List UInt8 → VerifierProgram Bool} {vk c : Digest} {π : Proof}
    {L : Log} {x : List UInt8} {h : List Ev}
    (hE : (schemeOfT (fun _ ↦ vS2) prog P17 vk).Ex (fun _ x h => (x, h)) c π L = some (x, h)) :
    ∃ a₁, fmAns (fsQM msgs2 π) zeroDL L 1 = some a₁ ∧
      (schemeOfT (fun _ ↦ vS2) prog P17 vk).trun L (prog P17 vk x) a₁ [] []
        (π.data.toList.drop (Lvm6.V.hdrLen vS2)) [] = some (true, h) := by
  obtain ⟨hx, -⟩ := Ex_hdr2 hE
  subst hx
  unfold Scheme.Ex at hE
  have hh : (schemeOfT (fun _ ↦ vS2) prog P17 vk).hdr π = V.hdr6 vS2 π := rfl
  rw [hh] at hE
  by_cases hs : Lvm6.V.hdrLen vS2 ≤ π.size
  · rw [V.hdr6, if_pos hs] at hE
    try dsimp only at hE
    split_ifs at hE
    obtain ⟨e₀, h0, hE⟩ := Option.bind_eq_some_iff.mp hE
    obtain ⟨e₁, h1, hE⟩ := Option.bind_eq_some_iff.mp hE
    obtain ⟨⟨b, h'⟩, hr, hE⟩ := Option.bind_eq_some_iff.mp hE
    split_ifs at hE with hr1
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hE)
    have hb : b = true := hr1
    subst hb
    refine ⟨e₁.2, ?_, hr⟩
    rw [fmAns2_one vk (fun _ _ => true), fmAnsM_zero]
    have h0' : L.find? (fun e => decide (e.1 = Lvm.FS.toQ V.q06)) = some e₀ := h0
    rw [h0', Option.map_some, Option.bind_some]
    have h1' : L.find? (fun e => decide (e.1 = (V.scheme6V vS2 vk fun _ _ => true).seedQ e₀.2
        (π.data.toList.take (Lvm6.V.hdrLen vS2)))) = some e₁ := h1
    rw [h1', Option.map_some]
  · rw [V.hdr6, if_neg hs] at hE
    cases hE

set_option maxRecDepth 200000 in
/-- **The walk at stage 2** (`frontD`'s copy over `vS2`, one `decide +kernel`). -/
theorem frontD2 :
    msgs2.drop 1 = msgsOp (V.capOfL vS2.levs) (V.occL vS2.levs) tPD [] (V.widths vS2.sched)
      (Lvm6.V.hdrLen vS2) 0 (opsOf vS2.levs vS2.sched) ∧
    contigOp (V.capOfL vS2.levs) [] (V.widths vS2.sched) 0 (opsOf vS2.levs vS2.sched) = true ∧
    capsOp (V.capOfL vS2.levs) (V.occL vS2.levs) tPD [] (V.widths vS2.sched) (Lvm6.V.hdrLen vS2)
      (opsOf vS2.levs vS2.sched) = (List.range 3).map (fun i => (ht6 i, zp6 i + occ6 i, 8 * (capW2 i - 5))) ∧
    (List.range 3).all (fun i => decide (5 ≤ capW2 i)) = true := by
  decide +kernel

/-- The middle phase's items open nothing. -/
theorem noOpn_ride : noOpnB (opsOf P17.levs K.RideP.rideItems) = true := by
  decide +kernel

/-- **The stage-2 program's queries open `tPD i` positions** (`qlen_prog6`'s copy). -/
theorem qlen_prog6R {Φ : PhasesR} (hF : PhasesFollowR Φ P17 (opsOf P17.levs K.RideP.rideItems))
    (hW : ∀ cl, QLen tPD (Φ.whir P17 cl)) (vk : Digest) (x : List UInt8) : QLen tPD (prog6R Φ P17 vk x) := by
  obtain ⟨n1, -, -, -, n5⟩ := noOpn_parts
  unfold prog6R rest6R batchJR
  exact QLen.bind' (qlen_of_follows hF.commit (noOpn_of _ n1)) fun _ ↦
    QLen.bind' (qlen_of_follows (hF.ride _) (noOpn_of _ noOpn_ride)) fun _ ↦
    QLen.bind' (QLen.bind' (qlen_of_follows (follows_require _) (noOpn_of [] rfl)) fun _ ↦
      qlen_of_follows (hF.ring _ _) (noOpn_of _ n5)) fun _ ↦ hW _

/-- **The stage-2 program follows `vS2`'s schedule.** -/
theorem prog6R_sched2 {Φ : PhasesR} (hF : PhasesFollowR Φ P17 (opsOf P17.levs K.RideP.rideItems))
    (vk : Digest) (x : List UInt8) : Follows (prog6R Φ P17 vk x) (opsOf vS2.levs vS2.sched) := by
  have h := prog6R_sched hF vk x
  rw [schedR_eq, K.RideP.sched2_items] at h
  exact h

/-- Level `i`'s cap as a stage-2 proof carries it. -/
def cap2 (π : Proof) (i : ℕ) : List Digest := capOf6 π (8 * (capW2 i - 5)) (lv6 i)

open Multiproof.TruncatedMerkle in
/-- **The history's record of commitment `i`** at stage 2 (`capEnt6`'s copy). -/
theorem capEnt2 (prog : Shape → Digest → List UInt8 → VerifierProgram Bool) (vk : Digest) (L : Log)
    (π : Proof) {i : ℕ} (hi : i < 3) :
    capEnt (schemeOfT (fun _ ↦ vS2) prog P17 vk) L π (ht6 i, zp6 i + occ6 i, 8 * (capW2 i - 5)) =
      (ht6 i, zp6 i + occ6 i, fun p => List.replicate (zp6 i) 0 ++ rows6 i L (cap2 π i) p) := by
  obtain ⟨hcO, hoc, -⟩ := levD hi
  have hcO' : (schemeOfT (fun _ ↦ vS2) prog P17 vk).capOf (ht6 i) (zp6 i + occ6 i) = lv6 i := hcO
  have hoc' : (schemeOfT (fun _ ↦ vS2) prog P17 vk).occ (ht6 i) (zp6 i + occ6 i) = occ6 i := hoc
  have hci : (schemeOfT (fun _ ↦ vS2) prog P17 vk).capI (ht6 i) (zp6 i + occ6 i)
      (π.data.toList.drop (8 * (capW2 i - 5))) = ⟨ht6 i, zp6 i + occ6 i, lv6 i, cap2 π i⟩ := by
    simp only [Scheme.capI, Scheme.capBytes, hcO']
    rw [digestsOf_capOf6]
    rfl
  simp only [capEnt, hci]
  congr 2
  funext p
  rw [← projectedRow_wordOf6 _ rfl hoc', rows6, projectedRow, projectedRow, List.replicate_zero, List.nil_append]

/-- **The replayed history at stage 2** (`front6_hist`'s copy): its challenges are the stage-2 chain's
(`fsQM msgs2 = fsQS2 msg2`), its three commitments are W1's padded rows of the caps π carries at `capW2`, and
every event is its source's (`srcsD2`). -/
theorem front6_hist2 {Φ : PhasesR} (hF : PhasesFollowR Φ P17 (opsOf P17.levs K.RideP.rideItems))
    (hW : ∀ cl, QLen tPD (Φ.whir P17 cl))
    {vk c : Digest} {π : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hE : (schemeOfT (fun _ ↦ vS2) (prog6R Φ) P17 vk).Ex (fun _ x h => (x, h)) c π L = some (x, h)) :
    ChainHistM msgs2 π L h ∧
      commits h = (List.range 3).map (fun i =>
        (ht6 i, zp6 i + occ6 i, fun p => List.replicate (zp6 i) 0 ++ rows6 i L (cap2 π i) p)) ∧
      List.Forall₂ (EvSrcM (schemeOfT (fun _ ↦ vS2) (prog6R Φ) P17 vk) msgs2 π L) srcsD2 h := by
  obtain ⟨a₁, hfm, hT⟩ := ex_run2 hE
  have hR : RSM msgs2 π L 1 (Lvm6.V.hdrLen vS2) 0 a₁ [] (π.data.toList.drop (Lvm6.V.hdrLen vS2)) [] :=
    ⟨rfl, by simp, Nat.zero_le _, hfm, rfl, fun j hj => absurd hj (by simp [samples])⟩
  obtain ⟨⟨hm, hct, hcaps, -⟩⟩ := (⟨frontD2⟩ : Nonempty _)
  obtain ⟨hc, hcm, evs, he1, he2⟩ := trunM_front (schemeOfT (fun _ ↦ vS2) (prog6R Φ) P17 vk) (fun _ => rfl)
    msgs2 π L tPD (prog6R Φ P17 vk x) (opsOf vS2.levs vS2.sched) (V.widths vS2.sched) 1 (Lvm6.V.hdrLen vS2) 0 a₁
    [] [] _ [] h (prog6R_sched2 hF vk x) (qlen_prog6R hF hW vk x)
    (fun k => by rw [nReads_nil, Nat.zero_add]; rfl) hR
    (by rw [msgs2, List.length_cons]; exact Nat.le_add_left 1 _) hm hct hT
  refine ⟨hc, ?_, by rw [he1, List.nil_append]; exact he2⟩
  rw [hcm, show commits ([] : List Ev) = [] from rfl, List.nil_append]
  have hcaps' : capsOp (schemeOfT (fun _ ↦ vS2) (prog6R Φ) P17 vk).capOf
      (schemeOfT (fun _ ↦ vS2) (prog6R Φ) P17 vk).occ tPD
      (([] : List CapI).map shp) (V.widths vS2.sched) (Lvm6.V.hdrLen vS2) (opsOf vS2.levs vS2.sched) =
      (List.range 3).map (fun i => (ht6 i, zp6 i + occ6 i, 8 * (capW2 i - 5))) := hcaps
  rw [hcaps', List.map_map]
  refine List.map_congr_left fun i hi => ?_
  exact capEnt2 (prog6R Φ) vk L π (List.mem_range.1 hi)

/-- **The opening starts at `ND2`** (`n0_eq`'s copy). -/
theorem n0_eq2 {S : Scheme} {ms : List (ℕ × ℕ)} {π : Proof} {L : Log} {h : List Ev}
    (hf : List.Forall₂ (EvSrcM S ms π L) srcsD2 h)
    {cl : StackClaim6} {N₀ : ℕ} {b : Bool} (hN : (Whir.whirP cl).after (h.drop N₀) = some (.ret b)) :
    N₀ = ND2 := by
  have h1 := after_length _ (Whir.whirP_follows_opsD cl) hN
  have h2 := hf.length_eq
  have h3 : srcsD2.length = (opsOf vS2.levs vS2.sched).length := length_srcsOp _ _ _ _ _ _ _ _
  have h4 := fill_ok.2.2.2.2.1
  rw [List.length_drop, Lvm6.X.opsD_eq] at h1
  unfold ND2
  omega

#print axioms front6_hist2
#print axioms n0_eq2

end Multiproof.SmallCapsX2
