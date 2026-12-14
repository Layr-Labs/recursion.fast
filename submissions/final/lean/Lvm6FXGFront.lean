-- New for P17F (LEAN stream, X): the extractor's front at the final shape `P17H` tied to the history of the final
-- magic's scheme `schemeGM` (twin of `Lvm6XFront6`, namespace `Lvm6.XG`): after both parses and `frontIRG`, the heap
-- holds the five committed rows of `commits h` at `wB6 i` and the history's challenges at the chain's answer cells.
import Lvm6FXGInd
import Lvm6FXFront
import Lvm6UnionRef
import Lvm6XFrontIn

/-!
# The front at `P17H` on an accepted proof's tape

* `capW6` (`P17H`'s cap words), `pL6`, **`frontD`** (kernel: the walk at `P17H`), **`levD`**.
* `cap6`, **`capEnt6`** (the history's record of commitment `i`), **`Ex_hdrGM`**, **`ex_run`** (for `schemeGM`).
* `srcsD` (the `P17H` replay's sources), **`front6_hist`**.
* **`frontStG`** (both parses, then `frontIRG`), `preOutG_eq`, **`front6_sem`**, **`front6_heap`**.
-/

set_option autoImplicit false

namespace Lvm6.XG

open RecursionFast Lvm Lvm.X Lvm.FS
open LeanVM.Protocol.Compile (Ev VerifierProgram commits)
open LeanVM.Parameters (E2 e2OfE)
open Lvm6.X
open Lvm6.Cert (schemeGM)

/-! ## The geometry at `P17H` -/

/-- Level `i`'s cap at `P17H`: tape word `5 + off/8` (`off` = 824, 61,888, 110,816, 136,032). -/
def capW6 : ℕ → ℕ
  | 0 => 108
  | 1 => 7741
  | 2 => 13857
  | _ => 17009

/-- The tape word of the log count at `P17H`. -/
def pL6 : ℕ := 21008

/-- **The walk at `P17H`** (kernel): the chain's messages, contiguity, the caps at `capW6`, their levels. -/
theorem frontD :
    (msgs6 P17H).drop 1 = msgsOp (V.capOfL P17H.levs) (V.occL P17H.levs) tPG [] (V.widths (sched6 P17H))
      (hdrLen P17H) 0 (opsOf P17H.levs (sched6 P17H)) ∧
    contigOp (V.capOfL P17H.levs) [] (V.widths (sched6 P17H)) 0 (opsOf P17H.levs (sched6 P17H)) = true ∧
    capsOp (V.capOfL P17H.levs) (V.occL P17H.levs) tPG [] (V.widths (sched6 P17H)) (hdrLen P17H)
      (opsOf P17H.levs (sched6 P17H)) = (List.range 4).map (fun i => (ht6 i, zp6 i + occ6 i, 8 * (capW6 i - 5))) ∧
    (List.range 4).all (fun i => V.capOfL P17H.levs (ht6 i) (zp6 i + occ6 i) == lv6 i &&
      V.occL P17H.levs (ht6 i) (zp6 i + occ6 i) == occ6 i && 5 ≤ capW6 i) = true := by
  unfold msgs6
  decide +kernel

/-- Level `i`'s shape at `P17H`: cap level `lv6 i`, `occ6 i` occupied words. -/
theorem levD {i : ℕ} (hi : i < 4) : V.capOfL P17H.levs (ht6 i) (zp6 i + occ6 i) = lv6 i ∧
    V.occL P17H.levs (ht6 i) (zp6 i + occ6 i) = occ6 i ∧ 5 ≤ capW6 i := by
  have h := List.all_eq_true.1 frontD.2.2.2 i (List.mem_range.2 hi)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-! ## The history's commitments -/

/-- Level `i`'s cap as π carries it at `P17H`. -/
def cap6 (π : Proof) (i : ℕ) : List Digest := capOf6 π (8 * (capW6 i - 5)) (lv6 i)

/-- **The history's record of commitment `i`** at `P17H`: W1's padded row, the leaf's words `rows6` after `zp6 i`
zeros. -/
theorem capEnt6 (prog : Shape → Digest → List UInt8 → VerifierProgram Bool) (vk : Digest) (L : Log)
    (π : Proof) {i : ℕ} (hi : i < 4) :
    capEnt (schemeGM prog vk) L π (ht6 i, zp6 i + occ6 i, 8 * (capW6 i - 5)) =
      (ht6 i, zp6 i + occ6 i, fun p => List.replicate (zp6 i) 0 ++ rows6 i L (cap6 π i) p) := by
  obtain ⟨hcO, hoc, -⟩ := levD hi
  have hcO' : (schemeGM prog vk).capOf (ht6 i) (zp6 i + occ6 i) = lv6 i := hcO
  have hoc' : (schemeGM prog vk).occ (ht6 i) (zp6 i + occ6 i) = occ6 i := hoc
  have hci : (schemeGM prog vk).capI (ht6 i) (zp6 i + occ6 i) (π.data.toList.drop (8 * (capW6 i - 5))) =
      ⟨ht6 i, zp6 i + occ6 i, lv6 i, cap6 π i⟩ := by
    simp only [Scheme.capI, Scheme.capBytes, hcO']
    rw [digestsOf_capOf6]
    rfl
  simp only [capEnt, hci]
  congr 2
  funext p
  rw [← readRowG_wordOf6 _ rfl hoc', rows6, readRowG, readRowG, List.replicate_zero, List.nil_append]

/-! ## The replay `Ex` returns -/

/-- The header bytes `schemeGM`'s `Ex` replays are the first `hdrLen` bytes of the proof. -/
theorem Ex_hdrGM {prog : Shape → Digest → List UInt8 → VerifierProgram Bool} {vk c : Digest} {π : Proof}
    {L : Log} {x : List UInt8} {h : List Ev}
    (hE : (schemeGM prog vk).Ex (fun _ x h => (x, h)) c π L = some (x, h)) :
    x = π.data.toList.take (V.hdrLen (toV P17H)) ∧ V.hdrLen (toV P17H) ≤ π.size := by
  unfold Scheme.Ex at hE
  have hh : (schemeGM prog vk).hdr π = V.hdr6 (toV P17H) π := rfl
  rw [hh] at hE
  by_cases hs : V.hdrLen (toV P17H) ≤ π.size
  · rw [V.hdr6, if_pos hs] at hE
    refine ⟨?_, hs⟩
    try dsimp only at hE
    split_ifs at hE
    obtain ⟨e₀, -, hE⟩ := Option.bind_eq_some_iff.mp hE
    obtain ⟨e₁, -, hE⟩ := Option.bind_eq_some_iff.mp hE
    obtain ⟨r, -, hr⟩ := Option.bind_eq_some_iff.mp hE
    split_ifs at hr
    cases hr
    rfl
  · rw [V.hdr6, if_neg hs] at hE
    cases hE

/-- **`Ex` returns `(x, h)` after an accepting replay** from the seed's answer (chain position 1) on the body. -/
theorem ex_run {prog : Shape → Digest → List UInt8 → VerifierProgram Bool} {vk c : Digest} {π : Proof}
    {L : Log} {x : List UInt8} {h : List Ev}
    (hE : (schemeGM prog vk).Ex (fun _ x h => (x, h)) c π L = some (x, h)) :
    ∃ a₁, fmAns (fsQ6 P17H π) zeroDL L 1 = some a₁ ∧
      (schemeGM prog vk).trun L (prog P17H vk x) a₁ [] [] (π.data.toList.drop (hdrLen P17H)) [] =
        some (true, h) := by
  obtain ⟨hx, -⟩ := Ex_hdrGM hE
  subst hx
  unfold Scheme.Ex at hE
  have hh : (schemeGM prog vk).hdr π = V.hdr6 (toV P17H) π := rfl
  rw [hh] at hE
  by_cases hs : V.hdrLen (toV P17H) ≤ π.size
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
    rw [fmAns6_one P17H vk (fun _ _ => true), fmAns6_zero]
    have h0' : L.find? (fun e => decide (e.1 = Lvm.FS.toQ V.q06)) = some e₀ := h0
    rw [h0', Option.map_some, Option.bind_some]
    have h1' : L.find? (fun e => decide (e.1 = (V.scheme6V (toV P17H) vk fun _ _ => true).seedQ e₀.2
        (π.data.toList.take (hdrLen P17H)))) = some e₁ := h1
    rw [h1', Option.map_some]
  · rw [V.hdr6, if_neg hs] at hE
    cases hE

/-! ## The history at `P17H` -/

/-- **The sources of the `P17H` replay's events**, from π offset `hdrLen` and chain position 1. -/
def srcsD : List Src :=
  srcsOp (V.capOfL P17H.levs) (V.occL P17H.levs) tPG [] (V.widths (sched6 P17H)) (hdrLen P17H) 1
    (opsOf P17H.levs (sched6 P17H))

/-- **The replayed history at `P17H`**: its challenges are the chain's, its five commitments are W1's padded rows
of the five caps π carries, and every event is its source's (`srcsD`). -/
theorem front6_hist {Φ : Phases} (hF : PhasesFollow Φ P17H) (hW : ∀ cl, QLen tPG (Φ.whir P17H cl))
    {vk c : Digest} {π : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hE : (schemeGM (prog6 Φ) vk).Ex (fun _ x h => (x, h)) c π L = some (x, h)) :
    ChainHist P17H π L h ∧
      commits h = (List.range 4).map (fun i =>
        (ht6 i, zp6 i + occ6 i, fun p => List.replicate (zp6 i) 0 ++ rows6 i L (cap6 π i) p)) ∧
      List.Forall₂ (EvSrc (schemeGM (prog6 Φ) vk) P17H π L) srcsD h := by
  obtain ⟨a₁, hfm, hT⟩ := ex_run hE
  have hR : RS P17H π L 1 (hdrLen P17H) 0 a₁ [] (π.data.toList.drop (hdrLen P17H)) [] :=
    ⟨rfl, by simp, Nat.zero_le _, hfm, rfl, fun j hj => absurd hj (by simp [samples])⟩
  obtain ⟨⟨hm, hct, hcaps, -⟩⟩ := (⟨frontD⟩ : Nonempty _)
  obtain ⟨hc, hcm, evs, he1, he2⟩ := trun_front (schemeGM (prog6 Φ) vk) (fun _ => rfl) P17H π L tPG
    (prog6 Φ P17H vk x) (opsOf P17H.levs (sched6 P17H)) (V.widths (sched6 P17H)) 1 (hdrLen P17H) 0 a₁ [] [] _ [] h
    (prog6_sched Φ hF vk x) (qlen_prog6G hF hW vk x) (fun k => by rw [nReads_nil, Nat.zero_add]; rfl) hR
    (by simp [msgs6]) hm hct hT
  refine ⟨hc, ?_, by rw [he1, List.nil_append]; exact he2⟩
  rw [hcm, show commits ([] : List Ev) = [] from rfl, List.nil_append]
  have hcaps' : capsOp (schemeGM (prog6 Φ) vk).capOf (schemeGM (prog6 Φ) vk).occ tPG
      (([] : List CapI).map shp) (V.widths (sched6 P17H)) (hdrLen P17H) (opsOf P17H.levs (sched6 P17H)) =
      (List.range 4).map (fun i => (ht6 i, zp6 i + occ6 i, 8 * (capW6 i - 5))) := hcaps
  rw [hcaps', List.map_map]
  refine List.map_congr_left fun i hi => ?_
  exact capEnt6 (prog6 Φ) vk L π (List.mem_range.1 hi)

/-! ## The machine: both parses, then the front -/

/-- The four Merkle inversions at `P17H` in this namespace's names (`readsIRG`, `rfl`). -/
def readsIR6 : XIR :=
  .seq (read6IR 0 bX6 pL6 (capW6 0) (wB6 0)) (.seq (read6IR 1 bX6 pL6 (capW6 1) (wB6 1))
    (.seq (read6IR 2 bX6 pL6 (capW6 2) (wB6 2)) (read6IR 3 bX6 pL6 (capW6 3) (wB6 3))))

/-- `frontIRG` in this namespace's names. -/
theorem frontIRG_eq : frontIRG = .seq (idxIR4 bX6 pL6) (.seq (chain6 P17H) readsIR6) := rfl

/-- **The state after both parses and the front** (`preOutG frontIRG descG inp` runs `descG` from it). -/
def frontStG (inp : List Word) : St :=
  semXIR inp.toArray frontIRG (semXIR inp.toArray (parseIR pzG)
    (semXIR inp.toArray (parseIR pz6) (initSt (mem6 + mpwX * inp.length))))

/-- `preOutG_eq` (twin at `P17H`). -/
theorem preOutG_eq (descG : XIR) (inp : List Word) :
    preOutG frontIRG descG inp = semXIR inp.toArray descG (frontStG inp) := rfl

/-- `hasOut_frontIRG` (twin at `P17H`). -/
theorem hasOut_frontIRG : hasOut frontIRG = false := by
  simp only [frontIRG, readsIRG, readGG, chain6, chainIR, hasOut, hasOut_storesIR]
  decide

section Machine

variable {c : Digest} {π : Proof} {L : Log}

/-- One level's reads at `P17H` from a state that holds the index. -/
theorem read6_step (hs : π.size = pzG) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64) (s : St) (hM : Inv s.M)
    (hsz : bX6 + L.length + L.length ≤ s.M.size) {i : ℕ} (hi : i < 4) (s₂ : St) (hM₂ : Inv s₂.M)
    (hsz₂ : s₂.M.size = s.M.size)
    (hX₂ : ∀ a < L.length, rd s₂.M (bX6 + a) =
      rd (semXIR (extractorInput c π L).toArray (idxIR4 bX6 pL6) s).M (bX6 + a)) :
    (∀ p < 2 ^ ht6 i, ∀ t < occ6 i,
      rdK (semXIR (extractorInput c π L).toArray (read6IR i bX6 pL6 (capW6 i) (wB6 i)) s₂).M
        (wB6 i + occ6 i * p + t) = (rows6 i L (cap6 π i) p).getD t 0) ∧
    (∀ y, regs ≤ y → (y < wB6 i ∨ wB6 i + occ6 i * 2 ^ ht6 i ≤ y) →
      rd (semXIR (extractorInput c π L).toArray (read6IR i bX6 pL6 (capW6 i) (wB6 i)) s₂).M y = rd s₂.M y) ∧
    (∀ a < L.length, rd (semXIR (extractorInput c π L).toArray (read6IR i bX6 pL6 (capW6 i) (wB6 i)) s₂).M
      (bX6 + a) = rd (semXIR (extractorInput c π L).toArray (idxIR4 bX6 pL6) s).M (bX6 + a)) ∧
    Inv (semXIR (extractorInput c π L).toArray (read6IR i bX6 pL6 (capW6 i) (wB6 i)) s₂).M ∧
    (semXIR (extractorInput c π L).toArray (read6IR i bX6 pL6 (capW6 i) (wB6 i)) s₂).M.size = s.M.size := by
  have h5 := (levD hi).2.2
  have hnum : 8 * (capW6 i - 5) + 32 * 2 ^ lv6 i ≤ pzG ∧ capW6 i + 4 * 2 ^ lv6 i < 2 ^ 62 ∧ regs ≤ wB6 i ∧
      wB6 i + occ6 i * 2 ^ ht6 i ≤ bX6 := by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      simp only [capW6, lv6, ht6, occ6, wB6, bX6, pzG, regs] <;> norm_num
  obtain ⟨n1, n2, n3, n4⟩ := hnum
  have hcap : ∀ e (he : e < (cap6 π i).length), ∀ m < 4,
      (extractorInput c π L).toArray.getD (capW6 i + 4 * e + m) 0 = (packBytes (cap6 π i)[e].toList).getD m 0 := by
    intro e he m hm
    have := capOf6_tape c π L (a := capW6 i - 5) (lv := lv6 i) (by rw [hs]; exact n1) e he m hm
    rw [show capW6 i = 5 + (capW6 i - 5) by omega]
    exact this
  obtain ⟨r1, r2, r3, r4⟩ := read6IR_sem (i := i) (bX := bX6) (pL := pL6) (by simp [regs, bX6])
    (by simp [bX6]) (by simp [pL6]) c π L (by rw [hs]; rfl) hq ht s hM hsz s₂ hM₂ (by rw [hsz₂]; omega) hX₂
    (capOf6_length _ _ _) n2 hcap n3 n4
  exact ⟨r1, r2, fun a ha => (r3 a ha).trans (hX₂ a ha), r4, by rw [size_sem, hsz₂]⟩

/-- **The front's machine facts at `P17H`**: after both parses and the front, `Inv`, no output, the five levels'
rows at `wB6 i`, the chain's answers at `ansB + 4p`. -/
theorem front6_sem (hs : π.size = pzG) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64) (hS : ¬ StateHit L) :
    Inv (frontStG (extractorInput c π L)).M ∧ (frontStG (extractorInput c π L)).o = #[] ∧
    (∀ i < 4, ∀ p < 2 ^ ht6 i, ∀ t < occ6 i,
      rdK (frontStG (extractorInput c π L)).M (wB6 i + occ6 i * p + t) = (rows6 i L (cap6 π i) p).getD t 0) ∧
    (∀ p < nCh6 P17H, ∀ a, fmAns (fsQ6 P17H π) zeroDL L p = some a → ∀ m < 4,
      rd (frontStG (extractorInput c π L)).M (ansB + 4 * p + m) = (packBytes a.toList).getD m 0) := by
  have hreg : regs ≤ mem6 := by simp only [regs, mem6]; norm_num
  have h0 : Inv (initSt (mem6 + mpwX * (extractorInput c π L).length)).M :=
    inv_initSt (Nat.le_add_right_of_le hreg)
  have hO : (frontStG (extractorInput c π L)).o = #[] := by
    rw [frontStG, sem_o _ _ _ hasOut_frontIRG, parse_o, parse_o, initSt_o]
  suffices H : Inv (frontStG (extractorInput c π L)).M ∧
      (∀ i < 4, ∀ p < 2 ^ ht6 i, ∀ t < occ6 i,
        rdK (frontStG (extractorInput c π L)).M (wB6 i + occ6 i * p + t) = (rows6 i L (cap6 π i) p).getD t 0) ∧
      (∀ p < nCh6 P17H, ∀ a, fmAns (fsQ6 P17H π) zeroDL L p = some a → ∀ m < 4,
        rd (frontStG (extractorInput c π L)).M (ansB + 4 * p + m) = (packBytes a.toList).getD m 0) from
    ⟨H.1, hO, H.2.1, H.2.2⟩
  have hM₀' := inv_sem (extractorInput c π L).toArray (wf_parseIR pz6) h0
  have hM₀ := inv_sem (extractorInput c π L).toArray (wf_parseIR pzG) hM₀'
  have hz₀ : (semXIR (extractorInput c π L).toArray (parseIR pzG) (semXIR (extractorInput c π L).toArray
      (parseIR pz6) (initSt (mem6 + mpwX * (extractorInput c π L).length)))).M.size =
      mem6 + mpwX * (extractorInput c π L).length := by
    rw [size_sem, size_sem, initSt_M, size_runPrims, Array.size_replicate]
  rw [frontStG, frontIRG_eq, readsIR6]
  repeat rw [semXIR_seq]
  generalize semXIR (extractorInput c π L).toArray (parseIR pzG) (semXIR (extractorInput c π L).toArray
    (parseIR pz6) (initSt (mem6 + mpwX * (extractorInput c π L).length))) = s₀ at hM₀ hz₀ ⊢
  have hlog := log_le_input c π L
  have hsz : bX6 + L.length + L.length ≤ s₀.M.size := by
    rw [hz₀]; simp only [mem6, bX6, mpwX]; omega
  -- the index, the chain
  have hM₁ := inv_sem (extractorInput c π L).toArray (wf_idxIR4 bX6 pL6) hM₀
  have hz₁ := size_sem (extractorInput c π L).toArray (idxIR4 bX6 pL6) s₀
  obtain ⟨cA, cK⟩ := chain6_sem P17H chainOK6_P17H c π L (hs.trans pzG_eq) hq ht hS _ hM₁
    (by rw [hz₁, hz₀]; simp only [chEnd, mem6]; omega)
  have hM₂ := inv_sem (extractorInput c π L).toArray wf_chain6G hM₁
  have hz₂ : (semXIR (extractorInput c π L).toArray (chain6 P17H)
      (semXIR (extractorInput c π L).toArray (idxIR4 bX6 pL6) s₀)).M.size = s₀.M.size := by
    rw [size_sem, size_sem]
  have hX₂ : ∀ a < L.length, rd (semXIR (extractorInput c π L).toArray (chain6 P17H)
      (semXIR (extractorInput c π L).toArray (idxIR4 bX6 pL6) s₀)).M (bX6 + a) =
      rd (semXIR (extractorInput c π L).toArray (idxIR4 bX6 pL6) s₀).M (bX6 + a) := fun a _ =>
    cK _ (by simp only [regs, bX6]; omega) (Or.inr (by simp only [chEnd, bX6]; omega))
  generalize semXIR (extractorInput c π L).toArray (chain6 P17H)
    (semXIR (extractorInput c π L).toArray (idxIR4 bX6 pL6) s₀) = s₂ at cA cK hM₂ hz₂ hX₂ ⊢
  -- the four reads
  obtain ⟨a0, f0, x0, m0, z0⟩ := read6_step hs hq ht s₀ hM₀ hsz (i := 0) (by norm_num) s₂ hM₂ hz₂ hX₂
  generalize semXIR (extractorInput c π L).toArray (read6IR 0 bX6 pL6 (capW6 0) (wB6 0)) s₂ = t0
    at a0 f0 x0 m0 z0 ⊢
  obtain ⟨a1, f1, x1, m1, z1⟩ := read6_step hs hq ht s₀ hM₀ hsz (i := 1) (by norm_num) t0 m0 z0 x0
  generalize semXIR (extractorInput c π L).toArray (read6IR 1 bX6 pL6 (capW6 1) (wB6 1)) t0 = t1
    at a1 f1 x1 m1 z1 ⊢
  obtain ⟨a2, f2, x2, m2, z2⟩ := read6_step hs hq ht s₀ hM₀ hsz (i := 2) (by norm_num) t1 m1 z1 x1
  generalize semXIR (extractorInput c π L).toArray (read6IR 2 bX6 pL6 (capW6 2) (wB6 2)) t1 = t2
    at a2 f2 x2 m2 z2 ⊢
  obtain ⟨a3, f3, -, m3, -⟩ := read6_step hs hq ht s₀ hM₀ hsz (i := 3) (by norm_num) t2 m2 z2 x2
  generalize semXIR (extractorInput c π L).toArray (read6IR 3 bX6 pL6 (capW6 3) (wB6 3)) t2 = t3
    at a3 f3 m3 ⊢
  -- below `wB6 k`, the later reads keep the heap
  have k1 : ∀ y, regs ≤ y → y < wB6 1 → rd t3.M y = rd t0.M y := fun y hy hy' => by
    rw [f3 y hy (Or.inl (by simp only [wB6] at hy' ⊢; omega)),
      f2 y hy (Or.inl (by simp only [wB6] at hy' ⊢; omega)), f1 y hy (Or.inl hy')]
  have k2 : ∀ y, regs ≤ y → y < wB6 2 → rd t3.M y = rd t1.M y := fun y hy hy' => by
    rw [f3 y hy (Or.inl (by simp only [wB6] at hy' ⊢; omega)), f2 y hy (Or.inl hy')]
  have k3 : ∀ y, regs ≤ y → y < wB6 3 → rd t3.M y = rd t2.M y := fun y hy hy' => f3 y hy (Or.inl hy')
  refine ⟨m3, fun i hi p hp t htt => ?_, fun p hp a ha m hm => ?_⟩
  · have hy : ∀ k, i < k → k < 4 → wB6 i + occ6 i * p + t < wB6 k := by
      intro k hik hk
      have hpt : occ6 i * p + t < occ6 i * 2 ^ ht6 i := by
        calc occ6 i * p + t < occ6 i * p + occ6 i := by omega
          _ = occ6 i * (p + 1) := by ring
          _ ≤ occ6 i * 2 ^ ht6 i := Nat.mul_le_mul_left _ hp
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
      rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl <;>
        simp only [wB6, occ6, ht6] at hpt ⊢ <;> omega
    have hr : regs ≤ wB6 i + occ6 i * p + t := by
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
        simp only [wB6, regs] <;> omega
    unfold rdK
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    · rw [k1 _ hr (hy 1 (by norm_num) (by norm_num))]; exact a0 p hp t htt
    · rw [k2 _ hr (hy 2 (by norm_num) (by norm_num))]; exact a1 p hp t htt
    · rw [k3 _ hr (hy 3 (by norm_num) (by norm_num))]; exact a2 p hp t htt
    · exact a3 p hp t htt
  · have hn := chainOK6_P17H.nCh
    norm_num at hn
    have hy : ansB + 4 * p + m < wB6 0 := by simp only [ansB, wB6]; omega
    have hr : regs ≤ ansB + 4 * p + m := by simp only [ansB, regs]; omega
    rw [k1 _ hr (by simp only [wB6] at hy ⊢; omega), f0 _ hr (Or.inl hy)]
    exact cA p hp a ha m hm

end Machine

/-! ## The front on the history -/

/-- **`front6_heap` at `P17H`**: on the tape of an `S` proof of `pzG` bytes whose `schemeGM` replay returns
`(x, h)`, a log with no state hit and the tape's size facts, after both parses and `frontIRG`: `Inv`, no output, the
five commitments' rows at `wB6 i`, the history's samples at the chain's answer cells. -/
theorem front6_heap {Φ : Phases} (hF : PhasesFollow Φ P17H) (hW : ∀ cl, QLen tPG (Φ.whir P17H cl))
    {vk c : Digest} {π : Proof} {L : Log} {x : List UInt8} {h : List Ev}
    (hE : (schemeGM (prog6 Φ) vk).Ex (fun _ x h => (x, h)) c π L = some (x, h)) (hs : π.size = pzG)
    (hq : ∀ e ∈ L, e.1.size < 2 ^ 64) (ht : (extractorInput c π L).length ≤ 2 ^ 64) (hS : ¬ StateHit L) :
    Inv (frontStG (extractorInput c π L)).M ∧ (frontStG (extractorInput c π L)).o = #[] ∧
    (commits h).length = 4 ∧
    (∀ i < 4, ((commits h).getD i default).1 = ht6 i ∧ ((commits h).getD i default).2.1 = zp6 i + occ6 i ∧
      (∀ p, (((commits h).getD i default).2.2 p).length = zp6 i + occ6 i) ∧
      (∀ p, ∀ t < zp6 i, (((commits h).getD i default).2.2 p).getD t 0 = 0) ∧
      ∀ p < 2 ^ ht6 i, ∀ t < occ6 i, rdK (frontStG (extractorInput c π L)).M (wB6 i + occ6 i * p + t) =
        (((commits h).getD i default).2.2 p).getD (zp6 i + t) 0) ∧
    (∀ j (hj : j < (samples h).length), j + 2 < nCh6 P17H ∧
      Lvm6.X.rdE2 (frontStG (extractorInput c π L)).M (ansB + 4 * (j + 2)) = e2OfE (samples h)[j]) := by
  obtain ⟨hc, hcm, -⟩ := front6_hist hF hW hE
  obtain ⟨m1, m2, m3, m4⟩ := front6_sem (c := c) hs hq ht hS
  refine ⟨m1, m2, by rw [hcm]; simp, fun i hi => ?_, fun j hj => ?_⟩
  · have hg : (commits h).getD i default =
        (ht6 i, zp6 i + occ6 i, fun p => List.replicate (zp6 i) 0 ++ rows6 i L (cap6 π i) p) := by
      rw [hcm, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
    rw [hg]
    refine ⟨rfl, rfl, fun p => by simp [rows6], fun p t htz => ?_, fun p hp t htt => ?_⟩
    · rw [List.getD_append _ _ _ _ (by simpa using htz), List.getD_replicate]
      simp [htz]
    · rw [m3 i hi p hp t htt, List.getD_append_right _ _ _ _ (by simp), List.length_replicate,
        Nat.add_sub_cancel_left]
  · obtain ⟨a, ha1, ha2, ha3⟩ := hc j hj
    refine ⟨ha3, ?_⟩
    have w0 := m4 (j + 2) ha3 a ha1 0 (by norm_num)
    have w1 := m4 (j + 2) ha3 a ha1 1 (by norm_num)
    have hl : (packBytes a.toList).length = 4 := by rw [packBytes_length, Vector.length_toList]
    rw [ha2, e2OfE_chalOf]
    unfold Lvm6.X.rdE2 rdK
    rw [Nat.add_zero] at w0
    rw [w0, show ansB + 4 * (j + 2) + 1 = ansB + 4 * (j + 2) + 1 from rfl, w1,
      wK_packBytes6 _ (by omega), wK_packBytes6 _ (by omega)]
    rfl

end Lvm6.XG
