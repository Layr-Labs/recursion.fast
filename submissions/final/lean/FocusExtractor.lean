-- Focus fast extractor. Adapted from ArthurOstapenko bdf611d.
import FocusMachine
import FocusVerify
import Lvm6XBClose
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000
namespace Lvm6.FocusWire
open RecursionFast Lvm Lvm.X Lvm.FS Lvm.T Lvm6.Whir Lvm6.FD Lvm6.X Lvm.Nb
open LeanVM.Protocol.Compile (Ev VerifierProgram commits)
open LeanVM.Parameters (E E2 e2OfE)
open Lvm6.XB (rndB)
def pzB : ℕ := 76656
theorem focus_raw : pzB = piLenOfB focusShape := shape_size.symm
def msgsB : List (ℕ × ℕ) := seedMsg6 focusShape :: msgsAux (levsB focusShape) (sched6B focusShape) (hdrLen focusShape) 0

/-- The message of chain position `p ≥ 1`. -/
def msgB (p : ℕ) : ℕ × ℕ := msgsB.getD (p - 1) (0, 0)

/-- The scan's targets: `q₀` and one per message (`372`). -/
def nChB : ℕ := msgsB.length + 1

/-- A message is lane-aligned, inside a `pzB`-byte proof and its query within `queryCap`. -/
def msgOkB (m : ℕ × ℕ) : Bool := m.1 % 8 == 0 && m.2 % 8 == 0 && m.1 + m.2 ≤ pzB && 32 + m.2 ≤ queryCap

theorem chainOKB : msgsB.all msgOkB = true ∧ nChB = 353 ∧ pzB < 2 ^ 32 := by
  refine ⟨?_, ?_, by decide⟩
  · unfold msgsB msgOkB; decide +kernel
  · unfold nChB msgsB; decide +kernel

def tPB (i : ℕ) : ℕ := ((levsB focusShape).getD i default).t

def srcsB : List Src :=
  srcsOp (V.capOfL (levsB focusShape)) (V.occL (levsB focusShape)) tPB [] (V.widths (sched6B focusShape)) 824 1
    (opsOf (levsB focusShape) (sched6B focusShape))

def tailOps2B (nh ht wd ko kq i nBind : ℕ) : List Op :=
  List.replicate nh .rd ++ ([.cap ht wd] ++ ([.smp] ++ ((.rd :: List.replicate ((ko + 1) + ko + 1) .smp) ++
    ([.rd] ++ ([.rd] ++ (((.rd :: List.replicate (kq + 1) .smp) ++ ([.opn i] ++ [])) ++
      (List.replicate nBind .rd ++ ([] ++ ([.smp] ++ ((.rd :: List.replicate (0 + 1) .smp) ++ []))))))))))

/-- **The two mid-level tails** (`A3b-W6+7A` next heights 25, 24; widths 32, 32; `ko = [15, 11]`, `kq = [5, 3]`, `nBind = [336, 256]`). -/
def tailsB : ℕ → List Op
  | 0 => tailOps2B 6 25 32 15 5 0 336
  | _ => tailOps2B 4 24 32 11 3 1 256

/-- **The 3-level opening's operations** (fold `[6, 4, 4]`, 260 final scalars + `.smp` bind + 3 draws + `opn 2`, `tail = 0`). -/
def opsB : List Op :=
  (List.replicate 6 roundOps).flatten ++ (tailsB 0 ++
  ((List.replicate 4 roundOps).flatten ++ (tailsB 1 ++
  ((List.replicate 4 roundOps).flatten ++ (List.replicate (2 ^ 8 + 4) .rd ++
    ([.smp] ++ ((.rd :: List.replicate (2 + 1) .smp) ++ [.opn 2])))))))

def tlDB (i : ℕ) : ℕ := (tailsB i).length

/-- Level `i`'s first event in the opening's log. -/
def baseDB : ℕ → ℕ
  | 0 => 0
  | i + 1 => baseDB i + 7 * rndB i + tlDB i

/-- The opening's first event in the history at Shape B (`751`). -/
def NDB : ℕ := 751

theorem NDB_eq : NDB = (opsOf (levsB focusShape) (sched6B focusShape)).length - opsB.length := by decide +kernel

/-- Segment 1 of `reqsB`: 3 levels' challenge pairs. -/
def reqsB1 : List (ℕ × ℕ) :=
  (List.range 3).flatMap fun i ↦ (List.range (rndB i)).flatMap fun k ↦
    [(NDB + baseDB i + 7 * k + 5, FDep.ch i k), (NDB + baseDB i + 7 * k + 6, FDep.ch i k + 2)]

/-- Segment 2 of `reqsB`: 2 mid levels' high parts. -/
def reqsB2 : List (ℕ × ℕ) :=
  (List.range 2).flatMap fun i ↦ (List.range (rndB i)).map fun k ↦
    (NDB + baseDB i + 7 * rndB i + k, FDep.hi i + 2 * k)

/-- Segment 3 of `reqsB`: 260 final scalars. -/
def reqsB3 : List (ℕ × ℕ) :=
  (List.range 260).map fun k ↦ (NDB + baseDB 2 + 7 * 4 + k, FDep.s + 2 * k)

/-- **The requests**: 3 levels' `(6+4+4)*2 = 28` challenges + 2 mid levels' `(6+4) = 10` high parts + `260` final scalars. -/
def reqsB : List (ℕ × ℕ) := reqsB1 ++ reqsB2 ++ reqsB3

/-- **The copies** (`596` word copies). -/
def fillTabB : List (Bool × ℕ × ℕ) := reqsB.flatMap fun r ↦ cpOf (srcsB.getD r.1 default) r.2

/-- **The fill block**. -/
def fillIRB : XIR := cpsIR fillTabB

def reqOKB (r : ℕ × ℕ) : Bool :=
  match srcsB.getD r.1 default with
  | .smp p => decide (p < nChB)
  | .rd off w => decide (w = 16) && decide (off % 8 = 0) && decide (off + 16 ≤ pzB)
  | _ => false

private theorem reqsB_strict :
    idxStrict NDB reqsB1 = true ∧ idxStrict NDB reqsB2 = true ∧ idxStrict NDB reqsB3 = true := by
  decide +kernel

private theorem checkResolvedB :
    checkResolved pzB nChB 596 (resolve3Fast (srcsB.drop NDB) NDB reqsB1 reqsB2 reqsB3) = true := by
  decide +kernel

theorem fillTab_factsB : fillTabB.all (cpOK 33554432 67108864) = true ∧
    sortedLt (fillTabB.map fun e ↦ e.2.2) = true ∧ reqsB.all reqOKB = true ∧ fillTabB.length = 596 ∧
    0 < opsB.length ∧ opsB.length ≤ (opsOf (levsB focusShape) (sched6B focusShape)).length := by
  obtain ⟨hm1, hm2, hm3⟩ := reqsB_strict
  obtain ⟨h1, h2, h3, h4⟩ := checkResolvedFast_spec (srcs := srcsB) (slice := srcsB.drop NDB) rfl hm1 hm2 hm3 checkResolvedB
  have hND := NDB_eq
  have hNDv : NDB = 751 := rfl
  have hopsPos : 0 < opsB.length := by decide +kernel
  exact ⟨h1, h2, h3, h4, hopsPos, by omega⟩

theorem fill_okB : fillTabB.all (cpOK 33554432 67108864) = true ∧ (fillTabB.map fun e ↦ e.2.2).Nodup ∧
    reqsB.all reqOKB = true ∧ srcsB.length = (opsOf (levsB focusShape) (sched6B focusShape)).length ∧
    0 < opsB.length ∧ opsB.length ≤ (opsOf (levsB focusShape) (sched6B focusShape)).length ∧ fillTabB.length = 596 := by
  obtain ⟨a, b, c, d, e, f⟩ := fillTab_factsB
  exact ⟨a, nodup_of_sortedLt b, c, length_srcsOp _ _ _ _ _ _ _ _, e, f, d⟩

theorem wf_fillIRB : WF fillIRB := by unfold fillIRB; generalize fillTabB = tab; exact wf_cpsIR tab
theorem noLoopT_fillIRB : NoLoopT fillIRB := by unfold fillIRB; generalize fillTabB = tab; exact noLoopT_cpsIR tab
theorem outs_fillIRB (t : ℕ) : outs fillIRB t = 0 := by unfold fillIRB; exact outs_cpsIR t fillTabB
theorem hasOut_fillIRB : hasOut fillIRB = false := by unfold fillIRB; exact hasOut_cpsIR fillTabB

/-- **The fill block's cost**: at most `12,520` steps (`21 * 596 + 4`). -/
theorem cost_fillIRB (t : ℕ) : cost fillIRB t ≤ 12520 := by
  have h := cost_cpsIR t fillTabB
  rw [fill_okB.2.2.2.2.2.2] at h
  unfold fillIRB
  exact h

/-- **The fill block's size**: at most `12,520` statements. -/
def mapRawOff (off : Nat) : Nat :=
  match regions.find? fun (start, stop, _) => decide (start ≤ off ∧ off < stop) with
  | some (start, _, dest) => dest + (off - start)
  | none => off

/-- True when `[off, off + size)` lies inside a single non-opening region, with `off` and `size` 8-byte aligned. -/
def inRegion8 (off size : Nat) : Bool :=
  regions.any fun (start, stop, _) =>
    decide (start ≤ off ∧ off + size ≤ stop ∧ off % 8 = 0 ∧ size % 8 = 0)

def tabEntBC (p : Nat) : List Word :=
  if p = 0 then [toWord 7, 0, 0, 0] else [toWord (32 + (msgB p).2), toWord (5 + mapRawOff (msgB p).1 / 8), 0, 0]

def tabBC : List Word := (List.range (nChB + 1)).flatMap tabEntBC

/-- Dynamic-`pL` compact chain scan (`= denseChain (posL |π|) nChB tabBC sd6`). -/
def chainBCDyn : XIR := denseChainDyn nChB tabBC sd6

def mapFillEnt (e : Bool × Nat × Nat) : Bool × Nat × Nat :=
  if e.1 then e
  else (true, denseBase + mapRawOff (8 * (e.2.1 - 5)) / 8, e.2.2)

def fillTabBC : List (Bool × Nat × Nat) := fillTabB.map mapFillEnt

def fillIRBC : XIR := cpsIR fillTabBC

/-! ## Decided static facts of the compact front & fill -/

theorem msgsB_inRegion : msgsB.all (fun m => inRegion8 m.1 m.2) = true := by
  unfold msgsB inRegion8
  decide +kernel

theorem srcsB_inRegion :
    srcsB.all (fun s => match s with | .rd off w => inRegion8 off w | _ => true) = true := by
  decide +kernel

theorem fillReqs_inRegion :
    reqsB.all (fun r =>
      match srcsB.getD r.1 default with
      | .rd off w => inRegion8 off w
      | _ => true) = true := by
  rw [List.all_eq_true]
  intro r _
  rw [List.getD_eq_getElem?_getD]
  cases h : srcsB[r.1]? with
  | none => rfl
  | some s =>
    have hmem := List.mem_of_getElem? h
    exact List.all_eq_true.mp srcsB_inRegion s hmem

private theorem mapRawOff_le {off : Nat} (h : off ≤ pzB) : mapRawOff off ≤ pzB := by
  unfold mapRawOff
  cases hf : regions.find? fun (start, stop, _) => decide (start ≤ off ∧ off < stop) with
  | none => exact h
  | some r =>
    rcases r with ⟨start, stop, dest⟩
    have hmem := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [decide_eq_true_eq] at hp
    simp only [regions, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hE | hE | hE | hE <;> cases hE <;> dsimp only <;> unfold pzB <;> omega

private theorem fillTabB_rd_le {e : Bool × Nat × Nat} (he : e ∈ fillTabB) (hb : e.1 = false) :
    8 * (e.2.1 - 5) ≤ pzB := by
  rw [fillTabB, List.mem_flatMap] at he
  obtain ⟨r, hr, hcp⟩ := he
  have hok := List.all_eq_true.mp fill_okB.2.2.1 r hr
  unfold reqOKB at hok
  generalize srcsB.getD r.1 default = s at hok hcp
  cases s with
  | smp p =>
    simp only [cpOf, List.mem_cons, List.not_mem_nil, or_false] at hcp
    rcases hcp with rfl | rfl <;> simp at hb
  | rd off w =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    simp only [cpOf, List.mem_cons, List.not_mem_nil, or_false] at hcp
    rcases hcp with rfl | rfl <;> dsimp only <;> omega
  | cap => cases hok
  | opn => cases hok

theorem fillTabBC_facts :
    fillTabBC.all (cpOK 33554432 67108864) = true ∧
    (fillTabBC.map fun e => e.2.2) = (fillTabB.map fun e => e.2.2) ∧
    fillTabBC.length = 596 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [fillTabBC, List.all_eq_true]
    intro e he
    rw [List.mem_map] at he
    obtain ⟨e₀, he₀, rfl⟩ := he
    have hok := List.all_eq_true.mp fill_okB.1 e₀ he₀
    cases hb : e₀.1 with
    | true => simpa [mapFillEnt, hb] using hok
    | false =>
      have hle := mapRawOff_le (fillTabB_rd_le he₀ hb)
      simp only [mapFillEnt, hb, Bool.false_eq_true, ↓reduceIte, cpOK, Bool.and_eq_true,
        Bool.or_eq_true, Bool.not_true, false_or, decide_eq_true_eq] at hok ⊢
      unfold regs denseBase pzB at *
      omega
  · unfold fillTabBC mapFillEnt
    rw [List.map_map]
    apply List.map_congr_left
    intro ⟨b, src, dst⟩ _
    cases b <;> rfl
  · rw [fillTabBC, List.length_map]; exact fill_okB.2.2.2.2.2.2

theorem tabEntBC_length (p : Nat) : (tabEntBC p).length = 4 := by unfold tabEntBC; split <;> rfl

theorem tabBC_length : tabBC.length = 4 * (nChB + 1) := by
  have h : ∀ n : Nat, ((List.range n).flatMap tabEntBC).length = 4 * n := fun n => by
    rw [List.length_flatMap]
    have e : ∀ p, (tabEntBC p).length = 4 := tabEntBC_length
    simp only [e, List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]
    ring
  exact h _


theorem fill_cost (t : ℕ) : cost fillIRBC t ≤ 12520 := by
  have h := cost_cpsIR t fillTabBC
  rw [fillTabBC_facts.2.2] at h
  exact h
#print axioms recoveredPrefix_front
#print axioms denseChainDyn_exact
#print axioms chainOKB
#print axioms fillTabBC_facts
#print axioms fill_cost
end Lvm6.FocusWire
