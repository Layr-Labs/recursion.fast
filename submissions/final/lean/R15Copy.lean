-- T24 copy adapter from #140. Link both actual H19 views to their guarded circuits.
import R15View
import R15Guard
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 2000000
namespace Lvm6.Node.R14
section Empty
open RecursionFast Lvm Lvm.M3 LeanVM.Protocol LeanVM.Parameters Lvm6.Node.Mb Lvm6.Ty
open Lvm.Typed (ReaddOk memOf)
theorem m3_nil (L : Lay) (h : ∀ t ∈ ([] : List Tab), t.τ ≤ L.μ) (q : Column (inst L [] h).μ) :
    M3Holds (inst L [] h) () q := by
  refine ⟨fun j => j.elim0, ?_, fun j => j.elim0, ?_, ?_⟩
  · simp [M3Instance.Balanced, M3Instance.tuples, M3Instance.flushTuples, M3Instance.boundaryTuples]
  · simp [M3Instance.PublicLinesHold]
  · simp [M3Instance.aux]

theorem m3_nil' (L : Lay) (ts : List Tab) (hts : ts = []) (h : ∀ t ∈ ts, t.τ ≤ L.μ) (q : Column (inst L ts h).μ) :
    M3Holds (inst L ts h) () q := by
  subst hts; exact m3_nil L h q

/-- A typed instance without mini-bus tables. -/
def noMb (Ti : TInst6) : TInst6 := { Ti with mbT := [] }

theorem noMb_τ (Ti : TInst6) (L : Lay) : ∀ t ∈ (noMb Ti).mbT, t.τ ≤ L.μ := fun _ h ↦ by simp [noMb] at h

/-- **A wiring relation is a `TGoodE` of the table-free instance.** -/
theorem tgoodE_noMb (Ti : TInst6) (pw : ℕ → FK) (p : Column L6.nuMain × Column L6.nuRec)
    (hW : WiringRelE Ti.Q Ti.lay (Ti.zOf L6 pw p.1 p.2)) : TGoodE (noMb Ti) L6 (noMb_τ Ti L6) pw p :=
  ⟨hW, m3_nil' L6 (noMb Ti).mbT rfl _ _⟩

theorem nonReadd_noMb (Ti : TInst6) (pw : ℕ → FK) (p : Column L6.nuMain × Column L6.nuRec)
    (hwf : Ti.Q.wf = true) (htw : Ti.Q.twinsOk = true) (hE3 : NoE3 Ti.Q Ti.lay) (hok : Ti.Ok)
    (hW : WiringRelE Ti.Q Ti.lay (Ti.zOf L6 pw p.1 p.2)) :
    Lvm6.Node.Asm.NonReaddHolds Ti.Q (memOf Ti.lay (Ti.zOf L6 pw p.1 p.2)) :=
  Lvm6.Node.Asm.nonReadd_of_tgoodE (noMb Ti) L6 (noMb_τ _ _) pw p hwf htw hE3 hok (tgoodE_noMb Ti pw p hW)

end Empty
open Lvm Lvm.Typed Lvm.Loop Lvm.Loop.Build Lvm.Har LeanVM.Protocol
open LeanVM.Parameters
open Lvm6.BF Lvm6.Node.Dep Lvm6.Node.Mb Lvm6.Node.Asm Lvm6.Ty
open Lvm6.Ty.TInst6 (comCell)
open Lvm6.Node.Ti (progOfSt st0Q bind_ret_cont toProgramB_eq_progOfSt regBase6)


abbrev toPair24 := toPairG 24 18 recOff24

theorem comCell_rec24 (q : Stack) {n : ℕ} (hn : n < 2 ^ 18) :
    comCell L6 (toPair24 q).1 (toPair24 q).2 true n = q (recOff24 + n) := by
  simp only [comCell, toPair24, toPairG, colOf, ite_true, dite_eq_left hn, Vector.getElem_ofFn]

theorem comCell_main24 (q : Stack) {n : ℕ} (hn : n < 2 ^ 24) :
    comCell L6 (toPair24 q).1 (toPair24 q).2 false n = q n := by
  simp only [comCell, toPair24, toPairG, colOf, Bool.false_eq_true, ite_false, dite_eq_left hn, Vector.getElem_ofFn]

section Guard

variable (lay : Lay) (P : V.PT)

local notation "Ti" => (tiOfLM24 lay (progMbT24 lay))
local notation "bs" => regBase6 lay YSrc.sflat
local notation "bg" => regBase6 lay YSrc.sigma

theorem stream_cell24 (h : StaticFacts24 Ti P) (pw : ℕ → FK) (q : Stack) {j : ℕ} (hj : j < 2 ^ 18) :
    (memTi Ti L6 pw (toPair24 q)).k (sbC + j) = FK.ofBF64 (q (recOff24 + j)) := by
  have hg : GrdFacts Ti (cellPar6 bs bg) := grdB_sound h.layout h.grounded
  obtain ⟨hc, hw⟩ := (cells6 hg).1 j hj
  rw [memTi_cell hc hw]
  have ht := h.tyRegions
  simp only [V.tyLayOkRB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ht
  have hr : (⟨bs, relayRounds, .sflat⟩ : YReg) ∈ lay.yregs :=
    (List.mem_filter.mp (ht.1.1.1.2 ▸ List.mem_singleton_self _)).1
  have hd : yDisjB lay.yregs = true := ht.1.1.1.1
  have hsrc : (Ti).src? (bs + j) = some .sflat :=
    src?_of_mem (r := ⟨bs, relayRounds, .sflat⟩) hd hr (y := bs + j)
      ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hj _⟩
  have eh : (Ti).sflatW (bs + j) = j := by
    exact (regW6_affine (mbPar24 lay) hd hr rfl hj).trans (Nat.zero_add j)
  simp only [TInst6.zOf, hsrc, eh, comCell_rec24 q hj]

end Guard
open Lvm6.QD (pwOf)
-- Both projections are taken from the prefix that allocates the cap reads.
def copyWords24 (lay : Lay) :=
  wordsOf (mbPar24 lay) (capCellsF (progOfSt (preQ24 lay st0Q).2)) lay

def pairFst (ws : Array (ℕ × ℕ)) (k : ℕ) : ℕ := (ws.getD k (0, 0)).1
def pairSnd (ws : Array (ℕ × ℕ)) (k : ℕ) : ℕ := (ws.getD k (0, 0)).2

theorem pairFst_eq (ws : Array (ℕ × ℕ)) (k : ℕ) : pairFst ws k = (ws.getD k (0, 0)).1 := rfl
theorem pairSnd_eq (ws : Array (ℕ × ℕ)) (k : ℕ) : pairSnd ws k = (ws.getD k (0, 0)).2 := rfl

private theorem mbTOf24_pair (Pm : MbPar) (ws : Array (ℕ × ℕ)) :
    mbTOf24 Pm (fun k => (ws.getD k (0, 0)).1) (fun k => (ws.getD k (0, 0)).2) =
      mbTOf24 Pm (pairFst ws) (pairSnd ws) := rfl

theorem copyTables24 (lay : Lay) :
    (tiOfLM24 lay (progMbT24 lay)).mbT =
      mbTOf24 (mbPar24 lay) (pairFst (copyWords24 lay)) (pairSnd (copyWords24 lay)) :=
  mbTOf24_pair (mbPar24 lay) (copyWords24 lay)

attribute [local irreducible] seedBlocks24 capTaus24 P6T24 opens24 progMbT24

variable (lay : Lay) (P : V.PT)
local notation "Circuit" => (tiOfLM24 lay (progMbT24 lay))

def PointerCopy (Pm : MbPar) (wa wv : ℕ → ℕ) (q : Stack) : Prop :=
  ∀ k (hk : k < capTaus24.length), ∀ x < 2 ^ capTaus24[k],
      ∃ i, ∃ hi : i < seedBlocks24.length, ∃ x' < 2 ^ mbBlk6,
        comCell L6 (toPair24 q).1 (toPair24 q).2 false (alignW Pm capTaus24[k] (wa k) + x) =
          FK.toBF64 (FK.x ^ (Pm.sb + 2 ^ mbBlk6 * seedBlocks24[i] + 1 * x')) ∧
        comCell L6 (toPair24 q).1 (toPair24 q).2 false (alignW Pm capTaus24[k] (wv k) + x) =
          comCell L6 (toPair24 q).1 (toPair24 q).2 false (streamIdx24 (2 ^ mbBlk6 * seedBlocks24[i]) + x')

theorem readdView (h : StaticFacts24 Circuit P) (Pm : MbPar) (wa wv : ℕ → ℕ)
    (hT : (Circuit).mbT = mbTOf24 Pm wa wv) (hsb : Pm.sb = sbC)
    (pw : ℕ → FK) (q : Stack)
    (hW : WiringRelE (Circuit).Q lay ((Circuit).zOf L6 pw (toPair24 q).1 (toPair24 q).2))
    (hbus : PointerCopy Pm wa wv q) :
    ReaddOk (Circuit).Q (memTi Circuit L6 pw (toPair24 q)) := by
  have hw := grdB_sound h.layout h.grounded
  have hn := nonReadd_noMb Circuit pw (toPair24 q) hw.wf hw.twinsOk hw.noE3 ⟨h.layout,h.one⟩ hW
  refine readdOk_of_chk24 Circuit L6 pw (toPair24 q).1 (toPair24 q).2 Pm wa wv hT h.asm.readd hbus ?_ hn
  intro i hi j hj
  have hb : seedBlocks24[i] < 2 ^ 14 :=
    of_decide_eq_true (List.all_eq_true.mp mbGeometry24.2.2.1 _ (List.getElem_mem hi))
  have hs : 2 ^ mbBlk6 * seedBlocks24[i] + j < 2 ^ 18 := by
    norm_num [mbBlk6] at hb hj ⊢
    omega
  rw [hsb, Nat.one_mul, Nat.add_assoc]
  refine ⟨(Nat.add_lt_add_left hs _).trans_le h.asm.streamIn, ?_⟩
  change (memTi Circuit L6 pw (toPair24 q)).k (sbC + _) = _
  rw [stream_cell24 lay P h pw q hs, comCell_main24 q]
  · simp only [streamIdx24]
    rw [← Nat.add_assoc, Nat.add_comm recOff24 (2 ^ mbBlk6 * seedBlocks24[i])]
  · have : recOff24 = 3670016 := rfl
    simp only [streamIdx24, this]
    norm_num [mbBlk6] at hs ⊢
    omega

private theorem copyRows24_gen (lay : Lay) (p : Lvm.Loop.Program × List Lvm.M3.Tab)
    (h : StaticFacts24 (tiOfLM24 lay p) P) (pw : ℕ → FK) (q : Stack)
    (hprog : p.1 = Lvm.VF.toProgramF nK 0 (famQ24 lay p.2))
    (hW : WiringRelE (tiOfLM24 lay p).Q lay ((tiOfLM24 lay p).zOf L6 pw (toPair24 q).1 (toPair24 q).2))
    (hrd : ReaddOk (tiOfLM24 lay p).Q (memTi (tiOfLM24 lay p) L6 pw (toPair24 q))) :
    OkAt (ctxOf (tiOfLM24 lay p).Q) (memTi (tiOfLM24 lay p) L6 pw (toPair24 q))
      (famQ24 lay (tiOfLM24 lay p).mbT) ⟨nK, 0⟩ := by
  have hw := grdB_sound h.layout h.grounded
  exact segs_of_tgoodE (famQ24 lay (tiOfLM24 lay p).mbT) nK 0 (noMb (tiOfLM24 lay p)) L6 (noMb_τ _ _) pw
    (toPair24 q) hprog hw.wf hw.twinsOk hw.noE3 ⟨h.layout, h.one⟩ hrd
    (tgoodE_noMb (tiOfLM24 lay p) pw (toPair24 q) hW)

/-- The segments include the CC computation for the real T24 tables. -/
theorem copyRows24 (h : StaticFacts24 Circuit P) (pw : ℕ → FK) (q : Stack)
    (hW : WiringRelE (Circuit).Q lay ((Circuit).zOf L6 pw (toPair24 q).1 (toPair24 q).2))
    (hrd : ReaddOk (Circuit).Q (memTi Circuit L6 pw (toPair24 q))) :
    OkAt (ctxOf (Circuit).Q) (memTi Circuit L6 pw (toPair24 q)) (famQ24 lay (Circuit).mbT) ⟨nK, 0⟩ :=
  copyRows24_gen P lay (progMbT24 lay) h pw q (progMbT24_program lay) hW hrd

open Lvm6.H19.Terminal (view page)

theorem view_rows (ok : staticOkT24 Circuit P = true)
    (pw : ℕ → FK) (q : Stack) (t : ℕ)
    (hW : WiringRelE (Circuit).Q lay ((Circuit).zOf L6 pw
      (toPair24 (view page t q)).1 (toPair24 (view page t q)).2))
    (hbus : PointerCopy (mbPar24 lay) (pairFst (copyWords24 lay)) (pairSnd (copyWords24 lay)) (view page t q)) :
    OkAt (ctxOf (Circuit).Q) (memTi Circuit L6 pw (toPair24 (view page t q))) (famQ24 lay (Circuit).mbT) ⟨nK, 0⟩ := by
  have h := staticOkT24_sound lay (progMbT24 lay) P ok
  exact copyRows24 lay P h pw _ hW (readdView lay P h _ _ _ (copyTables24 lay) rfl pw _ hW hbus)

#print axioms readdView
#print axioms copyRows24
#print axioms view_rows
end Lvm6.Node.R14
