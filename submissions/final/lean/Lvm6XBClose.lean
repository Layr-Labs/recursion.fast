import Lvm6XBHist
import Lvm6VTwBReg
import Subfield32TwinVTwBW
import Lvm6XFillG
import CombinedFollow
import Lvm6PhBTyCheck

section BroadPackedBundle0286
section ScopeLvm6XBSem
-- Shape B (`M = 22`, `081-43L-23`): chain query metadata (`ChainOKB`, `msgB_ok`, `msgB_cap`,
-- `fsQB_data`, `stateIn_fsQB`).


set_option autoImplicit false

namespace Lvm6.XB

open RecursionFast Lvm Lvm.X Lvm.FS Lvm.T Lvm6.FD
open Lvm6.X

/-- The static facts of Shape B's chain, as one proposition. -/
abbrev ChainOKB : Prop := msgsB.all msgOkB = true ∧ nChB = 324 ∧ pzB < 2 ^ 32

theorem tabEntB_length (p : ℕ) : (tabEntB p).length = 4 := by unfold tabEntB; split <;> rfl

theorem tabB_getD {p k : ℕ} (hp : p ≤ nChB) (hk : k < 4) :
    (tabB).getD (4 * p + k) 0 = (tabEntB p).getD k 0 :=
  getD_flatMap4 (tabEntB) (tabEntB_length) _ p k (by omega) hk

theorem msgB_ok (hok : ChainOKB) {p : ℕ} (hp0 : 0 < p) (hpN : p < nChB) :
    (msgB p).1 % 8 = 0 ∧ (msgB p).2 % 8 = 0 ∧ (msgB p).1 + (msgB p).2 ≤ pzB ∧
      32 + (msgB p).2 ≤ queryCap := by
  have hl : p - 1 < (msgsB).length := by simp only [nChB] at hpN; omega
  have h := List.all_eq_true.mp hok.1 _ (List.getElem_mem hl)
  rw [msgB, List.getD_eq_getElem _ _ hl]
  simp only [msgOkB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem msgB_cap (hok : ChainOKB) (p : ℕ) : 32 + (msgB p).2 ≤ queryCap := by
  rw [msgB]
  by_cases h : p - 1 < (msgsB).length
  · rw [List.getD_eq_getElem _ _ h]
    have h' := List.all_eq_true.mp hok.1 _ (List.getElem_mem h)
    simp only [msgOkB, Bool.and_eq_true, decide_eq_true_eq] at h'
    exact h'.2
  · rw [List.getD_eq_default _ _ (by omega)]; decide

theorem fsQB_data {π : Proof} (p : ℕ) (hp0 : 0 < p) (d : Digest) :
    (fsQB π p d).data.toList =
      d.toList ++ (π.extract (msgB p).1 ((msgB p).1 + (msgB p).2)).data.toList := by
  rw [fsQB, if_neg (by omega), ByteArray.data_append, Array.toList_append]
  rfl

theorem stateIn_fsQB (hok : ChainOKB) (π : Proof) {p : ℕ} (hp0 : 0 < p) (d : Digest) :
    stateIn (fsQB π p d) = some d := by
  have hc := msgB_cap hok p
  have hd := fsQB_data (π := π) p hp0 d
  have hz : (fsQB π p d).size = 32 + (π.extract (msgB p).1 ((msgB p).1 + (msgB p).2)).size := by
    rw [fsQB, if_neg (by omega), ByteArray.size_append, digestBytes_size]
  generalize msgB p = m at hc hd hz
  have he : (π.extract m.1 (m.1 + m.2)).size ≤ m.2 := by
    rw [ByteArray.size_extract]; omega
  generalize fsQB π p d = q at hd hz ⊢
  generalize π.extract m.1 (m.1 + m.2) = x at hd hz he
  have hl : q.data.toList.length = q.size := Array.length_toList
  rw [stateIn, if_pos ⟨by omega, by omega⟩]
  refine congrArg some (Vector.ext fun i hi => ?_)
  rw [Vector.getElem_ofFn, List.getD_eq_getElem _ _ (by omega), List.getElem_of_eq hd,
    List.getElem_append_left (by simp; omega), Vector.getElem_toList]

end Lvm6.XB

end ScopeLvm6XBSem

section ScopeSubfield32TwinVTwBF
-- Fast twin of `Subfield32.SpecB.progB` (`A3b`: `M_32 = 22`, zero `p_B`, `Phi_two` (`Ti0` + `Ti1`), `W = h31` `E(13)`, `Ring32`).



set_option autoImplicit false

namespace Lvm6.Subfield32.Fast
open Lvm6.V
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ty (TInst6 phiVarsE)
open Lvm6.QD (TyLayOk StreamRegs6)

def fRestB (i : ProgB.InstB) (ev0 ev1 : List FE2 → FE2) (tyF : OutBF → List FClaim) (c0 c1 : FClaim) :
    VF Bool :=
  VF.bind fSpongeBodyB fun sp =>
  VF.bind (fTypedProgB i.Ti0 i.Ti1 ev0 ev1 i.pwA i.pwB (i.acc.1.map FE2.ofE2, FE2.ofE2 i.acc.2)) fun o =>
  VF.bind (fFrobEndB sp o) fun fb =>
  VF.guard (decide (1 + (c0 :: c1 :: tyF o).length ≤ P17B.J₀))
    (VF.bind (fRingPhaseB P17B fb (c0 :: c1 :: tyF o)) fun cl => fWhirPB cl.f cl.v)

theorem tw_restB (iB : Hdr → ProgB.InstB) (tyC : Hdr → PhB.OutB → List StackClaim6) (hMA : MAOKB iB tyC)
    (x : Hdr) (ev0 ev1 : List FE2 → FE2) (hi : InstOkB (iB x) ev0 ev1) (tyF : OutBF → List FClaim)
    (hty : ∀ o, (tyF o).map FClaim.dec = tyC x (outBD o)) (c0 c1 : FClaim)
    (h0 : c0.dec.Multiaffine P17B.M) (h1 : c1.dec.Multiaffine P17B.M) :
    TwinF id (Lvm6.Subfield32.SpecB.restB (iB x) (tyC x) c0.dec c1.dec) (fRestB (iB x) ev0 ev1 tyF c0 c1) := by
  unfold Lvm6.Subfield32.SpecB.restB fRestB
  refine tw_bind tw_spongeBodyB fun sp => ?_
  have hT := tw_typedProgB hi.ok0 hi.lay0 hi.kc0 hi.ok1 hi.lay1 hi.kc1 hi.phi0 hi.phi1 (iB x).pwA (iB x).pwB
    ((iB x).acc.1.map FE2.ofE2, FE2.ofE2 (iB x).acc.2) (iB x).acc
    (by rw [map_toE2_ofE2, FE2.toE2_ofE2])
  refine tw_bindRA hT (hMA.typed x) fun o ho => ?_
  refine tw_bindRA (tw_frobEndB sp o) (hMA.frob _ _) fun fb hfb => ?_
  have e : c0.dec :: c1.dec :: tyC x (outBD o) = (c0 :: c1 :: tyF o).map FClaim.dec := by
    simp only [← hty o, List.map_cons]
  rw [e]
  refine tw_guard _ _ ?_ ?_
  · simp only [List.length_map, decide_eq_true_iff]
  have hst : ∀ c ∈ (c0 :: c1 :: tyF o).map FClaim.dec, c.Multiaffine P17B.M := by
    rw [← e]
    intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | rfl | hc
    · exact h0
    · exact h1
    · exact ho c hc
  refine tw_bindRA (tw_ringPhaseB P17B fb (c0 :: c1 :: tyF o)) (hMA.ring _ _ hfb hst) fun cl hcl => ?_
  exact tw_whirPB cl hcl

/-- **The fast shape-B program** on the header view `x` (zero `p_B`, two circuits `ev0`/`ev1`). -/
def fProgB (iB : Hdr → ProgB.InstB) (ev0 ev1 : List FE2 → FE2) (tyF : Hdr → OutBF → List FClaim) (x : Hdr) : VF Bool :=
  VF.bind fCommitB fun c => fRestB (iB x) ev0 ev1 (tyF x) c.1 c.2

theorem tw_progB (iB : Hdr → ProgB.InstB) (tyC : Hdr → PhB.OutB → List StackClaim6) (hMA : MAOKB iB tyC)
    (ev0 ev1 : List FE2 → FE2) (hi : ∀ x, InstOkB (iB x) ev0 ev1) (tyF : Hdr → OutBF → List FClaim)
    (hty : ∀ x o, (tyF x o).map FClaim.dec = tyC x (outBD o)) (x : List UInt8) :
    TwinF id (Lvm6.Subfield32.SpecB.progB iB tyC x) (fProgB iB ev0 ev1 tyF (hdrView P17B x)) := by
  unfold Lvm6.Subfield32.SpecB.progB fProgB
  exact tw_bindRA tw_commitB hMA.commit fun c h0 =>
    tw_restB iB tyC hMA _ ev0 ev1 (hi _) (tyF _) (hty _) c.1 c.2 h0.1 h0.2

/-! ## The decision -/

/-- The header bytes of a shape-B proof. -/
def hdrBytesB (π : ByteArray) : List UInt8 := bl (π.extract 0 (Lvm6.V.hdrLen (toVB P17B)))

theorem hdrBytesB_eq (π : ByteArray) : hdrBytesB π = (bl π).take (Lvm6.V.hdrLen (toVB P17B)) := by
  rw [hdrBytesB, bl_extract, List.drop_zero, Nat.sub_zero]

/-- **The fast shape-B decision**: the fast program on the driver's transcript (oldest first), accepting when it
returns `true` with the transcript used up. -/
def FBc (iB : Hdr → ProgB.InstB) (ev0 ev1 : List FE2 → FE2) (tyF : Hdr → OutBF → List FClaim) (π : ByteArray)
    (acc : List NV) : Bool :=
  match fProgB iB ev0 ev1 tyF (hdrView P17B (hdrBytesB π)) π acc.reverse with
  | some (b, []) => b
  | _ => false

/-- **`FBc` is the replay decision of `progB`.** -/
theorem FBc_eq (iB : Hdr → ProgB.InstB) (tyC : Hdr → PhB.OutB → List StackClaim6) (hMA : MAOKB iB tyC)
    (ev0 ev1 : List FE2 → FE2) (hi : ∀ x, InstOkB (iB x) ev0 ev1) (tyF : Hdr → OutBF → List FClaim)
    (hty : ∀ x o, (tyF x o).map FClaim.dec = tyC x (outBD o)) (π : ByteArray) (acc : List NV) :
    FBc iB ev0 ev1 tyF π acc = Lvm6.Subfield32.SpecB.FBspec iB tyC π acc := by
  unfold FBc Lvm6.Subfield32.SpecB.FBspec
  rw [replay_eq, ← List.map_reverse, ← hdrBytesB_eq]
  have h := tw_progB iB tyC hMA ev0 ev1 hi tyF hty (hdrBytesB π) π acc.reverse
  revert h
  generalize fProgB iB ev0 ev1 tyF (hdrView P17B (hdrBytesB π)) π acc.reverse = u
  generalize replayP (Lvm6.Subfield32.SpecB.progB iB tyC (hdrBytesB π)) (acc.reverse.map (NV.val π)) = w
  intro h
  cases h with
  | none => rfl
  | some h =>
    obtain ⟨hb, hrest⟩ := h
    rename_i b a
    obtain ⟨b1, b2⟩ := b
    obtain ⟨a1, a2⟩ := a
    simp only [id] at hb hrest
    subst hb hrest
    cases b2 <;> rfl

end Lvm6.Subfield32.Fast

end ScopeSubfield32TwinVTwBF
end BroadPackedBundle0286

section BroadLvm6XBFill
-- Shape B (`M = 22`, `081-43L-23`): the fill block (`fillIRB`, 596 copies = 12,520 steps) and
-- shared event/source/cell helpers (`ChFB`, `HiFB`, `SFB`, `NDB`, `reqsB`, `fillTabB`, `fill_okB`,
-- `ev_atB`, `req_smpB`, `req_rdB`, `RowsDB`, `notin_dstsB`).





set_option autoImplicit false

namespace Lvm6.XB

open RecursionFast Lvm Lvm.X Lvm.FS Lvm6.Whir
open LeanVM.Protocol.Compile (Ev VerifierProgram commits)
open LeanVM.Parameters (E E2 e2OfE)
open Lvm6.X

/-! ## The fill block (`25x24x24-TIGHT-b228`) -/

/-- The operations of a two-OOD-point mid-level tail (definitionally identical to `Subfield32.Deployed.tailOps2`). -/
def tailOps2B (nh ht wd ko kq i nBind : ℕ) : List Op :=
  (@List.append Op (List.replicate nh .rd)
    (@List.append Op ([.cap ht wd])
    (@List.append Op ([.smp])
    (@List.append Op ((.rd :: List.replicate ((ko + 1) + ko + 1) .smp))
    (@List.append Op ([.rd])
    (@List.append Op ([.rd])
    (@List.append Op (@List.append Op ((.rd :: List.replicate (kq + 1) .smp))
    (@List.append Op ([.opn i])
    ([])))
    (@List.append Op (List.replicate nBind .rd)
    (@List.append Op ([])
    (@List.append Op ([.smp])
    (@List.append Op ((.rd :: List.replicate (0 + 1) .smp))
    ([]))))))))))))

/-- **The two mid-level tails** (`T0-3L-S6D4-Mid` next heights 24, 24; widths 32, 32; `ko = [14, 10]`, `kq = [4, 3]`, `nBind = [352, 272]`). -/
def tailsB : ℕ → List Op
  | 0 => tailOps2B 6 24 32 14 4 0 352
  | _ => tailOps2B 4 24 32 10 3 1 272

/-- **The 3-level opening's operations** (fold `[6, 4, 4]`, 132 final scalars + `.smp` bind + 3 draws + `opn 2`, `tail = 0`). -/
def opsB : List Op :=
  (@List.append Op ((List.replicate 6 roundOps).flatten)
    (@List.append Op (tailsB 0)
    (@List.append Op ((List.replicate 4 roundOps).flatten)
    (@List.append Op (tailsB 1)
    (@List.append Op ((List.replicate 4 roundOps).flatten)
    (@List.append Op (List.replicate (2 ^ 7 + 4) .rd)
    (@List.append Op ([.smp])
    (@List.append Op ((.rd :: List.replicate (2 + 1) .smp))
    ([.opn 2])))))))))

/-- Level `i`'s challenge pairs. -/
def ChFB (M : Mem) (i : ℕ) (rs : List (Rnd E2)) : Prop :=
  ∀ k < rndB i, rdE2 M (FDep.ch i k) = ((rs.map fun r ↦ (r.α, r.β)).getD k (0, 0)).1 ∧
    rdE2 M (FDep.ch i k + 2) = ((rs.map fun r ↦ (r.α, r.β)).getD k (0, 0)).2

/-- Level `i`'s high parts. -/
def HiFB (M : Mem) (i : ℕ) (hi : List E2) : Prop := ∀ k < rndB i, rdE2 M (FDep.hi i + 2 * k) = hi.getD k 0

/-- Final scalars (`132 = 2^7 + 4`) (`SclOK M FDep.s 132 sc`). -/
def SFB (M : Mem) (sc : List E2) : Prop := ∀ k < 132, Lvm6.X.rdE2 M (FDep.s + 2 * k) = sc.getD k 0

/-- The events of tail `i`. -/
def tlDB (i : ℕ) : ℕ := (tailsB i).length

/-- Level `i`'s first event in the opening's log. -/
def baseDB : ℕ → ℕ
  | 0 => 0
  | i + 1 => baseDB i + 7 * rndB i + tlDB i

/-- The opening's first event in the history at Shape B (`699`). -/
def NDB : ℕ := 699

theorem NDB_eq : NDB = (opsOf (levsB P17B) (sched6B P17B)).length - opsB.length := by decide +kernel

/-- **The requests**: 3 levels' `(6+4+4)*2 = 28` challenges + 2 mid levels' `(6+4) = 10` high parts + `132` final scalars. -/
def reqsB : List (ℕ × ℕ) :=
  ((List.range 3).flatMap fun i ↦ (List.range (rndB i)).flatMap fun k ↦
    [(NDB + baseDB i + 7 * k + 5, FDep.ch i k), (NDB + baseDB i + 7 * k + 6, FDep.ch i k + 2)]) ++
  ((List.range 2).flatMap fun i ↦ (List.range (rndB i)).map fun k ↦
    (NDB + baseDB i + 7 * rndB i + k, FDep.hi i + 2 * k)) ++
  ((List.range 132).map fun k ↦ (NDB + baseDB 2 + 7 * 4 + k, FDep.s + 2 * k))

/-- **The copies** (`340` word copies). -/
def fillTabB : List (Bool × ℕ × ℕ) := reqsB.flatMap fun r ↦ cpOf (srcsB.getD r.1 default) r.2

/-- **The fill block**. -/
def fillIRB : XIR := cpsIR fillTabB

def reqOKB (r : ℕ × ℕ) : Bool :=
  match srcsB.getD r.1 default with
  | .smp p => decide (p < nChB)
  | .rd off w => decide (w = 16) && decide (off % 8 = 0) && decide (off + 16 ≤ pzB)
  | _ => false

theorem fillTab_factsB : fillTabB.all (cpOK 33554432 67108864) = true ∧
    sortedLt (fillTabB.map fun e ↦ e.2.2) = true ∧ reqsB.all reqOKB = true ∧ fillTabB.length = 340 ∧
    0 < opsB.length ∧ opsB.length ≤ (opsOf (levsB P17B) (sched6B P17B)).length := by
  have hge : reqsB.all (fun r => decide (NDB ≤ r.1)) = true := by decide +kernel
  have hlt : (reqsB.map fun r => (r.1 - NDB, r.2)).all
      (fun r => decide (r.1 < (srcsB.drop NDB).length)) = true := by decide +kernel
  have ht : fillTabB =
      let t := (buildTree (srcsB.drop NDB).length (srcsB.drop NDB)).1
      (reqsB.map fun r => (r.1 - NDB, r.2)).flatMap fun r => cpOf (getTree t r.1 default) r.2 := by
    unfold fillTabB
    rw [flatMap_getD_drop srcsB default NDB cpOf reqsB hge]
    have hmap : reqsB.flatMap (fun r => cpOf ((srcsB.drop NDB).getD (r.1 - NDB) default) r.2) =
        (reqsB.map fun r => (r.1 - NDB, r.2)).flatMap (fun r => cpOf ((srcsB.drop NDB).getD r.1 default) r.2) := by
      rw [List.flatMap_map]
    rw [hmap, flatMap_getD_tree (srcsB.drop NDB) default cpOf _ hlt]
  have hr : reqsB.all reqOKB =
      let t := (buildTree (srcsB.drop NDB).length (srcsB.drop NDB)).1
      (reqsB.map fun r => (r.1 - NDB, r.2)).all fun r => srcOKAt pzB nChB (getTree t r.1 default) := by
    change reqsB.all (fun r => srcOKAt pzB nChB (srcsB.getD r.1 default)) = _
    rw [all_getD_drop srcsB default NDB (srcOKAt pzB nChB) reqsB hge]
    have hmap : reqsB.all (fun r => srcOKAt pzB nChB ((srcsB.drop NDB).getD (r.1 - NDB) default)) =
        (reqsB.map fun r => (r.1 - NDB, r.2)).all (fun r => srcOKAt pzB nChB ((srcsB.drop NDB).getD r.1 default)) := by
      simp only [List.all_map, Function.comp_def]
    rw [hmap, all_getD_tree (srcsB.drop NDB) default (srcOKAt pzB nChB) _ hlt]
  rw [ht, hr]
  decide +kernel

theorem fill_okB : fillTabB.all (cpOK 33554432 67108864) = true ∧ (fillTabB.map fun e ↦ e.2.2).Nodup ∧
    reqsB.all reqOKB = true ∧ srcsB.length = (opsOf (levsB P17B) (sched6B P17B)).length ∧
    0 < opsB.length ∧ opsB.length ≤ (opsOf (levsB P17B) (sched6B P17B)).length ∧ fillTabB.length = 340 := by
  obtain ⟨a, b, c, d, e, f⟩ := fillTab_factsB
  exact ⟨a, nodup_of_sortedLt b, c, length_srcsOp _ _ _ _ _ _ _ _, e, f, d⟩

theorem wf_fillIRB : WF fillIRB := by unfold fillIRB; generalize fillTabB = tab; exact wf_cpsIR tab
theorem noLoopT_fillIRB : NoLoopT fillIRB := by unfold fillIRB; generalize fillTabB = tab; exact noLoopT_cpsIR tab
theorem outs_fillIRB (t : ℕ) : outs fillIRB t = 0 := by unfold fillIRB; exact outs_cpsIR t fillTabB
theorem hasOut_fillIRB : hasOut fillIRB = false := by unfold fillIRB; exact hasOut_cpsIR fillTabB

/-- **The fill block's cost**: at most `7,144` steps (`21 * 340 + 4`). -/
theorem cost_fillIRB (t : ℕ) : cost fillIRB t ≤ 7144 := by
  have h := cost_cpsIR t fillTabB
  rw [fill_okB.2.2.2.2.2.2] at h
  unfold fillIRB
  exact h

/-- **The fill block's size**: at most `7,144` statements. -/
theorem sizeIR_fillIRB : sizeIR fillIRB ≤ 7144 := by
  have h := sizeIR_cpsIR fillTabB
  rw [fill_okB.2.2.2.2.2.2] at h
  unfold fillIRB
  exact h

/-! ## Events and their sources -/

private theorem forall₂_getElem? {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ (n : ℕ) (b : β), l₂[n]? = some b →
      ∃ a, l₁[n]? = some a ∧ R a b
  | _, _, .nil, n, b, h => by simp at h
  | _, _, .cons hab hr, 0, b, h => by simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; exact ⟨_, rfl, hab⟩
  | _, _, .cons _ hr, n + 1, b, h => by simpa using forall₂_getElem? hr n b (by simpa using h)

private theorem kOfBytes_decLE (b : List UInt8) : Lvm.FS.kOfBytes b = decLE (b.take 8) := by
  have hlt : ofLE (b.take 8) < 2 ^ 64 := (RecursionFast.ofLE_lt _).trans_le (by
    rw [show (2 : ℕ) ^ 64 = 256 ^ 8 by norm_num]
    exact Nat.pow_le_pow_right (by norm_num) (by simp))
  unfold Lvm.FS.kOfBytes decLE
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [toNat_toWord hlt, ofLE_take, ← Fin.sum_univ_eq_sum_range (fun i => (b.getD i 0).toNat * 256 ^ i)]
  simp only [BitVec.toNat_ofFin, Fin.val_cast, finFunctionFinEquiv_apply]
  rfl

private theorem wK_packBytes6 (l : List UInt8) {j : ℕ} (hj : j < (packBytes l).length) :
    wK ((packBytes l).getD j 0) = Lvm.FS.kOfBytes (l.drop (8 * j)) := by
  rw [List.getD_eq_getElem _ _ hj, kOfBytes_decLE]
  simp only [packBytes, List.getElem_map, List.getElem_range]
  rfl

private theorem eOfBytes_limb (b : List UInt8) (j : Fin 3) :
    (Lvm.FS.eOfBytes b).limb j = Lvm.FS.kOfBytes (b.drop (8 * j)) := by
  simp only [Lvm.FS.eOfBytes, LeanVM.Parameters.E.limb]
  exact congrFun ((CompPoly.Extension.Ext.equivFn BF64.ext3Params).apply_symm_apply _) j

private theorem eOfBytes_limb0 (b : List UInt8) : (Lvm.FS.eOfBytes b).limb 0 = Lvm.FS.kOfBytes b := by
  simpa using eOfBytes_limb b 0

private theorem eOfBytes_limb1 (b : List UInt8) : (Lvm.FS.eOfBytes b).limb 1 = Lvm.FS.kOfBytes (b.drop 8) := by
  simpa using eOfBytes_limb b 1

theorem ev_atB {S : Scheme} {π : Proof} {L : Log} {h : List Ev} (hf : List.Forall₂ (EvSrcB S π L) srcsB h)
    {n : ℕ} {e : Ev} (he : h[n]? = some e) : EvSrcB S π L (srcsB.getD n default) e := by
  obtain ⟨a, ha, hR⟩ := forall₂_getElem? hf n e he
  rw [List.getD_eq_getElem?_getD, ha, Option.getD_some]
  exact hR

/-! ## The values the cells receive -/

section Values

variable {I : Array Word} {Mf M : Mem} {S : Scheme} {c : Digest} {π : Proof} {L : Log} {h : List Ev}

theorem req_smpB (hI : I = (extractorInput c π L).toArray) (hf : List.Forall₂ (EvSrcB S π L) srcsB h)
    (hfill : ∀ e ∈ fillTabB, rd M e.2.2 = cpV I Mf e)
    (hch : ∀ p < nChB, ∀ a, fmAns (fsQB π) zeroDL L p = some a → ∀ m < 4,
      rd Mf (ansB + 4 * p + m) = (packBytes a.toList).getD m 0)
    {n dst : ℕ} (hr : (n, dst) ∈ reqsB) {cc : E} (he : h[n]? = some (Ev.sample cc)) :
    Lvm6.X.rdE2 M dst = e2OfE cc := by
  have hev := ev_atB hf he
  have hok := List.all_eq_true.1 fill_okB.2.2.1 _ hr
  unfold reqOKB at hok
  simp only at hok
  have hmem : ∀ e ∈ cpOf (srcsB.getD n default) dst, e ∈ fillTabB := fun e he' =>
    List.mem_flatMap.2 ⟨(n, dst), hr, he'⟩
  revert hev hok hmem
  cases srcsB.getD n default with
  | smp p =>
    intro hev hok hmem
    obtain ⟨a, ha, rfl⟩ := hev
    simp only [decide_eq_true_eq] at hok
    have w0 := hfill _ (hmem (true, ansB + 4 * p, dst) (by simp [cpOf]))
    have w1 := hfill _ (hmem (true, ansB + 4 * p + 1, dst + 1) (by simp [cpOf]))
    simp only [cpV, if_true] at w0 w1
    have hl : (packBytes a.toList).length = 4 := by rw [packBytes_length, Vector.length_toList]
    rw [e2OfE_chalOf]
    unfold Lvm6.X.rdE2 rdK
    rw [w0, w1]
    have c0 := hch p hok a ha 0 (by norm_num)
    have c1 := hch p hok a ha 1 (by norm_num)
    rw [Nat.add_zero] at c0
    rw [c0, c1, wK_packBytes6 _ (by omega), wK_packBytes6 _ (by omega)]
    rfl
  | rd off w => intro hev; exact hev.elim
  | cap => intro hev; exact hev.elim
  | opn => intro hev; exact hev.elim

theorem req_rdB (hI : I = (extractorInput c π L).toArray) (hS : S.decE = Lvm.FS.eOfBytes) (hs : π.size = pzB)
    (hf : List.Forall₂ (EvSrcB S π L) srcsB h) (hfill : ∀ e ∈ fillTabB, rd M e.2.2 = cpV I Mf e)
    {n dst : ℕ} (hr : (n, dst) ∈ reqsB) {x : E} (he : h[n]? = some (Ev.read x)) :
    Lvm6.X.rdE2 M dst = e2OfE x := by
  have hev := ev_atB hf he
  have hok := List.all_eq_true.1 fill_okB.2.2.1 _ hr
  unfold reqOKB at hok
  simp only at hok
  have hmem : ∀ e ∈ cpOf (srcsB.getD n default) dst, e ∈ fillTabB := fun e he' =>
    List.mem_flatMap.2 ⟨(n, dst), hr, he'⟩
  revert hev hok hmem
  cases srcsB.getD n default with
  | rd off w =>
    intro hev hok hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨rfl, ho8⟩, hoz⟩ := hok
    have hx : x = Lvm.FS.eOfBytes ((π.data.toList.drop off).take 16) := by rw [← hS]; exact hev
    subst hx
    have w0 := hfill _ (hmem (false, 5 + off / 8, dst) (by simp [cpOf]))
    have w1 := hfill _ (hmem (false, 5 + off / 8 + 1, dst + 1) (by simp [cpOf]))
    simp only [cpV, Bool.false_eq_true, if_false] at w0 w1
    have hpl : (packBytes π.data.toList).length = (π.size + 7) / 8 := by
      rw [packBytes_length, ← WitnessSending.size_eq_length]
    have t0 : I.getD (5 + off / 8) 0 = (packBytes π.data.toList).getD (off / 8) 0 := by
      rw [hI, getD_toArray, tape_getD_proof c π L (by rw [hs]; omega), ← List.getD_eq_getElem _ 0]
    have t1 : I.getD (5 + off / 8 + 1) 0 = (packBytes π.data.toList).getD (off / 8 + 1) 0 := by
      rw [hI, getD_toArray, show 5 + off / 8 + 1 = 5 + (off / 8 + 1) by omega,
        tape_getD_proof c π L (by rw [hs]; omega), ← List.getD_eq_getElem _ 0]
    have k0 : Lvm.FS.kOfBytes ((π.data.toList.drop off).take 16) = Lvm.FS.kOfBytes (π.data.toList.drop off) := by
      rw [kOfBytes_decLE, kOfBytes_decLE, List.take_take]; rfl
    have k1 : Lvm.FS.kOfBytes (((π.data.toList.drop off).take 16).drop 8) =
        Lvm.FS.kOfBytes (π.data.toList.drop (off + 8)) := by
      rw [kOfBytes_decLE, kOfBytes_decLE]
      congr 1
      simp [List.drop_take, List.take_take, List.drop_drop]
    unfold Lvm6.X.rdE2 rdK e2OfE
    rw [w0, w1, t0, t1, wK_packBytes6 _ (by omega), wK_packBytes6 _ (by omega), eOfBytes_limb0, eOfBytes_limb1,
      k0, k1, show 8 * (off / 8) = off by omega, show 8 * (off / 8 + 1) = off + 8 by omega]
  | smp p => intro hev; exact hev.elim
  | cap => intro hev; exact hev.elim
  | opn => intro hev; exact hev.elim

end Values

/-! ## Rows and destination frame -/

def RowsDB (M : Mem) (h : List Ev) : Prop :=
  (commits h).length = 3 ∧
    ∀ i < 3, ((commits h).getD i default).1 = htB i ∧ ((commits h).getD i default).2.1 = zpB i + occB i ∧
      (∀ p, ∀ t < zpB i, (((commits h).getD i default).2.2 p).getD t 0 = 0) ∧
      ∀ p < 2 ^ htB i, ∀ t < occB i, rdK M (wBB i + occB i * p + t) =
        (((commits h).getD i default).2.2 p).getD (zpB i + t) 0

theorem notin_dstsB {y : ℕ} (hy : y < 33554432 ∨ 67108864 ≤ y) : y ∉ fillTabB.map fun e ↦ e.2.2 := by
  intro hm
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hm
  have := List.all_eq_true.1 fill_okB.1 e he
  simp only [cpOK, Bool.and_eq_true, decide_eq_true_eq] at this
  omega

end Lvm6.XB
end BroadLvm6XBFill

section BroadLvm6XBClose
-- Shape B (`M = 22`, `CONV-SIZE-25b`): re-export of `Lvm6XBFill` (the live Subfield32 descent
-- budget and semantic bridge live in `Subfield32Budget` and `Subfield32GlueXBClose`).
end BroadLvm6XBClose
