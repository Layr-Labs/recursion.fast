-- Shape-B top-level program `P₂`, its composed specification `SIB`, schedule conformance `followsP₂`,
-- query-length witness `qlenAll_P₂`, and header/static bridge lemmas (`ok₂`, `u64At_take`, `hdrB_of_ok`,
-- `ok_schemeBU`, `staticB`, `hngOf`, `QLenAll`).
import CombinedChain
import CombinedFollow
import Lvm6VTwBFast
import Lvm6NodeBThm
import Lvm6UnionBSnd

set_option autoImplicit false

namespace Lvm6.Subfield32.Snd

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.T Lvm6.Cert
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.X (pick6)
open Lvm6.Ty (phiVarsE)
open scoped NNReal ENNReal

/-- **Shape-B header check**: node mode (`b = 1`) plus `hdrOkWithM` at `Cert.magicB` and `2 ^ P17B.logN`. -/
def ok₂ (vk c : Digest) (x : List UInt8) : Bool :=
  (Lvm.u64At ⟨x.toArray⟩ 8 == 1) && V.hdrOkWithM Cert.magicB leafStmt nodeStmt (2 ^ P17B.logN) vk c ⟨x.toArray⟩

private theorem getBang_take824 (π : Proof) {k : ℕ} (hk : k < 824) :
    (ByteArray.mk (π.data.toList.take 824).toArray).get! k = π.get! k := by
  rw [Lvm.Replay.get!_bl, Lvm.Replay.bl_mk, Lvm.Replay.get!_bl]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hk, if_true, Lvm.Replay.bl]

/-- Taking the 824-byte header preserves `Lvm.u64At · 8`. -/
theorem u64At_take (π : Proof) : Lvm.u64At ⟨(π.data.toList.take 824).toArray⟩ 8 = Lvm.u64At π 8 := by
  unfold Lvm.u64At
  simp only [getBang_take824 π (show 8 + 0 < 824 by omega),
    getBang_take824 π (show 8 + 1 < 824 by omega),
    getBang_take824 π (show 8 + 2 < 824 by omega),
    getBang_take824 π (show 8 + 3 < 824 by omega),
    getBang_take824 π (show 8 + 4 < 824 by omega),
    getBang_take824 π (show 8 + 5 < 824 by omega),
    getBang_take824 π (show 8 + 6 < 824 by omega),
    getBang_take824 π (show 8 + 7 < 824 by omega)]

theorem ok_schemeBU (Φ : Phases) (vk : Digest) (P : List UInt8 → VerifierProgram Bool)
    (ok : Digest → List UInt8 → Bool) (c : Digest) (x : List UInt8) :
    (schemeBU Φ vk P ok).ok c x = ok c x := rfl

private theorem eq_of_stmtOk {c : Digest} {y : Hdr} (h : stmtOk c y = true) : c = stmtOf y :=
  @of_decide_eq_true _ _ h

/-- An `ok₂`-accepted header is in node mode (`b = 1`) with statement `c`, key `vk`, and `phiVarsE` point coords. -/
theorem hdrB_of_ok {vk c : Digest} {x : List UInt8} (h : ok₂ vk c x = true) :
    (hdrView P17B x).b = 1 ∧ c = nodeStmt (hdrView P17B x).c' (leafStmt (hdrView P17B x).h (hdrView P17B x).n.toNat) ∧
      (hdrView P17B x).vk = vk ∧ (hdrView P17B x).accIn.1.length = phiVarsE := by
  unfold ok₂ at h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  have hb : (hdrView P17B x).b = 1 := (rdU64_eq_one x 8).mpr (beq_iff_eq.mp h1)
  have hchk := hdrView_of_checks P17B vk c x h2
  have hc : c = nodeStmt (hdrView P17B x).c' (leafStmt (hdrView P17B x).h (hdrView P17B x).n.toNat) := by
    have hs : c = stmtOf (hdrView P17B x) := eq_of_stmtOk hchk.2.1
    rw [hs, stmtOf, ite_eq_right (by rw [hb]; decide), leafStmtF_eq, nodeStmtF_eq]
  exact ⟨hb, hc, hchk.2.2, hchk.1.pt_len⟩

private theorem ksP_cellTgt_lt (n : ℕ) : Lvm6.Node.Dep.ksP.cellTgt n < 3 * 2 ^ 20 := by
  unfold Lvm6.KSP.KSParams.cellTgt
  cases hf : Lvm6.Node.Dep.ksP.fams.find? (·.holds n) with
  | none => norm_num
  | some f =>
    have hmem : f ∈ Lvm6.Node.Dep.ksP.fams := List.mem_of_find?_eq_some hf
    have hholds : f.holds n = true := List.find?_some (p := fun x : Lvm6.KSP.KSFam => x.holds n) hf
    have hbound : ∀ g ∈ Lvm6.Node.Dep.ksP.fams, 0 < g.w ∧ g.tb + (g.w - 1) * g.ts + 2 ^ g.cap ≤ 3 * 2 ^ 20 := by
      decide
    obtain ⟨hw, hle⟩ := hbound f hmem
    have hholds' : f.c0 ≤ n ∧ n < f.c0 + f.w * 2 ^ f.cap := of_decide_eq_true hholds
    have hdiv : (n - f.c0) / f.w < 2 ^ f.cap := Nat.div_lt_of_lt_mul (by omega)
    have hmod : (n - f.c0) % f.w < f.w := Nat.mod_lt _ hw
    have hmul : (n - f.c0) % f.w * f.ts ≤ (f.w - 1) * f.ts := Nat.mul_le_mul_right _ (by omega)
    dsimp only [Lvm6.KSP.KSFam.tgtOf, Lvm6.KSP.KSFam.tgt]
    omega

private theorem tiOfL_ksW_lt (lay : Lvm.Typed.Lay) (y : ℕ) :
    (Lvm6.Node.Ti.tiOfL lay).ksW y < 3 * 2 ^ 20 :=
  ksP_cellTgt_lt (Lvm6.KSP.cellOfWord lay y)

/-- No deployed `KS` cell is a `Y` cell of a virtual row: every lane of every `KS` family lies below the `Y` block,
above it, or inside the stored rows (`3008 ≤ row`) of one lane and half. -/
private theorem ksP_cellTgt_nv (n : ℕ) : ¬ Lvm6.NodeB.yVirtW (Lvm6.Node.Dep.ksP.cellTgt n) := by
  unfold Lvm6.KSP.KSParams.cellTgt
  cases hf : Lvm6.Node.Dep.ksP.fams.find? (·.holds n) with
  | none => exact Lvm6.NodeB.not_yVirtW_of_lt (by norm_num)
  | some f =>
    have hmem : f ∈ Lvm6.Node.Dep.ksP.fams := List.mem_of_find?_eq_some hf
    have hholds : f.holds n = true := List.find?_some (p := fun x : Lvm6.KSP.KSFam => x.holds n) hf
    have hbound : ∀ g ∈ Lvm6.Node.Dep.ksP.fams, 0 < g.w ∧ ∀ l < g.w,
        g.tb + l * g.ts + 2 ^ g.cap ≤ 2 ^ 21 + 224 * 2 ^ 12 ∨ 2 ^ 21 + 249 * 2 ^ 12 ≤ g.tb + l * g.ts ∨
          (2 ^ 21 + 224 * 2 ^ 12 ≤ g.tb + l * g.ts ∧
            3008 ≤ (g.tb + l * g.ts - (2 ^ 21 + 224 * 2 ^ 12)) % 2 ^ 12 ∧
            (g.tb + l * g.ts - (2 ^ 21 + 224 * 2 ^ 12)) % 2 ^ 12 + 2 ^ g.cap ≤ 2 ^ 12) := by
      decide
    obtain ⟨hw, hall⟩ := hbound f hmem
    have hholds' : f.c0 ≤ n ∧ n < f.c0 + f.w * 2 ^ f.cap := of_decide_eq_true hholds
    have hdiv : (n - f.c0) / f.w < 2 ^ f.cap := Nat.div_lt_of_lt_mul (by omega)
    have hmod : (n - f.c0) % f.w < f.w := Nat.mod_lt _ hw
    generalize hb : f.tb + (n - f.c0) % f.w * f.ts = base at *
    have hc := hall _ hmod
    rw [hb] at hc
    dsimp only [Lvm6.KSP.KSFam.tgtOf, Lvm6.KSP.KSFam.tgt]
    rw [hb]
    generalize hrow : (n - f.c0) / f.w = row at hdiv ⊢
    clear hrow
    unfold Lvm6.NodeB.yVirtW
    rcases hc with h | h | ⟨hl, hm, he⟩
    · omega
    · omega
    · have hrow' : row < 2 ^ 12 := by omega
      have hsum : (base - (2 ^ 21 + 224 * 2 ^ 12)) % 2 ^ 12 + row < 2 ^ 12 := by omega
      rw [show base + row - (2 ^ 21 + 224 * 2 ^ 12) =
             (base - (2 ^ 21 + 224 * 2 ^ 12)) + row by omega,
          Nat.add_mod, Nat.mod_eq_of_lt hrow', Nat.mod_eq_of_lt hsum]
      omega

private theorem tiOfL_ksW_nv (lay : Lvm.Typed.Lay) (y : ℕ) :
    ¬ Lvm6.NodeB.yVirtW ((Lvm6.Node.Ti.tiOfL lay).ksW y) :=
  ksP_cellTgt_nv (Lvm6.KSP.cellOfWord lay y)

private theorem comRegOk_base6 (hB : V.staticOk6 V.base6 = true) : PhB.ComRegOk V.base6.Ti := by
  have hS := V.staticOk6_ok hB
  refine ⟨hS.streamRegs.com, ?_, ?_, ?_⟩
  · intro y hy
    have hmem : (⟨0, 20, .com⟩, Lvm6.Node.Dep.regTgt V.base6.Ti.lay ⟨0, 20, .com⟩) ∈
        Lvm6.Node.Dep.regsOf V.base6.Ti.lay .com := by
      unfold Lvm6.Node.Dep.regsOf
      rw [hS.streamRegs.com]
      exact List.mem_cons_self
    have haff := (hS.node.regCom.2 _ hmem).2.2 y hy
    simpa only [Lvm6.Node.Dep.regTgt, Nat.zero_add, Nat.add_zero] using haff
  · intro y
    have hti : V.base6.Ti = Lvm6.Node.Ti.tiOfL Lvm6.Node.LayQ.layQ6 :=
      Lvm6.Node.Ti.tiOfLM_eq Lvm6.Node.LayQ.layQ6 rfl
    rw [hti]
    exact tiOfL_ksW_lt Lvm6.Node.LayQ.layQ6 y
  · intro y
    have hti : V.base6.Ti = Lvm6.Node.Ti.tiOfL Lvm6.Node.LayQ.layQ6 :=
      Lvm6.Node.Ti.tiOfLM_eq Lvm6.Node.LayQ.layQ6 rfl
    rw [hti]
    exact tiOfL_ksW_nv Lvm6.Node.LayQ.layQ6 y

/-- Static facts of the deployed shape-B instance from `V.staticOk6 V.base6 = true`. -/
theorem staticB (hB : V.staticOk6 V.base6 = true) (x : List UInt8) :
    PhB.StaticB (V.iBdep (hdrView P17B x)).Ti (V.iBdep (hdrView P17B x)).acc :=
  ⟨⟨(V.staticOk6_ok hB).lay, (V.staticOk6_ok hB).one⟩, V.accFix_len _, comRegOk_base6 hB⟩

theorem hngOf (P : List UInt8 → VerifierProgram Bool) (h : ∀ x, (P x).NoGrind) :
    ∀ x h', (P x).Reachable h' → grindBits h' = 0 :=
  fun x _ hr => reach_grindBits (h x) hr

/-- Packaged `QLen tPB` witness across all headers (prevents unfolding `P₂` during elaboration). -/
structure QLenAll (P : List UInt8 → VerifierProgram Bool) : Prop where
  q : ∀ x, QLen XB.tPB (P x)

/-- **The deployed shape-B verifier program** (`M = 22`, `25x24x24-TIGHT-b228`). -/
noncomputable def P₂ : List UInt8 → VerifierProgram Bool :=
  Lvm6.Subfield32.SpecB.progB V.iBdep (tyB V.iBdep)

/-- **Composed specification of `P₂`** (`SIB`, `εIB = 1663·2^-139`). -/
noncomputable def SIB (hB : V.staticOk6 V.base6 = true) (x : List UInt8) :
    Spec (P₂ x) (fun h ↦ h = []) (fun b h ↦ b = true → ExtB (V.iBdep (hdrView P17B x)) h ∧ RGB h)
      ((Params17BS.εIB : ℝ≥0) : ℝ≥0∞) 0 0 :=
  (specB V.iBdep x (staticB hB x)).mono (fun _ h ↦ h) (fun _ _ h ↦ h) Params17BS.εIB_coe.ge le_rfl le_rfl

theorem followsP₂ (x : List UInt8) : Follows (P₂ x) (opsOf (levsB P17B) (sched6B P17B)) :=
  progB_follows V.iBdep (tyB V.iBdep) x

theorem qlenAll_progB (iB : Hdr → ProgB.InstB) (tyC : Hdr → PhB.OutB → List StackClaim6) :
    QLenAll (Lvm6.Subfield32.SpecB.progB iB tyC) := ⟨fun x => by
  unfold Lvm6.Subfield32.SpecB.progB Lvm6.Subfield32.SpecB.restB
  have hc := qlen_commitB
  have hs := qlen_spongeB
  have ht := qlen_typedB
  have hf := qlen_frobB
  have hr := qlen_ringB
  have hw := qlen_whirPB
  generalize Ty.phiVarsE = n
  exact QLen.bind' (qlen_e2Reads n) fun _ ↦ QLen.bind' hc fun _ ↦ QLen.bind' hs fun _ ↦
    QLen.bind' (ht _ _ _ _ _ _) fun _ ↦ QLen.bind' (hf _ _) fun _ ↦ QLen.bind' (qlen_require _) fun _ ↦
      QLen.bind' (hr _ _) fun _ ↦ hw _⟩

theorem qlenAll_P₂ : QLenAll P₂ := qlenAll_progB V.iBdep (tyB V.iBdep)

/-! ## Adaptive Multi-Valued Specification (`SIBMchg`) for MCHG-Merkle -/

section MchgASpec

open Lvm6.Whir LeanVM.Protocol.EndToEnd.Front

theorem noQuery_of_follows {α : Type} : ∀ {p : VerifierProgram α} {os : List Op},
    Follows p os → NoOpn os → NoQuery p
  | .ret _, _, _, _ => noQuery_ret _
  | .fail, _, _, _ => noQuery_fail
  | .grind _ _, _, h, _ => False.elim h
  | .read _, _, h, ho => noQuery_read fun x =>
      noQuery_of_follows (h.2 x) (fun i hi => ho i (List.mem_of_mem_tail hi))
  | .sample _, _, h, ho => noQuery_sample fun c =>
      noQuery_of_follows (h.2 c) (fun i hi => ho i (List.mem_of_mem_tail hi))
  | .commit _ _ _, _, h, ho => noQuery_commit
      (noQuery_of_follows h.2 (fun i hi => ho i (List.mem_of_mem_tail hi)))
  | .query i _ _, _, h, ho => False.elim (ho i (List.mem_of_head? h.1))

/-- Draft-only copy of `CombinedEnd`'s private `HasHt26` (same body), so the private statements below elaborate here. -/
private def HasHt26 (h : List Ev) : Prop :=
  ∃ wd0 Wc, (commits h)[0]? = some (23, wd0, Wc)

private theorem hasHt26_append {h₀ l : List Ev} (hl : commits l = []) (h : HasHt26 h₀) : HasHt26 (h₀ ++ l) := by
  obtain ⟨wd0, Wc, hc⟩ := h
  refine ⟨wd0, Wc, ?_⟩
  rw [VerifierProgram.commits_app, hl, List.append_nil]; exact hc

private noncomputable def liftFollows {α : Type} {p : VerifierProgram α} {os : List Op}
    {Pre : List Ev → Prop} {Post : α → List Ev → Prop} {εmax : ℝ≥0∞}
    (hF : Follows p os) (ho : noOpnB os = true) (S : Spec p Pre Post εmax 0 0) :
    ASpecFam p Pre Post εmax :=
  ASpecFam.ofNoQuery (noQuery_of_follows hF (noOpn_of os ho)) (reach_noGrind_zero hF.noGrind) S

private noncomputable def commitSpecB_ht26 :
    Spec ProgB.commitB (fun h ↦ commits h = [])
      (fun c h ↦ Lvm6.Subfield32.Deployed.IDBc.pinned h ∧ (commits h).length = 1 ∧
        HasHt26 h ∧ Lvm6.Subfield32.Deployed.TiedB c.1 c.2 h) Lvm6.εI 0 0 :=
  (Lvm6.Subfield32.Deployed.commitSpecB.traceAnd (fun _ h ↦ HasHt26 h) fun h₀ l c hp _ ha ↦ by
    obtain ⟨W, b, x, ds, y, y', rfl, -, -⟩ := Lvm6.Subfield32.Deployed.commitB_run ha
    refine ⟨64, W, ?_⟩
    simp [VerifierProgram.commits_app, hp, commits]).mono
    (fun _ h ↦ h) (fun _ _ hp ↦ ⟨hp.1.1, hp.1.2.1, hp.2, hp.1.2.2⟩) le_rfl le_rfl le_rfl

open Classical in
private noncomputable def doomChainBMchg (i : ProgB.InstB) (hs : PhB.StaticB i.Ti i.acc) (pB : List E2)
    (c0 c1 : StackClaim6) (h0 : c0.Multiaffine 22) (h1 : c1.Multiaffine 22) :
    ASpecFam (Lvm6.Subfield32.SpecB.restB i (tyOf i) pB c0 c1)
      (fun h ↦ JTB c0 c1 h ∧ HasHt26 h ∧ Doomed Lvm6.Subfield32.Deployed.IDBc.cands (GoodPB i pB) h)
      (fun b _ ↦ b = false) Params17BS.εIB_enn :=
  have hasHt26_append : ∀ {h₀ l : List Ev}, commits l = [] → HasHt26 h₀ → HasHt26 (h₀ ++ l) :=
    fun {h₀ l} hl h => by
      obtain ⟨wd0, Wc, hc⟩ := h
      exact ⟨wd0, Wc, by rw [VerifierProgram.commits_app, hl, List.append_nil]; exact hc⟩
  (((liftFollows (SPB.spongeBodyD_follows (levsB P17B)) noOpn_partsB.2.2.1
      (((phaseSpecB (PhB.spongeRideDoomB i.Ti i.pwA (i.pwB pB) i.acc pB hs) SPB.spongeBodyD_noCommit c0 c1
        (fun _ ↦ True)).frame HasHt26
        (fun _ _ hr hj ↦ hasHt26_append (SPB.spongeBodyD_noCommit _ _ hr) hj)).retInv
        SpRetOK spongeBodyD_ma.ret)).mono
      (fun _ hp ↦ ⟨⟨hp.1, hp.2.2.mono fun _ hq ↦ hq.1⟩, hp.2.1⟩) (fun _ _ h ↦ h) le_rfl)).bind' fun s ↦
  if hsc : SpRetOK s then
  (((liftFollows (PhB.typedEndB_follows i.Ti i.pwA (i.pwB pB) i.acc pB s.2 (levsB P17B)) noOpn_partsB.2.2.2.1
      (((typedPhaseB i hs pB s.2 hsc.2.2 c0 c1 (fun q ↦ SPB.HoldsD s.1 q)).frame HasHt26
        (fun _ _ hr hj ↦ hasHt26_append (PhB.typedEndB_nc i.Ti i.pwA (i.pwB pB) i.acc pB s.2 _ _ hr) hj)).retInv
        (fun o ↦ ∀ c ∈ tyOf i o, c.Multiaffine 22)
        (PhB.typedEndB_ma i.Ti i.pwA (i.pwB pB) i.acc pB s.2 22).ret)).mono
      (fun _ hp ↦ ⟨⟨hp.1.1.2, hp.1.1.1.mono fun _ hq ↦ ⟨⟨hq.2.2, hq.1, hq.2.1⟩, trivial⟩⟩, hp.1.2⟩)
      (fun _ _ h ↦ h) le_rfl)).bind' fun o ↦
  if hty : ∀ c ∈ tyOf i o, c.Multiaffine 22 then
  (((liftFollows (ProgB.frobEndB_follows s.1.bit (PhB.wBitOf o) (levsB P17B)) noOpn_partsB.2.2.2.2.1
      (((phaseSpecB (ProgB.frobEndDoomB s.1.bit (PhB.wBitOf o)) (ProgB.frobEndB_nc s.1.bit (PhB.wBitOf o)) c0 c1
          (fun q ↦ (∀ c ∈ tyOf i o, c.Holds 22 q) ∧ ∀ c ∈ s.1.claims, c.Holds 22 q)).frame HasHt26
        (fun _ _ hr hj ↦ hasHt26_append (ProgB.frobEndB_nc s.1.bit (PhB.wBitOf o) _ _ hr) hj)).retInv
        (fun fin ↦ fin.Multiaffine 22) (ProgB.frobEndB_ma s.1.bit (PhB.wBitOf o)).ret)).mono
      (fun _ hp ↦ ⟨⟨hp.1.1.2, hp.1.1.1.mono fun _ hq ↦ ⟨hq.1.2, hq.2.1, hq.1.1, hq.2.2⟩⟩, hp.1.2⟩)
      (fun _ _ h ↦ h) le_rfl)).bind' fun fin ↦
  if hfin : fin.Multiaffine 22 then
  ((ASpecFam.require (c := (c0 :: c1 :: (s.1.claims ++ tyOf i o)).length + 1 ≤ P17B.J₀)
      (Post := fun _ h ↦ (((Doomed Lvm6.Subfield32.Deployed.IDBc.cands
        (fun q ↦ fin.Holds 22 q ∧ (∀ c ∈ tyOf i o, c.Holds 22 q) ∧ ∀ c ∈ s.1.claims, c.Holds 22 q) h ∧
        JTB c0 c1 h) ∧ HasHt26 h) ∧ (c0 :: c1 :: (s.1.claims ++ tyOf i o)).length + 1 ≤ P17B.J₀))
      fun _ hp hc ↦ ⟨hp.1, hc⟩).bind' fun _ ↦
    if hc : (c0 :: c1 :: (s.1.claims ++ tyOf i o)).length + 1 ≤ P17B.J₀ then
      ((liftFollows (ringPhaseB_follows P17B (levsB P17B) fin (c0 :: c1 :: (s.1.claims ++ tyOf i o)))
        noOpn_partsB.2.2.2.2.2
        ((ringSpecBH P17B fin (c0 :: c1 :: (s.1.claims ++ tyOf i o)) hc hfin
          (fun c hc' ↦ by
            simp only [List.mem_cons, List.mem_append] at hc'
            rcases hc' with rfl | rfl | hc' | hc'
            · exact h0
            · exact h1
            · exact hsc.1 c hc'
            · exact hty c hc')
          Lvm6.Subfield32.Deployed.IDBc.ball
          (fun h ↦ Lvm6.Subfield32.Deployed.IDBc.pinned h ∧ (commits h).length = 1)
          (fun h₀ l hp ↦ Lvm6.Subfield32.Deployed.IDBc.ball_append h₀ l hp.1)
          (fun h hp ↦ ⟨(Lvm6.Subfield32.Deployed.IDBc.ball_card h hp.1).1,
            (Lvm6.Subfield32.Deployed.IDBc.ball_card h hp.1).2⟩)).some.frame
          (fun h ↦ Lvm6.Subfield32.Deployed.IDBc.pinned h ∧ (commits h).length = 1 ∧ HasHt26 h)
          (fun h₀ l hr hj ↦
            ⟨Lvm6.Subfield32.Deployed.IDBc.pinned_append h₀ l hj.1,
              by rw [VerifierProgram.commits_app, ringPhaseB_noCommit P17B _ _ h₀ l hr, List.append_nil]; exact hj.2.1,
              hasHt26_append (ringPhaseB_noCommit P17B _ _ h₀ l hr) hj.2.2⟩))).mono
        (fun _ hp ↦ ⟨⟨⟨hp.1.1.2.1, hp.1.1.2.2.1⟩,
          (Lvm6.Subfield32.Deployed.TiedB.doomed_ball hp.1.1.2.2.2 hp.1.1.1).mono fun q hq ↦ by
            obtain ⟨hfinH, hst⟩ := hq
            exact ⟨⟨hst c0 (by simp), hst c1 (by simp)⟩, hfinH, (fun c hc' ↦ hst c (by simp [hc'])),
              fun c hc' ↦ hst c (by simp [hc'])⟩⟩,
          ⟨hp.1.1.2.1, hp.1.1.2.2.1, hp.1.2⟩⟩)
        (fun _ _ h ↦ h) le_rfl).bind' fun cl ↦
      if hcl : cl.Multiaffine 22 then
        (Lvm6.Subfield32.Deployed.openASpecDB cl (Lvm6.Subfield32.Deployed.MA_w₀B cl hcl)).some.mono
          (fun _ hp ↦ ⟨hp.2.2.1, hp.2.2.2, hp.1.2⟩) (fun _ _ h ↦ h) le_rfl
      else ASpecFam.dead.mono (fun _ hp ↦ hcl hp.1.1) (fun _ _ h ↦ h) le_rfl
    else ASpecFam.dead.mono (fun _ hp ↦ hc hp.2) (fun _ _ h ↦ h) le_rfl)
  else ASpecFam.dead.mono (fun _ hp ↦ hfin hp.2) (fun _ _ h ↦ h) le_rfl
  else ASpecFam.dead.mono (fun _ hp ↦ hty hp.2) (fun _ _ h ↦ h) le_rfl
  else ASpecFam.dead.mono (fun _ hp ↦ hsc hp.2) (fun _ _ h ↦ h) le_rfl

open Classical in
private noncomputable def extChainBMchg (i : ProgB.InstB) (pB : List E2)
    (c0 c1 : StackClaim6) (h0 : c0.Multiaffine 22) (h1 : c1.Multiaffine 22) :
    ASpecFam (Lvm6.Subfield32.SpecB.restB i (tyOf i) pB c0 c1) (fun h ↦ ExtTB i c0 c1 h ∧ HasHt26 h)
      (fun b h ↦ b = true → ExtB i h ∧ RGB h) Params17BS.εIB_enn :=
  have hasHt26_append : ∀ {h₀ l : List Ev}, commits l = [] → HasHt26 h₀ → HasHt26 (h₀ ++ l) :=
    fun {h₀ l} hl h => by
      obtain ⟨wd0, Wc, hc⟩ := h
      exact ⟨wd0, Wc, by rw [VerifierProgram.commits_app, hl, List.append_nil]; exact hc⟩
  (liftFollows (SPB.spongeBodyD_follows (levsB P17B)) noOpn_partsB.2.2.1
    (((extTBSpec SPB.spongeBodyD SPB.spongeBodyD_noCommit i c0 c1).frame HasHt26
      (fun _ _ hr hj ↦ hasHt26_append (SPB.spongeBodyD_noCommit _ _ hr) hj)).retInv
      SpRetOK spongeBodyD_ma.ret)).bind' fun s ↦
  if hsc : SpRetOK s then
  ((liftFollows (PhB.typedEndB_follows i.Ti i.pwA (i.pwB pB) i.acc pB s.2 (levsB P17B)) noOpn_partsB.2.2.2.1
    (((extTBSpec _ (PhB.typedEndB_nc i.Ti i.pwA (i.pwB pB) i.acc pB s.2) i c0 c1).frame HasHt26
      (fun _ _ hr hj ↦ hasHt26_append (PhB.typedEndB_nc i.Ti i.pwA (i.pwB pB) i.acc pB s.2 _ _ hr) hj)).retInv
      (fun o ↦ ∀ c ∈ tyOf i o, c.Multiaffine 22)
      (PhB.typedEndB_ma i.Ti i.pwA (i.pwB pB) i.acc pB s.2 22).ret)).mono
    (fun _ hp ↦ hp.1) (fun _ _ h ↦ h) le_rfl).bind' fun o ↦
  if hty : ∀ c ∈ tyOf i o, c.Multiaffine 22 then
  ((liftFollows (ProgB.frobEndB_follows s.1.bit (PhB.wBitOf o) (levsB P17B)) noOpn_partsB.2.2.2.2.1
    (((extTBSpec _ (ProgB.frobEndB_nc s.1.bit (PhB.wBitOf o)) i c0 c1).frame HasHt26
      (fun _ _ hr hj ↦ hasHt26_append (ProgB.frobEndB_nc s.1.bit (PhB.wBitOf o) _ _ hr) hj)).retInv
      (fun fin ↦ fin.Multiaffine 22) (ProgB.frobEndB_ma s.1.bit (PhB.wBitOf o)).ret)).mono
    (fun _ hp ↦ hp.1) (fun _ _ h ↦ h) le_rfl).bind' fun fin ↦
  if hfin : fin.Multiaffine 22 then
  ((ASpecFam.require (c := (c0 :: c1 :: (s.1.claims ++ tyOf i o)).length + 1 ≤ P17B.J₀)
      (Post := fun _ h ↦ (ExtTB i c0 c1 h ∧ HasHt26 h) ∧ (c0 :: c1 :: (s.1.claims ++ tyOf i o)).length + 1 ≤ P17B.J₀)
      fun _ hp hc ↦ ⟨hp.1, hc⟩).bind' fun _ ↦
    if hc : (c0 :: c1 :: (s.1.claims ++ tyOf i o)).length + 1 ≤ P17B.J₀ then
      ((liftFollows (ringPhaseB_follows P17B (levsB P17B) fin (c0 :: c1 :: (s.1.claims ++ tyOf i o)))
        noOpn_partsB.2.2.2.2.2
        ((ringSpecBHU P17B fin (c0 :: c1 :: (s.1.claims ++ tyOf i o)) hc hfin
          (fun c hc' ↦ by
            simp only [List.mem_cons, List.mem_append] at hc'
            rcases hc' with rfl | rfl | hc' | hc'
            · exact h0
            · exact h1
            · exact hsc.1 c hc'
            · exact hty c hc')
          Lvm6.Subfield32.Deployed.IDBc.ball Lvm6.Subfield32.Deployed.IDBc.pinned
          (fun h₀ l hp ↦ Lvm6.Subfield32.Deployed.IDBc.ball_append h₀ l hp)
          (fun h hp ↦ ⟨(Lvm6.Subfield32.Deployed.IDBc.ball_card h hp).1,
            (Lvm6.Subfield32.Deployed.IDBc.ball_card h hp).2⟩)).frame
          (fun h ↦ ExtTB i c0 c1 h ∧ HasHt26 h)
          fun h₀ l hr hj ↦ ⟨extTB_append (ringPhaseB_noCommit P17B _ _ h₀ l hr) hj.1,
            hasHt26_append (ringPhaseB_noCommit P17B _ _ h₀ l hr) hj.2⟩)).mono
        (fun _ hp ↦ ⟨hp.1.1.1.1, hp.1⟩) (fun _ _ h ↦ h) le_rfl).bind' fun cl ↦
      ((Lvm6.Subfield32.Deployed.openGoodA_B cl).some.frameAll
        (fun h ↦ ExtB i h ∧ cl.Multiaffine 22 ∧
          ∀ q ∈ Lvm6.Subfield32.Deployed.IDBc.ball h, cl.Holds 22 q → q ∈ Lvm6.Subfield32.Deployed.IDBc.cands h)
        fun h₀ l h ↦ ⟨extB_append l h.1, h.2.1, fun q hq hcl ↦ by
          rw [Lvm6.Subfield32.Deployed.IDBc.cands_append h₀ l h.1.1]
          exact h.2.2 q (by rwa [Lvm6.Subfield32.Deployed.IDBc.ball_append h₀ l h.1.1] at hq) hcl⟩).mono
        (fun _ hp ↦ ⟨⟨hp.2.1.2.1, hp.2.2⟩, hp.2.1.1, hp.1.1, fun q hq hcl ↦
          (hp.2.1.2.2 q hq).1 ⟨(hp.1.2 q hq hcl).2 c0 (by simp), (hp.1.2 q hq hcl).2 c1 (by simp)⟩⟩)
        (fun _ _ hp hb ↦ ⟨hp.2.1, cl, hp.2.2.1, hp.2.2.2, hp.1 hb⟩) le_rfl
    else ASpecFam.dead.mono (fun _ hp ↦ hc hp.2) (fun _ _ h ↦ h) le_rfl)
  else ASpecFam.dead.mono (fun _ hp ↦ hfin hp.2) (fun _ _ h ↦ h) le_rfl
  else ASpecFam.dead.mono (fun _ hp ↦ hty hp.2) (fun _ _ h ↦ h) le_rfl
  else ASpecFam.dead.mono (fun _ hp ↦ hsc hp.2) (fun _ _ h ↦ h) le_rfl

private noncomputable def restSpecBMchg (i : ProgB.InstB) (hs : PhB.StaticB i.Ti i.acc) (pB : List E2)
    (hpB : pB.length = phiVarsE) (c0 c1 : StackClaim6) (h0 : c0.Multiaffine 22) (h1 : c1.Multiaffine 22) :
    ASpecFam (Lvm6.Subfield32.SpecB.restB i (tyOf i) pB c0 c1)
      (fun h ↦ Lvm6.Subfield32.Deployed.IDBc.pinned h ∧ (commits h).length = 1 ∧ HasHt26 h ∧
        Lvm6.Subfield32.Deployed.TiedB c0 c1 h)
      (fun b h ↦ b = true → ExtB i h ∧ RGB h) Params17BS.εIB_enn := by
  classical
  refine (ASpecFam.exPre (ι := Bool) (Pre := casePre (fun h ↦ ExtTB i c0 c1 h ∧ HasHt26 h)
    (fun h ↦ JTB c0 c1 h ∧ HasHt26 h ∧ Doomed Lvm6.Subfield32.Deployed.IDBc.cands (GoodPB i pB) h))
    fun j ↦ ?_).mono (fun h hp ↦ ?_) (fun _ _ h ↦ h) le_rfl
  · cases j
    · exact (doomChainBMchg i hs pB c0 c1 h0 h1).mono (fun _ h ↦ h)
        (fun b _ hb hb' ↦ by simp [hb] at hb') le_rfl
    · exact extChainBMchg i pB c0 c1 h0 h1
  · by_cases he : ExtB i h
    · exact ⟨true, ⟨he, hp.2.1, hp.2.2.2⟩, hp.2.2.1⟩
    · exact ⟨false, ⟨hp.1, hp.2.1, hp.2.2.2⟩, hp.2.2.1, fun q hq hg ↦ he ⟨hp.1, q, hq, pB, hpB, hg⟩⟩

open Classical in
/-- **Composed MCHG-Merkle adaptive specification of `progB`** (`εIB = 2023·2^-139`). -/
noncomputable def specBMchg (iB : Hdr → ProgB.InstB) (x : List UInt8)
    (hs : PhB.StaticB (iB (hdrView P17B x)).Ti (iB (hdrView P17B x)).acc) :
    ASpecFam (Lvm6.Subfield32.SpecB.progB iB (tyB iB) x) (fun h ↦ h = [])
      (fun b h ↦ b = true → ExtB (iB (hdrView P17B x)) h ∧ RGB h) Params17BS.εIB_enn :=
  let commitSpecB_ht26 :
    Spec ProgB.commitB (fun h ↦ commits h = [])
      (fun c h ↦ Lvm6.Subfield32.Deployed.IDBc.pinned h ∧ (commits h).length = 1 ∧
        HasHt26 h ∧ Lvm6.Subfield32.Deployed.TiedB c.1 c.2 h) Lvm6.εI 0 0 :=
    (Lvm6.Subfield32.Deployed.commitSpecB.traceAnd (fun _ h ↦ HasHt26 h) fun h₀ l c hp _ ha ↦ by
      obtain ⟨W, b, x, ds, y, y', rfl, -, -⟩ := Lvm6.Subfield32.Deployed.commitB_run ha
      refine ⟨64, W, ?_⟩
      simp [VerifierProgram.commits_app, hp, commits]).mono
      (fun _ h ↦ h) (fun _ _ hp ↦ ⟨hp.1.1, hp.1.2.1, hp.2, hp.1.2.2⟩) le_rfl le_rfl le_rfl
  ((liftFollows (by rw [pBReads_ops]; exact (Ty.fp_e2Reads phiVarsE).follows) noOpn_partsB.1
    ((e2ReadsSpec0 (εmax := Params17BS.εIB_enn) (fun h ↦ commits h = [])
      (fun h x hp ↦ by rw [VerifierProgram.commits_app, hp]; rfl) phiVarsE).mono
    (fun h hp ↦ by subst hp; rfl) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl))).bind' fun pB ↦
  if hpB : pB.length = phiVarsE then
    ((liftFollows commitB_follows noOpn_partsB.2.1
      ((commitSpecB_ht26.retInv (fun c ↦ c.1.Multiaffine 22 ∧ c.2.Multiaffine 22)
        Lvm6.Subfield32.Deployed.commitB_ma.ret).mono
        (fun _ hp ↦ hp.2) (fun _ _ h ↦ h) Params17BS.eps25_le_εIB le_rfl le_rfl))).bind' fun c ↦
    if h0 : c.1.Multiaffine 22 ∧ c.2.Multiaffine 22 then
      (restSpecBMchg (iB (hdrView P17B x)) hs pB hpB c.1 c.2 h0.1 h0.2).mono (fun _ hp ↦ hp.1) (fun _ _ h ↦ h) le_rfl
    else ASpecFam.dead.mono (fun _ hp ↦ h0 hp.2) (fun _ _ h ↦ h) le_rfl
  else ASpecFam.dead.mono (fun _ hp ↦ hpB hp.1) (fun _ _ h ↦ h) le_rfl

/-- **Composed MCHG-Merkle adaptive specification of `P₂`** (`SIBMchg`, `εIB = 2023·2^-139`). -/
noncomputable def SIBMchg (hB : V.staticOk6 V.base6 = true) (x : List UInt8) :
    ASpecFam (P₂ x) (fun h ↦ h = []) (fun b h ↦ b = true → ExtB (V.iBdep (hdrView P17B x)) h ∧ RGB h)
      ((Params17BS.εIB : ℝ≥0) : ℝ≥0∞) :=
  (specBMchg V.iBdep x (staticB hB x)).mono (fun _ h ↦ h) (fun _ _ h ↦ h) Params17BS.εIB_coe.ge

end MchgASpec

end Lvm6.Subfield32.Snd
