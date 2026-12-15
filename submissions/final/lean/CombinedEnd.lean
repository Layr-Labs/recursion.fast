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

private theorem comRegOk_base6 (hB : V.staticOk6 V.base6 = true) : PhB.ComRegOk V.base6.Ti := by
  have hS := V.staticOk6_ok hB
  refine ⟨hS.streamRegs.com, ?_, ?_⟩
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
  have hr := qlen_ringB
  have hw := qlen_whirPB
  generalize Ty.phiVarsE = n
  exact QLen.bind' (qlen_e2Reads n) fun _ ↦ QLen.bind' hc fun _ ↦ QLen.bind' hs fun _ ↦
    QLen.bind' (ht _ _ _ _ _) fun _ ↦ QLen.bind' (qlen_require _) fun _ ↦
      QLen.bind' (hr _ _ _) fun _ ↦ hw _⟩

theorem qlenAll_P₂ : QLenAll P₂ := qlenAll_progB V.iBdep (tyB V.iBdep)

end Lvm6.Subfield32.Snd
