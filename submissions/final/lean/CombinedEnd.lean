-- Step-16 `1-SP` top-level program `P₂`, standalone scheme `schemeB16`, composed specifications `SIB` & `SIBMchg`,
-- schedule conformance `followsP₂`, query-length witness `qlenAll_P₂`, and header/static bridge lemmas
-- (`ok₂`, `u64At_take`, `hdrB_of_ok`, `ok_schemeB16`, `staticB`, `hngOf`, `QLenAll`). Zero legacy 3L imports!
import CombinedChain
import CombinedFollow
import Lvm6VTwBFast
import Lvm6NodeBThm
import PackedBundle0183Part1

set_option autoImplicit false

namespace Lvm6.Subfield32.Snd

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.T Lvm6.Cert
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Inner4Ary.Asm (tiPure4 tiLeaf4Copy1 tiPure4Of tiLeaf4Of layLeaf4 layPure4 guardInner4All
  guardInner4All_ok tiPure4Of_ok)
open scoped NNReal ENNReal

private theorem tiPure4_eq_of : tiPure4 = tiPure4Of layLeaf4 layPure4 := rfl
private theorem tiLeaf4Copy1_lay : tiLeaf4Copy1.lay = (tiLeaf4Of layLeaf4).lay := rfl
private theorem tiLeaf4Copy1_Q : tiLeaf4Copy1.Q = (tiLeaf4Of layLeaf4).Q := rfl
private theorem src?_eq_of_lay {a b : Lvm6.Ty.TInst6} (h : a.lay = b.lay) (y : ℕ) :
    a.src? y = b.src? y := by
  unfold Lvm6.Ty.TInst6.src?; rw [h]

/-- **Step-16 `1-SP` header check**: node mode (`b = 1`) plus `hdrOkWithM` at `Cert.magicB` and `2 ^ P17B.logN`. -/
def ok₂ (vk c : Digest) (x : List UInt8) : Bool :=
  (Lvm.u64At ⟨x.toArray⟩ 8 == 1) && V.hdrOkWithM Cert.magicB leafStmt nodeStmt (2 ^ P17B.logN) vk c ⟨x.toArray⟩

private theorem getBang_take840 (π : Proof) {k : ℕ} (hk : k < 840) :
    (ByteArray.mk (π.data.toList.take 840).toArray).get! k = π.get! k := by
  rw [Lvm.Replay.get!_bl, Lvm.Replay.bl_mk, Lvm.Replay.get!_bl]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hk, ite_true, Lvm.Replay.bl]

/-- Taking the 840-byte header preserves `Lvm.u64At · 8`. -/
theorem u64At_take (π : Proof) : Lvm.u64At ⟨(π.data.toList.take 840).toArray⟩ 8 = Lvm.u64At π 8 := by
  unfold Lvm.u64At
  simp only [getBang_take840 π (show 8 + 0 < 840 by omega),
    getBang_take840 π (show 8 + 1 < 840 by omega),
    getBang_take840 π (show 8 + 2 < 840 by omega),
    getBang_take840 π (show 8 + 3 < 840 by omega),
    getBang_take840 π (show 8 + 4 < 840 by omega),
    getBang_take840 π (show 8 + 5 < 840 by omega),
    getBang_take840 π (show 8 + 6 < 840 by omega),
    getBang_take840 π (show 8 + 7 < 840 by omega)]

/-- Standalone Step-16 `1-SP` scheme (`0x03`, `toVB P17B`, `hdrLen = 840 B`, zero legacy 3L dependency).
The `isB π` header guard ensures `ValidStmt (schemeB16 ...) x → isBH x = true` (byte 7 = `0x03`),
making the `schemeB16` (`0x03`) FS forest strictly disjoint from `VInner4` (`0x02`). -/
noncomputable def schemeB16 (vk : Digest) (P : List UInt8 → VerifierProgram Bool)
    (ok : Digest → List UInt8 → Bool) : Scheme :=
  { V.schemePM Cert.magicB (toVB P17B) vk P with
    hdr := fun π => if Cert.isB π then V.hdr6 (toVB P17B) π else none
    ok := ok }

theorem hdr_schemeB16_isB (vk : Digest) (P : List UInt8 → VerifierProgram Bool)
    (ok : Digest → List UInt8 → Bool) {π : Proof} (hb : Cert.isB π = true) :
    (schemeB16 vk P ok).hdr π = V.hdr6 (toVB P17B) π := by
  show (if Cert.isB π then V.hdr6 (toVB P17B) π else none) = V.hdr6 (toVB P17B) π
  rw [hb]; rfl

theorem isBH_of_hdr_schemeB16 {vk : Digest} {P : List UInt8 → VerifierProgram Bool}
    {ok : Digest → List UInt8 → Bool} {π : Proof} {x body : List UInt8}
    (h : (schemeB16 vk P ok).hdr π = some (x, body)) :
    Cert.isBH x = true ∧ x.length = 840 := by
  change (if Cert.isB π then V.hdr6 (toVB P17B) π else none) = some (x, body) at h
  split_ifs at h with hb
  unfold V.hdr6 at h
  split_ifs at h with hsz
  obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj h)
  have h840 : V.hdrLen (toVB P17B) = 840 := rfl
  rw [h840] at hsz ⊢
  exact ⟨(Cert.isBH_take π 840 (by decide)).trans hb, by rw [List.length_take, Array.length_toList]; exact Nat.min_eq_left hsz⟩

theorem ok_schemeB16 (vk : Digest) (P : List UInt8 → VerifierProgram Bool)
    (ok : Digest → List UInt8 → Bool) (c : Digest) (x : List UInt8) :
    (schemeB16 vk P ok).ok c x = ok c x := rfl

theorem atS_schemeB16 (vk : Digest) (P : List UInt8 → VerifierProgram Bool)
    (ok : Digest → List UInt8 → Bool) (x : List UInt8) :
    (schemeB16 vk P ok).atS x = schemeB16 vk P ok := Scheme.atS_eq _ rfl x

private theorem eq_of_stmtOk {c : Digest} {y : Hdr} (h : stmtOk c y = true) : c = stmtOf y :=
  @of_decide_eq_true _ _ h

/-- An `ok₂`-accepted header is in node mode (`b = 1`) with statement `c`, key `vk`, and `44` (`phiVarsBoth`) point coords. -/
theorem hdrB_of_ok {vk c : Digest} {x : List UInt8} (h : ok₂ vk c x = true) :
    (hdrView P17B x).b = 1 ∧ c = nodeStmt (hdrView P17B x).c' (leafStmt (hdrView P17B x).h (hdrView P17B x).n.toNat) ∧
      (hdrView P17B x).vk = vk ∧ (hdrView P17B x).accIn.1.length = Lvm6.Inner4Ary.Ty2.phiVarsBoth := by
  unfold ok₂ at h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  have hb : (hdrView P17B x).b = 1 := (rdU64_eq_one x 8).mpr (beq_iff_eq.mp h1)
  have hchk := hdrView_of_checks P17B vk c x h2
  have hc : c = nodeStmt (hdrView P17B x).c' (leafStmt (hdrView P17B x).h (hdrView P17B x).n.toNat) := by
    have hs : c = stmtOf (hdrView P17B x) := eq_of_stmtOk hchk.2.1
    rw [hs, stmtOf, ite_eq_right (by rw [hb]; decide), leafStmtF_eq, nodeStmtF_eq]
  exact ⟨hb, hc, hchk.2.2, hchk.1.pt_len⟩

/-- Static facts of the deployed Step-16 `1-SP` two-circuit instance (`tiPure4` + `tiLeaf4Copy1`). -/
theorem staticB (hG : guardInner4All = true)
    (hB0 : V.regBoundsChkB 0 tiPure4 = true) (hB1 : V.regBoundsChkB 1 tiLeaf4Copy1 = true)
    {vk c : Digest} {x : List UInt8} (hok : ok₂ vk c x = true) :
    PhB.StaticB (V.iBdep (hdrView P17B x)).Ti0 (V.iBdep (hdrView P17B x)).Ti1 (V.iBdep (hdrView P17B x)).acc := by
  have hSL := (guardInner4All_ok hG).1
  have hSP := (guardInner4All_ok hG).2.1
  have hOk0 : tiPure4.Ok := by rw [tiPure4_eq_of]; exact tiPure4Of_ok hSP
  have hOk1 : tiLeaf4Copy1.Ok :=
    ⟨by rw [tiLeaf4Copy1_lay, tiLeaf4Copy1_Q]; exact hSL.lay,
     by rw [src?_eq_of_lay tiLeaf4Copy1_lay, tiLeaf4Copy1_lay]; exact hSL.one⟩
  exact ⟨hOk0, hOk1, (hdrB_of_ok hok).2.2.2, V.regBoundsChkB_sound hB0, V.regBoundsChkB_sound hB1⟩

theorem hngOf (P : List UInt8 → VerifierProgram Bool) (h : ∀ x, (P x).NoGrind) :
    ∀ x h', (P x).Reachable h' → grindBits h' = 0 :=
  fun x _ hr => reach_grindBits (h x) hr

/-- Packaged `QLen tPB16` witness across all headers (prevents unfolding `P₂` during elaboration). -/
structure QLenAll (P : List UInt8 → VerifierProgram Bool) : Prop where
  q : ∀ x, QLen tPB16 (P x)

/-- **The deployed Step-16 `1-SP` verifier program** (`T0-3L-S6D4-Mid`, `M_32 = 21`, `tiPure4` + `tiLeaf4Copy1`). -/
noncomputable def P₂ : List UInt8 → VerifierProgram Bool :=
  Lvm6.Subfield32.SpecB.progB V.iBdep (tyB V.iBdep)

/-- **Composed specification of `P₂`** (`SIB`, `εIB`). -/
noncomputable def SIB (hG : guardInner4All = true)
    (hB0 : V.regBoundsChkB 0 tiPure4 = true) (hB1 : V.regBoundsChkB 1 tiLeaf4Copy1 = true)
    {vk c : Digest} (x : List UInt8) (hok : ok₂ vk c x = true) :
    Spec (P₂ x) (fun h ↦ h = []) (fun b h ↦ b = true → ExtB (V.iBdep (hdrView P17B x)) h ∧ RGB h)
      ((Params17BS.εIB : ℝ≥0) : ℝ≥0∞) 0 0 :=
  (specB V.iBdep x (staticB hG hB0 hB1 hok)).mono (fun _ h ↦ h) (fun _ _ h ↦ h) Params17BS.εIB_coe.ge le_rfl le_rfl

theorem followsP₂ (x : List UInt8) : Follows (P₂ x) (opsOf (levsB P17B) (sched6B P17B)) :=
  progB_follows V.iBdep (tyB V.iBdep) x

theorem qlenAll_progB (iB : Hdr → ProgB.InstB) (tyC : Hdr → PhB.OutB → List StackClaim6) :
    QLenAll (Lvm6.Subfield32.SpecB.progB iB tyC) := ⟨fun x => progB_qlen iB tyC x⟩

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

private def HasHt25 (h : List Ev) : Prop :=
  ∃ wd0 Wc, (commits h)[0]? = some (25, wd0, Wc)

private theorem hasHt25_append {h₀ l : List Ev} (hl : commits l = []) (h : HasHt25 h₀) : HasHt25 (h₀ ++ l) := by
  obtain ⟨wd0, Wc, hc⟩ := h
  refine ⟨wd0, Wc, ?_⟩
  rw [VerifierProgram.commits_app, hl, List.append_nil]; exact hc

private noncomputable def liftFollows {α : Type} {p : VerifierProgram α} {os : List Op}
    {Pre : List Ev → Prop} {Post : α → List Ev → Prop} {εmax : ℝ≥0∞}
    (hF : Follows p os) (ho : noOpnB os = true) (S : Spec p Pre Post εmax 0 0) :
    ASpec p Pre Post εmax :=
  ASpec.ofNoQuery (noQuery_of_follows hF (noOpn_of os ho)) (reach_noGrind_zero hF.noGrind) S

private noncomputable def commitSpecB_ht25 :
    Spec ProgB.commitB (fun h ↦ commits h = [])
      (fun c h ↦ Lvm6.Subfield32.Deployed.IDBc.pinned h ∧ (commits h).length = 1 ∧
        HasHt25 h ∧ Lvm6.Subfield32.Deployed.TiedB c.1 c.2 h) Lvm6.εI 0 0 :=
  (Lvm6.Subfield32.Deployed.commitSpecB.traceAnd (fun _ h ↦ HasHt25 h) fun h₀ l c hp _ ha ↦ by
    obtain ⟨W, x, ds, y, y', rfl, -, -⟩ := Lvm6.Subfield32.Deployed.commitB_run ha
    refine ⟨32, W, ?_⟩
    simp [VerifierProgram.commits_app, hp, commits]).mono
    (fun _ h ↦ h) (fun _ _ hp ↦ ⟨hp.1.1, hp.1.2.1, hp.2, hp.1.2.2⟩) le_rfl le_rfl le_rfl

open Classical in
private noncomputable def doomChainBMchg (i : ProgB.InstB) (hs : PhB.StaticB i.Ti0 i.Ti1 i.acc)
    (c0 c1 : StackClaim6) (h0 : c0.Multiaffine 21) (h1 : c1.Multiaffine 21) :
    ASpec (Lvm6.Subfield32.SpecB.restB i (tyOf i) c0 c1)
      (fun h ↦ JTB c0 c1 h ∧ HasHt25 h ∧ Doomed Lvm6.Subfield32.Deployed.IDBc.cands (GoodPB i) h)
      (fun b _ ↦ b = false) Params17BS.εIB_enn :=
  ((liftFollows (SPB.spongeBodyB_follows (levsB P17B)) noOpn_partsB.2.1
      (((spongePhaseB c0 c1 (fun q ↦ PhB.TStackB i.Ti0 i.Ti1 i.pwA i.pwB i.acc q ∧ IsLowB q)).mono
        (Pre' := fun h ↦ JTB c0 c1 h ∧ Doomed Lvm6.Subfield32.Deployed.IDBc.cands (GoodPB i) h)
        (fun _ hp ↦ ⟨hp.1, fun q hq ⟨hS, hT, _⟩ ↦ hp.2 q hq ⟨hS, hT⟩⟩)
        (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).frame HasHt25
        (fun _ _ hr hj ↦ hasHt25_append (SPB.spongeBodyB_noCommit _ _ hr) hj))).mono
      (fun _ hp ↦ ⟨⟨hp.1, hp.2.2⟩, hp.2.1⟩) (fun _ _ h ↦ h) le_rfl).bind' fun sp ↦
  if hsp : KBB.SpongeShapeB 12 sp then
  ((liftFollows (PhB.typedProgB_follows i.Ti0 i.Ti1 i.pwA i.pwB i.acc (levsB P17B)) noOpn_partsB.2.2.1
      (((typedPhaseB i hs c0 c1
          (fun q ↦ KBB.SpongeClaimsB 12 25 (SPB.colOfB (Lvm6.Tower32.unpackStack32 q))
            (SPB.yOfB (Lvm6.Tower32.unpackStack32 q)) sp ∧ IsLowB q)).frame HasHt25
        (fun _ _ hr hj ↦ hasHt25_append (PhB.typedProgB_nc i.Ti0 i.Ti1 i.pwA i.pwB i.acc _ _ hr) hj)).retInv
        (fun o ↦ ∀ c ∈ tyOf i o, c.Multiaffine 21)
        (PhB.typedProgB_ma i.Ti0 i.Ti1 i.pwA i.pwB i.acc).ret)).mono
      (fun _ hp ↦ ⟨⟨hp.1.2, hp.1.1.2.mono fun _ ⟨hT, hSp, hL⟩ ↦ ⟨hSp, hT, hL⟩⟩, hp.2⟩)
      (fun _ _ h ↦ h) le_rfl).bind' fun o ↦
  if hty : o.ry.length = Lvm.Typed.yVars ∧ ∀ c ∈ tyOf i o, c.Multiaffine 21 then
  ((liftFollows (frobEndB_follows (levsB P17B) sp o) noOpn_partsB.2.2.2.1
      (((frobEndPhaseB c0 c1 sp hsp o hty.1
          (fun q ↦ (∀ c ∈ tyOf i o, c.Holds 21 q) ∧ IsLowB q) (fun _ h ↦ h.2)).frame HasHt25
        (fun _ _ hr hj ↦ hasHt25_append (frobEndB_noCommit sp o _ _ hr) hj)).retInv
        (fun fb ↦ fb.Multiaffine 21) (frobEndB_ma sp o).ret)).mono
      (fun _ hp ↦ ⟨⟨hp.1.1.2, hp.1.1.1.2.mono fun _ ⟨⟨hSp, hW⟩, hTy, hL⟩ ↦ ⟨hW, hTy, hSp, hL⟩⟩, hp.1.2⟩)
      (fun _ _ h ↦ h) le_rfl).bind' fun fb ↦
  if hfb : fb.Multiaffine 21 then
  ((ASpec.require (c := 1 + (c0 :: c1 :: tyOf i o).length ≤ P17B.J₀)
      (Post := fun _ h ↦ (((Doomed Lvm6.Subfield32.Deployed.IDBc.cands
        (fun q ↦ fb.Holds 21 q ∧ (∀ c ∈ tyOf i o, c.Holds 21 q) ∧ IsLowB q) h ∧
        JTB c0 c1 h) ∧ HasHt25 h) ∧ 1 + (c0 :: c1 :: tyOf i o).length ≤ P17B.J₀))
      fun _ hp hc ↦ ⟨hp.1, hc⟩).bind' fun _ ↦
    if hc : 1 + (c0 :: c1 :: tyOf i o).length ≤ P17B.J₀ then
      ((liftFollows (ringPhaseB_follows P17B (levsB P17B) fb (c0 :: c1 :: tyOf i o))
        noOpn_partsB.2.2.2.2
        ((ringSpecBH P17B fb (c0 :: c1 :: tyOf i o) (by omega) hfb
          (fun c hc' ↦ by
            simp only [List.mem_cons] at hc'
            rcases hc' with rfl | rfl | hc'
            · exact h0
            · exact h1
            · exact hty.2 c hc')
          Lvm6.Subfield32.Deployed.IDBc.ball
          (fun h ↦ Lvm6.Subfield32.Deployed.IDBc.pinned h ∧ (commits h).length = 1)
          (fun h₀ l hp ↦ Lvm6.Subfield32.Deployed.IDBc.ball_append h₀ l hp.1)
          (fun h hp ↦ ⟨(Lvm6.Subfield32.Deployed.IDBc.ball_card h hp.1).1,
            (Lvm6.Subfield32.Deployed.IDBc.ball_card h hp.1).2⟩)).some.frame
          (fun h ↦ Lvm6.Subfield32.Deployed.IDBc.pinned h ∧ (commits h).length = 1 ∧ HasHt25 h)
          (fun h₀ l hr hj ↦
            ⟨Lvm6.Subfield32.Deployed.IDBc.pinned_append h₀ l hj.1,
              by rw [VerifierProgram.commits_app, ringPhaseB_noCommit P17B _ _ h₀ l hr, List.append_nil]; exact hj.2.1,
              hasHt25_append (ringPhaseB_noCommit P17B _ _ h₀ l hr) hj.2.2⟩))).mono
        (fun _ hp ↦ ⟨⟨⟨hp.1.1.2.1, hp.1.1.2.2.1⟩,
          (Lvm6.Subfield32.Deployed.TiedB.doomed_ball hp.1.1.2.2.2 hp.1.1.1).mono fun q hq ↦ by
            obtain ⟨⟨hfbQ, hst⟩, hlow⟩ := hq
            exact ⟨⟨hst c0 (by simp), hst c1 (by simp)⟩, hfbQ,
              (fun c hc' ↦ hst c (by simp [hc'])), fun idx hidx ↦ hlow ⟨idx, hidx⟩⟩⟩,
          ⟨hp.1.1.2.1, hp.1.1.2.2.1, hp.1.2⟩⟩)
        (fun _ _ h ↦ h) le_rfl).bind' fun cl ↦
      if hcl : cl.Multiaffine 21 then
        (Lvm6.Subfield32.Deployed.openASpecDB cl (Lvm6.Subfield32.Deployed.MA_w₀B cl hcl)).some.mono
          (fun _ hp ↦ ⟨hp.2.2.1, hp.2.2.2, fun q hq hclQ ↦
            hp.1.2 q hq ⟨hclQ, fun x ↦ Lvm6.Subfield32.Deployed.ballDB_mem_low hq x.1⟩⟩)
          (fun _ _ h ↦ h) le_rfl
      else ASpec.dead.mono (fun _ hp ↦ hcl hp.1.1) (fun _ _ h ↦ h) le_rfl
    else ASpec.dead.mono (fun _ hp ↦ hc hp.2) (fun _ _ h ↦ h) le_rfl)
  else ASpec.dead.mono (fun _ hp ↦ hfb hp.2) (fun _ _ h ↦ h) le_rfl
  else ASpec.dead.mono (fun _ hp ↦ hty ⟨hp.1.1.1.1, hp.2⟩) (fun _ _ h ↦ h) le_rfl
  else ASpec.dead.mono (fun _ hp ↦ hsp hp.1.1.1) (fun _ _ h ↦ h) le_rfl

open Classical in
private noncomputable def extChainBMchg (i : ProgB.InstB)
    (c0 c1 : StackClaim6) (h0 : c0.Multiaffine 21) (h1 : c1.Multiaffine 21) :
    ASpec (Lvm6.Subfield32.SpecB.restB i (tyOf i) c0 c1) (fun h ↦ ExtTB i c0 c1 h ∧ HasHt25 h)
      (fun b h ↦ b = true → ExtB i h ∧ RGB h) Params17BS.εIB_enn :=
  (liftFollows (SPB.spongeBodyB_follows (levsB P17B)) noOpn_partsB.2.1
    ((extTBSpec SPB.spongeBodyB SPB.spongeBodyB_noCommit i c0 c1).frame HasHt25
      (fun _ _ hr hj ↦ hasHt25_append (SPB.spongeBodyB_noCommit _ _ hr) hj))).bind' fun sp ↦
  (liftFollows (PhB.typedProgB_follows i.Ti0 i.Ti1 i.pwA i.pwB i.acc (levsB P17B)) noOpn_partsB.2.2.1
    (((extTBSpec _ (PhB.typedProgB_nc i.Ti0 i.Ti1 i.pwA i.pwB i.acc) i c0 c1).frame HasHt25
      (fun _ _ hr hj ↦ hasHt25_append (PhB.typedProgB_nc i.Ti0 i.Ti1 i.pwA i.pwB i.acc _ _ hr) hj)).retInv
      (fun o ↦ ∀ c ∈ tyOf i o, c.Multiaffine 21)
      (PhB.typedProgB_ma i.Ti0 i.Ti1 i.pwA i.pwB i.acc).ret)).bind' fun o ↦
  if hty : ∀ c ∈ tyOf i o, c.Multiaffine 21 then
  ((liftFollows (frobEndB_follows (levsB P17B) sp o) noOpn_partsB.2.2.2.1
    (((extTBSpec _ (frobEndB_noCommit sp o) i c0 c1).frame HasHt25
      (fun _ _ hr hj ↦ hasHt25_append (frobEndB_noCommit sp o _ _ hr) hj)).retInv
      (fun fb ↦ fb.Multiaffine 21) (frobEndB_ma sp o).ret)).mono
    (fun _ hp ↦ hp.1) (fun _ _ h ↦ h) le_rfl).bind' fun fb ↦
  if hfb : fb.Multiaffine 21 then
  ((ASpec.require (c := 1 + (c0 :: c1 :: tyOf i o).length ≤ P17B.J₀)
      (Post := fun _ h ↦ (ExtTB i c0 c1 h ∧ HasHt25 h) ∧ 1 + (c0 :: c1 :: tyOf i o).length ≤ P17B.J₀)
      fun _ hp hc ↦ ⟨hp.1, hc⟩).bind' fun _ ↦
    if hc : 1 + (c0 :: c1 :: tyOf i o).length ≤ P17B.J₀ then
      ((liftFollows (ringPhaseB_follows P17B (levsB P17B) fb (c0 :: c1 :: tyOf i o))
        noOpn_partsB.2.2.2.2
        ((ringSpecBHU P17B fb (c0 :: c1 :: tyOf i o) (by omega) hfb
          (fun c hc' ↦ by
            simp only [List.mem_cons] at hc'
            rcases hc' with rfl | rfl | hc'
            · exact h0
            · exact h1
            · exact hty c hc')
          Lvm6.Subfield32.Deployed.IDBc.ball Lvm6.Subfield32.Deployed.IDBc.pinned
          (fun h₀ l hp ↦ Lvm6.Subfield32.Deployed.IDBc.ball_append h₀ l hp)
          (fun h hp ↦ ⟨(Lvm6.Subfield32.Deployed.IDBc.ball_card h hp).1,
            (Lvm6.Subfield32.Deployed.IDBc.ball_card h hp).2⟩)).frame
          (fun h ↦ ExtTB i c0 c1 h ∧ HasHt25 h)
          fun h₀ l hr hj ↦ ⟨extTB_append (ringPhaseB_noCommit P17B _ _ h₀ l hr) hj.1,
            hasHt25_append (ringPhaseB_noCommit P17B _ _ h₀ l hr) hj.2⟩)).mono
        (fun _ hp ↦ ⟨hp.1.1.1.1, hp.1⟩) (fun _ _ h ↦ h) le_rfl).bind' fun cl ↦
      ((Lvm6.Subfield32.Deployed.openGoodA_B cl).some.frameAll
        (fun h ↦ ExtB i h ∧ cl.Multiaffine 21 ∧
          ∀ q ∈ Lvm6.Subfield32.Deployed.IDBc.ball h, cl.Holds 21 q → q ∈ Lvm6.Subfield32.Deployed.IDBc.cands h)
        fun h₀ l h ↦ ⟨extB_append l h.1, h.2.1, fun q hq hcl ↦ by
          rw [Lvm6.Subfield32.Deployed.IDBc.cands_append h₀ l h.1.1]
          exact h.2.2 q (by rwa [Lvm6.Subfield32.Deployed.IDBc.ball_append h₀ l h.1.1] at hq) hcl⟩).mono
        (fun _ hp ↦ ⟨⟨hp.2.1.2.1, hp.2.2⟩, hp.2.1.1, hp.1.1, fun q hq hcl ↦
          let hl := fun x : Fin (2 ^ 21) ↦ Lvm6.Subfield32.Deployed.ballDB_mem_low hq x.1
          (hp.2.1.2.2 q hq).1 ⟨(hp.1.2 q hq hl hcl).2 c0 (by simp), (hp.1.2 q hq hl hcl).2 c1 (by simp)⟩⟩)
        (fun _ _ hp hb ↦ ⟨hp.2.1, cl, hp.2.2.1, hp.2.2.2, hp.1 hb⟩) le_rfl
    else ASpec.dead.mono (fun _ hp ↦ hc hp.2) (fun _ _ h ↦ h) le_rfl)
  else ASpec.dead.mono (fun _ hp ↦ hfb hp.2) (fun _ _ h ↦ h) le_rfl
  else ASpec.dead.mono (fun _ hp ↦ hty hp.2) (fun _ _ h ↦ h) le_rfl

private noncomputable def restSpecBMchg (i : ProgB.InstB) (hs : PhB.StaticB i.Ti0 i.Ti1 i.acc)
    (c0 c1 : StackClaim6) (h0 : c0.Multiaffine 21) (h1 : c1.Multiaffine 21) :
    ASpec (Lvm6.Subfield32.SpecB.restB i (tyOf i) c0 c1)
      (fun h ↦ Lvm6.Subfield32.Deployed.IDBc.pinned h ∧ (commits h).length = 1 ∧ HasHt25 h ∧
        Lvm6.Subfield32.Deployed.TiedB c0 c1 h)
      (fun b h ↦ b = true → ExtB i h ∧ RGB h) Params17BS.εIB_enn := by
  classical
  refine (ASpec.exPre (ι := Bool) (Pre := casePre (fun h ↦ ExtTB i c0 c1 h ∧ HasHt25 h)
    (fun h ↦ JTB c0 c1 h ∧ HasHt25 h ∧ Doomed Lvm6.Subfield32.Deployed.IDBc.cands (GoodPB i) h))
    fun j ↦ ?_).mono (fun h hp ↦ ?_) (fun _ _ h ↦ h) le_rfl
  · cases j
    · exact (doomChainBMchg i hs c0 c1 h0 h1).mono (fun _ h ↦ h)
        (fun b _ hb hb' ↦ by simp [hb] at hb') le_rfl
    · exact extChainBMchg i c0 c1 h0 h1
  · by_cases he : ExtB i h
    · exact ⟨true, ⟨he, hp.2.1, hp.2.2.2⟩, hp.2.2.1⟩
    · exact ⟨false, ⟨hp.1, hp.2.1, hp.2.2.2⟩, hp.2.2.1, fun q hq hg ↦ he ⟨hp.1, q, hq, hg⟩⟩

open Classical in
/-- **Composed MCHG-Merkle adaptive specification of `progB`** (`εIB`). -/
noncomputable def specBMchg (iB : Hdr → ProgB.InstB) (x : List UInt8)
    (hs : PhB.StaticB (iB (hdrView P17B x)).Ti0 (iB (hdrView P17B x)).Ti1 (iB (hdrView P17B x)).acc) :
    ASpec (Lvm6.Subfield32.SpecB.progB iB (tyB iB) x) (fun h ↦ h = [])
      (fun b h ↦ b = true → ExtB (iB (hdrView P17B x)) h ∧ RGB h) Params17BS.εIB_enn :=
  ((liftFollows commitB_follows noOpn_partsB.1
    ((commitSpecB_ht25.retInv (fun c ↦ c.1.Multiaffine 21 ∧ c.2.Multiaffine 21)
      Lvm6.Subfield32.Deployed.commitB_ma.ret).mono
      (fun h hp ↦ by subst hp; rfl) (fun _ _ h ↦ h) Params17BS.eps25_le_εIB le_rfl le_rfl))).bind' fun c ↦
  if h0 : c.1.Multiaffine 21 ∧ c.2.Multiaffine 21 then
    (restSpecBMchg (iB (hdrView P17B x)) hs c.1 c.2 h0.1 h0.2).mono (fun _ hp ↦ hp.1) (fun _ _ h ↦ h) le_rfl
  else ASpec.dead.mono (fun _ hp ↦ h0 hp.2) (fun _ _ h ↦ h) le_rfl

/-- **Composed MCHG-Merkle adaptive specification of `P₂`** (`SIBMchg`, `εIB`). -/
noncomputable def SIBMchg (hG : guardInner4All = true)
    (hB0 : V.regBoundsChkB 0 tiPure4 = true) (hB1 : V.regBoundsChkB 1 tiLeaf4Copy1 = true)
    {vk c : Digest} (x : List UInt8) (hok : ok₂ vk c x = true) :
    ASpec (P₂ x) (fun h ↦ h = []) (fun b h ↦ b = true → ExtB (V.iBdep (hdrView P17B x)) h ∧ RGB h)
      ((Params17BS.εIB : ℝ≥0) : ℝ≥0∞) :=
  (specBMchg V.iBdep x (staticB hG hB0 hB1 hok)).mono (fun _ h ↦ h) (fun _ _ h ↦ h) Params17BS.εIB_coe.ge

end MchgASpec

end Lvm6.Subfield32.Snd
