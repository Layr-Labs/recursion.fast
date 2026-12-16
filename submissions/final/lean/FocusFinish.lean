import FocusOpen
set_option maxHeartbeats 16000000
set_option maxRecDepth 18000
namespace Lvm.Bip

open LeanVM.Parameters RecursionFast Lvm.FS Lvm.FS.Scheme
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Multiproof.TruncatedMerkle (trimDigest trimDigest_idempotent satisfying mem_satisfying)
open Lvm6.Params17BS
open Lvm6.Whir (Snap SnapOK AnsOK AReach ASpec drawDig)
open scoped NNReal

attribute [local irreducible] Finset.univ

open Lvm6.FocusWire Lvm6.FocusWire.Frozen
open Lvm6 (powOKT powOK6T powOK6T_iff)
open LeanVM.Parameters (e2OfE)
open Classical
variable {S : Scheme} {R : Digest → Wit → Prop} (modeX : S.Stmt → BipMode)
open FocusTail
/-! ### MCHG Acceptance Replay (`trunBip_accept_mchg`), `final_good_mchg`, and `ks_of_kcert_mchg` -/

/-- Read-only move chain (independent of commit freeze index `j`). -/
inductive MchgReadSteps (S : Scheme) (x : S.Stmt) :
    (VerifierProgram Bool × List Ev × Bytes) → (VerifierProgram Bool × List Ev × Bytes) → Prop
  | refl (s) : MchgReadSteps S x s s
  | tail {s k h msg} : MchgReadSteps S x s (.read k, h, msg) →
      (S.atS x).rw (nReads h) ≤ msg.length →
      MchgReadSteps S x s
        (k (S.decE (msg.take ((S.atS x).rw (nReads h)))),
         h ++ [.read (S.decE (msg.take ((S.atS x).rw (nReads h))))],
         msg.drop ((S.atS x).rw (nReads h)))

private theorem mchgReadSteps_append_msg {S : Scheme} {x : S.Stmt} {s₁ s₂}
    (hs : MchgReadSteps S x s₁ s₂) (extra : Bytes) :
    MchgReadSteps S x (s₁.1, s₁.2.1, s₁.2.2 ++ extra) (s₂.1, s₂.2.1, s₂.2.2 ++ extra) := by
  induction hs with
  | refl => exact .refl _
  | @tail k h msg _ hlen ih =>
    have h1 := MchgReadSteps.tail ih (by simp; omega)
    rwa [List.take_append_of_le_length hlen, List.drop_append_of_le_length hlen] at h1

private theorem mchgReadSteps_to_moveSteps {S : Scheme} {x : S.Stmt} {Lc : Log} {j : ℕ}
    {caps : List CapI} {jcs : List ℕ} {s₁ s₂}
    (hs : MchgReadSteps S x s₁ s₂) :
    MchgMoveSteps S Lc j x (s₁.1, s₁.2.1, caps, jcs, s₁.2.2) (s₂.1, s₂.2.1, caps, jcs, s₂.2.2) := by
  induction hs with
  | refl => exact .refl
  | @tail k h msg _ hlen ih => exact ih.tail (MchgMoveStep.read hlen)

private theorem mchgMoveSteps_append_msg {S : Scheme} {Lc : Log} {j : ℕ} {x : S.Stmt} {s₁ s₂}
    (hs : MchgMoveSteps S Lc j x s₁ s₂) (extra : Bytes) :
    MchgMoveSteps S Lc j x (s₁.1, s₁.2.1, s₁.2.2.1, s₁.2.2.2.1, s₁.2.2.2.2 ++ extra)
      (s₂.1, s₂.2.1, s₂.2.2.1, s₂.2.2.2.1, s₂.2.2.2.2 ++ extra) := by
  induction hs with
  | refl => exact .refl
  | tail _ hstep ih =>
    cases hstep with
    | @read k h caps jcs msg hlen =>
      have h1 := MchgMoveStep.read (S := S) (Lc := Lc) (j := j) (x := x) (k := k) (h := h)
        (caps := caps) (jcs := jcs) (msg := msg ++ extra) (by simp; omega)
      rw [List.take_append_of_le_length hlen, List.drop_append_of_le_length hlen] at h1
      exact ih.tail h1
    | @commit ht w k h caps jcs msg hlen =>
      have h1 := MchgMoveStep.commit (S := S) (Lc := Lc) (j := j) (x := x) (ht := ht) (w := w)
        (k := k) (h := h) (caps := caps) (jcs := jcs) (msg := msg ++ extra) (by simp; omega)
      have hcap : S.capI ht w (msg ++ extra) = S.capI ht w msg := by
        unfold Scheme.capI; rw [List.take_append_of_le_length hlen]
      rw [hcap, List.drop_append_of_le_length hlen] at h1
      exact ih.tail h1

private theorem mchgMoveSteps_head_read {S : Scheme} {Lc : Log} {j : ℕ} {x : S.Stmt}
    {p : VerifierProgram Bool} {h : List Ev} {caps : List CapI} {jcs : List ℕ} {msg : Bytes}
    {s₂ : VerifierProgram Bool × List Ev × List CapI × List ℕ × Bytes}
    (hs : MchgMoveSteps S Lc j x (p, h, caps, jcs, msg) s₂)
    (hne : msg ≠ []) (h0 : s₂.2.2.2.2 = [])
    (hshape : (∃ k', p = .read k') ∨ (∃ b, p = .ret b) ∨ p = .fail) :
    ∃ kr, p = .read kr ∧ (S.atS x).rw (nReads h) ≤ msg.length ∧
      MchgMoveSteps S Lc j x
        (kr (S.decE (msg.take ((S.atS x).rw (nReads h)))),
         h ++ [.read (S.decE (msg.take ((S.atS x).rw (nReads h))))],
         caps, jcs, msg.drop ((S.atS x).rw (nReads h))) s₂ := by
  generalize hs1 : (p, h, caps, jcs, msg) = s₁ at hs
  cases hs using Relation.ReflTransGen.head_induction_on with
  | refl => rw [← hs1] at h0; exact absurd h0 hne
  | head hst hrest =>
    rw [← hs1] at hst
    cases hst with
    | @read kr _ _ _ _ hlen => exact ⟨kr, rfl, hlen, hrest⟩
    | commit _ => rcases hshape with ⟨_, hc⟩ | ⟨_, hc⟩ | hc <;> cases hc

/-- Deterministic decoder of `n` sequential `.read` scalars from `msg` starting at read index `nr`. -/
private def decodeReads (S : Scheme) (x : S.Stmt) : ℕ → Bytes → ℕ → List E
  | _, _, 0 => []
  | nr, msg, n + 1 =>
      let w := (S.atS x).rw nr
      S.decE (msg.take w) :: decodeReads S x (nr + 1) (msg.drop w) n

private theorem nReads_append_read (h : List Ev) (e : E) : nReads (h ++ [.read e]) = nReads h + 1 := by
  simp [nReads, List.filter_append]

/-- Any `MchgMoveSteps` from a program that never hits `.commit` along `.read` prefixes consists purely
of `.read` steps, preserving `caps` and `jcs` and reading `decodeReads S x (nReads h) msg es.length`. -/
private theorem mchgMoveSteps_pure_reads {S : Scheme} {Lc : Log} {j : ℕ} {x : S.Stmt}
    {k_end : E → VerifierProgram Bool} {h_end : List Ev} {caps_end : List CapI} {jcs_end : List ℕ} :
    ∀ {p h caps jcs msg},
      MchgMoveSteps S Lc j x (p, h, caps, jcs, msg) (.sample k_end, h_end, caps_end, jcs_end, []) →
      (∀ (es : List E) ht w kc, p.after (es.map Ev.read) ≠ some (.commit ht w kc)) →
      ∃ es : List E,
        p.after (es.map Ev.read) = some (.sample k_end) ∧
        h_end = h ++ es.map Ev.read ∧
        caps_end = caps ∧ jcs_end = jcs ∧
        es = decodeReads S x (nReads h) msg es.length := by
  intro p h caps jcs msg hsteps hnoC
  generalize hs : (p, h, caps, jcs, msg) = s0 at hsteps
  induction hsteps using Relation.ReflTransGen.head_induction_on generalizing p h caps jcs msg with
  | refl =>
    simp only [Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hs
    exact ⟨[], rfl, by simp, rfl, rfl, rfl⟩
  | @head s1 s2 hst hrest ih =>
    subst hs
    cases hst with
    | @read kr _ _ _ _ _ =>
      set w := (S.atS x).rw (nReads h)
      set e0 := S.decE (msg.take w)
      have hnoC' : ∀ (es : List E) ht w' kc, (kr e0).after (es.map Ev.read) ≠ some (.commit ht w' kc) :=
        fun es ht w' kc hEq => hnoC (e0 :: es) ht w' kc (by simpa [VerifierProgram.after] using hEq)
      obtain ⟨es, ha, hh, hc, hj, hd⟩ := ih hnoC' rfl
      refine ⟨e0 :: es, by simpa [VerifierProgram.after] using ha, ?_, hc, hj, ?_⟩
      · rw [hh, List.map_cons, List.append_assoc]; rfl
      · simp only [List.length_cons, decodeReads]
        congr 1
        rwa [nReads_append_read] at hd
    | @commit ht w' kc _ _ _ _ _ =>
      exact absurd rfl (hnoC [] ht w' kc)

/-- Crucial raw-leaf binding congruence (`open-before-lam`): two `MchgMoveSteps` chains on the SAME `msg`
starting from `k_q rows₁` and `k_q rows₂` (after `.query i_q ps_q k_q`) that BOTH reach `.sample` produce
the EXACT SAME continuation `k'`, `caps'`, `jcs'`, and `SameNQ` histories! -/
private theorem mchgMoveSteps_after_query_congr {S : Scheme} {modeX : S.Stmt → BipMode}
    (hProg : MchgProgOK S modeX) {Lc : Log} {j : ℕ} {I : MchgNI S}
    (hvx : ValidStmt S I.x) (hmx : modeX I.x = .mchg)
    (hA : AReach (S.P I.x) [] [] I.h I.σs)
    {i_q : ℕ} {ps_q : List ℕ} {k_q : List (List K) → VerifierProgram Bool}
    (hP : (S.P I.x).after I.h = some (.query i_q ps_q k_q))
    {rows₁ rows₂ : List (List K)} {msg : Bytes} (_hmsg : msg ≠ [])
    {k₁ k₂ : E → VerifierProgram Bool} {h₁ h₂ : List Ev} {caps₁ caps₂ : List CapI} {jcs₁ jcs₂ : List ℕ}
    (hs1 : MchgMoveSteps S Lc j I.x (k_q rows₁, I.h ++ [.query rows₁], I.caps, I.jcs, msg)
      (.sample k₁, h₁, caps₁, jcs₁, []))
    (hs2 : MchgMoveSteps S Lc j I.x (k_q rows₂, I.h ++ [.query rows₂], I.caps, I.jcs, msg)
      (.sample k₂, h₂, caps₂, jcs₂, [])) :
    k₁ = k₂ ∧ caps₁ = caps₂ ∧ jcs₁ = jcs₂ ∧ SameNQ h₁ h₂ := by
  obtain ⟨_, hnoC, hcongr⟩ := hProg.hAfterQuery I.x hvx hmx I.h I.σs i_q ps_q k_q hA hP
  obtain ⟨es₁, ha1, hh1, rfl, rfl, hd1⟩ := mchgMoveSteps_pure_reads hs1 (hnoC rows₁)
  obtain ⟨es₂, ha2, hh2, rfl, rfl, hd2⟩ := mchgMoveSteps_pure_reads hs2 (hnoC rows₂)
  obtain ⟨hlen, hk_imp⟩ := hcongr rows₁ rows₂ es₁ es₂ k₁ k₂ ha1 ha2
  rw [nReads_query] at hd1 hd2
  have hes : es₁ = es₂ := by rw [hd1, hd2, hlen]
  refine ⟨hk_imp hes, rfl, rfl, ?_⟩
  rw [hh1, hh2, hes]
  exact ((SameNQ.refl I.h).append
    (List.Forall₂.cons (show EvSameNQ (.query rows₁) (.query rows₂) from trivial) List.Forall₂.nil)).append
    (SameNQ.refl _)

/-- Post-commit wait state during `trunBip_accept_mchg`. -/
private inductive AfterCom
  | none
  | waitSample
  | waitReadSample

open Classical in
/-- Inductive replay soundness for MCHG statements: an accepting `trunBip` run produces an actual
history `hf_act` paired with a representative `hf_rep` satisfying `SameNQ hf_act hf_rep` and `KM.PostM x true hf_rep`. -/
theorem trunBip_accept_mchg (KM : KCertMchg S modeX R)
    (hNoFS : NoMerkleFS S modeX) (hProg : MchgProgOK S modeX)
    {L : Log} (hfb : ¬ FullBad L) (hsnap : SnapSafe L) {pin : Pins} (size : L.length ≤ logCap) (safe : ¬failed (pathLabel (rootsAt S modeX)) pin L) (hS : sumTMchg modeX KM L < 1)
    (x : S.Stmt) (hvx : ValidStmt S x) (hmx : modeX x = .mchg) :
    ∀ (p : VerifierProgram Bool) (st : Digest) (buf : Bytes) (caps : List CapI) (jcs : List ℕ)
      (body : Bytes) (h_act h_rep : List Ev) (j : ℕ) (I : MchgNI S) (hf_act : List Ev)
      (pq : Option (Σ (i_q : ℕ) (ps_q : List ℕ) (k_q : List (List LeanVM.Parameters.K) → VerifierProgram Bool), List (List LeanVM.Parameters.K)))
      (afterCom : AfterCom),
      IsNodeMchg S modeX L j I → I.x = x → (∃ e, L[j]? = some e ∧ e.2 = st) →
      (afterCom = .none → caps = I.caps ∧ jcs = I.jcs) →
      (afterCom = .waitSample → ∃ k', p = .sample k') →
      (afterCom = .waitReadSample → ∃ k₁, p = .read k₁ ∧ ∀ v, ∃ k₂, k₁ v = .sample k₂) →
      SameNQ h_act h_rep →
      (match afterCom with
        | .none =>
          match pq with
          | none => MchgReadSteps S x (I.p, I.h, buf) (p, h_rep, [])
          | some ⟨i_q, ps_q, k_q, rows_q⟩ =>
              I.p = .query i_q ps_q k_q ∧ AnsOK I.h I.σs i_q ps_q rows_q ∧
              MchgReadSteps S x (k_q rows_q, I.h ++ [.query rows_q], buf) (p, h_rep, [])
        | .waitSample =>
          let jt := sepIdx L st buf
          buf ≠ [] ∧
          match pq with
          | none => MchgMoveSteps S (L.take jt) jt x (I.p, I.h, I.caps, I.jcs, buf) (p, h_rep, caps, jcs, [])
          | some ⟨i_q, ps_q, k_q, rows_q⟩ =>
              I.p = .query i_q ps_q k_q ∧ AnsOK I.h I.σs i_q ps_q rows_q ∧
              MchgMoveSteps S (L.take jt) jt x (k_q rows_q, I.h ++ [.query rows_q], I.caps, I.jcs, buf)
                (p, h_rep, caps, jcs, [])
        | .waitReadSample =>
          let jt := sepIdx L st (buf ++ body.take ((S.atS x).rw (nReads h_act)))
          buf ≠ [] ∧
          match pq with
          | none => MchgMoveSteps S (L.take jt) jt x (I.p, I.h, I.caps, I.jcs, buf) (p, h_rep, caps, jcs, [])
          | some ⟨i_q, ps_q, k_q, rows_q⟩ =>
              I.p = .query i_q ps_q k_q ∧ AnsOK I.h I.σs i_q ps_q rows_q ∧
              MchgMoveSteps S (L.take jt) jt x (k_q rows_q, I.h ++ [.query rows_q], I.caps, I.jcs, buf)
                (p, h_rep, caps, jcs, [])) →
      trunBip (S.atS x) .mchg L p st buf caps body h_act = some (true, hf_act) →
      ∃ hf_rep, SameNQ hf_act hf_rep ∧ KM.PostM x true hf_rep := by
  set AS := KM.specM x hvx hmx
  have hV_lt_one : ∀ {j : ℕ} {I : MchgNI S} (hN : IsNodeMchg S modeX L j I) (hx : I.x = x),
      ¬ ContMchg I → AS.V [] I.h I.σs < 1 := by
    intro j I hN hx hnc
    obtain ⟨e, he, _⟩ := isNodeMchg_size hN
    have hjL : j < L.length := (List.getElem?_eq_some_iff.mp he).1
    have hlt : gtermMchg modeX KM I < 1 := by
      have h1 : termMchg modeX KM L j = gtermMchg modeX KM I := by
        rw [termMchg_of_node modeX KM hfb hN]; unfold contribMchg; rw [ite_eq_right (fun h => hnc h.1)]
      rw [← h1]
      exact lt_of_le_of_lt (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_range.mpr hjL)) hS
    subst hx
    unfold gtermMchg at hlt; rw [dite_eq_left ⟨hvx, hmx⟩] at hlt
    have hne : AS.V [] I.h I.σs ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (AS.le_one _ _ _)
    rw [← ENNReal.coe_toNNReal hne]; exact_mod_cast hlt
  intro p
  induction p with
  | ret b =>
    intro st buf caps jcs body h_act h_rep j I hf_act pq afterCom hN hx hst hcf hct hcrs hsnq hbr hrun
    cases afterCom
    · obtain ⟨rfl, rfl⟩ := hcf rfl
      simp only [trunBip, Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨hb1, rfl⟩ := hrun
      have hbt : b = true := by cases b <;> simp_all
      subst hbt; subst hx
      have hInv := nodeMchg_inv hProg hfb hsnap hN
      cases pq with
      | none =>
        have hsteps : MchgMoveSteps S L j I.x (I.p, I.h, I.caps, I.jcs, buf) (.ret true, h_rep, I.caps, I.jcs, []) :=
          mchgReadSteps_to_moveSteps hbr
        have hnc : ¬ ContMchg I := by
          rintro ⟨k, hk⟩; rw [hk] at hsteps
          by_cases hbuf : buf = []
          · subst hbuf; have heq := mchgMoveSteps_nil hsteps; simp at heq
          · exact mchgMoveSteps_not_sample_of_ne_nil hsteps hbuf rfl
        have hVlt := hV_lt_one hN rfl hnc
        by_cases hbuf : buf = []
        · subst hbuf
          have heq := mchgMoveSteps_nil hsteps
          simp only [Prod.mk.injEq] at heq
          obtain ⟨hIp, rfl, _, _, _⟩ := heq
          have hD : AS.D [] I.h I.σs := by
            by_contra hnotD; exact absurd (AS.retEnd hInv.hA (hIp ▸ hInv.hP) hnotD) (not_le.mpr hVlt)
          exact ⟨I.h, hsnq, AS.post hInv.hA (hIp ▸ hInv.hP) hD⟩
        · have hmove : I.p.IsMove := mchgMoveSteps_isMove_of_ne_nil hsteps hbuf rfl
          have hD0 : AS.D [] I.h I.σs := by
            by_contra hnotD; exact absurd (AS.moveEnd hInv.hA hInv.hP hmove hnotD) (not_le.mpr hVlt)
          have hD1 : AS.D [] h_rep [] := by
            have := mchgMoveSteps_D AS hsteps hInv.hA hInv.hP hD0
            rwa [ite_eq_right hbuf] at this
          have hsteps_j : MchgMoveSteps S (L.take L.length) L.length I.x
              (I.p, I.h, I.caps, I.jcs, buf) (.ret true, h_rep, I.caps, I.jcs, []) :=
            mchgReadSteps_to_moveSteps hbr
          have htakeL : L.take L.length = L := List.take_length
          have hAlL : AlignMchg S (L.take L.length) I.caps I.jcs I.h := by rw [htakeL]; exact hInv.hAl
          have hCL : CapsMchgOK S (L.take L.length) I.caps I.jcs := by rw [htakeL]; exact hInv.hCaps
          obtain ⟨hA1, hP1, _, _, _, _⟩ := mchgMoveSteps_inv hProg le_rfl hvx hmx hsteps_j
            hInv.hA hInv.hP hAlL hCL
            (fun idx hidx => by rw [htakeL]; exact le_trans (hInv.hJcsLe idx hidx) (by
              obtain ⟨e, he, _⟩ := isNodeMchg_size hN; exact Nat.le_of_lt (List.getElem?_eq_some_iff.mp he).1))
          rw [ite_eq_right hbuf] at hA1
          exact ⟨h_rep, hsnq, AS.post hA1 hP1 hD1⟩
      | some qinfo =>
        rcases qinfo with ⟨i_q, ps_q, k_q, rows_q⟩
        obtain ⟨hIp, hans, hbr_q⟩ := hbr
        have hnc : ¬ ContMchg I := by rintro ⟨_, hk⟩; rw [hIp] at hk; cases hk
        have hVlt : AS.V [] (I.h ++ [.query rows_q]) I.σs < 1 :=
          lt_of_le_of_lt (AS.query hInv.hA (hIp ▸ hInv.hP) (by simpa using hans)) (hV_lt_one hN rfl hnc)
        have hAq : AReach (S.P I.x) [] [] (I.h ++ [.query rows_q]) I.σs :=
          hInv.hA.query (hIp ▸ hInv.hP) (by simpa using hans)
        have hPq : (S.P I.x).after (I.h ++ [.query rows_q]) = some (k_q rows_q) := by
          rw [after_snoc (hIp ▸ hInv.hP)]; simp [VerifierProgram.after]
        have hsteps : MchgMoveSteps S (L.take L.length) L.length I.x
            (k_q rows_q, I.h ++ [.query rows_q], I.caps, I.jcs, buf) (.ret true, h_rep, I.caps, I.jcs, []) :=
          mchgReadSteps_to_moveSteps hbr_q
        by_cases hbuf : buf = []
        · subst hbuf
          have heq := mchgMoveSteps_nil hsteps
          simp only [Prod.mk.injEq] at heq
          obtain ⟨hkq, rfl, _, _, _⟩ := heq
          have hD : AS.D [] (I.h ++ [.query rows_q]) I.σs := by
            by_contra hnotD; exact absurd (AS.retEnd (h₀ := []) hAq (hkq ▸ hPq) hnotD) (not_le.mpr hVlt)
          exact ⟨I.h ++ [.query rows_q], hsnq, AS.post (h₀ := []) hAq (hkq ▸ hPq) hD⟩
        · have hmove : (k_q rows_q).IsMove := mchgMoveSteps_isMove_of_ne_nil hsteps hbuf rfl
          have hD0 : AS.D [] (I.h ++ [.query rows_q]) I.σs := by
            by_contra hnotD; exact absurd (AS.moveEnd hAq hPq hmove hnotD) (not_le.mpr hVlt)
          have hD1 : AS.D [] h_rep [] := by
            have := mchgMoveSteps_D AS hsteps hAq hPq hD0
            rwa [ite_eq_right hbuf] at this
          have htakeL : L.take L.length = L := List.take_length
          have hAlq : AlignMchg S (L.take L.length) I.caps I.jcs (I.h ++ [.query rows_q]) := by
            rw [htakeL]; unfold AlignMchg; rw [commits_append, hInv.hAl]; simp [commits]
          have hCL : CapsMchgOK S (L.take L.length) I.caps I.jcs := by rw [htakeL]; exact hInv.hCaps
          obtain ⟨hA1, hP1, _, _, _, _⟩ := mchgMoveSteps_inv hProg le_rfl hvx hmx hsteps hAq hPq
            hAlq hCL
            (fun idx hidx => by rw [htakeL]; exact le_trans (hInv.hJcsLe idx hidx) (by
              obtain ⟨e, he, _⟩ := isNodeMchg_size hN; exact Nat.le_of_lt (List.getElem?_eq_some_iff.mp he).1))
          rw [ite_eq_right hbuf] at hA1
          exact ⟨h_rep, hsnq, AS.post hA1 hP1 hD1⟩
    · obtain ⟨_, h⟩ := hct rfl; cases h
    · obtain ⟨_, h, _⟩ := hcrs rfl; cases h
  | fail => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrun; simp [trunBip] at hrun
  | grind _ _ _ => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrun; simp [trunBip] at hrun
  | read k ih =>
    intro st buf caps jcs body h_act h_rep j I hf_act pq afterCom hN hx hst hcf hct hcrs hsnq hbr hrun
    cases afterCom
    · obtain ⟨rfl, rfl⟩ := hcf rfl
      simp only [trunBip, atS_decE] at hrun
      by_cases hl : body.length < (S.atS x).rw (nReads h_act)
      · rw [ite_eq_left hl] at hrun; simp at hrun
      · rw [ite_eq_right hl] at hrun
        set rw_cur := (S.atS x).rw (nReads h_act)
        set chunk := body.take rw_cur
        have hchunk_len : chunk.length = rw_cur := by simp [chunk]; omega
        have hnr_eq : nReads h_rep = nReads h_act := hsnq.nReads_eq.symm
        have hdrop : chunk.drop ((S.atS x).rw (nReads h_rep)) = [] := by
          rw [hnr_eq, List.drop_eq_nil_of_le (by omega)]
        have htake : chunk.take ((S.atS x).rw (nReads h_rep)) = chunk := by
          rw [hnr_eq, List.take_of_length_le (by omega)]
        refine ih (S.decE chunk) st (buf ++ chunk) I.caps I.jcs (body.drop rw_cur)
          (h_act ++ [.read (S.decE chunk)]) (h_rep ++ [.read (S.decE chunk)]) j I hf_act pq .none
          hN hx hst (fun _ => ⟨rfl, rfl⟩) (fun h => AfterCom.noConfusion h) (fun h => AfterCom.noConfusion h)
          (hsnq.append (SameNQ.refl _)) ?_ hrun
        cases pq with
        | none =>
          have h1 := mchgReadSteps_append_msg hbr chunk
          simp only [List.nil_append] at h1
          have h2 := MchgReadSteps.tail h1 (by rw [hnr_eq]; omega)
          rwa [htake, hdrop] at h2
        | some qinfo =>
          rcases qinfo with ⟨i_q, ps_q, k_q, rows_q⟩
          obtain ⟨hIp, hans, hbr_q⟩ := hbr
          refine ⟨hIp, hans, ?_⟩
          have h1 := mchgReadSteps_append_msg hbr_q chunk
          simp only [List.nil_append] at h1
          have h2 := MchgReadSteps.tail h1 (by rw [hnr_eq]; omega)
          rwa [htake, hdrop] at h2
    · obtain ⟨_, h⟩ := hct rfl; cases h
    · obtain ⟨k₁, hk1, hnext⟩ := hcrs rfl
      cases hk1
      simp only [trunBip, atS_decE] at hrun
      by_cases hl : body.length < (S.atS x).rw (nReads h_act)
      · rw [ite_eq_left hl] at hrun; simp at hrun
      · rw [ite_eq_right hl] at hrun
        set rw_cur := (S.atS x).rw (nReads h_act)
        set chunk := body.take rw_cur
        have hchunk_len : chunk.length = rw_cur := by simp [chunk]; omega
        have hnr_eq : nReads h_rep = nReads h_act := hsnq.nReads_eq.symm
        have hdrop : chunk.drop ((S.atS x).rw (nReads h_rep)) = [] := by
          rw [hnr_eq, List.drop_eq_nil_of_le (by omega)]
        have htake : chunk.take ((S.atS x).rw (nReads h_rep)) = chunk := by
          rw [hnr_eq, List.take_of_length_le (by omega)]
        dsimp only at hbr
        obtain ⟨hbuf_ne, hbr_m⟩ := hbr
        have hbuf'_ne : buf ++ chunk ≠ [] := by simp [hbuf_ne]
        refine ih (S.decE chunk) st (buf ++ chunk) caps jcs (body.drop rw_cur)
          (h_act ++ [.read (S.decE chunk)]) (h_rep ++ [.read (S.decE chunk)]) j I hf_act pq .waitSample
          hN hx hst (fun h => AfterCom.noConfusion h) (fun _ => hnext (S.decE chunk))
          (fun h => AfterCom.noConfusion h) (hsnq.append (SameNQ.refl _)) ?_ hrun
        refine ⟨hbuf'_ne, ?_⟩
        cases pq with
        | none =>
          have h1 := mchgMoveSteps_append_msg hbr_m chunk
          simp only [List.nil_append] at h1
          have hstep := MchgMoveStep.read (S := S) (Lc := L.take (sepIdx L st (buf ++ chunk)))
            (j := sepIdx L st (buf ++ chunk)) (x := x) (k := k) (h := h_rep) (caps := caps) (jcs := jcs)
            (msg := chunk) (by rw [hnr_eq]; omega)
          rw [htake, hdrop] at hstep
          exact h1.tail hstep
        | some qinfo =>
          rcases qinfo with ⟨i_q, ps_q, k_q, rows_q⟩
          obtain ⟨hIp, hans, hbr_q⟩ := hbr_m
          refine ⟨hIp, hans, ?_⟩
          have h1 := mchgMoveSteps_append_msg hbr_q chunk
          simp only [List.nil_append] at h1
          have hstep := MchgMoveStep.read (S := S) (Lc := L.take (sepIdx L st (buf ++ chunk)))
            (j := sepIdx L st (buf ++ chunk)) (x := x) (k := k) (h := h_rep) (caps := caps) (jcs := jcs)
            (msg := chunk) (by rw [hnr_eq]; omega)
          rw [htake, hdrop] at hstep
          exact h1.tail hstep
  | sample k ih =>
    intro st buf caps jcs body h_act h_rep j I hf_act pq afterCom hN hx hst hcf hct hcrs hsnq hbr hrun
    simp only [trunBip, atS_chal] at hrun
    by_cases hcap : 32 + buf.length ≤ queryCap
    · rw [ite_eq_left hcap] at hrun
      cases hf' : L.find? (fun e => decide (e.1 = toQ (st.toList ++ buf))) with
      | none => rw [hf'] at hrun; simp at hrun
      | some e =>
        rw [hf', Option.bind_some] at hrun
        obtain ⟨hpe, j', hj', hLj', -⟩ := List.find?_eq_some_iff_getElem.mp hf'
        have he1 : e.1 = toQ (st.toList ++ buf) := by simpa using hpe
        have hgj' : L[j']? = some (toQ (st.toList ++ buf), e.2) := by
          rw [List.getElem?_eq_some_iff]; exact ⟨hj', by rw [hLj', ← he1]⟩
        have hsep_eq : sepIdx L st buf = j' := sepIdx_eq_of_getElem? (nodup_fst_of_not_fullBad hfb) hgj'
        obtain ⟨e₀, he₀, hst₀⟩ := hst
        have hjj : j < j' := by
          by_contra hle
          refine not_inWins_of_not_fullBad hfb (i := j') (j := j) (by omega) hgj' he₀ ?_
          refine ⟨by rw [size_toQ, List.length_append, Vector.length_toList]; exact hcap, 0,
            by rw [size_toQ, List.length_append, Vector.length_toList]; omega, ?_⟩
          unfold win; rw [qb_toQ, List.drop_zero, dg_toList_append]; exact hst₀
        subst hx
        cases pq with
        | none =>
          have hmove : MchgMoveSteps S (L.take j') j' I.x (I.p, I.h, I.caps, I.jcs, buf) (.sample k, h_rep, caps, jcs, []) := by
            cases afterCom
            · obtain ⟨rfl, rfl⟩ := hcf rfl; exact mchgReadSteps_to_moveSteps hbr
            · dsimp only at hbr; rw [hsep_eq] at hbr; exact hbr.2
            · obtain ⟨_, h, _⟩ := hcrs rfl; cases h
          have hbridge : MchgBridge S (L.take j') j' I buf k h_rep caps jcs := by
            unfold MchgBridge
            by_cases hbuf : buf = []
            · rw [ite_eq_left hbuf]
              subst hbuf
              have heq := mchgMoveSteps_nil hmove
              simp only [Prod.mk.injEq] at heq
              exact ⟨heq.1.symm, heq.2.1, heq.2.2.1, heq.2.2.2.1⟩
            · rw [ite_eq_right hbuf]
              have hnotQ : ∀ i_q ps_q k_q, I.p ≠ .query i_q ps_q k_q := by
                intro i_q ps_q k_q hq_eq
                rw [hq_eq] at hmove
                exact mchgMoveSteps_not_query_of_ne_nil hmove hbuf rfl
              cases hIp : I.p with
              | query i_q ps_q k_q => exact absurd hIp (hnotQ i_q ps_q k_q)
              | _ => rw [hIp] at hmove; exact hmove
          set I' := childMchgNI S (L.take j') j' I buf k h_rep caps jcs e.2
          have hN' : IsNodeMchg S modeX L j' I' :=
            IsNodeMchg.child hN hjj he₀ (by rw [hgj', ← hst₀]) hcap hbridge
          have hIp' : I'.p = k (S.chal e.2) := by unfold I' childMchgNI; split_ifs <;> rfl
          have hIh' : I'.h = h_rep ++ [.sample (S.chal e.2)] := by unfold I' childMchgNI; split_ifs <;> rfl
          have hIcaps' : I'.caps = caps := by unfold I' childMchgNI; split_ifs <;> rfl
          have hIjcs' : I'.jcs = jcs := by unfold I' childMchgNI; split_ifs <;> rfl
          have hIx' : I'.x = I.x := by unfold I' childMchgNI; split_ifs <;> rfl
          refine ih (S.chal e.2) e.2 [] caps jcs body (h_act ++ [.sample (S.chal e.2)])
            I'.h j' I' hf_act none .none hN' hIx' ⟨_, hgj', rfl⟩
            (fun _ => ⟨hIcaps'.symm, hIjcs'.symm⟩) (fun h => AfterCom.noConfusion h)
            (fun h => AfterCom.noConfusion h)
            (hIh' ▸ hsnq.append (SameNQ.refl _)) (by rw [hIp']; exact .refl _) hrun
        | some qinfo =>
          rcases qinfo with ⟨i_q, ps_q, k_q, rows_q⟩
          have hmove : I.p = .query i_q ps_q k_q ∧ AnsOK I.h I.σs i_q ps_q rows_q ∧
              MchgMoveSteps S (L.take j') j' I.x (k_q rows_q, I.h ++ [.query rows_q], I.caps, I.jcs, buf)
                (.sample k, h_rep, caps, jcs, []) := by
            cases afterCom
            · obtain ⟨rfl, rfl⟩ := hcf rfl; exact ⟨hbr.1, hbr.2.1, mchgReadSteps_to_moveSteps hbr.2.2⟩
            · dsimp only at hbr; rw [hsep_eq] at hbr; exact hbr.2
            · obtain ⟨_, h, _⟩ := hcrs rfl; cases h
          obtain ⟨hIp, hans, hsteps_act⟩ := hmove
          have hInv := nodeMchg_inv hProg hfb hsnap hN
          have hbuf_ne : buf ≠ [] := by
            intro hnil; subst hnil
            have heq := mchgMoveSteps_nil hsteps_act
            simp only [Prod.mk.injEq] at heq
            rcases (hProg.hAfterQuery I.x hvx hmx I.h I.σs i_q ps_q k_q hInv.hA (hIp ▸ hInv.hP)).1 rows_q with
              ⟨_, h⟩ | ⟨_, h⟩ | h <;> rw [h] at heq <;> cases heq.1
          have hex : ∃ rows, ValidQMove S (L.take j') j' I i_q ps_q k_q buf rows :=
            ⟨rows_q, hans, k, h_rep, caps, jcs, hsteps_act⟩
          obtain ⟨_, k_can, h_can, caps_can, jcs_can, hsteps_can⟩ := Classical.choose_spec hex
          obtain ⟨rfl, rfl, rfl, hsnq_can⟩ := mchgMoveSteps_after_query_congr hProg hvx hmx hInv.hA
            (hIp ▸ hInv.hP) hbuf_ne hsteps_act hsteps_can
          have hbridge : MchgBridge S (L.take j') j' I buf k h_can caps jcs := by
            unfold MchgBridge; rw [ite_eq_right hbuf_ne, hIp]
            exact ⟨hex, hsteps_can⟩
          set I' := childMchgNI S (L.take j') j' I buf k h_can caps jcs e.2
          have hN' : IsNodeMchg S modeX L j' I' :=
            IsNodeMchg.child hN hjj he₀ (by rw [hgj', ← hst₀]) hcap hbridge
          have hIp' : I'.p = k (S.chal e.2) := by unfold I' childMchgNI; split_ifs <;> rfl
          have hIh' : I'.h = h_can ++ [.sample (S.chal e.2)] := by unfold I' childMchgNI; split_ifs <;> rfl
          have hIcaps' : I'.caps = caps := by unfold I' childMchgNI; split_ifs <;> rfl
          have hIjcs' : I'.jcs = jcs := by unfold I' childMchgNI; split_ifs <;> rfl
          have hIx' : I'.x = I.x := by unfold I' childMchgNI; split_ifs <;> rfl
          refine ih (S.chal e.2) e.2 [] caps jcs body (h_act ++ [.sample (S.chal e.2)])
            I'.h j' I' hf_act none .none hN' hIx' ⟨_, hgj', rfl⟩
            (fun _ => ⟨hIcaps'.symm, hIjcs'.symm⟩) (fun h => AfterCom.noConfusion h)
            (fun h => AfterCom.noConfusion h)
            (hIh' ▸ (hsnq.trans hsnq_can).append (SameNQ.refl _)) (by rw [hIp']; exact .refl _) hrun
    · rw [ite_eq_right hcap] at hrun; simp at hrun
  | commit ht w k ih =>
    intro st buf caps jcs body h_act h_rep j I hf_act pq afterCom hN hx hst hcf hct hcrs hsnq hbr hrun
    cases afterCom
    · obtain ⟨rfl, rfl⟩ := hcf rfl
      simp only [trunBip, atS_capBytes, atS_capI, atS_wordOfMchg] at hrun
      by_cases hl : body.length < S.capBytes ht w
      · simp only [hl, ↓reduceIte] at hrun; simp at hrun
      · simp only [hl, ↓reduceIte] at hrun; subst hx
        have hInv := nodeMchg_inv hProg hfb hsnap hN
        have htakeL : L.take L.length = L := List.take_length
        have hA_P_cur : ∃ σs_cur, AReach (S.P I.x) [] [] h_rep σs_cur ∧
            (S.P I.x).after h_rep = some (.commit ht w k) := by
          cases pq with
          | none =>
            have hsteps := mchgReadSteps_to_moveSteps (Lc := L.take L.length) (j := L.length)
              (caps := I.caps) (jcs := I.jcs) hbr
            have hAlL : AlignMchg S (L.take L.length) I.caps I.jcs I.h := by rw [htakeL]; exact hInv.hAl
            have hCL : CapsMchgOK S (L.take L.length) I.caps I.jcs := by rw [htakeL]; exact hInv.hCaps
            obtain ⟨hA1, hP1, _, _, _, _⟩ := mchgMoveSteps_inv hProg le_rfl hvx hmx hsteps
              hInv.hA hInv.hP hAlL hCL
              (fun idx hidx => by rw [htakeL]; exact le_trans (hInv.hJcsLe idx hidx) (by
                obtain ⟨e, he, _⟩ := isNodeMchg_size hN; exact Nat.le_of_lt (List.getElem?_eq_some_iff.mp he).1))
            exact ⟨_, hA1, hP1⟩
          | some qinfo =>
            rcases qinfo with ⟨i_q, ps_q, k_q, rows_q⟩
            obtain ⟨hIp, hans, hbr_q⟩ := hbr
            have hAq : AReach (S.P I.x) [] [] (I.h ++ [.query rows_q]) I.σs :=
              hInv.hA.query (hIp ▸ hInv.hP) (by simpa using hans)
            have hPq : (S.P I.x).after (I.h ++ [.query rows_q]) = some (k_q rows_q) := by
              rw [after_snoc (hIp ▸ hInv.hP)]; simp [VerifierProgram.after]
            have hAlq : AlignMchg S (L.take L.length) I.caps I.jcs (I.h ++ [.query rows_q]) := by
              rw [htakeL]; unfold AlignMchg; rw [commits_append, hInv.hAl]; simp [commits]
            have hCL : CapsMchgOK S (L.take L.length) I.caps I.jcs := by rw [htakeL]; exact hInv.hCaps
            have hsteps := mchgReadSteps_to_moveSteps (Lc := L.take L.length) (j := L.length)
              (caps := I.caps) (jcs := I.jcs) hbr_q
            obtain ⟨hA1, hP1, _, _, _, _⟩ := mchgMoveSteps_inv hProg le_rfl hvx hmx hsteps hAq hPq
              hAlq hCL
              (fun idx hidx => by rw [htakeL]; exact le_trans (hInv.hJcsLe idx hidx) (by
                obtain ⟨e, he, _⟩ := isNodeMchg_size hN; exact Nat.le_of_lt (List.getElem?_eq_some_iff.mp he).1))
            exact ⟨_, hA1, hP1⟩
        obtain ⟨σs_cur, hA_cur, hP_cur⟩ := hA_P_cur
        obtain ⟨_, _, _, _, hnext⟩ := hProg.hCommitShape I.x hvx hmx h_rep σs_cur ht w k hA_cur hP_cur
        set capRaw := body.take (S.capBytes ht w)
        set ci := S.capI ht w body
        set buf' := buf ++ capRaw
        set body' := body.drop (S.capBytes ht w)
        have hbuf'_ne : buf' ≠ [] := by
          have hpos : 0 < S.capBytes ht w := by unfold Scheme.capBytes; have := Nat.two_pow_pos (S.capOf ht w); omega
          intro hnil; have := congrArg List.length hnil
          simp only [buf', capRaw, List.length_append, List.length_take, List.length_nil] at this; omega
        have hcapRaw_len : capRaw.length = S.capBytes ht w := by simp [capRaw]; omega
        have hci_eq : S.capI ht w capRaw = ci := by
          unfold ci capRaw Scheme.capI; rw [List.take_take, min_self]
        have hcap_drop : capRaw.drop (S.capBytes ht w) = [] := List.drop_eq_nil_of_le (by omega)
        rcases hnext with ⟨k', hk'⟩ | ⟨k₁, hk₁, hnext₁⟩
        · have hcsb : commitSepBuf (S.atS I.x) k buf' body' (nReads h_act) = buf' := by
            rw [hk']; rfl
          rw [hcsb] at hrun
          set jt := sepIdx L st buf'
          refine ih st buf' (I.caps ++ [ci]) (I.jcs ++ [jt]) body'
            (h_act ++ [.commit ht w (wordOfMchg S (L.take jt) I.caps.length ci)])
            (h_rep ++ [.commit ht w (wordOfMchg S (L.take jt) I.caps.length ci)])
            j I hf_act pq .waitSample hN rfl hst (fun h => AfterCom.noConfusion h)
            (fun _ => ⟨k', hk'⟩) (fun h => AfterCom.noConfusion h)
            (hsnq.append (SameNQ.refl _)) ?_ hrun
          refine ⟨hbuf'_ne, ?_⟩
          cases pq with
          | none =>
            have h1 := mchgReadSteps_to_moveSteps (Lc := L.take jt) (j := jt) (caps := I.caps) (jcs := I.jcs)
              (mchgReadSteps_append_msg hbr capRaw)
            simp only [List.nil_append] at h1
            have hstep := MchgMoveStep.commit (S := S) (Lc := L.take jt) (j := jt) (x := I.x)
              (ht := ht) (w := w) (k := k) (h := h_rep) (caps := I.caps) (jcs := I.jcs) (msg := capRaw) (by omega)
            rw [hci_eq, hcap_drop] at hstep
            exact h1.tail hstep
          | some qinfo =>
            rcases qinfo with ⟨i_q, ps_q, k_q, rows_q⟩
            obtain ⟨hIp, hans, hbr_q⟩ := hbr
            refine ⟨hIp, hans, ?_⟩
            have h1 := mchgReadSteps_to_moveSteps (Lc := L.take jt) (j := jt) (caps := I.caps) (jcs := I.jcs)
              (mchgReadSteps_append_msg hbr_q capRaw)
            simp only [List.nil_append] at h1
            have hstep := MchgMoveStep.commit (S := S) (Lc := L.take jt) (j := jt) (x := I.x)
              (ht := ht) (w := w) (k := k) (h := h_rep) (caps := I.caps) (jcs := I.jcs) (msg := capRaw) (by omega)
            rw [hci_eq, hcap_drop] at hstep
            exact h1.tail hstep
        · have hcsb : commitSepBuf (S.atS I.x) k buf' body' (nReads h_act) =
              buf' ++ body'.take ((S.atS I.x).rw (nReads h_act)) := by
            rw [hk₁]; rfl
          rw [hcsb] at hrun
          set jt := sepIdx L st (buf' ++ body'.take ((S.atS I.x).rw (nReads h_act)))
          have hnr_com : nReads (h_act ++ [.commit ht w (wordOfMchg S (L.take jt) I.caps.length ci)]) =
              nReads h_act := nReads_commit h_act ht w _
          refine ih st buf' (I.caps ++ [ci]) (I.jcs ++ [jt]) body'
            (h_act ++ [.commit ht w (wordOfMchg S (L.take jt) I.caps.length ci)])
            (h_rep ++ [.commit ht w (wordOfMchg S (L.take jt) I.caps.length ci)])
            j I hf_act pq .waitReadSample hN rfl hst (fun h => AfterCom.noConfusion h)
            (fun h => AfterCom.noConfusion h) (fun _ => ⟨k₁, hk₁, hnext₁⟩)
            (hsnq.append (SameNQ.refl _)) ?_ hrun
          dsimp only; rw [hnr_com]
          refine ⟨hbuf'_ne, ?_⟩
          cases pq with
          | none =>
            have h1 := mchgReadSteps_to_moveSteps (Lc := L.take jt) (j := jt) (caps := I.caps) (jcs := I.jcs)
              (mchgReadSteps_append_msg hbr capRaw)
            simp only [List.nil_append] at h1
            have hstep := MchgMoveStep.commit (S := S) (Lc := L.take jt) (j := jt) (x := I.x)
              (ht := ht) (w := w) (k := k) (h := h_rep) (caps := I.caps) (jcs := I.jcs) (msg := capRaw) (by omega)
            rw [hci_eq, hcap_drop] at hstep
            exact h1.tail hstep
          | some qinfo =>
            rcases qinfo with ⟨i_q, ps_q, k_q, rows_q⟩
            obtain ⟨hIp, hans, hbr_q⟩ := hbr
            refine ⟨hIp, hans, ?_⟩
            have h1 := mchgReadSteps_to_moveSteps (Lc := L.take jt) (j := jt) (caps := I.caps) (jcs := I.jcs)
              (mchgReadSteps_append_msg hbr_q capRaw)
            simp only [List.nil_append] at h1
            have hstep := MchgMoveStep.commit (S := S) (Lc := L.take jt) (j := jt) (x := I.x)
              (ht := ht) (w := w) (k := k) (h := h_rep) (caps := I.caps) (jcs := I.jcs) (msg := capRaw) (by omega)
            rw [hci_eq, hcap_drop] at hstep
            exact h1.tail hstep
    · obtain ⟨_, h⟩ := hct rfl; cases h
    · obtain ⟨_, h, _⟩ := hcrs rfl; cases h
  | query i ps k ih =>
    intro st buf caps jcs body h_act h_rep j I hf_act pq afterCom hN hx hst hcf hct hcrs hsnq hbr hrun
    cases afterCom
    · obtain ⟨rfl, rfl⟩ := hcf rfl
      simp only [trunBip, atS_openAllBip] at hrun
      cases hci : I.caps[i]? with
      | none => rw [hci] at hrun; simp at hrun
      | some ci =>
        rw [hci] at hrun; simp only at hrun
        cases ho : (openAllBip S .mchg i ci ps body).runLog L with
        | none => rw [ho] at hrun; simp at hrun
        | some r =>
          rw [ho, Option.bind_some] at hrun
          rcases r with _ | ⟨rows, rest⟩
          · simp at hrun
          · simp only at hrun; subst hx
            have hInv := nodeMchg_inv hProg hfb hsnap hN
            have htakeL : L.take L.length = L := List.take_length
            have hpq_none : pq = none := by
              cases pq with
              | none => rfl
              | some qinfo =>
                exfalso
                rcases qinfo with ⟨i_q, ps_q, k_q, rows_q⟩
                obtain ⟨hIp, hans, hbr_q⟩ := hbr
                have hsteps := mchgReadSteps_to_moveSteps (Lc := L.take L.length) (j := L.length)
                  (caps := I.caps) (jcs := I.jcs) hbr_q
                by_cases hbuf : buf = []
                · subst hbuf
                  have heq := mchgMoveSteps_nil hsteps
                  simp only [Prod.mk.injEq] at heq
                  rcases (hProg.hAfterQuery I.x hvx hmx I.h I.σs i_q ps_q k_q hInv.hA (hIp ▸ hInv.hP)).1 rows_q with
                    ⟨_, h⟩ | ⟨_, h⟩ | h <;> rw [h] at heq <;> cases heq.1
                · have hAq : AReach (S.P I.x) [] [] (I.h ++ [.query rows_q]) I.σs :=
                    hInv.hA.query (hIp ▸ hInv.hP) (by simpa using hans)
                  have hPq : (S.P I.x).after (I.h ++ [.query rows_q]) = some (k_q rows_q) := by
                    rw [after_snoc (hIp ▸ hInv.hP)]; simp [VerifierProgram.after]
                  have hAlq : AlignMchg S (L.take L.length) I.caps I.jcs (I.h ++ [.query rows_q]) := by
                    rw [htakeL]; unfold AlignMchg; rw [commits_append, hInv.hAl]; simp [commits]
                  have hCL : CapsMchgOK S (L.take L.length) I.caps I.jcs := by rw [htakeL]; exact hInv.hCaps
                  obtain ⟨hA1, hP1, _, _, _, hEnd1⟩ := mchgMoveSteps_inv hProg le_rfl hvx hmx hsteps hAq hPq
                    hAlq hCL
                    (fun idx hidx => by rw [htakeL]; exact le_trans (hInv.hJcsLe idx hidx) (by
                      obtain ⟨e, he, _⟩ := isNodeMchg_size hN; exact Nat.le_of_lt (List.getElem?_eq_some_iff.mp he).1))
                  obtain ⟨_, _, htr0⟩ := hEnd1 hbuf
                  obtain ⟨_, _, _, hcs, _, _⟩ := hProg.hQueryShape I.x hvx hmx h_rep _ i ps k hA1 hP1
                  rw [htr0] at hcs; simp at hcs
            subst hpq_none
            have hbuf_nil : buf = [] := by
              by_contra hbuf
              have hsteps := mchgReadSteps_to_moveSteps (Lc := L.take L.length) (j := L.length)
                (caps := I.caps) (jcs := I.jcs) hbr
              have hAlL : AlignMchg S (L.take L.length) I.caps I.jcs I.h := by rw [htakeL]; exact hInv.hAl
              have hCL : CapsMchgOK S (L.take L.length) I.caps I.jcs := by rw [htakeL]; exact hInv.hCaps
              obtain ⟨hA1, hP1, _, _, _, hEnd1⟩ := mchgMoveSteps_inv hProg le_rfl hvx hmx hsteps
                hInv.hA hInv.hP hAlL hCL
                (fun idx hidx => by rw [htakeL]; exact le_trans (hInv.hJcsLe idx hidx) (by
                  obtain ⟨e, he, _⟩ := isNodeMchg_size hN; exact Nat.le_of_lt (List.getElem?_eq_some_iff.mp he).1))
              obtain ⟨_, _, htr0⟩ := hEnd1 hbuf
              obtain ⟨_, _, _, hcs, _, _⟩ := hProg.hQueryShape I.x hvx hmx h_rep _ i ps k hA1 hP1
              rw [htr0] at hcs; simp at hcs
            subst hbuf_nil
            have heq := mchgMoveSteps_nil (mchgReadSteps_to_moveSteps (Lc := L.take L.length) (j := L.length)
              (caps := I.caps) (jcs := I.jcs) hbr)
            simp only [Prod.mk.injEq] at heq
            obtain ⟨hIp, rfl, _, _, _⟩ := heq
            have hans : AnsOK I.h I.σs i ps rows :=
              openAllMchg_ansOK hNoFS hProg hfb size safe hN hInv hIp.symm hci ho
            exact ih rows st [] I.caps I.jcs rest (h_act ++ [.query rows]) (I.h ++ [.query rows]) j I hf_act
              (some ⟨i, ps, k, rows⟩) .none hN rfl hst (fun _ => ⟨rfl, rfl⟩)
              (fun h => AfterCom.noConfusion h) (fun h => AfterCom.noConfusion h)
              (hsnq.append (SameNQ.refl _)) ⟨hIp.symm, hans, .refl _⟩ hrun
    · obtain ⟨_, h⟩ := hct rfl; cases h
    · obtain ⟨_, h, _⟩ := hcrs rfl; cases h

/-- End-to-end extraction on a single accepting `VBip` proof over a good log (`¬ BadOff L ∧ μMchg < 1`).
Returns either the P17 acceptance witness (`modeX x = .tag228`) or the MCHG `SameNQ` + `PostM` witness (`modeX x = .mchg`). -/
theorem final_good_mchg (K : KCertMchg S modeX R)
    (hNoFS : NoMerkleFS S modeX) (hProg : MchgProgOK S modeX)
    (hTag0 : ∀ x, ValidStmt S x → modeX x = .tag228 → CommitsTagOK0 S (S.P x))
    (L : Log) (c : Digest) (π : Proof) (hfb : ¬ FullBad L) {pin : Pins} (size : L.length ≤ logCap) (safe : ¬failed (pathLabel (rootsAt S modeX)) pin L) (small : forestW modeX K L < 1)
    (hacc : (VBip S modeX c π).runLog L = some true) :
    ∃ (x : S.Stmt) (h_act : List Ev),
      S.preOk c x = true ∧ ValidStmt S x ∧
      (∀ {W : Type} (ext : Digest → S.Stmt → List Ev → W), ExBip S modeX ext c π L = some (ext c x h_act)) ∧
      ((modeX x = .tag228 ∧ (S.P x).Reachable h_act ∧ (S.P x).after h_act = some (.ret true) ∧
          ¬ K.K0.B x h_act ∧ (∀ h', h' <+: h_act → Boundary h' → ¬ K.K0.B x h') ∧
          ∀ h', h' <+: h_act → Boundary h' → ¬ (K.K0.cert x).D h') ∨
       (modeX x = .mchg ∧ ∃ h_rep, SameNQ h_act h_rep ∧ K.PostM x true h_rep)) := by
  obtain ⟨hp17,hS1,hS2⟩ := forest_small modeX K hfb small
  have hsnap : SnapSafe L := by
    intro P D e
    subst L
    exact snapshot_prefix size (lt_of_not_ge (fun h => safe (.inr (.inr (.inr (.inr h))))))
  rw [runLog_VBip] at hacc
  cases hh : S.hdr π with
  | none => rw [hh] at hacc; simp at hacc
  | some p =>
    rcases p with ⟨x, body⟩
    rw [hh] at hacc; dsimp only at hacc
    by_cases hok : S.preOk c x = true
    · rw [ite_eq_left hok] at hacc
      cases hf0 : L.find? (fun e => decide (e.1 = toQ S.q0)) with
      | none => rw [hf0] at hacc; simp at hacc
      | some e₀ =>
        rw [hf0, Option.bind_some] at hacc
        cases hf1 : L.find? (fun e => decide (e.1 = S.seedQ e₀.2 x)) with
        | none => rw [hf1] at hacc; simp at hacc
        | some e₁ =>
          rw [hf1, Option.bind_some] at hacc
          cases htr : trunBip (S.atS x) (modeX x) L (S.P x) e₁.2 [] [] body [] with
          | none => rw [htr] at hacc; simp at hacc
          | some res =>
            rcases res with ⟨b, hf_act⟩
            rw [htr, Option.map_some, Option.some.injEq] at hacc
            subst hacc
            obtain ⟨hpe0, r, hr, hLr, -⟩ := List.find?_eq_some_iff_getElem.mp hf0
            obtain ⟨hpe1, j, hj, hLj, -⟩ := List.find?_eq_some_iff_getElem.mp hf1
            have he0_1 : e₀.1 = toQ S.q0 := by simpa using hpe0
            have he1_1 : e₁.1 = S.seedQ e₀.2 x := by simpa using hpe1
            have hgr : L[r]? = some (toQ S.q0, e₀.2) := by
              rw [List.getElem?_eq_some_iff]; exact ⟨hr, by rw [hLr, ← he0_1]⟩
            have hgj : L[j]? = some (S.seedQ e₀.2 x, e₁.2) := by
              rw [List.getElem?_eq_some_iff]; exact ⟨hj, by rw [hLj, ← he1_1]⟩
            have hcap_seed : 32 + (S.enc x).length ≤ queryCap := by
              unfold Scheme.preOk at hok; simp at hok; exact hok.2
            have hrj : r < j := by
              by_contra hle
              refine not_inWins_of_not_fullBad hfb (i := j) (j := r) (by omega) hgj hgr ?_
              refine ⟨by rw [Scheme.seedQ_size]; exact hcap_seed, 0,
                by rw [Scheme.seedQ_size]; omega, ?_⟩
              unfold win Scheme.seedQ; rw [qb_toQ, List.drop_zero, dg_toList_append]
            have hvx : ValidStmt S x := ⟨π, body, hh⟩
            have hEx : ∀ {W : Type} (ext : Digest → S.Stmt → List Ev → W),
                ExBip S modeX ext c π L = some (ext c x hf_act) := fun ext => by
              unfold ExBip; rw [hh]; dsimp only; rw [ite_eq_left hok, hf0, Option.bind_some, hf1,
                Option.bind_some, htr, Option.bind_some]; simp
            cases hmx : modeX x with
            | tag228 =>
              rw [hmx] at htr
              have hN : IsNodeP17 S modeX L j (S.seedNI x) :=
                IsNodeP17.seed x hvx hmx hrj hgr hgj hcap_seed
              obtain ⟨h1, h2, h3, h4, h5⟩ := trunBip_accept_p17 modeX K.K0 hfb hp17 hS1 x hmx
                (S.P x) e₁.2 [] [] body [] [] j (S.seedNI x) hf_act hN rfl ⟨_, hgj, rfl⟩
                Relation.ReflTransGen.refl (fun _ hp _ hD => by
                  rw [List.prefix_nil.mp hp] at hD; exact hD)
                (K.K0.B_nil x) (fun _ hp _ => by rw [List.prefix_nil.mp hp]; exact K.K0.B_nil x)
                rfl (fun _ hc => by simp at hc) (hTag0 x hvx hmx) htr
              exact ⟨x, hf_act, hok, hvx, hEx, Or.inl ⟨hmx, h1, h2, h3, h4, h5⟩⟩
            | mchg =>
              rw [hmx] at htr
              have hN : IsNodeMchg S modeX L j (seedMchgNI S x) :=
                IsNodeMchg.seed x hvx hmx hrj hgr hgj hcap_seed
              obtain ⟨hf_rep, hsnq, hpost⟩ := trunBip_accept_mchg modeX K hNoFS hProg hfb hsnap size safe hS2
                x hvx hmx (S.P x) e₁.2 [] [] [] body [] [] j (seedMchgNI S x) hf_act none .none
                hN rfl ⟨_, hgj, rfl⟩ (fun _ => ⟨rfl, rfl⟩) (fun h => AfterCom.noConfusion h)
                (fun h => AfterCom.noConfusion h)
                (SameNQ.refl []) (.refl _) htr
              exact ⟨x, hf_act, hok, hvx, hEx, Or.inr ⟨hmx, hf_rep, hsnq, hpost⟩⟩
    · rw [ite_eq_right hok] at hacc; simp at hacc
#print axioms final_good_mchg
end Lvm.Bip
