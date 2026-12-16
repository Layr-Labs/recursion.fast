-- Lane 37b (round 3, build H): the generic static route to `NoMerkleFS` / `LeafShapesOK` on lane 32's Lvm.Bip core
-- (PR 370 BipartiteBridge §5, made scheme-generic). To be merged into the BipartiteBridge port (lean/ cap).
import BipartitePotential
import BipLengthTags

set_option autoImplicit false

namespace Lvm6.BipLenBridge

open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm6 LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word

theorem qTagLen_eq : Lvm6.BipLen.qTagLen = Lvm.Bip.qTagLen := rfl
theorem leafQLen_eq : Lvm6.BipLen.leafLenBip = Lvm.Bip.leafQLen := rfl

/-- Exact byte lengths `32 + buf.length` of every Fiat-Shamir `sample` query along an `Op` list (PR 370). -/
abbrev segLensOp := Lvm6.BipLen.segLensOp

theorem step_follow_seg (S' : Scheme) (W : CapI → LeanVM.Protocol.Compile.Word)
    {a b : PS × Bytes} (hstep : S'.Step W a b) :
    ∀ (os₁ : List Op) (ws₁ : List ℕ) (buf₁ : ℕ),
      Follows a.1.p os₁ →
      (∀ k, S'.rw (nReads a.1.h + k) = ws₁.getD k 8) →
      ∃ os₂ ws₂ buf₂,
        Follows b.1.p os₂ ∧
        (∀ k, S'.rw (nReads b.1.h + k) = ws₂.getD k 8) ∧
        buf₂ + b.2.length = buf₁ + a.2.length ∧
        segLensOp S'.capOf ws₂ buf₂ os₂ = segLensOp S'.capOf ws₁ buf₁ os₁ := by
  cases hstep with
  | @read k h hb caps msg hlen =>
    intro os₁ ws₁ buf₁ hF hrw
    obtain ⟨h1, h2⟩ := hF
    cases os₁ with
    | nil => simp at h1
    | cons o os =>
      have ho : o = .rd := by simpa using h1
      subst ho
      have hw0 : S'.rw (nReads h) = ws₁.getD 0 8 := by simpa using hrw 0
      refine ⟨os, ws₁.tail, buf₁ + ws₁.getD 0 8, h2 _, ?_, ?_, rfl⟩
      · intro j
        rw [Lvm.FS.nReads_read, Len.getD_tail, ← hrw (j + 1), Nat.add_assoc, Nat.add_comm 1 j]
      · simp only [List.length_drop]; omega
  | @commit ht w k h hb caps msg hlen =>
    intro os₁ ws₁ buf₁ hF hrw
    obtain ⟨h1, h2⟩ := hF
    cases os₁ with
    | nil => simp at h1
    | cons o os =>
      have ho : o = .cap ht w := by simpa using h1
      subst ho
      have hcb : S'.capBytes ht w = 32 * 2 ^ S'.capOf ht w := rfl
      refine ⟨os, ws₁, buf₁ + 32 * 2 ^ S'.capOf ht w, h2, ?_, ?_, rfl⟩
      · intro j; rw [Lvm.FS.nReads_commit]; exact hrw j
      · simp only [List.length_drop]; omega
  | @«open» i ps k h hb caps msg rows _ =>
    intro os₁ ws₁ buf₁ hF hrw
    obtain ⟨h1, h2⟩ := hF
    cases os₁ with
    | nil => simp at h1
    | cons o os =>
      have ho : o = .opn i := by simpa using h1
      subst ho
      refine ⟨os, ws₁, buf₁, h2 rows, ?_, rfl, rfl⟩
      intro j; rw [Lvm.FS.nReads_query]; exact hrw j

theorem steps_follow_seg (S' : Scheme) (W : CapI → LeanVM.Protocol.Compile.Word)
    {a b : PS × Bytes} (hsteps : S'.Steps W a b) :
    ∀ (os₁ : List Op) (ws₁ : List ℕ) (buf₁ : ℕ),
      Follows a.1.p os₁ →
      (∀ k, S'.rw (nReads a.1.h + k) = ws₁.getD k 8) →
      ∃ os₂ ws₂ buf₂,
        Follows b.1.p os₂ ∧
        (∀ k, S'.rw (nReads b.1.h + k) = ws₂.getD k 8) ∧
        buf₂ + b.2.length = buf₁ + a.2.length ∧
        segLensOp S'.capOf ws₂ buf₂ os₂ = segLensOp S'.capOf ws₁ buf₁ os₁ := by
  induction hsteps with
  | refl =>
    intro os₁ ws₁ buf₁ hF hrw
    exact ⟨os₁, ws₁, buf₁, hF, hrw, rfl, rfl⟩
  | tail _ hstep ih =>
    intro os₁ ws₁ buf₁ hF hrw
    obtain ⟨osm, wsm, bufm, hFm, hrwm, hlm, hsm⟩ := ih os₁ ws₁ buf₁ hF hrw
    obtain ⟨os₂, ws₂, buf₂, hF₂, hrw₂, hl₂, hs₂⟩ := step_follow_seg S' W hstep osm wsm bufm hFm hrwm
    exact ⟨os₂, ws₂, buf₂, hF₂, hrw₂, hl₂.trans hlm, hs₂.trans hsm⟩

theorem isNodeBip_follow_seg (S : Scheme) (modeX : S.Stmt → BipMode)
    (hInit : ∀ x, ValidStmt S x → ∃ os ws,
      Follows (S.P x) os ∧
      (∀ k, (S.atS x).rw k = ws.getD k 8) ∧
      (segLensOp (S.atS x).capOf ws 0 os).all (fun n => decide (qTagLen n = 3)) = true)
    {L : Log} {j : ℕ} {I : S.NI} (hN : IsNodeBip S modeX L j I) :
    ∃ os ws,
      Follows I.st.p os ∧
      (∀ k, (S.atS I.x).rw (nReads I.st.h + k) = ws.getD k 8) ∧
      (segLensOp (S.atS I.x).capOf ws 0 os).all (fun n => decide (qTagLen n = 3)) = true := by
  induction hN with
  | seed x hv _ _ _ _ =>
    obtain ⟨os, ws, hF, hrw, hall⟩ := hInit x hv
    exact ⟨os, ws, hF, fun k => by rw [show (S.seedNI x).st.h = [] from rfl, Lvm.FS.nReads_nil, Nat.zero_add]; exact hrw k, hall⟩
  | @child i j I qi ai a msg k hs hb caps hI hij hi hq hcap hst ih =>
    obtain ⟨os₁, ws₁, hF₁, hrw₁, hall₁⟩ := ih
    obtain ⟨os₂, ws₂, buf₂, hF₂, hrw₂, -, hseg⟩ :=
      steps_follow_seg (S.atS I.x) (wordOfBip S (modeX I.x) L) hst os₁ ws₁ 0 hF₁ hrw₁
    obtain ⟨h1, h2⟩ := hF₂
    cases os₂ with
    | nil => simp at h1
    | cons o os₃ =>
      have ho : o = .smp := by simpa using h1
      subst ho
      rw [← hseg] at hall₁
      simp only [segLensOp, Lvm6.BipLen.segLensOp, List.all_cons, Bool.and_eq_true] at hall₁
      refine ⟨os₃, ws₂, h2 (S.chal a), ?_, hall₁.2⟩
      intro m
      show (S.atS I.x).rw (nReads (hs ++ [.sample (S.chal a)]) + m) = ws₂.getD m 8
      rw [Lvm.FS.nReads_sample]; exact hrw₂ m


/-- **Generic `NoMerkleFS` from static length facts**: if every valid statement's seed query and every FS sample
of its op list (`segLensOp`) are untagged (`qTagLen = 3`), no FS query is a Merkle query, for any `modeX`. -/
theorem noMerkleFS_of_static (S : Scheme) (modeX : S.Stmt → BipMode)
    (hSeed : ∀ x, ValidStmt S x → ∀ a₀, qTagLen (S.seedQ a₀ x).size = 3)
    (hInit : ∀ x, ValidStmt S x → ∃ os ws,
      Follows (S.P x) os ∧
      (∀ k, (S.atS x).rw k = ws.getD k 8) ∧
      (segLensOp (S.atS x).capOf ws 0 os).all (fun n => decide (qTagLen n = 3)) = true) :
    NoMerkleFS S modeX := by
  intro L q hqtag
  constructor
  · rintro ⟨x, ⟨hv, r, a₀, -, rfl, -⟩⟩
    exact hqtag (hSeed x hv a₀)
  · rintro ⟨i, I₀, msg, k, hs, hb, caps, ⟨hI, ⟨qi, ai, -, rfl⟩, -, hst⟩⟩
    obtain ⟨os₁, ws₁, hF₁, hrw₁, hall₁⟩ := isNodeBip_follow_seg S modeX hInit hI
    obtain ⟨os₂, ws₂, buf₂, hF₂, -, hlen, hseg⟩ :=
      steps_follow_seg (S.atS I₀.x) (wordOfBip S (modeX I₀.x) L) hst os₁ ws₁ 0 hF₁ hrw₁
    simp only [List.length_nil, Nat.add_zero, Nat.zero_add] at hlen
    obtain ⟨h1, -⟩ := hF₂
    cases os₂ with
    | nil => simp at h1
    | cons o os₃ =>
      have ho : o = .smp := by simpa using h1
      subst ho
      rw [← hseg] at hall₁
      simp only [segLensOp, Lvm6.BipLen.segLensOp, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall₁
      have hsz : (toQ (ai.toList ++ msg)).size = 32 + msg.length := by
        simp [size_toQ]
      exact hqtag (by unfold qTag; rw [hsz, ← hlen]; exact hall₁.1)

theorem commitsTagOK_of_follows (S : Scheme) (m : BipMode) :
    ∀ (p : VerifierProgram Bool) (os : List Op), Follows p os →
      (∀ ht w, Op.cap ht w ∈ os →
        match m with
        | .full => True
        | .bip224 => qTagLen (leafQLen (8 * min (S.occ ht w) w)) = 1) →
      CommitsTagOK S m p
  | .ret _, _, _, _ => trivial
  | .fail, _, _, _ => trivial
  | .grind _ _, _, h, _ => False.elim h
  | .read k, os, h, hK => fun x => by
    cases os with
    | nil => cases h.1
    | cons o os =>
      exact commitsTagOK_of_follows S m (k x) os (h.2 x) fun ht w hm =>
        hK ht w (List.mem_cons_of_mem _ hm)
  | .sample k, os, h, hK => fun c => by
    cases os with
    | nil => cases h.1
    | cons o os =>
      exact commitsTagOK_of_follows S m (k c) os (h.2 c) fun ht w hm =>
        hK ht w (List.mem_cons_of_mem _ hm)
  | .commit ht w k, os, h, hK => by
    cases os with
    | nil => cases h.1
    | cons o os =>
      have ho : o = Op.cap ht w := Option.some.inj h.1
      subst ho
      exact ⟨hK ht w List.mem_cons_self,
        commitsTagOK_of_follows S m k os h.2 fun a b hm => hK a b (List.mem_cons_of_mem _ hm)⟩
  | .query i ps k, os, h, hK => fun r => by
    cases os with
    | nil => cases h.1
    | cons o os =>
      exact commitsTagOK_of_follows S m (k r) os (h.2 r) fun ht w hm =>
        hK ht w (List.mem_cons_of_mem _ hm)

/-- **Shape-B leaf tags from the static table**: for a scheme whose occupancy on shape B's caps is `V.occL Cert.levs3`,
any program following shape B's op list satisfies `CommitsTagOK … .bip224`. -/
theorem commitsTagOK_B (S : Scheme) (hocc : ∀ ht w, S.occ ht w = V.occL Cert.levs3 ht w)
    (p : VerifierProgram Bool) (hF : Follows p (opsOf (levsB P17B) (sched6B P17B))) :
    CommitsTagOK S .bip224 p :=
  commitsTagOK_of_follows S .bip224 p _ hF fun ht w hm => by
    rw [hocc]
    exact of_decide_eq_true (List.all_eq_true.mp Lvm6.BipLen.leafTags_P17B_ok (.cap ht w) hm)

end Lvm6.BipLenBridge
