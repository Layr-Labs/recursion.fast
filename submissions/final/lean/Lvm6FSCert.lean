import Lvm6VHdr
import PackedBundle0181Part1
import LvmFrontMech
import PackedBundle0156Part1
import LvmCompileCert
import PackedBundle0202
import Lvm6PhBTyCheck
import PackedBundle0116Part1
import PackedBundle0171Part1
import Lvm6Ring
import PackedBundle0172Part1
import Lvm6LeafBlock
import LvmMPXNtt
import PackedBundle0149
import LvmXOut
section
section BroadPackedBundle0185Part1
section ScopeLvm6VTwThr
set_option autoImplicit false
namespace Lvm6.V
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
def e2SampleT (T : ℕ) : VerifierProgram E2 :=
  VerifierProgram.readScalar >>= fun _ ↦ VerifierProgram.sampleChallenge >>= fun c ↦
    VerifierProgram.require (powOKT T c) >>= fun _ ↦ pure (e2OfE c)
def fE2SampleT (T : ℕ) : VF FE2 :=
  VF.bind fRead fun _ => VF.bind fSample fun a => VF.guard (powOK6T T a) (VF.pure (fe2OfAns a))
theorem tw_e2SampleT (T : ℕ) : TwinF FE2.toE2 (e2SampleT T) (fE2SampleT T) :=
  tw_skipRead (tw_sample fun a =>
    tw_guard _ _ (powOK6T_iff T a).symm (tw_pure (e2OfE_chal a).symm))
def fGrpT (T k : ℕ) : VF (List FE2) :=
  VF.bind (fE2SampleT T) fun c => VF.bind (fDraws k) fun cs => VF.pure (c :: cs)
def fRoundT (T : ℕ) : VF RndF :=
  VF.bind fReadF fun u₀ => VF.bind fReadF fun w => VF.bind fReadF fun c₀ => VF.bind fReadF fun c₁ =>
    VF.bind (fGrpT T 1) fun v => VF.pure ⟨u₀, w, c₀, c₁, v.getD 0 0, v.getD 1 0⟩
def fRoundsT (T : ℕ) : ℕ → VF (List RndF)
  | 0 => VF.pure []
  | n + 1 => VF.bind (fRoundT T) fun r => VF.bind (fRoundsT T n) fun rs => VF.pure (r :: rs)
def powHeadT (T : ℕ) : List Digest → Bool
  | a :: _ => powOK6T T a
  | [] => decide (powOKT T 0)
end Lvm6.V
end ScopeLvm6VTwThr
end BroadPackedBundle0185Part1
section BroadLvm6FSCert
set_option autoImplicit false
namespace Lvm6
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.T
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open scoped NNReal ENNReal
section NoGrind
variable {α : Type}
end NoGrind
noncomputable abbrev εI6 : ℝ≥0 := 25 * (2 : ℝ≥0)⁻¹ ^ 133
noncomputable abbrev εL6 : ℝ≥0 := 0
structure Ext6 (S : Scheme) (R : Digest → Wit → Prop) (Ext : S.Stmt → List Ev → Prop) where
  BL : S.Stmt → List Ev → Prop
  BL_nil : ∀ x, ¬ BL x []
  BL_read : ∀ {x h k} (y : E), (S.P x).Reachable h → (S.P x).after h = some (.read k) →
    ¬ BL x h → ¬ BL x (h ++ [Ev.read y])
  BL_commit : ∀ {x h ht w k} (word : LeanVM.Protocol.Compile.Word), (S.P x).Reachable h →
    (S.P x).after h = some (.commit ht w k) → WellShaped w word → ¬ BL x h →
    ¬ BL x (h ++ [Ev.commit ht w word])
  BL_group : ∀ {x h p}, (S.P x).Reachable h → Boundary h → (S.P x).after h = some p →
    ((∃ k, p = .sample k) ∨ (∃ i ps k, p = .query i ps k)) → ¬ BL x h →
    esc (fun h' => ¬ BL x h') h p ≤ (εL6 : ℝ≥0∞)
  ext : Digest → S.Stmt → List Ev → Wit
  extract : ∀ {c x h}, S.ok c x = true → (S.P x).Reachable h →
    (S.P x).after h = some (.ret true) → Ext x h → ¬ BL x h →
    (∀ h', h' <+: h → Boundary h' → ¬ BL x h') → R c (ext c x h)
variable {R : Digest → Wit → Prop} {Ext : List UInt8 → List Ev → Prop} {L : ℝ≥0∞}
section
variable {prog : Shape → Digest → List UInt8 → VerifierProgram Bool} {sh : Shape} {vk : Digest}
  {SI : ∀ x, Spec ((schemeOf prog sh vk).P x) (fun h ↦ h = []) (fun b h ↦ b = true → Ext x h)
    (εI6 : ℝ≥0∞) L 0}
  {hL : L ≤ εI6} {hng : ∀ x, (prog sh vk x).NoGrind} {X : Ext6 (schemeOf prog sh vk) R Ext}
end
end Lvm6
end BroadLvm6FSCert
end
section
section ScopeLvm6AsmSpec
set_option autoImplicit false
namespace Lvm6
open LeanVM.Parameters LeanVM.Protocol.Compile Lvm.FS RecursionFast Lvm.T
open LeanVM.Protocol.EndToEnd.Front (Doomed)
open scoped ENNReal NNReal
def Stmt.spongeSpec6 (spongeProg : Shape → Hdr → VerifierProgram TreeOut)
    (SGood : Hdr → Stack → Prop) : Prop :=
  ∀ sh x, DoomSpec (spongeProg sh x) (SGood x) (fun o q ↦ o.Holds sh.M q)
def Stmt.commitMA (commitProg : Shape → VerifierProgram StackClaim6) : Prop :=
  ∀ sh, RetAll (fun c0 : StackClaim6 ↦ c0.Multiaffine sh.M) (commitProg sh)
def Stmt.treeMA (treeProg : Shape → Hdr → VerifierProgram TreeOut) : Prop :=
  ∀ sh x, RetAll (fun o : TreeOut ↦ ∀ c ∈ o.claims, c.Multiaffine sh.M) (treeProg sh x)
def Stmt.spongeMA (spongeProg : Shape → Hdr → VerifierProgram TreeOut) : Prop :=
  ∀ sh x, RetAll (fun o : TreeOut ↦ ∀ c ∈ o.claims, c.Multiaffine sh.M) (spongeProg sh x)
def Stmt.typedMA (typedProg : Shape → Hdr → VerifierProgram (List StackClaim6)) : Prop :=
  ∀ sh x, RetAll (fun ty : List StackClaim6 ↦ ∀ c ∈ ty, c.Multiaffine sh.M) (typedProg sh x)
structure PhaseSpecs (Φ : Phases) (I : Shape → OpeningIface) (SGood TGood : Hdr → Stack → Prop) :
    Prop where
  commit : Stmt.commitSpec6 I Φ.commit
  tree : Stmt.treeSpec Φ.tree
  sponge : Stmt.spongeSpec6 Φ.sponge SGood
  typed : Stmt.typedSpecE Φ.typed TGood
  ring : Stmt.ringSpec6 Φ.ring
  opening : Stmt.openSpec6 I Φ.whir
  listL : ∀ sh, (I sh).L₀ ≤ sh.L₀
  ncTree : ∀ sh x, Stmt.noCommit (Φ.tree sh x)
  ncSponge : ∀ sh x, Stmt.noCommit (Φ.sponge sh x)
  ncTyped : ∀ sh x, Stmt.noCommit (Φ.typed sh x)
  ncRing : ∀ sh sl st, Stmt.noCommit (Φ.ring sh sl st)
  maCommit : Stmt.commitMA Φ.commit
  maTree : Stmt.treeMA Φ.tree
  maSponge : Stmt.spongeMA Φ.sponge
  maTyped : Stmt.typedMA Φ.typed
section Chain
variable {Φ : Phases} {I : Shape → OpeningIface} {SGood TGood : Hdr → Stack → Prop}
  (H : PhaseSpecs Φ I SGood TGood) (sh : Shape)
end Chain
def Stmt.openGoodC (GWc : Shape → StackClaim6 → List Ev → Prop)
    (whirProg : Shape → StackClaim6 → VerifierProgram Bool) : Prop :=
  ∀ sh cl, Nonempty (Spec (whirProg sh cl) (fun h ↦ (commits h).length = 1)
    (fun b h ↦ b = true → GWc sh cl h) εI 0 0)
section ChainG
variable {Φ : Phases} {I : Shape → OpeningIface} {SGood TGood : Hdr → Stack → Prop}
  (H : PhaseSpecs Φ I SGood TGood) {GWc : Shape → StackClaim6 → List Ev → Prop}
  (HG : Stmt.openGoodC GWc Φ.whir) (sh : Shape)
end ChainG
end Lvm6
end ScopeLvm6AsmSpec
section ScopeLvm6QCStmt
set_option autoImplicit false
namespace Lvm6.QC
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK
open Lvm6 (Item Level)
inductive OEv where
  | b (l : LEv)
  | c (ht wd : ℕ)
  | o (rows : List (List (Option ℕ)))
  deriving DecidableEq, Repr
def lw (M : Mem) : Option ℕ → K
  | none => 0
  | some a => lk M a
def rowsOf (M : Mem) (rows : List (List (Option ℕ))) : List (List K) := rows.map (·.map (lw M))
def OEvM (M : Mem) : OEv → Ev → Prop
  | .b l, e => EvM M l e
  | .c ht wd, .commit ht' wd' _ => ht' = ht ∧ wd' = wd
  | .o rows, .query rs => rs = rowsOf M rows
  | _, _ => False
def OEvMatch (M : Mem) (lay : List OEv) (evs : List Ev) : Prop := List.Forall₂ (OEvM M) lay evs
def PowLayO (M : Mem) (lay : List OEv) : Prop :=
  ∀ a g, OEv.b (LEv.d a g) ∈ lay → kToNat (lk M (a + 2)) < 2 ^ (64 - g)
def HarO {α β : Type} (gate : Cell) (g : BM α) (prog : VerifierProgram β) (lay : List OEv)
    (Rep : Mem → α → β → Prop) : Prop :=
  ∀ (c : Ctx) (M : Mem), gate.val M = 1 → HsA c M g fun o ↦
    PowLayO M lay → ∀ evs, OEvMatch M lay evs → ∃ out, prog.after evs = some (.ret out) ∧ Rep M o out
def bl (l : List LEv) : List OEv := l.map OEv.b
def layRound (g a : ℕ) : List OEv := bl (layItems [.E 4, .G g, .D 1] a)
def layRounds (g : ℕ) : ℕ → ℕ → List OEv
  | 0, _ => []
  | ℓ + 1, a => layRound g a ++ layRounds g ℓ (a + 27)
def layRing6 (g a : ℕ) : List OEv := [.b (.d a 0)] ++ bl (layItems [.G g, .D 32] (a + 9))
structure RndC where
  u₀ : C2
  w : C2
  c₀ : C2
  c₁ : C2
  α : C2
  β : C2
def RndRep (M : Mem) (o : RndC) (r : Whir.Rnd E2) : Prop :=
  ev2 M o.u₀ = r.u₀ ∧ ev2 M o.w = r.w ∧ ev2 M o.c₀ = r.c₀ ∧ ev2 M o.c₁ = r.c₁ ∧
    ev2 M o.α = r.α ∧ ev2 M o.β = r.β
def RndsRep (M : Mem) (o : List RndC) (rs : List (Whir.Rnd E2)) : Prop :=
  List.Forall₂ (RndRep M) o rs
def posOf (M : Mem) (ps : List Cell) : List ℕ := ps.map fun x ↦ kToNat (kv M x)
structure RingPhC where
  ft : List C2
  gt : List C2
  fs : List C2
  gs : List C2
  lam : C2
  val : C2
def RingPhRep (sl : List SliceClaim) (st : List StackClaim6) (M : Mem) (o : RingPhC)
    (out : StackClaim6) : Prop :=
  out = claimOf6 sl st (((o.ft.map (ev2 M), o.gt.map (ev2 M)), (o.fs.map (ev2 M), o.gs.map (ev2 M))),
    ev2 M o.lam) ∧ ev2 M o.val = out.2
def PosOK {n t kq : ℕ} (pos : (Fin (kq + 1) → E2) → Fin t → Fin n)
    (G : (Fin (kq + 1) → C2) → Cell → BM (List Cell)) : Prop :=
  ∀ (c : Ctx) (M : Mem) (ds : Fin (kq + 1) → C2) (gate : Cell), gate.val M = 1 →
    HsA c M (G ds gate) fun ps ↦ posOf M ps = List.ofFn fun k ↦ (pos (fun j ↦ ev2 M (ds j)) k : ℕ)
def ValsAt {n t : ℕ} (c : Ctx) (M : Mem)
    (vals : List E2 → (Fin t → Fin n) → List (List K) → Fin t → E2)
    (G : List C2 → List Cell → List (List (Option ℕ)) → Cell → BM (List C2)) : Prop :=
  ∀ (hi : List C2) (ps : List Cell) (rows : List (List (Option ℕ))) (gate : Cell), gate.val M = 1 →
    HsA c M (G hi ps rows gate) fun cs ↦ ∀ p : Fin t → Fin n,
      posOf M ps = List.ofFn (fun k ↦ (p k : ℕ)) →
        cs.map (ev2 M) = List.ofFn (vals (hi.map (ev2 M)) p (rowsOf M rows))
def PosE2Stmt (G : ℕ → ℕ → (kq : ℕ) → ℕ → (Fin (kq + 1) → C2) → Cell → BM (List Cell)) : Prop :=
  ∀ (h c kq t : ℕ) (hc : 0 < c) (ht : t ≤ (kq + 1) * c), c * h ≤ 128 → h ≤ 64 →
    PosOK (Whir.posE2 h c (kq + 1) t hc ht) (G h c kq t)
def ValsEStmt (G : Bool → ℕ → ℕ → ℕ → List RndC → List C2 → List Cell → List (List (Option ℕ)) →
    Cell → BM (List C2)) : Prop :=
  ∀ (z : Bool) (h ℓ κ : ℕ) (hh : h ≤ 64) (t : ℕ) (c : Ctx) (M : Mem) (rc : List RndC)
    (rs : List (Whir.Rnd E2)), RndsRep M rc rs →
      ValsAt (t := t) c M (Whir.valsE z h ℓ κ hh rs) (G z h ℓ κ rc)
def RingPhaseHarStmt (G : ℕ → List C2 → List C2 → List C2 → ℕ → Cell → BM RingPhC) : Prop :=
  ∀ (sh : Shape) (sl : List SliceClaim) (st : List StackClaim6), ringOK sh sl →
    st.length + 2 ≤ sh.J₀ → ∀ (svT svS vs : List C2) (a : ℕ) (gate : Cell),
      HarO gate (G sh.gRing svT svS vs a gate) (ringPhase6 sh sl st) (layRing6 sh.gRing a)
        fun M o out ↦ sl.map (fun c ↦ List.ofFn c.s) = [svT.map (ev2 M), svS.map (ev2 M)] →
          st.map (·.2) = vs.map (ev2 M) → RingPhRep sl st M o out
def RingWeightStmt (G : List C2 → List C2 → List C2 → List C2 → Cell → BM C2) : Prop :=
  ∀ (c : Ctx) (M : Mem) (r r' f g : List C2) (gate : Cell), gate.val M = 1 →
    HsA c M (G r r' f g gate) fun o ↦
      ev2 M o = Ring.ringWeight (r.map (ev2 M)) (r'.map (ev2 M))
        (Ring.ringCoefficients (f.map (ev2 M)) (g.map (ev2 M)))
end Lvm6.QC
end ScopeLvm6QCStmt
section ScopeLvm6VTwR
set_option autoImplicit false
namespace Lvm6.V
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ring
structure FClaim where
  f : List FE2 → FE2
  v : FE2
def FClaim.dec (c : FClaim) : StackClaim6 := (fun x => FE2.toE2 (c.f (x.map FE2.ofE2)), FE2.toE2 c.v)
theorem map_toE2_ofE2 (x : List E2) : (x.map FE2.ofE2).map FE2.toE2 = x := by
  rw [List.map_map]; exact List.map_id'' (fun y => FE2.toE2_ofE2 y) x
def eqPtF (a b : List FE2) : FE2 := (List.zipWith (fun r t => r * t + (1 + r) * (1 + t)) a b).prod
theorem toE2_eqPtF (a b : List FE2) : FE2.toE2 (eqPtF a b) = eqPt (a.map FE2.toE2) (b.map FE2.toE2) := by
  unfold eqPtF eqPt
  rw [← coe_tE, map_list_prod, List.map_zipWith, List.zipWith_map]
  simp only [map_add, map_mul, map_one]
def pcF (c : List FE2 × FE2) : FClaim := ⟨fun x => eqPtF c.1 x, c.2⟩
theorem pcF_dec (c : List FE2 × FE2) : (pcF c).dec = pcDec c := by
  simp only [FClaim.dec, pcF, pcDec, toE2_eqPtF, map_toE2_ofE2]
def batchF (lam : FE2) (cs : List FClaim) : FClaim :=
  ⟨fun x => dotF (powersF lam cs.length) (cs.map fun c => c.f x), dotF (powersF lam cs.length) (cs.map (·.v))⟩
theorem batchF_dec (lam : FE2) (cs : List FClaim) : (batchF lam cs).dec = batch (FE2.toE2 lam) (cs.map FClaim.dec) := by
  simp only [FClaim.dec, batchF, batch, List.length_map, ← coe_tE, map_dotF, map_powersF, List.map_map,
    Function.comp_def]
def placeRingF (rt rs : FClaim) (st : List FClaim) : List FClaim :=
  st.take 1 ++ rt :: (st.drop 1).take 12 ++ rs :: st.drop 13
theorem placeRingF_dec (rt rs : FClaim) (st : List FClaim) :
    (placeRingF rt rs st).map FClaim.dec = placeRing rt.dec rs.dec (st.map FClaim.dec) := by
  simp only [placeRingF, placeRing, List.map_append, List.map_cons, List.map_take, List.map_drop]
structure SliceF where
  pt : List FE2
  s : List FE2
def SliceF.dec (c : SliceF) : SliceClaim := ⟨c.pt.map FE2.toE2, fun z => (c.s.map FE2.toE2).getD z 0⟩
theorem map_foldl_mul {F F' : Type} [Field F] [Field F'] (φ : F →+* F') (l : List F) (acc : F) :
    φ (l.foldl (· * ·) acc) = (l.map φ).foldl (· * ·) (φ acc) := by
  induction l generalizing acc with
  | nil => rfl
  | cons a l ih => simp only [List.foldl_cons, List.map_cons]; rw [ih, map_mul]
theorem map_eqEvalF {F F' : Type} [Field F] [Field F'] (φ : F →+* F') (a b : List F) :
    φ (eqEvalF a b) = eqEvalF (a.map φ) (b.map φ) := by
  unfold eqEvalF
  rw [map_foldl_mul, map_one, List.map_zipWith, List.zipWith_map]
  simp only [map_add, map_one]
def ringOfF (c : SliceF) (f g : List FE2) : FClaim :=
  ⟨fun x => eqEvalF [] (x.drop c.pt.length) * ringWeight c.pt (x.take c.pt.length) (ringCoefficients f g),
    ringTarget (FE2.ofK FK.x) (List.ofFn fun z : Fin 64 => c.s.getD z 0) f g⟩
theorem ringOfF_dec (c : SliceF) (f g : List FE2) :
    (ringOfF c f g).dec = ringOf c.dec (f.map FE2.toE2) (g.map FE2.toE2) := by
  simp only [FClaim.dec, ringOfF, ringOf, ringClaim, SliceF.dec, List.length_map]
  congr 1
  · funext x
    rw [toE2_mul', toE2_ringWeight, ← toE2_ringCoefficients]
    simp only [eqEvalF, List.zipWith_nil_left, List.foldl_nil, toE2_one', List.map_take, map_toE2_ofE2]
  · rw [toE2_ringTarget, List.map_ofFn]
    congr 1
    refine congrArg List.ofFn (funext fun z => ?_)
    simp only [Function.comp_apply, toE2_getD]
@[inline] def ansAt (as : List Digest) (i : ℕ) : FE2 :=
  match as[i]? with
  | some a => fe2OfAns a
  | none => 0
theorem decAns (as : List Digest) (i : ℕ) : FE2.toE2 (ansAt as i) = e2OfE ((as.map chalOf).getD i 0) := by
  unfold ansAt
  cases hi : as[i]? with
  | none =>
    have : (as.map chalOf)[i]? = none := by simp [hi]
    rw [List.getD_eq_getElem?_getD, this, Option.getD_none]
    show FE2.toE2 0 = e2OfE 0
    rw [toE2_zero']
    simp [e2OfE]
    rfl
  | some a =>
    have : (as.map chalOf)[i]? = some (chalOf a) := by simp [hi]
    rw [List.getD_eq_getElem?_getD, this, Option.getD_some, e2OfE_chal]
def ringOut6F (as : List Digest) : ((List FE2 × List FE2) × (List FE2 × List FE2)) × FE2 :=
  ((((as.take 8).map fe2OfAns, ((as.drop 8).take 8).map fe2OfAns),
    (((as.drop 16).take 8).map fe2OfAns, ((as.drop 24).take 8).map fe2OfAns)), ansAt as 32)
def claimOf6F (sl : List SliceF) (st : List FClaim)
    (o : ((List FE2 × List FE2) × (List FE2 × List FE2)) × FE2) : FClaim :=
  batchF o.2 (placeRingF (ringOfF (sl.getD 0 ⟨[], []⟩) o.1.1.1 o.1.1.2)
    (ringOfF (sl.getD 1 ⟨[], []⟩) o.1.2.1 o.1.2.2) st)
theorem sliceDec_default : SliceF.dec ⟨[], []⟩ = (⟨[], 0⟩ : SliceClaim) := by
  simp only [SliceF.dec, List.map_nil, List.getD_nil]
  rfl
theorem sl_getD (sl : List SliceF) (i : ℕ) : (sl.map SliceF.dec).getD i ⟨[], 0⟩ = (sl.getD i ⟨[], []⟩).dec := by
  rw [← sliceDec_default, List.getD_map]
theorem map_fe2OfAns (as : List Digest) : (as.map fe2OfAns).map FE2.toE2 = (as.map chalOf).map e2OfE := by
  simp only [List.map_map, Function.comp_def, e2OfE_chal]
theorem claimOf6F_dec (sl : List SliceF) (st : List FClaim) (as : List Digest) :
    (claimOf6F sl st (ringOut6F as)).dec = claimOf6 (sl.map SliceF.dec) (st.map FClaim.dec) (ringOut6 (as.map chalOf)) := by
  simp only [claimOf6F, claimOf6, batchF_dec, placeRingF_dec, ringOfF_dec, sl_getD, ringOut6F, ringOut6, decAns,
    map_fe2OfAns, List.map_take, List.map_drop]
def powHead (g : ℕ) : List Digest → Bool
  | a :: _ => pw g (answerBits a)
  | [] => decide (LeanVM.Protocol.Verifier.powOK g 0)
theorem powHead_iff (g : ℕ) (as : List Digest) :
    LeanVM.Protocol.Verifier.powOK g ((as.map chalOf).headD 0) ↔ powHead g as = true := by
  cases as with
  | nil => simp [powHead]
  | cons a as => exact powOK_iff g a
end Lvm6.V
end ScopeLvm6VTwR
section ScopeLvm6QKFollow
set_option autoImplicit false
namespace Lvm6.QK
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr (Shape)
open Lvm.E2V Lvm6.K Lvm6.KPack
open Lvm6 (Item rep rnd Op Follows opsOf opsOf_append)
variable {α β : Type}
def FollowsQ (Q : α → Prop) : VerifierProgram α → List Op → Prop
  | .ret a, os => os = [] ∧ Q a
  | .fail, _ => True
  | .grind _ _, _ => False
  | .read k, os => os.head? = some .rd ∧ ∀ x, FollowsQ Q (k x) os.tail
  | .sample k, os => os.head? = some .smp ∧ ∀ c, FollowsQ Q (k c) os.tail
  | .commit ht w k, os => os.head? = some (.cap ht w) ∧ FollowsQ Q k os.tail
  | .query i _ k, os => os.head? = some (.opn i) ∧ ∀ r, FollowsQ Q (k r) os.tail
theorem FollowsQ.follows {Q : α → Prop} :
    ∀ {p : VerifierProgram α} {os : List Op}, FollowsQ Q p os → Follows p os
  | .ret _, _, h => h.1
  | .fail, _, _ => trivial
  | .grind _ _, _, h => h.elim
  | .read _, _, h => ⟨h.1, fun x ↦ (h.2 x).follows⟩
  | .sample _, _, h => ⟨h.1, fun c ↦ (h.2 c).follows⟩
  | .commit _ _ _, _, h => ⟨h.1, h.2.follows⟩
  | .query _ _ _, _, h => ⟨h.1, fun r ↦ (h.2 r).follows⟩
theorem FollowsQ.bind {P : α → Prop} {Q : β → Prop} {p : VerifierProgram α} {f : α → VerifierProgram β}
    {o₁ o₂ : List Op} (hp : FollowsQ P p o₁) (hf : ∀ a, P a → FollowsQ Q (f a) o₂) :
    FollowsQ Q (p >>= f) (o₁ ++ o₂) := by
  induction p generalizing o₁ with
  | ret a =>
    obtain ⟨h, ha⟩ := hp
    subst h
    exact hf a ha
  | fail => trivial
  | grind _ _ _ => exact hp.elim
  | read k ih =>
    obtain ⟨h1, h2⟩ := hp
    cases o₁ with
    | nil => simp at h1
    | cons o os => exact ⟨by simpa using h1, fun x ↦ ih x (h2 x)⟩
  | sample k ih =>
    obtain ⟨h1, h2⟩ := hp
    cases o₁ with
    | nil => simp at h1
    | cons o os => exact ⟨by simpa using h1, fun c ↦ ih c (h2 c)⟩
  | commit ht w k ih =>
    obtain ⟨h1, h2⟩ := hp
    cases o₁ with
    | nil => simp at h1
    | cons o os => exact ⟨by simpa using h1, ih h2⟩
  | query i ps k ih =>
    obtain ⟨h1, h2⟩ := hp
    cases o₁ with
    | nil => simp at h1
    | cons o os => exact ⟨by simpa using h1, fun r ↦ ih r (h2 r)⟩
theorem FollowsQ.congr {Q : α → Prop} {p : VerifierProgram α} {os os' : List Op} (h : os = os')
    (hp : FollowsQ Q p os) : FollowsQ Q p os' := h ▸ hp
theorem FollowsQ.bind_ret {P : α → Prop} {Q : β → Prop} {p : VerifierProgram α} {g : α → β} {o : List Op}
    (hp : FollowsQ P p o) (hg : ∀ a, P a → Q (g a)) : FollowsQ Q (p >>= fun a ↦ pure (g a)) o :=
  (FollowsQ.bind (f := fun a ↦ pure (g a)) (o₂ := []) hp fun a ha ↦
    (⟨rfl, hg a ha⟩ : FollowsQ Q (pure (g a)) [])).congr (List.append_nil o)
theorem FollowsQ.bind_nil {P : α → Prop} {Q : β → Prop} {p : VerifierProgram α} {f : α → VerifierProgram β}
    {o : List Op} (hp : FollowsQ P p o) (hf : ∀ a, P a → FollowsQ Q (f a) []) : FollowsQ Q (p >>= f) o :=
  (FollowsQ.bind hp hf).congr (List.append_nil o)
theorem fq_require (c : Prop) [Decidable c] : FollowsQ (fun _ ↦ True) (VerifierProgram.require c) [] := by
  unfold VerifierProgram.require
  split
  · exact ⟨rfl, trivial⟩
  · trivial
theorem fq_req_ret {Q : β → Prop} (c : Prop) [Decidable c] {a : β} (h : Q a) :
    FollowsQ Q (VerifierProgram.require c >>= fun _ ↦ pure a) [] :=
  FollowsQ.bind (o₁ := []) (o₂ := []) (fq_require c) fun _ _ ↦ (⟨rfl, h⟩ : FollowsQ Q (pure a) [])
theorem fq_readScalar : FollowsQ (fun _ ↦ True) VerifierProgram.readScalar [.rd] := ⟨rfl, fun _ ↦ ⟨rfl, trivial⟩⟩
theorem fq_sample : FollowsQ (fun _ ↦ True) VerifierProgram.sampleChallenge [.smp] :=
  ⟨rfl, fun _ ↦ ⟨rfl, trivial⟩⟩
variable (L : List V.Lev)
theorem ops_E (n : ℕ) : opsOf L [.E n] = List.replicate n .rd := by
  simp only [opsOf, V.Prims.walk, V.Prims.item, Lvm6.po_rep_rd]
  simp [Lvm6.PO]
theorem ops_D (n : ℕ) : opsOf L [.D n] = List.replicate n .smp := by
  simp only [opsOf, V.Prims.walk, V.Prims.item, Lvm6.po_rep_draw]
  simp [Lvm6.PO]
theorem ops_G (g : ℕ) : opsOf L [.G g] = [.rd, .smp] := rfl
theorem fq_e2Read : FollowsQ (fun _ ↦ True) e2Read [.rd] := by
  unfold e2Read
  exact fq_readScalar.bind_ret fun _ _ ↦ trivial
theorem fq_e2Reads : ∀ n, FollowsQ (fun l : List E2 ↦ l.length = n) (e2Reads n) (opsOf L [.E n])
  | 0 => ⟨rfl, rfl⟩
  | n + 1 => by
    rw [ops_E, List.replicate_succ]
    exact FollowsQ.bind (o₁ := [.rd]) fq_e2Read fun _ _ ↦
      ((fq_e2Reads n).congr (ops_E L n)).bind_ret fun _ h ↦ by simp [h]
theorem fq_e2Sample (g : ℕ) (g' : ℕ) : FollowsQ (fun _ ↦ True) (e2Sample g) (opsOf L [.G g']) := by
  unfold e2Sample
  exact FollowsQ.bind (o₁ := [.rd]) (o₂ := [.smp]) fq_readScalar fun _ _ ↦
    FollowsQ.bind (o₁ := [.smp]) (o₂ := []) fq_sample fun _ _ ↦ fq_req_ret _ trivial
theorem fq_e2Samples (g g' : ℕ) : ∀ n,
    FollowsQ (fun l : List E2 ↦ l.length = n) (e2Samples g n) (opsOf L (rep n [.G g']))
  | 0 => ⟨rfl, rfl⟩
  | n + 1 => by
    rw [show rep (n + 1) [V.Item.G g'] = [.G g'] ++ rep n [.G g'] from rfl, opsOf_append]
    exact FollowsQ.bind (fq_e2Sample L g g') fun _ _ ↦ (fq_e2Samples g g' n).bind_ret fun _ h ↦ by simp [h]
theorem fq_dDraw : FollowsQ (fun _ ↦ True) dDraw [.smp] := by
  unfold dDraw
  exact fq_sample.bind_ret fun _ _ ↦ trivial
theorem fq_dDraws : ∀ n, FollowsQ (fun l : List E2 ↦ l.length = n) (dDraws n) (opsOf L [.D n])
  | 0 => ⟨rfl, rfl⟩
  | n + 1 => by
    rw [ops_D, List.replicate_succ]
    exact FollowsQ.bind (o₁ := [.smp]) fq_dDraw fun _ _ ↦
      ((fq_dDraws n).congr (ops_D L n)).bind_ret fun _ h ↦ by simp [h]
theorem fq_gPoint (g g' n : ℕ) :
    FollowsQ (fun l : List E2 ↦ l.length = n + 1) (gPoint g n) (opsOf L [.G g', .D n]) := by
  rw [show [V.Item.G g', .D n] = [.G g'] ++ [.D n] from rfl, opsOf_append]
  exact FollowsQ.bind (fq_e2Sample L g g') fun _ _ ↦ (fq_dDraws L n).bind_ret fun _ h ↦ by simp [h]
theorem fq_roundNone (count : ℕ) (hc : 2 ≤ count) (claim : E2) :
    FollowsQ (fun _ ↦ True) (roundPolyE2 count claim none) (opsOf L [.E (count - 1)]) := by
  rw [ops_E, show count - 1 = (count - 2) + 1 by omega, List.replicate_succ]
  exact FollowsQ.bind (o₁ := [.rd]) fq_e2Read fun _ _ ↦
    ((fq_e2Reads L (count - 2)).congr (ops_E L _)).bind_ret fun _ _ ↦ trivial
theorem fq_sumcheck (g g' count : ℕ) (hc : 2 ≤ count) : ∀ (R : ℕ) (claim : E2),
    FollowsQ (fun res : List E2 × E2 ↦ res.1.length = R) (sumcheckE2 g claim count (List.replicate R none))
      (opsOf L (rep R (rnd (count - 1) g')))
  | 0, _ => ⟨rfl, rfl⟩
  | R + 1, claim => by
    rw [show rep (R + 1) (rnd (count - 1) g') = [.E (count - 1)] ++ ([.G g'] ++ rep R (rnd (count - 1) g'))
      from rfl, opsOf_append, opsOf_append]
    exact FollowsQ.bind (fq_roundNone L count hc claim) fun _ _ ↦ FollowsQ.bind (fq_e2Sample L g g') fun _ _ ↦
      (fq_sumcheck g g' count hc R _).bind_ret fun _ h ↦ by simp [h]
theorem fq_pack (g g' : ℕ) : ∀ (rs : List E2) (value : E2),
    FollowsQ (fun res : E2 × List E2 ↦ res.2.length = rs.length) (packRoundsN g rs value)
      (opsOf L (rep rs.length (rnd 2 g')))
  | [], _ => ⟨rfl, rfl⟩
  | r :: rs, value => by
    rw [List.length_cons, show rep (rs.length + 1) (rnd 2 g') = [.E 2] ++ ([.G g'] ++ rep rs.length (rnd 2 g'))
      from rfl, opsOf_append, opsOf_append]
    refine FollowsQ.bind (?_ : FollowsQ (fun _ ↦ True) (roundPolyE2 3 value (some r)) _) fun _ _ ↦
      FollowsQ.bind (fq_e2Sample L g g') fun _ _ ↦ (fq_pack g g' rs _).bind_ret fun _ h ↦ by simp [h]
    exact (fq_e2Reads L 2).bind_ret fun _ _ ↦ trivial
theorem ops_K (n : ℕ) : opsOf L [.K n] = List.replicate n .rd := by
  simp only [opsOf, V.Prims.walk, V.Prims.item, Lvm6.po_rep_rd]
  simp [Lvm6.PO]
open VerifierProgram in
theorem nc_of_follows {p : VerifierProgram α} {os : List Op} (h : Follows p os)
    (hc : ∀ ht w, Op.cap ht w ∉ os) : Stmt.noCommit p := fun _ _ hr ↦ NoCommit.reach_commits (h.noCommit hc) hr
def simpleB : Item → Bool
  | .E _ => true
  | .K _ => true
  | .G _ => true
  | .D _ => true
  | _ => false
def AllS (its : List Item) : Prop := ∀ it ∈ its, simpleB it = true
theorem ops_nocap : ∀ its : List Item, AllS its → ∀ ht w, Op.cap ht w ∉ opsOf L its
  | [], _, _, _ => by simp [opsOf, V.Prims.walk, Lvm6.PO]
  | it :: its, hs, ht, w => by
    rw [show it :: its = [it] ++ its from rfl, opsOf_append, List.mem_append, not_or]
    refine ⟨?_, ops_nocap its (fun x hx ↦ hs x (List.mem_cons_of_mem _ hx)) ht w⟩
    have h0 := hs it List.mem_cons_self
    cases it with
    | E n => rw [ops_E]; simp [List.mem_replicate]
    | K n => rw [ops_K]; simp [List.mem_replicate]
    | G g => rw [ops_G]; simp
    | D n => rw [ops_D]; simp [List.mem_replicate]
    | _ => simp [simpleB] at h0
theorem allS_append {a b : List Item} (ha : AllS a) (hb : AllS b) : AllS (a ++ b) := by
  intro it hit
  rcases List.mem_append.mp hit with h | h
  exacts [ha it h, hb it h]
theorem allS_rep {x : List Item} (hx : AllS x) (m : ℕ) : AllS (rep m x) := by
  intro it hit
  simp only [rep, List.mem_flatten, List.mem_replicate] at hit
  obtain ⟨l, ⟨-, rfl⟩, hl⟩ := hit
  exact hx it hl
theorem allS_rnd (n g : ℕ) : AllS (rnd n g) := by simp [AllS, rnd, simpleB]
end Lvm6.QK
end ScopeLvm6QKFollow
section ScopeLvm6QLinkP17
set_option autoImplicit false
namespace Lvm6
open Q
end Lvm6
namespace Lvm6.Q
open Lvm.QLink
def opensP17 : List Open6Q := opens6 (lvOf Lvm6.P17) (itsOf Lvm6.P17)
end Lvm6.Q
end ScopeLvm6QLinkP17
section ScopeLvm6QDTy
set_option autoImplicit false
namespace Lvm6.QD
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm.Typed
open Lvm6 (Item rep rnd)
open Lvm6.QK
open Lvm6.Ty (zeroProgE accProgE lineE hEvalE yOwnE PhiQE phiVarsE selBitsE gTau gZero gKappa gT)
open Lvm6.KPack (packRoundsN sumcheckE2_eq_packRoundsN)
variable {c : Ctx} {M : Mem}
theorem fe2_eq_of_add {x y : FE2} (h : x + y = 0) : x = y := by
  have := congrArg (· + y) h
  simpa [add_assoc, fe2_add_self] using this
theorem ev2_eq_of_add {x y : C2} (h : x.val M + y.val M = 0) : ev2 M x = ev2 M y := by
  simp only [ev2, fe2_eq_of_add h]
theorem ev2_of_zero {z : C2} (h : z.val M = 0) : ev2 M z = 0 := by simp [ev2, h]
theorem map_ev2 (l : List C2) : l.map (ev2 M) = (l.map (C2.val M)).map FE2.toE2 := by
  rw [List.map_map]; rfl
theorem toE2_sum : ∀ l : List FE2, FE2.toE2 l.sum = (l.map FE2.toE2).sum
  | [] => by simp
  | x :: l => by simp [toE2_sum l]
def assertEq2s (gate : Cell) : List C2 → List C2 → BM Unit
  | x :: xs, y :: ys => g2Add x y >>= fun d ↦ g2Assert d gate >>= fun _ ↦ assertEq2s gate xs ys
  | _, _ => pure ()
theorem hsA_assertEq2s {gate : Cell} (hg : gate.val M = 1) : ∀ (xs ys : List C2), xs.length = ys.length →
    HsA c M (assertEq2s gate xs ys) (fun _ ↦ xs.map (C2.val M) = ys.map (C2.val M))
  | [], [], _ => hsA_pure rfl
  | x :: xs, y :: ys, h => hsA_bind (hsA_of_hs (hs_g2Add x y)) fun d hd ↦
      hsA_bind (hsA_g2Assert d gate hg) fun _ h0 ↦
        hsA_mono (hsA_assertEq2s hg xs ys (by simpa using h)) fun _ hr ↦ by
          rw [List.map_cons, List.map_cons, hr, fe2_eq_of_add (hd.symm.trans h0)]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
def tauC (a : ℕ) : List C2 := (List.range xVars).map fun i ↦ ld2 (a + 1 + 10 * i)
def zAbc (a : ℕ) : ℕ := a + 10 * xVars + 14 * xVars
def zero6 (a : ℕ) (gate : Cell) : BM ZeroOutC :=
  g2Zero (ld2 a) >>= fun z ↦ eqRounds6 (a + 10 * xVars) z (tauC a) >>= fun rf ↦
    g2Mul (ld2 (zAbc a)) (ld2 (zAbc a + 2)) (ld2 (zAbc a + 4)) >>= fun ab ↦ g2Add rf.1 ab >>= fun d ↦
      g2Assert d gate >>= fun _ ↦ pure ⟨rf.2, [ld2 (zAbc a), ld2 (zAbc a + 2), ld2 (zAbc a + 4)]⟩
def kapC (a : ℕ) : List C2 := [ld2 (a + 1), ld2 (a + 11)]
def hC (a : ℕ) : List C2 := (List.range (phiVarsE + 1)).map fun j ↦ ld2 (a + 20 + 2 * j)
def tC (a : ℕ) : C2 := ld2 (a + 20 + 2 * (phiVarsE + 1) + 1)
def horner6 (z t : C2) : List C2 → BM C2
  | [] => pure z
  | x :: xs => horner6 z t xs >>= fun acc ↦ g2Mul t acc x
def yOwn6 (z o : C2) (κ vs : List C2) : BM C2 := g2EqTab z [o] κ >>= fun tab ↦ g2Dot z (tab.zip vs)
def line6 (z t : C2) (x b : List C2) : BM (List C2) :=
  mapB (fun i ↦ g2Add (x.getD i z) (b.getD i z) >>= fun d ↦ g2Mul t d (x.getD i z)) (List.range x.length)
def qacc6 (_Q : Program) (_lay : Lay) (ain : List C2) (yIn : C2) (rxy vs own : List C2) (ownY : C2)
    (a : ℕ) (gate : Cell) : BM Unit :=
  g2Zero (ld2 a) >>= fun z ↦ g2Const 1 (ld2 a) >>= fun o ↦
    assertEq2s gate [(hC a).getD 0 z] [yIn] >>= fun _ ↦
      g2Sum z (hC a) >>= fun s ↦ yOwn6 z o (kapC a) vs >>= fun y ↦ assertEq2s gate [s] [y] >>= fun _ ↦
        line6 z (tC a) ain (kapC a ++ rxy) >>= fun pts ↦ assertEq2s gate pts own >>= fun _ ↦
          horner6 z (tC a) (hC a) >>= fun hv ↦ assertEq2s gate [hv] [ownY]
theorem hs_horner6 {z t : C2} (hz : z.val M = 0) : ∀ xs : List C2,
    Hs c M (horner6 z t xs) (fun r ↦ ev2 M r = hEvalE (xs.map (ev2 M)) (ev2 M t))
  | [] => hs_pure (by simp [hEvalE, ev2_of_zero hz])
  | x :: xs => hs_bind (hs_horner6 hz xs) fun acc hacc ↦ hs_mono (hs_g2Mul t acc x) fun r hr ↦ by
      rw [ev2_mul hr, hacc, List.map_cons]
      simp only [hEvalE, List.foldr_cons]
      ring
theorem hEvalE_zero (x : E2) (xs : List E2) : hEvalE (x :: xs) 0 = x := by
  simp [hEvalE]
theorem hEvalE_one : ∀ xs : List E2, hEvalE xs 1 = xs.sum
  | [] => rfl
  | x :: xs => by
    have := hEvalE_one xs
    simp only [hEvalE, List.foldr_cons, one_mul, List.sum_cons] at this ⊢
    rw [this]
theorem hs_line6 {z t : C2} (x b : List C2) :
    Hs c M (line6 z t x b) (fun pts ↦ pts.map (C2.val M) = (List.range x.length).map fun i ↦
      t.val M * ((x.getD i z).val M + (b.getD i z).val M) + (x.getD i z).val M) :=
  hs_mapB _ _ (fun i ↦ hs_bind (hs_g2Add _ _) fun d hd ↦ hs_mono (hs_g2Mul _ _ _) fun r hr ↦ by
    rw [hr, hd]) _
theorem lineE_map (z t : C2) (x b : List C2) (hb : x.length = b.length) :
    lineE (x.map (ev2 M)) (b.map (ev2 M)) (ev2 M t) = (List.range x.length).map fun i ↦
      ev2 M (x.getD i z) + ev2 M t * (ev2 M (x.getD i z) + ev2 M (b.getD i z)) := by
  apply List.ext_getElem
  · simp [lineE, hb]
  · intro i h1 h2
    simp only [lineE, List.getElem_zipWith, List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ (by simpa using h2), List.getD_eq_getElem _ _ (by simp at h2; omega)]
theorem yOwn_vals {z o : C2} (hz : z.val M = 0) (ho : o.val M = 1) (κ0 κ1 v0 v1 v2 v3 : C2) :
    Hs c M (yOwn6 z o [κ0, κ1] [v0, v1, v2, v3]) (fun y ↦
      ev2 M y = yOwnE ([v0, v1, v2, v3].map (ev2 M)) ([κ0, κ1].map (ev2 M))) :=
  hs_bind (hs_g2EqTab hz [o] [κ0, κ1]) fun tab htab ↦ hs_mono (hs_g2Dot z _) fun y hy ↦ by
    obtain ⟨e0, e1, e2, e3, rfl⟩ : ∃ e0 e1 e2 e3, tab = [e0, e1, e2, e3] := by
      have hl := congrArg List.length htab
      simp only [List.map_cons, List.map_nil, List.foldl, eqStep2, List.length_map, List.length_append,
        List.length_cons, List.length_nil] at hl
      match tab, hl with
      | [e0, e1, e2, e3], _ => exact ⟨e0, e1, e2, e3, rfl⟩
    simp only [List.map_cons, List.map_nil, List.foldl, eqStep2, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, List.cons.injEq, and_true] at htab
    obtain ⟨h0, h1, h2, h3⟩ := htab
    simp only [List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, hz, add_zero, zero_add] at hy
    simp only [yOwnE, dotF, eqKernelF, List.map_cons, List.map_nil, List.foldl, List.cons_append,
      List.nil_append, List.zipWith_cons_cons, List.zipWith_nil_right, ev2, hy, h0, h1, h2, h3, ho,
      FE2.toE2_add, FE2.fe2_mul_eq, FE2.toE2_one]
    ring
end Lvm6.QD
end ScopeLvm6QDTy
section ScopeLvm6NodeStmt
set_option autoImplicit false
namespace Lvm6.Node
open RecursionFast Lvm.T Lvm6.Q
abbrev P6 : List PE6 := planOf P17
end Lvm6.Node
end ScopeLvm6NodeStmt
end
