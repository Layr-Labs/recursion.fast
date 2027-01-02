import PackedBundle0145
import Lvm6PhBTyCheck
import PackedBundle0202
import Lvm6FSCert
import Lvm6KMultiShapeB
import Lvm6WhirProg
import PackedBundle0152
import Lvm6RingMap
import PackedBundle0156Part1
import Lvm6MbProg
import LvmXKeccak
import PackedBundle0181Part1
import PackedBundle0172
import PackedBundle0149
import Lvm6VHdr
import PackedBundle0144Part1
import PackedBundle0116
section
section ScopeLvm6WhirGW
namespace Lvm6.Whir
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound VerifierProgram Finset
  LeanVM.Protocol.Whir.AffineCombiner LeanVM.Protocol.Whir
open scoped ENNReal
section Runs
variable {α : Type}
def RunAt (p : VerifierProgram α) (N N' : ℕ) (a : α) (h : List Ev) : Prop :=
  N ≤ N' ∧ N' ≤ h.length ∧ p.after ((h.drop N).take (N' - N)) = some (.ret a)
theorem RunAt.append {p : VerifierProgram α} {N N' : ℕ} {a : α} {h : List Ev} (r : RunAt p N N' a h)
    (l : List Ev) : RunAt p N N' a (h ++ l) := by
  obtain ⟨h1, h2, h3⟩ := r
  refine ⟨h1, by simp; omega, ?_⟩
  rwa [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
variable {p : VerifierProgram α} {Pre : List Ev → Prop} {Post : α → List Ev → Prop} {ε L T : ℝ≥0∞}
noncomputable def _root_.LeanVM.Protocol.Compile.Spec.runRec (S : Spec p Pre Post ε L T) (N : ℕ) :
    Spec p (fun h ↦ Pre h ∧ h.length = N) (fun a h ↦ Post a h ∧ RunAt p N h.length a h) ε L T :=
  (S.mono (fun _ h ↦ h.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).traceAnd
    (fun a h ↦ RunAt p N h.length a h) fun h₀ l a hp _ ha ↦ by
      have e : ((h₀ ++ l).drop N).take ((h₀ ++ l).length - N) = l := by
        rw [← hp.2]; simp
      refine ⟨by simp [← hp.2], le_rfl, ?_⟩
      rw [e]; exact ha
noncomputable def _root_.LeanVM.Protocol.Compile.Spec.atLen
    (S : ∀ N, Spec p (fun h ↦ Pre h ∧ h.length = N) Post ε L T) : Spec p Pre Post ε L T :=
  (Spec.exPre (ι := ℕ) (Pre := fun N h ↦ Pre h ∧ h.length = N) S).mono
    (fun h hp ↦ ⟨h.length, hp, rfl⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
noncomputable def _root_.LeanVM.Protocol.Compile.Spec.frameAll (S : Spec p Pre Post ε L T)
    (J : List Ev → Prop) (hJ : ∀ h l, J h → J (h ++ l)) :
    Spec p (fun h ↦ Pre h ∧ J h) (fun a h ↦ Post a h ∧ J h) ε L T :=
  S.frame J fun h₀ l _ hj ↦ hJ h₀ l hj
def specKeep (p : VerifierProgram α) {εmax : ℝ≥0∞} :
    Spec p (fun _ ↦ True) (fun _ _ ↦ True) εmax 0 0 where
  D _ _ := True
  V _ _ := 0
  le_one _ _ := zero_le_one
  start_D _ _ := trivial
  start_V _ _ := le_rfl
  read _ _ _ _ := trivial
  grind _ _ _ := trivial
  commit _ _ _ _ _ := trivial
  sample _ _ := by simp
  query _ _ _ := le_rfl
  moveEnd _ _ _ hD := (hD trivial).elim
  retEnd _ _ hD := (hD trivial).elim
  retDoom _ _ _ := by simp
  post _ _ _ := trivial
  bound _ _ _ _ := by simp
open Classical in
noncomputable def chkU (q : VerifierProgram Bool) (P Q : Prop) {εmax : ℝ≥0∞}
    (hq : P → Nonempty (Spec q (fun _ ↦ ¬ Q) (fun b _ ↦ b = false) εmax 0 0)) :
    Spec q (fun _ ↦ True) (fun b _ ↦ b = true → P → Q) εmax 0 0 :=
  if hP : P then
    if hQ : Q then (specKeep q).mono (fun _ h ↦ h) (fun _ _ _ _ _ ↦ hQ) le_rfl le_rfl le_rfl
    else (hq hP).some.mono (fun _ _ ↦ hQ) (fun b _ hb hb' ↦ by simp [hb] at hb') le_rfl le_rfl le_rfl
  else (specKeep q).mono (fun _ h ↦ h) (fun _ _ _ _ hp ↦ absurd hp hP) le_rfl le_rfl le_rfl
theorem take_commits_append {k : ℕ} {h : List Ev} (hk : k ≤ (commits h).length) (l : List Ev) :
    (commits (h ++ l)).take k = (commits h).take k := by
  rw [commits_app, List.take_append_of_le_length hk]
theorem le_commits_append {k : ℕ} {h : List Ev} (hk : k ≤ (commits h).length) (l : List Ev) :
    k ≤ (commits (h ++ l)).length := by
  rw [commits_app, List.length_append]; omega
end Runs
section Tail
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n n' m' : ℕ} (L : TailIface F n n' m')
variable (I : ChalIface F) {εmax : ℝ≥0∞}
end Tail
section Ladder
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] (WI : WtIface F) (I : ChalIface F)
variable {WI I} {εmax : ℝ≥0∞}
theorem split_runs {α : Type} {p : VerifierProgram α} {N N' : ℕ} {a : α} {h : List Ev}
    (r : RunAt p N N' a h) :
    h.drop N = (h.drop N).take (N' - N) ++ h.drop N' ∧ p.after ((h.drop N).take (N' - N)) = some (.ret a) := by
  obtain ⟨h1, -, h3⟩ := r
  refine ⟨?_, h3⟩
  conv_lhs => rw [← List.take_append_drop (N' - N) (h.drop N)]
  rw [List.drop_drop, show N + (N' - N) = N' by omega]
end Ladder
end Lvm6.Whir
end ScopeLvm6WhirGW
section ScopeLvm6QKHead
set_option autoImplicit false
namespace Lvm6.QK
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.K Lvm6.KPack
open Lvm6 (Item rep rnd)
variable {c : Ctx} {M : Mem}
abbrev HeadV : Type := List K × List E2 × List E2 × E2 × List E2 × List E2
def treeHeadProg (κ : ℕ) : VerifierProgram HeadV :=
  kReads 4 >>= fun δ ↦ gPoint gRho (κ - 2) >>= fun ρ ↦ e2Reads 8 >>= fun dd ↦ e2Sample gU >>= fun u ↦
  e2Reads 21 >>= fun o' ↦ gPoint gSeg 4 >>= fun lanes ↦ pure (δ, ρ, dd, u, o', lanes)
def treeRest (κ : ℕ) (v : HeadV) : VerifierProgram Lvm6.K.TreeOut :=
  layers6 κ (List.range 24)
    (firstClaimT (v.2.2.2.1 :: v.2.1) v.2.2.2.2.2 (oLow v.2.2.2.1 v.2.2.1 ++ v.2.2.2.2.1)) >>= fun claim ↦
  treeEnd6 κ claim >>= fun en ↦
  pure ⟨v.1, v.2.1, v.2.2.1, v.2.2.2.1, oLow v.2.2.2.1 v.2.2.1 ++ v.2.2.2.2.1,
    ⟨v.2.2.2.2.2, claim⟩, en⟩
theorem treeProg_head (κ : ℕ) : treeProg κ = treeHeadProg κ >>= treeRest κ := by
  simp only [treeProg, treeHeadProg, treeRest, kHead6, bind_assoc, pure_bind]
def headItems (κ : ℕ) : List Item :=
  [.K 4] ++ ([.G 5, .D (κ - 2)] ++ ([.E 8] ++ ([.G 1] ++ ([.E 21] ++ [.G 3, .D 4]))))
def hA1 (a : ℕ) : ℕ := a + 4
def hA2 (κ a : ℕ) : ℕ := hA1 a + 10 + 9 * (κ - 2)
def hA3 (κ a : ℕ) : ℕ := hA2 κ a + 16
def hA4 (κ a : ℕ) : ℕ := hA3 κ a + 10
def hA5 (κ a : ℕ) : ℕ := hA4 κ a + 42
def headVals (M : Mem) (κ a : ℕ) : HeadV :=
  (words M a 4, ev2 M (ld2 (hA1 a + 1)) :: draws M (hA1 a + 10) (κ - 2), scal M (hA2 κ a) 8,
    ev2 M (ld2 (hA3 κ a + 1)), scal M (hA4 κ a) 21,
    ev2 M (ld2 (hA5 κ a + 1)) :: draws M (hA5 κ a + 10) 4)
theorem runs_e2Reads' (M : Mem) (n a : ℕ) :
    Runs M (layItems [.E n] a) (e2Reads n) (· = scal M a n) := by
  simpa [layItems] using runs_e2Reads M n a
theorem runs_kReads' (M : Mem) (n a : ℕ) :
    Runs M (layItems [.K n] a) (kReads n) (· = words M a n) := by
  simpa [layItems] using runs_kReads M n a
theorem runs_e2Read' (M : Mem) (a : ℕ) : Runs M (layItems [.E 1] a) e2Read (· = ev2 M (ld2 a)) := by
  simpa [layItems] using runs_e2Read M a
theorem runs_e2Sample' (M : Mem) {g : ℕ} (hg : g ≤ 64) (a : ℕ) :
    Runs M (layItems [.G g] a) (e2Sample g) (· = ev2 M (ld2 (a + 1))) := by
  simpa [layItems] using runs_e2Sample M hg a
theorem runs_treeHead (M : Mem) (κ a : ℕ) :
    Runs M (layItems (headItems κ) a) (treeHeadProg κ) (· = headVals M κ a) := by
  unfold headItems treeHeadProg
  simp only [layItems_append]
  refine runs_bind (runs_kReads' M 4 a) fun δ hδ ↦ runs_bind (runs_gPoint M (by norm_num) _ _)
    fun ρ hρ ↦ runs_bind (runs_e2Reads' M 8 _) fun dd hdd ↦ runs_bind (runs_e2Sample' M
      (by norm_num) _) fun u hu ↦ runs_bind (runs_e2Reads' M 21 _) fun o' ho ↦ ?_
  rw [show ∀ x, layItems [V.Item.G 3, .D 4] x = layItems [V.Item.G 3, .D 4] x ++ []
    from fun _ ↦ (List.append_nil _).symm]
  refine runs_bind (runs_gPoint M (by norm_num) _ _) fun rlane hrl ↦ runs_pure ?_
  rw [hδ, hρ, hdd, hu, ho, hrl]
  rfl
structure HeadC where
  δ : List Cell
  ρ : List C2
  dd : List C2
  u : C2
  o : List C2
  rlane : List C2
  lanes : List C2
  mu : List C2
  value : C2
def oLowG (z u u1 : C2) (dd : List C2) (m : ℕ) : BM C2 :=
  g2Mul u (dd.getD (4 + m) default) z >>= fun t ↦ g2Mul u1 (dd.getD m default) t
def ddL (κ a : ℕ) : List C2 := (List.range 8).map fun i ↦ ld2 (hA2 κ a + 2 * i)
def treeHeadG (κ a : ℕ) : BM HeadC :=
  let δ := (List.range 4).map fun i ↦ kc (a + i)
  let ρ := ld2 (hA1 a + 1) :: (List.range (κ - 2)).map fun i ↦ ld2 (hA1 a + 10 + 9 * i)
  let dd := ddL κ a
  let u := ld2 (hA3 κ a + 1)
  let o' := (List.range 21).map fun i ↦ ld2 (hA4 κ a + 2 * i)
  let rlane := ld2 (hA5 κ a + 1) :: (List.range 4).map fun i ↦ ld2 (hA5 κ a + 10 + 9 * i)
  g2Zero u >>= fun z ↦ g2One z >>= fun one ↦ g2One u >>= fun u1 ↦
  mapB (oLowG z u u1 dd) (List.range 4) >>= fun ol ↦
  g2EqTab z [one] rlane >>= fun lanes ↦
  g2EqTab z [one] ((u :: ρ).take 4) >>= fun mu ↦
  g2Dot z ((lanes.take 25).zip (ol ++ o')) >>= fun value ↦
  pure ⟨δ, ρ, dd, u, ol ++ o', rlane, lanes, mu, value⟩
theorem foldl_add_eq_sum : ∀ (l : List E2) (s : E2), l.foldl (· + ·) s = s + l.sum
  | [], s => by simp
  | x :: l, s => by rw [List.foldl_cons, foldl_add_eq_sum l, List.sum_cons, add_assoc]
theorem map_toE2_eqFold : ∀ (pt tab : List FE2),
    (pt.foldl eqStep2 tab).map FE2.toE2 =
      (pt.map FE2.toE2).foldl (fun out r ↦ out.map (· * (1 + r)) ++ out.map (· * r)) (tab.map FE2.toE2)
  | [], tab => rfl
  | r :: rs, tab => by
    rw [List.foldl_cons, map_toE2_eqFold rs, List.map_cons, List.foldl_cons]
    congr 1
    simp only [eqStep2, List.map_append, List.map_map]
    congr 1 <;> exact List.map_congr_left fun x _ ↦ by
      simp [Function.comp_apply, FE2.fe2_mul_eq, FE2.toE2_add, FE2.toE2_one]
theorem eqTab_ev2 {one : C2} {tab : List C2} (hone : one.val M = 1) (pt : List C2)
    (h : tab.map (C2.val M) = (pt.map (C2.val M)).foldl eqStep2 ([one].map (C2.val M))) :
    tab.map (ev2 M) = eqKernelF (pt.map (ev2 M)) := by
  have : tab.map (ev2 M) = (tab.map (C2.val M)).map FE2.toE2 := by simp [ev2, List.map_map]
  rw [this, h, map_toE2_eqFold, eqKernelF, List.map_map]
  simp [hone, Function.comp_def]
  rfl
def HeadRep (M : Mem) (o : HeadC) (v : HeadV) : Prop :=
  o.δ.map (kv M) = v.1 ∧ o.ρ.map (ev2 M) = v.2.1 ∧ o.dd.map (ev2 M) = v.2.2.1 ∧ ev2 M o.u = v.2.2.2.1 ∧
    o.o.map (ev2 M) = oLow v.2.2.2.1 v.2.2.1 ++ v.2.2.2.2.1 ∧ o.rlane.map (ev2 M) = v.2.2.2.2.2 ∧
    o.lanes.map (ev2 M) = eqKernelF v.2.2.2.2.2 ∧
    o.mu.map (ev2 M) = (firstClaimT (v.2.2.2.1 :: v.2.1) v.2.2.2.2.2
      (oLow v.2.2.2.1 v.2.2.1 ++ v.2.2.2.2.1)).mu ∧
    ev2 M o.value = (firstClaimT (v.2.2.2.1 :: v.2.1) v.2.2.2.2.2
      (oLow v.2.2.2.1 v.2.2.1 ++ v.2.2.2.2.1)).value
theorem zip_map_mul (f : C2 → E2) : ∀ (xs ys : List C2),
    ((xs.zip ys).map fun e ↦ f e.1 * f e.2) = List.zipWith (· * ·) (xs.map f) (ys.map f)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by simp [zip_map_mul f xs ys]
theorem ev2_sum (l : List FE2) : FE2.toE2 l.sum = (l.map FE2.toE2).sum := by
  exact map_list_sum FE2.ringEquivE2 l
theorem treeHead_runs (κ a : ℕ) :
    Hs c M (treeHeadG κ a) fun o ↦ Runs M (layItems (headItems κ) a) (treeHeadProg κ) (HeadRep M o) := by
  unfold treeHeadG
  refine hs_bind (hs_g2Zero _) fun z hz ↦ hs_bind (hs_g2One z) fun one hone ↦
    hs_bind (hs_g2One _) fun u1 hu1 ↦ ?_
  rw [hz, add_zero] at hone
  refine hs_bind (hs_mapB _ (fun m ↦ u1.val M * ((ddL κ a).getD m default).val M +
      (ld2 (hA3 κ a + 1)).val M * ((ddL κ a).getD (4 + m) default).val M)
    (fun m ↦ hs_bind (hs_g2Mul _ _ _) fun t ht ↦ hs_mono (hs_g2Mul _ _ _) fun r hr ↦ by
      rw [hr, ht, hz, add_zero]) _) fun ol hol ↦ ?_
  refine hs_bind (hs_g2EqTab hz [one] _) fun lanes hlanes ↦
    hs_bind (hs_g2EqTab hz [one] _) fun mu hmu ↦
    hs_bind (hs_g2Dot _ _) fun value hvalue ↦
    hs_pure (runs_mono (runs_treeHead M κ a) fun v hv ↦ ?_)
  subst hv
  have hlan := eqTab_ev2 hone _ hlanes
  have hmu' := eqTab_ev2 hone _ hmu
  have hol' : ol.map (ev2 M) = oLow (ev2 M (ld2 (hA3 κ a + 1))) (scal M (hA2 κ a) 8) := by
    have : ol.map (ev2 M) = (ol.map (C2.val M)).map FE2.toE2 := by simp [ev2, List.map_map]
    rw [this, hol]
    simp only [oLow, scal, ddL, List.range_succ, List.range_zero, List.nil_append, List.map_cons,
      List.map_nil, List.getD_cons_succ, List.getD_cons_zero, List.cons.injEq, and_true,
      List.cons_append]
    simp only [ev2, hu1, FE2.toE2_add, FE2.fe2_mul_eq, FE2.toE2_one]
    norm_num
  have hrl : (ld2 (hA5 κ a + 1) :: List.map (fun i ↦ ld2 (hA5 κ a + 10 + 9 * i))
      (List.range 4)).map (ev2 M) = (headVals M κ a).2.2.2.2.2 := by
    simp [headVals, draws, List.map_map]
  have hρe : (ld2 (hA1 a + 1) :: List.map (fun i ↦ ld2 (hA1 a + 10 + 9 * i))
      (List.range (κ - 2))).map (ev2 M) = (headVals M κ a).2.1 := by
    simp [headVals, draws, List.map_map]
  refine ⟨?_, hρe, ?_, rfl, ?_, hrl, ?_, ?_, ?_⟩
  · simp [lk, List.map_map]; rfl
  · simp [scal, List.map_map]; rfl
  · rw [List.map_append, hol']
    simp [scal, List.map_map]; rfl
  · rw [hlan, hrl]
  · dsimp only [firstClaimT]
    rw [hmu', List.map_take, List.map_cons, hρe]
    exact congrArg (fun x ↦ eqKernelF (List.take 4 (x :: (headVals M κ a).2.1))) rfl
  · rw [ev2, hvalue, hz, zero_add, ev2_sum, List.map_map]
    simp only [firstClaimT, dotF]
    rw [foldl_add_eq_sum, zero_add]
    have hm : (FE2.toE2 ∘ fun e : C2 × C2 ↦ C2.val M e.1 * C2.val M e.2) =
        fun e ↦ ev2 M e.1 * ev2 M e.2 := by
      funext e; simp [ev2, FE2.fe2_mul_eq]
    have ho : (List.map (fun i ↦ ld2 (hA4 κ a + 2 * i)) (List.range 21)).map (ev2 M) =
        scal M (hA4 κ a) 21 := by simp [scal, List.map_map]
    rw [hm, zip_map_mul, List.map_take, hlan, hrl, List.map_append, hol', ho]
    rfl
end Lvm6.QK
end ScopeLvm6QKHead
section ScopeLvm6QCRun
set_option autoImplicit false
namespace Lvm6.QC
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK
open Lvm6 (Item Level)
theorem bl_append (l₁ l₂ : List LEv) : bl (l₁ ++ l₂) = bl l₁ ++ bl l₂ := List.map_append
theorem oevMatch_append {M : Mem} : ∀ {l₁ l₂ : List OEv} {evs : List Ev},
    OEvMatch M (l₁ ++ l₂) evs → ∃ e₁ e₂, evs = e₁ ++ e₂ ∧ OEvMatch M l₁ e₁ ∧ OEvMatch M l₂ e₂
  | [], _, evs, h => ⟨[], evs, rfl, List.Forall₂.nil, h⟩
  | x :: l₁, l₂, evs, h => by
    cases h with
    | cons hx hr =>
      obtain ⟨e₁, e₂, rfl, h1, h2⟩ := oevMatch_append hr
      exact ⟨_ :: e₁, e₂, rfl, List.Forall₂.cons hx h1, h2⟩
theorem powLayO_append {M : Mem} {l₁ l₂ : List OEv} (h : PowLayO M (l₁ ++ l₂)) :
    PowLayO M l₁ ∧ PowLayO M l₂ :=
  ⟨fun a g hm ↦ h a g (List.mem_append_left _ hm), fun a g hm ↦ h a g (List.mem_append_right _ hm)⟩
theorem oevMatch_bl {M : Mem} : ∀ {l : List LEv} {evs : List Ev},
    OEvMatch M (bl l) evs ↔ EvMatch M l evs
  | [], evs => by cases evs <;> simp [OEvMatch, EvMatch, bl]
  | x :: l, evs => by
    cases evs with
    | nil => simp [OEvMatch, EvMatch, bl]
    | cons e es =>
      have ih := @oevMatch_bl M l es
      simp only [OEvMatch, EvMatch, bl, List.map_cons, List.forall₂_cons, OEvM] at ih ⊢
      rw [ih]
theorem powLayO_bl {M : Mem} {l : List LEv} : PowLayO M (bl l) ↔ PowLay M l := by
  simp only [PowLayO, PowLay, bl, List.mem_map, OEv.b.injEq]
  exact ⟨fun h a g hm ↦ h a g ⟨_, hm, rfl⟩, fun h a g ⟨_, hm, he⟩ ↦ by subst he; exact h a g hm⟩
def RunsO {β : Type} (M : Mem) (lay : List OEv) (p : VerifierProgram β) (P : β → Prop) : Prop :=
  PowLayO M lay → ∀ evs, OEvMatch M lay evs → ∃ out, p.after evs = some (.ret out) ∧ P out
theorem runsO_lift {β : Type} {M : Mem} {lay : List LEv} {p : VerifierProgram β} {P : β → Prop}
    (h : Runs M lay p P) : RunsO M (bl lay) p P := fun hp evs he ↦
  h (powLayO_bl.mp hp) evs (oevMatch_bl.mp he)
theorem runsO_mono {β : Type} {M : Mem} {lay : List OEv} {p : VerifierProgram β} {P Q : β → Prop}
    (h : RunsO M lay p P) (hPQ : ∀ b, P b → Q b) : RunsO M lay p Q := fun hp evs he ↦ by
  obtain ⟨out, h1, h2⟩ := h hp evs he
  exact ⟨out, h1, hPQ _ h2⟩
theorem runsO_pure {β : Type} {M : Mem} {b : β} {P : β → Prop} (h : P b) :
    RunsO M [] (pure b : VerifierProgram β) P := fun _ evs he ↦ by
  cases he
  exact ⟨b, rfl, h⟩
theorem runsO_bind {β γ : Type} {M : Mem} {l₁ l₂ : List OEv} {p : VerifierProgram β}
    {f : β → VerifierProgram γ} {P : β → Prop} {Q : γ → Prop} (hp : RunsO M l₁ p P)
    (hf : ∀ b, P b → RunsO M l₂ (f b) Q) : RunsO M (l₁ ++ l₂) (p >>= f) Q := fun hpw evs he ↦ by
  obtain ⟨hw1, hw2⟩ := powLayO_append hpw
  obtain ⟨e₁, e₂, rfl, h1, h2⟩ := oevMatch_append he
  obtain ⟨b, hb, hPb⟩ := hp hw1 e₁ h1
  obtain ⟨out, ho, hQ⟩ := hf b hPb hw2 e₂ h2
  refine ⟨out, ?_, hQ⟩
  show (p.bind f).after (e₁ ++ e₂) = _
  rw [VerifierProgram.after_bind_append f hb e₂, ho]
theorem runsO_bind' {β γ : Type} {M : Mem} {l₁ l₂ l : List OEv} {p : VerifierProgram β}
    {f : β → VerifierProgram γ} {P : β → Prop} {Q : γ → Prop} (hl : l = l₁ ++ l₂)
    (hp : RunsO M l₁ p P) (hf : ∀ b, P b → RunsO M l₂ (f b) Q) : RunsO M l (p >>= f) Q :=
  hl ▸ runsO_bind hp hf
theorem readFs_eq : ∀ n, Whir.readFs Whir.chalE2 n = e2Reads n
  | 0 => rfl
  | n + 1 => by
    show (Whir.readF Whir.chalE2 >>= fun x ↦ Whir.readFs Whir.chalE2 n >>= fun xs ↦ pure (x :: xs)) = _
    rw [readFs_eq n]
    rfl
theorem runsO_readFs (M : Mem) (n a : ℕ) :
    RunsO M (bl (layItems [.E n] a)) (Whir.readFs Whir.chalE2 n) (· = scal M a n) := by
  rw [readFs_eq]
  simp only [layItems, List.append_nil]
  exact runsO_lift (runs_e2Reads M n a)
theorem runsO_readF (M : Mem) (a : ℕ) :
    RunsO M (bl (layItems [.E 1] a)) (Whir.readF Whir.chalE2) (· = ev2 M (ld2 a)) := by
  simp only [layItems, List.append_nil, List.range_one, List.map_cons, List.map_nil, Nat.mul_zero,
    Nat.add_zero]
  exact runsO_lift (runs_e2Read M a)
theorem runsO_sample (M : Mem) (a g : ℕ) :
    RunsO M [.b (.d a g)] VerifierProgram.sampleChallenge (fun x ↦ e2OfE x = ev2 M (ld2 a) ∧
      x.limb 2 = lk M (a + 2)) := fun _ evs he ↦ by
  cases he with
  | cons hx hr =>
    cases hr
    rename_i ev
    cases ev with
    | sample x =>
      obtain ⟨h0, h1, h2⟩ := hx
      exact ⟨x, rfl, by rw [ev2_ld2, e2OfE, h0, h1], h2⟩
    | _ => exact absurd hx (by simp [OEvM, EvM])
theorem runsO_samples (M : Mem) : ∀ (k a : ℕ),
    RunsO M (bl ((List.range k).map fun i ↦ LEv.d (a + 9 * i) 0)) (VerifierProgram.sampleChallenges k)
      (fun cs ↦ cs.map e2OfE = draws M a k)
  | 0, a => runsO_pure rfl
  | k + 1, a => by
    rw [layD_succ]
    refine runsO_bind' (l₁ := [_]) rfl (runsO_sample M a 0) fun x hx ↦ runsO_bind' (l₂ := [])
      (List.append_nil _).symm (runsO_samples M k (a + 9)) fun xs hxs ↦ runsO_pure ?_
    rw [draws_succ, List.map_cons, hx.1, hxs]
theorem runsO_require {M : Mem} {c : Prop} [Decidable c] (hc : c) :
    RunsO M [] (VerifierProgram.require c) fun _ ↦ True :=
  fun _ evs he ↦ by
    cases he
    exact ⟨(), by simp [VerifierProgram.require, hc, VerifierProgram.after], trivial⟩
theorem runsO_ground (M : Mem) {g : ℕ} (hg : g ≤ 64) (k a : ℕ) :
    RunsO M (bl (layItems [.G g, .D k] a)) (Whir.chalE2.grp g k)
      (· = ev2 M (ld2 (a + 1)) :: draws M (a + 10) k) := by
  show RunsO M _ (grp6 g k) _
  rw [← Lvm6.K.gPoint_eq_grp6]
  exact runsO_lift (runs_gPoint M hg k a)
def ansAt (a j : ℕ) : C2 := if j = 0 then ld2 (a + 1) else ld2 (a + 10 + 9 * (j - 1))
theorem ground_ans {M : Mem} {a k : ℕ} {v : List E2}
    (hv : v = ev2 M (ld2 (a + 1)) :: draws M (a + 10) k) {j : ℕ} (hj : j ≤ k) :
    v.getD j 0 = ev2 M (ansAt a j) := by
  subst hv
  rcases j with _ | j
  · simp [ansAt]
  · simp only [List.getD_cons_succ, draws, ansAt]
    rw [List.getD_eq_getElem _ _ (by simp; omega)]
    simp
theorem ground_ansE {M : Mem} {a k : ℕ} {v : List E}
    (hv : v.map e2OfE = ev2 M (ld2 (a + 1)) :: draws M (a + 10) k) {j : ℕ} (hj : j ≤ k) :
    e2OfE (v.getD j 0) = ev2 M (ansAt a j) := by
  have hlen : v.length = k + 1 := by
    have := congrArg List.length hv
    simpa [draws] using this
  have hj' : j < v.length := by omega
  have h3 : (v.map e2OfE)[j]? = some (e2OfE (v.getD j 0)) := by
    rw [List.getElem?_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
    rfl
  rw [hv] at h3
  rcases j with _ | j
  · simp only [List.getElem?_cons_zero, Option.some.injEq] at h3
    simp [ansAt, h3]
  · simp only [List.getElem?_cons_succ, draws, List.getElem?_map,
      List.getElem?_range (by omega : j < k), Option.map_some, Option.some.injEq] at h3
    rw [← h3]
    simp [ansAt]
theorem runsO_sep (M : Mem) (a : ℕ) : RunsO M [.b (.d a 0)] Whir.chalE2.sep fun _ ↦ True :=
  runsO_bind' (l₂ := []) (List.append_nil _).symm (runsO_sample M a 0) fun _ _ ↦
    runsO_pure (P := fun _ : Unit ↦ True) trivial
end Lvm6.QC
end ScopeLvm6QCRun
section ScopeLvm6QCFinStmt
set_option autoImplicit false
namespace Lvm6.QC
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK
open Lvm6 (Item Level rep rnd)
structure FinOutC where
  rc : List RndC
  s : List C2
  ps : List Cell
  tau : List C2
def FpAt {n : ℕ} (Fv : Whir.FinIface E2 n) (G : List C2 → List Cell → Cell → BM (List C2)) :
    Prop :=
  ∀ (c : Ctx) (M : Mem) (sc : List C2) (ps : List Cell) (gate : Cell), gate.val M = 1 →
    HsA c M (G sc ps gate) fun fs ↦ ∀ p : Fin Fv.t → Fin n,
      posOf M ps = List.ofFn (fun k ↦ (p k : ℕ)) →
        fs.map (ev2 M) = List.ofFn fun k ↦ (Fv.fpoly (sc.map (ev2 M)) Whir.lane0).eval (Fv.dom (p k))
def WAt {ℓ : ℕ} (Pre : Mem → Prop) (w : Whir.WtE.Wt (0 + ℓ))
    (G : List RndC → List C2 → Cell → BM C2) : Prop :=
  ∀ (c : Ctx) (M : Mem), Pre M → ∀ (rc : List RndC) (rs : List (Whir.Rnd E2)), RndsRep M rc rs →
    rs.length = ℓ → ∀ (τ : List C2), τ.length = w.1 → ∀ (gate : Cell), gate.val M = 1 →
      HsA c M (G rc τ gate) fun o ↦ ev2 M o = (Whir.wFolds Whir.WtE ℓ rs w).2 (τ.map (ev2 M))
end Lvm6.QC
end ScopeLvm6QCFinStmt
section ScopeLvm6QCPos
set_option autoImplicit false
namespace Lvm6.QC
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK
open Finset
def rep (b : Fin 64 → Bool) : K := ∑ i : Fin 64, if b i then g ^ (i : ℕ) else 0
def bitsK (a : K) : Fin 64 → Bool := fun i ↦ a.toBitVec.getLsbD i
theorem rep_bitsK (a : K) : rep (bitsK a) = a := (Ring.K.eq_sum_bits a).symm
theorem bitsK_injective : Function.Injective bitsK := fun a b h ↦
  BF64.toBitVec_injective (BitVec.eq_of_getLsbD_eq fun i hi ↦ congrFun h ⟨i, hi⟩)
theorem bitsK_bijective : Function.Bijective bitsK := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨bitsK_injective, ?_⟩
  rw [card_K6]
  simp
theorem bitsK_rep (b : Fin 64 → Bool) : bitsK (rep b) = b := by
  obtain ⟨a, rfl⟩ := bitsK_bijective.2 b
  rw [rep_bitsK]
theorem bitsK_ofBits (d z : ℕ) (hz : z < 64) : bitsK (K.ofBits d) ⟨z, hz⟩ = d.testBit z := by
  show (BF64.ofBitVec (BitVec.ofNat 64 d)).toBitVec.getLsbD z = _
  rw [BF64.toBitVec_ofBitVec, BitVec.getLsbD_ofNat]
  simp [hz]
theorem kToNat_ofBits {d : ℕ} (hd : d < 2 ^ 64) : kToNat (K.ofBits d) = d := by
  show (BF64.ofBitVec (BitVec.ofNat 64 d)).toBitVec.toNat = d
  rw [BF64.toBitVec_ofBitVec, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd]
theorem sum_bits_eq_rep {m : ℕ} (hm : m ≤ 64) (T : ℕ → K) (hT : ∀ z < m, T z = 0 ∨ T z = 1) :
    ∑ z ∈ range m, g ^ z * T z = rep fun i ↦ decide ((i : ℕ) < m) && decide (T i = 1) := by
  unfold rep
  rw [← Finset.sum_range (fun i ↦ if (decide (i < m) && decide (T i = 1)) = true then g ^ i else 0),
    ← Finset.sum_range_add_sum_Ico _ hm,
    Finset.sum_eq_zero (s := Ico m 64) fun i hi ↦ by
      simp only [Finset.mem_Ico] at hi
      simp [show ¬ i < m by omega], add_zero]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hz' : z < m := Finset.mem_range.mp hz
  rcases hT z hz' with h | h <;> simp [h, hz']
theorem fk_eq_of_add {a b : FK} (h : a + b = 0) : a = b :=
  calc a = a + (b + b) := by rw [fk_add_self, add_zero]
    _ = (a + b) + b := by ring
    _ = b := by rw [h, zero_add]
theorem k_one_add_one : (1 : K) + 1 = 0 := by
  rw [← FK.toBF64_one, ← FK.toBF64_add, fk_add_self, FK.toBF64_zero]
theorem fk_bool {b : FK} (h : b * b + b = 0) : FK.toBF64 b = 0 ∨ FK.toBF64 b = 1 := by
  have h' : FK.toBF64 b * (FK.toBF64 b + 1) = 0 := by
    rw [mul_add, mul_one, ← FK.toBF64_mul, ← FK.toBF64_add, h, FK.toBF64_zero]
  rcases mul_eq_zero.mp h' with h0 | h1
  · exact Or.inl h0
  · right
    calc FK.toBF64 b = FK.toBF64 b + (1 + 1) := by rw [k_one_add_one, add_zero]
      _ = (FK.toBF64 b + 1) + 1 := by ring
      _ = 1 := by rw [h1, zero_add]
theorem toBF64_sum (s : Finset ℕ) (f : ℕ → FK) :
    FK.toBF64 (∑ i ∈ s, f i) = ∑ i ∈ s, FK.toBF64 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, FK.toBF64_add, ih]
theorem toBF64_gpow : ∀ z : ℕ, FK.toBF64 (Build.gpow z) = g ^ z
  | 0 => by rw [Build.gpow, pow_zero, FK.toBF64_one, pow_zero]
  | z + 1 => by
    rw [Build.gpow, pow_succ, FK.toBF64_mul, ← Build.gpow, toBF64_gpow z, pow_succ]
    rfl
theorem ofK_zero : FE.ofK 0 = 0 := rfl
variable {c : Ctx} {M : Mem}
theorem hsA_assert0 {a gate : Cell} (hg : gate.val M = 1) :
    HsA c M (assert0 a gate) fun _ ↦ a.val M = 0 := by
  intro p _ ha
  have := assert0_spec ha
  rwa [hg, one_mul] at this
def boolG (x gate : Cell) : BM Unit := mulAdd .K x x x >>= fun m ↦ assert0 m gate
theorem hsA_boolG {n : ℕ} {gate : Cell} (hg : gate.val M = 1) :
    HsA c M (boolG (kc n) gate) fun _ ↦ M.k n * M.k n + M.k n = 0 :=
  hsA_bind (hsA_of_hs (hs_mulAdd .K (kc n) (kc n) (kc n))) fun m hm ↦
    hsA_mono (hsA_assert0 hg) fun _ h ↦ by
      rw [hm] at h
      simp only [Cell.val_K, ← Build.ofK_mul, ← Build.ofK_add] at h
      exact Build.ofK_inj (h.trans ofK_zero.symm)
def boolsG (B : ℕ) (gate : Cell) : ℕ → BM Unit
  | 0 => pure ()
  | n + 1 => boolsG B gate n >>= fun _ ↦ boolG (kc (B + n)) gate
theorem hsA_boolsG {B : ℕ} {gate : Cell} (hg : gate.val M = 1) : ∀ n,
    HsA c M (boolsG B gate n) fun _ ↦ ∀ i < n, M.k (B + i) * M.k (B + i) + M.k (B + i) = 0
  | 0 => hsA_pure fun i hi ↦ absurd hi (Nat.not_lt_zero i)
  | n + 1 => hsA_bind (hsA_boolsG hg n) fun _ h₁ ↦ hsA_mono (hsA_boolG hg) fun _ h₂ i hi ↦ by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      · exact h₁ i h
      · exact h₂
def sumG (B base : ℕ) (acc : Cell) : ℕ → BM Cell
  | 0 => pure acc
  | m + 1 => sumG B base acc m >>= fun a ↦ lin .K (Build.gpow m) 0 a (kc (B + base + m))
theorem hs_sumG (B base : ℕ) (acc : Cell) : ∀ m,
    Hs c M (sumG B base acc m) fun r ↦
      r.val M = acc.val M + FE.ofK (∑ z ∈ range m, Build.gpow z * M.k (B + base + z))
  | 0 => hs_pure (by rw [Finset.sum_range_zero, ofK_zero, add_zero])
  | m + 1 => hs_bind (hs_sumG B base acc m) fun a ha ↦
      hs_mono (hs_lin .K (Build.gpow m) 0 a (kc (B + base + m))) fun r hr ↦ by
        rw [hr, ha, Cell.val_K, ← Build.ofK_mul, ofK_zero, add_zero, Finset.sum_range_succ, Build.ofK_add,
          add_assoc]
def laneG (B base : ℕ) (lane gate : Cell) : BM Unit :=
  sumG B base lane 64 >>= fun a ↦ assert0 a gate
theorem hsA_laneG {B base : ℕ} {lane gate : Cell} (hg : gate.val M = 1) :
    HsA c M (laneG B base lane gate) fun _ ↦
      kv M lane = ∑ z ∈ range 64, g ^ z * FK.toBF64 (M.k (B + base + z)) :=
  hsA_bind (hsA_of_hs (hs_sumG B base lane 64)) fun a ha ↦ hsA_mono (hsA_assert0 hg) fun _ h ↦ by
    rw [ha] at h
    have h0 : (lane.val M).c₀ + ∑ z ∈ range 64, Build.gpow z * M.k (B + base + z) = 0 := congrArg FE.c₀ h
    rw [kv, fk_eq_of_add h0, toBF64_sum]
    exact Finset.sum_congr rfl fun z _ ↦ by rw [FK.toBF64_mul, toBF64_gpow]
def posCell (B base h : ℕ) : BM Cell := lin .K 1 0 (kc B) (kc B) >>= fun z ↦ sumG B base z h
theorem hs_posCell (B base h : ℕ) :
    Hs c M (posCell B base h) fun r ↦
      kv M r = ∑ z ∈ range h, g ^ z * FK.toBF64 (M.k (B + base + z)) :=
  hs_bind (hs_lin .K 1 0 (kc B) (kc B)) fun z hz ↦ hs_mono (hs_sumG B base z h) fun r hr ↦ by
    have hz0 : (z.val M).c₀ = 0 := by
      rw [hz]
      simp only [Cell.val_K, ← Build.ofK_mul, ← Build.ofK_add]
      show M.k B + 1 * M.k B + 0 = 0
      rw [one_mul, add_zero, fk_add_self]
    have : (r.val M).c₀ = (z.val M).c₀ + ∑ z ∈ range h, Build.gpow z * M.k (B + base + z) :=
      congrArg FE.c₀ hr
    rw [kv, this, hz0, zero_add, toBF64_sum]
    exact Finset.sum_congr rfl fun z _ ↦ by rw [FK.toBF64_mul, toBF64_gpow]
def dsAt {kq : ℕ} (ds : Fin (kq + 1) → C2) (j : ℕ) : C2 :=
  if hj : j < kq + 1 then ds ⟨j, hj⟩ else default
def lanesG (B : ℕ) (gate : Cell) (dd : ℕ → C2) : ℕ → BM Unit
  | 0 => pure ()
  | n + 1 => lanesG B gate dd n >>= fun _ ↦ laneG B (128 * n) (dd n).re gate >>= fun _ ↦
      laneG B (128 * n + 64) (dd n).im gate
theorem hsA_lanesG {B : ℕ} {gate : Cell} (hg : gate.val M = 1) (dd : ℕ → C2) : ∀ n,
    HsA c M (lanesG B gate dd n) fun _ ↦ ∀ j < n,
      kv M (dd j).re = ∑ z ∈ range 64, g ^ z * FK.toBF64 (M.k (B + 128 * j + z)) ∧
      kv M (dd j).im = ∑ z ∈ range 64, g ^ z * FK.toBF64 (M.k (B + (128 * j + 64) + z))
  | 0 => hsA_pure fun j hj ↦ absurd hj (Nat.not_lt_zero j)
  | n + 1 => hsA_bind (hsA_lanesG hg dd n) fun _ h₁ ↦ hsA_bind (hsA_laneG hg) fun _ h₂ ↦
      hsA_mono (hsA_laneG hg) fun _ h₃ j hj ↦ by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
        · exact h₁ j h
        · exact ⟨h₂, h₃⟩
def posCells (B h c : ℕ) : ℕ → BM (List Cell)
  | 0 => pure []
  | t + 1 => posCells B h c t >>= fun ps ↦ posCell B (128 * (t / c) + h * (t % c)) h >>= fun p ↦
      pure (ps ++ [p])
theorem hs_posCells (B h cc : ℕ) : ∀ t,
    Hs c M (posCells B h cc t) fun ps ↦ ps.map (kv M) = (List.range t).map fun k ↦
      ∑ z ∈ range h, g ^ z * FK.toBF64 (M.k (B + (128 * (k / cc) + h * (k % cc)) + z))
  | 0 => hs_pure rfl
  | t + 1 => hs_bind (hs_posCells B h cc t) fun ps hps ↦ hs_bind (hs_posCell B _ h) fun p hp ↦
      hs_pure (by rw [List.map_append, hps, List.range_succ, List.map_append]; simp [hp])
def posGen (B h c kq t : ℕ) (ds : Fin (kq + 1) → C2) (gate : Cell) : BM (List Cell) :=
  boolsG B gate (128 * (kq + 1)) >>= fun _ ↦ lanesG B gate (dsAt ds) (kq + 1) >>= fun _ ↦
    posCells B h c t
theorem lane_bits {T : ℕ → K} {w : K} (hT : ∀ z < 64, T z = 0 ∨ T z = 1)
    (hw : w = ∑ z ∈ range 64, g ^ z * T z) (z : ℕ) (hz : z < 64) :
    (kToNat w).testBit z = decide (T z = 1) := by
  have hrep := congrArg bitsK (hw.trans (sum_bits_eq_rep le_rfl T hT))
  rw [bitsK_rep] at hrep
  have := congrFun hrep ⟨z, hz⟩
  simp only [bitsK] at this
  show w.toBitVec.toNat.testBit z = _
  rw [BitVec.testBit_toNat, this]
  simp [hz]
theorem digit_eq {h off : ℕ} {T : ℕ → K} (hT : ∀ z < 128, T z = 0 ∨ T z = 1) {re im : K}
    (hre : re = ∑ z ∈ range 64, g ^ z * T z) (him : im = ∑ z ∈ range 64, g ^ z * T (64 + z))
    (hh : h ≤ 64) (hoff : off + h ≤ 128) :
    kToNat (∑ z ∈ range h, g ^ z * T (off + z)) =
      (kToNat re + 2 ^ 64 * kToNat im) / 2 ^ off % 2 ^ h := by
  set N := kToNat re + 2 ^ 64 * kToNat im
  set d := N / 2 ^ off % 2 ^ h
  have hd : d < 2 ^ 64 :=
    lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by norm_num) hh)
  have hNbit : ∀ n < 128, N.testBit n = decide (T n = 1) := by
    intro n hn
    have hre' := lane_bits (fun z hz ↦ hT z (by omega)) hre
    have him' := lane_bits (T := fun z ↦ T (64 + z)) (fun z hz ↦ hT (64 + z) (by omega)) him
    have hN : N = 2 ^ 64 * kToNat im + kToNat re := by simp only [N]; ring
    rw [hN, Nat.testBit_two_pow_mul_add _ (show LeanVM.Protocol.Verifier.kToNat re < 2 ^ 64 from
      re.toBitVec.isLt)]
    split_ifs with h64
    · exact hre' n h64
    · rw [him' (n - 64) (by omega), show 64 + (n - 64) = n by omega]
  rw [← kToNat_ofBits hd]
  congr 1
  rw [sum_bits_eq_rep hh (fun z ↦ T (off + z)) (fun z hz ↦ hT _ (by omega)), ← rep_bitsK (K.ofBits d)]
  congr 1
  funext i
  rw [bitsK_ofBits d i i.isLt]
  simp only [d, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hi : (i : ℕ) < h
  · rw [show (i : ℕ) + off = off + i by omega, hNbit (off + i) (by omega)]
    try simp [hi]
  · simp [hi]
theorem posE2Har (B : ℕ) : PosE2Stmt (posGen B) := by
  intro h c kq t hc ht hch hh cc M ds gate hg
  refine hsA_bind (hsA_boolsG hg _) fun _ hb ↦ hsA_bind (hsA_lanesG hg (dsAt ds) _) fun _ hl ↦
    hsA_of_hs (hs_mono (hs_posCells B h c t) fun ps hps ↦ ?_)
  set T : ℕ → K := fun i ↦ FK.toBF64 (M.k (B + i)) with hTdef
  have hT : ∀ i < 128 * (kq + 1), T i = 0 ∨ T i = 1 := fun i hi ↦ fk_bool (hb i hi)
  have hlen : ps.length = t := by simpa using congrArg List.length hps
  unfold posOf
  apply List.ext_getElem
  · simp [hlen]
  intro k h1 _
  have hk : k < t := by simpa [hlen] using h1
  have hj : k / c < kq + 1 := (Nat.div_lt_iff_lt_mul hc).mpr (by omega)
  have hpk : kv M ps[k] = ∑ z ∈ range h, g ^ z * T (128 * (k / c) + (h * (k % c) + z)) := by
    have e := congrArg (fun l ↦ l[k]?) hps
    simp only [List.getElem?_map, List.getElem?_eq_getElem (by omega : k < ps.length),
      List.getElem?_range hk, Option.map_some, Option.some.injEq] at e
    rw [e]
    exact Finset.sum_congr rfl fun z _ ↦ by simp only [hTdef]; congr 3; omega
  have hkc : h * (k % c) + h ≤ 128 := by
    have := Nat.mod_lt k hc
    calc h * (k % c) + h = h * (k % c + 1) := by ring
      _ ≤ h * c := Nat.mul_le_mul_left _ this
      _ ≤ 128 := by rw [Nat.mul_comm]; exact hch
  obtain ⟨hre, him⟩ := hl (k / c) hj
  have hT' : ∀ z < 128, T (128 * (k / c) + z) = 0 ∨ T (128 * (k / c) + z) = 1 :=
    fun z hz ↦ hT _ (by nlinarith)
  have hd := digit_eq (T := fun z ↦ T (128 * (k / c) + z)) hT'
    (re := kv M (dsAt ds (k / c)).re) (im := kv M (dsAt ds (k / c)).im)
    (hre.trans (Finset.sum_congr rfl fun z _ ↦ by simp only [hTdef]; congr 3; omega))
    (him.trans (Finset.sum_congr rfl fun z _ ↦ by simp only [hTdef]; congr 3; omega)) hh hkc
  simp only [List.getElem_map, List.getElem_ofFn]
  rw [hpk, hd]
  simp only [Whir.posE2, Whir.e2Nat, dsAt, dif_pos hj, ← pow_mul]
  rfl
end Lvm6.QC
end ScopeLvm6QCPos
section ScopeLvm6QCRing
set_option autoImplicit false
namespace Lvm6.QC
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK
open Lvm6.Ring (frobenius8 ringPsi ringTarget ringMapWidth ringCoefficients ringWeight)
variable {c : Ctx} {M : Mem}
theorem foldl_range_succ {α : Type} (f : α → ℕ → α) (a : α) (n : ℕ) :
    (List.range (n + 1)).foldl f a = f ((List.range n).foldl f a) n := by
  rw [List.range_succ, List.foldl_append]
  rfl
theorem foldl_add_eq {F : Type} [AddCommMonoid F] : ∀ (a : F) (l : List F),
    l.foldl (· + ·) a = a + l.sum
  | a, [] => by simp
  | a, x :: l => by rw [List.foldl_cons, foldl_add_eq, List.sum_cons, add_assoc]
theorem dotF_eq_sum {F : Type} [Field F] (l r : List F) : dotF l r = (List.zipWith (· * ·) l r).sum := by
  rw [dotF, foldl_add_eq, zero_add]
theorem polyEvalF_cons {F : Type} [Field F] (x : F) (l : List F) (b : F) :
    polyEvalF (x :: l) b = polyEvalF l b * b + x := rfl
theorem dotF_powersFromF {F : Type} [Field F] (b : F) : ∀ (acc : F) (l : List F),
    dotF (powersFromF acc b l.length) l = acc * polyEvalF l b
  | acc, [] => by simp [dotF, powersFromF, polyEvalF]
  | acc, x :: xs => by
    have ih := dotF_powersFromF b (acc * b) xs
    rw [dotF_eq_sum] at ih ⊢
    rw [List.length_cons, powersFromF, List.zipWith_cons_cons, List.sum_cons, ih, polyEvalF_cons]
    ring
theorem dotF_powersF {F : Type} [Field F] (b : F) (l : List F) :
    dotF (powersF b l.length) l = polyEvalF l b := by
  rw [powersF, dotF_powersFromF, one_mul]
theorem map_polyEvalF' {F G : Type} [Field F] [Field G] (φ : F →+* G) (x : F) :
    ∀ l : List F, φ (polyEvalF l x) = polyEvalF (l.map φ) (φ x)
  | [] => by simp [polyEvalF]
  | a :: l => by
    rw [polyEvalF_cons, List.map_cons, polyEvalF_cons, map_add, map_mul, map_polyEvalF' φ x l]
theorem toE2_polyEvalF (l : List FE2) (x : FE2) :
    FE2.toE2 (polyEvalF l x) = polyEvalF (l.map FE2.toE2) (FE2.toE2 x) := by
  rw [show (FE2.toE2 : FE2 → E2) = ⇑FE2.ringEquivE2 from rfl]
  exact map_polyEvalF' FE2.ringEquivE2.toRingHom x l
theorem map_ev2 (l : List C2) : l.map (ev2 M) = (l.map (C2.val M)).map FE2.toE2 := by
  rw [List.map_map]
  rfl
def sqN (z v : C2) : ℕ → BM C2
  | 0 => pure v
  | n + 1 => sqN z v n >>= fun r ↦ g2Mul r r z
theorem hs_sqN {z : C2} (hz : z.val M = 0) (v : C2) : ∀ n,
    Hs c M (sqN z v n) fun r ↦ r.val M = (List.range n).foldl (fun x _ ↦ x * x) (v.val M)
  | 0 => hs_pure rfl
  | n + 1 => hs_bind (hs_sqN hz v n) fun r hr ↦ hs_mono (hs_g2Mul r r z) fun s hs ↦ by
    rw [hs, hz, add_zero, hr, foldl_range_succ]
theorem hs_frob {z : C2} (hz : z.val M = 0) (v : C2) (p : ℕ) :
    Hs c M (sqN z v (8 * p)) fun r ↦ r.val M = frobenius8 (v.val M) p :=
  hs_sqN hz v (8 * p)
def psiG (z : C2) : C2 → C2 → List C2 → BM (C2 × C2)
  | a1, a2, [] => pure (a1, a2)
  | a1, a2, gb :: gs => g2Mul gb a2 a1 >>= fun a1' ↦ g2Mul a2 a2 z >>= fun a2' ↦ psiG z a1' a2' gs
theorem hs_psiG {z : C2} (hz : z.val M = 0) : ∀ (a1 a2 : C2) (gs : List C2),
    Hs c M (psiG z a1 a2 gs) fun r ↦ (r.1.val M, r.2.val M) = (gs.map (C2.val M)).foldl
      (fun (acc : FE2 × FE2) gb ↦ (acc.1 + gb * acc.2, acc.2 * acc.2)) (a1.val M, a2.val M)
  | a1, a2, [] => hs_pure rfl
  | a1, a2, gb :: gs => hs_bind (hs_g2Mul gb a2 a1) fun a1' h1 ↦ hs_bind (hs_g2Mul a2 a2 z)
    fun a2' h2 ↦ hs_mono (hs_psiG hz a1' a2' gs) fun r hr ↦ by
      rw [hr, h1, h2, hz, add_zero, add_comm (gb.val M * a2.val M)]
      rfl
theorem hs_psi {z : C2} (hz : z.val M = 0) (gs : List C2) (s : C2) :
    Hs c M (psiG z z s gs >>= fun r ↦ pure r.1) fun r ↦
      r.val M = ringPsi (s.val M) (gs.map (C2.val M)) :=
  hs_bind (hs_psiG hz z s gs) fun r hr ↦ hs_pure (by
    have := congrArg Prod.fst hr
    simp only [hz] at this
    exact this)
def hornerG (z pt : C2) : List C2 → BM C2
  | [] => pure z
  | x :: xs => hornerG z pt xs >>= fun acc ↦ g2Mul acc pt x
theorem hs_hornerG {z : C2} (hz : z.val M = 0) (pt : C2) : ∀ l : List C2,
    Hs c M (hornerG z pt l) fun r ↦ r.val M = polyEvalF (l.map (C2.val M)) (pt.val M)
  | [] => hs_pure (by rw [hz]; rfl)
  | x :: xs => hs_bind (hs_hornerG hz pt xs) fun acc h ↦ hs_mono (hs_g2Mul acc pt x) fun r hr ↦ by
    rw [hr, h, List.map_cons, polyEvalF_cons]
def tgtLoop (z : C2) (fs imgs : List C2) : List ℕ → C2 → C2 → BM C2
  | [], a1, _ => pure a1
  | p :: ps, a1, a2 => sqN z a2 8 >>= fun zz ↦ hornerG z zz imgs >>= fun e ↦
      sqN z e (8 * p) >>= fun fe ↦ g2Mul (fs.getD p z) fe a1 >>= fun a1' ↦ tgtLoop z fs imgs ps a1' zz
theorem getD_val {z : C2} (hz : z.val M = 0) (fs : List C2) (p : ℕ) :
    (fs.map (C2.val M)).getD p 0 = (fs.getD p z).val M := by
  rw [← hz, List.getD_map]
theorem hs_tgtLoop {z : C2} (hz : z.val M = 0) (fs imgs : List C2) : ∀ (ps : List ℕ) (a1 a2 : C2),
    Hs c M (tgtLoop z fs imgs ps a1 a2) fun r ↦ r.val M = (ps.foldl (fun (acc : FE2 × FE2) p ↦
      let zz := frobenius8 acc.2 1
      (acc.1 + (fs.map (C2.val M)).getD p 0 * frobenius8 (polyEvalF (imgs.map (C2.val M)) zz) p, zz))
        (a1.val M, a2.val M)).1
  | [], a1, _ => hs_pure rfl
  | p :: ps, a1, a2 => hs_bind (hs_frob hz a2 1) fun zz hzz ↦ hs_bind (hs_hornerG hz zz imgs)
    fun e he ↦ hs_bind (hs_frob hz e p) fun fe hfe ↦ hs_bind (hs_g2Mul (fs.getD p z) fe a1)
    fun a1' h1 ↦ hs_mono (hs_tgtLoop hz fs imgs ps a1' zz) fun r hr ↦ by
      rw [hr, h1, hfe, he, hzz, ← getD_val hz, List.foldl_cons, add_comm]
def tgtG (z x : C2) (sv fs gs : List C2) : BM C2 :=
  mapB (fun s ↦ psiG z z s gs >>= fun r ↦ pure r.1) sv >>= fun imgs ↦
    tgtLoop z fs imgs [7, 6, 5, 4, 3, 2, 1, 0] z x
theorem hs_tgtG {z x : C2} (hz : z.val M = 0) (hx : x.val M = FE2.ofK FK.x) (sv fs gs : List C2) :
    Hs c M (tgtG z x sv fs gs) fun r ↦ r.val M =
      ringTarget (FE2.ofK FK.x) (sv.map (C2.val M)) (fs.map (C2.val M)) (gs.map (C2.val M)) :=
  hs_bind (hs_mapB _ (fun s ↦ ringPsi (s.val M) (gs.map (C2.val M))) (hs_psi hz gs) sv)
    fun imgs himgs ↦ hs_mono (hs_tgtLoop hz fs imgs _ z x) fun r hr ↦ by
      rw [hr, himgs, hz, hx, ringTarget, List.map_map]
      rfl
def coefG (z : C2) : List C2 → List C2 → List C2 → BM (List C2 × List C2)
  | a1, a2, [] => pure (a1, a2)
  | a1, a2, fp :: fs => mapB (fun gb ↦ g2Mul fp gb z) a2 >>= fun prods ↦
      mapB (fun gb ↦ sqN z gb (8 * 1)) a2 >>= fun a2' ↦ coefG z (a1 ++ prods) a2' fs
theorem hs_coefG {z : C2} (hz : z.val M = 0) : ∀ (fs a1 a2 : List C2),
    Hs c M (coefG z a1 a2 fs) fun r ↦ (r.1.map (C2.val M), r.2.map (C2.val M)) =
      (fs.map (C2.val M)).foldl (fun (acc : List FE2 × List FE2) fp ↦
        (acc.1 ++ acc.2.map (fp * ·), acc.2.map (frobenius8 · 1))) (a1.map (C2.val M), a2.map (C2.val M)) := by
  intro fs
  induction fs with
  | nil => intro a1 a2; exact hs_pure rfl
  | cons fp fs ih =>
    intro a1 a2
    show Hs c M (mapB (fun gb ↦ g2Mul fp gb z) a2 >>= fun prods ↦
      mapB (fun gb ↦ sqN z gb (8 * 1)) a2 >>= fun a2' ↦ coefG z (a1 ++ prods) a2' fs) _
    have hm : ∀ gb : C2, Hs c M (g2Mul fp gb z) fun r ↦ r.val M = fp.val M * gb.val M := fun gb ↦
      hs_mono (hs_g2Mul fp gb z) fun r hr ↦ by rw [hr, hz, add_zero]
    refine hs_bind (hs_mapB (fun gb ↦ g2Mul fp gb z) (fun gb ↦ fp.val M * gb.val M) hm a2)
      fun prods hp ↦ ?_
    refine hs_bind (hs_mapB (fun gb ↦ sqN z gb (8 * 1)) (fun gb ↦ frobenius8 (gb.val M) 1)
      (fun gb ↦ hs_frob hz gb 1) a2) fun a2' h2 ↦ ?_
    refine hs_mono (ih (a1 ++ prods) a2') fun r hr ↦ ?_
    rw [hr, List.map_cons, List.foldl_cons, List.map_append, hp, h2]
    simp only [List.map_map, Function.comp_def]
def prodG (z : C2) : C2 → List (C2 × C2) → BM C2
  | pr, [] => pure pr
  | pr, (a, b) :: ps => g2One a >>= fun a1 ↦ g2Add a1 b >>= fun t ↦ g2Mul pr t z >>= fun pr' ↦
      prodG z pr' ps
theorem hs_prodG {z : C2} (hz : z.val M = 0) : ∀ (pr : C2) (ps : List (C2 × C2)),
    Hs c M (prodG z pr ps) fun r ↦ r.val M = (ps.map fun p ↦ (p.1.val M, p.2.val M)).foldl
      (fun product (p : FE2 × FE2) ↦ product * (1 + p.1 + p.2)) (pr.val M)
  | pr, [] => hs_pure rfl
  | pr, (a, b) :: ps => hs_bind (hs_g2One a) fun a1 h1 ↦ hs_bind (hs_g2Add a1 b) fun t ht ↦
    hs_bind (hs_g2Mul pr t z) fun pr' hp ↦ hs_mono (hs_prodG hz pr' ps) fun r hr ↦ by
      rw [hr, hp, ht, h1, hz, add_zero]
      rfl
def wG (z : C2) (r' : List C2) : C2 → List C2 → List C2 → BM C2
  | a1, _, [] => pure a1
  | a1, a2, cc :: cs => prodG z cc (List.zip a2 r') >>= fun pr ↦ g2Add a1 pr >>= fun a1' ↦
      mapB (fun v ↦ g2Mul v v z) a2 >>= fun a2' ↦ wG z r' a1' a2' cs
theorem hs_wG {z : C2} (hz : z.val M = 0) (r' : List C2) : ∀ (a1 : C2) (a2 cs : List C2),
    Hs c M (wG z r' a1 a2 cs) fun r ↦ r.val M = ((cs.map (C2.val M)).foldl
      (fun (acc : FE2 × List FE2) cc ↦
        let product := (List.zip acc.2 (r'.map (C2.val M))).foldl
          (fun product (p : FE2 × FE2) ↦ product * (1 + p.1 + p.2)) cc
        (acc.1 + product, acc.2.map fun value ↦ value * value)) (a1.val M, a2.map (C2.val M))).1
  | a1, _, [] => hs_pure rfl
  | a1, a2, cc :: cs => hs_bind (hs_prodG hz cc (List.zip a2 r')) fun pr hp ↦
    hs_bind (hs_g2Add a1 pr) fun a1' h1 ↦ hs_bind (hs_mapB _ (fun v ↦ v.val M * v.val M)
      (fun v ↦ hs_mono (hs_g2Mul v v z) fun r hr ↦ by rw [hr, hz, add_zero]) a2) fun a2' h2 ↦
      hs_mono (hs_wG hz r' a1' a2' cs) fun r hr ↦ by
        rw [hr, h1, hp, h2, List.map_cons, List.foldl_cons, List.zip_map, List.map_map]
        rfl
def ringWeightGen (r r' f g : List C2) (_gate : Cell) : BM C2 :=
  g2Zero default >>= fun z ↦ coefG z [] g f >>= fun cg ↦ wG z r' z r cg.1
theorem ringWeightHar : RingWeightStmt ringWeightGen := by
  intro c M r r' f g gate _
  refine hsA_of_hs (hs_bind (hs_g2Zero default) fun z hz ↦ hs_bind (hs_coefG hz f [] g) fun cg hcg ↦
    hs_mono (hs_wG hz r' z r cg.1) fun o ho ↦ ?_)
  have hc : cg.1.map (C2.val M) = ringCoefficients (f.map (C2.val M)) (g.map (C2.val M)) := by
    have := congrArg Prod.fst hcg
    exact this
  rw [ev2, ho, hz, map_ev2, map_ev2, map_ev2, map_ev2, ← Ring.toE2_ringCoefficients, ← hc,
    ← Ring.toE2_ringWeight]
  rfl
end Lvm6.QC
end ScopeLvm6QCRing
section ScopeLvm6VTwX
set_option autoImplicit false
namespace Lvm6.V
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
section Gen
variable {F : Type} [Field F] [Algebra K F]
def eqSp (ρ : List F) (lo hi : Array F) (i : ℕ) : F :=
  if 6 ≤ ρ.length ∧ i < 2 ^ ρ.length then lo.getD (i % 64) 0 * hi.getD (i / 64) 0 else eqAtF ρ i
def contShiftFast (rows : List ℕ) (ρ ρ' : List F) : F :=
  let lo := eqKernelAF (ρ.take 6)
  let hi := eqKernelAF (ρ.drop 6)
  let lo' := eqKernelAF (ρ'.take 6)
  let hi' := eqKernelAF (ρ'.drop 6)
  sumF (rows.map fun i => eqSp ρ lo hi i * eqSp ρ' lo' hi' (i - 1))
end Gen
section Map
variable {F F' : Type} [Field F] [Field F'] (φ : F →+* F')
end Map
end Lvm6.V
end ScopeLvm6VTwX
section ScopeLvm6KMultiSponge
set_option autoImplicit false
namespace Lvm6.KB
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (laneWord inState lane_inState laneWord_inState roundsFrom sbit)
open Lvm.E2V Lvm6.K Lvm6.KPack Lvm6.QK
open Lvm6 (Item rep rnd Op Follows opsOf opsOf_append)
open Lvm.ASM (εS)
open Finset
open scoped ENNReal
section EndB
variable (h : ℕ)
def sliceMleFB (col : ℕ → K) (a : List E2) (o z : ℕ) : E2 :=
  ∑ x ∈ range (2 ^ h), eqAtF a x * bitF ((col (x + 2 ^ h * o)).toBitVec.getLsbD z)
def GinFB (col : ℕ → K) (claim : KClaim E2) (m x : ℕ) : E2 :=
  ∑ j ∈ range 1600, claim.weights.getD j 0 *
    bitF ((col (x + 2 ^ h * (25 * m + j / 64))).toBitVec.getLsbD (j % 64))
theorem GinFB_eq (col : ℕ → K) (claim : KClaim E2) (m x : ℕ) :
    GinFB h col claim m x = ∑ l ∈ range 25, ∑ z ∈ range 64, claim.weights.getD (64 * l + z) 0 *
      bitF ((col (x + 2 ^ h * (25 * m + l))).toBitVec.getLsbD z) := by
  rw [GinFB, show 1600 = 25 * 64 from rfl, sum_range_mulK 25 64]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun z hz ↦ ?_
  have hz' := Finset.mem_range.1 hz
  rw [show (64 * l + z) / 64 = l by omega, show (64 * l + z) % 64 = z by omega]
end EndB
section CallerB
variable (h nt : ℕ) (col : ℕ → K) (Y : ℕ → ℕ → K)
end CallerB
variable {β : Type} {C : List Ev → Set β} [Finite β]
section FollowB
variable (L : List V.Lev)
end FollowB
end Lvm6.KB
end ScopeLvm6KMultiSponge
end
section
section ScopeLvm6XNode
namespace Lvm6.X
open RecursionFast Lvm Lvm.X
  def colB6 : ℕ := 67108864
  def tB6 : ℕ := 70057984
  def oW6 : ℕ := 232
  def oP6 : ℕ := 233
  def oN6 : ℕ := 234
  def oC6 : ℕ := 235
def emit6IR (w : Word) : XIR := .seq (.blk [.const oW6 w]) (.out oW6)
theorem wf_emit6IR (w : Word) : WF (emit6IR w) := by
  simp +decide [emit6IR, WF, Prim.dst, oW6]
theorem emit6IR_sem (I : Array Word) (s : St) (hM : Inv s.M) (w : Word) :
    (semXIR I (emit6IR w) s).o.toList = s.o.toList ++ [w] ∧
    (∀ y, y ≠ oW6 → rd (semXIR I (emit6IR w) s).M y = rd s.M y) := by
  have hs := hM.1
  simp only [regs] at hs
  refine ⟨?_, fun y hy => ?_⟩
  · simp only [emit6IR, semXIR, runPrims, List.foldl, Prim.run, Array.toList_push]
    rw [rd_set_self (by simp only [oW6]; (clear * - s hs; omega))]
  · simp only [emit6IR, semXIR, runPrims, List.foldl, Prim.run]
    exact rd_set_ne (Ne.symm hy)
def tcp6Body : XIR := .seq (.input oW6 oP6) (.seq (.out oW6) (.blk [.op .add oP6 oP6 cOne]))
def tcp6IR (a n : ℕ) : XIR :=
  .seq (.blk [.const oP6 (toWord a), .const oN6 (toWord n)]) (.loopK oC6 oN6 (toWord n) tcp6Body)
theorem wf_tcp6IR (a n : ℕ) : WF (tcp6IR a n) := by
  simp +decide [tcp6IR, tcp6Body, WF, Writes, Prim.dst, oW6, oP6, oN6, oC6, cTmp, regs]
theorem tcp6Body_sem (I : Array Word) (s : St) (hM : Inv s.M) {p : ℕ} (hp : rd s.M oP6 = toWord p)
    (hp2 : p < 2 ^ 64) :
    (semXIR I tcp6Body s).o.toList = s.o.toList ++ [I.getD p 0] ∧
    rd (semXIR I tcp6Body s).M oP6 = toWord (p + 1) ∧
    (∀ y, y ≠ oW6 → y ≠ oP6 → rd (semXIR I tcp6Body s).M y = rd s.M y) ∧
    (semXIR I tcp6Body s).M.size = s.M.size := by
  have hs := hM.1
  have h1 : rd s.M cOne = 1 := hM.2 0 (by decide)
  simp only [regs] at hs
  simp only [tcp6Body, semXIR, runPrims, List.foldl, Prim.run, Array.toList_push]
  refine ⟨?_, ?_, fun y h1 h2 => ?_, by simp⟩
  · rw [rd_set_self (by simp only [oW6]; (clear * - s p hs; omega)), hp, toNat_toWord hp2]
  · simp (disch := first | decide | omega | exact Nat.lt_of_lt_of_le (m := 256) (by decide) (by assumption) | (simp only [size_set]; exact Nat.lt_of_lt_of_le (m := 256) (by decide) (by assumption))) only [rd_set_self, rd_set_ne]
    rw [hp, h1]
    exact add_one_toWord p
  · rw [rd_set_ne (Ne.symm h2), rd_set_ne (Ne.symm h1)]
theorem tcp6IR_sem (I : Array Word) (s : St) (hM : Inv s.M) {a n : ℕ} (h : a + n < 2 ^ 64) :
    (semXIR I (tcp6IR a n) s).o.toList = s.o.toList ++ (List.range n).map (fun j => I.getD (a + j) 0) ∧
    (∀ y, y ≠ oW6 → y ≠ oP6 → y ≠ oN6 → y ≠ oC6 → y ≠ cTmp → rd (semXIR I (tcp6IR a n) s).M y = rd s.M y) ∧
    Inv (semXIR I (tcp6IR a n) s).M ∧ (semXIR I (tcp6IR a n) s).M.size = s.M.size := by
  have hs := hM.1
  simp only [regs] at hs
  have hwf := wf_tcp6IR a n
  have hM1 : Inv (semXIR I (.blk [.const oP6 (toWord a), .const oN6 (toWord n)]) s).M := inv_sem I hwf.1 hM
  have p1 : rd (semXIR I (.blk [.const oP6 (toWord a), .const oN6 (toWord n)]) s).M oP6 = toWord a := by
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | omega | exact Nat.lt_of_lt_of_le (m := 256) (by decide) (by assumption) | (simp only [size_set]; exact Nat.lt_of_lt_of_le (m := 256) (by decide) (by assumption))) only [rd_set_self, rd_set_ne]
  have n1 : rd (semXIR I (.blk [.const oP6 (toWord a), .const oN6 (toWord n)]) s).M oN6 = toWord n := by
    simp only [semXIR, runPrims, List.foldl, Prim.run]
    simp (disch := first | decide | omega | exact Nat.lt_of_lt_of_le (m := 256) (by decide) (by assumption) | (simp only [size_set]; exact Nat.lt_of_lt_of_le (m := 256) (by decide) (by assumption))) only [rd_set_self, rd_set_ne]
  have f1 : ∀ y, y ≠ oP6 → y ≠ oN6 →
      rd (semXIR I (.blk [.const oP6 (toWord a), .const oN6 (toWord n)]) s).M y = rd s.M y :=
    fun y a b => rd_runPrims_of_not_writes (by
      simp only [List.mem_cons, List.mem_nil_iff, or_false]
      rintro q (rfl | rfl)
      · exact Ne.symm a
      · exact Ne.symm b) _
  have z1 := size_sem I (.blk [.const oP6 (toWord a), .const oN6 (toWord n)]) s
  have o1 : (semXIR I (.blk [.const oP6 (toWord a), .const oN6 (toWord n)]) s).o = s.o := rfl
  rw [tcp6IR, semXIR_seq]
  generalize semXIR I (.blk [.const oP6 (toWord a), .const oN6 (toWord n)]) s = s1 at hM1 p1 n1 f1 z1 o1
  let Q : ℕ → St → Prop := fun j t => Inv t.M ∧ rd t.M oP6 = toWord (a + j) ∧
    (∀ y, y ≠ oW6 → y ≠ oP6 → y ≠ oN6 → y ≠ oC6 → y ≠ cTmp → rd t.M y = rd s.M y) ∧ t.M.size = s.M.size
  have h0 : Q 0 ⟨entryK oC6 oN6 (toWord n) s1.M, s1.o⟩ := by
    dsimp only [Q]
    refine ⟨inv_of_frame hM1 (size_entryK oC6 oN6 (toWord n) s1.M) fun i hi => entryK_frame _ (by simp only [oC6]; (clear * - i s a n s1 hi; omega))
        (by simp only [cTmp]; (clear * - i s a n s1 hi; omega)), ?_, fun y a b c d e => ?_, by rw [size_entryK, z1]⟩
    · rw [entryK_frame _ (by decide) (by decide), p1, Nat.add_zero]
    · rw [entryK_frame _ (Ne.symm d) (Ne.symm e), f1 y b c]
  have hf : ∀ j t, j < n → Q j t → (semXIR I tcp6Body t).o.toList = t.o.toList ++ [I.getD (a + j) 0] ∧
      Q (j + 1) (decS oC6 (semXIR I tcp6Body t)) := by
    intro j t hj ⟨q1, q2, q3, q4⟩
    obtain ⟨b1, b2, b3, b4⟩ := tcp6Body_sem I t q1 q2 (by (clear * - a j s n h s1 t hj; omega))
    refine ⟨b1, inv_of_frame (inv_sem I hwf.2.2.2.2 q1) (size_decS ..) fun i hi =>
      rd_decS (by simp only [oC6]; (clear * - i I s a n s1 j t hi; omega)) _, by rw [rd_decS (by decide), b2, Nat.add_assoc],
      fun y a b c d e => by rw [rd_decS (Ne.symm d), b3 y a b, q3 y a b c d e], by rw [size_decS, b4, q4]⟩
  obtain ⟨l1, l2⟩ := loopK_emit I (b := tcp6Body) Q (fun j => [I.getD (a + j) 0]) s1 hM1 (by decide)
    (by decide) (by decide) (by (clear * - n s a h s1; omega)) n1 h0 hf
  refine ⟨?_, l2.2.2.1, l2.1, l2.2.2.2⟩
  rw [l1, o1, flatMap_single]
theorem sigOf_congr {W W' : ℕ → Word} {b b' : ℕ} (h : ∀ j < 597, W (b + j) = W' (b' + j)) :
    sigOf W b = sigOf W' b' := by
  have hw : ∀ o, o + 4 ≤ 597 → wsAt W (b + o) 4 = wsAt W' (b' + o) 4 := fun o ho => by
    simp only [wsAt]
    exact List.map_congr_left fun j hj => by
      have := List.mem_range.mp hj
      rw [Nat.add_assoc, Nat.add_assoc, h _ (by omega)]
  have h0 : W b = W' b' := by simpa using h 0 (by norm_num)
  have hl : wotsLen = 133 := rfl
  have hp : sigHeight = 16 := rfl
  have e1 : (List.range wotsLen).map (fun e => digW (wsAt W (b + 1 + 4 * e) 4)) =
      (List.range wotsLen).map (fun e => digW (wsAt W' (b' + 1 + 4 * e) 4)) :=
    List.map_congr_left fun e he => by
      have := List.mem_range.mp he
      rw [show b + 1 + 4 * e = b + (1 + 4 * e) by ring, show b' + 1 + 4 * e = b' + (1 + 4 * e) by ring,
        hw _ (by omega)]
  have e2 : (List.range sigHeight).map (fun e => digW (wsAt W (b + 1 + 4 * wotsLen + 4 * e) 4)) =
      (List.range sigHeight).map (fun e => digW (wsAt W' (b' + 1 + 4 * wotsLen + 4 * e) 4)) :=
    List.map_congr_left fun e he => by
      have := List.mem_range.mp he
      rw [show b + 1 + 4 * wotsLen + 4 * e = b + (1 + 4 * wotsLen + 4 * e) by ring,
        show b' + 1 + 4 * wotsLen + 4 * e = b' + (1 + 4 * wotsLen + 4 * e) by ring, hw _ (by omega)]
  unfold sigOf
  rw [h0, e1, e2]
end Lvm6.X
end ScopeLvm6XNode
section ScopeLvm6WhirSL
namespace Lvm6.Whir
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound VerifierProgram Finset
  LeanVM.Protocol.Whir.AffineCombiner LeanVM.Protocol.EndToEnd.Front
open scoped ENNReal
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
theorem finT_escape_le {n : ℕ} (Fv : FinIface F n) (T A : ℕ) (P : Tup F 0) (f : Wd F n 0) :
    grpTE F T Fv.kq (fun u ↦ ¬ PosOK Fv A P f u) ≤ eFinT Fv T A := by
  classical
  rw [grpTE_eq, eFinT]
  refine mul_le_mul' le_rfl ?_
  have hq : (Fintype.card F : ℝ≥0∞) ^ (Fv.kq + 1) ≠ 0 := pow_ne_zero _ (card_pos_ne F)
  have hqt : (Fintype.card F : ℝ≥0∞) ^ (Fv.kq + 1) ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
  calc _ ≤ (Fintype.card F : ℝ≥0∞) ^ (Fv.kq + 1) * (((A - 1 : ℕ) : ℝ≥0∞) / n) ^ Fv.t /
        (Fintype.card F : ℝ≥0∞) ^ (Fv.kq + 1) := by
        gcongr
        exact card_posBad_le Fv A P f
    _ = _ := by rw [mul_comm]; exact ENNReal.mul_div_cancel_right hq hqt
section Lv
variable {WI : WtIface F}
structure MidLvS (F : Type) [Field F] [Fintype F] [DecidableEq F] (WI : WtIface F)
    (n ℓ n' ℓ' : ℕ) where
  L : TailIface F n n' (0 + ℓ')
  Tf : ℕ
  TO : ℕ
  TQ : ℕ
  TLam : ℕ
  nBind : ℕ
  rowBind : List (List K) → List F
  ht : ℕ
  wd : ℕ
  i : ℕ
  t₀ : ℕ
  par : ℕ → RoundPar
  A' : ℕ
  vals : List (Rnd F) → List F → (Fin L.t → Fin n) → List (List K) → Fin L.t → F
  wGlue : WI.Wt 0 → TailOut2 F L.ko L.t n → WI.Wt (0 + ℓ')
  word : List (ℕ × ℕ × Word) → Wd F n (0 + ℓ)
  WOK : WI.Wt (0 + ℓ) → Prop
structure FinLvS (F : Type) [Field F] [Fintype F] [DecidableEq F] (WI : WtIface F) (n ℓ : ℕ) where
  Fv : FinIface F n
  Tf : ℕ
  Tq : ℕ
  i : ℕ
  t₀ : ℕ
  par : ℕ → RoundPar
  fv : List (Rnd F) → (Fin Fv.t → Fin n) → List (List K) → Fin Fv.t → F
  chk : WI.Wt 0 → F → List F → VerifierProgram Bool
  word : List (ℕ × ℕ × Word) → Wd F n (0 + ℓ)
  WOK : WI.Wt (0 + ℓ) → Prop
inductive LadS (F : Type) [Field F] [Fintype F] [DecidableEq F] (WI : WtIface F) :
    ℕ → ℕ → Type 1 where
  | fin {n ℓ : ℕ} (V : FinLvS F WI n ℓ) : LadS F WI n ℓ
  | mid {n ℓ n' ℓ' : ℕ} (M : MidLvS F WI n ℓ n' ℓ') (rest : LadS F WI n' ℓ') : LadS F WI n ℓ
namespace LadS
variable {n ℓ : ℕ}
def dom : LadS F WI n ℓ → (Fin n ↪ F)
  | .fin V => V.Fv.dom
  | .mid M _ => M.L.dom
def d : LadS F WI n ℓ → ℕ
  | .fin V => V.Fv.d
  | .mid M _ => M.L.d
def i : LadS F WI n ℓ → ℕ
  | .fin V => V.i
  | .mid M _ => M.i
def word : LadS F WI n ℓ → List (ℕ × ℕ × Word) → Wd F n (0 + ℓ)
  | .fin V => V.word
  | .mid M _ => M.word
def WOK : LadS F WI n ℓ → WI.Wt (0 + ℓ) → Prop
  | .fin V => V.WOK
  | .mid M _ => M.WOK
end LadS
end Lv
section Hyp
variable {WI : WtIface F} (εmax : ℝ≥0∞)
structure MidOKS {n ℓ n' ℓ' : ℕ} (M : MidLvS F WI n ℓ n' ℓ') (a i' : ℕ) (dom' : Fin n' ↪ F)
    (d' : ℕ) (WOK' : WI.Wt (0 + ℓ') → Prop) : Prop where
  hTf : M.Tf ≤ 2 ^ 64
  hTO : M.TO ≤ 2 ^ 64
  hTQ : M.TQ ≤ 2 ^ 64
  hTLam : M.TLam ≤ 2 ^ 64
  hpar : ∀ s, M.t₀ ≤ s → s < M.t₀ + ℓ → RoundOK (Fintype.card F) n M.L.d (M.par s)
  he : ∀ s, M.t₀ ≤ s → s < M.t₀ + ℓ → eRoundT F M.Tf (M.par s) < 1
  heT : ∀ s, M.t₀ ≤ s → s < M.t₀ + ℓ → eRoundT F M.Tf (M.par s) ≤ εmax
  hchain : ∀ s, M.t₀ ≤ s → s + 1 < M.t₀ + ℓ → (M.par s).A ≤ (M.par (s + 1)).A - 1
  ha : 0 < ℓ → a ≤ (M.par M.t₀).A - 1
  hstab : ∀ cs c, cs.length = M.i + 1 → M.word (cs ++ [c]) = M.word cs
  hread : ∀ rs h, (commits h).length = M.i + 2 → ∀ ps rows,
    answer h M.i (List.ofFn fun k ↦ (ps k : ℕ)) = some rows → ∀ hi,
      M.vals rs hi ps rows = fun k ↦ foldsQ M.L.dom ℓ rs (M.word (commits h)) lane0 (ps k) -
        (M.L.hp hi lane0).eval (M.L.dom (ps k))
  hgap : n' * M.L.d' < M.A' * M.A'
  heO : eOod2T M.L M.TO (jl n' M.A' M.L.d') < 1
  heOT : eOod2T M.L M.TO (jl n' M.A' M.L.d') ≤ εmax
  heP : ePosT M.L M.TQ (aOut (fun s ↦ (M.par s).A) a M.t₀ ℓ) < 1
  hePT : ePosT M.L M.TQ (aOut (fun s ↦ (M.par s).A) a M.t₀ ℓ) ≤ εmax
  heL : eLamT M.L M.TLam (jl n' M.A' M.L.d') < 1
  heLT : eLamT M.L M.TLam (jl n' M.A' M.L.d') ≤ εmax
  hi' : i' = M.i + 1
  hdom' : dom' = M.L.dom'
  hd' : d' = M.L.d'
  hWH : ∀ w, M.WOK w → ∀ rs hi, WI.den (wFolds WI ℓ rs w) (M.L.hp hi) = 0
  hglue : ∀ w, M.WOK w → ∀ rs (o : TailOut2 F M.L.ko M.L.t n), WOK' (M.wGlue (wFolds WI ℓ rs w) o)
  den_wGlue : ∀ w, M.WOK w → ∀ rs (o : TailOut2 F M.L.ko M.L.t n),
    WI.den (M.wGlue (wFolds WI ℓ rs w) o) = glued2 M.L (WI.den (wFolds WI ℓ rs w)) o.z o.z' o.lam o.ps
structure FinOKS {n ℓ : ℕ} (V : FinLvS F WI n ℓ) (a : ℕ) : Prop where
  hTf : V.Tf ≤ 2 ^ 64
  hTq : V.Tq ≤ 2 ^ 64
  hpar : ∀ s, V.t₀ ≤ s → s < V.t₀ + ℓ → RoundOK (Fintype.card F) n V.Fv.d (V.par s)
  he : ∀ s, V.t₀ ≤ s → s < V.t₀ + ℓ → eRoundT F V.Tf (V.par s) < 1
  heT : ∀ s, V.t₀ ≤ s → s < V.t₀ + ℓ → eRoundT F V.Tf (V.par s) ≤ εmax
  hchain : ∀ s, V.t₀ ≤ s → s + 1 < V.t₀ + ℓ → (V.par s).A ≤ (V.par (s + 1)).A - 1
  ha : 0 < ℓ → a ≤ (V.par V.t₀).A - 1
  hread : ∀ h, (commits h).length = V.i + 1 → ∀ rs ps rows,
    answer h V.i (List.ofFn fun k ↦ (ps k : ℕ)) = some rows →
      V.fv rs ps rows = fun k ↦ foldsQ V.Fv.dom ℓ rs (V.word (commits h)) lane0 (ps k)
  hchk : ∀ w σ, V.WOK w → ∀ rs s, Nonempty (Spec (V.chk (wFolds WI ℓ rs w)
    (foldsC ℓ rs σ) s) (fun _ ↦ WI.den (wFolds WI ℓ rs w) (V.Fv.fpoly s) ≠ foldsC ℓ rs σ)
    (fun b _ ↦ b = false) εmax 0 0)
  heF : eFinT V.Fv V.Tq (aOut (fun s ↦ (V.par s).A) a V.t₀ ℓ) < 1
  heFT : eFinT V.Fv V.Tq (aOut (fun s ↦ (V.par s).A) a V.t₀ ℓ) ≤ εmax
def LadOKS : {n ℓ : ℕ} → LadS F WI n ℓ → ℕ → Prop
  | _, _, .fin V, a => FinOKS εmax V a
  | _, _, .mid M rest, a => MidOKS εmax M a rest.i rest.dom rest.d rest.WOK ∧ LadOKS rest M.A'
end Hyp
section Sem
variable (WI : WtIface F) (I : ChalIfaceT F)
def OpenSemS : {n ℓ : ℕ} → LadS F WI n ℓ → WI.Wt (0 + ℓ) → F → ℕ → List (ℕ × ℕ × Word) → List Ev → Prop
  | _, ℓ, .fin V, w, σ, a, cs, l =>
    ∃ rs l₁ l₂, l = l₁ ++ l₂ ∧ (roundsPT I V.Tf ℓ).after l₁ = some (.ret rs) ∧
      GoodRs V.Fv.dom (fun t ↦ (V.par t).A) V.Fv.d ℓ V.t₀ rs (V.word (cs.take (V.i + 1))) (WI.den w) σ ∧
      ∃ s l₃ l₄, l₂ = l₃ ++ l₄ ∧ (readFs I.toChalIface V.Fv.nf).after l₃ = some (.ret s) ∧
        aOut (fun t ↦ (V.par t).A) a V.t₀ ℓ ≤ (agree V.Fv.dom (V.Fv.fpoly s)
          (foldsQ V.Fv.dom ℓ rs (V.word (cs.take (V.i + 1))))).card ∧
        (V.WOK w → WI.den (wFolds WI ℓ rs w) (V.Fv.fpoly s) = foldsC ℓ rs σ)
  | _, ℓ, .mid M rest, w, σ, a, cs, l =>
    ∃ rs l₁ l₂, l = l₁ ++ l₂ ∧ (roundsPT I M.Tf ℓ).after l₁ = some (.ret rs) ∧
      GoodRs M.L.dom (fun t ↦ (M.par t).A) M.L.d ℓ M.t₀ rs (M.word (cs.take (M.i + 1))) (WI.den w) σ ∧
      ∃ o l₃ l₄, l₂ = l₃ ++ l₄ ∧ (tailP2 M.L I M.ht M.wd M.i M.TO M.TQ M.TLam M.nBind M.rowBind (M.vals rs)).after l₃ = some (.ret o) ∧
        TailFacts2 M.L (foldsQ M.L.dom ℓ rs (M.word (cs.take (M.i + 1)))) (rest.word (cs.take (M.i + 2)))
          (WI.den (wFolds WI ℓ rs w)) (foldsC ℓ rs σ) (aOut (fun t ↦ (M.par t).A) a M.t₀ ℓ) M.A' o ∧
        OpenSemS rest (M.wGlue (wFolds WI ℓ rs w) o) (gluedCSum (foldsC ℓ rs σ) o.y o.y' o.lam o.cSum) M.A' cs l₄
def finPS {n : ℕ} (Fv : FinIface F n) (Tf Tq i ℓ : ℕ)
    (fv : List (Rnd F) → (Fin Fv.t → Fin n) → List (List K) → Fin Fv.t → F)
    (chk : WI.Wt 0 → F → List F → VerifierProgram Bool) (w : WI.Wt (0 + ℓ)) (σ : F) :
    VerifierProgram Bool :=
  roundsPT I Tf ℓ >>= fun rs ↦ readFs I.toChalIface Fv.nf >>= fun s ↦ I.sep >>= fun _ ↦ I.grpT Tq Fv.kq >>= fun qv ↦
  queryOpenings i (List.ofFn fun k ↦ (fPos Fv qv k : ℕ)) >>= fun rows ↦
  if ∀ k, fv rs (fPos Fv qv) rows k = (Fv.fpoly s lane0).eval (Fv.dom (fPos Fv qv k)) then
    chk (wFolds WI ℓ rs w) (foldsC ℓ rs σ) s
  else VerifierProgram.fail
def ladPS : {n ℓ : ℕ} → LadS F WI n ℓ → WI.Wt (0 + ℓ) → F → VerifierProgram Bool
  | _, _, .fin V, w, σ => finPS WI I V.Fv V.Tf V.Tq V.i _ V.fv V.chk w σ
  | _, ℓ, .mid M rest, w, σ =>
    roundsPT I M.Tf ℓ >>= fun rs ↦ tailP2 M.L I M.ht M.wd M.i M.TO M.TQ M.TLam M.nBind M.rowBind (M.vals rs) >>= fun o ↦
      ladPS rest (M.wGlue (wFolds WI ℓ rs w) o) (gluedCSum (foldsC ℓ rs σ) o.y o.y' o.lam o.cSum)
variable {WI I} {εmax : ℝ≥0∞}
noncomputable def finSpecS {n : ℕ} (Fv : FinIface F n) (Tf Tq i ℓ t₀ : ℕ) (hTf : Tf ≤ 2 ^ 64) (hTq : Tq ≤ 2 ^ 64)
    (par : ℕ → RoundPar)
    (hpar : ∀ s, t₀ ≤ s → s < t₀ + ℓ → RoundOK (Fintype.card F) n Fv.d (par s))
    (he : ∀ s, t₀ ≤ s → s < t₀ + ℓ → eRoundT F Tf (par s) < 1)
    (heT : ∀ s, t₀ ≤ s → s < t₀ + ℓ → eRoundT F Tf (par s) ≤ εmax)
    (hchain : ∀ s, t₀ ≤ s → s + 1 < t₀ + ℓ → (par s).A ≤ (par (s + 1)).A - 1)
    (fv : List (Rnd F) → (Fin Fv.t → Fin n) → List (List K) → Fin Fv.t → F)
    (chk : WI.Wt 0 → F → List F → VerifierProgram Bool)
    (word : List (ℕ × ℕ × Word) → Wd F n (0 + ℓ))
    (hread : ∀ h, (commits h).length = i + 1 → ∀ rs ps rows,
      answer h i (List.ofFn fun k ↦ (ps k : ℕ)) = some rows →
        fv rs ps rows = fun k ↦ foldsQ Fv.dom ℓ rs (word (commits h)) lane0 (ps k))
    (w : WI.Wt (0 + ℓ)) (σ : F) (a : ℕ) (ha : 0 < ℓ → a ≤ (par t₀).A - 1)
    (hchk : ∀ rs s, Nonempty (Spec (chk (wFolds WI ℓ rs w) (foldsC ℓ rs σ) s)
      (fun _ ↦ WI.den (wFolds WI ℓ rs w) (Fv.fpoly s) ≠ foldsC ℓ rs σ) (fun b _ ↦ b = false)
      εmax 0 0))
    (heF : eFinT Fv Tq (aOut (fun s ↦ (par s).A) a t₀ ℓ) < 1)
    (heFT : eFinT Fv Tq (aOut (fun s ↦ (par s).A) a t₀ ℓ) ≤ εmax) :
    Spec (finPS WI I Fv Tf Tq i ℓ fv chk w σ)
      (fun h ↦ (commits h).length = i + 1 ∧
        TViol Fv.dom (word (commits h)) (WI.den w) σ a Fv.d (fun _ ↦ True))
      (fun b _ ↦ b = false) εmax 0 0 := by
  classical
  have h0 : (0 : ℝ≥0∞) ≤ εmax := by positivity
  have hq : Fintype.card F ≠ 0 := Fintype.card_ne_zero
  set A := aOut (fun s ↦ (par s).A) a t₀ ℓ
  let Inv : List (Rnd F) → List (ℕ × ℕ × Word) → Prop := fun rs cs ↦
    cs.length = i + 1 ∧ TViol Fv.dom (foldsQ Fv.dom ℓ rs (word cs)) (WI.den (wFolds WI ℓ rs w))
      (foldsC ℓ rs σ) A Fv.d (fun _ ↦ True)
  unfold finPS
  refine ((roundsSpecJT I Fv.dom (fun cs ↦ cs.length = i + 1) Tf hTf par ℓ t₀ hpar he heT hchain word
    (WI.den w) σ a ha (fun _ _ ↦ True)).mono (fun _ h ↦ h) (fun rs h hp ↦ (⟨hp.1, by
      rw [den_wFolds]
      exact hp.2.mono le_rfl le_rfl fun U _ ↦ pulls_true Fv.dom _ _ _ _ _ _ _ (fun _ ↦ trivial) U⟩ :
        Inv rs (commits h))) le_rfl le_rfl le_rfl).bind' fun rs ↦ ?_
  refine ((readFsSpec I.toChalIface (Inv := Inv rs) (T := 0) h0 h0 Fv.nf).mono (fun _ h ↦ h) (fun _ _ h ↦ h)
    le_rfl (by split_ifs <;> simp) le_rfl).bind' fun s ↦ ?_
  refine (I.sepSpec (Inv rs) εmax 0).bind' fun _ ↦ ?_
  let Qf : List (ℕ × ℕ × Word) → Wd F n 0 := fun cs ↦ foldsQ Fv.dom ℓ rs (word cs)
  refine ((I.grpSpecT Tq Fv.kq hTq (Inv rs) (fun u cs ↦ Inv rs cs ∧ PosOK Fv A (Fv.fpoly s) (Qf cs) u)
    (eFinT Fv Tq A) heF fun cs hI ↦ ?_).mono (fun _ h ↦ h) (fun _ _ h ↦ h) heFT le_rfl
    le_rfl).bind' fun qv ↦ ?_
  · exact (grpTE_mono F fun u hu h ↦ hu ⟨hI, h⟩).trans (finT_escape_le Fv Tq A _ _)
  set ps := fPos Fv qv
  let Post : List (List K) → List Ev → Prop := fun rows h ↦
    (Inv rs (commits h) ∧ PosOK Fv A (Fv.fpoly s) (Qf (commits h)) (gv qv)) ∧
      fv rs ps rows = fun k ↦ Qf (commits h) lane0 (ps k)
  refine ((Spec.ofNoMove (p := queryOpenings i (List.ofFn fun k ↦ (ps k : ℕ)))
    (Pre := fun h ↦ Inv rs (commits h) ∧ PosOK Fv A (Fv.fpoly s) (Qf (commits h)) (gv qv))
    (Post := Post) (T := 0) (noMv_queryP _ _).noMove (e := 0) (by norm_num) fun h₀ hP ↦ ?_).mono
    (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by simp) le_rfl).bind' fun rows ↦ ?_
  · unfold escRet
    rw [retExp_queryP]
    split
    · rename_i rows hans
      rw [List.append_nil] at hans
      have hv := hread h₀ hP.1.1 rs ps rows hans
      have hpost : Post rows (h₀ ++ [] ++ [Ev.query rows]) := by
        simp only [Post, List.append_nil, commits_append_query]
        exact ⟨hP, hv⟩
      rw [List.append_nil] at hpost
      simp [hpost]
    · exact le_rfl
  refine Spec.ite (fun hc ↦ (Classical.choice (hchk rs s)).mono (fun h hp ↦ ?_) (fun _ _ h ↦ h)
    le_rfl le_rfl le_rfl) (fun _ ↦ Spec.fail)
  obtain ⟨⟨⟨-, hT⟩, hpos⟩, hv⟩ := hp
  have hall : ∀ k, ps k ∈ agree Fv.dom (Fv.fpoly s) (Qf (commits h)) := fun k ↦ by
    rw [mem_agree0, ← hc k, hv]
  have hA : A ≤ (agree Fv.dom (Fv.fpoly s) (Qf (commits h))).card := by
    by_contra hlt
    obtain ⟨k, hk⟩ := hpos (by omega)
    exact hk (hall k)
  exact hT (Fv.fpoly s) (Fv.fdeg s) hA trivial
noncomputable def ladSpecUS : {n ℓ : ℕ} → (lad : LadS F WI n ℓ) → (a : ℕ) → LadOKS εmax lad a →
    (w : WI.Wt (0 + ℓ)) → (σ : F) → (N : ℕ) →
    Spec (ladPS WI I lad w σ) (fun h ↦ (commits h).length = lad.i + 1 ∧ h.length = N)
      (fun b h ↦ b = true → OpenSemS WI I lad w σ a (commits h) (h.drop N)) εmax 0 0
  | _, ℓ, .fin V, a, hok, w, σ, N => by
    have h0 : (0 : ℝ≥0∞) ≤ εmax := by positivity
    have hq : Fintype.card F ≠ 0 := Fintype.card_ne_zero
    let A := aOut (fun t ↦ (V.par t).A) a V.t₀ ℓ
    let Qf := fun cs : List (ℕ × ℕ × Word) ↦ V.word (cs.take (V.i + 1))
    let Gd := fun (rs : List (Rnd F)) (cs : List (ℕ × ℕ × Word)) ↦
      GoodRs V.Fv.dom (fun t ↦ (V.par t).A) V.Fv.d ℓ V.t₀ rs (Qf cs) (WI.den w) σ
    refine (((roundsSpecUT I V.Fv.dom (fun cs ↦ cs.length = V.i + 1) false V.Tf hok.hTf V.par ℓ V.t₀ hok.hpar
      hok.he hok.heT hok.hchain Qf (WI.den w) σ a hok.ha (fun _ _ ↦ True)).runRec N).mono
      (fun _ hp ↦ ⟨⟨hp.1, fun hb ↦ absurd hb (by decide)⟩, hp.2⟩) (fun _ _ hp ↦ hp) le_rfl le_rfl
      le_rfl).bind' fun rs ↦ Spec.atLen fun N₁ ↦ ?_
    let J1 : List Ev → Prop := fun h ↦ V.i + 1 ≤ (commits h).length ∧ Gd rs (commits h) ∧
      RunAt (roundsPT I V.Tf ℓ) N N₁ rs h
    have hJ1 : ∀ h l, J1 h → J1 (h ++ l) := fun h l hj ↦ ⟨le_commits_append hj.1 l, by
      simp only [Gd, Qf, take_commits_append hj.1 l]; exact hj.2.1, hj.2.2.append l⟩
    refine (((((readFsSpec I.toChalIface (Inv := fun cs ↦ cs.length = V.i + 1) (T := 0) h0 h0 V.Fv.nf).mono
      (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by split_ifs <;> simp) le_rfl).runRec N₁).frameAll J1
      hJ1).mono (fun h hp ↦ ⟨⟨hp.1.1.1, hp.2⟩, le_of_eq hp.1.1.1.symm, hp.1.1.2.2, by
        rw [← hp.2]; exact hp.1.2⟩) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun s ↦
      Spec.atLen fun N₂ ↦ ?_
    let cur := fun cs : List (ℕ × ℕ × Word) ↦ foldsQ V.Fv.dom ℓ rs (Qf cs)
    let J2 : List Ev → Prop := fun h ↦ J1 h ∧ RunAt (readFs I.toChalIface V.Fv.nf) N₁ N₂ s h
    have hJ2 : ∀ h l, J2 h → J2 (h ++ l) := fun h l hj ↦ ⟨hJ1 h l hj.1, hj.2.append l⟩
    let Ag : List Ev → Prop := fun h ↦ V.i + 1 ≤ (commits h).length ∧
      A ≤ (agree V.Fv.dom (V.Fv.fpoly s) (cur (commits h))).card
    have hAg : ∀ h l, Ag h → Ag (h ++ l) := fun h l hj ↦ ⟨le_commits_append hj.1 l, by
      simp only [cur, Qf, take_commits_append hj.1 l]; exact hj.2⟩
    have hQ : ∀ cs : List (ℕ × ℕ × Word), cs.length = V.i + 1 → Qf cs = V.word cs := fun cs hl ↦ by
      simp only [Qf, List.take_of_length_le (le_of_eq hl)]
    have Rem : Spec (I.sep >>= fun _ ↦ I.grpT V.Tq V.Fv.kq >>= fun qv ↦
        queryOpenings V.i (List.ofFn fun k ↦ (fPos V.Fv qv k : ℕ)) >>= fun rows ↦
        if ∀ k, V.fv rs (fPos V.Fv qv) rows k = (V.Fv.fpoly s lane0).eval (V.Fv.dom (fPos V.Fv qv k)) then
          V.chk (wFolds WI ℓ rs w) (foldsC ℓ rs σ) s
        else VerifierProgram.fail) (fun h ↦ (commits h).length = V.i + 1)
        (fun b h ↦ (b = true → V.WOK w → WI.den (wFolds WI ℓ rs w) (V.Fv.fpoly s) = foldsC ℓ rs σ) ∧ Ag h)
        εmax 0 0 := by
      classical
      refine (I.sepSpec (fun cs ↦ cs.length = V.i + 1) εmax 0).bind' fun _ ↦ ?_
      refine ((I.grpSpecT V.Tq V.Fv.kq hok.hTq (fun cs ↦ cs.length = V.i + 1)
        (fun u cs ↦ cs.length = V.i + 1 ∧ PosOK V.Fv A (V.Fv.fpoly s) (cur cs) u)
        (eFinT V.Fv V.Tq A) hok.heF fun cs hI ↦ ?_).mono (fun _ h ↦ h) (fun _ _ h ↦ h) hok.heFT le_rfl
        le_rfl).bind' fun qv ↦ ?_
      · exact (grpTE_mono F fun u hu h ↦ hu ⟨hI, h⟩).trans (finT_escape_le V.Fv V.Tq A _ _)
      let ps := fPos V.Fv qv
      let Post : List (List K) → List Ev → Prop := fun rows h ↦
        ((commits h).length = V.i + 1 ∧ PosOK V.Fv A (V.Fv.fpoly s) (cur (commits h)) (gv qv)) ∧
          V.fv rs ps rows = fun k ↦ cur (commits h) lane0 (ps k)
      refine ((Spec.ofNoMove (p := queryOpenings V.i (List.ofFn fun k ↦ (ps k : ℕ)))
        (Pre := fun h ↦ (commits h).length = V.i + 1 ∧ PosOK V.Fv A (V.Fv.fpoly s) (cur (commits h)) (gv qv))
        (Post := Post) (T := 0) (noMv_queryP _ _).noMove (e := 0) (by norm_num) fun h₀ hP ↦ ?_).mono
        (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by simp) le_rfl).bind' fun rows ↦ ?_
      · unfold escRet
        rw [retExp_queryP]
        split
        · rename_i rows hans
          rw [List.append_nil] at hans
          have hv := hok.hread h₀ hP.1 rs ps rows hans
          have hpost : Post rows (h₀ ++ [] ++ [Ev.query rows]) := by
            simp only [Post, List.append_nil, commits_append_query]
            refine ⟨hP, ?_⟩
            rw [hv]
            simp only [cur, hQ _ hP.1]
          rw [List.append_nil] at hpost
          simp [hpost]
        · exact le_rfl
      · refine Spec.ite (c := ∀ k, V.fv rs ps rows k = (V.Fv.fpoly s lane0).eval (V.Fv.dom (ps k)))
          (fun hc ↦ ((chkU (V.chk (wFolds WI ℓ rs w) (foldsC ℓ rs σ) s) (V.WOK w)
            (WI.den (wFolds WI ℓ rs w) (V.Fv.fpoly s) = foldsC ℓ rs σ)
            (fun hw ↦ ⟨(Classical.choice (hok.hchk w σ hw rs s)).mono (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl
              le_rfl le_rfl⟩)).frameAll Ag hAg).mono (fun h hp ↦ ⟨trivial, ?_⟩) (fun _ _ h ↦ h) le_rfl
              le_rfl le_rfl) (fun _ ↦ Spec.fail)
        obtain ⟨⟨hl, hpos⟩, hv⟩ := hp
        refine ⟨le_of_eq hl.symm, ?_⟩
        exact agree_of_posOK hpos fun k ↦ by rw [mem_agree0]; exact (hc k).symm.trans (congrFun hv k)
    refine (Rem.frameAll J2 hJ2).mono (fun h hp ↦ ⟨hp.1.1.1, hp.1.2, by rw [← hp.2]; exact hp.1.1.2⟩)
      (fun b h hp hb ↦ ?_) le_rfl le_rfl le_rfl
    obtain ⟨⟨hcl, -, hag⟩, ⟨-, hg1, hr1⟩, hr2⟩ := hp
    obtain ⟨e1, a1⟩ := split_runs hr1
    obtain ⟨e2, a2⟩ := split_runs hr2
    exact ⟨rs, _, _, e1, a1, hg1, s, _, _, e2, a2, hag, hcl hb⟩
  | _, ℓ, .mid M rest, a, hok, w, σ, N => by
    obtain ⟨h, hrest⟩ := hok
    let Qf := fun cs : List (ℕ × ℕ × Word) ↦ M.word (cs.take (M.i + 1))
    let Gd := fun (rs : List (Rnd F)) (cs : List (ℕ × ℕ × Word)) ↦
      GoodRs M.L.dom (fun t ↦ (M.par t).A) M.L.d ℓ M.t₀ rs (Qf cs) (WI.den w) σ
    refine (((roundsSpecUT I M.L.dom (fun cs ↦ cs.length = M.i + 1) false M.Tf h.hTf M.par ℓ M.t₀ h.hpar
      h.he h.heT h.hchain Qf (WI.den w) σ a h.ha (fun _ _ ↦ True)).runRec N).mono
      (fun _ hp ↦ ⟨⟨hp.1, fun hb ↦ absurd hb (by decide)⟩, hp.2⟩) (fun _ _ hp ↦ hp) le_rfl le_rfl
      le_rfl).bind' fun rs ↦ Spec.atLen fun N₁ ↦ ?_
    let J1 : List Ev → Prop := fun h ↦ M.i + 1 ≤ (commits h).length ∧ Gd rs (commits h) ∧
      RunAt (roundsPT I M.Tf ℓ) N N₁ rs h
    have hJ1 : ∀ h l, J1 h → J1 (h ++ l) := fun h l hj ↦ ⟨le_commits_append hj.1 l, by
      simp only [Gd, Qf, take_commits_append hj.1 l]; exact hj.2.1, hj.2.2.append l⟩
    let cur := fun cs : List (ℕ × ℕ × Word) ↦ foldsQ M.L.dom ℓ rs (Qf cs)
    let nxt := fun cs : List (ℕ × ℕ × Word) ↦ rest.word (cs.take (M.i + 2))
    let A := aOut (fun t ↦ (M.par t).A) a M.t₀ ℓ
    have hword : ∀ cs : List (ℕ × ℕ × Word), cs.length = M.i + 2 → M.word cs = Qf cs := fun cs hl ↦ by
      have hd : (cs.drop (M.i + 1)).length = 1 := by simp [hl]
      obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hd
      have e : cs = cs.take (M.i + 1) ++ [x] := by rw [← hx, List.take_append_drop]
      have hl1 : (cs.take (M.i + 1)).length = M.i + 1 := by rw [List.length_take, hl]; omega
      rw [e, h.hstab _ x hl1]
      simp only [Qf, List.take_append_of_le_length (le_of_eq hl1.symm), List.take_take, min_self]
    refine ((((tailSpecU2 M.L I M.ht M.wd M.i M.TO M.TQ M.TLam M.nBind h.hTO h.hTQ h.hTLam M.rowBind (M.vals rs) cur nxt
      (WI.den (wFolds WI ℓ rs w)) (foldsC ℓ rs σ) A M.A'
      (fun h' hl ps rows hans hi ↦ by
        rw [h.hread rs h' hl ps rows hans hi, hword _ hl]) h.hgap h.heO h.heOT h.heP h.hePT h.heL h.heLT).runRec N₁).frameAll
      J1 hJ1).mono (fun hh hp ↦ ⟨⟨hp.1.1.1, hp.2⟩, le_of_eq hp.1.1.1.symm, hp.1.1.2.2, by
        rw [← hp.2]; exact hp.1.2⟩) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl).bind' fun o ↦
      Spec.atLen fun N₂ ↦ ?_
    let J2 : List Ev → Prop := fun hh ↦ J1 hh ∧ M.i + 2 ≤ (commits hh).length ∧
      TailFacts2 M.L (cur (commits hh)) (nxt (commits hh)) (WI.den (wFolds WI ℓ rs w)) (foldsC ℓ rs σ) A M.A' o ∧
      RunAt (tailP2 M.L I M.ht M.wd M.i M.TO M.TQ M.TLam M.nBind M.rowBind (M.vals rs)) N₁ N₂ o hh
    have hJ2 : ∀ hh l, J2 hh → J2 (hh ++ l) := fun hh l hj ↦ ⟨hJ1 hh l hj.1, le_commits_append hj.2.1 l, by
      simp only [cur, nxt, Qf, take_commits_append hj.2.1 l,
        take_commits_append (le_trans (Nat.le_succ _) hj.2.1) l]; exact hj.2.2.1, hj.2.2.2.append l⟩
    refine ((ladSpecUS rest M.A' hrest (M.wGlue (wFolds WI ℓ rs w) o)
      (gluedCSum (foldsC ℓ rs σ) o.y o.y' o.lam o.cSum) N₂).frameAll J2 hJ2).mono
      (fun hh hp ↦ ⟨⟨by rw [hp.1.1.1.1, h.hi'], hp.2⟩, hp.1.2, le_of_eq hp.1.1.1.1.symm, hp.1.1.1.2, by
        rw [← hp.2]; exact hp.1.1.2⟩) (fun b hh hp hb ↦ ?_) le_rfl le_rfl le_rfl
    obtain ⟨hq, ⟨hl1, hg1, hr1⟩, -, htf, hr2⟩ := hp
    obtain ⟨e1, a1⟩ := split_runs hr1
    obtain ⟨e2, a2⟩ := split_runs hr2
    exact ⟨rs, _, _, e1, a1, hg1, o, _, _, e2, a2, htf, hq hb⟩
end Sem
section MchgAdaptive
open Lvm.E2V Lvm6.Params17BS
end MchgAdaptive
end Lvm6.Whir
end ScopeLvm6WhirSL
section ScopeLvm6WhirBack
namespace Lvm6.Whir
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound VerifierProgram Finset
  LeanVM.Protocol.Whir.AffineCombiner LeanVM.Protocol.Whir
open scoped ENNReal
section Rounds
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n m : ℕ} (dom : Fin n ↪ F)
omit [Fintype F] [DecidableEq F] in
open Classical in
theorem card_le_agree_of_nearT {Q : Wd F n (m + 1)} {d : ℕ} {S : Finset (Fin n)} {T : Tup F (m + 1)}
    (h : NearT dom Q d S T) : S.card ≤ (agree dom T Q).card + 1 := by
  obtain ⟨-, hb⟩ := h
  refine le_trans ?_ (Nat.add_le_add_left hb _)
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro x hx
  by_cases hx' : ∃ v, (T v).eval (dom x) ≠ Q v x
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, hx'⟩)
  · exact Finset.mem_union_left _ ((mem_agree _ _ _ _).mpr fun v ↦ by
      by_contra hne
      exact hx' ⟨v, hne⟩)
end Rounds
section Ladder
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {WI : WtIface F} {I : ChalIface F} {εmax : ℝ≥0∞}
end Ladder
end Lvm6.Whir
end ScopeLvm6WhirBack
section ScopeLvm6QDWire
set_option autoImplicit false
namespace Lvm6.QD
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm.Typed Finset
open Lvm6 (Item rep rnd)
open Lvm6.QK
open Lvm6.Ty (TInst6 wireProgE virtE wBatchE wGE regSumW regSumT gGamma gWire)
open Lvm6.Mb (kG)
theorem regSumW_filter {α : Type} [AddCommMonoid α] (Ti : TInst6) (S : YSrc → Bool) (f : ℕ → α) :
    regSumW Ti S f = ((Ti.lay.yregs.filter fun r ↦ S r.src).map fun reg ↦
      ((List.range (2 ^ reg.log)).map fun i ↦ f (reg.base + i)).sum).sum := by
  unfold regSumW
  induction Ti.lay.yregs with
  | nil => rfl
  | cons r l ih =>
    by_cases h : S r.src = true
    · simp [List.filter_cons, h, ih]
    · simp [List.filter_cons, h, ih]
theorem yregsSorted_aligned : ∀ (l : List YReg), yregsSorted l = true → ∀ r ∈ l, r.base % 2 ^ r.log = 0
  | [], _, r, hr => by simp at hr
  | [x], h, r, hr => by
    simp only [yregsSorted, decide_eq_true_eq] at h
    simp only [List.mem_singleton] at hr
    exact hr ▸ h.1
  | x :: y :: l, h, r, hr => by
    simp only [yregsSorted, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hr with rfl | hr
    · exact h.1.1
    · exact yregsSorted_aligned (y :: l) h.2 r hr
theorem ok_aligned {Ti : TInst6} (hok : Ti.Ok) : ∀ r ∈ Ti.lay.yregs, r.base % 2 ^ r.log = 0 := by
  have h := hok.1
  simp only [Lay.Ok, Lay.okB, Bool.and_eq_true] at h
  exact yregsSorted_aligned _ (by tauto)
theorem find?_of_filter {α : Type} (p : α → Bool) : ∀ (l : List α) (x : α) (t : List α),
    l.filter p = x :: t → l.find? p = some x
  | [], _, _, h => by simp at h
  | y :: l, x, t, h => by
    by_cases hy : p y = true
    · simp only [List.filter_cons, hy, if_true, List.cons.injEq] at h
      obtain ⟨rfl, -⟩ := h
      simp [List.find?_cons, hy]
    · simp only [List.filter_cons, hy] at h
      simp only [List.find?_cons, hy]
      exact find?_of_filter p l x t (by simpa using h)
def g2Sel (z o : C2) : List C2 → ℕ → BM C2
  | [], _ => pure o
  | r :: rs, w => g2Sel z o rs (w / 2) >>= fun acc ↦
      if w % 2 = 1 then g2Mul acc r z else g2One r >>= fun r1 ↦ g2Mul acc r1 z
theorem hs_g2Sel {c : Ctx} {M : Mem} {z o : C2} (hz : z.val M = 0) (ho : o.val M = 1) :
    ∀ (rs : List C2) (w : ℕ), Hs c M (g2Sel z o rs w) (fun s ↦ ev2 M s = E2V.eqAtF (rs.map (ev2 M)) w)
  | [], w => hs_pure (by simp [ev2, ho])
  | r :: rs, w => by
    refine hs_bind (hs_g2Sel hz ho rs (w / 2)) fun acc hacc ↦ ?_
    by_cases hw : w % 2 = 1
    · simp only [hw, if_true]
      exact hs_mono (hs_g2Mul _ _ _) fun s hs ↦ by
        rw [ev2_mul hs, hacc, ev2_of_zero hz, List.map_cons, E2V.eqAtF]; simp [hw, mul_comm]
    · simp only [hw, if_false]
      exact hs_bind (hs_g2One r) fun r1 hr1 ↦ hs_mono (hs_g2Mul _ _ _) fun s hs ↦ by
        rw [ev2_mul hs, hacc, ev2_of_zero hz, List.map_cons, E2V.eqAtF]
        simp only [hw, if_false, add_zero]
        rw [mul_comm]; congr 1; simp [ev2, hr1]
theorem hs_and {c : Ctx} {M : Mem} {α : Type} {m : BM α} {P Q : α → Prop} (h1 : Hs c M m P)
    (h2 : Hs c M m Q) : Hs c M m fun o ↦ P o ∧ Q o := fun p hp ↦ ⟨h1 p hp, h2 p hp⟩
def toE2Hom : FE2 →+* E2 where
  toFun := FE2.toE2
  map_one' := FE2.toE2_one
  map_mul' := FE2.fe2_mul_eq
  map_zero' := FE2.toE2_zero
  map_add' := FE2.toE2_add
theorem eqAtF_block (ry : List E2) {b log i : ℕ} (hal : b % 2 ^ log = 0) (hi : i < 2 ^ log)
    (hlog : log ≤ ry.length) :
    E2V.eqAtF ry (b + i) = E2V.eqAtF (ry.take log) i * E2V.eqAtF (ry.drop log) (b / 2 ^ log) := by
  have htl : (ry.take log).length = log := by simp [hlog]
  conv_lhs => rw [← List.take_append_drop log ry]
  rw [eqAtF_append, htl, eqAtF_mod (ry.take log), htl]
  have h1 : (b + i) % 2 ^ log = i := by rw [Nat.add_mod, hal, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hi]
  have h2 : (b + i) / 2 ^ log = b / 2 ^ log := by
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hal
    rw [hk, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hi, add_zero,
      Nat.mul_div_cancel_left _ (by positivity)]
  rw [h1, h2]
theorem yregsSorted_fits : ∀ (l : List YReg), yregsSorted l = true → ∀ r ∈ l, r.base + 2 ^ r.log ≤ 2 ^ yVars
  | [], _, r, hr => by simp at hr
  | [x], h, r, hr => by
    simp only [yregsSorted, decide_eq_true_eq] at h
    simp only [List.mem_singleton] at hr
    exact hr ▸ h.2
  | x :: y :: l, h, r, hr => by
    simp only [yregsSorted, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨-, h1⟩, h2⟩ := h
    have hy := yregsSorted_fits (y :: l) h2 y (List.mem_cons_self ..)
    rcases List.mem_cons.mp hr with rfl | hr
    · exact le_trans h1 (le_trans (Nat.le_add_right _ _) hy)
    · exact yregsSorted_fits (y :: l) h2 r hr
theorem ok_log {Ti : TInst6} (hok : Ti.Ok) : ∀ r ∈ Ti.lay.yregs, r.log ≤ yVars := by
  intro r hr
  have h := hok.1
  simp only [Lay.Ok, Lay.okB, Bool.and_eq_true] at h
  have := yregsSorted_fits _ (by tauto) r hr
  have h2 : 2 ^ r.log ≤ 2 ^ yVars := by omega
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h2
theorem region_sum (ry : List E2) (hry : ry.length = yVars) (b log : ℕ) (hal : b % 2 ^ log = 0)
    (hlog : log ≤ yVars) (f : ℕ → E2) :
    ((List.range (2 ^ log)).map fun i ↦ E2V.eqAtF ry (b + i) * f (b + i)).sum =
      E2V.eqAtF (ry.drop log) (b / 2 ^ log) *
        ∑ j ∈ range (2 ^ log), E2V.eqAtF (ry.take log) j * f (b + j) := by
  rw [lsum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [eqAtF_block ry hal (Finset.mem_range.mp hj) (by omega)]; ring
def onesOf (Ti : TInst6) : List YReg := Ti.lay.yregs.filter fun r ↦ r.src == .one
theorem virt_eq {Ti : TInst6} (hok : Ti.Ok) (hlay : TyLayOk Ti) (pw : ℕ → FK) (ry : List E2)
    (hry : ry.length = yVars) :
    virtE Ti pw ry = E2V.eqAtF (ry.drop 10) (pubBase Ti / 2 ^ 10) *
        ∑ j ∈ range (2 ^ 10), E2V.eqAtF (ry.take 10) j * kG (pw (pubBase Ti + j)) +
      ((onesOf Ti).map fun R ↦ E2V.eqAtF (ry.drop R.log) (R.base / 2 ^ R.log)).sum := by
  obtain ⟨-, hpub, hnq⟩ := hlay
  have hqlt : Ti.lay.yregs.filter (fun r ↦ r.src == .qlt) = [] := by
    rw [List.filter_eq_nil_iff]; intro r hr; simpa using hnq r hr
  have hmem : (⟨pubBase Ti, 10, .pub⟩ : YReg) ∈ Ti.lay.yregs := by
    have : (⟨pubBase Ti, 10, .pub⟩ : YReg) ∈ Ti.lay.yregs.filter (fun r ↦ r.src == .pub) := by
      rw [hpub]; exact List.mem_singleton_self _
    exact (List.mem_filter.mp this).1
  unfold virtE regSumT
  rw [regSumW_filter, regSumW_filter, regSumW_filter, hpub, hqlt]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hp := region_sum ry hry (pubBase Ti) 10 (ok_aligned hok _ hmem) (ok_log hok _ hmem)
    (fun y ↦ kG (pw y))
  refine congrArg₂ (· + ·) hp ?_
  rw [onesOf]
  refine congrArg List.sum (List.map_congr_left fun R hR ↦ ?_)
  have hR' := (List.mem_filter.mp hR).1
  have hs := region_sum ry hry R.base R.log (ok_aligned hok _ hR') (ok_log hok _ hR') (fun _ ↦ 1)
  simp only [mul_one] at hs ⊢
  have hl : (ry.take R.log).length = R.log := by simp [hry, ok_log hok _ hR']
  have h1 : ∑ j ∈ range (2 ^ R.log), E2V.eqAtF (ry.take R.log) j = 1 := by
    have := sum_eqAtF (ry.take R.log); rwa [hl] at this
  rw [hs, h1, mul_one]
def pubDot6 (z o : C2) (lo : List C2) (pc : ℕ → Cell) : BM C2 :=
  g2EqTab z [o] lo >>= fun tab ↦
    g2Dot z ((List.range (2 ^ 10)).map fun j ↦ (tab.getD j z, kC2 (pc j) z.re))
def onesSum6 (z o : C2) (ry : List C2) : List YReg → BM C2
  | [] => pure z
  | R :: Rs => g2Sel z o (ry.drop R.log) (R.base / 2 ^ R.log) >>= fun s ↦
      onesSum6 z o ry Rs >>= fun t ↦ g2Add s t
theorem hs_onesSum6 {c : Ctx} {M : Mem} {z o : C2} (hz : z.val M = 0) (ho : o.val M = 1) (ry : List C2) :
    ∀ Rs : List YReg, Hs c M (onesSum6 z o ry Rs) (fun s ↦ ev2 M s =
      (Rs.map fun R ↦ E2V.eqAtF ((ry.map (ev2 M)).drop R.log) (R.base / 2 ^ R.log)).sum)
  | [] => hs_pure (by simp [ev2_of_zero hz])
  | R :: Rs => hs_bind (hs_g2Sel hz ho _ _) fun s hs ↦ hs_bind (hs_onesSum6 hz ho ry Rs) fun t ht ↦
      hs_mono (hs_g2Add _ _) fun r hr ↦ by
        rw [ev2_add hr, hs, ht, List.map_cons, List.sum_cons, List.map_drop]
def wire6 (Ti : TInst6) (pubC : ℕ → Cell) (v : List C2) (a : ℕ) (gate : Cell) : BM WireOutC :=
  g2Zero (ld2 a) >>= fun z ↦ g2Const 1 (ld2 a) >>= fun o ↦
  g2Mul (ld2 (a + 1)) (ld2 (a + 1)) z >>= fun γ2 ↦
  g2Mul (ld2 (a + 1)) (v.getD 1 z) (v.getD 0 z) >>= fun t1 ↦ g2Mul γ2 (v.getD 2 z) t1 >>= fun st ↦
  sc2 yVars (a + 10) st >>= fun rf ↦
  let vs := (List.range 4).map fun i ↦ ld2 (a + 304 + 2 * i)
  let rv := (List.range 4).map fun i ↦ ld2 (a + 312 + 2 * i)
  g2Add (vs.getD 2 z) (vs.getD 3 z) >>= fun sDW ↦ g2Mul (ld2 (a + 1)) (vs.getD 1 z) (vs.getD 0 z) >>= fun t2 ↦
  g2Mul γ2 sDW t2 >>= fun wg ↦ g2Sum z rv >>= fun srv ↦
  g2Sel z o (rf.1.drop 10) (pubBase Ti / 2 ^ 10) >>= fun sel ↦
  pubDot6 z o (rf.1.take 10) (fun j ↦ pubC (pubBase Ti + j)) >>= fun pd ↦ g2Mul sel pd z >>= fun pv ↦
  onesSum6 z o rf.1 (onesOf Ti) >>= fun ones ↦ g2Add pv ones >>= fun virt ↦ g2Add srv virt >>= fun zt ↦
  g2Mul wg zt z >>= fun m ↦ g2Add rf.2 m >>= fun d ↦ g2Assert d gate >>= fun _ ↦ pure ⟨rf.1, vs, rv⟩
end Lvm6.QD
end ScopeLvm6QDWire
section ScopeLvm6QKLink
set_option autoImplicit false
namespace Lvm6.QK
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.K
open Lvm6 (Item rep rnd)
open Finset
section Gen
variable {F : Type} [Field F] [CharP F 2]
end Gen
theorem toE2_foldl_mul : ∀ (l : List FE2) (s : FE2),
    FE2.toE2 (l.foldl (· * ·) s) = (l.map FE2.toE2).foldl (· * ·) (FE2.toE2 s)
  | [], _ => rfl
  | x :: l, s => by simp only [List.foldl_cons, List.map_cons, toE2_foldl_mul l, FE2.fe2_mul_eq]
theorem toE2_eqAtF : ∀ (l : List FE2) (w : ℕ), FE2.toE2 (eqAtF l w) = eqAtF (l.map FE2.toE2) w
  | [], _ => FE2.toE2_one
  | r :: rs, w => by
    simp only [E2V.eqAtF, List.map_cons, FE2.fe2_mul_eq, toE2_eqAtF rs]
    by_cases h : w % 2 = 1 <;> simp [h, FE2.toE2_add, FE2.toE2_one]
theorem map_toE2_zipWith : ∀ (a b : List FE2),
    (List.zipWith (fun x z ↦ 1 + x + z) a b).map FE2.toE2 =
      List.zipWith (fun x z ↦ 1 + x + z) (a.map FE2.toE2) (b.map FE2.toE2)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | x :: a, z :: b => by simp [map_toE2_zipWith a b, FE2.toE2_add, FE2.toE2_one]
theorem toE2_eqEvalF (a b : List FE2) :
    FE2.toE2 (eqEvalF a b) = eqEvalF (a.map FE2.toE2) (b.map FE2.toE2) := by
  simp only [eqEvalF, toE2_foldl_mul, map_toE2_zipWith, FE2.toE2_one]
def ksLinkG6 (hk xl B K₁ K₂ a : ℕ) (gate : Cell) : BM LinkOutC :=
  let qa := a + 1
  let kchal := (List.range (hk + 5)).map fun i ↦ ld2 (qa + 10 * i)
  let rho := kchal.take hk
  let vals := (List.range 4).map fun k ↦ ld2 (ksLinkQV hk qa + 2 * k)
  g2Zero (ld2 qa) >>= fun z ↦ g2One z >>= fun one ↦
  sc2 hk (ksLinkQ1 hk qa) z >>= fun sh ↦
  g2PreRec z rho sh.1 (B - 1) (z, z, one) >>= fun p1 ↦
  g2PreRec z rho sh.1 (K₁ + 31) (z, z, one) >>= fun p2 ↦
  g2PreRec z rho sh.1 K₁ (z, z, one) >>= fun p3 ↦
  g2PreRec z rho sh.1 (K₂ + 31) (z, z, one) >>= fun p4 ↦
  g2PreRec z rho sh.1 K₂ (z, z, one) >>= fun p5 ↦
  g2Add p1.1 p2.1 >>= fun s12 ↦ g2Add s12 p3.1 >>= fun s3 ↦ g2Add s3 p4.1 >>= fun s4 ↦
  g2Add s4 p5.1 >>= fun cs ↦
  g2EqEval z one rho sh.1 >>= fun ee ↦
  g2Prod z one (sh.1.drop xl) >>= fun sel ↦
  g2Add (vals.getD 1 default) (vals.getD 2 default) >>= fun im ↦
  g2Mul sel (vals.getD 3 default) im >>= fun inner ↦
  g2Mul ee inner z >>= fun t1 ↦
  g2Mul cs (vals.getD 0 default) t1 >>= fun rhs ↦
  g2Add sh.2 rhs >>= fun e ↦
  g2Assert e gate >>= fun _ ↦
  pure ⟨kchal, sh.1, sh.2, vals⟩
variable {c : Ctx} {M : Mem}
theorem hs_and' {α : Type} {m : BM α} {P Q : α → Prop} (hP : Hs c M m P) (hQ : Hs c M m Q) :
    Hs c M m fun a ↦ P a ∧ Q a := fun p h ↦ ⟨hP p h, hQ p h⟩
end Lvm6.QK
end ScopeLvm6QKLink
end
section
section ScopeLvm6QKMid
set_option autoImplicit false
namespace Lvm6.QK
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.K Lvm6.KPack
open Lvm6 (Item rep rnd)
open Finset
variable {c : Ctx} {M : Mem}
theorem hs_and {α : Type} {m : BM α} {P Q : α → Prop} (hP : Hs c M m P) (hQ : Hs c M m Q) :
    Hs c M m fun a ↦ P a ∧ Q a := fun p h ↦ ⟨hP p h, hQ p h⟩
theorem lsum_range' (f : ℕ → E2) (n : ℕ) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp
theorem ev2_getD {l : List C2} {L : List E2} (h : l.map (ev2 M) = L) {i : ℕ} (hi : i < L.length) :
    ev2 M (l.getD i default) = L.getD i 0 := by
  have hl : i < l.length := by rw [← h, List.length_map] at hi; exact hi
  rw [← h, List.getD_eq_getElem _ _ hl, List.getD_eq_getElem _ _ (by simpa using hl),
    List.getElem_map]
def midItemsMulti : List Item := rep 8 (rnd 2 2) ++ [.E 1]
def spMidGMulti (q : ℕ) (cst : C2) (rseg lanes : List C2) (gate : Cell) : BM (List C2 × C2) :=
  sc2 8 q cst >>= fun om ↦
  let cout := ld2 (q + 112)
  g2Zero cout >>= fun z ↦ g2One z >>= fun one ↦
  g2EqTab z [one] om.1 >>= fun tab ↦
  g2EqTab z [one] rseg >>= fun segs ↦
  mapB (fun m ↦ g2Dot z ((List.range 25).map fun l ↦
    (tab.getD (25 * (m + 1) + l) default, lanes.getD l default))) (List.range 7) >>= fun ms ↦
  g2Dot z ((List.range 7).map fun m ↦ (segs.getD m default, ms.getD m default)) >>= fun w ↦
  g2Mul w cout om.2 >>= fun e ↦
  g2Assert e gate >>= fun _ ↦ pure (om.1, cout)
theorem hsM_mapB {α : Type} (f : α → BM C2) (g : α → E2) : ∀ l : List α,
    (∀ a ∈ l, Hs c M (f a) fun r ↦ ev2 M r = g a) →
      Hs c M (mapB f l) fun rs ↦ rs.map (ev2 M) = l.map g
  | [], _ => hs_pure rfl
  | a :: l, hf => hs_bind (hf a (by simp)) fun r hr ↦
    hs_bind (hsM_mapB f g l fun b hb ↦ hf b (List.mem_cons_of_mem _ hb)) fun rs hrs ↦
      hs_pure (by rw [List.map_cons, List.map_cons, hr, hrs])
end Lvm6.QK
end ScopeLvm6QKMid
section ScopeLvm6QCWhir
set_option autoImplicit false
namespace Lvm6.QC
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.QK
open Lvm6 (Item Level)
theorem runsO_of_eq {β : Type} {M : Mem} {l l' : List OEv} {p : VerifierProgram β} {P : β → Prop}
    (hl : l' = l) (h : RunsO M l p P) : RunsO M l' p P := hl ▸ h
theorem ans_slice {M : Mem} {a k : ℕ} {v : List E}
    (hv : v.map e2OfE = ev2 M (ld2 (a + 1)) :: draws M (a + 10) k) (s m : ℕ) (hsm : s + m ≤ k + 1) :
    ((v.drop s).take m).map e2OfE = (List.range m).map fun j ↦ ev2 M (ansAt a (s + j)) := by
  have hlen : v.length = k + 1 := by
    have := congrArg List.length hv
    simpa [draws] using this
  apply List.ext_getElem
  · simp only [List.length_map, List.length_take, List.length_drop, List.length_range, hlen]
    omega
  · intro j h1 h2
    have hj : s + j < v.length := by
      simp only [List.length_map, List.length_take, List.length_drop, hlen] at h1
      omega
    simp only [List.getElem_map, List.getElem_take, List.getElem_drop, List.getElem_range]
    rw [← ground_ansE hv (j := s + j) (by omega), List.getD_eq_getElem _ _ hj]
def roundCells (a : ℕ) : RndC :=
  ⟨ld2 a, ld2 (a + 2), ld2 (a + 4), ld2 (a + 6), ld2 (a + 9), ld2 (a + 18)⟩
theorem runsO_roundP (M : Mem) {g : ℕ} (hg : g ≤ 64) (a : ℕ) :
    RunsO M (layRound g a) (Whir.roundP Whir.chalE2 g) (RndRep M (roundCells a)) := by
  refine runsO_of_eq ?_ (runsO_bind (runsO_readF M a) fun u hu ↦ runsO_bind (runsO_readF M (a + 2))
    fun w hw ↦ runsO_bind (runsO_readF M (a + 4)) fun c0 hc0 ↦ runsO_bind (runsO_readF M (a + 6))
    fun c1 hc1 ↦ runsO_bind (runsO_ground M hg 1 (a + 8)) fun v hv ↦
      runsO_pure (P := RndRep M (roundCells a)) ?_)
  · simp [layRound, layItems, bl, List.range_succ]
  · have h0 := ground_ans hv (j := 0) (by omega)
    have h1 := ground_ans hv (j := 1) le_rfl
    simp only [ansAt] at h0 h1
    refine ⟨hu.symm, hw.symm, hc0.symm, hc1.symm, ?_, ?_⟩
    · exact h0.symm
    · exact h1.symm
def roundsCells (ℓ a : ℕ) : List RndC := (List.range ℓ).map fun j ↦ roundCells (a + 27 * j)
def roundsGen (_g ℓ a : ℕ) (_gate : Cell) : BM (List RndC) := pure (roundsCells ℓ a)
theorem roundsGen_eq (g ℓ a : ℕ) (gate : Cell) : roundsGen g ℓ a gate = pure (roundsCells ℓ a) := rfl
theorem runsO_roundsP (M : Mem) {g : ℕ} (hg : g ≤ 64) : ∀ (ℓ a : ℕ),
    RunsO M (layRounds g ℓ a) (Whir.roundsP Whir.chalE2 g ℓ) (RndsRep M (roundsCells ℓ a))
  | 0, a => runsO_pure List.Forall₂.nil
  | ℓ + 1, a => by
    have e : roundsCells (ℓ + 1) a = roundCells a :: roundsCells ℓ (a + 27) := by
      simp only [roundsCells, List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      exact List.map_congr_left fun j _ ↦ by simp only [Function.comp_apply, Nat.succ_eq_add_one]; congr 1; ring
    rw [e]
    exact runsO_of_eq (List.append_nil _ ▸ rfl) (runsO_bind (runsO_roundP M hg a) fun r hr ↦
      runsO_bind (runsO_roundsP M hg ℓ (a + 27)) fun rs hrs ↦
        runsO_pure (P := RndsRep M _) (List.Forall₂.cons hr hrs))
variable {n n' m' : ℕ} (L : Whir.TailIface E2 n n' m')
theorem runsO_readScalar (M : Mem) (a : ℕ) :
    RunsO M [.b (.k a)] VerifierProgram.readScalar fun _ ↦ True := fun _ evs he ↦ by
  cases he with
  | cons hx hr =>
    cases hr
    rename_i ev
    cases ev with
    | read x => exact ⟨x, rfl, trivial⟩
    | _ => exact absurd hx (by simp [OEvM, EvM])
end Lvm6.QC
end ScopeLvm6QCWhir
section ScopeSubfield32Ladder
set_option autoImplicit false
namespace Lvm6.Subfield32.Deployed
open Lvm6.Whir
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound Lvm6.Subfield32.Whir
  LeanVM.Protocol.Whir.AffineCombiner LeanVM.Protocol.EndToEnd.Front VerifierProgram Finset
open scoped ENNReal
end Lvm6.Subfield32.Deployed
namespace Lvm6.Subfield32.Deployed
open Lvm6 Lvm6.Whir
open Lvm6.Params17BS
end Lvm6.Subfield32.Deployed
end ScopeSubfield32Ladder
section ScopeLvm6XDescBack
set_option autoImplicit false
namespace Lvm6.X
open Polynomial Finset Lvm.Nb Lvm.X Lvm6.FD Lvm6.Whir LeanVM.Protocol.Whir.AffineCombiner
section
variable {F : Type} [Field F] [Algebra BF64 F] {ι : Type} [Fintype ι]
  (b : Module.Basis ι BF64 F) {ℓ : ℕ} {dom : Fin (2 ^ ℓ) ↪ F}
theorem descend6_near {m N d : ℕ} (hN : ℓ + 1 ≤ N) (hN64 : N ≤ 64) (hd : d + 1 ≤ 2 ^ ℓ)
    (hdom : ∀ j, dom j = algebraMap BF64 F (ptK j)) {Q : Wd F (2 ^ ℓ) (m + 1)} {α β : F} {P : Tup F m}
    {Tc : CT F m} (hR : RepT d Tc P) (hA : d + 3 ≤ (agree dom P (foldQ dom α β Q)).card) {T : Tup F (m + 1)}
    (hT : NearT dom Q d (agree dom P (foldQ dom α β Q)) T) : RepT d (stepD b N d dom Q (α, β) Tc) T := by
  classical
  obtain ⟨hnd, hlen, hS⟩ := agreeS_spec (k := d + 1) (good := goodAt d Tc (foldQ dom α β Q)) (dom := dom)
    (w := foldQ dom α β Q) (T := P) (fun i h ↦ by
      have hR' : ∀ u, P u = _ := hR
      simp only [goodAt, mem_agree, hR', eval_dom hdom, wAtN, h, ↓reduceDIte]) (by omega)
  intro v
  obtain ⟨c, hc⟩ := exists_novel (by omega) hd (T v) (hT.1 v)
  have hone : ∃ e, ∀ j ∈ agreeS ℓ (d + 1) (goodAt d Tc (foldQ dom α β Q)), j ≠ e →
      wAtN (Q v) j = encN ptK c j := by
    have hl : ((agree dom P (foldQ dom α β Q)).filter fun x ↦ ∃ v, (T v).eval (dom x) ≠ Q v x).card ≤ 1 := hT.2
    have tail : ∀ j (h : j < 2 ^ ℓ), (⟨j, h⟩ : Fin (2 ^ ℓ)) ∈ agree dom P (foldQ dom α β Q) →
        (⟨j, h⟩ : Fin (2 ^ ℓ)) ∉ ((agree dom P (foldQ dom α β Q)).filter fun x ↦
          ∃ v, (T v).eval (dom x) ≠ Q v x) → wAtN (Q v) j = encN ptK c j := by
      intro j h hA hb
      have hv : (T v).eval (dom ⟨j, h⟩) = Q v ⟨j, h⟩ := by
        by_contra hne
        exact hb (Finset.mem_filter.mpr ⟨hA, v, hne⟩)
      rw [wAtN, dite_cond_eq_true (eq_true h), ← hv, hc, eval_dom hdom]
    by_cases hne : ((agree dom P (foldQ dom α β Q)).filter fun x ↦ ∃ v, (T v).eval (dom x) ≠ Q v x).Nonempty
    · obtain ⟨x0, hx0⟩ := hne
      refine ⟨x0.val, fun j hj hje ↦ ?_⟩
      obtain ⟨h, hA⟩ := hS j hj
      exact tail j h hA fun hm ↦ hje (congrArg Fin.val (Finset.card_le_one.1 hl _ hm _ hx0))
    · refine ⟨0, fun j hj _ ↦ ?_⟩
      obtain ⟨h, hA⟩ := hS j hj
      exact tail j h hA fun hm ↦ hne ⟨_, hm⟩
  have hdec := fd1F_correct b hN hN64 hnd hlen (fun j hj ↦ (hS j hj).1) hone
  rw [hc]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hx := hdec x (by omega)
  simp only [x.2, ↓reduceDIte] at hx
  simp only [stepD, hx]
theorem descD_succ_map {m N d j : ℕ} (rs : List (Rnd F)) (Q : Wd F (2 ^ ℓ) (m + (j + 1))) (Tc : CT F m) :
    descD b N d dom (j + 1) (rs.map fun r ↦ (r.α, r.β)) Q Tc =
      stepD b N d dom Q ((rs.headD default).α, (rs.headD default).β)
        (descD b N d dom j (rs.tail.map fun r ↦ (r.α, r.β))
          (foldQ dom (rs.headD default).α (rs.headD default).β Q) Tc) := by
  cases rs <;> rfl
theorem roundsBackD [Fintype F] [DecidableEq F] {Ar : ℕ → ℕ} {N d : ℕ} (hN : ℓ + 1 ≤ N) (hN64 : N ≤ 64) (hd : d + 1 ≤ 2 ^ ℓ)
    (hdom : ∀ j, dom j = algebraMap BF64 F (ptK j)) {m : ℕ} :
    ∀ (j t : ℕ) (rs : List (Rnd F)) (Q : Wd F (2 ^ ℓ) (m + j)) (W : Tup F (m + j) →ₗ[F] F) (σ : F) (a : ℕ),
    GoodRs dom Ar d j t rs Q W σ →
    (∀ s, t ≤ s → s + 1 < t + j → Ar s ≤ Ar (s + 1) - 1) →
    (0 < j → a ≤ Ar t - 1) →
    (∀ s, t ≤ s → s < t + j → d + 3 ≤ Ar s) →
    ∀ (Tc : CT F m) (P : Tup F m), RepT d Tc P → DegLE d P →
      aOut Ar a t j ≤ (agree dom P (foldsQ dom j rs Q)).card →
      foldsW j rs W P = foldsC j rs σ →
      ∃ T : Tup F (m + j), RepT d (descD b N d dom j (rs.map fun r ↦ (r.α, r.β)) Q Tc) T ∧ DegLE d T ∧
        a ≤ (agree dom T Q).card ∧ W T = σ
  | 0, _, _, _, _, _, _, _, _, _, _, Tc, P, hR, hP, hA, hW => ⟨P, hR, hP, hA, hW⟩
  | j + 1, t, rs, Q, W, σ, a, hG, hch, ha, h3, Tc, P, hR, hP, hA, hW => by
    obtain ⟨⟨-, hcb⟩, hG'⟩ := hG
    obtain ⟨T₁, hR₁, hT₁, hA₁, hW₁⟩ := roundsBackD hN hN64 hd hdom j (t + 1) rs.tail _ _ _ (Ar t) hG'
      (fun s h1 h2 ↦ hch s (by omega) (by omega)) (fun _ ↦ hch t le_rfl (by omega))
      (fun s h1 h2 ↦ h3 s (by omega) (by omega)) Tc P hR hP hA hW
    obtain ⟨T, hN', hWT⟩ := hcb T₁ hT₁ hA₁ hW₁
    have h3t := h3 t le_rfl (by omega)
    refine ⟨T, ?_, hN'.1, ?_, hWT⟩
    · rw [descD_succ_map]
      exact descend6_near b hN hN64 hd hdom hR₁ (by omega) hN'
    · have h1 := card_le_agree_of_nearT dom hN'
      have h2 := ha (Nat.succ_pos j)
      omega
end
end Lvm6.X
namespace Lvm6.Whir
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound VerifierProgram Finset
  LeanVM.Protocol.Whir.AffineCombiner LeanVM.Protocol.Whir
open scoped ENNReal
section Ladder
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {WI : WtIface F} {I : ChalIface F} {εmax : ℝ≥0∞}
end Ladder
end Lvm6.Whir
end ScopeLvm6XDescBack
end
