import PackedBundle0237Part1
import PackedBundle0240Part1
import Lvm6WhirProg
import LvmQSigPre
import LvmSelfEval
import PackedBundle0138Part1
import PackedBundle0128Part1
import PackedBundle0171Part2
section ScopeLvm6XIndChain
set_option autoImplicit false
namespace Lvm6.X
open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner
open LeanVM.Protocol.Compile (Ev)
open scoped ENNReal
def RepAt (M : Mem) (L : LevelX) (d n : ℕ) {m : ℕ} (U : Tup E2 m) : Prop :=
  ∃ Tc : CT E2 m, RepT d Tc U ∧ ColsRepN d n (fun q x ↦ rdK M (L.colB + L.str * q + x)) Tc
section Steps
variable {WI : WtIface E2} {I' : ChalIface E2} {εmax : ℝ≥0∞}
end Steps
end Lvm6.X
end ScopeLvm6XIndChain
section ScopeLvm6XLv18
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
namespace Lvm6.X
open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset
structure FrontA where
  ch : ℕ → ℕ → ℕ
  hi : ℕ → ℕ
  s : ℕ
theorem grpOK_of {M₀ : Mem} {N ℓ B colB str d tb tS J : ℕ} {bf : ℕ → ℕ} {C₀ : ℕ → ℕ → BF64} {nc : ℕ → ℕ}
    {sz : ℕ} {g : GroupX} {r K : ℕ} (hT : TabW M₀ J 0 tb tS bf J) (hbf : ∀ k ≤ J, bf k < 2 ^ 64) (hJ : J < 63)
    (hsb : g.sb = sbIR N ℓ B colB str d tS K) (hld : g.ld = ldF tb B ℓ) (hm : g.m = d + 3) (hK : K < 2 ^ 64)
    (h64 : colB + str * g.n < 2 ^ 64) (hsz : colB + str * g.n ≤ sz) (hr : r + g.nr ≤ J)
    (hR : ∀ j < g.nr, tS + 2 * (r + j) + 1 < B ∧ tb + 2 * (r + j) + 2 ≤ B ∧ 2 * 2 ^ (r + j) ≤ K ∧
      2 * 2 ^ (r + j) ≤ nc (r + j) ∧ nc (r + j) ≤ g.n ∧ nc (r + (j + 1)) ≤ g.n ∧ 2 * 2 ^ (1 + (r + j)) ≤ 4096 ∧
      regs ≤ bf (J - (r + j)) ∧ bf (J - (r + j)) + 2 * 2 ^ (r + j) * 2 ^ ℓ ≤ B ∧
      regs ≤ bf (J - 1 - (r + j)) ∧ bf (J - 1 - (r + j)) + g.n + 2 * 2 ^ (1 + (r + j)) * (2 ^ ℓ - 1) ≤ B)
    (hL : ∀ j < g.nr, (sbList M₀ N ℓ d tS (r + j) (colsL M₀ N ℓ d tb tS C₀ (r + j))).length = d + 3) :
    GrpOK M₀ N ℓ B colB str d tb tS C₀ nc sz g r := by
  refine ⟨K, hsb, hld, hm, hK, h64, hsz, by omega, fun j hj ↦ ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := TabW.entries hT hbf (by omega) (r := r + j) (by omega) (by omega)
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := hR j hj
  rw [a1, a2, a3, a4]
  simp only [Nat.zero_add]
  refine ⟨b1, b2, b3, b4, b5, b6, b7, fun q hq p hp ↦ ?_, fun q hq ↦ ⟨by omega, fun p hp ↦ ?_⟩, hL j hj⟩
  · have := Nat.mul_le_mul_left (2 * 2 ^ (r + j)) (show p + 1 ≤ 2 ^ ℓ by omega)
    rw [Nat.mul_succ] at this
    omega
  · have := Nat.mul_le_mul_left (2 * 2 ^ (1 + (r + j))) (show p ≤ 2 ^ ℓ - 1 by omega)
    omega
section W1
open LeanVM.Parameters LeanVM.Protocol.Whir
end W1
end Lvm6.X
end ScopeLvm6XLv18
section ScopeLvm6GspAsm
set_option autoImplicit false
namespace Lvm6.Gsp
open Lvm.Loop Lvm.Typed Lvm6.Node Lvm6.Node.Asm
open Lvm6.Ty (TInst6)
def allRk (f : Row → ℕ → Bool) : List Row → ℕ → Bool
  | [], _ => true
  | r :: rs, k => f r k && allRk f rs (k + wF .K r)
theorem rank_succ {B : Block} {n : ℕ} {r : Row} {rs : List Row} (h : B.tpl.drop n = r :: rs) :
    B.rank .K (n + 1) = B.rank .K n + r.w .K := by
  have hr : B.tpl[n]? = some r := by rw [← List.head?_drop, h, List.head?_cons]
  rw [Block.rank, Block.rank, List.take_add_one, hr, Option.toList_some, List.map_append, List.sum_append,
    List.map_singleton, List.sum_singleton]
theorem allRk_drop (f : Row → ℕ → Bool) (B : Block) : ∀ (rs : List Row) (n : ℕ), B.tpl.drop n = rs →
    allRk f rs (B.rank .K n) = (rs.zipIdx n).all fun tx ↦ f tx.1 (B.rank .K tx.2)
  | [], _, _ => rfl
  | r :: rs, n, h => by
    have h' : B.tpl.drop (n + 1) = rs := by rw [← List.drop_drop, h, List.drop_one, List.tail_cons]
    rw [allRk, List.zipIdx_cons, List.all_cons, wF_eq, ← rank_succ h, allRk_drop f B rs (n + 1) h']
theorem allRk_eq (f : Row → ℕ → Bool) (B : Block) :
    allRk f B.tpl 0 = B.tpl.zipIdx.all fun tx ↦ f tx.1 (B.rank .K tx.2) := by
  have h0 : B.rank .K 0 = 0 := by simp [Block.rank]
  have h := allRk_drop f B B.tpl 0 List.drop_zero
  rw [h0] at h
  exact h
def anyRk (f : Row → ℕ → Bool) : List Row → ℕ → Bool
  | [], _ => false
  | r :: rs, k => f r k || anyRk f rs (k + wF .K r)
theorem anyRk_drop (f : Row → ℕ → Bool) (B : Block) : ∀ (rs : List Row) (n : ℕ), B.tpl.drop n = rs →
    anyRk f rs (B.rank .K n) = (rs.zipIdx n).any fun tx ↦ f tx.1 (B.rank .K tx.2)
  | [], _, _ => rfl
  | r :: rs, n, h => by
    have h' : B.tpl.drop (n + 1) = rs := by rw [← List.drop_drop, h, List.drop_one, List.tail_cons]
    rw [anyRk, List.zipIdx_cons, List.any_cons, wF_eq, ← rank_succ h, anyRk_drop f B rs (n + 1) h']
theorem anyRk_eq (f : Row → ℕ → Bool) (B : Block) :
    anyRk f B.tpl 0 = B.tpl.zipIdx.any fun tx ↦ f tx.1 (B.rank .K tx.2) := by
  have h0 : B.rank .K 0 = 0 := by simp [Block.rank]
  have h := anyRk_drop f B B.tpl 0 List.drop_zero
  rw [h0] at h
  exact h
def linRowK (cs : ℕ → Option Lvm.FK) (st tw jf a e : ℕ) (j : List ℕ) (r : Row) (rk : ℕ) : Bool :=
  match r.op, r.args with
  | .lin k k', [α₀, α₁] =>
    r.ty == .K && k' == 0 && α₀.ty == .K && α₁.ty == .K && α₀.at j == α₁.at j &&
      st + tw * jf + rk == a &&
      [1, 2, 3, 4].any fun l ↦ decide (l ≤ e) && k == Lvm.Loop.Build.gpow l + 1 &&
        cs (α₀.at j) == some (Lvm.Loop.Build.gpow (e - l))
  | _, _ => false
def linOkK (cs : ℕ → Option Lvm.FK) (B : Block) (st tw jf a e : ℕ) : Bool :=
  anyRk (linRowK cs st tw jf a e (unflat B.dims jf)) B.tpl 0
theorem linOkK_eq (cs : ℕ → Option Lvm.FK) (B : Block) (st tw jf a e : ℕ) :
    linOkK cs B st tw jf a e = linOkP cs B st tw jf a e := by
  simp only [linOkK, linOkP, anyRk_eq]
  rfl
def eqGpow (o : Option Lvm.FK) (e : ℕ) : Bool :=
  match o with
  | some v => v == Lvm.Loop.Build.gpow e
  | none => false
theorem eqGpow_eq (o : Option Lvm.FK) (e : ℕ) : eqGpow o e = (o == some (Lvm.Loop.Build.gpow e)) := by
  cases o <;> simp [eqGpow]
def aliasInstK (cs : ℕ → Option Lvm.FK) (wk : ℕ → ℕ) (cK : ℕ) (Bq : Block) (st twq jf a c e : ℕ) : Bool :=
  decide (e < cK) && (cs e).isNone && (cs c).isNone && wk c == wk e &&
    (eqGpow (cs a) e || linOkK cs Bq st twq jf a e)
def rdReaddK (_Ti : TInst6) (cs : ℕ → Option Lvm.FK) (wk : ℕ → ℕ) (cK : ℕ) (B Bq : Block) (st tw twq rk : ℕ)
    (r : Row) (src : CSrc) : Bool :=
  r.ty == .K && (r.args.getD 0 default).ty == .K &&
    match src with
    | .alias tgt => decide (tgt.length = B.size) && tgt.zipIdx.all fun x ↦
        aliasInstK cs wk cK Bq st twq x.2 ((r.args.getD 0 default).at (unflat B.dims x.2)) (st + tw * x.2 + rk) x.1
    | _ => false
theorem rdReaddK_eq (Ti : TInst6) (cs : ℕ → Option Lvm.FK) (wk : ℕ → ℕ) (cK : ℕ) (B Bq : Block)
    (st tw twq rk : ℕ) (r : Row) (src : CSrc) :
    rdReaddK Ti cs wk cK B Bq st tw twq rk r src = rdReaddP Ti cs wk cK B Bq st tw twq rk r src := by
  simp only [rdReaddK, rdReaddP, aliasInstK, aliasInstP, linOkK_eq, eqGpow_eq]
  rfl
def rdRowK (Ti : TInst6) (cs : ℕ → Option Lvm.FK) (wk : ℕ → ℕ) (cK : ℕ) (B : Block) (b : ℕ) (Bq : Block)
    (st tw twq : ℕ) (r : Row) (k : ℕ) : Bool :=
  match r.op with
  | .readd _ _ => rdReaddK Ti cs wk cK B Bq st tw twq k r ((Ti.lay.blocks.getD b default).srcK.getD k default)
  | _ => true
def readdChkK (Ti : TInst6) (cs : ℕ → Option Lvm.FK) (wk : ℕ → ℕ) (cK : ℕ) (stf twf : ℕ → ℕ) : Bool :=
  Ti.Q.blocks.zipIdx.all fun bx ↦
    allRk (rdRowK Ti cs wk cK bx.1 bx.2 (Ti.Q.blk bx.2) (stf bx.2) (twf bx.2) (twf bx.2)) bx.1.tpl 0
theorem readdChkK_eq (Ti : TInst6) (cs : ℕ → Option Lvm.FK) (wk : ℕ → ℕ) (cK : ℕ) (stf twf : ℕ → ℕ) :
    readdChkK Ti cs wk cK stf twf = readdChkP Ti cs wk cK stf twf := by
  simp only [readdChkK, readdChkP, rdBlkP, allRk_eq, rdRowK, rdReaddK_eq]
  rfl
def asmB6H (Ti : TInst6) : Bool :=
  let tws := Ti.Q.blocks.map (twF .K)
  let ps := stPsW Ti.Q tws
  let twA := tws.toArray
  let cK := ps.getD Ti.Q.blocks.length 0
  decide (cK < 2 ^ 64 - 1) && decide (Dep.sbC + 2 ^ 16 ≤ cK) &&
    readdChkK Ti (cstOfA (Ti.lay.cst.map fun r ↦ (r.1, r.2.toArray))) (wordKO (Lvm.Typed.K.fl_ownL Ti.lay .K) Ti.lay)
      cK (stOf Ti.Q ps) (fun b ↦ twA.getD b 0)
theorem asmB6H_eq (Ti : TInst6) : asmB6H Ti = (asmChk6 Ti).b := by
  have hc : (stPsW Ti.Q (Ti.Q.blocks.map (·.tw .K))).getD Ti.Q.blocks.length 0 = Ti.Q.cells .K := cells_stOf Ti.Q
  simp only [asmB6H, asmChk6, Lvm6.Node.Chk.ofBool, asmB6, twF_fun, hc, readdChk6F, readdChk6F.readdGo,
    readdChk6F.readdGo2, readdChkK_eq]
end Lvm6.Gsp
end ScopeLvm6GspAsm
section ScopeLvm6NodeGuardC
set_option autoImplicit false
namespace Lvm6.Node.Dep
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Typed Lvm.QSig Lvm.E2V LeanVM.Protocol
open Lvm6.Ty (TInst6 TGoodE NoE3)
def twOf (tK tE : ℕ) : Ty → ℕ
  | .K => tK
  | .E => tE
theorem twOf_tw (B : Block) : twOf (B.tw .K) (B.tw .E) = B.tw := by
  funext τ
  cases τ <;> rfl
def tplOkL (p : Ptr) (dims : List ℕ) (tK tE : ℕ) : Ptr → List Row → Bool
  | _, [] => true
  | c, r :: rs => rowOkC (fun τ ↦ p.at τ + c.at τ) dims (twOf tK tE) r && tplOkL p dims tK tE (c.adv [.row r]) rs
def blocksOkL : Ptr → List Block → Bool
  | _, [] => true
  | p, B :: bs => tplOkL p B.dims (B.tw .K) (B.tw .E) ⟨0, 0⟩ B.tpl && blocksOkL (p.advBs [B]) bs
def wfB (Q : Program) : Bool := blocksOkL ⟨Q.nInK, Q.nInE⟩ Q.blocks
theorem tplOkL_sound (p : Ptr) (dims : List ℕ) (tK tE : ℕ) : ∀ (c : Ptr) (rs : List Row),
    tplOkL p dims tK tE c rs = true → ∀ t < rs.length,
      rowOkC (fun τ ↦ p.at τ + (c.at τ + ((rs.take t).map (Row.w τ)).sum)) dims (twOf tK tE)
        (rs.getD t default) = true
  | _, [], _, t, ht => absurd ht (Nat.not_lt_zero t)
  | c, r :: rs, h, t, ht => by
    simp only [tplOkL, Bool.and_eq_true] at h
    cases t with
    | zero =>
      have e : (fun τ ↦ p.at τ + (c.at τ + (((r :: rs).take 0).map (Row.w τ)).sum)) = fun τ ↦ p.at τ + c.at τ := by
        funext τ
        simp
      rw [e]
      exact h.1
    | succ t =>
      have ih := tplOkL_sound p dims tK tE (c.adv [.row r]) rs h.2 t (by simpa using ht)
      have e : (fun τ ↦ p.at τ + (c.at τ + (((r :: rs).take (t + 1)).map (Row.w τ)).sum)) =
          fun τ ↦ p.at τ + ((c.adv [.row r]).at τ + ((rs.take t).map (Row.w τ)).sum) := by
        funext τ
        cases τ <;> simp [Ptr.at, Ptr.adv, segsW_eq_sum, Seg.w] <;> omega
      rw [e, List.getD_cons_succ]
      exact ih
theorem blockOkAt_of_tplOkL {p : Ptr} {B : Block} (h : tplOkL p B.dims (B.tw .K) (B.tw .E) ⟨0, 0⟩ B.tpl = true) :
    blockOkAt p B = true := by
  simp only [blockOkAt, List.all_eq_true, List.mem_range]
  intro t ht
  have := tplOkL_sound p B.dims _ _ _ _ h t ht
  rw [twOf_tw] at this
  have e : (fun τ ↦ p.at τ + B.rank τ t) =
      fun τ ↦ p.at τ + ((⟨0, 0⟩ : Ptr).at τ + ((B.tpl.take t).map (Row.w τ)).sum) := by
    funext τ
    cases τ <;> simp [Ptr.at, Block.rank]
  rw [e]
  exact this
theorem blocksOkL_sound : ∀ (p : Ptr) (bs : List Block), blocksOkL p bs = true → BlocksOk p bs
  | _, [], _ => trivial
  | p, B :: bs, h => by
    simp only [blocksOkL, Bool.and_eq_true] at h
    exact ⟨blockOkAt_of_tplOkL h.1, blocksOkL_sound _ bs h.2⟩
theorem wfB_sound {Q : Program} (h : wfB Q = true) : Q.wf = true :=
  wf_of_blocksOk Q (blocksOkL_sound _ _ h)
def argsKB (r : Row) (n : ℕ) : Bool := (List.range n).all fun k ↦ (r.args.getD k default).ty == .K
def rowNoE3B (r : Row) : Bool :=
  match r.op with
  | .muladd => argsKB r 3 && r.ty == .K
  | .lin _ _ => argsKB r 2 && r.ty == .K
  | .assert0 => argsKB r 2
  | .fixmul => argsKB r 2 && r.ty == .K
  | .e2 .mul false => argsKB r 6 && r.ty == .K
  | .e2 (.lin _ _ _) false => argsKB r 4 && r.ty == .K
  | _ => true
def isKB (w : FE) : Bool := decide (w.c₁ = 0) && decide (w.c₂ = 0)
def aopNoE3B : AOp → Bool
  | .cell a => a.ty == .K
  | _ => true
def noE3B (Q : Program) (lay : Lay) : Bool :=
  Q.blocks.all (fun B ↦ B.tpl.all rowNoE3B) &&
    lay.aux.all fun A ↦ A.rows.all fun r ↦ r.ops.all fun e ↦ isKB e.2.2 && aopNoE3B e.2.1
def KL (l : List (ℕ × FE)) : Prop := ∀ q ∈ l, q.2.c₁ = 0 ∧ q.2.c₂ = 0
def KE (l : List Ent) : Prop := ∀ e ∈ l, e.c.c₁ = 0 ∧ e.c.c₂ = 0
theorem kl_append {l l' : List (ℕ × FE)} (h : KL l) (h' : KL l') : KL (l ++ l') := fun q hq ↦
  (List.mem_append.mp hq).elim (h q) (h' q)
theorem kl_single (y : ℕ) (c : FK) : KL [(y, FE.ofK c)] := by
  intro q hq
  rw [List.mem_singleton.mp hq]
  exact ⟨rfl, rfl⟩
theorem ke_append {l l' : List Ent} (h : KE l) (h' : KE l') : KE (l ++ l') := fun e he ↦
  (List.mem_append.mp he).elim (h e) (h' e)
theorem ke_tagE {o x : ℕ} {l : List (ℕ × FE)} (h : KL l) : KE (tagE o x l) := by
  intro e he
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
  exact h q hq
theorem isK_ofK_c0 {w : FE} (hw : w.c₁ = 0 ∧ w.c₂ = 0) : w = FE.ofK w.c₀ := by
  obtain ⟨a, b, c⟩ := w
  simp only at hw
  rw [hw.1, hw.2]
  rfl
theorem kl_cellEnts_K (lay : Lay) (n : ℕ) {w : FE} (hw : w.c₁ = 0 ∧ w.c₂ = 0) : KL (lay.cellEnts .K n w) := by
  rcases hc : lay.cst? n with _ | v
  · simp only [Lay.cellEnts, hc]
    intro q hq
    rw [List.mem_singleton.mp hq]
    exact hw
  · simp only [Lay.cellEnts, hc]
    have e : w * FE.ofK v = FE.ofK (w.c₀ * v) := by
      have h1 : w * FE.ofK v = FE.ofK w.c₀ * FE.ofK v := congrArg (· * FE.ofK v) (isK_ofK_c0 hw)
      rw [h1]
      exact (map_mul FE.ofKRingHom w.c₀ v).symm
    rw [e]
    exact kl_single _ _
theorem argsKB_spec {r : Row} {n : ℕ} (h : argsKB r n = true) : ∀ k < n, (r.args.getD k default).ty = .K := by
  intro k hk
  have := List.all_eq_true.mp h k (List.mem_range.mpr hk)
  simpa using this
theorem kl_argEnts (lay : Lay) (i : Inst) {k : ℕ} (hk : (i.row.args.getD k default).ty = .K) {w : FE}
    (hw : w.c₁ = 0 ∧ w.c₂ = 0) : KL (lay.argEnts i k w) := by
  unfold Lay.argEnts
  rw [hk]
  exact kl_cellEnts_K lay _ hw
theorem kl_resEnts (lay : Lay) (i : Inst) (h : i.row.ty = .K) : KL (lay.resEnts i) := by
  unfold Lay.resEnts
  rw [h]
  exact kl_cellEnts_K lay _ ⟨rfl, rfl⟩
theorem one_isK : (1 : FE).c₁ = 0 ∧ (1 : FE).c₂ = 0 := ⟨rfl, rfl⟩
theorem ofK_isK (c : FK) : (FE.ofK c).c₁ = 0 ∧ (FE.ofK c).c₂ = 0 := ⟨rfl, rfl⟩
theorem ke_instEntsX (Q : Program) (lay : Lay) (i : Inst) (h : rowNoE3B i.row = true) : KE (instEntsX Q lay i) := by
  unfold rowNoE3B at h
  unfold instEntsX
  split
  · rename_i heq
    rw [heq] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    have a := argsKB_spec h.1
    refine ke_append (ke_append (ke_append (ke_append (ke_append (ke_append (ke_append ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_ <;>
      refine ke_tagE ?_
    all_goals first
      | exact kl_argEnts lay i (a _ (by norm_num)) one_isK
      | exact kl_resEnts lay i h.2
      | exact kl_cellEnts_K lay _ one_isK
  · rename_i k k₀ k₁ heq
    rw [heq] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    have a := argsKB_spec h.1
    refine ke_append (ke_append (ke_append (ke_tagE ?_) (ke_tagE ?_)) (ke_tagE ?_)) (ke_tagE ?_)
    · exact kl_append (kl_append (kl_argEnts lay i (a 0 (by norm_num)) one_isK)
        (kl_argEnts lay i (a 2 (by norm_num)) (ofK_isK k))) (kl_single _ _)
    · exact kl_append (kl_append (kl_argEnts lay i (a 1 (by norm_num)) one_isK)
        (kl_argEnts lay i (a 3 (by norm_num)) (ofK_isK k))) (kl_single _ _)
    · exact kl_resEnts lay i h.2
    · exact kl_cellEnts_K lay _ one_isK
  · intro e he
    simp at he
  · rename_i hn1 hn2 hn3
    unfold instEnts
    split
    · rename_i heq
      rw [heq] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      have a := argsKB_spec h.1
      exact ke_append (ke_append (ke_append (ke_tagE (kl_argEnts lay i (a 0 (by norm_num)) one_isK))
        (ke_tagE (kl_argEnts lay i (a 1 (by norm_num)) one_isK)))
        (ke_tagE (kl_argEnts lay i (a 2 (by norm_num)) one_isK))) (ke_tagE (kl_resEnts lay i h.2))
    · rename_i k k' heq
      rw [heq] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      have a := argsKB_spec h.1
      exact ke_append (ke_tagE (kl_append (kl_append (kl_argEnts lay i (a 0 (by norm_num)) one_isK)
        (kl_argEnts lay i (a 1 (by norm_num)) (ofK_isK k))) (kl_single _ _))) (ke_tagE (kl_resEnts lay i h.2))
    · rename_i heq
      rw [heq] at h
      have a := argsKB_spec h
      exact ke_append (ke_tagE (kl_argEnts lay i (a 1 (by norm_num)) one_isK))
        (ke_tagE (kl_argEnts lay i (a 0 (by norm_num)) one_isK))
    · rename_i heq
      rw [heq] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      have a := argsKB_spec h.1
      exact ke_append (ke_tagE (kl_append (kl_argEnts lay i (a 0 (by norm_num)) (ofK_isK _))
        (kl_argEnts lay i (a 1 (by norm_num)) one_isK))) (ke_tagE (kl_resEnts lay i h.2))
    · intro e he
      simp at he
theorem getD_mem_or {α : Type} (l : List α) (n : ℕ) (d : α) : l.getD n d ∈ l ∨ l.getD n d = d := by
  rw [List.getD_eq_getElem?_getD]
  cases hn : l[n]? with
  | none => exact Or.inr rfl
  | some x => exact Or.inl (List.mem_of_getElem? hn)
theorem ke_auxEnts (lay : Lay)
    (h : (lay.aux.all fun A ↦ A.rows.all fun r ↦ r.ops.all fun e ↦ isKB e.2.2 && aopNoE3B e.2.1) = true) :
    KE (auxEnts lay) := by
  intro e he
  simp only [auxEnts, List.mem_flatMap, List.mem_range] at he
  obtain ⟨k, -, j, -, r, -, he⟩ := he
  unfold auxRowEnts at he
  obtain ⟨op, hop, he⟩ := List.mem_flatMap.mp he
  have hrow : ∀ A ∈ lay.aux, ∀ R ∈ A.rows, ∀ o ∈ R.ops, isKB o.2.2 = true ∧ aopNoE3B o.2.1 = true := by
    intro A hA R hR o ho
    have := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h A hA) R hR) o ho
    simpa only [Bool.and_eq_true] using this
  have hk : isKB op.2.2 = true ∧ aopNoE3B op.2.1 = true := by
    rcases getD_mem_or lay.aux k default with hA | hA
    · rcases getD_mem_or (lay.aux.getD k default).rows r default with hR | hR
      · exact hrow _ hA _ hR op hop
      · rw [hR] at hop
        exact absurd hop (List.not_mem_nil)
    · rw [hA] at hop
      exact absurd hop (List.not_mem_nil)
  have hw : op.2.2.c₁ = 0 ∧ op.2.2.c₂ = 0 := by
    simpa only [isKB, Bool.and_eq_true, decide_eq_true_eq] using hk.1
  refine ke_tagE ?_ e he
  unfold Lay.aopEnts
  split
  · intro q hq
    rw [List.mem_singleton.mp hq]
    exact hw
  · rename_i a heq
    have ha : a.ty = .K := by
      have := hk.2
      rw [heq] at this
      simpa [aopNoE3B] using this
    rw [ha]
    exact kl_cellEnts_K lay _ hw
  · intro q hq
    rw [List.mem_singleton.mp hq]
    exact hw
theorem noE3B_sound {Q : Program} {lay : Lay} (h : noE3B Q lay = true) : NoE3 Q lay := by
  simp only [noE3B, Bool.and_eq_true] at h
  intro e he
  rcases List.mem_append.mp he with he | he
  · obtain ⟨i, hi, he⟩ := List.mem_flatMap.mp he
    obtain ⟨b, hb, jf, -, t, ht, rfl⟩ := (Program.mem_insts Q i).mp hi
    have hB : Q.blk b ∈ Q.blocks := by
      rw [Program.blk_eq Q hb]
      exact List.getElem_mem hb
    have hR : (Q.blk b).tpl.getD t default ∈ (Q.blk b).tpl := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some]
      exact List.getElem_mem ht
    have hrow : rowNoE3B (Q.inst b jf t).row = true :=
      List.all_eq_true.mp (List.all_eq_true.mp h.1 _ hB) _ hR
    exact ke_instEntsX Q lay _ hrow e he
  · exact ke_auxEnts lay h.2 e he
def twinsOkB (Q : Program) : Bool := Q.twinsOk
theorem twinsOkB_sound {Q : Program} (h : twinsOkB Q = true) : Q.twinsOk = true := h
open Lvm.Typed.K (FL)
def CellsAt (lay : Lay) (c w n : ℕ) : Prop := ∀ j < n, lay.cst? (c + j) = none ∧ lay.wordK (c + j) = w + j
def firstCover (c n : ℕ) : List DReg → Option DReg
  | [] => none
  | d :: ds =>
    if (d.ty == .K && decide (d.lo ≤ c ∧ c + n ≤ d.lo + d.n)) = true then some d
    else if (d.ty == .K && decide (d.lo < c + n ∧ c < d.lo + d.n)) = true then none
    else firstCover c n ds
theorem firstCover_find (c n : ℕ) : ∀ (ds : List DReg) (d : DReg), firstCover c n ds = some d →
    ∀ j < n, ds.find? (fun d' ↦ d'.ty == .K && decide (d'.lo ≤ c + j ∧ c + j < d'.lo + d'.n)) = some d ∧
      d.lo ≤ c ∧ c + n ≤ d.lo + d.n
  | [], _, h, _, _ => by simp [firstCover] at h
  | d0 :: ds, d, h, j, hj => by
    unfold firstCover at h
    by_cases h1 : (d0.ty == .K && decide (d0.lo ≤ c ∧ c + n ≤ d0.lo + d0.n)) = true
    · rw [if_pos h1] at h
      cases h
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
      refine ⟨?_, h1.2.1, h1.2.2⟩
      rw [List.find?_cons_of_pos]
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      exact ⟨h1.1, by omega, by omega⟩
    · rw [if_neg h1] at h
      by_cases h2 : (d0.ty == .K && decide (d0.lo < c + n ∧ c < d0.lo + d0.n)) = true
      · rw [if_pos h2] at h
        cases h
      · rw [if_neg h2] at h
        obtain ⟨ih, hlo, hhi⟩ := firstCover_find c n ds d h j hj
        refine ⟨?_, hlo, hhi⟩
        rw [List.find?_cons_of_neg]
        · exact ih
        · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, not_and] at h2 ⊢
          intro hty hl
          have := h2 hty
          omega
def cellsAtRB (lay : Lay) (c w n : ℕ) : Bool :=
  lay.blocks.all (fun B ↦ decide (B.stK + B.twK * 2 ^ B.l ≤ c ∨ c + n ≤ B.stK)) &&
    lay.cst.all (fun r ↦ decide (r.1 + r.2.length ≤ c ∨ c + n ≤ r.1)) &&
    match firstCover c n (lay.dense ++ lay.inp) with
    | some d => decide (d.lanes ≤ 1) && decide (d.bases.getD 0 0 + (c - d.lo) = w)
    | none => false
theorem cellsAtRB_sound {lay : Lay} {c w n : ℕ} (h : cellsAtRB lay c w n = true) : CellsAt lay c w n := by
  intro j hj
  simp only [cellsAtRB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hB, hC⟩, hD⟩ := h
  have hcst : lay.cst? (c + j) = none := by
    simp only [Lay.cst?, Option.map_eq_none_iff, List.find?_eq_none, decide_eq_true_eq, not_and, not_lt]
    intro r hr h1
    have := hC r hr
    omega
  refine ⟨hcst, ?_⟩
  have hown : lay.owner? .K (c + j) = none := by
    simp only [Lay.owner?, List.find?_eq_none, List.mem_range, decide_eq_true_eq, not_and, not_lt]
    intro b hb h1
    have hm : lay.blocks.getD b default ∈ lay.blocks := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some]
      exact List.getElem_mem hb
    have := hB _ hm
    simp only [BLay.st, BLay.tw] at h1 ⊢
    omega
  split at hD
  · rename_i d hd
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hD
    obtain ⟨hf, hlo, -⟩ := firstCover_find c n _ d hd j hj
    have hdr : lay.dreg? .K (c + j) = some d := hf
    simp only [Lay.wordK, hown, Lay.wordD, hdr, DReg.word, if_pos hD.1]
    omega
  · exact absurd hD (by simp)
structure CellPar where
  sb : ℕ
  nS : ℕ
  bs : ℕ
  sg : ℕ
  nG : ℕ
  bg : ℕ
def StreamCells (Ti : TInst6) (c : CellPar) : Prop := CellsAt Ti.lay c.sb c.bs c.nS
def SigCells (Ti : TInst6) (c : CellPar) : Prop := CellsAt Ti.lay c.sg c.bg c.nG
def streamCellsB (Ti : TInst6) (c : CellPar) : Bool := cellsAtRB Ti.lay c.sb c.bs c.nS
def sigCellsB (Ti : TInst6) (c : CellPar) : Bool := cellsAtRB Ti.lay c.sg c.bg c.nG
theorem streamCellsB_sound {Ti : TInst6} {c : CellPar} (hlay : Ti.lay.okB Ti.Q = true)
    (h : streamCellsB Ti c = true) : StreamCells Ti c := (fun _ ↦ cellsAtRB_sound h) hlay
theorem sigCellsB_sound {Ti : TInst6} {c : CellPar} (hlay : Ti.lay.okB Ti.Q = true)
    (h : sigCellsB Ti c = true) : SigCells Ti c := (fun _ ↦ cellsAtRB_sound h) hlay
structure GrdFacts (Ti : TInst6) (c : CellPar) : Prop where
  wf : Ti.Q.wf = true
  twinsOk : Ti.Q.twinsOk = true
  noE3 : NoE3 Ti.Q Ti.lay
  streamCells : StreamCells Ti c
  sigCells : SigCells Ti c
def grdB (Ti : TInst6) (c : CellPar) : Bool :=
  wfB Ti.Q && twinsOkB Ti.Q && noE3B Ti.Q Ti.lay && streamCellsB Ti c && sigCellsB Ti c
theorem grdB_sound {Ti : TInst6} {c : CellPar} (hlay : Ti.lay.okB Ti.Q = true) (h : grdB Ti c = true) :
    GrdFacts Ti c := by
  simp only [grdB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hw, ht⟩, hn⟩, hs⟩, hg⟩ := h
  exact ⟨wfB_sound hw, twinsOkB_sound ht, noE3B_sound hn, streamCellsB_sound hlay hs, sigCellsB_sound hlay hg⟩
def cellPar6 (bs bg : ℕ) : CellPar := ⟨sbC, 2 ^ 16, bs, sgC, 2 * 597, bg⟩
end Lvm6.Node.Dep
end ScopeLvm6NodeGuardC
section ScopeLvm6NodeCellsAux
set_option autoImplicit false
namespace Lvm.Typed
open Lvm.Loop
theorem lhx_ents_at_aux {Q : Program} {lay : Lay} (hlay : lay.Ok Q) {k r j : ℕ} (hk : k < lay.aux.length)
    (hr : r < (lay.aux.getD k default).rows.length) (hj : j < 2 ^ (lay.aux.getD k default).l) (o : ℕ) :
    (entsX Q lay).filter (fun e ↦ e.o == o && e.x == lay.auxSlot k r j) =
      (auxRowEnts lay k r j).filter (·.o == o) := by
  obtain ⟨c, hc, hcl⟩ := lh_aux_chunk hlay hk hr
  have hinst : (Q.insts.flatMap (instEntsX Q lay)).filter (fun e ↦ e.o == o && e.x == lay.auxSlot k r j) = [] := by
    rw [List.filter_eq_nil_iff]
    intro e he hp
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    obtain ⟨i, hi, he⟩ := List.mem_flatMap.mp he
    obtain ⟨b, hb, jf, hjf, t, ht, rfl⟩ := lh_mem_insts hi
    have hcon := (lhx_instEntsX_slot Q lay _ he).2
    have hx : e.x = lay.slot b t jf := (lhx_instEntsX_slot Q lay _ he).1
    obtain ⟨c', hcr, hx1, hl⟩ := lh_con_chunk hlay hb ht hcon
    unfold Lay.slot at hx
    rw [hcr] at hx
    have := (lh_slotR_inj hlay hx1 hc (hl ▸ hjf) (hcl ▸ hj) (hx.symm.trans hp.2)).1
    have : b < lay.blocks.length := by rw [(lh_ok hlay).2.2.1]; exact hb
    (clear hb hc hcl hcon hcr he hi hj hjf hk hl hlay hp hr ht hx hx1; omega)
  have haux : ∀ k' < lay.aux.length, ∀ j' < 2 ^ (lay.aux.getD k' default).l,
      ∀ r' < (lay.aux.getD k' default).rows.length, ¬ (k' = k ∧ j' = j ∧ r' = r) →
        (auxRowEnts lay k' r' j').filter (fun e ↦ e.o == o && e.x == lay.auxSlot k r j) = [] := by
    intro k' hk' j' hj' r' hr' hne
    rw [List.filter_eq_nil_iff]
    intro e he hp
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    unfold auxRowEnts at he
    obtain ⟨op, -, he⟩ := List.mem_flatMap.mp he
    obtain ⟨-, h2, -⟩ := lh_mem_tagE he
    obtain ⟨c', hc', hcl'⟩ := lh_aux_chunk hlay hk' hr'
    have := lh_slotR_inj hlay hc' hc (hcl' ▸ hj') (hcl ▸ hj) (h2.symm.trans hp.2)
    exact hne ⟨by (clear * - this; omega), this.2.2, this.2.1⟩
  rw [entsX, List.filter_append, hinst, List.nil_append, auxEnts]
  simp only [List.filter_flatMap]
  rw [lh_flatMap_single _ k _ hk fun k' hk' hne ↦ ?_]
  · rw [lh_flatMap_single _ j _ hj fun j' hj' hne ↦ ?_]
    · rw [lh_flatMap_single _ r _ hr fun r' hr' hne ↦ haux k hk j hj r' hr' fun h ↦ hne h.2.2]
      refine List.filter_congr fun e he ↦ ?_
      unfold auxRowEnts at he
      obtain ⟨op, -, he⟩ := List.mem_flatMap.mp he
      have h2 : e.x = lay.auxSlot k r j := (lh_mem_tagE he).2.1
      simp only [h2, beq_self_eq_true, Bool.and_true]
    · rw [List.flatMap_eq_nil_iff]
      intro r' hr'
      exact haux k hk j' hj' r' (List.mem_range.mp hr') fun h ↦ hne h.2.1
  · rw [List.flatMap_eq_nil_iff]
    intro j' hj'
    rw [List.flatMap_eq_nil_iff]
    intro r' hr'
    exact haux k' hk' j' (List.mem_range.mp hj') r' (List.mem_range.mp hr') fun h ↦ hne h.1
theorem lhx_auxRow (Q : Program) (lay : Lay) (z : ℕ → FK) (hlay : lay.Ok Q) (hone : z lay.one = 1)
    (h : WiringRelX Q lay z) {k r j : ℕ} (hk : k < lay.aux.length) (hj : j < 2 ^ (lay.aux.getD k default).l)
    (hr : r < (lay.aux.getD k default).rows.length) :
    ARowHolds lay z j ((lay.aux.getD k default).rows.getD r default) := by
  have h4 : ∀ o, 4 ≤ o → (auxRowEnts lay k r j).filter (·.o == o) = [] := fun o ho ↦
    List.filter_eq_nil_iff.mpr fun e he hp ↦ by
      have := auxRowEnts_o' hlay k r j e he
      simp only [beq_iff_eq] at hp
      omega
  have := (h (lay.auxSlot k r j)).1
  simp only [relX0, lhx_matZX_eq, lhx_ents_at_aux hlay hk hr hj, h4 4 (le_refl _), h4 5 (by omega)] at this
  simp only [lh_auxVal hone] at this
  have e0 : lh_val z [] = 0 := by simp [lh_val]
  rw [e0, zero_mul, add_zero] at this
  exact this
end Lvm.Typed
namespace Lvm6.Node.Dep
open Lvm Lvm.Loop Lvm.Typed Lvm.Q2 LeanVM.Protocol
open Lvm6.Ty (TInst6 TGoodE NoE3 wiringRelE_iff)
end Lvm6.Node.Dep
end ScopeLvm6NodeCellsAux
section ScopeLvm6GspGrd
set_option autoImplicit false
namespace Lvm6.Gsp
open Lvm.Loop Lvm.Loop.Build Lvm.Typed Lvm6.Node.Dep
open Lvm6.Ty (TInst6)
def advR (c : Ptr) (r : Row) : Ptr := ⟨c.k + wF .K r, c.e + wF .E r⟩
theorem advR_eq (c : Ptr) (r : Row) : advR c r = c.adv [.row r] := by
  simp [advR, Ptr.adv, segsW_eq_sum, Seg.w, wF_eq]
def clAt (k e : ℕ) : Ty → ℕ
  | .K => k
  | .E => e
def allK : List Addr → Bool
  | [] => true
  | a :: as => (match a.ty with | .K => true | .E => false) && allK as
theorem allK_eq : ∀ as : List Addr, allK as = (as.map (·.ty)).all (· == .K)
  | [] => rfl
  | a :: as => by
    rw [allK, allK_eq as, List.map_cons, List.all_cons]
    cases a.ty <;> rfl
def typeOkF (r : Row) : Bool :=
  match r.op with
  | .muladd => r.args.length == 3 && (r.ty == .E || allK r.args)
  | .lin .. => r.args.length == 2 && (r.ty == .E || allK r.args)
  | .assert0 => r.args.length == 2
  | .loadE => r.args.map (·.ty) == [.K, .K, .K] && r.ty == .E
  | .fixmul => r.args.length == 2 && (r.ty == .E || allK r.args)
  | .readd .. => r.args.map (·.ty) == [.K]
  | .e2 f _ => r.args.length == f.arity && allK r.args && r.ty == .K
theorem typeOkF_eq (r : Row) : typeOkF r = r.typeOk := by
  obtain ⟨op, ty, args⟩ := r
  cases op <;> simp only [typeOkF, Row.typeOk, allK_eq, List.length_map]
def rowOkH (k e : ℕ) (dims : List ℕ) (tK tE : ℕ) (r : Row) : Bool :=
  typeOkF r &&
  r.args.all (fun a => decide (a.base + maxExcess a.strides dims (twOf tK tE a.ty) < clAt k e a.ty)) &&
  match r.op with
  | .readd lo m => decide (lo + 2 ^ m ≤ clAt k e r.ty)
  | _ => true
theorem rowOkH_eq (p c : Ptr) (dims : List ℕ) (tK tE : ℕ) (r : Row) :
    rowOkH (p.k + c.k) (p.e + c.e) dims tK tE r = rowOkC (fun τ ↦ p.at τ + c.at τ) dims (twOf tK tE) r := by
  have e : clAt (p.k + c.k) (p.e + c.e) = fun τ ↦ p.at τ + c.at τ := by
    funext τ
    cases τ <;> rfl
  simp only [rowOkH, rowOkC, typeOkF_eq, e]
  rfl
def tplOkLH (dims : List ℕ) (tK tE : ℕ) : ℕ → ℕ → List Row → Bool
  | _, _, [] => true
  | k, e, r :: rs => rowOkH k e dims tK tE r && tplOkLH dims tK tE (k + wF .K r) (e + wF .E r) rs
theorem tplOkLH_eq (p : Ptr) (dims : List ℕ) (tK tE : ℕ) :
    ∀ (c : Ptr) (rs : List Row), tplOkLH dims tK tE (p.k + c.k) (p.e + c.e) rs = tplOkL p dims tK tE c rs
  | _, [] => rfl
  | c, r :: rs => by
    rw [tplOkLH, tplOkL, rowOkH_eq, ← advR_eq, ← tplOkLH_eq p dims tK tE (advR c r) rs]
    simp only [advR, Nat.add_assoc]
def blocksOkLH : Ptr → List Block → Bool
  | _, [] => true
  | p, B :: bs =>
    let c := cntF B
    tplOkLH B.dims c.1 c.2.1 p.k p.e B.tpl && blocksOkLH ⟨p.k + c.1 * B.size, p.e + c.2.1 * B.size⟩ bs
theorem blocksOkLH_eq : ∀ (p : Ptr) (bs : List Block), blocksOkLH p bs = blocksOkL p bs
  | _, [] => rfl
  | p, B :: bs => by
    have e : (⟨p.k + B.tw .K * B.size, p.e + B.tw .E * B.size⟩ : Ptr) = p.advBs [B] := by simp [Ptr.advBs]
    have h := tplOkLH_eq p B.dims (B.tw .K) (B.tw .E) ⟨0, 0⟩ B.tpl
    simp only [Nat.add_zero] at h
    simp only [blocksOkLH, blocksOkL, cntF_eq, h, e, blocksOkLH_eq _ bs]
def wfBH (Q : Program) : Bool := blocksOkLH ⟨Q.nInK, Q.nInE⟩ Q.blocks
theorem wfBH_eq (Q : Program) : wfBH Q = wfB Q := blocksOkLH_eq _ _
def argsKH : List Addr → ℕ → Bool
  | _, 0 => true
  | [], _ + 1 => true
  | a :: as, n + 1 => a.ty == .K && argsKH as n
theorem argsKH_getD : ∀ (as : List Addr) (n : ℕ),
    argsKH as n = (List.range n).all fun k ↦ (as.getD k default).ty == .K
  | as, 0 => by cases as <;> rfl
  | [], n + 1 => by
    rw [argsKH, eq_comm, List.all_eq_true]
    intro _ _
    rfl
  | a :: as, n + 1 => by
    rw [argsKH, argsKH_getD as n, List.range_succ_eq_map, List.all_cons, List.all_map]
    rfl
theorem argsKH_eq (r : Row) (n : ℕ) : argsKH r.args n = argsKB r n := argsKH_getD r.args n
def rowNoE3BH (r : Row) : Bool :=
  match r.op with
  | .muladd => argsKH r.args 3 && r.ty == .K
  | .lin _ _ => argsKH r.args 2 && r.ty == .K
  | .assert0 => argsKH r.args 2
  | .fixmul => argsKH r.args 2 && r.ty == .K
  | .e2 .mul false => argsKH r.args 6 && r.ty == .K
  | .e2 (.lin _ _ _) false => argsKH r.args 4 && r.ty == .K
  | _ => true
theorem rowNoE3BH_eq (r : Row) : rowNoE3BH r = rowNoE3B r := by
  obtain ⟨op, ty, args⟩ := r
  rcases op with _ | _ | _ | _ | _ | _ | ⟨f, h⟩
  all_goals try (simp only [rowNoE3BH, rowNoE3B, ← argsKH_eq]; done)
  all_goals cases f <;> cases h <;> simp only [rowNoE3BH, rowNoE3B, ← argsKH_eq]
theorem rowNoE3BH_fun : rowNoE3BH = rowNoE3B := funext rowNoE3BH_eq
def noE3BH (Q : Program) (lay : Lay) : Bool :=
  Q.blocks.all (fun B ↦ B.tpl.all rowNoE3BH) &&
    lay.aux.all fun A ↦ A.rows.all fun r ↦ r.ops.all fun e ↦ isKB e.2.2 && aopNoE3B e.2.1
theorem noE3BH_eq (Q : Program) (lay : Lay) : noE3BH Q lay = noE3B Q lay := by
  simp only [noE3BH, noE3B, rowNoE3BH_fun]
def twinsTplH : List Row → Bool
  | [] => true
  | [r] =>
    match r.op with
    | .e2 _ _ => false
    | _ => true
  | r :: r' :: rs =>
    match r.op with
    | .e2 f false => r'.op == .e2 f true && r'.args == r.args && r'.ty == r.ty && twinsTplH rs
    | .e2 _ true => false
    | _ => twinsTplH (r' :: rs)
theorem twinsTplH_eq : ∀ rs : List Row, twinsTplH rs = twinsTpl rs
  | [] => rfl
  | [r] => by
    obtain ⟨op, ty, args⟩ := r
    cases op with
    | e2 f h => cases h <;> rfl
    | _ => rfl
  | r :: r' :: rs => by
    obtain ⟨op, ty, args⟩ := r
    cases op with
    | e2 f h =>
      cases h
      · simp [twinsTplH, twinsTpl, Op.twin?, twinsTplH_eq rs]
      · rfl
    | _ => simp [twinsTplH, twinsTpl, Op.twin?, Op.isHi, twinsTplH_eq (r' :: rs)]
def twinsOkBH (Q : Program) : Bool := Q.blocks.all fun B ↦ twinsTplH B.tpl
theorem twinsOkBH_eq (Q : Program) : twinsOkBH Q = twinsOkB Q := by
  simp only [twinsOkBH, twinsOkB, Program.twinsOk, twinsTplH_eq]
theorem all_and2 {α : Type} (l : List α) (p q : α → Bool) :
    (l.all fun x ↦ p x && q x) = (l.all p && l.all q) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.all_cons, List.all_cons, List.all_cons, ih]
    cases p a <;> cases q a <;> simp
def auxN (As : List ABlk) : Bool :=
  As.all fun A ↦ A.rows.all fun r ↦ r.ops.all fun e ↦ isKB e.2.2 && aopNoE3B e.2.1
theorem auxN_cons (A : ABlk) (As : List ABlk) :
    auxN (A :: As) = ((A.rows.all fun r ↦ r.ops.all fun e ↦ isKB e.2.2 && aopNoE3B e.2.1) && auxN As) := rfl
theorem and_shuffle (a n c r m : Bool) : ((a && n) && c && (r && m)) = ((a && c && r) && (n && m)) := by
  cases a <;> cases n <;> cases c <;> cases r <;> cases m <;> rfl
theorem and_pull (x a n : Bool) : (x && (a && n)) = ((x && a) && n) := by
  cases x <;> cases a <;> cases n <;> rfl
theorem and_swap_right (p n y : Bool) : ((p && n) && y) = ((p && y) && n) := by
  cases p <;> cases n <;> cases y <;> rfl
def auxOkX (G : ℕ → List XChunk) : ℕ → List ABlk → Bool
  | _, [] => true
  | k, A :: As =>
    (let m := 2 ^ A.l - 1
     A.rows.all fun r ↦ r.ops.all fun e ↦
      (decide (e.1 < 4) && aopFitsM m e.2.1) && (isKB e.2.2 && aopNoE3B e.2.1)) &&
      chunksCover A.l (G k) 0 A.rows.length && auxOkX G (k + 1) As
theorem auxOkX_eq (G : ℕ → List XChunk) :
    ∀ (k : ℕ) (As : List ABlk), auxOkX G k As = (auxOkH G k As && auxN As)
  | _, [] => rfl
  | k, A :: As => by
    rw [auxOkX, auxOkX_eq G (k + 1) As, auxOkH, auxN_cons]
    simp only [all_and2]
    exact and_shuffle _ _ _ _ _
def okBX (lay : Lay) (Q : Program) : Bool :=
  let G := grpX lay.xs
  lay.nInK == Q.nInK && lay.nInE == Q.nInE && lay.blocks.length == Q.blocks.length &&
    blocksOkH lay.nInK (fun k ↦ G.getD k []) 0 Q.nInK Q.nInE lay.blocks Q.blocks &&
    auxOkX (fun k ↦ G.getD k []) lay.blocks.length lay.aux &&
    xsSorted lay.xs && yregsSorted lay.yregs &&
    lay.inp.all dregFits && lay.dense.all dregFits && decide (lay.one < 2 ^ yVars) &&
    cstOkH lay.cst lay.nInK lay.blocks Q.blocks
theorem okBX_eq (lay : Lay) (Q : Program) : okBX lay Q = (lay.okB Q && auxN lay.aux) := by
  rw [← okBH_eq]
  simp only [okBX, okBH, auxOkX_eq]
  rw [and_pull _ _ (auxN lay.aux)]
  repeat rw [and_swap_right _ (auxN lay.aux)]
def grdBH (Ti : TInst6) (c : CellPar) : Bool :=
  wfBH Ti.Q && twinsOkBH Ti.Q && noE3BH Ti.Q Ti.lay && streamCellsB Ti c && sigCellsB Ti c
theorem grdBH_eq (Ti : TInst6) (c : CellPar) : grdBH Ti c = grdB Ti c := by
  rw [grdBH, grdB, wfBH_eq, twinsOkBH_eq, noE3BH_eq]
def noE3Rows (Q : Program) : Bool := Q.blocks.all fun B ↦ B.tpl.all rowNoE3BH
theorem and_swap4 (a n r m : Bool) : ((a && n) && (r && m)) = ((a && r) && (n && m)) := by
  cases a <;> cases n <;> cases r <;> cases m <;> rfl
def tplOkLN (dims : List ℕ) (tK tE : ℕ) : ℕ → ℕ → List Row → Bool
  | _, _, [] => true
  | k, e, r :: rs =>
    (rowOkH k e dims tK tE r && rowNoE3BH r) && tplOkLN dims tK tE (k + wF .K r) (e + wF .E r) rs
theorem tplOkLN_eq (dims : List ℕ) (tK tE : ℕ) :
    ∀ (k e : ℕ) (rs : List Row), tplOkLN dims tK tE k e rs = (tplOkLH dims tK tE k e rs && rs.all rowNoE3BH)
  | _, _, [] => rfl
  | k, e, r :: rs => by
    rw [tplOkLN, tplOkLH, List.all_cons, tplOkLN_eq dims tK tE _ _ rs, and_swap4]
def blocksOkLN : Ptr → List Block → Bool
  | _, [] => true
  | p, B :: bs =>
    let c := cntF B
    tplOkLN B.dims c.1 c.2.1 p.k p.e B.tpl && blocksOkLN ⟨p.k + c.1 * B.size, p.e + c.2.1 * B.size⟩ bs
theorem blocksOkLN_eq : ∀ (p : Ptr) (bs : List Block),
    blocksOkLN p bs = (blocksOkLH p bs && bs.all fun B ↦ B.tpl.all rowNoE3BH)
  | _, [] => rfl
  | p, B :: bs => by
    simp only [blocksOkLN, blocksOkLH, List.all_cons, tplOkLN_eq, blocksOkLN_eq _ bs, and_swap4]
def wfBN (Q : Program) : Bool := blocksOkLN ⟨Q.nInK, Q.nInE⟩ Q.blocks
theorem wfBN_eq (Q : Program) : wfBN Q = (wfBH Q && noE3Rows Q) := blocksOkLN_eq _ _
def grdBX (Ti : TInst6) (c : CellPar) : Bool :=
  wfBN Ti.Q && twinsOkBH Ti.Q && streamCellsB Ti c && sigCellsB Ti c
theorem grdB_of_grdBX {Ti : TInst6} {c : CellPar} (ha : auxN Ti.lay.aux = true) (h : grdBX Ti c = true) :
    grdB Ti c = true := by
  rw [← grdBH_eq]
  simp only [auxN] at ha
  simp only [grdBX, grdBH, wfBN_eq, noE3BH, noE3Rows, Bool.and_eq_true] at h ⊢
  exact ⟨⟨⟨⟨h.1.1.1.1, h.1.1.2⟩, h.1.1.1.2, ha⟩, h.1.2⟩, h.2⟩
end Lvm6.Gsp
end ScopeLvm6GspGrd
section ScopeLvm6NodeGuardB
set_option autoImplicit false
namespace Lvm6.Node.Dep
open Lvm Lvm.Loop Lvm.Typed Lvm.Q2
open Lvm6.Ty (TInst6)
theorem ablk_eq {b b' : ABlk} (hl : b.l = b'.l) (hr : b.rows.map ARow.ops = b'.rows.map ARow.ops) : b = b' := by
  obtain ⟨l, rs⟩ := b
  obtain ⟨l', rs'⟩ := b'
  have hinj : Function.Injective ARow.ops := fun a c h ↦ by
    cases a
    cases c
    simp only at h
    rw [h]
  have e : rs = rs' := List.map_injective_iff.mpr hinj hr
  simp only at hl
  rw [hl, e]
def blkBw (b : ABlk) : ℕ :=
  match b.rows.head? with
  | some r => match r.ops.head? with
    | some (_, .word w _, _) => w
    | _ => 0
  | none => 0
def isPowBlkB (g q : ℕ) (b : ABlk) : Bool :=
  decide (b.l = (powBlk g (blkBw b) q).l) && decide (b.rows.map ARow.ops = (powBlk g (blkBw b) q).rows.map ARow.ops)
theorem zip_all_exists {α β : Type} {ps : List α} {l : List β} {f : α × β → Bool} (hl : ps.length ≤ l.length)
    (h : (ps.zip l).all f = true) : ∀ a ∈ ps, ∃ b ∈ l, f (a, b) = true := by
  intro a ha
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  have hz : (ps[i], l[i]'(by omega)) ∈ ps.zip l := by
    rw [List.mem_iff_getElem]
    exact ⟨i, by simp only [List.length_zip]; omega, by simp⟩
  exact ⟨_, List.getElem_mem _, List.all_eq_true.mp h _ hz⟩
def coverB (Ti : TInst6) (w n : ℕ) (P : YSrc → Bool) : Bool :=
  Ti.lay.yregs.any fun r ↦ decide (r.base ≤ w ∧ w + n ≤ r.base + 2 ^ r.log) && P r.src
theorem src_of_coverB {Ti : TInst6} (hd : yDisjB Ti.lay.yregs = true) {w n : ℕ} {P : YSrc → Bool}
    (h : coverB Ti w n P = true) {j : ℕ} (hj : j < n) : ∃ s, Ti.src? (w + j) = some s ∧ P s = true := by
  obtain ⟨r, hr, hc⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  exact ⟨r.src, src?_of_mem hd hr (by omega), hc.2⟩
def pubCellsB (Ti : TInst6) : Bool :=
  yDisjB Ti.lay.yregs && cellsAtRB Ti.lay pbC (Lvm6.QD.pubBase Ti) (2 ^ 10) &&
    coverB Ti (Lvm6.QD.pubBase Ti) (2 ^ 10) (· == .pub)
theorem pubCellsB_sound {Ti : TInst6} (hlay : Ti.lay.okB Ti.Q = true) (h : pubCellsB Ti = true) :
    ∀ l < 2 ^ 10, Ti.lay.cst? (pbC + l) = none ∧ Ti.lay.wordK (pbC + l) = Lvm6.QD.pubBase Ti + l ∧
      Ti.src? (Lvm6.QD.pubBase Ti + l) = some .pub := by
  have _ := hlay
  intro l hl
  simp only [pubCellsB, Bool.and_eq_true] at h
  obtain ⟨⟨hd, hc⟩, hv⟩ := h
  obtain ⟨h1, h2⟩ := cellsAtRB_sound hc l hl
  obtain ⟨s, hs, hp⟩ := src_of_coverB hd hv hl
  simp only [beq_iff_eq] at hp
  exact ⟨h1, h2, hp ▸ hs⟩
end Lvm6.Node.Dep
end ScopeLvm6NodeGuardB
