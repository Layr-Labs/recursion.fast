import LvmFieldCorrect
import PackedBundle0063Part2
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.List
import LvmE2QFieldCorrect
section BroadPackedBundle0091
section ScopeLvmLoopInterp
section
namespace Lvm.Loop
theorem flat_unflat : ∀ (ds : List Nat) (n : Nat), flat ds (unflat ds n) = n % 2 ^ ds.sum
  | [], n => by simp only [flat, List.sum_nil, pow_zero, Nat.mod_one]
  | d :: ds, n => by
    simp only [unflat, flat, flat_unflat ds, List.sum_cons, Nat.pow_add]
    rw [Nat.mod_mul]
theorem flat_unflat_of_lt (ds : List Nat) {n : Nat} (h : n < 2 ^ ds.sum) :
    flat ds (unflat ds n) = n := by
  rw [flat_unflat, Nat.mod_eq_of_lt h]
def rowsW (τ : Ty) (rs : List Row) : Nat := (rs.map (Row.w τ)).sum
theorem mem_tplInsts {b jf : Nat} {j : List Nat} :
    ∀ (rs : List Row) (t k e : Nat) (i : Inst), i ∈ tplInsts b jf j t k e rs ↔
      ∃ m < rs.length, i = ⟨b, jf, j, t + m, rs.getD m default, k + rowsW .K (rs.take m),
        e + rowsW .E (rs.take m)⟩
  | [], _, _, _, _ => by simp only [tplInsts, List.not_mem_nil, List.length_nil, not_lt_zero,
      List.getD_eq_getElem?_getD, not_false_eq_true, getElem?_neg, Option.getD_none, List.take_nil,
      false_and, exists_const]
  | r :: rs, t, k, e, i => by
    simp only [tplInsts, List.mem_cons, mem_tplInsts rs]
    constructor
    · rintro (h | ⟨m, hm, rfl⟩)
      · exact ⟨0, by simp only [List.length_cons, lt_add_iff_pos_left, Order.lt_add_one_iff, zero_le], by simp only [h, add_zero, List.getD_eq_getElem?_getD, List.length_cons, lt_add_iff_pos_left, Order.lt_add_one_iff, zero_le, getElem?_pos, List.getElem_cons_zero, Option.getD_some, rowsW, List.take_zero, List.map_nil, List.sum_nil]⟩
      · refine ⟨m + 1, by simp only [List.length_cons, Order.lt_add_one_iff, Order.add_one_le_iff]; omega, ?_⟩
        simp only [Nat.add_assoc, Nat.add_comm 1 m, List.getD_eq_getElem?_getD, rowsW,
            List.map_take, List.getElem?_cons_succ, List.take_succ_cons, List.map_cons,
            List.sum_cons]
    · rintro ⟨m, hm, rfl⟩
      cases m with
      | zero => left; simp only [add_zero, List.getD_eq_getElem?_getD, List.length_cons,
          lt_add_iff_pos_left, Order.lt_add_one_iff, zero_le, getElem?_pos, List.getElem_cons_zero,
          Option.getD_some, rowsW, List.take_zero, List.map_nil, List.sum_nil]
      | succ m =>
        right
        refine ⟨m, by simpa using hm, ?_⟩
        simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, rowsW, List.take_succ_cons,
            List.map_cons, List.map_take, List.sum_cons, Nat.add_assoc, Nat.add_comm 1 m]
theorem Block.rank_eq (B : Block) (τ : Ty) (t : Nat) : B.rank τ t = rowsW τ (B.tpl.take t) := rfl
namespace Program
variable (Q : Program)
theorem blk_eq {b : Nat} (hb : b < Q.blocks.length) : Q.blk b = Q.blocks[b] := by
  simp only [blk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some]
theorem mem_blockInsts (b : Nat) (i : Inst) :
    i ∈ Q.blockInsts b (Q.blk b) ↔
      ∃ jf < (Q.blk b).size, ∃ t < (Q.blk b).tpl.length, i = Q.inst b jf t := by
  simp only [blockInsts, List.mem_flatMap, List.mem_range, mem_tplInsts, inst]
  constructor
  · rintro ⟨jf, hjf, m, hm, rfl⟩
    exact ⟨jf, hjf, m, hm, by simp only [zero_add, List.getD_eq_getElem?_getD, Nat.add_assoc, Block.rank_eq]⟩
  · rintro ⟨jf, hjf, t, ht, rfl⟩
    exact ⟨jf, hjf, t, ht, by simp only [List.getD_eq_getElem?_getD, Block.rank_eq, Nat.add_assoc, zero_add]⟩
theorem mem_insts (i : Inst) :
    i ∈ Q.insts ↔ ∃ b < Q.blocks.length, ∃ jf < (Q.blk b).size, ∃ t < (Q.blk b).tpl.length,
      i = Q.inst b jf t := by
  simp only [insts, List.mem_flatMap, List.mem_range, mem_blockInsts]
end Program
namespace Program
variable (Q : Program)
end Program
namespace Program
variable (Q : Program)
end Program
end Lvm.Loop
end
namespace Lvm.Loop
open FE
structure Mem where
  k : Nat → FK
  e : Nat → FE
def Mem.rd (M : Mem) : Ty → Nat → FE
  | .K, n => FE.ofK (M.k n)
  | .E, n => M.e n
def GInj (N : Nat) : Prop := ∀ a b, a < N → b < N → FK.x ^ a = FK.x ^ b → a = b
def Inst.arg (i : Inst) (o : Nat) : Addr := i.row.args.getD o default
def Mem.arg (M : Mem) (i : Inst) (o : Nat) : FE := M.rd (i.arg o).ty ((i.arg o).at i.j)
def Mem.res (M : Mem) (i : Inst) : FE := M.rd i.row.ty (i.clock i.row.ty)
namespace Program
variable (Q : Program)
def RowDef (M : Mem) (i : Inst) : Prop :=
  match i.row.op with
  | .muladd => M.res i = M.arg i 0 * M.arg i 1 + M.arg i 2
  | .lin k k' => M.res i = M.arg i 0 + FE.ofK k * M.arg i 1 + FE.ofK k'
  | .assert0 => True
  | .loadE => M.res i = M.arg i 0 + FE.y * M.arg i 1 + FE.y * FE.y * M.arg i 2
  | .fixmul => M.res i = FE.ofK (Q.fixMat i.j) * M.arg i 0 + M.arg i 1
  | .readd _ _ => ∃ e < Q.cells i.row.ty, FK.x ^ e = (M.arg i 0).c₀ ∧ M.res i = M.rd i.row.ty e
  | .e2 f h => M.res i = FE.ofK ((f.val fun o => (M.arg i o).c₀).coord h)
def RowAssert (M : Mem) (i : Inst) : Prop :=
  match i.row.op with
  | .assert0 => M.arg i 1 * M.arg i 0 = 0
  | _ => True
def Holds (M : Mem) : Prop := ∀ i ∈ Q.insts, Q.RowDef M i
def Asserts (M : Mem) : Prop := ∀ i ∈ Q.insts, Program.RowAssert M i
end Program
theorem Inst.clock_K (i : Inst) : i.clock .K = i.ck := rfl
namespace Program
variable (Q : Program)
end Program
end Lvm.Loop
end ScopeLvmLoopInterp
section ScopeLvmQBuildSem
set_option autoImplicit false
namespace Lvm.Loop.Build
open Lvm.Loop
structure Ctx where
  fm : List Nat → FK
  cells : Ty → Nat
def ctxOf (Q : Program) : Ctx := ⟨Q.fixMat, Q.cells⟩
def RowRel (c : Ctx) (M : Mem) (i : Inst) : Prop :=
  match i.row.op with
  | .muladd => M.res i = M.arg i 0 * M.arg i 1 + M.arg i 2
  | .lin k k' => M.res i = M.arg i 0 + FE.ofK k * M.arg i 1 + FE.ofK k'
  | .assert0 => True
  | .loadE => M.res i = M.arg i 0 + FE.y * M.arg i 1 + FE.y * FE.y * M.arg i 2
  | .fixmul => M.res i = FE.ofK (c.fm i.j) * M.arg i 0 + M.arg i 1
  | .readd _ _ => ∃ e < c.cells i.row.ty, FK.x ^ e = (M.arg i 0).c₀ ∧ M.res i = M.rd i.row.ty e
  | .e2 f h => M.res i = FE.ofK ((f.val fun o => (M.arg i o).c₀).coord h)
theorem rowDef_iff (Q : Program) (M : Mem) (i : Inst) : Q.RowDef M i ↔ RowRel (ctxOf Q) M i := by
  unfold Program.RowDef RowRel
  rcases i.row.op <;> exact Iff.rfl
def Cell.val (M : Mem) (c : Cell) : FE := M.rd c.ty c.n
@[simp] theorem Cell.val_K (M : Mem) (n : Nat) : (kc n).val M = FE.ofK (M.k n) := rfl
def instAt (p : Ptr) (B : Block) (jf t : Nat) : Inst :=
  ⟨0, 0, unflat B.dims jf, 0, B.tpl.getD t default, p.k + B.tw .K * jf + B.rank .K t,
    p.e + B.tw .E * jf + B.rank .E t⟩
def rowInst (p : Ptr) (r : Row) : Inst := ⟨0, 0, [], 0, r, p.k, p.e⟩
def BlockHolds (c : Ctx) (M : Mem) (p : Ptr) (B : Block) : Prop :=
  ∀ jf < B.size, ∀ t < B.tpl.length, RowRel c M (instAt p B jf t)
def BlockAsserts (M : Mem) (p : Ptr) (B : Block) : Prop :=
  ∀ jf < B.size, ∀ t < B.tpl.length, Program.RowAssert M (instAt p B jf t)
def SegsHold (c : Ctx) (M : Mem) : Ptr → List Seg → Prop
  | _, [] => True
  | p, .row r :: δ => RowRel c M (rowInst p r) ∧ SegsHold c M (p.adv [.row r]) δ
  | p, .blk B :: δ => BlockHolds c M p B ∧ SegsHold c M (p.adv [.blk B]) δ
def SegsAssert (M : Mem) : Ptr → List Seg → Prop
  | _, [] => True
  | p, .row r :: δ => Program.RowAssert M (rowInst p r) ∧ SegsAssert M (p.adv [.row r]) δ
  | p, .blk B :: δ => BlockAsserts M p B ∧ SegsAssert M (p.adv [.blk B]) δ
theorem segsW_append (τ : Ty) (δ₁ δ₂ : List Seg) : segsW τ (δ₁ ++ δ₂) = segsW τ δ₁ + segsW τ δ₂ := by
  simp [segsW_eq_sum]
@[simp] theorem Ptr.adv_nil (p : Ptr) : p.adv [] = p := by simp [Ptr.adv, segsW_eq_sum]
theorem Ptr.adv_append (p : Ptr) (δ₁ δ₂ : List Seg) : p.adv (δ₁ ++ δ₂) = (p.adv δ₁).adv δ₂ := by
  simp only [Ptr.adv, segsW_append, Nat.add_assoc]
theorem Ptr.adv_cons (p : Ptr) (s : Seg) (δ : List Seg) : p.adv (s :: δ) = (p.adv [s]).adv δ := by
  rw [← Ptr.adv_append]; rfl
theorem segsHold_append (c : Ctx) (M : Mem) : ∀ (p : Ptr) (δ₁ δ₂ : List Seg),
    SegsHold c M p (δ₁ ++ δ₂) ↔ SegsHold c M p δ₁ ∧ SegsHold c M (p.adv δ₁) δ₂
  | p, [], δ₂ => by simp [SegsHold]
  | p, .row r :: δ₁, δ₂ => by
    simp only [List.cons_append, SegsHold]
    rw [segsHold_append c M _ δ₁ δ₂, ← Ptr.adv_cons, and_assoc]
  | p, .blk B :: δ₁, δ₂ => by
    simp only [List.cons_append, SegsHold]
    rw [segsHold_append c M _ δ₁ δ₂, ← Ptr.adv_cons, and_assoc]
theorem segsAssert_append (M : Mem) : ∀ (p : Ptr) (δ₁ δ₂ : List Seg),
    SegsAssert M p (δ₁ ++ δ₂) ↔ SegsAssert M p δ₁ ∧ SegsAssert M (p.adv δ₁) δ₂
  | p, [], δ₂ => by simp [SegsAssert]
  | p, .row r :: δ₁, δ₂ => by
    simp only [List.cons_append, SegsAssert]
    rw [segsAssert_append M _ δ₁ δ₂, ← Ptr.adv_cons, and_assoc]
  | p, .blk B :: δ₁, δ₂ => by
    simp only [List.cons_append, SegsAssert]
    rw [segsAssert_append M _ δ₁ δ₂, ← Ptr.adv_cons, and_assoc]
theorem bind_apply {α β : Type} (m : BM α) (f : α → BM β) (p : Ptr) :
    (m >>= f) p = ((f (m p).1 (p.adv (m p).2)).1, (m p).2 ++ (f (m p).1 (p.adv (m p).2)).2) := rfl
theorem pure_apply {α : Type} (x : α) (p : Ptr) : (pure x : BM α) p = (x, []) := rfl
theorem hold_bind {α β : Type} (c : Ctx) (M : Mem) (m : BM α) (f : α → BM β) (p : Ptr) :
    SegsHold c M p ((m >>= f) p).2 ↔
      SegsHold c M p (m p).2 ∧ SegsHold c M (p.adv (m p).2) (f (m p).1 (p.adv (m p).2)).2 := by
  rw [bind_apply]; exact segsHold_append c M _ _ _
theorem assert_bind {α β : Type} (M : Mem) (m : BM α) (f : α → BM β) (p : Ptr) :
    SegsAssert M p ((m >>= f) p).2 ↔
      SegsAssert M p (m p).2 ∧ SegsAssert M (p.adv (m p).2) (f (m p).1 (p.adv (m p).2)).2 := by
  rw [bind_apply]; exact segsAssert_append M _ _ _
def Ptr.advBs (p : Ptr) (bs : List Block) : Ptr :=
  ⟨p.k + (bs.map fun B => B.tw .K * B.size).sum, p.e + (bs.map fun B => B.tw .E * B.size).sum⟩
def BlocksHold (c : Ctx) (M : Mem) : Ptr → List Block → Prop
  | _, [] => True
  | p, B :: bs => BlockHolds c M p B ∧ BlocksHold c M (p.advBs [B]) bs
def BlocksAssert (M : Mem) : Ptr → List Block → Prop
  | _, [] => True
  | p, B :: bs => BlockAsserts M p B ∧ BlocksAssert M (p.advBs [B]) bs
theorem Ptr.advBs_cons (p : Ptr) (B : Block) (bs : List Block) :
    p.advBs (B :: bs) = (p.advBs [B]).advBs bs := by
  simp [Ptr.advBs, Nat.add_assoc]
theorem blocksHold_iff (c : Ctx) (M : Mem) : ∀ (p : Ptr) (bs : List Block),
    BlocksHold c M p bs ↔ ∀ b < bs.length, BlockHolds c M (p.advBs (bs.take b)) (bs.getD b default)
  | p, [] => by simp [BlocksHold]
  | p, B :: bs => by
    simp only [BlocksHold, blocksHold_iff c M _ bs, List.length_cons]
    constructor
    · rintro ⟨h0, h⟩ b hb
      rcases b with _ | b
      · simpa [Ptr.advBs] using h0
      · have := h b (by (clear * - hb; omega))
        simpa [List.take_succ_cons, Ptr.advBs_cons p B (bs.take b)] using this
    · intro h
      refine ⟨by simpa [Ptr.advBs] using h 0 (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - bs; omega))), fun b hb => ?_⟩
      have := h (b + 1) (by (clear * - hb; omega))
      simpa [List.take_succ_cons, Ptr.advBs_cons p B (bs.take b)] using this
theorem blocksAssert_iff (M : Mem) : ∀ (p : Ptr) (bs : List Block),
    BlocksAssert M p bs ↔ ∀ b < bs.length, BlockAsserts M (p.advBs (bs.take b)) (bs.getD b default)
  | p, [] => by simp [BlocksAssert]
  | p, B :: bs => by
    simp only [BlocksAssert, blocksAssert_iff M _ bs, List.length_cons]
    constructor
    · rintro ⟨h0, h⟩ b hb
      rcases b with _ | b
      · simpa [Ptr.advBs] using h0
      · have := h b (by (clear * - hb; omega))
        simpa [List.take_succ_cons, Ptr.advBs_cons p B (bs.take b)] using this
    · intro h
      refine ⟨by simpa [Ptr.advBs] using h 0 (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - bs; omega))), fun b hb => ?_⟩
      have := h (b + 1) (by (clear * - hb; omega))
      simpa [List.take_succ_cons, Ptr.advBs_cons p B (bs.take b)] using this
theorem start_ptr (Q : Program) (b : Nat) :
    (⟨Q.start .K b, Q.start .E b⟩ : Ptr) = (⟨Q.nInK, Q.nInE⟩ : Ptr).advBs (Q.blocks.take b) := rfl
theorem rowRel_inst (c : Ctx) (M : Mem) (Q : Program) (b jf t : Nat) :
    RowRel c M (Q.inst b jf t) ↔
      RowRel c M (instAt ⟨Q.start .K b, Q.start .E b⟩ (Q.blk b) jf t) := Iff.rfl
theorem rowAssert_inst (M : Mem) (Q : Program) (b jf t : Nat) :
    Program.RowAssert M (Q.inst b jf t) ↔
      Program.RowAssert M (instAt ⟨Q.start .K b, Q.start .E b⟩ (Q.blk b) jf t) := Iff.rfl
theorem holds_iff (Q : Program) (M : Mem) :
    Q.Holds M ↔ BlocksHold (ctxOf Q) M ⟨Q.nInK, Q.nInE⟩ Q.blocks := by
  rw [blocksHold_iff]
  constructor
  · intro h b hb jf hjf t ht
    have hi := (Q.mem_insts (Q.inst b jf t)).mpr ⟨b, hb, jf, by simpa [Program.blk] using hjf, t,
      by simpa [Program.blk] using ht, rfl⟩
    have := (rowDef_iff Q M _).mp (h _ hi)
    simpa [rowRel_inst, start_ptr, Program.blk] using this
  · intro h i hi
    obtain ⟨b, hb, jf, hjf, t, ht, rfl⟩ := (Q.mem_insts i).mp hi
    rw [rowDef_iff, rowRel_inst, start_ptr]
    exact h b hb jf (by simpa [Program.blk] using hjf) t (by simpa [Program.blk] using ht)
theorem asserts_iff (Q : Program) (M : Mem) :
    Q.Asserts M ↔ BlocksAssert M ⟨Q.nInK, Q.nInE⟩ Q.blocks := by
  rw [blocksAssert_iff]
  constructor
  · intro h b hb jf hjf t ht
    have hi := (Q.mem_insts (Q.inst b jf t)).mpr ⟨b, hb, jf, by simpa [Program.blk] using hjf, t,
      by simpa [Program.blk] using ht, rfl⟩
    simpa [rowAssert_inst, start_ptr, Program.blk] using h _ hi
  · intro h i hi
    obtain ⟨b, hb, jf, hjf, t, ht, rfl⟩ := (Q.mem_insts i).mp hi
    rw [rowAssert_inst, start_ptr]
    exact h b hb jf (by simpa [Program.blk] using hjf) t (by simpa [Program.blk] using ht)
def glueB (rs : List Row) (bs : List Block) : List Block :=
  if rs.isEmpty then bs else ⟨[], rs⟩ :: bs
theorem group_eq (δ : List Seg) : group δ = glueB (groupAux δ).1 (groupAux δ).2 := rfl
theorem groupAux_blk (B : Block) (δ : List Seg) :
    groupAux (.blk B :: δ) = ([], B :: glueB (groupAux δ).1 (groupAux δ).2) := rfl
theorem groupAux_row (r : Row) (δ : List Seg) :
    groupAux (.row r :: δ) =
      if decide (glueCap ≤ (groupAux δ).1.length) then
        ([r], glueB (groupAux δ).1 (groupAux δ).2)
      else (r :: (groupAux δ).1, (groupAux δ).2) := rfl
theorem rank_glue_succ (r : Row) (rs : List Row) (τ : Ty) (t : Nat) :
    Block.rank ⟨[], r :: rs⟩ τ (t + 1) = r.w τ + Block.rank ⟨[], rs⟩ τ t := by
  simp [Block.rank, List.take_succ_cons]
theorem advBs_glue (p : Ptr) (rs : List Row) : p.advBs [⟨[], rs⟩] = p.adv (rs.map .row) := by
  simp only [Ptr.advBs, Ptr.adv, segsW_eq_sum, Block.tw, Block.size, Block.lsize, List.sum_nil, pow_zero,
    Nat.mul_one, List.map_cons, List.map_nil, List.sum_cons, Nat.add_zero, List.map_map]
  rfl
theorem instAt_glue_zero (p : Ptr) (r : Row) (rs : List Row) :
    instAt p ⟨[], r :: rs⟩ 0 0 = rowInst p r := by
  simp [instAt, rowInst, Block.rank, unflat]
theorem instAt_glue_succ (p : Ptr) (r : Row) (rs : List Row) (t : Nat) :
    instAt p ⟨[], r :: rs⟩ 0 (t + 1) = instAt (p.adv [.row r]) ⟨[], rs⟩ 0 t := by
  simp only [instAt, rank_glue_succ, Ptr.adv, segsW_eq_sum, Seg.w, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Nat.mul_zero, List.getD_cons_succ, unflat]
  congr 1 <;> (clear * - p r rs t; omega)
theorem glue_iff (c : Ctx) (M : Mem) : ∀ (p : Ptr) (rs : List Row),
    BlockHolds c M p ⟨[], rs⟩ ↔ SegsHold c M p (rs.map .row)
  | p, [] => by simp [BlockHolds, SegsHold]
  | p, r :: rs => by
    have ih := glue_iff c M (p.adv [.row r]) rs
    simp only [List.map_cons, SegsHold, ← ih, BlockHolds, Block.size, Block.lsize, List.sum_nil,
      pow_zero, Nat.lt_one_iff, forall_eq, List.length_cons]
    constructor
    · intro h
      refine ⟨by simpa [instAt_glue_zero] using h 0 (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - rs; omega))), fun t ht => ?_⟩
      have := h (t + 1) (by (clear * - ht; omega))
      rwa [instAt_glue_succ] at this
    · rintro ⟨h0, h⟩ t ht
      rcases t with _ | t
      · rw [instAt_glue_zero]; exact h0
      · rw [instAt_glue_succ]; exact h t (by (clear * - ht; omega))
theorem glueA_iff (M : Mem) : ∀ (p : Ptr) (rs : List Row),
    BlockAsserts M p ⟨[], rs⟩ ↔ SegsAssert M p (rs.map .row)
  | p, [] => by simp [BlockAsserts, SegsAssert]
  | p, r :: rs => by
    have ih := glueA_iff M (p.adv [.row r]) rs
    simp only [List.map_cons, SegsAssert, ← ih, BlockAsserts, Block.size, Block.lsize, List.sum_nil,
      pow_zero, Nat.lt_one_iff, forall_eq, List.length_cons]
    constructor
    · intro h
      refine ⟨by simpa [instAt_glue_zero] using h 0 (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - rs; omega))), fun t ht => ?_⟩
      have := h (t + 1) (by (clear * - ht; omega))
      rwa [instAt_glue_succ] at this
    · rintro ⟨h0, h⟩ t ht
      rcases t with _ | t
      · rw [instAt_glue_zero]; exact h0
      · rw [instAt_glue_succ]; exact h t (by (clear * - ht; omega))
theorem blocksHold_glueB (c : Ctx) (M : Mem) (p : Ptr) (rs : List Row) (bs : List Block) :
    BlocksHold c M p (glueB rs bs) ↔
      SegsHold c M p (rs.map .row) ∧ BlocksHold c M (p.adv (rs.map .row)) bs := by
  unfold glueB
  rcases rs with _ | ⟨r, rs⟩
  · simp [SegsHold]
  · simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, BlocksHold, glue_iff, advBs_glue]
theorem blocksAssert_glueB (M : Mem) (p : Ptr) (rs : List Row) (bs : List Block) :
    BlocksAssert M p (glueB rs bs) ↔
      SegsAssert M p (rs.map .row) ∧ BlocksAssert M (p.adv (rs.map .row)) bs := by
  unfold glueB
  rcases rs with _ | ⟨r, rs⟩
  · simp [SegsAssert]
  · simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, BlocksAssert, glueA_iff, advBs_glue]
theorem advBs_blk (p : Ptr) (B : Block) : p.advBs [B] = p.adv [.blk B] := by
  simp [Ptr.advBs, Ptr.adv, segsW_eq_sum, Seg.w]
theorem groupAux_hold (c : Ctx) (M : Mem) : ∀ (p : Ptr) (δ : List Seg),
    SegsHold c M p δ ↔ SegsHold c M p ((groupAux δ).1.map .row) ∧
      BlocksHold c M (p.adv ((groupAux δ).1.map .row)) (groupAux δ).2
  | p, [] => by simp [SegsHold, BlocksHold, groupAux]
  | p, .row r :: δ => by
    rw [groupAux_row]
    split
    · simp only [SegsHold, List.map_cons, List.map_nil, and_true]
      rw [groupAux_hold c M _ δ, blocksHold_glueB]
    · simp only [SegsHold, List.map_cons]
      rw [groupAux_hold c M _ δ, Ptr.adv_cons p (.row r) ((groupAux δ).1.map .row), and_assoc]
  | p, .blk B :: δ => by
    rw [groupAux_blk]
    simp only [SegsHold, List.map_nil, Ptr.adv_nil, BlocksHold, true_and]
    rw [groupAux_hold c M _ δ, blocksHold_glueB, advBs_blk]
theorem groupAux_assert (M : Mem) : ∀ (p : Ptr) (δ : List Seg),
    SegsAssert M p δ ↔ SegsAssert M p ((groupAux δ).1.map .row) ∧
      BlocksAssert M (p.adv ((groupAux δ).1.map .row)) (groupAux δ).2
  | p, [] => by simp [SegsAssert, BlocksAssert, groupAux]
  | p, .row r :: δ => by
    rw [groupAux_row]
    split
    · simp only [SegsAssert, List.map_cons, List.map_nil, and_true]
      rw [groupAux_assert M _ δ, blocksAssert_glueB]
    · simp only [SegsAssert, List.map_cons]
      rw [groupAux_assert M _ δ, Ptr.adv_cons p (.row r) ((groupAux δ).1.map .row), and_assoc]
  | p, .blk B :: δ => by
    rw [groupAux_blk]
    simp only [SegsAssert, List.map_nil, Ptr.adv_nil, BlocksAssert, true_and]
    rw [groupAux_assert M _ δ, blocksAssert_glueB, advBs_blk]
theorem group_hold (c : Ctx) (M : Mem) (p : Ptr) (δ : List Seg) :
    BlocksHold c M p (group δ) ↔ SegsHold c M p δ := by
  rw [group_eq, blocksHold_glueB, groupAux_hold c M p δ]
theorem group_assert (M : Mem) (p : Ptr) (δ : List Seg) :
    BlocksAssert M p (group δ) ↔ SegsAssert M p δ := by
  rw [group_eq, blocksAssert_glueB, groupAux_assert M p δ]
theorem toProgram_holds {α : Type} (nK nE : Nat) (m : BM α) (M : Mem) :
    (toProgram nK nE m).Holds M ↔ SegsHold (ctxOf (toProgram nK nE m)) M ⟨nK, nE⟩ (m ⟨nK, nE⟩).2 := by
  rw [holds_iff]; exact group_hold _ M _ _
theorem toProgram_asserts {α : Type} (nK nE : Nat) (m : BM α) (M : Mem) :
    (toProgram nK nE m).Asserts M ↔ SegsAssert M ⟨nK, nE⟩ (m ⟨nK, nE⟩).2 := by
  rw [asserts_iff]; exact group_assert M _ _
end Lvm.Loop.Build
end ScopeLvmQBuildSem
section ScopeLvmTypedLayout
set_option autoImplicit false
namespace Lvm.Typed
open Lvm.Loop
abbrev xVars : ℕ := 20
abbrev yVars : ℕ := 21
inductive YSrc where
  | com
  | sflat
  | pub
  | sigma
  | ks
  | qlt
  | one
  deriving DecidableEq, Repr, Inhabited
structure YReg where
  base : ℕ
  log : ℕ
  src : YSrc
  deriving DecidableEq, Repr, Inhabited
inductive CSrc where
  | slot (s : ℕ)
  | load (args : List Addr)
  | alias (tgt : List ℕ)
  deriving DecidableEq, Repr, Inhabited
structure RChunk where
  s0 : ℕ
  n : ℕ
  bases : List ℕ
  deriving DecidableEq, Repr, Inhabited
structure DReg where
  ty : Ty
  lo : ℕ
  n : ℕ
  bases : List ℕ
  lanes : ℕ := 1
  laneBases : List ℕ := []
  deriving DecidableEq, Repr, Inhabited
def DReg.word (d : DReg) (n m : ℕ) : ℕ :=
  if d.lanes ≤ 1 then d.bases.getD m 0 + (n - d.lo)
  else d.laneBases.getD ((n - d.lo) % d.lanes) 0 + (n - d.lo) / d.lanes
structure BLay where
  dims : List ℕ
  stK : ℕ
  stE : ℕ
  twK : ℕ
  twE : ℕ
  srcK : List CSrc
  srcE : List CSrc
  chK : List RChunk
  chE : List RChunk
  cr : List (Option ℕ)
  deriving DecidableEq, Repr, Inhabited
namespace BLay
variable (B : BLay)
def l : ℕ := B.dims.sum
def st : Ty → ℕ
  | .K => B.stK
  | .E => B.stE
def tw : Ty → ℕ
  | .K => B.twK
  | .E => B.twE
def ch : Ty → List RChunk
  | .K => B.chK
  | .E => B.chE
def slotWord (τ : Ty) (s jf m : ℕ) : ℕ :=
  match (B.ch τ).find? fun c ↦ decide (c.s0 ≤ s ∧ s < c.s0 + c.n) with
  | some c => c.bases.getD m 0 + (s - c.s0) * 2 ^ B.l + jf
  | none => 0
end BLay
inductive AOp where
  | word (base stride : ℕ)
  | cell (a : Addr)
  | one
  deriving DecidableEq, Repr, Inhabited
structure ARow where
  ops : List (ℕ × AOp × FE)
  deriving Inhabited
structure ABlk where
  l : ℕ
  rows : List ARow
  deriving Inhabited
structure XChunk where
  blk : ℕ
  l : ℕ
  r0 : ℕ
  n : ℕ
  base : ℕ
  deriving DecidableEq, Repr, Inhabited
def XChunk.top (c : XChunk) : ℕ := c.base + c.n * 2 ^ c.l
structure Lay where
  nInK : ℕ
  nInE : ℕ
  inp : List DReg
  dense : List DReg
  blocks : List BLay
  aux : List ABlk
  xs : List XChunk
  one : ℕ
  yregs : List YReg
  cst : List (ℕ × List FK) := []
  deriving Inhabited
namespace Lay
variable (lay : Lay)
def cst? (n : ℕ) : Option FK :=
  (lay.cst.find? fun r ↦ decide (r.1 ≤ n ∧ n < r.1 + r.2.length)).map fun r ↦ r.2.getD (n - r.1) 0
def dreg? (τ : Ty) (n : ℕ) : Option DReg :=
  (lay.dense ++ lay.inp).find? fun d ↦ d.ty == τ && decide (d.lo ≤ n ∧ n < d.lo + d.n)
def wordD (τ : Ty) (n m : ℕ) : ℕ :=
  match lay.dreg? τ n with
  | some d => d.word n m
  | none => 0
def owner? (τ : Ty) (n : ℕ) : Option ℕ :=
  (List.range lay.blocks.length).find? fun b ↦
    let B := lay.blocks.getD b default
    decide (B.st τ ≤ n ∧ n < B.st τ + B.tw τ * 2 ^ B.l)
def wordC (B : BLay) (τ : Ty) (n s jf m : ℕ) : ℕ :=
  match lay.dreg? τ n with
  | some d => d.word n m
  | none => B.slotWord τ s jf m
def wordK (n : ℕ) : ℕ :=
  match lay.owner? .K n with
  | some b =>
    let B := lay.blocks.getD b default
    let off := n - B.stK
    match B.srcK.getD (off % B.twK) default with
    | .slot s => lay.wordC B .K n s (off / B.twK) 0
    | .alias tgt => lay.wordD .K (tgt.getD (off / B.twK) 0) 0
    | .load _ => 0
  | none => lay.wordD .K n 0
def wordE (n m : ℕ) : ℕ :=
  match lay.owner? .E n with
  | some b =>
    let B := lay.blocks.getD b default
    let off := n - B.stE
    match B.srcE.getD (off % B.twE) default with
    | .slot s => lay.wordC B .E n s (off / B.twE) m
    | .load args => lay.wordK ((args.getD m default).at (unflat B.dims (off / B.twE)))
    | .alias _ => 0
  | none => lay.wordD .E n m
def xchunk? (b r : ℕ) : Option XChunk :=
  lay.xs.find? fun c ↦ c.blk == b && decide (c.r0 ≤ r ∧ r < c.r0 + c.n)
def slotR (b r jf : ℕ) : ℕ :=
  match lay.xchunk? b r with
  | some c => c.base + (r - c.r0) * 2 ^ c.l + jf
  | none => 0
def slot (b t jf : ℕ) : ℕ :=
  match (lay.blocks.getD b default).cr.getD t none with
  | some r => lay.slotR b r jf
  | none => 0
def auxSlot (k r j : ℕ) : ℕ := lay.slotR (lay.blocks.length + k) r j
end Lay
def memOf (lay : Lay) (z : ℕ → FK) : Mem :=
  ⟨fun n ↦ (lay.cst? n).getD (z (lay.wordK n)), fun n ↦
    FE.ofK (z (lay.wordE n 0)) + FE.y * FE.ofK (z (lay.wordE n 1)) +
      FE.y * FE.y * FE.ofK (z (lay.wordE n 2))⟩
def Row.isCon (r : Row) : Bool :=
  match r.op with
  | .muladd => true
  | .lin .. => true
  | .assert0 => true
  | .fixmul => true
  | .e2 _ false => true
  | _ => false
def srcOk (r : Row) (size nInK : ℕ) : CSrc → Bool
  | .slot _ => r.op.kind != .loadE
  | .load args => r.op.kind == .loadE && r.ty == .E && args == r.args && args.all (·.ty == .K)
  | .alias tgt => r.op.kind == .readd && r.ty == .K && tgt.length == size && tgt.all (· < nInK)
def tplOk (size nInK : ℕ) : List Row → List (Option ℕ) → List CSrc → List CSrc → ℕ → Bool
  | [], cr, sK, sE, _ => cr.isEmpty && sK.isEmpty && sE.isEmpty
  | _ :: _, [], _, _, _ => false
  | r :: rs, c :: cr, sK, sE, rC =>
    let okC := c == (if Row.isCon r then some rC else none)
    let rC' := if Row.isCon r then rC + 1 else rC
    match r.writes, sK, sE with
    | some .K, s :: sK', _ => okC && srcOk r size nInK s && tplOk size nInK rs cr sK' sE rC'
    | some .E, _, s :: sE' => okC && srcOk r size nInK s && tplOk size nInK rs cr sK sE' rC'
    | none, _, _ => okC && tplOk size nInK rs cr sK sE rC'
    | _, _, _ => false
def nCon (B : Block) : ℕ := (B.tpl.filter Row.isCon).length
def chunksCover (l : ℕ) : List XChunk → ℕ → ℕ → Bool
  | [], r, n => r == n
  | c :: cs, r, n => c.l == l && c.r0 == r && 0 < c.n && chunksCover l cs (r + c.n) n
def xsSorted : List XChunk → Bool
  | [] => true
  | [c] => decide (c.top ≤ 2 ^ xVars)
  | c :: c' :: cs => decide (c.top ≤ c'.base) && xsSorted (c' :: cs)
def yregsSorted : List YReg → Bool
  | [] => true
  | [r] => decide (r.base % 2 ^ r.log = 0 ∧ r.base + 2 ^ r.log ≤ 2 ^ yVars)
  | r :: r' :: rs => decide (r.base % 2 ^ r.log = 0 ∧ r.base + 2 ^ r.log ≤ r'.base) && yregsSorted (r' :: rs)
def dregFits (d : DReg) : Bool :=
  if d.lanes ≤ 1 then d.bases.length == d.ty.limbs && d.bases.all fun b ↦ decide (b + d.n ≤ 2 ^ yVars)
  else d.ty == .K && d.n % d.lanes == 0 && d.laneBases.length == d.lanes &&
    d.laneBases.all fun b ↦ decide (b + d.n / d.lanes ≤ 2 ^ yVars)
def chFits (l : ℕ) (τ : Ty) (c : RChunk) : Bool :=
  c.bases.length == τ.limbs && c.bases.all fun b ↦ decide (b + c.n * 2 ^ l ≤ 2 ^ yVars)
def blocksOk (nInK : ℕ) (xs : List XChunk) : ℕ → ℕ → ℕ → List BLay → List Block → Bool
  | _, _, _, [], [] => true
  | b, sK, sE, B :: Bs, Bq :: Bqs =>
    B.dims == Bq.dims && B.stK == sK && B.stE == sE && B.twK == Bq.tw .K && B.twE == Bq.tw .E &&
      tplOk Bq.size nInK Bq.tpl B.cr B.srcK B.srcE 0 &&
      B.chK.all (chFits B.l .K) && B.chE.all (chFits B.l .E) &&
      chunksCover B.l (xs.filter (·.blk == b)) 0 (nCon Bq) &&
      blocksOk nInK xs (b + 1) (sK + B.twK * Bq.size) (sE + B.twE * Bq.size) Bs Bqs
  | _, _, _, _, _ => false
def aopFits (l : ℕ) : AOp → Bool
  | .word base stride => decide (base + stride * (2 ^ l - 1) < 2 ^ yVars)
  | _ => true
def auxOk (xs : List XChunk) : ℕ → List ABlk → Bool
  | _, [] => true
  | k, A :: As =>
    A.rows.all (fun r ↦ r.ops.all fun e ↦ decide (e.1 < 4) && aopFits A.l e.2.1) &&
      chunksCover A.l (xs.filter (·.blk == k)) 0 A.rows.length && auxOk xs (k + 1) As
def cstMiss (cst : List (ℕ × List FK)) (lo hi : ℕ) : Bool := cst.all fun r ↦ hi < r.1 || r.1 + r.2.length ≤ lo
def cstOk (cst : List (ℕ × List FK)) (nInK : ℕ) (blocks : List BLay) (Qb : List Block) : Bool :=
  cst.all (fun r ↦ decide (r.1 + r.2.length ≤ nInK)) &&
    (Qb.all fun B ↦ B.tpl.all fun r ↦ r.op.kind != .loadE || r.args.all fun a ↦
      cstMiss cst a.base (a.base + dot a.strides (B.dims.map fun d ↦ 2 ^ d - 1))) &&
    blocks.all fun B ↦ B.srcK.all fun s ↦ match s with
      | .alias tgt => tgt.all fun n ↦ cstMiss cst n n
      | _ => true
namespace Lay
variable (lay : Lay)
def okB (Q : Program) : Bool :=
  lay.nInK == Q.nInK && lay.nInE == Q.nInE && lay.blocks.length == Q.blocks.length &&
    blocksOk lay.nInK lay.xs 0 Q.nInK Q.nInE lay.blocks Q.blocks &&
    auxOk lay.xs lay.blocks.length lay.aux &&
    xsSorted lay.xs && yregsSorted lay.yregs &&
    lay.inp.all dregFits && lay.dense.all dregFits && decide (lay.one < 2 ^ yVars) &&
    cstOk lay.cst lay.nInK lay.blocks Q.blocks
def Ok (Q : Program) : Prop := lay.okB Q = true
end Lay
end Lvm.Typed
end ScopeLvmTypedLayout
section ScopeLvmQBuildWf
set_option autoImplicit false
namespace Lvm.Loop.Build
open Lvm.Loop
def BlocksOk : Ptr → List Block → Prop
  | _, [] => True
  | p, B :: bs => blockOkAt p B = true ∧ BlocksOk (p.advBs [B]) bs
theorem blocksOk_iff : ∀ (p : Ptr) (bs : List Block),
    BlocksOk p bs ↔ ∀ b < bs.length, blockOkAt (p.advBs (bs.take b)) (bs.getD b default) = true
  | p, [] => by simp [BlocksOk]
  | p, B :: bs => by
    simp only [BlocksOk, blocksOk_iff _ bs, List.length_cons]
    constructor
    · rintro ⟨h0, h⟩ b hb
      rcases b with _ | b
      · simpa [Ptr.advBs] using h0
      · have := h b (by omega)
        simpa [List.take_succ_cons, Ptr.advBs_cons p B (bs.take b)] using this
    · intro h
      refine ⟨by simpa [Ptr.advBs] using h 0 (by omega), fun b hb => ?_⟩
      have := h (b + 1) (by omega)
      simpa [List.take_succ_cons, Ptr.advBs_cons p B (bs.take b)] using this
theorem ptr_at_start (Q : Program) (b : Nat) (τ : Ty) :
    (⟨Q.start .K b, Q.start .E b⟩ : Ptr).at τ = Q.start τ b := by cases τ <;> rfl
theorem rowOk_eq (Q : Program) (b : Nat) (B : Block) (t : Nat) (r : Row) :
    Q.rowOk b B t r = rowOkC (fun τ => (⟨Q.start .K b, Q.start .E b⟩ : Ptr).at τ + B.rank τ t)
      B.dims B.tw r := by
  simp only [ptr_at_start]; rfl
theorem wf_of_blocksOk (Q : Program) (h : BlocksOk ⟨Q.nInK, Q.nInE⟩ Q.blocks) : Q.wf = true := by
  rw [blocksOk_iff] at h
  simp only [Program.wf, List.all_eq_true, List.mem_range]
  intro b hb t ht
  have := h b hb
  rw [← start_ptr] at this
  simp only [blockOkAt, List.all_eq_true, List.mem_range] at this
  rw [rowOk_eq]
  exact this t (by simpa [Program.blk] using ht)
end Lvm.Loop.Build
end ScopeLvmQBuildWf
section ScopeLvmWiringKT
set_option autoImplicit false
namespace Lvm.Typed
open Lvm.Loop
structure Ent where
  o : ℕ
  x : ℕ
  y : ℕ
  c : FE
  deriving DecidableEq, Inhabited
def tagE (o x : ℕ) (l : List (ℕ × FE)) : List Ent := l.map fun p ↦ ⟨o, x, p.1, p.2⟩
inductive TSrc where
  | row (b t : ℕ)
  | aux (k r : ℕ)
  deriving DecidableEq, Repr, Inhabited
end Lvm.Typed
end ScopeLvmWiringKT
end BroadPackedBundle0091
section BroadLvmSelfEval
section
namespace Lvm.Loop
open FE Program
namespace Program
variable (Q : Program)
end Program
end Lvm.Loop
end
namespace Lvm.Loop
open FE Program
end Lvm.Loop
end BroadLvmSelfEval
