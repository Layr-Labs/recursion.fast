import Lvm6XDescFold
import Subfield32MachineOps
import Subfield32Code
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 1200000
namespace Lvm6.Subfield32.Fold

open Lvm6.X (rdE2 HoldsW foldArith bitsToNat_cons')
open Lvm6.Subfield32.Machine
open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset Lvm6.Whir LeanVM.Parameters LeanVM.Protocol.Whir

attribute [local irreducible] entryK storeM

/-! ## The straight-line kit -/

/-- The registers the kit tracks: the constants and every register from `9`. -/
def Trk (r : ℕ) : Prop := r < regs ∧ (r < 4 ∨ 9 ≤ r)

/-- A straight-line operation. -/
inductive SOp where
  | cst (d : ℕ) (w : Word)
  | op (o : XOp) (d a b : ℕ)
  | mul (d a b : ℕ)
  | ld (d a : ℕ)
  | point (d : ℕ)

namespace SOp

/-- The operation as `XIR`. -/
def ir : SOp → XIR
  | cst d w => .blk [.const d w]
  | op o d a b => .blk [.op o d a b]
  | mul d a b => .blk (mulKC d a b)
  | point d => basisCode d gates
  | ld d a => .load d a

/-- Its registers are tracked. -/
def Ok : SOp → Prop
  | cst d _ => 9 ≤ d ∧ d < regs
  | op _ d a b => 9 ≤ d ∧ d < regs ∧ Trk a ∧ Trk b
  | mul d a b => 9 ≤ d ∧ d < regs ∧ 9 ≤ a ∧ 9 ≤ b ∧ a < regs ∧ b < regs
  | point d => 9 ≤ d ∧ d < regs
  | ld d a => 9 ≤ d ∧ d < regs ∧ Trk a

/-- One operation on the register file `f`, the heap read through `H`. -/
def step (H : ℕ → Word) (f : ℕ → Word) : SOp → ℕ → Word
  | cst d w => Function.update f d w
  | op o d a b => Function.update f d (o.eval (f a) (f b))
  | mul d a b => Function.update f d (mulKW (f a) (f b))
  | point d => Function.update f d (toWord (encode (f d).toNat))
  | ld d a => Function.update f d (H (f a).toNat)

/-- A load reads the heap. -/
def LdOk (f : ℕ → Word) : SOp → Prop
  | ld _ a => regs ≤ (f a).toNat
  | _ => True

end SOp

/-- The operations in order. -/
def sIR : List SOp → XIR
  | [] => .blk []
  | o :: os => .seq o.ir (sIR os)

/-- The pure run on the register file. -/
def sRun (H : ℕ → Word) : List SOp → (ℕ → Word) → ℕ → Word
  | [], f => f
  | o :: os, f => sRun H os (o.step H f)

/-- Every load of the run reads the heap. -/
def sLd (H : ℕ → Word) : List SOp → (ℕ → Word) → Prop
  | [], _ => True
  | o :: os, f => o.LdOk f ∧ sLd H os (o.step H f)

private theorem basis_out_free (d : Nat) : ∀ gs, hasOut (basisCode d gs) = false
  | [] => rfl
  | g :: gs => by simp [basisCode, hasOut, basis_out_free d gs]

private theorem basis_noloop (d : Nat) : ∀ gs, NoLoopT (basisCode d gs)
  | [] => trivial
  | g :: gs => ⟨trivial, basis_noloop d gs⟩

private theorem basis_outs (d t : Nat) : ∀ gs, outs (basisCode d gs) t = 0
  | [] => rfl
  | g :: gs => by simp [basisCode, outs, basis_outs d t gs]

private theorem basis_below {b d : Nat} (hd : d < b) (hb : 9 ≤ b) :
    ∀ gs, AllBelow b (basisCode d gs)
  | [] => by simp [basisCode, AllBelow]
  | g :: gs => by
    refine ⟨?_, basis_below hd hb gs⟩
    simp [AllBelow, shearCode, Prim.dst]; omega

private theorem gates_writes (d r : Nat) :
    Writes (basisCode d gates) r ↔ r = d ∨ r = 7 ∨ r = 8 := by
  constructor
  · intro h
    by_contra! hf
    exact basis_no_write d r hf.1 hf.2.1 hf.2.2 gates h
  · have base : ∀ j r, (r = j ∨ r = 7 ∨ r = 8) → Writes (basisCode j gates) r := by
      intro j i h
      change Writes (.seq (.blk (shearCode j (gates.head (by decide)))) (basisCode j gates.tail)) i
      apply Or.inl
      rcases h with h | h | h <;> subst i <;> simp [Writes, shearCode, Prim.dst]
    exact base d r

theorem sOp_sem (I : Array Word) (s : St) (hM : Inv s.M) (o : SOp) (ho : o.Ok) (H f : ℕ → Word)
    (hf : ∀ r, Trk r → rd s.M r = f r) (hH : ∀ x, regs ≤ x → rd s.M x = H x) (hl : o.LdOk f) :
    (∀ r, Trk r → rd (semXIR I o.ir s).M r = o.step H f r) ∧
      (∀ x, regs ≤ x → rd (semXIR I o.ir s).M x = rd s.M x) ∧ Inv (semXIR I o.ir s).M ∧
      (semXIR I o.ir s).o = s.o := by
  have hs : regs ≤ s.M.size := hM.1
  cases o with
  | cst d w =>
    obtain ⟨h1, h2⟩ := ho
    refine ⟨fun r hr ↦ ?_, fun x hx ↦ ?_, inv_sem I (P := .blk [.const d w]) (by
      simp only [WF, List.mem_cons, List.mem_nil_iff, or_false, forall_eq, Prim.dst]; omega) hM, rfl⟩
    · rw [show semXIR I (SOp.cst d w).ir s = ⟨(Prim.const d w).run s.M, s.o⟩ from rfl]
      simp only [Prim.run, SOp.step, rd_set, Function.update_apply]
      by_cases e : r = d
      · subst e; simp [show r < s.M.size by omega]
      · rw [if_neg (by omega), if_neg e, hf r hr]
    · rw [show semXIR I (SOp.cst d w).ir s = ⟨(Prim.const d w).run s.M, s.o⟩ from rfl]
      exact rd_set_ne (by omega)
  | op o d a b =>
    obtain ⟨h1, h2, ha, hb⟩ := ho
    refine ⟨fun r hr ↦ ?_, fun x hx ↦ ?_, inv_sem I (P := .blk [.op o d a b]) (by
      simp only [WF, List.mem_cons, List.mem_nil_iff, or_false, forall_eq, Prim.dst]; omega) hM, rfl⟩
    · rw [show semXIR I (SOp.op o d a b).ir s = ⟨(Prim.op o d a b).run s.M, s.o⟩ from rfl]
      simp only [Prim.run, SOp.step, rd_set, Function.update_apply, hf a ha, hf b hb]
      by_cases e : r = d
      · subst e; simp [show r < s.M.size by omega]
      · rw [if_neg (by omega), if_neg e, hf r hr]
    · rw [show semXIR I (SOp.op o d a b).ir s = ⟨(Prim.op o d a b).run s.M, s.o⟩ from rfl]
      exact rd_set_ne (by omega)
  | mul d a b =>
    obtain ⟨h1, h2, ha, hb, ha', hb'⟩ := ho
    have hI : Inv (runPrims (mulKC d a b) s.M) := mulKC_inv d a b (by omega) hM
    rw [show semXIR I (SOp.mul d a b).ir s = ⟨runPrims (mulKC d a b) s.M, s.o⟩ from rfl]
    dsimp only
    refine ⟨fun r hr ↦ ?_, fun x hx ↦ ?_, hI, rfl⟩
    · simp only [SOp.step, Function.update_apply]
      by_cases e : r = d
      · subst e
        rw [if_pos rfl, mulKC_run hM h1 h2 ha hb, hf a ⟨ha', Or.inr ha⟩, hf b ⟨hb', Or.inr hb⟩]
      · rw [if_neg e, mulKC_frame d a b (by rcases hr.2 with h | h <;> omega) e, hf r hr]
    · exact mulKC_frame d a b (by simp only [regs] at hx; omega) (by omega) s.M
  | point d =>
    obtain ⟨hd, hd'⟩ := ho
    refine ⟨fun r hr ↦ ?_, fun x hx ↦ ?_, inv_sem I (basis_wf d hd gates) hM,
      sem_o I _ s (basis_out_free d gates)⟩
    · simp only [SOp.step, Function.update_apply]
      by_cases h : r = d
      · subst r
        rw [if_pos rfl, SOp.ir, basis_sem d hd hd' gates gates_bounded I s hM,
          hf d ⟨hd', Or.inr hd⟩]
        rfl
      · rw [if_neg h, SOp.ir, basis_frame d r hd hd' (by rcases hr.2 with t | t <;> omega) h gates I s hM,
          hf r hr]
    · exact basis_frame d x hd hd' (Or.inr (by unfold regs at hx; omega)) (by omega) gates I s hM
  | ld d a =>
    obtain ⟨h1, h2, ha⟩ := ho
    have hI : Inv (s.M.setIfInBounds d (rd s.M (rd s.M a).toNat)) :=
      inv_sem I (P := .load d a) (by simp only [WF]; omega) hM
    rw [show semXIR I (SOp.ld d a).ir s = ⟨s.M.setIfInBounds d (rd s.M (rd s.M a).toNat), s.o⟩ from rfl]
    dsimp only
    refine ⟨fun r hr ↦ ?_, fun x hx ↦ ?_, hI, rfl⟩
    · simp only [SOp.step, rd_set, Function.update_apply, hf a ha]
      by_cases e' : r = d
      · subst e'
        simp only [SOp.LdOk] at hl
        simp [show r < s.M.size by omega, hH _ hl]
      · rw [if_neg (by omega), if_neg e', hf r hr]
    · exact rd_set_ne (by omega)

/-- **The kit on the machine.** -/
theorem sIR_sem (I : Array Word) (H : ℕ → Word) :
    ∀ (os : List SOp) (s : St) (f : ℕ → Word), Inv s.M → (∀ o ∈ os, o.Ok) →
      (∀ r, Trk r → rd s.M r = f r) → (∀ x, regs ≤ x → rd s.M x = H x) → sLd H os f →
      (∀ r, Trk r → rd (semXIR I (sIR os) s).M r = sRun H os f r) ∧
        (∀ x, regs ≤ x → rd (semXIR I (sIR os) s).M x = rd s.M x) ∧ Inv (semXIR I (sIR os) s).M ∧
        (semXIR I (sIR os) s).o = s.o
  | [], s, f, hM, _, hf, _, _ => ⟨fun r hr ↦ hf r hr, fun _ _ ↦ rfl, hM, rfl⟩
  | o :: os, s, f, hM, hok, hf, hH, hl => by
    obtain ⟨a1, a2, a3, a4⟩ := sOp_sem I s hM o (hok o List.mem_cons_self) H f hf hH hl.1
    obtain ⟨b1, b2, b3, b4⟩ := sIR_sem I H os (semXIR I o.ir s) (o.step H f) a3
      (fun o' ho' ↦ hok o' (List.mem_cons_of_mem _ ho')) a1 (fun x hx ↦ (a2 x hx).trans (hH x hx)) hl.2
    refine ⟨fun r hr ↦ b1 r hr, fun x hx ↦ (b2 x hx).trans (a2 x hx), b3, b4.trans a4⟩

theorem size_sIR (I : Array Word) (os : List SOp) (s : St) : (semXIR I (sIR os) s).M.size = s.M.size :=
  size_sem I _ s

/-- The kit's cost: one step per operation (13 per product), one per `seq`, one for the end. -/
def sCost : List SOp → ℕ
  | [] => 1
  | .point .. :: os => 1874 + sCost os
  | .mul .. :: os => 14 + sCost os
  | _ :: os => 2 + sCost os

theorem cost_sIR : ∀ (os : List SOp) (t : ℕ), cost (sIR os) t = sCost os
  | [], _ => rfl
  | .cst .. :: os, t => by simp only [sIR, SOp.ir, cost, blkSteps, cost_sIR os t, sCost]; simp; omega
  | .op .. :: os, t => by simp only [sIR, SOp.ir, cost, blkSteps, cost_sIR os t, sCost]; simp; omega
  | .mul .. :: os, t => by simp only [sIR, SOp.ir, cost, blkSteps, len_mulKC, cost_sIR os t, sCost]; simp; omega
  | .point d :: os, t => by simp only [sIR, SOp.ir, cost, basis_cost, cost_sIR os t, sCost, show gates.length = 156 by decide]; omega
  | .ld .. :: os, t => by simp only [sIR, SOp.ir, cost, cost_sIR os t, sCost]; omega

/-- The kit's size. -/
def sSize : List SOp → ℕ
  | [] => 1
  | .point .. :: os => 1874 + sSize os
  | .mul .. :: os => 14 + sSize os
  | _ :: os => 2 + sSize os

theorem sizeIR_sIR : ∀ os : List SOp, sizeIR (sIR os) = sSize os
  | [] => rfl
  | .cst .. :: os => by simp only [sIR, SOp.ir, sizeIR, blkSteps, sizeIR_sIR os, sSize]; simp; omega
  | .op .. :: os => by simp only [sIR, SOp.ir, sizeIR, blkSteps, sizeIR_sIR os, sSize]; simp; omega
  | .mul .. :: os => by simp only [sIR, SOp.ir, sizeIR, blkSteps, len_mulKC, sizeIR_sIR os, sSize]; simp; omega
  | .point d :: os => by simp only [sIR, SOp.ir, sizeIR, basis_size, sizeIR_sIR os, sSize, show gates.length = 156 by decide]; omega
  | .ld .. :: os => by simp only [sIR, SOp.ir, sizeIR, sizeIR_sIR os, sSize]; omega

theorem noLoopT_sIR : ∀ os : List SOp, NoLoopT (sIR os)
  | [] => trivial
  | o :: os => ⟨by cases o <;> first | exact basis_noloop _ gates | trivial, noLoopT_sIR os⟩

theorem outs_sIR : ∀ (os : List SOp) (t : ℕ), outs (sIR os) t = 0
  | [], _ => rfl
  | o :: os, t => by cases o <;> simp [sIR, SOp.ir, outs, basis_outs, outs_sIR os t]

/-- The destination. -/
def SOp.dst : SOp → ℕ
  | .cst d _ => d
  | .op _ d _ _ => d
  | .mul d _ _ => d
  | .ld d _ => d
  | .point d => d

/-- A product (it also writes the scratch `5 … 8`). -/
def SOp.isMul : SOp → Prop
  | .mul .. => True
  | _ => False

/-- The cells an operation names. -/
def SOp.Wr (o : SOp) (r : ℕ) : Prop := r = o.dst ∨ (match o with | .point _ => r = 7 ∨ r = 8 | _ => o.isMul ∧ 5 ≤ r ∧ r < 9)

theorem writes_sIR_iff : ∀ (os : List SOp) (r : ℕ), Writes (sIR os) r ↔ ∃ o ∈ os, o.Wr r
  | [], r => by simp [sIR, Writes]
  | o :: os, r => by
    rw [sIR, Writes, writes_sIR_iff os r]
    simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left]
    apply or_congr_left
    cases o with
    | point d => exact gates_writes d r
    | cst d w => simp [SOp.ir, Writes, Prim.dst, SOp.Wr, SOp.dst, SOp.isMul, eq_comm]
    | op o d a b => simp [SOp.ir, Writes, Prim.dst, SOp.Wr, SOp.dst, SOp.isMul, eq_comm]
    | ld d a => simp [SOp.ir, Writes, SOp.Wr, SOp.dst, SOp.isMul]
    | mul d a b =>
      simp only [SOp.ir, Writes, SOp.Wr, SOp.dst, SOp.isMul, true_and]
      constructor
      · rintro ⟨p, hp, rfl⟩
        rcases mulKC_dst d a b p hp with h | h
        · exact Or.inl h
        · exact Or.inr h
      · rintro (rfl | ⟨h5, h9⟩)
        · exact ⟨.op .xor r 7 8, by simp [mulKC, redC], rfl⟩
        · simp only [mulKC, redC, List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff,
            or_false, exists_eq_or_imp, Prim.dst, exists_eq_left]
          omega

theorem wf_sIR : ∀ os : List SOp, (∀ o ∈ os, o.Ok) → WF (sIR os)
  | [], _ => by simp [sIR, WF]
  | o :: os, h => by
    refine ⟨?_, wf_sIR os fun o' ho' ↦ h o' (List.mem_cons_of_mem _ ho')⟩
    have ho := h o List.mem_cons_self
    cases o with
    | point d => exact basis_wf d ho.1 gates
    | cst d w =>
      have := ho.1
      simp only [SOp.ir, WF, List.mem_cons, List.mem_nil_iff, or_false, forall_eq, Prim.dst]
      omega
    | op o d a b =>
      have := ho.1
      simp only [SOp.ir, WF, List.mem_cons, List.mem_nil_iff, or_false, forall_eq, Prim.dst]
      omega
    | ld d a =>
      have := ho.1
      simp only [SOp.ir, WF]
      omega
    | mul d a b =>
      have := ho.1
      intro p hp
      rcases mulKC_dst d a b p hp with h' | h' <;> omega

theorem allBelow_sIR {b : ℕ} (hb : 9 ≤ b) : ∀ os : List SOp, (∀ o ∈ os, SOp.dst o < b) →
    AllBelow b (sIR os)
  | [], _ => by simp [sIR, AllBelow]
  | o :: os, h => by
    refine ⟨?_, allBelow_sIR hb os fun o' ho' ↦ h o' (List.mem_cons_of_mem _ ho')⟩
    have ho := h o List.mem_cons_self
    cases o with
    | point d => exact basis_below ho hb gates
    | cst d w => simpa [SOp.ir, AllBelow, Prim.dst, SOp.dst] using ho
    | op o d a b => simpa [SOp.ir, AllBelow, Prim.dst, SOp.dst] using ho
    | ld d a => simpa [SOp.ir, AllBelow, SOp.dst] using ho
    | mul d a b =>
      intro p hp
      simp only [SOp.dst] at ho
      rcases mulKC_dst d a b p hp with h' | h' <;> omega

/-! ## The fold program -/

/-- Fold registers. -/ def fC : ℕ := 210
/-- A fold register. -/ def fNn : ℕ := 211
/-- A fold register. -/ def fK : ℕ := 212
/-- A fold register. -/ def fP : ℕ := 213
/-- A fold register. -/ def fQ : ℕ := 214
/-- A fold register. -/ def fM : ℕ := 215
/-- A fold register. -/ def fX : ℕ := 216
/-- A fold register. -/ def fA0 : ℕ := 217
/-- A fold register. -/ def fA1 : ℕ := 218
/-- A fold register. -/ def fB0 : ℕ := 219
/-- A fold register. -/ def fB1 : ℕ := 220
/-- A fold register. -/ def fT : ℕ := 221
/-- A fold register. -/ def fa0 : ℕ := 222
/-- A fold register. -/ def fa1 : ℕ := 223
/-- A fold register. -/ def fb0 : ℕ := 224
/-- A fold register. -/ def fb1 : ℕ := 225
/-- A fold register. -/ def fc0 : ℕ := 226
/-- A fold register. -/ def fc1 : ℕ := 227
/-- A fold register. -/ def ft0 : ℕ := 228
/-- A fold register. -/ def ft1 : ℕ := 229
/-- A fold register. -/ def ft2 : ℕ := 230
/-- A fold register. -/ def ft3 : ℕ := 231
/-- A fold register. -/ def ft4 : ℕ := 232
/-- A fold register. -/ def fG : ℕ := 233
/-- A fold register. -/ def fV : ℕ := 234
/-- A fold register. -/ def fW : ℕ := 235
/-- A fold register. -/ def f4 : ℕ := 236
/-- A fold register. -/ def f2 : ℕ := 237
/-- A fold register. -/ def fQ1 : ℕ := 238

/-- The prologue: pointers, constants, the challenges `α` (`fA0`, `fA1`) and `β` (`fB0`, `fB1`). -/
def foldPro (m inB outB chA K : ℕ) : List SOp :=
  [.cst fP (toWord inB), .cst fQ (toWord outB), .cst fK (toWord 0), .cst fM (toWord m), .cst fG (toWord 2), .cst f4 (toWord 4), .cst f2 (toWord 2),
    .cst fNn (toWord K), .cst fT (toWord chA), .ld fA0 fT, .op .add fT fT cOne, .ld fA1 fT, .op .add fT fT cOne,
    .ld fB0 fT, .op .add fT fT cOne, .ld fB1 fT]

/-- One position-lane: the loads, `x = k >> m`, `c = α + βx`, `out = b + c·a` (7 products). -/
def foldPre : List SOp :=
  [.ld fa0 fP, .op .add fT fP cOne, .ld fa1 fT, .op .add fT fT cOne, .ld fb0 fT, .op .add fT fT cOne, .ld fb1 fT,
    .op .shr fX fK fM, .point fX, .mul fc0 fB0 fX, .op .xor fc0 fc0 fA0, .mul fc1 fB1 fX, .op .xor fc1 fc1 fA1,
    .mul ft0 fc0 fa0, .mul ft1 fc1 fa1, .mul ft2 fc0 fa1, .mul ft3 fc1 fa0, .mul ft4 fG ft1,
    .op .xor fV ft0 ft1, .op .xor fV fV fb0, .op .xor fW ft2 ft3, .op .xor fW fW ft4, .op .xor fW fW fb1,
    .op .add fQ1 fQ cOne]

/-- The pointer steps. -/
def foldPost : List SOp := [.op .add fP fP f4, .op .add fQ fQ f2, .op .add fK fK cOne]

/-- The loop body. -/
def foldBody : XIR := .seq (sIR foldPre) (.seq (.store fQ fV) (.seq (.store fQ1 fW) (sIR foldPost)))

/-- **The `E2` fold** of `2^(h+m)` output lanes. -/
def foldIR (h m inB outB chA : ℕ) : XIR :=
  .seq (sIR (foldPro m inB outB chA (2 ^ (h + m)))) (.loopK fC fNn (toWord (2 ^ (h + m))) foldBody)

/-! ## Structure, cost, size -/

theorem wf_foldIR (h m inB outB chA : ℕ) : WF (foldIR h m inB outB chA) := by
  refine ⟨wf_sIR _ ?_, ?_⟩
  · simp +decide [foldPro, SOp.Ok, Trk, regs, fP, fQ, fK, fM, fG, f4, f2, fNn, fT, fA0, fA1, fB0, fB1, cOne]
  · refine ⟨by decide, by decide, ?_, ?_⟩
    · simp only [foldBody, Writes, writes_sIR_iff, not_or, not_exists, not_and]
      refine ⟨?_, by decide, by decide, ?_⟩ <;>
        simp +decide [foldPre, foldPost, SOp.Wr, SOp.dst, SOp.isMul, fC, fP, fT, fa0, fa1, fb0, fb1,
          fX, fc0, fc1, ft0, ft1, ft2, ft3, ft4, fV, fW, fQ1, fQ, fK, cTmp]
    · refine ⟨wf_sIR _ ?_, (by simp only [WF]; decide), (by simp only [WF]; decide), wf_sIR _ ?_⟩
      · simp +decide [foldPre, SOp.Ok, Trk, regs, fP, fT, fa0, fa1, fb0, fb1, fX, fK, fM, fc0, fc1, fB0, fB1,
          fA0, fA1, ft0, ft1, ft2, ft3, ft4, fG, fV, fW, fQ1, fQ, cOne]
      · simp +decide [foldPost, SOp.Ok, Trk, regs, fP, fQ, fK, f4, f2, cOne]

theorem noLoopT_foldIR (h m inB outB chA : ℕ) : NoLoopT (foldIR h m inB outB chA) :=
  ⟨noLoopT_sIR _, noLoopT_sIR _, trivial, trivial, noLoopT_sIR _⟩

theorem outs_foldIR (h m inB outB chA t : ℕ) : outs (foldIR h m inB outB chA) t = 0 := by
  simp [foldIR, foldBody, outs, basis_outs, outs_sIR]

/-- **The fold's exact cost**: `42 + 2^(h+m) · 152` steps. -/
theorem cost_foldIR (h m inB outB chA t : ℕ) (hK : 2 ^ (h + m) < 2 ^ 64) :
    cost (foldIR h m inB outB chA) t = 42 + 2 ^ (h + m) * 2026 := by
  simp only [foldIR, foldBody, cost, cost_sIR, toNat_toWord hK]
  simp only [foldPro, foldPre, foldPost, sCost]
  ring

theorem sizeIR_foldIR (h m inB outB chA : ℕ) : sizeIR (foldIR h m inB outB chA) = 2070 := by
  simp only [foldIR, foldBody, sizeIR, sizeIR_sIR, foldPro, foldPre, foldPost, sSize]

theorem allBelow_foldIR (h m inB outB chA : ℕ) : AllBelow 248 (foldIR h m inB outB chA) := by
  refine ⟨allBelow_sIR (by norm_num) _ ?_, by decide, by decide, allBelow_sIR (by norm_num) _ ?_,
    (by simp only [AllBelow]; decide), (by simp only [AllBelow]; decide), allBelow_sIR (by norm_num) _ ?_⟩ <;>
  simp +decide [foldPro, foldPre, foldPost, SOp.dst, fP, fQ, fK, fM, fG, f4, f2, fNn, fT, fA0, fA1, fB0, fB1,
    fa0, fa1, fb0, fb1, fX, fc0, fc1, ft0, ft1, ft2, ft3, ft4, fV, fW, fQ1]

/-! ## The fold's semantics -/

/-- **The fold's value at output lane `k`**: `in[2k+1] + (α + β·ptK (k >> m)) · in[2k]`. -/
def foldV (M : Mem) (inB chA m k : ℕ) : E2 :=
  rdE2 M (inB + 4 * k + 2) + (rdE2 M chA + rdE2 M (chA + 2) * algebraMap K E2 (Lvm6.Subfield32.point (k / 2 ^ m))) *
    rdE2 M (inB + 4 * k)

/-- The registers the position-lane step writes. -/
def preDst : List ℕ := [fa0, fT, fa1, fb0, fb1, fX, fc0, fc1, ft0, ft1, ft2, ft3, ft4, fV, fW, fQ1]

/-- **The position-lane step, pure.** -/
theorem foldPre_run (H f : ℕ → Word) {P Q j m : ℕ} (hP : f fP = toWord P) (hQ : f fQ = toWord Q)
    (hK : f fK = toWord j) (hMm : f fM = toWord m) (h1 : f cOne = 1) (hP2 : P + 3 < 2 ^ 64)
    (hQ2 : Q + 1 < 2 ^ 64) (hj : j < 2 ^ 64) (hm : m < 64) (hPr : regs ≤ P) :
    sLd H foldPre f ∧
    sRun H foldPre f fV = (mulKW (mulKW (f fB0) (toWord (encode (j / 2 ^ m))) ^^^ f fA0) (H P) ^^^
        mulKW (mulKW (f fB1) (toWord (encode (j / 2 ^ m))) ^^^ f fA1) (H (P + 1))) ^^^ H (P + 2) ∧
    sRun H foldPre f fW = ((mulKW (mulKW (f fB0) (toWord (encode (j / 2 ^ m))) ^^^ f fA0) (H (P + 1)) ^^^
        mulKW (mulKW (f fB1) (toWord (encode (j / 2 ^ m))) ^^^ f fA1) (H P)) ^^^
        mulKW (f fG) (mulKW (mulKW (f fB1) (toWord (encode (j / 2 ^ m))) ^^^ f fA1) (H (P + 1)))) ^^^ H (P + 3) ∧
    sRun H foldPre f fQ1 = toWord (Q + 1) ∧
    ∀ r, r ∉ preDst → sRun H foldPre f r = f r := by
  have e1 : XOp.add.eval (toWord P) 1 = toWord (P + 1) := add_one_toWord P
  have e2 : XOp.add.eval (toWord (P + 1)) 1 = toWord (P + 2) := add_one_toWord (P + 1)
  have e3 : XOp.add.eval (toWord (P + 2)) 1 = toWord (P + 3) := add_one_toWord (P + 2)
  have e4 : XOp.add.eval (toWord Q) 1 = toWord (Q + 1) := add_one_toWord Q
  have e5 : XOp.shr.eval (toWord j) (toWord m) = toWord (j / 2 ^ m) := shr_toWord hj hm
  have e6 : (toWord (j / 2 ^ m)).toNat = j / 2 ^ m := toNat_toWord ((Nat.div_le_self _ _).trans_lt hj)
  have t0 : (toWord P).toNat = P := toNat_toWord (by omega)
  have t1 : (toWord (P + 1)).toNat = P + 1 := toNat_toWord (by omega)
  have t2 : (toWord (P + 2)).toNat = P + 2 := toNat_toWord (by omega)
  have t3 : (toWord (P + 3)).toNat = P + 3 := toNat_toWord (by omega)
  simp only [regs] at hPr
  replace hP : f 213 = toWord P := hP
  replace hQ : f 214 = toWord Q := hQ
  replace hK : f 212 = toWord j := hK
  replace hMm : f 215 = toWord m := hMm
  replace h1 : f 0 = 1 := h1
  refine ⟨?_, ?_, ?_, ?_, fun r hr ↦ ?_⟩
  · simp only [↓reduceIte, Nat.reduceEqDiff, sLd, foldPre, SOp.LdOk, SOp.step, Function.update_apply, fa0, fT,
      fa1, fb0, fb1, fX, fK, fM, fc0, fc1, fB0, fB1, fA0, fA1, ft0, ft1, ft2, ft3, ft4, fG, fV, fW, fQ1, fQ, fP,
      cOne, regs, hP, h1, e1, e2, e3, t0, t1, t2, t3]
    simp
    omega
  rotate_left 3
  · simp only [preDst, fa0, fT, fa1, fb0, fb1, fX, fc0, fc1, ft0, ft1, ft2, ft3, ft4, fV, fW, fQ1,
      List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16⟩ := hr
    simp [sRun, foldPre, SOp.step, Function.update_apply, fa0, fT, fa1, fb0, fb1, fX, fc0, fc1, ft0, ft1, ft2,
      ft3, ft4, fV, fW, fQ1, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16]
  all_goals simp only [↓reduceIte, Nat.reduceEqDiff, sRun, foldPre, SOp.step, Function.update_apply, fa0, fT,
      fa1, fb0, fb1, fX, fK, fM, fc0, fc1, fB0, fB1, fA0, fA1, ft0, ft1, ft2, ft3, ft4, fG, fV, fW, fQ1, fQ, fP,
      cOne, hP, hQ, hK, hMm, h1, e1, e2, e3, e4, e5, e6, t0, t1, t2, t3, eval_xor]

theorem hasOut_sIR : ∀ os : List SOp, hasOut (sIR os) = false
  | [] => rfl
  | o :: os => by cases o <;> simp [sIR, SOp.ir, hasOut, basis_out_free, hasOut_sIR os]

/-- The registers the prologue writes. -/
def proDst : List ℕ := [fP, fQ, fK, fM, fG, f4, f2, fNn, fT, fA0, fA1, fB0, fB1]

/-- **The prologue, pure.** -/
theorem foldPro_run (H f : ℕ → Word) {m inB outB chA K : ℕ} (h1 : f 0 = 1) (hc2 : chA + 3 < 2 ^ 64)
    (hcr : regs ≤ chA) :
    sLd H (foldPro m inB outB chA K) f ∧
    sRun H (foldPro m inB outB chA K) f fP = toWord inB ∧
    sRun H (foldPro m inB outB chA K) f fQ = toWord outB ∧
    sRun H (foldPro m inB outB chA K) f fK = toWord 0 ∧
    sRun H (foldPro m inB outB chA K) f fM = toWord m ∧
    sRun H (foldPro m inB outB chA K) f fG = toWord 2 ∧
    sRun H (foldPro m inB outB chA K) f f4 = toWord 4 ∧
    sRun H (foldPro m inB outB chA K) f f2 = toWord 2 ∧
    sRun H (foldPro m inB outB chA K) f fNn = toWord K ∧
    sRun H (foldPro m inB outB chA K) f fA0 = H chA ∧
    sRun H (foldPro m inB outB chA K) f fA1 = H (chA + 1) ∧
    sRun H (foldPro m inB outB chA K) f fB0 = H (chA + 2) ∧
    sRun H (foldPro m inB outB chA K) f fB1 = H (chA + 3) ∧
    ∀ r, r ∉ proDst → sRun H (foldPro m inB outB chA K) f r = f r := by
  have e1 : XOp.add.eval (toWord chA) 1 = toWord (chA + 1) := add_one_toWord chA
  have e2 : XOp.add.eval (toWord (chA + 1)) 1 = toWord (chA + 2) := add_one_toWord (chA + 1)
  have e3 : XOp.add.eval (toWord (chA + 2)) 1 = toWord (chA + 3) := add_one_toWord (chA + 2)
  have t0 : (toWord chA).toNat = chA := toNat_toWord (by omega)
  have t1 : (toWord (chA + 1)).toNat = chA + 1 := toNat_toWord (by omega)
  have t2 : (toWord (chA + 2)).toNat = chA + 2 := toNat_toWord (by omega)
  have t3 : (toWord (chA + 3)).toNat = chA + 3 := toNat_toWord (by omega)
  simp only [regs] at hcr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun r hr ↦ ?_⟩
  · simp only [↓reduceIte, Nat.reduceEqDiff, sLd, foldPro, SOp.LdOk, SOp.step, Function.update_apply, fP, fQ,
      fK, fM, fG, f4, f2, fNn, fT, fA0, fA1, fB0, fB1, cOne, regs, h1, e1, e2, e3, t0, t1, t2, t3]
    simp
    omega
  rotate_left 12
  · simp only [proDst, fP, fQ, fK, fM, fG, f4, f2, fNn, fT, fA0, fA1, fB0, fB1,
      List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13⟩ := hr
    simp [sRun, foldPro, SOp.step, Function.update_apply, fP, fQ, fK, fM, fG, f4, f2, fNn, fT, fA0, fA1, fB0,
      fB1, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13]
  all_goals simp only [↓reduceIte, Nat.reduceEqDiff, sRun, foldPro, SOp.step, Function.update_apply, fP, fQ,
      fK, fM, fG, f4, f2, fNn, fT, fA0, fA1, fB0, fB1, cOne, h1, e1, e2, e3, t0, t1, t2, t3]

/-- **The pointer steps, pure.** -/
theorem foldPost_run (H f : ℕ → Word) {P Q j : ℕ} (hP : f fP = toWord P) (hQ : f fQ = toWord Q)
    (hK : f fK = toWord j) (h4 : f f4 = toWord 4) (h2 : f f2 = toWord 2) (h1 : f 0 = 1) :
    sLd H foldPost f ∧ sRun H foldPost f fP = toWord (P + 4) ∧ sRun H foldPost f fQ = toWord (Q + 2) ∧
      sRun H foldPost f fK = toWord (j + 1) ∧
      ∀ r, r ≠ fP → r ≠ fQ → r ≠ fK → sRun H foldPost f r = f r := by
  replace hP : f 213 = toWord P := hP
  replace hQ : f 214 = toWord Q := hQ
  replace hK : f 212 = toWord j := hK
  replace h4 : f 236 = toWord 4 := h4
  replace h2 : f 237 = toWord 2 := h2
  have e1 := add_toWord P 4
  have e2 := add_toWord Q 2
  have e3 := add_one_toWord j
  refine ⟨by simp [sLd, foldPost, SOp.LdOk], ?_, ?_, ?_, fun r r1 r2 r3 ↦ ?_⟩
  · simp only [↓reduceIte, Nat.reduceEqDiff, sRun, foldPost, SOp.step, Function.update_apply, fP, fQ, fK, f4,
      f2, cOne, hP, hQ, hK, h4, h2, h1, e1, e2, e3]
  · simp only [↓reduceIte, Nat.reduceEqDiff, sRun, foldPost, SOp.step, Function.update_apply, fP, fQ, fK, f4,
      f2, cOne, hP, hQ, hK, h4, h2, h1, e1, e2, e3]
  · simp only [↓reduceIte, Nat.reduceEqDiff, sRun, foldPost, SOp.step, Function.update_apply, fP, fQ, fK, f4,
      f2, cOne, hP, hQ, hK, h4, h2, h1, e1, e2, e3]
  · simp only [fP, fQ, fK] at r1 r2 r3
    simp [sRun, foldPost, SOp.step, Function.update_apply, fP, fQ, fK, r1, r2, r3]

theorem ok_foldPro (m inB outB chA K : ℕ) : ∀ o ∈ foldPro m inB outB chA K, o.Ok := by
  simp +decide [foldPro, SOp.Ok, Trk, regs, fP, fQ, fK, fM, fG, f4, f2, fNn, fT, fA0, fA1, fB0, fB1, cOne]

theorem ok_foldPre : ∀ o ∈ foldPre, o.Ok := by
  simp +decide [foldPre, SOp.Ok, Trk, regs, fP, fT, fa0, fa1, fb0, fb1, fX, fK, fM, fc0, fc1, fB0, fB1,
    fA0, fA1, ft0, ft1, ft2, ft3, ft4, fG, fV, fW, fQ1, fQ, cOne]

theorem ok_foldPost : ∀ o ∈ foldPost, o.Ok := by
  simp +decide [foldPost, SOp.Ok, Trk, regs, fP, fQ, fK, f4, f2, cOne]

/-- The registers the loop keeps from the prologue. -/
def keepL : List ℕ := [fM, fG, f4, f2, fA0, fA1, fB0, fB1]

theorem trk_of_mem {r : ℕ} (h : r ∈ keepL) : Trk r := by
  simp only [keepL, fM, fG, f4, f2, fA0, fA1, fB0, fB1, List.mem_cons, List.not_mem_nil, or_false] at h
  simp only [Trk, regs]; omega

/-- **The fold on the machine**: output lane `k` is `foldV` of the input heap; the heap outside the output is
kept. -/
theorem foldIR_sem (I : Array Word) (s : St) (hM : Inv s.M) {h m inB outB chA : ℕ} (hm : m < 64)
    (hin : regs ≤ inB) (hin2 : inB + 4 * 2 ^ (h + m) < 2 ^ 64) (hch : regs ≤ chA) (hch2 : chA + 4 < 2 ^ 64)
    (hout : regs ≤ outB) (hout2 : outB + 2 * 2 ^ (h + m) < 2 ^ 64) (hsz : outB + 2 * 2 ^ (h + m) ≤ s.M.size)
    (hdi : inB + 4 * 2 ^ (h + m) ≤ outB ∨ outB + 2 * 2 ^ (h + m) ≤ inB)
    (hdc : chA + 4 ≤ outB ∨ outB + 2 * 2 ^ (h + m) ≤ chA) :
    (∀ k < 2 ^ (h + m), rdE2 (semXIR I (foldIR h m inB outB chA) s).M (outB + 2 * k) =
        foldV s.M inB chA m k) ∧
      (∀ x, regs ≤ x → (x < outB ∨ outB + 2 * 2 ^ (h + m) ≤ x) →
        rd (semXIR I (foldIR h m inB outB chA) s).M x = rd s.M x) ∧
      Inv (semXIR I (foldIR h m inB outB chA) s).M ∧ (semXIR I (foldIR h m inB outB chA) s).o = s.o := by
  set K := 2 ^ (h + m) with hKdef
  have hK : K < 2 ^ 64 := by omega
  have hs := hM.1
  have c1 : rd s.M 0 = 1 := hM.2 0 (by decide)
  simp only [regs] at hin hch hout hs
  suffices H : (∀ k < K, rdE2 (semXIR I (foldIR h m inB outB chA) s).M (outB + 2 * k) =
        foldV s.M inB chA m k) ∧
      (∀ x, regs ≤ x → (x < outB ∨ outB + 2 * K ≤ x) →
        rd (semXIR I (foldIR h m inB outB chA) s).M x = rd s.M x) ∧
      Inv (semXIR I (foldIR h m inB outB chA) s).M by
    exact ⟨H.1, H.2.1, H.2.2, sem_o I _ s (by simp [foldIR, foldBody, hasOut, basis_out_free, hasOut_sIR])⟩
  rw [foldIR, semXIR_seq]
  · 
    obtain ⟨p1, p2, p3, -⟩ := sIR_sem I (rd s.M) (foldPro m inB outB chA K) s (rd s.M) hM (ok_foldPro m inB outB chA K)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (foldPro_run (m := m) (inB := inB) (outB := outB) (chA := chA) (K := K) (rd s.M) (rd s.M) c1 (by omega) (by simp only [regs]; omega)).1
    obtain ⟨-, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, -⟩ :=
      foldPro_run (K := K) (inB := inB) (outB := outB) (m := m) (chA := chA) (rd s.M) (rd s.M) c1 (by omega)
        (by simp only [regs]; omega)
    have z0 := size_sIR I (foldPro m inB outB chA K) s
    generalize semXIR I (sIR (foldPro m inB outB chA K)) s = s0 at p1 p2 p3 z0
    have q : ∀ r, Trk r → rd s0.M r = sRun (rd s.M) (foldPro m inB outB chA K) (rd s.M) r := p1
    have hTrk : ∀ r, r < regs → 9 ≤ r → Trk r := fun r h1 h2 ↦ ⟨h1, Or.inr h2⟩
    -- the loop invariant
    let Pinv : ℕ → St → Prop := fun j s' ↦ Inv s'.M ∧ s'.M.size = s.M.size ∧
      rd s'.M fP = toWord (inB + 4 * j) ∧ rd s'.M fQ = toWord (outB + 2 * j) ∧ rd s'.M fK = toWord j ∧
      (∀ r ∈ keepL, rd s'.M r = rd s0.M r) ∧
      (∀ k < j, rdE2 s'.M (outB + 2 * k) = foldV s.M inB chA m k) ∧
      (∀ x, regs ≤ x → (x < outB ∨ outB + 2 * j ≤ x) → rd s'.M x = rd s.M x)
    have hE : ∀ i, i ≠ fC → i ≠ cTmp → rd (entryK fC fNn (toWord K) s0.M) i = rd s0.M i :=
      fun i h1 h2 ↦ entryK_frame _ (Ne.symm h1) (Ne.symm h2)
    have h0 : Pinv 0 ⟨entryK fC fNn (toWord K) s0.M, s0.o⟩ := by
      refine ⟨inv_entryK p3 (by decide), by simp only [size_entryK, z0], ?_, ?_, ?_, fun r hr ↦ ?_,
        fun k hk ↦ absurd hk (Nat.not_lt_zero _), fun x hx _ ↦ ?_⟩ <;> dsimp only
      · rw [hE _ (by decide) (by decide), q _ (hTrk _ (by decide) (by decide)), v1, Nat.mul_zero, Nat.add_zero]
      · rw [hE _ (by decide) (by decide), q _ (hTrk _ (by decide) (by decide)), v2, Nat.mul_zero, Nat.add_zero]
      · rw [hE _ (by decide) (by decide), q _ (hTrk _ (by decide) (by decide)), v3]
      · have := trk_of_mem hr
        rw [hE _ (by simp only [keepL, fM, fG, f4, f2, fA0, fA1, fB0, fB1, List.mem_cons, List.not_mem_nil,
          or_false] at hr; simp only [fC]; omega) (by simp only [Trk, cTmp] at this ⊢; omega)]
      · simp only [regs] at hx
        rw [hE _ (by simp only [fC]; omega) (by simp only [cTmp]; omega), p2 x (by simp only [regs]; omega)]
    have hstep : ∀ j s', j < K → Pinv j s' → Pinv (j + 1) (decS fC (semXIR I foldBody s')) := by
      rintro j s' hj ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩
      have hs' := i1.1
      have k4 : ∀ r ∈ keepL, rd s'.M r = sRun (rd s.M) (foldPro m inB outB chA K) (rd s.M) r :=
        fun r hr ↦ (i6 r hr).trans (q r (trk_of_mem hr))
      have hjK : j + 1 ≤ K := hj
      have hPj : inB + 4 * j + 3 < inB + 4 * K := by omega
      have hQj : outB + 2 * j + 1 < outB + 2 * K := by omega
      obtain ⟨pr0, pr1, pr2, pr3, pr4⟩ := foldPre_run (rd s'.M) (rd s'.M) i3 i4 i5
        ((k4 fM (by simp [keepL])).trans v4) (i1.2 0 (by decide)) (by omega) (by omega) (by omega) hm
        (by simp only [regs]; omega)
      rw [foldBody, semXIR_seq]
      obtain ⟨a1, a2, a3, -⟩ := sIR_sem I (rd s'.M) foldPre s' (rd s'.M) i1 ok_foldPre (fun _ _ ↦ rfl)
        (fun _ _ ↦ rfl) pr0
      have z1 := size_sIR I foldPre s'
      generalize semXIR I (sIR foldPre) s' = s1 at a1 a2 a3 z1
      have nP : ∀ r, Trk r → r ∉ preDst → rd s1.M r = rd s'.M r := fun r hr hn ↦ (a1 r hr).trans (pr4 r hn)
      -- the stores
      rw [semXIR_seq]
      obtain ⟨c1, c2, hM2⟩ := store_sem I s1 a3 (p := fQ) (v := fV) (x := outB + 2 * j) (by decide) (by decide)
        ((nP _ (hTrk _ (by decide) (by decide)) (by decide)).trans i4) (by simp only [regs]; omega) (by omega)
        (by omega)
      have z2 := size_sem I (.store fQ fV) s1
      generalize semXIR I (.store fQ fV) s1 = s2 at c1 c2 hM2 z2
      have hr2 : ∀ r, r < regs → rd s2.M r = if r = cTmp then rd s2.M r else rd s1.M r := fun r hr ↦ by
        split
        · rfl
        · exact c2 r (by simp only [regs] at hr; omega) (by assumption)
      rw [semXIR_seq]
      obtain ⟨d1, d2, hM3⟩ := store_sem I s2 hM2 (p := fQ1) (v := fW) (x := outB + 2 * j + 1) (by decide)
        (by decide) (by rw [c2 _ (by simp only [fQ1]; omega) (by decide), a1 _ (hTrk _ (by decide) (by decide)),
          pr3]) (by simp only [regs]; omega) (by omega) (by omega)
      have z3 := size_sem I (.store fQ1 fW) s2
      generalize semXIR I (.store fQ1 fW) s2 = s3 at d1 d2 hM3 z3
      -- registers of `s3`
      have r3 : ∀ r, Trk r → r ≠ cTmp → rd s3.M r = rd s1.M r := fun r hr hc ↦ by
        rw [d2 r (by simp only [Trk, regs] at hr; omega) hc, c2 r (by simp only [Trk, regs] at hr; omega) hc]
      obtain ⟨po0, po1, po2, po3, po4⟩ := foldPost_run (rd s3.M) (rd s3.M) (P := inB + 4 * j)
        (Q := outB + 2 * j) (j := j)
        (by rw [r3 _ (hTrk _ (by decide) (by decide)) (by decide), nP _ (hTrk _ (by decide) (by decide))
          (by decide), i3])
        (by rw [r3 _ (hTrk _ (by decide) (by decide)) (by decide), nP _ (hTrk _ (by decide) (by decide))
          (by decide), i4])
        (by rw [r3 _ (hTrk _ (by decide) (by decide)) (by decide), nP _ (hTrk _ (by decide) (by decide))
          (by decide), i5])
        (by rw [r3 _ (hTrk _ (by decide) (by decide)) (by decide), nP _ (hTrk _ (by decide) (by decide))
          (by decide), k4 f4 (by simp [keepL]), v6])
        (by rw [r3 _ (hTrk _ (by decide) (by decide)) (by decide), nP _ (hTrk _ (by decide) (by decide))
          (by decide), k4 f2 (by simp [keepL]), v7])
        (hM3.2 0 (by decide))
      obtain ⟨e1, e2, e3, -⟩ := sIR_sem I (rd s3.M) foldPost s3 (rd s3.M) hM3 ok_foldPost (fun _ _ ↦ rfl)
        (fun _ _ ↦ rfl) po0
      have z4 := size_sIR I foldPost s3
      generalize semXIR I (sIR foldPost) s3 = s4 at e1 e2 e3 z4
      have hd : ∀ x, x ≠ fC → rd (decS fC s4).M x = rd s4.M x := fun x hx ↦ rd_decS (Ne.symm hx) _
      -- the heap after the body
      have hH : ∀ x, regs ≤ x → x ≠ outB + 2 * j → x ≠ outB + 2 * j + 1 →
          rd (decS fC s4).M x = rd s'.M x := fun x hx h1 h2 ↦ by
        simp only [regs] at hx
        rw [hd x (by simp only [fC]; omega), e2 x (by simp only [regs]; omega),
          d2 x h2 (by simp only [cTmp]; omega), c2 x h1 (by simp only [cTmp]; omega), a2 x (by simp only [regs]; omega)]
      have v0 : rd (decS fC s4).M (outB + 2 * j) = rd s1.M fV := by
        rw [hd _ (by simp only [fC]; omega), e2 _ (by simp only [regs]; omega),
          d2 _ (by omega) (by simp only [cTmp]; omega), c1]
      have w0 : rd (decS fC s4).M (outB + 2 * j + 1) = rd s1.M fW := by
        rw [hd _ (by simp only [fC]; omega), e2 _ (by simp only [regs]; omega), d1,
          c2 _ (by simp only [fW]; omega) (by decide)]
      have hin' : ∀ i < 4, rd s'.M (inB + 4 * j + i) = rd s.M (inB + 4 * j + i) := fun i hi ↦
        i8 _ (by simp only [regs]; omega) (by omega)
      refine ⟨inv_decS e3 (by decide), by rw [size_decS, z4, z3, z2, z1, i2], ?_, ?_, ?_, fun r hr ↦ ?_,
        fun k hk ↦ ?_, fun x hx hx' ↦ ?_⟩
      · rw [hd _ (by decide), e1 _ (hTrk _ (by decide) (by decide)), po1]; congr 1
      · rw [hd _ (by decide), e1 _ (hTrk _ (by decide) (by decide)), po2]; congr 1
      · rw [hd _ (by decide), e1 _ (hTrk _ (by decide) (by decide)), po3]
      · have ht := trk_of_mem hr
        simp only [keepL, fM, fG, f4, f2, fA0, fA1, fB0, fB1, List.mem_cons, List.not_mem_nil, or_false] at hr
        rw [hd _ (by simp only [fC]; omega), e1 _ ht, po4 _ (by simp only [fP]; omega) (by simp only [fQ]; omega)
          (by simp only [fK]; omega), r3 _ ht (by simp only [cTmp]; omega), nP _ ht (by
            simp only [preDst, fa0, fT, fa1, fb0, fb1, fX, fc0, fc1, ft0, ft1, ft2, ft3, ft4, fV, fW, fQ1,
              List.mem_cons, List.not_mem_nil, or_false]; omega), i6 r (by
            simp only [keepL, fM, fG, f4, f2, fA0, fA1, fB0, fB1, List.mem_cons, List.not_mem_nil, or_false]
            omega)]
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
        · have h1 := i7 k hk
          simp only [rdE2, rdK] at h1 ⊢
          rw [hH _ (by simp only [regs]; omega) (by omega) (by omega),
            hH _ (by simp only [regs]; omega) (by omega) (by omega), h1]
        · simp only [rdE2, rdK]
          rw [v0, w0, a1 _ (hTrk _ (by decide) (by decide)), a1 _ (hTrk _ (by decide) (by decide)), pr1, pr2]
          have g0 := k4 fA0 (by simp [keepL])
          have g1 := k4 fA1 (by simp [keepL])
          have g2 := k4 fB0 (by simp [keepL])
          have g3 := k4 fB1 (by simp [keepL])
          have g4 := k4 fG (by simp [keepL])
          rw [v9] at g0; rw [v10] at g1; rw [v11] at g2; rw [v12] at g3; rw [v5] at g4
          rw [g0, g1, g2, g3, g4]
          have x0 := hin' 0 (by norm_num)
          have x1 := hin' 1 (by norm_num)
          have x2 := hin' 2 (by norm_num)
          have x3 := hin' 3 (by norm_num)
          simp only [Nat.add_zero] at x0
          rw [x0, x1, x2, x3]
          obtain ⟨f1, f2⟩ := foldArith (rd s.M (inB + 4 * k)) (rd s.M (inB + 4 * k + 1))
            (rd s.M (inB + 4 * k + 2)) (rd s.M (inB + 4 * k + 3)) (rd s.M chA) (rd s.M (chA + 1))
            (rd s.M (chA + 2)) (rd s.M (chA + 3)) (toWord (encode (k / 2 ^ m))) (toWord 2) rfl
          rw [f1, f2]
          rfl
      · rw [hH x hx (by omega) (by omega), i8 x hx (by omega)]
    have hfin := loopK_run I foldBody Pinv s0 p3 (c := fC) (n := fNn) (K := K) (by decide) (by decide)
      (by decide) ((q _ (hTrk _ (by decide) (by decide))).trans v8) hK h0 hstep
    obtain ⟨f1, -, -, -, -, -, f7, f8⟩ := hfin
    exact ⟨f7, fun x hx hx' ↦ f8 x hx hx', f1⟩


/-! ## The fold and the loader on position-major words -/

/-- **The fold of a position-major word is W1's `foldQ`** (`domE h`, the challenges at `chA`, `chA + 2`). -/
theorem foldIR_holds (I : Array Word) (s : St) (hM : Inv s.M) {h m inB outB chA : ℕ} (hh : h ≤ 64)
    (hm : m < 64) (hin : regs ≤ inB) (hin2 : inB + 4 * 2 ^ (h + m) < 2 ^ 64) (hch : regs ≤ chA)
    (hch2 : chA + 4 < 2 ^ 64) (hout : regs ≤ outB) (hout2 : outB + 2 * 2 ^ (h + m) < 2 ^ 64)
    (hsz : outB + 2 * 2 ^ (h + m) ≤ s.M.size) (hdi : inB + 4 * 2 ^ (h + m) ≤ outB ∨ outB + 2 * 2 ^ (h + m) ≤ inB)
    (hdc : chA + 4 ≤ outB ∨ outB + 2 * 2 ^ (h + m) ≤ chA) {W : Wd E2 (2 ^ h) (m + 1)} {α β : E2}
    (hW : HoldsW s.M inB h (m + 1) W) (hα : rdE2 s.M chA = α) (hβ : rdE2 s.M (chA + 2) = β) :
    HoldsW (semXIR I (foldIR h m inB outB chA) s).M outB h m (foldQ (Lvm6.Subfield32.Deployed.domE h hh) α β W) := by
  intro p u
  have hu := bitsToNat_lt u
  have hp := p.isLt
  have hk : (p : ℕ) * 2 ^ m + bitsToNat u < 2 ^ (h + m) := by
    rw [pow_add]
    have : ((p : ℕ) + 1) * 2 ^ m ≤ 2 ^ h * 2 ^ m := Nat.mul_le_mul_right _ hp
    rw [Nat.add_mul, one_mul] at this
    omega
  rw [(foldIR_sem I s hM hm hin hin2 hch hch2 hout hout2 hsz hdi hdc).1 _ hk, foldV, hα, hβ, foldQ]
  have h0 := hW p (Fin.cons false u)
  have h1 := hW p (Fin.cons true u)
  rw [bitsToNat_cons'] at h0 h1
  have e2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
  rw [e2] at h0 h1
  have ediv : ((p : ℕ) * 2 ^ m + bitsToNat u) / 2 ^ m = p := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hu, Nat.zero_add]
  rw [ediv]
  simp only [Bool.toNat_false, Bool.toNat_true, Nat.zero_add] at h0 h1
  rw [show inB + 4 * ((p : ℕ) * 2 ^ m + bitsToNat u) = inB + 2 * (p * (2 * 2 ^ m) + 2 * bitsToNat u) by ring,
    show inB + 2 * ((p : ℕ) * (2 * 2 ^ m) + 2 * bitsToNat u) + 2 =
      inB + 2 * (p * (2 * 2 ^ m) + (1 + 2 * bitsToNat u)) by ring, h0, h1]
  rfl

end Lvm6.Subfield32.Fold
