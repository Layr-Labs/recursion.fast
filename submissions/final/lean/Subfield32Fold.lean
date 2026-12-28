import PackedBundle0231
import PackedBundle0131
import PackedBundle0172Part1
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
/-- Outer position-loop counter. -/ def fC2 : ℕ := 239
/-- Outer position-loop bound (`2 ^ h`). -/ def fN2 : ℕ := 240

/-- The prologue: pointers, constants, outer/inner bounds, and challenges `α` (`fA0`, `fA1`), `β` (`fB0`, `fB1`). -/
def foldPro (h m inB outB chA : ℕ) : List SOp :=
  [.cst fP (toWord inB), .cst fQ (toWord outB), .cst fK (toWord 0), .cst fG (toWord 2), .cst f4 (toWord 4),
    .cst f2 (toWord 2), .cst fNn (toWord (2 ^ m)), .cst fN2 (toWord (2 ^ h)), .cst fT (toWord chA),
    .ld fA0 fT, .op .add fT fT cOne, .ld fA1 fT, .op .add fT fT cOne,
    .ld fB0 fT, .op .add fT fT cOne, .ld fB1 fT]

/-- Hoisted per-position setup: `x = pt(p)`, `c = α + β·x` computed once per position `p < 2^h`. -/
def foldPosPre : List SOp :=
  [.op .or fX fK fK, .point fX, .mul fc0 fB0 fX, .op .xor fc0 fc0 fA0, .mul fc1 fB1 fX, .op .xor fc1 fc1 fA1]

/-- One lane at fixed position `p`: the loads and `out = b + c·a` (5 products, no `.point`). -/
def foldLanePre : List SOp :=
  [.ld fa0 fP, .op .add fT fP cOne, .ld fa1 fT, .op .add fT fT cOne, .ld fb0 fT, .op .add fT fT cOne, .ld fb1 fT,
    .mul ft0 fc0 fa0, .mul ft1 fc1 fa1, .mul ft2 fc0 fa1, .mul ft3 fc1 fa0, .mul ft4 fG ft1,
    .op .xor fV ft0 ft1, .op .xor fV fV fb0, .op .xor fW ft2 ft3, .op .xor fW fW ft4, .op .xor fW fW fb1,
    .op .add fQ1 fQ cOne]

/-- Inner-loop pointer steps. -/
def foldLanePost : List SOp := [.op .add fP fP f4, .op .add fQ fQ f2]

/-- Inner lane-loop body. -/
def foldLaneBody : XIR := .seq (sIR foldLanePre) (.seq (.store fQ fV) (.seq (.store fQ1 fW) (sIR foldLanePost)))

/-- Outer-loop position step. -/
def foldPosPost : List SOp := [.op .add fK fK cOne]

/-- Outer position-loop body: compute `c(p)` once, then fold all `2^m` lanes at position `p`. -/
def foldPosBody (m : ℕ) : XIR :=
  .seq (sIR foldPosPre) (.seq (.loopK fC fNn (toWord (2 ^ m)) foldLaneBody) (sIR foldPosPost))

/-- **The `E2` fold** of `2^(h+m)` output lanes, with `.point` hoisted to the outer `2^h` loop. -/
def foldIR (h m inB outB chA : ℕ) : XIR :=
  .seq (sIR (foldPro h m inB outB chA)) (.loopK fC2 fN2 (toWord (2 ^ h)) (foldPosBody m))

/-! ## Structure, cost, size -/

theorem wf_foldIR (h m inB outB chA : ℕ) : WF (foldIR h m inB outB chA) := by
  refine ⟨wf_sIR _ ?_, ?_⟩
  · simp +decide [foldPro, SOp.Ok, Trk, regs, fP, fQ, fK, fG, f4, f2, fNn, fN2, fT, fA0, fA1, fB0, fB1, cOne]
  · refine ⟨by decide, by decide, ?_, ?_⟩
    · simp only [foldPosBody, foldLaneBody, Writes, writes_sIR_iff, not_or, not_exists, not_and]
      refine ⟨?_, ⟨by decide, by decide, ?_, by decide, by decide, ?_⟩, ?_⟩
      · simp +decide [foldPosPre, SOp.Wr, SOp.dst, SOp.isMul, fC2, fX, fc0, fc1]
      · simp +decide [foldLanePre, SOp.Wr, SOp.dst, SOp.isMul, fC2, fT, fa0, fa1, fb0, fb1,
          ft0, ft1, ft2, ft3, ft4, fV, fW, fQ1]
      · simp +decide [foldLanePost, SOp.Wr, SOp.dst, SOp.isMul, fC2, fP, fQ]
      · simp +decide [foldPosPost, SOp.Wr, SOp.dst, SOp.isMul, fC2, fK]
    · refine ⟨wf_sIR _ ?_, ⟨by decide, by decide, ?_, ?_⟩, wf_sIR _ ?_⟩
      · simp +decide [foldPosPre, SOp.Ok, Trk, regs, fX, fK, fc0, fc1, fB0, fB1, fA0, fA1]
      · simp only [foldLaneBody, Writes, writes_sIR_iff, not_or, not_exists, not_and]
        refine ⟨?_, by decide, by decide, ?_⟩ <;>
          simp +decide [foldLanePre, foldLanePost, SOp.Wr, SOp.dst, SOp.isMul, fC, fP, fT, fa0, fa1, fb0, fb1,
            ft0, ft1, ft2, ft3, ft4, fV, fW, fQ1, fQ, cTmp]
      · refine ⟨wf_sIR _ ?_, (by simp only [WF]; decide), (by simp only [WF]; decide), wf_sIR _ ?_⟩
        · simp +decide [foldLanePre, SOp.Ok, Trk, regs, fP, fT, fa0, fa1, fb0, fb1, fc0, fc1,
            ft0, ft1, ft2, ft3, ft4, fG, fV, fW, fQ1, fQ, cOne]
        · simp +decide [foldLanePost, SOp.Ok, Trk, regs, fP, fQ, f4, f2]
      · simp +decide [foldPosPost, SOp.Ok, Trk, regs, fK, cOne]

theorem noLoopT_foldIR (h m inB outB chA : ℕ) : NoLoopT (foldIR h m inB outB chA) :=
  ⟨noLoopT_sIR _, noLoopT_sIR _, ⟨noLoopT_sIR _, trivial, trivial, noLoopT_sIR _⟩, noLoopT_sIR _⟩

theorem outs_foldIR (h m inB outB chA t : ℕ) : outs (foldIR h m inB outB chA) t = 0 := by
  simp [foldIR, foldPosBody, foldLaneBody, outs, basis_outs, outs_sIR]

/-- **The fold's exact cost**: `42 + 2^h · (1925 + 2^m · 116)` steps. -/
theorem cost_foldIR (h m inB outB chA t : ℕ) (hH : 2 ^ h < 2 ^ 64) (hM : 2 ^ m < 2 ^ 64) :
    cost (foldIR h m inB outB chA) t = 42 + 2 ^ h * (1925 + 2 ^ m * 116) := by
  simp only [foldIR, foldPosBody, foldLaneBody, cost, cost_sIR, toNat_toWord hH, toNat_toWord hM]
  simp only [foldPro, foldPosPre, foldLanePre, foldLanePost, foldPosPost, sCost]
  ring

theorem sizeIR_foldIR (h m inB outB chA : ℕ) : sizeIR (foldIR h m inB outB chA) = 2085 := by
  simp only [foldIR, foldPosBody, foldLaneBody, sizeIR, sizeIR_sIR, foldPro, foldPosPre, foldLanePre,
    foldLanePost, foldPosPost, sSize]

theorem allBelow_foldIR (h m inB outB chA : ℕ) : AllBelow 248 (foldIR h m inB outB chA) := by
  refine ⟨allBelow_sIR (by norm_num) _ ?_, by decide, by decide,
    allBelow_sIR (by norm_num) _ ?_,
    ⟨by decide, by decide, allBelow_sIR (by norm_num) _ ?_,
      (by simp only [AllBelow]; decide), (by simp only [AllBelow]; decide), allBelow_sIR (by norm_num) _ ?_⟩,
    allBelow_sIR (by norm_num) _ ?_⟩ <;>
  simp +decide [foldPro, foldPosPre, foldLanePre, foldLanePost, foldPosPost, SOp.dst,
    fP, fQ, fK, fG, f4, f2, fNn, fN2, fT, fA0, fA1, fB0, fB1,
    fa0, fa1, fb0, fb1, fX, fc0, fc1, ft0, ft1, ft2, ft3, ft4, fV, fW, fQ1]

/-! ## The fold's semantics -/

/-- **The fold's value at output lane `k`**: `in[2k+1] + (α + β·ptK (k >> m)) · in[2k]`. -/
def foldV (M : Mem) (inB chA m k : ℕ) : E2 :=
  rdE2 M (inB + 4 * k + 2) + (rdE2 M chA + rdE2 M (chA + 2) * algebraMap K E2 (Lvm6.Subfield32.point (k / 2 ^ m))) *
    rdE2 M (inB + 4 * k)

/-- The registers `foldPosPre` writes. -/
def posPreDst : List ℕ := [fX, fc0, fc1]

/-- The registers `foldLanePre` writes. -/
def lanePreDst : List ℕ := [fa0, fT, fa1, fb0, fb1, ft0, ft1, ft2, ft3, ft4, fV, fW, fQ1]

/-- **The hoisted position setup, pure.** -/
theorem foldPosPre_run (H f : ℕ → Word) {p : ℕ} (hK : f fK = toWord p) (hp : p < 2 ^ 64) :
    sLd H foldPosPre f ∧
    sRun H foldPosPre f fc0 = mulKW (f fB0) (toWord (encode p)) ^^^ f fA0 ∧
    sRun H foldPosPre f fc1 = mulKW (f fB1) (toWord (encode p)) ^^^ f fA1 ∧
    ∀ r, r ∉ posPreDst → sRun H foldPosPre f r = f r := by
  have eor : XOp.or.eval (toWord p) (toWord p) = toWord p := by simp [XOp.eval, BitVec.or_self]
  have tp : (toWord p).toNat = p := toNat_toWord hp
  replace hK : f 212 = toWord p := hK
  refine ⟨by simp [sLd, foldPosPre, SOp.LdOk], ?_, ?_, fun r hr ↦ ?_⟩
  · simp only [↓reduceIte, Nat.reduceEqDiff, sRun, foldPosPre, SOp.step, Function.update_apply,
      fX, fK, fc0, fc1, fB0, fB1, fA0, fA1, hK, eor, tp, eval_xor]
  · simp only [↓reduceIte, Nat.reduceEqDiff, sRun, foldPosPre, SOp.step, Function.update_apply,
      fX, fK, fc0, fc1, fB0, fB1, fA0, fA1, hK, eor, tp, eval_xor]
  · simp only [posPreDst, fX, fc0, fc1, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨n1, n2, n3⟩ := hr
    simp [sRun, foldPosPre, SOp.step, Function.update_apply, fX, fc0, fc1, n1, n2, n3]

/-- **The inner lane step, pure.** -/
theorem foldLanePre_run (H f : ℕ → Word) {P Q : ℕ} (hP : f fP = toWord P) (hQ : f fQ = toWord Q)
    (h1 : f cOne = 1) (hP2 : P + 3 < 2 ^ 64) (hQ2 : Q + 1 < 2 ^ 64) (hPr : regs ≤ P) :
    sLd H foldLanePre f ∧
    sRun H foldLanePre f fV = (mulKW (f fc0) (H P) ^^^ mulKW (f fc1) (H (P + 1))) ^^^ H (P + 2) ∧
    sRun H foldLanePre f fW = ((mulKW (f fc0) (H (P + 1)) ^^^ mulKW (f fc1) (H P)) ^^^
        mulKW (f fG) (mulKW (f fc1) (H (P + 1)))) ^^^ H (P + 3) ∧
    sRun H foldLanePre f fQ1 = toWord (Q + 1) ∧
    ∀ r, r ∉ lanePreDst → sRun H foldLanePre f r = f r := by
  have e1 : XOp.add.eval (toWord P) 1 = toWord (P + 1) := add_one_toWord P
  have e2 : XOp.add.eval (toWord (P + 1)) 1 = toWord (P + 2) := add_one_toWord (P + 1)
  have e3 : XOp.add.eval (toWord (P + 2)) 1 = toWord (P + 3) := add_one_toWord (P + 2)
  have e4 : XOp.add.eval (toWord Q) 1 = toWord (Q + 1) := add_one_toWord Q
  have t0 : (toWord P).toNat = P := toNat_toWord (by omega)
  have t1 : (toWord (P + 1)).toNat = P + 1 := toNat_toWord (by omega)
  have t2 : (toWord (P + 2)).toNat = P + 2 := toNat_toWord (by omega)
  have t3 : (toWord (P + 3)).toNat = P + 3 := toNat_toWord (by omega)
  simp only [regs] at hPr
  replace hP : f 213 = toWord P := hP
  replace hQ : f 214 = toWord Q := hQ
  replace h1 : f 0 = 1 := h1
  refine ⟨?_, ?_, ?_, ?_, fun r hr ↦ ?_⟩
  · simp only [↓reduceIte, Nat.reduceEqDiff, sLd, foldLanePre, SOp.LdOk, SOp.step, Function.update_apply, fa0, fT,
      fa1, fb0, fb1, fc0, fc1, ft0, ft1, ft2, ft3, ft4, fG, fV, fW, fQ1, fQ, fP, cOne, regs, hP, h1, e1, e2, e3,
      t0, t1, t2, t3]
    simp
    omega
  rotate_left 3
  · simp only [lanePreDst, fa0, fT, fa1, fb0, fb1, ft0, ft1, ft2, ft3, ft4, fV, fW, fQ1,
      List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13⟩ := hr
    simp [sRun, foldLanePre, SOp.step, Function.update_apply, fa0, fT, fa1, fb0, fb1, ft0, ft1, ft2,
      ft3, ft4, fV, fW, fQ1, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13]
  all_goals simp only [↓reduceIte, Nat.reduceEqDiff, sRun, foldLanePre, SOp.step, Function.update_apply, fa0, fT,
      fa1, fb0, fb1, fc0, fc1, ft0, ft1, ft2, ft3, ft4, fG, fV, fW, fQ1, fQ, fP, cOne, hP, hQ, h1,
      e1, e2, e3, e4, t0, t1, t2, t3, eval_xor]

theorem hasOut_sIR : ∀ os : List SOp, hasOut (sIR os) = false
  | [] => rfl
  | o :: os => by cases o <;> simp [sIR, SOp.ir, hasOut, basis_out_free, hasOut_sIR os]

/-- The registers the prologue writes. -/
def proDst : List ℕ := [fP, fQ, fK, fG, f4, f2, fNn, fN2, fT, fA0, fA1, fB0, fB1]

/-- **The prologue, pure.** -/
theorem foldPro_run (H f : ℕ → Word) {h m inB outB chA : ℕ} (h1 : f 0 = 1) (hc2 : chA + 3 < 2 ^ 64)
    (hcr : regs ≤ chA) :
    sLd H (foldPro h m inB outB chA) f ∧
    sRun H (foldPro h m inB outB chA) f fP = toWord inB ∧
    sRun H (foldPro h m inB outB chA) f fQ = toWord outB ∧
    sRun H (foldPro h m inB outB chA) f fK = toWord 0 ∧
    sRun H (foldPro h m inB outB chA) f fG = toWord 2 ∧
    sRun H (foldPro h m inB outB chA) f f4 = toWord 4 ∧
    sRun H (foldPro h m inB outB chA) f f2 = toWord 2 ∧
    sRun H (foldPro h m inB outB chA) f fNn = toWord (2 ^ m) ∧
    sRun H (foldPro h m inB outB chA) f fN2 = toWord (2 ^ h) ∧
    sRun H (foldPro h m inB outB chA) f fA0 = H chA ∧
    sRun H (foldPro h m inB outB chA) f fA1 = H (chA + 1) ∧
    sRun H (foldPro h m inB outB chA) f fB0 = H (chA + 2) ∧
    sRun H (foldPro h m inB outB chA) f fB1 = H (chA + 3) ∧
    ∀ r, r ∉ proDst → sRun H (foldPro h m inB outB chA) f r = f r := by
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
      fK, fG, f4, f2, fNn, fN2, fT, fA0, fA1, fB0, fB1, cOne, regs, h1, e1, e2, e3, t0, t1, t2, t3]
    simp
    omega
  rotate_left 12
  · simp only [proDst, fP, fQ, fK, fG, f4, f2, fNn, fN2, fT, fA0, fA1, fB0, fB1,
      List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13⟩ := hr
    simp [sRun, foldPro, SOp.step, Function.update_apply, fP, fQ, fK, fG, f4, f2, fNn, fN2, fT, fA0, fA1, fB0,
      fB1, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13]
  all_goals simp only [↓reduceIte, Nat.reduceEqDiff, sRun, foldPro, SOp.step, Function.update_apply, fP, fQ,
      fK, fG, f4, f2, fNn, fN2, fT, fA0, fA1, fB0, fB1, cOne, h1, e1, e2, e3, t0, t1, t2, t3]

/-- **The inner pointer steps, pure.** -/
theorem foldLanePost_run (H f : ℕ → Word) {P Q : ℕ} (hP : f fP = toWord P) (hQ : f fQ = toWord Q)
    (h4 : f f4 = toWord 4) (h2 : f f2 = toWord 2) :
    sLd H foldLanePost f ∧ sRun H foldLanePost f fP = toWord (P + 4) ∧ sRun H foldLanePost f fQ = toWord (Q + 2) ∧
      ∀ r, r ≠ fP → r ≠ fQ → sRun H foldLanePost f r = f r := by
  replace hP : f 213 = toWord P := hP
  replace hQ : f 214 = toWord Q := hQ
  replace h4 : f 236 = toWord 4 := h4
  replace h2 : f 237 = toWord 2 := h2
  have e1 := add_toWord P 4
  have e2 := add_toWord Q 2
  refine ⟨by simp [sLd, foldLanePost, SOp.LdOk], ?_, ?_, fun r r1 r2 ↦ ?_⟩
  · simp only [↓reduceIte, Nat.reduceEqDiff, sRun, foldLanePost, SOp.step, Function.update_apply, fP, fQ, f4,
      f2, hP, hQ, h4, h2, e1, e2]
  · simp only [↓reduceIte, Nat.reduceEqDiff, sRun, foldLanePost, SOp.step, Function.update_apply, fP, fQ, f4,
      f2, hP, hQ, h4, h2, e1, e2]
  · simp only [fP, fQ] at r1 r2
    simp [sRun, foldLanePost, SOp.step, Function.update_apply, fP, fQ, r1, r2]

/-- **The outer position increment, pure.** -/
theorem foldPosPost_run (H f : ℕ → Word) {p : ℕ} (hK : f fK = toWord p) (h1 : f 0 = 1) :
    sLd H foldPosPost f ∧ sRun H foldPosPost f fK = toWord (p + 1) ∧
      ∀ r, r ≠ fK → sRun H foldPosPost f r = f r := by
  replace hK : f 212 = toWord p := hK
  have e1 := add_one_toWord p
  refine ⟨by simp [sLd, foldPosPost, SOp.LdOk], ?_, fun r r1 ↦ ?_⟩
  · simp only [↓reduceIte, Nat.reduceEqDiff, sRun, foldPosPost, SOp.step, Function.update_apply, fK, cOne,
      hK, h1, e1]
  · simp only [fK] at r1
    simp [sRun, foldPosPost, SOp.step, Function.update_apply, fK, r1]

theorem ok_foldPro (h m inB outB chA : ℕ) : ∀ o ∈ foldPro h m inB outB chA, o.Ok := by
  simp +decide [foldPro, SOp.Ok, Trk, regs, fP, fQ, fK, fG, f4, f2, fNn, fN2, fT, fA0, fA1, fB0, fB1, cOne]

theorem ok_foldPosPre : ∀ o ∈ foldPosPre, o.Ok := by
  simp +decide [foldPosPre, SOp.Ok, Trk, regs, fX, fK, fc0, fc1, fB0, fB1, fA0, fA1]

theorem ok_foldLanePre : ∀ o ∈ foldLanePre, o.Ok := by
  simp +decide [foldLanePre, SOp.Ok, Trk, regs, fP, fT, fa0, fa1, fb0, fb1, fc0, fc1,
    ft0, ft1, ft2, ft3, ft4, fG, fV, fW, fQ1, fQ, cOne]

theorem ok_foldLanePost : ∀ o ∈ foldLanePost, o.Ok := by
  simp +decide [foldLanePost, SOp.Ok, Trk, regs, fP, fQ, f4, f2]

theorem ok_foldPosPost : ∀ o ∈ foldPosPost, o.Ok := by
  simp +decide [foldPosPost, SOp.Ok, Trk, regs, fK, cOne]

/-- The registers both loops keep from the prologue. -/
def keepL : List ℕ := [fG, f4, f2, fNn, fA0, fA1, fB0, fB1]

theorem trk_of_mem {r : ℕ} (h : r ∈ keepL) : Trk r := by
  simp only [keepL, fG, f4, f2, fNn, fA0, fA1, fB0, fB1, List.mem_cons, List.not_mem_nil, or_false] at h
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
  have hH64 : 2 ^ h < 2 ^ 64 :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right h m)) hK
  have hM64 : 2 ^ m < 2 ^ 64 :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left m h)) hK
  have hs := hM.1
  have c1 : rd s.M 0 = 1 := hM.2 0 (by decide)
  simp only [regs] at hin hch hout hs
  suffices H : (∀ k < K, rdE2 (semXIR I (foldIR h m inB outB chA) s).M (outB + 2 * k) =
        foldV s.M inB chA m k) ∧
      (∀ x, regs ≤ x → (x < outB ∨ outB + 2 * K ≤ x) →
        rd (semXIR I (foldIR h m inB outB chA) s).M x = rd s.M x) ∧
      Inv (semXIR I (foldIR h m inB outB chA) s).M by
    exact ⟨H.1, H.2.1, H.2.2, sem_o I _ s (by simp [foldIR, foldPosBody, foldLaneBody, hasOut, basis_out_free, hasOut_sIR])⟩
  rw [foldIR, semXIR_seq]
  · obtain ⟨p1, p2, p3, -⟩ := sIR_sem I (rd s.M) (foldPro h m inB outB chA) s (rd s.M) hM (ok_foldPro h m inB outB chA)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (foldPro_run (h := h) (m := m) (inB := inB) (outB := outB) (chA := chA) (rd s.M) (rd s.M) c1 (by omega) (by simp only [regs]; omega)).1
    obtain ⟨-, v1, v2, v3, v5, v6, v7, v8, vN2, v9, v10, v11, v12, -⟩ :=
      foldPro_run (h := h) (m := m) (inB := inB) (outB := outB) (chA := chA) (rd s.M) (rd s.M) c1 (by omega)
        (by simp only [regs]; omega)
    have z0 := size_sIR I (foldPro h m inB outB chA) s
    generalize semXIR I (sIR (foldPro h m inB outB chA)) s = s0 at p1 p2 p3 z0
    have q : ∀ r, Trk r → rd s0.M r = sRun (rd s.M) (foldPro h m inB outB chA) (rd s.M) r := p1
    have hTrk : ∀ r, r < regs → 9 ≤ r → Trk r := fun r h1 h2 ↦ ⟨h1, Or.inr h2⟩
    -- outer loop invariant over positions `p ≤ 2 ^ h`
    let Pout : ℕ → St → Prop := fun p s' ↦ Inv s'.M ∧ s'.M.size = s.M.size ∧
      rd s'.M fP = toWord (inB + 4 * (p * 2 ^ m)) ∧ rd s'.M fQ = toWord (outB + 2 * (p * 2 ^ m)) ∧
      rd s'.M fK = toWord p ∧ (∀ r ∈ keepL, rd s'.M r = rd s0.M r) ∧
      (∀ k < p * 2 ^ m, rdE2 s'.M (outB + 2 * k) = foldV s.M inB chA m k) ∧
      (∀ x, regs ≤ x → (x < outB ∨ outB + 2 * (p * 2 ^ m) ≤ x) → rd s'.M x = rd s.M x)
    have hE2 : ∀ i, i ≠ fC2 → i ≠ cTmp → rd (entryK fC2 fN2 (toWord (2 ^ h)) s0.M) i = rd s0.M i :=
      fun i h1 h2 ↦ entryK_frame _ (Ne.symm h1) (Ne.symm h2)
    have h0 : Pout 0 ⟨entryK fC2 fN2 (toWord (2 ^ h)) s0.M, s0.o⟩ := by
      refine ⟨inv_entryK p3 (by decide), by simp only [size_entryK, z0], ?_, ?_, ?_, fun r hr ↦ ?_,
        fun k hk ↦ absurd hk (by simp), fun x hx _ ↦ ?_⟩ <;> dsimp only
      · rw [hE2 _ (by decide) (by decide), q _ (hTrk _ (by decide) (by decide)), v1]; simp
      · rw [hE2 _ (by decide) (by decide), q _ (hTrk _ (by decide) (by decide)), v2]; simp
      · rw [hE2 _ (by decide) (by decide), q _ (hTrk _ (by decide) (by decide)), v3]
      · have := trk_of_mem hr
        rw [hE2 _ (by simp only [keepL, fG, f4, f2, fNn, fA0, fA1, fB0, fB1, List.mem_cons, List.not_mem_nil,
          or_false] at hr; simp only [fC2]; omega) (by simp only [Trk, cTmp] at this ⊢; omega)]
      · simp only [regs] at hx
        rw [hE2 _ (by simp only [fC2]; omega) (by simp only [cTmp]; omega), p2 x (by simp only [regs]; omega)]
    have hstep_out : ∀ p s', p < 2 ^ h → Pout p s' → Pout (p + 1) (decS fC2 (semXIR I (foldPosBody m) s')) := by
      rintro p s' hp ⟨o1, o2, o3, o4, o5, o6, o7, o8⟩
      have hp64 : p < 2 ^ 64 := lt_trans hp hH64
      have hpK : (p + 1) * 2 ^ m ≤ K := by
        rw [hKdef, pow_add]; exact Nat.mul_le_mul_right (2 ^ m) hp
      have k0 : ∀ r ∈ keepL, rd s'.M r = sRun (rd s.M) (foldPro h m inB outB chA) (rd s.M) r :=
        fun r hr ↦ (o6 r hr).trans (q r (trk_of_mem hr))
      -- hoisted position setup: `sIR foldPosPre`
      obtain ⟨pp0, pp1, pp2, pp3⟩ := foldPosPre_run (rd s'.M) (rd s'.M) o5 hp64
      rw [foldPosBody, semXIR_seq]
      obtain ⟨pa1, pa2, pa3, -⟩ := sIR_sem I (rd s'.M) foldPosPre s' (rd s'.M) o1 ok_foldPosPre (fun _ _ ↦ rfl)
        (fun _ _ ↦ rfl) pp0
      have zp1 := size_sIR I foldPosPre s'
      generalize semXIR I (sIR foldPosPre) s' = sp1 at pa1 pa2 pa3 zp1
      have nPP : ∀ r, Trk r → r ∉ posPreDst → rd sp1.M r = rd s'.M r := fun r hr hn ↦ (pa1 r hr).trans (pp3 r hn)
      have hfc0_val : rd sp1.M fc0 = mulKW (rd s.M (chA + 2)) (toWord (encode p)) ^^^ rd s.M chA := by
        rw [pa1 _ (hTrk _ (by decide) (by decide)), pp1, k0 fB0 (by simp [keepL]), v11, k0 fA0 (by simp [keepL]), v9]
      have hfc1_val : rd sp1.M fc1 = mulKW (rd s.M (chA + 3)) (toWord (encode p)) ^^^ rd s.M (chA + 1) := by
        rw [pa1 _ (hTrk _ (by decide) (by decide)), pp2, k0 fB1 (by simp [keepL]), v12, k0 fA1 (by simp [keepL]), v10]
      -- inner lane loop over `u ≤ 2 ^ m`
      rw [semXIR_seq]
      let Pin : ℕ → St → Prop := fun u t ↦ Inv t.M ∧ t.M.size = s.M.size ∧
        rd t.M fP = toWord (inB + 4 * (p * 2 ^ m + u)) ∧ rd t.M fQ = toWord (outB + 2 * (p * 2 ^ m + u)) ∧
        rd t.M fK = toWord p ∧ rd t.M fc0 = rd sp1.M fc0 ∧ rd t.M fc1 = rd sp1.M fc1 ∧
        (∀ r ∈ keepL, rd t.M r = rd s0.M r) ∧
        (∀ k < p * 2 ^ m + u, rdE2 t.M (outB + 2 * k) = foldV s.M inB chA m k) ∧
        (∀ x, regs ≤ x → (x < outB ∨ outB + 2 * (p * 2 ^ m + u) ≤ x) → rd t.M x = rd s.M x)
      have hE1 : ∀ i, i ≠ fC → i ≠ cTmp → rd (entryK fC fNn (toWord (2 ^ m)) sp1.M) i = rd sp1.M i :=
        fun i h1 h2 ↦ entryK_frame _ (Ne.symm h1) (Ne.symm h2)
      have hin0 : Pin 0 ⟨entryK fC fNn (toWord (2 ^ m)) sp1.M, sp1.o⟩ := by
        refine ⟨inv_entryK pa3 (by decide), by simp only [size_entryK, zp1, o2], ?_, ?_, ?_, ?_, ?_,
          fun r hr ↦ ?_, fun k hk ↦ ?_, fun x hx hx' ↦ ?_⟩ <;> dsimp only
        · rw [hE1 _ (by decide) (by decide), nPP _ (hTrk _ (by decide) (by decide)) (by decide), o3, Nat.add_zero]
        · rw [hE1 _ (by decide) (by decide), nPP _ (hTrk _ (by decide) (by decide)) (by decide), o4, Nat.add_zero]
        · rw [hE1 _ (by decide) (by decide), nPP _ (hTrk _ (by decide) (by decide)) (by decide), o5]
        · rw [hE1 _ (by decide) (by decide)]
        · rw [hE1 _ (by decide) (by decide)]
        · have ht := trk_of_mem hr
          simp only [keepL, fG, f4, f2, fNn, fA0, fA1, fB0, fB1, List.mem_cons, List.not_mem_nil, or_false] at hr
          rw [hE1 _ (by simp only [fC]; omega) (by simp only [cTmp]; omega),
            nPP _ ht (by simp only [posPreDst, fX, fc0, fc1, List.mem_cons, List.not_mem_nil, or_false]; omega),
            o6 r (by simp only [keepL, fG, f4, f2, fNn, fA0, fA1, fB0, fB1, List.mem_cons, List.not_mem_nil, or_false]; omega)]
        · rw [Nat.add_zero] at hk
          have h1 := o7 k hk
          simp only [rdE2, rdK] at h1 ⊢
          rw [hE1 _ (by simp only [fC]; omega) (by simp only [cTmp]; omega),
            hE1 _ (by simp only [fC]; omega) (by simp only [cTmp]; omega),
            pa2 _ (by simp only [regs]; omega), pa2 _ (by simp only [regs]; omega), h1]
        · rw [Nat.add_zero] at hx'
          simp only [regs] at hx
          rw [hE1 _ (by simp only [fC]; omega) (by simp only [cTmp]; omega),
            pa2 x (by simp only [regs]; omega), o8 x (by simp only [regs]; omega) hx']
      have hstep_in : ∀ u t, u < 2 ^ m → Pin u t → Pin (u + 1) (decS fC (semXIR I foldLaneBody t)) := by
        rintro u t hu ⟨i1, i2, i3, i4, i5, ic0, ic1, i6, i7, i8⟩
        have k4 : ∀ r ∈ keepL, rd t.M r = sRun (rd s.M) (foldPro h m inB outB chA) (rd s.M) r :=
          fun r hr ↦ (i6 r hr).trans (q r (trk_of_mem hr))
        set j := p * 2 ^ m + u with hjdef
        have hjK : j + 1 ≤ K := by
          have : p * 2 ^ m + 2 ^ m = (p + 1) * 2 ^ m := by ring
          omega
        have hPj : inB + 4 * j + 3 < inB + 4 * K := by omega
        have hQj : outB + 2 * j + 1 < outB + 2 * K := by omega
        obtain ⟨pr0, pr1, pr2, pr3, pr4⟩ := foldLanePre_run (rd t.M) (rd t.M) i3 i4
          (i1.2 0 (by decide)) (by omega) (by omega) (by simp only [regs]; omega)
        rw [foldLaneBody, semXIR_seq]
        obtain ⟨a1, a2, a3, -⟩ := sIR_sem I (rd t.M) foldLanePre t (rd t.M) i1 ok_foldLanePre (fun _ _ ↦ rfl)
          (fun _ _ ↦ rfl) pr0
        have z1 := size_sIR I foldLanePre t
        generalize semXIR I (sIR foldLanePre) t = s1 at a1 a2 a3 z1
        have nP : ∀ r, Trk r → r ∉ lanePreDst → rd s1.M r = rd t.M r := fun r hr hn ↦ (a1 r hr).trans (pr4 r hn)
        -- the stores
        rw [semXIR_seq]
        obtain ⟨c1, c2, hM2⟩ := store_sem I s1 a3 (p := fQ) (v := fV) (x := outB + 2 * j) (by decide) (by decide)
          ((nP _ (hTrk _ (by decide) (by decide)) (by decide)).trans i4) (by simp only [regs]; omega) (by omega)
          (by omega)
        have z2 := size_sem I (.store fQ fV) s1
        generalize semXIR I (.store fQ fV) s1 = s2 at c1 c2 hM2 z2
        rw [semXIR_seq]
        obtain ⟨d1, d2, hM3⟩ := store_sem I s2 hM2 (p := fQ1) (v := fW) (x := outB + 2 * j + 1) (by decide)
          (by decide) (by rw [c2 _ (by simp only [fQ1]; omega) (by decide), a1 _ (hTrk _ (by decide) (by decide)),
            pr3]) (by simp only [regs]; omega) (by omega) (by omega)
        have z3 := size_sem I (.store fQ1 fW) s2
        generalize semXIR I (.store fQ1 fW) s2 = s3 at d1 d2 hM3 z3
        -- registers of `s3`
        have r3 : ∀ r, Trk r → r ≠ cTmp → rd s3.M r = rd s1.M r := fun r hr hc ↦ by
          rw [d2 r (by simp only [Trk, regs] at hr; omega) hc, c2 r (by simp only [Trk, regs] at hr; omega) hc]
        obtain ⟨po0, po1, po2, po4⟩ := foldLanePost_run (rd s3.M) (rd s3.M) (P := inB + 4 * j) (Q := outB + 2 * j)
          (by rw [r3 _ (hTrk _ (by decide) (by decide)) (by decide), nP _ (hTrk _ (by decide) (by decide))
            (by decide), i3])
          (by rw [r3 _ (hTrk _ (by decide) (by decide)) (by decide), nP _ (hTrk _ (by decide) (by decide))
            (by decide), i4])
          (by rw [r3 _ (hTrk _ (by decide) (by decide)) (by decide), nP _ (hTrk _ (by decide) (by decide))
            (by decide), k4 f4 (by simp [keepL]), v6])
          (by rw [r3 _ (hTrk _ (by decide) (by decide)) (by decide), nP _ (hTrk _ (by decide) (by decide))
            (by decide), k4 f2 (by simp [keepL]), v7])
        obtain ⟨e1, e2, e3, -⟩ := sIR_sem I (rd s3.M) foldLanePost s3 (rd s3.M) hM3 ok_foldLanePost (fun _ _ ↦ rfl)
          (fun _ _ ↦ rfl) po0
        have z4 := size_sIR I foldLanePost s3
        generalize semXIR I (sIR foldLanePost) s3 = s4 at e1 e2 e3 z4
        have hd : ∀ x, x ≠ fC → rd (decS fC s4).M x = rd s4.M x := fun x hx ↦ rd_decS (Ne.symm hx) _
        have hH : ∀ x, regs ≤ x → x ≠ outB + 2 * j → x ≠ outB + 2 * j + 1 →
            rd (decS fC s4).M x = rd t.M x := fun x hx h1 h2 ↦ by
          simp only [regs] at hx
          rw [hd x (by simp only [fC]; omega), e2 x (by simp only [regs]; omega),
            d2 x h2 (by simp only [cTmp]; omega), c2 x h1 (by simp only [cTmp]; omega), a2 x (by simp only [regs]; omega)]
        have v0 : rd (decS fC s4).M (outB + 2 * j) = rd s1.M fV := by
          rw [hd _ (by simp only [fC]; omega), e2 _ (by simp only [regs]; omega),
            d2 _ (by omega) (by simp only [cTmp]; omega), c1]
        have w0 : rd (decS fC s4).M (outB + 2 * j + 1) = rd s1.M fW := by
          rw [hd _ (by simp only [fC]; omega), e2 _ (by simp only [regs]; omega), d1,
            c2 _ (by simp only [fW]; omega) (by decide)]
        have hin' : ∀ i < 4, rd t.M (inB + 4 * j + i) = rd s.M (inB + 4 * j + i) := fun i hi ↦
          i8 _ (by simp only [regs]; omega) (by omega)
        refine ⟨inv_decS e3 (by decide), by rw [size_decS, z4, z3, z2, z1, i2], ?_, ?_, ?_, ?_, ?_,
          fun r hr ↦ ?_, fun k hk ↦ ?_, fun x hx hx' ↦ ?_⟩
        · rw [hd _ (by decide), e1 _ (hTrk _ (by decide) (by decide)), po1]; rfl
        · rw [hd _ (by decide), e1 _ (hTrk _ (by decide) (by decide)), po2]; rfl
        · rw [hd _ (by decide), e1 _ (hTrk _ (by decide) (by decide)), po4 _ (by decide) (by decide),
            r3 _ (hTrk _ (by decide) (by decide)) (by decide), nP _ (hTrk _ (by decide) (by decide)) (by decide), i5]
        · rw [hd _ (by decide), e1 _ (hTrk _ (by decide) (by decide)), po4 _ (by decide) (by decide),
            r3 _ (hTrk _ (by decide) (by decide)) (by decide), nP _ (hTrk _ (by decide) (by decide)) (by decide), ic0]
        · rw [hd _ (by decide), e1 _ (hTrk _ (by decide) (by decide)), po4 _ (by decide) (by decide),
            r3 _ (hTrk _ (by decide) (by decide)) (by decide), nP _ (hTrk _ (by decide) (by decide)) (by decide), ic1]
        · have ht := trk_of_mem hr
          simp only [keepL, fG, f4, f2, fNn, fA0, fA1, fB0, fB1, List.mem_cons, List.not_mem_nil, or_false] at hr
          rw [hd _ (by simp only [fC]; omega), e1 _ ht, po4 _ (by simp only [fP]; omega) (by simp only [fQ]; omega),
            r3 _ ht (by simp only [cTmp]; omega), nP _ ht (by
              simp only [lanePreDst, fa0, fT, fa1, fb0, fb1, ft0, ft1, ft2, ft3, ft4, fV, fW, fQ1,
                List.mem_cons, List.not_mem_nil, or_false]; omega), i6 r (by
              simp only [keepL, fG, f4, f2, fNn, fA0, fA1, fB0, fB1, List.mem_cons, List.not_mem_nil, or_false]
              omega)]
        · rw [show p * 2 ^ m + (u + 1) = j + 1 by omega] at hk
          rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
          · have h1 := i7 k hk
            simp only [rdE2, rdK] at h1 ⊢
            rw [hH _ (by simp only [regs]; omega) (by omega) (by omega),
              hH _ (by simp only [regs]; omega) (by omega) (by omega), h1]
          · simp only [rdE2, rdK]
            rw [v0, w0, a1 _ (hTrk _ (by decide) (by decide)), a1 _ (hTrk _ (by decide) (by decide)), pr1, pr2]
            have g4 := k4 fG (by simp [keepL])
            rw [v5] at g4
            rw [ic0, ic1, hfc0_val, hfc1_val, g4]
            have x0 := hin' 0 (by norm_num)
            have x1 := hin' 1 (by norm_num)
            have x2 := hin' 2 (by norm_num)
            have x3 := hin' 3 (by norm_num)
            simp only [Nat.add_zero] at x0
            rw [x0, x1, x2, x3]
            have ediv : j / 2 ^ m = p := by
              rw [hjdef, Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hu, Nat.zero_add]
            have hep : toWord (encode p) = toWord (encode (j / 2 ^ m)) := by rw [ediv]
            rw [hep]
            obtain ⟨f1, f2⟩ := foldArith (rd s.M (inB + 4 * j)) (rd s.M (inB + 4 * j + 1))
              (rd s.M (inB + 4 * j + 2)) (rd s.M (inB + 4 * j + 3)) (rd s.M chA) (rd s.M (chA + 1))
              (rd s.M (chA + 2)) (rd s.M (chA + 3)) (toWord (encode (j / 2 ^ m))) (toWord 2) rfl
            rw [f1, f2]
            rfl
        · rw [hH x hx (by omega) (by omega), i8 x hx (by omega)]
      have hfin_in := loopK_run I foldLaneBody Pin sp1 pa3 (c := fC) (n := fNn) (K := 2 ^ m) (by decide) (by decide)
        (by decide) (by rw [nPP _ (hTrk _ (by decide) (by decide)) (by decide), k0 fNn (by simp [keepL]), v8])
        hM64 hin0 hstep_in
      generalize semXIR I (.loopK fC fNn (toWord (2 ^ m)) foldLaneBody) sp1 = sp2 at hfin_in
      obtain ⟨in1, in2, in3, in4, in5, -, -, in6, in7, in8⟩ := hfin_in
      -- outer position increment: `sIR foldPosPost`
      obtain ⟨pp0', pp1', pp2'⟩ := foldPosPost_run (rd sp2.M) (rd sp2.M) in5 (in1.2 0 (by decide))
      obtain ⟨pe1, pe2, pe3, -⟩ := sIR_sem I (rd sp2.M) foldPosPost sp2 (rd sp2.M) in1 ok_foldPosPost (fun _ _ ↦ rfl)
        (fun _ _ ↦ rfl) pp0'
      have zp3 := size_sIR I foldPosPost sp2
      generalize semXIR I (sIR foldPosPost) sp2 = sp3 at pe1 pe2 pe3 zp3
      have hd2 : ∀ x, x ≠ fC2 → rd (decS fC2 sp3).M x = rd sp3.M x := fun x hx ↦ rd_decS (Ne.symm hx) _
      have epm : p * 2 ^ m + 2 ^ m = (p + 1) * 2 ^ m := by ring
      refine ⟨inv_decS pe3 (by decide), by rw [size_decS, zp3, in2], ?_, ?_, ?_, fun r hr ↦ ?_,
        fun k hk ↦ ?_, fun x hx hx' ↦ ?_⟩
      · rw [hd2 _ (by decide), pe1 _ (hTrk _ (by decide) (by decide)), pp2' _ (by decide), in3, epm]
      · rw [hd2 _ (by decide), pe1 _ (hTrk _ (by decide) (by decide)), pp2' _ (by decide), in4, epm]
      · rw [hd2 _ (by decide), pe1 _ (hTrk _ (by decide) (by decide)), pp1']
      · have ht := trk_of_mem hr
        simp only [keepL, fG, f4, f2, fNn, fA0, fA1, fB0, fB1, List.mem_cons, List.not_mem_nil, or_false] at hr
        rw [hd2 _ (by simp only [fC2]; omega), pe1 _ ht, pp2' _ (by simp only [fK]; omega),
          in6 r (by simp only [keepL, fG, f4, f2, fNn, fA0, fA1, fB0, fB1, List.mem_cons, List.not_mem_nil, or_false]; omega)]
      · rw [← epm] at hk
        have h1 := in7 k hk
        simp only [rdE2, rdK] at h1 ⊢
        rw [hd2 _ (by simp only [fC2]; omega), hd2 _ (by simp only [fC2]; omega),
          pe2 _ (by simp only [regs]; omega), pe2 _ (by simp only [regs]; omega), h1]
      · rw [← epm] at hx'
        simp only [regs] at hx
        rw [hd2 _ (by simp only [fC2]; omega), pe2 x (by simp only [regs]; omega), in8 x (by simp only [regs]; omega) hx']
    have hfin := loopK_run I (foldPosBody m) Pout s0 p3 (c := fC2) (n := fN2) (K := 2 ^ h) (by decide) (by decide)
      (by decide) ((q _ (hTrk _ (by decide) (by decide))).trans vN2) hH64 h0 hstep_out
    obtain ⟨f1, -, -, -, -, -, f7, f8⟩ := hfin
    have hpm : 2 ^ h * 2 ^ m = K := by rw [hKdef, pow_add]
    rw [hpm] at f7 f8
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
