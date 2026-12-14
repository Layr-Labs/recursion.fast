import LeafProgram
import LvmXLoop
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 500000
namespace Lvm6.Leaf
open RecursionFast Lvm.X Lvm.FS

def reg (j : Nat) := 64+j

def Cmd.dst : Cmd → Nat
  | .lit d _ | .bit d .. | .scale d .. | .mask d .. | .mul d .. | .mac d .. => d

def Cmd.good : Cmd → Bool
  | .lit d _ => d < 72
  | .bit d a .. | .scale d a .. | .mask d a .. => decide (d < 72 ∧ a < 72)
  | .mul d a b | .mac d a b => decide (d < 72 ∧ a < 72 ∧ b < 72)

def emit : Cmd → List Prim
  | .lit d k => [.const (reg d) k.toBitVec]
  | .bit d a b k => [.const 9 b.toBitVec, .op .shr 9 (reg a) 9, .op .and 9 9 0,
      .const 10 k.toBitVec, .op .mul 9 9 10, .op .xor (reg d) (reg d) 9]
  | .scale d a k => .const 9 k.toBitVec :: mulKC (reg d) (reg a) 9
  | .mask d a k => [.const 9 k.toBitVec, .op .xor (reg d) (reg a) 9]
  | .mul d a b => mulKC (reg d) (reg a) (reg b)
  | .mac d a b => mulKC 9 (reg a) (reg b) ++ [.op .xor (reg d) (reg d) 9]

theorem emit_dst (c : Cmd) : ∀ q ∈ emit c, q.dst = reg c.dst ∨ (5 ≤ q.dst ∧ q.dst ≤ 10) := by
  cases c <;> simp [emit, Cmd.dst, mulKC, redC, Prim.dst]

def Realizes (M : Mem) (m : Array UInt64) : Prop :=
  m.size = 72 ∧ ∀ i < 72, rd M (reg i) = (m.getD i 0).toBitVec

theorem prodK_bits (a b : UInt64) : (prodK a b).toBitVec = mulKW a.toBitVec b.toBitVec := by
  apply_fun wK
  · rw [mulKW_spec]
    change Lvm.FK.toBF64 (V.kmulB ⟨a⟩ ⟨b⟩) = _
    rw [V.kmulB_eq, Lvm.FK.toBF64_mul]; rfl
  · exact fun x y h => congrArg BF64.toBitVec h

theorem shift_bits (a b : UInt64) :
    (a >>> b).toBitVec = XOp.shr.eval a.toBitVec b.toBitVec := by
  simp [XOp.eval, UInt64.toBitVec_shiftRight, UInt64.toNat_mod]

theorem run_size (m : Array UInt64) (c : Cmd) : (runCmd m c).size = m.size := by
  cases c <;> simp [runCmd]

theorem emit_sem {M : Mem} {m : Array UInt64} (hI : Inv M) (h : Realizes M m)
    (c : Cmd) (g : c.good = true) : Realizes (runPrims (emit c) M) (runCmd m c) := by
  obtain ⟨hs, hr⟩ := h
  have hz : 256 ≤ M.size := hI.1
  have ho : rd M 0 = 1 := hI.2 0 (by decide)
  refine ⟨(run_size _ _).trans hs, fun i hi => ?_⟩
  by_cases he : i = c.dst
  · subst i
    cases c <;> simp only [Cmd.good, decide_eq_true_eq] at g
    all_goals simp only [emit, Cmd.dst, runCmd, reg, runPrims_append, runPrims_cons, runPrims_nil, Prim.run]
    all_goals simp only [reg] at hr
    all_goals simp only [Cmd.dst] at hi
    all_goals simp (disch := first | assumption | decide | (exact inv_runPrims (ps := [.const 9 _]) (by simp [Prim.dst]) hI) |
      (apply mulKC_inv _ _ _ (by decide) hI) | (simp only [size_set, size_runPrims, regs, hs] at *; omega)) only
      [mulKC_run, mulKC_frame, rd_set_self, rd_set_ne, ho, hr, Array.getD_eq_getD_getElem?,
       Array.getElem?_setIfInBounds, hs, hi, ite_true, Option.getD_some, UInt64.toBitVec_xor,
       UInt64.toBitVec_mul, UInt64.toBitVec_and, shift_bits, prodK_bits]
    all_goals try simp only [XOp.eval, UInt64.toBitVec_ofNat]
    case bit => rfl
    case scale d a k =>
      have h9 : Inv (M.setIfInBounds 9 k.toBitVec) := inv_runPrims (ps := [.const 9 k.toBitVec]) (by simp [Prim.dst]) hI
      rw [mulKC_run h9 (by omega) (by unfold regs; omega) (by omega) (by decide), rd_set_ne (by omega), rd_set_self (by omega), hr _ g.2, Array.getD_eq_getD_getElem?]
  · rw [rd_runPrims_of_not_writes (fun q hq => by
      have hh := emit_dst c q hq; unfold reg at *; omega), hr i hi]
    cases c <;> simp [Cmd.dst] at he <;> simp [runCmd, Array.getD_eq_getD_getElem?, he, Ne.symm he]

theorem code_sem {M : Mem} {m : Array UInt64} (hI : Inv M) (h : Realizes M m)
    (cs : List Cmd) (g : cs.all Cmd.good = true) : Realizes (runPrims (cs.flatMap emit) M) (cs.foldl runCmd m) := by
  induction cs generalizing m M with
  | nil => exact h
  | cons c cs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at g
    rw [List.flatMap_cons, runPrims_append, List.foldl_cons]
    exact ih (inv_runPrims (fun q hq => by have := emit_dst c q hq; unfold reg at *; omega) hI)
      (emit_sem hI h c g.1) g.2

theorem program_good : program.all Cmd.good = true := by decide +kernel

end Lvm6.Leaf
