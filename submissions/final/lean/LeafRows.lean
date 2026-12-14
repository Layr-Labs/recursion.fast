import LeafMachine
import Subfield32Static
import LvmXComputes
import LvmXDecCost

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 500000

namespace Lvm6.Leaf
open RecursionFast Lvm.X Lvm.FS Lvm6.Subfield32.Static

/-- In-place pass after the log reads. Registers 16 and 17 walk positions and row addresses. -/
def addr (i : Nat) : XIR := .blk [.const 20 (toWord i), .op .add 20 17 20]

def fetch (j : Nat) : XIR :=
  if j = 0 then .blk [.op .or (reg j) 16 16]
  else if j ≤ 29 then .seq (addr (j-1)) (.load (reg j) 20)
  else .blk [.const (reg j) 0]

def loads : Nat → XIR
  | 0 => .blk []
  | j+1 => .seq (loads j) (fetch j)

def saves : Nat → List Nat → XIR
  | _, [] => .blk []
  | j, t::ts => .seq (addr j) (.seq (.store 20 (reg t)) (saves (j+1) ts))

def advance : XIR := .blk [.const 20 (toWord 46), .op .add 17 17 20, .op .add 16 16 0]

def body : XIR := .seq (loads 72) (.seq (.blk (program.flatMap emit)) (.seq (saves 0 slots) advance))

def base := 134217728
def count := 8388608
def setup : XIR := .blk [.const 16 0, .const 17 (toWord base), .const 18 (toWord count)]
def pass : XIR := .seq setup (.loopK 19 18 (toWord count) body)

theorem checked : wellFormed pass = true ∧ fixed pass = true ∧ hasOut pass = false ∧
    Lvm6.FD.hasOutF pass = false ∧ sizeIR pass ≤ 12000 ∧ cost pass 0 ≤ 110000000000 := by decide +kernel

theorem wf : WF pass := (wellFormed_iff _).mp checked.1
theorem noLoop : NoLoopT pass := (fixed_iff _).mp checked.2.1
theorem cost_bound (t : Nat) : cost pass t ≤ 110000000000 := by
  rw [cost_fixed _ _ noLoop]; exact checked.2.2.2.2.2
theorem noOut (t : Nat) : outs pass t = 0 := outs_zero _ t checked.2.2.2.1

theorem addr_sem (I : Array Word) (s : St) (hI : Inv s.M) (a i : Nat) (ha : rd s.M 17 = toWord a) :
    rd (semXIR I (addr i) s).M 20 = toWord (a+i) ∧
    (∀ y, y ≠ 20 → rd (semXIR I (addr i) s).M y = rd s.M y) ∧ Inv (semXIR I (addr i) s).M := by
  have hz : 256 ≤ s.M.size := hI.1
  refine ⟨?_, fun y hy => ?_, inv_sem I (P := addr i) (by simp [addr, WF, Prim.dst]) hI⟩ <;>
    simp (disch := first | decide | (simp only [size_set]; omega) | omega) only [addr, semXIR, runPrims, List.foldl, Prim.run,
      rd_set_self, rd_set_ne, ha, add_toWord, size_set]

def inputAt (M : Mem) (a j : Nat) : Word :=
  if j = 0 then rd M 16 else if j ≤ 29 then rd M (a + (j-1)) else 0

theorem fetch_sem (I : Array Word) (s : St) (hI : Inv s.M) (a j : Nat)
    (ha : rd s.M 17 = toWord a) (hlo : 256 ≤ a) (ha' : a + 46 < 2^64) (hj : j < 72) :
    rd (semXIR I (fetch j) s).M (reg j) = inputAt s.M a j ∧
    (∀ y, y ≠ 20 → y ≠ reg j → rd (semXIR I (fetch j) s).M y = rd s.M y) ∧
    Inv (semXIR I (fetch j) s).M := by
  have hz : 256 ≤ s.M.size := hI.1
  unfold fetch inputAt
  split
  · refine ⟨?_, fun y hy hy' => ?_, inv_sem I (by simp [WF, Prim.dst, reg]; omega) hI⟩ <;>
      simp only [semXIR, runPrims, Prim.run, List.foldl, XOp.eval, BitVec.or_self] <;>
      first | exact rd_set_self (by unfold reg; omega) | exact rd_set_ne (Ne.symm hy')
  split
  · obtain ⟨h, f, v⟩ := addr_sem I s hI a (j-1) ha
    rw [semXIR_seq]
    obtain ⟨u, g, w⟩ := load_sem I _ v (d := reg j) (by unfold reg; omega) (by unfold reg regs; omega) h (by omega)
    refine ⟨?_, fun y hy hy' => (g y hy').trans (f y hy), w⟩
    rw [u, f _ (by omega)]
  · refine ⟨?_, fun y hy hy' => ?_, inv_sem I (by simp [WF, Prim.dst, reg]; omega) hI⟩ <;>
      simp only [semXIR, runPrims, Prim.run, List.foldl] <;> first | exact rd_set_self (by unfold reg; omega) | exact rd_set_ne (Ne.symm hy')

theorem loads_sem (I : Array Word) (s : St) (hI : Inv s.M) (a : Nat)
    (ha : rd s.M 17 = toWord a) (hlo : 256 ≤ a) (ha' : a + 46 < 2^64) (n : Nat) (hn : n ≤ 72) :
    (∀ j < n, rd (semXIR I (loads n) s).M (reg j) = inputAt s.M a j) ∧
    (∀ y, y < 20 ∨ 256 ≤ y → rd (semXIR I (loads n) s).M y = rd s.M y) ∧
    Inv (semXIR I (loads n) s).M := by
  induction n with
  | zero => exact ⟨by simp, fun _ _ => rfl, hI⟩
  | succ n ih =>
    obtain ⟨u, f, v⟩ := ih (by omega)
    obtain ⟨u', f', v'⟩ := fetch_sem I _ v a n ((f 17 (by decide)).trans ha) hlo ha' hn
    rw [loads, semXIR_seq]
    refine ⟨fun j hj => ?_, fun y hy => (f' y (by omega) (by unfold reg; omega)).trans (f y hy), v'⟩
    by_cases he : j = n
    · subst j
      rw [u', inputAt, inputAt, f 16 (by decide), f _ (by omega)]
    · rw [f' _ (by unfold reg; omega) (by unfold reg; omega), u j (by omega)]

theorem load_realizes (I : Array Word) (s : St) (hI : Inv s.M) (a p : Nat) (bs : Bytes)
    (hp : rd s.M 16 = toWord p) (ha : rd s.M 17 = toWord a) (hlo : 256 ≤ a) (ha' : a + 46 < 2^64)
    (hrow : ∀ j < 29, rd s.M (a+j) = (packBytes bs).getD j 0) :
    Realizes (semXIR I (loads 72) s).M (start p bs) := by
  refine ⟨by simp [start, fromWords], fun j hj => ?_⟩
  rw [(loads_sem I s hI a ha hlo ha' 72 le_rfl).1 j hj]
  simp only [start, fromWords, packFast_eq, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hj,
    dite_true, Option.getD_some, inputAt, hp, List.getElem?_toArray]
  split
  · rfl
  split
  · rw [hrow _ (by omega), List.getD_eq_getElem?_getD]
  rfl

theorem saves_sem (I : Array Word) (s : St) (hI : Inv s.M) (a j : Nat) (ts : List Nat)
    (ha : rd s.M 17 = toWord a) (hlo : 256 ≤ a) (ha' : a + 46 < 2^64) (hsz : a+46 ≤ s.M.size)
    (ht : ∀ t ∈ ts, t < 72) (hj : j + ts.length ≤ 46) :
    (∀ k < ts.length, rd (semXIR I (saves j ts) s).M (a + (j+k)) = rd s.M (reg (ts.getD k 0))) ∧
    (∀ y, y ≠ 4 → y ≠ 20 → (y < a+j ∨ a+j+ts.length ≤ y) →
      rd (semXIR I (saves j ts) s).M y = rd s.M y) ∧
    Inv (semXIR I (saves j ts) s).M := by
  induction ts generalizing s j with
  | nil => exact ⟨by simp, fun _ _ _ _ => rfl, hI⟩
  | cons t ts ih =>
    simp only [List.length_cons] at hj ⊢
    have ht' := ht t (by simp)
    obtain ⟨u, f, v⟩ := addr_sem I s hI a j ha
    obtain ⟨u', f', v'⟩ := store_sem I _ v (v := reg t) (by decide) (by unfold reg cTmp; omega)
      u (by unfold regs; omega) (by omega) (by rw [size_sem]; omega)
    have h17 := (f' 17 (by omega) (by decide)).trans ((f 17 (by decide)).trans ha)
    obtain ⟨w, g, z⟩ := ih _ v' (j+1) h17 (by rw [size_sem, size_sem]; exact hsz)
      (fun q hq => ht q (by simp [hq])) (by omega)
    rw [saves, semXIR_seq, semXIR_seq]
    refine ⟨fun k hk => ?_, fun y hy hy' hy'' => ?_, z⟩
    · cases k with
      | zero =>
        rw [g _ (by omega) (by omega) (.inl (by omega)), Nat.add_zero, u', f _ (by unfold reg; omega)]
        rfl
      | succ k =>
        have htq : ts.getD k 0 < 72 := by
          rw [List.getD_eq_getElem _ _ (by omega)]; exact ht _ (List.mem_cons_of_mem _ (List.getElem_mem _))
        rw [show j+k.succ = j+1+k by omega, w k (by omega), f' _ (by unfold reg; omega) (by unfold reg cTmp; omega),
          f _ (by unfold reg; omega)]
        rfl
    · rw [g _ hy hy' (by omega), f' _ (by omega) hy, f _ hy']

attribute [local irreducible] program loads saves
theorem code_dst {q : Prim} (hq : q ∈ program.flatMap emit) :
    (5 ≤ q.dst ∧ q.dst ≤ 10) ∨ (64 ≤ q.dst ∧ q.dst < 136) := by
  obtain ⟨c, hc, h⟩ := List.mem_flatMap.mp hq
  have hg := List.all_eq_true.mp program_good c hc
  have hd : c.dst < 72 := by cases c <;> simp [Cmd.good, Cmd.dst] at * <;> omega
  have := emit_dst c q h
  unfold reg at *
  omega

theorem advance_sem (I : Array Word) (s : St) (hI : Inv s.M) (a p : Nat)
    (ha : rd s.M 17 = toWord a) (hp : rd s.M 16 = toWord p) :
    rd (semXIR I advance s).M 17 = toWord (a+46) ∧ rd (semXIR I advance s).M 16 = toWord (p+1) ∧
    (∀ y, 256 ≤ y → rd (semXIR I advance s).M y = rd s.M y) ∧ Inv (semXIR I advance s).M := by
  have hz : 256 ≤ s.M.size := hI.1
  have ho : rd s.M 0 = toWord 1 := hI.2 0 (by decide)
  refine ⟨?_, ?_, fun y hy => ?_, inv_sem I (P := advance) (by simp [advance, WF, Prim.dst]) hI⟩ <;>
    simp (disch := first | decide | omega | (simp only [size_set] at *; omega)) only [advance, semXIR, runPrims, List.foldl, Prim.run,
      rd_set_self, rd_set_ne, ha, hp, ho, add_toWord]

theorem body_sem (I : Array Word) (s : St) (hI : Inv s.M) (a p : Nat) (bs : Bytes)
    (hp : rd s.M 16 = toWord p) (ha : rd s.M 17 = toWord a) (hlo : 256 ≤ a) (ha' : a + 46 < 2^64)
    (hsz : a+46 ≤ s.M.size) (hrow : ∀ j < 29, rd s.M (a+j) = (packBytes bs).getD j 0) :
    (∀ k < 46, rd (semXIR I body s).M (a+k) = (recover p bs).getD k 0) ∧
    (∀ y, 256 ≤ y → (y < a ∨ a+46 ≤ y) → rd (semXIR I body s).M y = rd s.M y) ∧
    rd (semXIR I body s).M 17 = toWord (a+46) ∧ rd (semXIR I body s).M 16 = toWord (p+1) ∧
    Inv (semXIR I body s).M := by
  obtain ⟨-, f, v⟩ := loads_sem I s hI a ha hlo ha' 72 le_rfl
  have h := code_sem v (load_realizes I s hI a p bs hp ha hlo ha' hrow) _ program_good
  let z := semXIR I (.blk (program.flatMap emit)) (semXIR I (loads 72) s)
  have vz : Inv z.M := inv_runPrims (fun q hq => by have := code_dst hq; omega) v
  have fz : ∀ y, y = 16 ∨ y = 17 ∨ 256 ≤ y → rd z.M y = rd s.M y := by
    intro y hy
    exact (rd_runPrims_of_not_writes (ps := program.flatMap emit)
      (fun q hq => by have := code_dst hq; omega) _).trans (f y (by omega))
  have len : slots.length = 46 := by decide
  have validSlots : ∀ t ∈ slots, t < 72 :=
    fun t ht => of_decide_eq_true (List.all_eq_true.mp
      (show slots.all (fun v => decide (v < 72)) = true by decide) t ht)
  obtain ⟨u, g, w⟩ := saves_sem I z vz a 0 slots ((fz 17 (by decide)).trans ha) hlo ha'
    (by unfold z; rw [size_sem, size_sem]; exact hsz) validSlots (by omega)
  rw [len] at u g
  obtain ⟨r, t, m, n⟩ := advance_sem I _ w a p
    ((g 17 (by decide) (by decide) (by omega)).trans ((fz 17 (by decide)).trans ha))
    ((g 16 (by decide) (by decide) (by omega)).trans ((fz 16 (by decide)).trans hp))
  rw [body, semXIR_seq, semXIR_seq, semXIR_seq]
  refine ⟨fun k hk => ?_, fun y hy hy' => ?_, r, t, n⟩
  · have hk' : k < slots.length := by omega
    rw [m _ (by omega), ← Nat.zero_add k, u k hk, List.getD_eq_getElem _ _ hk', Nat.zero_add,
        recover, List.getD_eq_getElem _ _ (by simpa), List.getElem_map]
    exact h.2 _ (validSlots _ (List.getElem_mem _))
  · rw [m _ hy, g _ (by omega) (by omega) (by omega), fz _ (by omega)]

attribute [local irreducible] body entryK

def PassInv (M : Mem) (bs : Nat → Bytes) (n : Nat) (s : St) : Prop :=
  Inv s.M ∧ s.M.size = M.size ∧ rd s.M 16 = toWord n ∧ rd s.M 17 = toWord (base+46*n) ∧
    (∀ p < n, ∀ t < 46, rd s.M (base+46*p+t) = (recover p (bs p)).getD t 0) ∧
    (∀ y, 256 ≤ y → (y < base ∨ base+46*n ≤ y) → rd s.M y = rd M y)

theorem pass_sem (I : Array Word) (s : St) (hI : Inv s.M) (bs : Nat → Bytes)
    (hsz : base + 46*count ≤ s.M.size)
    (hrow : ∀ p < count, ∀ j < 29, rd s.M (base+46*p+j) = (packBytes (bs p)).getD j 0) :
    PassInv s.M bs count (semXIR I pass s) := by
  have vs : Inv (semXIR I setup s).M := inv_sem I (P := setup) (by simp [setup, WF, Prim.dst]) hI
  have hz : 256 ≤ s.M.size := hI.1
  rw [pass, semXIR_seq]
  refine loopK_run I body (PassInv s.M bs) _ vs (by decide) (by decide) (by decide) ?_ (by decide) ?_ ?_
  · simp (disch := first | decide | omega | (simp only [size_set]; omega)) only
      [setup, semXIR, runPrims, List.foldl, Prim.run, rd_set_self]
  · refine ⟨inv_entryK vs (by decide), ?_, ?_, ?_, by simp, fun y hy _ => ?_⟩
    · exact (size_entryK ..).trans (size_sem ..)
    all_goals
      simp (disch := first | decide | omega | (simp only [size_set, cTmp] at *; omega)) only
        [entryK_frame, setup, semXIR, runPrims, List.foldl, Prim.run, rd_set_self, rd_set_ne,
          Nat.mul_zero, Nat.add_zero, toWord_zero']
  · intro j z hj h
    obtain ⟨v, sz, hp, ha, doneRows, rest⟩ := h
    have hb : 256 ≤ base := by decide
    have hmax : base+46*count < 2^64 := by decide
    obtain ⟨u, f, r, t, w⟩ := body_sem I z v (base+46*j) j (bs j) hp ha (by omega) (by omega)
      (by omega) (fun k hk => (rest _ (by omega) (by omega)).trans (hrow j hj k hk))
    refine ⟨inv_decS w (by decide), (size_decS ..).trans ((size_sem ..).trans sz), ?_, ?_,
      fun p hpp k hk => ?_, fun y hy hy' => ?_⟩
    · rw [rd_decS (by decide), t]
    · rw [rd_decS (by decide), r, Nat.mul_succ, Nat.add_assoc]
    · rw [rd_decS (by omega)]
      by_cases he : p = j
      · subst p; exact u _ hk
      · rw [f _ (by omega) (by omega), doneRows p (by omega) k hk]
    · rw [rd_decS (by omega), f _ hy (by omega), rest _ hy (by omega)]

end Lvm6.Leaf
