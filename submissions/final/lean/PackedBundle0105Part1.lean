import PackedBundle0105
import LvmDecideBase
import PackedBundle0063Part1
import LvmSelfEval

section ScopeLvmQSumcheckCore



/-!
# QA1 core: straight-line templates on QL's loops, their values as a fixed point, combinators

QA1's templates are written as instruction lists (`Ins`, operands `Src`: `loc k` this iteration's
row `k`, `prev k` the previous iteration's, `ext a` an affine address) and handed to QL's builder
as loop templates (`Ins.toLRow`, `Src.toOpd`: `loc ↦ cur`, `prev ↦ prev`, `ext ↦ abs`;
`LvmQBuild`). Their meaning is proved once, independently of the builder:

* **`Fix xv ins V`**: `V` lists one iteration's values; every writing row's value is its operation
  on `V` itself (`Ins.eval`), `xv` giving the `prev`/`ext` operands. **`fix_of_loop`**: in every
  memory where QL's `loop` holds (`loop_rel`), iteration `jf`'s cells form such a `V`.
* **Combinators** (`sumIns`, `hornerIns`, `loadI`) and their values on any fixed point (`sum_val`,
  `horner_val`, `polyEval_horner`): a gadget's correctness is then algebra on `V`.
* **Stream scalars**: the stream's lane `p` is input `K` cell `p` (WP-10); `loadE` of the lanes
  `q, q+1, q+2` is `feAt Σ (8q)`, the scalar `F` reads at byte `8q` (`load_feAt`).

New code (FR's verifier IR compiles SSA ops to R1CS rows, a different target).
-/

set_option autoImplicit false

namespace Lvm.Q1

open Lvm Lvm.Loop Lvm.Loop.Build

/-! ## Straight-line templates -/

/-- An operand of a template instruction. -/
inductive Src where
  /-- Instruction `k`'s result, this loop iteration. -/
  | loc (k : Nat)
  /-- Instruction `k`'s result, the previous iteration along dimension `0`. -/
  | prev (k : Nat)
  /-- Any other cell. -/
  | ext (a : Addr)
  deriving DecidableEq, Repr

instance : Inhabited Src := ⟨.ext default⟩

/-- A template instruction: an operation, its result memory, its operands. -/
structure Ins where
  /-- The operation. -/
  op : Op
  /-- The result memory. -/
  ty : Ty
  /-- The operands. -/
  args : List Src
  deriving DecidableEq, Repr

instance : Inhabited Ins := ⟨⟨.assert0, .K, []⟩⟩

/-- The value of an operand: `vs` holds this iteration's earlier results, `xv` the others. -/
def Src.val (xv : Src → FE) (vs : List FE) : Src → FE
  | .loc k => vs.getD k 0
  | s => xv s

/-- The value of an instruction (`0` for an assertion). -/
def Ins.eval (xv : Src → FE) (vs : List FE) (i : Ins) : FE :=
  let a (o : Nat) : FE := Src.val xv vs (i.args.getD o default)
  match i.op with
  | .muladd => a 0 * a 1 + a 2
  | .lin k k' => a 0 + FE.ofK k * a 1 + FE.ofK k'
  | .loadE => a 0 + FE.y * a 1 + FE.y * FE.y * a 2
  | .e2 f h => FE.ofK ((f.val fun o => (a o).c₀).coord h)
  | _ => 0

/-- An instruction only reads results of earlier instructions that write. -/
def Ins.locOk (ins : List Ins) (k : Nat) (i : Ins) : Bool :=
  (match i.op with
    | .muladd | .lin .. | .loadE | .assert0 | .e2 .. => true
    | _ => false) &&
  i.args.all fun s => match s with
    | .loc k' => decide (k' < k) && (ins.getD k' default).op != .assert0
    | .prev k' => decide (k' < ins.length) && (ins.getD k' default).op != .assert0
    | .ext _ => true

theorem locOk_op {ins : List Ins} {k : Nat} {i : Ins} (h : i.locOk ins k = true) :
    i.op = .muladd ∨ (∃ a b, i.op = .lin a b) ∨ i.op = .loadE ∨ i.op = .assert0 ∨ ∃ f h, i.op = .e2 f h := by
  unfold Ins.locOk at h
  split at h <;> simp_all

/-- The template check. -/
def SLok (ins : List Ins) : Bool :=
  (List.range ins.length).all fun k => (ins.getD k default).locOk ins k

/-! ## Stream scalars -/

theorem FE_mk_eq (a b c : FK) :
    (⟨a, b, c⟩ : FE) = FE.ofK a + FE.y * FE.ofK b + FE.y * FE.y * FE.ofK c := by
  apply Lvm.FE.toExt3_injective
  simp only [Lvm.FE.toExt3_add, Lvm.FE.toExt3_mul, Lvm.FE.toExt3_ofK]
  rw [Lvm.FE.toExt3_eq ⟨a, b, c⟩, Lvm.FE.toExt3_eq FE.y]
  simp [FE.y]
  ring

/-- The stream's lanes are the input `K` cells: `M.k p` is the lane at byte `8p`, for `p < T`. -/
def Streamed (M : Mem) (sig : ByteArray) (T : Nat) : Prop := ∀ p < T, M.k p = kAt sig (8 * p)

/-- **`loadE` of three stream lanes is `F`'s scalar at that byte.** -/
theorem load_feAt {M : Mem} {sig : ByteArray} {T : Nat} (hS : Streamed M sig T) {q : Nat}
    (hq : q + 2 < T) :
    FE.ofK (M.k q) + FE.y * FE.ofK (M.k (q + 1)) + FE.y * FE.y * FE.ofK (M.k (q + 2)) =
      feAt sig (8 * q) := by
  rw [hS q (by (clear * - hq; omega)), hS (q + 1) (by (clear * - hq; omega)), hS (q + 2) (by omega), feAt, FE_mk_eq]
  simp only [Nat.mul_add, Nat.mul_one]

/-! ## The template's values as a fixed point (for combinator lemmas) -/

/-- `V` is a fixed point of the template: every writing instruction's value is its evaluation on
`V` itself. `evalAll` is one (`fix_evalAll`); combinator lemmas are stated for any fixed point. -/
def Fix (xv : Src → FE) (ins : List Ins) (V : List FE) : Prop :=
  ∀ k < ins.length, (ins.getD k default).op ≠ .assert0 → V.getD k 0 = (ins.getD k default).eval xv V

theorem eval_congr (xv : Src → FE) {vs ws : List FE} (i : Ins)
    (h : ∀ k', Src.loc k' ∈ i.args → vs.getD k' 0 = ws.getD k' 0) : i.eval xv vs = i.eval xv ws := by
  have ha : ∀ o, Src.val xv vs (i.args.getD o default) = Src.val xv ws (i.args.getD o default) := by
    intro o
    by_cases ho : o < i.args.length
    · have hm : i.args.getD o default ∈ i.args := by
        rw [List.getD_eq_getElem _ _ ho]; exact List.getElem_mem ho
      revert hm
      cases i.args.getD o default with
      | loc k' => intro hm; exact h k' hm
      | prev k' => intro _; rfl
      | ext a => intro _; rfl
    · rw [List.getD_eq_default _ _ (by (clear * - ho; omega))]; rfl
  unfold Ins.eval
  simp only [ha]

/-- `seg` sits at position `n` of `ins`. -/
def Seg (ins : List Ins) (n : Nat) (seg : List Ins) : Prop :=
  ∀ i < seg.length, ins.getD (n + i) default = seg.getD i default

theorem seg_append (A seg B : List Ins) : Seg (A ++ seg ++ B) A.length seg := by
  intro i hi
  rw [List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_right (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)),
    show A.length + i - A.length = i by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega), List.getElem?_append_left hi,
    ← List.getD_eq_getElem?_getD]

theorem seg_sub {ins : List Ins} {n : Nat} {seg : List Ins} (h : Seg ins n seg) (A B : List Ins)
    (hs : seg = A ++ B) : Seg ins (n + A.length) B := by
  intro i hi
  have := h (A.length + i) (by rw [hs]; simp; omega)
  rw [← Nat.add_assoc] at this
  rw [this, hs, List.getD_eq_getElem?_getD, List.getElem?_append_right (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)),
    show A.length + i - A.length = i by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega), ← List.getD_eq_getElem?_getD]

theorem seg_len {ins : List Ins} {n : Nat} {seg : List Ins} (h : Seg ins n seg) (hlen : n + seg.length ≤ ins.length)
    {i : Nat} (hi : i < seg.length) : n + i < ins.length := by (clear * - hlen hi; omega)

/-- The value of instruction `n`, if it is `i`, in a fixed point. -/
theorem fix_at {xv : Src → FE} {ins : List Ins} {V : List FE} (hF : Fix xv ins V) {n : Nat}
    (hn : n < ins.length) {i : Ins} (hi : ins.getD n default = i) (hw : i.op ≠ .assert0) :
    V.getD n 0 = i.eval xv V := by
  rw [hF n hn (by rw [hi]; exact hw), hi]

/-! ## Template combinators -/

/-- A `muladd` instruction `a·b + d` into `E`. -/
def mulI (a b d : Src) : Ins := ⟨.muladd, .E, [a, b, d]⟩

/-- A `lin` instruction `a + k·b + k'` into `E`. -/
def linI (k k' : FK) (a b : Src) : Ins := ⟨.lin k k', .E, [a, b]⟩

/-- `a + b`. -/
def addI (a b : Src) : Ins := linI 1 0 a b

/-- `loadE` of three `K` cells `q, q + 1, q + 2` moving by `str` per loop step (one loop dimension). -/
def loadI (q : Nat) (str : List Nat) : Ins :=
  ⟨.loadE, .E, [.ext ⟨.K, q, str⟩, .ext ⟨.K, q + 1, str⟩, .ext ⟨.K, q + 2, str⟩]⟩

theorem eval_mulI (xv : Src → FE) (V : List FE) (a b d : Src) :
    (mulI a b d).eval xv V = a.val xv V * b.val xv V + d.val xv V := rfl

theorem eval_addI (xv : Src → FE) (V : List FE) (a b : Src) :
    (addI a b).eval xv V = a.val xv V + b.val xv V := by
  show a.val xv V + FE.ofK 1 * b.val xv V + FE.ofK 0 = _
  rw [show FE.ofK 1 = 1 from rfl, show FE.ofK 0 = 0 from rfl, one_mul, add_zero]

theorem eval_linI (xv : Src → FE) (V : List FE) (k k' : FK) (a b : Src) :
    (linI k k' a b).eval xv V = a.val xv V + FE.ofK k * b.val xv V + FE.ofK k' := rfl

/-- The chain `s₀ + c₀ + c₁ + …`, one `lin` per term, from position `n`. -/
def sumIns (n : Nat) (s₀ : Src) : List Src → List Ins
  | [] => []
  | c :: cs => addI s₀ c :: sumIns (n + 1) (.loc n) cs

/-- Where the chain's value is. -/
def sumSrc (n : Nat) (s₀ : Src) (cs : List Src) : Src := if cs = [] then s₀ else .loc (n + cs.length - 1)

theorem sumIns_length (n : Nat) (s₀ : Src) (cs : List Src) : (sumIns n s₀ cs).length = cs.length := by
  induction cs generalizing n s₀ with
  | nil => rfl
  | cons c cs ih => simp [sumIns, ih]

/-- **The chain's value.** -/
theorem sum_val {xv : Src → FE} {ins : List Ins} {V : List FE} (hF : Fix xv ins V) :
    ∀ (cs : List Src) (n : Nat) (s₀ : Src), Seg ins n (sumIns n s₀ cs) →
      n + cs.length ≤ ins.length →
      (sumSrc n s₀ cs).val xv V = s₀.val xv V + (cs.map (Src.val xv V)).sum
  | [], n, s₀, _, _ => by simp [sumSrc]
  | c :: cs, n, s₀, hseg, hlen => by
    have h0 : V.getD n 0 = s₀.val xv V + c.val xv V := by
      rw [fix_at hF (by rw [List.length_cons] at hlen; (clear * - hlen; omega)) (by simpa [sumIns] using hseg 0 (by simp [sumIns]))
        (by simp [addI, linI]), eval_addI]
    have hseg' : Seg ins (n + 1) (sumIns (n + 1) (.loc n) cs) :=
      seg_sub hseg [addI s₀ c] _ (by simp [sumIns])
    have ih := sum_val hF cs (n + 1) (.loc n) hseg' (by rw [List.length_cons] at hlen; (clear * - hlen; omega))
    have hs : sumSrc n s₀ (c :: cs) = sumSrc (n + 1) (.loc n) cs := by
      cases cs with
      | nil => simp [sumSrc]
      | cons _ _ => simp [sumSrc]; (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)
    rw [hs, ih]
    show V.getD n 0 + _ = _
    rw [h0, List.map_cons, List.sum_cons, add_assoc]

theorem foldl_add (a : FE) (l : List FE) : l.foldl (· + ·) a = a + l.sum := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => simp [ih, add_assoc]

/-- Horner from the top coefficient `h`, then `cs` downwards: `((h·x + c₀)·x + c₁)·x + …`. -/
def hornerIns (x : Src) : Nat → Src → List Src → List Ins
  | _, _, [] => []
  | n, h, c :: cs => mulI h x c :: hornerIns x (n + 1) (.loc n) cs

theorem hornerIns_length (x : Src) (n : Nat) (h : Src) (cs : List Src) :
    (hornerIns x n h cs).length = cs.length := by
  induction cs generalizing n h with
  | nil => rfl
  | cons c cs ih => simp [hornerIns, ih]

/-- The value Horner computes. -/
def hornerVal (x h : FE) (cs : List FE) : FE := cs.foldl (fun acc c => acc * x + c) h

/-- **Horner's value**, at the last instruction (`sumSrc` names it). -/
theorem horner_val {xv : Src → FE} {ins : List Ins} {V : List FE} (hF : Fix xv ins V) (x : Src) :
    ∀ (cs : List Src) (n : Nat) (h : Src), Seg ins n (hornerIns x n h cs) →
      n + cs.length ≤ ins.length →
      (sumSrc n h cs).val xv V = hornerVal (x.val xv V) (h.val xv V) (cs.map (Src.val xv V))
  | [], n, h, _, _ => by simp [sumSrc, hornerVal]
  | c :: cs, n, h, hseg, hlen => by
    have h0 : V.getD n 0 = h.val xv V * x.val xv V + c.val xv V := by
      rw [fix_at hF (by rw [List.length_cons] at hlen; (clear * - hlen; omega)) (by simpa [hornerIns] using hseg 0 (by simp [hornerIns]))
        (by simp [mulI]), eval_mulI]
    have hseg' : Seg ins (n + 1) (hornerIns x (n + 1) (.loc n) cs) :=
      seg_sub hseg [mulI h x c] _ (by simp [hornerIns])
    have ih := horner_val hF x cs (n + 1) (.loc n) hseg' (by rw [List.length_cons] at hlen; (clear * - hlen; omega))
    have hs : sumSrc n h (c :: cs) = sumSrc (n + 1) (.loc n) cs := by
      cases cs with
      | nil => simp [sumSrc]
      | cons _ _ => simp [sumSrc]; (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)
    rw [hs, ih]
    show hornerVal _ (V.getD n 0) _ = _
    rw [h0]
    rfl

/-- `polyEval` (constant first) is Horner from the top coefficient. -/
theorem polyEval_horner (x : FE) (l : List FE) (top : FE) :
    polyEval (l ++ [top]) x = hornerVal x top l.reverse := by
  unfold polyEval hornerVal
  rw [List.foldr_append, List.foldl_reverse]
  simp

/-! ## Templates as QL loops -/

/-- An operand as a QL template operand. -/
def Src.toOpd : Src → Opd
  | .loc k => .cur k
  | .prev k => .prev k
  | .ext a => .abs a

/-- An instruction as a QL template row. -/
def Ins.toLRow (i : Ins) : LRow := ⟨i.op, i.ty, i.args.map Src.toOpd⟩

/-- A template as a QL loop template. -/
def tplOf (ins : List Ins) : List LRow := ins.map Ins.toLRow

/-- Iteration `jf`'s values of the loop's first `n` rows. -/
def iterV (M : Mem) (o : LoopOut) (n jf : Nat) : List FE := (List.range n).map fun t => (o.cell t jf).val M

/-- Iteration `jf`'s `prev`/`ext` operand values. -/
def iterXv (M : Mem) (o : LoopOut) (jf : Nat) (s : Src) : FE := s.toOpd.val M o jf

theorem tplOf_getD (ins : List Ins) {t : Nat} (ht : t < ins.length) :
    (tplOf ins).getD t default = (ins.getD t default).toLRow := by
  simp [tplOf, List.getD_eq_getElem _ _ ht, ht]

theorem iterV_getD (M : Mem) (o : LoopOut) {n t jf : Nat} (ht : t < n) :
    (iterV M o n jf).getD t 0 = (o.cell t jf).val M := by
  simp [iterV, List.getD_eq_getElem?_getD, ht]

/-- An operand's value in the loop is its template value. -/
theorem opd_val {M : Mem} {o : LoopOut} {jf : Nat} (hjf : jf < 2 ^ o.dims.sum) {n : Nat} (s : Src)
    (hs : match s with | .loc k' => k' < n | _ => True) :
    s.toOpd.val M o jf = s.val (iterXv M o jf) (iterV M o n jf) := by
  cases s with
  | loc k' => rw [Src.toOpd, Opd.val_cur M o hjf, Src.val, iterV_getD M o hs]
  | prev k' => rfl
  | ext a => rfl

theorem arg_of_loop {M : Mem} {o : LoopOut} {ins : List Ins} (ho : o.tpl = tplOf ins) {jf : Nat}
    (hjf : jf < 2 ^ o.dims.sum) {t : Nat} (ht : t < ins.length)
    (hok : (ins.getD t default).locOk ins t = true) (k : Nat) :
    o.arg M jf t k = ((ins.getD t default).args.getD k default).val (iterXv M o jf)
      (iterV M o ins.length jf) := by
  simp only [LoopOut.arg, ho, tplOf_getD ins ht, Ins.toLRow]
  rw [getD_map_default Src.toOpd rfl]
  apply opd_val hjf
  simp only [Ins.locOk, Bool.and_eq_true, List.all_eq_true] at hok
  by_cases hk : k < (ins.getD t default).args.length
  · have hm := hok.2 ((ins.getD t default).args.getD k default)
      (by rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk)
    split
    · rename_i k' heq
      rw [heq] at hm
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
      (clear * - ht hm; omega)
    · trivial
  · rw [List.getD_eq_default _ _ (by (clear * - hk; omega))]; trivial

/-- **A loop of a template computes it**: iteration `jf`'s cells are a fixed point. -/
theorem fix_of_loop {c : Ctx} {M : Mem} {dims : List Nat} {ins : List Ins} {p : Ptr}
    (hok : SLok ins = true) (h : SegsHold c M p (loop dims (tplOf ins) p).2) {jf : Nat}
    (hjf : jf < 2 ^ dims.sum) :
    Fix (iterXv M (loop dims (tplOf ins) p).1 jf) ins (iterV M (loop dims (tplOf ins) p).1 ins.length jf) := by
  intro t ht hw
  have hok' : (ins.getD t default).locOk ins t = true := by
    simp only [SLok, List.all_eq_true, List.mem_range] at hok; exact hok t ht
  have hrel := loop_rel h hjf (t := t) (by simpa [tplOf] using ht)
  have harg := arg_of_loop (M := M) (o := (loop dims (tplOf ins) p).1) rfl hjf ht hok'
  rw [iterV_getD M _ ht]
  unfold LRel at hrel
  simp only [harg] at hrel
  have hop : ((loop dims (tplOf ins) p).1.tpl.getD t default).op = (ins.getD t default).op := by
    show ((tplOf ins).getD t default).op = _
    rw [tplOf_getD ins ht]; rfl
  rw [hop] at hrel
  unfold Ins.eval
  rcases locOk_op hok' with h1 | ⟨a, b, h1⟩ | h1 | h1 | ⟨f, hh, h1⟩ <;> simp only [h1] at hrel hw ⊢
  · exact hrel
  · exact hrel
  · exact hrel
  · exact absurd rfl hw
  · exact hrel

/-- **A loop's assertion** at iteration `jf` is `gate · a = 0` on the template values. -/
theorem assert_of_loop {M : Mem} {dims : List Nat} {ins : List Ins} {p : Ptr}
    (hok : SLok ins = true) (h : SegsAssert M p (loop dims (tplOf ins) p).2) {jf : Nat}
    (hjf : jf < 2 ^ dims.sum) {t : Nat} (ht : t < ins.length) (ha : (ins.getD t default).op = .assert0) :
    ((ins.getD t default).args.getD 1 default).val (iterXv M (loop dims (tplOf ins) p).1 jf)
        (iterV M (loop dims (tplOf ins) p).1 ins.length jf) *
      ((ins.getD t default).args.getD 0 default).val (iterXv M (loop dims (tplOf ins) p).1 jf)
        (iterV M (loop dims (tplOf ins) p).1 ins.length jf) = 0 := by
  have hok' : (ins.getD t default).locOk ins t = true := by
    simp only [SLok, List.all_eq_true, List.mem_range] at hok; exact hok t ht
  have hA := loop_assert h hjf (t := t) (by simpa [tplOf] using ht)
  have harg := arg_of_loop (M := M) (o := (loop dims (tplOf ins) p).1) rfl hjf ht hok'
  unfold LAssert at hA
  have hop : ((loop dims (tplOf ins) p).1.tpl.getD t default).op = .assert0 := by
    show ((tplOf ins).getD t default).op = _
    rw [tplOf_getD ins ht]; exact ha
  rw [hop] at hA
  simp only [harg] at hA
  exact hA

/-- `loopP`'s loop is QL's `loop` at the pointer after the prologue. -/
theorem loopP_fst (dims : List Nat) (tpl : List LRow) (init : Nat → Cell) (p : Ptr) :
    (loopP dims tpl init p).1 = (loop dims tpl (p.adv (prologueSegs init 0 tpl))).1 := rfl

theorem hold_loop_of_loopP {c : Ctx} {M : Mem} {dims : List Nat} {tpl : List LRow} {init : Nat → Cell}
    {p : Ptr} (h : SegsHold c M p (loopP dims tpl init p).2) :
    SegsHold c M (p.adv (prologueSegs init 0 tpl)) (loop dims tpl (p.adv (prologueSegs init 0 tpl))).2 := by
  rw [loopP_apply, segsHold_append] at h
  simpa [loop_apply] using h.2

theorem assert_loop_of_loopP {M : Mem} {dims : List Nat} {tpl : List LRow} {init : Nat → Cell}
    {p : Ptr} (h : SegsAssert M p (loopP dims tpl init p).2) :
    SegsAssert M (p.adv (prologueSegs init 0 tpl)) (loop dims tpl (p.adv (prologueSegs init 0 tpl))).2 := by
  rw [loopP_apply, segsAssert_append] at h
  simpa [loop_apply] using h.2

/-- `fix_of_loop` for a loop with a prologue. -/
theorem fix_of_loopP {c : Ctx} {M : Mem} {dims : List Nat} {ins : List Ins} {init : Nat → Cell} {p : Ptr}
    (hok : SLok ins = true) (h : SegsHold c M p (loopP dims (tplOf ins) init p).2) {jf : Nat}
    (hjf : jf < 2 ^ dims.sum) :
    Fix (iterXv M (loopP dims (tplOf ins) init p).1 jf) ins
      (iterV M (loopP dims (tplOf ins) init p).1 ins.length jf) := by
  rw [loopP_fst]
  exact fix_of_loop hok (hold_loop_of_loopP h) hjf

/-- An `ext` operand of a one-dimensional loop at iteration `jf < 2^D`. -/
theorem iterXv_ext1 (M : Mem) (o : LoopOut) {D : Nat} (ho : o.dims = [D]) {jf : Nat} (hjf : jf < 2 ^ D)
    (τ : Ty) (b s : Nat) : iterXv M o jf (.ext ⟨τ, b, [s]⟩) = M.rd τ (b + s * jf) := by
  simp only [iterXv, Src.toOpd, Opd.val_abs, ho, unflat, Nat.mod_eq_of_lt hjf, Addr.at, dot]
  rfl

end Lvm.Q1

end ScopeLvmQSumcheckCore

section ScopeLvmQRing
-- New for lvm (WP-11b-QA2, helper H1). Searched for reuse: FR `FRRingSwitch.lean` (Φ as a staged
-- Frobenius map on a generic `CommRing`, weight lemmas), leanerVM
-- `Protocol/ToArkLib/Flock/RingSwitch.lean`, our `LvmRingFidelity` (`ringWeight_fold`,
-- `phiMap_eq_sum` on the protocol's `E`). None has LoopIR gadgets; the weight fold of
-- `LvmQRingWeight` is adapted from `LvmRingFidelity.ringWeight_fold` (restated on `Lvm.FE`).




-- (GOLF2: 23 declarations that `certified` does not use moved verbatim to `LvmFinPosOff`, outside its import closure.)

/-!
# QA2 ring switching, part 1: one-row loops and the Frobenius coefficients

`F`'s ring switching (`LvmDecideKeccak`: `ringCoefficients`, `phiMap`, `ringWeight`, `ringSwitch`)
as LoopIR gadgets written with the builder (`LvmQBuild`). This module:

* `madL`, `linL`, `loadL`: a loop of one `E` row with affine operands (`a₀·a₁ + a₂`,
  `a₀ + k·a₁ + k'`, `loadE`); `madL_spec` etc.: the result at flat index `jf` is cell `p.e + jf`.
* `frobTab b f z`: the Frobenius table `f^(2^m)`, `m ≤ 2^b` (a copy of `f`, then `2^b` squarings);
  `2^b + 1` rows.
* `coeffs ch z`: the 64 coefficients `c_k` (`ringCoefficients`) from the six challenges in the
  `E` cells `ch + i`: tables for the shifts `32, …, 2` (the shift-1 table is the challenge cell),
  `c₀ = 1`, then per level `b`: `c_{2^b + m} = c_m · f_{5-b}^(2^m)` (`m < 2^b`). 131 rows (tables
  5 copies + 62 squarings, `c₀`, 63 level rows); the coefficients are the 64 cells before the
  pointer after the gadget (`coeffs_out`, `coeffs_adv`).
* `coeffs_eq`: **the cells are `F`'s `ringCoefficients ch`** (via the closed form `coefV`,
  `ringCoefficients_getD`, and its level recursion `coefV_level`).
-/

set_option autoImplicit false

namespace Lvm.Loop.QRing

open Lvm Lvm.Loop Lvm.Loop.Build

/-! ## One-row loops -/

/-- An `E` operand `base + Σ_d strides[d]·j_d`. -/
abbrev eA (base : Nat) (s : List Nat) : Addr := ⟨.E, base, s⟩

/-- A loop of one `E` row `a₀·a₁ + a₂`. -/
def madL (dims : List Nat) (a₀ a₁ a₂ : Addr) : BM LoopOut :=
  loop dims [⟨.muladd, .E, [.abs a₀, .abs a₁, .abs a₂]⟩]

/-- A loop of one `E` row `a₀ + k·a₁ + k'`. -/
def linL (dims : List Nat) (k k' : FK) (a₀ a₁ : Addr) : BM LoopOut :=
  loop dims [⟨.lin k k', .E, [.abs a₀, .abs a₁]⟩]

/-- A loop of one `loadE` row (`E` from three `K` operands). -/
def loadL (dims : List Nat) (a₀ a₁ a₂ : Addr) : BM LoopOut :=
  loop dims [⟨.loadE, .E, [.abs a₀, .abs a₁, .abs a₂]⟩]

variable {c : Ctx} {M : Mem}

theorem madL_adv (dims : List Nat) (a₀ a₁ a₂ : Addr) (p : Ptr) :
    p.adv (madL dims a₀ a₁ a₂ p).2 = ⟨p.k, p.e + 2 ^ dims.sum⟩ := by
  simp [madL, loop, Ptr.adv, segsW, Seg.w, mkLoop, Block.tw, Block.size, Block.lsize, Row.w,
    Row.writes]

theorem linL_adv (dims : List Nat) (k k' : FK) (a₀ a₁ : Addr) (p : Ptr) :
    p.adv (linL dims k k' a₀ a₁ p).2 = ⟨p.k, p.e + 2 ^ dims.sum⟩ := by
  simp [linL, loop, Ptr.adv, segsW, Seg.w, mkLoop, Block.tw, Block.size, Block.lsize, Row.w,
    Row.writes]

theorem linL_adv' (dims : List Nat) (n : Nat) (hn : 2 ^ dims.sum = n) (k k' : FK) (a₀ a₁ : Addr)
    (p : Ptr) : p.adv (linL dims k k' a₀ a₁ p).2 = ⟨p.k, p.e + n⟩ := by rw [linL_adv, hn]

@[simp] theorem madL_p (dims : List Nat) (a₀ a₁ a₂ : Addr) (p : Ptr) :
    (madL dims a₀ a₁ a₂ p).1.p = p := rfl
@[simp] theorem linL_p (dims : List Nat) (k k' : FK) (a₀ a₁ : Addr) (p : Ptr) :
    (linL dims k k' a₀ a₁ p).1.p = p := rfl
@[simp] theorem loadL_p (dims : List Nat) (a₀ a₁ a₂ : Addr) (p : Ptr) :
    (loadL dims a₀ a₁ a₂ p).1.p = p := rfl

-- adapted from LvmQWhirBase.lt_size_la
theorem lt_two_dims {l a k q : Nat} (hk : k < 2 ^ l) (hq : q < 2 ^ a) :
    k + 2 ^ l * q < 2 ^ (l + a) := by
  rw [pow_add]
  calc k + 2 ^ l * q < 2 ^ l * (q + 1) := by rw [Nat.mul_succ]; (clear * - hk; omega)
    _ ≤ 2 ^ l * 2 ^ a := Nat.mul_le_mul_left _ hq

theorem madL_spec {dims : List Nat} {a₀ a₁ a₂ : Addr} {p : Ptr}
    (h : SegsHold c M p (madL dims a₀ a₁ a₂ p).2) {jf : Nat} (hjf : jf < 2 ^ dims.sum) :
    M.e (p.e + jf) = M.rd a₀.ty (a₀.at (unflat dims jf)) * M.rd a₁.ty (a₁.at (unflat dims jf)) +
      M.rd a₂.ty (a₂.at (unflat dims jf)) := by
  have := loop_rel (t := 0) h hjf (by simp)
  rw [loop_apply] at this
  simpa [LRel, LoopOut.cell, LoopOut.arg, lrank, ltw, LRow.w, Row.w, Row.writes, Opd.val_abs,
    Cell.val, Mem.rd, Ptr.at] using this

theorem linL_spec {dims : List Nat} {k k' : FK} {a₀ a₁ : Addr} {p : Ptr}
    (h : SegsHold c M p (linL dims k k' a₀ a₁ p).2) {jf : Nat} (hjf : jf < 2 ^ dims.sum) :
    M.e (p.e + jf) = M.rd a₀.ty (a₀.at (unflat dims jf)) +
      FE.ofK k * M.rd a₁.ty (a₁.at (unflat dims jf)) + FE.ofK k' := by
  have := loop_rel (t := 0) h hjf (by simp)
  rw [loop_apply] at this
  simpa [LRel, LoopOut.cell, LoopOut.arg, lrank, ltw, LRow.w, Row.w, Row.writes, Opd.val_abs,
    Cell.val, Mem.rd, Ptr.at] using this

/-- The `E` copy row: result at `p.e`, value of `a`. -/
theorem copyE_spec {a : Nat} {p : Ptr} (h : SegsHold c M p (copy (ec a) p).2) :
    (copy (ec a) p).1 = ec p.e ∧ M.e p.e = M.e a := by
  have := lin_spec h
  refine ⟨rfl, ?_⟩
  simpa [copy, lin, rowRes, Cell.val, Mem.rd, Ptr.at, ofK_zero] using this

theorem copyE_adv (a : Nat) (p : Ptr) : p.adv (copy (ec a) p).2 = ⟨p.k, p.e + 1⟩ := by
  simp [copy, lin, rowRes, Ptr.adv, segsW, Seg.w, Row.w, Row.writes]

/-- Sequencing a gadget with known output `x` and pointer after `p'`. -/
theorem hold_bind_eq {α β : Type} {m : BM α} {f : α → BM β} {p p' : Ptr} {x : α}
    (hx : (m p).1 = x) (hp : p.adv (m p).2 = p') :
    SegsHold c M p ((m >>= f) p).2 ↔ SegsHold c M p (m p).2 ∧ SegsHold c M p' (f x p').2 := by
  rw [hold_bind, hx, hp]

theorem bind_fst_eq {α β : Type} {m : BM α} {f : α → BM β} {p p' : Ptr} {x : α}
    (hx : (m p).1 = x) (hp : p.adv (m p).2 = p') : ((m >>= f) p).1 = (f x p').1 := by
  rw [bind_apply, hx, hp]

theorem bind_adv_eq {α β : Type} {m : BM α} {f : α → BM β} {p p' : Ptr} {x : α}
    (hx : (m p).1 = x) (hp : p.adv (m p).2 = p') :
    p.adv ((m >>= f) p).2 = p'.adv (f x p').2 := by
  rw [bind_apply, Ptr.adv_append, hp, hx]

theorem getPtr_out (p : Ptr) : (getPtr p).1 = p := rfl
theorem getPtr_adv (p : Ptr) : p.adv (getPtr p).2 = p := Ptr.adv_nil p

theorem copy_out (a : Cell) (p : Ptr) : (copy a p).1 = ⟨a.ty, p.at a.ty⟩ := rfl

theorem constE_adv (k' : FK) (x : Cell) (p : Ptr) : p.adv (const .E k' x p).2 = ⟨p.k, p.e + 1⟩ := by
  simp [const, lin, rowRes, Ptr.adv, segsW, Seg.w, Row.w, Row.writes]

/-! ## Frobenius tables -/

/-- `f^(2^m)` for `m ≤ 2^b` at the returned cell `+ m`: a copy of `f`, then `2^b` squarings. -/
def frobTab (b f z : Nat) : BM Nat := do
  let q ← copy (ec f)
  let _ ← madL [b] (eA q.n [1]) (eA q.n [1]) (eA z [])
  pure q.n

/-! ## The coefficients -/

/-- One level of the coefficient table: `c_{2^b + m} = c_m · F[m] + z`. -/
def cLevels (cb z : Nat) : Nat → List Nat → BM Unit
  | _, [] => pure ()
  | b, fb :: fbs => do
    let _ ← madL [b] (eA cb [1]) (eA fb [1]) (eA z [])
    cLevels cb z (b + 1) fbs

/-- The Frobenius tables a run of levels reads: level `b`'s table holds `f_{5-b}^(2^m)`. -/
def TabsOk (M : Mem) (fc : Nat → FE) : Nat → List Nat → Prop
  | _, [] => True
  | b, fb :: fbs => (∀ m < 2 ^ b, M.e (fb + m) = fc (5 - b) ^ 2 ^ m) ∧ TabsOk M fc (b + 1) fbs

/-- **The coefficients** from the challenges in `E` cells `ch + i` (`z` an `E` zero cell): the
returned cell `+ k`, `k < 64`, holds `c_k`; they are the 64 cells before the pointer after it. -/
def coeffs (ch z : Nat) : BM Nat := do
  let t5 ← frobTab 5 ch z
  let t4 ← frobTab 4 (ch + 1) z
  let t3 ← frobTab 3 (ch + 2) z
  let t2 ← frobTab 2 (ch + 3) z
  let t1 ← frobTab 1 (ch + 4) z
  let c0 ← const .E 1 (ec z)
  cLevels c0.n z 0 [ch + 5, t1, t2, t3, t4, t5]
  pure c0.n

end Lvm.Loop.QRing

namespace Lvm.Loop.QRing

open Lvm Lvm.Loop Lvm.Loop.Build

variable {c : Ctx} {M : Mem}

end Lvm.Loop.QRing

end ScopeLvmQRing

section ScopeLvmQWhirBase




/-!
# QA2 gadgets: shared base (row equations of placed blocks, running sums, `F`'s loops as sums)

WP-11b-QA2 writes `Q_arith` for the WHIR, ring-switching, bus and table finals as LoopIR blocks
(`LvmLoopIR`) and proves each block's cells equal to `F`'s function (`LvmDecide*`) on the same data.
This module holds what every gadget uses:

* `prefix_cells`: a one-row (or `w`-row) accumulator block whose result at index `x` adds `f x` to its
  result at `x − 1` holds prefix sums; `prefix_diff`: in characteristic 2 the sum over a window is the
  sum of two prefix cells (no zero prologue is needed: the offset cancels).
* `forSum`, `foldRow0_eq`, `foldRowE_eq`: `F`'s `for` loops as `Finset` sums.
* Stream convention: `K` input cell `p` is lane `p` of `Σ` (`lane sig p = kAt sig (8p)`, WP-10 §4);
  `F`'s `feAt sig (8p)` is the `loadE` of lanes `p, p+1, p+2` (`loadE_eq`).

Reuse (RULES "Reuse first"): the list/sum identities follow leanerVM
`LeanerVM/Protocol/ToCompPoly/FinLoop.lean` (`foldl_add_eq_add_sum`), restated on `Lvm.FE`. Gadgets are
written with QL's builder (`LvmQBuild*`).
-/

set_option autoImplicit false

namespace Lvm.Loop

open Program

/-! ## `F`'s loops as sums -/

-- adapted from leanerVM LeanerVM/Protocol/ToCompPoly/FinLoop.lean (foldl_add_eq_add_sum), on Lvm.FE
theorem foldl_add_sum (g : Nat → FE) : ∀ (l : List Nat) (a : FE),
    l.foldl (fun acc k => acc + g k) a = a + (l.map g).sum
  | [], a => by simp
  | k :: l, a => by rw [List.foldl_cons, foldl_add_sum g l]; simp [add_assoc]

theorem sum_map_range (g : Nat → FE) : ∀ w, ((List.range w).map g).sum = ∑ k ∈ Finset.range w, g k
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_map_range g n, Finset.sum_range_succ]
    simp

/-- An accumulating `for` loop over `[0:w]` is the sum. -/
theorem forSum (w : Nat) (g : Nat → FE) :
    (Id.run do
      let mut acc : FE := 0
      for k in [0:w] do
        acc := acc + g k
      return acc) = ∑ k ∈ Finset.range w, g k := by
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl]
  simp [foldl_add_sum, List.range'_eq_map_range, ← sum_map_range]
  rfl

/-- `F`'s level-0 row fold as a sum (`LvmDecideWhir.foldRow0`). -/
theorem foldRow0_eq (sig : ByteArray) (eq : Array FE) (o w : Nat) :
    foldRow0 sig eq o w =
      ∑ k ∈ Finset.range w, FE.ofK (kAt sig (o + 8 * (w - 1 - k))) * eq.getD k 0 := by
  rw [foldRow0, ← forSum]; simp [FE.smulBase_eq_mul]

/-- `F`'s later-level row fold as a sum (`LvmDecideWhir.foldRowE`). -/
theorem foldRowE_eq (sig : ByteArray) (eq : Array FE) (o w : Nat) :
    foldRowE sig eq o w = ∑ k ∈ Finset.range w, feAt sig (o + 24 * k) * eq.getD k 0 := by
  rw [foldRowE, ← forSum]

/-! ## The stream as input cells -/

/-- Lane `p` of the stream `Σ` (WP-10 §4: input `K` cell `p` is lane `p`). -/
def lane (sig : ByteArray) (p : Nat) : FK := kAt sig (8 * p)

theorem loadE_eq (a b c : FK) :
    FE.ofK a + FE.y * FE.ofK b + FE.y * FE.y * FE.ofK c = ⟨a, b, c⟩ := by
  apply FE.ext_limb
  intro l hl
  interval_cases l <;> simp [limb, mul_c₀, mul_c₁, mul_c₂, FE.y, FE.ofK]

/-- `F`'s scalar at byte `8p` is the `loadE` of lanes `p, p + 1, p + 2`. -/
theorem feAt_lanes (sig : ByteArray) (p : Nat) :
    feAt sig (8 * p) = FE.ofK (lane sig p) + FE.y * FE.ofK (lane sig (p + 1)) +
      FE.y * FE.y * FE.ofK (lane sig (p + 2)) := by
  rw [loadE_eq]; simp only [feAt, lane]; congr 2


theorem Mem.rd_E (M : Mem) (n : Nat) : M.rd .E n = M.e n := rfl
theorem Mem.rd_K (M : Mem) (n : Nat) : M.rd .K n = FE.ofK (M.k n) := rfl

/-! ## Running sums -/

/-- **Prefix sums.** If the cells `c + w·x` (`x < n`) satisfy `cell(x) = f x + cell(x − 1)`, with
`cell(−1) = c − w`, then `cell(c − w + w·m) = cell(c − w) + Σ_{i<m} f i` for `m ≤ n`. -/
theorem prefix_cells (E : Nat → FE) (c w n : Nat) (hw : w ≤ c) (f : Nat → FE)
    (hstep : ∀ x < n, E (c + w * x) = f x + E (c - w + w * x)) :
    ∀ m ≤ n, E (c - w + w * m) = E (c - w) + ∑ i ∈ Finset.range m, f i := by
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, show c - w + w * (m + 1) = c + w * m by rw [Nat.mul_succ]; (clear * - hw; omega),
      hstep m (by (clear * - hm; omega)), ih (by (clear * - hm; omega))]
    ring

/-- **Window sums** in characteristic 2: the sum of two prefix cells is the sum over the window. -/
theorem prefix_diff (a : FE) (f : Nat → FE) (m k : Nat) :
    (a + ∑ i ∈ Finset.range (m + k), f i) + (a + ∑ i ∈ Finset.range m, f i) =
      ∑ i ∈ Finset.range k, f (m + i) := by
  rw [Finset.sum_range_add]
  have h2 : ∀ x : FE, x + x = 0 := fun x => CharTwo.add_self_eq_zero x
  linear_combination h2 a + h2 (∑ i ∈ Finset.range m, f i)

/-- Two-dimensional loop index of `[l, a]`. -/
theorem unflat_la {l a k q : Nat} (hk : k < 2 ^ l) (hq : q < 2 ^ a) :
    unflat [l, a] (k + 2 ^ l * q) = [k, q] := unflat_two hk hq

theorem lt_size_la {l a k q : Nat} (hk : k < 2 ^ l) (hq : q < 2 ^ a) :
    k + 2 ^ l * q < 2 ^ (l + a) := by
  rw [pow_add]
  calc k + 2 ^ l * q < 2 ^ l * (q + 1) := by rw [Nat.mul_succ]; (clear * - hk; omega)
    _ ≤ 2 ^ l * 2 ^ a := Nat.mul_le_mul_left _ hq

namespace Build

theorem loop_adv (dims : List Nat) (tpl : List LRow) (p : Ptr) :
    p.adv (loop dims tpl p).2 = ⟨p.k + ltw .K tpl * 2 ^ dims.sum, p.e + ltw .E tpl * 2 ^ dims.sum⟩ := by
  have := mkLoop_tw p dims tpl
  simp only [loop_apply, Ptr.adv, segsW, List.map, Seg.w, this, Block.size, Block.lsize, List.sum_cons,
    List.sum_nil, add_zero]
  simp [mkLoop]

end Build

end Lvm.Loop

end ScopeLvmQWhirBase

section ScopeLvmQRingWeight
-- New for lvm (WP-11b-QA2, helper H1). `ringWeight_sum` adapted from our
-- `LvmRingFidelity.ringWeight_fold`/`foldl_zip_eqEval` (restated on `Lvm.FE`, with the product
-- written out instead of `eqEval`).


-- (GOLF2: 4 declarations that `certified` does not use moved verbatim to `LvmFinPosOff`, outside its import closure.)

/-!
# QA2 ring switching, part 3: the weight `Σ_k c_k Π_n (1 + r_n^(2^k) + r'_n)`

`F`'s weight (`LvmDecideKeccak.ringWeight point rPrime (ringCoefficients ch)`) at the sumcheck
point `r'`, the point `r` and the coefficients of `coeffs`. The point length `N` is cut into
chunks of `2^b` coordinates (`bs`, e.g. `26 = 16 + 8 + 2`, `21 = 16 + 4 + 1`). Gadget
`ringWeightG bs ch r0 rp0 z` (`r_n`, `r'_n` in the `E` cells `r0 + n`, `rp0 + n`):

* per chunk (`fChunk`), `f(n, k) = 1 + r_n^(2^k) + r'_n` for `k ≤ 64`: `D_n = r'_n² + r'_n`,
  `f(n, 0) = r_n + r'_n + 1`, then `f(n, k + 1) = f(n, k)² + D_n` (dims `[b, 6]`, `n` fastest; the
  `k = 0` row reads `f(n, 0)`, laid out just before): `66·2^b` rows;
* the coefficients (`coeffs`, 131 rows), which end just before the products;
* per chunk (`pChunk`), the running products `P(k, n) = P(k, n − 1)·f(n, k)` (dims `[6, b]`, `k`
  fastest; `n = −1` is the coefficient `c_k`, the chunk before ends with the products so far):
  `64·2^b` rows;
* `Σ_k P(k, N − 1)` by a running sum from a copy of the zero cell: 65 rows.

`ringWeight_eq`: **the weight cell is `F`'s `ringWeight r r' (ringCoefficients ch)`**.
-/

set_option autoImplicit false

namespace Lvm.Loop.QRing

open Lvm Lvm.Loop Lvm.Loop.Build

variable {c : Ctx} {M : Mem}

/-! ## `F`'s side -/

/-- The factor `1 + r^(2^k) + r'`. -/
def wf (r r' : FE) (k : Nat) : FE := 1 + r ^ 2 ^ k + r'

-- adapted from LvmRingFidelity.foldl_zip_eqEval, on Lvm.FE, product written out
theorem foldl_zip_prod : ∀ (l₁ l₂ : List FE) (a : FE), l₁.length = l₂.length →
    (List.zip l₁ l₂).foldl (fun (product : FE) (p : FE × FE) => product * (1 + p.1 + p.2)) a =
      a * ∏ n ∈ Finset.range l₁.length, (1 + l₁.getD n 0 + l₂.getD n 0)
  | [], [], a, _ => by simp
  | x :: l₁, y :: l₂, a, h => by
    rw [List.zip_cons_cons, List.foldl_cons, foldl_zip_prod l₁ l₂ _ (by simpa using h),
      List.length_cons, Finset.prod_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    ring
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h

-- adapted from LvmRingFidelity.ringWeight_fold, on Lvm.FE
theorem ringWeight_fold (r y : List FE) (hl : r.length = y.length) :
    ∀ (cs : List FE) (a : FE) (k : Nat),
      (cs.foldl (fun (acc : FE × List FE) cc =>
        ((acc.1 + (List.zip acc.2 y).foldl (fun (product : FE) (p : FE × FE) =>
          product * (1 + p.1 + p.2)) cc), acc.2.map FE.sq)) (a, r.map (· ^ 2 ^ k))).1 =
        a + ∑ i ∈ Finset.range cs.length,
          cs.getD i 0 * ∏ n ∈ Finset.range r.length, wf (r.getD n 0) (y.getD n 0) (k + i)
  | [], a, k => by simp
  | cc :: cs, a, k => by
    rw [List.foldl_cons]
    have hm : (r.map (· ^ 2 ^ k)).map FE.sq = r.map (· ^ 2 ^ (k + 1)) := by
      rw [List.map_map]
      refine List.map_congr_left fun x _ => ?_
      simp only [Function.comp, FE.sq_eq_mul, pow_succ, pow_mul]
      ring
    simp only
    rw [hm, ringWeight_fold r y hl cs _ (k + 1), foldl_zip_prod _ _ _ (by simpa using hl),
      List.length_cons, Finset.sum_range_succ', List.length_map]
    simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero]
    have e : ∀ n ∈ Finset.range r.length, 1 + (r.map (· ^ 2 ^ k)).getD n 0 + y.getD n 0 =
        wf (r.getD n 0) (y.getD n 0) k := by
      intro n hn
      have hn' := Finset.mem_range.1 hn
      rw [List.getD_eq_getElem _ _ (by simpa using hn'), List.getElem_map,
        List.getD_eq_getElem _ _ hn']
      rfl
    rw [Finset.prod_congr rfl e]
    have e2 : ∀ i ∈ Finset.range cs.length,
        cs.getD i 0 * ∏ n ∈ Finset.range r.length, wf (r.getD n 0) (y.getD n 0) (k + 1 + i) =
        cs.getD i 0 * ∏ n ∈ Finset.range r.length, wf (r.getD n 0) (y.getD n 0) (k + (i + 1)) :=
      fun i _ => by rw [show k + 1 + i = k + (i + 1) by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)]
    rw [Finset.sum_congr rfl e2]
    ring

/-- **`F`'s weight as a sum of products.** -/
theorem ringWeight_sum (r y cs : List FE) (hl : r.length = y.length) :
    ringWeight r y cs = ∑ i ∈ Finset.range cs.length,
      cs.getD i 0 * ∏ n ∈ Finset.range r.length, wf (r.getD n 0) (y.getD n 0) i := by
  have e1 : (fun (product : FE) (p : FE × FE) => match p with
      | (value, challenge) => product * (1 + value + challenge)) =
      fun (product : FE) (p : FE × FE) => product * (1 + p.1 + p.2) := by
    funext a p; rcases p with ⟨u, v⟩; rfl
  have := ringWeight_fold r y hl cs 0 0
  simp only [pow_zero, pow_one, List.map_id', zero_add] at this
  rw [ringWeight, e1, this]

/-! ## The factors `f(n, k)` of one chunk -/

/-- Chunk `n ∈ [n₀, n₀ + 2^b)`: `D_n`, `f(n, 0)`, then the chain `f(n, k)`, `k ≤ 64`, at the
returned base `F`: `f(n₀ + n', k)` is cell `F + n' + 2^b·k`. -/
def fChunk (b r0 rp0 n0 : Nat) : BM Nat := do
  let d ← madL [b] (eA (rp0 + n0) [1]) (eA (rp0 + n0) [1]) (eA (rp0 + n0) [1])
  let fi ← linL [b] 1 1 (eA (r0 + n0) [1]) (eA (rp0 + n0) [1])
  let _ ← madL [b, 6] (eA fi.p.e [1, 2 ^ b]) (eA fi.p.e [1, 2 ^ b]) (eA d.p.e [1, 0])
  pure fi.p.e

theorem fChunk_out (b r0 rp0 n0 : Nat) (p : Ptr) : (fChunk b r0 rp0 n0 p).1 = p.e + 2 ^ b := by
  simp only [fChunk]
  rw [bind_fst_eq rfl (madL_adv _ _ _ _ _), bind_fst_eq rfl (linL_adv _ _ _ _ _ _),
    bind_fst_eq rfl (madL_adv _ _ _ _ _)]
  simp [pure_apply]

theorem fChunk_adv (b r0 rp0 n0 : Nat) (p : Ptr) :
    p.adv (fChunk b r0 rp0 n0 p).2 = ⟨p.k, p.e + 66 * 2 ^ b⟩ := by
  simp only [fChunk]
  rw [bind_adv_eq rfl (madL_adv _ _ _ _ _), bind_adv_eq rfl (linL_adv _ _ _ _ _ _),
    bind_adv_eq rfl (madL_adv _ _ _ _ _), pure_apply, Ptr.adv_nil]
  simp only [List.sum_cons, List.sum_nil, Nat.add_zero, Ptr.mk.injEq, true_and, pow_add]
  ring

/-- The factors of a chunk. -/
theorem fChunk_spec {b r0 rp0 n0 : Nat} {R R' : Nat → FE} {p : Ptr}
    (hr : ∀ n < 2 ^ b, M.e (r0 + n0 + n) = R (n0 + n))
    (hr' : ∀ n < 2 ^ b, M.e (rp0 + n0 + n) = R' (n0 + n))
    (h : SegsHold c M p (fChunk b r0 rp0 n0 p).2) :
    ∀ n < 2 ^ b, ∀ k ≤ 64, M.e (p.e + 2 ^ b + n + 2 ^ b * k) = wf (R (n0 + n)) (R' (n0 + n)) k := by
  simp only [fChunk] at h
  rw [hold_bind_eq rfl (madL_adv _ _ _ _ _)] at h
  obtain ⟨hd, h⟩ := h
  rw [hold_bind_eq rfl (linL_adv _ _ _ _ _ _)] at h
  obtain ⟨hi, h⟩ := h
  rw [hold_bind_eq rfl (madL_adv _ _ _ _ _)] at h
  obtain ⟨hc, -⟩ := h
  simp only [madL_p, linL_p, List.sum_cons, List.sum_nil, Nat.add_zero] at hc hi
  have hD : ∀ n < 2 ^ b, M.e (p.e + n) = R' (n0 + n) * R' (n0 + n) + R' (n0 + n) := by
    intro n hn
    have e := madL_spec hd (jf := n) (by simpa using hn)
    simp only [Mem.rd, Addr.at, unflat_one hn, dot, Nat.one_mul, Nat.add_zero] at e
    rw [e, hr' n hn]
  have hI : ∀ n < 2 ^ b, M.e (p.e + 2 ^ b + n) = wf (R (n0 + n)) (R' (n0 + n)) 0 := by
    intro n hn
    have e := linL_spec hi (jf := n) (by simpa using hn)
    simp only [Mem.rd, Addr.at, unflat_one hn, dot, Nat.one_mul, Nat.add_zero, ofK_one,
      one_mul, List.sum_cons, List.sum_nil] at e
    rw [e, hr n hn, hr' n hn, wf, pow_zero, pow_one]
    ring
  intro n hn k hk
  induction k with
  | zero => simpa using hI n hn
  | succ k ih =>
    have hk6 : k < 2 ^ 6 := by norm_num; (clear * - hk; omega)
    have e := madL_spec hc (jf := n + 2 ^ b * k) (by simpa [Nat.add_comm b 6] using lt_two_dims hn hk6)
    rw [unflat_two hn hk6] at e
    simp only [Mem.rd, Addr.at, dot, Nat.one_mul, Nat.add_zero, Nat.zero_mul] at e
    rw [show p.e + 2 ^ b + n + 2 ^ b * (k + 1) = p.e + 2 ^ b + 2 ^ b + (n + 2 ^ b * k) by ring, e,
      show p.e + 2 ^ b + (n + 2 ^ b * k) = p.e + 2 ^ b + n + 2 ^ b * k by ring, ih (by (clear * - hk; omega)),
      hD n hn]
    simp only [wf, pow_succ, pow_mul]
    have h2 : ∀ x : FE, x + x = 0 := fun x => CharTwo.add_self_eq_zero x
    linear_combination h2 (R (n0 + n) ^ 2 ^ k) + h2 (R' (n0 + n)) +
      h2 (R (n0 + n) ^ 2 ^ k * R' (n0 + n)) + h2 (R' (n0 + n) * R' (n0 + n))

/-! ## All chunks -/

/-- The number of coordinates of the chunks `2^b`, `b ∈ bs`. -/
def sz (bs : List Nat) : Nat := (bs.map (2 ^ ·)).sum

theorem sz_cons (b : Nat) (bs : List Nat) : sz (b :: bs) = 2 ^ b + sz bs := by simp [sz]

/-- The factor tables of the chunks, the first from coordinate `n₀`; returns their bases. -/
def fChunks (r0 rp0 : Nat) : Nat → List Nat → BM (List Nat)
  | _, [] => pure []
  | n0, b :: bs => do
    let F ← fChunk b r0 rp0 n0
    let Fs ← fChunks r0 rp0 (n0 + 2 ^ b) bs
    pure (F :: Fs)

theorem fChunks_adv (r0 rp0 : Nat) : ∀ (bs : List Nat) (n0 : Nat) (p : Ptr),
    p.adv (fChunks r0 rp0 n0 bs p).2 = ⟨p.k, p.e + 66 * sz bs⟩
  | [], n0, p => by simp [fChunks, pure_apply, sz]
  | b :: bs, n0, p => by
    simp only [fChunks]
    rw [bind_adv_eq rfl (fChunk_adv _ _ _ _ _), bind_adv_eq rfl (fChunks_adv r0 rp0 bs _ _),
      pure_apply, Ptr.adv_nil, sz_cons]
    simp only [Ptr.mk.injEq, true_and]
    ring

/-- The factor tables: chunk `b` (coordinates from `n₀`) has `fv (n₀ + n) k` at the cell
`F + n + 2^b·k`, `F` its base (the head of `Fs`). -/
def FOk (M : Mem) (fv : Nat → Nat → FE) : Nat → List Nat → List Nat → Prop
  | _, [], _ => True
  | n0, b :: bs, Fs => (∀ n < 2 ^ b, ∀ k < 64, M.e (Fs.headD 0 + n + 2 ^ b * k) = fv (n0 + n) k) ∧
      FOk M fv (n0 + 2 ^ b) bs Fs.tail

theorem fChunks_spec {r0 rp0 : Nat} {R R' : Nat → FE} : ∀ (bs : List Nat) (n0 : Nat) (p : Ptr),
    (∀ n < sz bs, M.e (r0 + n0 + n) = R (n0 + n)) →
    (∀ n < sz bs, M.e (rp0 + n0 + n) = R' (n0 + n)) →
    SegsHold c M p (fChunks r0 rp0 n0 bs p).2 →
    FOk M (fun n k => wf (R n) (R' n) k) n0 bs (fChunks r0 rp0 n0 bs p).1
  | [], _, _, _, _, _ => trivial
  | b :: bs, n0, p, hr, hr', h => by
    simp only [fChunks] at h ⊢
    rw [hold_bind_eq rfl (fChunk_adv _ _ _ _ _)] at h
    obtain ⟨h1, h⟩ := h
    rw [hold_bind_eq rfl (fChunks_adv _ _ _ _ _)] at h
    obtain ⟨h2, -⟩ := h
    rw [bind_fst_eq rfl (fChunk_adv _ _ _ _ _), bind_fst_eq rfl (fChunks_adv _ _ _ _ _), pure_apply]
    simp only [FOk, List.headD_cons, List.tail_cons]
    rw [sz_cons] at hr hr'
    refine ⟨?_, ?_⟩
    · intro n hn k hk
      rw [fChunk_out]
      exact fChunk_spec (fun n hn' => hr n (by (clear * - hn'; omega))) (fun n hn' => hr' n (by (clear * - hn'; omega))) h1 n hn k
        hk.le
    · refine fChunks_spec bs (n0 + 2 ^ b) _ (fun n hn => ?_) (fun n hn => ?_) h2
      · rw [show r0 + (n0 + 2 ^ b) + n = r0 + n0 + (2 ^ b + n) by ring, hr _ (by (clear * - hn; omega))]
        congr 1; ring
      · rw [show rp0 + (n0 + 2 ^ b) + n = rp0 + n0 + (2 ^ b + n) by ring, hr' _ (by (clear * - hn; omega))]
        congr 1; ring

/-! ## The products -/

/-- Chunk `b` of the running products: the 64 products so far are the 64 cells before the
pointer; `P(k, n) = P(k, n − 1)·f(n, k)` with `f(n, k)` at `F + n + 2^b·k` (dims `[6, b]`). -/
def pChunk (b F z : Nat) : BM Unit := do
  let p ← getPtr
  let _ ← madL [6, b] (eA (p.e - 64) [1, 64]) (eA F [2 ^ b, 1]) (eA z [])
  pure ()

theorem pChunk_adv (b F z : Nat) (p : Ptr) : p.adv (pChunk b F z p).2 = ⟨p.k, p.e + 64 * 2 ^ b⟩ := by
  simp only [pChunk]
  rw [bind_adv_eq (getPtr_out _) (getPtr_adv _), bind_adv_eq rfl (madL_adv _ _ _ _ _), pure_apply,
    Ptr.adv_nil]
  simp [pow_add]

theorem pChunk_spec {b F z : Nat} {p : Ptr} {A : Nat → FE} {g : Nat → Nat → FE} (hz : M.e z = 0)
    (h64 : 64 ≤ p.e) (hA : ∀ k < 64, M.e (p.e - 64 + k) = A k)
    (hg : ∀ n < 2 ^ b, ∀ k < 64, M.e (F + n + 2 ^ b * k) = g n k)
    (h : SegsHold c M p (pChunk b F z p).2) :
    ∀ k < 64, M.e (p.e + 64 * 2 ^ b - 64 + k) = A k * ∏ n ∈ Finset.range (2 ^ b), g n k := by
  simp only [pChunk] at h
  rw [hold_bind_eq (getPtr_out _) (getPtr_adv _)] at h
  obtain ⟨-, h⟩ := h
  rw [hold_bind_eq rfl (madL_adv _ _ _ _ _)] at h
  obtain ⟨hs, -⟩ := h
  have hrun : ∀ k < 2 ^ 6, ∀ n < 2 ^ b,
      M.e (p.e + (k + 2 ^ 6 * n)) = A k * ∏ m ∈ Finset.range (n + 1), g m k := by
    intro k hk n
    induction n with
    | zero =>
      intro hn
      have e := madL_spec hs (jf := k + 2 ^ 6 * 0) (by simpa using lt_two_dims hk hn)
      rw [unflat_two hk hn] at e
      simp only [Mem.rd, Addr.at, dot, hz, add_zero, Nat.one_mul, Nat.mul_zero] at e
      rw [show p.e + (k + 2 ^ 6 * 0) = p.e + k by simp, e, hA k (by simpa using hk),
        show F + 2 ^ b * k = F + 0 + 2 ^ b * k by simp, hg 0 hn k (by simpa using hk)]
      simp
    | succ n ih =>
      intro hn
      have e := madL_spec hs (jf := k + 2 ^ 6 * (n + 1)) (by simpa using lt_two_dims hk hn)
      rw [unflat_two hk hn] at e
      simp only [Mem.rd, Addr.at, dot, hz, add_zero, Nat.one_mul] at e
      rw [e, show p.e - 64 + (k + 64 * (n + 1)) = p.e + (k + 2 ^ 6 * n) by (clear * - h64; omega), ih (by (clear * - hn; omega)),
        show F + (2 ^ b * k + (n + 1)) = F + (n + 1) + 2 ^ b * k by ring,
        hg (n + 1) hn k (by simpa using hk), Finset.prod_range_succ _ (n + 1)]
      ring
  intro k hk
  have hb1 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  have e := hrun k (by simpa using hk) (2 ^ b - 1) (by (clear * - hb1; omega))
  rw [Nat.sub_add_cancel hb1] at e
  rw [← e]
  congr 1
  have : 2 ^ 6 * (2 ^ b - 1) = 64 * 2 ^ b - 64 := by
    rw [Nat.mul_sub, Nat.mul_one]; rfl
  (clear * - h64 hb1 this; omega)

/-- The product chunks, chunk `j` reading the `j`-th factor table. -/
def pChunks (z : Nat) : List Nat → List Nat → BM Unit
  | [], _ => pure ()
  | b :: bs, Fs => do
    pChunk b (Fs.headD 0) z
    pChunks z bs Fs.tail

theorem pChunks_adv (z : Nat) : ∀ (bs Fs : List Nat) (p : Ptr),
    p.adv (pChunks z bs Fs p).2 = ⟨p.k, p.e + 64 * sz bs⟩
  | [], Fs, p => by simp [pChunks, pure_apply, sz]
  | b :: bs, Fs, p => by
    simp only [pChunks]
    rw [bind_adv_eq rfl (pChunk_adv _ _ _ _), pChunks_adv z bs _ _, sz_cons]
    simp only [Ptr.mk.injEq, true_and]
    ring

theorem pChunks_spec {z : Nat} {fv : Nat → Nat → FE} (hz : M.e z = 0) :
    ∀ (bs Fs : List Nat) (n0 : Nat) (p : Ptr) (A : Nat → FE), 64 ≤ p.e →
    (∀ k < 64, M.e (p.e - 64 + k) = A k) → FOk M fv n0 bs Fs →
    SegsHold c M p (pChunks z bs Fs p).2 →
    ∀ k < 64, M.e (p.e + 64 * sz bs - 64 + k) = A k * ∏ n ∈ Finset.range (sz bs), fv (n0 + n) k
  | [], _, _, p, A, _, hA, _, _ => by simpa [sz] using hA
  | b :: bs, Fs, n0, p, A, h64, hA, hF, h => by
    simp only [pChunks] at h
    rw [hold_bind_eq rfl (pChunk_adv _ _ _ _)] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨hF1, hF2⟩ := hF
    have hs := pChunk_spec (g := fun n k => fv (n0 + n) k) hz h64 hA hF1 h1
    have ih := pChunks_spec hz bs Fs.tail (n0 + 2 ^ b) _
      (fun k => A k * ∏ n ∈ Finset.range (2 ^ b), fv (n0 + n) k)
      (by show 64 ≤ p.e + 64 * 2 ^ b; have := Nat.one_le_two_pow (n := b); (clear * - h64 this; omega))
      (fun k hk => by rw [← hs k hk])
      hF2 h2
    intro k hk
    have e := ih k hk
    rw [show ({ k := p.k, e := p.e + 64 * 2 ^ b } : Ptr).e + 64 * sz bs - 64 + k =
      p.e + 64 * sz (b :: bs) - 64 + k by simp only [sz_cons]; ring_nf] at e
    rw [e, sz_cons, Finset.prod_range_add, mul_assoc]
    congr 2
    refine Finset.prod_congr rfl fun n _ => ?_
    rw [Nat.add_assoc]

/-! ## The weight -/

end Lvm.Loop.QRing

end ScopeLvmQRingWeight

section ScopeLvmQRingG
-- New for lvm2 (T-Q): v1's ring-switch gadget (`ringG`, HAR-RC's, from `LvmQAsmArith2Ring`) and
-- its cell spec, moved below the assembly modules so that the S2 wire gadget (`LvmQWire`) can use
-- it without the v1 phase cut. Unchanged text; `vs` moved here from `LvmQAsmHarBase`.




-- (GOLF2: 24 declarations that `certified` does not use moved verbatim to `LvmQAsmArith2Off`, outside its import closure.)

-- ===== merged from `LvmQRingTarget` (GOLF module merge: `LvmQRingTarget.lean` is now a stub importing `LvmQRingG`) =====
section
-- New for lvm (WP-11b-QA2, helper H1); `polyEval_sum` adapted from our `LvmPolyLE.polyEval_eq_sum`
-- (leanVM formal `EndToEnd/Complete/Sumcheck.lean` rev 40f877dc), restated on `Lvm.FE`.

/-!
# QA2 ring switching, part 2: the target `Σ_i g^i Φ(s_i)`

`F`'s target (`LvmDecideKeccak.ringSwitch`): `polyEval (s.map (phiMap · ch)) gen` over the 64
slices `s_i` (stream scalars) and the six challenges. Gadget `ringTargetG lb ch z`:

* `loadL [6]`: the slices from the `K` lanes `lb + 3i + (0, 1, 2)` (64 `loadE` rows);
* `phiStages`: `Φ` stage by stage over all 64 slices at once (`phiStage b f`, shift `2^b`, challenge
  cell `f`): squarings dims `[6, b]` (slice fastest; the step-`j` row reads step `j − 1`, 64 cells
  back, and step 0 the 64 stage inputs just before the block), then `v' = v + f·v^(2^(2^b))`
  (dims `[6]`); `64·2^b + 64` rows per stage, 4416 in all;
* Horner in natural order: `acc_x = Φ_x + g⁻¹·acc_{x−1}` (`lin`, `acc_{−1}` a copy of the zero
  cell), and `target = g^63·acc_63` (one `lin`). 66 rows.

`ringTarget_eq`: **the target cell is `F`'s `polyEval (s.map (phiMap · ch)) gen`**.
-/

set_option autoImplicit false

namespace Lvm.Loop.QRing

open Lvm Lvm.Loop Lvm.Loop.Build

variable {c : Ctx} {M : Mem}

/-! ## `F`'s side -/

-- adapted from LvmPolyLE.polyEval_eq_sum (leanVM formal Complete/Sumcheck.lean), on Lvm.FE
/-! ## One stage of `Φ` -/

/-- Stage with shift `2^b` and challenge cell `f`: the stage inputs `V_x` are the 64 cells before
the pointer; squarings `(x, j) ↦ V_x^(2^(j+1))` (dims `[6, b]`), then `V_x + f·V_x^(2^(2^b))`. -/
def phiStage (b f z : Nat) : BM Unit := do
  let p ← getPtr
  let _ ← madL [6, b] (eA (p.e - 64) [1, 64]) (eA (p.e - 64) [1, 64]) (eA z [])
  let _ ← madL [6] (eA f []) (eA (p.e + 64 * (2 ^ b - 1)) [1]) (eA (p.e - 64) [1])
  pure ()

/-! ## All stages -/

/-- The stages `(b, f)` in order. -/
def phiStages (z : Nat) : List (Nat × Nat) → BM Unit
  | [] => pure ()
  | (b, f) :: rest => do
    phiStage b f z
    phiStages z rest

/-- The stages of `F`'s `Φ`: shift `32` with challenge cell `ch`, …, shift `1` with `ch + 5`. -/
def phiList (ch : Nat) : List (Nat × Nat) :=
  [(5, ch), (4, ch + 1), (3, ch + 2), (2, ch + 3), (1, ch + 4), (0, ch + 5)]

/-! ## The target -/

/-- **The ring-switching target** from the slices in the `K` lanes `lb + 3i + (0, 1, 2)`
(`i < 64`), the challenges in the `E` cells `ch + i` and a zero `E` cell `z`; its cell is returned. -/
def ringTargetG (lb ch z : Nat) : BM Nat := do
  let _ ← loadL [6] ⟨.K, lb, [3]⟩ ⟨.K, lb + 1, [3]⟩ ⟨.K, lb + 2, [3]⟩
  phiStages z (phiList ch)
  let p ← getPtr
  let q ← copy (ec z)
  let _ ← linL [6] (FK.x)⁻¹ 0 (eA (p.e - 64) [1]) (eA q.n [1])
  let t ← lin .E (Build.gpow 63) 0 (ec z) (ec (q.n + 64))
  pure t.n

end Lvm.Loop.QRing
end
-- ===== end of `LvmQRingTarget` =====

/-!
# The ring-switch gadget (`ringG`)

* `loadAt qs`: one `loadE` row per stream lane `q`; `loadAt_e`, `loadAt_vs`: the cells are
  `feAt Σ (8 q)`.
* **`ringG q lb z`**: the six challenges from lanes `q + 9 i`, QA2's `coeffs` and `ringTargetG`
  over the slices at lanes `lb + 3 k`; outputs `RingOut` = the 64 coefficient cells and the target.
* **`ringG_spec`**: the coefficients are `ringCoefficients (chsAt Σ q)`, the target is
  `polyEval ((slAt Σ lb).map (phiMap · chs)) gen`.
-/

set_option autoImplicit false

namespace Lvm.Har

open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Loop.QRing Lvm.Q1 DM

/-- The values of a list of cells. -/
def vs (M : Mem) (l : List Cell) : List FE := l.map (Cell.val M)

/-! ## Loading stream scalars -/

/-- One `loadE` row per lane `q`: the stream's `E` scalar at lanes `q, q + 1, q + 2`. -/
def loadAt : List Nat → BM (List Cell)
  | [] => pure []
  | q :: qs => do
    let c ← loadE (kc q) (kc (q + 1)) (kc (q + 2))
    let cs ← loadAt qs
    pure (c :: cs)

variable {c : Ctx} {M : Mem}

/-! ## The ring-switch gadget -/

/-- The lanes of a ring switch's six challenges (`sampleE` answers from the reader at `8 q − 40`). -/
def ringLanes (q : Nat) : List Nat := (List.range ringStages).map fun i => q + 9 * i

/-- A ring switch's output cells. -/
structure RingOut where
  /-- The 64 Frobenius coefficients `c_k` (`ringCoefficients`). -/
  cs : List Cell
  /-- The target `Σ_i g^i Φ(s_i)`. -/
  target : Cell

/-- **A ring switch**: the challenges from lanes `q + 9 i`, the slices from lanes `lb + 3 k`, `z` an
`E` zero cell. -/
def ringG (q lb z : Nat) : BM RingOut := do
  let p ← getPtr
  let _ ← loadAt (ringLanes q)
  let cb ← coeffs p.e z
  let t ← ringTargetG lb p.e z
  pure ⟨(List.range kBits).map fun k => ec (cb + k), ec t⟩

end Lvm.Har

end ScopeLvmQRingG
