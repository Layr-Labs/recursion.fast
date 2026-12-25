import LvmQSigPre
import LvmDecideBase
import PackedBundle0063Part1
import LvmSelfEval

section BroadPackedBundle0105Part1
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
  simp [madL, loop, Ptr.adv, segsW_eq_sum, Seg.w, mkLoop, Block.tw, Block.size, Block.lsize, Row.w,
    Row.writes]

theorem linL_adv (dims : List Nat) (k k' : FK) (a₀ a₁ : Addr) (p : Ptr) :
    p.adv (linL dims k k' a₀ a₁ p).2 = ⟨p.k, p.e + 2 ^ dims.sum⟩ := by
  simp [linL, loop, Ptr.adv, segsW_eq_sum, Seg.w, mkLoop, Block.tw, Block.size, Block.lsize, Row.w,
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
  simp [copy, lin, rowRes, Ptr.adv, segsW_eq_sum, Seg.w, Row.w, Row.writes]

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
  simp [const, lin, rowRes, Ptr.adv, segsW_eq_sum, Seg.w, Row.w, Row.writes]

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
  simp only [loop_apply, Ptr.adv, segsW_eq_sum, List.map, Seg.w, this, Block.size, Block.lsize, List.sum_cons,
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
end BroadPackedBundle0105Part1

section BroadPackedBundle0120
section ScopeLvmQBusBase
-- New for lvm (WP-11b-QA2, H2). Searched: leanerVM `Protocol/{Bus,TableSumcheck}.lean` (Fin-vector
-- statements of the same protocol, no circuit), FR `FRSumcheck` (R1CS rounds), QL's builder
-- (`LvmQBuild*`, used here). The `for`-loop and prefix lemmas of `LvmQWhirBase` are reused.




/-!
# QA2 bus/table gadgets: shared base

* **`F` on the stream** (`Lvm`): `readEs_run`, `sampleE_run`, `samples_run` (what the reader returns
  from a cursor), `sumcheck_run`: `F`'s `sumcheck` from an entry boundary is the fold `scFold` of
  the pure round step `rstep` over the rounds `scRounds` it reads (messages `msgAt`, challenges
  `chAt`), and moves the cursor by one FS entry per round.
* **Loops of the builder** (`Lvm.Loop.Build`): one-dimensional loops of an *all-`E`* template
  (`AllE`: every row writes an `E` cell), operand values `val1_*`, row relations `lrel_*`;
  `runLoops`: loops of one template family over consecutive chunks of rounds, and `runLoops_law`:
  a per-iteration law of the template holds at every round of the run.
-/

set_option autoImplicit false

namespace Lvm.QB

open Lvm DM

/-! ## `BEq` on `E` -/

theorem FE.beq_iff (a b : FE) : (a == b) = true ↔ a = b := by
  rcases a with ⟨a0, a1, a2⟩
  rcases b with ⟨b0, b1, b2⟩
  show (a0 == b0 && a1 == b1 && a2 == b2) = true ↔ _
  simp only [Bool.and_eq_true, beq_iff_eq, FE.mk.injEq, and_assoc]

theorem FE.bne_iff (a b : FE) : (a != b) = true ↔ a ≠ b := by
  rw [bne, Bool.not_eq_true', ← Bool.not_eq_true, FE.beq_iff]

/-! ## The reader from a cursor -/

theorem readEs_run (sig : ByteArray) : ∀ (n : Nat) (s : RS),
    readEs n sig s = ((List.range n).map (fun k => feAt sig (s.ent + 40 + s.msg + 24 * k)),
      { s with msg := s.msg + 24 * n })
  | 0, s => by simp [readEs]; rfl
  | n + 1, s => by
    show (let r := readE sig s; let r2 := readEs n sig r.2; ((r.1 :: r2.1), r2.2)) = _
    simp only [readEs_run sig n, readE, List.range_succ_eq_map, List.map_cons, List.map_map]
    refine Prod.ext ?_ ?_
    · simp only [Function.comp_def, Nat.mul_zero, Nat.add_zero]
      exact congrArg (List.cons _) (List.map_congr_left fun k _ =>
        congrArg (feAt sig) (by simp only [Nat.succ_eq_add_one]; ring))
    · exact congrArg (fun m => RS.mk s.ent m s.ok) (by ring)

theorem sampleE_run (sig : ByteArray) (s : RS) :
    sampleE sig s = (feAt sig (s.ent + 40 + s.msg), { s with ent := s.ent + 72 + s.msg, msg := 0 }) :=
  rfl

theorem samples_run (sig : ByteArray) : ∀ (n : Nat) (s : RS), s.msg = 0 →
    samples n sig s = ((List.range n).map (fun k => feAt sig (s.ent + 40 + 72 * k)),
      { s with ent := s.ent + 72 * n })
  | 0, s, _ => by simp [samples]; rfl
  | n + 1, s, hs => by
    show (let r := sampleE sig s; let r2 := samples n sig r.2; ((r.1 :: r2.1), r2.2)) = _
    simp only [sampleE_run, hs]
    rw [samples_run sig n _ rfl]
    simp only [List.range_succ_eq_map, List.map_cons, List.map_map]
    refine Prod.ext ?_ ?_
    · simp only [Function.comp_def, Nat.mul_zero, Nat.add_zero]
      exact congrArg (List.cons _) (List.map_congr_left fun k _ =>
        congrArg (feAt sig) (by simp only [Nat.succ_eq_add_one]; ring))
    · rcases s with ⟨e, m, o⟩
      simp only at hs ⊢
      subst hs
      exact congrArg (fun x => RS.mk x 0 o) (by ring)

/-! ## Sumcheck rounds as a pure fold -/

/-- The message of the FS entry at byte `o`: its first `m` scalars. -/
def msgAt (sig : ByteArray) (o m : Nat) : List FE := (List.range m).map fun k => feAt sig (o + 40 + 24 * k)

/-- The challenge of the FS entry at byte `o` with an `m`-scalar message. -/
def chAt (sig : ByteArray) (o m : Nat) : FE := feAt sig (o + 40 + 24 * m)

/-- The round polynomial `sumcheckRoundPoly` builds from the message (pure). -/
def roundPoly (claim : FE) : Option FE → List FE → List FE
  | none, msg => msg.headD 0 :: (claim + sumE msg.tail) :: msg.tail
  | some e, msg => (claim + e * sumE msg) :: msg

/-- One round: the next claim from the claim and the round's (`eq_factor`, message, challenge). -/
def rstep (claim : FE) (x : Option FE × List FE × FE) : FE := polyEval (roundPoly claim x.1 x.2.1) x.2.2

/-- The final claim of a run of rounds. -/
def scFold (claim : FE) (rs : List (Option FE × List FE × FE)) : FE := rs.foldl rstep claim

/-- The bytes of one sumcheck round's FS entry (an `m`-scalar message). -/
def entB (m : Nat) : Nat := 72 + 24 * m

/-- The rounds `F` reads from byte `o` on (one FS entry per round, `count − 1` scalars each). -/
def scRounds (sig : ByteArray) (count o : Nat) (eqs : List (Option FE)) : List (Option FE × List FE × FE) :=
  (List.range eqs.length).map fun i =>
    (eqs.getD i none, msgAt sig (o + entB (count - 1) * i) (count - 1), chAt sig (o + entB (count - 1) * i) (count - 1))

theorem sumcheckRoundPoly_run (count : Nat) (hc : 2 ≤ count) (claim : FE) (e : Option FE)
    (sig : ByteArray) (s : RS) (hs : s.msg = 0) :
    sumcheckRoundPoly count claim e sig s =
      (roundPoly claim e (msgAt sig s.ent (count - 1)), { s with msg := 24 * (count - 1) }) := by
  cases e with
  | none =>
    obtain ⟨n, rfl⟩ : ∃ n, count = n + 2 := ⟨count - 2, by (clear * - hc; omega)⟩
    show (let r := readE sig s; let r2 := readEs (n + 2 - 2) sig r.2;
      (r.1 :: (claim + sumE r2.1) :: r2.1, r2.2)) = _
    simp only [readEs_run, readE, hs, roundPoly, msgAt, show n + 2 - 1 = n + 1 by (clear * - hc; omega),
      show n + 2 - 2 = n by (clear * - hc; omega), List.range_succ_eq_map, List.map_cons, List.headD_cons,
      List.tail_cons, List.map_map]
    refine Prod.ext ?_ ?_
    · simp only [Function.comp_def, Nat.mul_zero, Nat.add_zero]
      have : (List.map (fun k => feAt sig (s.ent + 40 + (0 + 24) + 24 * k)) (List.range n)) =
          List.map (fun x => feAt sig (s.ent + 40 + 24 * (x + 1))) (List.range n) :=
        List.map_congr_left fun k _ => congrArg (feAt sig) (by ring)
      rw [this]
    · exact congrArg (fun m => RS.mk s.ent m s.ok) (by ring)
  | some e =>
    show (let r := readEs (count - 1) sig s; ((claim + e * sumE r.1) :: r.1, r.2)) = _
    simp only [readEs_run, hs, roundPoly, msgAt, Nat.add_zero, Nat.zero_add]

theorem sumcheck_cons (claim : FE) (count : Nat) (e : Option FE) (es : List (Option FE))
    (sig : ByteArray) (s : RS) :
    sumcheck claim count (e :: es) sig s =
      let r1 := sumcheckRoundPoly count claim e sig s
      let r2 := sampleE sig r1.2
      let r3 := sumcheck (polyEval r1.1 r2.1) count es sig r2.2
      ((r2.1 :: r3.1.1, r3.1.2), r3.2) := rfl

theorem scRounds_cons (sig : ByteArray) (count o : Nat) (e : Option FE) (es : List (Option FE)) :
    scRounds sig count o (e :: es) =
        (e, msgAt sig o (count - 1), chAt sig o (count - 1)) ::
          scRounds sig count (o + entB (count - 1)) es := by
  have e1 : ∀ i : Nat, o + entB (count - 1) * (i + 1) = o + entB (count - 1) + entB (count - 1) * i :=
    fun i => by ring
  simp only [scRounds, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
    Nat.mul_zero, Nat.add_zero, List.getD_cons_zero, Function.comp_def, List.getD_cons_succ, e1]

/-- **`F`'s sumcheck from an entry boundary**: the challenges are the entries' answers, the final
claim the fold of `rstep` over the rounds read, and the cursor moves one entry per round. -/
theorem sumcheck_run (count : Nat) (hc : 2 ≤ count) (sig : ByteArray) :
    ∀ (eqs : List (Option FE)) (claim : FE) (s : RS), s.msg = 0 →
    sumcheck claim count eqs sig s =
      (((scRounds sig count s.ent eqs).map (·.2.2), scFold claim (scRounds sig count s.ent eqs)),
        { s with ent := s.ent + entB (count - 1) * eqs.length })
  | [], claim, s, _ => by simp [sumcheck, scRounds, scFold]; rfl
  | e :: es, claim, s, hs => by
    rw [sumcheck_cons, sumcheckRoundPoly_run count hc claim e sig s hs]
    dsimp only
    rw [sampleE_run]
    dsimp only
    rw [sumcheck_run count hc sig es _ _ rfl, scRounds_cons]
    rcases s with ⟨en, m, o⟩
    simp only at hs
    subst hs
    simp only [List.map_cons, scFold, List.foldl_cons, rstep, List.length_cons, chAt]
    have e2 : en + entB (count - 1) = en + 72 + 24 * (count - 1) := by simp only [entB]; ring
    have e3 : en + entB (count - 1) * (es.length + 1) =
        en + 72 + 24 * (count - 1) + entB (count - 1) * es.length := by simp only [entB]; ring
    rw [e2, e3]

theorem scFold_range_succ (claim : FE) (rnd : Nat → Option FE × List FE × FE) (n : Nat) :
    scFold claim ((List.range (n + 1)).map rnd) = rstep (scFold claim ((List.range n).map rnd)) (rnd n) := by
  simp [scFold, List.range_succ, List.foldl_append]

theorem sumcheck_append (claim : FE) (count : Nat) (es₁ es₂ : List (Option FE)) (sig : ByteArray)
    (s : RS) :
    sumcheck claim count (es₁ ++ es₂) sig s =
      let r1 := sumcheck claim count es₁ sig s
      let r2 := sumcheck r1.1.2 count es₂ sig r1.2
      ((r1.1.1 ++ r2.1.1, r2.1.2), r2.2) := by
  induction es₁ generalizing claim s with
  | nil => rfl
  | cons e es ih =>
    rw [List.cons_append, sumcheck_cons, sumcheck_cons]
    simp only [ih]
    rfl

end Lvm.QB

namespace Lvm.Loop.Build.QB

open Lvm.Loop Lvm.QB

/-! ## One-dimensional loops of an all-`E` template -/

/-- Every template row writes an `E` cell. -/
def AllE (tpl : List LRow) : Prop := ∀ r ∈ tpl, r.ty = .E ∧ r.op ≠ .assert0

theorem lrow_wE {r : LRow} (h : r.ty = .E ∧ r.op ≠ .assert0) : r.w .E = 1 ∧ r.w .K = 0 := by
  rcases r with ⟨op, ty, args⟩
  obtain ⟨h1, h2⟩ := h
  simp only at h1 h2
  subst h1
  cases op <;> first | exact absurd rfl h2 | simp [LRow.w, Row.w, Row.writes]

theorem lrank_allE : ∀ {tpl : List LRow}, AllE tpl → ∀ t ≤ tpl.length, lrank .E tpl t = t
  | [], _, t, ht => by simp at ht; subst ht; rfl
  | r :: rs, h, t, ht => by
    rcases t with _ | t
    · rfl
    · have ih := lrank_allE (fun x hx => h x (List.mem_cons_of_mem _ hx)) t (by simpa using ht)
      simp only [lrank, List.take_succ_cons, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih, (lrow_wE (h r List.mem_cons_self)).1]; (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)

theorem ltw_allE : ∀ {tpl : List LRow}, AllE tpl → ltw .E tpl = tpl.length ∧ ltw .K tpl = 0
  | [], _ => ⟨rfl, rfl⟩
  | r :: rs, h => by
    have ih := ltw_allE (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hr := lrow_wE (h r List.mem_cons_self)
    simp only [ltw, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih.1, ih.2, hr.1, hr.2]; simp; (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega)

theorem getD_ty_allE {tpl : List LRow} (h : AllE tpl) {t : Nat} (ht : t < tpl.length) :
    (tpl.getD t default).ty = .E := by
  rw [List.getD_eq_getElem _ _ ht]
  exact (h _ (List.getElem_mem ht)).1

section
variable {M : Mem} {d : Nat} {tpl : List LRow} {p : Ptr} {jf : Nat}

theorem loop1_o (d : Nat) (tpl : List LRow) (p : Ptr) :
    (loop [d] tpl p).1 = ⟨p, [d], tpl⟩ := rfl

theorem cell1 (hA : AllE tpl) {t : Nat} (ht : t < tpl.length) :
    ((loop [d] tpl p).1.cell t jf).val M = M.e (p.e + t + tpl.length * jf) := by
  rw [LoopOut.cell_val, loop1_o]
  simp only [getD_ty_allE hA ht, Ptr.at, lrank_allE hA t ht.le, (ltw_allE hA).1, Mem.rd]

theorem val1_cur (hA : AllE tpl) (hjf : jf < 2 ^ d) {t : Nat} (ht : t < tpl.length) :
    (Opd.cur t).val M (loop [d] tpl p).1 jf = M.e (p.e + t + tpl.length * jf) := by
  rw [Opd.val_cur M _ (by simpa [loop1_o] using hjf), cell1 hA ht]

theorem val1_prev (hA : AllE tpl) (hjf : jf < 2 ^ d) {t : Nat} (ht : t < tpl.length) :
    (Opd.prev t).val M (loop [d] tpl p).1 jf = M.e (p.e + t - tpl.length + tpl.length * jf) := by
  rw [Opd.val_prev M _ (by simpa [loop1_o] using hjf), loop1_o]
  simp only [getD_ty_allE hA ht, Ptr.at, lrank_allE hA t ht.le, (ltw_allE hA).1, Mem.rd]

theorem val1_absK (hjf : jf < 2 ^ d) (b s : Nat) :
    (Opd.abs ⟨.K, b, [s]⟩).val M (loop [d] tpl p).1 jf = FE.ofK (M.k (b + s * jf)) := by
  rw [Opd.val_abs, loop1_o]
  simp only [unflat_one hjf, Addr.at, dot, Nat.add_zero, Mem.rd]

theorem val1_absE (hjf : jf < 2 ^ d) (b s : Nat) :
    (Opd.abs ⟨.E, b, [s]⟩).val M (loop [d] tpl p).1 jf = M.e (b + s * jf) := by
  rw [Opd.val_abs, loop1_o]
  simp only [unflat_one hjf, Addr.at, dot, Nat.add_zero, Mem.rd]

theorem val1_cell (hjf : jf < 2 ^ d) (c : Cell) :
    c.opd.val M (loop [d] tpl p).1 jf = c.val M := by
  rw [Cell.opd, Opd.val_abs, loop1_o]
  simp only [Cell.addr, unflat_one hjf, Addr.at, dot, Nat.add_zero, Cell.val]

end

section
variable {c : Ctx} {M : Mem} {o : LoopOut} {jf t : Nat}

theorem lrel_muladd (h : LRel c M o jf t) {τ : Ty} {x y z : Opd}
    (hr : o.tpl.getD t default = ⟨.muladd, τ, [x, y, z]⟩) :
    (o.cell t jf).val M = x.val M o jf * y.val M o jf + z.val M o jf := by
  simp only [LRel, LoopOut.arg, hr] at h; exact h

theorem lrel_lin (h : LRel c M o jf t) {τ : Ty} {k k' : FK} {x y : Opd}
    (hr : o.tpl.getD t default = ⟨.lin k k', τ, [x, y]⟩) :
    (o.cell t jf).val M = x.val M o jf + FE.ofK k * y.val M o jf + FE.ofK k' := by
  simp only [LRel, LoopOut.arg, hr] at h; exact h

theorem lrel_loadE (h : LRel c M o jf t) {τ : Ty} {x y z : Opd}
    (hr : o.tpl.getD t default = ⟨.loadE, τ, [x, y, z]⟩) :
    (o.cell t jf).val M = x.val M o jf + FE.y * y.val M o jf + FE.y * FE.y * z.val M o jf := by
  simp only [LRel, LoopOut.arg, hr] at h; exact h

end

/-! ## Every row of a one-dimensional all-`E` loop as an equation between cells -/

/-- An operand's value at iteration `jf` of a one-dimensional all-`E` loop at `p` of width `L`. -/
def ov (M : Mem) (p : Ptr) (L jf : Nat) : Opd → FE
  | .cur t => M.e (p.e + t + L * jf)
  | .prev t => M.e (p.e + t - L + L * jf)
  | .abs a => M.rd a.ty (a.at [jf])

/-- `cur`/`prev` operands name template rows. -/
def opdOk (L : Nat) : Opd → Prop
  | .cur t => t < L
  | .prev t => t < L
  | .abs _ => True

/-- Every operand of the template names a template row. -/
def OpdsOk (tpl : List LRow) : Prop := ∀ r ∈ tpl, ∀ x ∈ r.args, opdOk tpl.length x

/-- Row `t`'s relation at iteration `jf`, its result the `E` cell `p.e + t + L·jf`. -/
def RowEq (M : Mem) (p : Ptr) (L jf t : Nat) (r : LRow) : Prop :=
  match r.op, r.args with
  | .muladd, [x, y, z] => M.e (p.e + t + L * jf) = ov M p L jf x * ov M p L jf y + ov M p L jf z
  | .lin k k', [x, y] => M.e (p.e + t + L * jf) = ov M p L jf x + FE.ofK k * ov M p L jf y + FE.ofK k'
  | .loadE, [x, y, z] =>
    M.e (p.e + t + L * jf) = ov M p L jf x + FE.y * ov M p L jf y + FE.y * FE.y * ov M p L jf z
  | _, _ => True

theorem opd_val_ov {M : Mem} {d : Nat} {tpl : List LRow} {p : Ptr} {jf : Nat} (hA : AllE tpl)
    (hjf : jf < 2 ^ d) (x : Opd) (hx : opdOk tpl.length x) :
    x.val M (loop [d] tpl p).1 jf = ov M p tpl.length jf x := by
  cases x with
  | cur t => exact val1_cur hA hjf hx
  | prev t => exact val1_prev hA hjf hx
  | abs a => rw [Opd.val_abs, loop1_o]; simp only [unflat_one hjf, ov]

/-- **Every row of a one-dimensional all-`E` loop**, as an equation between `E` cells. -/
theorem loop1_eqs {c : Ctx} {M : Mem} {d : Nat} {tpl : List LRow} {p : Ptr} {L : Nat}
    (h : SegsHold c M p (loop [d] tpl p).2) (hA : AllE tpl) (hok : OpdsOk tpl) (hL : tpl.length = L)
    {jf : Nat} (hjf : jf < 2 ^ d) {t : Nat} (ht : t < L) : RowEq M p L jf t (tpl.getD t default) := by
  subst hL
  have hl := loop_rel h (by simpa using hjf) ht
  have hmem : tpl.getD t default ∈ tpl := by
    rw [List.getD_eq_getElem _ _ ht]; exact List.getElem_mem ht
  have hok' := hok _ hmem
  have hcell := cell1 (M := M) (p := p) (d := d) (jf := jf) hA ht
  unfold LRel at hl
  simp only [LoopOut.arg, loop1_o] at hl hcell
  generalize tpl.getD t default = r at hl hok' hcell
  rcases r with ⟨op, ty, args⟩
  have hv : ∀ k < args.length, (args.getD k default).val M ⟨p, [d], tpl⟩ jf =
      ov M p tpl.length jf (args.getD k default) := by
    intro k hk
    have := opd_val_ov (M := M) (p := p) hA hjf (args.getD k default)
      (hok' _ (by rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk))
    rwa [loop1_o] at this
  unfold RowEq
  simp only at hl hv ⊢
  cases op <;> simp only at hl ⊢
  · rcases args with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, rest⟩⟩⟩⟩ <;> try trivial
    simp only [List.length_cons] at hv
    rw [← hcell, hl, hv 0 (by simp), hv 1 (by simp), hv 2 (by simp)]; rfl
  · rcases args with _ | ⟨x, _ | ⟨y, _ | ⟨z, rest⟩⟩⟩ <;> try trivial
    rw [← hcell, hl, hv 0 (by simp), hv 1 (by simp)]; rfl
  · rcases args with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, rest⟩⟩⟩⟩ <;> try trivial
    rw [← hcell, hl, hv 0 (by simp), hv 1 (by simp), hv 2 (by simp)]; rfl

/-! ## Stream scalars in `K` cells -/

/-- The `E` scalar in `K` cells `b, b + 1, b + 2`. -/
def kE (M : Mem) (b : Nat) : FE := ⟨M.k b, M.k (b + 1), M.k (b + 2)⟩

/-- An affine `K` operand of a one-dimensional loop. -/
def kOp (b s : Nat) : Opd := .abs ⟨.K, b, [s]⟩

/-- Load the `E` scalar in `K` cells `b + s·j + (0, 1, 2)` at iteration `j`. -/
def ldRow (b s : Nat) : LRow := ⟨.loadE, .E, [kOp b s, kOp (b + 1) s, kOp (b + 2) s]⟩

theorem ldRow_val {c : Ctx} {M : Mem} {d : Nat} {tpl : List LRow} {p : Ptr} {jf t : Nat}
    (hA : AllE tpl) (hjf : jf < 2 ^ d) (ht : t < tpl.length) {b s : Nat}
    (hr : tpl.getD t default = ldRow b s) (h : LRel c M (loop [d] tpl p).1 jf t) :
    M.e (p.e + t + tpl.length * jf) = kE M (b + s * jf) := by
  have := lrel_loadE h (x := kOp b s) (y := kOp (b + 1) s) (z := kOp (b + 2) s) (τ := .E) hr
  rw [cell1 hA ht] at this
  rw [this]
  simp only [kOp, val1_absK hjf, kE]
  rw [loadE_eq]
  congr 2 <;> ring

theorem rowEq_ld {M : Mem} {p : Ptr} {L jf t b s : Nat} (h : RowEq M p L jf t (ldRow b s)) :
    M.e (p.e + t + L * jf) = kE M (b + s * jf) := by
  simp only [RowEq, ldRow, kOp, ov, Addr.at, dot, Nat.add_zero, Mem.rd] at h
  rw [h, loadE_eq]
  simp only [kE]
  congr 2 <;> ring

theorem kE_lanes {M : Mem} {sig : ByteArray} {b : Nat} (h : ∀ j < 3, M.k (b + j) = lane sig (b + j)) :
    kE M b = feAt sig (8 * b) := by
  have h0 := h 0 (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega))
  have h1 := h 1 (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega))
  have h2 := h 2 (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | omega))
  simp only [Nat.add_zero] at h0
  simp only [kE, h0, h1, h2, feAt, lane]
  rw [show 8 * (b + 1) = 8 * b + 8 by ring, show 8 * (b + 2) = 8 * b + 16 by ring]

/-! ## Runs of loops over consecutive rounds -/

/-- Rounds in a run of chunks of `2^d` rounds. -/
def nRounds (ds : List Nat) : Nat := (ds.map (2 ^ ·)).sum

/-- **One loop per chunk** of `2^d` rounds, the template of the chunk starting at round `i₀` being
`tplOf i₀` (all of them all-`E` of one width: the chunks' cells are contiguous). -/
def runLoops (tplOf : Nat → List LRow) : List Nat → Nat → BM Unit
  | [], _ => pure ()
  | d :: ds, i₀ => do
    let _ ← loop [d] (tplOf i₀)
    runLoops tplOf ds (i₀ + 2 ^ d)

theorem loop1_adv (d : Nat) (tpl : List LRow) (p : Ptr) (hA : AllE tpl) :
    p.adv (loop [d] tpl p).2 = ⟨p.k, p.e + tpl.length * 2 ^ d⟩ := by
  have h1 := mkLoop_tw p [d] tpl .K
  have h2 := mkLoop_tw p [d] tpl .E
  rw [(ltw_allE hA).2] at h1
  rw [(ltw_allE hA).1] at h2
  simp only [loop_apply, Ptr.adv, segsW_eq_sum, Seg.w, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.add_zero, h1, h2, Nat.zero_mul, Block.size, Block.lsize]
  simp [mkLoop]

/-- The chunks of a run: (first round, log size). -/
def chunkStarts : List Nat → Nat → List (Nat × Nat)
  | [], _ => []
  | d :: ds, i₀ => (i₀, d) :: chunkStarts ds (i₀ + 2 ^ d)

/-- **A law of the template at every round of the run.** If every chunk's loop satisfies
`Law (cell base of iteration jf) (round i₀ + jf)` (from its rows), so does the run, at round `i`
with base `p.e + L·i`. The run ends `L·n` `E` cells later. -/
theorem runLoops_law {c : Ctx} {M : Mem} (tplOf : Nat → List LRow) (L : Nat)
    (hL : ∀ i, AllE (tplOf i) ∧ (tplOf i).length = L) (Law : Nat → Nat → Prop) (lb : Nat) :
    ∀ (ds : List Nat) (i₀ : Nat) (p : Ptr),
    (∀ (p' : Ptr) (i d : Nat), (i, d) ∈ chunkStarts ds i₀ → lb ≤ p'.e →
      SegsHold c M p' (loop [d] (tplOf i) p').2 → ∀ jf < 2 ^ d, Law (p'.e + L * jf) (i + jf)) →
    lb ≤ p.e → SegsHold c M p (runLoops tplOf ds i₀ p).2 →
      (∀ i < nRounds ds, Law (p.e + L * i) (i₀ + i)) ∧
        p.adv (runLoops tplOf ds i₀ p).2 = ⟨p.k, p.e + L * nRounds ds⟩
  | [], i₀, p, _, _, _ => by
    refine ⟨fun i hi => by simp [nRounds] at hi, ?_⟩
    show p.adv [] = _
    simp [nRounds]
  | d :: ds, i₀, p, hlaw, hp, h => by
    have happ : runLoops tplOf (d :: ds) i₀ p =
        (loop [d] (tplOf i₀) >>= fun _ => runLoops tplOf ds (i₀ + 2 ^ d)) p := rfl
    rw [happ, hold_bind] at h
    rw [happ, bind_apply, Ptr.adv_append]
    have hadv := loop1_adv d (tplOf i₀) p (hL i₀).1
    rw [(hL i₀).2] at hadv
    rw [hadv] at h ⊢
    obtain ⟨ih1, ih2⟩ := runLoops_law tplOf L hL Law lb ds (i₀ + 2 ^ d) _
      (fun p' i d' hm => hlaw p' i d' (by simp [chunkStarts, hm])) (by simp; (clear * - hp; omega)) h.2
    refine ⟨fun i hi => ?_, ?_⟩
    · by_cases hi' : i < 2 ^ d
      · exact hlaw p i₀ d (by simp [chunkStarts]) hp h.1 i hi'
      · have := ih1 (i - 2 ^ d) (by simp [nRounds] at hi ⊢; (clear * - hi' hi; omega))
        simp only at this
        rw [show p.e + L * 2 ^ d + L * (i - 2 ^ d) = p.e + L * i by
            rw [Nat.add_assoc, ← Nat.mul_add]; congr 2; (clear * - hi'; omega),
          show i₀ + 2 ^ d + (i - 2 ^ d) = i₀ + i by (clear * - hi'; omega)] at this
        exact this
    · rw [ih2]; simp only [nRounds, List.map_cons, List.sum_cons, Ptr.mk.injEq, true_and]
      ring

/-- A chain of cells `E (b + L·(i+1)) = step (E (b + L·i)) (rnd i)` is the fold. -/
theorem chain_fold (E : Nat → FE) (b L : Nat) (rnd : Nat → Option FE × List FE × FE) (n : Nat)
    (h : ∀ i < n, E (b + L * (i + 1)) = rstep (E (b + L * i)) (rnd i)) :
    E (b + L * n) = scFold (E b) ((List.range n).map rnd) := by
  induction n with
  | zero => simp [scFold]
  | succ n ih =>
    rw [scFold_range_succ, ← ih (fun i hi => h i (by (clear * - hi; omega))), h n (by (clear * -; first | decide | (simp only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]; done) | ring1 | (clear * - n; omega)))]

theorem linE_adv (k k' : FK) (a b : Cell) (p : Ptr) : p.adv (lin .E k k' a b p).2 = ⟨p.k, p.e + 1⟩ := by
  simp [Ptr.adv, segsW_eq_sum, Seg.w, Row.w, Row.writes, lin, rowRes]

/-- A loop of an all-`E` template asserts nothing. -/
theorem loop_noassert {M : Mem} {dims : List Nat} {tpl : List LRow} {p : Ptr} (hA : AllE tpl) :
    SegsAssert M p (loop dims tpl p).2 := by
  simp only [loop_apply, SegsAssert, and_true]
  intro jf _ t ht
  have ht' : t < tpl.length := by simpa [mkLoop] using ht
  have hmem : tpl.getD t default ∈ tpl := by
    rw [List.getD_eq_getElem _ _ ht']; exact List.getElem_mem ht'
  have hop := (hA _ hmem).2
  unfold Program.RowAssert
  simp only [instAt, mkLoop_row, resRow]

theorem runLoops_noassert {M : Mem} (tplOf : Nat → List LRow) (hA : ∀ i, AllE (tplOf i)) :
    ∀ (ds : List Nat) (i₀ : Nat) (p : Ptr), SegsAssert M p (runLoops tplOf ds i₀ p).2
  | [], _, _ => trivial
  | d :: ds, i₀, p => by
    have happ : runLoops tplOf (d :: ds) i₀ p =
        (loop [d] (tplOf i₀) >>= fun _ => runLoops tplOf ds (i₀ + 2 ^ d)) p := rfl
    rw [happ, assert_bind]
    exact ⟨loop_noassert (hA i₀), runLoops_noassert tplOf hA ds _ _⟩

/-! ## Straight-line gadgets: values and assertions (a Hoare-style spec) -/

/-- **The spec of a gadget**: wherever its rows hold, `P` of its output, and its assertions hold
iff `A` (a fact about the inputs' values). -/
def ASpec {α : Type} (c : Ctx) (M : Mem) (g : BM α) (P : α → Prop) (A : Prop) : Prop :=
  ∀ p, SegsHold c M p (g p).2 → P (g p).1 ∧ (SegsAssert M p (g p).2 ↔ A)

section
variable {c : Ctx} {M : Mem}

theorem aspec_bind {α β : Type} {m : BM α} {f : α → BM β} {P : α → Prop} {Q : β → Prop} {A B : Prop}
    (hm : ASpec c M m P A) (hf : ∀ x, P x → ASpec c M (f x) Q B) : ASpec c M (m >>= f) Q (A ∧ B) := by
  intro p h
  rw [hold_bind] at h
  obtain ⟨h1, h2⟩ := hm p h.1
  obtain ⟨h3, h4⟩ := hf _ h1 _ h.2
  refine ⟨by rw [bind_apply]; exact h3, ?_⟩
  rw [assert_bind, h2, h4]

theorem aspec_pure {α : Type} {x : α} {P : α → Prop} (h : P x) : ASpec c M (pure x) P True :=
  fun _ _ => ⟨h, iff_of_true trivial trivial⟩

theorem aspec_congr {α : Type} {g : BM α} {P Q : α → Prop} {A B : Prop} (h : ASpec c M g P A)
    (hPQ : ∀ x, P x → Q x) (hAB : A ↔ B) : ASpec c M g Q B :=
  fun p hp => ⟨hPQ _ (h p hp).1, (h p hp).2.trans hAB⟩

theorem aspec_mulAdd (τ : Ty) (a b d : Cell) :
    ASpec c M (mulAdd τ a b d) (fun r => r.val M = a.val M * b.val M + d.val M) True :=
  fun _ h => ⟨mulAdd_spec h, iff_of_true (by simp [mulAdd, rowRes, SegsAssert, Program.RowAssert,
    rowInst]) trivial⟩

theorem aspec_lin (τ : Ty) (k k' : FK) (a b : Cell) :
    ASpec c M (lin τ k k' a b) (fun r => r.val M = a.val M + FE.ofK k * b.val M + FE.ofK k') True :=
  fun _ h => ⟨lin_spec h, iff_of_true (by simp [lin, rowRes, SegsAssert, Program.RowAssert,
    rowInst]) trivial⟩

theorem aspec_assert0 (a g : Cell) :
    ASpec c M (assert0 a g) (fun _ => True) (g.val M * a.val M = 0) := by
  intro p _
  refine ⟨trivial, ?_⟩
  have e : SegsAssert M p (assert0 a g p).2 ↔ Program.RowAssert M (rowInst p ⟨.assert0, .K, [a.addr, g.addr]⟩) :=
    segsAssert_row
  rw [e]
  show M.arg (rowInst p ⟨.assert0, .K, [a.addr, g.addr]⟩) 1 *
      M.arg (rowInst p ⟨.assert0, .K, [a.addr, g.addr]⟩) 0 = 0 ↔ _
  rw [rowInst_arg, rowInst_arg]
  rfl

/-- In characteristic 2, `a + b = 0` iff `a = b`. -/
theorem add_eq_zero_iff' (a b : FE) : a + b = 0 ↔ a = b := by
  constructor
  · intro h
    have := congrArg (· + b) h
    simpa [add_assoc, CharTwo.add_self_eq_zero] using this
  · rintro rfl; exact CharTwo.add_self_eq_zero a

/-- **`assertEq a b gate`**: its assertion is `gate · (a + b) = 0`. -/
theorem aspec_assertEq (a b g : Cell) :
    ASpec c M (assertEq a b g) (fun _ => True) (g.val M * (a.val M + b.val M) = 0) := by
  have := aspec_bind (c := c) (M := M) (aspec_lin (jn a.ty b.ty) 1 0 a b)
    (fun d hd => aspec_congr (aspec_assert0 d g) (fun _ _ => trivial)
      (B := g.val M * (a.val M + b.val M) = 0) (by rw [hd, ofK_one, ofK_zero, one_mul, add_zero]))
  exact aspec_congr this (fun _ _ => trivial) (by rw [true_and])

/-- With the gate on, `assertEq` is equality. -/
theorem gate_eq_iff {g : FE} (hg : g = 1) (a b : FE) : g * (a + b) = 0 ↔ a = b := by
  rw [hg, one_mul, add_eq_zero_iff']

end

end Lvm.Loop.Build.QB

end ScopeLvmQBusBase

section ScopeLvmQBusGkr
-- New for lvm (WP-11b-QA2, H2): the grand-product GKR step's final arithmetic as straight-line
-- gadgets (QL's builder). Searched leanerVM `Protocol/Bus.lean` (`prod_sideLeaves`, a Fin-product
-- statement) and FR's GKR-free verifier: nothing at the row level to adapt.


-- (GOLF2: 3 declarations that `certified` does not use moved verbatim to `LvmQAsmArith2BusOff`, outside its import closure.)

/-!
# The GKR step's finals (`F`'s `gkrStep`, after its sumcheck)

`F`'s `gkrStep step` (`LvmDecideSumcheck`): the claim `polyEval values combiner` (3 values), an
equality-mode sumcheck (`LvmQBusRound`), the children (3 × `2^step` scalars), the check
`claim == polyEval (children.map prodE) combiner`, and the next values
`children.map (multilinearEval · y)`. Straight-line gadgets, generic in the list lengths:

* `hornerG z γ xs`: `polyEval xs γ` (Horner; `|xs| − 1` `E·E+E` rows);
* `prodCells z o xs`: `prodE xs` (`|xs| − 1` rows);
* `mlG z y xs`: `multilinearEval xs y` (per fold pair one `lin` and one `E·E+E` row);
* `gkrFinals`: the products, the gated check (`assertEq`), the three values.

Inputs are `E` cells (the children and challenges loaded by the caller), `z` a zero cell, `o` a one
cell, `gate` the node flag. Theorems: `hornerG_spec`, `prodCells_spec`, `mlG_spec`,
**`gkrFinals_spec`** (values = `F`'s, assertion ↔ `gate · (polyEval products γ + claim) = 0`) and
**`gkrFinals_check`** (gate on: assertion ↔ `F`'s check `claim == polyEval products γ`).
-/

set_option autoImplicit false

namespace Lvm.Loop.Build.QB

open Lvm.Loop Lvm.QB

/-- The values of a list of cells. -/
def vals (M : Mem) (xs : List Cell) : List FE := xs.map (·.val M)

/-! ## `polyEval`, `prodE`, `multilinearEval` -/

/-- `polyEval xs γ` by Horner from the top coefficient (`z` for no coefficient). -/
def hornerG (z γ : Cell) : List Cell → BM Cell
  | [] => pure z
  | [a] => pure a
  | a :: b :: rest => do
    let h ← hornerG z γ (b :: rest)
    mulAdd .E h γ a

/-- The running product `acc · x₀ · x₁ ⋯` (`z` a zero cell for the addend). -/
def prodG (z : Cell) : Cell → List Cell → BM Cell
  | acc, [] => pure acc
  | acc, x :: xs => do
    let a ← mulAdd .E acc x z
    prodG z a xs

/-- `prodE xs` (`o` a one cell for the empty product). -/
def prodCells (z o : Cell) : List Cell → BM Cell
  | [] => pure o
  | x :: xs => prodG z x xs

/-- One fold of `multilinearEval` at `r`: pairs `(a, b)` become `r·(a + b) + a`. -/
def foldPairsG (r : Cell) : List Cell → BM (List Cell)
  | a :: b :: rest => do
    let d ← lin .E 1 0 a b
    let v ← mulAdd .E r d a
    let vs ← foldPairsG r rest
    pure (v :: vs)
  | _ => pure []

/-- `multilinearEval xs y`: one fold per coordinate of `y` (`z` for an empty result). -/
def mlG (z : Cell) : List Cell → List Cell → BM Cell
  | [], xs => pure (xs.headD z)
  | r :: rs, xs => do
    let xs' ← foldPairsG r xs
    mlG z rs xs'

section
variable {c : Ctx} {M : Mem}

theorem hornerG_spec {z γ : Cell} (hz : z.val M = 0) : ∀ xs : List Cell,
    ASpec c M (hornerG z γ xs) (fun r => r.val M = polyEval (vals M xs) (γ.val M)) True
  | [] => aspec_pure (by simp [vals, polyEval, hz])
  | [a] => aspec_pure (by simp [vals, polyEval])
  | a :: b :: rest => by
    show ASpec c M (hornerG z γ (b :: rest) >>= fun h => mulAdd .E h γ a) _ _
    refine aspec_congr (aspec_bind (hornerG_spec (γ := γ) hz (b :: rest)) fun h hh =>
      aspec_congr (aspec_mulAdd (c := c) (M := M) .E h γ a)
        (Q := fun r => r.val M = polyEval (vals M (a :: b :: rest)) (γ.val M))
        (fun r hr => by rw [hr, hh]; simp [vals, polyEval]) Iff.rfl) (fun _ h => h) (true_and _).to_iff

theorem prodG_spec {z : Cell} (hz : z.val M = 0) : ∀ (xs : List Cell) (acc : Cell),
    ASpec c M (prodG z acc xs) (fun r => r.val M = (vals M xs).foldl (· * ·) (acc.val M)) True
  | [], acc => aspec_pure (by simp [vals])
  | x :: xs, acc => by
    show ASpec c M (mulAdd .E acc x z >>= fun a => prodG z a xs) _ _
    refine aspec_congr (aspec_bind (aspec_mulAdd (c := c) (M := M) .E acc x z) fun a ha =>
      aspec_congr (prodG_spec hz xs a)
        (Q := fun r => r.val M = (vals M (x :: xs)).foldl (· * ·) (acc.val M))
        (fun r hr => by rw [hr, ha, hz, add_zero]; simp [vals]) Iff.rfl) (fun _ h => h)
      (true_and _).to_iff

theorem prodCells_spec {z o : Cell} (hz : z.val M = 0) (ho : o.val M = 1) (xs : List Cell) :
    ASpec c M (prodCells z o xs) (fun r => r.val M = prodE (vals M xs)) True := by
  cases xs with
  | nil => exact aspec_pure (by simp [vals, prodE, ho])
  | cons x xs =>
    exact aspec_congr (prodG_spec hz xs x) (fun r hr => by rw [hr]; simp [vals, prodE]) Iff.rfl

theorem foldPairsG_spec {r : Cell} : ∀ xs : List Cell,
    ASpec c M (foldPairsG r xs) (fun out => vals M out = foldPairs (r.val M) (vals M xs)) True
  | a :: b :: rest => by
    show ASpec c M (lin .E 1 0 a b >>= fun d => mulAdd .E r d a >>= fun v =>
      foldPairsG r rest >>= fun vs => pure (v :: vs)) _ _
    refine aspec_congr (aspec_bind (aspec_lin (c := c) (M := M) .E 1 0 a b) fun d hd =>
      aspec_bind (aspec_mulAdd (c := c) (M := M) .E r d a) fun v hv =>
        aspec_bind (foldPairsG_spec (r := r) rest) fun vs hvs =>
          aspec_pure (x := v :: vs)
            (P := fun out => vals M out = foldPairs (r.val M) (vals M (a :: b :: rest)))
            (by
              simp only [vals, List.map_cons, foldPairs] at hvs ⊢
              rw [hvs, hv, hd, ofK_one, ofK_zero, one_mul, add_zero]
              congr 1
              ring)) (fun _ h => h) (by simp)
  | [] => aspec_pure (by simp [vals, foldPairs])
  | [a] => aspec_pure (by simp [vals, foldPairs])

theorem mlG_spec {z : Cell} (hz : z.val M = 0) : ∀ (y xs : List Cell),
    ASpec c M (mlG z y xs) (fun r => r.val M = multilinearEval (vals M xs) (vals M y)) True
  | [], xs => aspec_pure (by cases xs <;> simp [vals, multilinearEval, hz])
  | r :: rs, xs => by
    show ASpec c M (foldPairsG r xs >>= fun xs' => mlG z rs xs') _ _
    refine aspec_congr (aspec_bind (foldPairsG_spec (c := c) (M := M) (r := r) xs) fun xs' hxs' =>
      aspec_congr (mlG_spec hz rs xs')
        (Q := fun out => out.val M = multilinearEval (vals M xs) (vals M (r :: rs)))
        (fun out hout => by
          rw [hout, hxs']
          simp [multilinearEval, vals]) Iff.rfl) (fun _ h => h) (true_and _).to_iff

end

/-! ## The step's finals -/

/-- **A GKR step's finals**: the children's products, the gated check
`claim = polyEval [P₀, P₁, P₂] γ`, and the children's values at `y`. -/
def gkrFinals (z o gate γ claim : Cell) (c₀ c₁ c₂ y : List Cell) : BM (List Cell) := do
  let p₀ ← prodCells z o c₀
  let p₁ ← prodCells z o c₁
  let p₂ ← prodCells z o c₂
  let q ← hornerG z γ [p₀, p₁, p₂]
  assertEq q claim gate
  let v₀ ← mlG z y c₀
  let v₁ ← mlG z y c₁
  let v₂ ← mlG z y c₂
  pure [v₀, v₁, v₂]

/-- The products `F` checks: `children.map prodE`. -/
def gkrProducts (M : Mem) (c₀ c₁ c₂ : List Cell) : List FE := [c₀, c₁, c₂].map fun ch => prodE (vals M ch)

/-- The values `F` passes on: `children.map (multilinearEval · y)`. -/
def gkrValues (M : Mem) (c₀ c₁ c₂ y : List Cell) : List FE :=
  [c₀, c₁, c₂].map fun ch => multilinearEval (vals M ch) (vals M y)

section
variable {c : Ctx} {M : Mem}

/-- **The step's finals**: the outputs are `F`'s next values, and the assertion is
`gate · (polyEval products γ + claim) = 0`. -/
theorem gkrFinals_spec {z o gate γ claim : Cell} (hz : z.val M = 0) (ho : o.val M = 1)
    (c₀ c₁ c₂ y : List Cell) :
    ASpec c M (gkrFinals z o gate γ claim c₀ c₁ c₂ y)
      (fun out => vals M out = gkrValues M c₀ c₁ c₂ y)
      (gate.val M * (polyEval (gkrProducts M c₀ c₁ c₂) (γ.val M) + claim.val M) = 0) := by
  have := aspec_bind (prodCells_spec (c := c) hz ho c₀) fun p₀ h₀ =>
    aspec_bind (prodCells_spec (c := c) hz ho c₁) fun p₁ h₁ =>
      aspec_bind (prodCells_spec (c := c) hz ho c₂) fun p₂ h₂ =>
        aspec_bind (hornerG_spec (c := c) (γ := γ) hz [p₀, p₁, p₂]) fun q hq =>
          aspec_bind (aspec_congr (aspec_assertEq (c := c) (M := M) q claim gate) (fun _ _ => trivial)
            (B := gate.val M * (polyEval (gkrProducts M c₀ c₁ c₂) (γ.val M) + claim.val M) = 0)
            (by rw [hq]; simp only [vals, List.map_cons, List.map_nil, gkrProducts, h₀, h₁, h₂]))
            fun _ _ =>
            aspec_bind (mlG_spec (c := c) hz y c₀) fun v₀ hv₀ =>
              aspec_bind (mlG_spec (c := c) hz y c₁) fun v₁ hv₁ =>
                aspec_bind (mlG_spec (c := c) hz y c₂) fun v₂ hv₂ =>
                  aspec_pure (x := [v₀, v₁, v₂]) (P := fun out => vals M out = gkrValues M c₀ c₁ c₂ y)
                    (by simp only [vals, List.map_cons, List.map_nil, gkrValues] at hv₀ hv₁ hv₂ ⊢
                        rw [hv₀, hv₁, hv₂])
  exact aspec_congr this (fun _ h => h) (by simp only [true_and, and_true])

end

end Lvm.Loop.Build.QB

end ScopeLvmQBusGkr
end BroadPackedBundle0120
