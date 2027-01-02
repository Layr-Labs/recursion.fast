import Lvm6KMultiShapeB
import Lvm6MbProg
import Lvm6LeafBlock
import PackedBundle0178Part1
import LvmE2QFieldCorrect
import PackedBundle0172
import Lvm6VHdr
import PackedBundle0156Part1
import Lvm6MultiaffBase
import PackedBundle0144Part1
import Lvm6WhirProg
import PackedBundle0171Part2
import PackedBundle0181Part1
section BroadPackedBundle0200
section ScopeLvm6QKStmt
set_option autoImplicit false
namespace Lvm6.QK
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.K
open Lvm6 (Item rep rnd)
inductive LEv where
  | e (a : ℕ)
  | k (a : ℕ)
  | d (a g : ℕ)
  deriving DecidableEq, Repr
def posD (i : ℕ) : ℕ := (P17.levs.getD i default).draws - 1
def capL (i : ℕ) : ℕ := 4 * 2 ^ (P17.levs.getD i default).lv
def layItems : List Item → ℕ → List LEv
  | [], _ => []
  | .E n :: its, a => (List.range n).map (fun i ↦ LEv.e (a + 2 * i)) ++ layItems its (a + 2 * n)
  | .K n :: its, a => (List.range n).map (fun i ↦ LEv.k (a + i)) ++ layItems its (a + n)
  | .G g :: its, a => [LEv.k a, LEv.d (a + 1) g] ++ layItems its (a + 10)
  | .D n :: its, a => (List.range n).map (fun i ↦ LEv.d (a + 9 * i) 0) ++ layItems its (a + 9 * n)
  | .B :: its, a => [LEv.d a 0] ++ layItems its (a + 9)
  | .pos i g :: its, a => [LEv.k a, LEv.d (a + 1) g] ++
      ((List.range (posD i)).map (fun j ↦ LEv.d (a + 10 + 9 * j) 0) ++ layItems its (a + 10 + 9 * posD i))
  | .cap i :: its, a => layItems its (a + capL i)
  | .open _ :: its, a => layItems its a
def layEnd : List Item → ℕ → ℕ
  | [], a => a
  | .E n :: its, a => layEnd its (a + 2 * n)
  | .K n :: its, a => layEnd its (a + n)
  | .G _ :: its, a => layEnd its (a + 10)
  | .D n :: its, a => layEnd its (a + 9 * n)
  | .B :: its, a => layEnd its (a + 9)
  | .pos i _ :: its, a => layEnd its (a + 10 + 9 * posD i)
  | .cap i :: its, a => layEnd its (a + capL i)
  | .open _ :: its, a => layEnd its a
def lk (M : Mem) (a : ℕ) : K := FK.toBF64 (M.k a)
def kv (M : Mem) (x : Cell) : K := FK.toBF64 (x.val M).c₀
def ev2 (M : Mem) (x : C2) : E2 := FE2.toE2 (x.val M)
def EvM (M : Mem) : LEv → Ev → Prop
  | .e a, .read x => e2OfE x = ev2 M (ld2 a)
  | .k a, .read x => x.limb 0 = lk M a
  | .d a _, .sample x => x.limb 0 = lk M a ∧ x.limb 1 = lk M (a + 1) ∧ x.limb 2 = lk M (a + 2)
  | _, _ => False
def EvMatch (M : Mem) (lay : List LEv) (evs : List Ev) : Prop := List.Forall₂ (EvM M) lay evs
def PowLay (M : Mem) (lay : List LEv) : Prop :=
  ∀ a g, LEv.d a g ∈ lay → kToNat (lk M (a + 2)) < 2 ^ (64 - g)
def Har {α β : Type} (gate : Cell) (g : BM α) (prog : VerifierProgram β) (lay : List LEv)
    (Rep : Mem → α → β → Prop) : Prop :=
  ∀ (c : Ctx) (M : Mem), gate.val M = 1 → HsA c M g fun o ↦
    PowLay M lay → ∀ evs, EvMatch M lay evs → ∃ out, prog.after evs = some (.ret out) ∧ Rep M o out
def treeItems (κ : ℕ) : List Item :=
  Shape.treePart { P18 with logN := κ - 1, κ := κ, layers := 24, treeTape := true }
end Lvm6.QK
namespace Lvm6.KB
open Lvm6 (Item rep rnd)
def layerItemsB (κ : ℕ) : List Item :=
  rep (κ + 3) (rnd 2 2) ++ rep 11 (rnd 3 2) ++ [.E 3, .G 2]
def headCoreItemsB (κ : ℕ) : List Item :=
  [.G 4, .D 7] ++ ([.E 1] ++ (rep 3 (layerItemsB κ) ++ (rep 8 (rnd 2 2) ++ [.E 1])))
def coreItemsB (κ : ℕ) : List Item :=
  headCoreItemsB κ ++ rep 8 (rnd 2 2) ++ [.E 64]
def spItemsB (h : ℕ) : List Item :=
  rep h [.G 1] ++ [.E 25] ++ coreItemsB h
end Lvm6.KB
namespace Lvm6.QK
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.K
open Lvm6 (Item rep rnd)
structure TreeOutC where
  δ : List Cell
  ρ : List C2
  dd : List C2
  u : C2
  pt : List C2
  s : List C2
def TreeRep (M : Mem) (o : TreeOutC) (out : Lvm6.K.TreeOut) : Prop :=
  o.δ.map (kv M) = out.δ ∧ o.ρ.map (ev2 M) = out.ρ ∧ o.dd.map (ev2 M) = out.dd ∧
    ev2 M o.u = out.u ∧ o.pt.map (ev2 M) = out.en.pt ∧ o.s.map (ev2 M) = out.en.s
structure SpOutC where
  r : List C2
  v : List C2
  ϱm : List C2
  cout : C2
  pt : List C2
  s : List C2
def SpRep (M : Mem) (o : SpOutC) (out : SpOut) : Prop :=
  o.r.map (ev2 M) = out.1 ∧ o.v.map (ev2 M) = out.2.1 ∧ o.ϱm.map (ev2 M) = out.2.2.1.ϱm ∧
    ev2 M o.cout = out.2.2.1.cout ∧ o.pt.map (ev2 M) = out.2.2.2.pt ∧ o.s.map (ev2 M) = out.2.2.2.s
structure LinkOutC where
  kchal : List C2
  shift : List C2
  final : C2
  vals : List C2
def TreeHarStmt (G : ℕ → ℕ → Cell → BM TreeOutC) : Prop :=
  ∀ κ, 5 ≤ κ → ∀ (a : ℕ) (gate : Cell),
    Har gate (G κ a gate) (treeProg κ) (layItems (treeItems κ) a) TreeRep
end Lvm6.QK
end ScopeLvm6QKStmt
section ScopeLvm6VTwS
set_option autoImplicit false
namespace Lvm6.V
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word
def fE2Samples (g : ℕ) : ℕ → VF (List FE2)
  | 0 => VF.pure []
  | n + 1 => VF.bind (fE2Sample g) fun x => VF.bind (fE2Samples g n) fun xs => VF.pure (x :: xs)
theorem tw_e2Samples (g : ℕ) : ∀ n, TwinF (List.map FE2.toE2) (e2Samples g n) (fE2Samples g n)
  | 0 => tw_pure rfl
  | n + 1 => tw_bind (f := fun x => e2Samples g n >>= fun xs => pure (x :: xs)) (tw_e2Sample g) fun x =>
      tw_bind (tw_e2Samples g n) fun xs => tw_pure rfl
def coreD (r : HeadOutF × EndOutF) : Lvm6.K.HeadOut × Lvm6.K.EndOut := (r.1.dec, r.2.dec)
def spD (r : List FE2 × List FE2 × (HeadOutF × EndOutF)) : Lvm6.K.SpOut :=
  (r.1.map FE2.toE2, r.2.1.map FE2.toE2, coreD r.2.2)
end Lvm6.V
end ScopeLvm6VTwS
section ScopeLvm6PhBTyWire
set_option autoImplicit false
namespace Lvm6.PhB
open Lvm (FE2 FK)
open Lvm.Loop Lvm.Typed Lvm.E2V Lvm.E2T LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open Lvm6.Ty (gGamma gWire wBatchE wGE wBatchE_eq wGE_eq kE inOE colE colE_sum mleXE mleYE
  sum_slot_collapseE sum_k_collapseE sum_pos_collapseE sum_sel_filterE polyLEF_listSumE polyLEF_mleYE gamma_escapeE
  entsE entsE_fit selBitsE)
open Lvm6.Q2 (entsTwo copyB)
open Finset
open scoped ENNReal
section ES
variable (es : List EntT) (xv : ℕ)
def cE (e : EntT) : E2 := FE2.toE2 e.c
def valsES (zw : ℕ → E2) (rx : List E2) (k : ℕ) : E2 :=
  (es.map fun e ↦ if inOE k e.o then eqAtF rx e.x * (cE e * zw e.y) else 0).sum
def vals3ES (zw : ℕ → E2) (rx : List E2) : List E2 := [valsES es zw rx 0, valsES es zw rx 1, valsES es zw rx 2]
def matMleES (o : ℕ) (rxy : List E2) : E2 :=
  ((es.filter fun e ↦ e.o == o).map fun e ↦ cE e * eqAtF rxy (e.x + 2 ^ xv * e.y)).sum
def wireMES (γ : E2) (rx pt : List E2) : E2 :=
  (es.map fun e ↦ γ ^ kE e.o * (cE e * eqAtF (rx ++ pt) (e.x + 2 ^ xv * e.y))).sum
def wireGES (zw : ℕ → E2) (γ : E2) (rx pt : List E2) : E2 := wireMES es xv γ rx pt * mleYE pt zw
theorem polyLEF_wireGES (zw : ℕ → E2) (γ : E2) (rx pre post : List E2) :
    PolyLEF 2 fun x ↦ wireGES es xv zw γ rx (pre ++ x :: post) := by
  refine PolyLEF.mul ?_ (polyLEF_mleYE pre post zw)
  refine polyLEF_listSumE 1 _ _ fun e _ ↦ PolyLEF.const_mul (PolyLEF.const_mul ?_ _) _
  have := polyLEF_eqAtF (rx ++ pre) post (e.x + 2 ^ xv * e.y)
  simpa only [List.append_assoc] using this
theorem wire_nil_ES (zw : ℕ → E2) (γ : E2) (n : ℕ)
    (hfit : ∀ e ∈ es, e.o < 4 ∧ e.x < 2 ^ xv ∧ e.y < 2 ^ n) {rx : List E2} (hrx : rx.length = xv) :
    tCubeSumF n (wireGES es xv zw γ rx) [] = wBatchE γ (vals3ES es zw rx) := by
  have hy : ∀ e ∈ es, e.y < 2 ^ n := fun e he ↦ (hfit e he).2.2
  have hb : wBatchE γ (vals3ES es zw rx) =
      (es.map fun e ↦ γ ^ kE e.o * (eqAtF rx e.x * (cE e * zw e.y))).sum := by
    rw [wBatchE_eq, ← sum_k_collapseE es (fun e he ↦ (hfit e he).1) γ]
    simp [vals3ES, valsES, Finset.sum_range_succ]
  rw [tCubeSumF_nil, hb]
  have hpt : ∀ u < 2 ^ n, ∀ e ∈ es,
      eqAtF (rx ++ bitsF u n) (e.x + 2 ^ xv * e.y) = eqAtF rx e.x * (if e.y = u then 1 else 0) :=
    fun u hu e he ↦ by
      have hx := (hfit e he).2.1
      rw [eqAtF_append, eqAtF_mod rx, hrx, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx,
        Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hx, zero_add, eqAtF_bitsF_lt hu (hy e he)]
  have hmle : ∀ u < 2 ^ n, mleYE (bitsF u n) zw = zw u := fun u hu ↦ by
    rw [mleYE, bitsF_length]
    exact sum_eqAtF_bitsF hu _
  have hu : ∀ u ∈ range (2 ^ n), wireGES es xv zw γ rx (bitsF u n) =
      (es.map fun e ↦ if e.y = u then γ ^ kE e.o * (eqAtF rx e.x * (cE e * zw e.y)) else 0).sum := fun u hu ↦ by
    have hu' := Finset.mem_range.mp hu
    rw [wireGES, wireMES, hmle u hu', ← List.sum_map_mul_right]
    refine congrArg List.sum (List.map_congr_left fun e he ↦ ?_)
    rw [hpt u hu' e he]
    split_ifs with h
    · rw [h]; ring
    · ring
  rw [Finset.sum_congr rfl hu]
  exact sum_pos_collapseE es EntT.y (2 ^ n) hy _
theorem wireMES_vs (hes : ∀ e ∈ es, e.o < 4) (γ : E2) (rx ry vs : List E2)
    (hV : ∀ o < 4, vs.getD o 0 = matMleES es xv o (rx ++ ry)) : wireMES es xv γ rx ry = wGE γ vs := by
  rw [wGE_eq, Finset.sum_congr rfl fun o ho ↦ by
    rw [hV o (by simpa [selBitsE] using Finset.mem_range.mp ho)]]
  simp only [matMleES]
  rw [sum_sel_filterE (fun o ↦ γ ^ kE o) _ _ hes]
  rfl
end ES
def z2 (zz : ℕ → ℕ → FK) (y : ℕ) : FK := zz (y / 2 ^ yVars) (y % 2 ^ yVars)
theorem entsTwo_fit (Q0 : Program) (lay0 : Lay) (Q1 : Program) (lay1 : Lay)
    (h0 : lay0.Ok Q0) (h1 : lay1.Ok Q1) :
    ∀ e ∈ entsTwo (entsE Q0 lay0) (entsE Q1 lay1), e.o < 4 ∧ e.x < 2 ^ xVars2 ∧ e.y < 2 ^ (yVars + 1) := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · have := entsE_fit Q0 lay0 h0 e he
    refine ⟨this.1, ?_, ?_⟩
    · have := this.2.1; rw [xVars2, pow_succ]; omega
    · have := this.2.2; rw [pow_succ]; omega
  · obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    have := entsE_fit Q1 lay1 h1 e₀ he₀
    refine ⟨this.1, ?_, ?_⟩
    · have hx := this.2.1
      show e₀.x + 2 ^ xVars < 2 ^ (xVars + 1)
      exact lt_of_lt_of_eq (Nat.add_lt_add_right hx _) (by rw [← mul_two, ← pow_succ])
    · have hy := this.2.2
      show e₀.y + 2 ^ yVars < 2 ^ (yVars + 1)
      exact lt_of_lt_of_eq (Nat.add_lt_add_right hy _) (by rw [← mul_two, ← pow_succ])
theorem valsES_Two (Q0 : Program) (lay0 : Lay) (Q1 : Program) (lay1 : Lay)
    (h0 : lay0.Ok Q0) (h1 : lay1.Ok Q1) (zz : ℕ → ℕ → FK) {k : ℕ} (hk : k < 3)
    (rx : List E2) (hrx : rx.length = xVars2) :
    valsES (entsTwo (entsE Q0 lay0) (entsE Q1 lay1)) (Ty.zwE (z2 zz)) rx k = mleXE rx (colQ2 Q0 lay0 Q1 lay1 zz k) := by
  have hfit0 := entsE_fit Q0 lay0 h0
  have hfit1 := entsE_fit Q1 lay1 h1
  have hp : 0 < 2 ^ yVars := Nat.two_pow_pos _
  have hpx : 0 < 2 ^ xVars := Nat.two_pow_pos _
  have hR : mleXE rx (colQ2 Q0 lay0 Q1 lay1 zz k) =
      (∑ x ∈ range (2 ^ xVars), eqAtF rx x * colE Q0 lay0 (zz 0) k x) +
        ∑ x ∈ range (2 ^ xVars), eqAtF rx (x + 2 ^ xVars) * colE Q1 lay1 (zz 1) k x := by
    rw [mleXE, hrx, xVars2, pow_succ, mul_two, Finset.sum_range_add]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun x hx ↦ ?_) (Finset.sum_congr rfl fun x hx ↦ ?_)
    · have hx' := Finset.mem_range.mp hx
      rw [colQ2, Nat.div_eq_of_lt hx', Nat.mod_eq_of_lt hx']; rfl
    · have hx' := Finset.mem_range.mp hx
      rw [colQ2, add_comm (2 ^ xVars) x, Nat.add_div_right _ hpx, Nat.div_eq_of_lt hx', zero_add,
        Nat.add_mod_right, Nat.mod_eq_of_lt hx']; rfl
  have hcol0 : ∀ w : ℕ → E2, ∑ x ∈ range (2 ^ xVars), w x * colE Q0 lay0 (zz 0) k x =
      ((entsE Q0 lay0).map fun e ↦ if inOE k e.o then w e.x * (cE e * Ty.zwE (zz 0) e.y) else 0).sum := fun w ↦ by
    rw [← sum_slot_collapseE (entsE Q0 lay0) (2 ^ xVars) (fun e he ↦ (hfit0 e he).2.1) (fun e ↦ inOE k e.o) w]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [colE_sum Q0 lay0 (zz 0) hk x]; rfl
  have hcol1 : ∀ w : ℕ → E2, ∑ x ∈ range (2 ^ xVars), w x * colE Q1 lay1 (zz 1) k x =
      ((entsE Q1 lay1).map fun e ↦ if inOE k e.o then w e.x * (cE e * Ty.zwE (zz 1) e.y) else 0).sum := fun w ↦ by
    rw [← sum_slot_collapseE (entsE Q1 lay1) (2 ^ xVars) (fun e he ↦ (hfit1 e he).2.1) (fun e ↦ inOE k e.o) w]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [colE_sum Q1 lay1 (zz 1) hk x]; rfl
  rw [hR, hcol0 (fun x ↦ eqAtF rx x), hcol1 (fun x ↦ eqAtF rx (x + 2 ^ xVars))]
  unfold valsES entsTwo
  rw [List.map_append, List.sum_append, List.map_map]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine congrArg List.sum (List.map_congr_left fun e he ↦ ?_)
    have hy := (hfit0 e he).2.2
    simp only [Ty.zwE, z2, Nat.div_eq_of_lt hy, Nat.mod_eq_of_lt hy]
  · refine congrArg List.sum (List.map_congr_left fun e he ↦ ?_)
    have hy := (hfit1 e he).2.2
    simp only [Function.comp_apply, copyB, cE, Ty.zwE, z2]
    rw [Nat.add_div_right _ hp, Nat.div_eq_of_lt hy, zero_add, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
    try rfl
theorem vals3ES_Two (Q0 : Program) (lay0 : Lay) (Q1 : Program) (lay1 : Lay)
    (h0 : lay0.Ok Q0) (h1 : lay1.Ok Q1) (zz : ℕ → ℕ → FK) (rx : List E2)
    (hrx : rx.length = xVars2) :
    vals3ES (entsTwo (entsE Q0 lay0) (entsE Q1 lay1)) (Ty.zwE (z2 zz)) rx = vals3Q2 Q0 lay0 Q1 lay1 zz rx := by
  simp only [vals3ES, vals3Q2, valsES_Two Q0 lay0 Q1 lay1 h0 h1 zz (by norm_num : 0 < 3) rx hrx,
    valsES_Two Q0 lay0 Q1 lay1 h0 h1 zz (by norm_num : 1 < 3) rx hrx,
    valsES_Two Q0 lay0 Q1 lay1 h0 h1 zz (by norm_num : 2 < 3) rx hrx]
section Phase
variable {β : Type} [Finite β] {C : List Ev → Set β} {L₀ : ℕ} {εmax T : ℝ≥0∞}
variable (Q0 : Program) (lay0 : Lay) (Q1 : Program) (lay1 : Lay) (zq : β → ℕ → ℕ → FK) (R : β → Prop)
def WireEndQ2 (γ : E2) (rx ry : List E2) (e : E2) (q : β) : Prop :=
  e = wireGES (entsTwo (entsE Q0 lay0) (entsE Q1 lay1)) xVars2 (Ty.zwE (z2 (zq q))) γ rx ry
end Phase
end Lvm6.PhB
end ScopeLvm6PhBTyWire
section ScopeLvm6AsmProg
set_option autoImplicit false
namespace Lvm6
open RecursionFast LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Lvm.E2V
open LeanVM.Protocol.EndToEnd.Front (Doomed)
inductive Op
  | rd
  | smp
  | cap (ht w : ℕ)
  | opn (i : ℕ)
  deriving DecidableEq
def PO : V.Prims (List Op) where
  skip := []
  seq := (· ++ ·)
  rd _ := [.rd]
  draw _ _ := [.smp]
  cap ht w := [.cap ht w]
  reset := []
  opn i := [.opn i]
def opsOf (L : List V.Lev) (s : List V.Item) : List Op := PO.walk L s
theorem opsOf_append (L : List V.Lev) (s t : List V.Item) :
    opsOf L (s ++ t) = opsOf L s ++ opsOf L t := by
  induction s with
  | nil => rfl
  | cons it s ih =>
    show PO.item L it ++ opsOf L (s ++ t) = (PO.item L it ++ opsOf L s) ++ opsOf L t
    rw [ih, List.append_assoc]
theorem po_rep (o : Op) : ∀ m, PO.rep [o] m = List.replicate m o
  | 0 => rfl
  | m + 1 => by
    show [o] ++ PO.rep [o] m = o :: List.replicate m o
    rw [po_rep o m]; rfl
theorem po_rep_draw (c : ℕ → Bool) (u : List ℕ → ℕ → List ℕ) (m : ℕ) :
    PO.rep (PO.draw c u) m = List.replicate m .smp := po_rep .smp m
theorem po_rep_rd (w m : ℕ) : PO.rep (PO.rd w) m = List.replicate m .rd := po_rep .rd m
def Follows {α : Type} : VerifierProgram α → List Op → Prop
  | .ret _, os => os = []
  | .fail, _ => True
  | .grind _ _, _ => False
  | .read k, os => os.head? = some .rd ∧ ∀ x, Follows (k x) os.tail
  | .sample k, os => os.head? = some .smp ∧ ∀ c, Follows (k c) os.tail
  | .commit ht w k, os => os.head? = some (.cap ht w) ∧ Follows k os.tail
  | .query i _ k, os => os.head? = some (.opn i) ∧ ∀ r, Follows (k r) os.tail
section Follows
variable {α β : Type}
end Follows
structure Phases where
  commit : Shape → VerifierProgram StackClaim6
  tree : Shape → Hdr → VerifierProgram TreeOut
  sponge : Shape → Hdr → VerifierProgram TreeOut
  typed : Shape → Hdr → VerifierProgram (List StackClaim6)
  ring : Shape → List SliceClaim → List StackClaim6 → VerifierProgram StackClaim6
  whir : Shape → StackClaim6 → VerifierProgram Bool
variable (Φ : Phases)
end Lvm6
end ScopeLvm6AsmProg
section ScopeLvm6QKRun
set_option autoImplicit false
namespace Lvm6.QK
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Lvm Lvm.Loop Lvm.Loop.Build Lvm.Q2 Lvm.Har Lvm.E2V Lvm6.K
open Lvm6 (Item rep rnd)
theorem layItems_append : ∀ (l₁ l₂ : List Item) (a : ℕ),
    layItems (l₁ ++ l₂) a = layItems l₁ a ++ layItems l₂ (layEnd l₁ a)
  | [], _, _ => rfl
  | it :: its, l₂, a => by
    cases it <;> simp only [List.cons_append, layItems, layEnd, layItems_append its l₂,
      List.append_assoc]
theorem layEnd_append : ∀ (l₁ l₂ : List Item) (a : ℕ),
    layEnd (l₁ ++ l₂) a = layEnd l₂ (layEnd l₁ a)
  | [], _, _ => rfl
  | it :: its, l₂, a => by cases it <;> simp only [List.cons_append, layEnd, layEnd_append its l₂]
theorem evMatch_append {M : Mem} : ∀ {l₁ l₂ : List LEv} {evs : List Ev},
    EvMatch M (l₁ ++ l₂) evs → ∃ e₁ e₂, evs = e₁ ++ e₂ ∧ EvMatch M l₁ e₁ ∧ EvMatch M l₂ e₂
  | [], _, evs, h => ⟨[], evs, rfl, List.Forall₂.nil, h⟩
  | x :: l₁, l₂, evs, h => by
    cases h with
    | cons hx hr =>
      obtain ⟨e₁, e₂, rfl, h1, h2⟩ := evMatch_append hr
      exact ⟨_ :: e₁, e₂, rfl, List.Forall₂.cons hx h1, h2⟩
theorem powLay_append {M : Mem} {l₁ l₂ : List LEv} (h : PowLay M (l₁ ++ l₂)) :
    PowLay M l₁ ∧ PowLay M l₂ :=
  ⟨fun a g hm ↦ h a g (List.mem_append_left _ hm), fun a g hm ↦ h a g (List.mem_append_right _ hm)⟩
theorem ev2_ld2 (M : Mem) (a : ℕ) : ev2 M (ld2 a) = ⟨lk M a, lk M (a + 1)⟩ := rfl
def Runs {β : Type} (M : Mem) (lay : List LEv) (p : VerifierProgram β) (P : β → Prop) : Prop :=
  PowLay M lay → ∀ evs, EvMatch M lay evs → ∃ out, p.after evs = some (.ret out) ∧ P out
theorem har_iff {α β : Type} (gate : Cell) (g : BM α) (prog : VerifierProgram β) (lay : List LEv)
    (Rep : Mem → α → β → Prop) :
    Har gate g prog lay Rep ↔ ∀ c M, gate.val M = 1 → HsA c M g fun o ↦ Runs M lay prog (Rep M o) :=
  Iff.rfl
theorem runs_mono {β : Type} {M : Mem} {lay : List LEv} {p : VerifierProgram β} {P Q : β → Prop}
    (h : Runs M lay p P) (hPQ : ∀ b, P b → Q b) : Runs M lay p Q := fun hp evs he ↦ by
  obtain ⟨out, h1, h2⟩ := h hp evs he
  exact ⟨out, h1, hPQ _ h2⟩
theorem runs_pure {β : Type} {M : Mem} {b : β} {P : β → Prop} (h : P b) :
    Runs M [] (pure b : VerifierProgram β) P := fun _ evs he ↦ by
  cases he
  exact ⟨b, rfl, h⟩
theorem runs_bind {β γ : Type} {M : Mem} {l₁ l₂ : List LEv} {p : VerifierProgram β}
    {f : β → VerifierProgram γ} {P : β → Prop} {Q : γ → Prop} (hp : Runs M l₁ p P)
    (hf : ∀ b, P b → Runs M l₂ (f b) Q) : Runs M (l₁ ++ l₂) (p >>= f) Q := fun hpw evs he ↦ by
  obtain ⟨hw1, hw2⟩ := powLay_append hpw
  obtain ⟨e₁, e₂, rfl, h1, h2⟩ := evMatch_append he
  obtain ⟨b, hb, hPb⟩ := hp hw1 e₁ h1
  obtain ⟨out, ho, hQ⟩ := hf b hPb hw2 e₂ h2
  refine ⟨out, ?_, hQ⟩
  show (p.bind f).after (e₁ ++ e₂) = _
  rw [VerifierProgram.after_bind_append f hb e₂, ho]
theorem runs_bind' {β γ : Type} {M : Mem} {l₁ l₂ l : List LEv} {p : VerifierProgram β}
    {f : β → VerifierProgram γ} {P : β → Prop} {Q : γ → Prop} (hl : l = l₁ ++ l₂)
    (hp : Runs M l₁ p P) (hf : ∀ b, P b → Runs M l₂ (f b) Q) : Runs M l (p >>= f) Q :=
  hl ▸ runs_bind hp hf
theorem runs_require {M : Mem} {c : Prop} [Decidable c] (hc : c) :
    Runs M [] (VerifierProgram.require c) fun _ ↦ True :=
  fun _ evs he ↦ by
    cases he
    exact ⟨(), by simp [VerifierProgram.require, hc, VerifierProgram.after], trivial⟩
theorem runs_e2Read (M : Mem) (a : ℕ) : Runs M [.e a] e2Read (· = ev2 M (ld2 a)) := fun _ evs he ↦ by
  cases he with
  | cons hx hr =>
    cases hr
    rename_i ev
    cases ev with
    | read x => exact ⟨e2OfE x, rfl, hx⟩
    | _ => exact absurd hx (by simp [EvM])
theorem runs_kRead (M : Mem) (a : ℕ) : Runs M [.k a] kRead (· = lk M a) := fun _ evs he ↦ by
  cases he with
  | cons hx hr =>
    cases hr
    rename_i ev
    cases ev with
    | read x => exact ⟨x.limb 0, rfl, hx⟩
    | _ => exact absurd hx (by simp [EvM])
theorem runs_dDraw (M : Mem) (a : ℕ) : Runs M [.d a 0] dDraw (· = ev2 M (ld2 a)) := fun _ evs he ↦ by
  cases he with
  | cons hx hr =>
    cases hr
    rename_i ev
    cases ev with
    | sample x =>
      refine ⟨e2OfE x, rfl, ?_⟩
      obtain ⟨h0, h1, -⟩ := hx
      rw [ev2_ld2, e2OfE, h0, h1]
    | _ => exact absurd hx (by simp [EvM])
theorem runs_e2Sample (M : Mem) {g : ℕ} (hg : g ≤ 64) (a : ℕ) :
    Runs M [.k a, .d (a + 1) g] (e2Sample g) (· = ev2 M (ld2 (a + 1))) := fun hpw evs he ↦ by
  cases he with
  | cons hx hr =>
    cases hr with
    | cons hy hr' =>
      cases hr'
      rename_i e1 e2
      cases e1 with
      | read n =>
        cases e2 with
        | sample x =>
          obtain ⟨h0, h1, h2⟩ := hy
          have hp : powOK g x := by
            rw [powOK_iff_lane2 hg, h2]
            exact hpw (a + 1) g (by simp)
          refine ⟨e2OfE x, ?_, by rw [ev2_ld2, e2OfE, h0, h1]⟩
          simp [e2Sample, VerifierProgram.after, VerifierProgram.readScalar,
            VerifierProgram.sampleChallenge, VerifierProgram.require, hp, bind,
            VerifierProgram.bind, pure]
        | _ => exact absurd hy (by simp [EvM])
      | _ => exact absurd hx (by simp [EvM])
def scal (M : Mem) (a n : ℕ) : List E2 := (List.range n).map fun i ↦ ev2 M (ld2 (a + 2 * i))
def words (M : Mem) (a n : ℕ) : List K := (List.range n).map fun i ↦ lk M (a + i)
def draws (M : Mem) (a n : ℕ) : List E2 := (List.range n).map fun i ↦ ev2 M (ld2 (a + 9 * i))
theorem scal_succ (M : Mem) (a n : ℕ) : scal M a (n + 1) = ev2 M (ld2 a) :: scal M (a + 2) n := by
  simp only [scal, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  exact List.map_congr_left fun i _ ↦ by simp only [Function.comp_apply, Nat.succ_eq_add_one]; congr 2; omega
theorem words_succ (M : Mem) (a n : ℕ) : words M a (n + 1) = lk M a :: words M (a + 1) n := by
  simp only [words, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  exact List.map_congr_left fun i _ ↦ by simp only [Function.comp_apply, Nat.succ_eq_add_one]; congr 1; omega
theorem draws_succ (M : Mem) (a n : ℕ) : draws M a (n + 1) = ev2 M (ld2 a) :: draws M (a + 9) n := by
  simp only [draws, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  exact List.map_congr_left fun i _ ↦ by simp only [Function.comp_apply, Nat.succ_eq_add_one]; congr 2; omega
theorem layE_succ (a n : ℕ) : (List.range (n + 1)).map (fun i ↦ LEv.e (a + 2 * i)) =
    LEv.e a :: (List.range n).map (fun i ↦ LEv.e (a + 2 + 2 * i)) := by
  simp only [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  exact List.map_congr_left fun i _ ↦ by simp only [Function.comp_apply]; congr 1; omega
theorem layK_succ (a n : ℕ) : (List.range (n + 1)).map (fun i ↦ LEv.k (a + i)) =
    LEv.k a :: (List.range n).map (fun i ↦ LEv.k (a + 1 + i)) := by
  simp only [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  exact List.map_congr_left fun i _ ↦ by simp only [Function.comp_apply]; congr 1; omega
theorem layD_succ (a n : ℕ) : (List.range (n + 1)).map (fun i ↦ LEv.d (a + 9 * i) 0) =
    LEv.d a 0 :: (List.range n).map (fun i ↦ LEv.d (a + 9 + 9 * i) 0) := by
  simp only [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  exact List.map_congr_left fun i _ ↦ by simp only [Function.comp_apply]; congr 1; omega
theorem runs_e2Reads (M : Mem) : ∀ (n a : ℕ),
    Runs M ((List.range n).map fun i ↦ LEv.e (a + 2 * i)) (e2Reads n) (· = scal M a n)
  | 0, a => runs_pure rfl
  | n + 1, a => by
    rw [layE_succ]
    refine runs_bind' (l₁ := [_]) rfl (runs_e2Read M a) fun x hx ↦ runs_bind' (l₂ := [])
      (List.append_nil _).symm (runs_e2Reads M n (a + 2)) fun xs hxs ↦ runs_pure ?_
    rw [scal_succ, hx, hxs]
theorem runs_kReads (M : Mem) : ∀ (n a : ℕ),
    Runs M ((List.range n).map fun i ↦ LEv.k (a + i)) (kReads n) (· = words M a n)
  | 0, a => runs_pure rfl
  | n + 1, a => by
    rw [layK_succ]
    refine runs_bind' (l₁ := [_]) rfl (runs_kRead M a) fun x hx ↦ runs_bind' (l₂ := [])
      (List.append_nil _).symm (runs_kReads M n (a + 1)) fun xs hxs ↦ runs_pure ?_
    rw [words_succ, hx, hxs]
theorem runs_dDraws (M : Mem) : ∀ (n a : ℕ),
    Runs M ((List.range n).map fun i ↦ LEv.d (a + 9 * i) 0) (dDraws n) (· = draws M a n)
  | 0, a => runs_pure rfl
  | n + 1, a => by
    rw [layD_succ]
    refine runs_bind' (l₁ := [_]) rfl (runs_dDraw M a) fun x hx ↦ runs_bind' (l₂ := [])
      (List.append_nil _).symm (runs_dDraws M n (a + 9)) fun xs hxs ↦ runs_pure ?_
    rw [draws_succ, hx, hxs]
theorem runs_gPoint (M : Mem) {g : ℕ} (hg : g ≤ 64) (n a : ℕ) :
    Runs M (layItems [.G g, .D n] a) (gPoint g n) (· = ev2 M (ld2 (a + 1)) :: draws M (a + 10) n) := by
  simp only [layItems, List.append_nil]
  exact runs_bind' (l₁ := [_, _]) rfl (runs_e2Sample M hg a) fun x hx ↦ runs_bind' (l₂ := [])
    (List.append_nil _).symm (runs_dDraws M n (a + 10)) fun xs hxs ↦ runs_pure (by rw [hx, hxs])
def gdraws (M : Mem) (a n : ℕ) : List E2 := (List.range n).map fun i ↦ ev2 M (ld2 (a + 1 + 10 * i))
theorem gdraws_succ (M : Mem) (a n : ℕ) :
    gdraws M a (n + 1) = ev2 M (ld2 (a + 1)) :: gdraws M (a + 10) n := by
  simp only [gdraws, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  exact List.map_congr_left fun i _ ↦ by simp only [Function.comp_apply, Nat.succ_eq_add_one]; congr 2; omega
theorem runs_e2Samples (M : Mem) {g : ℕ} (hg : g ≤ 64) : ∀ (n a : ℕ),
    Runs M (layItems (rep n [.G g]) a) (e2Samples g n) (· = gdraws M a n)
  | 0, a => runs_pure rfl
  | n + 1, a => by
    rw [show rep (n + 1) [V.Item.G g] = [V.Item.G g] ++ rep n [V.Item.G g] from rfl, layItems_append]
    refine runs_bind' (l₁ := [_, _]) (by simp [layItems, layEnd]) (runs_e2Sample M hg a)
      fun x hx ↦ runs_bind' (l₂ := []) (List.append_nil _).symm (runs_e2Samples M hg n (a + 10))
        fun xs hxs ↦ runs_pure ?_
    rw [gdraws_succ, hx, hxs]
end Lvm6.QK
end ScopeLvm6QKRun
section ScopeLvm6WhirFollow
namespace Lvm6.Whir
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound Lvm.E2V
def roundOps : List Op := List.replicate 4 .rd ++ (.rd :: List.replicate 2 .smp)
end Lvm6.Whir
end ScopeLvm6WhirFollow
section ScopeLvm6WhirCommit
namespace Lvm6.Whir
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.AffineCombiner LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Verifier
  Lvm.E2V Finset
open scoped ENNReal
open Classical in
noncomputable def _root_.LeanVM.Protocol.Compile.Spec.traceAnd {α : Type} {p : VerifierProgram α} {Pre : List Ev → Prop}
    {Post : α → List Ev → Prop} {εmax L T : ℝ≥0∞} (S : Spec p Pre Post εmax L T)
    (R : α → List Ev → Prop)
    (hR : ∀ h₀ l a, Pre h₀ → p.Reach h₀ l → p.after l = some (.ret a) → R a (h₀ ++ l)) :
    Spec p Pre (fun a h ↦ Post a h ∧ R a h) εmax L T where
  D h₀ l := S.D h₀ l ∧ Pre h₀
  V h₀ l := if Pre h₀ then S.V h₀ l else 1
  le_one h₀ l := by split_ifs; exacts [S.le_one _ _, le_rfl]
  start_D h₀ hp := ⟨S.start_D h₀ hp, hp⟩
  start_V h₀ hp := by rw [if_pos hp]; exact S.start_V h₀ hp
  read x hr ha hD := ⟨S.read x hr ha hD.1, hD.2⟩
  grind hr ha hD := ⟨S.grind hr ha hD.1, hD.2⟩
  commit word hr ha hws hD := ⟨S.commit word hr ha hws hD.1, hD.2⟩
  sample {h₀ l k} hr ha := by
    by_cases hp : Pre h₀
    · simp only [if_pos hp]; exact S.sample hr ha
    · simp only [if_neg hp]; exact avg_le_one _ fun _ ↦ le_rfl
  query {h₀ l i ps k rows} hr ha hans := by
    by_cases hp : Pre h₀
    · simp only [if_pos hp]; exact S.query hr ha hans
    · simp only [if_neg hp]; exact le_rfl
  moveEnd {h₀ l q} hr ha hm hnD := by
    by_cases hp : Pre h₀
    · rw [if_pos hp]; exact S.moveEnd hr ha hm fun h ↦ hnD ⟨h, hp⟩
    · rw [if_neg hp]
  retEnd {h₀ l a} hr ha hnD := by
    by_cases hp : Pre h₀
    · rw [if_pos hp]; exact S.retEnd hr ha fun h ↦ hnD ⟨h, hp⟩
    · rw [if_neg hp]
  retDoom hr ha hD := by rw [if_pos hD.2]; exact S.retDoom hr ha hD.1
  post hr ha hD := ⟨S.post hr ha hD.1, hR _ _ _ hD.2 hr ha⟩
  bound hr hne hem hD := by rw [if_pos hD.2]; exact S.bound hr hne hem hD.1
section Runs
variable {α β : Type}
theorem after_ret_eq {a : α} {l : List Ev} {q : VerifierProgram α}
    (h : (VerifierProgram.ret a).after l = some q) : l = [] ∧ q = .ret a := by
  cases l with
  | nil => simp [VerifierProgram.after] at h; exact ⟨rfl, h.symm⟩
  | cons e es => cases e <;> simp [VerifierProgram.after] at h
theorem bind_ret_eq {p : VerifierProgram α} {f : α → VerifierProgram β} {b : β}
    (h : p.bind f = .ret b) : ∃ a, p = .ret a ∧ f a = .ret b := by
  cases p <;> simp_all [VerifierProgram.bind]
theorem after_bind_ret {p : VerifierProgram α} {f : α → VerifierProgram β} {l : List Ev} {b : β}
    (h : (p.bind f).after l = some (.ret b)) :
    ∃ a l₁ l₂, l = l₁ ++ l₂ ∧ p.after l₁ = some (.ret a) ∧ (f a).after l₂ = some (.ret b) := by
  rcases VerifierProgram.after_bind_cases f h with ⟨q, hq, hr⟩ | ⟨a, l₁, l₂, hl, h1, _, h2⟩
  · obtain ⟨a, rfl, hfa⟩ := bind_ret_eq hr.symm
    exact ⟨a, l, [], by simp, hq, by simp [VerifierProgram.after, hfa]⟩
  · exact ⟨a, l₁, l₂, hl, h1, h2⟩
theorem readCommitment_run {ht w : ℕ} {l : List Ev} {a : Unit}
    (h : (VerifierProgram.readCommitment ht w).after l = some (.ret a)) :
    ∃ W, l = [Ev.commit ht w W] := by
  rcases l with _ | ⟨e, es⟩
  · simp [VerifierProgram.readCommitment, VerifierProgram.after] at h
  · cases e <;> simp [VerifierProgram.readCommitment, VerifierProgram.after] at h
    rename_i ht' w' W
    obtain ⟨⟨rfl, rfl⟩, h⟩ := h
    obtain ⟨rfl, -⟩ := after_ret_eq h
    exact ⟨W, rfl⟩
theorem e2Read_run {l : List Ev} {y : E2} (h : e2Read.after l = some (.ret y)) :
    ∃ x, l = [Ev.read x] ∧ y = e2OfE x := by
  rcases l with _ | ⟨e, es⟩
  · simp [e2Read, VerifierProgram.after, VerifierProgram.readScalar, VerifierProgram.bind] at h
  · cases e <;> simp [e2Read, VerifierProgram.after, VerifierProgram.readScalar,
      VerifierProgram.bind] at h
    rename_i x
    obtain ⟨rfl, h2⟩ := after_ret_eq h
    exact ⟨x, rfl, (by simpa using h2.symm : e2OfE x = y).symm⟩
theorem drawN_run {γ : Type} {f : List E → VerifierProgram γ} {c : γ} :
    ∀ (n : ℕ) (l : List Ev), (drawN n f).after l = some (.ret c) →
      ∃ cs l', cs.length = n ∧ l = cs.map Ev.sample ++ l' ∧ (f cs).after l' = some (.ret c)
  | 0, l, h => ⟨[], l, rfl, rfl, h⟩
  | n + 1, l, h => by
    rcases l with _ | ⟨e, es⟩
    · simp [drawN, VerifierProgram.after] at h
    · cases e <;> simp [drawN, VerifierProgram.after] at h
      rename_i c₀
      obtain ⟨cs, l', hlen, rfl, hf⟩ := drawN_run (f := fun cs ↦ f (c₀ :: cs)) n es h
      exact ⟨c₀ :: cs, l', by simp [hlen], rfl, hf⟩
end Runs
theorem eqPt_ofFn {n : ℕ} (u v : Fin n → E2) :
    eqPt (List.ofFn u) (List.ofFn v) = ∏ i, (u i * v i + (1 + u i) * (1 + v i)) := by
  have : List.zipWith (fun r t ↦ r * t + (1 + r) * (1 + t)) (List.ofFn u) (List.ofFn v) =
      List.ofFn fun i ↦ u i * v i + (1 + u i) * (1 + v i) :=
    List.ext_getElem (by simp) fun i h1 h2 ↦ by simp
  rw [eqPt, this, List.prod_ofFn]
end Lvm6.Whir
end ScopeLvm6WhirCommit
section ScopeLvm6XBRunS
set_option autoImplicit false
namespace Lvm6.X
open RecursionFast Lvm Lvm.X Lvm.FS Lvm6.Whir
open LeanVM.Protocol.Compile (Ev VerifierProgram)
open LeanVM.Parameters (E E2 e2OfE)
theorem readF_run {l : List Ev} {y : E2} (h : (readF chalE2).after l = some (.ret y)) :
    ∃ x, l = [Ev.read x] ∧ y = e2OfE x := by
  rcases l with _ | ⟨e, es⟩
  · simp [readF, VerifierProgram.after, VerifierProgram.readScalar, VerifierProgram.bind] at h
  · cases e <;> simp [readF, VerifierProgram.after, VerifierProgram.readScalar, VerifierProgram.bind] at h
    rename_i x
    obtain ⟨rfl, h2⟩ := after_ret_eq h
    refine ⟨x, rfl, ?_⟩
    have h3 : VerifierProgram.ret (chalE2.rd x) = VerifierProgram.ret y := h2.symm
    exact (VerifierProgram.ret.inj h3).symm
theorem readFs_run : ∀ (n : ℕ) {l : List Ev} {ys : List E2}, (readFs chalE2 n).after l = some (.ret ys) →
    l.length = n ∧ ∀ k < n, ∃ x, l[k]? = some (Ev.read x) ∧ ys.getD k 0 = e2OfE x
  | 0, l, ys, h => by
    obtain ⟨rfl, -⟩ := after_ret_eq h
    exact ⟨rfl, fun k hk => absurd hk (by omega)⟩
  | n + 1, l, ys, h => by
    obtain ⟨y, l₁, l₂, rfl, h1, h2⟩ := after_bind_ret h
    obtain ⟨x, rfl, rfl⟩ := readF_run h1
    obtain ⟨ys', l₃, l₄, rfl, h3, h4⟩ := after_bind_ret h2
    obtain ⟨rfl, h5⟩ := after_ret_eq h4
    have h6 : ys = e2OfE x :: ys' := VerifierProgram.ret.inj h5
    subst h6
    obtain ⟨hl, hv⟩ := readFs_run n h3
    refine ⟨by simp [hl], fun k hk => ?_⟩
    cases k with
    | zero => exact ⟨x, by simp, rfl⟩
    | succ k =>
      obtain ⟨x', h7, h8⟩ := hv k (by omega)
      exact ⟨x', by simpa using h7, by simpa using h8⟩
theorem grpT_run {T k : ℕ} {l : List Ev} {ys : List E2} (h : (chalE2T.grpT T k).after l = some (.ret ys)) :
    ∃ (x c : E) (cs : List E), l = Ev.read x :: Ev.sample c :: cs.map Ev.sample ∧ cs.length = k ∧
      ys = e2OfE c :: cs.map e2OfE := by
  change (grp6P (powOKT T) k).after l = some (.ret ys) at h
  rcases l with _ | ⟨e, es⟩
  · simp [grp6P, VerifierProgram.after, VerifierProgram.readScalar, VerifierProgram.bind] at h
  · cases e <;> simp [grp6P, VerifierProgram.after, VerifierProgram.readScalar,
      VerifierProgram.bind] at h
    rename_i x
    rcases es with _ | ⟨e, es⟩
    · simp [draws6P, VerifierProgram.after] at h
    · cases e <;> simp [draws6P, VerifierProgram.after] at h
      rename_i c
      split at h
      · obtain ⟨cs, l', hlen, rfl, hf⟩ := drawN_run k es h
        obtain ⟨rfl, hr⟩ := after_ret_eq hf
        exact ⟨x, c, cs, by simp, hlen,
          (by simpa using hr.symm : e2OfE c :: cs.map e2OfE = ys).symm⟩
      · cases es <;> simp [VerifierProgram.after] at h
theorem roundPT_run {T : ℕ} {l : List Ev} {r : Rnd E2} (h : (roundPT chalE2T T).after l = some (.ret r)) :
    ∃ c c' : E, l[5]? = some (Ev.sample c) ∧ l[6]? = some (Ev.sample c') ∧ r.α = e2OfE c ∧ r.β = e2OfE c' := by
  obtain ⟨_, l₁, r₁, rfl, h1, hA⟩ := after_bind_ret h
  obtain ⟨_, rfl, -⟩ := readF_run h1
  obtain ⟨_, l₂, r₂, rfl, h2, hB⟩ := after_bind_ret hA
  obtain ⟨_, rfl, -⟩ := readF_run h2
  obtain ⟨_, l₃, r₃, rfl, h3, hC⟩ := after_bind_ret hB
  obtain ⟨_, rfl, -⟩ := readF_run h3
  obtain ⟨_, l₄, r₄, rfl, h4, hD⟩ := after_bind_ret hC
  obtain ⟨_, rfl, -⟩ := readF_run h4
  obtain ⟨v, l₅, r₅, rfl, h5, hE⟩ := after_bind_ret hD
  obtain ⟨x, c, cs, rfl, hlen, rfl⟩ := grpT_run h5
  obtain ⟨rfl, h6⟩ := after_ret_eq hE
  match cs, hlen with
  | [c'], _ =>
    have h7 := (VerifierProgram.ret.inj h6).symm
    subst h7
    exact ⟨c, c', by simp, by simp, rfl, rfl⟩
end Lvm6.X
end ScopeLvm6XBRunS
end BroadPackedBundle0200
section BroadLvm6PhBTyCheck
set_option autoImplicit false
namespace Lvm6.PhB
open Lvm (FE2 FK)
open Lvm.Loop Lvm.Typed Lvm.E2V LeanVM.Parameters
open Lvm6.Ty (mleYE wGE matMleE entsE entsE_fit)
open Lvm6.Q2 (entsTwo copyB fac0 fac1 eq_fac0 eq_fac1 eqAtF_split2)
open Finset
theorem eqAtF_copyXY (rx ry : List E2) (tx ty : E2) (hrx : rx.length = xVars) (hry : ry.length = yVars)
    {x y : ℕ} (hx : x < 2 ^ xVars) (hy : y < 2 ^ yVars) (b : ℕ) (hb : b < 2) :
    eqAtF (rx ++ [tx] ++ (ry ++ [ty])) (x + 2 ^ xVars * b + 2 ^ xVars2 * (y + 2 ^ yVars * b)) =
      eqAtF (rx ++ ry) (x + 2 ^ xVars * y) * (eqAtF [tx] b * eqAtF [ty] b) := by
  have hx' : x < 2 ^ rx.length := by rw [hrx]; exact hx
  have e1 : x + 2 ^ xVars * b + 2 ^ xVars2 * (y + 2 ^ yVars * b) =
      x + 2 ^ rx.length * (b + 2 ^ [tx].length * (y + 2 ^ ry.length * b)) := by
    rw [hrx, hry, xVars2, pow_succ]; simp only [List.length_singleton]; ring
  rw [e1, List.append_assoc, eqAtF_split2 _ _ hx', eqAtF_split2 [tx] _ (by simpa using hb),
    eqAtF_split2 ry _ (by rw [hry]; exact hy), ← hrx, eqAtF_split2 _ _ hx']
  ring
theorem matMleES_Two (Q0 : Program) (lay0 : Lay) (Q1 : Program) (lay1 : Lay)
    (h0 : lay0.Ok Q0) (h1 : lay1.Ok Q1) (o : ℕ) (rx ry : List E2) (tx ty : E2)
    (hrx : rx.length = xVars) (hry : ry.length = yVars) :
    matMleES (entsTwo (entsE Q0 lay0) (entsE Q1 lay1)) xVars2 o (rx ++ [tx] ++ (ry ++ [ty])) =
      fac0 tx ty * matMleE Q0 lay0 o (rx ++ ry) + fac1 tx ty * matMleE Q1 lay1 o (rx ++ ry) := by
  have hfit0 := entsE_fit Q0 lay0 h0
  have hfit1 := entsE_fit Q1 lay1 h1
  unfold matMleES matMleE entsTwo
  rw [List.filter_append, List.map_append, List.sum_append, ← eq_fac0, ← eq_fac1,
    ← List.sum_map_mul_left, ← List.sum_map_mul_left]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine congrArg List.sum (List.map_congr_left fun e he ↦ ?_)
    have hf := hfit0 e (List.mem_filter.mp he).1
    have h := eqAtF_copyXY rx ry tx ty hrx hry hf.2.1 hf.2.2 0 (by norm_num)
    simp only [mul_zero, add_zero] at h
    rw [h, cE]; ring
  · rw [List.filter_map, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun e he ↦ ?_)
    have hf := hfit1 e (List.mem_filter.mp he).1
    have h := eqAtF_copyXY rx ry tx ty hrx hry hf.2.1 hf.2.2 1 (by norm_num)
    simp only [mul_one] at h
    simp only [Function.comp_apply, copyB, cE]
    rw [h]; ring
theorem mleYE_Q2 (zz : ℕ → ℕ → FK) (ry : List E2) (ty : E2) (hry : ry.length = yVars) :
    mleYE (ry ++ [ty]) (Ty.zwE (z2 zz)) =
      eqAtF [ty] 0 * mleYE ry (Ty.zwE (zz 0)) + eqAtF [ty] 1 * mleYE ry (Ty.zwE (zz 1)) := by
  have hp : 0 < 2 ^ yVars := Nat.two_pow_pos _
  unfold mleYE
  rw [List.length_append, List.length_singleton, hry, pow_succ, mul_two, Finset.sum_range_add,
    Finset.mul_sum, Finset.mul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun y hy ↦ ?_) (Finset.sum_congr rfl fun y hy ↦ ?_)
  · have hy' := Finset.mem_range.mp hy
    have h := eqAtF_split2 ry [ty] (by rw [hry]; exact hy') 0
    rw [mul_zero, add_zero] at h
    rw [h]
    simp only [Ty.zwE, z2, Nat.div_eq_of_lt hy', Nat.mod_eq_of_lt hy']
    ring
  · have hy' := Finset.mem_range.mp hy
    have h := eqAtF_split2 ry [ty] (by rw [hry]; exact hy') 1
    rw [mul_one, hry] at h
    rw [add_comm (2 ^ yVars) y, h]
    simp only [Ty.zwE, z2]
    rw [Nat.add_div_right _ hp, Nat.div_eq_of_lt hy', zero_add, Nat.add_mod_right, Nat.mod_eq_of_lt hy']
    ring
def phiG4E (Q : Program) (lay : Lay) (γ : E2) (rxy : List E2) : E2 :=
  Ty.PhiQE Q lay ([0, 0] ++ rxy) + γ * Ty.PhiQE Q lay ([1, 0] ++ rxy) +
    (γ * γ) * (Ty.PhiQE Q lay ([0, 1] ++ rxy) + Ty.PhiQE Q lay ([1, 1] ++ rxy))
private theorem phiQE_sel (Q : Program) (lay : Lay) (rxy : List E2) (a0 a1 : E2) (w0 : ℕ) (hw0 : w0 < 4)
    (hw : ∀ w < 4, eqAtF [a0, a1] w = if w = w0 then 1 else 0) :
    Ty.PhiQE Q lay ([a0, a1] ++ rxy) = matMleE Q lay w0 rxy := by
  have hphi : Ty.PhiQE Q lay ([a0, a1] ++ rxy) =
      ∑ w ∈ range (2 ^ Ty.selBitsE), eqAtF [a0, a1] w * matMleE Q lay w rxy := by
    simp only [matMleE]
    rw [Ty.sum_sel_filterE (eqAtF [a0, a1]) _ _ (Ty.entsE_o Q lay), Ty.phiQE_eq_sum]
    refine congrArg List.sum (List.map_congr_left fun e he ↦ ?_)
    have ho := Ty.entsE_o Q lay e he
    rw [eqAtF_append, eqAtF_mod [a0, a1], List.length_cons, List.length_singleton, Lvm6.Ty.EntT.idxE,
      show (e.o + 4 * (e.x + 2 ^ xVars * e.y)) % 2 ^ (1 + 1) = e.o by omega,
      show (e.o + 4 * (e.x + 2 ^ xVars * e.y)) / 2 ^ (1 + 1) = e.x + 2 ^ xVars * e.y by omega]
    ring
  rw [hphi, show 2 ^ Ty.selBitsE = 4 from rfl, Finset.sum_eq_single w0]
  · rw [hw w0 hw0, if_pos rfl, one_mul]
  · intro w hwr hne
    rw [hw w (Finset.mem_range.mp hwr), if_neg hne, zero_mul]
  · intro h; exact absurd (Finset.mem_range.mpr hw0) h
theorem sum_matMleE_eq_phiG4E (Q : Program) (lay : Lay) (γ : E2) (rxy : List E2) :
    ∑ w ∈ range (2 ^ Ty.selBitsE), γ ^ Ty.kE w * matMleE Q lay w rxy = phiG4E Q lay γ rxy := by
  have h2e : (1 : E2) + 1 = 0 := by decide
  have h0 : Ty.PhiQE Q lay ([0, 0] ++ rxy) = matMleE Q lay 0 rxy :=
    phiQE_sel Q lay rxy 0 0 0 (by decide) fun w hw ↦ by interval_cases w <;> simp [eqAtF_succ, eqAtF_nil]
  have h1 : Ty.PhiQE Q lay ([1, 0] ++ rxy) = matMleE Q lay 1 rxy :=
    phiQE_sel Q lay rxy 1 0 1 (by decide) fun w hw ↦ by interval_cases w <;> simp [eqAtF_succ, eqAtF_nil, h2e]
  have h2 : Ty.PhiQE Q lay ([0, 1] ++ rxy) = matMleE Q lay 2 rxy :=
    phiQE_sel Q lay rxy 0 1 2 (by decide) fun w hw ↦ by interval_cases w <;> simp [eqAtF_succ, eqAtF_nil, h2e]
  have h3 : Ty.PhiQE Q lay ([1, 1] ++ rxy) = matMleE Q lay 3 rxy :=
    phiQE_sel Q lay rxy 1 1 3 (by decide) fun w hw ↦ by interval_cases w <;> simp [eqAtF_succ, eqAtF_nil, h2e]
  unfold phiG4E
  rw [h0, h1, h2, h3, show 2 ^ Ty.selBitsE = 4 from rfl]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Ty.kE]
  norm_num
  ring
theorem wireMES_Two_eq_phiG4E (Q0 : Program) (lay0 : Lay) (Q1 : Program) (lay1 : Lay)
    (h0 : lay0.Ok Q0) (h1 : lay1.Ok Q1) (γ : E2) (rx ry : List E2) (tx ty : E2)
    (hrx : rx.length = xVars) (hry : ry.length = yVars) :
    wireMES (entsTwo (entsE Q0 lay0) (entsE Q1 lay1)) xVars2 γ (rx ++ [tx]) (ry ++ [ty]) =
      fac0 tx ty * phiG4E Q0 lay0 γ (rx ++ ry) + fac1 tx ty * phiG4E Q1 lay1 γ (rx ++ ry) := by
  have hvs := wireMES_vs (entsTwo (entsE Q0 lay0) (entsE Q1 lay1)) xVars2
    (fun e he ↦ (entsTwo_fit Q0 lay0 Q1 lay1 h0 h1 e he).1) γ (rx ++ [tx]) (ry ++ [ty])
    ((List.range 4).map fun o ↦ matMleES (entsTwo (entsE Q0 lay0) (entsE Q1 lay1)) xVars2 o (rx ++ [tx] ++ (ry ++ [ty])))
    (fun o ho ↦ by simp [List.getD_eq_getElem?_getD, ho])
  rw [hvs, Ty.wGE_eq]
  rw [← sum_matMleE_eq_phiG4E Q0 lay0 γ (rx ++ ry), ← sum_matMleE_eq_phiG4E Q1 lay1 γ (rx ++ ry),
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  have hw' : w < 4 := by simpa [Ty.selBitsE] using Finset.mem_range.mp hw
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hw',
    Option.map_some, Option.getD_some, matMleES_Two Q0 lay0 Q1 lay1 h0 h1 w rx ry tx ty hrx hry]
  ring
end Lvm6.PhB
end BroadLvm6PhBTyCheck
