import LvmWiringKC
import PackedBundle0121Part1
import PackedBundle0136Part1
import LvmE2QFieldCorrect
import LvmBits
section BroadPackedBundle0138
section ScopeLvm6LayP
set_option autoImplicit false
namespace Lvm6.LayData
open Lvm Lvm.Loop Lvm.Typed Lvm6.LayI
structure BlkP where
  dims : List ℕ
  stK : ℕ
  stE : ℕ
  twK : ℕ
  twE : ℕ
  con : List Bool
  srcK : List (Option (List ℕ))
  srcE : List (Option (List ℕ))
  chK : List RChunk
  chE : List RChunk
  deriving DecidableEq, Repr, Inhabited
structure LayP where
  nInK : ℕ
  nInE : ℕ
  one : ℕ
  inp : List DReg
  dense : List DReg
  yregs : List YReg
  xs : List XChunk
  blocks : List BlkP
  auxBase : List ℕ
  deriving DecidableEq, Repr, Inhabited
def crOf (con : List Bool) : List (Option ℕ) :=
  (con.foldl (fun (acc : Array (Option ℕ) × ℕ) c ↦ if c then (acc.1.push (some acc.2), acc.2 + 1)
    else (acc.1.push none, acc.2)) (#[], 0)).1.toList
def srcOf (s : List (Option (List ℕ))) : List CSrc :=
  (s.foldl (fun (acc : Array CSrc × ℕ) o ↦ match o with
    | some t => (acc.1.push (.alias t), acc.2)
    | none => (acc.1.push (.slot acc.2), acc.2 + 1)) (#[], 0)).1.toList
def BlkP.toBLay (b : BlkP) : BLay :=
  ⟨b.dims, b.stK, b.stE, b.twK, b.twE, srcOf b.srcK, srcOf b.srcE, b.chK, b.chE, crOf b.con⟩
def layOfP (p : LayP) (aux : List ABlk) (cst : List (ℕ × List FK)) : Lay :=
  ⟨p.nInK, p.nInE, p.inp, p.dense, p.blocks.map BlkP.toBLay, aux, p.xs, p.one, p.yregs, cst⟩
def auxBaseArr (a : Array ℕ) (k : ℕ) : ℕ := a.getD k 0
abbrev R := StateT ℕ (Except String)
def rByte (bs : ByteArray) : R ℕ := do
  let i ← get
  if h : i < bs.size then
    set (i + 1)
    pure bs[i].toNat
  else throw "short"
def rNat (bs : ByteArray) : R ℕ := do
  let mut x : ℕ := 0
  let mut sh : ℕ := 1
  for _ in [0:76] do
    let b ← rByte bs
    if b < 128 then
      return x + sh * b
    x := x + sh * (b - 128)
    sh := sh * 128
  throw "varint"
def rList {α : Type} (f : R α) (bs : ByteArray) : R (List α) := do
  let n ← rNat bs
  let mut out : Array α := Array.mkEmpty n
  for _ in [0:n] do
    out := out.push (← f)
  return out.toList
def rBools (bs : ByteArray) : R (List Bool) := do
  let n ← rNat bs
  let i ← get
  let nb := (n + 7) / 8
  if i + nb ≤ bs.size then
    set (i + nb)
    pure ((List.range n).map fun k ↦ (bs.get! (i + k / 8) >>> (k % 8).toUInt8) &&& 1 == 1)
  else throw "short"
def tyOf : ℕ → Ty | 0 => .K | _ => .E
def srcOfCode : ℕ → YSrc
  | 0 => .com | 1 => .sflat | 2 => .pub | 3 => .sigma | 4 => .ks | 5 => .qlt | _ => .one
def rDReg (bs : ByteArray) : R DReg := do
  let ty ← rNat bs
  let lo ← rNat bs
  let n ← rNat bs
  let bases ← rList (rNat bs) bs
  let lanes ← rNat bs
  let lb ← rList (rNat bs) bs
  pure ⟨tyOf ty, lo, n, bases, lanes, lb⟩
def rYReg (bs : ByteArray) : R YReg := do
  let b ← rNat bs
  let l ← rNat bs
  let s ← rNat bs
  pure ⟨b, l, srcOfCode s⟩
def rX (bs : ByteArray) : R XChunk := do
  let blk ← rNat bs
  let l ← rNat bs
  let r0 ← rNat bs
  let n ← rNat bs
  let base ← rNat bs
  pure ⟨blk, l, r0, n, base⟩
def rR (bs : ByteArray) : R RChunk := do
  let s0 ← rNat bs
  let n ← rNat bs
  let b ← rList (rNat bs) bs
  pure ⟨s0, n, b⟩
def rDeltas (bs : ByteArray) : R (List ℕ) := do
  let n ← rNat bs
  let mut out : Array ℕ := Array.mkEmpty n
  let mut prev : ℕ := 0
  for _ in [0:n] do
    let z ← rNat bs
    let x := if z % 2 == 0 then prev + z / 2 else prev - (z + 1) / 2
    out := out.push x
    prev := x
  return out.toList
def rSrc (bs : ByteArray) : R (List (Option (List ℕ))) := do
  let m ← rBools bs
  let al := (← rList (rDeltas bs) bs).toArray
  let mut out : Array (Option (List ℕ)) := Array.mkEmpty m.length
  let mut k := 0
  for b in m do
    if b then
      out := out.push (some (al.getD k []))
      k := k + 1
    else out := out.push none
  if k != al.size then throw "LayP: alias count"
  return out.toList
def rBlk (bs : ByteArray) : R BlkP := do
  let dims ← rList (rNat bs) bs
  let stK ← rNat bs
  let stE ← rNat bs
  let twK ← rNat bs
  let twE ← rNat bs
  let con ← rBools bs
  let sk ← rSrc bs
  let se ← rSrc bs
  let chK ← rList (rR bs) bs
  let chE ← rList (rR bs) bs
  pure ⟨dims, stK, stE, twK, twE, con, sk, se, chK, chE⟩
def LayP.ofBytes (bs : ByteArray) : Except String LayP := do
  let (p, _) ← (do
    let tag ← rNat bs
    if tag != 1 then throw "LayP: format tag"
    let nInK ← rNat bs
    let nInE ← rNat bs
    let one ← rNat bs
    let inp ← rList (rDReg bs) bs
    let dense ← rList (rDReg bs) bs
    let yregs ← rList (rYReg bs) bs
    let xs ← rList (rX bs) bs
    let blocks ← rList (rBlk bs) bs
    let ab ← rList (rNat bs) bs
    pure (⟨nInK, nInE, one, inp, dense, yregs, xs, blocks, ab⟩ : LayP) : R LayP).run 0
  pure p
def nib (c : UInt8) : Option ℕ :=
  if 48 ≤ c && c ≤ 57 then some (c.toNat - 48) else if 97 ≤ c && c ≤ 102 then some (c.toNat - 87) else none
def ofHexGo (u : ByteArray) : ℕ → ℕ → ByteArray → Option ByteArray
  | 0, _, out => some out
  | fuel + 1, k, out =>
    match nib (u.get! k), nib (u.get! (k + 1)) with
    | some a, some b => ofHexGo u fuel (k + 2) (out.push (16 * a + b).toUInt8)
    | _, _ => none
def ofHexStr (s : String) : Option ByteArray :=
  let u := s.toUTF8
  if u.size % 2 != 0 then none else ofHexGo u (u.size / 2) 0 (ByteArray.emptyWithCapacity (u.size / 2))
def LayP.ofHex (s : String) : Option LayP :=
  match ofHexStr s with
  | some bs => match LayP.ofBytes bs with
    | .ok p => some p
    | .error _ => none
  | none => none
end Lvm6.LayData
end ScopeLvm6LayP
section ScopeLvmE2TWiring
section
set_option autoImplicit false
namespace Lvm.Typed
open Lvm.Loop
theorem tw_fk_ofNat (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : FK) = ((n % 2 : ℕ) : FK) := by
  rw [← CharP.cast_eq_mod FK 2 n]; rfl
theorem tw_fe_add_def (x y : FE) : x + y = ⟨x.c₀ + y.c₀, x.c₁ + y.c₁, x.c₂ + y.c₂⟩ := rfl
theorem tw_fe_mul_def (x y : FE) : x * y =
    ⟨x.c₀ * y.c₀ + (x.c₁ + x.c₂) * (y.c₁ + y.c₂) + x.c₁ * y.c₁ + x.c₂ * y.c₂,
      (x.c₀ + x.c₁) * (y.c₀ + y.c₁) + x.c₀ * y.c₀ + (x.c₁ + x.c₂) * (y.c₁ + y.c₂),
      (x.c₀ + x.c₂) * (y.c₀ + y.c₂) + x.c₀ * y.c₀ + x.c₁ * y.c₁⟩ := rfl
theorem tw_entsX_o (Q : Program) (lay : Lay) (hlay : lay.Ok Q) : ∀ e ∈ entsX Q lay, e.o < 8 := by
  intro e he
  simp only [entsX, auxEnts, List.mem_append, List.mem_flatMap, List.mem_range] at he
  rcases he with ⟨i, -, he⟩ | ⟨k, -, j, -, r, -, he⟩
  · exact instEntsX_o Q lay i e he
  · have := auxRowEnts_o' hlay k r j e he; omega
theorem tw_foldr_filter {α β : Type} [AddCommMonoid β] (l : List α) (p : α → Bool) (f : α → β) :
    (l.filter p).foldr (fun e acc ↦ f e + acc) 0 = (l.map fun e ↦ if p e then f e else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a <;> simp only [h, List.filter_cons_of_pos, List.foldr_cons, ih, List.map_cons, ↓reduceIte, List.sum_cons, Bool.false_eq_true, not_false_eq_true, List.filter_cons_of_neg, zero_add]
theorem tw_sum_flatMap {α β γ : Type} [AddCommMonoid γ] (l : List α) (f : α → List β) (h : β → γ) :
    ((l.flatMap f).map h).sum = (l.map fun a ↦ ((f a).map h).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]
theorem tw_sum_filterMap_ne {β γ : Type} [AddCommMonoid β] (l : List ℕ) (c : ℕ → FK) (F : ℕ → γ)
    (g : γ → β) (hg : ∀ j, c j = 0 → g (F j) = 0) :
    ((l.filterMap fun j ↦ if c j == 0 then none else some (F j)).map g).sum =
      (l.map fun j ↦ g (F j)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : c a = 0
    · rw [List.filterMap_cons_none (by simp only [h, BEq.rfl, ↓reduceIte])]
      simp only [ih, List.map_cons, List.sum_cons, hg a h, zero_add]
    · rw [List.filterMap_cons_some (b := F a) (by simp only [beq_iff_eq, h, ↓reduceIte])]
      simp only [List.map_cons, List.sum_cons, ih]
theorem tw_fe2_sum_mk {α : Type} (l : List α) (f g : α → FK) :
    (l.map fun a ↦ (⟨f a, g a⟩ : FE2)).sum = ⟨(l.map f).sum, (l.map g).sum⟩ := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; rfl
theorem tw_alg0 (a0 a1 b0 b1 d0 d1 w0 w1 : FE) :
    (⟨a0.c₀, a1.c₀⟩ : FE2) * (⟨b0.c₀, b1.c₀⟩ : FE2) + ((⟨a0.c₁, a1.c₁⟩ : FE2) * (⟨b0.c₂, b1.c₂⟩ : FE2) + (⟨a0.c₂, a1.c₂⟩ : FE2) * (⟨b0.c₁, b1.c₁⟩ : FE2)) +
        ((⟨d0.c₀, d1.c₀⟩ : FE2) + (⟨w0.c₀, w1.c₀⟩ : FE2)) =
      ⟨(a0 * b0 + a1 * b1 + d0 + w0).c₀, (a0 * b1 + a1 * b0 + FE.ofK FK.x * (a1 * b1) + d1 + w1).c₀⟩ := by
  simp only [tw_fe_mul_def, tw_fe_add_def, FE.ofK, FE2.mul_def, FE2.add_def, FE2.mk.injEq]
  constructor <;> ring_nf <;>
    simp only [tw_fk_ofNat, Nat.reduceMod, Nat.cast_zero, mul_zero, add_zero]
theorem tw_alg1 (a0 a1 b0 b1 d0 d1 w0 w1 : FE) :
    (⟨a0.c₀, a1.c₀⟩ : FE2) * (⟨b0.c₁, b1.c₁⟩ : FE2) + (⟨a0.c₁, a1.c₁⟩ : FE2) * (⟨b0.c₀, b1.c₀⟩ : FE2) + ((⟨a0.c₁, a1.c₁⟩ : FE2) * (⟨b0.c₂, b1.c₂⟩ : FE2) + (⟨a0.c₂, a1.c₂⟩ : FE2) * (⟨b0.c₁, b1.c₁⟩ : FE2)) + (⟨a0.c₂, a1.c₂⟩ : FE2) * (⟨b0.c₂, b1.c₂⟩ : FE2) +
        ((⟨d0.c₁, d1.c₁⟩ : FE2) + (⟨w0.c₁, w1.c₁⟩ : FE2)) =
      ⟨(a0 * b0 + a1 * b1 + d0 + w0).c₁, (a0 * b1 + a1 * b0 + FE.ofK FK.x * (a1 * b1) + d1 + w1).c₁⟩ := by
  simp only [tw_fe_mul_def, tw_fe_add_def, FE.ofK, FE2.mul_def, FE2.add_def, FE2.mk.injEq]
  constructor <;> ring_nf <;>
    simp only [tw_fk_ofNat, Nat.reduceMod, Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, add_zero]
theorem tw_alg2 (a0 a1 b0 b1 d0 d1 w0 w1 : FE) :
    (⟨a0.c₀, a1.c₀⟩ : FE2) * (⟨b0.c₂, b1.c₂⟩ : FE2) + (⟨a0.c₁, a1.c₁⟩ : FE2) * (⟨b0.c₁, b1.c₁⟩ : FE2) + (⟨a0.c₂, a1.c₂⟩ : FE2) * (⟨b0.c₀, b1.c₀⟩ : FE2) + (⟨a0.c₂, a1.c₂⟩ : FE2) * (⟨b0.c₂, b1.c₂⟩ : FE2) +
        ((⟨d0.c₂, d1.c₂⟩ : FE2) + (⟨w0.c₂, w1.c₂⟩ : FE2)) =
      ⟨(a0 * b0 + a1 * b1 + d0 + w0).c₂, (a0 * b1 + a1 * b0 + FE.ofK FK.x * (a1 * b1) + d1 + w1).c₂⟩ := by
  simp only [tw_fe_mul_def, tw_fe_add_def, FE.ofK, FE2.mul_def, FE2.add_def, FE2.mk.injEq]
  constructor <;> ring_nf <;>
    simp only [tw_fk_ofNat, Nat.reduceMod, Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, add_zero]
end Lvm.Typed
end
set_option autoImplicit false
namespace Lvm.Typed
open Lvm.Loop LeanVM.Parameters
structure EntT where
  o : ℕ
  x : ℕ
  y : ℕ
  c : FE2
  deriving Inhabited
def feCoord (a : FE) : ℕ → FK
  | 0 => a.c₀
  | 1 => a.c₁
  | _ => a.c₂
def xPowT (s : ℕ) : FE2 := if s = 0 then 1 else ⟨0, 1⟩
def splitEnt (e : Ent) : List EntT :=
  (List.range 3).filterMap fun j ↦
    if feCoord e.c j == 0 then none
    else some ⟨e.o % 4 + 4 * j, e.x, e.y, FE2.ofK (feCoord e.c j) * xPowT (e.o / 4)⟩
def entsT (Q : Program) (lay : Lay) : List EntT := (entsX Q lay).flatMap splitEnt
def matZT (Q : Program) (lay : Lay) (o : ℕ) (z : ℕ → FK) (x : ℕ) : FE2 :=
  ((entsT Q lay).filter fun e ↦ e.o == o && e.x == x).foldr (fun e acc ↦ e.c * FE2.ofK (z e.y) + acc) 0
def mulY3 {R : Type} [Add R] [Mul R] (a b : ℕ → R) : ℕ → R
  | 0 => a 0 * b 0 + (a 1 * b 2 + a 2 * b 1)
  | 1 => a 0 * b 1 + a 1 * b 0 + (a 1 * b 2 + a 2 * b 1) + a 2 * b 2
  | _ => a 0 * b 2 + a 1 * b 1 + a 2 * b 0 + a 2 * b 2
def relT (Q : Program) (lay : Lay) (z : ℕ → FK) (x k : ℕ) : FE2 :=
  mulY3 (fun j ↦ matZT Q lay (4 * j) z x) (fun j ↦ matZT Q lay (1 + 4 * j) z x) k +
    (matZT Q lay (2 + 4 * k) z x + matZT Q lay (3 + 4 * k) z x)
def WiringRelT (Q : Program) (lay : Lay) (z : ℕ → FK) : Prop :=
  ∀ x k, k < 3 → relT Q lay z x k = 0
theorem wiringRelT_iff (Q : Program) (lay : Lay) (hlay : lay.Ok Q) (z : ℕ → FK) :
    WiringRelT Q lay z ↔ WiringRelX Q lay z := by
  have cAdd : ∀ (a b : FE) (j : ℕ), feCoord (a + b) j = feCoord a j + feCoord b j := by
    intro a b j; rcases j with _ | _ | j <;> rfl
  have cZero : ∀ j, feCoord 0 j = 0 := by intro j; rcases j with _ | _ | j <;> rfl
  have cMul : ∀ (a : FE) (k : FK) (j : ℕ), feCoord (a * FE.ofK k) j = feCoord a j * k := by
    intro a k j
    rcases j with _ | _ | j <;> simp only [feCoord, tw_fe_mul_def, FE.ofK] <;> ring_nf <;>
      simp only [tw_fk_ofNat, Nat.reduceMod, Nat.cast_zero, mul_zero, zero_add]
  have cSum : ∀ {α : Type} (l : List α) (f : α → FE) (j : ℕ),
      feCoord (l.map f).sum j = (l.map fun a ↦ feCoord (f a) j).sum := by
    intro α l f j
    induction l with
    | nil => exact cZero j
    | cons a l ih => simp only [List.map_cons, List.sum_cons, cAdd, ih]
  have hEnt : ∀ e : Ent, e.o < 8 → ∀ m j, m < 4 → j < 3 → ∀ x,
      ((splitEnt e).map fun e' : EntT ↦
          if (e'.o == m + 4 * j && e'.x == x) = true then e'.c * FE2.ofK (z e'.y) else 0).sum =
        ⟨feCoord (if (e.o == m && e.x == x) = true then e.c * FE.ofK (z e.y) else 0) j,
         feCoord (if (e.o == m + 4 && e.x == x) = true then e.c * FE.ofK (z e.y) else 0) j⟩ := by
    intro e he m j hm hj x
    unfold splitEnt
    rw [tw_sum_filterMap_ne _ _ _ _ (fun j' hj' ↦ by simp only [Bool.and_eq_true, beq_iff_eq, hj', show FE2.ofK 0 = 0 from rfl, zero_mul, ite_self])]
    obtain ⟨o, ex, ey, c⟩ := e
    simp only at he ⊢
    have key : ∀ j', (o % 4 + 4 * j' == m + 4 * j) = (j' == j && o % 4 == m) := by
      intro j'
      apply Bool.eq_iff_iff.2
      simp only [beq_iff_eq, Bool.and_eq_true]
      exact ⟨fun h ↦ ⟨by omega, by omega⟩, fun h ↦ by omega⟩
    have k0 : (o == m) = (o / 4 == 0 && o % 4 == m) := by
      apply Bool.eq_iff_iff.2
      simp only [beq_iff_eq, Bool.and_eq_true]
      exact ⟨fun h ↦ ⟨by omega, by omega⟩, fun h ↦ by omega⟩
    have k1 : (o == m + 4) = (o / 4 == 1 && o % 4 == m) := by
      apply Bool.eq_iff_iff.2
      simp only [beq_iff_eq, Bool.and_eq_true]
      exact ⟨fun h ↦ ⟨by omega, by omega⟩, fun h ↦ by omega⟩
    rw [show List.range 3 = [0, 1, 2] from rfl]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, key, k0, k1]
    have hs : o / 4 = 0 ∨ o / 4 = 1 := by omega
    generalize o / 4 = s at hs ⊢
    generalize (o % 4 == m) = b1
    generalize (ex == x) = b2
    rcases hs with rfl | rfl <;> cases b1 <;> cases b2 <;> interval_cases j <;>
      simp only [BEq.rfl, Bool.and_false, Bool.and_self, Bool.false_eq_true, ↓reduceIte, Nat.reduceBEq, add_zero, cZero, Bool.and_true, FE2.ofK, xPowT, mul_one, FE2.mul_def, mul_zero, zero_mul, cMul, zero_add, one_ne_zero] <;> rfl
  have hA : ∀ m j, m < 4 → j < 3 → ∀ x,
      matZT Q lay (m + 4 * j) z x = ⟨feCoord (matZX Q lay m z x) j, feCoord (matZX Q lay (m + 4) z x) j⟩ := by
    intro m j hm hj x
    unfold matZT matZX entsT
    rw [tw_foldr_filter, tw_foldr_filter, tw_foldr_filter, tw_sum_flatMap, cSum, cSum, ← tw_fe2_sum_mk]
    apply congrArg
    apply List.map_congr_left
    intro e he
    exact hEnt e (tw_entsX_o Q lay hlay e he) m j hm hj x
  have hAlg : ∀ (a0 a1 b0 b1 d0 d1 w0 w1 : FE) (k : ℕ), k < 3 →
      mulY3 (fun j ↦ (⟨feCoord a0 j, feCoord a1 j⟩ : FE2)) (fun j ↦ (⟨feCoord b0 j, feCoord b1 j⟩ : FE2)) k +
          ((⟨feCoord d0 k, feCoord d1 k⟩ : FE2) + ⟨feCoord w0 k, feCoord w1 k⟩) =
        ⟨feCoord (a0 * b0 + a1 * b1 + d0 + w0) k,
          feCoord (a0 * b1 + a1 * b0 + FE.ofK FK.x * (a1 * b1) + d1 + w1) k⟩ := by
    intro a0 a1 b0 b1 d0 d1 w0 w1 k hk
    interval_cases k
    · exact tw_alg0 a0 a1 b0 b1 d0 d1 w0 w1
    · exact tw_alg1 a0 a1 b0 b1 d0 d1 w0 w1
    · exact tw_alg2 a0 a1 b0 b1 d0 d1 w0 w1
  have hCongr : ∀ (a a' b b' : ℕ → FE2), (∀ j < 3, a j = a' j) → (∀ j < 3, b j = b' j) →
      ∀ k, mulY3 a b k = mulY3 a' b' k := by
    intro a a' b b' ha hb k
    have a0 := ha 0 (by decide); have a1 := ha 1 (by decide); have a2 := ha 2 (by decide)
    have b0 := hb 0 (by decide); have b1 := hb 1 (by decide); have b2 := hb 2 (by decide)
    rcases k with _ | _ | k <;> simp only [mulY3, a0, a1, a2, b0, b1, b2]
  have hRel : ∀ x k, k < 3 → relT Q lay z x k = ⟨feCoord (relX0 Q lay z x) k, feCoord (relX1 Q lay z x) k⟩ := by
    intro x k hk
    unfold relT
    rw [hCongr _ (fun j ↦ ⟨feCoord (matZX Q lay 0 z x) j, feCoord (matZX Q lay 4 z x) j⟩) _
        (fun j ↦ ⟨feCoord (matZX Q lay 1 z x) j, feCoord (matZX Q lay 5 z x) j⟩)
        (fun j hj ↦ by have h := hA 0 j (by omega) hj x; rwa [Nat.zero_add] at h)
        (fun j hj ↦ hA 1 j (by omega) hj x),
      hA 2 k (by omega) hk x, hA 3 k (by omega) hk x]
    exact hAlg _ _ _ _ _ _ _ _ k hk
  have hZero : ∀ a : FE, a = 0 ↔ ∀ k < 3, feCoord a k = 0 := by
    intro a
    constructor
    · rintro rfl k _
      exact cZero k
    · intro h
      obtain ⟨c0, c1, c2⟩ := a
      have h0 := h 0 (by omega)
      have h1 := h 1 (by omega)
      have h2 := h 2 (by omega)
      simp only [feCoord] at h0 h1 h2
      subst h0 h1 h2
      rfl
  unfold WiringRelT WiringRelX
  constructor
  · intro h x
    rw [hZero, hZero]
    exact ⟨fun k hk ↦ congrArg FE2.re ((hRel x k hk).symm.trans (h x k hk)),
      fun k hk ↦ congrArg FE2.im ((hRel x k hk).symm.trans (h x k hk))⟩
  · intro h x k hk
    have h' := h x
    rw [hZero, hZero] at h'
    rw [hRel x k hk, h'.1 k hk, h'.2 k hk]
    rfl
theorem holds_of_wiringT (Q : Program) (lay : Lay) (z : ℕ → FK) (hwf : Q.wf = true) (htw : Q.twinsOk = true)
    (hlay : lay.Ok Q) (hone : z lay.one = 1) (h : WiringRelT Q lay z) (hrd : ReaddOk Q (memOf lay z)) :
    Q.Holds (memOf lay z) ∧ Q.Asserts (memOf lay z) :=
  holds_of_wiringX Q lay z hwf htw hlay hone ((wiringRelT_iff Q lay hlay z).mp h) hrd
def eqWT : List FE2 → ℕ → FE2
  | [], _ => 1
  | r :: rs, x => (if x % 2 = 1 then r else 1 + r) * eqWT rs (x / 2)
def ofE2 (a : E2) : FE2 := ⟨FK.ofBF64 a.re, FK.ofBF64 a.im⟩
end Lvm.Typed
end ScopeLvmE2TWiring
end BroadPackedBundle0138
section BroadLvmE2VPhiT
set_option autoImplicit false
namespace Lvm.Typed.KT
open Lvm.Loop Lvm.Typed.K
@[inline] def mulXw (v : UInt64) : UInt64 := (v <<< 1) ^^^ ((v >>> 63) * 0x1B)
@[inline] def m2 (a b : FE2) : FE2 :=
  let p0 := FK.clmul64 a.re.val b.re.val
  let p1 := FK.clmul64 a.im.val b.im.val
  let m := FK.clmul64 (a.re.val ^^^ a.im.val) (b.re.val ^^^ b.im.val)
  let rl := p0.lo ^^^ p1.lo
  let rh := p0.hi ^^^ p1.hi
  ⟨⟨FK.reduce rl rh⟩,
    ⟨FK.reduce (m.lo ^^^ rl ^^^ (p1.lo <<< 1)) (m.hi ^^^ rh ^^^ ((p1.hi <<< 1) ||| (p1.lo >>> 63)))⟩⟩
@[inline] def mK (a : FE2) (c : FK) : FE2 := ⟨fkMulI a.re c, fkMulI a.im c⟩
@[inline] def mX (a : FE2) : FE2 := ⟨a.im, ⟨a.re.val ^^^ mulXw a.im.val⟩⟩
@[inline] def a2 (a b : FE2) : FE2 := ⟨⟨a.re.val ^^^ b.re.val⟩, ⟨a.im.val ^^^ b.im.val⟩⟩
structure Pt2 where
  kap : Array FE2
  rx : Array FE2
  ry : Array FE2
  deriving Inhabited
def autoStepP2 (R : ℕ) (rxk ryk : FE2) (cs : Array ℕ) (vs : Array FE2) : Array ℕ × Array FE2 := Id.run do
  let p := m2 rxk ryk
  let e00 := a2 (a2 (a2 1 rxk) ryk) p
  let e01 := a2 ryk p
  let e10 := a2 rxk p
  let e11 := p
  let n := cs.size
  let half (sh : ℕ) : Array ℕ × Array FE2 × Array ℕ := Id.run do
    let mut ts : Array ℕ := Array.mkEmpty n
    let mut xs : Array FE2 := Array.mkEmpty n
    let mut ks : Array ℕ := Array.mkEmpty n
    let mut i := 0
    while i < n do
      let c := cs.getD i 0
      let v := vs.getD i 0
      let d := c + sh
      if d % 2 == 0 then
        if i + 1 < n && cs.getD (i + 1) 0 == c + 1 then
          let v' := vs.getD (i + 1) 0
          ts := ts.push (d / 2); xs := xs.push (a2 v (m2 ryk (a2 v v'))); ks := ks.push 2
          i := i + 2
        else
          ts := ts.push (d / 2); xs := xs.push v; ks := ks.push 0
          i := i + 1
      else
        ts := ts.push (d / 2); xs := xs.push v; ks := ks.push 1
        i := i + 1
    return (ts, xs, ks)
  let (ta, va, ka) := half 0
  let (tb, vb, kb) := half R
  let wy (val : FE2) (k : ℕ) : FE2 := if k == 2 then val else if k == 0 then a2 val (m2 ryk val) else m2 ryk val
  let mut oc : Array ℕ := Array.mkEmpty (ta.size + tb.size)
  let mut ov : Array FE2 := Array.mkEmpty (ta.size + tb.size)
  let mut i := 0
  let mut j := 0
  while i < ta.size || j < tb.size do
    let a := ta.getD i 0
    let b := tb.getD j 0
    if j ≥ tb.size || (i < ta.size && a < b) then
      let x := va.getD i 0
      let k := ka.getD i 0
      oc := oc.push a; ov := ov.push (if k == 2 then a2 x (m2 rxk x) else m2 x (if k == 0 then e00 else e01))
      i := i + 1
    else if i ≥ ta.size || b < a then
      let x := vb.getD j 0
      let k := kb.getD j 0
      oc := oc.push b; ov := ov.push (if k == 2 then m2 rxk x else m2 x (if k == 0 then e10 else e11))
      j := j + 1
    else
      let x := va.getD i 0
      let y := vb.getD j 0
      let k := ka.getD i 0
      let k' := kb.getD j 0
      oc := oc.push a
      if k != 2 && k' != 2 then
        ov := ov.push (a2 (m2 x (if k == 0 then e00 else e01)) (m2 y (if k' == 0 then e10 else e11)))
      else
        let A := wy x k
        let B := wy y k'
        ov := ov.push (a2 A (m2 rxk (a2 A B)))
      i := i + 1
      j := j + 1
  return (oc, ov)
def runAuto2 (P : Pt2) (xs : Array ℕ) (R : ℕ) (st : Array (ℕ × FE2)) : Array (ℕ × FE2) := Id.run do
  let mut cs := st.map (·.1)
  let mut vs := st.map (·.2)
  for k in [0:xs.size] do
    let r := autoStepP2 R (P.rx.getD (xs.getD k 0) 0) (P.ry.getD k 0) cs vs
    cs := r.1
    vs := r.2
  return (Array.range cs.size).map fun i ↦ (cs.getD i 0, vs.getD i 0)
end Lvm.Typed.KT
namespace Lvm.E2T
end Lvm.E2T
end BroadLvmE2VPhiT
section BroadLvm6VMulB
set_option autoImplicit false
namespace Lvm6.V
open Polynomial Lvm Lvm.FK
@[inline] def bmul64 (x y : UInt64) : UInt64 :=
  let x0 := x &&& 0x1111111111111111
  let x1 := x &&& 0x2222222222222222
  let x2 := x &&& 0x4444444444444444
  let x3 := x &&& 0x8888888888888888
  let y0 := y &&& 0x1111111111111111
  let y1 := y &&& 0x2222222222222222
  let y2 := y &&& 0x4444444444444444
  let y3 := y &&& 0x8888888888888888
  (((x0 * y0) ^^^ (x1 * y3) ^^^ (x2 * y2) ^^^ (x3 * y1)) &&& 0x1111111111111111) |||
    (((x0 * y1) ^^^ (x1 * y0) ^^^ (x2 * y3) ^^^ (x3 * y2)) &&& 0x2222222222222222) |||
    (((x0 * y2) ^^^ (x1 * y1) ^^^ (x2 * y0) ^^^ (x3 * y3)) &&& 0x4444444444444444) |||
    (((x0 * y3) ^^^ (x1 * y2) ^^^ (x2 * y1) ^^^ (x3 * y0)) &&& 0x8888888888888888)
@[inline] def rev64 (x : UInt64) : UInt64 :=
  let x := ((x &&& 0x5555555555555555) <<< 1) ||| ((x >>> 1) &&& 0x5555555555555555)
  let x := ((x &&& 0x3333333333333333) <<< 2) ||| ((x >>> 2) &&& 0x3333333333333333)
  let x := ((x &&& 0x0F0F0F0F0F0F0F0F) <<< 4) ||| ((x >>> 4) &&& 0x0F0F0F0F0F0F0F0F)
  let x := ((x &&& 0x00FF00FF00FF00FF) <<< 8) ||| ((x >>> 8) &&& 0x00FF00FF00FF00FF)
  let x := ((x &&& 0x0000FFFF0000FFFF) <<< 16) ||| ((x >>> 16) &&& 0x0000FFFF0000FFFF)
  (x <<< 32) ||| (x >>> 32)
@[inline] def m2B (a b : FE2) : FE2 :=
  let ar := a.re.val; let ai := a.im.val; let br := b.re.val; let bi := b.im.val
  let l0 := bmul64 ar br
  let l1 := bmul64 ai bi
  let lm := bmul64 (ar ^^^ ai) (br ^^^ bi)
  let rar := rev64 ar; let rai := rev64 ai; let rbr := rev64 br; let rbi := rev64 bi
  let h0 := bmul64 rar rbr
  let h1 := bmul64 rai rbi
  let hm := bmul64 (rar ^^^ rai) (rbr ^^^ rbi)
  let rl := l0 ^^^ l1
  let rh := rev64 (h0 ^^^ h1) >>> 1
  let p1h := rev64 h1 >>> 1
  let mh := rev64 (hm ^^^ h0 ^^^ h1) >>> 1
  ⟨⟨FK.reduce rl rh⟩, ⟨FK.reduce (lm ^^^ rl ^^^ (l1 <<< 1)) (mh ^^^ ((p1h <<< 1) ||| (l1 >>> 63)))⟩⟩
theorem coeff_P (w : UInt64) (n : ℕ) : (P w).coeff n = if w.toBitVec.getLsbD n then 1 else 0 := by
  rw [P, BinaryField.toPoly_coeff]
  by_cases h : n < 64
  · simp [h, BitVec.getLsb, BitVec.getLsbD]
  · simp [h, BitVec.getLsbD_of_ge w.toBitVec n (by omega)]
theorem coeff_P_of_ge (w : UInt64) {n : ℕ} (hn : 64 ≤ n) : (P w).coeff n = 0 := by
  rw [coeff_P, BitVec.getLsbD_of_ge _ _ hn]; rfl
theorem natDegree_P_le (w : UInt64) : (P w).natDegree ≤ 63 :=
  natDegree_le_iff_coeff_eq_zero.mpr fun n hn => coeff_P_of_ge w (by
    omega)
theorem P_inj {a b : UInt64} (h : P a = P b) : a = b := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  have hc := congrArg (fun p => p.coeff i) h
  simp only [coeff_P] at hc
  revert hc
  cases a.toBitVec.getLsbD i <;> cases b.toBitVec.getLsbD i <;> simp
theorem coeff_P_shiftRight_one (w : UInt64) (n : ℕ) : (P (w >>> 1)).coeff n = (P w).coeff (n + 1) := by
  have hs : (w >>> 1).toBitVec = w.toBitVec >>> 1 := by simp
  rw [coeff_P, coeff_P, hs, BitVec.getLsbD_ushiftRight, Nat.add_comm 1 n]
theorem coeff_clmul64_lo (x y : UInt64) {n : ℕ} (hn : n < 64) :
    (P (FK.clmul64 x y).lo).coeff n = (P x * P y).coeff n := by
  rw [← P_clmul64, coeff_add, coeff_X_pow_mul', ite_eq_right_iff.mpr (fun h => absurd h (by omega)), add_zero]
theorem coeff_clmul64_hi (x y : UInt64) (n : ℕ) :
    (P (FK.clmul64 x y).hi).coeff n = (P x * P y).coeff (n + 64) := by
  rw [← P_clmul64, coeff_add, coeff_X_pow_mul', ite_eq_left_iff.mpr (fun h => absurd (by omega) h),
    coeff_P_of_ge (FK.clmul64 x y).lo (n := n + 64) (by omega), zero_add, Nat.add_sub_cancel]
private theorem eval_two_divX (D : ℕ[X]) : D.eval 2 = 2 ^ 1 * (divX D).eval 2 + D.coeff 0 := by
  conv_lhs => rw [← divX_mul_X_add D]
  simp only [eval_add, eval_mul, eval_X, eval_C]; ring
private theorem testBit_eval_two_dense (n : ℕ) : ∀ (D : ℕ[X]), (∀ k, D.coeff k < 2) →
    (D.eval 2).testBit n = decide (D.coeff n = 1) := by
  induction n with
  | zero =>
    intro D h
    rw [eval_two_divX, Nat.testBit_two_pow_mul_add _ (h 0)]
    rw [ite_eq_left (by norm_num), Nat.testBit_zero]
    rcases (by have := h 0; (clear * - this; omega) : D.coeff 0 = 0 ∨ D.coeff 0 = 1) with h' | h' <;> simp [h']
  | succ n ih =>
    intro D h
    rw [eval_two_divX, Nat.testBit_two_pow_mul_add _ (h 0), ite_eq_right (by (clear * -; omega)),
      Nat.add_sub_cancel, ih _ fun k => by rw [coeff_divX]; exact h _, coeff_divX]
private theorem testBit_eval_two_sparse (n : ℕ) : ∀ (D : ℕ[X]) (t : ℕ), (∀ k, k + 4 ≤ n → D.coeff k < 16) →
    (∀ k, D.coeff k ≠ 0 → k % 4 = t) → n % 4 = t →
    (D.eval 2).testBit n = decide (D.coeff n % 2 = 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro D t hb hs hn
  by_cases h0 : D.coeff 0 = 0
  · rw [eval_two_divX, h0, Nat.testBit_two_pow_mul_add _ (show 0 < 2 ^ 1 by norm_num)]
    split_ifs with hlt
    · obtain rfl : n = 0 := by (clear * - hn hlt; omega)
      simp [h0]
    · rw [ih (n - 1) (by (clear * - hn hlt; omega)) (divX D) ((t + 3) % 4)
          (fun k hk => by rw [coeff_divX]; exact hb _ (by (clear * - hk hlt; omega)))
          (fun k hk => by rw [coeff_divX] at hk; have := hs _ hk; (clear * - this; omega)) (by (clear * - hn hlt; omega)),
        coeff_divX, Nat.sub_add_cancel (by (clear * - hn hlt; omega))]
  · have ht : t = 0 := by have := hs 0 h0; (clear * - this; omega)
    have z : ∀ k, k % 4 ≠ 0 → D.coeff k = 0 := fun k hk => by
      by_contra hne; exact hk (by rw [hs k hne, ht])
    set D4 := divX (divX (divX (divX D)))
    have c4 : ∀ k, D4.coeff k = D.coeff (k + 4) := fun k => by simp only [D4, coeff_divX]
    have e : D.eval 2 = 2 ^ 4 * D4.eval 2 + D.coeff 0 := by
      rw [eval_two_divX D, eval_two_divX (divX D), eval_two_divX (divX (divX D)),
        eval_two_divX (divX (divX (divX D)))]
      simp only [coeff_divX, z 1 (by decide), z 2 (by decide), z 3 (by decide)]
      ring
    by_cases hn0 : n = 0
    · subst hn0
      rw [e, Nat.testBit_zero, show (2 ^ 4 * D4.eval 2 + D.coeff 0) % 2 = D.coeff 0 % 2 by omega]
    rw [e, Nat.testBit_two_pow_mul_add _ (hb 0 (by (clear * - hn ht hn0; omega)))]
    rw [ite_eq_right_iff.mpr (fun h => absurd h (by (clear * - hn ht hn0; omega))),
      ih (n - 4) (by (clear * - hn ht hn0; omega)) D4 0
        (fun k hk => by rw [c4]; exact hb _ (by (clear * - hk; omega)))
        (fun k hk => by rw [c4] at hk; have := hs _ hk; (clear * - ht this; omega)) (by (clear * - hn ht hn0; omega)), c4,
      Nat.sub_add_cancel (by (clear * - hn ht hn0; omega))]
private noncomputable def bpN (u : ℕ) : ℕ[X] :=
  ∑ i ∈ Finset.range 64, monomial i (if u.testBit i then 1 else 0)
private theorem coeff_bpN (u n : ℕ) : (bpN u).coeff n = if n < 64 ∧ u.testBit n then 1 else 0 := by
  rw [bpN, finsetSum_coeff]
  simp only [coeff_monomial_apply]
  rw [Finset.sum_ite_eq' (Finset.range 64) n (fun i => if u.testBit i then 1 else 0)]
  simp only [Finset.mem_range]
  by_cases hn : n < 64 <;> simp [hn]
private theorem testBit_lt_of_lt {x k : ℕ} (hx : x < 2 ^ k) {i : ℕ} (hi : k ≤ i) :
    x.testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) hi))
private theorem eval_bpN {u : ℕ} (hu : u < 2 ^ 64) : (bpN u).eval 2 = u :=
  Nat.eq_of_testBit_eq fun n => by
    rw [testBit_eval_two_dense n _ (fun k => by rw [coeff_bpN]; split_ifs <;> (clear * -; omega)), coeff_bpN]
    by_cases hn : n < 64
    · by_cases hb : u.testBit n <;> simp [hn, hb]
    · simp [hn, testBit_lt_of_lt hu (show 64 ≤ n by (clear * - hn; omega))]
private def Holes (u r : ℕ) : Prop := ∀ i, u.testBit i = true → i % 4 = r
private theorem Holes.coeff_le {u r : ℕ} (h : Holes u r) (i : ℕ) :
    (bpN u).coeff i ≤ if i % 4 = r then 1 else 0 := by
  rw [coeff_bpN]
  split_ifs with h1 h2 <;> first | omega | exact absurd (h i h1.2) h2
private theorem support_holes {u v r s : ℕ} (hu : Holes u r) (hv : Holes v s) {n : ℕ}
    (h : (bpN u * bpN v).coeff n ≠ 0) : n % 4 = (r + s) % 4 := by
  rw [coeff_mul] at h
  obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Finset.mem_antidiagonal] at hx
  rw [coeff_bpN, coeff_bpN] at hne
  split_ifs at hne with h1 h2
  · have r1 := hu _ h1.2; have s1 := hv _ h2.2; (clear * - hx r1 s1; omega)
  all_goals simp at hne
private theorem coeff_holes_lt {u v r : ℕ} (hu : Holes u r) (hr : r < 4) {n : ℕ} (hn : n < 60) :
    (bpN u * bpN v).coeff n < 16 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (bpN u).coeff i *
    (bpN v).coeff j)]
  calc ∑ i ∈ Finset.range n.succ, (bpN u).coeff i * (bpN v).coeff (n - i)
      ≤ ∑ i ∈ Finset.range n.succ, if i % 4 = r then 1 else 0 :=
        Finset.sum_le_sum fun i _ => by
          have h1 := hu.coeff_le i
          have h2 : (bpN v).coeff (n - i) ≤ 1 := by rw [coeff_bpN]; split_ifs <;> (clear * -; omega)
          calc (bpN u).coeff i * (bpN v).coeff (n - i) ≤ (bpN u).coeff i * 1 :=
                Nat.mul_le_mul_left _ h2
            _ ≤ _ := by rw [Nat.mul_one]; exact h1
    _ ≤ ∑ i ∈ Finset.range 60, if i % 4 = r then 1 else 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun i hi => by simp only [Finset.mem_range] at hi ⊢; (clear * - hi hn; omega)) (fun _ _ _ => Nat.zero_le _)
    _ < 16 := by
        rcases (by (clear * - hr; omega) : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl <;> decide
private theorem testBit_mul_holes {u v r s : ℕ} (hu : Holes u r) (hv : Holes v s) (hr : r < 4)
    (hu64 : u < 2 ^ 64) (hv64 : v < 2 ^ 64) {n : ℕ} (hn64 : n < 64) (hn : n % 4 = (r + s) % 4) :
    (u * v).testBit n = decide ((bpN u * bpN v).coeff n % 2 = 1) := by
  have e : u * v = (bpN u * bpN v).eval 2 := by rw [eval_mul, eval_bpN hu64, eval_bpN hv64]
  rw [e]
  exact testBit_eval_two_sparse n _ ((r + s) % 4)
    (fun k hk => coeff_holes_lt (v := v) hu hr (by (clear * - hk hn64; omega)))
    (fun k hk => support_holes hu hv hk) hn
private theorem testBit_const {m k : ℕ} {p : ℕ → Bool} (hm : m < 2 ^ k)
    (h : ∀ i < k, m.testBit i = p i) (hp : ∀ i, k ≤ i → p i = false) (i : ℕ) :
    m.testBit i = p i := by
  by_cases hi : i < k
  · exact h i hi
  · rw [hp i (by (clear * - hi; omega)), testBit_lt_of_lt hm (by (clear * - hi; omega))]
private def mask : ℕ → ℕ
  | 0 => 0x1111111111111111
  | 1 => 0x2222222222222222
  | 2 => 0x4444444444444444
  | _ => 0x8888888888888888
private theorem testBit_mask {r : ℕ} (hr : r < 4) (i : ℕ) :
    (mask r).testBit i = decide (i % 4 = r ∧ i < 64) := by
  refine testBit_const (k := 64) (p := fun i => decide (i % 4 = r ∧ i < 64)) ?_ ?_
    (fun i hi => by simp; (clear * - hi; omega)) i <;>
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl <;> decide
private theorem holes_mask (u : ℕ) {r : ℕ} (hr : r < 4) : Holes (u &&& mask r) r := by
  intro i hi
  rw [Nat.testBit_and, testBit_mask hr, Bool.and_eq_true, decide_eq_true_eq] at hi
  exact hi.2.1
private theorem bpN_split (x : ℕ) : bpN x = ∑ r ∈ Finset.range 4, bpN (x &&& mask r) := by
  ext i
  rw [finsetSum_coeff]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, coeff_bpN, Nat.testBit_and,
    testBit_mask (r := 0) (by norm_num), testBit_mask (r := 1) (by norm_num),
    testBit_mask (r := 2) (by norm_num), testBit_mask (r := 3) (by norm_num)]
  by_cases hb : x.testBit i
  · by_cases hi : i < 64
    · simp only [hb, hi, and_true, Bool.true_and, decide_eq_true_eq, true_and]
      split_ifs <;> omega
    · simp [hi]
  · simp [hb]
private theorem coeff_mul_split (x y : ℕ) (n : ℕ) :
    (bpN x * bpN y).coeff n =
      ∑ r ∈ Finset.range 4, (bpN (x &&& mask r) * bpN (y &&& mask ((n + 4 - r) % 4))).coeff n := by
  rw [bpN_split x, bpN_split y, Finset.sum_mul_sum, finsetSum_coeff]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [Finset.mem_range] at hr
  rw [finsetSum_coeff]
  refine Finset.sum_eq_single_of_mem _ (by simp; (clear * -; omega)) fun s hs hne => ?_
  rw [Finset.mem_range] at hs
  by_contra h
  have := support_holes (holes_mask x hr) (holes_mask y hs) h
  omega
private theorem decide_odd_add (a b : ℕ) :
    decide ((a + b) % 2 = 1) = (decide (a % 2 = 1) ^^ decide (b % 2 = 1)) := by
  rcases Nat.mod_two_eq_zero_or_one a with h | h <;>
    rcases Nat.mod_two_eq_zero_or_one b with h' | h' <;> simp [Nat.add_mod, h, h']
private theorem prod_bit (x y : UInt64) {r s : ℕ} (hr : r < 4) (hs : s < 4) {mr ms : UInt64}
    (hmr : mr.toNat = mask r) (hms : ms.toNat = mask s) {n : ℕ} (hn64 : n < 64) (hn : n % 4 = (r + s) % 4) :
    ((x &&& mr) * (y &&& ms)).toNat.testBit n =
      decide ((bpN (x.toNat &&& mask r) * bpN (y.toNat &&& mask s)).coeff n % 2 = 1) := by
  rw [UInt64.toNat_mul, UInt64.toNat_and, UInt64.toNat_and, hmr, hms, Nat.testBit_mod_two_pow,
    decide_eq_true hn64, Bool.true_and]
  exact testBit_mul_holes (holes_mask _ hr) (holes_mask _ hs) hr
    (lt_of_le_of_lt Nat.and_le_left x.toNat_lt) (lt_of_le_of_lt Nat.and_le_left y.toNat_lt) hn64 hn
private theorem z_bit (x y : UInt64) {n t : ℕ} (hn64 : n < 64) (ht : n % 4 = t) {m0 m1 m2 m3 : UInt64}
    (h0 : m0.toNat = mask ((t + 4) % 4)) (h1 : m1.toNat = mask ((t + 3) % 4))
    (h2 : m2.toNat = mask ((t + 2) % 4)) (h3 : m3.toNat = mask ((t + 1) % 4)) :
    ((x &&& 0x1111111111111111) * (y &&& m0) ^^^ (x &&& 0x2222222222222222) * (y &&& m1) ^^^
      (x &&& 0x4444444444444444) * (y &&& m2) ^^^ (x &&& 0x8888888888888888) * (y &&& m3)).toNat.testBit n =
      decide ((bpN x.toNat * bpN y.toNat).coeff n % 2 = 1) := by
  simp only [UInt64.toNat_xor, Nat.testBit_xor]
  rw [prod_bit x y (r := 0) (by norm_num) (Nat.mod_lt _ (by norm_num)) rfl h0 hn64 (by (clear * - ht; omega)),
    prod_bit x y (r := 1) (by norm_num) (Nat.mod_lt _ (by norm_num)) rfl h1 hn64 (by (clear * - ht; omega)),
    prod_bit x y (r := 2) (by norm_num) (Nat.mod_lt _ (by norm_num)) rfl h2 hn64 (by (clear * - ht; omega)),
    prod_bit x y (r := 3) (by norm_num) (Nat.mod_lt _ (by norm_num)) rfl h3 hn64 (by (clear * - ht; omega)),
    coeff_mul_split x.toNat y.toNat]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, decide_odd_add]
  rw [show (n + 4 - 0) % 4 = (t + 4) % 4 by (clear * - ht; omega), show (n + 4 - 1) % 4 = (t + 3) % 4 by (clear * - ht; omega),
    show (n + 4 - 2) % 4 = (t + 2) % 4 by (clear * - ht; omega), show (n + 4 - 3) % 4 = (t + 1) % 4 by (clear * - ht; omega)]
private theorem testBit_maskOut {t : ℕ} (ht : t < 4) {n : ℕ} (hn : n < 64) :
    (mask t).testBit n = decide (n % 4 = t) := by
  rw [testBit_mask ht]; simp [hn]
private theorem or4_bit (z0 z1 z2 z3 : UInt64) {n : ℕ} (hn : n < 64) :
    ((z0 &&& 0x1111111111111111) ||| (z1 &&& 0x2222222222222222) |||
      (z2 &&& 0x4444444444444444) ||| (z3 &&& 0x8888888888888888)).toNat.testBit n =
    ((decide (n % 4 = 0) && z0.toNat.testBit n) || (decide (n % 4 = 1) && z1.toNat.testBit n) ||
      (decide (n % 4 = 2) && z2.toNat.testBit n) ||
      (decide (n % 4 = 3) && z3.toNat.testBit n)) := by
  simp only [UInt64.toNat_or, UInt64.toNat_and, Nat.testBit_or, Nat.testBit_and]
  rw [show (0x1111111111111111 : UInt64).toNat = mask 0 from rfl,
    show (0x2222222222222222 : UInt64).toNat = mask 1 from rfl,
    show (0x4444444444444444 : UInt64).toNat = mask 2 from rfl,
    show (0x8888888888888888 : UInt64).toNat = mask 3 from rfl,
    testBit_maskOut (by norm_num) hn, testBit_maskOut (by norm_num) hn,
    testBit_maskOut (by norm_num) hn, testBit_maskOut (by norm_num) hn]
  simp only [Bool.and_comm]
private theorem testBit_bmul64 (x y : UInt64) {n : ℕ} (hn : n < 64) :
    (bmul64 x y).toNat.testBit n = decide ((bpN x.toNat * bpN y.toNat).coeff n % 2 = 1) := by
  simp only [bmul64]
  rw [or4_bit _ _ _ _ hn]
  rcases (by (clear * -; omega) : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h | h | h | h <;>
    simp only [h, Nat.reduceEqDiff, decide_true, decide_false, Bool.true_and, Bool.false_and,
      Bool.false_or, Bool.or_false] <;>
    refine z_bit x y hn h ?_ ?_ ?_ ?_ <;> rfl
private theorem P_eq_map (w : UInt64) : P w = (bpN w.toNat).map (Nat.castRingHom (ZMod 2)) := by
  ext n
  rw [coeff_map, coeff_bpN, coeff_P]
  change (if w.toNat.testBit n then _ else _) = _
  by_cases hn : n < 64
  · by_cases hb : w.toNat.testBit n <;> simp [hn, hb]
  · rw [testBit_lt_of_lt w.toNat_lt (by omega)]; simp [hn]
theorem bmul64_eq_lo (x y : UInt64) : bmul64 x y = (FK.clmul64 x y).lo := by
  apply P_inj
  ext n
  by_cases hn : n < 64
  · rw [coeff_clmul64_lo x y hn, P_eq_map x, P_eq_map y, ← Polynomial.map_mul, coeff_map, coeff_P]
    change (if (bmul64 x y).toNat.testBit n then _ else _) = _
    rw [testBit_bmul64 x y hn]
    generalize (bpN x.toNat * bpN y.toNat).coeff n = c
    show _ = (c : ZMod 2)
    rw [← ZMod.natCast_mod]
    rcases Nat.mod_two_eq_zero_or_one c with h | h <;> simp [h]
  · rw [coeff_P_of_ge _ (by omega), coeff_P_of_ge _ (by omega)]
private def swapIx (c j : ℕ) : ℕ := if j % (2 * c) < c then j + c else j - c
private theorem swap_stage (c : ℕ) (s m : UInt64) (f : ℕ → ℕ) (x y : UInt64)
    (hy : ∀ j < 64, y.toBitVec.getLsbD j = x.toBitVec.getLsbD (f j))
    (hs : s.toNat % 64 = c)
    (hm : ∀ j < 64, m.toBitVec.getLsbD j = decide (j % (2 * c) < c))
    (hc : ∀ j < 64, swapIx c j < 64 ∧ (j % (2 * c) < c → c ≤ j → ¬ (j - c) % (2 * c) < c) ∧
      (¬ j % (2 * c) < c → c ≤ j ∧ (j - c) % (2 * c) < c)) :
    ∀ j < 64, (((y &&& m) <<< s) ||| ((y >>> s) &&& m)).toBitVec.getLsbD j =
      x.toBitVec.getLsbD (f (swapIx c j)) := by
  intro j hj
  have hsl : ((y &&& m) <<< s).toBitVec = (y &&& m).toBitVec <<< c := by simp [hs]
  have hsr : (y >>> s).toBitVec = y.toBitVec >>> c := by simp [hs]
  obtain ⟨hlt, h1, h2⟩ := hc j hj
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_and, hsl, hsr, BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hm j hj]
  by_cases hmc : j % (2 * c) < c
  · have e : swapIx c j = j + c := by simp only [swapIx, hmc, ↓reduceIte]
    rw [e] at hlt ⊢
    rw [← hy _ hlt]
    by_cases hcj : c ≤ j
    · rw [hm (j - c) (by omega)]
      simp [hmc, h1 hmc hcj, Nat.add_comm c j]
    · simp [hmc, show j < c by omega, Nat.add_comm c j]
  · obtain ⟨hcj, h3⟩ := h2 hmc
    have e : swapIx c j = j - c := by simp only [swapIx, hmc, ↓reduceIte]
    rw [e] at hlt ⊢
    rw [← hy _ hlt, hm (j - c) (by omega)]
    simp [hmc, h3, hj, show ¬ j < c by omega]
private theorem rot_stage (x y : UInt64) (f : ℕ → ℕ)
    (hy : ∀ j < 64, y.toBitVec.getLsbD j = x.toBitVec.getLsbD (f j)) :
    ∀ j < 64, ((y <<< 32) ||| (y >>> 32)).toBitVec.getLsbD j = x.toBitVec.getLsbD (f (swapIx 32 j)) := by
  intro j hj
  have hsl : (y <<< 32).toBitVec = y.toBitVec <<< 32 := by simp
  have hsr : (y >>> 32).toBitVec = y.toBitVec >>> 32 := by simp
  simp only [UInt64.toBitVec_or, hsl, hsr, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  by_cases h : j < 32
  · have e : swapIx 32 j = j + 32 := by simp only [swapIx, show j % (2 * 32) < 32 by omega, ↓reduceIte]
    rw [e, ← hy (j + 32) (by omega)]
    simp [h, Nat.add_comm 32 j]
  · have e : swapIx 32 j = j - 32 := by simp only [swapIx, show ¬ j % (2 * 32) < 32 by omega, ↓reduceIte]
    rw [e, ← hy (j - 32) (by omega), BitVec.getLsbD_of_ge y.toBitVec (32 + j) (by omega)]
    simp [h, hj]
private theorem sw1 : ∀ j < 64, swapIx 1 j < 64 ∧ (j % (2 * 1) < 1 → 1 ≤ j → ¬ (j - 1) % (2 * 1) < 1) ∧
    (¬ j % (2 * 1) < 1 → 1 ≤ j ∧ (j - 1) % (2 * 1) < 1) := by decide +kernel
private theorem sw2 : ∀ j < 64, swapIx 2 j < 64 ∧ (j % (2 * 2) < 2 → 2 ≤ j → ¬ (j - 2) % (2 * 2) < 2) ∧
    (¬ j % (2 * 2) < 2 → 2 ≤ j ∧ (j - 2) % (2 * 2) < 2) := by decide +kernel
private theorem sw4 : ∀ j < 64, swapIx 4 j < 64 ∧ (j % (2 * 4) < 4 → 4 ≤ j → ¬ (j - 4) % (2 * 4) < 4) ∧
    (¬ j % (2 * 4) < 4 → 4 ≤ j ∧ (j - 4) % (2 * 4) < 4) := by decide +kernel
private theorem sw8 : ∀ j < 64, swapIx 8 j < 64 ∧ (j % (2 * 8) < 8 → 8 ≤ j → ¬ (j - 8) % (2 * 8) < 8) ∧
    (¬ j % (2 * 8) < 8 → 8 ≤ j ∧ (j - 8) % (2 * 8) < 8) := by decide +kernel
private theorem sw16 : ∀ j < 64, swapIx 16 j < 64 ∧ (j % (2 * 16) < 16 → 16 ≤ j → ¬ (j - 16) % (2 * 16) < 16) ∧
    (¬ j % (2 * 16) < 16 → 16 ≤ j ∧ (j - 16) % (2 * 16) < 16) := by decide +kernel
private theorem mk1 : ∀ j < 64, (0x5555555555555555 : UInt64).toBitVec.getLsbD j = decide (j % (2 * 1) < 1) := by
  decide +kernel
private theorem mk2 : ∀ j < 64, (0x3333333333333333 : UInt64).toBitVec.getLsbD j = decide (j % (2 * 2) < 2) := by
  decide +kernel
private theorem mk4 : ∀ j < 64, (0x0F0F0F0F0F0F0F0F : UInt64).toBitVec.getLsbD j = decide (j % (2 * 4) < 4) := by
  decide +kernel
private theorem mk8 : ∀ j < 64, (0x00FF00FF00FF00FF : UInt64).toBitVec.getLsbD j = decide (j % (2 * 8) < 8) := by
  decide +kernel
private theorem mk16 : ∀ j < 64, (0x0000FFFF0000FFFF : UInt64).toBitVec.getLsbD j = decide (j % (2 * 16) < 16) := by
  decide +kernel
private theorem rev_ix : ∀ j < 64,
    swapIx 1 (swapIx 2 (swapIx 4 (swapIx 8 (swapIx 16 (swapIx 32 j))))) = 63 - j := by decide +kernel
theorem rev64_getLsbD (x : UInt64) {j : ℕ} (hj : j < 64) :
    (rev64 x).toBitVec.getLsbD j = x.toBitVec.getLsbD (63 - j) := by
  have h := rot_stage x _ _
    (swap_stage 16 16 0x0000FFFF0000FFFF _ x _
    (swap_stage 8 8 0x00FF00FF00FF00FF _ x _
    (swap_stage 4 4 0x0F0F0F0F0F0F0F0F _ x _
    (swap_stage 2 2 0x3333333333333333 _ x _
    (swap_stage 1 1 0x5555555555555555 id x x (fun _ _ => rfl) (by decide) mk1 sw1)
      (by decide) mk2 sw2) (by decide) mk4 sw4) (by decide) mk8 sw8) (by decide) mk16 sw16)
  rw [rev64, h j hj]
  exact congrArg _ (rev_ix j hj)
theorem P_rev64 (x : UInt64) : P (rev64 x) = reflect 63 (P x) := by
  ext n
  rw [coeff_reflect, coeff_P, coeff_P]
  by_cases hn : n < 64
  · rw [rev64_getLsbD x hn, revAt_le (by omega)]
  · rw [BitVec.getLsbD_of_ge _ _ (by omega), revAt_eq_self_of_lt (by omega), BitVec.getLsbD_of_ge _ _ (by omega)]
theorem rev64_xor (x y : UInt64) : rev64 (x ^^^ y) = rev64 x ^^^ rev64 y := by
  apply P_inj
  rw [P_xor, P_rev64, P_rev64, P_rev64, P_xor, reflect_add]
theorem shiftRight_one_xor (x y : UInt64) : (x ^^^ y) >>> 1 = (x >>> 1) ^^^ (y >>> 1) := by
  apply P_inj
  ext n
  rw [coeff_P_shiftRight_one, P_xor, P_xor, coeff_add, coeff_add, coeff_P_shiftRight_one, coeff_P_shiftRight_one]
theorem clmul64_hi_eq (x y : UInt64) :
    (FK.clmul64 x y).hi = rev64 (bmul64 (rev64 x) (rev64 y)) >>> 1 := by
  apply P_inj
  ext n
  rw [coeff_clmul64_hi, coeff_P_shiftRight_one, P_rev64, coeff_reflect]
  by_cases hn : n < 63
  · rw [revAt_le (by omega), bmul64_eq_lo, coeff_clmul64_lo _ _ (by omega), P_rev64, P_rev64,
      ← reflect_mul _ _ (natDegree_P_le x) (natDegree_P_le y), coeff_reflect, revAt_le (by omega)]
    congr 1
    omega
  · rw [revAt_eq_self_of_lt (by omega), coeff_P_of_ge _ (by omega)]
    exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_mul_le.trans
      (Nat.add_le_add (natDegree_P_le x) (natDegree_P_le y))) (by omega))
theorem m2B_eq (a b : FE2) : m2B a b = Lvm.Typed.KT.m2 a b := by
  simp only [m2B, Lvm.Typed.KT.m2, ← bmul64_eq_lo, clmul64_hi_eq, rev64_xor, shiftRight_one_xor, UInt64.xor_assoc]
theorem m2B_fun : m2B = Lvm.Typed.KT.m2 := funext fun a => funext fun b => m2B_eq a b
end Lvm6.V
end BroadLvm6VMulB
