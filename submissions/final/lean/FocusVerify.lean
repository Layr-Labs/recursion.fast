-- Focus fast. Adapted from ArthurOstapenko bdf611d.
import CombinedEnd
import Subfield32TwinVTwBFast
import FocusCodec
import Subfield32Domain
import Lvm6UnionBV
import FocusFront
import Focus
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
namespace Lvm6.FocusPhi

open Lvm6.CompactB
open RecursionFast Lvm Lvm.T Lvm6 Lvm6.V

/-- Cross-circuit `plain6 ∩ plainL` `LoPat2L` reuse map (`3,712 / 6,354` = `58.4%` identical patterns), built & checked once at startup. -/
def plainLeafReuseMap : Array ℕ := buildReuseMap plainPlan2L6.loPats plainPlan2LLeaf.loPats
def plainLeafReuseOk : Bool := reuseMapOk plainPlan2L6.loPats plainPlan2LLeaf.loPats plainLeafReuseMap

/-- Shared union of deduplicated kernel-table indices for `phiPlainNoGK6` and `phiPlainNoGKLeaf` (built once at startup). -/
def ksPlainNoGKPair : PTKs := PTKs.merge ksPlainNoGK6 (PT.ksOf phiPlainNoGKLeaf)

/-- Shared-context single-pass `γ`-weighted evaluation of BOTH `Φ_{Q0}` and `Φ_{Q1}` at the same 41-var
point `rxy`, building `mkPaired2LFaCtx rxy` & `PTTabs` ONCE and reusing `plain6 ∩ plainL` `loVals` (`58.4%` hit rate). -/
def phiFastPairG (γ : Lvm.FE2) (rxy : List Lvm.FE2) : Lvm.FE2 × Lvm.FE2 :=
  if rxy.length == 41 && fast2LOk6 && fast2LOkLeaf then
    let g2 := mulE γ γ
    let at4 : Array Lvm.FE2 := #[1, γ, g2, g2]
    let fa : ℕ → Lvm.FE2 := fun o => if h : o < 4 then at4[o] else at4.getD (o % 4) 0
    let ctx := mkPaired2LFaCtx rxy
    let tabs := mkPTTabs ksPlainNoGKPair ctx.m ctx.b ctx.sm.lo ctx.st.lo ctx.sb.lo ctx.sm.hi ctx.sb.hi
    let loValsPlain6 := Array.ofFn (n := plainPlan2L6.loPats.size) fun i =>
      prepareGatherFactor (evalLoPat ctx.wLoPlain plainPlan2L6.loPats[i.1])
    let loValsPlainLeaf :=
      if plainLeafReuseOk then buildLoValsReuse ctx.wLoPlain plainPlan2LLeaf.loPats plainLeafReuseMap loValsPlain6
      else Array.ofFn (n := plainPlan2LLeaf.loPats.size) fun i =>
        prepareGatherFactor (evalLoPat ctx.wLoPlain plainPlan2LLeaf.loPats[i.1])
    (evalPaired2LFaCtxSharedWithLoTabs phiPlainNoGK6 phiPlainGK6 plainPlan2L6 phiEven6 evenPlan2L6
       phiOdd6 diagGroups6 fa ctx tabs loValsPlain6,
     evalPaired2LFaCtxWithLoTabs phiPlainNoGKLeaf phiPlainGKLeaf plainPlan2LLeaf phiEvenLeaf evenPlan2LLeaf
       phiOddLeaf phiOdd1Leaf oddPlan2LLeaf odd1Plan2LLeaf diagGroupsLeaf fa ctx tabs loValsPlainLeaf)
  else
    (phiFast6G γ rxy, phiFastLeafG γ rxy)

private theorem pt_noGK_okB_pair (P : PT) (h : P.okB = true) : ({ P with gk := #[] } : PT).okB = true := by
  simp only [PT.okB, PT.kok, Bool.and_eq_true] at h ⊢
  exact ⟨h.1, ⟨⟨⟨h.2.1.1.1, h.2.1.1.2⟩, by simp⟩, h.2.2⟩⟩

theorem phiFastPairG_eq (γ : Lvm.FE2) (rxy : List Lvm.FE2) :
    phiFastPairG γ rxy = (phiG4F phiFast6 γ rxy, phiG4F phiFastLeaf γ rxy) := by
  have hpair : phiFastPairG γ rxy = (phiFast6G γ rxy, phiFastLeafG γ rxy) := by
    unfold phiFastPairG phiFast6G phiFastLeafG evalPaired2LFa evalPaired2LFaShared
      evalPaired2LFaCtx evalPaired2LFaCtxShared
    by_cases h1 : (rxy.length == 41) = true <;> by_cases h2 : fast2LOk6 = true <;>
      by_cases h3 : fast2LOkLeaf = true
    · simp only [h1, h2, h3, Bool.and_self, ↓reduceIte]
      have hlen : rxy.length = 41 := by simpa using h1
      have hok6 : phiPlainNoGK6.okB = true := by
        simp only [fast2LOk6, Bool.and_eq_true] at h2
        exact pt_noGK_okB_pair phiPlainTable6 h2.1.1.1.1.2
      have hokL : phiPlainNoGKLeaf.okB = true := by
        simp only [fast2LOkLeaf, Bool.and_eq_true] at h3
        exact pt_noGK_okB_pair phiPlainTableLeaf h3.1.1.1.1.1.1.1.2
      rw [evalPaired2LFaCtxSharedWithLoTabs_eq phiPlainNoGK6 hok6 ksPlainNoGKPair,
        evalPaired2LFaCtxWithLoTabs_eq phiPlainNoGKLeaf hokL ksPlainNoGKPair]
      · by_cases hr : plainLeafReuseOk = true
        · simp only [hr, ↓reduceIte]
          rw [buildLoValsReuse_eq _ _ _ _ hr]
        · simp only [hr, Bool.false_eq_true, ↓reduceIte]
      · exact hlen
      · exact hlen
    all_goals simp [h1, h2, h3]
  rw [hpair, phiFast6G_eq, phiFastLeafG_eq]
  rfl

end Lvm6.FocusPhi
namespace Lvm6.FocusWire
open RecursionFast Lvm Lvm.T Lvm6 Lvm6.V
open Lvm6.CompactB (Reader Prefix readRows mapOF assocGet?)
def focusShape : Shape := { P17B with
  levels := [⟨26,0,256,21,6,0,0,0⟩,⟨25,0,256,16,4,0,0,0⟩,⟨24,0,256,14,4,0,0,0⟩]
  piLen := 76656
  qS := 1686 }
def widths : List (List Nat) := Lvm6.Focus.mchgBitsList
def bits (tree depth : Nat) : Nat :=
  if depth = 0 then 256 else (widths.getD tree []).getD (depth-1) 0
def masked (b : Nat) (x : Digest) : Digest :=
  Vector.ofFn fun i : Fin 32 =>
    let n := b - 8*i.val
    if n ≥ 8 then x[i] else x[i] &&& ((1 <<< n.toUInt8) - 1)
def readLabel (r : Reader) (b : Nat) : Option (Digest × Reader) :=
  if b < 160 ∨ b > 256 ∨ r.next + b > 8*r.input.size then none else
  let x : Digest := Vector.ofFn fun i : Fin 32 =>
    (extractBitsNat r.input (r.next + 8*i.val) 8).toUInt8
  some (masked b x, {r with next := r.next+b})
def header (tree depth j : Nat) (leaf : Bool) : ByteArray :=
  let tag := (if leaf then 128 else 0) + (bits tree depth - 160)
  let id := Lvm.Bip.mchgNodeId tree depth j
  ⟨#[tag.toUInt8,id.toUInt8,(id/256).toUInt8,(id/65536).toUInt8,(id/16777216).toUInt8]⟩
def leafInputMchg (tree p : Nat) (row : ByteArray) :=
  row ++ header tree (26-tree) p true
def branchInputMchg (tree d j : Nat) (right : Bool) (cur sib : Digest) :=
  let x := Lvm.digestBytes (masked (bits tree (d+1)) cur)
  let y := Lvm.digestBytes sib
  (if right then y ++ x else x ++ y) ++ header tree d j false
def rememberCurrentAux (bw level : Nat) :
    List Prefix → List (Nat × Digest) → Option (List (Nat × Digest))
  | [], known => some known
  | p :: ps, known =>
    let key := p.key level
    let digest := masked bw p.current
    match assocGet? key known with
    | some old => if old != digest then none else rememberCurrentAux bw level ps known
    | none => rememberCurrentAux bw level ps ((key, digest) :: known)

/-- Collect all current-level `bw`-byte trimmed digests keyed by `position >>> level`, verifying consistency. -/
def rememberCurrent (bw level : Nat) (ps : List Prefix) : Option (List (Nat × Digest)) :=
  rememberCurrentAux bw level ps []

private def siblingData (bw level : Nat) (p : Prefix) (known : List (Nat × Digest))
    (r : Reader) : Option (Digest × List (Nat × Digest) × Reader) :=
  let key := p.key level ^^^ 1
  match assocGet? key known with
  | some d => some (d, known, r)
  | none => do
    let (d, next) ← readLabel r bw
    pure (d, (key, d) :: known, next)

def assignSiblings (bw level : Nat) :
    List Prefix → List (Nat × Digest) → Reader → Option (List (Prefix × Digest) × Reader)
  | [], _, r => some ([], r)
  | p :: ps, table, r => do
    let (sibling, known, next) ← siblingData bw level p table r
    let (out, reader) ← assignSiblings bw level ps known next
    pure ((p, sibling) :: out, reader)

def readSiblings (bw level : Nat) (ps : List Prefix) (r : Reader) :
    Option (List (Prefix × Digest) × Reader) := do
  let known ← rememberCurrent bw level ps
  assignSiblings bw level ps known r

def hashLeaf (tree : Nat) (p : Nat × ByteArray) : OProg Prefix :=
  .query (leafInputMchg tree p.1 p.2) fun digest => .ret ⟨p.1, p.2, digest, []⟩

def hashParent (tree ht level : Nat) (p : Prefix × Digest) : OProg Prefix :=
  .query (branchInputMchg tree (ht - 1 - level) (p.1.position >>> (level + 1)) (p.1.position.testBit level)
    p.1.current p.2) fun digest =>
    .ret { p.1 with current := digest, siblingsRev := p.2 :: p.1.siblingsRev }

def climb (tree ht : Nat) : Nat → Nat → List Prefix → Reader → OProg (Option (List Prefix × Reader))
  | 0, _, ps, r => .ret (some (ps, r))
  | left + 1, level, ps, r =>
    let bw := bits tree (ht - 1 - level + 1)
    match readSiblings bw level ps r with
    | none => .ret none
    | some (next, reader) =>
      (mapOF (hashParent tree ht level) next).bind fun hashed => climb tree ht left (level + 1) hashed reader

/-- Decode and authenticate a batch of `ps` openings for tree `tree` of height `ht`, climb depth `depth`,
leaf size `rowBytes`, `zeros` omitted leading zero bytes, and `omitted` recovered bytes per unique leaf row. -/
def openCompressed (tree ht depth rowBytes zeros omitted : Nat) (restoreRow : Nat → Nat → ByteArray → ByteArray)
    (ps : List Nat) (r : Reader) : OProg (Option (List Prefix × Reader)) :=
  match readRows rowBytes zeros omitted restoreRow ps r with
  | none => .ret none
  | some (rows, next) => (mapOF (hashLeaf tree) rows).bind fun heads => climb tree ht depth 0 heads next

def frontBytes : Nat := logicalFrontB


def payloadBytes : Nat := 37000


def pzBC : Nat := shortFrontBytes + payloadBytes


def SizeBC (n : Nat) : Prop := logicalFrontB ≤ n ∧ n ≤ pzBC


def isSizeBC (n : Nat) : Bool := decide (logicalFrontB ≤ n ∧ n ≤ pzBC)


theorem hardCap648 : ∀ size, isSizeBC size = true → size * 10 ≤ 648 * 1024 := by
  intro size hs
  unfold isSizeBC at hs
  have h := of_decide_eq_true hs
  have hpz : pzBC = 58207 := by decide
  omega


def tightExact (r : Reader) : Bool :=
  decide (r.input.size = (r.next + 7) / 8) && decide (r.input.size ≤ payloadBytes)


theorem tightExact_unique {r₁ r₂ : Reader} (hn : r₁.next = r₂.next)
    (t₁ : tightExact r₁ = true) (t₂ : tightExact r₂ = true) : r₁.input.size = r₂.input.size := by
  unfold tightExact at t₁ t₂
  simp only [Bool.and_eq_true, decide_eq_true_eq] at t₁ t₂
  rw [t₁.1, t₂.1, hn]


def regions : List (Nat × Nat × Nat) :=
  [(0, 8200, 0),
   (31048, 36864, 8200),
   (53760, 62320, 14016),
   (76656, 76656, 22576)]


def frames : Array (Nat × Nat) :=
  #[(8200, 22848), (36864, 16896), (62320, 14336)]

def frameSizes : List Nat := [22848, 16896, 14336]


def flagB : Bool := V.flagB


def readField (front : ByteArray) (off size : Nat) : Option ByteArray :=
  match regions.find? fun (start, stop, _) => decide (start ≤ off ∧ off + size ≤ stop) with
  | none => none
  | some (start, _, dest) =>
    let pos := dest + (off - start)
    if pos + size ≤ front.size then some (front.extract pos (pos + size)) else none


def capHitFront (front : ByteArray) (co ht lv p : Nat) (top : Digest) : Bool :=
  let idx := p % 2 ^ ht / 2 ^ (ht - lv)
  if idx < 2 ^ lv then
    match readField front (co + 32 * idx) 32 with
    | none => false
    | some bytes => decide (bytes = Lvm.digestBytes top)
  else false


def encodeOpening (p : Prefix) : ByteArray :=
  p.siblingsRev.reverse.foldl (fun acc d => acc ++ Lvm.digestBytes d) p.row


def encodeOpenings (ps : List Prefix) : ByteArray :=
  ps.foldl (fun acc p => acc ++ encodeOpening p) ByteArray.empty


@[inline] def pushDigest (buf : ByteArray) (d : Digest) : ByteArray :=
  d.toArray.foldl ByteArray.push buf

private theorem foldl_push_list (l : List UInt8) (buf : ByteArray) :
    l.foldl ByteArray.push buf = buf ++ ⟨⟨l⟩⟩ := by
  induction l generalizing buf with
  | nil =>
    change buf = buf ++ ByteArray.empty
    rw [ByteArray.append_empty]
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    apply ByteArray.ext
    rw [← Array.toList_inj]
    simp [ByteArray.data_append, ByteArray.data_push]

theorem pushDigest_eq (buf : ByteArray) (d : Digest) :
    pushDigest buf d = buf ++ Lvm.digestBytes d := by
  unfold pushDigest Lvm.digestBytes
  rw [← Array.foldl_toList]
  exact foldl_push_list d.toArray.toList buf


def encodeOpeningInto (buf : ByteArray) (p : Prefix) : ByteArray :=
  let buf := p.row.copySlice 0 buf buf.size p.row.size false
  p.siblingsRev.reverse.foldl pushDigest buf


def encodeOpeningsFast (cap : Nat) (ps : List Prefix) : ByteArray :=
  ps.foldl encodeOpeningInto (ByteArray.emptyWithCapacity cap)

private theorem foldl_append_shift {α : Type} (f : α → ByteArray) (xs : List α) (a b : ByteArray) :
    xs.foldl (fun acc x => acc ++ f x) (a ++ b) = a ++ xs.foldl (fun acc x => acc ++ f x) b := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, ByteArray.append_assoc]
    exact ih (b ++ f x)

theorem encodeOpeningInto_eq (buf : ByteArray) (p : Prefix) :
    encodeOpeningInto buf p = buf ++ encodeOpening p := by
  unfold encodeOpeningInto encodeOpening
  rw [copySlice_append_end, Nat.zero_add, ByteArray.extract_zero_size]
  have hfn : pushDigest = fun acc d => acc ++ Lvm.digestBytes d :=
    funext fun a => funext fun d => pushDigest_eq a d
  rw [hfn]
  exact foldl_append_shift Lvm.digestBytes p.siblingsRev.reverse buf p.row

theorem encodeOpeningsFast_eq (cap : Nat) (ps : List Prefix) :
    encodeOpeningsFast cap ps = encodeOpenings ps := by
  unfold encodeOpeningsFast encodeOpenings
  have hfn : encodeOpeningInto = fun acc p => acc ++ encodeOpening p :=
    funext fun a => funext fun p => encodeOpeningInto_eq a p
  rw [hfn]
  rfl


def weave (front : ByteArray) (op : Array ByteArray) : ByteArray :=
  front.extract 0 8200 ++ op.getD 0 ByteArray.empty ++
  front.extract 8200 14016 ++ op.getD 1 ByteArray.empty ++
  front.extract 14016 22576 ++ op.getD 2 ByteArray.empty ++
  front.extract 22576 22576


def weaveFast (front : ByteArray) (op : Array ByteArray) : ByteArray :=
  let b0 := op.getD 0 ByteArray.empty
  let b1 := op.getD 1 ByteArray.empty
  let b2 := op.getD 2 ByteArray.empty
  let out := ByteArray.emptyWithCapacity (front.size + b0.size + b1.size + b2.size)
  let out := front.copySlice 0 out out.size 8200 false
  let out := b0.copySlice 0 out out.size b0.size false
  let out := front.copySlice 8200 out out.size 5816 false
  let out := b1.copySlice 0 out out.size b1.size false
  let out := front.copySlice 14016 out out.size 8560 false
  let out := b2.copySlice 0 out out.size b2.size false
  front.copySlice 22576 out out.size 0 false

theorem weaveFast_eq (front : ByteArray) (op : Array ByteArray) :
    weaveFast front op = weave front op := by
  unfold weaveFast weave
  dsimp only
  have hemp : ∀ n, ByteArray.emptyWithCapacity n = ByteArray.empty := fun _ => rfl
  simp only [copySlice_append_end, Nat.zero_add, ByteArray.extract_zero_size, hemp, ByteArray.empty_append]

/-! ## L2 additive last-lane recovery (`240 B -> 256 B`, fold = 4, `finalLen = 260`) -/

namespace L2Recover

@[inline] def le64At (b : ByteArray) (o : Nat) : UInt64 :=
  (b.get! o).toUInt64 ||| ((b.get! (o + 1)).toUInt64 <<< 8) |||
  ((b.get! (o + 2)).toUInt64 <<< 16) ||| ((b.get! (o + 3)).toUInt64 <<< 24) |||
  ((b.get! (o + 4)).toUInt64 <<< 32) ||| ((b.get! (o + 5)).toUInt64 <<< 40) |||
  ((b.get! (o + 6)).toUInt64 <<< 48) ||| ((b.get! (o + 7)).toUInt64 <<< 56)

@[inline] def fkReduce (lo hi : UInt64) : UInt64 :=
  let d := hi ^^^ (hi >>> 63) ^^^ (hi >>> 61) ^^^ (hi >>> 60)
  lo ^^^ d ^^^ (d <<< 1) ^^^ (d <<< 3) ^^^ (d <<< 4)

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

@[inline] def spread64 (x : UInt64) : UInt64 :=
  let x := x &&& 0x00000000FFFFFFFF
  let x := (x ||| (x <<< 16)) &&& 0x0000FFFF0000FFFF
  let x := (x ||| (x <<< 8)) &&& 0x00FF00FF00FF00FF
  let x := (x ||| (x <<< 4)) &&& 0x0F0F0F0F0F0F0F0F
  let x := (x ||| (x <<< 2)) &&& 0x3333333333333333
  (x ||| (x <<< 1)) &&& 0x5555555555555555

@[inline] def fkSq (a : UInt64) : UInt64 :=
  fkReduce (spread64 a) (spread64 (a >>> 32))

@[inline] def fkMulK (a b rb : UInt64) : UInt64 :=
  fkReduce (bmul64 a b) (rev64 (bmul64 (rev64 a) rb) >>> 1)

@[inline] def fkMul (a b : UInt64) : UInt64 :=
  fkMulK a b (rev64 b)

@[inline] def e2Mul (ar ai br bi : UInt64) : UInt64 × UInt64 :=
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
  (fkReduce rl rh, fkReduce (lm ^^^ rl ^^^ (l1 <<< 1)) (mh ^^^ ((p1h <<< 1) ||| (l1 >>> 63))))

structure Rnd2 where
  ar : UInt64
  ai : UInt64
  br : UInt64
  bi : UInt64

structure Ctx where
  coeffsRe : Array UInt64
  coeffsIm : Array UInt64
  r0 : Rnd2
  r1 : Rnd2
  r2 : Rnd2
  r3 : Rnd2

def takeRound (xs : List NV) : Option (Rnd2 × List NV) :=
  match xs with
  | .draw dBeta :: .draw dAlpha :: rest =>
    let ab := Lvm.digestBytes dAlpha
    let bb := Lvm.digestBytes dBeta
    some (⟨le64At ab 0, le64At ab 8, le64At bb 0, le64At bb 8⟩, rest.drop 5)
  | _ => none


def coeffRawOff : Nat := 58152


def coeffFrontOff : Nat := 18408


def roundsSkip : Nat := 5 + 260


def buildCtx (front : ByteArray) (acc : List NV) : Ctx :=
  let cre := Array.ofFn fun j : Fin 260 => le64At front (coeffFrontOff + 16 * j.val)
  let cim := Array.ofFn fun j : Fin 260 => le64At front (coeffFrontOff + 8 + 16 * j.val)
  let z : Rnd2 := ⟨0, 0, 0, 0⟩
  match takeRound (acc.drop roundsSkip) with
  | none => ⟨cre, cim, z, z, z, z⟩
  | some (r3, rest3) =>
    match takeRound rest3 with
    | none => ⟨cre, cim, z, z, z, z⟩
    | some (r2, rest2) =>
      match takeRound rest2 with
      | none => ⟨cre, cim, z, z, z, z⟩
      | some (r1, rest1) =>
        match takeRound rest1 with
        | none => ⟨cre, cim, z, z, z, z⟩
        | some (r0, _) => ⟨cre, cim, r0, r1, r2, r3⟩

def nw9 (a : UInt64) : Array UInt64 × Array UInt64 :=
  let v0 := a
  let v1 := fkSq v0 ^^^ fkMul 0x0000000000000001 v0
  let v2 := fkSq v1 ^^^ fkMul 0x5d57376e5f9a7d08 v1
  let v3 := fkSq v2 ^^^ fkMul 0x5de204c693f45760 v2
  let v4 := fkSq v3 ^^^ fkMul 0xee05d455856c58a6 v3
  let v5 := fkSq v4 ^^^ fkMul 0x42ce19e1636efc4a v4
  let v6 := fkSq v5 ^^^ fkMul 0x11b3831d0c9aed88 v5
  let v7 := fkSq v6 ^^^ fkMul 0xaf271db45482960b v6
  let v8 := fkSq v7 ^^^ fkMul 0x55fcb900a94fe5a9 v7
  let w0 := v0
  let w1 := fkMul v1 0x07580a2c50a25052
  let w2 := fkMul v2 0x5eac2bf32a6ea8e0
  let w3 := fkMul v3 0xa9d44ed1d10b7866
  let w4 := fkMul v4 0xf7aefc57c539606c
  let w5 := fkMul v5 0xad765a18545d7390
  let w6 := fkMul v6 0xf437d2cbb76142e1
  let w7 := fkMul v7 0xaf48f66b9bfcc71a
  let w8 := fkMul v8 0xb3180035ec2fd383
  (#[w0, w1, w2, w3, w4, w5, w6, w7, w8],
   #[rev64 w0, rev64 w1, rev64 w2, rev64 w3, rev64 w4, rev64 w5, rev64 w6, rev64 w7, rev64 w8])

def novelFoldK (w rw cs : Array UInt64) : Nat → Nat → Nat → UInt64
  | 0, _, base => cs.getD base 0
  | bits + 1, half, base =>
    let lo := novelFoldK w rw cs bits (half >>> 1) base
    let hi := novelFoldK w rw cs bits (half >>> 1) (base + half)
    lo ^^^ fkMulK hi (w.getD bits 0) (rw.getD bits 0)

@[inline] def evalPFinalCoord8 (w rw cs : Array UInt64) : UInt64 :=
  let lo := novelFoldK w rw cs 8 128 0
  let w0 := w.getD 0 0; let rw0 := rw.getD 0 0
  let w1 := w.getD 1 0; let rw1 := rw.getD 1 0
  let w01 := fkMulK w0 w1 rw1
  let h0 := cs.getD 256 0
  let h1 := fkMulK (cs.getD 257 0) w0 rw0
  let h2 := fkMulK (cs.getD 258 0) w1 rw1
  let h3 := fkMulK (cs.getD 259 0) w01 (rev64 w01)
  let hi := h0 ^^^ h1 ^^^ h2 ^^^ h3
  lo ^^^ fkMulK hi (w.getD 8 0) (rw.getD 8 0)

@[inline] def u128Bytes (re im : UInt64) : ByteArray :=
  ⟨#[re.toUInt8, (re >>> 8).toUInt8, (re >>> 16).toUInt8, (re >>> 24).toUInt8,
     (re >>> 32).toUInt8, (re >>> 40).toUInt8, (re >>> 48).toUInt8, (re >>> 56).toUInt8,
     im.toUInt8, (im >>> 8).toUInt8, (im >>> 16).toUInt8, (im >>> 24).toUInt8,
     (im >>> 32).toUInt8, (im >>> 40).toUInt8, (im >>> 48).toUInt8, (im >>> 56).toUInt8]⟩


def recoverTail (ctx : Ctx) (p : Nat) (raw : ByteArray) : ByteArray :=
  let x := (Lvm6.Subfield32.encode p).toUInt64
  let rx := rev64 x
  let (w, rw) := nw9 x
  let evalRe := evalPFinalCoord8 w rw ctx.coeffsRe
  let evalIm := evalPFinalCoord8 w rw ctx.coeffsIm
  let c0r := ctx.r0.ar ^^^ fkMulK ctx.r0.br x rx; let c0i := ctx.r0.ai ^^^ fkMulK ctx.r0.bi x rx
  let c1r := ctx.r1.ar ^^^ fkMulK ctx.r1.br x rx; let c1i := ctx.r1.ai ^^^ fkMulK ctx.r1.bi x rx
  let c2r := ctx.r2.ar ^^^ fkMulK ctx.r2.br x rx; let c2i := ctx.r2.ai ^^^ fkMulK ctx.r2.bi x rx
  let c3r := ctx.r3.ar ^^^ fkMulK ctx.r3.br x rx; let c3i := ctx.r3.ai ^^^ fkMulK ctx.r3.bi x rx
  let pair (u : Nat) : UInt64 × UInt64 :=
    let off := 32 * u
    let (pr, pi) := e2Mul c0r c0i (le64At raw off) (le64At raw (off + 8))
    if u == 7 then (pr, pi)
    else (le64At raw (off + 16) ^^^ pr, le64At raw (off + 24) ^^^ pi)
  let q (u : Nat) : UInt64 × UInt64 :=
    let (lr, li) := pair (2 * u)
    let (hr, hi) := pair (2 * u + 1)
    let (pr, pi) := e2Mul c1r c1i lr li
    (hr ^^^ pr, hi ^^^ pi)
  let o (u : Nat) : UInt64 × UInt64 :=
    let (lr, li) := q (2 * u)
    let (hr, hi) := q (2 * u + 1)
    let (pr, pi) := e2Mul c2r c2i lr li
    (hr ^^^ pr, hi ^^^ pi)
  let (lr, li) := o 0
  let (hr, hi) := o 1
  let (pr, pi) := e2Mul c3r c3i lr li
  u128Bytes (evalRe ^^^ hr ^^^ pr) (evalIm ^^^ hi ^^^ pi)

end L2Recover


structure RowRecovery where
  bytes : Nat
  fill : Nat → Nat → ByteArray → ByteArray


def leaves0FrontOff : Nat := 8200


def leaves1FrontOff : Nat := 14016


def rowRecoveryOf (front _payload : ByteArray) (acc : List NV) (i : Nat) : RowRecovery :=
  if i = 0 then
    ⟨256, fun idx _ _ => front.extract (leaves0FrontOff + 256 * idx) (leaves0FrontOff + 256 * (idx + 1))⟩
  else if i = 1 then
    ⟨256, fun idx _ _ => front.extract (leaves1FrontOff + 256 * idx) (leaves1FrontOff + 256 * (idx + 1))⟩
  else if i = 2 then
    let ctx := L2Recover.buildCtx front acc
    ⟨16, fun _ p raw => raw ++ L2Recover.recoverTail ctx p raw⟩
  else
    ⟨0, fun _ _ raw => raw⟩

/-! ## Compact driver -/

structure Driver where
  cursor : NS
  read : Reader
  openings : Array ByteArray

abbrev Decoded := Proof × Array ByteArray × List NV
abbrev StepC := Driver → (Driver → OProg (Option Decoded)) → OProg (Option Decoded)

def primsC (front : ByteArray) (levs : List Lev) : Prims StepC where
  skip := fun s k => k s
  seq := fun a b s k => a s fun s' => b s' k
  rd := fun w s k =>
    let old := s.cursor
    match readField front old.off w with
    | none => .ret none
    | some bytes =>
      let cursor := { old with
        off := old.off + w
        nr := old.nr + 1
        buf := old.buf ++ bytes
        acc := .rd old.off w :: old.acc }
      k { s with cursor := cursor }
  draw := fun chk upd s k =>
    let old := s.cursor
    if 32 + old.buf.size ≤ queryCap then
      .query (Lvm.digestBytes old.st ++ old.buf) fun a =>
        let N := Lvm.answerBits a
        if chk N then
          let cursor := { old with
            st := a
            buf := ByteArray.empty
            ps := upd old.ps N
            acc := .draw a :: old.acc }
          k { s with cursor := cursor }
        else .ret none
    else .ret none
  cap := fun ht w s k =>
    let old := s.cursor
    let size := 32 * 2 ^ capOfL levs ht w
    match readField front old.off size with
    | none => .ret none
    | some bytes =>
      let cursor := { old with
        off := old.off + size
        buf := old.buf ++ bytes
        caps := old.caps ++ [(old.off, ht, w)]
        acc := .cap ht w :: old.acc }
      k { s with cursor := cursor }
  reset := fun s k => k { s with cursor := { s.cursor with ps := [] } }
  opn := fun i s k =>
    let old := s.cursor
    match old.caps[i]?, frames[i]? with
    | some (co, ht, wd), some f =>
      let lv := capOfL levs ht wd
      let oc := occL levs ht wd
      let lb := 8 * min oc wd
      let path := ht - lv
      let record := lb + 32 * path
      if s.openings.size ≠ i ∨ old.off ≠ f.1 ∨ old.ps.length > 32 ∨ path > 26 then .ret none
      else
        let tail := rowRecoveryOf front s.read.input old.acc i
        (openCompressed i ht path lb 0 tail.bytes tail.fill old.ps s.read).bind fun result =>
          match result with
          | none => .ret none
          | some (opened, next) =>
            if opened.all (fun o => decide (o.row.size = lb ∧ o.position < 2 ^ ht) &&
                capHitFront front co ht lv o.position o.current) then
              let output := encodeOpeningsFast f.2 opened
              if output.size ≠ f.2 ∨ output.size ≠ old.ps.length * record then .ret none
              else
                let os := (List.range old.ps.length).map fun idx => old.off + idx * record
                let updated := { old with
                  off := old.off + output.size
                  acc := .rows i old.ps wd oc lb os :: old.acc }
                k { cursor := updated, read := next, openings := s.openings.push output }
            else .ret none
    | _, _ => .ret none

def finishC (front : ByteArray) (F : ByteArray → List NV → Bool) (s : Driver) : OProg (Option Decoded) :=
  if s.openings.toList.map ByteArray.size ≠ frameSizes ∨ s.cursor.off ≠ focusShape.piLen ∨
      s.read.restZero = false ∨ tightExact s.read = false then .ret none
  else
    let raw := weaveFast front s.openings
    .ret (if F raw s.cursor.acc then some (raw, s.openings, s.cursor.acc) else none)

def verifyCompactWith (sh : VShape) (F : ByteArray → List NV → Bool)
    (vk c : Digest) (front payload : Proof) : OProg (Option Decoded) :=
  if front.size = frontBytes ∧ V.hdrLen sh ≤ frontBytes then
    let header := front.extract 0 (V.hdrLen sh)
    if hdrOkWithM Cert.magicB leafStmtF nodeStmtF sh.nStar vk c header &&
        decide (32 + V.hdrLen sh ≤ queryCap) then
      .query q0Q fun a₀ =>
        .query (Lvm.digestBytes a₀ ++ header) fun st =>
          let cursor : NS := ⟨V.hdrLen sh, ByteArray.empty, st, [], [], [], 0⟩
          let initial : Driver := ⟨cursor, ⟨payload, 0⟩, #[]⟩
          (primsC front sh.levs).walk sh.levs sh.sched initial (finishC front F)
    else .ret none
  else .ret none


theorem shape_checked : shapeOKB focusShape = true ∧ fsLenOKB focusShape = true := by decide +kernel
theorem shape_size : piLenOfB focusShape = focusShape.piLen := by decide +kernel
theorem shape_queries : qSOfB focusShape = focusShape.qS := by decide +kernel
theorem frames_size : frameSizes.sum + logicalFrontB = focusShape.piLen := by decide +kernel
end Lvm6.FocusWire
namespace Lvm6.Subfield32.Fast.FocusWire
open Lvm6.V
open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V Lvm.Typed Lvm.Loop Lvm.M3
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.Ty (TInst6 phiVarsE gTau gZero gGamma gWire gKappa selBitsE)
open Lvm6.Tower32 (FrobBundleF32 liftTowerF frobCombineF betaFE2 invOnePlusGFE2 frobFE2 invFrobFE2 tau32FE2 sigma32FK)
open Finset
def fWhirPBD (clDot8 : List FE2 → List FE2 → List FE2 → Array FE2 → FE2) (v : FE2) : VF Bool :=
  VF.bind (fRoundsT 360020506274909 6) fun rs0 =>
  VF.bind (fTail2 6 25 32 0 (2 ^ 64) 15 (Lvm6.Focus.queryT.getD 0 0) 5 21 248372323717621 (posListF 26 4 21) (valsMidFB32 true 16 6 26 4 21 rs0)) fun o0 =>
  let α0 := alphasF 6 rs0
  let lam0 := o0.lam
  let σ1 := gluedCF2 (foldsCF 6 rs0 v) o0.y o0.y' lam0 o0.cSum
  VF.bind (fRoundsT 360231628976896 4) fun rs1 =>
  VF.bind (fTail2 4 24 32 1 (2 ^ 64) 11 (Lvm6.Focus.queryT.getD 1 0) 3 16 393163008025943 (posListF 25 5 16) (valsMidFB32 false 12 4 25 5 16 rs1)) fun o1 =>
  let α1 := alphasF 4 rs1
  let lam1 := o1.lam
  let σ2 := gluedCF2 (foldsCF 4 rs1 σ1) o1.y o1.y' lam1 o1.cSum
  VF.bind (fRoundsT 365410141677077 4) fun rs2 =>
  VF.bind (fE2Reads 260) fun s =>
  VF.bind fSep fun _ =>
  VF.bind (fGrpT (Lvm6.Focus.queryT.getD 2 0) 2) fun qv2 =>
  VF.bind (fQuery 2 (posListF 24 5 14 qv2)) fun r2 => fun π tr =>
    if finRowsOKBW 4 24 5 14 8 π rs2 s qv2 r2 then
      let α2 := alphasF 4 rs2
      let lo := α1 ++ α2
      let sA := s.toArray
      let g1 := glueDot8 4 16 o1.zv lam1 (posNF 25 5 o1.qv) α2 sA
      let g0 := glueDot8 8 21 o0.zv lam0 (posNF 26 4 o0.qv) lo sA
      let base := clDot8 lo α0 s sA
      some (decide (base + g0 + g1 = foldsCF 4 rs2 σ2), tr)
    else none

def fRestBD (i : ProgB.InstB) (ev0 : List FE2 → FE2) (evPairG : FE2 → List FE2 → FE2 × FE2)
    (c0 c1 : List FE2 × FE2) : VF Bool :=
  VF.bind (VBMulti.fSpCaller6MultiBF 13) fun spF =>
  VF.bind (fE2Samples gC1 (12 + 1 + 5)) fun kc =>
  VF.bind (fTypedProgBBD i.Ti0 i.Ti1 ev0 evPairG i.pwA i.pwB (i.acc.1.map FE2.ofE2, FE2.ofE2 i.acc.2)) fun o =>
  VF.bind (fE2Sample 2) fun μ =>
  VF.bind (fE2Reads 31) fun ts =>
  VF.guard (decide (1 + 4 ≤ P17B.J₀)) <|
  VF.guard (decide (Params17BS.admitsT ((P17B.J₀ + 1) * P17B.L₀) Params17BS.batchT = true ∧
      Params17BS.batchT ≤ 2 ^ 64)) <|
  VF.bind (VF.bind fSample fun _ => VF.pure ()) fun _ =>
  VF.bind fRead fun _ =>
  VF.bind (fSamples 13) fun as =>
  VF.guard (powHeadT Params17BS.batchT as) <|
  let ro := ringOutB1F as
  let t0 := spF.sp1.value + m2B μ spF.sp2.value + m2B (m2B μ μ) o.wEval + ∑ j : Fin 31, frobFE2 (j.1 + 1) (ts.getD j.1 0)
  let vFrob := ∑ p : Fin 4, ∑ q : Fin 8, ro.1.1.getD p.1 0 * ro.1.2.getD q.1 0 *
    (if 8 * p.1 + q.1 = 0 then t0 else ts.getD (8 * p.1 + q.1 - 1) 0)
  let clV := dotF (powersF ro.2 5)
    [c0.2, c1.2, vFrob,
      invOnePlusGFE2 * 0,
      invOnePlusGFE2 * sumF o.rv]
  let clDot8 : List FE2 → List FE2 → List FE2 → Array FE2 → FE2 := fun lo hi s sA =>
    let lo7 := lo.tail
    let tf := 1 + betaFE2 + lo.headD 0
    let hiTab := eqKernelAFB hi
    let d0 := pcDot8Safe c0.1 lo hi s sA
    let d1 := pcDot8Safe c1.1 lo hi s sA
    let dFrob := frobDot8Fact spF o μ ro.1.1 ro.1.2 lo hi s sA
    let dLink := m2B tf (cLinkDot8_21 kc lo7 hi hiTab s sA)
    let dReg := m2B tf (regTotalDot8_21 o.ry o.c0 o.c1 lo7 hi hiTab s sA)
    dotF (powersF ro.2 5) [d0, d1, dFrob, dLink, dReg]
  fWhirPBD clDot8 clV

def fProgBD (iB : Hdr → ProgB.InstB) (ev0 : List FE2 → FE2) (evPairG : FE2 → List FE2 → FE2 × FE2) (x : Hdr) : VF Bool :=
  VF.bind fCommitBD fun c => fRestBD (iB x) ev0 evPairG c.1 c.2

def FBcBD (iB : Hdr → ProgB.InstB) (ev0 : List FE2 → FE2) (evPairG : FE2 → List FE2 → FE2 × FE2)
    (π : ByteArray) (acc : List NV) : Bool :=
  match fProgBD iB ev0 evPairG (hdrView P17B (hdrBytesB π)) π acc.reverse with
  | some (b, []) => b
  | _ => false


end Lvm6.Subfield32.Fast.FocusWire
namespace Lvm6.FocusWire
open RecursionFast Lvm Lvm.T Lvm6 Lvm6.V
def verify : Lvm.T.SProg := fun vk c π =>
  if V.flagB = true then
    if isSizeBC π.size = true then
     match expandFront π with
     | none => .ret false
     | some front =>
      (verifyCompactWith (toVB focusShape)
        (Lvm6.Subfield32.Fast.FocusWire.FBcBD iBfast phiFast6 Lvm6.FocusPhi.phiFastPairG)
        vk c front (π.extract shortFrontBytes π.size)).bind fun r => .ret r.isSome
    else .ret false
  else .ret false
open Lvm6.CompactB (Reader Prefix readRows evalOracle mapOF_eq mapO evalOracle_mapO readRowsAux_props)
theorem assignSiblings_firsts (bw level : Nat) (ps : List Prefix) (tbl : List (Nat × Digest))
    (r : Reader) (out : List (Prefix × Digest)) (next : Reader)
    (ok : assignSiblings bw level ps tbl r = some (out, next)) :
    out.map Prod.fst = ps := by
  induction ps generalizing tbl r out next with
  | nil => cases ok; rfl
  | cons p ps ih =>
    cases hsib : siblingData bw level p tbl r with
    | none => simp [assignSiblings, hsib] at ok
    | some entry =>
      obtain ⟨sibling, known, reader⟩ := entry
      cases htail : assignSiblings bw level ps known reader with
      | none => simp [assignSiblings, hsib, htail] at ok
      | some entry =>
        obtain ⟨os, r'⟩ := entry
        simp [assignSiblings, hsib, htail] at ok
        obtain ⟨rfl, rfl⟩ := ok
        simp [ih known reader os r' htail]

theorem readSiblings_firsts (bw level : Nat) (ps : List Prefix) (r : Reader)
    (out : List (Prefix × Digest)) (next : Reader)
    (ok : readSiblings bw level ps r = some (out, next)) :
    out.map Prod.fst = ps := by
  obtain ⟨known, _, h⟩ := Option.bind_eq_some_iff.mp ok
  exact assignSiblings_firsts bw level ps known r out next h

/-! ## Query count bound -/

theorem climb_queries_le (H : ByteArray → Digest) (tree ht : Nat) :
    ∀ (left level : Nat) (ps : List Prefix) (r : Reader),
      ((climb tree ht left level ps r).queries H).length ≤ ps.length * left
  | 0, _, _, _ => by simp [climb, OProg.queries]
  | left + 1, level, ps, r => by
    unfold climb
    rw [mapOF_eq]
    dsimp only
    cases hs : readSiblings (bits tree (ht - 1 - level + 1)) level ps r with
    | none => simp [OProg.queries]
    | some pair =>
      obtain ⟨next, reader⟩ := pair
      have hlen : next.length = ps.length := by
        have := congrArg List.length (readSiblings_firsts _ level ps r next reader hs)
        simpa using this
      rw [Lvm6.CompactB.OProg.queries_bind]
      have hm := evalOracle_mapO H (hashParent tree ht level) next (fun _ => by simp [hashParent, OProg.queries])
      have ih := climb_queries_le H tree ht left (level + 1)
        (evalOracle H (mapO (hashParent tree ht level) next)) reader
      rw [hm.2, hlen] at ih
      rw [hm.1, hlen]
      have : ps.length + ps.length * left = ps.length * (left + 1) := by ring
      omega

theorem openCompressed_queries_le (H : ByteArray → Digest) (tree ht depth rowBytes zeros omitted : Nat)
    (restoreRow : Nat → Nat → ByteArray → ByteArray) (ps : List Nat) (r : Reader) :
    ((openCompressed tree ht depth rowBytes zeros omitted restoreRow ps r).queries H).length ≤ ps.length * (1 + depth) := by
  unfold openCompressed
  rw [mapOF_eq]
  cases hr : readRows rowBytes zeros omitted restoreRow ps r with
  | none => simp [OProg.queries]
  | some pair =>
    obtain ⟨rows, next⟩ := pair
    have hlen : rows.length = ps.length := by
      have := congrArg List.length (readRowsAux_props rowBytes zeros omitted restoreRow 0 ps [] r rows next hr).1
      simpa using this
    rw [Lvm6.CompactB.OProg.queries_bind]
    have hm := evalOracle_mapO H (hashLeaf tree) rows (fun _ => by simp [hashLeaf, OProg.queries])
    have hc := climb_queries_le H tree ht depth 0 (evalOracle H (mapO (hashLeaf tree) rows)) next
    rw [hm.2, hlen] at hc
    rw [hm.1, hlen]
    have : ps.length + ps.length * depth = ps.length * (1 + depth) := by ring
    omega

def qItemC (levs : List Lev) : Item → Nat
  | .E _ | .K _ | .cap _ => 0
  | .G _ | .B => 1
  | .D k => k
  | .pos i _ => 1 + (levs.getD i default).cnts.tail.length
  | .«open» _ => 1600

def qSchedC (levs : List Lev) (s : List Item) : Nat :=
  (s.map (qItemC levs)).sum

theorem qSchedC_P17B : 2 + qSchedC (levsB focusShape) (sched6B focusShape) ≤ qVlvm := by
  decide +kernel

private theorem queries_rep_le (H : ByteArray → Digest) (P : Prims StepC)
    (hseq : P.seq = fun a b s k => a s fun s' => b s' k)
    (hskip : P.skip = fun s k => k s)
    (f : StepC) (c : Nat) (hf : ∀ s k B, (∀ s', ((k s').queries H).length ≤ B) → ((f s k).queries H).length ≤ c + B) :
    ∀ m s k B, (∀ s', ((k s').queries H).length ≤ B) → ((P.rep f m s k).queries H).length ≤ m * c + B
  | 0, s, k, B, hk => by
    simp only [Prims.rep, hskip, Nat.zero_mul, Nat.zero_add]; exact hk s
  | m + 1, s, k, B, hk => by
    simp only [Prims.rep, hseq]
    have h1 := hf s (fun s' => P.rep f m s' k) (m * c + B) (fun s' => queries_rep_le H P hseq hskip f c hf m s' k B hk)
    have h2 : c + (m * c + B) = (m + 1) * c + B := by ring
    omega

private theorem queries_draw_le (H : ByteArray → Digest) (front : ByteArray) (levs : List Lev)
    (chk : Nat → Bool) (upd : List Nat → Nat → List Nat) (s : Driver) (k : Driver → OProg (Option Decoded)) (B : Nat)
    (hk : ∀ s', ((k s').queries H).length ≤ B) :
    (((primsC front levs).draw chk upd s k).queries H).length ≤ 1 + B := by
  simp only [primsC]
  split
  · simp only [OProg.queries, List.length_cons]
    by_cases hc : chk (Lvm.answerBits (H (Lvm.digestBytes s.cursor.st ++ s.cursor.buf))) = true
    · rw [ite_eq_left hc]; rw [Nat.add_comm 1 B]; exact Nat.succ_le_succ (hk _)
    · rw [ite_eq_right hc]; simp [OProg.queries]
  · simp [OProg.queries]

private theorem queries_rd_le (H : ByteArray → Digest) (front : ByteArray) (levs : List Lev)
    (w : Nat) (s : Driver) (k : Driver → OProg (Option Decoded)) (B : Nat)
    (hk : ∀ s', ((k s').queries H).length ≤ B) :
    (((primsC front levs).rd w s k).queries H).length ≤ 0 + B := by
  simp only [primsC, Nat.zero_add]
  cases readField front s.cursor.off w with
  | none => simp [OProg.queries]
  | some bs => exact hk _

private theorem queries_posRest_le (H : ByteArray → Digest) (front : ByteArray) (levs : List Lev) (ht : Nat) :
    ∀ (cs : List Nat) (s : Driver) (k : Driver → OProg (Option Decoded)) (B : Nat),
      (∀ s', ((k s').queries H).length ≤ B) →
      (((primsC front levs).posRest ht cs s k).queries H).length ≤ cs.length + B
  | [], s, k, B, hk => by simp only [Prims.posRest, primsC, List.length_nil, Nat.zero_add]; exact hk s
  | c :: cs, s, k, B, hk => by
    simp only [Prims.posRest, List.length_cons]
    have h1 := queries_draw_le H front levs tt (addPs ht c) s
      (fun s' => (primsC front levs).posRest ht cs s' k) (cs.length + B)
      (fun s' => queries_posRest_le H front levs ht cs s' k B hk)
    exact h1.trans (by omega)

theorem queries_itemC_le (H : ByteArray → Digest) (front : ByteArray) (levs : List Lev)
    (item : Item) (s : Driver) (k : Driver → OProg (Option Decoded)) (B : Nat)
    (hk : ∀ s', ((k s').queries H).length ≤ B) :
    (((primsC front levs).item levs item s k).queries H).length ≤ qItemC levs item + B := by
  cases item with
  | E n =>
    simpa [Prims.item, qItemC] using
      queries_rep_le H (primsC front levs) rfl rfl ((primsC front levs).rd 16) 0
        (queries_rd_le H front levs 16) n s k B hk
  | K n =>
    simpa [Prims.item, qItemC] using
      queries_rep_le H (primsC front levs) rfl rfl ((primsC front levs).rd 8) 0
        (queries_rd_le H front levs 8) n s k B hk
  | cap i =>
    simp only [Prims.item, primsC, qItemC, Nat.zero_add]
    cases readField front s.cursor.off (32 * 2 ^ capOfL levs (levs.getD i default).ht (levs.getD i default).wd) with
    | none => simp [OProg.queries]
    | some bs => exact hk _
  | B =>
    simpa [Prims.item, qItemC] using queries_draw_le H front levs tt keepPs s k B hk
  | G g =>
    simpa [Prims.item, primsC, qItemC] using
      queries_rd_le H front levs 8 s (fun s' => (primsC front levs).draw (pw g) keepPs s' k) (1 + B)
        (fun s' => queries_draw_le H front levs (pw g) keepPs s' k B hk)
  | D n =>
    simpa [Prims.item, qItemC] using
      queries_rep_le H (primsC front levs) rfl rfl ((primsC front levs).draw tt keepPs) 1
        (queries_draw_le H front levs tt keepPs) n s k B hk
  | pos i g =>
    simp only [Prims.item, qItemC]
    have h1 := queries_rd_le H front levs 8 { s with cursor := { s.cursor with ps := [] } }
      (fun s' => (primsC front levs).draw (pw g) (addPs (levs.getD i default).ht ((levs.getD i default).cnts.headD 0)) s'
        (fun s'' => (primsC front levs).posRest (levs.getD i default).ht (levs.getD i default).cnts.tail s'' k))
      (1 + ((levs.getD i default).cnts.tail.length + B))
      (fun s' => queries_draw_le H front levs (pw g) _ s' _ _
        (fun s'' => queries_posRest_le H front levs _ _ s'' k B hk))
    exact h1.trans (by omega)
  | «open» i =>
    simp only [Prims.item, primsC, qItemC]
    cases hc : s.cursor.caps[i]? with
    | none => simp [OProg.queries]
    | some capInfo =>
      obtain ⟨co, ht, wd⟩ := capInfo
      cases hf : frames[i]? with
      | none => simp [OProg.queries]
      | some f =>
        dsimp only
        split
        · simp [OProg.queries]
        · rename_i hok
          have hps : s.cursor.ps.length ≤ 32 := by omega
          have hpath : ht - capOfL levs ht wd ≤ 26 := by omega
          rw [Lvm6.CompactB.OProg.queries_bind]
          let tail := rowRecoveryOf front s.read.input s.cursor.acc i
          have hq := openCompressed_queries_le H i ht (ht - capOfL levs ht wd) (8 * min (occL levs ht wd) wd)
            0 tail.bytes tail.fill s.cursor.ps s.read
          have hmul : s.cursor.ps.length * (1 + (ht - capOfL levs ht wd)) ≤ 1600 := by nlinarith
          have hq1600 : (OProg.queries H (openCompressed i ht (ht - capOfL levs ht wd)
              (8 * min (occL levs ht wd) wd) 0 tail.bytes tail.fill s.cursor.ps s.read)).length ≤ 1600 := hq.trans hmul
          apply Nat.add_le_add hq1600
          cases evalOracle H (openCompressed i ht (ht - capOfL levs ht wd) (8 * min (occL levs ht wd) wd)
              0 tail.bytes tail.fill s.cursor.ps s.read) with
          | none => simp [OProg.queries]
          | some pair =>
            dsimp only
            split
            · split
              · simp [OProg.queries]
              · exact hk _
            · simp [OProg.queries]

theorem queries_walkC_le (H : ByteArray → Digest) (front : ByteArray) (levs : List Lev) :
    ∀ (sched : List Item) (s : Driver) (k : Driver → OProg (Option Decoded)) (B : Nat),
      (∀ s', ((k s').queries H).length ≤ B) →
      (((primsC front levs).walk levs sched s k).queries H).length ≤ qSchedC levs sched + B
  | [], s, k, B, hk => by
    simp only [Prims.walk, primsC, qSchedC, List.map_nil, List.sum_nil, Nat.zero_add]; exact hk s
  | it :: rest, s, k, B, hk => by
    simp only [Prims.walk, qSchedC, List.map_cons, List.sum_cons]
    have h1 := queries_itemC_le H front levs it s
      (fun s' => (primsC front levs).walk levs rest s' k) (qSchedC levs rest + B)
      (fun s' => queries_walkC_le H front levs rest s' k B hk)
    exact Nat.le_trans h1 (by simp [qSchedC, Nat.add_assoc])

theorem queries_VSBcompact (H : ByteArray → Digest) (vk c : Digest) (π : Proof) :
    ((verify vk c π).queries H).length ≤ qVlvm := by
  unfold verify
  generalize (Lvm6.Subfield32.Fast.FocusWire.FBcBD iBfast phiFast6 Lvm6.FocusPhi.phiFastPairG) = F
  split
  · split
    · cases hexp : expandFront π with
      | none => simp [OProg.queries]
      | some front =>
        dsimp only
        rw [Lvm6.CompactB.OProg.queries_bind]
        simp only [OProg.queries, List.length_nil, Nat.add_zero]
        unfold verifyCompactWith
        split
        · dsimp only
          split
          · simp only [OProg.queries, List.length_cons]
            have h1 := queries_walkC_le H front (toVB focusShape).levs (toVB focusShape).sched
              ⟨⟨V.hdrLen (toVB focusShape), ByteArray.empty,
                H (Lvm.digestBytes (H q0Q) ++ front.extract 0 (V.hdrLen (toVB focusShape))), [], [], [], 0⟩,
               ⟨π.extract shortFrontBytes π.size, 0⟩, #[]⟩
              (finishC front F) 0
              (fun s' => by unfold finishC; split <;> simp [OProg.queries])
            have h2 := qSchedC_P17B
            change ((primsC front (levsB focusShape)).walk (levsB focusShape) (sched6B focusShape) _ _ |>.queries H).length + 1 + 1 ≤ qVlvm
            have h1' : ((primsC front (levsB focusShape)).walk (levsB focusShape) (sched6B focusShape) _ _ |>.queries H).length ≤
                qSchedC (levsB focusShape) (sched6B focusShape) + 0 := h1
            omega
          · simp [OProg.queries]
        · simp [OProg.queries]
    · simp [OProg.queries]
  · simp [OProg.queries]


#print axioms queries_VSBcompact
#print axioms verify
end Lvm6.FocusWire

namespace Lvm6.FocusWire
theorem protocol_parameters :
    (focusShape.levels.map (·.nOpen) = Focus.queries) ∧
    (focusShape.levels.map (·.ht) = widths.map List.length) ∧
    (focusShape.levels.map (·.fold) = [6, 4, 4]) ∧
    (CostBasis.levels = Params17BS.levels) ∧
    (CostBasis.lamT = Params17BS.lamT) ∧
    (CostBasis.foldT = Params17BS.foldT) ∧
    (CostBasis.batchT = Params17BS.batchT) ∧
    ((List.range 3).all (fun i => Params17BS.queryOKT (Params17BS.lvAt i)
      (Focus.deltaA i) (focusShape.lvl i).nOpen Params17BS.oodSamples (Params17BS.nextList i)
      (Focus.queryT.getD i 0)) = true) := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  decide +kernel
#print axioms protocol_parameters
end Lvm6.FocusWire

namespace Lvm6.FocusPhi
open RecursionFast Lvm Lvm.T Lvm6 Lvm6.V
theorem arithmetic_eq (hfl : V.flagB = true) :
    Lvm6.Subfield32.Fast.FocusWire.FBcBD iBfast phiFast6 phiFastPairG =
    Lvm6.Subfield32.SpecB.FBspec iBdep tyCdep := by
  have hf' : (guard6 && Lvm6.Leaf.Asm.guardLeaf && regChkB base6.Ti Lvm6.Leaf.Asm.tiLeaf) = true := hfl
  simp only [Bool.and_eq_true] at hf'
  have hFBeq : Lvm6.Subfield32.Fast.FBcBD iBfast phiFast6 phiFastPairG =
      Lvm6.Subfield32.SpecB.FBspec iBdep tyCdep := by
    have e1 : Lvm6.Subfield32.Fast.FBcBD iBfast phiFast6 phiFastPairG =
        Lvm6.Subfield32.Fast.FBc iBdep phiFast6 phiFastLeaf tyFfast := by
      rw [Lvm6.Subfield32.Fast.FBcBD_eq iBfast phiFast6 phiFastLeaf phiFastPairG phiFastPairG_eq,
          iBfast_eq, tyFfastB_eq]
    rw [e1]
    funext π' acc
    exact Lvm6.Subfield32.Fast.FBc_eq iBdep tyCdep (maokB iBdep) phiFast6 phiFastLeaf
      (instOkB_dep_fast hf'.1.1 hf'.1.2) tyFfast
      (fun x o => by
        rw [tyFfast, claimsBFF_eq base6.Ti Lvm6.Leaf.Asm.tiLeaf
          (instOkB_dep_fast hf'.1.1 hf'.1.2 x).str0 (instOkB_dep_fast hf'.1.1 hf'.1.2 x).str1 hf'.2]
        exact tyFdep_dec x o)
      π' acc
  exact hFBeq
#print axioms arithmetic_eq
#print axioms Lvm6.Subfield32.Snd.SIBMchg
end Lvm6.FocusPhi
