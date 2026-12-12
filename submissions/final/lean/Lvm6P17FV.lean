-- New for P17H (LEAN stream, P17H phase 2, milestone 2): the two-shape verifier. `V` dispatches on the header's
-- version byte (byte 7 of the magic): `MAGIC_F` (version 2) runs the fast `V_S` at the shape `P17H`, anything else
-- runs today's deployed `VSc6` (`P17`). The relation's monotonicity in the `S` branch (`accV_mono`, `Rel_mono`):
-- every proof today's verifier accepts, the two-shape verifier accepts, so `Q`'s node theorem carries over.
import Lvm6Cert
import Lvm6FormatP17H

/-!
# The two-shape verifier (P17H)

* **`V.magicF`**, **`V.hdrOkWithM`** (the header check at a given magic; `hdrOkWithM_magic6 : hdrOkWithM magic6 =
  hdrOkWith`), **`V.VS6M`** (the fast driver `VS6H` at a given magic; `VS6M_magic6`).
* **`V.isF`**: the version byte is 2. **`V.VS6H_isF`**: today's driver rejects a version-2 header outright (its
  header check reads version 1), at every shape.
* **`V.fWhirF`**, **`V.FBF`**: the decision at `P17H` (`FB` with the opening at `P17H`'s levels; `fMidG`, `fFinG`
  generalize `fMidB`, `fFin`, `rfl` at `P17`'s constants).
* **`Cert.VScF`**: the `S` branch at `P17H` (the deployed guard and instance of `VSc6`, the decision `FBF`, at `P17H`
  and the magic `MAGIC_F`); **`Cert.VScU`**: the dispatch. **`VScU_not_isF`**: off version 2 it *is* `VSc6`.
* **`Cert.VScU_of_VSc6`**, **`Cert.Vwith_mono`**, **`Cert.accV_mono`**, **`Cert.Rel_mono`**: monotonicity.
* **`Cert.schemeU`**: the union scheme (statements are the header's bytes; the program, the header check and the
  walk dispatch on the statement's version byte; `capOf`/`occ` over the merged level list `P17.levs ++ P17H.levs`,
  `rw` is `P17`'s, `= P17H`'s by `rw_P17G`). **`capOfL_union_A`**, **`capOfL_union_F`**, **`occL_union_A`**,
  **`occL_union_F`**: the merged list gives each shape its own caps and occupied words.
-/

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast Lvm.T

/-- The magic of the final step's shape `P17H`: `"Slvm6"`, 0, 0, version 2 (`fs6::schedule::MAGIC_F`). -/
def magicF : List UInt8 := [0x53, 0x6C, 0x76, 0x6D, 0x36, 0x00, 0x00, 0x02]

/-- **The header check at the magic `m`** (`hdrOkWith`'s body, the magic a parameter). -/
def hdrOkWithM (m : List UInt8) (leafS : Digest → Nat → Digest) (nodeS : Digest → Digest → Digest) (nStar : Nat)
    (vk c : Digest) (x : ByteArray) : Bool :=
  (List.range 8).all (fun i => x.get! i == m.getD i 0) && decide (Lvm.digestAt x 88 = vk) &&
    (Lvm.u64At x 8 == 0 || Lvm.u64At x 8 == 1) && Lvm.u64At x 16 == nStar &&
    (Lvm.u64At x 8 != 0 || decide (Lvm.digestAt x 56 = Lvm.zeroDigest)) &&
    decide (c = stmtWith leafS nodeS x)

theorem hdrOkWithM_magic6 : hdrOkWithM magic6 = hdrOkWith := rfl

/-- **The fast driver at the magic `m`** (`VS6H`'s body). -/
def VS6M (m : List UInt8) (sh : VShape) (F : ByteArray → List NV → Bool) (vk c : Digest) (π : Proof) :
    OProg Bool :=
  if hdrLen sh ≤ π.size then
    if hdrOkWithM m leafStmtF nodeStmtF sh.nStar vk c (π.extract 0 (hdrLen sh)) &&
        decide (32 + hdrLen sh ≤ queryCap) then
      .query q0Q fun a₀ =>
        .query (Lvm.digestBytes a₀ ++ π.extract 0 (hdrLen sh))
          fun st => walkH π sh.levs sh.sched ⟨hdrLen sh, ByteArray.empty, st, [], [], [], 0⟩ fun ns =>
            .ret (F π ns.acc && decide (π.size ≤ ns.off))
    else .ret false
  else .ret false

theorem VS6M_magic6 : VS6M magic6 = VS6H := rfl

/-- **The version byte is 2** (`MAGIC_F`): the dispatch's test. -/
def isF (π : Proof) : Bool := π.data.getD 7 0 == 0x02

theorem get7_extract (π : ByteArray) (n : Nat) (hn : 8 ≤ n) (hs : n ≤ π.size) :
    (π.extract 0 n).get! 7 = π.data.getD 7 0 := by
  have h7 : 7 < π.data.size := by rw [ByteArray.size] at hs; omega
  have e : (π.extract 0 n).get! 7 = (π.extract 0 n).data[7]! := rfl
  rw [e, ByteArray.data_extract]
  rw [getElem!_pos _ _ (by simp; omega), Array.getElem_extract, Array.getD_eq_getD_getElem?,
    Array.getElem?_eq_getElem h7]
  rfl

/-- A check at the magic `m` rejects a header whose version byte is not `m`'s. -/
theorem hdrOkWithM_ver (m : List UInt8) (leafS : Digest → Nat → Digest) (nodeS : Digest → Digest → Digest)
    (nStar : Nat) (vk c : Digest) (π : ByteArray) (n : Nat) (hn : 8 ≤ n) (hs : n ≤ π.size)
    (hv : π.data.getD 7 0 ≠ m.getD 7 0) :
    hdrOkWithM m leafS nodeS nStar vk c (π.extract 0 n) = false := by
  have h : ((List.range 8).all fun i => (π.extract 0 n).get! i == m.getD i 0) = false := by
    rw [List.all_eq_false]
    exact ⟨7, by simp, by rw [get7_extract π n hn hs]; simpa using hv⟩
  simp only [hdrOkWithM, h, Bool.false_and]

/-- **Today's driver rejects a version-2 header** outright, at every shape. -/
theorem VS6H_isF (sh : VShape) (F : ByteArray → List NV → Bool) (vk c : Digest) (π : Proof)
    (h : isF π = true) : VS6H sh F vk c π = .ret false := by
  rw [← VS6M_magic6]
  unfold VS6M
  split
  · rename_i hs
    have hv : π.data.getD 7 0 ≠ magic6.getD 7 0 := by
      have : π.data.getD 7 0 = 0x02 := by simpa [isF] using h
      rw [this]; decide
    rw [hdrOkWithM_ver magic6 _ _ _ vk c π _ (by simp [hdrLen]; omega) hs hv, Bool.false_and, if_neg (by simp)]
  · rfl

/-- The `F` driver rejects a header whose version byte is not 2. -/
theorem VS6M_not_isF (sh : VShape) (F : ByteArray → List NV → Bool) (vk c : Digest) (π : Proof)
    (h : isF π = false) : VS6M magicF sh F vk c π = .ret false := by
  unfold VS6M
  split
  · rename_i hs
    have hv : π.data.getD 7 0 ≠ magicF.getD 7 0 := by
      have : π.data.getD 7 0 ≠ 0x02 := by simpa [isF] using h
      simpa [magicF] using this
    rw [hdrOkWithM_ver magicF _ _ _ vk c π _ (by simp [hdrLen]; omega) hs hv, Bool.false_and, if_neg (by simp)]
  · rfl

/-! ## The decision at `P17H`: the opening at `P17H`'s levels

`FB`'s opening `fWhirB` is `P17`'s ladder with literal rows (H7: P17S (C4″), fold grind 10, OOD grinds 16, 16, 16,
13, heights 20, 18, 18, 15, 12). `fMidG` and
`fFinG` are `fMidB` and `fFin` with the fold and OOD grinds and the final level's height, draws and openings as
parameters (`fMidG 10 = fMidB`, `fFinG 10 10 12 10 29 2 = fFin` at P17S (C4″), both `rfl`), and `fWhirF` is the ladder at
the final shape `P17H`'s rows `(i, ko, ℓ, h, h', kq, t, c, gQ)`: `(0, 17, 6, 22, 21, 10, 54, 5, 22)`,
`(1, 13, 4, 21, 20, 5, 31, 6, 22)`, `(2, 9, 4, 20, 19, 3, 22, 6, 21)`, `(3, 5, 4, 19, 18, 2, 18, 6, 18)`, final
`(h, c, t, gQ) = (18, 7, 15, 22)`; fold grind 10, OOD grind 18 (P17's). -/

section DecF

open LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word

/-- `fMidB` with the fold grind `gF` and the next level's OOD grind `gO` as parameters. -/
def fMidG (gF gO i ko ℓ h h' kq t c gQ : ℕ) (z : Bool) (frest : (List FE2 → FE2) → FE2 → VF Bool)
    (φ : List FE2 → FE2) (σ : FE2) : VF Bool :=
  VF.bind (fRounds gF ℓ) fun rs =>
  VF.bind (fTail ℓ h' 32 i gO ko gQ kq (posListF h c t) (valsMidFB z (ko + 1) ℓ h c t rs)) fun o =>
  frest (glueFB ko t (fun y => φ (alphasF ℓ rs ++ y)) o.zv (o.qv.getD (kq + 1) 0) (posNF h c o.qv))
    (gluedCF (foldsCF ℓ rs σ) o.y (o.qv.getD (kq + 1) 0) t o.c)

theorem fMidG_P17 : fMidG 10 = fMidB := rfl

/-- `finRowsOK` at a final level of `2^h` positions, `c` a draw, `t` openings. -/
def finRowsOKG (h c t : ℕ) (π : ByteArray) (rs : List RndF) (s qv : List FE2) (r : RowsF) : Bool :=
  decide (∀ k : Fin t, foldRowF (FE2.ofK (kOfNat (posNF h c qv k))) 4 rs (laneF false π r r.os[(k : ℕ)]?) 0 =
    fpolyEvalF 2 4 s (nwF (kOfNat (posNF h c qv k))))

theorem finRowsOKG_P17 : finRowsOKG 12 10 29 = finRowsOK := rfl

/-- `fFin` with the fold grind, the query grind, the height, the draw size, the openings and the extra draws as
parameters. -/
def fFinG (gF gQ h c t kq : ℕ) (φ : List FE2 → FE2) (σ : FE2) : VF Bool :=
  VF.bind (fRounds gF 4) fun rs => VF.bind (fE2Reads 8) fun s => VF.bind (fGrp gQ kq) fun qv =>
  VF.bind (fQuery 4 (posListF h c t qv)) fun r => fun π tr =>
    if finRowsOKG h c t π rs s qv r then
      fSumP 2 (fun y => φ (alphasF 4 rs ++ y)) (mleLF 2 s) 2 [] (foldsCF 4 rs σ) π tr
    else none

theorem fFinG_P17 : fFinG 10 10 12 10 29 2 = fFin := rfl

/-- `novN` on `kmulB` (no out-of-line `FK.mul`). -/
def novNB (W : List FK) (j : ℕ) : ℕ → FK
  | 0 => 1
  | k + 1 => kmulB (novNB W j k) (if j.testBit k then W.getD k 0 else 1)

theorem novNB_eq (W : List FK) (j : ℕ) : ∀ k, novNB W j k = novN W j k
  | 0 => rfl
  | k + 1 => by rw [novNB, novN, novNB_eq W j k, kmulB_eq]

/-- H3: the final polynomial's value at a point with a residual of `τ` variables (`fpolyEvalF` with the novel
basis to `τ` bits: `2^τ` message coefficients, then the high part). -/
def fpolyEvalG (τ ℓ : ℕ) (s : List FE2) (W : List FK) : FE2 :=
  let p := 1 <<< τ
  sumR (fun j => let c := s.getD j 0; let k := novNB W j τ; ⟨kmulB c.re k, kmulB c.im k⟩) p +
    highEvalF τ ℓ (s.drop p) W

theorem mul_ofK_eq_mulK (a : FE2) (k : FK) : a * FE2.ofK k = FE2.mulK a k := by
  apply FE2.toE2_injective
  rw [toE2_mul', FE2.toE2_mulK, FE2.toE2_ofK]

/-- `fpolyEvalG` as the plain sum (its products `FE2.mul`). -/
theorem fpolyEvalG_def (τ ℓ : ℕ) (s : List FE2) (W : List FK) :
    fpolyEvalG τ ℓ s W =
      sumR (fun j => s.getD j 0 * FE2.ofK (novN W j τ)) (2 ^ τ) + highEvalF τ ℓ (s.drop (2 ^ τ)) W := by
  simp only [fpolyEvalG, Nat.one_shiftLeft, novNB_eq, kmulB_eq, mul_ofK_eq_mulK]
  rfl

/-- H3: `finRowsOKG` with a residual of `τ` variables. -/
def finRowsOKH (h c t τ : ℕ) (π : ByteArray) (rs : List RndF) (s qv : List FE2) (r : RowsF) : Bool :=
  decide (∀ k : Fin t, foldRowF (FE2.ofK (kOfNat (posNF h c qv k))) 4 rs (laneF false π r r.os[(k : ℕ)]?) 0 =
    fpolyEvalG τ 4 s (nwF (kOfNat (posNF h c qv k))))

/-- H3: **the final level with a residual of `τ` variables** (`fFinG` with the final polynomial's `2^τ + 4` scalars,
its value `fpolyEvalG τ`, and `τ` tail rounds; `i` is the final level's commitment index). -/
def fFinH (gF gQ i h c t kq τ : ℕ) (φ : List FE2 → FE2) (σ : FE2) : VF Bool :=
  VF.bind (fRounds gF 4) fun rs => VF.bind (fE2Reads (2 ^ τ + 4)) fun s => VF.bind (fGrp gQ kq) fun qv =>
  VF.bind (fQuery i (posListF h c t qv)) fun r => fun π tr =>
    if finRowsOKH h c t τ π rs s qv r then
      fSumP 2 (fun y => φ (alphasF 4 rs ++ y)) (mleLF τ s) τ [] (foldsCF 4 rs σ) π tr
    else none

/-- **The opening at the final shape's levels** (H3: `P17H`; fold grind 10, OOD grind 18, the ladder at `P17H`'s
rows `midRow_P17H`, the final level 3 at `finRow_P17H`: residual 6, 18 openings of 3 draws at grind 18). -/
def fWhirF (f : List FE2 → FE2) (v : FE2) : VF Bool :=
  fMidG 10 18 0 17 6 22 21 10 54 5 22 true
    (fMidG 10 18 1 13 4 21 20 5 31 6 22 false
      (fMidG 10 18 2 9 4 20 19 3 22 6 21 false (fFinH 10 18 3 19 6 18 2 6)))
    (fun y => f ((padF y).drop 6 ++ (padF y).take 6)) v

/-- `fWhirB` is the same ladder at `P17`'s rows (P17S (C4″), H7: OOD grinds 16, 16, 16, 13). -/
theorem fWhirB_G : fWhirB = fun f v => fMidG 10 16 0 17 6 20 18 19 117 6 14 true
    (fMidG 10 16 1 13 4 18 18 7 56 7 18 false
      (fMidG 10 16 2 9 4 18 15 3 28 7 20 false (fMidG 10 13 3 5 4 15 12 3 28 8 12 false (fFinG 10 10 12 10 29 2))))
    (fun y => f ((padF y).drop 6 ++ (padF y).take 6)) v := rfl

/-- `fRest6B` with the opening `fWhirF`. -/
def fRest6F (inst : Hdr → Ty.TyInst6) (ev : List FE2 → FE2) (sh : Lvm6.Shape) (x : Hdr) (c0 : FClaim) : VF Bool :=
  VF.bind (fTreePhB sh x) fun t =>
  VF.bind (fSpongePhase6B sh) fun s =>
  VF.bind (fTypedPhase6XB sh (inst x) ev) fun ty =>
  VF.guard (decide ([t.1, s.1].length + (c0 :: (t.2 ++ (s.2 ++ ty))).length ≤ sh.J₀))
    (VF.bind (fRingPhase6B sh [t.1, s.1] (c0 :: (t.2 ++ (s.2 ++ ty)))) fun cl => fWhirF cl.f cl.v)

/-- **The decision at `P17H`** (`FB` with the opening `fWhirF`). -/
def FBF (inst : Hdr → Ty.TyInst6) (ev : List FE2 → FE2) (sh : Lvm6.Shape) (π : ByteArray) (acc : List NV) : Bool :=
  match (VF.bind (fCommit6B sh) fun c0 => fRest6F inst ev sh (hdrView sh (hdrBytes sh π)) c0) π acc.reverse with
  | some (b, []) => b
  | _ => false

end DecF

/-! ## The union scheme -/

section Union

open LeanVM.Parameters Lvm.FS
open LeanVM.Protocol.Compile hiding Proof Bytes Word

/-- **The statement's version byte is 2** (the scheme's statements are the header's bytes). -/
def isFH (x : List UInt8) : Bool := x.getD 7 0 == 0x02

/-- **The specified union scheme** of two shapes `shA` (version 1) and `shF` (version 2) with decisions `decA`,
`decF`: the program, the header check and the walk dispatch on the statement's version byte; the statement-
independent fields are `shA`'s (`hdr`) or over the merged level list (`capOf`, `occ`); H3: a version-2 statement
runs at `shF`'s read widths (`rwX`), any other at `shA`'s (`rw`). -/
def scheme6VU (shA shF : VShape) (vk : Digest) (decA decF : List UInt8 → List Val → Bool) : Scheme where
  Stmt := List UInt8
  P := fun x => if isFH x then PS.walk shF.levs shF.sched [] [] (fun _ acc => .ret (decF x acc))
    else PS.walk shA.levs shA.sched [] [] fun _ acc => .ret (decA x acc)
  enc := enc6
  enc_inj := enc6_injective
  hdr := hdr6 shA
  ok := fun c x => if isFH x then hdrOkWithM magicF leafStmt nodeStmt shF.nStar vk c ⟨x.toArray⟩
    else hdrOkWith leafStmt nodeStmt shA.nStar vk c ⟨x.toArray⟩
  capOf := capOfL (shA.levs ++ shF.levs)
  q0 := q06
  q0_short := by decide
  decE := eOfBytes
  decK := kOfBytes
  chal := chalOf
  chal_sum := chalOf_sum
  occ := occL (shA.levs ++ shF.levs)
  rw := rwOf shA.sched
  rw_pos := rwOf_pos shA.sched
  rwX := fun x => if isFH x then some (rwOf shF.sched) else none

/-- **The union scheme with interactive programs** in place of the walks (`schemeP`'s two-shape form). -/
def schemePU (shA shF : VShape) (vk : Digest) (progA progF : List UInt8 → VerifierProgram Bool) : Scheme :=
  { scheme6VU shA shF vk (fun x acc => replay (progA x) acc.reverse) (fun x acc => replay (progF x) acc.reverse)
    with P := fun x => if isFH x then progF x else progA x }

/-- The union scheme's program is the version-dispatched one. -/
theorem schemePU_P (shA shF : VShape) (vk : Digest) (progA progF : List UInt8 → VerifierProgram Bool)
    (x : List UInt8) : (schemePU shA shF vk progA progF).P x = if isFH x then progF x else progA x := rfl

theorem levOf_append_left (A F : List Lev) (ht w : Nat) (h : (levOf A ht w).isSome = true) :
    levOf (A ++ F) ht w = levOf A ht w := by
  unfold levOf at *
  rw [List.find?_append]
  cases e : A.find? (fun l => l.ht == ht && l.wd == w) with
  | none => rw [e] at h; simp at h
  | some l => rfl

theorem levOf_append_right (A F : List Lev) (ht w : Nat) (h : levOf A ht w = none) :
    levOf (A ++ F) ht w = levOf F ht w := by
  unfold levOf at *
  rw [List.find?_append, h, Option.none_or]

/-- **The merged list gives `A`'s caps and occupied words at `A`'s commitment shapes.** -/
theorem capOfL_union_left (A F : List Lev) (ht w : Nat) (h : (levOf A ht w).isSome = true) :
    capOfL (A ++ F) ht w = capOfL A ht w ∧ occL (A ++ F) ht w = occL A ht w := by
  simp only [capOfL, occL, levOf_append_left A F ht w h, and_self]

/-- At a shape `A` lacks, the merged list gives `F`'s. -/
theorem capOfL_union_right (A F : List Lev) (ht w : Nat) (h : levOf A ht w = none) :
    capOfL (A ++ F) ht w = capOfL F ht w ∧ occL (A ++ F) ht w = occL F ht w := by
  simp only [capOfL, occL, levOf_append_right A F ht w h, and_self]

end Union

end Lvm6.V

namespace Lvm6.Cert

open RecursionFast Lvm.T Lvm.X LeanVM.Parameters
open RecursionFast.WitnessSending (decode encodeF decodeF encodeF_eq decodeF_eq size_child_lt)
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.V (TyBase6 staticOk6 inst6 VSF6 Φ6 PT base6 guard6)

/-- **The verifier's shape at `P17H`**, a top-level constant. -/
def shVF : V.VShape := toV P17H

/-- **The `S` branch at `P17H`**: `VSc6`'s guard, instance and decision at the shape `P17H`, the driver at the magic
`MAGIC_F`. -/
def VScF : SProg := fun vk c π =>
  if h : guard6 = true then V.VS6M V.magicF shVF (V.FBF (inst6F base6 h) base6.P.eval8 P17H) vk c π
  else OProg.ret false

/-- **The two-shape `S` branch**: version 2 → `VScF`, otherwise today's `VSc6`. -/
def VScU : SProg := fun vk c π => if V.isF π then VScF vk c π else VSc6 vk c π

/-- Today's `S` branch rejects a version-2 proof outright. -/
theorem VSc6_isF (vk c : Digest) (π : Proof) (h : V.isF π = true) : VSc6 vk c π = .ret false := by
  unfold VSc6
  split
  · exact V.VS6H_isF _ _ vk c π h
  · rfl

/-- `VScF` rejects every proof whose version byte is not 2. -/
theorem VScF_not_isF (vk c : Digest) (π : Proof) (h : V.isF π = false) : VScF vk c π = .ret false := by
  unfold VScF
  split
  · exact V.VS6M_not_isF _ _ vk c π h
  · rfl

/-- **Off version 2 the two-shape branch is today's.** -/
theorem VScU_not_isF (vk c : Digest) (π : Proof) (h : V.isF π = false) : VScU vk c π = VSc6 vk c π := by
  simp only [VScU, h, Bool.false_eq_true, if_false]

/-- **On version 2 it is `VScF`.** -/
theorem VScU_isF (vk c : Digest) (π : Proof) (h : V.isF π = true) : VScU vk c π = VScF vk c π := by
  simp only [VScU, h, if_true]

/-- **What today's branch accepts, the two-shape branch accepts** (on every trace). -/
theorem VScU_of_VSc6 (vk c : Digest) (π : Proof) (T : Trace)
    (h : (VSc6 vk c π).runSeq T = some true) : (VScU vk c π).runSeq T = some true := by
  cases hF : V.isF π
  · rw [VScU_not_isF vk c π hF]; exact h
  · rw [VSc6_isF vk c π hF] at h
    cases T <;> simp [OProg.runSeq] at h

/-- `ret b` runs to `some true` on a trace iff the trace is empty and `b`. -/
theorem runSeq_ret {T : Trace} {b : Bool} : (OProg.ret b).runSeq T = some true ↔ T = [] ∧ b = true := by
  cases T <;> simp [OProg.runSeq]

/-- **`Vwith` is monotone in its `S` branch**: if every `S`-branch run `VA` accepts, `VB` accepts, then every run
of `Vwith VA` that accepts, `Vwith VB` accepts (the `W` branch's children by induction on the size). -/
theorem Vwith_mono {VA VB : SProg}
    (hAB : ∀ vk c π T, (VA vk c π).runSeq T = some true → (VB vk c π).runSeq T = some true) (vk : Digest) :
    ∀ n (c : Digest) (π : Proof), π.size = n → ∀ T : Trace,
      (Vwith VA vk c π).runSeq T = some true → (Vwith VB vk c π).runSeq T = some true := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro c π hn T h
    rw [Vwith] at h ⊢
    by_cases hS : isS π = true
    · rw [if_pos hS] at h ⊢; exact hAB vk c π T h
    · rw [if_neg hS] at h ⊢
      rcases hd : decodeF π with _ | ⟨xs⟩ | ⟨c₁, c₂, p₁, p₂⟩
      · rw [hd] at h; cases T <;> simp [OProg.runSeq] at h
      · rw [hd] at h; exact h
      · rw [hd] at h
        dsimp only at h ⊢
        by_cases he : encodeF (.node c₁ c₂ p₁ p₂) = π
        · rw [dif_pos he] at h ⊢
          rw [runSeq_ret] at h ⊢
          refine ⟨h.1, ?_⟩
          have hb := h.2
          simp only [Bool.and_eq_true, accWith, decide_eq_true_eq] at hb ⊢
          obtain ⟨⟨hc, ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩⟩, ⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩⟩ := hb
          have hs := size_child_lt c₁ c₂ p₁ p₂
          rw [← encodeF_eq, he, hn] at hs
          exact ⟨⟨hc, ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, ih _ hs.1 c₁ p₁.π rfl p₁.tr a5⟩⟩,
            ⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, ih _ hs.2 c₂ p₂.π rfl p₂.tr b5⟩⟩
        · rw [dif_neg he] at h; cases T <;> simp [OProg.runSeq] at h

/-- **`accV` is monotone**: today's acceptance implies the two-shape acceptance. -/
theorem accV_mono (vk c : Digest) (p : Signed) (h : accV VSc6 vk c p = true) : accV VScU vk c p = true := by
  unfold accV accWith at h ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  exact ⟨h.1, Vwith_mono VScU_of_VSc6 vk _ c p.π rfl p.tr h.2⟩

/-- **The relation is monotone** (Stage 0 (a)): `Rel (accV VSc6) ⊆ Rel (accV VScU)`, so `Q`'s node theorem at
`P17` children carries over to the two-shape verifier. -/
theorem Rel_mono (vk c : Digest) (w : Wit) (h : Rel (accV VSc6 vk) c w) : Rel (accV VScU vk) c w := by
  cases w with
  | leaf xs => rw [RecursionFast.Rel] at h ⊢; exact h
  | node c₁ c₂ p₁ p₂ =>
    rw [RecursionFast.Rel] at h ⊢
    exact ⟨h.1, accV_mono vk c₁ p₁ h.2.1, accV_mono vk c₂ p₂ h.2.2⟩

/-- **The two-shape submission's verifier** (the byte-level twin behind the kind test, as `submission6`'s). -/
def VU : Digest → Digest → Proof → OProg Bool := VTw.VwithS VScU

theorem VU_eq : VU = Vwith VScU := by
  simp only [VU, VTw.VwithS_eq, VTw.VwithT_eq]

/-! ## The union scheme at `P17`, `P17H` -/

/-- **Each shape's levels find their own cap and occupied words in the merged list** (`P17`'s first; `P17H`'s at
the shapes `P17` lacks, and at the colliding ones `(19, 32)`, `(18, 32)` the values agree, `caps_agree_P17H`). -/
theorem caps_union_P17 :
    (P17.levs.all fun l => V.capOfL (P17.levs ++ P17H.levs) l.ht l.wd == l.lv &&
      V.occL (P17.levs ++ P17H.levs) l.ht l.wd == l.oc) = true ∧
    (P17H.levs.all fun l => V.capOfL (P17.levs ++ P17H.levs) l.ht l.wd == l.lv &&
      V.occL (P17.levs ++ P17H.levs) l.ht l.wd == l.oc) = true := by
  decide +kernel

/-- The union scheme's header split serves both shapes: the two shapes' headers have one length. -/
theorem hdr_union : V.hdrLen (toV P17H) = V.hdrLen (toV P17) := rfl

/-- **The two-shape compiled scheme** of the phase programs `prog6 Φ`: version 1 at `P17`, version 2 at `P17H`. -/
def schemeU (Φ : Lvm6.Phases) (vk : Digest) : Lvm.FS.Scheme :=
  V.schemePU (toV P17) (toV P17H) vk (prog6 Φ P17 vk) (prog6 Φ P17H vk)

end Lvm6.Cert
