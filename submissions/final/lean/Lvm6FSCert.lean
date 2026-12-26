import Lvm6VHdr
import PackedBundle0181Part1
import LvmFrontMech
import PackedBundle0156Part1
import PackedBundle0124

section BroadPackedBundle0185Part1
section ScopeLvm6VTwThr
-- New for L14 (the slack package on shape B): the computable twins of the threshold groups (`grp6T`, the program's
-- `lane < T` test) and of the threshold fold rounds (`roundPT chalE2T T`), and the threshold test of the first answer
-- of a sample list (§6.5's batch at its threshold).



/-!
# Fast threshold groups

* `e2SampleT`, **`grp6T_eq`** (`grp6T T k` in `e2SampleT` form), `fE2SampleT`, `tw_e2SampleT`.
* **`fGrpT`**, **`tw_grpT`** (twin of `chalE2T.grpT T k = grp6T T k`).
* `fRoundT`, `tw_roundT`, `fRoundsT`, `tw_roundsT` (twins of `Whir.roundPT chalE2T T`, `roundsPT`).
* `powHeadT`, `powHeadT_iff` (the threshold test on the first answer of a sample list).
-/

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V
open LeanVM.Protocol.Compile hiding Proof Bytes Word

/-! ## The ground draw at a threshold -/

/-- **The ground draw of a threshold group**: the nonce, the draw, rejected unless its PoW lane is `< T`. -/
def e2SampleT (T : ℕ) : VerifierProgram E2 :=
  VerifierProgram.readScalar >>= fun _ ↦ VerifierProgram.sampleChallenge >>= fun c ↦
    VerifierProgram.require (powOKT T c) >>= fun _ ↦ pure (e2OfE c)

/-- **`grp6T` is the group in `e2SampleT` form**: the nonce, the ground draw with its threshold test, then `k`
further draws. -/
theorem grp6T_eq (T k : ℕ) :
    grp6T T k = e2SampleT T >>= fun c ↦ drawsE2 k >>= fun cs ↦ pure (c :: cs) := by
  show VerifierProgram.read _ = VerifierProgram.read _
  congr 1; funext x
  show VerifierProgram.sample _ = VerifierProgram.sample _
  congr 1; funext c
  show _ = ((if powOKT T c then VerifierProgram.ret () else VerifierProgram.fail).bind
      fun _ ↦ VerifierProgram.ret (e2OfE c)).bind fun c' ↦
        (drawsE2 k).bind fun cs ↦ VerifierProgram.ret (c' :: cs)
  by_cases hp : powOKT T c
  · simp only [hp, ↓reduceIte]
    exact drawN_eq (fun cs ↦ VerifierProgram.ret (e2OfE c :: cs)) k
  · simp only [hp, ↓reduceIte]
    rfl

/-- Fast `e2SampleT T`: the nonce, the draw, its threshold test (`powOK6T`), lanes 0–1. -/
def fE2SampleT (T : ℕ) : VF FE2 :=
  VF.bind fRead fun _ => VF.bind fSample fun a => VF.guard (powOK6T T a) (VF.pure (fe2OfAns a))

theorem tw_e2SampleT (T : ℕ) : TwinF FE2.toE2 (e2SampleT T) (fE2SampleT T) :=
  tw_skipRead (tw_sample fun a =>
    tw_guard _ _ (powOK6T_iff T a).symm (tw_pure (e2OfE_chal a).symm))

/-- **Fast `grp6T T k`**: the nonce, the ground draw and its threshold test, `k` draws. -/
def fGrpT (T k : ℕ) : VF (List FE2) :=
  VF.bind (fE2SampleT T) fun c => VF.bind (fDraws k) fun cs => VF.pure (c :: cs)

theorem tw_grpT (T k : ℕ) : TwinF (List.map FE2.toE2) (Whir.chalE2T.grpT T k) (fGrpT T k) := by
  show TwinF _ (grp6T T k) _
  rw [grp6T_eq]
  exact tw_bind (f := fun c => drawsE2 k >>= fun cs => pure (c :: cs)) (tw_e2SampleT T) fun _ =>
    tw_bind (tw_draws k) fun _ => tw_pure rfl

/-! ## Fold rounds at a threshold -/

/-- Fast `roundPT chalE2T T`. -/
def fRoundT (T : ℕ) : VF RndF :=
  VF.bind fReadF fun u₀ => VF.bind fReadF fun w => VF.bind fReadF fun c₀ => VF.bind fReadF fun c₁ =>
    VF.bind (fGrpT T 1) fun v => VF.pure ⟨u₀, w, c₀, c₁, v.getD 0 0, v.getD 1 0⟩

theorem tw_roundT (T : ℕ) : TwinF RndF.dec (Whir.roundPT Whir.chalE2T T) (fRoundT T) := by
  unfold Whir.roundPT fRoundT
  exact tw_bind tw_readF fun _ => tw_bind tw_readF fun _ => tw_bind tw_readF fun _ =>
    tw_bind tw_readF fun _ => tw_bind (tw_grpT T 1) fun _ => tw_pure (by simp only [RndF.dec, toE2_getD])

/-- Fast `roundsPT chalE2T T n`. -/
def fRoundsT (T : ℕ) : ℕ → VF (List RndF)
  | 0 => VF.pure []
  | n + 1 => VF.bind (fRoundT T) fun r => VF.bind (fRoundsT T n) fun rs => VF.pure (r :: rs)

theorem tw_roundsT (T : ℕ) : ∀ n, TwinF (List.map RndF.dec) (Whir.roundsPT Whir.chalE2T T n) (fRoundsT T n)
  | 0 => tw_pure rfl
  | n + 1 => tw_bind (f := fun r => Whir.roundsPT Whir.chalE2T T n >>= fun rs => pure (r :: rs)) (tw_roundT T)
      fun _ => tw_bind (tw_roundsT T n) fun _ => tw_pure rfl

/-! ## The threshold test of a sample list's first answer -/

/-- The threshold test of the first draw (`powOKT T` of the first challenge; of `0` when there is none). -/
def powHeadT (T : ℕ) : List Digest → Bool
  | a :: _ => powOK6T T a
  | [] => decide (powOKT T 0)

theorem powHeadT_iff (T : ℕ) (as : List Digest) :
    powOKT T ((as.map chalOf).headD 0) ↔ powHeadT T as = true := by
  cases as with
  | nil => simp [powHeadT]
  | cons a as => exact (powOK6T_iff T a).symm

end Lvm6.V

end ScopeLvm6VTwThr

section ScopeLvm6VS1Wh
-- New for lvm6 (VS1): the opening's normalised vanishing table `nwF` without list indexing (`nwFH = nwF`), and the
-- fast opening over it (`fWhirH = fWhir`).


/-!
# VS1: the opening's vanishing table without list indexing

`nwF a` builds `[Ŵ_0(a), …, Ŵ_19(a)]` by `List.ofFn` with two `List.getD i` per entry (a walk of `i` cells each).
The opening calls it once per query position of every level (`glueF`'s `colLF` and `valAtF`'s `highEvalF`). `nwFH`
zips the two lists instead.

* **`nwFH`**, **`nwFH_eq : nwFH = nwF`**;
* `colGo` (`colGo_eq`: `colLF` without the nested closures and `List.getD`);
* `valAtFH`, `valsMidFH`, `glueFH`, `fMidH` (the level twins over `nwFH` and `colGo`, each equal to its original);
* **`fWhirH`**, **`fWhirH_eq : fWhirH = fWhir`**.
-/

set_option autoImplicit false

namespace Lvm6.V

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.Replay Lvm Lvm.E2V

/-- **`nwF` by a zip**: `W_i(a) · W_i(e_i)⁻¹` for `i < 20`. -/
def nwFH (a : FK) : List FK := List.zipWith fkMulB (vanL rootsN a) invRootsN

theorem nwFH_eq : nwFH = nwF := by
  funext a
  have hl : rootsN.length = 20 := (rootsUpTo_spec 20).1
  have hv : (vanL rootsN a).length = 21 := by rw [vanL_length, hl]
  have hi : invRootsN.length = 20 := by rw [invRootsN, List.length_map, hl]
  apply List.ext_getElem
  · simp only [nwFH, nwF, List.length_zipWith, hv, hi, List.length_ofFn]
    rfl
  · intro i h1 h2
    simp only [nwFH, List.length_zipWith, hv, hi] at h1
    simp only [nwFH, nwF, List.getElem_zipWith, List.getElem_ofFn, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show i < (vanL rootsN a).length by omega),
      List.getElem?_eq_getElem (show i < invRootsN.length by omega), Option.getD_some, fkMulB_eq]

/-- `valAtF` over `nwFH`. -/
def valAtFH (κ ℓ : ℕ) (rs : List RndF) (hi : List FE2) (p : ℕ) (lane : ℕ → FE2) : FE2 :=
  let a := kOfNat p
  foldRowF (FE2.ofK a) ℓ rs lane 0 - highEvalF κ ℓ hi (nwFH a)

theorem valAtFH_eq : valAtFH = valAtF := by
  funext κ ℓ rs hi p lane
  simp only [valAtFH, valAtF, nwFH_eq]

/-- `valsMidF` over `valAtFH`. -/
def valsMidFH (z : Bool) (κ ℓ h c t : ℕ) (rs : List RndF) (π : ByteArray) (hi qv : List FE2) (r : RowsF) :
    List FE2 :=
  List.ofFn fun k : Fin t => valAtFH κ ℓ rs hi (posNF h c qv k) (laneF z π r r.os[(k : ℕ)]?)

theorem valsMidFH_eq : valsMidFH = valsMidF := by
  funext z κ ℓ h c t rs π hi qv r
  simp only [valsMidFH, valsMidF, valAtFH_eq]

/-- `colLF κ W y` walking `W` and `y` together: `prodLF` reaches factor `i` through `i` nested closures and reads
`W.getD i` from the head, both quadratic in `κ`. -/
def colGo : ℕ → List FK → List FE2 → FE2
  | 0, _, _ => 1
  | n + 1, W, y => ((1 - y.headD 0) + FE2.mulK (y.headD 0) (W.headD 0)) * colGo n W.tail y.tail

theorem colGo_eq : ∀ (n : ℕ) (W : List FK) (y : List FE2), colGo n W y = colLF n W y
  | 0, _, _ => rfl
  | n + 1, W, y => by
    rw [colGo, colGo_eq n W.tail y.tail]
    unfold colLF
    rw [prodLF]
    congr 1
    · cases W <;> rfl
    · congr 1
      funext i X
      cases W <;> rfl

/-- `glueF` over `nwFH` and `colGo`. -/
def glueFH (ko t : ℕ) (φ : List FE2 → FE2) (zv : List FE2) (lam : FE2) (pk : ℕ → ℕ) (y : List FE2) : FE2 :=
  φ y + lam * eqLF (ko + 1) zv y + (psum lam (fun k => colGo (ko + 1) (nwFH (kOfNat (pk k))) y) t).1

theorem glueFH_eq : glueFH = glueF := by
  funext ko t φ zv lam pk y
  simp only [glueFH, glueF, nwFH_eq, colGo_eq]

/-- `fMid` over `valsMidFH` and `glueFH`. -/
def fMidH (i ko ℓ h h' ℓ' kq t c gQ : ℕ) (z : Bool) (frest : (List FE2 → FE2) → FE2 → VF Bool)
    (φ : List FE2 → FE2) (σ : FE2) : VF Bool :=
  VF.bind (fRounds (Lvm6.Params17.foldGrindAt i) ℓ) fun rs =>
  VF.bind (fTail ℓ h' (2 * 2 ^ ℓ') i (Lvm6.Params17.midOodGrind i) ko gQ kq (posListF h c t) (valsMidFH z (ko + 1) ℓ h c t rs)) fun o =>
  frest (glueFH ko t (fun y => φ (alphasF ℓ rs ++ y)) o.zv (o.qv.getD (kq + 1) 0) (posNF h c o.qv))
    (gluedCF (foldsCF ℓ rs σ) o.y (o.qv.getD (kq + 1) 0) t o.c)

theorem fMidH_eq : fMidH = fMid := by
  funext i ko ℓ h h' ℓ' kq t c gQ z frest φ σ
  simp only [fMidH, fMid, valsMidFH_eq, glueFH_eq]

/-- **`fWhir` over `fMidH`.** -/
def fWhirH (f : List FE2 → FE2) (v : FE2) : VF Bool :=
  fMidH 0 16 5 21 19 4 9 56 6 18 true
    (fMidH 1 12 4 19 17 5 6 38 6 17 false fFin)
    (fun y => f ((padF y).drop 5 ++ (padF y).take 5)) v

theorem fWhirH_eq : fWhirH = fWhir := by
  funext f v
  simp only [fWhirH, fWhir, fMidH_eq]

end Lvm6.V

end ScopeLvm6VS1Wh

section ScopeLvm6FSScheme
-- lvm6 F1: facts about WP S's compiled scheme `schemeOf` (= V1's `V.scheme6V` walk) that the frame uses:
-- the seed (`FORMAT6.md` v2.5 §3), the commitments' caps and leaves (§5), and no language-level grind.



/-!
# `schemeOf` at `FORMAT6.md`'s bytes

`schemeOf prog sh vk` is V1's specified scheme (`Lvm6VSpec`) with the program `prog` (`V.schemeP`, WP ASM's
decision): the statement is the header bytes, reads of the widths `rwOf (sched6 sh)`, a draw `.sample` with
its proof of work as a `fail` branch. What this module checks:

* **`seedQ6`**, **`seed_length`**: after a passing header check, the seed is `a₀ ‖ HDR` (v2.5: `c`
  inside `HDR`), `168 + 16 v` bytes;
* **`leaf_P17`**: caps `2^7, 2^6, 2^5, 2^5, 2^5`, leaves of 368 and 256 bytes (level 0: 46 of 64 lanes;
  levels 1–4: 32-word rows), paths of 13, 13, 13, 12, 11 siblings (`P18`'s `leaf_P18` is in `Lvm6P18Park`);
* **`walk_noGrind`**: the schedule walk with any decision uses no `grind` node (season 1's compiler
  rejects it; grinding is the nonce lane and the draw's `pw` test). For `schemeOf prog`, `kcert6`'s
  `hng` is a hypothesis on `prog` (WP ASM: `prog6_noGrind`, from the schedule).

The draw value and the PoW lane are WP S's `e2OfE_chalOf` and `powOK6_iff`.
-/

set_option autoImplicit false

namespace Lvm6

open RecursionFast LeanVM.Parameters
open LeanVM.Protocol.Compile hiding Proof Bytes Word

variable {prog : Shape → Digest → List UInt8 → VerifierProgram Bool} {sh : Shape} {vk : Digest}

/-- **The seed** (§3, v2.5): after a passing header check, the compiled verifier's second query is
`a₀ ‖ HDR` (v2.5: `enc6` is the header bytes; `c` is inside `HDR`). -/
theorem seedQ6 {c : Digest} {x : List UInt8} (_h : (schemeOf prog sh vk).ok c x = true) (a₀ : Digest) :
    (schemeOf prog sh vk).seedQ a₀ x = Lvm.FS.toQ (a₀.toList ++ x) := by
  simp [Lvm.FS.Scheme.seedQ, schemeOf, V.schemeP, V.scheme6V, V.enc6]

/-- The seed's length: `168 + 16 v` for a header of `hdrLen sh` bytes (856 at `P18` and `P17`). -/
theorem seed_length (a₀ : Digest) {x : List UInt8} (hx : x.length = hdrLen sh) :
    (a₀.toList ++ x).length = 168 + 16 * sh.phiVars := by
  simp only [List.length_append, Vector.length_toList, hx, hdrLen]
  omega

/-- **`P17`'s commitments** (§5, FORMAT6 v2.6; PORT17 C1): cap level, leaf bytes `8 · min(occ, w)`, siblings
`ht − lv`. -/
theorem leaf_P17 :
    [(21, 32), (19, 32), (17, 64)].map (fun p : ℕ × ℕ ↦
        (V.capOfL P17.levs p.1 p.2, 8 * min (V.occL P17.levs p.1 p.2) p.2,
          p.1 - V.capOfL P17.levs p.1 p.2)) =
      [(2, 256, 19), (2, 256, 17), (2, 512, 15)] := by decide +kernel

/-! ## No language-level grind -/

/-- A step of the specification that keeps "no grind" for every continuation that has it. -/
def NGSt (f : V.St) : Prop :=
  ∀ ps acc (k : V.Kt), (∀ ps' acc', (k ps' acc').NoGrind) → (f ps acc k).NoGrind

theorem ngSt_seq {f g : V.St} (hf : NGSt f) (hg : NGSt g) : NGSt (V.PS.seq f g) :=
  fun ps acc k hk ↦ hf ps acc _ fun ps' acc' ↦ hg ps' acc' k hk

theorem ngSt_skip : NGSt V.PS.skip := fun ps acc _ hk ↦ hk ps acc

theorem ngSt_rd (w : ℕ) : NGSt (V.PS.rd w) := fun ps _ _ hk ↦ fun _ ↦ hk ps _

theorem ngSt_draw (chk : ℕ → Bool) (upd : List ℕ → ℕ → List ℕ) : NGSt (V.PS.draw chk upd) :=
  by
    intro ps acc k hk c
    show LeanVM.Protocol.Compile.VerifierProgram.NoGrind
      (if chk (LeanVM.Protocol.Verifier.eToNat c) then
        k (upd ps (LeanVM.Protocol.Verifier.eToNat c)) (.c c :: acc) else .fail)
    split
    · exact hk _ _
    · trivial

theorem ngSt_cap (ht w : ℕ) : NGSt (V.PS.cap ht w) := fun ps acc _ hk ↦ hk ps _

theorem ngSt_reset : NGSt V.PS.reset := fun _ acc _ hk ↦ hk [] acc

theorem ngSt_opn (i : ℕ) : NGSt (V.PS.opn i) := fun ps _ _ hk ↦ fun _ ↦ hk ps _

theorem ngSt_rep {f : V.St} (hf : NGSt f) : ∀ m, NGSt (V.PS.rep f m)
  | 0 => ngSt_skip
  | m + 1 => ngSt_seq hf (ngSt_rep hf m)

theorem ngSt_posRest (ht : ℕ) : ∀ cs, NGSt (V.PS.posRest ht cs)
  | [] => ngSt_skip
  | _ :: cs => ngSt_seq (ngSt_draw _ _) (ngSt_posRest ht cs)

theorem ngSt_item (L : List V.Lev) (it : V.Item) : NGSt (V.PS.item L it) := by
  cases it with
  | E k => exact ngSt_rep (ngSt_rd _) _
  | K k => exact ngSt_rep (ngSt_rd _) _
  | cap i => exact ngSt_cap _ _
  | G g => exact ngSt_seq (ngSt_rd _) (ngSt_draw _ _)
  | D k => exact ngSt_rep (ngSt_draw _ _) _
  | B => exact ngSt_draw _ _
  | pos i g => exact ngSt_seq ngSt_reset (ngSt_seq (ngSt_rd _) (ngSt_seq (ngSt_draw _ _)
      (ngSt_posRest _ _)))
  | «open» i => exact ngSt_opn _

theorem ngSt_walk (L : List V.Lev) : ∀ items, NGSt (V.PS.walk L items)
  | [] => ngSt_skip
  | it :: r => ngSt_seq (ngSt_item L it) (ngSt_walk L r)

/-- **The schedule walk uses no `grind` node**, for every decision. -/
theorem walk_noGrind (dec : List UInt8 → List V.Val → Bool) (x : List UInt8) :
    ((V.scheme6V (toV sh) vk dec).P x).NoGrind :=
  ngSt_walk _ _ [] [] _ fun _ _ ↦ trivial

end Lvm6

end ScopeLvm6FSScheme
end BroadPackedBundle0185Part1

section BroadLvm6FSCert
-- lvm6 F1: T5 of BLUEPRINT §5, the v6 instance of season 1's KCert ⇒ KState ⇒ KS compiler
-- (`kcertOfInv`, `kstate_of_kcert`, `εFS_le_of`), and the ledger `εFS ≤ 2^-128`.




/-!
# `kcert6`, `εFS_kcert6`

The S branch's knowledge certificate is season 1's form (`LvmCertSKJ.kcertSJ`): **no doom**
(`ε = 0`), luck "the program's invariant broke, or the extractor's luck" at
`εB = εI + εL = 7·2^-131 + 2^-132`, built by `kcertOfInv` from

* `SI x`: a whole-program specification of `P x` from the empty history, every group `≤ εI` (doom
  created at the commitments, PARAM's ledger: each group's `L₀ · errG g c ≤ εI`, `errG_le_εI`), lead
  `L ≤ εI`, with postcondition "an accepting return satisfies `Ext x h`" (T2–T4' assembled);
* no language-level proof of work (`hng`: for WP ASM's composed `prog6`, `prog6_noGrind`; grinding
  is the nonce lane and the draw's `pw` test);
* `X : Ext6 …`: the extractor's luck `BL` (its group bound `≤ 2^-132`, `εL ≤ logCap·2^-256`) and the
  extraction `ext` with `extract` (X2's obligations).

**`εFS_kcert6`**: `εFS = 0 + (εI + εL) + badCount/2^256 ≤ 2^-128` (`Params17.ledger_total`, PARAM at `P17`).
**`ks6`**: the contract's knowledge soundness of the compiled verifier, the probability of an
accepted, unextracted output at most `(Q + qV) · 2^-128` with `qV = 16384` (`KState.ks`).
**`sound6`**: the field `sound` of WP S's `Open6` (T5 with T8's `ExtEq6`) at a shape `sh` (PORT17 W1: `P17`), from the per-key specifications, extractor obligations and `ExtEq6` of `kcert6`.

The scheme is WP S's `schemeOf prog sh vk` (`Lvm6Stmt`: V1's `V.schemeP` of the program `prog`; WP ASM
takes `prog := prog6`, the composed phase programs).
-/

set_option autoImplicit false

namespace Lvm6

open RecursionFast LeanVM.Parameters Lvm.FS Lvm.T
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open scoped NNReal ENNReal

/-! ## No proof of work in the language -/

section NoGrind

variable {α : Type}

/-- A reachable history of a program with no proof of work has no grind event (season 1's
`LvmCertSNo`, parked). -/
theorem reach_noGrind {p : VerifierProgram α} (hp : p.NoGrind) {h : List Ev}
    (hr : p.Reachable h) : ∀ e ∈ h, ∀ b, e ≠ Ev.grind b := by
  induction hr with
  | nil => simp
  | read x _ _ ih | sample x _ _ ih =>
    intro e he b; rcases List.mem_append.1 he with he | he
    · exact ih e he b
    · simp at he; subst he; simp
  | query _ _ _ ih =>
    intro e he b; rcases List.mem_append.1 he with he | he
    · exact ih e he b
    · simp at he; subst he; simp
  | commit word _ _ _ ih =>
    intro e he b; rcases List.mem_append.1 he with he | he
    · exact ih e he b
    · simp at he; subst he; simp
  | grind _ ha _ => exact ((VerifierProgram.NoGrind.after hp ha) : False).elim

/-- **`hng`**: a reachable history of a program with no proof of work ends in no grind. -/
theorem reach_grindBits {p : VerifierProgram α} (hp : p.NoGrind) {h : List Ev}
    (hr : p.Reachable h) : grindBits h = 0 := by
  have hn := reach_noGrind hp hr
  unfold grindBits
  split
  · rename_i b hb
    exact absurd rfl (hn _ (List.mem_of_getLast? hb) b)
  · rfl

end NoGrind

/-! ## The certificate -/

/-- `εI = 25·2^-133`: every group's escape (PARAM). -/
noncomputable abbrev εI6 : ℝ≥0 := 25 * (2 : ℝ≥0)⁻¹ ^ 133

/-- `εL = 0`: the extractor's luck is empty (`BL _ _ := False`). -/
noncomputable abbrev εL6 : ℝ≥0 := 0

/-- **The extractor's obligations** for a scheme `S`, relation `R` and the programs' postcondition
`Ext`: the luck `BL` and its rules (prover moves keep it out; a group escapes into it with
probability `≤ 2^-132`), and the extraction from an accepting history outside luck. -/
structure Ext6 (S : Scheme) (R : Digest → Wit → Prop) (Ext : S.Stmt → List Ev → Prop) where
  BL : S.Stmt → List Ev → Prop
  BL_nil : ∀ x, ¬ BL x []
  BL_read : ∀ {x h k} (y : E), (S.P x).Reachable h → (S.P x).after h = some (.read k) →
    ¬ BL x h → ¬ BL x (h ++ [Ev.read y])
  BL_commit : ∀ {x h ht w k} (word : LeanVM.Protocol.Compile.Word), (S.P x).Reachable h →
    (S.P x).after h = some (.commit ht w k) → WellShaped w word → ¬ BL x h →
    ¬ BL x (h ++ [Ev.commit ht w word])
  BL_group : ∀ {x h p}, (S.P x).Reachable h → Boundary h → (S.P x).after h = some p →
    ((∃ k, p = .sample k) ∨ (∃ i ps k, p = .query i ps k)) → ¬ BL x h →
    esc (fun h' => ¬ BL x h') h p ≤ (εL6 : ℝ≥0∞)
  ext : Digest → S.Stmt → List Ev → Wit
  extract : ∀ {c x h}, S.ok c x = true → (S.P x).Reachable h →
    (S.P x).after h = some (.ret true) → Ext x h → ¬ BL x h →
    (∀ h', h' <+: h → Boundary h' → ¬ BL x h') → R c (ext c x h)

theorem εI6_add_εL6_lt_one : εI6 + εL6 < 1 := by
  rw [← NNReal.coe_lt_coe]; push_cast; norm_num

variable {R : Digest → Wit → Prop} {Ext : List UInt8 → List Ev → Prop} {L : ℝ≥0∞}

set_option maxRecDepth 4000 in
/-- **T5: the knowledge certificate of the v6 scheme** (`kcertOfInv` on WP S's `schemeOf prog sh vk`;
for WP ASM's `prog6`, `hng` is `prog6_noGrind`). -/
noncomputable def kcert6 (prog : Shape → Digest → List UInt8 → VerifierProgram Bool) (sh : Shape)
    (vk : Digest)
    (SI : ∀ x, Spec ((schemeOf prog sh vk).P x) (fun h ↦ h = []) (fun b h ↦ b = true → Ext x h)
      (εI6 : ℝ≥0∞) L 0)
    (hL : L ≤ εI6) (hng : ∀ x, (prog sh vk x).NoGrind) (X : Ext6 (schemeOf prog sh vk) R Ext) :
    KCert (schemeOf prog sh vk) R :=
  kcertOfInv (S := schemeOf prog sh vk) (εI := εI6) (εL := εL6) SI hL
    (fun x _ hr ↦ reach_grindBits (hng x) hr) X.BL X.BL_nil X.BL_read X.BL_commit
    X.BL_group εI6_add_εL6_lt_one X.ext X.extract

section
variable {prog : Shape → Digest → List UInt8 → VerifierProgram Bool} {sh : Shape} {vk : Digest}
  {SI : ∀ x, Spec ((schemeOf prog sh vk).P x) (fun h ↦ h = []) (fun b h ↦ b = true → Ext x h)
    (εI6 : ℝ≥0∞) L 0}
  {hL : L ≤ εI6} {hng : ∀ x, (prog sh vk x).NoGrind} {X : Ext6 (schemeOf prog sh vk) R Ext}

set_option maxRecDepth 4000 in
/-- **The ledger**: `εFS (kcert6 …) = 0 + (25·2^-133 + 0) + badCount/2^256 ≤ 2^-128`. -/
theorem εFS_kcert6 : Scheme.εFS (kcert6 prog sh vk SI hL hng X) ≤ (2 : ℝ≥0)⁻¹ ^ 128 :=
  Scheme.εFS_le_of _ (by
    show (0 : ℝ≥0) + (εI6 + εL6) + 7 * (2 : ℝ≥0)⁻¹ ^ 133 ≤ (2 : ℝ≥0)⁻¹ ^ 128
    exact Params17.ledger_total)

/-- **Knowledge soundness of the compiled v6 verifier** in the contract's form: with `qV = 16384`
queries, an adversary of `Q` queries outputs an accepted, unextracted proof with probability at most
`(Q + qV) · 2^-128`. -/
theorem ks6 (hCap : (schemeOf prog sh vk).CapCommitOK)
    (hq : ∀ H c π, (((schemeOf prog sh vk).V c π).queries H).length ≤ Params17.qV) :
    KS R (schemeOf prog sh vk).V ((schemeOf prog sh vk).Ex (kcert6 prog sh vk SI hL hng X).ext)
      ((2 : ℝ≥0)⁻¹ ^ 128) Params17.qV :=
  ((Scheme.kstate_of_kcert _ hCap).mono εFS_kcert6).ks hq

end

/-- **`Open6.sound` from `kcert6`** (T5 with T8): per key, the whole-program specification at `εI`,
the extractor's obligations, and `ExtEq6` against `kcert6`'s ideal extractor give a certificate with
`εFS ≤ 2^-128` and `ExtEq6`. -/
theorem sound6 {VS : Shape → SProg} {sh : Shape}
    {prog : Shape → Digest → List UInt8 → VerifierProgram Bool}
    {EX : Digest → RecursionFast.Proof → Log → Option Wit}
    {Ext : Digest → List UInt8 → List Ev → Prop}
    (SI : ∀ vk x, Spec ((schemeOf prog sh vk).P x) (fun h ↦ h = [])
      (fun b h ↦ b = true → Ext vk x h) (εI6 : ℝ≥0∞) L 0)
    (hL : L ≤ εI6) (hng : ∀ vk x, (prog sh vk x).NoGrind)
    (X : ∀ vk, Ext6 (schemeOf prog sh vk) (Rel (accV (VS sh) vk)) (Ext vk))
    (hE : ∀ vk, ExtEq6 EX (kcert6 prog sh vk (SI vk) hL (hng vk) (X vk))) :
    ∀ vk, ∃ K : KCert (schemeOf prog sh vk) (Rel (accV (VS sh) vk)),
      Scheme.εFS K ≤ (2 : ℝ≥0)⁻¹ ^ 128 ∧ ExtEq6 EX K :=
  fun vk ↦ ⟨_, εFS_kcert6, hE vk⟩

/-- **`Params17.qS` is the schedule's count** (FORMAT6 v2.6: 4,106; `qS_eq_params17`, PORT17: was `P18`'s
`Params.qS`, 4,349). -/
theorem qS_eq_params : qSOf P17 = Params17.qS := qS_eq_params17

end Lvm6
end BroadLvm6FSCert
