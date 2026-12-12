-- New for lvm6 (PORT17 L1): the shape `P17` (`N★ = 2^17`, FORMAT6 v2.6, P17-freeze §1.1) beside `P18`, with the
-- kernel checks `Lvm6Format` has for `P18`, in the same form.
-- H7 (H7-LOG "FREEZE"): **`P17` now denotes the shape P17S (C4″)** (`fs6::params::P17S`, refv "P17S", SPEC-S v2): the
-- old P17's stack, header, Keccak parts and §T sub-schedules with C4″'s five WHIR levels (heights 20, 18, 18, 15, 12;
-- caps 2^[7,6,6,6,6]; openings 117, 56, 29, 28, 29; OOD grinds 16, 16, 16, 16, 13; query grinds 14, 18, 16, 12, 10),
-- `qS = 4,284`, `|π| = 248,168`. Redefined in place: no build produces the old P17 any more, so every `P17` theorem is
-- meant at the new shape (`Lvm6FormatP17S.P17S` is the same term). Levels 1 and 2 share the commitment key (18, 32), so
-- `shapeOK` (with `V.levsOK`) fails and `shapeOKS` (with `levKeysOK`) is checked instead.
import Lvm6Format
import Lvm6Params17
import Lvm6VSched17

/-!
# The shape `P17` (FORMAT6 v2.6)

`P17` is the port's shape (P17-freeze §0, §1.1): `N★ = 2^17`, `κ = 18`, `κs = 13`, `M = 24`, 46 lanes,
`phiVars = 43`, the final polynomial of `2^2 + 4` scalars, two tail rounds. **H7: `P17` is P17S (C4″)**: the five WHIR
levels `ht = 20, 18, 18, 15, 12`, caps `2^[7,6,6,6,6]`, openings `117, 56, 29, 28, 29`, OOD grinds `16, 16, 16, 16, 13`,
query grinds `14, 18, 16, 12, 10`; `qS = 4,284`, `|π| = 248,168` (FORMAT6 v2.6's P17: `ht = 20 … 16`, `qS = 4,106`,
`|π| = 230,424`). Its sub-schedules `subT17` are `subT18` with 18 relayout rounds (`C_rec = ⟨18, 33·2^18⟩`).
`P18` stays as it is until the port's rename (C1).

Every statement has the form of its `P18` counterpart in `Lvm6Format` (and `Lvm6FSCert` for the two ties to
`qS`/`qV`), with `P17`, `subT17`, `V.sched17`, `V.levs17` and PARAM's row at `M = 24` (`Lvm6.Params17`).
-/

set_option autoImplicit false

namespace Lvm6

open RecursionFast LeanVM.Parameters

/-- The sub-schedules of `P17` (P17-freeze §1.1): `subT18`'s, except the typed phases' relayout, 18 rounds
(`C_rec` is one slot of `2^18` words): 83 draws and 174 scalars (FORMAT6 v2.6 §6.4a). The sponge lists are
`subT18`'s by reference, so `Lvm6IntTies.subT18_sponge_eq` holds for them by `rfl`. -/
def subT17 : SubT where
  spCaller := subT18.spCaller
  spLink := subT18.spLink
  typed := rep 20 [.G 1] ++ rep 20 (rnd 2 2) ++ rnd 3 2 ++ rep 21 (rnd 2 2) ++ [.E 4, .E 4] ++
    rep 18 (rnd 2 2) ++ [.E 1] ++ rep 2 [.G 1] ++ rnd 44 6
  bus := subT18.bus

/-- **The shape `P17` = P17S (C4″)** (H7; was FORMAT6 v2.6's port shape): `N★ = 2^17`, `κ = 18`, `κs = 13`, `M = 24`,
46 lanes, C4″'s five WHIR levels, `phiVars = 43`, the sub-schedules `subT17`; `qS = 4,284`, `|π| = 248,168`. -/
def P17 : Shape where
  logN := 17
  κ := 18
  κs := 13
  M := 24
  lanes := 46
  phiVars := 43
  layers := 12
  prodLen := 47
  posRounds := 11
  levels := [⟨20, 7, 368, 117, 6, 10, 16, 14⟩, ⟨18, 6, 256, 56, 4, 10, 16, 18⟩, ⟨18, 6, 256, 29, 4, 10, 16, 16⟩,
    ⟨15, 6, 256, 28, 4, 10, 16, 12⟩, ⟨12, 6, 256, 29, 4, 10, 13, 10⟩]
  finalLen := 8
  tail := 2
  gRing := 13
  J₀ := 53
  L₀ := 69
  gr := grinds18
  subT := subT17
  qS := 4284
  piLen := 248168

/-! ## The counts of `P17` (kernel-checked against FORMAT6 v2.6 §6–§7 and `Lvm6.Params17`) -/

/-- **`qS` is the schedule's query count** (P17S (C4″): `4,090 + Q_sp + Q_ty + Q_mb`). -/
theorem qS_P17 : qSOf P17 = P17.qS := by decide +kernel

/-- **`|π|` is the header and the schedule's bytes.** -/
theorem piLen_P17 : piLenOf P17 = P17.piLen := by decide +kernel

/-- **The length rule holds** for `P17`'s schedule (and every query is within `2^20` bytes). -/
theorem fsLenOK_P17 : fsLenOK P17 = true := by decide +kernel

/-! ## The commitment keys (H7) -/

/-- **Every level's key finds a level with its cap and occupied words** (`V.levsOK` without the openings): what the
scheme's `V.capOfL`/`V.occL` lookups need. -/
def levKeysOK (L : List V.Lev) : Bool :=
  L.all fun l => (V.levOf L l.ht l.wd).all fun m => m.lv == l.lv && m.oc == l.oc

/-- `V.levsOK` gives `levKeysOK`. -/
theorem levKeysOK_of_levsOK {L : List V.Lev} (h : V.levsOK L = true) : levKeysOK L = true := by
  unfold levKeysOK
  unfold V.levsOK at h
  rw [List.all_eq_true] at h ⊢
  intro l hl
  have e : V.levOf L l.ht l.wd = some l := by simpa using h l hl
  rw [e]
  simp

/-- **`shapeOK` with `levKeysOK`** in place of `V.levsOK` (a repeated key with different openings is allowed: the
scheme reads only the cap level and occupied words by key, and the openings by level index). -/
def shapeOKS (sh : Shape) : Bool :=
  decide (sh.lanes ≤ 64) && !sh.levels.isEmpty && decide ((sh.lvl 0).fold = 6) &&
    decide ((sh.lvl 0).leafB = 8 * sh.lanes) &&
    (sh.levels.drop 1).all (fun lv => decide (lv.leafB = 16 * 2 ^ lv.fold)) &&
    sh.levels.all (fun lv => decide (lv.lv ≤ lv.ht) && decide (lv.ht ≤ 128) && decide (0 < lv.ht)) &&
    decide ((sh.levels.map (·.fold)).sum + sh.tail = sh.M) &&
    decide (sh.finalLen = 2 ^ sh.tail + (sh.lvl (sh.levels.length - 1)).fold) &&
    levKeysOK sh.levs

/-- `shapeOK` gives `shapeOKS`. -/
theorem shapeOKS_of_shapeOK {sh : Shape} (h : shapeOK sh = true) : shapeOKS sh = true := by
  unfold shapeOK at h
  unfold shapeOKS
  simp only [Bool.and_eq_true] at h ⊢
  exact ⟨h.1, levKeysOK_of_levsOK h.2⟩

theorem shapeOKS_P17 : shapeOKS P17 = true := by decide +kernel

/-- `P17` (C4″) repeats the key `(18, 32)` with other openings, so `V.levsOK` fails (`shapeOK` with it). -/
theorem levsOK_P17_false : V.levsOK P17.levs = false ∧ shapeOK P17 = false := by decide +kernel

/-- **The repeated key** `(18, 32)`: levels 1 and 2, cap `2^6`, 32 occupied words, 56 and 28 openings. -/
theorem levKeys_P17 :
    P17.levs.map (fun l => (l.ht, l.wd, l.lv, l.oc)) =
      [(20, 64, 7, 46), (18, 32, 6, 32), (18, 32, 6, 32), (15, 32, 6, 32), (12, 32, 6, 32)] ∧
    P17.levs.map (·.t) = [117, 56, 29, 28, 29] := by
  decide +kernel

theorem stackOK_P17 : stackOK P17 = true := by decide +kernel

/-- The seed of `P17` is 856 bytes (`|HDR| = 824`, unchanged by H7). -/
theorem seedLen_P17 : seedLen P17 = 856 ∧ hdrLen P17 = 824 := by decide

/-- `qS ≤ qV = 16384` (PARAM at `M = 24`). -/
theorem qS_le_qV_P17 : P17.qS ≤ Params17.qV := by decide

/-- **One schedule**: `sched6 P17` is V1's `sched17` with `P17`'s sponge part and §T lists, and `P17`'s levels
are V1's `levs17`; FORMAT6 v2.6's §6 table is V1's `counts_*_17`. -/
theorem sched6_P17 :
    sched6 P17 = V.sched17 (P17.spongePart ++ subT17.typed ++ subT17.bus) ∧ P17.levs = V.levs17 := by
  decide +kernel

/-- `qS` is `4,090 + Q_sp + Q_ty + Q_mb` (P17S (C4″)), with the sponge core 298. -/
theorem qS_split_P17 :
    qSOf P17 = 4104 + V.queriesOf P17.levs (subT17.spCaller ++ subT17.spLink) +
      V.queriesOf P17.levs subT17.typed + V.queriesOf P17.levs subT17.bus := by
  decide +kernel

/-- **`P17` is the ledger's row** (`Lvm6.Params17`, C4″): stack, lanes, the levels' sizes, folds, openings, caps and
grinds, the batch grind, `J₀`, the level-0 list within `L₀` (M2a: `L₀` is C4″'s list 69,
`L₀_P17`), the residual, and the grinds of the Keccak groups (tree rows 0–8, sponge rows 10–16, tail row 34). -/
theorem P17_params :
    P17.M = Params17.stackLog ∧ P17.lanes = Params17.leaf0Lanes ∧ P17.tail = Params17.residualLog ∧
    P17.gRing = Params17.batchGrind ∧ P17.J₀ = Params17.stackedClaims ∧
    Params17.listOf (Params17.levels.getD 0 (0, 0, 0, 0, [])) ≤ P17.L₀ ∧
    P17.levels.map (fun l => (l.ht, l.fold)) =
      Params17.levels.map (fun l => (l.1 + l.2.1, l.2.2.1)) ∧
    P17.levels.map (·.nOpen) = Params17.queries ∧ P17.levels.map (·.lv) = Params17.logCaps ∧
    P17.levels.map (·.gFold) = Params17.foldGrind ∧ P17.levels.map (·.gOod) = Params17.oodGrind ∧
    P17.levels.map (·.gQuery) = Params17.queryGrind ∧
    [P17.gr.rho, P17.gr.u, P17.gr.seg, P17.gr.layer, P17.gr.eqR, P17.gr.posR, P17.gr.beta,
      P17.gr.outR, P17.gr.inR] = (Params17.groups.take 9).map (·.2) ∧
    [P17.gr.seg, P17.gr.layer, P17.gr.eqR, P17.gr.posR, P17.gr.beta, P17.gr.outR, P17.gr.inR] =
      ((Params17.groups.drop 10).take 7).map (·.2) ∧
    P17.gr.tail = (Params17.groups.getD 34 (0, 0)).2 := by
  decide +kernel

/-- **`L₀`** (M2a): `L₀` is C4″'s level-0 list, 69. -/
theorem L₀_P17 : Params17.listOf (Params17.levels.getD 0 (0, 0, 0, 0, [])) = 69 ∧ P17.L₀ = 69 := by
  decide +kernel

/-- **The ring group at `J₀ = 53`, `L₀ = 69`** is admitted at grind 13 (`Lvm6AsmRing`'s row `(J₀ + 3)·L₀ = 3,864`). -/
theorem ring_P17 : Params.admits ((P17.J₀ + 3) * P17.L₀) P17.gRing = true := by decide

/-- **Grind 13 is the least**: the row `3,864` is not admitted at grind 12. -/
theorem ring_P17_least : Params.admits ((P17.J₀ + 3) * P17.L₀) (P17.gRing - 1) = false := by decide

/-- **`Params17.qS` is the schedule's count** (4,284; `Lvm6FSCert.qS_eq_params`'s form). -/
theorem qS_eq_params17 : qSOf P17 = Params17.qS := by decide +kernel

/-- `qV` is within `2^16` and covers `qS · 3/2` (`Lvm6FSCert.qV_ok_P18`'s form). -/
theorem qV_ok_P17 : Params17.qV ≤ 2 ^ 16 ∧ qSOf P17 * 3 / 2 ≤ Params17.qV := by decide +kernel

/-! ## The examples of FORMAT6 v2.6 §5 (non-vacuity of the codec at `P17`'s heights) -/

/-- §5: the positions of `00 01 … 1f` at level 0 (`ht = 20`). -/
theorem ans0_pos_P17 : posOf 20 ans0 = [131328, 16432, 460293, 36992, 789258, 57552] := by
  decide +kernel

/-- §5: the positions of `00 01 … 1f` at `ht = 16`: eight a draw, all 128 bits of `N` (the old P17's level 4). -/
theorem ans0_pos4_P17 : posOf 16 ans0 = [256, 770, 1284, 1798, 2312, 2826, 3340, 3854] := by
  decide +kernel

end Lvm6
