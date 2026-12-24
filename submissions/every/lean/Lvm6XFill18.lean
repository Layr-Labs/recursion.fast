import Lvm6XFillG
import Lvm6XLv18
import Lvm6XFront6

set_option autoImplicit false

namespace Lvm6.X

open RecursionFast Lvm Lvm.X Lvm6.Whir

def FDep : FrontA := ⟨fun i k ↦ 33554432 + 32 * i + 4 * k, fun i ↦ 33554688 + 16 * i, 33554944⟩

/-! ## The fill block -/

/-- **The tails at `P17`**: `(nh, ht, wd, ko, kq, i)` per level. -/
def tails17 : ℕ → List Op
  | 0 => tailOps 5 22 32 16 6 0
  | 1 => tailOps 4 21 32 12 5 1
  | _ => []

/-- **The opening's operations of a four-level ladder** (`openOpsOf` with levels 0–2 then the final level 3, its
openings at commitment 3). -/
def openOpsOf4 (rnd : ℕ → ℕ) (tails : ℕ → List Op) (nFin kqF nSum : ℕ) : List Op :=
  (List.replicate (rnd 0) roundOps).flatten ++ (tails 0 ++
  ((List.replicate (rnd 1) roundOps).flatten ++ (tails 1 ++
  ((List.replicate (rnd 2) roundOps).flatten ++ (tails 2 ++
  ((List.replicate (rnd 3) roundOps).flatten ++ (List.replicate nFin .rd ++
    ((.rd :: List.replicate (kqF + 1) .smp) ++ ([.opn 3] ++ sumOps nSum)))))))))

/-- **The opening's operations at `P17`** (final polynomial 516 scalars, 5 position draws, 9 tail rounds). -/
def opsG : List Op :=
  (List.replicate (rndD 0) roundOps).flatten ++ (tails17 0 ++
    ((List.replicate (rndD 1) roundOps).flatten ++ (tails17 1 ++
      ((List.replicate (rndD 2) roundOps).flatten ++ (List.replicate 516 .rd ++
        ([.smp] ++ ((.rd :: List.replicate 4 .smp) ++ ([.opn 2] ++ sumOps 9))))))))

/-- **W1's opening at `P17` (`opsD`) is `opsG`.** -/
theorem opsD_eq : opsD = opsG := rfl

/-- The events of tail `i`. -/
def tlD (i : ℕ) : ℕ := (tails17 i).length

/-- Level `i`'s first event in the opening's log. -/
def baseD : ℕ → ℕ
  | 0 => 0
  | i + 1 => baseD i + 7 * rndD i + tlD i

/-- The opening's first event in the history at `P17`. -/
def ND : ℕ := 5077

/-- `ND` is the history's events before the opening. -/
theorem ND_eq' : ND = (opsOf P17.levs (sched6 P17)).length - opsG.length := by
  rw [opsOf_P17]
  decide +kernel

/-- **The requests** at `P17`: `(event index, cell)`. -/
def reqs : List (ℕ × ℕ) :=
  ((List.range 3).flatMap fun i ↦ (List.range (rndD i)).flatMap fun k ↦
    [(ND + baseD i + 7 * k + 5, FDep.ch i k), (ND + baseD i + 7 * k + 6, FDep.ch i k + 2)]) ++
  ((List.range 2).flatMap fun i ↦ (List.range (rndD i)).map fun k ↦
    (ND + baseD i + 7 * rndD i + k, FDep.hi i + 2 * k)) ++
  ((List.range 516).map fun k ↦ (ND + baseD 2 + 7 * 4 + k, FDep.s + 2 * k))

/-- **The copies** at `P17`. -/
def fillTab : List (Bool × ℕ × ℕ) := reqs.flatMap fun r ↦ cpOf (srcsD.getD r.1 default) r.2

/-- **The fill block** at `P17`. -/
def fillIR : XIR := cpsIR fillTab

/-- A request's source at `P17`: a draw inside the chain, or a 16-byte read of π, word-aligned. -/
def reqOK (r : ℕ × ℕ) : Bool :=
  match srcsD.getD r.1 default with
  | .smp p => decide (p < nCh6 P17)
  | .rd off w => decide (w = 16) && decide (off % 8 = 0) && decide (off + 16 ≤ pz6)
  | _ => false

def fillSources : List Src := [
  .rd 60960 16, .rd 60976 16, .rd 60992 16, .rd 61008 16, .rd 61024 8, .smp 949,
  .smp 950, .rd 61032 16, .rd 61048 16, .rd 61064 16, .rd 61080 16, .rd 61096 8,
  .smp 951, .smp 952, .rd 61104 16, .rd 61120 16, .rd 61136 16, .rd 61152 16,
  .rd 61168 8, .smp 953, .smp 954, .rd 61176 16, .rd 61192 16, .rd 61208 16,
  .rd 61224 16, .rd 61240 8, .smp 955, .smp 956, .rd 61248 16, .rd 61264 16,
  .rd 61280 16, .rd 61296 16, .rd 61312 8, .smp 957, .smp 958, .rd 61320 16,
  .rd 61336 16, .rd 61352 16, .rd 61368 16, .rd 61384 16, .smp 959, .cap,
  .smp 960, .rd 61912 8, .smp 961, .smp 962, .smp 963, .smp 964,
  .smp 965, .smp 966, .smp 967, .smp 968, .smp 969, .smp 970,
  .smp 971, .smp 972, .smp 973, .smp 974, .smp 975, .smp 976,
  .smp 977, .rd 61920 16, .rd 61936 8, .smp 978, .smp 979, .smp 980,
  .smp 981, .smp 982, .smp 983, .smp 984, .smp 985, .opn,
  .rd 88312 16, .rd 88328 16, .rd 88344 16, .rd 88360 16, .rd 88376 8, .smp 986,
  .smp 987, .rd 88384 16, .rd 88400 16, .rd 88416 16, .rd 88432 16, .rd 88448 8,
  .smp 988, .smp 989, .rd 88456 16, .rd 88472 16, .rd 88488 16, .rd 88504 16,
  .rd 88520 8, .smp 990, .smp 991, .rd 88528 16, .rd 88544 16, .rd 88560 16,
  .rd 88576 16, .rd 88592 8, .smp 992, .smp 993, .rd 88600 16, .rd 88616 16,
  .rd 88632 16, .rd 88648 16, .smp 994, .cap, .smp 995, .rd 88920 8,
  .smp 996, .smp 997, .smp 998, .smp 999, .smp 1000, .smp 1001,
  .smp 1002, .smp 1003, .smp 1004, .smp 1005, .smp 1006, .smp 1007,
  .smp 1008, .rd 88928 16, .rd 88944 8, .smp 1009, .smp 1010, .smp 1011,
  .smp 1012, .smp 1013, .smp 1014, .smp 1015, .opn, .rd 110584 16,
  .rd 110600 16, .rd 110616 16, .rd 110632 16, .rd 110648 8, .smp 1016, .smp 1017,
  .rd 110656 16, .rd 110672 16, .rd 110688 16, .rd 110704 16, .rd 110720 8, .smp 1018,
  .smp 1019, .rd 110728 16, .rd 110744 16, .rd 110760 16, .rd 110776 16, .rd 110792 8,
  .smp 1020, .smp 1021, .rd 110800 16, .rd 110816 16, .rd 110832 16, .rd 110848 16,
  .rd 110864 8, .smp 1022, .smp 1023, .rd 110872 16, .rd 110888 16, .rd 110904 16,
  .rd 110920 16, .rd 110936 16, .rd 110952 16, .rd 110968 16, .rd 110984 16, .rd 111000 16,
  .rd 111016 16, .rd 111032 16, .rd 111048 16, .rd 111064 16, .rd 111080 16, .rd 111096 16,
  .rd 111112 16, .rd 111128 16, .rd 111144 16, .rd 111160 16, .rd 111176 16, .rd 111192 16,
  .rd 111208 16, .rd 111224 16, .rd 111240 16, .rd 111256 16, .rd 111272 16, .rd 111288 16,
  .rd 111304 16, .rd 111320 16, .rd 111336 16, .rd 111352 16, .rd 111368 16, .rd 111384 16,
  .rd 111400 16, .rd 111416 16, .rd 111432 16, .rd 111448 16, .rd 111464 16, .rd 111480 16,
  .rd 111496 16, .rd 111512 16, .rd 111528 16, .rd 111544 16, .rd 111560 16, .rd 111576 16,
  .rd 111592 16, .rd 111608 16, .rd 111624 16, .rd 111640 16, .rd 111656 16, .rd 111672 16,
  .rd 111688 16, .rd 111704 16, .rd 111720 16, .rd 111736 16, .rd 111752 16, .rd 111768 16,
  .rd 111784 16, .rd 111800 16, .rd 111816 16, .rd 111832 16, .rd 111848 16, .rd 111864 16,
  .rd 111880 16, .rd 111896 16, .rd 111912 16, .rd 111928 16, .rd 111944 16, .rd 111960 16,
  .rd 111976 16, .rd 111992 16, .rd 112008 16, .rd 112024 16, .rd 112040 16, .rd 112056 16,
  .rd 112072 16, .rd 112088 16, .rd 112104 16, .rd 112120 16, .rd 112136 16, .rd 112152 16,
  .rd 112168 16, .rd 112184 16, .rd 112200 16, .rd 112216 16, .rd 112232 16, .rd 112248 16,
  .rd 112264 16, .rd 112280 16, .rd 112296 16, .rd 112312 16, .rd 112328 16, .rd 112344 16,
  .rd 112360 16, .rd 112376 16, .rd 112392 16, .rd 112408 16, .rd 112424 16, .rd 112440 16,
  .rd 112456 16, .rd 112472 16, .rd 112488 16, .rd 112504 16, .rd 112520 16, .rd 112536 16,
  .rd 112552 16, .rd 112568 16, .rd 112584 16, .rd 112600 16, .rd 112616 16, .rd 112632 16,
  .rd 112648 16, .rd 112664 16, .rd 112680 16, .rd 112696 16, .rd 112712 16, .rd 112728 16,
  .rd 112744 16, .rd 112760 16, .rd 112776 16, .rd 112792 16, .rd 112808 16, .rd 112824 16,
  .rd 112840 16, .rd 112856 16, .rd 112872 16, .rd 112888 16, .rd 112904 16, .rd 112920 16,
  .rd 112936 16, .rd 112952 16, .rd 112968 16, .rd 112984 16, .rd 113000 16, .rd 113016 16,
  .rd 113032 16, .rd 113048 16, .rd 113064 16, .rd 113080 16, .rd 113096 16, .rd 113112 16,
  .rd 113128 16, .rd 113144 16, .rd 113160 16, .rd 113176 16, .rd 113192 16, .rd 113208 16,
  .rd 113224 16, .rd 113240 16, .rd 113256 16, .rd 113272 16, .rd 113288 16, .rd 113304 16,
  .rd 113320 16, .rd 113336 16, .rd 113352 16, .rd 113368 16, .rd 113384 16, .rd 113400 16,
  .rd 113416 16, .rd 113432 16, .rd 113448 16, .rd 113464 16, .rd 113480 16, .rd 113496 16,
  .rd 113512 16, .rd 113528 16, .rd 113544 16, .rd 113560 16, .rd 113576 16, .rd 113592 16,
  .rd 113608 16, .rd 113624 16, .rd 113640 16, .rd 113656 16, .rd 113672 16, .rd 113688 16,
  .rd 113704 16, .rd 113720 16, .rd 113736 16, .rd 113752 16, .rd 113768 16, .rd 113784 16,
  .rd 113800 16, .rd 113816 16, .rd 113832 16, .rd 113848 16, .rd 113864 16, .rd 113880 16,
  .rd 113896 16, .rd 113912 16, .rd 113928 16, .rd 113944 16, .rd 113960 16, .rd 113976 16,
  .rd 113992 16, .rd 114008 16, .rd 114024 16, .rd 114040 16, .rd 114056 16, .rd 114072 16,
  .rd 114088 16, .rd 114104 16, .rd 114120 16, .rd 114136 16, .rd 114152 16, .rd 114168 16,
  .rd 114184 16, .rd 114200 16, .rd 114216 16, .rd 114232 16, .rd 114248 16, .rd 114264 16,
  .rd 114280 16, .rd 114296 16, .rd 114312 16, .rd 114328 16, .rd 114344 16, .rd 114360 16,
  .rd 114376 16, .rd 114392 16, .rd 114408 16, .rd 114424 16, .rd 114440 16, .rd 114456 16,
  .rd 114472 16, .rd 114488 16, .rd 114504 16, .rd 114520 16, .rd 114536 16, .rd 114552 16,
  .rd 114568 16, .rd 114584 16, .rd 114600 16, .rd 114616 16, .rd 114632 16, .rd 114648 16,
  .rd 114664 16, .rd 114680 16, .rd 114696 16, .rd 114712 16, .rd 114728 16, .rd 114744 16,
  .rd 114760 16, .rd 114776 16, .rd 114792 16, .rd 114808 16, .rd 114824 16, .rd 114840 16,
  .rd 114856 16, .rd 114872 16, .rd 114888 16, .rd 114904 16, .rd 114920 16, .rd 114936 16,
  .rd 114952 16, .rd 114968 16, .rd 114984 16, .rd 115000 16, .rd 115016 16, .rd 115032 16,
  .rd 115048 16, .rd 115064 16, .rd 115080 16, .rd 115096 16, .rd 115112 16, .rd 115128 16,
  .rd 115144 16, .rd 115160 16, .rd 115176 16, .rd 115192 16, .rd 115208 16, .rd 115224 16,
  .rd 115240 16, .rd 115256 16, .rd 115272 16, .rd 115288 16, .rd 115304 16, .rd 115320 16,
  .rd 115336 16, .rd 115352 16, .rd 115368 16, .rd 115384 16, .rd 115400 16, .rd 115416 16,
  .rd 115432 16, .rd 115448 16, .rd 115464 16, .rd 115480 16, .rd 115496 16, .rd 115512 16,
  .rd 115528 16, .rd 115544 16, .rd 115560 16, .rd 115576 16, .rd 115592 16, .rd 115608 16,
  .rd 115624 16, .rd 115640 16, .rd 115656 16, .rd 115672 16, .rd 115688 16, .rd 115704 16,
  .rd 115720 16, .rd 115736 16, .rd 115752 16, .rd 115768 16, .rd 115784 16, .rd 115800 16,
  .rd 115816 16, .rd 115832 16, .rd 115848 16, .rd 115864 16, .rd 115880 16, .rd 115896 16,
  .rd 115912 16, .rd 115928 16, .rd 115944 16, .rd 115960 16, .rd 115976 16, .rd 115992 16,
  .rd 116008 16, .rd 116024 16, .rd 116040 16, .rd 116056 16, .rd 116072 16, .rd 116088 16,
  .rd 116104 16, .rd 116120 16, .rd 116136 16, .rd 116152 16, .rd 116168 16, .rd 116184 16,
  .rd 116200 16, .rd 116216 16, .rd 116232 16, .rd 116248 16, .rd 116264 16, .rd 116280 16,
  .rd 116296 16, .rd 116312 16, .rd 116328 16, .rd 116344 16, .rd 116360 16, .rd 116376 16,
  .rd 116392 16, .rd 116408 16, .rd 116424 16, .rd 116440 16, .rd 116456 16, .rd 116472 16,
  .rd 116488 16, .rd 116504 16, .rd 116520 16, .rd 116536 16, .rd 116552 16, .rd 116568 16,
  .rd 116584 16, .rd 116600 16, .rd 116616 16, .rd 116632 16, .rd 116648 16, .rd 116664 16,
  .rd 116680 16, .rd 116696 16, .rd 116712 16, .rd 116728 16, .rd 116744 16, .rd 116760 16,
  .rd 116776 16, .rd 116792 16, .rd 116808 16, .rd 116824 16, .rd 116840 16, .rd 116856 16,
  .rd 116872 16, .rd 116888 16, .rd 116904 16, .rd 116920 16, .rd 116936 16, .rd 116952 16,
  .rd 116968 16, .rd 116984 16, .rd 117000 16, .rd 117016 16, .rd 117032 16, .rd 117048 16,
  .rd 117064 16, .rd 117080 16, .rd 117096 16, .rd 117112 16, .rd 117128 16, .rd 117144 16,
  .rd 117160 16, .rd 117176 16, .rd 117192 16, .rd 117208 16, .rd 117224 16, .rd 117240 16,
  .rd 117256 16, .rd 117272 16, .rd 117288 16, .rd 117304 16, .rd 117320 16, .rd 117336 16,
  .rd 117352 16, .rd 117368 16, .rd 117384 16, .rd 117400 16, .rd 117416 16, .rd 117432 16,
  .rd 117448 16, .rd 117464 16, .rd 117480 16, .rd 117496 16, .rd 117512 16, .rd 117528 16,
  .rd 117544 16, .rd 117560 16, .rd 117576 16, .rd 117592 16, .rd 117608 16, .rd 117624 16,
  .rd 117640 16, .rd 117656 16, .rd 117672 16, .rd 117688 16, .rd 117704 16, .rd 117720 16,
  .rd 117736 16, .rd 117752 16, .rd 117768 16, .rd 117784 16, .rd 117800 16, .rd 117816 16,
  .rd 117832 16, .rd 117848 16, .rd 117864 16, .rd 117880 16, .rd 117896 16, .rd 117912 16,
  .rd 117928 16, .rd 117944 16, .rd 117960 16, .rd 117976 16, .rd 117992 16, .rd 118008 16,
  .rd 118024 16, .rd 118040 16, .rd 118056 16, .rd 118072 16, .rd 118088 16, .rd 118104 16,
  .rd 118120 16, .rd 118136 16, .rd 118152 16, .rd 118168 16, .rd 118184 16, .rd 118200 16,
  .rd 118216 16, .rd 118232 16, .rd 118248 16, .rd 118264 16, .rd 118280 16, .rd 118296 16,
  .rd 118312 16, .rd 118328 16, .rd 118344 16, .rd 118360 16, .rd 118376 16, .rd 118392 16,
  .rd 118408 16, .rd 118424 16, .rd 118440 16, .rd 118456 16, .rd 118472 16, .rd 118488 16,
  .rd 118504 16, .rd 118520 16, .rd 118536 16, .rd 118552 16, .rd 118568 16, .rd 118584 16,
  .rd 118600 16, .rd 118616 16, .rd 118632 16, .rd 118648 16, .rd 118664 16, .rd 118680 16,
  .rd 118696 16, .rd 118712 16, .rd 118728 16, .rd 118744 16, .rd 118760 16, .rd 118776 16,
  .rd 118792 16, .rd 118808 16, .rd 118824 16, .rd 118840 16, .rd 118856 16, .rd 118872 16,
  .rd 118888 16, .rd 118904 16, .rd 118920 16, .rd 118936 16, .rd 118952 16, .rd 118968 16,
  .rd 118984 16, .rd 119000 16, .rd 119016 16, .rd 119032 16, .rd 119048 16, .rd 119064 16,
  .rd 119080 16, .rd 119096 16, .rd 119112 16, .smp 1024, .rd 119128 8, .smp 1025,
  .smp 1026, .smp 1027, .smp 1028, .opn, .rd 136608 16, .rd 136624 16,
  .rd 136640 8, .smp 1029, .rd 136648 16, .rd 136664 16, .rd 136680 8, .smp 1030,
  .rd 136688 16, .rd 136704 16, .rd 136720 8, .smp 1031, .rd 136728 16, .rd 136744 16,
  .rd 136760 8, .smp 1032, .rd 136768 16, .rd 136784 16, .rd 136800 8, .smp 1033,
  .rd 136808 16, .rd 136824 16, .rd 136840 8, .smp 1034, .rd 136848 16, .rd 136864 16,
  .rd 136880 8, .smp 1035, .rd 136888 16, .rd 136904 16, .rd 136920 8, .smp 1036,
  .rd 136928 16, .rd 136944 16, .rd 136960 8, .smp 1037
]

theorem fillSources_eq : srcsD.drop 5077 = fillSources := by
  unfold srcsD
  rw [opsOf_P17, sched6_P17_eq]
  decide +kernel

theorem reqs_ge : reqs.all (fun r => decide (5077 ≤ r.1)) = true := by decide +kernel

theorem fillTab_facts : fillTab.all (cpOK 33554432 67108864) = true ∧
    sortedLt (fillTab.map fun e ↦ e.2.2) = true ∧ reqs.all reqOK = true ∧ fillTab.length = 1102 ∧
    0 < opsG.length ∧ opsG.length ≤ (opsOf P17.levs (sched6 P17)).length := by
  have ht : fillTab = reqs.flatMap (fun r => cpOf (fillSources.getD (r.1 - 5077) default) r.2) := by
    unfold fillTab
    rw [flatMap_getD_drop srcsD default 5077 cpOf reqs reqs_ge, fillSources_eq]
  have hr : reqs.all reqOK =
      reqs.all (fun r => srcOKAt pz6 (nCh6 P17) (fillSources.getD (r.1 - 5077) default)) := by
    change reqs.all (fun r => srcOKAt pz6 (nCh6 P17) (srcsD.getD r.1 default)) = _
    rw [all_getD_drop srcsD default 5077 (srcOKAt pz6 (nCh6 P17)) reqs reqs_ge, fillSources_eq]
  rw [ht, hr, nCh6_P17, opsOf_P17]
  decide +kernel

/-- **The fill block's static facts at `P17`.** -/
theorem fill_ok : fillTab.all (cpOK 33554432 67108864) = true ∧ (fillTab.map fun e ↦ e.2.2).Nodup ∧
    reqs.all reqOK = true ∧ srcsD.length = (opsOf P17.levs (sched6 P17)).length ∧
    0 < opsG.length ∧ opsG.length ≤ (opsOf P17.levs (sched6 P17)).length ∧ fillTab.length = 1102 := by
  obtain ⟨a, b, c, d, e, f⟩ := fillTab_facts
  exact ⟨a, nodup_of_sortedLt b, c, length_srcsOp _ _ _ _ _ _ _ _, e, f, d⟩

/-- `wf_fillIR` (twin at `P17`). -/
theorem wf_fillIR : WF fillIR := by unfold fillIR; generalize fillTab = tab; exact wf_cpsIR tab
/-- `noLoopT_fillIR` (twin at `P17`). -/
theorem noLoopT_fillIR : NoLoopT fillIR := by unfold fillIR; generalize fillTab = tab; exact noLoopT_cpsIR tab
/-- `outs_fillIR` (twin at `P17`). -/
theorem outs_fillIR (t : ℕ) : outs fillIR t = 0 := by unfold fillIR; exact outs_cpsIR t fillTab
/-- `hasOut_fillIR` (twin at `P17`). -/
theorem hasOut_fillIR : hasOut fillIR = false := by unfold fillIR; exact hasOut_cpsIR fillTab

/-- **The fill block's cost at `P17`**: at most `23146` steps. -/
theorem cost_fillIR (t : ℕ) : cost fillIR t ≤ 23146 := by
  have h := cost_cpsIR t fillTab
  rw [fill_ok.2.2.2.2.2.2] at h
  unfold fillIR
  exact h

/-- **The fill block's size at `P17`**: at most `23146` statements. -/
theorem sizeIR_fillIR : sizeIR fillIR ≤ 23146 := by
  have h := sizeIR_cpsIR fillTab
  rw [fill_ok.2.2.2.2.2.2] at h
  unfold fillIR
  exact h

end Lvm6.X
