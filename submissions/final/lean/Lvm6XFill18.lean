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
  | 0 => tailOps 5 19 32 16 9 0
  | 1 => tailOps 4 17 64 12 6 1
  | _ => []

/-- **The opening's operations of a four-level ladder** (`openOpsOf` with levels 0–2 then the final level 3, its
openings at commitment 3). -/
def openOpsOf4 (rnd : ℕ → ℕ) (tails : ℕ → List Op) (nFin kqF nSum : ℕ) : List Op :=
  (List.replicate (rnd 0) roundOps).flatten ++ (tails 0 ++
  ((List.replicate (rnd 1) roundOps).flatten ++ (tails 1 ++
  ((List.replicate (rnd 2) roundOps).flatten ++ (tails 2 ++
  ((List.replicate (rnd 3) roundOps).flatten ++ (List.replicate nFin .rd ++
    ((.rd :: List.replicate (kqF + 1) .smp) ++ ([.opn 3] ++ sumOps nSum)))))))))

/-- **The opening's operations at `P17`** (final polynomial 261 scalars, 4 position draws, 8 tail rounds). -/
def opsG : List Op :=
  (List.replicate (rndD 0) roundOps).flatten ++ (tails17 0 ++
    ((List.replicate (rndD 1) roundOps).flatten ++ (tails17 1 ++
      ((List.replicate (rndD 2) roundOps).flatten ++ (List.replicate 261 .rd ++
        ([.smp] ++ ((.rd :: List.replicate 4 .smp) ++ ([.opn 2] ++ sumOps 8))))))))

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

/-- Segment 1 of `reqs` at `P17`: 3 levels' challenge pairs. -/
def reqs1 : List (ℕ × ℕ) :=
  (List.range 3).flatMap fun i ↦ (List.range (rndD i)).flatMap fun k ↦
    [(ND + baseD i + 7 * k + 5, FDep.ch i k), (ND + baseD i + 7 * k + 6, FDep.ch i k + 2)]

/-- Segment 2 of `reqs` at `P17`: 2 mid levels' high parts. -/
def reqs2 : List (ℕ × ℕ) :=
  (List.range 2).flatMap fun i ↦ (List.range (rndD i)).map fun k ↦
    (ND + baseD i + 7 * rndD i + k, FDep.hi i + 2 * k)

/-- Segment 3 of `reqs` at `P17`: 261 final scalars. -/
def reqs3 : List (ℕ × ℕ) :=
  (List.range 261).map fun k ↦ (ND + baseD 2 + 7 * 5 + k, FDep.s + 2 * k)

/-- **The requests** at `P17`: `(event index, cell)`. -/
def reqs : List (ℕ × ℕ) := reqs1 ++ reqs2 ++ reqs3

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
  .rd 60064 16,
  .rd 60080 16,
  .rd 60096 16,
  .rd 60112 16,
  .rd 60128 8,
  .smp 949,
  .smp 950,
  .rd 60136 16,
  .rd 60152 16,
  .rd 60168 16,
  .rd 60184 16,
  .rd 60200 8,
  .smp 951,
  .smp 952,
  .rd 60208 16,
  .rd 60224 16,
  .rd 60240 16,
  .rd 60256 16,
  .rd 60272 8,
  .smp 953,
  .smp 954,
  .rd 60280 16,
  .rd 60296 16,
  .rd 60312 16,
  .rd 60328 16,
  .rd 60344 8,
  .smp 955,
  .smp 956,
  .rd 60352 16,
  .rd 60368 16,
  .rd 60384 16,
  .rd 60400 16,
  .rd 60416 8,
  .smp 957,
  .smp 958,
  .rd 60424 16,
  .rd 60440 16,
  .rd 60456 16,
  .rd 60472 16,
  .rd 60488 16,
  .smp 959,
  .cap,
  .smp 960,
  .rd 60632 8,
  .smp 961,
  .smp 962,
  .smp 963,
  .smp 964,
  .smp 965,
  .smp 966,
  .smp 967,
  .smp 968,
  .smp 969,
  .smp 970,
  .smp 971,
  .smp 972,
  .smp 973,
  .smp 974,
  .smp 975,
  .smp 976,
  .smp 977,
  .rd 60640 16,
  .rd 60656 8,
  .smp 978,
  .smp 979,
  .smp 980,
  .smp 981,
  .smp 982,
  .smp 983,
  .smp 984,
  .smp 985,
  .smp 986,
  .smp 987,
  .smp 988,
  .opn,
  .rd 109048 16,
  .rd 109064 16,
  .rd 109080 16,
  .rd 109096 16,
  .rd 109112 8,
  .smp 989,
  .smp 990,
  .rd 109120 16,
  .rd 109136 16,
  .rd 109152 16,
  .rd 109168 16,
  .rd 109184 8,
  .smp 991,
  .smp 992,
  .rd 109192 16,
  .rd 109208 16,
  .rd 109224 16,
  .rd 109240 16,
  .rd 109256 8,
  .smp 993,
  .smp 994,
  .rd 109264 16,
  .rd 109280 16,
  .rd 109296 16,
  .rd 109312 16,
  .rd 109328 8,
  .smp 995,
  .smp 996,
  .rd 109336 16,
  .rd 109352 16,
  .rd 109368 16,
  .rd 109384 16,
  .smp 997,
  .cap,
  .smp 998,
  .rd 109528 8,
  .smp 999,
  .smp 1000,
  .smp 1001,
  .smp 1002,
  .smp 1003,
  .smp 1004,
  .smp 1005,
  .smp 1006,
  .smp 1007,
  .smp 1008,
  .smp 1009,
  .smp 1010,
  .smp 1011,
  .rd 109536 16,
  .rd 109552 8,
  .smp 1012,
  .smp 1013,
  .smp 1014,
  .smp 1015,
  .smp 1016,
  .smp 1017,
  .smp 1018,
  .smp 1019,
  .opn,
  .rd 139960 16,
  .rd 139976 16,
  .rd 139992 16,
  .rd 140008 16,
  .rd 140024 8,
  .smp 1020,
  .smp 1021,
  .rd 140032 16,
  .rd 140048 16,
  .rd 140064 16,
  .rd 140080 16,
  .rd 140096 8,
  .smp 1022,
  .smp 1023,
  .rd 140104 16,
  .rd 140120 16,
  .rd 140136 16,
  .rd 140152 16,
  .rd 140168 8,
  .smp 1024,
  .smp 1025,
  .rd 140176 16,
  .rd 140192 16,
  .rd 140208 16,
  .rd 140224 16,
  .rd 140240 8,
  .smp 1026,
  .smp 1027,
  .rd 140248 16,
  .rd 140264 16,
  .rd 140280 16,
  .rd 140296 16,
  .rd 140312 8,
  .smp 1028,
  .smp 1029,
  .rd 140320 16,
  .rd 140336 16,
  .rd 140352 16,
  .rd 140368 16,
  .rd 140384 16,
  .rd 140400 16,
  .rd 140416 16,
  .rd 140432 16,
  .rd 140448 16,
  .rd 140464 16,
  .rd 140480 16,
  .rd 140496 16,
  .rd 140512 16,
  .rd 140528 16,
  .rd 140544 16,
  .rd 140560 16,
  .rd 140576 16,
  .rd 140592 16,
  .rd 140608 16,
  .rd 140624 16,
  .rd 140640 16,
  .rd 140656 16,
  .rd 140672 16,
  .rd 140688 16,
  .rd 140704 16,
  .rd 140720 16,
  .rd 140736 16,
  .rd 140752 16,
  .rd 140768 16,
  .rd 140784 16,
  .rd 140800 16,
  .rd 140816 16,
  .rd 140832 16,
  .rd 140848 16,
  .rd 140864 16,
  .rd 140880 16,
  .rd 140896 16,
  .rd 140912 16,
  .rd 140928 16,
  .rd 140944 16,
  .rd 140960 16,
  .rd 140976 16,
  .rd 140992 16,
  .rd 141008 16,
  .rd 141024 16,
  .rd 141040 16,
  .rd 141056 16,
  .rd 141072 16,
  .rd 141088 16,
  .rd 141104 16,
  .rd 141120 16,
  .rd 141136 16,
  .rd 141152 16,
  .rd 141168 16,
  .rd 141184 16,
  .rd 141200 16,
  .rd 141216 16,
  .rd 141232 16,
  .rd 141248 16,
  .rd 141264 16,
  .rd 141280 16,
  .rd 141296 16,
  .rd 141312 16,
  .rd 141328 16,
  .rd 141344 16,
  .rd 141360 16,
  .rd 141376 16,
  .rd 141392 16,
  .rd 141408 16,
  .rd 141424 16,
  .rd 141440 16,
  .rd 141456 16,
  .rd 141472 16,
  .rd 141488 16,
  .rd 141504 16,
  .rd 141520 16,
  .rd 141536 16,
  .rd 141552 16,
  .rd 141568 16,
  .rd 141584 16,
  .rd 141600 16,
  .rd 141616 16,
  .rd 141632 16,
  .rd 141648 16,
  .rd 141664 16,
  .rd 141680 16,
  .rd 141696 16,
  .rd 141712 16,
  .rd 141728 16,
  .rd 141744 16,
  .rd 141760 16,
  .rd 141776 16,
  .rd 141792 16,
  .rd 141808 16,
  .rd 141824 16,
  .rd 141840 16,
  .rd 141856 16,
  .rd 141872 16,
  .rd 141888 16,
  .rd 141904 16,
  .rd 141920 16,
  .rd 141936 16,
  .rd 141952 16,
  .rd 141968 16,
  .rd 141984 16,
  .rd 142000 16,
  .rd 142016 16,
  .rd 142032 16,
  .rd 142048 16,
  .rd 142064 16,
  .rd 142080 16,
  .rd 142096 16,
  .rd 142112 16,
  .rd 142128 16,
  .rd 142144 16,
  .rd 142160 16,
  .rd 142176 16,
  .rd 142192 16,
  .rd 142208 16,
  .rd 142224 16,
  .rd 142240 16,
  .rd 142256 16,
  .rd 142272 16,
  .rd 142288 16,
  .rd 142304 16,
  .rd 142320 16,
  .rd 142336 16,
  .rd 142352 16,
  .rd 142368 16,
  .rd 142384 16,
  .rd 142400 16,
  .rd 142416 16,
  .rd 142432 16,
  .rd 142448 16,
  .rd 142464 16,
  .rd 142480 16,
  .rd 142496 16,
  .rd 142512 16,
  .rd 142528 16,
  .rd 142544 16,
  .rd 142560 16,
  .rd 142576 16,
  .rd 142592 16,
  .rd 142608 16,
  .rd 142624 16,
  .rd 142640 16,
  .rd 142656 16,
  .rd 142672 16,
  .rd 142688 16,
  .rd 142704 16,
  .rd 142720 16,
  .rd 142736 16,
  .rd 142752 16,
  .rd 142768 16,
  .rd 142784 16,
  .rd 142800 16,
  .rd 142816 16,
  .rd 142832 16,
  .rd 142848 16,
  .rd 142864 16,
  .rd 142880 16,
  .rd 142896 16,
  .rd 142912 16,
  .rd 142928 16,
  .rd 142944 16,
  .rd 142960 16,
  .rd 142976 16,
  .rd 142992 16,
  .rd 143008 16,
  .rd 143024 16,
  .rd 143040 16,
  .rd 143056 16,
  .rd 143072 16,
  .rd 143088 16,
  .rd 143104 16,
  .rd 143120 16,
  .rd 143136 16,
  .rd 143152 16,
  .rd 143168 16,
  .rd 143184 16,
  .rd 143200 16,
  .rd 143216 16,
  .rd 143232 16,
  .rd 143248 16,
  .rd 143264 16,
  .rd 143280 16,
  .rd 143296 16,
  .rd 143312 16,
  .rd 143328 16,
  .rd 143344 16,
  .rd 143360 16,
  .rd 143376 16,
  .rd 143392 16,
  .rd 143408 16,
  .rd 143424 16,
  .rd 143440 16,
  .rd 143456 16,
  .rd 143472 16,
  .rd 143488 16,
  .rd 143504 16,
  .rd 143520 16,
  .rd 143536 16,
  .rd 143552 16,
  .rd 143568 16,
  .rd 143584 16,
  .rd 143600 16,
  .rd 143616 16,
  .rd 143632 16,
  .rd 143648 16,
  .rd 143664 16,
  .rd 143680 16,
  .rd 143696 16,
  .rd 143712 16,
  .rd 143728 16,
  .rd 143744 16,
  .rd 143760 16,
  .rd 143776 16,
  .rd 143792 16,
  .rd 143808 16,
  .rd 143824 16,
  .rd 143840 16,
  .rd 143856 16,
  .rd 143872 16,
  .rd 143888 16,
  .rd 143904 16,
  .rd 143920 16,
  .rd 143936 16,
  .rd 143952 16,
  .rd 143968 16,
  .rd 143984 16,
  .rd 144000 16,
  .rd 144016 16,
  .rd 144032 16,
  .rd 144048 16,
  .rd 144064 16,
  .rd 144080 16,
  .rd 144096 16,
  .rd 144112 16,
  .rd 144128 16,
  .rd 144144 16,
  .rd 144160 16,
  .rd 144176 16,
  .rd 144192 16,
  .rd 144208 16,
  .rd 144224 16,
  .rd 144240 16,
  .rd 144256 16,
  .rd 144272 16,
  .rd 144288 16,
  .rd 144304 16,
  .rd 144320 16,
  .rd 144336 16,
  .rd 144352 16,
  .rd 144368 16,
  .rd 144384 16,
  .rd 144400 16,
  .rd 144416 16,
  .rd 144432 16,
  .rd 144448 16,
  .rd 144464 16,
  .rd 144480 16,
  .smp 1030,
  .rd 144496 8,
  .smp 1031,
  .smp 1032,
  .smp 1033,
  .smp 1034,
  .opn,
  .rd 170296 16,
  .rd 170312 16,
  .rd 170328 8,
  .smp 1035,
  .rd 170336 16,
  .rd 170352 16,
  .rd 170368 8,
  .smp 1036,
  .rd 170376 16,
  .rd 170392 16,
  .rd 170408 8,
  .smp 1037,
  .rd 170416 16,
  .rd 170432 16,
  .rd 170448 8,
  .smp 1038,
  .rd 170456 16,
  .rd 170472 16,
  .rd 170488 8,
  .smp 1039,
  .rd 170496 16,
  .rd 170512 16,
  .rd 170528 8,
  .smp 1040,
  .rd 170536 16,
  .rd 170552 16,
  .rd 170568 8,
  .smp 1041,
  .rd 170576 16,
  .rd 170592 16,
  .rd 170608 8,
  .smp 1042
]

theorem fillSources_eq : srcsD.drop 5077 = fillSources := by
  unfold srcsD
  rw [opsOf_P17, sched6_P17_eq]
  decide +kernel

theorem reqs_ge : reqs.all (fun r => decide (5077 ≤ r.1)) = true := by decide +kernel

private theorem reqs_mono :
    idxMono 5077 reqs1 = true ∧ idxMono 5077 reqs2 = true ∧ idxMono 5077 reqs3 = true := by
  decide +kernel

private theorem checkResolved17 :
    checkResolved pz6 1043 596 (resolve3 fillSources 5077 reqs1 reqs2 reqs3) = true := by
  decide +kernel

theorem fillTab_facts : fillTab.all (cpOK 33554432 67108864) = true ∧
    sortedLt (fillTab.map fun e ↦ e.2.2) = true ∧ reqs.all reqOK = true ∧ fillTab.length = 596 ∧
    0 < opsG.length ∧ opsG.length ≤ (opsOf P17.levs (sched6 P17)).length := by
  obtain ⟨hm1, hm2, hm3⟩ := reqs_mono
  obtain ⟨h1, h2, h3, h4⟩ := checkResolved_spec fillSources_eq hm1 hm2 hm3 checkResolved17
  have hND := ND_eq'
  have hNDv : ND = 5077 := rfl
  have hopsPos : 0 < opsG.length := by decide +kernel
  have hreq : reqs.all reqOK = true := by
    change reqs.all (fun r => srcOKAt pz6 (nCh6 P17) (srcsD.getD r.1 default)) = true
    rw [nCh6_P17]; exact h3
  exact ⟨h1, h2, hreq, h4, hopsPos, by omega⟩

/-- **The fill block's static facts at `P17`.** -/
theorem fill_ok : fillTab.all (cpOK 33554432 67108864) = true ∧ (fillTab.map fun e ↦ e.2.2).Nodup ∧
    reqs.all reqOK = true ∧ srcsD.length = (opsOf P17.levs (sched6 P17)).length ∧
    0 < opsG.length ∧ opsG.length ≤ (opsOf P17.levs (sched6 P17)).length ∧ fillTab.length = 596 := by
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

/-- **The fill block's cost at `P17`**: at most `12520` steps. -/
theorem cost_fillIR (t : ℕ) : cost fillIR t ≤ 12520 := by
  have h := cost_cpsIR t fillTab
  rw [fill_ok.2.2.2.2.2.2] at h
  unfold fillIR
  exact h

/-- **The fill block's size at `P17`**: at most `12520` statements. -/
theorem sizeIR_fillIR : sizeIR fillIR ≤ 12520 := by
  have h := sizeIR_cpsIR fillTab
  rw [fill_ok.2.2.2.2.2.2] at h
  unfold fillIR
  exact h

end Lvm6.X
