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
def ND : ℕ := 4269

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
  ((List.range 261).map fun k ↦ (ND + baseD 2 + 7 * 5 + k, FDep.s + 2 * k))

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
  .rd 45504 16,
  .rd 45520 16,
  .rd 45536 16,
  .rd 45552 16,
  .rd 45568 8,
  .smp 1017,
  .smp 1018,
  .rd 45576 16,
  .rd 45592 16,
  .rd 45608 16,
  .rd 45624 16,
  .rd 45640 8,
  .smp 1019,
  .smp 1020,
  .rd 45648 16,
  .rd 45664 16,
  .rd 45680 16,
  .rd 45696 16,
  .rd 45712 8,
  .smp 1021,
  .smp 1022,
  .rd 45720 16,
  .rd 45736 16,
  .rd 45752 16,
  .rd 45768 16,
  .rd 45784 8,
  .smp 1023,
  .smp 1024,
  .rd 45792 16,
  .rd 45808 16,
  .rd 45824 16,
  .rd 45840 16,
  .rd 45856 8,
  .smp 1025,
  .smp 1026,
  .rd 45864 16,
  .rd 45880 16,
  .rd 45896 16,
  .rd 45912 16,
  .rd 45928 16,
  .smp 1027,
  .cap,
  .smp 1028,
  .rd 46072 8,
  .smp 1029,
  .smp 1030,
  .smp 1031,
  .smp 1032,
  .smp 1033,
  .smp 1034,
  .smp 1035,
  .smp 1036,
  .smp 1037,
  .smp 1038,
  .smp 1039,
  .smp 1040,
  .smp 1041,
  .smp 1042,
  .smp 1043,
  .smp 1044,
  .smp 1045,
  .rd 46080 16,
  .rd 46096 8,
  .smp 1046,
  .smp 1047,
  .smp 1048,
  .smp 1049,
  .smp 1050,
  .smp 1051,
  .smp 1052,
  .smp 1053,
  .smp 1054,
  .smp 1055,
  .smp 1056,
  .opn,
  .rd 94488 16,
  .rd 94504 16,
  .rd 94520 16,
  .rd 94536 16,
  .rd 94552 8,
  .smp 1057,
  .smp 1058,
  .rd 94560 16,
  .rd 94576 16,
  .rd 94592 16,
  .rd 94608 16,
  .rd 94624 8,
  .smp 1059,
  .smp 1060,
  .rd 94632 16,
  .rd 94648 16,
  .rd 94664 16,
  .rd 94680 16,
  .rd 94696 8,
  .smp 1061,
  .smp 1062,
  .rd 94704 16,
  .rd 94720 16,
  .rd 94736 16,
  .rd 94752 16,
  .rd 94768 8,
  .smp 1063,
  .smp 1064,
  .rd 94776 16,
  .rd 94792 16,
  .rd 94808 16,
  .rd 94824 16,
  .smp 1065,
  .cap,
  .smp 1066,
  .rd 94968 8,
  .smp 1067,
  .smp 1068,
  .smp 1069,
  .smp 1070,
  .smp 1071,
  .smp 1072,
  .smp 1073,
  .smp 1074,
  .smp 1075,
  .smp 1076,
  .smp 1077,
  .smp 1078,
  .smp 1079,
  .rd 94976 16,
  .rd 94992 8,
  .smp 1080,
  .smp 1081,
  .smp 1082,
  .smp 1083,
  .smp 1084,
  .smp 1085,
  .smp 1086,
  .smp 1087,
  .opn,
  .rd 125400 16,
  .rd 125416 16,
  .rd 125432 16,
  .rd 125448 16,
  .rd 125464 8,
  .smp 1088,
  .smp 1089,
  .rd 125472 16,
  .rd 125488 16,
  .rd 125504 16,
  .rd 125520 16,
  .rd 125536 8,
  .smp 1090,
  .smp 1091,
  .rd 125544 16,
  .rd 125560 16,
  .rd 125576 16,
  .rd 125592 16,
  .rd 125608 8,
  .smp 1092,
  .smp 1093,
  .rd 125616 16,
  .rd 125632 16,
  .rd 125648 16,
  .rd 125664 16,
  .rd 125680 8,
  .smp 1094,
  .smp 1095,
  .rd 125688 16,
  .rd 125704 16,
  .rd 125720 16,
  .rd 125736 16,
  .rd 125752 8,
  .smp 1096,
  .smp 1097,
  .rd 125760 16,
  .rd 125776 16,
  .rd 125792 16,
  .rd 125808 16,
  .rd 125824 16,
  .rd 125840 16,
  .rd 125856 16,
  .rd 125872 16,
  .rd 125888 16,
  .rd 125904 16,
  .rd 125920 16,
  .rd 125936 16,
  .rd 125952 16,
  .rd 125968 16,
  .rd 125984 16,
  .rd 126000 16,
  .rd 126016 16,
  .rd 126032 16,
  .rd 126048 16,
  .rd 126064 16,
  .rd 126080 16,
  .rd 126096 16,
  .rd 126112 16,
  .rd 126128 16,
  .rd 126144 16,
  .rd 126160 16,
  .rd 126176 16,
  .rd 126192 16,
  .rd 126208 16,
  .rd 126224 16,
  .rd 126240 16,
  .rd 126256 16,
  .rd 126272 16,
  .rd 126288 16,
  .rd 126304 16,
  .rd 126320 16,
  .rd 126336 16,
  .rd 126352 16,
  .rd 126368 16,
  .rd 126384 16,
  .rd 126400 16,
  .rd 126416 16,
  .rd 126432 16,
  .rd 126448 16,
  .rd 126464 16,
  .rd 126480 16,
  .rd 126496 16,
  .rd 126512 16,
  .rd 126528 16,
  .rd 126544 16,
  .rd 126560 16,
  .rd 126576 16,
  .rd 126592 16,
  .rd 126608 16,
  .rd 126624 16,
  .rd 126640 16,
  .rd 126656 16,
  .rd 126672 16,
  .rd 126688 16,
  .rd 126704 16,
  .rd 126720 16,
  .rd 126736 16,
  .rd 126752 16,
  .rd 126768 16,
  .rd 126784 16,
  .rd 126800 16,
  .rd 126816 16,
  .rd 126832 16,
  .rd 126848 16,
  .rd 126864 16,
  .rd 126880 16,
  .rd 126896 16,
  .rd 126912 16,
  .rd 126928 16,
  .rd 126944 16,
  .rd 126960 16,
  .rd 126976 16,
  .rd 126992 16,
  .rd 127008 16,
  .rd 127024 16,
  .rd 127040 16,
  .rd 127056 16,
  .rd 127072 16,
  .rd 127088 16,
  .rd 127104 16,
  .rd 127120 16,
  .rd 127136 16,
  .rd 127152 16,
  .rd 127168 16,
  .rd 127184 16,
  .rd 127200 16,
  .rd 127216 16,
  .rd 127232 16,
  .rd 127248 16,
  .rd 127264 16,
  .rd 127280 16,
  .rd 127296 16,
  .rd 127312 16,
  .rd 127328 16,
  .rd 127344 16,
  .rd 127360 16,
  .rd 127376 16,
  .rd 127392 16,
  .rd 127408 16,
  .rd 127424 16,
  .rd 127440 16,
  .rd 127456 16,
  .rd 127472 16,
  .rd 127488 16,
  .rd 127504 16,
  .rd 127520 16,
  .rd 127536 16,
  .rd 127552 16,
  .rd 127568 16,
  .rd 127584 16,
  .rd 127600 16,
  .rd 127616 16,
  .rd 127632 16,
  .rd 127648 16,
  .rd 127664 16,
  .rd 127680 16,
  .rd 127696 16,
  .rd 127712 16,
  .rd 127728 16,
  .rd 127744 16,
  .rd 127760 16,
  .rd 127776 16,
  .rd 127792 16,
  .rd 127808 16,
  .rd 127824 16,
  .rd 127840 16,
  .rd 127856 16,
  .rd 127872 16,
  .rd 127888 16,
  .rd 127904 16,
  .rd 127920 16,
  .rd 127936 16,
  .rd 127952 16,
  .rd 127968 16,
  .rd 127984 16,
  .rd 128000 16,
  .rd 128016 16,
  .rd 128032 16,
  .rd 128048 16,
  .rd 128064 16,
  .rd 128080 16,
  .rd 128096 16,
  .rd 128112 16,
  .rd 128128 16,
  .rd 128144 16,
  .rd 128160 16,
  .rd 128176 16,
  .rd 128192 16,
  .rd 128208 16,
  .rd 128224 16,
  .rd 128240 16,
  .rd 128256 16,
  .rd 128272 16,
  .rd 128288 16,
  .rd 128304 16,
  .rd 128320 16,
  .rd 128336 16,
  .rd 128352 16,
  .rd 128368 16,
  .rd 128384 16,
  .rd 128400 16,
  .rd 128416 16,
  .rd 128432 16,
  .rd 128448 16,
  .rd 128464 16,
  .rd 128480 16,
  .rd 128496 16,
  .rd 128512 16,
  .rd 128528 16,
  .rd 128544 16,
  .rd 128560 16,
  .rd 128576 16,
  .rd 128592 16,
  .rd 128608 16,
  .rd 128624 16,
  .rd 128640 16,
  .rd 128656 16,
  .rd 128672 16,
  .rd 128688 16,
  .rd 128704 16,
  .rd 128720 16,
  .rd 128736 16,
  .rd 128752 16,
  .rd 128768 16,
  .rd 128784 16,
  .rd 128800 16,
  .rd 128816 16,
  .rd 128832 16,
  .rd 128848 16,
  .rd 128864 16,
  .rd 128880 16,
  .rd 128896 16,
  .rd 128912 16,
  .rd 128928 16,
  .rd 128944 16,
  .rd 128960 16,
  .rd 128976 16,
  .rd 128992 16,
  .rd 129008 16,
  .rd 129024 16,
  .rd 129040 16,
  .rd 129056 16,
  .rd 129072 16,
  .rd 129088 16,
  .rd 129104 16,
  .rd 129120 16,
  .rd 129136 16,
  .rd 129152 16,
  .rd 129168 16,
  .rd 129184 16,
  .rd 129200 16,
  .rd 129216 16,
  .rd 129232 16,
  .rd 129248 16,
  .rd 129264 16,
  .rd 129280 16,
  .rd 129296 16,
  .rd 129312 16,
  .rd 129328 16,
  .rd 129344 16,
  .rd 129360 16,
  .rd 129376 16,
  .rd 129392 16,
  .rd 129408 16,
  .rd 129424 16,
  .rd 129440 16,
  .rd 129456 16,
  .rd 129472 16,
  .rd 129488 16,
  .rd 129504 16,
  .rd 129520 16,
  .rd 129536 16,
  .rd 129552 16,
  .rd 129568 16,
  .rd 129584 16,
  .rd 129600 16,
  .rd 129616 16,
  .rd 129632 16,
  .rd 129648 16,
  .rd 129664 16,
  .rd 129680 16,
  .rd 129696 16,
  .rd 129712 16,
  .rd 129728 16,
  .rd 129744 16,
  .rd 129760 16,
  .rd 129776 16,
  .rd 129792 16,
  .rd 129808 16,
  .rd 129824 16,
  .rd 129840 16,
  .rd 129856 16,
  .rd 129872 16,
  .rd 129888 16,
  .rd 129904 16,
  .rd 129920 16,
  .smp 1098,
  .rd 129936 8,
  .smp 1099,
  .smp 1100,
  .smp 1101,
  .smp 1102,
  .opn,
  .rd 155736 16,
  .rd 155752 16,
  .rd 155768 8,
  .smp 1103,
  .rd 155776 16,
  .rd 155792 16,
  .rd 155808 8,
  .smp 1104,
  .rd 155816 16,
  .rd 155832 16,
  .rd 155848 8,
  .smp 1105,
  .rd 155856 16,
  .rd 155872 16,
  .rd 155888 8,
  .smp 1106,
  .rd 155896 16,
  .rd 155912 16,
  .rd 155928 8,
  .smp 1107,
  .rd 155936 16,
  .rd 155952 16,
  .rd 155968 8,
  .smp 1108,
  .rd 155976 16,
  .rd 155992 16,
  .rd 156008 8,
  .smp 1109,
  .rd 156016 16,
  .rd 156032 16,
  .rd 156048 8,
  .smp 1110
]

theorem fillSources_eq : srcsD.drop 4269 = fillSources := by
  unfold srcsD
  rw [opsOf_P17, sched6_P17_eq]
  decide +kernel

theorem reqs_ge : reqs.all (fun r => decide (4269 ≤ r.1)) = true := by decide +kernel

theorem fillTab_facts : fillTab.all (cpOK 33554432 67108864) = true ∧
    sortedLt (fillTab.map fun e ↦ e.2.2) = true ∧ reqs.all reqOK = true ∧ fillTab.length = 596 ∧
    0 < opsG.length ∧ opsG.length ≤ (opsOf P17.levs (sched6 P17)).length := by
  have ht : fillTab = reqs.flatMap (fun r => cpOf (fillSources.getD (r.1 - 4269) default) r.2) := by
    unfold fillTab
    rw [flatMap_getD_drop srcsD default 4269 cpOf reqs reqs_ge, fillSources_eq]
  have hr : reqs.all reqOK =
      reqs.all (fun r => srcOKAt pz6 (nCh6 P17) (fillSources.getD (r.1 - 4269) default)) := by
    change reqs.all (fun r => srcOKAt pz6 (nCh6 P17) (srcsD.getD r.1 default)) = _
    rw [all_getD_drop srcsD default 4269 (srcOKAt pz6 (nCh6 P17)) reqs reqs_ge, fillSources_eq]
  rw [ht, hr, nCh6_P17, opsOf_P17]
  decide +kernel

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
