import Lvm6XFillG
import Lvm6XLv18
import Lvm6XFront6

set_option autoImplicit false

namespace Lvm6.X

open RecursionFast Lvm Lvm.X Lvm6.Whir

def FDep : FrontA := ⟨fun i k ↦ 33554432 + 32 * i + 4 * k, fun i ↦ 33554688 + 16 * i, 33554944⟩

/-! ## The fill block -/

/-- **The tails at `P17` (`7-11-15`)**: `(nh, ht, wd, ko, kq, i)` per level. -/
def tails17 : ℕ → List Op
  | 0 => tailOps 5 21 32 16 8 0
  | 1 => tailOps 4 20 64 12 4 1
  | _ => []

/-- **The opening's operations of a four-level ladder**. -/
def openOpsOf4 (rnd : ℕ → ℕ) (tails : ℕ → List Op) (nFin kqF nSum : ℕ) : List Op :=
  (List.replicate (rnd 0) roundOps).flatten ++ (tails 0 ++
  ((List.replicate (rnd 1) roundOps).flatten ++ (tails 1 ++
  ((List.replicate (rnd 2) roundOps).flatten ++ (tails 2 ++
  ((List.replicate (rnd 3) roundOps).flatten ++ (List.replicate nFin .rd ++
    ((.rd :: List.replicate (kqF + 1) .smp) ++ ([.opn 3] ++ sumOps nSum)))))))))

/-- **The opening's operations at `P17`** (final polynomial 261 scalars, 3 position draws, 8 tail rounds). -/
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
  .rd 45440 16, .rd 45456 16, .rd 45472 16, .rd 45488 16, .rd 45504 8, .smp 1017, .smp 1018, 
  .rd 45512 16, .rd 45528 16, .rd 45544 16, .rd 45560 16, .rd 45576 8, .smp 1019, .smp 1020, 
  .rd 45584 16, .rd 45600 16, .rd 45616 16, .rd 45632 16, .rd 45648 8, .smp 1021, .smp 1022, 
  .rd 45656 16, .rd 45672 16, .rd 45688 16, .rd 45704 16, .rd 45720 8, .smp 1023, .smp 1024, 
  .rd 45728 16, .rd 45744 16, .rd 45760 16, .rd 45776 16, .rd 45792 8, .smp 1025, .smp 1026, 
  .rd 45800 16, .rd 45816 16, .rd 45832 16, .rd 45848 16, .rd 45864 16, .smp 1027, .cap, 
  .smp 1028, .rd 45944 8, .smp 1029, .smp 1030, .smp 1031, .smp 1032, .smp 1033, .smp 1034, 
  .smp 1035, .smp 1036, .smp 1037, .smp 1038, .smp 1039, .smp 1040, .smp 1041, .smp 1042, 
  .smp 1043, .smp 1044, .smp 1045, .rd 45952 16, .rd 45968 8, .smp 1046, .smp 1047, .smp 1048, 
  .smp 1049, .smp 1050, .smp 1051, .smp 1052, .smp 1053, .smp 1054, .smp 1055, .opn, 
  .rd 85576 16, .rd 85592 16, .rd 85608 16, .rd 85624 16, .rd 85640 8, .smp 1056, .smp 1057, 
  .rd 85648 16, .rd 85664 16, .rd 85680 16, .rd 85696 16, .rd 85712 8, .smp 1058, .smp 1059, 
  .rd 85720 16, .rd 85736 16, .rd 85752 16, .rd 85768 16, .rd 85784 8, .smp 1060, .smp 1061, 
  .rd 85792 16, .rd 85808 16, .rd 85824 16, .rd 85840 16, .rd 85856 8, .smp 1062, .smp 1063, 
  .rd 85864 16, .rd 85880 16, .rd 85896 16, .rd 85912 16, .smp 1064, .cap, .smp 1065, 
  .rd 85992 8, .smp 1066, .smp 1067, .smp 1068, .smp 1069, .smp 1070, .smp 1071, .smp 1072, 
  .smp 1073, .smp 1074, .smp 1075, .smp 1076, .smp 1077, .smp 1078, .rd 86000 16, .rd 86016 8, 
  .smp 1079, .smp 1080, .smp 1081, .smp 1082, .smp 1083, .smp 1084, .opn, .rd 111112 16, 
  .rd 111128 16, .rd 111144 16, .rd 111160 16, .rd 111176 8, .smp 1085, .smp 1086, .rd 111184 16, 
  .rd 111200 16, .rd 111216 16, .rd 111232 16, .rd 111248 8, .smp 1087, .smp 1088, .rd 111256 16, 
  .rd 111272 16, .rd 111288 16, .rd 111304 16, .rd 111320 8, .smp 1089, .smp 1090, .rd 111328 16, 
  .rd 111344 16, .rd 111360 16, .rd 111376 16, .rd 111392 8, .smp 1091, .smp 1092, .rd 111400 16, 
  .rd 111416 16, .rd 111432 16, .rd 111448 16, .rd 111464 8, .smp 1093, .smp 1094, .rd 111472 16, 
  .rd 111488 16, .rd 111504 16, .rd 111520 16, .rd 111536 16, .rd 111552 16, .rd 111568 16, 
  .rd 111584 16, .rd 111600 16, .rd 111616 16, .rd 111632 16, .rd 111648 16, .rd 111664 16, 
  .rd 111680 16, .rd 111696 16, .rd 111712 16, .rd 111728 16, .rd 111744 16, .rd 111760 16, 
  .rd 111776 16, .rd 111792 16, .rd 111808 16, .rd 111824 16, .rd 111840 16, .rd 111856 16, 
  .rd 111872 16, .rd 111888 16, .rd 111904 16, .rd 111920 16, .rd 111936 16, .rd 111952 16, 
  .rd 111968 16, .rd 111984 16, .rd 112000 16, .rd 112016 16, .rd 112032 16, .rd 112048 16, 
  .rd 112064 16, .rd 112080 16, .rd 112096 16, .rd 112112 16, .rd 112128 16, .rd 112144 16, 
  .rd 112160 16, .rd 112176 16, .rd 112192 16, .rd 112208 16, .rd 112224 16, .rd 112240 16, 
  .rd 112256 16, .rd 112272 16, .rd 112288 16, .rd 112304 16, .rd 112320 16, .rd 112336 16, 
  .rd 112352 16, .rd 112368 16, .rd 112384 16, .rd 112400 16, .rd 112416 16, .rd 112432 16, 
  .rd 112448 16, .rd 112464 16, .rd 112480 16, .rd 112496 16, .rd 112512 16, .rd 112528 16, 
  .rd 112544 16, .rd 112560 16, .rd 112576 16, .rd 112592 16, .rd 112608 16, .rd 112624 16, 
  .rd 112640 16, .rd 112656 16, .rd 112672 16, .rd 112688 16, .rd 112704 16, .rd 112720 16, 
  .rd 112736 16, .rd 112752 16, .rd 112768 16, .rd 112784 16, .rd 112800 16, .rd 112816 16, 
  .rd 112832 16, .rd 112848 16, .rd 112864 16, .rd 112880 16, .rd 112896 16, .rd 112912 16, 
  .rd 112928 16, .rd 112944 16, .rd 112960 16, .rd 112976 16, .rd 112992 16, .rd 113008 16, 
  .rd 113024 16, .rd 113040 16, .rd 113056 16, .rd 113072 16, .rd 113088 16, .rd 113104 16, 
  .rd 113120 16, .rd 113136 16, .rd 113152 16, .rd 113168 16, .rd 113184 16, .rd 113200 16, 
  .rd 113216 16, .rd 113232 16, .rd 113248 16, .rd 113264 16, .rd 113280 16, .rd 113296 16, 
  .rd 113312 16, .rd 113328 16, .rd 113344 16, .rd 113360 16, .rd 113376 16, .rd 113392 16, 
  .rd 113408 16, .rd 113424 16, .rd 113440 16, .rd 113456 16, .rd 113472 16, .rd 113488 16, 
  .rd 113504 16, .rd 113520 16, .rd 113536 16, .rd 113552 16, .rd 113568 16, .rd 113584 16, 
  .rd 113600 16, .rd 113616 16, .rd 113632 16, .rd 113648 16, .rd 113664 16, .rd 113680 16, 
  .rd 113696 16, .rd 113712 16, .rd 113728 16, .rd 113744 16, .rd 113760 16, .rd 113776 16, 
  .rd 113792 16, .rd 113808 16, .rd 113824 16, .rd 113840 16, .rd 113856 16, .rd 113872 16, 
  .rd 113888 16, .rd 113904 16, .rd 113920 16, .rd 113936 16, .rd 113952 16, .rd 113968 16, 
  .rd 113984 16, .rd 114000 16, .rd 114016 16, .rd 114032 16, .rd 114048 16, .rd 114064 16, 
  .rd 114080 16, .rd 114096 16, .rd 114112 16, .rd 114128 16, .rd 114144 16, .rd 114160 16, 
  .rd 114176 16, .rd 114192 16, .rd 114208 16, .rd 114224 16, .rd 114240 16, .rd 114256 16, 
  .rd 114272 16, .rd 114288 16, .rd 114304 16, .rd 114320 16, .rd 114336 16, .rd 114352 16, 
  .rd 114368 16, .rd 114384 16, .rd 114400 16, .rd 114416 16, .rd 114432 16, .rd 114448 16, 
  .rd 114464 16, .rd 114480 16, .rd 114496 16, .rd 114512 16, .rd 114528 16, .rd 114544 16, 
  .rd 114560 16, .rd 114576 16, .rd 114592 16, .rd 114608 16, .rd 114624 16, .rd 114640 16, 
  .rd 114656 16, .rd 114672 16, .rd 114688 16, .rd 114704 16, .rd 114720 16, .rd 114736 16, 
  .rd 114752 16, .rd 114768 16, .rd 114784 16, .rd 114800 16, .rd 114816 16, .rd 114832 16, 
  .rd 114848 16, .rd 114864 16, .rd 114880 16, .rd 114896 16, .rd 114912 16, .rd 114928 16, 
  .rd 114944 16, .rd 114960 16, .rd 114976 16, .rd 114992 16, .rd 115008 16, .rd 115024 16, 
  .rd 115040 16, .rd 115056 16, .rd 115072 16, .rd 115088 16, .rd 115104 16, .rd 115120 16, 
  .rd 115136 16, .rd 115152 16, .rd 115168 16, .rd 115184 16, .rd 115200 16, .rd 115216 16, 
  .rd 115232 16, .rd 115248 16, .rd 115264 16, .rd 115280 16, .rd 115296 16, .rd 115312 16, 
  .rd 115328 16, .rd 115344 16, .rd 115360 16, .rd 115376 16, .rd 115392 16, .rd 115408 16, 
  .rd 115424 16, .rd 115440 16, .rd 115456 16, .rd 115472 16, .rd 115488 16, .rd 115504 16, 
  .rd 115520 16, .rd 115536 16, .rd 115552 16, .rd 115568 16, .rd 115584 16, .rd 115600 16, 
  .rd 115616 16, .rd 115632 16, .smp 1095, .rd 115648 8, .smp 1096, .smp 1097, .smp 1098, 
  .smp 1099, .opn, .rd 136936 16, .rd 136952 16, .rd 136968 8, .smp 1100, .rd 136976 16, 
  .rd 136992 16, .rd 137008 8, .smp 1101, .rd 137016 16, .rd 137032 16, .rd 137048 8, .smp 1102, 
  .rd 137056 16, .rd 137072 16, .rd 137088 8, .smp 1103, .rd 137096 16, .rd 137112 16, 
  .rd 137128 8, .smp 1104, .rd 137136 16, .rd 137152 16, .rd 137168 8, .smp 1105, .rd 137176 16, 
  .rd 137192 16, .rd 137208 8, .smp 1106, .rd 137216 16, .rd 137232 16, .rd 137248 8, .smp 1107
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
