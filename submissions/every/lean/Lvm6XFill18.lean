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
  | 0 => tailOps 5 21 32 16 7 0
  | 1 => tailOps 4 19 64 12 4 1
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
  .rd 45440 16,
  .rd 45456 16,
  .rd 45472 16,
  .rd 45488 16,
  .rd 45504 8,
  .smp 1017,
  .smp 1018,
  .rd 45512 16,
  .rd 45528 16,
  .rd 45544 16,
  .rd 45560 16,
  .rd 45576 8,
  .smp 1019,
  .smp 1020,
  .rd 45584 16,
  .rd 45600 16,
  .rd 45616 16,
  .rd 45632 16,
  .rd 45648 8,
  .smp 1021,
  .smp 1022,
  .rd 45656 16,
  .rd 45672 16,
  .rd 45688 16,
  .rd 45704 16,
  .rd 45720 8,
  .smp 1023,
  .smp 1024,
  .rd 45728 16,
  .rd 45744 16,
  .rd 45760 16,
  .rd 45776 16,
  .rd 45792 8,
  .smp 1025,
  .smp 1026,
  .rd 45800 16,
  .rd 45816 16,
  .rd 45832 16,
  .rd 45848 16,
  .rd 45864 16,
  .smp 1027,
  .cap,
  .smp 1028,
  .rd 45944 8,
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
  .rd 45952 16,
  .rd 45968 8,
  .smp 1046,
  .smp 1047,
  .smp 1048,
  .smp 1049,
  .smp 1050,
  .smp 1051,
  .smp 1052,
  .smp 1053,
  .smp 1054,
  .opn,
  .rd 81496 16,
  .rd 81512 16,
  .rd 81528 16,
  .rd 81544 16,
  .rd 81560 8,
  .smp 1055,
  .smp 1056,
  .rd 81568 16,
  .rd 81584 16,
  .rd 81600 16,
  .rd 81616 16,
  .rd 81632 8,
  .smp 1057,
  .smp 1058,
  .rd 81640 16,
  .rd 81656 16,
  .rd 81672 16,
  .rd 81688 16,
  .rd 81704 8,
  .smp 1059,
  .smp 1060,
  .rd 81712 16,
  .rd 81728 16,
  .rd 81744 16,
  .rd 81760 16,
  .rd 81776 8,
  .smp 1061,
  .smp 1062,
  .rd 81784 16,
  .rd 81800 16,
  .rd 81816 16,
  .rd 81832 16,
  .smp 1063,
  .cap,
  .smp 1064,
  .rd 81912 8,
  .smp 1065,
  .smp 1066,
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
  .rd 81920 16,
  .rd 81936 8,
  .smp 1078,
  .smp 1079,
  .smp 1080,
  .smp 1081,
  .smp 1082,
  .smp 1083,
  .opn,
  .rd 107928 16,
  .rd 107944 16,
  .rd 107960 16,
  .rd 107976 16,
  .rd 107992 8,
  .smp 1084,
  .smp 1085,
  .rd 108000 16,
  .rd 108016 16,
  .rd 108032 16,
  .rd 108048 16,
  .rd 108064 8,
  .smp 1086,
  .smp 1087,
  .rd 108072 16,
  .rd 108088 16,
  .rd 108104 16,
  .rd 108120 16,
  .rd 108136 8,
  .smp 1088,
  .smp 1089,
  .rd 108144 16,
  .rd 108160 16,
  .rd 108176 16,
  .rd 108192 16,
  .rd 108208 8,
  .smp 1090,
  .smp 1091,
  .rd 108216 16,
  .rd 108232 16,
  .rd 108248 16,
  .rd 108264 16,
  .rd 108280 8,
  .smp 1092,
  .smp 1093,
  .rd 108288 16,
  .rd 108304 16,
  .rd 108320 16,
  .rd 108336 16,
  .rd 108352 16,
  .rd 108368 16,
  .rd 108384 16,
  .rd 108400 16,
  .rd 108416 16,
  .rd 108432 16,
  .rd 108448 16,
  .rd 108464 16,
  .rd 108480 16,
  .rd 108496 16,
  .rd 108512 16,
  .rd 108528 16,
  .rd 108544 16,
  .rd 108560 16,
  .rd 108576 16,
  .rd 108592 16,
  .rd 108608 16,
  .rd 108624 16,
  .rd 108640 16,
  .rd 108656 16,
  .rd 108672 16,
  .rd 108688 16,
  .rd 108704 16,
  .rd 108720 16,
  .rd 108736 16,
  .rd 108752 16,
  .rd 108768 16,
  .rd 108784 16,
  .rd 108800 16,
  .rd 108816 16,
  .rd 108832 16,
  .rd 108848 16,
  .rd 108864 16,
  .rd 108880 16,
  .rd 108896 16,
  .rd 108912 16,
  .rd 108928 16,
  .rd 108944 16,
  .rd 108960 16,
  .rd 108976 16,
  .rd 108992 16,
  .rd 109008 16,
  .rd 109024 16,
  .rd 109040 16,
  .rd 109056 16,
  .rd 109072 16,
  .rd 109088 16,
  .rd 109104 16,
  .rd 109120 16,
  .rd 109136 16,
  .rd 109152 16,
  .rd 109168 16,
  .rd 109184 16,
  .rd 109200 16,
  .rd 109216 16,
  .rd 109232 16,
  .rd 109248 16,
  .rd 109264 16,
  .rd 109280 16,
  .rd 109296 16,
  .rd 109312 16,
  .rd 109328 16,
  .rd 109344 16,
  .rd 109360 16,
  .rd 109376 16,
  .rd 109392 16,
  .rd 109408 16,
  .rd 109424 16,
  .rd 109440 16,
  .rd 109456 16,
  .rd 109472 16,
  .rd 109488 16,
  .rd 109504 16,
  .rd 109520 16,
  .rd 109536 16,
  .rd 109552 16,
  .rd 109568 16,
  .rd 109584 16,
  .rd 109600 16,
  .rd 109616 16,
  .rd 109632 16,
  .rd 109648 16,
  .rd 109664 16,
  .rd 109680 16,
  .rd 109696 16,
  .rd 109712 16,
  .rd 109728 16,
  .rd 109744 16,
  .rd 109760 16,
  .rd 109776 16,
  .rd 109792 16,
  .rd 109808 16,
  .rd 109824 16,
  .rd 109840 16,
  .rd 109856 16,
  .rd 109872 16,
  .rd 109888 16,
  .rd 109904 16,
  .rd 109920 16,
  .rd 109936 16,
  .rd 109952 16,
  .rd 109968 16,
  .rd 109984 16,
  .rd 110000 16,
  .rd 110016 16,
  .rd 110032 16,
  .rd 110048 16,
  .rd 110064 16,
  .rd 110080 16,
  .rd 110096 16,
  .rd 110112 16,
  .rd 110128 16,
  .rd 110144 16,
  .rd 110160 16,
  .rd 110176 16,
  .rd 110192 16,
  .rd 110208 16,
  .rd 110224 16,
  .rd 110240 16,
  .rd 110256 16,
  .rd 110272 16,
  .rd 110288 16,
  .rd 110304 16,
  .rd 110320 16,
  .rd 110336 16,
  .rd 110352 16,
  .rd 110368 16,
  .rd 110384 16,
  .rd 110400 16,
  .rd 110416 16,
  .rd 110432 16,
  .rd 110448 16,
  .rd 110464 16,
  .rd 110480 16,
  .rd 110496 16,
  .rd 110512 16,
  .rd 110528 16,
  .rd 110544 16,
  .rd 110560 16,
  .rd 110576 16,
  .rd 110592 16,
  .rd 110608 16,
  .rd 110624 16,
  .rd 110640 16,
  .rd 110656 16,
  .rd 110672 16,
  .rd 110688 16,
  .rd 110704 16,
  .rd 110720 16,
  .rd 110736 16,
  .rd 110752 16,
  .rd 110768 16,
  .rd 110784 16,
  .rd 110800 16,
  .rd 110816 16,
  .rd 110832 16,
  .rd 110848 16,
  .rd 110864 16,
  .rd 110880 16,
  .rd 110896 16,
  .rd 110912 16,
  .rd 110928 16,
  .rd 110944 16,
  .rd 110960 16,
  .rd 110976 16,
  .rd 110992 16,
  .rd 111008 16,
  .rd 111024 16,
  .rd 111040 16,
  .rd 111056 16,
  .rd 111072 16,
  .rd 111088 16,
  .rd 111104 16,
  .rd 111120 16,
  .rd 111136 16,
  .rd 111152 16,
  .rd 111168 16,
  .rd 111184 16,
  .rd 111200 16,
  .rd 111216 16,
  .rd 111232 16,
  .rd 111248 16,
  .rd 111264 16,
  .rd 111280 16,
  .rd 111296 16,
  .rd 111312 16,
  .rd 111328 16,
  .rd 111344 16,
  .rd 111360 16,
  .rd 111376 16,
  .rd 111392 16,
  .rd 111408 16,
  .rd 111424 16,
  .rd 111440 16,
  .rd 111456 16,
  .rd 111472 16,
  .rd 111488 16,
  .rd 111504 16,
  .rd 111520 16,
  .rd 111536 16,
  .rd 111552 16,
  .rd 111568 16,
  .rd 111584 16,
  .rd 111600 16,
  .rd 111616 16,
  .rd 111632 16,
  .rd 111648 16,
  .rd 111664 16,
  .rd 111680 16,
  .rd 111696 16,
  .rd 111712 16,
  .rd 111728 16,
  .rd 111744 16,
  .rd 111760 16,
  .rd 111776 16,
  .rd 111792 16,
  .rd 111808 16,
  .rd 111824 16,
  .rd 111840 16,
  .rd 111856 16,
  .rd 111872 16,
  .rd 111888 16,
  .rd 111904 16,
  .rd 111920 16,
  .rd 111936 16,
  .rd 111952 16,
  .rd 111968 16,
  .rd 111984 16,
  .rd 112000 16,
  .rd 112016 16,
  .rd 112032 16,
  .rd 112048 16,
  .rd 112064 16,
  .rd 112080 16,
  .rd 112096 16,
  .rd 112112 16,
  .rd 112128 16,
  .rd 112144 16,
  .rd 112160 16,
  .rd 112176 16,
  .rd 112192 16,
  .rd 112208 16,
  .rd 112224 16,
  .rd 112240 16,
  .rd 112256 16,
  .rd 112272 16,
  .rd 112288 16,
  .rd 112304 16,
  .rd 112320 16,
  .rd 112336 16,
  .rd 112352 16,
  .rd 112368 16,
  .rd 112384 16,
  .rd 112400 16,
  .rd 112416 16,
  .rd 112432 16,
  .rd 112448 16,
  .smp 1094,
  .rd 112464 8,
  .smp 1095,
  .smp 1096,
  .smp 1097,
  .smp 1098,
  .opn,
  .rd 136408 16,
  .rd 136424 16,
  .rd 136440 8,
  .smp 1099,
  .rd 136448 16,
  .rd 136464 16,
  .rd 136480 8,
  .smp 1100,
  .rd 136488 16,
  .rd 136504 16,
  .rd 136520 8,
  .smp 1101,
  .rd 136528 16,
  .rd 136544 16,
  .rd 136560 8,
  .smp 1102,
  .rd 136568 16,
  .rd 136584 16,
  .rd 136600 8,
  .smp 1103,
  .rd 136608 16,
  .rd 136624 16,
  .rd 136640 8,
  .smp 1104,
  .rd 136648 16,
  .rd 136664 16,
  .rd 136680 8,
  .smp 1105,
  .rd 136688 16,
  .rd 136704 16,
  .rd 136720 8,
  .smp 1106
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
