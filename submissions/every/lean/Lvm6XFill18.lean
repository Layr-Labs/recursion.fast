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
  | 0 => tailOps 5 23 32 16 6 0
  | 1 => tailOps 4 23 64 12 4 1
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
        ([.smp] ++ ((.rd :: List.replicate 3 .smp) ++ ([.opn 2] ++ sumOps 8))))))))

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
  .opn,
  .rd 75240 16,
  .rd 75256 16,
  .rd 75272 16,
  .rd 75288 16,
  .rd 75304 8,
  .smp 1054,
  .smp 1055,
  .rd 75312 16,
  .rd 75328 16,
  .rd 75344 16,
  .rd 75360 16,
  .rd 75376 8,
  .smp 1056,
  .smp 1057,
  .rd 75384 16,
  .rd 75400 16,
  .rd 75416 16,
  .rd 75432 16,
  .rd 75448 8,
  .smp 1058,
  .smp 1059,
  .rd 75456 16,
  .rd 75472 16,
  .rd 75488 16,
  .rd 75504 16,
  .rd 75520 8,
  .smp 1060,
  .smp 1061,
  .rd 75528 16,
  .rd 75544 16,
  .rd 75560 16,
  .rd 75576 16,
  .smp 1062,
  .cap,
  .smp 1063,
  .rd 75656 8,
  .smp 1064,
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
  .rd 75664 16,
  .rd 75680 8,
  .smp 1077,
  .smp 1078,
  .smp 1079,
  .smp 1080,
  .smp 1081,
  .smp 1082,
  .opn,
  .rd 96808 16,
  .rd 96824 16,
  .rd 96840 16,
  .rd 96856 16,
  .rd 96872 8,
  .smp 1083,
  .smp 1084,
  .rd 96880 16,
  .rd 96896 16,
  .rd 96912 16,
  .rd 96928 16,
  .rd 96944 8,
  .smp 1085,
  .smp 1086,
  .rd 96952 16,
  .rd 96968 16,
  .rd 96984 16,
  .rd 97000 16,
  .rd 97016 8,
  .smp 1087,
  .smp 1088,
  .rd 97024 16,
  .rd 97040 16,
  .rd 97056 16,
  .rd 97072 16,
  .rd 97088 8,
  .smp 1089,
  .smp 1090,
  .rd 97096 16,
  .rd 97112 16,
  .rd 97128 16,
  .rd 97144 16,
  .rd 97160 8,
  .smp 1091,
  .smp 1092,
  .rd 97168 16,
  .rd 97184 16,
  .rd 97200 16,
  .rd 97216 16,
  .rd 97232 16,
  .rd 97248 16,
  .rd 97264 16,
  .rd 97280 16,
  .rd 97296 16,
  .rd 97312 16,
  .rd 97328 16,
  .rd 97344 16,
  .rd 97360 16,
  .rd 97376 16,
  .rd 97392 16,
  .rd 97408 16,
  .rd 97424 16,
  .rd 97440 16,
  .rd 97456 16,
  .rd 97472 16,
  .rd 97488 16,
  .rd 97504 16,
  .rd 97520 16,
  .rd 97536 16,
  .rd 97552 16,
  .rd 97568 16,
  .rd 97584 16,
  .rd 97600 16,
  .rd 97616 16,
  .rd 97632 16,
  .rd 97648 16,
  .rd 97664 16,
  .rd 97680 16,
  .rd 97696 16,
  .rd 97712 16,
  .rd 97728 16,
  .rd 97744 16,
  .rd 97760 16,
  .rd 97776 16,
  .rd 97792 16,
  .rd 97808 16,
  .rd 97824 16,
  .rd 97840 16,
  .rd 97856 16,
  .rd 97872 16,
  .rd 97888 16,
  .rd 97904 16,
  .rd 97920 16,
  .rd 97936 16,
  .rd 97952 16,
  .rd 97968 16,
  .rd 97984 16,
  .rd 98000 16,
  .rd 98016 16,
  .rd 98032 16,
  .rd 98048 16,
  .rd 98064 16,
  .rd 98080 16,
  .rd 98096 16,
  .rd 98112 16,
  .rd 98128 16,
  .rd 98144 16,
  .rd 98160 16,
  .rd 98176 16,
  .rd 98192 16,
  .rd 98208 16,
  .rd 98224 16,
  .rd 98240 16,
  .rd 98256 16,
  .rd 98272 16,
  .rd 98288 16,
  .rd 98304 16,
  .rd 98320 16,
  .rd 98336 16,
  .rd 98352 16,
  .rd 98368 16,
  .rd 98384 16,
  .rd 98400 16,
  .rd 98416 16,
  .rd 98432 16,
  .rd 98448 16,
  .rd 98464 16,
  .rd 98480 16,
  .rd 98496 16,
  .rd 98512 16,
  .rd 98528 16,
  .rd 98544 16,
  .rd 98560 16,
  .rd 98576 16,
  .rd 98592 16,
  .rd 98608 16,
  .rd 98624 16,
  .rd 98640 16,
  .rd 98656 16,
  .rd 98672 16,
  .rd 98688 16,
  .rd 98704 16,
  .rd 98720 16,
  .rd 98736 16,
  .rd 98752 16,
  .rd 98768 16,
  .rd 98784 16,
  .rd 98800 16,
  .rd 98816 16,
  .rd 98832 16,
  .rd 98848 16,
  .rd 98864 16,
  .rd 98880 16,
  .rd 98896 16,
  .rd 98912 16,
  .rd 98928 16,
  .rd 98944 16,
  .rd 98960 16,
  .rd 98976 16,
  .rd 98992 16,
  .rd 99008 16,
  .rd 99024 16,
  .rd 99040 16,
  .rd 99056 16,
  .rd 99072 16,
  .rd 99088 16,
  .rd 99104 16,
  .rd 99120 16,
  .rd 99136 16,
  .rd 99152 16,
  .rd 99168 16,
  .rd 99184 16,
  .rd 99200 16,
  .rd 99216 16,
  .rd 99232 16,
  .rd 99248 16,
  .rd 99264 16,
  .rd 99280 16,
  .rd 99296 16,
  .rd 99312 16,
  .rd 99328 16,
  .rd 99344 16,
  .rd 99360 16,
  .rd 99376 16,
  .rd 99392 16,
  .rd 99408 16,
  .rd 99424 16,
  .rd 99440 16,
  .rd 99456 16,
  .rd 99472 16,
  .rd 99488 16,
  .rd 99504 16,
  .rd 99520 16,
  .rd 99536 16,
  .rd 99552 16,
  .rd 99568 16,
  .rd 99584 16,
  .rd 99600 16,
  .rd 99616 16,
  .rd 99632 16,
  .rd 99648 16,
  .rd 99664 16,
  .rd 99680 16,
  .rd 99696 16,
  .rd 99712 16,
  .rd 99728 16,
  .rd 99744 16,
  .rd 99760 16,
  .rd 99776 16,
  .rd 99792 16,
  .rd 99808 16,
  .rd 99824 16,
  .rd 99840 16,
  .rd 99856 16,
  .rd 99872 16,
  .rd 99888 16,
  .rd 99904 16,
  .rd 99920 16,
  .rd 99936 16,
  .rd 99952 16,
  .rd 99968 16,
  .rd 99984 16,
  .rd 100000 16,
  .rd 100016 16,
  .rd 100032 16,
  .rd 100048 16,
  .rd 100064 16,
  .rd 100080 16,
  .rd 100096 16,
  .rd 100112 16,
  .rd 100128 16,
  .rd 100144 16,
  .rd 100160 16,
  .rd 100176 16,
  .rd 100192 16,
  .rd 100208 16,
  .rd 100224 16,
  .rd 100240 16,
  .rd 100256 16,
  .rd 100272 16,
  .rd 100288 16,
  .rd 100304 16,
  .rd 100320 16,
  .rd 100336 16,
  .rd 100352 16,
  .rd 100368 16,
  .rd 100384 16,
  .rd 100400 16,
  .rd 100416 16,
  .rd 100432 16,
  .rd 100448 16,
  .rd 100464 16,
  .rd 100480 16,
  .rd 100496 16,
  .rd 100512 16,
  .rd 100528 16,
  .rd 100544 16,
  .rd 100560 16,
  .rd 100576 16,
  .rd 100592 16,
  .rd 100608 16,
  .rd 100624 16,
  .rd 100640 16,
  .rd 100656 16,
  .rd 100672 16,
  .rd 100688 16,
  .rd 100704 16,
  .rd 100720 16,
  .rd 100736 16,
  .rd 100752 16,
  .rd 100768 16,
  .rd 100784 16,
  .rd 100800 16,
  .rd 100816 16,
  .rd 100832 16,
  .rd 100848 16,
  .rd 100864 16,
  .rd 100880 16,
  .rd 100896 16,
  .rd 100912 16,
  .rd 100928 16,
  .rd 100944 16,
  .rd 100960 16,
  .rd 100976 16,
  .rd 100992 16,
  .rd 101008 16,
  .rd 101024 16,
  .rd 101040 16,
  .rd 101056 16,
  .rd 101072 16,
  .rd 101088 16,
  .rd 101104 16,
  .rd 101120 16,
  .rd 101136 16,
  .rd 101152 16,
  .rd 101168 16,
  .rd 101184 16,
  .rd 101200 16,
  .rd 101216 16,
  .rd 101232 16,
  .rd 101248 16,
  .rd 101264 16,
  .rd 101280 16,
  .rd 101296 16,
  .rd 101312 16,
  .rd 101328 16,
  .smp 1093,
  .rd 101344 8,
  .smp 1094,
  .smp 1095,
  .smp 1096,
  .opn,
  .rd 119592 16,
  .rd 119608 16,
  .rd 119624 8,
  .smp 1097,
  .rd 119632 16,
  .rd 119648 16,
  .rd 119664 8,
  .smp 1098,
  .rd 119672 16,
  .rd 119688 16,
  .rd 119704 8,
  .smp 1099,
  .rd 119712 16,
  .rd 119728 16,
  .rd 119744 8,
  .smp 1100,
  .rd 119752 16,
  .rd 119768 16,
  .rd 119784 8,
  .smp 1101,
  .rd 119792 16,
  .rd 119808 16,
  .rd 119824 8,
  .smp 1102,
  .rd 119832 16,
  .rd 119848 16,
  .rd 119864 8,
  .smp 1103,
  .rd 119872 16,
  .rd 119888 16,
  .rd 119904 8,
  .smp 1104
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
