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
  | 0 => tailOps 5 24 32 16 5 0
  | 1 => tailOps 4 23 64 12 3 1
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
  .rd 45440 16, .rd 45456 16, .rd 45472 16, .rd 45488 16, .rd 45504 8, .smp 1017, .smp 1018, .rd 45512 16,
  .rd 45528 16, .rd 45544 16, .rd 45560 16, .rd 45576 8, .smp 1019, .smp 1020, .rd 45584 16, .rd 45600 16,
  .rd 45616 16, .rd 45632 16, .rd 45648 8, .smp 1021, .smp 1022, .rd 45656 16, .rd 45672 16, .rd 45688 16,
  .rd 45704 16, .rd 45720 8, .smp 1023, .smp 1024, .rd 45728 16, .rd 45744 16, .rd 45760 16, .rd 45776 16,
  .rd 45792 8, .smp 1025, .smp 1026, .rd 45800 16, .rd 45816 16, .rd 45832 16, .rd 45848 16, .rd 45864 16,
  .smp 1027, .cap, .smp 1028, .rd 45944 8, .smp 1029, .smp 1030, .smp 1031, .smp 1032, .smp 1033,
  .smp 1034, .smp 1035, .smp 1036, .smp 1037, .smp 1038, .smp 1039, .smp 1040, .smp 1041, .smp 1042,
  .smp 1043, .smp 1044, .smp 1045, .rd 45952 16, .rd 45968 8, .smp 1046, .smp 1047, .smp 1048, .smp 1049,
  .smp 1050, .smp 1051, .smp 1052, .opn, .rd 72328 16, .rd 72344 16, .rd 72360 16, .rd 72376 16,
  .rd 72392 8, .smp 1053, .smp 1054, .rd 72400 16, .rd 72416 16, .rd 72432 16, .rd 72448 16, .rd 72464 8,
  .smp 1055, .smp 1056, .rd 72472 16, .rd 72488 16, .rd 72504 16, .rd 72520 16, .rd 72536 8, .smp 1057,
  .smp 1058, .rd 72544 16, .rd 72560 16, .rd 72576 16, .rd 72592 16, .rd 72608 8, .smp 1059, .smp 1060,
  .rd 72616 16, .rd 72632 16, .rd 72648 16, .rd 72664 16, .smp 1061, .cap, .smp 1062, .rd 72744 8,
  .smp 1063, .smp 1064, .smp 1065, .smp 1066, .smp 1067, .smp 1068, .smp 1069, .smp 1070, .smp 1071,
  .smp 1072, .smp 1073, .smp 1074, .smp 1075, .rd 72752 16, .rd 72768 8, .smp 1076, .smp 1077, .smp 1078,
  .smp 1079, .smp 1080, .opn, .rd 92616 16, .rd 92632 16, .rd 92648 16, .rd 92664 16, .rd 92680 8,
  .smp 1081, .smp 1082, .rd 92688 16, .rd 92704 16, .rd 92720 16, .rd 92736 16, .rd 92752 8, .smp 1083,
  .smp 1084, .rd 92760 16, .rd 92776 16, .rd 92792 16, .rd 92808 16, .rd 92824 8, .smp 1085, .smp 1086,
  .rd 92832 16, .rd 92848 16, .rd 92864 16, .rd 92880 16, .rd 92896 8, .smp 1087, .smp 1088, .rd 92904 16,
  .rd 92920 16, .rd 92936 16, .rd 92952 16, .rd 92968 8, .smp 1089, .smp 1090, .rd 92976 16, .rd 92992 16,
  .rd 93008 16, .rd 93024 16, .rd 93040 16, .rd 93056 16, .rd 93072 16, .rd 93088 16, .rd 93104 16,
  .rd 93120 16, .rd 93136 16, .rd 93152 16, .rd 93168 16, .rd 93184 16, .rd 93200 16, .rd 93216 16,
  .rd 93232 16, .rd 93248 16, .rd 93264 16, .rd 93280 16, .rd 93296 16, .rd 93312 16, .rd 93328 16,
  .rd 93344 16, .rd 93360 16, .rd 93376 16, .rd 93392 16, .rd 93408 16, .rd 93424 16, .rd 93440 16,
  .rd 93456 16, .rd 93472 16, .rd 93488 16, .rd 93504 16, .rd 93520 16, .rd 93536 16, .rd 93552 16,
  .rd 93568 16, .rd 93584 16, .rd 93600 16, .rd 93616 16, .rd 93632 16, .rd 93648 16, .rd 93664 16,
  .rd 93680 16, .rd 93696 16, .rd 93712 16, .rd 93728 16, .rd 93744 16, .rd 93760 16, .rd 93776 16,
  .rd 93792 16, .rd 93808 16, .rd 93824 16, .rd 93840 16, .rd 93856 16, .rd 93872 16, .rd 93888 16,
  .rd 93904 16, .rd 93920 16, .rd 93936 16, .rd 93952 16, .rd 93968 16, .rd 93984 16, .rd 94000 16,
  .rd 94016 16, .rd 94032 16, .rd 94048 16, .rd 94064 16, .rd 94080 16, .rd 94096 16, .rd 94112 16,
  .rd 94128 16, .rd 94144 16, .rd 94160 16, .rd 94176 16, .rd 94192 16, .rd 94208 16, .rd 94224 16,
  .rd 94240 16, .rd 94256 16, .rd 94272 16, .rd 94288 16, .rd 94304 16, .rd 94320 16, .rd 94336 16,
  .rd 94352 16, .rd 94368 16, .rd 94384 16, .rd 94400 16, .rd 94416 16, .rd 94432 16, .rd 94448 16,
  .rd 94464 16, .rd 94480 16, .rd 94496 16, .rd 94512 16, .rd 94528 16, .rd 94544 16, .rd 94560 16,
  .rd 94576 16, .rd 94592 16, .rd 94608 16, .rd 94624 16, .rd 94640 16, .rd 94656 16, .rd 94672 16,
  .rd 94688 16, .rd 94704 16, .rd 94720 16, .rd 94736 16, .rd 94752 16, .rd 94768 16, .rd 94784 16,
  .rd 94800 16, .rd 94816 16, .rd 94832 16, .rd 94848 16, .rd 94864 16, .rd 94880 16, .rd 94896 16,
  .rd 94912 16, .rd 94928 16, .rd 94944 16, .rd 94960 16, .rd 94976 16, .rd 94992 16, .rd 95008 16,
  .rd 95024 16, .rd 95040 16, .rd 95056 16, .rd 95072 16, .rd 95088 16, .rd 95104 16, .rd 95120 16,
  .rd 95136 16, .rd 95152 16, .rd 95168 16, .rd 95184 16, .rd 95200 16, .rd 95216 16, .rd 95232 16,
  .rd 95248 16, .rd 95264 16, .rd 95280 16, .rd 95296 16, .rd 95312 16, .rd 95328 16, .rd 95344 16,
  .rd 95360 16, .rd 95376 16, .rd 95392 16, .rd 95408 16, .rd 95424 16, .rd 95440 16, .rd 95456 16,
  .rd 95472 16, .rd 95488 16, .rd 95504 16, .rd 95520 16, .rd 95536 16, .rd 95552 16, .rd 95568 16,
  .rd 95584 16, .rd 95600 16, .rd 95616 16, .rd 95632 16, .rd 95648 16, .rd 95664 16, .rd 95680 16,
  .rd 95696 16, .rd 95712 16, .rd 95728 16, .rd 95744 16, .rd 95760 16, .rd 95776 16, .rd 95792 16,
  .rd 95808 16, .rd 95824 16, .rd 95840 16, .rd 95856 16, .rd 95872 16, .rd 95888 16, .rd 95904 16,
  .rd 95920 16, .rd 95936 16, .rd 95952 16, .rd 95968 16, .rd 95984 16, .rd 96000 16, .rd 96016 16,
  .rd 96032 16, .rd 96048 16, .rd 96064 16, .rd 96080 16, .rd 96096 16, .rd 96112 16, .rd 96128 16,
  .rd 96144 16, .rd 96160 16, .rd 96176 16, .rd 96192 16, .rd 96208 16, .rd 96224 16, .rd 96240 16,
  .rd 96256 16, .rd 96272 16, .rd 96288 16, .rd 96304 16, .rd 96320 16, .rd 96336 16, .rd 96352 16,
  .rd 96368 16, .rd 96384 16, .rd 96400 16, .rd 96416 16, .rd 96432 16, .rd 96448 16, .rd 96464 16,
  .rd 96480 16, .rd 96496 16, .rd 96512 16, .rd 96528 16, .rd 96544 16, .rd 96560 16, .rd 96576 16,
  .rd 96592 16, .rd 96608 16, .rd 96624 16, .rd 96640 16, .rd 96656 16, .rd 96672 16, .rd 96688 16,
  .rd 96704 16, .rd 96720 16, .rd 96736 16, .rd 96752 16, .rd 96768 16, .rd 96784 16, .rd 96800 16,
  .rd 96816 16, .rd 96832 16, .rd 96848 16, .rd 96864 16, .rd 96880 16, .rd 96896 16, .rd 96912 16,
  .rd 96928 16, .rd 96944 16, .rd 96960 16, .rd 96976 16, .rd 96992 16, .rd 97008 16, .rd 97024 16,
  .rd 97040 16, .rd 97056 16, .rd 97072 16, .rd 97088 16, .rd 97104 16, .rd 97120 16, .rd 97136 16,
  .smp 1091, .rd 97152 8, .smp 1092, .smp 1093, .smp 1094, .opn, .rd 115400 16, .rd 115416 16,
  .rd 115432 8, .smp 1095, .rd 115440 16, .rd 115456 16, .rd 115472 8, .smp 1096, .rd 115480 16,
  .rd 115496 16, .rd 115512 8, .smp 1097, .rd 115520 16, .rd 115536 16, .rd 115552 8, .smp 1098,
  .rd 115560 16, .rd 115576 16, .rd 115592 8, .smp 1099, .rd 115600 16, .rd 115616 16, .rd 115632 8,
  .smp 1100, .rd 115640 16, .rd 115656 16, .rd 115672 8, .smp 1101, .rd 115680 16, .rd 115696 16,
  .rd 115712 8, .smp 1102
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
