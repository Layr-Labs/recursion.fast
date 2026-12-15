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
  | 0 => tailOps 5 19 32 16 12 0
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
  .rd 60960 16,
  .rd 60976 16,
  .rd 60992 16,
  .rd 61008 16,
  .rd 61024 8,
  .smp 949,
  .smp 950,
  .rd 61032 16,
  .rd 61048 16,
  .rd 61064 16,
  .rd 61080 16,
  .rd 61096 8,
  .smp 951,
  .smp 952,
  .rd 61104 16,
  .rd 61120 16,
  .rd 61136 16,
  .rd 61152 16,
  .rd 61168 8,
  .smp 953,
  .smp 954,
  .rd 61176 16,
  .rd 61192 16,
  .rd 61208 16,
  .rd 61224 16,
  .rd 61240 8,
  .smp 955,
  .smp 956,
  .rd 61248 16,
  .rd 61264 16,
  .rd 61280 16,
  .rd 61296 16,
  .rd 61312 8,
  .smp 957,
  .smp 958,
  .rd 61320 16,
  .rd 61336 16,
  .rd 61352 16,
  .rd 61368 16,
  .rd 61384 16,
  .smp 959,
  .cap,
  .smp 960,
  .rd 61912 8,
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
  .rd 61920 16,
  .rd 61936 8,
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
  .smp 989,
  .smp 990,
  .smp 991,
  .opn,
  .rd 117880 16,
  .rd 117896 16,
  .rd 117912 16,
  .rd 117928 16,
  .rd 117944 8,
  .smp 992,
  .smp 993,
  .rd 117952 16,
  .rd 117968 16,
  .rd 117984 16,
  .rd 118000 16,
  .rd 118016 8,
  .smp 994,
  .smp 995,
  .rd 118024 16,
  .rd 118040 16,
  .rd 118056 16,
  .rd 118072 16,
  .rd 118088 8,
  .smp 996,
  .smp 997,
  .rd 118096 16,
  .rd 118112 16,
  .rd 118128 16,
  .rd 118144 16,
  .rd 118160 8,
  .smp 998,
  .smp 999,
  .rd 118168 16,
  .rd 118184 16,
  .rd 118200 16,
  .rd 118216 16,
  .smp 1000,
  .cap,
  .smp 1001,
  .rd 118488 8,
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
  .smp 1012,
  .smp 1013,
  .smp 1014,
  .rd 118496 16,
  .rd 118512 8,
  .smp 1015,
  .smp 1016,
  .smp 1017,
  .smp 1018,
  .smp 1019,
  .smp 1020,
  .smp 1021,
  .smp 1022,
  .opn,
  .rd 146488 16,
  .rd 146504 16,
  .rd 146520 16,
  .rd 146536 16,
  .rd 146552 8,
  .smp 1023,
  .smp 1024,
  .rd 146560 16,
  .rd 146576 16,
  .rd 146592 16,
  .rd 146608 16,
  .rd 146624 8,
  .smp 1025,
  .smp 1026,
  .rd 146632 16,
  .rd 146648 16,
  .rd 146664 16,
  .rd 146680 16,
  .rd 146696 8,
  .smp 1027,
  .smp 1028,
  .rd 146704 16,
  .rd 146720 16,
  .rd 146736 16,
  .rd 146752 16,
  .rd 146768 8,
  .smp 1029,
  .smp 1030,
  .rd 146776 16,
  .rd 146792 16,
  .rd 146808 16,
  .rd 146824 16,
  .rd 146840 8,
  .smp 1031,
  .smp 1032,
  .rd 146848 16,
  .rd 146864 16,
  .rd 146880 16,
  .rd 146896 16,
  .rd 146912 16,
  .rd 146928 16,
  .rd 146944 16,
  .rd 146960 16,
  .rd 146976 16,
  .rd 146992 16,
  .rd 147008 16,
  .rd 147024 16,
  .rd 147040 16,
  .rd 147056 16,
  .rd 147072 16,
  .rd 147088 16,
  .rd 147104 16,
  .rd 147120 16,
  .rd 147136 16,
  .rd 147152 16,
  .rd 147168 16,
  .rd 147184 16,
  .rd 147200 16,
  .rd 147216 16,
  .rd 147232 16,
  .rd 147248 16,
  .rd 147264 16,
  .rd 147280 16,
  .rd 147296 16,
  .rd 147312 16,
  .rd 147328 16,
  .rd 147344 16,
  .rd 147360 16,
  .rd 147376 16,
  .rd 147392 16,
  .rd 147408 16,
  .rd 147424 16,
  .rd 147440 16,
  .rd 147456 16,
  .rd 147472 16,
  .rd 147488 16,
  .rd 147504 16,
  .rd 147520 16,
  .rd 147536 16,
  .rd 147552 16,
  .rd 147568 16,
  .rd 147584 16,
  .rd 147600 16,
  .rd 147616 16,
  .rd 147632 16,
  .rd 147648 16,
  .rd 147664 16,
  .rd 147680 16,
  .rd 147696 16,
  .rd 147712 16,
  .rd 147728 16,
  .rd 147744 16,
  .rd 147760 16,
  .rd 147776 16,
  .rd 147792 16,
  .rd 147808 16,
  .rd 147824 16,
  .rd 147840 16,
  .rd 147856 16,
  .rd 147872 16,
  .rd 147888 16,
  .rd 147904 16,
  .rd 147920 16,
  .rd 147936 16,
  .rd 147952 16,
  .rd 147968 16,
  .rd 147984 16,
  .rd 148000 16,
  .rd 148016 16,
  .rd 148032 16,
  .rd 148048 16,
  .rd 148064 16,
  .rd 148080 16,
  .rd 148096 16,
  .rd 148112 16,
  .rd 148128 16,
  .rd 148144 16,
  .rd 148160 16,
  .rd 148176 16,
  .rd 148192 16,
  .rd 148208 16,
  .rd 148224 16,
  .rd 148240 16,
  .rd 148256 16,
  .rd 148272 16,
  .rd 148288 16,
  .rd 148304 16,
  .rd 148320 16,
  .rd 148336 16,
  .rd 148352 16,
  .rd 148368 16,
  .rd 148384 16,
  .rd 148400 16,
  .rd 148416 16,
  .rd 148432 16,
  .rd 148448 16,
  .rd 148464 16,
  .rd 148480 16,
  .rd 148496 16,
  .rd 148512 16,
  .rd 148528 16,
  .rd 148544 16,
  .rd 148560 16,
  .rd 148576 16,
  .rd 148592 16,
  .rd 148608 16,
  .rd 148624 16,
  .rd 148640 16,
  .rd 148656 16,
  .rd 148672 16,
  .rd 148688 16,
  .rd 148704 16,
  .rd 148720 16,
  .rd 148736 16,
  .rd 148752 16,
  .rd 148768 16,
  .rd 148784 16,
  .rd 148800 16,
  .rd 148816 16,
  .rd 148832 16,
  .rd 148848 16,
  .rd 148864 16,
  .rd 148880 16,
  .rd 148896 16,
  .rd 148912 16,
  .rd 148928 16,
  .rd 148944 16,
  .rd 148960 16,
  .rd 148976 16,
  .rd 148992 16,
  .rd 149008 16,
  .rd 149024 16,
  .rd 149040 16,
  .rd 149056 16,
  .rd 149072 16,
  .rd 149088 16,
  .rd 149104 16,
  .rd 149120 16,
  .rd 149136 16,
  .rd 149152 16,
  .rd 149168 16,
  .rd 149184 16,
  .rd 149200 16,
  .rd 149216 16,
  .rd 149232 16,
  .rd 149248 16,
  .rd 149264 16,
  .rd 149280 16,
  .rd 149296 16,
  .rd 149312 16,
  .rd 149328 16,
  .rd 149344 16,
  .rd 149360 16,
  .rd 149376 16,
  .rd 149392 16,
  .rd 149408 16,
  .rd 149424 16,
  .rd 149440 16,
  .rd 149456 16,
  .rd 149472 16,
  .rd 149488 16,
  .rd 149504 16,
  .rd 149520 16,
  .rd 149536 16,
  .rd 149552 16,
  .rd 149568 16,
  .rd 149584 16,
  .rd 149600 16,
  .rd 149616 16,
  .rd 149632 16,
  .rd 149648 16,
  .rd 149664 16,
  .rd 149680 16,
  .rd 149696 16,
  .rd 149712 16,
  .rd 149728 16,
  .rd 149744 16,
  .rd 149760 16,
  .rd 149776 16,
  .rd 149792 16,
  .rd 149808 16,
  .rd 149824 16,
  .rd 149840 16,
  .rd 149856 16,
  .rd 149872 16,
  .rd 149888 16,
  .rd 149904 16,
  .rd 149920 16,
  .rd 149936 16,
  .rd 149952 16,
  .rd 149968 16,
  .rd 149984 16,
  .rd 150000 16,
  .rd 150016 16,
  .rd 150032 16,
  .rd 150048 16,
  .rd 150064 16,
  .rd 150080 16,
  .rd 150096 16,
  .rd 150112 16,
  .rd 150128 16,
  .rd 150144 16,
  .rd 150160 16,
  .rd 150176 16,
  .rd 150192 16,
  .rd 150208 16,
  .rd 150224 16,
  .rd 150240 16,
  .rd 150256 16,
  .rd 150272 16,
  .rd 150288 16,
  .rd 150304 16,
  .rd 150320 16,
  .rd 150336 16,
  .rd 150352 16,
  .rd 150368 16,
  .rd 150384 16,
  .rd 150400 16,
  .rd 150416 16,
  .rd 150432 16,
  .rd 150448 16,
  .rd 150464 16,
  .rd 150480 16,
  .rd 150496 16,
  .rd 150512 16,
  .rd 150528 16,
  .rd 150544 16,
  .rd 150560 16,
  .rd 150576 16,
  .rd 150592 16,
  .rd 150608 16,
  .rd 150624 16,
  .rd 150640 16,
  .rd 150656 16,
  .rd 150672 16,
  .rd 150688 16,
  .rd 150704 16,
  .rd 150720 16,
  .rd 150736 16,
  .rd 150752 16,
  .rd 150768 16,
  .rd 150784 16,
  .rd 150800 16,
  .rd 150816 16,
  .rd 150832 16,
  .rd 150848 16,
  .rd 150864 16,
  .rd 150880 16,
  .rd 150896 16,
  .rd 150912 16,
  .rd 150928 16,
  .rd 150944 16,
  .rd 150960 16,
  .rd 150976 16,
  .rd 150992 16,
  .rd 151008 16,
  .smp 1033,
  .rd 151024 8,
  .smp 1034,
  .smp 1035,
  .smp 1036,
  .smp 1037,
  .opn,
  .rd 175992 16,
  .rd 176008 16,
  .rd 176024 8,
  .smp 1038,
  .rd 176032 16,
  .rd 176048 16,
  .rd 176064 8,
  .smp 1039,
  .rd 176072 16,
  .rd 176088 16,
  .rd 176104 8,
  .smp 1040,
  .rd 176112 16,
  .rd 176128 16,
  .rd 176144 8,
  .smp 1041,
  .rd 176152 16,
  .rd 176168 16,
  .rd 176184 8,
  .smp 1042,
  .rd 176192 16,
  .rd 176208 16,
  .rd 176224 8,
  .smp 1043,
  .rd 176232 16,
  .rd 176248 16,
  .rd 176264 8,
  .smp 1044,
  .rd 176272 16,
  .rd 176288 16,
  .rd 176304 8,
  .smp 1045
]

theorem fillSources_eq : srcsD.drop 5077 = fillSources := by
  unfold srcsD
  rw [opsOf_P17, sched6_P17_eq]
  decide +kernel

theorem reqs_ge : reqs.all (fun r => decide (5077 ≤ r.1)) = true := by decide +kernel

theorem fillTab_facts : fillTab.all (cpOK 33554432 67108864) = true ∧
    sortedLt (fillTab.map fun e ↦ e.2.2) = true ∧ reqs.all reqOK = true ∧ fillTab.length = 596 ∧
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
