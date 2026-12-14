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
  | 0 => tailOps 5 18 64 16 18 0
  | 1 => tailOps 5 16 32 11 5 1
  | _ => []

/-- **The opening's operations of a four-level ladder** (`openOpsOf` with levels 0–2 then the final level 3, its
openings at commitment 3). -/
def openOpsOf4 (rnd : ℕ → ℕ) (tails : ℕ → List Op) (nFin kqF nSum : ℕ) : List Op :=
  (List.replicate (rnd 0) roundOps).flatten ++ (tails 0 ++
  ((List.replicate (rnd 1) roundOps).flatten ++ (tails 1 ++
  ((List.replicate (rnd 2) roundOps).flatten ++ (tails 2 ++
  ((List.replicate (rnd 3) roundOps).flatten ++ (List.replicate nFin .rd ++
    ((.rd :: List.replicate (kqF + 1) .smp) ++ ([.opn 3] ++ sumOps nSum)))))))))

/-- **The opening's operations at `P17`** (final polynomial 260 scalars, 4 position draws, 8 tail rounds). -/
def opsG : List Op :=
  (List.replicate (rndD 0) roundOps).flatten ++ (tails17 0 ++
    ((List.replicate (rndD 1) roundOps).flatten ++ (tails17 1 ++
      ((List.replicate (rndD 2) roundOps).flatten ++ (List.replicate 260 .rd ++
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
  ((List.range 260).map fun k ↦ (ND + baseD 2 + 7 * 4 + k, FDep.s + 2 * k))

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
  .rd 68128 16,
  .rd 68144 16,
  .rd 68160 16,
  .rd 68176 16,
  .rd 68192 8,
  .smp 949,
  .smp 950,
  .rd 68200 16,
  .rd 68216 16,
  .rd 68232 16,
  .rd 68248 16,
  .rd 68264 8,
  .smp 951,
  .smp 952,
  .rd 68272 16,
  .rd 68288 16,
  .rd 68304 16,
  .rd 68320 16,
  .rd 68336 8,
  .smp 953,
  .smp 954,
  .rd 68344 16,
  .rd 68360 16,
  .rd 68376 16,
  .rd 68392 16,
  .rd 68408 8,
  .smp 955,
  .smp 956,
  .rd 68416 16,
  .rd 68432 16,
  .rd 68448 16,
  .rd 68464 16,
  .rd 68480 8,
  .smp 957,
  .smp 958,
  .rd 68488 16,
  .rd 68504 16,
  .rd 68520 16,
  .rd 68536 16,
  .rd 68552 16,
  .smp 959,
  .cap,
  .smp 960,
  .rd 72664 8,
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
  .rd 72672 16,
  .rd 72688 8,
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
  .smp 992,
  .smp 993,
  .smp 994,
  .smp 995,
  .smp 996,
  .smp 997,
  .opn,
  .rd 139576 16,
  .rd 139592 16,
  .rd 139608 16,
  .rd 139624 16,
  .rd 139640 8,
  .smp 998,
  .smp 999,
  .rd 139648 16,
  .rd 139664 16,
  .rd 139680 16,
  .rd 139696 16,
  .rd 139712 8,
  .smp 1000,
  .smp 1001,
  .rd 139720 16,
  .rd 139736 16,
  .rd 139752 16,
  .rd 139768 16,
  .rd 139784 8,
  .smp 1002,
  .smp 1003,
  .rd 139792 16,
  .rd 139808 16,
  .rd 139824 16,
  .rd 139840 16,
  .rd 139856 8,
  .smp 1004,
  .smp 1005,
  .rd 139864 16,
  .rd 139880 16,
  .rd 139896 16,
  .rd 139912 16,
  .rd 139928 8,
  .smp 1006,
  .smp 1007,
  .rd 139936 16,
  .rd 139952 16,
  .rd 139968 16,
  .rd 139984 16,
  .rd 140000 16,
  .smp 1008,
  .cap,
  .smp 1009,
  .rd 142064 8,
  .smp 1010,
  .smp 1011,
  .smp 1012,
  .smp 1013,
  .smp 1014,
  .smp 1015,
  .smp 1016,
  .smp 1017,
  .smp 1018,
  .smp 1019,
  .smp 1020,
  .smp 1021,
  .rd 142072 16,
  .rd 142088 8,
  .smp 1022,
  .smp 1023,
  .smp 1024,
  .smp 1025,
  .smp 1026,
  .smp 1027,
  .smp 1028,
  .opn,
  .rd 174928 16,
  .rd 174944 16,
  .rd 174960 16,
  .rd 174976 16,
  .rd 174992 8,
  .smp 1029,
  .smp 1030,
  .rd 175000 16,
  .rd 175016 16,
  .rd 175032 16,
  .rd 175048 16,
  .rd 175064 8,
  .smp 1031,
  .smp 1032,
  .rd 175072 16,
  .rd 175088 16,
  .rd 175104 16,
  .rd 175120 16,
  .rd 175136 8,
  .smp 1033,
  .smp 1034,
  .rd 175144 16,
  .rd 175160 16,
  .rd 175176 16,
  .rd 175192 16,
  .rd 175208 8,
  .smp 1035,
  .smp 1036,
  .rd 175216 16,
  .rd 175232 16,
  .rd 175248 16,
  .rd 175264 16,
  .rd 175280 16,
  .rd 175296 16,
  .rd 175312 16,
  .rd 175328 16,
  .rd 175344 16,
  .rd 175360 16,
  .rd 175376 16,
  .rd 175392 16,
  .rd 175408 16,
  .rd 175424 16,
  .rd 175440 16,
  .rd 175456 16,
  .rd 175472 16,
  .rd 175488 16,
  .rd 175504 16,
  .rd 175520 16,
  .rd 175536 16,
  .rd 175552 16,
  .rd 175568 16,
  .rd 175584 16,
  .rd 175600 16,
  .rd 175616 16,
  .rd 175632 16,
  .rd 175648 16,
  .rd 175664 16,
  .rd 175680 16,
  .rd 175696 16,
  .rd 175712 16,
  .rd 175728 16,
  .rd 175744 16,
  .rd 175760 16,
  .rd 175776 16,
  .rd 175792 16,
  .rd 175808 16,
  .rd 175824 16,
  .rd 175840 16,
  .rd 175856 16,
  .rd 175872 16,
  .rd 175888 16,
  .rd 175904 16,
  .rd 175920 16,
  .rd 175936 16,
  .rd 175952 16,
  .rd 175968 16,
  .rd 175984 16,
  .rd 176000 16,
  .rd 176016 16,
  .rd 176032 16,
  .rd 176048 16,
  .rd 176064 16,
  .rd 176080 16,
  .rd 176096 16,
  .rd 176112 16,
  .rd 176128 16,
  .rd 176144 16,
  .rd 176160 16,
  .rd 176176 16,
  .rd 176192 16,
  .rd 176208 16,
  .rd 176224 16,
  .rd 176240 16,
  .rd 176256 16,
  .rd 176272 16,
  .rd 176288 16,
  .rd 176304 16,
  .rd 176320 16,
  .rd 176336 16,
  .rd 176352 16,
  .rd 176368 16,
  .rd 176384 16,
  .rd 176400 16,
  .rd 176416 16,
  .rd 176432 16,
  .rd 176448 16,
  .rd 176464 16,
  .rd 176480 16,
  .rd 176496 16,
  .rd 176512 16,
  .rd 176528 16,
  .rd 176544 16,
  .rd 176560 16,
  .rd 176576 16,
  .rd 176592 16,
  .rd 176608 16,
  .rd 176624 16,
  .rd 176640 16,
  .rd 176656 16,
  .rd 176672 16,
  .rd 176688 16,
  .rd 176704 16,
  .rd 176720 16,
  .rd 176736 16,
  .rd 176752 16,
  .rd 176768 16,
  .rd 176784 16,
  .rd 176800 16,
  .rd 176816 16,
  .rd 176832 16,
  .rd 176848 16,
  .rd 176864 16,
  .rd 176880 16,
  .rd 176896 16,
  .rd 176912 16,
  .rd 176928 16,
  .rd 176944 16,
  .rd 176960 16,
  .rd 176976 16,
  .rd 176992 16,
  .rd 177008 16,
  .rd 177024 16,
  .rd 177040 16,
  .rd 177056 16,
  .rd 177072 16,
  .rd 177088 16,
  .rd 177104 16,
  .rd 177120 16,
  .rd 177136 16,
  .rd 177152 16,
  .rd 177168 16,
  .rd 177184 16,
  .rd 177200 16,
  .rd 177216 16,
  .rd 177232 16,
  .rd 177248 16,
  .rd 177264 16,
  .rd 177280 16,
  .rd 177296 16,
  .rd 177312 16,
  .rd 177328 16,
  .rd 177344 16,
  .rd 177360 16,
  .rd 177376 16,
  .rd 177392 16,
  .rd 177408 16,
  .rd 177424 16,
  .rd 177440 16,
  .rd 177456 16,
  .rd 177472 16,
  .rd 177488 16,
  .rd 177504 16,
  .rd 177520 16,
  .rd 177536 16,
  .rd 177552 16,
  .rd 177568 16,
  .rd 177584 16,
  .rd 177600 16,
  .rd 177616 16,
  .rd 177632 16,
  .rd 177648 16,
  .rd 177664 16,
  .rd 177680 16,
  .rd 177696 16,
  .rd 177712 16,
  .rd 177728 16,
  .rd 177744 16,
  .rd 177760 16,
  .rd 177776 16,
  .rd 177792 16,
  .rd 177808 16,
  .rd 177824 16,
  .rd 177840 16,
  .rd 177856 16,
  .rd 177872 16,
  .rd 177888 16,
  .rd 177904 16,
  .rd 177920 16,
  .rd 177936 16,
  .rd 177952 16,
  .rd 177968 16,
  .rd 177984 16,
  .rd 178000 16,
  .rd 178016 16,
  .rd 178032 16,
  .rd 178048 16,
  .rd 178064 16,
  .rd 178080 16,
  .rd 178096 16,
  .rd 178112 16,
  .rd 178128 16,
  .rd 178144 16,
  .rd 178160 16,
  .rd 178176 16,
  .rd 178192 16,
  .rd 178208 16,
  .rd 178224 16,
  .rd 178240 16,
  .rd 178256 16,
  .rd 178272 16,
  .rd 178288 16,
  .rd 178304 16,
  .rd 178320 16,
  .rd 178336 16,
  .rd 178352 16,
  .rd 178368 16,
  .rd 178384 16,
  .rd 178400 16,
  .rd 178416 16,
  .rd 178432 16,
  .rd 178448 16,
  .rd 178464 16,
  .rd 178480 16,
  .rd 178496 16,
  .rd 178512 16,
  .rd 178528 16,
  .rd 178544 16,
  .rd 178560 16,
  .rd 178576 16,
  .rd 178592 16,
  .rd 178608 16,
  .rd 178624 16,
  .rd 178640 16,
  .rd 178656 16,
  .rd 178672 16,
  .rd 178688 16,
  .rd 178704 16,
  .rd 178720 16,
  .rd 178736 16,
  .rd 178752 16,
  .rd 178768 16,
  .rd 178784 16,
  .rd 178800 16,
  .rd 178816 16,
  .rd 178832 16,
  .rd 178848 16,
  .rd 178864 16,
  .rd 178880 16,
  .rd 178896 16,
  .rd 178912 16,
  .rd 178928 16,
  .rd 178944 16,
  .rd 178960 16,
  .rd 178976 16,
  .rd 178992 16,
  .rd 179008 16,
  .rd 179024 16,
  .rd 179040 16,
  .rd 179056 16,
  .rd 179072 16,
  .rd 179088 16,
  .rd 179104 16,
  .rd 179120 16,
  .rd 179136 16,
  .rd 179152 16,
  .rd 179168 16,
  .rd 179184 16,
  .rd 179200 16,
  .rd 179216 16,
  .rd 179232 16,
  .rd 179248 16,
  .rd 179264 16,
  .rd 179280 16,
  .rd 179296 16,
  .rd 179312 16,
  .rd 179328 16,
  .rd 179344 16,
  .rd 179360 16,
  .smp 1037,
  .rd 179376 8,
  .smp 1038,
  .smp 1039,
  .smp 1040,
  .smp 1041,
  .opn,
  .rd 196088 16,
  .rd 196104 16,
  .rd 196120 8,
  .smp 1042,
  .rd 196128 16,
  .rd 196144 16,
  .rd 196160 8,
  .smp 1043,
  .rd 196168 16,
  .rd 196184 16,
  .rd 196200 8,
  .smp 1044,
  .rd 196208 16,
  .rd 196224 16,
  .rd 196240 8,
  .smp 1045,
  .rd 196248 16,
  .rd 196264 16,
  .rd 196280 8,
  .smp 1046,
  .rd 196288 16,
  .rd 196304 16,
  .rd 196320 8,
  .smp 1047,
  .rd 196328 16,
  .rd 196344 16,
  .rd 196360 8,
  .smp 1048,
  .rd 196368 16,
  .rd 196384 16,
  .rd 196400 8,
  .smp 1049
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
