import Lvm6XFillG
import Lvm6XLv18
import Lvm6XFront6

-- The list walk lemmas used by the fill tables (`Multiproof.Walk`).
-- One walk for many `getD` lookups into one list. The fill checks (`reqs2_ok`, `fillSources_late2`,
-- `fillTab2_lit`, stage 1's `fillTab_facts`) and the coded-slot checks (`codedSlots2_specs`, `codedSlots2_index`)
-- looked up a long list once per entry, each lookup walking from the list's head; through these lemmas the kernel
-- walks the list once (`walkD`), and the lookups' results are read off in order. Proof tools only: no definition the
-- verifier or the extractor runs uses them.


namespace Multiproof.Walk

universe u v w

set_option autoImplicit false

/-- The lookups `is` into `L`, by one walk: `c` is `L.drop k`; a lookup at or after `k` drops from `c`, one before
`k` starts again from `L`. (`walkD_eq`: the lookups `L.getD i d`.) -/
def walkD {α : Type u} (L : List α) (d : α) : List α → Nat → List Nat → List α
  | _, _, [] => []
  | c, k, i :: is =>
    (if k ≤ i then c.drop (i - k) else L.drop i).headD d ::
      walkD L d (if k ≤ i then c.drop (i - k) else L.drop i) i is

theorem headD_drop {α : Type u} (d : α) : ∀ (L : List α) (i : Nat), (L.drop i).headD d = L.getD i d
  | [], i => by rw [List.drop_nil, List.getD_nil]; rfl
  | _ :: _, 0 => by rw [List.drop_zero, List.getD_cons_zero]; rfl
  | _ :: L, i+1 => by rw [List.drop_succ_cons, List.getD_cons_succ]; exact headD_drop d L i

theorem walkD_eq {α : Type u} (L : List α) (d : α) :
    ∀ (is : List Nat) (k : Nat), walkD L d (L.drop k) k is = is.map (fun i => L.getD i d)
  | [], _ => rfl
  | i :: is, k => by
    have h : (if k ≤ i then (L.drop k).drop (i - k) else L.drop i) = L.drop i := by
      split
      · rw [List.drop_drop]; congr 1; omega
      · rfl
    rw [walkD, h, walkD_eq L d is i, headD_drop, List.map_cons]

/-- **The lookups of a map, by one walk.** -/
theorem map_getD_walk {α : Type u} {β : Type v} (L : List α) (d : α) (h : β → Nat) (rs : List β) :
    rs.map (fun r => L.getD (h r) d) = walkD L d L 0 (rs.map h) := by
  have e := walkD_eq L d (rs.map h) 0
  rw [List.drop_zero, List.map_map] at e
  exact e.symm

/-- **A check of every entry's lookup, by one walk.** -/
theorem all_getD_walk {α : Type u} {β : Type v} (L : List α) (d : α) (h : β → Nat) (g : α → β → Bool)
    (rs : List β) :
    rs.all (fun r => g (L.getD (h r) d) r) = ((walkD L d L 0 (rs.map h)).zip rs).all (fun p => g p.1 p.2) := by
  rw [← map_getD_walk]
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [List.map_cons, List.zip_cons_cons, List.all_cons, ih]

/-- **A `flatMap` over every entry's lookup, by one walk.** -/
theorem flatMap_getD_walk {α : Type u} {β : Type v} {γ : Type w} (L : List α) (d : α) (h : β → Nat)
    (f : α → β → List γ) (rs : List β) :
    rs.flatMap (fun r => f (L.getD (h r) d) r) =
      ((walkD L d L 0 (rs.map h)).zip rs).flatMap (fun p => f p.1 p.2) := by
  rw [← map_getD_walk]
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [List.map_cons, List.zip_cons_cons, List.flatMap_cons, ih]

/-- A check `p x || q x` of every entry is the check `q` of the entries that fail `p`. -/
theorem all_or_filter {β : Type v} (p q : β → Bool) (l : List β) :
    l.all (fun x => p x || q x) = (l.filter (fun x => !p x)).all q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.all_cons, List.filter_cons, ih]
    cases p a <;> rfl

end Multiproof.Walk


set_option autoImplicit false

namespace Lvm6.X

open RecursionFast Lvm Lvm.X Lvm6.Whir

def FDep : FrontA := ⟨fun i k ↦ 33554432 + 32 * i + 4 * k, fun i ↦ 33554688 + 16 * i, 33554944⟩

/-! ## The fill block -/

/-- **The tails at `P17`**: `(nh, ht, wd, ko, kq, i)` per level. -/
def tails17 : ℕ → List Op
  | 0 => tailOps 6 16 64 15 12 0
  | 1 => tailOps 5 15 32 10 5 1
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
      ((List.replicate (rndD 2) roundOps).flatten ++ (List.replicate 132 .rd ++
        ([.smp] ++ ((.rd :: List.replicate 4 .smp) ++ ([.opn 2] ++ sumOps 7))))))))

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
  ((List.range 132).map fun k ↦ (ND + baseD 2 + 7 * 4 + k, FDep.s + 2 * k))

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
  .rd 61384 8,
  .smp 959,
  .smp 960,
  .rd 61392 16,
  .rd 61408 16,
  .rd 61424 16,
  .rd 61440 16,
  .rd 61456 16,
  .rd 61472 16,
  .smp 961,
  .cap,
  .smp 962,
  .rd 62512 8,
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
  .smp 978,
  .rd 62520 16,
  .rd 62536 8,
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
  .opn,
  .rd 131184 16,
  .rd 131200 16,
  .rd 131216 16,
  .rd 131232 16,
  .rd 131248 8,
  .smp 993,
  .smp 994,
  .rd 131256 16,
  .rd 131272 16,
  .rd 131288 16,
  .rd 131304 16,
  .rd 131320 8,
  .smp 995,
  .smp 996,
  .rd 131328 16,
  .rd 131344 16,
  .rd 131360 16,
  .rd 131376 16,
  .rd 131392 8,
  .smp 997,
  .smp 998,
  .rd 131400 16,
  .rd 131416 16,
  .rd 131432 16,
  .rd 131448 16,
  .rd 131464 8,
  .smp 999,
  .smp 1000,
  .rd 131472 16,
  .rd 131488 16,
  .rd 131504 16,
  .rd 131520 16,
  .rd 131536 8,
  .smp 1001,
  .smp 1002,
  .rd 131544 16,
  .rd 131560 16,
  .rd 131576 16,
  .rd 131592 16,
  .rd 131608 16,
  .smp 1003,
  .cap,
  .smp 1004,
  .rd 132648 8,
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
  .smp 1015,
  .rd 132656 16,
  .rd 132672 8,
  .smp 1016,
  .smp 1017,
  .smp 1018,
  .smp 1019,
  .smp 1020,
  .smp 1021,
  .smp 1022,
  .opn,
  .rd 173288 16,
  .rd 173304 16,
  .rd 173320 16,
  .rd 173336 16,
  .rd 173352 8,
  .smp 1023,
  .smp 1024,
  .rd 173360 16,
  .rd 173376 16,
  .rd 173392 16,
  .rd 173408 16,
  .rd 173424 8,
  .smp 1025,
  .smp 1026,
  .rd 173432 16,
  .rd 173448 16,
  .rd 173464 16,
  .rd 173480 16,
  .rd 173496 8,
  .smp 1027,
  .smp 1028,
  .rd 173504 16,
  .rd 173520 16,
  .rd 173536 16,
  .rd 173552 16,
  .rd 173568 8,
  .smp 1029,
  .smp 1030,
  .rd 173576 16,
  .rd 173592 16,
  .rd 173608 16,
  .rd 173624 16,
  .rd 173640 16,
  .rd 173656 16,
  .rd 173672 16,
  .rd 173688 16,
  .rd 173704 16,
  .rd 173720 16,
  .rd 173736 16,
  .rd 173752 16,
  .rd 173768 16,
  .rd 173784 16,
  .rd 173800 16,
  .rd 173816 16,
  .rd 173832 16,
  .rd 173848 16,
  .rd 173864 16,
  .rd 173880 16,
  .rd 173896 16,
  .rd 173912 16,
  .rd 173928 16,
  .rd 173944 16,
  .rd 173960 16,
  .rd 173976 16,
  .rd 173992 16,
  .rd 174008 16,
  .rd 174024 16,
  .rd 174040 16,
  .rd 174056 16,
  .rd 174072 16,
  .rd 174088 16,
  .rd 174104 16,
  .rd 174120 16,
  .rd 174136 16,
  .rd 174152 16,
  .rd 174168 16,
  .rd 174184 16,
  .rd 174200 16,
  .rd 174216 16,
  .rd 174232 16,
  .rd 174248 16,
  .rd 174264 16,
  .rd 174280 16,
  .rd 174296 16,
  .rd 174312 16,
  .rd 174328 16,
  .rd 174344 16,
  .rd 174360 16,
  .rd 174376 16,
  .rd 174392 16,
  .rd 174408 16,
  .rd 174424 16,
  .rd 174440 16,
  .rd 174456 16,
  .rd 174472 16,
  .rd 174488 16,
  .rd 174504 16,
  .rd 174520 16,
  .rd 174536 16,
  .rd 174552 16,
  .rd 174568 16,
  .rd 174584 16,
  .rd 174600 16,
  .rd 174616 16,
  .rd 174632 16,
  .rd 174648 16,
  .rd 174664 16,
  .rd 174680 16,
  .rd 174696 16,
  .rd 174712 16,
  .rd 174728 16,
  .rd 174744 16,
  .rd 174760 16,
  .rd 174776 16,
  .rd 174792 16,
  .rd 174808 16,
  .rd 174824 16,
  .rd 174840 16,
  .rd 174856 16,
  .rd 174872 16,
  .rd 174888 16,
  .rd 174904 16,
  .rd 174920 16,
  .rd 174936 16,
  .rd 174952 16,
  .rd 174968 16,
  .rd 174984 16,
  .rd 175000 16,
  .rd 175016 16,
  .rd 175032 16,
  .rd 175048 16,
  .rd 175064 16,
  .rd 175080 16,
  .rd 175096 16,
  .rd 175112 16,
  .rd 175128 16,
  .rd 175144 16,
  .rd 175160 16,
  .rd 175176 16,
  .rd 175192 16,
  .rd 175208 16,
  .rd 175224 16,
  .rd 175240 16,
  .rd 175256 16,
  .rd 175272 16,
  .rd 175288 16,
  .rd 175304 16,
  .rd 175320 16,
  .rd 175336 16,
  .rd 175352 16,
  .rd 175368 16,
  .rd 175384 16,
  .rd 175400 16,
  .rd 175416 16,
  .rd 175432 16,
  .rd 175448 16,
  .rd 175464 16,
  .rd 175480 16,
  .rd 175496 16,
  .rd 175512 16,
  .rd 175528 16,
  .rd 175544 16,
  .rd 175560 16,
  .rd 175576 16,
  .rd 175592 16,
  .rd 175608 16,
  .rd 175624 16,
  .rd 175640 16,
  .rd 175656 16,
  .rd 175672 16,
  .smp 1031,
  .rd 175688 8,
  .smp 1032,
  .smp 1033,
  .smp 1034,
  .smp 1035,
  .opn,
  .rd 192976 16,
  .rd 192992 16,
  .rd 193008 8,
  .smp 1036,
  .rd 193016 16,
  .rd 193032 16,
  .rd 193048 8,
  .smp 1037,
  .rd 193056 16,
  .rd 193072 16,
  .rd 193088 8,
  .smp 1038,
  .rd 193096 16,
  .rd 193112 16,
  .rd 193128 8,
  .smp 1039,
  .rd 193136 16,
  .rd 193152 16,
  .rd 193168 8,
  .smp 1040,
  .rd 193176 16,
  .rd 193192 16,
  .rd 193208 8,
  .smp 1041,
  .rd 193216 16,
  .rd 193232 16,
  .rd 193248 8,
  .smp 1042
]

theorem fillSources_eq : srcsD.drop 5077 = fillSources := by
  unfold srcsD
  rw [opsOf_P17, sched6_P17_eq]
  decide +kernel

theorem reqs_ge : reqs.all (fun r => decide (5077 ≤ r.1)) = true := by decide +kernel

theorem fillTab_facts : fillTab.all (cpOK 33554432 67108864) = true ∧
    sortedLt (fillTab.map fun e ↦ e.2.2) = true ∧ reqs.all reqOK = true ∧ fillTab.length = 346 ∧
    0 < opsG.length ∧ opsG.length ≤ (opsOf P17.levs (sched6 P17)).length := by
  have ht : fillTab = reqs.flatMap (fun r => cpOf (fillSources.getD (r.1 - 5077) default) r.2) := by
    unfold fillTab
    rw [flatMap_getD_drop srcsD default 5077 cpOf reqs reqs_ge, fillSources_eq]
  have hr : reqs.all reqOK =
      reqs.all (fun r => srcOKAt pz6 (nCh6 P17) (fillSources.getD (r.1 - 5077) default)) := by
    change reqs.all (fun r => srcOKAt pz6 (nCh6 P17) (srcsD.getD r.1 default)) = _
    rw [all_getD_drop srcsD default 5077 (srcOKAt pz6 (nCh6 P17)) reqs reqs_ge, fillSources_eq]
  -- The lookups by one walk each (`Multiproof.Walk.flatMap_getD_walk`, `all_getD_walk`).
  rw [ht, hr, Multiproof.Walk.flatMap_getD_walk fillSources default (fun r : ℕ × ℕ => r.1 - 5077)
      (fun s r => cpOf s r.2) reqs,
    Multiproof.Walk.all_getD_walk fillSources default (fun r : ℕ × ℕ => r.1 - 5077)
      (fun s _ => srcOKAt pz6 (nCh6 P17) s) reqs, nCh6_P17, opsOf_P17]
  decide +kernel

/-- **The fill block's static facts at `P17`.** -/
theorem fill_ok : fillTab.all (cpOK 33554432 67108864) = true ∧ (fillTab.map fun e ↦ e.2.2).Nodup ∧
    reqs.all reqOK = true ∧ srcsD.length = (opsOf P17.levs (sched6 P17)).length ∧
    0 < opsG.length ∧ opsG.length ≤ (opsOf P17.levs (sched6 P17)).length ∧ fillTab.length = 346 := by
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
theorem cost_fillIR (t : ℕ) : cost fillIR t ≤ 7270 := by
  have h := cost_cpsIR t fillTab
  rw [fill_ok.2.2.2.2.2.2] at h
  unfold fillIR
  exact h

/-- **The fill block's size at `P17`**: at most `23146` statements. -/
theorem sizeIR_fillIR : sizeIR fillIR ≤ 7270 := by
  have h := sizeIR_cpsIR fillTab
  rw [fill_ok.2.2.2.2.2.2] at h
  unfold fillIR
  exact h

end Lvm6.X
