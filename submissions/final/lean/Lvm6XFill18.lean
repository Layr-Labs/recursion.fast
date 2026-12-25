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
  | 0 => tailOps 5 18 32 16 12 0
  | 1 => tailOps 4 17 32 12 6 1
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
        ([.smp] ++ ((.rd :: List.replicate 5 .smp) ++ ([.opn 2] ++ sumOps 9))))))))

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
  .rd 113448 16,
  .rd 113464 16,
  .rd 113480 16,
  .rd 113496 16,
  .rd 113512 8,
  .smp 992,
  .smp 993,
  .rd 113520 16,
  .rd 113536 16,
  .rd 113552 16,
  .rd 113568 16,
  .rd 113584 8,
  .smp 994,
  .smp 995,
  .rd 113592 16,
  .rd 113608 16,
  .rd 113624 16,
  .rd 113640 16,
  .rd 113656 8,
  .smp 996,
  .smp 997,
  .rd 113664 16,
  .rd 113680 16,
  .rd 113696 16,
  .rd 113712 16,
  .rd 113728 8,
  .smp 998,
  .smp 999,
  .rd 113736 16,
  .rd 113752 16,
  .rd 113768 16,
  .rd 113784 16,
  .smp 1000,
  .cap,
  .smp 1001,
  .rd 114056 8,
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
  .rd 114064 16,
  .rd 114080 8,
  .smp 1015,
  .smp 1016,
  .smp 1017,
  .smp 1018,
  .smp 1019,
  .smp 1020,
  .smp 1021,
  .smp 1022,
  .opn,
  .rd 145768 16,
  .rd 145784 16,
  .rd 145800 16,
  .rd 145816 16,
  .rd 145832 8,
  .smp 1023,
  .smp 1024,
  .rd 145840 16,
  .rd 145856 16,
  .rd 145872 16,
  .rd 145888 16,
  .rd 145904 8,
  .smp 1025,
  .smp 1026,
  .rd 145912 16,
  .rd 145928 16,
  .rd 145944 16,
  .rd 145960 16,
  .rd 145976 8,
  .smp 1027,
  .smp 1028,
  .rd 145984 16,
  .rd 146000 16,
  .rd 146016 16,
  .rd 146032 16,
  .rd 146048 8,
  .smp 1029,
  .smp 1030,
  .rd 146056 16,
  .rd 146072 16,
  .rd 146088 16,
  .rd 146104 16,
  .rd 146120 16,
  .rd 146136 16,
  .rd 146152 16,
  .rd 146168 16,
  .rd 146184 16,
  .rd 146200 16,
  .rd 146216 16,
  .rd 146232 16,
  .rd 146248 16,
  .rd 146264 16,
  .rd 146280 16,
  .rd 146296 16,
  .rd 146312 16,
  .rd 146328 16,
  .rd 146344 16,
  .rd 146360 16,
  .rd 146376 16,
  .rd 146392 16,
  .rd 146408 16,
  .rd 146424 16,
  .rd 146440 16,
  .rd 146456 16,
  .rd 146472 16,
  .rd 146488 16,
  .rd 146504 16,
  .rd 146520 16,
  .rd 146536 16,
  .rd 146552 16,
  .rd 146568 16,
  .rd 146584 16,
  .rd 146600 16,
  .rd 146616 16,
  .rd 146632 16,
  .rd 146648 16,
  .rd 146664 16,
  .rd 146680 16,
  .rd 146696 16,
  .rd 146712 16,
  .rd 146728 16,
  .rd 146744 16,
  .rd 146760 16,
  .rd 146776 16,
  .rd 146792 16,
  .rd 146808 16,
  .rd 146824 16,
  .rd 146840 16,
  .rd 146856 16,
  .rd 146872 16,
  .rd 146888 16,
  .rd 146904 16,
  .rd 146920 16,
  .rd 146936 16,
  .rd 146952 16,
  .rd 146968 16,
  .rd 146984 16,
  .rd 147000 16,
  .rd 147016 16,
  .rd 147032 16,
  .rd 147048 16,
  .rd 147064 16,
  .rd 147080 16,
  .rd 147096 16,
  .rd 147112 16,
  .rd 147128 16,
  .rd 147144 16,
  .rd 147160 16,
  .rd 147176 16,
  .rd 147192 16,
  .rd 147208 16,
  .rd 147224 16,
  .rd 147240 16,
  .rd 147256 16,
  .rd 147272 16,
  .rd 147288 16,
  .rd 147304 16,
  .rd 147320 16,
  .rd 147336 16,
  .rd 147352 16,
  .rd 147368 16,
  .rd 147384 16,
  .rd 147400 16,
  .rd 147416 16,
  .rd 147432 16,
  .rd 147448 16,
  .rd 147464 16,
  .rd 147480 16,
  .rd 147496 16,
  .rd 147512 16,
  .rd 147528 16,
  .rd 147544 16,
  .rd 147560 16,
  .rd 147576 16,
  .rd 147592 16,
  .rd 147608 16,
  .rd 147624 16,
  .rd 147640 16,
  .rd 147656 16,
  .rd 147672 16,
  .rd 147688 16,
  .rd 147704 16,
  .rd 147720 16,
  .rd 147736 16,
  .rd 147752 16,
  .rd 147768 16,
  .rd 147784 16,
  .rd 147800 16,
  .rd 147816 16,
  .rd 147832 16,
  .rd 147848 16,
  .rd 147864 16,
  .rd 147880 16,
  .rd 147896 16,
  .rd 147912 16,
  .rd 147928 16,
  .rd 147944 16,
  .rd 147960 16,
  .rd 147976 16,
  .rd 147992 16,
  .rd 148008 16,
  .rd 148024 16,
  .rd 148040 16,
  .rd 148056 16,
  .rd 148072 16,
  .rd 148088 16,
  .rd 148104 16,
  .rd 148120 16,
  .rd 148136 16,
  .rd 148152 16,
  .rd 148168 16,
  .rd 148184 16,
  .rd 148200 16,
  .rd 148216 16,
  .rd 148232 16,
  .rd 148248 16,
  .rd 148264 16,
  .rd 148280 16,
  .rd 148296 16,
  .rd 148312 16,
  .rd 148328 16,
  .rd 148344 16,
  .rd 148360 16,
  .rd 148376 16,
  .rd 148392 16,
  .rd 148408 16,
  .rd 148424 16,
  .rd 148440 16,
  .rd 148456 16,
  .rd 148472 16,
  .rd 148488 16,
  .rd 148504 16,
  .rd 148520 16,
  .rd 148536 16,
  .rd 148552 16,
  .rd 148568 16,
  .rd 148584 16,
  .rd 148600 16,
  .rd 148616 16,
  .rd 148632 16,
  .rd 148648 16,
  .rd 148664 16,
  .rd 148680 16,
  .rd 148696 16,
  .rd 148712 16,
  .rd 148728 16,
  .rd 148744 16,
  .rd 148760 16,
  .rd 148776 16,
  .rd 148792 16,
  .rd 148808 16,
  .rd 148824 16,
  .rd 148840 16,
  .rd 148856 16,
  .rd 148872 16,
  .rd 148888 16,
  .rd 148904 16,
  .rd 148920 16,
  .rd 148936 16,
  .rd 148952 16,
  .rd 148968 16,
  .rd 148984 16,
  .rd 149000 16,
  .rd 149016 16,
  .rd 149032 16,
  .rd 149048 16,
  .rd 149064 16,
  .rd 149080 16,
  .rd 149096 16,
  .rd 149112 16,
  .rd 149128 16,
  .rd 149144 16,
  .rd 149160 16,
  .rd 149176 16,
  .rd 149192 16,
  .rd 149208 16,
  .rd 149224 16,
  .rd 149240 16,
  .rd 149256 16,
  .rd 149272 16,
  .rd 149288 16,
  .rd 149304 16,
  .rd 149320 16,
  .rd 149336 16,
  .rd 149352 16,
  .rd 149368 16,
  .rd 149384 16,
  .rd 149400 16,
  .rd 149416 16,
  .rd 149432 16,
  .rd 149448 16,
  .rd 149464 16,
  .rd 149480 16,
  .rd 149496 16,
  .rd 149512 16,
  .rd 149528 16,
  .rd 149544 16,
  .rd 149560 16,
  .rd 149576 16,
  .rd 149592 16,
  .rd 149608 16,
  .rd 149624 16,
  .rd 149640 16,
  .rd 149656 16,
  .rd 149672 16,
  .rd 149688 16,
  .rd 149704 16,
  .rd 149720 16,
  .rd 149736 16,
  .rd 149752 16,
  .rd 149768 16,
  .rd 149784 16,
  .rd 149800 16,
  .rd 149816 16,
  .rd 149832 16,
  .rd 149848 16,
  .rd 149864 16,
  .rd 149880 16,
  .rd 149896 16,
  .rd 149912 16,
  .rd 149928 16,
  .rd 149944 16,
  .rd 149960 16,
  .rd 149976 16,
  .rd 149992 16,
  .rd 150008 16,
  .rd 150024 16,
  .rd 150040 16,
  .rd 150056 16,
  .rd 150072 16,
  .rd 150088 16,
  .rd 150104 16,
  .rd 150120 16,
  .rd 150136 16,
  .rd 150152 16,
  .rd 150168 16,
  .rd 150184 16,
  .rd 150200 16,
  .rd 150216 16,
  .rd 150232 16,
  .rd 150248 16,
  .rd 150264 16,
  .rd 150280 16,
  .rd 150296 16,
  .rd 150312 16,
  .rd 150328 16,
  .rd 150344 16,
  .rd 150360 16,
  .rd 150376 16,
  .rd 150392 16,
  .rd 150408 16,
  .rd 150424 16,
  .rd 150440 16,
  .rd 150456 16,
  .rd 150472 16,
  .rd 150488 16,
  .rd 150504 16,
  .rd 150520 16,
  .rd 150536 16,
  .rd 150552 16,
  .rd 150568 16,
  .rd 150584 16,
  .rd 150600 16,
  .rd 150616 16,
  .rd 150632 16,
  .rd 150648 16,
  .rd 150664 16,
  .rd 150680 16,
  .rd 150696 16,
  .rd 150712 16,
  .rd 150728 16,
  .rd 150744 16,
  .rd 150760 16,
  .rd 150776 16,
  .rd 150792 16,
  .rd 150808 16,
  .rd 150824 16,
  .rd 150840 16,
  .rd 150856 16,
  .rd 150872 16,
  .rd 150888 16,
  .rd 150904 16,
  .rd 150920 16,
  .rd 150936 16,
  .rd 150952 16,
  .rd 150968 16,
  .rd 150984 16,
  .rd 151000 16,
  .rd 151016 16,
  .rd 151032 16,
  .rd 151048 16,
  .rd 151064 16,
  .rd 151080 16,
  .rd 151096 16,
  .rd 151112 16,
  .rd 151128 16,
  .rd 151144 16,
  .rd 151160 16,
  .rd 151176 16,
  .rd 151192 16,
  .rd 151208 16,
  .rd 151224 16,
  .rd 151240 16,
  .rd 151256 16,
  .rd 151272 16,
  .rd 151288 16,
  .rd 151304 16,
  .rd 151320 16,
  .rd 151336 16,
  .rd 151352 16,
  .rd 151368 16,
  .rd 151384 16,
  .rd 151400 16,
  .rd 151416 16,
  .rd 151432 16,
  .rd 151448 16,
  .rd 151464 16,
  .rd 151480 16,
  .rd 151496 16,
  .rd 151512 16,
  .rd 151528 16,
  .rd 151544 16,
  .rd 151560 16,
  .rd 151576 16,
  .rd 151592 16,
  .rd 151608 16,
  .rd 151624 16,
  .rd 151640 16,
  .rd 151656 16,
  .rd 151672 16,
  .rd 151688 16,
  .rd 151704 16,
  .rd 151720 16,
  .rd 151736 16,
  .rd 151752 16,
  .rd 151768 16,
  .rd 151784 16,
  .rd 151800 16,
  .rd 151816 16,
  .rd 151832 16,
  .rd 151848 16,
  .rd 151864 16,
  .rd 151880 16,
  .rd 151896 16,
  .rd 151912 16,
  .rd 151928 16,
  .rd 151944 16,
  .rd 151960 16,
  .rd 151976 16,
  .rd 151992 16,
  .rd 152008 16,
  .rd 152024 16,
  .rd 152040 16,
  .rd 152056 16,
  .rd 152072 16,
  .rd 152088 16,
  .rd 152104 16,
  .rd 152120 16,
  .rd 152136 16,
  .rd 152152 16,
  .rd 152168 16,
  .rd 152184 16,
  .rd 152200 16,
  .rd 152216 16,
  .rd 152232 16,
  .rd 152248 16,
  .rd 152264 16,
  .rd 152280 16,
  .rd 152296 16,
  .rd 152312 16,
  .rd 152328 16,
  .rd 152344 16,
  .rd 152360 16,
  .rd 152376 16,
  .rd 152392 16,
  .rd 152408 16,
  .rd 152424 16,
  .rd 152440 16,
  .rd 152456 16,
  .rd 152472 16,
  .rd 152488 16,
  .rd 152504 16,
  .rd 152520 16,
  .rd 152536 16,
  .rd 152552 16,
  .rd 152568 16,
  .rd 152584 16,
  .rd 152600 16,
  .rd 152616 16,
  .rd 152632 16,
  .rd 152648 16,
  .rd 152664 16,
  .rd 152680 16,
  .rd 152696 16,
  .rd 152712 16,
  .rd 152728 16,
  .rd 152744 16,
  .rd 152760 16,
  .rd 152776 16,
  .rd 152792 16,
  .rd 152808 16,
  .rd 152824 16,
  .rd 152840 16,
  .rd 152856 16,
  .rd 152872 16,
  .rd 152888 16,
  .rd 152904 16,
  .rd 152920 16,
  .rd 152936 16,
  .rd 152952 16,
  .rd 152968 16,
  .rd 152984 16,
  .rd 153000 16,
  .rd 153016 16,
  .rd 153032 16,
  .rd 153048 16,
  .rd 153064 16,
  .rd 153080 16,
  .rd 153096 16,
  .rd 153112 16,
  .rd 153128 16,
  .rd 153144 16,
  .rd 153160 16,
  .rd 153176 16,
  .rd 153192 16,
  .rd 153208 16,
  .rd 153224 16,
  .rd 153240 16,
  .rd 153256 16,
  .rd 153272 16,
  .rd 153288 16,
  .rd 153304 16,
  .rd 153320 16,
  .rd 153336 16,
  .rd 153352 16,
  .rd 153368 16,
  .rd 153384 16,
  .rd 153400 16,
  .rd 153416 16,
  .rd 153432 16,
  .rd 153448 16,
  .rd 153464 16,
  .rd 153480 16,
  .rd 153496 16,
  .rd 153512 16,
  .rd 153528 16,
  .rd 153544 16,
  .rd 153560 16,
  .rd 153576 16,
  .rd 153592 16,
  .rd 153608 16,
  .rd 153624 16,
  .rd 153640 16,
  .rd 153656 16,
  .rd 153672 16,
  .rd 153688 16,
  .rd 153704 16,
  .rd 153720 16,
  .rd 153736 16,
  .rd 153752 16,
  .rd 153768 16,
  .rd 153784 16,
  .rd 153800 16,
  .rd 153816 16,
  .rd 153832 16,
  .rd 153848 16,
  .rd 153864 16,
  .rd 153880 16,
  .rd 153896 16,
  .rd 153912 16,
  .rd 153928 16,
  .rd 153944 16,
  .rd 153960 16,
  .rd 153976 16,
  .rd 153992 16,
  .rd 154008 16,
  .rd 154024 16,
  .rd 154040 16,
  .rd 154056 16,
  .rd 154072 16,
  .rd 154088 16,
  .rd 154104 16,
  .rd 154120 16,
  .rd 154136 16,
  .rd 154152 16,
  .rd 154168 16,
  .rd 154184 16,
  .rd 154200 16,
  .rd 154216 16,
  .rd 154232 16,
  .rd 154248 16,
  .rd 154264 16,
  .rd 154280 16,
  .rd 154296 16,
  .smp 1031,
  .rd 154312 8,
  .smp 1032,
  .smp 1033,
  .smp 1034,
  .smp 1035,
  .smp 1036,
  .opn,
  .rd 174736 16,
  .rd 174752 16,
  .rd 174768 8,
  .smp 1037,
  .rd 174776 16,
  .rd 174792 16,
  .rd 174808 8,
  .smp 1038,
  .rd 174816 16,
  .rd 174832 16,
  .rd 174848 8,
  .smp 1039,
  .rd 174856 16,
  .rd 174872 16,
  .rd 174888 8,
  .smp 1040,
  .rd 174896 16,
  .rd 174912 16,
  .rd 174928 8,
  .smp 1041,
  .rd 174936 16,
  .rd 174952 16,
  .rd 174968 8,
  .smp 1042,
  .rd 174976 16,
  .rd 174992 16,
  .rd 175008 8,
  .smp 1043,
  .rd 175016 16,
  .rd 175032 16,
  .rd 175048 8,
  .smp 1044,
  .rd 175056 16,
  .rd 175072 16,
  .rd 175088 8,
  .smp 1045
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
  -- F-p2: the lookups by one walk each (`Multiproof.Walk.flatMap_getD_walk`, `all_getD_walk`).
  rw [ht, hr, Multiproof.Walk.flatMap_getD_walk fillSources default (fun r : ℕ × ℕ => r.1 - 5077)
      (fun s r => cpOf s r.2) reqs,
    Multiproof.Walk.all_getD_walk fillSources default (fun r : ℕ × ℕ => r.1 - 5077)
      (fun s _ => srcOKAt pz6 (nCh6 P17) s) reqs, nCh6_P17, opsOf_P17]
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
