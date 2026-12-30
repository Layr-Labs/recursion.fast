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
  .rd 62424 8,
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
  .rd 62432 16,
  .rd 62448 8,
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
  .rd 116744 16,
  .rd 116760 16,
  .rd 116776 16,
  .rd 116792 16,
  .rd 116808 8,
  .smp 992,
  .smp 993,
  .rd 116816 16,
  .rd 116832 16,
  .rd 116848 16,
  .rd 116864 16,
  .rd 116880 8,
  .smp 994,
  .smp 995,
  .rd 116888 16,
  .rd 116904 16,
  .rd 116920 16,
  .rd 116936 16,
  .rd 116952 8,
  .smp 996,
  .smp 997,
  .rd 116960 16,
  .rd 116976 16,
  .rd 116992 16,
  .rd 117008 16,
  .rd 117024 8,
  .smp 998,
  .smp 999,
  .rd 117032 16,
  .rd 117048 16,
  .rd 117064 16,
  .rd 117080 16,
  .smp 1000,
  .cap,
  .smp 1001,
  .rd 118120 8,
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
  .rd 118128 16,
  .rd 118144 8,
  .smp 1015,
  .smp 1016,
  .smp 1017,
  .smp 1018,
  .smp 1019,
  .smp 1020,
  .smp 1021,
  .smp 1022,
  .opn,
  .rd 149736 16,
  .rd 149752 16,
  .rd 149768 16,
  .rd 149784 16,
  .rd 149800 8,
  .smp 1023,
  .smp 1024,
  .rd 149808 16,
  .rd 149824 16,
  .rd 149840 16,
  .rd 149856 16,
  .rd 149872 8,
  .smp 1025,
  .smp 1026,
  .rd 149880 16,
  .rd 149896 16,
  .rd 149912 16,
  .rd 149928 16,
  .rd 149944 8,
  .smp 1027,
  .smp 1028,
  .rd 149952 16,
  .rd 149968 16,
  .rd 149984 16,
  .rd 150000 16,
  .rd 150016 8,
  .smp 1029,
  .smp 1030,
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
  .rd 154312 16,
  .rd 154328 16,
  .rd 154344 16,
  .rd 154360 16,
  .rd 154376 16,
  .rd 154392 16,
  .rd 154408 16,
  .rd 154424 16,
  .rd 154440 16,
  .rd 154456 16,
  .rd 154472 16,
  .rd 154488 16,
  .rd 154504 16,
  .rd 154520 16,
  .rd 154536 16,
  .rd 154552 16,
  .rd 154568 16,
  .rd 154584 16,
  .rd 154600 16,
  .rd 154616 16,
  .rd 154632 16,
  .rd 154648 16,
  .rd 154664 16,
  .rd 154680 16,
  .rd 154696 16,
  .rd 154712 16,
  .rd 154728 16,
  .rd 154744 16,
  .rd 154760 16,
  .rd 154776 16,
  .rd 154792 16,
  .rd 154808 16,
  .rd 154824 16,
  .rd 154840 16,
  .rd 154856 16,
  .rd 154872 16,
  .rd 154888 16,
  .rd 154904 16,
  .rd 154920 16,
  .rd 154936 16,
  .rd 154952 16,
  .rd 154968 16,
  .rd 154984 16,
  .rd 155000 16,
  .rd 155016 16,
  .rd 155032 16,
  .rd 155048 16,
  .rd 155064 16,
  .rd 155080 16,
  .rd 155096 16,
  .rd 155112 16,
  .rd 155128 16,
  .rd 155144 16,
  .rd 155160 16,
  .rd 155176 16,
  .rd 155192 16,
  .rd 155208 16,
  .rd 155224 16,
  .rd 155240 16,
  .rd 155256 16,
  .rd 155272 16,
  .rd 155288 16,
  .rd 155304 16,
  .rd 155320 16,
  .rd 155336 16,
  .rd 155352 16,
  .rd 155368 16,
  .rd 155384 16,
  .rd 155400 16,
  .rd 155416 16,
  .rd 155432 16,
  .rd 155448 16,
  .rd 155464 16,
  .rd 155480 16,
  .rd 155496 16,
  .rd 155512 16,
  .rd 155528 16,
  .rd 155544 16,
  .rd 155560 16,
  .rd 155576 16,
  .rd 155592 16,
  .rd 155608 16,
  .rd 155624 16,
  .rd 155640 16,
  .rd 155656 16,
  .rd 155672 16,
  .rd 155688 16,
  .rd 155704 16,
  .rd 155720 16,
  .rd 155736 16,
  .rd 155752 16,
  .rd 155768 16,
  .rd 155784 16,
  .rd 155800 16,
  .rd 155816 16,
  .rd 155832 16,
  .rd 155848 16,
  .rd 155864 16,
  .rd 155880 16,
  .rd 155896 16,
  .rd 155912 16,
  .rd 155928 16,
  .rd 155944 16,
  .rd 155960 16,
  .rd 155976 16,
  .rd 155992 16,
  .rd 156008 16,
  .rd 156024 16,
  .rd 156040 16,
  .rd 156056 16,
  .rd 156072 16,
  .rd 156088 16,
  .rd 156104 16,
  .rd 156120 16,
  .rd 156136 16,
  .rd 156152 16,
  .rd 156168 16,
  .rd 156184 16,
  .rd 156200 16,
  .rd 156216 16,
  .rd 156232 16,
  .rd 156248 16,
  .rd 156264 16,
  .rd 156280 16,
  .rd 156296 16,
  .rd 156312 16,
  .rd 156328 16,
  .rd 156344 16,
  .rd 156360 16,
  .rd 156376 16,
  .rd 156392 16,
  .rd 156408 16,
  .rd 156424 16,
  .rd 156440 16,
  .rd 156456 16,
  .rd 156472 16,
  .rd 156488 16,
  .rd 156504 16,
  .rd 156520 16,
  .rd 156536 16,
  .rd 156552 16,
  .rd 156568 16,
  .rd 156584 16,
  .rd 156600 16,
  .rd 156616 16,
  .rd 156632 16,
  .rd 156648 16,
  .rd 156664 16,
  .rd 156680 16,
  .rd 156696 16,
  .rd 156712 16,
  .rd 156728 16,
  .rd 156744 16,
  .rd 156760 16,
  .rd 156776 16,
  .rd 156792 16,
  .rd 156808 16,
  .rd 156824 16,
  .rd 156840 16,
  .rd 156856 16,
  .rd 156872 16,
  .rd 156888 16,
  .rd 156904 16,
  .rd 156920 16,
  .rd 156936 16,
  .rd 156952 16,
  .rd 156968 16,
  .rd 156984 16,
  .rd 157000 16,
  .rd 157016 16,
  .rd 157032 16,
  .rd 157048 16,
  .rd 157064 16,
  .rd 157080 16,
  .rd 157096 16,
  .rd 157112 16,
  .rd 157128 16,
  .rd 157144 16,
  .rd 157160 16,
  .rd 157176 16,
  .rd 157192 16,
  .rd 157208 16,
  .rd 157224 16,
  .rd 157240 16,
  .rd 157256 16,
  .rd 157272 16,
  .rd 157288 16,
  .rd 157304 16,
  .rd 157320 16,
  .rd 157336 16,
  .rd 157352 16,
  .rd 157368 16,
  .rd 157384 16,
  .rd 157400 16,
  .rd 157416 16,
  .rd 157432 16,
  .rd 157448 16,
  .rd 157464 16,
  .rd 157480 16,
  .rd 157496 16,
  .rd 157512 16,
  .rd 157528 16,
  .rd 157544 16,
  .rd 157560 16,
  .rd 157576 16,
  .rd 157592 16,
  .rd 157608 16,
  .rd 157624 16,
  .rd 157640 16,
  .rd 157656 16,
  .rd 157672 16,
  .rd 157688 16,
  .rd 157704 16,
  .rd 157720 16,
  .rd 157736 16,
  .rd 157752 16,
  .rd 157768 16,
  .rd 157784 16,
  .rd 157800 16,
  .rd 157816 16,
  .rd 157832 16,
  .rd 157848 16,
  .rd 157864 16,
  .rd 157880 16,
  .rd 157896 16,
  .rd 157912 16,
  .rd 157928 16,
  .rd 157944 16,
  .rd 157960 16,
  .rd 157976 16,
  .rd 157992 16,
  .rd 158008 16,
  .rd 158024 16,
  .rd 158040 16,
  .rd 158056 16,
  .rd 158072 16,
  .rd 158088 16,
  .rd 158104 16,
  .rd 158120 16,
  .rd 158136 16,
  .rd 158152 16,
  .rd 158168 16,
  .rd 158184 16,
  .rd 158200 16,
  .rd 158216 16,
  .rd 158232 16,
  .rd 158248 16,
  .rd 158264 16,
  .smp 1031,
  .rd 158280 8,
  .smp 1032,
  .smp 1033,
  .smp 1034,
  .smp 1035,
  .smp 1036,
  .opn,
  .rd 177488 16,
  .rd 177504 16,
  .rd 177520 8,
  .smp 1037,
  .rd 177528 16,
  .rd 177544 16,
  .rd 177560 8,
  .smp 1038,
  .rd 177568 16,
  .rd 177584 16,
  .rd 177600 8,
  .smp 1039,
  .rd 177608 16,
  .rd 177624 16,
  .rd 177640 8,
  .smp 1040,
  .rd 177648 16,
  .rd 177664 16,
  .rd 177680 8,
  .smp 1041,
  .rd 177688 16,
  .rd 177704 16,
  .rd 177720 8,
  .smp 1042,
  .rd 177728 16,
  .rd 177744 16,
  .rd 177760 8,
  .smp 1043,
  .rd 177768 16,
  .rd 177784 16,
  .rd 177800 8,
  .smp 1044,
  .rd 177808 16,
  .rd 177824 16,
  .rd 177840 8,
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
  -- The lookups by one walk each (`Multiproof.Walk.flatMap_getD_walk`, `all_getD_walk`).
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
