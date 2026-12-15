-- Projection and physical gate correspondence for H19.
import R16Deck
import R15Pairs

set_option autoImplicit false
set_option maxRecDepth 8200
set_option maxHeartbeats 230000
namespace Lvm6.H19
open LeanVM.Parameters Lvm Lvm.E2V R13 R13.Packing Finset

theorem suffixMA (v : List E2) (k : ℕ) {f : List E2 → E2} (hf : ∀ n, IsMA n f) :
    IsMA k (fun x ↦ f (x ++ v)) := by
  induction k generalizing f with
  | zero => trivial
  | succ k ih =>
    refine ⟨fun t x hx => ?_, ih (fun n => (hf (n+1)).2.1), ih (fun n => (hf (n+1)).2.2)⟩
    exact (hf (k+v.length+1)).1 t (x++v) (by simp [hx])

theorem tileMA (u : Tile) {f : List E2 → E2} (hf : ∀ n, IsMA n f) (n : ℕ) :
    IsMA n (fun x ↦ tileWeight f x u) := by
  have hm := suffixMA (bitsF (u.src / width u) (24-u.logWidth)) u.logWidth hf
  by_cases h : u.logWidth ≤ n
  · have ht := IsMA.mul_split (isMA_eqAtF (n-u.logWidth) (u.dst/width u)) _ hm
    rwa [Nat.add_sub_of_le h] at ht
  · exact (suffixMA (bitsF (u.src / width u) (24-u.logWidth)) n hf).congr fun x hx => by
      have hh : x.length ≤ u.logWidth := by omega
      simp [tileWeight,List.take_of_length_le hh,List.drop_eq_nil_of_le hh,Lvm.E2V.eqAtF]

theorem cutMA {c : StackClaim6} (hf : ∀ n, IsMA n c.1) (n : ℕ) : IsMA n (cut c).1 := by
  change IsMA n (weight c.1)
  unfold weight
  generalize tiles = us
  induction us with
  | nil => exact isMA_const 0 n
  | cons u us ih => exact (tileMA u hf n).add ih

def Moves (k a b : ℕ) : Prop :=
  k ≤ 24 ∧ a < 2^(24-k) ∧ b < 2^(24-k) ∧
  ∀ i < 2^k, forward (2^k*a+i) = some (2^k*b+i)

def chunk (k a : ℕ) (f : List E2 → E2) (x : List E2) : E2 :=
  eqAtF (x.drop k) a * f (x.take k)

theorem chunkMA (k a : ℕ) {f : List E2 → E2} (hf : ∀ n, IsMA n f) (n : ℕ) :
    IsMA n (chunk k a f) := by
  by_cases h : k ≤ n
  · have ht := IsMA.mul_split (isMA_eqAtF (n-k) a) k (hf k)
    rw [Nat.add_sub_of_le h] at ht
    exact ht.congr fun x _ => mul_comm _ _
  · exact (hf n).congr fun x hx => by
      have hh : x.length ≤ k := by omega
      simp [chunk,List.take_of_length_le hh,List.drop_eq_nil_of_le hh,Lvm.E2V.eqAtF]

private theorem bitsF_mod : ∀ (z m : ℕ), (bitsF (z % 2 ^ m) m : List E2) = bitsF z m
  | _, 0 => rfl
  | z, m + 1 => by
    rw [bitsF, bitsF, pow_succ, mul_comm (2 ^ m) 2, Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self,
      bitsF_mod (z / 2) m]

theorem chunkCube {k a i : ℕ} (hk : k ≤ 24) (ha : a < 2^(24-k)) (hi : i < 2^24)
    (f : List E2 → E2) :
    chunk k a f (boolPt 24 i) = if a = i / 2^k then f (bitsF (i % 2^k) k) else 0 := by
  have hi' : i / 2^k < 2^(24-k) := Nat.div_lt_of_lt_mul (by
    rw [← pow_add, Nat.add_sub_of_le hk]; exact hi)
  rw [chunk,Ty.boolPt_eq_bitsF,Mb.bitsF_take _ _ _ hk,Mb.bitsF_drop _ _ _ hk,
    eqAtF_bitsF_lt hi' ha,bitsF_mod]
  split <;> simp

theorem transport {k a b : ℕ} (ht : Moves k a b) {f : List E2 → E2}
    (hf : ∀ n, IsMA n f) (x : List E2) (hx : x.length = 24) :
    weight (chunk k a f) x = chunk k b f x := by
  obtain ⟨hk,ha,hb,move⟩ := ht
  rw [show weight (chunk k a f) x = _ from
    cut_eval (chunk k a f,0) (chunkMA k a hf 24).multiaffine x hx, (chunkMA k b hf 24).sum_eq x hx]
  dsimp only [physical]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine congrArg (· * eqPt (boolPt 24 i) x) ?_
  rw [chunkCube hk hb i.isLt]
  by_cases hit : b = i.val / 2^k
  · have h := (inverse _ _).mp (move (i.val % 2^k) (Nat.mod_lt _ (by positivity)))
    have hi := (range_forward _ _ ((inverse _ _).mpr h)).1
    rw [hit, Nat.div_add_mod] at h
    simp only [project,h,chunkCube hk ha hi,if_pos hit]
    rw [Nat.mul_add_mod, Nat.mod_mod, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity)),Nat.add_zero,if_pos rfl]
  · rw [if_neg hit,project]
    cases hbi : backward i with
    | none => rfl
    | some j =>
      have h := (inverse _ _).mpr hbi
      dsimp only
      rw [chunkCube hk ha (range_forward _ _ h).1,if_neg]
      intro hj
      have he := move (j % 2^k) (Nat.mod_lt _ (by positivity))
      rw [hj,Nat.div_add_mod,h] at he
      have hi := congrArg (· / 2^k) (Option.some.inj he)
      rw [Nat.mul_add_div (by positivity), Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity)),Nat.add_zero] at hi
      exact hit hi.symm

#print axioms transport
#print axioms cutMA
end Lvm6.H19

namespace Lvm6.H19
open LeanVM.Parameters Lvm Lvm.E2V R13 R13.Packing Finset Lvm6.Node.R14
open Lvm.Q2 Lvm.Har Lvm.Loop Lvm.Loop.Build

def Projects (f g : List E2 → E2) : Prop := ∀ x : List E2, x.length = 24 → weight f x = g x

theorem wcongr {f g : List E2 → E2} (h : ∀ p : List E2, p.length = 24 → f p = g p)
    (x : List E2) (hx : x.length = 24) : weight f x = weight g x := by
  change total fieldOps tiles (tileWeight f x) = total fieldOps tiles (tileWeight g x)
  apply tiles_congr
  intro t ht
  unfold tileWeight
  rw [h _ (by simp only [List.length_append,List.length_take,hx,bitsF_length]; omega)]

theorem Projects.congr {f g f' g' : List E2 → E2} (t : Projects f g)
    (hl : ∀ x : List E2, x.length = 24 → f' x = f x)
    (hr : ∀ x : List E2, x.length = 24 → g' x = g x) : Projects f' g' :=
  fun x hx => (wcongr hl x hx).trans ((t x hx).trans (hr x hx).symm)

theorem Projects.scaled {f g : List E2 → E2} (t : Projects f g) (a : E2) :
    Projects (fun x => a * f x) (fun x => a * g x) := by
  intro x hx
  beta_reduce
  rw [← t x hx]
  unfold weight
  generalize tiles = us
  induction us with
  | nil => exact (mul_zero _).symm
  | cons u l ih => rw [List.foldr_cons, List.foldr_cons, ih, mul_add]; simp only [tileWeight,mul_assoc]

theorem Projects.added {f g f' g' : List E2 → E2} (t : Projects f g) (t' : Projects f' g') :
    Projects (fun x => f x + f' x) (fun x => g x + g' x) := by
  intro x hx
  beta_reduce
  rw [← t x hx,← t' x hx]
  unfold weight
  generalize tiles = us
  induction us with
  | nil => change (0 : E2) = 0 + 0; exact (add_zero (0 : E2)).symm
  | cons u l ih =>
    rw [List.foldr_cons,List.foldr_cons,List.foldr_cons,ih]
    simp only [tileWeight,add_mul]
    exact add_add_add_comm _ _ _ _

theorem Projects.zero : Projects (fun _ => 0) (fun _ => 0) := by
  intro p _
  unfold weight
  generalize tiles = us
  induction us with
  | nil => rfl
  | cons u us ih => rw [List.foldr_cons,ih]; simp [tileWeight]

theorem projectSum {α : Type} {s : Finset α} {f g : List E2 → α → E2}
    (h : ∀ i ∈ s, Projects (fun x => f x i) (fun x => g x i)) :
    Projects (fun x => ∑ i ∈ s, f x i) (fun x => ∑ i ∈ s, g x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Projects.zero
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (by simp)).added (ih (fun i hi => h i (mem_insert_of_mem hi)))

theorem projectList {α : Type} {s : List α} {f g : List E2 → α → E2}
    (h : ∀ i ∈ s, Projects (fun x => f x i) (fun x => g x i)) :
    Projects (fun x => (s.map (f x)).sum) (fun x => (s.map (g x)).sum) := by
  induction s with
  | nil => exact Projects.zero
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (h a List.mem_cons_self).added (ih (fun i hi => h i (List.mem_cons_of_mem _ hi)))

theorem eqChunk {k : ℕ} {r : List E2} (h : r.length = k) (a : ℕ) (x : List E2)
    (hx : x.length = 24) :
    eqPt (r ++ bitsF a (24-k)) x = chunk k a (eqPt r) x := by
  rw [QC.eqPt_append,h,QC.eqPt_comm (bitsF a _), QC.eqPt_bitsF,
    List.take_of_length_le (show (x.drop k).length ≤ 24-k by simp [hx]),chunk,mul_comm]

theorem projectBits {k a b : ℕ} (t : Moves k a b) {r : List E2} (hr : r.length = k) :
    Projects (eqPt (r ++ bitsF a (24-k))) (eqPt (r ++ bitsF b (24-k))) :=
  Projects.congr (transport t (isMA_eqPt r)) (eqChunk hr _) (eqChunk hr _)

theorem at_cut {P : Mem → Prop} {q r : StackClaim6} {G : List C2 → Cell → BM C2}
    (h : QC.ClaimAt P r G) (t : Projects q.1 r.1) : Ladder.At24 P (cut q) G := by
  intro c M hM x gate hg hx
  refine hsA_mono (h c M hM x gate hg) fun o ho => ?_
  exact ho.trans (t _ (by rw [List.length_map,hx])).symm

theorem at_plain {P : Mem → Prop} {q : StackClaim6} {G : List C2 → Cell → BM C2}
    (h : QC.ClaimAt P q G) : Ladder.At24 P q G := fun c M hm x gate hg _ => h c M hm x gate hg

theorem in_tile {k a b : ℕ} (u : Tile) (hu : u ∈ tiles) (m : ℕ)
    (he : 2^k*a = u.src+m) (he' : 2^k*b = u.dst+m) (hw : m+2^k ≤ width u) :
    Moves k a b := by
  have hal := (alignment _ hu).2.2
  have hk : k ≤ 24 := by
    by_contra! h
    have h' : (2:ℕ)^25 ≤ 2^k := Nat.pow_le_pow_right (by decide) h
    omega
  have hbd (i : ℕ) (hi : 2^k*i+2^k ≤ 2^24) : i < 2^(24-k) := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2^k)
    rw [← pow_add,Nat.add_sub_of_le hk]
    have hp : 0 < (2:ℕ)^k := by positivity
    omega
  refine ⟨hk,hbd _ (by omega),hbd _ (by omega),fun i hi => ?_⟩
  exact (pick_iff _ _ _ _ _ src_disjoint).mpr ⟨u,hu,m+i,by omega,by omega,by omega⟩

theorem msgMove {i : ℕ} (hi : i < 131072) :
    Moves 0 (i + 2^18*14) (i + 2^17*9) := by
  refine in_tile ⟨3670016,1179648,17⟩ (by simp [tiles]) i ?_ ?_ ?_ <;>
    norm_num [width] <;> omega

theorem projectM (lam r : List E2) :
    Projects (fun pt => ∑ i ∈ range 17 ×ˢ range 7168, Lvm.E2V.eqAtF lam i.1 * Lvm.E2V.eqAtF r i.2 *
      eqPt (bitsF (17*i.2+i.1+2^18*14) 24) pt)
      (fun pt => ∑ i ∈ range 17 ×ˢ range 7168, Lvm.E2V.eqAtF lam i.1 * Lvm.E2V.eqAtF r i.2 *
      eqPt (bitsF (17*i.2+i.1+2^17*9) 24) pt) := by
  refine projectSum (s := range 17 ×ˢ range 7168) ?_
  intro i hi
  simp only [mem_product,mem_range] at hi
  exact (projectBits (msgMove (i := 17*i.2+i.1) (by omega)) (r := []) rfl).scaled _

#print axioms projectM
end Lvm6.H19

namespace Lvm6.H19
open LeanVM.Parameters Lvm Lvm.E2V R13 R13.Packing Finset Lvm6.Node.R14

def Supported (f : List E2 → E2) (lo hi : ℕ) : Prop :=
  ∀ i < 2^24, (i < lo ∨ hi ≤ i) → f (boolPt 24 i) = 0

def hits (lo hi : ℕ) (u : Tile) := decide (lo < u.src + width u ∧ u.src < hi)

theorem suppressed {lo hi : ℕ} {c : StackClaim6} (hc : c.Multiaffine 24)
    (hh : Supported c.1 lo hi) (x : List E2) (hx : x.length = 24) (u : Tile) (hu : u ∈ tiles)
    (hm : hits lo hi u = false) : tileWeight c.1 x u = 0 := by
  have hw : u.logWidth ≤ 24 ∧ u.src / width u < 2^(24-u.logWidth) :=
    (show ∀ t ∈ tiles, t.logWidth ≤ 24 ∧ t.src / width t < 2^(24-t.logWidth) by decide) u hu
  have hd : 2^u.logWidth * (u.src / width u) = u.src :=
    Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (alignment u hu).1)
  have ht : (x.take u.logWidth).length = u.logWidth := by rw [List.length_take,hx,min_eq_left hw.1]
  rw [tileWeight,at_block hw.1 hw.2 c hc _ ht,hd]
  refine mul_eq_zero_of_left (sum_eq_zero fun i hi' => ?_) _
  have hiu : i < width u := mem_range.mp hi'
  have hal := (alignment u hu).2.2.1
  simp only [hits,decide_eq_false_iff_not] at hm
  exact mul_eq_zero_of_left (hh _ (by omega) (by omega)) _

theorem doubleTile {lo hi a b k d e l : ℕ} (c : StackClaim6) (hc : c.Multiaffine 24)
    (hh : Supported c.1 lo hi)
    (ht : tiles.filter (hits lo hi) = [⟨a,b,k⟩,⟨d,e,l⟩]) :
    Projects c.1 (pairWeight c a b k d e l).1 := by
  intro x hx
  change total fieldOps tiles (tileWeight c.1 x) = _
  have aux (us : List Tile) (hus : ∀ u ∈ us, u ∈ tiles) :
      total fieldOps us (tileWeight c.1 x) =
      total fieldOps (us.filter (hits lo hi)) (tileWeight c.1 x) := by
    induction us with
    | nil => rfl
    | cons u us ih =>
      specialize ih (fun t h => hus t (List.mem_cons_of_mem _ h))
      cases hm : hits lo hi u with
      | false =>
        rw [List.filter_cons_of_neg (by simp [hm])]
        change tileWeight c.1 x u + _ = _
        rw [suppressed hc hh x hx _ (hus _ List.mem_cons_self) hm,zero_add]
        exact ih
      | true =>
        rw [List.filter_cons_of_pos hm]
        exact congrArg (tileWeight c.1 x u + ·) ih
  rw [aux _ (fun _ h => h),ht]
  change tileWeight c.1 x ⟨a,b,k⟩ + (tileWeight c.1 x ⟨d,e,l⟩ + 0) = _
  rw [add_zero]
  rfl

theorem laneSupport {k N t : ℕ} (hk : k ≤ 24) (ht : t+N ≤ 2^(24-k)) (lam p : List E2) (hp : p.length = k)
    (v : E2) : Supported (laneSum14 lam p N t (24-k) v).1 (2^k*t) (2^k*(t+N)) := by
  intro i hi ho
  dsimp only [laneSum14]
  refine sum_eq_zero fun j hj => ?_
  have hj' := mem_range.mp hj
  have hz : t+j ≠ i / 2^k := by
    intro he
    have hl := Nat.mul_le_mul_left (2^k) (show t ≤ i / 2^k by omega)
    have hu := Nat.mul_le_mul_left (2^k) (show i / 2^k + 1 ≤ t+N by omega)
    rw [Nat.mul_add, Nat.mul_one] at hu
    have he' := Nat.div_add_mod i (2^k)
    have hr := Nat.mod_lt i (by positivity : 0 < (2:ℕ)^k)
    omega
  rw [eqChunk hp _ _ (by simp [boolPt]),chunkCube hk (by omega) hi,if_neg hz,mul_zero]

theorem laneMA (k t N : ℕ) (lam p : List E2) (v : E2) :
    StackClaim6.Multiaffine 24 (laneSum14 lam p N t k v) := by
  apply IsMA.multiaffine
  dsimp only [laneSum14]
  exact isMA_finsetSum _ _ fun _ _ => (isMA_eqPt _ _).smul _

theorem projectY (lam p : List E2) (hp : p.length = 13) (v : E2) :
    let c := laneSum14 lam p 25 (15*32) 11 v
    Projects c.1 (pairWeight c (30*H14) (11*H14) 17 (31*H14) (13*H14) 17).1 := by
  exact doubleTile _ (laneMA _ _ _ _ _ _) (laneSupport (N := 25) (t := 15*32)
    (by decide) (by decide) lam p hp v) rfl

theorem projectX (lam p : List E2) (hp : p.length = 13) (v : E2) :
    let c := laneSum14 lam (p.take 10) 17 (17*2^8) 14 v
    Projects c.1 (pairWeight c (34*H14) (15*H14+16384) 14 (34*H14+16384) (15*H14+32768) 10).1 := by
  have h : (p.take 10).length = 10 := by simp [hp]
  exact doubleTile _ (laneMA _ _ _ _ _ _) (laneSupport (N := 17) (t := 17*2^8)
    (by decide) (by decide) lam _ h v) rfl

theorem projectRelay (rr : List E2) (v : E2) :
    let c := Ty.recClaimG 18 recOff24 (Mb.BClaimG.point ⟨18,0⟩ rr v).onStack
    Projects c.1 (pairWeight c (28*H14) (9*H14) 17 (29*H14) (15*H14) 11).1 := by
  intro c
  refine doubleTile (lo := 28*H14) (hi := 30*H14) c
    ((isMA_above _ (isMA_above _ (isMA_eqEvalF rr)) 24).multiaffine) ?_ rfl
  intro i hi ho
  have hz : 14 ≠ i / 2^18 := by unfold H14 at ho; omega
  dsimp only [c,Ty.recClaimG]
  rw [Mb.eqAboveG_eq]
  change chunk 18 14 (Mb.BClaimG.point ⟨18,0⟩ rr v).onStack.1 (boolPt 24 i) = _
  rw [chunkCube (by decide) (by decide) hi,if_neg hz]

#print axioms projectY
#print axioms projectX
#print axioms projectRelay
end Lvm6.H19
