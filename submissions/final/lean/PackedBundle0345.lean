import PackedBundle0341
import PackedBundle0344
import PackedBundle0339
import PackedBundle0343
import PackedBundle0338
import Batteries.Tactic.OpenPrivate

section ScopePackedBEEPSequence



namespace Packed674.BEEP
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm6 Lvm6.UnifiedPot Lvm6.Balanced Adaptive Adaptive.DensePruning
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir LeanVM.Parameters Finset
open Machine Machine.Future
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 900000

structure Segment (n : Nat) where
  query : ByteArray
  draw : Draw n

namespace Segment
variable {n : Nat}

def fields (s : Segment n) : Fin n → E2 := fun i => Wire.fieldOf (s.draw i)

def Observed (s : Segment (n+1)) (L : Log) (price : Nat) : Prop :=
  Recorded L s.query s.draw ∧ Wire.ticket (s.draw 0) < Wire.fee price

def Assigned (s : Segment (n+1)) (L : Log) (p : Plan) (price : Nat)
    (bad : Finset (Fin (n+1) → E2)) : Prop :=
  ∀ pre tail, L = (pre ++ [(s.query,s.draw 0)]) ++ tail →
    pre ≠ [] ∧ p.issue pre s.query = vector (fieldEvent price bad)

theorem clear {s : Segment (n+1)} {p : Plan} {L : Log} {price : Nat}
    {bad : Finset (Fin (n+1) → E2)} (h : s.Observed L price)
    (clean : ¬FullBad L) (live : (book p L).failed = false) (e : s.Assigned L p price bad) :
    s.fields ∉ bad := by
  obtain ⟨recorded,paid⟩ := h
  have seen := recorded
  rw [Recorded] at seen
  obtain ⟨pre,tail,eq⟩ := List.append_of_mem seen.1
  rw [show (s.query,s.draw 0)::tail = [(s.query,s.draw 0)] ++ tail from rfl,← List.append_assoc] at eq
  obtain ⟨ne,issue⟩ := e _ _ eq
  rw [eq] at clean live recorded
  exact fields_escape ne clean live issue recorded paid

end Segment

-- The recorded challenges are separated from the four coefficients and
-- the live check advice, which must be fixed before looking at a draw.
structure Round (n : Nat) where
  data : RoundData
  segment : Segment (n+2)
  a : FE2
  b : FE2
  pair : (a.toE2,b.toE2) = (segment.fields 0,segment.fields 1)

def Round.pairFE {n : Nat} (e : Round n) := (e.a,e.b)
def Round.out {n : Nat} (e : Round n) := advance e.data.cs e.a e.b e.data.advice

def Joined {m n : Nat} (e : Round (1*(m+2))) (e' : Round n) : Prop :=
  ∃ fresh, e'.data.cs = e.out ++ fresh ∧
    ∀ i, readIn fresh (packProbes m 1 (Fin.tail (Fin.tail e.segment.fields)) i)

structure Block where
  seed : Segment 30
  first : Round 4
  second : Round 3
  third : Round 2
  last : Round 0
  probes : ∀ i, readAt first.data (packProbes 3 6 seed.fields i)
  link₀ : Joined (m := 2) first second
  link₁ : Joined (m := 1) second third
  link₂ : Joined (m := 0) third last

def Block.challenges (b : Block) :=
  #[b.first.pairFE,b.second.pairFE,b.third.pairFE,b.last.pairFE]

def Block.Observed (b : Block) (L : Log) (k : Fin 3) : Prop :=
  b.seed.Observed L (Wire.seedPrice (tree k)) ∧
  b.first.segment.Observed L (Wire.priceAt (tree k) 0) ∧
  b.second.segment.Observed L (Wire.priceAt (tree k) 1) ∧
  b.third.segment.Observed L (Wire.priceAt (tree k) 2) ∧
  b.last.segment.Observed L (Wire.priceAt (tree k) 3)

def floor (k : Fin 3) (i : Nat) := agreement k + 3 + i

variable {k : Fin 3} (x : Position k → Word)
abbrev LayerState (m : Nat) := State (univ.image x).card m

def next {m n : Nat} (i : Nat) (s : LayerState x (m+1)) (r : Round n) : LayerState x m :=
  shift (Charts.domain x) (Recovery.degree k) (floor k i) s r.data r.a r.b

def tail₂ (k : Fin 3) : ProbePath 0 9 := .last (cuts k 3)
def tail₁ (k : Fin 3) : ProbePath 1 8 := .step 1 (cuts k 2) (Wire.seedPrice (tree k)) (tail₂ k)
def tail₀ (k : Fin 3) : ProbePath 2 7 := .step 1 (cuts k 1) (Wire.seedPrice (tree k)) (tail₁ k)

def event₀ (s : LayerState x 4) (r : RoundData) :=
  stepWindow (Charts.domain x) (Recovery.degree k) (floor k 0) (cuts k 0) (Wire.seedPrice (tree k))
    (k := 6) (tail₀ k) s r
def event₁ (s : LayerState x 3) (r : RoundData) :=
  stepWindow (Charts.domain x) (Recovery.degree k) (floor k 1) (cuts k 1) (Wire.seedPrice (tree k))
    (k := 7) (tail₁ k) s r
def event₂ (s : LayerState x 2) (r : RoundData) :=
  stepWindow (Charts.domain x) (Recovery.degree k) (floor k 2) (cuts k 2) (Wire.seedPrice (tree k))
    (k := 8) (tail₂ k) s r
def event₃ (s : LayerState x 1) (r : RoundData) :=
  finalWindow (Charts.domain x) (Recovery.degree k) (floor k 3) 9 (cuts k 3) s r

def Assigned (L : Log) (p : Plan) (s : LayerState x 4) (b : Block) : Prop :=
  let t := next x 0 s b.first
  let u := next x 1 t b.second
  let v := next x 2 u b.third
  (∃ events, seedWindow x s.word (floor k 0) ⊆ events ∧
    b.seed.Assigned L p (Wire.seedPrice (tree k)) events) ∧
  b.first.segment.Assigned L p (Wire.priceAt (tree k) 0) (event₀ x s b.first.data) ∧
  b.second.segment.Assigned L p (Wire.priceAt (tree k) 1) (event₁ x t b.second.data) ∧
  b.third.segment.Assigned L p (Wire.priceAt (tree k) 2) (event₂ x u b.third.data) ∧
  b.last.segment.Assigned L p (Wire.priceAt (tree k) 3) (event₃ x v b.last.data)

def endpoint (s : LayerState x 4) (b : Block) : LayerState x 0 :=
  next x 3 (next x 2 (next x 1 (next x 0 s b.first) b.second) b.third) b.last

end
end Packed674.BEEP

end ScopePackedBEEPSequence

section ScopePackedMaskCert


namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced RowFold Adaptive.DensePruning
open Lvm6.Balanced.PackedTable
open scoped NNReal Classical
set_option maxRecDepth 6000

theorem indexed_resources (loadRows : Fin 3 → XIR) (finish : XIR)
    (hi : ∀ i, SafeStage (loadRows i)) (hf : SafeStage finish)
    (ho : ∀ i, hasOut (loadRows i) = false) (hout : ∀ t, outs finish t ≤ outCap)
    (hz : sizeIR (loadRows 0) + sizeIR (loadRows 1) + sizeIR (loadRows 2) + sizeIR finish ≤ 753292)
    (hc : ∀ t, cost (loadRows 0) t + cost (loadRows 1) t + cost (loadRows 2) t + cost finish t ≤
      272981392768776 + 309*t) :
    TerminalOk (indexed loadRows finish) ∧ sizeIR (indexed loadRows finish) ≤ 793000 := by
  refine pipeline_resources (indexedIngest loadRows) finish ?_ hf ?_ hout ?_ ?_
  · intro i
    unfold indexedIngest
    split
    · exact index_safe.seq (hi i)
    · exact hi i
  · intro i
    unfold indexedIngest
    split <;> simp only [hasOut,(index_static 0).2.1,ho,Bool.or_self]
  · have := (index_static 0).1
    simp only [indexedIngest,show (0 : Fin 3) ≠ 2 by decide,show (1 : Fin 3) ≠ 2 by decide,
      ↓reduceIte,sizeIR]
    omega
  · intro t
    have := (index_static t).2.2
    have h := hc t
    simp only [indexedIngest,show (0 : Fin 3) ≠ 2 by decide,show (1 : Fin 3) ≠ 2 by decide,
      ↓reduceIte,cost]
    omega
theorem probe_resources (setup : Fin 3 → XIR) (finish : XIR)
    (hs : ∀ i, SafeStage (setup i)) (ho : ∀ i, hasOut (setup i) = false)
    (hf : SafeStage finish) (hout : ∀ t, outs finish t ≤ outCap)
    (hz : sizeIR (setup 0) + sizeIR (setup 1) + sizeIR (setup 2) + sizeIR finish ≤ 617200)
    (hc : ∀ t, cost (setup 0) t + cost (setup 1) t + cost (setup 2) t +
      cost finish t ≤ 243747595016450 + 309*t) :
    TerminalOk (indexed (ingest setup) finish) ∧ sizeIR (indexed (ingest setup) finish) ≤ 793000 := by
  have h (k : Fin 3) := ingest_static setup k (hs k) (ho k)
  refine indexed_resources _ finish (fun i => (h i).1) hf (fun i => (h i).2.1)
    hout ?_ ?_
  · have a := (h 0).2.2.1
    have b := (h 1).2.2.1
    have c := (h 2).2.2.1
    omega
  · intro t
    have a := (h 0).2.2.2 t
    have b := (h 1).2.2.2 t
    have c := (h 2).2.2.2 t
    specialize hc t
    norm_num [domainSize,Rows.quota,Recovery.quota,terms,Recovery.degree] at a b c
    omega

theorem certificate_of_masks (setup : Fin 3 → XIR) (finish : XIR)
    (hs : ∀ i, SafeStage (setup i)) (ho : ∀ i, hasOut (setup i) = false)
    (hf : SafeStage finish) (hout : ∀ t, outs finish t ≤ outCap)
    (hz : sizeIR (setup 0) + sizeIR (setup 1) + sizeIR (setup 2) + sizeIR finish ≤ 617200)
    (hc : ∀ t, cost (setup 0) t + cost (setup 1) t + cost (setup 2) t +
      cost finish t ≤ 243747595016450 + 309*t)
    (off : Log → Prop)
    (small : ∀ (G : OProg (Digest × Proof)) (n : Nat), (∀ H, (G.queries H).length ≤ n) → n ≤ logCap →
      prob (fun _ L => off L) G [] ≤ (n : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 141)
    (p : Digest → Plans) (sep : ∀ vk u i, Future.Separate (p vk u i))
    (hex : ∀ vk u i L q, (p vk u i).excess L q = 0)
    (recover : ∀ vk, MaskRecovery off (indexed (ingest setup) finish) (p vk) vk) :
    CertificateR XB.declared6B (candidate (indexed (ingest setup) finish)) := by
  obtain ⟨ok,size⟩ := probe_resources setup finish hs ho hf hout hz hc
  exact certificate_of_ks _ ok size fun vk =>
    mask_ks (load_budget small) _ vk (Plans.law (p vk) (sep vk) (hex vk)) (recover vk).extract

end Packed674.Machine

end ScopePackedMaskCert

section ScopePackedMaskOutside

namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm.X Lvm6 Lvm6.UnifiedPot Lvm6.Inner4Ary
open Lvm6.Inner4Ary.Whir4Ext Lvm6.Balanced Lvm6.Balanced.PackedTable Adaptive.DensePruning
open LeanVM.Parameters Polynomial Finset Table LatePoint
open Lvm.T Lvm.Nb Lvm6.CombinedCert
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 600000
set_option linter.constructorNameAsVariable false
attribute [local irreducible] keys PackedTable.projected Table.complete Plans.value

def lossOf (bad : Finset (Assignment keys)) : ℝ≥0 :=
  (bad.card : ℝ≥0) / Fintype.card (Assignment keys)

theorem loss_sum (bad : Finset (Assignment keys)) :
    lossOf bad = (∑ u : Assignment keys, if u ∈ bad then (1:ℝ≥0) else 0) /
      Fintype.card (Assignment keys) := by
  rw [lossOf,← sum_filter]
  simp

theorem plans_outside (p : Plans) (L : Log) (bad : Finset (Assignment keys))
    (h : Plans.value p L + risk L + lossOf bad < 1) :
    ∃ u : Assignment keys, u ∉ bad ∧ (∀ i, (Future.book (p (Table.complete L u) i) L).failed = false) ∧
      ∀ k, ¬ MarkedFamily (coordinates (Table.complete L u) k) ∧
        ¬ Repeats 16 (coordinates (Table.complete L u) k) := by
  rw [loss_sum] at h
  unfold Plans.value risk at h
  by_contra fail
  have pos : (0 : ℝ≥0) < Fintype.card (Assignment keys) := by exact_mod_cast Fintype.card_pos
  rw [← add_div,← add_div,← sum_add_distrib,← sum_add_distrib,div_lt_iff₀ pos,one_mul] at h
  apply (not_le_of_gt h)
  have e : (∑ _ : Assignment keys, (1:ℝ≥0)) = Fintype.card (Assignment keys) := by
    rw [sum_const,card_univ,nsmul_eq_mul,mul_one]
  refine e.ge.trans (sum_le_sum ?_)
  intro u _
  by_cases mem : u ∈ bad
  · rw [ite_eq_left mem]
    exact le_add_self
  rw [ite_eq_right mem,add_zero]
  split
  · exact le_add_self
  next hu =>
    rw [add_zero]
    apply le_of_not_gt
    intro hf
    apply fail
    exact ⟨u,mem,Plans.funds_live p _ _ hf,unmarked_table (PackedTable.projected [] (Table.complete L u)) hu⟩

end
end Packed674.Machine

end ScopePackedMaskOutside

section ScopePackedExtSlice



namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.Balanced LeanVM.Parameters
set_option maxRecDepth 7000
set_option maxHeartbeats 450000

theorem little_slice (pi : Proof) (a b j : Nat) (len : b ≤ pi.size) (bound : a+j+8 ≤ b) :
    Layer.little (pi.extract a b) j 8 = Layer.little pi (a+j) 8 := by
  have inside : j+8 ≤ (pi.extract a b).size := by rw [ByteArray.size_extract]; omega
  rw [Layer.row_le _ _ inside,Layer.row_le pi _ (by omega),DomainLog.le8 _ _ inside,
    DomainLog.le8 pi _ (by omega),ByteArray.data_extract,Array.toList_extract,
    List.extract_eq_take_drop,List.drop_take,List.drop_drop,List.take_take,min_eq_left (by omega)]

theorem readE_slice (pi : Proof) (a b j : Nat) (len : b ≤ pi.size) (bound : a+j+16 ≤ b) :
    readE (pi.extract a b) j = readE pi (a+j) := by
  unfold readE
  rw [little_slice pi a b j len (by omega),little_slice pi a b (j+8) len (by omega),Nat.add_assoc]

structure HighBytes (l : Fin 3) (pi : Proof) (p : Array FE2) : Prop where
  len : highOffset l + 16 * highCount l ≤ pi.size
  data : ∀ i < highCount l, (readE pi (highOffset l + 16*i)).toE2 = highE p i

theorem high_bytes (l : Fin 3) (pi : Proof) (a n : Nat)
    (len : a+16*n ≤ pi.size) (offset : a = highOffset l) (count : n = highCount l) :
    HighBytes l pi (Array.ofFn fun i : Fin n => readE (pi.extract a (a+16*n)) (16*i.val)) := by
  subst a n
  refine ⟨len,?_⟩
  intro i hi
  unfold highE
  rw [getElem!_pos _ i (by rw [Array.size_ofFn]; exact hi),Array.getElem_ofFn]
  simp only [readE_slice pi (highOffset l) _ (16*i) len (by omega)]

theorem HighBytes.read {l : Fin 3} {pi : Proof} {p : Array FE2} (h : HighBytes l pi p)
    (c : Digest) (L : Log) (s : St) (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size) :
    let t := semXIR (crTape c pi L) (readHigh l) s
    X.Inv t.M ∧ (∀ i < highCount l, rdE2 t.M (highBase l+2*i) = highE p i) ∧
      ∀ z, regs ≤ z → (z < highBase l ∨ highBase l+2*highCount l ≤ z) → rd t.M z = rd s.M z := by
  obtain ⟨inv,out,frame⟩ := readHigh_sem l c pi L s hs hz h.len
  exact ⟨inv,fun i hi => (out i hi).trans (h.data i hi),frame⟩

end Packed674.Machine

end ScopePackedExtSlice

section ScopePackedRaggedPositions



namespace Packed674.Binding
open RecursionFast Lvm.Bip Lvm6.Params17BS Layer Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

variable {l : Layer} {i p : Nat} {q : ByteArray} {L : Log} {a root : Digest}


def slot (l : Layer) (p : Nat) := if p < l.deep then l.leaf p else 2*l.leaf p

theorem slot_inj (l : Layer) : Function.Injective (slot l) := by
  intro p q eq
  unfold slot Layer.leaf at eq
  split_ifs at eq <;> cases l <;> simp [Layer.deep,Layer.count,Layer.height] at * <;> omega

theorem depth_div {n i s : Nat} (h : n / 2^s = i) (hi : 0 < i) :
    n.log2 = i.log2 + s := by
  have pos : 0 < 2^s := by positivity
  have hn : n ≠ 0 := by intro e; rw [e,Nat.zero_div] at h; omega
  have ⟨le,lt⟩ := (Nat.log2_eq_iff (Nat.ne_of_gt hi)).mp rfl
  apply (Nat.log2_eq_iff hn).mpr
  rw [show i.log2+s+1 = i.log2+1+s by omega,pow_add,pow_add]
  exact ⟨(Nat.le_div_iff_mul_le pos).mp (by rwa [h]),(Nat.div_lt_iff_lt_mul pos).mp (by rwa [h])⟩

theorem slot_div {s : Nat} (hp : p < l.count) (h : l.leaf p / 2^s = i) (hi : 0 < i) :
    slot l p / 2^(height l.idx - i.log2) = i := by
  have dep := depth_div h hi
  rw [leaf_depth l p hp] at dep
  have lev : height l.idx = l.height := by cases l <;> rfl
  unfold slot
  split_ifs at dep ⊢
  · rw [show height l.idx - i.log2 = s by omega]; exact h
  · have large : 1 ≤ l.height := by cases l <;> decide
    rw [show height l.idx - i.log2 = 1+s by omega,pow_add,pow_one,← Nat.div_div_eq_div_mul,
      Nat.mul_div_cancel_left _ (by decide : 0 < 2),h]

def expandedHits (l : Layer) (L : Log) : Finset Nat :=
  (range (height l.idx)).biUnion fun k =>
    (ragMchgHitNodes l.idx (k+1) L).biUnion fun j =>
      (range (2^(height l.idx-(k+1)))).image fun r =>
        (2^(k+1)+j)*2^(height l.idx-(k+1)) + r

def exceptions (l : Layer) (L : Log) : Finset Nat :=
  (range l.count).filter fun p => slot l p ∈ expandedHits l L

theorem except_hit {s : Nat} (hp : p < l.count) (h : l.leaf p / 2^s = i)
    (hi : 1 < i) (hit : Hit l L i) : p ∈ exceptions l L := by
  have pos : 0 < i := by omega
  have bound : i < 2*l.count := by
    rw [← h]
    exact lt_of_le_of_lt (Nat.div_le_self _ _) (l.leaf_range p hp).2
  have lev := (node_level l i pos bound).1
  have ⟨le,lt⟩ := (Nat.log2_eq_iff (Nat.ne_of_gt pos)).mp rfl
  have nonzero : i.log2 ≠ 0 := by intro e; rw [e] at lt; omega
  refine mem_filter.mpr ⟨mem_range.mpr hp,mem_biUnion.mpr
    ⟨i.log2-1,mem_range.mpr (by omega),?_⟩⟩
  rw [Nat.sub_add_cancel (by omega : 1 ≤ i.log2)]
  let n := 2^(height l.idx-i.log2)
  refine mem_biUnion.mpr ⟨offset i,hit,mem_image.mpr
    ⟨slot l p % n,mem_range.mpr (Nat.mod_lt _ (by unfold n; positivity)),?_⟩⟩
  rw [show 2^i.log2 + offset i = i by unfold offset; omega]
  have eq := Nat.div_add_mod (slot l p) n
  rw [show slot l p / n = i from slot_div hp h pos,mul_comm n] at eq
  exact eq

end
end Packed674.Binding

end ScopePackedRaggedPositions

section ScopePackedBEEPBatch



-- The scalar unbatching argument is from #901 BalancedProof2.
namespace Lvm6.Balanced.Adaptive
open Lvm LeanVM.Parameters Polynomial Finset
open scoped Classical
noncomputable section
def batchPoly (v : Check → E2) : List Check → E2[X]
  | [] => 0
  | c::cs => C (v c) + X * batchPoly v cs

def batchWith (x : E2) (v : Check → E2) (cs : List Check) := C x + X * batchPoly v cs

theorem batch_strip {x : E2} {P : E2[X]} (h : C x + X * P = 0) : x = 0 ∧ P = 0 := by
  have e := congrArg (eval (0 : E2)) h
  simp at e
  simp [e] at h
  exact ⟨e,h⟩

theorem batch_zero {v : Check → E2} {cs : List Check} (h : batchPoly v cs = 0) :
    ∀ c ∈ cs, v c = 0 := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [batchPoly] at h
    obtain ⟨a,b⟩ := batch_strip h
    exact List.forall_mem_cons.mpr ⟨a,ih b⟩

theorem batch_degree (x : E2) (v : Check → E2) (cs : List Check) :
    (batchWith x v cs).natDegree ≤ cs.length := by
  induction cs generalizing x with
  | nil => simp [batchWith,batchPoly]
  | cons c cs ih =>
    change (C x + X * batchWith (v c) v cs).natDegree ≤ cs.length + 1
    refine natDegree_add_le_of_degree_le ?_ ?_
    · simp
    · exact natDegree_mul_le.trans (by rw [natDegree_X]; have := ih (v c); omega)

def batchBad (x : E2) (v : Check → E2) (cs : List Check) :=
  (batchWith x v cs).roots.toFinset

theorem batch_count (x : E2) (v : Check → E2) (cs : List Check) :
    (batchBad x v cs).card ≤ cs.length := by
  exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (batch_degree x v cs))

theorem batch_sound {r x : E2} {v : Check → E2} {cs : List Check}
    (outside : r ∉ batchBad x v cs) (eq : (batchWith x v cs).eval r = 0) :
    x = 0 ∧ ∀ c ∈ cs, v c = 0 := by
  have zero : batchWith x v cs = 0 := by
    by_contra hn
    exact outside (Multiset.mem_toFinset.mpr ((mem_roots hn).mpr eq))
  obtain ⟨a,b⟩ := batch_strip zero
  exact ⟨a,batch_zero b⟩

theorem batch_sub (x y : E2) (v w : Check → E2) (cs : List Check) :
    batchWith (x-y) (fun c => v c - w c) cs = batchWith x v cs - batchWith y w cs := by
  induction cs generalizing x y with
  | nil => simp [batchWith,batchPoly]
  | cons c cs ih =>
    change C (x-y) + X * batchWith (v c - w c) (fun d => v d - w d) cs =
      (C x + X * batchWith (v c) v cs) - (C y + X * batchWith (w c) w cs)
    rw [ih,map_sub]
    ring

end
end Lvm6.Balanced.Adaptive

namespace Packed674.BEEP
open RecursionFast Lvm Lvm6 Lvm6.Balanced LeanVM.Parameters Polynomial Finset
open Lvm6.Balanced.Adaptive Machine
open scoped Classical
noncomputable section

def switchBad (x : E2) (T : E2[X]) (ss : List Sample) : Finset E2 :=
  batchBad x (fun c => T.eval c.z.toE2 - c.target.toE2) ss

def switchEvent (x : E2) (T : E2[X]) (ss : List Sample) : Finset (Fin 1 → E2) :=
  (switchBad x T ss).image fun t _ => t

theorem switch_count (x : E2) (T : E2[X]) (ss : List Sample) (price : Nat) (hs : ss.length ≤ price) :
    (switchEvent x T ss).card * 2^128 ≤ price * (2^128)^1 := by
  rw [pow_one]
  exact Nat.mul_le_mul_right _ (card_image_le.trans ((batch_count _ _ _).trans hs))

theorem switch_clear {r x : E2} {T : E2[X]} {ss : List Sample}
    (outside : (fun _ => r) ∉ switchEvent x T ss)
    (eq : (batchWith x (fun c => T.eval c.z.toE2 - c.target.toE2) ss).eval r = 0) :
    x = 0 ∧ ∀ s ∈ ss, s.target.toE2 = T.eval s.z.toE2 := by
  have safe : r ∉ switchBad x T ss := fun h => outside (mem_image.mpr ⟨r,h,rfl⟩)
  obtain ⟨z,items⟩ := batch_sound safe eq
  exact ⟨z,fun s hs => (sub_eq_zero.mp (items s hs)).symm⟩

end
end Packed674.BEEP

end ScopePackedBEEPBatch

section ScopePackedBEEPForward


namespace Packed674.BEEP
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm6 Lvm6.UnifiedPot Lvm6.Balanced Adaptive Adaptive.DensePruning
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir LeanVM.Parameters Finset
open Machine Machine.Future
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 900000

set_option maxHeartbeats 1500000

variable {k : Fin 3} (x : Position k → Word)

theorem event₀_card (s : LayerState x 4) (r : RoundData) :
    (event₀ x s r).card * 2^128 ≤ Wire.priceAt (tree k) 0 * (2^128)^6 := by
  have hp := prices k 0
  change Wire.priceAt (tree k) 0 = cuts k 0 + 2 + (Wire.seedPrice (tree k)) at hp
  rw [hp]
  exact step_card _ _ _ _ _ _ _ _

theorem event₁_card (s : LayerState x 3) (r : RoundData) :
    (event₁ x s r).card * 2^128 ≤ Wire.priceAt (tree k) 1 * (2^128)^5 := by
  have hp := prices k 1
  change Wire.priceAt (tree k) 1 = cuts k 1 + 2 + (Wire.seedPrice (tree k)) at hp
  rw [hp]
  exact step_card _ _ _ _ _ _ _ _

theorem event₂_card (s : LayerState x 2) (r : RoundData) :
    (event₂ x s r).card * 2^128 ≤ Wire.priceAt (tree k) 2 * (2^128)^4 := by
  have hp := prices k 2
  change Wire.priceAt (tree k) 2 = cuts k 2 + 2 + (Wire.seedPrice (tree k)) at hp
  rw [hp]
  exact step_card _ _ _ _ _ _ _ _

theorem event₃_card (s : LayerState x 1) (r : RoundData) :
    (event₃ x s r).card * 2^128 ≤ Wire.priceAt (tree k) 3 * (2^128)^2 := by
  have hp := prices k 3
  change Wire.priceAt (tree k) 3 = cuts k 3 + 2 + 0 at hp
  rw [hp,Nat.add_zero]
  exact final_card _ _ _ _ _ _ _

theorem forward (s : LayerState x 4) (b : Block) {L : Log} {p : Plan}
    (obs : b.Observed L k) (clean : ¬FullBad L) (live : (book p L).failed = false)
    (scheduled : Assigned x L p s b)
    (start : safe (Charts.domain x) (Recovery.degree k) (agreement k + 2) s b.first.data.cs) :
    safe (Charts.domain x) (Recovery.degree k) (agreement k + 6) (endpoint x s b) b.last.out := by
  obtain ⟨seed,first,second,third,last⟩ := obs
  obtain ⟨⟨events,sub,initialFact⟩,test₀,test₁,test₂,test₃⟩ := scheduled
  have ready := seed_clear (floor k 0) x s b.first.data b.seed.fields b.probes
    (fun h => Segment.clear seed clean live initialFact (sub h))
  obtain ⟨cs₁,add₁,new₁⟩ := b.link₀
  obtain ⟨cs₂,add₂,new₂⟩ := b.link₁
  obtain ⟨cs₃,add₃,new₃⟩ := b.link₂
  let D := Charts.domain x
  let d := Recovery.degree k
  let g := Wire.seedPrice (tree k)
  let t := next x 0 s b.first
  let u := next x 1 t b.second
  let v := next x 2 u b.third
  obtain ⟨i₁,h₁⟩ := step_clear D d (floor k 0) (k := 6) (cuts k 0) g (tail₀ k) s
    b.first.data b.second.data _ _ _ b.first.pair cs₁ add₁ new₁ start ready
    (Segment.clear first clean live test₀)
  obtain ⟨i₂,h₂⟩ := step_clear D d (floor k 1) (k := 7) (cuts k 1) g (tail₁ k) t
    b.second.data b.third.data _ _ _ b.second.pair cs₂ add₂ new₂ i₁ h₁
    (Segment.clear second clean live test₁)
  obtain ⟨i₃,h₃⟩ := step_clear D d (floor k 2) (k := 8) (cuts k 2) g (tail₂ k) u
    b.third.data b.last.data _ _ _ b.third.pair cs₃ add₃ new₃ i₂ h₂
    (Segment.clear third clean live test₂)
  exact final_clear D d (floor k 3) 9 (cuts k 3) v b.last.data _ _ _ b.last.pair i₃ h₃
    (Segment.clear last clean live test₃)

theorem good (s : LayerState x 4) (b : Block) {L : Log} {p : Plan}
    (obs : b.Observed L k) (clean : ¬FullBad L) (live : (book p L).failed = false)
    (scheduled : Assigned x L p s b)
    (start : safe (Charts.domain x) (Recovery.degree k) (agreement k + 2) s b.first.data.cs)
    (P : Tup E2 0) (deg : DegLE (Recovery.degree k) P) (holds : passes b.last.out P)
    (eq : (endpoint x s b).weight P = (endpoint x s b).claim)
    (enough : agreement k + 6 ≤ (agree (Charts.domain x) P
      (foldsQ (Charts.domain x) (m := 0) 4 (b.challenges.toList.map roundOf) s.word)).card) :
    ¬pulls (Charts.domain x) (m := 0) (floor k) (Recovery.degree k) 0 4
        (b.challenges.toList.map roundOf) s.word s.reject P := by
  have inv := forward x s b obs clean live scheduled start
  exact close _ _ _ (endpoint x s b) b.last.out P inv deg enough holds eq

end
end Packed674.BEEP

end ScopePackedBEEPForward

section ScopePackedBEEPSqueeze


namespace Packed674.BEEP
open RecursionFast Lvm Lvm.FS LeanVM.Parameters Lvm6.Balanced Adaptive
open Machine.Future
local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind
set_option maxRecDepth 6000
set_option maxHeartbeats 650000

variable {L : Log} {c t : Wire.Cursor}

def squeezeStep (_ : Nat) (ws : Array FE2) : Wire.Read (ForInStep (Array FE2)) := do
  let d ← Wire.advance
  return .yield (ws.push (readE ⟨d.toArray⟩ 0))

def consDraw {n : Nat} (d : Digest) (x : Draw n) : Draw (n+1) :=
  Fin.cons (α := fun _ => Digest) d x

theorem record_cons {n : Nat} {q : ByteArray} {d : Digest} {x : Draw n}
    (mem : (q,d) ∈ L) (rest : Recorded L (digestBytes d) x) :
    Recorded L q (consDraw d x) := by
  rw [Recorded,consDraw,Fin.cons_zero,Fin.tail_cons]
  exact ⟨mem,rest⟩

def val (d : Digest) := readE ⟨d.toArray⟩ 0

def Finish (L : Log) (q : ByteArray) (endState : Digest) : {n : Nat} → Draw n → Prop
  | 0,_ => q = digestBytes endState
  | _+1,x => (q,x 0) ∈ L ∧ Finish L (digestBytes (x 0)) endState (Fin.tail x)

theorem finish_cons {n : Nat} {q : ByteArray} {d e : Digest} {x : Draw n}
    (mem : (q,d) ∈ L) (rest : Finish L (digestBytes d) e x) :
    Finish L q e (consDraw d x) := by
  rw [Finish,consDraw,Fin.cons_zero,Fin.tail_cons]
  exact ⟨mem,rest⟩

theorem Finish.record {n : Nat} {q : ByteArray} {e : Digest} {x : Draw n}
    (h : Finish L q e x) : Recorded L q x := by
  induction n generalizing q with
  | zero => rw [Recorded]; trivial
  | succ n ih =>
    rw [Finish] at h
    rw [Recorded]
    exact ⟨h.1,ih h.2⟩

theorem squeeze (xs : List Nat) (init out : Array FE2) (empty : c.pending = .empty)
    (h : Wire.Success L (forIn xs init squeezeStep) c out t) :
    ∃ ds : Draw xs.length, Finish L (digestBytes c.st) t.st ds ∧ t.pending = .empty ∧
      out.toList = init.toList ++ List.ofFn (val ∘ ds) := by
  induction xs generalizing c init with
  | nil =>
    rw [List.forIn_nil] at h
    obtain ⟨rfl,rfl⟩ := Wire.pure_ok h
    exact ⟨Fin.elim0,rfl,empty,by simp⟩
  | cons j xs ih =>
    rw [List.forIn_cons] at h
    obtain ⟨y,v,hv,rest⟩ := Wire.success_bind h
    unfold squeezeStep at hv
    obtain ⟨d,u,hd,ret⟩ := Wire.success_bind hv
    obtain ⟨rfl,rfl⟩ := Wire.pure_ok ret
    obtain ⟨mem,rfl⟩ := Wire.advance_ok hd
    rw [empty,ByteArray.append_empty] at mem
    obtain ⟨ds,fin,emp,vals⟩ := ih _ rfl rest
    refine ⟨consDraw d ds,finish_cons mem fin,emp,?_⟩
    rw [vals,Array.toList_push,List.append_assoc,List.singleton_append,List.ofFn_succ]
    simp [consDraw,val,Function.comp_def]

theorem sample {n : Nat} {z : FE2} {s : Packed674.Sample}
    (empty : c.pending = .empty) (h : Wire.Success L (Wire.sample z n) c s t) :
    ∃ ds : Draw n, Finish L (digestBytes c.st) t.st ds ∧ t.pending = .empty ∧
      s.z = z ∧ s.weights = List.ofFn (val ∘ ds) ∧ s.target = 0 := by
  unfold Wire.sample at h
  obtain ⟨ws,u,loop,ret⟩ := Wire.success_bind h
  obtain ⟨rfl,rfl⟩ := Wire.pure_ok ret
  change Wire.Success L (forIn [:n] #[] squeezeStep) c ws t at loop
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at loop
  have aux (xs : List Nat) (len : xs.length = n)
      (hh : Wire.Success L (forIn xs #[] squeezeStep) c ws t) :
      ∃ ds : Draw n, Finish L (digestBytes c.st) t.st ds ∧ t.pending = .empty ∧
        ws.toList = List.ofFn (val ∘ ds) := by
    subst n
    simpa using squeeze xs #[] ws empty hh
  obtain ⟨ds,fin,emp,vals⟩ := aux _ (by simp [Std.Legacy.Range.size]) loop
  exact ⟨ds,fin,emp,rfl,vals,rfl⟩

end Packed674.BEEP

end ScopePackedBEEPSqueeze

section ScopePackedExtJoin




namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced
set_option maxRecDepth 7000
set_option maxHeartbeats 450000

-- Level 2 transmits all coefficients. Earlier levels import the low
-- coefficients from the next decoder before its output storage is reused.
def rebuild : Fin 3 → XIR
  | 0 => .seq (lower 1) (build 0)
  | 1 => .seq (lower 2) (build 1)
  | 2 => build 2

theorem rebuild_static (l : Fin 3) (t : Nat) :
    SafeStage (rebuild l) ∧ hasOut (rebuild l) = false ∧
    sizeIR (rebuild l) ≤ 87423 ∧ cost (rebuild l) t ≤ 832870000001 := by
  have simple (p : XIR) (wf : WF p) (nl : NoLoopT p) : SafeStage p :=
    ⟨wf,fun _ _ _ s _ _ _ _ _ => boundsOk_of_noLoopT' nl s⟩
  have both (k j : Fin 3) : SafeStage (.seq (lower j) (build k)) ∧
      hasOut (.seq (lower j) (build k)) = false ∧ sizeIR (.seq (lower j) (build k)) ≤ 87423 ∧
      cost (.seq (lower j) (build k)) t ≤ 832870000001 := by
    obtain ⟨a,b,c,d,e⟩ := lower_static j t
    obtain ⟨f,g,h,i,o⟩ := build_static k t
    refine ⟨(simple _ a b).seq (simple _ f g),by simp [hasOut,c,h],?_,?_⟩
    · rw [sizeIR]; omega
    · rw [cost]; omega
  fin_cases l
  · exact both 0 1
  · exact both 1 2
  · obtain ⟨a,b,c,d,e⟩ := build_static 2 t
    exact ⟨simple _ a b,c,d.trans (by decide),e.trans (by decide)⟩

def stagedSetup (prepare : Fin 3 → XIR) (k : Fin 3) := XIR.seq (prepare k) (rebuild k)

theorem staged_resources (prepare : Fin 3 → XIR)
    (safe : ∀ i, SafeStage (prepare i)) (quiet : ∀ i, hasOut (prepare i) = false)
    (size : sizeIR (prepare 0) + sizeIR (prepare 1) + sizeIR (prepare 2) ≤ 229792)
    (steps : ∀ t, cost (prepare 0) t + cost (prepare 1) t + cost (prepare 2) t ≤ 233747595016450 + 309*t) :
    TerminalOk (indexed (ingest (stagedSetup prepare)) finish) ∧
    sizeIR (indexed (ingest (stagedSetup prepare)) finish) ≤ 793000 := by
  apply probe_resources
  · exact fun i => (safe i).seq (rebuild_static i 0).1
  · intro i
    simp only [stagedSetup,hasOut,quiet,(rebuild_static i 0).2.1,Bool.or_self]
  · exact (finish_static 0).1
  · exact fun t => (finish_static t).2.1
  · have := (rebuild_static 0 0).2.2.1
    have := (rebuild_static 1 0).2.2.1
    have := (rebuild_static 2 0).2.2.1
    have := (finish_static 0).2.2.1
    simp only [stagedSetup,sizeIR]
    omega
  · intro t
    have := (rebuild_static 0 t).2.2.2
    have := (rebuild_static 1 t).2.2.2
    have := (rebuild_static 2 t).2.2.2
    have := (finish_static t).2.2.2
    specialize steps t
    simp only [stagedSetup,cost]
    omega

end Packed674.Machine

end ScopePackedExtJoin

section ScopePackedSchedule




namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS LeanVM.Parameters Finset Lvm6 Lvm6.Balanced PackedTable Table
open Future
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 8000
set_option linter.constructorNameAsVariable false

-- The scheduler is evaluated on the past log and the request, never its response.
structure Test where
  run : Digest → Future
  excess : ℝ≥0 := 0
  cost : ∀ L q, Quiet L q → ¬ FullBad L →
    ∑ a : Digest, (run a).risk ≤ (Lvm6.Inner4Ary.Whir4Ext.ε4_nn + excess) * 2^256
  away : ∀ a, Away (run a)

def Test.positions (l : Layer) (S : Finset Nat) : Test where
  run := test l S
  excess := 0
  cost L q h cleanL := by
    have hb := (test_cost h l S).bound cleanL
    rwa [ite_eq_left h, ← add_zero Lvm6.Inner4Ary.Whir4Ext.ε4_nn] at hb
  away := test_away l S

def Test.positionsMc (l : Layer) (L₀ : Log) (S : Finset Nat) : Test where
  run := testMc l (Binding.truncHitWeight l.idx L₀) S
  excess := Binding.logExcess L₀
  cost _ _ _ _ := testMc_risk_le l L₀ S
  away := testMc_away l (Binding.truncHitWeight l.idx L₀) S

def Test.fields {n : Nat} (price : Nat) (bad : Finset (Fin (n+1) → E2))
    (h : bad.card * 2^128 ≤ price * (2^128)^(n+1)) : Test where
  run := vector (fieldEvent price bad)
  excess := 0
  cost L q quiet cleanL := by
    have hb := (vector_cost quiet price bad h).bound cleanL
    rwa [ite_eq_left quiet, ← add_zero Lvm6.Inner4Ary.Whir4Ext.ε4_nn] at hb
  away a := follow_away _ a

def Test.skip : Test where
  run := fun _ => .done false
  excess := 0
  cost _ _ _ _ := by simp [Future.risk]
  away _ := by rw [Away]; trivial

abbrev Demand := Log → ByteArray → Test → Prop

def chooseTest (d : Demand) (pre : Log) (q : ByteArray) :=
  if h : ∃ t, d pre q t then h.choose else Test.skip

def selectTest (d : Demand) (pre : Log) (q : ByteArray) :=
  if Quiet pre q ∧ 32 ≤ q.size then chooseTest d pre q else Test.skip

def schedule (d : Demand) : Plan where
  issue L q := (selectTest d L q).run
  excess L q := (selectTest d L q).excess
  cost := by
    intro L q cleanL
    unfold selectTest
    split
    next h =>
      rw [ite_eq_left h.1]
      exact (chooseTest d L q).cost L q h.1 cleanL
    next =>
      simp only [Test.skip, Future.risk, Bool.false_eq_true, ite_false, sum_const_zero, zero_le]

theorem schedule_separate (d : Demand) : Separate (schedule d) := by
  apply separate_of_away
  · exact fun L q a => (selectTest d L q).away a
  intro L q a hq
  have short : ¬ (Quiet L q ∧ 32 ≤ q.size) := by rw [key_length hq]; omega
  simp only [schedule,selectTest,ite_eq_right short,Test.skip]

def Required (d : Demand) (pre : Log) (q : ByteArray) (t : Test) :=
  d pre q t ∧ ∀ t', d pre q t' → t'.run = t.run

theorem schedule_issues {d : Demand} {pre : Log} {q : ByteArray} {t : Test}
    (h : Required d pre q t) (chain : Chain pre q) (clean : ¬FullBad pre) :
    (schedule d).issue pre q = t.run := by
  have ex : ∃ t, d pre q t := ⟨t,h.1⟩
  change (selectTest d pre q).run = _
  rw [selectTest,ite_eq_left (And.intro (quiet_chain clean chain) chain.size),
    chooseTest,dite_eq_left ex]
  exact h.2 _ ex.choose_spec

abbrev Rules := ∀ u : Assignment keys, Fin (maskLimit u) → Demand

def plansOf (d : Rules) : Plans := fun u i => schedule (d u i)

theorem plans_separate (d : Rules) : ∀ u i, Separate (plansOf d u i) :=
  fun _ _ => schedule_separate _

theorem mask_slot {u : Assignment keys} (k : Fin 3)
    (hr : ¬ Repeats 16 (coordinates u k)) :
    Nonempty (↥(Charts.choices (coordinates u k)) ↪ Fin (maskLimit u)) := by
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_coe,Fintype.card_fin]
  exact choices_le k hr

end
end Packed674.Machine

end ScopePackedSchedule

section ScopePackedRaggedCount


namespace Packed674.Binding
open RecursionFast Lvm.Bip Lvm6.Params17BS Layer Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

variable {l : Layer} {i p : Nat} {q : ByteArray} {L : Log} {a root : Digest}


-- Adapted from the capped depth count in #674.
theorem hits_le {L : Log} (h28 : ¬ ragBadTop28 L) (hM : ¬ ragBadMchg L)
    {tree d : ℕ} (ht : tree < 3) (hd1 : 1 ≤ d) (hd2 : d ≤ height tree) :
    ragMchgNodeHits tree d L ≤ cap tree d - 1 := by
  by_cases hlt : bytes tree d < mchgTopBytes
  · have hmem := ragMem_mchgTruncDepths ht hd1 hd2 hlt
    have hnot : ¬ cap tree d ≤ ragMchgNodeHits tree d L := fun hge => hM ⟨(tree, d), hmem, hge⟩
    omega
  · have h28eq : bytes tree d = mchgTopBytes := by
      have hle : bytes tree d ≤ mchgTopBytes := by
        have hcheck : (List.range 3).all (fun t =>
            (List.range (height t)).all (fun k => decide (bytes t (k + 1) ≤ mchgTopBytes))) = true := by decide +kernel
        have h1 := List.all_eq_true.mp hcheck tree (List.mem_range.mpr ht)
        have h2 := List.all_eq_true.mp h1 (d - 1) (List.mem_range.mpr (by omega))
        have hd' : d - 1 + 1 = d := by omega
        rw [hd'] at h2
        exact of_decide_eq_true h2
      omega
    have hempty : ragMchgHitNodes tree d L = ∅ := by
      unfold ragMchgHitNodes
      rw [Finset.filter_eq_empty_iff]
      intro j _ ⟨t, htl, hm⟩
      rw [List.getElem?_eq_getElem htl] at hm
      obtain ⟨isInt, hmq, hmem⟩ := hm
      exact h28 ⟨t, htl, tree, d, hd1, h28eq, isInt, j, hmq, hmem⟩
    simp [ragMchgNodeHits, hempty]

theorem exceptions_le_truncHitWeight (l : Layer) (top : ¬ragBadTop28 L) :
    (exceptions l L).card ≤ truncHitWeight l.idx L := by
  have sub : (exceptions l L).image (slot l) ⊆ expandedHits l L := by
    intro x h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hp).2
  rw [← card_image_of_injective _ (slot_inj l)]
  refine (card_le_card sub).trans ?_
  have ht : l.idx < 3 := by cases l <;> decide
  have htop_zero : ∀ k ∈ range (height l.idx), ¬ bytes l.idx (k + 1) < 31 →
      ragMchgNodeHits l.idx (k + 1) L = 0 := by
    intro k hk hge
    have lt := mem_range.mp hk
    have h28eq : bytes l.idx (k + 1) = mchgTopBytes := by
      have hle : bytes l.idx (k + 1) ≤ mchgTopBytes := by
        have hcheck : (List.range 3).all (fun t =>
            (List.range (height t)).all (fun r => decide (bytes t (r + 1) ≤ mchgTopBytes))) = true := by decide +kernel
        have h1 := List.all_eq_true.mp hcheck l.idx (List.mem_range.mpr ht)
        exact of_decide_eq_true (List.all_eq_true.mp h1 k (List.mem_range.mpr lt))
      change ¬ bytes l.idx (k + 1) < 31 at hge
      have hm : mchgTopBytes = 31 := by decide
      omega
    have hempty : ragMchgHitNodes l.idx (k + 1) L = ∅ := by
      unfold ragMchgHitNodes
      rw [Finset.filter_eq_empty_iff]
      intro j _ ⟨t, htl, hm⟩
      rw [List.getElem?_eq_getElem htl] at hm
      obtain ⟨isInt, hmq, hmem⟩ := hm
      exact top ⟨t, htl, l.idx, k + 1, by omega, h28eq, isInt, j, hmq, hmem⟩
    simp [ragMchgNodeHits, hempty]
  unfold expandedHits truncHitWeight
  have hz : ∑ k ∈ (range (height l.idx)).filter (fun k => ¬ bytes l.idx (k + 1) < 31),
      ((ragMchgHitNodes l.idx (k+1) L).biUnion fun j =>
        (range (2^(height l.idx-(k+1)))).image fun r =>
          (2^(k+1)+j)*2^(height l.idx-(k+1)) + r).card = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    obtain ⟨hk_r, hk_nb⟩ := Finset.mem_filter.mp hk
    have h0 := htop_zero k hk_r hk_nb
    have hemp : ragMchgHitNodes l.idx (k + 1) L = ∅ := Finset.card_eq_zero.mp h0
    simp [hemp]
  refine card_biUnion_le.trans ?_
  rw [← Finset.sum_filter_add_sum_filter_not (range (height l.idx)) (fun k => bytes l.idx (k + 1) < 31)]
  rw [hz, add_zero]
  refine Finset.sum_le_sum fun k hk => ?_
  refine (card_biUnion_le_card_mul _ _ (2^(height l.idx-(k+1))) fun _ _ => ?_).trans le_rfl
  exact card_image_le.trans (by rw [card_range])

end
end Packed674.Binding

end ScopePackedRaggedCount

section ScopePackedBEEPMix



namespace Packed674.BEEP
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm6 Lvm6.UnifiedPot Lvm6.Balanced Adaptive Adaptive.DensePruning
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir LeanVM.Parameters Polynomial Finset
open Machine Machine.Future
open scoped Classical
noncomputable section
set_option maxHeartbeats 450000
set_option maxRecDepth 5000

abbrev MixState := FE2 × Array Term × FE2

def mixStep (bits : Nat) (r : FE2) (tail : Array FE2) (st : MixState) (s : Sample) : MixState :=
  (st.1 + st.2.2 * (s.target + overflow (factors s.z) bits tail),
    st.2.1.push ⟨s.z, st.2.2, bits-7⟩, st.2.2*r)

def mix (bits : Nat) (r : FE2) (tail : Array FE2) (t : FE2) (terms : Array Term)
    (ss : List Sample) : MixState :=
  ss.foldl (mixStep bits r tail) (t,terms,r)

def valueTerm (bits : Nat) (tail : Array FE2) (s : Sample) : E2 :=
  s.target.toE2 + (overflow (factors s.z) bits tail).toE2

def termSum (F : FE2 → Nat → E2) (ts : Array Term) :=
  (ts.toList.map fun t => t.scale.toE2 * F t.z t.skip).sum

theorem mix_read (bits : Nat) (r : FE2) (tail : Array FE2) (ss : List Sample)
    (st : MixState) (F : FE2 → Nat → E2) :
    let out := ss.foldl (mixStep bits r tail) st
    out.1.toE2 = st.1.toE2 + st.2.2.toE2 * (batchPoly (valueTerm bits tail) ss).eval r.toE2 ∧
    termSum F out.2.1 = termSum F st.2.1 +
      st.2.2.toE2 * (batchPoly (fun s => F s.z (bits-7)) ss).eval r.toE2 := by
  induction ss generalizing st with
  | nil => simp [batchPoly]
  | cons s ss ih =>
    rw [List.foldl_cons]
    obtain ⟨v,w⟩ := ih (mixStep bits r tail st s)
    dsimp only
    rw [v,w]
    simp only [mixStep,valueTerm,batchPoly,termSum,Array.toList_push,List.map_append,List.map_cons,
      List.map_nil,List.sum_append,List.sum_singleton,FE2.toE2_add,FE2.fe2_mul_eq,eval_add,eval_C,eval_mul,eval_X]
    constructor <;> ring

theorem unbatch (k : Fin 3) (hk : k ≠ 2) (r t : FE2) (tail : Array FE2) (terms : Array Term)
    (ss rows : Array Sample) (lo : Nat → E2) (x : E2)
    (safe : (fun _ => r.toE2) ∉ switchEvent (x-t.toE2) (polynomial k lo (highE tail)) (ss++rows).toList)
    (eq : (batchWith x (fun s => (Basis.message (2^Basis.bits k) lo).eval s.z.toE2) (ss++rows).toList).eval r.toE2 =
      (mix (Basis.bits k) r tail t terms (ss++rows).toList).1.toE2) :
    x = t.toE2 ∧
    passes ss.toList (m := 0) (fun _ => polynomial k lo (highE tail)) ∧
    ∀ s ∈ rows.toList, s.target.toE2 = (polynomial k lo (highE tail)).eval s.z.toE2 := by
  have v := (mix_read (Basis.bits k) r tail (ss++rows).toList (t,terms,r) (fun _ _ => 0)).1
  have he : (mix (Basis.bits k) r tail t terms (ss++rows).toList).1.toE2 =
      (batchWith t.toE2 (valueTerm (Basis.bits k) tail) (ss++rows).toList).eval r.toE2 := by
    simpa only [mix,batchWith,eval_add,eval_C,eval_mul,eval_X] using v
  rw [he] at eq
  have zero := sub_eq_zero.mpr eq
  rw [← eval_sub,← batch_sub] at zero
  have ee : (fun s : Sample => (Basis.message (2^Basis.bits k) lo).eval s.z.toE2 -
      valueTerm (Basis.bits k) tail s) =
      fun s => (polynomial k lo (highE tail)).eval s.z.toE2 - s.target.toE2 := by
    funext s
    rw [polynomial_early k hk,valueTerm]
    simp only [CharTwo.sub_eq_add]
    ring
  rw [ee] at zero
  obtain ⟨hx,h⟩ := switch_clear safe zero
  refine ⟨sub_eq_zero.mp hx,fun s hs => (h s (by simp [hs])).symm,fun s hs => h s (by simp [hs])⟩

end
end Packed674.BEEP

end ScopePackedBEEPMix

section ScopePackedBEEPData


namespace Packed674.BEEP
open RecursionFast Lvm Lvm.FS LeanVM.Parameters Lvm6.Balanced Adaptive
open Machine.Future
local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind
set_option maxRecDepth 6000
set_option maxHeartbeats 650000

variable {L : Log} {c t : Wire.Cursor}
open scoped Classical
noncomputable section
set_option maxHeartbeats 450000
variable {m : Nat}
theorem axes_get (us : List FE2) (j : Fin m) :
    axes m us j = (us.getD j.val 0).toE2 := by
  induction m generalizing us with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    cases j using Fin.cases with
    | zero => cases us <;> rfl
    | succ i =>
      rw [axes,Fin.cons_succ,ih]
      cases us <;> rfl

theorem axis_val (ds : Draw (m+1)) (j : Fin m) :
    axes m (List.ofFn (val ∘ ds)).tail j = Wire.fieldOf (ds j.succ) := by
  rw [axes_get,List.getD_eq_getElem?_getD,List.getElem?_tail,List.getElem?_ofFn,
    dite_eq_left (Nat.succ_lt_succ j.isLt),Option.getD_some]
  rfl

theorem update_eq (s : Packed674.Sample) (a b advice : FE2) :
    s.step a b advice = updateOne a b advice s := by
  unfold Packed674.Sample.step updateOne
  congr 1
  apply FE2.toE2_injective
  simp only [FE2.toE2_add,FE2.fe2_mul_eq,List.head!_eq_head?_getD,List.headD_eq_head?_getD,
    show (default : FE2) = 0 from rfl]
  ring

def words (v : ByteArray) : Array FE2 :=
  Array.ofFn fun i : Fin 4 => readE v (16*i.val)

def data (ss : Array Packed674.Sample) (v : ByteArray) : RoundData :=
  ⟨ss.toList,fun i => readE v (64+16*i),
    (words v)[0]!.toE2,(words v)[1]!.toE2,(words v)[2]!.toE2,(words v)[3]!.toE2⟩

theorem advance_eq (ss : Array Packed674.Sample) (a b : FE2) (v : ByteArray) :
    (ss.mapIdx fun i s => s.step a b (readE v (64+16*i))).toList =
      advance (data ss v).cs a b (data ss v).advice := by
  rw [Array.toList_mapIdx,List.mapIdx_eq_zipIdx_map]
  simp only [Adaptive.advance,data,update_eq]

theorem fresh_probe (z : Digest) (ds : Draw (m+1)) (s : Packed674.Sample)
    (hz : s.z = val z) (hw : s.weights = List.ofFn (val ∘ ds))
    (i : Fin 1) :
    readIn [s] (packProbes m 1 (fun i => Wire.fieldOf (consDraw z ds (Fin.cast (one_mul _) i))) i) := by
  fin_cases i
  refine ⟨s,by simp,Prod.ext ?_ ?_⟩
  · simp only [packProbes,hz,Fin.cast_mk,Nat.zero_mul]; rfl
  · funext j
    simp only [packProbes,hw,axis_val,Fin.cast_mk,Nat.zero_mul]
    change Wire.fieldOf (consDraw z ds ⟨2+j.val,by omega⟩) = _
    rw [show (⟨2+j.val,by omega⟩ : Fin (m+2)) = j.succ.succ from Fin.ext (by simp; omega),
      consDraw,Fin.cons_succ]

end
end Packed674.BEEP

end ScopePackedBEEPData

section ScopePackedHistory


open private Lvm6.UnifiedPot.digestBytes_eq_toQ from Lvm6UnifiedPot
open private Lvm6.UnifiedPot.toQ_append_inj from Lvm6UnifiedPot
open private Lvm6.Inner4Ary.Whir4Ext.win_digestBytes_append from Lvm6Inner4Whir4Ext

namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm6 Lvm6.V Lvm6.UnifiedPot
open scoped Classical
noncomputable section
set_option maxRecDepth 6000

-- #901's reversed history, with the packed header as the anchor.
inductive History (R : Log) : ByteArray → Log → Prop
  | start {d : Digest} {hdr : ByteArray} (mem : (q0Q,d) ∈ R)
      (ver : hdr.data.getD 7 0 = 3) (cap : (digestBytes d ++ hdr).size ≤ queryCap) :
      History R (digestBytes d ++ hdr) [(q0Q,d)]
  | next {q : ByteArray} {d : Digest} {t : Log} {buf : ByteArray}
      (past : History R q t) (mem : (q,d) ∈ R) (cap : (digestBytes d ++ buf).size ≤ queryCap) :
      History R (digestBytes d ++ buf) ((q,d)::t)

variable {L R : Log} {q : ByteArray} {t : Log}

theorem History.chain (h : History R q t) : Chain R q := by
  induction h with
  | start mem ver =>
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp mem
    exact .start hi ver
  | next _ mem _ ih =>
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp mem
    exact .next ih hi _

theorem History.ne (h : History R q t) : R ≠ [] := by
  rintro rfl
  cases h <;> simp_all

theorem previous_eq {a b : Digest} {x y : ByteArray}
    (h : digestBytes a ++ x = digestBytes b ++ y) : a = b ∧ x = y := by
  rw [Lvm6.UnifiedPot.digestBytes_eq_toQ,Lvm6.UnifiedPot.digestBytes_eq_toQ] at h
  obtain ⟨e,f⟩ := Lvm6.UnifiedPot.toQ_append_inj h
  exact ⟨e,by cases x; cases y; simp_all⟩

theorem parent_unique {a b : Digest} {x y p r : ByteArray}
    (clean : ¬FullBad R) (hm : (p,a) ∈ R) (hn : (r,b) ∈ R)
    (e : digestBytes a ++ x = digestBytes b ++ y) : (p,a) = (r,b) :=
  List.inj_on_of_nodup_map (of_not_not fun h => clean (.inr (.inl h))) hm hn (previous_eq e).1

theorem History.unique (clean : ¬FullBad R) {p : ByteArray} {u : Log}
    (h : History R q t) (g : History R p u) (e : q = p) : t = u := by
  induction h generalizing p u with
  | start mem ver =>
    cases g with
    | start hm => rw [parent_unique clean mem hm e]
    | next prev hm =>
      have bad := congrArg (fun x : ByteArray × Digest => x.1.size) (parent_unique clean mem hm e)
      exact False.elim ((by decide : ¬32 ≤ q0Q.size) (bad.symm ▸ prev.chain.size))
  | next past mem _ ih =>
    cases g with
    | start hm =>
      have bad := congrArg (fun x : ByteArray × Digest => x.1.size) (parent_unique clean mem hm e)
      exact False.elim ((by decide : ¬32 ≤ q0Q.size) (bad ▸ past.chain.size))
    | next prev hm =>
      have same := parent_unique clean mem hm e
      exact congrArg₂ List.cons same (ih prev (congrArg Prod.fst same))

def history (R : Log) (q : ByteArray) : Log :=
  if h : ∃ t, History R q t then h.choose else []

theorem History.canonical (clean : ¬FullBad R) (h : History R q t) : history R q = t := by
  have ex : ∃ t, History R q t := ⟨t,h⟩
  rw [history,dite_eq_left ex]
  exact History.unique clean ex.choose_spec h rfl

theorem prior_index (clean : ¬FullBad L) (i : Nat) (hi : i < L.length)
    {d : Digest} {buf : ByteArray} (size : (digestBytes d ++ buf).size ≤ queryCap)
    (eq : L[i].1 = digestBytes d ++ buf) (mem : (q,d) ∈ L) :
    ∃ j, ∃ hj : j < i, L[j]'(lt_trans hj hi) = (q,d) := by
  obtain ⟨j,hj,h⟩ := List.mem_iff_getElem.mp mem
  have earlier : j < i := by
    by_contra! late
    apply clean
    right; right
    refine ⟨i,j,late,hj,?_⟩
    rw [eq,h]
    exact ⟨size,0,mem_refOffsets_zero _,by
      rw [ByteArray.size_append,show (digestBytes d).size = 32 from d.size_toArray]; omega,
      (Lvm6.Inner4Ary.Whir4Ext.win_digestBytes_append _ _).symm⟩
  exact ⟨j,earlier,h⟩

theorem History.earlier (clean : ¬FullBad L) (h : History L q t)
    (i : Nat) (hi : i < L.length) (eq : L[i].1 = q) (m : Nat) (hm : i ≤ m) :
    History (L.take m) q t := by
  induction h generalizing i with
  | start mem ver cap =>
    obtain ⟨j,hj,e⟩ := prior_index clean i hi cap eq mem
    exact .start (List.mem_iff_getElem.mpr ⟨j,by rw [List.length_take]; omega,
      by rw [List.getElem_take,e]⟩) ver cap
  | next past mem cap ih =>
    obtain ⟨j,hj,e⟩ := prior_index clean i hi cap eq mem
    exact .next (ih j (by omega) (congrArg Prod.fst e) (by omega))
      (List.mem_iff_getElem.mpr ⟨j,by rw [List.length_take]; omega,
        by rw [List.getElem_take,e]⟩) cap

end
end Packed674.Machine

end ScopePackedHistory

section ScopePackedRecoverBEEP


namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Recovery
open scoped Classical
noncomputable section
set_option maxRecDepth 5000

variable {c : Digest} {π : Proof} {L : Log}

-- The tested set is fixed by the commitment prefix, completed table and folded target.
theorem recover_beep (k : Fin 3) (r : Reader c π L) (root : Digest)
    (s : St) (hs : X.Inv s.M) (x : Position k → Word) (stage : Staged k r root s.M)
    (points : ∀ j : Position k, DomainLog.point s.M k.val j.val = ((tree k).point j.val).runLog L)
    (consistent : ∀ j : Position k, ∀ z, ((tree k).point j.val).runLog L = some z → z = (x j).toNat)
    (hr : ¬ Repeats 16 x) (cs : Array (FE2 × FE2)) (P : E2[X]) (tb : Tables k cs P s.M)
    (extra : Finset Nat)
    (H : Nat) (small : extra.card ≤ H)
    {m : Nat} (plan : Fin m → Future.Plan) (ix : Fin m)
    {vk : Digest} {logical : Proof} (live : ∀ i, LiveTranscript (Future.book (plan i)) L vk c logical)
    {poly : Array FE2} {state last : Digest} {nonce : ByteArray} {ps : List Nat}
    {u : Wire.Cursor} {out : Array Sample}
    (hd : ((tree k).draw state nonce).runLog L = some (some (ps,last)))
    (evidence : Wire.Evidence (tree k) root L cs poly ps u #[] out)
    (assigned : ∀ pre a tail, L = (pre ++ [(digestBytes state ++ nonce,a)]) ++ tail →
      pre ≠ [] ∧ (plan ix).issue pre (digestBytes state ++ nonce) =
        Future.testMc (tree k) H ((sites k (L.take r.cutoff) root x cs P).image Fin.val ∪ extra))
    (sampled : ∀ j : Position k, j.val ∈ ps → ∃ row,
      (tree k).Opened root L j.val row ∧ RowFold.result (x j) cs row = P.eval (embed (x j)))
    (early : ∀ j : Position k, j.val ∈ ps → j.val ∉ extra → ∀ row,
      (tree k).Opened root L j.val row →
      (tree k).Opened root (L.take r.cutoff) j.val row ∧ (tree k).Clear r root j.val)
    (hidden : ((sites k (L.take r.cutoff) root x cs P).filter fun j =>
      ((tree k).point j.val).runLog L = none).card ≤ Future.slack (tree k))
    (B : Tup E2 4 → Prop) (b : BEEP.Block) (observed : b.Observed L k)
    (challenges : b.challenges = cs) (holds : Adaptive.passes b.last.out (m := 0) (fun _ => P))
    (each : ∀ R ∈ Charts.choices x, ∃ (i : Fin m) (a : BEEP.LayerState x 4),
      a.word = lanesWord (Charts.rows x (rawRow k r root) R) ∧ a.reject = B ∧
      BEEP.Assigned x L (plan i) a b ∧
      BEEP.safe (Charts.domain x) (Recovery.degree k) (agreement k + 2) a b.first.data.cs ∧
      (BEEP.endpoint x a b).weight (fun _ => P) = (BEEP.endpoint x a b).claim) :
    let t := semXIR (crTape c π L) (.seq (load probe restore k) (Decoder.columns k)) s
    X.Inv t.M ∧ Retains s.M t.M ∧ ∃ T : Tup E2 4, DegLE (Recovery.degree k) T ∧ ¬ B T ∧
      ∀ a < 32, ∀ j ≤ Recovery.degree k, rdK t.M (Decoder.destination k a+j) =
        Samples.project k a ((lanesPoly T (Recovery.slot a)).coeff j) := by
  refine recover_sites k r root s hs x stage points consistent hr cs P tb extra H small
    (live ix) hd evidence assigned sampled early hidden B (BEEP.floor k) ?_
  intro R hR enough
  obtain ⟨i,a,word,reject,scheduled,start,eq⟩ := each R hR
  have g := BEEP.good x a b observed (live i).clean (live i).live scheduled start
    (fun _ => P) (fun _ => Nat.le_of_lt_succ tb.tab.1) holds eq
  rw [challenges,word,reject] at g
  exact g enough

end
end Packed674.Machine

end ScopePackedRecoverBEEP

section ScopePackedRaggedCanonical


namespace Packed674.Binding
open RecursionFast Lvm.Bip Lvm6.Params17BS Layer Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

variable {l : Layer} {i p : Nat} {q : ByteArray} {L : Log} {a root : Digest}


theorem unique_path (clean : ¬Lvm.FS.FullBad L) (hp : p < l.count)
    (miss : p ∉ exceptions l L) (root : Digest) : l.Unambiguous L root p := by
  intro shift i eq pos q a _ mem len clash
  by_cases one : i = 1
  · rw [one] at clash mem
    obtain ⟨z,b,other,ne,_,_,same⟩ := clash
    rw [show l.width 1 = 32 from rfl,trimMchg_32,trimMchg_32] at same
    have nd : (L.map Prod.snd).Nodup := of_not_not fun h => clean (.inr (.inl h))
    exact ne (congrArg Prod.fst (List.inj_on_of_nodup_map nd other mem same))
  have hi : i < 2*l.count := by
    rw [← eq]
    exact lt_of_le_of_lt (Nat.div_le_self _ _) (l.leaf_range p hp).2
  exact miss (except_hit hp eq (by omega) (hit_of_competing pos hi len mem clash))

def canonical (l : Layer) (pre : Log) (root : Digest) (i : Nat) : Option Digest :=
  if h : ∃ d, l.Linked root pre i d then some (trimMchg (l.width i) h.choose) else none

theorem canonical_eq {shift : Nat} (hp : p < l.count)
    (eq : l.leaf p / 2^shift = i) (clear : l.Unambiguous L root p)
    (link : l.Linked root L i a) :
    canonical l L root i = some (trimMchg (l.width i) a) := by
  have hi : i < 2*l.count := by
    rw [← eq]
    exact lt_of_le_of_lt (Nat.div_le_self _ _) (l.leaf_range p hp).2
  have ex : ∃ d, l.Linked root L i d := ⟨a,link⟩
  rw [canonical,dite_eq_left ex,← clear.walk ex.choose_spec shift eq hi,clear.walk link shift eq hi]

end
end Packed674.Binding

end ScopePackedRaggedCanonical

section ScopePackedBEEPRecode



-- Normalized coefficient linearity and low recoding, adapted from #901 BalancedProof4.
namespace Packed674.BEEP
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.Balanced LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Machine Basis
open Lvm.Nb (coeffsAt)
open scoped Classical
noncomputable section
set_option maxHeartbeats 450000
set_option maxRecDepth 7000

def laneBits : (m : Nat) → Nat → (Fin m → Bool)
  | 0, _ => Fin.elim0
  | m+1, r => Fin.cons (decide (r%2 = 1)) (laneBits m (r/2))

theorem lane_number (m r : Nat) (hr : r < 2^m) : bitsToNat (laneBits m r) = r := by
  induction m generalizing r with
  | zero => simp [bitsToNat]; omega
  | succ m ih =>
    rw [pow_succ] at hr
    rw [laneBits,Sound.bitsToNat_cons,ih _ (by omega)]
    by_cases h : r%2 = 1 <;> simp [h] <;> omega

theorem lane_eq (r : Fin 16) : PackedTable.laneIndex.symm r = laneBits 4 r.val := by
  apply PackedTable.laneIndex.injective
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  rw [PackedTable.laneIndex,bitsEquiv_val,lane_number _ _ r.isLt]

theorem inverse_add (n s : Nat) (u v : Nat → E2) (j : Nat) :
    coeffsAt Lvm6.Subfield32.point 16 n s (fun i => u i + v i) j =
      coeffsAt Lvm6.Subfield32.point 16 n s u j +
      coeffsAt Lvm6.Subfield32.point 16 n s v j := by
  induction n generalizing s u v j with
  | zero => rfl
  | succ n ih =>
    simp only [coeffsAt]
    split <;> simp only [ih] <;> ring

theorem inverse_scale (n s : Nat) (a : E2) (u : Nat → E2) (j : Nat) :
    coeffsAt Lvm6.Subfield32.point 16 n s (fun i => a * u i) j =
      a * coeffsAt Lvm6.Subfield32.point 16 n s u j := by
  induction n generalizing s u j with
  | zero => rfl
  | succ n ih =>
    simp only [coeffsAt]
    split <;> simp only [ih] <;> ring

theorem inverse_component (l : Fin 3) (k n s : Nat) (u : Nat → E2) (j : Nat) :
    Samples.project l k (coeffsAt Lvm6.Subfield32.point 16 n s u j) =
      coeffsAt Lvm6.Subfield32.point 16 n s (fun i => Samples.project l k (u i)) j := by
  induction n generalizing s u j with
  | zero => rfl
  | succ n ih =>
    have scale (x : K) (y : E2) :
        Samples.project l k (algebraMap K E2 x * y) = x * Samples.project l k y := by
      rw [mul_comm,Samples.project_linear,mul_comm]
    simp only [coeffsAt]
    split <;> simp only [map_sub,scale,ih]; rfl

def laneCoefficient (m n r j : Nat) : Tup E2 m →ₗ[E2] E2 where
  toFun P := coeffsAt Lvm6.Subfield32.point 16 n 0
    (fun i => (P (laneBits m r)).eval (algebraMap K E2 (Lvm6.Subfield32.point i))) j
  map_add' P Q := by
    simp only [Pi.add_apply,eval_add]
    exact inverse_add n 0 _ _ j
  map_smul' a P := by
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_C_mul,eval_mul,eval_C,smul_eq_mul]
    exact inverse_scale n 0 a _ j

def lowRecode (m n count : Nat) : Tup E2 m →ₗ[E2] E2[X] where
  toFun P := message count (fun j => laneCoefficient m n (j%16) (j/16) P)
  map_add' P Q := by
    simp only [message,map_add,add_mul,Finset.sum_add_distrib]
  map_smul' a P := by
    simp only [message,map_smul,RingHom.id_apply,smul_eq_mul,smul_eq_C_mul,
      map_mul,Finset.mul_sum,mul_assoc]

theorem grid_lane (l : Fin 3) (T : Tup E2 4) (k j : Nat) :
    gridValue l (decoded l T) k j =
      Samples.project l k (laneCoefficient 4 (bits l) (Recovery.slot k).val j T) := by
  simp only [gridValue,decoded,Recovery.component,Layer.lanesPoly,lane_eq,
    Solver.component_eval (algebraMap K E2) (Samples.project l k) (Samples.project_linear l k),
    laneCoefficient,LinearMap.coe_mk,AddHom.coe_mk,inverse_component]

theorem interleaved_eq (l : Fin 3) (T : Tup E2 4) (i : Nat) :
    interleaved l T i = laneCoefficient 4 (bits l) (i%16) (i/16) T := by
  unfold interleaved
  rw [grid_lane,grid_lane]
  simp only [Recovery.slot,Samples.project,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
  simp [show (2*(i%16)+1)/2%16 = i%16 by omega]

theorem recode_eq (l : Fin 3) (T : Tup E2 4) (count : Nat) :
    lowRecode 4 (bits l) count T = message count (interleaved l T) := by
  simp only [lowRecode,LinearMap.coe_mk,AddHom.coe_mk,funext (interleaved_eq l T)]

end
end Packed674.BEEP

end ScopePackedBEEPRecode

section ScopePackedBEEPSwitch



namespace Packed674.BEEP
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm6 Lvm6.UnifiedPot Lvm6.Balanced Adaptive Adaptive.DensePruning
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir LeanVM.Parameters Polynomial Finset
open Machine Machine.Future Wire
open scoped Classical
noncomputable section
set_option maxHeartbeats 450000
set_option maxRecDepth 5000
local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind

def highFour (b : ByteArray) := Array.ofFn fun i : Fin 4 => readE b (16*i.val)

def groupSeg (c t : Cursor) : Segment 1 :=
  ⟨digestBytes c.st ++ (c.pending ++ c.pi.extract c.k (c.k+8)),fun _ => t.st⟩

variable {L : Log} {c t : Cursor} {r : FE2}

theorem group_observed {price : Nat} (h : Success L (group price) c r t) :
    (groupSeg c t).Observed L price ∧ (groupSeg c t).fields = fun _ => r.toE2 := by
  obtain ⟨_,mem,paid,eq,_⟩ := group_ok h
  exact ⟨⟨⟨mem,True.intro⟩,paid⟩,funext fun _ => eq⟩

theorem combine_eq {k : Fin 3} (hk : k ≠ 2) {xs : Array Packed674.Sample} {high : ByteArray}
    {init out : MixState} (h : Success L (forIn xs init (combine (tree k) high r)) c out t) :
    out = xs.toList.foldl (mixStep (Basis.bits k) r (highFour high)) init := by
  have eb : (if tree k == .first then 15 else 11) = Basis.bits k := by
    fin_cases k <;> first | rfl | contradiction
  rw [← Array.forIn_toList] at h
  generalize xs.toList = ys at h ⊢
  induction ys generalizing c init with
  | nil => rw [List.forIn_nil] at h; exact (pure_ok h).1
  | cons a ys ih =>
    rw [List.forIn_cons] at h
    obtain ⟨step,u,hu,rest⟩ := success_bind h
    unfold combine at hu
    obtain ⟨rfl,rfl⟩ := pure_ok hu
    rw [List.foldl_cons]
    dsimp only at rest
    rw [eb] at rest
    exact ih rest

theorem group_clear {price : Nat} {p : Plan} {x : E2} {T : E2[X]} {ss : List Packed674.Sample}
    (h : Success L (group price) c r t) (clean : ¬FullBad L) (live : (book p L).failed = false)
    (assigned : (groupSeg c t).Assigned L p price (switchEvent x T ss)) :
    (fun _ => r.toE2) ∉ switchEvent x T ss := by
  obtain ⟨obs,eq⟩ := group_observed h
  rw [← eq]
  exact Segment.clear obs clean live assigned

end
end Packed674.BEEP

end ScopePackedBEEPSwitch
