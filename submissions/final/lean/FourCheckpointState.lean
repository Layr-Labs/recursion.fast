import FourCheckpointMessage

set_option autoImplicit false

namespace Lvm6.KBB.Four.Fast
open Lvm Lvm.E2V Lvm6.V Lvm6.VBMulti Lvm6.Subfield32.Fast Finset

/-- Sums over the low byte, reused by every high row and every lane. -/
structure LowRow where
  same : FE2
  storedEdge : FE2
  next : FE2
  nextEdge : FE2
  carry : FE2

def lowRow (p u : ℕ → FE2) : LowRow :=
  let same := fun z => m2B (p z) (u z)
  let shifted := fun z => m2B (p z) (u (z+1))
  let top := sumRangeFE2 64 fun i => same (192+i)
  let bottom := sumRangeFE2 192 shifted
  ⟨sumRangeFE2 192 same + top,top,bottom + sumRangeFE2 63 (fun i => shifted (192+i)),
    bottom,m2B (p 255) (u 0)⟩

private theorem low_same (p u : ℕ → FE2) :
    (lowRow p u).same = ∑ z ∈ range 256, p z * u z := by
  rw [show 256 = 192+64 from rfl, sum_range_add]
  simp only [lowRow,sumRangeFE2_eq,m2B_mul]

private theorem low_next (p u : ℕ → FE2) :
    (lowRow p u).next = ∑ z ∈ range 255, p z * u (z+1) := by
  rw [show 255 = 192+63 from rfl, sum_range_add]
  simp only [lowRow,sumRangeFE2_eq,m2B_mul]

/-- Row factor for a stored output at row 3008 or later of each half. -/
def storedChunk (low : LowRow) (t : ℕ) : FE2 :=
  if t%16 < 11 then 0 else if t%16 = 11 then low.storedEdge else low.same

/-- Row factor for the input at the next row. Only a full low byte can
carry into the next group. -/
def shiftedChunk (low : LowRow) (t : ℕ) (v vNext : FE2) : FE2 :=
  if t%16 < 11 then m2B low.next v + m2B low.carry vNext
  else if t%16 = 11 then m2B low.nextEdge v else 0

theorem storedChunk_eq (p u : ℕ → FE2) (t : ℕ) :
    storedChunk (lowRow p u) t = ∑ z ∈ range 256,
      if 3008 ≤ 256*(t%16)+z then p z * u z else 0 := by
  unfold storedChunk
  split_ifs with h e
  · exact (sum_eq_zero fun z hz => if_neg (by have := mem_range.mp hz; omega)).symm
  · rw [show 256 = 192+64 from rfl, sum_range_add]
    rw [sum_eq_zero (s := range 192) (fun z hz => if_neg (by have := mem_range.mp hz; omega)),zero_add]
    simp only [lowRow,sumRangeFE2_eq,m2B_mul]
    exact sum_congr rfl fun z _ => (if_pos (by omega)).symm
  · rw [low_same]
    exact sum_congr rfl fun z _ => (if_pos (by omega)).symm

theorem shiftedChunk_eq (p u : ℕ → FE2) (t : ℕ) (v vNext : FE2) :
    shiftedChunk (lowRow p u) t v vNext = ∑ z ∈ range 256,
      if 256*(t%16)+z < 3008 then p z * u ((z+1)%256) * (if z=255 then vNext else v) else 0 := by
  unfold shiftedChunk
  split_ifs with h e
  · rw [show 256 = 255+1 from rfl, sum_range_succ, low_next]
    simp only [m2B_mul,lowRow, sum_mul]
    apply congrArg₂ (· + ·)
    · apply sum_congr rfl
      intro z hz
      have hz' := mem_range.mp hz
      rw [if_pos (by omega),if_neg (by omega),Nat.mod_eq_of_lt (by omega)]
    · rw [if_pos (by omega)]
      simp
  · rw [show 256 = 192+64 from rfl, sum_range_add]
    rw [sum_eq_zero (s := range 64) (fun z _ => if_neg (by omega)),add_zero]
    simp only [m2B_mul,lowRow,sumRangeFE2_eq,sum_mul]
    apply sum_congr rfl
    intro z hz
    have hz' := mem_range.mp hz
    rw [if_pos (by omega),if_neg (by omega),Nat.mod_eq_of_lt (by omega)]
  · exact (sum_eq_zero fun z _ => if_neg (by omega)).symm

/-- The eight entries of each table correspond to the bottom three slot bits.
Each entry uses all 32 high row indices from the terminal polynomial. -/
structure StateRows where
  checkpoint : Array FE2
  output : Array FE2
  shifted : Array FE2

def stateRows (p u h : ℕ → FE2) (s : Array FE2) : StateRows :=
  let low := lowRow p u
  let build := fun (f : ℕ → ℕ → FE2) => Array.ofFn (n := 8) fun (c : Fin 8) =>
    sumRangeFE2 32 fun t => m2B (h t) (f t (32*c.val+t))
  ⟨build (fun _ i => m2B low.same (s.getD i 0)),
    build (fun t i => m2B (storedChunk low t) (s.getD i 0)),
    build (fun t i => shiftedChunk low t (s.getD i 0) (s.getD (i+1) 0))⟩

/-- High-row sums before, at and after the output boundary in both halves. -/
def highRowParts (low : LowRow) (h : ℕ → FE2) (s : Array FE2) (c : ℕ) : FE2 × FE2 × FE2 :=
  let sectionSum := fun (keep : ℕ → Bool) (shift : ℕ) =>
    rowSum 32 fun t => if keep t then m2U (h t) (s.getD (32*c+t+shift) 0) else U6.zero
  let before := sectionSum (fun t => decide (t%16<11)) 0
  let edge := sectionSum (fun t => decide (t%16=11)) 0
  let after := sectionSum (fun t => decide (11<t%16)) 0
  let carry := sectionSum (fun t => decide (t%16<11)) 1
  (m2B low.same ((before+edge)+after), m2B low.storedEdge edge + m2B low.same after,
    (m2B low.next before + m2B low.carry carry) + m2B low.nextEdge edge)

theorem highRowParts_eq (low : LowRow) (h : ℕ → FE2) (s : Array FE2) (c : ℕ) :
    highRowParts low h s c =
      (sumRangeFE2 32 (fun t => m2B (h t) (m2B low.same (s.getD (32*c+t) 0))),
       sumRangeFE2 32 (fun t => m2B (h t) (m2B (storedChunk low t) (s.getD (32*c+t) 0))),
       sumRangeFE2 32 (fun t => m2B (h t) (shiftedChunk low t (s.getD (32*c+t) 0)
          (s.getD (32*c+t+1) 0)))) := by
  simp only [highRowParts,rowSum_eq,apply_ite U6.fin,fin_m2U,fin_zero,sumRangeFE2_eq,m2B_mul,decide_eq_true_eq,Nat.add_zero,
    mul_add,mul_sum,← sum_add_distrib,Prod.mk.injEq]
  refine ⟨sum_congr rfl ?_,sum_congr rfl ?_,sum_congr rfl ?_⟩ <;> intro t _
  all_goals
    by_cases hlt : t%16 < 11
    · have hne : t%16 ≠ 11 := by omega
      have hng : ¬11 < t%16 := by omega
      simp only [storedChunk,shiftedChunk,hlt,hne,hng,ite_true,ite_false,m2B_mul]; ring
    · by_cases he : t%16 = 11
      · have hng : ¬11<t%16 := by omega
        simp only [storedChunk,shiftedChunk,hlt,he,hng,lt_self_iff_false,ite_false,ite_true,m2B_mul]; ring
      · have hgt : 11<t%16 := by omega
        simp only [storedChunk,shiftedChunk,hlt,he,hgt,ite_true,ite_false,m2B_mul]; ring

/-- Four 64-row groups share the same low-coordinate products. -/
def lowBlocks (p u P U : ℕ → FE2) : LowRow :=
  let same := sumRangeFE2 64 fun i => m2B (p i) (u i)
  let next := sumRangeFE2 63 fun i => m2B (p i) (u (i+1))
  let carry := m2B (p 63) (u 0)
  let both := fun k => m2B (P k) (U k)
  let endSame := m2B same (both 3)
  let bottom := sumRangeFE2 3 fun k => m2B next (both k) + m2B carry (m2B (P k) (U (k+1)))
  ⟨m2B same (sumRangeFE2 3 both) + endSame,endSame,
    bottom + m2B next (both 3),bottom,m2B carry (m2B (P 3) (U 0))⟩

private theorem congrArg5Low (a b c d e A B C D E : FE2)
    (h₁ : a=A) (h₂ : b=B) (h₃ : c=C) (h₄ : d=D) (h₅ : e=E) :
    LowRow.mk a b c d e = LowRow.mk A B C D E := by
  subst_vars
  rfl

set_option maxHeartbeats 900000 in
private theorem lowBlocks_eq (p u P U a b : ℕ → FE2)
    (pa : ∀ i<256, a i = p (i%64)*P (i/64))
    (ub : ∀ i<256, b i = u (i%64)*U (i/64)) :
    lowBlocks p u P U = lowRow a b := by
  let S := fun k => ∑ i ∈ range 64, a (64*k+i)*b (64*k+i)
  let T := fun k => ∑ i ∈ range 63, a (64*k+i)*b (64*k+i+1)
  have same (k : ℕ) (hk : k<4) :
      (∑ i ∈ range 64, p i*u i) * (P k*U k) = S k := by
    rw [sum_mul]
    refine sum_congr rfl fun i hi => ?_
    have h := mem_range.mp hi
    rw [pa _ (by omega),ub _ (by omega),show (64*k+i)%64=i by omega,
      show (64*k+i)/64=k by omega]
    ring
  have next (k : ℕ) (hk : k<4) :
      (∑ i ∈ range 63, p i*u (i+1)) * (P k*U k) = T k := by
    rw [sum_mul]
    refine sum_congr rfl fun i hi => ?_
    have h := mem_range.mp hi
    rw [pa _ (by omega),ub _ (by omega),show (64*k+i)%64=i by omega,
      show (64*k+i)/64=k by omega,show (64*k+i+1)%64=i+1 by omega,
      show (64*k+i+1)/64=k by omega]
    ring
  have bottom : (∑ k ∈ range 3, ((∑ i ∈ range 63, p i*u (i+1)) * (P k*U k) +
      (p 63*u 0)*(P k*U (k+1)))) = ∑ i ∈ range 192, a i*b (i+1) := by
    rw [show 192=3*64 by rfl,sum_range_mulK]
    refine sum_congr rfl fun k hk => ?_
    have hh := mem_range.mp hk
    rw [next k (by omega)]
    conv_rhs => rw [show 64=63+1 by rfl,sum_range_succ]
    apply congrArg (T k + ·)
    rw [pa _ (by omega),ub _ (by omega),show (64*k+63)%64=63 by omega,
      show (64*k+63)/64=k by omega,show (64*k+63+1)%64=0 by omega,
      show (64*k+63+1)/64=k+1 by omega]
    ring
  have botSame : (∑ i ∈ range 64, p i*u i)*(∑ k ∈ range 3, P k*U k) =
      ∑ i ∈ range 192, a i*b i := by
    rw [mul_sum,show 192=3*64 by rfl,sum_range_mulK]
    exact sum_congr rfl fun k hk => same k (by have := mem_range.mp hk; omega)
  have botNext := bottom
  have thirdSame := same 3 (by decide)
  have thirdNext := next 3 (by decide)
  dsimp only [S,T] at thirdSame thirdNext
  have carried : (p 63*u 0)*(P 3*U 0) = a 255 * b 0 := by
    rw [pa 255 (by decide),ub 0 (by decide)]
    change (p 63*u 0)*(P 3*U 0) = (p 63*P 3)*(u 0*U 0)
    ring
  simp only [lowBlocks,lowRow,sumRangeFE2_eq,m2B_mul]
  exact congrArg5Low _ _ _ _ _ _ _ _ _ _
    (congrArg₂ (·+·) botSame thirdSame) thirdSame (congrArg₂ (·+·) botNext thirdNext)
    botNext carried

def stateWithLow (low : LowRow) (h : ℕ → FE2) (s : Array FE2) : StateRows :=
  let rows := Array.ofFn (n := 8) fun c => highRowParts low h s c.val
  ⟨rows.map Prod.fst,rows.map (·.2.1),rows.map (·.2.2)⟩

theorem stateWithLow_eq (p u h : ℕ → FE2) (s : Array FE2) :
    stateWithLow (lowRow p u) h s = stateRows p u h s := by
  simp only [stateWithLow,Array.map_ofFn,Function.comp_def,highRowParts_eq,stateRows]

inductive StatePart where
  | checkpoint
  | output
  | shifted

def StateRows.read (rows : StateRows) (part : StatePart) : Array FE2 :=
  match part with
  | .checkpoint => rows.checkpoint
  | .output => rows.output
  | .shifted => rows.shifted

def StatePart.includes (part : StatePart) (x : ℕ) : Bool :=
  match part with
  | .checkpoint => true
  | .output => decide (3008 ≤ x%4096)
  | .shifted => decide (x%4096 < 3008)

def StatePart.offset : StatePart → ℕ
  | .shifted => 1
  | _ => 0

private theorem tab {n : ℕ} (f : Fin n → FE2) (i : ℕ) (hi : i < n) :
    (Array.ofFn f).getD i 0 = f ⟨i,hi⟩ := by simp [Array.getD_eq_getD_getElem?,hi]

/-- The selected entry is the sum over every included row after its low
eight bits have been contracted against the verifier point. -/
theorem stateRead (part : StatePart) (p u h : ℕ → FE2) (s : Array FE2) (c : ℕ) (hc : c < 8) :
    ((stateRows p u h s).read part).getD c 0 =
      ∑ x ∈ range 8192, if part.includes x then
        (p (x%256) * h (x/256)) * u ((x+part.offset)%256) *
          s.getD (32*c+(x+part.offset)/256) 0 else 0 := by
  let fold (f : ℕ → ℕ → FE2) := ∑ t ∈ range 32, h t * f t (32*c+t)
  let L := lowRow p u
  let f := match part with
    | .checkpoint => fun (_ i : ℕ) => L.same * s.getD i 0
    | .output => fun t i => storedChunk L t * s.getD i 0
    | .shifted => fun t i => shiftedChunk L t (s.getD i 0) (s.getD (i+1) 0)
  have he : ((stateRows p u h s).read part).getD c 0 = fold f := by
    cases part <;> simp only [stateRows,StateRows.read,tab _ _ hc,fold,f,L,sumRangeFE2_eq,m2B_mul]
  rw [he,show 8192 = 32*256 from rfl,sum_range_mulK 32 256]
  unfold fold
  apply sum_congr rfl
  intro t ht
  have ht' := mem_range.mp ht
  have coords (z : ℕ) (hz : z < 256) :
      (256*t+z)%256=z ∧ (256*t+z)/256=t ∧ (256*t+z)%4096=256*(t%16)+z := by omega
  cases part with
  | checkpoint =>
    simp only [f,L,low_same,sum_mul,mul_sum,StatePart.includes,ite_true,StatePart.offset,Nat.add_zero]
    refine sum_congr rfl fun z hz => ?_
    obtain ⟨a,b,_⟩ := coords z (mem_range.mp hz)
    rw [a,b]; ring
  | output =>
    simp only [f,L,storedChunk_eq,sum_mul,mul_sum,StatePart.includes,decide_eq_true_eq,
      StatePart.offset,Nat.add_zero]
    refine sum_congr rfl fun z hz => ?_
    obtain ⟨a,b,d⟩ := coords z (mem_range.mp hz)
    rw [a,b,d]
    split_ifs <;> ring
  | shifted =>
    simp only [f,L,shiftedChunk_eq,mul_sum,StatePart.includes,decide_eq_true_eq,StatePart.offset]
    refine sum_congr rfl fun z hz => ?_
    have hz' := mem_range.mp hz
    obtain ⟨a,b,d⟩ := coords z hz'
    rw [a,b,d]
    split_ifs with hv hlast
    all_goals first | rw [show (256*t+z+1)%256 = (z+1)%256 by omega] | skip
    all_goals first | rw [show (256*t+z+1)/256 = t+1 by omega, Nat.add_assoc] | skip
    all_goals first | rw [show (256*t+z+1)/256 = t by omega] | skip
    all_goals ring

/-- The state cells of a physical sub-slot. The last 512 rows of each
sub-slot read their half-zero copies. -/
def stateWeight {F : Type} [Field F] (part : StatePart) (slot : ℕ) (r X : List F) : F :=
  ∑ x ∈ range 8192, (if part.includes x then eqAtF r x else 0) *
    eqAtF X (Dup.dupAddr (8192*slot+x+part.offset))

private theorem pushedCell (lo hi s : List FE2) (hlo : lo.length = 8) {slot x : ℕ}
    (hs : slot<225) (hx : x<8192) :
    Six.Fast.cellDot lo hi s.toArray (Dup.dupAddr (8192*slot+x)) =
      eqAtF lo x * eqAtF hi (slot/8) * (pushSA s.toArray).getD (32*(slot%8)+x/256) 0 := by
  let j := 32*(slot%8)+x/256
  have hj : j<256 := by dsimp [j]; omega
  have hpt (n : ℕ) (he : n%256 = x%256) : eqAtF lo n = eqAtF lo x := by
    rw [eqAtF_mod lo n,eqAtF_mod lo x,hlo]; exact congrArg _ he
  unfold Six.Fast.cellDot Dup.dupAddr pushSA
  simp only [m2B_mul,eqAtFB_eq]
  rw [tab _ _ hj]
  dsimp only
  by_cases hv : 7680 ≤ x
  · rw [if_pos (by omega),if_pos (by omega)]
    rw [hpt _ (by omega)]
    rw [show (8192*slot+x-4096)/65536 = slot/8 by omega,
      show (8192*slot+x-4096)/256%256 = 32*(slot%8)+x/256-16 by omega]
  · rw [if_neg (by omega),if_neg (by omega)]
    rw [hpt _ (by omega)]
    rw [show (8192*slot+x)/65536 = slot/8 by omega,
      show (8192*slot+x)/256%256 = 32*(slot%8)+x/256 by omega]

private theorem eqTab (p : List FE2) (i : ℕ) (hi : i < 2^p.length) :
    (eqKernelAFB p).getD i 0 = eqAtF p i := by
  rw [eqKernelAFB_eq,eqKernelAF_getD,ite_eq_left hi]

private def partTable (p : List FE2) (n i : ℕ) : FE2 := (eqArrB n p).getD i 0

private theorem splitByte (p : List FE2) (hp : p.length=8) {i : ℕ} (hi : i<256) :
    (eqKernelAFB p).getD i 0 = partTable (p.take 6) 6 (i%64) * partTable (p.drop 6) 2 (i/64) := by
  have ht : (p.take 6).length=6 := by simp [hp]
  rw [eqTab p _ (by simpa [hp] using hi),partTable,partTable,eqArrB_getD _ (by omega),
    eqArrB_getD _ (by omega)]
  have he := eqAtF_append (p.take 6) (p.drop 6) i
  rw [List.take_append_drop,ht,eqAtF_mod (p.take 6) i,ht] at he
  exact he

def finishLow (same next carry : FE2) (P U : ℕ → FE2) : LowRow :=
  let both := fun k => m2B (P k) (U k)
  let endSame := m2B same (both 3)
  let bottom := sumRangeFE2 3 fun k => m2B next (both k) + m2B carry (m2B (P k) (U (k+1)))
  ⟨m2B same (sumRangeFE2 3 both) + endSame,endSame,
    bottom + m2B next (both 3),bottom,m2B carry (m2B (P 3) (U 0))⟩

private theorem sixCorr (r u : List FE2) (hr : r.length=6) (hu : u.length=6) (d : ℕ) :
    corrAFB (corrTabF r u) d = ∑ z ∈ range 64,
      partTable r 6 z * partTable u 6 ((z+d)%64) := by
  rw [corrAFB_eq,corrAF_eq _ _ hr hu,corrGF,sumF_map_range]
  simp [partTable,eqArrB,hr,hu,eqKernelAFB_eq]

def correlatedLow (r u R U : List FE2) : LowRow :=
  let weights := corrTabF r u
  let common := corrAFB weights 0
  let wrap := m2B (eqAtFB r 63) (eqAtFB u 0)
  let shifted := corrAFB weights 1 + wrap
  let a := eqArrB 2 R
  let b := eqArrB 2 U
  finishLow common shifted wrap (a.getD · 0) (b.getD · 0)

private theorem correlatedLow_eq (r u R U : List FE2) (hr : r.length=6) (hu : u.length=6) :
    correlatedLow r u R U = lowBlocks (partTable r 6) (partTable u 6)
       (partTable R 2) (partTable U 2) := by
  let a := partTable r 6
  let b := partTable u 6
  have wrap : m2B (eqAtFB r 63) (eqAtFB u 0) = m2B (a 63) (b 0) := by
    simp [a,b,partTable,eqAtFB_eq,eqArrB_getD (n := 6) r (i := 63) (by decide),
      eqArrB_getD (n := 6) u (i := 0) (by decide)]
  have same : corrAFB (corrTabF r u) 0 = sumRangeFE2 64 (fun z => m2B (a z) (b z)) := by
    rw [sixCorr r u hr hu,sumRangeFE2_eq]
    exact sum_congr rfl fun z hz => by simp [a,b,Nat.mod_eq_of_lt (mem_range.mp hz),m2B_mul]
  have next : corrAFB (corrTabF r u) 1 + m2B (a 63) (b 0) =
      sumRangeFE2 63 (fun z => m2B (a z) (b (z+1))) := by
    rw [sixCorr r u hr hu,show 64=63+1 from rfl,sum_range_succ,sumRangeFE2_eq]
    change ((∑ z ∈ range 63, a z*b ((z+1)%64)) + a 63*b 0) + m2B (a 63) (b 0) = _
    rw [m2B_mul,add_assoc,CharTwo.add_self_eq_zero,add_zero]
    exact sum_congr rfl fun z hz => by
      rw [m2B_mul,Nat.mod_eq_of_lt (by have := mem_range.mp hz; omega)]
  simp only [correlatedLow,same,wrap,next]
  rfl

def byteLow (r lo : List FE2) : LowRow :=
  correlatedLow (r.take 6) (lo.take 6) (r.drop 6) (lo.drop 6)

private theorem byteLow_eq (r lo : List FE2) (hr : r.length=8) (hl : lo.length=8) :
    byteLow r lo = lowRow ((eqKernelAFB r).getD · 0) ((eqKernelAFB lo).getD · 0) := by
  rw [byteLow, correlatedLow_eq _ _ _ _ (by simp [hr]) (by simp [hl])]
  exact lowBlocks_eq _ _ _ _ _ _ (fun _ hi => splitByte r hr hi) (fun _ hi => splitByte lo hl hi)

def pointRows (r lo : List FE2) (sP : Array FE2) : StateRows :=
  let h := eqKernelAFB (r.drop 8)
  stateWithLow (byteLow (r.take 8) lo) (h.getD · 0) sP

theorem stateTerminal (part : StatePart) (slot : ℕ) (hs : slot < 225) (r lo hi s : List FE2)
    (hr : r.length = 13) (hlo : lo.length = 8) :
    m2B (eqAtFB hi (slot/8)) (((pointRows r lo (pushSA s.toArray)).read part).getD (slot%8) 0) =
      dot8 (stateWeight part slot r) lo hi s := by
  rw [m2B_mul,eqAtFB_eq,pointRows,byteLow_eq _ _ (by simp [hr]) hlo,stateWithLow_eq,stateRead _ _ _ _ _ _ (by omega),mul_sum]
  unfold stateWeight
  simp only [dot8_finsum,dot8_mul_left]
  refine sum_congr rfl fun x hx => ?_
  have hx' := mem_range.mp hx
  have h8 : (r.take 8).length = 8 := by simp [hr]
  have h5 : (r.drop 8).length = 5 := by simp [hr]
  by_cases inc : part.includes x
  swap
  · simp only [inc,ite_false,zero_mul,mul_zero,Bool.false_eq_true]
  have hnext : x+part.offset < 8192 := by
    cases part <;> simp [StatePart.includes,StatePart.offset] at inc ⊢ <;> omega
  simp only [inc,ite_true]
  rw [eqTab (r.take 8) _ (by rw [h8]; omega), eqTab (r.drop 8) _ (by rw [h5]; omega),
    eqTab lo _ (by rw [hlo]; omega), ← Six.Fast.cellDot_eq _ _ _ hlo]
  rw [Nat.add_assoc (8192*slot), pushedCell _ _ _ hlo hs hnext]
  have hp := eqAtF_append (r.take 8) (r.drop 8) x
  rw [List.take_append_drop,h8,eqAtF_mod (r.take 8) x,h8] at hp
  rw [hp,eqAtF_mod lo (x+part.offset),hlo]
  ring

end Lvm6.KBB.Four.Fast
