import SixCheckpointFastDot

set_option autoImplicit false

namespace Lvm6.KBB.Four.Fast

open Lvm Lvm.E2V Lvm6.V Lvm6.Subfield32.Fast Finset

/-- Within one half, the virtual message for row x starts at word 17*(x+1).
The first two nibbles of the address select the two factors of the low-point
weight. The rest select the terminal polynomial word. -/
def messageBox (d₀ D B : ℕ) (a b d u v s w : ℕ → FE2) : FE2 :=
  let high := Array.ofFn (n := 18) fun c => sumRangeFE2 D fun j =>
    m2B (d (d₀+j)) (s (17*(d₀+j)+c.val))
  let mid := Array.ofFn (n := 19) fun c => sumRangeFE2 B fun j =>
    let n := 17*j+c.val
    m2B (m2B (b j) (v (n%16))) (high.getD (n/16) 0)
  sumRangeFE2 16 fun i => m2B (a i) (sumRangeFE2 17 fun l =>
    let n := 17*(i+1)+l
    m2B (m2B (w l) (u (n%16))) (mid.getD (n/16) 0))

def messageTerm (a b d u v s w : ℕ → FE2) (x l : ℕ) : FE2 :=
  let n := 17*(x+1)+l
  a (x%16) * b (x/16%16) * d (x/256) * w l * u (n%16) * v (n/16%16) * s (n/256)

private theorem tab {n : ℕ} (f : Fin n → FE2) (i : ℕ) (hi : i < n) :
    (Array.ofFn f).getD i 0 = f ⟨i,hi⟩ := by simp [Array.getD_eq_getD_getElem?,hi]

theorem messageBox_eq (d₀ D B : ℕ) (hB : B ≤ 16) (a b d u v s w : ℕ → FE2) :
    messageBox d₀ D B a b d u v s w =
      ∑ j ∈ range D, ∑ h ∈ range B, ∑ i ∈ range 16, ∑ l ∈ range 17,
        messageTerm a b d u v s w (256*(d₀+j)+16*h+i) l := by
  let G := fun i l h j => messageTerm a b d u v s w (256*(d₀+j)+16*h+i) l
  have swap : (∑ i ∈ range 16, ∑ l ∈ range 17, ∑ h ∈ range B, ∑ j ∈ range D, G i l h j) =
      ∑ j ∈ range D, ∑ h ∈ range B, ∑ i ∈ range 16, ∑ l ∈ range 17, G i l h j := by
    conv_lhs =>
      arg 2; ext i; arg 2; ext l; rw [sum_comm]
    conv_lhs =>
      arg 2; ext i; rw [sum_comm]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => by
      conv_lhs =>
        arg 2; ext i; rw [sum_comm]
      rw [sum_comm]
  change _ = ∑ j ∈ range D, ∑ h ∈ range B, ∑ i ∈ range 16, ∑ l ∈ range 17, G i l h j
  rw [← swap]
  unfold messageBox
  simp only [sumRangeFE2_eq, m2B_mul, mul_sum]
  refine sum_congr rfl fun i hi => sum_congr rfl fun l hl => ?_
  have hi' := mem_range.mp hi
  have hl' := mem_range.mp hl
  rw [tab _ _ (by omega)]
  simp only [mul_sum]
  refine sum_congr rfl fun h hh => ?_
  have hh' := mem_range.mp hh
  rw [tab _ _ (by omega)]
  simp only [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  unfold G messageTerm
  dsimp only
  let x := 256*(d₀+j)+16*h+i
  let n₀ := 17*(i+1)+l
  let n₁ := 17*h+n₀/16
  let adr := 17*(x+1)+l
  have ha : x%16 = i := by dsimp [x]; omega
  have hb : x/16%16 = h := by dsimp [x]; omega
  have hd : x/256 = d₀+j := by dsimp [x]; omega
  have hu : adr%16 = n₀%16 := by dsimp [adr,x,n₀]; omega
  have hv : adr/16%16 = n₁%16 := by dsimp [adr,x,n₁,n₀]; omega
  have hs : adr/256 = 17*(d₀+j)+n₁/16 := by dsimp [adr,x,n₁,n₀]; omega
  rw [ha,hb,hd,hu,hv,hs]
  ring

/-- The first eleven 256-row groups are full. Only twelve of the sixteen
middle-nibble values participate in the last group. -/
def messageRows (a b d u v s w : ℕ → FE2) : FE2 :=
  messageBox 0 11 16 a b d u v s w + messageBox 11 1 12 a b d u v s w

theorem messageRows_eq (a b d u v s w : ℕ → FE2) :
    messageRows a b d u v s w =
      ∑ x ∈ range 3008, ∑ l ∈ range 17, messageTerm a b d u v s w x l := by
  let G := fun x => ∑ l ∈ range 17, messageTerm a b d u v s w x l
  change _ = ∑ x ∈ range (2816+192), G x
  rw [sum_range_add,show 2816 = 11*256 from rfl, sum_range_mulK 11 256,
    show 192 = 12*16 from rfl, sum_range_mulK 12 16]
  simp only [messageRows,messageBox_eq _ _ _ (by decide : 16 ≤ 16),
    messageBox_eq _ _ _ (by decide : 12 ≤ 16),zero_add, sum_range_one, add_zero]
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro j _
    rw [show 256 = 16*16 from rfl, sum_range_mulK 16 16]
    exact sum_congr rfl fun h _ => sum_congr rfl fun i _ => by simp only [G, Nat.add_assoc]
  · exact sum_congr rfl fun h _ => sum_congr rfl fun i _ => by simp only [G,Nat.add_assoc]

/-- The extra contribution of group eleven goes in the same carry table. -/
def fusedRows (a b d u v s w : ℕ → FE2) : FE2 :=
  let high := Array.ofFn (n := 18) fun c => sumRangeFE2 11 fun j =>
    m2B (d j) (s (17*j+c.val))
  let edge := Array.ofFn (n := 18) fun c => high.getD c.val 0 + m2B (d 11) (s (187+c.val))
  let mid := Array.ofFn (n := 19) fun c => sumRangeFE2 16 fun j =>
    let n := 17*j+c.val
    m2B (m2B (b j) (v (n%16))) ((if j<12 then edge else high).getD (n/16) 0)
  sumRangeFE2 16 fun i => m2B (a i) (sumRangeFE2 17 fun l =>
    let n := 17*(i+1)+l
    m2B (m2B (w l) (u (n%16))) (mid.getD (n/16) 0))

/-- Precompute the three row products selected by the carry in 17*j+c. -/
def carryProducts (factor : ℕ → FE2) (entry : ℕ → ℕ → FE2) : Array (Array FE2) :=
  Array.ofFn (n := 16) fun j => Array.ofFn (n := 3) fun q => m2B (factor j.val) (entry j.val q.val)

private theorem readCarry (factor : ℕ → FE2) (entry : ℕ → ℕ → FE2) (j q : ℕ)
    (hj : j<16) (hq : q<3) :
    ((carryProducts factor entry).getD j #[]).getD q 0 = factor j * entry j q := by
  simp [carryProducts,Array.getD_eq_getD_getElem?,hj,hq,m2B_mul]

/-- Accumulate the six words of a product and reduce only once per row. -/
@[inline] def rowSum (n : ℕ) (f : ℕ → U6) : FE2 := sumU f 0 n

theorem rowSum_eq (n : ℕ) (f : ℕ → U6) :
    rowSum n f = sumRangeFE2 n (fun i => (f i).fin) := by
  simp only [rowSum, sumU_eq, Nat.sub_zero, ← List.range_eq_range', ← Lvm.E2V.sumF_eq_sum,
    Lvm.E2V.sumF_map_range, sumRangeFE2_eq]

def carriedRows (a b d u v s w : ℕ → FE2) : FE2 :=
  let high := Array.ofFn (n := 18) fun c => rowSum 11 fun j =>
    m2U (d j) (s (17*j+c.val))
  let edge := Array.ofFn (n := 18) fun c => high.getD c.val 0 + m2B (d 11) (s (187+c.val))
  let bs := carryProducts b fun j q => (if j<12 then edge else high).getD (j+q) 0
  let mid := Array.ofFn (n := 19) fun c => rowSum 16 fun j =>
    let z := j+c.val
    m2U (v (z%16)) ((bs.getD j #[]).getD (z/16) 0)
  let as := carryProducts a fun i q => mid.getD (i+1+q) 0
  sumRangeFE2 17 fun l => m2B (w l) (rowSum 16 fun i =>
    let z := i+1+l
    m2U (u (z%16)) ((as.getD i #[]).getD (z/16) 0))

theorem carriedRows_eq (a b d u v s w : ℕ → FE2) : carriedRows a b d u v s w = fusedRows a b d u v s w := by
  unfold carriedRows fusedRows
  simp only [rowSum_eq, fin_m2U]
  generalize Array.ofFn (n := 18) (fun c => sumRangeFE2 11 fun j => m2B (d j) (s (17*j+c.val))) = high
  generalize Array.ofFn (n := 18) (fun c => high.getD c.val 0 + m2B (d 11) (s (187+c.val))) = edge
  let bs := carryProducts b fun j q => (if j<12 then edge else high).getD (j+q) 0
  have mid (c : Fin 19) :
      (sumRangeFE2 16 fun j => m2B (v ((j+c.val)%16)) ((bs.getD j #[]).getD ((j+c.val)/16) 0)) =
      sumRangeFE2 16 (fun j => m2B (m2B (b j) (v ((17*j+c.val)%16)))
        ((if j<12 then edge else high).getD ((17*j+c.val)/16) 0)) := by
    rw [sumRangeFE2_eq,sumRangeFE2_eq]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    have hc := c.isLt
    rw [readCarry _ _ j _ hj' (by omega)]
    simp only [m2B_mul]
    rw [show (17*j+c.val)%16=(j+c.val)%16 by omega,
      show (17*j+c.val)/16=j+(j+c.val)/16 by omega]
    ring
  rw [show (Array.ofFn fun c : Fin 19 => sumRangeFE2 16 fun j =>
    m2B (v ((j+c.val)%16)) ((bs.getD j #[]).getD ((j+c.val)/16) 0)) =
    Array.ofFn (fun c : Fin 19 => sumRangeFE2 16 fun j => m2B (m2B (b j) (v ((17*j+c.val)%16)))
      ((if j<12 then edge else high).getD ((17*j+c.val)/16) 0)) from congrArg Array.ofFn (funext mid)]
  generalize Array.ofFn (fun c : Fin 19 => sumRangeFE2 16 fun j => m2B (m2B (b j) (v ((17*j+c.val)%16)))
    ((if j<12 then edge else high).getD ((17*j+c.val)/16) 0)) = m
  simp only [sumRangeFE2_eq,m2B_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => sum_congr rfl fun l hl => ?_
  have hi' := mem_range.mp hi
  have hl' := mem_range.mp hl
  rw [readCarry _ _ i _ hi' (by omega)]
  rw [show (17*(i+1)+l)%16=(i+1+l)%16 by omega,
    show (17*(i+1)+l)/16=i+1+(i+1+l)/16 by omega]
  ring

private theorem sumEdge (A B : ℕ → FE2) :
    (∑ j ∈ range 16, if j<12 then A j + B j else A j) =
      (∑ j ∈ range 16, A j) + ∑ j ∈ range 12, B j := by
  rw [show 16 = 12+4 from rfl, sum_range_add, sum_range_add A]
  have h₀ : (∑ j ∈ range 12, if j<12 then A j+B j else A j) = ∑ j ∈ range 12, (A j+B j) :=
    sum_congr rfl fun j hj => if_pos (mem_range.mp hj)
  have h₁ : (∑ j ∈ range 4, if 12+j<12 then A (12+j)+B (12+j) else A (12+j)) =
      ∑ j ∈ range 4, A (12+j) := sum_congr rfl fun j _ => if_neg (by omega)
  rw [h₀,h₁,sum_add_distrib]
  abel

theorem fusedRows_eq (a b d u v s w : ℕ → FE2) : fusedRows a b d u v s w = messageRows a b d u v s w := by
  simp only [fusedRows,messageRows,messageBox,sumRangeFE2_eq,m2B_mul, zero_add, sum_range_one, add_zero,
    ← sum_add_distrib, ← mul_add, mul_sum]
  refine sum_congr rfl fun i hi => sum_congr rfl fun l hl => ?_
  have hi' := mem_range.mp hi
  have hl' := mem_range.mp hl
  let c := (17*(i+1)+l)/16
  have hc : c < 19 := by dsimp [c]; omega
  change (17*(i+1)+l)/16 < 19 at hc
  rw [tab _ _ hc,tab _ _ hc,tab _ _ hc]
  apply congrArg (a i * ·)
  apply congrArg (w l * u ((17*(i+1)+l)%16) * ·)
  let A := fun j => b j * v ((17*j+c)%16) *
    ∑ d' ∈ range 11, d d' * s (17*d'+(17*j+c)/16)
  let B := fun j => b j * v ((17*j+c)%16) * (d 11 * s (187+(17*j+c)/16))
  trans ∑ j ∈ range 16, if j<12 then A j + B j else A j
  · apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    have ht : (17*j+c)/16<18 := by omega
    by_cases h : j<12
    · simp only [h,ite_true,A,B]
      rw [tab _ _ ht,tab _ _ ht,mul_add]
    · simp only [h,ite_false,A]
      rw [tab _ _ ht]
  · rw [sumEdge]
    apply congrArg₂ (· + ·) <;> apply sum_congr rfl <;> intro j hj
    all_goals have hj' := mem_range.mp hj
    all_goals have ht : (17*j+c)/16 < 18 := by omega
    all_goals rw [tab _ _ ht]

/-- Contract the three row nibbles of the opening and both low address
nibbles against the terminal polynomial. -/
def messageDot (r lo : List FE2) (s : Array FE2) (w : ℕ → FE2) : FE2 :=
  let wt := fun p : List FE2 => eqKernelAFB p
  let a := wt (r.take 4)
  let b := wt ((r.drop 4).take 4)
  let d := wt (r.drop 8)
  let u := wt (lo.take 4)
  let v := wt (lo.drop 4)
  carriedRows (a.getD · 0) (b.getD · 0) (d.getD · 0) (u.getD · 0) (v.getD · 0) (s.getD · 0) w

private theorem tab4 (p : List FE2) (hp : p.length = 4) (i : ℕ) (hi : i < 16) :
    (eqKernelAFB p).getD i 0 = eqAtF p i := by
  rw [eqKernelAFB_eq, eqKernelAF_getD, ite_eq_left (by rw [hp]; exact hi)]

private theorem split4 (p : List FE2) (hp : 4 ≤ p.length) (i : ℕ) :
    eqAtF p i = eqAtF (p.take 4) (i%16) * eqAtF (p.drop 4) (i/16) := by
  have ht : (p.take 4).length = 4 := by simp [hp]
  have h := eqAtF_append (p.take 4) (p.drop 4) i
  rw [List.take_append_drop,ht,eqAtF_mod (p.take 4) i,ht] at h
  exact h

theorem messageDot_eq (r lo : List FE2) (s : Array FE2) (w : ℕ → FE2)
    (hr : r.length = 12) (hu : lo.length = 8) :
    messageDot r lo s w =
      ∑ x ∈ range 3008, ∑ l ∈ range 17, eqAtF r x * w l *
        (eqAtF lo (17*(x+1)+l) * s.getD ((17*(x+1)+l)/256) 0) := by
  unfold messageDot
  rw [carriedRows_eq,fusedRows_eq,messageRows_eq]
  refine sum_congr rfl fun x hx => sum_congr rfl fun l _ => ?_
  have hx' := mem_range.mp hx
  let n := 17*(x+1)+l
  have h8 : (r.drop 4).length = 8 := by simp [hr]
  have hv : (lo.drop 4).length = 4 := by simp [hu]
  have hlo : eqAtF lo n = eqAtF (lo.take 4) (n%16) * eqAtF (lo.drop 4) (n/16%16) := by
    rw [split4 lo (by omega) n, eqAtF_mod (lo.drop 4) (n/16),hv]
    rfl
  have hrow := split4 r (by omega) x
  rw [split4 (r.drop 4) (by omega), List.drop_drop, Nat.div_div_eq_div_mul] at hrow
  unfold messageTerm
  dsimp only
  rw [tab4 (r.take 4) (by simp [hr]) _ (by omega),
    tab4 ((r.drop 4).take 4) (by simp [h8]) _ (by omega),
    tab4 (r.drop 8) (by simp [hr]) _ (by omega),
    tab4 (lo.take 4) (by simp [hu]) _ (by omega), tab4 (lo.drop 4) hv _ (by omega)]
  rw [hrow,hlo]
  ring

/-- The selected message rows on the physical stream sub-slots. -/
def streamWeight (r : List FE2) (w : ℕ → FE2) (X : List FE2) : FE2 :=
  ∑ t ∈ range 2, ∑ x ∈ range 3008, ∑ l ∈ range 17,
    (eqAtF [r.getD 12 0] t * eqAtF (r.take 12) x * w l) *
      eqAtF X (17*(x+1)+l+65536*SPB.streamSlotB t)

theorem messageTerminal (r lo hi s : List FE2) (w : ℕ → FE2)
    (hr : r.length = 13) (hlo : lo.length = 8) :
    m2B (halfSelHi r hi) (messageDot (r.take 12) lo s.toArray w) =
      dot8 (streamWeight r w) lo hi s := by
  let G := fun x l => eqAtF (r.take 12) x * w l *
    (eqAtF lo (17*(x+1)+l) * s.getD ((17*(x+1)+l)/256) 0)
  let H := fun t => eqAtF [r.getD 12 0] t * eqAtF hi (SPB.streamSlotB t)
  have hcell (t x l : ℕ) (hx : x<3008) (hl : l<17) :
      Six.Fast.cellDot lo hi s.toArray (17*(x+1)+l+65536*SPB.streamSlotB t) =
        eqAtF lo (17*(x+1)+l) * eqAtF hi (SPB.streamSlotB t) * s.getD ((17*(x+1)+l)/256) 0 := by
    let n := 17*(x+1)+l
    have hn : n < 65536 := by dsimp [n]; omega
    let slot := SPB.streamSlotB t
    have hh : (n+65536*slot)/65536 = slot := by omega
    have hm : (n+65536*slot)/256%256 = n/256 := by omega
    have he : eqAtF lo (n+65536*slot) = eqAtF lo n := by
      rw [eqAtF_mod lo (n+65536*slot),eqAtF_mod lo n,hlo]
      apply congrArg; omega
    unfold Six.Fast.cellDot
    simp only [m2B_mul,eqAtFB_eq,getD_toArrayF]
    rw [hh,hm,he]
  have hterm (t x l : ℕ) (hx : x<3008) (hl : l<17) :
      (eqAtF [r.getD 12 0] t * eqAtF (r.take 12) x * w l) *
        dot8 (fun X => eqAtF X (17*(x+1)+l+65536*SPB.streamSlotB t)) lo hi s =
        H t * G x l := by
    rw [← Six.Fast.cellDot_eq _ _ _ hlo, hcell _ _ _ hx hl]
    simp only [G,H]; ring
  unfold streamWeight
  rw [m2B_mul, messageDot_eq (r.take 12) lo s.toArray w (by simp [hr]) hlo]
  simp only [getD_toArrayF, dot8_finsum,dot8_mul_left]
  change halfSelHi r hi * (∑ x ∈ range 3008, ∑ l ∈ range 17, G x l) = _
  have E := sum_congr (s₁ := range 2) rfl fun t _ => sum_congr (s₁ := range 3008) rfl fun x hx =>
    sum_congr (s₁ := range 17) rfl fun l hl => hterm t x l (mem_range.mp hx) (mem_range.mp hl)
  rw [E]
  simp only [← mul_sum, ← sum_mul]
  apply congrArg (· * _)
  simp only [H,halfSelHi,m2B_mul,eqAtFB_eq,Finset.sum_range_succ, Finset.sum_range_zero, zero_add]

end Lvm6.KBB.Four.Fast
