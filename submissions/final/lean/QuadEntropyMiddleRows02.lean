import QuadEntropyMiddleBound
import QuadEntropyMiddleTotals
section PackedArithmetic
-- Explicit Nat operations in the packed checks keep long arithmetic expressions
-- directly reducible by the kernel.
local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub
local infixl:70 " *ₙ " => Nat.mul
local infixl:70 " /ₙ " => Nat.div

section SourceQuadEntropyMiddleShift
namespace Quad.Tasks.Inner.Exposure.Middle
open Entropy
open scoped Classical
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
namespace Prefix
def extra (P:Shape) (s ℓ:Nat):=P.δ-P.defect (s+ℓ-1)
def Improved (P:Shape) (L:Line) (p:Nat→Nat→Nat→Prop) :=
  ∀ J e r ℓ m U,ℓ≤r→ℓ≤P.k-L.s→ r+e≤L.D-P.δ→p (L.s+ℓ) m U →
    J-ℓ+U < (m+1)*(r+P.δ-ℓ) →
      L.bound J e * (r+extra P L.s ℓ).choose ℓ≤J.choose ℓ*m
theorem improved (f:Nat→Nat) (i:Fin count) (M U c:Nat) :
    Improved P (broaden (line f i) M U c) (prior f (short i.val)):=by
  intro J e r ℓ m V hr hl he hp hv
  change ℓ≤4096-short i.val at hl
  change r+e≤step f i.val-P.δ at he
  let R:=r+extra P (short i.val) ℓ
  have hℓ:ℓ≤R:=hr.trans (Nat.le_add_right _ _)
  by_cases h0:ℓ=0
  · change prior f (short i.val) (short i.val+ℓ) m V at hp
    have:=hp.1
    lia
  have hd : ∀ u < ℓ,P.defect (short i.val+u)+R≤step f i.val-e:=by
    intro u hu
    have hmon:P.defect (short i.val+u)≤P.defect (short i.val+ℓ-1) :=
      min_le_min le_rfl (Nat.add_le_add_left (Nat.div_le_div_right
        (Nat.mul_le_mul_left _ (by lia))) _)
    have hδ:P.defect (short i.val+ℓ-1)≤P.δ:=min_le_left _ _
    unfold R extra
    lia
  have ha:J-ℓ+V < (m+1)*(step f i.val-e-ℓ) :=
    hv.trans_le (Nat.mul_le_mul_left _ (by lia))
  exact (Nat.mul_le_mul_right _ (Nat.find_min' (feasible f i.val J e)
    ⟨R,ℓ,hℓ,by lia,hd,.inr ⟨m,V,hp,ha,le_rfl⟩⟩)).trans (Nat.div_mul_le_self _ _)
-- The lower estimate already vanishes at both endpoints. For the
-- upper estimate the product vanishes exactly when j = 0 or j = n.
private def upperBin (g:Logs) (n j:Nat) : Nat :=
  cond (Nat.beq (Nat.mul j (Nat.xor j n)) 0) 0
    (Nat.sub (Nat.sub (Nat.mul n (g.hi n)) (Nat.mul j (g.lo j)))
      (Nat.mul (Nat.sub n j) (g.lo (Nat.sub n j))))
-- For a loss term, a larger upper bound only strengthens the check.
-- This formula uniformly covers both endpoints and all interior indices.
private def upperLoss (g:Logs) (n j:Nat) : Nat :=
  Nat.sub (Nat.sub (Nat.mul n (g.hi n)) (Nat.mul j (g.lo j)))
    (Nat.mul (Nat.sub n j) (g.lo (Nat.sub n j)))
private theorem bup_le_upperLoss (g:Logs) (n j:Nat) : g.bup n j ≤ upperLoss g n j := by
  unfold Logs.bup
  split
  · exact Nat.zero_le _
  · exact le_rfl
private def lowerBin (g:Logs) (n j:Nat) : Nat :=
    (Nat.sub (Nat.sub (Nat.sub (Nat.mul n (g.lo n)) (Nat.mul j (g.hi j)))
      (Nat.mul (Nat.sub n j) (g.hi (Nat.sub n j)))) (g.hi (Nat.add n 1)))
private theorem upperBin_eq (g:Logs) (n j:Nat) : upperBin g n j=g.bup n j:=by
  have hx : j ^^^ n = 0 ↔ j=n := by
    constructor
    · intro h
      calc
        j = j ^^^ (j ^^^ n) := by rw [h,Nat.xor_zero]
        _ = n := by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
    · rintro rfl
      exact Nat.xor_self _
  have hz : Nat.mul j (Nat.xor j n) = 0 ↔ j=0 ∨ j=n := by
    change j * (j ^^^ n) = 0 ↔ _
    rw [Nat.mul_eq_zero,hx]
  simp only [upperBin,Logs.bup,Bool.cond_eq_ite,Nat.beq_eq,hz]
  split <;> rfl
private theorem lowerBin_eq (g:Logs) (n j:Nat) : lowerBin g n j=g.chooseLo n j:=by
  have h : n * g.lo n ≤ n * g.hi n := by
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · simp
    exact Nat.mul_le_mul_left n ((Nat.pow_le_pow_iff_right (by decide:1<2)).mp
      ((g.lower n hn).trans (g.upper n)))
  change n*g.lo n - j*g.hi j - (n-j)*g.hi (n-j) - g.hi (n+1) = _
  unfold Logs.chooseLo Logs.bdown
  split
  · next hs =>
      rcases hs with rfl|rfl <;> simp [Nat.sub_eq_zero_of_le h]
  · rfl

-- Truncated subtraction computes the maximum without a branch.
private def packedMax (a b:Nat):Nat := Nat.add a (Nat.sub b a)
private theorem packedMax_eq (a b:Nat):packedMax a b = max a b:=add_tsub_eq_max

def baseTest (g:Logs) (W:RowData) (G y u:Nat):Bool :=
  let e0:=W.rmax -ₙ u
  let e1:=W.rmax -ₙ W.K
  let p:=upperLoss g y W.K *ₙ W.d +ₙ G *ₙ W.d
  let q:=g.hi W.d *ₙ W.d
  let a:=64 *ₙ W.K *ₙ (g.Q *ₙ W.d)
  let b:=G +ₙ g.lo (packedMax 1 e0) *ₙ W.d
  (Nat.ble (W.K) (u) &&
      Nat.ble (W.K) (y) &&
      Nat.ble (p +ₙ q *ₙ e1) (a +ₙ b *ₙ e1) &&
      (Nat.ble (p +ₙ q *ₙ e0) (a +ₙ b *ₙ e0) || Nat.ble (p +ₙ q *ₙ e0) (lowerBin g u W.K *ₙ W.d +ₙ (a +ₙ b *ₙ e0))))
def nested (P:Shape) (g:Logs) (W:RowData) (G y u:Nat)
    (z:Nat × Nat × Nat):Bool :=
  let r:=cut P y z
  let e:=W.rmax-u
  let loss:=upperLoss g y z.1 + g.hi z.2.1
  let supply:=64*W.K*g.Q+lowerBin g (r+extra P (P.k-W.K) z.1) z.1
  (Nat.ble (0+1) (z.1) &&
      Nat.ble (z.1) (W.K) &&
      Nat.ble (z.1) (y) &&
      Nat.ble (r) (u) &&
      Nat.ble (loss) (supply) &&
      Nat.ble (G*W.d+g.hi W.d*e*W.d) (g.lo e*e*W.d + (G*e+W.d*(supply-loss))))
private theorem baseTest_sound {g:Logs} {W:RowData} {G y u:Nat}
    (h:baseTest g W G y u=true) : fullBasis g W G y u=true := by
  simp only [baseTest,packedMax_eq,lowerBin_eq,fullBasis,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq,
    decide_eq_true_eq,and_assoc] at h ⊢
  have hp := Nat.mul_le_mul_right W.d (bup_le_upperLoss g y W.K)
  exact ⟨h.1,h.2.1,
    (Nat.add_le_add_right (Nat.add_le_add_right hp _) _).trans h.2.2.1,
    (Nat.add_le_add_right (Nat.add_le_add_right hp _) _).trans
      (h.2.2.2.elim (fun h' => h'.trans (Nat.le_add_left _ _)) id)⟩
def splits (P:Shape) (g:Logs) (W:RowData) (G y:Nat):Nat→Parts→Bool
  | u,[] => baseTest g W G y u
  | u,z::zs => nested P g W G y u z && splits P g W G y (cut P y z - 1) zs
-- Check the gain and its upper bound together so the kernel only
-- traverses the intervals once. An inactive line needs neither check.
def interval (P:Shape) (g:Logs) (W:RowData) (x y:Nat) (zs:Parts):Bool :=
  let G:=gain g W x y
  (Nat.ble (0+1) (x) &&
      Nat.ble (x) (y) &&
      Nat.ble (y) (W.N) &&
      Nat.ble (2*y+1) (W.labels*W.d) &&
      Nat.ble (g.hi (W.N-x)) (W.f+g.lo x) &&
      Nat.ble ((1000*G+1443*g.Q*W.d)*W.slopeDen) (g.Q*(64-P.h)*W.d*100000)) &&
    Nat.ble G ((64*W.K)*g.Q) && splits P g W G y W.rmax zs
def intervals (P:Shape) (g:Logs) (W:RowData) (cap:Nat):Nat→Intervals→Bool
  | x,[] => (Nat.ble (cap+1) (x))
  | x,z::zs => (Nat.ble (z.1) (cap)) && interval P g W x z.1 z.2 &&
    intervals P g W cap (z.1+1) zs
def fits (P:Shape) (g:Logs) (s m U D cap:Nat) (I:Intervals):Bool :=
  let W:=rowData P g s m D
  ((Nat.ble (U+cap+1) (m*D)) ||
    ((Nat.ble (s) (2^P.h) &&
      Nat.ble (s) (P.k) &&
      Nat.ble (P.δ+1) (D) &&
      Nat.ble (g.hi ((m+1)*m)) (P.rate+g.Q) &&
      Nat.ble (100*(W.K+P.eps s)) (W.slopeDen*W.K)) &&
     intervals P g W cap (m*D-U) I))
variable {P:Shape} {g:Logs} {L:Line} {W:RowData} {z:Nat × Nat × Nat}
  {a b G J e x y u m B t cap s w M U:Nat} {prior:Nat→Nat→Nat→Prop} {I:Intervals}
def Better (P:Shape) (prior:Nat→Nat→Nat→Prop) (W:RowData)
    (s J e w:Nat) :=
  (w*(W.rmax-e).choose W.K≤J.choose W.K) ∧
  ∀ r ℓ m U,ℓ≤r→ℓ≤W.K→ r+e≤W.rmax→prior (s+ℓ) m U →
    J-ℓ+U < (m+1)*(r+P.δ-ℓ)→w*(r+extra P (P.k-W.K) ℓ).choose ℓ≤J.choose ℓ*m
private theorem cut_gt (P:Shape) (y:Nat) (z:Nat × Nat × Nat) :
    y-z.1+z.2.2 < (z.2.1+1)*(cut P y z+P.δ-z.1):=by
  have h:z.1+1+(y-z.1+z.2.2)/(z.2.1+1)-P.δ≤cut P y z:=le_max_right _ _
  exact (Nat.lt_mul_div_succ _ (by omega:0 < z.2.1+1)).trans_le
    (Nat.mul_le_mul_left _ (by omega))
private theorem nested.label (hz:nested P g W G y u z=true)
    (he:W.rmax-u≤e) (hj:J≤y)
    (hw:Better P prior W s J e w) (hp:prior (s+z.1) z.2.1 z.2.2)
    (hk:cut P y z+e≤W.rmax)
    (hg:W.d^(g.Q*W.d)≤2^G) :
    Label g.Q W.d G (64*W.K) e w:=by
  simp only [nested,lowerBin_eq,Bool.and_eq_true,Nat.ble_eq,and_assoc] at hz
  obtain ⟨_,hℓ,hy,_,hl,h⟩:=hz
  have hr:z.1≤cut P y z:=le_max_left _ _
  have hbound:=hw.2 _ _ _ _ hr hℓ hk hp (lt_of_le_of_lt
    (Nat.add_le_add_right (Nat.sub_le_sub_right hj _) _) (cut_gt P y z))
  have hh:=hbound.trans (Nat.mul_le_mul_right _ (Nat.choose_le_choose _ hj))
  have hw':=Nat.pow_le_pow_left hh g.Q
  rw [mul_pow,mul_pow] at hw'
  have hprice:=le_trans (Nat.mul_le_mul_left (w^g.Q) (g.choose_lower (hr.trans (Nat.le_add_right _ _))))
    (hw'.trans (Nat.mul_le_mul ((g.choose_upper hy).trans
      (Nat.pow_le_pow_right (by decide) (bup_le_upperLoss g y z.1))) (g.upper z.2.1)))
  rw [← pow_add] at hprice
  have hg':=Need.of_logs (g.upper W.d) (g.lower (W.rmax-u)) h
  apply (hg'.mono hg he).label
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^(g.chooseLo (cut P y z+extra P (P.k-W.K) z.1) z.1) by positivity)
  rw [mul_right_comm]
  refine (Nat.mul_le_mul_right _ hprice).trans ?_
  rw [← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold Logs.chooseLo at *; omega)
theorem splits.label {zs:Parts} (h:splits P g W G y u zs=true)
    (hu:u≤W.rmax) (he:W.rmax-u≤e) (hk:e+W.K≤W.rmax)
    (hj:J≤y) (hw:Better P prior W s J e w)
    (hp : ∀ z∈zs,prior (s+z.1) z.2.1 z.2.2)
    (hg:W.d^(g.Q*W.d)≤2^G) :
    Label g.Q W.d G (64*W.K) e w:=by
  induction zs generalizing u with
  | nil =>
    exact fullBasis.label (baseTest_sound (by simpa only [splits] using h)) hu he hk
      (hw.1.trans (Nat.choose_le_choose _ hj))
  | cons z zs ih =>
    rw [splits,Bool.and_eq_true] at h
    by_cases hz:cut P y z+e≤W.rmax
    · exact nested.label h.1 he hj hw (hp z (by simp)) hz hg
    have hcut:cut P y z≤u:=by
      have hh:=h.1
      simp only [nested,lowerBin_eq,Bool.and_eq_true,Nat.ble_eq,and_assoc] at hh
      exact hh.2.2.2.1
    exact ih h.2 (by lia) (by lia) (fun _ hx => hp _ (List.mem_cons_of_mem _ hx))
theorem make_segment {zs:Parts}
    (hP:P.ok g a b) (hb:Improved P L prior)
    (hW:Ready P g L (rowData P g L.s L.m L.D) prior)
    (hs:L.s≤2^P.h)
    (hf:g.hi ((L.m+1)*L.m)≤P.rate + g.Q)
    (hl:L.m*L.D-L.U≤x) (hu:y≤L.cap (L.m+1))
    (hr:interval P g (rowData P g L.s L.m L.D) x y zs=true)
    (hp : ∀ z∈zs,prior (L.s+z.1) z.2.1 z.2.2) :
    ∃ r:Segment L (2^P.h) (a*L.m) (b*(L.m+1)),r.x=x∧r.y=y ∧
      Standard P g (gain g (rowData P g L.s L.m L.D) x y) r:=by
  let W:=rowData P g L.s L.m L.D
  let G:=gain g W x y
  simp only [interval,Bool.and_eq_true,Nat.ble_eq,and_assoc] at hr
  rcases hr with ⟨h₀,h₁,h₂,h₃,h₄,h₅,_,hspl⟩
  apply segment_from_gain hP hW hs hf hl hu (G:=G) ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ (le_max_right _ _)
  intro _ j e hj ht hw
  have hh:W.d^(g.Q*W.d)≤2^G:=by
    rw [pow_mul]
    refine (Nat.pow_le_pow_left (g.upper _) _).trans ?_
    rw [← pow_mul,mul_comm]
    exact Nat.pow_le_pow_right (by decide) (le_max_left _ _)
  refine splits.label hspl le_rfl (by rw [Nat.sub_self]; exact Nat.zero_le _) ht hj ⟨hw.1,?_⟩ hp hh
  intro r ℓ m U hr hl he hp hv
  have heq:P.k-W.K=L.s:=Nat.sub_sub_self hW.dim
  rw [heq]
  exact hb _ _ _ _ _ _ hr hl he hp hv
private theorem share_cover (h:intervals P g W cap x I=true)
    (hj:x≤J) (hu:J≤cap) :
    ∃ l z,z∈I∧x≤l∧l≤J∧J≤z.1∧z.1≤cap ∧
      interval P g W l z.1 z.2=true∧gain g W l z.1≤64*W.K*g.Q:=by
  induction I generalizing x with
  | nil => simp only [intervals,Nat.ble_eq] at h; lia
  | cons z zs ih =>
    simp only [intervals,Bool.and_eq_true,Nat.ble_eq] at h
    have hi:=h.1.2
    simp only [interval,Bool.and_eq_true,Nat.ble_eq,and_assoc] at hi
    by_cases hJ:J≤z.1
    · exact ⟨x,z,by simp,le_rfl,hj,hJ,h.1.1,h.1.2,hi.2.2.2.2.2.2.1⟩
    obtain ⟨l,t,ht,hl,hj',ht',he⟩:=ih h.2 (by lia)
    have hz:=hi.2.1
    exact ⟨l,t,List.mem_cons_of_mem _ ht,by lia,hj',ht',he⟩
theorem budget
    (hP:P.ok g a b) (hb:SmallBound (broaden L M U cap) P.k P.defect prior)
    (ht:Improved P (broaden L M U cap) prior)
    (hp:Uses prior L.s I)
    (hm:L.m≤M) (hl:M*L.D-U≤L.m*L.D-L.U) (hu:L.cap (L.m+1)≤cap)
    (h:fits P g L.s M U L.D cap I=true) :
    Budget L (2^P.h) a b:=by
  simp only [fits,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq,and_assoc] at h
  rcases h with hi|⟨hs,hk,hd,hf,hw,hi⟩
  · exact budget_of_inactive (by lia)
  have hW:Ready P g (broaden L M U cap) (rowData P g L.s M L.D) prior :=
    ⟨hb,hk,rfl,hd,rfl,rfl,rfl,hw⟩
  apply budget_of_sharp_segments
  intro J hj hcap
  obtain ⟨l,z,hz,hx,hj,hj',hy,hr,hG⟩:=share_cover hi
    (by lia:M*L.D-U≤J) (hcap.trans hu)
  obtain ⟨r,hrx,hry,hstd⟩:=make_segment hP ht hW hs hf hx hy hr (hp z hz)
  obtain ⟨r',he,he'⟩:=restrict_segment r hstd hG hm hs
  exact ⟨r',by rw [he,hrx]; exact hj,by rw [he',hry]; exact hj'⟩
end Prefix
end Quad.Tasks.Inner.Exposure.Middle
end SourceQuadEntropyMiddleShift
section SourceQuadEntropyMiddleCheck
namespace Quad.Tasks.Inner.Exposure.Middle
open Entropy PairReplay
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 7000000
def refs (s x:Nat):Nat→Parts
  | 0 => []
  | r+1 =>
    let e:=128 * (x%32)
    let m:=Nat.mod (Nat.shiftRight x 5) 8192
    (e,m,total (index (s+e) m)) :: refs s (Nat.shiftRight x 18) r
def decode (s x:Nat):Nat→Intervals
  | 0 => []
  | r+1 =>
    let len:=Nat.mod (Nat.shiftRight x 21) 16
    (Nat.add (Nat.mod x 2097152) 1,refs s (Nat.shiftRight x 25) len) :: decode s (Nat.shiftRight x (25+18*len)) r
def data (s x:Nat):=decode s (Nat.shiftRight x 7) (x%128)
def hasPrior (s:Nat) (r:Nat × Nat × Nat) : Bool :=
  let t:=Nat.add s r.1
  Nat.ble 1 r.1 && (Nat.ble t 3840 &&
    ((Nat.beq (Nat.mod t 256) 0 || (Nat.ble t 512 && Nat.beq (Nat.mod t 128) 0)) &&
      (Nat.ble 1 r.2.1 && Nat.ble r.2.1 4399)))
private theorem hasPrior_eq (s:Nat) (r:Nat × Nat × Nat) :
    hasPrior s r=true ↔ 0 < r.1∧s+r.1≤3840∧aligned (s+r.1)∧1≤r.2.1∧r.2.1≤4399:=by
  simp only [hasPrior,Nat.ble_eq,Nat.beq_eq,Bool.and_eq_true,Bool.or_eq_true,aligned]
  rfl
theorem uses_refs {s x n:Nat} (hp:(refs s x n).all (hasPrior s)=true) :
    ∀ r∈refs s x n,prior total s (s+r.1) r.2.1 r.2.2:=by
  induction n generalizing x with
  | zero => simp [refs]
  | succ n ih =>
    rw [refs,List.all_cons,Bool.and_eq_true] at hp
    intro r hr
    rw [refs,List.mem_cons] at hr
    rcases hr with rfl|hr
    · have he:=hp.1
      rw [hasPrior_eq] at he
      exact ⟨Nat.lt_add_of_pos_right he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2,rfl⟩
    exact ih hp.2 r hr
theorem uses_decode {s x n:Nat}
    (hp:(decode s x n).all (fun z => z.2.all (hasPrior s))=true) :
    Uses (prior total s) s (decode s x n):=by
  induction n generalizing x with
  | zero => simp [Uses,decode]
  | succ n ih =>
    rw [decode,List.all_cons,Bool.and_eq_true] at hp
    intro z hz
    rw [decode,List.mem_cons] at hz
    rcases hz with rfl|hz
    · exact uses_refs hp.1
    exact ih hp.2 z hz
-- Read each interval and its prior references directly from the packed data.
-- The two inductions below recover exactly the original interval checks.
namespace Prefix
-- Use the same endpoint inequalities as gain.
private def packedRequired (g:Logs) (W:RowData) (x B slope j:Nat):Nat :=
  let left:=g.hi (2 *ₙ j) *ₙ (2 *ₙ j) *ₙ W.d +ₙ W.d *ₙ (W.Y +ₙ B +ₙ slope *ₙ x)
  let right:=W.d *ₙ W.f *ₙ x +ₙ W.d *ₙ (slope +ₙ 2 *ₙ W.l) *ₙ j
  let den:=W.labels *ₙ W.d -ₙ 2 *ₙ j
  (left -ₙ right +ₙ den -ₙ 1) /ₙ den
private def packedGain (g:Logs) (W:RowData) (x y:Nat):Nat :=
  let B:=upperBin g W.N x
  let slope:=W.f +ₙ g.lo x -ₙ g.hi (W.N -ₙ x)
  packedMax (W.d *ₙ g.hi W.d) (packedMax (packedRequired g W x B slope x) (packedRequired g W x B slope y))
private theorem packedGain_eq (g:Logs) (W:RowData) (x y:Nat):packedGain g W x y=gain g W x y:=by
  simp only [packedGain,packedMax_eq,upperBin_eq]
  rfl
private def packedCut (P:Shape) (y l m t:Nat):Nat :=
  packedMax l (l +ₙ 1 +ₙ (y -ₙ l +ₙ t) /ₙ (m +ₙ 1) -ₙ P.δ)
private def packedPrior (s l m:Nat):Bool :=
  let t:=Nat.add s l
  Nat.ble 1 l && (Nat.ble t 3840 &&
    ((Nat.beq (Nat.mod t 256) 0 || (Nat.ble t 512 && Nat.beq (Nat.mod t 128) 0)) &&
      (Nat.ble 1 m && Nat.ble m 4399)))
private theorem packedCut_eq (P:Shape) (y l m t:Nat) :
    packedCut P y l m t=cut P y (l,m,t):=by
  rw [packedCut,packedMax_eq]
  rfl
private def packedExtra (P:Shape) (s l:Nat) :=
  P.δ -ₙ (P.start +ₙ P.gamma *ₙ (s +ₙ l -ₙ 1) /ₙ 100)
private theorem packedExtra_eq (P:Shape) (s l:Nat):packedExtra P s l=extra P s l:=by
  change P.δ - (P.start + P.gamma*(s+l-1)/100) = _
  unfold extra Shape.defect
  omega
private def packedNested (P:Shape) (g:Logs) (W:RowData) (G y u l m r:Nat):Bool :=
  let e:=W.rmax -ₙ u
  let loss:=upperLoss g y l +ₙ g.hi m
  let supply:=64 *ₙ W.K *ₙ g.Q +ₙ lowerBin g (r +ₙ packedExtra P (P.k -ₙ W.K) l) l
  Nat.ble 1 l && Nat.ble l W.K && Nat.ble l y && Nat.ble r u &&
  Nat.ble loss supply &&
  Nat.ble (G *ₙ W.d +ₙ g.hi W.d *ₙ e *ₙ W.d) (g.lo e *ₙ e *ₙ W.d +ₙ (G *ₙ e +ₙ W.d *ₙ (supply -ₙ loss)))
private theorem packedNested_eq (P:Shape) (g:Logs) (W:RowData) (G y u l m t:Nat) :
    packedNested P g W G y u l m (cut P y (l,m,t))=nested P g W G y u (l,m,t):=by
  simp only [packedNested,packedExtra_eq]
  rfl
-- The two scans use primitive recursion on the count, with the packed
-- data and current endpoint as the two varying arguments.
private def packedStep (P:Shape) (g:Logs) (W:RowData) (s G y:Nat)
    (next:Nat→Nat→Bool) (x u:Nat):Bool :=
  Terminal.withIndex (128 *ₙ (Nat.mod x 32)) fun l =>
  Terminal.withIndex (Nat.mod (Nat.shiftRight x 5) 8192) fun m =>
  let r:=packedCut P y l m (total (index (s +ₙ l) m))
  packedPrior s l m && packedNested P g W G y u l m r &&
    next (Nat.shiftRight x 18) (r -ₙ 1)
private def packedParts (P:Shape) (g:Logs) (W:RowData) (s G y x u n:Nat):Bool :=
  Nat.rec (motive := fun _ => Nat→Nat→Bool)
    (fun _ u => baseTest g W G y u)
    (fun _ => packedStep P g W s G y) n x u
private theorem packedParts_step (P:Shape) (g:Logs) (W:RowData) (s G y x u n:Nat) :
    packedParts P g W s G y x u (n+1) =
    packedStep P g W s G y (fun t v => packedParts P g W s G y t v n) x u:=rfl
private theorem packedParts_spec (P:Shape) (g:Logs) (W:RowData) (s G y x u n:Nat) :
    packedParts P g W s G y x u n=true ↔
    (refs s x n).all (hasPrior s)=true ∧ splits P g W G y u (refs s x n)=true:=by
  induction n generalizing x u with
  | zero =>
    simp [refs,splits]
    rfl
  | succ n ih =>
    rw [packedParts_step,packedStep]
    simp only [packedNested_eq,packedCut_eq,Terminal.withIndex_eq,refs,
      List.all_cons,splits,Bool.and_eq_true,ih]
    exact ⟨fun ⟨⟨a,b⟩,c,d⟩ => ⟨⟨a,c⟩,b,d⟩,fun ⟨⟨a,c⟩,b,d⟩ => ⟨⟨a,b⟩,c,d⟩⟩
private def packedInterval (P:Shape) (g:Logs) (W:RowData) (s x y t n:Nat):Bool :=
  let G:=packedGain g W x y
  (Nat.ble 1 x && Nat.ble x y && Nat.ble y W.N && Nat.ble (2 *ₙ y +ₙ 1) (W.labels *ₙ W.d) &&
    Nat.ble (g.hi (W.N -ₙ x)) (W.f +ₙ g.lo x) &&
    Nat.ble ((1000 *ₙ G +ₙ 1443 *ₙ g.Q *ₙ W.d) *ₙ W.slopeDen) (g.Q *ₙ (64 -ₙ P.h) *ₙ W.d *ₙ 100000)) &&
  Nat.ble G ((64 *ₙ W.K) *ₙ g.Q) && packedParts P g W s G y t W.rmax n
private theorem packedInterval_spec (P:Shape) (g:Logs) (W:RowData) (s x y t n:Nat) :
    packedInterval P g W s x y t n=true ↔
    (refs s t n).all (hasPrior s)=true ∧ interval P g W x y (refs s t n)=true:=by
  simp only [packedInterval,packedGain_eq,Bool.and_eq_true,packedParts_spec,interval]
  exact ⟨fun ⟨a,b,c⟩ => ⟨b,a,c⟩,fun ⟨b,a,c⟩ => ⟨a,b,c⟩⟩
private def packedIntervals (P:Shape) (g:Logs) (W:RowData) (s cap t x n:Nat):Bool :=
  Nat.rec (motive := fun _ => Nat→Nat→Bool)
    (fun _ x => Nat.ble (cap +ₙ 1) x)
    (fun _ next t x =>
      let len:=Nat.mod (Nat.shiftRight t 21) 16
      let y:=Nat.add (Nat.mod t 2097152) 1
      Nat.ble y cap && packedInterval P g W s x y (Nat.shiftRight t 25) len &&
        next (Nat.shiftRight t (25 +ₙ 18 *ₙ len)) (y +ₙ 1)) n t x
private theorem packedIntervals_spec (P:Shape) (g:Logs) (W:RowData) (s cap t x n:Nat) :
    packedIntervals P g W s cap t x n=true ↔
    (decode s t n).all (fun z => z.2.all (hasPrior s))=true ∧
    intervals P g W cap x (decode s t n)=true:=by
  induction n generalizing t x with
  | zero =>
    simp [decode,intervals]
    change Nat.ble (cap + 1) x = true ↔ cap + 1 ≤ x
    rw [Nat.ble_eq]
  | succ n ih =>
    unfold packedIntervals at ih ⊢
    simp only [decode,List.all_cons,intervals,Bool.and_eq_true,packedInterval_spec,ih]
    exact ⟨fun ⟨⟨a,b,c⟩,d,e⟩ => ⟨⟨b,d⟩,⟨a,c⟩,e⟩,
      fun ⟨⟨b,d⟩,⟨a,c⟩,e⟩ => ⟨⟨a,b,c⟩,d,e⟩⟩
def packedFits (P:Shape) (g:Logs) (s m U D cap t:Nat):Bool :=
  let W:=rowData P g s m D
  (Nat.ble (U +ₙ cap +ₙ 1) (m *ₙ D) && (data s t).all (fun z => z.2.all (hasPrior s))) ||
    ((Nat.ble s (2^P.h) && Nat.ble s P.k && Nat.ble (P.δ +ₙ 1) D &&
      Nat.ble (g.hi ((m +ₙ 1) *ₙ m)) (P.rate +ₙ g.Q) &&
      Nat.ble (100 *ₙ (W.K +ₙ P.eps s)) (W.slopeDen *ₙ W.K)) &&
      packedIntervals P g W s cap (Nat.shiftRight t 7) (m *ₙ D -ₙ U) (t%128))
theorem packedFits_spec (P:Shape) (g:Logs) (s m U D cap t:Nat) :
    packedFits P g s m U D cap t=true ↔
    (data s t).all (fun z => z.2.all (hasPrior s))=true ∧
      fits P g s m U D cap (data s t)=true:=by
  simp only [packedFits,fits,data,Bool.or_eq_true,Bool.and_eq_true,packedIntervals_spec]
  exact ⟨fun h => h.elim (fun ⟨a,b⟩ => ⟨b,.inl a⟩)
    (fun ⟨c,b,d⟩ => ⟨b,.inr ⟨c,d⟩⟩),
    fun ⟨b,h⟩ => h.elim (fun a => .inl ⟨a,b⟩) (fun ⟨c,d⟩ => .inr ⟨c,b,d⟩)⟩
end Prefix
-- Along a region the total increases by D - 1 at each step.
-- Check this progression once. The endpoint inequalities then propagate.
private def progression (i p d : Nat) : Nat → Bool
  | 0 => true
  | r+1 =>
    let next := Nat.add p d
    Nat.beq (total i) next && progression (Nat.add i 1) next d r

private def word (i:Nat):Nat :=
  Nat.shiftRight (bank (Nat.div i 1024)) (Nat.mul 26 (Nat.mod i 1024))

private def sequence (a p d:Nat) : Nat → Bool
  | 0 => true
  | r+1 =>
    let next := Nat.add p d
    Nat.beq (Nat.mod a 67108864) next && sequence (Nat.shiftRight a 26) next d r

private theorem next_word {i:Nat} (hi:i%1024+1<1024) :
    word (i+1)=Nat.shiftRight (word i) 26 :=by
  unfold word
  change (bank ((i+1)/1024)) >>> (26*((i+1)%1024)) = (bank (i/1024) >>> (26*(i%1024))) >>> 26
  rw [show (i+1)/1024=i/1024 by omega,show (i+1)%1024=i%1024+1 by omega,
    Nat.mul_add,Nat.mul_one,Nat.shiftRight_add]

private theorem sequence_ok {i p d n:Nat} (hi:i%1024+n≤1024)
    (h:sequence (word i) p d n=true) : progression i p d n=true :=by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    rw [sequence,Bool.and_eq_true] at h
    rw [progression,Bool.and_eq_true]
    refine ⟨h.1,?_⟩
    by_cases hn : n=0
    · subst n
      rfl
    · change progression (i+1) _ _ _ = true
      apply ih (by omega)
      rw [next_word (by omega)]
      exact h.2

-- A block of n successive totals has digits p+d,...,p+n*d in base 2^26.
-- Multiplication by (2^26-1)^2 removes the geometric and arithmetic sums.
private def seriesWord (p d:Nat):Nat → Nat
  | 0 => 0
  | n+1 => p+d+67108864*seriesWord (p+d) d n

private theorem seriesWord_eq (p d n:Nat) :
    4503599493152769 * seriesWord p d n + 67108863*p + d*67108864^n =
    67108863*(p+n*d)*67108864^n+d:=by
  induction n generalizing p with
  | zero => simp [seriesWord]
  | succ n ih =>
    rw [seriesWord,pow_succ]
    apply Nat.add_right_cancel (m:=67108863*d)
    calc
      _ = 67108864*(4503599493152769 * seriesWord (p+d) d n +
          67108863*(p+d) + d*67108864^n) := by ring
      _ = _ := by rw [ih]; ring

private theorem sequence_series {a p d n:Nat}
    (hb:p+n*d < 67108864) (he:a % 67108864^n = seriesWord p d n) :
    sequence a p d n=true:=by
  induction n generalizing a p with
  | zero => rfl
  | succ n ih =>
    rw [Nat.succ_mul] at hb
    have hp : p+d < 67108864 := by omega
    rw [seriesWord,pow_succ'] at he
    rw [sequence,Bool.and_eq_true]
    constructor
    · have hj:=congrArg (fun t => t % 67108864) he
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_right _ _),Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hp] at hj
      exact Nat.beq_eq.mpr hj
    · change sequence (a >>> 26) (p+d) d n=true
      rw [Nat.shiftRight_eq_div_pow]
      apply ih (by omega)
      have hj:=congrArg (fun t => t / 67108864) he
      rw [Nat.mod_mul_right_div_self,Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt hp,zero_add] at hj
      exact hj

private def directSequence (a p d n:Nat):Bool :=
  let r:=Nat.pow 67108864 n
  let v:=Nat.add p (Nat.mul n d)
  Nat.ble v 67108863 &&
    Nat.beq (4503599493152769 *ₙ (Nat.mod a r) +ₙ 67108863 *ₙ p +ₙ d *ₙ r)
      (67108863 *ₙ v *ₙ r +ₙ d)

private theorem directSequence_ok {a p d n:Nat} (h:directSequence a p d n=true) :
    sequence a p d n=true:=by
  simp only [directSequence,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at h
  apply sequence_series (show p+n*d < 67108864 from Nat.lt_succ_of_le h.1)
  have he := Eq.trans h.2 (seriesWord_eq p d n).symm
  exact Nat.eq_of_mul_eq_mul_left (by decide:0 < 4503599493152769)
    (Nat.add_right_cancel (Nat.add_right_cancel he))


-- A region that straddles a bank boundary has a separate arithmetic
-- progression in each bank. Join their proofs at the shared endpoint.
private theorem progression_join {i p d a b:Nat}
    (h₀:progression i p d a=true)
    (h₁:progression (i+a) (p+a*d) d b=true) :
    progression i p d (a+b)=true:=by
  induction a generalizing i p with
  | zero => simpa using h₁
  | succ a ih =>
    rw [progression,Bool.and_eq_true] at h₀
    rw [Nat.succ_add,progression,Bool.and_eq_true]
    refine ⟨h₀.1,ih h₀.2 ?_⟩
    change progression (i+1+a) (p+d+a*d) d b=true
    rw [Nat.succ_mul] at h₁
    simpa only [Nat.succ_eq_add_one,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h₁

private def packedProgress (i p d n:Nat) : Bool :=
  let k:=1024-i%1024
  if n≤k then directSequence (word i) p d n
  else if n≤k+1024 then
    directSequence (word i) p d k && directSequence (word (i+k)) (p+k*d) d (n-k)
  else progression i p d n

private theorem packedProgress_ok {i p d n:Nat} (h:packedProgress i p d n=true) :
    progression i p d n=true :=by
  simp only [packedProgress] at h
  split at h
  · exact sequence_ok (by omega) (directSequence_ok h)
  split at h
  · rw [Bool.and_eq_true] at h
    let k:=1024-i%1024
    have h₀:progression i p d k=true:=sequence_ok (by unfold k; omega) (directSequence_ok h.1)
    have h₁:progression (i+k) (p+k*d) d (n-k)=true:=
      sequence_ok (by unfold k; omega) (directSequence_ok h.2)
    have hk:k+(n-k)=n:=by unfold k; omega
    exact hk ▸ progression_join h₀ h₁
  exact h

-- Scan each 64-label bucket once. The outer loop checks that the batch
-- covers the requested labels. The inner loop only extracts the cap digits.
private def allBelow (n:Nat) (test:Nat→Bool):Bool :=
  Nat.rec (motive:=fun _ => Bool) true (fun j prev => prev && test j) n
private theorem allBelow_spec {n j:Nat} {test:Nat→Bool}
    (h:allBelow n test=true) (hj:j<n):test j=true:=by
  induction n with
  | zero => lia
  | succ n ih =>
    simp only [allBelow,Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
    · exact ih h.1 lt
    exact h.2

private def origin (s:Nat) := if s=0∨1536≤s then 1 else 2
private def bucket (s u:Nat) := (u-1-origin s)/64
private theorem bucket_mono {s u v:Nat} (h:u≤v):bucket s u≤bucket s v:=
  Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.sub_le_sub_right h _) _)
private def batchAt (s a:Nat):Option Batch :=
  Terminal.withIndex (offset s +ₙ a) fun j => middleBundles[j/8]?.bind (fun b => b.blocks[j%8]?)
private def chunk (s c l v a:Nat) : Bool :=
  let first:=64*a+origin s
  let x:=max l (first+1)
  let y:=min v (first+64)
  match batchAt s a with
  | none => false
  | some B =>
    let start:=x -ₙ 1 -ₙ B.first
    Nat.beq B.s s && Nat.ble (B.first+1) x && Nat.ble y (B.first+B.count) &&
      allBelow (y+1-x) fun j =>
        Nat.ble (Nat.mod (Nat.shiftRight B.data (124 *ₙ (start +ₙ j))) 2097152) c
private theorem chunk_spec {s c l v u:Nat}
    (h:chunk s c l v (bucket s u)=true) (hu:3≤u) (hl:l≤u) (hv:u≤v): limit s u≤c:=by
  let a:=bucket s u
  let x:=max l (64*a + origin s + 1)
  let y:=min v (64*a + origin s + 64)
  have h₁:1≤u:=le_trans (by decide:1≤3) hu
  have ho:origin s≤u-1:=
    le_trans (by unfold origin; split <;> decide : origin s≤2) (Nat.sub_le_sub_right hu 1)
  have hx:x≤u:=max_le hl (Nat.add_le_of_le_sub h₁
    (Nat.add_le_of_le_sub ho (Nat.mul_div_le _ 64)))
  have hy:u≤y:=by
    have ht:=Nat.lt_mul_div_succ (u-1-origin s) (by decide:0<64)
    rw [Nat.mul_succ,Nat.sub_lt_iff_lt_add ho,Nat.sub_lt_iff_lt_add h₁,
      Nat.add_right_comm _ 64 (origin s)] at ht
    exact le_min hv (Nat.le_of_lt_succ ht)
  apply le_trans (min_le_right _ _)
  change (if u=2 then middleCap s u else
    match batchAt s a with
    | none => 2^21-s
    | some B => if B.s=s∧B.first<u∧u≤B.first+B.count then
        B.data / stride^(u-1-B.first) % radix else 2^21-s)≤c
  rw [ite_eq_right (show u≠2 from Nat.ne_of_gt hu)]
  unfold chunk at h
  cases hb:batchAt s (bucket s u) with
  | none => rw [hb] at h; contradiction
  | some B =>
    simp only [hb,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at h
    obtain ⟨⟨⟨hs,hx'⟩,hy'⟩,hc⟩:=h
    change B.first+1≤x at hx'
    change y≤B.first+B.count at hy'
    dsimp only
    rw [ite_eq_left (show B.s=s∧B.first<u∧u≤B.first+B.count from ⟨hs,hx'.trans hx,hy.trans hy'⟩)]
    have he : (B.data >>> (124*(x-1-B.first+(u-x)))) % radix ≤ c :=
      Nat.le_of_ble_eq_true (allBelow_spec (j:=u-x) hc (Nat.sub_lt_sub_right hx (Nat.lt_succ_of_le hy)))
    have hi:1+B.first≤x:=Nat.add_comm _ _ ▸ hx'
    rw [Nat.sub_sub,Nat.add_comm _ (u-x),Nat.sub_add_sub_cancel hx hi,
      ←Nat.sub_sub,Nat.shiftRight_eq_div_pow] at he
    rw [stride,←pow_mul]
    exact he
private def capsFit (s c i n:Nat):Bool :=
  let u:=labels i+1
  let v:=labels i+n
  let l:=max 3 u
  let a:=bucket s l
  Nat.ble (Nat.mod i 4399 +ₙ n) 4399 && (!Nat.beq u 2 || Nat.ble (limit s u) c) &&
   allBelow (bucket s v+1-a) fun j => chunk s c l v (a+j)

def confirm (s M U D c i n : Nat) : Bool :=
  Nat.ble 1 D && Nat.ble (Nat.mod i 4399 +ₙ n) 4399 && Nat.beq (short i) s &&
  Nat.ble (labels i +ₙ n) (M +ₙ 1) &&
  Nat.ble (M *ₙ D -ₙ U) (labels i *ₙ D -ₙ prev total i) &&
  packedProgress i (prev total i) (D-1) n &&
  (Nat.ble (2097152 -ₙ s) c || capsFit s c i n)

private theorem along {M U D i n : Nat} (hD : 0 < D)
    (hb : i%4399+n ≤ 4399) (hm : labels i+n ≤ M+1)
    (hl : M*D-U ≤ labels i*D-prev total i)
    (h : progression i (prev total i) (D-1) n = true)
    (j : Nat) (h0 : i ≤ j) (h1 : j < i+n) :
    prev total j ≤ total j ∧ short j = short i ∧ step total j = D ∧
    labels j ≤ M ∧ M*D-U ≤ labels j*D-prev total j := by
  induction n generalizing i with
  | zero => lia
  | succ n ih =>
    rw [progression, Bool.and_eq_true] at h
    have he : total i = prev total i + (D-1) := Nat.eq_of_beq_eq_true h.1
    rcases h0.eq_or_lt with rfl|h0
    · exact ⟨by lia, rfl, by unfold step; lia, by lia, hl⟩
    have inc : labels (i+1) = labels i + 1 := by unfold labels; lia
    have hp : prev total (i+1) = total i := by
      have hz : labels (i+1) ≠ 1 := by unfold labels; lia
      simp only [prev, ite_eq_right hz, Nat.add_sub_cancel]
    have hi : short (i+1) = short i := by
      unfold short
      rw [show (i+1)/4399=i/4399 by lia]
    have hstep : progression (i+1) (prev total i + (D-1)) (D-1) n = true := h.2
    rw [← he, ← hp] at hstep
    rw [← hi]
    exact ih (by lia) (by lia) (by rw [inc, Nat.add_mul, Nat.one_mul, hp]; lia)
      hstep h0 (by lia)

private theorem capsFit_spec {s c i n : Nat} (h : capsFit s c i n = true)
    (j : Nat) (h0 : i ≤ j) (h1 : j < i+n) : limit s (labels j + 1) ≤ c := by
  let u:=labels i+1
  let v:=labels i+n
  let l:=max 3 u
  let w:=labels j+1
  simp only [capsFit,Bool.and_eq_true] at h
  have hb:i%4399+n≤4399:=Nat.le_of_ble_eq_true h.1.1
  have hw:u≤w∧w≤v∧2≤u:=by unfold u v w labels; lia
  by_cases h2:w=2
  · have he:w=u:=by lia
    change limit s w≤c
    rw [he]
    have h' := h.1.2
    have hv:labels i+1=2:=by change u=2; lia
    rw [Nat.beq_eq.mpr hv] at h'
    exact Nat.le_of_ble_eq_true h'
  have hl:l≤w:=by unfold l; lia
  have ha:bucket s l≤bucket s w:=bucket_mono hl
  have hb':bucket s w≤bucket s v:=bucket_mono hw.2.1
  have hh:chunk s c l v (bucket s l+(bucket s w-bucket s l))=true:=
    allBelow_spec (j:=bucket s w-bucket s l) h.2 (Nat.sub_lt_sub_right ha (Nat.lt_succ_of_le hb'))
  rw [Nat.add_sub_of_le ha] at hh
  exact chunk_spec hh (by lia:3≤w) hl hw.2.1


theorem confirm_spec {s M U D c i n:Nat} (h:confirm s M U D c i n=true)
    (j:Nat) (h0:i≤j) (h1:j < i+n) :
    (prev total j≤total j∧short j=s∧step total j=D∧labels j≤M ∧
      M*D-U≤labels j*D-prev total j)∧limit s (labels j+1)≤c:=by
  simp only [confirm, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq, and_assoc] at h
  obtain ⟨hD,hb,hs,hm,hl,hp,hc⟩ := h
  refine ⟨hs ▸ along hD hb hm hl (packedProgress_ok hp) j h0 h1, ?_⟩
  exact hc.elim (fun q => (show limit s (labels j + 1) ≤ 2^21-s from min_le_left _ _).trans q)
    (fun ha => capsFit_spec ha j h0 h1)
def region (i n c x:Nat):Bool :=
  Terminal.withIndex (short i) fun s =>
  let D:=step total i
  let M:=labels (i +ₙ n -ₙ 1)
  let U:=M *ₙ D -ₙ (labels i *ₙ D -ₙ prev total i)
  let I:=data s x
  confirm s M U D c i n &&
  (if s=3840∧1875≤M then edgeFits P Terminal.logs s M U D c I
   else Prefix.packedFits P Terminal.logs s M U D c x)
def regions (i:Nat):List (Nat × Nat × Nat)→Bool := fun xs =>
  List.rec (motive:=fun _ => Nat → Bool) (fun _ => true)
    (fun z _ rest j => region j z.1 z.2.1 z.2.2 && rest (Nat.add j z.1)) xs i
def Checked (a b:Nat) :=
  ∀ j:Fin count,a≤j.val→j.val < b→prev total j.val≤total j.val ∧
    Budget (line total j) (2^21) (numerator 4096 20 8) (denominator 20)
theorem region_sound {i n c x:Nat} (hr:region i n c x=true) :
    Checked i (i+n):=by
  intro j hj hj'
  simp only [region,Terminal.withIndex_eq,Bool.and_eq_true] at hr
  obtain ⟨hc,hv⟩:=hr
  obtain ⟨⟨h0,hs,hd,hm,hl⟩,ht⟩:=confirm_spec hc j.val hj hj'
  refine ⟨h0,?_⟩
  rw [← hs] at hv ht
  rw [← hd] at hv hl
  split at hv
  · exact budget_of_edge sampler_price (line_small total j _ _ _) hm hl ht hv
  rw [Prefix.packedFits_spec] at hv
  obtain ⟨hu,hf⟩:=hv
  exact Prefix.budget sampler_price (line_small total j _ _ _) (Prefix.improved total j _ _ _)
    (uses_decode hu) hm hl ht hf
def width (bs:List (Nat × Nat × Nat)):=List.rec (motive:=fun _ => Nat) 0 (fun z _ rest => Nat.add z.1 rest) bs
theorem Checked.join {a b c:Nat} (h1:Checked a b) (h2:Checked b c) :
    Checked a c:=by
  intro j ha hc
  rcases lt_or_ge j.val b with hb|hb
  · exact h1 j ha hb
  exact h2 j hb hc
theorem batch_sound {a b:Nat} (xs:List (Nat × Nat × Nat)) (hlen:a + width xs=b)
    (hc:regions a xs=true):Checked a b:=by
  induction xs generalizing a with
  | nil =>
    intro i h1 h2
    change a=b at hlen
    exact (Nat.not_lt_of_ge (hlen ▸ h1 : b ≤ i.val) h2).elim
  | cons z xs ih =>
    obtain ⟨n,c,x⟩:=z
    change (region a n c x && regions (a+n) xs) = true at hc
    rw [Bool.and_eq_true] at hc
    refine (region_sound hc.1).join (ih ?_ hc.2)
    rw [Nat.add_assoc]
    exact hlen
theorem of_checked (h:Checked 0 count):MiddleReplay :=
  middle_of_budgets total (fun i => (h i (Nat.zero_le _) i.isLt).1) total_final
    (fun i => (h i (Nat.zero_le _) i.isLt).2)
end Quad.Tasks.Inner.Exposure.Middle
end SourceQuadEntropyMiddleCheck
end PackedArithmetic
section SourceQuadEntropyMiddleRows00
namespace Quad.Tasks.Inner.Exposure.Middle
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
private def group0:List (Nat × Nat × Nat):=[
  (1,1174,0x0),
  (1,1549,0x0),
  (1,1922,0x0),
  (1,2296,0x0),
  (1,2672,0x0),
  (1,3049,0x0),
  (1,3427,0x0),
  (1,3806,0x0),
  (1,4186,0x0),
  (1,4567,0x0),
  (1,4950,0x9aa81),
  (1,5333,0xa6a01),
  (1,5717,0xb2a01),
  (1,6102,0xbea81),
  (1,6487,0x1956000b1982),
  (1,6873,0x1ad8000a7f82)]
private theorem ok0:Checked 0 16 :=
  batch_sound group0 (by decide +kernel) (by decide +kernel)
private def group16:List (Nat × Nat × Nat):=[
  (1,7260,0x1c5b000a2a82),
  (1,7648,0x1ddf0009fe82),
  (1,8036,0x1f63000b5e82),
  (1,8425,0x20e8000b2b02),
  (1,8814,0x226d000aeb82),
  (1,9204,0x23f3000b0382),
  (1,9594,0x2579000b0902),
  (1,9985,0x2700000b1b02),
  (1,10376,0x2887000b3702),
  (1,10768,0x2a0f000b5c02),
  (1,11161,0x2b98000b8882),
  (1,11553,0x2d20000bbc82),
  (1,11946,0x2ea9000bf702),
  (1,12340,0x6066001cff000b4c03),
  (1,12734,0x637a00243c000bb203),
  (1,13128,0x668e001a82000b7c03)]
private theorem ok16:Checked 16 32 :=
  batch_sound group16 (by decide +kernel) (by decide +kernel)
private def group32:List (Nat × Nat × Nat):=[
  (1,13523,0x69a4001d46000b9103),
  (1,13918,0x6cba002166000beb03),
  (1,14314,0x6fd2001bcb000be303),
  (1,14710,0x72ea001dd1000bee83),
  (1,15106,0x7602002291000c5703),
  (1,15502,0x791a001c30000c0903),
  (1,15899,0x7c340020e3000c7983),
  (1,16296,0x7f4e001e00000c9883),
  (1,16694,0x826a00206c000cad03),
  (1,17092,0x8586001ee5000ce283),
  (1,17490,0x88a20020ed000cf183),
  (1,17888,0x1177c00722e001cf5000cbf04),
  (1,18287,0x8edc002261000d4883),
  (1,18686,0x123f40041d4001b30000cda84),
  (1,19085,0x95180024a1000daf03),
  (1,19485,0x98380020fe000d8803)]
private theorem ok32:Checked 32 48 :=
  batch_sound group32 (by decide +kernel) (by decide +kernel)
private def group48:List (Nat × Nat × Nat):=[
  (1,19884,0x136ac006c1a001e26000d6704),
  (1,20284,0x9e76002430000e0483),
  (1,20685,0xa19800214c000de803),
  (1,21085,0x14970006b5e001ef9000dd084),
  (1,21486,0xa7da002565000e7a03),
  (1,21887,0xaafc0022ee000e6603),
  (1,22288,0x15c3c004a5c001e0d000e1b04),
  (1,22690,0x16284005d00001f38000e4a04),
  (1,23092,0xb4660025e2000f0203),
  (1,23494,0xb78a00240d000ef983),
  (1,23896,0x1755c004e44001f63000eb184),
  (1,24298,0x17ba4006b2800213b000ef284),
  (1,24701,0xc0f80028a3000fbb03),
  (1,25104,0xc41e002731000fbc83),
  (1,25507,0x18e880052500020cd000f5284),
  (1,25910,0x194d400533e00211b000f7404)]
private theorem ok48:Checked 48 64 :=
  batch_sound group48 (by decide +kernel) (by decide +kernel)
private def group64:List (Nat × Nat × Nat):=[
  (1,26314,0x19b2400542c00216a000f9684),
  (1,26717,0x1a1700072a8002366000fde84),
  (1,27121,0x1a7c00065fe0022d3000fed84),
  (1,27525,0xd708002b010010d183),
  (1,27930,0xda32002a550010e383),
  (1,28334,0xdd5a0029d20010f883),
  (1,28739,0x1c1080072200026aa0010e084),
  (1,29144,0x1c75c005b5c0023f10010b684),
  (1,29549,0x1cdb0005c580024470010dc84),
  (1,29954,0x1d404005d5800249f00110384),
  (1,30359,0x1da58005e580024f800112a84),
  (1,30765,0x1e0b0005f5c00255200115284),
  (1,31171,0x1e70800605e0025ac00117a84),
  (1,31576,0x1ed5c0061640026080011a384),
  (1,31983,0x1f3b800626e0026650011cd04),
  (1,32389,0x1fa100063760026c20011f684)]
private theorem ok64:Checked 64 80 :=
  batch_sound group64 (by decide +kernel) (by decide +kernel)
private def group80:List (Nat × Nat × Nat):=[
  (1,32795,0x2006800648200272100122104),
  (1,33202,0x206c400658e00278000124b84),
  (1,33609,0x20d2000669c0027e100127704),
  (1,34016,0x2137c0067ac0028420012a284),
  (1,34423,0x219d80068c00028a50012cf04),
  (1,34830,0x22034008742002cd200135e84),
  (2,35645,0x459e001dbec0060b40027f300130485),
  (1,36053,0x2335000699e00291200134584),
  (1,36460,0x239ac007384002a3600138684),
  (1,36868,0x2400c007f92002b740013ca04),
  (1,37277,0x24670006fda002b1d0013e704),
  (1,37685,0x24cd00070fa002b8700141704),
  (1,38093,0x2533000721c002bf200144804),
  (1,38502,0x2599400733e002c5e00147904),
  (2,39320,0x4ccb800ea90005a2600299200145805),
  (1,39729,0x26cc0007ab6002d0d0014da84)]
private theorem ok80:Checked 80 98 :=
  batch_sound group80 (by decide +kernel) (by decide +kernel)
private def group98:List (Nat × Nat × Nat):=[
  (1,40138,0x27324008e28002edd00152f04),
  (1,40547,0x27988007866002e2c00154684),
  (1,40956,0x27fec007994002e9e00157a84),
  (2,41776,0x5197800f760005eba002ba000155705),
  (1,42186,0x2932400832c002f760015e504),
  (1,42596,0x2998c007db000300d00161d84),
  (1,43006,0x29ff4007ee600308300165404),
  (2,43826,0x55988010218006292002d5a00162e05),
  (1,44237,0x2b330008a800031810016c604),
  (1,44647,0x2b99800831a0032000016fe04),
  (1,45058,0x2c00400845a00327c00173784),
  (2,45880,0x2ccdc00837400320b00175b04),
  (1,46291,0x2d3480087640033880017ae04),
  (1,46702,0x2d9b40088a80034070017e904),
  (2,47525,0x2e6900086dc00337c00180b84),
  (1,47937,0x2ed00008bc000351b00186384)]
private theorem ok98:Checked 98 118 :=
  batch_sound group98 (by decide +kernel) (by decide +kernel)
private def group118:List (Nat × Nat × Nat):=[
  (2,48760,0x5f3b801bff400753a00329400185485),
  (1,49172,0x3004c00954c0035e40018d984),
  (1,49584,0x306bc0090340036bb00191f84),
  (2,50408,0x3139c00866600356d00193184),
  (1,50821,0x31a100093620037dc0019a084),
  (2,51646,0x64de8012b8000718000341200197205),
  (1,52059,0x32d6800a606003951001a2c84),
  (1,52471,0x333d80097fa003990001a6704),
  (2,53297,0x340c000a0de0039cd001aa204),
  (1,53711,0x34738009b42003abf001aef84),
  (2,54537,0x3542000a1f8003ac9001b2684),
  (1,54951,0x35a98009e94003bf3001b7a84),
  (2,55778,0x3678400a818003c30001bb784),
  (2,56605,0x6e8e001f0b400848400396e001baa85),
  (1,57019,0x37ae800b5ce003e2f001c5a04),
  (2,57847,0x70fb0014ce0007da600398f001c1d85)]
private theorem ok118:Checked 118 142 :=
  batch_sound group118 (by decide +kernel) (by decide +kernel)
private def group142:List (Nat × Nat × Nat):=[
  (1,58262,0x38e5400a756003f1b001ce604),
  (2,59091,0x39b4800a186003e01001d0484),
  (1,59505,0x3a1c000aacc004064001d7c04),
  (2,60334,0x3aeb400ba9c004103001dc584),
  (2,61164,0x77758015edc00843a003c89001d9085),
  (1,61579,0x3c22800b05a004268001e6484),
  (2,62409,0x3cf2000bb8000429e001ea584),
  (2,63240,0x7b838016a20008858003e67001e7905),
  (1,63656,0x3e29c00b5fc004478001f5404),
  (2,64487,0x3ef9800caa2004559001fa684),
  (2,65318,0x3fc9400b1ac0043e9001fc504),
  (2,66150,0x813280179d0008e100040fc001fbb05),
  (1,66566,0x4101400bddc0047580020a084),
  (2,67399,0x41d1800d3600048350020f484),
  (2,68232,0x42a1c00bf9800473e00212184),
  (2,69065,0x86e400189e40094000043af00210b85)]
private theorem ok142:Checked 142 169 :=
  batch_sound group142 (by decide +kernel) (by decide +kernel)
private def group169:List (Nat × Nat × Nat):=[
  (2,69898,0x88848018e4000958e00446100216205),
  (1,70315,0x44aa800c818004b1a00225484),
  (2,71149,0x457b000eb8a004cd70022bf04),
  (2,71983,0x464b800de80004c8700230004),
  (2,72818,0x471c400d472004c5f00234504),
  (2,73652,0x47ecc00cd34004c6500238f04),
  (2,74488,0x48bdc00c7ec004c8e0023dd04),
  (2,75323,0x498e800c49e004cdf00242f84),
  (2,76159,0x4a5f800c316004d5700248684),
  (2,76995,0x4b30800c33e004df60024e204),
  (2,77832,0x9803801ba0800a5b8004bb90024f605),
  (2,78668,0x4cd2c00c7f0004f9d0025a584),
  (2,79505,0x4da4000ccc40050ab00260e04),
  (2,80342,0x4e75400d3900051e500267b84),
  (2,81180,0x4f46c00dc140053420026ed04),
  (2,82018,0x5018400e6fc0054cd00276384)]
private theorem ok169:Checked 169 200 :=
  batch_sound group169 (by decide +kernel) (by decide +kernel)
private def group200:List (Nat × Nat × Nat):=[
  (2,82856,0x50e9c00f43a00567f0027de04),
  (2,83695,0x51bb80104d000586500285e04),
  (2,84533,0x528d00118ac005a740028e204),
  (3,85792,0xa78f801e5bc00b5d000530700288505),
  (2,86631,0xa933001eaa000b7ac0053e10028ef85),
  (2,87471,0x556b800ea1400592a0029c784),
  (2,88311,0x563d801041a005beb002a6084),
  (2,89151,0x570f80123fc005ee4002afe04),
  (3,90412,0xb095801ff8400bf62005762002aa505),
  (2,91252,0x591cc00f22c005cb4002b8084),
  (2,92094,0x59ef40115cc006032002c2e04),
  (3,93356,0xb6558020fc400c562005a1c002bf905),
  (2,94197,0x5bfd000f4ac005f23002cd004),
  (2,95039,0x5ccf8011f78006338002d8e04),
  (3,96303,0xbc17002204c00cb8c005ceb002d5805),
  (2,97145,0x5ede0010a9000633a002e4f04)]
private theorem ok200:Checked 200 236 :=
  batch_sound group200 (by decide +kernel) (by decide +kernel)
private def group236:List (Nat × Nat × Nat):=[
  (2,97988,0x5fb0c01423e006802002f1e84),
  (3,99253,0x60ed000ffea0063ee002f2304),
  (2,100096,0x61bfc013a5400692700300004),
  (3,101362,0x62fc400ffac00658000301004),
  (2,102206,0x63cf4013eca006b260030f904),
  (3,103472,0x650bc0108480067db00311384),
  (2,104317,0x65df0014f6c006dfe00320904),
  (3,105584,0x671bc011af4006b0f00322f04),
  (3,106852,0xd0b18025b4c00e17c0066ea00323805),
  (2,107697,0x692c0013b92006f4600336604),
  (3,108966,0x6a6940113aa006d0700339e04),
  (3,110235,0xd74d0026e3800e886006a1f0033c805),
  (2,111081,0x6c7a00143e80072930034fa84),
  (3,112351,0x6db780123500070f800354504),
  (3,113621,0xddea002817800efbe006d6b00356405),
  (2,114468,0x6fc8c01699a0077fb0036c804)]
private theorem ok236:Checked 236 277 :=
  batch_sound group236 (by decide +kernel) (by decide +kernel)
private def group277:List (Nat × Nat × Nat):=[
  (3,115739,0x71068014d3a0076f700372484),
  (3,117011,0x7244801382a00765000378a04),
  (3,118283,0x738280128380075f30037f704),
  (3,119555,0xe981002a2f800fc4400732300382e85),
  (3,120828,0xebfd802aa0400fede0074510038c205),
  (2,121677,0x76d30018746007fda003a4004),
  (3,122951,0x78118017e7600804c003ac484),
  (3,124225,0x79500017adc008115003b5204),
  (3,125499,0x7a8e8017b02008220003be684),
  (3,126774,0x7bcd4017f32008374003c8284),
  (3,128049,0x7d0c001875800850f003d2604),
  (3,129325,0x7e4b00193800086ef003dd084),
  (4,131027,0xffe9002e3b0011470007e2a003d9005),
  (3,132303,0x10267002eb1001173c007f73003e3105),
  (3,133580,0x104e5802f288011a120080c0003ed385),
  (3,134858,0x83b24015dc000875e003fec04)]
private theorem ok277:Checked 277 325 :=
  batch_sound group277 (by decide +kernel) (by decide +kernel)
private def group325:List (Nat × Nat × Nat):=[
  (3,136136,0x84f1c017a4e008aa40040bd04),
  (3,137414,0x86314019d7c008e3d00419584),
  (4,139119,0x10fb700311c40125be00861400416d05),
  (3,140398,0x891b40163f6008c3d00427f04),
  (3,141678,0x8a5b4018fba0090b600437004),
  (4,143384,0x1180b80329f4012ecc008a3700437205),
  (3,144665,0x8d460016efe00908500448a04),
  (3,145945,0x8e86001a8100095f400459404),
  (4,147654,0x120628034288013814008e7700458585),
  (3,148935,0x91718019c720097870046de04),
  (4,150644,0x126398035380013e7000915f0046f085),
  (3,151927,0x945d801a27c009a6700484a84),
  (4,153637,0x12c1200364a80144e800945500486305),
  (3,154921,0x974a001ba30009e970049d984),
  (4,156632,0x98f5c01854c009bd8004a3804),
  (3,157916,0x9a36c01e70600a42c004b8c04)]
private theorem ok325:Checked 325 379 :=
  batch_sound group325 (by decide +kernel) (by decide +kernel)
private def group379:List (Nat × Nat × Nat):=[
  (4,159629,0x9be3001b3fa00a1f7004bfb04),
  (4,161342,0x9d8f4018dd000a04b004c7604),
  (4,163056,0x13e778039a64015918009d91004ce505),
  (3,164341,0xa07d001dba800a8b9004e7504),
  (4,166056,0xa229c01bdc000a7ed004f0884),
  (4,167771,0xa3d6801a86a00a7a0004fa884),
  (4,169487,0x14b07003bf9001672800a40300500b85)]
private theorem ok379:Checked 379 406 :=
  batch_sound group379 (by decide +kernel) (by decide +kernel)
theorem rows0:Checked 0 406 :=
  (Checked.join (Checked.join (Checked.join ok0 (Checked.join ok16 ok32)) (Checked.join (Checked.join ok48 ok64) (Checked.join ok80 ok98))) (Checked.join (Checked.join (Checked.join ok118 ok142) (Checked.join ok169 ok200)) (Checked.join (Checked.join ok236 ok277) (Checked.join ok325 ok379))))
end Quad.Tasks.Inner.Exposure.Middle
end SourceQuadEntropyMiddleRows00
section SourceQuadEntropyMiddleRows01
namespace Quad.Tasks.Inner.Exposure.Middle
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
private def group406:List (Nat × Nat × Nat):=[
  (4,171204,0x14e61803c944016aca00a5ac0050da85),
  (4,172921,0x151bc003d304016e7200a7570051ab05),
  (3,174209,0xaa20002199a00b52800537a04),
  (4,175927,0xabcd802190600b69000544704),
  (4,177645,0xad7b0021fe600b87600552084),
  (5,179794,0x15f28803fa84017d5800ae2a00550085),
  (4,181514,0x16284804048801812600afea0055db85),
  (4,183234,0x165e08040e9c0184fc00b1ad0056b805),
  (4,184955,0xb49e801d3ac00b8f800580184),
  (4,186676,0xb64cc01f42c00bce600591004),
  (4,188398,0xb7fb4021cf000c147005a2904),
  (5,190550,0x1742a804388c0194c800b8e8005a4005),
  (4,192273,0xbbc4001e07600bfee005b8884),
  (4,193997,0xbd73002181200c598005cc304),
  (5,196151,0x17f1b00458dc01a10000be82005cfc85),
  (4,197876,0xc13cc01fd9200c6ce005e6484)]
private theorem ok406:Checked 406 472 :=
  batch_sound group406 (by decide +kernel) (by decide +kernel)
private def group472:List (Nat × Nat × Nat):=[
  (4,199601,0xc2ec0024bc800cde5005fc184),
  (5,201758,0xc507401f8e200c99b00602e84),
  (4,203484,0xc6b6c02543800d1be0061a604),
  (5,205642,0xc8d24020c3a00ce5000622984),
  (4,207369,0xca82002791000d7780063b904),
  (5,209528,0xcc9dc0238be00d4e300645384),
  (5,211688,0xceb9c02090e00d3020064fd84),
  (4,213416,0xd069c02890200ddaa0066b284),
  (5,215578,0xd2864025c3400dc7d00677084),
  (5,217740,0xd4a2c023c1200dbf700683e04),
  (5,219902,0xd6bf402251800dbfb00691884),
  (5,222066,0x1b1b8804ef3401d9fc00d8a70069c385),
  (5,224230,0x1b5f2804fba001deac00dacd006ad005),
  (5,226394,0x1ba2c805082401e36800dcf8006bdf05),
  (5,228560,0x1be6780514b801e82c00df28006cf105),
  (5,230725,0x1c2a2005215801ecfa00e15d006e0505)]
private theorem ok472:Checked 472 548 :=
  batch_sound group472 (by decide +kernel) (by decide +kernel)
private def group548:List (Nat × Nat × Nat):=[
  (5,232892,0x1c6dd8052e1001f1d200e397006f1b85),
  (5,235059,0xe58c8023dc400ea6c00707d04),
  (5,237227,0xe7aa8025c3a00ee9b0071c084),
  (5,239395,0xe9c8802837c00f35700731104),
  (5,241564,0xebe6c02b5de00f8b000746f84),
  (6,244168,0x1dce38056fac020aba00ef060074b285),
  (5,246338,0xf090402793400f86900765184),
  (5,248509,0xf2af002c30000ff830077db04),
  (6,251115,0x1ea750059858021a3800f62500782d85),
  (5,253287,0xf759802b5fc0102b1007a1204),
  (6,255894,0x1f3ca8071ec00224c600fafe007a8c85),
  (5,258068,0xfc04c02cbc6010848007c8384),
  (6,260677,0xfe910028662010567007d4a84),
  (5,262851,0x100b080307a4011063007f3104),
  (6,265462,0x1033d402cc4c010e9f00801504),
  (6,268073,0x105ca002a100010da500810b04)]
private theorem ok548:Checked 548 634 :=
  batch_sound group548 (by decide +kernel) (by decide +kernel)
private def group634:List (Nat × Nat × Nat):=[
  (6,270685,0x210ae00789d80245a6010a180081ee85),
  (5,272862,0x10a77403260e011b0700843804),
  (6,275475,0x10d048030f3a011bcd00855984),
  (6,278089,0x10f9200304de011d5b00868d84),
  (6,280704,0x1121fc0304c8011f990087d204),
  (6,283319,0x114ad8030e8a01228400892684),
  (6,285935,0x1173b80322de012626008a8c04),
  (6,288552,0x119c9c0341e0012a77008c0184),
  (6,291170,0x11c584036d96012f87008d8804),
  (7,294225,0x11f54002d1f4012766008e0884),
  (6,296844,0x121e2c030c12012df2008fb484),
  (6,299464,0x12471c0354d401353200916f84),
  (7,302521,0x24edc0087108028cde012ad80091f205),
  (6,305142,0x129fd40335720137fe00940384),
  (7,308201,0x259f40089a340299860130a90094ca05),
  (6,310824,0x12f89c0342cc013dd20096df04)]
private theorem ok634:Checked 634 732 :=
  batch_sound group634 (by decide +kernel) (by decide +kernel)
private def group732:List (Nat × Nat × Nat):=[
  (7,313885,0x2650e008c3ac02a6600136930097ae85),
  (6,316509,0x135170037e340146c5009a0384),
  (7,319571,0x138148034002014528009b2084),
  (7,322634,0x13b1240313c401447f009c5304),
  (6,325261,0x13da3003c61c01530c009eb784),
  (7,328325,0x140a1003a68c0153be00a00b84),
  (7,331391,0x1439f803972a01556a00a17604),
  (7,334457,0x1469e003946e0157e800a2f384),
  (7,337525,0x1499d0039e88015b4300a48504),
  (7,340593,0x14c9c003b55e015f7700a62a04),
  (7,343662,0x14f9b403da6601649100a7e384),
  (7,346731,0x1529a8040eb0016a8c00a9b084),
  (8,350240,0x15607c0367d401626900aa6c84),
  (7,353312,0x15907c03b02a016a3b00ac6604),
  (7,356384,0x15c07c040bc80172f100ae7204),
  (8,359895,0x15f758038c78016d6b00af6b04)]
private theorem ok732:Checked 732 844 :=
  batch_sound group732 (by decide +kernel) (by decide +kernel)
private def group844:List (Nat × Nat × Nat):=[
  (7,362969,0x16276004008c01780e00b1a404),
  (8,366483,0x165e48039d8a01745a00b2c704),
  (7,369558,0x168e5404307c0180f000b52b84),
  (8,373073,0x16c54003e372017f0200b67884),
  (8,376590,0x16fc3403ad46017e3e00b7df04),
  (7,379667,0x172c4804700c018ddd00ba8704),
  (8,383185,0x176340044bf0018ec800bc1584),
  (8,386704,0x179a3c043b2e0190d700bdbd84),
  (8,390224,0x17d13c043a300193e500bf7c04),
  (8,393745,0x18084004493e0197fe00c15204),
  (8,397267,0x183f48046876019d1f00c33f04),
  (8,400789,0x18765004997801a35100c54384),
  (9,404753,0x18b44003e41c019aad00c62e84),
  (8,408277,0x18eb50042e7601a30b00c86604),
  (8,411802,0x192264048e1601ac7800cab384),
  (9,415769,0x1960600408aa01a6ef00cbe504)]
private theorem ok844:Checked 844 971 :=
  batch_sound group844 (by decide +kernel) (by decide +kernel)
private def group971:List (Nat × Nat × Nat):=[
  (8,419296,0x19977c04860e01b2a300ce6684),
  (9,423265,0x19d58004215401af4300cfc904),
  (8,426793,0x1a0ca004c42401bd4800d27d04),
  (9,430764,0x1a4aac047a0201bc0700d41084),
  (9,434735,0x1a88b804487601bc1c00d5c104),
  (9,438708,0x358d980c542c03c1a401b90c00d78305),
  (8,442239,0x1afdf805155401d02b00daa884),
  (9,446214,0x1b3c1405115601d38500dca284),
  (9,450189,0x1b7a3005232e01d83200deb984),
  (9,454165,0x1bb850054a4601de2300e0ec04),
  (10,458584,0x1bfd5c0478aa01d48100e1fd04),
  (9,462562,0x1c3b8404c01001dcf900e46904),
  (9,466541,0x1c79b0051e0a01e6a500e6ee04),
  (10,470963,0x1cbec8048b0e01e0b800e85084),
  (9,474944,0x1cfcfc050b8801ed0500eb1084),
  (10,479368,0x1d421c049faa01e99b00ecaa84)]
private theorem ok971:Checked 971 1115 :=
  batch_sound group971 (by decide +kernel) (by decide +kernel)
private def group1115:List (Nat × Nat × Nat):=[
  (9,483350,0x1d8054054a7201f89800efa484),
  (10,487776,0x1dc57c04feb601f7a900f17684),
  (10,492203,0x1e0aa804cdf001f83e00f36904),
  (9,496189,0x1e48f005c02e020b6600f6bb04),
  (10,500617,0x1e8e2005af08020e6d00f8e404),
  (10,505047,0x1ed35805b76a0212f800fb2d84),
  (10,509478,0x1f189405d7400218ea00fd9504),
  (11,514353,0x1f64c004f660020ebe00fed584),
  (10,518786,0x1faa04053dba0217a301017e84),
  (10,523220,0x1fef4c059d3e0221e001044384),
  (10,527654,0x203494061c94022da701072784),
  (11,532533,0x2080d00588720228f50108e184),
  (10,536970,0x20c6240638f00237df010c0884),
  (11,541851,0x21126805d19c023616010e0184),
  (11,546733,0x215eb0058cb402360901101e84),
  (11,551616,0x21aafc05627202378a01125c84)]
private theorem ok1115:Checked 1115 1278 :=
  batch_sound group1115 (by decide +kernel) (by decide +kernel)
private def group1278:List (Nat × Nat × Nat):=[
  (10,556057,0x21f060067072024caf01160884),
  (11,560942,0x223cb4066dac02510701188404),
  (11,565828,0x22890c068908025721011b2484),
  (12,571159,0x22dc58059434024c80011c9804),
  (11,576047,0x2328b805de5a0255eb011f8084),
  (11,580936,0x23751c06444a0260e501228904),
  (11,585826,0x23c18406cdb8026d990125b404),
  (12,591162,0x2414e406349002693e0127af84),
  (11,596054,0x24615406f7f2027981012b2504),
  (12,601391,0x24b4b8069216027871012d6684),
  (12,606730,0x2508240651f4027952012fd004),
  (12,612069,0x255b90063004027bf901325e84),
  (12,617410,0x25af040628ec02805901351184),
  (12,622751,0x260278063c5602867e0137ea04),
  (12,628094,0x2655f4066a68028e64013ae784),
  (12,633437,0x26a97006b69c029826013e0b84)]
private theorem ok1278:Checked 1278 1462 :=
  batch_sound group1278 (by decide +kernel) (by decide +kernel)
private def group1462:List (Nat × Nat × Nat):=[
  (12,638782,0x26fcf40723ee02a3bb01415484),
  (13,644572,0x27576c067202029de801436a04),
  (12,649919,0x27aaf80718ca02ad6201470504),
  (13,655711,0x28057806a26002ab4201496804),
  (12,661059,0x285908078db202bea1014d5204),
  (13,666854,0x28b394074d1602c03901500384),
  (13,672650,0x290e2407317602c3e90152e004),
  (13,678446,0x2968b40736ec02c99b0155e604),
  (13,684244,0x29c34c075c5002d14501591484),
  (13,690042,0x2a1de407a3fe02daf7015c6c84),
  (13,695842,0x2a788408116602e6b4015fed84),
  (14,702088,0x2ada1c07475a02e07801623704),
  (13,707889,0x2b34c007f7d602f08c01661184),
  (14,714138,0x2b966407743402ee6e0168af84),
  (13,719941,0x2bf11008730c0302db016ce104),
  (14,726191,0x2c52b8082f1e0304e7016fd504)]
private theorem ok1462:Checked 1462 1670 :=
  batch_sound group1462 (by decide +kernel) (by decide +kernel)
private def group1670:List (Nat × Nat × Nat):=[
  (14,732442,0x2cb4640815440309410172f784),
  (14,738694,0x2d16140821d0030fd901764784),
  (14,744947,0x2d77c80854660318ac0179c484),
  (14,751201,0x2dd98008aef60323b9017d6e04),
  (15,757902,0x5c8468158e0c06a8fe03107e017fad85),
  (14,764158,0x2ea3f4086d34032c2a0183e684),
  (15,770861,0x5e196015ee8006c78c031ea101869a85),
  (14,777118,0x2f6e7408cc22033ddc018b1904),
  (15,783823,0x5fae70164fa006e68a032cfe018da405),
  (15,790529,0x60800016816c06f64603344501913485),
  (15,797235,0x61519016b36007061e033b9a0194cc05),
  (15,803942,0x62232816e5880716160342ff01986b85),
  (15,810650,0x62f4c81717d4072626034a71019c1205),
  (15,817359,0x63c670174a4c0736540351f3019fc005),
  (3,818701,0x63f0601),
  (14,824963,0x64b4101)]
private theorem ok1670:Checked 1670 1891 :=
  batch_sound group1670 (by decide +kernel) (by decide +kernel)
private def group1891:List (Nat × Nat × Nat):=[
  (14,831226,0x6577c81),
  (14,837490,0x663b881),
  (14,843754,0x66ff481),
  (14,850019,0x67c3101),
  (15,856731,0x6894d01),
  (14,862997,0x6958a01),
  (15,869711,0x6a2a701),
  (14,875978,0x6aee481),
  (15,882693,0x6bc0201),
  (15,889408,0x6c91f81),
  (15,896124,0x6d63d81),
  (15,902840,0x6e35b81),
  (15,909557,0x6f07a01),
  (16,916722,0x6fe7881),
  (15,923440,0x70b9781),
  (15,930158,0x718b681)]
private theorem ok1891:Checked 1891 2126 :=
  batch_sound group1891 (by decide +kernel) (by decide +kernel)
private def group2126:List (Nat × Nat × Nat):=[
  (16,937324,0x726b581),
  (16,944491,0x734b501),
  (16,951657,0x742b401),
  (16,958825,0x750b401),
  (16,965992,0x75eb381),
  (16,973160,0x76cb381),
  (16,980328,0x77ab381),
  (17,987945,0x7899401),
  (16,995113,0x7979401),
  (17,1002730,0x7a67481),
  (16,1009899,0x7b47501),
  (17,1017516,0x7c35581),
  (17,1025133,0x7d23601),
  (17,1032751,0x7e11701),
  (18,1040816,0x7f0d781),
  (17,1048433,0x7ffb801)]
private theorem ok2126:Checked 2126 2390 :=
  batch_sound group2126 (by decide +kernel) (by decide +kernel)
private def group2390:List (Nat × Nat × Nat):=[
  (17,1056051,0x80e9901),
  (18,1064116,0x81e5981),
  (18,1072182,0x82e1a81),
  (17,1079799,0x83cfb01),
  (18,1087864,0x84cbb81),
  (18,1095929,0x85c7c01),
  (19,1104441,0x86d1c01),
  (18,1112506,0x87cdc81),
  (18,1120570,0x88c9c81),
  (19,1129082,0x89d3c81),
  (19,1137593,0x8addc01),
  (18,1145656,0x8bd9b81),
  (19,1154166,0x8ce3a81),
  (19,1162676,0x8ded981),
  (20,1171634,0x8f05881),
  (19,1180142,0x900f681)]
private theorem ok2390:Checked 2390 2684 :=
  batch_sound group2390 (by decide +kernel) (by decide +kernel)
private def group2684:List (Nat × Nat × Nat):=[
  (20,1189098,0x9127481),
  (19,1197605,0x9231201),
  (20,1206560,0x9348f81)]
private theorem ok2684:Checked 2684 2743 :=
  batch_sound group2684 (by decide +kernel) (by decide +kernel)
theorem rows406:Checked 406 2743 :=
  (Checked.join (Checked.join (Checked.join ok406 (Checked.join ok472 ok548)) (Checked.join (Checked.join ok634 ok732) (Checked.join ok844 ok971))) (Checked.join (Checked.join (Checked.join ok1115 ok1278) (Checked.join ok1462 ok1670)) (Checked.join (Checked.join ok1891 ok2126) (Checked.join ok2390 ok2684))))
end Quad.Tasks.Inner.Exposure.Middle
end SourceQuadEntropyMiddleRows01
section SourceQuadEntropyMiddleRows02
namespace Quad.Tasks.Inner.Exposure.Middle
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
private def group2743:List (Nat × Nat × Nat):=[
  (20,1215513,0x9460c01),
  (20,1224465,0x9578801),
  (20,1233417,0x9690401),
  (20,1242367,0x97a7f01),
  (21,1251764,0x98cd981),
  (20,1260712,0x99e5381),
  (21,1270107,0x9b0ad01),
  (21,1279500,0x9c30581),
  (21,1288891,0x9d55d01),
  (21,1298281,0x9e7b401),
  (21,1307669,0x9fa0a01),
  (22,1317503,0xa0d3f01),
  (21,1326888,0xa1f9381),
  (22,1336718,0xa32c681),
  (22,1346546,0xa45f881),
  (22,1356372,0xa592981)]
private theorem ok2743:Checked 2743 3078 :=
  batch_sound group2743 (by decide +kernel) (by decide +kernel)
private def group3078:List (Nat × Nat × Nat):=[
  (22,1366195,0xa6c5901),
  (22,1376017,0xa7f8801),
  (23,1386282,0xa939481),
  (23,1396545,0xaa7a001),
  (22,1406358,0xabaca81),
  (23,1416616,0xaced381),
  (23,1426870,0xae2da81),
  (24,1437566,0xaf7be81),
  (23,1447814,0xb0bc281),
  (24,1458504,0xb20a381),
  (23,1468745,0xb34a401),
  (24,1479428,0xb498181),
  (24,1490106,0xb5e5c81),
  (25,1501225,0xb741401),
  (24,1511895,0xb88eb01),
  (25,1523005,0xb9e9e01)]
private theorem ok3078:Checked 3078 3452 :=
  batch_sound group3078 (by decide +kernel) (by decide +kernel)
private def group3452:List (Nat × Nat × Nat):=[
  (24,1533666,0xbb37081),
  (25,1544766,0xbc91e81),
  (25,1555861,0xbdeca01),
  (26,1567394,0xbf55081),
  (25,1578478,0xc0af681),
  (26,1589999,0xc217701),
  (25,1601070,0xc371681),
  (26,1612578,0xc4d9081),
  (26,1624079,0xc640701),
  (27,1636014,0xc7b5681),
  (26,1647500,0xc91c581),
  (27,1659419,0xca90d01),
  (27,1671330,0xcc05081),
  (27,1683232,0xcd78f81),
  (27,1695124,0xceec981),
  (27,1707006,0xd05fe81)]
private theorem ok3452:Checked 3452 3868 :=
  batch_sound group3452 (by decide +kernel) (by decide +kernel)
private def group3868:List (Nat × Nat × Nat):=[
  (28,1719318,0xd1e0a81),
  (28,1731618,0xd361081),
  (28,1743907,0xd4e1101),
  (28,1756183,0xd660b01),
  (28,1768446,0xd7dfe81),
  (29,1781133,0xd96c601),
  (28,1793368,0xdaeab81),
  (29,1806024,0xdc76381),
  (29,1818664,0xde01381),
  (30,1831721,0xdf99401),
  (29,1844324,0xe123181),
  (30,1857341,0xe2b9e01),
  (30,1870336,0xe44ff81),
  (30,1883307,0xe5e5501),
  (30,1896253,0xe779e01),
  (31,1909602,0xe91b081)]
private theorem ok3868:Checked 3868 4333 :=
  batch_sound group3868 (by decide +kernel) (by decide +kernel)
private def group4333:List (Nat × Nat × Nat):=[
  (31,1922921,0xeabb401),
  (30,1935779,0xec4d101),
  (5,1937918,0xec8fe81),
  (1,1453,0x0),
  (1,2168,0x0),
  (1,2888,0x0),
  (1,3612,0x0),
  (1,4341,0x0),
  (1,5073,0x0),
  (2,6546,0x2c1080664403e2100b3902),
  (2,8029,0x4110807d7004e2100c1e02),
  (3,10269,0xbc210140e00f44201deb01188402f3401d108058840362100adc05),
  (3,12524,0x3c884061d603410806e1c0462100bba83),
  (4,15551,0x2684203cbe02088403ea402c1080663404a2100be784),
  (5,19360,0x25cf824c4203a5d022084040a603210806bd40542100c9e85),
  (6,23961,0x2ecc02684203cfa026884045980391080748c0642100da205)]
private theorem ok4333:Checked 4333 4430 :=
  batch_sound group4333 (by decide +kernel) (by decide +kernel)
private def group4430:List (Nat × Nat × Nat):=[
  (8,30139,0x2602103add028c4203f8a02b88404c06044108080ac07a2100f1a05),
  (10,37918,0x17c10825074162210228301944202a98029084048ee04c108089c809221010d906),
  (12,47319,0x3aa2105c6b0290420409803788405bc00601080a3dc0b821013ab05),
  (15,59153,0x910420e71005d884091660851080d4a40ec210180981c84202e6f03788405bb406f1080b69c0de21016c988),
  (19,74250,0x488244682107106833c420500c04e88407b8a0901080e3f81182101bb986),
  (24,93458,0x3731085b4442922103fb1834842050bf05b88408dd20af1081108015821021a106),
  (30,117643,0x1120421cb8a09f8840f8880ee108171641b82102a8884),
  (37,147686,0xa8221120728688420a4b80950840e8401111081a794218210339e85),
  (47,186119,0xd0e2116b83097c420f4660c008412b60156108214a8298210409d85),
  (58,233880,0xea4211c8cb88e0420e3c80dd08415c501a110828e0c334210507d85),
  (73,294402,0x7f41091f804846210dec28950420ef291088841a35420210832db83fa21064fe86),
  (91,370343,0x2878425a6a61b58842d3cc2a4108446d0502210810504),
  (114,466065,0x19a82138e48147c4222df51b18842cc0232110852088626210a11885),
  (142,585971,0x4070428f0f22ac0844973e4111086ce607ba210cd6b04)]
private theorem ok4430:Checked 4430 5110 :=
  batch_sound group4430 (by decide +kernel) (by decide +kernel)
private def group5110:List (Nat × Nat × Nat):=[
  (178,736998,0xb3ee553e884bb5de593108999649bc21108bb04),
  (222,926027,0xe214a74b085022626f9108c2cb4c1e2114e8704),
  (278,1163084,0x8dfa5c4bc42a93ab3a98847ae96753108d37f0ea62119c8e05),
  (347,1458261,0x44bc436405449a084a56ae7721090df9cea62120aa304),
  (434,1823054,0x1bd14d89788678fb4b081098a41d2d0212a37604),
  (543,2093568,0x1ff1ff897886af80edae109e66957e2213531684),
  (678,2093568,0xff8ffc4bc4338024849885260def1d10a16a95dce2141ee105)]
private theorem ok5110:Checked 5110 7790 :=
  batch_sound group5110 (by decide +kernel) (by decide +kernel)
private def group7790:List (Nat × Nat × Nat):=[
  (848,2093568,0x44bc43ff1ff89788677d2712f10ad0aae25e21540d204),
  (160,2093568,0x897887fe3ff12f10bebd3e25e215ab4183),
  (1,1731,0x0),
  (1,2782,0x0),
  (1,3843,0x0),
  (1,4913,0x0),
  (1,5989,0xbb201),
  (1,7071,0xdcf01),
  (2,9249,0x242000112402),
  (2,11443,0xb2c807c21014b102),
  (3,14756,0xe68c09a210192f82),
  (3,18093,0x8d58078108117580c02101cab83),
  (4,22571,0x709040b0540961081523c0c0210208e83),
  (5,28206,0x5d8840dc5a096108198440f0210249003),
  (6,35014,0x750841118a0bb1081e3140f021027f203),
  (8,44154,0x48c420ac790918841440e0e910822c2012a2102b0184)]
private theorem ok7790:Checked 7790 8837 :=
  batch_sound group7790 (by decide +kernel) (by decide +kernel)
private def group8837:List (Nat × Nat × Nat):=[
  (10,55661,0x2da2106cb60858816d110358ec3a0409208816ed60bb1081f3480c021020bc05),
  (12,69567,0x29d2071c4410fbe1459038e220847b090c816c1103a71424621054ca82e84206ab103b88409a6a05f1080f32409821018f588),
  (15,87070,0x1541d1749038e22098b5048c420bb2705d0840de38095108155c40ee2102487817c42041f502f88407aca05f1080e93c0be2101c0d0130420367802608406a6604c1080d10009821019c1013042032ea026084064e204c1080c84809821018e212),
  (19,109395,0x1ff9058e220d5a905b0420d81905d0840e2d609510815a780ee21025c501dc420460302f884085e605f108104880be210200789),
  (24,137794,0x4f320de44421a410e388425cbc0e910822b4812a210335c82544205a2a04a8840a99a077108149100ee210287e88),
  (30,173541,0x152f21450837a1108aa182482105a4682ec4207ebb05d8840ddea0bb1081a45c12c210335187),
  (37,217931,0x1a9a5183c8458110a7ac82da210689703a842097ce07508410f780ea10820920176210402087),
  (47,274696,0x10c41cea642b708874cc01c81084b5b0248210618e8490420ab580920841480c12410828650248210505f08),
  (58,345202,0xa88e2457108c2ca0472210c1d505b0420f25b0b60841aa1816c108333d42d8210654307),
  (73,434488,0x5f811532223509b8de44222ca30e388426bf61c710842f9c38e21080b185)]
private theorem ok8837:Checked 8837 9162 :=
  batch_sound group8837 (by decide +kernel) (by decide +kernel)
private def group9162:List (Nat × Nat × Nat):=[
  (91,546421,0x1e024142b3a15b4423cf1f163884338042391085520c472210a23585),
  (114,687342,0x44bc90901129f3b4adc211dbeb8b20421e88b16408434b622c810865c68474210c9d006),
  (142,863560,0x8979225e22696a39b24424c88a1bd0844c22637a1088420c590210ffd485),
  (178,1084931,0x8470134fc428abaf36408490712457108b40508ae211477985),
  (222,1360774,0x112f244bc454c38554d084d335656e108e7b24adc2119e1884),
  (278,1703574,0x33fd2b12f244bc4531f8c43d884c02ca6c910912768adc21203a305),
  (347,2093824,0xff97fc4bc431313e69f885396f287a10967994d902128e4185),
  (434,2093824,0x3fe5ff12f244bc458e6cf6a008523912a9a109ae3190f6213314005)]
private theorem ok9162:Checked 9162 10968 :=
  batch_sound group9162 (by decide +kernel) (by decide +kernel)
private def group10968:List (Nat × Nat × Nat):=[
  (543,2093824,0x112f20ffcbfe25e489788a57416d4010a44fcd534214116c04),
  (678,2093824,0x7fcbfe25e489788b9957312f10aef845a80215242984),
  (848,2093824,0x112f20ffcbfe25e489788becdf712f10b9ca4225e216711884),
  (160,2093824,0x225e489788bfe5ff12f10c4954625e216d22003),
  (1,2007,0x0),
  (1,3392,0x0),
  (1,4791,0x0),
  (1,6203,0xc1d01),
  (1,7623,0xee301),
  (1,9052,0x235b00117682),
  (2,11928,0x2e9700161402)]
private theorem ok10968:Checked 10968 13205 :=
  batch_sound group10968 (by decide +kernel) (by decide +kernel)
private def group13205:List (Nat × Nat × Nat):=[
  (2,14825,0x39e80019e982),
  (3,19201,0x5e18409600004867001d8483),
  (3,23608,0xb86e0051b0001eed03),
  (4,29521,0xe6a00ba2081c0800ee2102c0203),
  (5,36963,0x74904120c40e920821e0c0ee21031f183),
  (6,45954,0x91904167020e9208278e412a21037ba03),
  (8,58024,0xb69041c54e124203a8440c95007510176220444883),
  (10,73218,0x71c8211e010e3902d8220857805b0812311038304174210433784),
  (12,91578,0x8e482165b911c9042b8f42392071c4414aeb11c9038e220a38588e481c711050dec38e40b608827cfc1c7205b0441375d0e3902d822093d705b081231103eba417421047f98a),
  (15,114684,0x590410dffd88e882189ea11d10390220bd4e08e881c81105d52847440e40882dfe023a207204416a9511d10390220b1a708e881c8110562e447440e408828ce81c8205b444122db092101d42205b3e0b),
  (19,144151,0x37a2088cc58590410e5e58b20823a1106de18590411d088361c42c8208e8441ac6216410474220d3fc8b20823a11068dd0590411d08833e182c8208e84419a8c16410474220cb0d88e881c81106401447440e408830e6e23a207204417a9c11d10390220b0f28720816d1104a7ec176210442190)]
private theorem ok13205:Checked 13205 13292 :=
  batch_sound group13205 (by decide +kernel) (by decide +kernel)
theorem rows2743:Checked 2743 13292 :=
  (Checked.join (Checked.join (Checked.join ok2743 (Checked.join ok3078 ok3452)) (Checked.join ok3868 (Checked.join ok4333 ok4430))) (Checked.join (Checked.join ok5110 (Checked.join ok7790 ok8837)) (Checked.join ok9162 (Checked.join ok10968 ok13205))))
end Quad.Tasks.Inner.Exposure.Middle
end SourceQuadEntropyMiddleRows02
