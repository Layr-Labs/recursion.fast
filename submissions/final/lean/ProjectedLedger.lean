import RecursionFast.Contract.Security
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
namespace Lvm6.ProjectedLedger
open RecursionFast
open scoped NNReal
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
def q:ℕ:=2^128
def limb:ℕ:=2^64
def previous:ℚ:=(logCap:ℚ) / 2^256
def unitCost:ℚ:=1 / (2048 * (q:ℚ))
inductive Stage where
  | outer
  | middle
namespace Stage
def n:Stage→ℕ | .outer => 2^22 | .middle => 2^21
def m:Stage→ℕ | .outer => 16 | .middle => 12
def agreement:Stage→ℕ | .outer => 211977 | .middle => 12905
def size:Stage→ℕ | .outer => 940 | .middle => 3367
def loss:Stage→ℕ | .outer => 2 | .middle => 4
def drift:Stage→ℕ | .outer => 7873 | .middle => 1411
def draws:Stage→ℕ | .outer => 25 | .middle => 15
def last (a:Stage):ℕ:=(a.n - a.agreement + 1 + a.loss) / (a.loss + 1)
def threshold (a:Stage):ℕ:=a.agreement + a.loss
/-- The short outer fold retains the price of the original five rounds. -/
def rounds:Stage→ℕ | .outer => 5 | .middle => 4
def vars (a:Stage) (j:ℕ):ℕ:=a.m + a.rounds - 1 - j
/-- The first three folds preserve the agreement set without losses. -/
def stepLoss:Stage→ℕ→ℕ
  | .outer, j => if j < 2 then 0 else 1
  | .middle, _ => 1
def cumLoss (a:Stage):ℕ→ℕ
  | 0 => 0
  | j+1 => cumLoss a j + stepLoss a j
theorem cumLoss_four (a:Stage):cumLoss a 4=a.loss:=by cases a <;> decide
def bound (a:Stage) (j:ℕ):ℕ:=
  let d:=stepLoss a j
  (a.n - a.agreement + 1 + d) / (d+1)
def late (a:Stage):ℕ:=a.agreement + a.rounds * a.loss - 1 + a.drift
theorem threshold_le (a:Stage):a.threshold≤a.agreement + a.rounds * a.loss:=by
  cases a <;> decide +kernel
theorem last_spec (a:Stage) :
    1 < a.last∧(a.last-1)*(a.loss+1) < a.n-a.agreement+1 ∧
      a.n-a.agreement+1≤a.last*(a.loss+1)∧a.late < a.n ∧
      a.n^5∣2^256∧5∣a.draws:=by
  cases a <;> decide +kernel
end Stage
def bin (n k:ℕ):ℕ:=n.descFactorial k / k.factorial
theorem bin_eq (n k:ℕ):bin n k=n.choose k :=
  (Nat.choose_eq_descFactorial_div_factorial n k).symm
def parity:ℚ :=
  let supports:=bin Stage.outer.n 0 + bin Stage.outer.n 1 + bin Stage.outer.n 2
  let errors:=bin 84186 1 + bin 84186 2 * 2^32 +
    bin 84186 3 * (2^32)^2 + bin 84186 4 * (2^32)^3
  ((Stage.outer.size * supports * errors:ℕ):ℚ) * (20 / (q:ℚ))^3
def shear (a:Stage):ℚ:=(a.size:ℚ) / (q * ((q:ℚ) - a.n))
def scalar (a:Stage):ℚ:=2 * (a.size:ℚ) / q
def traceZero (a:Stage):ℚ:=(a.size:ℚ) / ((q:ℚ) - a.n - 1) + scalar a
def fourPoints (a:Stage):ℚ :=
  (((q + 1) * bin a.size 2:ℕ) + ((bin q 3 * a.size^3:ℕ):ℚ) / bin a.last 2) *
    ((a.m:ℚ) / q)^4
def lastScalar (a:Stage):ℚ:=((a.last:ℚ) + 2) / q
def lastBatch (a:Stage):ℚ:=4 * (a.size:ℚ) / q
def sample (a:Stage):ℚ:=((a.late:ℚ) / a.n)^a.draws
def separate (size vars:ℕ):ℚ:=(bin size 2:ℚ) * ((vars:ℚ) / q)^2
def probePrice (a:Stage) (j:ℕ):ℚ :=
  (((q + 1) * bin a.size 2:ℕ) + ((bin q 3 * a.size^3:ℕ):ℚ) / bin (a.bound j) 2) *
    ((a.vars j:ℚ) / q)^4
/-- The fifth tail pays for the union over the preceding folding scalar. -/
def pairPrice (a:Stage) (j:ℕ):ℚ :=
  probePrice a j + (a.vars (j+1):ℚ) * probePrice a (j+1)
def scalarPrice (a:Stage) (j:ℕ):ℚ:=((a.bound j:ℚ) + 2) / q
def batchPrice (a:Stage) (j:ℕ):ℚ:=((4+j%2:ℕ):ℚ) * (a.size:ℚ) / q
inductive Ticket where
  | packing
  | outerP0 | outerX0 | outerB0 | outerX1 | outerB1
  | outerP2 | outerX2 | outerB2 | outerX3 | outerB3
  | binding | outerQueries | outerCarry
  | middleP0 | middleX0 | middleB0 | middleX1 | middleB1
  | middleP2 | middleX2 | middleB2 | middleX3 | middleB3
  | middleQueries | middleCarry
def raw:Ticket→ℚ
  | .packing => (Stage.outer.size:ℚ) / q
  | .outerP0 => pairPrice .outer 0 + parity
  | .outerX0 => scalarPrice .outer 0
  | .outerB0 => batchPrice .outer 0
  | .outerX1 => scalarPrice .outer 1
  | .outerB1 => batchPrice .outer 1
  | .outerP2 => pairPrice .outer 2
  | .outerX2 => scalarPrice .outer 2
  | .outerB2 => batchPrice .outer 2
  | .outerX3 => scalarPrice .outer 3
  | .outerB3 => batchPrice .outer 3
  | .binding => separate Stage.middle.size 16
  | .outerQueries => sample .outer
  | .outerCarry => ((Stage.outer.draws+2)*Stage.middle.size:ℕ) / (q:ℚ)
  | .middleP0 => pairPrice .middle 0
  | .middleX0 => scalarPrice .middle 0
  | .middleB0 => batchPrice .middle 0
  | .middleX1 => scalarPrice .middle 1
  | .middleB1 => batchPrice .middle 1
  | .middleP2 => pairPrice .middle 2
  | .middleX2 => scalarPrice .middle 2
  | .middleB2 => batchPrice .middle 2
  | .middleX3 => scalarPrice .middle 3
  | .middleB3 => batchPrice .middle 3
  | .middleQueries => sample .middle
  | .middleCarry => (Stage.middle.draws*6159:ℕ) / (q:ℚ)
def cutoff:Ticket→ℕ
  | .packing => 17631113434812154
  | .outerP0 => 360128520127277226
  | .outerX0 => 4161695949035
  | .outerB0 => 4407778358703038
  | .outerX1 => 4161695949035
  | .outerB1 => 3526222686962430
  | .outerP2 => 155645600763180057
  | .outerX2 => 8323387717911
  | .outerB2 => 4407778358703038
  | .outerX3 => 8323387717911
  | .outerB3 => 3526222686962430
  | .binding => 16589447260814064013
  | .outerQueries => 5017178537172
  | .outerCarry => 182305895221852
  | .middleP0 => 2403970026266019
  | .middleX0 => 15903304042623
  | .middleB0 => 1230564792747506
  | .middleX1 => 15903304042623
  | .middleB1 => 984451834198005
  | .middleP2 => 5099673596616399
  | .middleX2 => 15903304042623
  | .middleB2 => 1230564792747506
  | .middleX3 => 15903304042623
  | .middleB3 => 984451834198005
  | .middleQueries => 14718696232115
  | .middleCarry => 179393263286501
def scheduled (p:ℚ):ℕ :=
  let c:=(2046 * limb * p.den) / (2048 * q * p.num.natAbs)
  min (limb-1) c * 1840 / 2046
def gated (t:Ticket):ℚ:=(cutoff t:ℚ) / limb * raw t
theorem ticket_checked (t:Ticket) :
    0 < raw t∧raw t≤1∧cutoff t=scheduled (raw t) ∧
    0 < cutoff t∧cutoff t < limb∧limb / cutoff t < 2^32 ∧
    gated t≤1840 * unitCost∧gated t + previous≤1856 * unitCost:=by
  cases t <;> decide +kernel
theorem front_checked :
    separate 940 22 + previous≤1856 * unitCost ∧
    (3217084055851169:ℚ) / limb * (5 * 940 / q) + previous≤1856 * unitCost ∧
    (3217084055851169:ℚ) / limb * (6 * 940 / q)≤2023 * unitCost:=by
  decide +kernel
theorem terminal_checked :
    (2023:ℚ) / 2^139=2023 * unitCost ∧
    (2:ℚ) / q / 4≤2023 * unitCost ∧
    (18:ℚ) / q / 32≤2023 * unitCost ∧
    (8:ℚ) / q / 16≤2023 * unitCost ∧
    ((695:ℚ) / 2^22)^9 / 2^15≤2023 * unitCost ∧
    1856 * unitCost < ((695:ℚ) / 2^22)^9 / 2^15:=by
  decide +kernel
def bits:Stage→ℕ | .outer => 221 | .middle => 224
def span:Stage→ℕ | .outer => 2048 | .middle => 256
def ramp:Stage→ℕ | .outer => 192 | .middle => 34
def hit (a:Stage):ℚ:=(logCap:ℚ) / 2^(bits a)
def inBlock (a:Stage):ℚ:=(((a.late + span a:ℕ):ℚ) / a.n)^a.draws
theorem future_checked (a:Stage) :
    hit a ^ 2 + a.n * hit a * inBlock a ≤
       (2 * a.n * hit a)^2 + 2 * a.n * hit a * inBlock a ∧
    (2 * a.n * hit a)^2 + 2 * a.n * hit a * inBlock a≤(1:ℚ) / 2^153:=by
  cases a <;> decide +kernel
def rho:ℚ:=125 / 2^123
theorem growth_checked :
    (1 + (8:ℚ) / logCap) * (1 + (5:ℚ) / (2 * logCap))^3≤1 + rho ∧
    rho / 8192=1000 * unitCost ∧
    8193 * (4096:ℚ)^512 < 2^59 * 3971^512 ∧
    (1 - rho * 2^111) * 4096=3971:=by
  decide +kernel
set_option exponentiation.threshold 16384 in
theorem drift_checked (a:Stage) :
    2^59 * (ramp a)^a.drift≤(ramp a+1)^a.drift:=by
  cases a <;> decide +kernel
inductive Role where
  | inherited | node | projected (t:Ticket) | root | longLabel | shortLabel | other
def charge:Role→ℚ
  | .inherited => 2023 * unitCost + 3 * previous
  | .node => 2046 * unitCost
  | .projected t => gated t + previous + 3 * previous
  | .root => 4 * previous
  | .longLabel => (logCap:ℚ) / 2^252 + 3 * previous
  | .shortLabel => rho / 8192 + 3 * previous
  | .other => 3 * previous
theorem fee_checked:3 * previous=24 * unitCost:=by decide +kernel
theorem role_bound (r:Role):charge r≤2047 * unitCost:=by
  cases r with
  | projected t =>
    have h:=(ticket_checked t).2.2.2.2.2.2.2
    exact (add_le_add_left h (3 * previous)).trans (by decide +kernel)
  | _ => decide +kernel
def staticFailures:ℚ:=(44 + 96 * 2^26) / 2^185 + 3 / 2^160
def extra:ℚ:=1 / 2^192 + 1 / 2^153
theorem slack_checked :
    (38:ℚ) / 2^174 + 2 / 2^188 + (101084+94462) / 2^197 < 1 / 2^160 ∧
    extra≤1 / 2^142∧staticFailures + 1 / 2^142 < unitCost ∧
    2047 * unitCost + extra + staticFailures < 1 / (q:ℚ):=by
  decide +kernel
noncomputable section
def nn (p:ℚ):ℝ≥0:=Real.toNNReal (p:ℝ)
theorem nonce_bound (t:Ticket) :
    (cutoff t:ℝ≥0) / 2^64 * nn (raw t) + (logCap:ℝ≥0) / 2^256 ≤
      1856 / (2048 * 2^128):=by
  have h:=ticket_checked t
  have hn:(0:ℝ)≤raw t:=by exact_mod_cast h.1.le
  have hq:=h.2.2.2.2.2.2.2
  unfold gated limb previous unitCost q at hq
  rw [← NNReal.coe_le_coe]
  unfold nn
  push_cast
  rw [Real.coe_toNNReal _ hn]
  rw [← mul_one (1856:ℝ),mul_div_assoc]
  have hreal:=(Rat.cast_le (K:=ℝ)).mpr hq
  push_cast at hreal
  norm_num at hreal ⊢
  exact hreal
theorem role_bound_nn (r:Role) :
    nn (charge r)≤2047 / (2048 * (2:ℝ≥0)^128):=by
  have h:=role_bound r
  unfold unitCost q at h
  refine Real.toNNReal_le_iff_le_coe.mpr ?_
  push_cast
  rw [← mul_one (2047:ℝ),mul_div_assoc]
  have hreal:=(Rat.cast_le (K:=ℝ)).mpr h
  push_cast at hreal
  norm_num at hreal ⊢
  exact hreal
end
theorem history_checked :
    previous=8 * unitCost ∧
    (logCap:ℚ) / 2^252=128 * unitCost ∧
    logCap=2^120:=by
  decide +kernel
def short:Stage→List (ℕ × ℕ)
  | .outer => [(1,221),(2,221),(4,223),(8,225),(16,227),(32,229),
                (64,231),(128,233),(256,236),(512,239),(1024,243),(2048,251)]
  | .middle => [(1,224),(2,226),(4,228),(8,230),(16,232),(32,235),
                 (64,237),(128,241),(256,246)]
def factor (a:Stage) (g:ℕ):ℚ:=(1 + 1 / (ramp a:ℚ))^g
def price (b:ℕ):ℚ:=(2:ℚ)^b / 2^240
def witness (b:ℕ):ℚ:=(Nat.sqrt (20 * 2^b / 2^222):ℚ) / 512
def admissible (a:Stage) (g b:ℕ):Bool :=
  decide (g≤span a∧bits a≤b∧b < 252 ∧
   ((5/16≤price b∧factor a g≤7/2 * (1 + 8*price b)) ∨
    ((witness b)^2≤20 * price b∧factor a g≤(1 + witness b)^2)))
theorem widths_checked (a:Stage) :
    (short a).all (fun p => admissible a p.1 p.2)=true:=by
  cases a <;> decide +kernel
theorem short_excess (a:Stage) (g b:ℕ) (hp:(g,b)∈short a)
    (x:ℝ) (hx:0≤x) (hx':x≤5/2) :
    x * ((factor a g:ℝ) / (1+x) - 1)≤20 * (price b:ℝ):=by
  have h:=List.all_eq_true.mp (widths_checked a) (g,b) hp
  have h':=(of_decide_eq_true h).2.2.2
  have hs:x * (factor a g:ℝ)≤(1+x)*(x+20*(price b:ℝ)):=by
    rcases h' with ⟨hb,hk⟩ | ⟨hb,hk⟩
    · have hb':=(Rat.cast_le (K:=ℝ)).mpr hb
      have hk':=(Rat.cast_le (K:=ℝ)).mpr hk
      push_cast at hb' hk'
      refine (mul_le_mul_of_nonneg_left hk' hx).trans ?_
      have hn:0≤8 * (price b:ℝ) - x:=by linarith
      linarith only [mul_nonneg (sub_nonneg.mpr hx') hn]
    · have hb':=(Rat.cast_le (K:=ℝ)).mpr hb
      have hk':=(Rat.cast_le (K:=ℝ)).mpr hk
      push_cast at hb' hk'
      refine (mul_le_mul_of_nonneg_left hk' hx).trans ?_
      have hn:=mul_le_mul_of_nonneg_left hb' (show (0:ℝ)≤1+x by linarith)
      linarith only [hn,sq_nonneg (x-(witness b:ℝ))]
  rw [mul_sub,mul_one,sub_le_iff_le_add,← mul_div_assoc,div_le_iff₀ (by linarith)]
  linarith only [hs]
private theorem geom (δ:ℚ) (hr:0≤δ) (n:ℕ) :
    (1+δ)^n≤1 + (n:ℚ)*δ*(1+δ)^n:=by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm:(1+δ)^n≤(1+δ)^(n+1) :=
      pow_le_pow_right₀ (by linarith) (Nat.le_succ n)
    calc
      (1+δ)^(n+1)=(1+δ)^n + (1+δ)^n*δ:=by rw [pow_succ,mul_add,mul_one]
      _≤1 + (n:ℚ)*δ*(1+δ)^n + (1+δ)^n*δ:=add_le_add_left ih _
      _=1 + ((n+1:ℕ):ℚ)*δ*(1+δ)^n:=by push_cast; ring
      _≤_:=add_le_add_right (mul_le_mul_of_nonneg_left hm (by positivity)) _
private theorem geom_step (z:ℚ) (h:z≤1 + (125/4096)*z):z≤4096/3971:=by
  linarith only [h]
private theorem horizon_aux (δ:ℚ) (hr:0≤δ) (m k:ℕ)
    (he:(m:ℚ) * δ=125/4096) (hk:8193 * (4096/3971:ℚ)^k < 2^59)
    (i:ℕ) (hi:i≤m*k):8193 * (1+δ)^i < 2^59:=by
  have chunk:(1+δ)^m≤4096/3971:=by
    have h:=geom δ hr m
    rw [he] at h
    exact geom_step _ h
  have h:(1+δ)^i≤(4096/3971:ℚ)^k:=by
    calc
      _≤(1+δ)^(m*k):=pow_le_pow_right₀ (by linarith) hi
      _=((1+δ)^m)^k:=pow_mul _ _ _
      _≤_:=pow_le_pow_left₀ (by positivity) chunk _
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h (by norm_num)) hk
theorem horizon_bound (i:ℕ) (hi:i≤logCap) :
    8193 * (1+rho)^i < 2^59:=by
  have hh:logCap=2^111 * 512:=by decide +kernel
  rw [hh] at hi
  exact horizon_aux rho (by decide +kernel) (2^111) 512
    (by decide +kernel) (by decide +kernel) i hi
noncomputable section
theorem sum_roles (roles:List Role) :
    (roles.map (fun r => nn (charge r))).sum ≤
      (roles.length:ℝ≥0) * (2047 / (2048 * 2^128)):=by
  induction roles with
  | nil => simp
  | cons r rs ih =>
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
               List.map_cons,List.sum_cons]
    rw [add_comm]
    exact add_le_add ih (role_bound_nn r)
def overhead (T:ℕ):ℝ≥0 :=
  (44 + 96 * 2^26) / 2^185 + 3 / 2^160 + (T:ℝ≥0) * (1 / 2^192 + 1 / 2^153)
theorem contract_budget (T:ℕ) (hT:1≤T) :
    (T:ℝ≥0) * (2047 / (2048 * 2^128)) + overhead T < (T:ℝ≥0) * errorCap:=by
  have ht:(1:ℝ)≤T:=by exact_mod_cast hT
  unfold overhead errorCap
  rw [← NNReal.coe_lt_coe]
  push_cast
  norm_num
  linarith only [ht]
theorem aggregate (T:ℕ) (hT:1≤T) (failure:ℝ≥0)
    (h:failure≤(T:ℝ≥0) * (2047 / (2048 * 2^128)) + overhead T) :
    failure≤(T:ℝ≥0) * errorCap :=
  h.trans (contract_budget T hT).le
theorem fresh_bound (t:Ticket) {prob:ℝ≥0} {seen:ℕ}
    (hp:prob≤nn (raw t)) (hs:seen≤logCap) :
    (cutoff t:ℝ≥0) / 2^64 * prob + (seen:ℝ≥0) / 2^256 ≤
      1856 / (2048 * 2^128):=by
  refine le_trans ?_ (nonce_bound t)
  exact add_le_add (mul_le_mul_of_nonneg_left hp zero_le)
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hs) zero_le)
theorem history_budget (T:ℕ) (hT:1≤T) (roles:List Role)
    (h:roles.length≤T) :
    (roles.map (fun r => nn (charge r))).sum + overhead T < (T:ℝ≥0) * errorCap:=by
  refine lt_of_le_of_lt (add_le_add_left ?_ _) (contract_budget T hT)
  exact (sum_roles roles).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) zero_le)
end
end Lvm6.ProjectedLedger
