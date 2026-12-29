import QuadEntropyDirected
section SourceQuadEntropyShort
namespace Quad.Tasks.Inner.Exposure.Entropy
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 2200000
def SmallBound (L:Line) (k:Nat) (defect:Nat→Nat)
    (prior:Nat→Nat→Nat→Prop) :=
  ∀ J e,L.m*L.D≤L.U+J→J≤L.cap (L.m+1)→e≤J →
  ∀ R ℓ,ℓ≤R→L.s+ℓ≤k→(∀ u < ℓ,defect (L.s+u)+R≤L.D-e) →
    L.bound J e≤J.choose ℓ * (2^64)^(k-L.s-ℓ) / R.choose ℓ ∧
    ∀ m U,prior (L.s+ℓ) m U→J-ℓ+U < (m+1)*(L.D-e-ℓ) →
      L.bound J e≤J.choose ℓ*m/R.choose ℓ
end
end Quad.Tasks.Inner.Exposure.Entropy
end SourceQuadEntropyShort
section SourceQuadEntropyLogs
namespace Quad.Tasks.Inner.Exposure.Entropy
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 2200000
structure Logs where
  Q:Nat
  lo:Nat→Nat
  hi:Nat→Nat
  pos:0 < Q
  lower : ∀ x,0 < x→2^(lo x)≤x^Q
  upper : ∀ x,x^Q≤2^(hi x)
namespace Logs
def bup (g:Logs) (n j:Nat) :=
  if j=0∨j=n then 0 else n*g.hi n-j*g.lo j-(n-j)*g.lo (n-j)
def bdown (g:Logs) (n j:Nat) :=
  if j=0∨j=n then 0 else n*g.lo n-j*g.hi j-(n-j)*g.hi (n-j)
end Logs
end
end Quad.Tasks.Inner.Exposure.Entropy
end SourceQuadEntropyLogs
section SourceQuadTerminalSecant
namespace Quad.Tasks.Inner.Exposure.Terminal
open Entropy PairReplay
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
theorem secant (a d r:Nat) (ha:0 < a) :
    a^r * (a+d+r)^d≤(a+d)^(d+r):=by
  let b:=a+d+r
  let f:=fun i => a^(d+r) * b^i
  let g:=fun i => (a+i)^(d+r) * a^i
  have hgeom (v i:Nat):(v^(i+1))^2=v^i * v^(i+2):=by
    rw [← pow_mul,← pow_add]
    congr 1
    lia
  have hh:f d≤g d:=by
    refine interpolate (x:=0) (y:=d+r) (Nat.zero_le d) (Nat.le_add_right d r)
      ?_ ?_ ?_ ?_ ?_
    · intro i
      simp only [f,pow_two]
      exact le_of_eq (by ring)
    · intro i
      simp only [g,mul_pow,hgeom]
      rw [mul_mul_mul_comm,← mul_pow,pow_right_comm]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by nlinarith) _)
    · intro i
      dsimp [g]
      positivity
    · simp [f,g]
    · simp [f,g,b,add_assoc,mul_comm]
  dsimp [f,g,b] at hh
  rw [pow_add a,mul_assoc,mul_comm (a^d)] at hh
  exact Nat.le_of_mul_le_mul_right hh (pow_pos ha d)
variable {Q x a d r A B:Nat}
theorem lower_secant (ha:0 < a) (hr:r≤d) (hd:0 < d)
    (hA:2^A≤a^Q) (hB:2^B≤(a+d)^Q) :
    2^((A*(d-r)+B*r)/d)≤(a+r)^Q:=by
  have hh:=secant a r (d-r) ha
  rw [add_assoc,Nat.add_sub_of_le hr] at hh
  apply (Nat.pow_le_pow_iff_left hd.ne').mp
  rw [← pow_mul]
  refine (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _)).trans ?_
  rw [pow_add,pow_mul,pow_mul 2 B]
  refine (Nat.mul_le_mul (Nat.pow_le_pow_left hA _) (Nat.pow_le_pow_left hB _)).trans ?_
  rw [pow_right_comm a,pow_right_comm (a+d),← mul_pow,pow_right_comm (a+r)]
  exact Nat.pow_le_pow_left hh Q
theorem upper_secant (ha:0 < a) (hd:0 < d)
    (hA:2^A≤a^Q) (hB:(a+d)^Q≤2^B) :
    (a+d+r)^Q≤2^((B*(d+r)-A*r)/d+1):=by
  have hh:=Nat.pow_le_pow_left (secant a d r ha) Q
  rw [mul_pow,pow_right_comm a,pow_right_comm (a+d+r),pow_right_comm (a+d)] at hh
  apply (Nat.pow_le_pow_iff_left hd.ne').mp
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (2^A)^r by positivity)
  refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hA r)).trans (hh.trans ?_)
  refine (Nat.pow_le_pow_left hB (d+r)).trans ?_
  rw [← pow_mul,← pow_mul,← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have:=Nat.lt_mul_div_succ (B*(d+r)-A*r) hd
  rw [mul_comm d] at this
  lia
def scale (x:Nat):=(x / 16384).log2
theorem index_bounds (hx:32768≤x) :
    16384≤x / 2^scale x∧x / 2^scale x < 32768:=by
  have hp:=Nat.pow_pos (n:=scale x) (by decide:0 < 2)
  constructor
  · have hd:x/16384≠0:=by lia
    rw [Nat.le_div_iff_mul_le hp,mul_comm]
    exact (Nat.le_div_iff_mul_le (by decide)).mp (Nat.log2_self_le hd)
  rw [Nat.div_lt_iff_lt_mul hp]
  have hh:x/16384 < 2^(scale x+1):=Nat.lt_log2_self
  rw [pow_succ,Nat.div_lt_iff_lt_mul (by decide)] at hh
  exact hh.trans_eq (by ring)
end Quad.Tasks.Inner.Exposure.Terminal
end SourceQuadTerminalSecant
section SourceQuadTerminalPage
namespace Quad.Tasks.Inner.Exposure.Terminal
open Entropy PairReplay
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def word:Nat:=2^64
def loDigit (x:Nat):=x % 2^32
def hiDigit (x:Nat):=x / 2^32 % 2^32
def valid (i x:Nat):Nat→Bool
  | 0 => true
  | r+1 => testLow (max 1 i) (Nat.mod x 4294967296) &&
      testHigh (Nat.mul i 1099511627776)
        (Nat.add (Nat.mod (Nat.shiftRight x 32) 4294967296) 10737418240) &&
      valid (Nat.add i 1) (Nat.shiftRight x 64) r
private theorem valid_step (i x r:Nat) : valid i x (r+1)=true ↔
    (low (max 1 i) (loDigit x) 4=true ∧ high (i*2^40) (hiDigit x+40*D) 4=true) ∧
      valid (i+1) (x/word) r=true:=by
  rw [valid,Bool.and_eq_true,Bool.and_eq_true,testLow_eq,testHigh_eq]
  simp only [shiftRight_div]
  rfl
theorem valid_spec {i x r:Nat} (h:valid i x r=true) (j:Nat) (hj:j < r) :
    (0 < i+j→2^loDigit (x / word^j)≤(i+j)^D) ∧
    (i+j)^D≤2^hiDigit (x / word^j):=by
  induction j generalizing i x r with
  | zero =>
    cases r with
    | zero => lia
    | succ r =>
      rw [valid_step] at h
      simp only [pow_zero,Nat.div_one,Nat.add_zero]
      refine ⟨?_,upper h.1.2⟩
      intro hi
      have hlo:=h.1.1
      rw [max_eq_right hi] at hlo
      exact low_bound hlo
  | succ j ih =>
    cases r with
    | zero => lia
    | succ r =>
      rw [valid_step] at h
      have hh:=ih h.2 (by lia)
      rw [Nat.div_div_eq_div_mul,← pow_succ',show i+1+j=i+(j+1) by lia] at hh
      exact hh
structure Tile where
  start:Nat
  data:Nat
  checked:valid start data 1025=true
def consecutive (f:Nat→Tile):Nat→Bool
  | 0 => true
  | j+1 => Nat.beq (f j).start (1024*j) && consecutive f j
theorem consecutive_spec {f:Nat→Tile} {n i:Nat}
    (hf:consecutive f n=true) (hi:i < n):(f i).start=1024*i:=by
  induction n with
  | zero => lia
  | succ n ih =>
    rw [consecutive,Bool.and_eq_true] at hf
    by_cases h:i=n
    · subst i
      exact Nat.eq_of_beq_eq_true hf.1
    exact ih hf.2 (by lia)
structure Strip where
  tiles:Nat→Tile
  checked:consecutive tiles 32=true
-- In the interval certificates many expressions have the same small value.
-- Case analysis exposes the numeral before the lookup, so equal indices can
-- share the selected tile data or the scale during kernel reduction.
def withIndex {α : Type} (i : Nat) (f : Nat → α) : α :=
  Nat.casesOn (Nat.add i 1) (f 0) f

theorem withIndex_eq {α : Type} (i : Nat) (f : Nat → α) : withIndex i f = f i := by
  rfl

def Strip.read (g:Strip) (x:Nat) :=
  let page:=withIndex (Nat.div x 1024) fun j => (g.tiles j).data
  Nat.shiftRight page (Nat.mul (Nat.mod x 1024) 64)
def firstLo (w:Nat):=Nat.mod w 4294967296
def firstHi (w:Nat):=Nat.mod (Nat.shiftRight w 32) 4294967296
def secondLo (w:Nat):=firstLo (Nat.shiftRight w 64)
def secondHi (w:Nat):=firstHi (Nat.shiftRight w 64)
variable (g:Strip) {x:Nat}
theorem Strip.read_spec (hx:x < 32768) :
    (0 < x→2^firstLo (g.read x)≤x^D)∧x^D≤2^firstHi (g.read x) ∧
    2^secondLo (g.read x)≤(x+1)^D∧(x+1)^D≤2^secondHi (g.read x):=by
  let t:=g.tiles (x/1024)
  have h:t.start + x%1024=x:=by
    change (g.tiles _).start + _=_
    rw [consecutive_spec g.checked (by lia),Nat.div_add_mod]
  have h0:=valid_spec t.checked (x%1024) (by lia)
  have h1:=valid_spec t.checked (x%1024+1) (by lia)
  rw [h] at h0
  rw [← Nat.add_assoc,h,pow_succ,← Nat.div_div_eq_div_mul] at h1
  have hr:g.read x=t.data / word^(x%1024):=by
    change t.data >>> (x%1024*64)=_
    rw [Nat.shiftRight_eq_div_pow,Nat.mul_comm,pow_mul]
    rfl
  rw [hr]
  have hh (w:Nat):firstHi w=hiDigit w:=by
    change (w >>> 32)%2^32=_
    rw [Nat.shiftRight_eq_div_pow]
    rfl
  have hh' (w:Nat):Nat.shiftRight w 64=w / word :=
    Nat.shiftRight_eq_div_pow w 64
  rw [secondLo,secondHi,hh',hh,hh]
  exact ⟨h0.1,h0.2,h1.1 (by lia),h1.2⟩
def Strip.lowAt (x:Nat) : Nat :=
  cond (Nat.ble x 32767) (firstLo (g.read x)) <|
    let z:=withIndex (Nat.div x 16384) Nat.log2
    let b:=Nat.pow 2 z
    let w:=g.read (Nat.div x b)
    let r:=Nat.mod x b
    let u:=Nat.mul z D
    Nat.div (Nat.add (Nat.mul (Nat.add (firstLo w) u) (Nat.sub b r))
      (Nat.mul (Nat.add (secondLo w) u) r)) b
def Strip.highAt (x:Nat) : Nat :=
  cond (Nat.ble x 32767) (firstHi (g.read x)) <|
    let z:=withIndex (Nat.div x 16384) Nat.log2
    let b:=Nat.pow 2 z
    let w:=g.read (Nat.sub (Nat.div x b) 1)
    let r:=Nat.mod x b
    let u:=Nat.mul z D
    Nat.add (Nat.div (Nat.sub (Nat.mul (Nat.add (secondHi w) u) (Nat.add b r))
      (Nat.mul (Nat.add (firstLo w) u) r)) b) 1

theorem shifted_low {i l:Nat} (h:2^l≤ i^D) (z:Nat) :
    2^(l+z*D)≤(i*2^z)^D:=by
  rw [pow_add,pow_mul 2 z,mul_pow]
  exact Nat.mul_le_mul_right _ h
theorem shifted_high {i l:Nat} (h:i^D≤2^l) (z:Nat) :
    (i*2^z)^D≤2^(l+z*D):=by
  rw [pow_add,pow_mul 2 z,mul_pow]
  exact Nat.mul_le_mul_right _ h
theorem Strip.lowAt_sound (hx:0 < x):2^(g.lowAt x)≤x^D:=by
  unfold lowAt
  cases hc:Nat.ble x 32767 with
  | true => exact (g.read_spec ((Nat.ble_eq.mp hc).trans_lt (by decide))).1 hx
  | false =>
    have hx':32768≤x:=by
      by_contra hn
      rw [Nat.ble_eq.mpr (by lia)] at hc
      contradiction
    let z:=scale x
    let b:=2^z
    let i:=x/b
    let r:=x%b
    have ⟨hi,hu⟩:16384≤ i∧i < 32768:=index_bounds hx'
    change 16384≤ i at hi
    change i < 32768 at hu
    have hb:0 < b:=by unfold b; positivity
    have hA:=shifted_low ((g.read_spec hu).1 (by lia)) z
    have hB:=shifted_low (g.read_spec hu).2.2.1 z
    rw [Nat.succ_mul] at hB
    have hh:=lower_secant (d:=b) (r:=r) (Nat.mul_pos (by lia) hb)
      (Nat.mod_lt _ hb).le hb hA hB
    rw [show i*b+r=x by exact Nat.div_add_mod' x b] at hh
    exact hh
theorem Strip.highAt_sound (x:Nat):x^D≤2^(g.highAt x):=by
  unfold highAt
  cases hc:Nat.ble x 32767 with
  | true => exact (g.read_spec ((Nat.ble_eq.mp hc).trans_lt (by decide))).2.1
  | false =>
    have hx':32768≤x:=by
      by_contra hn
      rw [Nat.ble_eq.mpr (by lia)] at hc
      contradiction
    let z:=scale x
    let b:=2^z
    let i:=x/b
    let r:=x%b
    have ⟨hi,hu⟩:16384≤ i∧i < 32768:=index_bounds hx'
    change 16384≤ i at hi
    change i < 32768 at hu
    have hb:0 < b:=by unfold b; positivity
    have he:(i-1)*b+b=i*b:=by rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (by lia)]
    have hw:=g.read_spec (x:=i-1) (by lia)
    have hA:=shifted_low (hw.1 (by lia)) z
    have hB:=shifted_high hw.2.2.2 z
    rw [Nat.sub_add_cancel (by lia)] at hB
    have hh:=upper_secant (a:=(i-1)*b) (d:=b) (r:=r) (Nat.mul_pos (by lia) hb)
      hb hA (by rw [he]; exact hB:((i-1)*b+b)^D≤2^(secondHi (g.read (i-1))+z*D))
    rw [he,show i*b+r=x by exact Nat.div_add_mod' x b] at hh
    exact hh
def Strip.logs:Logs :=
  ⟨D,g.lowAt,g.highAt,by decide,
    fun _ hx => g.lowAt_sound hx,g.highAt_sound⟩
end Quad.Tasks.Inner.Exposure.Terminal
end SourceQuadTerminalPage
