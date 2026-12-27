import SparsePack016
import Lvm6VM2K

section ScopeUnifiedPlaneOpt
namespace Packed674.Unified.Terminal.Placement
open Lvm Lvm6 Lvm6.V Lvm.E2V Lvm6.Tower32 Finset
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000

/-- Pair the common low digits of two equality tables. Empty lists supply
    unit weights also when the argument lengths are not those of the prover. -/
def lowPair (f : FE2 → FE2) : Nat → List FE2 → List FE2 → FE2
  | 0, _, _ => 1
  | n+1, r, p =>
    (f (eqAtF (r.take 1) 0) * eqAtF (p.take 1) 0 +
      f (eqAtF (r.take 1) 1) * eqAtF (p.take 1) 1) *
      lowPair f n (r.drop 1) (p.drop 1)

theorem eqEven (r : List FE2) (i : Nat) :
    eqAtF r (2*i) = eqAtF (r.take 1) 0 * eqAtF (r.drop 1) i := by
  cases r with
  | nil => simp
  | cons a r => simp [eqAtF_succ]

theorem eqOdd (r : List FE2) (i : Nat) :
    eqAtF r (2*i+1) = eqAtF (r.take 1) 1 * eqAtF (r.drop 1) i := by
  cases r with
  | nil => simp
  | cons a r => simp [eqAtF_odd,eqAtF_succ]

theorem lowPair_eq (f : FE2 → FE2) (hf : ∀ a b, f (a*b) = f a * f b)
    (n a b : Nat) (r p : List FE2) :
    ∑ i ∈ range (2^n), f (eqAtF r (i+2^n*a)) * eqAtF p (i+2^n*b) =
      lowPair f n r p * (f (eqAtF (r.drop n) a) * eqAtF (p.drop n) b) := by
  induction n generalizing r p with
  | zero => simp [lowPair]
  | succ n ih =>
    rw [sum_cube_succW, lowPair, mul_assoc]
    rw [show n+1 = 1+n by omega, ← List.drop_drop, ← List.drop_drop]
    rw [← ih, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have e (x : Nat) : 2*i+2^(1+n)*x = 2*(i+2^n*x) := by rw [pow_add]; ring
    have o (x : Nat) : 2*i+1+2^(1+n)*x = 2*(i+2^n*x)+1 := by rw [pow_add]; ring
    rw [e,e,o,o,eqEven,eqEven,eqOdd,eqOdd,hf,hf]
    ring

private theorem inv_mul (k : Nat) (a b : FE2) :
    invFrobFE2 k (a*b) = invFrobFE2 k a * invFrobFE2 k b := by
  apply FE2.toE2_injective
  simp only [toE2_invFrobFE2, toE2_mul', invFrobE2_mul]

def planePage (k : Fin 32) (r : List FE2) (d : Nat) : FE2 :=
  if h : 32 ≤ d ∧ d < 45 then
    invFrobFE2 k.val (eqAtFB r d) * tau32FE2 ⟨d-32, by omega⟩
  else 0

def planeOpt (r : List FE2) (k : Fin 32) (p : List FE2) : FE2 :=
  lowPair (invFrobFE2 k.val) 14 r p * eqAtFB (p.drop 14) 127 *
    sumRangeFE2 128 (planePage k (r.drop 14))

theorem planeOpt_eq (r : List FE2) (k : Fin 32) (p : List FE2) :
    planeOpt r k p = planeF r k p := by
  rw [planeOpt, planeF, show 2^21 = 2^14 * 128 by decide, sum_range_mulW,
    sumRangeFE2_eq, mul_sum, eqAtFB_eq]
  refine sum_congr rfl fun d _ => ?_
  by_cases hd : 32 ≤ d ∧ d < 45
  · let t : Fin 32 := ⟨d-32, by omega⟩
    have hh := lowPair_eq (invFrobFE2 k.val) (inv_mul _) 14 d 127 r p
    have h : ∀ i ∈ range (2^14), planeTermF (i+2^14*d) r k p =
        invFrobFE2 k.val (eqAtF r (i+2^14*d)) * eqAtF p (i+2^14*127) * tau32FE2 t := by
      intro i hi
      have hi' := mem_range.mp hi
      have hb : isBit (i+2^14*d) := by unfold isBit page; omega
      have hq : (i+2^14*d)/page = d := by unfold page; omega
      have hr : 2*bitBase+(i+2^14*d)%page = i+2^14*127 := by unfold bitBase page; omega
      rw [planeTermF, dite_eq_left hb]
      dsimp only
      rw [hr, mul_right_comm]
      refine congrArg (_ * ·) (congrArg tau32FE2 ?_)
      exact Fin.ext (congrArg (· - 32) hq)
    rw [sum_congr rfl h, ← sum_mul, hh, planePage, dite_eq_left hd, eqAtFB_eq]
    dsimp only [t]
    ring
  · rw [planePage, dite_eq_right hd, mul_zero]
    symm
    refine sum_eq_zero fun i hi => ?_
    have := mem_range.mp hi
    have hb : ¬ isBit (i+2^14*d) := by unfold isBit page; omega
    rw [planeTermF, dite_eq_right hb]

end Packed674.Unified.Terminal.Placement
end ScopeUnifiedPlaneOpt

section ScopeUnifiedScalarOpt
namespace Packed674.Unified.Terminal.Grid
open Lvm Lvm6 Lvm6.V Lvm.E2V Lvm6.Tower32 Placement LeanVM.Parameters Finset
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8000

private def runAt (y : Nat → FE2) (a b : Nat) :=
  ∑ i ∈ range (b-a), y (a+i)

private theorem run_split (y : Nat → FE2) (a b c : Nat) (h : a ≤ b) (g : b ≤ c) :
    runAt y a c = runAt y a b + runAt y b c := by
  unfold runAt
  rw [show c-a = b-a+(c-b) by omega,sum_range_add]
  exact congrArg (_ + ·) (sum_congr rfl fun i _ => congrArg y (by omega))

private theorem run_zero (y : Nat → FE2) (a b : Nat) (h : ∀ i, a ≤ i → i < b → y i = 0) :
    runAt y a b = 0 := by
  refine sum_eq_zero fun i hi => h _ (by omega) ?_
  have := mem_range.mp hi
  omega

private def product (r p : List FE2) (a b : Nat) := eqAtFB r a * eqAtFB p b

private def linearRun (r p : List FE2) (a b n : Nat) :=
  sumRangeFE2 n fun i => product r p (a+i) (b+i)

/-- Remove odd endpoints, then pair adjacent aligned cells. A displacement
    with opposite parity uses the remaining short run directly. -/
def pairedRun : Nat → List FE2 → List FE2 → Nat → Nat → Nat → FE2
  | 0, r,p,a,b,n => linearRun r p a b n
  | fuel+1,r,p,a,b,n =>
    if n = 0 then 0
    else if a%2 = 1 ∧ b%2 = 1 then
      product r p a b + pairedRun fuel r p (a+1) (b+1) (n-1)
    else if a%2 = 0 ∧ b%2 = 0 then
      (eqAtFB (r.take 1) 0 * eqAtFB (p.take 1) 0 +
       eqAtFB (r.take 1) 1 * eqAtFB (p.take 1) 1) *
        pairedRun fuel (r.drop 1) (p.drop 1) (a/2) (b/2) (n/2) +
      (if n%2 = 1 then product r p (a+(n-1)) (b+(n-1)) else 0)
    else linearRun r p a b n

private theorem linear_even (r p : List FE2) (a b n : Nat) :
    linearRun r p (2*a) (2*b) (2*n) =
      (eqAtFB (r.take 1) 0 * eqAtFB (p.take 1) 0 +
       eqAtFB (r.take 1) 1 * eqAtFB (p.take 1) 1) *
        linearRun (r.drop 1) (p.drop 1) a b n := by
  simp only [linearRun, product, sumRangeFE2_eq,eqAtFB_eq]
  rw [sum_range_two_mulW, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.add_assoc (2*a), ← Nat.add_assoc (2*b),
      ← Nat.mul_add, ← Nat.mul_add, eqEven,eqEven,eqOdd,eqOdd]
  ring

theorem pairedRun_eq (fuel : Nat) (r p : List FE2) (a b n : Nat) :
    pairedRun fuel r p a b n = linearRun r p a b n := by
  induction fuel generalizing r p a b n with
  | zero => rfl
  | succ fuel ih =>
    rw [pairedRun]
    split
    · subst n; simp [linearRun, sumRangeFE2_eq]
    split
    · rw [ih]
      unfold linearRun
      rw [sumRangeFE2_eq,sumRangeFE2_eq]
      conv_rhs => rw [show n = n-1+1 by omega, sum_range_succ']
      rw [add_comm]
      simp only [Nat.add_zero]
      exact congrArg (· + _) (sum_congr rfl fun i _ => by
        rw [show a+1+i = a+(i+1) by omega, show b+1+i = b+(i+1) by omega])
    split
    next h =>
      rw [ih, ← linear_even, show 2*(a/2) = a by omega, show 2*(b/2) = b by omega]
      split
      · rw [show 2*(n/2) = n-1 by omega]
        unfold linearRun
        rw [sumRangeFE2_eq,sumRangeFE2_eq]
        conv_rhs => rw [show n = n-1+1 by omega, sum_range_succ]
      · rw [show 2*(n/2) = n by omega, add_zero]
    · rfl

private def knownEntry (x : Hdr) (r : List FE2) (y : Nat) :=
  eqAtFB r y * algebraMap K FE2 (known (publicWords x) y)

def knownOpt (x : Hdr) (r : List FE2) :=
  let f := knownEntry x r
  sumRangeFE2 9 (fun i => f (trY+34875+i)) +
  (sumRangeFE2 105 (fun i => f (pubY+i)) + f oneY)

private theorem public_end (x : Hdr) (i : Nat) (hi : 105 ≤ i) : publicWords x i = 0 := by
  have hn : (PhB.accWordsOf44 x.accIn).length = 90 := by rfl
  unfold publicWords
  split_ifs <;> try omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
  rfl

theorem knownOpt_eq (x : Hdr) (r : List FE2) : knownOpt x r = knownF x r := by
  let f := knownEntry x r
  have z (a b : Nat) (h : ∀ i, a ≤ i → i < b → known (publicWords x) i = 0) :
      runAt f a b = 0 := by
    refine run_zero f a b fun i ha hb => ?_
    simp only [f,knownEntry,h i ha hb,map_zero,mul_zero]
  have base : knownF x r = runAt f 0 (2^21) := by
    simp only [runAt,knownF,f,knownEntry,Nat.sub_zero,Nat.zero_add,eqAtFB_eq]
  rw [base,run_split f 0 (trY+34875) _ (by decide) (by decide),
      run_split f (trY+34875) (trY+34884) _ (by decide) (by decide),
      run_split f (trY+34884) pubY _ (by decide) (by decide),
      run_split f pubY (pubY+105) _ (by decide) (by decide),
      run_split f (pubY+105) oneY _ (by decide) (by decide),
      run_split f oneY (oneY+1) _ (by decide) (by decide)]
  have he (i : Nat) (ha : pubY+105 ≤ i) (hb : i < oneY) : known (publicWords x) i = 0 := by
    have h₁ : trY ≤ sigY := by decide
    have h₂ : sigY ≤ pubY := by decide
    rw [known, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    by_cases h : i < xsY
    · rw [ite_eq_left h]; exact public_end _ _ (by omega)
    rw [ite_eq_right h, ite_eq_right (by omega)]
  have hs : trY+34884 ≤ sigY ∧ sigY ≤ pubY ∧ pubY ≤ xsY ∧ xsY ≤ oneY := by decide
  rw [z 0 (trY+34875) (by
        intro i ha hb
        rw [known]
        by_cases h : i < trY
        · rw [ite_eq_left h]
        have h1 : i < sigY := lt_of_lt_of_le hb (by decide)
        have h2 : i-trY < 34875 := by omega
        rw [ite_eq_right h, ite_eq_left h1, ite_eq_left h2]),
      z (trY+34884) pubY (by
        intro i ha hb
        rw [known, ite_eq_right (by omega)]
        by_cases h : i < sigY
        · rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_right (by omega)]
        rw [ite_eq_right h, ite_eq_left hb]),
      z (pubY+105) oneY he,
      z (oneY+1) _ (by
        intro i ha hb
        rw [known, ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)])]
  simp only [knownOpt,sumRangeFE2_eq,runAt,zero_add,add_zero, Nat.add_sub_cancel_left,
    sum_range_one,f]
  rfl


private def tap (r p : List FE2) (i : Nat) :=
  eqAtFB r i * (address i).elim 0 (fun j => eqAtFB p j)

private theorem run_none (r p : List FE2) (a b : Nat)
    (h : ∀ i, a ≤ i → i < b → address i = none) : runAt (tap r p) a b = 0 := by
  refine run_zero _ a b fun i ha hb => ?_
  simp only [tap,h i ha hb,Option.elim,mul_zero]

private theorem run_tap (r p : List FE2) (a b c : Nat)
    (h : ∀ i, a ≤ i → i < b → address i = some (c+(i-a))) :
    runAt (tap r p) a b = pairedRun 32 r p a c (b-a) := by
  rw [pairedRun_eq,linearRun,sumRangeFE2_eq]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  rw [tap,h _ (by omega) (by omega),Nat.add_sub_cancel_left]
  rfl

private def windows (r p : List FE2) (a n : Nat) (dest : Nat → Nat) :=
  sumRangeFE2 n fun l => pairedRun 32 r p (a+512*l+60) (dest l) 449

private theorem run_windows (r p : List FE2) (a b n : Nat) (dest : Nat → Nat)
    (size : b-a = 512*n)
    (h : ∀ l < n, ∀ i, a+512*l ≤ i → i < a+512*l+512 →
      address i = if a+512*l+60 ≤ i ∧ i < a+512*l+509 then
        some (dest l + (i-(a+512*l+60))) else none) :
    runAt (tap r p) a b = windows r p a n dest := by
  rw [runAt,size,sum_range_mulW,windows,sumRangeFE2_eq]
  refine sum_congr rfl fun l hl => ?_
  let x := a+512*l
  have hh := h l (mem_range.mp hl)
  have cut : ∑ i ∈ range 512, tap r p (a+(i+512*l)) = runAt (tap r p) x (x+512) := by
    rw [runAt,Nat.add_sub_cancel_left]
    exact sum_congr rfl fun i _ => congrArg (tap r p) (by unfold x; omega)
  rw [cut,run_split _ x (x+60) _ (by omega) (by omega),
    run_split _ (x+60) (x+509) _ (by omega) (by omega)]
  have hx : x = a+512*l := rfl
  rw [run_none _ _ x (x+60) (by
        intro i ha hb; rw [hh i (by omega) (by omega),ite_eq_right (by omega)]),
      run_none _ _ (x+509) (x+512) (by
        intro i ha hb; rw [hh i (by omega) (by omega),ite_eq_right (by omega)]),
      run_tap _ _ (x+60) (x+509) (dest l) (by
        intro i ha hb; rw [hh i (by omega) (by omega),ite_eq_left (by omega)]),
      zero_add,add_zero,show x+509-(x+60) = 449 by omega]

private theorem xWindows (r p : List FE2) :
    runAt (tap r p) xsY ysY = windows r p xsY 17 (fun l => xAddr 0 l) := by
  apply run_windows _ _ _ _ _ _ (by decide)
  intro l hl i ha hb
  have lu : i < ysY := by unfold ysY; omega
  have ll : xsY ≤ i := by omega
  have hm : (i-xsY)%512 = i-(xsY+512*l) := by omega
  have hd : (i-xsY)/512 = l := by omega
  have h : trY ≤ sigY ∧ sigY ≤ pubY ∧ pubY ≤ xsY := by decide
  rw [address,ite_eq_right (by omega),ite_eq_right (by omega),
    ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left lu]
  dsimp only [xAddr]
  rw [hm,hd]
  split_ifs <;> first | rfl | exfalso; omega

private theorem yWindows (r p : List FE2) :
    runAt (tap r p) ysY mdY = windows r p ysY 4 (fun l => yAddr 2052 l) := by
  apply run_windows _ _ _ _ _ _ (by decide)
  intro l hl i ha hb
  have lu : i < mdY := by unfold mdY; omega
  have ll : ysY ≤ i := by omega
  have hm : (i-ysY)%512 = i-(ysY+512*l) := by omega
  have hd : (i-ysY)/512 = l := by omega
  have h : trY ≤ sigY ∧ sigY ≤ pubY ∧ pubY ≤ xsY ∧ xsY ≤ ysY := by decide
  rw [address,ite_eq_right (by omega),ite_eq_right (by omega),
    ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left lu]
  dsimp only [yAddr]
  rw [hm,hd]
  split_ifs <;> first | rfl | exact congrArg some (by omega) | exfalso; omega

def typedOpt (r p : List FE2) :=
  pairedRun 32 r p 0 (24*page) (17*page) +
  (pairedRun 32 r p (48*page) (41*page) (5*page) +
  (pairedRun 32 r p trY streamBase 34875 +
  (pairedRun 32 r p sigY sigBase 597 +
  (windows r p xsY 17 (fun l => xAddr 0 l) +
  (windows r p ysY 4 (fun l => yAddr 2052 l) +
    sumRangeFE2 4 (fun i => tap r p (mdY+i)))))))

theorem typedOpt_eq (r p : List FE2) : typedOpt r p = typedF r p := by
  let f := tap r p
  have base : typedF r p = runAt f 0 (2^21) := by
    simp only [runAt,typedF,f,tap,Nat.sub_zero,Nat.zero_add,eqAtFB_eq]
  rw [base,run_split f 0 (17*page) _ (by decide) (by decide),
      run_split f (17*page) (48*page) _ (by decide) (by decide),
      run_split f (48*page) (53*page) _ (by decide) (by decide),
      run_split f (53*page) trY _ (by decide) (by decide),
      run_split f trY (trY+34875) _ (by decide) (by decide),
      run_split f (trY+34875) sigY _ (by decide) (by decide),
      run_split f sigY (sigY+597) _ (by decide) (by decide),
      run_split f (sigY+597) xsY _ (by decide) (by decide),
      run_split f xsY ysY _ (by decide) (by decide),
      run_split f ysY mdY _ (by decide) (by decide),
      run_split f mdY oneY _ (by decide) (by decide)]
  have hs : 17*page ≤ 48*page ∧ 48*page ≤ 53*page ∧ 53*page ≤ trY ∧
      trY+34875 ≤ sigY ∧ sigY+597 ≤ pubY ∧ pubY ≤ xsY ∧ xsY ≤ ysY ∧
      ysY ≤ mdY ∧ mdY ≤ oneY := by decide
  have l0 : ∀ i, 0 ≤ i → i < 17*page → address i = some (24*page+(i-0)) := by
    intro i _ hi
    rw [address,ite_eq_left (show i < trY by omega),moved,ite_eq_left hi,Nat.sub_zero]
  have l1 : ∀ i, 48*page ≤ i → i < 53*page → address i = some (41*page+(i-48*page)) := by
    intro i lo hi
    rw [address,ite_eq_left (show i < trY by omega),moved,ite_eq_right (by omega),ite_eq_left ⟨lo,hi⟩]
  have l2 : ∀ i, trY ≤ i → i < trY+34875 → address i = some (streamBase+(i-trY)) := by
    intro i lo hi
    rw [address,ite_eq_right (not_lt.mpr lo),ite_eq_left (lt_of_lt_of_le hi hs.2.2.2.1),
      ite_eq_left (by omega)]
  have l3 : ∀ i, sigY ≤ i → i < sigY+597 → address i = some (sigBase+(i-sigY)) := by
    intro i lo hi
    rw [address,ite_eq_right (by omega),ite_eq_right (not_lt.mpr lo),
      ite_eq_left (lt_of_lt_of_le hi hs.2.2.2.2.1), ite_eq_left (by omega)]
  unfold f
  rw [run_tap _ _ _ _ _ l0, run_tap _ _ _ _ _ l1, run_tap _ _ _ _ _ l2, run_tap _ _ _ _ _ l3,
      xWindows,yWindows]
  rw [run_none _ _ (17*page) (48*page) (by
        intro i lo hi
        rw [address,ite_eq_left (by omega),moved,ite_eq_right (not_lt.mpr lo),ite_eq_right (by omega)]),
      run_none _ _ (53*page) trY (by
        intro i lo hi
        rw [address,ite_eq_left hi,moved,ite_eq_right (by omega),ite_eq_right (by omega)]),
      run_none _ _ (trY+34875) sigY (by
        intro i lo hi
        rw [address,ite_eq_right (by omega),ite_eq_left hi,ite_eq_right (by omega)]),
      run_none _ _ (sigY+597) xsY (by
        intro i lo hi
        rw [address,ite_eq_right (by omega),ite_eq_right (by omega)]
        by_cases h : i < pubY
        · rw [ite_eq_left h,ite_eq_right (by omega)]
        rw [ite_eq_right h,ite_eq_left hi]),
      run_none _ _ oneY (2^21) (by
        intro i lo hi
        rw [address,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
          ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
          ite_eq_right (not_lt.mpr lo)])]
  simp only [typedOpt,sumRangeFE2_eq,runAt,zero_add,add_zero]
  rfl

def scalarOpt (x : Hdr) (o : Wire.FastResult) : FClaim :=
  if o.coeff = 0 then ⟨fun _ => 0, o.value⟩
  else liftTowerF ⟨typedOpt o.ry, o.value / o.coeff - knownOpt x o.ry - o.wEval⟩

theorem scalarOpt_eq (x : Hdr) (o : Wire.FastResult) : scalarOpt x o = scalarF x o := by
  simp only [scalarOpt, scalarF, knownOpt_eq, funext (typedOpt_eq o.ry)]

end Packed674.Unified.Terminal.Grid
end ScopeUnifiedScalarOpt

section ScopeUnifiedLanes
namespace Packed674.Unified.Terminal.Placement
open Lvm Lvm6 Lvm6.V Lvm.E2V Lvm6.Tower32 Finset
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000

def Read.linear (p : List FE2) : Read → FE2
  | .tap i => eqAtFB p i
  | .const _ => 0
  | .add a b => a.linear p + b.linear p

theorem tap_bits (p : List FE2) (i : Nat) :
    eqPtF (bitsF i 21) p = eqAtF (p.take 21) i := by
  apply FE2.toE2_injective
  rw [toE2_eqPtF, toE2_eqAtF, List.map_take, ← C44.eqPt_bitsF']
  exact congrArg (fun a => eqPt a (p.map FE2.toE2)) (by
    simpa only [← coe_tE] using map_bitsF tE i 21)

theorem Read.factor (r : Read) (c : Nat) (hc : c < 2) (p : List FE2) :
    r.weightF c p = eqAtFB (p.take 1) c * r.linear ((p.take 21).drop 1) := by
  induction r with
  | tap i =>
    rw [weightF, linear, tap_bits, eqAtFB_eq, eqAtFB_eq]
    rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
    · rw [Nat.add_zero, eqEven, List.take_take]; rfl
    · rw [eqOdd, List.take_take]; rfl
  | const _ => simp [linear, weightF]
  | add a b ha hb => rw [linear, weightF, ha, hb, mul_add]

def laneScale (col : Nat → Nat → FE2) (p : List FE2) (l : Nat) :=
  col 0 l * eqAtFB (p.take 1) 0 + col 1 l * eqAtFB (p.take 1) 1

def laneSum (top : Bool) (r p : List FE2) (l : Nat) :=
  ∑ x ∈ range 3712, eqAtF r x * (readAt top (x+4096*l)).linear p

def contracted (top : Bool) (r : List FE2) (col : Nat → Nat → FE2) (p : List FE2) :=
  ∑ l ∈ range 150, laneScale col p l * laneSum top r ((p.take 21).drop 1) l

theorem contract_eq (top : Bool) (claim : KClaimF) (k : Fin 32) (p r : List FE2)
    (col : Nat → Nat → FE2)
    (hz : ∀ c l, 150 ≤ l → col c l = 0)
    (hw : ∀ i : Fin (2^21), spFrobWtBF 0 claim k (bitsF i.val 21) =
      if i.val / 2 % 4096 < 3712 then eqAtF r (i.val / 2 % 4096) * col (i.val % 2) (i.val / 2 / 4096) else 0) :
    physicalF top claim k p = contracted top r col p := by
  unfold physicalF
  simp_rw [hw]
  rw [Fin.sum_univ_eq_sum_range (fun i =>
    (if i / 2 % 4096 < 3712 then eqAtF r (i / 2 % 4096) * col (i % 2) (i / 2 / 4096) else 0) *
      (readAt top (i / 2)).weightF (i % 2) p) (2^21)]
  rw [show 2^21 = 2*(4096*256) by decide, sum_range_two_mulW, sum_range_mulW]
  unfold contracted
  rw [show 256 = 150 + 106 by decide, sum_range_add]
  have atLane (x l : Nat) (hx : x < 4096) :
      (x + 4096*l) % 4096 = x ∧ (x + 4096*l) / 4096 = l := by omega
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt (by decide : 1 < 2),
    Nat.mul_add_div (by decide : 0 < 2), Nat.div_eq_of_lt (by decide : 1 < 2),
    Nat.mul_div_cancel_left _ (by decide : 0 < 2), Nat.mul_mod_right, Nat.add_zero]
  rw [show 4096 = 3712 + 384 by decide]
  refine Eq.trans (congrArg₂ (· + ·) ?_ (show _ = (0 : FE2) from ?_)) (add_zero _)
  · refine sum_congr rfl fun l _ => ?_
    rw [sum_range_add, laneSum, mul_sum]
    refine Eq.trans (congrArg₂ (· + ·) ?_ (show _ = (0 : FE2) from ?_)) (add_zero _)
    · refine sum_congr rfl fun x hx => ?_
      have h := mem_range.mp hx
      obtain ⟨a,b⟩ := atLane x l (by omega)
      rw [a,b,ite_eq_left h,ite_eq_left h, Read.factor _ 0 (by decide), Read.factor _ 1 (by decide)]
      unfold laneScale
      ring
    · refine sum_eq_zero fun x hx => ?_
      have := mem_range.mp hx
      obtain ⟨a,b⟩ := atLane (3712+x) l (by omega)
      simp [a, show ¬3712+x < 3712 by omega]
  · refine sum_eq_zero fun l _ => sum_eq_zero fun x hx => ?_
    obtain ⟨a,b⟩ := atLane x (150+l) (mem_range.mp hx)
    simp [b, hz _ _ (Nat.le_add_right 150 l)]

end Packed674.Unified.Terminal.Placement
end ScopeUnifiedLanes

section ScopeUnifiedBlocks
namespace Packed674.Unified.Terminal.Placement
open Lvm Lvm6 Lvm6.V Lvm.E2V Lvm6.Tower32 Finset
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8000

/-- 2,560 physical rows occupy five aligned blocks of 512. The 1,152
    additional active rows all read the last physical permutation. -/
def blocks (r p : List FE2) (l : Nat) :=
  lowPair id 9 r p * sumRangeFE2 5 (fun j =>
    eqAtFB (r.drop 9) j * eqAtFB (p.drop 9) (j+5*l))

theorem blocks_eq (r p : List FE2) (l : Nat) :
    blocks r p l = ∑ x ∈ range 2560, eqAtF r x * eqAtF p (l*rows+x) := by
  rw [blocks, sumRangeFE2_eq, mul_sum, show 2560 = 2^9*5 by decide, sum_range_mulW]
  refine sum_congr rfl fun j _ => ?_
  have e := lowPair_eq id (fun _ _ => rfl) 9 j (j+5*l) r p
  simp only [id_eq] at e
  rw [eqAtFB_eq, eqAtFB_eq, ← e]
  refine sum_congr rfl fun i _ => ?_
  rw [show i+2^9*(j+5*l) = l*rows+(i+2^9*j) by unfold rows; omega]

def repeated (r : List FE2) :=
  sumRangeFE2 9 (fun j => eqAtFB (r.drop 7) (20+j))

theorem allLow (n : Nat) (r : List FE2) (h : n ≤ r.length) :
    lowPair id n r [] = 1 := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    cases r with
    | nil => simp at h
    | cons a r =>
      rw [lowPair, List.drop_nil, ih _ (by simpa using h)]
      simp [eqAtF_succ]
      ring_nf
      rw [show (2 : FE2) = 0 by simpa using CharP.cast_eq_zero FE2 2, mul_zero, add_zero]

theorem repeated_eq (r : List FE2) (h : 7 ≤ r.length) :
    repeated r = ∑ i ∈ range 1152, eqAtF r (2560+i) := by
  rw [repeated, sumRangeFE2_eq, show 1152 = 2^7*9 by decide, sum_range_mulW]
  refine sum_congr rfl fun j _ => ?_
  have e := lowPair_eq id (fun _ _ => rfl) 7 (20+j) 0 r []
  simp only [allLow 7 r h, id_eq, List.drop_nil, eqAtF_nil, one_mul, mul_one] at e
  rw [eqAtFB_eq, ← e]
  refine sum_congr rfl fun i _ => congrArg (eqAtF r) (by omega)

def stateLane (r p : List FE2) (l : Nat) :=
  blocks r p l + repeated r * eqAtFB p (l*rows+2559)

theorem stateLane_eq (r p : List FE2) (l : Nat) (h : 7 ≤ r.length) :
    stateLane r p l = ∑ x ∈ range 3712, eqAtF r x * eqAtFB p (l*rows+physical x) := by
  rw [stateLane, blocks_eq, repeated_eq r h, sum_mul,
    show 3712 = 2560+1152 by decide, sum_range_add]
  refine congrArg₂ (· + ·) (sum_congr rfl fun x hx => ?_) (sum_congr rfl fun x _ => ?_)
  · have := mem_range.mp hx
    rw [eqAtFB_eq, show physical x = x by unfold physical rows; omega]
  · rw [show physical (2560+x) = 2559 by unfold physical rows; omega]

end Packed674.Unified.Terminal.Placement
end ScopeUnifiedBlocks
