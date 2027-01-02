import PrivateVerifier
import Batteries.Tactic.OpenPrivate
open private Packed674.Unified.Terminal.Grid.bankRows Packed674.Unified.Terminal.Grid.stream
  Packed674.Unified.Terminal.Grid.makeRow Packed674.Unified.Terminal.Grid.makeRow_eq
  Packed674.Unified.Terminal.Grid.bankLanes Packed674.Unified.Terminal.Grid.sum64
  Packed674.Unified.Terminal.Grid.fastSquare Packed674.Unified.Terminal.Grid.firstPower
  Packed674.Unified.Terminal.Grid.checkedRows Packed674.Unified.Terminal.Grid.row_eq
  Packed674.Unified.Terminal.Grid.fastSquare_eq Packed674.Unified.Terminal.Grid.firstPower_eq
  Packed674.Unified.Terminal.Grid.bankSquare
  Packed674.Unified.Terminal.Grid.sliceW Packed674.Unified.Terminal.Grid.joinW from SparseBank
namespace Packed674.Columns14.Internal
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast
open Lvm.Typed Packed674.Unified.Terminal Packed674.Unified.Terminal.Grid
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
namespace RowSpeed
def scale : FK := ⟨0x76905566ea40f0ef⟩
def coeff (z : Nat) := sigma32FK 0 z - scale * sigma32FK 1 z
theorem step : ∀ i : Fin 59, coeff (4+i.val) = FK.x * coeff (4+i.val+1) := by
  decide +kernel
@[inline] def shift (x : FE2) : FE2 :=
  ⟨⟨KT.mulXw x.re.val⟩,⟨KT.mulXw x.im.val⟩⟩
theorem shift_eq (x : FE2) : shift x = FE2.ofK FK.x * x := by
  rw [FE2.mul_def]
  simp only [shift,FE2.ofK,zero_mul,add_zero,mul_zero]
  congr 1 <;> apply KT.kt_FK_eq <;> rw [KT.mulXw_eq,FK.Q_mul]
def horner (w : Array FE2) (base : Nat) (n : Nat) :=
  (List.range n).foldl (fun x z => shift x + w.getD (base+(4+z)) 0) 0
theorem horner_eq (w : Array FE2) (base n : Nat) (hn : n ≤ 60) :
    FE2.ofK (coeff (3+n)) * horner w base n =
      ∑ z ∈ range n, FE2.ofK (coeff (4+z)) * w.getD (base+(4+z)) 0 := by
  induction n with
  | zero => simp [horner]
  | succ n ih =>
    rw [show horner w base (n+1) = shift (horner w base n) + w.getD (base+(4+n)) 0 by
          simp [horner,List.range_succ],sum_range_succ,shift_eq,mul_add,← ih (by omega),
        show 3+(n+1) = 4+n by omega]
    by_cases h : n = 0
    · simp [h,horner]
    · have hstep : coeff (3+n) = FK.x * coeff (4+n) := by
        have ht := step ⟨n-1,by omega⟩
        dsimp only at ht
        rw [show 4+(n-1)=3+n by omega, show 3+n+1=4+n by omega] at ht
        exact ht
      rw [hstep,show FE2.ofK (FK.x * coeff (4+n)) =
        FE2.ofK FK.x * FE2.ofK (coeff (4+n)) from map_mul FE2.ofKRingHom _ _]
      rw [← mul_assoc, mul_comm (FE2.ofK (coeff (4+n))) (FE2.ofK FK.x)]
def tailScale := FE2.ofK (coeff 63)
def headScale := Array.ofFn fun i : Fin 4 => FE2.ofK (coeff i.val)
def loop (w : Array FE2) (base : Nat) : Nat → UInt64 → UInt64 → FE2
  | 0, a,b => ⟨⟨a⟩,⟨b⟩⟩
  | j+1, a,b =>
    let x := w.getD (base+(64-(j+1))) 0
    loop w base j (KT.mulXw a ^^^ x.re.val) (KT.mulXw b ^^^ x.im.val)
theorem loop_eq (w : Array FE2) (base : Nat) : loop w base 60 0 0 = horner w base 60 := by
  have aux (n : Nat) (hn : n ≤ 60) :
      loop w base n (horner w base (60-n)).re.val (horner w base (60-n)).im.val =
        horner w base 60 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have he : horner w base (60-n) =
          shift (horner w base (60-(n+1))) + w.getD (base+(64-(n+1))) 0 := by
        rw [show 60-n = 60-(n+1)+1 by omega, show 64-(n+1) = 4+(60-(n+1)) by omega]
        simp [horner,List.range_succ]
      specialize ih (by omega)
      rw [he] at ih
      rw [loop]
      exact ih
  exact aux 60 (by decide)
def alpha : FK := ⟨0x5c62236777028505⟩
def beta : FK := ⟨0x4f2b4586fd6a2705⟩
def second_coeff (z : Nat) := sigma32FK 1 z + beta * coeff z
theorem second_step : ∀ i : Fin 59, second_coeff (4+i.val) = alpha * second_coeff (4+i.val+1) := by
  decide +kernel
private def part (x : UInt64) := (alpha * (⟨x⟩ : FK)).val
private def tab (sh : UInt64) :=
  Array.ofFn (n := 256) fun i => part (i.val.toUInt64 <<< sh)
@[inline] private def bite (x sh : UInt64) : UInt64 :=
  let v := ((x >>> sh) &&& 255).toNat
  (tab sh)[v]'(by
    simp only [tab,Array.size_ofFn,v]
    rw [UInt64.toNat_and]
    exact lt_of_le_of_lt Nat.and_le_right (by decide))
private theorem bite_eq (x sh : UInt64) :
    bite x sh = part (Packed674.Unified.Terminal.Grid.sliceW x sh) := by
  simp only [bite,tab,Array.getElem_ofFn,UInt64.ofNat_toNat]
  rfl
@[inline] def timesAlpha (x : UInt64) :=
  bite x 0 ^^^ bite x 8 ^^^ bite x 16 ^^^ bite x 24 ^^^
  bite x 32 ^^^ bite x 40 ^^^ bite x 48 ^^^ bite x 56
theorem timesAlpha_eq (x : UInt64) : timesAlpha x = (alpha * (⟨x⟩ : FK)).val := by
  have mix (a b : UInt64) : part (a ^^^ b) = part a ^^^ part b := by
    change (alpha * ((⟨a⟩ : FK) + ⟨b⟩)).val = (alpha * (⟨a⟩ : FK) + alpha * ⟨b⟩).val
    rw [mul_add]
  simp only [timesAlpha,bite_eq,← mix,Packed674.Unified.Terminal.Grid.joinW]
  rfl
@[inline] def second_shift (x : FE2) : FE2 :=
  ⟨⟨timesAlpha x.re.val⟩,⟨timesAlpha x.im.val⟩⟩
theorem second_shift_eq (x : FE2) : second_shift x = FE2.ofK alpha * x := by
  rw [FE2.mul_def]
  simp only [second_shift,timesAlpha_eq,FE2.ofK,zero_mul,add_zero,mul_zero]
def second_horner (w : Array FE2) (base : Nat) (n : Nat) :=
  (List.range n).foldl (fun x z => second_shift x + w.getD (base+(4+z)) 0) 0
theorem second_horner_eq (w : Array FE2) (base n : Nat) (hn : n ≤ 60) :
    FE2.ofK (second_coeff (3+n)) * second_horner w base n =
      ∑ z ∈ range n, FE2.ofK (second_coeff (4+z)) * w.getD (base+(4+z)) 0 := by
  induction n with
  | zero => simp [second_horner]
  | succ n ih =>
    rw [show second_horner w base (n+1) = second_shift (second_horner w base n) + w.getD (base+(4+n)) 0 by
          simp [second_horner,List.range_succ],sum_range_succ,second_shift_eq,mul_add,← ih (by omega),
        show 3+(n+1) = 4+n by omega]
    by_cases h : n = 0
    · simp [h,second_horner]
    · have hstep : second_coeff (3+n) = alpha * second_coeff (4+n) := by
        have ht := second_step ⟨n-1,by omega⟩
        dsimp only at ht
        rw [show 4+(n-1)=3+n by omega, show 3+n+1=4+n by omega] at ht
        exact ht
      rw [hstep,show FE2.ofK (alpha * second_coeff (4+n)) =
        FE2.ofK alpha * FE2.ofK (second_coeff (4+n)) from map_mul FE2.ofKRingHom _ _]
      rw [← mul_assoc, mul_comm (FE2.ofK (second_coeff (4+n))) (FE2.ofK alpha)]
def second_tailScale := FE2.ofK (second_coeff 63)
def second_headScale := Array.ofFn fun i : Fin 4 => FE2.ofK (second_coeff i.val)
def second_loop (w : Array FE2) (base : Nat) : Nat → UInt64 → UInt64 → FE2
  | 0, a,b => ⟨⟨a⟩,⟨b⟩⟩
  | j+1, a,b =>
    let x := w.getD (base+(64-(j+1))) 0
    second_loop w base j (timesAlpha a ^^^ x.re.val) (timesAlpha b ^^^ x.im.val)
theorem second_loop_eq (w : Array FE2) (base : Nat) : second_loop w base 60 0 0 = second_horner w base 60 := by
  have aux (n : Nat) (hn : n ≤ 60) :
      second_loop w base n (second_horner w base (60-n)).re.val (second_horner w base (60-n)).im.val =
        second_horner w base 60 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have he : second_horner w base (60-n) =
          second_shift (second_horner w base (60-(n+1))) + w.getD (base+(64-(n+1))) 0 := by
        rw [show 60-n = 60-(n+1)+1 by omega, show 64-(n+1) = 4+(60-(n+1)) by omega]
        simp [second_horner,List.range_succ]
      specialize ih (by omega)
      rw [he] at ih
      rw [second_loop]
      exact ih
  exact aux 60 (by decide)
private def separateLane (w : Array FE2) (base : Nat) :=
  let head := sumRangeFE2 4 fun z => mulE (headScale.getD z 0) (w.getD (base+z) 0)
  let h2 := sumRangeFE2 4 fun z => mulE (second_headScale.getD z 0) (w.getD (base+z) 0)
  let left := head + mulE tailScale (loop w base 60 0 0)
  let right := h2 + mulE second_tailScale (second_loop w base 60 0 0) + mulE (FE2.ofK beta) left
  (left + mulE (FE2.ofK scale) right, right)
private def pairedLoop (w : @& Array FE2) (hw : w.size < 4294967296)
    (n : Nat) (i : USize) (bound : i.toNat + n ≤ w.size)
    (a b c d : UInt64) : FE2 × FE2 :=
  match n with
  | 0 => (⟨⟨a⟩,⟨b⟩⟩,⟨⟨c⟩,⟨d⟩⟩)
  | j+1 =>
    have inc := usize_toNat_add_one i (by omega)
    let x := w.uget i (by omega)
    pairedLoop w hw j (i+1) (by omega)
      (KT.mulXw a ^^^ x.re.val) (KT.mulXw b ^^^ x.im.val)
      (timesAlpha c ^^^ x.re.val) (timesAlpha d ^^^ x.im.val)
private theorem pairedLoop_eq (w : Array FE2) (hw : w.size < 4294967296)
    (base n : Nat) (hn : n ≤ 60) (i : USize) (bound : i.toNat+n ≤ w.size)
    (pos : i.toNat = base+(64-n)) (a b c d : UInt64) :
    pairedLoop w hw n i bound a b c d =
      (loop w base n a b,second_loop w base n c d) := by
  induction n generalizing i a b c d with
  | zero => rfl
  | succ n ih =>
    have inc := usize_toNat_add_one i (by omega)
    have read : w.uget i (by omega) = w.getD (base+(64-(n+1))) 0 := by
      rw [← pos]
      simp [Array.getD_eq_getD_getElem?,show i.toNat < w.size by omega]
    rw [pairedLoop,loop,second_loop,read,ih (by omega) _ _ (by omega)]
private def headLaw (c : Nat → FK) (x : FK) : Prop :=
  c 0 = x * c 1 + c 63 ∧ c 1 = x * c 2 ∧
  c 2 = x * c 3 + c 63 ∧ c 3 = x * c 4 + c 63
private theorem firstLaw : headLaw coeff FK.x := by
  unfold headLaw
  decide +kernel
private theorem secondLaw : headLaw second_coeff alpha := by
  unfold headLaw
  decide +kernel
private theorem tailPower (c : Nat → FK) (x : FK)
    (hs : ∀ i : Fin 59, c (4+i.val) = x * c (4+i.val+1)) :
    FE2.ofK (c 4) = FE2.ofK (c 63) * FE2.ofK x ^ 59 := by
  have aux (n : Nat) (hn : n ≤ 59) :
      FE2.ofK (c (63-n)) = FE2.ofK (c 63) * FE2.ofK x ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := hs ⟨58-n,by omega⟩
      dsimp only at h
      rw [show 4+(58-n)=63-(n+1) by omega,show 63-(n+1)+1=63-n by omega] at h
      rw [h,show FE2.ofK (x * c (63-n)) = FE2.ofK x * FE2.ofK (c (63-n)) from
        map_mul FE2.ofKRingHom _ _,ih (by omega),pow_succ]
      ac_rfl
  exact aux 59 (by decide)
private theorem seededLoop (w : Array FE2) (base n : Nat) (a b : FE2) :
    loop w base n (a+b).re.val (a+b).im.val =
      loop w base n a.re.val a.im.val + FE2.ofK FK.x ^ n * b := by
  induction n generalizing a b with
  | zero => rw [pow_zero,one_mul]; rfl
  | succ n ih =>
    let z := w.getD (base+(64-(n+1))) 0
    rw [loop,loop]
    change loop w base n (shift (a+b) + z).re.val (shift (a+b) + z).im.val =
      loop w base n (shift a + z).re.val (shift a + z).im.val + _
    rw [shift_eq (a+b),mul_add,← shift_eq a,add_right_comm,ih,pow_succ,mul_assoc]
private theorem seededSecond (w : Array FE2) (base n : Nat) (a b : FE2) :
    second_loop w base n (a+b).re.val (a+b).im.val =
      second_loop w base n a.re.val a.im.val + FE2.ofK alpha ^ n * b := by
  induction n generalizing a b with
  | zero => rw [pow_zero,one_mul]; rfl
  | succ n ih =>
    let z := w.getD (base+(64-(n+1))) 0
    rw [second_loop,second_loop]
    change second_loop w base n (second_shift (a+b) + z).re.val (second_shift (a+b) + z).im.val =
      second_loop w base n (second_shift a + z).re.val (second_shift a + z).im.val + _
    rw [second_shift_eq (a+b),mul_add,← second_shift_eq a,add_right_comm,ih,pow_succ,mul_assoc]
@[inline] private def seed (f : FE2 → FE2) (a b c d : FE2) :=
  let u := f (f a + b) + c
  let v := f u + d
  (v,v+u+a)
private theorem seed_eq (c : Nat → FK) (x : FK) (f : FE2 → FE2)
    (hf : ∀ z, f z = FE2.ofK x * z) (hl : headLaw c x)
    (hs : ∀ i : Fin 59, c (4+i.val) = x * c (4+i.val+1))
    (w : Array FE2) (base : Nat) (tail : FE2) :
    let t := seed f (w.getD (base+0) 0) (w.getD (base+1) 0)
      (w.getD (base+2) 0) (w.getD (base+3) 0)
    FE2.ofK (c 63) * (tail + FE2.ofK x ^ 60 * t.1 + t.2) =
      (sumRangeFE2 4 fun z => (Array.ofFn fun i : Fin 4 => FE2.ofK (c i.val)).getD z 0 *
        w.getD (base+z) 0) + FE2.ofK (c 63) * tail := by
  have mul (u v : FK) : FE2.ofK (u*v) = FE2.ofK u * FE2.ofK v := map_mul FE2.ofKRingHom _ _
  have add (u v : FK) : FE2.ofK (u+v) = FE2.ofK u + FE2.ofK v := map_add FE2.ofKRingHom _ _
  obtain ⟨h0,h1,h2,h3⟩ := hl
  simp only [seed,hf,sumRangeFE2_eq,sum_range_succ,range_zero,sum_empty]
  simp [Array.getD_eq_getD_getElem?,h0,h1,h2,h3,add,mul,tailPower c x hs]
  ring
private def tails (w : Array FE2) (base : Nat) (u v : FE2) :=
  if h : base+64 ≤ w.size ∧ w.size < 4294967296 then
    have pos := usize_toNat_ofNat_lt (base+4) (by omega)
    pairedLoop w h.2 60 (USize.ofNat (base+4)) (by omega) u.re.val u.im.val v.re.val v.im.val
  else (loop w base 60 u.re.val u.im.val,second_loop w base 60 v.re.val v.im.val)
private theorem tails_eq (w : Array FE2) (base : Nat) (u v : FE2) :
    tails w base u v = (loop w base 60 u.re.val u.im.val,second_loop w base 60 v.re.val v.im.val) := by
  unfold tails
  split
  · exact pairedLoop_eq w _ base 60 (by decide) _ _ (usize_toNat_ofNat_lt _ (by omega)) _ _ _ _
  · rfl
@[inline] private def realMul (a : FE2) (x : FE2) := (m2UK a.re.val x).fin
private theorem realMul_ofK (a : FK) (x : FE2) :
    realMul (FE2.ofK a) x = FE2.ofK a * x := by rw [realMul,fin_m2UK_eq]; rfl
def lane (w : Array FE2) (base : Nat) :=
  let a := w.getD (base+0) 0
  let b := w.getD (base+1) 0
  let c := w.getD (base+2) 0
  let d := w.getD (base+3) 0
  let u := seed shift a b c d
  let v := seed second_shift a b c d
  let t := tails w base u.1 v.1
  let left := realMul tailScale (t.1 + u.2)
  let right := realMul second_tailScale (t.2 + v.2) + realMul (FE2.ofK beta) left
  (left + realMul (FE2.ofK scale) right, right)
theorem paired_lane_eq (w : Array FE2) (base : Nat) : lane w base = separateLane w base := by
  have h (z : FE2) : loop w base 60 z.re.val z.im.val =
      loop w base 60 0 0 + FE2.ofK FK.x ^ 60 * z := by
    have hx := seededLoop w base 60 0 z
    rw [zero_add] at hx
    exact hx
  have h' (z : FE2) : second_loop w base 60 z.re.val z.im.val =
      second_loop w base 60 0 0 + FE2.ofK alpha ^ 60 * z := by
    have hx := seededSecond w base 60 0 z
    rw [zero_add] at hx
    exact hx
  simp only [lane,separateLane,tails_eq,mulE_eq,headScale,second_headScale,tailScale,
    second_tailScale,realMul_ofK]
  rw [h,h',seed_eq coeff FK.x shift shift_eq firstLaw step,
    seed_eq second_coeff alpha second_shift second_shift_eq secondLaw second_step]
theorem lane_eq (w : Array FE2) (base : Nat) :
    lane w base = (sumU (fun z => m2UK (sigma32FK 0 z).val (w.getD (base+z) 0)) 0 64,
      sumU (fun z => m2UK (sigma32FK 1 z).val (w.getD (base+z) 0)) 0 64) := by
  have hh : (∑ z ∈ range 4, headScale.getD z 0 * w.getD (base+z) 0) =
      ∑ z ∈ range 4, FE2.ofK (coeff z) * w.getD (base+z) 0 := by
    refine sum_congr rfl fun z hz => ?_
    simp [headScale,Array.getD_eq_getD_getElem?,mem_range.mp hz]
  have hw := horner_eq w base 60 (by decide)
  change tailScale * horner w base 60 = _ at hw
  have merge := sum_range_add (fun z => FE2.ofK (coeff z) * w.getD (base+z) 0) 4 60
  have mul (s : FK) (x : FE2) : (m2UK s.val x).fin = FE2.ofK s * x := by rw [fin_m2UK_eq]; rfl
  have hh2 : (∑ z ∈ range 4, second_headScale.getD z 0 * w.getD (base+z) 0) =
      ∑ z ∈ range 4, FE2.ofK (second_coeff z) * w.getD (base+z) 0 := by
    refine sum_congr rfl fun z hz => ?_
    simp [second_headScale,Array.getD_eq_getD_getElem?,mem_range.mp hz]
  have hw2 := second_horner_eq w base 60 (by decide)
  change second_tailScale * second_horner w base 60 = _ at hw2
  have merge2 := sum_range_add (fun z => FE2.ofK (second_coeff z) * w.getD (base+z) 0) 4 60
  have combine (v : Nat → FE2) :
      (∑ z ∈ range 64, FE2.ofK (second_coeff z) * v z) +
        FE2.ofK beta * (∑ z ∈ range 64, FE2.ofK (coeff z) * v z) =
      ∑ z ∈ range 64, FE2.ofK (sigma32FK 1 z) * v z := by
    rw [mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    change FE2.ofKRingHom (sigma32FK 1 z + beta * coeff z) * v z +
      FE2.ofKRingHom beta * (FE2.ofKRingHom (coeff z) * v z) = FE2.ofKRingHom (sigma32FK 1 z) * v z
    rw [map_add,map_mul,add_mul,mul_assoc,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  simp only [paired_lane_eq,separateLane,loop_eq,second_loop_eq,mulE_eq,Packed674.Unified.Terminal.Grid.sum64,mul,sumRangeFE2_eq,hw,hh,hw2,hh2,← merge,← merge2,show 4+60=64 by decide,combine]
  apply Prod.ext
  case snd => rfl
  dsimp only
  rw [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  change FE2.ofKRingHom (sigma32FK 0 z - scale * sigma32FK 1 z) * w.getD (base+z) 0 +
    FE2.ofKRingHom scale * (FE2.ofKRingHom (sigma32FK 1 z) * w.getD (base+z) 0) =
    FE2.ofKRingHom (sigma32FK 0 z) * w.getD (base+z) 0
  rw [map_sub,map_mul,sub_mul,mul_assoc,sub_add_cancel]
def row (w : Array FE2) (p : List FE2) : LaneRow :=
  let seg := Array.ofFn (n := 6) fun i => eqAtFB p i.val
  let a := Array.ofFn (n := 25) fun l => lane w (64*l.val)
  ⟨seg,a.map Prod.fst,a.map Prod.snd⟩
theorem row_eq (w : Array FE2) (p : List FE2) : row w p = Packed674.Unified.Terminal.Grid.makeRow w p := by
  simp only [row,lane_eq,Packed674.Unified.Terminal.Grid.makeRow_eq,Packed674.Unified.Terminal.Grid.bankLanes,Array.map_ofFn,Function.comp_def]
def streamFast (p : Array (Array FE2)) : Nat → Array FE2 → List LaneRow → BankRows
  | 0, _, out => out.toArray
  | k+1, w, out =>
    let r := row w (p.getD (k+1) #[]).toList
    streamFast p k (w.map Packed674.Unified.Terminal.Grid.fastSquare) (r::out)
theorem streamFast_eq (p : Array (Array FE2)) (n : Nat) (w : Array FE2) (out : List LaneRow) :
    streamFast p n w out = Packed674.Unified.Terminal.Grid.stream p n w out := by
  induction n generalizing w out with
  | zero => rfl
  | succ n ih => rw [streamFast, Packed674.Unified.Terminal.Grid.stream, row_eq, ih]
def dense (claim : KClaimF) : BankRows :=
  let pt := powerRows (claim.point.drop 12).toArray
  let row0 := row claim.weights (claim.point.drop 12)
  #[row0] ++ streamFast pt 31 (claim.weights.map Packed674.Unified.Terminal.Grid.firstPower) []
theorem dense_eq (claim : KClaimF) : dense claim = Packed674.Unified.Terminal.Grid.bankRows claim := by
  simp only [dense, Packed674.Unified.Terminal.Grid.bankRows, row_eq, streamFast_eq]
abbrev ParentRow := LaneRow × Array (FE2 × FE2)
def withParents (w : Array FE2) (p : List FE2) : ParentRow :=
  let part := w.extract 8 520
  (row w p, Array.ofFn fun i : Fin 8 => lane part (64*i.val))
def parentStream (p : Array (Array FE2)) : Nat → Array FE2 → List ParentRow → Array ParentRow
  | 0, _, out => out.toArray
  | k+1, w, out =>
    let r := withParents w (p.getD (k+1) #[]).toList
    parentStream p k (w.map Packed674.Unified.Terminal.Grid.fastSquare) (r::out)
private theorem parentStream_eq (p : Array (Array FE2)) (w : Array FE2) (n : Nat) (hn : n ≤ 31)
    (out : List ParentRow) :
    parentStream p n (w.map (frobFE2 (128-n))) out =
      (((List.range n).map fun i =>
        withParents (w.map (invFrobFE2 (i+1))) (p.getD (i+1) #[]).toList) ++ out).toArray := by
  induction n generalizing out with
  | zero => rfl
  | succ n ih =>
    rw [parentStream,Packed674.Unified.Terminal.Grid.fastSquare_eq,Array.map_map,
      show FE2.sq ∘ frobFE2 (128-(n+1)) = frobFE2 (128-n) by
        rw [show 128-n = 128-(n+1)+1 by omega]
        exact funext (Packed674.Unified.Terminal.Grid.bankSquare _),
      ih (by omega),List.range_succ,List.map_append,List.map_singleton,List.append_assoc,
      List.singleton_append,show invFrobFE2 (n+1) = frobFE2 (128-(n+1)) by
        unfold invFrobFE2
        rw [show (128 - (n+1)%128)%128 = 128-(n+1) by omega]]
def parentRows (claim : KClaimF) :=
  let pt := powerRows (claim.point.drop 12).toArray
  let row0 := withParents claim.weights (claim.point.drop 12)
  #[row0] ++ parentStream pt 31 (claim.weights.map Packed674.Unified.Terminal.Grid.firstPower) []
theorem parentRows_eq (claim : KClaimF) (k : Fin 32) :
    (parentRows claim).getD k.val default =
      ((dense claim).getD k.val default,
        Array.ofFn fun i : Fin 8 =>
          lane ((powerRows (claim.weights.extract 8 520)).getD k.val #[]) (64*i.val)) := by
  have h : (parentRows claim).getD k.val default =
      withParents (claim.weights.map (invFrobFE2 k.val))
        ((claim.point.drop 12).map (invFrobFE2 k.val)) := by
    unfold parentRows
    dsimp only
    rw [Packed674.Unified.Terminal.Grid.firstPower_eq,show 97 = 128-31 by rfl,parentStream_eq _ _ 31 (by decide),List.append_nil]
    rcases k with ⟨_|k,h⟩
    · have h : invFrobFE2 0 = id := by rfl
      simp only [h,Array.map_id,List.map_id]
      rw [Array.getD_eq_getD_getElem?,Array.getElem?_append_left (by simp)]
      rfl
    · simp only
      rw [Array.getD_eq_getD_getElem?,Array.getElem?_append_right (by simp),Array.size_singleton,
        Nat.add_sub_cancel,List.getElem?_toArray,List.getElem?_map,List.getElem?_range (by omega),
        Option.map_some,Option.getD_some,powerRows_eq _ ⟨k+1,h⟩]
      simp
  rw [h,dense_eq,Packed674.Unified.Terminal.Grid.row_eq,withParents,row_eq]
  simp only [powerRows_eq,Array.map_extract]
def upperRows (claim : KClaimF) := Packed674.Unified.Terminal.Grid.checkedRows claim
end RowSpeed
def fastRows (sp : KClaimF × KClaimF) : BankRows × BankRows :=
  (RowSpeed.dense sp.1,Packed674.Unified.Terminal.Grid.checkedRows sp.2)
theorem fastRows_eq (sp : KClaimF × KClaimF) : fastRows sp = materializeBank sp := by
  rw [fastRows, RowSpeed.dense_eq]
  rfl
end Packed674.Columns14.Internal
