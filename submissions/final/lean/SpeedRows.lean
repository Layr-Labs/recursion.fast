import PrivateVerifier
import Batteries.Tactic.OpenPrivate
open private Packed674.Unified.Terminal.Grid.bankRows Packed674.Unified.Terminal.Grid.stream
  Packed674.Unified.Terminal.Grid.makeRow Packed674.Unified.Terminal.Grid.makeRow_eq
  Packed674.Unified.Terminal.Grid.bankLanes Packed674.Unified.Terminal.Grid.sum64
  Packed674.Unified.Terminal.Grid.fastSquare Packed674.Unified.Terminal.Grid.firstPower
  Packed674.Unified.Terminal.Grid.checkedRows from SparseBank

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

/-- After four exceptional positions, the difference of the two dual-trace
columns is a geometric progression in the polynomial basis. -/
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

structure Mask where
  a : UInt64
  b : UInt64
deriving Inhabited

def mask (j : Nat) : Mask :=
  let a := (sigma32FK 1 j).val
  ⟨a,rev64 a⟩

def masks := Array.ofFn fun i : Fin 64 => mask i.val

def right (w : Array FE2) (base : Nat) : Nat → UInt64 → UInt64 → UInt64 → UInt64 → FE2
  | 0, e,f,g,h => (⟨e,0,f,g,0,h⟩ : U6).fin
  | j+1, e,f,g,h =>
    let i := 64-(j+1)
    let x := w.getD (base+i) 0
    let m := masks.getD i default
    let br := x.re.val; let bi := x.im.val
    let rbr := rev64 br; let rbi := rev64 bi
    right w base j (e ^^^ bmul64 m.a br) (f ^^^ bmul64 m.a (br ^^^ bi))
                   (g ^^^ bmul64 m.b rbr) (h ^^^ bmul64 m.b (rbr ^^^ rbi))

theorem right_eq (w : Array FE2) (base : Nat) (n : Nat) (hn : n ≤ 64)
    (e f g h : UInt64) :
    right w base n e f g h =
       (goSumU (fun z => m2UK (sigma32FK 1 z).val (w.getD (base+z) 0))
        (64-n) 64 e 0 f g 0 h).fin := by
  induction n generalizing e f g h with
  | zero =>
    rw [right,goSumU,ite_eq_right (by omega)]
  | succ n ih =>
    have hm : masks.getD (64-(n+1)) default = mask (64-(n+1)) := by
      rw [masks,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left (by omega)]
      rfl
    rw [right,hm,ih (by omega),goSumU.eq_1 _ (64-(n+1)),ite_eq_left (by omega),
       show 64-(n+1)+1 = 64-n by omega]
    simp only [mask,m2UK,UInt64.xor_zero]

theorem right_exact (w : Array FE2) (base : Nat) :
    right w base 64 0 0 0 0 =
      sumU (fun z => m2UK (sigma32FK 1 z).val (w.getD (base+z) 0)) 0 64 := by
  rw [right_eq _ _ _ (by decide)]
  rfl

/-- Hold cursor positions as machine words. A caller checks the whole window once.
Each iteration still reads the same weight, mask and four accumulator terms. -/
private def rightU (w : @& Array FE2) (i j rem : USize)
    (hi : i.toNat + rem.toNat ≤ w.size) (hj : j.toNat + rem.toNat = 64)
    (hw : w.size < 1073741824) (e f g h : UInt64) : FE2 :=
  if hz : rem == 0 then (⟨e,0,f,g,0,h⟩ : U6).fin
  else
    have pos : 1 ≤ rem.toNat := by
      by_contra hn
      exact hz (beq_iff_eq.mpr (USize.toNat_inj.mp (by rw [USize.toNat_zero]; omega)))
    have ei := usize_toNat_add_one i (by omega)
    have ej := usize_toNat_add_one j (by omega)
    have en := usize_toNat_sub_one rem pos
    have sm : masks.size = 64 := by simp [masks]
    let x := w.uget i (by omega)
    let m := masks.uget j (by omega)
    let br := x.re.val; let bi := x.im.val
    let rbr := rev64 br; let rbi := rev64 bi
    rightU w (i+1) (j+1) (rem-1) (by omega) (by omega) hw
      (e ^^^ bmul64 m.a br) (f ^^^ bmul64 m.a (br ^^^ bi))
      (g ^^^ bmul64 m.b rbr) (h ^^^ bmul64 m.b (rbr ^^^ rbi))
termination_by rem.toNat
decreasing_by omega

private theorem rightU_eq (w : Array FE2) (base : Nat) (hw : w.size < 1073741824) :
    ∀ (n : Nat) (i j rem : USize)
      (hi : i.toNat + rem.toNat ≤ w.size) (hj : j.toNat + rem.toNat = 64)
      (_ : i.toNat = base + j.toNat) (_ : rem.toNat = n) (e f g h : UInt64),
      rightU w i j rem hi hj hw e f g h = right w base n e f g h := by
  intro n
  induction n with
  | zero =>
    intro i j rem hi hj hx hn e f g h
    have hz : (rem == 0) = true := beq_iff_eq.mpr
      (USize.toNat_inj.mp (by rw [USize.toNat_zero]; exact hn))
    rw [rightU, dite_eq_left hz, right]
  | succ n ih =>
    intro i j rem hi hj hx hn e f g h
    have hz : ¬ (rem == 0) = true := by
      intro he
      rw [beq_iff_eq.mp he, USize.toNat_zero] at hn
      omega
    have ei := usize_toNat_add_one i (by omega)
    have ej := usize_toNat_add_one j (by omega)
    have en := usize_toNat_sub_one rem (by omega)
    have sm : masks.size = 64 := by simp [masks]
    have l : i.toNat < w.size := by omega
    have r : j.toNat < masks.size := by omega
    have lx : w.getD (base + (64 - (n+1))) 0 = w[i.toNat] := by
      rw [show base + (64 - (n+1)) = i.toNat by omega]
      simp [Array.getD_eq_getD_getElem?,l]
    have lm : masks.getD (64 - (n+1)) default = masks[j.toNat] := by
      rw [show 64 - (n+1) = j.toNat by omega]
      simp [Array.getD_eq_getD_getElem?,r]
    rw [rightU, dite_eq_right hz, right]
    dsimp only [Array.uget]
    rw [lx,lm]
    exact ih (i+1) (j+1) (rem-1) (by omega) (by omega) (by omega) (by omega) _ _ _ _

private def rightBlock (w : @& Array FE2) (base : Nat) :=
  if hw : base + 64 ≤ w.size ∧ w.size < 1073741824 then
    have hi := usize_toNat_ofNat_lt base (by omega)
    have hr := usize_toNat_ofNat_lt 64 (by decide)
    rightU w (USize.ofNat base) 0 (USize.ofNat 64) (by omega)
      (by rw [USize.toNat_zero,hr]) hw.2 0 0 0 0
  else right w base 64 0 0 0 0

private theorem rightBlock_eq (w : Array FE2) (base : Nat) :
    rightBlock w base = right w base 64 0 0 0 0 := by
  unfold rightBlock
  split
  · rename_i h
    apply rightU_eq
    · rw [USize.toNat_zero, Nat.add_zero, usize_toNat_ofNat_lt base (by omega)]
    · exact usize_toNat_ofNat_lt 64 (by decide)
  · rfl

def lane (w : Array FE2) (base : Nat) :=
  let right := rightBlock w base
  let head := sumRangeFE2 4 fun z => mulE (headScale.getD z 0) (w.getD (base+z) 0)
  (head + mulE tailScale (loop w base 60 0 0) + mulE (FE2.ofK scale) right, right)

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
  simp only [lane,rightBlock_eq,right_exact,loop_eq,mulE_eq,Packed674.Unified.Terminal.Grid.sum64,mul,sumRangeFE2_eq,hw,hh,← merge,show 4+60=64 by decide]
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

end RowSpeed

def fastRows (sp : KClaimF × KClaimF) : BankRows × BankRows :=
  (RowSpeed.dense sp.1,Packed674.Unified.Terminal.Grid.checkedRows sp.2)

theorem fastRows_eq (sp : KClaimF × KClaimF) : fastRows sp = materializeBank sp := by
  rw [fastRows, RowSpeed.dense_eq]
  rfl

end Packed674.Columns14.Internal
