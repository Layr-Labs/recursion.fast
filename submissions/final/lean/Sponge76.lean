import OpeningLog76
import SpeedRows
import SpeedTwist
import DynamicMatrix76Rows
import DynamicMatrix76Fast
section
section
section
namespace Trial.Entry.Kernel
open Polynomial Lvm Lvm.FK Lvm6.V
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
abbrev proj := AdjoinRoot.mk ((X : (ZMod 2)[X])^64)
theorem gone (a : (ZMod 2)[X]) : proj (X^64*a) = 0 := by
  rw [map_mul,AdjoinRoot.mk_self,zero_mul]
theorem unique (u v : UInt64) (h : proj (P u) = proj (P v)) : u = v := by
  rw [← sub_eq_zero,← map_sub,AdjoinRoot.mk_eq_zero] at h
  obtain ⟨z,hz⟩ := h
  apply P_inj
  ext i
  by_cases hi : i < 64
  · have e := congrArg (fun p : (ZMod 2)[X] => p.coeff i) hz
    simpa [coeff_sub,coeff_X_pow_mul',show ¬ 64 ≤ i by omega,sub_eq_zero] using e
  · rw [coeff_P_of_ge u (by omega), coeff_P_of_ge v (by omega)]
theorem bprod (x y : UInt64) : proj (P (bmul64 x y)) = proj (P x) * proj (P y) := by
  rw [bmul64_eq_lo,← map_mul,← P_clmul64,map_add,gone,add_zero]
theorem shift (x k r : UInt64) (hk : k.toNat < 64) (hr : r.toNat = 64-k.toNat)
    (hp : 0 < k.toNat) :
    proj (P (x <<< k)) = proj (P x)*proj X^k.toNat := by
  have h : (x <<< k).toBitVec = x.toBitVec <<< k.toNat := by simp [Nat.mod_eq_of_lt hk]
  have g : (x >>> r).toBitVec = x.toBitVec >>> (64-k.toNat) := by
    simp [hr,Nat.mod_eq_of_lt (by omega : 64-k.toNat < 64)]
  rw [P_shiftLeft x k.toNat hk.le h g,map_sub,gone,sub_zero,map_mul,map_pow]
end
@[inline] def join (s a b c : UInt64) := a ^^^ (b <<< (s+s)) ^^^ ((c ^^^ a ^^^ b) <<< s)
theorem split (x y a b c d s r t : UInt64) (hs : s.toNat < 32) (hp : 0 < s.toNat)
    (hr : r.toNat = 64-s.toNat) (ht : t.toNat = 64-(s+s).toNat)
    (hx : x = a ^^^ (b <<< s)) (hy : y = c ^^^ (d <<< s)) :
    join s (bmul64 a c) (bmul64 b d) (bmul64 (a ^^^ b) (c ^^^ d)) = bmul64 x y := by
  have e : (s+s).toNat = s.toNat+s.toNat := by
    rw [UInt64.toNat_add,Nat.mod_eq_of_lt (by omega)]
  apply unique
  simp only [join,hx,hy,P_xor,map_add,shift _ s r (by omega) hr hp,
    shift _ (s+s) t (by omega) ht (by omega),bprod,e,pow_add]
  have two := congrArg proj ZMod2Poly.two_eq_zero
  rw [map_ofNat,map_zero] at two
  linear_combination (proj X ^ s.toNat * (proj (P a) * proj (P c) + proj (P b) * proj (P d))) * two
@[inline] def base (x y : UInt64) := (x*y) &&& 0x1111111111111111
theorem base_eq (x y : UInt64)
    (hx : x &&& 0x1111111111111111 = x) (hy : y &&& 0x1111111111111111 = y) :
    base x y = bmul64 x y := by
  have mask (a : UInt64) (ha : a &&& 0x1111111111111111 = a) :
      a &&& 0x2222222222222222 = 0 ∧ a &&& 0x4444444444444444 = 0 ∧ a &&& 0x8888888888888888 = 0 := by
    rw [← ha,UInt64.and_assoc,UInt64.and_assoc,UInt64.and_assoc]
    simp
  obtain ⟨h1,h2,h3⟩ := mask x hx
  obtain ⟨h4,h5,h6⟩ := mask y hy
  simp [base,bmul64,hx,hy,h1,h2,h3,h4,h5,h6]
theorem maskShift (x k m : UInt64) :
    (((x >>> k) &&& m) <<< k) = x &&& (m <<< k) := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let n := (k.toBitVec % 64).toNat
  change (((x.toBitVec >>> n) &&& m.toBitVec) <<< n).getLsbD i = (x.toBitVec &&& (m.toBitVec <<< n)).getLsbD i
  simp only [BitVec.getLsbD_and,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight]
  by_cases h : i < n
  · simp [h]
  · simp [hi,h,show n + (i-n) = i by omega]
theorem maskXor (a b m : UInt64) :
    (a ^^^ b) &&& m = (a &&& m) ^^^ (b &&& m) := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt64.toBitVec_and,UInt64.toBitVec_xor,BitVec.getLsbD_and,BitVec.getLsbD_xor]
  cases m.toBitVec.getLsbD i <;> simp
theorem maskAdd (a b m : UInt64) : (m &&& a) ^^^ (m &&& b) = m &&& (a ^^^ b) := by
  rw [UInt64.and_comm m,UInt64.and_comm m,← maskXor,UInt64.and_comm]
@[inline] def half (x y : UInt64) :=
  let a := x &&& 0x1111111111111111
  let b := (x >>> 2) &&& 0x1111111111111111
  let c := y &&& 0x1111111111111111
  let d := (y >>> 2) &&& 0x1111111111111111
  join 2 (base a c) (base b d) (base (a ^^^ b) (c ^^^ d))
theorem half_eq (x y : UInt64) (hx : x &&& 0x5555555555555555 = x)
    (hy : y &&& 0x5555555555555555 = y) : half x y = bmul64 x y := by
  have parts (z : UInt64) (hz : z &&& 0x5555555555555555 = z) :
      z = (z &&& (0x1111111111111111 : UInt64)) ^^^ (((z >>> 2) &&& (0x1111111111111111 : UInt64)) <<< 2) := by
    rw [maskShift,maskAdd]; exact hz.symm
  unfold half
  dsimp only
  rw [base_eq _ _ (by simp only [UInt64.and_assoc,UInt64.and_self]) (by simp only [UInt64.and_assoc,UInt64.and_self]),
    base_eq _ _ (by simp only [UInt64.and_assoc,UInt64.and_self]) (by simp only [UInt64.and_assoc,UInt64.and_self]),
    base_eq _ _ (by simp only [maskXor,UInt64.and_assoc,UInt64.and_self]) (by simp only [maskXor,UInt64.and_assoc,UInt64.and_self])]
  exact split _ _ _ _ _ _ 2 62 60 (by decide) (by decide) rfl rfl (parts x hx) (parts y hy)
@[inline] def fast (x y : UInt64) :=
  let a := x &&& 0x5555555555555555
  let b := (x >>> 1) &&& 0x5555555555555555
  let c := y &&& 0x5555555555555555
  let d := (y >>> 1) &&& 0x5555555555555555
  join 1 (half a c) (half b d) (half (a ^^^ b) (c ^^^ d))
theorem fast_eq (x y : UInt64) : fast x y = bmul64 x y := by
  have parts (z : UInt64) :
      z = (z &&& (0x5555555555555555 : UInt64)) ^^^ (((z >>> 1) &&& (0x5555555555555555 : UInt64)) <<< 1) := by
    rw [maskShift,maskAdd]; exact UInt64.and_neg_one.symm
  unfold fast
  dsimp only
  rw [half_eq _ _ (by simp only [UInt64.and_assoc,UInt64.and_self]) (by simp only [UInt64.and_assoc,UInt64.and_self]),
    half_eq _ _ (by simp only [UInt64.and_assoc,UInt64.and_self]) (by simp only [UInt64.and_assoc,UInt64.and_self]),
    half_eq _ _ (by simp only [maskXor,UInt64.and_assoc,UInt64.and_self]) (by simp only [maskXor,UInt64.and_assoc,UInt64.and_self])]
  exact split _ _ _ _ _ _ 1 63 62 (by decide) (by decide) rfl rfl (parts x) (parts y)
end Trial.Entry.Kernel
namespace Trial.Entry.Kernel
open Lvm Lvm.E2V Lvm6 Lvm6.V Finset
set_option autoImplicit false
set_option maxHeartbeats 1300000
structure Nine where
  a : UInt64
  b : UInt64
  c : UInt64
  d : UInt64
  e : UInt64
  f : UInt64
  g : UInt64
  h : UInt64
  i : UInt64
@[inline] def low (x : UInt64) := x &&& 0x1111111111111111
@[inline] def high (x : UInt64) := low (x >>> 2)
@[inline] def spread (x : UInt64) : Nine :=
  let a := x &&& 0x5555555555555555
  let b := (x >>> 1) &&& 0x5555555555555555
  let c := a ^^^ b
  ⟨low a, high a, low a ^^^ high a, low b, high b, low b ^^^ high b,
    low c, high c, low c ^^^ high c⟩
@[inline] def collapse (a b c : UInt64) := join 2 (low a) (low b) (low c)
@[inline] def result (a b c d e f g h i : UInt64) :=
  join 1 (collapse a b c) (collapse d e f) (collapse g h i)
theorem join_add (s a b c x y z : UInt64) :
    join s (a ^^^ x) (b ^^^ y) (c ^^^ z) = join s a b c ^^^ join s x y z := by
  simp only [join,UInt64.shiftLeft_xor]
  ac_rfl
theorem result_add (a b c d e f g h i x y : UInt64) :
    let l := spread x
    let r := spread y
    result (a ^^^ l.a*r.a) (b ^^^ l.b*r.b) (c ^^^ l.c*r.c)
      (d ^^^ l.d*r.d) (e ^^^ l.e*r.e) (f ^^^ l.f*r.f)
      (g ^^^ l.g*r.g) (h ^^^ l.h*r.h) (i ^^^ l.i*r.i) =
      result a b c d e f g h i ^^^ bmul64 x y := by
  simp only [result,collapse,low,maskXor,join_add]
  rw [← fast_eq]
  rfl
structure Wide where
  r_a : UInt64
  r_b : UInt64
  r_c : UInt64
  r_d : UInt64
  r_e : UInt64
  r_f : UInt64
  r_g : UInt64
  r_h : UInt64
  r_i : UInt64
  i_a : UInt64
  i_b : UInt64
  i_c : UInt64
  i_d : UInt64
  i_e : UInt64
  i_f : UInt64
  i_g : UInt64
  i_h : UInt64
  i_i : UInt64
  m_a : UInt64
  m_b : UInt64
  m_c : UInt64
  m_d : UInt64
  m_e : UInt64
  m_f : UInt64
  m_g : UInt64
  m_h : UInt64
  m_i : UInt64
  rr_a : UInt64
  rr_b : UInt64
  rr_c : UInt64
  rr_d : UInt64
  rr_e : UInt64
  rr_f : UInt64
  rr_g : UInt64
  rr_h : UInt64
  rr_i : UInt64
  ri_a : UInt64
  ri_b : UInt64
  ri_c : UInt64
  ri_d : UInt64
  ri_e : UInt64
  ri_f : UInt64
  ri_g : UInt64
  ri_h : UInt64
  ri_i : UInt64
  rm_a : UInt64
  rm_b : UInt64
  rm_c : UInt64
  rm_d : UInt64
  rm_e : UInt64
  rm_f : UInt64
  rm_g : UInt64
  rm_h : UInt64
  rm_i : UInt64
def wide (x : GatherFactor) : Wide :=
  let r := spread x.re
  let i := spread x.im
  let m := spread x.mix
  let rr := spread x.reversedRe
  let ri := spread x.reversedIm
  let rm := spread x.reversedMix
  ⟨r.a, r.b, r.c, r.d, r.e, r.f, r.g, r.h, r.i,
   i.a, i.b, i.c, i.d, i.e, i.f, i.g, i.h, i.i,
   m.a, m.b, m.c, m.d, m.e, m.f, m.g, m.h, m.i,
   rr.a, rr.b, rr.c, rr.d, rr.e, rr.f, rr.g, rr.h, rr.i,
   ri.a, ri.b, ri.c, ri.d, ri.e, ri.f, ri.g, ri.h, ri.i,
   rm.a, rm.b, rm.c, rm.d, rm.e, rm.f, rm.g, rm.h, rm.i⟩
@[specialize] def component (sa sb sc sd se sf sg sh si : Wide → UInt64) (A B : @& Array Wide) (stop i j : USize)
    (ha : stop.toNat ≤ A.size ∧ stop.toNat < 1073741824) (hb : j.toNat + (stop.toNat-i.toNat) ≤ B.size)
    (hs : B.size < 1073741824) (a b c d e f g h k : UInt64) : UInt64 :=
  if lt : i < stop then
    have hi : i.toNat < stop.toNat := lt
    have hu : stop.toNat < 1073741824 := by omega
    have hi' := usize_toNat_add_one i (by omega)
    have hj' := usize_toNat_add_one j (by omega)
    let l := A.uget i (by omega)
    let r := B.uget j (by omega)
    component sa sb sc sd se sf sg sh si A B stop (i+1) (j+1) ha (by omega) hs
      (a ^^^ sa l * sa r) (b ^^^ sb l * sb r) (c ^^^ sc l * sc r)
      (d ^^^ sd l * sd r) (e ^^^ se l * se r) (f ^^^ sf l * sf r)
      (g ^^^ sg l * sg r) (h ^^^ sh l * sh r) (k ^^^ si l * si r)
  else result a b c d e f g h k
termination_by stop.toNat - i.toNat
decreasing_by omega
def prepare (A : Array GatherFactor) := A.map wide
def prod (A B : Array GatherFactor) (off t : Nat) :=
  multiplyGatherFactors (A.getD t gf0) (B.getD (off+t) gf0)
theorem component_eq (A B : Array GatherFactor) (off : Nat)
    (f : GatherFactor → UInt64) (p : U6 → UInt64)
    (sa sb sc sd se sf sg sh si : Wide → UInt64) (proj : ∀ x, sa (wide x) = (spread (f x)).a ∧
      sb (wide x) = (spread (f x)).b ∧
      sc (wide x) = (spread (f x)).c ∧
      sd (wide x) = (spread (f x)).d ∧
      se (wide x) = (spread (f x)).e ∧
      sf (wide x) = (spread (f x)).f ∧
      sg (wide x) = (spread (f x)).g ∧
      sh (wide x) = (spread (f x)).h ∧
      si (wide x) = (spread (f x)).i)
    (hp : ∀ x y, p (multiplyGatherFactors x y) = bmul64 (f x) (f y))
    (pa : ∀ x y, p (U6.add x y) = p x ^^^ p y)
    (stop i j : USize)
    (ha : stop.toNat ≤ (prepare A).size ∧ stop.toNat < 1073741824)
    (hb : j.toNat + (stop.toNat-i.toNat) ≤ (prepare B).size)
    (hs : (prepare B).size < 1073741824) (hj : j.toNat = off + i.toNat)
    (a b c d e f' g h k : UInt64) (u : U6) (hu : p u = result a b c d e f' g h k) :
    component sa sb sc sd se sf sg sh si (prepare A) (prepare B) stop i j ha hb hs a b c d e f' g h k =
      p (goSumU (prod A B off) i.toNat stop.toNat u.l0 u.l1 u.lm u.h0 u.h1 u.hm) := by
  rw [component,goSumU]
  split
  · next lt =>
      have hi : i.toNat < stop.toNat := lt
      have hi' := usize_toNat_add_one i (by omega)
      have hj' := usize_toNat_add_one j (by omega)
      rw [ite_eq_left hi]
      have hA : i.toNat < A.size := by simp only [prepare,Array.size_map] at ha; omega
      have hB : j.toNat < B.size := by simp only [prepare,Array.size_map] at hb; omega
      dsimp only
      rw [← hi']
      refine component_eq A B off f p sa sb sc sd se sf sg sh si proj hp pa stop (i+1) (j+1) ha (by omega) hs (by omega) _ _ _ _ _ _ _ _ _ (u.add (prod A B off i.toNat)) ?_
      rw [pa,hu,prod,hp,← hj]
      have hproj (x : GatherFactor) := proj x
      obtain ⟨p1,p2,p3,p4,p5,p6,p7,p8,p9⟩ := hproj A[i.toNat]
      obtain ⟨q1,q2,q3,q4,q5,q6,q7,q8,q9⟩ := hproj B[j.toNat]
      simp only [Array.uget,prepare,Array.getElem_map,p1,p2,p3,p4,p5,p6,p7,p8,p9,
        q1,q2,q3,q4,q5,q6,q7,q8,q9,Array.getD_eq_getD_getElem?,
        Array.getElem?_eq_getElem hA,Array.getElem?_eq_getElem hB,Option.getD_some]
      exact (result_add _ _ _ _ _ _ _ _ _ _ _).symm
  · next lt =>
      have hi : ¬ i.toNat < stop.toNat := lt
      rw [ite_eq_right hi]
      exact hu.symm
termination_by stop.toNat - i.toNat
decreasing_by omega
structure Columns where
  raw : Array GatherFactor
  data : Array Wide
@[noinline] def columns (A : Array GatherFactor) : Columns := ⟨A,prepare A⟩
@[inline] def run (sa sb sc sd se sf sg sh si : Wide → UInt64) (A B : @& Array Wide) (off n : Nat)
    (h : n ≤ A.size ∧ off+n ≤ B.size ∧ B.size < 1073741824) : UInt64 :=
    have hn := usize_toNat_ofNat_lt n (by omega)
    have ho := usize_toNat_ofNat_lt off (by omega)
    component sa sb sc sd se sf sg sh si A B (USize.ofNat n) 0 (USize.ofNat off)
      (by omega) (by rw [USize.toNat_zero]; omega) h.2.2 0 0 0 0 0 0 0 0 0
theorem run_eq (A B : Array GatherFactor) (off n : Nat)
    (bound : n ≤ A.size ∧ off+n ≤ B.size ∧ B.size < 1073741824)
    (f : GatherFactor → UInt64) (p : U6 → UInt64)
    (sa sb sc sd se sf sg sh si : Wide → UInt64) (proj : ∀ x, sa (wide x) = (spread (f x)).a ∧
      sb (wide x) = (spread (f x)).b ∧
      sc (wide x) = (spread (f x)).c ∧
      sd (wide x) = (spread (f x)).d ∧
      se (wide x) = (spread (f x)).e ∧
      sf (wide x) = (spread (f x)).f ∧
      sg (wide x) = (spread (f x)).g ∧
      sh (wide x) = (spread (f x)).h ∧
      si (wide x) = (spread (f x)).i)
    (hp : ∀ x y, p (multiplyGatherFactors x y) = bmul64 (f x) (f y))
    (pa : ∀ x y, p (U6.add x y) = p x ^^^ p y) (pz : p U6.zero = 0) :
    run sa sb sc sd se sf sg sh si (prepare A) (prepare B) off n (by simpa [prepare] using bound) =
      p (goSumU (prod A B off) 0 n 0 0 0 0 0 0) := by
  have hn := usize_toNat_ofNat_lt n (by omega)
  have ho := usize_toNat_ofNat_lt off (by omega)
  unfold run
  have e := component_eq A B off f p sa sb sc sd se sf sg sh si proj hp pa (USize.ofNat n) 0 (USize.ofNat off)
    (by simp only [prepare,Array.size_map]; omega)
    (by simp only [prepare,Array.size_map,USize.toNat_zero]; omega)
    (by simpa [prepare] using bound.2.2)
    (by rw [ho,USize.toNat_zero,Nat.add_zero]) 0 0 0 0 0 0 0 0 0 U6.zero pz
  refine e.trans ?_
  rw [hn,USize.toNat_zero]
  rfl
@[noinline] def dot (A B : @& Columns) (off n : Nat) :=
  if h : n ≤ A.data.size ∧ off+n ≤ B.data.size ∧ B.data.size < 1073741824 then
    (U6.mk (run Wide.r_a Wide.r_b Wide.r_c Wide.r_d Wide.r_e Wide.r_f Wide.r_g Wide.r_h Wide.r_i A.data B.data off n h) (run Wide.i_a Wide.i_b Wide.i_c Wide.i_d Wide.i_e Wide.i_f Wide.i_g Wide.i_h Wide.i_i A.data B.data off n h) (run Wide.m_a Wide.m_b Wide.m_c Wide.m_d Wide.m_e Wide.m_f Wide.m_g Wide.m_h Wide.m_i A.data B.data off n h)
      (run Wide.rr_a Wide.rr_b Wide.rr_c Wide.rr_d Wide.rr_e Wide.rr_f Wide.rr_g Wide.rr_h Wide.rr_i A.data B.data off n h) (run Wide.ri_a Wide.ri_b Wide.ri_c Wide.ri_d Wide.ri_e Wide.ri_f Wide.ri_g Wide.ri_h Wide.ri_i A.data B.data off n h) (run Wide.rm_a Wide.rm_b Wide.rm_c Wide.rm_d Wide.rm_e Wide.rm_f Wide.rm_g Wide.rm_h Wide.rm_i A.data B.data off n h)).fin
  else dotGFArr A.raw B.raw 0 off n
theorem dot_eq (A B : Array GatherFactor) (off n : Nat) :
    dot (columns A) (columns B) off n = dotGFArr A B 0 off n := by
  unfold dot columns
  by_cases bound : n ≤ A.size ∧ off+n ≤ B.size ∧ B.size < 1073741824
  · rw [dite_eq_left (by simpa [prepare] using bound)]
    have h := run_eq A B off n bound
    rw [h GatherFactor.re U6.l0 Wide.r_a Wide.r_b Wide.r_c Wide.r_d Wide.r_e Wide.r_f Wide.r_g Wide.r_h Wide.r_i (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩) (fun _ _ => rfl) (fun _ _ => rfl) rfl,
        h GatherFactor.im U6.l1 Wide.i_a Wide.i_b Wide.i_c Wide.i_d Wide.i_e Wide.i_f Wide.i_g Wide.i_h Wide.i_i (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩) (fun _ _ => rfl) (fun _ _ => rfl) rfl,
        h GatherFactor.mix U6.lm Wide.m_a Wide.m_b Wide.m_c Wide.m_d Wide.m_e Wide.m_f Wide.m_g Wide.m_h Wide.m_i (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩) (fun _ _ => rfl) (fun _ _ => rfl) rfl,
        h GatherFactor.reversedRe U6.h0 Wide.rr_a Wide.rr_b Wide.rr_c Wide.rr_d Wide.rr_e Wide.rr_f Wide.rr_g Wide.rr_h Wide.rr_i (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩) (fun _ _ => rfl) (fun _ _ => rfl) rfl,
        h GatherFactor.reversedIm U6.h1 Wide.ri_a Wide.ri_b Wide.ri_c Wide.ri_d Wide.ri_e Wide.ri_f Wide.ri_g Wide.ri_h Wide.ri_i (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩) (fun _ _ => rfl) (fun _ _ => rfl) rfl,
        h GatherFactor.reversedMix U6.hm Wide.rm_a Wide.rm_b Wide.rm_c Wide.rm_d Wide.rm_e Wide.rm_f Wide.rm_g Wide.rm_h Wide.rm_i (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩) (fun _ _ => rfl) (fun _ _ => rfl) rfl,dotGFArr_eq]
    simp only [Nat.zero_add,sumU]
    rfl
  · rw [dite_eq_right (by simpa [prepare] using bound)]
end Trial.Entry.Kernel
end
namespace Trial.Entry.Capture
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast
open Packed674 Packed674.Columns14.Internal Packed674.Unified.Terminal
open Packed674.Unified.Terminal.Grid Tables
namespace Sponge
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
structure Groups where
  digit : Nat → FE2
  page : Nat → FE2
  digits : Array GatherFactor
  pages : Array GatherFactor
  middle : Nat → FE2
  middleDigits : Array GatherFactor
structure View where
  d0 : FE2
  d1 : FE2
  low : Nat → FE2
  high : Nat → FE2
  mirror : Array GatherFactor
  tiles : Array GatherFactor
  streamLow : Array GatherFactor
  streamHigh : Array GatherFactor
  input : Groups
  stateLow : List FE2
  stateTop : Nat → FE2
  stateCore : Nat → FE2
  laneCore : Kernel.Columns
def cache (n : Nat) (f : Nat → FE2) : Built (Nat → FE2) :=
  let a := Array.ofFn fun i : Fin n => f i.val
  ⟨fun i => if h : i < n then a[i]'(by simpa [a] using h) else f i⟩
def table (p : List FE2) : Built (Nat → FE2) :=
  if p.length ≤ 8 then
    let a := eqKernelAFB p
    let n := 2^p.length
    ⟨fun i => a.getD (i%n) 0⟩
  else ⟨eqAtFB p⟩
@[noinline] def highPages (f : Nat → FE2) : Built (Nat → FE2) :=
  let a := Array.ofFn fun i : Fin 1054 => f (1250+i.val)
  have ha : a.size = 1054 := by simp [a]
  ⟨fun j => if h : 1250 ≤ j ∧ j < 2304 then a[j-1250]'(by omega)
    else f j⟩
@[noinline] def fillHigh (pairs : Built (Nat → FE2)) (poly : Array FE2) :=
  highPages (fun j =>
    m2B (pairs.read (2*(j/194)+j%2)) (poly.getD (j%194/2) 0))
@[noinline] def highTable (col top : Nat → FE2) (poly : Array FE2) :=
  fillHigh (cache 24 fun i => m2B (col (i/2)) (top (i%2))) poly
@[noinline] def fillGroups (lo mid : Built (Nat → FE2)) (high : Nat → FE2)
    (base count : Nat) : Groups :=
  let a := lo.read
  let b := mid.read
  let f := fun j => m2B (b (j%16)) (high (j/16))
  ⟨a,f,prepareGather 16 a,prepareGather count (fun j => f (base+j)),b,prepareGather 16 b⟩
@[noinline] def groups (x : List FE2) (high : Nat → FE2) (base count : Nat) : Groups :=
  fillGroups (table (x.take 4)) (table (x.drop 4)) high base count
def coreAt (col : Nat → FE2) (poly : Array FE2) (j : Nat) :=
  m2B (col (j/97)) (poly.getD (j%97) 0)
def laneIndex (i : Nat) := 5*(25*(i%30/5)+i/30)+i%5
def make (eq : Equation) (t : Nat) : View :=
  let z := FaceTwist.applyTwist t
  let ws := eq.alphas.toList.map z
  let d := z dualCoordinates.1
  let low := (table (z dualCoordinates.2.1 :: (ws.drop 4).take 7)).read
  let col := (table (ws.take 4)).read
  let top := (table (ws.drop 11)).read
  let poly := eq.poly.map z
  let high := (highTable col top poly).read
  ⟨1+d,d,low,high,prepareGather 512 low,prepareGather 250 (fun i => high (1250+i)),
   prepareGather (17*11) (fun j => low (234+17*(245+j%11)+j/11)),
   prepareGather (18*8) (fun j => high (2103+j/8+17*(j%8))),
   groups (z dualCoordinates.2.1 :: (ws.drop 4).take 7) high 35865 480,
   z dualCoordinates.2.1 :: (ws.drop 4).take 7,top,coreAt col poly,
   Kernel.columns (prepareGather 750 (fun j => coreAt col poly (laneIndex j)))⟩
def tailWeight (digit page : Nat → FE2) : FE2 :=
  let pages := sumRangeFE2 4 (fun j => page (10+j))
  let full := sumRangeFE2 256 digit
  let half := sumRangeFE2 128 digit
  m2B pages full + m2B (page 14) half
structure Row where
  digit : Nat → FE2
  page : Nat → FE2
  digits : Array GatherFactor
  pages : Array GatherFactor
  col : LaneRow
  input : Groups
  statePoint : List FE2
  padding : FE2
def row (x : List FE2) (col : LaneRow) : Row :=
  let digit := (table (x.take 8)).read
  let page := (table (x.drop 8)).read
  ⟨digit,page,prepareGather 256 digit,prepareGather 16 page,col,groups (x.take 8) page 128 27,x,tailWeight digit page⟩
def tail (r : Row) : FE2 := tailWeight r.digit r.page
@[noinline] def fillStateWeights (v : View) (r : Row) (lo : FE2)
    (bit rest : Built (Nat → FE2)) : Built (Nat → FE2) :=
  let s := m2B lo (m2B (bit.read 0) (v.stateTop 0) + m2B (bit.read 1) (v.stateTop 1))
  let pad := m2B (m2B r.padding (v.low 255)) (v.stateTop 1)
  ⟨fun i => let x := m2B s (rest.read i); if i = 4 then x + pad else x⟩
@[noinline] def stateWeightsBuilt (v : View) (r : Row) : Built (Nat → FE2) :=
  let lo := digitPair 8 (r.statePoint.take 8) v.stateLow
  let pages := r.statePoint.drop 8
  fillStateWeights v r lo (table (pages.take 1)) (table (pages.drop 1))
def stateWeights (v : View) (r : Row) := (stateWeightsBuilt v r).read
def state (v : View) (r : Row) : Built (Nat → FE2) :=
  let a := prepareGather 5 (stateWeights v r)
  ⟨fun l => dotGFArr a (prepareGather 750 v.stateCore) 0 (5*l) 5⟩
@[noinline] def laneReader (a b : Kernel.Columns) (n : Nat) : Built (Nat → FE2) :=
  ⟨fun l => Kernel.dot a b (30*l) n⟩
@[noinline] def laneState (v : View) (r : Row) (top : Bool) : Built (Nat → FE2) :=
  let start := if top then 0 else 1
  let n := 5*(6-start)
  let w := (cache 5 (stateWeightsBuilt v r).read).read
  let a := prepareGather n fun i => m2B (r.col.seg.getD (i/5+start) 0) (w (i%5))
  laneReader (Kernel.columns a) v.laneCore n
def priorDigit (full : Nat → FE2) (last sig : FE2) (i : Nat) :=
  if i < 7 then full i else if i = 7 then last else if i = 9 then sig else 0
@[noinline] def priorTiles (v : View) (r : Row) : Built (Nat → FE2) :=
  let a := (Carry.pair 8 (r.statePoint.take 8) v.stateLow).2
  let prefix245 := a - dotGFArr r.digits v.mirror 246 245 10
  let b := m2B (r.digit 0) (v.low 255)
  let full := fun j => m2B a (r.page j) + m2B b (r.page (j+1))
  let last := m2B (r.page 7) prefix245
  let sig := m2B (r.page 9) (dotGFArr r.digits v.mirror 134 133 31)
  ⟨priorDigit full last sig⟩
def previous (v : View) (r : Row) : Built (Nat → FE2) :=
  let weights := prepareGather 10 (priorTiles v r).read
  ⟨fun l => dotGFArr weights v.tiles 0 (10*l) 10⟩
def shifted (v : View) (r : Row) (src dst len : Nat) : FE2 :=
  let lo := dst%256
  let hi := dst/256
  let stop := min len (256-lo)
  let a := m2B (v.high hi) (dotGFArr r.digits v.mirror (src%256) lo stop)
  let b := if stop = len then 0 else
    m2B (v.high (hi+1)) (dotGFArr r.digits v.mirror (src%256+stop) (lo+stop) (len-stop))
  m2B (r.page (src/256)) (a+b)
def aligned (u v : Groups) (d : Nat) : FE2 :=
  let lo := d%16
  let hi := d/16-35865
  let a := dotGFArr u.digits v.digits 0 lo (16-lo)
  let b := dotGFArr u.digits v.digits (16-lo) 0 lo
  m2B a (dotGFArr u.pages v.pages 0 hi 27) +
    m2B b (dotGFArr u.pages v.pages 0 (hi+1) 27)
abbrev PageSums := FE2 × FE2 × FE2
def pageSums (u v : Groups) (lo : Nat) : PageSums :=
  let n := 16-lo
  let m := min 16 (27-n)
  (dotGFArr u.pages v.middleDigits 0 lo n,
   dotGFArr u.pages v.middleDigits n 0 m,
   dotGFArr u.pages v.middleDigits (n+m) 0 (27-(n+m)))
@[noinline] def pageBank (u v : Groups) :=
  Array.ofFn fun i : Fin 16 => pageSums u v i.val
@[noinline] def pageRead (bank : Array PageSums) (high : Nat → FE2) (j : Nat) :=
  let w := bank.getD (j%16) (0,0,0)
  let a := m2B w.1 (high (j/16)) + m2B w.2.1 (high (j/16+1))
  if j%16 ≤ 5 then a else a + m2B w.2.2 (high (j/16+2))
def alignedFast (u v : Groups) (high : Nat → FE2) (d : Nat) :=
  let lo := d%16
  let hi := d/16
  let bank := pageBank u v
  let a := dotGFArr u.digits v.digits 0 lo (16-lo)
  let b := dotGFArr u.digits v.digits (16-lo) 0 lo
  m2B a (pageRead bank high hi) + m2B b (pageRead bank high (hi+1))
def inputX (v : View) (r : Row) (l : Nat) : FE2 :=
  let base := 573842+450*l
  shifted v r 2038 base 10 + alignedFast r.input v.input v.high (base+10) +
    shifted v r 2480 (base+442) 7
def digitSplit (u v : Groups) (lo : Nat) : FE2 × FE2 :=
  (dotGFArr u.digits v.digits 0 lo (16-lo),
   dotGFArr u.digits v.digits (16-lo) 0 lo)
@[noinline] def splits (u v : Groups) :=
  Array.ofFn fun i : Fin 8 => digitSplit u v (2*i.val)
@[noinline] def inputWith (v : View) (r : Row) (s : Array (FE2 × FE2))
    (bank : Array PageSums) (l : Nat) :=
  let base := 573842+450*l
  let d := base+10
  let lo := d%16
  let hi := d/16
  let ab := s.getD (lo/2) (0,0)
  let a := m2B ab.1 (pageRead bank v.high hi)
  let mid := if lo = 0 then a else
    a + m2B ab.2 (pageRead bank v.high (hi+1))
  shifted v r 2038 base 10 + mid + shifted v r 2480 (base+442) 7
theorem inputWith_eq (v : View) (r : Row) :
    inputWith v r (splits r.input v.input) (pageBank r.input v.input) = inputX v r := by
  funext l
  have he : 2*((573842+450*l+10)%16/2) = (573842+450*l+10)%16 := by omega
  have hb : (573842+450*l+10)%16/2 < 8 := by omega
  simp only [inputWith,splits,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,
    dite_eq_left hb,Option.getD_some,he,digitSplit,inputX,alignedFast]
  split
  · next h =>
      have hz (x y : Array GatherFactor) : dotGFArr x y 16 0 0 = 0 := by
        rw [dotGFArr_eq,sumU_eq]; simp
      simp only [h,Nat.sub_zero,hz,m2B_mul,zero_mul,add_zero]
  · rfl
@[noinline] def windows16 (u : Nat → FE2) (d : Array GatherFactor)
    (w : Nat → FE2) : Built (Nat → FE2) :=
  let a := prepareGather 48 fun i => m2B (u (i%16)) (w (i%16+(2-i/16)))
  ⟨fun l => dotGFArr a d (32-l) 0 16⟩
@[noinline] def cacheMiddle (inner : Built (Nat → FE2)) :=
  cache 18 fun i => inner.read (14+i)
@[noinline] def finishMessage (v : View) (r : Row)
    (outer : Built (Nat → FE2)) : Built (Nat → FE2) :=
  let tailScale := m2B (r.page 7) (v.high (2103+17+17*7))
  ⟨fun l =>
    let off := if l < 14 then 246 else 245
    outer.read (10+l) - m2B tailScale
      (dotGFArr r.digits v.streamLow off (11*l+(off-245)) (256-off))⟩
def message (v : View) (r : Row) : Built (Nat → FE2) :=
  let w := (cache 18 (fun q => dotGFArr r.pages v.streamHigh 0 (8*q) 8)).read
  let inner := windows16 r.input.middle v.input.middleDigits w
  let mid := cacheMiddle inner
  let outer := windows16 r.input.digit v.input.digits mid.read
  finishMessage v r outer
@[noinline] def mixWindows (x : FE2) (n step : Nat) (a : Built (Nat → FE2)) :=
  cache n fun j =>
    let b := a.read j
    b + m2B x (b + a.read (j+step))
def foldWindows (f : Nat → FE2) : List FE2 → Nat → Nat → Built (Nat → FE2)
  | [], n, _ => cache n f
  | x :: xs, n, step =>
    mixWindows x n step (foldWindows f xs (n+step) (2*step))
def windowLoop (x : @& FE2) (a : @& Array FE2) (n step : Nat) (stop i j : USize)
    (hn : stop.toNat = n) (ha : a.size = n+step) (hs : a.size < 1073741824)
    (hi : i.toNat ≤ n) (hj : j.toNat = i.toNat+step)
    (out : Array FE2) (ho : out.size = i.toNat) : { arr : Array FE2 // arr.size = n } :=
  if lt : i < stop then
    have hl : i.toNat < stop.toNat := lt
    have il := usize_toNat_add_one i (by omega)
    have jl := usize_toNat_add_one j (by omega)
    let b := a.uget i (by omega)
    let c := a.uget j (by omega)
    windowLoop x a n step stop (i+1) (j+1) hn ha hs (by omega) (by omega)
      (out.push (b + m2B x (b+c))) (by rw [Array.size_push]; omega)
  else
    have hl : stop.toNat ≤ i.toNat := le_of_not_gt lt
    ⟨out, by omega⟩
termination_by n-i.toNat
decreasing_by omega
def windowStep (x : FE2) (n step : Nat) (a : { a : Array FE2 // a.size = n+step }) :
    { arr : Array FE2 // arr.size = n } :=
  if hs : a.val.size < 1073741824 then
    have ha := a.property
    have hn := usize_toNat_ofNat_lt n (by omega)
    have ht := usize_toNat_ofNat_lt step (by omega)
    windowLoop x a.val n step (USize.ofNat n) 0 (USize.ofNat step) hn ha hs
      (by simp) (by simpa using ht) (Array.mkEmpty n) (by simp)
  else
    ⟨Array.ofFn (fun j : Fin n =>
      let b := a.val[j.val]'(by rw [a.property]; omega)
      b + m2B x (b + a.val[j.val+step]'(by rw [a.property]; omega))), by simp⟩
def compactWindows (f : Nat → FE2) : List FE2 → (n : Nat) → Nat →
    { a : Array FE2 // a.size = n }
  | [], n, _ => ⟨Array.ofFn fun i : Fin n => f i.val, by simp⟩
  | x :: xs, n, step =>
    let a := compactWindows f xs (n+step) (2*step)
    windowStep x n step a
@[noinline] def windowReader (n : Nat) (a : { a : Array FE2 // a.size = n })
    (f : Nat → FE2) (p : List FE2) (step : Nat) : Built (Nat → FE2) :=
  ⟨fun i => if h : i < n then a.val[i]'(by rw [a.property]; exact h)
    else (foldWindows f p n step).read i⟩
def fastWindows (f : Nat → FE2) (p : List FE2) (n step : Nat) :=
  windowReader n (compactWindows f p n step) f p step
@[noinline] def readWindow (base : Nat) (a : Built (Nat → FE2)) : Built (Nat → FE2) :=
  ⟨fun l => a.read (32-l-base)⟩
@[noinline] def digitWindows (u : Nat → FE2) (p : List FE2) (w : Nat → FE2)
    (base count : Nat) : Built (Nat → FE2) :=
  let a := fastWindows (fun i =>
    let j := base+i
    m2B (u (j%16)) (w (j%16+(2-j/16)))) p count 1
  readWindow base a
@[noinline] def middleWindow (a : Built (Nat → FE2)) : Built (Nat → FE2) :=
  ⟨fun i => a.read (14+i)⟩
def messageFast (v : View) (r : Row) : Built (Nat → FE2) :=
  let w := (cache 18 (fun q => dotGFArr r.pages v.streamHigh 0 (8*q) 8)).read
  let inner := digitWindows r.input.middle (v.stateLow.drop 4) w 0 19
  let outer := digitWindows r.input.digit (v.stateLow.take 4) (middleWindow inner).read 6 17
  finishMessage v r outer
def parent (v : View) (r : Row) (w : Array (FE2 × FE2)) : FE2 :=
  let factor := m2B (r.col.seg.getD 0 0) (m2B (r.page 9) (r.digit 183))
  m2B factor (sumRangeFE2 8 fun j =>
    let pair := w.getD j (0,0)
    let weight := m2B pair.1 v.d0 + m2B pair.2 v.d1
    m2B weight (m2B (v.low (181+j/4)) (v.high (1259+10*(j%4)))))
@[inline] def laneMul (a b : FE2) :=
  if a.im = 0 then (m2UK a.re.val b).fin else m2B a b
theorem laneMul_eq (a b : FE2) : laneMul a b = m2B a b := by
  unfold laneMul
  split
  · next h =>
      rw [fin_m2UK_eq,m2B_mul]
      rcases a with ⟨ar,ai⟩
      change ai = 0 at h
      subst ai
      rfl
  · rfl
def laneCoefficient (v : View) (x y : FE2) := x + laneMul v.d1 (x+y)
@[noinline] def laneSum (v : View) (r : Row) (top : Bool)
    (st prev msg : Nat → FE2) : FE2 :=
  sumRangeFE2 25 fun l =>
    let c := laneCoefficient v (r.col.left.getD l 0) (r.col.right.getD l 0)
    let states := st l
    let carry := if top then 0 else
      m2B (r.col.seg.getD 0 0) (prev l + if l < 17 then msg l + inputX v r l else 0)
    m2B c (states+carry)
@[noinline] def laneSumUsing (v : View) (r : Row) (top : Bool)
    (st prev msg : Nat → FE2) (s : Array (FE2 × FE2)) (bank : Array PageSums) : FE2 :=
  sumRangeFE2 25 fun l =>
    let c := laneCoefficient v (r.col.left.getD l 0) (r.col.right.getD l 0)
    let states := st l
    let carry := if top then 0 else
      m2B (r.col.seg.getD 0 0) (prev l + if l < 17 then msg l + inputWith v r s bank l else 0)
    m2B c (states+carry)
def layer (v : View) (r : Row) (top : Bool) : FE2 :=
  let st := (laneState v r top).read
  if top then laneSumUsing v r true st (fun _ => 0) (fun _ => 0) #[] #[]
  else laneSumUsing v r false st (previous v r).read (messageFast v r).read
    (splits r.input v.input) (pageBank r.input v.input)
theorem layer_spec (v : View) (r : Row) (top : Bool) :
    layer v r top = laneSum v r top (laneState v r top).read
      (if top then (fun _ => 0) else (previous v r).read)
      (if top then (fun _ => 0) else (messageFast v r).read) := by
  cases top <;> simp only [layer,laneSumUsing,laneSum,inputWith_eq,Bool.false_eq_true,↓reduceIte]
structure EndpointPair where
  bottom : Row
  top : Row
  mu : FE2
  scale : FE2
  parentWeights : Array (FE2 × FE2)
def upperPadding (x : List FE2) :=
  let p := x.take 8
  let page := (table (x.drop 8)).read
  if p.length = 8 then
    sumRangeFE2 4 (fun j => page (10+j)) + m2B (page 14) (eqAtFB (p.drop 7) 0)
  else tailWeight (table p).read page
def upperRow (x : List FE2) (col : LaneRow) : Row :=
  ⟨default,default,#[],#[],col,⟨default,default,#[],#[],default,#[]⟩,x,upperPadding x⟩
def lowerRow (x : List FE2) (col : LaneRow) : Row :=
  let digit := (table (x.take 8)).read
  let page := (table (x.drop 8)).read
  let pad := if (x.take 8).length = 8 then
    sumRangeFE2 4 (fun j => page (10+j)) + m2B (page 14) (eqAtFB ((x.take 8).drop 7) 0)
    else tailWeight digit page
  ⟨digit,page,prepareGather 256 digit,prepareGather 16 page,col,groups (x.take 8) page 128 27,x,pad⟩
def endpointsWith (upper : List FE2 → LaneRow → Row) (r : Result)
    (lower : List FE2 → LaneRow → Row := row) : Built (Nat → EndpointPair) :=
  let sp := r.core.sp
  let cols := lookupBank (fastRows sp)
  let bottom := powerRows (sp.1.point.take 12).toArray
  let top := powerRows (sp.2.point.take 12).toArray
  let ms := powerRows #[r.core.μ]
  let ps := powerRows (sp.1.weights.extract 8 520)
  let rows : Array EndpointPair := Array.ofFn fun k : Fin 32 =>
    let p := ps.getD k.val #[]
    let pairs := Array.ofFn fun i : Fin 8 => RowSpeed.lane p (64*i.val)
    ⟨lower (bottom.getD k.val #[]).toList (cols k).1,
      upper (top.getD k.val #[]).toList (cols k).2,
      (ms.getD k.val #[]).getD 0 0,r.core.state.weights k,pairs⟩
  ⟨fun k => rows[k%32]'(by simp [rows]; omega)⟩
def joinedEndpoints (r : Result) : Built (Nat → EndpointPair) :=
  let sp := r.core.sp
  let cols := RowSpeed.parentRows sp.1
  let upper := RowSpeed.upperRows sp.2
  let bottom := powerRows (sp.1.point.take 12).toArray
  let top := powerRows (sp.2.point.take 12).toArray
  let ms := powerRows #[r.core.μ]
  let rows : Array EndpointPair := Array.ofFn fun k : Fin 32 =>
    let pair := cols.getD k.val default
    ⟨lowerRow (bottom.getD k.val #[]).toList pair.1,
      upperRow (top.getD k.val #[]).toList (upper.getD k.val default),
      (ms.getD k.val #[]).getD 0 0,r.core.state.weights k,pair.2⟩
  ⟨fun k => rows[k%32]'(by simp [rows]; omega)⟩
theorem joinedEndpoints_eq (r : Result) :
    joinedEndpoints r = endpointsWith upperRow r lowerRow := by
  simp only [joinedEndpoints,endpointsWith,RowSpeed.parentRows_eq,lookupBank,fastRows,RowSpeed.upperRows]
def endpoints := endpointsWith row
def part (v : View) (e : EndpointPair) : FE2 :=
  m2B e.scale (layer v e.bottom false + parent v e.bottom e.parentWeights +
    m2B e.mu (layer v e.top true))
def pageSource (u : Groups) (i : Nat) :=
  if 15 ≤ i ∧ i < 42 then
    let v := u.pages.getD (i-15) gf0
    (⟨⟨v.re⟩,⟨v.im⟩⟩ : FE2)
  else 0
@[noinline] def collectPages (a : Built (Nat → FE2)) : Array PageSums :=
  Array.ofFn fun i : Fin 16 =>
    (a.read (15-i.val), a.read (31-i.val), if i.val ≤ 5 then 0 else a.read (47-i.val))
def windowBank (u : Groups) (p : List FE2) :=
  collectPages (fastWindows (pageSource u) p 42 1)
def windowPart (v : View) (e : EndpointPair) : FE2 :=
  let r := e.bottom
  let bot := laneSumUsing v r false (laneState v r false).read
    (previous v r).read (messageFast v r).read (splits r.input v.input)
    (windowBank r.input (v.stateLow.drop 4))
  m2B e.scale (bot + parent v r e.parentWeights + m2B e.mu (layer v e.top true))
def lowPairs (v : View) := prepareGather 128 (table v.stateLow.tail).read
def pairWeight (r : Row) (i : Nat) := r.digit (2*i) + r.digit (2*i+1)
structure Edges where
  head : Array GatherFactor
  tail : Array GatherFactor
@[noinline] def edges (v : View) (r : Row) : Edges :=
  let y := v.stateLow.headD 0
  let c := 1 + r.statePoint.headD 0 + y
  let a := m2B (r.page 7) c
  let b := m2B (r.page 9) c
  let last := m2B (m2B (r.page 9) (r.digit 182)) (1+y)
  ⟨prepareGather 5 (fun i => m2B a (pairWeight r (123+i))),
   prepareGather 4 (fun i => if i < 3 then m2B b (pairWeight r (88+i)) else last)⟩
def firstEdge (v : View) (e : Edges) (d : Array GatherFactor) (base : Nat) :=
  m2B (v.high (base/256)) (dotGFArr e.head d 0 (base%256/2) 5)
def lastEdge (v : View) (e : Edges) (d : Array GatherFactor) (base : Nat) :=
  m2B (v.high (base/256)) (dotGFArr e.tail d 0 (base%256/2) 4)
@[noinline] def edgeInput (v : View) (r : Row) (d : Array GatherFactor) (e : Edges)
    (s : Array (FE2 × FE2)) (bank : Array PageSums) (l : Nat) :=
  if r.statePoint.isEmpty || 17 ≤ l then inputWith v r s bank l else
    let base := 573842+450*l
    let lo := (base+10)%16
    let hi := (base+10)/16
    let ab := s.getD (lo/2) (0,0)
    let a := m2B ab.1 (pageRead bank v.high hi)
    let mid := if lo = 0 then a else a + m2B ab.2 (pageRead bank v.high (hi+1))
    firstEdge v e d base + mid + lastEdge v e d (base+442)
@[noinline] def edgeSum (v : View) (r : Row) (st prev msg inp : Nat → FE2) :=
  sumRangeFE2 25 fun l =>
    let c := laneCoefficient v (r.col.left.getD l 0) (r.col.right.getD l 0)
    let carry := m2B (r.col.seg.getD 0 0) (prev l + if l < 17 then msg l + inp l else 0)
    m2B c (st l + carry)
def priorPair (v : View) (f : Nat → FE2) (i : Nat) :=
  m2B (f (2*i)) (v.stateTop 0) + m2B (f (2*i+1)) (v.stateTop 1)
@[noinline] def bottomState (v : View) (r : Row) : Built (Nat → FE2) :=
  let w := (cache 5 (stateWeightsBuilt v r).read).read
  let f := (priorTiles v r).read
  let a := prepareGather 30 fun i =>
    if i < 25 then m2B (r.col.seg.getD (i/5+1) 0) (w (i%5))
    else m2B (r.col.seg.getD 0 0) (priorPair v f (i-25))
  laneReader (Kernel.columns a) v.laneCore 30
@[noinline] def bottomSum (v : View) (r : Row) (st msg inp : Nat → FE2) :=
  sumRangeFE2 25 fun l =>
    let c := laneCoefficient v (r.col.left.getD l 0) (r.col.right.getD l 0)
    let carry := if l < 17 then m2B (r.col.seg.getD 0 0) (msg l + inp l) else 0
    m2B c (st l + carry)
@[noinline] def parentPositions (v : View) :=
  cache 8 fun j => m2B (v.low (181+j/4)) (v.high (1259+10*(j%4)))
def parentAt (v : View) (pos : Built (Nat → FE2)) (r : Row) (w : Array (FE2 × FE2)) : FE2 :=
  let factor := m2B (r.col.seg.getD 0 0) (m2B (r.page 9) (r.digit 183))
  m2B factor (sumRangeFE2 8 fun j =>
    let pair := w.getD j (0,0)
    m2B (laneCoefficient v pair.1 pair.2) (pos.read j))
def edgePart (v : View) (pos : Built (Nat → FE2)) (d : Array GatherFactor) (e : EndpointPair) : FE2 :=
  let r := e.bottom
  let inp := edgeInput v r d (edges v r) (splits r.input v.input) (windowBank r.input (v.stateLow.drop 4))
  let bot := bottomSum v r (bottomState v r).read (messageFast v r).read inp
  m2B e.scale (bot + parentAt v pos r e.parentWeights + m2B e.mu (layer v e.top true))
end Sponge
def sponge : Project := fun r eq =>
  let es := (Sponge.endpoints r).read
  BEEP.sumFour (fun t =>
    let v := Sponge.make eq t
    FaceTwist.applyTwist ((4-t)%4) (sumRangeFE2 32 fun k => Sponge.part v (es k)))
    eq.lambda dualCoordinates.2.2
end Trial.Entry.Capture
end
section
namespace Trial.Entry.Capture
open RecursionFast Lvm Packed674
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
def physicalTerms (r : Result) : List Bridge.Term :=
  typedTerms r.core.wire.ry ++ planeTerms r ++ (linkTerms r.link r.rho).toList
open LeanVM.Parameters Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast Finset
open Packed674.Columns14.Internal Packed674.Unified.Terminal.Grid Tables
namespace Tile
structure Split where
  digit : Nat → FE2
  page : Nat → FE2
def splitPoint (bits : Nat) (x : List FE2) : Split :=
  ⟨(Bridge.lookup (x.take bits)).read, (Bridge.lookup (x.drop bits)).read⟩
def rect (u v : Split) (ug vg : Array GatherFactor) (w d pages : Nat) : FE2 :=
  let off := d%w
  let cut := w-off
  let a := dotGFArr ug vg 0 off cut
  let b := dotGFArr ug vg cut 0 off
  sumRangeFE2 pages fun i =>
    m2B (u.page i) (m2B a (v.page (d/w+i)) + m2B b (v.page (d/w+i+1)))
def atIndex (u : Split) (w i : Nat) := m2B (u.digit (i%w)) (u.page (i/w))
def scalarRow (u : Split) : Sponge.Row :=
  ⟨u.digit,u.page,prepareGather 256 u.digit,#[],default,⟨u.digit,u.page,#[],#[],u.digit,#[]⟩,[],0⟩
def segment (u : Sponge.Row) (v : Sponge.View) (s d n : Nat) : FE2 :=
  let lead := min n ((256-s%256)%256)
  let pages := (n-lead)/256
  let last := lead+pages*256
  Sponge.shifted v u s d lead +
    (if pages = 0 then 0 else
      rect ⟨u.digit,fun i => u.page ((s+lead)/256+i)⟩ ⟨v.low,v.high⟩
        u.digits v.mirror 256 (d+lead) pages) +
    Sponge.shifted v u (s+last) (d+last) (n-last)
def start (s : Span) := 2*((Bridge.rank (s.dst/2)).getD 0)+s.dst%2
def contiguous (s : Span) : Bool :=
  (List.range s.count).all fun j =>
    let n := start s+j
    let word := s.dst+j
    decide (n < 2*Bridge.live ∧ n%2 = word%2 ∧
      Bridge.route (word/2) = some (Bridge.slot (n/2)))
def regular := spans.all contiguous
def scalarGroups (x : List FE2) (u : Sponge.Row) :=
  Sponge.groups (x.take 8) u.page 0 0
def rebase (g : Sponge.Groups) (s : Nat) : Sponge.Groups :=
  let f := fun j => g.page ((s+4)/16+(j-128))
  {g with page := f, pages := prepareGather 27 (fun j => f (128+j))}
def shortSegment (u : Sponge.Row) (g : Sponge.Groups) (v : Sponge.View) (s d n : Nat) :=
  if n = 449 ∧ s%256 = 60 ∧ 573840 ≤ d+4 ∧ d+4 ≤ 581052 then
    Sponge.shifted v u s d 4 + Sponge.aligned (rebase g s) v.input (d+4) +
      Sponge.shifted v u (s+436) (d+436) 13
  else segment u v s d n
def scalars (u : Sponge.Row) (g : Sponge.Groups) (v : Sponge.View) : FE2 :=
  let c := m2B v.d0 invOnePlusGFE2 + m2B v.d1 (1+invOnePlusGFE2)
  m2B c (spans.map fun s => shortSegment u g v s.src (start s) s.count).sum
def rows (r : Result) : Array (FE2 × List FE2 × Split) :=
  let ry := r.core.wire.ry
  let points := powerRows (ry.take 14).toArray
  let hi := powerRows (Array.ofFn fun i : Fin 13 => eqAtFB (ry.drop 14) (32+i.val))
  let mu := r.core.μ
  Array.ofFn fun k : Fin 32 =>
    let scale := r.core.state.weights k * invFrobFE2 k.val (mu*mu)
    let x := (points.getD k.val #[]).toList
    (m2B scale (planeWeight (hi.getD k.val #[])),
     x,splitPoint 6 (x.drop 3))
def planeRect (ug vg up vp : Array GatherFactor) : FE2 :=
  let off := 145373%64
  let cut := 64-off
  m2B (dotGFArr ug vg 0 off cut) (dotGFArr up vp 0 0 32) +
  m2B (dotGFArr ug vg cut 0 off) (dotGFArr up vp 0 1 32)
abbrev PlaneGather := Array GatherFactor × Array GatherFactor
def planeDigits (r : Array (FE2 × List FE2 × Split)) : Built (Fin 32 → PlaneGather) :=
  let gs := Array.ofFn fun k : Fin 32 =>
    let src := (r.getD k.val (0,[],⟨fun _ => 0,fun _ => 0⟩)).2.2
    (prepareGather 64 src.digit,prepareGather 32 src.page)
  ⟨fun k => gs[k.val]'(by simp [gs])⟩
def bitPlanes (r : Array (FE2 × List FE2 × Split)) (digits : Fin 32 → PlaneGather) (v : Sponge.View) : FE2 :=
  let x := v.d1 :: v.stateLow
  let dst : Split := ⟨(Sponge.table (x.drop 3)).read,v.high⟩
  let vg := prepareGather 64 dst.digit
  let vp := prepareGather 33 fun i => dst.page (145373/64+i)
  ∑ k : Fin 32,
    let a := r.getD k.val (0,[],⟨fun _ => 0,fun _ => 0⟩)
    m2B (m2B a.1 (digitPair 3 a.2.1 x)) (planeRect (digits k).1 vg (digits k).2 vp)
def linkBank (v : Sponge.View) (n : Nat) : FE2 :=
  match Bridge.rank (n/4) with
  | none => 0
  | some i =>
    let j := 2*i+n/2%2
    m2B (if n%2 = 0 then v.d0 else v.d1) (m2B (v.low j) (v.high (j/256)))
open Lvm6.Balanced
abbrev PairBatch := Array (Nat × FE2)
abbrev PairFrame := PairBatch × FE2 × FE2
def pairColumns (l : Link) (b : Columns14.Internal.Block) (d : FE2) :=
  (List.range' b.offset [b.offset:b.offset+b.width].size).foldl (fun (s : FE2 × Array FE2) j =>
    let u := l.point.getD j 0
    let w := if j < 15 then some (l.weights.getD j 0)
             else if 23 ≤ j ∧ j < 38 then some (l.weights.getD (j-8) 0) else none
    let c := (1+u)*w.getD 1
    let a := match w with | some t => t+u | none => (1:FE2)
    (s.1*c,s.2.map (· * c) ++ s.2.map (· * a))) (d,#[1])
def packPairs (b : Columns14.Internal.Block) (cs : Array FE2) (scale : FE2)
    (ts : PairBatch) (ms : List Nat) :=
  ms.foldl (fun t m => t.push (moved76 b.addr[m]!,m2B scale cs[m]!)) ts
def packStep (l : Link) (rho : FE2) (s : PairFrame) (b : Columns14.Internal.Block) : PairFrame :=
  let v := pairColumns l b s.2.1
  let scale := s.2.2*rho
  (packPairs b v.2 scale s.1 (List.range' 1 [1:b.addr.size].size),v.1,scale)
def packFinish (rho : FE2) (s : Array Bridge.Term × FE2) (i : Nat) :=
  (emitWord s.1 (cell i 2487) (s.2*rho),s.2*rho)
def packLink (l : Link) (rho : FE2) :=
  let s := blocks.toList.foldl (packStep l rho) (#[],1,rho)
  (s.1.push (moved76 (accStart+88),rho*s.2.1),
    ((List.range' 0 [:4].size).foldl (packFinish rho) (#[],s.2.2)).1)
def wordWeight (v : Sponge.View) (a : Nat) :=
  match Bridge.rank (a/2) with
  | none => 0
  | some i =>
    let j := 2*i+a%2
    m2B (v.low j) (v.high (j/256))
def pairDigit (v : Sponge.View) (j : Nat) := v.low j + m2B yUnit (v.low (j+1))
def pairWeight (v : Sponge.View) (digits : Nat → FE2) (a : Nat) :=
  let j := a-9216
  if 393216 ≤ a ∧ a+1 < 547818 ∧ j%256 < 255 then
    m2B (digits (j%256)) (v.high (j/256))
  else wordWeight v a + m2B yUnit (wordWeight v (a+1))
def packedLinkValue (v : Sponge.View) (ts : PairBatch × Array Bridge.Term) :=
  let digits := (Sponge.cache 256 (pairDigit v)).read
  let scale := v.d0 + m2B (FE2.ofK FK.x) v.d1
  let sum := ts.1.foldl (fun acc t => acc + m2B t.2 (pairWeight v digits t.1)) 0
  m2B scale sum + Bridge.aggregate (linkBank v) ts.2.toList
def combined (r : Result) (eq : Equation) :=
  let ry := r.core.wire.ry
  if eq.alphas.size = 12 ∧ 9 ≤ ry.length ∧ regular = true then
    let es := (Sponge.joinedEndpoints r).read
    let u := scalarRow (splitPoint 8 ry)
    let g := scalarGroups ry u
    let rs := rows r
    let digits := (planeDigits rs).read
    let ts := packLink r.link r.rho
    BEEP.sumFour (fun k =>
      let v := Sponge.make eq k
      let d := Sponge.lowPairs v
      let pos := Sponge.parentPositions v
      FaceTwist.applyTwist ((4-k)%4) (sumRangeFE2 32 fun j => Sponge.edgePart v pos d (es j)) +
      FaceTwist.applyTwist ((4-k)%4) (scalars u g v + bitPlanes rs digits v + packedLinkValue v ts))
      eq.lambda dualCoordinates.2.2
  else sponge r eq + Bridge.fastProject eq (physicalTerms r)
end Tile
def projection : Project := fun r eq =>
  Tile.combined r eq
theorem project_append (eq : Equation) (xs ys : List Bridge.Term) :
    Bridge.project eq (xs ++ ys) = Bridge.project eq xs + Bridge.project eq ys := by
  have go (ts : List Bridge.Term) (s : FE2) :
      ts.foldl (fun u t => u + Bridge.coefficient eq t) s = s + Bridge.project eq ts := by
    induction ts generalizing s with
    | nil => simp [Bridge.project]
    | cons t ts ih =>
      unfold Bridge.project
      rw [List.foldl_cons,List.foldl_cons,ih,ih (0 + _),zero_add,add_assoc]
  rw [Bridge.project,List.foldl_append,go ys]
  rfl
def publicReader (matrix : Matrix) := Opening.reader (build matrix projection)
end Trial.Entry.Capture
end
section
namespace Trial.Entry.Capture
open LeanVM.Parameters Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm6.Balanced
open Lvm6.Tower32 Lvm6.Subfield32.Fast Finset Packed674 Packed674.BEEP
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Basis
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section
def linkValue (z : Idx → E2) (r : Result) :=
  ((linkTerms r.link r.rho).toList.map fun t =>
    t.2.toE2 * ofK2 (Bridge.unpack z t.1)).sum
def physicalValue (z : Idx → E2) (r : Result) :=
  (spans.map (spanValue z r.core.wire.ry)).sum +
    (∑ i ∈ range 16384, (∑ k : Fin 32, (planeFactor r k i).toE2) *
        ofK2 (Bridge.unpack z (planeStart+i))) + linkValue z r
theorem stack_append (z : Idx → E2) (xs ys : List Bridge.Term) :
    stackValue z (Bridge.placed (xs ++ ys)) =
      stackValue z (Bridge.placed xs) + stackValue z (Bridge.placed ys) := by
  rw [Bridge.stack_eq,Bridge.stack_eq,Bridge.stack_eq,List.map_append,List.sum_append]
theorem stack_physical (z : Idx → E2) (r : Result) :
    stackValue z (Bridge.placed (physicalTerms r)) = physicalValue z r := by
  rw [physicalTerms,stack_append,stack_append,stack_typed,stack_planes,Bridge.stack_eq]
  rfl
theorem batch (T : Tup E2 4) (r : Result) (target : E2) (v : ByteArray) (lambda : E2)
    (safe : (fun _ => lambda) ∉ mixLoss T (Bridge.placed (physicalTerms r)) target v)
    (h : firstBatch target v lambda =
      frontWeight (Bridge.placed (physicalTerms r)) lambda T) :
    target = physicalValue (Packed674.Machine.stackPacked T) r := by
  rw [← stack_physical,Bridge.stack_eq]
  exact Bridge.batch_sound T (physicalTerms r) target v lambda safe h
end
end Trial.Entry.Capture
end
section
namespace Trial.Entry.Capture
open LeanVM.Parameters Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm6.Balanced
open Lvm6.Tower32 Lvm6.Subfield32.Fast Finset Packed674 Packed674.BEEP
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
noncomputable section
def stack (z : Idx → E2) := unpackStack32 (Bridge.unpack z)
theorem decodedWord_eq (z : Idx → E2) (n : Nat) :
    decodedWord z n = invOnePlusG * ofK2 (stack z n) := by
  have b : 1 + invOnePlusG = invOnePlusG * ofK2 g := by
    rw [← betaE2_eq,← one_add_betaE2,← add_assoc,CharTwo.add_self_eq_zero,zero_add]
  rw [decodedWord,b,stack,unpackStack32]
  simp only [ofK2,map_add,map_mul,mul_add,mul_assoc]
def unscaled (z : Idx → E2) (p : List FE2) (s : Span) :=
  ∑ j ∈ range s.count,
    eqAtF (p.map FE2.toE2) (s.src+j) * ofK2 (stack z (s.dst+j))
theorem spanValue_eq (z : Idx → E2) (p : List FE2) (s : Span) :
    spanValue z p s = invOnePlusG * unscaled z p s := by
  rw [spanValue,← List.sum_toFinset _ List.nodup_range,List.toFinset_range,unscaled,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [decodedWord_eq,eqAtFB_eq,toE2_eqAtF]
  ac_rfl
theorem scalar_eq (z : Idx → E2) (p : List FE2) :
    stackValue z (Bridge.placed (typedTerms p)) =
      invOnePlusG * (spans.map (unscaled z p)).sum := by
  rw [stack_typed]
  suffices ∀ ss : List Span, (ss.map (spanValue z p)).sum =
      invOnePlusG * (ss.map (unscaled z p)).sum from this spans
  intro ss
  induction ss with
  | nil => simp
  | cons s ss ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,ih,spanValue_eq,mul_add]
theorem omitted_zero (z : Idx → E2) (i : Nat)
    (h : (154602 ≤ i ∧ i < 17*16384) ∨ (48*16384 ≤ i ∧ i < 53*16384)) :
    stack z (if i < 17*16384 then 393216+i else i-7*16384) = 0 := by
  let n := if i < 17*16384 then 393216+i else i-7*16384
  have hn : Bridge.route (n/2) = none := omitted_typed i h
  change stack z n = 0
  simp [stack,unpackStack32,Bridge.unpack,show 2*n/4=n/2 by omega,
    show (2*n+1)/4=n/2 by omega,hn]
end
end Trial.Entry.Capture
end
section
namespace Trial.Entry.Capture
open LeanVM.Parameters Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Ring32 Lvm6.Ring
open Lvm6.Balanced Packed674 Packed674.BEEP Packed674.Columns14.Internal
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
noncomputable section
def emitted (z : Idx → E2) (ts : Array Bridge.Term) :=
  (ts.toList.map fun t => t.2.toE2 * ofK2 (Bridge.unpack z t.1)).sum
theorem emit_word (z : Idx → E2) (ts : Array Bridge.Term) (n : Nat) (w : FE2) :
    emitted z (emitWord ts n w) = emitted z ts + w.toE2 * ofK2 (stack z n) := by
  simp only [emitted,emitWord,Array.toList_push,List.map_append,List.map_cons,List.map_nil,
    List.sum_append,List.sum_singleton,FE2.fe2_mul_eq,FE2.toE2_ofK,FK_x_toBF64,
    stack,unpackStack32,ofK2,map_add,map_mul,mul_add,mul_assoc,add_assoc]
  rfl
theorem emit_pair (z : Idx → E2) (ts : Array Bridge.Term) (n : Nat) (w : FE2) :
    emitted z (emitPair ts n w) =
      emitted z ts + w.toE2 * pairAt (stack z) n := by
  rw [emitPair,emit_word,emit_word,FE2.fe2_mul_eq,pairAt,mul_add,mul_assoc,add_assoc]
  rfl
theorem moved_pair (z : Idx → E2) (ts : Array Bridge.Term) (a : Nat) (w : FE2)
    (lo : accStart ≤ a) :
    emitted z (emitPair ts (moved76 a) w) =
      emitted z ts + w.toE2 * pairAt (stack z ∘ moved76) a := by
  have next : moved76 (a+1) = moved76 a + 1 := by unfold moved76; omega
  rw [emit_pair]
  simp only [pairAt,Compact.Matrix.embed,Function.comp_apply,next]
def oldLayout (z : Nat → K) (a : Nat) := z (base76 + (a - accStart))
theorem original_pair (z : Nat → K) (a : Nat) (lo : accStart ≤ a) :
    pairAt (oldLayout z) a = pairAt z (base76 + (a - accStart)) := by
  have next : base76 + (a + 1 - accStart) = base76 + (a - accStart) + 1 := by omega
  simp only [pairAt,Compact.Matrix.embed,oldLayout,next]
theorem original_products (z : Nat → K)
    (sat : ∀ r ∈ physical, satisfied z (DynamicMatrix.translate r)) :
    ∀ r ∈ physical, satisfied (oldLayout z) r := by
  intro r hr
  have insideRow := List.all_eq_true.mp physical_check.2 r hr
  simp [inside] at insideRow
  rw [satisfied,original_pair _ _ (by omega),original_pair _ _ (by omega),
    original_pair _ _ (by omega)]
  exact sat r hr
open Algebra in
theorem translated_group (z : Nat → K)
    (sat : ∀ r ∈ physical, satisfied z (DynamicMatrix.translate r))
    (b : Columns14.Internal.Block) (hb : b ∈ blocks.toList) (xs : List Coord) (hx : xs.length = b.width)
    (inputs : ∀ i, i < xs.length → pairAt (oldLayout z) (accStart+2*(b.offset+i)) =
      ((xs[i]?).getD (0,0,0)).2.2) :
    ((Algebra.coefficients xs).zipWith (· * ·)
      ((List.range b.addr.size).map (readCell (pairAt (oldLayout z)) b))).sum = groupEval xs := by
  apply read_group _ _ hb _ hx inputs
  intro i _ hi ne
  have prod := original_products z sat (rowOf b i) (physical_contains b hb i hi ne)
  exact prod
end
end Trial.Entry.Capture
end
section
namespace Trial.Entry.Capture
open LeanVM.Parameters Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Ring32 Lvm6.Ring
open Lvm6.Balanced Packed674 Packed674.BEEP Packed674.Columns14.Internal
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 30000
noncomputable section
open Packed674.Columns14.Internal
namespace LinkFold
abbrev B := Columns14.Internal.Block
abbrev Terms := Array Bridge.Term
abbrev Frame := Terms × FE2 × FE2
def columns (l : Link) (b : B) (d : FE2) :=
  (List.range' b.offset [b.offset:b.offset+b.width].size).foldl (fun (s : FE2 × Array FE2) j =>
    let u := l.point.getD j 0
    let w := if j < 15 then some (l.weights.getD j 0)
             else if 23 ≤ j ∧ j < 38 then some (l.weights.getD (j-8) 0) else none
    let c := (1+u)*w.getD 1
    let a := match w with | some t => t+u | none => (1:FE2)
    (s.1*c,s.2.map (· * c) ++ s.2.map (· * a))) (d,#[1])
def masks (b : B) := List.range' 1 [1:b.addr.size].size
def appendPairs (b : B) (cs : Array FE2) (scale : FE2) (ts : Terms) (ms : List Nat) :=
  ms.foldl (fun t m => emitPair t (moved76 b.addr[m]!) (scale*cs[m]!)) ts
def step (l : Link) (rho : FE2) (s : Frame) (b : B) : Frame :=
  let v := columns l b s.2.1
  (appendPairs b v.2 (s.2.2*rho) s.1 (masks b),v.1,s.2.2*rho)
def finish (rho : FE2) (s : Terms × FE2) (i : Nat) :=
  (emitWord s.1 (cell i 2487) (s.2*rho),s.2*rho)
def frame (l : Link) (rho : FE2) (bs : List B) := bs.foldl (step l rho) (#[],1,rho)
attribute [local irreducible] blocks
theorem normalize (l : Link) (rho : FE2) :
    linkTerms l rho =
      let s := frame l rho blocks.toList
      ((List.range' 0 [:4].size).foldl (finish rho)
        (emitPair s.1 (moved76 (accStart+88)) (rho*s.2.1),s.2.2)).1 := by
  simp only [linkTerms,← Array.forIn_toList,Std.Legacy.Range.forIn_eq_forIn_range',
    List.forIn_pure_yield_eq_foldl,pure_bind,Id.run_pure]
  rfl
variable (z : Idx → E2)
def payload (b : B) (cs : Array FE2) (m : Nat) :=
  cs[m]!.toE2 * pairAt (stack z) (moved76 b.addr[m]!)
theorem append_pairs (b : B) (cs : Array FE2) (scale : FE2) (ts : Terms) (ms : List Nat) :
    emitted z (appendPairs b cs scale ts ms) =
      emitted z ts + scale.toE2 * (ms.map (payload z b cs)).sum := by
  induction ms generalizing ts with
  | nil => simp [appendPairs]
  | cons m ms ih =>
    rw [show appendPairs b cs scale ts (m::ms) =
        appendPairs b cs scale (emitPair ts (moved76 b.addr[m]!) (scale*cs[m]!)) ms by rfl,
      ih,emit_pair,List.map_cons,List.sum_cons,FE2.fe2_mul_eq,mul_add,mul_assoc,add_assoc]
    rfl
end LinkFold
end
end Trial.Entry.Capture
end
end
section
namespace Trial.Entry.Public
open RecursionFast RecursionFast.WitnessSending Lvm Lvm.T Packed674
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
def reader (t : DynamicMatrix.Template) : Reader :=
  Capture.publicReader (DynamicMatrix.evaluate t)
def branches (t : DynamicMatrix.Template) : SProg :=
  dispatch true (reader t)
def verify (t : DynamicMatrix.Template) : SProg := Vwith (branches t)
theorem queries_le (t : DynamicMatrix.Template) (vk c : Digest) (pi : Proof)
    (H : ByteArray → Digest) :
    ((verify t vk c pi).queries H).length ≤ 16384 :=
  queries true (reader t) vk H c pi
theorem complete (t : DynamicMatrix.Template) (S : Submission)
    (hv : S.V = verify t) (hq : S.qV = 16384)
    (hp : S.P = fun _ _ w => .ret (encodeF w)) (vk : Digest) :
    CompleteWithError (Rel (S.acc vk)) (S.P vk) (S.V vk) 0 :=
  fallback true (reader t) S hv hq hp vk
theorem acc (t : DynamicMatrix.Template) (S : Submission) (hv : S.V = verify t)
    (hq : S.qV = 16384) : S.acc = accV (branches t) := acc_eq (branches t) S hv hq
end Trial.Entry.Public
end
