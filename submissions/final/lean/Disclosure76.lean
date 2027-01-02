import Route76
namespace Trial.Auth
open RecursionFast Lvm Lvm.Loop Lvm.Loop.Build Lvm.QSig Lvm6 Lvm6.Q
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Node Lvm6.Node.Dep
open Trial.Replay (plan)
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 30000
def generated (a b : Array Nat) := publicLinks plan openings[0]! openings[1]! a b
def DrawsMatch (M : Mem) (o : Open4Q) (ds : Array Nat) : Prop :=
  ∀ i < o.t, (positions o ds)[i]! =
    (Lvm6.Q.drawN (Lvm.Replay.aOf (decode6 plan (wsOf M)) (o.pd0 + i / o.per))
      >>> (i % o.per * o.h)) % 2^o.h
theorem draws_match {c : Ctx} {M : Mem} {pt : Ptr} {o : Open4Q} {ds : Array Nat}
    (h : Ok c M (route plan o ds) pt) (on : M.k (pbC + 1) = 1)
    (endAt : o.pd0 + ds.size ≤ plan.length)
    (fit : ∀ i < o.t, i/o.per < ds.size ∧ i%o.per*o.h + o.h ≤ 128) :
    DrawsMatch M o ds := by
  intro i hi
  obtain ⟨index,bits⟩ := fit i hi
  have he : o.pd0 + i / o.per < plan.length := by omega
  rw [position_at hi]
  apply Nat.eq_of_testBit_eq
  intro n
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,
    Nat.testBit_shiftRight]
  by_cases hn : n < o.h
  · rw [testBit_drawN4 geometry.1 (size M) he (by omega),
        route_bits h on (streamAt endAt) index (by omega)]
  · simp [hn]
theorem generated_sound {c : Ctx} {M : Mem} {pt : Ptr} {a b : Array Nat}
    (ok : Ok c M (generated a b) pt) (on : M.k (pbC + 1) = 1)
    (ha : a.size = 7) (hb : b.size = 4) :
    Authenticated M a b ∧ DrawsMatch M first a ∧ DrawsMatch M second b := by
  rw [generated, schedule] at ok
  change Ok c M (publicLinks plan first second a b) pt at ok
  refine ⟨authenticated ok on ha hb, ?_⟩
  unfold publicLinks at ok
  obtain ⟨_,_,h⟩ := ok_bind ok
  obtain ⟨_,ra,h⟩ := ok_bind h
  obtain ⟨_,rb,_⟩ := ok_bind h
  constructor
  · apply draws_match ra on
    · rw [ha,geometry.2.2]; decide
    · rw [ha]; simp only [first]; intro j hj; omega
  · apply draws_match rb on
    · rw [hb,geometry.2.2]; decide
    · rw [hb]; simp only [second]; intro j hj; omega
def disclosed (wire : ByteArray) (k : Array Nat → Array Nat → OProg Bool) :=
  (reveal 20 20 7 4 wire).bind fun
    | none => .ret false
    | some (a,b) => k a b
theorem disclosed_queries (H : ByteArray → Digest) (wire : ByteArray)
    (k : Array Nat → Array Nat → OProg Bool)
    (cost : ∀ a b, ((k a b).queries H).length ≤ 16375) :
    ((disclosed wire k).queries H).length ≤ 16384 := by
  apply Trial.limit
  rintro (_|⟨a,b⟩)
  · exact Nat.zero_le _
  · exact cost a b
theorem disclosed_sound {wire : ByteArray} {tr : Trace}
    {k : Array Nat → Array Nat → OProg Bool}
    (h : (disclosed wire k).runSeq tr = some true)
    (recover : ∀ a b t, a.size = 7 → b.size = 4 → (k a b).runSeq t = some true →
      ∃ (c : Ctx) (M : Mem) (pt : Ptr), Ok c M (generated a b) pt ∧ M.k (pbC+1) = 1) :
    let p := unpack 20 20 (number wire)
    ∃ (x y : List Digest) (tail : Trace) (M : Mem),
      let a := (expanded p.1 x).toArray
      let b := (expanded p.2 y).toArray
      x.length = 6 ∧ y.length = 3 ∧ tr = links p.1 x ++ links p.2 y ++ tail ∧
      (k a b).runSeq tail = some true ∧ Authenticated M a b ∧
      DrawsMatch M first a ∧ DrawsMatch M second b := by
  unfold disclosed at h
  have valid : wire.size = 59 ∧ number wire < 2^472 := by
    by_contra hn
    have bad : (wire.size != (512-20-20+7)/8 || decide (number wire ≥ 2^(512-20-20))) = true := by
      simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq]
      omega
    rw [reveal, ite_eq_left bad] at h
    cases tr <;> simp [OProg.bind,OProg.runSeq] at h
  obtain ⟨x,y,t,hx,hy,ht,hk⟩ := (reveal_iff wire valid.1 valid.2 tr _ true).mp h
  let p := unpack 20 20 (number wire)
  have ha : (expanded p.1 x).toArray.size = 7 := by simp [expanded,hx]
  have hb : (expanded p.2 y).toArray.size = 4 := by simp [expanded,hy]
  obtain ⟨c,M,pt,hg,on⟩ := recover _ _ t ha hb hk
  exact ⟨x,y,t,M,hx,hy,ht,hk,generated_sound hg on ha hb⟩
end Trial.Auth
