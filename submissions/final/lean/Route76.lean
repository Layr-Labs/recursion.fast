import UnifiedFast
namespace Trial.Auth
open RecursionFast Lvm Lvm.Loop Lvm.Loop.Build Lvm.QSig Lvm.QLink Lvm6 Lvm6.Q
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Link4 Lvm6.Inner4Ary.Node Lvm6.Node.Dep
open Packed674.Unified
open Trial.Replay (plan)
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
def first : Open4Q := ⟨1159,31,776,8,22,1151,5,2⟩
def second : Open4Q := ⟨1455,20,1024,7,20,1451,6,1117⟩
theorem schedule : openings = [first,second] := by decide +kernel
variable {c : Ctx} {M : Mem} {pt : Ptr} {a b : Array Nat}
theorem size (M : Mem) : hashedLen6 plan ≤ 8 * (wsOf M).length := by
  rw [geometry.2.1, wsOf_length]
  decide
theorem within {i : Nat} (hi : i < plan.length) :
    ansLane6 plan i + 4 ≤ (wsOf M).length := by
  obtain ⟨hp,h0,ht,_⟩ := plan4OkB_facts geometry.1
  exact ansLane6_bound4 (by rw [h0]) hp (fun j h1 hj => (ht j h1 hj).1) (size M) hi
theorem streamAt {o : Open4Q} {n : Nat} (bound : o.pd0 + n ≤ plan.length) :
    StreamAt M plan o n (wsOf M) := by
  intro j hj l hl
  have h := within (M := M) (i := o.pd0 + j) (by omega)
  rw [wsOf_length] at h
  dsimp only
  rw [laneK_wsOf M (by omega), sbC, Nat.zero_add]
def Bound (M : Mem) (o : Open4Q) (ds : Array Nat) :=
  ∀ j < ds.size, ∀ l < 4,
    u64At (digestBytes (Lvm.Replay.aOf (decode6 plan (wsOf M)) (o.pd0+j))) (8*l) =
      (ds[j]! >>> (64*l)) % 2^64
private theorem lane_val {ws : List Word} {n i : Nat} (h : laneK ws i = kOf n) :
    QLink.lw ws i = n % 2^64 := congrArg (fun x : FK => x.val.toNat) h
theorem bound {o : Open4Q} {ds : Array Nat} (ok : Ok c M (route plan o ds) pt)
    (on : M.k (pbC + 1) = 1) (endAt : o.pd0 + ds.size ≤ plan.length) :
    Bound M o ds := by
  intro j hj l hl
  have hi : o.pd0+j < plan.length := by omega
  have fit := within (M := M) hi
  have len : (((wsOf M).drop (ansLane6 plan (o.pd0+j))).take 4).length = 4 := by
    simp only [List.length_take,List.length_drop]; omega
  rw [u64At_digest len (aOf_lanes4 geometry.1 (size M) hi) hl]
  have hw := route_words ok on hj hl
  rw [streamAt endAt j hj l hl] at hw
  rw [← lane_val hw]
  simp only [QLink.lw, QLink.lw_of_slice hl (by omega : ansLane6 plan (o.pd0+j) + 4 ≤ (wsOf M).length)]
structure Authenticated (M : Mem) (a b : Array Nat) : Prop where
  chain : LaneLink4 plan openings (wsOf M)
  pad : PadOkB (wordsBytes (wsOf M)) 277144
  encoded : (wordsBytes (wsOf M)).take 277144 =
    tagTrace :: traceBytes (decode6 plan (wsOf M))
  left : Bound M first a
  right : Bound M second b
theorem authenticated (ok : Ok c M (publicLinks plan first second a b) pt)
    (on : M.k (pbC + 1) = 1) (ha : a.size = 7) (hb : b.size = 4) :
    Authenticated M a b := by
  unfold publicLinks at ok
  obtain ⟨_,tab,h⟩ := ok_bind ok
  obtain ⟨_,ra,h⟩ := ok_bind h
  obtain ⟨_,rb,_⟩ := ok_bind h
  have ea : first.pd0 + a.size ≤ plan.length := by rw [ha,geometry.2.2]; decide
  have eb : second.pd0 + b.size ≤ plan.length := by rw [hb,geometry.2.2]; decide
  have stream : ∀ x < 2 ^ Cost.layout.m, M.k (Cost.layout.sb + x) = laneK (wsOf M) x :=
    fun _ hx => (laneK_wsOf M hx).symm
  obtain ⟨chain,pad⟩ := linked layout_ok rfl on on stream
    (by rw [wsOf_length]; exact le_rfl) (by rw [geometry.2.1])
    (fun _ ho => (open_bounds ho).2.2.2.2.2.2.2.2) tab (by
      intro o ho
      rw [schedule,List.mem_cons,List.mem_singleton] at ho
      rcases ho with rfl | rfl
      · refine ⟨a,_,ra,streamAt ea,?_⟩
        rw [ha]; simp only [first]; intro j hj; omega
      · refine ⟨b,_,rb,streamAt eb,?_⟩
        rw [hb]; simp only [second]; intro j hj; omega)
  have enc := stream_of_laneLink4 geometry.1 schedule_checks.1 schedule_checks.2.1
    (fun _ ho => ⟨(open_bounds ho).1,(open_bounds ho).2.2.2.2.2.2.2.1⟩) chain
  rw [geometry.2.1] at pad enc
  exact ⟨chain,pad,enc,bound ra on ea,bound rb on eb⟩
end Trial.Auth
