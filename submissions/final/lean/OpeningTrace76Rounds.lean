import OpeningTrace76Run
namespace Trial.Entry.Opening.Trace
open RecursionFast Lvm Lvm.FS LeanVM.Parameters Lvm6.Balanced Adaptive
open Packed674 Packed674.BEEP Machine.Future Wire
local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 650000
open scoped Classical
noncomputable section
variable {L : Log} {c t : Cursor} {price : Nat} {s : RState} {out : ForInStep RState}
    {l : Layer}
structure RoundAt {n : Nat} (e : Round n) (L : Log) (l : Layer) (price j : Nat)
    (c t : Cursor) (s z : RState) : Prop where
  seen : e.segment.Observed L price
  layout : s.2.1.size = count l j ∧ Finish L e.segment.query t.st e.segment.draw ∧
    ∃ v nonce : ByteArray, v.size = (4+s.2.1.size)*16 ∧ nonce.size = 8 ∧
      e.segment.query = digestBytes c.st ++ ((c.pending ++ v) ++ nonce) ∧ e.data = BEEP.data s.2.1 v
  next : z.2.2.2 = [j+1:4]
  pair : z.1 = s.1.push e.pairFE
  checks : e.data.cs = s.2.1.toList
  claim : z.2.2.1.toE2 = e.data.next s.2.2.1.toE2 (e.a.toE2,e.b.toE2)
theorem live {j m : Nat} (run : Success L (step l price s) c out t)
    (range : s.2.2.2 = [j:4]) (small : j < 3) (hm : 3-j = m+1) (few : count l j < 9) :
    ∃ (z : RState) (e : Round (m+2)), out = .yield z ∧ RoundAt e L l price j c t s z ∧
      Fresh e z.2.1.toList ∧ t.pending.size = 16 ∧
      z.2.1.toList = e.out ++ [e.fresh t.pending] := by
  have nxt : Std.Stream.next? s.2.2.2 = some (j,[j+1:4]) := by
    rw [range]
    interval_cases j <;> rfl
  unfold step at run
  simp only [nxt] at run
  obtain ⟨_,u₀,hg,run⟩ := success_bind run
  obtain ⟨hs,he⟩ := Columns14.Reader.guard_ok hg
  subst u₀
  obtain ⟨v,u,hu,run⟩ := success_bind run
  obtain ⟨a,w,hw,run⟩ := success_bind run
  obtain ⟨d,r,hd,run⟩ := success_bind run
  obtain ⟨_,_,len,rfl⟩ := take_ok hu
  obtain ⟨sz,mem,paid,eq,_,_,emp⟩ := group_ok hw
  obtain ⟨md,rfl⟩ := advance_ok hd
  rw [emp,ByteArray.append_empty] at md
  simp only [Array.size_mapIdx,ite_eq_left (show s.2.1.size < 9 by omega)] at run
  obtain ⟨f,b,hb,run⟩ := success_bind run
  obtain ⟨x,g,hx,run⟩ := success_bind run
  obtain ⟨y,p,hy,ret⟩ := success_bind run
  obtain ⟨rfl,rfl⟩ := pure_ok ret
  obtain ⟨mf,rfl⟩ := advance_ok hb
  rw [ByteArray.append_empty] at mf
  rw [hm] at hx
  obtain ⟨ds,fin,eg,ex,wx,_⟩ := BEEP.sample rfl hx
  unfold Wire.field at hy
  obtain ⟨bytes,q,hq,ret⟩ := success_bind hy
  obtain ⟨rfl,rfl⟩ := pure_ok ret
  obtain ⟨_,_,size,rfl⟩ := take_ok hq
  let nonce := c.pi.extract (c.k+(4+s.2.1.size)*16) (c.k+(4+s.2.1.size)*16+8)
  let query := digestBytes c.st ++ ((c.pending ++ v) ++ nonce)
  let z : Segment (m+2+2) := ⟨query,consDraw w.st (consDraw d (consDraw f ds))⟩
  let e : Round (m+2) := ⟨data s.2.1 v,z,a,val d,Prod.ext eq.symm rfl⟩
  have endDraw : Finish L query g.st z.draw :=
    finish_cons mem (finish_cons md (finish_cons mf fin))
  refine ⟨_,e,rfl,⟨⟨endDraw.record,paid⟩,⟨hs,endDraw,
    v,nonce,len,?_,rfl,rfl⟩,rfl,rfl,rfl,update_correct _ _ _ _⟩,?_,?_,?_⟩
  · dsimp only at sz
    unfold nonce
    rw [ByteArray.size_extract]
    omega
  · refine ⟨[{x with target := readE bytes 0}],?_,?_⟩
    · dsimp only
      rw [Array.toList_push,advance_eq]
      rfl
    · exact fresh_probe f ds _ ex wx
  · dsimp only
    rw [ByteArray.size_append,eg,size]; rfl
  · dsimp only
    rw [Array.toList_push,advance_eq,eg,ByteArray.empty_append]
    simp only [Round.fresh,e,z,consDraw,Fin.tail_cons,Fin.cons_zero]
    cases x
    simp only at ex wx
    subst_vars
    rfl
theorem fixed {j : Nat} (run : Success L (step l price s) c out t)
    (range : s.2.2.2 = [j:4]) (small : j < 4) (full : 9 ≤ count l j) :
    ∃ (z : RState) (e : Round 0), out = .yield z ∧ RoundAt e L l price j c t s z ∧
      z.2.1.toList = e.out ∧ t.pending = .empty := by
  have nxt : Std.Stream.next? s.2.2.2 = some (j,[j+1:4]) := by
    rw [range]
    interval_cases j <;> rfl
  unfold step at run
  simp only [nxt] at run
  obtain ⟨_,u₀,hg,run⟩ := success_bind run
  obtain ⟨hs,he⟩ := Columns14.Reader.guard_ok hg
  subst u₀
  obtain ⟨v,u,hu,run⟩ := success_bind run
  obtain ⟨a,w,hw,run⟩ := success_bind run
  obtain ⟨d,r,hd,run⟩ := success_bind run
  obtain ⟨_,_,len,rfl⟩ := take_ok hu
  obtain ⟨sz,mem,paid,eq,_,_,emp⟩ := group_ok hw
  obtain ⟨md,rfl⟩ := advance_ok hd
  rw [emp,ByteArray.append_empty] at md
  simp only [Array.size_mapIdx,ite_eq_right (show ¬s.2.1.size < 9 by omega)] at run
  obtain ⟨rfl,rfl⟩ := pure_ok run
  let nonce := c.pi.extract (c.k+(4+s.2.1.size)*16) (c.k+(4+s.2.1.size)*16+8)
  let query := digestBytes c.st ++ ((c.pending ++ v) ++ nonce)
  let z : Segment 2 := ⟨query,consDraw w.st (consDraw d Fin.elim0)⟩
  let e : Round 0 := ⟨data s.2.1 v,z,a,val d,Prod.ext eq.symm rfl⟩
  have endDraw : Finish L query d z.draw :=
    finish_cons mem (finish_cons md (show Finish L (digestBytes d) d Fin.elim0 from rfl))
  refine ⟨_,e,rfl,⟨⟨endDraw.record,paid⟩,⟨hs,endDraw,
    v,nonce,len,?_,rfl,rfl⟩,rfl,rfl,rfl,update_correct _ _ _ _⟩,advance_eq _ _ _ _,rfl⟩
  dsimp only at sz
  unfold nonce
  rw [ByteArray.size_extract]
  omega
end
end Trial.Entry.Opening.Trace
