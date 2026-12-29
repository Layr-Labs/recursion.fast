import ProjectedCore
import ProjectedFrontRewind
import ProjectedFrontLoad

-- ProjectedFrontMeter.lean
section
namespace Lvm6.ProjectedFront.Tape
open RecursionFast Lvm Lvm.FS Lvm.X Lvm6.X Lvm6.CompactB
open ProjectedTranscript ProjectedParser
open ProjectedRow.LogTree (Ptr pos base)
open ProjectedRow.LogTree.Depth (visit limitReg)
set_option maxRecDepth 12000
set_option maxHeartbeats 900000
variable {x:Digest} {π:Proof} {L:Log} {I:Array Word} {s:St}
variable {d:Digest} {i:ℕ} {p:XIR}
open ProjectedWorker.Core
variable {q:XIR} {a b c f g k:ℕ}
structure Measure (p:XIR) (a b c:ℕ):Prop extends Budget p a b c where
  keeps : ¬ Writes p 255
  clock : ¬ Writes p 239
theorem Measure.chain (hp:Measure p a b c) (hq:Measure q f g k) :
    Measure (.seq p q) (a+f+1) (b+g) (c+k+1) :=
  ⟨hp.toBudget.chain hq.toBudget hp.keeps,not_or.mpr ⟨hp.keeps,hq.keeps⟩,
    not_or.mpr ⟨hp.clock,hq.clock⟩⟩
theorem Measure.relax (hp:Measure p a b c) (ha:a≤f) (hb:b≤g) (hc:c≤k) :
    Measure p f g k :=
  ⟨⟨hp.wf,hp.bounds,fun t => (hp.price t).trans (Nat.add_le_add ha (Nat.mul_le_mul_right t hb)),
    hp.zero,hp.space.trans hc⟩,hp.keeps,hp.clock⟩
theorem Measure.simple (hw:WF p) (hn:NoLoopT p) (hk : ¬Writes p 255)
    (hc : ¬Writes p 239) (hp:cost p 0≤a) (hs:sizeIR p≤a) (ho:outs p 0=0) :
    Measure p a 0 a:=by
  refine ⟨⟨hw,fun _ _ _ _ _ _ => noLoop_bounds _ _ _ _ hn,?_,?_,hs⟩,hk,hc⟩
  · intro t;rw [Multiproof.SmallCaps.noLoop_cost _ hn t];omega
  intro t;rw [Multiproof.SmallCaps.noLoop_outs _ hn t,ho]
theorem measure_seek (h:Small p) (hc : ¬Writes p 239) (hn:NoLoopT p)
    (hp:cost p 0≤75) (hs:sizeIR p≤75) (ho:outs p 0=0) :
    Measure (seek p) 16 21 125:=by
  have hv:WF (.seq p flag):=⟨h.wf,by simp +decide [flag,WF]⟩
  have hy:NoLoopT (.seq p flag):=⟨hn,by simp [flag,NoLoopT]⟩
  refine ⟨⟨seek_wf h,fun _ _ _ _ h₁ h₂ => ProjectedRow.LogTree.Depth.visit_bounds h₁ h₂ hv hy,
    ?_,?_,?_⟩,?_,?_⟩
  · intro t
    rw [seek,ProjectedRow.LogTree.Depth.cost_visit,cost,Multiproof.SmallCaps.noLoop_cost _ hn t]
    have hx:cost flag t=2:=rfl
    rw [hx]
    have ht:=Nat.mul_le_mul_left (t/5) (show cost p 0 + 2 + 1 + 25≤105 by omega)
    omega
  · intro t
    apply ProjectedRow.LogTree.Depth.out_visit
    rw [outs,Multiproof.SmallCaps.noLoop_outs _ hn t,ho];rfl
  · rw [seek,ProjectedRow.LogTree.Depth.size_visit,sizeIR,show sizeIR flag=3 by rfl];omega
  · have hf:=h.slim 255 (.inl (by decide))
    simp +decide [seek,visit,ProjectedRow.LogTree.Depth.start,ProjectedRow.LogTree.walkStart,
      ProjectedRow.LogTree.read,ProjectedRow.LogTree.Depth.clamp,ProjectedRow.LogTree.Depth.advance,
      ceil8Ps,flag,Writes,hf]
  · simp +decide [seek,visit,ProjectedRow.LogTree.Depth.start,ProjectedRow.LogTree.walkStart,
      ProjectedRow.LogTree.read,ProjectedRow.LogTree.Depth.clamp,ProjectedRow.LogTree.Depth.advance,
      ceil8Ps,flag,Writes,hc]
theorem measure_reply:Measure (seek matchesReply) 16 21 125 :=
  measure_seek small_matches
    (by simp +decide [matchesReply,locateReply,ceil8Ps,crLd4,compare,Writes])
    (by simp [matchesReply,locateReply,crLd4,compare,NoLoopT])
    (by decide) (by decide) rfl
theorem measure_back (off:ℕ):Measure (back off) 100 21 205:=by
  have ht:Measure (.seq save (takeWindow off 240)) 79 0 79:=by
    apply Measure.simple <;>
      simp +decide [save,copyOut,nextAddr,takeWindow,fetch,crLd4,relocate,WF,Prim.dst,
        NoLoopT,Writes,cost,sizeIR,outs,blkSteps]
  exact (measure_reply.chain ht).relax (by decide) (by decide) (by decide)
structure Priced (p:XIR) (a b c:ℕ):Prop extends Budget p a b c where
  keeps : ¬Writes p 255
theorem Priced.chain (hp:Priced p a b c) (hq:Priced q f g k) :
    Priced (.seq p q) (a+f+1) (b+g) (c+k+1) :=
  ⟨hp.toBudget.chain hq.toBudget hp.keeps,not_or.mpr ⟨hp.keeps,hq.keeps⟩⟩
theorem Priced.relax (hp:Priced p a b c) (ha:a≤f) (hb:b≤g) (hc:c≤k) :
    Priced p f g k :=
  ⟨⟨hp.wf,hp.bounds,fun t => (hp.price t).trans (Nat.add_le_add ha (Nat.mul_le_mul_right t hb)),
    hp.zero,hp.space.trans hc⟩,hp.keeps⟩
theorem Measure.priced (hp:Measure p a b c):Priced p a b c:=⟨hp.toBudget,hp.keeps⟩
theorem Measure.iter (hp:Measure p a b c) (n:ℕ) (hn:n < 2^64) :
    Priced (countLoop n p) (10+n*(a+3)) (n*b) (c+13):=by
  let m:=239
  have hc:4 < m:=by decide
  have hr:m < 255:=by decide
  have hne:m≠238:=by decide
  have hw : ¬ Writes p m:=hp.clock
  unfold countLoop
  have hw₀:WF (.blk [.const 238 (toWord n)]):=by simp [WF,Prim.dst]
  have hw₁:WF (.loopK m 238 (toWord n) p) :=
    ⟨⟨hc,Ne.symm hne,by decide⟩,by unfold regs;omega,hw,hp.wf⟩
  refine ⟨⟨⟨hw₀,hw₁⟩,?_,?_,?_,?_⟩,?_⟩
  · intro x π L s hd hs
    let I:=crTape x π L
    let v:=semXIR I (.blk [.const 238 (toWord n)]) s
    have hv:Ptr (pos π) v:=ProjectedRow.LogTree.preserve I s hs hw₀
      (by simp [Writes,Prim.dst])
    let z:St:=⟨entryK m 238 (toWord n) v.M,v.o⟩
    have hz:Ptr (pos π) z :=
      ⟨inv_entryK hv.1 hc,(entryK_frame _ (by omega:m≠255) (by decide:cTmp≠255)).trans hv.2⟩
    refine ⟨trivial,?_⟩
    intro j hj
    clear hj
    have hz':Ptr (pos π) (iterL (semXIR I p) m j z):=by
      induction j with
      | zero => exact hz
      | succ j ih =>
        have ht:=ProjectedRow.LogTree.preserve I _ ih hp.wf hp.keeps
        rw [iterL_succ']
        exact ⟨inv_decS ht.1 (by omega),(rd_decS (by omega:m≠255) _).trans ht.2⟩
    exact hp.bounds _ _ _ _ hd hz'
  · intro t
    rw [cost,cost,cost,toNat_toWord hn]
    have e:=Nat.mul_le_mul_left n (Nat.add_le_add_right (hp.price t) 3)
    change 1 + (8+n*(cost p t + 3)) + 1≤_
    simp only [Nat.mul_add,Nat.mul_assoc] at e ⊢
    omega
  · intro t;simp [outs,hp.zero]
  · rw [sizeIR,sizeIR,sizeIR]
    change 1 + (sizeIR p+11)+1≤_
    have:=hp.space
    omega
  · simp +decide [Writes,Prim.dst,hp.keeps]
end Lvm6.ProjectedFront.Tape
end

-- ProjectedFrontMachine.lean
section
namespace Lvm6.ProjectedFront.Tape
open RecursionFast Lvm Lvm.FS Lvm.X Lvm6.X Lvm6.CompactB
open ProjectedTranscript ProjectedParser
open ProjectedRow.LogTree (Ptr pos base)
open ProjectedRow.LogTree.Depth (visit limitReg)
set_option maxRecDepth 12000
set_option maxHeartbeats 900000
variable {x:Digest} {π:Proof} {L:Log} {I:Array Word} {s:St}
variable {d:Digest} {i:ℕ} {p:XIR}
open ProjectedWorker.Core
theorem measure_coin:Measure (seek matchesCoin) 16 21 125 :=
  measure_seek coin_small
    (by simp +decide [matchesCoin,coinGuard,coinFirst,crLd4,compare,Writes])
    (by simp [matchesCoin,coinGuard,coinFirst,crLd4,compare,NoLoopT])
    (by decide) (by decide) rfl
theorem measure_begin:Measure beginWalk 300 0 300:=by
  apply Measure.simple
  · exact ⟨initialise_wf,by simp [WF,Prim.dst]⟩
  · simp +decide [beginWalk,initialise,recoverWord,joinedWord,maskWord,readAt,atShift,NoLoopT]
  · exact not_or.mpr ⟨initialise_no (by decide),by simp [Writes,Prim.dst]⟩
  · simp +decide [beginWalk,initialise,recoverWord,joinedWord,maskWord,readAt,atShift,Writes,Prim.dst]
  · decide
  · decide
  · rfl
theorem priced_records:Priced records 1000000 11000 4000:=by
  have hr:=measure_back 0
  have he:=hr.chain (measure_back 6)
  have ho:=(he.chain he).priced
  have hp:=(hr.iter 112 (by decide)).chain (ho.chain (hr.iter 162 (by decide)))
  have hq:=(he.iter 10 (by decide)).chain (ho.chain (he.priced.chain
    ((he.iter 11 (by decide)).chain hr.priced)))
  exact (measure_begin.priced.chain (hp.chain hq)).relax (by decide) (by decide) (by decide)
theorem records_budget:Budget records 1000000 11000 4000:=priced_records.toBudget
theorem records_keeps : ¬Writes records 255:=priced_records.keeps
theorem measure_step:Measure expansionStep 110 21 210:=by
  have ht:Measure (.seq (fetch 6) (.seq (copyOut [rQ0,rQ1]) bump)) 80 0 80:=by
    apply Measure.simple <;>
      simp +decide [fetch,crLd4,copyOut,nextAddr,bump,WF,Prim.dst,
        NoLoopT,Writes,cost,sizeIR,outs,blkSteps]
  exact (measure_coin.chain ht).relax (by decide) (by decide) (by decide)
theorem measure_prep (n a w:ℕ):Measure (prep n a w) 50 0 50:=by
  apply Measure.simple <;>
    simp +decide [prep,fill,loadAt,WF,Prim.dst,NoLoopT,Writes,cost,sizeIR,outs,blkSteps]
theorem measure_direct (n a:ℕ):Measure (direct n a) 75 0 75:=by
  have ht:Measure (copyOut [241,242]) 24 0 24:=by
    apply Measure.simple <;>
      simp +decide [copyOut,nextAddr,WF,Prim.dst,NoLoopT,Writes,cost,sizeIR,outs,blkSteps]
  exact ((measure_prep n a 0).chain ht).relax (by decide) (by decide) (by decide)
theorem priced_expansion (n a w len:ℕ) (hl:len < 2^64) :
    Priced (expansion n a w len) (61+len*113) (len*21) 274:=by
  exact ((measure_prep n a w).priced.chain (measure_step.iter len hl)).relax
    (by omega) (by omega) (by decide)
theorem priced_challenges (high a:ℕ) :
    Priced (challenges high a) 303 0 303:=by
  have h₀:=(measure_direct (high-2) a).priced
  have h₁:=(measure_direct (high-6) (a+2)).priced
  have h₂:=(measure_direct (high-12) (a+4)).priced
  have h₃:=(measure_direct (high-16) (a+6)).priced
  exact h₀.chain (h₁.chain (h₂.chain h₃))
theorem priced_roots:Priced roots 150 0 150:=by
  suffices h:Measure roots 150 0 150 from h.priced
  apply Measure.simple <;>
    simp +decide [roots,rootLoad,fill,loadAt,takeWindow,fetch,crLd4,relocate,
      WF,Prim.dst,NoLoopT,Writes,cost,sizeIR,outs,blkSteps]
theorem priced_tape:Priced readTape 1000000 21000 15000:=by
  have hr:=measure_back 0
  have he:=hr.chain (measure_back 6)
  have ho:=(he.chain he).priced
  have hp:=(hr.iter 112 (by decide)).chain (ho.chain (hr.iter 162 (by decide)))
  have hq:=(he.iter 10 (by decide)).chain (ho.chain (he.priced.chain
    ((he.iter 11 (by decide)).chain hr.priced)))
  have h₀:=measure_begin.priced.chain (hp.chain hq)
  have h₁:=priced_challenges 322 (rawBase .outer)
  have h₂:=priced_challenges 296 (rawBase .middle)
  have h₃:=priced_expansion 322 probeBase (2^62) 60 (by decide)
  exact (h₀.chain ((h₁.chain (h₂.chain h₃)).chain priced_roots)).relax
    (by decide) (by decide) (by decide)
theorem budget:Budget readTape 1000000 21000 15000:=priced_tape.toBudget
theorem keeps : ¬Writes readTape 255:=priced_tape.keeps
end Lvm6.ProjectedFront.Tape
end
