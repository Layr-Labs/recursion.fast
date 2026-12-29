import LogZone
/- Adapted from HybridRecover.lean in the recursion.fast port. -/
namespace ProjectedRow.LogTree.Depth
open RecursionFast Lvm.X
variable {mm:Mem}
set_option maxRecDepth 3000
set_option maxHeartbeats 900000
theorem bit_eq (x y:Word):XOp.eq.eval x y=bW (decide (x=y)):=by
  simp [XOp.eval,bW]
theorem bit_lt (x y:Word):XOp.ltu.eval x y=bW (decide (x < y)):=by
  simp [XOp.eval,bW]
theorem bit_true (b:Bool):bW b≠0↔b=true:=by cases b <;> decide
structure Fixed (q:XIR):Prop where
  wf:WF q
  lo:Lo q
  no:NoLoopT q
  keep : ∀ i,(i=rP∨i=rCW∨240≤ i) → ¬Writes q i
variable {x:Digest} {π:Proof} {L:Log} {s:St} {m:Cells} {b:Snapshot}
  {p q:XIR} {I:Array Word}
theorem Fixed.seq (hp:Fixed p) (hq:Fixed q):Fixed (.seq p q) :=
  ⟨⟨hp.wf,hq.wf⟩,⟨hp.lo,hq.lo⟩,⟨hp.no,hq.no⟩,
    fun i hi => not_or.mpr ⟨hp.keep i hi,hq.keep i hi⟩⟩
theorem Fixed.high (hp:Fixed p) (I:Array Word) (hs:Inv s.M) :
    High s (semXIR I p s) :=
  fun i hi hj => frame I p s hp.wf hs i hj (hp.keep i (.inr (.inr hi)))
theorem Fixed.atPos (hp:Fixed p) (I:Array Word) (hs:Inv s.M) :
    rd (semXIR I p s).M rP=rd s.M rP :=
  frame I p s hp.wf hs _ (by decide) (hp.keep rP (.inl rfl))
theorem Fixed.rep (hp:Fixed p) (I:Array Word) (h:Represents x π L mm m s) :
    Represents x π L mm m (semXIR I p s) :=
  h.frame (inv_sem I hp.wf h.ptr.1) (size_sem ..) (hp.high I h.ptr.1) (hframe I p s hp.lo)
namespace Zone
variable (u:Zone)
def guard:XIR :=
  .seq (.input 150 rP)
    (.seq (.blk [.op .add 157 rP cOne])
      (.seq (.input 151 157)
        (.seq (.blk [.const 157 (toWord (1+u.n/8)),.op .add 157 rP 157])
          (.seq (.input 152 157)
            (.blk [.const 157 (toWord u.tag),.op .sub 153 151 157,
              .const 157 (toWord u.n),.op .eq 154 150 157,
              .const 157 (toWord u.tail.toNat),.op .eq 155 152 157,.op .and 154 154 155,
              .const 157 (toWord (2^u.depth)),.op .ltu 155 153 157,.op .and 156 154 155])))))
theorem fixed_guard:Fixed u.guard:=by
  constructor
  · simp +decide [guard,WF,Prim.dst]
  · simp +decide [guard,Lo,Prim.dst]
  · simp [guard,NoLoopT]
  · intro i hi
    simp [guard,Writes,Prim.dst]
    unfold rP rCW at hi
    omega
def headerWord (I:Array Word) (v:Word):=I.getD (v+1).toNat 0
def lastWord (I:Array Word) (v:Word):=I.getD (v+toWord (1+u.n/8)).toNat 0
def digit (I:Array Word) (v:Word):=headerWord I v - toWord u.tag
def ok (I:Array Word) (v:Word) :=
  (decide (I.getD v.toNat 0=toWord u.n) && decide (u.lastWord I v=toWord u.tail.toNat)) &&
    decide (u.digit I v < toWord (2^u.depth))
attribute [local irreducible] tag n tail toWord
theorem guard_raw (hs:Inv s.M) (I:Array Word) :
    rd (semXIR I u.guard s).M 153=u.digit I (rd s.M rP) ∧
    rd (semXIR I u.guard s).M 156=bW (u.ok I (rd s.M rP)):=by
  have hm:=hs.1
  have h1:rd s.M cOne=1:=hs.2 0 (by decide)
  simp only [guard,semXIR,runPrims,List.foldl,Prim.run]
  constructor <;>
    simp (disch:=first | decide | (simp only [size_set,regs] at hm ⊢;omega))
      only [rd_set_self,rd_set_ne,h1,bit_eq,bit_lt,bW_and]
  all_goals rfl
theorem guard_pass {i:Nat} (h:Represents x π L mm m s) (hi:i < L.length)
    (ha:rd s.M rP=toWord (posE4 (pos π) L i)) :
    let v:=semXIR (crTape x π L) u.guard s
    (rd v.M 156≠0↔u.check L[i].1≠none) ∧
    (rd v.M 156≠0→u.check L[i].1=some (u.point (rd v.M 153).toNat)):=by
  have ht:=h.domain.posE_lt hi
  have hv:2^u.depth < 2^64 :=
    (Nat.pow_le_pow_right (by decide:0 < 2) (bounded u.valid).1).trans_lt (by decide:2^22 < 2^64)
  obtain ⟨he,hv'⟩:=u.guard_raw h.ptr.1 (crTape x π L)
  have hl:toWord L[i].1.size=toWord u.n↔L[i].1.size=u.n:=by
    rw [← BitVec.toNat_inj,toNat_toWord (h.domain.hq _ (List.getElem_mem hi)),
      toNat_toWord (u.length.2.2.trans (by decide))]
  dsimp only
  rw [hv',he,ha,ok,bit_true,Bool.and_eq_true,Bool.and_eq_true,toNat_toWord (by omega),
    cr_tp_len h.domain hi]
  simp only [decide_eq_true_eq,hl]
  by_cases hc:L[i].1.size=u.n
  · have hn:=u.length
    have hq:u.n/8 < (L[i].1.size+7)/8:=by omega
    have hx:u.lastWord (crTape x π L) (toWord (posE4 (pos π) L i)) =
        (packBytes L[i].1.data.toList).getD (u.n/8) 0:=by
      rw [lastWord,toWord_add,toNat_toWord (by omega),← Nat.add_assoc,
        cr_tp_q h.domain hi hq]
    have hd:(u.digit (crTape x π L) (toWord (posE4 (pos π) L i))).toNat =
        u.addr L[i].1:=by
      rw [digit,headerWord,toWord_add_one,toNat_toWord (by omega)]
      exact congrArg (fun y => (y-toWord u.tag).toNat) (cr_tp_q h.domain hi (show 0 < _ by omega))
    rw [hx,BitVec.lt_def,toNat_toWord hv,hd]
    simp only [check,hc,true_and]
    split
    · rename_i hh
      exact ⟨iff_of_true hh (by simp),fun _ => rfl⟩
    · rename_i hh
      exact ⟨iff_of_false hh (by simp),fun h => (hh h).elim⟩
  · simp [hc,check]
end Zone
end ProjectedRow.LogTree.Depth
