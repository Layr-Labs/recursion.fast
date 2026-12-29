import ProjectedFrontWitness
import CompactBCert

-- ProjectedFrontTape.lean
section
namespace Lvm6.ProjectedFront.Tape
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters
open Lvm6.CompactB Lvm.Replay
open Multiproof.SmallCaps (canonicalBase streamWords storedLeft physicalWord)
set_option maxRecDepth 16384
set_option maxHeartbeats 900000
theorem restored_word (bytes:ℕ) (c:Digest) (p:Proof) (L:Log)
    (hsz:bytes + 16≤p.size)
    (bitOff bitWidth:Nat)
    (hvalid:(bitWidth=65∧bitOff < 2 ^ 64)∨(bitWidth≤64∧bitOff + bitWidth≤8 * bytes)) :
    restoredValue (extractorInput c p L).toArray bitOff bitWidth =
      toWord (ofLE (inflateWord p (bitOff,bitWidth)).data.toList):=by
  unfold inflateWord
  rcases hvalid with ⟨rfl,hlt⟩ | ⟨hw,fit⟩
  · simp only [↓reduceIte,restoredValue,ofLE_putLE64,Nat.mod_eq_of_lt hlt]
  · have hne65:bitWidth≠65:=by omega
    simp only [hne65,↓reduceIte,ofLE_putLE64]
    by_cases h0:bitWidth=0
    · subst h0
      simp [restoredValue,extractBitsNat,toWord,Nat.mod_one]
    · unfold restoredValue extractBitsNat
      rw [ite_eq_right hne65,ite_eq_right h0]
      dsimp only
      set wIdx:=bitOff / 64
      set sh:=bitOff % 64
      have hsh:sh < 64:=Nat.mod_lt bitOff (by decide)
      have hFit:8 * wIdx + 16≤p.size:=by
        omega
      have low:wIdx < (p.size + 7) / 8:=by omega
      have high:wIdx + 1 < (p.size + 7) / 8:=by omega
      rw [show (5 + bitOff / 64 + 1)=5 + (wIdx + 1) by omega,
        physical_word_bits c p L wIdx low,physical_word_bits c p L (wIdx + 1) high,
        ofLE_eightBytes_eq_getLE64Nat p (8 * wIdx) (by omega),
        ofLE_eightBytes_eq_getLE64Nat p (8 * (wIdx + 1)) (by omega)]
      apply BitVec.eq_of_toNat_eq
      have hloLt:getLE64Nat p (8 * wIdx) < 2 ^ 64:=getLE64Nat_lt p _
      have hhiLt:getLE64Nat p (8 * (wIdx + 1)) < 2 ^ 64:=getLE64Nat_lt p _
      have hjoin :
          (if sh=0 then toWord (getLE64Nat p (8 * wIdx))
           else (toWord (getLE64Nat p (8 * wIdx)) >>> sh) +
             (toWord (getLE64Nat p (8 * (wIdx + 1))) <<< (64 - sh))).toNat =
          (getLE64Nat p (8 * wIdx) / 2 ^ sh + 2 ^ (64 - sh) * getLE64Nat p (8 * (wIdx + 1))) % 2 ^ 64:=by
        by_cases hz:sh=0
        · rw [ite_eq_left hz,toNat_toWord hloLt,hz]
          simp only [Nat.pow_zero,Nat.div_one,Nat.sub_zero,Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt hloLt]
        · rw [ite_eq_right hz,BitVec.toNat_add,BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,
            toNat_toWord hloLt,toNat_toWord hhiLt,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq]
          rw [Nat.add_mod_mod,Nat.mul_comm (getLE64Nat p (8 * (wIdx + 1)))]
      have hpow:2 ^ bitWidth≤2 ^ 64:=Nat.pow_le_pow_right (by decide) hw
      have hpowPos:0 < 2 ^ bitWidth:=by positivity
      rw [BitVec.toNat_and,hjoin,toNat_toWord (by omega:2 ^ bitWidth - 1 < 2 ^ 64),
        Nat.and_two_pow_sub_one_eq_mod]
      simp only [toWord,BitVec.toNat_ofNat]
      rw [Nat.mod_mod_of_dvd _ (⟨2 ^ (64 - bitWidth),by rw [← Nat.pow_add,Nat.add_sub_of_le hw]⟩:2 ^ bitWidth∣2 ^ 64)]
      have hmodLt :
          (getLE64Nat p (8 * wIdx) / 2 ^ sh + 2 ^ (64 - sh) * getLE64Nat p (8 * (wIdx + 1))) % 2 ^ bitWidth < 2 ^ 64 :=
        lt_of_lt_of_le (Nat.mod_lt _ hpowPos) hpow
      rw [Nat.mod_eq_of_lt hmodLt,Nat.mod_eq_of_lt hmodLt]
abbrev slots:=ProjectedParser.frontSlots
theorem virtual (p:Proof):expanded p=concatBytes (slots.map (inflateWord p)):=by
  apply ba_ext
  rw [expanded,Lvm6.V.bl_toQ,ProjectedParser.logicalFront]
  change slots.flatMap _=_
  generalize slots=xs
  induction xs with
  | nil => rfl
  | cons s l ih =>
    rw [List.flatMap_cons,List.map_cons]
    change _=bl (inflateWord p s ++ concatBytes (l.map (inflateWord p)))
    rw [bl_append,ih]
    rfl
def valid (b:ℕ) (s:ℕ × ℕ):Prop :=
  (s.2=65∧s.1 < 2^64)∨(s.2≤64∧s.1+s.2≤8*b)
instance (b) (s):Decidable (valid b s):=by unfold valid; infer_instance
abbrev words (n:ℕ):=(slots.take n).zipIdx
def restore (n:ℕ):=recoverList (words n)
theorem valid_short : ∀ s∈slots.take 11,valid 4226 s:=by
  have h:(slots.take 11).all (fun s => decide (valid 4226 s))=true:=by decide +kernel
  exact fun s hs => of_decide_eq_true (List.all_eq_true.mp h s hs)
theorem valid_full : ∀ s∈slots.take 780,valid 4242 s:=by
  have h:slots.all (fun s => decide (valid 4242 s))=true:=by decide +kernel
  exact fun s hs => of_decide_eq_true (List.all_eq_true.mp h s (List.mem_of_mem_take hs))
variable {n bytes:ℕ}
theorem fits (hval : ∀ s∈slots.take n,valid bytes s) (hb:bytes≤4242)
    {size:ℕ} (hr:denseBase+n≤size) :
    ∀ e∈words n,SlotFits size e:=by
  intro e he
  rw [words,List.mem_zipIdx_iff_getElem?] at he
  have hi:=(List.getElem?_eq_some_iff.mp he).1
  have hv:=hval e.1 (List.mem_of_getElem? he)
  rw [List.length_take,ProjectedParser.front_count] at hi
  change 5 + e.1.1 / 64 + 1 < 2 ^ 64∧denseBase + e.2 < 2 ^ 64∧denseBase + e.2 < size
  unfold denseBase at *
  rcases hv with ⟨_,hl⟩ | ⟨_,hl⟩ <;> exact ⟨by omega,by omega,by omega⟩
theorem restored (c:Digest) (p:Proof) (L:Log) (s:St)
    (hval : ∀ f∈slots.take n,valid bytes f) (hb:bytes≤4242)
    (hsz:bytes + 16≤p.size) (hi:Inv s.M) (hr:denseBase+n≤s.M.size)
    {j:ℕ} (hj:j < n) (hn:n≤780) :
    rd (semXIR (extractorInput c p L).toArray (restore n) s).M (denseBase+j) =
      (packBytes (expanded p).data.toList).getD j 0:=by
  have hjs:j < slots.length:=by rw [ProjectedParser.front_count]; omega
  have record:(slots.take n)[j]? = some slots[j]:=by
    rw [List.getElem?_take,ite_eq_left hj,List.getElem?_eq_getElem]
  have nd:((words n).map Prod.snd).Nodup:=by
    rw [words,List.zipIdx_map_snd]
    exact List.nodup_range' ..
  have hit:=recoverList_hit (extractorInput c p L).toArray (words n) s hi
    (fits hval hb hr) nd (slots[j],j) (List.mem_zipIdx_iff_getElem?.mpr record)
  have hv:=hval slots[j] (List.mem_of_getElem? record)
  rw [restore,hit,restored_word bytes c p L hsz _ _ hv,alignedWord _ (by rw [expanded_size]; omega),
      virtual,extractInflated p slots hjs]
theorem frame (I:Array Word) (s:St) (hi:Inv s.M)
    (hval : ∀ f∈slots.take n,valid bytes f) (hb:bytes≤4242) (hr:denseBase+n≤s.M.size)
    {x:ℕ} (hx:denseBase+n≤x) :
    rd (semXIR I (restore n) s).M x=rd s.M x:=by
  apply recoverList_other I (words n) s hi (fits hval hb hr) x (by unfold regs denseBase at *; omega)
  intro e he
  rw [words,List.mem_zipIdx_iff_getElem?] at he
  have hh:=(List.getElem?_eq_some_iff.mp he).1
  rw [List.length_take] at hh
  omega
end Lvm6.ProjectedFront.Tape
end

-- ProjectedFrontLeaf.lean
section
namespace Lvm6.ProjectedFront.Tape
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters
open Lvm6.CompactB Lvm.Replay
open Multiproof.SmallCaps (canonicalBase streamWords storedLeft physicalWord)
set_option maxRecDepth 16384
set_option maxHeartbeats 900000
/- Adapted from Lvm.X.kc_readAt and CompactB.leafStmtIRConst_sem.
   After restoring the unaligned header, the four digest words reside in RAM. -/
def loadAt (d pos:ℕ):XIR :=
  .seq (.blk [.const rA (BitVec.ofNat 64 pos)]) (.load d rA)
theorem loadAt_sem (I:Array Word) (st:St) (hs:regs≤st.M.size) {d pos:ℕ} (hd:d < regs)
    (hp:pos < 2 ^ 64) (hpr:regs≤pos)
    {R:ℕ→Word} (hg : ∀ x,regs≤x→ rd st.M x=R x) :
    rd (semXIR I (loadAt d pos) st).M=upd (upd (rd st.M) rA (BitVec.ofNat 64 pos)) d (R pos) ∧
      (semXIR I (loadAt d pos) st).o=st.o∧regs≤(semXIR I (loadAt d pos) st).M.size ∧
      ∀ x,regs≤x→ rd (semXIR I (loadAt d pos) st).M x=R x:=by
  refine ⟨?_,rfl,by rw [size_sem]; exact hs,?_⟩
  case refine_2 =>
    intro x hx
    exact (hframe I _ st (show Lo (loadAt d pos) from ⟨by simp [Lo,Prim.dst,rA,regs],hd⟩) x hx).trans (hg x hx)
  have hA:rA < st.M.size:=by simp only [rA,regs] at hs ⊢; (clear * - hs; omega)
  have e1:rd (runPrims [.const rA (BitVec.ofNat 64 pos)] st.M) =
      upd (rd st.M) rA (BitVec.ofNat 64 pos) :=
    rd_run_kcStep st.M (.const rA (BitVec.ofNat 64 pos)) hA
  have e2:rd (runPrims [.const rA (BitVec.ofNat 64 pos)] st.M) rA=BitVec.ofNat 64 pos:=by
    rw [e1]; simp [upd]
  show rd (Prim.run (runPrims [.const rA (BitVec.ofNat 64 pos)] st.M) (.const d
    (rd (runPrims [.const rA (BitVec.ofNat 64 pos)] st.M) (rd (runPrims [.const rA (BitVec.ofNat 64 pos)] st.M) rA).toNat)))=_
  rw [rd_run_kcStep _ _ (by simp only [size_runPrims,Prim.dst]; simp only [regs] at hs hd; (clear * - hs hd; omega)),
    e2,e1,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hp]
  rw [kc_upd_apply,ite_eq_right (by unfold regs rA at *; omega:pos≠rA),hg _ hpr]
  rfl
def leafRam (hW:Nat) (nVal:Word):XIR :=
  .seq (loadAt 212 hW) (.seq (loadAt 213 (hW + 1)) (.seq (loadAt 214 (hW + 2))
    (.seq (loadAt 215 (hW + 3)) (.seq (.blk [.const 216 nVal]) (.seq (.blk kcInitPs)
      (.seq (kcRoundsIR RecursionFast.Keccak.rc.toList) (.seq (.out 128) (.seq (.out 129) (.seq (.out 130) (.out 131))))))))))
theorem wf_leafRam (hW:Nat) (nVal:Word):WF (leafRam hW nVal):=by
  have h0:WF (leafStmtIR hW 0):=wf_leafStmtIR hW 0
  unfold leafStmtIR at h0
  unfold leafRam
  refine ⟨h0.1,h0.2.1,h0.2.2.1,h0.2.2.2.1,?_,h0.2.2.2.2.2⟩
  simp +decide [WF,Prim.dst]
theorem noLoopT_leafRam (hW:Nat) (nVal:Word):NoLoopT (leafRam hW nVal):=by
  have h0:NoLoopT (leafStmtIR hW 0):=noLoopT_leafStmtIR hW 0
  unfold leafStmtIR at h0
  unfold leafRam
  exact ⟨h0.1,h0.2.1,h0.2.2.1,h0.2.2.2.1,trivial,h0.2.2.2.2.2⟩
theorem lo_leafRam (hW:Nat) (nVal:Word):Lo (leafRam hW nVal):=by
  have h0:Lo (leafStmtIR hW 0):=lo_leafStmtIR hW 0
  unfold leafStmtIR at h0
  unfold leafRam
  refine ⟨h0.1,h0.2.1,h0.2.2.1,h0.2.2.2.1,?_,h0.2.2.2.2.2⟩
  simp +decide [Lo,Prim.dst,regs]
theorem cost_leafRam (hW:Nat) (nVal:Word) (t:Nat) :
    cost (leafRam hW nVal) t≤cost (leafStmtIR hW 0) t:=by
  unfold leafRam leafStmtIR
  simp only [cost,loadAt,readAt,blkSteps,List.length_cons,List.length_nil]
  omega
theorem outs_leafRam (hW:Nat) (nVal:Word) (t:Nat) :
    outs (leafRam hW nVal) t=4:=by
  have h0:=outs_leafStmtIR hW 0 t
  unfold leafStmtIR at h0
  unfold leafRam
  simp only [outs,loadAt,readAt,Nat.zero_add] at h0 ⊢
  exact h0
theorem sizeIR_leafRam (hW:Nat) (nVal:Word) :
    sizeIR (leafRam hW nVal)≤sizeIR (leafStmtIR hW 0):=by
  unfold leafRam leafStmtIR
  simp only [sizeIR,loadAt,readAt,blkSteps,List.length_cons,List.length_nil]
  omega
private theorem emit_digest (I:Array Word) (s:St) (S:RecursionFast.Keccak.S25)
    (h:KcHoldsA (rd s.M) S) :
    (semXIR I (.seq (.out 128) (.seq (.out 129) (.seq (.out 130) (.out 131)))) s).o.toList =
      s.o.toList ++ packBytes (RecursionFast.Keccak.outBytes S).toList := by
  rw [kc_outs4,kc_packBytes_outBytes,h.1,h.2.1,h.2.2.1,h.2.2.2.1]
set_option maxRecDepth 8000 in
private theorem leaf_payload (I:Array Word) (s5:St) (h:Digest) (n:Nat)
    (z5:regs≤s5.M.size)
    (w0:rd s5.M 212=(packBytes h.toList).getD 0 0)
    (w1:rd s5.M 213=(packBytes h.toList).getD 1 0)
    (w2:rd s5.M 214=(packBytes h.toList).getD 2 0)
    (w3:rd s5.M 215=(packBytes h.toList).getD 3 0)
    (wn:rd s5.M 216=toWord n) :
    (semXIR I (.seq (.blk kcInitPs) (.seq (kcRoundsIR RecursionFast.Keccak.rc.toList)
      (.seq (.out 128) (.seq (.out 129) (.seq (.out 130) (.out 131)))))) s5).o.toList =
    s5.o.toList ++ packBytes (leafStmt h n).toList:=by
  have hi:=kc_init_run (rd s5.M)
  rw [← kc_blk_rd (fun p hp => by have:=kcInitPs_dst p hp; omega) I s5 z5,w0,w1,w2,w3,wn] at hi
  have z6:regs≤(semXIR I (.blk kcInitPs) s5).M.size:=by rw [size_sem]; exact z5
  have hR:=kcRoundsIR_sem I RecursionFast.Keccak.rc.toList _ _ z6 hi.1 hi.2
  rw [Vector.foldl_toList,← RecursionFast.Keccak.keccakFF] at hR
  rw [kc_sem_seq,kc_sem_seq,emit_digest _ _ _ hR.1,hR.2,kc_blk_o,leafStmt_kc]
set_option maxRecDepth 8000 in
theorem leafRam_sem (I:Array Word) (s:St) (hM:Inv s.M) {hW:Nat} (h:Digest) (n:Nat)
    (hh : ∀ i < 4,rd s.M (hW + i)=(packBytes h.toList).getD i 0)
    (hw:regs≤hW) (hb:hW + 4 < 2 ^ 64) :
    (semXIR I (leafRam hW (toWord n)) s).o.toList=s.o.toList ++ packBytes (leafStmt h n).toList ∧
    ∀ y,regs≤y→ rd (semXIR I (leafRam hW (toWord n)) s).M y=rd s.M y:=by
  refine ⟨?_,hframe I _ s (lo_leafRam hW (toWord n))⟩
  have hr:(212:Nat) < regs∧(213:Nat) < regs∧(214:Nat) < regs∧(215:Nat) < regs ∧
      (216:Nat) < regs:=by decide
  obtain ⟨e1,o1,z1,u1⟩:=loadAt_sem I s hM.1 hr.1 (pos:=hW) (by omega) (by omega) (R:=rd s.M) (fun _ _ => rfl)
  obtain ⟨e2,o2,z2,u2⟩:=loadAt_sem I _ z1 hr.2.1 (pos:=hW + 1) (by omega) (by omega) u1
  obtain ⟨e3,o3,z3,u3⟩:=loadAt_sem I _ z2 hr.2.2.1 (pos:=hW + 2) (by omega) (by omega) u2
  obtain ⟨e4,o4,z4,u4⟩:=loadAt_sem I _ z3 hr.2.2.2.1 (pos:=hW + 3) (by omega) (by omega) u3
  set s4:=semXIR I (loadAt 215 (hW + 3)) (semXIR I (loadAt 214 (hW + 2))
    (semXIR I (loadAt 213 (hW + 1)) (semXIR I (loadAt 212 hW) s)))
  set s5:=semXIR I (.blk [.const 216 (toWord n)]) s4
  have z5:regs≤s5.M.size:=by simp [s5,semXIR,size_runPrims]; exact z4
  have o5:s5.o=s4.o:=rfl
  have e5 : ∀ j,rd s5.M j=if j=216 then toWord n else rd s4.M j:=fun j => by
    have h216:216 < s4.M.size:=lt_of_lt_of_le hr.2.2.2.2 z4
    simp only [s5,semXIR,runPrims,List.foldl_cons,List.foldl_nil,Prim.run]
    by_cases hj:j=216
    · subst hj; rw [ite_eq_left rfl,rd_set_self h216]
    · rw [ite_eq_right hj,rd_set_ne (Ne.symm hj)]
  have w : ∀ i,i=212∨i=213∨i=214∨i=215∨i=216 →
      rd s5.M i=upd (upd (upd (upd (upd (rd s.M) 212 (rd s.M hW)) 213 (rd s.M (hW + 1))) 214
        (rd s.M (hW + 2))) 215 (rd s.M (hW + 3))) 216 (toWord n) i:=by
    intro i hi
    rw [e5 i]
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · simp only [s4,e4,e3,e2,e1,upd,rA]; simp
    · simp only [s4,e4,e3,e2,e1,upd,rA]; simp
    · simp only [s4,e4,e3,e2,e1,upd,rA]; simp
    · simp only [s4,e4,e3,e2,e1,upd,rA]; simp
    · simp [upd]
  have w0:rd s5.M 212=(packBytes h.toList).getD 0 0:=by
    rw [w 212 (by omega),← hh 0 (by omega)]; simp [upd]
  have w1:rd s5.M 213=(packBytes h.toList).getD 1 0:=by
    rw [w 213 (by omega),← hh 1 (by omega)]; simp [upd]
  have w2:rd s5.M 214=(packBytes h.toList).getD 2 0:=by
    rw [w 214 (by omega),← hh 2 (by omega)]; simp [upd]
  have w3:rd s5.M 215=(packBytes h.toList).getD 3 0:=by
    rw [w 215 (by omega),← hh 3 (by omega)]; simp [upd]
  have wn:rd s5.M 216=toWord n:=by
    rw [w 216 (by omega)]; simp [upd]
  have hs:=leaf_payload I s5 h n z5 w0 w1 w2 w3 wn
  rw [o5] at hs
  simp only [s4,o4,o3,o2,o1] at hs
  exact hs
end Lvm6.ProjectedFront.Tape
end

-- ProjectedFrontRead.lean
section
namespace Lvm6.ProjectedFront.Tape
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters
open Lvm6.CompactB Lvm.Replay
open Multiproof.SmallCaps (canonicalBase streamWords storedLeft physicalWord)
set_option maxRecDepth 16384
set_option maxHeartbeats 900000
def fill (d a:ℕ):ℕ→XIR
  | 0 => .blk []
  | n+1 => .seq (loadAt d a) (fill (d+1) (a+1) n)
theorem fill_spec (I:Array Word) (s:St) (hs:regs≤s.M.size)
    (d a n:ℕ) (ha:regs≤a) (hb:a+n≤2^64)
    (hd:rA < d) (he:d+n≤regs) :
    let z:=semXIR I (fill d a n) s
    z.o=s.o ∧
    (∀ i < n,rd z.M (d+i)=rd s.M (a+i)) ∧
    (∀ x,x≠rA→(x < d∨d+n≤x)→ rd z.M x=rd s.M x):=by
  induction n generalizing d a s with
  | zero => exact ⟨rfl,by omega,fun _ _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨er,eo,es,eh⟩:=loadAt_sem I s hs (d:=d) (pos:=a)
      (by omega) (by omega) ha (R:=rd s.M) (fun _ _ => rfl)
    obtain ⟨eto,etv,etf⟩:=ih _ es (d+1) (a+1) (by omega) (by omega) (by omega) (by omega)
    rw [fill,semXIR_seq]
    refine ⟨eto.trans eo,?_,?_⟩
    · intro i hi
      cases i with
      | zero =>
        simp only [Nat.add_zero]
        rw [etf d (by omega) (by omega),er]
        simp [upd]
      | succ i =>
        rw [show d + (i+1)=d+1+i by omega,etv _ (by omega),eh _ (by omega)]
        congr 1
        omega
    · intro x hxr hdx
      rw [etf x hxr (by omega),er]
      simp [upd,hxr,show x≠d by omega]
theorem wf_fill {d a n:ℕ} (hd:4≤d):WF (fill d a n):=by
  induction n generalizing d a with
  | zero => simp [fill,WF]
  | succ n ih =>
    rw [fill]
    exact ⟨⟨by simp [WF,Prim.dst,rA],hd⟩,ih (by omega)⟩
theorem noLoop_fill (d a n:ℕ):NoLoopT (fill d a n):=by
  induction n generalizing d a with
  | zero => trivial
  | succ n ih => exact ⟨⟨trivial,trivial⟩,ih _ _⟩
theorem fill_cost (d a n t:ℕ):cost (fill d a n) t≤10*n+1 ∧
    sizeIR (fill d a n)≤10*n+1∧outs (fill d a n) t=0∧hasOut (fill d a n)=false:=by
  induction n generalizing d a with
  | zero => simp [fill,cost,sizeIR,blkSteps,outs,hasOut]
  | succ n ih =>
    obtain ⟨hc,hz,ho,hh⟩:=ih (d+1) (a+1)
    simp [fill,cost,sizeIR,blkSteps,loadAt,outs,hasOut,ho,hh]
    omega
def writeFour:XIR := .seq (.out 212) (.seq (.out 213) (.seq (.out 214) (.out 215)))
def emitFour (a:ℕ):XIR := .seq (fill 212 a 4) writeFour
theorem wf_emitFour (a:ℕ):WF (emitFour a):=⟨wf_fill (by decide),by simp [writeFour,WF]⟩
theorem noLoop_emitFour (a:ℕ):NoLoopT (emitFour a) :=
   ⟨noLoop_fill _ _ _,by simp [writeFour,NoLoopT]⟩
theorem emitFour_sem (I:Array Word) (s:St) (hs:regs≤s.M.size)
    (a:ℕ) (ha:regs≤a) (hb:a+4≤2^64) :
    (semXIR I (emitFour a) s).o.toList =
      s.o.toList ++ (List.range 4).map (fun j => rd s.M (a+j)) ∧
      ∀ x,regs≤x→ rd (semXIR I (emitFour a) s).M x=rd s.M x:=by
  obtain ⟨ho,hv,hf⟩:=fill_spec I s hs 212 a 4 ha hb (by decide) (by decide)
  rw [emitFour,semXIR_seq]
  generalize semXIR I (fill 212 a 4) s=z at ho hv hf ⊢
  simp only [writeFour,semXIR_seq,kc_sem_out,Array.toList_push,ho]
  refine ⟨?_,fun x hx => hf x (by unfold rA regs at *; omega) (by unfold regs at *; omega)⟩
  have h0:=hv 0 (by decide)
  have h1:=hv 1 (by decide)
  have h2:=hv 2 (by decide)
  have h3:=hv 3 (by decide)
  norm_num at h0 h1 h2 h3
  simp only [show List.range 4=[0,1,2,3] by rfl,List.map_cons,List.map_nil,
    h0,h1,h2,h3,List.append_assoc,List.cons_append,List.nil_append,Nat.add_zero]
theorem header_eq (p:Proof) :
    bl (header p)=p.data.toList.take 824:=by
      change bl (p.extract 0 (0+824))=_
      rw [V.bl_extract',List.drop_zero]; rfl
theorem digest_eq (p:Proof) (a:ℕ) (ho:8*a+32≤824) (hp:824≤p.size)
    (i:ℕ) (hi:i < 4) :
    (packBytes p.data.toList).getD (a+i) 0 =
      (packBytes (rdD (bl (header p)) (8*a)).toList).getD i 0:=by
  have hx:i < (packBytes (rdD (bl (header p)) (8*a)).toList).length:=by
    rw [packBytes_length,Vector.length_toList]; omega
  have hy:a+i < (packBytes p.data.toList).length:=by
    rw [packBytes_length,Array.length_toList,ByteArray.size_data]; omega
  rw [List.getD_eq_getElem _ _ hy,List.getD_eq_getElem _ _ hx,packBytes_getElem,
    packBytes_getElem]
  refine congrArg toWord (Finset.sum_congr rfl fun k hk => ?_)
  rw [Finset.mem_range] at hk
  rw [getD_rdD _ _ (by omega),header_eq,getD_take' _ (by omega)]
  rw [show 8 * (a+i) + k=8*a + (8*i+k) by omega]
theorem two (p:Proof):(expanded p).extract 16 24=putLE64 131072:=by
  have hh:slots[2]'(by rw [ProjectedParser.front_count]; decide)=(131072,65):=by
    decide +kernel
  rw [virtual]
  exact (extractInflated p slots (j:=2) (by rw [ProjectedParser.front_count]; decide)).trans
    (by rw [hh]; rfl)
theorem header_n (packet:Proof):(view (expanded packet)).n.toNat=131072:=by
  have h:=two packet
  change (rdU64 (bl (header (expanded packet))) 16).toNat=131072
  rw [toNat_rdU64',header_eq]
  have he : ∀ i < 8,((expanded packet).data.toList.take 824).getD (16+i) 0 =
      (putLE64 131072).data.toList.getD i 0:=by
    intro i hi
    rw [← h,getD_take' _ (by omega),ByteArray.data_extract,Array.toList_extract,
      List.extract_eq_take_drop]
    simp only [List.getD_eq_getElem?_getD,List.getElem?_take,List.getElem?_drop,
      ite_eq_left (show i < 24-16 by omega)]
  rw [Finset.sum_congr rfl (g:=fun i => ((putLE64 131072).data.toList.getD i 0).toNat * 256^i)
      (fun i h => by rw [he i (Finset.mem_range.mp h)])]
  decide
end Lvm6.ProjectedFront.Tape
end

-- ProjectedFrontOutput.lean
section
namespace Lvm6.ProjectedFront.Tape
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X Lvm.Nb Lvm6.FD Lvm6.X LeanVM.Parameters
open Lvm6.CompactB Lvm.Replay
open Multiproof.SmallCaps (canonicalBase streamWords storedLeft physicalWord)
set_option maxRecDepth 16384
set_option maxHeartbeats 900000
def body:XIR :=
  .seq (emit6IR (toWord 1)) (.seq (emitFour (denseBase+7))
    (.seq (leafRam (denseBase+3) (toWord 131072)) XB.bothChildrenB))
def node:=XIR.seq (restore 11) body
theorem wf_node:WF node :=
  ⟨prefix_fold_wf _,wf_emit6IR _,wf_emitFour _,wf_leafRam ..,XB.wf_bothChildrenB⟩
theorem noLoop_node:NoLoopT node :=
  ⟨noLoop_recoverList _,by simp [emit6IR,NoLoopT],noLoop_emitFour _,noLoopT_leafRam ..,
   XB.noLoopT_bothChildrenB⟩
private theorem size_transfer {a b c d e f g:XIR}
    (h0:sizeIR a≤331) (h1:sizeIR b≤100) (h2:sizeIR c=sizeIR d)
    (h3:sizeIR (.seq e (.seq f (.seq d g)))≤133000) :
    sizeIR (.seq a (.seq e (.seq b (.seq c g))))≤134000:=by
  simp only [sizeIR] at h3 ⊢
  omega
theorem size_node:sizeIR node≤134000:=by
  have h0:sizeIR (restore 11)≤331:=(size_recoverList_le _).trans (by decide +kernel)
  have h1:sizeIR (emitFour (denseBase+7))≤100:=by decide
  have h2:sizeIR (leafRam (denseBase+3) (toWord 131072)) =
      sizeIR (leafStmtIRConst 6 (toWord 131072)):=by
    simp only [sizeIR,leafRam,leafStmtIRConst,loadAt,readAt,List.length_cons,List.length_nil]
  exact size_transfer h0 h1 h2 sizeIR_nodeOutIRBC
theorem cost_node (t:ℕ):cost node t≤27001000:=by
  have h0:cost (restore 11) t≤452:=(cost_recoverList _ t).trans (by decide +kernel)
  have h1:cost (emitFour (denseBase+7)) t≤100:=by
    rw [Multiproof.SmallCaps.noLoop_cost _ (noLoop_emitFour _) t]
    decide
  have h2:cost (leafRam (denseBase+3) (toWord 131072)) t =
      cost (leafStmtIRConst 6 (toWord 131072)) t:=by
    simp only [cost,leafRam,leafStmtIRConst,loadAt,readAt,List.length_cons,List.length_nil]
  have h3:=cost_nodeOutIRBC t
  simp only [node,body,nodeOutIRBC,cost] at h3 ⊢
  omega
theorem outs_node (t:ℕ):outs node t≤204240:=by
  have h0:outs (restore 11) t=0:=outs_recoverList ..
  have h1:outs (emitFour (denseBase+7)) t=4:=by
    rw [Multiproof.SmallCaps.noLoop_outs _ (noLoop_emitFour _) t]
    decide
  have h2:outs (tcp6IR 10 4) t=4:=by
    rw [Multiproof.SmallCaps.noLoop_outs _ (by simp [tcp6IR,tcp6Body,NoLoopT]) t]; decide
  have h3:=outs_nodeOutIRBC t
  simp only [node,body,nodeOutIRBC,outs,outs_leafRam,outs_leafStmtIRConst,h0,h1,h2] at h3 ⊢
  omega
private theorem node_words (o:List Word) (c h:Digest) (a b:Signed) :
    o ++ [toWord 1] ++ packBytes c.toList ++ packBytes h.toList ++ signedWords a ++ signedWords b =
      o ++ witWords (.node c h a b) := by
  simp only [witWords,List.append_assoc,List.cons_append,List.nil_append]
set_option maxRecDepth 8000 in
theorem body_sem (I:Array Word) (s:St) (hM:Inv s.M)
    (hroom:canonicalBase + streamWords≤s.M.size) (c' h:Digest)
    (hc:(List.range 4).map (fun j => rd s.M (denseBase+7+j))=packBytes c'.toList)
    (hh : ∀ i < 4,rd s.M (denseBase+3+i)=(packBytes h.toList).getD i 0) :
    (semXIR I body s).o.toList=s.o.toList ++ witWords (.node c' (leafStmt h 131072)
      (storedLeft (fun j => rd s.M (XB.tBA + physicalWord j)) (fun j => rd s.M (XB.tBA + j)) (sigOf (rd s.M) XB.sBA))
      (storedLeft (fun j => rd s.M (XB.tBB + physicalWord j)) (fun j => rd s.M (XB.tBB + j)) (sigOf (rd s.M) XB.sBB))):=by
  simp only [body,semXIR_seq]
  obtain ⟨e1,f1⟩:=emit6IR_sem I s hM (toWord 1)
  have i1:=inv_sem I (wf_emit6IR (toWord 1)) hM
  have z1:=size_sem I (emit6IR (toWord 1)) s
  have g1 : ∀ x,regs≤x→ rd (semXIR I (emit6IR (toWord 1)) s).M x=rd s.M x :=
    fun x hx => f1 x (by simp only [oW6,regs] at hx ⊢; omega)
  generalize semXIR I (emit6IR (toWord 1)) s=s1 at e1 i1 z1 g1
  have hc':(List.range 4).map (fun j => rd s1.M (denseBase+7+j))=packBytes c'.toList:=by
    refine Eq.trans ?_ hc
    exact List.map_congr_left (fun j _ => g1 _ (by unfold denseBase regs; omega))
  obtain ⟨e2,g2⟩:=emitFour_sem I s1 i1.1 (denseBase+7) (by decide) (by decide)
  have i2:=inv_sem I (wf_emitFour (denseBase+7)) i1
  have z2:=size_sem I (emitFour (denseBase+7)) s1
  generalize semXIR I (emitFour (denseBase+7)) s1=s2 at e2 i2 z2 g2
  have hh' : ∀ i < 4,rd s2.M (denseBase+3+i)=(packBytes h.toList).getD i 0:=by
    intro i hi
    exact (g2 _ (by unfold regs denseBase; omega)).trans
      ((g1 _ (by unfold regs denseBase; omega)).trans (hh i hi))
  obtain ⟨e3,g3⟩:=leafRam_sem I s2 i2 h 131072 hh' (by decide) (by decide)
  have i3:=inv_sem I (wf_leafRam (denseBase+3) (toWord 131072)) i2
  have z3:=size_sem I (leafRam (denseBase+3) (toWord 131072)) s2
  generalize semXIR I (leafRam (denseBase+3) (toWord 131072)) s2=s3 at e3 i3 z3 g3
  have G3 : ∀ x,regs≤x→ rd s3.M x=rd s.M x:=fun x hx => (g3 x hx).trans ((g2 x hx).trans (g1 x hx))
  rw [XB.bothChildrenB_sem I s3 i3 (by rw [z3,z2,z1]; exact hroom),e3,e2,e1,hc']
  have hAeq:storedLeft (fun j => rd s3.M (XB.tBA + physicalWord j)) (fun j => rd s3.M (XB.tBA + j)) (sigOf (rd s3.M) XB.sBA) =
      storedLeft (fun j => rd s.M (XB.tBA + physicalWord j)) (fun j => rd s.M (XB.tBA + j)) (sigOf (rd s.M) XB.sBA):=by
    unfold storedLeft
    rw [sigOf_congr (fun j _ => G3 _ (by simp only [regs,XB.sBA]; omega)),
      readTrace6_congr lensD (fun j _ => G3 _ (by simp only [regs,XB.tBA]; omega)),
      readTrace6_congr Multiproof.SmallCaps.physicalLens (fun j _ => G3 _ (by simp only [regs,XB.tBA]; omega))]
  have hBeq:storedLeft (fun j => rd s3.M (XB.tBB + physicalWord j)) (fun j => rd s3.M (XB.tBB + j)) (sigOf (rd s3.M) XB.sBB) =
      storedLeft (fun j => rd s.M (XB.tBB + physicalWord j)) (fun j => rd s.M (XB.tBB + j)) (sigOf (rd s.M) XB.sBB):=by
    unfold storedLeft
    rw [sigOf_congr (fun j _ => G3 _ (by simp only [regs,XB.sBB]; omega)),
      readTrace6_congr lensD (fun j _ => G3 _ (by simp only [regs,XB.tBB]; omega)),
      readTrace6_congr Multiproof.SmallCaps.physicalLens (fun j _ => G3 _ (by simp only [regs,XB.tBB]; omega))]
  rw [hAeq,hBeq]
  exact node_words _ _ _ _ _
open Multiproof.SmallCaps
open XB
def SlotsReady (M:Mem) (q:Stack) :=
  ∀ k:ℕ,k=30∨k=31 → ∀ i < 65536,rd M (colB6+(k*65536+i))=stW q (k*65536+i)
theorem children {M:Mem} {q:Stack} (hH:SlotsReady M q) (x:Hdr) :
    Wit.node x.c' (leafStmt x.h x.n.toNat)
      (storedLeft (fun j => rd M (tBA + physicalWord j)) (fun j => rd M (tBA + j)) (sigOf (rd M) sBA))
      (storedLeft (fun j => rd M (tBB + physicalWord j)) (fun j => rd M (tBB + j)) (sigOf (rd M) sBB)) =
    witOfB x q:=by
  have hl : ∀ k:ℕ,k=30∨k=31 → ∀ tB sB,tB=colB6 + k * halfStrideB→sB=tB + 31 * 2 ^ 11 →
      storedLeft (fun j => rd M (tB + physicalWord j)) (fun j => rd M (tB + j)) (sigOf (rd M) sB)=childB q k:=by
    intro k hk tB sB htB hsB
    subst htB hsB
    unfold childB storedLeft
    have hraw:readTrace6 lensD (fun j => rd M (colB6 + k * halfStrideB + physicalWord j)) =
        readTrace6 lensD (fun j => stW q (k * halfStrideB + physicalWord j)):=by
      refine readTrace6_congr lensD fun j hj => ?_
      have hp:=physicalWord_bounds (size:=halfStrideB) (j:=j) (by decide)
        (by rw [lanesD] at hj; simp only [halfStrideB]; omega)
      rw [Nat.add_assoc,halfStrideB,hH k hk _ hp]
    have hphys:readTrace6 physicalLens (fun j => rd M (colB6 + k * halfStrideB + j)) =
        readTrace6 physicalLens (fun j => stW q (k * halfStrideB + j)):=by
      refine readTrace6_congr physicalLens fun j hj => ?_
      rw [physicalLens_size] at hj
      rw [Nat.add_assoc,halfStrideB,hH k hk _ (by omega)]
    have hsig:sigOf (rd M) (colB6 + k * halfStrideB + 31 * 2 ^ 11) =
        sigOf (stW q) (k * halfStrideB + 31 * 2 ^ 11):=by
      refine sigOf_congr fun j hj => ?_
      rw [Nat.add_assoc,Nat.add_assoc,halfStrideB,hH k hk _ (by omega),← Nat.add_assoc]
    simp only [hraw,hphys,hsig]
  rw [witOfB,hl 30 (by norm_num) tBA sBA rfl rfl,hl 31 (by norm_num) tBB sBB rfl rfl]
theorem node_sem (c:Digest) (π:Proof) (L:Log) (s:St) (m:ProjectedPack.Message)
    (hlen:4242≤π.size) (hi:Inv s.M) (hs:2^34≤s.M.size)
    (hh:SlotsReady s.M (stackOf m)) :
    (semXIR (extractorInput c π L).toArray node s).o.toList =
      s.o.toList ++ witWords (witness π m):=by
  let I:=(extractorInput c π L).toArray
  let z:=semXIR I (restore 11) s
  have hi':Inv z.M:=inv_sem I (prefix_fold_wf _) hi
  have hs':2^34≤z.M.size:=by rw [show z.M.size=_ from size_sem I (restore 11) s]; exact hs
  have ho:z.o=s.o:=sem_o I _ s (hasOut_recoverList _)
  have hr:denseBase+11≤s.M.size:=by unfold denseBase; omega
  have hh':SlotsReady z.M (stackOf m):=by
    intro k hk i hij
    exact (frame I s hi valid_short (by decide) hr (by unfold denseBase colB6; omega)).trans (hh k hk i hij)
  have hp:824≤(expanded π).size:=by rw [expanded_size]; decide
  have hx : ∀ j < 11,rd z.M (denseBase+j) =
      (packBytes (expanded π).data.toList).getD j 0 :=
    fun j hj => restored c π L s valid_short (by decide) hlen hi hr hj (by decide)
  let x:=view (expanded π)
  have hd : ∀ i < 4,rd z.M (denseBase+3+i)=(packBytes x.h.toList).getD i 0:=by
    intro i hay
    rw [Nat.add_assoc,hx _ (by omega)]
    exact digest_eq _ 3 (by decide) hp i hay
  have hc:(List.range 4).map (fun j => rd z.M (denseBase+7+j))=packBytes x.c'.toList:=by
    have hl:(packBytes x.c'.toList).length=4:=by rw [packBytes_length,Vector.length_toList]
    refine List.ext_getElem (by rw [List.length_map,List.length_range,hl]) fun i _ h2 => ?_
    have hil:i < 4:=hl ▸ h2
    rw [List.getElem_map,List.getElem_range,← List.getD_eq_getElem _ 0 h2,Nat.add_assoc,hx _ (by omega)]
    exact digest_eq _ 7 (by decide) hp i hil
  have hroom:canonicalBase + streamWords≤z.M.size:=(by decide:canonicalBase+streamWords≤2^34).trans hs'
  rw [node,semXIR_seq]
  generalize hz:semXIR (extractorInput c π L).toArray (restore 11) s=u
  have hzu:z=u:=hz
  subst u
  rw [body_sem _ z hi' hroom x.c' x.h hc hd,ho]
  have hn:x.n.toNat=131072:=header_n π
  rw [← hn,children hh']
  rfl
theorem node_decodes (c:Digest) (π:Proof) (L:Log) (s:St) (m:ProjectedPack.Message)
    (hlen:4242≤π.size) (hi:Inv s.M) (hs:2^34≤s.M.size)
    (hh:SlotsReady s.M (stackOf m)) (he:s.o = #[]) :
    decodeWit (semXIR (extractorInput c π L).toArray node s).o.toList=some (witness π m):=by
  rw [node_sem c π L s m hlen hi hs hh,he,Array.toList_empty,List.nil_append]
  exact decodeWit_witOfB ..
end Lvm6.ProjectedFront.Tape
end
