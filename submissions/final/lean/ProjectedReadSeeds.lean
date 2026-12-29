import ProjectedSeedDriver

-- ProjectedSeedCell.lean
section
namespace ProjectedRow.Recode
open RecursionFast Lvm.X Lvm6.X Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk
open Quad.Tasks Quad.Tasks.Inner Quad.Tasks.Inner.Physical FFT
open SuffixCheckBridge.Matrix SuffixCheckBridge.Matrix.X
open ProjectedRow.Collect (length)
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 5000
attribute [local irreducible] semXIR rd runPrims Machine.scalar Fintype.card Finset.univ
variable {j:Stage} {s:St} {M N:Mem}
open Lvm6 ProjectedOuterRecovery Branch.Scan Accum.Control
open LeanVM.Parameters (E2)
open Lvm6.Hybrid
open Lvm6.Whir.PQ.Int (layD)
open LeanVM.Protocol.Whir (bitsToNat)
namespace Transfer
def readOne (j:Stage) (l:ℕ):Dense.Op :=
  .block (address j l) ;; .load 150 149 ;; .block (changeLane j l)
theorem readOne_spec (I:Array Word) {v:Input j} (hi:Inv s.M) (hr:2^34≤s.M.size)
    (l:Fin (lanes j)) (i:Fin (2^depth j)) (hc:cells j v s.M)
    (hp:rd s.M 143=toWord i.val) :
    let N:=(semXIR I (readOne j l.val).ir s).M
    Inv N∧Geo.Cell (small j) N 151 (v l i) ∧
    ∀ k,k=143∨152≤k→ rd N k=rd s.M k:=by
  let A:=runPrims (address j l.val) s.M
  let B:=A.setIfInBounds 150 (rd A (rd A 149).toNat)
  obtain ⟨ha,h₀,h₁⟩:=address_spec l.val i hi hp
  obtain ⟨h₂,h₃,_⟩:=incoming_place l i
  have hb:Inv B:=by
    let t:St:=⟨A,s.o⟩
    simpa only [semXIR,t,B] using inv_sem I (P:=.load 150 149) (s:=t) (by simp +decide [WF]) ha
  have hm:rd B 150=rd s.M (incoming j l.val i.val):=by
    unfold B
    rw [rd_set_self (by dsimp only [A]; rw [size_runPrims]; omega),h₀,toNat_toWord (by omega)]
    exact h₁ _ (Or.inr (by omega))
  obtain ⟨h₄,h₅,h₆⟩:=convert_spec j l.val hb
  have he:(semXIR I (readOne j l.val).ir s).M=runPrims (changeLane j l.val) B:=by
    simp only [readOne,Dense.Op.ir,semXIR,A,B]
  rw [he]
  refine ⟨h₄,?_,fun k hk => (h₆ k hk).trans ((rd_set_ne (by omega)).trans (h₁ k hk))⟩
  rw [Geo.Cell,h₅,hm]
  exact hc l i
theorem save_spec (I:Array Word) (hi:Inv s.M) (hr:2^34≤s.M.size)
    (l:Fin (lanes j)) (i:Fin (2^depth j)) {x:K}
    (hc:Geo.Cell (small j) s.M 151 x)
    (hd:rd s.M 160=toWord (sourceAt j l.val i.val)) :
    let N:=(semXIR I (.store 160 151) s).M
    Inv N∧Geo.Cell (small j) N (sourceAt j l.val i.val) x ∧
    ∀ k,143≤k→k≠sourceAt j l.val i.val→ rd N k=rd s.M k:=by
  obtain ⟨hl,hu,hb⟩:=place l i
  have he (k) (hk:143≤k):rd (storeM s.M 160 151) k =
      if k=sourceAt j l.val i.val then rd s.M 151 else rd s.M k :=
    rd_storeM hi hd (by unfold regs;omega) (by omega) (by omega)
      (by decide) (by decide) (by unfold cTmp;omega)
  refine ⟨inv_sem _ (by simp +decide [WF]) hi,?_,?_⟩
  · rw [semXIR]
    exact hc.move ((he _ (by omega)).trans (ite_eq_left rfl))
  rw [semXIR]
  exact fun k hk hne => (he k hk).trans (ite_eq_right hne)
def advance:List Prim :=
  [set 144 1,.op .add 143 143 144,.op .add 160 160 144]
theorem advance_spec {i l:ℕ} (hi:Inv M) (hs:2^34≤M.size)
    (hp:rd M 143=toWord i) (hd:rd M 160=toWord (sourceAt j l i)) :
    let N:=runPrims advance M
    Inv N∧rd N 143=toWord (i+1)∧rd N 160=toWord (sourceAt j l (i+1)) ∧
      ∀ k,256≤k→ rd N k=rd M k:=by
  refine ⟨inv_runPrims (by decide) hi,?_,?_,?_⟩
  all_goals
    try intro k hk
    simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
      [advance,runPrims_cons,runPrims_nil,X.set,Prim.run,rd_set_ne,rd_set_self,hp,hd,add_toWord,
       sourceAt,Nat.add_assoc]
theorem step_spec (I:Array Word) {v:Input j} (hi:Inv s.M) (hr:2^34≤s.M.size)
    (l:Fin (lanes j)) (i:Fin (2^depth j)) (hc:cells j v s.M)
    (hp:rd s.M 143=toWord i.val) (hd:rd s.M 160=toWord (sourceAt j l.val i.val)) :
    let N:=(semXIR I (step j l.val).ir s).M
    Inv N∧rd N 143=toWord (i.val+1)∧rd N 160=toWord (sourceAt j l.val (i.val+1)) ∧
      Geo.Cell (small j) N (sourceAt j l.val i.val) (v l i) ∧
      ∀ k,2^27≤k→k≠sourceAt j l.val i.val→ rd N k=rd s.M k:=by
  let t:=semXIR I (readOne j l.val).ir s
  let u:=semXIR I (.store 160 151) t
  obtain ⟨h₁,h₂,h₃⟩:=readOne_spec I hi hr l i hc hp
  have ht:2^34≤t.M.size:=by unfold t; rw [size_sem];exact hr
  have hu:2^34≤u.M.size:=by unfold u;rw [size_sem];exact ht
  have hlow:=(place l i).1
  obtain ⟨h₄,h₅,h₆⟩:=save_spec (s:=t) I h₁ ht l i h₂ ((h₃ _ (by decide)).trans hd)
  obtain ⟨h₇,h₈,h₉,h₁₀⟩:=advance_spec (M:=u.M) h₄ hu
    ((h₆ _ (by decide) (by omega)).trans ((h₃ _ (by decide)).trans hp))
    ((h₆ _ (by decide) (by omega)).trans ((h₃ _ (by decide)).trans hd))
  have he:(semXIR I (step j l.val).ir s).M=runPrims advance u.M:=by
    simp only [step,u,t,readOne,Dense.Op.ir,semXIR_seq,advance,semXIR]
  rw [he]
  exact ⟨h₇,h₈,h₉,h₅.move (h₁₀ _ (by omega)),fun k hk he =>
    (h₁₀ _ (by omega)).trans ((h₆ _ (by omega) he).trans (h₃ _ (.inr (by omega))))⟩
end Transfer
end
end ProjectedRow.Recode
end

-- ProjectedSeedLoop.lean
section
namespace ProjectedRow.Recode
open RecursionFast Lvm.X Lvm6.X Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk
open Quad.Tasks Quad.Tasks.Inner Quad.Tasks.Inner.Physical FFT
open SuffixCheckBridge.Matrix SuffixCheckBridge.Matrix.X
open ProjectedRow.Collect (length)
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 5000
attribute [local irreducible] semXIR rd runPrims Machine.scalar Fintype.card Finset.univ
variable {j:Stage} {s:St} {M N:Mem}
open Lvm6 ProjectedOuterRecovery Branch.Scan Accum.Control
open LeanVM.Parameters (E2)
open Lvm6.Hybrid
open Lvm6.Whir.PQ.Int (layD)
open LeanVM.Protocol.Whir (bitsToNat)
namespace Transfer
variable {v:Input j} {l:Fin (lanes j)} {n:ℕ}
def skip (l:Fin (lanes j)) (k:ℕ) :=
  ∀ i:Fin (2^depth j),k≠sourceAt j l.val i.val
theorem away_skip {k:ℕ} (h:away j k) (l:Fin (lanes j)):skip l k:=by
  intro i
  have hu:=(place l i).2.1
  unfold away at h
  have hb:source j≤sourceAt j l.val i.val:=by unfold sourceAt;omega
  omega
structure State (v:Input j) (l:Fin (lanes j)) (M:Mem) (n:ℕ) (s:St):Prop where
  inv:Inv s.M
  room:2^34≤s.M.size
  pos:rd s.M 143=toWord n
  dest:rd s.M 160=toWord (sourceAt j l.val n)
  done : ∀ i:Fin (2^depth j),i.val < n→Geo.Cell (small j) s.M
    (sourceAt j l.val i.val) (v l i)
  frame : ∀ k,2^27≤k→skip l k→ rd s.M k=rd M k
theorem State.move {q:St} (h:State v l M n s)
    (hi:Inv q.M) (hs:q.M.size=s.M.size)
    (hk : ∀ k,143≤k→k≠200→ rd q.M k=rd s.M k):State v l M n q:=by
  refine ⟨hi,hs.symm ▸ h.room,(hk _ le_rfl (by decide)).trans h.pos,
    (hk _ (by decide) (by decide)).trans h.dest,?_,?_⟩
  · intro i hi
    exact (h.done i hi).move (hk _ (by have:=(place l i).1;omega) (by have:=(place l i).1;omega))
  exact fun k h₁ h₂ => (hk k (by omega) (by omega)).trans (h.frame k h₁ h₂)
theorem relocate (hc:cells j v M)
    (h : ∀ k,2^27≤k→away j k→ rd N k=rd M k):cells j v N:=by
  intro l i
  obtain ⟨ha,_,hb⟩:=incoming_place l i
  rw [h _ ha hb]
  exact hc l i
theorem next (I:Array Word) (hc:cells j v M) (hn:n < 2^depth j) (h:State v l M n s) :
    State v l M (n+1) (decS 200 (semXIR I (step j l.val).ir s)):=by
  let i:Fin (2^depth j):=⟨n,hn⟩
  let q:=semXIR I (step j l.val).ir s
  have hc':cells j v s.M:=relocate hc fun k hk he => h.frame k hk (away_skip he l)
  obtain ⟨ha,hp,hd,hv,hk⟩:=step_spec I h.inv h.room l i hc' h.pos h.dest
  have H:State v l M (n+1) q:=by
    refine ⟨ha,by unfold q; rw [size_sem]; exact h.room,hp,hd,?_,?_⟩
    · intro a hlt
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with he|hl
      · have he':a=i:=Fin.ext he
        subst a
        exact hv
      exact (h.done a hl).move (hk _ (place l a).1 (fun e =>
        (Nat.ne_of_lt hl) (congrArg Fin.val (distinct l l a i e).2)))
    exact fun k hl he => (hk k hl (he i)).trans (h.frame _ hl he)
  exact H.move (inv_decS ha (by decide)) (size_decS ..) (fun k _ h => rd_decS h.symm _)
theorem initialized (I:Array Word) (v:Input j) (l:Fin (lanes j)) (hi:Inv s.M)
    (hr:2^34≤s.M.size) :
    let t:=semXIR I (.blk (beginTransfer j l.val)) s
    State v l s.M 0 t∧rd t.M 191=toWord (2^depth j):=by
  refine ⟨⟨inv_sem _ (by simp +decide [beginTransfer,WF,X.set,Prim.dst]) hi,by rw [size_sem];exact hr,
    ?_,?_,fun i h => False.elim (Nat.not_lt_zero i.val h),?_⟩,?_⟩
  all_goals
    try intro k hk _
    simp (disch:=first | decide | omega | (simp only [size_set];omega)) only
      [beginTransfer,X.set,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self,sourceAt,Nat.add_zero]
theorem lane (I:Array Word) (hi:Inv s.M) (hr:2^34≤s.M.size)
    (l:Fin (lanes j)) (hc:cells j v s.M) :
    State v l s.M (2^depth j) (semXIR I (copyLane j l.val).ir s):=by
  let t:=semXIR I (.blk (beginTransfer j l.val)) s
  let q:St:=⟨entryK 200 191 (toWord (2^depth j)) t.M,t.o⟩
  obtain ⟨ht,hc'⟩:=initialized (s:=s) I v l hi hr
  have hq:State v l s.M 0 q :=
    ht.move (inv_entryK ht.inv (by decide)) (size_entryK ..)
      (fun k hk he => entryK_frame _ he.symm (by unfold cTmp;omega))
  have hn:2^depth j < 2^64:=by cases j <;> decide
  rw [copyLane,Dense.Op.ir,semXIR_seq,Dense.Op.ir,Dense.Op.ir]
  change State v l s.M _ (semXIR I (.loopK 200 191 (toWord (2^depth j)) (step j l.val).ir) t)
  rw [semXIR,Dense.entry_limit (M:=t.M) (c:=200) (n:=191) (k:=2^depth j) ht.inv
    (by decide) (by unfold regs;decide) (by decide) (by decide) hc' hn hn,
    min_self,toNat_toWord hn]
  simpa only [Nat.zero_add] using (iterL_ind (m:=2^depth j)
    (State v l s.M) (fun _ _ h g => next I hc h g) (2^depth j) 0 q (by omega) hq)
theorem prefix_spec (I:Array Word) (hi:Inv s.M) (hr:2^34≤s.M.size)
    (hc:cells j v s.M) (n:ℕ) (hn:n≤lanes j) :
    let N:=(semXIR I (each (copyLane j) n).ir s).M
    Inv N∧(∀ l:Fin (lanes j),l.val < n → ∀ i:Fin (2^depth j),
      Geo.Cell (small j) N (sourceAt j l.val i.val) (v l i)) ∧
    ∀ k,2^27≤k→away j k→ rd N k=rd s.M k:=by
  induction n with
  | zero =>
    simp only [each,Dense.Op.ir,semXIR,runPrims_nil]
    exact ⟨hi,fun l h => False.elim (Nat.not_lt_zero l.val h),fun _ _ _ => trivial⟩
  | succ n ih =>
    let l:Fin (lanes j):=⟨n,hn⟩
    let t:=semXIR I (each (copyLane j) n).ir s
    obtain ⟨ht,hv,hk⟩:=ih (by omega)
    have ht':2^34≤t.M.size:=by unfold t;rw [size_sem];exact hr
    have H:=lane (s:=t) I ht ht' l (relocate hc hk)
    rw [each,Dense.Op.ir,semXIR_seq]
    refine ⟨H.inv,?_,fun k hl ha => (H.frame _ hl (away_skip ha l)).trans (hk k hl ha)⟩
    intro a ha i
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ ha) with he|hl
    · have he':a=l:=Fin.ext he
      subst a
      exact H.done i i.isLt
    exact (hv a hl i).move (H.frame _ (place a i).1 fun b h =>
      (Nat.ne_of_lt hl) (congrArg Fin.val (distinct a l i b h).1))
theorem run (I:Array Word) (hi:Inv s.M) (hr:2^34≤s.M.size)
    (hc:cells j v s.M) :
    let N:=(semXIR I (program j).ir s).M
    Inv N∧Seeds j v N ∧ ∀ k,2^27≤k→away j k→ rd N k=rd s.M k:=by
  obtain ⟨hi',hv,hk⟩:=prefix_spec I hi hr hc (lanes j) le_rfl
  exact ⟨hi',fun l => hv l l.isLt,hk⟩
end Transfer
end
end ProjectedRow.Recode
end

-- ProjectedReadSeeds.lean
section
namespace ProjectedRow.Recode
open RecursionFast Lvm.X Lvm6.X Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk
open Quad.Tasks Quad.Tasks.Inner Quad.Tasks.Inner.Physical FFT
open SuffixCheckBridge.Matrix SuffixCheckBridge.Matrix.X
open ProjectedRow.Collect (length)
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 5000
attribute [local irreducible] semXIR rd runPrims Machine.scalar Fintype.card Finset.univ
variable {j:Stage} {s:St} {M N:Mem}
open Lvm6 ProjectedOuterRecovery Branch.Scan Accum.Control
open LeanVM.Parameters (E2)
open Lvm6.Hybrid
open Lvm6.Whir.PQ.Int (layD)
open LeanVM.Protocol.Whir (bitsToNat)
def fromTerminal:XIR:=(Transfer.program .middle).ir
def fromMiddle:XIR:=(Transfer.program .first).ir
theorem fromTerminal_spec (I:Array Word) (hi:Inv s.M) (hr:2^34≤s.M.size)
    {U:ProjectedTerminal.Reading} (h:ProjectedTerminal.keyCells s.M U) :
    let N:=(semXIR I fromTerminal s).M
    Inv N∧Seeds .middle (middleInput U) N:=by
  obtain ⟨hin,hx,_⟩:=Transfer.run I hi hr (Transfer.from_terminal h)
  exact ⟨hin,hx⟩
theorem fromMiddle_spec (I:Array Word) (hi:Inv s.M) (hr:2^34≤s.M.size)
    {u:ProjectedSwitch.Row}
    (h:ProjectedMiddleRecovery.Machine.unpack s.M=ProjectedSwitch.reshape u) :
    let N:=(semXIR I fromMiddle s).M
    Inv N∧Seeds .first (outerInput u) N ∧
      ∀ k,2^27≤k→(k < source .first∨source .first + 4*65536≤k)→ rd N k=rd s.M k :=
  Transfer.run I hi hr (Transfer.from_outer h)
theorem fromTerminal_fixed:Fixed fromTerminal 450591 0 143 :=
  Dense.Op.valid (p:=Transfer.program .middle) (by decide +kernel)
private theorem checked_cost {p:Dense.Op} {f b:ℕ}
    (hp:p.check 200=true ∧ p.fuel=f ∧ p.size=b) :
    Fixed p.ir f 0 b := by
  rw [←hp.2.1,←hp.2.2]
  exact Dense.Op.valid hp.1
private theorem copy_shape (l:ℕ) (w:List Prim) (hw:w.length=385)
    (hc:w.all (fun p => Dense.Op.available p.dst) = true) :
    let p:Dense.Op:=.block (Transfer.beginTransfer .first l) ;;
      .repeatK 200 191 65536
        (.block (Transfer.address .first l) ;; .load 150 149 ;; .block w ;; .store 160 151 ;;
          .block [set 144 1,.op .add 143 143 144,.op .add 160 160 144])
    p.check 200=true ∧ p.fuel=52101134 ∧ p.size=810 := by
  dsimp only
  simp only [Dense.Op.check,Dense.Op.fuel,Dense.Op.size,hw,hc,Transfer.address,Transfer.beginTransfer,List.length_cons,List.length_nil]
  exact ⟨rfl,by decide,by decide⟩
private theorem four_copies (copy:ℕ→Dense.Op)
    (h:∀ l,(copy l).check 200=true ∧ (copy l).fuel=52101134 ∧ (copy l).size=810) :
    Fixed (each copy 4).ir 208404541 0 3245 := by
  apply checked_cost
  simp only [each,Dense.Op.check,Dense.Op.fuel,Dense.Op.size,h]
  decide
theorem fromMiddle_fixed:Fixed fromMiddle 208404541 0 3245 := by
  refine four_copies (Transfer.copyLane .first) (fun l => ?_)
  have ht (g:Word→Word) : (Lut.table g 151 150).all (fun p => Dense.Op.available p.dst) = true := by
    refine List.all_eq_true.mpr ?_
    intro p hp
    rcases Lut.written g 151 150 64 p hp with h|h|h <;> rw [h] <;> decide
  exact copy_shape l _ (Lut.table_length (Lut.component ⟨l%2,by omega⟩) 151 150) (ht _)

end
end ProjectedRow.Recode
end
