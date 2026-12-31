import PrivateEvents
/-! ## RowRead -/

section
namespace Packed674.Columns14.SharedChain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Layer
open Machine.Chain (piece queryAt queryAt_mem samplesAt seedFeed drawsAt seedBuffer)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
open Packed674.Wire Recovery
open Machine.Chain (row_slices early_row absorbed absorbed_group challengesAt)
open JointDomain.Replay (morePos drawPos rowInputs)
variable {L t : Log} {p n m : Nat} {s : Digest} {v : Proof} {l : Layer} {a d : Digest}
    {nonce : ByteArray} {ps out : List Nat}
theorem expand_pos (h : (Trial.morePositions l n a ps).runLog L = some (out,d)) :
    ∃ x : Draw n, BEEP.Finish L (digestBytes a) d x ∧ morePos l x ps = out := by
  induction n generalizing a ps with
  | zero =>
    simp [Trial.morePositions,OProg.runLog] at h
    exact ⟨fun i => Fin.elim0 i,by rw [BEEP.Finish,h.2],h.1⟩
  | succ n ih =>
    rw [Trial.morePositions] at h
    obtain ⟨b,hb,hr⟩ := Layer.query_inv h
    obtain ⟨x,fin,eq⟩ := ih hr
    refine ⟨consDraw b x,finish_cons hb fin,?_⟩
    rw [morePos,consDraw,Fin.cons_zero,Fin.tail_cons]
    exact eq

theorem draw_pos (h : (Trial.trialDraw l a nonce).runLog L = some (some (ps,d))) :
    ∃ x : Draw (Trial.extra l+1), BEEP.Finish L (digestBytes a ++ nonce) d x ∧ drawPos l x = ps := by
  unfold Trial.trialDraw at h
  split at h
  · obtain ⟨b,hb,hr⟩ := Layer.query_inv h
    dsimp only at hr
    split at hr
    · obtain ⟨r,he,hr⟩ := bind_inv hr
      change some (some r) = some (some (ps,d)) at hr
      cases hr
      obtain ⟨x,fin,eq⟩ := expand_pos he
      refine ⟨consDraw b x,finish_cons hb fin,?_⟩
      simp only [drawPos,consDraw]
      exact eq
    · cases hr
  · cases h

theorem Trail.positionsAt (h : Trail L v t m s) (clean : ¬FullBad L) (hi : p+(Trial.extra l+1) ≤ m)
    (endAt : At L v (p+(Trial.extra l+1)) d) (run : (Trial.trialDraw l a nonce).runLog L = some (some (ps,d))) :
    JointDomain.Replay.positionsAt t p l = ps := by
  obtain ⟨x,fin,eq⟩ := draw_pos run
  rw [JointDomain.Replay.positionsAt,h.drawsAt clean fin endAt hi,eq]

section
variable {k : Fin 3} {root : Digest} {cs : Array (FE2 × FE2)}
    {poly : Array FE2} {c : Cursor} {rows out : Array Packed674.Sample}
theorem rowInputs_eq (x : JointDomain.Position k → Word) (early : (tree k == .last) = false)
    (consistent : ∀ j : JointDomain.Position k, ∀ z, ((tree k).point j.val).runLog L = some z → z = (x j).toNat)
    (ev : Trial.Evidence (tree k) root L cs poly ps c rows out) :
    rowInputs x cs ps (c.pi.extract c.k (c.k+ps.length*256)) rows = out := by
  induction ev with
  | done => rfl
  | @step p ps c rows out y row u read raw op rest ih =>
    have hp : p < JointDomain.domainSize k := lt_of_lt_of_eq op.1 (by fin_cases k <;> decide)
    have hy := consistent ⟨p,hp⟩ _ read
    have hr := early_row early raw
    have pos := (readRow_offsets raw).1
    rw [rowBytes,early,ite_eq_right (by decide : ¬ false = true)] at pos
    obtain ⟨a,b⟩ := row_slices c.pi c.k ps.length
    rw [rowInputs,List.length_cons,a,b,dite_eq_left hp,← hy,← hr]
    rw [(readRow_state raw).2,pos] at ih
    exact ih

end
theorem Trail.rowsAt {k : Fin 3} {e : Early} {w : Cursor} {root : Digest}
    (h : Trail L v t m s) (clean : ¬FullBad L)
    (x : JointDomain.Position k → Word) (early : (tree k == .last) = false)
    (consistent : ∀ j : JointDomain.Position k, ∀ z, ((tree k).point j.val).runLog L = some z → z = (x j).toNat)
    (cap : Captured L v (JointDomain.blockAt k) e.block.challenges)
    (late : JointDomain.blockAt k+17 ≤ m) (afterDraw : JointDomain.drawAt k+(Trial.extra (tree k)+1) ≤ m)
    (endAt : At L v (JointDomain.drawAt k+(Trial.extra (tree k)+1)) e.groupStart.st)
    (authAt : Trial.AuthAt L (tree k) root e.block.challenges #[] e.request e.rows e.groupStart)
    (grouped : Success L (group (9+Trial.queries (tree k))) e.groupStart e.r w) :
    JointDomain.Replay.rowsAt k x (groupSeg e.groupStart w).query t = e.rows := by
  obtain ⟨n,auth⟩ := authAt.run
  obtain ⟨_,pos,buf,_⟩ := counters early authAt.anchor ⟨_,authAt.mem,auth⟩
  rw [rowBytes,early,ite_eq_right (by decide : ¬ false = true)] at pos
  rw [pos] at buf
  rw [JointDomain.Replay.rowsAt,h.challengesAt late cap,absorbed_group grouped,buf]

  obtain ⟨nonce,u,ps,last,read,draw,len,opened⟩ := Internal.rows_trace auth
  obtain ⟨_,rfl,_,rfl⟩ := Trial.take_raw read
  obtain ⟨st,_,_⟩ := Trial.rows_state opened
  have ev := (Trial.trialOpenRows_valid opened).2
  have read := rowInputs_eq x early consistent ev
  rw [len] at read
  rw [st] at endAt
  rw [h.positionsAt clean afterDraw endAt draw]
  exact read
end
end Packed674.Columns14.SharedChain
end
/-! ## Later -/

section
namespace Packed674.Columns14.SharedChain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Layer
open Machine.Chain (piece queryAt queryAt_mem samplesAt seedFeed drawsAt seedBuffer)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
open Packed674.Wire Recovery Adaptive PackedTable Table Polynomial
open Machine.Chain (through through_history four)
open Machine.Chain (Four replayFour summary blockLog_history replayFour_eq)
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
variable {L t : Log} {m p : Nat} {s d : Digest} {q : ByteArray} {v : Proof}
theorem Trail.through (tr : Trail L v t m s) (h : History L q t) (hp : 0 < p) (hi : p+1 ≤ m)
    (a : At L v (p+1) d) : History L (digestBytes d) (through t (p+1)) := by
  obtain ⟨z,u,hz,hu⟩ := tr.data p hi
  have eq : u = d := Option.some.inj (hu.symm.trans a.answer)
  subst u
  exact through_history h hp hz
open JointDomain.Replay (rowsAt)
open JointDomain.Replay (fourAt)
variable {L t : Log} {k : Fin 3} {b : BEEP.Block} {st : Packed674.Wire.State} {c u : Cursor}
    {ss : Array Packed674.Sample} {y : FE2} {m o : Nat} {s : Digest} {q : ByteArray} {π front v : Proof}

theorem Trail.fourAt (tr : Trail L v t m s) (h : History L q t)
    (clean : ¬FullBad L) (ver : (piece v (span 1)).data.getD 7 0 = 3)
    (late : JointDomain.blockAt k+17 ≤ m)
    (fold : BEEP.TrialProof.Folded L k st c u b ss y) (a : CursorAt L v π (JointDomain.blockAt k) o 0 c)
    (view : View π front v) (lo : 4000 ≤ o) (hi : o+816 ≤ 14904)
    (fit : Fits (JointDomain.blockAt k) (four (o+688)))
    (samples : Machine.Chain.samplesAt t (JointDomain.seedAt k) = st.1.2) : JointDomain.Replay.fourAt t k = summary b := by
  obtain ⟨_,endFold⟩ := folds_trace view fold.run lo hi fit a
  obtain ⟨prior,hist,_⟩ := a.state.fold_history ver (by simp [a.pending]) fold.layout
  have hh := tr.through (p := JointDomain.blockAt k+16) h (by omega) late endFold.state
  have eq := History.unique clean hh (blockLog_history fold.layout hist) rfl
  rw [JointDomain.Replay.fourAt,eq,samples,← fold.input,replayFour_eq fold.layout]
def exactInput (e : Early) (W : Weight) : MixInput :=
  ⟨BEEP.projected e.block W,e.y.toE2,e.samples,e.tail⟩

variable {L t : Log} {k l : Fin 3} {st z : Reader.PartialOpening} {i j : Cursor} {c w : Cursor} {e : Early}
    {v π front : Proof} {n o : Nat} {s : Digest} {q : ByteArray} {u : Assignment JointDomain.keys}

def PointsOK (u : Assignment JointDomain.keys) (L : Log) (k : Fin 3) : Prop :=
  ∀ j : JointDomain.Position k, ∀ z, ((tree k).point j.val).runLog L = some z → z = (JointDomain.coordinates u k j).toNat

attribute [local irreducible] fourAt rowsAt highAt
theorem Trail.mix_input (tr : Trail L v t n s) (hist : History L q t) (clean : ¬FullBad L)
    (ver : (piece v (span 1)).data.getD 7 0 = 3)
    (view : View π front v) (lo : 4000 ≤ o) (hi : o+816 ≤ 14904)
    (fit : Fits (JointDomain.blockAt k) (four (o+688)))
    (a : CursorAt L v π (JointDomain.blockAt k) o 0 c)
    (cap : Captured L v (JointDomain.blockAt k) e.block.challenges)
    (run : Trial.EarlyAt L k l st z i j c w e)
    (early : (tree k == .last) = false) (consistent : PointsOK u L k)
    (late : JointDomain.blockAt k+17 ≤ n) (afterDraw : JointDomain.drawAt k+(extra (tree k)+1) ≤ n)
    (endAt : At L v (JointDomain.drawAt k+(extra (tree k)+1)) e.groupStart.st)
    (afterSeed : JointDomain.seedAt l+30 ≤ n) (before : At L v (JointDomain.seedAt l+30) e.request.cursor.st)
    (samples : Machine.Chain.samplesAt t (JointDomain.seedAt k) = st.next.2)
    {prior : Log → Weight × E2} {W : Weight} (value : prior t = (W,st.target.toE2)) :
    JointDomain.Replay.mixInput u k l prior t (groupSeg e.groupStart w).query = exactInput e W := by
  obtain ⟨_,_,fold,_⟩ := run.link
  have f := tr.fourAt hist clean ver late fold a view lo hi fit samples
  have high := tr.highAt clean afterSeed (z := Reader.state z) run.link before (List.append_nil _).symm hist
  have rows := tr.rowsAt clean _ early consistent cap late afterDraw endAt run.auth run.group
  rw [JointDomain.Replay.mixInput,f,high,value,rows]
  have claim : (summary e.block).eval st.target.toE2 = e.y.toE2 := fold.claim
  have output : (summary e.block).d.out = e.ss.toList := fold.output
  rw [claim,output,exactInput,Early.samples,Array.toList_append]
  rfl

theorem Trail.mix_data (tr : Trail L v t n s) (hist : History L q t) (clean : ¬FullBad L)
    (run : Trial.EarlyAt L k l st z i j c w e)
    (hi : JointDomain.mixAt l < n) (atEnd : At L v (JointDomain.mixAt l+1) w.st) :
    queryAt t (JointDomain.mixAt l) = (groupSeg e.groupStart w).query ∧
    Packed674.Wire.fieldOf (Machine.Chain.digestAt t (JointDomain.mixAt l)) = e.r.toE2 := by
  obtain ⟨z,d,get,ans⟩ := tr.data _ hi
  have eq : d = w.st := Option.some.inj (ans.symm.trans atEnd.answer)
  have mem := hist.sub _ (List.mem_reverse.mp (List.mem_iff_getElem?.mpr ⟨_,get⟩))
  obtain ⟨_,read,_,field,_⟩ := Packed674.Wire.group_ok run.group
  have nd : (L.map Prod.snd).Nodup := of_not_not fun bad => clean (.inr (.inl bad))
  rw [queryAt,Machine.Chain.digestAt,get,Option.getD_some]
  exact ⟨congrArg Prod.fst (List.inj_on_of_nodup_map nd mem read eq),
    (congrArg Packed674.Wire.fieldOf eq).trans field⟩

theorem exactInput_step (run : Trial.EarlyAt L k l st z i j c w e) (W : Weight) :
    JointDomain.Replay.step (exactInput e W) k l e.r.toE2 =
      (Columns14.transmit (Input.shift k) l e.block W e.r e.samples,z.target.toE2) := by
  refine Prod.ext rfl ?_
  have shift : (if tree k == .first then 8 else 4) = Input.shift k := by fin_cases k <;> decide
  have claim := congrArg Reader.PartialOpening.target run.claim
  simp only [Reader.advanceClaim,shift] at claim
  rw [claim]
  exact (Columns14.mix_read (Input.shift k) e.r e.tail e.samples (e.y,st.terms,e.r) (fun _ _ => 0)).1.symm

theorem Trail.next_weight (tr : Trail L v t n s) (hist : History L q t) (clean : ¬FullBad L)
    (run : Trial.EarlyAt L k l st z i j c w e)
    (hi : JointDomain.mixAt l < n) (atEnd : At L v (JointDomain.mixAt l+1) w.st)
    {prior : Log → Weight × E2} {W : Weight}
    (read : JointDomain.Replay.mixInput u k l prior t (groupSeg e.groupStart w).query = exactInput e W) :
    JointDomain.Replay.nextWeightAt u k l prior t =
      (Columns14.transmit (Input.shift k) l e.block W e.r e.samples,z.target.toE2) := by
  obtain ⟨qr,field⟩ := tr.mix_data hist clean run hi atEnd
  rw [JointDomain.Replay.nextWeightAt,qr,field,read]
  exact exactInput_step run W
end
end Packed674.Columns14.SharedChain

end
