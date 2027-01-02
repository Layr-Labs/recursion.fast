import PrivateEvents
section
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
end
section
namespace Packed674.Columns14.JointDomain
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm6 Lvm6.Balanced Table Finset
open Machine Layer Machine.Future
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
attribute [local irreducible] keys Table.complete coordinates issue
def Selected (e : Events) (L : Log) (u : Assignment keys) : Prop :=
  (∀ i, (Future.book (plans e (Table.complete L u) i) L).failed = false) ∧
  Good (Table.complete L u)
theorem quota {e : Events} {u : Assignment keys} {L pre tail t : Log}
    {k : Fin 3} {state a last : Digest} {nonce : ByteArray} {ps : List Nat}
    (clean : ¬FullBad L) (sel : Selected e L u)
    (hist : History L (digestBytes state ++ nonce) t) (len : t.length = drawAt k)
    (sep : ¬ IsMerkleSize (digestBytes state ++ nonce).size)
    (eq : L = (pre ++ [(digestBytes state ++ nonce,a)]) ++ tail)
    (draw : (Trial.trialDraw (tree k) state nonce).runLog L = some (some (ps,last)))
    (S : Finset (Position k)) (extra : Finset Nat)
    (small : extra.card ≤ JointBinding.truncHitWeight (tree k).idx pre)
    (posted : e.sites (Table.complete L u) k pre (digestBytes state ++ nonce) t = S.image Fin.val ∪ extra)
    (covered : ∀ j ∈ ps, j ∈ S.image Fin.val ∪ extra) :
    JointPrice.agree k + 21 ≤ S.card := by
  let v := Table.complete L u
  let i := primary v
  let p := plans e v i
  have live : (book p L).failed = false := sel.1 i
  obtain ⟨ne,issued⟩ := hist.issued clean (issue e v i) eq sep
  rw [show i = primary v from rfl,draw_hit e v k pre t _ len,posted] at issued
  by_contra! h
  have limit : Trial.allowance (tree k) = JointPrice.agree k + 20 := by fin_cases k <;> decide
  have low : (S.image Fin.val ∪ extra).card ≤
      Trial.allowance (tree k) + JointBinding.truncHitWeight (tree k).idx pre := by
    have := card_union_le (S.image Fin.val) extra
    have : (S.image Fin.val).card ≤ S.card := card_image_le
    omega
  rw [eq] at clean draw live
  have safeDraw := Future.safe ne live
  change p.issue pre _ = (Trial.pricedDraw (tree k) pre (S.image Fin.val ∪ extra)).run at issued
  rw [issued,Trial.pricedDraw_live low clean rfl draw,Future.hit] at safeDraw
  exact of_decide_eq_false safeDraw covered
theorem concrete_law (vk : Digest) : MaskLaw (FiatShamir.combined (price (Replay.route vk).events)) :=
  unifiedLaw (Replay.route vk).events
end
end Packed674.Columns14.JointDomain
end
section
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
open Finset
variable {L t : Log} {v π front : Proof} {n o p : Nat} {s : Digest} {q : ByteArray}
  {k l : Fin 3} {st z : Reader.PartialOpening} {i j c w : Cursor} {e : Early}
  {u : Assignment JointDomain.keys}
theorem auth_piece {r : Request} {root : Digest} {b : BEEP.Block} {last : Cursor}
    {poly : Array FE2} {rows : Array Packed674.Sample}
    (clean : ¬FullBad L) (a : At L v (p+30+1) r.state)
    (auth : Trial.AuthAt L (tree k) root b.challenges poly r rows last) :
    piece v (span (p+30)) = r.cursor.pending := by
  obtain ⟨z,_,mem⟩ := a.prev
  have nd : (L.map Prod.snd).Nodup := of_not_not fun bad => clean (.inr (.inl bad))
  have eq := congrArg Prod.fst (List.inj_on_of_nodup_map nd mem auth.mem rfl)
  change target v (p+30) z = digestBytes r.cursor.st ++ r.cursor.pending at eq
  rw [target,ite_eq_right (by omega)] at eq
  exact (previous_eq eq).2
theorem Trail.after_seed (h : Trail L v t n s) (clean : ¬FullBad L) (hi : p+30 < n)
    (run : Trial.EarlyAt L k l st z i j c w e)
    (a : At L v (p+30) e.request.cursor.st) (b : At L v (p+30+1) e.request.state) :
    Machine.Chain.samplesAt t p = z.next.2 := by
  obtain ⟨_,_,_,_,seed⟩ := run.link
  refine h.samplesAt clean hi seed a ?_
  rw [auth_piece (b := e.block) (k := k) clean b run.auth,
    ← (BEEP.TrialProof.seed_run seed.source.1 seed.source.2).2.2.2,ByteArray.extract_zero_size]
theorem Trail.earlyPolyAt (h : Trail L v t n s) (clean : ¬FullBad L) (hi : JointDomain.seedAt l+30 < n)
    (run : Trial.EarlyAt L k l st z i j c w e)
    (a : At L v (JointDomain.seedAt l+30) e.request.cursor.st)
    (b : At L v (JointDomain.seedAt l+30+1) e.request.state)
    {idx : Fin L.length} (entry : TrialRoot (tree l) L z.next.1 idx) (x : JointDomain.Position l → Word)
    {pre tail : Log} (eq : L = pre ++ tail) (hist : History pre q t) :
    JointDomain.Replay.earlyPolyAt k l x pre t =
      full (Input.shift k) (interleaved l (JointDomain.Seed.select x (JointDomain.Seed.rowsBefore L l (idx.val+1) z.next.1) z.next.2.toList)) e.tail := by
  have high := h.highAt clean hi.le (z := Reader.state z) run.link a eq hist
  have samples := h.after_seed clean hi run a b
  obtain ⟨_,_,_,_,seed⟩ := run.link
  have msg := h.messageAt clean hi.le seed a eq hist entry rfl x samples
  change JointDomain.Replay.messageAt l x pre t = _ at msg
  rw [JointDomain.Replay.earlyPolyAt,msg,high]
  rfl
def switchLoss (e : Early) (W : Weight) (P : E2[X]) :=
  switchEvent (projected e.block W P - e.y.toE2) P e.samples
theorem evidence_count {l : Layer} {root : Digest} {cs : Array (FE2 × FE2)} {poly : Array FE2}
    {ps : List Nat} {ss out : Array Packed674.Sample}
    (ev : Trial.Evidence l root L cs poly ps c ss out) : out.size ≤ ss.size + ps.length := by
  induction ev with
  | done => simp
  | step _ _ _ _ ih =>
    unfold collect at ih
    split at ih <;> simp only [Array.size_push,List.length_cons] at * <;> omega
theorem switch_price (run : Trial.EarlyAt L k l st z i j c w e)
    (P : E2[X]) (W : Weight) :
    (switchLoss e W P).card * 2^128 ≤ (9+Trial.queries (tree k)) * (2^128)^1 := by
  obtain ⟨_,_,fold,_⟩ := run.link
  obtain ⟨ps,y,_,len,ev⟩ := run.auth.draw
  have evidence := ev
  refine switch_count _ _ _ _ ?_
  have count := evidence_count evidence
  simp only [Array.size_empty,len] at count
  rw [Early.samples,Array.length_toList,Array.size_append,fold.size]
  omega
theorem group_bounds (run : Trial.EarlyAt L k l st z i j c w e) (early : (tree k == .last) = false) :
    (groupSeg e.groupStart w).query.size ≤ queryCap ∧
    ¬ IsMerkleSize (groupSeg e.groupStart w).query.size := by
  obtain ⟨_,auth⟩ := run.auth.run
  obtain ⟨file,pos,buf,_⟩ := counters early run.auth.anchor ⟨_,run.auth.mem,auth⟩
  have sz := (group_ok run.group).1
  have aligned : Trial.queries (tree k)*rowBytes (tree k) % 8 = 0 := by fin_cases k <;> decide
  have limit : Trial.queries (tree k)*rowBytes (tree k) ≤ 5376 := by fin_cases k <;> decide
  simp only [groupSeg,ByteArray.size_append,ByteArray.size_extract,buf,
    show (digestBytes e.groupStart.st).size = 32 from e.groupStart.st.size_toArray]
  rw [file] at sz ⊢
  constructor
  · unfold queryCap; omega
  · apply not_merkle_of_aligned; omega
attribute [local irreducible] JointDomain.Replay.route Table.complete JointDomain.coordinates switchLoss JointDomain.Replay.mixInput exactInput
  switchEvent BEEP.projected full interleaved JointDomain.Seed.select priceSwitch
theorem assigned_group {vk : Digest} {a : Assignment JointDomain.keys} {r : FE2} {price : Nat}
    (run : Success L (group price) c r w) (clean : ¬FullBad L)
    (live : (book (JointDomain.plans (JointDomain.Replay.route vk).events a (JointDomain.primary a)) L).failed = false)
    (hist : History L (groupSeg c w).query t) (len : t.length = JointDomain.mixAt l)
    (sep : ¬ IsMerkleSize (groupSeg c w).query.size)
    (bad : Finset (Fin 1 → E2)) (bound : bad.card * 2^128 ≤ price * (2^128)^1)
    (fixed : ∀ pre tail, L = pre ++ tail → History pre (groupSeg c w).query t →
      ((JointDomain.Replay.route vk).mix a (JointDomain.primary a) l pre (groupSeg c w).query t).val = Test.fields price bad bound) :
    (fun _ => r.toE2) ∉ bad := by
  obtain ⟨observed,field⟩ := group_observed run
  rw [← field]
  refine Segment.clear observed clean live ?_
  refine History.fields (n := 0) (s := groupSeg c w) hist clean
    (JointDomain.issue (JointDomain.Replay.route vk).events a (JointDomain.primary a)) price bad sep bound ?_
  intro pre tail eq
  have hp := hist.prefix clean eq
  rw [List.append_assoc] at eq
  rw [(JointDomain.Replay.route vk).hit a (JointDomain.primary a) (.mix l) (by simp) _ _ _ len]
  exact congrArg Test.run (fixed _ _ eq hp)
theorem laterMix_eq {pre : Log} {prior : Log → Weight × E2} {W : Weight} {P : E2[X]}
    (ready : JointDomain.Replay.mixInput u k l prior t q = exactInput e W)
    (result : JointDomain.Replay.earlyPolyAt k l (JointDomain.coordinates u l) pre t = P)
    (price : (switchLoss e W P).card * 2^128 ≤ (9+Trial.queries (tree k)) * (2^128)^1) :
    (JointDomain.Replay.laterMix u k l prior pre q t).val = Test.fields (9+Trial.queries (tree k)) (switchLoss e W P) price := by
  let test := fun (a : MixInput) (p : E2[X]) =>
    priceSwitch (9+Trial.queries (tree k)) (switchEvent (a.proj p - a.y) p a.samples)
  unfold exactInput at ready
  unfold switchLoss at price ⊢
  exact (congrArg₂ test ready result).trans (priceSwitch_eq _ _ price)
theorem switch_clear14 {vk : Digest} (clean : ¬FullBad L) (ver : (piece v (span 1)).data.getD 7 0 = 3)
    (sel : JointDomain.Selected (JointDomain.Replay.route vk).events L u) (prior : Log → Weight × E2) (W : Weight)
    (post : (JointDomain.Replay.route vk).mix (Table.complete L u) (JointDomain.primary (Table.complete L u)) l = JointDomain.Replay.laterMix (Table.complete L u) k l prior)
    (run : Trial.EarlyAt L k l st z i j c w e)
    (early : (tree k == .last) = false) (late : JointDomain.seedAt l+30 < JointDomain.mixAt l)
    (a : At L v (JointDomain.seedAt l+30) e.request.cursor.st)
    (b : At L v (JointDomain.seedAt l+30+1) e.request.state)
    (g : At L v (JointDomain.mixAt l) e.groupStart.st)
    {idx : Fin L.length} (entry : TrialRoot (tree l) L z.next.1 idx)
    (input : ∀ t, Trail L v t (JointDomain.mixAt l) e.groupStart.st → History L (groupSeg e.groupStart w).query t →
      JointDomain.Replay.mixInput (Table.complete L u) k l prior t (groupSeg e.groupStart w).query = exactInput e W) :
    let T := JointDomain.Seed.select (JointDomain.coordinates (Table.complete L u) l) (JointDomain.Seed.rowsBefore L l (idx.val+1) z.next.1) z.next.2.toList
    (fun _ => e.r.toE2) ∉ switchLoss e W (full (Input.shift k) (interleaved l T) e.tail) := by
  intro T
  let seg := groupSeg e.groupStart w
  obtain ⟨cap,sep⟩ := group_bounds run early
  let buf := e.groupStart.pending ++ e.groupStart.pi.extract e.groupStart.k (e.groupStart.k+8)
  obtain ⟨t,hist,tr⟩ := g.trail_for (by omega) ver buf cap
  change History L seg.query t at hist
  let A := Table.complete L u
  let P := full (Input.shift k) (interleaved l T) e.tail
  have ready := input _ tr hist
  have price := switch_price run P W
  refine assigned_group (vk := vk) (l := l) run.group clean (sel.1 (JointDomain.primary A)) hist tr.len sep
    (switchLoss e W P) price ?_
  intro pre tail eq hp
  have result := tr.earlyPolyAt clean late run a b entry (JointDomain.coordinates A l) eq hp
  rw [post]
  exact laterMix_eq ready result price
end
end Packed674.Columns14.SharedChain
end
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
open Packed674.Wire Lvm6.V Finset
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
variable {L : Log} {i j c w : Cursor} {e : Execution} {eq : Equation}
  {goal : FE2} {initial : Digest × Array Packed674.Sample}
def weight₁ (e : Execution) (W : Weight) :=
  Columns14.transmit 8 1 e.first.block W e.first.r e.first.samples
def weight₂ (e : Execution) (W : Weight) :=
  Columns14.transmit 4 2 e.middle.block (weight₁ e W) e.middle.r e.middle.samples
theorem terms_fold (alphas poly : Array FE2) (ts : Array Term) (y : FE2) :
    (ts.foldl (fun t term => t + term.final alphas poly) y).toE2 =
      y.toE2 + finalSum alphas poly ts := by
  rw [← Array.foldl_toList,finalSum]
  generalize ts.toList = xs
  induction xs generalizing y with
  | nil => simp
  | cons a xs ih => rw [List.foldl_cons,ih,FE2.toE2_add,List.map_cons,List.sum_cons,add_assoc]
theorem pad_twice (p : Array FE2) : terminalPad (terminalPad p 101) 97 = terminalPad p 97 := by
  unfold terminalPad
  apply congrArg (Array.ofFn (n := 132))
  funext i
  split
  next h =>
    rw [getElem!_pos _ _ (by rw [Array.size_ofFn]; omega),Array.getElem_ofFn]
    simp only [ite_eq_left (show i.val < 101 by omega)]
  next => rfl
theorem endpoint_data {token : ByteArray} (run : Trial.Run token L i j c goal initial eq e) :
    eq.alphas.toList = e.first.block.alphas ++ e.middle.block.alphas ++ e.last.alphas ∧
    eq.poly = (terminalPad e.poly 97).extract 0 128 ∧
    eq.required.toE2 = e.z.2.1.toE2 + finalSum eq.alphas (terminalPad e.poly 97)
      (Columns14.mix 4 e.middle.r e.middle.tail e.middle.y
        (Columns14.mix 8 e.first.r e.first.tail e.first.y #[] e.first.samples).2.1 e.middle.samples).2.1 := by
  obtain ⟨a,b,m,n,_,_,first,middle,last⟩ := run.stages
  have ha := congrArg Reader.PartialOpening.alphas first.claim
  have hb := congrArg Reader.PartialOpening.alphas middle.claim
  have ta := congrArg Reader.PartialOpening.terms first.claim
  have tb := congrArg Reader.PartialOpening.terms middle.claim
  simp only [Reader.advanceClaim,Reader.start] at ha hb ta tb
  have alphas : (b.alphas ++ e.last.challenges.map Prod.fst).toList =
      e.first.block.alphas ++ e.middle.block.alphas ++ e.last.alphas := by
    rw [hb,ha,Array.toList_append,Array.toList_append,Array.toList_append,Array.toList_empty,List.nil_append]
    simp only [Array.toList_map,BEEP.Block.challenges,List.map_cons,List.map_nil]; rfl
  rw [last.publicEq]
  simp only [Reader.equation,pad_twice,Execution.poly]
  refine ⟨alphas,trivial,?_⟩
  rw [terms_fold,tb,ta]
  rfl
theorem endpoint {token : ByteArray} {cl : FClaim} (mle : Ring.Claim.Mle 21 cl.dec)
    (run : Trial.Run token L i j c goal initial eq e) (check : project14 cl eq = eq.required) :
    projected e.last (weight₂ e (initialWeight cl eq.lambda.toE2))
      (terminalPoly (terminalPad e.poly 101)) = e.z.2.1.toE2 := by
  obtain ⟨ha,low,required⟩ := endpoint_data run
  have hp : 128 ≤ (terminalPad e.poly 97).size := by simp [terminalPad]
  have size : 97 ≤ eq.poly.size := by rw [low,Array.size_extract]; omega
  have len : eq.alphas.toList.length = 12 := by rw [ha]; simp [BEEP.Block.alphas]
  have result := project14_spec cl mle eq len size
  rw [check,ha,low] at result
  have front : projected e.first.block (initialWeight cl eq.lambda.toE2)
      (baseView e.middle.block e.last (terminalPad e.poly 97)) = eq.required.toE2 := by
    rw [result,initial_eq,projected_expand,frontWeight_apply]
    refine sum_congr rfl fun i _ => ?_
    have hi : i.val/4096 < 128 := by have hi : i.val < 524288 := i.isLt; omega
    rw [lane_view,extract_high _ hp _ hi]
  rw [weight₂,weight₁,Columns14.terminal_eq,Columns14.terminal_projection _ _ _ _ _ _
    e.first.y e.middle.y e.first.tail e.middle.tail _ _ _ _ ha,front,required,add_assoc,
    CharTwo.add_self_eq_zero,add_zero]
end
end Packed674.Columns14.SharedChain
end
end
