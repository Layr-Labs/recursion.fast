import PackedRaggedParentHit
import PackedBundle0346
import PackedIndexKeys
import PackedBundle0341
import PackedBundle0345
import CompactBVerify
import PackedBundle0338

section ScopePackedRaggedLate



namespace Packed674.Binding
open RecursionFast Lvm.Bip Lvm6.Params17BS Layer Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

variable {l : Layer} {i p s cutoff : Nat} {L R : Log} {root : Digest}

attribute [local irreducible] Layer.pair classify trimMchg childMchg Layer.LateEdge canonical

theorem late_request (le : cutoff ≤ R.length) (sub : List.IsPrefix R L) (clean : ¬Lvm.FS.FullBad L)
    (top : ¬ragBadTop28 L) (hp : p < l.count) (miss : p ∉ exceptions l R)
    (eq : l.leaf p / 2^s = i) (pos : 0 < i) (late : l.LateEdge root L cutoff i) :
    ∃ q a, l.NodeRequest i q ∧ (q,a) ∈ L ∧ (q,a) ∉ R ∧ l.width i < 31 ∧
      canonical l (L.take cutoff) root i = some (trimMchg (l.width i) a) := by
  have clear := unique_cut le sub clean hp miss root
  have hi : i < 2*l.count := by
    rw [← eq]
    exact lt_of_le_of_lt (Nat.div_le_self _ _) (l.leaf_range p hp).2
  have hit := hit_of_late pos hi late
  have same : R.take cutoff = L.take cutoff := by
    obtain ⟨suffix,rfl⟩ := sub
    rw [List.take_append_of_le_length le]
  unfold Layer.LateEdge at late
  obtain ⟨j,a,b,d,q,req,mem,link,branch⟩ := late
  have h : 1 < i := by
    have := link.positive
    rcases branch with ⟨rfl,_⟩|⟨rfl,_⟩ <;> omega
  have narrow := narrow_hit top h hit
  have no : ¬l.LateEdge root R cutoff i := fun bad =>
    miss (except_hit hp eq h (hit_of_late pos hi bad))
  unfold Layer.LateEdge at no
  rw [same] at no
  rcases branch with ⟨hi',seen,ne⟩|⟨hi',seen,ne⟩
  · have use : l.Linked root (L.take cutoff) i a := hi'.symm ▸ link.left mem
    exact ⟨q,a,req,seen,fun old => no ⟨j,a,b,d,q,req,mem,link,.inl ⟨hi',old,ne⟩⟩,narrow,
      canonical_eq hp eq clear use⟩
  · have use : l.Linked root (L.take cutoff) i b := hi'.symm ▸ link.right mem
    exact ⟨q,b,req,seen,fun old => no ⟨j,a,b,d,q,req,mem,link,.inr ⟨hi',old,ne⟩⟩,narrow,
      canonical_eq hp eq clear use⟩

end
end Packed674.Binding

end ScopePackedRaggedLate

section ScopePackedSeedLayer



namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.Balanced
open Layer Adaptive.DensePruning Finset LeanVM.Parameters Recovery PackedTable Table
open scoped Classical
noncomputable section
set_option maxRecDepth 7000

def RootIn (pre : Log) (root : Digest) (k : Fin 3) : Prop :=
  ∃ x y, ((tree k).pair 1 x y,root) ∈ pre

def rootLayer (pre : Log) (root : Digest) : Fin 3 :=
  if h : ∃ k, RootIn pre root k then h.choose else 0

theorem RootIn.classify {pre : Log} {root : Digest} {k : Fin 3}
    (h : RootIn pre root k) (clean : ¬FullBad pre) : rootLayer pre root = k := by
  have ex : ∃ j, RootIn pre root j := ⟨k,h⟩
  rw [rootLayer,dite_eq_left ex]
  obtain ⟨x,y,h₁⟩ := ex.choose_spec
  obtain ⟨a,b,h₂⟩ := h
  have nd : (pre.map Prod.snd).Nodup := Classical.byContradiction fun e => clean (.inr (.inl e))
  have eq := congrArg (fun z : ByteArray × Digest => mchgHdr5Parts z.1)
    (List.inj_on_of_nodup_map nd h₁ h₂ rfl)
  have bound (l : Layer) : 1 < 2*l.count := by cases l <;> decide
  simp only [pair,index_parts _ _ (bound _),Option.some.injEq,Prod.mk.injEq] at eq
  have idx : ∀ i : Fin 3, (tree i).idx = i.val := by intro i; fin_cases i <;> rfl
  simp only [idx] at eq
  apply Fin.ext
  omega

def chartAt (u : Assignment keys) (k : Fin 3) (i : Fin (maskLimit u))
    (hr : ¬ Repeats 16 (coordinates u k)) : Finset (Position k) :=
  if h : ∃ R, (mask_slot k hr).some R = i then h.choose.val else ∅

theorem chartAt_slot (u : Assignment keys) (k : Fin 3) (hr : ¬ Repeats 16 (coordinates u k))
    (R : ↥(Charts.choices (coordinates u k))) :
    chartAt u k ((mask_slot k hr).some R) hr = R.val := by
  let f := (mask_slot k hr).some
  have ex : ∃ S, f S = f R := ⟨R,rfl⟩
  rw [chartAt,dite_eq_left ex]
  exact congrArg Subtype.val (f.injective ex.choose_spec)

end
end Packed674.Machine

end ScopePackedSeedLayer

section ScopePackedHistoryPrefix



namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.V Lvm6.CompactB Lvm6.Balanced
open Lvm6.Subfield32.Fast
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 20000

def connected (xs : List Span) :=
  (xs.zip xs.tail).all fun (a,b) => a.1 + a.2 == b.1

theorem connected_schedule : connected schedule := by decide +kernel

theorem contiguous {i : Nat} (hi : i+1 < 333) :
    (span i).1 + (span i).2 = (span (i+1)).1 := by
  have bound : i+1 < schedule.length := by rw [lengths.2]; exact hi
  have left : i < schedule.length := by omega
  have right : i < schedule.tail.length := by rw [List.length_tail]; omega
  have mem : (span i,span (i+1)) ∈ schedule.zip schedule.tail := by
    refine List.mem_iff_getElem.mpr ⟨i,by rw [List.length_zip]; omega,?_⟩
    rw [List.getElem_zip,List.getElem_tail,span,span,List.getD_eq_getElem _ _ left,
      List.getD_eq_getElem _ _ bound]
  exact eq_of_beq (List.all_eq_true.mp connected_schedule _ mem)

theorem View.version {π front v : Proof} (view : View π front v) {vk c : Digest}
    (ok : hdrOkWithM Cert.magicB leafStmtF nodeStmtF (toVB P17B).nStar vk c
      (front.extract 0 840) = true) : (piece v (span 1)).data.getD 7 0 = 3 := by
  rw [show span 1 = (0,840) by rfl]
  change (v.extract 0 840).data.getD 7 0 = 3
  rw [view.header]
  have hs : 840 ≤ front.size := by rw [view.hf]; decide
  by_contra ne
  have bad := hdrOkWithM_ver Cert.magicB leafStmtF nodeStmtF (toVB P17B).nStar vk c
    (front.extract 0 840) 840 (by decide) (by rw [ByteArray.size_extract]; omega) ne
  simp [ByteArray.extract_extract,ok] at bad

attribute [local irreducible] span
variable {L R : Log} {v w : Proof} {p q : Nat} {t : Log} {s d : Digest}
theorem Trail.prefix (a : Trail L v t p s) (b : Trail R w t q d)
    (i : Nat) (hi : i ≤ p) (bound : i < 333) :
    v.extract 0 (span i).1 = w.extract 0 (span i).1 := by
  induction i with
  | zero => rw [show span 0 = (0,0) by unfold span; rfl]; simp
  | succ i ih =>
    cases i with
    | zero => rw [show span 1 = (0,840) by unfold span; rfl]; simp
    | succ i =>
      have prev := ih (by omega) (by omega)
      have data := a.pieces b (i := i+1) (by omega) hi
      unfold piece at data
      have eq := congrArg₂ (fun x y : ByteArray => x ++ y) prev data
      rw [ByteArray.extract_append_extract,ByteArray.extract_append_extract,Nat.min_eq_left (Nat.zero_le _),
        Nat.max_eq_right (Nat.le_add_right ..),contiguous bound] at eq
      exact eq

end Packed674.Machine.Chain

end ScopePackedHistoryPrefix

section ScopePackedBEEPSeedTrail



namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open BEEP Machine.Future
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

variable {L t : Log} {q : ByteArray} {n p m : Nat} {s d : Digest} {v : Proof}

theorem prior_at (clean : ¬FullBad L) (a : At L v (p+1+1) d) (h : (digestBytes s,d) ∈ L) :
    At L v (p+1) s := by
  obtain ⟨z,e,mem⟩ := a.prev
  have nd : (L.map Prod.snd).Nodup := of_not_not fun bad => clean (.inr (.inl bad))
  have eq := congrArg Prod.fst (List.inj_on_of_nodup_map nd mem h rfl)
  change target v (p+1) z = digestBytes s at eq
  rw [target,ite_eq_right (Nat.succ_ne_zero _)] at eq
  have same := (previous_eq (eq.trans (ByteArray.append_empty (b := digestBytes s)).symm)).1
  subst s
  exact ⟨a.unique,by omega,e⟩

theorem at_draw (clean : ¬FullBad L) {x : Draw n} (fin : Finish L q d x)
    (a : At L v (p+n) d) (i : Fin n) : At L v (p+i.val+1) (x i) := by
  induction n generalizing p q with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [Finish] at fin
    cases i using Fin.cases with
    | zero =>
      cases n with
      | zero =>
        have e := fin.2
        rw [Finish] at e
        have h : digestBytes (x 0) ++ ByteArray.empty = digestBytes d ++ ByteArray.empty := by rw [e]
        rw [(previous_eq h).1]
        exact a
      | succ n =>
        have h := ih (p := p+1) fin.2 (by rwa [show p+1+(n+1) = p+(n+1+1) by omega]) 0
        have g := fin.2
        rw [Finish] at g
        exact prior_at clean h g.1
    | succ i =>
      have h := ih (p := p+1) fin.2 (by rwa [show p+1+n = p+(n+1) by omega]) i
      rw [Fin.val_succ,show p+(i.val+1)+1 = p+1+i.val+1 by omega]
      exact h

def drawsAt (t : Log) (p n : Nat) : Draw n :=
  fun i => (t.reverse[p+i.val]?.getD default).2

def seedBuffer (t : Log) (p : Nat) : ByteArray :=
  (t.reverse[p+30]?.getD default).1.extract 32 128

theorem Trail.drawsAt (h : Trail L v t m s) (clean : ¬FullBad L) {x : Draw n}
    (fin : Finish L q d x) (a : At L v (p+n) d) (hi : p+n ≤ m) :
    Chain.drawsAt t p n = x := by
  funext i
  obtain ⟨z,u,hz,hu⟩ := h.data (p+i.val) (by omega)
  have e : u = x i := Option.some.inj (hu.symm.trans (at_draw clean fin a i).answer)
  rw [Chain.drawsAt,hz,e]
  rfl

theorem Trail.seedBuffer (h : Trail L v t m s) (hi : p+30 < m) :
    Chain.seedBuffer t p = (piece v (span (p+30))).extract 0 96 := by
  obtain ⟨z,u,hz,_⟩ := h.data (p+30) hi
  rw [Chain.seedBuffer,hz,Option.getD_some,target,ite_eq_right (by omega)]
  have hs : (digestBytes z).size = 32 := z.size_toArray
  rw [ByteArray.extract_append_right_exact _ _ _ _ hs.le,hs]

end Packed674.Machine.Chain

end ScopePackedBEEPSeedTrail

section ScopePackedBEEPRestrict


namespace Packed674.BEEP
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.Balanced LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Machine Basis Adaptive
open scoped Classical
noncomputable section
set_option maxHeartbeats 450000
set_option maxRecDepth 7000

def woven (ws : List FE2) (v : Nat → E2) (i : Nat) :=
  laneProduct ws (laneBits 4 (i%16)) * v (i/16)

def restricted (z : E2) (p n : Nat) (v : Nat → E2) :=
  ∑ i ∈ range (2^n), v i * atom z (2^p*i)

theorem restricted_zero (z : E2) (n : Nat) (v : Nat → E2) :
    restricted z 0 n v = (message (2^n) v).eval z := by
  simp only [restricted,pow_zero,one_mul,message_at]

theorem restricted_woven (z : E2) (p n : Nat) (hp : p+4 ≤ 64)
    (ws : List FE2) (len : ws.length = 4) (v : Nat → E2) :
    restricted z p (4+n) (woven ws v) = laneScale z p ws * restricted z (p+4) n v := by
  rw [restricted,restricted,pow_add,show (2:Nat)^4*2^n = 2^n*16 from Nat.mul_comm _ _,
    E2V.sum_range_mulK,← lane_dot z p 4 hp ws len,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun r hr => ?_
  have h : r < 16 := mem_range.mp hr
  have shift : 2^p*(16*i+r) = 2^(p+4)*i + 2^p*r := by rw [pow_add]; ring
  have lt : 2^p*r < 2^(p+4) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_left h (by positivity)
  rw [woven,show (16*i+r)%16 = r by omega,show (16*i+r)/16 = i by omega,shift,atom_gap _ _ _ _ lt]
  ring

theorem laneScale_append (z : E2) (p : Nat) (as bs : List FE2) :
    laneScale z p (as++bs) = laneScale z p as * laneScale z (p+as.length) bs := by
  unfold laneScale
  rw [List.length_append,prod_range_add]
  refine congrArg₂ (· * ·) (prod_congr rfl fun i hi => ?_) (prod_congr rfl fun i hi => ?_)
  · simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left (mem_range.mp hi)]
  · simp only [List.getD_eq_getElem?_getD,List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left,add_assoc]

theorem terminal_term (t : Term) (alphas poly : Array FE2) (hp : 128 ≤ poly.size)
    (ws : List FE2) (hs : t.skip = ws.length) (hb : ws.length+7 ≤ 16)
    (ha : ∀ i < ws.length, alphas[12-t.skip+i]! = ws.getD i 0) :
    (t.final alphas poly).toE2 = t.scale.toE2 * (laneScale t.z.toE2 0 ws *
      restricted t.z.toE2 t.skip 7 (highE poly)) := by
  rw [term_eq t alphas poly (by omega) hp,← mul_assoc]
  have e : scale t.z.toE2 (fun i => alphas[12-t.skip+i]!.toE2) t.skip = laneScale t.z.toE2 0 ws := by
    rw [scale,laneScale]
    refine prod_congr (congrArg range hs) fun i hi => ?_
    have lt := mem_range.mp hi
    rw [ha i (by omega),zero_add]
  rw [e]
  rfl

end
end Packed674.BEEP

end ScopePackedBEEPRestrict

section ScopePackedBEEPPayload



namespace Packed674.BEEP
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm6 Lvm6.Balanced Adaptive
open Machine Machine.Future Wire Lvm6.CompactB
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 7000

def payload (j : Nat) (q : ByteArray) :=
  q.extract (q.size-8-(10+j)*16) (q.size-8)

def pending (j : Nat) (q : ByteArray) :=
  q.extract 32 (q.size-8-(10+j)*16)

variable {n m j : Nat} {e : Round n} {L t : Log} {c u : Cursor} {ss : Array Packed674.Sample}

theorem slices (a v nonce : ByteArray) (d : Digest) (hv : v.size = (10+j)*16) (hn : nonce.size = 8) :
    let q := digestBytes d ++ ((a ++ v) ++ nonce)
    pending j q = a ∧ payload j q = v := by
  let z := digestBytes d
  have hz : z.size = 32 := d.size_toArray
  have b : (z ++ (a ++ v ++ nonce)).size-8 = z.size+a.size+v.size := by
    simp only [ByteArray.size_append]; omega
  have f : (z ++ (a ++ v ++ nonce)).size-8-(10+j)*16 = z.size+a.size := by rw [b]; omega
  change (z ++ (a ++ v ++ nonce)).extract 32 _ = a ∧ (z ++ (a ++ v ++ nonce)).extract _ _ = v
  rw [f,b,←hz]
  constructor
  · rw [ByteArray.extract_append_right_exact _ _ _ _ le_rfl,Nat.sub_self,Nat.add_sub_cancel_left,
      ByteArray.extract_append_left_exact _ _ _ _ (by rw [ByteArray.size_append]; omega),
      ByteArray.extract_append_left_exact _ _ _ _ le_rfl,ByteArray.extract_zero_size]
  · rw [ByteArray.extract_append_right_exact _ _ _ _ (by omega),Nat.add_sub_cancel_left,
      Nat.add_assoc,Nat.add_sub_cancel_left,ByteArray.extract_append_left_exact _ _ _ _ (by rw [ByteArray.size_append]),
      ByteArray.extract_append_right_exact _ _ _ _ le_rfl,Nat.sub_self,Nat.add_sub_cancel_left,
      ByteArray.extract_zero_size]

theorem Round.Layout.decode (h : e.Layout L j c u ss) :
    pending j e.segment.query = c.pending ∧
    BEEP.data e.data.cs.toArray (BEEP.payload j e.segment.query) = e.data := by
  obtain ⟨v,r,hv,hr,he,hd⟩ := h.payload
  rw [he,hd]
  obtain ⟨a,b⟩ := slices c.pending v r c.st hv hr
  rw [b]
  exact ⟨a,by simp only [BEEP.data,Array.toArray_toList]⟩

def restore (j : Nat) (cs : List Packed674.Sample) (s : Segment (n+2)) : Round n :=
  ⟨data cs.toArray (payload j s.query),s,val (s.draw 0),val (s.draw 1),rfl⟩

theorem Round.Layout.restores (h : e.Layout L j c u ss) :
    restore j e.data.cs e.segment = e := by
  have a : val (e.segment.draw 0) = e.a := FE2.toE2_injective (congrArg Prod.fst e.pair).symm
  have b : val (e.segment.draw 1) = e.b := FE2.toE2_injective (congrArg Prod.snd e.pair).symm
  unfold restore
  simp only [h.decode.2,a,b]

theorem Round.Layout.later (h : e.Layout L j c u ss) (hsize : c.pending.size = 16) (hj : j ≤ 3)
    {prev : Segment (m+1)} (fin : Finish L prev.query c.st prev.draw) (hist : History L prev.query t) :
    History L e.segment.query (trail prev.query t prev.draw) := by
  obtain ⟨v,r,hv,hr,he,_⟩ := h.payload
  rw [he]
  refine fin.history hist ?_ (by omega)
  simp only [ByteArray.size_append,hsize,hv,hr,
    show (digestBytes c.st).size = 32 from c.st.size_toArray,queryCap]
  omega

end
end Packed674.BEEP

end ScopePackedBEEPPayload

section ScopePackedBEEPSeed



namespace Packed674.BEEP
open RecursionFast Lvm Lvm.FS LeanVM.Parameters Lvm6.Balanced Adaptive
open Machine.Future Wire
local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind
set_option maxRecDepth 7000
set_option maxHeartbeats 650000
open scoped Classical
noncomputable section

variable {L : Log} {c t : Cursor}

theorem preserved (ss : Array Packed674.Sample) (j : Nat) (y : FE2) :
    (ss.modify j fun s => {s with target := y}).toList.map axes4 = ss.toList.map axes4 := by
  apply List.ext_getElem
  · simp
  intro i hi hj
  rw [List.getElem_map,List.getElem_map,Array.getElem_toList,Array.getElem_toList,
    Array.getElem_modify]
  split <;> rfl

theorem put_targets (js : List Nat) (ss out : Array Packed674.Sample)
    (h : Success L (forIn js ss putTarget) c out t) :
    t.st = c.st ∧ out.toList.map axes4 = ss.toList.map axes4 := by
  induction js generalizing c ss with
  | nil =>
    rw [List.forIn_nil] at h
    obtain ⟨rfl,rfl⟩ := pure_ok h
    exact ⟨rfl,rfl⟩
  | cons j js ih =>
    rw [List.forIn_cons] at h
    obtain ⟨v,u,hv,h⟩ := success_bind h
    unfold putTarget at hv
    obtain ⟨y,e,hy,ret⟩ := success_bind hv
    obtain ⟨rfl,rfl⟩ := pure_ok ret
    unfold Wire.field at hy
    obtain ⟨bs,a,ha,ret⟩ := success_bind hy
    obtain ⟨rfl,rfl⟩ := pure_ok ret
    obtain ⟨_,_,_,rfl⟩ := take_ok ha
    obtain ⟨same,eq⟩ := ih _ h
    exact ⟨same,eq.trans (preserved _ _ _)⟩

theorem seed_capture {l : Layer} {initial : Digest × Array Packed674.Sample}
    (h : Success L (Wire.seed l) c initial t) (ha : Anchored L c.st) :
    ∃ seg : Segment 30, seg.Observed L (seedPrice l) ∧ seg.query = Wire.seedQuery c ∧
      Machine.Chain L seg.query ∧ Finish L seg.query t.st seg.draw ∧
      initial.2 = seedSamples seg.draw t.pending ∧
      ∀ i, fullRead initial.2.toList (fullProbes seg.fields i) := by
  unfold Wire.seed at h
  obtain ⟨cap,u,hcap,h⟩ := success_bind h
  obtain ⟨z,v,hz,h⟩ := success_bind h
  obtain ⟨s,w,hs,h⟩ := success_bind h
  obtain ⟨ss,r,loop,h⟩ := success_bind h
  obtain ⟨out,last,fields,ret⟩ := success_bind h
  obtain ⟨rfl,rfl⟩ := pure_ok ret
  obtain ⟨_,rfl,_,rfl⟩ := take_ok hcap
  obtain ⟨_,hm,paid,eq,_,_,empty⟩ := group_ok hz
  have mem : (Wire.seedQuery c,v.st) ∈ L := by simpa only [Wire.seedQuery,Nat.add_assoc] using hm
  obtain ⟨d₀,start,ew,head,first,raw⟩ := sample5 (c := v) (z := z) mem empty eq hs
  obtain ⟨ds,fin,empty,initialFact,raws,read⟩ := seed_loop start ew head raw loop
  change Success L (forIn [:6] ss putTarget) r out t at fields
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at fields
  obtain ⟨st,targets⟩ := put_targets _ _ _ fields
  obtain ⟨buf,pending,exactTargets⟩ := targets_exact _ _ _ fields
  rw [empty,ByteArray.empty_append] at pending
  rw [st]
  refine ⟨⟨Wire.seedQuery c,ds⟩,⟨fin.record,?_⟩,rfl,ha.extend _,fin,?_,?_⟩
  · change ticket (ds 0) < fee (seedPrice l)
    rw [initialFact,first]
    cases l <;> exact paid
  · rw [pending,exactTargets,raws]
    rfl
  · intro i
    obtain ⟨s,hs,eq⟩ := read i
    have mem : axes4 s ∈ out.toList.map axes4 := targets.symm ▸ List.mem_map_of_mem hs
    obtain ⟨a,ma,e⟩ := List.mem_map.mp mem
    exact ⟨a,ma,eq.trans e.symm⟩

end
end Packed674.BEEP

end ScopePackedBEEPSeed

section ScopePackedSeedPlan


namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.Balanced
open Layer Adaptive.DensePruning Finset LeanVM.Parameters Recovery PackedTable Table
open scoped Classical
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 600000

variable (u : Assignment keys) (i : Fin (maskLimit u))
def seedPlan : Dispatch := fun pre q t =>
  let k := rootLayer pre (win q (q.size-40))
  if hm : ¬ MarkedFamily (coordinates u k) then
    if hr : ¬ Repeats 16 (coordinates u k) then
      seedTest (coordinates u k) hm hr (chartAt u k i hr) pre q t
    else Test.skip
  else Test.skip

variable {k : Fin 3} {L : Log} {j : Fin L.length} {c : Wire.Cursor} {s : BEEP.Segment 30}
    {d : Digest} {pi : Proof} {r : Reader d pi L}

attribute [local irreducible] seedTest BEEP.seedWindow Charts.rows coordinates Wire.seedRoot Wire.seedQuery tree
theorem planned_seed (clean : ¬FullBad L) (size : c.k+40 ≤ c.pi.size)
    (sep : s.query.size ≠ 69 ∧ s.query.size ≠ 261) (query : s.query = Wire.seedQuery c) {t : Log} (hist : History L s.query t)
    (root : RootEntry (tree k) L (Wire.seedRoot c) j) (cut : r.cutoff = j.val+1)
    (hm : ¬ MarkedFamily (coordinates u k)) (hr : ¬ Repeats 16 (coordinates u k))
    (R : ↥(Charts.choices (coordinates u k)))
    (f : Dispatch)
    (select : ∀ pre, f pre s.query t = seedPlan u ((mask_slot k hr).some R) pre s.query t) :
    s.Assigned L (schedule (demands f)) (Wire.seedPrice (tree k))
      (BEEP.seedWindow (coordinates u k)
        (lanesWord (Charts.rows (coordinates u k) (rawRow k r (Wire.seedRoot c)) R.val))
        (BEEP.floor k 0)) := by
  refine seed_assigned (coordinates u k) hm hr R.val clean size sep query hist root cut f ?_
  intro pre tail eq mem
  have hp := not_fullBad_of_append (not_fullBad_of_append (eq ▸ clean :
    ¬FullBad ((pre ++ [(s.query,s.draw 0)]) ++ tail)))
  have tag := RootIn.classify (k := k) (root := Wire.seedRoot c) mem hp
  rw [select,seedPlan,query,Wire.seed_suffix c size,tag]
  rw [dite_eq_left hm,dite_eq_left hr,chartAt_slot]

end
end Packed674.Machine

end ScopePackedSeedPlan

section ScopePackedHistoryBack


namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.Bip Lvm6 Lvm6.V Lvm6.UnifiedPot
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7000

variable {L t : Log} {q : ByteArray} {a s : Digest}

def Seen (t : Log) (a : Digest) := ∃ q, (q,a) ∈ t

theorem History.sub (h : History L q t) : ∀ e ∈ t, e ∈ L := by
  induction h with
  | start mem _ _ => simpa
  | next _ mem _ ih => exact List.forall_mem_cons.mpr ⟨mem,ih⟩

theorem History.parent (h : History L q t) (b : ByteArray)
    (e : (digestBytes s ++ b,a) ∈ t) : Seen t s := by
  induction h with
  | start mem ver cap =>
    have eq := congrArg (fun z : ByteArray × Digest => z.1.size) (List.mem_singleton.mp e)
    have size : (digestBytes s).size = 32 := s.size_toArray
    change (digestBytes s ++ b).size = q0Q.size at eq
    rw [ByteArray.size_append,size,show q0Q.size = 7 by decide] at eq
    omega
  | next past mem cap ih =>
    rcases List.mem_cons.mp e with he|he
    · have eq := congrArg Prod.fst he
      cases past with
      | start hm _ _ =>
        have same := (previous_eq eq).1
        subst s
        exact ⟨_,List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩
      | next _ hm _ =>
        have same := (previous_eq eq).1
        subst s
        exact ⟨_,List.mem_cons_of_mem _ List.mem_cons_self⟩
    · obtain ⟨p,hp⟩ := ih he
      exact ⟨p,List.mem_cons_of_mem _ hp⟩

theorem History.back (h : History L q t) (clean : ¬FullBad L) (b : ByteArray)
    (mem : (digestBytes s ++ b,a) ∈ L) (seen : Seen t a) :
    Seen t s ∧ (t.find? (fun x => decide (x.1 = digestBytes s ++ b))) =
      some (digestBytes s ++ b,a) := by
  obtain ⟨r,hr⟩ := seen
  have nd : (L.map Prod.snd).Nodup := Classical.byContradiction fun e => clean (.inr (.inl e))
  have same := List.inj_on_of_nodup_map nd (h.sub _ hr) mem rfl
  rw [same] at hr
  refine ⟨h.parent b hr,?_⟩
  have unique : (L.map Prod.fst).Nodup := Classical.byContradiction fun e => clean (.inl e)
  cases eq : t.find? (fun x => decide (x.1 = digestBytes s ++ b)) with
  | none => exact False.elim (by simpa using List.find?_eq_none.mp eq _ hr)
  | some z =>
    have hv := List.find?_some eq
    simp only [decide_eq_true_eq] at hv
    exact congrArg some (List.inj_on_of_nodup_map unique (h.sub _ (List.mem_of_find?_eq_some eq)) mem hv)

end Packed674.Machine

end ScopePackedHistoryBack

section ScopePackedBEEPViews


namespace Packed674.BEEP
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.Balanced LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Machine Basis Adaptive
open scoped Classical
noncomputable section
set_option maxHeartbeats 450000
set_option maxRecDepth 7000

def middleView (c : Block) (poly : Array FE2) := message (2^(4+7)) (woven c.alphas (highE poly))

def baseView (b c : Block) (poly : Array FE2) :=
  message (2^(4+(4+7))) (woven b.alphas (woven c.alphas (highE poly)))

theorem suffix_alpha (alphas : Array FE2) (front ws : List FE2)
    (same : alphas.toList = front ++ ws) (size : front.length+ws.length = 12)
    (i : Nat) (hi : i < ws.length) :
    alphas[12-ws.length+i]! = ws.getD i 0 := by
  rw [← Array.getElem!_toList,same,show 12-ws.length+i = front.length+i by omega,
    getElem!_pos _ _ (by simp; omega),List.getElem_append_right (by omega),List.getD_eq_getElem?_getD,
    getElem?_pos ws i hi,Option.getD_some]
  simp

theorem middle_term (a b c : Block) (alphas poly : Array FE2) (hp : 128 ≤ poly.size)
    (ha : alphas.toList = a.alphas ++ b.alphas ++ c.alphas) (z r : FE2) :
    (Term.final ⟨z,r,4⟩ alphas poly).toE2 = r.toE2 * (middleView c poly).eval z.toE2 := by
  rw [terminal_term _ _ _ hp c.alphas rfl (by simp [Block.alphas])
    (suffix_alpha alphas _ _ ha (by simp [Block.alphas])),middleView,← restricted_zero,
    restricted_woven _ _ _ (by decide) _ rfl]

theorem base_term (a b c : Block) (alphas poly : Array FE2) (hp : 128 ≤ poly.size)
    (ha : alphas.toList = a.alphas ++ b.alphas ++ c.alphas) (z r : FE2) :
    (Term.final ⟨z,r,8⟩ alphas poly).toE2 = r.toE2 * (baseView b c poly).eval z.toE2 := by
  rw [List.append_assoc] at ha
  rw [terminal_term _ _ _ hp (b.alphas++c.alphas) rfl (by simp [Block.alphas])
    (suffix_alpha alphas _ _ ha (by simp [Block.alphas])),baseView,← restricted_zero,
    restricted_woven _ _ _ (by decide) _ rfl,restricted_woven _ _ _ (by decide) _ rfl,
    laneScale_append,mul_assoc]
  rfl

end
end Packed674.BEEP

end ScopePackedBEEPViews

section ScopePackedBEEPFeed


namespace Packed674.BEEP
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm6 Lvm6.Balanced Adaptive
open Machine Machine.Future Wire Adaptive.DensePruning LeanVM.Parameters
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 7000

variable {k : Fin 3} (x : Position k → Word)

abbrev Feed (m : Nat) := Log → ByteArray → Log → LayerState x m × List Packed674.Sample

def advanceFeed {m : Nat} (j n : Nat) (f : Feed x (m+1)) : Feed x m := fun pre q t =>
  let z := behind (n+4) t
  let a := f pre z.1.query z.2
  let r : Round (n+2) := restore j a.2 z.1
  (next x j a.1 r,r.out ++ [r.fresh (pending (j+1) q)])

theorem advanceFeed_eq {m j n : Nat} {f : Feed x (m+1)} {s : LayerState x (m+1)}
    {r : Round (n+2)} {u v : Cursor} {L pre t : Log} {ss : Array Packed674.Sample}
    (h : r.Layout L j u v ss) (a : f pre r.segment.query t = (s,r.data.cs))
    {q : ByteArray} (b : pending (j+1) q = v.pending) :
    advanceFeed x j n f pre q (trail r.segment.query t r.segment.draw) =
      (next x j s r,r.out ++ [r.fresh v.pending]) := by
  unfold advanceFeed
  rw [behind_trail]
  simp only [a,h.restores,b]

variable (f : Feed x 4)

def feed₁ := advanceFeed x 0 2 f
def feed₂ := advanceFeed x 1 1 (feed₁ x f)
def feed₃ := advanceFeed x 2 0 (feed₂ x f)

def foldTest₀ : Dispatch := fun pre q t =>
  let a := f pre q t
  let d := data a.2.toArray (payload 0 q)
  Test.fields (priceAt (tree k) 0) (event₀ x a.1 d) (event₀_card x _ _)

def foldTest₁ : Dispatch := fun pre q t =>
  let a := feed₁ x f pre q t
  let d := data a.2.toArray (payload 1 q)
  Test.fields (priceAt (tree k) 1) (event₁ x a.1 d) (event₁_card x _ _)

def foldTest₂ : Dispatch := fun pre q t =>
  let a := feed₂ x f pre q t
  let d := data a.2.toArray (payload 2 q)
  Test.fields (priceAt (tree k) 2) (event₂ x a.1 d) (event₂_card x _ _)

def foldTest₃ : Dispatch := fun pre q t =>
  let a := feed₃ x f pre q t
  let d := data a.2.toArray (payload 3 q)
  Test.fields (priceAt (tree k) 3) (event₃ x a.1 d) (event₃_card x _ _)

def foldTest (j : Fin 4) : Dispatch :=
  ![foldTest₀ x f,foldTest₁ x f,foldTest₂ x f,foldTest₃ x f] j

end
end Packed674.BEEP

end ScopePackedBEEPFeed

section ScopePackedBEEPCounts



namespace Packed674.BEEP
open RecursionFast Lvm Lvm.FS LeanVM.Parameters Lvm6.Balanced
open Machine Wire
local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind
set_option maxRecDepth 7000
set_option maxHeartbeats 550000
open scoped Classical
noncomputable section

variable {L : Log} {c t : Cursor}

theorem seed_count (js : List Nat) (ss out : Array Packed674.Sample)
    (h : Success L (forIn js ss seedStep) c out t) : out.size = ss.size + js.length := by
  induction js generalizing c ss with
  | nil => rw [List.forIn_nil] at h; obtain ⟨rfl,_⟩ := pure_ok h; simp
  | cons j js ih =>
    rw [List.forIn_cons] at h
    obtain ⟨v,u,hv,rest⟩ := success_bind h
    unfold seedStep at hv
    obtain ⟨_,_,_,hv⟩ := success_bind hv
    obtain ⟨a,_,_,ret⟩ := success_bind hv
    obtain ⟨rfl,_⟩ := pure_ok ret
    rw [ih (ss.push a) rest,Array.size_push,List.length_cons]
    omega

theorem seed_size {l : Layer} {initial : Digest × Array Packed674.Sample}
    (h : Success L (Wire.seed l) c initial t) : initial.2.size = 6 := by
  unfold Wire.seed at h
  obtain ⟨_,_,_,h⟩ := success_bind h
  obtain ⟨_,_,_,h⟩ := success_bind h
  obtain ⟨a,_,_,h⟩ := success_bind h
  obtain ⟨ss,_,loop,h⟩ := success_bind h
  obtain ⟨out,_,fields,ret⟩ := success_bind h
  obtain ⟨rfl,_⟩ := pure_ok ret
  change Success L (forIn [:5] #[a] seedStep) _ ss _ at loop
  change Success L (forIn [:6] ss putTarget) _ out _ at fields
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at loop fields
  have count := seed_count _ _ _ loop
  have eq := congrArg List.length (put_targets _ _ _ fields).2
  simp only [List.length_map,Array.length_toList] at eq
  change out.size = 6
  rw [eq,count]
  rfl

theorem evidence_count {l : Layer} {root : Digest} {cs : Array (FE2 × FE2)} {poly : Array FE2}
    {ps : List Nat} {ss out : Array Packed674.Sample}
    (ev : Evidence l root L cs poly ps c ss out) : out.size ≤ ss.size + ps.length := by
  induction ev with
  | done => simp
  | step _ _ _ _ ih =>
    unfold collect at ih
    split at ih <;> simp only [Array.size_push,List.length_cons] at * <;> omega

theorem round_count {j price : Nat} {s : RState} {out : ForInStep RState}
    (h : Success L (roundStep price s) c out t) (range : s.2.2.2 = [j:4]) (small : j < 4) :
    ∃ z, out = .yield z ∧ z.2.2.2 = [j+1:4] ∧ z.2.1.size = s.2.1.size + if j < 3 then 1 else 0 := by
  have nxt : Std.Stream.next? s.2.2.2 = some (j,[j+1:4]) := by
    rw [range]
    interval_cases j <;> rfl
  unfold roundStep at h
  simp only [nxt] at h
  obtain ⟨_,_,_,h⟩ := success_bind h
  obtain ⟨_,_,_,h⟩ := success_bind h
  obtain ⟨_,_,_,h⟩ := success_bind h
  by_cases lt : j < 3
  · rw [ite_eq_left lt] at h
    obtain ⟨_,_,_,h⟩ := success_bind h
    obtain ⟨_,_,_,h⟩ := success_bind h
    obtain ⟨_,_,_,ret⟩ := success_bind h
    obtain ⟨rfl,_⟩ := pure_ok ret
    exact ⟨_,rfl,rfl,by simp [lt]⟩
  · rw [ite_eq_right lt] at h
    obtain ⟨rfl,_⟩ := pure_ok h
    exact ⟨_,rfl,rfl,by simp [lt]⟩

theorem folds_count {l : Layer} {cs : Array (FE2 × FE2)} {ss samples : Array Packed674.Sample}
    {y target : FE2} (h : Success L (folds l samples target) c (cs,ss,y) t) :
    ss.size = samples.size + 3 := by
  unfold folds at h
  obtain ⟨out,last,loop,ret⟩ := success_bind h
  change Success L (forIn (Wire.prices l) (#[],samples,target,[:4]) roundStep) c out last at loop
  rw [← Array.forIn_toList,price_list,List.forIn_cons] at loop
  obtain ⟨_,_,h₀,loop⟩ := success_bind loop
  obtain ⟨s₀,rfl,a₀,p₀⟩ := round_count h₀ (j:=0) rfl (by decide)
  dsimp only at loop
  rw [List.forIn_cons] at loop
  obtain ⟨_,_,h₁,loop⟩ := success_bind loop
  obtain ⟨s₁,rfl,a₁,p₁⟩ := round_count h₁ a₀ (by decide)
  dsimp only at loop
  rw [List.forIn_cons] at loop
  obtain ⟨_,_,h₂,loop⟩ := success_bind loop
  obtain ⟨s₂,rfl,a₂,p₂⟩ := round_count h₂ a₁ (by decide)
  dsimp only at loop
  rw [List.forIn_cons] at loop
  obtain ⟨_,_,h₃,loop⟩ := success_bind loop
  obtain ⟨s₃,rfl,_,p₃⟩ := round_count h₃ a₂ (by decide)
  dsimp only at loop
  rw [List.forIn_nil] at loop
  obtain ⟨rfl,_⟩ := pure_ok loop
  have st : ss = out.2.1 := congrArg (fun z => z.2.1) (pure_ok ret).1
  rw [st,p₃,p₂,p₁,p₀]
  rfl

theorem switch_price {l : Layer} {cs : Array (FE2 × FE2)} {ss samples : Array Packed674.Sample}
    {y target : FE2} (h : Success L (folds l samples target) c (cs,ss,y) t)
    (len : samples.size = 6) {root : Digest} {poly : Array FE2} {ps : List Nat}
    {u : Cursor} {rows : Array Packed674.Sample} (hp : ps.length = l.draws)
    (ev : Evidence l root L cs poly ps u #[] rows)
    (x : E2) (T : Polynomial E2) :
    (switchEvent x T (ss ++ rows).toList).card * 2^128 ≤ (9+l.draws) * (2^128)^1 := by
  apply switch_count
  have count := evidence_count ev
  simp only [Array.size_empty,hp] at count
  rw [Array.length_toList,Array.size_append,folds_count h,len]
  omega

end
end Packed674.BEEP

end ScopePackedBEEPCounts

section ScopePackedHistoryDrive



namespace Packed674.Front
open Machine Lvm.FS
open RecursionFast Lvm Lvm.T Lvm6 Lvm6.V Lvm6.CompactB
set_option maxRecDepth 10000
set_option maxHeartbeats 450000

variable {L : Log} (π : ByteArray)

def Replays (L : Log) (f : NStep) : Prop :=
  ∀ s k, (f s k).runLog L = some true →
    ∃ t, (k t).runLog L = some true ∧
      ∀ R q, History L q R → ¬FullBad L → Seen R t.st →
        Seen R s.st ∧ ∀ k' : NS → OProg Bool, (f s k').runLog R = (k' t).runLog R

theorem seq_replays {f g : NStep} (hf : Replays L f) (hg : Replays L g) :
    Replays L ((PN π []).seq f g) := by
  intro s k h
  obtain ⟨u,hu,hr⟩ := hf s (fun t => g t k) h
  obtain ⟨v,hv,hs⟩ := hg u k hu
  refine ⟨v,hv,?_⟩
  intro R q hist clean seen
  obtain ⟨mid,b⟩ := hs R q hist clean seen
  obtain ⟨start,a⟩ := hr R q hist clean mid
  exact ⟨start,fun k' => (a (fun t => g t k')).trans (b k')⟩

theorem read_replays (n : Nat) : Replays L ((PN π []).rd n) := by
  intro s k h
  simp only [PN] at h ⊢
  split at h
  · cases h
  next ok => exact ⟨_,h,fun _ _ _ _ seen => ⟨seen,fun _ => by rw [ite_eq_right ok]⟩⟩

theorem draw_replays (test upd) : Replays L ((PN π []).draw test upd) := by
  intro s k h
  simp only [PN] at h ⊢
  split at h
  next ok =>
    rw [OProg.runLog] at h
    cases he : L.find? (fun x => decide (x.1 = digestBytes s.st ++ s.buf)) with
    | none => simp [he] at h
    | some x =>
      have hm := List.mem_of_find?_eq_some he
      have eq := List.find?_some he
      simp at eq
      simp only [he,Option.bind_some] at h
      split at h
      next check =>
        refine ⟨_,h,?_⟩
        intro R q hist clean seen
        obtain ⟨r,d⟩ := x
        change r = _ at eq
        subst r
        obtain ⟨ha,hb⟩ := hist.back clean s.buf hm seen
        refine ⟨ha,fun k' => ?_⟩
        simp only [ite_eq_left ok,OProg.runLog,hb,Option.bind_some,ite_eq_left check]
      next => cases h
  next => cases h

theorem rep_replays {f : NStep} (h : Replays L f) : ∀ n, Replays L ((PN π []).rep f n)
  | 0 => fun s _ e => ⟨s,e,fun _ _ _ _ seen => ⟨seen,fun _ => rfl⟩⟩
  | n+1 => seq_replays π h (rep_replays h n)

theorem item_replays (it : V.Item) (hi : simple it) : Replays L ((PN π []).item [] it) := by
  cases it with
  | E k => exact rep_replays π (read_replays π 16) k
  | K k => exact rep_replays π (read_replays π 8) k
  | G g => exact seq_replays π (read_replays π 8) (draw_replays π (pw g) keepPs)
  | D k => exact rep_replays π (draw_replays π tt keepPs) k
  | B => exact draw_replays π tt keepPs
  | _ => cases hi

theorem walk_replays : ∀ items, items.all simple → Replays L (driveN π [] items)
  | [],_ => fun s _ e => ⟨s,e,fun _ _ _ _ seen => ⟨seen,fun _ => rfl⟩⟩
  | i::is,h => by
    rw [List.all_cons] at h
    obtain ⟨hi,hs⟩ := Bool.and_eq_true_iff.mp h
    exact seq_replays π (item_replays π i hi) (walk_replays is hs)


open scoped Classical
theorem drive_replay {R : Log} {q : ByteArray} (hist : History L q R) (clean : ¬FullBad L)
    {s last : NS} (seen : Seen R last.st)
    (drive : ∀ k : NS → OProg Bool, (k last).runLog L = some true →
      (driveN π [] schedule s k).runLog L = some true) :
    Seen R s.st ∧ ∀ k : NS → OProg Bool, (driveN π [] schedule s k).runLog R = (k last).runLog R := by
  let k := fun t : NS => OProg.ret (decide (t = last))
  obtain ⟨v,hv,hr⟩ := walk_replays π schedule simple_schedule s k (drive k (by simp [k,OProg.runLog]))
  simp [k,OProg.runLog] at hv
  subst v
  exact hr R q hist clean seen

end Packed674.Front

end ScopePackedHistoryDrive

section ScopePackedBEEPTransfer


namespace Packed674.BEEP
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.Balanced LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Machine Basis Adaptive
open scoped Classical
noncomputable section
set_option maxHeartbeats 450000
set_option maxRecDepth 7000

abbrev Weight := Tup E2 4 →ₗ[E2] E2

def transmit (n : Nat) (W : Weight) (a : Block) (r : FE2) (ss : List Check) : Weight :=
  transfer (lowRecode 4 n (2^(4+n))) (projected a W) r.toE2 ss

def weighted (r : FE2) (ss : List Check) (T : E2[X]) :=
  r.toE2 * (batchPoly (fun s => T.eval s.z.toE2) ss).eval r.toE2

theorem middle_project (W : Weight) (b c : Block) (r : FE2) (ss : List Check) (poly : Array FE2) :
    projected c (transmit 7 W b r ss) (terminalPoly poly) =
      projected b W (middleView c poly) + weighted r ss (middleView c poly) := by
  rw [projected_expand,transmit,transfer_eval]
  have e : lowRecode 4 7 (2^(4+7)) (fun v => laneProduct c.alphas v • terminalPoly poly) =
      middleView c poly := recode_lane 7 (by decide) (by decide) (highE poly) _
  rw [e,batchWith,eval_add,eval_C,eval_mul,eval_X]
  rfl

theorem base_project (W : Weight) (a b c : Block) (r : FE2) (ss : List Check) (poly : Array FE2) :
    projected b (transmit 11 W a r ss) (middleView c poly) =
      projected a W (baseView b c poly) + weighted r ss (baseView b c poly) := by
  rw [projected_expand,transmit,transfer_eval]
  have e : lowRecode 4 11 (2^(4+11)) (fun v => laneProduct b.alphas v • middleView c poly) =
      baseView b c poly := recode_exact 11 (by decide) (woven c.alphas (highE poly)) _
  rw [e,batchWith,eval_add,eval_C,eval_mul,eval_X]
  rfl

def finalSum (alphas poly : Array FE2) (ts : Array Term) :=
  (ts.toList.map fun t => (t.final alphas poly).toE2).sum

theorem final_sum_read (n : Nat) (r : FE2) (tail : Array FE2) (ss : List Check) (st : MixState)
    (alphas poly : Array FE2) (T : E2[X])
    (evalTerm : ∀ z u, (Term.final ⟨z,u,n-7⟩ alphas poly).toE2 = u.toE2 * T.eval z.toE2) :
    finalSum alphas poly (ss.foldl (mixStep n r tail) st).2.1 =
      finalSum alphas poly st.2.1 + st.2.2.toE2 * (batchPoly (fun s => T.eval s.z.toE2) ss).eval r.toE2 := by
  induction ss generalizing st with
  | nil => simp [batchPoly]
  | cons s ss ih =>
    rw [List.foldl_cons,ih]
    simp only [mixStep,finalSum,Array.toList_push,List.map_append,List.map_cons,List.map_nil,
      List.sum_append,List.sum_singleton,evalTerm,FE2.fe2_mul_eq,batchPoly,eval_add,eval_C,eval_mul,eval_X]
    ring

theorem terminal_projection (W : Weight) (a b c : Block) (r s t u : FE2)
    (p q : Array FE2) (xs ys : List Check) (alphas poly : Array FE2)
    (hp : 128 ≤ poly.size) (ha : alphas.toList = a.alphas ++ b.alphas ++ c.alphas) :
    projected c (transmit 7 (transmit 11 W a r xs) b s ys) (terminalPoly poly) =
      projected a W (baseView b c poly) +
        finalSum alphas poly (mix 11 s q u (mix 15 r p t #[] xs).2.1 ys).2.1 := by
  rw [middle_project,base_project,mix,
    final_sum_read 11 s q ys _ alphas poly (middleView c poly) (middle_term a b c alphas poly hp ha),mix,
    final_sum_read 15 r p xs _ alphas poly (baseView b c poly) (base_term a b c alphas poly hp ha)]
  simp [finalSum,weighted,add_assoc]

end
end Packed674.BEEP

end ScopePackedBEEPTransfer

section ScopePackedBEEPPost


namespace Packed674.BEEP
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm6 Lvm6.Balanced Adaptive
open Machine Machine.Future Wire Adaptive.DensePruning LeanVM.Parameters
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 7000

variable {n : Nat} {q p : ByteArray} {L t : Log} {x : Draw n}

theorem prior_history (h : History L p (trail q t x)) (ne : t ≠ []) (pos : 0 < n) :
    History L q t := by
  induction n generalizing q t p with
  | zero => omega
  | succ n ih =>
    rw [trail] at h
    have hist : ∃ z, History L z ((q,x 0)::t) := by
      cases n with
      | zero => rw [trail] at h; exact ⟨_,h⟩
      | succ n => exact ⟨_,ih h (by simp) (by omega)⟩
    obtain ⟨z,hz⟩ := hist
    cases hz with
    | start => contradiction
    | next prev _ _ => exact prev

theorem history_nonempty (h : History L q t) : t ≠ [] := by cases h <;> simp

variable {k : Fin 3} (z : Position k → Word) (f : Feed z 4)

def roundStart : Fin 4 → Nat := ![0,6,11,15]

def Posts (g : Dispatch) (start : Nat) : Prop :=
  ∀ (i : Fin 4) pre q t, t.length = start + roundStart i →
    g pre q t = foldTest z f i pre q t

def Reads {m : Nat} (a : Feed z m) (q : ByteArray) (t : Log) (s : LayerState z m)
    (cs : List Packed674.Sample) (L : Log) : Prop :=
  ∀ pre tail, L = pre ++ tail → History pre q t → a pre q t = (s,cs)

theorem Reads.nextRound {m j n : Nat} {a : Feed z (m+1)} {s : LayerState z (m+1)}
    {r : Round (n+2)} {u v : Cursor} {ss : Array Packed674.Sample}
    (h : Reads z a r.segment.query t s r.data.cs L) (layout : r.Layout L j u v ss)
    (ne : t ≠ []) {q : ByteArray} (b : pending (j+1) q = v.pending) :
    Reads z (advanceFeed z j n a) q (trail r.segment.query t r.segment.draw)
      (next z j s r) (r.out ++ [r.fresh v.pending]) L := by
  intro pre tail eq hist
  exact advanceFeed_eq z layout (h _ _ eq (prior_history hist ne (by omega))) b

end
end Packed674.BEEP

end ScopePackedBEEPPost

section ScopePackedBEEPRequired


namespace Packed674.Wire
open RecursionFast Lvm Packed674.Machine
local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind

set_option maxRecDepth 8000
set_option maxHeartbeats 550000
variable {L : Log} {c t : Cursor}

def termAction (alphas poly : Array FE2) (term : Term) (w : FE2) : Read (ForInStep FE2) :=
  pure (.yield (w + term.final alphas poly))

theorem term_sum {alphas poly : Array FE2} {xs : Array Term} {a b : FE2}
    (h : Success L (forIn xs a (termAction alphas poly)) c b t) :
    b.toE2 = a.toE2 + (xs.toList.map fun term => (term.final alphas poly).toE2).sum := by
  rw [← Array.forIn_toList] at h
  generalize xs.toList = ys at h ⊢
  induction ys generalizing c a with
  | nil =>
    rw [List.forIn_nil] at h
    obtain ⟨rfl,_⟩ := pure_ok h
    simp
  | cons y ys ih =>
    rw [List.forIn_cons] at h
    obtain ⟨step,u,hu,rest⟩ := success_bind h
    unfold termAction at hu
    obtain ⟨rfl,_⟩ := pure_ok hu
    dsimp only at rest
    rw [ih rest,List.map_cons,List.sum_cons,FE2.toE2_add,add_assoc]

theorem stages_required {target : FE2} {initial : Digest × Array Sample} {sizes : Array Nat} {eq : Equation}
    (h : Success L (opening target initial) c (sizes,eq) t) :
    ∃ answers u v a b z i j k, Success L (takeBytes 48) c answers u ∧
      Success L (group 4) u eq.lambda v ∧
      Success L (stage .first (initial,initialTarget target
        (Array.ofFn fun i : Fin 3 => readE answers (16*i.val)) eq.lambda,#[],#[],#[],#[])) v (.yield a) i ∧
      Success L (stage .middle a) i (.yield b) j ∧
      Success L (stage .last b) j (.yield z) k ∧
      sizes = z.2.2.1 ∧ eq.alphas = z.2.2.2.1 ∧ eq.poly = z.2.2.2.2.2.extract 0 128 ∧
      eq.required.toE2 = z.2.1.toE2 + (z.2.2.2.2.1.toList.map fun term =>
        (term.final z.2.2.2.1 z.2.2.2.2.2).toE2).sum := by
  unfold opening at h
  obtain ⟨answers,u,hu,h⟩ := success_bind h
  obtain ⟨mix,v,hv,h⟩ := success_bind h
  obtain ⟨endState,k,loop,h⟩ := success_bind h
  obtain ⟨last,w,get,h⟩ := success_bind h
  obtain ⟨_,_,guarded,h⟩ := success_bind h
  obtain ⟨req,_,lastLoop,ret⟩ := success_bind h
  change some (some k,k) = some (some last,w) at get
  cases get
  change Success L (forIn [Layer.first,.middle,.last] (initial,initialTarget target
    (Array.ofFn fun i : Fin 3 => readE answers (16*i.val)) mix,#[],#[],#[],#[]) stage) v endState k at loop
  rw [List.forIn_cons] at loop
  obtain ⟨x,i,hi,loop⟩ := success_bind loop
  obtain ⟨a,rfl⟩ := stage_yields hi
  dsimp only at loop
  rw [List.forIn_cons] at loop
  obtain ⟨x,j,hj,loop⟩ := success_bind loop
  obtain ⟨b,rfl⟩ := stage_yields hj
  dsimp only at loop
  rw [List.forIn_cons] at loop
  obtain ⟨x,f,hf,loop⟩ := success_bind loop
  obtain ⟨z,rfl⟩ := stage_yields hf
  dsimp only at loop
  rw [List.forIn_nil] at loop
  obtain ⟨rfl,rfl⟩ := pure_ok loop
  have e := (pure_ok ret).1
  cases e
  exact ⟨answers,u,v,a,b,_,i,j,_,hu,hv,hi,hj,hf,rfl,rfl,rfl,term_sum lastLoop⟩

end Packed674.Wire

end ScopePackedBEEPRequired

section ScopePackedBEEPIgnore


namespace Packed674.BEEP
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.Balanced LeanVM.Parameters Polynomial Finset
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Machine Basis Adaptive
open scoped Classical
noncomputable section
set_option maxHeartbeats 450000
set_option maxRecDepth 7000

def Ignores (n : Nat) (W : Weight) :=
  ∀ (v : Nat → E2) (w : (Fin 4 → Bool) → E2),
    W (fun i => w i • message (2^n+4) v) = W (fun i => w i • message (2^n) v)

theorem transmit_ignores (n : Nat) (hn : n ≤ 16) (hs : 4 ≤ 2^n) (W : Weight)
    (b : Block) (r : FE2) (ss : List Check) : Ignores n (transmit n W b r ss) := by
  intro v w
  rw [transmit,transfer_eval,transfer_eval,recode_lane n hn hs,recode_exact n hn]

theorem low_truncate (k : Fin 3) (hk : k ≠ 2) (lo hi : Nat → E2) :
    message (2^bits k) (messageInput k lo hi) = message (2^bits k) lo := by
  unfold message
  refine sum_congr rfl fun i h => ?_
  have hi := mem_range.mp h
  simp [messageInput,lowCount,hk,dim,hi]

theorem projected_low (k : Fin 3) (hk : k ≠ 2) (b : Block) (W : Weight) (hw : Ignores (bits k) W)
    (lo hi : Nat → E2) :
    projected b W (polynomial k lo hi) = projected b W (message (2^bits k) lo) := by
  rw [polynomial_eq,show supplied k = 2^bits k+4 by simp [supplied,highCount,lowCount,hk,dim],
    projected_expand,projected_expand,hw,low_truncate k hk]

theorem lower_unbatch (k l : Fin 3) (hk : k ≠ 2) (dims : bits k = 4+bits l)
    (a : Block) (W : Weight) (hw : Ignores (bits k) W) (T : Tup E2 4)
    (r t : FE2) (tail : Array FE2) (terms : Array Term) (ss rows : Array Check)
    (safe : (fun _ => r.toE2) ∉ switchEvent
      (projected a W (polynomial k (interleaved l T) (highE tail)) - t.toE2)
      (polynomial k (interleaved l T) (highE tail)) (ss++rows).toList)
    (eq : transmit (bits l) W a r (ss++rows).toList T =
      (mix (bits k) r tail t terms (ss++rows).toList).1.toE2) :
    projected a W (polynomial k (interleaved l T) (highE tail)) = t.toE2 ∧
    passes ss.toList (m := 0) (fun _ => polynomial k (interleaved l T) (highE tail)) ∧
    ∀ s ∈ rows.toList, s.target.toE2 = (polynomial k (interleaved l T) (highE tail)).eval s.z.toE2 := by
  rw [transmit,transfer_message,← dims,← projected_low k hk a W hw _ (highE tail)] at eq
  exact unbatch k hk r t tail terms ss rows _ _ safe eq

end
end Packed674.BEEP

end ScopePackedBEEPIgnore

section ScopePackedBEEPAssign


namespace Packed674.BEEP
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm6 Lvm6.Balanced Adaptive
open Machine Machine.Future Wire Adaptive.DensePruning LeanVM.Parameters
open scoped Classical
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 7000

variable {k : Fin 3} (x : Position k → Word) {f : Feed x 4} {g : Dispatch}
variable {L t : Log} {c u : Cursor} {ss : Array Packed674.Sample} {b : Block} {s : LayerState x 4}

def RoundsAssigned (L : Log) (p : Plan) (s : LayerState x 4) (b : Block) : Prop :=
  let v₁ := next x 0 s b.first
  let v₂ := next x 1 v₁ b.second
  let v₃ := next x 2 v₂ b.third
  b.first.segment.Assigned L p (priceAt (tree k) 0) (event₀ x s b.first.data) ∧
  b.second.segment.Assigned L p (priceAt (tree k) 1) (event₁ x v₁ b.second.data) ∧
  b.third.segment.Assigned L p (priceAt (tree k) 2) (event₂ x v₂ b.third.data) ∧
  b.last.segment.Assigned L p (priceAt (tree k) 3) (event₃ x v₃ b.last.data)

theorem Round.Layout.separate {n j : Nat} {e : Round n} (h : e.Layout L j c u ss)
    (len : c.pending.size % 8 = 0) : e.segment.query.size ≠ 69 ∧ e.segment.query.size ≠ 261 := by
  obtain ⟨v,a,hv,ha,eq,_⟩ := h.payload
  simp only [eq,ByteArray.size_append,hv,ha,show (digestBytes c.st).size = 32 from c.st.size_toArray]
  omega

theorem rounds_assigned (clean : ¬FullBad L) (empty : c.pending = .empty) (layout : b.Layout L c u ss)
    (hist : History L b.first.segment.query t) (post : Posts x f g t.length)
    (ready : Reads x f b.first.segment.query t s b.first.data.cs L) :
    RoundsAssigned x L (schedule (demands g)) s b := by
  obtain ⟨i,j,l,ss₁,ss₂,ss₃,r₀,r₁,r₂,r₃,i16,j16,l16,_,e₁,e₂,e₃⟩ := layout
  have h₁ := r₁.later i16 (by decide) (prev := b.first.segment) r₀.finish hist
  have h₂ := r₂.later j16 (by decide) (prev := b.second.segment) r₁.finish h₁
  have h₃ := r₃.later l16 (by decide) (prev := b.third.segment) r₂.finish h₂
  have a₁ := Reads.nextRound x (n := 2) (r := b.first) ready r₀ (history_nonempty hist) r₁.decode.1
  rw [← e₁] at a₁
  have a₂ := Reads.nextRound x (n := 1) (r := b.second) a₁ r₁ (history_nonempty h₁) r₂.decode.1
  rw [← e₂] at a₂
  have a₃ := Reads.nextRound x (n := 0) (r := b.third) a₂ r₂ (history_nonempty h₂) r₃.decode.1
  rw [← e₃] at a₃
  refine ⟨?_,?_,?_,?_⟩
  · refine History.fields (n := 5) (s := b.first.segment) hist clean g _ _ (r₀.separate (by rw [empty]; decide)) (event₀_card x _ _) ?_
    intro pre tail eq
    have read := ready pre ([(b.first.segment.query,b.first.segment.draw 0)] ++ tail)
      (by rw [← List.append_assoc]; exact eq) (hist.prefix clean eq)
    rw [post 0 _ _ _ (by change _ = t.length+0; rfl)]
    change (foldTest₀ x f _ _ _).run = _
    simp only [foldTest₀,read,r₀.decode.2]
  · refine History.fields (n := 4) (s := b.second.segment) h₁ clean g _ _ (r₁.separate (by rw [i16])) (event₁_card x _ _) ?_
    intro pre tail eq
    have read := a₁ pre ([(b.second.segment.query,b.second.segment.draw 0)] ++ tail)
      (by rw [← List.append_assoc]; exact eq) (h₁.prefix clean eq)
    rw [post 1 _ _ _ (by change _ = t.length+6; simp only [trail_length]; omega)]
    change (foldTest₁ x f _ _ _).run = _
    simp only [foldTest₁,feed₁,read,r₁.decode.2]
  · refine History.fields (n := 3) (s := b.third.segment) h₂ clean g _ _ (r₂.separate (by rw [j16])) (event₂_card x _ _) ?_
    intro pre tail eq
    have read := a₂ pre ([(b.third.segment.query,b.third.segment.draw 0)] ++ tail)
      (by rw [← List.append_assoc]; exact eq) (h₂.prefix clean eq)
    rw [post 2 _ _ _ (by change _ = t.length+11; simp only [trail_length]; omega)]
    change (foldTest₂ x f _ _ _).run = _
    simp only [foldTest₂,feed₂,feed₁,read,r₂.decode.2]
  · refine History.fields (n := 1) (s := b.last.segment) h₃ clean g _ _ (r₃.separate (by rw [l16])) (event₃_card x _ _) ?_
    intro pre tail eq
    have read := a₃ pre ([(b.last.segment.query,b.last.segment.draw 0)] ++ tail)
      (by rw [← List.append_assoc]; exact eq) (h₃.prefix clean eq)
    rw [post 3 _ _ _ (by change _ = t.length+15; simp only [trail_length]; omega)]
    change (foldTest₃ x f _ _ _).run = _
    simp only [foldTest₃,feed₃,feed₂,feed₁,read,r₃.decode.2]

end
end Packed674.BEEP

end ScopePackedBEEPAssign
