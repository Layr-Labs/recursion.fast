import PackedExtChainRecover
import PackedBundle0338
import PackedBundle0339
import PackedBundle0331

section ScopePackedExtChainVirtual


namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

attribute [local irreducible] slots

def virtual (π front : Proof) := virtualPrefix π front ++ π.extract 18264 π.size

theorem virtualPrefix_size {π front : Proof} (hp : 17248 ≤ π.size) (hf : front.size = 7224) :
    (virtualPrefix π front).size = 18264 := by
  simp only [virtualPrefix,ByteArray.size_append,ByteArray.size_extract]; omega

theorem virtual_size {π front : Proof} (hp : 18264 ≤ π.size) (hf : front.size = 7224) :
    (virtual π front).size = π.size := by
  rw [virtual,ByteArray.size_append,virtualPrefix_size (by omega) hf,ByteArray.size_extract]
  omega

/-- Keep the physical length and log pointer on the machine tape. Only
    the fixed-size prefix is used in the chain's target function. -/
def sparseVirtual (π front : Proof) :=
  virtualPrefix (sparseRestore π) front ++ π.extract 18264 π.size

theorem sparse_min (π : Proof) (hp : 17248 ≤ π.size) : 17248 ≤ (sparseRestore π).size := by
  obtain ⟨ha,hb,hc⟩ := sparse_sizes π hp
  simp only [sparseRestore,ByteArray.size_append,ha,hb,hc]
  omega

theorem sparse_answers {π front : Proof} (hp : 17248 ≤ π.size) (hf : front.size = 7224)
    {L : Log} {M : Array Word} (h : Answers L (sparseVirtual π front) M) :
    Answers L (virtual (sparseRestore π) front) M := by
  have len := virtualPrefix_size (sparse_min π hp) hf
  have same : target (sparseVirtual π front) = target (virtual (sparseRestore π) front) := by
    funext p st
    have fit : (span p).1 + (span p).2 ≤
        (virtualPrefix (sparseRestore π) front).size := by
      rw [len]
      exact (span_valid p).2.2
    unfold target
    split
    · rfl
    · rw [piece,piece,sparseVirtual,virtual,
        ByteArray.extract_append_left_exact _ _ _ _ fit,ByteArray.extract_append_left_exact _ _ _ _ fit]
  unfold Answers at h ⊢
  rwa [← same]

theorem recover_sem (c : Digest) (p front : Proof) (L : Log) (s : St)
    (hp : shortFrontBytes + 16 ≤ p.size) (hs : Inv s.M) (hz : denseBase + 2283 ≤ s.M.size)
    (h : Front.expand p = some front) (sz : front.size = 7224) :
    let v := semXIR (extractorInput c p L).toArray recover s
    Dense.virtualOf p v = sparseVirtual p front ∧
    ∀ z, regs ≤ z → (z < denseBase ∨ denseBase + 2283 ≤ z) → rd v.M z = rd s.M z := by
  let I := (extractorInput c p L).toArray
  let v := semXIR I recover s
  have hp' : 17248 ≤ p.size := by unfold shortFrontBytes at hp; omega
  have len := virtualPrefix_size (sparse_min p hp') sz
  have he : Dense.prefixWords v = packBytes (virtualPrefix (sparseRestore p) front).data.toList := by
    apply List.ext_getElem
    · rw [Dense.prefixWords_length,packBytes_length,Array.length_toList,ByteArray.size_data,len]
    intro j hj hk
    rw [Dense.prefixWords_length] at hj
    change j < 2283 at hj
    rw [← List.getD_eq_getElem _ 0 hk,alignedWord _ (by omega),← full_prefix p front hp' h sz,
      extract_unpacked _ _ (by rw [slots_length]; exact hj)]
    simp only [Dense.prefixWords,List.getElem_map,List.getElem_range]
    exact recover_word c p L s hp hs hz hj
  constructor
  · change Dense.virtualOf p v = _
    apply ByteArray.ext
    apply Array.toList_inj.mp
    rw [Dense.virtualOf,he,VTw.wordsBytes_packBytes,VTw.eB]
    have hpad : VTw.pad8 (virtualPrefix (sparseRestore p) front).data.toList.length -
        (virtualPrefix (sparseRestore p) front).data.toList.length = 0 := by
      rw [Array.length_toList,ByteArray.size_data,len]; decide
    simp only [hpad,List.replicate_zero,List.append_nil,bArr,List.toList_toArray,sparseVirtual,
      ByteArray.data_append,Array.toList_append,ByteArray.data_extract,Array.toList_extract,
      List.extract_eq_take_drop,Dense.logicalFrontB]
    rw [List.take_of_length_le (by simp)]
  · intro z hr hn
    rw [recover,semXIR_seq]
    let t := semXIR I (recoverList slots.zipIdx) s
    have ht : Inv t.M := inv_sem I (prefix_fold_wf _) hs
    have fit : crossAddr < t.M.size := by unfold t; rw [size_sem]; unfold crossAddr; omega
    refine ((patch_sem I t ht fit).2 z hr (by unfold crossAddr; omega)).trans ?_
    apply recoverList_other I slots.zipIdx s hs (fits _ hz) z hr
    intro e he
    rw [List.mem_zipIdx_iff_getElem?] at he
    have hi := (List.getElem?_eq_some_iff.mp he).1
    rw [slots_length] at hi
    unfold Dense.denseWordsB at hi
    omega

end Packed674.Machine.Chain

end ScopePackedExtChainVirtual

section ScopePackedExtChainView


namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

structure View (π front v : Proof) : Prop where
  hp : 18264 ≤ π.size
  hf : front.size = 7224
  size : v.size = π.size
  header : v.extract 0 840 = front.extract 0 840
  seed : ∀ a b, 6208 ≤ a → a ≤ b → b ≤ 6344 →
    v.extract (a-5368) (b-5368) = π.extract a b
  body : ∀ a b, 840 ≤ a → a ≤ b → b ≤ 7224 →
    v.extract (a+136) (b+136) = front.extract a b
  disk : ∀ a b, 6344 ≤ a → a ≤ b → b ≤ 17248 →
    v.extract (a+1016) (b+1016) = π.extract a b

theorem extract_inside (π : Proof) (a b x y : Nat) (h1 : a ≤ x) (h2 : x ≤ y) (h3 : y ≤ b)
    (_h4 : b ≤ π.size) : (π.extract a b).extract (x-a) (y-a) = π.extract x y := by
  rw [ByteArray.extract_extract,Nat.add_sub_of_le h1,Nat.add_sub_of_le (h1.trans h2),Nat.min_eq_left h3]

theorem virtual_view {π front : Proof} (hp : 18264 ≤ π.size) (hf : front.size = 7224) :
    View π front (virtual π front) := by
  let a := front.extract 0 840
  let b := π.extract 6208 6344
  let c := front.extract 840 7224
  let d := π.extract 6344 17248
  let r := π.extract 18264 π.size
  have ha : a.size = 840 := by unfold a; rw [ByteArray.size_extract]; omega
  have hb : (a ++ b).size = 976 := by unfold b; rw [ByteArray.size_append,ha,ByteArray.size_extract]; omega
  have hc : (a ++ b ++ c).size = 7360 := by unfold c; rw [ByteArray.size_append,hb,ByteArray.size_extract]; omega
  have hd : (a ++ b ++ c ++ d).size = 18264 := virtualPrefix_size (by omega) hf
  have reduce (i j : Nat) (h : j ≤ 18264) :
      (virtual π front).extract i j = (a ++ b ++ c ++ d).extract i j :=
    ByteArray.extract_append_left_exact (a ++ b ++ c ++ d) r _ _ (by omega)
  refine ⟨hp,hf,virtual_size hp hf,?_,?_,?_,?_⟩
  · rw [reduce _ _ (by decide),ByteArray.extract_append_left_exact _ _ _ _ (by omega),
      ByteArray.extract_append_left_exact _ _ _ _ (by omega),
      ByteArray.extract_append_left_exact _ _ _ _ ha.ge]
    change a.extract 0 840 = a
    rw [← ha,ByteArray.extract_zero_size]
  · intro x y lo xy hi
    rw [reduce _ _ (by omega),ByteArray.extract_append_left_exact _ _ _ _ (by omega),
      ByteArray.extract_append_left_exact _ _ _ _ (by omega),
      ByteArray.extract_append_right_exact _ _ _ _ (by omega),ha,
      show x-5368-840 = x-6208 by omega,show y-5368-840 = y-6208 by omega]
    exact extract_inside π _ _ _ _ lo xy hi (by omega)
  · intro x y lo xy hi
    rw [reduce _ _ (by omega),ByteArray.extract_append_left_exact _ _ _ _ (by omega),
      ByteArray.extract_append_right_exact _ _ _ _ (by omega),hb,
      show x+136-976 = x-840 by omega,show y+136-976 = y-840 by omega]
    exact extract_inside front _ _ _ _ lo xy hi (by omega)
  · intro x y lo xy hi
    rw [reduce _ _ (by omega),ByteArray.extract_append_right_exact _ _ _ _ (by omega),hc,
      show x+1016-7360 = x-6344 by omega,show y+1016-7360 = y-6344 by omega]
    exact extract_inside π _ _ _ _ lo xy hi (by omega)

end Packed674.Machine.Chain

end ScopePackedExtChainView

section ScopePackedExtChainFront




namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.V Lvm6.CompactB Lvm6.Balanced
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

variable {L : Log} {π front v : Proof} {s : NS} {k : NS → OProg Bool} {o b : Nat}

structure Buffered (v : Proof) (s : NS) (o b : Nat) : Prop where
  offset : o = s.off+136
  start : 840 ≤ s.off
  bound : s.off ≤ 7224
  len : b ≤ o
  buf : s.buf = v.extract (o-b) o

theorem read_one (h : View π front v) (hs : Buffered v s o b) (n : Nat)
    (run : ((PN front []).rd n s k).runLog L = some true) :
    ∃ t, (k t).runLog L = some true ∧ Buffered v t (o+n) (b+n) ∧ t.st = s.st := by
  simp only [PN] at run
  split at run
  · cases run
  next room =>
    obtain ⟨eq,start,bound,len,buf⟩ := hs
    have fit : s.off+n ≤ 7224 := by have := h.hf; omega
    refine ⟨_,run,⟨by dsimp; omega,by dsimp; omega,fit,by omega,?_⟩,rfl⟩
    dsimp only
    rw [buf,← h.body s.off (s.off+n) start (by omega) fit,← eq,
      show s.off+n+136 = o+n by omega,Nat.add_sub_add_right,ByteArray.extract_append_extract,
      Nat.min_eq_left (by omega),Nat.max_eq_right (by omega)]

theorem read_many (h : View π front v) (hs : Buffered v s o b) (n count : Nat)
    (run : ((PN front []).rep ((PN front []).rd n) count s k).runLog L = some true) :
    ∃ t, (k t).runLog L = some true ∧ Buffered v t (o+n*count) (b+n*count) ∧ t.st = s.st := by
  induction count generalizing o b s with
  | zero => exact ⟨s,run,by simpa using hs,rfl⟩
  | succ count ih =>
    let f := (PN front []).rd n
    obtain ⟨u,hu,bu,su⟩ := read_one (k := fun t => (PN front []).rep f count t k) h hs n run
    obtain ⟨t,ht,bt,st⟩ := ih bu hu
    refine ⟨t,ht,?_,st.trans su⟩
    rw [Nat.mul_succ,← Nat.add_assoc,← Nat.add_assoc, Nat.add_right_comm o,Nat.add_right_comm b]
    exact bt

theorem draw_one (front : Proof) (hs : Buffered v s o b) (test upd)
    (run : ((PN front []).draw test upd s k).runLog L = some true) :
    ∃ t, (k t).runLog L = some true ∧ Buffered v t o 0 ∧ Route L v [(o-b,b)] s.st t.st := by
  simp only [PN] at run
  split at run
  next ok =>
    rw [OProg.runLog] at run
    cases he : L.find? (fun x => decide (x.1 = digestBytes s.st ++ s.buf)) with
    | none => simp [he] at run
    | some x =>
      have hm := List.mem_of_find?_eq_some he
      have eq := List.find?_some he
      simp at eq
      simp only [he,Option.bind_some] at run
      split at run
      next check =>
        refine ⟨_,run,⟨hs.offset,hs.start,hs.bound,Nat.zero_le _,by simp⟩,Route.one ?_⟩
        have hpiece : piece v (o-b,b) = s.buf := by
          simp only [piece,Nat.sub_add_cancel hs.len,hs.buf]
        rw [hpiece,← eq]
        exact hm
      next => cases run
  next => cases run

theorem draw_rest (front : Proof) (hs : Buffered v s o 0) (n : Nat)
    (run : ((PN front []).rep ((PN front []).draw tt keepPs) n s k).runLog L = some true) :
    ∃ t, (k t).runLog L = some true ∧ Buffered v t o 0 ∧
      Route L v (List.replicate n (o,0)) s.st t.st := by
  induction n generalizing s with
  | zero => exact ⟨_,run,hs,Route.empty⟩
  | succ n ih =>
    let f := (PN front []).draw tt keepPs
    obtain ⟨u,hu,bu,ru⟩ := draw_one (k := fun t => (PN front []).rep f n t k) front hs tt keepPs run
    obtain ⟨t,ht,bt,rt⟩ := ih bu hu
    rw [List.replicate_succ]
    exact ⟨t,ht,bt,ru.append rt⟩

theorem drive_route (h : View π front v) (items : List V.Item) (simple : items.all Front.simple)
    (hs : Buffered v s o b) (run : (driveN front [] items s k).runLog L = some true) :
    ∃ t, (k t).runLog L = some true ∧ Route L v (msgsAux [] items o b) s.st t.st := by
  induction items generalizing s o b with
  | nil => exact ⟨s,run,Route.empty⟩
  | cons i items ih =>
    rw [List.all_cons,Bool.and_eq_true] at simple
    obtain ⟨hi,tail⟩ := simple
    let later := fun t => driveN front [] items t k
    cases i with
    | E n =>
      obtain ⟨u,hu,bu,su⟩ := read_many (k := later) h hs 16 n run
      rw [msgsAux,← su]; exact ih tail bu hu
    | K n =>
      obtain ⟨u,hu,bu,su⟩ := read_many (k := later) h hs 8 n run
      rw [msgsAux,← su]; exact ih tail bu hu
    | G g =>
      obtain ⟨u,hu,bu,su⟩ := read_one (k := fun t => (PN front []).draw (pw g) keepPs t later) h hs 8 run
      obtain ⟨a,ha,ba,ra⟩ := draw_one (k := later) front bu (pw g) keepPs hu
      obtain ⟨t,ht,rt⟩ := ih tail ba ha
      rw [Nat.add_sub_add_right,su] at ra
      rw [msgsAux]
      exact ⟨t,ht,ra.append rt⟩
    | B =>
      obtain ⟨a,ha,ba,ra⟩ := draw_one (k := later) front hs tt keepPs run
      obtain ⟨t,ht,rt⟩ := ih tail ba ha
      rw [msgsAux]
      exact ⟨t,ht,ra.append rt⟩
    | D n =>
      cases n with
      | zero => rw [msgsAux]; exact ih tail hs run
      | succ n =>
        let f := (PN front []).draw tt keepPs
        obtain ⟨a,ha,ba,ra⟩ := draw_one (k := fun t => (PN front []).rep f n t later) front hs tt keepPs run
        obtain ⟨u,hu,bu,ru⟩ := draw_rest (k := later) front ba n ha
        obtain ⟨t,ht,rt⟩ := ih tail bu hu
        rw [msgsAux]
        exact ⟨t,ht,ra.append (ru.append rt)⟩
    | _ => cases hi

theorem front_route (h : View π front v) {u : Wire.Cursor} {last : NS}
    (pending : u.pending = π.extract 6248 6344)
    (drive : ∀ k : NS → OProg Bool, (k last).runLog L = some true →
      (driveN front [] Front.schedule (Front.startState u) k).runLog L = some true) :
    Route L v frontSpans u.st last.st := by
  let k := fun t : NS => OProg.ret (decide (t.st = last.st))
  have run := drive k (by simp [k,OProg.runLog])
  have hs : Buffered v (Front.startState u) 976 96 :=
    ⟨rfl,le_rfl,by change 840 ≤ 7224; decide,by decide,pending.trans (h.seed 6248 6344 (by decide)
      (by decide) (by decide)).symm⟩
  obtain ⟨t,ht,rt⟩ := drive_route h _ Front.simple_schedule hs run
  simp [k,OProg.runLog] at ht
  rw [← ht]
  exact rt

end Packed674.Machine.Chain

end ScopePackedExtChainFront

section ScopePackedExtChainRound



namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced Wire
local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000

structure CursorAt (L : Log) (v π : Proof) (p o b : Nat) (c : Cursor) : Prop where
  state : At L v p c.st
  file : c.pi = π
  pos : c.k = o+b
  pending : c.pending = π.extract o (o+b)

def Queried (L : Log) (v : Proof) (p : Nat) (ab : FE2 × FE2) :=
  ∃ a b, fmAns (target v) zeroDL L p = some a ∧ fmAns (target v) zeroDL L (p+1) = some b ∧
    fieldOf a = ab.1.toE2 ∧ fieldOf b = ab.2.toE2

def restCount (j : Nat) := if j < 3 then 1+(3-j) else 0
def payload (j b : Nat) := b+(10+j)*16+8

variable {L : Log} {c t : Cursor} {π front v : Proof} {p o b : Nat}

theorem round_trace {price j : Nat} {s : RState} {out : ForInStep RState}
    (h : View π front v) (run : Success L (roundStep price s) c out t)
    (range : s.2.2.2 = [j:4]) (small : j < 4)
    (low : 6344 ≤ o) (high : o+payload j b ≤ 17248)
    (fit : Fits p (draws (o+1016) (payload j b) (1+restCount j))) (a : CursorAt L v π p o b c) :
    ∃ z ab, out = .yield z ∧ z.2.2.2 = [j+1:4] ∧ z.1 = s.1.push ab ∧
      Queried L v p ab ∧ CursorAt L v π (p+2+restCount j) (o+payload j b) (if j < 3 then 16 else 0) t := by
  have nxt : Std.Stream.next? s.2.2.2 = some (j,[j+1:4]) := by
    rw [range]
    interval_cases j <;> rfl
  unfold roundStep at run
  simp only [nxt] at run
  obtain ⟨msg,u,hu,run⟩ := success_bind run
  obtain ⟨alpha,w,hw,run⟩ := success_bind run
  obtain ⟨d,r,hd,run⟩ := success_bind run
  obtain ⟨_,rfl,_,rfl⟩ := take_ok hu
  obtain ⟨_,hm,_,eq,hp,hk,he⟩ := group_ok hw
  obtain ⟨mem,rfl⟩ := advance_ok hd
  rw [he,ByteArray.append_empty] at mem
  have body : piece v (o+1016,payload j b) =
      (c.pending ++ c.pi.extract c.k (c.k+(10+j)*16)) ++ c.pi.extract (c.k+(10+j)*16) (c.k+(10+j)*16+8) := by
    dsimp only [piece]
    rw [show o+1016+payload j b = o+payload j b+1016 by omega,
      h.disk _ _ low (by omega) high,a.pending,a.file,a.pos,ByteArray.extract_append_extract,
      Nat.min_eq_left (by omega),Nat.max_eq_right (by omega),ByteArray.extract_append_extract,
      Nat.min_eq_left (by omega),Nat.max_eq_right (by omega)]
    unfold payload; congr 1; omega
  have start := a.state.step fit.head (t := w.st) (by rw [body]; exact hm)
  rw [draws,Nat.add_comm 1,List.replicate_succ] at fit
  have second := start.step fit.tail.head (t := d) (by rw [piece_empty,ByteArray.append_empty]; exact mem)
  have pair : Queried L v p (alpha,readE ⟨d.toArray⟩ 0) :=
    ⟨w.st,d,start.answer,second.answer,eq,rfl⟩
  have pos : w.k = o + payload j b := by
    dsimp only at hk
    unfold payload; rw [hk,a.pos]; omega
  have file : w.pi = π := hp.trans a.file
  split at run
  next lt =>
    obtain ⟨f,x,hx,run⟩ := success_bind run
    obtain ⟨s',e,hs,run⟩ := success_bind run
    obtain ⟨y,q,hy,ret⟩ := success_bind run
    obtain ⟨rfl,rfl⟩ := pure_ok ret
    obtain ⟨logged,rfl⟩ := advance_ok hx
    dsimp only at logged
    rw [ByteArray.append_empty] at logged
    rw [restCount,ite_eq_left lt,Nat.add_comm 1 (3-j),List.replicate_succ] at fit
    have third := second.step fit.tail.tail.head (t := f)
      (by rw [piece_empty,ByteArray.append_empty]; exact logged)
    obtain ⟨route,pe,ke,empty⟩ := sample_route (v := v) hs rfl (o+1016+payload j b)
    have endAt := route _ fit.tail.tail.tail third
    rw [List.length_replicate] at endAt
    unfold field at hy
    obtain ⟨_,_,read,ret⟩ := success_bind hy
    rw [(pure_ok ret).2,(take_ok read).2.2.2]
    refine ⟨_,_,rfl,rfl,rfl,pair,?_⟩
    rw [restCount,ite_eq_left lt,ite_eq_left lt,show p+2+(1+(3-j)) = p+2+1+(3-j) by omega]
    have ep : e.pi = π := pe.trans file
    have ek : e.k = o+payload j b := ke.trans pos
    refine ⟨endAt,ep,by dsimp; rw [ek],?_⟩
    dsimp only
    rw [empty,ByteArray.empty_append,(take_ok read).2.1,ep,ek]
  next ge =>
    obtain ⟨rfl,rfl⟩ := pure_ok run
    refine ⟨_,_,rfl,rfl,rfl,pair,?_⟩
    rw [restCount,ite_eq_right ge,ite_eq_right ge]
    exact ⟨second,file,pos,by simp⟩

end Packed674.Machine.Chain

end ScopePackedExtChainRound

section ScopePackedThree


namespace Packed674.Machine
open RecursionFast Lvm Packed674.Wire
set_option maxRecDepth 8000
set_option maxHeartbeats 440000

theorem LiveTranscript.three {book : Log → Ledger} {L : Log} {vk c : Digest} {pi : Proof}
    (h : LiveTranscript book L vk c pi) :
    ∃ (r₀ r₁ r₂ : Digest) (i₀ i₁ i₂ : Fin L.length) (cs₀ cs₁ cs₂ : Array (FE2 × FE2))
      (poly : Array FE2) (eq : Equation) (dot : Dot7),
      FrozenRoot .first L r₀ i₀ ∧ FrozenRoot .middle L r₁ i₁ ∧ FrozenRoot .last L r₂ i₂ ∧
      Checked L .first r₀ cs₀ #[] ∧ Checked L .middle r₁ cs₁ #[] ∧ Checked L .last r₂ cs₂ poly ∧
      poly.size = 132 ∧ eq.poly = poly.extract 0 128 ∧
      eq.alphas = (cs₀.map Prod.fst ++ cs₁.map Prod.fst) ++ cs₂.map Prod.fst ∧
      (projectWith dot eq == eq.required) = true := by
  obtain ⟨_,front,u,last,initial,i₀,target,dot,sizes,eq,t,_,anchor,f₀,_,_,_,_,op,test,_⟩ :=
    h.opening
  obtain ⟨answers,p,v,a,b,z,i,j,k,read,g,first,middle,final,_,alphas,poly,_⟩ := stages op
  obtain ⟨_,_,_,rfl⟩ := take_ok read
  obtain ⟨_,mem,_⟩ := group_ok g
  have av : Anchored L v.st := ⟨_,anchor.extend _,mem⟩
  obtain ⟨ai,_,pa,⟨i₁,f₁⟩,cs₀,alpha₀,check₀⟩ := transition_run (by decide) first av h.clean
  obtain ⟨aj,_,_,⟨i₂,f₂⟩,cs₁,alpha₁,check₁⟩ := transition_run (by decide) middle ai h.clean
  obtain ⟨_,_,size,cs₂,alpha₂,check₂⟩ := terminal_run final aj
  rw [pa] at check₁
  refine ⟨_,_,_,i₀,i₁,i₂,cs₀,cs₁,cs₂,_,eq,dot,f₀,f₁,f₂,check₀,check₁,check₂,size,poly,?_,test⟩
  rw [alphas,alpha₂,alpha₁,alpha₀]
  simp only [Array.empty_append]

end Packed674.Machine

end ScopePackedThree

section ScopePackedBEEPAuthSlices


namespace Packed674.Wire
open RecursionFast Lvm Packed674.Machine
local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind

set_option maxRecDepth 8000
set_option maxHeartbeats 440000
variable {L : Log} {c t : Cursor} {l : Layer} {cs : Array (FE2 × FE2)} {poly : Array FE2}
    {root : Digest} {size : Nat} {out : Array Sample}

theorem auth_rows (h : Success L (authenticate l root cs poly) c (size,out) t)
    (a : Anchored L c.st) :
    Anchored L t.st ∧ t.pi = c.pi ∧ size = t.k-(c.k+8) ∧
    ∃ d ps u, (digestBytes c.st ++ c.pending,d) ∈ L ∧
      (l.draw d (c.pi.extract c.k (c.k+8))).runLog L = some (some (ps,t.st)) ∧
      ps.length = l.draws ∧ u.k = c.k+8 ∧ u.pi = c.pi ∧ Evidence l root L cs poly ps u #[] out := by
  unfold authenticate at h
  obtain ⟨d,v,hd,h⟩ := success_bind h
  obtain ⟨mem,rfl⟩ := advance_ok hd
  obtain ⟨nonce,b,hb,h⟩ := success_bind h
  unfold takeBytes at hb
  obtain ⟨_,_,get,hb⟩ := success_bind hb
  change some (some _,_) = some (some _,_) at get
  cases get
  obtain ⟨_,_,guarded,hb⟩ := success_bind hb
  unfold guard at guarded
  split at guarded
  · obtain ⟨rfl,rfl⟩ := pure_ok guarded
    obtain ⟨_,_,set,ret⟩ := success_bind hb
    change some (some PUnit.unit,_) = some (some _,_) at set
    cases set
    obtain ⟨rfl,rfl⟩ := pure_ok ret
    obtain ⟨_,_,get,h⟩ := success_bind h
    change some (some _,_) = some (some _,_) at get
    cases get
    obtain ⟨res,_,oracle,h⟩ := success_bind h
    obtain ⟨draw,rfl⟩ := success_oracle oracle
    cases res with
    | none => cases h
    | some res =>
      obtain ⟨ps,digest⟩ := res
      obtain ⟨_,_,guarded,h⟩ := success_bind h
      have hl : ps.length = l.draws := by
        by_contra hn
        simp only [guard,hn,ite_false] at guarded
        cases guarded
      simp only [guard,hl,ite_true] at guarded
      obtain ⟨_,rfl⟩ := pure_ok guarded
      obtain ⟨_,_,update,h⟩ := success_bind h
      change some (some PUnit.unit,_) = some (some _,_) at update
      cases update
      obtain ⟨_,_,get,h⟩ := success_bind h
      change some (some _,_) = some (some _,_) at get
      cases get
      obtain ⟨e,pi,len⟩ := rows_state h
      rw [e]
      refine ⟨draw_chain ⟨_,a.extend _,mem⟩ draw,pi,len,d,ps,_,mem,draw,hl,?_,?_,(openRows_valid h).2⟩ <;> rfl

  · cases guarded
end Packed674.Wire

end ScopePackedBEEPAuthSlices

section ScopePackedBEEPStep


namespace Packed674.BEEP
open RecursionFast Lvm Lvm6 Lvm6.Balanced Adaptive
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir LeanVM.Parameters Finset
open ProbePath
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 900000

-- The claim and the word are fixed before the next field challenge.
-- The round data also fixes every current probe and its advice.
structure State (n m : Nat) where
  word : Wd E2 n m
  weight : Tup E2 m →ₗ[E2] E2
  claim : E2
  reject : Tup E2 m → Prop

variable {m n k : Nat} (D : Fin n ↪ E2) (d A : Nat)

def shift (s : State n (m+1)) (r : RoundData) (a b : FE2) : State n m :=
  ⟨foldQ D a.toE2 b.toE2 s.word,foldFn s.weight a.toE2,
    r.next s.claim (a.toE2,b.toE2),pullT D s.word A d a.toE2 b.toE2 s.reject⟩

def safe (s : State n m) (cs : List Check) : Prop :=
  invariant D s.word s.weight s.claim A d s.reject cs

def loss (s : State n (m+1)) (r : RoundData) :=
  roundLoss D s.word s.weight s.claim A d s.reject r

def prepared (s : State n (m+1)) (r : RoundData) (p : ProbePath m k) : Prop :=
  ∃ z : ProbeVector m k, z ∉ bad D d p s.word A ∧ ∀ i, readAt r (z i)

def nextBad (s : State n (m+2)) (tail : ProbePath m (k+1)) (t : ChallengePair) :=
  bad D d tail (foldQ D t.1 t.2 s.word) (A+1)

def stepWindow (c g : Nat) (tail : ProbePath m (k+1)) (s : State n (m+2))
    (r : RoundData) : Finset (Fin (1*(m+2)+2) → E2) :=
  if h : prepared D d A s r (.step 1 c g tail : ProbePath (m+1) k) then
    window (combineFields (packProbes m 1))
      (transitionLoss (nextBad D d A s tail) (loss D d A s r) h.choose)
  else ∅

theorem step_card (c g : Nat) (tail : ProbePath m (k+1)) (s : State n (m+2))
    (r : RoundData) :
    (stepWindow D d A c g tail s r).card * 2^128 ≤ (c+2+g)*(2^128)^(1*(m+2)+2) := by
  unfold stepWindow
  split
  next h =>
    obtain ⟨good,reads⟩ := h.choose_spec
    change h.choose ∉ riskyStep D s.word A d (cutoff c) (nextBad D d A s tail) (reserve g) at good
    refine combined_card _ _ _ (pack_inj m 1) (pack_card m 1).symm _ ?_
    have rate := transition_rate D s.word A d (cutoff c) (nextBad D d A s tail) (reserve g)
      s.weight s.claim s.reject r good reads
    refine rate.trans (le_of_eq ?_)
    have eq : ((cutoff c : Nat) : ℝ≥0) / 2^256 = reserve (c+2) := by
      rw [cutoff,reserve,Nat.cast_mul,card_E2,Nat.cast_pow,Nat.cast_ofNat,
        div_eq_div_iff (by positivity) (by positivity)]
      rw [mul_assoc,← pow_add]
    rw [eq,reserve,reserve,reserve,← add_div,← Nat.cast_add]
  next => simp

theorem mem_window {n : Nat} {α : Type} (proj : (Fin n → E2) → α) (bad : Finset α) (x : Fin n → E2) :
    x ∈ window proj bad ↔ proj x ∈ bad := by simp only [window,mem_filter,mem_univ,true_and]

def finalWindow (k c : Nat) (s : State n (m+1)) (r : RoundData) : Finset (Fin 2 → E2) :=
  if prepared D d A s r (.last c : ProbePath m k) then
    window (fun x : Fin 2 → E2 => (x 0,x 1)) (loss D d A s r)
  else ∅

theorem final_card (k c : Nat) (s : State n (m+1)) (r : RoundData) :
    (finalWindow D d A k c s r).card * 2^128 ≤ (c+2)*(2^128)^2 := by
  unfold finalWindow
  split
  next h =>
    obtain ⟨z,good,reads⟩ := h
    rw [bad] at good
    have low : (loss D d A s r).card ≤ cutoff c :=
      (safe_loss D s.word A d good reads).le
    have sub : (window (fun x : Fin 2 → E2 => (x 0,x 1)) (loss D d A s r)).card ≤
        (loss D d A s r).card := by
      refine card_le_card_of_injOn (fun x : Fin 2 → E2 => (x 0,x 1))
        (fun x hx => (mem_window _ _ _).mp hx) ?_
      intro x _ y _ he
      funext i
      fin_cases i
      · exact (Prod.mk.inj he).1
      · exact (Prod.mk.inj he).2
    exact (Nat.mul_le_mul_right _ (sub.trans low)).trans (by rw [cutoff,card_E2,sq,mul_assoc])
  next => simp

theorem safe_step (s : State n (m+1)) (r : RoundData) (a b : FE2) (fresh : List Check)
    (start : safe D d (A-1) s r.cs)
    (clear : (a.toE2,b.toE2) ∉ loss D d A s r) :
    safe D d A (shift D d A s r a b) (advance r.cs a b r.advice ++ fresh) := by
  unfold safe at start
  rw [loss,roundLoss,ite_eq_left start] at clear
  have inv := step_good D s.word s.weight s.claim A d s.reject r a b
    (fun h => clear (mem_filter.mpr ⟨mem_univ _,h⟩))
  intro P hd ha hp
  exact inv P hd ha ⟨hp.1,((passes_append _ _ _).mp hp.2).1⟩

end
end Packed674.BEEP

end ScopePackedBEEPStep

section ScopePackedBEEPConflicts



namespace Packed674.BEEP
open RecursionFast Lvm Lvm6 Lvm6.Balanced Adaptive Adaptive.DensePruning
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir LeanVM.Parameters Finset
open Machine ProbePath Layer
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 900000

variable {k : Fin 3} (x : Position k → Word) (data : Position k → ByteArray)

-- A seed is sampled once per commitment. Include every representative choice
-- so the polynomial selected by the seed cannot depend on the later chart.
def candidates : Finset (Tup E2 4) :=
  (Charts.choices x).biUnion fun R =>
    tupleList (Charts.domain x) (lanesWord (Charts.rows x data R)) (agreement k) (Recovery.degree k)

theorem candidate_deg {T : Tup E2 4} (h : T ∈ candidates x data) : DegLE (Recovery.degree k) T := by
  obtain ⟨R,_,mem⟩ := mem_biUnion.mp h
  exact ((mem_tupleList _ _ _ _ _).mp mem).1

theorem candidate_count (hm : ¬ MarkedFamily x) (hr : ¬ Repeats 16 x) :
    (candidates x data).card ≤ 2^92 := by
  refine le_trans (card_biUnion_le_card_mul _ _ (2^listBits k) ?_)
    ((Nat.mul_le_mul_right _ (Charts.bound x hr)).trans (by fin_cases k <;> decide))
  exact fun R _ => Charts.list_bound x hm (by decide : 4 ≤ 6) (lanesWord (Charts.rows x data R)) _
    (fun P hp => (mem_tupleList _ _ _ _ _).mp hp)

def conflicts : Finset (ProbeVector 4 6) :=
  (((candidates x data) ×ˢ (candidates x data)).filter fun p => p.1 ≠ p.2).biUnion
    fun p => Fintype.piFinset fun _ => collisionsAt p.1 p.2

theorem conflict_count (hm : ¬ MarkedFamily x) (hr : ¬ Repeats 16 x) :
    (conflicts x data).card ≤ (2^92 * 2^92) * ((2^16) * Fintype.card E2 ^ 4)^6 := by
  have cap := candidate_count x data hm hr
  have prod : ((candidates x data) ×ˢ (candidates x data)).card ≤ 2^92 * 2^92 := by
    rw [card_product]
    exact Nat.mul_le_mul cap cap
  refine le_trans (card_biUnion_le_card_mul _ _ _ ?_)
    (Nat.mul_le_mul_right _ ((card_filter_le _ _).trans prod))
  intro p hp
  obtain ⟨mem,ne⟩ := mem_filter.mp hp
  obtain ⟨left,right⟩ := mem_product.mp mem
  rw [Fintype.card_piFinset_const]
  exact Nat.pow_le_pow_left ((collision_bound _ _ (candidate_deg x data left)
    (candidate_deg x data right) ne).trans (Nat.mul_le_mul_right _ (by fin_cases k <;> decide))) _

theorem distinguish {t : ProbeVector 4 6} (safe : t ∉ conflicts x data)
    {P Q : Tup E2 4} (hp : P ∈ candidates x data) (hq : Q ∈ candidates x data)
    (eq : ∀ i, probeValue P (t i) = probeValue Q (t i)) : P = Q := by
  by_contra ne
  exact safe (mem_biUnion.mpr ⟨(P,Q),mem_filter.mpr ⟨mem_product.mpr ⟨hp,hq⟩,ne⟩,
    Fintype.mem_piFinset.mpr fun i => mem_filter.mpr ⟨mem_univ _,eq i⟩⟩)

end
end Packed674.BEEP

end ScopePackedBEEPConflicts

section ScopePackedExtChainFolds


namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced Wire
local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000

def delta : Nat → Nat | 0 => 0 | 1 => 6 | 2 => 11 | _ => 15

def Captured (L : Log) (v : Proof) (p : Nat) (cs : Array (FE2 × FE2)) :=
  cs.size = 4 ∧ ∀ j : Fin 4, Queried L v (p+delta j.val) cs[j.val]!

variable {L : Log} {c t : Cursor} {π front v : Proof} {p o : Nat}

theorem folds_trace {l : Layer} {cs : Array (FE2 × FE2)}
    {ss samples : Array Packed674.Sample} {y goal : FE2}
    (h : View π front v) (run : Success L (folds l samples goal) c (cs,ss,y) t)
    (low : 6344 ≤ o) (high : o+816 ≤ 17248)
    (fit : Fits p (four (o+1016))) (a : CursorAt L v π p o 0 c) :
    Captured L v p cs ∧ CursorAt L v π (p+17) (o+816) 0 t := by
  unfold four at fit
  have fit₀ : Fits p (draws (o+1016) 168 5) := fit.left.left.left
  have fit₁ : Fits (p+6) (draws (o+168+1016) 200 4) := by
    rw [show o+168+1016 = o+1016+168 by omega]; exact fit.left.left.right
  have fit₂ : Fits (p+11) (draws (o+368+1016) 216 3) := by
    rw [show o+368+1016 = o+1016+368 by omega]; exact fit.left.right
  have fit₃ : Fits (p+15) (draws (o+584+1016) 232 1) := by
    rw [show o+584+1016 = o+1016+584 by omega]; exact fit.right
  unfold folds at run
  obtain ⟨out,last,loop,ret⟩ := success_bind run
  change Success L (forIn (prices l) (#[],samples,goal,[:4]) roundStep) c out last at loop
  rw [← Array.forIn_toList,price_list,List.forIn_cons] at loop
  obtain ⟨x₀,u,h₀,loop⟩ := success_bind loop
  obtain ⟨s₀,p₀,rfl,r₀,e₀,l₀,a₀⟩ := round_trace (j := 0) h h₀ rfl (by decide)
    low (by change o+168 ≤ _; omega) fit₀ a
  change CursorAt L v π (p+6) (o+168) 16 u at a₀
  dsimp only at loop
  rw [List.forIn_cons] at loop
  obtain ⟨x₁,v₁,h₁,loop⟩ := success_bind loop
  obtain ⟨s₁,p₁,rfl,r₁,e₁,l₁,a₁⟩ := round_trace (j := 1) (b := 16) (o := o+168) h h₁ r₀
    (by decide) (by omega) (by change o+168+200 ≤ _; omega) fit₁ a₀
  change CursorAt L v π (p+11) (o+368) 16 v₁ at a₁
  dsimp only at loop
  rw [List.forIn_cons] at loop
  obtain ⟨x₂,w,h₂,loop⟩ := success_bind loop
  obtain ⟨s₂,p₂,rfl,r₂,e₂,l₂,a₂⟩ := round_trace (j := 2) (b := 16) (o := o+368) h h₂ r₁
    (by decide) (by omega) (by change o+368+216 ≤ _; omega) fit₂ a₁
  change CursorAt L v π (p+15) (o+584) 16 w at a₂
  dsimp only at loop
  rw [List.forIn_cons] at loop
  obtain ⟨x₃,f,h₃,loop⟩ := success_bind loop
  obtain ⟨s₃,p₃,rfl,_,e₃,l₃,a₃⟩ := round_trace (j := 3) (b := 16) (o := o+584) h h₃ r₂
    (by decide) (by omega) (by change o+584+232 ≤ _; omega) fit₃ a₂
  dsimp only at loop
  rw [List.forIn_nil] at loop
  have eq : cs = out.1 := congrArg Prod.fst (pure_ok ret).1
  rw [eq,(pure_ok ret).2,(pure_ok loop).1,(pure_ok loop).2,e₃,e₂,e₁,e₀]
  refine ⟨⟨rfl,?_⟩,a₃⟩
  intro j
  fin_cases j
  · exact l₀
  · exact l₁
  · exact l₂
  · exact l₃

end Packed674.Machine.Chain

end ScopePackedExtChainFolds

section ScopePackedRootEntry


namespace Packed674.Layer
open RecursionFast Lvm.FS Lvm.X Lvm.Bip Multiproof.TruncatedMerkle Packed674.Machine
set_option maxRecDepth 5000
variable {L : Log} {l : Layer} {root : Digest}

theorem Linked.preimage {i : Nat} {d : Digest} (h : l.Linked root L i d) :
    (i = 1 ∧ d = root) ∨ ∃ a b, (l.pair 1 a b,root) ∈ L := by
  induction h with
  | top => exact .inl ⟨rfl,rfl⟩
  | @left i a b d he _ ih | @right i a b d he _ ih =>
    right
    rcases ih with ⟨rfl,rfl⟩|h
    · exact ⟨a,b,he⟩
    · exact h

theorem Checked.preimage {cs poly} (h : Wire.Checked L l root cs poly) :
    ∃ a b, (l.pair 1 a b,root) ∈ L := by
  obtain ⟨_,_,ps,_,_,_,_,_,len,ev⟩ := h.samples
  cases ev with
  | done => cases l <;> cases len
  | @step p _ _ _ _ _ _ _ _ _ op =>
    obtain ⟨hp,_,_,_,link⟩ := op
    have low := (l.leaf_range p hp).1
    have big : 1 < l.count := by cases l <;> decide
    exact link.preimage.resolve_left (by rintro ⟨e,_⟩; omega)

structure RootEntry (l : Layer) (L : Log) (root : Digest) (j : Fin L.length) : Prop where
  query : ∃ a b, L[j.val] = (l.pair 1 a b,root)
  successor : j.val+1 < L.length
  unique : ∀ i : Fin L.length, L[i.val].2 = root → i = j

theorem root_entry {cs poly i} (h : Wire.Checked L l root cs poly)
    (seed : FrozenRoot l L root i) (clean : ¬FullBad L) :
    ∃ j, RootEntry l L root j ∧ j.val < i.val := by
  obtain ⟨a,b,mem⟩ := Checked.preimage h
  obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp (seed.early _ mem)
  rw [List.length_take] at hj
  rw [List.getElem_take] at he
  have nd : (L.map Prod.snd).Nodup := Classical.byContradiction fun e => clean (.inr (.inl e))
  refine ⟨⟨j,by omega⟩,⟨⟨a,b,he⟩,by dsimp; omega,?_⟩,by dsimp; omega⟩
  intro k hk
  have eq : (L.map Prod.snd)[k.val]'(by simp) = (L.map Prod.snd)[j]'(by simp; omega) := by
    simpa only [List.getElem_map,he] using hk
  exact Fin.ext (nd.getElem_inj_iff.mp eq)

variable {j : Fin L.length}

theorem RootEntry.early (e : RootEntry l L root j) (q : ByteArray) (mem : (q,root) ∈ L) :
    (q,root) ∈ L.take (j.val+1) := by
  obtain ⟨k,hk,eq⟩ := List.mem_iff_getElem.mp mem
  have same := congrArg Fin.val (e.unique ⟨k,hk⟩ (congrArg Prod.snd eq))
  have lt : k < (L.take (j.val+1)).length := by simp; dsimp at same; omega
  exact List.mem_iff_getElem.mpr ⟨k,lt,by rwa [List.getElem_take]⟩

theorem RootEntry.position (e : RootEntry l L root j) (start : Nat) :
    posE4 start L (j.val+1) = posE4 start L j.val + 14 := by
  obtain ⟨a,b,he⟩ := e.query
  have len : (l.pair 1 a b).size = 69 := by
    have size (d : Digest) : (ByteArray.mk d.toArray).size = 32 := d.size_toArray
    simp only [pair,ByteArray.size_append,size,header_size]
  rw [posE4,posE4,entryOff_succ L j.isLt,he,qWords]
  simp only [len]
  omega

end Packed674.Layer

end ScopePackedRootEntry

section ScopePackedBEEPClear


namespace Packed674.BEEP
open RecursionFast Lvm Lvm6 Lvm6.Balanced Adaptive
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir LeanVM.Parameters Finset
open ProbePath
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 900000

variable {m n k : Nat} (D : Fin n ↪ E2) (d A : Nat)

theorem step_clear (c g : Nat) (tail : ProbePath m (k+1)) (s : State n (m+2))
    (r r' : RoundData) (a b : FE2) (v : Fin (1*(m+2)+2) → E2)
    (pair : (a.toE2,b.toE2) = (v 0,v 1)) (fresh : List Check)
    (added : r'.cs = advance r.cs a b r.advice ++ fresh)
    (new : ∀ i, readIn fresh (packProbes m 1 (Fin.tail (Fin.tail v)) i))
    (inv : safe D d (A-1) s r.cs)
    (ready : prepared D d A s r (.step 1 c g tail : ProbePath (m+1) k))
    (clear : v ∉ stepWindow D d A c g tail s r) :
    safe D d (A+1-1) (shift D d A s r a b) r'.cs ∧
    prepared D d (A+1) (shift D d A s r a b) r' tail := by
  rw [stepWindow,dite_eq_left ready,mem_window,combineFields,← pair] at clear
  obtain ⟨avoid,good⟩ := transition_clear _ _ _ _ _ clear
  constructor
  · rw [Nat.add_sub_cancel,added]
    exact safe_step D d A s r a b fresh inv avoid
  refine ⟨probeShift ready.choose (packProbes m 1 (Fin.tail (Fin.tail v))),good,?_⟩
  exact readAt_next (r := r) (r' := r') (z := ready.choose)
    (w := packProbes m 1 (Fin.tail (Fin.tail v))) added ready.choose_spec.2 new

theorem final_clear (k c : Nat) (s : State n (m+1)) (r : RoundData)
    (a b : FE2) (v : Fin 2 → E2) (pair : (a.toE2,b.toE2) = (v 0,v 1))
    (inv : safe D d (A-1) s r.cs)
    (ready : prepared D d A s r (.last c : ProbePath m k))
    (clear : v ∉ finalWindow D d A k c s r) :
    safe D d A (shift D d A s r a b) (advance r.cs a b r.advice) := by
  rw [finalWindow,ite_eq_left ready,mem_window] at clear
  simp only [← pair] at clear
  simpa only [List.append_nil] using safe_step D d A s r a b [] inv clear

theorem seed_clear {l : Fin 3} (x : Adaptive.DensePruning.Position l → Word)
    (s : State (univ.image x).card 4) (r : RoundData) (v : Fin 30 → E2)
    (read : ∀ i, readAt r (packProbes 3 6 v i)) (clear : v ∉ seedWindow x s.word A) :
    prepared (Machine.Charts.domain x) (Recovery.degree l) A s r (path l) := by
  rw [seedWindow,mem_window] at clear
  exact ⟨_,clear,read⟩

theorem close (s : State n 0) (cs : List Check) (P : Tup E2 0)
    (inv : safe D d A s cs) (deg : DegLE d P) (enough : A ≤ (agree D P s.word).card)
    (holds : passes cs P) (claim : s.weight P = s.claim) :
    ¬s.reject P := by
  intro h
  exact inv P deg enough ⟨h,holds⟩ claim

end
end Packed674.BEEP

end ScopePackedBEEPClear

section ScopePackedBEEPConflictPrice



namespace Packed674.BEEP
open RecursionFast Lvm Lvm6 Lvm6.Balanced Adaptive Adaptive.DensePruning
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir LeanVM.Parameters Finset
open Machine ProbePath Layer
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 900000

theorem spare (k : Fin 3) :
    mass (Recovery.degree k) (2^listBits k) (path k) + 1 / 2^256 ≤
      ProbePath.reserve (Wire.seedPrice (tree k)) := by
  fin_cases k <;>
    norm_num [mass,path,cuts,tree,Wire.seedPrice,Recovery.degree,listBits,
      seedRate,tripleCount,tripleFloor,ProbePath.reserve,ProbePath.cutoff,card_E2] <;>
    rw [div_le_div_iff₀ (by positivity) (by positivity)] <;>
    norm_num

def fullProbes (d : Fin 30 → E2) : ProbeVector 4 6 := fun i =>
  ((packProbes 3 6 d i).1,Fin.cons (packPadding 3 6 d i) (packProbes 3 6 d i).2)

theorem full_inj : Function.Injective fullProbes := by
  intro d e h
  apply pack_inj 3 6
  refine Prod.ext (funext fun i => Prod.ext ?_ (funext fun j => ?_)) (funext fun i => ?_)
  · simpa only [fullProbes] using congrArg Prod.fst (congrFun h i)
  · simpa only [fullProbes,Fin.cons_succ] using congrFun (congrArg Prod.snd (congrFun h i)) j.succ
  · simpa only [fullProbes,Fin.cons_zero] using congrFun (congrArg Prod.snd (congrFun h i)) 0

theorem window_mem {n : Nat} {α : Type} (f : (Fin n → E2) → α) (S : Finset α) (z : Fin n → E2) :
    z ∈ window f S ↔ f z ∈ S := by simp only [window,mem_filter,mem_univ,true_and]

variable {k : Fin 3} (x : Position k → Word) (data : Position k → ByteArray)

theorem conflict_rate (hm : ¬ MarkedFamily x) (hr : ¬ Repeats 16 x) :
    density (window fullProbes (conflicts x data)) ≤ 1 / 2^256 := by
  have bound : (window fullProbes (conflicts x data)).card ≤ (conflicts x data).card :=
    card_le_card_of_injOn _ (fun d hd => (window_mem _ _ _).mp hd) full_inj.injOn
  rw [density,Fintype.card_fun,Fintype.card_fin,card_E2,div_le_div_iff₀ (by positivity) (by positivity),
    one_mul]
  have h := bound.trans (conflict_count x data hm hr)
  rw [card_E2] at h
  exact_mod_cast (Nat.mul_le_mul_right (2^256) h).trans (show _ ≤ (2^128)^30 by decide)

end
end Packed674.BEEP

end ScopePackedBEEPConflictPrice
