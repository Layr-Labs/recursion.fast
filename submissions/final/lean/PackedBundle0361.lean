import PackedBundle0359
import PackedBEEPGridRead
import PackedBundle0356

section ScopePackedBEEPGridChunks



namespace Packed674.BEEP.Grid
open RecursionFast Lvm Lvm.FS Lvm.Replay LeanVM.Parameters Lvm6 Lvm6.Balanced Lvm6.V
open Machine
open LeanVM.Protocol.Compile hiding Proof Bytes Word
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000

variable {L : Log} {raw : ByteArray} {s t z : NS} {ws vs : List Nat}

theorem Trace.split (h : Trace L raw s t (ws ++ vs)) :
    ∃ z, Trace L raw s z ws ∧ Trace L raw z t vs := by
  induction ws generalizing s with
  | nil => exact ⟨_,.nil,h⟩
  | cons w ws ih =>
    rw [List.cons_append] at h
    cases h with
    | rd nz bd next =>
      obtain ⟨_,a,b⟩ := ih next
      exact ⟨_,.rd nz bd a,b⟩
    | draw cap mem next =>
      obtain ⟨_,a,b⟩ := ih next
      exact ⟨_,.draw cap mem a,b⟩

theorem Trace.simple (h : Trace L raw s t ws) (initialFact : ∀ a ∈ s.acc, simpleNV a) :
    ∀ a ∈ t.acc, simpleNV a := by
  induction h with
  | nil => exact initialFact
  | rd _ _ _ ih => exact ih (List.forall_mem_cons.mpr ⟨trivial,initialFact⟩)
  | draw _ _ _ ih => exact ih (List.forall_mem_cons.mpr ⟨trivial,initialFact⟩)

def evs (raw : ByteArray) (s : NS) := s.acc.reverse.map (phaseEvent raw)

theorem bl_size (b : ByteArray) : (bl b).length = b.size := Array.length_toList

theorem Trace.chunks (h : Trace L raw s t ws) (ok : ws.all (· != 0)) :
    ∃ bs : ByteArray, t.st = s.st ∧ t.buf = s.buf ++ bs ∧
      evs raw t = evs raw s ++ reads ws (bl bs) := by
  induction h with
  | nil => exact ⟨.empty,rfl,by rw [ByteArray.append_empty],by simp [reads]⟩
  | draw _ _ _ _ => simp at ok
  | @rd a b w ws nz bd _ ih =>
    obtain ⟨bs,st,buf,eq⟩ := ih (Bool.and_eq_true_iff.mp ok).2
    let x := raw.extract a.off (a.off+w)
    have len : (bl x).length = w := by rw [bl_size,ByteArray.size_extract]; omega
    refine ⟨x ++ bs,st,?_,?_⟩
    · rw [buf,pushRead,← ByteArray.append_assoc]
    · rw [eq,bl_append,reads,← len,List.take_left,List.drop_left,len]
      simp only [evs,pushRead,List.reverse_cons,List.map_append,List.map_singleton,phaseEvent,x,
        bl_extract,Nat.add_sub_cancel_left,List.append_assoc,List.singleton_append]

theorem reads_values (ws : List Nat) (bs : List UInt8) :
    ∃ rs : List E, reads ws bs = rs.map Ev.read ∧ rs.length = ws.length := by
  induction ws generalizing bs with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons w ws ih =>
    obtain ⟨rs,h,len⟩ := ih (bs.drop w)
    exact ⟨eOfBytes (bs.take w)::rs,by rw [reads,h];rfl,congrArg Nat.succ len⟩

end Packed674.BEEP.Grid

end ScopePackedBEEPGridChunks

section ScopePackedBEEPGridFixed



namespace Packed674.BEEP.Grid
open RecursionFast Lvm Lvm.FS Lvm.Replay LeanVM.Parameters Lvm6 Lvm6.Balanced Lvm6.V
open Machine Machine.Future
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.EndToEnd.Front
open scoped NNReal ENNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000
noncomputable section

def Fixed (f : Dispatch) (test : List Ev → Nat → Test) (L t : Log)
    (gs : List Group) (h : List Ev) (s : NS) :=
  ∀ (more : Log) (q : ByteArray) (pre tail : Log),
    L = pre ++ tail → History pre q (more.reverse ++ t) →
    (∃ b : ByteArray, (more.headD (q,default)).1 = digestBytes s.st ++ (s.buf ++ b)) →
    more.length < (gs.map width).sum →
    f pre q (more.reverse ++ t) = parse test gs h (32+s.buf.size) more q

variable {f : Dispatch} {test : List Ev → Nat → Test} {L t : Log} {gs : List Group}
    {h : List Ev} {s z : NS} {rs : List Nat} {n : Nat} {q bs : ByteArray}

theorem drop_prefix (eq : q = digestBytes s.st ++ (s.buf ++ bs)) :
    (bl q).drop (32+s.buf.size) = bl bs := by
  have len : (digestBytes s.st).size = 32 := s.st.size_toArray
  rw [eq,← ByteArray.append_assoc,bl_append,← List.drop_left
    (l₁ := bl (digestBytes s.st ++ s.buf)) (l₂ := bl bs)]
  simp [bl_size,ByteArray.size_append,len]

theorem Fixed.now (fixed : Fixed f test L t ((rs,n)::gs) h s)
    (eq : q = digestBytes s.st ++ (s.buf ++ bs))
    {pre tail : Log} (split : L = pre ++ tail) (hist : History pre q t) :
    f pre q t = test (h ++ reads rs (bl bs)) n := by
  have get := fixed [] q pre tail split hist ⟨bs,eq⟩ (by simp [width])
  simpa only [List.reverse_nil,List.nil_append,parse,List.headD_nil,List.isEmpty_nil,
    ite_true,drop_prefix eq] using get

theorem Fixed.later (fixed : Fixed f test L t ((rs,n)::gs) h s)
    (eq : q = digestBytes s.st ++ (s.buf ++ bs)) {x : Draw (n+1)} {xs : Log}
    (len : ((q,x 0)::xs).length = n+1)
    (val : ((q,x 0)::xs).map Prod.snd = List.ofFn x)
    (empty : z.buf = .empty) :
    Fixed f test L (((q,x 0)::xs).reverse ++ t) gs
      ((h ++ reads rs (bl bs)) ++ phaseSamples (chalOf ∘ x)) z := by
  intro more y pre tail split hist _ lt
  let ys := (q,x 0)::xs
  have rev : (ys ++ more).reverse ++ t = more.reverse ++ (ys.reverse ++ t) := by
    rw [List.reverse_append,List.append_assoc]
  have bd : (ys ++ more).length < (List.map width ((rs,n)::gs)).sum := by
    rw [List.length_append,show ys.length = _ from len,List.map_cons,List.sum_cons,width]
    exact Nat.add_lt_add_left lt _
  have get := fixed (ys ++ more) y pre tail split (by rwa [rev]) ⟨bs,eq⟩ bd
  rw [rev,parse,ite_eq_right (by simp [ys])] at get
  have take : (ys ++ more).take (n+1) = ys := by rw [← len]; exact List.take_left
  have drop : (ys ++ more).drop (n+1) = more := by rw [← len]; exact List.drop_left
  have ev : ys.map (fun p => Ev.sample (chalOf p.2)) = phaseSamples (chalOf ∘ x) := by
    rw [phaseSamples,Function.comp_def,List.ofFn_comp' x chalOf,← val,List.map_map,List.map_map]; rfl
  rw [take,drop,ev,show ((ys ++ more).headD (y,default)).1 = q from rfl,drop_prefix eq] at get
  rw [empty]; exact get

end
end Packed674.BEEP.Grid

end ScopePackedBEEPGridFixed

section ScopePackedBEEPGridSpell


namespace Packed674.BEEP.Grid
open RecursionFast Lvm Lvm.FS Lvm.Replay LeanVM.Parameters Lvm6 Lvm6.Balanced Lvm6.V
open Machine Machine.Future
open LeanVM.Protocol.Compile hiding Proof Bytes Word
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000

variable {L t : Log} {raw : ByteArray} {s z : NS} {n : Nat}

def Prior (L : Log) (d : Digest) (t : Log) :=
  ∀ buf : ByteArray, (digestBytes d ++ buf).size ≤ queryCap → History L (digestBytes d ++ buf) t

theorem Trace.spell (h : Trace L raw s z (List.replicate (n+1) 0)) (pre : Prior L s.st t) :
    ∃ (x : Draw (n+1)) (tail : Log),
      let xs := (query s,x 0)::tail
      History L (query s) t ∧ Recorded L (query s) x ∧ xs.length = n+1 ∧
      xs.map Prod.snd = List.ofFn x ∧
      evs raw z = evs raw s ++ phaseSamples (chalOf ∘ x) ∧
      z.buf = .empty ∧ Prior L z.st (xs.reverse ++ t) := by
  induction n generalizing s t with
  | zero =>
    rw [List.replicate_succ] at h
    cases h with
    | rd nz => exact (nz rfl).elim
    | @draw a b d ws cap mem next =>
      cases next
      have hist := pre _ cap
      refine ⟨fun _ => d,[],hist,⟨mem,trivial⟩,rfl,?_,?_,rfl,fun _ e => .next hist mem e⟩
      · simp [List.ofFn_succ]
      · simp [evs,pushDraw,phaseEvent,phaseSamples,List.ofFn_succ]
  | succ n ih =>
    rw [List.replicate_succ] at h
    cases h with
    | rd nz => exact (nz rfl).elim
    | @draw a b d ws cap mem next =>
      have hist := pre _ cap
      have before : Prior L d ((query s,d)::t) := fun _ e => .next hist mem e
      obtain ⟨y,tail,_,seen,len,vals,eq,empty,prior⟩ := ih next before
      let x : Draw (n+2) := Fin.cons d y
      let ys : Log := (query (pushDraw s d),y 0)::tail
      have h0 : x 0 = d := rfl
      have hy : Fin.tail x = y := by funext i; simp [x,Fin.tail]
      have hq : query (pushDraw s d) = digestBytes d := ByteArray.append_empty
      refine ⟨x,ys,hist,?_,?_,?_,?_,empty,?_⟩
      · rw [Recorded,h0,hy,← hq]; exact ⟨mem,seen⟩
      · exact congrArg Nat.succ len
      · rw [List.map_cons,show ys.map Prod.snd = _ from vals,List.ofFn_succ]
        simp [x]
      · rw [eq]
        simp [evs,pushDraw,phaseEvent,phaseSamples,List.ofFn_succ,x,List.append_assoc]
      · rw [List.reverse_cons,List.append_assoc,h0]
        exact prior

end Packed674.BEEP.Grid

end ScopePackedBEEPGridSpell

section ScopePackedBEEPGridSafe



namespace Packed674.BEEP.Grid
open RecursionFast Lvm Lvm.FS Lvm.Replay LeanVM.Parameters Lvm6 Lvm6.Balanced Lvm6.V Finset
open Machine Machine.Future
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.EndToEnd.Front
open scoped NNReal ENNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000
noncomputable section

variable {α : Type} {P : VerifierProgram α} {pre : List Ev → Prop}
    {post : α → List Ev → Prop} (S : Spec P pre post Params17BS.εIB_enn 0 0)
    {f : Dispatch} {L t : Log} {gs : List Group}
    {h : List Ev} {s z : NS} {rs ws : List Nat} {n : Nat} {q bs raw : ByteArray}

theorem Trace.evs_prefix (tr : Trace L raw s z ws) : ∃ tail, evs raw z = evs raw s ++ tail := by
  induction tr with
  | nil => exact ⟨[],by rw [List.append_nil]⟩
  | rd _ _ _ ih =>
    obtain ⟨tail,eq⟩ := ih
    rw [eq,evs,pushRead,List.reverse_cons,List.map_append,List.append_assoc]
    exact ⟨_,rfl⟩
  | draw _ _ _ ih =>
    obtain ⟨tail,eq⟩ := ih
    rw [eq,evs,pushDraw,List.reverse_cons,List.map_append,List.append_assoc]
    exact ⟨_,rfl⟩

theorem Trace.sum_read (tr : Trace L raw s z ws) (ok : ws.all (· != 0)) :
    z.buf.size = s.buf.size + ws.sum := by
  induction tr with
  | nil => simp
  | draw _ _ _ _ => simp at ok
  | rd _ size _ ih =>
    rw [ih (Bool.and_eq_true_iff.mp ok).2,pushRead,ByteArray.size_append,
      ByteArray.size_extract,List.sum_cons]
    omega

theorem protected_draw (clean : ¬FullBad L) (live : (book (Machine.schedule (demands f)) L).failed = false)
    (fixed : Fixed f (sampleTest S) L t ((rs,n)::gs) h s)
    (size : q.size ≠ 69 ∧ q.size ≠ 261)
    (eq : q = digestBytes s.st ++ (s.buf ++ bs)) (hist : History L q t)
    {x : Draw (n+1)} (seen : Recorded L q x)
    (hr : P.Reach initial (h ++ reads rs (bl bs)))
    (low : S.V initial (h ++ reads rs (bl bs)) ≤ Params17BS.εIB_enn)
    (valid : P.after ((h ++ reads rs (bl bs)) ++ phaseSamples (chalOf ∘ x)) ≠ none) :
    S.V initial ((h ++ reads rs (bl bs)) ++ phaseSamples (chalOf ∘ x)) ≠ 1 := by
  have a := seen
  rw [Recorded] at a
  obtain ⟨beg,tail,split⟩ := List.append_of_mem a.1
  rw [show (q,x 0)::tail = [(q,x 0)] ++ tail from rfl,← List.append_assoc] at split
  obtain ⟨ne,issue⟩ := hist.issued clean f split size
  rw [fixed.now eq (split.trans (List.append_assoc ..)) (hist.prefix clean split)] at issue
  rw [split] at live clean seen
  have miss := vector_escape (window S (h ++ reads rs (bl bs)) n) ne clean live issue seen
  intro one
  rw [window,ite_eq_left (And.intro hr low)] at miss
  exact miss (mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,valid,one⟩⟩)

theorem read_bound (init : P.Reach initial h) (safe : S.V initial h ≠ 1)
    (ne : rs ≠ []) (valid : P.after (h ++ reads rs (bl bs)) ≠ none) :
    P.Reach initial (h ++ reads rs (bl bs)) ∧ S.V initial (h ++ reads rs (bl bs)) ≤ Params17BS.εIB_enn := by
  obtain ⟨xs,he,len⟩ := reads_values rs (bl bs)
  rw [he] at valid ⊢
  exact phase_reads S h xs (fun hx => ne (List.length_eq_zero_iff.mp (len.symm.trans (by rw [hx];rfl))))
    init valid safe

end
end Packed674.BEEP.Grid

end ScopePackedBEEPGridSafe

section ScopePackedBEEPGridFlow


namespace Packed674.BEEP.Grid
open RecursionFast Lvm Lvm.FS Lvm.Replay LeanVM.Parameters Lvm6 Lvm6.Balanced Lvm6.V Finset
open Machine Machine.Future
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.EndToEnd.Front
open scoped NNReal ENNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000
noncomputable section

variable {α : Type} {P : VerifierProgram α} {pre : List Ev → Prop}
    {post : α → List Ev → Prop} (S : Spec P pre post Params17BS.εIB_enn 0 0)
    {f : Dispatch} {L t : Log} {gs : List Group}
    {h : List Ev} {s z : NS} {rs ws : List Nat} {n : Nat} {q bs raw : ByteArray}

theorem flow (clean : ¬FullBad L) (live : (book (Machine.schedule (demands f)) L).failed = false)
    (tr : Trace L raw s z (gs.flatMap code)) (well : gs.all (fun g => !g.1.isEmpty && g.1.all (· != 0)))
    (aligned : gs.all (fun g => decide (g.1.sum % 8 = 0))) (pending : s.buf.size % 8 = 0)
    (fixed : Fixed f (sampleTest S) L t gs (evs raw s) s)
    (prior : Prior L s.st t) (reach : P.Reach initial (evs raw s))
    (safe : S.V initial (evs raw s) ≠ 1) (valid : P.after (evs raw z) ≠ none) :
    S.V initial (evs raw z) ≠ 1 := by
  induction gs generalizing s t with
  | nil =>
    rw [List.flatMap_nil] at tr
    cases tr
    exact safe
  | cons g gs ih =>
    obtain ⟨rs,n⟩ := g
    simp only [List.all_cons,Bool.and_eq_true,Bool.not_eq_true',List.isEmpty_eq_false_iff] at well
    rw [List.flatMap_cons,code,List.append_assoc] at tr
    obtain ⟨a,readsTr,cont⟩ := tr.split
    obtain ⟨b,drawsTr,rest⟩ := cont.split
    obtain ⟨bs,st,buf,eq⟩ := readsTr.chunks well.1.2
    have qa : query a = digestBytes s.st ++ (s.buf ++ bs) := by rw [query,st,buf]
    obtain ⟨x,tail,hist,seen,len,val,ev,empty,past⟩ := drawsTr.spell (st.symm ▸ prior)
    obtain ⟨suffix,finish⟩ := rest.evs_prefix
    rw [finish] at valid
    have defB := phase_defined valid
    rw [ev,eq] at defB
    obtain ⟨hr,small⟩ := read_bound S reach safe well.1.1 (phase_defined defB)
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at aligned
    have size : (query a).size ≠ 69 ∧ (query a).size ≠ 261 := by
      rw [query,ByteArray.size_append,show (digestBytes a.st).size = 32 from a.st.size_toArray,
        readsTr.sum_read well.1.2]
      have ha : rs.sum % 8 = 0 := aligned.1
      have zero : (32+(s.buf.size + rs.sum)) % 8 = 0 := by
        rw [Nat.add_mod, Nat.add_mod s.buf.size, pending, ha]
      constructor <;> intro he <;> rw [he] at zero <;> contradiction
    have safeB := protected_draw S clean live fixed size qa hist seen hr small defB
    refine ih rest well.2 aligned.2 (by rw [empty]; decide) ?_ past ?_ ?_
    · rw [ev,eq]
      exact fixed.later qa len val empty
    · rw [ev,eq]
      exact samples_reachable _ (List.ofFn (chalOf ∘ x)) hr defB
    · rwa [ev,eq]

end
end Packed674.BEEP.Grid

end ScopePackedBEEPGridFlow

section ScopePackedBEEPSwitchRoute


namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open BEEP Machine.Future Adaptive Adaptive.DensePruning LeanVM.Parameters Recovery Layer Polynomial Finset Wire
open PackedTable Table Chain
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 7000
noncomputable section

variable {L t : Log} {k l : Fin 3} {st z : Wire.State} {c w : Cursor} {e : Early}
    {v π : Proof} {n o : Nat} {s : Digest} {q : ByteArray} {u : Assignment keys}

theorem early_group_cap (run : EarlyRun L k st z c w e) :
    (groupSeg e.groupStart w).query.size ≤ queryCap := by
  obtain ⟨_,auth⟩ := run.authLink
  obtain ⟨len,buf⟩ := auth_offsets auth
  have limit : (tree k).draws * rowBytes (tree k) ≤ 5376 := by fin_cases k <;> decide
  have sz : e.groupStart.pending.size ≤ 5376 := by
    rw [buf]
    split
    · decide
    · rw [ByteArray.size_extract]; omega
  have hd : (digestBytes e.groupStart.st).size = 32 := e.groupStart.st.size_toArray
  simp only [groupSeg,ByteArray.size_append,ByteArray.size_extract,hd,queryCap]
  omega

attribute [local irreducible] Routing.issue Early.event Early.result rowsBefore BEEP.select
theorem switch_assigned (clean : ¬FullBad L) (ver : (piece v (span 1)).data.getD 7 0 = 3)
    (r : Routing u) (i : Fin (maskLimit u)) (prior : Log → Weight × E2) (W : Weight)
    (post : r.mix l = laterMix u k l prior)
    (run : EarlyRun L k st z c w e) {q' : ByteArray} (seed : e.Seeds L k l st z c q')
    (late : seedIndex l+30 < mixIndex l)
    (a : At L v (seedIndex l+30) e.request.cursor.st)
    (b : At L v (seedIndex l+30+1) e.request.state)
    (g : At L v (mixIndex l) e.groupStart.st)
    {j : Fin L.length} (entry : RootEntry (tree l) L z.1.1 j)
    {reader : Nat} (cut : reader = j.val+1)
    (input : ∀ t, Trail L v t (mixIndex l) e.groupStart.st → History L (groupSeg e.groupStart w).query t →
      mixInput u k l prior t (groupSeg e.groupStart w).query = exactInput e W) :
    (groupSeg e.groupStart w).Assigned L (Machine.schedule (demands (r.issue i))) (9+(tree k).draws)
      (e.event k l (BEEP.select (coordinates u l) (rowsBefore L l reader z.1.1) z.1.2.toList) W) := by
  let seg := groupSeg e.groupStart w
  have cap := early_group_cap run
  let buf := e.groupStart.pending ++ e.groupStart.pi.extract e.groupStart.k (e.groupStart.k+8)
  obtain ⟨t,hist,tr⟩ := g.trail_for (by omega) ver buf cap
  change History L seg.query t at hist
  let T := BEEP.select (coordinates u l) (rowsBefore L l reader z.1.1) z.1.2.toList
  have ready := input _ tr hist
  refine History.fields (n := 0) (s := seg) hist clean (r.issue i)
    _ _ (by
      obtain ⟨_,auth⟩ := run.authLink
      obtain ⟨len,buf⟩ := auth_offsets auth
      have file := (auth_run auth run.auth.anchor).2.1
      have sz := (group_ok run.group).1
      have aligned : (tree k).draws * rowBytes (tree k) % 8 = 0 := by fin_cases k <;> decide
      simp only [seg,groupSeg,ByteArray.size_append,ByteArray.size_extract,buf,
        show (digestBytes e.groupStart.st).size = 32 from e.groupStart.st.size_toArray]
      rw [file] at sz ⊢
      split
      · change 32 + (0 + _) ≠ _ ∧ 32 + (0 + _) ≠ _
        omega
      · rw [ByteArray.size_extract]
        omega) (run.price l T W) ?_
  intro pre tail eq
  have hp := hist.prefix clean eq
  rw [List.append_assoc] at eq
  have result := tr.earlyPolyAt clean late seed run.auth a b entry cut (coordinates u l) eq hp
  rw [r.hit i (.mix l) _ _ _ tr.len]
  change (r.mix l pre (groupSeg e.groupStart w).query t).run = _
  rw [post,laterMix,ready,result,switchTest_exact run]

end
end Packed674.Machine

end ScopePackedBEEPSwitchRoute

section ScopePackedBEEPMiddleWeight


namespace Packed674.Machine.Packet
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open BEEP Machine.Future Adaptive Adaptive.DensePruning LeanVM.Parameters Recovery Layer Polynomial Finset Wire
open PackedTable Table Chain
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 7000
noncomputable section

variable {L t : Log} {a : Packet} {π : Proof} {n : Nat} {s : Digest} {q : ByteArray} {u : Assignment keys}

attribute [local irreducible] mixInput exactInput
theorem Valid.middle_input (h : a.Valid L π) (tr : Trail L (a.tape π) t n s)
    (hi : 263 ≤ n) (hist : History L q t) (points : PointsOK u L 0) :
    mixInput u 0 1 firstWeightAt t (groupSeg a.exec.first.groupStart a.exec.i).query =
      exactInput a.exec.first a.weight := by
  refine tr.mix_input hist h.clean h.ver h.view (k := 0) (l := 1) (u := u) (o := 6400) (by decide) (by decide)
    schedule_fit.first h.hist.first h.hist.cs₀ h.run.first h.run.middleSeed (by decide) points
    (le_trans (by decide) hi) (le_trans (by decide) hi) h.hist.left.group
    (le_trans (by decide) hi) h.hist.left.beforeDraw ?_ ?_
  · exact tr.first_samples h.clean h.view (by omega) h.seeded h.before h.pending
  · exact h.weight_at tr (by omega) hist

theorem Valid.middle_at (h : a.Valid L π) (tr : Trail L (a.tape π) t n s)
    (hi : 264 ≤ n) (hist : History L q t) (points : PointsOK u L 0) :
    middleWeightAt u t = (a.exec.middleWeight a.weight,a.exec.a.2.1.toE2) := by
  obtain ⟨qr,field⟩ := tr.mix_data (l := 1) hist h.clean h.run.first hi h.hist.middle.state
  rw [middleWeightAt,nextWeightAt,qr,field,h.middle_input tr (by omega) hist points]
  exact exactInput_step h.run.first 1 _

theorem Valid.last_input (h : a.Valid L π) (tr : Trail L (a.tape π) t n s)
    (hi : 315 ≤ n) (hist : History L q t) (first : PointsOK u L 0) (middle : PointsOK u L 1) :
    mixInput u 1 2 (middleWeightAt u) t (groupSeg a.exec.middle.groupStart a.exec.j).query =
      exactInput a.exec.middle (a.exec.middleWeight a.weight) := by
  refine tr.mix_input hist h.clean h.ver h.view (k := 1) (l := 2) (u := u) (o := 11528) (by decide) (by decide)
    schedule_fit.middle h.hist.middle h.hist.cs₁ h.run.middle h.run.lastSeed (by decide) middle
    (le_trans (by decide) hi) (le_trans (by decide) hi) h.hist.right.group
    (le_trans (by decide) hi) h.hist.right.beforeDraw ?_ ?_
  · exact tr.after_seed (p := seedIndex 1) h.clean (lt_of_lt_of_le (by decide) hi)
      h.run.middleSeed h.run.first.auth h.hist.left.beforeDraw h.hist.left.draw
  · exact h.middle_at tr (by omega) hist first

theorem Valid.last_at (h : a.Valid L π) (tr : Trail L (a.tape π) t n s)
    (hi : 316 ≤ n) (hist : History L q t) (first : PointsOK u L 0) (middle : PointsOK u L 1) :
    lastWeightAt u t = (a.exec.finalWeight a.weight,a.exec.b.2.1.toE2) := by
  obtain ⟨qr,field⟩ := tr.mix_data (l := 2) hist h.clean h.run.middle hi h.hist.last.state
  rw [lastWeightAt,nextWeightAt,qr,field,h.last_input tr (by omega) hist first middle]
  exact exactInput_step h.run.middle 2 _

end
end Packed674.Machine.Packet

end ScopePackedBEEPMiddleWeight

section ScopePackedBEEPSwitchPacket



namespace Packed674.Machine.Packet
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open BEEP Machine.Future Adaptive Adaptive.DensePruning LeanVM.Parameters Recovery Layer Polynomial Finset Wire
open PackedTable Table Chain
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 7000
noncomputable section

variable {L : Log} {a : Packet} {π : Proof} {u : Assignment keys} {d : Digest} {j : Fin L.length}
    {reader : Nat}

attribute [local irreducible] Early.event Early.result rowsBefore BEEP.select groupSeg

theorem Valid.middle_assigned (h : a.Valid L π) (r : Routing u) (i : Fin (maskLimit u))
    (post : r.mix 1 = laterMix u 0 1 firstWeightAt) (first : PointsOK u L 0)
    (entry : RootEntry (tree 1) L a.exec.a.1.1 j) (cut : reader = j.val+1) :
    (groupSeg a.exec.first.groupStart a.exec.i).Assigned L (Machine.schedule (demands (r.issue i)))
      (9+(tree 0).draws) (a.exec.first.event 0 1
        (BEEP.select (coordinates u 1) (rowsBefore L 1 reader a.exec.a.1.1) a.exec.a.1.2.toList) a.weight) := by
  refine switch_assigned h.clean h.ver r i firstWeightAt a.weight post h.run.first h.run.middleSeed
    (by decide) h.hist.left.beforeDraw h.hist.left.draw h.hist.left.group entry cut ?_
  exact fun _ tr hist => h.middle_input tr (by decide) hist first

theorem Valid.last_assigned (h : a.Valid L π) (r : Routing u) (i : Fin (maskLimit u))
    (post : r.mix 2 = laterMix u 1 2 (middleWeightAt u)) (first : PointsOK u L 0)
    (middle : PointsOK u L 1)
    (entry : RootEntry (tree 2) L a.exec.b.1.1 j) (cut : reader = j.val+1) :
    (groupSeg a.exec.middle.groupStart a.exec.j).Assigned L (Machine.schedule (demands (r.issue i)))
      (9+(tree 1).draws) (a.exec.middle.event 1 2
        (BEEP.select (coordinates u 2) (rowsBefore L 2 reader a.exec.b.1.1) a.exec.b.1.2.toList)
        (a.exec.middleWeight a.weight)) := by
  refine switch_assigned h.clean h.ver r i (middleWeightAt u) (a.exec.middleWeight a.weight)
    post h.run.middle h.run.lastSeed (by decide) h.hist.right.beforeDraw h.hist.right.draw
    h.hist.right.group entry cut ?_
  exact fun _ tr hist => h.last_input tr (by decide) hist first middle

end
end Packed674.Machine.Packet

end ScopePackedBEEPSwitchPacket

section ScopePackedPolicy




namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Recovery Layer Polynomial Finset
open PackedTable Table Chain
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
noncomputable section

def primary (u : Assignment keys) : Fin (maskLimit u) :=
  ⟨0,by unfold maskLimit; split_ifs <;> decide⟩

def packedPolicies (extra : Extras) : Policies := fun u i =>
  { feed := fun k => seedFeed (coordinates u k) (seedIndex k)
      (layerBase i k (![firstWeightAt, middleWeightAt u, lastWeightAt u] k))
    mix := ![firstMix (Chain.messageAt 0 (coordinates u 0)), laterMix u 0 1 firstWeightAt,
      laterMix u 1 2 (middleWeightAt u)]
    draw := if i = primary u then drawPlan u extra else fun _ _ _ _ => Test.skip
    grid := BEEP.Grid.dispatch u }

private theorem test_fields_excess {n : Nat} (price : Nat) (bad : Finset (Fin (n + 1) → E2))
    (h : bad.card * 2 ^ 128 ≤ price * (2 ^ 128) ^ (n + 1)) :
    (Test.fields price bad h).excess = 0 := rfl

private theorem test_skip_excess : Test.skip.excess = 0 := rfl

private theorem sampleTest_excess {α : Type} {P pre post : _} (S : _) (h : _) (n : Nat) :
    (BEEP.Grid.sampleTest (α := α) (P := P) (pre := pre) (post := post) S h n).excess = 0 := rfl

private theorem grid_choose_excess_zero (x : _) (s : _) (h' : _) (n : Nat) :
    (BEEP.Grid.choose x s h' n).excess = 0 := by
  unfold BEEP.Grid.choose
  split
  · split
    · exact sampleTest_excess _ _ _
    · exact test_skip_excess
  · exact test_skip_excess

private theorem grid_parse_excess_zero' (test : _ → Nat → Test)
    (ht : ∀ h' n, (test h' n).excess = 0) :
    ∀ (gs : List BEEP.Grid.Group) h k xs q, (BEEP.Grid.parse test gs h k xs q).excess = 0
  | [], _, _, _, _ => test_skip_excess
  | (_, n) :: gs, h, k, xs, q => by
      unfold BEEP.Grid.parse
      dsimp only
      split
      · exact ht _ _
      · exact grid_parse_excess_zero' test ht gs _ _ _ _

private theorem grid_dispatch_excess_zero (u : Assignment keys) (pre : Log) (q : ByteArray) (t : Log) :
    (BEEP.Grid.dispatch u pre q t).excess = 0 := by
  unfold BEEP.Grid.dispatch
  exact grid_parse_excess_zero' _ (grid_choose_excess_zero _ _) _ _ _ _ _

private theorem jointSeedTest_excess {k : Fin 3} (x : Position k → Word)
    (hm : ¬ MarkedFamily x) (hr : ¬ Repeats 16 x) (R : Finset (Position k))
    (pre : Log) (q : ByteArray) (t : Log) :
    (jointSeedTest x hm hr R pre q t).excess = 0 := by
  unfold jointSeedTest
  exact test_fields_excess _ _ _

private theorem jointSeedPlan_excess_zero (u : Assignment keys) (i : Fin (maskLimit u))
    (pre : Log) (q : ByteArray) (t : Log) :
    (jointSeedPlan u i pre q t).excess = 0 := by
  unfold jointSeedPlan
  dsimp only
  split
  · split
    · exact jointSeedTest_excess _ _ _ _ _ _ _
    · exact test_skip_excess
  · exact test_skip_excess

private theorem foldTest_excess_zero {k : Fin 3} (x : Position k → Word)
    (f : BEEP.Feed x 4) (j : Fin 4) (pre : Log) (q : ByteArray) (t : Log) :
    (BEEP.foldTest x f j pre q t).excess = 0 := by
  fin_cases j <;> rfl

private theorem firstMix_excess_zero (msg : Log → Log → Tup E2 4)
    (pre : Log) (q : ByteArray) (t : Log) :
    (firstMix msg pre q t).excess = 0 := by
  unfold firstMix
  split
  · unfold firstTest; exact test_fields_excess _ _ _
  · exact test_skip_excess

private theorem priceSwitch_excess_zero (price : Nat) (bad : Finset (Fin 1 → E2)) :
    (priceSwitch price bad).excess = 0 := by
  unfold priceSwitch
  split
  · exact test_fields_excess _ _ _
  · exact test_skip_excess

private theorem switchTest_excess_zero (k : Fin 3) (a : MixInput) (P : E2[X]) :
    (switchTest k a P).excess = 0 := by
  unfold switchTest
  exact priceSwitch_excess_zero _ _

private theorem laterMix_excess_zero (u : Assignment keys) (k l : Fin 3)
    (prior : Log → Weight × E2) (pre : Log) (q : ByteArray) (t : Log) :
    (laterMix u k l prior pre q t).excess = 0 :=
  switchTest_excess_zero _ _ _

private theorem vec3_dispatch_excess_zero (f₀ f₁ f₂ : Dispatch) (k : Fin 3)
    (pre : Log) (q : ByteArray) (t : Log)
    (h₀ : (f₀ pre q t).excess = 0) (h₁ : (f₁ pre q t).excess = 0) (h₂ : (f₂ pre q t).excess = 0) :
    ((![f₀, f₁, f₂] k) pre q t).excess = 0 := by
  fin_cases k
  · exact h₀
  · exact h₁
  · exact h₂

private theorem mix_excess_zero (u : Assignment keys) (k : Fin 3)
    (pre : Log) (q : ByteArray) (t : Log) :
    ((![firstMix (Chain.messageAt 0 (coordinates u 0)), laterMix u 0 1 firstWeightAt,
      laterMix u 1 2 (middleWeightAt u)] k) pre q t).excess = 0 :=
  vec3_dispatch_excess_zero _ _ _ k pre q t
    (firstMix_excess_zero _ _ _ _)
    (laterMix_excess_zero _ _ _ _ _ _ _)
    (laterMix_excess_zero _ _ _ _ _ _ _)

private theorem drawPlan_excess_eq (u : Assignment keys) (extra : Extras) (k : Fin 3)
    (pre : Log) (q : ByteArray) (t : Log) :
    (drawPlan u extra k pre q t).excess = Binding.logExcess pre := by
  fin_cases k <;> rfl

private theorem schedule_demands_excess_le (f : Dispatch) (L : Log) (q : ByteArray) {E : ℝ≥0}
    (hf : ∀ t, (f L q t).excess ≤ E) :
    (Machine.schedule (demands f)).excess L q ≤ E := by
  change (selectTest (demands f) L q).excess ≤ E
  unfold selectTest
  split
  next =>
    set t₀ : Test :=
      if q.size = 69 ∨ q.size = 261 then Test.skip
      else if Chain L q then f L q (history L q) else Test.skip
    have hex : ∃ t, demands f L q t := ⟨t₀, rfl⟩
    rw [chooseTest, dite_eq_left hex]
    have hspec : hex.choose = t₀ := hex.choose_spec
    rw [hspec]
    dsimp only [t₀]
    split
    · exact zero_le
    · split
      · exact hf _
      · exact zero_le
  next => exact zero_le

theorem packedPolicies_excess_le (extra : Extras) (u : Assignment keys) (L : Log) (q : ByteArray) :
    ∑ i : Fin (maskLimit u), (policies (packedPolicies extra) u i).excess L q ≤ Binding.logExcess L := by
  have hmem : primary u ∈ (Finset.univ : Finset (Fin (maskLimit u))) := Finset.mem_univ _
  rw [← Finset.add_sum_erase _ _ hmem]
  have hother : ∀ i ∈ (Finset.univ : Finset (Fin (maskLimit u))).erase (primary u),
      (policies (packedPolicies extra) u i).excess L q = 0 := by
    intro i hi
    have hne : i ≠ primary u := Finset.ne_of_mem_erase hi
    refine le_antisymm (schedule_demands_excess_le _ L q fun t => ?_) zero_le
    unfold Routing.issue
    split_ifs with h
    · cases hc : h.choose with
      | seed k => simp [Routing.atCharge, jointSeedPlan_excess_zero]
      | mix k =>
          rw [Routing.atCharge]
          dsimp only [packedPolicies]
          exact (mix_excess_zero _ _ _ _ _).le
      | fold k j => simp [Routing.atCharge, packedPolicies, foldTest_excess_zero]
      | draw k => simp [Routing.atCharge, packedPolicies, hne, Test.skip]
    · simp [packedPolicies, grid_dispatch_excess_zero]
  rw [Finset.sum_eq_zero hother, add_zero]
  refine schedule_demands_excess_le _ L q fun t => ?_
  unfold Routing.issue
  split_ifs with h
  · cases hc : h.choose with
    | seed k => simp [Routing.atCharge, jointSeedPlan_excess_zero]
    | mix k =>
        rw [Routing.atCharge]
        dsimp only [packedPolicies]
        exact (mix_excess_zero _ _ _ _ _).le.trans zero_le
    | fold k j => simp [Routing.atCharge, packedPolicies, foldTest_excess_zero]
    | draw k => simp [Routing.atCharge, packedPolicies, drawPlan_excess_eq]
  · simp [packedPolicies, grid_dispatch_excess_zero]

theorem completed_points (L : Log) (u : Assignment keys) (k : Fin 3) :
    PointsOK (Table.complete L u) L k := by
  intro j z log
  exact (logged_coordinate (tree k) k (by fin_cases k <;> decide) L u j z log).symm

namespace Packet

structure Roots (a : Packet) (L : Log) where
  index : Fin 3 → Fin L.length
  first : RootEntry (tree 0) L a.initial.1 (index 0)
  middle : RootEntry (tree 1) L a.exec.a.1.1 (index 1)
  last : RootEntry (tree 2) L a.exec.b.1.1 (index 2)

def roots (a : Packet) := ![a.initial.1,a.exec.a.1.1,a.exec.b.1.1]
variable {L : Log} {a : Packet} {π : Proof} {u : Assignment keys}

def Roots.inputs (e : Roots a L) (u : Assignment keys) : Inputs :=
  ⟨coordinates u,fun k => rowsBefore L k ((e.index k).val+1) (a.roots k)⟩

def Roots.pre (e : Roots a L) (k : Fin 3) := L.take ((e.index k).val+1)

structure Paid (a : Packet) (L : Log) (π : Proof) (vk c : Digest)
    (u : Assignment keys) (extra : Extras) : Prop where
  valid : a.Valid L π
  live : ∀ i, LiveTranscript (book (policies (packedPolicies extra) u i)) L vk c π
  good : ∀ k, ¬MarkedFamily (coordinates u k) ∧ ¬Repeats 16 (coordinates u k)
  points : ∀ k, PointsOK u L k

end Packet
end
end Packed674.Machine

end ScopePackedPolicy
