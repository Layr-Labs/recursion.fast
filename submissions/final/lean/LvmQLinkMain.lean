import LvmQLinkBridge
import LvmSchedLit
import LvmQLinkSigma
import LvmQBuildWf
import LvmReplay
import LvmSpongeTable

-- LvmPlanP20.lean
section
set_option autoImplicit false
namespace Lvm.PlanChk
open RecursionFast Lvm Lvm.Replay Lvm.QLink
def clenC (e:PE):ℕ :=
  match e.k with
  | .q0 => 0
  | .leaf => e.len
  | _ => e.len - 32
def capLk:List (ℕ × ℕ)→ℕ→ℕ
  | [],_ => 0
  | (k,l) :: r,c => bif Nat.beq k c then l else capLk r c
def entF (lk:ℕ→ℕ) (e:PE) (i:ℕ):Bool :=
  match e.k with
  | .q0 => Nat.beq i 0 && Nat.beq e.len 7
  | .fs st => Nat.ble 32 e.len && Nat.blt st i && Nat.ble 1 i
  | .leaf => Nat.ble 1 i
  | .node pe h j lvl cap =>
    Nat.beq e.len 64 && Nat.ble 2 i && Nat.blt lvl h && Nat.ble (j % 8 * h + h) 192 &&
      Nat.blt (pe + j / 8) i && Nat.ble 1 (pe + j / 8) &&
      (match cap with
       | none => true
       | some (ce,co,path) => Nat.beq (co % 8) 0 && Nat.ble path h && Nat.ble 32 co &&
           Nat.ble (co + 32 * 2 ^ (h - path)) (lk ce) && Nat.ble 1 ce && Nat.blt ce i)
def elemF (lk:ℕ→ℕ) (e:PE) (i:ℕ):Bool :=
  (Nat.beq i 0 || Nat.beq (e.len % 8) 0) && entF lk e i && Nat.ble e.len queryCap
noncomputable def passR (lk:ℕ→ℕ) (n t1 t2:ℕ) (P:List PE):List (ℕ × ℕ)→ℕ→ℕ→ℕ→Bool :=
  P.rec (fun cur i s1 s2 => cur.isEmpty && Nat.beq i n && Nat.beq s1 t1 && Nat.beq s2 t2)
    (fun e _ ih cur i s1 s2 => elemF lk e i &&
      cur.casesOn (ih [] (i + 1) (s1 + clenC e) (s2 + (40 + e.len)))
        (fun c rest => bif Nat.beq c.1 i then Nat.beq e.len c.2 && ih rest (i + 1) (s1 + clenC e) (s2 + (40 + e.len))
          else ih (c :: rest) (i + 1) (s1 + clenC e) (s2 + (40 + e.len))))
section
variable (lk:ℕ→ℕ) (n t1 t2:ℕ)
theorem passR_sound : ∀ (P:List PE) (cur:List (ℕ × ℕ)) (i s1 s2:ℕ),
    passR lk n t1 t2 P cur i s1 s2=true →
    (∀ k (hk:k < P.length),elemF lk P[k] (i + k)=true) ∧
    (∀ x∈cur,i≤x.1∧(P.getD (x.1 - i) default).len=x.2) ∧
    i + P.length=n∧s1 + (P.map clenC).sum=t1∧s2 + (P.map fun e => 40 + e.len).sum=t2
  | [],cur,i,s1,s2,h => by
    change (cur.isEmpty && Nat.beq i n && Nat.beq s1 t1 && Nat.beq s2 t2)=true at h
    simp only [Bool.and_eq_true,List.isEmpty_iff,Nat.beq_eq] at h
    obtain ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩:=h
    simp
  | e :: es,cur,i,s1,s2,h => by
    change (elemF lk e i && cur.casesOn (passR lk n t1 t2 es [] (i + 1) (s1 + clenC e) (s2 + (40 + e.len)))
        (fun c rest => bif Nat.beq c.1 i then Nat.beq e.len c.2 &&
            passR lk n t1 t2 es rest (i + 1) (s1 + clenC e) (s2 + (40 + e.len))
          else passR lk n t1 t2 es (c :: rest) (i + 1) (s1 + clenC e) (s2 + (40 + e.len))))=true at h
    rw [Bool.and_eq_true] at h
    obtain ⟨he,h⟩:=h
    have key : ∃ cur',passR lk n t1 t2 es cur' (i + 1) (s1 + clenC e) (s2 + (40 + e.len))=true ∧
        ∀ x∈cur,(x.1=i∧e.len=x.2)∨x∈cur':=by
      rcases cur with _ | ⟨c,rest⟩
      · exact ⟨[],h,fun x hx => absurd hx List.not_mem_nil⟩
      · by_cases hc:c.1=i
        · have h':(Nat.beq e.len c.2 && passR lk n t1 t2 es rest (i + 1) (s1 + clenC e)
              (s2 + (40 + e.len)))=true:=by
            simpa [hc,Nat.beq_refl] using h
          rw [Bool.and_eq_true,Nat.beq_eq] at h'
          refine ⟨rest,h'.2,fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx
          · exact Or.inl ⟨hc,h'.1⟩
          · exact Or.inr hx
        · have hb:Nat.beq c.1 i=false:=by
            cases hq:Nat.beq c.1 i
            · rfl
            · exact absurd (Nat.eq_of_beq_eq_true hq) hc
          have h':passR lk n t1 t2 es (c :: rest) (i + 1) (s1 + clenC e) (s2 + (40 + e.len))=true:=by
            simpa [hb] using h
          exact ⟨c :: rest,h',fun x hx => Or.inr hx⟩
    obtain ⟨cur',hr,hcur⟩:=key
    obtain ⟨h1,h2,h3,h4,h5⟩:=passR_sound es cur' (i + 1) _ _ hr
    refine ⟨fun k hk => ?_,fun x hx => ?_,by simp only [List.length_cons]; (clear * - i es n t1 t2 e s1 s2 h3; omega),
      by simp only [List.map_cons,List.sum_cons]; (clear * - s1 e es t1 n t2 i s2 h4; omega),by simp only [List.map_cons,List.sum_cons]; (clear * - s2 e es t2 n t1 i s1 h5; omega)⟩
    · cases k with
      | zero => simpa using he
      | succ k =>
        have:=h1 k (by simpa using hk)
        rwa [show i + 1 + k=i + (k + 1) by (clear * - i k n t1 t2 e es s1 s2; omega)] at this
    · rcases hcur x hx with ⟨hxi,hxl⟩ | hx'
      · refine ⟨hxi.ge,?_⟩
        rw [hxi,Nat.sub_self,List.getD_cons_zero,hxl]
      · obtain ⟨hle,hl⟩:=h2 x hx'
        refine ⟨by (clear * - i x n t1 t2 e es s1 s2 h3 hle; omega),?_⟩
        rw [show x.1 - i=(x.1 - (i + 1)) + 1 by (clear * - x i n t1 t2 e es s1 s2 h3 hle; omega),List.getD_cons_succ,hl]
end
theorem capLk_spec (P:List PE) : ∀ (tbl:List (ℕ × ℕ)),(∀ x∈tbl,(P.getD x.1 default).len=x.2) →
    ∀ c,capLk tbl c=(P.getD c default).len∨capLk tbl c=0
  | [],_,_ => Or.inr rfl
  | (k,l) :: r,h,c => by
    by_cases hk:k=c
    · subst hk
      left
      simp only [capLk,Nat.beq_refl,Bool.cond_true]
      exact (h (k,l) (List.mem_cons_self ..)).symm
    · have hb:Nat.beq k c=false:=by
        cases hq:Nat.beq k c
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hq) hk
      simp only [capLk,hb,Bool.cond_false]
      exact capLk_spec P r (fun x hx => h x (List.mem_cons_of_mem _ hx)) c
theorem entF_sound (P:List PE) (lk:ℕ→ℕ) (hlk : ∀ c,lk c=(P.getD c default).len∨lk c=0)
    (e:PE) (i:ℕ) (h:entF lk e i=true):entryOk P e i=true:=by
  rcases e with ⟨k,len⟩
  cases k with
  | q0 =>
    simp only [entF,entryOk,Bool.and_eq_true,Nat.beq_eq,beq_iff_eq] at h ⊢
    exact h
  | fs st =>
    simp only [entF,entryOk,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq,decide_eq_true_eq] at h ⊢
    exact h
  | leaf =>
    simp only [entF,entryOk,Nat.ble_eq,decide_eq_true_eq] at h ⊢
    exact h
  | node pe hh j lvl cap =>
    rcases cap with _ | ⟨ce,co,path⟩
    · simp only [entF,entryOk,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq,Nat.blt_eq,
        decide_eq_true_eq,beq_iff_eq] at h ⊢
      exact h
    · simp only [entF,entryOk,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq,Nat.blt_eq,
        decide_eq_true_eq,beq_iff_eq] at h ⊢
      obtain ⟨hA,⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩⟩:=h
      refine ⟨hA,⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,?_⟩,h5⟩,h6⟩⟩
      rcases hlk ce with hl | hl
      · rwa [← hl]
      · rw [hl] at h4
        exfalso
        (clear * - lk i len pe hh j lvl ce co path h4 h3 h1; omega)
def tbl20:List (ℕ × ℕ):=[(2,8224),(1250,4176),(2669,4176)]
set_option maxRecDepth 200000 in
theorem passR_P20:passR (capLk tbl20) 3895 332328 604743 (plan P20) tbl20 0 0 0=true:=by
  rw [plan,planAll,schedule,phases_P20_lit,P20_eq]; decide +kernel
section Generic
variable {P:List PE} {tbl:List (ℕ × ℕ)} {n c sl:ℕ}
theorem sound_of (h:passR (capLk tbl) n c sl P tbl 0 0 0=true) :
    (∀ k (hk:k < P.length),elemF (capLk tbl) P[k] k=true) ∧
    (∀ x∈tbl,(P.getD x.1 default).len=x.2) ∧
    P.length=n∧(P.map clenC).sum=c∧(P.map fun e => 40 + e.len).sum=sl:=by
  obtain ⟨h1,h2,h3,h4,h5⟩:=passR_sound _ _ _ _ _ _ _ _ _ h
  refine ⟨fun k hk => ?_,fun x hx => ?_,by rw [Nat.zero_add] at h3; exact h3,
    by rw [Nat.zero_add] at h4; exact h4,by rw [Nat.zero_add] at h5; exact h5⟩
  · have:=h1 k hk
    rwa [Nat.zero_add] at this
  · have:=(h2 x hx).2
    rwa [Nat.sub_zero] at this
theorem streamOkL_of (h:passR (capLk tbl) n c sl P tbl 0 0 0=true):streamOkL P=true:=by
  have hlk:=capLk_spec P tbl (sound_of h).2.1
  simp only [streamOkL,Bool.and_eq_true,List.all_eq_true]
  refine ⟨fun e he => ?_,fun x hx => ?_⟩
  · obtain ⟨k,hk,rfl⟩:=List.getElem_of_mem he
    have hk':k + 1 < P.length:=by rw [List.length_tail] at hk; (clear * - k P hk; omega)
    have h:=(sound_of h).1 _ hk'
    simp only [elemF,Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq] at h
    simp only [List.getElem_tail,beq_iff_eq]
    (clear * - P k hk tbl hk' h; omega)
  · obtain ⟨hk,he⟩ : ∃ hk:x.2 < P.length,P[x.2]=x.1:=by
      have:=List.mem_zipIdx_iff_getElem?.mp hx
      rw [List.getElem?_eq_some_iff] at this
      exact this
    have h:=(sound_of h).1 _ hk
    simp only [elemF,Bool.and_eq_true] at h
    rw [← he]
    exact entF_sound _ _ hlk _ _ h.1.2
theorem cap_of (h:passR (capLk tbl) n c sl P tbl 0 0 0=true) : ∀ e∈P,e.len≤queryCap:=by
  intro e he
  obtain ⟨k,hk,rfl⟩:=List.getElem_of_mem he
  have h:=(sound_of h).1 k hk
  simp only [elemF,Bool.and_eq_true,Nat.ble_eq] at h
  exact h.2
theorem node_of (h:passR (capLk tbl) n c sl P tbl 0 0 0=true) :
    ∀ e∈P,∀ pe h j lvl cap,e.k = .node pe h j lvl cap→e.len=64:=by
  intro e he pe hh j lvl cap hk
  obtain ⟨k,hk',rfl⟩:=List.getElem_of_mem he
  have h:=(sound_of h).1 k hk'
  simp only [elemF,entF,Bool.and_eq_true] at h
  have h2:=h.1.2
  rw [hk] at h2
  simp only [Bool.and_eq_true,Nat.beq_eq] at h2
  exact h2.1.1.1.1.1.1
end Generic
theorem sound_P20 :
    (∀ k (hk:k < (plan P20).length),elemF (capLk tbl20) (plan P20)[k] k=true) ∧
    (∀ x∈tbl20,((plan P20).getD x.1 default).len=x.2) ∧
    (plan P20).length=3895∧((plan P20).map clenC).sum=332328 ∧
    ((plan P20).map fun e => 40 + e.len).sum=604743 :=
  sound_of passR_P20
theorem elem_P20 {k:ℕ} (hk:k < (plan P20).length):elemF (capLk tbl20) (plan P20)[k] k=true :=
  sound_P20.1 k hk
theorem streamOkL_P20:streamOkL (plan P20)=true:=streamOkL_of passR_P20
theorem slen_P20:slenS (lens P20)=604743:=by
  rw [slenS,lens,List.map_map]
  exact sound_P20.2.2.2.2
theorem length_P20:(plan P20).length=3895:=sound_P20.2.2.1
theorem clen_P20:((plan P20).map clenC).sum=332328:=sound_P20.2.2.2.1
theorem cap_P20 : ∀ e∈plan P20,e.len≤queryCap:=cap_of passR_P20
theorem node_P20 : ∀ e∈plan P20,∀ pe h j lvl cap,e.k = .node pe h j lvl cap→e.len=64:=node_of passR_P20
end Lvm.PlanChk
end

-- LvmQLinkMain.lean
section
set_option autoImplicit false
namespace Lvm.QLink
open RecursionFast Lvm Lvm.Replay Lvm.Loop Lvm.Loop.Build
def qOkB (p:Params) (lay:Layout):Bool :=
  decide ((qltEntries p lay).length≤2 ^ lay.aQ) && decide (hashedLen p / 8 + 17≤2 ^ lay.m) &&
    decide (17 * nBlk (hashedLen p) + 4≤2 ^ lay.m) && decide (hashedLen p < 2 ^ 64) &&
    ((opens p).all fun o => decide (1≤o.L.path) && decide (o.L.path < o.L.height) &&
      (pchunks o.L.t).all (fun c => decide (c.2≤lay.K)) &&
      decide (eLane p o.ce + 1 + o.co / 8 + 4 * 2 ^ (o.L.height - o.L.path)≤2 ^ lay.m) &&
      decide (o.L.row < 2 ^ 64)) &&
    decide (((opens p).map fun o => o.L.t).sum≤2 ^ lay.pa)
theorem lane1C_lt:lane1C < 2 ^ 64:=lt_of_lt_of_le (ofLE_lt _) (by simp [q0Bytes])
theorem padLane_lt (L q:Nat):padLane L q < 2 ^ 64:=lt_of_lt_of_le (ofLE_lt _) (by simp)
section
variable {p:Params} {lay:Layout}
theorem hashedLen_mod (hS:StreamOk p):hashedLen p % 8=0:=by
  have:=bOff_mod hS.1 (plan p).length (by have:=plan_length_ge p; (clear * - p this; omega)) le_rfl
  rw [bOff_end,← hS.2] at this; exact this
theorem qbound_of (hS:StreamOk p) (hT2:17 * nBlk (hashedLen p) + 4≤2 ^ lay.m) (h64:hashedLen p < 2 ^ 64) :
    ∀ e∈qltEntries p lay,lay.sb≤e.1∧lay.sb≤e.2.1∧e.1 + 5≤lay.sb + 2 ^ lay.m ∧
      e.2.1 + 4≤lay.sb + 2 ^ lay.m∧e.2.2 < 2 ^ 64:=by
  have hL8:=hashedLen_mod hS
  have hL48:=hashedLen_ge hS
  have hLb:hashedLen p / 8 + 5≤2 ^ lay.m:=by simp only [nBlk] at hT2; (clear * - p lay hT2 hL8; omega)
  intro e he
  simp only [qltEntries,List.mem_append] at he
  rcases he with (h01 | hmid) | hpad
  · simp only [List.mem_cons,List.mem_nil_iff,or_false] at h01
    rcases h01 with rfl | rfl <;> dsimp only
    · exact ⟨le_rfl,by (clear * - lay p; omega),by (clear * - lay p h64 hL8 hL48 hLb; omega),by (clear * - lay p h64 hL8 hL48 hLb; omega),by simp [lane0C]⟩
    · exact ⟨by (clear * - lay p; omega),by (clear * - lay p; omega),by (clear * - lay p h64 hL8 hL48 hLb; omega),by (clear * - lay p h64 hL8 hL48 hLb; omega),lane1C_lt⟩
  · obtain ⟨⟨pe,i⟩,hx,hf⟩:=List.mem_filterMap.mp hmid
    have hgi:=List.mem_zipIdx_iff_getElem?.mp hx
    simp only at hgi hf
    have hi:i < (plan p).length:=by
      by_contra hc; rw [List.getElem?_eq_none (by (clear * - p i lay hc; omega))] at hgi; cases hgi
    have hpe:(plan p).getD i default=pe:=by
      rw [List.getD_eq_getElem?_getD,hgi,Option.getD_some]
    split at hf
    · next st hk =>
      cases hf
      have hok:=streamOk_entry hS.1 hi
      rw [hpe] at hok
      simp only [entryOk,hk,Bool.and_eq_true,decide_eq_true_eq] at hok
      obtain ⟨⟨h32,hst⟩,h1⟩:=hok
      have hin:=lanes_in hS h1 hi
      rw [hpe] at hin
      have h8:=streamOk_len hS.1 h1 hi
      rw [hpe] at h8
      have hans:ansLane p st + 4≤hashedLen p / 8:=by
        by_cases h0:st=0
        · subst h0; simp only [ansLane,ite_true]; (clear * - p lay h64 hL8 hL48 pe i; omega)
        · have:=lanes_in hS (i:=st) (by (clear * - st p lay pe i h0; omega)) (by (clear * - st p lay pe i hi hst; omega))
          simp only [ansLane,h0,ite_false]; (clear * - p st lay pe i this; omega)
      dsimp only
      exact ⟨by (clear * - lay p i pe st; omega),by (clear * - lay p st pe i; omega),by (clear * - lay p i hLb pe st h32 hin h8; omega),by (clear * - lay p st hLb pe i hans; omega),by (clear * - pe p lay h64 hL8 hL48 i st hin h8; omega)⟩
    · cases hf
  · obtain ⟨k,hk,rfl⟩:=List.mem_map.mp hpad
    rw [List.mem_range] at hk
    simp only [nBlk] at hT2 hk ⊢
    exact ⟨by (clear * - lay p k h64 hL8 hL48; omega),by (clear * - lay p k h64 hL8 hL48; omega),by (clear * - lay p k hT2 hL8 hk; omega),by (clear * - lay p k hT2 hL8 hk; omega),padLane_lt _ _⟩
theorem qOk_of (hS:StreamOk p) (h:qOkB p lay=true):QOk p lay:=by
  simp only [qOkB,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩:=h
  refine ⟨h1,qbound_of hS h3 h4,h2,fun o ho => ?_,h6⟩
  obtain ⟨⟨⟨⟨a1,a2⟩,a3⟩,a4⟩,a5⟩:=h5 o ho
  exact ⟨a1,a2,a3,a4,a5⟩
end
theorem traceBytesB_decode {p:Params} {ws:List Word} (hS:StreamOk p) (hL:LaneLink p ws) :
    traceBytesB (decode p ws)=sigma p ws:=by
  apply ba_ext
  rw [sigma,bl_mk,stream_of_laneLink hS hL]
  exact traceBytesB_data _
theorem ctxOf_cells (Q:Program):(ctxOf Q).cells=Q.cells:=rfl
section
variable {p:Params} {lay:Layout} {ws:List Word} {c:Ctx} {M:Mem}
end
section
variable {ws:List Word} {msg:ℕ→ℕ→LeanVM.Parameters.K}
end
theorem streamOk_P20:StreamOk P20 :=
  ⟨Lvm.PlanChk.streamOkL_P20,by rw [sizes_P20.2.2.2.2.2.1,Lvm.PlanChk.slen_P20]⟩
end Lvm.QLink
end
