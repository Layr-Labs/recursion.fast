import LvmWiringX
import LvmTyped
import LvmE2QFieldCorrect
import LvmLoopInterp

-- LvmTypedX.lean
section
section
-- New for lvm2 E2F (slice S1, E2F-Q; E2AC-DES §6 statement 10, "`Ty.E2` in LoopIR", renamed "the `E2` rows in
-- LoopIR" with E2F-LEAD's approval of the twin-row design, 2026-11-13).
namespace Lvm.Loop
theorem twin?_some {o o':Op} (h:o.twin? = some o') : ∃ f,o = .e2 f false∧o' = .e2 f true:=by
  unfold Op.twin? at h
  split at h
  · exact ⟨_,rfl,(Option.some.inj h).symm⟩
  · exact absurd h (by simp)
theorem twin?_e2 (f:E2Fn):(Op.e2 f false).twin? = some (.e2 f true):=rfl
theorem default_op:(default:Row).op = .assert0:=rfl
theorem twinsTpl_lo : ∀ (l:List Row),twinsTpl l=true → ∀ (t:Nat) (f:E2Fn),
    (l.getD t default).op = .e2 f false →
    t + 1 < l.length∧(l.getD (t + 1) default).op = .e2 f true ∧
      (l.getD (t + 1) default).args=(l.getD t default).args ∧
      (l.getD (t + 1) default).ty=(l.getD t default).ty
  | [],_,t,f,hop => by simp [default_op] at hop
  | [r],h,t,f,hop => by
    rcases t with _ | t
    · simp only [List.getD_cons_zero] at hop
      simp [twinsTpl,hop,twin?_e2] at h
    · simp [default_op] at hop
  | r :: r' :: rs,h,t,f,hop => by
    unfold twinsTpl at h
    rcases hr:r.op.twin? with _ | o
    · rw [hr] at h
      simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
      rcases t with _ | t
      · simp only [List.getD_cons_zero] at hop
        rw [hop,twin?_e2] at hr; exact absurd hr (by simp)
      · obtain ⟨h1,h2,h3,h4⟩:=twinsTpl_lo (r' :: rs) h.2 t f (by simpa using hop)
        exact ⟨by simpa using h1,by simpa using h2,by simpa using h3,by simpa using h4⟩
    · rw [hr] at h
      simp only [Bool.and_eq_true,beq_iff_eq] at h
      obtain ⟨⟨⟨ho,ha⟩,hty⟩,hrs⟩:=h
      obtain ⟨g,hg,rfl⟩:=twin?_some hr
      rcases t with _ | _ | t
      · simp only [List.getD_cons_zero] at hop
        rw [hg] at hop; injection hop with hf; subst hf
        exact ⟨by simp,by simpa using ho,by simpa using ha,by simpa using hty⟩
      · simp only [List.getD_cons_succ,List.getD_cons_zero] at hop
        rw [ho] at hop; simp at hop
      · obtain ⟨h1,h2,h3,h4⟩:=twinsTpl_lo rs hrs t f (by simpa using hop)
        exact ⟨by simpa using h1,by simpa using h2,by simpa using h3,by simpa using h4⟩
theorem twinsTpl_hi : ∀ (l:List Row),twinsTpl l=true → ∀ (t:Nat) (f:E2Fn),
    (l.getD t default).op = .e2 f true→0 < t∧(l.getD (t - 1) default).op = .e2 f false
  | [],_,t,f,hop => by simp [default_op] at hop
  | [r],h,t,f,hop => by
    rcases t with _ | t
    · simp only [List.getD_cons_zero] at hop
      simp [twinsTpl,hop,Op.isHi,Op.twin?] at h
    · simp [default_op] at hop
  | r :: r' :: rs,h,t,f,hop => by
    unfold twinsTpl at h
    rcases hr:r.op.twin? with _ | o
    · rw [hr] at h
      simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
      rcases t with _ | t
      · simp only [List.getD_cons_zero] at hop
        simp [hop,Op.isHi] at h
      · obtain ⟨h1,h2⟩:=twinsTpl_hi (r' :: rs) h.2 t f (by simpa using hop)
        refine ⟨by omega,?_⟩
        obtain ⟨t',rfl⟩ : ∃ t',t=t' + 1:=⟨t - 1,by omega⟩
        simpa using h2
    · rw [hr] at h
      simp only [Bool.and_eq_true,beq_iff_eq] at h
      obtain ⟨⟨⟨ho,-⟩,-⟩,hrs⟩:=h
      obtain ⟨g,hg,rfl⟩:=twin?_some hr
      rcases t with _ | _ | t
      · simp only [List.getD_cons_zero] at hop
        rw [hg] at hop; simp at hop
      · simp only [List.getD_cons_succ,List.getD_cons_zero] at hop
        rw [ho] at hop; injection hop with hf; subst hf
        exact ⟨by omega,by simpa using hg⟩
      · obtain ⟨h1,h2⟩:=twinsTpl_hi rs hrs t f (by simpa using hop)
        refine ⟨by omega,?_⟩
        obtain ⟨t',rfl⟩ : ∃ t',t=t' + 1:=⟨t - 1,by omega⟩
        simpa using h2
namespace Program
variable (Q:Program)
theorem twinsTpl_blk (htw:Q.twinsOk=true) {b:Nat} (hb:b < Q.blocks.length):twinsTpl (Q.blk b).tpl=true:=by
  simp only [twinsOk,List.all_eq_true] at htw
  apply htw
  simp only [blk,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hb,Option.getD_some]
  exact List.getElem_mem hb
theorem inst_mem_insts {b jf t:Nat} (hb:b < Q.blocks.length) (hjf:jf < (Q.blk b).size)
    (ht:t < (Q.blk b).tpl.length):Q.inst b jf t∈Q.insts :=
  (Q.mem_insts _).2 ⟨b,hb,jf,hjf,t,ht,rfl⟩
theorem e2Pair_of_holds (hwf:Q.wf=true) (htw:Q.twinsOk=true) (M:Mem) (hH:Q.Holds M)
    {b jf t:Nat} (hb:b < Q.blocks.length) (hjf:jf < (Q.blk b).size) (ht:t < (Q.blk b).tpl.length)
    {f:E2Fn} (hop:((Q.blk b).tpl.getD t default).op = .e2 f false) :
    (⟨M.k (Q.inst b jf t).ck,M.k ((Q.inst b jf t).ck + 1)⟩:FE2) =
      f.val fun o => (M.arg (Q.inst b jf t) o).c₀:=by
  obtain ⟨h1,h2,h3,h4⟩:=twinsTpl_lo _ (Q.twinsTpl_blk htw hb) t f hop
  have hok:=Q.instOk_of_mem hwf (Q.inst_mem_insts hb hjf ht)
  have hty:((Q.blk b).tpl.getD t default).ty = .K:=by
    have h:=hok.typeOk
    change ((Q.blk b).tpl.getD t default).typeOk=true at h
    simp only [Row.typeOk,hop,Bool.and_eq_true,beq_iff_eq] at h
    exact h.2
  have hck:(Q.inst b jf (t + 1)).ck=(Q.inst b jf t).ck + 1:=by
    have hw:((Q.blk b).tpl.getD t default).w .K=1:=by
      unfold Row.w Row.writes; rw [hop]; simp only [hty,if_true]
    have hr:(Q.blk b).rank .K (t + 1)=(Q.blk b).rank .K t + ((Q.blk b).tpl.getD t default).w .K:=by
      simp only [Block.rank,List.take_add_one,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ht,
        Option.getD_some,Option.toList_some,List.map_append,List.sum_append,List.map_cons,List.map_nil,
        List.sum_cons,List.sum_nil,Nat.add_zero]
    simp only [Program.inst]
    rw [hr,hw]; omega
  have hargs : ∀ o,M.arg (Q.inst b jf (t + 1)) o=M.arg (Q.inst b jf t) o:=by
    intro o
    simp only [Mem.arg,Inst.arg,Program.inst]
    rw [h3]
  have hd0:=hH _ (Q.inst_mem_insts hb hjf ht)
  have hd1:=hH _ (Q.inst_mem_insts hb hjf h1)
  change (match ((Q.blk b).tpl.getD t default).op with
    | _ => _) at hd0
  simp only [RowDef,Program.inst,hop] at hd0
  simp only [RowDef,Program.inst,h2] at hd1
  simp only [Mem.res,hty,h4,Inst.clock,Mem.rd] at hd0 hd1
  have e0:M.k (Q.inst b jf t).ck=(f.val fun o => (M.arg (Q.inst b jf t) o).c₀).coord false :=
    congrArg FE.c₀ hd0
  have e1:M.k (Q.inst b jf (t + 1)).ck=(f.val fun o => (M.arg (Q.inst b jf (t + 1)) o).c₀).coord true :=
    congrArg FE.c₀ hd1
  simp only [hargs,hck] at e1
  exact FE2.ext_coord (by rw [← e0]; rfl) (by rw [← e1]; rfl)
end Program
end Lvm.Loop
end
set_option autoImplicit false
namespace Lvm.Typed
open Lvm.Loop
theorem lhx_ofK_add (a b:FK):FE.ofK (a + b)=FE.ofK a + FE.ofK b:=FE.ofKRingHom.map_add a b
theorem lhx_ofK_mul (a b:FK):FE.ofK (a * b)=FE.ofK a * FE.ofK b:=FE.ofKRingHom.map_mul a b
theorem lhx_instEntsX_slot (Q:Program) (lay:Lay) (i:Inst) {e:Ent} (he:e∈instEntsX Q lay i) :
    e.x=lay.slot i.blk i.t i.jf∧Row.isCon i.row=true:=by
  simp only [instEntsX] at he
  split at he
  · rename_i hop
    refine ⟨?_,by simp only [Row.isCon,hop]⟩
    simp only [List.mem_append] at he
    rcases he with ((((((he | he) | he) | he) | he) | he) | he) | he <;> exact (lh_mem_tagE he).2.1
  · rename_i hop
    refine ⟨?_,by simp only [Row.isCon,hop]⟩
    simp only [List.mem_append] at he
    rcases he with ((he | he) | he) | he <;> exact (lh_mem_tagE he).2.1
  · exact absurd he List.not_mem_nil
  · exact ⟨(lh_instEnts_mem Q lay i he).2.1,lh_instEnts_con Q lay i he⟩
theorem lhx_ents_at {Q:Program} {lay:Lay} (hlay:lay.Ok Q) {b t jf:ℕ}
    (hb:b < Q.blocks.length) (ht:t < (Q.blk b).tpl.length) (hjf:jf < 2 ^ (Q.blk b).lsize)
    (hc:Row.isCon ((Q.blk b).tpl.getD t default)=true) (o:ℕ) :
    (entsX Q lay).filter (fun e ↦ e.o == o && e.x == lay.slot b t jf) =
      (instEntsX Q lay (Q.inst b jf t)).filter (·.o == o):=by
  have hother : ∀ b' < Q.blocks.length,∀ jf' < 2 ^ (Q.blk b').lsize,∀ t' < (Q.blk b').tpl.length,
      ¬ (b'=b∧jf'=jf∧t'=t) →
        (instEntsX Q lay (Q.inst b' jf' t')).filter (fun e ↦ e.o == o && e.x == lay.slot b t jf)=[]:=by
    intro b' hb' jf' hjf' t' ht' hne
    rw [List.filter_eq_nil_iff]
    intro e he hp
    obtain ⟨h2,hcon⟩:=lhx_instEntsX_slot Q lay _ he
    simp only [Bool.and_eq_true,beq_iff_eq] at hp
    have:=lh_slot_inj hlay hb' ht' hjf' hcon hb ht hjf hc (h2.symm.trans hp.2)
    exact hne ⟨this.1,this.2.2,this.2.1⟩
  have haux:(auxEnts lay).filter (fun e ↦ e.o == o && e.x == lay.slot b t jf)=[]:=by
    rw [List.filter_eq_nil_iff]
    intro e he hp
    simp only [Bool.and_eq_true,beq_iff_eq] at hp
    exact lh_aux_ne_slot hlay hb ht hjf hc e he hp.2
  rw [entsX,List.filter_append,haux,List.append_nil,List.filter_flatMap,phi_insts,List.flatMap_assoc]
  rw [lh_flatMap_single _ b _ hb ?_]
  · rw [List.flatMap_assoc,lh_flatMap_single _ jf _ hjf ?_]
    · rw [List.flatMap_map,lh_flatMap_single _ t _ ht ?_]
      · refine List.filter_congr fun e he ↦ ?_
        have h2:e.x=lay.slot b t jf:=(lhx_instEntsX_slot Q lay _ he).1
        simp only [h2,beq_self_eq_true,Bool.and_true]
      · intro t' ht' hne; exact hother b hb jf hjf t' ht' fun h ↦ hne h.2.2
    · intro jf' hjf' hne
      rw [List.flatMap_map,List.flatMap_eq_nil_iff]
      intro t' ht'
      exact hother b hb jf' hjf' t' (List.mem_range.mp ht') fun h ↦ hne h.2.1
  · intro b' hb' hne
    rw [List.flatMap_assoc,List.flatMap_eq_nil_iff]
    intro jf' hjf'
    rw [List.flatMap_map,List.flatMap_eq_nil_iff]
    intro t' ht'
    exact hother b' hb' jf' (List.mem_range.mp hjf') t' (List.mem_range.mp ht') fun h ↦ hne h.1
theorem lhx_matZX_eq (Q:Program) (lay:Lay) (o:ℕ) (z:ℕ→FK) (x:ℕ) :
    matZX Q lay o z x=lh_val z ((entsX Q lay).filter fun e ↦ e.o == o && e.x == x) :=
  phi_foldr_eq_sum (fun e:Ent ↦ e.c * FE.ofK (z e.y)) _
abbrev lvX (Q:Program) (lay:Lay) (z:ℕ→FK) (i:Inst) (o:ℕ):FE :=
  lh_val z ((instEntsX Q lay i).filter (·.o == o))
theorem lhx_slot (Q:Program) (lay:Lay) (z:ℕ→FK) (hlay:lay.Ok Q) (h:WiringRelX Q lay z) {b t jf:ℕ}
    (hb:b < Q.blocks.length) (ht:t < (Q.blk b).tpl.length) (hjf:jf < 2 ^ (Q.blk b).lsize)
    (hc:Row.isCon ((Q.blk b).tpl.getD t default)=true) :
    let i:=Q.inst b jf t
    lvX Q lay z i 0 * lvX Q lay z i 1 + lvX Q lay z i 4 * lvX Q lay z i 5 + lvX Q lay z i 2 + lvX Q lay z i 3=0 ∧
      lvX Q lay z i 0 * lvX Q lay z i 5 + lvX Q lay z i 4 * lvX Q lay z i 1 +
        FE.ofK FK.x * (lvX Q lay z i 4 * lvX Q lay z i 5) + lvX Q lay z i 6 + lvX Q lay z i 7=0:=by
  have:=h (lay.slot b t jf)
  simp only [relX0,relX1,lhx_matZX_eq,lhx_ents_at hlay hb ht hjf hc] at this
  exact this
theorem lhx_val_hi (Q:Program) (lay:Lay) (z:ℕ→FK) (i:Inst) {o:ℕ} (ho:4≤o) :
    lh_val z ((instEnts Q lay i).filter (·.o == o))=0:=by
  rw [List.filter_eq_nil_iff.mpr fun e he hp ↦ by
    have:=(lh_instEnts_mem Q lay i he).1
    simp only [beq_iff_eq] at hp; (clear * - o ho e this hp; omega)]
  rfl
theorem twin_of_wiringX (Q:Program) (lay:Lay) (z:ℕ→FK) (hwf:Q.wf=true) (htw:Q.twinsOk=true)
    (hlay:lay.Ok Q) (hone:z lay.one=1) (h:WiringRelX Q lay z) {b jf t:ℕ} (hb:b < Q.blocks.length)
    (hjf:jf < (Q.blk b).size) (ht:t < (Q.blk b).tpl.length) {f:E2Fn}
    (hop:((Q.blk b).tpl.getD t default).op = .e2 f false) :
    Q.RowDef (memOf lay z) (Q.inst b jf t)∧Q.RowDef (memOf lay z) (Q.inst b jf (t + 1)):=by
  obtain ⟨h1,h2,h3,h4⟩:=twinsTpl_lo _ (Q.twinsTpl_blk htw hb) t f hop
  have htyOk:=lh_wf_typeOk hwf hb ht
  simp only [Row.typeOk,hop,Bool.and_eq_true,beq_iff_eq,List.length_map] at htyOk
  obtain ⟨⟨hlen,hallK⟩,hty⟩:=htyOk
  set M:=memOf lay z with hM
  set i:=Q.inst b jf t with hi
  have hopi:i.row.op = .e2 f false:=hop
  have hA : ∀ o < f.arity,FE.ofK (M.arg i o).c₀=M.arg i o:=by
    intro o ho
    have hmem:(i.row.args.getD o default)∈i.row.args:=by
      simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (show o < i.row.args.length by
        change o < ((Q.blk b).tpl.getD t default).args.length; (clear * - o Q b t jf f hlen ho; omega)),Option.getD_some]
      exact List.getElem_mem _
    have hK:(i.row.args.getD o default).ty = .K :=
      beq_iff_eq.mp (List.all_eq_true.mp hallK _ (List.mem_map_of_mem (f:=fun a:Addr ↦ a.ty) hmem))
    simp only [Mem.arg,Inst.arg,hK]; rfl
  have hargs : ∀ o,M.arg (Q.inst b jf (t + 1)) o=M.arg i o:=by
    intro o; simp only [hi,Mem.arg,Inst.arg,Program.inst]; rw [h3]
  have hck:(Q.inst b jf (t + 1)).ck=i.ck + 1:=by
    have hw:((Q.blk b).tpl.getD t default).w .K=1:=by
      unfold Row.w Row.writes; rw [hop]; simp only [hty,if_true]
    have hr:(Q.blk b).rank .K (t + 1)=(Q.blk b).rank .K t + ((Q.blk b).tpl.getD t default).w .K:=by
      simp only [Block.rank,List.take_add_one,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ht,
        Option.getD_some,Option.toList_some,List.map_append,List.sum_append,List.map_cons,List.map_nil,
        List.sum_cons,List.sum_nil,Nat.add_zero]
    simp only [hi,Program.inst]
    rw [hr,hw]; (clear * - Q b jf t f; omega)
  have hres0:M.res i=M.rd .K i.ck:=by simp only [Mem.res]; rw [show i.row.ty = .K from hty]; rfl
  have hres1:M.res (Q.inst b jf (t + 1))=M.rd .K (i.ck + 1):=by
    simp only [Mem.res]; rw [show (Q.inst b jf (t + 1)).row.ty = .K from h4.trans hty,Inst.clock_K,hck]
  have hc:Row.isCon ((Q.blk b).tpl.getD t default)=true:=by simp only [Row.isCon,hop]
  obtain ⟨R0,R1⟩:=lhx_slot Q lay z hlay h hb ht hjf hc
  simp only [lvX] at R0 R1
  rw [← hi] at R0 R1
  have hd0:Q.RowDef M i↔M.res i=FE.ofK ((f.val fun o ↦ (M.arg i o).c₀).coord false):=by
    simp only [Program.RowDef,hopi]
  have hd1:Q.RowDef M (Q.inst b jf (t + 1)) ↔
      M.res (Q.inst b jf (t + 1))=FE.ofK ((f.val fun o ↦ (M.arg i o).c₀).coord true):=by
    have hop1:(Q.inst b jf (t + 1)).row.op = .e2 f true:=h2
    simp only [Program.RowDef,hop1,hargs]
  rw [hd0,hd1,hres1]
  cases f with
  | mul =>
    simp only [instEntsX,hopi,lh_val_append,lh_val_tagE,Nat.reduceEqDiff,↓reduceIte,add_zero,zero_add,
      lh_argSum hone,lh_resSum hone,lh_cellSum hone,one_mul] at R0 R1
    simp only [E2Fn.arity] at hA
    simp only [E2Fn.val,E2Fn.opd,FE2.mul_def,FE2.add_def,FE2.coord_false,FE2.coord_true,Nat.mul_zero,
      Nat.zero_add,Nat.mul_one,Nat.reduceMul,Nat.reduceAdd,lhx_ofK_add,lhx_ofK_mul,
      hA 0 (by (clear * - Q b jf t; omega)),hA 1 (by (clear * - Q b jf t; omega)),hA 2 (by (clear * - Q b jf t; omega)),hA 3 (by (clear * - Q b jf t; omega)),hA 4 (by (clear * - Q b jf t; omega)),hA 5 (by (clear * - Q b jf t; omega))]
    exact ⟨lh_c2 R0,lh_c2 R1⟩
  | lin k k₀ k₁ =>
    simp only [instEntsX,hopi,lh_val_append,lh_val_tagE,Nat.reduceEqDiff,↓reduceIte,add_zero,zero_add,
      lh_psum_append,lh_argSum hone,lh_resSum hone,lh_cellSum hone,lh_psum_one hone,one_mul,mul_zero,
      zero_mul] at R0 R1
    simp only [E2Fn.arity] at hA
    simp only [E2Fn.val,E2Fn.opd,FE2.mul_def,FE2.add_def,FE2.ofK,FE2.coord_false,FE2.coord_true,
      Nat.mul_zero,Nat.zero_add,Nat.mul_one,Nat.reduceMul,Nat.reduceAdd,zero_mul,mul_zero,add_zero,
      lhx_ofK_add,lhx_ofK_mul,hA 0 (by (clear * - Q b jf t k k₀ k₁; omega)),hA 1 (by (clear * - Q b jf t k k₀ k₁; omega)),hA 2 (by (clear * - Q b jf t k k₀ k₁; omega)),hA 3 (by (clear * - Q b jf t k k₀ k₁; omega))]
    exact ⟨lh_c2 R0,lh_c2 R1⟩
theorem rowDef_of_wiringX (Q:Program) (lay:Lay) (z:ℕ→FK) (hwf:Q.wf=true) (htw:Q.twinsOk=true)
    (hlay:lay.Ok Q) (hone:z lay.one=1) (h:WiringRelX Q lay z) {i:Inst} (hi:i∈Q.insts)
    (hrd : ∀ lo m,i.row.op = .readd lo m→Q.RowDef (memOf lay z) i) :
    Q.RowDef (memOf lay z) i∧Program.RowAssert (memOf lay z) i:=by
  obtain ⟨b,hb,jf,hjf,t,ht,rfl⟩:=lh_mem_insts hi
  by_cases he : ∃ f hh,(Q.inst b jf t).row.op = .e2 f hh
  · obtain ⟨f,hh,hop⟩:=he
    refine ⟨?_,by simp only [Program.RowAssert,hop]⟩
    cases hh
    · exact (twin_of_wiringX Q lay z hwf htw hlay hone h hb hjf ht hop).1
    · obtain ⟨hpos,hprev⟩:=twinsTpl_hi _ (Q.twinsTpl_blk htw hb) t f hop
      have:=(twin_of_wiringX Q lay z hwf htw hlay hone h hb hjf (t:=t - 1) (by (clear * - t Q b jf ht hpos; omega)) hprev).2
      rwa [Nat.sub_add_cancel hpos] at this
  · have he2 : ∀ f hh,(Q.inst b jf t).row.op ≠ .e2 f hh:=fun f hh h' ↦ he ⟨f,hh,h'⟩
    refine lh_row_at Q lay z hwf hlay hone hb hjf ht hi (fun hc ↦ ?_) (fun lo m hop ↦ hrd lo m hop) he2
    obtain ⟨R0,-⟩:=lhx_slot Q lay z hlay h hb ht hjf hc
    simp only [lvX,lhx_instEntsX_ne' Q lay _ he2,lhx_val_hi Q lay z _ (le_refl 4),
      lhx_val_hi Q lay z _ (show 4≤5 by (clear * - Q b jf t; omega)),mul_zero,add_zero] at R0
    exact R0
theorem holds_of_wiringX (Q:Program) (lay:Lay) (z:ℕ→FK) (hwf:Q.wf=true) (htw:Q.twinsOk=true)
    (hlay:lay.Ok Q) (hone:z lay.one=1) (h:WiringRelX Q lay z) (hrd:ReaddOk Q (memOf lay z)) :
    Q.Holds (memOf lay z)∧Q.Asserts (memOf lay z) :=
  ⟨fun i hi ↦ (rowDef_of_wiringX Q lay z hwf htw hlay hone h hi (hrd _ hi)).1,
    fun i hi ↦ (rowDef_of_wiringX Q lay z hwf htw hlay hone h hi (hrd _ hi)).2⟩
theorem typed_soundX (Q:Program) (lay:Lay) (z:ℕ→FK) (hwf:Q.wf=true) (htw:Q.twinsOk=true)
    (inK:Array FK) (inE:Array FE) (hsz:inK.size=Q.nInK∧inE.size=Q.nInE) (hlay:lay.Ok Q)
    (hone:z lay.one=1) (h:WiringRelX Q lay z) (hrd:ReaddOk Q (memOf lay z))
    (hin:Q.Inputs (memOf lay z) inK inE) (hinj:GInj (max (Q.cells .K) (Q.cells .E)))
    (hinb:(Q.interp inK inE).inb=true) :
    (memOf lay z).Agrees (Q.interpMem inK inE) (Q.cells .K) (Q.cells .E) ∧
      (Q.interp inK inE).ok=true:=by
  obtain ⟨hH,hA⟩:=holds_of_wiringX Q lay z hwf htw hlay hone h hrd
  obtain ⟨hag,hiff⟩:=Q.interp_unique hwf inK inE hsz _ hin hH hinj hinb
  exact ⟨hag,hiff.mpr hA⟩
end Lvm.Typed
end

-- LvmE2TWiring.lean
section
section
set_option autoImplicit false
namespace Lvm.Typed
open Lvm.Loop
theorem tw_fk_ofNat (n:ℕ) [n.AtLeastTwo]:(OfNat.ofNat n:FK)=((n % 2:ℕ):FK):=by
  rw [← CharP.cast_eq_mod FK 2 n]; rfl
theorem tw_fe_add_def (x y:FE):x + y=⟨x.c₀ + y.c₀,x.c₁ + y.c₁,x.c₂ + y.c₂⟩:=rfl
theorem tw_fe_mul_def (x y:FE):x * y =
    ⟨x.c₀ * y.c₀ + (x.c₁ + x.c₂) * (y.c₁ + y.c₂) + x.c₁ * y.c₁ + x.c₂ * y.c₂,
      (x.c₀ + x.c₁) * (y.c₀ + y.c₁) + x.c₀ * y.c₀ + (x.c₁ + x.c₂) * (y.c₁ + y.c₂),
      (x.c₀ + x.c₂) * (y.c₀ + y.c₂) + x.c₀ * y.c₀ + x.c₁ * y.c₁⟩:=rfl
theorem tw_entsX_o (Q:Program) (lay:Lay) (hlay:lay.Ok Q) : ∀ e∈entsX Q lay,e.o < 8:=by
  intro e he
  simp only [entsX,auxEnts,List.mem_append,List.mem_flatMap,List.mem_range] at he
  rcases he with ⟨i,-,he⟩ | ⟨k,-,j,-,r,-,he⟩
  · exact instEntsX_o Q lay i e he
  · have:=auxRowEnts_o' hlay k r j e he; omega
theorem tw_foldr_sum {α β:Type} [AddCommMonoid β] (l:List α) (f:α→β) :
    l.foldr (fun e acc ↦ f e + acc) 0=(l.map f).sum:=by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.foldr_cons,ih,List.map_cons,List.sum_cons]
theorem tw_foldr_filter {α β:Type} [AddCommMonoid β] (l:List α) (p:α→Bool) (f:α→β) :
    (l.filter p).foldr (fun e acc ↦ f e + acc) 0=(l.map fun e ↦ if p e then f e else 0).sum:=by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h:p a <;> simp only [h,List.filter_cons_of_pos,List.foldr_cons,ih,List.map_cons,↓reduceIte,List.sum_cons,Bool.false_eq_true,not_false_eq_true,List.filter_cons_of_neg,zero_add]
theorem tw_sum_filter_map {α β:Type} [AddCommMonoid β] (l:List α) (p:α→Bool) (f:α→β) :
    ((l.filter p).map f).sum=(l.map fun e ↦ if p e then f e else 0).sum:=by
  rw [← tw_foldr_sum,tw_foldr_filter]
theorem tw_sum_flatMap {α β γ:Type} [AddCommMonoid γ] (l:List α) (f:α→List β) (h:β→γ) :
    ((l.flatMap f).map h).sum=(l.map fun a ↦ ((f a).map h).sum).sum:=by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons]
theorem tw_sum_filterMap_ne {β γ:Type} [AddCommMonoid β] (l:List ℕ) (c:ℕ→FK) (F:ℕ→γ)
    (g:γ→β) (hg : ∀ j,c j=0→g (F j)=0) :
    ((l.filterMap fun j ↦ if c j == 0 then none else some (F j)).map g).sum =
      (l.map fun j ↦ g (F j)).sum:=by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h:c a=0
    · rw [List.filterMap_cons_none (by simp only [h,BEq.rfl,↓reduceIte])]
      simp only [ih,List.map_cons,List.sum_cons,hg a h,zero_add]
    · rw [List.filterMap_cons_some (b:=F a) (by simp only [beq_iff_eq,h,↓reduceIte])]
      simp only [List.map_cons,List.sum_cons,ih]
theorem tw_fe2_sum_mk {α:Type} (l:List α) (f g:α→FK) :
    (l.map fun a ↦ (⟨f a,g a⟩:FE2)).sum=⟨(l.map f).sum,(l.map g).sum⟩:=by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons,List.sum_cons,ih]; rfl
theorem tw_alg0 (a0 a1 b0 b1 d0 d1 w0 w1:FE) :
    (⟨a0.c₀,a1.c₀⟩:FE2) * (⟨b0.c₀,b1.c₀⟩:FE2) + ((⟨a0.c₁,a1.c₁⟩:FE2) * (⟨b0.c₂,b1.c₂⟩:FE2) + (⟨a0.c₂,a1.c₂⟩:FE2) * (⟨b0.c₁,b1.c₁⟩:FE2)) +
        ((⟨d0.c₀,d1.c₀⟩:FE2) + (⟨w0.c₀,w1.c₀⟩:FE2)) =
      ⟨(a0 * b0 + a1 * b1 + d0 + w0).c₀,(a0 * b1 + a1 * b0 + FE.ofK FK.x * (a1 * b1) + d1 + w1).c₀⟩:=by
  simp only [tw_fe_mul_def,tw_fe_add_def,FE.ofK,FE2.mul_def,FE2.add_def,FE2.mk.injEq]
  constructor <;> ring_nf <;>
    simp only [tw_fk_ofNat,Nat.reduceMod,Nat.cast_zero,mul_zero,add_zero]
theorem tw_alg1 (a0 a1 b0 b1 d0 d1 w0 w1:FE) :
    (⟨a0.c₀,a1.c₀⟩:FE2) * (⟨b0.c₁,b1.c₁⟩:FE2) + (⟨a0.c₁,a1.c₁⟩:FE2) * (⟨b0.c₀,b1.c₀⟩:FE2) + ((⟨a0.c₁,a1.c₁⟩:FE2) * (⟨b0.c₂,b1.c₂⟩:FE2) + (⟨a0.c₂,a1.c₂⟩:FE2) * (⟨b0.c₁,b1.c₁⟩:FE2)) + (⟨a0.c₂,a1.c₂⟩:FE2) * (⟨b0.c₂,b1.c₂⟩:FE2) +
        ((⟨d0.c₁,d1.c₁⟩:FE2) + (⟨w0.c₁,w1.c₁⟩:FE2)) =
      ⟨(a0 * b0 + a1 * b1 + d0 + w0).c₁,(a0 * b1 + a1 * b0 + FE.ofK FK.x * (a1 * b1) + d1 + w1).c₁⟩:=by
  simp only [tw_fe_mul_def,tw_fe_add_def,FE.ofK,FE2.mul_def,FE2.add_def,FE2.mk.injEq]
  constructor <;> ring_nf <;>
    simp only [tw_fk_ofNat,Nat.reduceMod,Nat.cast_zero,Nat.cast_one,mul_zero,mul_one,add_zero]
theorem tw_alg2 (a0 a1 b0 b1 d0 d1 w0 w1:FE) :
    (⟨a0.c₀,a1.c₀⟩:FE2) * (⟨b0.c₂,b1.c₂⟩:FE2) + (⟨a0.c₁,a1.c₁⟩:FE2) * (⟨b0.c₁,b1.c₁⟩:FE2) + (⟨a0.c₂,a1.c₂⟩:FE2) * (⟨b0.c₀,b1.c₀⟩:FE2) + (⟨a0.c₂,a1.c₂⟩:FE2) * (⟨b0.c₂,b1.c₂⟩:FE2) +
        ((⟨d0.c₂,d1.c₂⟩:FE2) + (⟨w0.c₂,w1.c₂⟩:FE2)) =
      ⟨(a0 * b0 + a1 * b1 + d0 + w0).c₂,(a0 * b1 + a1 * b0 + FE.ofK FK.x * (a1 * b1) + d1 + w1).c₂⟩:=by
  simp only [tw_fe_mul_def,tw_fe_add_def,FE.ofK,FE2.mul_def,FE2.add_def,FE2.mk.injEq]
  constructor <;> ring_nf <;>
    simp only [tw_fk_ofNat,Nat.reduceMod,Nat.cast_zero,Nat.cast_one,mul_zero,mul_one,add_zero]
end Lvm.Typed
end
set_option autoImplicit false
namespace Lvm.Typed
open Lvm.Loop LeanVM.Parameters
structure EntT where
  o:ℕ
  x:ℕ
  y:ℕ
  c:FE2
  deriving Inhabited
def feCoord (a:FE):ℕ→FK
  | 0 => a.c₀
  | 1 => a.c₁
  | _ => a.c₂
def xPowT (s:ℕ):FE2:=if s=0 then 1 else ⟨0,1⟩
def splitEnt (e:Ent):List EntT :=
  (List.range 3).filterMap fun j ↦
    if feCoord e.c j == 0 then none
    else some ⟨e.o % 4 + 4 * j,e.x,e.y,FE2.ofK (feCoord e.c j) * xPowT (e.o / 4)⟩
def entsT (Q:Program) (lay:Lay):List EntT:=(entsX Q lay).flatMap splitEnt
def matZT (Q:Program) (lay:Lay) (o:ℕ) (z:ℕ→FK) (x:ℕ):FE2 :=
  ((entsT Q lay).filter fun e ↦ e.o == o && e.x == x).foldr (fun e acc ↦ e.c * FE2.ofK (z e.y) + acc) 0
def mulY3 {R:Type} [Add R] [Mul R] (a b:ℕ→R):ℕ→R
  | 0 => a 0 * b 0 + (a 1 * b 2 + a 2 * b 1)
  | 1 => a 0 * b 1 + a 1 * b 0 + (a 1 * b 2 + a 2 * b 1) + a 2 * b 2
  | _ => a 0 * b 2 + a 1 * b 1 + a 2 * b 0 + a 2 * b 2
def relT (Q:Program) (lay:Lay) (z:ℕ→FK) (x k:ℕ):FE2 :=
  mulY3 (fun j ↦ matZT Q lay (4 * j) z x) (fun j ↦ matZT Q lay (1 + 4 * j) z x) k +
    (matZT Q lay (2 + 4 * k) z x + matZT Q lay (3 + 4 * k) z x)
def WiringRelT (Q:Program) (lay:Lay) (z:ℕ→FK):Prop :=
  ∀ x k,k < 3→ relT Q lay z x k=0
theorem wiringRelT_iff (Q:Program) (lay:Lay) (hlay:lay.Ok Q) (z:ℕ→FK) :
    WiringRelT Q lay z↔WiringRelX Q lay z:=by
  have cAdd : ∀ (a b:FE) (j:ℕ),feCoord (a + b) j=feCoord a j + feCoord b j:=by
    intro a b j; rcases j with _ | _ | j <;> rfl
  have cZero : ∀ j,feCoord 0 j=0:=by intro j; rcases j with _ | _ | j <;> rfl
  have cMul : ∀ (a:FE) (k:FK) (j:ℕ),feCoord (a * FE.ofK k) j=feCoord a j * k:=by
    intro a k j
    rcases j with _ | _ | j <;> simp only [feCoord,tw_fe_mul_def,FE.ofK] <;> ring_nf <;>
      simp only [tw_fk_ofNat,Nat.reduceMod,Nat.cast_zero,mul_zero,zero_add]
  have cSum : ∀ {α:Type} (l:List α) (f:α→FE) (j:ℕ),
      feCoord (l.map f).sum j=(l.map fun a ↦ feCoord (f a) j).sum:=by
    intro α l f j
    induction l with
    | nil => exact cZero j
    | cons a l ih => simp only [List.map_cons,List.sum_cons,cAdd,ih]
  have hEnt : ∀ e:Ent,e.o < 8 → ∀ m j,m < 4→j < 3 → ∀ x,
      ((splitEnt e).map fun e':EntT ↦
          if (e'.o == m + 4 * j && e'.x == x)=true then e'.c * FE2.ofK (z e'.y) else 0).sum =
        ⟨feCoord (if (e.o == m && e.x == x)=true then e.c * FE.ofK (z e.y) else 0) j,
         feCoord (if (e.o == m + 4 && e.x == x)=true then e.c * FE.ofK (z e.y) else 0) j⟩:=by
    intro e he m j hm hj x
    unfold splitEnt
    rw [tw_sum_filterMap_ne _ _ _ _ (fun j' hj' ↦ by simp only [Bool.and_eq_true,beq_iff_eq,hj',show FE2.ofK 0=0 from rfl,zero_mul,ite_self])]
    obtain ⟨o,ex,ey,c⟩:=e
    simp only at he ⊢
    have key : ∀ j',(o % 4 + 4 * j' == m + 4 * j)=(j' == j && o % 4 == m):=by
      intro j'
      apply Bool.eq_iff_iff.2
      simp only [beq_iff_eq,Bool.and_eq_true]
      exact ⟨fun h ↦ ⟨by omega,by omega⟩,fun h ↦ by omega⟩
    have k0:(o == m)=(o / 4 == 0 && o % 4 == m):=by
      apply Bool.eq_iff_iff.2
      simp only [beq_iff_eq,Bool.and_eq_true]
      exact ⟨fun h ↦ ⟨by omega,by omega⟩,fun h ↦ by omega⟩
    have k1:(o == m + 4)=(o / 4 == 1 && o % 4 == m):=by
      apply Bool.eq_iff_iff.2
      simp only [beq_iff_eq,Bool.and_eq_true]
      exact ⟨fun h ↦ ⟨by omega,by omega⟩,fun h ↦ by omega⟩
    rw [show List.range 3=[0,1,2] from rfl]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,key,k0,k1]
    have hs:o / 4=0∨o / 4=1:=by omega
    generalize o / 4=s at hs ⊢
    generalize (o % 4 == m)=b1
    generalize (ex == x)=b2
    rcases hs with rfl | rfl <;> cases b1 <;> cases b2 <;> interval_cases j <;>
      simp only [BEq.rfl,Bool.and_false,Bool.and_self,Bool.false_eq_true,↓reduceIte,Nat.reduceBEq,add_zero,cZero,Bool.and_true,FE2.ofK,xPowT,mul_one,FE2.mul_def,mul_zero,zero_mul,cMul,zero_add,one_ne_zero] <;> rfl
  have hA : ∀ m j,m < 4→j < 3 → ∀ x,
      matZT Q lay (m + 4 * j) z x=⟨feCoord (matZX Q lay m z x) j,feCoord (matZX Q lay (m + 4) z x) j⟩:=by
    intro m j hm hj x
    unfold matZT matZX entsT
    rw [tw_foldr_filter,tw_foldr_filter,tw_foldr_filter,tw_sum_flatMap,cSum,cSum,← tw_fe2_sum_mk]
    apply congrArg
    apply List.map_congr_left
    intro e he
    exact hEnt e (tw_entsX_o Q lay hlay e he) m j hm hj x
  have hAlg : ∀ (a0 a1 b0 b1 d0 d1 w0 w1:FE) (k:ℕ),k < 3 →
      mulY3 (fun j ↦ (⟨feCoord a0 j,feCoord a1 j⟩:FE2)) (fun j ↦ (⟨feCoord b0 j,feCoord b1 j⟩:FE2)) k +
          ((⟨feCoord d0 k,feCoord d1 k⟩:FE2) + ⟨feCoord w0 k,feCoord w1 k⟩) =
        ⟨feCoord (a0 * b0 + a1 * b1 + d0 + w0) k,
          feCoord (a0 * b1 + a1 * b0 + FE.ofK FK.x * (a1 * b1) + d1 + w1) k⟩:=by
    intro a0 a1 b0 b1 d0 d1 w0 w1 k hk
    interval_cases k
    · exact tw_alg0 a0 a1 b0 b1 d0 d1 w0 w1
    · exact tw_alg1 a0 a1 b0 b1 d0 d1 w0 w1
    · exact tw_alg2 a0 a1 b0 b1 d0 d1 w0 w1
  have hCongr : ∀ (a a' b b':ℕ→FE2),(∀ j < 3,a j=a' j)→(∀ j < 3,b j=b' j) →
      ∀ k,mulY3 a b k=mulY3 a' b' k:=by
    intro a a' b b' ha hb k
    have a0:=ha 0 (by decide); have a1:=ha 1 (by decide); have a2:=ha 2 (by decide)
    have b0:=hb 0 (by decide); have b1:=hb 1 (by decide); have b2:=hb 2 (by decide)
    rcases k with _ | _ | k <;> simp only [mulY3,a0,a1,a2,b0,b1,b2]
  have hRel : ∀ x k,k < 3→ relT Q lay z x k=⟨feCoord (relX0 Q lay z x) k,feCoord (relX1 Q lay z x) k⟩:=by
    intro x k hk
    unfold relT
    rw [hCongr _ (fun j ↦ ⟨feCoord (matZX Q lay 0 z x) j,feCoord (matZX Q lay 4 z x) j⟩) _
        (fun j ↦ ⟨feCoord (matZX Q lay 1 z x) j,feCoord (matZX Q lay 5 z x) j⟩)
        (fun j hj ↦ by have h:=hA 0 j (by omega) hj x; rwa [Nat.zero_add] at h)
        (fun j hj ↦ hA 1 j (by omega) hj x),
      hA 2 k (by omega) hk x,hA 3 k (by omega) hk x]
    exact hAlg _ _ _ _ _ _ _ _ k hk
  have hZero : ∀ a:FE,a=0 ↔ ∀ k < 3,feCoord a k=0:=by
    intro a
    constructor
    · rintro rfl k _
      exact cZero k
    · intro h
      obtain ⟨c0,c1,c2⟩:=a
      have h0:=h 0 (by omega)
      have h1:=h 1 (by omega)
      have h2:=h 2 (by omega)
      simp only [feCoord] at h0 h1 h2
      subst h0 h1 h2
      rfl
  unfold WiringRelT WiringRelX
  constructor
  · intro h x
    rw [hZero,hZero]
    exact ⟨fun k hk ↦ congrArg FE2.re ((hRel x k hk).symm.trans (h x k hk)),
      fun k hk ↦ congrArg FE2.im ((hRel x k hk).symm.trans (h x k hk))⟩
  · intro h x k hk
    have h':=h x
    rw [hZero,hZero] at h'
    rw [hRel x k hk,h'.1 k hk,h'.2 k hk]
    rfl
theorem holds_of_wiringT (Q:Program) (lay:Lay) (z:ℕ→FK) (hwf:Q.wf=true) (htw:Q.twinsOk=true)
    (hlay:lay.Ok Q) (hone:z lay.one=1) (h:WiringRelT Q lay z) (hrd:ReaddOk Q (memOf lay z)) :
    Q.Holds (memOf lay z)∧Q.Asserts (memOf lay z) :=
  holds_of_wiringX Q lay z hwf htw hlay hone ((wiringRelT_iff Q lay hlay z).mp h) hrd
abbrev selBitsT:ℕ:=4
abbrev phiVarsT:ℕ:=selBitsT + xVars + yVars
def EntT.idx (e:EntT):ℕ:=e.o + 16 * (e.x + 2 ^ xVars * e.y)
def eqWT:List FE2→ℕ→FE2
  | [],_ => 1
  | r :: rs,x => (if x % 2=1 then r else 1 + r) * eqWT rs (x / 2)
def PhiQFT (Q:Program) (lay:Lay) (pt:List FE2):FE2 :=
  (entsT Q lay).foldr (fun e acc ↦ e.c * eqWT pt e.idx + acc) 0
def ofE2 (a:E2):FE2:=⟨FK.ofBF64 a.re,FK.ofBF64 a.im⟩
def PhiQT (Q:Program) (lay:Lay) (pt:List E2):E2:=FE2.toE2 (PhiQFT Q lay (pt.map ofE2))
def matMleFT (Q:Program) (lay:Lay) (o:ℕ) (rxy:List FE2):FE2 :=
  ((entsT Q lay).filter fun e ↦ e.o == o).foldr (fun e acc ↦ e.c * eqWT rxy (e.x + 2 ^ xVars * e.y) + acc) 0
def matMleT (Q:Program) (lay:Lay) (o:ℕ) (rxy:List E2):E2 :=
  FE2.toE2 (matMleFT Q lay o (rxy.map ofE2))
def PhiPieceFT (Q:Program) (lay:Lay) (s j:ℕ) (pt:List FE2):FE2 :=
  ((entsX Q lay).filter fun e ↦ e.o / 4 == s).foldr
    (fun e acc ↦ FE2.ofK (feCoord e.c j) * eqWT pt (e.o % 4 + 4 * (e.x + 2 ^ xVars * e.y)) + acc) 0
def selJT (j:ℕ) (p₂ p₃:FE2):FE2 :=
  match j with
  | 0 => (1 + p₂) * (1 + p₃)
  | 1 => p₂ * (1 + p₃)
  | _ => (1 + p₂) * p₃
def PhiQCT (ev:ℕ→ℕ→List FE2→FE2) (pt:List FE2):FE2 :=
  let p':=pt.take 2 ++ pt.drop 4
  ((List.range 2).map fun s ↦ ((List.range 3).map fun j ↦
    xPowT s * selJT j (pt.getD 2 0) (pt.getD 3 0) * ev s j p').sum).sum
theorem PhiQCT_eq (Q:Program) (lay:Lay) (hlay:lay.Ok Q) (ev:ℕ→ℕ→List FE2→FE2)
    (hev : ∀ s j pt,s < 2→j < 3→pt.length=phiVars→ev s j pt=PhiPieceFT Q lay s j pt)
    (pt:List FE2) (hpt:pt.length=phiVarsT) :
    PhiQCT ev pt=PhiQFT Q lay pt:=by
  have hSplit : ∀ (p0 p1 p2 p3:FE2) (rest:List FE2) (m j R:ℕ),m < 4→j < 3 →
      eqWT (p0 :: p1 :: p2 :: p3 :: rest) (m + 4 * j + 16 * R) =
        selJT j p2 p3 * eqWT (p0 :: p1 :: rest) (m + 4 * R):=by
    intro p0 p1 p2 p3 rest m j R hm hj
    have hstep : ∀ (r:FE2) (rs:List FE2) (b x:ℕ),b < 2 →
        eqWT (r :: rs) (b + 2 * x)=(if b=1 then r else 1 + r) * eqWT rs x:=by
      intro r rs b x hb
      rw [eqWT,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hb,Nat.add_mul_div_left _ _ two_pos,
        Nat.div_eq_of_lt hb,Nat.zero_add]
    have hm2:m % 2 < 2:=Nat.mod_lt _ two_pos
    have hj2:j % 2 < 2:=Nat.mod_lt _ two_pos
    have hmd:m / 2 < 2:=by omega
    have hjd:j / 2 < 2:=by omega
    rw [show m + 4 * j + 16 * R=m % 2 + 2 * (m / 2 + 2 * (j % 2 + 2 * (j / 2 + 2 * R))) by omega,
      show m + 4 * R=m % 2 + 2 * (m / 2 + 2 * R) by omega,
      hstep p0 (p1 :: p2 :: p3 :: rest) _ _ hm2,hstep p1 (p2 :: p3 :: rest) _ _ hmd,
      hstep p2 (p3 :: rest) _ _ hj2,hstep p3 rest _ _ hjd,hstep p0 (p1 :: rest) _ _ hm2,hstep p1 rest _ _ hmd]
    generalize (if m % 2=1 then p0 else 1 + p0)=A
    generalize (if m / 2=1 then p1 else 1 + p1)=B
    generalize eqWT rest R=E
    interval_cases j <;> simp only [selJT,Nat.reduceMod,Nat.reduceDiv,Nat.reduceEqDiff,↓reduceIte] <;> ring
  have hEnt : ∀ (e:Ent) (p0 p1 p2 p3:FE2) (rest:List FE2),
      ((splitEnt e).map fun e' ↦ e'.c * eqWT (p0 :: p1 :: p2 :: p3 :: rest) e'.idx).sum =
        xPowT (e.o / 4) *
          (selJT 0 p2 p3 * (FE2.ofK (feCoord e.c 0) *
              eqWT (p0 :: p1 :: rest) (e.o % 4 + 4 * (e.x + 2 ^ xVars * e.y))) +
            selJT 1 p2 p3 * (FE2.ofK (feCoord e.c 1) *
              eqWT (p0 :: p1 :: rest) (e.o % 4 + 4 * (e.x + 2 ^ xVars * e.y))) +
            selJT 2 p2 p3 * (FE2.ofK (feCoord e.c 2) *
              eqWT (p0 :: p1 :: rest) (e.o % 4 + 4 * (e.x + 2 ^ xVars * e.y)))):=by
    intro e p0 p1 p2 p3 rest
    unfold splitEnt
    rw [tw_sum_filterMap_ne _ _ _ _ (fun j' hj' ↦ by simp only [hj',show FE2.ofK 0=0 from rfl,zero_mul])]
    rw [show List.range 3=[0,1,2] from rfl]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,EntT.idx]
    have hm:e.o % 4 < 4:=Nat.mod_lt _ (by decide)
    rw [hSplit p0 p1 p2 p3 rest (e.o % 4) 0 (e.x + 2 ^ xVars * e.y) hm (by decide),
      hSplit p0 p1 p2 p3 rest (e.o % 4) 1 (e.x + 2 ^ xVars * e.y) hm (by decide),
      hSplit p0 p1 p2 p3 rest (e.o % 4) 2 (e.x + 2 ^ xVars * e.y) hm (by decide)]
    ring
  obtain ⟨p0,p1,p2,p3,rest,rfl⟩ : ∃ p0 p1 p2 p3 rest,pt=p0 :: p1 :: p2 :: p3 :: rest:=by
    match pt,hpt with
    | p0 :: p1 :: p2 :: p3 :: rest,_ => exact ⟨p0,p1,p2,p3,rest,rfl⟩
  have hrest:(p0 :: p1 :: rest).length=phiVars:=by
    simp only [List.length_cons,phiVarsT,phiVars,selBitsT] at hpt ⊢; omega
  unfold PhiQCT
  simp only [List.getD_cons_succ,List.getD_cons_zero,List.take_succ_cons,List.take_zero,
    List.drop_succ_cons,List.drop_zero,List.cons_append,List.nil_append]
  rw [show List.range 2=[0,1] from rfl,show List.range 3=[0,1,2] from rfl]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  rw [hev 0 0 (p0 :: p1 :: rest) (by decide) (by decide) hrest,hev 0 1 (p0 :: p1 :: rest) (by decide) (by decide) hrest,
    hev 0 2 (p0 :: p1 :: rest) (by decide) (by decide) hrest,hev 1 0 (p0 :: p1 :: rest) (by decide) (by decide) hrest,
    hev 1 1 (p0 :: p1 :: rest) (by decide) (by decide) hrest,hev 1 2 (p0 :: p1 :: rest) (by decide) (by decide) hrest]
  unfold PhiPieceFT PhiQFT entsT
  simp only [tw_foldr_sum,tw_sum_filter_map,tw_sum_flatMap,← List.sum_map_mul_left,← List.sum_map_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  rw [hEnt]
  have hs:e.o / 4=0∨e.o / 4=1:=by have:=tw_entsX_o Q lay hlay e he; omega
  rcases hs with h | h <;> simp only [h] <;> norm_num [xPowT] <;> ring
theorem PhiQT_eq_fast (Q:Program) (lay:Lay) (hlay:lay.Ok Q) (ev:ℕ→ℕ→List FE2→FE2)
    (hev : ∀ s j pt,s < 2→j < 3→pt.length=phiVars→ev s j pt=PhiPieceFT Q lay s j pt)
    (pt:List E2) (hpt:pt.length=phiVarsT) :
    PhiQT Q lay pt=FE2.toE2 (PhiQCT ev (pt.map ofE2)):=by
  rw [PhiQT,PhiQCT_eq Q lay hlay ev hev _ (by rw [List.length_map,hpt])]
end Lvm.Typed
end
