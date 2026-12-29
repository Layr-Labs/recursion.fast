import LogCost
import ProjectedSwitchCut
import LogMap
import LogIter

-- LogCanonical.lean
section
namespace ProjectedRow.LogTree.Depth
open RecursionFast Lvm.X
open Lvm6.ProjectedLedger (Stage)
open Lvm6.ProjectedShort (Loc named named_unique named_mem)
open Lvm6.ProjectedParser (height level)
open ProjectedTranscript (Bad)
open scoped Classical
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 900000
def location (a:Stage) (d j:ℕ):Location:=⟨level a,d,j⟩
def chosen (b:Snapshot) (a:Stage):Digest:=b.root.value (location a 0 0)
theorem location_valid (a:Stage) {d j:ℕ} (hd:d≤height a) (hj:j < 2^d) :
    (location a d j).Valid:=by
  refine ⟨by cases a <;> simp [location,Lvm6.ProjectedParser.level],?_,hj⟩
  cases a <;> exact hd
theorem loc_header (a:Stage) (d j:ℕ) :
    (location a d j).header=(Loc.mk a d j).hdr:=by cases a <;> rfl
theorem loc_width (a:Stage) (d j:ℕ) :
    labelWidth (location a d j)=(Loc.mk a d j).b:=by cases a <;> rfl
theorem ok_iff (q:ByteArray) :
    ok q↔ProjectedTranscript.select q = .leaf∨ProjectedTranscript.select q = .node:=by
  unfold ProjectedTranscript.select ok
  unfold Lvm.FS.qb
  by_cases h:q.size % 8=1
  · rw [ite_eq_left h]
    dsimp only
    split_ifs <;> simp <;> grind
  rw [ite_eq_right h]
  split_ifs <;> simp <;> omega
theorem parse_iff (q:ByteArray) (a:Stage) (d j:ℕ) :
    parse q=some (location a d j)↔Lvm6.ProjectedShort.parse q=some ⟨a,d,j⟩:=by
  rw [Lvm6.ProjectedShort.parse_iff]
  constructor
  · intro h
    have hv:=parsed h
    have hp:=parse_data h
    refine ⟨⟨?_,hv.2.2⟩,(ok_iff q).mp hp.2,?_⟩
    · cases a <;> exact hv.2.1
    rw [← loc_header]
    exact hp.1
  rintro ⟨hv,hn,he⟩
  exact Zone.parse_complete (location_valid a hv.1 hv.2) (he.trans (loc_header a d j).symm)
    ((ok_iff q).mpr hn)
theorem find_min (P:Log) (p:Merkle.Entry→Bool) {e:Merkle.Entry}
    (h:P.find? p=some e) :
    e∈P∧p e ∧ ∀ f∈P,p f→P.idxOf e≤P.idxOf f:=by
  induction P with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.find?_cons] at h
    by_cases hx:p x
    · rw [hx] at h
      have he:=Option.some.inj h
      subst e
      exact ⟨List.mem_cons_self,hx,fun _ _ _ => by simp⟩
    rw [Bool.eq_false_iff.mpr hx] at h
    obtain ⟨he,ha,hk⟩:=ih h
    refine ⟨List.mem_cons_of_mem _ he,ha,?_⟩
    intro f hf hp
    have nx:x≠e:=by intro hc;exact hx (hc.symm ▸ ha)
    have nf:x≠f:=by intro hc;exact hx (hc.symm ▸ hp)
    simpa [List.idxOf_cons,nx,nf] using hk f ((List.mem_cons.mp hf).resolve_left nf.symm) hp
theorem find_of_min (P:Log) (p:Merkle.Entry→Bool) {e:Merkle.Entry}
    (he:e∈P) (ha:p e) (hk : ∀ f∈P,p f→P.idxOf e≤P.idxOf f) :
    P.find? p=some e:=by
  cases h:P.find? p with
  | none => exact (List.find?_eq_none.mp h _ he ha).elim
  | some f =>
    obtain ⟨hf,hf',hl⟩:=find_min _ _ h
    exact congrArg some (Lvm6.ProjectedShort.idx_inj hf he (le_antisymm (hl e he ha) (hk f hf hf')))
def rootValid (b:Snapshot) (a:Stage) :=
  ∀ e∈b.log,e.2=chosen b a→parse e.1=some (location a 0 0)
theorem prior_empty (b:Snapshot) (m:Nat) (z:Location) (h:m≤z.depth) :
    scan b m z=none:=by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [scan,pass,elsewhere _ (by omega:z.depth≠m)]
    exact ih (by omega)
theorem prior_fixed (b:Snapshot) (m:Nat) (z:Location) (h:z.depth < m) :
    scan b m z=scan b (z.depth+1) z:=by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases he:m=z.depth
    · rw [he]
    rw [scan,pass,elsewhere _ (Ne.symm he)]
    exact ih (by omega)
theorem chosen_scan (b:Snapshot) (a:Stage) (d j:Nat) :
    scan b (d+1) (location a d j)=b.log.find? (fun e => decide
      (parse e.1=some (location a d j) ∧
      accepts b.root (location a d j) (scan b d (location a d j).parent) e)):=by
  exact first (z:=location a d j) b.log rfl (prior_empty b d _ le_rfl)
end
end ProjectedRow.LogTree.Depth
end

-- LogNames.lean
section
namespace ProjectedRow.LogTree.Depth
open RecursionFast Lvm.X
open Lvm6.ProjectedLedger (Stage)
open Lvm6.ProjectedShort (Loc named named_unique named_mem)
open Lvm6.ProjectedParser (height)
open ProjectedTranscript (Bad)
open scoped Classical
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 900000
variable {b:Snapshot} {a:Stage} {d j:ℕ} {e:Merkle.Entry}
private theorem accepts_root (a:Stage) (b:Snapshot) (p:Option Merkle.Entry)
    (e:Merkle.Entry):accepts b.root (location a 0 0) p e↔e.2=chosen b a:=by
  simp only [accepts,show (location a 0 0).depth=0 by rfl,ite_true,decide_eq_true_eq];rfl
private theorem accepts_child (a:Stage) (d j:Nat) (b:Snapshot) (p e:Merkle.Entry) :
    accepts b.root (location a (d+1) j) (some p) e ↔
    Lvm6.ProjectedParser.trim (Loc.mk a (d+1) j).b e.2=Lvm6.ProjectedShort.child j p ∧
      b.log.idxOf e < b.log.idxOf p:=by
  rw [accepts,ite_eq_right (show (location a (d+1) j).depth≠0 by exact Nat.succ_ne_zero d)]
  simp only [loc_width,decide_eq_true_eq];rfl
theorem named_iff (hb : ¬Bad b.log) (hv:rootValid b a) (hj:j < 2^d) :
    scan b (d+1) (location a d j)=some e↔named b.log a (chosen b a) d j e:=by
  induction d generalizing j e with
  | zero =>
    obtain rfl:j=0:=Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)
    rw [chosen_scan]
    constructor
    · intro h
      obtain ⟨hm,hh,_⟩:=find_min _ _ h
      exact ⟨rfl,hm,(accepts_root a b _ _).mp (of_decide_eq_true hh).2⟩
    rintro ⟨_,hm,he⟩
    refine find_of_min _ _ hm (decide_eq_true ⟨hv e hm he,(accepts_root _ _ _ _).mpr he⟩) ?_
    intro f hf hh
    have heq:=named_unique hb (a:=a) (root:=chosen b a) (d:=0) (j:=0) (e:=e) (f:=f)
      ⟨rfl,hm,he⟩ ⟨rfl,hf,(accepts_root _ _ _ _).mp (of_decide_eq_true hh).2⟩
    rw [heq]
  | succ d ih =>
    have hj':j/2 < 2^d:=by rw [Nat.div_lt_iff_lt_mul (by decide:0<2),← pow_succ];exact hj
    rw [chosen_scan]
    have par:(location a (d+1) j).parent=location a d (j/2):=rfl
    rw [par]
    constructor
    · intro h
      obtain ⟨hm,hh,hmin⟩:=find_min _ _ h
      obtain ⟨hp,ha⟩:=of_decide_eq_true hh
      cases hc:scan b (d+1) (location a d (j/2)) with
      | none =>
        rw [hc,accepts,ite_eq_right (show (location a (d+1) j).depth≠0 by exact Nat.succ_ne_zero d)] at ha
        contradiction
      | some p =>
        rw [hc,accepts_child] at ha
        refine ⟨p,(ih hj').mp hc,hm,(parse_iff ..).mp hp,ha.1,ha.2,?_⟩
        intro f hf hpf htf
        by_cases hl:b.log.idxOf f < b.log.idxOf p
        · apply hmin f hf
          rw [hc]
          exact decide_eq_true ⟨(parse_iff ..).mpr hpf,(accepts_child ..).mpr ⟨htf,hl⟩⟩
        exact ha.2.le.trans (le_of_not_gt hl)
    rintro ⟨p,hp,hm,he,ht,hl,hk⟩
    rw [(ih hj').mpr hp]
    refine find_of_min _ _ hm (decide_eq_true
      ⟨(parse_iff ..).mpr he,(accepts_child ..).mpr ⟨ht,hl⟩⟩) ?_
    intro f hf hh
    obtain ⟨hpf,hcf⟩:=of_decide_eq_true hh
    exact hk f hf ((parse_iff ..).mp hpf) ((accepts_child ..).mp hcf).1
theorem named_cell (hb : ¬Bad b.log) (hv:rootValid b a) (hj:j < 2^(height a)) :
    scan b 23 (location a (height a) j)=some e ↔
      named b.log a (chosen b a) (height a) j e:=by
  rw [prior_fixed b 23 _ (show (location a (height a) j).depth < 23 by
    cases a <;> simp [location,height])]
  exact named_iff hb hv hj
theorem body_eq (hb : ¬Bad b.log) (hv:rootValid b a) (hj:j < 2^(height a)) :
    Lvm6.ProjectedSwitch.namedBody a b.log (chosen b a) j =
    (scan b 23 (location a (height a) j)).map
      (fun e => Lvm6.ProjectedSwitch.bodyOf a e.1):=by
  unfold Lvm6.ProjectedSwitch.namedBody
  split
  · rename_i he
    rw [(named_cell hb hv hj).mpr (Classical.choose_spec he)]
    rfl
  · rename_i he
    cases hs:scan b 23 (location a (height a) j) with
    | none => rfl
    | some e => exact (he ⟨e,(named_cell hb hv hj).mp hs⟩).elim
end
end ProjectedRow.LogTree.Depth
end

-- LogKeyWords.lean
section
namespace ProjectedRow.LogTree.Keys
open RecursionFast Lvm.X Depth
open Lvm6.ProjectedParser (setupKey)
open Lvm6.ProjectedLedger (Stage)
open ProjectedRow.Delivery (bigMap midMap)
set_option maxHeartbeats 650000
set_option maxRecDepth 7400
inductive Tag where
| outer (u:Fin 3)
| middle
deriving DecidableEq
namespace Tag
def value:Tag→ℕ
  | .outer u => 0x3153525100000000 + u.val
  | .middle => 0x7273700010001408
def rows:Tag→ℕ
  | .outer _ => 2^22
  | .middle => 2^21
def key (t:Tag) (i:ℕ) :=
  Lvm.FS.toQ (enc64 t.value ++ enc64 i ++ [0x43])
theorem outer_key (i:ℕ) (u:Fin 3):(outer u).key i=setupKey .outer i u.val:=rfl
theorem middle_key (i:ℕ):middle.key i=setupKey .middle i 0:=rfl
theorem value_lt (t:Tag):t.value < 2^64:=by cases t <;> simp [value];omega
theorem rows_le (t:Tag):t.rows≤2^22:=by cases t <;> simp [rows]
theorem key_size (t:Tag) (i:ℕ):(t.key i).size=17:=by simp [key]
theorem key_packed (t:Tag) (i:ℕ) (hi:i < 2^64) :
    packBytes (t.key i).data.toList=[toWord t.value,toWord i,67]:=by
  simp only [key,Lvm.FS.toQ,List.toList_toArray,List.append_assoc]
  rw [packBytes_append8 _ (enc64_length _),packBytes_append8 _ (enc64_length _),
    ofLE_enc64,ofLE_enc64,Nat.mod_eq_of_lt t.value_lt,Nat.mod_eq_of_lt hi]
  rfl
theorem bytes_det {a b:ByteArray} (hs:a.size=17) (ht:b.size=17)
    (he : ∀ j < 3,(packBytes a.data.toList).getD j 0=(packBytes b.data.toList).getD j 0) :
    a=b:=by
  have hv (l:List UInt8) (j:ℕ) :
      ((packBytes l).getD j 0).toNat=ofLE ((l.drop (8*j)).take 8):=by
    rw [Depth.cr_pk_getD',toNat_toWord]
    exact (ofLE_lt _).trans_le (Nat.pow_le_pow_right (by decide) (by simp):_≤256^8)
  suffices h:a.data.toList=b.data.toList by
    have ht:=congrArg Lvm.FS.toQ h
    exact (Lvm.FS.toQ_qb a).symm.trans (ht.trans (Lvm.FS.toQ_qb b))
  apply List.ext_getElem
  · rw [cr_size_toList,cr_size_toList,hs,ht]
  intro i hi hi'
  rw [cr_size_toList,hs] at hi
  have e:=congrArg BitVec.toNat (he (i/8) (by omega))
  rw [hv,hv] at e
  have hx:=ofLE_div_mod ((a.data.toList.drop (8*(i/8))).take 8) (i%8)
  rw [e,ofLE_div_mod] at hx
  have hz (l:List UInt8) :
      ((l.drop (8*(i/8))).take 8).getD (i%8) 0=l.getD i 0:=by
    simp only [List.getD_eq_getElem?_getD,List.getElem?_take,List.getElem?_drop,
      ite_eq_left (show i%8 < 8 by omega),show 8*(i/8)+i%8=i by omega]
  rw [hz,hz] at hx
  have ha:i < a.data.toList.length:=by rw [cr_size_toList,hs];exact hi
  apply UInt8.toNat_inj.mp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ha,List.getElem?_eq_getElem hi',Option.getD_some] using hx.symm
def mark:Tag→Nat→ℕ
  | .outer u,i => 2^30+3*i+u.val
  | .middle,i => 2^30+2^26+i
def digest:Tag→ℕ→ℕ→ℕ
  | .outer u,i,j => bigMap.b+i*12+(u.val*4+j)
  | .middle,i,j => midMap.b+i*4+j
def cell (t:Tag) (w:Fin 5) (i:ℕ):=if w.val=0 then t.mark i else t.digest i (w.val-1)
theorem safe (t:Tag) (w:Fin 5) (i:ℕ) (h:i < t.rows) :
    2^27≤t.cell w i∧t.cell w i < 2^31:=by
  cases t <;> simp only [cell,mark,digest,bigMap,midMap,Delivery.defaultMap,rows] at * <;>
    split <;> omega
theorem different {t u:Tag} {w v:Fin 5} {i j:ℕ}
    (hi:i < t.rows) (hj:j < u.rows) (he:t.cell w i=u.cell v j) :
    t=u∧w=v∧i=j:=by
  have packed {a b c d k : ℕ} (hb : b < k) (hd : d < k)
      (e : a*k+b=c*k+d) : a=c ∧ b=d := by
    have em := congrArg (· % k) e
    simp only [Nat.add_mod,Nat.mul_mod_left,Nat.mod_eq_of_lt hb,
      Nat.mod_eq_of_lt hd,Nat.zero_add] at em
    subst d
    exact ⟨Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_of_lt hb) (Nat.add_right_cancel e),rfl⟩
  have apart (x y:Tag) (r s:ℕ) (z:Fin 5) (hs:s < y.rows) :
      x.mark r ≠ y.digest s (z.val-1) := by
    have hm:2^30 ≤ x.mark r := by cases x <;> simp only [mark] <;> omega
    apply ne_of_gt
    apply lt_of_lt_of_le _ hm
    cases y <;> simp only [digest,rows,bigMap,midMap,Delivery.defaultMap] at * <;> omega
  unfold cell at he
  split_ifs at he with hw hv hv
  · suffices h:t=u ∧ i=j from ⟨h.1,Fin.ext (hw.trans hv.symm),h.2⟩
    cases t <;> cases u <;> simp only [rows,mark,Tag.outer.injEq,Fin.ext_iff,eq_self,true_and] at * <;> omega
  · exact False.elim (apart t u i j v hj he)
  · exact False.elim (apart u t j i w hi he.symm)
  cases t with
  | outer a =>
    cases u with
    | outer b =>
      simp only [digest] at he
      rw [Nat.add_assoc,Nat.add_assoc bigMap.b] at he
      obtain ⟨r,h⟩:=packed (show a.val*4+(w.val-1) < 12 by omega)
        (show b.val*4+(v.val-1) < 12 by omega) (Nat.add_left_cancel he)
      obtain ⟨e,f⟩:=packed (by omega : w.val-1 < 4) (by omega : v.val-1 < 4) h
      exact ⟨congrArg outer (Fin.ext e),Fin.ext (by omega),r⟩
    | middle => simp only [rows,digest,bigMap,midMap,Delivery.defaultMap] at *; omega
  | middle =>
    cases u with
    | outer b => simp only [rows,digest,bigMap,midMap,Delivery.defaultMap] at *; omega
    | middle =>
      simp only [digest] at he
      rw [Nat.add_assoc,Nat.add_assoc midMap.b] at he
      obtain ⟨r,h⟩:=packed (by omega : w.val-1 < 4) (by omega : v.val-1 < 4) (Nat.add_left_cancel he)
      exact ⟨rfl,Fin.ext (by omega),r⟩
end Tag
end ProjectedRow.LogTree.Keys
end

-- LogKeyGuard.lean
section
namespace ProjectedRow.LogTree.Keys
open RecursionFast Lvm.X Depth
open scoped Classical
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400
def arg (I:Array Word) (a:Word) (i:Nat):=I.getD (a+toWord i).toNat 0
theorem next_zero (a:Word):a + toWord 0=a:=by
  change a + 0#64=a
  rw [BitVec.add_zero]
def matchesKey (t:Tag) (I:Array Word) (a:Word) :=
  arg I a 0=17∧arg I a 1=toWord t.value ∧
  arg I a 2 < toWord t.rows∧arg I a 3=67
def inspect (t:Tag):XIR :=
  .seq (.input 140 rP)
  (.seq (.blk [.const 145 1,.op .add 146 rP 145])
  (.seq (.input 141 146)
  (.seq (.blk [.const 145 2,.op .add 146 rP 145])
  (.seq (.input 142 146)
  (.seq (.blk [.const 145 3,.op .add 146 rP 145])
  (.seq (.input 143 146)
    (.blk [.const 145 17,.op .eq 149 140 145,
           .const 145 (toWord t.value),.op .eq 146 141 145,.op .and 149 149 146,
           .const 145 (toWord t.rows),.op .ltu 146 142 145,.op .and 149 149 146,
           .const 145 67,.op .eq 146 143 145,.op .and 149 149 146])))))))
theorem fixed_inspect (t:Tag):Fixed (inspect t):=by
  constructor
  · simp +decide [inspect,WF,Prim.dst]
  · simp +decide [inspect,Lo,Prim.dst]
  · simp [inspect,NoLoopT]
  · intro i hi
    simp [inspect,Writes,Prim.dst]
    unfold rP rCW at hi
    omega
theorem inspect_raw (t:Tag) (I:Array Word) {s:St} (h:Inv s.M) :
    let u:=semXIR I (inspect t) s
    rd u.M 142=arg I (rd s.M rP) 2 ∧
    (rd u.M 149≠0↔matchesKey t I (rd s.M rP)):=by
  have hm:=h.1
  simp only [inspect,semXIR,runPrims,List.foldl,Prim.run]
  simp (disch:=first | decide | (simp only [size_set,regs,rP] at hm ⊢;omega))
    only [rd_set_self,rd_set_ne,Depth.bit_eq,Depth.bit_lt,bW_and,bit_true,Bool.and_eq_true,decide_eq_true_eq]
  simp only [matchesKey,arg,and_assoc,next_zero]
  exact ⟨rfl,Iff.rfl⟩
variable {x:Digest} {π:Proof} {L:Log} {i:ℕ}
abbrev cursor (π:Proof) (L:Log) (i:ℕ):=toWord (posE4 (pos π) L i)
theorem on_tape (h:RdDom (pos π) x π L) (hi:i < L.length) (hw:L[i].1.size=17)
    (j:ℕ) (hj:j < 3) :
    arg (crTape x π L) (cursor π L i) (j+1)=(packBytes L[i].1.data.toList).getD j 0:=by
  have:=h.posE_lt hi
  rw [arg,cursor,toWord_add,toNat_toWord (by omega),show posE4 (pos π) L i+(j+1)=
    posE4 (pos π) L i+1+j by omega]
  exact cr_tp_q h hi (by omega)
theorem inspect_matches (t:Tag) (h:RdDom (pos π) x π L) (hi:i < L.length) :
    let a:=cursor π L i
    let I:=crTape x π L
    matchesKey t I a ↔ ∃ j,j < t.rows∧L[i].1=t.key j∧arg I a 2=toWord j:=by
  let a:=cursor π L i
  let I:=crTape x π L
  have hlen:arg I a 0=17↔L[i].1.size=17:=by
    have ha:=h.posE_lt hi
    have hx:=h.hq _ (List.getElem_mem hi)
    rw [arg,next_zero,← BitVec.toNat_inj]
    change ((crTape x π L).getD (toWord (posE4 (pos π) L i)).toNat 0).toNat=17↔_
    rw [toNat_toWord (by omega),cr_tp_len h hi,toNat_toWord hx]
  have ht:t.rows < 2^64:=t.rows_le.trans_lt (by decide)
  dsimp only
  constructor
  · rintro ⟨hs,hv,hb,hh⟩
    have hw:=hlen.mp hs
    let j:=(arg I a 2).toNat
    have hj:j < t.rows:=by rw [BitVec.lt_def,toNat_toWord ht] at hb;exact hb
    have he:arg I a 2=toWord j:=by simp [j,toWord]
    refine ⟨j,hj,Tag.bytes_det hw (t.key_size j) ?_,he⟩
    intro l hl
    rw [← on_tape h hi hw l hl,t.key_packed j (hj.trans ht)]
    interval_cases l
    · exact hv
    · exact he
    · exact hh
  rintro ⟨j,hj,he,hw⟩
  have htape (k:Nat) (hk:k < 3) :
      arg I a (k+1)=[toWord t.value,toWord j,67].getD k 0:=by
    unfold I a
    rw [on_tape h hi (by rw [he,t.key_size]) k hk,he,t.key_packed _ (hj.trans ht)]
  exact ⟨hlen.mpr (by rw [he,t.key_size]),htape 0 (by decide),by
    rw [hw,BitVec.lt_def,toNat_toWord (hj.trans ht),toNat_toWord ht]; exact hj,htape 2 (by decide)⟩
end ProjectedRow.LogTree.Keys
end
