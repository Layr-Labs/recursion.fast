import PublicInput76
section
namespace Packed674.Machine.PublicPolyLog
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced Lvm6.CombinedCert
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7000
def ticketWord : Nat := (Packed674.Columns14.PublicInput.highOffset 2 + 1024) / 8 + 5
def checkLength : XIR :=
  .seq (.input 210 209) (.blk [.const 212 (toWord 1648), .op .xor 212 210 212])
def lane (i : Nat) : XIR :=
  .seq (.blk [.const 210 (toWord (207+i)), .op .add 210 209 210])
    (.seq (.input 210 210) (.seq (readAt 211 (ticketWord+i))
      (.blk [.op .xor 210 210 211, .op .or 212 212 210])))
def check : Nat → XIR
  | 0 => checkLength
  | n+1 => .seq (check n) (lane n)
def saveAddr : XIR :=
  .ite 212 (.blk []) (.blk [.const 221 (toWord 5), .op .add 221 209 221])
def visit : XIR := .seq (check 4) saveAddr
theorem visit_static : WF visit ∧ Lo visit ∧ NoLoopT visit ∧
    ¬ Writes visit 207 ∧ ¬ Writes visit 209 ∧ hasOut visit = false ∧
    sizeIR visit = 67 ∧ ∀ t, cost visit t = 66 := by
  simp [visit,check,checkLength,lane,saveAddr,readAt,WF,Lo,NoLoopT,Writes,hasOut,
    sizeIR,cost,blkSteps,Prim.dst,regs,rA]
def pass (I : Array Word) (p n : Nat) : Prop :=
  I.getD (toWord p).toNat 0 = toWord 1648 ∧
  ∀ i < n, I.getD (toWord (p+(207+i))).toNat 0 = I.getD (ticketWord+i) 0
theorem check_static (n : Nat) : WF (check n) ∧
    ¬ Writes (check n) 209 ∧ ¬ Writes (check n) 221 := by
  induction n with
  | zero => simp [check,checkLength,WF,Writes,Prim.dst]
  | succ n ih =>
    simp [check,lane,readAt,WF,Writes,Prim.dst,rA,ih.1,ih.2.1,ih.2.2]
theorem lane_sem (I : Array Word) (s : St) (hs : regs ≤ s.M.size)
    {p : Nat} (hp : rd s.M 209 = toWord p) {i : Nat} (hi : i < 4) :
    rd (semXIR I (lane i) s).M 212 = 0 ↔ rd s.M 212 = 0 ∧
      I.getD (toWord (p+(207+i))).toNat 0 = I.getD (ticketWord+i) 0 := by
  let a : List Prim := [.const 210 (toWord (207+i)), .op .add 210 209 210]
  let u := semXIR I (.blk a) s
  let v := semXIR I (.input 210 210) u
  have hu : regs ≤ u.M.size := by unfold u; rw [size_sem]; exact hs
  have hv : regs ≤ v.M.size := by unfold v; rw [size_sem]; exact hu
  have hv' : rd v.M = upd (rd u.M) 210 (I.getD (rd u.M 210).toNat 0) := by
    change rd (Prim.run u.M (.const 210 (I.getD (rd u.M 210).toNat 0))) = _
    exact rd_run_kcStep u.M (.const 210 (I.getD (rd u.M 210).toNat 0)) (by simp [Prim.dst]; unfold regs at hu; omega)
  have ha : ticketWord+i < 2^64 := by
    have : ticketWord = 1794 := by decide
    omega
  obtain ⟨e,_,z⟩ := kc_readAt I v hv (d := 211) (by decide) ha
  rw [lane,semXIR_seq,semXIR_seq,semXIR_seq,kc_blk_rd (by simp [Prim.dst]) I _ z,e,hv']
  unfold u
  rw [kc_blk_rd (by simp [a,Prim.dst]) I s hs]
  simp [a,kcEval,kcStep,upd,rA,XOp.eval,BitVec.or_eq_zero_iff,BitVec.xor_eq_zero_iff,hp,toWord_add]
theorem check_sem (I : Array Word) (s : St) (hs : Inv s.M) {p : Nat}
    (hp : rd s.M 209 = toWord p) {n : Nat} (hn : n ≤ 4) :
    rd (semXIR I (check n) s).M 212 = 0 ↔ pass I p n := by
  induction n with
  | zero =>
    let u := semXIR I (.input 210 209) s
    have hu : regs ≤ u.M.size := by unfold u; rw [size_sem]; exact hs.1
    have he : rd u.M = upd (rd s.M) 210 (I.getD (toWord p).toNat 0) := by
      rw [← hp]
      change rd (Prim.run s.M (.const 210 (I.getD (rd s.M 209).toNat 0))) = _
      exact rd_run_kcStep s.M (.const 210 (I.getD (rd s.M 209).toNat 0)) (by simp [Prim.dst]; exact lt_of_lt_of_le (by decide : 210 < regs) hs.1)
    rw [check,checkLength,semXIR_seq,kc_blk_rd (by simp [Prim.dst]) I _ hu,he]
    simp [pass,kcEval,kcStep,upd,XOp.eval,BitVec.xor_eq_zero_iff]
  | succ i ih =>
    obtain ⟨wf,nw,_⟩ := check_static i
    have e := (frame I _ s wf hs 209 (by decide) nw).trans hp
    rw [check,semXIR_seq,lane_sem I _ (inv_sem I wf hs).1 e hn,ih (by omega)]
    simp only [pass,Nat.forall_lt_succ_right,and_assoc]
theorem visit_sem (I : Array Word) (s : St) (hs : Inv s.M)
    {p : Nat} (hp : rd s.M 209 = toWord p) :
    let t := semXIR I visit s
    (pass I p 4 → rd t.M 221 = toWord (p+5)) ∧ (¬ pass I p 4 → rd t.M 221 = rd s.M 221) := by
  let u := semXIR I (check 4) s
  obtain ⟨wf,nw,nx⟩ := check_static 4
  have e := (frame I _ s wf hs 209 (by decide) nw).trans hp
  have z := (inv_sem I wf hs).1
  have h := check_sem I s hs hp (n := 4) le_rfl
  dsimp only [visit,saveAddr,semXIR_seq]
  rw [semXIR]
  constructor
  · intro ok
    rw [ite_eq_left (h.mpr ok),kc_blk_rd (by simp [Prim.dst]) I _ z]
    simp [kcEval,kcStep,upd,XOp.eval,e,toWord_add]
  · intro no
    rw [ite_eq_right (mt h.mp no)]
    have fr := frame I (check 4) s wf hs 221 (by decide) nx
    have nop (w : St) : semXIR I (.blk []) w = w := rfl
    rw [nop]
    exact fr
end Packed674.Machine.PublicPolyLog
end
section
namespace Packed674.Machine.PublicPolyLog
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced Lvm6.CombinedCert
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7000
def carries (I : Array Word) (d : Digest) : Prop :=
  ∀ i < 4, I.getD (ticketWord+i) 0 = (packBytes d.toList).getD i 0
theorem carries_unique (I : Array Word) {a b : Digest} (ha : carries I a)
    (hb : carries I b) : a = b := by
  apply packBytes_digest_inj
  have hlen (d : Digest) : (packBytes d.toList).length = 4 := by
    rw [packBytes_length,Vector.length_toList]
  apply List.ext_getElem ((hlen a).trans (hlen b).symm)
  intro i h g
  have hi : i < 4 := h.trans_eq (hlen _)
  rw [← List.getD_eq_getElem _ 0,← List.getD_eq_getElem _ 0,← ha _ hi,← hb _ hi]
def pos (π : Proof) (L : Log) (k : Nat) := posL π.size + 1 + entryOff L k
theorem room (c : Digest) (π : Proof) (L : Log) {k : Nat} (hk : k < L.length)
    (ht : (extractorInput c π L).length ≤ 2^64) :
    pos π L k + 5 + (L[k].1.size+7)/8 ≤ 2^64 := by
  have he := tape_entries_end4 c π L (pL := posL π.size) rfl
  have hd : entryOff L (k+1) ≤ entryOff L L.length := by
    rw [entryOff_length]; exact entryOff_le_sum L (k+1)
  rw [entryOff_succ L hk,qWords] at hd
  unfold pos
  omega
theorem check_log (c : Digest) (π : Proof) (L : Log) {k : Nat} (hk : k < L.length)
    (hq : L[k].1.size < 2^64) (ht : (extractorInput c π L).length ≤ 2^64) :
    pass (crTape c π L) (pos π L k) 4 ↔ L[k].1.size = 1648 ∧ carries (crTape c π L) L[k].2 := by
  have bd := room c π L hk ht
  let a := pos π L k
  have eq : (crTape c π L).getD a 0 = toWord L[k].1.size :=
    (getD_toArray _ _).trans (tape_entry4 c π L (pL := posL π.size) rfl hk)
  have word (h : L[k].1.size = 1648) (i : Nat) (hi : i < 4) :
      (crTape c π L).getD (toWord (a+(207+i))).toNat 0 = (packBytes L[k].2.toList).getD i 0 := by
    rw [toNat_toWord (by unfold a; omega),
      show a+(207+i) = posL π.size + 1 + entryOff L k + 1 + (L[k].1.size+7)/8+i by
        unfold a pos; omega,crTape,getD_toArray,tape_answer4 c π L (pL := posL π.size) rfl hk hi]
  rw [pass,toNat_toWord (by omega),eq]
  constructor
  · rintro ⟨hs,h⟩
    have e := congrArg BitVec.toNat hs
    rw [toNat_toWord hq,toNat_toWord (by decide)] at e
    exact ⟨e,fun i hi => (h i hi).symm.trans (word e i hi)⟩
  · rintro ⟨e,h⟩
    exact ⟨congrArg toWord e,fun i hi => (word e i hi).trans (h i hi).symm⟩
def step : XIR := .seq visit (DomainLog.skip 5)
def scan : XIR := .seq DomainLog.start (.loopT 207 206 ⟨0,1,5⟩ step)
theorem step_static : WF step ∧ Lo step ∧ NoLoopT step ∧ ¬ Writes step 207 ∧
    hasOut step = false ∧ sizeIR step = 89 ∧ ∀ t, cost step t = 88 := by
  obtain ⟨hw,hl,hn,hx,ho,hz,hc⟩ := DomainLog.skip_static 5
  obtain ⟨vw,vl,vn,vx,_,vo,vz,vc⟩ := visit_static
  simp [step,WF,Lo,NoLoopT,Writes,hasOut,sizeIR,cost,hw,hl,hn,hx,ho,hz,hc,vw,vl,vn,vx,vo,vz,vc]
theorem scan_static : WF scan ∧ hasOut scan = false ∧
    sizeIR scan = 122 ∧ ∀ t, cost scan t = 31 + (t/5)*91 := by
  obtain ⟨hw,_,_,ho,hz,hc⟩ := DomainLog.start_static
  obtain ⟨vw,_,_,vx,vo,vz,vc⟩ := step_static
  simp [scan,WF,hasOut,sizeIR,cost,Aff.eval,regs,cTmp,hw,ho,hz,hc,vw,vx,vo,vz,vc]
  omega
theorem safe : SafeStage scan := by
  refine ⟨scan_static.1,?_⟩
  intro c π L s hp _ ht hs _
  obtain ⟨hc,hl⟩ := DomainLog.count_sem c π L s hs (lt_of_le_of_lt hp (by unfold outCap; decide)) ht
  rw [scan,BoundsOk,BoundsOk]
  exact ⟨boundsOk_of_noLoopT' DomainLog.start_static.2.2.1 s,
    by simpa [Aff.eval] using le_trans (le_of_eq hc) hl,
    fun _ _ => boundsOk_of_noLoopT' step_static.2.2.1 _⟩
theorem step_sem (c : Digest) (π : Proof) (L : Log) {k : Nat} (hk : k < L.length)
    (hq : L[k].1.size < 2^64) (ht : (extractorInput c π L).length ≤ 2^64)
    (s : St) (hs : Inv s.M) (hp : rd s.M 209 = toWord (pos π L k)) :
    let t := semXIR (crTape c π L) step s
    rd t.M 209 = toWord (pos π L (k+1)) ∧
    (pass (crTape c π L) (pos π L k) 4 → rd t.M 221 = toWord (pos π L k + 5)) ∧
    (¬ pass (crTape c π L) (pos π L k) 4 → rd t.M 221 = rd s.M 221) := by
  let I := crTape c π L
  let v := semXIR I visit s
  have hv : Inv v.M := inv_sem I visit_static.1 hs
  have hp' := (frame I _ s visit_static.1 hs 209 (by decide) visit_static.2.2.2.2.1).trans hp
  have hx : ¬ Writes (DomainLog.skip 5) 221 := by
    simp [DomainLog.skip,DomainLog.bump,ceil8Ps,rKc,rT2,Writes,Prim.dst]
  have bd := room c π L hk ht
  have hq' : I.getD (pos π L k) 0 = toWord L[k].1.size :=
    (getD_toArray _ _).trans (tape_entry4 c π L (pL := posL π.size) rfl hk)
  dsimp only [step,semXIR_seq]
  constructor
  · rw [DomainLog.skip_sem I v hv 5 hp' (by omega) hq' hq,pos,pos,entryOff_succ L hk,qWords]
    exact congrArg toWord (by omega)
  · rw [frame I _ v (DomainLog.skip_static 5).1 hv 221 (by decide) hx]
    exact visit_sem I s hs hp
end Packed674.Machine.PublicPolyLog
end
section
namespace Packed674.Machine.PublicPolyLog
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced Lvm6.CombinedCert
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7000
def occurs (c : Digest) (π : Proof) (L : Log) (j : Fin L.length) : Prop :=
  ∀ (k : Nat), k < L.length → (pass (crTape c π L) (pos π L k) 4 ↔ k = j.val)
theorem occurs_of_unique (c : Digest) (π : Proof) (L : Log) (j : Fin L.length)
    (hq : ∀ e ∈ L, e.1.size < 2^64) (ht : (extractorInput c π L).length ≤ 2^64)
    (len : L[j.val].1.size = 1648) (tag : carries (crTape c π L) L[j.val].2)
    (nd : (L.map Prod.snd).Nodup) : occurs c π L j := by
  intro k hk
  rw [check_log c π L hk (hq _ (List.getElem_mem hk)) ht]
  constructor
  · rintro ⟨_,hit⟩
    have eq := carries_unique _ hit tag
    have h := List.nodup_iff_injective_get.mp nd
    let i : Fin (L.map Prod.snd).length := ⟨k,by simpa using hk⟩
    let a : Fin (L.map Prod.snd).length := ⟨j.val,by simp⟩
    exact congrArg Fin.val (h (a₁ := i) (a₂ := a) (by simpa [i,a] using eq))
  · rintro rfl
    exact ⟨len,tag⟩
theorem prefix_sem (c : Digest) (π : Proof) (L : Log)
    (hq : ∀ e ∈ L, e.1.size < 2^64) (ht : (extractorInput c π L).length ≤ 2^64)
    (s : St) (hs : Inv s.M) (hp : rd s.M 209 = toWord (posL π.size + 1))
    (j : Fin L.length) (ho : occurs c π L j) (k : Nat) (hk : k ≤ L.length) :
    let t := iterL (semXIR (crTape c π L) step) 207 k s
    rd t.M 209 = toWord (pos π L k) ∧
    (j.val < k → rd t.M 221 = toWord (pos π L j.val + 5)) := by
  let I := crTape c π L
  induction k with
  | zero => simpa [iterL,pos,entryOff] using hp
  | succ k ih =>
    let t := iterL (semXIR I step) 207 k s
    have hi : Inv t.M := iterL_inv (by decide)
      (fun _ h => inv_sem I step_static.1 h) k s hs
    obtain ⟨hc,hr⟩ := ih (by omega)
    have hlt : k < L.length := hk
    obtain ⟨hc',yes,no⟩ := step_sem c π L hlt (hq _ (List.getElem_mem hlt)) ht t hi hc
    dsimp only
    rw [iterL_succ',rd_decS (by decide),rd_decS (by decide)]
    refine ⟨hc',fun hj => ?_⟩
    by_cases eq : k = j.val
    · exact (yes ((ho k hlt).mpr eq)).trans (by rw [eq])
    · exact (no (mt (ho k hlt).mp eq)).trans (hr (by omega))
def enter (u : St) : St := ⟨entryT 207 206 u.M,u.o⟩
private theorem run_loop (I : Array Word) (s : St) (a b : XIR) (n : Nat)
    (h : (rd (entryT 207 206 (semXIR I a s).M) 207).toNat = n) :
    semXIR I (.seq a (.loopT 207 206 ⟨0,1,5⟩ b)) s =
    iterL (semXIR I b) 207 n (enter (semXIR I a s)) := by
  subst n
  rfl
attribute [local irreducible] step DomainLog.start
set_option maxHeartbeats 400000 in
theorem scan_sem (c : Digest) (π : Proof) (L : Log)
    (hq : ∀ e ∈ L, e.1.size < 2^64) (ht : (extractorInput c π L).length ≤ 2^64)
    (hp : π.size < 2^64) (s : St) (hs : Inv s.M) (j : Fin L.length) (ho : occurs c π L j) :
    let t := semXIR (crTape c π L) scan s
    Inv t.M ∧ rd t.M 221 = toWord (pos π L j.val + 5) ∧
    ∀ z, regs ≤ z → rd t.M z = rd s.M z := by
  let I := crTape c π L
  let v := semXIR I DomainLog.start s
  let w := enter v
  have hv : Inv v.M := inv_sem I DomainLog.start_static.1 hs
  have hw : Inv w.M := inv_of_frame hv (size_entryT 207 206 v.M) (fun i hi => entryT_frame (c := 207) (n := 206) v.M (by omega))
  have hc : rd w.M 209 = toWord (posL π.size + 1) :=
    (entryT_frame (n := 206) v.M (by decide : 207 ≠ 209)).trans (DomainLog.start_sem c π L s hs hp ht).1
  have n := (DomainLog.count_sem c π L s hs hp ht).1
  dsimp only
  refine ⟨inv_sem I scan_static.1 hs,?_⟩
  rw [scan,run_loop I s DomainLog.start step L.length n]
  refine ⟨(prefix_sem c π L hq ht w hw hc j ho L.length le_rfl).2 j.isLt,?_⟩
  intro z hz
  have low : z ≠ 207 := by unfold regs at hz; omega
  have e := iterL_frame (f := semXIR I step) (by decide : 4 ≤ 207) low (fun _ h => inv_sem I step_static.1 h)
    (fun x _ => hframe I step x step_static.2.1 z hz) L.length w hw
  exact e.trans ((entryT_frame (n := 206) v.M low.symm).trans
    (hframe I DomainLog.start s DomainLog.start_static.2.1 z hz))
end Packed674.Machine.PublicPolyLog
end
