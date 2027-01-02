import PublicRecover76
namespace Packed674.Columns14.PublicTips
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced Lvm6.CombinedCert
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7000
open Machine
open _root_.Trial.Entry (firstAnswer follow ChainEnds.bytes_size ChainEnds.bytes_exact)
open Machine.PolyLog (room pos)
theorem agree_words {a b : ByteArray} (ha : a.size = 32) (hb : b.size = 32)
    (same : ∀ i < 4, (packBytes a.data.toList).getD i 0 = (packBytes b.data.toList).getD i 0) :
    a = b := by
  let x : Digest := ⟨a.data,ha⟩
  let y : Digest := ⟨b.data,hb⟩
  have he : x = y := by
    apply packBytes_digest_inj
    have hlen (d : Digest) : (packBytes d.toList).length = 4 := by
      rw [packBytes_length,Vector.length_toList]
    apply List.ext_getElem ((hlen x).trans (hlen y).symm)
    intro i h g
    rw [← List.getD_eq_getElem _ 0,← List.getD_eq_getElem _ 0]
    exact same i (h.trans_eq (hlen _))
  exact ByteArray.ext (congrArg Vector.toArray he)
theorem check_log (c : Digest) (π : Proof) (L : Log) {k : Nat} (hk : k < L.length) {q : ByteArray} (len : q.size = 32)
    (hq : L[k].1.size < 2^64) (ht : (extractorInput c π L).length ≤ 2^64) :
    pass (crTape c π L) q (pos π L k) 4 ↔ L[k].1 = q := by
  have bd := room c π L hk ht
  let a := pos π L k
  have eq : (crTape c π L).getD a 0 = toWord L[k].1.size :=
    (getD_toArray _ _).trans (tape_entry4 c π L (pL := posL π.size) rfl hk)
  have word (h : L[k].1.size = 32) (i : Nat) (hi : i < 4) :
      (crTape c π L).getD (toWord (a+(1+i))).toNat 0 = (packBytes L[k].1.data.toList).getD i 0 := by
    rw [toNat_toWord (by unfold a; omega),
      show a+(1+i) = posL π.size + 1 + entryOff L k + 1+i by
        unfold a pos; omega,crTape,getD_toArray,tape_query4 c π L (pL := posL π.size) rfl hk (by omega)]
  rw [pass,toNat_toWord (by omega),eq]
  constructor
  · rintro ⟨hs,h⟩
    have e := congrArg BitVec.toNat hs
    rw [toNat_toWord hq,toNat_toWord (by decide)] at e
    exact agree_words e len (fun i hi => (word e i hi).symm.trans (h i hi))
  · intro eq
    refine ⟨congrArg toWord (by rw [eq,len]),fun i hi => ?_⟩
    rw [word (by rw [eq,len]) i hi,eq]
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
    (s : St) (hs : Inv s.M) (hp : rd s.M 209 = toWord (pos π L k))
    {q : ByteArray} (input : hasQuery s.M q) :
    let t := semXIR (crTape c π L) step s
    rd t.M 209 = toWord (pos π L (k+1)) ∧
    (pass (crTape c π L) q (pos π L k) 4 → rd t.M 221 = toWord (pos π L k + 5)) ∧
    (¬ pass (crTape c π L) q (pos π L k) 4 → rd t.M 221 = rd s.M 221) := by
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
    exact visit_sem I s hs hp input
def occurs (c : Digest) (π : Proof) (L : Log) (j : Fin L.length) (q : ByteArray) : Prop :=
  ∀ (k : Nat), k < L.length → (pass (crTape c π L) q (pos π L k) 4 ↔ k = j.val)
theorem occurs_of_unique (c : Digest) (π : Proof) (L : Log) (j : Fin L.length)
    (hq : ∀ e ∈ L, e.1.size < 2^64) (ht : (extractorInput c π L).length ≤ 2^64)
    {q : ByteArray} (len : q.size = 32) (tag : L[j.val].1 = q)
    (nd : (L.map Prod.fst).Nodup) : occurs c π L j q := by
  intro k hk
  rw [check_log c π L hk len (hq _ (List.getElem_mem hk)) ht,← tag]
  constructor
  · intro eq
    have h := List.nodup_iff_injective_get.mp nd
    let i : Fin (L.map Prod.fst).length := ⟨k,by simpa using hk⟩
    let a : Fin (L.map Prod.fst).length := ⟨j.val,by simp⟩
    exact congrArg Fin.val (h (a₁ := i) (a₂ := a) (by simpa [i,a] using eq))
  · rintro rfl; rfl
theorem prefix_sem (c : Digest) (π : Proof) (L : Log)
    (hq : ∀ e ∈ L, e.1.size < 2^64) (ht : (extractorInput c π L).length ≤ 2^64)
    (s : St) (hs : Inv s.M) (hp : rd s.M 209 = toWord (posL π.size + 1))
    (j : Fin L.length) {q : ByteArray} (ho : occurs c π L j q) (input : hasQuery s.M q) (k : Nat) (hk : k ≤ L.length) :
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
    have keep : hasQuery t.M q := by
      intro i hi'
      have low := lowTicket i
      exact (iterL_frame (f := semXIR I step) (by decide : 4 ≤ 207)
        (by unfold regs at low; omega) (fun _ h => inv_sem I step_static.1 h)
        (fun x _ => hframe I step x step_static.2.1 _ low) k s hs).trans (input i hi')
    obtain ⟨hc',yes,no⟩ := step_sem c π L hlt (hq _ (List.getElem_mem hlt)) ht t hi hc keep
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
    (hp : π.size < 2^64) (s : St) (hs : Inv s.M) (j : Fin L.length) {q : ByteArray} (ho : occurs c π L j q) (input : hasQuery s.M q) :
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
  have keep : hasQuery w.M q := by
    intro i hi
    have low := lowTicket i
    exact (entryT_frame (n := 206) v.M (by unfold regs at low; omega : 207 ≠ ticketWord+i)).trans
      ((hframe I DomainLog.start s DomainLog.start_static.2.1 _ low).trans (input i hi))
  refine ⟨(prefix_sem c π L hq ht w hw hc j ho keep L.length le_rfl).2 j.isLt,?_⟩
  intro z hz
  have low : z ≠ 207 := by unfold regs at hz; omega
  have e := iterL_frame (f := semXIR I step) (by decide : 4 ≤ 207) low (fun _ h => inv_sem I step_static.1 h)
    (fun x _ => hframe I step x step_static.2.1 z hz) L.length w hw
  exact e.trans ((entryT_frame (n := 206) v.M low.symm).trans
    (hframe I DomainLog.start s DomainLog.start_static.2.1 z hz))
end Packed674.Columns14.PublicTips
