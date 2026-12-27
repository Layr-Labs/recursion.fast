import TagInspect

namespace Packed674.Machine.PolyLog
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
    pass (crTape c π L) (pos π L k) 4 ↔ L[k].1.size = 2144 ∧ carries (crTape c π L) L[k].2 := by
  have bd := room c π L hk ht
  let a := pos π L k
  have eq : (crTape c π L).getD a 0 = toWord L[k].1.size :=
    (getD_toArray _ _).trans (tape_entry4 c π L (pL := posL π.size) rfl hk)
  have word (h : L[k].1.size = 2144) (i : Nat) (hi : i < 4) :
      (crTape c π L).getD (toWord (a+(269+i))).toNat 0 = (packBytes L[k].2.toList).getD i 0 := by
    rw [toNat_toWord (by unfold a; omega),
      show a+(269+i) = posL π.size + 1 + entryOff L k + 1 + (L[k].1.size+7)/8+i by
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

end Packed674.Machine.PolyLog
