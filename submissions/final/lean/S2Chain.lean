import S2Prefix
import S2Scan
import S2RowFold
import S2Recover10
import PrivateFront
import PackedBundle0338
import PackedBundle0339

/-! ## S2Chain: 2-layer `S2` tape input staging (`JointInput2L`), tagged terminal polynomial
log scanner (`PolyLog2L`, `354` FE2s = `708` words at `tagOffset - 96 = 12272`), and 248-query
Fiat-Shamir chain replay (`SharedChain2L`, reusing `Dense.denseChainDyn 326` verbatim!). -/
namespace Packed674.S2.JointInput2L
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Multiproof.TruncatedMerkle LeanVM.Parameters Lvm.Nb
open Packed674 Packed674.Machine Packed674.S2
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 550000

def rootOffset2L : Fin 2 → Nat | 0 => 3768 | 1 => 5104
def highOffset2L : Fin 2 → Nat | 0 => 5024 | 1 => 12272
def highCount2L : Fin 2 → Nat | 0 => 5 | 1 => 354
def highBase2L (l : Fin 2) : Nat := 2^33 + 2^30 + 1024 * l.val
def headerAddr2L (k : Fin 2) : Nat := 2^33 + 2^20 + 8 * k.val

def storedRoot2L (k : Fin 2) (M : Mem) : List Word :=
  [rd M (headerAddr2L k + 1), rd M (headerAddr2L k + 2),
   rd M (headerAddr2L k + 3), rd M (headerAddr2L k + 4)]

def readRoot2L (l : Fin 2) : XIR :=
  cpsIR (tapeRange (rootOffset2L l / 8) (headerAddr2L l + 1) 4)

theorem readRoot2L_static (l : Fin 2) (t : Nat) :
    SafeStage (readRoot2L l) ∧ hasOut (readRoot2L l) = false ∧
    sizeIR (readRoot2L l) ≤ 88 ∧ cost (readRoot2L l) t ≤ 88 := by
  refine ⟨⟨wf_cpsIR _, fun _ _ _ s _ _ _ _ _ => boundsOk_of_noLoopT' (noLoopT_cpsIR _) s⟩,
    hasOut_cpsIR _, (sizeIR_cpsIR _).trans ?_, (cost_cpsIR t _).trans ?_⟩ <;>
    simp only [tapeRange, List.length_map, List.length_range] <;> decide

theorem readRoot2L_sem (l : Fin 2) (c : Digest) (u : Packed674.Wire.Cursor) (L : Log)
    (s : St) (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (len : u.k + 32 ≤ u.pi.size) (off : u.k = rootOffset2L l) :
    let t := semXIR (crTape c u.pi L) (readRoot2L l) s
    X.Inv t.M ∧ storedRoot2L l t.M = Multiproof.TruncatedMerkle.lanes (Packed674.Wire.seedRoot u) ∧
      ∀ z, regs ≤ z → (z ≤ headerAddr2L l ∨ headerAddr2L l + 5 ≤ z) → rd t.M z = rd s.M z := by
  obtain ⟨inv, out, frame⟩ := tapeRange_sem (crTape c u.pi L) s hs (rootOffset2L l / 8) (headerAddr2L l + 1)
    4 (by fin_cases l <;> decide) (le_trans (by fin_cases l <;> decide) hz)
    (by fin_cases l <;> decide) (by fin_cases l <;> decide)
  refine ⟨inv, ?_, fun z hz' h => frame z hz' (by omega)⟩
  let t := semXIR (crTape c u.pi L) (readRoot2L l) s
  have get (i : Nat) (hi : i < 4) : rd t.M (headerAddr2L l + 1 + i) =
      (Multiproof.TruncatedMerkle.lanes (Packed674.Wire.seedRoot u)).getD i 0 := by
    refine (out i hi).trans ?_
    rw [seed_digest u len, ← off]
    exact tape_digest (by rw [off]; fin_cases l <;> decide) len le_rfl hi
  have size : (Multiproof.TruncatedMerkle.lanes (Packed674.Wire.seedRoot u)).length = 4 := by
    rw [Multiproof.TruncatedMerkle.lanes, packBytes_length, Vector.length_toList]
  change storedRoot2L l t.M = _
  rw [storedRoot2L, get 0 (by decide), get 1 (by decide), get 2 (by decide), get 3 (by decide)]
  generalize Multiproof.TruncatedMerkle.lanes (Packed674.Wire.seedRoot u) = xs at *
  match xs with
  | [_, _, _, _] => rfl
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at size

/-- Layer 0 high block (`5` FE2s = `10` words at physical offset `5024 = 8 * 628`). -/
def readHigh0 : XIR :=
  cpsIR (tapeRange (highOffset2L 0 / 8) (highBase2L 0) 10)

theorem readHigh0_static (_k : Fin 2) (t : Nat) :
    SafeStage readHigh0 ∧ hasOut readHigh0 = false ∧
    sizeIR readHigh0 ≤ 220 ∧ cost readHigh0 t ≤ 220 := by
  refine ⟨⟨wf_cpsIR _, fun _ _ _ s _ _ _ _ _ => boundsOk_of_noLoopT' (noLoopT_cpsIR _) s⟩,
    hasOut_cpsIR _, (sizeIR_cpsIR _).trans ?_, (cost_cpsIR t _).trans ?_⟩ <;>
    simp only [tapeRange, List.length_map, List.length_range] <;> decide

theorem readHigh0_sem (c : Digest) (pi : Proof) (L : Log)
    (s : St) (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (len : highOffset2L 0 + 80 ≤ pi.size) :
    let t := semXIR (crTape c pi L) readHigh0 s
    X.Inv t.M ∧ (∀ i < 5, rdE2 t.M (highBase2L 0 + 2 * i) =
      (readE pi (highOffset2L 0 + 16 * i)).toE2) ∧
      ∀ z, regs ≤ z → (z < highBase2L 0 ∨ highBase2L 0 + 10 ≤ z) → rd t.M z = rd s.M z := by
  have room : highBase2L 0 + 10 ≤ XB.mem6B := by decide
  obtain ⟨inv, out, frame⟩ := tapeRange_sem (crTape c pi L) s hs (highOffset2L 0 / 8) (highBase2L 0)
    10 (by decide) (room.trans hz) (room.trans (by decide)) (by decide)
  refine ⟨inv, ?_, frame⟩
  intro i hi
  have h0 : highOffset2L 0 = 5024 := rfl
  unfold readHigh0 Lvm6.X.rdE2 rdK
  rw [Nat.add_assoc (highBase2L 0), out (2 * i) (by omega), out (2 * i + 1) (by omega)]
  have h1 := input_limb c pi L (highOffset2L 0 / 8 + 2 * i) (by omega)
  have h2 := input_limb c pi L (highOffset2L 0 / 8 + (2 * i + 1)) (by omega)
  rw [show 8 * (highOffset2L 0 / 8 + 2 * i) = highOffset2L 0 + 16 * i by rw [h0]; omega] at h1
  rw [show 8 * (highOffset2L 0 / 8 + (2 * i + 1)) = highOffset2L 0 + 16 * i + 8 by rw [h0]; omega] at h2
  rw [Nat.add_assoc 5, Nat.add_assoc 5, h1, h2]
  rfl

structure HighBytes2L (l : Fin 2) (pi : Proof) (p : Array FE2) : Prop where
  len : highOffset2L l + 16 * highCount2L l ≤ pi.size
  matchVal : ∀ i < highCount2L l, (readE pi (highOffset2L l + 16 * i)).toE2 = highE p i

theorem HighBytes2L.read {pi : Proof} {p : Array FE2} (h : HighBytes2L 0 pi p)
    (c : Digest) (L : Log) (s : St) (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size) :
    let t := semXIR (crTape c pi L) readHigh0 s
    X.Inv t.M ∧ (∀ i < highCount2L 0, rdE2 t.M (highBase2L 0 + 2 * i) = highE p i) ∧
      ∀ z, regs ≤ z → (z < highBase2L 0 ∨ highBase2L 0 + 2 * highCount2L 0 ≤ z) → rd t.M z = rd s.M z := by
  obtain ⟨inv, out, fr⟩ := readHigh0_sem c pi L s hs hz h.len
  exact ⟨inv, fun i hi => (out i hi).trans (h.matchVal i hi), fr⟩

structure RootBytes2L (l : Fin 2) (pi : Proof) (root : Digest) : Prop where
  eq : ∃ u : Packed674.Wire.Cursor, u.pi = pi ∧ u.k = rootOffset2L l ∧
    u.k + 32 ≤ u.pi.size ∧ Packed674.Wire.seedRoot u = root

end Packed674.S2.JointInput2L

section
namespace Packed674.S2.PolyLog2L
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced Lvm6.CombinedCert Packed674.Machine
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7000

def ticketWord : Nat := (12272) / 8 + 5

def checkLength : XIR :=
  .seq (.input 210 209) (.blk [.const 212 (toWord 5696), .op .xor 212 210 212])

def lane (i : Nat) : XIR :=
  .seq (.blk [.const 210 (toWord (713+i)), .op .add 210 209 210])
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
  I.getD (toWord p).toNat 0 = toWord 5696 ∧
  ∀ i < n, I.getD (toWord (p+(713+i))).toNat 0 = I.getD (ticketWord+i) 0

theorem check_static (n : Nat) : WF (check n) ∧
    ¬ Writes (check n) 209 ∧ ¬ Writes (check n) 221 := by
  induction n with
  | zero => simp [check,checkLength,WF,Writes,Prim.dst]
  | succ n ih =>
    simp [check,lane,readAt,WF,Writes,Prim.dst,rA,ih.1,ih.2.1,ih.2.2]

theorem lane_sem (I : Array Word) (s : St) (hs : regs ≤ s.M.size)
    {p : Nat} (hp : rd s.M 209 = toWord p) {i : Nat} (hi : i < 4) :
    rd (semXIR I (lane i) s).M 212 = 0 ↔ rd s.M 212 = 0 ∧
      I.getD (toWord (p+(713+i))).toNat 0 = I.getD (ticketWord+i) 0 := by
  let a : List Prim := [.const 210 (toWord (713+i)), .op .add 210 209 210]
  let u := semXIR I (.blk a) s
  let v := semXIR I (.input 210 210) u
  have hu : regs ≤ u.M.size := by unfold u; rw [size_sem]; exact hs
  have hv : regs ≤ v.M.size := by unfold v; rw [size_sem]; exact hu
  have hv' : rd v.M = upd (rd u.M) 210 (I.getD (rd u.M 210).toNat 0) := by
    change rd (Prim.run u.M (.const 210 (I.getD (rd u.M 210).toNat 0))) = _
    exact rd_run_kcStep u.M (.const 210 (I.getD (rd u.M 210).toNat 0)) (by simp [Prim.dst]; unfold regs at hu; omega)
  have ha : ticketWord+i < 2^64 := by
    have : ticketWord = 1539 := by decide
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

end Packed674.S2.PolyLog2L

section
namespace Packed674.S2.PolyLog2L
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced Lvm6.CombinedCert Packed674.Machine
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
    pass (crTape c π L) (pos π L k) 4 ↔ L[k].1.size = 5696 ∧ carries (crTape c π L) L[k].2 := by
  have bd := room c π L hk ht
  let a := pos π L k
  have eq : (crTape c π L).getD a 0 = toWord L[k].1.size :=
    (getD_toArray _ _).trans (tape_entry4 c π L (pL := posL π.size) rfl hk)
  have word (h : L[k].1.size = 5696) (i : Nat) (hi : i < 4) :
      (crTape c π L).getD (toWord (a+(713+i))).toNat 0 = (packBytes L[k].2.toList).getD i 0 := by
    rw [toNat_toWord (by unfold a; omega),
      show a+(713+i) = posL π.size + 1 + entryOff L k + 1 + (L[k].1.size+7)/8+i by
        unfold a pos; omega,crTape,getD_toArray,tape_answer4 c π L (pL := posL π.size) rfl hk hi]
  rw [pass,toNat_toWord (by omega),eq]
  constructor
  · rintro ⟨hs,h⟩
    have e := congrArg BitVec.toNat hs
    rw [toNat_toWord hq,toNat_toWord (by decide)] at e
    exact ⟨e,fun i hi => (h i hi).symm.trans (word e i hi)⟩
  · rintro ⟨e,h⟩
    exact ⟨congrArg toWord e,fun i hi => (word e i hi).trans (h i hi).symm⟩

def step : XIR := .seq visit (JointScan2L.skip 5)
def scan : XIR := .seq JointScan2L.start (.loopT 207 206 ⟨0,1,5⟩ step)

theorem step_static : WF step ∧ Lo step ∧ NoLoopT step ∧ ¬ Writes step 207 ∧
    hasOut step = false ∧ sizeIR step = 89 ∧ ∀ t, cost step t = 88 := by
  obtain ⟨hw,hl,hn,hx,ho,hz,hc⟩ := JointScan2L.skip_static 5
  obtain ⟨vw,vl,vn,vx,_,vo,vz,vc⟩ := visit_static
  simp [step,WF,Lo,NoLoopT,Writes,hasOut,sizeIR,cost,hw,hl,hn,hx,ho,hz,hc,vw,vl,vn,vx,vo,vz,vc]

theorem scan_static : WF scan ∧ hasOut scan = false ∧
    sizeIR scan = 122 ∧ ∀ t, cost scan t = 31 + (t/5)*91 := by
  obtain ⟨hw,_,_,ho,hz,hc⟩ := JointScan2L.start_static
  obtain ⟨vw,_,_,vx,vo,vz,vc⟩ := step_static
  simp [scan,WF,hasOut,sizeIR,cost,Aff.eval,regs,cTmp,hw,ho,hz,hc,vw,vx,vo,vz,vc]
  omega

theorem safe : SafeStage scan := by
  refine ⟨scan_static.1,?_⟩
  intro c π L s hp _ ht hs _
  obtain ⟨hc,hl⟩ := JointScan2L.count_sem c π L s hs (lt_of_le_of_lt hp (by unfold outCap; decide)) ht
  rw [scan,BoundsOk,BoundsOk]
  exact ⟨boundsOk_of_noLoopT' JointScan2L.start_static.2.2.1 s,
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
  have hx : ¬ Writes (JointScan2L.skip 5) 221 := by
    simp [JointScan2L.skip,JointScan2L.bump,ceil8Ps,rKc,rT2,Writes,Prim.dst]
  have bd := room c π L hk ht
  have hq' : I.getD (pos π L k) 0 = toWord L[k].1.size :=
    (getD_toArray _ _).trans (tape_entry4 c π L (pL := posL π.size) rfl hk)
  dsimp only [step,semXIR_seq]
  constructor
  · rw [JointScan2L.skip_sem I v hv 5 hp' (by omega) hq' hq,pos,pos,entryOff_succ L hk,qWords]
    exact congrArg toWord (by omega)
  · rw [frame I _ v (JointScan2L.skip_static 5).1 hv 221 (by decide) hx]
    exact visit_sem I s hs hp

end Packed674.S2.PolyLog2L

section
namespace Packed674.S2.PolyLog2L
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced Lvm6.CombinedCert Packed674.Machine
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7000

def occurs (c : Digest) (π : Proof) (L : Log) (j : Fin L.length) : Prop :=
  ∀ (k : Nat), k < L.length → (pass (crTape c π L) (pos π L k) 4 ↔ k = j.val)

theorem occurs_of_unique (c : Digest) (π : Proof) (L : Log) (j : Fin L.length)
    (hq : ∀ e ∈ L, e.1.size < 2^64) (ht : (extractorInput c π L).length ≤ 2^64)
    (len : L[j.val].1.size = 5696) (tag : carries (crTape c π L) L[j.val].2)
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

attribute [local irreducible] step JointScan2L.start
set_option maxHeartbeats 400000 in
theorem scan_sem (c : Digest) (π : Proof) (L : Log)
    (hq : ∀ e ∈ L, e.1.size < 2^64) (ht : (extractorInput c π L).length ≤ 2^64)
    (hp : π.size < 2^64) (s : St) (hs : Inv s.M) (j : Fin L.length) (ho : occurs c π L j) :
    let t := semXIR (crTape c π L) scan s
    Inv t.M ∧ rd t.M 221 = toWord (pos π L j.val + 5) ∧
    ∀ z, regs ≤ z → rd t.M z = rd s.M z := by
  let I := crTape c π L
  let v := semXIR I JointScan2L.start s
  let w := enter v
  have hv : Inv v.M := inv_sem I JointScan2L.start_static.1 hs
  have hw : Inv w.M := inv_of_frame hv (size_entryT 207 206 v.M) (fun i hi => entryT_frame (c := 207) (n := 206) v.M (by omega))
  have hc : rd w.M 209 = toWord (posL π.size + 1) :=
    (entryT_frame (n := 206) v.M (by decide : 207 ≠ 209)).trans (JointScan2L.start_sem c π L s hs hp ht).1
  have n := (JointScan2L.count_sem c π L s hs hp ht).1
  dsimp only
  refine ⟨inv_sem I scan_static.1 hs,?_⟩
  rw [scan,run_loop I s JointScan2L.start step L.length n]
  refine ⟨(prefix_sem c π L hq ht w hw hc j ho L.length le_rfl).2 j.isLt,?_⟩
  intro z hz
  have low : z ≠ 207 := by unfold regs at hz; omega
  have e := iterL_frame (f := semXIR I step) (by decide : 4 ≤ 207) low (fun _ h => inv_sem I step_static.1 h)
    (fun x _ => hframe I step x step_static.2.1 z hz) L.length w hw
  exact e.trans ((entryT_frame (n := 206) v.M low.symm).trans
    (hframe I JointScan2L.start s JointScan2L.start_static.2.1 z hz))

end Packed674.S2.PolyLog2L

section
/- From word 221, copy the polynomial after the preceding transcript digest.
   The source and destination are disjoint address spaces. -/
namespace Packed674.S2.PolyLog2L
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced Lvm6.CombinedCert Packed674.Machine
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7000

def addr (i : Nat) : List Prim :=
  [.const 222 (toWord i), .op .add 222 221 222, .const 223 (toWord (JointInput2L.highBase2L 1+i))]

def copyOne (i : Nat) : XIR :=
  .seq (.blk (addr i)) (.seq (.input 222 222) (.store 223 222))

def copy : Nat → XIR
  | 0 => .blk []
  | n+1 => .seq (copy n) (copyOne n)

theorem copy_static (n : Nat) : WF (copy n) ∧ NoLoopT (copy n) ∧ ¬ Writes (copy n) 221 ∧
    hasOut (copy n) = false ∧ sizeIR (copy n) = 1+14*n ∧ ∀ t, cost (copy n) t = 1+13*n := by
  induction n with
  | zero => simp [copy,WF,NoLoopT,Writes,hasOut,sizeIR,cost,blkSteps]
  | succ n ih =>
    obtain ⟨w,nl,nw,o,z,c⟩ := ih
    simp [copy,copyOne,addr,WF,NoLoopT,Writes,hasOut,sizeIR,cost,blkSteps,cTmp,Prim.dst,w,nl,nw,o,z,c]
    omega

theorem copyOne_sem (I : Array Word) (s : St) (hs : Inv s.M) (i src : Nat)
    (hp : rd s.M 221 = toWord src)
    (top : JointInput2L.highBase2L 1+i < s.M.size) (big : JointInput2L.highBase2L 1+i < 2^64) (small : src+i < 2^64) :
    let t := semXIR I (copyOne i) s
    rd t.M (JointInput2L.highBase2L 1+i) = I.getD (src+i) 0 ∧
    ∀ z, regs ≤ z → z ≠ JointInput2L.highBase2L 1+i → rd t.M z = rd s.M z := by
  let u := semXIR I (.blk (addr i)) s
  let v := semXIR I (.input 222 222) u
  have hu : Inv u.M := inv_sem I (by simp [WF,addr,Prim.dst]) hs
  have hv : Inv v.M := inv_sem I (by simp [WF]) hu
  have e : rd u.M 222 = toWord (src+i) ∧ rd u.M 223 = toWord (JointInput2L.highBase2L 1+i) := by
    unfold u
    rw [kc_blk_rd (by simp [addr,Prim.dst]) I s hs.1]
    simp [addr,kcEval,kcStep,upd,XOp.eval,hp,toWord_add]
  have he : rd v.M = upd (rd u.M) 222 (I.getD (src+i) 0) := by
    change rd (Prim.run u.M (.const 222 (I.getD (rd u.M 222).toNat 0))) = _
    rw [e.1,toNat_toWord small]
    exact rd_run_kcStep u.M (.const 222 _) (lt_of_lt_of_le (by decide : 222 < regs) hu.1)
  have haddr : rd v.M 223 = toWord (JointInput2L.highBase2L 1+i) := by rw [he]; simp [upd,e.2]
  have low : regs ≤ JointInput2L.highBase2L 1+i := (by decide : regs ≤ JointInput2L.highBase2L 1).trans (Nat.le_add_right ..)
  obtain ⟨write,keep,_⟩ := store_sem I v hv (by decide : 223 ≠ cTmp)
    (by decide : 222 ≠ cTmp) haddr low big (by simpa only [v,u,size_sem] using top)
  dsimp only [copyOne,semXIR_seq]
  refine ⟨write.trans (by rw [he]; simp [upd]),?_⟩
  intro z hz ne
  rw [keep _ ne (by unfold regs at hz; unfold cTmp;omega)]
  exact hframe I (.seq (.blk (addr i)) (.input 222 222)) s
    (by simp [Lo,addr,Prim.dst,regs]) z hz

theorem copy_sem (I : Array Word) (s : St) (hs : Inv s.M) (src : Nat)
    (hp : rd s.M 221 = toWord src) (n : Nat)
    (top : JointInput2L.highBase2L 1+n ≤ s.M.size) (big : JointInput2L.highBase2L 1+n ≤ 2^64) (small : src+n ≤ 2^64) :
    let t := semXIR I (copy n) s
    Inv t.M ∧ (∀ i < n, rd t.M (JointInput2L.highBase2L 1+i) = I.getD (src+i) 0) ∧
    ∀ z, regs ≤ z → (z < JointInput2L.highBase2L 1 ∨ JointInput2L.highBase2L 1+n ≤ z) → rd t.M z = rd s.M z := by
  have low : regs ≤ JointInput2L.highBase2L 1 := by decide
  induction n with
  | zero => exact ⟨hs,by simp,fun _ _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨hu,old,rest⟩ := ih (by omega) (by omega) (by omega)
    let u := semXIR I (copy n) s
    have ptr := (frame I _ s (copy_static n).1 hs 221 (by decide) (copy_static n).2.2.1).trans hp
    obtain ⟨write,keep⟩ := copyOne_sem I u hu n src ptr (by unfold u;rw [size_sem];omega)
      (by omega) (by omega)
    refine ⟨inv_sem I (copy_static (n+1)).1 hs,?_,?_⟩
    · intro i hi
      rw [copy,semXIR_seq]
      by_cases h : i = n
      · subst i;exact write
      · exact (keep _ (by omega) (by omega)).trans (old i (by omega))
    · intro z hz range
      rw [copy,semXIR_seq]
      exact (keep z hz (by omega)).trans (rest z hz (by omega))

end Packed674.S2.PolyLog2L

section
namespace Packed674.S2.PolyLog2L
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced Lvm6.CombinedCert Packed674.Machine
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7000

open Lvm.Bip LeanVM.Parameters

def tokenAt := 12272

theorem token_word (π : Proof) (c : Digest) (L : Log) (d : Digest)
    (ok : tokenAt + 32 ≤ π.size) (eq : π.extract tokenAt (tokenAt+32) = ⟨d.toArray⟩) :
    carries (crTape c π L) d := by
  intro i hi
  have al : tokenAt % 8 = 0 := by decide
  have loc : ticketWord+i = 5+(tokenAt/8+i) := by unfold ticketWord tokenAt;omega
  rw [loc,input_limb _ _ _ _ (by omega),
    show 8*(tokenAt/8+i) = tokenAt+8*i by omega,← little_slice π _ _ (8*i) ok (by omega),eq]
  have len : 8*i+8 ≤ (ByteArray.mk d.toArray).size := by
    change 8*i+8 ≤ d.toArray.size
    rw [d.size_toArray]; omega
  rw [Layer.row_le _ _ len,DomainLog.le8 _ _ len,cr_pk_getD']
  rfl

theorem query_limb (c : Digest) (π : Proof) (L : Log) (j : Fin L.length)
    (len : L[j.val].1.size = 5696) (i : Nat) (hi : i < 708) :
    (crTape c π L).getD (pos π L j.val+5+i) 0 = toWord (Layer.little L[j.val].1 (32+8*i) 8) := by
  have room : 32+8*i+8 ≤ L[j.val].1.size := by omega
  rw [show pos π L j.val+5+i = posL π.size+1+entryOff L j.val+1+(4+i) by unfold pos;omega,
    crTape,getD_toArray,tape_query4 c π L (pL := posL π.size) rfl j.isLt (by omega),
    cr_pk_getD',Layer.row_le _ _ room,DomainLog.le8 _ _ room,
    show 8*(4+i) = 32+8*i by omega]

def logged (π : Proof) (L : Log) (p : Array FE2) : Prop :=
  tokenAt+32 ≤ π.size ∧ (L.map Prod.snd).Nodup ∧
  ∃ j : Fin L.length, L[j.val].1.size = 5696 ∧
    π.extract tokenAt (tokenAt+32) = ⟨L[j.val].2.toArray⟩ ∧
    ∀ i < 354, (readE L[j.val].1 (32+16*i)).toE2 = highE p i

def Source (k : Fin 2) (π : Proof) (L : Log) (p : Array FE2) : Prop :=
  if k = 1 then logged π L p else JointInput2L.HighBytes2L k π p

/-- The actual verifier query supplies all 354 values to the machine.
Answer uniqueness is the existing good-log condition. -/
theorem source_of_taggedQuery {π q : Proof} {L : Log} {d : Digest}
    (fits : tokenAt+32 ≤ π.size) (nd : (L.map Prod.snd).Nodup)
    (h : (Recover10.taggedQuery354 q (π.extract tokenAt (tokenAt+32))).runLog L =
      some (some d)) :
    Source 1 π L (Array.ofFn fun i : Fin 354 => readE q (32+16*i.val)) := by
  obtain ⟨mem,len,tag⟩ := Recover10.taggedQuery354_log h
  obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp mem
  rw [Source,ite_eq_left rfl]
  refine ⟨fits,nd,⟨j,hj⟩,?_⟩
  dsimp only
  rw [he]
  refine ⟨len,tag.symm,fun i hi => ?_⟩
  unfold highE
  rw [getElem!_pos _ i (by rw [Array.size_ofFn]; exact hi),Array.getElem_ofFn]

def load (k : Fin 2) : XIR :=
  if k = 1 then .seq scan (copy 708) else JointInput2L.readHigh0

theorem load_static (k : Fin 2) (t : Nat) :
    SafeStage (load k) ∧ hasOut (load k) = false ∧
    sizeIR (load k) ≤ 10500 ∧ cost (load k) t ≤ 10500 + 19*t := by
  unfold load
  split
  · obtain ⟨wf,nl,_,ho,hz,hc⟩ := copy_static 708
    obtain ⟨_,o,z,c⟩ := scan_static
    have cp : SafeStage (copy 708) := ⟨wf,fun _ _ _ s _ _ _ _ _ => boundsOk_of_noLoopT' nl s⟩
    refine ⟨safe.seq cp,by simp [hasOut,ho,o],?_,?_⟩
    · rw [sizeIR,z,hz];decide
    · rw [cost,c,hc];omega
  · obtain ⟨a,b,x,y⟩ := JointInput2L.readHigh0_static k t
    exact ⟨a,b,x.trans (by decide),by omega⟩

attribute [local irreducible] scan copy

theorem Source.read {k : Fin 2} {π : Proof} {L : Log} {p : Array FE2} (h : Source k π L p)
    {c : Digest} (r : Layer.Reader c π L) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size) :
    let t := semXIR (crTape c π L) (load k) s
    Inv t.M ∧ (∀ i < Packed674.S2.JointInput2L.highCount2L k, rdE2 t.M (JointInput2L.highBase2L k+2*i) = highE p i) ∧
      ∀ z, regs ≤ z → (z < JointInput2L.highBase2L k ∨ JointInput2L.highBase2L k+2*Packed674.S2.JointInput2L.highCount2L k ≤ z) → rd t.M z = rd s.M z := by
  by_cases last : k = 1
  · subst k
    rw [Source,ite_eq_left rfl] at h
    obtain ⟨fits,nd,j,len,token,values⟩ := h
    have size : π.size < 2^64 := by have a := r.hp;have b := r.dom.hs;omega
    have hit := occurs_of_unique c π L j r.dom.hq r.dom.ht len (token_word π c L _ fits token) nd
    let I := crTape c π L
    let u := semXIR I scan s
    obtain ⟨hu,ptr,frame⟩ := scan_sem c π L r.dom.hq r.dom.ht size s hs j hit
    have bound := room c π L j.isLt r.dom.ht
    have top : JointInput2L.highBase2L 1+708 ≤ u.M.size := by
      unfold u; rw [size_sem]; exact le_trans (by decide) hz
    obtain ⟨inv,out,rest⟩ := copy_sem I u hu _ ptr 708 top (by decide) (by omega)
    rw [load,ite_eq_left rfl,semXIR_seq]
    have cnt : Packed674.S2.JointInput2L.highCount2L 1 = 354 := by decide
    refine ⟨inv,?_,fun z low range => (rest z low (by omega)).trans (frame z low)⟩
    intro i hi
    unfold Lvm6.X.rdE2 rdK
    rw [Nat.add_assoc (JointInput2L.highBase2L 1),out _ (by omega),out _ (by omega),
      query_limb c π L j len _ (by omega),query_limb c π L j len _ (by omega),
      show 32+8*(2*i) = 32+16*i by omega,show 32+8*(2*i+1) = 32+16*i+8 by omega]
    exact values _ (by omega)
  · rw [Source,ite_eq_right last] at h
    rw [load,ite_eq_right last]
    have hk0 : k = 0 := by fin_cases k <;> simp_all
    subst hk0
    exact h.read c L s hs hz

end Packed674.S2.PolyLog2L
end

section
namespace Packed674.S2.SharedChain2L
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Packed674.Machine Packed674.S2 Packed674.S2.RowFold2L Packed674.S2.Prefix2L
open Packed674.Columns14.Internal (schedule)
open LeanVM.Parameters
open Packed674.Machine.Chain (Span draws validSpan piece lengthTest
  guardedScan startReplay startReplay_sem lengthTest_sem scanReplay virtual_eq digest_field)
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 20000

/-- 5-round BEEP folding spans (`1,064 B`, `24` queries: `7+6+5+4+2`). -/
def five2L (a : Nat) : List Span :=
  draws a 168 6 ++ draws (a + 168) 200 5 ++ draws (a + 368) 216 4 ++
  draws (a + 584) 232 3 ++ draws (a + 816) 248 1

/-- L0 -> L1 bridge (`high0` 80B + `root1` 32B + `nonce1` 8B = 120B, 35 seed advances,
    96B OOD answers, 8B draw nonce + 2 extra draws, 12*496=5952B rows + 8B r0 nonce = 5960B). -/
def bridge2L (a extra rows : Nat) : List Span :=
  draws a 120 35 ++ [(a + 120, 96)] ++ draws (a + 216) 8 extra ++ [(a + 224, rows + 8)]

def schedule2L : List Span :=
  [(0, 0), (0, 56)] ++ draws 120 40 35 ++ msgsAux [] schedule 256 96 ++
    [(4688, 56)] ++ five2L 4744 ++ bridge2L 5808 2 5952 ++ five2L 11992

theorem live2L : schedule2L.all (fun m => decide (m.1 + m.2 ≤ 1632 * 8)) = true := by decide +kernel
theorem lengths2L : schedule2L.length = 248 := by decide +kernel
theorem aligned2L : schedule2L.all (fun m => decide (validSpan m)) = true := by decide +kernel

attribute [local irreducible] schedule2L

def span2L (p : Nat) : Span := schedule2L.getD p (0, 0)

theorem span2L_valid (p : Nat) : validSpan (span2L p) := by
  unfold span2L
  by_cases h : p < schedule2L.length
  · rw [List.getD_eq_getElem _ _ h]
    exact of_decide_eq_true (List.all_eq_true.mp aligned2L _ (List.getElem_mem h))
  · rw [List.getD_eq_default _ _ (by omega)]
    decide

def target2L (v : Proof) (p : Nat) (st : Digest) : ByteArray :=
  if p = 0 then V.q0Q else digestBytes st ++ piece v (span2L p)

def replayEntry2L (p : Nat) : List Word :=
  [toWord (32 + (span2L p).2), toWord (5 + (span2L p).1 / 8), 0, 0]

def replayTab2L : List Word := (List.range 327).flatMap replayEntry2L

theorem replayEntry2L_length (p : Nat) : (replayEntry2L p).length = 4 := rfl

theorem replayTab2L_length : replayTab2L.length = 1308 := by
  have h : ∀ n : Nat, ((List.range n).flatMap replayEntry2L).length = 4 * n := fun n => by
    rw [List.length_flatMap]
    simp only [replayEntry2L_length, List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]
    exact Nat.mul_comm _ _
  exact h 327

theorem replayTab2L_spec (c : Digest) (v : Proof) (L : Log) (hv : 17888 ≤ v.size) :
    TabW (crTape c v L) (target2L v) 326 replayTab2L := by
  refine ⟨replayTab2L_length, fun p hp hpN => ?_⟩
  have addr := getD_flatMap4 replayEntry2L replayEntry2L_length 327 p 1 (by omega) (by decide)
  change replayTab2L.getD (4 * p + 1) 0 = toWord (5 + (span2L p).1 / 8) at addr
  obtain ⟨a, b, e⟩ := span2L_valid p
  rw [addr, toNat_toWord (by omega)]
  refine ⟨by omega, fun hlt st => ?_⟩
  have len := getD_flatMap4 replayEntry2L replayEntry2L_length 327 p 0 (by omega) (by decide)
  change replayTab2L.getD (4 * p) 0 = toWord (32 + (span2L p).2) at len
  have sz : (target2L v p st).size = 32 + (span2L p).2 := by
    rw [target2L, ite_eq_right hp.ne', ByteArray.size_append,
      show (digestBytes st).size = 32 from st.size_toArray, piece, extract_size v (e.trans hv)]
  rw [len, sz]
  refine ⟨rfl, by omega, fun j hj => ?_⟩
  rw [target2L, ite_eq_right hp.ne', ByteArray.data_append, Array.toList_append,
    show (digestBytes st).data.toList = st.toList from rfl, packBytes_appendK _ _ (k := 4) (by simp)]
  split_ifs with h4
  · rfl
  · have eq : piece v (span2L p) =
        v.extract (8 * ((span2L p).1 / 8)) (8 * ((span2L p).1 / 8) + 8 * ((span2L p).2 / 8)) := by
      unfold piece; congr 1 <;> omega
    rw [crTape, getD_toArray, Nat.add_assoc, tape_getD_proof c v L (by omega),
      ← List.getD_eq_getElem _ 0, eq, extract_words v (by omega) (by omega)]

theorem chain_state2L (v : Proof) (p : Nat) (st : Digest) (hp : 0 < p) :
    stateIn (target2L v p st) = some st := by
  have hd : (target2L v p st).data.toList =
      st.toList ++ (piece v (span2L p)).data.toList := by
    rw [target2L, ite_eq_right hp.ne', ByteArray.data_append, Array.toList_append]; rfl
  have hz : (target2L v p st).size = 32 + (piece v (span2L p)).size := by
    rw [target2L, ite_eq_right hp.ne', ByteArray.size_append, show (digestBytes st).size = 32 from st.size_toArray]
  have hl : (target2L v p st).data.toList.length = (target2L v p st).size := Array.length_toList
  have cap : 32 + (piece v (span2L p)).size ≤ queryCap := by
    obtain ⟨_, _, h⟩ := span2L_valid p
    rw [piece, ByteArray.size_extract]; unfold queryCap; omega
  rw [stateIn, ite_eq_left ⟨by omega, hz.trans_le cap⟩]
  refine congrArg some (Vector.ext fun i hi => ?_)
  rw [Vector.getElem_ofFn, List.getD_eq_getElem _ _ (by omega), List.getElem_of_eq hd,
    List.getElem_append_left (by simp; omega), Vector.getElem_toList]

def Answers2L (L : Log) (v : Proof) (M : Array Word) : Prop :=
  ∀ p < 326, ∀ a, fmAns (target2L v) zeroDL L p = some a → ∀ m < 4,
    rd M (ansB + 4 * p + m) = (packBytes a.toList).getD m 0

theorem scanned2L (c : Digest) (π : Proof) (L : Log) (s : St)
    (len : 17888 ≤ π.size) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64) (hS : ¬ StateHit L)
    (hInv : Inv s.M) (hScratch : DenseScratchZero s)
    (hsz : chEnd ≤ s.M.size) (hPL : rd s.M pLSlot = toWord (posL π.size)) :
    let t := semXIR (crTape c π L) (Dense.denseChainDyn 326 replayTab2L sd6) s
    Answers2L L (Dense.virtualOf π s) t.M ∧
    ∀ y, regs ≤ y → (y < chB ∨ chEnd ≤ y) → rd t.M y = rd s.M y := by
  let v := Dense.virtualOf π s
  have hv : v.size = π.size := Dense.virtualOf_size s len
  have hVt : (extractorInput c v L).length ≤ 2 ^ 64 :=
    (tape_length_eq c π v L hv).trans_le ht
  have model := Dense.virtualOf_model c π L s len hInv hScratch
  have heq := Dense.denseChainDyn_exact _ _ s _ 326 replayTab2L (by decide)
    (by rw [replayTab2L_length]; decide) model hsz hPL
  dsimp only [crTape]
  rw [heq]
  have hpLv : 5 + (v.size + 7) / 8 = posL π.size := by rw [hv]; rfl
  have tab := replayTab2L_spec c v L (by omega)
  have seed : SeedOK sd6 (crTape c v L) (target2L v 0 zeroDL) := seedOK_sd6 _
  obtain ⟨_, hans, hheap⟩ := chainIR_sem c v L hpLv hq hVt (by decide : 326 < 2^11)
    tab seed rfl s hInv hsz
  refine ⟨fun p hpN a ha m hm => ?_, hheap⟩
  have hsc := scanC_answers (N := 326) (st₀ := zeroDL) (chain_state2L v) hS hpN
  rw [ha] at hsc
  have hlen := (scanC_fm (N := 326) (st₀ := zeroDL) (L := L) (chain_state2L v) hS).1
  have hpl : p < (scanC (target2L v) 326 zeroDL L).1 := by
    rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hsc).1
  rw [hans p hpl m hm, List.getD_eq_getElem?_getD (l := (scanC (target2L v) 326 zeroDL L).2.2), hsc, Option.getD_some]

theorem guarded_sem2L (c : Digest) (π : Proof) (L : Log) (s : St)
    (hp : π.size ≤ 8 * outCap) (len : 17888 ≤ π.size) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64) (hS : ¬ StateHit L)
    (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size) (hPL : rd s.M pLSlot = toWord (posL π.size)) :
    let t := semXIR (crTape c π L) (guardedScan replayTab2L) s
    Answers2L L (Dense.virtualOf π s) t.M ∧
    ∀ y, regs ≤ y → (y < chB ∨ chEnd ≤ y) → rd t.M y = rd s.M y := by
  let I := crTape c π L
  let u := semXIR I lengthTest s
  let v := semXIR I startReplay u
  obtain ⟨hu, short, fu⟩ := lengthTest_sem c π L s hs (by unfold outCap at hp; omega)
  have size : XB.mem6B ≤ u.M.size := by unfold u; rw [size_sem]; exact hz
  obtain ⟨hv, off, zero, fv⟩ := startReplay_sem c π L u hp hu size
  have sz : chEnd ≤ v.M.size := by unfold v; rw [size_sem]; exact le_trans (by decide) size
  have keep (i : Nat) (hi : regs ≤ i) : rd v.M i = rd s.M i := by
    by_cases h : i = pLSlot
    · subst i; exact off.trans hPL.symm
    · exact (fv i hi h).trans (fu i hi)
  have virt : Dense.virtualOf π v = Dense.virtualOf π s :=
    virtual_eq π (fun i _ => keep _ (denseRegion_high i))
  obtain ⟨ans, fr⟩ := scanned2L c π L v len hq ht hS hv zero sz off
  rw [virt] at ans
  dsimp only [guardedScan, semXIR_seq]
  rw [semXIR, ite_eq_left (short.mpr len), scanReplay, semXIR_seq]
  exact ⟨ans, fun y hr hn => (fr y hr hn).trans (keep y hr)⟩

def delta2L : Nat → Nat | 0 => 0 | 1 => 7 | 2 => 13 | 3 => 18 | _ => 22
def startAt2L : Fin 2 → Nat | 0 => 159 | 1 => 224
def atPair2L (k : Fin 2) (j : Nat) : Nat := startAt2L k + delta2L j

def pairCopies2L (k : Fin 2) (j : Nat) : List (Bool × Nat × Nat) :=
  let p := atPair2L k j
  let a := challenge2L k j
  [(true, ansB + 4 * p, a), (true, ansB + 4 * p + 1, a + 1),
   (true, ansB + 4 * (p + 1), a + 2), (true, ansB + 4 * (p + 1) + 1, a + 2 + 1)]

def copies2L : List (Bool × Nat × Nat) :=
  [0, 1].flatMap fun k : Fin 2 => (List.range 5).flatMap (pairCopies2L k)

theorem copies2L_static : copies2L.length = 40 ∧ copies2L.all (cpOK (challenge2L 0 0) XB.mem6B) ∧
    (copies2L.map fun e => e.2.2).Nodup := by decide +kernel

def stage2L : XIR := .seq Prefix2L.code2L (.seq (guardedScan replayTab2L) (cpsIR copies2L))

theorem stage2L_static : SafeStage stage2L ∧ hasOut stage2L = false ∧ sizeIR stage2L ≤ 70000 ∧
    ∀ t, cost stage2L t ≤ 90000 + 240 * t := by
  obtain ⟨wr, nr, or', sr, cr⟩ := Prefix2L.code2L_static
  obtain ⟨_, og, sg, cg⟩ := Chain.guarded_static replayTab2L replayTab2L_length
  have ha : SafeStage Prefix2L.code2L :=
    ⟨wr, fun _ _ _ s _ _ _ _ _ => boundsOk_of_noLoopT' nr s⟩
  have hb : SafeStage (cpsIR copies2L) :=
    ⟨wf_cpsIR _, fun _ _ _ s _ _ _ _ _ => boundsOk_of_noLoopT' (noLoopT_cpsIR _) s⟩
  refine ⟨ha.seq ((Chain.guarded_safe replayTab2L replayTab2L_length).seq hb), ?_, ?_, ?_⟩
  · simp only [stage2L, hasOut, or', og, hasOut_cpsIR, Bool.or_self]
  · have hu := sizeIR_cpsIR copies2L
    rw [copies2L_static.1] at hu
    simp only [stage2L, sizeIR]
    omega
  · intro t
    have hu := cost_cpsIR t copies2L
    rw [copies2L_static.1] at hu
    have hc1 := cr t
    have hc2 := cg t
    simp only [stage2L, cost]
    omega

end Packed674.S2.SharedChain2L
end
