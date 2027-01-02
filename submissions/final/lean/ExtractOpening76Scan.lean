import PublicScan76
import PrivateCarry
section
namespace Lvm6.Balanced.PublicScan
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.CompactB Lvm6.X
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 10000
theorem deposit_slot (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    {l g : Nat} (hl : l < 3) (hg : g < groups l) {m : Nat} (hm : m < 5) :
    rd (semXIR I (deposit l) s).M (slot l g+m) =
      if rd s.M 218 = 0 ∧ rd s.M 212 = toWord g then rd s.M (source m)
      else rd s.M (slot l g+m) := by
  let a := (rd s.M 212).toNat
  have ha : rd s.M 212 = toWord a := by simp [toWord,a]
  have hg' := lt_of_lt_of_le hg (groups_le _)
  have he : rd s.M 212 = toWord g ↔ a = g := by
    constructor
    · intro h
      unfold a
      rw [h,toNat_toWord (by omega)]
    · intro h
      exact h ▸ ha
  have high := (wide_slot_bounds hl hg').1
  unfold regs at high
  let t := semXIR I (.blk (inRange l)) s
  have ht : Inv t.M := inv_sem I (by simp [WF,inRange,Prim.dst]) hs
  have hr : rd t.M = kcEval (inRange l) (rd s.M) :=
    kc_blk_rd (by simp [inRange,Prim.dst]) I s hs.1
  have hf (i : Nat) (hi : i ≠ 219) : rd t.M i = rd s.M i := by
    rw [hr]; simp [inRange,kcEval,kcStep,upd,hi]
  have hc : rd t.M 219 = if a < groups l then 1 else 0 := by
    rw [hr]
    have lim := groups_le l
    simp [inRange,kcEval,kcStep,upd,XOp.eval,BitVec.lt_def,toNat_toWord
      (show groups l < 2^64 by omega),a]
  have branch (r : Nat) (x y : XIR) (v : St) :
      semXIR I (.ite r x y) v = if rd v.M r = 0 then semXIR I y v else semXIR I x v := rfl
  rw [deposit,branch]
  simp only [he]
  by_cases h : rd s.M 218 = 0
  · rw [ite_eq_left h,semXIR_seq,branch,hc]
    by_cases h' : a < groups l
    · have htz : XB.mem6B ≤ t.M.size := by unfold t; rw [size_sem]; exact hz
      have hw := (wide_put_sem I t ht htz hl (lt_of_lt_of_le h' (groups_le _)) (n := 5)
          le_rfl ((hf _ (by decide)).trans ha)).2 (slot l g+m)
          (by unfold cTmp; omega) (by omega) (by omega)
      simp only [h',ite_true,show (1 : Word) ≠ 0 by decide,ite_false]
      rw [hw]
      by_cases hag : a = g
      · subst g
        simp only [h,true_and,ite_true,Nat.add_sub_cancel_left]
        rw [ite_eq_left (by omega),hf _ (by unfold source cOne; split <;> omega)]
      · rw [ite_eq_right_iff.mpr (by intro h0; unfold slot at h0; omega),
          hf _ (by omega),ite_eq_right_iff.mpr (by intro h0; exact (hag h0.2).elim)]
    · have hag : a ≠ g := by omega
      simp only [h',h,hag,ite_false,ite_true,and_false]
      exact hf _ (by omega)
  · simp only [h,ite_false,false_and]; rfl
theorem visit_log (c : Digest) (p : Proof) (log : Log) {k : Nat} (hk : k < log.length)
    (hq : log[k].1.size < 2^64) (ht : (extractorInput c p log).length ≤ 2^64)
    (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (hp : rd s.M 209 = toWord (posL p.size + 1 + entryOff log k))
    {l g m : Nat} (hl : l < 3) (hg : g < groups l) (hm : m < 5) :
    (rd (semXIR (extractorInput c p log).toArray (visit l) s).M (slot l g+m)).toNat =
      if log[k].1 = request l g then
        if m = 4 then 1 else Wire.le (Wire.bytes log[k].2) (8*m) 8
      else (rd s.M (slot l g+m)).toNat := by
  let I := (extractorInput c p log).toArray
  let v := semXIR I (readGroup l) s
  have hv : Inv v.M := inv_sem I (readGroup_static l).1 hs
  have hz' : XB.mem6B ≤ v.M.size := by unfold v; rw [size_sem]; exact hz
  obtain ⟨_,hf,he,ha⟩ := readGroup_log c p log hk hq ht s hs.1 hp l
  rw [visit,semXIR_seq,deposit_slot I v hv hz' hl hg hm]
  by_cases h : log[k].1 = request l g
  · have e := (he g).mpr h
    rw [ite_eq_left e,ite_eq_left h]
    by_cases h4 : m = 4
    · rw [source,ite_eq_left h4,ite_eq_left h4,cOne,hv.2 0 (by decide)]
      rfl
    · simp only [source,h4,ite_false]
      exact ha e.1 m (by omega)
  · have e := mt (he g).mp h
    have low := (wide_slot_bounds hl (lt_of_lt_of_le hg (groups_le _))).1
    unfold regs at low
    rw [ite_eq_right e,ite_eq_right h]
    exact congrArg BitVec.toNat (hf (slot l g+m) (by omega))
theorem step_sem (c : Digest) (p : Proof) (log : Log) {k : Nat} (hk : k < log.length)
    (hq : log[k].1.size < 2^64) (ht : (extractorInput c p log).length ≤ 2^64)
    (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (hp : rd s.M 209 = toWord (posL p.size + 1 + entryOff log k))
    {l g m : Nat} (hl : l < 3) (hg : g < groups l) (hm : m < 5) :
    let t := semXIR (extractorInput c p log).toArray (step l) s
    rd t.M 209 = toWord (posL p.size + 1 + entryOff log (k+1)) ∧
    (rd t.M (slot l g+m)).toNat = update l g m (rd s.M (slot l g+m)).toNat log[k] := by
  let I := (extractorInput c p log).toArray
  let v := semXIR I (visit l) s
  have hv : Inv v.M := inv_sem I (visit_static l).1 hs
  have hp' : rd v.M 209 = toWord (posL p.size + 1 + entryOff log k) :=
    (frame I _ s (visit_static l).1 hs 209 (by decide) (untouched l _ (by decide) (by decide))).trans hp
  have he := tape_entries_end4 c p log (pL := posL p.size) rfl
  have ho := entryOff_lt log hk le_rfl
  have hq' := (getD_toArray _ _).trans (tape_entry4 c p log (pL := posL p.size) rfl hk)
  have low := (wide_slot_bounds hl (lt_of_lt_of_le hg (groups_le _))).1
  dsimp only [step,semXIR_seq]
  constructor
  · rw [skip_sem I v hv 5 hp' (by omega) hq' hq,entryOff_succ log hk,qWords]
    exact congrArg toWord (by clear * - hk; omega)
  · rw [hframe I _ v (skip_static 5).2.1 _ (by omega)]
    exact visit_log c p log hk hq ht s hs hz hp hl hg hm
theorem prefix_sem (c : Digest) (p : Proof) (log : Log)
    (hq : ∀ e ∈ log, e.1.size < 2^64) (ht : (extractorInput c p log).length ≤ 2^64)
    (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (hp : rd s.M 209 = toWord (posL p.size + 1))
    {l g m : Nat} (hl : l < 3) (hg : g < groups l) (hm : m < 5)
    (k : Nat) (hk : k ≤ log.length) :
    let t := iterL (semXIR (extractorInput c p log).toArray (step l)) 207 k s
    rd t.M 209 = toWord (posL p.size + 1 + entryOff log k) ∧
    (rd t.M (slot l g+m)).toNat =
      (log.take k).foldl (update l g m) (rd s.M (slot l g+m)).toNat := by
  let I := (extractorInput c p log).toArray
  have high := (wide_slot_bounds hl (lt_of_lt_of_le hg (groups_le _))).1
  unfold regs at high
  induction k with
  | zero => simpa [iterL,entryOff] using hp
  | succ k ih =>
    let t := iterL (semXIR I (step l)) 207 k s
    have hi : Inv t.M := iterL_inv (by decide)
      (fun _ h => inv_sem I (step_static l).1 h) k s hs
    have hsize : XB.mem6B ≤ t.M.size := by
      unfold t
      rw [size_iterL (fun u => size_sem I (step l) u)]
      exact hz
    obtain ⟨hc,hr⟩ := ih (by omega)
    have hlt : k < log.length := hk
    obtain ⟨hc',hr'⟩ := step_sem c p log hlt (hq _ (List.getElem_mem hlt)) ht t hi hsize hc hl hg hm
    dsimp only
    rw [iterL_succ',rd_decS (by decide),rd_decS (by omega),
      List.take_succ_eq_append_getElem hlt,List.foldl_append,List.foldl_cons,List.foldl_nil,← hr]
    exact ⟨hc',hr'⟩
theorem run_loop (I : Array Word) (s : St) (a b : XIR) (n : Nat)
    (h : (rd (entryT 207 206 (semXIR I a s).M) 207).toNat = n) :
    semXIR I (.seq a (.loopT 207 206 ⟨0,1,5⟩ b)) s =
    iterL (semXIR I b) 207 n (enter (semXIR I a s)) := by
  subst n
  rfl
theorem init_loop (I : Array Word) (s : St) (a : XIR) (ha : WF a) (lo : Lo a)
    (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size) (j : Nat) (hj : regs ≤ j) :
    let w := enter (semXIR I a s)
    Inv w.M ∧ XB.mem6B ≤ w.M.size ∧ rd w.M 209 = rd (semXIR I a s).M 209 ∧
      rd w.M j = rd s.M j := by
  let v := semXIR I a s
  have hv := inv_sem I ha hs
  have hsize : XB.mem6B ≤ (entryT 207 206 v.M).size := by
    rw [size_entryT]; unfold v; rw [size_sem]; exact hz
  have hw : Inv (entryT 207 206 v.M) :=
    inv_of_frame hv (size_entryT ..) (fun i hi => entryT_frame _ (by omega))
  exact ⟨hw,hsize,entryT_frame _ (by decide),
    (entryT_frame _ (by unfold regs at hj; omega)).trans (hframe I a s lo _ hj)⟩
theorem scan_sem (c : Digest) (p : Proof) (log : Log)
    (hq : ∀ e ∈ log, e.1.size < 2^64) (ht : (extractorInput c p log).length ≤ 2^64)
    (hp : p.size < 2^64) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    {l g m : Nat} (hl : l < 3) (hg : g < groups l) (hm : m < 5) :
    (rd (semXIR (extractorInput c p log).toArray (scan l) s).M (slot l g+m)).toNat =
      log.foldl (update l g m) (rd s.M (slot l g+m)).toNat := by
  let I := (extractorInput c p log).toArray
  let w := enter (semXIR I start s)
  have high := (wide_slot_bounds hl (lt_of_lt_of_le hg (groups_le _))).1
  obtain ⟨hw,hsize,hpos,hslot⟩ := init_loop I s start start_static.1 start_static.2.1 hs hz
    (slot l g+m) (by omega)
  have hc := hpos.trans (start_sem c p log s hs hp ht).1
  have e := (prefix_sem c p log hq ht w hw hsize hc hl hg hm log.length le_rfl).2
  rw [List.take_length] at e
  have n := (count_sem c p log s hs hp ht).1
  rw [scan,run_loop I s start (step l) log.length n]
  exact e.trans (congrArg (fun x : Word => log.foldl (update l g m) x.toNat) hslot)
open Lvm6.Balanced.Wire (preOutput)
open Lvm6.CombinedCert
theorem point_spec (c : Digest) (p : Proof) (log : Log)
    (hq : ∀ e ∈ log, e.1.size < 2^64) (ht : (extractorInput c p log).length ≤ 2^64)
    (hp : p.size < 2^64) (hd : (log.map Prod.fst).Nodup)
    {l j : Nat} (hl : l < 3) (hj : j/4 < groups l) :
    point (preOutput (scan l) (extractorInput c p log)).M l j =
      (lookup log l (j/4)).map (fun e => Wire.le (Wire.bytes e.2) (8*(j%4)) 8) := by
  let x := extractorInput c p log
  obtain ⟨hi,hz,h0⟩ := initial_spec x
  have high := (wide_slot_bounds hl (lt_of_lt_of_le hj (groups_le _))).1
  have hw (m : Nat) (hm : m < 5) : (rd (preOutput (scan l) x).M (slot l (j/4)+m)).toNat =
      match lookup log l (j/4) with
      | none => 0
      | some e => if m = 4 then 1 else Wire.le (Wire.bytes e.2) (8*m) 8 := by
    have he := scan_sem c p log hq ht hp (initial x) hi hz hl hj hm
    rw [h0 _ (by omega),fold_lookup _ _ _ _ hd] at he
    exact he
  unfold point
  rw [hw 4 (by decide),hw (j%4) (by omega)]
  cases lookup log l (j/4) <;> simp [show j%4 ≠ 4 by omega]
end Lvm6.Balanced.PublicScan
namespace Packed674.Layer
open RecursionFast Lvm6.Balanced Lvm6.Balanced.PublicScan
open _root_.Trial.Entry.Opening (sites)
theorem public_groups (l : Layer) : 4 * groups l.idx = sites l := by cases l <;> decide
theorem extract_public_point (c : Digest) (π : Proof) (log : Log)
    (hq : ∀ e ∈ log, e.1.size < 2^64) (ht : (extractorInput c π log).length ≤ 2^64)
    (hp : π.size < 2^64) (hd : (log.map Prod.fst).Nodup)
    (l : Layer) (j : Nat) (hj : j < sites l) :
    JointScan.point (Wire.preOutput (scan l.idx) (extractorInput c π log)).M l.idx j =
      (l.point j).runLog log := by
  have hl : l.idx < 3 := by cases l <;> decide
  have hg : j/4 < groups l.idx := by
    have := public_groups l; omega
  rw [point_spec c π log hq ht hp hd hl hg,point,request_eq,OProg.runLog]
  unfold lookup
  change _ = (log.find? (fun e => decide (e.1 = request l.idx (j/4)))).bind _
  cases log.find? (fun e => decide (e.1 = request l.idx (j/4))) with
  | none => rfl
  | some e => simp only [Option.bind_some,Option.map_some,OProg.runLog,
      little_eq e.2 (8*(j%4)) (by omega)]
end Packed674.Layer
end
section
namespace Lvm6.Balanced.PublicScan
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.CompactB Lvm6.X Lvm6.CombinedCert
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7000
def AwayFrom (l z : Nat) := regs ≤ z ∧ (z < base l ∨ base l + 2^25 ≤ z)
theorem deposit_frame (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    {l z : Nat} (hl : l < 3) (free : AwayFrom l z) :
    rd (semXIR I (deposit l) s).M z = rd s.M z := by
  obtain ⟨high,away⟩ := free
  unfold regs at high
  let a := (rd s.M 212).toNat
  have ha : rd s.M 212 = toWord a := by simp [toWord,a]
  let t := semXIR I (.blk (inRange l)) s
  have ht : Inv t.M := inv_sem I (by simp [WF,inRange,Prim.dst]) hs
  have hr : rd t.M = kcEval (inRange l) (rd s.M) :=
    kc_blk_rd (by simp [inRange,Prim.dst]) I s hs.1
  have hf (i : Nat) (hi : i ≠ 219) : rd t.M i = rd s.M i := by
    rw [hr]; simp [inRange,kcEval,kcStep,upd,hi]
  have hc : rd t.M 219 = if a < groups l then 1 else 0 := by
    rw [hr]
    have lim := groups_le l
    simp [inRange,kcEval,kcStep,upd,XOp.eval,BitVec.lt_def,toNat_toWord
      (show groups l < 2^64 by omega),a]
  have branch (r : Nat) (x y : XIR) (v : St) :
      semXIR I (.ite r x y) v = if rd v.M r = 0 then semXIR I y v else semXIR I x v := rfl
  rw [deposit,branch]
  by_cases h : rd s.M 218 = 0
  · rw [ite_eq_left h,semXIR_seq,branch,hc]
    by_cases h' : a < groups l
    · have htz : XB.mem6B ≤ t.M.size := by unfold t; rw [size_sem]; exact hz
      have hw := (wide_put_sem I t ht htz hl (lt_of_lt_of_le h' (groups_le _)) (n := 5)
          le_rfl ((hf _ (by decide)).trans ha)).2 z (by unfold cTmp; omega) (by omega) (by omega)
      simp only [h',ite_true,show (1 : Word) ≠ 0 by decide,ite_false]
      have lim := groups_le l
      rw [hw,ite_eq_right (by unfold slot; omega)]
      exact hf z (by omega)
    · simp only [h',ite_false,ite_true]
      exact hf z (by omega)
  · rw [ite_eq_right h]; rfl
theorem step_frame (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    {l z : Nat} (hl : l < 3) (free : AwayFrom l z) :
    rd (semXIR I (step l) s).M z = rd s.M z := by
  let v := semXIR I (readGroup l) s
  have hv : Inv v.M := inv_sem I (readGroup_static l).1 hs
  have hz' : XB.mem6B ≤ v.M.size := by unfold v; rw [size_sem]; exact hz
  rw [step,semXIR_seq,hframe I _ _ (skip_static 5).2.1 z free.1,visit,semXIR_seq,
    deposit_frame I v hv hz' hl free,hframe I _ s (readGroup_static l).2.1 z free.1]
theorem iter_frame (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    {l z : Nat} (hl : l < 3) (free : AwayFrom l z) (n : Nat) :
    rd (iterL (semXIR I (step l)) 207 n s).M z = rd s.M z := by
  induction n with
  | zero => rfl
  | succ k ih =>
    let t := iterL (semXIR I (step l)) 207 k s
    have hi : Inv t.M := iterL_inv (by decide)
      (fun _ h => inv_sem I (step_static l).1 h) k s hs
    have hsize : XB.mem6B ≤ t.M.size := by
      unfold t
      rw [size_iterL (fun u => size_sem I (step l) u)]
      exact hz
    have h := free.1
    rw [iterL_succ',rd_decS (by unfold regs at h; omega),step_frame I t hi hsize hl free]
    exact ih
theorem scan_frame (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    {l z : Nat} (hl : l < 3) (free : AwayFrom l z) :
    rd (semXIR I (scan l) s).M z = rd s.M z := by
  obtain ⟨hw,hsize,_,hslot⟩ := Lvm6.Balanced.PublicScan.init_loop I s start start_static.1 start_static.2.1 hs hz z free.1
  rw [scan,Lvm6.Balanced.PublicScan.run_loop I s start (step l) _ rfl]
  exact (iter_frame I _ hw hsize hl free _).trans hslot
end Lvm6.Balanced.PublicScan
section ScopePackedScanLive
namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.Balanced Lvm6.Balanced.PublicScan
open Layer Adaptive.DensePruning
open scoped Classical
set_option maxRecDepth 5000
variable {c : Digest} {π : Proof} {L : Log} {k : Fin 3}
theorem public_scan_exact (r : Reader c π L) (hp : π.size < 2^64) (hd : (L.map Prod.fst).Nodup)
    (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (clear : ∀ g < groups k.val, rd s.M (JointScan.slot k.val g + 4) = 0) (j : Packed674.Opening76Domain.Position k) :
    JointScan.point (semXIR (extractorInput c π L).toArray (scan k.val) s).M k.val j.val =
      ((tree k).point j.val).runLog L := by
  have hi : (tree k).idx = k.val := by fin_cases k <;> decide
  have hj : j.val < _root_.Trial.Entry.Opening.sites (tree k) := lt_of_lt_of_eq j.isLt (by fin_cases k <;> decide)
  have hg : j.val/4 < groups k.val := by
    have := j.isLt
    rw [← hi]; have := Layer.public_groups (tree k); omega
  rw [← Layer.extract_public_point c π L r.dom.hq r.dom.ht hp hd (tree k) j.val hj,hi,
    point_spec c π L r.dom.hq r.dom.ht hp hd k.isLt hg]
  unfold JointScan.point
  rw [scan_sem c π L r.dom.hq r.dom.ht hp s hs hz k.isLt hg (by decide : 4 < 5),
    scan_sem c π L r.dom.hq r.dom.ht hp s hs hz k.isLt hg (by omega : j.val%4 < 5),
    fold_lookup _ _ _ _ hd,fold_lookup _ _ _ _ hd,clear _ hg]
  cases lookup L k.val (j.val/4) <;> simp [show j.val%4 ≠ 4 by omega]
end Packed674.Machine
end ScopePackedScanLive
namespace Packed674.Machine.Cascade
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced RowFold Adaptive.DensePruning Layer PublicScan
open LeanVM.Parameters LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000
variable {c : Digest} {π : Proof} {L : Log} {r : Reader c π L} {e : Fin 3 → Array (FE2 × FE2)}
  {M N : Mem} {n m : Nat} {k : Fin 3}
def public_Held (n m z : Nat) : Prop :=
  z = pLSlot ∨ XB.mem6B ≤ z ∨ (2^32 ≤ z ∧ z < JointScan.base m) ∨
    (headerAddr 0 ≤ z ∧ z < headerAddr 0 + 8*n) ∨
    (challenge 0 0 ≤ z ∧ z < RowFold.coeffBase)
def public_Fixed (n m : Nat) (M N : Mem) := ∀ z, public_Held n m z → rd N z = rd M z
def public_Clear (k : Fin 3) (M : Mem) :=
  ∀ g < groups k.val, rd M (JointScan.slot k.val g + 4) = 0
structure public_Carry (n m : Nat) (r : Reader c π L) (e : Fin 3 → Array (FE2 × FE2)) (M : Mem) : Prop where
  mem : XB.mem6B ≤ M.size
  roots : ∀ i : Fin 3, i.val < n → BeforeRoot i r M
  clear : ∀ i : Fin 3, i.val < m → public_Clear i M
  first : Challenges 0 (e 0) M
  middle : Challenges 1 (e 1) M
  last : Challenges 2 (e 2) M
theorem public_Held.bounds {z : Nat} (a : public_Held n m z) (hn : n ≤ 3) (hm : m ≤ 3) :
    regs ≤ z ∧ (z < RowFold.coeffBase ∨ XB.mem6B ≤ z) ∧ Persistent z := by
  unfold public_Held at a
  unfold Persistent
  have b : regs ≤ pLSlot ∧ pLSlot < 2^32 ∧ 2^32 < Rows.countAddr ∧
      JointScan.base 3 ≤ Rows.countAddr ∧ Rows.positions+65554 ≤ headerAddr 0 ∧
      headerAddr 0 + 24 ≤ challenge 0 0 ∧ challenge 0 0 < RowFold.coeffBase ∧
      Rows.countAddr < headerAddr 0 ∧ Rows.countAddr < RowFold.coeffBase ∧ RowFold.coeffBase ≤ Samples.base ∧
      Samples.base < XB.mem6B := by decide
  unfold JointScan.base at a b
  omega
theorem public_Fixed.challenges {cs : Array (FE2 × FE2)} (f : public_Fixed n m M N)
    (a : Challenges k cs M) : Challenges k cs N := by
  refine ⟨a.1,fun j hj => ?_⟩
  have lo : challenge 0 0 ≤ challenge k j := by unfold challenge; simp; omega
  have hi : challenge k j + 3 < RowFold.coeffBase := by
    unfold challenge RowFold.coeffBase
    have := k.isLt
    have lim : rounds k = 4 := by fin_cases k <;> decide
    omega
  have h (z : Nat) (l : challenge k j ≤ z) (u : z ≤ challenge k j + 3) :=
    f z (.inr (.inr (.inr (.inr ⟨by omega,by omega⟩))))
  exact ⟨(rdE2_of_frame (h _ (by omega) (by omega)) (h _ (by omega) (by omega))).trans (a.2 j hj).1,
    (rdE2_of_frame (h _ (by omega) (by omega)) (h _ (by omega) (by omega))).trans (a.2 j hj).2⟩
theorem public_Carry.keep {n' m' : Nat} (a : public_Carry n m r e M) (hn : n' ≤ n) (hm : m' ≤ m)
    (sz : N.size = M.size) (f : public_Fixed n' m' M N) : public_Carry n' m' r e N := by
  have hz : XB.mem6B ≤ N.size := sz.symm ▸ a.mem
  refine ⟨hz,?_,?_,f.challenges a.first,f.challenges a.middle,f.challenges a.last⟩
  · intro l hl
    have p := a.roots l (hl.trans_le hn)
    refine ⟨hz,p.base,p.slot,(f _ (.inl p.slot)).trans p.ptr,?_,?_⟩
    · intro i hi
      exact (f _ (.inr (.inl (by rw [p.base]; omega)))).trans (p.index i hi)
    · exact (f _ (.inr (.inr (.inr (.inl (by unfold headerAddr; simp; omega)))))).trans p.sep
  · intro l hl g hg
    have hg' := hg.trans_le (groups_le _)
    exact (f _ (.inr (.inr (.inl (by unfold JointScan.slot JointScan.base; omega))))).trans
      (a.clear l (hl.trans_le hm) g hg)
theorem public_Carry.retain (a : public_Carry k.val k.val r e M) (sz : N.size = M.size)
    (h : Retains M N) : public_Carry k.val k.val r e N :=
  a.keep le_rfl le_rfl sz fun z hz => h z (hz.bounds k.isLt.le k.isLt.le).2.2
theorem InitFrame.public_points {M N : Mem} (frame : InitFrame M N) (k : Fin 3) (j : Packed674.Opening76Domain.Position k) :
    JointScan.point N k.val j.val = JointScan.point M k.val j.val := by
  have b : j.val < 23592960 := lt_of_lt_of_le j.isLt (by fin_cases k <;> decide)
  have f (i : Nat) (hi : i ≤ 4) :
      rd N (JointScan.slot k.val (j.val / 4) + i) = rd M (JointScan.slot k.val (j.val / 4) + i) := by
    have := k.isLt
    apply frame <;> unfold JointScan.slot JointScan.base <;> omega
  unfold JointScan.point
  rw [f 4 le_rfl,f (j.val%4) (by omega)]
structure public_Start (k : Fin 3) (r : Reader c π L) (e : Fin 3 → Array (FE2 × FE2)) (M : Mem) : Prop where
  carry : public_Carry (k.val+1) k.val r e M
  points : ∀ j : Packed674.Opening76Domain.Position k, JointScan.point M k.val j.val = ((Machine.tree k).point j.val).runLog L
theorem public_scan_layer (k : Fin 3) (s : St) (inv : X.Inv s.M) (hp : π.size < 2^64)
    (a : public_Carry (k.val+1) (k.val+1) r e s.M) :
    let t := semXIR (crTape c π L) (scan k.val) s
    X.Inv t.M ∧ public_Start k r e t.M ∧ OutputFrame s.M t.M := by
  have f := fun z (h : AwayFrom k.val z) => scan_frame (crTape c π L) s inv a.mem k.isLt h
  have b : JointScan.base k.val + 2^25 ≤ headerAddr 0 ∧
      headerAddr 0 ≤ challenge 0 0 ∧ headerAddr 0 ≤ XB.mem6B ∧
      pLSlot < JointScan.base k.val ∧ headerAddr 0 ≤ Decoder.outputBase ∧
      regs ≤ Decoder.outputBase := by fin_cases k <;> decide
  refine ⟨inv_sem _ (scan_static _).1 inv,⟨a.keep le_rfl (by omega) (size_sem ..) ?_,
    public_scan_exact r hp r.unique s inv a.mem (a.clear k (by omega))⟩,?_⟩
  · intro z hz
    have hr := (hz.bounds k.isLt k.isLt.le).1
    unfold public_Held at hz
    exact f z ⟨hr,by omega⟩
  · intro z hz _
    exact f z ⟨by omega,.inr (by omega)⟩
end Packed674.Machine.Cascade
end
