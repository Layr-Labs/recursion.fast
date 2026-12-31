import PrivateLayer
import Batteries.Tactic.OpenPrivate
open private Lvm6.Balanced.JointScan.init_loop from SharedScan
open private Lvm6.Balanced.JointScan.run_loop from SharedScan
namespace Lvm6.Balanced.JointScan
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
      have hw := (put_sem I t ht htz hl (lt_of_lt_of_le h' (groups_le _)) (n := 5)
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
  obtain ⟨hw,hsize,_,hslot⟩ := Lvm6.Balanced.JointScan.init_loop I s start start_static.1 start_static.2.1 hs hz z free.1
  rw [scan,Lvm6.Balanced.JointScan.run_loop I s start (step l) _ rfl]
  exact (iter_frame I _ hw hsize hl free _).trans hslot

end Lvm6.Balanced.JointScan

section ScopePackedScanLive

namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.Balanced Lvm6.Balanced.JointScan
open Layer Adaptive.DensePruning
open scoped Classical
set_option maxRecDepth 5000

variable {c : Digest} {π : Proof} {L : Log} {k : Fin 3}

-- Only the presence flags need initialization. Stale data limbs are harmless.
theorem trial_scan_exact (r : Reader c π L) (hp : π.size < 2^64) (hd : (L.map Prod.fst).Nodup)
    (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (clear : ∀ g < groups k.val, rd s.M (JointScan.slot k.val g + 4) = 0) (j : Packed674.Columns14.JointDomain.Position k) :
    JointScan.point (semXIR (extractorInput c π L).toArray (scan k.val) s).M k.val j.val =
      ((tree k).point j.val).runLog L := by
  have hi : (tree k).idx = k.val := by fin_cases k <;> decide
  have hj : j.val < Columns14.Trial.sites (tree k) := lt_of_lt_of_eq j.isLt (by fin_cases k <;> decide)
  have hg : j.val/4 < groups k.val := by
    have := j.isLt
    rw [← hi]; have := Layer.trial_groups (tree k); omega
  rw [← Layer.extract_trial_point c π L r.dom.hq r.dom.ht hp hd (tree k) j.val hj,hi,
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
open Lvm6.Balanced RowFold Adaptive.DensePruning Layer JointScan
open LeanVM.Parameters LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

variable {c : Digest} {π : Proof} {L : Log} {r : Reader c π L} {e : BEEP.Execution}
  {M N : Mem} {n m : Nat} {k : Fin 3}

-- n unread headers and m unscanned domains remain in reverse execution order.
def trial_Held (n m z : Nat) : Prop :=
  z = pLSlot ∨ XB.mem6B ≤ z ∨ (2^32 ≤ z ∧ z < JointScan.base m) ∨
    (headerAddr 0 ≤ z ∧ z < headerAddr 0 + 8*n) ∨
    (challenge 0 0 ≤ z ∧ z < RowFold.coeffBase)

def trial_Fixed (n m : Nat) (M N : Mem) := ∀ z, trial_Held n m z → rd N z = rd M z

def trial_Clear (k : Fin 3) (M : Mem) :=
  ∀ g < groups k.val, rd M (JointScan.slot k.val g + 4) = 0

structure trial_Carry (n m : Nat) (r : Reader c π L) (e : BEEP.Execution) (M : Mem) : Prop where
  mem : XB.mem6B ≤ M.size
  roots : ∀ i : Fin 3, i.val < n → BeforeRoot i r M
  clear : ∀ i : Fin 3, i.val < m → trial_Clear i M
  first : Challenges 0 e.first.block.challenges M
  middle : Challenges 1 e.middle.block.challenges M
  last : Challenges 2 e.last.challenges M

theorem trial_Held.bounds {z : Nat} (a : trial_Held n m z) (hn : n ≤ 3) (hm : m ≤ 3) :
    regs ≤ z ∧ (z < RowFold.coeffBase ∨ XB.mem6B ≤ z) ∧ Persistent z := by
  unfold trial_Held at a
  unfold Persistent
  have b : regs ≤ pLSlot ∧ pLSlot < 2^32 ∧ 2^32 < Rows.countAddr ∧
      JointScan.base 3 ≤ Rows.countAddr ∧ Rows.positions+65554 ≤ headerAddr 0 ∧
      headerAddr 0 + 24 ≤ challenge 0 0 ∧ challenge 0 0 < RowFold.coeffBase ∧
      Rows.countAddr < headerAddr 0 ∧ Rows.countAddr < RowFold.coeffBase ∧ RowFold.coeffBase ≤ Samples.base ∧
      Samples.base < XB.mem6B := by decide
  unfold JointScan.base at a b
  omega

theorem trial_Fixed.challenges {cs : Array (FE2 × FE2)} (f : trial_Fixed n m M N)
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

theorem trial_Carry.keep {n' m' : Nat} (a : trial_Carry n m r e M) (hn : n' ≤ n) (hm : m' ≤ m)
    (sz : N.size = M.size) (f : trial_Fixed n' m' M N) : trial_Carry n' m' r e N := by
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

theorem trial_Carry.retain (a : trial_Carry k.val k.val r e M) (sz : N.size = M.size)
    (h : Retains M N) : trial_Carry k.val k.val r e N :=
  a.keep le_rfl le_rfl sz fun z hz => h z (hz.bounds k.isLt.le k.isLt.le).2.2

theorem InitFrame.trial_points {M N : Mem} (frame : InitFrame M N) (k : Fin 3) (j : Packed674.Columns14.JointDomain.Position k) :
    JointScan.point N k.val j.val = JointScan.point M k.val j.val := by
  have b : j.val < 2^24 := lt_of_lt_of_le j.isLt (by fin_cases k <;> decide)
  have f (i : Nat) (hi : i ≤ 4) :
      rd N (JointScan.slot k.val (j.val / 4) + i) = rd M (JointScan.slot k.val (j.val / 4) + i) := by
    have := k.isLt
    apply frame <;> unfold JointScan.slot JointScan.base <;> omega
  unfold JointScan.point
  rw [f 4 le_rfl,f (j.val%4) (by omega)]

structure trial_Start (k : Fin 3) (r : Reader c π L) (e : BEEP.Execution) (M : Mem) : Prop where
  carry : trial_Carry (k.val+1) k.val r e M
  points : trial_Points k L M

theorem trial_scan_layer (k : Fin 3) (s : St) (inv : X.Inv s.M) (hp : π.size < 2^64)
    (a : trial_Carry (k.val+1) (k.val+1) r e s.M) :
    let t := semXIR (crTape c π L) (scan k.val) s
    X.Inv t.M ∧ trial_Start k r e t.M ∧ OutputFrame s.M t.M := by
  have f := fun z (h : AwayFrom k.val z) => scan_frame (crTape c π L) s inv a.mem k.isLt h
  have b : JointScan.base k.val + 2^25 ≤ headerAddr 0 ∧
      headerAddr 0 ≤ challenge 0 0 ∧ headerAddr 0 ≤ XB.mem6B ∧
      pLSlot < JointScan.base k.val ∧ headerAddr 0 ≤ Decoder.outputBase ∧
      regs ≤ Decoder.outputBase := by fin_cases k <;> decide
  refine ⟨inv_sem _ (scan_static _).1 inv,⟨a.keep le_rfl (by omega) (size_sem ..) ?_,
    trial_scan_exact r hp r.unique s inv a.mem (a.clear k (by omega))⟩,?_⟩
  · intro z hz
    have hr := (hz.bounds k.isLt k.isLt.le).1
    unfold trial_Held at hz
    exact f z ⟨hr,by omega⟩
  · intro z hz _
    exact f z ⟨by omega,.inr (by omega)⟩

end Packed674.Machine.Cascade
