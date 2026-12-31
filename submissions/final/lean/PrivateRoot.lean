import PrivatePath

namespace Packed674.Layer
open RecursionFast Lvm.FS Lvm.X Lvm.Bip Multiproof.TruncatedMerkle Packed674.Machine
set_option maxRecDepth 5000
variable {L : Log} {l : Layer} {root : Digest}
structure TrialRoot (l : Layer) (L : Log) (root : Digest) (j : Fin L.length) : Prop where
  query : ∃ a b, L[j.val] = (Columns14.Trial.pair l 1 a b,root)
  successor : j.val+1 < L.length
  unique : ∀ i : Fin L.length, L[i.val].2 = root → i = j

variable {j : Fin L.length}

theorem TrialRoot.early (e : TrialRoot l L root j) (q : ByteArray) (mem : (q,root) ∈ L) :
    (q,root) ∈ L.take (j.val+1) := by
  obtain ⟨k,hk,eq⟩ := List.mem_iff_getElem.mp mem
  have same := congrArg Fin.val (e.unique ⟨k,hk⟩ (congrArg Prod.snd eq))
  have lt : k < (L.take (j.val+1)).length := by simp; dsimp at same; omega
  exact List.mem_iff_getElem.mpr ⟨k,lt,by rwa [List.getElem_take]⟩

theorem TrialRoot.position (e : TrialRoot l L root j) (start : Nat) :
    posE4 start L (j.val+1) = posE4 start L j.val + 14 := by
  obtain ⟨a,b,he⟩ := e.query
  have len : (Columns14.Trial.pair l 1 a b).size = 69 := by
    have size (d : Digest) : (ByteArray.mk d.toArray).size = 32 := d.size_toArray
    have hsz : (Columns14.Trial.header l 1).size = 5 := by simp [Columns14.Trial.header,ByteArray.size]
    simp only [Columns14.Trial.pair,ByteArray.size_append,size,hsz]
  rw [posE4,posE4,entryOff_succ L j.isLt,he,qWords]
  simp only [len]
  omega

end Packed674.Layer


namespace Packed674.Layer
open RecursionFast Lvm.FS Lvm.X Lvm.Bip Multiproof.TruncatedMerkle Packed674.Machine
set_option maxRecDepth 5000
variable {L : Log} {l : Layer} {root : Digest} {j : Fin L.length}

theorem TrialRoot.clear (e : TrialRoot l L root j) (q : ByteArray) :
    ¬ l.trial_Competing 1 (L.take j.val) q root := by
  rintro ⟨q',d,mem,_,_,_,eq⟩
  rw [show Columns14.Trial.width l 1 = 32 from rfl,trimMchg_32,trimMchg_32] at eq
  subst d
  obtain ⟨k,hk,h⟩ := List.mem_iff_getElem.mp mem
  rw [List.length_take] at hk
  rw [List.getElem_take] at h
  have same := congrArg Fin.val (e.unique ⟨k,by omega⟩ (congrArg Prod.snd h))
  dsimp at same
  omega

def bitRootSearch (l : Layer) (base slot : Nat) : XIR :=
  .seq (l.fetch (Columns14.Trial.depth l) (l.trialTag 1) 0 base slot)
    (.blk [.const crK (toWord 14),.op .add crSep crX crK])

theorem bitRootSearch_static (l : Layer) (base slot t : Nat) :
    let a := l.bitRootSearch base slot
    WF a ∧ LoK a ∧ NoLoopT a ∧ hasOut a = false ∧
    sizeIR a ≤ 30 + lookMchgDynSize 0 ∧ cost a t ≤ 30 + lookMchgDynCost 0 := by
  obtain ⟨wf,lo,n,o,sz,ct⟩ := fetch_static l (Columns14.Trial.depth l) (l.trialTag 1) 0 base slot t
  simp +decide [bitRootSearch,WF,LoK,NoLoopT,hasOut,wf,lo,n,o,crK,crSep,sizeIR,cost,sz,ct,blkSteps]

set_option maxHeartbeats 200000 in
theorem TrialRoot.search {c : Digest} {π : Proof} (e : TrialRoot l L root j)
    (r : Reader c π L) (bound : j.val < r.cutoff) (s : St)
    (ready : Ready r (Columns14.Trial.leaf l 0) s) (ht : target s = lanes root) :
    let t := semXIR (crTape c π L) (l.bitRootSearch r.base r.slot) s
    Inv t.M ∧ rd t.M crSep = toWord (posE4 r.start L (j.val+1)) ∧
      ∀ a, regs ≤ a → rd t.M a = rd s.M a := by
  dsimp only
  obtain ⟨a,b,he⟩ := e.query
  let q := ByteArray.mk (trimMchg (Columns14.Trial.width l (2*1)) a).toArray ++ ByteArray.mk (trimMchg (Columns14.Trial.width l (2*1)) b).toArray
  have big : 1 < (Columns14.Trial.sites l) := by cases l <;> decide
  have len : q.size = if 1 < (Columns14.Trial.sites l) then 64 else l.payloadSize := by
    have size (d : Digest) : (ByteArray.mk d.toArray).size = 32 := d.size_toArray
    simp only [q,ByteArray.size_append,size,ite_eq_left big]
  have key : L[j.val].1 = q ++ Columns14.Trial.header l 1 := by rw [he]; rfl
  have digest : L[j.val].2 = root := congrArg Prod.snd he
  have rootTarget : target s = lanes (trimMchg (Columns14.Trial.width l 1) L[j.val].2) := by
    rw [digest,show Columns14.Trial.width l 1 = 32 from rfl,trimMchg_32]; exact ht
  have clear : ¬ l.trial_Competing 1 (L.take j.val) (q ++ Columns14.Trial.header l 1) L[j.val].2 := by rw [digest]; exact e.clear _
  have fetch := trial_fetch_exact l r s 0 (Columns14.Trial.depth l) 1 (by omega) (by cases l <;> decide)
    (by cases l <;> decide) ready (l.trialTag 1) rfl 0 (by rw [ite_eq_left big])
    j.val bound q key len rootTarget clear
  let I := crTape c π L
  let v := semXIR I (l.fetch (Columns14.Trial.depth l) (l.trialTag 1) 0 r.base r.slot) s
  have hv : Inv v.M := fetch.1.inv
  have hx : rd v.M crX = toWord (posE4 r.start L j.val) := fetch.2.1
  obtain ⟨wf,lo,_⟩ := bitRootSearch_static l r.base r.slot 0
  refine ⟨inv_sem I wf ready.inv,?_,hframeK I _ s lo⟩
  rw [bitRootSearch,semXIR_seq,e.position]
  exact add14 I v hv _ hx

end Packed674.Layer
namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Multiproof.TruncatedMerkle
set_option maxRecDepth 5000

def bitFindCut (k : Fin 3) : XIR :=
  .seq ((tree k).bitRootSearch XB.mem6B pLSlot) (saveCut k)

theorem bitFindCut_static (k : Fin 3) (t : Nat) :
    SafeStage (bitFindCut k) ∧ hasOut (bitFindCut k) = false ∧
    sizeIR (bitFindCut k) ≤ 40 + lookMchgDynSize 0 ∧ cost (bitFindCut k) t ≤ 40 + lookMchgDynCost 0 := by
  obtain ⟨wf,_,nl,o,sz,ct⟩ := bitRootSearch_static (tree k) XB.mem6B pLSlot t
  have hw : WF (bitFindCut k) ∧ NoLoopT (bitFindCut k) := by
    exact ⟨⟨wf,by simp +decide [saveCut,WF,Prim.dst]⟩,nl,by simp [saveCut,NoLoopT]⟩
  refine ⟨⟨hw.1,fun _ _ _ s _ _ _ _ _ => boundsOk_of_noLoopT' hw.2 s⟩,?_⟩
  simp [bitFindCut,saveCut,hasOut,o,sizeIR,cost,blkSteps] at *
  omega

variable {c : Digest} {π : Proof} {L : Log} {root : Digest} {k : Fin 3} {j : Fin L.length}

theorem bitFindCut_sem (r : Reader c π L) (entry : TrialRoot (tree k) L root j)
    (bound : j.val < r.cutoff) (s : St) (ready : Ready r (Columns14.Trial.leaf (tree k) 0) s)
    (ht : Layer.target s = lanes root) (base : r.base = XB.mem6B) (slot : r.slot = pLSlot)
    (mem : XB.mem6B ≤ s.M.size) (stored : storedRoot k s.M = lanes root) :
    let t := semXIR (crTape c π L) (bitFindCut k) s
    X.Inv t.M ∧ Staged k {r with cutoff := j.val+1, hc := entry.successor} root t.M ∧
      ∀ a, regs ≤ a → a ≠ headerAddr k → rd t.M a = rd s.M a := by
  let I := crTape c π L
  let v := semXIR I ((tree k).bitRootSearch r.base r.slot) s
  obtain ⟨hv,sep,fr⟩ := entry.search r bound s ready ht
  obtain ⟨inv,hdr,keep⟩ := saveCut_sem k I v hv (by simpa [v] using mem)
  have frame (a : Nat) (ha : regs ≤ a) (ne : a ≠ headerAddr k) :=
    (keep a ha ne).trans (fr a ha)
  dsimp only
  rw [bitFindCut,semXIR_seq,← base,← slot]
  refine ⟨inv,⟨by simpa only [size_sem] using mem,base,slot,?_,?_,hdr.trans sep,?_⟩,frame⟩
  · exact (frame r.slot r.hs (by rw [slot]; fin_cases k <;> decide)).trans ready.ptr
  · intro a ha
    have low : headerAddr k < r.base := by rw [base]; fin_cases k <;> decide
    exact (frame (r.base+a) (r.hb.trans (Nat.le_add_right ..)) (by omega)).trans (ready.ix a ha)
  · have hb := (header_bounds k).2.2.2
    unfold storedRoot at stored ⊢
    rw [frame _ (by omega) (by omega),frame _ (by omega) (by omega),
      frame _ (by omega) (by omega),frame _ (by omega) (by omega)]
    exact stored

end Packed674.Machine

namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Multiproof.TruncatedMerkle
open Lvm6.Balanced.Rows (cursor)
set_option maxRecDepth 7000
set_option maxHeartbeats 450000

def bitBeginRoot (k : Fin 3) : XIR :=
  .seq (.blk [.const cursor 0]) (.seq (prime k) (tree k).trial_prepare)

theorem bitBeginRoot_static (k : Fin 3) (t : Nat) :
    WF (bitBeginRoot k) ∧ LoK (bitBeginRoot k) ∧ NoLoopT (bitBeginRoot k) ∧ hasOut (bitBeginRoot k) = false ∧
    sizeIR (bitBeginRoot k) ≤ 72 ∧ cost (bitBeginRoot k) t ≤ 72 := by
  obtain ⟨wf,lo,n,o,sz,ct,_⟩ := prime_static k t
  obtain ⟨a,b,c,d,e,f,_⟩ := trial_prepare_static (tree k) t
  refine ⟨⟨by simp +decide [WF],wf,a⟩,⟨by simp +decide [LoK],lo,b⟩,
    ⟨trivial,n,c⟩,?_,?_,?_⟩
  · simp [bitBeginRoot,hasOut,o,d]
  · simp [bitBeginRoot,sizeIR,e,blkSteps]; omega
  · simp [bitBeginRoot,cost,f,blkSteps]; omega

variable {c : Digest} {pi : Proof} {L : Log} {root : Digest} {k : Fin 3} {r : Reader c pi L}

theorem bitBeginRoot_sem (s : St) (hs : X.Inv s.M) (st : Staged k r root s.M) :
    let t := semXIR (crTape c pi L) (bitBeginRoot k) s
    Ready r (Columns14.Trial.leaf (tree k) 0) t ∧ Layer.target t = Multiproof.TruncatedMerkle.lanes root ∧
      Staged k r root t.M := by
  let I := crTape c pi L
  let a := XIR.blk [.const cursor 0]
  let u := semXIR I a s
  obtain ⟨wf,lo,_⟩ := bitBeginRoot_static k 0
  have hu : X.Inv u.M := inv_sem I wf.1 hs
  have st' : Staged k r root u.M := st.keep (size_sem ..) (fun i hi _ => hframeK I a s lo.1 i hi)
  have hc : rd u.M cursor = toWord 0 := by
    unfold u a
    rw [kc_blk_rd (by simp [Prim.dst,cursor]) I s hs.1]
    simp [kcEval,kcStep,upd,cursor,toWord]
  obtain ⟨ready,digest,_⟩ := trial_prepared (tree k) r root 0 _ (prime_sem I u hu st' 0 hc)
    (by cases tree k <;> decide)
  refine ⟨?_,?_,st.keep (size_sem ..) (fun i hi _ => hframeK I _ s lo i hi)⟩
  · rw [bitBeginRoot,semXIR_seq,semXIR_seq]; exact ready
  · rw [bitBeginRoot,semXIR_seq,semXIR_seq]; exact digest

end Packed674.Machine
namespace Packed674.Columns14.Tagged
open Packed674.Columns14.JointInput
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Multiproof.TruncatedMerkle LeanVM.Parameters Lvm.Nb
open Machine
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 550000

def bitInputs (k : Fin 3) : XIR :=
  .seq (JointInput.readRoot k) (.seq (bitBeginRoot k) (.seq (bitFindCut k) (PolyLog.load k)))

theorem bitInputs_static (k : Fin 3) (t : Nat) :
    SafeStage (bitInputs k) ∧ hasOut (bitInputs k) = false ∧
    sizeIR (bitInputs k) ≤ 6400 ∧ cost (bitInputs k) t ≤ 13650 + 19*t := by
  obtain ⟨a,b,c,d⟩ := JointInput.readRoot_static k t
  obtain ⟨e,_,f,g,h,i⟩ := bitBeginRoot_static k t
  obtain ⟨j,l,m,n⟩ := bitFindCut_static k t
  obtain ⟨o,p,q,r⟩ := PolyLog.load_static k t
  have init : SafeStage (bitBeginRoot k) := ⟨e,fun _ _ _ s _ _ _ _ _ => boundsOk_of_noLoopT' f s⟩
  refine ⟨a.seq (init.seq (j.seq o)),by simp only [bitInputs,hasOut,b,g,l,p,Bool.or_self],?_,?_⟩
  · rw [show lookMchgDynSize 0 = 368 by decide] at m
    simp only [bitInputs,sizeIR]; omega
  · rw [show lookMchgDynCost 0 = 7610 by decide] at n
    simp only [bitInputs,cost]; omega

variable {c : Digest} {pi : Proof} {L : Log} {root : Digest} {k : Fin 3} {r : Reader c pi L}

theorem bitInputs_sem {j : Fin L.length} {p : Array FE2} (h : JointInput.RootBytes k pi root)
    (high : PolyLog.Source k pi L p) (e : TrialRoot (tree k) L root j) (bound : j.val < r.cutoff)
    (s : St) (hs : X.Inv s.M) (pre : BeforeRoot k r s.M) :
    let t := semXIR (crTape c pi L) (bitInputs k) s
    X.Inv t.M ∧ Staged k {r with cutoff := j.val+1, hc := e.successor} root t.M ∧
    (∀ i < JointInput.highCount k, rdE2 t.M (highBase k+2*i) = highE p i) ∧
    ∀ a, regs ≤ a → (a < headerAddr k ∨ headerAddr k+5 ≤ a) →
      (a < highBase k ∨ highBase k+2*JointInput.highCount k ≤ a) → rd t.M a = rd s.M a := by
  let I := crTape c pi L
  let u := semXIR I (JointInput.readRoot k) s
  let v := semXIR I (bitBeginRoot k) u
  let w := semXIR I (bitFindCut k) v
  obtain ⟨inv,st,f⟩ := h.read s hs pre
  obtain ⟨ready,target,sv⟩ := bitBeginRoot_sem u inv st
  obtain ⟨iw,sw,g⟩ := bitFindCut_sem r e bound v ready target pre.base pre.slot sv.mem sv.rootWords
  obtain ⟨it,hp,fr⟩ := high.read r w iw sw.mem
  dsimp only [bitInputs,semXIR_seq]
  refine ⟨it,sw.keep (size_sem ..) ?_,hp,?_⟩
  · have low : RowFold.coeffBase ≤ highBase k := by fin_cases k <;> decide
    have top : highBase k+2*JointInput.highCount k ≤ XB.mem6B := by fin_cases k <;> decide
    exact fun a ha h => fr a ha (by omega)
  · intro a ha hdr range
    exact (fr a ha range).trans ((g a ha (by omega)).trans
      ((hframeK I _ u (bitBeginRoot_static k 0).2.1 a ha).trans (f a ha (by omega))))
def bitPrepare (chain : XIR) (k : Fin 3) : XIR :=
  if k = 2 then .seq chain (bitInputs k) else bitInputs k

end Packed674.Columns14.Tagged
