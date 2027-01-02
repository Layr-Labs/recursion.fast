import PrivatePath
import JointDraw
section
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
end
section
namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.Balanced
open Layer Adaptive.DensePruning Finset LeanVM.Parameters Recovery
open scoped Classical
noncomputable section
set_option maxRecDepth 6000
variable {L pre tail : Log} {j : Fin L.length} {l : Layer} {root a : Digest} {q : ByteArray}
theorem trial_frozen_prefix (e : TrialRoot l L root j) (eq : L = (pre ++ [(q,a)]) ++ tail)
    (early : j.val < pre.length) : frozenPrefix pre root = L.take (j.val+1) := by
  have sub : pre = L.take pre.length := by rw [eq,List.append_assoc,List.take_left]
  have mem : root ∈ pre.map Prod.snd := by
    obtain ⟨x,y,h⟩ := e.query
    rw [sub]
    exact List.mem_map.mpr ⟨_,List.mem_iff_getElem.mpr ⟨j.val,by simp; omega,
      by rw [List.getElem_take,h]⟩,rfl⟩
  let i := (pre.map Prod.snd).idxOf root
  have hi : i < pre.length := by simpa [i] using List.idxOf_lt_length_iff.mpr mem
  have val : pre[i].2 = root := by
    simpa only [List.getElem_map] using List.getElem_idxOf (List.idxOf_lt_length_iff.mpr mem)
  have get : pre[i] = L[i]'(by rw [eq]; simp; omega) := by
    have h : (L.take pre.length)[i]'(by rw [← sub]; exact hi) = pre[i] := by simp only [← sub]
    rw [← h]
    rw [List.getElem_take]
  rw [get] at val
  have same := congrArg Fin.val (e.unique ⟨i,by rw [eq]; simp; omega⟩ val)
  change pre.take (i+1) = _
  change i = j.val at same
  rw [same,sub,List.take_take,min_eq_left early]
end
end Packed674.Machine
namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Recovery Layer
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000
noncomputable section
variable {L t pre tail : Log} {m p : Nat} {s : Digest} {v : Proof} {q : ByteArray}
    {k : Fin 3} {initial : Digest × Array Packed674.Sample} {c u : Wire.Cursor}
    {j : Fin L.length} {root : Digest} {l : Layer}
theorem trial_frozen_sub (e : TrialRoot l L root j) (eq : L = pre ++ tail)
    (early : j.val < pre.length) : frozenPrefix pre root = L.take (j.val+1) := by
  have sub : pre = L.take pre.length := by rw [eq,List.take_left]
  have mem : root ∈ pre.map Prod.snd := by
    obtain ⟨x,y,h⟩ := e.query
    rw [sub]
    exact List.mem_map.mpr ⟨_,List.mem_iff_getElem.mpr ⟨j.val,by simp; omega,
      by rw [List.getElem_take,h]⟩,rfl⟩
  let i := (pre.map Prod.snd).idxOf root
  have hi : i < pre.length := by simpa [i] using List.idxOf_lt_length_iff.mpr mem
  have val : pre[i].2 = root := by
    simpa only [List.getElem_map] using List.getElem_idxOf (List.idxOf_lt_length_iff.mpr mem)
  have get : pre[i] = L[i]'(by rw [eq]; simp; omega) := by
    have h : (L.take pre.length)[i]'(by rw [← sub]; exact hi) = pre[i] := by simp only [← sub]
    rw [← h]
    rw [List.getElem_take]
  rw [get] at val
  have same := congrArg Fin.val (e.unique ⟨i,by rw [eq]; simp; omega⟩ val)
  change pre.take (i+1) = _
  change i = j.val at same
  rw [same,sub,List.take_take,min_eq_left early]
end
end Packed674.Machine.Chain
namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.Balanced
open Layer Adaptive.DensePruning Finset LeanVM.Parameters Recovery PackedTable Table
open scoped Classical
noncomputable section
set_option maxRecDepth 7000
def TrialRootIn (pre : Log) (root : Digest) (k : Fin 3) : Prop :=
  ∃ x y, (Columns14.Trial.pair (tree k) 1 x y,root) ∈ pre
def trialRootLayer (pre : Log) (root : Digest) : Fin 3 :=
  if h : ∃ k, TrialRootIn pre root k then h.choose else 0
theorem TrialRootIn.classify {pre : Log} {root : Digest} {k : Fin 3}
    (h : TrialRootIn pre root k) (clean : ¬FullBad pre) : trialRootLayer pre root = k := by
  have ex : ∃ j, TrialRootIn pre root j := ⟨k,h⟩
  rw [trialRootLayer,dite_eq_left ex]
  obtain ⟨x,y,h₁⟩ := ex.choose_spec
  obtain ⟨a,b,h₂⟩ := h
  have nd : (pre.map Prod.snd).Nodup := Classical.byContradiction fun e => clean (.inr (.inl e))
  have eq := congrArg (fun z : ByteArray × Digest => mchgHdr5Parts z.1)
    (List.inj_on_of_nodup_map nd h₁ h₂ rfl)
  have bound (l : Layer) : 1 < 2*Columns14.Trial.sites l := by cases l <;> decide
  simp only [Columns14.Trial.pair,trial_index_parts _ _ (bound _),Option.some.injEq,Prod.mk.injEq] at eq
  have idx : ∀ i : Fin 3, (tree i).idx = i.val := by intro i; fin_cases i <;> rfl
  simp only [idx] at eq
  apply Fin.ext
  omega
end
end Packed674.Machine
end
section
section ScopePackedLatePool
namespace Packed674.JointLate
open RecursionFast Lvm.Bip Lvm.FS Finset Machine Machine.Chain
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000
variable {L : Log} {i : Nat}
def privateChargedRoot (k : Fin 3) (t : Log) : Digest :=
  let q := queryAt (drawPast k t) (![2,170,222] k)
  win q (q.size-40)
def privateObligation (k : Fin 3) (target : Target) (L : Log) (i j : Nat) : Option Digest :=
  if hj : j < L.length then
    let root := privateChargedRoot k (history L L[j].1)
    target (frozenPrefix L root) root i
  else none
def privatePool (k : Fin 3) (target : Target) (L : Log) (i : Nat) : Finset Digest :=
  if Bad L then ∅ else
    (charges (tree k) L).biUnion fun j => (privateObligation k target L i j).toFinset
variable {l : Layer} {k : Fin 3} {target : Target}
theorem privatePool_bound (target : Target) (_hi : i ∈ band (tree k)) :
    (privatePool k target L i).card ≤ load (tree k) i.log2 := by
  unfold privatePool
  split
  next => simp
  next safe =>
    refine card_biUnion_le.trans (le_trans ?_ (charge_bound safe (tree k)))
    have one (j : Nat) : (privateObligation k target L i j).toFinset.card ≤ 1 := by
      cases privateObligation k target L i j <;> simp
    simpa using sum_le_sum (s := charges (tree k) L) (fun j _ => one j)
open Lvm.Bip Multiproof.TruncatedMerkle
open scoped NNReal
theorem privatePool_rate (target : Target) (hi : i ∈ band (tree k)) :
    ((satisfying fun a => trimMchg (Columns14.Trial.width (tree k) i) a ∈ privatePool k target L i).card : ℝ≥0) ≤
      (295 * (2 : ℝ≥0)⁻¹ ^ 139) * 2^256 :=
  fiber_rate hi _ (privatePool_bound target hi)
end
end Packed674.JointLate
end ScopePackedLatePool
section ScopePackedRetro
namespace Packed674.JointBinding
open JointLedger
open RecursionFast Lvm.Bip Multiproof.TruncatedMerkle Machine Finset
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000
def privateCharge (L : Log) (q : ByteArray) : Finset Digest :=
  match classify q with
  | some (_,t,d,j,w) =>
    if h : t < 3 ∧ w < 31 then
      let k : Fin 3 := ⟨t,h.1⟩
      let i := 2^d+j
      if i ∈ Packed674.JointLate.band (tree k) then
        satisfying fun a => trimMchg (Columns14.Trial.width (tree k) i) a ∈ Packed674.JointLate.privatePool k (canonical (tree k)) L i
      else ∅
    else ∅
  | none => ∅
def privateRetro (L : Log) : Prop :=
  ∃ t, ∃ h : t < L.length, 0 < t ∧ L[t].2 ∈ privateCharge (L.take t) L[t].1
variable {L pre tail : Log} {q : ByteArray} {a : Digest}
theorem privateRetro_of_charge (eq : L = (pre ++ [(q,a)]) ++ tail) (ne : pre ≠ [])
    (mem : a ∈ privateCharge pre q) : privateRetro L := by
  subst L
  have ht : pre.length < (pre ++ [(q,a)]).length := by simp
  refine ⟨pre.length,by simp,List.length_pos_iff.mpr ne,?_⟩
  rwa [List.take_append_of_le_length ht.le,List.getElem_append_left ht,
    List.take_left,List.getElem_concat_length rfl]
theorem privateRetro_last (safe : ¬privateRetro L) (bad : privateRetro (L ++ [(q,a)])) : a ∈ privateCharge L q := by
  obtain ⟨t,ht,pos,mem⟩ := bad
  have len : (L ++ [(q,a)]).length = L.length + 1 := by simp
  by_cases lt : t < L.length
  · rw [List.take_append_of_le_length lt.le,List.getElem_append_left lt] at mem
    exact (safe ⟨t,lt,pos,mem⟩).elim
  have : t = L.length := by omega
  subst t
  rwa [List.take_left,List.getElem_concat_length rfl] at mem
theorem privateRetro_bound (safe : ¬privateRetro L) :
    ((satisfying fun a => privateRetro (L ++ [(q,a)])).card : ℝ≥0) ≤ ((privateCharge L q).card : ℝ≥0) := by
  exact Nat.cast_le.mpr (card_le_card fun a ha => privateRetro_last safe ((mem_satisfying _ a).mp ha))
end
end Packed674.JointBinding
end ScopePackedRetro
section ScopePackedRetroLaw
namespace Packed674.JointBinding
open JointLedger
open RecursionFast Lvm Lvm.FS Lvm.Bip Multiproof.TruncatedMerkle Machine Machine.Chain BEEP Layer Finset
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
theorem privateRetro_law : JointLedger.RetroLaw privateRetro where
  empty := by rintro ⟨t,h,_⟩; simp at h
  first := by
    rintro q a ⟨t,h,pos,_⟩
    simp only [List.length_singleton] at h
    omega
  step := by
    intro L q _ _ _ safe _
    refine (privateRetro_bound safe).trans ?_
    unfold privateCharge JointLedger.retroUnits
    cases he : classify q with
    | none => simp
    | some info =>
      obtain ⟨b,t,d,j,w⟩ := info
      simp only
      split
      next h =>
        rw [ite_eq_left h.2]
        split
        next hi =>
          simpa only [Nat.cast_ofNat] using
            (Packed674.JointLate.privatePool_rate (L := L) (JointBinding.canonical (tree ⟨t,h.1⟩)) hi)
        next => simp
      next => simp
end
end Packed674.JointBinding
end ScopePackedRetroLaw
end
