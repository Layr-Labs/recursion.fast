import PublicPoly76
import PublicPath76
import PrivateStage
import Recover76
import PublicPipeline76
section
section
namespace Packed674.Machine.PublicPolyLog
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced Lvm6.CombinedCert
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7000
open Lvm.Bip LeanVM.Parameters
open Packed674.Machine.PolyLog (copy copy_sem copy_static)
def tokenAt := Packed674.Columns14.PublicInput.highOffset 2 + 1024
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
    (len : L[j.val].1.size = 1648) (i : Nat) (hi : i < 202) :
    (crTape c π L).getD (pos π L j.val+5+i) 0 = toWord (Layer.little L[j.val].1 (32+8*i) 8) := by
  have room : 32+8*i+8 ≤ L[j.val].1.size := by omega
  rw [show pos π L j.val+5+i = posL π.size+1+entryOff L j.val+1+(4+i) by unfold pos;omega,
    crTape,getD_toArray,tape_query4 c π L (pL := posL π.size) rfl j.isLt (by omega),
    cr_pk_getD',Layer.row_le _ _ room,DomainLog.le8 _ _ room,
    show 8*(4+i) = 32+8*i by omega]
def logged (π : Proof) (L : Log) (p : Array FE2) : Prop :=
  tokenAt+32 ≤ π.size ∧ (L.map Prod.snd).Nodup ∧
  ∃ j : Fin L.length, L[j.val].1.size = 1648 ∧
    π.extract tokenAt (tokenAt+32) = ⟨L[j.val].2.toArray⟩ ∧
    ∀ i < 101, (readE L[j.val].1 (32+16*i)).toE2 = highE p i
def Source (k : Fin 3) (π : Proof) (L : Log) (p : Array FE2) : Prop :=
  if k = 2 then logged π L p else Packed674.Columns14.PublicInput.HighBytes k π p
theorem source_of_taggedQuery {π q : Proof} {L : Log} {d : Digest}
    (fits : tokenAt+32 ≤ π.size) (nd : (L.map Prod.snd).Nodup)
    (h : (Columns14.Trial.taggedQuery q (π.extract tokenAt (tokenAt+32))).runLog L =
      some (some d)) :
    Source 2 π L (Array.ofFn fun i : Fin 101 => readE q (32+16*i.val)) := by
  obtain ⟨mem,len,tag⟩ := Columns14.Trial.taggedQuery_log h
  obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp mem
  rw [Source,ite_eq_left rfl]
  refine ⟨fits,nd,⟨j,hj⟩,?_⟩
  dsimp only
  rw [he]
  refine ⟨len,tag.symm,fun i hi => ?_⟩
  unfold highE
  rw [getElem!_pos _ i (by rw [Array.size_ofFn]; exact hi),Array.getElem_ofFn]
def load (k : Fin 3) : XIR :=
  if k = 2 then .seq scan (copy 202) else Packed674.Columns14.PublicInput.readRawHigh k
theorem load_static (k : Fin 3) (t : Nat) :
    SafeStage (load k) ∧ hasOut (load k) = false ∧
    sizeIR (load k) ≤ 5548 ∧ cost (load k) t ≤ 5548 + 19*t := by
  unfold load
  split
  · obtain ⟨wf,nl,_,ho,hz,hc⟩ := copy_static 202
    obtain ⟨_,o,z,c⟩ := scan_static
    have cp : SafeStage (copy 202) := ⟨wf,fun _ _ _ s _ _ _ _ _ => boundsOk_of_noLoopT' nl s⟩
    refine ⟨safe.seq cp,by simp [hasOut,ho,o],?_,?_⟩
    · rw [sizeIR,z,hz];decide
    · rw [cost,c,hc];omega
  · obtain ⟨a,b,x,y⟩ := Packed674.Columns14.PublicInput.readRawHigh_static k t
    exact ⟨a,b,x,by omega⟩
attribute [local irreducible] scan copy
theorem Source.read {k : Fin 3} {π : Proof} {L : Log} {p : Array FE2} (h : Source k π L p)
    {c : Digest} (r : Layer.Reader c π L) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size) :
    let t := semXIR (crTape c π L) (load k) s
    Inv t.M ∧ (∀ i < Packed674.Columns14.PublicInput.highCount k, rdE2 t.M (highBase k+2*i) = highE p i) ∧
      ∀ z, regs ≤ z → (z < highBase k ∨ highBase k+2*Packed674.Columns14.PublicInput.highCount k ≤ z) → rd t.M z = rd s.M z := by
  by_cases last : k = 2
  · subst k
    rw [Source,ite_eq_left rfl] at h
    obtain ⟨fits,nd,j,len,token,values⟩ := h
    have size : π.size < 2^64 := by have a := r.hp;have b := r.dom.hs;omega
    have hit := occurs_of_unique c π L j r.dom.hq r.dom.ht len (token_word π c L _ fits token) nd
    let I := crTape c π L
    let u := semXIR I scan s
    obtain ⟨hu,ptr,frame⟩ := scan_sem c π L r.dom.hq r.dom.ht size s hs j hit
    have bound := room c π L j.isLt r.dom.ht
    have top : highBase 2+202 ≤ u.M.size := by
      unfold u; rw [size_sem]; exact le_trans (by decide) hz
    obtain ⟨inv,out,rest⟩ := copy_sem I u hu _ ptr 202 top (by decide) (by omega)
    rw [load,ite_eq_left rfl,semXIR_seq]
    have cnt : Packed674.Columns14.PublicInput.highCount 2 = 101 := by decide
    refine ⟨inv,?_,fun z low range => (rest z low (by omega)).trans (frame z low)⟩
    intro i hi
    unfold Lvm6.X.rdE2 rdK
    rw [Nat.add_assoc (highBase 2),out _ (by omega),out _ (by omega),
      query_limb c π L j len _ (by omega),query_limb c π L j len _ (by omega),
      show 32+8*(2*i) = 32+16*i by omega,show 32+8*(2*i+1) = 32+16*i+8 by omega]
    exact values _ (by omega)
  · rw [Source,ite_eq_right last] at h
    rw [load,ite_eq_right last]
    exact h.read c L s hs hz
end Packed674.Machine.PublicPolyLog
end
end
section
namespace Packed674.Layer
open RecursionFast Lvm.FS Lvm.X Lvm.Bip Multiproof.TruncatedMerkle Packed674.Machine
set_option maxRecDepth 5000
variable {L : Log} {l : Layer} {root : Digest}
structure PublicRoot (l : Layer) (L : Log) (root : Digest) (j : Fin L.length) : Prop where
  query : ∃ a b, L[j.val] = (Trial.Entry.Opening.pair l 1 a b,root)
  successor : j.val+1 < L.length
  unique : ∀ i : Fin L.length, L[i.val].2 = root → i = j
variable {j : Fin L.length}
theorem PublicRoot.early (e : PublicRoot l L root j) (q : ByteArray) (mem : (q,root) ∈ L) :
    (q,root) ∈ L.take (j.val+1) := by
  obtain ⟨k,hk,eq⟩ := List.mem_iff_getElem.mp mem
  have same := congrArg Fin.val (e.unique ⟨k,hk⟩ (congrArg Prod.snd eq))
  have lt : k < (L.take (j.val+1)).length := by simp; dsimp at same; omega
  exact List.mem_iff_getElem.mpr ⟨k,lt,by rwa [List.getElem_take]⟩
theorem PublicRoot.position (e : PublicRoot l L root j) (start : Nat) :
    posE4 start L (j.val+1) = posE4 start L j.val + 14 := by
  obtain ⟨a,b,he⟩ := e.query
  have len : (Trial.Entry.Opening.pair l 1 a b).size = 69 := by
    have size (d : Digest) : (ByteArray.mk d.toArray).size = 32 := d.size_toArray
    have hsz : (Trial.Entry.Opening.header l 1).size = 5 := rfl
    simp only [Trial.Entry.Opening.pair,ByteArray.size_append,size,hsz]
  rw [posE4,posE4,entryOff_succ L j.isLt,he,qWords]
  simp only [len]
  omega
end Packed674.Layer
namespace Packed674.Layer
open RecursionFast Lvm.FS Lvm.X Lvm.Bip Multiproof.TruncatedMerkle Packed674.Machine
set_option maxRecDepth 5000
variable {L : Log} {l : Layer} {root : Digest} {j : Fin L.length}
def publicRootSearch (l : Layer) (base slot : Nat) : XIR :=
  .seq (l.fetch (Trial.Entry.Opening.depth l) (l.publicTag 1) 0 base slot)
    (.blk [.const crK (toWord 14),.op .add crSep crX crK])
theorem publicRootSearch_static (l : Layer) (base slot t : Nat) :
    let a := l.publicRootSearch base slot
    WF a ∧ LoK a ∧ NoLoopT a ∧ hasOut a = false ∧
    sizeIR a ≤ 30 + lookMchgDynSize 0 ∧ cost a t ≤ 30 + lookMchgDynCost 0 := by
  obtain ⟨wf,lo,n,o,sz,ct⟩ := fetch_static l (Trial.Entry.Opening.depth l) (l.publicTag 1) 0 base slot t
  simp +decide [publicRootSearch,WF,LoK,NoLoopT,hasOut,wf,lo,n,o,crK,crSep,sizeIR,cost,sz,ct,blkSteps]
set_option maxHeartbeats 200000 in
theorem PublicRoot.search {c : Digest} {π : Proof} (e : PublicRoot l L root j)
    (r : Reader c π L) (bound : j.val < r.cutoff) (s : St)
    (ready : Ready r (Trial.Entry.Opening.leaf l 0) s) (ht : target s = lanes root) :
    let t := semXIR (crTape c π L) (l.publicRootSearch r.base r.slot) s
    Inv t.M ∧ rd t.M crSep = toWord (posE4 r.start L (j.val+1)) ∧
      ∀ a, regs ≤ a → rd t.M a = rd s.M a := by
  dsimp only
  obtain ⟨a,b,he⟩ := e.query
  let q := ByteArray.mk (trimMchg (Trial.Entry.Opening.width l (2*1)) a).toArray ++ ByteArray.mk (trimMchg (Trial.Entry.Opening.width l (2*1)) b).toArray
  have big : 1 < (Trial.Entry.Opening.sites l) := by cases l <;> decide
  have len : q.size = if 1 < (Trial.Entry.Opening.sites l) then 64 else l.payloadSize := by
    have size (d : Digest) : (ByteArray.mk d.toArray).size = 32 := d.size_toArray
    simp only [q,ByteArray.size_append,size,ite_eq_left big]
  have key : L[j.val].1 = q ++ Trial.Entry.Opening.header l 1 := by rw [he]; rfl
  have digest : L[j.val].2 = root := congrArg Prod.snd he
  have matchKey : l.public_keyMatch 1 root L[j.val] = true := by
    rw [public_keyMatch,decide_eq_true_eq,key,digest]
    refine ⟨?_,?_,?_⟩
    · have hsz : (Trial.Entry.Opening.header l 1).size = 5 := rfl
      rw [ByteArray.size_append,hsz,ite_eq_left big]
      rw [ite_eq_left big] at len
      omega
    · rw [mchgHdr5OfQuery,Trial.Entry.Opening.Trace.Auth.index_parts l 1 (by omega)]
      rfl
    · rw [show Trial.Entry.Opening.width l 1 = 32 from rfl,trimMchg_32]
      rfl
  rcases public_fetch_split l r 0 (Trial.Entry.Opening.depth l) 1 (by omega) (by cases l <;> decide)
      (by cases l <;> decide) root (l.publicTag 1) rfl 0 (by rw [ite_eq_left big]) with miss | hit
  · have no := List.find?_eq_none.mp miss.1
    have mem : L[j.val] ∈ L.take r.cutoff :=
      List.mem_iff_getElem.mpr ⟨j.val,by simp [List.length_take,bound,j.isLt],List.getElem_take⟩
    exact False.elim (no _ mem matchKey)
  obtain ⟨k,hk,hfirst,_,fetch⟩ := hit
  have found := List.find?_some hfirst
  rw [public_keyMatch,decide_eq_true_eq] at found
  have hroot := found.2.2
  rw [show Trial.Entry.Opening.width l 1 = 32 from rfl,trimMchg_32] at hroot
  have same := congrArg Fin.val (e.unique ⟨k,hk⟩ (packBytes_digest_inj hroot))
  change k = j.val at same
  subst k
  specialize fetch s ready ht
  let I := crTape c π L
  let v := semXIR I (l.fetch (Trial.Entry.Opening.depth l) (l.publicTag 1) 0 r.base r.slot) s
  have hv : Inv v.M := fetch.1.inv
  have hx : rd v.M crX = toWord (posE4 r.start L j.val) := fetch.2.1
  obtain ⟨wf,lo,_⟩ := publicRootSearch_static l r.base r.slot 0
  refine ⟨inv_sem I wf ready.inv,?_,hframeK I _ s lo⟩
  rw [publicRootSearch,semXIR_seq,e.position]
  exact add14 I v hv _ hx
end Packed674.Layer
namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Multiproof.TruncatedMerkle
set_option maxRecDepth 5000
def publicFindCut (k : Fin 3) : XIR :=
  .seq ((tree k).publicRootSearch XB.mem6B pLSlot) (saveCut k)
theorem publicFindCut_static (k : Fin 3) (t : Nat) :
    SafeStage (publicFindCut k) ∧ hasOut (publicFindCut k) = false ∧
    sizeIR (publicFindCut k) ≤ 40 + lookMchgDynSize 0 ∧ cost (publicFindCut k) t ≤ 40 + lookMchgDynCost 0 := by
  obtain ⟨wf,_,nl,o,sz,ct⟩ := publicRootSearch_static (tree k) XB.mem6B pLSlot t
  have hw : WF (publicFindCut k) ∧ NoLoopT (publicFindCut k) := by
    exact ⟨⟨wf,by simp +decide [saveCut,WF,Prim.dst]⟩,nl,by simp [saveCut,NoLoopT]⟩
  refine ⟨⟨hw.1,fun _ _ _ s _ _ _ _ _ => boundsOk_of_noLoopT' hw.2 s⟩,?_⟩
  simp [publicFindCut,saveCut,hasOut,o,sizeIR,cost,blkSteps] at *
  omega
variable {c : Digest} {π : Proof} {L : Log} {root : Digest} {k : Fin 3} {j : Fin L.length}
theorem publicFindCut_sem (r : Reader c π L) (entry : PublicRoot (tree k) L root j)
    (bound : j.val < r.cutoff) (s : St) (ready : Ready r (Trial.Entry.Opening.leaf (tree k) 0) s)
    (ht : Layer.target s = lanes root) (base : r.base = XB.mem6B) (slot : r.slot = pLSlot)
    (mem : XB.mem6B ≤ s.M.size) (stored : storedRoot k s.M = lanes root) :
    let t := semXIR (crTape c π L) (publicFindCut k) s
    X.Inv t.M ∧ Staged k {r with cutoff := j.val+1, hc := entry.successor} root t.M ∧
      ∀ a, regs ≤ a → a ≠ headerAddr k → rd t.M a = rd s.M a := by
  let I := crTape c π L
  let v := semXIR I ((tree k).publicRootSearch r.base r.slot) s
  obtain ⟨hv,sep,fr⟩ := entry.search r bound s ready ht
  obtain ⟨inv,hdr,keep⟩ := saveCut_sem k I v hv (by simpa [v] using mem)
  have frame (a : Nat) (ha : regs ≤ a) (ne : a ≠ headerAddr k) :=
    (keep a ha ne).trans (fr a ha)
  dsimp only
  rw [publicFindCut,semXIR_seq,← base,← slot]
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
def publicBeginRoot (k : Fin 3) : XIR :=
  .seq (.blk [.const cursor 0]) (.seq (prime k) (tree k).public_prepare)
theorem publicBeginRoot_static (k : Fin 3) (t : Nat) :
    WF (publicBeginRoot k) ∧ LoK (publicBeginRoot k) ∧ NoLoopT (publicBeginRoot k) ∧ hasOut (publicBeginRoot k) = false ∧
    sizeIR (publicBeginRoot k) ≤ 72 ∧ cost (publicBeginRoot k) t ≤ 72 := by
  obtain ⟨wf,lo,n,o,sz,ct,_⟩ := prime_static k t
  obtain ⟨a,b,c,d,e,f,_⟩ := public_prepare_static (tree k) t
  refine ⟨⟨by simp +decide [WF],wf,a⟩,⟨by simp +decide [LoK],lo,b⟩,
    ⟨trivial,n,c⟩,?_,?_,?_⟩
  · simp [publicBeginRoot,hasOut,o,d]
  · simp [publicBeginRoot,sizeIR,e,blkSteps]; omega
  · simp [publicBeginRoot,cost,f,blkSteps]; omega
variable {c : Digest} {pi : Proof} {L : Log} {root : Digest} {k : Fin 3} {r : Reader c pi L}
theorem publicBeginRoot_sem (s : St) (hs : X.Inv s.M) (st : Staged k r root s.M) :
    let t := semXIR (crTape c pi L) (publicBeginRoot k) s
    Ready r (Trial.Entry.Opening.leaf (tree k) 0) t ∧ Layer.target t = Multiproof.TruncatedMerkle.lanes root ∧
      Staged k r root t.M := by
  let I := crTape c pi L
  let a := XIR.blk [.const cursor 0]
  let u := semXIR I a s
  obtain ⟨wf,lo,_⟩ := publicBeginRoot_static k 0
  have hu : X.Inv u.M := inv_sem I wf.1 hs
  have st' : Staged k r root u.M := st.keep (size_sem ..) (fun i hi _ => hframeK I a s lo.1 i hi)
  have hc : rd u.M cursor = toWord 0 := by
    unfold u a
    rw [kc_blk_rd (by simp [Prim.dst,cursor]) I s hs.1]
    simp [kcEval,kcStep,upd,cursor,toWord]
  obtain ⟨ready,digest,_⟩ := public_prepared (tree k) r root 0 _ (prime_sem I u hu st' 0 hc)
    (by cases tree k <;> decide)
  refine ⟨?_,?_,st.keep (size_sem ..) (fun i hi _ => hframeK I _ s lo i hi)⟩
  · rw [publicBeginRoot,semXIR_seq,semXIR_seq]; exact ready
  · rw [publicBeginRoot,semXIR_seq,semXIR_seq]; exact digest
end Packed674.Machine
namespace Packed674.Columns14.PublicTagged
open Packed674.Columns14.PublicInput
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Multiproof.TruncatedMerkle LeanVM.Parameters Lvm.Nb
open Machine
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 550000
def bitInputs (k : Fin 3) : XIR :=
  .seq (PublicInput.readRoot k) (.seq (publicBeginRoot k) (.seq (publicFindCut k) (PublicPolyLog.load k)))
theorem bitInputs_static (k : Fin 3) (t : Nat) :
    SafeStage (bitInputs k) ∧ hasOut (bitInputs k) = false ∧
    sizeIR (bitInputs k) ≤ 6400 ∧ cost (bitInputs k) t ≤ 13650 + 19*t := by
  obtain ⟨a,b,c,d⟩ := PublicInput.readRoot_static k t
  obtain ⟨e,_,f,g,h,i⟩ := publicBeginRoot_static k t
  obtain ⟨j,l,m,n⟩ := publicFindCut_static k t
  obtain ⟨o,p,q,r⟩ := PublicPolyLog.load_static k t
  have init : SafeStage (publicBeginRoot k) := ⟨e,fun _ _ _ s _ _ _ _ _ => boundsOk_of_noLoopT' f s⟩
  refine ⟨a.seq (init.seq (j.seq o)),by simp only [bitInputs,hasOut,b,g,l,p,Bool.or_self],?_,?_⟩
  · rw [show lookMchgDynSize 0 = 368 by decide] at m
    simp only [bitInputs,sizeIR]; omega
  · rw [show lookMchgDynCost 0 = 7610 by decide] at n
    simp only [bitInputs,cost]; omega
variable {c : Digest} {pi : Proof} {L : Log} {root : Digest} {k : Fin 3} {r : Reader c pi L}
theorem bitInputs_sem {j : Fin L.length} {p : Array FE2} (h : PublicInput.RootBytes k pi root)
    (high : PublicPolyLog.Source k pi L p) (e : PublicRoot (tree k) L root j) (bound : j.val < r.cutoff)
    (s : St) (hs : X.Inv s.M) (pre : BeforeRoot k r s.M) :
    let t := semXIR (crTape c pi L) (bitInputs k) s
    X.Inv t.M ∧ Staged k {r with cutoff := j.val+1, hc := e.successor} root t.M ∧
    (∀ i < PublicInput.highCount k, rdE2 t.M (highBase k+2*i) = highE p i) ∧
    ∀ a, regs ≤ a → (a < headerAddr k ∨ headerAddr k+5 ≤ a) →
      (a < highBase k ∨ highBase k+2*PublicInput.highCount k ≤ a) → rd t.M a = rd s.M a := by
  let I := crTape c pi L
  let u := semXIR I (PublicInput.readRoot k) s
  let v := semXIR I (publicBeginRoot k) u
  let w := semXIR I (publicFindCut k) v
  obtain ⟨inv,st,f⟩ := h.read s hs pre
  obtain ⟨ready,target,sv⟩ := publicBeginRoot_sem u inv st
  obtain ⟨iw,sw,g⟩ := publicFindCut_sem r e bound v ready target pre.base pre.slot sv.mem sv.rootWords
  obtain ⟨it,hp,fr⟩ := high.read r w iw sw.mem
  dsimp only [bitInputs,semXIR_seq]
  refine ⟨it,sw.keep (size_sem ..) ?_,hp,?_⟩
  · have low : RowFold.coeffBase ≤ highBase k := by fin_cases k <;> decide
    have top : highBase k+2*PublicInput.highCount k ≤ XB.mem6B := by fin_cases k <;> decide
    exact fun a ha h => fr a ha (by omega)
  · intro a ha hdr range
    exact (fr a ha range).trans ((g a ha (by omega)).trans
      ((hframeK I _ u (publicBeginRoot_static k 0).2.1 a ha).trans (f a ha (by omega))))
def bitPrepare (chain : XIR) (k : Fin 3) : XIR :=
  if k = 2 then .seq chain (bitInputs k) else bitInputs k
end Packed674.Columns14.PublicTagged
end
section
section
namespace Packed674.Columns14.PublicChain
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine RowFold LeanVM.Parameters
open Machine.Chain (Span initialSpans frontSpans four bridge validSpan piece lengthTest
  guardedScan startReplay startReplay_sem lengthTest_sem scanReplay virtual_eq Outside delta digest_field)
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 20000
open Machine.Chain (draws)
def firstBlock (a : Nat) : List Span :=
  draws a 184 5 ++ draws (a+184) 216 4 ++ draws (a+400) 232 1 ++ draws (a+632) 216 1
def schedule : List Span :=
  [(0,0),(16192,192)] ++ draws 104 40 34 ++ msgsAux [] Internal.schedule 256 112 ++
    [(4688,56)] ++ firstBlock 4744 ++ bridge 5592 2 3584 ++ four 9392 ++
    bridge 10208 2 2816 ++ four 13240
theorem live : schedule.all (fun m => decide (m.1 + m.2 ≤ 2048 * 8)) := by decide +kernel
theorem lengths : schedule.length = 277 := by decide +kernel
theorem aligned : schedule.all (fun m => decide (validSpan m)) := by decide +kernel
attribute [local irreducible] schedule
def span (p : Nat) := schedule.getD p (0,0)
theorem span_valid (p : Nat) : validSpan (span p) := by
  unfold span
  by_cases h : p < schedule.length
  · rw [List.getD_eq_getElem _ _ h]
    exact of_decide_eq_true (List.all_eq_true.mp aligned _ (List.getElem_mem h))
  · rw [List.getD_eq_default _ _ (by omega)]
    decide
def target (v : Proof) (p : Nat) (st : Digest) :=
  if p = 0 then V.q0Q else digestBytes st ++ piece v (span p)
def replayEntry (p : Nat) : List Word :=
  [toWord (32+(span p).2),toWord (5+(span p).1/8),0,0]
def replayTab : List Word := (List.range 327).flatMap replayEntry
theorem replayEntry_length (p : Nat) : (replayEntry p).length = 4 := rfl
theorem replayTab_length : replayTab.length = 1308 := by
  have h : ∀ n : Nat, ((List.range n).flatMap replayEntry).length = 4 * n := fun n => by
    rw [List.length_flatMap]
    simp only [replayEntry_length, List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]
    exact Nat.mul_comm _ _
  exact h 327
theorem replayTab_spec (c : Digest) (v : Proof) (L : Log) (hv : 17888 ≤ v.size) :
    TabW (crTape c v L) (target v) 326 replayTab := by
  refine ⟨replayTab_length,fun p hp hpN => ?_⟩
  have addr := getD_flatMap4 replayEntry replayEntry_length 327 p 1 (by omega) (by decide)
  change replayTab.getD (4*p+1) 0 = toWord (5 + (span p).1 / 8) at addr
  obtain ⟨a,b,e⟩ := span_valid p
  rw [addr, toNat_toWord (by omega)]
  refine ⟨by omega, fun hlt st => ?_⟩
  have len := getD_flatMap4 replayEntry replayEntry_length 327 p 0 (by omega) (by decide)
  change replayTab.getD (4*p) 0 = toWord (32 + (span p).2) at len
  have sz : (target v p st).size = 32 + (span p).2 := by
    rw [target, ite_eq_right hp.ne', ByteArray.size_append,
      show (digestBytes st).size = 32 from st.size_toArray,piece,extract_size v (e.trans hv)]
  rw [len,sz]
  refine ⟨rfl, by omega,fun j hj => ?_⟩
  rw [target,ite_eq_right hp.ne',ByteArray.data_append,Array.toList_append,
    show (digestBytes st).data.toList = st.toList from rfl,packBytes_appendK _ _ (k := 4) (by simp)]
  split_ifs with h4
  · rfl
  · have eq : piece v (span p) =
        v.extract (8*((span p).1/8)) (8*((span p).1/8)+8*((span p).2/8)) := by
      unfold piece; congr 1 <;> omega
    rw [crTape,getD_toArray,Nat.add_assoc,tape_getD_proof c v L (by omega),
      ← List.getD_eq_getElem _ 0,eq,extract_words v (by omega) (by omega)]
theorem chain_state (v : Proof) (p : Nat) (st : Digest) (hp : 0 < p) :
    stateIn (target v p st) = some st := by
  have hd : (target v p st).data.toList =
      st.toList ++ (piece v (span p)).data.toList := by
    rw [target,ite_eq_right hp.ne',ByteArray.data_append,Array.toList_append]; rfl
  have hz : (target v p st).size = 32 + (piece v (span p)).size := by
    rw [target,ite_eq_right hp.ne',ByteArray.size_append,show (digestBytes st).size = 32 from st.size_toArray]
  have hl : (target v p st).data.toList.length = (target v p st).size := Array.length_toList
  have cap : 32 + (piece v (span p)).size ≤ queryCap := by
    obtain ⟨_,_,h⟩ := span_valid p
    rw [piece,ByteArray.size_extract]; unfold queryCap; omega
  rw [stateIn,ite_eq_left ⟨by omega,hz.trans_le cap⟩]
  refine congrArg some (Vector.ext fun i hi => ?_)
  rw [Vector.getElem_ofFn,List.getD_eq_getElem _ _ (by omega),List.getElem_of_eq hd,
    List.getElem_append_left (by simp; omega),Vector.getElem_toList]
def Answers (L : Log) (v : Proof) (M : Array Word) : Prop :=
  ∀ p < 326, ∀ a, fmAns (target v) zeroDL L p = some a → ∀ m < 4,
    rd M (ansB + 4*p + m) = (packBytes a.toList).getD m 0
theorem scanned (c : Digest) (π : Proof) (L : Log) (s : St)
    (len : 17888 ≤ π.size) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64) (hS : ¬ StateHit L)
    (hInv : Inv s.M) (hScratch : DenseScratchZero s)
    (hsz : chEnd ≤ s.M.size) (hPL : rd s.M pLSlot = toWord (posL π.size)) :
    let t := semXIR (crTape c π L) (Dense.denseChainDyn 326 replayTab sd6) s
    Answers L (Dense.virtualOf π s) t.M ∧
    ∀ y, regs ≤ y → (y < chB ∨ chEnd ≤ y) → rd t.M y = rd s.M y := by
  let v := Dense.virtualOf π s
  have hv : v.size = π.size := Dense.virtualOf_size s len
  have hVt : (extractorInput c v L).length ≤ 2 ^ 64 :=
    (tape_length_eq c π v L hv).trans_le ht
  have model := Dense.virtualOf_model c π L s len hInv hScratch
  have heq := Dense.denseChainDyn_exact _ _ s _ 326 replayTab (by decide)
    (by rw [replayTab_length]; decide) model hsz hPL
  dsimp only [crTape]
  rw [heq]
  have hpLv : 5 + (v.size + 7) / 8 = posL π.size := by rw [hv]; rfl
  have tab := replayTab_spec c v L (by omega)
  have seed : SeedOK sd6 (crTape c v L) (target v 0 zeroDL) := seedOK_sd6 _
  obtain ⟨_,hans,hheap⟩ := chainIR_sem c v L hpLv hq hVt (by decide : 326 < 2^11)
    tab seed rfl s hInv hsz
  refine ⟨fun p hpN a ha m hm => ?_,hheap⟩
  have hsc := scanC_answers (N := 326) (st₀ := zeroDL) (chain_state v) hS hpN
  rw [ha] at hsc
  have hlen := (scanC_fm (N := 326) (st₀ := zeroDL) (L := L) (chain_state v) hS).1
  have hpl : p < (scanC (target v) 326 zeroDL L).1 := by
    rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hsc).1
  rw [hans p hpl m hm,List.getD_eq_getElem?_getD (l := (scanC (target v) 326 zeroDL L).2.2),hsc,Option.getD_some]
theorem guarded_sem (c : Digest) (π : Proof) (L : Log) (s : St)
    (hp : π.size ≤ 8*outCap) (len : 17888 ≤ π.size) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64) (hS : ¬ StateHit L)
    (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size) (hPL : rd s.M pLSlot = toWord (posL π.size)) :
    let t := semXIR (crTape c π L) (guardedScan replayTab) s
    Answers L (Dense.virtualOf π s) t.M ∧
    ∀ y, regs ≤ y → (y < chB ∨ chEnd ≤ y) → rd t.M y = rd s.M y := by
  let I := crTape c π L
  let u := semXIR I lengthTest s
  let v := semXIR I startReplay u
  obtain ⟨hu,short,fu⟩ := lengthTest_sem c π L s hs (by unfold outCap at hp; omega)
  have size : XB.mem6B ≤ u.M.size := by unfold u; rw [size_sem]; exact hz
  obtain ⟨hv,off,zero,fv⟩ := startReplay_sem c π L u hp hu size
  have sz : chEnd ≤ v.M.size := by unfold v; rw [size_sem]; exact le_trans (by decide) size
  have keep (i : Nat) (hi : regs ≤ i) : rd v.M i = rd s.M i := by
    by_cases h : i = pLSlot
    · subst i; exact off.trans hPL.symm
    · exact (fv i hi h).trans (fu i hi)
  have virt : Dense.virtualOf π v = Dense.virtualOf π s :=
    virtual_eq π (fun i _ => keep _ (denseRegion_high i))
  obtain ⟨ans,fr⟩ := scanned c π L v len hq ht hS hv zero sz off
  rw [virt] at ans
  dsimp only [guardedScan,semXIR_seq]
  rw [semXIR,ite_eq_left (short.mpr len),scanReplay,semXIR_seq]
  exact ⟨ans,fun y hr hn => (fr y hr hn).trans (keep y hr)⟩
def startAt : Fin 3 → Nat | 0 => 158 | 1 => 208 | 2 => 260
def shiftAt (k : Fin 3) (j : Nat) := if k = 0 ∧ 3 ≤ j then 13 else delta j
def atPair (k : Fin 3) (j : Nat) := startAt k + shiftAt k j
def pairCopies (k : Fin 3) (j : Nat) : List (Bool × Nat × Nat) :=
  let p := atPair k j
  let a := challenge k j
  [(true,ansB+4*p,a),(true,ansB+4*p+1,a+1),
   (true,ansB+4*(p+1),a+2),(true,ansB+4*(p+1)+1,a+2+1)]
def copies := [0,1,2].flatMap fun k : Fin 3 => (List.range 4).flatMap (pairCopies k)
theorem copies_static : copies.length = 48 ∧ copies.all (cpOK (challenge 0 0) XB.mem6B) ∧
    (copies.map fun e => e.2.2).Nodup := by decide +kernel
theorem copies_member (k : Fin 3) (j : Nat) (hj : j < 4) (e : Bool × Nat × Nat)
    (he : e ∈ pairCopies k j) : e ∈ copies := by
  have hk : k ∈ ([0,1,2] : List (Fin 3)) := by fin_cases k <;> decide
  exact List.mem_flatMap.mpr ⟨k,hk,List.mem_flatMap.mpr ⟨j,List.mem_range.mpr hj,he⟩⟩
theorem outside_copy {z : Nat} (h : Outside z) : z ∉ copies.map (fun e => e.2.2) := by
  intro m
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp m
  obtain ⟨k,_,hk⟩ := List.mem_flatMap.mp he
  obtain ⟨j,hj,hx⟩ := List.mem_flatMap.mp hk
  rw [List.mem_range] at hj
  specialize h k
  simp only [pairCopies,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl <;> simp only [challenge] at h <;> omega
def Queried (L : Log) (v : Proof) (p : Nat) (ab : FE2 × FE2) :=
  ∃ a b, fmAns (target v) zeroDL L p = some a ∧ fmAns (target v) zeroDL L (p+1) = some b ∧
    Wire.fieldOf a = ab.1.toE2 ∧ Wire.fieldOf b = ab.2.toE2
def Captured (L : Log) (v : Proof) (k : Fin 3) (cs : Array (FE2 × FE2)) :=
  cs.size = 4 ∧ ∀ j : Fin 4, Queried L v (atPair k j.val) cs[j.val]!
variable {L : Log} {v : Proof} {s : St} {I : Array Word}
theorem copied_level {k : Fin 3} {cs : Array (FE2 × FE2)}
    (answers : Answers L v s.M) (h : Captured L v k cs)
    (put : ∀ e ∈ copies, rd (semXIR I (cpsIR copies) s).M e.2.2 = cpV I s.M e) :
    Challenges k cs (semXIR I (cpsIR copies) s).M := by
  refine ⟨h.1,?_⟩
  intro j hj
  obtain ⟨a,b,ha,hb,ea,eb⟩ := h.2 ⟨j,hj⟩
  let p := atPair k j
  have bound : p+1 < 277 := by
    have d : shiftAt k j ≤ 15 := by unfold shiftAt; split; decide; unfold delta; split <;> decide
    have top : startAt k ≤ 260 := by fin_cases k <;> decide
    unfold p atPair; omega
  have ra := answers p (by omega) a ha
  have rb := answers (p+1) (by omega) b hb
  have each (e : Bool × Nat × Nat) (he : e ∈ pairCopies k j) := put e (copies_member k j hj e he)
  have x := each (true,ansB+4*p,challenge k j) (by simp [pairCopies,p])
  have y := each (true,ansB+4*p+1,challenge k j+1) (by simp [pairCopies,p])
  have z := each (true,ansB+4*(p+1),challenge k j+2) (by simp [pairCopies,p])
  have w := each (true,ansB+4*(p+1)+1,challenge k j+2+1) (by simp [pairCopies,p])
  simp only [cpV,ite_true] at x y z w
  exact ⟨(digest_field (x.trans (ra 0 (by decide))) (y.trans (ra 1 (by decide)))).trans ea,
    (digest_field (z.trans (rb 0 (by decide))) (w.trans (rb 1 (by decide)))).trans eb⟩
end Packed674.Columns14.PublicChain
end
section
namespace Packed674.Columns14.PublicChain
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm.FS Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine RowFold Machine.Chain.Private
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
structure Prefix where
  code : XIR
  replayPrefix : Digest → Proof → Log → ByteArray
  static : SafeStage code ∧ hasOut code = false ∧ sizeIR code ≤ 85500 ∧
    ∀ t, cost code t ≤ 128000 + 1500*t
  replay_size : ∀ c π L, (replayPrefix c π L).size = 16384
  virtual_prefix : ∀ (c : Digest) (π : Proof) (L : Log) (s : St),
    19638 ≤ π.size → π.size ≤ 8*outCap → (∀ x ∈ L, x.1.size < 2 ^ 64) →
    (extractorInput c π L).length ≤ 2 ^ 64 → X.Inv s.M → XB.mem6B ≤ s.M.size →
    rd s.M pLSlot = toWord (posL π.size) → ¬ FullBad L →
    (∃ p, _root_.Trial.Entry.recoverPrefix true c π L = some p) →
    let t := semXIR (crTape c π L) code s
    (∃ b : ByteArray, Dense.virtualOf π t = replayPrefix c π L ++ b) ∧
    rd t.M pLSlot = toWord (posL π.size) ∧
    ∀ z, regs ≤ z → (z < chB ∨ chEnd ≤ z) → (z < denseBase ∨ denseBase + 2236 ≤ z) →
      Machine.Chain.Outside z → rd t.M z = rd s.M z
variable (pre : Prefix)
def stage : XIR := .seq pre.code (.seq (Chain.guardedScan replayTab) (cpsIR copies))
theorem stage_static : SafeStage (stage pre) ∧ hasOut (stage pre) = false ∧
    sizeIR (stage pre) ≤ 101000 ∧ ∀ t, cost (stage pre) t ≤ 142000 + 1740*t := by
  obtain ⟨ha,or',sr,cr⟩ := pre.static
  obtain ⟨_,og,sg,cg⟩ := Chain.guarded_static _ replayTab_length
  have b : SafeStage (cpsIR copies) :=
    ⟨wf_cpsIR _,fun _ _ _ s _ _ _ _ _ => boundsOk_of_noLoopT' (noLoopT_cpsIR _) s⟩
  refine ⟨ha.seq ((Chain.guarded_safe _ replayTab_length).seq b),?_,?_,?_⟩
  · simp only [stage,hasOut,or',og,hasOut_cpsIR,Bool.or_self]
  · have u := sizeIR_cpsIR copies
    rw [copies_static.1] at u
    simp only [stage,sizeIR]; omega
  · intro t
    have u := cost_cpsIR t copies
    rw [copies_static.1] at u
    have := cr t
    have := cg t
    simp only [stage,cost]; omega
theorem live_span (p : Nat) : (span p).1 + (span p).2 ≤ 16384 := by
  unfold span
  by_cases h : p < schedule.length
  · rw [List.getD_eq_getElem _ _ h]
    exact of_decide_eq_true (List.all_eq_true.mp live _ (List.getElem_mem h))
  · rw [List.getD_eq_default _ _ (by omega)]
    decide
theorem target_prefix (c : Digest) (p b : Proof) (L : Log) :
    target (pre.replayPrefix c p L ++ b) = target (pre.replayPrefix c p L) := by
  funext i d
  have bound : (span i).1 + (span i).2 ≤ (pre.replayPrefix c p L).size := by
    rw [pre.replay_size]; exact live_span i
  unfold target
  split
  · rfl
  · rw [Machine.Chain.piece,Machine.Chain.piece,ByteArray.extract_append_left_exact _ _ _ _ bound]
attribute [local irreducible] copies replayTab semXIR
theorem stage_sem (c : Digest) (π : Proof) (L : Log) (s : St)
    (hp : π.size ≤ 8*outCap) (hq : ∀ x ∈ L, x.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64) (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (slot : rd s.M pLSlot = toWord (posL π.size)) (len : 19638 ≤ π.size)
    (clean : ¬ FullBad L) (prior : ∃ p, _root_.Trial.Entry.recoverPrefix true c π L = some p)
    (cs : Fin 3 → Array (FE2 × FE2))
    (history : ∀ k, Captured L (pre.replayPrefix c π L) k (cs k)) :
    let t := semXIR (crTape c π L) (stage pre) s
    X.Inv t.M ∧ (∀ k, Challenges k (cs k) t.M) ∧
    ∀ z, regs ≤ z → (z < chB ∨ chEnd ≤ z) → (z < denseBase ∨ denseBase + 2236 ≤ z) →
      Machine.Chain.Outside z → rd t.M z = rd s.M z := by
  let I := crTape c π L
  let u := semXIR I pre.code s
  let v := semXIR I (Machine.Chain.guardedScan replayTab) u
  have hu : X.Inv u.M := inv_sem I pre.static.1.wf hs
  have hv : X.Inv v.M := inv_sem I (Machine.Chain.guarded_safe _ replayTab_length).wf hu
  have zu : XB.mem6B ≤ u.M.size := by unfold u; rw [size_sem]; exact hz
  have zv : XB.mem6B ≤ v.M.size := by unfold v; rw [size_sem]; exact zu
  obtain ⟨⟨b,eq⟩,pl,fu⟩ := pre.virtual_prefix c π L s len hp hq ht hs hz slot clean prior
  obtain ⟨ans,fv⟩ := guarded_sem c π L u hp (by omega) hq ht
    (BipBridge.notStateHit_of_notFullBad clean) hu zu pl
  change Dense.virtualOf π u = pre.replayPrefix c π L ++ b at eq
  rw [Answers,eq,target_prefix] at ans
  obtain ⟨put,fr,_⟩ := cpsIR_sem I _ _ copies v hv zv copies_static.2.1 copies_static.2.2
  have inv := inv_sem I (stage_static pre).1.wf hs
  dsimp only
  rw [stage,semXIR_seq,semXIR_seq] at inv ⊢
  exact ⟨inv,fun k => copied_level ans (history k) put,fun z hr hc hd ho =>
    (fr z hr (outside_copy ho)).trans ((fv z hr hc).trans (fu z hr hc hd ho))⟩
end Packed674.Columns14.PublicChain
end
end
section
namespace Packed674.Columns14.PublicTagged
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Packed674.Machine Lvm6.Balanced Layer Adaptive.DensePruning BEEP LeanVM.Parameters
open Lvm6.Whir LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner
open Lvm6.Subfield32.Fast PackedTable Table Cascade
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 24000
def public_terminal (p : PublicChain.Prefix) (finish : XIR) : XIR :=
  public_indexed (public_ingest (Input.stagedSetup (bitPrepare (.seq setLimits (PublicChain.stage p))))) finish
def FinishBounds (finish : XIR) := ∀ t,
  SafeStage finish ∧ outs finish t ≤ outCap ∧ sizeIR finish ≤ 302000 ∧
    Lvm.X.cost finish t ≤ 832000000000
theorem public_resources (p : PublicChain.Prefix) (finish : XIR) (bounds : FinishBounds finish) :
    PublicMachine.TerminalOk76 (public_terminal p finish) ∧ sizeIR (public_terminal p finish) ≤ 798400 := by
  let pre := bitPrepare (.seq setLimits (PublicChain.stage p))
  have st (i : Fin 3) : SafeStage (pre i) ∧ hasOut (pre i) = false := by
    obtain ⟨a,b,_⟩ := setLimits_static 0
    obtain ⟨c,d,_⟩ := (PublicChain.stage_static p)
    obtain ⟨e,f,_⟩ := bitInputs_static i 0
    unfold pre bitPrepare
    split
    · exact ⟨(a.seq c).seq e,by simp [hasOut,b,d,f]⟩
    · exact ⟨e,f⟩
  have setup (i : Fin 3) : SafeStage (Input.stagedSetup pre i) ∧
      hasOut (Input.stagedSetup pre i) = false :=
    ⟨(st i).1.seq (Input.rebuild_static i 0).1,by
      simp only [Input.stagedSetup,hasOut,(st i).2,(Input.rebuild_static i 0).2.1,Bool.or_self]⟩
  have n : sizeIR (Input.stagedSetup pre 0) + sizeIR (Input.stagedSetup pre 1) +
      sizeIR (Input.stagedSetup pre 2) ≤ 314000 := by
    have := (setLimits_static 0).2.2.1
    have := (PublicChain.stage_static p).2.2.1
    have := (bitInputs_static 0 0).2.2.1
    have := (bitInputs_static 1 0).2.2.1
    have := (bitInputs_static 2 0).2.2.1
    have := (Input.rebuild_static 0 0).2.2.1
    have := (Input.rebuild_static 1 0).2.2.1
    have top : sizeIR (Input.rebuild 2) ≤ 16730 := (Input.build_static 2 0).2.2.2.1
    simp only [Input.stagedSetup,pre,bitPrepare,show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 2 by decide,↓reduceIte,sizeIR]
    omega
  have m := (bounds 0).2.2.1
  refine (public_probe_resources (Input.stagedSetup pre) finish (fun i => (setup i).1)
    (fun i => (setup i).2) (bounds 0).1 (fun t => (bounds t).2.1) (by omega) ?_)
  intro t
  have := (bitInputs_static 0 t).2.2.2
  have := (bitInputs_static 1 t).2.2.2
  have := (bitInputs_static 2 t).2.2.2
  have := (Input.rebuild_static 0 t).2.2.2
  have := (Input.rebuild_static 1 t).2.2.2
  have := (Input.rebuild_static 2 t).2.2.2
  have := (bounds t).2.2.2
  have := (setLimits_static t).2.2.2
  have := (PublicChain.stage_static p).2.2.2 t
  simp only [Input.stagedSetup,pre,bitPrepare,show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 2 by decide,↓reduceIte,Lvm.X.cost]
  omega
end Packed674.Columns14.PublicTagged
end
