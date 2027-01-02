import SingleSlots76
import PublicScan76
import OpeningTrace76Draw
import SharedScan
import PrivateChain
import Machine76
section
namespace Packed674.Layer
open RecursionFast Lvm.X Lvm.Bip Multiproof.TruncatedMerkle Lvm6 Lvm6.Balanced
open Lvm6.Balanced.Rows (cursor)
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
def publicTag (l : Layer) (i : Nat) : UInt8 :=
  ((if i ≥ Trial.Entry.Opening.sites l then 160 else 128) + mchgDropBits (Trial.Entry.Opening.width l i)).toUInt8
def public_walk (l : Layer) (b slot : Nat) : Nat → Nat → XIR
  | _, 0 => .blk []
  | shift, d+1 => .seq (l.public_walk b slot (shift+1) d)
      (.seq (l.fetch (shift+1) (l.publicTag (2^d)) 0 b slot) (half shift))
def public_path (l : Layer) (b slot depth : Nat) : XIR :=
  .seq (l.public_walk b slot 0 depth)
    (l.fetch 0 (l.publicTag (max (Trial.Entry.Opening.sites l) (2^depth))) l.sortLeaf b slot)
def public_readRow (l : Layer) (b slot depth : Nat) : XIR :=
  .seq (l.public_path b slot depth) (.ite crOk (copyRow l) (.blk []))
theorem public_walk_static (l : Layer) (b slot shift d t : Nat) :
    let a := l.public_walk b slot shift d
    WF a ∧ LoK a ∧ NoLoopT a ∧ hasOut a = false ∧ ¬ Writes a crWA ∧
    sizeIR a ≤ 1 + d*434 ∧ cost a t ≤ 1 + d*7675 := by
  induction d generalizing shift with
  | zero => simp [public_walk,WF,LoK,NoLoopT,hasOut,Writes,sizeIR,cost,blkSteps]
  | succ d ih =>
    obtain ⟨w1,l1,n1,o1,f1,s1,c1⟩ := ih (shift+1)
    obtain ⟨w2,l2,n2,o2,s2,c2⟩ := fetch_static l (shift+1) (l.publicTag (2^d)) 0 b slot t
    obtain ⟨w3,l3,n3,o3,s3,c3,f3⟩ := half_static shift t
    dsimp only
    rw [public_walk]
    refine ⟨⟨w1,w2,w3⟩,⟨l1,l2,l3⟩,⟨n1,n2,n3⟩,?_,?_,?_,?_⟩
    · simp only [hasOut,o1,o2,o3,Bool.or_self]
    · exact not_or.mpr ⟨f1,not_or.mpr ⟨fetch_wa _ _ _ _ _ _,f3 _ (by simp)⟩⟩
    · rw [sizeIR,sizeIR,s2,show lookMchgDynSize 0 = 368 by decide]
      omega
    · rw [cost,cost,c2,show lookMchgDynCost 0 = 7610 by decide]
      omega
theorem public_path_static (l : Layer) (b slot d t : Nat) :
    let a := l.public_path b slot d
    WF a ∧ LoK a ∧ NoLoopT a ∧ hasOut a = false ∧ ¬ Writes a crWA ∧
    sizeIR a ≤ 402 + d*434 ∧ cost a t ≤ 7635 + d*7675 := by
  obtain ⟨w1,l1,n1,o1,f1,s1,c1⟩ := public_walk_static l b slot 0 d t
  obtain ⟨w2,l2,n2,o2,s2,c2⟩ := fetch_static l 0 (l.publicTag (max (Trial.Entry.Opening.sites l) (2^d))) l.sortLeaf b slot t
  refine ⟨⟨w1,w2⟩,⟨l1,l2⟩,⟨n1,n2⟩,?_,not_or.mpr ⟨f1,fetch_wa _ _ _ _ _ _⟩,?_,?_⟩
  · simp only [public_path,hasOut,o1,o2,Bool.or_self]
  · rw [public_path,sizeIR,s2]
    have : lookMchgDynSize l.sortLeaf ≤ 378 := by cases l <;> decide
    omega
  · rw [public_path,cost,c2,show lookMchgDynCost l.sortLeaf = 7610 by cases l <;> decide]; omega
theorem public_row_static (l : Layer) (b slot d t : Nat) :
    let a := l.public_readRow b slot d
    WF a ∧ NoLoopT a ∧ hasOut a = false ∧
    sizeIR a ≤ 485 + d*434 ∧ cost a t ≤ 8661 + d*7675 := by
  obtain ⟨w1,_,n1,o1,_,s1,c1⟩ := public_path_static l b slot d t
  obtain ⟨w2,n2,o2,s2,c2⟩ := copy_static l t
  refine ⟨⟨w1,w2,by simp [WF]⟩,⟨n1,n2,trivial⟩,?_,?_,?_⟩
  · simp [public_readRow,hasOut,o1,o2]
  · simp only [public_readRow,sizeIR,blkSteps,List.length_nil,ite_true]; omega
  · simp only [public_readRow,cost,blkSteps,List.length_nil,ite_true]; omega
def public_prepare (l : Layer) : XIR :=
  .seq (.blk [.const crOk 1,.const crK (toWord (Trial.Entry.Opening.deep l)),.op .ltu crB cursor crK])
    (.ite crB (offset (2^(Trial.Entry.Opening.depth l))) (offset ((Trial.Entry.Opening.sites l) - (Trial.Entry.Opening.deep l))))
def shortDepth (l : Layer) :=
  if Trial.Entry.Opening.deep l = Trial.Entry.Opening.sites l then 0
  else Trial.Entry.Opening.depth l - 1
def public_route (l : Layer) (body : Nat → XIR) : XIR :=
  .seq l.public_prepare (.ite crB (body (Trial.Entry.Opening.depth l)) (body l.shortDepth))
theorem public_prepare_static (l : Layer) (t : Nat) :
    WF l.public_prepare ∧ LoK l.public_prepare ∧ NoLoopT l.public_prepare ∧ hasOut l.public_prepare = false ∧
    sizeIR l.public_prepare = 13 ∧ cost l.public_prepare t = 10 ∧
    ∀ x, x ≠ crP → x ≠ crOk → x ≠ crK → x ≠ crB → ¬ Writes l.public_prepare x := by
  simp +decide [public_prepare,offset,WF,LoK,NoLoopT,hasOut,sizeIR,cost,blkSteps,Prim.dst,Writes,
    crK,crOk,crB,crP,regs]
  grind
def public_routedRead (l : Layer) (b slot : Nat) := l.public_route (l.public_readRow b slot)
theorem public_path_frame (l : Layer) (b slot depth z : Nat) (hz : 186 ≤ z) :
    ¬ Writes (l.public_path b slot depth) z := by
  have f (shift st : Nat) (tag : UInt8) : ¬ Writes (l.fetch shift tag st b slot) z := by
    have low : ∀ x ∈ [crK,rHdr,crAd,crX,crQn,crOk], x ≠ z := by
      intro x hx
      exact ne_of_lt (lt_of_lt_of_le ((by decide : ∀ j ∈ [crK,rHdr,crAd,crX,crQn,crOk], j < 186) x hx) hz)
    have h1 := (address_static l shift tag 0).2.2.2.2.2 z (low _ (by simp)).symm (low _ (by simp)).symm
    have h2 := nw_lookMchgDyn st b slot (r := z) (by omega)
      (by unfold rHa; omega) (by unfold rMkM; omega)
    simp only [fetch,seek,Writes,not_or]
    refine ⟨⟨h1,h2⟩,?_⟩
    simp [crGet,Writes,Prim.dst,crK,crAd,crX,crQn,crOk]; omega
  have w (shift d : Nat) : ¬ Writes (l.public_walk b slot shift d) z := by
    induction d generalizing shift with
    | zero => simp [public_walk,Writes]
    | succ d ih =>
      rw [public_walk]
      refine not_or.mpr ⟨ih _,not_or.mpr ⟨f _ _ _,?_⟩⟩
      simp [half,crChildPs,crLd4,Writes,Prim.dst,crHc,crB,crK,crTA,rQ0,rQ1,rQ2,rQ3]; omega
  exact not_or.mpr ⟨w _ _,f _ _ _⟩
theorem public_routed_static (l : Layer) (b slot t : Nat) :
    let a := l.public_routedRead b slot
    WF a ∧ NoLoopT a ∧ hasOut a = false ∧ sizeIR a ≤ 22415 ∧ cost a t ≤ 200900 ∧
      ∀ z, 186 ≤ z → ¬ Writes a z := by
  obtain ⟨w,_,n,o,s,c,f⟩ := public_prepare_static l t
  obtain ⟨w1,n1,o1,s1,c1⟩ := public_row_static l b slot (Trial.Entry.Opening.depth l) t
  obtain ⟨w2,n2,o2,s2,c2⟩ := public_row_static l b slot l.shortDepth t
  have short : l.shortDepth ≤ Trial.Entry.Opening.depth l - 1 := by
    unfold Layer.shortDepth
    split <;> omega
  have hh : (Trial.Entry.Opening.depth l) ≤ 25 := by cases l <;> decide
  refine ⟨⟨w,w1,w2⟩,⟨n,n1,n2⟩,?_,?_,?_,?_⟩
  · simp [public_routedRead,public_route,hasOut,o,o1,o2]
  · simp only [public_routedRead,public_route,sizeIR,s]; omega
  · simp only [public_routedRead,public_route,cost,c]; omega
  · intro z hz
    have h0 := f z (by unfold crP; omega) (by unfold crOk; omega)
      (by unfold crK; omega) (by unfold crB; omega)
    have cp : ¬ Writes (copyRow l) z := by
      simp [copyRow,crCopyG,crZeroG,crZeroBody,crCopyBody,Writes,Prim.dst,crQe,crCw,crNw,
        crV,crK,crMk,cr8,crWA,crTA,cTmp]; omega
    simp [public_routedRead,public_route,public_readRow,Writes,h0,cp,public_path_frame l b slot _ z hz]
def public_batch (l : Layer) (k : Fin 3) (b slot : Nat) : XIR :=
  .seq (batchStart k) (.loopK 196 198 (toWord (Rows.quota k))
    (.seq loadCursor (l.public_routedRead b slot)))
theorem public_batch_static (l : Layer) (k : Fin 3) (b slot t : Nat) :
    let a := l.public_batch k b slot
    WF a ∧ NoLoopT a ∧ hasOut a = false ∧ sizeIR a ≤ 22444 ∧
      cost a t ≤ 14 + Rows.quota k * 200915 := by
  obtain ⟨wf,nl,ho,sz,ct,nw⟩ := public_routed_static l b slot t
  obtain ⟨wr,_,nr,hr,fr⟩ := recall_static
  have hn := nw 196 (by decide)
  have hc := fr 196 (.inr (by decide))
  have hk : Rows.quota k < 2^64 := by have := Rows.quota_bound k; omega
  simp [public_batch,batchStart,WF,NoLoopT,hasOut,Writes,wf,nl,ho,wr,nr,hr,hn,hc,crWA,
    Prim.dst,regs,sizeIR,cost,blkSteps,toNat_toWord hk]
  have hs : sizeIR loadCursor = 11 := by decide
  have ht : cost loadCursor t = 11 := by simp [loadCursor,cost,blkSteps]
  refine ⟨?_,?_,?_⟩
  · decide
  · omega
  · rw [← Nat.add_assoc]
    exact Nat.add_lt_add_of_lt_of_le (by decide : 13 < 14) (Nat.mul_le_mul_left _ (by omega))
end Packed674.Layer
namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced RowFold Layer Adaptive.DensePruning
open Lvm6.Balanced.Rows (cursor)
open scoped NNReal Classical
set_option maxRecDepth 15000
set_option maxHeartbeats 1200000
def public_locate (k : Fin 3) : XIR :=
  .seq (prime k) ((tree k).public_route ((tree k).public_path XB.mem6B pLSlot))
def public_probePrefix (k : Fin 3) : XIR :=
  .seq (public_locate k) (.seq logical (PublicRows.coordinate k))
theorem public_locate_static (k : Fin 3) (t : Nat) :
    WF (public_locate k) ∧ LoK (public_locate k) ∧ NoLoopT (public_locate k) ∧ hasOut (public_locate k) = false ∧
    sizeIR (public_locate k) ≤ 22400 ∧ cost (public_locate k) t ≤ 200700 ∧
    ∀ z ∈ [cursor,196,209], ¬ Writes (public_locate k) z := by
  let l := tree k
  obtain ⟨w,lo,n,o,sz,ct,f⟩ := prime_static k t
  obtain ⟨wp,lp,np,op,sp,cp,fp⟩ := public_prepare_static l t
  obtain ⟨w1,l1,n1,o1,_,s1,c1⟩ := public_path_static l XB.mem6B pLSlot (Trial.Entry.Opening.depth l) t
  obtain ⟨w2,l2,n2,o2,_,s2,c2⟩ := public_path_static l XB.mem6B pLSlot l.shortDepth t
  have short : l.shortDepth ≤ Trial.Entry.Opening.depth l - 1 := by
    unfold Layer.shortDepth
    split <;> omega
  have hh : (Trial.Entry.Opening.depth l) ≤ 25 := by unfold l; fin_cases k <;> decide
  refine ⟨⟨w,wp,w1,w2⟩,⟨lo,lp,l1,l2⟩,⟨n,np,n1,n2⟩,?_,?_,?_,?_⟩
  · simp only [public_locate,public_route,hasOut,show tree k = l from rfl,o,op,o1,o2,Bool.or_self]
  · simp only [public_locate,public_route,sizeIR,show tree k = l from rfl,sp]; omega
  · simp only [public_locate,public_route,cost,show tree k = l from rfl,cp]; omega
  · intro z hz
    have high : 186 ≤ z := by simp [cursor] at hz; omega
    have a := fp z (by unfold crP; omega) (by unfold crOk; omega)
      (by unfold crK; omega) (by unfold crB; omega)
    simp [public_locate,public_route,Writes,f _ hz,show tree k = l from rfl,a,public_path_frame l _ _ _ z high]
theorem public_prefix_static (k : Fin 3) (t : Nat) :
    Rows.SafeProbe (public_probePrefix k) ∧ LoK (public_probePrefix k) ∧ ¬ Writes (public_probePrefix k) 209 ∧
    sizeIR (public_probePrefix k) ≤ 22430 ∧ cost (public_probePrefix k) t ≤ 200730 := by
  obtain ⟨w,lo,n,o,sz,ct,f⟩ := public_locate_static k t
  obtain ⟨⟨wc,_,nc,oc,fc,_⟩,sc,cc⟩ := PublicRows.coord_static k
  have cl : LoK (PublicRows.coordinate k) := by simp [PublicRows.coordinate,PublicRows.addresses,LoK,Prim.dst,regs]
  have fr (z : Nat) (hz : z ∈ [cursor,196,209]) : ¬ Writes (public_probePrefix k) z := by
    have high : 195 ≤ z := by simp [cursor] at hz; omega
    simp [public_probePrefix,Writes,f z hz,logical,PublicRows.coordinate,PublicRows.addresses,Prim.dst,crP]
    omega
  refine ⟨⟨⟨w,by simp [logical,WF,Prim.dst,crP],wc⟩,⟨n,trivial,nc⟩,?_,
    fr _ (by simp),fr _ (by simp)⟩,⟨lo,by simp [logical,LoK,Prim.dst,regs,crP],cl⟩,
    fr _ (by simp),?_,?_⟩
  · simp [public_probePrefix,logical,hasOut,o,oc]
  · simp [public_probePrefix,logical,sizeIR,blkSteps,sc]; omega
  · simp [public_probePrefix,logical,cost,blkSteps,cc]; omega
def public_load (public_probe restore : Fin 3 → XIR) (k : Fin 3) : XIR :=
  .seq (PublicRows.collect k (public_probe k)) (.seq (restore k) ((tree k).public_batch k XB.mem6B pLSlot))
def public_work (public_probe restore : Fin 3 → XIR) (k : Fin 3) (t : Nat) :=
  Opening76Domain.domainSize k * cost (public_probe k) t + cost (restore k) t
theorem public_load_static (public_probe restore : Fin 3 → XIR) (k : Fin 3)
    (hp : Rows.SafeProbe (public_probe k)) (hr : SafeStage (restore k)) (ho : hasOut (restore k) = false) :
    SafeStage (public_load public_probe restore k) ∧ hasOut (public_load public_probe restore k) = false ∧
    sizeIR (public_load public_probe restore k) ≤ sizeIR (public_probe k) + sizeIR (restore k) + 22536 ∧
    ∀ t, cost (public_load public_probe restore k) t ≤ public_work public_probe restore k t +
      (37 + Opening76Domain.domainSize k * (52 + 10*Rows.quota k) + Rows.quota k * 200915) := by
  obtain ⟨w,n,o,sz,ct⟩ := PublicRows.collect_static k hp
  obtain ⟨w',n',o',sz',_⟩ := Layer.public_batch_static (tree k) k XB.mem6B pLSlot 0
  have a : SafeStage (PublicRows.collect k (public_probe k)) :=
    ⟨w,fun _ _ _ s _ _ _ _ _ => boundsOk_of_noLoopT' n s⟩
  have b : SafeStage ((tree k).public_batch k XB.mem6B pLSlot) :=
    ⟨w',fun _ _ _ s _ _ _ _ _ => boundsOk_of_noLoopT' n' s⟩
  refine ⟨a.seq (hr.seq b),?_,?_,?_⟩
  · simp only [public_load,hasOut,o,ho,o',Bool.or_self]
  · simp only [public_load,sizeIR,sz]; omega
  · intro t
    have hu := (Layer.public_batch_static (tree k) k XB.mem6B pLSlot t).2.2.2.2
    simp only [public_load,cost,ct,public_work,Nat.mul_add]
    omega
def public_probe (k : Fin 3) : XIR := .seq (public_probePrefix k) (eligible k)
theorem public_probe_static (k : Fin 3) (t : Nat) :
    Rows.SafeProbe (public_probe k) ∧ sizeIR (public_probe k) ≤ 24851 ∧ cost (public_probe k) t ≤ 203151 + 44*terms k := by
  obtain ⟨⟨w,n,o,c,a⟩,_,_,sz,ct⟩ := public_prefix_static k t
  obtain ⟨⟨w',n',o',c',a'⟩,sz',ct',_⟩ := eligible_static k t
  exact ⟨⟨⟨w,w'⟩,⟨n,n'⟩,by simp [public_probe,hasOut,o,o'],not_or.mpr ⟨c,c'⟩,not_or.mpr ⟨a,a'⟩⟩,
    by simp only [public_probe,sizeIR]; omega,by simp only [public_probe,cost]; omega⟩
def public_ingest (setup : Fin 3 → XIR) (k : Fin 3) : XIR := .seq (setup k) (public_load public_probe restore k)
theorem public_ingest_static (setup : Fin 3 → XIR) (k : Fin 3)
    (hs : SafeStage (setup k)) (ho : hasOut (setup k) = false) :
    SafeStage (public_ingest setup k) ∧ hasOut (public_ingest setup k) = false ∧
    sizeIR (public_ingest setup k) ≤ sizeIR (setup k) + 47428 ∧
    ∀ t, cost (public_ingest setup k) t ≤ cost (setup k) t + (78 +
      Opening76Domain.domainSize k * (203203 + 44*terms k + 10*Rows.quota k) + Rows.quota k*200915) := by
  obtain ⟨sr,orr,szr,cr⟩ := restore_static k
  obtain ⟨hp,szp,_⟩ := public_probe_static k 0
  obtain ⟨hw,oh,sz,ct⟩ := public_load_static public_probe restore k hp sr orr
  refine ⟨hs.seq hw,by simp [public_ingest,hasOut,ho,oh],?_,?_⟩
  · simp only [public_ingest,sizeIR]; omega
  · intro t
    have hc := ct t
    unfold public_work at hc
    have ht := Nat.mul_le_mul_left (Opening76Domain.domainSize k) (public_probe_static k t).2.2
    have hr := cr t
    simp only [public_ingest,cost]
    rw [show 203203 + 44*terms k + 10*Rows.quota k =
      (203151 + 44*terms k) + (52 + 10*Rows.quota k) by omega,Nat.mul_add (Opening76Domain.domainSize k) (203151 + _)]
    omega
theorem public_scan_and_decode_budget (t : Nat) :
    let d := Decoder.columns
    let r := PublicScan.scan
    sizeIR (r 0) + sizeIR (r 1) + sizeIR (r 2) +
      (sizeIR (d 0) + sizeIR (d 1) + sizeIR (d 2)) ≤ 38874 ∧
    cost (r 0) t + cost (r 1) t + cost (r 2) t +
      (cost (d 0) t + cost (d 1) t + cost (d 2) t) ≤ 8424864461383 + 91*t := by
  obtain ⟨a,b⟩ := Opening76Domain.scans t
  obtain ⟨c,d⟩ := Decoder.columns_budget t
  dsimp only
  constructor <;> omega
def public_level (i : Fin 3) (public_ingest : XIR) : XIR :=
  .seq (PublicScan.scan i.val) (.seq public_ingest (Decoder.columns i))
def public_pipeline (public_ingest : Fin 3 → XIR) (finish : XIR) : XIR :=
  .seq (public_level 2 (public_ingest 2)) (.seq (public_level 1 (public_ingest 1)) (.seq (public_level 0 (public_ingest 0)) finish))
end Packed674.Machine
end
section
namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced RowFold Layer Adaptive.DensePruning
open Lvm6.Balanced.Rows (cursor)
open scoped NNReal Classical
set_option maxRecDepth 15000
set_option maxHeartbeats 1200000
theorem public_level_safe (i : Fin 3) {p : XIR} (h : SafeStage p) : SafeStage (public_level i p) := by
  have a : SafeStage (PublicScan.scan i.val) :=
    ⟨(PublicScan.scan_static _).1,fun c π L s hp _ ht hs _ => PublicScan.scan_bounds c π L s hs (lt_of_le_of_lt hp (by unfold outCap; decide)) ht _⟩
  obtain ⟨hw,hl,_⟩ := Decoder.columns_static i
  have b : SafeStage (Decoder.columns i) :=
    ⟨hw,fun _ _ _ s _ _ _ _ _ => boundsOk_of_noLoopT' hl s⟩
  exact a.seq (h.seq b)
theorem public_level_outputs (i : Fin 3) (p : XIR) (t : Nat) (h : hasOut p = false) :
    outs (public_level i p) t = 0 := by
  apply no_outputs
  simp only [public_level,hasOut,h,(PublicScan.scan_static i.val).2.1,
    (Decoder.columns_static i).2.2.1,Bool.or_self]
theorem public_pipeline_resources (public_ingest : Fin 3 → XIR) (finish : XIR)
    (hi : ∀ i, SafeStage (public_ingest i)) (hf : SafeStage finish)
    (ho : ∀ i, hasOut (public_ingest i) = false) (hout : ∀ t, outs finish t ≤ outCap)
    (hz : sizeIR (public_ingest 0) + sizeIR (public_ingest 1) + sizeIR (public_ingest 2) + sizeIR finish ≤ 759517)
    (hc : ∀ t, cost (public_ingest 0) t + cost (public_ingest 1) t + cost (public_ingest 2) t + cost finish t ≤
      272981392771528 + 9909*t) :
    PublicMachine.TerminalOk76 (public_pipeline public_ingest finish) ∧ sizeIR (public_pipeline public_ingest finish) ≤ 798400 := by
  have safe : SafeStage (public_pipeline public_ingest finish) :=
    (public_level_safe 2 (hi 2)).seq ((public_level_safe 1 (hi 1)).seq ((public_level_safe 0 (hi 0)).seq hf))
  refine ⟨⟨safe.wf,safe.bounds,?_,?_⟩,?_⟩
  · intro t
    have budget := (public_scan_and_decode_budget t).2
    have rem := hc t
    simp only [public_pipeline,public_level,cost,show (2 : Fin 3).val = 2 from rfl,
      show (1 : Fin 3).val = 1 from rfl,Fin.val_zero]
    omega
  · intro t
    simp only [public_pipeline,outs,public_level_outputs _ _ _ (ho _),Nat.zero_add]
    exact hout t
  · have budget := (public_scan_and_decode_budget 0).1
    simp only [public_pipeline,public_level,sizeIR,show (2 : Fin 3).val = 2 from rfl,
      show (1 : Fin 3).val = 1 from rfl,Fin.val_zero]
    omega
def public_indexed (loadRows : Fin 3 → XIR) (finish : XIR) : XIR :=
  public_pipeline (indexedIngest loadRows) finish
theorem public_indexed_resources (loadRows : Fin 3 → XIR) (finish : XIR)
    (hi : ∀ i, SafeStage (loadRows i)) (hf : SafeStage finish)
    (ho : ∀ i, hasOut (loadRows i) = false) (hout : ∀ t, outs finish t ≤ outCap)
    (hz : sizeIR (loadRows 0) + sizeIR (loadRows 1) + sizeIR (loadRows 2) + sizeIR finish ≤ 758692)
    (hc : ∀ t, cost (loadRows 0) t + cost (loadRows 1) t + cost (loadRows 2) t + cost finish t ≤
      272981392768776 + 2309*t) :
    PublicMachine.TerminalOk76 (public_indexed loadRows finish) ∧ sizeIR (public_indexed loadRows finish) ≤ 798400 := by
  refine public_pipeline_resources (indexedIngest loadRows) finish ?_ hf ?_ hout ?_ ?_
  · intro i
    unfold indexedIngest
    split
    · exact index_safe.seq (hi i)
    · exact hi i
  · intro i
    unfold indexedIngest
    split <;> simp only [hasOut,(index_static 0).2.1,ho,Bool.or_self]
  · have := (index_static 0).1
    simp only [indexedIngest,show (0 : Fin 3) ≠ 2 by decide,show (1 : Fin 3) ≠ 2 by decide,
      ↓reduceIte,sizeIR]
    omega
  · intro t
    have := (index_static t).2.2
    have h := hc t
    simp only [indexedIngest,show (0 : Fin 3) ≠ 2 by decide,show (1 : Fin 3) ≠ 2 by decide,
      ↓reduceIte,cost]
    omega
theorem public_probe_resources (setup : Fin 3 → XIR) (finish : XIR)
    (hs : ∀ i, SafeStage (setup i)) (ho : ∀ i, hasOut (setup i) = false)
    (hf : SafeStage finish) (hout : ∀ t, outs finish t ≤ outCap)
    (hz : sizeIR (setup 0) + sizeIR (setup 1) + sizeIR (setup 2) + sizeIR finish ≤ 616408)
    (hc : ∀ t, cost (setup 0) t + cost (setup 1) t + cost (setup 2) t +
      cost finish t ≤ 215000000000000 + 2309*t) :
    PublicMachine.TerminalOk76 (public_indexed (public_ingest setup) finish) ∧ sizeIR (public_indexed (public_ingest setup) finish) ≤ 798400 := by
  have h (k : Fin 3) := public_ingest_static setup k (hs k) (ho k)
  refine public_indexed_resources _ finish (fun i => (h i).1) hf (fun i => (h i).2.1)
    hout ?_ ?_
  · have a := (h 0).2.2.1
    have b := (h 1).2.2.1
    have c := (h 2).2.2.1
    omega
  · intro t
    have a := (h 0).2.2.2 t
    have b := (h 1).2.2.2 t
    have c := (h 2).2.2.2 t
    specialize hc t
    norm_num [Opening76Domain.domainSize,Rows.quota,Recovery.quota,terms,Recovery.degree] at a b c
    omega
end Packed674.Machine
end
