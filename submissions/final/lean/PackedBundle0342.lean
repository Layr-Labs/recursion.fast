import PackedBundle0341
import PackedBundle0331
import PackedBundle0339
import Batteries.Tactic.OpenPrivate

section ScopePackedRootSearch


namespace Packed674.Layer
open RecursionFast Lvm.FS Lvm.X Lvm.Bip Multiproof.TruncatedMerkle Packed674.Machine
set_option maxRecDepth 5000
variable {L : Log} {l : Layer} {root : Digest} {j : Fin L.length}

theorem RootEntry.clear (e : RootEntry l L root j) (q : ByteArray) :
    ¬ l.Competing 1 (L.take j.val) q root := by
  rintro ⟨q',d,mem,_,_,_,eq⟩
  rw [show l.width 1 = 32 from rfl,trimMchg_32,trimMchg_32] at eq
  subst d
  obtain ⟨k,hk,h⟩ := List.mem_iff_getElem.mp mem
  rw [List.length_take] at hk
  rw [List.getElem_take] at h
  have same := congrArg Fin.val (e.unique ⟨k,by omega⟩ (congrArg Prod.snd h))
  dsimp at same
  omega

def rootSearch (l : Layer) (base slot : Nat) : XIR :=
  .seq (l.fetch l.height (l.nodeTag 1) 0 base slot)
    (.blk [.const crK (toWord 14),.op .add crSep crX crK])

theorem rootSearch_static (l : Layer) (base slot t : Nat) :
    let a := l.rootSearch base slot
    WF a ∧ LoK a ∧ NoLoopT a ∧ hasOut a = false ∧
    sizeIR a ≤ 30 + lookMchgDynSize 0 ∧ cost a t ≤ 30 + lookMchgDynCost 0 := by
  obtain ⟨wf,lo,n,o,sz,ct⟩ := fetch_static l l.height (l.nodeTag 1) 0 base slot t
  simp +decide [rootSearch,WF,LoK,NoLoopT,hasOut,wf,lo,n,o,crK,crSep,sizeIR,cost,sz,ct,blkSteps]

theorem add14 (I : Array Word) (v : St) (hv : Inv v.M) (n : Nat) (hx : rd v.M crX = toWord n) :
    rd (semXIR I (.blk [.const crK (toWord 14),.op .add crSep crX crK]) v).M crSep = toWord (n+14) := by
  rw [kc_blk_rd (by simp [Prim.dst,crK,crSep]) I v hv.1]
  simp [kcEval,kcStep,upd,XOp.eval,crK,crSep,crX] at hx ⊢
  rw [hx]
  simp [toWord,BitVec.ofNat_add]

set_option maxHeartbeats 200000 in
theorem RootEntry.search {c : Digest} {π : Proof} (e : RootEntry l L root j)
    (r : Reader c π L) (bound : j.val < r.cutoff) (s : St)
    (ready : Ready r (l.leaf 0) s) (ht : target s = lanes root) :
    let t := semXIR (crTape c π L) (l.rootSearch r.base r.slot) s
    Inv t.M ∧ rd t.M crSep = toWord (posE4 r.start L (j.val+1)) ∧
      ∀ a, regs ≤ a → rd t.M a = rd s.M a := by
  dsimp only
  obtain ⟨a,b,he⟩ := e.query
  let q := ByteArray.mk (trimMchg (l.width (2*1)) a).toArray ++ ByteArray.mk (trimMchg (l.width (2*1)) b).toArray
  have big : 1 < l.count := by cases l <;> decide
  have len : q.size = if 1 < l.count then 64 else 256 := by
    have size (d : Digest) : (ByteArray.mk d.toArray).size = 32 := d.size_toArray
    simp only [q,ByteArray.size_append,size,ite_eq_left big]
  have key : L[j.val].1 = q ++ l.header 1 := by rw [he]; rfl
  have digest : L[j.val].2 = root := congrArg Prod.snd he
  have rootTarget : target s = lanes (trimMchg (l.width 1) L[j.val].2) := by
    rw [digest,show l.width 1 = 32 from rfl,trimMchg_32]; exact ht
  have clear : ¬ l.Competing 1 (L.take j.val) (q ++ l.header 1) L[j.val].2 := by rw [digest]; exact e.clear _
  have fetch := fetch_exact l r s 0 l.height 1 (by omega) (by cases l <;> decide)
    (by cases l <;> decide) ready (l.nodeTag 1) rfl 0 (by rw [ite_eq_left big])
    j.val bound q key len rootTarget clear
  let I := crTape c π L
  let v := semXIR I (l.fetch l.height (l.nodeTag 1) 0 r.base r.slot) s
  have hv : Inv v.M := fetch.1.inv
  have hx : rd v.M crX = toWord (posE4 r.start L j.val) := fetch.2.1
  obtain ⟨wf,lo,_⟩ := rootSearch_static l r.base r.slot 0
  refine ⟨inv_sem I wf ready.inv,?_,hframeK I _ s lo⟩
  rw [rootSearch,semXIR_seq,e.position]
  exact add14 I v hv _ hx

end Packed674.Layer

end ScopePackedRootSearch

section ScopePackedBEEPJointPrice



namespace Packed674.BEEP
open RecursionFast Lvm Lvm6 Lvm6.Balanced Adaptive Adaptive.DensePruning
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir LeanVM.Parameters Finset
open Machine ProbePath Layer
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 900000

theorem density_window {n : Nat} {α β : Type} [Fintype α] [Fintype β] [Nonempty β]
    (proj : (Fin n → E2) → α) (bad : Finset α)
    (pad : (Fin n → E2) → β) (inj : Function.Injective (fun x => (proj x,pad x)))
    (size : Fintype.card α * Fintype.card β = Fintype.card (Fin n → E2)) :
    density (window proj bad) ≤ density bad := by
  have pos : 0 < Fintype.card α := Nat.pos_of_mul_pos_right
    (by rw [size]; exact Fintype.card_pos : 0 < Fintype.card α * Fintype.card β)
  have h : (window proj bad).card ≤ (bad ×ˢ (univ : Finset β)).card :=
    card_le_card_of_injOn _ (fun x hx => mem_product.mpr ⟨(window_mem _ _ _).mp hx,mem_univ _⟩) inj.injOn
  rw [card_product,card_univ] at h
  rw [density,density,div_le_div_iff₀ (by positivity) (by exact_mod_cast pos)]
  have he := Nat.mul_le_mul_right (Fintype.card α) h
  rw [mul_assoc,mul_comm (Fintype.card β),size] at he
  exact_mod_cast he

variable {k : Fin 3} (x : Position k → Word) (data : Position k → ByteArray)

def jointWindow (Q : Wd E2 (univ.image x).card 4) (A : Nat) :=
  seedWindow x Q A ∪ window fullProbes (conflicts x data)

theorem joint_card (hm : ¬ MarkedFamily x) (hr : ¬ Repeats 16 x)
    (Q : Wd E2 (univ.image x).card 4) (A : Nat) (ha : agreement k ≤ A) :
    (jointWindow x data Q A).card * 2^128 ≤ Wire.seedPrice (tree k) * (2^128)^30 := by
  have rate : density (jointWindow x data Q A) ≤ ProbePath.reserve (Wire.seedPrice (tree k)) := by
    obtain ⟨big,size⟩ := dimensions x hr
    refine (union_density _ _).trans ((add_le_add ?_ (conflict_rate x data hm hr)).trans (spare k))
    exact (density_window _ _ _ (pack_inj 3 6) (pack_card 3 6).symm).trans
      (path_bound _ _ _ _ big size (path_valid k) (path_lists x hm _ (by decide) Q A ha))
  rw [density,ProbePath.reserve,Fintype.card_fun,Fintype.card_fin,card_E2,
    div_le_div_iff₀ (by positivity) (by positivity)] at rate
  exact_mod_cast rate

end
end Packed674.BEEP

end ScopePackedBEEPJointPrice

section ScopePackedCutoff


namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Multiproof.TruncatedMerkle
set_option maxRecDepth 5000

def saveCut (k : Fin 3) : XIR :=
  .seq (.blk [.const 210 (toWord (headerAddr k))]) (.store 210 crSep)

def findCut (k : Fin 3) : XIR :=
  .seq ((tree k).rootSearch XB.mem6B pLSlot) (saveCut k)

theorem findCut_static (k : Fin 3) (t : Nat) :
    SafeStage (findCut k) ∧ hasOut (findCut k) = false ∧
    sizeIR (findCut k) ≤ 40 + lookMchgDynSize 0 ∧ cost (findCut k) t ≤ 40 + lookMchgDynCost 0 := by
  obtain ⟨wf,_,nl,o,sz,ct⟩ := rootSearch_static (tree k) XB.mem6B pLSlot t
  have hw : WF (findCut k) ∧ NoLoopT (findCut k) := by
    exact ⟨⟨wf,by simp +decide [saveCut,WF,Prim.dst]⟩,nl,by simp [saveCut,NoLoopT]⟩
  refine ⟨⟨hw.1,fun _ _ _ s _ _ _ _ _ => boundsOk_of_noLoopT' hw.2 s⟩,?_⟩
  simp [findCut,saveCut,hasOut,o,sizeIR,cost,blkSteps] at *
  omega

theorem saveCut_sem (k : Fin 3) (I : Array Word) (s : St) (hs : X.Inv s.M)
    (mem : XB.mem6B ≤ s.M.size) :
    let t := semXIR I (saveCut k) s
    X.Inv t.M ∧ rd t.M (headerAddr k) = rd s.M crSep ∧
      ∀ a, regs ≤ a → a ≠ headerAddr k → rd t.M a = rd s.M a := by
  let v := semXIR I (.blk [.const 210 (toWord (headerAddr k))]) s
  have hv : X.Inv v.M := inv_sem I (by simp [WF,Prim.dst]) hs
  have addr : rd v.M 210 = toWord (headerAddr k) := by
    unfold v
    rw [kc_blk_rd (by simp [Prim.dst]) I s hs.1]
    simp [kcEval,kcStep,upd]
  have fr (a : Nat) (ne : a ≠ 210) : rd v.M a = rd s.M a := by
    unfold v
    rw [kc_blk_rd (by simp [Prim.dst]) I s hs.1]
    simp [kcEval,kcStep,upd,ne]
  have hlt : headerAddr k < XB.mem6B := by fin_cases k <;> decide
  obtain ⟨e,h,i⟩ := store_sem I v hv (by decide : 210 ≠ cTmp) (by decide : crSep ≠ cTmp)
    addr (header_bounds k).2.2.2 (by fin_cases k <;> decide) (by simpa [v] using hlt.trans_le mem)
  rw [saveCut,semXIR_seq]
  refine ⟨i,e.trans (fr _ (by decide)),fun a ha ne => ?_⟩
  unfold regs at ha
  exact (h a ne (by unfold cTmp; omega)).trans (fr a (by omega))

variable {c : Digest} {π : Proof} {L : Log} {root : Digest} {k : Fin 3} {j : Fin L.length}

theorem findCut_sem (r : Reader c π L) (entry : RootEntry (tree k) L root j)
    (bound : j.val < r.cutoff) (s : St) (ready : Ready r ((tree k).leaf 0) s)
    (ht : Layer.target s = lanes root) (base : r.base = XB.mem6B) (slot : r.slot = pLSlot)
    (mem : XB.mem6B ≤ s.M.size) (stored : storedRoot k s.M = lanes root) :
    let t := semXIR (crTape c π L) (findCut k) s
    X.Inv t.M ∧ Staged k {r with cutoff := j.val+1, hc := entry.successor} root t.M ∧
      ∀ a, regs ≤ a → a ≠ headerAddr k → rd t.M a = rd s.M a := by
  let I := crTape c π L
  let v := semXIR I ((tree k).rootSearch r.base r.slot) s
  obtain ⟨hv,sep,fr⟩ := entry.search r bound s ready ht
  obtain ⟨inv,hdr,keep⟩ := saveCut_sem k I v hv (by simpa [v] using mem)
  have frame (a : Nat) (ha : regs ≤ a) (ne : a ≠ headerAddr k) :=
    (keep a ha ne).trans (fr a ha)
  dsimp only
  rw [findCut,semXIR_seq,← base,← slot]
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
set_option maxRecDepth 5000

theorem findCut_lookup {c : Digest} {π : Proof} {L : Log} {root : Digest} {k : Fin 3}
    {j : Fin L.length} (r : Reader c π L) (entry : RootEntry (tree k) L root j)
    (bound : j.val < r.cutoff) (s : St) (ready : Ready r ((tree k).leaf 0) s)
    (ht : Layer.target s = lanes root) (base : r.base = XB.mem6B) (slot : r.slot = pLSlot)
    (mem : XB.mem6B ≤ s.M.size) (stored : storedRoot k s.M = lanes root)
    {p : Nat} {row : ByteArray} (op : (tree k).Opened root L p row)
    (hc : (tree k).Clear {r with cutoff := j.val+1, hc := entry.successor} root p)
    (early : ∀ shift i, (tree k).leaf p / 2^shift = i → 0 < i →
      ¬ (tree k).LateEdge root L (j.val+1) i)
    (position : rd (semXIR (crTape c π L) (findCut k) s).M cursor = toWord p) :
    let v := semXIR (crTape c π L) (.seq (findCut k) (locate k)) s
    rd v.M crOk = 1 ∧ ∃ a, ∃ ha : a < L.length,
      L[a].1 = row ++ (tree k).header ((tree k).leaf p) ∧
      rd v.M crX = toWord (posE4 r.start L a) ∧ rd v.M crQn = toWord L[a].1.size := by
  obtain ⟨inv,stage,_⟩ := findCut_sem r entry bound s ready ht base slot mem stored
  rw [semXIR_seq]
  exact locate_sem _ inv stage p position row (op.freeze entry.early early) hc

end Packed674.Machine

end ScopePackedCutoff

section ScopePackedBook


namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS LeanVM.Parameters Finset
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 5000

def blank : Ledger := ⟨false,[]⟩

-- A choice is made from the prefix and current request, before seeing
-- its answer. The first request is reserved for the domain charge.
structure Action (L : Log) (q : ByteArray) where
  response : Digest → Ledger
  price : Issued L q (fun a => (response a).value)

abbrev Policy := ∀ L q, Action L q

def Action.skip (L : Log) (q : ByteArray) : Action L q :=
  ⟨fun _ => blank,by simpa [blank,Ledger.value,reserve] using (Issued.none (L := L) (q := q))⟩

def Action.field {L q} (chain : Chain L q) (price : Nat) (bad : Finset E2)
    (bound : bad.card ≤ price) : Action L q :=
  ⟨fun a => ⟨decide (a ∈ Wire.charged price bad),[]⟩,by
    simpa [Ledger.value,reserve] using Issued.field chain price bad bound⟩

def Action.pair {L q} (chain : Chain L q) (price : Nat) (bad : Finset (E2 × E2))
    (bound : bad.card ≤ price*2^128) : Action L q :=
  ⟨fun a => ⟨false,[pairPending (digestBytes a ++ ByteArray.empty) (Wire.pairCharge price bad) a]⟩,
    by simpa [Ledger.value,reserve,pending_pair] using Issued.pair chain price bad bound⟩

def due (ps : List Pending) (q : ByteArray) (a : Digest) :=
  ∃ p ∈ ps, q = p.query ∧ 1 ≤ p.loss a

def unpaid (ps : List Pending) (q : ByteArray) :=
  ps.filter (fun p => decide (q ≠ p.query))

def post (b : Ledger) (q : ByteArray) (a : Digest) (new : Ledger) : Ledger :=
  ⟨b.failed || new.failed || decide (due b.pending q a),unpaid b.pending q ++ new.pending⟩

theorem due_cost {ps : List Pending} {q : ByteArray} {a : Digest}
    (h : due ps q a) : 1 ≤ settle ps q a := by
  obtain ⟨p,hp,rfl,hp'⟩ := h
  induction ps with
  | nil => cases hp
  | cons x xs ih =>
    rw [settle,List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hp with rfl|hm
    · exact le_trans (by simpa [Pending.after] using hp') le_self_add
    · exact (ih hm).trans le_add_self

theorem unpaid_cost (ps : List Pending) (q : ByteArray) (a : Digest) :
    reserve (unpaid ps q) ≤ settle ps q a := by
  induction ps with
  | nil => simp [unpaid,reserve,settle]
  | cons p ps ih =>
    by_cases h : q = p.query
    · simpa [unpaid,reserve,settle,h] using (ih.trans (show settle ps q a ≤ p.after q a + settle ps q a from le_add_self))
    · simpa [unpaid,reserve,settle,h,Pending.after] using add_le_add_right ih p.mean

theorem post_bound (b : Ledger) (q : ByteArray) (a : Digest) (new : Ledger)
    (hb : b.failed = false) :
    (post b q a new).value ≤ settle b.pending q a + new.value := by
  by_cases hn : new.failed = true
  · simp [post,Ledger.value,hn]
  by_cases hd : due b.pending q a
  · simpa [post,Ledger.value,hd,hn,hb] using
      (due_cost hd).trans (show settle b.pending q a ≤ settle b.pending q a + reserve new.pending from le_self_add)
  · simpa [post,Ledger.value,hd,hn,hb,reserve] using
      add_le_add_left (unpaid_cost b.pending q a) (reserve new.pending)

def account (policy : Policy) (L : Log) : Ledger :=
  L.reverseRecOn blank fun prev e b =>
    if prev = [] then blank else post b e.1 e.2 ((policy prev e.1).response e.2)

theorem account_add (policy : Policy) (L : Log) (q : ByteArray) (a : Digest) :
    account policy (L ++ [(q,a)]) =
      if L = [] then blank else post (account policy L) q a ((policy L q).response a) := by
  simp [account,List.reverseRecOn]

attribute [local irreducible] Lvm6.Balanced.PackedTable.risk
set_option linter.constructorNameAsVariable false in
theorem accounted (policy : Policy) : Accounted (account policy) where
  initial := by simp [account,List.reverseRecOn,blank,Ledger.value,reserve]
  seed := by
    intro q a _
    simpa only [List.nil_append] using
      (show (account policy ([] ++ [(q,a)])).value = 0 by rw [account_add]; simp [blank,Ledger.value,reserve])
  transition := by
    intro L q ne _ _ h _
    refine ⟨_,(policy L q).price,fun a _ => ?_⟩
    rw [account_add,ite_eq_right ne]
    exact post_bound _ _ _ _ (Ledger.live (lt_of_le_of_lt le_self_add h)).1

end
end Packed674.Machine

end ScopePackedBook

section ScopePackedExtRoot



namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Multiproof.TruncatedMerkle
set_option maxRecDepth 7000
set_option maxHeartbeats 450000

def rootOffset : Fin 3 → Nat | 0 => 6208 | 1 => 7280 | 2 => 12408

def readRoot (l : Fin 3) : XIR :=
  cpsIR (tapeRange (rootOffset l/8) (headerAddr l+1) 4)

theorem readRoot_static (l : Fin 3) (t : Nat) :
    SafeStage (readRoot l) ∧ hasOut (readRoot l) = false ∧
    sizeIR (readRoot l) ≤ 88 ∧ cost (readRoot l) t ≤ 88 := by
  refine ⟨⟨wf_cpsIR _,fun _ _ _ s _ _ _ _ _ => boundsOk_of_noLoopT' (noLoopT_cpsIR _) s⟩,
    hasOut_cpsIR _,(sizeIR_cpsIR _).trans ?_,(cost_cpsIR t _).trans ?_⟩ <;>
    simp only [tapeRange,List.length_map,List.length_range] <;> decide

theorem seed_digest (u : Wire.Cursor) (h : u.k+32 ≤ u.pi.size) :
    Wire.seedRoot u = rdD (u.pi.data.toList.take u.pi.size) u.k := by
  apply Vector.ext
  intro i hi
  have bound : i < (u.pi.extract u.k (u.k+32)).size := by rw [ByteArray.size_extract]; omega
  have r : u.k+i < u.pi.data.size := by rw [ByteArray.size_data]; omega
  simp only [Wire.seedRoot,Vector.getElem_ofFn,getElem!_pos (u.pi.extract u.k (u.k+32)) i bound,
    rdD,Lvm.FS.dg,List.getD_eq_getElem?_getD,List.getElem?_drop,List.getElem?_take,
    show u.k+i < u.pi.size by omega,ite_true,Array.getElem?_toList,
    Array.getElem?_eq_getElem r,Option.getD_some,ByteArray.getElem_eq_getElem_data,
    ByteArray.data_extract,Array.getElem_extract]

theorem readRoot_sem (l : Fin 3) (c : Digest) (u : Wire.Cursor) (L : Log)
    (s : St) (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (len : u.k+32 ≤ u.pi.size) (off : u.k = rootOffset l) :
    let t := semXIR (crTape c u.pi L) (readRoot l) s
    X.Inv t.M ∧ storedRoot l t.M = Multiproof.TruncatedMerkle.lanes (Wire.seedRoot u) ∧
      ∀ z, regs ≤ z → (z ≤ headerAddr l ∨ headerAddr l+5 ≤ z) → rd t.M z = rd s.M z := by
  obtain ⟨inv,out,frame⟩ := tapeRange_sem (crTape c u.pi L) s hs (rootOffset l/8) (headerAddr l+1)
    4 (by fin_cases l <;> decide) (le_trans (by fin_cases l <;> decide) hz)
    (by fin_cases l <;> decide) (by fin_cases l <;> decide)
  refine ⟨inv,?_,fun z hz' h => frame z hz' (by omega)⟩
  let t := semXIR (crTape c u.pi L) (readRoot l) s
  have get (i : Nat) (hi : i < 4) : rd t.M (headerAddr l+1+i) =
      (Multiproof.TruncatedMerkle.lanes (Wire.seedRoot u)).getD i 0 := by
    refine (out i hi).trans ?_
    rw [seed_digest u len,← off]
    exact tape_digest (by rw [off]; fin_cases l <;> decide) len le_rfl hi
  have size : (Multiproof.TruncatedMerkle.lanes (Wire.seedRoot u)).length = 4 := by
    rw [Multiproof.TruncatedMerkle.lanes,packBytes_length,Vector.length_toList]
  change storedRoot l t.M = _
  rw [storedRoot,get 0 (by decide),get 1 (by decide),get 2 (by decide),get 3 (by decide)]
  generalize Multiproof.TruncatedMerkle.lanes (Wire.seedRoot u) = xs at *
  match xs with
  | [_,_,_,_] => rfl
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at size

end Packed674.Machine

end ScopePackedExtRoot

section ScopePackedPayment


namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.X Lvm6 Lvm6.CompactB Lvm6.CombinedCert LeanVM.Parameters Finset
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 5000

variable {policy : Policy} {L tail : Log} {q : ByteArray} {a : Digest}

theorem account_live (h : (account policy (L ++ [(q,a)])).failed = false) (ne : L ≠ []) :
    (account policy L).failed = false ∧ ((policy L q).response a).failed = false ∧
    ¬ due (account policy L).pending q a := by
  rw [account_add,ite_eq_right ne] at h
  simpa [post,and_assoc] using h

theorem prefix_live (h : (account policy (L ++ tail)).failed = false) :
    (account policy L).failed = false := by
  induction tail using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton tail e ih =>
    rw [← List.append_assoc] at h
    obtain ⟨q,a⟩ := e
    by_cases ne : L ++ tail = []
    · simp [account,List.reverseRecOn,blank] at ne ⊢
      simp [ne.1]
    · exact ih (account_live h ne).1

theorem pending_through (ne : L ≠ []) {p : Pending} (mem : p ∈ (account policy L).pending)
    (fresh : p.query ∉ tail.map Prod.fst) : p ∈ (account policy (L ++ tail)).pending := by
  induction tail using List.reverseRecOn with
  | nil => simpa using mem
  | append_singleton tail e ih =>
    obtain ⟨q,a⟩ := e
    simp only [List.map_append,List.map_cons,List.map_nil,List.mem_append,List.mem_singleton,
      not_or] at fresh
    rw [← List.append_assoc,account_add,ite_eq_right (by simp [ne])]
    exact List.mem_append_left _ (List.mem_filter.mpr ⟨ih fresh.1,decide_eq_true (Ne.symm fresh.2)⟩)

theorem pending_safe (ne : L ≠ []) {p : Pending} (mem : p ∈ (account policy L).pending)
    (h : (account policy (L ++ tail)).failed = false)
    (unique : ((L ++ tail).map Prod.fst).Nodup) {b : Digest} (seen : (p.query,b) ∈ tail) :
    p.loss b < 1 := by
  obtain ⟨xs,ys,rfl⟩ := List.append_of_mem seen
  have fresh : p.query ∉ xs.map Prod.fst := by
    simp only [List.map_append,List.map_cons,List.nodup_append,List.nodup_cons] at unique
    exact fun hm => unique.2.1.2.2 _ hm _ (List.mem_cons_self ..) rfl
  have pay := pending_through ne mem fresh
  rw [← List.append_assoc,show (p.query,b)::ys = [(p.query,b)] ++ ys from rfl,← List.append_assoc] at h
  have hl := account_live (prefix_live h) (by simp [ne])
  exact lt_of_not_ge (fun bad => hl.2.2 ⟨p,pay,rfl,bad⟩)

attribute [local irreducible] Wire.fieldOf Wire.ticket Wire.fee account Wire.pairCharge Wire.charged
theorem field_safe (ne : L ≠ []) (h : (account policy ((L ++ [(q,a)]) ++ tail)).failed = false)
    {chain : Chain L q} {price : Nat} {bad : Finset E2} {bound : bad.card ≤ price}
    (issue : policy L q = Action.field chain price bad bound) (paid : Wire.ticket a < Wire.fee price) :
    Wire.fieldOf a ∉ bad := by
  have live := (account_live (prefix_live h) ne).2.1
  rw [issue] at live
  change decide (a ∈ Wire.charged price bad) = false at live
  intro hit
  have badmem : a ∈ Wire.charged price bad := by unfold Wire.charged; exact Finset.mem_filter.mpr ⟨mem_univ _,paid,hit⟩
  exact of_decide_eq_false live badmem

theorem pair_safe (ne : L ≠ []) (h : (account policy ((L ++ [(q,a)]) ++ tail)).failed = false)
    (unique : (((L ++ [(q,a)]) ++ tail).map Prod.fst).Nodup)
    {chain : Chain L q} {price : Nat} {bad : Finset (E2 × E2)} {bound : bad.card ≤ price*2^128}
    (issue : policy L q = Action.pair chain price bad bound) (paid : Wire.ticket a < Wire.fee price)
    {b : Digest} (seen : (digestBytes a ++ ByteArray.empty,b) ∈ tail) :
    (Wire.fieldOf a,Wire.fieldOf b) ∉ bad := by
  let p := pairPending (digestBytes a ++ ByteArray.empty) (Wire.pairCharge price bad) a
  have mem : p ∈ (account policy (L ++ [(q,a)])).pending := by
    rw [account_add,ite_eq_right ne,issue]
    exact List.mem_append_right _ (.head _)
  have safe := pending_safe (p := p) (L := L ++ [(q,a)]) (tail := tail) (by simp) mem h unique (b := b) seen
  intro hit
  have hit' : (a,b) ∈ Wire.pairCharge price bad := by
    simp [Wire.pairCharge,paid,hit]
  change (if (a,b) ∈ Wire.pairCharge price bad then (1 : ℝ≥0) else 0) < 1 at safe
  rw [ite_eq_left hit'] at safe
  exact (lt_irrefl _) safe

end
end Packed674.Machine

end ScopePackedPayment

section ScopePackedOrdered


open private Lvm6.Inner4Ary.Whir4Ext.win_digestBytes_append from Lvm6Inner4Whir4Ext

namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.X Lvm6 Lvm6.CompactB Lvm6.CombinedCert LeanVM.Parameters Finset
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 5000

theorem answer_later {L tail : Log} {q : ByteArray} {a b : Digest}
    (clean : ¬FullBad ((L ++ [(q,a)]) ++ tail))
    (seen : (digestBytes a ++ ByteArray.empty,b) ∈ (L ++ [(q,a)]) ++ tail) :
    (digestBytes a ++ ByteArray.empty,b) ∈ tail := by
  rcases List.mem_append.mp seen with h | h
  · exfalso
    obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp h
    apply clean
    right; right
    have le : i ≤ L.length := by simpa using hi
    refine ⟨i,L.length,le,by simp,?_⟩
    rw [List.getElem_append_left (by simp : L.length < (L ++ [(q,a)]).length),
      List.getElem_append_left hi,e,List.getElem_append_right le_rfl]
    simp only [Nat.sub_self,List.getElem_cons_zero]
    have sz : (digestBytes a ++ ByteArray.empty).size = 32 := by
      rw [ByteArray.append_empty]; exact a.size_toArray
    exact ⟨by rw [sz]; decide,0,mem_refOffsets_zero _,by rw [sz],
      (Lvm6.Inner4Ary.Whir4Ext.win_digestBytes_append _ _).symm⟩
  · exact h

attribute [local irreducible] Wire.fieldOf account
theorem live_pair {policy : Policy} {L : Log} {price : Nat} {ab : FE2 × FE2}
    (clean : ¬FullBad L) (live : (account policy L).failed = false)
    (logged : Wire.LoggedPair L price ab) :
    ∃ pre q a tail b, L = (pre ++ [(q,a)]) ++ tail ∧ Chain L q ∧
      (digestBytes a ++ ByteArray.empty,b) ∈ tail ∧ Wire.ticket a < Wire.fee price ∧
      Wire.fieldOf a = ab.1.toE2 ∧ Wire.fieldOf b = ab.2.toE2 ∧
      ∀ (chain : Chain pre q) (bad : Finset (E2 × E2)) (bound : bad.card ≤ price*2^128),
        policy pre q = Action.pair chain price bad bound → (ab.1.toE2,ab.2.toE2) ∉ bad := by
  obtain ⟨q,a,b,hq,ha,hb,paid,e,f⟩ := logged
  obtain ⟨pre,tail,eq⟩ := List.append_of_mem ha
  rw [show (q,a)::tail = [(q,a)] ++ tail from rfl,← List.append_assoc] at eq
  subst L
  have seen := answer_later clean hb
  refine ⟨pre,q,a,tail,b,rfl,hq,seen,paid,e,f,?_⟩
  intro chain bad bound issue
  have ne : pre ≠ [] := by
    rintro rfl
    cases chain with
    | start h _ => simp at h
    | next _ h _ => simp at h
  rw [← e,← f]
  exact pair_safe ne live (Classical.byContradiction fun e => clean (.inl e)) issue paid seen

theorem certificate_of_policy (setup : Fin 3 → XIR) (finish : XIR)
    (hs : ∀ i, SafeStage (setup i)) (ho : ∀ i, hasOut (setup i) = false)
    (hf : SafeStage finish) (hout : ∀ t, outs finish t ≤ outCap)
    (hz : sizeIR (setup 0) + sizeIR (setup 1) + sizeIR (setup 2) + sizeIR finish ≤ 617200)
    (hc : ∀ t, cost (setup 0) t + cost (setup 1) t + cost (setup 2) t +
      cost finish t ≤ 243973895543042 + 309*t)
    (policy : Digest → Policy)
    (recover : ∀ vk, Recovers (indexed (ingest setup) finish) (account (policy vk)) vk) :
    CertificateR XB.declared6B (candidate (indexed (ingest setup) finish)) :=
  certificate_of_ledger setup finish hs ho hf hout hz hc (fun vk => account (policy vk))
    (fun vk => accounted (policy vk)) recover

end
end Packed674.Machine

end ScopePackedOrdered

section ScopePackedFuture


namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS LeanVM.Parameters Finset
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 5000

-- A finite adaptive test can span several subsequent oracle calls.
-- Different tests may be waiting for the same query.
inductive Future where
  | done (hit : Bool)
  | ask (query : ByteArray) (next : Digest → Future)

namespace Future

def risk : Future → ℝ≥0
  | .done b => if b then 1 else 0
  | .ask _ f => (∑ a, risk (f a)) / 2^256

def advance (q : ByteArray) (a : Digest) : Future → Future
  | .done b => .done b
  | .ask k f => if q = k then f a else .ask k f

def pending : Future → List Pending
  | .done _ => []
  | .ask k f => [⟨k,fun a => risk (f a)⟩]

def hit : Future → Bool
  | .done b => b
  | .ask _ _ => false

def ledger (xs : List Future) : Ledger :=
  ⟨xs.any hit,xs.flatMap pending⟩

theorem single (x : Future) : (ledger [x]).value = x.risk := by
  cases x <;> simp [ledger,Ledger.value,hit,pending,reserve,Pending.mean,risk]

theorem join (x : Future) (xs : List Future) :
    (ledger (x::xs)).value ≤ x.risk + (ledger xs).value := by
  cases x with
  | done b => cases b <;> simp [ledger,Ledger.value,hit,pending,reserve,risk]
  | ask k f =>
    by_cases h : xs.any hit = true
    · simp [ledger,Ledger.value,hit,h]
    · simp [ledger,Ledger.value,hit,h,pending,reserve,risk,Pending.mean]

theorem step (x : Future) (q : ByteArray) (a : Digest) (hx : x.hit = false) :
    (x.advance q a).risk = settle x.pending q a := by
  cases x with
  | done b => cases b <;> simp_all [hit,advance,risk,pending,settle]
  | ask k f =>
    by_cases h : q = k
    · simp [advance,h,pending,settle,Pending.after]
    · simp [advance,h,pending,settle,Pending.after,risk,Pending.mean]

theorem step_all (xs : List Future) (q : ByteArray) (a : Digest)
    (live : (ledger xs).failed = false) :
    (ledger (xs.map (advance q a))).value ≤ settle (ledger xs).pending q a := by
  induction xs with
  | nil => simp [ledger,Ledger.value,reserve,settle]
  | cons x xs ih =>
    change (x::xs).any hit = false at live
    rw [List.any_cons,Bool.or_eq_false_iff] at live
    rw [List.map_cons]
    apply (join _ _).trans
    rw [step x q a live.1]
    have eq : settle (ledger (x::xs)).pending q a =
        settle x.pending q a + settle (ledger xs).pending q a := by
      simp [settle,ledger]
    rw [eq]
    exact add_le_add le_rfl (ih live.2)

structure Plan where
  issue : Log → ByteArray → Digest → Future
  excess : Log → ByteArray → ℝ≥0 := fun _ _ => 0
  cost : ∀ L q, ¬ FullBad L →
    ∑ a : Digest, (issue L q a).risk ≤
      (if Quiet L q then Lvm6.Inner4Ary.Whir4Ext.ε4_nn + excess L q else 0) * 2^256

def track (p : Plan) (L : Log) : List Future :=
  L.reverseRecOn [] fun pre e xs =>
    if pre = [] then [] else p.issue pre e.1 e.2 :: xs.map (advance e.1 e.2)

theorem track_add (p : Plan) (L : Log) (q : ByteArray) (a : Digest) :
    track p (L ++ [(q,a)]) =
      if L = [] then [] else p.issue L q a :: (track p L).map (advance q a) := by
  simp [track,List.reverseRecOn]

def book (p : Plan) (L : Log) := ledger (track p L)

attribute [local irreducible] Lvm6.Balanced.PackedTable.risk
set_option linter.constructorNameAsVariable false in
theorem accounted (p : Plan) (hp : ∀ L q, Issued L q (fun a => (p.issue L q a).risk)) :
    Accounted (book p) where
  initial := by simp [book,track,List.reverseRecOn,ledger,Ledger.value,reserve]
  seed := by
    intro q a _
    have nil : track p [(q,a)] = [] := by simpa using track_add p [] q a
    simp [book,nil,ledger,Ledger.value,reserve]
  transition := by
    intro L q ne _ _ h _
    refine ⟨_,hp L q,fun a _ => ?_⟩
    rw [book,track_add,ite_eq_right ne]
    apply (join _ _).trans
    rw [add_comm]
    exact add_le_add (step_all _ _ _ (Ledger.live (lt_of_le_of_lt le_self_add h)).1) le_rfl

end Future
end
end Packed674.Machine

end ScopePackedFuture

section ScopePackedFutureRun


namespace Packed674.Machine.Future
open RecursionFast Lvm Lvm.FS LeanVM.Parameters Finset
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 5000

def run (x : Future) (L : Log) : Future :=
  L.foldl (fun r e => advance e.1 e.2 r) x

theorem run_append (x : Future) (L tail : Log) : run x (L ++ tail) = run (run x L) tail :=
  List.foldl_append

theorem run_done (b : Bool) (L : Log) : run (.done b) L = .done b := by
  induction L with
  | nil => rfl
  | cons e L ih => exact ih

theorem run_wait (q : ByteArray) (next : Digest → Future) (L : Log)
    (fresh : q ∉ L.map Prod.fst) : run (.ask q next) L = .ask q next := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at fresh
    change run (advance e.1 e.2 (.ask q next)) L = _
    rw [advance,ite_eq_right (Ne.symm fresh.1)]
    exact ih fresh.2

theorem run_answer (q : ByteArray) (next : Digest → Future) (L tail : Log) (a : Digest)
    (unique : ((L ++ (q,a)::tail).map Prod.fst).Nodup) :
    run (.ask q next) (L ++ (q,a)::tail) = run (next a) tail := by
  have fresh : q ∉ L.map Prod.fst := by
    rw [List.map_append,List.map_cons,List.nodup_append] at unique
    exact fun h => unique.2.2 q h q (List.mem_cons_self ..) rfl
  rw [run_append,run_wait q next L fresh]
  change run (advance q a (.ask q next)) tail = _
  rw [advance,ite_eq_left rfl]

theorem tracked {p : Plan} {x : Future} {L : Log} (ne : L ≠ []) (mem : x ∈ track p L)
    (tail : Log) : run x tail ∈ track p (L ++ tail) := by
  induction tail using List.reverseRecOn with
  | nil => simpa [run] using mem
  | append_singleton tail e ih =>
    obtain ⟨q,a⟩ := e
    rw [← List.append_assoc,track_add,ite_eq_right (by simp [ne]),run_append]
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,ih,rfl⟩)

theorem safe {p : Plan} {L tail : Log} {q : ByteArray} {a : Digest} (ne : L ≠ [])
    (live : (book p ((L ++ [(q,a)]) ++ tail)).failed = false) :
    (run (p.issue L q a) tail).hit = false := by
  have mem : p.issue L q a ∈ track p (L ++ [(q,a)]) := by
    rw [track_add,ite_eq_right ne]
    exact .head _
  have final := tracked (by simp) mem tail
  by_contra! h
  have bad := List.any_eq_true.mpr ⟨_,final,Bool.eq_true_of_not_eq_false h⟩
  change (track p _).any hit = false at live
  rw [live] at bad
  contradiction

def field (price : Nat) (bad : Finset E2) (a : Digest) : Future :=
  .done (decide (a ∈ Wire.charged price bad))

def pair (price : Nat) (bad : Finset (E2 × E2)) (a : Digest) : Future :=
  .ask (digestBytes a ++ ByteArray.empty) fun b => .done (decide ((a,b) ∈ Wire.pairCharge price bad))

theorem field_cost {L q} (chain : Chain L q) (price : Nat) (bad : Finset E2)
    (bound : bad.card ≤ price) :
    Issued L q (fun a => (field price bad a).risk) := by
  simpa [field,risk] using Issued.field chain price bad bound

theorem pair_cost {L q} (chain : Chain L q) (price : Nat) (bad : Finset (E2 × E2))
    (bound : bad.card ≤ price*2^128) :
    Issued L q (fun a => (pair price bad a).risk) := by
  have generic (S : Finset (Digest × Digest)) (a : Digest) :
      (Future.ask (digestBytes a ++ ByteArray.empty) (fun b => .done (decide ((a,b) ∈ S)))).risk =
        Wire.credit S a := by
    simp only [risk,Wire.credit,decide_eq_true_eq]
  have he : (fun a => (pair price bad a).risk) = Wire.credit (Wire.pairCharge price bad) :=
    funext fun a => generic _ a
  rw [he]
  exact Issued.pair chain price bad bound
end
end Packed674.Machine.Future

end ScopePackedFutureRun
