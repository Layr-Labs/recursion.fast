import ColumnWire
import PackedBundle0352
import ColumnReader
import PackedBundle0339
import PackedBundle0349

/-! ## Inputs -/

section
namespace Packed674.Columns14.Input
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Multiproof.TruncatedMerkle LeanVM.Parameters Lvm.Nb
open Machine
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 550000

/-- Offsets in the original serialized proof. The expanded transcript has
a different front and is used only to replay Fiat–Shamir challenges. -/
def rootOffset : Fin 3 → Nat | 0 => 5800 | 1 => 6872 | 2 => 12000
def highOffset : Fin 3 → Nat | 0 => 6808 | 1 => 11936 | 2 => 15784
def highCount (l : Fin 3) : Nat := if l = 2 then 101 else 4

def matchesInput (pi logical : Proof) : Bool :=
  decide (19568 ≤ pi.size ∧ 19568 ≤ logical.size) &&
  (List.finRange 3).all fun k =>
    (pi.extract (rootOffset k) (rootOffset k+32) ==
      logical.extract (rootOffset k) (rootOffset k+32)) &&
    (pi.extract (highOffset k) (highOffset k+16*highCount k) ==
      logical.extract (highOffset k) (highOffset k+16*highCount k))

def restore (pi : Proof) : Option Proof :=
  match Columns14.Wire.decode Front.packedSize pi with
  | none => none
  | some logical => if matchesInput pi logical then some logical else none

theorem restore_spec {pi logical : Proof} (h : restore pi = some logical) :
    Columns14.Wire.decode Front.packedSize pi = some logical ∧
    (19568 ≤ pi.size ∧ 19568 ≤ logical.size) ∧ ∀ k : Fin 3,
    pi.extract (rootOffset k) (rootOffset k+32) =
      logical.extract (rootOffset k) (rootOffset k+32) ∧
    pi.extract (highOffset k) (highOffset k+16*highCount k) =
      logical.extract (highOffset k) (highOffset k+16*highCount k) := by
  unfold restore at h
  split at h
  · cases h
  next v hv =>
    split at h
    next ok =>
      cases h
      simp only [matchesInput,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at ok
      exact ⟨hv,ok.1,fun k => ok.2 k (List.mem_finRange k)⟩
    · cases h

def readRoot (l : Fin 3) : XIR :=
  cpsIR (tapeRange (rootOffset l/8) (headerAddr l+1) 4)

theorem readRoot_static (l : Fin 3) (t : Nat) :
    SafeStage (readRoot l) ∧ hasOut (readRoot l) = false ∧
    sizeIR (readRoot l) ≤ 88 ∧ cost (readRoot l) t ≤ 88 := by
  refine ⟨⟨wf_cpsIR _,fun _ _ _ s _ _ _ _ _ => boundsOk_of_noLoopT' (noLoopT_cpsIR _) s⟩,
    hasOut_cpsIR _,(sizeIR_cpsIR _).trans ?_,(cost_cpsIR t _).trans ?_⟩ <;>
    simp only [tapeRange,List.length_map,List.length_range] <;> decide

theorem readRoot_sem (l : Fin 3) (c : Digest) (u : Packed674.Wire.Cursor) (L : Log)
    (s : St) (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (len : u.k+32 ≤ u.pi.size) (off : u.k = rootOffset l) :
    let t := semXIR (crTape c u.pi L) (readRoot l) s
    X.Inv t.M ∧ storedRoot l t.M = Multiproof.TruncatedMerkle.lanes (Packed674.Wire.seedRoot u) ∧
      ∀ z, regs ≤ z → (z ≤ headerAddr l ∨ headerAddr l+5 ≤ z) → rd t.M z = rd s.M z := by
  obtain ⟨inv,out,frame⟩ := tapeRange_sem (crTape c u.pi L) s hs (rootOffset l/8) (headerAddr l+1)
    4 (by fin_cases l <;> decide) (le_trans (by fin_cases l <;> decide) hz)
    (by fin_cases l <;> decide) (by fin_cases l <;> decide)
  refine ⟨inv,?_,fun z hz' h => frame z hz' (by omega)⟩
  let t := semXIR (crTape c u.pi L) (readRoot l) s
  have get (i : Nat) (hi : i < 4) : rd t.M (headerAddr l+1+i) =
      (Multiproof.TruncatedMerkle.lanes (Packed674.Wire.seedRoot u)).getD i 0 := by
    refine (out i hi).trans ?_
    rw [seed_digest u len,← off]
    exact tape_digest (by rw [off]; fin_cases l <;> decide) len le_rfl hi
  have size : (Multiproof.TruncatedMerkle.lanes (Packed674.Wire.seedRoot u)).length = 4 := by
    rw [Multiproof.TruncatedMerkle.lanes,packBytes_length,Vector.length_toList]
  change storedRoot l t.M = _
  rw [storedRoot,get 0 (by decide),get 1 (by decide),get 2 (by decide),get 3 (by decide)]
  generalize Multiproof.TruncatedMerkle.lanes (Packed674.Wire.seedRoot u) = xs at *
  match xs with
  | [_,_,_,_] => rfl
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at size

def readHigh (l : Fin 3) : XIR :=
  cpsIR (tapeRange (highOffset l/8) (highBase l) (2*highCount l))

theorem readHigh_static (l : Fin 3) (t : Nat) :
    SafeStage (readHigh l) ∧ hasOut (readHigh l) = false ∧
    sizeIR (readHigh l) ≤ 5548 ∧ cost (readHigh l) t ≤ 5548 := by
  refine ⟨⟨wf_cpsIR _,fun _ _ _ s _ _ _ _ _ => boundsOk_of_noLoopT' (noLoopT_cpsIR _) s⟩,
    hasOut_cpsIR _,(sizeIR_cpsIR _).trans ?_,(cost_cpsIR t _).trans ?_⟩ <;>
    simp only [tapeRange,List.length_map,List.length_range] <;> fin_cases l <;> decide

theorem readHigh_sem (l : Fin 3) (c : Digest) (pi : Proof) (L : Log)
    (s : St) (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (len : highOffset l + 16 * highCount l ≤ pi.size) :
    let t := semXIR (crTape c pi L) (readHigh l) s
    X.Inv t.M ∧ (∀ i < highCount l, rdE2 t.M (highBase l+2*i) =
      (readE pi (highOffset l+16*i)).toE2) ∧
      ∀ z, regs ≤ z → (z < highBase l ∨ highBase l+2*highCount l ≤ z) → rd t.M z = rd s.M z := by
  have room : highBase l + 2*highCount l ≤ XB.mem6B := by fin_cases l <;> decide
  have align : highOffset l % 8 = 0 := by fin_cases l <;> decide
  obtain ⟨inv,out,frame⟩ := tapeRange_sem (crTape c pi L) s hs (highOffset l/8) (highBase l)
    (2*highCount l) (by fin_cases l <;> decide) (room.trans hz) (room.trans (by decide))
    (by fin_cases l <;> decide)
  refine ⟨inv,?_,frame⟩
  intro i hi
  unfold readHigh Lvm6.X.rdE2 rdK
  rw [Nat.add_assoc (highBase l),out _ (by omega),out _ (by omega),
    Nat.add_assoc 5,Nat.add_assoc 5,input_limb _ _ _ _ (by omega),input_limb _ _ _ _ (by omega),
    show 8*(highOffset l/8+2*i) = highOffset l+16*i by omega,
    show 8*(highOffset l/8+(2*i+1)) = highOffset l+16*i+8 by omega]
  rfl

structure HighBytes (l : Fin 3) (pi : Proof) (p : Array FE2) : Prop where
  len : highOffset l + 16 * highCount l ≤ pi.size
  data : ∀ i < highCount l, (readE pi (highOffset l + 16*i)).toE2 = highE p i

theorem high_bytes (l : Fin 3) (pi : Proof) (a n : Nat)
    (len : a+16*n ≤ pi.size) (offset : a = highOffset l) (count : n = highCount l) :
    HighBytes l pi (Array.ofFn fun i : Fin n => readE (pi.extract a (a+16*n)) (16*i.val)) := by
  subst a n
  refine ⟨len,?_⟩
  intro i hi
  unfold highE
  rw [getElem!_pos _ i (by rw [Array.size_ofFn]; exact hi),Array.getElem_ofFn]
  simp only [readE_slice pi (highOffset l) _ (16*i) len (by omega)]

theorem HighBytes.read {l : Fin 3} {pi : Proof} {p : Array FE2} (h : HighBytes l pi p)
    (c : Digest) (L : Log) (s : St) (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size) :
    let t := semXIR (crTape c pi L) (readHigh l) s
    X.Inv t.M ∧ (∀ i < highCount l, rdE2 t.M (highBase l+2*i) = highE p i) ∧
      ∀ z, regs ≤ z → (z < highBase l ∨ highBase l+2*highCount l ≤ z) → rd t.M z = rd s.M z := by
  obtain ⟨inv,out,frame⟩ := readHigh_sem l c pi L s hs hz h.len
  exact ⟨inv,fun i hi => (out i hi).trans (h.data i hi),frame⟩

def stageInputs (k : Fin 3) : XIR :=
  .seq (readRoot k) (.seq (beginRoot k) (.seq (findCut k) (readHigh k)))

theorem stageInputs_static (k : Fin 3) (t : Nat) :
    SafeStage (stageInputs k) ∧ hasOut (stageInputs k) = false ∧
    sizeIR (stageInputs k) ≤ 6121 ∧ cost (stageInputs k) t ≤ 13363 := by
  obtain ⟨a,b,c,d⟩ := readRoot_static k t
  obtain ⟨e,_,f,g,h,i⟩ := beginRoot_static k t
  obtain ⟨j,l,m,n⟩ := findCut_static k t
  obtain ⟨o,p,q,r⟩ := readHigh_static k t
  have init : SafeStage (beginRoot k) := ⟨e,fun _ _ _ s _ _ _ _ _ => boundsOk_of_noLoopT' f s⟩
  refine ⟨a.seq (init.seq (j.seq o)),by simp only [stageInputs,hasOut,b,g,l,p,Bool.or_self],?_,?_⟩
  · rw [show lookMchgDynSize 0 = 368 by decide] at m
    simp only [stageInputs,sizeIR]; omega
  · rw [show lookMchgDynCost 0 = 7610 by decide] at n
    simp only [stageInputs,cost]; omega

def prepareInputs (chain : XIR) (k : Fin 3) : XIR :=
  if k = 2 then .seq chain (stageInputs k) else stageInputs k

open Packed674.Wire
structure RootBytes (l : Fin 3) (pi : Proof) (root : Digest) : Prop where
  bytes : ∃ u : Cursor, u.pi = pi ∧ u.k = rootOffset l ∧ u.k+32 ≤ u.pi.size ∧ seedRoot u = root
variable {c : Digest} {pi : Proof} {L : Log} {root : Digest} {k : Fin 3} {r : Reader c pi L}

theorem restored_high {logical : Proof} (h : restore pi = some logical) (k : Fin 3) :
    HighBytes k pi (Array.ofFn fun i : Fin (highCount k) =>
      readE (logical.extract (highOffset k) (highOffset k+16*highCount k)) (16*i.val)) := by
  obtain ⟨_,⟨size,_⟩,slices⟩ := restore_spec h
  rw [← (slices k).2]
  exact high_bytes _ _ _ _ (le_trans (by fin_cases k <;> decide) size) rfl rfl

theorem restored_root {logical : Proof} (h : restore pi = some logical) (u : Cursor)
    (hu : u.pi = logical) (off : u.k = rootOffset k) :
    RootBytes k pi (seedRoot u) := by
  obtain ⟨_,⟨size,_⟩,slices⟩ := restore_spec h
  refine ⟨⟨{u with pi := pi},rfl,off,?_,?_⟩⟩
  · change u.k + 32 ≤ pi.size
    rw [off]
    exact le_trans (by fin_cases k <;> decide) size
  · simp only [seedRoot,hu,off,(slices k).1]

theorem RootBytes.read (h : RootBytes k pi root) (s : St) (hs : X.Inv s.M)
    (pre : BeforeRoot k r s.M) :
    let t := semXIR (crTape c pi L) (readRoot k) s
    X.Inv t.M ∧ Staged k r root t.M ∧
      ∀ a, regs ≤ a → (a ≤ headerAddr k ∨ headerAddr k+5 ≤ a) → rd t.M a = rd s.M a := by
  obtain ⟨u,rfl,off,len,rfl⟩ := h.bytes
  obtain ⟨inv,out,frame⟩ := readRoot_sem k c u L s hs pre.mem len off
  have far : headerAddr k+5 ≤ XB.mem6B := by fin_cases k <;> decide
  refine ⟨inv,⟨by rw [size_sem]; exact pre.mem,pre.base,pre.slot,?_,?_,
    (frame _ (header_bounds k).2.2.2 (.inl le_rfl)).trans pre.sep,out⟩,frame⟩
  · exact (frame r.slot r.hs (by rw [pre.slot]; fin_cases k <;> decide)).trans pre.ptr
  · intro a ha
    exact (frame _ (r.hb.trans (Nat.le_add_right ..)) (.inr (by rw [pre.base]; omega))).trans
      (pre.index a ha)

theorem stageInputs_sem {j : Fin L.length} {p : Array FE2} (h : RootBytes k pi root)
    (high : HighBytes k pi p) (e : RootEntry (tree k) L root j) (bound : j.val < r.cutoff)
    (s : St) (hs : X.Inv s.M) (pre : BeforeRoot k r s.M) :
    let t := semXIR (crTape c pi L) (stageInputs k) s
    X.Inv t.M ∧ Staged k {r with cutoff := j.val+1, hc := e.successor} root t.M ∧
    (∀ i < highCount k, rdE2 t.M (highBase k+2*i) = highE p i) ∧
    ∀ a, regs ≤ a → (a < headerAddr k ∨ headerAddr k+5 ≤ a) →
      (a < highBase k ∨ highBase k+2*highCount k ≤ a) → rd t.M a = rd s.M a := by
  let I := crTape c pi L
  let u := semXIR I (readRoot k) s
  let v := semXIR I (beginRoot k) u
  let w := semXIR I (findCut k) v
  obtain ⟨inv,st,f⟩ := h.read s hs pre
  obtain ⟨ready,target,sv⟩ := beginRoot_sem u inv st
  obtain ⟨iw,sw,g⟩ := findCut_sem r e bound v ready target pre.base pre.slot sv.mem sv.rootWords
  obtain ⟨it,hp,fr⟩ := high.read c L w iw sw.mem
  dsimp only [stageInputs,semXIR_seq]
  refine ⟨it,sw.keep (size_sem ..) ?_,hp,?_⟩
  · have low : RowFold.coeffBase ≤ highBase k := by fin_cases k <;> decide
    have top : highBase k+2*highCount k ≤ XB.mem6B := by fin_cases k <;> decide
    exact fun a ha h => fr a ha (by omega)
  · intro a ha hdr range
    exact (fr a ha range).trans ((g a ha (by omega)).trans
      ((hframeK I _ u (beginRoot_static k 0).2.1 a ha).trans (f a ha (by omega))))

end Packed674.Columns14.Input

end

/-! ## Auth -/

section
namespace Packed674.Columns14.Reader
open RecursionFast Lvm Packed674.Wire
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind

variable {L : Log} {c t : Cursor} {l : Layer} {cs : Array (FE2 × FE2)} {poly : Array FE2}
    {root : Digest} {size : Nat} {out : Array Sample}


theorem row_state {row : ByteArray} (h : row14 c = some (row,t)) :
    t.st = c.st ∧ t.pi = c.pi ∧ t.k = c.k+256 ∧
    t.pending = c.pending ++ c.pi.extract c.k (c.k+256) := by
  simp [row14,guard] at h
  split at h <;> simp_all
  split at h <;> simp_all
  rw [← h.2]
  exact ⟨rfl,rfl,rfl,by simp_all⟩

theorem rows_state14 {start : Nat} {ps : List Nat} {live : Layer.Live} {rows : Array Sample}
    (e : (firstRows root cs start ps live rows c).runLog L = some (some (size,out),t)) :
    t.st = c.st ∧ t.pi = c.pi ∧ size = t.k-start ∧ t.k = c.k+256*ps.length ∧
      t.pending = c.pending ++ c.pi.extract c.k t.k := by
  induction ps generalizing live rows c with
  | nil =>
    rw [firstRows] at e
    obtain ⟨res,_,hr⟩ := bind_inv e
    cases res with
    | none => cases hr
    | some k =>
      simp only [OProg.runLog,Option.some.injEq,Prod.mk.injEq] at hr
      rw [← hr.2,← hr.1.1]
      exact ⟨rfl,rfl,rfl,by simp,by simp⟩
  | cons p ps ih =>
    rw [firstRows] at e
    split at e
    · obtain ⟨x,_,hr⟩ := bind_inv e
      split at hr
      · cases hr
      next row cur hrow =>
        obtain ⟨d,_,hs⟩ := Layer.query_inv hr
        split at hs
        · cases hs
        next =>
          obtain ⟨a,b,k,n,pend⟩ := ih hs
          obtain ⟨f,g,step,more⟩ := row_state hrow
          refine ⟨a.trans f,b.trans g,k,by rw [List.length_cons]; omega,?_⟩
          rw [pend,more,g,step,ByteArray.append_assoc,ByteArray.extract_append_extract,
            Nat.min_eq_left (by omega),Nat.max_eq_right (by omega)]
    · cases e

theorem draw_chain14 {L : Log} {a d : Digest} {nonce : ByteArray} {ps : List Nat}
    (ha : Anchored L a) (h : (draw .first a nonce).runLog L = some (some (ps,d))) :
    Anchored L d := by
  simp only [draw, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · obtain ⟨b,hb,hr⟩ := Layer.query_inv h
    split at hr
    · obtain ⟨r,he,hr⟩ := bind_inv hr
      change some (some r) = some (some (ps,d)) at hr
      cases hr
      exact expand_chain .first _ _ _ ⟨_,ha.extend nonce,hb⟩ he
    · cases hr
  · cases h

theorem first_auth_run (h : Success L (authenticate14 .first root cs poly) c (size,out) t)
    (a : Anchored L c.st) :
    Anchored L t.st ∧ t.pi = c.pi ∧ size = 4096 ∧ t.k = c.k+4104 ∧
    ∃ d ps u, (digestBytes c.st ++ c.pending,d) ∈ L ∧
      (draw .first d (c.pi.extract c.k (c.k+8))).runLog L = some (some (ps,t.st)) ∧
      ps.length = 16 ∧ Evidence14 root L cs ps u #[] out ∧
      t.pending = c.pi.extract (c.k+8) t.k ∧ u.k = c.k+8 ∧ u.pi = c.pi := by
  simp only [authenticate14, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨d,v,hd,h⟩ := success_bind h
  obtain ⟨mem,rfl⟩ := advance_ok hd
  obtain ⟨nonce,b,hb,h⟩ := success_bind h
  unfold takeBytes at hb
  obtain ⟨_,_,get,hb⟩ := success_bind hb
  change some (some _,_) = some (some _,_) at get
  cases get
  obtain ⟨_,_,guarded,hb⟩ := success_bind hb
  unfold guard at guarded
  split at guarded
  · obtain ⟨rfl,rfl⟩ := pure_ok guarded
    obtain ⟨_,_,set,ret⟩ := success_bind hb
    change some (some PUnit.unit,_) = some (some _,_) at set
    cases set
    obtain ⟨rfl,rfl⟩ := pure_ok ret
    obtain ⟨_,_,get,h⟩ := success_bind h
    change some (some _,_) = some (some _,_) at get
    cases get
    obtain ⟨res,_,oracle,h⟩ := success_bind h
    obtain ⟨draw,rfl⟩ := success_oracle oracle
    cases res with
    | none => cases h
    | some res =>
      obtain ⟨ps,digest⟩ := res
      obtain ⟨_,_,guarded,h⟩ := success_bind h
      have hl : ps.length = 16 := by
        by_contra hn
        simp only [guard,hn,ite_false] at guarded
        cases guarded
      simp only [guard,hl,ite_true] at guarded
      obtain ⟨_,rfl⟩ := pure_ok guarded
      obtain ⟨_,_,update,h⟩ := success_bind h
      change some (some PUnit.unit,_) = some (some _,_) at update
      cases update
      obtain ⟨_,_,get,h⟩ := success_bind h
      change some (some _,_) = some (some _,_) at get
      cases get
      obtain ⟨e,pi,len,step,pend⟩ := rows_state14 h
      change t.k = c.k + 8 + 256 * ps.length at step
      change size = t.k - (c.k+8) at len
      rw [e]
      refine ⟨draw_chain14 ⟨_,a.extend _,mem⟩ draw,pi,by omega,by omega,d,ps,_,mem,draw,hl,(firstRows_valid h).2,?_,rfl,rfl⟩

      change t.pending = ByteArray.empty ++ c.pi.extract (c.k+8) t.k at pend
      simpa using pend
  · cases guarded
/-- The first block consumes four folds, the high coefficients, a seed,
the nonce and rows, and the final batching challenge. -/
theorem first_block {s z : PartialOpening} (h : EarlyTrace L .first s c z t)
    (a : Anchored L c.st) :
    Anchored L t.st ∧ t.pi = c.pi ∧ t.k = c.k+5128 ∧
    highBlock (c.pi.extract (c.k+816) (c.k+880)) 0 = true ∧
    ∃ cs, ∃ ps : List Nat, ∃ u rows, ps.length = 16 ∧ Evidence14 s.next.1 L cs ps u #[] rows := by
  obtain ⟨cs,ss,y,u,high,v,next,w,bytes,rows,b,r,fold,read,valid,seeded,auth,g,_⟩ := h
  obtain ⟨au,pu,ku,_⟩ := folds_run fold a
  obtain ⟨_,hhigh,_,hv⟩ := take_ok read
  subst v
  obtain ⟨aw,pw,kw,_⟩ := seed_run seeded au
  obtain ⟨ab,pb,_,kb,_,ps,cur,_,_,count,opened,_⟩ := first_auth_run auth aw
  obtain ⟨_,mem,_,_,pt,kt,_⟩ := group_ok g
  refine ⟨⟨_,ab.extend _,mem⟩,pt.trans (pb.trans (pw.trans pu)),?_,?_,cs,ps,cur,rows,count,opened⟩
  · change w.k = u.k + 64 + 136 at kw
    omega
  · rw [hhigh,pu,ku,Nat.add_assoc] at valid
    exact valid

theorem first_offsets {target : FE2} {initial : Digest × Array Sample} {eq : Equation}
    (h : OpeningTrace L 5800 target initial c eq t) (a : Anchored L c.st) (offset : c.k = 5936) :
    highBlock (c.pi.extract 6808 6872) 0 = true ∧
    ∃ b, ∃ z : Cursor, Anchored L z.st ∧ z.pi = c.pi ∧ z.k = 11120 ∧
      ∃ lambda, ∃ d v, EarlyTrace L .middle b z d v ∧ LastTrace L 5800 lambda d v eq t := by
  obtain ⟨answers,u,lambda,v,x,w,b,z,read,g,first,middle,last⟩ := h
  obtain ⟨_,_,_,hu⟩ := take_ok read
  subst u
  obtain ⟨_,mem,_,_,pv,kv,_⟩ := group_ok g
  obtain ⟨aw,pw,kw,valid,_⟩ := first_block first ⟨_,a.extend _,mem⟩
  change v.k = c.k + 48 + 8 at kv
  change v.pi = c.pi at pv
  rw [pv,kv,offset] at valid
  exact ⟨valid,x,w,aw,pw.trans pv,by omega,lambda,b,z,middle,last⟩

theorem high_offsets {target : FE2} {initial : Digest × Array Sample} {eq : Equation}
    (h : OpeningTrace L 5800 target initial c eq t) (a : Anchored L c.st) (offset : c.k = 5936) :
    highBlock (c.pi.extract 6808 6872) 0 = true ∧
    highBlock (c.pi.extract 11936 12000) 0 = true ∧
    highBlock (c.pi.extract 15784 17400) 1552 = true ∧ t.pi = c.pi ∧ t.k = 19568 := by
  obtain ⟨first,b,z,az,pz,kz,lambda,d,v,middle,last⟩ := first_offsets h a offset
  obtain ⟨cs,ss,y,u,high,r,next,w,bytes,rows,j,m,fold,read,valid,seeded,auth,g,_⟩ := middle
  obtain ⟨au,pu,ku,_⟩ := folds_run fold az
  obtain ⟨_,hhigh,_,hr⟩ := take_ok read
  subst r
  obtain ⟨aw,pw,kw,_⟩ := seed_run seeded au
  change Success L (authenticate .middle b.next.1 cs #[]) w (bytes,rows) j at auth
  obtain ⟨aj,pj,_⟩ := auth_run auth aw
  have kj : j.k = w.k + 8 + 11*256 := (auth_offsets auth).1
  obtain ⟨_,mem,_,_,pv,kv,_⟩ := group_ok g
  have av : Anchored L v.st := ⟨_,aj.extend _,mem⟩
  have file : v.pi = c.pi := pv.trans (pj.trans (pw.trans (pu.trans pz)))
  change w.k = u.k + 64 + 136 at kw
  have pos : v.k = 14968 := by omega
  rw [hhigh,pu,pz,ku,kz] at valid
  obtain ⟨fs,samples,val,q,tail,p,⟨n,out⟩,final,take,guarded,_,check,endpos,_⟩ := last
  obtain ⟨aq,pq,kq,_⟩ := folds_run final av
  obtain ⟨_,htail,_,hp⟩ := take_ok take
  subst p
  simp only [authenticate14,show (Layer.last != Layer.first) = true by decide, ↓reduceIte] at check
  obtain ⟨_,pt,_⟩ := auth_run check aq
  rw [htail,pq,file,kq,pos] at guarded
  exact ⟨first,valid,guarded,pt.trans (pq.trans file),endpos⟩

end Packed674.Columns14.Reader

namespace Packed674.Columns14.Input
open RecursionFast Lvm Packed674.Wire
set_option autoImplicit false

def HighGuards (pi : Proof) : Prop :=
  ∀ k : Fin 3, highBlock (pi.extract (highOffset k) (highOffset k + 16 * highCount k))
    (if k = 2 then 1552 else 0) = true

theorem high_guards {pi logical : Proof} (restoreOk : restore pi = some logical)
    {L : Log} {c t : Cursor} {target : FE2} {initial : Digest × Array Sample} {eq : Equation}
    (h : Reader.OpeningTrace L 5800 target initial c eq t) (a : Anchored L c.st)
    (file : c.pi = logical) (offset : c.k = 5936) : HighGuards pi := by
  obtain ⟨first,middle,last,_⟩ := Reader.high_offsets h a offset
  rw [file] at first middle last
  intro k
  rw [((restore_spec restoreOk).2.2 k).2]
  fin_cases k
  · exact first
  · exact middle
  · exact last

end Packed674.Columns14.Input

end

/-! ## Run -/

section
namespace Packed674.Columns14.Reader
open RecursionFast Lvm Packed674.Wire Machine
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 9000
set_option linter.constructorNameAsVariable false

def state (s : PartialOpening) : Packed674.Wire.State :=
  (s.next,s.target,#[],s.alphas,s.terms,#[])

def EvidenceAt (l : Layer) (root : Digest) (L : Log) (cs : Array (FE2 × FE2))
    (p : Array FE2) (ps : List Nat) (c : Cursor) (rows : Array Sample) :=
  if l = .first then Evidence14 root L cs ps c #[] rows
  else Evidence l root L cs p ps c #[] rows

structure AuthAt (L : Log) (l : Layer) (root : Digest) (cs : Array (FE2 × FE2))
    (p : Array FE2) (r : BEEP.Request) (rows : Array Sample) (t : Cursor) : Prop where
  anchor : Anchored L r.cursor.st
  mem : (digestBytes r.cursor.st ++ r.cursor.pending,r.state) ∈ L
  finish : Anchored L t.st
  draw : ∃ ps u, (draw l r.state r.nonce).runLog L = some (some (ps,t.st)) ∧
    ps.length = draws l ∧ EvidenceAt l root L cs p ps u rows
  run : ∃ n, Success L (authenticate14 l root cs p) r.cursor (n,rows) t

variable {L : Log} {c t i j : Cursor} {s z : PartialOpening} {l : Layer}
  {root : Digest} {cs : Array (FE2 × FE2)} {p : Array FE2} {n : Nat} {rows : Array Sample}

theorem auth_at (h : Success L (authenticate14 l root cs p) c (n,rows) t)
    (a : Anchored L c.st) : ∃ d, AuthAt L l root cs p ⟨c,d⟩ rows t := by
  cases l
  · obtain ⟨at',_,_,_,d,ps,u,m,r,len,ev,_⟩ := first_auth_run h a
    exact ⟨d,a,m,at',⟨ps,u,r,len,ev⟩,n,h⟩
  · obtain ⟨at',_,_,d,ps,u,m,r,len,ev⟩ := auth_run (l := .middle) h a
    exact ⟨d,a,m,at',⟨ps,u,r,len,ev⟩,n,h⟩
  · obtain ⟨at',_,_,d,ps,u,m,r,len,ev⟩ := auth_run (l := .last) h a
    exact ⟨d,a,m,at',⟨ps,u,r,len,ev⟩,n,h⟩

structure EarlyAt (L : Log) (k next : Fin 3) (s z : PartialOpening)
    (i j c t : Cursor) (e : BEEP.Early) : Prop where
  link : ∃ u v, BEEP.Folded L k (state s) c u e.block e.ss e.y ∧
    Success L (takeBytes 64) u e.high v ∧ BEEP.Seeded L next z.next v e.request.cursor
  seedQuery : e.block.seed.query = Packed674.Wire.seedQuery i
  samples : s.next.2 = BEEP.seedSamples e.block.seed.draw j.pending
  auth : AuthAt L (tree k) s.next.1 e.block.challenges #[] e.request e.rows e.groupStart
  group : Success L (group (9+draws (tree k))) e.groupStart e.r t
  claim : z = advanceClaim (tree k) s e.block.challenges e.ss e.y e.high z.next e.rows e.r

theorem early_at {k next : Fin 3}
    (step : (if tree k == .first then Layer.middle else .last) = tree next)
    (seeded : BEEP.Seeded L k s.next i j) (anchor : Anchored L c.st)
    (h : EarlyTrace L (tree k) s c z t) :
    ∃ e, EarlyAt L k next s z i j c t e ∧ Anchored L t.st ∧
      ∃ v, BEEP.Seeded L next z.next v e.request.cursor := by
  obtain ⟨a,ss,y,u,high,v,initialState,w,bytes,out,g,r,fold,read,_,seed,auth,group,rfl⟩ := h
  obtain ⟨b,hb,rfl,query,samples⟩ := BEEP.folded_run (s := state s) seeded anchor fold
  obtain ⟨au,_⟩ := folds_run hb.run anchor
  obtain ⟨_,_,_,rfl⟩ := take_ok read
  rw [step] at seed
  have nextSeed : BEEP.Seeded L next initialState _ w := ⟨seed,au⟩
  obtain ⟨d,seen⟩ := auth_at auth (seed_run seed au).1
  obtain ⟨_,mem,_⟩ := group_ok group
  let e : BEEP.Early := ⟨b,ss,y,high,out,r,g,⟨w,d⟩⟩
  exact ⟨e,⟨⟨u,_,hb,read,nextSeed⟩,query,samples,seen,group,rfl⟩,
    ⟨_,seen.finish.extend _,mem⟩,_,nextSeed⟩

def rawTail (high : ByteArray) := Array.ofFn fun i : Fin 101 => readE high (16*i.val)

structure LastAt (L : Log) (s : PartialOpening) (i j c t : Cursor) (lambda : FE2)
    (eq : Equation) (b : BEEP.Block) (r : BEEP.Request) (z : Packed674.Wire.State) : Prop where
  fold : ∃ u ss high, BEEP.Folded L 2 (state s) c u b ss z.2.1 ∧
    Success L (takeBytes 1616) u high r.cursor ∧ z.2.2.2.2.2 = rawTail high ∧
    ∀ a ∈ ss, terminalCheck a (tailPoly high) = true
  seedQuery : b.seed.query = Packed674.Wire.seedQuery i
  samples : s.next.2 = BEEP.seedSamples b.seed.draw j.pending
  auth : ∃ out, AuthAt L .last s.next.1 b.challenges (terminalPad z.2.2.2.2.2 101) r out t
  publicEq : eq = equation s lambda b.challenges z.2.1 (terminalPad z.2.2.2.2.2 101)

theorem last_at {base : Nat} {lambda : FE2} {eq : Equation}
    (seeded : BEEP.Seeded L 2 s.next i j) (anchor : Anchored L c.st)
    (h : LastTrace L base lambda s c eq t) :
    ∃ b r z, LastAt L s i j c t lambda eq b r z := by
  obtain ⟨a,ss,y,u,high,v,⟨n,out⟩,fold,read,_,checks,auth,_,_,rfl⟩ := h
  obtain ⟨b,hb,rfl,query,samples⟩ := BEEP.folded_run (s := state s) seeded anchor fold
  obtain ⟨au,_⟩ := folds_run hb.run anchor
  obtain ⟨_,_,_,rfl⟩ := take_ok read
  obtain ⟨d,seen⟩ := auth_at auth au
  exact ⟨b,⟨_,d⟩,(s.next,y,#[],s.alphas ++ b.challenges.map Prod.fst,s.terms,rawTail high),
    ⟨u,ss,high,hb,read,rfl,checks⟩,query,samples,⟨out,seen⟩,rfl⟩

structure Run (L : Log) (i j c : Cursor) (target : FE2) (initial : Digest × Array Sample)
    (eq : Equation) (e : BEEP.Execution) : Prop where
  answers : Success L (takeBytes 48) c e.answers e.u
  mix : Success L (group 4) e.u eq.lambda e.v
  seeds : (∃ m, BEEP.Seeded L 1 e.a.1 m e.first.request.cursor ∧
      e.middle.block.seed.query = Packed674.Wire.seedQuery m) ∧
    (∃ n, BEEP.Seeded L 2 e.b.1 n e.middle.request.cursor ∧
      e.last.seed.query = Packed674.Wire.seedQuery n)
  stages : ∃ a b m n,
    e.a = state a ∧ e.b = state b ∧
    EarlyAt L 0 1 (start initial target e.answers eq.lambda) a i j e.v e.i e.first ∧
    EarlyAt L 1 2 a b m e.first.request.cursor e.i e.j e.middle ∧
    LastAt L b n e.middle.request.cursor e.j e.k eq.lambda eq e.last e.request e.z

theorem execution {base : Nat} {target : FE2} {initial : Digest × Array Sample} {eq : Equation}
    (seeded : BEEP.Seeded L 0 initial i j) (anchor : Anchored L c.st)
    (h : OpeningTrace L base target initial c eq t) :
    ∃ e, Run L i j c target initial eq e ∧ e.k = t := by
  obtain ⟨answers,u,lambda,v,x,w,y,z,read,g,first,middle,last⟩ := h
  obtain ⟨_,_,_,hu⟩ := take_ok read
  obtain ⟨_,mem,_⟩ := group_ok g
  have au : Anchored L u.st := by rw [hu]; exact anchor
  obtain ⟨a,ha,aw,m,sm⟩ := early_at (k := 0) (next := 1) rfl seeded ⟨_,au.extend _,mem⟩ first
  obtain ⟨b,hb,az,n,sn⟩ := early_at (k := 1) (next := 2) rfl sm aw middle
  obtain ⟨d,r,f,hf⟩ := last_at sn az last
  have he : eq.lambda = lambda := congrArg Equation.lambda hf.publicEq
  let e : BEEP.Execution := ⟨answers,u,v,w,z,t,a,b,d,r,state x,state y,f⟩
  refine ⟨e,⟨read,?_,⟨⟨m,sm,hb.seedQuery⟩,⟨n,sn,hf.seedQuery⟩⟩,x,y,m,n,rfl,rfl,?_,hb,?_⟩,rfl⟩
  · rw [he]; exact g
  · rw [he]; exact ha
  · rw [he]; exact hf

end Packed674.Columns14.Reader

end

/-! ## Layout -/

section
namespace Packed674.Columns14.Reader
open RecursionFast Lvm Packed674.Wire Machine
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 9000

variable {L : Log} {i j c t : Cursor} {s z : PartialOpening} {k next : Fin 3}
  {e : BEEP.Early} {π logical : Proof}

theorem EarlyAt.layout (h : EarlyAt L k next s z i j c t e)
    (restore : Input.restore π = some logical) (a : Anchored L c.st)
    (file : c.pi = logical) (offset : c.k + 816 = Input.highOffset k)
    (early : k ≠ 2) (link : Input.highOffset k + 64 = Input.rootOffset next) :
    Input.HighBytes k π e.tail ∧ Input.RootBytes next π z.next.1 ∧
    t.pi = logical ∧ Anchored L t.st ∧ t.k = c.k + (if k = 0 then 5128 else 3848) := by
  obtain ⟨u,v,fold,read,seed⟩ := h.link
  obtain ⟨au,pu,ku,_⟩ := folds_run fold.run a
  obtain ⟨_,high,_,hv⟩ := take_ok read
  have off : u.k = Input.highOffset k := ku.trans offset
  have fv : v.pi = logical := by rw [hv]; exact pu.trans file
  have ov : v.k = Input.rootOffset next := by rw [hv]; exact congrArg (· + 64) off |>.trans link
  have root := Input.restored_root restore v fv ov
  rw [← seed_root seed.source.1] at root
  obtain ⟨aw,pw,kw,_⟩ := seed_run seed.source.1 seed.source.2
  obtain ⟨_,mem,_,_,pt,kt,_⟩ := group_ok h.group
  refine ⟨?_,root,?_,⟨_,h.auth.finish.extend _,mem⟩,?_⟩
  · have hi := Input.restored_high restore k
    rw [show Input.highCount k = 4 from ite_eq_right early] at hi
    rw [pu,file,off] at high
    unfold BEEP.Early.tail BEEP.highFour
    rw [high]
    exact hi
  · obtain ⟨n,auth⟩ := h.auth.run
    rw [pt,← fv,← pw]
    fin_cases k
    · exact (first_auth_run auth aw).2.1
    · exact (auth_run (l := .middle) auth aw).2.1
    · contradiction
  · obtain ⟨n,auth⟩ := h.auth.run
    rw [hv] at kw
    change e.request.cursor.k = u.k + 64 + 136 at kw
    fin_cases k
    · have step := (first_auth_run auth aw).2.2.2.1
      change t.k = c.k + 5128
      omega
    · have step : e.groupStart.k = e.request.cursor.k + 8 + 11*256 :=
        (auth_offsets (l := .middle) auth).1
      change t.k = c.k + 3848
      omega
    · contradiction

structure Bytes (π : Proof) (initial : Digest × Array Sample) (e : BEEP.Execution) : Prop where
  root₀ : Input.RootBytes 0 π initial.1
  root₁ : Input.RootBytes 1 π e.a.1.1
  root₂ : Input.RootBytes 2 π e.b.1.1
  high₀ : Input.HighBytes 0 π e.first.tail
  high₁ : Input.HighBytes 1 π e.middle.tail
  high₂ : Input.HighBytes 2 π e.poly

theorem Run.layout {initial : Digest × Array Sample} {target : FE2} {eq : Equation}
    {exec : BEEP.Execution} (h : Run L i j c target initial eq exec)
    (restore : Input.restore π = some logical) (seed : BEEP.Seeded L 0 initial i j)
    (fi : i.pi = logical) (oi : i.k = 5800)
    (a : Anchored L c.st) (file : c.pi = logical) (offset : c.k = 5936) :
    Bytes π initial exec := by
  have root := Input.restored_root (k := 0) restore i fi oi
  rw [← seed_root seed.source.1] at root
  obtain ⟨_,_,_,hu⟩ := take_ok h.answers
  obtain ⟨_,mem,_,_,pv,kv,_⟩ := group_ok h.mix
  have au : Anchored L exec.u.st := by rw [hu]; exact a
  have av : Anchored L exec.v.st := ⟨_,au.extend _,mem⟩
  rw [hu] at pv kv
  change exec.v.k = c.k + 48 + 8 at kv
  obtain ⟨x,y,m,n,ex,ey,first,middle,last⟩ := h.stages
  obtain ⟨high₀,root₁,pw,aw,kw⟩ := first.layout restore av (pv.trans file)
    (by change _ = 6808; omega) (by decide) rfl
  change exec.i.k = exec.v.k + 5128 at kw
  obtain ⟨high₁,root₂,pz,az,kz⟩ := middle.layout restore aw pw
    (by change _ = 11936; omega) (by decide) rfl
  change exec.j.k = exec.i.k + 3848 at kz
  obtain ⟨d,ss,high,fold,read,poly,_⟩ := last.fold
  obtain ⟨_,pd,kd,_⟩ := folds_run fold.run az
  have bytes := (take_ok read).2.1
  rw [pd,pz,show d.k = 15784 by omega] at bytes
  refine ⟨root,by rw [ex]; exact root₁,by rw [ey]; exact root₂,high₀,high₁,?_⟩
  unfold BEEP.Execution.poly
  rw [poly,bytes]
  exact Input.restored_high restore 2

end Packed674.Columns14.Reader

end
