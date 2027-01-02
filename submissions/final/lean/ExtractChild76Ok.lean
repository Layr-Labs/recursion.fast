import ExtractChild76Budget
import ExtractChild76
import SparsePack012
import Certificate76
import ExtractChild76Align
section
namespace Packed674.ExtractChild76
open RecursionFast Lvm Lvm.X Lvm.FS Lvm.T Lvm.Nb Lvm6 Lvm6.FD Lvm6.X Lvm6.Whir
  Lvm6.Inner4Ary Lvm6.Inner4Ary.Out Lvm6.Inner4Ary.XSpec Lvm6.Inner4Ary.XFront
  Lvm6.Inner4Ary.XDesc
open Packed674.Unified (headerBytes)
open _root_.Trial.Replay (cfg)
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
open Lvm6.Subfield32.Static
theorem child_ok : PublicMachine.ChildOk decoder where
  wf := structural.1
  bounds c π L s sz hq ht hs _ :=
    boundsOk_of_safe (.seq (front_safe c π L sz hq ht)
      (.seq (safe_of_noLoopT structural.2.1)
        (.seq (safe_of_noLoopT structural.2.2)
          (safe_of_noLoopT Unified.Machine.structural.2.2)))) structural.1 s hs
  cost t := by
    have h := JointInner.View.limit_ok decoder affine.1 t
    rw [affine.2.1,affine.2.2] at h
    omega
  outs t := by
    have h := (Unified.Machine.output_bound t).2
    simp only [Unified.Machine.decoder,outs] at h
    simp only [decoder,outs,outs_zero front t no_out.1,outs_zero descent t no_out.2.1,
      outs_zero (splitCols 256) t no_out.2.2,zero_add]
    omega
end Packed674.ExtractChild76
end
section
section
namespace Packed674.ExtractChild76
open RecursionFast Lvm Lvm.X Lvm.FS Lvm.T Lvm.Nb Lvm6 Lvm6.FD Lvm6.X Lvm6.Whir
  Lvm6.Inner4Ary Lvm6.Inner4Ary.Out Lvm6.Inner4Ary.XSpec Lvm6.Inner4Ary.XFront
  Lvm6.Inner4Ary.XDesc
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 18000
def Stores (s : St) (q : Stack) : Prop :=
  ∀ m < 128, ∀ r < 32768, rd s.M (columns + 2^22 * (2*m) + r) = (q (m*32768+r)).toBitVec
theorem split_sem (I : Array Word) (s : St) (ok : Inv s.M) (sz : 2^36 ≤ s.M.size)
    (n : Nat) (hn : n ≤ 256) :
    let t := semXIR I (splitCols n) s
    Inv t.M ∧ t.o = s.o ∧ t.M.size = s.M.size ∧
    (∀ m < n, ∀ r < stride4, rd t.M (Unified.Machine.source m + r) = rd s.M (source m + r)) ∧
    ∀ x, regs ≤ x → x < Unified.Machine.columns → rd t.M x = rd s.M x := by
  induction n with
  | zero =>
    simp only [splitCols,semXIR,runPrims,List.foldl]
    exact ⟨ok,trivial,trivial,fun _ h => (Nat.not_lt_zero _ h).elim,fun _ _ _ => trivial⟩
  | succ k ih =>
    let t := semXIR I (splitCols k) s
    obtain ⟨inv,out,size,read,frame⟩ := ih (by omega)
    have mem : 2^36 ≤ t.M.size := by rw [show t.M.size = s.M.size from size]; exact sz
    have low : regs ≤ source k := by unfold regs source columns; omega
    have high : source k + stride4 ≤ Unified.Machine.columns := by
      unfold source columns stride4 Unified.Machine.columns; omega
    have dst : Unified.Machine.columns ≤ Unified.Machine.source k := by unfold Unified.Machine.source; omega
    have endAt : Unified.Machine.source k + stride4 ≤ 2^36 := by
      unfold Unified.Machine.source Unified.Machine.columns stride4; omega
    obtain ⟨copies,other,valid⟩ := mcpIR_sem I t inv (n := stride4) (src := source k)
      (dst := Unified.Machine.source k) (str := 1) (by decide)
      (by rw [one_mul]; omega) (by decide) ((by decide : regs ≤ Unified.Machine.columns).trans dst)
      (by omega) (endAt.trans mem) (fun i hi => Or.inl (by rw [one_mul]; omega))
      (fun i _ => by omega)
    dsimp only
    rw [splitCols,semXIR_seq]
    refine ⟨valid,(sem_o I _ t (hasOut_mcpIR _ _ _ _)).trans out,
      (size_sem ..).trans size,?_,?_⟩
    · intro m hm r hr
      by_cases eq : m = k
      · subst m
        rw [copies r hr,one_mul]
        exact frame _ (by omega) (by omega)
      · have early : Unified.Machine.source m + r < Unified.Machine.source k := by
          unfold Unified.Machine.source; unfold stride4 at hr; omega
        exact (other _ (by unfold regs Unified.Machine.source Unified.Machine.columns; omega)
          (Or.inl early)).trans (read m (by omega) r hr)
    · intro x l h
      exact (other x l (Or.inl (lt_of_lt_of_le h dst))).trans (frame x l h)
theorem split_stores (I : Array Word) (s : St) (q : Stack) (ok : Inv s.M) (sz : 2^36 ≤ s.M.size)
    (stored : Stores s q) :
    let t := semXIR I (splitCols 256) s
    Inv t.M ∧ t.o = s.o ∧ t.M.size = s.M.size ∧ Unified.Machine.Stores t q := by
  obtain ⟨inv,o,z,copies,_⟩ := split_sem I s ok sz 256 le_rfl
  refine ⟨inv,o,z,?_⟩
  intro m hm r hr
  rw [copies m hm r hr,source,Nat.add_assoc]
  unfold stride4 at hr ⊢
  rw [stored (m/2) (by omega) _ (by omega)]
  rw [show m / 2 * 32768 + (16384 * (m % 2) + r) = m * 16384 + r by omega]
end Packed674.ExtractChild76
end
section
namespace Packed674.Unified.Machine
open RecursionFast Lvm Lvm.X Lvm.T Lvm6 Lvm6.X Lvm6.Inner4Ary
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
theorem output_sem76 (c : Digest) (π : Proof) (L : Log) (h : Header)
    (read : parse π = some h) (sz : π.size = 161872) (member : c = h.A ∨ c = h.B)
    (s : St) (q : Stack) (hs : Inv s.M) (empty : s.o = #[]) (space : 2^36 ≤ s.M.size)
    (stored : Stores s q) :
    let w := witnessOf (nodeHeader h) q
    decodeWit (semXIR (extractorInput c π L).toArray output s).o.toList =
      Joint.project h.A h.B c w.toChildren.wit (.leaf w.xs) := by
  intro w
  set I := (extractorInput c π L).toArray
  have cmp := on_tape c π L s hs h read
  obtain ⟨inv,o,z,cols⟩ := select_preserves I s q hs stored
  have wire : h.wire = π := by
    unfold parse at read
    split_ifs at read
    cases Option.some.inj read
    rfl
  have lo : (nodeHeader h).c' = readDigestAt π 104 := by simp [nodeHeader,wire]
  have hi : (nodeHeader h).h = readDigestAt π 136 := by simp [nodeHeader,wire]
  have big : 2^36 ≤ (semXIR I selectA s).M.size := by rw [z]; exact space
  rw [output,semXIR_seq,semXIR_ite]
  by_cases left : c = h.A
  · rw [ite_eq_right (cmp.mpr left), Joint.project, ite_eq_left left]
    have t0 := tape_header c π L 104 (by decide) (by rw [sz]; decide)
    have t1 := tape_header c π L 136 (by decide) (by rw [sz]; decide)
    rw [← lo] at t0
    rw [← hi] at t1
    have n := node_sem I (nodeHeader h).c' (nodeHeader h).h t0 t1 q (semXIR I selectA s) inv (o.trans empty) big cols
    dsimp only [w,witnessOf,Children.wit,childrenOf,region,Bool.false_eq_true,↓reduceIte]
    rw [show region 21 false q = q from rfl]
    exact n
  · have right := member.resolve_left left
    have zero := not_ne_iff.mp (mt cmp.mp left)
    rw [ite_eq_left zero,Joint.project,ite_eq_right left,ite_eq_left right]
    dsimp only [w,witnessOf]
    exact leaf_sem I (semXIR I selectA s) q inv (o.trans empty) big cols
end Packed674.Unified.Machine
end
section
namespace Trial.Entry.Public
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CombinedCert Lvm6.FD
open Packed674 Packed674.Machine Lvm.Nb Lvm6.Inner4Ary
open Packed674.ExtractChild76
open Lvm6.Inner4Ary.Whir4Ext Lvm6.Inner4Ary.Phases Lvm6.Inner4Ary.Asm Lvm6.V
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 18000
variable {plan : Option Checked} {code : XIR} {projected : Extract}
  {vk c : Digest} {pi : Proof} {L : Log}
def StackRecovery (vk c : Digest) (pi : Proof) (L : Log) : Prop :=
  ∀ h, Unified.parse pi = some h → h.wire = pi → h.vk = vk →
    h.wire.size = 161872 → ∀ ns : NS4, WalkEnd h L ns →
    runVF4 (ofVF (Trial.Replay.program76 (Unified.nodeHeader h) (Unified.treeHeader h))) h.wire ns.acc = true →
    ns.off = 161872 → ns.caps = [(952,22,6,776),(68904,20,6,1024)] →
    List.Forall₂ (XSpec.NV4MatchesSrc4 ExtractChild76.query h.wire L) ns.acc.reverse sources →
    ∃ q, Unified.jointOK (Unified.nodeHeader h) (Unified.treeHeader h) q ∧
      (InDomFinal c pi L → ∀ s : X.St, Inv s.M → s.o = #[] →
        XB.mem6B + mpwX * (extractorInput c pi L).length ≤ s.M.size →
        let I := (extractorInput c pi L).toArray
        Stores (semXIR I descent (semXIR I ExtractChild76.front s)) q)
theorem decode_stack76 (f d prog : XIR)
    (hp : prog = .seq f (.seq d (.seq (splitCols 256) Unified.Machine.output)))
    (wf : WF f) (wd : WF d)
    (nf : hasOutF f = false) (nd : hasOutF d = false)
    (h : Unified.Header) (q : Stack)
    (read : Unified.parse pi = some h) (sz : pi.size = 161872)
    (member : c = h.A ∨ c = h.B)
    (s : X.St) (inv : Inv s.M) (empty : s.o = #[])
    (mem : XB.mem6B + mpwX * (extractorInput c pi L).length ≤ s.M.size)
    (stored : let I := (extractorInput c pi L).toArray
              Stores (semXIR I d (semXIR I f s)) q) :
    let w := Unified.witnessOf (Unified.nodeHeader h) q
    decodeWit (semXIR (extractorInput c pi L).toArray prog s).o.toList =
      Joint.project h.A h.B c w.toChildren.wit (.leaf w.xs) := by
  let I := (extractorInput c pi L).toArray
  let u := semXIR I f s
  let t := semXIR I d u
  have hi : Inv t.M := inv_sem I wd (inv_sem I wf inv)
  have he : t.o = #[] := (sem_oF I d u nd).trans
    ((sem_oF I f s nf).trans empty)
  have space : 2^36 ≤ t.M.size := by
    have e : t.M.size = s.M.size := (size_sem ..).trans (size_sem ..)
    rw [e]; exact (Nat.le_add_right XB.mem6B _).trans mem
  obtain ⟨vi,vo,vz,cols⟩ := split_stores I t q hi space stored
  simp only [hp,semXIR_seq]
  have answer := Unified.Machine.output_sem76 c pi L h read sz member _ q vi (vo.trans he)
    (by rw [vz]; exact space) cols
  dsimp only [t,u,I] at answer
  exact answer
theorem child_stack (hs : isS pi = true) (hb : Cert.isB pi = false)
    (tag : Unified.tag pi = true)
    (ok : (Unified.verify Trial.Replay.replay76 vk c pi).runLog L = some true)
    (recover : StackRecovery vk c pi L) :
    ∃ w, extract plan decoder code projected c pi L = some w ∧ Rel (accV (program plan) vk) c w := by
  obtain ⟨h,read,wire,key,_,member,sz,run⟩ := child_header ok
  obtain ⟨size,left,right,ns,det,check,guard,ks,off,caps,events⟩ := align_run h L run
  obtain ⟨q,joint,stored⟩ := recover h read wire key size ns det check off caps events
  let S := candidate plan decoder code projected
  have eq : S.acc = accV (program plan) := acc_eq (program plan) _ rfl rfl
  obtain ⟨a,children,n,b⟩ := Unified.witness_good S h _ _ q
    (by rw [eq]; exact inner_accepts plan h.vk) guard ks rfl (by simp [Unified.nodeHeader])
    left right joint
  rw [key] at children
  obtain ⟨w,select,rel⟩ := Joint.project_sound (Rel (S.acc vk)) h.A h.B c
    (Unified.witnessOf (Unified.nodeHeader h) q).toChildren.wit
    (.leaf (Unified.witnessOf (Unified.nodeHeader h) q).xs)
    ⟨a,children⟩ ⟨by rw [n]; decide,b⟩ member
  rw [eq] at rel
  refine child_branch hs hb tag ok ⟨w,rel⟩ ?_
  intro hd s inv empty mem
  exact ⟨w,(decode_stack76 (L := L) ExtractChild76.front descent decoder rfl
    structural.1.1 structural.1.2.1 no_out.1 no_out.2.1 h q read sz member s inv empty mem
    (stored hd s inv empty mem)).trans select,rel⟩
end Trial.Entry.Public
end
end
