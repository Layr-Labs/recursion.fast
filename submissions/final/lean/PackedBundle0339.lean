import PackedBundle0338
import PackedBundle0335
import PackedBundle0318
import Lvm6XFillG

section ScopePackedExtTarget


namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Nb Lvm6 Lvm6.CompactB Lvm6.X Lvm6.Balanced
open Lvm6.Tower32 Lvm6.Ring32 Lvm6.NodeB LeanVM.Parameters Polynomial
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8000
noncomputable section
open Basis

def target (k : Fin 3) : XIR :=
  .seq (convertTarget (stages k)) (reverseTarget k (bankAt (stages k)))

theorem target_static (l : Fin 3) :
    WF (target l) ∧ NoLoopT (target l) ∧ hasOut (target l) = false ∧
    sizeIR (target l) ≤ 45+stages l*1038 ∧
    ∀ t, cost (target l) t ≤ 17+stages l*(30+823*2^stages l)+26*RowFold.terms l := by
  obtain ⟨d,e,f,g,j⟩ := convertTarget_static _ (stages_bound l).1
  obtain ⟨k,m,n,o,p,_⟩ := reverseTarget_static l (bankAt (stages l))
  refine ⟨⟨d,k⟩,⟨e,m⟩,by simp [target,hasOut,f,n],?_,?_⟩
  · rw [target,sizeIR,o]; omega
  · intro t
    have hc := j t
    rw [show 29+823*2^stages l+1 = 30+823*2^stages l by omega] at hc
    rw [target,cost,p]; omega

theorem target_sem (l : Fin 3) (a : Nat → E2) (I : Array Word) (s : St)
    (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (read : ∀ i < 2^stages l, rdE2 s.M (lowBase+2*i) = pad (RowFold.terms l) a i) :
    let t := semXIR I (target l) s
    X.Inv t.M ∧ RowFold.Table l (message (RowFold.terms l) a) t.M ∧
    ∀ z, regs ≤ z → (z < RowFold.coeffBase ∨ 2^33+2^23 ≤ z) → rd t.M z = rd s.M z := by
  obtain ⟨hh,_,hb,_⟩ := stages_bound l
  let u := semXIR I (convertTarget (stages l)) s
  obtain ⟨hu,he,_,fr⟩ := layers_sem (forwardStage (stages l)) _ _ le_rfl (forwardStage_ok _ hh)
    I s hs hz _ read
  obtain ⟨hl,hr⟩ := bank_target l (stages l)
  have size : XB.mem6B ≤ u.M.size := by unfold u; rw [size_sem]; exact hz
  obtain ⟨ht,table,keep,_⟩ := reverseTarget_sem l _ I u hu size hl hr a
    (fun i hi => he.finish i (hi.trans_le hb))
  rw [target,semXIR_seq]
  refine ⟨ht,table,?_⟩
  intro z h hz'
  have e : RowFold.coeffBase + 2*RowFold.terms l ≤ lowBase := by fin_cases l <;> decide
  have b : lowBase + 2^19 + 2*2^17 ≤ 2^33+2^23 := by decide
  refine (keep z h (by omega)).trans (fr z h ?_)
  intro v hv
  obtain ⟨_,i,j,_⟩ := bank_limits _ (v+1) hh
  have := Nat.pow_le_pow_right (by decide : 0 < 2) hh
  omega

end
end Packed674.Machine

end ScopePackedExtTarget

section ScopePackedExtHeader



-- #674 CompactBCert's header bridge, specialized to the new front.
namespace Packed674.Front
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.X Lvm.Nb Lvm6 Lvm6.FD Lvm6.X Lvm6.CompactB
open Machine
set_option maxRecDepth 7000
set_option maxHeartbeats 480000

theorem header_shift {π raw : Proof} (hπ : 2000 ≤ π.size)
    (heq : π.extract 8 824 = raw.extract 24 840) (hrSz : 840 ≤ raw.data.size)
    {k : Nat} (hk : k < 816) :
    π.data.getD (8 + k) 0 = raw.data.getD (24 + k) 0 := by
  have hget := congrArg (fun b : ByteArray => b.data[k]?) heq
  have hpSz : 2000 ≤ π.data.size := hπ
  have hkP : k < (π.extract 8 824).data.size := by
    rw [ByteArray.data_extract, Array.size_extract]; omega
  have hkR : k < (raw.extract 24 840).data.size := by
    rw [ByteArray.data_extract, Array.size_extract]; omega
  rw [Array.getElem?_eq_getElem hkP, Array.getElem?_eq_getElem hkR] at hget
  have hval := Option.some.inj hget
  simp only [ByteArray.data_extract, Array.getElem_extract] at hval
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega : 8 + k < π.data.size),
    Array.getElem?_eq_getElem (by omega : 24 + k < raw.data.size), Option.getD_some]
  exact hval

theorem header_tape {c : Digest} {π raw : Proof} {L : Log} {x : List UInt8}
    (hπ : 2000 ≤ π.size) (hrSz : 840 ≤ raw.data.size)
    (hrawN : raw.extract 16 24 = putLE64 131072)
    (tail : π.extract 8 824 = raw.extract 24 840)
    (hx : x = raw.data.toList.take (V.hdrLen (toVB P17B))) :
    OutputHeader (extractorInput c π L).toArray (hdrView P17B x) := by
  have hhl : V.hdrLen (toVB P17B) = 840 := rfl
  have hN : (hdrView P17B x).n.toNat = 131072 := by
    have hbyteN (k : Nat) (hk : k < 8) : x.getD (16 + k) 0 = (putLE64 131072).data.getD k 0 := by
      have hget := congrArg (fun b : ByteArray => b.data[k]?) hrawN
      have hkR : k < (raw.extract 16 24).data.size := by
        rw [ByteArray.data_extract, Array.size_extract]; omega
      have hkC : k < (putLE64 131072).data.size := by simp [putLE64]; omega
      rw [Array.getElem?_eq_getElem hkR, Array.getElem?_eq_getElem hkC] at hget
      have hval := Option.some.inj hget
      simp only [ByteArray.data_extract, Array.getElem_extract] at hval
      rw [hx, hhl, List.getD_eq_getElem?_getD, List.getElem?_take]
      simp only [show 16 + k < 840 by omega, ↓reduceIte,
          Array.getElem?_toList, Array.getElem?_eq_getElem (by omega : 16 + k < raw.data.size),
          Option.getD_some, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hkC]
      exact hval
    change (rdU64 x 16).toNat = 131072
    rw [toNat_rdU64']
    have hsum : (∑ i ∈ Finset.range 8, (x.getD (16 + i) 0).toNat * 256 ^ i) =
        ∑ i ∈ Finset.range 8, ((putLE64 131072).data.getD i 0).toNat * 256 ^ i :=
      Finset.sum_congr rfl fun i hi => by
        rw [Finset.mem_range] at hi; rw [hbyteN i hi]
    rw [hsum]
    decide
  have hdig (o off : Nat) (ho : 8 * o = 8 + off) (hoff : off + 32 ≤ 816) {i : Nat} (hi : i < 4) :
      (extractorInput c π L).toArray.getD (5 + o + i) 0 =
        (packBytes (rdD x (24 + off)).toList).getD i 0 := by
    have hl : (rdD x (24 + off)).toList.length = 32 := by simp
    have hp : i < (packBytes (rdD x (24 + off)).toList).length := by rw [packBytes_length, hl]; omega
    rw [List.getD_eq_getElem _ _ hp, packBytes_getElem, show 5 + o + i = 5 + (o + i) by omega,
        tape_word (by omega)]
    refine congrArg toWord (Finset.sum_congr rfl fun k hk => ?_)
    rw [Finset.mem_range] at hk
    rw [getD_rdD _ _ (by omega), hx, hhl, getD_take' _ (by omega)]
    have hsh := header_shift hπ tail hrSz (k := off + (8 * i + k)) (by omega)
    rw [show 8 * (o + i) + k = 8 + (off + (8 * i + k)) by omega,
        show 24 + off + (8 * i + k) = 24 + (off + (8 * i + k)) by omega]
    simp only [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, Array.getElem?_toList] at hsh ⊢
    rw [hsh]
  suffices h : HdrTapeC (extractorInput c π L).toArray (hdrView P17B x) from ⟨h.1,h.2.2,h.2.1⟩
  refine ⟨hN, fun i hi => ?_, ?_⟩
  · simpa [hdrView, Nat.add_assoc] using hdig 1 0 rfl (by decide) hi
  · have hl : (packBytes (hdrView P17B x).c'.toList).length = 4 := by
      rw [packBytes_length, Vector.length_toList]
    refine List.ext_getElem (by rw [List.length_map, List.length_range, hl]) fun i h1 h2 => ?_
    rw [List.getElem_map, List.getElem_range, ← List.getD_eq_getElem _ 0 h2]
    simpa [hdrView, Nat.add_assoc] using hdig 5 32 rfl (by decide) (by simpa using h1)

end Packed674.Front

end ScopePackedExtHeader

section ScopePackedEntry


namespace Packed674.Wire
open RecursionFast Lvm Packed674.Machine
local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind

set_option maxRecDepth 8000
set_option maxHeartbeats 450000

def mixRequest (c : Cursor) :=
  digestBytes c.st ++ ((c.pending ++ c.pi.extract c.k (c.k+48)) ++ c.pi.extract (c.k+48) (c.k+56))

theorem opening_mix {L : Log} {c t : Cursor} {target : FE2} {initial : Digest × Array Sample}
    {sizes : Array Nat} {eq : Equation}
    (h : Success L (opening target initial) c (sizes,eq) t) (ha : Anchored L c.st) :
    c.k + 56 ≤ c.pi.size ∧ Chain L (mixRequest c) ∧
    ∃ d, (mixRequest c,d) ∈ L ∧ ticket d < fee 4 ∧ fieldOf d = eq.lambda.toE2 := by
  unfold opening at h
  obtain ⟨answers,u,hu,h⟩ := success_bind h
  obtain ⟨mix,v,hv,h⟩ := success_bind h
  obtain ⟨_,_,_,h⟩ := success_bind h
  obtain ⟨_,_,_,h⟩ := success_bind h
  obtain ⟨_,_,_,h⟩ := success_bind h
  obtain ⟨_,_,_,ret⟩ := success_bind h
  have he : eq.lambda = mix := congrArg (fun p => p.2.lambda) (pure_ok ret).1
  obtain ⟨_,rfl,_,rfl⟩ := take_ok hu
  obtain ⟨hn,hm,paid,field,_⟩ := group_ok hv
  exact ⟨hn,ha.extend _,v.st,hm,paid,by rw [he]; exact field⟩

end Packed674.Wire

namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm6 Lvm6.V Lvm6.CompactB
set_option maxRecDepth 8000
set_option maxHeartbeats 450000

theorem LiveTranscript.opening {book : Log → Ledger} {L : Log} {vk c : Digest} {pi : Proof}
    (h : LiveTranscript book L vk c pi) :
    6400 ≤ pi.size ∧ ∃ (front : ByteArray) (u : Wire.Cursor) (last : NS), ∃ (initial : Digest × Array Sample), ∃ i target dot sizes eq t,
      Front.expand pi = some front ∧ Wire.Anchored L last.st ∧ FrozenRoot .first L initial.1 i ∧
      (∀ k : NS → OProg Bool, (k last).runLog L = some true →
        (driveN front [] Front.schedule (Front.startState u) k).runLog L = some true) ∧
      last.off = front.size ∧ last.buf.isEmpty = true ∧
      Front.frontClaim (hdrView P17B (Lvm6.Subfield32.Fast.hdrBytesB front)) front last.acc.reverse =
        some ((target,dot),[]) ∧
      Wire.Success L (Wire.opening target initial) {u with st := last.st,pending := last.buf}
        (sizes,eq) t ∧ (projectWith dot eq == eq.required) = true ∧
      ∃ d, let q := digestBytes last.st ++ ((last.buf ++ pi.extract 6344 6392) ++ pi.extract 6392 6400)
           Chain L q ∧ (q,d) ∈ L ∧ Wire.ticket d < Wire.fee 4 ∧ Wire.fieldOf d = eq.lambda.toE2 := by
  obtain ⟨front,_,st,u,initial,he,_,_,_,_,anchor,seeded,rest⟩ := h.front.start
  obtain ⟨i,frozen⟩ := frozen_seed seeded anchor h.clean (by change 0 + 72 ≤ queryCap; decide)
  obtain ⟨ha,hp,hk,_⟩ := Wire.seed_run seeded anchor
  obtain ⟨last,target,dot,sizes,eq,t,hl,hr,off,buf,claim,op,test⟩ := Front.after_seed rest
  obtain ⟨len,chain,d,hm,paid,field⟩ := Wire.opening_mix op (hl ha)
  change u.k = 6344 at hk
  change u.pi = pi at hp
  simp only [Wire.mixRequest,hk,hp] at len chain hm
  exact ⟨len,front,u,last,initial,i,target,dot,sizes,eq,t,he,hl ha,frozen,hr,off,buf,claim,op,test,
    d,chain,hm,paid,field⟩

end Packed674.Machine

end ScopePackedEntry

section ScopePackedExtPad



namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Nb Lvm6 Lvm6.CompactB Lvm6.X Lvm6.Balanced
open Lvm6.Tower32 Lvm6.Ring32 Lvm6.NodeB LeanVM.Parameters Polynomial
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8000
noncomputable section
open Basis Transfer

def lowCount (l : Fin 3) : Nat := if l = 2 then 0 else dim l
def highCount (l : Fin 3) : Nat := if l = 2 then 132 else 4
def supplied (l : Fin 3) := lowCount l + highCount l
def highBase (l : Fin 3) := 2^33+2^30+512*l.val

def highLayout (l : Fin 3) : Layout :=
  ⟨highBase l,lowBase+2*lowCount l,1,1,2*highCount l,false⟩

theorem highFits (l : Fin 3) : Fits (highLayout l) := by
  constructor <;> fin_cases l <;> decide

-- Adaptation of #901's padded additive-basis transform. Two trailing
-- coefficients of the widest degree bound are identically zero.
def padInput (l : Fin 3) : XIR :=
  Zero.clearTarget (lowBase+2*supplied l) (2*(2^stages l-supplied l))

theorem padInput_static (l : Fin 3) :
    WF (padInput l) ∧ NoLoopT (padInput l) ∧ hasOut (padInput l) = false ∧
    sizeIR (padInput l) = 24 ∧ (∀ t, cost (padInput l) t = 14+18*(2^stages l-supplied l)) ∧
    ∀ z, 35 < z → ¬ Writes (padInput l) z := by
  have hb : 2*(2^stages l-supplied l) < 2^64 := by fin_cases l <;> decide
  simpa only [padInput,← Nat.mul_assoc] using Zero.clearTarget_static (lowBase+2*supplied l) _ hb

theorem padInput_sem (l : Fin 3) (I : Array Word) (s : St) (hs : Inv s.M)
    (hz : XB.mem6B ≤ s.M.size) (a : Nat → E2)
    (h : ∀ i < supplied l, rdE2 s.M (lowBase+2*i) = a i) :
    let t := semXIR I (padInput l) s
    Inv t.M ∧ (∀ i < 2^stages l, rdE2 t.M (lowBase+2*i) = pad (supplied l) a i) ∧
    (∀ z, regs ≤ z → (z < lowBase ∨ lowBase+2*2^stages l ≤ z) → rd t.M z = rd s.M z) ∧
    rd t.M 209 = rd s.M 209 := by
  have hl : regs ≤ lowBase := by decide
  have hb : lowBase+2*2^stages l ≤ XB.mem6B := by fin_cases l <;> decide
  have ht : supplied l ≤ 2^stages l := by fin_cases l <;> decide
  have he := Zero.clearTarget_words (lowBase+2*supplied l) (2*(2^stages l-supplied l))
    (by omega) (by omega) I s hs hz
  have hr : 209 < regs := by decide
  refine ⟨he.inv,?_,fun z hz' ho => he.keep z (by omega) (by omega),
    he.keep 209 (by decide) (.inl (by omega))⟩
  intro i hi
  unfold pad
  split
  · rename_i hlt
    exact (rdE2_of_frame (he.keep _ (by omega) (.inl (by omega)))
      (he.keep _ (by omega) (.inl (by omega)))).trans (h i hlt)
  · rename_i hge
    have zero (k : Nat) (hk : k < 2) :
        rd (semXIR I (padInput l) s).M (lowBase+2*i+k) = 0 := by
      rw [show lowBase+2*i+k = lowBase+2*supplied l+(2*(i-supplied l)+k) by omega]
      exact he.written _ (by omega)
    unfold Lvm6.X.rdE2 Lvm.X.rdK
    rw [zero 1 (by decide),show rd (semXIR I (padInput l) s).M (lowBase+2*i) = 0
      from zero 0 (by decide)]
    rfl

end
end Packed674.Machine

end ScopePackedExtPad

section ScopePackedExtLow



namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Nb Lvm6 Lvm6.CompactB Lvm6.X Lvm6.Balanced
open Lvm6.Tower32 Lvm6.Ring32 Lvm6.NodeB LeanVM.Parameters Polynomial
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8000
noncomputable section
open Transfer

def lowColumn (l : Fin 3) (i : Nat) : Layout :=
  ⟨Basis.slot l i,Basis.lowBase+i,1,32,Basis.dim l,false⟩

theorem low_valid (l : Fin 3) : Valid (lowColumn l) 32 (Basis.dim l) := by
  have bound : Basis.dim l ≤ 32768 := by fin_cases l <;> decide
  have lo (i : Nat) : Basis.lowBase+32+32*32768 ≤ Basis.slot l i := by
    exact (show Basis.lowBase+32+32*32768 ≤ Basis.slot l 0 by fin_cases l <;> decide).trans
      (Basis.slot_mono l (Nat.zero_le _))
  constructor
  · intro i hi
    refine ⟨Nat.le_trans (by decide : regs ≤ Basis.lowBase) (Nat.le_add_right _ _),
      by change 0 < 32; decide,?_,?_⟩
    · simp only [Transfer.address,lowColumn]; have := lo i; omega
    · simp only [origin,lowColumn,one_mul,← Basis.slot_step]
      exact lt_of_le_of_lt (Basis.slot_mono l (show i+1 ≤ 32 from hi))
        (Basis.limits l).2.2.2.2.2.2
  · intros; rfl
  · intro i hi j hj k hk m hm
    simp only [origin,Transfer.address,lowColumn,one_mul]
    have := lo k; omega
  · intro i hi j hj k hk m hm
    simp only [Transfer.address,lowColumn]
    omega

def lower (l : Fin 3) : XIR := .seq (normalization l) (many (lowColumn l) 32)

theorem lower_static (l : Fin 3) (t : Nat) :
    WF (lower l) ∧ NoLoopT (lower l) ∧ hasOut (lower l) = false ∧
    sizeIR (lower l) ≤ 70692 ∧ cost (lower l) t ≤ 832000000000 := by
  obtain ⟨a,b,c,d,e⟩ := normalization_static l t
  obtain ⟨u,v,w,x,y⟩ := many_static (low_valid l) (by fin_cases l <;> decide) t 32 le_rfl
  have bd : 57176+32*(Basis.conversionCost l+1)+(2+(33+32*Basis.dim l)*32)
      ≤ 832000000000 := by fin_cases l <;> decide
  refine ⟨⟨a,u⟩,⟨b,v⟩,?_,?_,?_⟩
  · simp [lower,hasOut,c,w]
  · rw [lower,sizeIR]; omega
  · rw [lower,cost]; omega

attribute [local irreducible] normalization many
theorem lower_sem (l : Fin 3) (T : Tup E2 4) (I : Array Word) (s : St)
    (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (hd : DegLE (Recovery.degree l) T) (atMem : DecodedAt l T s.M) :
    let t := semXIR I (lower l) s
    X.Inv t.M ∧ (∀ i < 16*Basis.dim l,
      rdE2 t.M (Basis.lowBase+2*i) = interleaved l T i) ∧
    ∀ z, regs ≤ z → (z < Basis.lowBase ∨ Basis.slot l 32 ≤ z) → rd t.M z = rd s.M z := by
  let a := semXIR I (normalization l) s
  obtain ⟨ha,data,fr⟩ := normalization_sem l T I s hs hz hd atMem
  have size : XB.mem6B ≤ a.M.size := by unfold a; rw [size_sem]; exact hz
  obtain ⟨hb,out,keep⟩ := many_sem (low_valid l) I a ha size 32 le_rfl
  rw [lower,semXIR_seq]
  refine ⟨hb,?_,?_⟩
  · intro i hi
    have read (k : Nat) (hk : k < 2) :
        rdK (semXIR I (many (lowColumn l) 32) a).M (Basis.lowBase+2*i+k) =
          gridValue l (decoded l T) (2*(i%16)+k) (i/16) := by
      have lui : 2*(i%16)+k < 32 := by omega
      have hu : i/16 < Basis.dim l := by omega
      have eq := out _ lui _ hu
      simp only [Transfer.address,lowColumn,value,origin,one_mul,Bool.false_eq_true,ite_false] at eq
      rw [show Basis.lowBase+(2*(i%16)+k)+32*(i/16) = Basis.lowBase+2*i+k by omega] at eq
      rw [← data _ lui _ hu]
      unfold rdK
      rw [eq]
    exact congrArg₂ (fun x y : K => (⟨x,y⟩ : E2)) (read 0 (by decide)) (read 1 (by decide))
  · intro z hr ho
    have lim : Basis.lowBase+32+32*Basis.dim l ≤ Basis.tableBase := by fin_cases l <;> decide
    have le : Basis.tableBase ≤ Basis.slot l 32 := by fin_cases l <;> decide
    refine (keep z hr ?_).trans (fr z hr (by omega))
    intro i hi j hj
    simp only [Transfer.address,lowColumn]
    omega

end
end Packed674.Machine

end ScopePackedExtLow

section ScopePackedExtOutput



namespace Packed674.Front
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.V Lvm6.CompactB Lvm6.Subfield32.Fast
open Lvm6.Whir LeanVM.Protocol.Whir Lvm6.Balanced Machine LeanVM.Protocol.Whir.AffineCombiner
set_option maxRecDepth 7000
set_option maxHeartbeats 460000

theorem output_header {c : Digest} {pi front : Proof} {L : Log}
    (h : expand pi = some front) :
    OutputHeader (crTape c pi L) (hdrView P17B (hdrBytesB front)) := by
  obtain ⟨len,b,eq⟩ := expand_prefix h
  have large : 2000 ≤ pi.size := le_trans (by decide : 2000 ≤ packedSize) len
  let tag := pushU64LE (pushU64LE (ByteArray.mk Cert.magicB.toArray) 1) 131072
  have sz : tag.size = 24 := by decide
  have tail : (pi.extract 8 824).size = 816 := by rw [ByteArray.size_extract]; omega
  change front = tag ++ pi.extract 8 824 ++ b at eq
  have hs : (tag ++ pi.extract 8 824).size = 840 := by rw [ByteArray.size_append,sz,tail]
  refine header_tape large (by rw [ByteArray.size_data,expand_size h]; decide) ?_ ?_ (hdrBytesB_eq front)
  · rw [eq,ByteArray.extract_append_left_exact _ _ _ _ (by omega),
      ByteArray.extract_append_left_exact _ _ _ _ sz.ge]
    decide
  · rw [eq,ByteArray.extract_append_left_exact _ _ _ _ hs.ge,
      ByteArray.extract_append_right_exact _ _ _ _ sz.le,sz]
    exact (show (pi.extract 8 824).extract 0 816 = _ by
      conv => lhs; arg 3; rw [← tail]
      exact ByteArray.extract_zero_size).symm

theorem output_witness {c : Digest} {pi front : Proof} {L : Log}
    (h : expand pi = some front) (s : Lvm.X.St) (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (empty : s.o = #[]) (T : Tup LeanVM.Parameters.E2 4)
    (hd : DegLE (Recovery.degree 0) T) (atMem : DecodedAt 0 T s.M) :
    decodeWit (semXIR (crTape c pi L) Machine.finish s).o.toList =
      some (NodeB.witOfB (hdrView P17B (hdrBytesB front)) (stackOf (stackPacked T))) :=
  finish_sem _ s hs hz empty _ (output_header h) _ T hd atMem (children_of_packed T)

end Packed674.Front

end ScopePackedExtOutput

section ScopePackedStages


namespace Packed674.Wire
open RecursionFast Lvm Packed674.Machine
local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind

set_option maxRecDepth 8000
set_option maxHeartbeats 550000

abbrev State := (Digest × Array Sample) × FE2 × Array Nat × Array FE2 × Array Term × Array FE2

def stage (l : Layer) (s : State) : Read (ForInStep State) := do
  let mut next := s.1
  let mut t := s.2.1
  let mut sizes := s.2.2.1
  let mut alphas := s.2.2.2.1
  let mut terms := s.2.2.2.2.1
  let mut poly := s.2.2.2.2.2
  let (root,samples) := next
  let (cs,ss,y) ← folds l samples t
  t := y
  alphas := alphas ++ cs.map Prod.fst
  let high ← takeBytes (if l == .last then 2112 else 64)
  if l == .last then
    poly := Array.ofFn fun i : Fin 132 => readE high (16*i.val)
    guard (ss.all (fun s => terminalCheck s poly))
  else
    next ← seed (if l == .first then .middle else .last)
  let (bytes,rows) ← authenticate l root cs poly
  sizes := sizes.push bytes
  if l != .last then
    let r ← group (9+l.draws)
    let mut power := r
    let tail := Array.ofFn fun i : Fin 4 => readE high (16*i.val)
    for s in ss ++ rows do
      let bits := if l == .first then 15 else 11
      t := t + power * (s.target + overflow (factors s.z) bits tail)
      terms := terms.push ⟨s.z,power,bits-7⟩
      power := power * r
  return .yield (next,t,sizes,alphas,terms,poly)

variable {L : Log} {c t : Cursor}

theorem stage_yields {l : Layer} {s : State} {out : ForInStep State}
    (h : Success L (stage l s) c out t) : ∃ v, out = .yield v := by
  rcases s with ⟨⟨root,samples⟩,target,sizes,alphas,terms,poly⟩
  unfold stage at h
  obtain ⟨⟨cs,ss,y⟩,u,fold,h⟩ := success_bind h
  obtain ⟨high,v,read,h⟩ := success_bind h
  dsimp only at h
  split at h <;> obtain ⟨_,_,_,h⟩ := success_bind h <;>
    obtain ⟨⟨bytes,rows⟩,_,_,h⟩ := success_bind h <;> dsimp only at h <;> split at h
  all_goals
    try
      obtain ⟨_,_,_,h⟩ := success_bind h
      obtain ⟨_,_,_,h⟩ := success_bind h
    exact ⟨_,(pure_ok h).1⟩

theorem stages {target : FE2} {initial : Digest × Array Sample} {sizes : Array Nat} {eq : Equation}
    (h : Success L (opening target initial) c (sizes,eq) t) :
    ∃ answers u v a b z i j k, Success L (takeBytes 48) c answers u ∧
      Success L (group 4) u eq.lambda v ∧
      Success L (stage .first (initial,initialTarget target
        (Array.ofFn fun i : Fin 3 => readE answers (16*i.val)) eq.lambda,#[],#[],#[],#[])) v (.yield a) i ∧
      Success L (stage .middle a) i (.yield b) j ∧
      Success L (stage .last b) j (.yield z) k ∧
      sizes = z.2.2.1 ∧ eq.alphas = z.2.2.2.1 ∧ eq.poly = z.2.2.2.2.2.extract 0 128 ∧
      k.k = pathStart ∧ (k.path + 7) / 8 = k.pi.size := by
  unfold opening at h
  obtain ⟨answers,u,hu,h⟩ := success_bind h
  obtain ⟨mix,v,hv,h⟩ := success_bind h
  obtain ⟨endState,k,loop,h⟩ := success_bind h
  obtain ⟨last,w,get,h⟩ := success_bind h
  obtain ⟨_,_,guarded,h⟩ := success_bind h
  obtain ⟨_,_,_,ret⟩ := success_bind h
  change some (some k,k) = some (some last,w) at get
  cases get
  have stop : k.k = pathStart ∧ (k.path + 7) / 8 = k.pi.size := by
    by_contra hn
    simp only [guard,hn,ite_false] at guarded
    cases guarded
  change Success L (forIn [Layer.first,.middle,.last] (initial,initialTarget target
    (Array.ofFn fun i : Fin 3 => readE answers (16*i.val)) mix,#[],#[],#[],#[]) stage) v endState k at loop
  rw [List.forIn_cons] at loop
  obtain ⟨x,i,hi,loop⟩ := success_bind loop
  obtain ⟨a,rfl⟩ := stage_yields hi
  dsimp only at loop
  rw [List.forIn_cons] at loop
  obtain ⟨x,j,hj,loop⟩ := success_bind loop
  obtain ⟨b,rfl⟩ := stage_yields hj
  dsimp only at loop
  rw [List.forIn_cons] at loop
  obtain ⟨x,f,hf,loop⟩ := success_bind loop
  obtain ⟨z,rfl⟩ := stage_yields hf
  dsimp only at loop
  rw [List.forIn_nil] at loop
  obtain ⟨rfl,rfl⟩ := pure_ok loop
  have e := (pure_ok ret).1
  cases e
  exact ⟨answers,u,v,a,b,_,i,j,_,hu,hv,hi,hj,hf,rfl,rfl,rfl,stop⟩

end Packed674.Wire

end ScopePackedStages

section ScopePackedExtHigh


namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Nb Lvm6 Lvm6.CompactB Lvm6.X Lvm6.Balanced
open Lvm6.Tower32 Lvm6.Ring32 Lvm6.NodeB LeanVM.Parameters Polynomial
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8000
noncomputable section
open Basis Transfer

def messageInput (l : Fin 3) (lo hi : Nat → E2) (i : Nat) : E2 :=
  if i < lowCount l then lo i else hi (i-lowCount l)

def fullInput (l : Fin 3) (lo hi : Nat → E2) := pad (supplied l) (messageInput l lo hi)

def build (l : Fin 3) : XIR := .seq (copy (highLayout l)) (.seq (padInput l) (target l))

theorem build_static (l : Fin 3) (t : Nat) :
    WF (build l) ∧ NoLoopT (build l) ∧ hasOut (build l) = false ∧
    sizeIR (build l) ≤ 16730 ∧ cost (build l) t ≤ 870000000 := by
  obtain ⟨a,b,c,d,e,_⟩ := static (highLayout l) t (by fin_cases l <;> decide)
  obtain ⟨f,g,h,i,j,_⟩ := padInput_static l
  obtain ⟨k,m,n,o,p⟩ := target_static l
  have x : 48+24+(45+stages l*1038)+2 ≤ 16730 := by fin_cases l <;> decide
  have y : 32+32*(highLayout l).count+(14+18*(2^stages l-supplied l))+
      (17+stages l*(30+823*2^stages l)+26*RowFold.terms l)+2 ≤ 870000000 :=
    by fin_cases l <;> decide
  refine ⟨⟨a,f,k⟩,⟨b,g,m⟩,by simp [build,hasOut,c,h,n],?_,?_⟩
  · rw [build,sizeIR,sizeIR]; omega
  · have := p t; rw [build,cost,cost,j]; omega

theorem copyHigh_sem (l : Fin 3) (lo hi : Nat → E2) (I : Array Word) (s : St)
    (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (low : ∀ i < lowCount l, rdE2 s.M (lowBase+2*i) = lo i)
    (high : ∀ i < highCount l, rdE2 s.M (highBase l+2*i) = hi i) :
    let t := semXIR I (copy (highLayout l)) s
    X.Inv t.M ∧ (∀ i < supplied l, rdE2 t.M (lowBase+2*i) = messageInput l lo hi i) ∧
      ∀ z, regs ≤ z → (z < lowBase ∨ 2^33+2^23 ≤ z) → rd t.M z = rd s.M z := by
  obtain ⟨hu,out,fr⟩ := copy_sem _ (highFits l) I s hs hz
  simp only [highLayout,Transfer.address,value,origin,one_mul,Bool.false_eq_true,ite_false] at out fr
  have a : regs ≤ lowBase := by decide
  have b : lowBase+2*supplied l ≤ 2^33+2^23 := by fin_cases l <;> decide
  unfold supplied at b
  refine ⟨hu,?_,fun z hz' ho => fr z hz' (by intros; omega)⟩
  intro i hi'
  unfold supplied at hi'
  unfold messageInput
  split
  next h => exact (rdE2_of_frame (fr _ (by omega) (by intros; omega))
    (fr _ (by omega) (by intros; omega))).trans (low i h)
  next h =>
    rw [← high _ (by omega : i-lowCount l < highCount l)]
    have read (j : Nat) (hj : j < 2) := out (2*(i-lowCount l)+j) (by omega)
    have h0 := read 0 (by decide)
    have h1 := read 1 (by decide)
    rw [show lowBase+2*lowCount l+(2*(i-lowCount l)+0) = lowBase+2*i by omega] at h0
    rw [show lowBase+2*lowCount l+(2*(i-lowCount l)+1) = lowBase+2*i+1 by omega,
      ← Nat.add_assoc] at h1
    unfold Lvm6.X.rdE2 Lvm.X.rdK highLayout
    rw [h0,h1,Nat.add_zero]

def polynomial (l : Fin 3) (lo hi : Nat → E2) :=
  message (RowFold.terms l) (fullInput l lo hi)

theorem build_sem (l : Fin 3) (lo hi : Nat → E2) (I : Array Word) (s : St)
    (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (low : ∀ i < lowCount l, rdE2 s.M (lowBase+2*i) = lo i)
    (high : ∀ i < highCount l, rdE2 s.M (highBase l+2*i) = hi i) :
    let t := semXIR I (build l) s
    X.Inv t.M ∧ RowFold.Table l (polynomial l lo hi) t.M ∧
      ∀ z, regs ≤ z → (z < RowFold.coeffBase ∨ 2^33+2^23 ≤ z) → rd t.M z = rd s.M z := by
  let u := semXIR I (copy (highLayout l)) s
  let v := semXIR I (padInput l) u
  obtain ⟨hu,read,fr⟩ := copyHigh_sem l lo hi I s hs hz low high
  have su : XB.mem6B ≤ u.M.size := by unfold u; rw [size_sem]; exact hz
  have sv : XB.mem6B ≤ v.M.size := by unfold v; rw [size_sem]; exact su
  obtain ⟨hv,filled,hf,_⟩ := padInput_sem l I u hu su _ read
  have count : supplied l ≤ RowFold.terms l := by fin_cases l <;> decide
  have eq (i : Nat) : pad (RowFold.terms l) (fullInput l lo hi) i =
      pad (supplied l) (messageInput l lo hi) i := by
    unfold fullInput pad
    split
    · rfl
    · rw [ite_eq_right (by omega)]
  obtain ⟨ht,out,keep⟩ := target_sem l (fullInput l lo hi) I v hv sv
    (fun i h => (filled i h).trans (eq i).symm)
  rw [build,semXIR_seq,semXIR_seq]
  refine ⟨ht,out,?_⟩
  have h1 : RowFold.coeffBase ≤ lowBase := by decide
  have h2 : lowBase+2*2^stages l ≤ 2^33+2^23 := by fin_cases l <;> decide
  intro z hr ho
  exact (keep z hr ho).trans ((hf z hr (by omega)).trans (fr z hr (by omega)))

end
end Packed674.Machine

end ScopePackedExtHigh

section ScopePackedStep


namespace Packed674.Wire
open RecursionFast Lvm Packed674.Machine
local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind

set_option maxRecDepth 8000
set_option maxHeartbeats 470000

def combine (l : Layer) (high : ByteArray) (r : FE2) (s : Sample)
    (acc : FE2 × Array Term × FE2) : Read (ForInStep (FE2 × Array Term × FE2)) := do
  let bits := if l == .first then 15 else 11
  let tail := Array.ofFn fun i : Fin 4 => readE high (16*i.val)
  return .yield (acc.1 + acc.2.2 * (s.target + overflow (factors s.z) bits tail),
    acc.2.1.push ⟨s.z,acc.2.2,bits-7⟩,acc.2.2 * r)

variable {L : Log} {c t : Cursor} {s z : State}

theorem transition {l : Layer} (ne : l ≠ .last)
    (h : Success L (stage l s) c (.yield z) t) :
    ∃ cs ss y u high v w bytes rows a r b acc,
      Success L (folds l s.1.2 s.2.1) c (cs,ss,y) u ∧
      Success L (takeBytes 64) u high v ∧
      Success L (seed (if l == .first then .middle else .last)) v z.1 w ∧
      Success L (authenticate l s.1.1 cs s.2.2.2.2.2) w (bytes,rows) a ∧
      Success L (group (9+l.draws)) a r b ∧
      Success L (forIn (ss ++ rows) (y,s.2.2.2.2.1,r) (combine l high r)) b acc t ∧
      z.2 = (acc.1,s.2.2.1.push bytes,s.2.2.2.1 ++ cs.map Prod.fst,acc.2.1,s.2.2.2.2.2) := by
  rcases s with ⟨⟨root,samples⟩,target,sizes,alphas,terms,poly⟩
  unfold stage at h
  obtain ⟨⟨cs,ss,y⟩,u,fold,h⟩ := success_bind h
  obtain ⟨high,v,read,h⟩ := success_bind h
  have neq : (l == .last) = false := beq_eq_false_iff_ne.mpr ne
  simp only [neq,bne,Bool.not_false,Bool.false_eq_true,ite_false,ite_true] at read h
  obtain ⟨next,w,seeded,h⟩ := success_bind h
  obtain ⟨⟨bytes,rows⟩,a,auth,h⟩ := success_bind h
  obtain ⟨r,b,grouped,h⟩ := success_bind h
  obtain ⟨acc,f,loop,h⟩ := success_bind h
  obtain ⟨he,rfl⟩ := pure_ok h
  cases he
  exact ⟨cs,ss,y,u,high,v,w,bytes,rows,a,r,b,acc,fold,read,seeded,auth,grouped,loop,rfl⟩

theorem terminal (h : Success L (stage .last s) c (.yield z) t) :
    ∃ cs ss y u high v bytes rows,
      Success L (folds .last s.1.2 s.2.1) c (cs,ss,y) u ∧
      Success L (takeBytes 2112) u high v ∧
      z.2.2.2.2.2 = Array.ofFn (fun i : Fin 132 => readE high (16*i.val)) ∧
      (∀ a ∈ ss, terminalCheck a z.2.2.2.2.2 = true) ∧
      Success L (authenticate .last s.1.1 cs z.2.2.2.2.2) v (bytes,rows) t ∧
      z = (s.1,y,s.2.2.1.push bytes,s.2.2.2.1 ++ cs.map Prod.fst,s.2.2.2.2.1,z.2.2.2.2.2) := by
  rcases s with ⟨⟨root,samples⟩,target,sizes,alphas,terms,poly⟩
  unfold stage at h
  obtain ⟨⟨cs,ss,y⟩,u,fold,h⟩ := success_bind h
  obtain ⟨high,v,read,h⟩ := success_bind h
  simp only [beq_self_eq_true,bne,Bool.not_true,Bool.false_eq_true,ite_true,ite_false] at read h
  obtain ⟨_,q,hg,h⟩ := success_bind h
  obtain ⟨⟨bytes,rows⟩,a,auth,h⟩ := success_bind h
  obtain ⟨he,rfl⟩ := pure_ok h
  cases he
  unfold guard at hg
  split at hg
  next ok =>
    obtain ⟨_,rfl⟩ := pure_ok hg
    refine ⟨cs,ss,y,u,high,_,bytes,rows,fold,read,rfl,?_,auth,rfl⟩
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp hx
    exact Array.all_eq_true.mp ok i hi
  next => cases hg

end Packed674.Wire

end ScopePackedStep

section ScopePackedExtInput




namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.Balanced LeanVM.Parameters
set_option maxRecDepth 7000
set_option maxHeartbeats 450000

-- The two intermediate high tails and the terminal polynomial all start
-- at word boundaries because the variable paths are serialized last.
def highOffset : Fin 3 → Nat | 0 => 7216 | 1 => 12344 | 2 => 16448

def tapeRange (src dst n : Nat) :=
  (List.range n).map (fun i => (false,5+src+i,dst+i))

theorem tapeRange_sem (I : Array Word) (s : St) (hs : X.Inv s.M)
    (src dst n : Nat) (low : regs ≤ dst) (high : dst+n ≤ s.M.size)
    (address : dst+n ≤ 2^64) (source : 5+src+n ≤ 2^64) :
    let t := semXIR I (cpsIR (tapeRange src dst n)) s
    X.Inv t.M ∧ (∀ i < n, rd t.M (dst+i) = I.getD (5+src+i) 0) ∧
      ∀ z, regs ≤ z → (z < dst ∨ dst+n ≤ z) → rd t.M z = rd s.M z := by
  have ok : (tapeRange src dst n).all (cpOK dst (dst+n)) = true := by
    rw [List.all_eq_true]
    intro e he
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    rw [List.mem_range] at hi
    simp only [cpOK,Bool.and_eq_true,decide_eq_true_eq,Bool.not_false,Bool.true_or]
    exact ⟨⟨⟨⟨⟨low,by omega⟩,by omega⟩,address⟩,by omega⟩,trivial⟩
  have nd : ((tapeRange src dst n).map fun e => e.2.2).Nodup := by
    rw [tapeRange,List.map_map]
    exact List.nodup_range.map (fun _ _ h => Nat.add_left_cancel h)
  obtain ⟨out,frame,inv,_⟩ := cpsIR_sem I dst (dst+n) _ s hs high ok nd
  refine ⟨inv,fun i hi => out (false,5+src+i,dst+i) ?_,fun z hz h => frame z hz ?_⟩
  · exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
  · rw [tapeRange,List.map_map]
    intro mem
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
    rw [List.mem_range] at hi
    simp only [Function.comp_apply] at h
    omega

end Packed674.Machine

end ScopePackedExtInput

section ScopePackedRounds


namespace Packed674.Wire
open RecursionFast Lvm Packed674.Machine LeanVM.Parameters Finset
open scoped Classical
local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind

set_option maxRecDepth 8000
set_option maxHeartbeats 440000

abbrev RState := Array (FE2 × FE2) × Array Sample × FE2 × Std.Legacy.Range

def roundStep (price : Nat) (x : RState) : Read (ForInStep RState) := do
  let mut cs := x.1
  let mut ss := x.2.1
  let mut t := x.2.2.1
  match Std.Stream.next? x.2.2.2 with
  | none => return .done x
  | some (j,r) =>
    let v ← takeBytes ((10+j)*16)
    let a ← group price
    let d ← advance
    let b := readE ⟨d.toArray⟩ 0
    cs := cs.push (a,b)
    t := updateTarget t a b (Array.ofFn fun i : Fin 4 => readE v (16*i.val))
    ss := ss.mapIdx fun i s => s.step a b (readE v (64+16*i))
    if j < 3 then
      let fresh ← advance
      let s ← sample (readE ⟨fresh.toArray⟩ 0) (3-j)
      let y ← field
      ss := ss.push { s with target := y }
    return .yield (cs,ss,t,r)

def LoggedPair (L : Log) (price : Nat) (ab : FE2 × FE2) :=
  ∃ q a b, Chain L q ∧ (q,a) ∈ L ∧ (digestBytes a ++ ByteArray.empty,b) ∈ L ∧
    ticket a < fee price ∧ fieldOf a = ab.1.toE2 ∧ fieldOf b = ab.2.toE2

theorem LoggedPair.charge {L : Log} {price : Nat} {ab : FE2 × FE2}
    (h : LoggedPair L price ab) (bad : Finset (E2 × E2))
    (hit : (ab.1.toE2,ab.2.toE2) ∈ bad) :
    ∃ q a b, Chain L q ∧ (q,a) ∈ L ∧ (digestBytes a ++ ByteArray.empty,b) ∈ L ∧
      (a,b) ∈ pairCharge price bad := by
  obtain ⟨q,a,b,hq,ha,hb,paid,e,f⟩ := h
  exact ⟨q,a,b,hq,ha,hb,by simp [pairCharge,paid,e,f,hit]⟩

variable {L : Log} {c t : Cursor}

theorem round_run {price j : Nat} {s : RState} {out : ForInStep RState}
    (run : Success L (roundStep price s) c out t) (ha : Anchored L c.st)
    (range : s.2.2.2 = [j:4]) (small : j < 4) :
    ∃ z ab, out = .yield z ∧ z.2.2.2 = [j+1:4] ∧ z.1 = s.1.push ab ∧
      LoggedPair L price ab ∧ Anchored L t.st ∧ t.pi = c.pi ∧
      t.k = c.k + ((10+j)*16+8+(if j < 3 then 16 else 0)) ∧ (j = 3 → t.pending = .empty) := by
  have nxt : Std.Stream.next? s.2.2.2 = some (j,[j+1:4]) := by
    rw [range]
    interval_cases j <;> rfl
  unfold roundStep at run
  simp only [nxt] at run
  obtain ⟨v,u,hu,run⟩ := success_bind run
  obtain ⟨a,w,hw,run⟩ := success_bind run
  obtain ⟨d,r,hd,run⟩ := success_bind run
  obtain ⟨_,_,_,rfl⟩ := take_ok hu
  obtain ⟨_,hm,paid,eq,hp,hk,he⟩ := group_ok hw
  obtain ⟨mem,rfl⟩ := advance_ok hd
  rw [he] at mem
  have chain := ha.extend (c.pending ++ v ++ c.pi.extract (c.k+(10+j)*16) (c.k+(10+j)*16+8))
  have aw : Anchored L w.st := ⟨_,chain,hm⟩
  have ad : Anchored L d := ⟨_,aw.extend _,mem⟩
  have pair : LoggedPair L price (a,readE ⟨d.toArray⟩ 0) := ⟨_,_,_,chain,hm,mem,paid,eq,rfl⟩
  split at run
  next lt =>
    obtain ⟨f,b,hb,run⟩ := success_bind run
    obtain ⟨x,e,hx,run⟩ := success_bind run
    obtain ⟨y,p,hy,ret⟩ := success_bind run
    obtain ⟨rfl,rfl⟩ := pure_ok ret
    obtain ⟨ah,_,empty⟩ := advance_chain ad hb
    obtain ⟨ax,px,kx,_⟩ := sample_run hx ah empty
    rw [(advance_ok hb).2] at px kx
    unfold field at hy
    obtain ⟨_,_,read,ret⟩ := success_bind hy
    rw [(pure_ok ret).2,(take_ok read).2.2.2]
    refine ⟨_,_,rfl,rfl,rfl,pair,ax,px.trans hp,?_,by omega⟩
    dsimp at kx hk ⊢
    rw [kx,hk,ite_eq_left lt]; omega
  next ge =>
    obtain ⟨rfl,rfl⟩ := pure_ok run
    refine ⟨_,_,rfl,rfl,rfl,pair,ad,hp,?_,fun _ => rfl⟩
    dsimp at hk ⊢
    rw [hk,ite_eq_right ge]; omega

def priceAt (l : Layer) (j : Nat) := (prices l)[j]!

theorem price_list (l : Layer) :
    (prices l).toList = [priceAt l 0,priceAt l 1,priceAt l 2,priceAt l 3] := by
  cases l <;> decide

theorem folds_run {l : Layer} {cs : Array (FE2 × FE2)} {ss samples : Array Sample} {y target : FE2}
    (h : Success L (folds l samples target) c (cs,ss,y) t) (ha : Anchored L c.st) :
    Anchored L t.st ∧ t.pi = c.pi ∧ t.k = c.k+816 ∧ t.pending = .empty ∧ cs.size = 4 ∧
    ∀ j : Fin 4, LoggedPair L (priceAt l j.val) cs[j.val]! := by
  unfold folds at h
  obtain ⟨out,last,loop,ret⟩ := success_bind h
  change Success L (forIn (prices l) (#[],samples,target,[:4]) roundStep) c out last at loop
  rw [← Array.forIn_toList,price_list,List.forIn_cons] at loop
  obtain ⟨x₀,u,h₀,loop⟩ := success_bind loop
  obtain ⟨s₀,p₀,rfl,r₀,e₀,l₀,a₀,b₀,k₀,_⟩ := round_run h₀ ha (j := 0) rfl (by decide)
  dsimp only at loop
  rw [List.forIn_cons] at loop
  obtain ⟨x₁,v,h₁,loop⟩ := success_bind loop
  obtain ⟨s₁,p₁,rfl,r₁,e₁,l₁,a₁,b₁,k₁,_⟩ := round_run h₁ a₀ r₀ (by decide)
  dsimp only at loop
  rw [List.forIn_cons] at loop
  obtain ⟨x₂,w,h₂,loop⟩ := success_bind loop
  obtain ⟨s₂,p₂,rfl,r₂,e₂,l₂,a₂,b₂,k₂,_⟩ := round_run h₂ a₁ r₁ (by decide)
  dsimp only at loop
  rw [List.forIn_cons] at loop
  obtain ⟨x₃,f,h₃,loop⟩ := success_bind loop
  obtain ⟨s₃,p₃,rfl,_,e₃,l₃,a₃,b₃,k₃,empty⟩ := round_run h₃ a₂ r₂ (by decide)
  dsimp only at loop
  rw [List.forIn_nil] at loop
  have eq : cs = out.1 := congrArg Prod.fst (pure_ok ret).1
  rw [eq,(pure_ok ret).2,(pure_ok loop).1,(pure_ok loop).2,e₃,e₂,e₁,e₀]
  refine ⟨a₃,b₃.trans (b₂.trans (b₁.trans b₀)),?_,empty rfl,rfl,?_⟩
  · rw [k₃,k₂,k₁,k₀]; rfl
  · intro j
    fin_cases j
    · exact l₀
    · exact l₁
    · exact l₂
    · exact l₃

end Packed674.Wire

end ScopePackedRounds

section ScopePackedExtRead


namespace Packed674.Machine
open Lvm6.CompactB Lvm6.CombinedCert Lvm.Nb
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.Balanced LeanVM.Parameters
set_option maxRecDepth 7000
set_option maxHeartbeats 450000

def readHigh (l : Fin 3) : XIR :=
  cpsIR (tapeRange (highOffset l/8) (highBase l) (2*highCount l))

theorem readHigh_static (l : Fin 3) (t : Nat) :
    SafeStage (readHigh l) ∧ hasOut (readHigh l) = false ∧
    sizeIR (readHigh l) ≤ 5548 ∧ cost (readHigh l) t ≤ 5548 := by
  refine ⟨⟨wf_cpsIR _,fun _ _ _ s _ _ _ _ _ => boundsOk_of_noLoopT' (noLoopT_cpsIR _) s⟩,
    hasOut_cpsIR _,(sizeIR_cpsIR _).trans ?_,(cost_cpsIR t _).trans ?_⟩ <;>
    simp only [tapeRange,List.length_map,List.length_range] <;> fin_cases l <;> decide

theorem input_limb (c : Digest) (pi : Proof) (L : Log) (j : Nat) (hj : 8*j+8 ≤ pi.size) :
    (crTape c pi L).getD (5+j) 0 = toWord (Layer.little pi (8*j) 8) := by
  rw [crTape,getD_toArray,tape_getD_proof c pi L (by omega),← List.getD_eq_getElem _ 0,
    cr_pk_getD',Layer.row_le _ _ hj,DomainLog.le8 _ _ hj]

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

end Packed674.Machine

end ScopePackedExtRead

section ScopePackedAuthRun


namespace Packed674.Wire
open RecursionFast Lvm Packed674.Machine
local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind

set_option maxRecDepth 8000
set_option maxHeartbeats 440000
variable {L : Log} {c t : Cursor} {l : Layer} {cs : Array (FE2 × FE2)} {poly : Array FE2}
    {root : Digest} {size : Nat} {out : Array Sample}

theorem readRow_state {x : Nat} {row : ByteArray} (h : readRow l cs poly x c = some (row,t)) :
    t.st = c.st ∧ t.pi = c.pi := by
  cases l <;> simp [readRow,guard] at h <;> split at h <;> simp_all [Option.bind_eq_some_iff] <;> grind

theorem rows_state {start : Nat} {ps : List Nat} {live : Layer.Live} {rows : Array Sample}
    (e : (openRows l root cs poly start ps live rows c).runLog L = some (some (size,out),t)) :
    t.st = c.st ∧ t.pi = c.pi ∧ size = t.k-start := by
  induction ps generalizing live rows c with
  | nil =>
    rw [openRows] at e
    obtain ⟨res,_,hr⟩ := bind_inv e
    cases res with
    | none => cases hr
    | some k =>
      simp only [OProg.runLog,Option.some.injEq,Prod.mk.injEq] at hr
      rw [← hr.2,← hr.1.1]
      exact ⟨rfl,rfl,rfl⟩
  | cons p ps ih =>
    rw [openRows] at e
    split at e
    · obtain ⟨x,_,hr⟩ := bind_inv e
      split at hr
      · cases hr
      next row cur hrow =>
        obtain ⟨d,_,hs⟩ := Layer.query_inv hr
        split at hs
        · cases hs
        next =>
          obtain ⟨a,b,k⟩ := ih hs
          obtain ⟨f,g⟩ := readRow_state hrow
          exact ⟨a.trans f,b.trans g,k⟩
    · cases e

theorem auth_run (h : Success L (authenticate l root cs poly) c (size,out) t)
    (a : Anchored L c.st) :
    Anchored L t.st ∧ t.pi = c.pi ∧ size = t.k-(c.k+8) ∧
    ∃ d ps u, (digestBytes c.st ++ c.pending,d) ∈ L ∧
      (l.draw d (c.pi.extract c.k (c.k+8))).runLog L = some (some (ps,t.st)) ∧
      ps.length = l.draws ∧ Evidence l root L cs poly ps u #[] out := by
  unfold authenticate at h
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
      have hl : ps.length = l.draws := by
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
      obtain ⟨e,pi,len⟩ := rows_state h
      rw [e]
      exact ⟨draw_chain ⟨_,a.extend _,mem⟩ draw,pi,len,d,ps,_,mem,draw,hl,(openRows_valid h).2⟩

  · cases guarded
end Packed674.Wire

end ScopePackedAuthRun

section ScopePackedBEEPPath





namespace Packed674.BEEP
open RecursionFast Lvm Lvm6 Lvm6.Balanced Adaptive Adaptive.DensePruning
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir LeanVM.Parameters Finset
open Machine ProbePath
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

def cuts : Fin 3 → Fin 4 → Nat
  | 0 => ![40837,40583,40331,40079]
  | 1 => ![1799,1894,1994,2099]
  | 2 => ![16,23,32,46]

def path (k : Fin 3) : ProbePath 3 6 :=
  .step 1 (cuts k 0) (Wire.seedPrice (tree k))
    (.step 1 (cuts k 1) (Wire.seedPrice (tree k))
      (.step 1 (cuts k 2) (Wire.seedPrice (tree k)) (.last (cuts k 3))))

theorem path_valid (k : Fin 3) : valid (path k) := by
  fin_cases k <;> simp [path,valid,cuts,tree,Wire.seedPrice]

theorem prices (k : Fin 3) (i : Fin 4) :
    Wire.priceAt (tree k) i.val =
      cuts k i + 2 + (if i.val < 3 then Wire.seedPrice (tree k) else 0) := by
  fin_cases k <;> fin_cases i <;> decide

theorem path_mass (k : Fin 3) :
    mass (Recovery.degree k) (2^listBits k) (path k) ≤ ProbePath.reserve (Wire.seedPrice (tree k)) := by
  fin_cases k <;>
    norm_num [mass,path,cuts,tree,Wire.seedPrice,Recovery.degree,listBits,
      seedRate,tripleCount,tripleFloor,ProbePath.reserve,ProbePath.cutoff,card_E2] <;>
    rw [div_le_div_iff₀ (by positivity) (by positivity)] <;> norm_num

variable {k : Fin 3} (x : Position k → Word)

theorem dimensions (hr : ¬ Repeats 16 x) :
    Recovery.degree k + 3 ≤ (univ.image x).card ∧
    (univ.image x).card * (univ.image x).card ≤ 2 * Fintype.card E2 := by
  have large := agreement_allowance x hr univ
  have small : (univ \ redundant x).card ≤ (univ.image x).card := by
    rw [← card_image_of_injOn (f := x) (s := univ \ redundant x)
      (fun i hi j hj => representative_inj x (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).2)]
    exact card_le_card (image_mono x (subset_univ _))
  have base : Recovery.degree k + 3 + 15 ≤ domainSize k := by fin_cases k <;> decide
  rw [card_univ,Fintype.card_fin] at large
  refine ⟨by omega,?_⟩
  have sz : (univ.image x).card ≤ domainSize k :=
    card_image_le.trans (by rw [card_univ,Fintype.card_fin])
  exact (Nat.mul_le_mul sz sz).trans (by rw [card_E2]; fin_cases k <;> decide)

theorem path_lists (hm : ¬ MarkedFamily x) {m t : Nat} (p : ProbePath m t) (h : m ≤ 6)
    (Q : Wd E2 (univ.image x).card (m+1)) (A : Nat) (ha : agreement k ≤ A) :
    lists (Charts.domain x) (Recovery.degree k) (2^listBits k) p Q A := by
  have bound {r : Nat} (hr : r ≤ 6) (V : Wd E2 (univ.image x).card (r+1))
      (a : Nat) (hh : agreement k ≤ a) (t : ChallengePair) :
      (foldList (Charts.domain x) V a (Recovery.degree k) t).card ≤ 2^listBits k := by
    refine Charts.list_bound x hm hr (foldQ (Charts.domain x) t.1 t.2 V) _ ?_
    intro P hp
    obtain ⟨deg,count⟩ := (mem_tupleList _ _ _ _ _).mp hp
    exact ⟨deg,hh.trans count⟩
  induction p generalizing A with
  | last c => exact bound h Q A ha
  | step j c g tail ih => exact ⟨bound h Q A ha,fun _ => ih (by omega) _ _ (by omega)⟩

theorem seed_rate (hm : ¬ MarkedFamily x) (hr : ¬ Repeats 16 x)
    (Q : Wd E2 (univ.image x).card 4) (A : Nat) (ha : agreement k ≤ A) :
    density (bad (Charts.domain x) (Recovery.degree k) (path k) Q A) ≤
      ProbePath.reserve (Wire.seedPrice (tree k)) := by
  obtain ⟨big,size⟩ := dimensions x hr
  exact (path_bound _ _ _ _ big size (path_valid k) (path_lists x hm _ (by decide) Q A ha)).trans
    (path_mass k)

end
end Packed674.BEEP

end ScopePackedBEEPPath

section ScopePackedExtChainWire



namespace Packed674.Machine.Chain
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced Wire
local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 10000

variable {L : Log} {c t : Cursor} {v : Proof}

theorem sample_route {z : FE2} {bits : Nat} {s : Packed674.Sample}
    (h : Success L (sample z bits) c s t) (empty : c.pending = .empty) (o : Nat) :
    Route L v (List.replicate bits (o,0)) c.st t.st ∧ t.pi = c.pi ∧ t.k = c.k ∧ t.pending = .empty := by
  unfold sample at h
  obtain ⟨ws,u,loop,ret⟩ := success_bind h
  rw [(pure_ok ret).2]
  refine range_ok loop (fun i a => Route L v (List.replicate i (o,0)) c.st a.st ∧
    a.pi = c.pi ∧ a.k = c.k ∧ a.pending = .empty) ⟨Route.empty,rfl,rfl,empty⟩ ?_
  intro i _ _ a b y ha run
  obtain ⟨d,w,hd,ret⟩ := success_bind run
  obtain ⟨rfl,rfl⟩ := pure_ok ret
  obtain ⟨mem,rfl⟩ := advance_ok hd
  rw [ha.2.2.2,ByteArray.append_empty] at mem
  rw [List.replicate_add]
  exact ⟨⟨_,rfl⟩,ha.1.append (Route.blank o mem),ha.2.1,ha.2.2.1,rfl⟩

theorem seed_route {l : Layer} {initial : Digest × Array Packed674.Sample}
    (h : Success L (Wire.seed l) c initial t) (o n : Nat)
    (q : Wire.seedQuery c = digestBytes c.st ++ piece v (o,n)) :
    Route L v (draws o n 29) c.st t.st ∧ t.pi = c.pi ∧ t.k = c.k+136 ∧
    t.pending = c.pi.extract (c.k+40) (c.k+136) := by
  unfold Wire.seed at h
  obtain ⟨cap,u,hcap,h⟩ := success_bind h
  obtain ⟨z,a,hz,h⟩ := success_bind h
  obtain ⟨s,w,hs,h⟩ := success_bind h
  obtain ⟨ss,r,loop,h⟩ := success_bind h
  obtain ⟨out,last,fields,ret⟩ := success_bind h
  rw [(pure_ok ret).2]
  obtain ⟨_,rfl,_,rfl⟩ := take_ok hcap
  obtain ⟨_,hm,_,_,hp,hk,he⟩ := group_ok hz
  have mem : (Wire.seedQuery c,a.st) ∈ L := by simpa only [Wire.seedQuery,Nat.add_assoc] using hm
  rw [q] at mem
  obtain ⟨hw,pw,kw,ew⟩ := sample_route (v := v) hs he (o+n)
  have initialFact : Route L v (List.replicate 29 (o+n,0)) a.st r.st ∧
      r.pi = c.pi ∧ r.k = c.k+40 ∧ r.pending = .empty := by
    refine range_ok loop (fun i b => Route L v (List.replicate (4+5*i) (o+n,0)) a.st b.st ∧
      b.pi = c.pi ∧ b.k = c.k+40 ∧ b.pending = .empty) ⟨hw,pw.trans hp,kw.trans hk,ew⟩ ?_
    intro i _ _ b e y hb run
    obtain ⟨d,p,hd,run⟩ := success_bind run
    obtain ⟨z,q,hq,ret⟩ := success_bind run
    obtain ⟨rfl,rfl⟩ := pure_ok ret
    obtain ⟨m,rfl⟩ := advance_ok hd
    rw [hb.2.2.2,ByteArray.append_empty] at m
    obtain ⟨hq,pq,kq,eq⟩ := sample_route (v := v) hq rfl (o+n)
    rw [show 4+5*(i+1) = (4+5*i)+5 by omega,List.replicate_add]
    exact ⟨⟨_,rfl⟩,hb.1.append ((Route.blank (o+n) m).append hq),
      pq.trans hb.2.1,kq.trans hb.2.2.1,eq⟩
  refine range_ok fields (fun i b => Route L v (draws o n 29) c.st b.st ∧ b.pi = c.pi ∧
      b.k = c.k+(40+i*16) ∧ b.pending = c.pi.extract (c.k+40) (c.k+(40+i*16)))
    ⟨Route.cons mem initialFact.1,initialFact.2.1,initialFact.2.2.1,by simp [initialFact.2.2.2]⟩ ?_
  intro i _ _ b e y hb run
  obtain ⟨f,p,hf,ret⟩ := success_bind run
  obtain ⟨rfl,rfl⟩ := pure_ok ret
  unfold field at hf
  obtain ⟨bytes,q,hq,ret⟩ := success_bind hf
  rw [(pure_ok ret).2,(take_ok hq).2.2.2]
  refine ⟨⟨_,rfl⟩,hb.1,hb.2.1,?_,?_⟩
  · dsimp; rw [hb.2.2.1]; omega
  · dsimp
    rw [(take_ok hq).2.1,hb.2.2.2,hb.2.1,hb.2.2.1,ByteArray.extract_append_extract,
      Nat.min_eq_left (by omega),Nat.max_eq_right (by omega)]
    congr 1; omega

end Packed674.Machine.Chain

end ScopePackedExtChainWire

section ScopePackedTrace


namespace Packed674.Wire
open RecursionFast Lvm Lvm.FS Packed674.Machine
local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind

set_option maxRecDepth 8000
set_option maxHeartbeats 440000
variable {L : Log} {c t : Cursor} {l : Layer} {s z : State}

theorem combine_state {xs : Array Sample} {high : ByteArray} {r : FE2} {init out}
    (h : Success L (forIn xs init (combine l high r)) c out t) : t = c := by
  rw [← Array.forIn_toList] at h
  generalize xs.toList = ys at h
  induction ys generalizing c init with
  | nil => rw [List.forIn_nil] at h; exact (pure_ok h).2
  | cons a ys ih =>
    rw [List.forIn_cons] at h
    obtain ⟨step,u,hu,h⟩ := success_bind h
    unfold combine at hu
    obtain ⟨rfl,rfl⟩ := pure_ok hu
    exact ih h

structure Checked (L : Log) (l : Layer) (root : Digest) (cs : Array (FE2 × FE2))
    (poly : Array FE2) : Prop where
  four : cs.size = 4
  prices : ∀ j : Fin 4, LoggedPair L (priceAt l j.val) cs[j.val]!
  samples : ∃ d nonce ps last u rows, Anchored L d ∧
    (l.draw d nonce).runLog L = some (some (ps,last)) ∧ ps.length = l.draws ∧
    Evidence l root L cs poly ps u #[] rows

theorem transition_run (ne : l ≠ .last) (h : Success L (stage l s) c (.yield z) t)
    (a : Anchored L c.st) (hb : ¬ FullBad L) :
    Anchored L t.st ∧ t.pi = c.pi ∧ z.2.2.2.2.2 = s.2.2.2.2.2 ∧
    (∃ i, FrozenRoot (if l == .first then .middle else .last) L z.1.1 i) ∧
    ∃ cs : Array (FE2 × FE2), z.2.2.2.1 = s.2.2.2.1 ++ cs.map Prod.fst ∧ Checked L l s.1.1 cs s.2.2.2.2.2 := by
  obtain ⟨cs,ss,y,u,high,v,w,bytes,rows,p,r,b,acc,fold,read,seeded,auth,g,loop,eq⟩ :=
    transition ne h
  obtain ⟨au,pu,_,eu,four,pairs⟩ := folds_run fold a
  obtain ⟨_,_,sz,rfl⟩ := take_ok read
  obtain ⟨i,frozen⟩ := frozen_seed seeded au hb (by rw [ByteArray.size_append,eu,sz]; decide)
  obtain ⟨aw,pw,_⟩ := seed_run seeded au
  obtain ⟨ap,pp,_,d,ps,f,mem,draw,hl,ev⟩ := auth_run auth aw
  obtain ⟨_,hm,_,_,pb,_⟩ := group_ok g
  rw [combine_state loop]
  refine ⟨⟨_,ap.extend _,hm⟩,pb.trans (pp.trans (pw.trans pu)),?_,⟨i,frozen⟩,cs,?_,four,pairs,
    d,_,ps,_,f,rows,⟨_,aw.extend _,mem⟩,draw,hl,ev⟩ <;> rw [eq]

theorem terminal_run (h : Success L (stage .last s) c (.yield z) t) (a : Anchored L c.st) :
    Anchored L t.st ∧ t.pi = c.pi ∧ z.2.2.2.2.2.size = 132 ∧
    ∃ cs : Array (FE2 × FE2), z.2.2.2.1 = s.2.2.2.1 ++ cs.map Prod.fst ∧ Checked L .last s.1.1 cs z.2.2.2.2.2 := by
  obtain ⟨cs,ss,y,u,high,v,bytes,rows,fold,read,poly,_,auth,eq⟩ := terminal h
  obtain ⟨au,pu,_,_,four,pairs⟩ := folds_run fold a
  obtain ⟨_,_,_,rfl⟩ := take_ok read
  obtain ⟨at',pt,_,d,ps,f,mem,draw,hl,ev⟩ := auth_run auth au
  refine ⟨at',pt.trans pu,by rw [poly,Array.size_ofFn],cs,?_,four,pairs,
    d,_,ps,_,f,rows,⟨_,au.extend _,mem⟩,draw,hl,ev⟩
  exact congrArg (fun x : State => x.2.2.2.1) eq

end Packed674.Wire

end ScopePackedTrace

section ScopePackedOffsets


namespace Packed674.Wire
open RecursionFast Lvm Packed674.Machine
local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind

set_option maxRecDepth 8000
set_option maxHeartbeats 440000
variable {L : Log} {c t : Cursor} {l : Layer} {cs : Array (FE2 × FE2)} {poly : Array FE2}
    {root : Digest} {size : Nat} {out : Array Sample}

def rowBytes (l : Layer) := if l == .last then 240 else 256

theorem readRow_offsets {x : Nat} {row : ByteArray} (h : readRow l cs poly x c = some (row,t)) :
    t.k = c.k + rowBytes l ∧ t.k ≤ c.pi.size ∧
      t.pending = if l == .last then c.pending else c.pending ++ c.pi.extract c.k t.k := by
  cases l <;> simp [readRow,guard,rowBytes] at h ⊢ <;> split at h <;>
    simp_all [Option.bind_eq_some_iff] <;> grind

theorem rows_offsets {start : Nat} {ps : List Nat} {live : Layer.Live} {rows : Array Sample}
    (e : (openRows l root cs poly start ps live rows c).runLog L = some (some (size,out),t))
    (le : start ≤ c.k)
    (buf : c.pending = if l == .last then ByteArray.empty else c.pi.extract start c.k) :
    (c.k ≤ c.pi.size → t.k ≤ c.pi.size) ∧ t.k = c.k + ps.length * rowBytes l ∧
      t.pending = if l == .last then ByteArray.empty else c.pi.extract start t.k := by
  induction ps generalizing live rows c with
  | nil =>
    rw [openRows] at e
    obtain ⟨res,_,hr⟩ := bind_inv e
    cases res with
    | none => cases hr
    | some k =>
      simp only [OProg.runLog,Option.some.injEq,Prod.mk.injEq] at hr
      rw [← hr.2]
      exact ⟨id,by simp,buf⟩
  | cons p ps ih =>
    rw [openRows] at e
    split at e
    · obtain ⟨x,_,hr⟩ := bind_inv e
      split at hr
      · cases hr
      next row cur hrow =>
        obtain ⟨d,_,hs⟩ := Layer.query_inv hr
        split at hs
        · cases hs
        next =>
          obtain ⟨hk,sz,pending⟩ := readRow_offsets hrow
          have step : c.k ≤ cur.k := by omega
          have pi := (readRow_state hrow).2
          have nextBuf : cur.pending = if l == .last then ByteArray.empty else
              cur.pi.extract start cur.k := by
            rw [pending,buf,pi]
            split
            · rfl
            · exact Lvm6.Inner4Ary.Node.extract_append_extract _ le step sz
          obtain ⟨bound,k,b⟩ := ih hs (le.trans step) nextBuf
          rw [pi] at b bound
          refine ⟨fun _ => bound sz,?_,b⟩
          rw [k,hk,List.length_cons,Nat.add_mul,one_mul]
          omega
    · cases e

theorem auth_bounds (h : Success L (authenticate l root cs poly) c (size,out) t) :
    t.k ≤ c.pi.size ∧ t.k = c.k+8+l.draws*rowBytes l ∧
      t.pending = if l == .last then ByteArray.empty else c.pi.extract (c.k+8) t.k := by
  unfold authenticate at h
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
  next fits =>
    obtain ⟨rfl,rfl⟩ := pure_ok guarded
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
      have hl : ps.length = l.draws := by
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
      have res := rows_offsets h le_rfl (by simp)
      rw [hl] at res
      exact ⟨res.1 fits,res.2⟩
  next => cases guarded

theorem auth_offsets (h : Success L (authenticate l root cs poly) c (size,out) t) :
    t.k = c.k+8+l.draws*rowBytes l ∧
      t.pending = if l == .last then ByteArray.empty else c.pi.extract (c.k+8) t.k :=
  (auth_bounds h).2

end Packed674.Wire

end ScopePackedOffsets

section ScopePackedBEEPWindows


namespace Packed674.BEEP
open RecursionFast Lvm Lvm6 Lvm6.Balanced Adaptive Adaptive.DensePruning
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir LeanVM.Parameters Finset
open Machine ProbePath
open scoped NNReal Classical
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 900000

def window {n : Nat} {α : Type} (proj : (Fin n → E2) → α) (bad : Finset α) :=
  univ.filter fun d => proj d ∈ bad

theorem window_card {n : Nat} {α β : Type} [Fintype α] [Fintype β] [Nonempty β]
    (proj : (Fin n → E2) → α) (bad : Finset α)
    (pad : (Fin n → E2) → β) (inj : Function.Injective (fun x => (proj x,pad x)))
    (size : Fintype.card α * Fintype.card β = Fintype.card (Fin n → E2))
    (price : Nat) (rate : density bad ≤ ProbePath.reserve price) :
    (window proj bad).card * 2^128 ≤ price * (2^128)^n := by
  have pos : 0 < Fintype.card α := Nat.pos_of_mul_pos_right
    (by rw [size]; exact Fintype.card_pos : 0 < Fintype.card α * Fintype.card β)
  rw [density,ProbePath.reserve,card_E2,div_le_div_iff₀ (by exact_mod_cast pos) (by positivity)] at rate
  have bound : bad.card * 2^128 ≤ price * Fintype.card α := by exact_mod_cast rate
  have h : (window proj bad).card ≤ (bad ×ˢ (univ : Finset β)).card :=
    card_le_card_of_injOn _ (fun x hx => mem_product.mpr ⟨(mem_filter.mp hx).2,mem_univ _⟩) inj.injOn
  rw [card_product,card_univ] at h
  rw [Fintype.card_fun,Fintype.card_fin,card_E2] at size
  refine (Nat.mul_le_mul_right _ h).trans ?_
  rw [Nat.mul_right_comm,← size,← mul_assoc]
  exact Nat.mul_le_mul_right _ bound

-- Packed field projections adapted from #901 BalancedProof4.
def combineFields {n : Nat} {α : Type} (proj : (Fin n → E2) → α)
    (x : Fin (n+2) → E2) : ChallengePair × α :=
  ((x 0,x 1),proj (Fin.tail (Fin.tail x)))

theorem pack_bound (m : Nat) {k : Nat} (i : Fin k) :
    i.val * (m+2) + (m+2) ≤ k * (m+2) := by
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ i.isLt

/-- Each squeeze block contains the evaluation point, one axis consumed
by this fold, then the remaining m axes. -/
def packProbes (m k : Nat) (d : Fin (k*(m+2)) → E2) : ProbeVector m k := fun i =>
  have bound := pack_bound m i
  (d ⟨i.val * (m+2),by omega⟩,fun h => d ⟨i.val * (m+2) + 2 + h.val,by omega⟩)

def packPadding (m k : Nat) (d : Fin (k*(m+2)) → E2) : Fin k → E2 := fun i =>
  d ⟨i.val * (m+2) + 1,by have := pack_bound m i; omega⟩

theorem pack_inj (m k : Nat) :
    Function.Injective (fun d => (packProbes m k d,packPadding m k d)) := by
  intro d e h
  obtain ⟨eq,pad⟩ := Prod.mk.inj h
  funext x
  let i : Fin k := ⟨x.val / (m+2),(Nat.div_lt_iff_lt_mul (by omega)).mpr x.isLt⟩
  have pos : i.val * (m+2) + x.val % (m+2) = x.val := by
    rw [Nat.add_comm,Nat.mul_comm i.val]
    exact Nat.mod_add_div _ _
  have lt := Nat.mod_lt x.val (show 0 < m+2 by omega)
  have bound := pack_bound m i
  by_cases zero : x.val % (m+2) = 0
  · have key : x = ⟨i.val * (m+2),by omega⟩ := Fin.ext (by change x.val = i.val * (m+2); omega)
    rw [key]
    exact congrArg Prod.fst (congrFun eq i)
  by_cases one : x.val % (m+2) = 1
  · have key : x = ⟨i.val * (m+2) + 1,by omega⟩ := Fin.ext (by change x.val = i.val * (m+2) + 1; omega)
    rw [key]
    exact congrFun pad i
  let j : Fin m := ⟨x.val % (m+2) - 2,by omega⟩
  have key : x = ⟨i.val * (m+2) + 2 + j.val,by omega⟩ := by
    apply Fin.ext
    change x.val = i.val * (m+2) + 2 + (x.val % (m+2) - 2)
    omega
  rw [key]
  exact congrFun (congrArg Prod.snd (congrFun eq i)) j

theorem pack_card (m k : Nat) :
    Fintype.card (Fin (k*(m+2)) → E2) =
      Fintype.card (ProbeVector m k) * Fintype.card (Fin k → E2) := by
  unfold ProbeVector
  rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    probe_card,← pow_mul,← pow_add]
  congr 1
  ring


theorem combined_card {n : Nat} {α β : Type} [Fintype α] [Fintype β] [Nonempty β]
    (proj : (Fin n → E2) → α) (bad : Finset (ChallengePair × α))
    (pad : (Fin n → E2) → β) (inj : Function.Injective (fun x => (proj x,pad x)))
    (size : Fintype.card α * Fintype.card β = Fintype.card (Fin n → E2))
    (price : Nat) (rate : density bad ≤ ProbePath.reserve price) :
    (window (combineFields proj) bad).card * 2^128 ≤ price * (2^128)^(n+2) := by
  refine window_card _ _ (fun x => pad (Fin.tail (Fin.tail x))) ?_ ?_ price rate
  · intro x y he
    obtain ⟨eq,hp⟩ := Prod.mk.inj he
    obtain ⟨head,tail⟩ := Prod.mk.inj eq
    have same : Fin.tail (Fin.tail x) = Fin.tail (Fin.tail y) := inj (Prod.ext tail hp)
    funext i
    cases i using Fin.cases with
    | zero => exact (Prod.mk.inj head).1
    | succ i =>
      cases i using Fin.cases with
      | zero => exact (Prod.mk.inj head).2
      | succ i => exact congrFun same i
  · rw [Fintype.card_prod,mul_assoc,size,Fintype.card_prod,Fintype.card_fun,
      Fintype.card_fin,Fintype.card_fun,Fintype.card_fin,pow_succ,pow_succ]
    ring


variable {k : Fin 3} (x : Position k → Word)

def seedWindow (Q : Wd E2 (univ.image x).card 4) (A : Nat) : Finset (Fin 30 → E2) :=
  window (packProbes 3 6) (bad (Charts.domain x) (Recovery.degree k) (path k) Q A)

theorem seed_card (hm : ¬ MarkedFamily x) (hr : ¬ Repeats 16 x)
    (Q : Wd E2 (univ.image x).card 4) (A : Nat) (ha : agreement k ≤ A) :
    (seedWindow x Q A).card * 2^128 ≤ Wire.seedPrice (tree k) * (2^128)^30 :=
  window_card _ _ _ (pack_inj 3 6) (pack_card 3 6).symm _ (seed_rate x hm hr Q A ha)

end
end Packed674.BEEP

end ScopePackedBEEPWindows
