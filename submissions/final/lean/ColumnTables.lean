import ColumnInputs
import ColumnTerminal
import SparseInstall
import UnifiedCertificate
import ColumnChain
section
section
namespace Packed674.Columns14.Input
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Nb Lvm6 Lvm6.CompactB Lvm6.X Lvm6.Balanced
open Lvm6.Tower32 Lvm6.Ring32 Lvm6.NodeB LeanVM.Parameters Polynomial
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Machine Basis Transfer
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8000
noncomputable section
def lowCount : Fin 3 → Nat | 0 => 24832 | 1 => 1552 | 2 => 0
def supplied (l : Fin 3) := lowCount l + highCount l
theorem lengths : supplied 0 = 24836 ∧ supplied 1 = 1556 ∧ supplied 2 = 101 := by decide
def highLayout (l : Fin 3) : Layout :=
  ⟨highBase l,lowBase+2*lowCount l,1,1,2*highCount l,false⟩
theorem highFits (l : Fin 3) : Fits (highLayout l) := by
  constructor <;> fin_cases l <;> decide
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
def messageInput (l : Fin 3) (lo hi : Nat → E2) (i : Nat) : E2 :=
  if i < lowCount l then lo i else hi (i-lowCount l)
def fullInput (l : Fin 3) (lo hi : Nat → E2) := pad (supplied l) (messageInput l lo hi)
def build (l : Fin 3) : XIR := .seq (copy (highLayout l)) (.seq (padInput l) (Machine.target l))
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
def rebuild : Fin 3 → XIR
  | 0 => .seq (lower 1) (build 0)
  | 1 => .seq (lower 2) (build 1)
  | 2 => build 2
theorem rebuild_static (l : Fin 3) (t : Nat) :
    SafeStage (rebuild l) ∧ hasOut (rebuild l) = false ∧
    sizeIR (rebuild l) ≤ 87423 ∧ cost (rebuild l) t ≤ 832870000001 := by
  have simple (p : XIR) (wf : WF p) (nl : NoLoopT p) : SafeStage p :=
    ⟨wf,fun _ _ _ s _ _ _ _ _ => boundsOk_of_noLoopT' nl s⟩
  have both (k j : Fin 3) : SafeStage (.seq (lower j) (build k)) ∧
      hasOut (.seq (lower j) (build k)) = false ∧ sizeIR (.seq (lower j) (build k)) ≤ 87423 ∧
      cost (.seq (lower j) (build k)) t ≤ 832870000001 := by
    obtain ⟨a,b,c,d,e⟩ := lower_static j t
    obtain ⟨f,g,h,i,o⟩ := build_static k t
    refine ⟨(simple _ a b).seq (simple _ f g),by simp [hasOut,c,h],?_,?_⟩
    · rw [sizeIR]; omega
    · rw [cost]; omega
  fin_cases l
  · exact both 0 1
  · exact both 1 2
  · obtain ⟨a,b,c,d,e⟩ := build_static 2 t
    exact ⟨simple _ a b,c,d.trans (by decide),e.trans (by decide)⟩
def stagedSetup (prepare : Fin 3 → XIR) (k : Fin 3) := XIR.seq (prepare k) (rebuild k)
end
end Packed674.Columns14.Input
end
section
namespace Packed674.Columns14.Input
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Machine RowFold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8000
theorem polynomial_eq (l : Fin 3) (lo hi : Nat → E2) :
    polynomial l lo hi = Basis.message (supplied l) (messageInput l lo hi) :=
  Basis.message_pad (by fin_cases l <;> decide) _
def shift (k : Fin 3) := if k = 0 then 8 else 4
theorem polynomial_early (k : Fin 3) (hk : k ≠ 2) (lo : Nat → E2) (p : Array FE2) :
    polynomial k lo (highE p) = full (shift k) lo p := by
  rw [polynomial_eq]
  have hl : lowCount k = 97*2^shift k := by fin_cases k <;> revert hk <;> decide
  have hh : highCount k = 4 := ite_eq_right hk
  simp only [supplied,hl,hh,full]
  apply congrArg (Basis.message _)
  funext i
  simp only [messageInput,splitInput,hl]
theorem polynomial_last (lo : Nat → E2) (p : Array FE2) :
    polynomial 2 lo (highE p) = BEEP.terminalPoly (terminalPad p 101) := by
  rw [polynomial_eq,terminal_eq]
  have h : messageInput 2 lo (highE p) = highE p := by
    funext i
    simp [messageInput,lowCount]
  rw [h]
  rfl
theorem build_tables (k : Fin 3) (lo hi : Nat → E2) (I : Array Word) (s : St)
    (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    {cs : Array (FE2 × FE2)} (ch : Challenges k cs s.M)
    (low : ∀ i < lowCount k, rdE2 s.M (Basis.lowBase+2*i) = lo i)
    (high : ∀ i < highCount k, rdE2 s.M (highBase k+2*i) = hi i) :
    let t := semXIR I (build k) s
    X.Inv t.M ∧ Tables k cs (polynomial k lo hi) t.M ∧
      ∀ z, regs ≤ z → (z < RowFold.coeffBase ∨ 2^33+2^23 ≤ z) → rd t.M z = rd s.M z := by
  obtain ⟨inv,tab,fr⟩ := build_sem k lo hi I s hs hz low high
  exact ⟨inv,⟨challenges_frame ch (fun i a b => fr i a (.inl b)),tab⟩,fr⟩
theorem rebuild_last (b : BEEP.Block) (p : Array FE2) (I : Array Word) (s : St)
    (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (ch : Challenges 2 b.challenges s.M)
    (high : ∀ i < highCount 2, rdE2 s.M (highBase 2+2*i) = highE p i) :
    let t := semXIR I (build 2) s
    X.Inv t.M ∧ Tables 2 b.challenges (BEEP.terminalPoly (terminalPad p 101)) t.M ∧
      ∀ z, regs ≤ z → (z < RowFold.coeffBase ∨ 2^33+2^23 ≤ z) → rd t.M z = rd s.M z := by
  have h := build_tables 2 (fun _ => 0) (highE p) I s hs hz ch
    (by intro i hi; exact False.elim (Nat.not_lt_zero i hi)) high
  rw [polynomial_last] at h
  exact h
theorem rebuild_after_lower (k l : Fin 3) (next : k.val+1 = l.val)
    (b : BEEP.Block) (p : Array FE2) (T : Tup E2 4) (I : Array Word) (s : St)
    (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (deg : DegLE (Recovery.degree l) T) (atMem : DecodedAt l T s.M)
    (ch : Challenges k b.challenges s.M)
    (high : ∀ i < highCount k, rdE2 s.M (highBase k+2*i) = highE p i) :
    let t := semXIR I (.seq (lower l) (build k)) s
    X.Inv t.M ∧ Tables k b.challenges (full (shift k) (interleaved l T) p) t.M ∧
      ∀ z, regs ≤ z → (z < RowFold.coeffBase ∨ 2^33+2^30 ≤ z) → rd t.M z = rd s.M z := by
  let a := semXIR I (lower l) s
  obtain ⟨inv,data,fr⟩ := lower_sem l T I s hs hz deg atMem
  have size : XB.mem6B ≤ a.M.size := by unfold a; rw [size_sem]; exact hz
  have coeff : RowFold.coeffBase ≤ Basis.lowBase := by decide
  have stop : Basis.slot l 32 ≤ 2^33+2^30 := by fin_cases l <;> decide
  have start : 2^33+2^30 ≤ highBase k := by unfold highBase; omega
  have ch' : Challenges k b.challenges a.M :=
    challenges_frame ch fun i h e => fr i h (.inl (e.trans_le coeff))
  have dim : lowCount k ≤ 16*Basis.dim l := by
    fin_cases k <;> fin_cases l <;> revert next <;> decide
  have high' : ∀ i < highCount k, rdE2 a.M (highBase k+2*i) = highE p i := by
    have reg : regs ≤ 2^33+2^30 := by decide
    intro i hi
    exact (rdE2_of_frame (fr _ (by omega) (.inr (by omega)))
      (fr _ (by omega) (.inr (by omega)))).trans (high i hi)
  obtain ⟨ok,tb,keep⟩ := build_tables k (interleaved l T) (highE p) I a inv size ch'
    (fun i hi => data i (hi.trans_le dim)) high'
  have hk : k ≠ 2 := by omega
  rw [polynomial_early k hk] at tb
  rw [semXIR_seq]
  refine ⟨ok,tb,fun z hr span => ?_⟩
  exact (keep z hr (by omega)).trans (fr z hr (by omega))
end
end Packed674.Columns14.Input
end
end
section
section
namespace Packed674.Columns14.Install
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Nb Lvm6 Lvm6.CompactB Lvm6.X Lvm6.Balanced
open Lvm6.Tower32 Lvm6.Ring32 Lvm6.NodeB LeanVM.Parameters Polynomial
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Machine Basis Machine.Transfer BEEP
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def dest (d : Nat) := (forward (1856+d)).getD 0
def present (d : Nat) := decide (SparsePages.rank ((1856+d)/8) < 169)
theorem bounds : ∀ d : Fin 128, lane (dest d.val) < 14 ∧ band (dest d.val) < 97 ∧
    tile (lane (dest d.val)) (band (dest d.val)) = dest d.val := by decide +kernel
def segment (i : Nat) : Layout :=
  let t := dest (i/4)
  ⟨Basis.slot 0 (2*lane t + i%4/2) + 256*band t,
   XB.tBA + i/4*1024 + i%4, 1, 4, 256, i%2 == 1 || !present (i/4)⟩
def install := many segment 512
theorem valid : Valid segment 512 256 := by
  constructor
  · intro i hi
    have h : lane (dest (i/4)) < 14 ∧ band (dest (i/4)) < 97 :=
      ⟨(bounds ⟨i/4,by omega⟩).1,(bounds ⟨i/4,by omega⟩).2.1⟩
    constructor <;> norm_num [segment,origin,Transfer.address,Basis.slot,Basis.dim,
      Basis.bits,Basis.buffer,XB.mem6B,XB.tBA,regs] <;> omega
  · intro i _; rfl
  · intro i _ j hj k _ l _
    norm_num [segment,Transfer.address,origin,Basis.slot,Basis.dim,Basis.bits,Basis.buffer,XB.tBA]
    omega
  · intro i hi j hj k hk l hl
    simp only [Transfer.address,segment]; omega
theorem install_static (t : Nat) :
    WF install ∧ NoLoopT install ∧ hasOut install = false ∧
      sizeIR install ≤ 25090 ∧ cost install t ≤ 4211202 :=
  many_static valid (by decide) t 512 le_rfl
noncomputable section
theorem expand_limb (z : Idx → E2) (i : Idx) (u : Fin 4) :
    expand z (layout (i,u)).val = limbs (z i) u := by
  rw [expand,dite_eq_left (layout (i,u)).isLt]
  simp [Packed674.decode]
theorem read_limb (T : Tup E2 4) (d j : Nat) (hd : d < 128) (hj : j < 256)
    (u : Fin 4) (p : present d = true) :
    recover (extend (extract T)) (1024*(1856+d)+4*j+u.val) =
      limbs (interleaved 0 T (16*(256*band (dest d)+j)+lane (dest d))) u := by
  obtain ⟨hl,hb,ht⟩ := bounds ⟨d,hd⟩
  dsimp only at hl hb ht
  let i : Idx := ⟨16*(256*band (dest d)+j)+lane (dest d),by omega⟩
  have a : i.val%16 = lane (dest d) := by unfold i; dsimp; omega
  have b : i.val/16 = 256*band (dest d)+j := by unfold i; dsimp; omega
  let w := 1024*(1856+d)+4*j+u.val
  have livew : live w := by
    unfold live
    rw [show w/8192 = (1856+d)/8 by unfold w; omega]
    exact of_decide_eq_true p
  have e : target w = (layout (i,u)).val := by
    change target w = addr (i.val%16) (i.val/16) u.val
    rw [target,a,b,addr,show w/1024 = 1856+d by unfold w; omega,
      show (256*band (dest d)+j)/256 = band (dest d) by omega,ht]
    change w%1024 + 1024*dest d = _
    unfold w; omega
  rw [recover,restore,ite_eq_left livew,e,expand_limb,extend,
      dite_eq_left (show i.val%16 < 14 ∧ i.val/16 < 24832 by omega),extract,interleaved_eq]
  rfl
theorem read_word (T : Tup E2 4) (d j b : Nat) (hd : d < 128) (hj : j < 256)
    (hb : b < 2) :
    unpackStack32 (recover (extend (extract T))) (512*(1856+d)+2*j+b) =
      if present d then gridValue 0 (decoded 0 T) (2*lane (dest d)+b) (256*band (dest d)+j)
      else 0 := by
  let a : Fin 4 := ⟨2*b,by omega⟩
  let c : Fin 4 := ⟨2*b+1,by omega⟩
  rw [unpackStack32,
    show 2*(512*(1856+d)+2*j+b) = 1024*(1856+d)+4*j+a.val by unfold a; dsimp; omega,
    show 1024*(1856+d)+4*j+a.val+1 = 1024*(1856+d)+4*j+c.val by rfl]
  split
  · rename_i h
    rw [read_limb T d j hd hj a h,read_limb T d j hd hj c h]
    have hl : lane (dest d) < 14 := (bounds ⟨d,hd⟩).1
    rw [interleaved,show (16*(256*band (dest d)+j)+lane (dest d))%16 = lane (dest d) by omega,
      show (16*(256*band (dest d)+j)+lane (dest d))/16 = 256*band (dest d)+j by omega]
    rcases (show b=0 ∨ b=1 by omega) with hb|hb <;> subst b <;>
      exact (eq_lo32K_add_hi32K _).symm
  · rename_i h
    have zero (u : Fin 4) : ¬live (1024*(1856+d)+4*j+u.val) := by
      unfold live
      rw [show (1024*(1856+d)+4*j+u.val)/8192 = (1856+d)/8 by omega]
      simpa only [present, decide_eq_true_eq] using h
    simp only [recover,restore,ite_eq_right (zero a),ite_eq_right (zero c),mul_zero,add_zero]
theorem install_sem (T : Tup E2 4) (I : Array Word) (s : St) (hs : X.Inv s.M)
    (hz : XB.mem6B ≤ s.M.size)
    (data : ∀ i < 32, ∀ j < Basis.dim 0,
      rdK s.M (Basis.slot 0 i+j) = gridValue 0 (decoded 0 T) i j) :
    let t := semXIR I install s
    X.Inv t.M ∧ XB.HeapHoldsB t.M (padded (recover (extend (extract T)))) := by
  obtain ⟨hi,out,_⟩ := many_sem valid I s hs hz 512 le_rfl
  refine ⟨hi,?_⟩
  intro w lo high
  unfold XB.halfStrideB at lo high
  let i := 4 * (w / 1024 - 1856) + w % 4
  let j := w % 1024 / 4
  have b : i < 512 := by unfold i; omega
  have c : j < 256 := by unfold j; omega
  have eq : colB6 + w = Transfer.address (segment i) j := by
    rw [Transfer.address,segment,XB.tBA_eq]
    dsimp only [i,j,XB.halfStrideB]; omega
  rw [install,eq,out i b j c]
  simp only [value,segment,origin, Bool.or_eq_true, Bool.not_eq_true',beq_iff_eq,stW,padded]
  have ix : i%2 = w%2 := by unfold i; omega
  by_cases even : w%2 = 0
  · rw [ite_eq_left even]
    have h := read_word T (i/4) j (i%4/2) (by omega) c (by omega)
    rw [show 512*(1856+i/4)+2*j+i%4/2 = w/2 by unfold i j; omega] at h
    rw [h]
    have hl : lane (dest (i/4)) < 14 := (bounds ⟨i/4,by omega⟩).1
    have hb : band (dest (i/4)) < 97 := (bounds ⟨i/4,by omega⟩).2.1
    cases hp : present (i/4)
    · simp only [ix,even,zero_ne_one,false_or,ite_true,Bool.false_eq_true,ite_false]; rfl
    · rw [← data _ (by omega) _ (by change 256*band (dest (i/4))+j < 32768; omega)]
      simp only [ix,even,zero_ne_one,false_or,Bool.true_eq_false,ite_false,ite_true,
        one_mul,Nat.add_assoc]
      rfl
  · rw [ite_eq_left (Or.inl (show i%2 = 1 by omega)),ite_eq_right even]
    rfl
end
end Packed674.Columns14.Install
end
section
namespace Packed674.Columns14.Install
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Nb Lvm6 Lvm6.CompactB Lvm6.X Lvm6.Inner4Ary
open Lvm6.Inner4Ary.Out Packed674.Machine LeanVM.Parameters Lvm6.Balanced
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Packed674.Unified Packed674.Unified.Emit
attribute [local irreducible] install finishUsing normalization semXIR decodeWit packet
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
def finish : XIR := finishUsing install
theorem finish_static (t : Nat) :
    SafeStage finish ∧ outs finish t ≤ outCap ∧ sizeIR finish ≤ 124908 ∧
    Lvm.X.cost finish t ≤ 832000000000 :=
  finishUsing_static install t (install_static t)
theorem finish_sem (I : Array Word) (s : St) (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (empty : s.o = #[]) (T : Tup E2 4)
    (hd : DegLE (Recovery.degree 0) T) (atMem : DecodedAt 0 T s.M)
    {vk c : Digest} {h : Header} (ok : Checked vk c (recover (extend (extract T))) h) :
    decodeWit (semXIR I finish s).o.toList = some (output (recover (extend (extract T))) h) :=
  finishUsing_sem install (install_static 0).2.2.1 I s hs hz empty _ T hd atMem
    (install_sem T I) ok
end Packed674.Columns14.Install
end
section
namespace Packed674.Columns14.Input
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Packed674.Machine Lvm6.Balanced Layer Adaptive.DensePruning BEEP LeanVM.Parameters
open Lvm6.Whir LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner
open Lvm6.Subfield32.Fast PackedTable Table Cascade
open scoped NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000
def terminal : XIR :=
  indexed (ingest (stagedSetup (prepareInputs (.seq setLimits Transcript.stage)))) Install.finish
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 100000 in
theorem terminal_size : sizeIR terminal ≤ 487841 := by decide +kernel
theorem resources : TerminalOk terminal ∧ sizeIR terminal ≤ 487841 := by
  have bounds := Install.finish_static
  let pre := prepareInputs (.seq setLimits Transcript.stage)
  have st (i : Fin 3) : SafeStage (pre i) ∧ hasOut (pre i) = false := by
    obtain ⟨a,b,_⟩ := setLimits_static 0
    obtain ⟨c,d,_⟩ := Transcript.stage_static
    obtain ⟨e,f,_⟩ := stageInputs_static i 0
    unfold pre prepareInputs
    split
    · exact ⟨(a.seq c).seq e,by simp [hasOut,b,d,f]⟩
    · exact ⟨e,f⟩
  have setup (i : Fin 3) : SafeStage (stagedSetup pre i) ∧
      hasOut (stagedSetup pre i) = false :=
    ⟨(st i).1.seq (rebuild_static i 0).1,by
      simp only [stagedSetup,hasOut,(st i).2,(rebuild_static i 0).2.1,Bool.or_self]⟩
  have n : sizeIR (stagedSetup pre 0) + sizeIR (stagedSetup pre 1) +
      sizeIR (stagedSetup pre 2) ≤ 300000 := by
    have := (setLimits_static 0).2.2.1
    have := Transcript.stage_static.2.2.1
    have := (stageInputs_static 0 0).2.2.1
    have := (stageInputs_static 1 0).2.2.1
    have := (stageInputs_static 2 0).2.2.1
    have := (rebuild_static 0 0).2.2.1
    have := (rebuild_static 1 0).2.2.1
    have top : sizeIR (rebuild 2) ≤ 16730 := (build_static 2 0).2.2.2.1
    simp only [stagedSetup,pre,prepareInputs,show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 2 by decide,↓reduceIte,sizeIR]
    omega
  refine ⟨?_,terminal_size⟩
  have m := (bounds 0).2.2.1
  refine (probe_resources (stagedSetup pre) Install.finish (fun i => (setup i).1)
    (fun i => (setup i).2) (bounds 0).1 (fun t => (bounds t).2.1) (by omega) ?_).1
  intro t
  have := (stageInputs_static 0 t).2.2.2
  have := (stageInputs_static 1 t).2.2.2
  have := (stageInputs_static 2 t).2.2.2
  have := (rebuild_static 0 t).2.2.2
  have := (rebuild_static 1 t).2.2.2
  have := (rebuild_static 2 t).2.2.2
  have := (bounds t).2.2.2
  have := (setLimits_static t).2.2.2
  have := Transcript.stage_static.2.2.2 t
  simp only [stagedSetup,pre,prepareInputs,show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 2 by decide,↓reduceIte,Lvm.X.cost]
  omega
end Packed674.Columns14.Input
end
end
