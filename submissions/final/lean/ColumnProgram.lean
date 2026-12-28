import ColumnTerminal
import SparseInstall
import UnifiedCertificate
import ColumnChain
import ColumnTables

/-! ## Install -/

section
namespace Packed674.Columns14.Install
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Nb Lvm6 Lvm6.CompactB Lvm6.X Lvm6.Balanced
open Lvm6.Tower32 Lvm6.Ring32 Lvm6.NodeB LeanVM.Parameters Polynomial
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Machine Basis Machine.Transfer BEEP
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-- The child buffers begin at logical page 232. Each page contains eight tiles. -/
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

/-! ## Finish -/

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

/-! ## Program -/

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

/-- Assemble the shortened setup and emission stages around the shared
indexed decoder. Its Merkle query width is supplied by Layer.payloadSize. -/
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
  -- The last layer reads all coefficients directly. It needs no lower stage.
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
