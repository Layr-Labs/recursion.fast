import Child76Stack
import UnifiedCertificate
namespace Packed674.Columns14.PublicTagged.Move
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Nb Lvm6 Lvm6.CompactB Lvm6.X Lvm6.Balanced
open Lvm6.Tower32 Lvm6.Ring32 Lvm6.NodeB LeanVM.Parameters Polynomial
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Machine Basis Machine.Transfer BEEP
open Trial.Entry
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
def first (i : Nat) : Layout :=
  ⟨Basis.slot 0 (20+i) + 20981, tB6+i, 1, 2, 3851, false⟩
def second (i : Nat) : Layout :=
  ⟨Basis.slot 0 (22+i), tB6+7702+i, 1, 2, 13769, false⟩
def install := XIR.seq (many first 2) (many second 2)
theorem valid_first : Valid first 2 3851 := by
  constructor
  · intro i hi
    constructor <;> norm_num [first,origin,Transfer.address,Basis.slot,Basis.dim,
      Basis.bits,Basis.buffer,XB.mem6B,tB6,regs] <;> omega
  · intro i _; rfl
  · intro i _ j hj k _ l _
    norm_num [first,Transfer.address,origin,Basis.slot,Basis.dim,Basis.bits,Basis.buffer,tB6]
    omega
  · intro i hi j hj k hk l hl
    simp only [Transfer.address,first]; omega
theorem valid_second : Valid second 2 13769 := by
  constructor
  · intro i hi
    constructor <;> norm_num [second,origin,Transfer.address,Basis.slot,Basis.dim,
      Basis.bits,Basis.buffer,XB.mem6B,tB6,regs] <;> omega
  · intro i _; rfl
  · intro i _ j hj k _ l _
    norm_num [second,Transfer.address,origin,Basis.slot,Basis.dim,Basis.bits,Basis.buffer,tB6]
    omega
  · intro i hi j hj k hk l hl
    simp only [Transfer.address,second]; omega
theorem install_static (t : Nat) :
    WF install ∧ NoLoopT install ∧ hasOut install = false ∧
      sizeIR install ≤ 397 ∧ cost install t ≤ 1200000 := by
  obtain ⟨a,b,c,d,e⟩ := many_static valid_first (by decide) t 2 le_rfl
  obtain ⟨f,g,h,i,j⟩ := many_static valid_second (by decide) t 2 le_rfl
  refine ⟨⟨a,f⟩,⟨b,g⟩,?_,?_,?_⟩
  · simp [install,hasOut,c,h]
  · rw [install,sizeIR]; omega
  · rw [install,cost]; omega
noncomputable section
theorem read_limb (T : Tup E2 4) (j : Nat) (hj : j < 17620) (u : Fin 4) :
    Bridge.unpack (stackPacked T) (4*(475136+j)+u.val) =
      limbs (interleaved 0 T (Bridge.slot (269301+j))) u := by
  have a : Bridge.route (475136+j) = some (Bridge.slot (269301+j)) := by
    unfold Bridge.route Bridge.rank
    split_ifs <;> first | omega | simp
  have b : Bridge.slot (269301+j) < 524288 := by
    have := (Bridge.slot_ok (j := 269301+j) (by unfold Bridge.live; omega)).1
    unfold Bridge.capacity Bridge.height at this; omega
  rw [Bridge.unpack,show (4*(475136+j)+u.val)/4 = 475136+j by omega,a]
  simp only [b,dite_eq_left,stackPacked,show (4*(475136+j)+u.val)%4 = u.val by omega]
theorem read_word (T : Tup E2 4) (j b : Nat) (hj : j < 17620) (hb : b < 2) :
    unpackStack32 (Bridge.unpack (stackPacked T)) (950272+(2*j+b)) =
      gridValue 0 (decoded 0 T) (2*((269301+j)/24832)+b) ((269301+j)%24832) := by
  let a : Fin 4 := ⟨2*b,by omega⟩
  let c : Fin 4 := ⟨2*b+1,by omega⟩
  rw [unpackStack32,
    show 2*(950272+(2*j+b)) = 4*(475136+j)+a.val by unfold a; dsimp; omega,
    show 4*(475136+j)+a.val+1 = 4*(475136+j)+c.val by rfl,
    read_limb T j hj a,read_limb T j hj c,interleaved,
    show Bridge.slot (269301+j)%16 = (269301+j)/24832 by unfold Bridge.slot Bridge.height; omega,
    show Bridge.slot (269301+j)/16 = (269301+j)%24832 by unfold Bridge.slot Bridge.height; omega]
  rcases (show b=0 ∨ b=1 by omega) with hb|hb <;> subst b <;>
    exact (eq_lo32K_add_hi32K _).symm
private theorem installed_words (s a t : St)
    (out : ∀ i < 2, ∀ j < 3851, rd a.M (Transfer.address (first i) j) = value (first i) s.M j)
    (keep : ∀ z, regs ≤ z → (∀ i < 2, ∀ j < 3851, z ≠ Transfer.address (first i) j) →
      rd a.M z = rd s.M z)
    (out' : ∀ i < 2, ∀ j < 13769, rd t.M (Transfer.address (second i) j) = value (second i) a.M j)
    (keep' : ∀ z, regs ≤ z → (∀ i < 2, ∀ j < 13769, z ≠ Transfer.address (second i) j) →
      rd t.M z = rd a.M z) :
    ∀ w < 35240, rd t.M (tB6+w) =
      rd s.M (Basis.slot 0 (2*((269301+w/2)/24832)+w%2) + (269301+w/2)%24832) := by
  intro w hw
  let j := w/2
  let i := w%2
  have hj : j < 17620 := by unfold j; omega
  have hb : i < 2 := by unfold i; omega
  have we : w = 2*j+i := by unfold j i; omega
  by_cases lo : j < 3851
  · rw [keep' _ (by unfold regs tB6; omega) (by
      intro k hk l hl
      simp only [second,Transfer.address]; omega)]
    rw [show tB6+w = Transfer.address (first i) j by simp only [Transfer.address,first]; omega,
      out i hb j lo,show (269301+j)/24832 = 10 by omega,
      show (269301+j)%24832 = 20981+j by omega,← Nat.add_assoc]
    simp only [value,first,origin,Bool.false_eq_true,ite_false,one_mul]
    rfl
  · have h := keep (Basis.slot 0 (22+i)+(j-3851)) (by
      norm_num [regs,Basis.slot,Basis.dim,Basis.bits,Basis.buffer]; omega) (by
      intro k hk l hl
      norm_num [Transfer.address,first,Basis.slot,Basis.dim,Basis.bits,Basis.buffer,tB6]; omega)
    rw [show tB6+w = Transfer.address (second i) (j-3851) by simp only [Transfer.address,second]; omega,
      out' i hb (j-3851) (by omega),show (269301+j)/24832 = 11 by omega,
      show (269301+j)%24832 = j-3851 by omega]
    simp only [value,second,origin,Bool.false_eq_true,ite_false,one_mul,h]
    rfl
theorem install_sem (T : Tup E2 4) (I : Array Word) (s : St) (hs : X.Inv s.M)
    (hz : XB.mem6B ≤ s.M.size)
    (data : ∀ i < 32, ∀ j < Basis.dim 0,
      rdK s.M (Basis.slot 0 i+j) = gridValue 0 (decoded 0 T) i j) :
    let t := semXIR I install s
    X.Inv t.M ∧ ∀ w < 35240, rd t.M (tB6+w) =
      Unified.Emit.lane (Bridge.unpack (stackPacked T)) w := by
  let a := semXIR I (many first 2) s
  obtain ⟨hi,out,keep⟩ := many_sem valid_first I s hs hz 2 le_rfl
  have size : XB.mem6B ≤ a.M.size := by unfold a; rw [size_sem]; exact hz
  obtain ⟨hi',out',keep'⟩ := many_sem valid_second I a hi size 2 le_rfl
  rw [install,semXIR_seq]
  refine ⟨hi',?_⟩
  intro w hw
  let j := w/2
  let i := w%2
  have hj : j < 17620 := by unfold j; omega
  have hb : i < 2 := by unfold i; omega
  have we : w = 2*j+i := by unfold j i; omega
  have val := read_word T j i hj hb
  rw [← we] at val
  unfold Unified.Emit.lane stW
  rw [show 29 * XB.halfStrideB = 950272 by decide,val,← data _ (by omega) _
    (by change (269301+j)%24832 < 32768; omega)]
  exact installed_words s a _ out keep out' keep' w hw
end
end Packed674.Columns14.PublicTagged.Move
