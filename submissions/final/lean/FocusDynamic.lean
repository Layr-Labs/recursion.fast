import FocusMask
namespace Lvm6.FocusWire
open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000

/-- The low seven tag bits encode width minus 160. Zero is also the
sentinel on non-Merkle entries, whose full answer must survive sorting. -/
def hdrWidth (tag : ℕ) := if tag = 0 then 256 else min 256 (160+tag)
def laneMask (b off : ℕ) := toWord (2^min 64 (b-off)-1)
def mk3 : ℕ := 185
def makeMasks (hdr : ℕ) : List Prim :=
  [.const rKc 127, .op .and rT1 hdr rKc,
   .const rKc 32, .op .add rT2 rT1 rKc, .op .shl rT2 cOne rT2,
   .op .sub rT1 rT1 cOne, .const rKc 31, .op .ltu rT1 rT1 rKc,
   .op .mul rV rT2 rT1, .op .sub rV rV cOne,
   .op .sub rT1 cOne rT1,
   .const rKc 127, .op .and mk3 hdr rKc, .op .sub mk3 mk3 cOne,
   .const rKc 95, .op .ltu mk3 mk3 rKc, .op .mul mk3 rT2 mk3,
   .op .sub mk3 mk3 cOne, .op .mul mk3 mk3 rT1]

def evalMasks (t : Word) : Word × Word :=
  let z := XOp.shl.eval 1 (XOp.add.eval t 32)
  let l := XOp.ltu.eval (XOp.sub.eval t 1) 31
  let h := XOp.ltu.eval (XOp.sub.eval t 1) 95
  (XOp.sub.eval (XOp.mul.eval z l) 1,
   XOp.mul.eval (XOp.sub.eval (XOp.mul.eval z h) 1) (XOp.sub.eval 1 l))

theorem eval_masks (w : Word) :
    evalMasks (XOp.and.eval w 127) =
    (laneMask (hdrWidth (w.toNat%128)) 128,laneMask (hdrWidth (w.toNat%128)) 192) := by
  have e : (XOp.and.eval w 127).toNat = w.toNat%128 := by
    simp only [XOp.eval,BitVec.toNat_and]
    rw [show (127 : Word).toNat = 2^7-1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
  have t : XOp.and.eval w 127 = toWord (w.toNat%128) := by
    apply BitVec.eq_of_toNat_eq
    rw [e,toNat_toWord (by omega)]
  rw [t]
  have all : ∀ i : Fin 128, evalMasks (toWord i.val) =
      (laneMask (hdrWidth i.val) 128,laneMask (hdrWidth i.val) 192) := by decide +kernel
  exact all ⟨_,Nat.mod_lt _ (by decide)⟩

theorem masks_sem (hdr : ℕ) (hh : hdr = 180 ∨ hdr = 181 ∨ hdr = 182)
    (I : Array Word) (s : St) (inv : Inv s.M) :
    let m := (semXIR I (.blk (makeMasks hdr)) s).M
    let b := hdrWidth ((Lvm.X.rd s.M hdr).toNat%128)
    Lvm.X.rd m rV = laneMask b 128 ∧ Lvm.X.rd m mk3 = laneMask b 192 := by
  have reg := inv.1
  have one : Lvm.X.rd s.M cOne = 1 := inv.2 0 (by decide)
  change 256 ≤ s.M.size at reg
  have eq := eval_masks (Lvm.X.rd s.M hdr)
  simp only [makeMasks,semXIR,runPrims,List.foldl_cons,List.foldl_nil,Prim.run]
  simp (disch := first | decide | (simp only [size_set,rV,rKc,rT1,rT2,mk3,cOne]; omega)) only
    [rd_set_self,rd_set_ne,one]
  exact ⟨congrArg Prod.fst eq,congrArg Prod.snd eq⟩

theorem masks_wf (hdr t : ℕ) : WF (.blk (makeMasks hdr)) ∧
    Lo (.blk (makeMasks hdr)) ∧ cost (.blk (makeMasks hdr)) t = 37 := by
  simp +decide [makeMasks,WF,Lo,Prim.dst,rKc,rT1,rT2,rV,mk3,regs,cost]
#print axioms masks_sem
end Lvm6.FocusWire
