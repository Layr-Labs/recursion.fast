import ProjectedRecodeData
import ProjectedGatherLoop
import RowChannels
import MiddlePacked
import ProjectedSwitchClose

-- ProjectedSeedSource.lean
section
namespace ProjectedRow.Recode
open RecursionFast Lvm.X Lvm6.X Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk
open Quad.Tasks Quad.Tasks.Inner Quad.Tasks.Inner.Physical FFT
open SuffixCheckBridge.Matrix SuffixCheckBridge.Matrix.X
open ProjectedRow.Collect (length)
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 5000
attribute [local irreducible] semXIR rd runPrims Machine.scalar Fintype.card Finset.univ
variable {j:Stage} {s:St} {M N:Mem}
open Lvm6 ProjectedOuterRecovery Branch.Scan Accum.Control
open LeanVM.Parameters (E2)
open Lvm6.Hybrid
open Lvm6.Whir.PQ.Int (layD)
open LeanVM.Protocol.Whir (bitsToNat)
namespace Transfer
def atOuter (l i:ℕ):=Accum.Control.result + 2*i + l/2
def atMiddle (l i:ℕ):=layD.L2.colB + layD.L2.str * (2*(i%16) + l) + i/16
def digitIndex (l:ℕ):Fin 2:=⟨l%2,by omega⟩
theorem unpack_outer {u:ProjectedSwitch.Row} (h:ProjectedMiddleRecovery.Machine.unpack M=ProjectedSwitch.reshape u)
    (i:Fin 65536) (l:Fin 4) :
    rd M (atOuter l.val i.val)=Channels.raw (ProjectedSwitch.coords (u i) ⟨l.val/2,by omega⟩):=by
  let a:Fin 4096:=⟨i.val/16,by omega⟩
  let b:Fin 16:=⟨i.val%16,by omega⟩
  let c:Fin 2:=⟨l.val/2,by omega⟩
  have hp:=congrArg (fun m => ProjectedMiddleRecovery.Machine.basis (m b a) c) h
  simp only [ProjectedMiddleRecovery.Machine.unpack,ProjectedMiddleRecovery.combine,
    Equiv.apply_symm_apply,ProjectedSwitch.index] at hp
  have hidx:(⟨b.val + 16*a.val,by omega⟩:Fin 65536)=i:=Fin.ext (by dsimp [a,b]; omega)
  rw [hidx] at hp
  have haddr:Solve.dest a.val + (finProdFinEquiv (b,c)).val=atOuter l.val i.val:=by
    change Accum.Control.result + a.val * 32 + (c.val + 2*b.val)=_
    unfold atOuter
    dsimp [a,b,c]
    omega
  apply Machine.scalar_inj
  rw [Channels.raw_eq,←haddr]
  exact hp
theorem digit_eval (v:LeanVM.Parameters.K) (l:Fin 2) :
    Dense.eval32 (Lut.component ⟨l.val,by omega⟩ (Channels.raw v)) =
      embed (Lanes.convert (ProjectedPack.digit v l)):=by
  obtain ⟨ha,hb⟩:=Channels.split_wide v
  rw [Lut.component,Lut.eval32_encode]
  fin_cases l
  · exact congrArg embed ha
  · exact congrArg embed hb
theorem middle_index (i:Fin (2^12)) (l:Fin 2) :
    ProjectedSwitch.Last.addressOf i l=atMiddle l.val i.val:=by
  let w:=(Subfield32.Whir.bitsEquiv 12).symm i
  let u:=(Subfield32.Deployed.splitE 8 4 11 rfl).symm w
  have hb:bitsToNat w=i.val:=by
    change Subfield32.Whir.bitsToNat w=_
    rw [← Subfield32.Whir.bitsEquiv_val,Equiv.apply_symm_apply]
  have he:bitsToNat u.1 + 16 * bitsToNat u.2=i.val :=
    (Lvm6.X.bitsToNat_split (a:=4) (b:=8) w).symm.trans hb
  have h₁:bitsToNat u.1 < 16:=by
    change Subfield32.Whir.bitsToNat u.1 < _
    rw [← Subfield32.Whir.bitsEquiv_val]
    exact Fin.isLt _
  change layD.L2.colB + layD.L2.str * (2*bitsToNat u.1 + l.val) + bitsToNat u.2=_
  rw [show bitsToNat u.1=i.val%16 by omega,show bitsToNat u.2=i.val/16 by omega]
  rfl
def factor (l:ℕ):Word:=if l=0 then 1 else Channels.raw LeanVM.Parameters.g
theorem unpack_terminal {U:ProjectedTerminal.Reading} (h:ProjectedTerminal.keyCells M U)
    (i:Fin (2^12)) (l:Fin 2) :
    Machine.scalar (factor l.val) * Machine.scalar (rd M (atMiddle l.val i.val)) =
      middleInput U l i:=by
  have he:=ProjectedSwitch.Last.message_cell h i l
  rw [middle_index,rdK] at he
  have hc:=congrArg Channels.raw he
  have hr:rd M (atMiddle l.val i.val)=Channels.raw (basisE2.coord l
      (ProjectedSwitch.Last.message U i)):=by
    rw [← he]
    rfl
  rw [hr,Channels.raw_eq]
  let z:=ProjectedSwitch.Last.message U i
  change _ * Lanes.whole (basisE2.coord l z)=Lanes.whole (ProjectedPack.limb z l)
  fin_cases l
  · change Machine.scalar 1 * Lanes.whole (basisE2.coord 0 z)=Lanes.whole z.re
    rw [Machine.scalar_one,one_mul,show basisE2.coord 0 z=z.re by
      simp [basisE2,Module.Basis.coord_apply]]
  · change Machine.scalar (Channels.raw LeanVM.Parameters.g) * Lanes.whole
      (basisE2.coord 1 z)=Lanes.whole (LeanVM.Parameters.g * z.im)
    rw [Channels.raw_eq,map_mul,show basisE2.coord 1 z=z.im by
      simp [basisE2,Module.Basis.coord_apply]]
end Transfer
end
end ProjectedRow.Recode
end

-- ProjectedSeedDriver.lean
section
namespace ProjectedRow.Recode
open RecursionFast Lvm.X Lvm6.X Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk
open Quad.Tasks Quad.Tasks.Inner Quad.Tasks.Inner.Physical FFT
open SuffixCheckBridge.Matrix SuffixCheckBridge.Matrix.X
open ProjectedRow.Collect (length)
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 5000
attribute [local irreducible] semXIR rd runPrims Machine.scalar Fintype.card Finset.univ
variable {j:Stage} {s:St} {M N:Mem}
open Lvm6 ProjectedOuterRecovery Branch.Scan Accum.Control
open LeanVM.Parameters (E2)
open Lvm6.Hybrid
open Lvm6.Whir.PQ.Int (layD)
open LeanVM.Protocol.Whir (bitsToNat)
namespace Transfer
def incoming:Stage→ℕ→ℕ→ℕ
  | .first => atOuter
  | .middle => atMiddle
def convert:Stage→ℕ→Word→Word
  | .first,l => Lut.component ⟨l%2,by omega⟩
  | .middle,l => Machine.product (factor l)
def limit (j:Stage):=source j + lanes j * 2^depth j
def away (j:Stage) (k:ℕ):=k < source j∨limit j≤k
def cells (j:Stage) (v:Input j) (M:Mem) :=
  ∀ (l:Fin (lanes j)) (i:Fin (2^depth j)),
    let x:=convert j l.val (rd M (incoming j l.val i.val))
    fits (small j) x∧valK (small j) x=v l i
theorem from_outer {u:ProjectedSwitch.Row}
    (h:ProjectedMiddleRecovery.Machine.unpack M=ProjectedSwitch.reshape u) :
    cells .first (outerInput u) M:=by
  intro l i
  dsimp only [incoming,convert]
  rw [unpack_outer h i l]
  exact ⟨fun _ => Lut.encode32_lt _,digit_eval _ (digitIndex l.val)⟩
theorem from_terminal {U:ProjectedTerminal.Reading} (h:ProjectedTerminal.keyCells M U) :
    cells .middle (middleInput U) M:=by
  intro l i
  refine ⟨by simp [fits,small],?_⟩
  change Machine.scalar (Machine.product (factor l.val) (rd M (atMiddle l.val i.val)))=_
  rw [Machine.scalar_product]
  exact unpack_terminal h i l
theorem place (l:Fin (lanes j)) (i:Fin (2^depth j)) :
    2^27≤sourceAt j l.val i.val∧sourceAt j l.val i.val < limit j∧limit j < 2^34:=by
  have:=l.isLt
  have:=i.isLt
  cases j <;> norm_num [sourceAt,source,limit,trans,flags,X.bits,depth,lanes,length] at * <;> omega
theorem distinct (l l':Fin (lanes j)) (i i':Fin (2^depth j))
    (he:sourceAt j l.val i.val=sourceAt j l'.val i'.val):l=l'∧i=i':=by
  have:=i.isLt
  have:=i'.isLt
  constructor <;> apply Fin.ext <;> cases j <;> simp only [sourceAt,depth] at * <;> omega
theorem incoming_place (l:Fin (lanes j)) (i:Fin (2^depth j)) :
    2^27≤ incoming j l.val i.val∧incoming j l.val i.val < 2^34 ∧
    away j (incoming j l.val i.val):=by
  have:=i.isLt
  have:=l.isLt
  cases j <;> norm_num [incoming,atOuter,atMiddle,Accum.Control.result,away,source,limit,
    trans,flags,X.bits,depth,lanes,length,show layD.L2.colB=8100000000 by decide +kernel,
    show layD.L2.str=4194304 by decide +kernel] at * <;> omega
def address (j:Stage) (l:ℕ):List Prim :=
  match j with
  | .first =>
    [set 149 Accum.Control.result,.op .add 148 143 143,.op .add 149 149 148,
     set 148 (l/2),.op .add 149 149 148]
  | .middle =>
    [set 144 15,.op .and 145 143 144,.op .add 145 145 145,set 146 l,.op .add 145 145 146,
     set 146 layD.L2.str,.op .mul 145 146 145,set 149 layD.L2.colB,.op .add 149 149 145,
     set 144 4,.op .shr 145 143 144,.op .add 149 149 145]
def changeLane:Stage→ℕ→List Prim
  | .first,l => Lut.table (Lut.component ⟨l%2,by omega⟩) 151 150
  | .middle,l => set 151 (factor l).toNat :: Machine.mul 151 151 150
def step (j:Stage) (l:ℕ):Dense.Op :=
  .block (address j l) ;; .load 150 149 ;; .block (changeLane j l) ;; .store 160 151 ;;
  .block [set 144 1,.op .add 143 143 144,.op .add 160 160 144]
def beginTransfer (j:Stage) (l:ℕ):List Prim :=
  [set 143 0,set 160 (source j + l * 2^depth j),set 191 (2^depth j)]
def copyLane (j:Stage) (l:ℕ):Dense.Op :=
  .block (beginTransfer j l) ;; .repeatK 200 191 (2^depth j) (step j l)
def program (j:Stage):=each (copyLane j) (lanes j)
theorem mask_index {i:ℕ} (hi:i < 4096) :
    XOp.and.eval (toWord i) (toWord 15)=toWord (i%16):=by
  change XOp.and.eval _ (toWord (2^4-1))=toWord (i%2^4)
  rw [← BitVec.toNat_inj,XOp.eval,BitVec.toNat_and,
    toNat_toWord (by omega),toNat_toWord (by decide),Nat.and_two_pow_sub_one_eq_mod,
    toNat_toWord (by omega)]
theorem shift_index {i:ℕ} (hi:i < 4096) :
    XOp.shr.eval (toWord i) (toWord 4)=toWord (i/16):=by
  rw [← BitVec.toNat_inj,XOp.eval,BitVec.toNat_ushiftRight,toNat_toWord (by omega),
    toNat_toWord (by decide),Nat.mod_eq_of_lt (by decide:4<64),
    toNat_toWord (by omega),Nat.shiftRight_eq_div_pow]
theorem address_spec (l:ℕ) (i:Fin (2^depth j)) (hi:Inv M) (hp:rd M 143=toWord i.val) :
    let N:=runPrims (address j l) M
    Inv N∧rd N 149=toWord (incoming j l i.val) ∧
      ∀ k,k=143∨152≤k→ rd N k=rd M k:=by
  have hm:256≤M.size:=hi.1
  refine ⟨inv_runPrims ?_ hi,?_,?_⟩
  · cases j <;> simp +decide [address,X.set,Prim.dst]
  · cases j
    · simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
        [address,X.set,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self,hp,
        add_toWord,incoming,atOuter,two_mul]
    · have hi':i.val < 4096:=i.isLt
      simp (disch:=first | decide | ((try simp only [size_set]);omega)) only
        [address,X.set,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self,hp,
        add_toWord,mul_toWord,shift_index hi',mask_index hi',incoming,atMiddle,two_mul]
  intro k hk
  apply rd_runPrims_of_not_writes
  cases j <;> simp [address,X.set,Prim.dst] <;> omega
theorem convert_spec (j:Stage) (l:ℕ) (hi:Inv M) :
    let N:=runPrims (changeLane j l) M
    Inv N∧rd N 151=convert j l (rd M 150) ∧
      ∀ k,k=143∨152≤k→ rd N k=rd M k:=by
  have hm:256≤M.size:=hi.1
  cases j
  · exact ⟨inv_runPrims (Lut.table_wf _ (by decide)) hi,
      Lut.table_spec _ (Lut.component_add _) hi (by decide) (by omega) (by decide) (by decide),
      fun k h => Lut.table_keep _ (.inr (by omega)) (by omega)⟩
  · let A:=M.setIfInBounds 151 (toWord (factor l).toNat)
    have hi':Inv A:=by
      have h:=inv_runPrims (ps:=[X.set 151 (factor l).toNat]) (by simp +decide [X.set,Prim.dst]) hi
      simpa only [X.set,runPrims_cons,runPrims_nil,Prim.run] using h
    simp only [changeLane,runPrims_cons,Prim.run,X.set,convert]
    refine ⟨inv_runPrims (Machine.mul_wf (by decide)) hi',?_,?_⟩
    · rw [Machine.mul_run hi' (by simp only [A,size_set]; omega) (by decide) (by decide),
        show rd A 150=rd M 150 from rd_set_ne (by decide),show rd A 151=toWord (factor l).toNat from rd_set_self (by omega:151 < M.size)]
      simp [toWord]
    intro k hk
    exact (Machine.mul_keep (.inr (by omega)) (by omega)).trans (rd_set_ne (by omega))
end Transfer
end
end ProjectedRow.Recode
end
