import PackedBundle0352
import PackedBundle0320
import PackedExtChain
import PackedBundle0335
import PackedBundle0266
import PackedBundle0338

section ScopePackedBEEPFrontTwist


namespace Packed674.BEEP
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm6.Balanced
open LeanVM.Parameters LeanVM.Protocol.Whir Lvm6.Subfield32.Fast Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7000

theorem repeat_step {α : Type} (f : α → α) (n : Nat) (x : α) :
    Nat.repeat f (n+1) x = f (Nat.repeat f n x) := by
  rfl

theorem twist_zero (x : FE2) : (twist 0 x).toE2 = x.toE2 := rfl

theorem twist_step (x : FE2) (n : Nat) :
    (twist (n+1) x).toE2 = sigma (twist n x).toE2 := by
  rw [twist,repeat_step,twist_correct]; rfl

theorem power_apply {F : Type} [Field F] (s : F ≃+* F) (x : F) (k : Fin 4) :
    powers s k x = ![x,s x,s (s x),s (s (s x))] k := by fin_cases k <;> rfl

theorem repeat_spec {F A : Type} [Field F] (s : F ≃+* F) (f : A → A) (decode : A → F)
    (ok : ∀ a, decode (f a) = s (decode a)) (k : Fin 4) (x : A) :
    decode (Nat.repeat f k.val x) = powers s k (decode x) := by
  rw [power_apply]
  fin_cases k
  · rfl
  · exact ok x
  · change decode (f (f x)) = _
    rw [ok,ok]; rfl
  · change decode (f (f (f x))) = _
    rw [ok,ok,ok]; rfl

theorem twist_spec (k : Fin 4) (x : FE2) :
    (twist k.val x).toE2 = twists k x.toE2 :=
  repeat_spec sigma twist32 FE2.toE2 twist_correct k x

theorem power_inverse {F : Type} [Field F] (s : F ≃+* F) (four : ∀ x, s (s (s (s x))) = x)
    (k : Fin 4) (x : F) : powers s ⟨(4-k.val)%4,by omega⟩ x = (powers s k).symm x := by
  apply (powers s k).injective
  rw [RingEquiv.apply_symm_apply,power_apply,power_apply]
  fin_cases k <;> first | rfl | exact four x

theorem twist_inverse (k : Fin 4) (x : FE2) :
    (twist ((4-k.val)%4) x).toE2 = (twists k).symm x.toE2 :=
  (twist_spec ⟨(4-k.val)%4,by omega⟩ x).trans (power_inverse sigma sigma_four k _)

theorem kernel_twist (k : Fin 4) (xs : List FE2) (i : Nat) :
    kernel (xs.map (twist k.val)) i = twists k (kernel xs i) := by
  induction xs generalizing i with
  | nil => simp [kernel_empty]
  | cons x xs ih =>
    rw [List.map_cons,kernel_cons,kernel_cons,ih,twist_spec,map_mul]
    split <;> simp

theorem cube_twist (k : Fin 4) (j : Nat) :
    (cubePtF 7 j).map (twist k.val) = cubePtF 7 j := by
  rw [cubePtF,List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  apply FE2.toE2_injective
  rw [Function.comp_apply,twist_spec]
  split <;> simp

end
end Packed674.BEEP

end ScopePackedBEEPFrontTwist

section ScopePackedExtLimitCost


namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Multiproof.TruncatedMerkle
set_option maxRecDepth 7000
set_option maxHeartbeats 450000

open LeanVM.Parameters

theorem setLimits_static (t : Nat) :
    SafeStage setLimits ∧ hasOut setLimits = false ∧ sizeIR setLimits ≤ 160 ∧
    cost setLimits t ≤ 160 + 10*t := by
  have wf (k) : WF (copyLimit k) := by
    simp +decide [copyLimit,reload,saveCut,WF,Prim.dst,crSep]
  refine ⟨⟨⟨wf_dynPLIR,lastWalk_wf,wf 1,wf 0⟩,
    fun c π L s hp hq ht inv sz =>
      (setLimits_run c π L s hp hq ht inv ((Nat.le_add_right ..).trans sz)).1⟩,?_⟩
  simp [setLimits,copyLimit,reload,saveCut,lastWalk,lastPre,lastBody,pinEntry,walkBody,ceil8Ps,
    sizeIR,cost,blkSteps,Aff.eval,hasOut,hasOut_dynPLIR,sizeIR_dynPLIR,cost_dynPLIR]
  omega

def terminalProgram (chain : XIR) :=
  indexed (ingest (stagedSetup (prepareInputs (.seq setLimits chain)))) finish

theorem terminalProgram_ok (chain : XIR) (safe : SafeStage chain) (quiet : hasOut chain = false)
    (size : sizeIR chain ≤ 216475) (steps : ∀ t, cost chain t ≤ 255256202746565 + 299*t) :
    TerminalOk (terminalProgram chain) ∧ sizeIR (terminalProgram chain) ≤ 793000 := by
  obtain ⟨sf,hq,sz,_⟩ := setLimits_static 0
  refine terminal_resources _ (sf.seq safe) (by simp [hasOut,hq,quiet]) ?_ ?_
  · rw [sizeIR]; omega
  · intro t
    have := (setLimits_static t).2.2.2
    specialize steps t
    rw [cost]; omega

end Packed674.Machine

end ScopePackedExtLimitCost

section ScopePackedBEEPFrontAddress



namespace Packed674.BEEP
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm6.Balanced
open LeanVM.Parameters LeanVM.Protocol.Whir Lvm6.Subfield32.Fast Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7000

def projectedPoint (ws : List FE2) (j : Nat) :=
  [dualCoordinates.1,dualCoordinates.2.1] ++ ws.drop 6 ++ cubePtF 7 j ++ ws.take 6

theorem point_length (ws : List FE2) (len : ws.length = 12) (j : Nat) :
    (projectedPoint ws j).length = 21 := by simp [projectedPoint,cubePtF,len]

theorem address_kernel (ws : List FE2) (len : ws.length = 12) (j : Nat) (hj : j < 128)
    (i : Idx) (u : Fin 4) :
    dualCoordinates.2.2.toE2 * kernel (projectedPoint ws j) (address (i,u)).val =
      dual u * kernel ws i.val * (if i.val/4096 = j then 1 else 0) := by
  let pair := [dualCoordinates.1,dualCoordinates.2.1]
  let a := (address (i,u)).val
  have addr : a = 4 * (8192 * (i.val % 64) + i.val / 64) + u.val := rfl
  have size : i.val < 524288 := i.isLt
  have ls : (ws.drop 6).length = 6 := by simp [len]
  have lt : (ws.take 6).length = 6 := by simp [len]
  have lc : (cubePtF 7 j).length = 7 := by simp [cubePtF]
  have low : kernel pair a = kernel pair u.val := by
    apply kernel_congr
    change a%4 = u.val%4
    omega
  have mid : kernel (ws.drop 6) (a/4) = kernel (ws.drop 6) (i.val/64) := by
    apply kernel_congr
    rw [ls]; change a/4%64 = i.val/64%64
    omega
  have endp : kernel (ws.take 6) (a/32768) = kernel (ws.take 6) i.val := by
    apply kernel_congr
    rw [lt]; change a/32768%64 = i.val%64
    have upper : i.val/64 < 8192 := by omega
    have rem := Nat.mod_lt i.val (by decide : 0 < 64)
    have eq : a/32768 = i.val%64 := by omega
    rw [eq,Nat.mod_mod]
  have cube : kernel (cubePtF 7 j) (a/256) = if i.val/4096 = j then 1 else 0 := by
    rw [← kernel_mod,lc,show a/256%2^7 = i.val/4096 from last_seven i u,cube_kernel _ _ (by omega) hj]
  have alpha := kernel_append (ws.take 6) (ws.drop 6) i.val
  rw [List.take_append_drop,lt] at alpha
  change _ * kernel (pair ++ ws.drop 6 ++ cubePtF 7 j ++ ws.take 6) a = _
  rw [kernel_append,kernel_append,kernel_append,List.length_append,List.length_append,
    List.length_append,show pair.length = 2 from rfl,ls,lc,show (2:Nat)^2 = 4 from rfl,
    show (2:Nat)^(2+6) = 256 from rfl,show (2:Nat)^(2+6+7) = 32768 from rfl,low,mid,endp,cube,alpha]
  rw [← mul_assoc,← mul_assoc,← mul_assoc,show dualCoordinates.2.2.toE2 * kernel pair u.val = dual u from dual_spec u]
  ring

end
end Packed674.BEEP

end ScopePackedBEEPFrontAddress

section ScopePackedExtTerminal


namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced RowFold Adaptive.DensePruning
open Lvm6.Balanced.PackedTable
open scoped NNReal Classical
set_option maxRecDepth 6000

theorem certificate_of_chain (chain : XIR) (safe : SafeStage chain) (quiet : hasOut chain = false)
    (size : sizeIR chain ≤ 216475) (steps : ∀ t, cost chain t ≤ 255256202746565 + 299*t)
    (off : Log → Prop)
    (small : ∀ (G : OProg (Digest × Proof)) (n : Nat), (∀ H, (G.queries H).length ≤ n) → n ≤ logCap →
      prob (fun _ L => off L) G [] ≤ (n : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 141)
    (p : Digest → Plans) (sep : ∀ vk u i, Future.Separate (p vk u i))
    (recover : ∀ vk, MaskRecovery off (terminalProgram chain) (p vk) vk) :
    CertificateR XB.declared6B (candidate (terminalProgram chain)) := by
  obtain ⟨ok,size⟩ := terminalProgram_ok chain safe quiet size steps
  exact certificate_of_ks _ ok size fun vk =>
    mask_ks (load_budget small) _ vk (Plans.law (p vk) (sep vk)) (recover vk).extract

end Packed674.Machine

end ScopePackedExtTerminal

section ScopePackedBEEPFrontPoint


namespace Packed674.BEEP
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm6.Balanced
open LeanVM.Parameters LeanVM.Protocol.Whir Lvm6.Subfield32.Fast Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7000

theorem project_point (cl : FClaim) (h : Ring.Claim.Mle 21 cl.dec)
    (ws : List FE2) (len : ws.length = 12) (j : Nat) (hj : j < 128) (k : Fin 4) :
    dualCoordinates.2.2.toE2 * (twists k).symm
      (cl.f ((projectedPoint ws j).map (twist k.val))).toE2 =
    ∑ i : Idx, column (frontWord cl) i k * kernel ws i.val * (if i.val/4096 = j then 1 else 0) := by
  rw [front_mle cl h _ (by rw [List.length_map,point_length ws len]),map_sum,mul_sum,address_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [column,sum_mul,sum_mul]
  refine sum_congr rfl fun u _ => ?_
  rw [map_mul,kernel_twist,RingEquiv.symm_apply_apply,mul_left_comm,
    address_kernel ws len j hj i u,← mul_assoc,← mul_assoc]

def frontArgs (ws : List FE2) := dualCoordinates.1 :: dualCoordinates.2.1 :: ws.drop 6

theorem point_map (ws : List FE2) (j : Nat) (k : Fin 4) :
    (frontArgs ws).map (twist k.val) ++ cubePtF 7 j ++ (ws.take 6).map (twist k.val) =
      (projectedPoint ws j).map (twist k.val) := by
  rw [projectedPoint,List.map_append,List.map_append,cube_twist]
  rfl

end
end Packed674.BEEP

end ScopePackedBEEPFrontPoint

section ScopePackedExtInitIndex




namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Multiproof.TruncatedMerkle
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 550000

theorem packed_terminal_ok : TerminalOk (terminalProgram chainStage) ∧
    sizeIR (terminalProgram chainStage) ≤ 793000 := by
  obtain ⟨safe,quiet,size,steps⟩ := chainStage_static
  exact terminalProgram_ok _ safe quiet (by omega) (fun t => by have := steps t; omega)

def initStage := XIR.seq logIndex (.seq setLimits chainStage)

theorem initStage_safe : SafeStage initStage :=
  index_safe.seq ((setLimits_static 0).1.seq chainStage_static.1)

theorem index_below (c : Digest) (π : Proof) (L : Log) (s : St)
    (hp : π.size ≤ 8 * outCap) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64) (hInv : X.Inv s.M)
    (hMem : XB.mem6B + mpwX * (extractorInput c π L).length ≤ s.M.size)
    (z : Nat) (hr : regs ≤ z) (hz : z < XB.mem6B) (ne : z ≠ pLSlot) :
    rd (semXIR (crTape c π L) logIndex s).M z = rd s.M z := by
  let I := (extractorInput c π L).toArray
  have hπ7 : π.size + 7 < 2 ^ 64 := by unfold outCap at hp; omega
  have hpL60 : posL π.size ≤ 2^60 := by unfold posL; unfold outCap at hp; omega
  have hI4 : I.getD 4 0 = toWord π.size := by rw [getD_toArray, tape_getD4]
  have hpB : pLSlot < XB.mem6B := by decide
  obtain ⟨hM0,hz0,_,hPL0⟩ := dynPLIR_sem I s hInv (by omega) hπ7 hI4
  let s0 := semXIR I dynPLIR s
  have hPL : rd s0.M pLSlot = toWord (posL π.size) := by simpa [s0] using hPL0 pLSlot (by decide)
  have hlog := log_le_input c π L
  have hsz : XB.mem6B + L.length + L.length ≤ s0.M.size := by
    unfold s0; rw [hz0]; unfold mpwX at hMem; omega
  obtain ⟨he,_⟩ := idxIR4TDyn_eq_and_bounds (bX := XB.mem6B) (pLAddr := pLSlot)
    (pL := posL π.size) (by decide) hpB (by decide) hpL60 c π L rfl hq ht s0 hM0 hsz hPL
  change rd (semXIR I (idxIR4TDyn XB.mem6B pLSlot) s0).M z = _
  rw [he,idxIR4T_below hr hz (by decide) hpL60 c π L rfl hq ht s0 hM0 hsz]
  exact (hPL0 z hr).trans (ite_eq_right ne)

theorem readers {c : Digest} {π : Proof} {L : Log} {s : St}
    (hp : π.size ≤ 8 * outCap) (hq : ∀ e ∈ L, e.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64) (hInv : X.Inv s.M)
    (hMem : XB.mem6B + mpwX * (extractorInput c π L).length ≤ s.M.size)
    (nonempty : 0 < L.length) (uniq : (L.map Prod.fst).Nodup) :
    let t := semXIR (crTape c π L) setLimits (semXIR (crTape c π L) logIndex s)
    ∃ r : Reader c π L, r.cutoff = L.length-1 ∧ ∀ k, BeforeRoot k r t.M := by
  let I := (extractorInput c π L).toArray
  let u := semXIR I logIndex s
  have hu : X.Inv u.M := inv_sem I index_safe.wf hInv
  have zu : XB.mem6B ≤ u.M.size := by unfold u; rw [size_sem]; omega
  have hpL60 : posL π.size ≤ 2^60 := by unfold posL; unfold outCap at hp; omega
  have sorted := (index_run c π L s hp hq ht hInv hMem).2
  change SortedT4 (posL π.size) I L (fun i => rd u.M (XB.mem6B+i)) at sorted
  change ∃ r : Reader c π L, r.cutoff = L.length-1 ∧ ∀ k, BeforeRoot k r (semXIR I setLimits u).M
  generalize hu1 : u = st at sorted hu zu ⊢
  clear hu1
  have zst : XB.mem6B ≤ (semXIR I setLimits st).M.size := by rw [size_sem]; exact zu
  obtain ⟨_,_,pl,sep,fr⟩ := setLimits_run c π L st hp hq ht hu zu
  let r : Reader c π L := ⟨XB.mem6B,pLSlot,posL π.size,L.length-1,
    fun i => rd st.M (XB.mem6B+i),by decide,by decide,by decide,by decide,hpL60,by omega,
    ⟨rfl,hq,ht⟩,sorted,uniq⟩
  refine ⟨r,rfl,fun k => ⟨zst,rfl,rfl,pl,?_,sep nonempty k⟩⟩
  intro i _
  have g : regs ≤ XB.mem6B := by decide
  have p : pLSlot < XB.mem6B := by decide
  exact fr (XB.mem6B+i) (by omega) (by omega) fun j => by
    have low : headerAddr j < XB.mem6B := by fin_cases j <;> decide
    omega

end Packed674.Machine

end ScopePackedExtInitIndex

section ScopePackedBEEPFrontDot


namespace Packed674.BEEP
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm6.Balanced
open LeanVM.Parameters LeanVM.Protocol.Whir Lvm6.Subfield32.Fast Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7000
open Machine

def DotAgrees (dot : Dot7) (cl : FClaim) :=
  ∀ lo hi : List FE2, ∀ vs : Array FE2, lo.length = 8 → hi.length = 6 →
    dot lo hi vs.toList vs = dot7 cl.f lo hi vs.toList

def frontComponent (dot : Dot7) (ws : List FE2) (p : Array FE2) (k : Nat) :=
  let vals := p.map (twist k)
  twist ((4-k)%4) (dot ((frontArgs ws).map (twist k)) ((ws.take 6).map (twist k)) vals.toList vals)

theorem twisted_get (p : Array FE2) (i : Nat) (hi : i < p.size) (k : Fin 4) :
    (((p.map (twist k.val)).toList.getD i 0).toE2) = twists k (highE p i) := by
  rw [Array.toList_map,List.getD_eq_getElem?_getD,List.getElem?_map,
    getElem?_pos p.toList i (by simpa using hi),Option.map_some,Option.getD_some,
    Array.getElem_toList,twist_spec,highE,getElem!_pos p i hi]

theorem component_at (dot : Dot7) (cl : FClaim) (ok : DotAgrees dot cl)
    (h : Ring.Claim.Mle 21 cl.dec) (ws : List FE2) (len : ws.length = 12)
    (p : Array FE2) (size : 128 ≤ p.size) (k : Fin 4) :
    dualCoordinates.2.2.toE2 * (frontComponent dot ws p k.val).toE2 =
      ∑ i : Idx, column (frontWord cl) i k * kernel ws i.val * highE p (i.val/4096) := by
  rw [frontComponent,twist_inverse,ok _ _ _ (by simp [frontArgs,len]) (by simp [len]),
    dot7,toE2_sumR,map_sum,mul_sum]
  have term (j : Nat) (hj : j ∈ range 128) :
      dualCoordinates.2.2.toE2 * (twists k).symm
        (cl.f ((frontArgs ws).map (twist k.val) ++ cubePtF 7 j ++ (ws.take 6).map (twist k.val)) *
          (p.map (twist k.val)).toList.getD j 0).toE2 =
      ∑ i : Idx, column (frontWord cl) i k * kernel ws i.val *
        (if i.val/4096 = j then 1 else 0) * highE p j := by
    have lt := mem_range.mp hj
    rw [FE2.fe2_mul_eq,map_mul,twisted_get _ _ (lt.trans_le size),RingEquiv.symm_apply_apply,
      ← mul_assoc,point_map,project_point _ h _ len j lt,sum_mul]
  rw [sum_congr rfl term,sum_comm]
  apply sum_congr rfl
  intro i _
  have lt : i.val/4096 < 128 := by have hi : i.val < 524288 := i.isLt; omega
  rw [sum_eq_single_of_mem (i.val/4096) (mem_range.mpr lt)]
  · simp
  · intro j _ ne; simp [Ne.symm ne]

end
end Packed674.BEEP

end ScopePackedBEEPFrontDot

section ScopePackedExtInit



namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm.FS Lvm6 Lvm6.X Lvm6.CompactB
open Lvm6.Balanced Layer Adaptive.DensePruning
open RowFold (Challenges challenge)
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 550000

theorem Chain.At.log_pos {L : Log} {v : Proof} {p : ℕ} {d : Digest} (a : Chain.At L v p d) :
    0 < L.length := by
  have ha := a.answer
  have hp := a.pos
  cases p with
  | zero => omega
  | succ n =>
    rw [fmPrev,fmAns_eq,Option.bind_eq_some_iff] at ha
    obtain ⟨_,_,h⟩ := ha
    rw [Option.map_eq_some_iff] at h
    obtain ⟨_,hx,_⟩ := h
    exact List.length_pos_of_mem (List.mem_of_find?_eq_some hx)

def InitFrame (M N : Mem) := ∀ z, 2^32 ≤ z → z < 2^33 → rd N z = rd M z

theorem InitFrame.points {M N : Mem} (frame : InitFrame M N) (k : Fin 3) (j : Position k) :
    DomainLog.point N k.val j.val = DomainLog.point M k.val j.val := by
  have b : j.val < 2^23 := lt_of_lt_of_le j.isLt (by fin_cases k <;> decide)
  have f (i : Nat) (hi : i ≤ 4) :
      rd N (DomainLog.slot k.val (j.val / 4) + i) = rd M (DomainLog.slot k.val (j.val / 4) + i) := by
    have := k.isLt
    apply frame <;> unfold DomainLog.slot DomainLog.base <;> omega
  unfold DomainLog.point
  rw [f 4 le_rfl,f (j.val%4) (by omega)]

theorem across_chain {M N : Mem} (fr : ∀ z, regs ≤ z → (z < chB ∨ chEnd ≤ z) →
    (z < denseBase ∨ denseBase + 2411 ≤ z) → Chain.Outside z → rd N z = rd M z)
    (z : Nat) (hz : z = pLSlot ∨ (2^32 ≤ z ∧ z < challenge 0 0) ∨ XB.mem6B ≤ z) :
    rd N z = rd M z := by
  have p : regs ≤ pLSlot ∧ pLSlot < denseBase ∧ chEnd ≤ pLSlot ∧
      denseBase + 2411 ≤ 2^32 ∧ pLSlot < 2^32 ∧ 2^32 ≤ XB.mem6B := by decide
  refine fr z (by omega) (.inr (by omega)) (by omega) ?_
  intro k
  rcases hz with h|h|h
  · rw [h]; fin_cases k <;> decide
  · exact .inl (lt_of_lt_of_le h.2 (by fin_cases k <;> decide))
  · exact .inr (le_trans (by fin_cases k <;> decide) h)

theorem initStage_sem (c : Digest) (π front : Proof) (L : Log) (s : St) {e : BEEP.Execution}
    (hp : π.size ≤ 8*outCap) (hq : ∀ x ∈ L, x.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64) (hs : X.Inv s.M)
    (hz : XB.mem6B + mpwX * (extractorInput c π L).length ≤ s.M.size)
    (len : 19638 ≤ π.size) (clean : ¬ FullBad L) (expanded : Front.expand π = some front)
    (hist : Chain.HistoryAt L (Chain.virtual π front) π e) :
    let t := semXIR (crTape c π L) initStage s
    X.Inv t.M ∧ (∃ r : Reader c π L, r.cutoff = L.length-1 ∧ ∀ k, BeforeRoot k r t.M) ∧
    Challenges 0 e.first.block.challenges t.M ∧ Challenges 1 e.middle.block.challenges t.M ∧
    Challenges 2 e.last.challenges t.M ∧ InitFrame s.M t.M := by
  rw [initStage,semXIR_seq,semXIR_seq]
  let I := crTape c π L
  let u := semXIR I logIndex s
  let v := semXIR I setLimits u
  have hu : X.Inv u.M := inv_sem I index_safe.wf hs
  have zu : XB.mem6B ≤ u.M.size := by unfold u; rw [size_sem]; omega
  have zv : XB.mem6B ≤ v.M.size := by unfold v; rw [size_sem]; exact zu
  obtain ⟨_,hv,pl,_,fv⟩ := setLimits_run c π L u hp hq ht hu zu
  have result := chainStage_sem c π front L v hp hq ht hv zv pl len clean expanded hist
  have room : XB.mem6B ≤ (semXIR I chainStage v).M.size := by rw [size_sem]; exact zv
  dsimp only at result ⊢
  generalize semXIR I chainStage v = finalState at room result ⊢
  obtain ⟨hi,h₀,h₁,h₂,fr⟩ := result
  have keep := across_chain fr
  obtain ⟨r,cut,roots⟩ := readers hp hq ht hs hz hist.first.state.log_pos hist.first.state.unique
  refine ⟨hi,⟨r,cut,fun k => ?_⟩,h₀,h₁,h₂,?_⟩
  · have pre : BeforeRoot k r v.M := roots k
    refine ⟨?_,pre.base,pre.slot,?_,?_,?_⟩
    · exact room
    · exact (keep r.slot (.inl pre.slot)).trans pre.ptr
    · intro a ha
      exact (keep (r.base+a) (.inr (.inr (by rw [pre.base]; omega)))).trans (pre.index a ha)
    · exact (keep (headerAddr k) (.inr (.inl (by fin_cases k <;> decide)))).trans pre.sep
  · intro z hlo hhi
    have low : regs ≤ 2^32 ∧ pLSlot < 2^32 ∧ 2^33 ≤ XB.mem6B ∧ 2^33 ≤ challenge 0 0 := by decide
    have sep (k : Fin 3) : z ≠ headerAddr k := by
      have hk : 2^33 ≤ headerAddr k := by fin_cases k <;> decide
      omega
    exact (keep z (.inr (.inl ⟨hlo,by omega⟩))).trans
      ((fv z (by omega) (by omega) sep).trans
        (index_below c π L s hp hq ht hs hz z (by omega) (by omega) (by omega)))

end Packed674.Machine

end ScopePackedExtInit

section ScopePackedBEEPFrontProject


namespace Packed674.BEEP
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm6.Balanced
open LeanVM.Parameters LeanVM.Protocol.Whir Lvm6.Subfield32.Fast Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7000
open Machine

def sumFour (f : Nat → FE2) (r scale : FE2) : FE2 := Id.run do
  let mut total : FE2 := 0
  let mut power : FE2 := 1
  for k in [:4] do
    total := total + power * f k
    power := power * r
  return total * scale

theorem sumFour_eq (f : Nat → FE2) (r scale : FE2) :
    (sumFour f r scale).toE2 = ∑ k : Fin 4, r.toE2 ^ k.val * (scale.toE2 * (f k.val).toE2) := by
  simp only [sumFour,Id.run,Std.Legacy.Range.forIn_eq_forIn_range',
    List.forIn_pure_yield_eq_foldl,pure_bind,Fin.sum_univ_four]
  change ((0+1*f 0+1*r*f 1+1*r*r*f 2+1*r*r*r*f 3)*scale).toE2 =
    r.toE2^0*(scale.toE2*(f 0).toE2)+r.toE2^1*(scale.toE2*(f 1).toE2)+
    r.toE2^2*(scale.toE2*(f 2).toE2)+r.toE2^3*(scale.toE2*(f 3).toE2)
  simp only [FE2.toE2_add,FE2.fe2_mul_eq,FE2.toE2_zero,FE2.toE2_one]
  ring

theorem project_spec (dot : Dot7) (cl : FClaim) (ok : DotAgrees dot cl)
    (h : Ring.Claim.Mle 21 cl.dec) (eq : Equation)
    (len : eq.alphas.toList.length = 12) (size : 128 ≤ eq.poly.size) :
    (projectWith dot eq).toE2 =
      ∑ i : Idx, (∑ k : Fin 4, eq.lambda.toE2 ^ k.val * column (frontWord cl) i k) *
        (kernel eq.alphas.toList i.val * highE eq.poly (i.val/4096)) := by
  have formula : projectWith dot eq =
      sumFour (frontComponent dot eq.alphas.toList eq.poly) eq.lambda dualCoordinates.2.2 := rfl
  rw [formula,sumFour_eq]
  simp_rw [component_at dot cl ok h _ len _ size,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_mul]
  apply sum_congr rfl
  intro k _
  simp only [mul_assoc]

end
end Packed674.BEEP

end ScopePackedBEEPFrontProject

section ScopePackedBEEPFrontClaim



namespace Packed674.BEEP
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm6.Balanced
open LeanVM.Parameters LeanVM.Protocol.Whir Lvm6.Subfield32.Fast Finset
open Lvm6.Inner4Ary.Asm (tiPure4 tiLeaf4Copy1)
open Lvm6.PhB Lvm6.Tower32
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 7000

theorem typed_mle (a b : Lvm6.Ty.TInst6) (o : PhB.OutB) :
    ∀ c ∈ claimsOnStackB a b o, Ring.Claim.Mle 21 c := by
  intro c hc
  simp only [claimsOnStackB,List.mem_singleton] at hc
  subst c
  apply (multiaffine_iff_mle 21 _).mp
  exact liftTower_multiaffine 20 _
    ((((isMA_regClaimB a b .com _ _ _ 0 20).add (isMA_regClaimB a b .sflat _ _ _ 0 20)).add
      (isMA_regClaimB a b .sigma _ _ _ 0 20) |>.add (isMA_regClaimB a b .ks _ _ _ 0 20)).multiaffine)

def frontClaimOf (x : Hdr) (sp : VBMulti.SpPairBF) (o : OutBF) (μ : FE2)
    (ts : List FE2) (ds : List Digest) : FClaim :=
  claimOfBHF (frobBundleOfF (sp.sp1,sp.sp2) o μ ts) (tyFfastB x o) (ringOutB1F ds)

theorem frontClaimOf_mle (x : Hdr) (sp : VBMulti.SpPairBF) (o : OutBF) (μ : FE2)
    (ts : List FE2) (ds : List Digest) (reg : regChkB tiPure4 tiLeaf4Copy1 = true) :
    Ring.Claim.Mle 21 (frontClaimOf x sp o μ ts ds).dec := by
  rw [frontClaimOf,claimOfBHF_dec,frobBundleOfF_dec,tyFfastB,claimsBFF_eq _ _ reg,claimsBF_dec]
  exact claimOfBH_mleV 21 _ _ _ (frobBundleOf_ma _ _ _ _) (typed_mle _ _ _)

theorem factored_agrees (x : Hdr) (sp : VBMulti.SpPairBF) (o : OutBF) (μ : FE2)
    (ts : List FE2) (ds : List Digest) :
    let r := ringOutB1F ds
    DotAgrees (Front.factored sp o μ r.1.1 r.1.2 r.2) (frontClaimOf x sp o μ ts ds) := by
  intro r lo hi vs hlo hhi
  have h := Front.factored_eq sp o μ ts r.1.1 r.1.2 r.2 x lo hi vs.toList hlo hhi
  rw [Array.toArray_toList] at h
  exact h
end
end Packed674.BEEP

end ScopePackedBEEPFrontClaim

section ScopePackedExtInitScan



namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm.FS Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive.DensePruning DomainLog
open RowFold (Challenges)
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 550000

-- The terminal pipeline scans layer 2 before building the sorted index.
-- Its domain survives setup, and the unused domains still have zero flags.
theorem initStage_scan (c : Digest) (π front : Proof) (L : Log) {e : BEEP.Execution}
    (hp : π.size ≤ 8*outCap) (hq : ∀ x ∈ L, x.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64)
    (len : 19638 ≤ π.size) (clean : ¬ FullBad L) (expanded : Front.expand π = some front)
    (hist : Chain.HistoryAt L (Chain.virtual π front) π e) :
    let s := semXIR (crTape c π L) (scan 2) (initStFinal (extractorInput c π L))
    let t := semXIR (crTape c π L) initStage s
    X.Inv t.M ∧ (∃ r : Reader c π L, r.cutoff = L.length-1 ∧ ∀ k, BeforeRoot k r t.M) ∧
    Challenges 0 e.first.block.challenges t.M ∧ Challenges 1 e.middle.block.challenges t.M ∧
    Challenges 2 e.last.challenges t.M ∧
    (∀ j : Position 2, DomainLog.point t.M 2 j.val = ((tree 2).point j.val).runLog L) ∧
    (∀ k : Fin 3, k.val < 2 → ∀ g < groups k.val, rd t.M (DomainLog.slot k.val g + 4) = 0) := by
  let I := crTape c π L
  let x := extractorInput c π L
  let initialState := initStFinal x
  let s := semXIR I (scan 2) initialState
  obtain ⟨hi,hz,h0⟩ := initial_spec x
  have inv : X.Inv s.M := inv_sem I (scan_static 2).1 hi
  have sz : XB.mem6B + mpwX * x.length ≤ s.M.size := by
    unfold s; rw [size_sem]; exact (initStFinal_size x).ge
  obtain ⟨ok,⟨r,cut,roots⟩,a,b,d,f⟩ := initStage_sem c π front L s hp hq ht inv sz len clean expanded hist
  refine ⟨ok,⟨r,cut,roots⟩,a,b,d,fun j => (f.points 2 j).trans ?_,?_⟩
  · refine scan_exact r (by unfold outCap at hp; omega) hist.first.state.unique initialState hi hz ?_ j
    intro g _
    exact h0 _ (by unfold DomainLog.slot DomainLog.base regs; omega)
  · intro k hk g hg
    have hg' := lt_of_lt_of_le hg (groups_le _)
    have h : 2^32 ≤ DomainLog.slot k.val g + 4 ∧ DomainLog.slot k.val g + 4 < base 2 := by
      unfold DomainLog.slot DomainLog.base; omega
    have hr : regs ≤ DomainLog.slot k.val g + 4 := le_trans (by decide) h.1
    exact (f _ h.1 (lt_trans h.2 (by decide))).trans
      ((scan_frame I initialState hi hz (by decide : 2 < 3) ⟨hr,.inl h.2⟩).trans (h0 _ hr))

end Packed674.Machine

end ScopePackedExtInitScan

section ScopePackedBEEPFrontWeight


namespace Packed674.BEEP
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm6.Balanced
open LeanVM.Parameters LeanVM.Protocol.Whir Lvm6.Subfield32.Fast Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7000
open Machine
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Basis

-- Keep the linear-map laws generic so kernel reduction never enumerates the base grid.
def weightedLanes {ι : Type} [Fintype ι] (g : ι → Weight) (f : ι → E2) : Weight where
  toFun T := ∑ i : ι, f i * g i T
  map_add' := by
    intro x y
    simp only [map_add,mul_add,sum_add_distrib]
  map_smul' := by
    intro r x
    simp only [map_smul,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem weightedLanes_apply {ι : Type} [Fintype ι] (g : ι → Weight) (f : ι → E2) (T : Tup E2 4) :
    weightedLanes g f T = ∑ i : ι, f i * g i T := rfl

def combineLanes (f : Idx → E2) : Weight :=
  weightedLanes (fun i : Idx => laneCoefficient 4 15 (i.val%16) (i.val/16)) f

def frontWeight (w : Addr → E2) (r : E2) : Weight :=
  combineLanes (fun i => ∑ k : Fin 4, r ^ k.val * column w i k)

theorem frontWeight_apply (w : Addr → E2) (r : E2) (T : Tup E2 4) :
    frontWeight w r T = ∑ i : Idx, (∑ k : Fin 4, r ^ k.val * column w i k) *
      laneCoefficient 4 15 (i.val%16) (i.val/16) T := by
  rw [frontWeight,combineLanes,weightedLanes_apply]

theorem frontWeight_eval (w : Addr → E2) (r : E2) (T : Tup E2 4) :
    frontWeight w r T =
      ∑ i : Idx, (∑ k : Fin 4, r ^ k.val * column w i k) * stackPacked T i := by
  rw [frontWeight_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [stackPacked,interleaved_eq,show bits 0 = 15 from rfl]

theorem front_ignores (w : Addr → E2) (r : E2) : Ignores 15 (frontWeight w r) := by
  intro v a
  rw [frontWeight_apply,frontWeight_apply]
  refine sum_congr rfl fun i _ => ?_
  have hi : i.val/16 < 2^15 := by have hi : i.val < 524288 := i.isLt; omega
  rw [lane_inverse 15 (by decide) (by decide) _ _ _ _ hi,
    lane_exact 15 (by decide) _ _ _ _ hi]

theorem woven_kernel (a : Block) (v : Nat → E2) (i : Nat) :
    woven a.alphas v i = kernel a.alphas i * v (i/16) := by
  rw [woven,← kernel_mod a.alphas i,show a.alphas.length = 4 from rfl,
    lane_kernel a.alphas (by rfl)]
  rfl

theorem lane_view (a b c : Block) (poly : Array FE2) (i : Idx) :
    laneCoefficient 4 15 (i.val%16) (i.val/16)
      (fun x => laneProduct a.alphas x • baseView b c poly) =
    kernel (a.alphas ++ b.alphas ++ c.alphas) i.val * highE poly (i.val/4096) := by
  have hi : i.val/16 < 2^15 := by have hi : i.val < 524288 := i.isLt; omega
  rw [baseView,show 4+(4+7) = 15 from rfl]
  rw [lane_exact 15 (by decide) _ (laneProduct a.alphas) _ _ hi]
  change woven a.alphas (woven b.alphas (woven c.alphas (highE poly))) i.val = _
  rw [woven_kernel,woven_kernel,woven_kernel,kernel_append,kernel_append,
    List.length_append,show a.alphas.length = 4 from rfl,show b.alphas.length = 4 from rfl,
    Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,show (16:Nat)*16*16=4096 from rfl,
    show (2:Nat)^4=16 from rfl,show (2:Nat)^(4+4)=16*16 from rfl,mul_assoc,mul_assoc]
end
end Packed674.BEEP

end ScopePackedBEEPFrontWeight

section ScopePackedBEEPFrontCapture


namespace Packed674.BEEP
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm6.Balanced
open LeanVM.Parameters LeanVM.Protocol.Whir Lvm6.Subfield32.Fast Finset
open Lvm6.Inner4Ary.Asm (tiPure4 tiLeaf4Copy1)
open Lvm6.PhB Lvm6.Tower32
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 7000
open Lvm.FS Lvm.Replay

open Lvm6.CompactB

-- A proof-only parser for the same fast front that retains the batched
-- stack claim rather than discarding its weight.
def frontWitness (x : Hdr) : VF (FClaim × Dot7) :=
  VF.bind (VBMulti.fSpCaller6MultiBF 12) fun sp =>
  VF.bind (fTypedProgBBDHdr pbPure4 pbLeaf4 onesPure4 onesLeaf4 ksConstPiecesPure4
    ksConstPiecesLeaf4 phiFastInner4Pair phiFastInner4PairG x) fun o =>
  VF.bind (fE2Sample 2) fun μ =>
  VF.bind (fE2Reads 31) fun ts =>
  VF.guard (decide (Params17BS.admitsT ((P17B.J₀ + 1) * P17B.L₀) Params17BS.batchT = true ∧
      Params17BS.batchT ≤ 2 ^ 64)) <|
  VF.bind fSample fun _ =>
  VF.bind fRead fun _ =>
  VF.bind (fSamples 13) fun ds =>
  VF.guard (powHeadT Params17BS.batchT ds) <|
  let r := ringOutB1F ds
  let fb := frobBundleOfF (sp.sp1,sp.sp2) o μ ts
  let cl := claimOfBHF fb (tyFfastB x o) r
  let dot := Front.factored sp o μ r.1.1 r.1.2 r.2
  VF.pure (cl,dot)

def Observes (v : VF (FE2 × Dot7)) (w : VF (FClaim × Dot7)) : Prop :=
  ∀ pi acc rest t dot, v pi acc = some ((t,dot),rest) →
    ∃ cl, w pi acc = some ((cl,dot),rest) ∧ cl.v = t ∧ DotAgrees dot cl ∧ Ring.Claim.Mle 21 cl.dec

theorem Observes.bind {A : Type} {f : VF A} {g : A → VF (FE2 × Dot7)} {k : A → VF (FClaim × Dot7)}
    (h : ∀ a, Observes (g a) (k a)) : Observes (VF.bind f g) (VF.bind f k) := by
  intro pi acc rest t dot run
  obtain ⟨⟨a,mid⟩,read,tail⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨cl,continuation,ok⟩ := h a pi mid rest t dot tail
  exact ⟨cl,Option.bind_eq_some_iff.mpr ⟨(a,mid),read,continuation⟩,ok⟩

theorem Observes.guard {b : Bool} {v : VF (FE2 × Dot7)} {w : VF (FClaim × Dot7)}
    (h : Observes v w) : Observes (VF.guard b v) (VF.guard b w) := by
  cases b
  · intro pi acc rest t dot run; contradiction
  · exact h

theorem witness_observes (x : Hdr) (reg : regChkB tiPure4 tiLeaf4Copy1 = true) :
    Observes (Front.frontClaim x) (frontWitness x) := by
  unfold Front.frontClaim frontWitness
  refine Observes.bind fun sp => Observes.bind fun o => Observes.bind fun μ =>
    Observes.bind fun ts => Observes.guard (Observes.bind fun _ => Observes.bind fun _ =>
    Observes.bind fun ds => Observes.guard ?_)
  intro pi acc rest t dot h
  simp only [VF.pure,Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨⟨rfl,rfl⟩,rfl⟩ := h
  exact ⟨frontClaimOf x sp o μ ts ds,rfl,rfl,factored_agrees x sp o μ ts ds,
    frontClaimOf_mle _ _ _ _ _ _ reg⟩

end
end Packed674.BEEP

end ScopePackedBEEPFrontCapture

section ScopePackedExtCascadeFrame



namespace Packed674.Machine.Cascade
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced RowFold Adaptive.DensePruning Layer DomainLog
open LeanVM.Parameters LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

variable {c : Digest} {π : Proof} {L : Log} {r : Reader c π L} {e : BEEP.Execution}
  {M N : Mem} {n m : Nat} {k : Fin 3}

-- n unread headers and m unscanned domains remain in reverse execution order.
def Held (n m z : Nat) : Prop :=
  z = pLSlot ∨ XB.mem6B ≤ z ∨ (2^32 ≤ z ∧ z < DomainLog.base m) ∨
    (headerAddr 0 ≤ z ∧ z < headerAddr 0 + 8*n) ∨
    (challenge 0 0 ≤ z ∧ z < RowFold.coeffBase)

def Fixed (n m : Nat) (M N : Mem) := ∀ z, Held n m z → rd N z = rd M z

def Clear (k : Fin 3) (M : Mem) :=
  ∀ g < groups k.val, rd M (DomainLog.slot k.val g + 4) = 0

def Points (k : Fin 3) (L : Log) (M : Mem) :=
  ∀ j : Position k, DomainLog.point M k.val j.val = ((tree k).point j.val).runLog L

structure Carry (n m : Nat) (r : Reader c π L) (e : BEEP.Execution) (M : Mem) : Prop where
  mem : XB.mem6B ≤ M.size
  roots : ∀ i : Fin 3, i.val < n → BeforeRoot i r M
  clear : ∀ i : Fin 3, i.val < m → Clear i M
  first : Challenges 0 e.first.block.challenges M
  middle : Challenges 1 e.middle.block.challenges M
  last : Challenges 2 e.last.challenges M

theorem Held.bounds {z : Nat} (a : Held n m z) (hn : n ≤ 3) (hm : m ≤ 3) :
    regs ≤ z ∧ (z < RowFold.coeffBase ∨ XB.mem6B ≤ z) ∧ Persistent z := by
  unfold Held at a
  unfold Persistent
  have b : regs ≤ pLSlot ∧ pLSlot < 2^32 ∧ 2^32 < Rows.countAddr ∧
      DomainLog.base 3 ≤ Rows.countAddr ∧ Rows.positions+65554 ≤ headerAddr 0 ∧
      headerAddr 0 + 24 ≤ challenge 0 0 ∧ challenge 0 0 < RowFold.coeffBase ∧
      Rows.countAddr < headerAddr 0 ∧ Rows.countAddr < RowFold.coeffBase ∧ RowFold.coeffBase ≤ Samples.base ∧
      Samples.base < XB.mem6B := by decide
  unfold DomainLog.base at a b
  omega

theorem Fixed.challenges {cs : Array (FE2 × FE2)} (f : Fixed n m M N)
    (a : Challenges k cs M) : Challenges k cs N := by
  refine ⟨a.1,fun j hj => ?_⟩
  have lo : challenge 0 0 ≤ challenge k j := by unfold challenge; simp; omega
  have hi : challenge k j + 3 < RowFold.coeffBase := by
    unfold challenge RowFold.coeffBase
    have := k.isLt
    have lim : rounds k = 4 := by fin_cases k <;> decide
    omega
  have h (z : Nat) (l : challenge k j ≤ z) (u : z ≤ challenge k j + 3) :=
    f z (.inr (.inr (.inr (.inr ⟨by omega,by omega⟩))))
  exact ⟨(rdE2_of_frame (h _ (by omega) (by omega)) (h _ (by omega) (by omega))).trans (a.2 j hj).1,
    (rdE2_of_frame (h _ (by omega) (by omega)) (h _ (by omega) (by omega))).trans (a.2 j hj).2⟩

theorem Carry.keep {n' m' : Nat} (a : Carry n m r e M) (hn : n' ≤ n) (hm : m' ≤ m)
    (sz : N.size = M.size) (f : Fixed n' m' M N) : Carry n' m' r e N := by
  have hz : XB.mem6B ≤ N.size := sz.symm ▸ a.mem
  refine ⟨hz,?_,?_,f.challenges a.first,f.challenges a.middle,f.challenges a.last⟩
  · intro l hl
    have p := a.roots l (hl.trans_le hn)
    refine ⟨hz,p.base,p.slot,(f _ (.inl p.slot)).trans p.ptr,?_,?_⟩
    · intro i hi
      exact (f _ (.inr (.inl (by rw [p.base]; omega)))).trans (p.index i hi)
    · exact (f _ (.inr (.inr (.inr (.inl (by unfold headerAddr; simp; omega)))))).trans p.sep
  · intro l hl g hg
    have hg' := hg.trans_le (groups_le _)
    exact (f _ (.inr (.inr (.inl (by unfold DomainLog.slot DomainLog.base; omega))))).trans
      (a.clear l (hl.trans_le hm) g hg)

theorem Carry.retain (a : Carry k.val k.val r e M) (sz : N.size = M.size)
    (h : Retains M N) : Carry k.val k.val r e N :=
  a.keep le_rfl le_rfl sz fun z hz => h z (hz.bounds k.isLt.le k.isLt.le).2.2

end Packed674.Machine.Cascade

end ScopePackedExtCascadeFrame

section ScopePackedBEEPFrontBatch


namespace Packed674.BEEP
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm6.Balanced
open LeanVM.Parameters LeanVM.Protocol.Whir Lvm6.Subfield32.Fast Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7000
open Machine
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Basis

def stackValue (z : Idx → E2) (w : Addr → E2) :=
  ∑ i : Addr, w i * ofK2 (Packed674.decode z i)

def mixAnswers (v : ByteArray) (i : Nat) := (readE v (16*i)).toE2

def firstBatch (t : E2) (v : ByteArray) (r : E2) :=
  ∑ k, inferred sigma t (mixAnswers v 0) (mixAnswers v 1) (mixAnswers v 2) k * r ^ k.val

def mixLoss (T : Tup E2 4) (w : Addr → E2) (t : E2) (v : ByteArray) : Finset (Fin 1 → E2) :=
  if t = stackValue (stackPacked T) w then ∅ else
    (univ.filter fun r : E2 => firstBatch t v r = frontWeight w r T).image (fun r _ => r)

theorem mixLoss_bound (T : Tup E2 4) (w : Addr → E2) (t : E2) (v : ByteArray) :
    (mixLoss T w t v).card ≤ 3 := by
  rw [mixLoss]
  split
  · simp
  next h =>
    refine card_image_le.trans ?_
    simp_rw [firstBatch,frontWeight_eval]
    exact decoded_batch_bound _ _ _ _ _ _ h

theorem mixLoss_price (T : Tup E2 4) (w : Addr → E2) (t : E2) (v : ByteArray) :
    (mixLoss T w t v).card * 2^128 ≤ 4 * (2^128)^1 :=
  (Nat.mul_le_mul_right _ (mixLoss_bound T w t v)).trans (by decide)

theorem stack_holds (z : Idx → E2) (cl : FClaim)
    (value : cl.v.toE2 = stackValue z (frontWord cl)) :
    Ring.Claim.Holds 21 cl.dec (fun u => stackOf z (bitsToNat u)) := by
  unfold Ring.Claim.Holds
  rw [show cl.dec.2 = cl.v.toE2 from rfl,value,stackValue]
  refine Fintype.sum_equiv (bitsEquiv 21) _ _ fun u => ?_
  have eq : laneBits 21 (bitsEquiv 21 u).val = u := by
    apply (bitsEquiv 21).injective
    exact Fin.ext ((bitsEquiv_val _).trans (lane_number 21 _ (bitsEquiv 21 u).isLt))
  have decoded (i : Addr) : stackOf z i.val = Packed674.decode z i := by
    rw [stackOf,dite_eq_left i.isLt]
  rw [frontWord,eq]
  dsimp only
  rw [← bitsEquiv_val,decoded]

end
end Packed674.BEEP

end ScopePackedBEEPFrontBatch

section ScopePackedBEEPFrontFinish


namespace Packed674.BEEP
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm6.Balanced
open LeanVM.Parameters LeanVM.Protocol.Whir Lvm6.Subfield32.Fast Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7000
open Machine
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Basis
open Wire

theorem extract_high (p : Array FE2) (hp : 128 ≤ p.size) (j : Nat) (hj : j < 128) :
    highE (p.extract 0 128) j = highE p j := by
  rw [highE,highE,getElem!_pos _ _ (by rw [Array.size_extract]; omega),
    Array.getElem_extract,getElem!_pos p j (by omega)]
  simp only [Nat.zero_add]

namespace Execution
variable {L : Log} {c : Cursor} {target : FE2} {initial : Digest × Array Packed674.Sample}
    {eq : Equation} {e : Execution}

theorem Run.front (run : e.Run L c target initial eq) {dot : Dot7} {cl : FClaim}
    (ok : DotAgrees dot cl) (mle : Ring.Claim.Mle 21 cl.dec)
    (test : (projectWith dot eq == eq.required) = true) :
    projected e.first.block (frontWeight (frontWord cl) eq.lambda.toE2)
      (baseView e.middle.block e.last e.poly) = eq.required.toE2 := by
  have hp : 128 ≤ e.poly.size := by unfold poly; rw [run.last.size]; decide
  have size : 128 ≤ eq.poly.size := by rw [run.low,Array.size_extract]; omega
  have len : eq.alphas.toList.length = 12 := by rw [run.all_alphas]; simp [Block.alphas]
  have result := project_spec dot cl ok mle eq len size
  rw [eq_of_beq test,run.all_alphas,run.low] at result
  rw [result,projected_expand]
  rw [frontWeight_apply]
  refine sum_congr rfl fun i _ => ?_
  have hi : i.val/4096 < 128 := by have hi : i.val < 524288 := i.isLt; omega
  rw [lane_view,extract_high _ hp _ hi]

end Execution
end
end Packed674.BEEP

end ScopePackedBEEPFrontFinish

section ScopePackedBEEPFrontRead


namespace Packed674.BEEP
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm6.Balanced
open LeanVM.Parameters LeanVM.Protocol.Whir Lvm6.Subfield32.Fast Finset
open Lvm6.Inner4Ary.Asm (tiPure4 tiLeaf4Copy1)
open Lvm6.PhB Lvm6.Tower32
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 7000
open Lvm.FS Lvm.Replay

theorem read_front {x : Hdr} {pi : ByteArray} {tr : List NV} {target : FE2} {dot : Dot7}
    (reg : regChkB tiPure4 tiLeaf4Copy1 = true)
    (h : Front.frontClaim x pi tr = some ((target,dot),[])) :
    ∃ cl : FClaim, cl.v = target ∧ DotAgrees dot cl ∧ Ring.Claim.Mle 21 cl.dec := by
  obtain ⟨cl,_,facts⟩ := witness_observes x reg pi tr [] target dot h
  exact ⟨cl,facts⟩

end
end Packed674.BEEP

end ScopePackedBEEPFrontRead

section ScopePackedBEEPFrontSpec


namespace Packed674.BEEP
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Ring Lvm6.Balanced
open LeanVM.Parameters LeanVM.Protocol.Whir Lvm6.Subfield32.Fast Finset
open Lvm6.Inner4Ary.Asm (tiPure4 tiLeaf4Copy1 guardInner4All)
open Lvm6.PhB Lvm6.Tower32
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
open Lvm.FS Lvm.Replay
open LeanVM.Protocol.Compile hiding Proof Bytes Word

def frontProgram (x : Hdr) : VerifierProgram StackClaim6 :=
  let i := iBdep x
  SPB.spongeBodyB >>= fun sp =>
  PhB.typedProgB i.Ti0 i.Ti1 i.pwA i.pwB i.acc >>= fun o =>
  ProgB.frobEndB sp o >>= fun fb =>
  ProgB.ringPhaseB P17B fb (tyCdep x o)

def frontFast (x : Hdr) : VF FClaim :=
  let i := iBdep x
  VF.bind fSpongeBodyB fun sp =>
  VF.bind (fTypedProgB i.Ti0 i.Ti1 phiFastPure4 phiFastLeaf4 i.pwA i.pwB
    (i.acc.1.map FE2.ofE2,FE2.ofE2 i.acc.2)) fun o =>
  VF.bind (fFrobEndB sp o) fun fb =>
  fRingPhaseB P17B fb (tyFfastB x o)

theorem tw_front (x : Hdr) (flag : Lvm6.V.flagB = true) :
    TwinF FClaim.dec (frontProgram x) (frontFast x) := by
  unfold Lvm6.V.flagB at flag
  simp only [Bool.and_eq_true] at flag
  obtain ⟨⟨⟨⟨⟨⟨hg,_⟩,reg⟩,kc₀⟩,kc₁⟩,_⟩,_⟩ := flag
  have hi := instOkB_dep_fast hg kc₀ kc₁ x
  unfold frontProgram frontFast
  dsimp only
  refine tw_bind tw_spongeBodyB fun sp => ?_
  have hT := tw_typedProgB hi.ok0 hi.lay0 hi.kc0 hi.ok1 hi.lay1 hi.kc1 hi.phi0 hi.phi1
    (iBdep x).pwA (iBdep x).pwB ((iBdep x).acc.1.map FE2.ofE2, FE2.ofE2 (iBdep x).acc.2) (iBdep x).acc
    (by rw [map_toE2_ofE2, FE2.toE2_ofE2])
  refine tw_bind hT fun o => tw_bind (tw_frobEndB sp o) fun fb => ?_
  have eq : (tyFfastB x o).map FClaim.dec = tyCdep x (outBD o) := by
    rw [tyFfastB,claimsBFF_eq _ _ reg]
    exact tyFdep_dec x o
  rw [← eq]
  exact tw_ringPhaseB P17B fb (tyFfastB x o)

end
end Packed674.BEEP

end ScopePackedBEEPFrontSpec
