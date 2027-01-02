import SharedScan
import OpeningTrace76Keys
section
namespace Lvm6.Balanced.JointScan
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.CompactB Lvm6.X
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 10000
theorem wide_slot_bounds {l g : Nat} (hl : l < 3) (hg : g < 5898240) :
    regs ≤ slot l g ∧ slot l g + 5 ≤ base (l+1) ∧ base (l+1) ≤ XB.mem6B := by
  unfold slot base regs XB.mem6B
  omega
theorem wide_put_sem (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    {l g n : Nat} (hl : l < 3) (hg : g < 5898240) (hn : n ≤ 5) (h : rd s.M 212 = toWord g) :
    (semXIR I (put l n) s).o = s.o ∧
    ∀ i, i ≠ cTmp → i ≠ 220 → i ≠ 221 →
      rd (semXIR I (put l n) s).M i =
        if slot l g ≤ i ∧ i < slot l g+n then rd s.M (source (i-slot l g)) else rd s.M i := by
  obtain ⟨hlow,hhigh,hmem⟩ := wide_slot_bounds hl hg
  induction n with
  | zero =>
    exact ⟨rfl,fun i _ _ _ => by simp [put,semXIR,runPrims]⟩
  | succ n ih =>
    obtain ⟨ho,hr⟩ := ih (by omega)
    let t := semXIR I (put l n) s
    let u := semXIR I (.blk (address l n)) t
    have ht : Inv t.M := inv_sem I (wf_put l n) hs
    have hu : Inv u.M := inv_sem I (by simp [WF,address,Prim.dst]) ht
    have he : rd u.M = kcEval (address l n) (rd t.M) :=
      kc_blk_rd (by simp [address,Prim.dst]) I t ht.1
    have hf (i : Nat) (hi : i ≠ 220) (hj : i ≠ 221) : rd u.M i = rd t.M i := by
      rw [he]; simp [address,kcEval,kcStep,upd,hi,hj]
    have hreg (i : Nat) (hi : i < regs) (hj : i ≠ cTmp) (hk : i ≠ 220) (hm : i ≠ 221) :
        rd t.M i = rd s.M i := by
      rw [hr i hj hk hm,ite_eq_right_iff.mpr (by intro hp; omega)]
    have haddr : rd u.M 220 = toWord (slot l g+n) := by
      have hh := (hreg 212 (by decide) (by decide) (by decide) (by decide)).trans h
      rw [he]
      simp [address,kcEval,kcStep,upd,XOp.eval,hh,slot,toWord,← BitVec.ofNat_mul,← BitVec.ofNat_add]
      congr 1
      omega
    have hv : source n < 220 ∧ source n ≠ cTmp := by unfold source cOne cTmp; split <;> omega
    have hz' : slot l g+n < u.M.size := by
      unfold u t; rw [size_sem,size_sem]; omega
    have hb : slot l g+n < 2^64 := by unfold XB.mem6B at hmem; omega
    rw [put,semXIR_seq,semXIR_seq]
    refine ⟨?_, ?_⟩
    · simp only [semXIR, ho]
    intro i hi hj hk
    have str (x : St) : (semXIR I (.store 220 (source n)) x).M = storeM x.M 220 (source n) := rfl
    rw [str]
    rw [rd_storeM hu haddr (by omega) hb hz' (by decide) hv.2 hi,
      hf i hj hk,hf (source n) (by omega) (by omega),
      hreg _ (by unfold regs; omega) hv.2 (by omega) (by omega),hr i hi hj hk]
    split_ifs <;> first | rfl | omega | (subst i; simp)
end Lvm6.Balanced.JointScan
end
section
namespace Lvm6.Balanced.PublicRows
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.CompactB Rows
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000
variable {l : Fin 3} (x : Fin (Packed674.Opening76Domain.domainSize l) → Word) (ok : Fin (Packed674.Opening76Domain.domainSize l) → Bool)
def chosen (j : Nat) := Select.pick x ok ((List.finRange _).take j) (quota l)
theorem chosen_bound (j : Nat) : (chosen x ok j).length ≤ quota l := by
  simp [chosen,Select.pick]
theorem chosen_next (j : Nat) (hj : j < Packed674.Opening76Domain.domainSize l) :
    let i : Fin (Packed674.Opening76Domain.domainSize l) := ⟨j,hj⟩
    let a := chosen x ok j
    chosen x ok (j+1) =
      if ok i = true ∧ a.length < quota l ∧ x i ∉ a.map x then a ++ [i] else a := by
  unfold chosen
  rw [List.take_succ_eq_append_getElem (by simpa using hj),List.getElem_finRange]
  exact Select.pick_append x ok _ _ _
def cursor : Nat := 195
def beginScan (l : Fin 3) : XIR := .blk [.const cursor 0,.const 197 (toWord (Packed674.Opening76Domain.domainSize l))]
def advance : XIR := .blk [.op .add cursor cursor cOne]
def step (l : Fin 3) (takeRow : XIR) : XIR := .seq takeRow advance
def scanRows (l : Fin 3) (takeRow : XIR) : XIR :=
  .seq (beginScan l) (.loopK 196 197 (toWord (Packed674.Opening76Domain.domainSize l)) (step l takeRow))
theorem count_lt (l : Fin 3) : Packed674.Opening76Domain.domainSize l < 2^64 := by fin_cases l <;> decide
theorem advance_sem (I : Array Word) (s : St) (hs : Inv s.M) {j : Nat}
    (hj : rd s.M cursor = toWord j) :
    let v := decS 196 (semXIR I advance s)
    Inv v.M ∧ rd v.M cursor = toWord (j+1) ∧
    ∀ k, k < regs → k ≠ 196 → k ≠ cursor → rd v.M k = rd s.M k := by
  have hw : WF advance := by simp [advance,WF,Prim.dst,cursor]
  have hone : rd s.M cOne = toWord 1 := hs.2 0 (by decide)
  refine ⟨inv_decS (inv_sem I hw hs) (by decide),?_,?_⟩
  · rw [rd_decS (by decide),advance,kc_blk_rd (by simp [Prim.dst,cursor]) I s hs.1]
    simp [kcEval,kcStep,upd,XOp.eval,hj,hone,toWord_add]
  · intro k hr he hk
    rw [rd_decS (Ne.symm he)]
    exact frame I _ s hw hs k hr (by simp [advance,Writes,Prim.dst,Ne.symm hk])
def Stable (P : Nat → Mem → Prop) : Prop :=
  ∀ j M N, P j M → N.size = M.size → rd N 209 = rd M 209 →
    (∀ k, regs ≤ k → rd N k = rd M k) → P j N
theorem scan_run (I : Array Word) (l : Fin 3)
    (a : XIR) (ha : WF a) (hc : ¬ Writes a cursor)
    (P : Nat → Mem → Prop) (stable : Stable P)
    (consume : ∀ j (v : St), j < Packed674.Opening76Domain.domainSize l → Inv v.M → P j v.M → rd v.M cursor = toWord j →
      P (j+1) (semXIR I a v).M)
    (s : St) (hs : Inv s.M) (h0 : P 0 s.M) :
    let v := semXIR I (scanRows l a) s
    Inv v.M ∧ P (Packed674.Opening76Domain.domainSize l) v.M ∧ rd v.M cursor = toWord (Packed674.Opening76Domain.domainSize l) := by
  let u := semXIR I (beginScan l) s
  have hw : WF (beginScan l) := by simp [beginScan,WF,Prim.dst,cursor]
  have hu : Inv u.M := inv_sem I hw hs
  have hu' : rd u.M 197 = toWord (Packed674.Opening76Domain.domainSize l) ∧ rd u.M cursor = toWord 0 := by
    unfold u beginScan
    rw [kc_blk_rd (by simp [Prim.dst,cursor]) I s hs.1]
    simp [kcEval,kcStep,upd,cursor,toWord_zero']
  let Q : Nat → St → Prop := fun j v => Inv v.M ∧ P j v.M ∧ rd v.M cursor = toWord j
  change Q (Packed674.Opening76Domain.domainSize l) (semXIR I (scanRows l a) s)
  rw [scanRows,semXIR_seq]
  refine loopK_run I (c := 196) (n := 197) (step l a) Q u hu (by decide)
    (by decide) (by decide) hu'.1 (count_lt l) ?_ ?_
  · dsimp only [Q]
    refine ⟨inv_entryK hu (by decide),stable 0 s.M (entryK 196 197 (toWord (Packed674.Opening76Domain.domainSize l)) u.M) h0 (by simp [u]) ?_ ?_,?_⟩
    · exact (entryK_frame (c := 196) (n := 197) (K := toWord (Packed674.Opening76Domain.domainSize l)) u.M (by decide) (by decide)).trans
        (frame I _ s hw hs 209 (by decide) (by simp [beginScan,Writes,Prim.dst,cursor]))
    · intro k hk
      unfold regs at hk
      exact (entryK_frame (c := 196) (n := 197) (K := toWord (Packed674.Opening76Domain.domainSize l)) u.M (by omega) (by unfold cTmp; omega)).trans
        (hframe I (beginScan l) s (by simp [beginScan,Lo,Prim.dst,cursor,regs]) k hk)
    · exact (entryK_frame (c := 196) (n := 197) (K := toWord (Packed674.Opening76Domain.domainSize l)) u.M (by decide) (by decide)).trans hu'.2
  · intro j w hj hq
    dsimp only [Q] at hq ⊢
    obtain ⟨hi,hp,hpos⟩ := hq
    rw [step,semXIR_seq]
    have hnext := consume j w hj hi hp hpos
    let z := semXIR I a w
    have hz : Inv z.M := inv_sem I ha hi
    have hzj : rd z.M cursor = toWord j := (frame I _ w ha hi cursor (by decide) hc).trans hpos
    obtain ⟨hi',hj'',hk⟩ := advance_sem I z hz hzj
    change Inv (decS 196 (semXIR I advance z)).M ∧ P (j+1) (decS 196 (semXIR I advance z)).M ∧ rd (decS 196 (semXIR I advance z)).M cursor = toWord (j+1)
    refine ⟨hi',stable (j+1) z.M (decS 196 (semXIR I advance z)).M hnext (by simp) (hk 209 (by decide) (by decide) (by decide)) ?_,hj''⟩
    intro k hkr
    unfold regs at hkr
    exact (rd_decS (c := 196) (i := k) (by omega) (semXIR I advance z)).trans (hframe I advance z (by simp [advance,Lo,Prim.dst,cursor,regs]) k hkr)
end Lvm6.Balanced.PublicRows
namespace Lvm6.Balanced.PublicRows
open Rows
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.CompactB Adaptive.DensePruning
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000
def SafeProbe (a : XIR) := WF a ∧ NoLoopT a ∧ hasOut a = false ∧
  ¬ Writes a 196 ∧ ¬ Writes a cursor
def collect (l : Fin 3) (test : XIR) : XIR := .seq resetRows (scanRows l (acceptRow l test))
theorem accept_safe (l : Fin 3) {test : XIR} (h : SafeProbe test) :
    SafeProbe (acceptRow l test) ∧ sizeIR (acceptRow l test) = sizeIR test+63 ∧
    ∀ t, cost (acceptRow l test) t = cost test t + 47 + 10*quota l := by
  obtain ⟨hw,hn,ho,hc,hp⟩ := h
  obtain ⟨aw,an,ao,ac,_,az,at'⟩ := retain_static l
  have ap : ¬ Writes (retain l) cursor := by
    simp +decide [retain,seek,seekInit,seekBody,room,save,savePrep,Writes,Prim.dst,cursor]
  simp [acceptRow,SafeProbe,WF,NoLoopT,hasOut,Writes,sizeIR,cost,blkSteps,hw,hn,ho,hc,hp,
    aw,an,ao,ac,ap,az,at']
  intro t; omega
variable {l : Fin 3} (x : Fin (Packed674.Opening76Domain.domainSize l) → Word) (ok : Fin (Packed674.Opening76Domain.domainSize l) → Bool)
def ProbeOk (I : Array Word) (M : Mem) (test : XIR) : Prop :=
  ∀ (i : Fin (Packed674.Opening76Domain.domainSize l)) (v : St), Inv v.M → Outside M v.M → rd v.M cursor = toWord i.val →
    let u := semXIR I test v
    rd u.M 209 = rd v.M 209 ∧ (∀ k, regs ≤ k → rd u.M k = rd v.M k) ∧
    (rd u.M 208 ≠ 0 ↔ ok i = true) ∧ (ok i = true → rd u.M 187 = x i) ∧ rd u.M crP = toWord i.val
def Collected (M : Mem) (j : Nat) (N : Mem) : Prop := Outside M N ∧ Stores x N (chosen x ok j)
theorem collected_stable (M : Mem) : Stable (Collected x ok M) := by
  intro j A B h he hp hf
  exact ⟨h.1.trans ⟨he,hp,fun k hk _ => hf k hk⟩,stores_frame x h.2 hf⟩
theorem accept_sem (I : Array Word) (M : Mem)
    (hz : XB.mem6B ≤ M.size) {test : XIR} (safe : SafeProbe test) (good : ProbeOk x ok I M test)
    (j : Nat) (v : St) (hj : j < Packed674.Opening76Domain.domainSize l) (hv : Inv v.M) (h : Collected x ok M j v.M)
    (hp : rd v.M cursor = toWord j) :
    Collected x ok M (j+1) (semXIR I (acceptRow l test) v).M := by
  let i : Fin (Packed674.Opening76Domain.domainSize l) := ⟨j,hj⟩
  let u := semXIR I test v
  obtain ⟨he,hf,hb,hx,hpos⟩ := good i v hv h.1 hp
  have hu : Inv u.M := inv_sem I safe.1 hv
  have ht : Collected x ok M j u.M := collected_stable x ok M j v.M u.M h (size_sem I test v) he hf
  have hz' : XB.mem6B ≤ u.M.size := ht.1.1.symm ▸ hz
  change rd u.M 208 ≠ 0 ↔ ok i = true at hb
  rw [acceptRow,semXIR_seq,semXIR]
  by_cases hy : ok i = true
  · rw [ite_eq_right (hb.mpr hy)]
    refine ⟨ht.1.trans (retain_outside l I u hu hz' ht.2.1 (chosen_bound x ok j)),?_⟩
    rw [chosen_next x ok j hj]
    change Stores x (semXIR I (retain l) u).M
      (if ok i = true ∧ _ then _ else _)
    simp only [hy,true_and]
    exact retain_stores x l I u hu hz' ht.2 (chosen_bound x ok j) i (hx hy) hpos
  · have hn := not_not.mp (mt hb.mp hy)
    rw [ite_eq_left hn,empty_block]
    refine ⟨ht.1,?_⟩
    rw [chosen_next x ok j hj,ite_eq_right (fun k => hy k.1)]
    exact ht.2
theorem collect_run (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    {test : XIR} (safe : SafeProbe test) (good : ProbeOk x ok I s.M test) :
    let v := semXIR I (collect l test) s
    Inv v.M ∧ Outside s.M v.M ∧ Stores x v.M (Select.pick x ok (List.finRange _) (quota l)) := by
  let u := semXIR I resetRows s
  obtain ⟨hu,he,hc⟩ := reset_sem I s hs hz
  have h0 : Collected x ok s.M 0 u.M := by
    refine ⟨he,?_⟩
    simp [Stores,chosen,Select.pick,Select.scan]
    exact hc
  obtain ⟨hw,_,_,_,hc'⟩ := (accept_safe l safe).1
  obtain ⟨hv,⟨hout,hstore⟩,_⟩ := scan_run I l _ hw hc'
    _ (collected_stable x ok s.M) (accept_sem x ok I s.M hz safe good) u hu h0
  refine ⟨hv,hout,?_⟩
  unfold chosen at hstore
  rw [List.take_of_length_le (by simp)] at hstore
  exact hstore
end Lvm6.Balanced.PublicRows
namespace Lvm6.Balanced.PublicRows
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.CompactB Rows
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000
theorem collect_static (l : Fin 3) {test : XIR} (safe : SafeProbe test) :
    WF (collect l test) ∧ NoLoopT (collect l test) ∧ hasOut (collect l test) = false ∧
    sizeIR (collect l test) = sizeIR test + 90 ∧
    ∀ t, cost (collect l test) t = 21 + Packed674.Opening76Domain.domainSize l * (cost test t + 52 + 10*quota l) := by
  obtain ⟨⟨hw,hn,ho,hc,_⟩,hs,ht⟩ := accept_safe l safe
  simp [collect,scanRows,resetRows,step,beginScan,advance,WF,NoLoopT,hasOut,Writes,Prim.dst,
    hw,hn,ho,hc,sizeIR,cost,blkSteps,hs,ht,cursor,cTmp,regs,toNat_toWord (count_lt l)]
  constructor
  · omega
  · intro t; ring
def addresses (l : Fin 3) : List Prim :=
  [.const 188 (toWord 4),.op .divu 189 crP 188,.op .remu 190 crP 188,
   .const 191 (toWord 5),.op .mul 189 191 189,.const 191 (toWord (JointScan.base l.val)),
   .op .add 189 191 189,.op .add 190 189 190,.op .add 189 189 188]
def coordinate (l : Fin 3) : XIR := .seq (.blk (addresses l)) (.seq (.load 187 190) (.load 192 189))
theorem address_sem (l : Fin 3) (I : Array Word) (s : St) (hs : Inv s.M)
    {j : Nat} (hpos : rd s.M crP = toWord j) (hj : j < 2^64) :
    let v := semXIR I (.blk (addresses l)) s
    rd v.M 190 = toWord (JointScan.slot l.val (j/4)+j%4) ∧
    rd v.M 189 = toWord (JointScan.slot l.val (j/4)+4) := by
  dsimp only
  rw [kc_blk_rd (by simp [addresses,Prim.dst]) I s hs.1]
  simp [addresses,kcEval,kcStep,upd,show crP ≠ 188 by decide,show crP ≠ 189 by decide,
    hpos,divu_toWord hj (by decide : 4 < 2^64),remu_toWord hj (by decide : 4 < 2^64),
    mul_toWord,add_toWord,JointScan.slot]
theorem coord_static (l : Fin 3) : Local (coordinate l) ∧ sizeIR (coordinate l) = 21 ∧
    ∀ t, cost (coordinate l) t = 21 := by
  simp [coordinate,addresses,Local,WF,Lo,NoLoopT,hasOut,Writes,Prim.dst,regs,crP,sizeIR,cost,blkSteps]
theorem coord_sem (l : Fin 3) (I : Array Word) (s : St) (hs : Inv s.M)
    {j : Nat} (hpos : rd s.M crP = toWord j) (hj : j < Packed674.Opening76Domain.domainSize l) :
    let v := semXIR I (coordinate l) s
    (if (rd v.M 192).toNat = 1 then some (rd v.M 187).toNat else none) = JointScan.point s.M l.val j ∧
    ∀ k < 187, rd v.M k = rd s.M k := by
  let u := semXIR I (.blk (addresses l)) s
  have hw := (coord_static l).1.1
  have hl := (coord_static l).1.2.1
  have hu : Inv u.M := inv_sem I hw.1 hs
  have hsmall := hj.trans_le (show Packed674.Opening76Domain.domainSize l ≤ 23592960 by fin_cases l <;> decide)
  obtain ⟨ha,hb⟩ := address_sem l I s hs hpos (by omega)
  obtain ⟨h1,h2,h3⟩ := JointScan.wide_slot_bounds l.isLt (show j/4 < 5898240 by omega)
  unfold XB.mem6B at h3
  obtain ⟨hx,hf,ht⟩ := load_sem I u hu (d := 187) (by decide) (by decide) ha (by omega)
  obtain ⟨hy,hg,_⟩ := load_sem I _ ht (d := 192) (by decide) (by decide)
    ((hf 189 (by decide)).trans hb) (by omega)
  dsimp only
  constructor
  · rw [coordinate,semXIR_seq,semXIR_seq,hy,hg 187 (by decide),hx,
      hf _ (by unfold regs at h1; omega),hframe I _ s hl.1 _ (by omega),hframe I _ s hl.1 _ (by omega)]
    rfl
  · intro k hk
    exact frame I _ s hw hs k (by unfold regs; omega) (by
      simp [coordinate,addresses,Writes,Prim.dst]; omega)
end Lvm6.Balanced.PublicRows
end
