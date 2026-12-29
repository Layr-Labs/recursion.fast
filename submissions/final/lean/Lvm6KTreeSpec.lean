import Lvm6KStmt
import Lvm6KHead
import Lvm6KBridge

-- Lvm6KBits.lean
section
set_option autoImplicit false
namespace Lvm6.K
open LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol.KeccakGkr (sbit)
open Lvm.E2V
open Finset
theorem wb_shl8 (a:UInt64) {z:ℕ} (hz:z < 64) :
    (a <<< 8).toBitVec.getLsbD z=(decide (8≤z) && a.toBitVec.getLsbD (z - 8)):=by
  simp only [UInt64.toBitVec_shiftLeft]
  by_cases h:z < 8
  · simp [h,hz,show ¬ 8≤z by omega]
  · simp [h,hz,show 8≤z by omega]
    exact (BitVec.getLsbD_eq_getElem (by omega)).symm
theorem wb_shr56 (a:UInt64) {z:ℕ} (hz:z < 64) :
    (a >>> 56).toBitVec.getLsbD z=(decide (z < 8) && a.toBitVec.getLsbD (z + 56)):=by
  simp only [UInt64.toBitVec_shiftRight]
  by_cases h:z < 8
  · simp [h,Nat.add_comm]
  · simp [h]
    exact BitVec.getLsbD_of_ge _ _ (by omega)
theorem wb_xor (a b:UInt64) (z:ℕ) :
    (a ^^^ b).toBitVec.getLsbD z=(a.toBitVec.getLsbD z ^^ b.toBitVec.getLsbD z):=by
  rw [UInt64.toBitVec_xor,BitVec.getLsbD_xor]
theorem wb_zero (z:ℕ):(0:UInt64).toBitVec.getLsbD z=false:=by simp
def laneU (nw:ℕ) (W:ℕ→UInt64) (c:ℕ→UInt64) (ℓ:ℕ):UInt64 :=
  (if 1≤ℓ∧ℓ≤nw then W (ℓ - 1) >>> 56 else 0) ^^^ (if ℓ < nw then W ℓ <<< 8 else 0) ^^^ c ℓ
def cPl (ℓ:ℕ):UInt64 :=
  if ℓ=0 then 0x44 else if ℓ=8 then 0x100 else if ℓ=16 then 0x8000000000000000 else 0
def cLl (ℓ:ℕ):UInt64 :=
  if ℓ=0 then 0x48 else if ℓ=4 then 0x100 else if ℓ=16 then 0x8000000000000000 else 0
theorem lane_nodeLanes (W:ℕ→UInt64) {ℓ:ℕ} (hℓ:ℓ < 25) :
    Keccak.lane (Lvm6.nodeLanes W (fun m ↦ W (4 + m))) ℓ=laneU 8 W cPl ℓ:=by
  interval_cases ℓ <;> simp [Lvm6.nodeLanes,Keccak.lane,laneU,cPl] <;> rw [UInt64.xor_comm]
theorem lane_itemLanes (W:ℕ→UInt64) {ℓ:ℕ} (hℓ:ℓ < 25) :
    Keccak.lane (Lvm6.itemLanes W) ℓ=laneU 4 W cLl ℓ:=by
  interval_cases ℓ <;> simp [Lvm6.itemLanes,Keccak.lane,laneU,cLl] <;> rw [UInt64.xor_comm]
def wbit (W:ℕ→UInt64) (i:ℕ):Bool:=(W (i / 64)).toBitVec.getLsbD (i % 64)
theorem sbit_laneU {nw:ℕ} (W:ℕ→UInt64) (c:ℕ→UInt64) {a:KeccakState}
    (ha : ∀ ℓ < 25,Keccak.lane a ℓ=laneU nw W c ℓ) {j:ℕ} (hj:j < 1600) :
    sbit a j=((c (j / 64)).toBitVec.getLsbD (j % 64) ^^
      (decide (8≤j∧j < 8 + 64 * nw) && wbit W (j - 8))):=by
  have hz:j % 64 < 64:=Nat.mod_lt _ (by norm_num)
  rw [sbit,ha _ (by omega),laneU,wb_xor,wb_xor]
  have hA:(if 1≤j / 64∧j / 64≤nw then W (j / 64 - 1) >>> 56 else 0).toBitVec.getLsbD (j % 64) =
      (decide (j % 64 < 8∧1≤j / 64∧j / 64≤nw) && wbit W (j - 8)):=by
    split_ifs with h
    · rw [wb_shr56 _ hz]
      by_cases h8:j % 64 < 8
      · have e1:(j - 8) / 64=j / 64 - 1:=by omega
        have e2:(j - 8) % 64=j % 64 + 56:=by omega
        simp [h8,h,wbit,e1,e2]
      · simp [h8]
    · simp only [wb_zero]
      by_cases h':j % 64 < 8∧1≤j / 64∧j / 64≤nw
      · exact absurd ⟨h'.2.1,h'.2.2⟩ h
      · simp [h']
  have hB:(if j / 64 < nw then W (j / 64) <<< 8 else 0).toBitVec.getLsbD (j % 64) =
      (decide (8≤j % 64∧j / 64 < nw) && wbit W (j - 8)):=by
    split_ifs with h
    · rw [wb_shl8 _ hz]
      by_cases h8:8≤j % 64
      · have e1:(j - 8) / 64=j / 64:=by omega
        have e2:(j - 8) % 64=j % 64 - 8:=by omega
        simp [h8,h,wbit,e1,e2]
      · simp [h8]
    · simp only [wb_zero]
      by_cases h':8≤j % 64∧j / 64 < nw
      · exact absurd h'.2 h
      · simp [h']
  rw [hA,hB]
  have hr:(8≤j∧j < 8 + 64 * nw) ↔
      ((j % 64 < 8∧1≤j / 64∧j / 64≤nw)∨(8≤j % 64∧j / 64 < nw)):=by omega
  by_cases h1:j % 64 < 8∧1≤j / 64∧j / 64≤nw
  · have h2 : ¬ (8≤j % 64∧j / 64 < nw):=by omega
    simp [h1,h2,hr.2 (Or.inl h1),Bool.xor_comm,Bool.xor_assoc]
  · by_cases h2:8≤j % 64∧j / 64 < nw
    · simp [h1,h2,hr.2 (Or.inr h2),Bool.xor_comm]
    · have h3 : ¬ (8≤j∧j < 8 + 64 * nw):=fun h ↦ (hr.1 h).elim h1 h2
      simp [h1,h2,h3]
theorem bit_0x44 {z:ℕ} (hz:z < 64) :
    ((0x44:UInt64)).toBitVec.getLsbD z=decide (z=2∨z=6):=by
  interval_cases z <;> rfl
theorem bit_0x48 {z:ℕ} (hz:z < 64) :
    ((0x48:UInt64)).toBitVec.getLsbD z=decide (z=3∨z=6):=by
  interval_cases z <;> rfl
theorem bit_0x100 {z:ℕ} (hz:z < 64):((0x100:UInt64)).toBitVec.getLsbD z=decide (z=8):=by
  interval_cases z <;> rfl
theorem bit_0x80 {z:ℕ} (hz:z < 64) :
    ((0x8000000000000000:UInt64)).toBitVec.getLsbD z=decide (z=63):=by
  interval_cases z <;> rfl
theorem cPl_bit {j:ℕ} (hj:j < 1600) :
    (cPl (j / 64)).toBitVec.getLsbD (j % 64)=decide (j∈cPbits):=by
  have hz:j % 64 < 64:=Nat.mod_lt _ (by norm_num)
  simp only [cPl,cPbits,List.mem_cons,List.not_mem_nil,or_false]
  split_ifs with h0 h8 h16
  · rw [bit_0x44 hz]; congr 1; apply propext; omega
  · rw [bit_0x100 hz]; congr 1; apply propext; omega
  · rw [bit_0x80 hz]; congr 1; apply propext; omega
  · rw [wb_zero]; symm; simp only [decide_eq_false_iff_not]; omega
theorem cLl_bit {j:ℕ} (hj:j < 1600) :
    (cLl (j / 64)).toBitVec.getLsbD (j % 64)=decide (j∈cLbits):=by
  have hz:j % 64 < 64:=Nat.mod_lt _ (by norm_num)
  simp only [cLl,cLbits,List.mem_cons,List.not_mem_nil,or_false]
  split_ifs with h0 h8 h16
  · rw [bit_0x48 hz]; congr 1; apply propext; omega
  · rw [bit_0x100 hz]; congr 1; apply propext; omega
  · rw [bit_0x80 hz]; congr 1; apply propext; omega
  · rw [wb_zero]; symm; simp only [decide_eq_false_iff_not]; omega
variable {F:Type} [Field F] [CharP F 2]
def cW' (w:List F) (bits:List ℕ):F:=(bits.map fun j ↦ w.getD j 0).sum
theorem cW_eq (w:List E2) (bits:List ℕ):cW w bits=cW' w bits:=rfl
theorem wsum_const (w:List F) {a b c d:ℕ} (hd:[a,b,c,d].Nodup) (ha:a < 1600)
    (hb:b < 1600) (hc:c < 1600) (hd':d < 1600) :
    ∑ j∈range 1600,w.getD j 0 * bitF (decide (j∈[a,b,c,d])) =
      ([a,b,c,d].map fun j ↦ w.getD j 0).sum:=by
  classical
  have e : ∀ j,w.getD j 0 * bitF (decide (j∈[a,b,c,d])) =
      if j∈[a,b,c,d].toFinset then w.getD j 0 else 0:=by
    intro j
    by_cases h:j∈[a,b,c,d]
    · rw [if_pos (List.mem_toFinset.2 h),decide_eq_true h,bitF_true,mul_one]
    · rw [if_neg (fun h' ↦ h (List.mem_toFinset.1 h')),decide_eq_false h,bitF_false,mul_zero]
  rw [Finset.sum_congr rfl fun j _ ↦ e j,Finset.sum_ite_mem,
    Finset.inter_eq_right.2 (fun x hx ↦ by
      simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hx
      simp only [Finset.mem_range]; omega),
    List.sum_toFinset _ hd]
omit [CharP F 2] in
theorem wsum_slots (w:List F) {nw:ℕ} (hnw:8 + 64 * nw≤1600) (W:ℕ→UInt64) :
    ∑ j∈range 1600,w.getD j 0 * bitF (decide (8≤j∧j < 8 + 64 * nw) && wbit W (j - 8)) =
      ∑ o∈range nw,∑ z∈range 64,w.getD (64 * o + z + 8) 0 * bitF ((W o).toBitVec.getLsbD z):=by
  obtain ⟨m,hm⟩ : ∃ m,1600=8 + (64 * nw + m):=⟨1600 - 8 - 64 * nw,by omega⟩
  rw [hm,Finset.sum_range_add,Finset.sum_range_add]
  have h1 : ∑ j∈range 8,w.getD j 0 * bitF (decide (8≤j∧j < 8 + 64 * nw) && wbit W (j - 8))=0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      have:=Finset.mem_range.1 hj
      simp [show ¬ 8≤j by omega]
  have h3 : ∑ j∈range m,w.getD (8 + (64 * nw + j)) 0 * bitF (decide (8≤8 + (64 * nw + j) ∧
      8 + (64 * nw + j) < 8 + 64 * nw) && wbit W (8 + (64 * nw + j) - 8))=0 :=
    Finset.sum_eq_zero fun j _ ↦ by simp
  rw [h1,h3,zero_add,add_zero,mul_comm 64 nw,sum_range_mulK]
  refine Finset.sum_congr rfl fun o _ ↦ Finset.sum_congr rfl fun z hz ↦ ?_
  have hz':=Finset.mem_range.1 hz
  have e1:(64 * o + z) / 64=o:=by omega
  have e2:(64 * o + z) % 64=z:=by omega
  have hlt:64 * o + z < 64 * nw:=by
    have:=Finset.mem_range.1 ‹o∈range nw›; nlinarith
  rw [show 8 + (64 * o + z)=64 * o + z + 8 by omega]
  simp [wbit,e1,e2,show 64 * o + z + 8 < 8 + nw * 64 by omega]
theorem wsum_node (w:List F) (W:ℕ→UInt64) :
    ∑ j∈range 1600,w.getD j 0 * bitF (sbit (Lvm6.nodeLanes W (fun m ↦ W (4 + m))) j) =
      cW' w cPbits + ∑ o∈range 8,∑ z∈range 64,
        w.getD (64 * o + z + 8) 0 * bitF ((W o).toBitVec.getLsbD z):=by
  have e : ∀ j∈range 1600,w.getD j 0 * bitF (sbit (Lvm6.nodeLanes W (fun m ↦ W (4 + m))) j) =
      w.getD j 0 * bitF (decide (j∈cPbits)) +
        w.getD j 0 * bitF (decide (8≤j∧j < 8 + 64 * 8) && wbit W (j - 8)):=by
    intro j hj
    have hj':=Finset.mem_range.1 hj
    rw [sbit_laneU W cPl (fun ℓ hℓ ↦ lane_nodeLanes W hℓ) hj',cPl_bit hj',bitF_xor,mul_add]
  rw [Finset.sum_congr rfl e,Finset.sum_add_distrib,wsum_slots w (by norm_num) W,cPbits,
    wsum_const w (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  rfl
theorem wsum_item (w:List F) (W:ℕ→UInt64) :
    ∑ j∈range 1600,w.getD j 0 * bitF (sbit (Lvm6.itemLanes W) j) =
      cW' w cLbits + ∑ o∈range 4,∑ z∈range 64,
        w.getD (64 * o + z + 8) 0 * bitF ((W o).toBitVec.getLsbD z):=by
  have e : ∀ j∈range 1600,w.getD j 0 * bitF (sbit (Lvm6.itemLanes W) j) =
      w.getD j 0 * bitF (decide (j∈cLbits)) +
        w.getD j 0 * bitF (decide (8≤j∧j < 8 + 64 * 4) && wbit W (j - 8)):=by
    intro j hj
    have hj':=Finset.mem_range.1 hj
    rw [sbit_laneU W cLl (fun ℓ hℓ ↦ lane_itemLanes W hℓ) hj',cLl_bit hj',bitF_xor,mul_add]
  rw [Finset.sum_congr rfl e,Finset.sum_add_distrib,wsum_slots w (by norm_num) W,cLbits,
    wsum_const w (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  rfl
end Lvm6.K
end

-- Lvm6KFront.lean
section
set_option autoImplicit false
namespace Lvm6.K
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (laneWord roundsFrom)
open Lvm.E2V
open RecursionFast
open Finset Polynomial
open scoped ENNReal
theorem stepMle_rowpt {N:ℕ} (Q:Stack) {ρ:List E2} (hρ:ρ.length=N) {o:ℕ} (ho:o < 8) :
    stepMleK (N + 1 + 4) (ρ ++ [0] ++ bitsF o 3 ++ [0]) Q =
      ∑ k∈range (2 ^ N),eqAtF ρ k * kF (Q (k + 2 ^ (N + 1) * o)):=by
  have h0:(ρ ++ [(0:E2)] ++ bitsF o 3).length=N + 1 + 3:=by simp [hρ]
  rw [stepMleK,show N + 1 + 4=(N + 1 + 3) + 1 by omega,sum_eqAtF_append_zero h0]
  have ha:(ρ ++ [(0:E2)]).length=N + 1:=by simp [hρ]
  rw [show N + 1 + 3=N + 1 + (bitsF o 3:List E2).length by simp,
    col_splitF ha,bitsF_length,sum_eqAtF_bitsF (by omega)]
  generalize 2 ^ (N + 1) * o=c
  have e:=col_splitF (h:=N) (a:=ρ) (s:=[(0:E2)]) hρ (fun x ↦ kF (Q (x + c)))
  simp only [List.length_singleton] at e
  rw [e,pow_one,Finset.sum_range_succ,Finset.sum_range_one]
  simp [eqAtF]
theorem stepMle_boolpt {κ:ℕ} (Q:Stack) {x o:ℕ} (hx:x < 2 ^ κ) (ho:o < 8) :
    stepMleK (κ + 4) (bitsF x κ ++ bitsF o 3 ++ [0]:List E2) Q=kF (Q (x + 2 ^ κ * o)):=by
  have h0:(bitsF x κ ++ bitsF o 3:List E2).length=κ + 3:=by simp
  rw [stepMleK,show κ + 4=(κ + 3) + 1 by omega,sum_eqAtF_append_zero h0]
  rw [show κ + 3=κ + (bitsF o 3:List E2).length by simp,
    col_splitF (bitsF_length (F:=E2) x κ),bitsF_length,sum_eqAtF_bitsF (F:=E2) (by omega),
    sum_eqAtF_bitsF (F:=E2) hx]
theorem stepMle_cons {N:ℕ} (u:E2) {ρ:List E2} (_hρ:ρ.length=N) (f:ℕ→K) :
    stepMleK (N + 1) (u :: ρ) f =
      (1 + u) * ∑ k∈range (2 ^ N),eqAtF ρ k * kF (f (2 * k)) +
        u * ∑ k∈range (2 ^ N),eqAtF ρ k * kF (f (2 * k + 1)):=by
  rw [stepMleK,sum_cube_succW,Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ ?_) (Finset.sum_congr rfl fun k _ ↦ ?_)
  · rw [eqAtF_succ,if_neg (by omega),show 2 * k / 2=k by omega]; ring
  · rw [eqAtF_succ,if_pos (by omega),show (2 * k + 1) / 2=k by omega]; ring
def RootOk (κ:ℕ) (Q:Stack) (h:Digest):Prop := ∀ m < 4,Q (2 ^ κ * (4 + m))=K.ofLane (dLane h m)
def tabL (κ:ℕ) (Q:Stack) (δ:List K) (m k:ℕ):E2 :=
  kF (Q (k + 2 ^ κ * m)) + kF (outW κ Q (2 * k) m) + (if k=0 then kF (δ.getD m 0) else 0)
def tabR (κ:ℕ) (Q:Stack) (m k:ℕ):E2:=kF (Q (k + 2 ^ κ * (4 + m))) + kF (outW κ Q (2 * k + 1) m)
def wTabs (κ:ℕ) (Q:Stack) (δ:List K):List (ℕ→E2) :=
  (List.range 4).map (tabL κ Q δ) ++ (List.range 4).map (tabR κ Q)
variable {β:Type}
def AliveR (κ:ℕ) (stk:β→Stack) (h:Digest) (R:β→Prop) (δ:List K) (pre:List E2)
    (q:β):Prop :=
  pre.length≤κ - 1∧(∀ t∈wTabs κ (stk q) δ,ZeroOnF t pre (κ - 1))∧RootOk κ (stk q) h∧R q
def WireOk (κ:ℕ) (Q:Stack) (δ:List K) (ρ dd:List E2):Prop :=
  (∀ m < 4,stepMleK (κ + 4) (ρ ++ [0] ++ bitsF m 3 ++ [0]) Q=dd.getD m 0 + eqAtF ρ 0 * kF (δ.getD m 0)) ∧
    ∀ m < 4,stepMleK (κ + 4) (ρ ++ [0] ++ bitsF (4 + m) 3 ++ [0]) Q=dd.getD (4 + m) 0
def AliveU (κ:ℕ) (stk:β→Stack) (h:Digest) (R:β→Prop) (δ:List K) (ρ dd:List E2)
    (u:E2) (q:β):Prop :=
  WireOk κ (stk q) δ ρ dd∧RootOk κ (stk q) h ∧
    (∀ m < 4,stepMleK κ (u :: ρ) (fun x ↦ outW κ (stk q) x m)=(oLow u dd).getD m 0)∧R q
theorem tabL_mem (κ:ℕ) (Q:Stack) (δ:List K) {m:ℕ} (hm:m < 4):tabL κ Q δ m∈wTabs κ Q δ :=
  List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.2 hm))
theorem tabR_mem (κ:ℕ) (Q:Stack) (δ:List K) {m:ℕ} (hm:m < 4):tabR κ Q m∈wTabs κ Q δ :=
  List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.2 hm))
theorem mem_wTabs {κ:ℕ} {Q:Stack} {δ:List K} {t:ℕ→E2} (ht:t∈wTabs κ Q δ) :
    (∃ m < 4,t=tabL κ Q δ m)∨(∃ m < 4,t=tabR κ Q m):=by
  simp only [wTabs,List.mem_append,List.mem_map,List.mem_range] at ht
  rcases ht with ⟨m,hm,rfl⟩ | ⟨m,hm,rfl⟩
  · exact Or.inl ⟨m,hm,rfl⟩
  · exact Or.inr ⟨m,hm,rfl⟩
theorem kF_inj {a b:K} (h:(kF a:E2)=kF b):a=b:=(algebraMap K E2).injective h
theorem eq_of_add_zero {a b:E2} (h:a + b=0):a=b:=addF_eq_zero_iff.1 h
theorem treeOkG_of_aliveR {N:ℕ} {stk:β→Stack} {h:Digest} {R:β→Prop} {δ:List K} {q:β}
    (ha:AliveR (N + 1) stk h R δ [] q):TreeOkG (N + 1) (stk q) h∧R q:=by
  obtain ⟨-,hz,hroot,hR⟩:=ha
  have hz' : ∀ t∈wTabs (N + 1) (stk q) δ,∀ v < 2 ^ N,t v=0:=fun t ht ↦ by
    have:=hz t ht
    rwa [Nat.add_sub_cancel,zeroOnF_nil] at this
  refine ⟨⟨fun k h1 hk m hm ↦ ?_,fun k hk m hm ↦ ?_,hroot⟩,hR⟩
  · rw [Nat.add_sub_cancel] at hk
    have:=hz' _ (tabL_mem _ _ δ hm) k hk
    rw [tabL,if_neg (by omega),add_zero] at this
    exact kF_inj (eq_of_add_zero this)
  · rw [Nat.add_sub_cancel] at hk
    have:=hz' _ (tabR_mem _ _ δ hm) k hk
    exact kF_inj (eq_of_add_zero this)
theorem aliveR_escape {N:ℕ} (stk:β→Stack) (h:Digest) (R:β→Prop) (δ:List K)
    (acc:List E2) (q:β) (hq : ¬ AliveR (N + 1) stk h R δ acc q) :
    avgE (fun c ↦ indE (powOK 0 c∧AliveR (N + 1) stk h R δ (acc ++ [e2OfE c]) q))≤errG 0 1:=by
  have zero_bound : ∀ (P:E→Prop),(∀ c,¬ P c)→avgE (fun c ↦ indE (P c))≤errG 0 1 :=
    fun P hP ↦ (avgE_le_of_le fun c ↦ (indE_of_not (hP c)).le).trans zero_le
  have hN:N + 1 - 1=N:=by omega
  simp only [AliveR,hN] at hq ⊢
  by_cases hl:acc.length < N
  · by_cases hRR:RootOk (N + 1) (stk q) h∧R q
    · have : ¬ ∀ t∈wTabs (N + 1) (stk q) δ,ZeroOnF t acc N :=
        fun hz ↦ hq ⟨hl.le,hz,hRR.1,hRR.2⟩
      push_neg at this
      obtain ⟨t,ht,hnz⟩:=this
      exact (avgE_mono fun c ↦ indE_mono fun hc ↦ ⟨hc.1,hc.2.2.1 t ht⟩).trans
        (zeroOnG_escape (g:=0) (by norm_num) t hl hnz)
    · exact zero_bound _ fun c hc ↦ hRR ⟨hc.2.2.2.1,hc.2.2.2.2⟩
  · exact zero_bound _ fun c hc ↦ by
      have:=hc.2.1
      rw [List.length_append,List.length_singleton] at this
      omega
theorem affine_escape {g:ℕ} (hg:g≤64) {a b:E2} (hab : ¬ (a=0∧b=0)) (P:E2→Prop)
    (hP : ∀ u,P u→(1 + u) * a + u * b=0) :
    avgE (fun c ↦ indE (powOK g c∧P (e2OfE c)))≤errG g 1:=by
  have hne:(C a + C (a + b) * X:E2[X])≠0:=by
    intro he
    have h0:a=0:=by have:=congrArg (AddMonoidAlgebra.coeff · 0) he; simpa using this
    refine hab ⟨h0,?_⟩
    have:=congrArg (AddMonoidAlgebra.coeff · 1) he
    simp only [coeff_add,coeff_C_mul,coeff_X_one,coeff_C,one_ne_zero,if_false,
      coeff_zero] at this
    rw [h0,zero_add,mul_one] at this
    simpa using this
  refine (avgE_mono fun c ↦ indE_mono fun hc ↦ ⟨hc.1,?_⟩).trans
    (sampleG_escape hg hne (q:=0) (natDegree_add_le_of_degree_le
      ((natDegree_C _).trans_le (by norm_num)) ((natDegree_C_mul_le _ _).trans (by simp)))
      (by simp))
  simp only [eval_add,eval_C,eval_mul,eval_X,eval_zero]
  have:=hP _ hc.2
  linear_combination this
theorem sum_eq_mul_ite (ρ:List E2) {N:ℕ} (x:E2) :
    ∑ k∈range (2 ^ N),eqAtF ρ k * (if k=0 then x else 0)=eqAtF ρ 0 * x:=by
  rw [Finset.sum_eq_single 0 (fun k _ hk ↦ by rw [if_neg hk,mul_zero])
    (fun h0 ↦ absurd (Finset.mem_range.2 (Nat.two_pow_pos N)) h0),if_pos rfl]
theorem oLow_getD (u:E2) (dd:List E2) {m:ℕ} (hm:m < 4) :
    (oLow u dd).getD m 0=(1 + u) * dd.getD m 0 + u * dd.getD (4 + m) 0:=by
  simp [oLow,List.getD_eq_getElem?_getD,hm]
theorem aliveU_escape {N g:ℕ} (hg:g≤64) (stk:β→Stack) (h:Digest) (R:β→Prop)
    (δ:List K) {ρ:List E2} (hρ:ρ.length=N) (dd:List E2) (q:β)
    (hq : ¬ AliveR (N + 1) stk h R δ ρ q) :
    avgE (fun c ↦ indE (powOK g c∧AliveU (N + 1) stk h R δ ρ dd (e2OfE c) q))≤errG g 1:=by
  have zero_bound : ∀ (P:E→Prop),(∀ c,¬ P c)→avgE (fun c ↦ indE (P c))≤errG g 1 :=
    fun P hP ↦ (avgE_le_of_le fun c ↦ (indE_of_not (hP c)).le).trans zero_le
  have h2:(2:E2)=0:=CharTwo.two_eq_zero
  by_cases hW:WireOk (N + 1) (stk q) δ ρ dd∧RootOk (N + 1) (stk q) h∧R q
  swap
  · exact zero_bound _ fun c hc ↦ hW ⟨hc.2.1,hc.2.2.1,hc.2.2.2.2⟩
  obtain ⟨⟨hWL,hWR⟩,hroot,hR⟩:=hW
  have hN:N + 1 - 1=N:=by omega
  have : ¬ ∀ t∈wTabs (N + 1) (stk q) δ,ZeroOnF t ρ N:=fun hz ↦
    hq ⟨by rw [hρ]; omega,by rwa [hN],hroot,hR⟩
  push_neg at this
  obtain ⟨t,ht,hnz⟩:=this
  rw [zeroOnF_full _ hρ] at hnz
  set Q:=stk q
  rcases mem_wTabs ht with ⟨m,hm,rfl⟩ | ⟨m,hm,rfl⟩
  ·
    set S := ∑ k∈range (2 ^ N),eqAtF ρ k * kF (Q (k + 2 ^ (N + 1) * m))
    set D0 := ∑ k∈range (2 ^ N),eqAtF ρ k * kF (outW (N + 1) Q (2 * k) m)
    set D1 := ∑ k∈range (2 ^ N),eqAtF ρ k * kF (outW (N + 1) Q (2 * k + 1) m)
    have hsum : ∑ k∈range (2 ^ N),eqAtF ρ k * tabL (N + 1) Q δ m k =
        S + D0 + eqAtF ρ 0 * kF (δ.getD m 0):=by
      simp only [tabL,mul_add,Finset.sum_add_distrib,sum_eq_mul_ite,S,D0]
    have hS:S=dd.getD m 0 + eqAtF ρ 0 * kF (δ.getD m 0):=by
      rw [← hWL m hm,stepMle_rowpt Q hρ (by omega)]
    refine affine_escape hg (a:=dd.getD m 0 + D0) (b:=dd.getD (4 + m) 0 + D1)
      (fun hab ↦ hnz (by rw [hsum,hS]; linear_combination hab.1 + eqAtF ρ 0 * kF (δ.getD m 0) * h2))
      (fun u ↦ AliveU (N + 1) stk h R δ ρ dd u q) fun u hu ↦ ?_
    have:=hu.2.2.1 m hm
    rw [stepMle_cons u hρ,oLow_getD u dd hm] at this
    linear_combination this + ((1 + u) * dd.getD m 0 + u * dd.getD (4 + m) 0) * h2
  ·
    set S := ∑ k∈range (2 ^ N),eqAtF ρ k * kF (Q (k + 2 ^ (N + 1) * (4 + m)))
    set D0 := ∑ k∈range (2 ^ N),eqAtF ρ k * kF (outW (N + 1) Q (2 * k) m)
    set D1 := ∑ k∈range (2 ^ N),eqAtF ρ k * kF (outW (N + 1) Q (2 * k + 1) m)
    have hsum : ∑ k∈range (2 ^ N),eqAtF ρ k * tabR (N + 1) Q m k=S + D1:=by
      simp only [tabR,mul_add,Finset.sum_add_distrib,S,D1]
    have hS:S=dd.getD (4 + m) 0:=by
      rw [← hWR m hm,stepMle_rowpt Q hρ (by omega)]
    refine affine_escape hg (a:=dd.getD m 0 + D0) (b:=dd.getD (4 + m) 0 + D1)
      (fun hab ↦ hnz (by rw [hsum,hS]; exact hab.2))
      (fun u ↦ AliveU (N + 1) stk h R δ ρ dd u q) fun u hu ↦ ?_
    have:=hu.2.2.1 m hm
    rw [stepMle_cons u hρ,oLow_getD u dd hm] at this
    linear_combination this + ((1 + u) * dd.getD m 0 + u * dd.getD (4 + m) 0) * h2
end Lvm6.K
end

-- Lvm6KEnd.lean
section
set_option autoImplicit false
namespace Lvm6.K
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (Shape statesOfS stAt sbit)
open Lvm.E2V Lvm6.KPack
open Lvm.ASM (εS)
open Finset
open scoped ENNReal
def cb (q:Stack) (z y:ℕ):E2:=bitF ((q y).toBitVec.getLsbD z)
theorem shW_eq (w:List E2) (o:ℕ) {z:ℕ} (hz:z < 64):shW w o z=w.getD (64 * o + z + 8) 0:=by
  unfold shW
  split_ifs with h
  · rfl
  · congr 1; omega
def pwT (w:List E2) (t o z:ℕ):E2:=if t=0 then pwP w o z else pwL w o z
theorem pwT_zero (w:List E2):pwT w 0=pwP w:=by funext o z; simp [pwT]
theorem pwT_one (w:List E2):pwT w 1=pwL w:=by funext o z; simp [pwT]
def cT (w:List E2) (t:ℕ):E2:=if t=0 then cW w cPbits else cW w cLbits
def Gs (κ:ℕ) (q:Stack) (w:List E2) (x:ℕ):E2 :=
  ∑ j∈range 1600,w.getD j 0 * bitF (sbit (inTree κ q x) j)
def tOf (N x:ℕ):ℕ:=if x < 2 ^ N then 0 else 1
def Hx (N:ℕ) (q:Stack) (w:List E2) (t x:ℕ):E2 :=
  ∑ o∈range 8,∑ z∈range 64,pwT w t o z * cb q z (x + 2 ^ (N + 1) * o)
theorem Gs_eq (N:ℕ) (q:Stack) (w:List E2) (x:ℕ) :
    Gs (N + 1) q w x=cT w (tOf N x) + Hx N q w (tOf N x) x:=by
  rw [Gs,inTree,Nat.add_sub_cancel,Hx,tOf]
  by_cases hx:x < 2 ^ N
  · rw [ite_eq_left hx,ite_eq_left hx,cT,pwT_zero,ite_eq_left rfl]
    have e:wordsAt (N + 1) q x 4=fun m ↦ wordsAt (N + 1) q x 0 (4 + m):=by
      funext m; simp only [wordsAt,Nat.zero_add]
    rw [e]
    refine (wsum_node w (wordsAt (N + 1) q x 0)).trans (congrArg (cW w cPbits + ·) ?_)
    refine Finset.sum_congr rfl fun o ho ↦ Finset.sum_congr rfl fun z hz ↦ ?_
    rw [pwP,ite_eq_left (Finset.mem_range.1 ho),shW_eq _ _ (Finset.mem_range.1 hz)]
    simp only [cb,wordsAt,Nat.zero_add]
    rfl
  · rw [ite_eq_right hx,ite_eq_right hx,cT,pwT_one,ite_eq_right one_ne_zero]
    refine (wsum_item w (wordsAt (N + 1) q x 0)).trans (congrArg (cW w cLbits + ·) ?_)
    rw [show (8:ℕ)=4 + 4 from rfl,Finset.sum_range_add]
    have hhi : ∑ o∈range 4,∑ z∈range 64,pwL w (4 + o) z * cb q z (x + 2 ^ (N + 1) * (4 + o))=0 :=
      Finset.sum_eq_zero fun o _ ↦ Finset.sum_eq_zero fun z _ ↦ by
        rw [pwL,ite_eq_right (by omega),zero_mul]
    rw [hhi,add_zero]
    refine Finset.sum_congr rfl fun o ho ↦ Finset.sum_congr rfl fun z hz ↦ ?_
    rw [pwL,ite_eq_left (Finset.mem_range.1 ho),shW_eq _ _ (Finset.mem_range.1 hz)]
    simp only [cb,wordsAt,Nat.zero_add]
    rfl
theorem list_sum_getD : ∀ l:List E2,l.sum = ∑ i∈range l.length,l.getD i 0
  | [] => by simp
  | a :: l => by
    rw [List.sum_cons,List.length_cons,Finset.sum_range_succ',list_sum_getD l]
    simp [add_comm]
theorem split3 {α:ℕ} (a:List E2) (ha:a.length=α) (e:E2) (s:List E2) (G:ℕ→E2) :
    ∑ n∈range (2 ^ (α + 1 + s.length)),eqAtF (a ++ [e] ++ s) n * G n =
      ∑ o∈range (2 ^ s.length),eqAtF s o * ∑ t∈range 2,eqAtF [e] t *
        ∑ x∈range (2 ^ α),eqAtF a x * G (x + 2 ^ α * t + 2 ^ (α + 1) * o):=by
  have h1:(a ++ [e]).length=α + 1:=by simp [ha]
  rw [col_splitF h1]
  refine Finset.sum_congr rfl fun o _ ↦ congrArg _ ?_
  exact col_splitF (s:=[e]) ha (fun x ↦ G (x + 2 ^ (α + 1) * o))
theorem sum_two (f:ℕ→E2) : ∑ t∈range 2,f t=f 0 + f 1:=by
  rw [Finset.sum_range_succ,Finset.sum_range_one]
theorem eq1_zero (r:E2):eqAtF [r] 0=1 + r:=by simp [eqAtF]
theorem eq1_one (r:E2):eqAtF [r] 1=r:=by simp [eqAtF]
def Tsum (P:ℕ) (q:Stack) (rm:List E2) (rt:E2) (mu w:List E2):E2 :=
  ∑ t∈range 2,eqAtF [rt] t * ∑ y∈range (2 ^ P),eqAtF rm y *
    ∑ i∈range 16,mu.getD i 0 * Hx (P + 4) q w t (i + 16 * y + 2 ^ (P + 4) * t)
theorem tOf_idx {P i y t:ℕ} (hi:i < 16) (hy:y < 2 ^ P) (ht:t < 2) :
    tOf (P + 4) (i + 16 * y + 2 ^ (P + 4) * t)=t:=by
  have e:2 ^ (P + 4)=16 * 2 ^ P:=by rw [show P + 4=4 + P by ring,pow_add]; rfl
  rw [tOf,e]
  interval_cases t
  · rw [ite_eq_left (by omega)]
  · rw [ite_eq_right (by omega)]
theorem claimSum_tree {P:ℕ} (q:Stack) (rm:List E2) (hrm:rm.length=P) (rt:E2)
    {mu:List E2} (hmu:mu.length=16) (w:List E2) :
    claimSumF (statesOfS Shape.tape P (fun _ x ↦ inTree (P + 5) q x) 24) P (rm ++ [rt]) mu w =
      sumF mu * ((1 + rt) * cW w cPbits + rt * cW w cLbits) + Tsum P q rm rt mu w:=by
  have hs:=col_splitF (s:=[rt]) hrm (fun z ↦ ∑ i∈range 16,mu.getD i 0 *
    ∑ j∈range 1600,w.getD j 0 * bitF (stAt (statesOfS Shape.tape P (fun _ x ↦ inTree (P + 5) q x) 24) P z i j))
  simp only [List.length_singleton,pow_one] at hs
  rw [claimSumF,hs]
  have hG : ∀ t∈range 2,∀ y∈range (2 ^ P),∀ i∈range 16,
      ∑ j∈range 1600,w.getD j 0 *
          bitF (stAt (statesOfS Shape.tape P (fun _ x ↦ inTree (P + 5) q x) 24) P (y + 2 ^ P * t) i j) =
        cT w t + Hx (P + 4) q w t (i + 16 * y + 2 ^ (P + 4) * t):=by
    intro t ht y hy i hi
    have hidx:i + 16 * (y + 2 ^ P * t)=i + 16 * y + 2 ^ (P + 4) * t:=by
      rw [show P + 4=4 + P by ring,pow_add]; ring
    have heq:(∑ j∈range 1600,w.getD j 0 *
        bitF (stAt (statesOfS Shape.tape P (fun _ x ↦ inTree (P + 5) q x) 24) P (y + 2 ^ P * t) i j)) =
        Gs (P + 4 + 1) q w (i + 16 * y + 2 ^ (P + 4) * t):=by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [stAt_statesOfS_tape,Nat.sub_self,hidx]
      rfl
    rw [heq,Gs_eq,tOf_idx (Finset.mem_range.1 hi) (Finset.mem_range.1 hy) (Finset.mem_range.1 ht)]
  have hstep : ∑ t∈range 2,eqAtF [rt] t * ∑ y∈range (2 ^ P),eqAtF rm y *
      ∑ i∈range 16,mu.getD i 0 * ∑ j∈range 1600,w.getD j 0 *
        bitF (stAt (statesOfS Shape.tape P (fun _ x ↦ inTree (P + 5) q x) 24) P (y + 2 ^ P * t) i j) =
      ∑ t∈range 2,eqAtF [rt] t * ∑ y∈range (2 ^ P),eqAtF rm y *
        ∑ i∈range 16,mu.getD i 0 * (cT w t + Hx (P + 4) q w t (i + 16 * y + 2 ^ (P + 4) * t)) :=
    Finset.sum_congr rfl fun t ht ↦ congrArg _ (Finset.sum_congr rfl fun y hy ↦
      congrArg _ (Finset.sum_congr rfl fun i hi ↦ congrArg _ (hG t ht y hy i hi)))
  rw [hstep]
  have hsplit : ∀ (c:ℕ→E2) (H:ℕ→ℕ→ℕ→E2),
      ∑ t∈range 2,eqAtF [rt] t * ∑ y∈range (2 ^ P),eqAtF rm y *
        ∑ i∈range 16,mu.getD i 0 * (c t + H t y i) =
      ∑ t∈range 2,eqAtF [rt] t * ∑ y∈range (2 ^ P),eqAtF rm y *
        ∑ i∈range 16,mu.getD i 0 * c t +
      ∑ t∈range 2,eqAtF [rt] t * ∑ y∈range (2 ^ P),eqAtF rm y *
        ∑ i∈range 16,mu.getD i 0 * H t y i:=by
    intro c H
    simp only [mul_add,Finset.sum_add_distrib]
  rw [hsplit (fun t ↦ cT w t) (fun t y i ↦ Hx (P + 4) q w t (i + 16 * y + 2 ^ (P + 4) * t)),Tsum]
  refine congrArg (· + _) ?_
  have hsy:=sum_eqAtF rm
  rw [hrm] at hsy
  have hk : ∀ t∈range 2,eqAtF [rt] t * ∑ y∈range (2 ^ P),eqAtF rm y *
      ∑ i∈range 16,mu.getD i 0 * cT w t=eqAtF [rt] t * (cT w t * mu.sum):=by
    intro t _
    rw [← Finset.sum_mul,← Finset.sum_mul,hsy,one_mul,list_sum_getD,hmu]
    ring
  rw [Finset.sum_congr rfl hk,sum_two,eq1_zero,eq1_one,cT,cT,ite_eq_left rfl,
    ite_eq_right one_ne_zero,sumF_eq_sum]
  ring
def aE (rt:E2) (mu w:List E2) (z n:ℕ):E2 :=
  mu.getD (n % 16) 0 * eqAtF [rt] (n / 16 % 2) * pwT w (n / 16 % 2) (n / 32) z
def bE (P:ℕ) (q:Stack) (rm:List E2) (z n:ℕ):E2 :=
  ∑ y∈range (2 ^ P),eqAtF rm y *
    cb q z (n % 16 + 16 * y + 2 ^ (P + 4) * (n / 16 % 2) + 2 ^ (P + 5) * (n / 32))
def FeF (P:ℕ) (q:Stack) (rm:List E2) (rt:E2) (mu w:List E2) (acc:List E2):E2 :=
  cubeSumF (fun pt ↦ ∑ z∈range 64,(∑ n∈range (2 ^ 8),eqAtF pt n * aE rt mu w z n) *
    ∑ n∈range (2 ^ 8),eqAtF pt n * bE P q rm z n) 8 acc
theorem FeF_plain {β:Type} (P:ℕ) (stk:β→Stack) (rm:List E2) (rt:E2) (mu w:List E2) :
    PlainFamilyF (fun q acc ↦ FeF P (stk q) rm rt mu w acc) 2 8 :=
  cube_plainFamilyF (fun q pt ↦ ∑ z∈range 64,
      (∑ n∈range (2 ^ 8),eqAtF pt n * aE rt mu w z n) *
        ∑ n∈range (2 ^ 8),eqAtF pt n * bE P (stk q) rm z n) 8
    fun _ pre post ↦ PolyLEF.sum _ fun _ _ ↦ polyLEF_mle_mul _ _ _ _ pre post
theorem sum8 (G:ℕ→E2) : ∑ u∈range (2 ^ 8),G u =
    ∑ o∈range 8,∑ t∈range 2,∑ i∈range 16,G (i + 16 * t + 32 * o):=by
  rw [show 2 ^ 8=32 * 8 from rfl,sum_range_mulW]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  rw [show 32=16 * 2 from rfl,sum_range_mulW]
theorem idx8 {i t:ℕ} (o:ℕ) (hi:i < 16) (ht:t < 2) :
    (i + 16 * t + 32 * o) % 16=i∧(i + 16 * t + 32 * o) / 16 % 2=t ∧
      (i + 16 * t + 32 * o) / 32=o :=
  ⟨by omega,by omega,by omega⟩
theorem perm5 (g:ℕ→ℕ→ℕ→ℕ→ℕ→E2) (A B C D E:Finset ℕ) :
    ∑ o∈D,∑ t∈A,∑ i∈C,∑ z∈E,∑ y∈B,g t y i o z =
      ∑ t∈A,∑ y∈B,∑ i∈C,∑ o∈D,∑ z∈E,g t y i o z:=by
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun t _ ↦ ?_)
  have h1 : ∀ o i,∑ z∈E,∑ y∈B,g t y i o z = ∑ y∈B,∑ z∈E,g t y i o z :=
    fun _ _ ↦ Finset.sum_comm
  simp only [h1]
  refine Finset.sum_comm.trans ?_
  have h2 : ∀ i,∑ o∈D,∑ y∈B,∑ z∈E,g t y i o z = ∑ y∈B,∑ o∈D,∑ z∈E,g t y i o z :=
    fun _ ↦ Finset.sum_comm
  simp only [h2]
  exact Finset.sum_comm
theorem FeF_nil (P:ℕ) (q:Stack) (rm:List E2) (rt:E2) (mu w:List E2) :
    FeF P q rm rt mu w []=Tsum P q rm rt mu w:=by
  rw [FeF,cubeSumF_nil]
  have hu : ∀ u∈range (2 ^ 8),∑ z∈range 64,
      (∑ n∈range (2 ^ 8),eqAtF (bitsF u 8) n * aE rt mu w z n) *
        ∑ n∈range (2 ^ 8),eqAtF (bitsF u 8) n * bE P q rm z n =
      ∑ z∈range 64,aE rt mu w z u * bE P q rm z u:=fun u hu ↦
    Finset.sum_congr rfl fun z _ ↦ by
      rw [sum_eqAtF_bitsF (Finset.mem_range.1 hu),sum_eqAtF_bitsF (Finset.mem_range.1 hu)]
  rw [Finset.sum_congr rfl hu,sum8]
  have hab : ∀ o∈range 8,∀ t∈range 2,∀ i∈range 16,
      ∑ z∈range 64,aE rt mu w z (i + 16 * t + 32 * o) * bE P q rm z (i + 16 * t + 32 * o) =
      ∑ z∈range 64,∑ y∈range (2 ^ P),eqAtF [rt] t * (eqAtF rm y * (mu.getD i 0 *
        (pwT w t o z * cb q z (i + 16 * y + 2 ^ (P + 4) * t + 2 ^ (P + 5) * o)))):=by
    intro o _ t ht i hi
    obtain ⟨e1,e2,e3⟩:=idx8 o (Finset.mem_range.1 hi) (Finset.mem_range.1 ht)
    simp only [aE,bE,e1,e2,e3,Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
  rw [Finset.sum_congr rfl fun o ho ↦ Finset.sum_congr rfl fun t ht ↦
    Finset.sum_congr rfl fun i hi ↦ hab o ho t ht i hi,perm5]
  simp only [Tsum,Hx,Finset.mul_sum]
theorem rho_split {ϱ:List E2} (hϱ:ϱ.length=8):ϱ=ϱ.take 4 ++ [ϱ.getD 4 0] ++ ϱ.drop 5:=by
  match ϱ,hϱ with
  | _ :: _ :: _ :: _ :: _ :: _,_ => rfl
theorem rho_drop4 {ϱ:List E2} (hϱ:ϱ.length=8):ϱ.drop 4=[ϱ.getD 4 0] ++ ϱ.drop 5:=by
  match ϱ,hϱ with
  | _ :: _ :: _ :: _ :: _ :: _,_ => rfl
theorem split_rho {ϱ:List E2} (hϱ:ϱ.length=8) (G:ℕ→E2) :
    ∑ n∈range (2 ^ 8),eqAtF ϱ n * G n =
      ∑ o∈range 8,eqAtF (ϱ.drop 5) o * ∑ t∈range 2,eqAtF [ϱ.getD 4 0] t *
        ∑ x∈range 16,eqAtF (ϱ.take 4) x * G (x + 16 * t + 32 * o):=by
  have h4:(ϱ.take 4).length=4:=by simp [hϱ]
  have h3:(ϱ.drop 5).length=3:=by simp [hϱ]
  have hs:=split3 (ϱ.take 4) h4 (ϱ.getD 4 0) (ϱ.drop 5) G
  rw [← rho_split hϱ,h3] at hs
  exact hs
theorem aE_full {ϱ:List E2} (hϱ:ϱ.length=8) (rt:E2) (mu w:List E2) (z:ℕ) :
    ∑ n∈range (2 ^ 8),eqAtF ϱ n * aE rt mu w z n =
      MuTF mu (ϱ.take 4) * treeWt rt (ϱ.getD 4 0) w (ϱ.drop 5) z:=by
  rw [split_rho hϱ]
  have hin : ∀ o t,t < 2 → ∑ x∈range 16,eqAtF (ϱ.take 4) x * aE rt mu w z (x + 16 * t + 32 * o) =
      eqAtF [rt] t * pwT w t o z * MuTF mu (ϱ.take 4):=by
    intro o t ht
    rw [MuTF,Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    obtain ⟨e1,e2,e3⟩:=idx8 o (Finset.mem_range.1 hx) ht
    rw [aE,e1,e2,e3]
    ring
  rw [Finset.sum_congr rfl fun o _ ↦ congrArg _ (Finset.sum_congr rfl fun t ht ↦
    congrArg _ (hin o t (Finset.mem_range.1 ht)))]
  rw [treeWt,Finset.mul_sum]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  rw [sum_two,eq1_zero,eq1_one,eq1_zero,eq1_one,pwT_zero,pwT_one]
  ring
theorem bE_full {P:ℕ} (q:Stack) {rm:List E2} (hrm:rm.length=P)
    {ϱ:List E2} (hϱ:ϱ.length=8) (z:ℕ) :
    ∑ n∈range (2 ^ 8),eqAtF ϱ n * bE P q rm z n =
      ∑ x∈range (2 ^ (P + 5 + 4)),eqAtF (ϱ.take 4 ++ rm ++ ϱ.drop 4 ++ [0]) x *
        bitF ((q x).toBitVec.getLsbD z):=by
  have hlen:(ϱ.take 4 ++ rm ++ ϱ.drop 4).length=P + 8:=by simp [hrm,hϱ]; omega
  rw [show P + 5 + 4=(P + 8) + 1 by omega,sum_eqAtF_append_zero hlen]
  have h4:(ϱ.take 4).length=4:=by simp [hϱ]
  have h3:(ϱ.drop 5).length=3:=by simp [hϱ]
  have h4m:(ϱ.take 4 ++ rm).length=4 + P:=by simp [hϱ,hrm]
  have hs2:=split3 (ϱ.take 4 ++ rm) h4m (ϱ.getD 4 0) (ϱ.drop 5) (cb q z)
  rw [h3,show 4 + P + 1 + 3=P + 8 by ring] at hs2
  have hpt:ϱ.take 4 ++ rm ++ ϱ.drop 4=ϱ.take 4 ++ rm ++ [ϱ.getD 4 0] ++ ϱ.drop 5:=by
    simp only [rho_drop4 hϱ,List.append_assoc]
  show _ = ∑ x∈range (2 ^ (P + 8)),eqAtF (ϱ.take 4 ++ rm ++ ϱ.drop 4) x * cb q z x
  rw [hpt,hs2,split_rho hϱ]
  refine Finset.sum_congr rfl fun o _ ↦ congrArg _ (Finset.sum_congr rfl fun t ht ↦ congrArg _ ?_)
  have hc:=col_splitF (s:=rm) h4 (fun x ↦ cb q z (x + 2 ^ (4 + P) * t + 2 ^ (4 + P + 1) * o))
  rw [hrm] at hc
  rw [hc]
  simp only [bE,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x hx ↦ ?_
  obtain ⟨e1,e2,e3⟩:=idx8 o (Finset.mem_range.1 hx) (Finset.mem_range.1 ht)
  rw [e1,e2,e3]
  have ex:x + 16 * y + 2 ^ (P + 4) * t + 2 ^ (P + 5) * o =
      x + 2 ^ 4 * y + 2 ^ (4 + P) * t + 2 ^ (4 + P + 1) * o:=by
    rw [show P + 4=4 + P by ring,show P + 5=4 + P + 1 by ring]; rfl
  rw [ex]
  ring
theorem take_succ_getD (l:List E2) {n:ℕ} (h:n < l.length) :
    l.take (n + 1)=l.take n ++ [l.getD n 0]:=by
  rw [List.take_add_one,List.getElem?_eq_getElem h,List.getD_eq_getElem _ _ h]
  rfl
theorem point_split {P:ℕ} {l:List E2} (hl:l.length=P + 1) :
    l=l.take P ++ [l.getD P 0]:=by
  have h1:l.take (P + 1)=l:=List.take_of_length_le (by omega)
  rw [take_succ_getD l (by omega)] at h1
  exact h1.symm
theorem claimTrue_of_treeV' {P:ℕ} (q:Stack) (claim:KClaim E2)
    (hshape:ClaimShapeF P claim)
    (h:treeV' (P + 5) claim =
      FeF P q (claim.point.take P) (claim.point.getD P 0) claim.mu claim.weights []) :
    ClaimTrueF (statesOfS Shape.tape P (fun _ x ↦ inTree (P + 5) q x) 24) P claim:=by
  have hm:(claim.point.take P).length=P:=by simp [hshape.2.1]
  have hcs:=claimSum_tree q _ hm (claim.point.getD P 0) hshape.1 claim.weights
  rw [← point_split hshape.2.1] at hcs
  rw [FeF_nil,treeV',Nat.add_sub_cancel] at h
  rw [ClaimTrueF,hcs,← h]
  have h2:=CharTwo.add_self_eq_zero (sumF claim.mu *
    ((1 + claim.point.getD P 0) * cW claim.weights cPbits +
      claim.point.getD P 0 * cW claim.weights cLbits))
  calc claim.value
      = claim.value + (sumF claim.mu * ((1 + claim.point.getD P 0) * cW claim.weights cPbits +
          claim.point.getD P 0 * cW claim.weights cLbits) +
        sumF claim.mu * ((1 + claim.point.getD P 0) * cW claim.weights cPbits +
          claim.point.getD P 0 * cW claim.weights cLbits)):=by rw [h2,add_zero]
    _=_:=by ring
theorem final_tree {P:ℕ} (q:Stack) (claim:KClaim E2)
    (hshape:ClaimShapeF P claim) {ϱ s:List E2} (hϱ:ϱ.length=8) (value:E2)
    (hs:SlicesTrue6 (P + 5 + 4) q (ϱ.take 4 ++ claim.point.take P ++ ϱ.drop 4 ++ [0]) s)
    (hc:multilinearEvalF claim.mu (ϱ.take 4) * ∑ z∈range 64,treeWt (claim.point.getD P 0)
      (ϱ.getD 4 0) claim.weights (ϱ.drop 5) z * s.getD z 0=value) :
    value=FeF P q (claim.point.take P) (claim.point.getD P 0) claim.mu claim.weights ϱ:=by
  have hrm:(claim.point.take P).length=P:=by simp [hshape.2.1]
  rw [← hc,FeF,cubeSumF_full _ hϱ,multilinearEvalF_mu hshape.1 (by simp [hϱ]),Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  rw [aE_full hϱ,bE_full q hrm hϱ,hs.2.2 z (Finset.mem_range.1 hz)]
  ring
noncomputable def treeEndSpec {β:Type} {C:List Ev→Set β} [Finite β] (hst:Stable C)
    (hcard : ∀ h,(C h).ncard≤1) (R:β→Prop) (stk:β→Stack) (P:ℕ)
    (claim:KClaim E2) (hshape:ClaimShapeF P claim) {T:ℝ≥0∞} (hT:T≤εS) :
    Spec (treeEnd6 (P + 5) claim)
      (Doomed C (fun q ↦ ClaimTrueF (statesOfS Shape.tape P (fun _ x ↦ inTree (P + 5) (stk q) x) 24) P claim∧R q))
      (fun en hist ↦ en.ϱ.length=8∧en.pt.length=P + 5 + 4∧en.s.length=64 ∧
        Doomed C (fun q ↦ SlicesTrue6 (P + 5 + 4) (stk q) en.pt en.s∧R q) hist) εS 0 T :=
  ((sumcheckGSpec (T:=0) hst hcard R
      (FeF_plain P stk (claim.point.take P) (claim.point.getD P 0) claim.mu claim.weights)
      (count:=3) (by norm_num) (by norm_num) (g:=gC2) (by norm_num)
      errG_c2 8 [] (treeV' (P + 5) claim) (by simp)).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv,hR⟩ ↦ ⟨claimTrue_of_treeV' (stk q) claim hshape hv,hR⟩)
    (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun lv ↦
  if hy:lv.1.length=8 then
    ((e2ReadsSpec (T:=T) hst _ hT 63).mono (fun _ hd ↦ hd.2) (fun _ _ h' ↦ h') le_rfl le_rfl
      le_rfl).bind' fun s ↦
    (Spec.require
      (Pre:=fun h ↦ s.length=63 + 1∧Doomed C (fun q ↦ lv.2=FeF P (stk q)
        (claim.point.take P) (claim.point.getD P 0) claim.mu claim.weights ([] ++ lv.1)∧R q) h)
      (Post:=fun _ h ↦ s.length=63 + 1∧Doomed C (fun q ↦ SlicesTrue6 (P + 5 + 4) (stk q)
        (lv.1.take 4 ++ claim.point.take (P + 5 - 5) ++ lv.1.drop 4 ++ [0]) s∧R q) h)
      fun _ hd hc ↦ ⟨hd.1,Doomed.mono hd.2 fun q ⟨hs,hR⟩ ↦ ⟨by
        rw [Nat.add_sub_cancel] at hs hc
        rw [List.nil_append]
        exact final_tree (stk q) claim hshape hy _ hs hc,hR⟩⟩).bind' fun _ ↦
    (Spec.ret (⟨lv.1,lv.1.take 4 ++ claim.point.take (P + 5 - 5) ++ lv.1.drop 4 ++ [0],s⟩:EndOut)).mono
      (fun _ hd ↦ ⟨hy,by simp [hy,hshape.2.1]; omega,hd.1,hd.2⟩) (fun _ _ h' ↦ h') le_rfl
      le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hy hd.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
end Lvm6.K
end

-- Lvm6KTreeSpec.lean
section
set_option autoImplicit false
namespace Lvm6.K
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakGkr (laneWord roundsFrom)
open Lvm.E2V Lvm6.KPack
open Lvm.ASM (εS)
open RecursionFast
open Finset
open scoped ENNReal
variable {β:Type} {C:List Ev→Set β} [Finite β]
noncomputable def kReadsSpec (hst:Stable C) (A:β→Prop) {T:ℝ≥0∞} (hT:T≤εS) :
    (n:ℕ)→Spec (kReads (n + 1)) (Doomed C A) (fun xs h ↦ xs.length=n + 1∧Doomed C A h) εS 0 T
  | 0 => (doomRead hst A hT).bind' fun x ↦
      (Spec.ret (Post:=fun xs h ↦ xs=[]∧Doomed C A h) []).mono
        (fun _ hd ↦ ⟨rfl,hd⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl |>.bind' fun xs ↦
          (Spec.ret (x.limb 0 :: xs)).mono (fun _ h ↦ ⟨by simp [h.1],h.2⟩) (fun _ _ h ↦ h) le_rfl
            le_rfl le_rfl
  | n + 1 => (doomRead (T:=0) hst A zero_le).bind' fun x ↦
      ((kReadsSpec hst A hT n).mono (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl zero_le le_rfl).bind'
        fun xs ↦ (Spec.ret (x.limb 0 :: xs)).mono (fun _ h ↦ ⟨by simp [h.1],h.2⟩)
          (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
theorem grp_rho {c:ℕ} (hc:c≤25):grpEps 1 c 5≤epsS:=by
  unfold grpEps epsS
  have:(c:ℚ)≤25:=by exact_mod_cast hc
  calc (1:ℚ) * c / 2 ^ (128 + 5)≤1 * 25 / 2 ^ (128 + 5):=by gcongr
    _≤25 / 2 ^ 133:=by norm_num
def treeProgFlat (P:ℕ):VerifierProgram TreeOut :=
  kReads (3 + 1) >>= fun δ ↦
  gPoint gRho (P + 3) >>= fun ρ ↦
  e2Reads (7 + 1) >>= fun dd ↦
  e2Sample gU >>= fun u ↦
  e2Reads (20 + 1) >>= fun o' ↦
  kHead6 (P + 5) (u :: ρ) (oLow u dd ++ o') >>= fun hd ↦
  treeEnd6 (P + 5) hd.claim >>= fun en ↦
  pure ⟨δ,ρ,dd,u,oLow u dd ++ o',hd,en⟩
theorem treeProg_flat (P:ℕ):treeProg (P + 5)=treeProgFlat P:=by
  simp only [treeProg,treeProgFlat,show P + 5 - 2=P + 3 by omega]
theorem oLow_append_getD (u:E2) (dd o':List E2) {m:ℕ} (hm:m < 4) :
    (oLow u dd ++ o').getD m 0=(oLow u dd).getD m 0:=by
  rw [List.getD_append _ _ _ _ (by simp [oLow,hm])]
theorem treeCols_inv {N:ℕ} {Q:Stack} {h:Digest} {out:TreeOut}
    (hc : ∀ c∈treeCols (N + 1) h out,ColTrue (N + 1 + 4) Q c) :
    WireOk (N + 1) Q out.δ out.ρ out.dd∧RootOk (N + 1) Q h:=by
  have hL : ∀ m < 4,stepMleK (N + 1 + 4) (out.ρ ++ [0] ++ bitsF m 3 ++ [0]) Q =
      out.dd.getD m 0 + eqAtF out.ρ 0 * kF (out.δ.getD m 0):=fun m hm ↦
    (hc (out.ρ ++ [0] ++ bitsF m 3 ++ [0],out.dd.getD m 0 + eqAtF out.ρ 0 * kF (out.δ.getD m 0))
      (List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.2 ⟨m,List.mem_range.2 hm,rfl⟩)))).2
  have hR : ∀ m < 4,stepMleK (N + 1 + 4) (out.ρ ++ [0] ++ bitsF (4 + m) 3 ++ [0]) Q=out.dd.getD (4 + m) 0 :=
    fun m hm ↦ (hc (out.ρ ++ [0] ++ bitsF (4 + m) 3 ++ [0],out.dd.getD (4 + m) 0)
      (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.2 ⟨m,List.mem_range.2 hm,rfl⟩)))).2
  have hB : ∀ m < 4,stepMleK (N + 1 + 4) (bitsF 0 (N + 1) ++ bitsF (4 + m) 3 ++ [0]:List E2) Q =
      kF (K.ofLane (dLane h m)):=fun m hm ↦
    (hc ((bitsF 0 (N + 1) ++ bitsF (4 + m) 3 ++ [0]:List E2),kF (K.ofLane (dLane h m)))
      (List.mem_append_right _ (List.mem_map.2 ⟨m,List.mem_range.2 hm,rfl⟩))).2
  refine ⟨⟨hL,hR⟩,fun m hm ↦ ?_⟩
  have:=hB m hm
  rw [stepMle_boolpt (κ:=N + 1) Q (Nat.two_pow_pos _) (by omega),zero_add] at this
  exact kF_inj this
open Classical in
noncomputable def treeSpecW (hst:Stable C) (hcard : ∀ hh,(C hh).ncard≤1) (stk:β→Stack)
    (h:Digest) (R:β→Prop) {T:ℝ≥0∞} (hT:T≤εS) (P:ℕ) (h21:P≤21) :
    Spec (treeProg (P + 5)) (Doomed C (fun q ↦ TreeOkG (P + 5) (stk q) h∧R q))
      (fun out hist ↦ TreeShape (P + 5) out ∧
        Doomed C (fun q ↦ TreeClaims (P + 5) (stk q) h out∧R q) hist) εS 0 T :=
  Spec.congr (treeProg_flat P).symm <|
  ((kReadsSpec (T:=0) hst (fun q ↦ TreeOkG (P + 5) (stk q) h∧R q) zero_le 3).mono
    (fun _ h' ↦ h') (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun δ ↦
  if hδ:δ.length=3 + 1 then
  ((gPointSpec (T:=0) hst hcard (g:=gRho) (by norm_num) (P + 3)
      (AliveR (P + 5) stk h R δ) (errG 0 1)
      (fun acc q hq ↦ aliveR_escape (N:=P + 4) stk h R δ acc q hq)
      εS_lt_one (grp_le (grp_rho (by omega)))).mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ha ↦ treeOkG_of_aliveR (N:=P + 4) ha)
    (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun ρ ↦
  if hρ:ρ.length=P + 4 then
  ((e2ReadsSpec (T:=0) hst (fun q ↦ AliveR (P + 5) stk h R δ ρ q) zero_le 7).mono
    (fun _ hd ↦ hd.2) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun dd ↦
  if hdd:dd.length=7 + 1 then
  ((doomE2SampleSpec (T:=0) hst hcard (g:=gU) (fun q ↦ AliveR (P + 5) stk h R δ ρ q)
      (fun u q ↦ AliveU (P + 5) stk h R δ ρ dd u q) (errG gU 1)
      (fun q hq ↦ aliveU_escape (N:=P + 4) (by norm_num) stk h R δ hρ dd q hq) errG_c1).mono
    (fun _ hd ↦ hd.2) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun u ↦
  ((e2ReadsSpec (T:=0) hst (fun q ↦ AliveU (P + 5) stk h R δ ρ dd u q) zero_le 20).mono
    (fun _ h' ↦ h') (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun o' ↦
  if ho':o'.length=20 + 1 then
  let R':β→Prop:=fun q ↦ WireOk (P + 5) (stk q) δ ρ dd∧RootOk (P + 5) (stk q) h∧R q
  ((headSpec (T:=0) hst hcard R' (fun q ↦ inTree (P + 5) (stk q)) P
      (inst:=u :: ρ) (output:=oLow u dd ++ o')
      (by simp [hρ]) (by simp [oLow,ho']) errG_c2').mono
    (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hout,hW,hroot,hR⟩ ↦
      ⟨hW,hroot,fun m hm ↦ by
        have:=hout m (by omega)
        rw [oLow_append_getD u dd o' hm] at this
        exact this,hR⟩)
    (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun hd ↦
  if hhd:hd.lanes.length=5∧ClaimShapeF P hd.claim then
  ((treeEndSpec hst hcard R' stk P hd.claim hhd.2 hT).mono
    (fun _ hd' ↦ Doomed.mono hd'.2.2 fun q ⟨hct,hR'⟩ ↦ ⟨hct,hR'⟩)
    (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl).bind' fun en ↦
  (Spec.ret (Post:=fun out hist ↦ TreeShape (P + 5) out ∧
      Doomed C (fun q ↦ TreeClaims (P + 5) (stk q) h out∧R q) hist)
    (⟨δ,ρ,dd,u,oLow u dd ++ o',hd,en⟩:TreeOut)).mono
    (fun _ hd' ↦ ⟨⟨hδ,by simp [hρ],hdd,by simp [oLow,ho'],hhd.1,by simpa using hhd.2,hd'.1,
        hd'.2.1,hd'.2.2.1⟩,
      Doomed.mono hd'.2.2.2 fun q ⟨⟨hcols,hsl⟩,hR⟩ ↦ by
        obtain ⟨hW,hroot⟩:=treeCols_inv (N:=P + 4) (out:=⟨δ,ρ,dd,u,oLow u dd ++ o',hd,en⟩) hcols
        exact ⟨hsl,hW,hroot,hR⟩⟩)
    (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd' ↦ hhd ⟨hd'.1,hd'.2.1⟩) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd' ↦ ho' hd'.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd' ↦ hdd hd'.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd' ↦ hρ (hd'.1.trans (by omega))) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd' ↦ hδ hd'.1) (fun _ _ h' ↦ h') le_rfl le_rfl le_rfl
theorem treeSpec (κ:ℕ) (h5:5≤κ) (h26:κ≤26):TreeSpecStmt κ:=by
  intro β _ C hst hcard stk h R T hT
  obtain ⟨P,rfl⟩ : ∃ P,κ=P + 5:=⟨κ - 5,by omega⟩
  exact ⟨treeSpecW hst hcard stk h R hT P (by omega)⟩
def treeProgS29 (sh:Lvm6.Shape) (x:Lvm6.Hdr):VerifierProgram Lvm6.TreeOut :=
  if sh.M=sh.logN + 5∧4≤sh.logN∧sh.logN≤25 then
    treeProg (sh.logN + 1) >>= fun out ↦ pure (toS (sh.logN + 1) x.h out)
  else VerifierProgram.fail
theorem treeSpecS:Stmt.treeSpec treeProgS29:=by
  intro sh x
  by_cases hs:sh.M=sh.logN + 5∧4≤sh.logN∧sh.logN≤25
  · simp only [treeProgS29,if_pos hs]
    have hμ:sh.M=sh.logN + 1 + 4:=by omega
    refine doomSpec_of fun {β} _ C hst hcard stk R ↦ ?_
    obtain ⟨S⟩:=treeSpec (sh.logN + 1) (by omega) (by omega) C hst hcard stk x.h R 0 zero_le
    refine ⟨(S.mono (fun _ hd ↦ Doomed.mono hd fun q ⟨hq,hR⟩ ↦
      ⟨treeOkG_treeOkAt sh.logN (stk q) x.h hq,hR⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind'
        fun out ↦ (Spec.ret (Post:=fun o hist ↦
          Doomed C (fun q ↦ o.Holds sh.M (stk q)∧R q) hist) (toS (sh.logN + 1) x.h out)).mono
      (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hh,hR⟩ ↦
        ⟨treeClaims_of_holds (by omega) hd.1 x.h (stk q) (hμ ▸ hh),hR⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl⟩
  · simp only [treeProgS29,if_neg hs]
    intro C R G _ _
    exact ⟨Spec.fail⟩
end Lvm6.K
end
