import ProjectedReadResource
set_option maxRecDepth 4000
set_option maxHeartbeats 3000000
namespace Lvm6.X
open RecursionFast Lvm.X Multiproof.TruncatedMerkle
def ht6:ℕ→ℕ
  | 0 => 20
  | 1 => 18
  | 2 => 17
  | 3 => 17
  | _ => 16
def lv6:ℕ→ℕ
  | 0 => 5
  | 1 => 4
  | 2 => 3
  | _ => 5
def occ6:ℕ→ℕ
  | 0 => 27
  | _ => 32
def rows6 (i:ℕ) (L:Log) (cap:List Digest) (p:ℕ):List BF64 :=
  projectedRow (ht6 i) (lv6 i) 0 (occ6 i) L cap p
def slot6 (row:List BF64) (s:ℕ):BF64:=row.getD (31 - s) 0
def capOf6 (π:Proof) (off lv:ℕ):List Digest :=
  (List.range (2 ^ lv)).map fun e => xWin π (off + 32 * e)
@[simp] theorem capOf6_length (π:Proof) (off lv:ℕ):(capOf6 π off lv).length=2 ^ lv:=by
  simp [capOf6]
def read6IR (i bX pL capW wB:ℕ):XIR :=
  projectedReadIR bX pL capW wB (2 ^ ht6 i) (ht6 i - lv6 i) 0 (occ6 i)
theorem wf_read6IR (i bX pL capW wB:ℕ):WF (read6IR i bX pL capW wB) :=
  wf_projectedReadIR ..
theorem noLoopT_read6IR (i bX pL capW wB:ℕ):NoLoopT (read6IR i bX pL capW wB) :=
  noLoop_projectedReadIR ..
theorem outs_read6IR (i bX pL capW wB t:ℕ):outs (read6IR i bX pL capW wB) t=0 :=
  outs_projectedReadIR ..
def readSize6:Nat→Nat
  | 0 => 4052
  | 1 => 3803
  | 2 => 3803
  | 3 => 3305
  | _ => 3056
theorem sizeIR_read6IR (i bX pL capW wB:ℕ):sizeIR (read6IR i bX pL capW wB)=readSize6 i:=by
  rw [read6IR,size_projectedReadIR]
  rcases i with _ | _ | _ | _ | i <;> simp [ht6,lv6,readSize6]
theorem ht6_le (i:ℕ):ht6 i≤21:=by
  unfold ht6; split <;> omega
theorem lv6_le_ht6 (i:ℕ):lv6 i≤ht6 i:=by
  unfold lv6 ht6; split <;> split <;> omega
theorem occ6_le (i:ℕ):occ6 i≤64:=by
  unfold occ6; split <;> omega
def readCost6:Nat→Nat
  | 0 => 110517813262
  | 1 => 25946750990
  | 2 => 12973375502
  | 3 => 11257905166
  | _ => 5200085006
theorem cost_read6IR (i bX pL capW wB t:ℕ) :
    cost (read6IR i bX pL capW wB) t=readCost6 i:=by
  have h1:2 ^ ht6 i≤2 ^ 21:=Nat.pow_le_pow_right (by norm_num) (ht6_le i)
  have h2:=occ6_le i
  rw [read6IR,cost_projectedReadIR _ _ _ _ _ _ _ _ _ (by omega) (by decide) (by omega)]
  rcases i with _ | _ | _ | _ | i <;> simp [ht6,lv6,occ6,readCost6]
theorem cost6_reads (bX pL:ℕ) (capW wB:ℕ→ℕ) (t:ℕ) :
    (List.range 3).foldr (fun i a => cost (read6IR i bX pL (capW i) (wB i)) t + a) 0=149437939754:=by
  simp only [List.range_succ,List.range_zero,List.nil_append,List.cons_append,List.foldr_cons,
    List.foldr_nil,cost_read6IR]
  decide
theorem capOf6_tape (c:Digest) (π:Proof) (L:Log) {a lv:ℕ} (hπ:8 * a + 32 * 2 ^ lv≤π.size)
    (e:ℕ) (he:e < (capOf6 π (8 * a) lv).length) (m:ℕ) (hm:m < 4) :
    (extractorInput c π L).toArray.getD (5 + a + 4 * e + m) 0 =
      (packBytes (capOf6 π (8 * a) lv)[e].toList).getD m 0:=by
  rw [capOf6_length] at he
  have hw:8 * (a + 4 * e) + 32≤π.size:=by
    have:32 * (e + 1)≤32 * 2 ^ lv:=Nat.mul_le_mul_left _ he
    omega
  have hj:a + 4 * e + m < (π.size + 7) / 8:=by omega
  simp only [capOf6,List.getElem_map,List.getElem_range]
  rw [show 8 * a + 32 * e=8 * (a + 4 * e) by ring,cr_win_getD π hw hm,Array.getD_eq_getD_getElem?,
    List.getElem?_toArray,← List.getD_eq_getElem?_getD,show 5 + a + 4 * e + m=5 + (a + 4 * e + m) by ring,
    tape_getD_proof c π L hj,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem]
  rfl
theorem read6IR_sem {i bX pL:ℕ} (hbX:regs≤bX) (hbX2:bX≤2 ^ 60) (hpL:pL≤2 ^ 60)
    (c:Digest) (π:Proof) (L:Log) (hlabels:(L.map logicalAnswer).Nodup) (hs:5 + (π.size + 7) / 8=pL)
    (hq : ∀ e∈L,e.1.size < 2 ^ 64) (ht:(extractorInput c π L).length≤2 ^ 64)
    (s:St) (hM:Inv s.M) (hsz:bX + L.length + L.length≤s.M.size)
    (s₂:St) (hM₂:Inv s₂.M) (hsz₂:bX≤s₂.M.size)
    (hX₂ : ∀ a < L.length,rd s₂.M (bX + a) =
      rd (semXIR (extractorInput c π L).toArray (idxIR4 bX pL) s).M (bX + a))
    {capW wB:ℕ} {cap:List Digest} (hcl:cap.length=2 ^ lv6 i)
    (hcw:capW + 4 * 2 ^ lv6 i < 2 ^ 62)
    (hcap : ∀ e (he:e < cap.length),∀ m < 4,
      (extractorInput c π L).toArray.getD (capW + 4 * e + m) 0=(packBytes cap[e].toList).getD m 0)
    (hwB:regs≤wB) (hwB2:wB + occ6 i * 2 ^ ht6 i≤bX) :
    (∀ p < 2 ^ ht6 i,∀ t < occ6 i,
      rdK (semXIR (extractorInput c π L).toArray (read6IR i bX pL capW wB) s₂).M (wB + occ6 i * p + t) =
        (rows6 i L cap p).getD t 0) ∧
    (∀ y,regs≤y→(y < wB∨wB + occ6 i * 2 ^ ht6 i≤y) →
      rd (semXIR (extractorInput c π L).toArray (read6IR i bX pL capW wB) s₂).M y=rd s₂.M y) ∧
    (∀ a < L.length,
      rd (semXIR (extractorInput c π L).toArray (read6IR i bX pL capW wB) s₂).M (bX + a)=rd s₂.M (bX + a)) ∧
    Inv (semXIR (extractorInput c π L).toArray (read6IR i bX pL capW wB) s₂).M:=by
  have hlh:=lv6_le_ht6 i
  have hh:=ht6_le i
  have hh2:2 ^ ht6 i≤2 ^ 21:=Nat.pow_le_pow_right (by norm_num) hh
  have hcl' : ∀ q < 2 ^ ht6 i,q / 2 ^ (ht6 i - lv6 i) < cap.length:=fun q hq => by
    rw [hcl,Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),← Nat.pow_add,Nat.add_sub_cancel' hlh]
    exact hq
  have r:=projectedReadIR_sem hbX hbX2 hpL c π L hlabels hs hq ht s hM hsz s₂ hM₂ hsz₂ hX₂ (ht':=ht6 i) (lv:=lv6 i) (z:=0)
    (occ:=occ6 i) (capW:=capW) (wB:=wB) hcl' (by rw [hcl]; exact hcw) (by omega) (by omega)
    (by have:=occ6_le i; omega) hcap hwB (by simpa using hwB2)
  simp only [Nat.zero_add] at r
  exact r
end Lvm6.X
