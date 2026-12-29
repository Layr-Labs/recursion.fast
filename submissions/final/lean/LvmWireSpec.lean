import LvmWireKernel
import LvmKeccakCaller
import LvmChainTable
import LvmSpongeTableLink
-- New for lvm2 (WP T-W): the tape's wiring phase (BLUEPRINT2 §1.2 T3–T4) as doom specifications on
-- leanVM's DSL. The pieces are v1's: plain sumcheck rounds (`sumcheckSpec`, `LvmKeccakRounds`), the
-- lane sumcheck before a ring switch (`G2`/`sliceExt_y`, `LvmChainTableLinkMath`) made generic in the
-- block (`slotSpec`), and ring switching with a carried predicate (`ringColSpec`); the kernels are
-- T-K's (`LvmWireKernel`).




section
set_option autoImplicit false
namespace Lvm.KG
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakGkr Lvm.KSponge
def rowBits (F:ℕ→ℕ→K) (x j:ℕ):Bool:=(F x (j / 64)).toBitVec.getLsbD (j % 64)
def chainIn (s:RecursionFast.Digest) (n:ℕ) (D:ℕ→ℕ→K) (i:ℕ):RecursionFast.Keccak.State :=
  if i=0 then pad43St (digestBits s)
  else if i < n then pad43St (rowBits D (i - 1))
  else zeroSt
structure ChainTapeRel (w:ℕ) (s:RecursionFast.Digest) (n:ℕ) (hd:RecursionFast.Digest)
    (D:ℕ→ℕ→K):Prop where
  out : ∀ x < 2 ^ w,∀ l < 4,D x l=laneWord (keccakF1600 (chainIn s n D x)) l
  last : ∀ l < 4,D (n - 1) l=K.ofLane (RecursionFast.Keccak.blockLane hd.toArray l)
theorem rowBits_eq {D:ℕ→ℕ→K} {x:ℕ} {a:RecursionFast.Keccak.State}
    (hout : ∀ l < 4,D x l=laneWord (keccakF1600 a) l) {j:ℕ} (hj:j < 256) :
    rowBits D x j=digestBits (stDigest (RecursionFast.Keccak.keccakF a)) j:=by
  rw [rowBits,hout _ (by (clear * - hj; omega)),digestBits,dite_eq_left hj,
    stDigest_bit _ (by (clear * - hj; omega)) (Nat.mod_lt _ (by decide)),keccakF1600_eq',
    show 8 * (j / 8) + j % 8=j from Nat.div_add_mod j 8,stBit,dite_eq_left (by (clear * - hj; omega)),laneWord,
    K.ofLane,lane_eq _ (by (clear * - hj; omega))]
  rfl
def ksVirt (hs:ℕ) (Y Msg:ℕ→ℕ→K) (cont:ℕ→Bool) (k:ℕ):K :=
  (if cont (k % 2 ^ hs) then Y (k % 2 ^ hs - 1) (k / 2 ^ hs) else 0) +
    (if k / 2 ^ hs < 17 then Msg (k % 2 ^ hs) (k / 2 ^ hs) else 0)
def msgOf (hr:ℕ) (M XM:ℕ→ℕ→K) (j l:ℕ):K:=if j < 2 ^ hr then M j l else XM j l
def tapeIn (w hs:ℕ) (s:RecursionFast.Digest) (n:ℕ) (D Y Msg:ℕ→ℕ→K) (cont:ℕ→Bool)
    (i:ℕ):RecursionFast.Keccak.State :=
  if i < 2 ^ w then chainIn s n D i
  else if i - 2 ^ w < 2 ^ hs then inState hs (ksVirt hs Y Msg cont) 0 (i - 2 ^ w)
  else zeroSt
structure TapeRel (w hs:ℕ) (s:RecursionFast.Digest) (n:ℕ) (hd:RecursionFast.Digest)
    (D Y Msg:ℕ→ℕ→K) (cont:ℕ→Bool):Prop where
  chain:ChainTapeRel w s n hd D
  sponge : ∀ j < 2 ^ hs,∀ l < 25,
    Y j l=laneWord (keccakF1600 (tapeIn w hs s n D Y Msg cont (2 ^ w + j))) l
theorem spongeRel_of_tape {w hs:ℕ} {s hd:RecursionFast.Digest} {n:ℕ} {D Y Msg:ℕ→ℕ→K}
    {cont:ℕ→Bool} (H:TapeRel w hs s n hd D Y Msg cont) (h0:cont 0=false) :
    SpongeRel hs (ksVirt hs Y Msg cont) Y Msg cont where
  out i hi l hl:=by
    rw [H.sponge i hi l hl,tapeIn,if_neg (by (clear * -; first | decide | (simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]; done) | ring1 | (clear * - w i; omega))),if_pos (by (clear * - hi; omega)),Nat.add_sub_cancel_left]
  link i hi l hl:=by
    rw [ksVirt,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos hs),Nat.div_eq_of_lt hi,zero_add]
  cont0:=h0
theorem msgOf_eq_ksMsg (hr:ℕ) (M XM:ℕ→ℕ→K) :
    msgOf hr M XM=ksMsg (2 ^ hr) M (fun i l ↦ XM (i + 2 ^ hr) l):=by
  funext j l
  unfold msgOf ksMsg
  split_ifs with h
  · rfl
  · show XM j l=XM (j - 2 ^ hr + 2 ^ hr) l
    rw [Nat.sub_add_cancel (by (clear * - hr j h; omega))]
end Lvm.KG
end
set_option autoImplicit false
namespace Lvm.KG
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete
open Lvm.KSponge Lvm.WK Finset
open scoped ENNReal
def omegaDot (ω:List E) (a:RecursionFast.Keccak.State):E :=
  ∑ j∈range 1600,ω.getD j 0 * bitE (sbit a j)
def InClaimTrue (lg:ℕ) (inp:ℕ→RecursionFast.Keccak.State) (claim:KeccakClaim):Prop :=
  claim.value = ∑ i∈range (2 ^ lg),iota claim.point claim.mu i * omegaDot claim.weights (inp i)
theorem inClaim_iff_tape {P:ℕ} (I:ℕ→RecursionFast.Keccak.State) (c:KeccakClaim) :
    ClaimTrue (tapeStates P I 24) P c↔InClaimTrue (P + 5) I c:=by
  rw [claimTrue_tapeStates]
  rfl
theorem claimTrue_of_inClaim {P:ℕ} (I:ℕ→RecursionFast.Keccak.State) (c:KeccakClaim)
    (h:InClaimTrue (P + 5) I c):ClaimTrue (tapeStates P I 24) P c :=
  (inClaim_iff_tape I c).mpr h
theorem doomed_inClaim_of_tape {β:Type} {C:List Ev→Set β} {P:ℕ}
    (Iq:β→ℕ→RecursionFast.Keccak.State) (c:KeccakClaim) (R:β→Prop) {hist:List Ev}
    (hd:Doomed C (fun q ↦ ClaimTrue (tapeStates P (Iq q) 24) P c∧R q) hist) :
    Doomed C (fun q ↦ InClaimTrue (P + 5) (Iq q) c∧R q) hist :=
  Doomed.mono hd fun q ⟨h,hR⟩ ↦ ⟨claimTrue_of_inClaim (Iq q) c h,hR⟩
def padDot (ω:List E) (y:ℕ→Bool):E := ∑ j∈range 1600,ω.getD j 0 * bitE (pad43Bit y j)
def c43Dot (ω:List E):E:=padDot ω (fun _ ↦ false)
def gDT (ω:List E) (D:ℕ→ℕ→K) (x:ℕ):E :=
  ∑ p∈range 256,ω.getD (8 + p) 0 * bitE (rowBits D x p)
def wireTarget (s:RecursionFast.Digest) (n:ℕ) (claim:KeccakClaim):E :=
  claim.value + iota claim.point claim.mu 0 * padDot claim.weights (digestBits s) +
    c43Dot claim.weights * (thrEval claim.point claim.mu (n - 1) + iota claim.point claim.mu 0)
theorem omegaDot_pad43 (ω:List E) (y:ℕ→Bool):omegaDot ω (pad43St y)=padDot ω y:=by
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj':=Finset.mem_range.1 hj
  rw [← stBit_eq_sbit _ hj',pad43St,stBit_ofBits _ hj']
theorem omegaDot_zero (ω:List E):omegaDot ω zeroSt=0 :=
  Finset.sum_eq_zero fun j hj ↦ by
    rw [← stBit_eq_sbit _ (Finset.mem_range.1 hj),stBit_zeroSt,bitE_false,mul_zero]
theorem padDot_split (ω:List E) (y:ℕ→Bool) :
    padDot ω y=c43Dot ω + ∑ p∈range 256,ω.getD (8 + p) 0 * bitE (y p):=by
  have hj : ∀ j,bitE (pad43Bit y j)=bitE (pad43Bit (fun _ ↦ false) j) +
      if 8≤j∧j < 264 then bitE (y (j - 8)) else 0:=by
    intro j
    unfold pad43Bit
    split_ifs <;> first | omega | simp
  rw [c43Dot,padDot,padDot,Finset.sum_congr rfl fun j _ ↦ by rw [hj j,mul_add],
    Finset.sum_add_distrib]
  refine congrArg (HAdd.hAdd _) ?_
  rw [show 1600=8 + (256 + 1336) from rfl,Finset.sum_range_add,Finset.sum_range_add]
  have h1 : ∑ j∈range 8,ω.getD j 0 * (if 8≤j∧j < 264 then bitE (y (j - 8)) else 0)=0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [if_neg (by have:=Finset.mem_range.1 hj; (clear * - this; omega)),mul_zero]
  have h3 : ∑ j∈range 1336,ω.getD (8 + (256 + j)) 0 *
      (if 8≤8 + (256 + j)∧8 + (256 + j) < 264 then bitE (y (8 + (256 + j) - 8)) else 0)=0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [if_neg (by (clear * -; first | decide | (simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]; done) | ring1 | (clear * - j; omega))),mul_zero]
  rw [h1,h3,zero_add,add_zero]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [if_pos (by have:=Finset.mem_range.1 hp; (clear * - this; omega)),Nat.add_sub_cancel_left]
theorem wire_identity_ch (ρ μ ω:List E) (s:RecursionFast.Digest) {n:ℕ} (D:ℕ→ℕ→K)
    {w:ℕ} (hn:1≤n) (hN:n≤2 ^ w) :
    ∑ i∈range (2 ^ w),iota ρ μ i * omegaDot ω (chainIn s n D i) =
      iota ρ μ 0 * padDot ω (digestBits s) + c43Dot ω * ∑ i∈range (n - 1),iota ρ μ (i + 1) +
        ∑ x∈range (2 ^ w),msK ρ μ 0 (n - 1) x * gDT ω D x:=by
  have hp:=Nat.two_pow_pos w
  obtain ⟨M,hM⟩ : ∃ M,2 ^ w=M + 1:=⟨2 ^ w - 1,by (clear * - hp; omega)⟩
  have hrow : ∀ x,iota ρ μ (x + 1) * omegaDot ω (chainIn s n D (x + 1)) =
      msK ρ μ 0 (n - 1) x * (c43Dot ω + gDT ω D x):=by
    intro x
    rw [chainIn,if_neg (by (clear * -; first | decide | (simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]; done) | ring1 | (clear * - x; omega))),msK,Nat.zero_add]
    split_ifs with h1 h2 h2
    · rw [omegaDot_pad43,padDot_split,Nat.add_sub_cancel,gDT]
    · (clear * - hn h1 h2; omega)
    · (clear * - hn h1 h2; omega)
    · rw [omegaDot_zero,mul_zero,zero_mul]
  have hlast:msK ρ μ 0 (n - 1) M * (c43Dot ω + gDT ω D M)=0:=by
    rw [msK,if_neg (by (clear * - hn hN hM; omega)),zero_mul]
  have hK : ∑ x∈range (2 ^ w),msK ρ μ 0 (n - 1) x = ∑ i∈range (n - 1),iota ρ μ (i + 1):=by
    rw [show 2 ^ w=(n - 1) + (2 ^ w - (n - 1)) by (clear * - hn hN hM; omega),Finset.sum_range_add]
    rw [Finset.sum_eq_zero (s:=range (2 ^ w - (n - 1))) fun x _ ↦ by rw [msK,if_neg (by (clear * -; first | decide | (simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]; done) | ring1 | (clear * - n x; omega)))],
      add_zero]
    exact Finset.sum_congr rfl fun i hi ↦ by
      rw [msK,if_pos (by have:=Finset.mem_range.1 hi; (clear * - this; omega)),Nat.zero_add]
  rw [hM] at hK
  rw [hM,Finset.sum_range_succ',Finset.sum_congr rfl fun x _ ↦ hrow x]
  rw [show (∑ x∈range M,msK ρ μ 0 (n - 1) x * (c43Dot ω + gDT ω D x)) =
      ∑ x∈range (M + 1),msK ρ μ 0 (n - 1) x * (c43Dot ω + gDT ω D x) by
    rw [Finset.sum_range_succ,hlast,add_zero]]
  rw [← hK,chainIn,if_pos rfl,omegaDot_pad43,Finset.mul_sum]
  simp only [mul_add,Finset.sum_add_distrib]
  simp only [mul_comm (c43Dot ω)]
  ring
def extE (k:ℕ) (pt:List E) (f:ℕ→E):E := ∑ x∈range (2 ^ k),eqAt pt x * f x
noncomputable def wireChF (w:ℕ) (ρ μ ω:List E) (m:ℕ) (D:ℕ→ℕ→K) (acc:List E):E :=
  cubeSum (fun pt ↦ extE w pt (msK ρ μ 0 m) * extE w pt (gDT ω D)) w acc
theorem wireChF_plain {β:Type} (w:ℕ) (ρ μ ω:List E) (m:ℕ) (D:β→ℕ→ℕ→K) :
    PlainFamily (fun q acc ↦ wireChF w ρ μ ω m (D q) acc) 2 w :=
  cube_plainFamily _ w fun _ pre post ↦ polyLE_mle_mul _ _ _ _ pre post
theorem wireChF_nil (w:ℕ) (ρ μ ω:List E) (m:ℕ) (D:ℕ→ℕ→K) :
    wireChF w ρ μ ω m D [] = ∑ x∈range (2 ^ w),msK ρ μ 0 m x * gDT ω D x:=by
  rw [wireChF,cubeSum_nil]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hu':=Finset.mem_range.1 hu
  rw [extE,extE,sum_eqAt_bitsE hu',sum_eqAt_bitsE hu']
theorem wireChF_end {w:ℕ} (ρ μ ω:List E) {m:ℕ} (D:ℕ→ℕ→K) {σ:List E}
    (hσ:σ.length=w) (h4:4≤w) (hρ:w - 4≤ρ.length) (hm:m < 2 ^ w) :
    wireChF w ρ μ ω m D σ=msEval ρ μ σ 0 m * extE w σ (gDT ω D):=by
  subst hσ
  rw [wireChF,cubeSum_full _ rfl,extE,sum_msK_zero ρ μ σ m h4 hρ hm]
def slotSlice (k b blk:ℕ) (col:ℕ→K) (pt:List E) (o z:ℕ):E :=
  ∑ x∈range (2 ^ k),eqAt pt x * bitE ((col (x + 2 ^ k * (o + 2 ^ b * blk))).toBitVec.getLsbD z)
def slotSum (k b blk:ℕ) (W:ℕ→ℕ→E) (col:ℕ→K) (pt:List E):E :=
  ∑ o∈range (2 ^ b),∑ z∈range 64,W o z * slotSlice k b blk col pt o z
def slotWE (b:ℕ) (W:ℕ→ℕ→E) (τ:List E) (z:ℕ):E :=
  ∑ o∈range (2 ^ b),eqAt τ o * W o z
structure SlotOut where
  sl:List E × E
  sv:List E
  ring:E × (List E→E)
def slotProg (b sb blk:ℕ) (W:ℕ→ℕ→E) (pt:List E) (v:E):VerifierProgram SlotOut :=
  sumcheck v 3 (List.replicate b none) >>= fun sl ↦
  VerifierProgram.readScalars 64 >>= fun sv ↦
  VerifierProgram.require (sl.2 = ∑ z∈range 64,slotWE b W sl.1 z * sv.getD z 0) >>= fun _ ↦
  ringSwitch (pt ++ sl.1 ++ selectorPoint blk sb) sv >>= fun ring ↦
  VerifierProgram.ret ⟨sl,sv,ring⟩
noncomputable def slotF (k b blk:ℕ) (W:ℕ→ℕ→E) (col:ℕ→K) (pt:List E)
    (acc:List E):E :=
  cubeSum (fun τ ↦ ∑ z∈range 64,slotWE b W τ z *
    ∑ o∈range (2 ^ b),eqAt τ o * slotSlice k b blk col pt o z) b acc
theorem slotF_plain {β:Type} (k b blk:ℕ) (W:ℕ→ℕ→E) (col:β→ℕ→K) (pt:List E) :
    PlainFamily (fun q acc ↦ slotF k b blk W (col q) pt acc) 2 b :=
  cube_plainFamily _ b fun _ pre post ↦ PolyLE.sum _ fun _ _ ↦ polyLE_mle_mul _ _ _ _ pre post
theorem slotF_nil (k b blk:ℕ) (W:ℕ→ℕ→E) (col:ℕ→K) (pt:List E) :
    slotF k b blk W col pt []=slotSum k b blk W col pt:=by
  rw [slotF,cubeSum_nil,slotSum]
  refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun z _ ↦ ?_
  have hu':=Finset.mem_range.1 hu
  rw [slotWE,sum_eqAt_bitsE hu',sum_eqAt_bitsE hu']
theorem slotF_end (k b blk:ℕ) (W:ℕ→ℕ→E) (col:ℕ→K) (pt:List E) {τ:List E}
    (hτ:τ.length=b) :
    slotF k b blk W col pt τ = ∑ z∈range 64,slotWE b W τ z *
      ∑ o∈range (2 ^ b),eqAt τ o * slotSlice k b blk col pt o z:=by
  rw [slotF,cubeSum_full _ hτ]
theorem sliceExt_slot {k b sb blk h:ℕ} (hk:k + b + sb=h + 6) (hblk:blk < 2 ^ sb)
    (col:ℕ→K) {pt τ:List E} (hpt:pt.length=k) (hτ:τ.length=b) (z:ℕ) :
    sliceExt h col (pt ++ τ ++ selectorPoint blk sb) z =
      ∑ o∈range (2 ^ b),eqAt τ o * slotSlice k b blk col pt o z:=by
  unfold sliceExt
  have hsel:selectorPoint blk sb=bitsE blk sb:=by
    rw [selectorPoint_eq_boolPoint]
    clear hblk hk
    induction sb generalizing blk with
    | zero => rfl
    | succ n ih =>
      rw [boolPoint_succ,bitsE,ih,Nat.testBit_zero]
      congr 1
      rcases Nat.mod_two_eq_zero_or_one blk with h0 | h1 <;> simp [*]
  have hsl:(τ ++ selectorPoint blk sb).length=b + sb:=by
    simp [hτ,selectorPoint]
  have e1:=col_split (s:=τ ++ selectorPoint blk sb) hpt
    (fun n ↦ bitE ((col n).toBitVec.getLsbD z))
  rw [hsl,← List.append_assoc,show k + (b + sb)=h + 6 by (clear * - hk; omega)] at e1
  rw [e1]
  have e2:=col_split (h:=b) (a:=τ) (s:=selectorPoint blk sb) hτ
    (fun o ↦ ∑ x∈range (2 ^ k),eqAt pt x * bitE ((col (x + 2 ^ k * o)).toBitVec.getLsbD z))
  rw [show (selectorPoint blk sb).length=sb by simp [selectorPoint]] at e2
  rw [e2,hsel,sum_eqAt_bitsE hblk]
  rfl
variable {β:Type} {C:List Ev→Set β} [Finite β] {L₀:ℕ} {εmax T:ℝ≥0∞}
noncomputable def slotSpec (hst:Stable C) (hcard : ∀ h,(C h).ncard≤L₀)
    {k b sb blk h:ℕ} (hk:k + b + sb=h + 6) (hblk:blk < 2 ^ sb) (W:ℕ→ℕ→E)
    (col:β→ℕ→K) (R:β→Prop) {pt:List E} (hpt:pt.length=k) (v:E)
    (h2:(L₀:ℝ≥0∞) * errE 2 + 0≤εmax)
    (hrT:(∑ _i∈range 6,(L₀:ℝ≥0∞) * errE 1) + T≤εmax) :
    Spec (slotProg b sb blk W pt v) (Doomed C (fun q ↦ v=slotSum k b blk W (col q) pt∧R q))
      (fun out hist ↦ out.sl.1.length=b ∧
        Doomed C (fun q ↦ RingColTrue h (col q) out.ring∧R q) hist) εmax 0 T :=
  ((sumcheckSpec (T:=0) hst hcard R (slotF_plain k b blk W col pt) (count:=3) (by norm_num)
      (by norm_num) zero_le h2 b [] v (by simp)).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv,hR⟩ ↦ ⟨hv.trans (slotF_nil k b blk W (col q) pt),hR⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun sl ↦
  if hm:sl.1.length=b then
    ((doomReadN (T:=(∑ _i∈range 6,(L₀:ℝ≥0∞) * errE 1) + T) hst
        (fun q ↦ sl.2=slotF k b blk W (col q) pt ([] ++ sl.1)∧R q) hrT 63).mono
      (fun _ hd ↦ hd.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun sv ↦
    if hy:sv.length=64 then
      (Spec.require (Pre:=fun hist ↦ sv.length=63 + 1 ∧
          Doomed C (fun q ↦ sl.2=slotF k b blk W (col q) pt ([] ++ sl.1)∧R q) hist)
        (Post:=fun _ hist ↦ Doomed C (fun q ↦
          slicesTrue h (col q) (pt ++ sl.1 ++ selectorPoint blk sb) sv∧R q) hist)
        (fun _ hd hcond ↦ Doomed.mono hd.2 fun q (hq:slicesTrue h (col q)
            (pt ++ sl.1 ++ selectorPoint blk sb) sv∧R q) ↦ ⟨by
          have hsl:=hq.1
          rw [List.nil_append,slotF_end _ _ _ _ _ _ hm,hcond]
          refine Finset.sum_congr rfl fun z hz ↦ ?_
          rw [hsl.2.2 z (Finset.mem_range.1 hz)]
          exact congrArg (HMul.hMul _) (sliceExt_slot hk hblk (col q) hpt hm z),hq.2⟩)).bind' fun _ ↦
      (ringColSpec (T:=T) hst hcard h col R (pt ++ sl.1 ++ selectorPoint blk sb) sv
          ⟨by simp [hpt,hm,selectorPoint]; omega,hy⟩).bind' fun ring ↦
        (Spec.ret (⟨sl,sv,ring⟩:SlotOut)).mono (fun _ hd ↦ ⟨hm,hd⟩) (fun _ _ h ↦ h) le_rfl
          le_rfl le_rfl
    else Spec.dead.mono (fun _ hd ↦ hy hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hm hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
def dOf (w dsel:ℕ) (col:ℕ→K) (x l:ℕ):K:=col (x + 2 ^ w * (l + 4 * dsel))
def dW (ω:List E) (l z:ℕ):E:=ω.getD (8 + 64 * l + z) 0
theorem gD_slot (w dsel:ℕ) (ω:List E) (col:ℕ→K) (pt:List E) :
    extE w pt (gDT ω (dOf w dsel col))=slotSum w 2 dsel (dW ω) col pt:=by
  simp only [extE,gDT,slotSum,slotSlice,Finset.mul_sum]
  rw [Finset.sum_comm,show 256=4 * 64 from rfl,sum_range_mul,show (2:ℕ) ^ 2=4 from rfl]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun z hz ↦
    Finset.sum_congr rfl fun x _ ↦ ?_
  have hz':=Finset.mem_range.1 hz
  simp only [rowBits,dOf,dW,show (64 * l + z) / 64=l by (clear * - hz'; omega),
    show (64 * l + z) % 64=z by (clear * - hz'; omega),show 8 + (64 * l + z)=8 + 64 * l + z by (clear * -; first | decide | (simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]; done) | ring1 | omega)]
  ring
theorem inClaim_of_target {w:ℕ} (s:RecursionFast.Digest) {n:ℕ} (hn:1≤n) (hN:n≤2 ^ w)
    (claim:KeccakClaim) (hρ:claim.point.length + 4=w) (D:ℕ→ℕ→K)
    (hv:wireTarget s n claim=wireChF w claim.point claim.mu claim.weights (n - 1) D []) :
    InClaimTrue w (chainIn s n D) claim:=by
  rw [wireChF_nil] at hv
  have hS:=sum_range_iota_succ claim.point claim.mu (n - 1) (by rw [hρ]; (clear * - hn hN; omega))
  rw [CharTwo.sub_eq_add] at hS
  rw [InClaimTrue,wire_identity_ch _ _ _ s D hn hN,hS]
  rw [wireTarget] at hv
  linear_combination hv - (iota claim.point claim.mu 0 * padDot claim.weights (digestBits s) +
    c43Dot claim.weights * (thrEval claim.point claim.mu (n - 1) + iota claim.point claim.mu 0)) *
      CharTwo.two_eq_zero (R:=E)
structure WireChOut where
  sc:List E × E
  g:List E
  d:SlotOut
def wireChProg (w sb dsel:ℕ) (s:RecursionFast.Digest) (n:ℕ) (claim:KeccakClaim) :
    VerifierProgram WireChOut :=
  sumcheck (wireTarget s n claim) 3 (List.replicate w none) >>= fun sc ↦
  VerifierProgram.readScalars 1 >>= fun g ↦
  VerifierProgram.require (sc.2=msEval claim.point claim.mu sc.1 0 (n - 1) * g.getD 0 0) >>=
    fun _ ↦
  slotProg 2 sb dsel (dW claim.weights) sc.1 (g.getD 0 0) >>= fun d ↦
  VerifierProgram.ret ⟨sc,g,d⟩
noncomputable def wireChSpec (hst:Stable C) (hcard : ∀ h,(C h).ncard≤L₀)
    {w sb dsel h:ℕ} (hw:w + 2 + sb=h + 6) (hsel:dsel < 2 ^ sb)
    (s:RecursionFast.Digest) {n:ℕ} (hn:1≤n) (hN:n≤2 ^ w)
    (claim:KeccakClaim) (hρ:claim.point.length + 4=w)
    (colM:β→ℕ→K) (R:β→Prop)
    (h2:(L₀:ℝ≥0∞) * errE 2 + 0≤εmax)
    (hrT:(∑ _i∈range 6,(L₀:ℝ≥0∞) * errE 1) + T≤εmax) :
    Spec (wireChProg w sb dsel s n claim)
      (Doomed C (fun q ↦ InClaimTrue w (chainIn s n (dOf w dsel (colM q))) claim∧R q))
      (fun out hist ↦ out.sc.1.length=w∧out.d.sl.1.length=2 ∧
        Doomed C (fun q ↦ RingColTrue h (colM q) out.d.ring∧R q) hist) εmax 0 T :=
  have h4:4≤w:=by omega
  have hρ':w - 4≤claim.point.length:=by omega
  ((sumcheckSpec (T:=0) hst hcard R (wireChF_plain w claim.point claim.mu claim.weights (n - 1)
      (fun q ↦ dOf w dsel (colM q))) (count:=3) (by norm_num) (by norm_num) zero_le h2 w []
      (wireTarget s n claim) (by simp)).mono
    (fun _ hd ↦ Doomed.mono hd fun q ⟨hv,hR⟩ ↦
      ⟨inClaim_of_target s hn hN claim hρ (dOf w dsel (colM q)) hv,hR⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun sc ↦
  if hs:sc.1.length=w then
    ((doomReadN (T:=0) hst (fun q ↦ sc.2=wireChF w claim.point claim.mu claim.weights (n - 1)
        (dOf w dsel (colM q)) ([] ++ sc.1)∧R q) zero_le 0).mono
      (fun _ hd ↦ hd.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun g ↦
    (Spec.require (Pre:=fun hist ↦ g.length=0 + 1∧Doomed C (fun q ↦ sc.2 =
        wireChF w claim.point claim.mu claim.weights (n - 1) (dOf w dsel (colM q)) ([] ++ sc.1) ∧
          R q) hist)
      (Post:=fun _ hist ↦ Doomed C (fun q ↦
        g.getD 0 0=slotSum w 2 dsel (dW claim.weights) (colM q) sc.1∧R q) hist)
      (fun _ hd hcond ↦ Doomed.mono hd.2 fun q (hq:g.getD 0 0 =
          slotSum w 2 dsel (dW claim.weights) (colM q) sc.1∧R q) ↦ ⟨by
        have hg:=hq.1
        rw [List.nil_append,wireChF_end _ _ _ _ hs h4 hρ' (by omega),hcond,hg,gD_slot],hq.2⟩)).bind'
      fun _ ↦
    (slotSpec (T:=T) hst hcard (k:=w) (b:=2) hw hsel (dW claim.weights) colM R hs (g.getD 0 0)
        h2 hrT).bind' fun d ↦
    (Spec.ret (⟨sc,g,d⟩:WireChOut)).mono (fun _ hd ↦ ⟨hs,hd.1,hd.2⟩) (fun _ _ h ↦ h) le_rfl
      le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hs hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
end Lvm.KG
