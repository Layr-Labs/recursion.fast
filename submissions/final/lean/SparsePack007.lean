import UnifiedSponge

section ScopeUnifiedEndpoints
namespace Packed674.Unified.Terminal.Placement
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr (inState lane_inState sbit roundsFrom_zero)
open Lvm.E2V Lvm6 Lvm6.K Lvm6.KBB Lvm6.Ring Lvm6.Tower32
set_option autoImplicit false
set_option maxHeartbeats 600000

/-- Two views of the same stack. The bottom includes the absorbed inputs,
    and the top ends with the Keccak outputs. Neither is separately committed. -/
def endpoint (top : Bool) (q : Stack) (i : Nat) : K :=
  if top then unpackStack32 q ((i/4096)*rows + physical (i%4096))
  else column q i

theorem top_endpoint (q : Stack) {m x j : Nat} (hm : m < 6) (hx : x < 4096) (hj : j < 1600) :
    spStateOff 0 12 (endpoint true q) m x j = topStateOf 12 (column q) (output q) m x j := by
  rw [top_read q hm hx hj]
  unfold spStateOff
  simp only [endpoint, ↓reduceIte, zero_add, show (2:Nat)^12 = 4096 by decide,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.add_mul_div_left _ _ (by decide : 0 < 4096),
    Nat.div_eq_of_lt hx, zero_add]

theorem bottom_endpoint (q : Stack) (m x j : Nat) (hj : j < 1600) :
    spStateOff 0 12 (endpoint false q) m x j = statesOfB (inState 12 (column q)) 4 m x j := by
  unfold spStateOff statesOfB segStateB
  rw [show 4-4 = (0:Nat) by decide, roundsFrom_zero, sbit, lane_inState 12 _ m x (by omega)]
  simp only [zero_add]
  rfl

theorem endpoint_sum (top : Bool) (q : Stack) (claim : KClaim E2) (hs : ClaimShapeB 12 claim) :
    ∑ k : Fin 32, frobE2 k.1
      (∑ i : Fin (2 ^ 21), spFrobWtB 0 12 claim k (boolPt 21 i) * ofK2 (packStack32 (endpoint top q) i)) =
    claimSumB (if top then topStateOf 12 (column q) (output q) else statesOfB (inState 12 (column q)) 4)
      12 claim.point claim.weights := by
  rw [spFrobWtB_sum_off 0 12 (by decide) (by decide) _ claim hs (fun i _ => packStack32_mem_low _ i)]
  rw [show unpackStack32 (packStack32 (endpoint top q)) = endpoint top q from
    funext (unpack_packStack32 _)]
  refine claimSumB_congr 12 (fun m x j hm hx hj => ?_) _ _
  cases top
  · exact bottom_endpoint q m x j hj
  · exact top_endpoint q hm (by omega) hj

end Packed674.Unified.Terminal.Placement
end ScopeUnifiedEndpoints

section ScopeUnifiedReads
namespace Packed674.Unified.Terminal.Placement
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr (inState)
open Lvm.E2V Lvm6 Lvm6.K Lvm6.KBB Lvm6.Ring Lvm6.Ring32 Lvm6.Tower32
set_option autoImplicit false
set_option maxHeartbeats 800000

/-- An endpoint word is a stack read, a public constant or the sum of two
    such words when a Keccak row continues a previous block. -/
inductive Read where
  | tap (i : Nat)
  | const (a : K)
  | add (a b : Read)

def Read.eval (q : Stack) : Read → K
  | .tap i => unpackStack32 q i
  | .const a => a
  | .add a b => a.eval q + b.eval q

def Read.ok : Read → Prop
  | .tap i => i < 2^20
  | .const _ => True
  | .add a b => a.ok ∧ b.ok

def Read.limb (q : Stack) (c : Nat) : Read → K
  | .tap i => q (2*i+c)
  | .const a => packStack32 (fun _ => a) c
  | .add a b => a.limb q c + b.limb q c

theorem Read.combine (q : Stack) (r : Read) :
    r.limb q 0 + g * r.limb q 1 = r.eval q := by
  induction r with
  | tap i => rfl
  | const a => exact unpack_packStack32 (fun _ => a) 0
  | add a b ha hb =>
    simp only [limb, eval, mul_add, ← ha, ← hb]
    ac_rfl

theorem Read.low {q : Stack} (hq : ∀ i < 2^21, q i ∈ Subfield32.low)
    {c : Nat} (hc : c < 2) {r : Read} (hr : r.ok) : r.limb q c ∈ Subfield32.low := by
  induction r with
  | tap i =>
    change i < 2^20 at hr
    exact hq _ (by omega)
  | const a => exact packStack32_mem_low (fun _ => a) c
  | add a b ha hb =>
    change a.ok ∧ b.ok at hr
    exact Subfield32.low.add_mem (ha hr.1) (hb hr.2)

def messageRead (x l : Nat) : Read :=
  if x < 2052 then
    let i := 17*x+l
    if i < 34875 then .tap (streamBase+i)
    else if i < 34884 then .const (K.ofLane (Lvm.QLink.padLane 279000 i).toUInt64)
    else .const 0
  else if x < 2501 then .tap (xAddr (x-2052) l)
  else .const 0

def readAt (top : Bool) (i : Nat) : Read :=
  let x := i%4096
  let l := i/4096
  if top then .tap (l*rows + physical x)
  else if l < 25 then
    .add (if cont x then .tap (yAddr (physical (x-1)) l) else .const 0)
      (if l < 17 then messageRead x l else .const 0)
  else .tap ((l-25)*rows + physical x)

theorem message_eval (q : Stack) (x l : Nat) :
    (messageRead x l).eval q = msg q x l := by
  unfold messageRead msg stream
  dsimp only
  split_ifs <;> rfl

theorem read_eval (top : Bool) (q : Stack) (i : Nat) :
    (readAt top i).eval q = endpoint top q i := by
  simp only [readAt, endpoint, column, input, output]
  split_ifs <;> simp only [Read.eval, message_eval]

theorem read_ok (top : Bool) {i : Nat} (hi : i < 2^20) : (readAt top i).ok := by
  have hm : ∀ x l : Nat, l < 17 → (messageRead x l).ok := by
    intro x l hl
    unfold messageRead
    dsimp only
    split_ifs <;> simp only [Read.ok, xAddr, xBase, streamBase] <;> omega
  unfold readAt
  dsimp only
  split_ifs <;> simp only [Read.ok, physical, rows, yAddr, states] <;>
    (try apply And.intro) <;> first | trivial | exact hm _ _ (by omega) | omega

def virtualStack (top : Bool) (q : Stack) (i : Nat) :=
  (readAt top (i/2)).limb q (i%2)

theorem unpack_virtual (top : Bool) (q : Stack) :
    unpackStack32 (virtualStack top q) = endpoint top q := by
  funext w
  simp only [unpackStack32, virtualStack, show 2*w/2 = w by omega,
    show (2*w+1)/2 = w by omega, show 2*w%2 = 0 by omega, show (2*w+1)%2 = 1 by omega,
    Read.combine, read_eval]

end Packed674.Unified.Terminal.Placement
end ScopeUnifiedReads

section ScopeUnifiedTranspose
namespace Packed674.Unified.Terminal.Placement
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr (inState)
open Lvm.E2V Lvm6 Lvm6.K Lvm6.KBB Lvm6.Ring Lvm6.Tower32 Finset
set_option autoImplicit false
set_option maxHeartbeats 100000
noncomputable section

def Read.weight (c : Nat) (p : List E2) : Read → E2
  | .tap i => eqPt (bitsF (2*i+c) 21) p
  | .const _ => 0
  | .add a b => a.weight c p + b.weight c p

theorem Read.ma (c : Nat) (r : Read) : IsMA 21 (fun p => r.weight c p) := by
  induction r with
  | tap i => exact isMA_eqPt _ 21
  | const _ => exact isMA_const _ 21
  | add a b ha hb => exact ha.add hb

theorem Read.dot {n : Nat} (hn : n = 2^21) (q : Stack) {c : Nat} (hc : c < 2) {r : Read} (hr : r.ok) :
    (∑ i : Fin n, r.weight c (boolPt 21 i) * ofK2 (q i)) + ofK2 (r.limb (fun _ => 0) c) =
      ofK2 (r.limb q c) := by
  induction r with
  | const a => simp only [weight, limb, zero_mul, sum_const_zero, zero_add]
  | add a b ha hb =>
    change a.ok ∧ b.ok at hr
    simp only [weight, limb, add_mul, sum_add_distrib, ofK2, map_add]
    have a1 := ha hr.1
    have b1 := hb hr.2
    unfold ofK2 at a1 b1
    rw [← a1, ← b1]
    ac_rfl
  | tap j =>
    change j < 2^20 at hr
    let a : Fin n := ⟨2*j+c, by omega⟩
    have e (i : Fin n) : eqPt (bitsF (2*j+c) 21) (boolPt 21 i) = if i = a then 1 else 0 := by
      have h := eqPt_boolPt (bitsF (2*j+c) 21) i
      rw [bitsF_length, eqAtF_bitsF_lt (show 2*j+c < 2^21 by omega) (show i.val < 2^21 by omega)] at h
      simpa only [Fin.ext_iff, a] using h
    simp only [weight, limb, e, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte]
    rw [show ofK2 0 = 0 by simp [ofK2], add_zero]

def transpose {n : Nat} (top : Bool) (w : Fin n → E2) (p : List E2) :=
  ∑ i : Fin n, w i * (readAt top (i.val/2)).weight (i.val%2) p

theorem transpose_ma {n : Nat} (top : Bool) (w : Fin n → E2) : IsMA 21 (transpose top w) := by
  have hma_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → List E2 → E2),
      (∀ i ∈ s, IsMA 21 (f i)) → IsMA 21 (fun pt ↦ ∑ i ∈ s, f i pt) := fun s f hf ↦ by
    classical
    induction s using Finset.induction with
    | empty => simpa using isMA_const (0 : E2) 21
    | insert a s ha ih =>
      have : (fun pt ↦ ∑ i ∈ insert a s, f i pt) = fun pt ↦ f a pt + ∑ i ∈ s, f i pt :=
        funext fun pt ↦ Finset.sum_insert ha
      rw [this]
      exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
  unfold transpose
  exact hma_sum _ _ (fun _ _ => (Read.ma _ _).smul _)

theorem transpose_dot {n : Nat} (hn : n = 2^21) (top : Bool) (w : Fin n → E2) (q : Stack) :
    (∑ i : Fin n, transpose top w (boolPt 21 i) * ofK2 (q i)) +
    (∑ i : Fin n, w i * ofK2 (virtualStack top (fun _ => 0) i)) =
    ∑ i : Fin n, w i * ofK2 (virtualStack top q i) := by
  simp only [transpose, sum_mul]
  rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [mul_assoc, ← mul_sum, ← mul_add]
  exact congrArg (w i * ·) (Read.dot hn q (Nat.mod_lt i.val (by decide : 0 < 2))
    (read_ok top (i := i.val/2) (by have := i.isLt; omega)))

end
end Packed674.Unified.Terminal.Placement
end ScopeUnifiedTranspose

section ScopeUnifiedPhysical
namespace Packed674.Unified.Terminal.Placement
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr (inState)
open Lvm.E2V Lvm6 Lvm6.K Lvm6.KBB Lvm6.Ring Lvm6.Tower32 Finset
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 300000
noncomputable section

def coefficients (claim : KClaim E2) (k : Fin 32) (i : Fin (2^21)) :=
  spFrobWtB 0 12 claim k (boolPt 21 i)

def physicalWeight (top : Bool) (claim : KClaim E2) (k : Fin 32) :=
  transpose top (coefficients claim k)

theorem physical_ma (top : Bool) (claim : KClaim E2) (k : Fin 32) :
    IsMA 21 (physicalWeight top claim k) := transpose_ma _ _

def spongeValue (top : Bool) (claim : KClaim E2) (q : Stack) :=
  claimSumB (if top then topStateOf 12 (column q) (output q) else statesOfB (inState 12 (column q)) 4)
      12 claim.point claim.weights

theorem virtual_sum (top : Bool) (claim : KClaim E2) (hs : ClaimShapeB 12 claim)
    (q : Stack) (low : ∀ i < 2^21, q i ∈ Subfield32.low) :
    ∑ k : Fin 32, frobE2 k.1
      (∑ i : Fin (2^21), coefficients claim k i * ofK2 (virtualStack top q i)) =
    spongeValue top claim q := by
  have h : ∀ i < 2^21, virtualStack top q i ∈ Subfield32.low := by
    intro i hi
    exact Read.low low (Nat.mod_lt i (by decide : 0 < 2)) (read_ok top (i := i/2) (by omega))
  unfold coefficients spongeValue
  rw [spFrobWtB_sum_off 0 12 (by decide) (by decide) _ claim hs h, unpack_virtual]
  refine claimSumB_congr 12 (fun m x j hm hx hj => ?_) _ _
  cases top
  · exact bottom_endpoint q m x j hj
  · exact top_endpoint q hm (by omega) hj

/-- Apply the transpose to all 32 conjugates. Evaluation on the zero stack
    accounts for public Keccak padding, independently of the witness. -/
theorem physical_sum (top : Bool) (claim : KClaim E2) (hs : ClaimShapeB 12 claim)
    (q : Stack) (low : ∀ i < 2^21, q i ∈ Subfield32.low) :
    (∑ k : Fin 32, frobE2 k.1
      (∑ i : Fin (2^21), physicalWeight top claim k (boolPt 21 i) * ofK2 (q i))) +
    spongeValue top claim (fun _ => 0) = spongeValue top claim q := by
  rw [← virtual_sum top claim hs (fun _ => 0) (fun _ _ => Subfield32.low.zero_mem),
    ← virtual_sum top claim hs q low, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [← frobE2_add]
  unfold physicalWeight
  apply congrArg (frobE2 k.val)
  exact transpose_dot (n := 2^21) rfl top (coefficients claim k) q

def physicalClaim (top : Bool) (claim : KClaim E2) (q : Stack) : Prop :=
  claim.value - spongeValue top claim (fun _ => 0) =
    ∑ k : Fin 32, frobE2 k.1
      (∑ i : Fin (2^21), physicalWeight top claim k (boolPt 21 i) * ofK2 (q i))

theorem physical_iff (out : SpOutB) (hs : SpongeShapeB 12 out)
    (q : Stack) (low : ∀ i < 2^21, q i ∈ Subfield32.low) :
    physicalClaim false out.1 q ∧ physicalClaim true out.2 q ↔
      SpongeClaimsB 12 25 (column q) (output q) out := by
  unfold physicalClaim
  rw [sub_eq_iff_eq_add, sub_eq_iff_eq_add, physical_sum false _ hs.1 q low,
      physical_sum true _ hs.2 q low]
  rfl

end
end Packed674.Unified.Terminal.Placement
end ScopeUnifiedPhysical
