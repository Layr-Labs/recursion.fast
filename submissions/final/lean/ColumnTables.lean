import ColumnInputs
import ColumnTerminal

/-! ## Rebuild -/

section
namespace Packed674.Columns14.Input
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Nb Lvm6 Lvm6.CompactB Lvm6.X Lvm6.Balanced
open Lvm6.Tower32 Lvm6.Ring32 Lvm6.NodeB LeanVM.Parameters Polynomial
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Machine Basis Transfer
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8000
noncomputable section

/-- Only the live prefix of the next decoder is copied into the message.
The full terminal polynomial, including the guard, is supplied directly. -/
def lowCount : Fin 3 → Nat | 0 => 24832 | 1 => 1552 | 2 => 0
def supplied (l : Fin 3) := lowCount l + highCount l

theorem lengths : supplied 0 = 24836 ∧ supplied 1 = 1556 ∧ supplied 2 = 101 := by decide

def highLayout (l : Fin 3) : Layout :=
  ⟨highBase l,lowBase+2*lowCount l,1,1,2*highCount l,false⟩

theorem highFits (l : Fin 3) : Fits (highLayout l) := by
  constructor <;> fin_cases l <;> decide

-- Clear the unused suffix before the power-of-two additive transform.
def padInput (l : Fin 3) : XIR :=
  Zero.clearTarget (lowBase+2*supplied l) (2*(2^stages l-supplied l))

theorem padInput_static (l : Fin 3) :
    WF (padInput l) ∧ NoLoopT (padInput l) ∧ hasOut (padInput l) = false ∧
    sizeIR (padInput l) = 24 ∧ (∀ t, cost (padInput l) t = 14+18*(2^stages l-supplied l)) ∧
    ∀ z, 35 < z → ¬ Writes (padInput l) z := by
  have hb : 2*(2^stages l-supplied l) < 2^64 := by fin_cases l <;> decide
  simpa only [padInput,← Nat.mul_assoc] using Zero.clearTarget_static (lowBase+2*supplied l) _ hb

theorem padInput_sem (l : Fin 3) (I : Array Word) (s : St) (hs : Inv s.M)
    (hz : XB.mem6B ≤ s.M.size) (a : Nat → E2)
    (h : ∀ i < supplied l, rdE2 s.M (lowBase+2*i) = a i) :
    let t := semXIR I (padInput l) s
    Inv t.M ∧ (∀ i < 2^stages l, rdE2 t.M (lowBase+2*i) = pad (supplied l) a i) ∧
    (∀ z, regs ≤ z → (z < lowBase ∨ lowBase+2*2^stages l ≤ z) → rd t.M z = rd s.M z) ∧
    rd t.M 209 = rd s.M 209 := by
  have hl : regs ≤ lowBase := by decide
  have hb : lowBase+2*2^stages l ≤ XB.mem6B := by fin_cases l <;> decide
  have ht : supplied l ≤ 2^stages l := by fin_cases l <;> decide
  have he := Zero.clearTarget_words (lowBase+2*supplied l) (2*(2^stages l-supplied l))
    (by omega) (by omega) I s hs hz
  have hr : 209 < regs := by decide
  refine ⟨he.inv,?_,fun z hz' ho => he.keep z (by omega) (by omega),
    he.keep 209 (by decide) (.inl (by omega))⟩
  intro i hi
  unfold pad
  split
  · rename_i hlt
    exact (rdE2_of_frame (he.keep _ (by omega) (.inl (by omega)))
      (he.keep _ (by omega) (.inl (by omega)))).trans (h i hlt)
  · rename_i hge
    have zero (k : Nat) (hk : k < 2) :
        rd (semXIR I (padInput l) s).M (lowBase+2*i+k) = 0 := by
      rw [show lowBase+2*i+k = lowBase+2*supplied l+(2*(i-supplied l)+k) by omega]
      exact he.written _ (by omega)
    unfold Lvm6.X.rdE2 Lvm.X.rdK
    rw [zero 1 (by decide),show rd (semXIR I (padInput l) s).M (lowBase+2*i) = 0
      from zero 0 (by decide)]
    rfl
def messageInput (l : Fin 3) (lo hi : Nat → E2) (i : Nat) : E2 :=
  if i < lowCount l then lo i else hi (i-lowCount l)

def fullInput (l : Fin 3) (lo hi : Nat → E2) := pad (supplied l) (messageInput l lo hi)

def build (l : Fin 3) : XIR := .seq (copy (highLayout l)) (.seq (padInput l) (Machine.target l))

theorem build_static (l : Fin 3) (t : Nat) :
    WF (build l) ∧ NoLoopT (build l) ∧ hasOut (build l) = false ∧
    sizeIR (build l) ≤ 16730 ∧ cost (build l) t ≤ 870000000 := by
  obtain ⟨a,b,c,d,e,_⟩ := static (highLayout l) t (by fin_cases l <;> decide)
  obtain ⟨f,g,h,i,j,_⟩ := padInput_static l
  obtain ⟨k,m,n,o,p⟩ := target_static l
  have x : 48+24+(45+stages l*1038)+2 ≤ 16730 := by fin_cases l <;> decide
  have y : 32+32*(highLayout l).count+(14+18*(2^stages l-supplied l))+
      (17+stages l*(30+823*2^stages l)+26*RowFold.terms l)+2 ≤ 870000000 :=
    by fin_cases l <;> decide
  refine ⟨⟨a,f,k⟩,⟨b,g,m⟩,by simp [build,hasOut,c,h,n],?_,?_⟩
  · rw [build,sizeIR,sizeIR]; omega
  · have := p t; rw [build,cost,cost,j]; omega

theorem copyHigh_sem (l : Fin 3) (lo hi : Nat → E2) (I : Array Word) (s : St)
    (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (low : ∀ i < lowCount l, rdE2 s.M (lowBase+2*i) = lo i)
    (high : ∀ i < highCount l, rdE2 s.M (highBase l+2*i) = hi i) :
    let t := semXIR I (copy (highLayout l)) s
    X.Inv t.M ∧ (∀ i < supplied l, rdE2 t.M (lowBase+2*i) = messageInput l lo hi i) ∧
      ∀ z, regs ≤ z → (z < lowBase ∨ 2^33+2^23 ≤ z) → rd t.M z = rd s.M z := by
  obtain ⟨hu,out,fr⟩ := copy_sem _ (highFits l) I s hs hz
  simp only [highLayout,Transfer.address,value,origin,one_mul,Bool.false_eq_true,ite_false] at out fr
  have a : regs ≤ lowBase := by decide
  have b : lowBase+2*supplied l ≤ 2^33+2^23 := by fin_cases l <;> decide
  unfold supplied at b
  refine ⟨hu,?_,fun z hz' ho => fr z hz' (by intros; omega)⟩
  intro i hi'
  unfold supplied at hi'
  unfold messageInput
  split
  next h => exact (rdE2_of_frame (fr _ (by omega) (by intros; omega))
    (fr _ (by omega) (by intros; omega))).trans (low i h)
  next h =>
    rw [← high _ (by omega : i-lowCount l < highCount l)]
    have read (j : Nat) (hj : j < 2) := out (2*(i-lowCount l)+j) (by omega)
    have h0 := read 0 (by decide)
    have h1 := read 1 (by decide)
    rw [show lowBase+2*lowCount l+(2*(i-lowCount l)+0) = lowBase+2*i by omega] at h0
    rw [show lowBase+2*lowCount l+(2*(i-lowCount l)+1) = lowBase+2*i+1 by omega,
      ← Nat.add_assoc] at h1
    unfold Lvm6.X.rdE2 Lvm.X.rdK highLayout
    rw [h0,h1,Nat.add_zero]

def polynomial (l : Fin 3) (lo hi : Nat → E2) :=
  message (RowFold.terms l) (fullInput l lo hi)

theorem build_sem (l : Fin 3) (lo hi : Nat → E2) (I : Array Word) (s : St)
    (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (low : ∀ i < lowCount l, rdE2 s.M (lowBase+2*i) = lo i)
    (high : ∀ i < highCount l, rdE2 s.M (highBase l+2*i) = hi i) :
    let t := semXIR I (build l) s
    X.Inv t.M ∧ RowFold.Table l (polynomial l lo hi) t.M ∧
      ∀ z, regs ≤ z → (z < RowFold.coeffBase ∨ 2^33+2^23 ≤ z) → rd t.M z = rd s.M z := by
  let u := semXIR I (copy (highLayout l)) s
  let v := semXIR I (padInput l) u
  obtain ⟨hu,read,fr⟩ := copyHigh_sem l lo hi I s hs hz low high
  have su : XB.mem6B ≤ u.M.size := by unfold u; rw [size_sem]; exact hz
  have sv : XB.mem6B ≤ v.M.size := by unfold v; rw [size_sem]; exact su
  obtain ⟨hv,filled,hf,_⟩ := padInput_sem l I u hu su _ read
  have count : supplied l ≤ RowFold.terms l := by fin_cases l <;> decide
  have eq (i : Nat) : pad (RowFold.terms l) (fullInput l lo hi) i =
      pad (supplied l) (messageInput l lo hi) i := by
    unfold fullInput pad
    split
    · rfl
    · rw [ite_eq_right (by omega)]
  obtain ⟨ht,out,keep⟩ := target_sem l (fullInput l lo hi) I v hv sv
    (fun i h => (filled i h).trans (eq i).symm)
  rw [build,semXIR_seq,semXIR_seq]
  refine ⟨ht,out,?_⟩
  have h1 : RowFold.coeffBase ≤ lowBase := by decide
  have h2 : lowBase+2*2^stages l ≤ 2^33+2^23 := by fin_cases l <;> decide
  intro z hr ho
  exact (keep z hr ho).trans ((hf z hr (by omega)).trans (fr z hr (by omega)))
-- Level 2 transmits all coefficients. Earlier levels import the low
-- coefficients from the next decoder before its output storage is reused.
def rebuild : Fin 3 → XIR
  | 0 => .seq (lower 1) (build 0)
  | 1 => .seq (lower 2) (build 1)
  | 2 => build 2

theorem rebuild_static (l : Fin 3) (t : Nat) :
    SafeStage (rebuild l) ∧ hasOut (rebuild l) = false ∧
    sizeIR (rebuild l) ≤ 87423 ∧ cost (rebuild l) t ≤ 832870000001 := by
  have simple (p : XIR) (wf : WF p) (nl : NoLoopT p) : SafeStage p :=
    ⟨wf,fun _ _ _ s _ _ _ _ _ => boundsOk_of_noLoopT' nl s⟩
  have both (k j : Fin 3) : SafeStage (.seq (lower j) (build k)) ∧
      hasOut (.seq (lower j) (build k)) = false ∧ sizeIR (.seq (lower j) (build k)) ≤ 87423 ∧
      cost (.seq (lower j) (build k)) t ≤ 832870000001 := by
    obtain ⟨a,b,c,d,e⟩ := lower_static j t
    obtain ⟨f,g,h,i,o⟩ := build_static k t
    refine ⟨(simple _ a b).seq (simple _ f g),by simp [hasOut,c,h],?_,?_⟩
    · rw [sizeIR]; omega
    · rw [cost]; omega
  fin_cases l
  · exact both 0 1
  · exact both 1 2
  · obtain ⟨a,b,c,d,e⟩ := build_static 2 t
    exact ⟨simple _ a b,c,d.trans (by decide),e.trans (by decide)⟩

def stagedSetup (prepare : Fin 3 → XIR) (k : Fin 3) := XIR.seq (prepare k) (rebuild k)

end
end Packed674.Columns14.Input

end

/-! ## Tables -/

section
namespace Packed674.Columns14.Input
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Machine RowFold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8000

theorem polynomial_eq (l : Fin 3) (lo hi : Nat → E2) :
    polynomial l lo hi = Basis.message (supplied l) (messageInput l lo hi) :=
  Basis.message_pad (by fin_cases l <;> decide) _

def shift (k : Fin 3) := if k = 0 then 8 else 4

theorem polynomial_early (k : Fin 3) (hk : k ≠ 2) (lo : Nat → E2) (p : Array FE2) :
    polynomial k lo (highE p) = full (shift k) lo p := by
  rw [polynomial_eq]
  have hl : lowCount k = 97*2^shift k := by fin_cases k <;> revert hk <;> decide
  have hh : highCount k = 4 := ite_eq_right hk
  simp only [supplied,hl,hh,full]
  apply congrArg (Basis.message _)
  funext i
  simp only [messageInput,splitInput,hl]

theorem polynomial_last (lo : Nat → E2) (p : Array FE2) :
    polynomial 2 lo (highE p) = BEEP.terminalPoly (terminalPad p 101) := by
  rw [polynomial_eq,terminal_eq]
  have h : messageInput 2 lo (highE p) = highE p := by
    funext i
    simp [messageInput,lowCount]
  rw [h]
  rfl

theorem build_tables (k : Fin 3) (lo hi : Nat → E2) (I : Array Word) (s : St)
    (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    {cs : Array (FE2 × FE2)} (ch : Challenges k cs s.M)
    (low : ∀ i < lowCount k, rdE2 s.M (Basis.lowBase+2*i) = lo i)
    (high : ∀ i < highCount k, rdE2 s.M (highBase k+2*i) = hi i) :
    let t := semXIR I (build k) s
    X.Inv t.M ∧ Tables k cs (polynomial k lo hi) t.M ∧
      ∀ z, regs ≤ z → (z < RowFold.coeffBase ∨ 2^33+2^23 ≤ z) → rd t.M z = rd s.M z := by
  obtain ⟨inv,tab,fr⟩ := build_sem k lo hi I s hs hz low high
  exact ⟨inv,⟨challenges_frame ch (fun i a b => fr i a (.inl b)),tab⟩,fr⟩

theorem rebuild_last (b : BEEP.Block) (p : Array FE2) (I : Array Word) (s : St)
    (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (ch : Challenges 2 b.challenges s.M)
    (high : ∀ i < highCount 2, rdE2 s.M (highBase 2+2*i) = highE p i) :
    let t := semXIR I (build 2) s
    X.Inv t.M ∧ Tables 2 b.challenges (BEEP.terminalPoly (terminalPad p 101)) t.M ∧
      ∀ z, regs ≤ z → (z < RowFold.coeffBase ∨ 2^33+2^23 ≤ z) → rd t.M z = rd s.M z := by
  have h := build_tables 2 (fun _ => 0) (highE p) I s hs hz ch
    (by intro i hi; exact False.elim (Nat.not_lt_zero i hi)) high
  rw [polynomial_last] at h
  exact h

theorem rebuild_after_lower (k l : Fin 3) (next : k.val+1 = l.val)
    (b : BEEP.Block) (p : Array FE2) (T : Tup E2 4) (I : Array Word) (s : St)
    (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (deg : DegLE (Recovery.degree l) T) (atMem : DecodedAt l T s.M)
    (ch : Challenges k b.challenges s.M)
    (high : ∀ i < highCount k, rdE2 s.M (highBase k+2*i) = highE p i) :
    let t := semXIR I (.seq (lower l) (build k)) s
    X.Inv t.M ∧ Tables k b.challenges (full (shift k) (interleaved l T) p) t.M ∧
      ∀ z, regs ≤ z → (z < RowFold.coeffBase ∨ 2^33+2^30 ≤ z) → rd t.M z = rd s.M z := by
  let a := semXIR I (lower l) s
  obtain ⟨inv,data,fr⟩ := lower_sem l T I s hs hz deg atMem
  have size : XB.mem6B ≤ a.M.size := by unfold a; rw [size_sem]; exact hz
  have coeff : RowFold.coeffBase ≤ Basis.lowBase := by decide
  have stop : Basis.slot l 32 ≤ 2^33+2^30 := by fin_cases l <;> decide
  have start : 2^33+2^30 ≤ highBase k := by unfold highBase; omega
  have ch' : Challenges k b.challenges a.M :=
    challenges_frame ch fun i h e => fr i h (.inl (e.trans_le coeff))
  have dim : lowCount k ≤ 16*Basis.dim l := by
    fin_cases k <;> fin_cases l <;> revert next <;> decide
  have high' : ∀ i < highCount k, rdE2 a.M (highBase k+2*i) = highE p i := by
    have reg : regs ≤ 2^33+2^30 := by decide
    intro i hi
    exact (rdE2_of_frame (fr _ (by omega) (.inr (by omega)))
      (fr _ (by omega) (.inr (by omega)))).trans (high i hi)
  obtain ⟨ok,tb,keep⟩ := build_tables k (interleaved l T) (highE p) I a inv size ch'
    (fun i hi => data i (hi.trans_le dim)) high'
  have hk : k ≠ 2 := by omega
  rw [polynomial_early k hk] at tb
  rw [semXIR_seq]
  refine ⟨ok,tb,fun z hr span => ?_⟩
  exact (keep z hr (by omega)).trans (fr z hr (by omega))

end
end Packed674.Columns14.Input

end
