import LvmWireSpec
set_option autoImplicit false
namespace Lvm.KG
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete
open Lvm.KSponge Lvm.WK Finset
open scoped ENNReal
abbrev TapeOutE:Type:=List E × List E × KeccakClaim × WireChOut
def tapeProg (w sb dsel:ℕ) (s:RecursionFast.Digest) (n:ℕ):VerifierProgram TapeOutE :=
  VerifierProgram.sampleChallenges w >>= fun r ↦
  VerifierProgram.readScalars 25 >>= fun v ↦
  tapeGkr w r v >>= fun claim ↦
  VerifierProgram.require (1≤n∧n≤2 ^ w) >>= fun _ ↦
  wireChProg w sb dsel s n claim >>= fun wo ↦
  VerifierProgram.ret (r,v,claim,wo)
def TapeOut (w:ℕ) (s:RecursionFast.Digest) (n:ℕ) (D:ℕ→ℕ→K):Prop :=
  ∀ x < 2 ^ w,∀ l < 4,D x l=laneWord (keccakF1600 (chainIn s n D x)) l
def TiedD (w:ℕ) (D:ℕ→ℕ→K) (r v:List E):Prop :=
  ∀ l < 4,stepMle w r (fun x ↦ D x l)=v.getD l 0
def tapeDelta (w:ℕ) (s:RecursionFast.Digest) (n:ℕ) (D:ℕ→ℕ→K) (v:ℕ):E :=
  if v / 2 ^ w < 4 then
    ofK (D (v % 2 ^ w) (v / 2 ^ w)) +
      ofK (laneWord (keccakF1600 (chainIn s n D (v % 2 ^ w))) (v / 2 ^ w))
  else 0
theorem zeroOn_tapeDelta_iff (w:ℕ) (s:RecursionFast.Digest) (n:ℕ) (D:ℕ→ℕ→K) :
    ZeroOn (tapeDelta w s n D) [] (w + 2)↔TapeOut w s n D:=by
  rw [zeroOn_nil]
  have hp:=Nat.two_pow_pos w
  constructor
  · intro hz x hx l hl
    have:=hz (x + 2 ^ w * l) (by rw [pow_add]; nlinarith)
    have e1:(x + 2 ^ w * l) / 2 ^ w=l:=by
      rw [Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt hx,zero_add]
    have e2:(x + 2 ^ w * l) % 2 ^ w=x:=by
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx]
    simp only [tapeDelta,e1,e2,hl,ite_true] at this
    exact Lvm.KG.ofK_injective (add_eq_zero_iff_E.1 this)
  · intro ho v _
    unfold tapeDelta
    split_ifs with hl
    · rw [← ho _ (Nat.mod_lt _ hp) _ hl]
      exact CharTwo.add_self_eq_zero _
    · rfl
theorem tapeDelta_zeroOn {w:ℕ} (s:RecursionFast.Digest) (n:ℕ) (D:ℕ→ℕ→K)
    {r v:List E} (hr:r.length=w)
    (hout : ∀ l < 25,stepMle w r (fun x ↦ laneWord (keccakF1600 (chainIn s n D x)) l) =
      v.getD l 0)
    (htied:TiedD w D r v):ZeroOn (tapeDelta w s n D) r (w + 2):=by
  intro t ht
  rw [hr,show w + 2 - w=2 by (clear * -; first | decide | (simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]; done) | ring1 | omega)] at ht
  have ht4:t < 4:=lt_of_lt_of_eq ht (by norm_num)
  unfold foldT
  rw [hr]
  have hp:=Nat.two_pow_pos w
  have e : ∀ x∈range (2 ^ w),tapeDelta w s n D (x + 2 ^ w * t) =
      ofK (D x t) + ofK (laneWord (keccakF1600 (chainIn s n D x)) t):=by
    intro x hx
    have hx':=Finset.mem_range.1 hx
    have e1:(x + 2 ^ w * t) / 2 ^ w=t:=by
      rw [Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt hx',zero_add]
    have e2:(x + 2 ^ w * t) % 2 ^ w=x:=by
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx']
    simp only [tapeDelta,e1,e2,ht4,ite_true]
  rw [Finset.sum_congr rfl fun x hx ↦ by rw [e x hx]]
  have h3:=htied t ht4
  have h4:=hout t (by (clear * - ht; omega))
  simp only [stepMle] at h3 h4
  simp only [mul_add,Finset.sum_add_distrib,h3,h4]
  exact CharTwo.add_self_eq_zero _
variable {β:Type} {C:List Ev→Set β} [Finite β] {L₀:ℕ}
def TapePost (w h sb dsel:ℕ) (colM:β→ℕ→K) (R:β→Prop) (out:TapeOutE)
    (hist:List Ev):Prop :=
  out.1.length=w∧out.2.1.length=25∧out.2.2.2.sc.1.length=w ∧
    out.2.2.2.d.sl.1.length=2 ∧
    Doomed C (fun q ↦ RingColTrue h (colM q) out.2.2.2.d.ring ∧
      TiedD w (dOf w dsel (colM q)) out.1 out.2.1∧R q) hist
noncomputable def tapeSpec (hst:Stable C) (hcard : ∀ h,(C h).ncard≤L₀) {P sb dsel h:ℕ}
    (hw:P + 5 + 2 + sb=h + 6) (hsel:dsel < 2 ^ sb) (s:RecursionFast.Digest) {n:ℕ}
    (colM:β→ℕ→K) (R:β→Prop) {εmax T:ℝ≥0∞}
    (h46:(L₀:ℝ≥0∞) * errE 46≤εmax)
    (hrT:(∑ _i∈range 6,(L₀:ℝ≥0∞) * errE 1) + T≤εmax) :
    Spec (tapeProg (P + 5) sb dsel s n)
      (Doomed C (fun q ↦ TapeOut (P + 5) s n (dOf (P + 5) dsel (colM q))∧R q))
      (TapePost (C:=C) (P + 5) h sb dsel colM R) εmax
      (((P + 5:ℕ):ℝ≥0∞) * (L₀ * errE 1) + 0) T :=
  have h5:(L₀:ℝ≥0∞) * errE 5≤εmax:=le_trans (by gcongr; exact errE_mono (by norm_num)) h46
  have h2:(L₀:ℝ≥0∞) * errE 2 + 0≤εmax:=by
    rw [add_zero]; exact le_trans (by gcongr; exact errE_mono (by norm_num)) h46
  ((zeroSpec (T:=0) hst hcard (fun q ↦ tapeDelta (P + 5) s n (dOf (P + 5) dsel (colM q))) R
      (n:=P + 5 + 2) (m:=P + 5) (by omega)).mono
    (fun hist (hd:Doomed C (fun q ↦ TapeOut (P + 5) s n (dOf (P + 5) dsel (colM q))∧R q)
        hist) ↦ Doomed.mono hd fun q ⟨hz,hR⟩ ↦ ⟨(zeroOn_tapeDelta_iff _ s n _).1 hz,hR⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun r ↦
  if hr:r.length=P + 5 then
    ((doomReadN (T:=(L₀:ℝ≥0∞) * errE 5) hst
        (fun q ↦ ZeroOn (tapeDelta (P + 5) s n (dOf (P + 5) dsel (colM q))) r (P + 5 + 2)∧R q)
        h5 24).mono
      (fun _ hd ↦ hd.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun v ↦
    if hv:v.length=25 then
      ((tapeGkrSpec (T:=0) hst hcard
          (fun q ↦ TiedD (P + 5) (dOf (P + 5) dsel (colM q)) r v∧R q)
          (fun q ↦ chainIn s n (dOf (P + 5) dsel (colM q))) P hr hv h46 h2).mono
        (fun _ hd ↦ Doomed.mono hd.2 fun q ⟨hout,htied,hR⟩ ↦
          ⟨tapeDelta_zeroOn s n _ hr hout htied,hR⟩)
        (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun claim ↦
      if hc:claim.point.length + 4=P + 5 then
        (Spec.require (T:=0) (c:=1≤n∧n≤2 ^ (P + 5))
          (Post:=fun _ hist ↦ (1≤n∧n≤2 ^ (P + 5))∧(ClaimShape P claim ∧
            Doomed C (fun q ↦ ClaimTrue (tapeStates P (chainIn s n (dOf (P + 5) dsel (colM q))) 24) P
              claim∧(TiedD (P + 5) (dOf (P + 5) dsel (colM q)) r v∧R q)) hist))
          (fun _ hp hcond ↦ ⟨hcond,hp⟩)).bind' fun _ ↦
        if hb:1≤n∧n≤2 ^ (P + 5) then
          ((wireChSpec (T:=T) hst hcard hw hsel s hb.1 hb.2 claim hc colM
              (fun q ↦ TiedD (P + 5) (dOf (P + 5) dsel (colM q)) r v∧R q) h2 hrT).mono
            (fun _ hd ↦ doomed_inClaim_of_tape _ claim _ hd.2.2)
            (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun wo ↦
          (Spec.ret (r,v,claim,wo)).mono (fun _ hd ↦ ⟨hr,hv,hd.1,hd.2.1,hd.2.2⟩)
            (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
        else Spec.dead.mono (fun _ hd ↦ hb hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
      else Spec.dead.mono (fun _ (hd:ClaimShape P claim∧_) ↦ hc (by
          obtain ⟨-,h1,-⟩:=hd.1; omega)) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hd ↦ hv hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hd ↦ hr hd.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
end Lvm.KG
