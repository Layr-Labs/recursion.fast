-- H19 logical child interface to the compact terminal. Based on #229 NodeBView and NodeBCopy.
import R15Pages
import R15Read
import Lvm6TyStmt
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3600000

namespace Lvm6.H19.Terminal
open RecursionFast Lvm Lvm.X Lvm6.Ty Lvm6.Node.R14 LeanVM.Parameters

section Layout
variable (index : ℕ → ℕ → ℕ)

def stream (t : ℕ) := (15 + t) * 262144
def sig (t : ℕ) := 5144576 + 65536*t

-- Read the destination directly. The H19 trace cutoff is 69,632. COM now
-- includes the last 64K block and the whole of terminal lane 41.
def result (t w : ℕ) : Option ℕ :=
  let p := index t (w / 16)
  if p < 344064 then some (16 * p + w % 16) else none

def addr (t w : ℕ) : Option ℕ :=
  if 14*262144 ≤ w ∧ w < 15*262144 then
    let u := w - 14*262144
    if u < 69632 then some (stream t + u)
    else if 131072 ≤ u ∧ u < 131072 + 65536 then some (sig t + (u - 131072)) else none
  else if 12*262144 ≤ w ∧ w < 14*262144 then
    let x := w - 12*262144
    let s := x / 8192
    some (x % 8192 + 8192*t + 16384 * (if s < 25 then s else 75+s))
  else if 8*262144 ≤ w ∧ w < 12*262144 then result index t (w - 8*262144)
  else if 15*262144 ≤ w ∧ w < 16*262144 then
    let x := w - 15*262144
    some (x % 8192 + 8192*t + 16384*(200 + x/8192))
  else if 16*262144 ≤ w ∧ w < 16*262144 + 8192 then
    some (w - 16*262144 + (225*16384 + 8192*t))
  else if 17*262144 ≤ w ∧ w < 18*262144 then
    let x := w - 17*262144
    some (x % 1024 + 1024*t + 2048*(1824+x/1024))
  else none

def view (t : ℕ) (q : Stack) (w : ℕ) : K := (addr index t w).elim 0 q

theorem result_lt {t w i : ℕ} (h : result index t w = some i) : i < 2^23 := by
  unfold result at h
  generalize index t (w / 16) = p at h
  dsimp only at h
  split at h
  · cases h; omega
  · contradiction



theorem addr_lt {t w i : ℕ} (ht : t < 2) (h : addr index t w = some i) : i < 2^23 := by
  unfold addr stream sig at h
  split at h
  · dsimp only at h
    split at h
    · simp only [Option.some.injEq] at h; omega
    · split at h
      · simp only [Option.some.injEq] at h; omega
      · cases h
  · split at h
    · dsimp only at h
      split at h <;> cases h <;> omega
    · split at h
      · exact result_lt index h
      · split_ifs at h <;> cases h <;> omega

theorem view_congr {o : Option ℕ} {f g : ℕ → K} (he : ∀ i, o = some i → f i = g i) :
    o.elim 0 f = o.elim 0 g := by
  cases o with
  | none => rfl
  | some i => exact he i rfl

theorem view_sOfB {t : ℕ} (ht : t < 2) (q : Stack) :
    view index t (fun i => (colOf 23 q).values.getD i 0) = view index t q := by
  funext w
  unfold view
  exact view_congr fun i hv => colOf_getD q (addr_lt index ht hv)

theorem trace_addr (t u : ℕ) (hu : u < 69632) :
    addr index t (recOff24 + u) = some (stream t + u) := by
  rw [show recOff24 = 14 * 262144 from rfl]
  unfold addr
  rw [if_pos (by omega)]
  dsimp only
  rw [Nat.add_sub_cancel_left, if_pos hu]

theorem signature_addr (t j : ℕ) (hj : j < 1194) :
    addr index t (recOff24 + QD.sB + j) = some (sig t + j) := by
  rw [show recOff24 = 14 * 262144 from rfl, show QD.sB = 131072 from rfl, Nat.add_assoc]
  unfold addr
  rw [if_pos (by omega)]
  dsimp only
  rw [Nat.add_sub_cancel_left, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]

theorem trace_bound : 6 + lanesOf Cert.lens24 ≤ 69632 := by decide +kernel

def child (q : Stack) (t : ℕ) : Signed :=
  Lvm6.X.leftOf6 Cert.lens24 Cert.leafLs24 (Lvm6.X.stW q) (stream t) (sig t)

theorem childB_view (t : ℕ) (q : Stack) :
    child q t = Cert.signedChild24 (view index t q) := by
  rw [child, Cert.signedChild24_eq]
  refine Lvm6.X.leftOf6_congr (fun u hu => ?_) (fun j hj => ?_)
  · change u < 6 + lanesOf Cert.lens24 at hu
    unfold Lvm6.X.stW view
    rw [trace_addr index t u (hu.trans_le trace_bound)]
    rfl
  · unfold Lvm6.X.stW view
    rw [signature_addr index t j (by omega)]
    rfl

end Layout

theorem two_children (q : Stack) :
    child q 0 = Cert.signedChild24 (view page 0 q) ∧ child q 1 = Cert.signedChild24 (view page 1 q) :=
  ⟨childB_view page 0 q, childB_view page 1 q⟩

#print axioms view_sOfB
#print axioms childB_view
#print axioms trace_bound
#print axioms two_children
end Lvm6.H19.Terminal
