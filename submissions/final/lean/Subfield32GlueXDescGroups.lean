import Lvm6XDescGroups
import Subfield32Frame
import Subfield32Desc
import Subfield32XDesc
import Subfield32XDescDec
import Subfield32GlueXDescLoop
set_option autoImplicit false
set_option maxRecDepth 8000
set_option autoImplicit false

namespace Lvm6.Subfield32.X
open Lvm6.X

open Lvm6.FocusWire (fillIRBC fillTabBC)
open RecursionFast Lvm.X Lvm.Nb Lvm6.FD Finset

structure GroupSem (I : Array Word) (N ℓ B colB str : ℕ) (M₀ : Mem) (Ss : ℕ → List ℕ)
    (ys : ℕ → ℕ → ℕ → BF64) (Q : ℕ → St → Prop) (sz : ℕ) (g : GroupX) (r : ℕ) : Prop where
  h64 : colB + str * g.n < 2 ^ 64
  hsz : colB + str * g.n ≤ sz
  hr64 : r + g.nr < 2 ^ 64
  hmS : ∀ j < g.nr, (Ss (r + j)).length = g.m
  hm : g.m ≤ 2 ^ ℓ
  hSn : ∀ j < g.nr, ∀ x ∈ Ss (r + j), x < 2 ^ ℓ
  hsw : WF g.sb
  hsl : AllBelow rRd g.sb
  hw : WF g.ld
  hl : AllBelow rRd g.ld
  hsb : ∀ j < g.nr, SbOkW I g.sb B ℓ (Ss (r + j)) (fun s ↦ Q (r + j) s ∧ rd s.M rRd = toWord (r + j))
  hld : ∀ j < g.nr, ∀ q < g.n,
    LoadOkB I (.seq (.blk [.const rRd (toWord (r + j)), .const Lvm6.X.rLn (toWord q)]) g.ld) ℓ B M₀ (ys (r + j) q)
  hstep : ∀ j < g.nr, ∀ s s', Q (r + j) s → Lvm6.Subfield32.X.RoundPost N ℓ B colB str g.n (Ss (r + j)) (ys (r + j)) s s' →
    Q (r + (j + 1)) s'

def GroupsSem (I : Array Word) (N ℓ B colB str : ℕ) (M₀ : Mem) (Ss : ℕ → List ℕ) (ys : ℕ → ℕ → ℕ → BF64)
    (Q : ℕ → St → Prop) (sz : ℕ) : List GroupX → ℕ → Prop
  | [], _ => True
  | g :: gs, r => Lvm6.Subfield32.X.GroupSem I N ℓ B colB str M₀ Ss ys Q sz g r ∧ Lvm6.Subfield32.X.GroupsSem I N ℓ B colB str M₀ Ss ys Q sz gs (r + g.nr)

theorem groupsX_sem (I : Array Word) {N ℓ B colB str : ℕ} (M₀ : Mem) (Ss : ℕ → List ℕ)
    (ys : ℕ → ℕ → ℕ → BF64) (Q : ℕ → St → Prop) (hN : ℓ + 1 ≤ N) (hN64 : N ≤ 64) (hB : regs ≤ B)
    (hcol : fdEnd B ℓ ≤ colB) (hstr : 2 ^ ℓ ≤ str) (hQ : ∀ j, HeapPred (Q j)) :
    ∀ (gs : List GroupX) (r : ℕ) (s : St), Lvm6.Subfield32.X.GroupsSem I N ℓ B colB str M₀ Ss ys Q s.M.size gs r → Inv s.M →
      Q r s → rd s.M rRd = toWord r → (∀ x, regs ≤ x → x < B → rd s.M x = rd M₀ x) →
      Q (r + (gs.map GroupX.nr).sum) (semXIR I (Lvm6.Subfield32.Desc.groupsX N ℓ B colB str gs) s) ∧
        Inv (semXIR I (Lvm6.Subfield32.Desc.groupsX N ℓ B colB str gs) s).M ∧ (semXIR I (Lvm6.Subfield32.Desc.groupsX N ℓ B colB str gs) s).o = s.o ∧
        (semXIR I (Lvm6.Subfield32.Desc.groupsX N ℓ B colB str gs) s).M.size = s.M.size ∧
        rd (semXIR I (Lvm6.Subfield32.Desc.groupsX N ℓ B colB str gs) s).M rRd = toWord (r + (gs.map GroupX.nr).sum) ∧
        ∀ x, regs ≤ x → x < B → rd (semXIR I (Lvm6.Subfield32.Desc.groupsX N ℓ B colB str gs) s).M x = rd M₀ x
  | [], r, s, _, hM, hQ0, hR, h0 => by
    simp only [List.map_nil, List.sum_nil, Nat.add_zero]
    exact ⟨hQ0, hM, rfl, rfl, hR, h0⟩
  | g :: gs, r, s, ⟨hg, hgs⟩, hM, hQ0, hR, h0 => by
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := Lvm6.Subfield32.X.groupX_sem I (N := N) (ℓ := ℓ) (B := B) (colB := colB) (str := str)
      (r0 := r) g M₀ (fun j ↦ Ss (r + j)) (fun j ↦ ys (r + j)) (fun j ↦ Q (r + j)) hN hN64 hB hcol hstr hg.h64
      hg.hr64 hg.hmS hg.hm hg.hSn hg.hsw hg.hsl hg.hw hg.hl (fun j ↦ hQ (r + j)) hg.hsb hg.hld hg.hstep s hM
      (by simpa only [Nat.add_zero] using hQ0) hR h0 hg.hsz
    rw [Lvm6.Subfield32.Desc.groupsX, semXIR_seq]
    generalize semXIR I (Lvm6.Subfield32.Desc.groupX N ℓ B colB str g) s = s1 at a1 a2 a3 a4 a5 a6
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := Lvm6.Subfield32.X.groupsX_sem I M₀ Ss ys Q hN hN64 hB hcol hstr hQ gs (r + g.nr) s1
      (by rw [a4]; exact hgs) a2 a1 a5 a6
    have e : r + g.nr + (gs.map GroupX.nr).sum = r + ((g :: gs).map GroupX.nr).sum := by
      simp only [List.map_cons, List.sum_cons]; omega
    rw [e] at b1 b5
    exact ⟨b1, b2, b3.trans a3, b4.trans a4, b5, b6⟩

end Lvm6.Subfield32.X
