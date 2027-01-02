import PublicBytes76
import PublicEnds76
namespace Trial.Entry.Public
open RecursionFast Lvm Lvm.FS Lvm.T Lvm6 Lvm6.UnifiedPot
open Packed674 Packed674.Wire Columns14 Columns14.PublicInput
open Trial.Entry.Opening Trial.Entry.Opening.Trace
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 18000
variable {L : Log} {d : Record76 L} {t : Checked} {vk c : Digest} {pi : Proof}
theorem Record76.Valid.disk (ok : d.Valid t vk c pi)
    (layout : PublicPrefix.layout vk c (pi.extract 0 (pi.size-59)) = true) :
    Slices pi d.o.data := by
  unfold PublicPrefix.layout at layout
  split at layout
  · contradiction
  next valid =>
    simp only [Bool.or_eq_true,decide_eq_true_eq,not_or,not_lt] at valid
    rw [ok.transport,ok.hdr] at layout
    simp only [Bool.and_eq_true] at layout
    have le := valid.1
    rw [ByteArray.size_extract] at le
    refine ⟨by omega,?_⟩
    have slices := layout.1.1.2
    unfold PublicPrefix.slices at slices ⊢
    rw [List.all_eq_true] at slices ⊢
    intro x hx
    obtain ⟨i,n⟩ := x
    have bound : i+n ≤ 19638 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hx
      omega
    specialize slices (i,n) hx
    dsimp only at slices ⊢
    rw [ByteArray.extract_extract,Nat.zero_add,Nat.zero_add,Nat.min_eq_left (by omega)] at slices
    exact slices
theorem Record76.Valid.public_inputs (ok : d.Valid t vk c pi)
    (layout : PublicPrefix.layout vk c (pi.extract 0 (pi.size-59)) = true)
    (clean : ¬FullBad L) (g : d.Guarded) :
    RootBytes 0 pi d.s.cap ∧ RootBytes 1 pi d.u.j.next.1 ∧ RootBytes 2 pi d.u.k.next.1 ∧
    Machine.PublicPolyLog.Source 0 pi L (BEEP.highFour d.u.d.high) ∧
    Machine.PublicPolyLog.Source 1 pi L (BEEP.highFour d.u.e.high) ∧
    Machine.PublicPolyLog.Source 2 pi L (Array.ofFn fun i : Fin 101 => readE d.v.high (16*i.val)) := by
  obtain ⟨root₀,high₂⟩ := ok.ends layout clean g
  have slices := ok.disk layout
  obtain ⟨u,v,x,y,read,mix,first,middle,_⟩ := ok.chain
  obtain ⟨_,_,_,hu⟩ := take_ok read
  obtain ⟨_,_,_,_,pv,kv,_⟩ := group_ok mix
  rw [hu] at pv kv
  change v.k = 4072 at kv
  obtain ⟨high₀,root₁,px,kx⟩ := first.disk (k := 0) (next := 1) slices pv
    (by rw [kv]; rfl) (by decide) rfl
  obtain ⟨high₁,root₂,_,_⟩ := middle.disk (k := 1) (next := 2) slices px
    (by rw [kx]; rfl) (by decide) rfl
  exact ⟨root₀,root₁,root₂,high₀,high₁,high₂⟩
end Trial.Entry.Public
