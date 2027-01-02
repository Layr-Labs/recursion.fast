import PublicCursor76
import PublicLoad76
import ExtractOpening76Layout
namespace Packed674.Columns14.PublicInput
open RecursionFast Lvm Packed674.Wire Machine
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000
variable {pi logical : Proof} {k : Fin 3}
def Slices (pi logical : Proof) := 19638 ≤ pi.size ∧ PublicPrefix.slices pi logical = true
theorem Slices.eq (h : Slices pi logical) (k : Fin 3) :
    pi.extract (rootOffset k) (rootOffset k+32) = logical.extract (rootOffset k+96) (rootOffset k+96+32) ∧
    (k = 2 ∨ pi.extract (highOffset k) (highOffset k+64) = logical.extract (highOffset k+96) (highOffset k+96+64)) := by
  have ok := h.2
  simp only [PublicPrefix.slices,List.all_cons,List.all_nil,Bool.and_eq_true,beq_iff_eq] at ok
  fin_cases k
  · exact ⟨ok.1,.inr ok.2.2.2.1⟩
  · exact ⟨ok.2.1,.inr ok.2.2.2.2.1⟩
  · exact ⟨ok.2.2.1,.inl rfl⟩
theorem high_bytes (l : Fin 3) (pi : Proof) (a n : Nat)
    (len : a+16*n ≤ pi.size) (offset : a = highOffset l) (count : n = highCount l) :
    HighBytes l pi (Array.ofFn fun i : Fin n => readE (pi.extract a (a+16*n)) (16*i.val)) := by
  subst a n
  refine ⟨len,?_⟩
  intro i hi
  unfold highE
  rw [getElem!_pos _ i (by rw [Array.size_ofFn]; exact hi),Array.getElem_ofFn]
  simp only [readE_slice pi (highOffset l) _ (16*i) len (by omega)]
theorem restored_high (h : Slices pi logical) (k : Fin 3) (early : k ≠ 2) :
    HighBytes k pi (BEEP.highFour (logical.extract (highOffset k+96) (highOffset k+96+64))) := by
  rw [← (h.eq k).2.resolve_left early]
  exact high_bytes k pi (highOffset k) 4 (le_trans (by fin_cases k <;> decide) h.1) rfl (ite_eq_right early).symm
theorem restored_root (h : Slices pi logical) (u : Cursor)
    (hu : u.pi = logical) (off : u.k = rootOffset k+96) :
    RootBytes k pi (seedRoot u) := by
  refine ⟨⟨{u with pi := pi,k := rootOffset k},rfl,rfl,?_,?_⟩⟩
  · change rootOffset k + 32 ≤ pi.size
    exact le_trans (by fin_cases k <;> decide) h.1
  · simp only [seedRoot,hu,off,(h.eq k).1]
end Packed674.Columns14.PublicInput
namespace Trial.Entry.Opening.Trace
open RecursionFast Lvm Packed674 Packed674.Wire Columns14.Reader BEEP Route
open _root_.Trial.Entry.Opening.Trace.Auth
open Packed674.Columns14.PublicInput
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 15000
local instance : Monad OProg where
  pure := .ret
  bind := OProg.bind
variable {L : Log} {c t : Cursor}
variable {L : Log} {c t : Cursor} {l : Layer} {cs : Array (FE2 × FE2)} {poly : Array FE2}
    {root : Digest} {size : Nat} {out : Array Sample}
theorem rows_disk {start : Nat} {ps : List Nat} {live : Layer.Live} {rows : Array Sample}
    (e : (trialOpenRows l root cs poly start ps live rows c).runLog L = some (some (size,out),t)) :
    t.k = c.k + ps.length * rowBytes l := by
  induction ps generalizing live rows c with
  | nil =>
    rw [trialOpenRows] at e
    obtain ⟨res,_,hr⟩ := bind_inv e
    cases res with
    | none => cases hr
    | some k =>
      simp only [OProg.runLog,Option.some.injEq,Prod.mk.injEq] at hr
      rw [← hr.2]
      simp
  | cons p ps ih =>
    rw [trialOpenRows] at e
    split at e
    · obtain ⟨x,_,hr⟩ := bind_inv e
      split at hr
      · cases hr
      next row cur hrow =>
        obtain ⟨d,_,hs⟩ := Layer.query_inv hr
        split at hs
        · cases hs
        next =>
          have k := ih hs
          obtain ⟨hk,_,_⟩ := readRow_offsets (read_row hrow).1
          rw [k,hk,List.length_cons,Nat.add_mul,one_mul]
          omega
    · cases e
theorem batch_disk (run : Success L (trialRows l root cs poly) c (size,out) t) :
    t.pi = c.pi ∧ t.k = c.k+8+queries l*rowBytes l := by
  obtain ⟨nonce,u,ps,last,read,draw,len,opened⟩ := rows_trace run
  obtain ⟨_,rfl,_,rfl⟩ := Columns14.Trial.take_raw read
  obtain ⟨_,file,_⟩ := rows_state opened
  have pos := rows_disk opened
  rw [len] at pos
  exact ⟨file,pos⟩
theorem Handoff.Played.disk {h : Handoff} {s z : PartialOpening} {l : Layer}
    {cs : Pairs} {pi logical : Proof} {k next : Fin 3}
    (play : h.Played L l s z cs c t)
    (restore : Slices pi logical) (file : c.pi = logical)
    (offset : c.k + (if l = .first then 848 else 816) = highOffset k + 96)
    (early : k ≠ 2) (link : highOffset k + 64 = rootOffset next) :
    HighBytes k pi (BEEP.highFour h.high) ∧ RootBytes next pi z.next.1 ∧
    t.pi = logical ∧ t.k = rootOffset next + 96 + 136 + 8 + queries l * rowBytes l + 8 := by
  obtain ⟨b,v,f,d,e,n,a,fold,read,seed,adv,rows,grp⟩ := play
  obtain ⟨pb,kb⟩ := fold.disk
  obtain ⟨_,readHigh,_,hv⟩ := take_ok read
  have off : b.k = highOffset k + 96 := kb.trans offset
  have pv : v.pi = logical := by rw [hv]; exact pb.trans file
  have kv : v.k = rootOffset next + 96 := by rw [hv]; dsimp; omega
  have root := restored_root restore v pv kv
  obtain ⟨_,eq,_⟩ := later_size seed
  rw [← eq] at root
  obtain ⟨pf,kf⟩ := seed_disk seed
  obtain ⟨_,rfl⟩ := advance_ok adv
  obtain ⟨pa,ka⟩ := batch_disk rows
  obtain ⟨_,_,_,_,pt,kt,_⟩ := group_ok grp
  refine ⟨?_,root,pt.trans (pa.trans (pf.trans pv)),?_⟩
  · rw [readHigh,pb,file,off]
    exact restored_high restore k early
  · dsimp only at ka
    rw [kt,ka,kf,kv]
end Trial.Entry.Opening.Trace
