import OpeningTrace76Rooted
import Batteries.Tactic.OpenPrivate
open private Lvm6.UnifiedPot.isNode4_parent_of_ne_seed from Lvm6UnifiedPot
open private Lvm6.UnifiedPot.idx_eq_of_snd_nodup from Lvm6UnifiedPot
open private Lvm6.UnifiedPot.digestBytes_eq_toQ from Lvm6UnifiedPot
open private Lvm6.UnifiedPot.toQ_append_inj from Lvm6UnifiedPot
namespace Trial.Entry.Opening.Trace.Route
open Packed674.Machine (Quiet)
set_option autoImplicit false
set_option maxHeartbeats 650000
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm6 Lvm6.V Lvm6.UnifiedPot
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Asm Lvm6.Inner4Ary.Whir4Ext
inductive Chain (L : Log) : ByteArray → Prop
  | start {i : Nat} {a : Digest} {hdr : ByteArray}
      (hq : L[i]? = some (q0Q,a)) (hv : hdr.data.getD 7 0 = 54) :
      Chain L (digestBytes a ++ hdr)
  | next {i : Nat} {q : ByteArray} {a : Digest}
      (prev : Chain L q) (hq : L[i]? = some (q,a)) (suffix : ByteArray) :
      Chain L (digestBytes a ++ suffix)
theorem Chain.size {L : Log} {q : ByteArray} (h : Chain L q) : 32 ≤ q.size := by
  have sz (d : Digest) : (digestBytes d).size = 32 := d.size_toArray
  cases h <;> rw [ByteArray.size_append,sz] <;> omega
theorem Chain.separate {L : Log} (hfb : ¬ FullBad L) {q : ByteArray} (hc : Chain L q)
    {tail : Log} {j : Nat} (hle : j ≤ L.length) {a : Digest}
    (hj : (L ++ tail)[j]? = some (q,a)) {I : NI4} (hi : IsNode4 (L ++ tail) j I) : False := by
  induction hc generalizing j a I with
  | start hq hv =>
    rcases Lvm6.UnifiedPot.isNode4_parent_of_ne_seed hi with
      ⟨_,_,_,_,_,_,_,_,h,hv4⟩ | ⟨_,hlt,_,_,_,_,_,hn,hp,h⟩
    · rw [hj,Option.some.injEq,Prod.mk.injEq] at h
      have e := h.1
      rw [Lvm6.UnifiedPot.digestBytes_eq_toQ,Lvm6.UnifiedPot.digestBytes_eq_toQ] at e
      have hh := (Lvm6.UnifiedPot.toQ_append_inj e).2
      rw [Array.toList_inj.mp hh,hv4.1] at hv
      contradiction
    · rw [hj,Option.some.injEq,Prod.mk.injEq] at h
      have e := h.1
      rw [Lvm6.UnifiedPot.digestBytes_eq_toQ,Lvm6.UnifiedPot.digestBytes_eq_toQ] at e
      obtain ⟨rfl,_⟩ := Lvm6.UnifiedPot.toQ_append_inj e
      have hp0 := hp
      rw [List.getElem?_append_left (lt_of_lt_of_le hlt hle)] at hp0
      obtain ⟨_,rfl⟩ := Lvm6.UnifiedPot.idx_eq_of_snd_nodup hfb hq hp0
      obtain ⟨_,_,he,hs⟩ := isNode4_query_ge32 hn
      rw [hp,Option.some.injEq,Prod.mk.injEq] at he
      rw [← he.1] at hs
      exact absurd hs (by decide)
  | next prev hq suf ih =>
    rcases Lvm6.UnifiedPot.isNode4_parent_of_ne_seed hi with
      ⟨_,hlt,_,_,_,_,_,hp,h,_⟩ | ⟨_,hlt,_,_,_,_,_,hn,hp,h⟩
    · rw [hj,Option.some.injEq,Prod.mk.injEq] at h
      have e := h.1
      rw [Lvm6.UnifiedPot.digestBytes_eq_toQ,Lvm6.UnifiedPot.digestBytes_eq_toQ] at e
      obtain ⟨rfl,_⟩ := Lvm6.UnifiedPot.toQ_append_inj e
      rw [List.getElem?_append_left (lt_of_lt_of_le hlt hle)] at hp
      have hs := prev.size
      rw [(Lvm6.UnifiedPot.idx_eq_of_snd_nodup hfb hq hp).2] at hs
      exact absurd hs (by decide)
    · rw [hj,Option.some.injEq,Prod.mk.injEq] at h
      have e := h.1
      rw [Lvm6.UnifiedPot.digestBytes_eq_toQ,Lvm6.UnifiedPot.digestBytes_eq_toQ] at e
      obtain ⟨rfl,_⟩ := Lvm6.UnifiedPot.toQ_append_inj e
      have lt := lt_of_lt_of_le hlt hle
      rw [List.getElem?_append_left lt] at hp
      obtain ⟨rfl,_⟩ := Lvm6.UnifiedPot.idx_eq_of_snd_nodup hfb hq hp
      exact ih lt.le ((List.getElem?_append_left lt).trans hq) hn
theorem quiet_chain {L : Log} (hfb : ¬ FullBad L) {q : ByteArray} (hc : Chain L q) :
    Quiet L q := by
  intro a I hi
  exact hc.separate hfb le_rfl (a := a) (by simp) hi
end Trial.Entry.Opening.Trace.Route
