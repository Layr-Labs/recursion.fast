import UnifiedForest
import PackedBundle0318
import Batteries.Tactic.OpenPrivate

namespace Packed674.FiatShamir
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm6 Lvm6.Inner4Ary
open private Lvm6.UnifiedPot.idx_eq_of_snd_nodup from Lvm6UnifiedPot
open private Packed674.FiatShamir.digestBytes_append_inj from UnifiedForest
set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- Only the prefix of the log preceding the fresh query is used. -/
inductive Path (L : Log) (tag : UInt8) : ByteArray → Prop
  | seed {i : ℕ} {a : Digest} {hdr : ByteArray}
      (hq : L[i]? = some (⟨q0Inner4.toArray⟩,a)) (hv : hdr.data.getD 7 0 = tag) :
      Path L tag (digestBytes a ++ hdr)
  | next {i : ℕ} {q : ByteArray} {a : Digest}
      (prev : Path L tag q) (hq : L[i]? = some (q,a)) (suffix : ByteArray) :
      Path L tag (digestBytes a ++ suffix)

theorem Path.size {L : Log} {tag : UInt8} {q : ByteArray} (h : Path L tag q) : 32 ≤ q.size := by
  have sz (d : Digest) : (digestBytes d).size = 32 := d.size_toArray
  cases h <;> rw [ByteArray.size_append,sz] <;> omega

theorem Path.unique {L : Log} (clean : ¬ FullBad L) {t u : UInt8} {q : ByteArray}
    (a : Path L t q) (b : Path L u q) : t = u := by
  induction a with
  | seed h tag =>
    generalize eq : digestBytes _ ++ _ = q' at b
    cases b with
    | seed h' tag' =>
      obtain ⟨_,rfl⟩ := Packed674.FiatShamir.digestBytes_append_inj eq
      exact tag.symm.trans tag'
    | next prev h' _ =>
      obtain ⟨rfl,_⟩ := Packed674.FiatShamir.digestBytes_append_inj eq
      have sz := prev.size
      rw [← (Lvm6.UnifiedPot.idx_eq_of_snd_nodup clean h h').2] at sz
      exact absurd sz (by decide)
  | next prev h suffix ih =>
    generalize eq : digestBytes _ ++ _ = q' at b
    cases b with
    | seed h' _ =>
      obtain ⟨rfl,_⟩ := Packed674.FiatShamir.digestBytes_append_inj eq
      have sz := prev.size
      rw [(Lvm6.UnifiedPot.idx_eq_of_snd_nodup clean h h').2] at sz
      exact absurd sz (by decide)
    | next prev' h' _ =>
      obtain ⟨rfl,_⟩ := Packed674.FiatShamir.digestBytes_append_inj eq
      exact ih ((Lvm6.UnifiedPot.idx_eq_of_snd_nodup clean h h').2.symm ▸ prev')

theorem terminal_path {L : Log} {q : ByteArray} (hc : Machine.Chain L q) : Path L 3 q := by
  induction hc with
  | start h v => exact .seed h v
  | next _ h s ih => exact .next ih h s

def Quiet (L : Log) (q : ByteArray) : Prop :=
  ∀ a I, ¬ IsNode4 (L ++ [(q,a)]) L.length I


theorem legacy_path {L tail : Log} {j : ℕ} {n : Whir4Ext.NI4}
    (node : Whir4Ext.IsNode4 (L ++ tail) j n) (le : j ≤ L.length) :
    ∃ q a, (L ++ tail)[j]? = some (q,a) ∧ Path L 2 q := by
  induction node with
  | seed lt h hj _ v =>
    rw [List.getElem?_append_left (lt_of_lt_of_le lt le)] at h
    exact ⟨_,_,hj,.seed h v.1⟩
  | capStart _ lt h hj _ _ ih | capStep _ lt _ h hj _ ih | capFin _ lt h hj _ ih
  | child _ lt h hj _ _ _ ih =>
    have inside := lt_of_lt_of_le lt le
    obtain ⟨_,_,found,prev⟩ := ih inside.le
    rw [h,Option.some.injEq,Prod.mk.injEq] at found
    rw [List.getElem?_append_left inside] at h
    exact ⟨_,_,hj,.next (found.1.symm ▸ prev) h _⟩


theorem unified_path {L tail : Log} {j : ℕ} {n : NI4}
    (node : IsNode4 (L ++ tail) j n) (le : j ≤ L.length) :
    ∃ q a, (L ++ tail)[j]? = some (q,a) ∧ Path L 50 q := by
  induction node with
  | seed lt h hj _ v =>
    rw [List.getElem?_append_left (lt_of_lt_of_le lt le)] at h
    exact ⟨_,_,hj,.seed h v.1⟩
  | capStart _ lt h hj _ _ ih | capStep _ lt _ h hj _ ih | capFin _ lt h hj _ ih
  | child _ lt h hj _ _ _ ih =>
    have inside := lt_of_lt_of_le lt le
    obtain ⟨_,_,found,prev⟩ := ih inside.le
    rw [h,Option.some.injEq,Prod.mk.injEq] at found
    rw [List.getElem?_append_left inside] at h
    exact ⟨_,_,hj,.next (found.1.symm ▸ prev) h _⟩

theorem quiet_of_path {L : Log} {q : ByteArray} {tag : UInt8}
    (clean : ¬ FullBad L) (path : Path L tag q) (other : tag ≠ 50) : Quiet L q := by
  intro a I hi
  obtain ⟨x,_,found,p⟩ := unified_path hi le_rfl
  simp only [List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero,
    Option.some.injEq,Prod.mk.injEq] at found
  exact other (path.unique clean (found.1.symm ▸ p))

theorem exclusive {L : Log} (clean : ¬ FullBad L) (q : ByteArray) :
    Machine.Quiet L q ∨ Quiet L q := by
  classical
  by_cases h : Machine.Quiet L q
  · exact .inl h
  unfold Machine.Quiet at h
  push Not at h
  obtain ⟨a,I,hi⟩ := h
  obtain ⟨x,_,found,p⟩ := legacy_path hi le_rfl
  simp only [List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero,
    Option.some.injEq,Prod.mk.injEq] at found
  exact .inr (quiet_of_path clean (tag := 2) (found.1.symm ▸ p) (by decide))

end Packed674.FiatShamir
