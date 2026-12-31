import PrivateEvents
namespace Packed674.Columns14.JointDomain
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm6 Lvm6.Balanced Table Finset
open Machine Layer Machine.Future
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
attribute [local irreducible] keys Table.complete coordinates issue

def Selected (e : Events) (L : Log) (u : Assignment keys) : Prop :=
  (∀ i, (Future.book (plans e (Table.complete L u) i) L).failed = false) ∧
  Good (Table.complete L u)

theorem quota {e : Events} {u : Assignment keys} {L pre tail t : Log}
    {k : Fin 3} {state a last : Digest} {nonce : ByteArray} {ps : List Nat}
    (clean : ¬FullBad L) (sel : Selected e L u)
    (hist : History L (digestBytes state ++ nonce) t) (len : t.length = drawAt k)
    (sep : ¬ IsMerkleSize (digestBytes state ++ nonce).size)
    (eq : L = (pre ++ [(digestBytes state ++ nonce,a)]) ++ tail)
    (draw : (Trial.trialDraw (tree k) state nonce).runLog L = some (some (ps,last)))
    (S : Finset (Position k)) (extra : Finset Nat)
    (small : extra.card ≤ JointBinding.truncHitWeight (tree k).idx pre)
    (posted : e.sites (Table.complete L u) k pre (digestBytes state ++ nonce) t = S.image Fin.val ∪ extra)
    (covered : ∀ j ∈ ps, j ∈ S.image Fin.val ∪ extra) :
    JointPrice.agree k + 21 ≤ S.card := by
  let v := Table.complete L u
  let i := primary v
  let p := plans e v i
  have live : (book p L).failed = false := sel.1 i
  obtain ⟨ne,issued⟩ := hist.issued clean (issue e v i) eq sep
  rw [show i = primary v from rfl,draw_hit e v k pre t _ len,posted] at issued

  by_contra! h
  have limit : Trial.allowance (tree k) = JointPrice.agree k + 20 := by fin_cases k <;> decide
  have low : (S.image Fin.val ∪ extra).card ≤
      Trial.allowance (tree k) + JointBinding.truncHitWeight (tree k).idx pre := by
    have := card_union_le (S.image Fin.val) extra
    have : (S.image Fin.val).card ≤ S.card := card_image_le
    omega
  rw [eq] at clean draw live
  have safeDraw := Future.safe ne live
  change p.issue pre _ = (Trial.pricedDraw (tree k) pre (S.image Fin.val ∪ extra)).run at issued
  rw [issued,Trial.pricedDraw_live low clean rfl draw,Future.hit] at safeDraw
  exact of_decide_eq_false safeDraw covered

theorem concrete_law (vk : Digest) : MaskLaw (FiatShamir.combined (price (Replay.route vk).events)) :=
  unifiedLaw (Replay.route vk).events
end
end Packed674.Columns14.JointDomain
