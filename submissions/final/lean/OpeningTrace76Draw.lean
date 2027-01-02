import OpeningTrace76Digits
import OpeningTrace76Openings
import OpeningTrace76Prefix
import OpeningTrace76Authenticated
import BitGrade
import PackedIndexKeys
import BipartiteBank
import Batteries.Tactic.OpenPrivate
section
section
namespace Trial.Entry.Opening.Trace.Draw
open Packed674
open RecursionFast Lvm Lvm.FS LeanVM.Parameters Finset Machine
open Layer (firstBytes digitAt digit40 digits_inj first_get first_tail little_inj)
open Machine.Future (inside risk supported_sum)
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048
open Machine.Future (run run_answer run_done)
variable {l : Layer} {pre tail : Log} {q : ByteArray} {a : Digest}
theorem more_run (bad : List Nat → Prop) (n : Nat) (ps : List Nat) {out : List Nat} {last : Digest}
    (clean : ¬FullBad ((pre ++ [(q,a)]) ++ tail))
    (h : (morePositions l n a ps).runLog ((pre ++ [(q,a)]) ++ tail) = some (out,last)) :
    Future.run (more l bad n a ps) tail = .done (decide (bad out)) := by
  induction n generalizing pre tail q a ps with
  | zero =>
    rw [morePositions,OProg.runLog] at h
    cases h
    rw [more,run_done]
  | succ n ih =>
    rw [morePositions] at h
    obtain ⟨b,mem,hb⟩ := Layer.query_inv h
    have later := answer_later clean (b := b) (by rw [ByteArray.append_empty]; exact mem)
    obtain ⟨xs,ys,rfl⟩ := List.append_of_mem later
    have unique : (((pre ++ [(q,a)]) ++ (xs ++ (digestBytes a ++ ByteArray.empty,b)::ys)).map Prod.fst).Nodup :=
      Classical.byContradiction fun e => clean (.inl e)
    rw [List.map_append,List.nodup_append] at unique
    rw [more,ByteArray.append_empty,run_answer _ _ _ _ _ (by simpa only [ByteArray.append_empty] using unique.2.1)]
    rw [← List.append_assoc,show (digestBytes a ++ ByteArray.empty,b)::ys =
      [(digestBytes a ++ ByteArray.empty,b)] ++ ys from rfl,← List.append_assoc] at clean hb
    exact ih _ clean hb
theorem draw_run (S : Finset Nat) {out : List Nat} {last state : Digest} {nonce : ByteArray}
    (clean : ¬FullBad ((pre ++ [(q,a)]) ++ tail))
    (hq : q = digestBytes state ++ nonce)
    (h : (trialDraw l state nonce).runLog ((pre ++ [(q,a)]) ++ tail) = some (some (out,last))) :
    Future.run (drawFuture l S a) tail = .done (decide (inside S out)) := by
  subst q
  unfold trialDraw at h
  split at h
  next =>
    obtain ⟨b,mem,hb⟩ := Layer.query_inv h
    have equal : a = b := by
      have uniq : (((pre ++ [(digestBytes state ++ nonce,a)]) ++ tail).map Prod.fst).Nodup :=
        Classical.byContradiction fun e => clean (.inl e)
      have m : (digestBytes state ++ nonce,a) ∈ (pre ++ [(digestBytes state ++ nonce,a)]) ++ tail := by simp
      obtain ⟨i,hi,ei⟩ := List.mem_iff_getElem.mp m
      obtain ⟨j,hj,ej⟩ := List.mem_iff_getElem.mp mem
      let log := (pre ++ [(digestBytes state ++ nonce,a)]) ++ tail
      have same : (log.map Prod.fst)[i]'(by simpa [log] using hi) =
          (log.map Prod.fst)[j]'(by simpa [log] using hj) := by
        unfold log
        rw [List.getElem_map,List.getElem_map,ei,ej]; rfl
      have ij := uniq.getElem_inj_iff.mp same
      subst j
      rw [ei] at ej
      exact (Prod.mk.inj ej).2
    subst b
    dsimp only at hb
    split at hb
    next paid =>
      obtain ⟨v,hv,ret⟩ := Wire.bind_inv hb
      change some (some v) = some (some (out,last)) at ret
      cases ret
      unfold drawFuture
      rw [ite_eq_left (show Wire.ticket a < ticket l from paid)]
      exact more_run (inside S) _ _ clean hv
    next => cases hb
  next => cases h
def allowance (l : Layer) := agreement l + 20
def multiplier (l : Layer) (H : Nat) : ℝ≥0 :=
  (((allowance l + H : Nat) : ℝ≥0) / allowance l) ^ queries l
theorem draw_price (l : Layer) (H : Nat) (S : Finset Nat) (size : S.card ≤ allowance l + H) :
    ∑ a : Digest, (drawFuture l S a).risk ≤
      Binding.εDraw * multiplier l H * 2^256 := by
  apply le_of_mul_le_mul_right _ (show (0 : ℝ≥0) < (2^256 : ℝ≥0)^(extra l) by positivity)
  refine (draw_mass l S).trans ?_
  have pos : (0 : ℝ≥0) < allowance l := by
    exact_mod_cast (show 0 < allowance l by unfold allowance; omega)
  apply le_of_mul_le_mul_right _ (show (0 : ℝ≥0) < 2^139 * (allowance l : ℝ≥0)^queries l by positivity)
  have h : (massBound l S.card : ℝ≥0) * 2^139 * (allowance l : ℝ≥0)^queries l ≤
      1895 * (2^256)^(extra l+1) * (((allowance l + H : Nat) : ℝ≥0))^queries l := by
    exact_mod_cast mass_price l S.card H size
  rw [← mul_assoc]
  refine h.trans (le_of_eq ?_)
  unfold Binding.εDraw multiplier
  rw [div_pow, inv_pow, pow_succ _ (extra l)]
  field_simp
open Machine.Future (Away digest_away)
theorem more_away (l : Layer) (bad : List Nat → Prop) (n : Nat) (d : Digest) (ps : List Nat) :
    Away (more l bad n d ps) := by
  induction n generalizing d ps with
  | zero => rw [more,Away]; trivial
  | succ n ih =>
    rw [more,Away]
    exact ⟨digest_away d,fun a => ih _ _⟩
def charge (l : Layer) (H : Nat) := Binding.εDraw * (multiplier l H - 1)
theorem cost_split (l : Layer) (H : Nat) :
    Binding.εDraw * multiplier l H = Binding.εDraw + charge l H := by
  have pos : (0 : ℝ≥0) < allowance l := by
    exact_mod_cast (show 0 < allowance l by unfold allowance; omega)
  have ge : 1 ≤ multiplier l H := by
    unfold multiplier
    refine one_le_pow₀ ((one_le_div pos).mpr ?_)
    exact_mod_cast Nat.le_add_right (allowance l) H
  unfold charge
  rw [mul_tsub, mul_one, add_tsub_cancel_of_le (le_mul_of_one_le_right zero_le ge)]
def drawTest (l : Layer) (H : Nat) (S : Finset Nat) (size : S.card ≤ allowance l + H) :
    Machine.Test where
  run := drawFuture l S
  excess := charge l H
  cost _ _ _ _ := by
    refine (draw_price l H S size).trans ?_
    rw [cost_split]
    refine mul_le_mul_of_nonneg_right (add_le_add ?_ le_rfl) zero_le
    unfold Binding.εDraw Lvm6.Inner4Ary.Whir4Ext.ε4_nn
    rw [← NNReal.coe_le_coe]; push_cast; norm_num [Lvm6.Inner4Ary.epsIBNum4_120]
  away d := by
    unfold drawFuture
    split
    · exact more_away ..
    · rw [Away]; trivial
end
end Trial.Entry.Opening.Trace.Draw
end
section
namespace Trial.Entry.Opening.Trace.Draw
open RecursionFast Lvm Lvm.FS LeanVM.Parameters Finset Packed674 Machine
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
def priced (l : Layer) (H : Nat) (S : Finset Nat) : Test :=
  if h : S.card ≤ allowance l + H then drawTest l H S h
  else drawTest l H ∅ (by simp)
theorem priced_excess (l : Layer) (H : Nat) (S : Finset Nat) :
    (priced l H S).excess = charge l H := by unfold priced; split <;> rfl
theorem quota {l : Layer} {pre tail : Log} {a state last : Digest} {nonce : ByteArray}
    {ps : List Nat} {n : Nat} {S : Finset (Fin n)} {extraSet : Finset Nat} {H : Nat}
    (small : extraSet.card ≤ H)
    (clean : ¬FullBad ((pre ++ [(digestBytes state ++ nonce,a)]) ++ tail))
    (draw : (trialDraw l state nonce).runLog ((pre ++ [(digestBytes state ++ nonce,a)]) ++ tail) =
      some (some (ps,last)))
    (covered : ∀ j ∈ ps, j ∈ S.image Fin.val ∪ extraSet)
    {p : Future.Plan} (ne : pre ≠ [])
    (issued : p.issue pre (digestBytes state ++ nonce) =
      (priced l H (S.image Fin.val ∪ extraSet)).run)
    (live : (Future.book p ((pre ++ [(digestBytes state ++ nonce,a)]) ++ tail)).failed = false) :
    agreement l + 21 ≤ S.card := by
  by_contra! h
  have low : (S.image Fin.val ∪ extraSet).card ≤ allowance l + H := by
    have := card_union_le (S.image Fin.val) extraSet
    have : (S.image Fin.val).card ≤ S.card := card_image_le
    unfold allowance
    omega
  have safeDraw := Future.safe ne live
  rw [issued,priced,dite_eq_left low] at safeDraw
  change Future.hit (Future.run (drawFuture l (S.image Fin.val ∪ extraSet) a) tail) = false at safeDraw
  rw [draw_run _ clean rfl draw,Future.hit] at safeDraw
  exact of_decide_eq_false safeDraw covered
end
end Trial.Entry.Opening.Trace.Draw
end
section
namespace Trial.Entry.Opening.Trace.Auth
open RecursionFast Lvm Packed674 Packed674.Wire
open Packed674.Layer (Live query_inv)
open Packed674.Columns14.Trial (sibling)
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 10000
open Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Recovery Columns14 Machine
open scoped Classical
noncomputable section
section
variable {l : Layer} {root : Digest} {L : Log} {cs : Array (FE2 × FE2)} {poly : Array FE2}
    {ps : List Nat} {u : Wire.Cursor} {rows out : Array Sample}
theorem Evidence.keeps (ev : Evidence l root L cs poly ps u rows out) :
    ∀ s ∈ rows.toList, s ∈ out.toList := by
  induction ev with
  | done => exact fun _ h => h
  | step _ _ _ _ ih => exact fun s h => ih _ (collect_mem s h _ _)
theorem Evidence.at_pos (ev : Evidence l root L cs poly ps u rows out) (p : Nat) (hp : p ∈ ps) :
    ∃ x row c c', (l.point p).runLog L = some x ∧ Wire.readRow l cs poly x c = some (row,c') ∧
      Opened l root L p row ∧ ∀ s ∈ (Wire.collect l cs x row #[]).toList, s ∈ out.toList := by
  induction ev with
  | done => simp at hp
  | step pt read opened rest ih =>
    rcases List.mem_cons.mp hp with rfl | hp
    · refine ⟨_,_,_,_,pt,read,opened,fun s hs => Evidence.keeps rest s ?_⟩
      unfold Wire.collect at hs ⊢
      split <;> simp_all
    · exact ih hp
end
theorem sampled {l : Layer} {root : Digest} {L : Log} {cs : Array (FE2 × FE2)} {poly : Array FE2}
    {ps : List Nat} {u : Wire.Cursor} {rows out : Array Sample}
    (x : Fin (sites l) → Word) (P : E2[X])
    (consistent : ∀ j : Fin (sites l), ∀ z, (l.point j.val).runLog L = some z → z = (x j).toNat)
    (ev : Evidence l root L cs poly ps u rows out)
    (early : l ≠ .last → ∀ s ∈ out.toList, s.target.toE2 = P.eval s.z.toE2)
    (last : l = .last → ∀ z, (eval132 z poly).toE2 = P.eval (Quad.C z.toBF64)) :
    ∀ j : Fin (sites l), j.val ∈ ps → ∃ row,
      Opened l root L j.val row ∧ RowFold.result (x j) cs row = P.eval (embed (x j)) := by
  intro j hj
  obtain ⟨z,row,c,c',pt,read,opened,mem⟩ := Evidence.at_pos ev _ hj
  refine ⟨row,opened,?_⟩
  have hz : (⟨z.toUInt64⟩ : FK) = RowFold.pointK (x j) := by
    rw [consistent j z pt]
    simp [RowFold.pointK,Nat.toUInt64]
  by_cases h : l = .last
  · rw [h] at read
    obtain ⟨wire,rest⟩ := read_last read
    rw [hz] at rest
    exact (BEEP.restore_eq rest).trans (last h _)
  · let ptK := RowFold.pointK (x j)
    let s := Sample.mk (FE2.ofK ptK) [] (foldRow ptK cs (Array.ofFn fun i : Fin 16 => readE row (16*i.val)))
    have eq := early h s (mem s (by simp [Wire.collect,h,hz,s,ptK]))
    change RowFold.result (x j) cs row = P.eval (FE2.ofK ptK).toE2 at eq
    rw [FE2.toE2_ofK] at eq
    exact eq
theorem Evidence.bound {l : Layer} {root : Digest} {L : Log} {cs : Pairs} {poly : Array FE2}
    {ps : List Nat} {u : Wire.Cursor} {rows out : Array Sample}
    (ev : Evidence l root L cs poly ps u rows out) : ∀ i ∈ ps, i < sites l := by
  intro i hi
  obtain ⟨_,_,_,_,_,_,op,_⟩ := ev.at_pos _ hi
  exact op.1
end
end Trial.Entry.Opening.Trace.Auth
end
section
namespace Trial.Entry.Opening.Trace.Auth
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Packed674 Machine Packed674.Layer Packed674.Wire
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
def data (l : Layer) (pre : Log) (root : Digest) (j : Fin (sites l)) :=
  (prefixRow l pre root j.val).getD ByteArray.empty
def matchedSites (l : Layer) (pre : Log) (root : Digest) (x : Fin (sites l) → Word)
    (cs : Pairs) (P : E2[X]) : Finset (Fin (sites l)) :=
  univ.filter fun j => ∃ row, prefixRow l pre root j.val = some row ∧
    RowFold.result (x j) cs row = P.eval (embed (x j))
variable {l : Layer} {pre L : Log} {root : Digest} {cs : Pairs} {poly : Array FE2}
    {x : Fin (sites l) → Word} {P : E2[X]} {c t : Cursor} {out : Nat × Array Packed674.Sample}
theorem matches_hit (j : Fin (sites l)) (h : j ∈ matchedSites l pre root x cs P) :
    RowFold.result (x j) cs (data l pre root j) = P.eval (embed (x j)) := by
  obtain ⟨row,r,eq⟩ := (mem_filter.mp h).2
  simpa only [data,r,Option.getD_some] using eq
def Frozen (l : Layer) (root : Digest) (L : Log) (cutoff : Nat) (extra : Finset Nat) : Prop :=
  (∀ q, (q,root) ∈ L → (q,root) ∈ L.take cutoff) ∧
  ∀ p : Fin (sites l), p.val ∉ extra →
    (∀ s j, leaf l p.val / 2^s = j → 0 < j → ¬ LateEdge l root L cutoff j) ∧
    Unambiguous l (L.take cutoff) root p.val
def request (c : Cursor) := digestBytes c.st ++ c.pi.extract c.k (c.k+8)
theorem coverage {cutoff H : Nat} {extra : Finset Nat} {a : Digest} {tail : Log}
    (auth : Openings L l root cs poly c out t)
    (consistent : ∀ j : Fin (sites l), ∀ z, (l.point j.val).runLog L = some z → z = (x j).toNat)
    (early : l ≠ .last → ∀ s ∈ out.2.toList, s.target.toE2 = P.eval s.z.toE2)
    (finalEq : l = .last → ∀ z, (eval132 z poly).toE2 = P.eval (Quad.C z.toBF64))
    (clean : ¬FullBad L) (bound : Frozen l root L cutoff extra)
    (small : extra.card ≤ H) (log : L = (pre ++ [(request c,a)]) ++ tail)
    {p : Future.Plan} (ne : pre ≠ [])
    (issued : p.issue pre (request c) =
      (Draw.priced l H ((matchedSites l (L.take cutoff) root x cs P).image Fin.val ∪ extra)).run)
    (live : (Future.book p L).failed = false) :
    Draw.agreement l + 21 ≤ (matchedSites l (L.take cutoff) root x cs P).card := by
  obtain ⟨ps,u,draw,_,ev,_⟩ := auth
  have found := sampled x P consistent ev early finalEq
  have covered : ∀ i ∈ ps, i ∈ (matchedSites l (L.take cutoff) root x cs P).image Fin.val ∪ extra := by
    intro i hi
    by_cases ex : i ∈ extra
    · exact mem_union_right _ ex
    let j : Fin (sites l) := ⟨i,ev.bound i hi⟩
    obtain ⟨row,op,eq⟩ := found j hi
    obtain ⟨stable,clear⟩ := bound.2 j ex
    exact mem_union_left _ (mem_image.mpr ⟨j,mem_filter.mpr
      ⟨mem_univ _,row,clear.row (op.freeze bound.1 stable),eq⟩,rfl⟩)
  rw [log] at clean draw live
  exact Draw.quota small clean draw covered ne issued live
end
end Trial.Entry.Opening.Trace.Auth
end
section
namespace Trial.Entry.Opening.Trace.Auth
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Packed674 Machine Packed674.Layer Packed674.Wire
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {l : Layer} {L : Log} {root : Digest} {cs : Pairs} {poly : Array FE2}
    {x : Fin (sites l) → Word} {P : E2[X]} {c t : Cursor} {out : Nat × Array Packed674.Sample}
theorem Openings.paid (auth : Openings L l root cs poly c out t) :
    ∃ a pre tail, L = (pre ++ [(request c,a)]) ++ tail ∧ Wire.ticket a < Opening.ticket l := by
  obtain ⟨_,_,draw,_⟩ := auth
  unfold trialDraw at draw
  split at draw
  · obtain ⟨a,mem,h⟩ := Layer.query_inv draw
    dsimp only at h
    split at h
    · rename_i paid
      obtain ⟨pre,tail,eq⟩ := List.append_of_mem mem
      rw [← List.singleton_append,← List.append_assoc] at eq
      exact ⟨a,pre,tail,eq,paid⟩
    · cases h
  · cases draw
structure Bound (l : Layer) (L : Log) (root : Digest) (cs : Pairs)
    (x : Fin (sites l) → Word) (P : E2[X]) (cutoff : Nat) (c : Cursor) : Prop where
  clean : ¬FullBad L
  consistent : ∀ j : Fin (sites l), ∀ z, (l.point j.val).runLog L = some z → z = (x j).toNat
  posted : ∀ a pre tail, L = (pre ++ [(request c,a)]) ++ tail → Wire.ticket a < Opening.ticket l →
    ∃ H extra, ∃ p : Future.Plan, Frozen l root L cutoff extra ∧ extra.card ≤ H ∧ pre ≠ [] ∧
      p.issue pre (request c) =
        (Draw.priced l H ((matchedSites l (L.take cutoff) root x cs P).image Fin.val ∪ extra)).run ∧
      (Future.book p L).failed = false
theorem Bound.enough {cutoff : Nat} (h : Bound l L root cs x P cutoff c)
    (auth : Openings L l root cs poly c out t)
    (early : l ≠ .last → ∀ s ∈ out.2.toList, s.target.toE2 = P.eval s.z.toE2)
    (finalEq : l = .last → ∀ z, (eval132 z poly).toE2 = P.eval (Quad.C z.toBF64)) :
    Draw.agreement l + 21 ≤ (matchedSites l (L.take cutoff) root x cs P).card := by
  obtain ⟨a,pre,tail,log,paid⟩ := auth.paid
  obtain ⟨_,_,_,frozen,small,ne,issued,live⟩ := h.posted a pre tail log paid
  exact coverage auth h.consistent early finalEq h.clean frozen small log ne issued live
end
end Trial.Entry.Opening.Trace.Auth
end
end
section
section ScopeRecoveredLateBad
namespace Trial.Entry.Opening.Trace.Late
open Packed674 RecursionFast Lvm Lvm6.Balanced Finset Layer LeanVM.Parameters Lvm.Bip Multiproof.TruncatedMerkle
open scoped Classical NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5000
def paidLimit (l : Layer) := ticket l
def paid (l : Layer) (d : Digest) := Wire.ticket d < (paidLimit l)
theorem paid_card (l : Layer) : (satisfying (paid l)).card ≤ 2^192 * (paidLimit l) := by
  let enc : ↥(satisfying (paid l)) → (E2 × Fin (paidLimit l)) × LatePoint.Coordinate := fun d =>
    ((Wire.fieldOf d,⟨Wire.ticket d,(mem_satisfying (paid l) d.val).mp d.property⟩),LatePoint.lanes d 3)
  have he : Function.Injective enc := by
    intro a b h
    apply Subtype.ext
    exact Wire.fields_inj (congrArg (fun p => p.1.1) h)
      (congrArg (fun p => p.1.2.val) h) (congrArg Prod.snd h)
  have h := Fintype.card_le_of_injective enc he
  simp only [Fintype.card_coe,Fintype.card_prod,LatePoint.Coordinate,Fintype.card_fin,card_E2] at h
  exact h.trans (by cases l <;> decide)
def passing (l : Layer) := 33*2^51*(paidLimit l) + 4440
abbrev Active := Log → ByteArray → Prop
def always : Active := fun _ _ => True
def counter (test : Active) (h : Digest → Prop) (n : Nat) (L : Log) :=
  boundedCount test (fun _ _ => h) n L
variable {α : Type}
theorem tail (G : OProg α) (test : Active) (h : Digest → Prop) (n a : Nat)
    (step : 33*n*(satisfying h).card ≤ 32*a*2^256) :
    prob (fun _ L => a+4440 < counter test h n L) G [] ≤ (2 : ℝ≥0)⁻¹ ^ 185 := by
  refine prob_boundedCount_gt_le test (fun _ _ => h) n a _ ((satisfying h).card / (2 : ℝ≥0)^256)
    (fun _ _ _ => le_rfl) ?_ le_rfl G
  rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
  exact_mod_cast step
theorem paid_tail (l : Layer) (G : OProg α) :
    prob (fun _ L => passing l < counter always (paid l) logCap L) G [] ≤ (2 : ℝ≥0)⁻¹ ^ 185 := by
  apply tail
  exact (Nat.mul_le_mul_left _ (paid_card l)).trans (by cases l <;> decide +kernel)
def layers : Finset Layer := {.first,.middle,.last}
theorem layer_mem (l : Layer) : l ∈ layers := by cases l <;> decide
def Bad (L : Log) := ∃ l ∈ layers, passing l < counter always (paid l) logCap L
theorem not_bad_nil : ¬Bad [] := by
  rintro ⟨l,_,h⟩
  simp [counter,boundedCount_nil] at h
theorem bad_mono {L R : Log} (h : Bad L) : Bad (L ++ R) := by
  obtain ⟨l,hl,h⟩ := h
  exact ⟨l,hl,h.trans_le (boundedCount_mono _ _ _)⟩
theorem prob_bad_le (G : OProg α) :
    prob (fun _ L => Bad L) G [] ≤ (2 : ℝ≥0)⁻¹ ^ 150 := by
  unfold Bad
  refine (prob_exists_le layers _ G []).trans ?_
  apply (sum_le_sum (fun l _ => paid_tail l G)).trans
  rw [sum_const,nsmul_eq_mul,show layers.card = 3 by decide,← NNReal.coe_le_coe]
  push_cast
  norm_num
end
end Trial.Entry.Opening.Trace.Late
end ScopeRecoveredLateBad
section ScopeRecoveredLatePrice
namespace Trial.Entry.Opening.Trace.Late
open Packed674 RecursionFast Finset Layer Lvm.Bip Multiproof.TruncatedMerkle
open scoped Classical NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 5000
def band (l : Layer) :=
  (range (2*(sites l))).filter fun i => 0 < i ∧ i.log2 ≤ (depth l) ∧ width l i < 31
theorem band_mem {l : Layer} {i : Nat} (hi : 0 < i) (top : i < 2*(sites l)) (short : width l i < 31) :
    i ∈ band l := by
  refine mem_filter.mpr ⟨mem_range.mpr top,hi,?_,short⟩
  have p := ((Nat.log2_eq_iff hi.ne').mp rfl).1
  by_contra! h
  have hn := Nat.pow_le_pow_right (by decide : 0 < 2) (show (depth l)+1 ≤ i.log2 by omega)
  have hc : 2*(sites l) ≤ 2^((depth l)+1) := by cases l <;> decide
  omega
def load (l : Layer) (_ : Nat) := passing l
theorem width_ok (l : Layer) (i : Nat) :
    (4 ≤ width l i ∧ width l i < 23) ∨ width l i = 31 ∨ width l i = 32 := by
  have limits (t : Layer) : ∀ r : Fin (depth t),
      let bits := ((Recovered.grades true)[t.idx]!)[r.val]!
      229 ≤ bits ∧ bits ≤ 248 := by cases t <;> decide +kernel
  unfold width
  split
  · exact .inr (.inr rfl)
  next h =>
    have hr : depth l - i.log2 < depth l := by
      have hd : 0 < depth l := by cases l <;> decide
      omega
    have hc := limits l ⟨_,hr⟩
    dsimp only at hc ⊢
    split
    · exact .inr (.inl rfl)
    · exact .inl (by omega)
theorem load_price {l : Layer} {i : Nat} (_hi : i ∈ band l) :
    load l i.log2 * 2^139 ≤ 295 * 2^(mchgBitWidth (width l i)) := by
  let floor : Layer → Nat := fun t => if t = .first then 229 else 232
  have hw : floor l ≤ mchgBitWidth (width l i) := by
    have bounds (t : Layer) : ∀ r : Fin (depth t),
        let bits := ((Recovered.grades true)[t.idx]!)[r.val]!
        floor t ≤ mchgBitWidth (if bits = 248 then 31 else bits - 225) := by
      cases t <;> decide +kernel
    unfold width
    split
    · cases l <;> decide
    next h =>
      have hr : depth l - i.log2 < depth l := by
        have hd : 0 < depth l := by cases l <;> decide
        omega
      exact bounds l ⟨_,hr⟩
  have h : passing l * 2^139 ≤ 295 * 2^(floor l) := by cases l <;> decide +kernel
  exact h.trans (Nat.mul_le_mul_left 295 (Nat.pow_le_pow_right (by decide) hw))
theorem fiber_price {l : Layer} {i : Nat} (hi : i ∈ band l)
    (s : Finset Digest) (bound : s.card ≤ load l i.log2) :
    (satisfying fun a => trimMchg (width l i) a ∈ s).card * 2^139 ≤ 295 * 2^256 := by
  obtain ⟨hw,_,hiw⟩ := BitGrade.limits (width_ok l i)
  have h := card_filter_mem_le (trimMchg (width l i)) s _ (card_trimMchg_any_fiber hw)
  have he : mchgBitWidth (width l i) + mchgDropBits (width l i) = 256 := by
    unfold mchgDropBits
    omega
  apply (Nat.mul_le_mul_right _ (h.trans (Nat.mul_le_mul_right _ bound))).trans
  rw [Nat.mul_right_comm]
  apply (Nat.mul_le_mul_right _ (load_price hi)).trans
  rw [Nat.mul_assoc,←pow_add,he]
theorem fiber_rate {l : Layer} {i : Nat} (hi : i ∈ band l)
    (s : Finset Digest) (bound : s.card ≤ load l i.log2) :
    ((satisfying fun a => trimMchg (width l i) a ∈ s).card : ℝ≥0) ≤
      (295 * (2 : ℝ≥0)⁻¹ ^ 139) * 2^256 := by
  rw [inv_pow,←div_eq_mul_inv,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  exact_mod_cast fiber_price hi s bound
end
end Trial.Entry.Opening.Trace.Late
end ScopeRecoveredLatePrice
end
section
namespace Trial.Entry.Opening.Trace.Late
open Packed674 RecursionFast Lvm.Bip Lvm.FS Finset Machine Machine.Chain
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000
abbrev Target := Log → Nat → Nat → Option Digest
def indices (test : Active) (h : Digest → Prop) (n : Nat) (L : Log) : Finset Nat :=
  (range L.length).filter fun t =>
    match L[t]? with
    | some (q,a) => test (L.take t) q ∧ activeCount test (L.take t) < n ∧ h a
    | none => false
variable {L : Log} {i n : Nat} {test : Active} {h : Digest → Prop}
theorem mem_indices (hi : i < L.length) :
    i ∈ indices test h n L ↔ test (L.take i) L[i].1 ∧ activeCount test (L.take i) < n ∧ h L[i].2 := by
  simp [indices,hi]
theorem active_mono (test : Active) (L R : Log) :
    activeCount test L ≤ activeCount test (L ++ R) := by
  induction R using List.reverseRecOn with
  | nil => simp
  | append_singleton R e ih => rw [←List.append_assoc,activeCount_snoc]; omega
theorem active_lt (hi : i < L.length) (ht : test (L.take i) L[i].1) :
    activeCount test (L.take i) < activeCount test L := by
  have hm := active_mono test (L.take i ++ [L[i]]) (L.drop (i+1))
  rw [←List.take_succ_eq_append_getElem hi,List.take_append_drop] at hm
  rw [List.take_succ_eq_append_getElem hi,← Prod.eta (p := L[i]),activeCount_snoc,ite_eq_left ht] at hm
  exact hm
theorem ordinary_mem (cap : L.length ≤ logCap) (hi : i < L.length) (ha : h L[i].2) :
    i ∈ indices always h logCap L := by
  refine (mem_indices hi).mpr ⟨trivial,?_,ha⟩
  apply lt_of_lt_of_le (active_lt hi (show always (L.take i) L[i].1 from trivial))
  exact (card_filter_le _ _).trans ((card_range _).le.trans cap)
def charges (l : Layer) (L : Log) := indices always (paid l) logCap L
def pool (l : Layer) (target : Target) (L : Log) (i : Nat) : Finset Digest :=
  if Bad L then ∅ else
    (charges l L).biUnion fun j => (target L i j).toFinset
variable {l : Layer} {target : Target}
theorem charge_bound (safe : ¬Bad L) (l : Layer) :
    (charges l L).card ≤ passing l :=
  le_of_not_gt fun h => safe ⟨l,layer_mem l,h⟩
theorem pool_bound (target : Target) (_hi : i ∈ band l) :
    (pool l target L i).card ≤ load l i.log2 := by
  unfold pool
  split
  next => simp
  next safe =>
    refine card_biUnion_le.trans (le_trans ?_ (charge_bound safe l))
    have one (j : Nat) : (target L i j).toFinset.card ≤ 1 := by
      cases target L i j <;> simp
    simpa using sum_le_sum (s := charges l L) (fun j _ => one j)
open Lvm.Bip Multiproof.TruncatedMerkle
open scoped NNReal
theorem posted {j : Nat} {d : Digest} (safe : ¬Bad L) (cap : L.length ≤ logCap)
    (hj : j < L.length) (paidAt : paid l L[j].2)
    (atNode : target L i j = some d) : d ∈ pool l target L i := by
  rw [pool,ite_eq_right safe]
  exact mem_biUnion.mpr ⟨j,ordinary_mem cap hj paidAt,by simp [atNode]⟩
theorem pool_rate (target : Target) (hi : i ∈ band l) :
    ((satisfying fun a => trimMchg (width l i) a ∈ pool l target L i).card : ℝ≥0) ≤
      (295 * (2 : ℝ≥0)⁻¹ ^ 139) * 2^256 :=
  fiber_rate hi _ (pool_bound target hi)
end
end Trial.Entry.Opening.Trace.Late
end
section
section ScopePackedRagged
namespace Packed674.Opening76Bank
open RecursionFast Lvm.Bip Lvm6.Params17BS Lvm6.Whir
open Lvm.FS (Bytes qb toQ dg win FullBad fullBadCount not_fullBad_nil not_fullBad_of_append
  full_bad_step_frac chalOf chalOf_sum)
open Multiproof.TruncatedMerkle (trimDigest trimDigest_idempotent satisfying mem_satisfying
  card_fiber_le card_trim_fiber card_filter_mem_le trimFiberCap)
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8000
set_option exponentiation.threshold 10000
attribute [local irreducible] Finset.univ
abbrev IsMerkleSize (n : Nat) : Prop := n = 69 ∨ n = 229 ∨ n = 261
namespace Grade
def code (t r : Nat) : Nat :=
  if t < 3 ∧ r < 16 then
    let bits := ((Recovered.grades true)[t]!)[r]!
    if bits = 248 then 31 else bits - 225
  else 31
theorem range (t r : Nat) :
    (4 ≤ code t r ∧ code t r < 23) ∨ code t r = 31 := by
  by_cases h : t < 3 ∧ r < 16
  · have all : ∀ i : Fin 3, ∀ j : Fin 16,
        (4 ≤ code i j ∧ code i j < 23) ∨ code i j = 31 := by decide +kernel
    exact all ⟨t,h.1⟩ ⟨r,h.2⟩
  · simp [code,h]
theorem top (t r : Nat) (h : code t r = 31) : code t (r+1) = 31 := by
  by_cases inTable : t < 3 ∧ r < 16
  · have all : ∀ i : Fin 3, ∀ j : Fin 16, code i j = 31 → code i (j.val+1) = 31 := by decide +kernel
    exact all ⟨t,inTable.1⟩ ⟨r,inTable.2⟩ h
  · rw [code,ite_eq_right (by omega)]
end Grade
def height (t : Nat) := if t = 0 then 25 else if t = 1 then 24 else 22
def bytes (t d : Nat) :=
  if d = 0 then 32 else Grade.code t (height t - d)
theorem bytes_ok (t d : Nat) :
    (4 ≤ bytes t d ∧ bytes t d < 23) ∨ bytes t d = 31 ∨ bytes t d = 32 := by
  unfold bytes
  split
  · exact .inr (.inr rfl)
  · exact (Grade.range _ _).imp_right Or.inl
def classify (q : ByteArray) : Option (Bool × Nat × Nat × Nat × Nat) := do
  guard (IsMerkleSize q.size)
  let (_,n) ← mchgHdr5Parts q
  let t := n / 2^29
  let i := n % 2^29
  let d := i.log2
  guard (t < 3 ∧ 1 ≤ i ∧ d ≤ height t ∧ i - 2^d < 2^d)
  return (decide (q.size = 69),t,d,i - 2^d,bytes t d)
theorem classify_bounds {q : ByteArray} {isInt : Bool} {tree d j bw : ℕ}
    (h : classify q = some (isInt, tree, d, j, bw)) :
    tree < 3 ∧ d ≤ height tree ∧ j < 2 ^ d ∧ bw = bytes tree d ∧
      (IsMerkleSize q.size) := by
  simp only [classify,guard,bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at h
  split_ifs at h <;> simp_all [Prod.mk.injEq]
  grind
theorem parent_top : ∀ tree d, tree < 3 → 1 ≤ d → d ≤ height tree →
    bytes tree d = mchgTopBytes → mchgTopBytes ≤ bytes tree (d - 1) := by
  intro t d ht hd hi eq
  change bytes t d = 31 at eq
  change 31 ≤ bytes t (d-1)
  rw [bytes,ite_eq_right (by omega)] at eq
  rw [bytes]
  split
  · decide
  · rw [show height t - (d-1) = height t - d + 1 by omega,Grade.top _ _ eq]
end Packed674.Opening76Bank
end ScopePackedRagged
section ScopePackedRaggedTop
namespace Packed674.Opening76Bank
open RecursionFast Lvm.Bip Lvm6.Params17BS Lvm6.Whir
open Lvm.FS (Bytes qb toQ dg win FullBad fullBadCount not_fullBad_nil not_fullBad_of_append
  full_bad_step_frac chalOf chalOf_sum)
open Multiproof.TruncatedMerkle (trimDigest trimDigest_idempotent satisfying mem_satisfying
  card_fiber_le card_trim_fiber card_filter_mem_le trimFiberCap)
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8000
set_option exponentiation.threshold 10000
attribute [local irreducible] Finset.univ
open Classical in
noncomputable def ragExposedMchg (L : Log) (tree d j : ℕ) : Finset Digest :=
  let bw := bytes tree d
  ((L.filter fun e => match classify e.1 with
      | some (_, t, d', j', _) => decide (t = tree ∧ d' = d ∧ j' = j)
      | none => false).map fun e => trimMchg bw e.2).toFinset ∪
  ((L.filter fun e => match classify e.1 with
      | some (true, t, d', j', _) => decide (t = tree ∧ d' = d - 1 ∧ j' = j / 2)
      | _ => false).map fun e => childMchg bw e.1 (j % 2)).toFinset
def ragIsTopMchg (q : ByteArray) : Bool :=
  match classify q with
  | some (_, _, _, _, bw) => decide (mchgTopBytes ≤ bw)
  | none => false
def ragMTop (L : Log) : ℕ := (L.filter fun e => ragIsTopMchg e.1).length
@[simp] theorem mTop_nil : ragMTop [] = 0 := rfl
theorem ragMTop_snoc (L : Log) (q : ByteArray) (a : Digest) :
    ragMTop (L ++ [(q, a)]) = ragMTop L + if ragIsTopMchg q = true then 1 else 0 := by
  unfold ragMTop; rw [List.filter_append, List.length_append]
  cases h : ragIsTopMchg q <;> simp [h]
theorem ragMTop_le_length (L : Log) : ragMTop L ≤ L.length := List.length_filter_le _ _
def ragIsMchgHitAt (Lprev : Log) (tree d : ℕ) (q : ByteArray) (a : Digest) : Prop :=
  ∃ isInt j, classify q = some (isInt, tree, d, j, bytes tree d) ∧
    trimMchg (bytes tree d) a ∈ ragExposedMchg Lprev tree d j
def ragBadTop28 (L : Log) : Prop :=
  ∃ t : ℕ, ∃ (ht : t < L.length), ∃ tree d,
    1 ≤ d ∧ bytes tree d = mchgTopBytes ∧ ragIsMchgHitAt (L.take t) tree d L[t].1 L[t].2
theorem ragNot_badTop28_nil : ¬ ragBadTop28 [] := by
  rintro ⟨_, ht, _⟩; simp at ht
theorem ragNot_badTop28_of_append {L suffix : Log} (h : ¬ ragBadTop28 (L ++ suffix)) : ¬ ragBadTop28 L := by
  rintro ⟨t, ht, tree, d, hd1, h28, hhit⟩
  apply h
  refine ⟨t, by simp; omega, tree, d, hd1, h28, ?_⟩
  rwa [List.take_append_of_le_length (by omega), List.getElem_append_left ht]
theorem ragBadTop28_snoc_iff {L : Log} {q : ByteArray} {a : Digest} :
    ragBadTop28 (L ++ [(q, a)]) ↔
      ragBadTop28 L ∨ ∃ tree d, 1 ≤ d ∧ bytes tree d = mchgTopBytes ∧ ragIsMchgHitAt L tree d q a := by
  constructor
  · rintro ⟨t, ht, tree, d, hd1, h28, hhit⟩
    have hlen : (L ++ [(q, a)]).length = L.length + 1 := by simp
    by_cases hlt : t < L.length
    · left
      rw [List.take_append_of_le_length (by omega), List.getElem_append_left hlt] at hhit
      exact ⟨t, hlt, tree, d, hd1, h28, hhit⟩
    · right
      have htL : t = L.length := by omega
      subst t
      rw [List.take_left, List.getElem_concat_length rfl] at hhit
      exact ⟨tree, d, hd1, h28, hhit⟩
  · rintro (⟨t, ht, tree, d, hd1, h28, hhit⟩ | ⟨tree, d, hd1, h28, hhit⟩)
    · refine ⟨t, by simp; omega, tree, d, hd1, h28, ?_⟩
      rwa [List.take_append_of_le_length (by omega), List.getElem_append_left ht]
    · refine ⟨L.length, by simp, tree, d, hd1, h28, ?_⟩
      rwa [List.take_left, List.getElem_concat_length rfl]
theorem ragCountP_disjoint_add {α : Type} (p q r : α → Bool)
    (hp : ∀ x, p x = true → r x = true)
    (hq : ∀ x, q x = true → r x = true)
    (hdisj : ∀ x, p x = true → q x = false) :
    ∀ l : List α, (l.filter p).length + (l.filter q).length ≤ (l.filter r).length
  | [] => Nat.le_refl 0
  | x :: xs => by
    have ih := ragCountP_disjoint_add p q r hp hq hdisj xs
    cases hpx : p x
    · cases hqx : q x
      · simp only [List.filter_cons, hpx, hqx, Bool.false_eq_true, ↓reduceIte]
        cases r x <;> simp <;> omega
      · have hrx := hq x hqx
        simp only [List.filter_cons, hpx, hqx, hrx, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        omega
    · have hqx := hdisj x hpx
      have hrx := hp x hpx
      simp only [List.filter_cons, hpx, hqx, hrx, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      omega
open Classical in
theorem ragCard_exposedMchg_le_mTop {L : Log} {tree d j : ℕ}
    (ht : tree < 3) (hd1 : 1 ≤ d) (hd2 : d ≤ height tree) (h28 : bytes tree d = mchgTopBytes) :
    (ragExposedMchg L tree d j).card ≤ ragMTop L := by
  unfold ragExposedMchg ragMTop
  refine (Finset.card_union_le _ _).trans ?_
  refine (Nat.add_le_add ((List.toFinset_card_le _).trans (by rw [List.length_map]))
    ((List.toFinset_card_le _).trans (by rw [List.length_map]))).trans ?_
  refine ragCountP_disjoint_add _ _ _ ?_ ?_ ?_ L
  · intro e he
    cases hm : classify e.1 with
    | none => simp [hm] at he
    | some v =>
      rcases v with ⟨isInt, t, d', j', bw⟩
      simp only [hm, decide_eq_true_eq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      have hb := (classify_bounds hm).2.2.2.1
      unfold ragIsTopMchg; rw [hm, hb, h28]; exact decide_eq_true le_rfl
  · intro e he
    cases hm : classify e.1 with
    | none => simp [hm] at he
    | some v =>
      rcases v with ⟨isInt, t, d', j', bw⟩
      cases isInt
      · simp [hm] at he
      · simp only [hm, decide_eq_true_eq] at he
        obtain ⟨rfl, hd', rfl⟩ := he
        have hb := (classify_bounds hm).2.2.2.1
        have hge : mchgTopBytes ≤ bytes t (d - 1) := parent_top t d ht hd1 hd2 h28
        unfold ragIsTopMchg; rw [hm, hb, hd']; exact decide_eq_true hge
  · intro e he
    cases hm : classify e.1 with
    | none => simp [hm] at he
    | some v =>
      rcases v with ⟨isInt, t, d', j', bw⟩
      simp only [hm, decide_eq_true_eq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      cases isInt <;> simp; omega
open Classical in
theorem ragCard_badTop28_snoc {L : Log} {q : ByteArray} (old : ¬ ragBadTop28 L) :
    (satisfying fun a : Digest => ragBadTop28 (L ++ [(q, a)])).card ≤
      match classify q with
      | some (_, _, d, _, bw) => if bw = mchgTopBytes ∧ 1 ≤ d then ragMTop L * 2 ^ (8 * (32 - mchgTopBytes)) else 0
      | none => 0 := by
  cases hm : classify q with
  | none =>
    refine Nat.le_of_eq (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun a _ hbad => ?_))
    rcases ragBadTop28_snoc_iff.mp hbad with h1 | ⟨tree, d, _, _, isInt, j, hmq, _⟩
    · exact old h1
    · rw [hm] at hmq; cases hmq
  | some v =>
    rcases v with ⟨isInt, tree, d, j, bw⟩
    dsimp only
    by_cases hcond : bw = mchgTopBytes ∧ 1 ≤ d
    · rw [ite_eq_left hcond]
      obtain ⟨rfl, hd1⟩ := hcond
      have hb := classify_bounds hm
      have h28 : bytes tree d = mchgTopBytes := hb.2.2.2.1.symm
      have hge23 : 23 ≤ mchgTopBytes := by unfold mchgTopBytes; split_ifs <;> decide
      have hsub : (satisfying fun a : Digest => ragBadTop28 (L ++ [(q, a)])) ⊆
          satisfying fun a : Digest => trimMchg mchgTopBytes a ∈ ragExposedMchg L tree d j := by
        intro a ha
        rw [mem_satisfying]
        rcases ragBadTop28_snoc_iff.mp ((mem_satisfying _ a).mp ha) with h1 | ⟨t', d', _, _, isInt', j', hmq, hmem⟩
        · exact (old h1).elim
        · rw [hm, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at hmq
          obtain ⟨rfl, rfl, rfl, rfl, hbw⟩ := hmq
          rwa [h28] at hmem
      calc (satisfying fun a : Digest => ragBadTop28 (L ++ [(q, a)])).card
          ≤ (satisfying fun a : Digest => trimMchg mchgTopBytes a ∈ ragExposedMchg L tree d j).card := Finset.card_le_card hsub
        _ ≤ (ragExposedMchg L tree d j).card * 2 ^ (8 * (32 - mchgTopBytes)) :=
            card_filter_mem_le (trimMchg mchgTopBytes) (ragExposedMchg L tree d j) (2 ^ (8 * (32 - mchgTopBytes)))
              (card_trimMchg_fiber hge23)
        _ ≤ ragMTop L * 2 ^ (8 * (32 - mchgTopBytes)) :=
            Nat.mul_le_mul_right _ (ragCard_exposedMchg_le_mTop hb.1 hd1 hb.2.1 h28)
    · rw [ite_eq_right hcond]
      refine Nat.le_of_eq (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun a _ hbad => ?_))
      rcases ragBadTop28_snoc_iff.mp hbad with h1 | ⟨t', d', hd1', h28', isInt', j', hmq, _⟩
      · exact old h1
      · rw [hm, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at hmq
        obtain ⟨_, rfl, rfl, _, hbw⟩ := hmq
        exact hcond ⟨hbw.trans h28', hd1'⟩
end Packed674.Opening76Bank
end ScopePackedRaggedTop
end
section
section ScopePackedRaggedPool
namespace Packed674.Opening76Bank
open RecursionFast Lvm.Bip Lvm6.Params17BS Lvm6.Whir
open Lvm.FS (Bytes qb toQ dg win FullBad fullBadCount not_fullBad_nil not_fullBad_of_append
  full_bad_step_frac chalOf chalOf_sum)
open Multiproof.TruncatedMerkle (trimDigest trimDigest_idempotent satisfying mem_satisfying
  card_fiber_le card_trim_fiber card_filter_mem_le trimFiberCap)
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8000
set_option exponentiation.threshold 10000
attribute [local irreducible] Finset.univ
def ragIsMchgHitAtNode (L : Log) (tree d j : ℕ) (q : ByteArray) (a : Digest) : Prop :=
  ∃ isInt, classify q = some (isInt, tree, d, j, bytes tree d) ∧
    trimMchg (bytes tree d) a ∈ ragExposedMchg L tree d j
open Classical in
noncomputable def ragMchgHitNodes (tree d : ℕ) (L : Log) : Finset ℕ :=
  (Finset.range (2 ^ d)).filter fun j =>
    ∃ t < L.length, match L[t]? with
      | some (q, a) => ragIsMchgHitAtNode (L.take t) tree d j q a
      | none => False
open Classical in
noncomputable def ragMchgNodeHits (tree d : ℕ) (L : Log) : ℕ := (ragMchgHitNodes tree d L).card
theorem ragMchgHitNodes_nil (tree d : ℕ) : ragMchgHitNodes tree d [] = ∅ := by
  simp [ragMchgHitNodes]
theorem ragMchgNodeHits_nil (tree d : ℕ) : ragMchgNodeHits tree d [] = 0 := by
  simp [ragMchgNodeHits, ragMchgHitNodes_nil]
open Classical in
theorem ragMchgHitNodes_snoc_hit {tree d j : ℕ} {L : Log} {q : ByteArray} {a : Digest}
    (hj : j < 2 ^ d) (hhit : ragIsMchgHitAtNode L tree d j q a) :
    ragMchgHitNodes tree d (L ++ [(q, a)]) = insert j (ragMchgHitNodes tree d L) := by
  ext j'
  simp only [ragMchgHitNodes, Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
    List.length_append, List.length_singleton]
  constructor
  · rintro ⟨hj', t, ht, hm⟩
    by_cases htl : t < L.length
    · right
      rw [List.getElem?_append_left htl, List.take_append_of_le_length (by omega)] at hm
      exact ⟨hj', t, htl, hm⟩
    · have hteq : t = L.length := by omega
      subst hteq
      rw [List.getElem?_concat_length, List.take_left] at hm
      obtain ⟨_, hmq1, _⟩ := hhit
      obtain ⟨_, hmq2, _⟩ := hm
      rw [hmq1, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at hmq2
      left; exact hmq2.2.2.2.1.symm
  · rintro (rfl | ⟨hj', t, htl, hm⟩)
    · refine ⟨hj, L.length, by omega, ?_⟩
      rw [List.getElem?_concat_length, List.take_left]
      exact hhit
    · refine ⟨hj', t, by omega, ?_⟩
      rw [List.getElem?_append_left htl, List.take_append_of_le_length (by omega)]
      exact hm
open Classical in
theorem ragMchgHitNodes_snoc_nohit {tree d : ℕ} {L : Log} {q : ByteArray} {a : Digest}
    (hno : ∀ j, ¬ ragIsMchgHitAtNode L tree d j q a) :
    ragMchgHitNodes tree d (L ++ [(q, a)]) = ragMchgHitNodes tree d L := by
  ext j'
  simp only [ragMchgHitNodes, Finset.mem_filter, Finset.mem_range, List.length_append, List.length_singleton]
  constructor
  · rintro ⟨hj', t, ht, hm⟩
    by_cases htl : t < L.length
    · rw [List.getElem?_append_left htl, List.take_append_of_le_length (by omega)] at hm
      exact ⟨hj', t, htl, hm⟩
    · have hteq : t = L.length := by omega
      subst hteq
      rw [List.getElem?_concat_length, List.take_left] at hm
      exact (hno j' hm).elim
  · rintro ⟨hj', t, htl, hm⟩
    refine ⟨hj', t, by omega, ?_⟩
    rw [List.getElem?_append_left htl, List.take_append_of_le_length (by omega)]
    exact hm
open Classical in
theorem ragMchgHitNodes_subset_append (tree d : ℕ) {L suffix : Log} :
    ragMchgHitNodes tree d L ⊆ ragMchgHitNodes tree d (L ++ suffix) := by
  intro j hj
  simp only [ragMchgHitNodes, Finset.mem_filter, Finset.mem_range] at hj ⊢
  obtain ⟨hj2, t, htl, hm⟩ := hj
  refine ⟨hj2, t, by simp; omega, ?_⟩
  rw [List.getElem?_append_left htl, List.take_append_of_le_length (by omega)]
  exact hm
def ragMchgNodePool (tree d j : ℕ) (L : Log) : ℕ :=
  (L.filter fun e => match classify e.1 with
    | some (_, t, d', j', _) => decide (t = tree ∧ d' = d ∧ j' = j)
    | none => false).length +
  (L.filter fun e => match classify e.1 with
    | some (true, t, d', j', _) => decide (t = tree ∧ d' = d - 1 ∧ j' = j / 2)
    | _ => false).length
open Classical in
theorem ragCard_exposedMchg_le_nodePool {L : Log} {tree d j : ℕ} :
    (ragExposedMchg L tree d j).card ≤ ragMchgNodePool tree d j L := by
  unfold ragExposedMchg ragMchgNodePool
  refine (Finset.card_union_le _ _).trans ?_
  refine Nat.add_le_add ?_ ?_
  · refine (List.toFinset_card_le _).trans ?_; rw [List.length_map] <;> exact le_rfl
  · refine (List.toFinset_card_le _).trans ?_; rw [List.length_map] <;> exact le_rfl
def ragMchgTruncDepths : List (ℕ × ℕ) :=
  (List.range 3).flatMap fun tree =>
    ((List.range (height tree)).map fun k => (tree, k + 1)).filter fun p =>
      decide (bytes p.1 p.2 < mchgTopBytes)
theorem ragMem_mchgTruncDepths {tree d : ℕ} (ht : tree < 3) (hd1 : 1 ≤ d) (hd2 : d ≤ height tree)
    (hlt : bytes tree d < mchgTopBytes) : (tree, d) ∈ ragMchgTruncDepths := by
  unfold ragMchgTruncDepths
  rw [List.mem_flatMap]
  refine ⟨tree, List.mem_range.mpr ht, ?_⟩
  rw [List.mem_filter]
  refine ⟨List.mem_map.mpr ⟨d - 1, List.mem_range.mpr (by omega), Prod.ext rfl (Nat.sub_add_cancel hd1)⟩,
    decide_eq_true hlt⟩
end Packed674.Opening76Bank
end ScopePackedRaggedPool
end
section
section ScopePackedMeanBank
namespace Packed674.Opening76Bank
open RecursionFast Lvm.Bip Lvm6.Params17BS Lvm6.Whir
open Lvm.FS (Bytes qb toQ dg win FullBad fullBadCount not_fullBad_nil not_fullBad_of_append
  full_bad_step_frac chalOf chalOf_sum)
open Multiproof.TruncatedMerkle (trimDigest trimDigest_idempotent satisfying mem_satisfying
  card_fiber_le card_trim_fiber card_filter_mem_le trimFiberCap)
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8000
set_option exponentiation.threshold 10000
attribute [local irreducible] Finset.univ
def baseAllow (t : ℕ) : ℕ := if t = 0 then 119020 else if t = 1 then 9720 else 1042
def drawsOf (t : ℕ) : ℕ := if t = 0 then 14 else if t = 1 then 11 else 9
theorem baseAllow_pos (t : ℕ) : 0 < baseAllow t := by
  unfold baseAllow; split_ifs <;> decide
noncomputable def εDraw : ℝ≥0 := 1895 * (2 : ℝ≥0)⁻¹ ^ 139
noncomputable def bankMult (t H : ℕ) : ℝ≥0 :=
  (((baseAllow t + H : ℕ) : ℝ≥0) / (baseAllow t : ℝ≥0)) ^ drawsOf t
theorem bankMult_zero (t : ℕ) : bankMult t 0 = 1 := by
  unfold bankMult
  have hp : (baseAllow t : ℝ≥0) ≠ 0 := by exact_mod_cast (baseAllow_pos t).ne'
  simp [hp]
theorem one_le_bankMult (t H : ℕ) : 1 ≤ bankMult t H := by
  unfold bankMult
  have hp : (0 : ℝ≥0) < (baseAllow t : ℝ≥0) := by exact_mod_cast baseAllow_pos t
  refine one_le_pow₀ ((one_le_div hp).mpr ?_)
  exact_mod_cast Nat.le_add_right (baseAllow t) H
theorem bankMult_mono (t : ℕ) {H₁ H₂ : ℕ} (h : H₁ ≤ H₂) : bankMult t H₁ ≤ bankMult t H₂ := by
  unfold bankMult
  gcongr
theorem bankMult_add_le (t H w : ℕ) :
    bankMult t (H + w) ≤ bankMult t H * (1 + (bankMult t w - 1)) := by
  rw [add_tsub_cancel_of_le (one_le_bankMult t w)]
  unfold bankMult
  rw [← mul_pow]
  refine pow_le_pow_left' ?_ _
  have hp : (0 : ℝ≥0) < (baseAllow t : ℝ≥0) := by exact_mod_cast baseAllow_pos t
  rw [div_mul_div_comm, div_le_div_iff₀ hp (mul_pos hp hp)]
  have hnat : (baseAllow t + (H + w)) * (baseAllow t * baseAllow t) ≤
      (baseAllow t + H) * (baseAllow t + w) * baseAllow t := by
    calc (baseAllow t + (H + w)) * (baseAllow t * baseAllow t)
        = baseAllow t ^ 3 + baseAllow t ^ 2 * H + baseAllow t ^ 2 * w := by ring
      _ ≤ baseAllow t ^ 3 + baseAllow t ^ 2 * H + baseAllow t ^ 2 * w + baseAllow t * H * w :=
          Nat.le_add_right _ _
      _ = (baseAllow t + H) * (baseAllow t + w) * baseAllow t := by ring
  exact_mod_cast hnat
open Classical in
noncomputable def truncHitWeight (t : ℕ) (L : Log) : ℕ :=
  ∑ k ∈ (Finset.range (height t)).filter (fun k => bytes t (k + 1) < 31),
    ragMchgNodeHits t (k + 1) L * 2 ^ (height t - (k + 1))
open Classical in
noncomputable def treeExcess (t : ℕ) (L : Log) : ℝ≥0 :=
  εDraw * (bankMult t (truncHitWeight t L) - 1)
open Classical in
noncomputable def logExcess (L : Log) : ℝ≥0 :=
  ∑ t ∈ Finset.range 3, treeExcess t L
open Classical in
noncomputable def bankMchg (L : Log) : ℝ≥0 :=
  ((logCap - L.length : ℕ) : ℝ≥0) * logExcess L
theorem truncHitWeight_nil (t : ℕ) : truncHitWeight t [] = 0 := by
  simp [truncHitWeight, ragMchgNodeHits_nil]
theorem logExcess_nil : logExcess [] = 0 := by
  simp [logExcess, treeExcess, truncHitWeight_nil, bankMult_zero]
theorem bankMchg_nil : bankMchg [] = 0 := by
  simp [bankMchg, logExcess_nil]
theorem treeExcess_le_logExcess {t : ℕ} (ht : t < 3) (L : Log) :
    treeExcess t L ≤ logExcess L :=
  Finset.single_le_sum (f := fun x => treeExcess x L) (fun _ _ => zero_le) (Finset.mem_range.mpr ht)
theorem truncHitWeight_single (t : ℕ) (q : ByteArray) (a : Digest) :
    truncHitWeight t [(q, a)] = 0 := by
  have hno : ∀ k, ragMchgHitNodes t (k + 1) [(q, a)] = ∅ := fun k => by
    have h0 : ∀ j, ¬ ragIsMchgHitAtNode [] t (k + 1) j q a := by
      rintro j ⟨_, _, hmem⟩
      simp [ragExposedMchg] at hmem
    simpa [List.nil_append, ragMchgHitNodes_nil] using
      (ragMchgHitNodes_snoc_nohit (L := []) (q := q) (a := a) h0)
  unfold truncHitWeight ragMchgNodeHits
  simp [hno]
theorem bankMchg_single (q : ByteArray) (a : Digest) : bankMchg [(q, a)] = 0 := by
  simp [bankMchg, logExcess, treeExcess, truncHitWeight_single, bankMult_zero]
theorem truncHitWeight_snoc_unchanged {t : ℕ} {L : Log} {q : ByteArray} (a : Digest)
    (hno : ∀ isInt d j bw, classify q = some (isInt, t, d, j, bw) → ¬ (1 ≤ d ∧ d ≤ height t ∧ bytes t d < 31)) :
    truncHitWeight t (L ++ [(q, a)]) = truncHitWeight t L := by
  unfold truncHitWeight
  refine Finset.sum_congr rfl fun k hk => ?_
  obtain ⟨hk_lt, hk_bw⟩ := Finset.mem_filter.mp hk
  have hk_r := Finset.mem_range.mp hk_lt
  have h0 : ∀ j, ¬ ragIsMchgHitAtNode L t (k + 1) j q a := by
    rintro j ⟨isInt, hmq, _⟩
    exact hno isInt (k + 1) j (bytes t (k + 1)) hmq ⟨by omega, by omega, hk_bw⟩
  unfold ragMchgNodeHits
  rw [ragMchgHitNodes_snoc_nohit h0]
theorem logExcess_snoc_of_none {L : Log} {q : ByteArray} (hm : classify q = none) (a : Digest) :
    logExcess (L ++ [(q, a)]) = logExcess L := by
  unfold logExcess treeExcess
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [truncHitWeight_snoc_unchanged a (fun _ _ _ _ h => by rw [hm] at h; cases h)]
theorem bankMchg_snoc_release {L : Log} {q : ByteArray} (hl : L.length < logCap)
    (hm : classify q = none) (a : Digest) :
    bankMchg (L ++ [(q, a)]) + logExcess L = bankMchg L := by
  unfold bankMchg
  rw [List.length_append, List.length_singleton, logExcess_snoc_of_none hm]
  have hsub : logCap - L.length = (logCap - (L.length + 1)) + 1 := by omega
  rw [hsub]
  push_cast
  ring
open Classical in
theorem bankMchg_sum_release {L : Log} {q : ByteArray} (hl : L.length < logCap)
    (hm : classify q = none) :
    (∑ a : Digest, bankMchg (L ++ [(q, a)])) + logExcess L * 2 ^ 256 = bankMchg L * 2 ^ 256 := by
  have h1 : ∑ a : Digest, (bankMchg (L ++ [(q, a)]) + logExcess L) =
      ∑ _a : Digest, bankMchg L :=
    Finset.sum_congr rfl fun a _ => bankMchg_snoc_release hl hm a
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, Finset.card_univ,
    fintype_card_digest, nsmul_eq_mul, nsmul_eq_mul, mul_comm _ (logExcess L),
    mul_comm _ (bankMchg L), Nat.cast_pow, Nat.cast_ofNat] at h1
  exact h1
theorem ragMchgNodePool_le_length {tree d j : ℕ} (hd1 : 1 ≤ d) (L : Log) :
    ragMchgNodePool tree d j L ≤ L.length := by
  unfold ragMchgNodePool
  have h := ragCountP_disjoint_add
    (fun e : ByteArray × Digest => match classify e.1 with
      | some (_, t, d', j', _) => decide (t = tree ∧ d' = d ∧ j' = j) | none => false)
    (fun e : ByteArray × Digest => match classify e.1 with
      | some (true, t, d', j', _) => decide (t = tree ∧ d' = d - 1 ∧ j' = j / 2) | _ => false)
    (fun _ => true)
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun e he => by
      cases hm : classify e.1 with
      | none => simp [hm] at he
      | some v =>
        rcases v with ⟨isInt, t, d', j', bw⟩
        simp only [hm, decide_eq_true_eq] at he
        cases isInt <;> simp; omega) L
  simpa using! h
end Packed674.Opening76Bank
end ScopePackedMeanBank
end
