import OpeningTrace76Mask
import GridStart76
import OpeningTrace76Blocks
import HeaderWords76
section
section
namespace Packed674.Opening76Domain
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm6 Lvm6.UnifiedPot Lvm6.Inner4Ary.Whir4Ext
open Lvm6.Balanced Lvm6.Balanced.Table Finset Opening76Bank Opening76Ledger
open Machine (Future Quiet Test Dispatch schedule selectTest chooseTest tree merkle_plan)
open Machine.Future (Plan capital advance track track_add risk totalRisk)
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
set_option exponentiation.threshold 1024
set_option linter.constructorNameAsVariable false
attribute [local irreducible] keys maskLimit
def Separate (p : Plan) : Prop :=
  ∀ L q a, q ∈ keys → capital p (L ++ [(q,a)]) ≤ capital p L
def Away : Future → Prop
  | .done _ => True
  | .ask q f => q ∉ keys ∧ ∀ a, Away (f a)
theorem key_length {q : ByteArray} (hq : q ∈ keys) : q.size = 16 := by
  unfold keys at hq
  obtain ⟨l,_,hl⟩ := mem_biUnion.mp hq
  obtain ⟨g,_,rfl⟩ := mem_image.mp hl
  exact DomainLog.length_request _ _
theorem digest_away (d : Digest) : digestBytes d ∉ keys := by
  intro h
  have e := key_length h
  rw [show (digestBytes d).size = 32 from d.size_toArray] at e
  exact (by decide : (32:Nat) ≠ 16) e
theorem advance_away (q : ByteArray) (a : Digest) {x : Future} (h : Away x) :
    Away (advance q a x) := by
  cases x with
  | done => exact h
  | ask k f =>
    rw [advance]
    split
    · rw [Away] at h; exact h.2 a
    · exact h
theorem track_away (p : Plan) (ok : ∀ L q a, Away (p.issue L q a)) (L : Log) :
    ∀ x ∈ track p L, Away x := by
  induction L using List.reverseRecOn with
  | nil => simp [track,List.reverseRecOn]
  | append_singleton L e ih =>
    obtain ⟨q,a⟩ := e
    rw [track_add]
    split
    · simp
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hm
    · exact ok ..
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hm
    exact advance_away _ _ (ih _ hy)
theorem separate_of_away (p : Plan) (ok : ∀ L q a, Away (p.issue L q a))
    (skip : ∀ L q a, q ∈ keys → p.issue L q a = .done false) : Separate p := by
  intro L q a hq
  have stay : (track p L).map (advance q a) = track p L := by
    refine (List.map_congr_left (f := advance q a) (g := id) (l := track p L) ?_).trans (List.map_id _)
    intro x hx
    have away := track_away p ok L x hx
    cases x with
    | done => rfl
    | ask k f =>
      rw [Away] at away
      rw [advance,ite_eq_right (show q ≠ k from fun e => away.1 (e ▸ hq))]
      rfl
  unfold capital
  rw [track_add]
  split
  · simp [totalRisk]
  · simp [stay,skip _ _ _ hq,totalRisk,risk]
abbrev Plans := ∀ u : Assignment keys, Fin (maskLimit u) → Future.Plan
namespace Plans
def funds (p : Plans) (u : Assignment keys) (L : Log) : ℝ≥0 :=
  ∑ i, Future.capital (p u i) L
def value (p : Plans) (L : Log) : ℝ≥0 :=
  (∑ u : Assignment keys, funds p (complete L u) L) / Fintype.card (Assignment keys)
theorem funds_live (p : Plans) (u : Assignment keys) (L : Log) (h : funds p u L < 1)
    (i : Fin (maskLimit u)) : (Future.book (p u i) L).failed = false := by
  apply Future.total_live
  exact lt_of_le_of_lt (single_le_sum (f := fun i => Future.capital (p u i) L)
    (fun _ _ => zero_le) (mem_univ i)) h
theorem funds_step_with (p : Plans) (u : Assignment keys) {L : Log} {q : ByteArray}
    {E : ℝ≥0} (hE : ∑ i, (p u i).excess L q ≤ E)
    (ne : L ≠ []) (cleanL : ¬FullBad L) :
    ∑ d : Digest, funds p u (L ++ [(q,d)]) ≤
      (funds p u L + if Quiet L q then (maskLimit u : ℝ≥0) * ε4_nn + E else 0) * 2^256 := by
  unfold funds
  rw [sum_comm]
  apply (sum_le_sum (fun i _ => Future.capital_step (p u i) q ne cleanL)).trans
  rw [← sum_mul,sum_add_distrib]
  refine mul_le_mul_of_nonneg_right (add_le_add le_rfl ?_) zero_le
  by_cases hq : Quiet L q
  · simp only [ite_eq_left hq, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact add_le_add le_rfl hE
  · simp [ite_eq_right hq]
theorem reveal (p : Plans) (sep : ∀ u i, Separate (p u i)) (L : Log) (q : ByteArray)
    (fresh : q ∉ L.map Prod.fst) (hq : q ∈ keys) :
    ∑ d : Digest, value p (L ++ [(q,d)]) ≤ value p L * 2^256 := by
  have none : answer L q = none := by
    apply List.find?_eq_none.mpr
    intro e he hm
    exact fresh (List.mem_map.mpr ⟨e,he,of_decide_eq_true hm⟩)
  let f := fun u : Assignment keys => funds p (complete L u) L
  have swap : (∑ d : Digest, ∑ u, f (Function.update u ⟨q,hq⟩ d)) =
      (∑ u, f u) * 2^256 := by
    rw [← swap_average ⟨q,hq⟩ f,mul_comm _ ((2:ℝ≥0)^256),mul_inv_cancel_left₀ (by positivity)]
  unfold value
  rw [← sum_div,div_mul_eq_mul_div,← swap]
  refine div_le_div_of_nonneg_right ?_ zero_le
  refine sum_le_sum fun d _ => sum_le_sum fun u _ => ?_
  rw [show complete (L ++ [(q,d)]) u = complete L (Function.update u ⟨q,hq⟩ d) from
    complete_fresh L u ⟨q,hq⟩ d none]
  exact sum_le_sum fun i _ => sep _ i L q d hq
theorem outside_with (p : Plans) {L : Log} {q : ByteArray} {E : ℝ≥0}
    (hE : ∀ u, ∑ i, (p u i).excess L q ≤ E) (ne : L ≠ [])
    (valid : ¬FullBad L) (hq : q ∉ keys) :
    ∑ d : Digest, value p (L ++ [(q,d)]) ≤
      (value p L + if Quiet L q then maskRate L + E else 0) * 2^256 := by
  let N := Fintype.card (Assignment keys)
  have hn : (N : ℝ≥0) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold value
  simp only [complete_other L _ _ hq]
  rw [← sum_div,sum_comm]
  apply le_trans (div_le_div_of_nonneg_right (sum_le_sum (fun u _ =>
    funds_step_with p (complete L u) (q := q) (hE _) ne valid)) zero_le)
  rw [← sum_mul,sum_add_distrib,mul_div_right_comm,add_div]
  by_cases h : Quiet L q
  · have hn' : ((Fintype.card (Assignment keys) : ℕ) : ℝ≥0) ≠ 0 := hn
    simp only [ite_eq_left h, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
      add_div, mul_div_cancel_left₀ _ hn', maskRate, le_refl]
  · simp only [ite_eq_right h,sum_const_zero,zero_div,le_refl]
end Plans
theorem Plans.zero (p : Plans) (L : Log) (short : L.length ≤ 1) : Plans.value p L = 0 := by
  have empty (b : Future.Plan) : Future.track b L = [] := by
    cases L with
    | nil => simp [Future.track,List.reverseRecOn]
    | cons hd tl =>
      cases tl with
      | nil => simpa using Future.track_add b [] hd.1 hd.2
      | cons => simp at short
  unfold Plans.value
  rw [sum_eq_zero,zero_div]
  intro u _
  unfold Plans.funds
  exact sum_eq_zero fun i _ => by simp only [Future.capital,empty,Future.totalRisk,List.map_nil,List.sum_nil]
def primary (u : Assignment keys) : Fin (maskLimit u) :=
  ⟨0,mask_pos u⟩
end
end Packed674.Opening76Domain
end
section
namespace Packed674.Opening76Domain
open RecursionFast Lvm Lvm.FS Lvm6 Lvm6.Balanced Table Finset
open _root_.Trial.Entry.Opening _root_.Trial.Entry.Opening.Trace
open _root_.Trial.Entry.Opening.Trace.Route
open Machine (Future Quiet Test Dispatch schedule selectTest chooseTest)
open Machine.Future (Plan)
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
attribute [local irreducible] keys maskLimit
def points (u : Assignment keys) : Coordinates
  | .first => coordinates u 0
  | .middle => coordinates u 1
  | .last => coordinates u 2
theorem point_read (L : Log) (u : Assignment keys) (l : Layer) (i : Fin (sites l)) (z : Nat)
    (log : (l.point i.val).runLog L = some z) :
    z = (points (Table.complete L u) l i).toNat := by
  cases l
  · exact (logged_coordinate .first 0 rfl L u i z log).symm
  · exact (logged_coordinate .middle 1 rfl L u i z log).symm
  · exact (logged_coordinate .last 2 rfl L u i z log).symm
theorem points_choices (u : Assignment keys) (l : Layer)
    (hr : ¬ Repeats 16 (points u l)) : (Machine.Charts.choices (points u l)).card ≤ maskLimit u := by
  cases l
  · exact choices_le 0 hr
  · exact choices_le 1 hr
  · exact choices_le 2 hr
abbrev Ordinary := {t : Test // t.excess = 0 ∧ ∀ a, Away (t.run a)}
def skip : Ordinary := ⟨Test.skip,rfl,fun _ => True.intro⟩
theorem follow_away {n : Nat} (A : Finset (Future.Draw n)) (d : Digest) :
    Away (Future.follow A d) := by
  induction n generalizing d with
  | zero => rw [Future.follow,Away]; trivial
  | succ n ih => rw [Future.follow,Away]; exact ⟨digest_away _,fun a => ih _ a⟩
def fields {n : Nat} (price : Nat) (bad : Finset (Fin (n+1) → LeanVM.Parameters.E2))
    (h : bad.card * 2^128 ≤ price * (2^128)^(n+1)) : Ordinary :=
  ⟨Test.fields price bad h,rfl,fun a => follow_away _ a⟩
theorem more_away (l : Layer) (bad : List Nat → Prop) (n : Nat) (d : Digest) (ps : List Nat) :
    Away (Draw.more l bad n d ps) := by
  induction n generalizing d ps with
  | zero => rw [Draw.more,Away]; trivial
  | succ n ih =>
    rw [Draw.more,Away]
    exact ⟨digest_away d,fun a => ih _ _⟩
theorem draw_away (x : Coordinates) (p : DrawPoly) (l : Layer) (pre t : Log) (a : Digest) :
    Away ((Route.drawTest x p l pre t).run a) := by
  unfold Route.drawTest Auth.test Draw.priced
  dsimp only
  split
  all_goals
    change Away (Draw.drawFuture _ _ a)
    rw [Draw.drawFuture]
    split
    · exact more_away ..
    · rw [Away]; trivial
end
end Packed674.Opening76Domain
end
end
section
namespace Trial.Entry.Opening.Trace.Route.FirstBatch
open RecursionFast Lvm Lvm.FS Lvm.T Lvm6 Lvm6.V Packed674 Packed674.Wire BEEP
open LeanVM.Parameters LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Machine (frozenPrefix)
open Machine.Chain (drawsAt)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 18000
inductive Recorded (raw : Proof) : NS → NS → List Nat → Log → Prop
  | nil {s} : Recorded raw s s [] []
  | rd {s z w ws xs} (nz : w ≠ 0) (bound : s.off+w ≤ raw.size)
      (next : Recorded raw (Grid.pushRead raw s w) z ws xs) : Recorded raw s z (w::ws) xs
  | draw {s z d ws xs} (next : Recorded raw (Grid.pushDraw s d) z ws xs) :
      Recorded raw s z (0::ws) ((Grid.query s,d)::xs)
def WireReady (pre : Log) (wire : ByteArray) (a b : Array Nat) : Prop :=
  let p := unpack 20 20 (number wire)
  ∃ x y, follow pre 6 p.1 = some x ∧ follow pre 3 p.2 = some y ∧
    a = x.toArray ∧ b = y.toArray
structure Claim where
  result : Capture.Result
  target : FE2
  root : Digest
  samples : Array Sample
def start (buf : ByteArray) (d : Digest) : NS := ⟨120,buf,d,[],[],[],0⟩
def Fits (vk : Digest) (t : DynamicMatrix.Template) (pre hist : Log) (cl : Claim) : Prop :=
  ∃ (wire : ByteArray) (stmt d e : Digest) (a b : Array Nat) (raw f : Proof) (z : NS)
      (seed : Log) (last : Digest) (xs : Log),
    Slot hist 1 (digestBytes d ++ Entry.boundSeed true stmt wire a b) e ∧
    WireReady pre wire a b ∧ Transcript.front vk stmt raw = some f ∧
    f.size = Columns14.Internal.logicalSize ∧
    (Initial.targets raw).size = 112 ∧
    seed.length = 37 ∧ hist = xs.reverse ++ seed ∧
    Slot hist 36 (Machine.Chain.queryAt hist 36) last ∧
    Recorded f (start (Initial.targets raw) last) z
      (Columns14.Internal.schedule.flatMap Grid.atoms) xs ∧
    Capture.shared (DynamicMatrix.evaluate t a b) f z.acc.reverse = some (cl.result,[]) ∧
    cl.target = Capture.target stmt f cl.result ∧
    cl.root = rootAt .first hist ∧
    cl.samples = (Initial.build raw (List.ofFn (drawsAt hist 2 35)).toArray last).samples
theorem price (T : Tup E2 4) (cl : Claim) (v : ByteArray) :
    (mixLoss T (Bridge.placed (Public.allTerms cl.result)) cl.target.toE2 v).card * 2^128 ≤
      4 * (2^128)^1 := by
  have := mixLoss_bound T (Bridge.placed (Public.allTerms cl.result)) cl.target.toE2 v
  rw [pow_one]
  exact Nat.mul_le_mul_right _ (by omega)
def test (vk : Digest) (t : DynamicMatrix.Template) (X : Coordinates)
    (pre : Log) (q : ByteArray) (hist : Log) : Opening76Domain.Ordinary :=
  if h : ∃ cl, Fits vk t pre hist cl then
    let cl := h.choose
    let T := message X .first (frozenPrefix pre cl.root) cl.root cl.samples
    Opening76Domain.fields (n := 0) 4 _ (price T cl (q.extract 32 80))
  else Opening76Domain.skip
theorem batch_eq {n : Nat} {x : Fin n → Word} {raw : Fin n → ByteArray}
    {cs : List Sample} {T : Tup E2 4} {r : Capture.Result} {target lambda : FE2}
    {initial : Digest × Array Sample} {v : ByteArray}
    (cand : Domain.Candidate x raw 119000
      (frontWeight (Bridge.placed (Public.allTerms r)) lambda.toE2)
      (Columns14.Reader.start initial target v lambda).target.toE2 cs T) :
    firstBatch target.toE2 v lambda.toE2 =
      frontWeight (Bridge.placed (Public.allTerms r)) lambda.toE2 T :=
  (cand.1.trans (initialBatch target v lambda)).symm
end
end Trial.Entry.Opening.Trace.Route.FirstBatch
end
section
namespace Trial.Entry.Opening.Trace.Route.FirstBatch
open RecursionFast Lvm Lvm.FS Lvm.T Lvm6 Lvm6.V Packed674 Packed674.Wire BEEP
open LeanVM.Parameters LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Machine (frozenPrefix)
open Machine.Chain (drawsAt)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 18000
open Grid
variable {L seed xs : Log} {f : Proof} {s z y : NS} {ws : List Nat}
theorem record (tr : Grid.Trace L f s z ws) (h : Track L seed s.st) :
    ∃ xs : Log, Recorded f s z ws xs ∧ Track L (xs.reverse ++ seed) z.st := by
  induction tr generalizing seed with
  | nil => exact ⟨[],.nil,h⟩
  | rd nz bd _ ih =>
    obtain ⟨xs,r,t⟩ := ih h
    exact ⟨xs,.rd nz bd r,t⟩
  | @draw s z d ws cap mem _ ih =>
    obtain ⟨xs,r,t⟩ := ih (h.step cap mem)
    exact ⟨(Grid.query s,d)::xs,.draw r,by
      rw [List.reverse_cons,List.append_assoc,List.singleton_append]
      exact t⟩
theorem Recorded.length (a : Recorded f s z ws xs) : xs.length = ws.count 0 := by
  induction a with
  | nil => simp
  | rd nz _ _ ih => simp [nz,ih]
  | draw _ ih => simp [ih]
theorem Recorded.unique (a : Recorded f s z ws xs) (b : Recorded f s y ws xs) : z = y := by
  induction a with
  | nil => cases b; rfl
  | rd nz _ _ ih =>
    cases b with
    | rd _ _ next => exact ih next
    | draw => exact (nz rfl).elim
  | draw _ ih =>
    cases b with
    | rd nz => exact (nz rfl).elim
    | draw next => exact ih next
def payload : Log → ByteArray
  | [] => .empty
  | (q,_)::tl => q.extract 32 q.size ++ payload tl
theorem Recorded.bytes (a : Recorded f s z ws xs) :
    payload xs ++ z.buf = s.buf ++ f.extract s.off (s.off+ws.sum) := by
  induction a with
  | nil => simp [payload]
  | @rd s z w ws xs nz bd _ ih =>
    rw [ih,pushRead]
    dsimp only
    rw [ByteArray.append_assoc,ByteArray.extract_append_extract,Nat.min_eq_left (by omega),
      Nat.max_eq_right (by omega),List.sum_cons,Nat.add_assoc]
  | @draw s z d ws xs _ ih =>
    have n : (digestBytes s.st).size = 32 := s.st.size_toArray
    rw [payload,ByteArray.append_assoc,ih,pushDraw,Grid.query]
    simp only [ByteArray.empty_append,List.sum_cons,Nat.zero_add]
    rw [ByteArray.size_append,ByteArray.extract_append_eq_right n.symm rfl]
theorem Recorded.end_buf (a : Recorded f s z ws xs) (empty : ws.getLast? = some 0) :
    z.buf = .empty := by
  induction a with
  | nil => cases empty
  | @rd s z w ws xs nz _ _ ih =>
    cases ws with
    | nil => exact (nz (Option.some.inj empty)).elim
    | cons => exact ih (by simpa using empty)
  | @draw s z d ws xs next ih =>
    cases ws with
    | nil => cases next; rfl
    | cons => exact ih (by simpa using empty)
theorem schedule_bytes :
    (Columns14.Internal.schedule.flatMap Grid.atoms).sum = 4432 ∧
    (Columns14.Internal.schedule.flatMap Grid.atoms).getLast? = some 0 := by decide +kernel
theorem packet (buf : ByteArray) (d : Digest) (len : f.size = Columns14.Internal.logicalSize)
    (a : Recorded f (start buf d) z (Columns14.Internal.schedule.flatMap Grid.atoms) xs) :
    payload xs = buf ++ f.extract 120 f.size := by
  have h := a.bytes
  rw [a.end_buf schedule_bytes.2,ByteArray.append_empty,schedule_bytes.1] at h
  rw [len]
  exact h
end
end Trial.Entry.Opening.Trace.Route.FirstBatch
end
