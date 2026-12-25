import PackedBundle0361
import PackedBundle0344
import PackedBundle0352
import PackedBundle0359
import PackedExtCascadeTerminal
import PackedBundle0349
import PackedBundle0354
import PackedNodeRelation
import PackedBundle0345
import PackedBundle0304
import PackedBundle0348

section ScopePackedFunded




namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Recovery Layer Polynomial Finset
open PackedTable Table Chain
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
noncomputable section

namespace Packet
variable {L : Log} {a : Packet} {π : Proof} {u : Assignment keys}
    {vk c : Digest} {extra : Extras}

structure Funded (L : Log) (k : Fin 3) (v : Wire.State) (b : Block) (W : Weight)
    (P : E2[X]) (req : Request) (pre : Log) (u : Assignment keys) (extra : Extras) : Prop where
  drawn : PositionsAssigned k L req (policies (packedPolicies extra) u (primary u)) pre v.1.1
    (coordinates u k) b.challenges P extra
  each : ∀ R ∈ Charts.choices (coordinates u k), ∃ i : Fin (maskLimit u),
    JointAssigned (coordinates u k) (pureData k pre v.1.1) L (policies (packedPolicies extra) u i)
      (initialLayer k (coordinates u k) (pureData k pre v.1.1) W v.2.1.toE2 b.first.data.cs R) b

structure Bound (L : Log) (k : Fin 3) (root : Digest) (req : Request) (pre : Log)
    (extra : Extras) : Prop where
  small : (extra k (drawPrefix L req) root).card ≤ Binding.truncHitWeight (tree k).idx (drawPrefix L req)
  paths : ∀ {last : Digest} {ps : List Nat},
    Wire.Anchored L req.state →
    ((tree k).draw req.state req.nonce).runLog L = some (some (ps,last)) →
    ps.length = (tree k).draws → ∀ j : Position k, j.val ∈ ps → j.val ∉ extra k (drawPrefix L req) root →
    ∀ row, (tree k).Opened root L j.val row →
    (tree k).Opened root pre j.val row ∧ (tree k).Unambiguous pre root j.val

attribute [local irreducible] JointAssigned coordinates initialLayer BEEP.select
  PositionsAssigned Early.result

theorem Paid.last (h : Paid a L π vk c u extra) (e : Roots a L) :
    Funded L 2 a.exec.b a.exec.last (a.exec.finalWeight a.weight) (terminalPoly a.exec.poly)
      a.exec.request (e.pre 2) u extra := by
  refine ⟨h.valid.draw₂ (packedPolicies extra u (primary u)) (primary u) extra (by simp [packedPolicies]) e.last,?_⟩
  exact h.valid.last_posts (packedPolicies extra) e.last rfl (h.good 2).1 (h.good 2).2 (lastWeightAt u)
    (fun _ tr hist => h.valid.last_at tr (by decide) hist (h.points 0) (h.points 1)) (fun _ => rfl)

theorem Paid.middle (h : Paid a L π vk c u extra) (e : Roots a L) :
    Funded L 1 a.exec.a a.exec.middle.block (a.exec.middleWeight a.weight)
      (a.exec.middle.result 1 2 ((e.inputs u).message 2 a.exec.last))
      a.exec.middle.request (e.pre 1) u extra := by
  obtain ⟨_,_,folded⟩ := h.valid.run.last.fold
  rw [Inputs.message,folded.input]
  refine ⟨h.valid.draw₁ (packedPolicies extra u (primary u)) (primary u) extra (by simp [packedPolicies]) e.middle e.last rfl,?_⟩
  exact h.valid.middle_posts (packedPolicies extra) e.middle rfl (h.good 1).1 (h.good 1).2 (middleWeightAt u)
    (fun _ tr hist => h.valid.middle_at tr (by decide) hist (h.points 0)) (fun _ => rfl)

theorem Paid.first (h : Paid a L π vk c u extra) (e : Roots a L) :
    Funded L 0 a.start a.exec.first.block a.weight
      (a.exec.first.result 0 1 ((e.inputs u).message 1 a.exec.middle.block))
      a.exec.first.request (e.pre 0) u extra := by
  obtain ⟨_,_,folded,_⟩ := h.valid.run.middle.fold
  rw [Inputs.message,folded.input]
  refine ⟨h.valid.draw₀ (packedPolicies extra u (primary u)) (primary u) extra (by simp [packedPolicies]) e.first e.middle rfl,?_⟩
  exact h.valid.first_posts (packedPolicies extra) e.first rfl (h.good 0).1 (h.good 0).2 (fun _ => rfl)

end Packet
end
end Packed674.Machine

end ScopePackedFunded

section ScopePackedBEEPPureStack



namespace Packed674.Machine.Packet
open LeanVM.Protocol.Whir
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Recovery Layer Polynomial Finset
open PackedTable Table Chain Basis
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 7000
noncomputable section

variable {L : Log} {a : Packet} {π : Proof} {u : Assignment keys} {vk c : Digest} {extra : Extras}
attribute [local irreducible] Early.event Early.result BEEP.select groupSeg laterMix firstMix rowsBefore

theorem Paid.pure_holds (h : Paid a L π vk c u extra) (roots : Roots a L)
    (recover₂ : PureRecover (roots.inputs u) L 2 a.exec.b a.exec.last
      (a.exec.finalWeight a.weight) (terminalPoly a.exec.poly) a.exec.request)
    (recover₁ : PureRecover (roots.inputs u) L 1 a.exec.a a.exec.middle.block
      (a.exec.middleWeight a.weight) (a.exec.middle.result 1 2 ((roots.inputs u).message 2 a.exec.last))
      a.exec.middle.request)
    (recover₀ : PureRecover (roots.inputs u) L 0 a.start a.exec.first.block
      a.weight (a.exec.first.result 0 1 ((roots.inputs u).message 1 a.exec.middle.block))
      a.exec.first.request) :
    Ring.Claim.Holds 21 a.cl.dec
      (fun v => stackOf (stackPacked ((roots.inputs u).message 0 a.exec.first.block)) (bitsToNat v)) := by
  let i := primary u
  let r := packedPolicies extra u i
  let p := policies (packedPolicies extra) u i
  have live : (book p L).failed = false := (h.live i).live
  have out := h.valid.run.pure_cascade (roots.inputs u) (front_ignores _ _) h.valid.projected
    h.valid.clean p p live live
    (by
      obtain ⟨_,_,folded⟩ := h.valid.run.last.fold
      rw [Inputs.message,folded.input]
      have post : r.mix 2 = laterMix u 1 2 (middleWeightAt u) := rfl
      exact h.valid.last_assigned r i post (h.points 0) (h.points 1) roots.last rfl)
    (by
      obtain ⟨_,_,folded,_⟩ := h.valid.run.middle.fold
      rw [Inputs.message,folded.input]
      have post : r.mix 1 = laterMix u 0 1 firstWeightAt := rfl
      exact h.valid.middle_assigned r i post (h.points 0) roots.middle rfl)
    recover₂ recover₁ recover₀
  have post : r.mix 0 = firstMix (Chain.messageAt 0 (coordinates u 0)) := rfl
  exact h.valid.stack r i roots.first rfl live post ((roots.inputs u).message 0 a.exec.first.block) rfl out.2.1

end
end Packed674.Machine.Packet

end ScopePackedBEEPPureStack

section ScopePackedBEEPGridLookup



namespace Packed674.BEEP.Grid
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.Replay LeanVM.Parameters Lvm6 Lvm6.Balanced Lvm6.CompactB
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.EndToEnd.Front Adaptive Machine Machine.Future
open PackedTable Table Chain Lvm6.V Lvm6.Subfield32.Snd Lvm6.Subfield32.Fast
open scoped NNReal ENNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 10000
noncomputable section

variable {L t more pre tail : Log} {q : ByteArray} {π : Proof} {a : Packet} {u : Assignment keys}

theorem prior_of {d : Digest} {b : ByteArray} (hist : History L (digestBytes d ++ b) t)
    (len : t.length = 32) : Prior L d t := by
  generalize eq : digestBytes d ++ b = y at hist
  cases hist with
  | start => simp at len
  | next past mem _ =>
    have same := (previous_eq eq).1
    subst d
    exact fun _ cap => .next past mem cap

theorem earlier (hist : History pre q (more ++ t)) (len : t.length = 32) :
    ∃ r, History pre r t := by
  induction more generalizing q with
  | nil => exact ⟨q,hist⟩
  | cons p more ih =>
    rw [List.cons_append] at hist
    generalize he : more ++ t = r at hist
    cases hist with
    | start => have := congrArg List.length he; simp [len] at this
    | next past => rw [← he] at past; exact ih past

theorem lookup (len : t.length = 32) (i : Nat) (lt : i < 32) :
    (more ++ t).reverse[i]? = t.reverse[i]? := by
  rw [List.reverse_append,List.getElem?_append_left (by rw [List.length_reverse,len]; exact lt)]

theorem header_read (valid : a.Valid L π) (tr : Trail L (a.tape π) t 32 a.u.st) :
    header (more ++ t) = hdrView P17B (hdrBytesB a.front) := by
  obtain ⟨d,y,get,_⟩ := tr.data 1 (by decide)
  have size : (digestBytes d).size = 32 := d.size_toArray
  rw [header,queryAt,lookup tr.len _ (by decide),get,Option.getD_some,Chain.target,ite_eq_right (by decide)]
  change hdrView P17B (bl ((digestBytes d ++ _).extract 32 872)) = _
  rw [piece,schedule_fit.header]
  change hdrView P17B (bl ((digestBytes d ++ (a.tape π).extract 0 840).extract 32 872)) = _
  rw [valid.view.header,ByteArray.extract_append_right_exact _ _ _ _ size.le,size]
  change hdrView P17B (bl ((a.front.extract 0 840).extract 0 840)) = _
  rw [ByteArray.extract_extract]; rfl

theorem data_read (len : t.length = 32) :
    dataAt pre (more ++ t) 0 = dataAt pre t 0 := by
  unfold dataAt rootAt queryAt
  rw [lookup len _ (by decide)]

theorem draws_read (len : t.length = 32) :
    drawsAt (more ++ t) 2 30 = drawsAt t 2 30 := by
  funext i
  rw [drawsAt,lookup len _ (by omega)]; rfl

theorem seed_read (len : t.length = 32) (size : a.u.pending.size = 96)
    (eq : ∃ b : ByteArray, (more.headD (q,default)).1 = digestBytes a.u.st ++ (a.u.pending ++ b)) :
    seedBuffer ((q,default)::(more.reverse ++ t)) 2 = a.u.pending := by
  obtain ⟨b,hb⟩ := eq
  have hd : (digestBytes a.u.st).size = 32 := a.u.st.size_toArray
  rw [seedBuffer,List.reverse_cons,List.reverse_append,List.reverse_reverse,List.append_assoc,
    List.getElem?_append_right (by rw [List.length_reverse,len]),List.length_reverse,len]
  have first : (((more ++ [(q,default)])[0]?).getD default).1 = (more.headD (q,default)).1 := by
    cases more <;> rfl
  change (((more ++ [(q,default)])[0]?).getD default).1.extract 32 128 = _
  rw [first,hb,ByteArray.extract_append_right_exact _ _ _ _ hd.le,hd]
  change (a.u.pending ++ b).extract 0 96 = _
  rw [ByteArray.extract_append_left_exact _ _ _ _ size.ge,← size,ByteArray.extract_zero_size]

end
end Packed674.BEEP.Grid

end ScopePackedBEEPGridLookup

section ScopePackedPaidTask



namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Recovery Layer Polynomial Finset
open PackedTable Table Chain
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
noncomputable section

open Lvm6.CombinedCert Cascade
namespace Packet
variable {L : Log} {a : Packet} {π : Proof} {u : Assignment keys}
    {vk c : Digest} {extra : Extras}


def HiddenOK (k : Fin 3) (pre L : Log) (root : Digest) (u : Assignment keys)
    (b : Block) (P : E2[X]) :=
  ((sites k pre root (coordinates u k) b.challenges P).filter fun j =>
    ((tree k).point j.val).runLog L = none).card ≤ Future.slack (tree k)

structure Openings (e : Roots a L) (extra : Extras) : Prop where
  last : Bound L 2 a.exec.b.1.1 a.exec.request (e.pre 2) extra
  middle : Bound L 1 a.exec.a.1.1 a.exec.middle.request (e.pre 1) extra
  first : Bound L 0 a.initial.1 a.exec.first.request (e.pre 0) extra

structure Visible (e : Roots a L) (u : Assignment keys) : Prop where
  last : HiddenOK 2 (e.pre 2) L a.exec.b.1.1 u a.exec.last (terminalPoly a.exec.poly)
  middle : HiddenOK 1 (e.pre 1) L a.exec.a.1.1 u a.exec.middle.block
    (a.exec.middle.result 1 2 ((e.inputs u).message 2 a.exec.last))
  first : HiddenOK 0 (e.pre 0) L a.initial.1 u a.exec.first.block
    (a.exec.first.result 0 1 ((e.inputs u).message 1 a.exec.middle.block))

variable {k : Fin 3} {v : Wire.State} {b : Block} {W : Weight} {P : E2[X]} {req : Request}

theorem Paid.task (h : Paid a L π vk c u extra) (e : Roots a L)
    (f : Funded L k v b W P req (e.pre k) u extra)
    (bd : Bound L k v.1.1 req (e.pre k) extra)
    (vis : HiddenOK k (e.pre k) L v.1.1 u b P)
    {ρ : Proof} (r : Reader c ρ L) (succ : (e.index k).val+1 < L.length)
    (root : a.roots k = v.1.1) :
    Task k (prefixReader r (e.index k) succ) (e.inputs u) v b W P req := by
  refine task_of_assignments k _ _ _ _ _ _ _ ?_ (h.points k) (h.good k).2 _
    _ bd.small _ (primary u) h.live ?_ vis f.each
  · change rowsBefore L k _ (a.roots k) = rowsBefore L k _ v.1.1
    rw [root]
    rfl
  · intro poly last ps z out anchor draw len ev
    refine ⟨f.drawn,?_⟩
    intro j mem miss row op
    obtain ⟨early,clear⟩ := bd.paths anchor draw len j mem miss row op
    exact ⟨early,clear.clear⟩

end Packet
end
end Packed674.Machine

end ScopePackedPaidTask

section ScopePackedBEEPGridStart


namespace Packed674.BEEP.Grid
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.Replay LeanVM.Parameters Lvm6 Lvm6.Balanced Lvm6.CompactB
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.EndToEnd.Front Adaptive Machine Machine.Future
open PackedTable Table Chain Lvm6.V Lvm6.Subfield32.Snd Lvm6.Subfield32.Fast
open scoped NNReal ENNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 10000
noncomputable section

variable {L t more pre tail : Log} {q : ByteArray} {π : Proof} {a : Packet} {u : Assignment keys}

attribute [local irreducible] BEEP.select rowsBefore stackPacked stackOf
theorem selected_read (valid : a.Valid L π) (roots : Packet.Roots a L)
    (tr : Trail L (a.tape π) t 32 a.u.st)
    (eq : L = pre ++ tail) (hist : History pre q (more.reverse ++ t))
    (msg : ∃ b : ByteArray, (more.headD (q,default)).1 = digestBytes a.u.st ++ (a.u.pending ++ b)) :
    selected u pre (more.reverse ++ t) q =
      stackOf (stackPacked ((roots.inputs u).message 0 a.exec.first.block)) := by
  obtain ⟨r,hist₀⟩ := earlier hist tr.len
  have data := tr.dataAt valid.clean (by decide) valid.seeded valid.before eq hist₀ roots.first rfl
  have len := (Wire.seed_run valid.seed valid.anchored).2.2.2
  obtain ⟨seg,_,_,_,fin,samples,_⟩ := seed_capture valid.seed valid.anchored
  have draws := tr.drawsAt valid.clean fin valid.before (by decide)
  have ss : samplesAt ((q,default)::(more.reverse ++ t)) 2 = a.initial.2 := by
    have ds := draws_read (more := (q,default)::more.reverse) tr.len
    change drawsAt ((q,default)::(more.reverse ++ t)) 2 30 = _ at ds
    rw [samplesAt,seed_read tr.len len msg,ds,draws,samples]
  obtain ⟨_,_,folded,_⟩ := valid.run.first.fold
  rw [selected,Chain.messageAt,show seedIndex 0 = 2 from rfl,ss,Inputs.message,folded.input]
  have same := data_read (pre := pre) (more := (q,default)::more.reverse) tr.len
  change dataAt pre ((q,default)::(more.reverse ++ t)) 0 = _ at same
  rw [same,data]
  rfl

variable {s : Stack} {x : Hdr} {r : Routing u}

attribute [local irreducible] groups parse selected header
theorem starts (valid : a.Valid L π) (roots : Packet.Roots a L)
    (tr : Trail L (a.tape π) t 32 a.u.st) (route : r.grid = dispatch u)
    (i : Fin (maskLimit u))
    (hx : x = hdrView P17B (hdrBytesB a.front))
    (hs : s = Packed674.Machine.Sparse.logical (stackOf (stackPacked ((roots.inputs u).message 0 a.exec.first.block))))
    (low : IsLowB s) (st : Packed674.Unified.Terminal.liveOk = true) :
    Fixed (r.issue i) (sampleTest (gridSpec x s low st)) L t groups [] (Front.startState a.u) := by
  intro more y prefixLog suffix eq hist msg lt
  rw [draws] at lt
  have free := no_charge (more.reverse ++ t).length
    (by rw [List.length_append,List.length_reverse,tr.len]; omega)
    (by rw [List.length_append,List.length_reverse,tr.len]; omega)
  have len := (Wire.seed_run valid.seed valid.anchored).2.2.2
  have hdrop : (more.reverse ++ t).reverse.drop 32 = more := by
    rw [List.reverse_append,List.reverse_reverse]
    exact (show t.reverse.length = 32 from (List.length_reverse.trans tr.len)) ▸ List.drop_left
  rw [Routing.issue,dite_eq_right free,route,dispatch,hdrop,header_read valid tr,← hx,
    selected_read valid roots tr eq hist msg,← hs,choose,dite_eq_left st,dite_eq_left low,
    show (Front.startState a.u).buf.size = 96 from len]

end
end Packed674.BEEP.Grid

end ScopePackedBEEPGridStart

section ScopePackedHiddenLayer





namespace Packed674.Machine.Packet
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.Balanced
open Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open PackedTable Table Layer BEEP
open HiddenCount (Domain)
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8000
attribute [local irreducible] keys Table.complete coordinates sites

variable {a : Packet} {L : Log} {π : Proof}

set_option exponentiation.threshold 600 in
theorem layer_hidden_count (k : Fin 3) (pre L : Log) (root : Digest)
    (b : BEEP.Block) (P : Domain → E2[X]) (hc : b.challenges.size = 4)
    (deg : ∀ u, 4 < (P u).natDegree ∧ (P u).natDegree ≤ Recovery.degree k)
    (stable : ∀ u v, (∀ l : Fin 3, l ≠ k →
        coordinates (Table.complete L u) l = coordinates (Table.complete L v) l) → P u = P v) :
    (univ.filter fun u : Domain => ¬HiddenOK k pre L root (Table.complete L u) b (P u)).card *
      2^528 ≤ Fintype.card Domain := by
  refine le_trans ?_ (hidden_adaptive_tail k pre root b.challenges P L hc stable)
  apply Nat.mul_le_mul
  · apply card_le_card
    intro u hu
    exact mem_filter.mpr ⟨mem_univ _,(deg u).1,(deg u).2,
      mem_filter.mpr ⟨mem_univ _,lt_of_not_ge (mem_filter.mp hu).2⟩⟩
  · exact Nat.pow_le_pow_right (by decide) (by fin_cases k <;> decide)

theorem Roots.message_eq (e : Roots a L) (k : Fin 3) (b : BEEP.Block) {u v : Domain}
    (h : coordinates u k = coordinates v k) :
    (e.inputs u).message k b = (e.inputs v).message k b := by
  simp only [Inputs.message,Roots.inputs,h]

theorem last_hidden_count (e : Roots a L) (h : a.Valid L π) (guard : highGuard π = true) :
    (univ.filter fun u : Domain => ¬HiddenOK 2 (e.pre 2) L a.exec.b.1.1 (Table.complete L u)
      a.exec.last (terminalPoly a.exec.poly)).card * 2^528 ≤ Fintype.card Domain := by
  apply layer_hidden_count 2 _ _ _ _ (fun _ => terminalPoly a.exec.poly) h.hist.cs₂.1 _ (by intros; rfl)
  intro _
  rw [← polynomial_last (fun _ => 0) a.exec.poly]
  exact ⟨h.layout.high₂.degree guard _,packed_degree _ _ _⟩

theorem middle_hidden_count (e : Roots a L) (h : a.Valid L π) (guard : highGuard π = true) :
    (univ.filter fun u : Domain => ¬HiddenOK 1 (e.pre 1) L a.exec.a.1.1 (Table.complete L u)
      a.exec.middle.block (a.exec.middle.result 1 2
        ((e.inputs (Table.complete L u)).message 2 a.exec.last))).card * 2^528 ≤ Fintype.card Domain := by
  refine layer_hidden_count 1 _ _ _ _ (fun u => a.exec.middle.result 1 2
    ((e.inputs (Table.complete L u)).message 2 a.exec.last)) h.hist.cs₁.1 ?_ ?_
  · intro _
    exact ⟨h.layout.high₁.degree guard _,packed_degree _ _ _⟩
  · intro u v stable
    rw [e.message_eq 2 _ (stable 2 (by decide))]

theorem first_hidden_count (e : Roots a L) (h : a.Valid L π) (guard : highGuard π = true) :
    (univ.filter fun u : Domain => ¬HiddenOK 0 (e.pre 0) L a.initial.1 (Table.complete L u)
      a.exec.first.block (a.exec.first.result 0 1
        ((e.inputs (Table.complete L u)).message 1 a.exec.middle.block))).card * 2^528 ≤ Fintype.card Domain := by
  refine layer_hidden_count 0 _ _ _ _ (fun u => a.exec.first.result 0 1
    ((e.inputs (Table.complete L u)).message 1 a.exec.middle.block)) h.hist.cs₀.1 ?_ ?_
  · intro _
    exact ⟨h.layout.high₀.degree guard _,packed_degree _ _ _⟩
  · intro u v stable
    rw [e.message_eq 1 _ (stable 1 (by decide))]

end
end Packed674.Machine.Packet

end ScopePackedHiddenLayer

section ScopePackedPaidOutput



namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Recovery Layer Polynomial Finset
open PackedTable Table Chain
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000
noncomputable section

open Lvm6.CombinedCert Cascade Lvm6.Subfield32.Fast
namespace Packet
variable {L : Log} {a : Packet} {π : Proof} {u : Assignment keys}
    {vk c : Digest} {extra : Extras}


attribute [local irreducible] Early.event Early.result BEEP.select groupSeg laterMix firstMix

theorem Paid.scheduled (h : Paid a L π vk c u extra) (e : Roots a L)
    (bd : Openings e extra) (vis : Visible e u) {ρ : Proof} (r : Reader c ρ L) :
    Scheduled a r (e.inputs u) (e.index 0) (e.index 1) (e.index 2) := by
  let i := primary u
  let plan := policies (packedPolicies extra) u i
  let route := packedPolicies extra u i
  have live : (book plan L).failed = false := (h.live i).live
  refine ⟨e.first,e.middle,e.last,
    h.task e (h.last e) bd.last vis.last r e.last.successor rfl,
    h.task e (h.middle e) bd.middle vis.middle r e.middle.successor rfl,
    h.task e (h.first e) bd.first vis.first r e.first.successor rfl,
    ⟨plan,live,?_⟩,⟨plan,live,?_⟩⟩
  · obtain ⟨_,_,folded⟩ := h.valid.run.last.fold
    rw [Inputs.message,folded.input]
    have post : route.mix 2 = laterMix u 1 2 (middleWeightAt u) := rfl
    exact h.valid.last_assigned route i post (h.points 0) (h.points 1) e.last rfl
  · obtain ⟨_,_,folded,_⟩ := h.valid.run.middle.fold
    rw [Inputs.message,folded.input]
    have post : route.mix 1 = laterMix u 0 1 firstWeightAt := rfl
    exact h.valid.middle_assigned route i post (h.points 0) e.middle rfl

def Roots.witness (e : Roots a L) (u : Assignment keys) : Wit :=
  NodeB.witOfB (hdrView P17B (hdrBytesB a.front))
    (stackOf (stackPacked ((e.inputs u).message 0 a.exec.first.block)))

theorem Paid.output (h : Paid a L (Chain.sparseRestore π) vk c u extra) (wire : SparseInput π) (e : Roots a L)
    (bd : Openings e extra) (vis : Visible e u) (dom : InDomFinal c π L) :
    decodeWit (semXIR (extractorInput c π L).toArray packedProgram
      (initStFinal (extractorInput c π L))).o.toList = some (e.witness u) := by
  have sched : ∀ r : Reader c π L, r.cutoff = L.length-1 →
      ∃ d j₀ j₁ j₂, Scheduled a r d j₀ j₁ j₂ ∧ d.message 0 a.exec.first.block =
        (e.inputs u).message 0 a.exec.first.block :=
    fun r _ => ⟨_,_,_,_,h.scheduled e bd vis r,rfl⟩
  have result := Cascade.output_witness (c := c) (a := a) (π := π) (L := L) h.valid wire dom.1 dom.2.1 dom.2.2 _ sched
  unfold packedProgram Roots.witness
  unfold crTape at result
  exact result

end Packet
end
end Packed674.Machine

end ScopePackedPaidOutput

section ScopePackedPaidStack



namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Recovery Layer Polynomial Finset
open PackedTable Table Chain
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
noncomputable section

open Lvm6.CombinedCert Cascade
namespace Packet
variable {L : Log} {a : Packet} {π : Proof} {u : Assignment keys}
    {vk c : Digest} {extra : Extras}


variable {k : Fin 3} {v : Wire.State} {b : Block} {W : Weight} {P : E2[X]} {req : Request}

theorem Paid.recover (h : Paid a L π vk c u extra) (e : Roots a L)
    (f : Funded L k v b W P req (e.pre k) u extra)
    (bd : Bound L k v.1.1 req (e.pre k) extra)
    (root : a.roots k = v.1.1) :
    PureRecover (e.inputs u) L k v b W P req := by
  refine pure_layer _ ?_ h.valid.clean (h.points k) (h.good k).2 extra bd.small
    (policies (packedPolicies extra) u) (primary u) (fun i => (h.live i).live) f.drawn ?_ f.each
  · change rowsBefore L k _ (a.roots k) = pureData k (e.pre k) v.1.1
    rw [root]
    rfl
  · intro poly last ps z out anchor draw len ev j mem miss row op
    obtain ⟨early,clear⟩ := bd.paths anchor draw len j mem miss row op
    exact clear.row early

theorem Paid.holds (h : Paid a L π vk c u extra) (e : Roots a L) (bd : Openings e extra) :
    Ring.Claim.Holds 21 a.cl.dec
      (fun v => stackOf (stackPacked ((e.inputs u).message 0 a.exec.first.block)) (bitsToNat v)) :=
  h.pure_holds e (h.recover e (h.last e) bd.last rfl)
    (h.recover e (h.middle e) bd.middle rfl) (h.recover e (h.first e) bd.first rfl)

end Packet
end
end Packed674.Machine

end ScopePackedPaidStack

section ScopePackedBEEPGridFinish


namespace Packed674.BEEP.Grid
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.Replay LeanVM.Parameters Lvm6 Lvm6.Balanced Lvm6.CompactB
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open LeanVM.Protocol.EndToEnd.Front Adaptive Machine Machine.Future
open PackedTable Table Chain Lvm6.V Lvm6.Subfield32.Snd Lvm6.Subfield32.Fast
open scoped NNReal ENNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 10000
noncomputable section

variable {L t more pre tail : Log} {q : ByteArray} {π : Proof} {a : Packet} {u : Assignment keys}

theorem valid_trace (h : a.Valid L π) :
    Trace L a.front (Front.startState a.u) a.last (groups.flatMap code) := by
  let k := fun z : NS => OProg.ret (decide (z = a.last))
  obtain ⟨z,ok,tr⟩ := walk_runs Front.schedule Front.simple_schedule (Front.startState a.u) k
    (h.drive k (by simp [k,OProg.runLog]))
  simp [k,OProg.runLog] at ok
  subst z
  rwa [grouped] at tr

theorem finish {f : Dispatch} (clean : ¬FullBad L)
    (live : (book (Machine.schedule (demands f)) L).failed = false)
    {x : Hdr} {s : Stack} (low : IsLowB s)
    (st : Packed674.Unified.Terminal.liveOk = true)
    {b : Wire.Cursor} {z : NS} {raw : ByteArray}
    (tr : Trace L raw (Front.startState b) z (groups.flatMap code))
    (pending : b.pending.size = 96) (prior : Prior L b.st t)
    (fixed : Fixed f (sampleTest (gridSpec x s low st)) L t groups [] (Front.startState b))
    {out : StackClaim6} (rep : replayP (frontProgram x) (z.acc.reverse.map (NV.val raw)) = some (out,[]))
    (holds : out.Holds 21 s) : Packed674.Unified.Terminal.Grid.good Packed674.Unified.Terminal.liveLay x s := by
  by_contra bad
  let S := gridSpec x s low st
  have simple : ∀ a ∈ z.acc.reverse, simpleNV a :=
    fun a ha => tr.simple (by simp [Front.startState]) a (List.mem_reverse.mp ha)
  obtain ⟨hr,he⟩ := reach_simple (frontProgram x) raw out _ simple [] _ .nil
    (by rw [VerifierProgram.after]) rep
  rw [List.nil_append] at hr he
  have endV : S.V initial (evs raw z) = 1 :=
    le_antisymm (S.le_one _ _) (S.retEnd hr he (fun hd => S.post hr he hd holds))
  have startV : S.V initial [] = 0 := le_bot_iff.mp (S.start_V initial bad)
  have miss := flow S clean live tr ok aligned (by change b.pending.size % 8 = 0; rw [pending]) fixed prior .nil
    (show S.V initial [] ≠ 1 by rw [startV]; exact zero_ne_one)
    (show (frontProgram x).after (evs raw z) ≠ none from he ▸ by simp)
  exact miss endV

end
end Packed674.BEEP.Grid

end ScopePackedBEEPGridFinish

section ScopePackedHiddenVisible


namespace Packed674.Machine.Packet
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.Balanced
open Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open PackedTable Table Layer BEEP
open HiddenCount (Domain)
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8000
attribute [local irreducible] keys Table.complete coordinates sites

variable {a : Packet} {L : Log} {π : Proof}

theorem three_failures {α : Type} [Fintype α] (X Y Z W : α → Prop)
    (b : Nat) (x : (univ.filter fun u => ¬ X u).card * b ≤ Fintype.card α)
    (y : (univ.filter fun u => ¬ Y u).card * b ≤ Fintype.card α)
    (z : (univ.filter fun u => ¬ Z u).card * b ≤ Fintype.card α)
    (all : ∀ u, X u → Y u → Z u → W u) :
    (univ.filter fun u => ¬ W u).card * b ≤ 3 * Fintype.card α := by
  let A := univ.filter fun u => ¬ X u
  let B := univ.filter fun u => ¬ Y u
  let C := univ.filter fun u => ¬ Z u
  have sub : (univ.filter fun u => ¬ W u) ⊆ A ∪ B ∪ C := by
    intro u hu
    by_contra miss
    simp only [A,B,C,mem_union,mem_filter,mem_univ,true_and,not_or,not_not] at miss
    exact (mem_filter.mp hu).2 (all u miss.1.1 miss.1.2 miss.2)
  have size := (card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  refine (Nat.mul_le_mul_right _ size).trans ?_
  rw [Nat.add_mul,Nat.add_mul]
  exact (Nat.add_le_add (Nat.add_le_add x y) z).trans (by omega)

theorem visible_count (e : Roots a L) (h : a.Valid L π) (guard : highGuard π = true) :
    (univ.filter fun u : Assignment keys => ¬ Visible e (Table.complete L u)).card * 2^528 ≤
      3 * Fintype.card (Assignment keys) := by
  exact three_failures _ _ _ _ _ (last_hidden_count e h guard)
    (middle_hidden_count e h guard) (first_hidden_count e h guard) (fun _ x y z => ⟨x,y,z⟩)

theorem visible_average (e : Roots a L) (h : a.Valid L π) (guard : highGuard π = true) :
    (∑ u : Assignment keys, if Visible e (Table.complete L u) then (0 : ℝ≥0) else 1) /
      Fintype.card (Assignment keys) ≤ 3 / 2^528 := by
  have hp : (0 : ℝ≥0) < Fintype.card (Assignment keys) := by exact_mod_cast Fintype.card_pos
  simp only [← ite_not (Visible e _) (1 : ℝ≥0) 0]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,div_le_div_iff₀ hp (by positivity)]
  exact_mod_cast visible_count e h guard

end
end Packed674.Machine.Packet

end ScopePackedHiddenVisible

section ScopePackedBEEPGridGood



namespace Packed674.Machine.Packet
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.Replay LeanVM.Parameters Lvm6 Lvm6.Balanced Lvm6.CompactB
open LeanVM.Protocol.Whir Lvm6.Whir
open PackedTable Table Chain Lvm6.V Lvm6.Subfield32.Snd Lvm6.Subfield32.Fast
open BEEP.Grid Future
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000
noncomputable section

variable {L : Log} {π : Proof} {a : Packet} {u : Assignment keys}
    {vk c : Digest} {extra : Extras}

attribute [local irreducible] BEEP.select BEEP.Grid.dispatch stackOf stackPacked
theorem Paid.eligible (h : Paid a L π vk c u extra) (roots : Roots a L)
    (holds : Ring.Claim.Holds 21 a.cl.dec
      (fun v => stackOf (stackPacked ((roots.inputs u).message 0 a.exec.first.block)) (bitsToNat v))) :
    Packed674.Unified.Terminal.Grid.good Packed674.Unified.Terminal.liveLay (hdrView P17B (hdrBytesB a.front))
      (Packed674.Machine.Sparse.logical (stackOf (stackPacked ((roots.inputs u).message 0 a.exec.first.block)))) := by
  let i := primary u
  let r := packedPolicies extra u i
  let s := stackOf (stackPacked ((roots.inputs u).message 0 a.exec.first.block))
  have low : IsLowB (Packed674.Machine.Sparse.logical s) := fun j _ => Packed674.Machine.Sparse.logical_low _ j
  have flag := (h.live i).bits.2.2
  have st := (h.live i).front.live_ok
  have route : r.grid = BEEP.Grid.dispatch u := rfl
  obtain ⟨t,hist,tr⟩ := h.valid.before.trail h.valid.ver
  rw [Chain.target,ite_eq_right (by decide)] at hist
  have prior := prior_of hist tr.len
  have fixed := starts h.valid roots tr route i rfl rfl low st
  obtain ⟨out,rep,ok⟩ := h.valid.phase flag (q := s) holds
  exact BEEP.Grid.finish (f := r.issue i) h.valid.clean (h.live i).live low st (valid_trace h.valid)
    (Wire.seed_run h.valid.seed h.valid.anchored).2.2.2 prior fixed rep ok

end
end Packed674.Machine.Packet

end ScopePackedBEEPGridGood

section ScopePackedHiddenPlans



namespace Packed674.Machine.Packet
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.Balanced
open Adaptive.DensePruning Finset PackedTable Table
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8000
attribute [local irreducible] keys Table.complete coordinates Plans.value risk

variable {a : Packet} {L : Log} {π : Proof}

theorem visible_loss (e : Roots a L) (h : a.Valid L π) (guard : highGuard π = true) :
    lossOf (univ.filter fun u : Assignment keys => ¬ Visible e (Table.complete L u)) ≤
      3 / 2^528 := by
  have hp : (0 : ℝ≥0) < Fintype.card (Assignment keys) := by exact_mod_cast Fintype.card_pos
  rw [lossOf,div_le_div_iff₀ hp (by positivity)]
  exact_mod_cast visible_count e h guard

theorem plans_visible (e : Roots a L) (h : a.Valid L π) (guard : highGuard π = true) (p : Plans)
    (budget : Plans.value p L + risk L + 3 / 2^528 < 1) :
    ∃ u : Assignment keys, Visible e (Table.complete L u) ∧
      (∀ i, (Future.book (p (Table.complete L u) i) L).failed = false) ∧
      ∀ k, ¬ MarkedFamily (coordinates (Table.complete L u) k) ∧
        ¬ Repeats 16 (coordinates (Table.complete L u) k) := by
  obtain ⟨u,miss,live,good⟩ := plans_outside p L _
    (lt_of_le_of_lt (add_le_add_right (visible_loss e h guard) _) budget)
  exact ⟨u,of_not_not fun bad => miss (mem_filter.mpr ⟨mem_univ _,bad⟩),live,good⟩

end
end Packed674.Machine.Packet

end ScopePackedHiddenPlans

section ScopePackedJointExtractPlan




namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm.X Lvm6 Lvm6.UnifiedPot Lvm6.Inner4Ary
open Lvm6.Inner4Ary.Whir4Ext Lvm6.Balanced Lvm6.Balanced.PackedTable Adaptive.DensePruning
open LeanVM.Parameters Polynomial Finset Table LatePoint
open Lvm.T Lvm.Nb Lvm6.CombinedCert
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 650000
attribute [local irreducible] keys PackedTable.projected Table.complete Plans.value risk policies packedPolicies

def jointPotential (extra : Chain.Extras) (additional : Log → ℝ≥0) (L : Log) : ℝ≥0 :=
  withDomain risk (Plans.value (policies (packedPolicies extra))) L +
    (if L = [] then 0 else 3 / 2^528) + additional L

def OpeningLaw (vk : Digest) (extra : Chain.Extras) (off : Log → Prop) (additional : Log → ℝ≥0) : Prop :=
  ∀ {L : Log} {c : Digest} {π : Proof} {a : Packet} (e : Packet.Roots a L) {book : Log → Ledger},
    additional L < 1 → ¬off L → LiveTranscript book L vk c π → a.Valid L π → Packet.Openings e extra

variable {vk c : Digest} {L : Log} {π : Proof} {extra : Chain.Extras}
    {off : Log → Prop} {additional : Log → ℝ≥0}

-- A first completion recovers the packet from the accepted transcript.
-- The packet fixes all three root prefixes. Choose a second completion
-- on which both the live plans and the hidden-coordinate bounds hold.
theorem joint_choice (opening : OpeningLaw vk extra off additional)
    (hl : L.length ≤ logCap) (hb : ¬ (BadOff L ∨ off L)) (hf : ¬ FullBad L)
    (hs : jointPotential extra additional L < 1)
    (hS : isS π = true) (hB : Cert.isB π = true) (flag : V.flagB = true)
    (guard : highGuard π = true) (front : Front.Accepted L vk c π) :
    ∃ (a : Packet) (e : Packet.Roots a L) (u : Assignment keys),
      Packet.Paid a L π vk c u extra ∧ Packet.Openings e extra ∧ Packet.Visible e u := by
  let p := policies (packedPolicies extra)
  have ne : L ≠ [] := by
    obtain ⟨_,_,_,_,_,_,_,_,hm,_⟩ := front.start
    intro he
    rw [he] at hm
    cases hm
  rw [jointPotential,withDomain,ite_eq_right ne,ite_eq_right ne] at hs
  have budget : Plans.value p L + risk L + 3 / 2^528 < 1 :=
    lt_of_le_of_lt (le_self_add) hs
  have other : additional L < 1 := lt_of_le_of_lt (le_add_self) hs
  have unique : (L.map Prod.fst).Nodup := of_not_not fun h => hf (.inl h)
  have certify (u : Assignment keys)
      (live : ∀ i, (Future.book (p (Table.complete L u) i) L).failed = false)
      (good : ∀ k, ¬ MarkedFamily (coordinates (Table.complete L u) k) ∧
        ¬ Repeats 16 (coordinates (Table.complete L u) k)) (i) :
      LiveTranscript (Future.book (p (Table.complete L u) i)) L vk c π :=
    ⟨hl,fun bad => hb (.inl bad),hf,unique,live i,front,⟨hS,hB,flag⟩,
      coordinates (Table.complete L u),fun k => (good k).2,fun k => (good k).1,
      fun l k hk => logged_coordinate l k hk L u,fun k => packed_list (good k).1 (good k).2⟩
  obtain ⟨u,live,good⟩ := all_plans p L (lt_of_le_of_lt le_self_add budget)
  have start := certify u live good (primary (Table.complete L u))
  obtain ⟨a,valid⟩ := start.packet
  obtain ⟨j₀,j₁,j₂,e₀,e₁,e₂⟩ := valid.root_entries
  let e : Packet.Roots a L := ⟨![j₀,j₁,j₂],e₀,e₁,e₂⟩
  have paths := opening e other (fun bad => hb (.inr bad)) start valid
  obtain ⟨v,vis,ok,gr⟩ := Packet.plans_visible e valid guard p budget
  exact ⟨a,e,Table.complete L v,⟨valid,certify v ok gr,gr,completed_points L v⟩,paths,vis⟩

end
end Packed674.Machine

end ScopePackedJointExtractPlan

section ScopePackedJointChargeLaw




namespace Packed674.Machine
open RecursionFast Lvm.FS Lvm.Bip Lvm6 Lvm6.UnifiedPot Lvm6.Inner4Ary.Whir4Ext
open Lvm6.Balanced.PackedTable Lvm6.Balanced.Table Finset Binding
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 600000
set_option exponentiation.threshold 1024
set_option linter.constructorNameAsVariable false
attribute [local irreducible] keys maskLimit risk policies packedPolicies Plans.value bindingCost

theorem joint_debit (L : Log) (q : ByteArray) :
    planDebit L q + risk L + 3 / 2^528 + (jointUnits L q : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 139 ≤
      (if L = [] then 0 else risk L) + (if L = [] then 0 else 3 / 2^528) +
      (if Quiet L q then maskRate L else 0) := by
  have cap := jointUnits_le L q
  by_cases ne : L = []
  · subst L
    rw [ite_eq_left rfl] at cap
    simp only [planDebit,ite_true,quiet_first,zero_add]
    apply le_trans _ (mask_min [])
    apply le_trans (add_le_add (add_le_add risk_initial le_rfl)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr cap) zero_le))
    rw [← NNReal.coe_le_coe]
    unfold ε4_nn
    norm_num [Inner4Ary.epsIBNum4_120]
  rw [ite_eq_right ne] at cap
  simp only [planDebit,ite_eq_right ne]
  by_cases eq : classify q = none
  · rw [ite_eq_left eq,jointUnits_none L eq,Nat.cast_zero,zero_mul,add_zero]
    exact le_of_eq (by ac_rfl)
  · rw [ite_eq_right eq,zero_add,ite_eq_left (merkle_quiet L eq)]
    refine add_le_add le_rfl (le_trans ?_ (mask_min L))
    apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr cap) zero_le)
    rw [← NNReal.coe_le_coe]
    unfold ε4_nn
    norm_num [Inner4Ary.epsIBNum4_120]

theorem joint_arithmetic (p x y a b r c z u m : ℝ≥0) (h : x + y + a + b ≤ r + c + m) :
    (p + x) * z + y * z + a * z + (u + b) * z ≤ (p + r + c + u + m) * z := by
  have h' := mul_le_mul_of_nonneg_right (add_le_add (le_refl (p+u)) h) (show 0 ≤ z from zero_le)
  convert h' using 1 <;> ring

theorem joint_release_arithmetic (s₁ p q e r c z s u : ℝ≥0)
    (hp : s₁ ≤ (p + q + e) * z) (hrel : s + e * z ≤ u * z) :
    s₁ + r * z + c * z + s ≤ (p + r + c + u + q) * z := by
  calc s₁ + r * z + c * z + s
      ≤ (p + q + e) * z + r * z + c * z + s :=
        add_le_add (add_le_add (add_le_add hp le_rfl) le_rfl) le_rfl
    _ = (p + r + c + q) * z + (s + e * z) := by ring
    _ ≤ (p + r + c + q) * z + u * z := add_le_add le_rfl hrel
    _ = (p + r + c + u + q) * z := by ring

theorem jointLaw (extra : Chain.Extras) (retro : Log → Prop) (hr : RetroLaw retro) :
    MaskLaw (jointPotential extra (bindingCost retro)) where
  empty := by
    rw [jointPotential,withDomain,Plans.zero _ _ (by simp),bindingCost]
    simp [ragNot_badTop28_nil,hr.empty,bankMchg_nil]
  step := by
    intro L q hl hb hs hf
    let r := packedPolicies extra
    have hc : bindingCost retro L < 1 := lt_of_le_of_lt le_add_self hs
    have mean : ∑ d : Digest, risk (L ++ [(q,d)]) = risk L * 2^256 := by
      rw [← risk_step L q hf,mul_comm _ ((2:ℝ≥0)^256),mul_inv_cancel_left₀ (by positivity)]
    have flat : ∑ _ : Digest, (3 / 2^528 : ℝ≥0) = (3 / 2^528 : ℝ≥0) * 2^256 := by
      rw [sum_const,card_univ,fintype_card_digest,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_comm]
    apply le_trans (b := ∑ d : Digest, (Plans.value (policies r) (L ++ [(q,d)]) +
      risk (L ++ [(q,d)]) + 3 / 2^528 + bindingCost retro (L ++ [(q,d)])))
    · apply sum_le_sum
      intro d _
      unfold clean
      split
      · exact zero_le
      · simp [jointPotential,withDomain,r]
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,mean,flat]
    have hp := plans_step_mc r (fun u => packedPolicies_excess_le extra u L q) hb hf
    by_cases hne : L = []
    · have hdm : planDebitMc L q = planDebit L q := by simp [planDebitMc, planDebit, hne]
      rw [hdm] at hp
      apply le_trans (add_le_add (add_le_add (add_le_add hp le_rfl) le_rfl)
        (binding_step hr hl hb hc hf))
      exact joint_arithmetic _ _ _ _ _ _ _ _ _ _ (joint_debit L q)
    · by_cases heq : classify q = none
      · have hrel := binding_step_release hr hl hb hc hf heq
        have hdeb : planDebitMc L q ≤ (if Quiet L q then maskRate L else 0) + logExcess L := by
          simp only [planDebitMc, ite_eq_right hne, ite_eq_left heq]
          split_ifs <;> [exact le_rfl; exact zero_le]
        have hp' : ∑ d : Digest, Plans.value (policies r) (L ++ [(q,d)]) ≤
            (Plans.value (policies r) L + (if Quiet L q then maskRate L else 0) + logExcess L) * 2^256 := by
          refine hp.trans (mul_le_mul_of_nonneg_right ?_ zero_le)
          rw [add_assoc]; exact add_le_add le_rfl hdeb
        have hj := joint_release_arithmetic
          (∑ d : Digest, Plans.value (policies r) (L ++ [(q,d)]))
          (Plans.value (policies r) L)
          (if Quiet L q then maskRate L else 0)
          (logExcess L)
          (risk L)
          (3 / 2^528 : ℝ≥0)
          ((2 : ℝ≥0) ^ 256)
          (∑ d : Digest, bindingCost retro (L ++ [(q,d)]))
          (bindingCost retro L)
          hp' hrel
        simpa only [jointPotential, withDomain, ite_eq_right hne, r] using hj
      · have hdm : planDebitMc L q = planDebit L q := by simp [planDebitMc, planDebit, hne, heq]
        rw [hdm] at hp
        apply le_trans (add_le_add (add_le_add (add_le_add hp le_rfl) le_rfl)
          (binding_step hr hl hb hc hf))
        exact joint_arithmetic _ _ _ _ _ _ _ _ _ _ (joint_debit L q)

end
end Packed674.Machine

end ScopePackedJointChargeLaw

section ScopePackedJointExtractCore



namespace Packed674.Machine
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Lvm6.V Lvm6.Subfield32.Fast Lvm6.Subfield32.Snd LeanVM.Parameters
open PackedTable Table
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 9000
attribute [local irreducible] keys Table.complete coordinates policies packedPolicies packedProgram

def Eligibility (vk : Digest) (extra : Chain.Extras) : Prop :=
  ∀ {L : Log} {π : Proof} {c : Digest} {a : Packet} {u : Assignment keys},
    Packet.Paid a L π vk c u extra → ∀ e : Packet.Roots a L, Packet.Openings e extra →
    Packed674.Unified.Terminal.Grid.good Packed674.Unified.Terminal.liveLay (hdrView P17B (hdrBytesB a.front))
      (Packed674.Machine.Sparse.logical (stackOf (stackPacked ((e.inputs u).message 0 a.exec.first.block))))

end
end Packed674.Machine

end ScopePackedJointExtractCore

section ScopePackedOpenTree





namespace Packed674.Binding
open RecursionFast Lvm Lvm.FS Lvm.Bip Multiproof.TruncatedMerkle Machine Machine.Chain BEEP Layer Finset
open scoped NNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
variable {L pre tail t : Log} {q : ByteArray} {a root : Digest} {k : Fin 3} {i : Nat}
    {req : Request} {v : Proof} {initial : Digest × Array Packed674.Sample} {c w : Wire.Cursor}
    {j : Fin L.length}


def extra : Extras := fun k pre _ => exceptions (tree k) pre

theorem prefix_cut (clean : ¬FullBad L) (dh : DrawHistory L v k req t)
    (seed : Seeded L k initial c w) (atSeed : At L v (seedIndex k+30) w.st)
    (entry : RootEntry (tree k) L initial.1 j)
    {d : Digest} (draw : (req.query,d) ∈ L) :
    j.val+1 ≤ (drawPrefix L req).length := by
  obtain ⟨xs,ys,e⟩ := List.append_of_mem draw
  rw [← List.singleton_append,← List.append_assoc] at e
  rw [drawPrefix_eq clean e]
  have hist := dh.hist.prefix clean e
  rw [List.append_assoc] at e
  obtain ⟨_,eq⟩ := frozen_draw clean dh seed atSeed entry e hist
  have h := congrArg List.length eq
  rw [frozenPrefix,List.length_take,List.length_take] at h
  omega

theorem bind_tree (clean : ¬FullBad L) (safe : ¬Packed674.Late.Bad L)
    (cap : L.length ≤ logCap) (dh : DrawHistory L v k req t)
    (seed : Seeded L k initial c w) (atSeed : At L v (seedIndex k+30) w.st)
    (entry : RootEntry (tree k) L initial.1 j)
    (top : ¬ragBadTop28 L) (no : ¬retro L) :
    Packet.Bound L k initial.1 req (L.take (j.val+1)) extra := by
  have sub : List.IsPrefix (drawPrefix L req) L := List.takeWhile_prefix _
  constructor
  · apply exceptions_le_truncHitWeight
    obtain ⟨ys,he⟩ := sub
    exact ragNot_badTop28_of_append (he.symm ▸ top)
  · intro last ps _ run _ p _ miss row op
    obtain ⟨d,draw,pay⟩ := paid_draw run
    have le := prefix_cut clean dh seed atSeed entry draw
    have hp : p.val < (tree k).count := op.1
    refine ⟨op.freeze entry.early ?_,unique_cut le sub clean hp miss initial.1⟩
    intro s i eq pos late
    obtain ⟨q,a,node,mem,absent,short,key⟩ := late_request le sub clean top hp miss eq pos late
    have hi : i < 2*(tree k).count := by
      rw [← eq]
      exact lt_of_le_of_lt (Nat.div_le_self _ _) ((tree k).leaf_range p.val hp).2
    exact no (admit_late clean safe cap dh seed atSeed entry draw pay pos hi node mem absent short key)

end
end Packed674.Binding

end ScopePackedOpenTree
