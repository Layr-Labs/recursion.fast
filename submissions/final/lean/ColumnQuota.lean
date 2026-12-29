import ColumnHistory
import ColumnRouting
import ColumnCandidates

/-! ## Soundness -/

section
open scoped Classical

namespace Packed674.Columns14
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Lvm6.Subfield32.Fast LeanVM.Parameters Lvm6.UnifiedPot
open Machine Unified.Terminal Unified.Emit Lvm.Bip Lvm.FS Lvm6.Inner4Ary.Whir4Ext
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 30000
set_option linter.constructorNameAsVariable false
attribute [local irreducible] Policy.potential bindingCost Input.beforeEmit semXIR PackedTable.keys Balanced.Table.complete Input.AllVisible

open Lvm6.Balanced.PackedTable Lvm6.Balanced.Table LeanVM.Protocol.Whir
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir

theorem Receipt.nonempty {L : Log} {vk c : Digest} {pi : Proof} (h : Receipt L vk c pi) :
    L ≠ [] := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,q,_⟩ := h
  exact List.ne_nil_of_mem q

def Selected (e : Policy.Events) (L : Log) (u : Assignment keys) : Prop :=
  (∀ i, (Future.book (Policy.plans e (Table.complete L u) i) L).failed = false) ∧
  Domain.Good (Table.complete L u)

def RowsRecovered (L : Log) (pi : Proof) : Prop :=
  ∃ (front : Proof) (T₀ T₁ T₂ : Tup E2 4) (exec : BEEP.Execution),
    Front.expand pi = some front ∧
    Grid.Compact.good Compact.columns liveLay (hdrView P17B (hdrBytesB front))
      (recover (extend (extract T₀))) ∧ Input.Facts pi L exec T₀ T₁ T₂

theorem recovered_of_rows (e : Policy.Events) (vk : Digest)
    (rows : ∀ L c pi, L.length ≤ logCap → ¬ (BadOff L ∨ Packed674.Late.Bad L) →
      ¬ FullBad L → isS pi = true → Cert.isB pi = true → V.flagB = true → Executed L vk c pi →
      ∃ a : ∀ k, Input.Visibility L pi k,
        (bindingCost Binding.retro L < 1 → ∀ u, Input.AllVisible a u → Selected e L u → RowsRecovered L pi)) :
    Recovered (fun L => BadOff L ∨ Packed674.Late.Bad L)
      (Policy.potential e (bindingCost Binding.retro)) vk := by
  intro L c pi cap no clean budget signed tagged flag ok
  obtain ⟨a,run⟩ := rows L c pi cap no clean signed tagged flag (ok.executed clean)
  obtain ⟨cost,u,outside,live,good⟩ := Policy.choose (e := e) (L := L) ok.nonempty budget _ (Input.visibility_loss a ok.2.1)
  have vis : Input.AllVisible a u := by
    by_contra h
    apply outside
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _,h⟩
  obtain ⟨front,T₀,T₁,T₂,exec,expanded,valid,facts⟩ := run cost u vis ⟨live,good⟩
  exact ⟨front,T₀,expanded,valid,facts.first.degree,
    fun dom => facts.run ok.1 (List.length_pos_iff.mpr ok.nonempty) clean dom⟩

end Packed674.Columns14

end

/-! ## Scheduled -/

section
namespace Packed674.Columns14.Policy
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm6 Lvm6.Balanced
open Machine Layer PackedTable Table Adaptive.DensePruning LeanVM.Parameters Polynomial
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
attribute [local irreducible] keys Table.complete coordinates issue

variable {L : Log} {k : Fin 3} {v : Wire.State} {b : BEEP.Block} {W : BEEP.Weight}
  {P : E2[X]} {u : Assignment keys} {r : Route} {j : Fin L.length}

structure Posted (r : Route) (u : Assignment keys) (L : Log) (j : Fin L.length)
    (k : Fin 3) (v : Wire.State) (b : BEEP.Block) (W : BEEP.Weight) : Prop where
  root : RootEntry (tree k) L v.1.1 j
  seeded : ∃ c : Packed674.Wire.Cursor, ∃ t,
    c.k + 40 ≤ c.pi.size ∧ ¬ IsMerkleSize b.seed.query.size ∧
    b.seed.query = Wire.seedQuery c ∧ Wire.seedRoot c = v.1.1 ∧
    History L b.seed.query t ∧ t.length = seedAt k
  rounds : ∃ c d : Packed674.Wire.Cursor, ∃ ss t,
    c.pending = .empty ∧ b.Layout L c d ss ∧ History L b.first.segment.query t ∧
    t.length = blockAt k ∧ ∀ i, ∀ hr : ¬ Repeats 16 (coordinates u k),
      Seed.Reads (coordinates u k) (r.feed u i k) b.first.segment.query t
        (Seed.initialLayer k (coordinates u k) (rowsBefore L k (j.val+1) v.1.1)
          W v.2.1.toE2 b.first.data.cs (chartAt u k i hr)) b.first.data.cs L

theorem Posted.assigned (h : Posted r u L j k v b W) (clean : ¬FullBad L)
    (good : Domain.Good u) (R : ↥(Charts.choices (coordinates u k))) :
    let hr := good.2.2.2 k
    let i := (mask_slot k hr).some R
    let data := rowsBefore L k (j.val+1) v.1.1
    Seed.JointAssigned (coordinates u k) data L (plans r.events u i)
      (Seed.initialLayer k (coordinates u k) data W v.2.1.toE2 b.first.data.cs R.val) b := by
  let hr := good.2.2.2 k
  let i := (mask_slot k hr).some R
  let g := issue r.events u i
  obtain ⟨c,t,size,sep,query,root,hist,len⟩ := h.seeded
  have entry := h.root
  rw [← root] at entry
  have seed := Seed.planned_joint_seed u clean size sep query hist entry rfl
    ⟨u,good,rfl⟩ hr R g (fun pre => r.seed u i k pre _ _ len)
  rw [root] at seed
  obtain ⟨a,d,ss,t',empty,layout,walk,count,ready⟩ := h.rounds
  have post := r.posts u i k
  rw [← count] at post
  have reads := ready i hr
  simp only [i,chartAt_slot] at reads
  exact ⟨seed,Seed.rounds_assigned _ clean empty layout walk post reads⟩

theorem Posted.recover (h : Posted r (Table.complete L u) L j k v b W)
    (sel : Selected r.events L u) (clean : ¬FullBad L)
    (eq : Seed.Equations L k v b W P) (deg : P.natDegree ≤ Seed.degree k)
    (large : Seed.threshold k + 21 ≤
      (sites k (L.take (j.val+1)) v.1.1 (coordinates (Table.complete L u) k) b.challenges P).card)
    (visible : Packet.HiddenOK k (L.take (j.val+1)) L v.1.1 (Table.complete L u) b P) :
    let x := coordinates (Table.complete L u) k
    let T := Seed.select x (rowsBefore L k (j.val+1) v.1.1) b.first.data.cs
    W T = v.2.1.toE2 ∧ Input.Matches k L (L.take (j.val+1)) v.1.1 b.challenges P T x := by
  let a := Table.complete L u
  let hr := sel.2.2.2.2 k
  let ix (R : Finset (Position k)) : Fin (maskLimit a) :=
    if e : R ∈ Charts.choices (coordinates a k) then (mask_slot k hr).some ⟨R,e⟩ else primary a
  refine Seed.recover_rows eq deg clean (completed_points L u k) hr large visible
    (fun R => plans r.events a (ix R)) (fun R _ => sel.1 _) ?_
  intro R mem
  rw [show ix R = (mask_slot k hr).some ⟨R,mem⟩ by unfold ix; exact dite_eq_left mem]
  exact h.assigned clean sel.2 ⟨R,mem⟩

end
end Packed674.Columns14.Policy

end

/-! ## Quota -/

section
namespace Packed674.Columns14.Policy
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm6 Lvm6.Balanced
open Machine Layer PackedTable Table Adaptive.DensePruning LeanVM.Parameters Polynomial
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
attribute [local irreducible] keys Table.complete coordinates issue

open Finset Machine.Future

/-- A draw uses the primary plan. Its exceptions are charged to the
truncated Merkle hits already present when the ticket was requested. -/
theorem quota {e : Events} {u : Assignment keys} {L pre tail t : Log}
    {k : Fin 3} {state a last : Digest} {nonce : ByteArray} {ps : List Nat}
    (clean : ¬FullBad L) (sel : Selected e L u)
    (hist : History L (digestBytes state ++ nonce) t) (len : t.length = drawAt k)
    (sep : ¬ IsMerkleSize (digestBytes state ++ nonce).size)
    (eq : L = (pre ++ [(digestBytes state ++ nonce,a)]) ++ tail)
    (draw : (Reader.draw (tree k) state nonce).runLog L = some (some (ps,last)))
    (S : Finset (Position k)) (extra : Finset Nat)
    (small : extra.card ≤ Binding.truncHitWeight (tree k).idx pre)
    (posted : e.sites (Table.complete L u) k pre (digestBytes state ++ nonce) t = S.image Fin.val ∪ extra)
    (covered : ∀ j ∈ ps, j ∈ S.image Fin.val ∪ extra) :
    Seed.threshold k + 21 ≤ S.card := by
  let v := Table.complete L u
  let i := primary v
  let p := plans e v i
  have live : (book p L).failed = false := sel.1 i
  obtain ⟨ne,issued⟩ := hist.issued clean (issue e v i) eq sep
  rw [show i = primary v from rfl,draw_hit e v k pre t _ len,posted] at issued
  have miss : (S \ ((List.finRange _).filter (fun _ => true)).toFinset).card ≤ slack (tree k) := by
    have sub : S ⊆ ((List.finRange _).filter (fun _ => true)).toFinset :=
      fun j _ => List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_finRange _,rfl⟩)
    rw [sdiff_eq_empty_iff_subset.mpr sub,card_empty]; exact Nat.zero_le _
  rw [eq] at clean draw live
  fin_cases k
  · exact (Draw.draw_quota (p := p) S extra _ small _ miss ne clean live draw issued covered).1
  · exact (Future.draw_quota (p := p) (k := 1) S extra _ small _ miss ne clean live draw issued covered).1
  · exact (Future.draw_quota (p := p) (k := 2) S extra _ small _ miss ne clean live draw issued covered).1

end
end Packed674.Columns14.Policy

end
