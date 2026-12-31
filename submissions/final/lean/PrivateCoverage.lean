import PrivateBind
import PrivatePost
namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Recovery Columns14
open scoped Classical
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 1300000
section
variable {l : Layer} {root : Digest} {L : Log} {cs : Array (FE2 × FE2)} {poly : Array FE2}
    {ps : List Nat} {u : Wire.Cursor} {rows out : Array Sample}
theorem trial_evidence_in (ev : Columns14.Trial.Evidence l root L cs poly ps u rows out) :
    ∀ s ∈ rows.toList, s ∈ out.toList := by
  induction ev with
  | done => exact fun _ h => h
  | step _ _ _ _ ih => exact fun s h => ih _ (collect_mem s h _ _)

theorem trial_evidence_at (ev : Columns14.Trial.Evidence l root L cs poly ps u rows out) (p : Nat) (hp : p ∈ ps) :
    ∃ x row c c', (l.point p).runLog L = some x ∧ Wire.readRow l cs poly x c = some (row,c') ∧
      l.trial_Opened root L p row ∧ ∀ s ∈ (Wire.collect l cs x row #[]).toList, s ∈ out.toList := by
  induction ev with
  | done => simp at hp
  | step pt read opened rest ih =>
    rcases List.mem_cons.mp hp with rfl | hp
    · refine ⟨_,_,_,_,pt,read,opened,fun s hs => trial_evidence_in rest s ?_⟩
      unfold Wire.collect at hs ⊢
      split <;> simp_all
    · exact ih hp

end
theorem trial_sampled {k : Fin 3} {root : Digest} {L : Log} {cs : Array (FE2 × FE2)} {poly : Array FE2}
    {ps : List Nat} {u : Wire.Cursor} {rows out : Array Sample}
    (x : JointDomain.Position k → Word) (P : E2[X])
    (consistent : ∀ j : JointDomain.Position k, ∀ z, ((tree k).point j.val).runLog L = some z → z = (x j).toNat)
    (ev : Columns14.Trial.Evidence (tree k) root L cs poly ps u rows out)
    (early : tree k ≠ .last → ∀ s ∈ out.toList, s.target.toE2 = P.eval s.z.toE2)
    (last : tree k = .last → ∀ z, (eval132 z poly).toE2 = P.eval (Quad.C z.toBF64)) :
    ∀ j : JointDomain.Position k, j.val ∈ ps → ∃ row,
      (tree k).trial_Opened root L j.val row ∧ RowFold.result (x j) cs row = P.eval (embed (x j)) := by
  intro j hj
  obtain ⟨z,row,c,c',pt,read,opened,mem⟩ := trial_evidence_at ev _ hj
  refine ⟨row,opened,?_⟩
  have hz : (⟨z.toUInt64⟩ : FK) = RowFold.pointK (x j) := by
    rw [consistent j z pt]
    simp [RowFold.pointK,Nat.toUInt64]
  by_cases h : tree k = .last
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

variable {k : Fin 3} {L : Log}
theorem trial_positions_bound {root : Digest} {cs : Array (FE2 × FE2)} {poly : Array FE2} {ps : List Nat}
    {u : Wire.Cursor} {rows out : Array Sample} (ev : Columns14.Trial.Evidence (tree k) root L cs poly ps u rows out) :
    ∀ i ∈ ps, i < JointDomain.domainSize k := by
  induction ev with
  | done => simp
  | @step p ps _ _ _ _ row _ _ _ op _ ih =>
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hm
    · exact lt_of_lt_of_eq op.1 (by fin_cases k <;> decide)
    · exact ih _ hm

end
end Packed674.Machine
/-! ## Coverage -/

section
namespace Packed674.Columns14.SharedChain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Layer
open Machine.Chain (piece queryAt queryAt_mem samplesAt seedFeed drawsAt seedBuffer)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
open Packed674.Wire Recovery Adaptive PackedTable Table Polynomial
open Machine.Chain (through through_history four)
open Machine.Chain (Four replayFour summary blockLog_history replayFour_eq)
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Finset
open Machine.Chain (drawPast drawPrefix drawPrefix_eq)



variable {L t : Log} {v : Proof} {k : Fin 3} {req : Request} {u : Assignment JointDomain.keys}
    {initial : Digest × Array Packed674.Sample} {c w : Cursor} {j : Fin L.length}

private theorem logged_points (L : Log) (u : Assignment JointDomain.keys) (k : Fin 3) :
    ∀ j : JointDomain.Position k, ∀ z, ((tree k).point j.val).runLog L = some z →
      z = (JointDomain.coordinates (Table.complete L u) k j).toNat := by
  intro j z log
  exact (JointDomain.logged_coordinate (tree k) k (by fin_cases k <;> decide) L u j z log).symm

attribute [local irreducible] Table.complete JointDomain.coordinates JointDomain.Replay.drawSites
theorem DrawHistory.coverage {vk : Digest} (h : DrawHistory L v k req t) (clean : ¬FullBad L)
    (sel : JointDomain.Selected (JointDomain.Replay.route vk).events L u)
    (seed : BEEP.TrialProof.Seeded L k initial c w) (a : At L v (JointDomain.seedAt k+30) w.st)
    (entry : TrialRoot (tree k) L initial.1 j)
    {cs : Array (FE2 × FE2)} (cap : Captured L v (JointDomain.blockAt k) cs) (P : E2[X])
    (fixed : ∀ pre tail, L = pre ++ tail → History pre req.query t →
      JointDomain.Replay.polynomials (Table.complete L u) k pre t = P)
    (bd : Bound L k initial.1 req (L.take (j.val+1)) JointBinding.extra)
    {poly : Array FE2} {out : Array Packed674.Sample} {last : Cursor}
    (auth : Trial.AuthAt L (tree k) initial.1 cs poly req out last)
    (early : tree k ≠ .last → ∀ s ∈ out.toList, s.target.toE2 = P.eval s.z.toE2)
    (finalEq : tree k = .last → ∀ z, (eval132 z poly).toE2 = P.eval (Quad.C z.toBF64)) :
    JointDomain.Seed.threshold k + 21 ≤
      (trial_sites k (L.take (j.val+1)) initial.1 (JointDomain.coordinates (Table.complete L u) k) cs P).card := by
  obtain ⟨ps,z,draw,len,ev⟩ := auth.draw
  have evidence := ev
  let x := JointDomain.coordinates (Table.complete L u) k
  let S := trial_sites k (L.take (j.val+1)) initial.1 x cs P
  let extraSet := JointBinding.extra k (drawPrefix L req) initial.1
  have trial_sampled := Machine.trial_sampled x P (logged_points L u k) evidence early finalEq
  have bound := trial_positions_bound evidence
  have anchor : Anchored L req.state := ⟨_,auth.anchor.extend _,auth.mem⟩
  have covered : ∀ p ∈ ps, p ∈ S.image Fin.val ∪ extraSet := by
    intro p hp
    by_cases ex : p ∈ extraSet
    · exact mem_union_right _ ex
    let i : JointDomain.Position k := ⟨p,bound p hp⟩
    obtain ⟨row,op,eq⟩ := trial_sampled i hp
    obtain ⟨opened,clear⟩ := bd.paths anchor draw len i hp ex row op
    exact mem_union_left _ (mem_image.mpr ⟨i,mem_filter.mpr
      ⟨mem_univ _,row,clear.row opened,eq⟩,rfl⟩)
  obtain ⟨d,mem,_⟩ := paid14 draw
  obtain ⟨pre,tail,eq⟩ := List.append_of_mem mem
  rw [← List.singleton_append,← List.append_assoc] at eq
  have sep : ¬ IsMerkleSize req.query.size := by
    rw [Request.query,ByteArray.size_append,
      show (digestBytes req.state).size = 32 from req.state.size_toArray,Request.nonce,ByteArray.size_extract]
    intro hm
    have := hm.gt_request
    omega
  have preEq := drawPrefix_eq clean eq
  refine JointDomain.quota clean sel h.hist h.len sep eq draw S extraSet ?_ ?_ covered
  · rw [← preEq]; exact bd.small
  obtain ⟨s,tr⟩ := h.past
  have hist := h.hist.prefix clean eq
  obtain ⟨q,hq⟩ := h.prev pre hist
  rw [List.append_assoc] at eq
  have hp := fixed _ _ eq hist
  have hr := tr.rootAt clean (draw_late k).1 seed a eq hq
  have hf := tr.frozen clean (draw_late k).1 seed a eq hq entry
  have hc := tr.challengesAt (draw_late k).2 cap
  change JointDomain.Replay.drawSites (Table.complete L u) k pre req.query t = _
  unfold JointDomain.Replay.drawSites
  dsimp only
  rw [hf,hr,hc,hp]
  unfold extraSet
  rw [preEq]; rfl
end
end Packed674.Columns14.SharedChain

end

/-! ## LayerRecovery -/

section
namespace Packed674.Columns14.SharedChain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open Machine BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Layer
open Machine.Chain (piece queryAt queryAt_mem samplesAt seedFeed drawsAt seedBuffer)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
open Packed674.Wire Recovery Adaptive PackedTable Table Polynomial
open Machine.Chain (through through_history four)
open Machine.Chain (Four replayFour summary blockLog_history replayFour_eq)
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Finset
open JointBinding JointLedger Multiproof.TruncatedMerkle
open scoped NNReal
variable {L t : Log} {v π : Proof} {k : Fin 3} {req : Request} {u : Assignment JointDomain.keys}
    {st : Packed674.Wire.State} {c w : Cursor} {j : Fin L.length} {b : BEEP.Block} {W : Weight}

def selectedMessage (u : Assignment JointDomain.keys) (k : Fin 3) (L : Log) (j : Fin L.length)
    (root : Digest) (b : BEEP.Block) :=
  JointDomain.Seed.select (JointDomain.coordinates (Table.complete L u) k) (JointDomain.Seed.rowsBefore L k (j.val+1) root) b.first.data.cs

attribute [local irreducible] JointDomain.Replay.route Table.complete JointDomain.coordinates trial_sites JointDomain.Replay.drawSites JointLedger.bindingCost
theorem DrawHistory.recover {vk : Digest} (h : DrawHistory L v k req t) (clean : ¬FullBad L)
    (safe : ¬Packed674.JointLate.Bad L) (size : L.length ≤ logCap)
    (cost : JointLedger.bindingCost privateRetro L < 1) (sel : JointDomain.Selected (JointDomain.Replay.route vk).events L u)
    (seed : BEEP.TrialProof.Seeded L k st.1 c w) (a : At L v (JointDomain.seedAt k+30) w.st)
    (posted : JointDomain.Posted (JointDomain.Replay.route vk) (Table.complete L u) L j k st b W)
    (cap : Captured L v (JointDomain.blockAt k) b.challenges) (P : E2[X])
    (fixed : ∀ pre tail, L = pre ++ tail → History pre req.query t →
      JointDomain.Replay.polynomials (Table.complete L u) k pre t = P)
    {poly high : Array FE2} {out : Array Packed674.Sample} {last : Cursor}
    (auth : Trial.AuthAt L (tree k) st.1.1 b.challenges poly req out last)
    (early : tree k ≠ .last → ∀ s ∈ out.toList, s.target.toE2 = P.eval s.z.toE2)
    (finalEq : tree k = .last → ∀ z, (eval132 z poly).toE2 = P.eval (Quad.C z.toBF64))
    (eq : JointDomain.Seed.Equations L k st b W P)
    (rootBytes : JointInput.RootBytes k π st.1.1) (highBytes : PolyLog.Source k π L high)
    (lo : Nat → E2) (repr : Input.polynomial k lo (highE high) = P)
    (visible : JointDomain.HiddenOK k (L.take (j.val+1)) L st.1.1 (Table.complete L u) b P) :
    let T := selectedMessage u k L j st.1.1 b
    W T = st.2.1.toE2 ∧ Input.TrialLayerFacts π L k b high P T := by
  have good : ¬(ragBadTop28 L ∨ privateRetro L) := by
    intro bad
    rw [JointLedger.bindingCost,ite_eq_left bad] at cost
    exact lt_irrefl _ cost
  have bd := bind_tree clean safe size h seed a posted.root (fun bad => good (.inl bad))
    (fun bad => good (.inr bad))
  have large := h.coverage clean sel seed a posted.root cap P fixed bd auth early finalEq
  have deg := JointDomain.Seed.fits k lo (highE high)
  rw [repr] at deg
  obtain ⟨value,matched⟩ := posted.recover sel clean eq deg large visible
  exact ⟨value,j,_,_,rootBytes,highBytes,posted.root,matched⟩
end
end Packed674.Columns14.SharedChain

end
