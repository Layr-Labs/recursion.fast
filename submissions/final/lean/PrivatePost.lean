import PrivateQuota
import PrivateTrail
/-! ## Scheduled -/

section
namespace Packed674.Columns14.JointDomain
open RecursionFast Lvm Lvm.FS Lvm.Bip Lvm6 Lvm6.Balanced
open Machine Layer PackedTable Table Adaptive.DensePruning LeanVM.Parameters Polynomial
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
attribute [local irreducible] keys Table.complete issue

variable {L : Log} {k : Fin 3} {v : Wire.State} {b : BEEP.Block} {W : BEEP.Weight}
  {P : E2[X]} {u : Assignment keys} {r : Route} {j : Fin L.length}

theorem Good.repeats {u : Assignment keys} (good : Good u) (k : Fin 3) :
    ¬ Repeats 16 (coordinates u k) := by
  obtain ⟨a,b,c⟩ := few good
  fin_cases k
  · exact a
  · exact b
  · exact c

structure Posted (r : Route) (u : Assignment keys) (L : Log) (j : Fin L.length)
    (k : Fin 3) (v : Wire.State) (b : BEEP.Block) (W : BEEP.Weight) : Prop where
  root : TrialRoot (tree k) L v.1.1 j
  seeded : ∃ c : Packed674.Wire.Cursor, ∃ t,
    c.k + 40 ≤ c.pi.size ∧ ¬ IsMerkleSize b.seed.query.size ∧
    b.seed.query = Wire.seedQuery c ∧ Wire.seedRoot c = v.1.1 ∧
    History L b.seed.query t ∧ t.length = seedAt k
  rounds : ∃ c d : Packed674.Wire.Cursor, ∃ ss t,
    c.pending = .empty ∧ b.Layout L c d ss ∧ History L b.first.segment.query t ∧
    t.length = blockAt k ∧ ∀ i, ∀ hr : ¬ Repeats 16 (coordinates u k),
      Seed.Reads (coordinates u k) (r.feed u i k) b.first.segment.query t
        (Seed.initialLayer k (coordinates u k) (Seed.rowsBefore L k (j.val+1) v.1.1)
          W v.2.1.toE2 b.first.data.cs (Seed.chartAt u k i hr)) b.first.data.cs L

theorem Posted.assigned (h : Posted r u L j k v b W) (clean : ¬FullBad L)
    (good : Good u) (R : ↥(Charts.choices (coordinates u k))) :
    let hr := good.repeats k
    let i := (Seed.mask_slot k hr).some R
    let data := Seed.rowsBefore L k (j.val+1) v.1.1
    Seed.JointAssigned (coordinates u k) data L (plans r.events u i)
      (Seed.initialLayer k (coordinates u k) data W v.2.1.toE2 b.first.data.cs R.val) b := by
  let hr := good.repeats k
  let i := (Seed.mask_slot k hr).some R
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
  simp only [i,Seed.chartAt_slot] at reads
  exact ⟨seed,Seed.rounds_assigned _ clean empty layout walk post reads⟩

theorem Posted.recover (h : Posted r (Table.complete L u) L j k v b W)
    (sel : Selected r.events L u) (clean : ¬FullBad L)
    (eq : Seed.Equations L k v b W P) (deg : P.natDegree ≤ Seed.degree k)
    (large : Seed.threshold k + 21 ≤
      (trial_sites k (L.take (j.val+1)) v.1.1 (coordinates (Table.complete L u) k) b.challenges P).card)
    (visible : HiddenOK k (L.take (j.val+1)) L v.1.1 (Table.complete L u) b P) :
    let x := coordinates (Table.complete L u) k
    let T := Seed.select x (Seed.rowsBefore L k (j.val+1) v.1.1) b.first.data.cs
    W T = v.2.1.toE2 ∧ Input.TrialMatches k L (L.take (j.val+1)) v.1.1 b.challenges P T x := by
  let a := Table.complete L u
  let hr := sel.2.repeats k
  let ix (R : Finset (Position k)) : Fin (maskLimit a) :=
    if e : R ∈ Charts.choices (coordinates a k) then (Seed.mask_slot k hr).some ⟨R,e⟩ else primary a
  refine Seed.recover_rows eq deg clean (fun j z h => (logged_coordinate (tree k) k (by fin_cases k <;> decide) L u j z h).symm) hr large visible
    (fun R => plans r.events a (ix R)) (fun R _ => sel.1 _) ?_
  intro R mem
  rw [show ix R = (Seed.mask_slot k hr).some ⟨R,mem⟩ by unfold ix; exact dite_eq_left mem]
  exact h.assigned clean sel.2 ⟨R,mem⟩

end
end Packed674.Columns14.JointDomain

end


section
namespace Packed674.Columns14.SharedChain
open RecursionFast Lvm Lvm.FS Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.Balanced
open PackedTable Table
open Machine BEEP Machine.Future Adaptive.DensePruning LeanVM.Parameters Layer
open Machine.Chain (piece queryAt queryAt_mem samplesAt drawsAt seedBuffer)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
variable {L : Log} {v : Proof} {k : Fin 3} {j : Fin L.length}
theorem post_layer {seedCur endSeed cur last : Packed674.Wire.Cursor} {b : BEEP.Block}
    {st : Packed674.Wire.State} {u : Assignment JointDomain.keys} {r : JointDomain.Route}
    (clean : ¬FullBad L) (ver : (piece v (span 1)).data.getD 7 0 = 3)
    (hv : 15080 ≤ v.size) (seed : BEEP.TrialProof.Seeded L k (st.1.1,st.1.2) seedCur endSeed)
    (pin : b.seed.query = Packed674.Wire.seedQuery seedCur)
    (seedAt : At L v (JointDomain.seedAt k+30) endSeed.st)
    (foldAt : At L v (JointDomain.blockAt k) cur.st) (empty : cur.pending = .empty)
    {ss : Array Packed674.Sample} {y : FE2} (fold : BEEP.TrialProof.Folded L k st cur last b ss y)
    (entry : TrialRoot (tree k) L st.1.1 j)
    (f : Log → Weight × E2) (W : Weight)
    (feed : ∀ i, r.feed u i k = JointDomain.Replay.seedFeed (JointDomain.coordinates u k) (JointDomain.seedAt k) (JointDomain.Replay.layerBase i k f))
    (readSamples : ∀ t, Trail L v t (JointDomain.blockAt k) cur.st →
      samplesAt t (JointDomain.seedAt k) = st.1.2)
    (value : ∀ t, Trail L v t (JointDomain.blockAt k) cur.st → History L b.first.segment.query t →
      f t = (W,st.2.1.toE2)) : JointDomain.Posted r u L j k st b W := by
  have layout := fold.layout
  obtain ⟨seg,_,query,_,fin,_⟩ := BEEP.TrialProof.seed_capture seed.source.1 seed.source.2
  have a : At L v (JointDomain.seedAt k+1) (seg.draw 0) := at_draw clean fin seedAt 0
  obtain ⟨z,prev,mem⟩ := a.prev
  rw [BEEP.Finish] at fin
  have nd : (L.map Prod.snd).Nodup := of_not_not fun bad => clean (.inr (.inl bad))
  have same := congrArg Prod.fst (List.inj_on_of_nodup_map nd mem fin.1 rfl)
  change target v (JointDomain.seedAt k) z = seg.query at same
  obtain ⟨t,hist,tr⟩ := At.trail (p := JointDomain.seedAt k) (s := z) (L := L) (v := v)
    ⟨a.unique,by fin_cases k <;> decide,prev⟩ ver
  rw [same,query,← pin] at hist
  have high : JointDomain.seedAt k+30 < JointDomain.blockAt k := by fin_cases k <;> decide
  refine ⟨entry,⟨seedCur,t,(BEEP.TrialProof.seed_logged seed.source.1).1,?_,pin,
    (BEEP.TrialProof.seed_root seed.source.1).symm,hist,tr.len⟩,?_⟩
  · rw [pin,← query,← same]
    exact target_separate hv (by fin_cases k <;> decide) _
  obtain ⟨w,walk,trail⟩ := foldAt.fold_history ver empty layout
  refine ⟨cur,last,st.1.2,w,empty,layout,walk,trail.len,?_⟩
  intro i hr pre tail eq prior
  rw [feed]
  simp only [JointDomain.Replay.seedFeed,JointDomain.Replay.layerBase,dite_eq_left hr,show JointDomain.Replay.dataAt pre w k = dataAt pre w k from rfl,trail.dataAt clean high.le seed seedAt eq prior entry rfl,
    value w trail walk,readSamples w trail,fold.input]
end
end Packed674.Columns14.SharedChain
end
