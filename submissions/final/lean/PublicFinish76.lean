import PublicLoad76
import PublicEmit76
import PublicInstall76
import PublicPath76
import ColumnLayers
import SingleHidden76
import ExtractOpening76Read
import PublicInputs76
import ExtractOpening76Scan
import BitLabels
section
namespace Packed674.Columns14.PublicTagged
open RecursionFast RecursionFast.WitnessSending Lvm Lvm.T Lvm.X Lvm.Nb Lvm6 Lvm6.CompactB Lvm6.X Lvm6.Inner4Ary
open Lvm6.Inner4Ary.Out Packed674.Machine LeanVM.Parameters Lvm6.Balanced
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Trial.Entry Trial.Entry.Child76 Trial.Entry.Capture.Sponge
open Move Encode
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 30000
def finish : XIR := .seq (normalization 0) (.seq Move.install Encode.emit)
attribute [local irreducible] normalization Move.install Encode.emit
theorem finish_static : FinishBounds finish := by
  intro t
  obtain ⟨wf,nl,no,sz,ct⟩ := normalization_static 0 t
  obtain ⟨a,b,c,d,e⟩ := Move.install_static t
  obtain ⟨ew,en,ec,eo⟩ := bounded t
  have fixed : NoLoopT finish := ⟨nl,b,en⟩
  refine ⟨⟨⟨wf,a,ew⟩,fun _ _ _ s _ _ _ _ _ => boundsOk_of_noLoopT' fixed s⟩,?_,?_,?_⟩
  · simp only [finish,outs,no_outputs _ _ no,no_outputs _ _ c,zero_add]
    exact eo
  · have := measured.1
    simp only [finish,sizeIR,sz]
    omega
  · have bd : 57176+32*(Basis.conversionCost 0+1) ≤ 831000000000 := by decide
    rw [finish,Lvm.X.cost,Lvm.X.cost,ct]
    exact (Nat.add_le_add (Nat.add_le_add bd (Nat.add_le_add (Nat.add_le_add e ec) (le_refl _))) (le_refl _)).trans (by decide)
theorem packet_of_install (m : Mem) (q : Stack)
    (read : ∀ j < 35240, rd m (tB6+j) = Unified.Emit.lane q j) :
    child m tB6 (tB6+34643) = stackPacket q := by
  have tr := readTrace6_congr (blkLens spec76.trBlks) (W := fun j => rd m (tB6+j))
    (W' := Unified.Emit.lane q) (fun j hj => read j (by
      have total : 6 + lanesOf (blkLens spec76.trBlks) = 34643 :=
        (plan4OutFacts_of_ok out_ok).hTot
      omega))
  have sig : sigOf (rd m) (tB6+34643) = sigOf (Unified.Emit.lane q) 34643 := by
    apply sigOf_congr
    intro j hj
    rw [Nat.add_assoc]
    exact read _ (by omega)
  unfold child stackPacket
  rw [tr,sig]
attribute [local irreducible] semXIR nodeOut stackPacket packetWitness stackWitness Bridge.unpack stackPacked
set_option maxHeartbeats 600000 in
theorem finish_sem (T : Tup E2 4) (I : Array Word) (s : St) (hs : X.Inv s.M)
    (hz : XB.mem6B ≤ s.M.size) (empty : s.o = #[])
    (hd : DegLE (Recovery.degree 0) T) (atMem : DecodedAt 0 T s.M)
    {vs : SProg} {vk c : Digest}
    (ok : Rel (accV vs vk) c (stackWitness (Bridge.unpack (stackPacked T)))) :
    decodeWit (semXIR I finish s).o.toList = some (stackWitness (Bridge.unpack (stackPacked T))) := by
  let a := semXIR I (normalization 0) s
  let z := semXIR I Move.install a
  obtain ⟨ha,data,_⟩ := normalization_sem 0 T I s hs hz hd atMem
  have size : XB.mem6B ≤ a.M.size := by unfold a; rw [size_sem]; exact hz
  obtain ⟨hz',read⟩ := Move.install_sem T I a ha size data
  have no : z.o = #[] := by
    unfold z a
    rw [sem_o _ _ _ (Move.install_static 0).2.2.1,sem_o _ _ _ (normalization_static 0 0).2.2.1,empty]
  have eq := node_sem I z hz' tB6 (tB6+34643) (by decide)
    (by change tB6 + 34643 < 2^40; decide) (by decide) (by decide)
  rw [binding,packet_of_install z.M _ read,no,Array.toList_empty,List.nil_append] at eq
  rw [finish,semXIR_seq,semXIR_seq,Encode.emit]
  change decodeWit (semXIR I (nodeOut tB6 (tB6+34643)) z).o.toList = _
  rw [eq,← stackWitness]
  exact decodeWit_witWords _ (fits_of_rel ok)
end Packed674.Columns14.PublicTagged
end
section
section
namespace Lvm6.Balanced.PublicRows
open RecursionFast Lvm Lvm.T Lvm.X Lvm6.CompactB Adaptive.DensePruning Finset Rows
open LeanVM.Parameters LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
noncomputable section
theorem selected {l : Fin 3} (x : Packed674.Opening76Domain.Position l → Word) (ok : Packed674.Opening76Domain.Position l → Bool)
    (I : Array Word) (s : St) (hs : Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    {test : XIR} (safe : SafeProbe test) (good : ProbeOk x ok I s.M test)
    (hr : ¬ Repeats 16 x) (A : Finset (Packed674.Opening76Domain.Position l)) (loss : Nat)
    (miss : (A \ ((List.finRange _).filter ok).toFinset).card ≤ loss)
    (enough : quota l + 15 + loss ≤ A.card) :
    let t := semXIR I (collect l test) s
    Inv t.M ∧ Outside s.M t.M ∧ rd t.M countAddr = toWord (quota l) ∧
    ∃ (pos : Fin (quota l) → Packed674.Opening76Domain.Position l) (dom : Fin (quota l) ↪ K),
      ∀ j, ok (pos j) = true ∧ rd t.M (positions+j.val) = toWord (pos j).val ∧
        rd t.M (coords+j.val) = x (pos j) ∧ dom j = rdK t.M (coords+j.val) := by
  let xs := List.finRange (Packed674.Opening76Domain.domainSize l)
  let ys := Select.pick x ok xs (quota l)
  obtain ⟨hv,ho,hs'⟩ := collect_run x ok I s hs hz safe good
  obtain ⟨hd,hq,ha⟩ := Select.pick_spec x ok xs (quota l)
    (Select.enough_visible x ok xs (quota l) loss hr A miss enough)
  have len : ys.length = quota l := hq
  let ix := fun j : Fin (quota l) => (⟨j.val,by rw [len]; exact j.isLt⟩ : Fin ys.length)
  let pos := fun j => ys.get (ix j)
  let dom : Fin (quota l) ↪ K := {
    toFun := fun j => wK (x (pos j))
    inj' := by
      intro i j e
      have eq := (Select.points x ys hd).injective (a₁ := ix i) (a₂ := ix j) (wK_inj.mp e)
      exact Fin.ext (congrArg (@Fin.val ys.length) eq) }
  refine ⟨hv,ho,hs'.1.trans (congrArg toWord hq),pos,dom,?_⟩
  intro j
  obtain ⟨hx,hp⟩ := hs'.2 j.val (ix j).isLt
  refine ⟨(ha _ (List.get_mem ys (ix j))).2,hp,hx,?_⟩
  exact congrArg wK hx.symm
end
end Lvm6.Balanced.PublicRows
namespace Packed674.Machine
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open scoped Classical
noncomputable section
set_option maxRecDepth 8000
variable {c : Digest} {π : Proof} {L : Log} {k : Fin 3} {r : Reader c π L} {root : Digest}
theorem public_select_batch (k : Fin 3) (r : Reader c π L) (root : Digest)
    (s : St) (hs : X.Inv s.M) (stage : Staged k r root s.M)
    (x : Packed674.Opening76Domain.Position k → Word) (ok : Packed674.Opening76Domain.Position k → Bool) (data : Packed674.Opening76Domain.Position k → ByteArray)
    (test : XIR) (safe : PublicRows.SafeProbe test) (good : PublicRows.ProbeOk x ok (crTape c π L) s.M test)
    (hr : ¬ Repeats 16 x) (A : Finset (Packed674.Opening76Domain.Position k)) (loss : Nat)
    (miss : (A \ ((List.finRange _).filter ok).toFinset).card ≤ loss)
    (enough : Rows.quota k + 15 + loss ≤ A.card)
    (opened : ∀ i, ok i = true →
      (tree k).public_Reads r root i.val (data i)) :
    let t := semXIR (crTape c π L) (.seq (PublicRows.collect k test) (restore k)) s
    X.Inv t.M ∧ Retains s.M t.M ∧ ∃ (pos : Fin (Rows.quota k) → Packed674.Opening76Domain.Position k) (dom : Fin (Rows.quota k) ↪ K),
      (∀ j, ok (pos j) = true ∧ dom j = rdK t.M (Rows.coords + j.val) ∧ dom j = wK (x (pos j))) ∧
      (tree k).public_BatchInput k r root (fun j => (pos j).val) (fun j => data (pos j)) t.M := by
  let I := crTape c π L
  let u := semXIR I (PublicRows.collect k test) s
  let v := semXIR I (restore k) u
  obtain ⟨hu,out,_,pos,dom,hp⟩ := PublicRows.selected x ok I s hs stage.mem safe good hr A loss miss enough
  obtain ⟨hv,sep,dig,fr⟩ := restore_sem k I u hu
  obtain ⟨lo,_,_,hb⟩ := header_bounds k
  have he (j : Nat) : rd u.M (headerAddr k+j) = rd s.M (headerAddr k+j) :=
    out.2.2 _ (hb.trans (Nat.le_add_right ..)) (.inr (lo.trans (Nat.le_add_right ..)))
  rw [semXIR_seq]
  refine ⟨hv,?_,pos,dom,?_,?_⟩
  · exact fun z hz => (fr z hz.1).trans (out.2.2 z hz.1 hz.2.1)
  · intro j
    obtain ⟨ho,_,hx,hd⟩ := hp j
    have hc : regs ≤ Rows.coords + j.val := le_trans (by decide : regs ≤ Rows.coords) (Nat.le_add_right ..)
    exact ⟨ho,hd.trans (congrArg wK (fr _ hc).symm),hd.trans (congrArg wK hx)⟩
  · constructor
    · exact stage.mem.trans_eq (Eq.trans (size_sem ..) out.1).symm
    · exact (fr _ r.hs).trans ((out.2.2 _ r.hs (.inl (by rw [stage.slot]; decide))).trans stage.ptr)
    · rw [stage.slot]; decide
    · exact stage.base.ge
    · intro a ha
      have hh := r.hb.trans (Nat.le_add_right r.base a)
      have hi : Rows.positions + 65554 ≤ r.base := by rw [stage.base]; decide
      exact (fr _ hh).trans ((out.2.2 _ hh (.inr (hi.trans (Nat.le_add_right ..)))).trans (stage.index a ha))
    · exact sep.trans ((he 0).trans stage.sep)
    · refine dig.trans (Eq.trans ?_ stage.rootWords)
      simp only [storedRoot,he]
    · intro j
      exact (fr _ (le_trans (by decide : regs ≤ Rows.positions) (Nat.le_add_right ..))).trans (hp j).2.1
    · exact fun j => opened _ (hp j).1
def public_readable (k : Fin 3) (r : Reader c π L) (root : Digest) (j : Packed674.Opening76Domain.Position k) :=
  ((tree k).public_prefixRow (L.take r.cutoff) root j.val).isSome = true
def public_rawRow (k : Fin 3) (r : Reader c π L) (root : Digest) (j : Packed674.Opening76Domain.Position k) : ByteArray :=
  ((tree k).public_prefixRow (L.take r.cutoff) root j.val).getD .empty
def public_present (k : Fin 3) (r : Reader c π L) (root : Digest) (M : Mem) (j : Packed674.Opening76Domain.Position k) :=
  (JointScan.point M k.val j.val).isSome && decide (public_readable k r root j)
theorem public_raw_reads (j : Packed674.Opening76Domain.Position k) (h : public_readable k r root j) :
    (tree k).public_Reads r root j.val (public_rawRow k r root j) := by
  have range : j.val < Trial.Entry.Opening.sites (tree k) := lt_of_lt_of_eq j.isLt (by fin_cases k <;> decide)
  rcases public_path_split (tree k) r j.val range root with ⟨dead,_⟩|⟨row,hit,op⟩
  · simp [public_readable,dead] at h
  · simpa only [public_rawRow,hit,Option.getD_some] using op
theorem public_coverage {M : Mem} {x : Packed674.Opening76Domain.Position k → Word} (st : Staged k r root M)
    (point : ∀ j : Packed674.Opening76Domain.Position k, ∀ z, JointScan.point M k.val j.val = some z → z = (x j).toNat) :
    public_Coverage k r root M (public_present k r root M) x (public_rawRow k r root) := by
  constructor
  · exact st
  · intro j h
    obtain ⟨somePoint,read⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp somePoint
    exact ⟨hz.trans (congrArg some (point j z hz)),public_raw_reads j (of_decide_eq_true read)⟩
  · intro j h
    by_cases hp : (JointScan.point M k.val j.val).isSome
    · right
      have range : j.val < Trial.Entry.Opening.sites (tree k) := lt_of_lt_of_eq j.isLt (by fin_cases k <;> decide)
      rcases public_path_split (tree k) r j.val range root with ⟨_,fail⟩|⟨row,hit,op⟩
      · intro s hs out hj
        have stage := st.outside out
        let I := crTape c π L
        have prime := prime_sem I s hs stage j.val hj
        obtain ⟨ready,digest,_⟩ := public_prepared (tree k) r root j.val _ prime range
        rw [public_locate,semXIR_seq,public_route_sem _ _ _ _ prime.inv j.val range prime.position,← stage.base,
          ← stage.slot,← public_leaf_depth _ _ range]
        exact fail _ ready digest
      · simp [public_present,hp,public_readable,hit] at h
    · exact .inl (Option.not_isSome_iff_eq_none.mp hp)
def public_sites (k : Fin 3) (pre : Log) (root : Digest) (x : Packed674.Opening76Domain.Position k → Word)
    (cs : Array (FE2 × FE2)) (P : E2[X]) : Finset (Packed674.Opening76Domain.Position k) :=
  univ.filter fun j => ∃ row, (tree k).public_prefixRow pre root j.val = some row ∧
    RowFold.result (x j) cs row = P.eval (embed (x j))
variable {c : Digest} {π : Proof} {L : Log} {k : Fin 3} {r : Reader c π L}
  {root : Digest} {x : Packed674.Opening76Domain.Position k → Word} {cs : Array (FE2 × FE2)} {P : E2[X]}
theorem public_sites_hit {j : Packed674.Opening76Domain.Position k}
    (mem : j ∈ public_sites k (L.take r.cutoff) root x cs P) :
    public_readable k r root j ∧ RowFold.result (x j) cs (public_rawRow k r root j) = P.eval (embed (x j)) := by
  obtain ⟨row,hit,eq⟩ := (mem_filter.mp mem).2
  simp [public_readable,public_rawRow,hit,eq]
theorem public_sites_hidden (M : Mem) :
    let S := public_sites k (L.take r.cutoff) root x cs P
    S \ S.filter (fun j => public_present k r root M j = true) =
      S.filter (fun j => JointScan.point M k.val j.val = none) := by
  dsimp only
  ext j
  by_cases m : j ∈ public_sites k (L.take r.cutoff) root x cs P
  · simp [public_present,m,(public_sites_hit (r := r) m).1]
  · simp [m]
def public_Points (k : Fin 3) (L : Log) (M : Mem) :=
  ∀ j : Packed674.Opening76Domain.Position k, JointScan.point M k.val j.val = ((tree k).point j.val).runLog L
def public_decodeLayer (k : Fin 3) := XIR.seq (public_load public_probe restore k) (Decoder.columns k)
end
end Packed674.Machine
section
namespace Packed674.Columns14.Input
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Machine Machine.Cascade
open Recovery (extension values)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8000
set_option linter.constructorNameAsVariable false
structure PublicMatches (k : Fin 3) (L pre : Log) (root : Digest)
    (cs : Array (FE2 × FE2)) (P : E2[X]) (T : Tup E2 4) (x : Packed674.Opening76Domain.Position k → Word) : Prop where
  degree : DegLE (Recovery.degree k) T
  points : ∀ j : Packed674.Opening76Domain.Position k, ∀ z, ((tree k).point j.val).runLog L = some z → z = (x j).toNat
  distinct : ¬ Repeats 16 x
  enough : Rows.quota k + 15 + Future.slack (tree k) ≤ (public_sites k pre root x cs P).card
  hidden : ((public_sites k pre root x cs P).filter fun j =>
    ((tree k).point j.val).runLog L = none).card ≤ Future.slack (tree k)
  errors : ∀ (pos : Fin (Rows.quota k) → Packed674.Opening76Domain.Position k) (dom : Fin (Rows.quota k) ↪ K),
    (∀ i, pos i ∈ public_sites k pre root x cs P) → (∀ i, dom i = wK (x (pos i))) →
    (univ \ agree (extension dom) (lanesPoly T)
      (values fun i => ((tree k).public_prefixRow pre root (pos i).val).getD .empty)).card ≤ 4
variable {c : Digest} {π : Proof} {L : Log} {k : Fin 3} {r : Reader c π L}
  {root : Digest} {cs : Array (FE2 × FE2)} {P : E2[X]} {T : Tup E2 4} {x : Packed674.Opening76Domain.Position k → Word}
theorem PublicMatches.decode (h : PublicMatches k L (L.take r.cutoff) root cs P T x)
    (s : St) (hs : X.Inv s.M) (st : Staged k r root s.M) (pts : public_Points k L s.M)
    (tb : Tables k cs P s.M) :
    let t := semXIR (crTape c π L) (public_decodeLayer k) s
    X.Inv t.M ∧ Retains s.M t.M ∧ DecodedAt k T t.M := by
  let S := public_sites k (L.take r.cutoff) root x cs P
  let ok := public_accepts (public_present k r root s.M) x (public_rawRow k r root) cs P
  have cov := public_coverage (x := x) st fun j z eq => h.points j z ((pts j).symm.trans eq)
  have miss : (S \ ((List.finRange _).filter ok).toFinset).card ≤ Future.slack (tree k) := by
    refine le_trans (card_le_card (sdiff_subset_sdiff (Subset.refl _) ?_))
      (show (S \ S.filter (fun j => public_present k r root s.M j = true)).card ≤ _ from ?_)
    · intro j hj
      obtain ⟨mem,vis⟩ := mem_filter.mp hj
      exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_finRange _,
        Bool.and_eq_true_iff.mpr ⟨vis,decide_eq_true (public_sites_hit (r := r) mem).2⟩⟩)
    · unfold S
      rw [public_sites_hidden]
      have eq : ∀ j : Packed674.Opening76Domain.Position k, JointScan.point s.M k.val j.val = ((tree k).point j.val).runLog L := pts
      simp_rw [eq]
      exact h.hidden
  have reads : ∀ i, ok i = true → (tree k).public_Reads r root i.val (public_rawRow k r root i) :=
    fun i hi => (cov.hit i (Bool.and_eq_true_iff.mp hi).1).2
  let I := crTape c π L
  let v := semXIR I (.seq (PublicRows.collect k (public_probe k)) (Machine.restore k)) s
  obtain ⟨hv,f,pos,dom,hp,input⟩ := public_select_batch k r root s hs st x ok (public_rawRow k r root)
    _ (public_probe_static k 0).1 (public_probe_ok cov tb) h.distinct S _ miss h.enough reads
  have selected (i) : pos i ∈ S := by
    have facts := Bool.and_eq_true_iff.mp (hp i).1
    have read := of_decide_eq_true (Bool.and_eq_true_iff.mp facts.1).2
    unfold public_readable at read
    obtain ⟨row,hr⟩ := Option.isSome_iff_exists.mp read
    have eq := of_decide_eq_true facts.2
    rw [public_rawRow,hr,Option.getD_some] at eq
    exact mem_filter.mpr ⟨mem_univ _,row,hr,eq⟩
  have err := h.errors pos dom selected (fun i => (hp i).2.2)
  obtain ⟨hi,g,hvals⟩ := public_batch_decode input v hv rfl dom (fun j => (hp j).2.1)
    (lanesPoly T) (fun b => h.degree (PackedTable.laneIndex.symm b)) err
  simp only [v,I,semXIR_seq,st.base,st.slot] at hi g hvals
  simp only [public_decodeLayer,public_load,semXIR_seq]
  exact ⟨hi,fun z hz => (g z hz).trans (f z hz),hvals⟩
end
end Packed674.Columns14.Input
end
end
section
namespace Packed674.Columns14.Input
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm.FS Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive.DensePruning
open Machine Machine.Cascade RowFold Extractor
open LeanVM.Parameters Polynomial LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open _root_.Trial.Entry (recoverPrefix)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 850000
structure PublicData where
  cs : Fin 3 → Array (FE2 × FE2)
  high : Fin 3 → Array FE2
def PublicCaptured (pre : PublicChain.Prefix) (c : Digest) (π : Proof) (L : Log) (e : PublicData) :=
  ∀ k, PublicChain.Captured L (pre.replayPrefix c π L) k (e.cs k)
def PublicLayerFacts (π : Proof) (L : Log) (k : Fin 3) (cs : Array (FE2 × FE2)) (p : Array FE2)
    (P : E2[X]) (T : Tup E2 4) : Prop :=
  ∃ j : Fin L.length, ∃ root x, PublicInput.RootBytes k π root ∧ PublicPolyLog.Source k π L p ∧
    PublicRoot (tree k) L root j ∧ PublicMatches k L (L.take (j.val+1)) root cs P T x
theorem PublicLayerFacts.degree {π : Proof} {L : Log} {k : Fin 3} {cs : Array (FE2 × FE2)}
    {p : Array FE2} {P : E2[X]} {T : Tup E2 4} (h : PublicLayerFacts π L k cs p P T) :
    DegLE (Recovery.degree k) T := by
  obtain ⟨_,_,_,_,_,_,m⟩ := h
  exact m.degree
structure PublicFacts (pre : PublicChain.Prefix) (c : Digest) (π : Proof) (L : Log)
    (e : PublicData) (T₀ T₁ T₂ : Tup E2 4) : Prop where
  prior : ∃ p, recoverPrefix true c π L = some p
  history : PublicCaptured pre c π L e
  last : PublicLayerFacts π L 2 (e.cs 2) (e.high 2) (BEEP.terminalPoly (terminalPad (e.high 2) 101)) T₂
  middle : PublicLayerFacts π L 1 (e.cs 1) (e.high 1)
    (full (shift 1) (interleaved 2 T₂) (e.high 1)) T₁
  first : PublicLayerFacts π L 0 (e.cs 0) (e.high 0)
    (full (shift 0) (interleaved 1 T₁) (e.high 0)) T₀
end
end Packed674.Columns14.Input
end
section
namespace Packed674.Columns14.Input
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Machine RowFold
noncomputable section
theorem public_rebuild_last (b : Array (FE2 × FE2)) (p : Array FE2) (I : Array Word) (s : St)
    (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (ch : Challenges 2 b s.M)
    (high : ∀ i < highCount 2, rdE2 s.M (highBase 2+2*i) = highE p i) :
    let t := semXIR I (build 2) s
    X.Inv t.M ∧ Tables 2 b (BEEP.terminalPoly (terminalPad p 101)) t.M ∧
      ∀ z, regs ≤ z → (z < RowFold.coeffBase ∨ 2^33+2^23 ≤ z) → rd t.M z = rd s.M z := by
  have h := build_tables 2 (fun _ => 0) (highE p) I s hs hz ch
    (by intro i hi; exact False.elim (Nat.not_lt_zero i hi)) high
  rw [polynomial_last] at h
  exact h
theorem public_rebuild_after_lower (k l : Fin 3) (next : k.val+1 = l.val)
    (b : Array (FE2 × FE2)) (p : Array FE2) (T : Tup E2 4) (I : Array Word) (s : St)
    (hs : X.Inv s.M) (hz : XB.mem6B ≤ s.M.size)
    (deg : DegLE (Recovery.degree l) T) (atMem : DecodedAt l T s.M)
    (ch : Challenges k b s.M)
    (high : ∀ i < highCount k, rdE2 s.M (highBase k+2*i) = highE p i) :
    let t := semXIR I (.seq (lower l) (build k)) s
    X.Inv t.M ∧ Tables k b (full (shift k) (interleaved l T) p) t.M ∧
      ∀ z, regs ≤ z → (z < RowFold.coeffBase ∨ 2^33+2^30 ≤ z) → rd t.M z = rd s.M z := by
  let a := semXIR I (lower l) s
  obtain ⟨inv,data,fr⟩ := lower_sem l T I s hs hz deg atMem
  have size : XB.mem6B ≤ a.M.size := by unfold a; rw [size_sem]; exact hz
  have coeff : RowFold.coeffBase ≤ Basis.lowBase := by decide
  have stop : Basis.slot l 32 ≤ 2^33+2^30 := by fin_cases l <;> decide
  have start : 2^33+2^30 ≤ highBase k := by unfold highBase; omega
  have ch' : Challenges k b a.M :=
    challenges_frame ch fun i h e => fr i h (.inl (e.trans_le coeff))
  have dim : lowCount k ≤ 16*Basis.dim l := by
    fin_cases k <;> fin_cases l <;> revert next <;> decide
  have high' : ∀ i < highCount k, rdE2 a.M (highBase k+2*i) = highE p i := by
    have reg : regs ≤ 2^33+2^30 := by decide
    intro i hi
    exact (rdE2_of_frame (fr _ (by omega) (.inr (by omega)))
      (fr _ (by omega) (.inr (by omega)))).trans (high i hi)
  obtain ⟨ok,tb,keep⟩ := build_tables k (interleaved l T) (highE p) I a inv size ch'
    (fun i hi => data i (hi.trans_le dim)) high'
  have hk : k ≠ 2 := by omega
  rw [polynomial_early k hk] at tb
  rw [semXIR_seq]
  refine ⟨ok,tb,fun z hr span => ?_⟩
  exact (keep z hr (by omega)).trans (fr z hr (by omega))
end
end Packed674.Columns14.Input
section
namespace Packed674.Columns14.Input
open RecursionFast Lvm Lvm.T Lvm.X Lvm.Bip Lvm.FS Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive.DensePruning PublicScan
open Machine Machine.Cascade RowFold Extractor
open LeanVM.Parameters Polynomial LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 850000
set_option linter.constructorNameAsVariable false
variable (pre : PublicChain.Prefix)
def PublicInit14 := XIR.seq logIndex (.seq setLimits (PublicChain.stage pre))
attribute [local irreducible] PublicChain.stage semXIR
theorem PublicInit14_sem (c : Digest) (π : Proof) (L : Log) (s : St) {e : PublicData}
    (hp : π.size ≤ 8*outCap) (hq : ∀ x ∈ L, x.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64) (hs : X.Inv s.M)
    (hz : XB.mem6B + mpwX * (extractorInput c π L).length ≤ s.M.size)
    (len : 19638 ≤ π.size) (clean : ¬ FullBad L) (pos : 0 < L.length)
    (prior : ∃ p, _root_.Trial.Entry.recoverPrefix true c π L = some p) (hist : PublicCaptured pre c π L e) :
    let t := semXIR (crTape c π L) (PublicInit14 pre) s
    X.Inv t.M ∧ (∃ r : Reader c π L, r.cutoff = L.length-1 ∧ ∀ k, BeforeRoot k r t.M) ∧
    Challenges 0 (e.cs 0) t.M ∧ Challenges 1 (e.cs 1) t.M ∧
    Challenges 2 (e.cs 2) t.M ∧ InitFrame s.M t.M := by
  rw [PublicInit14,semXIR_seq,semXIR_seq]
  let I := crTape c π L
  let u := semXIR I logIndex s
  let v := semXIR I setLimits u
  have hu : X.Inv u.M := inv_sem I index_safe.wf hs
  have zu : XB.mem6B ≤ u.M.size := by unfold u; rw [size_sem]; omega
  have zv : XB.mem6B ≤ v.M.size := by unfold v; rw [size_sem]; exact zu
  obtain ⟨_,hv,pl,_,fv⟩ := setLimits_run c π L u hp hq ht hu zu
  have result := PublicChain.stage_sem pre c π L v hp hq ht hv zv pl len clean prior e.cs hist
  have room : XB.mem6B ≤ (semXIR I (PublicChain.stage pre) v).M.size := by rw [size_sem]; exact zv
  dsimp only at result ⊢
  generalize semXIR I (PublicChain.stage pre) v = finalState at room result ⊢
  obtain ⟨hi,ch,fr⟩ := result
  have keep := across_chain fr
  obtain ⟨r,cut,roots⟩ := readers hp hq ht hs hz pos (of_not_not fun h => clean (.inl h))
  refine ⟨hi,⟨r,cut,fun k => ?_⟩,ch 0,ch 1,ch 2,?_⟩
  · have pre : BeforeRoot k r v.M := roots k
    refine ⟨?_,pre.base,pre.slot,?_,?_,?_⟩
    · exact room
    · exact (keep r.slot (.inl pre.slot)).trans pre.ptr
    · intro a ha
      exact (keep (r.base+a) (.inr (.inr (by rw [pre.base]; omega)))).trans (pre.index a ha)
    · exact (keep (headerAddr k) (.inr (.inl (by fin_cases k <;> decide)))).trans pre.sep
  · intro z hlo hhi
    have low : regs ≤ 2^32 ∧ pLSlot < 2^32 ∧ 2^33 ≤ XB.mem6B ∧ 2^33 ≤ challenge 0 0 := by decide
    have sep (k : Fin 3) : z ≠ headerAddr k := by
      have hk : 2^33 ≤ headerAddr k := by fin_cases k <;> decide
      omega
    exact (keep z (.inr (.inl ⟨hlo,by omega⟩))).trans
      ((fv z (by omega) (by omega) sep).trans
        (index_below c π L s hp hq ht hs hz z (by omega) (by omega) (by omega)))
theorem PublicInit14_scan (c : Digest) (π : Proof) (L : Log) {e : PublicData}
    (hp : π.size ≤ 8*outCap) (hq : ∀ x ∈ L, x.1.size < 2 ^ 64)
    (ht : (extractorInput c π L).length ≤ 2 ^ 64)
    (len : 19638 ≤ π.size) (clean : ¬ FullBad L) (pos : 0 < L.length)
    (prior : ∃ p, _root_.Trial.Entry.recoverPrefix true c π L = some p) (hist : PublicCaptured pre c π L e) :
    let s := semXIR (crTape c π L) (scan 2) (initStFinal (extractorInput c π L))
    let t := semXIR (crTape c π L) (PublicInit14 pre) s
    X.Inv t.M ∧ (∃ r : Reader c π L, r.cutoff = L.length-1 ∧ ∀ k, BeforeRoot k r t.M) ∧
    Challenges 0 (e.cs 0) t.M ∧ Challenges 1 (e.cs 1) t.M ∧
    Challenges 2 (e.cs 2) t.M ∧
    (∀ j : Opening76Domain.Position 2, JointScan.point t.M 2 j.val = ((Machine.tree 2).point j.val).runLog L) ∧
    (∀ k : Fin 3, k.val < 2 → ∀ g < groups k.val, rd t.M (JointScan.slot k.val g + 4) = 0) := by
  let I := crTape c π L
  let x := extractorInput c π L
  let initialState := initStFinal x
  let s := semXIR I (scan 2) initialState
  obtain ⟨hi,hz,h0⟩ := initial_spec x
  have inv : X.Inv s.M := inv_sem I (scan_static 2).1 hi
  have sz : XB.mem6B + mpwX * x.length ≤ s.M.size := by
    unfold s; rw [size_sem]; exact (initStFinal_size x).ge
  obtain ⟨ok,⟨r,cut,roots⟩,a,b,d,f⟩ := PublicInit14_sem pre c π L s hp hq ht inv sz len clean pos prior hist
  refine ⟨ok,⟨r,cut,roots⟩,a,b,d,fun j => (Machine.Cascade.InitFrame.public_points f 2 j).trans ?_,?_⟩
  · refine public_scan_exact r (by unfold outCap at hp; omega) (of_not_not fun h => clean (.inl h)) initialState hi hz ?_ j
    intro g _
    exact h0 _ (by unfold JointScan.slot JointScan.base regs; omega)
  · intro k hk g hg
    have hg' := lt_of_lt_of_le hg (groups_le _)
    have h : 2^32 ≤ JointScan.slot k.val g + 4 ∧ JointScan.slot k.val g + 4 < base 2 := by
      unfold JointScan.slot JointScan.base; omega
    have hr : regs ≤ JointScan.slot k.val g + 4 := le_trans (by decide) h.1
    exact (f _ h.1 (lt_trans h.2 (by decide))).trans
      ((scan_frame I initialState hi hz (by decide : 2 < 3) ⟨hr,.inl h.2⟩).trans (h0 _ hr))
variable {c : Digest} {π : Proof} {L : Log} {r : Reader c π L} {e : PublicData}
  {k : Fin 3}
structure PublicLoaded14 (k : Fin 3) (r : Reader c π L) (e : PublicData)
    (u : Reader c π L) (root : Digest) (p : Array FE2) (M : Mem) : Prop where
  carry : public_Carry k.val k.val r e.cs M
  points : public_Points k L M
  staged : Staged k u root M
  high : ∀ i < PublicInput.highCount k, rdE2 M (highBase k+2*i) = highE p i
theorem PublicRead14 {j : Fin L.length} {p : Array FE2} {root : Digest}
    (bytes : PublicInput.RootBytes k π root) (high : PublicPolyLog.Source k π L p) (entry : PublicRoot (Machine.tree k) L root j)
    (bound : j.val < r.cutoff) (s : St) (inv : X.Inv s.M) (a : public_Start k r e.cs s.M) :
    let t := semXIR (crTape c π L) (PublicTagged.bitInputs k) s
    X.Inv t.M ∧ PublicLoaded14 k r e (prefixReader r j entry.successor) root p t.M ∧
      OutputFrame s.M t.M := by
  obtain ⟨hi,st,hp,f⟩ := PublicTagged.bitInputs_sem bytes high entry bound s inv (a.carry.roots k (by omega))
  have b : pLSlot < 2^32 ∧ JointScan.base k.val ≤ 2^33 ∧
      2^33 ≤ headerAddr k ∧ headerAddr k+5 ≤ challenge 0 0 ∧
      challenge 0 0 < RowFold.coeffBase ∧ RowFold.coeffBase ≤ Decoder.outputBase ∧
      Decoder.outputBase < 2^33+2^30 ∧ 2^33+2^30 ≤ highBase k ∧
      highBase k+2*PublicInput.highCount k ≤ XB.mem6B ∧ regs ≤ 2^32 := by fin_cases k <;> decide
  have df : InitFrame s.M (semXIR (crTape c π L) (PublicTagged.bitInputs k) s).M :=
    fun z lo up => f z (by omega) (.inl (by omega)) (.inl (by omega))
  refine ⟨hi,⟨a.carry.keep (by omega) le_rfl (size_sem ..) ?_,
    fun i => (Machine.Cascade.InitFrame.public_points df k i).trans (a.points i),st,hp⟩,?_⟩
  · intro z hz
    have hr := (hz.bounds k.isLt.le k.isLt.le).1
    have eq : headerAddr 0 + 8*k.val = headerAddr k := by unfold headerAddr; simp
    unfold public_Held at hz
    exact f z hr (by omega) (by omega)
  · intro z hl hu
    exact f z (by omega) (.inr (by omega)) (.inl (by omega))
end Packed674.Columns14.Input
end
section
namespace Packed674.Columns14.Input
open RecursionFast Lvm.FS Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Adaptive.DensePruning Finset Polynomial LeanVM.Parameters
open LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir Machine Machine.Cascade
open RowFold (Challenges)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 20000
set_option linter.constructorNameAsVariable false
variable {c : Digest} {π : Proof} {L : Log} {r u : Reader c π L} {e : PublicData}
  {k : Fin 3} {root : Digest} {cs : Array (FE2 × FE2)} {P : E2[X]}
  {T : Tup E2 4} {x : Opening76Domain.Position k → Word}
variable (pre : PublicChain.Prefix)
def PublicBeforeEmit : XIR :=
  let loadRows := indexedIngest (public_ingest (stagedSetup (PublicTagged.bitPrepare (.seq setLimits (PublicChain.stage pre)))))
  .seq (Machine.public_level 2 (loadRows 2)) (.seq (Machine.public_level 1 (loadRows 1)) (Machine.public_level 0 (loadRows 0)))
def PublicBody14 (k : Fin 3) := XIR.seq (PublicTagged.bitInputs k) (.seq (rebuild k) (public_decodeLayer k))
def PublicNext14 (k : Fin 3) := XIR.seq (PublicScan.scan k.val) (PublicBody14 k)
def PublicLayers14 := XIR.seq (PublicBody14 2) (.seq (PublicNext14 1) (PublicNext14 0))
theorem PublicMatches.after {s t : St} {p : Array FE2}
    (h : PublicMatches k L (L.take u.cutoff) root cs P T x)
    (a : PublicLoaded14 k r e u root p s.M)
    (inv : X.Inv t.M) (sz : t.M.size = s.M.size) (tb : Tables k cs P t.M)
    (fr : ∀ z, regs ≤ z → (z < RowFold.coeffBase ∨ 2^33+2^30 ≤ z) → rd t.M z = rd s.M z) :
    let w := semXIR (crTape c π L) (public_decodeLayer k) t
    X.Inv w.M ∧ DecodedAt k T w.M ∧ public_Carry k.val k.val r e.cs w.M := by
  have far : 2^33+2^30 ≤ XB.mem6B := by decide
  have st := a.staged.keep sz fun z hr ha => fr z hr (by omega)
  have f : InitFrame s.M t.M := fun z hl hu =>
    fr z (le_trans (by decide) hl) (.inl (lt_of_lt_of_le hu (by decide)))
  have carry : public_Carry k.val k.val r e.cs t.M := a.carry.keep le_rfl le_rfl sz fun z hz => by
    obtain ⟨hr,ha,_⟩ := hz.bounds k.isLt.le k.isLt.le
    exact fr z hr (by omega)
  obtain ⟨ok,frame,atMem⟩ := h.decode t inv st (fun j => (Machine.Cascade.InitFrame.public_points f k j).trans (a.points j)) tb
  exact ⟨ok,atMem,carry.retain (size_sem ..) frame⟩
theorem PublicLast14 (cut : r.cutoff = L.length-1)
    (h : PublicLayerFacts π L 2 (e.cs 2) (e.high 2) (BEEP.terminalPoly (terminalPad (e.high 2) 101)) T)
    (s : St) (inv : X.Inv s.M) (a : public_Start 2 r e.cs s.M) :
    let t := semXIR (crTape c π L) (PublicBody14 2) s
    X.Inv t.M ∧ DecodedAt 2 T t.M ∧ public_Carry 2 2 r e.cs t.M := by
  obtain ⟨j,root,x,bytes,high,entry,matched⟩ := h
  have bound : j.val < r.cutoff := by have := entry.successor; omega
  let I := crTape c π L
  let v := semXIR I (PublicTagged.bitInputs 2) s
  let y := semXIR I (build 2) v
  obtain ⟨ix,loaded,_⟩ := PublicRead14 bytes high entry bound s inv a
  obtain ⟨iy,tb,fr⟩ := public_rebuild_last (e.cs 2) (e.high 2) I v ix loaded.carry.mem loaded.carry.last loaded.high
  have hr : rebuild 2 = build 2 := rfl
  simp only [PublicBody14,semXIR_seq,hr]
  exact PublicMatches.after (s := v) (t := y) matched loaded iy (size_sem ..) tb
    (fun z hz h => fr z hz (by omega))
theorem PublicEarly14 {l : Fin 3} (next : k.val+1 = l.val) (cut : r.cutoff = L.length-1)
    (block : Array (FE2 × FE2)) (tail : Array FE2) (prev : Tup E2 4)
    (h : PublicLayerFacts π L k block tail (full (shift k) (interleaved l prev) tail) T)
    (ch : ∀ M, public_Carry k.val k.val r e.cs M → Challenges k block M)
    (s : St) (inv : X.Inv s.M) (a : public_Carry l.val l.val r e.cs s.M)
    (deg : DegLE (Recovery.degree l) prev) (atMem : DecodedAt l prev s.M) (hp : π.size < 2^64) :
    let t := semXIR (crTape c π L) (PublicNext14 k) s
    X.Inv t.M ∧ DecodedAt k T t.M ∧ public_Carry k.val k.val r e.cs t.M := by
  obtain ⟨j,root,coords,bytes,high,entry,matched⟩ := h
  have bound : j.val < r.cutoff := by have := entry.successor; omega
  let I := crTape c π L
  let x := semXIR I (PublicScan.scan k.val) s
  let y := semXIR I (PublicTagged.bitInputs k) x
  let z := semXIR I (.seq (lower l) (build k)) y
  have arr : public_Carry (k.val+1) (k.val+1) r e.cs s.M := by rw [next]; exact a
  obtain ⟨ix,st,fx⟩ := public_scan_layer k s inv hp arr
  obtain ⟨iy,loaded,fy⟩ := PublicRead14 bytes high entry bound x ix st
  obtain ⟨iz,tb,fr⟩ := public_rebuild_after_lower k l next block tail prev I y iy loaded.carry.mem deg
    (fy.decoded (fx.decoded atMem)) (ch _ loaded.carry) loaded.high
  have hr : rebuild k = .seq (lower l) (build k) := by
    fin_cases k <;> fin_cases l <;> first | rfl | (revert next; decide)
  simp only [PublicNext14,PublicBody14,semXIR_seq,hr]
  exact PublicMatches.after (s := y) (t := z) matched loaded iz (size_sem ..) tb fr
theorem PublicBeforeEmit_layers_of_seq (run : XIR → St → St)
    (seq : ∀ a b s, run (.seq a b) s = run b (run a s)) (s : St) :
    run (PublicBeforeEmit pre) s = run PublicLayers14 (run (PublicInit14 pre) (run (PublicScan.scan 2) s)) := by
  simp only [PublicBeforeEmit,PublicLayers14,PublicNext14,PublicBody14,PublicInit14,Machine.public_level,indexedIngest,public_ingest,
    stagedSetup,PublicTagged.bitPrepare,public_decodeLayer,seq,show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 2 by decide,↓reduceIte]
  rfl
theorem PublicBeforeEmit_layers (I : Array Word) (s : St) :
    semXIR I (PublicBeforeEmit pre) s = semXIR I PublicLayers14
      (semXIR I (PublicInit14 pre) (semXIR I (PublicScan.scan 2) s)) :=
  PublicBeforeEmit_layers_of_seq pre (semXIR I) (semXIR_seq I) s
theorem PublicFacts.run {T₀ T₁ T₂ : Tup E2 4} (h : PublicFacts pre c π L e T₀ T₁ T₂)
    (len : 19638 ≤ π.size) (pos : 0 < L.length) (clean : ¬FullBad L) (dom : InDomFinal c π L) :
    let inp := extractorInput c π L
    let s := semXIR inp.toArray (PublicBeforeEmit pre) (initStFinal inp)
    X.Inv s.M ∧ DecodedAt 0 T₀ s.M := by
  obtain ⟨hp,hq,ht⟩ := dom
  have prep := PublicInit14_scan pre c π L hp hq ht len clean pos h.prior h.history
  change X.Inv (semXIR (crTape c π L) (PublicBeforeEmit pre) (initStFinal (extractorInput c π L))).M ∧ DecodedAt 0 T₀ (semXIR (crTape c π L) (PublicBeforeEmit pre) (initStFinal (extractorInput c π L))).M
  rw [PublicBeforeEmit_layers,PublicLayers14,semXIR_seq,semXIR_seq]
  dsimp only at prep
  generalize semXIR (crTape c π L) (PublicInit14 pre)
    (semXIR (crTape c π L) (PublicScan.scan 2) (initStFinal (extractorInput c π L))) = s at prep ⊢
  obtain ⟨inv,⟨r,cut,roots⟩,ch₀,ch₁,ch₂,points,clear⟩ := prep
  have ready : public_Start 2 r e.cs s.M :=
    ⟨⟨(roots 0).mem,fun i _ => roots i,clear,ch₀,ch₁,ch₂⟩,points⟩
  have cap : π.size < 2^64 := by unfold outCap at hp; omega
  obtain ⟨iv₂,d₂,c₂⟩ := PublicLast14 cut h.last s inv ready
  obtain ⟨iv₁,d₁,c₁⟩ := PublicEarly14 (k := 1) (l := 2) rfl cut (e.cs 1) (e.high 1) T₂ h.middle
    (fun _ x => x.middle) _ iv₂ c₂ h.last.degree d₂ cap
  obtain ⟨iv₀,d₀,_⟩ := PublicEarly14 (k := 0) (l := 1) rfl cut (e.cs 0) (e.high 0) T₁ h.first
    (fun _ x => x.first) _ iv₁ c₁ h.middle.degree d₁ cap
  exact ⟨iv₀,d₀⟩
end
end Packed674.Columns14.Input
end
end
section
namespace Packed674.Columns14.PublicTagged
open RecursionFast RecursionFast.WitnessSending Lvm Lvm.T Lvm.X Lvm.Nb Lvm6 Lvm6.CompactB Lvm6.X Lvm6.Inner4Ary
open Lvm6.Inner4Ary.Out Packed674.Machine LeanVM.Parameters Lvm6.Balanced
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.AffineCombiner Lvm6.Whir
open Trial.Entry Trial.Entry.Child76 Trial.Entry.Capture.Sponge
open Move Encode
open Lvm6.CombinedCert Lvm.Bip Lvm.FS
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 30000
theorem prefix_quiet (p : PublicChain.Prefix) : hasOut (Input.PublicBeforeEmit p) = false := by
  let pre := bitPrepare (.seq setLimits (PublicChain.stage p))
  have st (i : Fin 3) : SafeStage (pre i) ∧ hasOut (pre i) = false := by
    obtain ⟨a,b,_⟩ := setLimits_static 0
    obtain ⟨c,d,_⟩ := (PublicChain.stage_static p)
    obtain ⟨e,f,_⟩ := bitInputs_static i 0
    unfold pre bitPrepare
    split
    · exact ⟨(a.seq c).seq e,by simp [hasOut,b,d,f]⟩
    · exact ⟨e,f⟩
  have setup (i : Fin 3) : SafeStage (Input.stagedSetup pre i) ∧
      hasOut (Input.stagedSetup pre i) = false :=
    ⟨(st i).1.seq (Input.rebuild_static i 0).1,by
      simp only [Input.stagedSetup,hasOut,(st i).2,(Input.rebuild_static i 0).2.1,Bool.or_self]⟩
  have quiet (k : Fin 3) : hasOut (public_level k (indexedIngest
      (public_ingest (Input.stagedSetup pre)) k)) = false := by
    have q := (public_ingest_static (Input.stagedSetup pre) k (setup k).1 (setup k).2).2.1
    have no : hasOut (indexedIngest (public_ingest (Input.stagedSetup pre)) k) = false := by
      unfold indexedIngest
      split <;> simp only [hasOut,(index_static 0).2.1,q,Bool.or_self]
    simp only [public_level,hasOut,no,(PublicScan.scan_static k.val).2.1,
      (Decoder.columns_static k).2.2.1,Bool.or_self]
  unfold Input.PublicBeforeEmit
  simp only [hasOut]
  rw [quiet 2,quiet 1,quiet 0]; rfl
theorem terminal_eq_of_seq (p : PublicChain.Prefix) (run : XIR → St → St)
    (seq : ∀ a b s, run (.seq a b) s = run b (run a s)) (s : St) :
    run (public_terminal p finish) s = run finish (run (Input.PublicBeforeEmit p) s) := by
  simp only [public_terminal,public_indexed,public_pipeline,Input.PublicBeforeEmit,seq]
theorem terminal_eq (p : PublicChain.Prefix) (I : Array Word) (s : St) :
    semXIR I (public_terminal p finish) s =
    semXIR I finish (semXIR I (Input.PublicBeforeEmit p) s) :=
  terminal_eq_of_seq p (semXIR I) (semXIR_seq I) s
attribute [local irreducible] semXIR stackWitness Bridge.unpack stackPacked finish public_terminal
theorem finish_after (inp : List Word) (q terminal : XIR) (T : Tup E2 4)
    (quiet : hasOut q = false)
    (seq : semXIR inp.toArray terminal (initStFinal inp) =
      semXIR inp.toArray finish (semXIR inp.toArray q (initStFinal inp)))
    (got : let s := semXIR inp.toArray q (initStFinal inp)
           X.Inv s.M ∧ DecodedAt 0 T s.M)
    (degree : DegLE (Recovery.degree 0) T) {vs : SProg} {vk c : Digest}
    (rel : Rel (accV vs vk) c (stackWitness (Bridge.unpack (stackPacked T)))) :
    decodeWit (semXIR inp.toArray terminal (initStFinal inp)).o.toList =
      some (stackWitness (Bridge.unpack (stackPacked T))) := by
  let s := semXIR inp.toArray q (initStFinal inp)
  have size : XB.mem6B ≤ s.M.size := by
    unfold s
    rw [size_sem,initStFinal_size]
    exact Nat.le_add_right _ _
  have empty : s.o = #[] := (sem_o _ _ _ quiet).trans (initStFinal_o inp)
  rw [seq]
  exact finish_sem T inp.toArray s got.1 size empty degree got.2 rel
theorem public_run_facts {pre : PublicChain.Prefix} {c : Digest} {pi : Proof} {L : Log}
    {e : Input.PublicData} {T₀ T₁ T₂ : Tup E2 4}
    (h : Input.PublicFacts pre c pi L e T₀ T₁ T₂)
    (len : 19638 ≤ pi.size) (clean : ¬FullBad L) (dom : InDomFinal c pi L)
    {vs : SProg} {vk : Digest}
    (rel : Rel (accV vs vk) c (stackWitness (Bridge.unpack (stackPacked T₀)))) :
    let inp := extractorInput c pi L
    decodeWit (semXIR inp.toArray (public_terminal pre finish) (initStFinal inp)).o.toList =
      some (stackWitness (Bridge.unpack (stackPacked T₀))) := by
  have pos : 0 < L.length := by
    obtain ⟨j,_⟩ := h.first
    exact Nat.zero_lt_of_lt j.isLt
  exact finish_after (extractorInput c pi L) (Input.PublicBeforeEmit pre)
    (public_terminal pre finish) T₀ (prefix_quiet pre) (terminal_eq pre _ _)
    (h.run pre len pos clean dom) h.first.degree rel
end Packed674.Columns14.PublicTagged
end
end
section
section ScopePrivateOutsidePaths
namespace Packed674.Columns14.PublicOutside
open RecursionFast Lvm.FS Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Machine Machine.Cascade
set_option autoImplicit false
variable (v : Proof)
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
variable {L R : Log} {l : Layer} {root : Digest} {p s d : Nat} {f : ByteArray × Digest → Bool}
def keep (D : List Digest) (e : ByteArray × Digest) := decide (e.2 ∈ D ∧ e.1.size ≤ 2^20)
theorem filtered_find {g : ByteArray × Digest → Bool}
    (h : ∀ e, L.find? f = some e → g e = true) :
    (L.filter g).find? f = L.find? f := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : f x = true
    · have gx := h x (by simp [hx])
      simp [gx,hx]
    · have eq := ih (fun e he => h e (by simpa [hx] using he))
      by_cases gx : g x = true <;> simp [hx,gx,eq]
def step (l : Layer) (L : Log) (p : Nat) (root : Digest) (s d : Nat) :=
  (l.public_prefixWalk L p root s d).bind fun t => l.public_firstKey L (_root_.Trial.Entry.Opening.leaf l p / 2^s) t
def path (l : Layer) (L : Log) (p : Nat) (root : Digest) :=
  (List.range 32).filterMap fun s => (step l L p root s ((_root_.Trial.Entry.Opening.leaf l p).log2 - s)).map Prod.snd
theorem walk_append {t : Digest} (h : l.public_prefixWalk L p root s d = some t) :
    l.public_prefixWalk (L ++ R) p root s d = some t := by
  induction d generalizing s t with
  | zero => exact h
  | succ d ih =>
    rw [public_prefixWalk] at h ⊢
    obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨e,he,h⟩ := Option.bind_eq_some_iff.mp h
    rw [ih ha]
    simp only [bind,pure,Option.bind,public_firstKey,List.find?_append] at he ⊢
    rw [he]
    exact h
theorem step_filter {D : List Digest} {t : Digest}
    (sub : path l (L ++ R) p root ⊆ D)
    (bound : s < 32) (dep : s + d = (_root_.Trial.Entry.Opening.leaf l p).log2)
    (h : l.public_prefixWalk L p root s d = some t) :
    l.public_firstKey (L.filter (keep D)) (_root_.Trial.Entry.Opening.leaf l p / 2^s) t =
    l.public_firstKey L (_root_.Trial.Entry.Opening.leaf l p / 2^s) t := by
  apply filtered_find
  intro e he
  refine decide_eq_true ⟨sub (List.mem_filterMap.mpr ⟨s,List.mem_range.mpr bound,?_⟩),?_⟩
  · have eq : (_root_.Trial.Entry.Opening.leaf l p).log2 - s = d := by omega
    simp [step,eq,walk_append (R := R) h,public_firstKey,List.find?_append,he]
  · have key := List.find?_some he
    simp only [public_keyMatch,decide_eq_true_eq] at key
    have sz := key.1
    rw [sz]
    split <;> cases l <;> decide
theorem walk_filter {D : List Digest} (sub : path l (L ++ R) p root ⊆ D)
    (bound : (_root_.Trial.Entry.Opening.leaf l p).log2 < 32) (dep : s + d = (_root_.Trial.Entry.Opening.leaf l p).log2) :
    l.public_prefixWalk (L.filter (keep D)) p root s d = l.public_prefixWalk L p root s d := by
  induction d generalizing s with
  | zero => rfl
  | succ d ih =>
    rw [public_prefixWalk,public_prefixWalk,ih (s := s+1) (by omega)]
    cases h : l.public_prefixWalk L p root (s+1) d with
    | none => rfl
    | some t =>
      simp only [bind,Option.bind]
      rw [step_filter sub (by omega) (by omega) h]
theorem row_filter {D : List Digest} (sub : path l (L ++ R) p root ⊆ D)
    (bound : (_root_.Trial.Entry.Opening.leaf l p).log2 < 32) :
    l.public_prefixRow (L.filter (keep D)) root p = l.public_prefixRow L root p := by
  unfold public_prefixRow
  rw [walk_filter sub bound (Nat.zero_add _)]
  cases h : l.public_prefixWalk L p root 0 (_root_.Trial.Entry.Opening.leaf l p).log2 with
  | none => rfl
  | some t =>
    have eq := step_filter sub (by decide) (Nat.zero_add _) h
    simp only [pow_zero,Nat.div_one] at eq
    simp [eq]
end Packed674.Columns14.PublicOutside
end ScopePrivateOutsidePaths
section ScopePrivateOutsideSupport
namespace Packed674.Columns14.PublicOutside
open RecursionFast Lvm.FS Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Machine Machine.Cascade
set_option autoImplicit false
variable (v : Proof)
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
variable {L : Log} {pi : Proof} {c : Digest} {k : Fin 3}
def atBytes (pi : Proof) (p : Nat) : Digest :=
  Vector.ofFn fun i => (pi.extract p (p+32))[i.val]!
def one (L : Log) (l : Layer) (root : Digest) (p : Nat) :=
  path l L p root ++ ((L.find? fun e => e.1 = l.domainQuery p).map Prod.snd).toList
def layer (L : Log) (pi : Proof) (k : Fin 3) :=
  let r := atBytes pi (PublicInput.rootOffset k)
  r :: (List.range (Opening76Domain.domainSize k)).flatMap (one L (tree k) r)
open _root_.Trial.Entry Lvm6.Inner4Ary
def traceD (L : Log) : Nat → Nat → List Digest
  | 0, _ => []
  | n+1,x =>
    match firstAnswer L (_root_.Trial.bytes 32 x) with
    | none => []
    | some d => d :: traceD L n (_root_.Trial.number ⟨d.toArray⟩)
def traceInit (L : Log) (c : Digest) (pi : Proof) : List Digest :=
  let w := pi.extract (pi.size-59) pi.size
  let p := _root_.Trial.unpack 20 20 (_root_.Trial.number w)
  traceD L 6 p.1 ++ traceD L 3 p.2 ++
    (firstAnswer L ⟨q0Inner4.toArray⟩).toList ++
    ((recoverPrefix true c pi L).map PrefixData.state).toList
theorem trace_bound (L : Log) (c : Digest) (pi : Proof) : (traceInit L c pi).length ≤ 11 := by
  have tr (n x : Nat) : (traceD L n x).length ≤ n := by
    induction n generalizing x with
    | zero => exact le_rfl
    | succ n ih =>
      rw [traceD]
      split
      · simp
      · exact Nat.succ_le_succ (ih _)
  have one (o : Option Digest) : o.toList.length ≤ 1 := by cases o <;> simp
  unfold traceInit
  dsimp only
  simp only [List.length_append]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (tr 6 _) (tr 3 _)) (one _)) (one _)
def replay (L : Log) (c : Digest) (pi : Proof) :=
  traceInit L c pi ++ (List.range 277).filterMap (fmAns (PublicChain.target (v)) zeroDL L)
def tailAnswer (L : Log) :=
  ((L.reverse.find? fun e => decide (e.1.size ≤ 2^20)).map Prod.snd).toList
def support (L : Log) (c : Digest) (pi : Proof) :=
  atBytes pi PublicPolyLog.tokenAt :: (tailAnswer L ++ replay v L c pi ++ (List.finRange 3).flatMap (layer L pi))
def short (L : Log) (c : Digest) (pi : Proof) := L.filter (keep (support v L c pi))
theorem flat_bound {α β : Type} (xs : List α) (f : α → List β) (n : Nat)
    (bound : ∀ a, (f a).length ≤ n) : (xs.flatMap f).length ≤ xs.length * n := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    have := bound a
    omega
theorem support_bound (L : Log) (c : Digest) (pi : Proof) :
    (support v L c pi).length ≤ 2^32 := by
  have one_bound (l : Layer) (r : Digest) (p : Nat) : (one L l r p).length ≤ 33 := by
    unfold one path
    rw [List.length_append]
    change _ ≤ 32 + 1
    apply Nat.add_le_add
    · exact (List.length_filterMap_le _ _).trans (by simp)
    · cases Option.map _ _ <;> simp
  have layer_bound (k : Fin 3) : (layer L pi k).length ≤ 2^30 := by
    have cap : Opening76Domain.domainSize k ≤ 23592960 := by fin_cases k <;> decide
    unfold layer
    dsimp only [List.length_cons]
    have h := flat_bound (List.range (Opening76Domain.domainSize k)) _ 33
      (one_bound (tree k) (atBytes pi (PublicInput.rootOffset k)))
    rw [List.length_range] at h
    omega
  have h := flat_bound (List.finRange 3) _ _ layer_bound
  rw [List.length_finRange] at h
  have a : (tailAnswer L).length ≤ 1 := by unfold tailAnswer; cases Option.map _ _ <;> simp
  have b : (replay v L c pi).length ≤ 288 := by
    rw [replay,List.length_append]
    refine Nat.add_le_add (trace_bound L c pi) (show _ ≤ 277 from ?_)
    exact (List.length_filterMap_le _ _).trans (by simp)
  simp only [support,List.length_cons,List.length_append]
  omega
end Packed674.Columns14.PublicOutside
end ScopePrivateOutsideSupport
end
section
namespace Packed674.Columns14.PublicOutside
open RecursionFast Lvm.FS Lvm Lvm.T Lvm.X Lvm.Bip Lvm6 Lvm6.X Lvm6.CompactB Lvm6.CombinedCert
open Lvm6.Balanced Layer Machine Machine.Cascade
set_option autoImplicit false
variable (v : Proof)
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
variable {L : Log} {pi : Proof} {c : Digest} {k : Fin 3} {r : Digest}
def Later (pi : Proof) (L : Log) : Prop :=
  ∀ (k : Fin 3) (r : Digest) (j : Fin L.length), PublicInput.RootBytes k pi r →
    PublicRoot (tree k) L r j → ∃ i : Fin L.length, j.val < i.val ∧ L[i.val].1.size ≤ 2^20
theorem tail_kept (c : Digest) (pi : Proof) (j : Nat) (i : Fin L.length)
    (lt : j ≤ i.val) (cap : L[i.val].1.size ≤ 2^20) :
    0 < ((L.drop j).filter (keep (support v L c pi))).length := by
  let f := fun e : ByteArray × Digest => decide (e.1.size ≤ 2^20)
  have mem : L[i.val] ∈ (L.drop j).reverse := by
    rw [List.mem_reverse]
    exact List.mem_iff_getElem.mpr ⟨i.val-j,by simp; omega,by simp only [List.getElem_drop,Nat.add_sub_of_le lt]⟩
  cases h : (L.drop j).reverse.find? f with
  | none => exact False.elim (List.find?_eq_none.mp h _ mem (decide_eq_true cap))
  | some e =>
    have eq : L.reverse.find? f = some e := by
      conv => lhs; rw [← List.take_append_drop j L,List.reverse_append,List.find?_append,h]
      rfl
    apply List.length_pos_of_mem (a := e)
    refine List.mem_filter.mpr ⟨List.mem_reverse.mp (List.mem_of_find?_eq_some h),?_⟩
    refine decide_eq_true ⟨List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ ?_)),
      by have key := List.find?_some h; simpa [f] using key⟩
    unfold tailAnswer
    rw [eq]
    simp
theorem root_eq (bytes : PublicInput.RootBytes k pi r) : atBytes pi (PublicInput.rootOffset k) = r := by
  obtain ⟨⟨u,uf,uk,_,rfl⟩⟩ := bytes
  simp only [atBytes,Wire.seedRoot,uf,uk]
theorem layer_sub (L : Log) (c : Digest) (pi : Proof) (k : Fin 3) : layer L pi k ⊆ support v L c pi := by
  intro x hx
  exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k,List.mem_finRange _,hx⟩))
theorem root_filter (c : Digest) (later : Later pi L) (nd : (L.map Prod.snd).Nodup)
    {j : Fin L.length} (bytes : PublicInput.RootBytes k pi r) (entry : PublicRoot (tree k) L r j) :
    ∃ u : Fin (short v L c pi).length, PublicRoot (tree k) (short v L c pi) r u ∧
      (short v L c pi).take (u.val+1) = (L.take (j.val+1)).filter (keep (support v L c pi)) := by
  let g := keep (support v L c pi)
  let a := (L.take j.val).filter g
  let b := (L.drop (j.val+1)).filter g
  obtain ⟨x,y,hxy⟩ := entry.query
  obtain ⟨i,hi,cap⟩ := later k r j bytes entry
  have pos : 0 < b.length := tail_kept v c pi _ i hi cap
  have hk : g L[j.val] = true := by
    rw [hxy]
    refine decide_eq_true ⟨layer_sub v L c pi k (by simp [layer,root_eq bytes]),?_⟩
    have size (d : Digest) : (ByteArray.mk d.toArray).size = 32 := d.size_toArray
    have hsz : (_root_.Trial.Entry.Opening.header (tree k) 1).size = 5 := by simp [_root_.Trial.Entry.Opening.header,ByteArray.size]
    change (_root_.Trial.Entry.Opening.pair (tree k) 1 x y).size ≤ 2^20
    simp only [_root_.Trial.Entry.Opening.pair,ByteArray.size_append,size,hsz]
    decide
  have eq : short v L c pi = a ++ L[j.val] :: b := by
    change L.filter g = _
    conv => lhs; arg 2; rw [← List.take_append_drop j.val L,List.drop_eq_getElem_cons j.isLt]
    rw [List.filter_append,List.filter_cons_of_pos hk]
  have len : a.length+1 < (short v L c pi).length := by rw [eq,List.length_append,List.length_cons]; omega
  let u : Fin (short v L c pi).length := ⟨a.length,by omega⟩
  have hit : (short v L c pi)[u.val] = (_root_.Trial.Entry.Opening.pair (tree k) 1 x y,r) := by
    change (short v L c pi)[a.length] = _
    simp [eq,hxy]
  refine ⟨u,⟨⟨x,y,hit⟩,len,?_⟩,?_⟩
  · intro z hz
    have sub : (short v L c pi).Sublist L := List.filter_sublist
    apply Fin.ext
    apply ((nd.sublist (sub.map Prod.snd)).getElem_inj_iff (hi := by simp) (hj := by simp)).mp
    simp only [List.getElem_map,hit,hz]
  · change (short v L c pi).take (a.length+1) = _
    rw [eq,List.take_add_one (l := L),List.getElem?_eq_getElem j.isLt,List.filter_append]
    simp [List.take_append,show keep (support v L c pi) L[j.val] = true from hk,a,g]
end Packed674.Columns14.PublicOutside
end
