import ProjectedECFFT
import ProjectedRetained
import ProjectedScalar
import PackedTransInner
import OuterLeanPrice
import QuadRepair
import OuterWitness

namespace ProjectedOuterRecovery
open Quad
noncomputable section
def draws (F:Type):(Fin 60→F) ≃ Probe.Triple F 20 where
  toFun x:=(fun i => x (i.castAdd 40),fun i => x (Fin.natAdd 20 (i.castAdd 20)),
    fun i => x (Fin.natAdd 20 (Fin.natAdd 20 i)))
  invFun z:=Fin.append z.1 (Fin.append z.2.1 z.2.2)
  left_inv x:=by
    funext i
    refine Fin.addCases (m:=20) (n:=40) ?_ ?_ i
    · intro a
      simp only [Fin.append_left]
    · intro a
      refine Fin.addCases (m:=20) (n:=20) ?_ ?_ a
      · intro b
        simp only [Fin.append_right,Fin.append_left]
      · intro b
        simp only [Fin.append_right]
  right_inv z:=by simp only [Fin.append_left,Fin.append_right]
end
end ProjectedOuterRecovery

-- ProjectedOuterRecovery.lean
section
namespace ProjectedOuterRecovery
open RecursionFast Lvm.X Lvm6.Hybrid.Decoder.Walk
open Quad Quad.Tasks.Inner.Physical Finset
open Lvm6.ProjectedCode.Outer
open scoped Classical
noncomputable section
attribute [local instance] tower
local instance:Module H F:=tower.toModule
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
attribute [local irreducible] Fintype.card Finset.univ
abbrev R:=Lvm6.ProjectedCode.Rows H (2^22) 65536
abbrev Support:=Finset Index
abbrev Points:=Probe.Triple F 20
abbrev Msg:=Fin 47→Fin 65536→H
abbrev Received:=Fin 47→Index→H
abbrev Matrix:=Eliminate.Matrix H 65536 84186
def distance (r:R) := ∀ x,x≠0→(univ.filter fun j => r j x=0).card≤84121
def rankSeven (r:R) :=
  ∀ P:Fin 68090 ↪ Index,¬ ∃ d:Fin 7→(Fin 65536→H),
    LinearIndependent H d ∧ ∀ i j,r (P j) (d i)=0
def first (S:Support) (hS:84186≤S.card):Fin 84186 ↪ Index :=
  (Fin.castLEEmb hS).trans (S.orderEmbOfFin rfl).toEmbedding
theorem retained (S:Support) (hS:84186≤S.card) (i:Fin 84186) :
    first S hS i∈S:=S.orderEmbOfFin_mem rfl (Fin.castLE hS i)
def matrix (r:R) (P:Fin 84186 ↪ Index):Matrix:=LinearMap.pi fun i => r (P i)
theorem cap (r:R) (hr:distance r) (P:Fin 84186 ↪ Index) (x:Fin 65536→H)
    (hx:x≠0):(univ.filter fun i => matrix r P x i=0).card≤84121:=by
  refine le_trans (card_le_card_of_injOn P ?_ P.injective.injOn) (hr x hx)
  exact fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
theorem inj (r:R) (hr:distance r) (P:Fin 84186 ↪ Index) :
    Function.Injective (matrix r P):=by
  intro x y hxy
  by_contra hn
  have h:=cap r hr P (x-y) (sub_ne_zero.mpr hn)
  simp only [map_sub,hxy,sub_self,Pi.zero_apply,filter_true,card_univ,Fintype.card_fin] at h
  exact (by decide : ¬84186≤84121) h
theorem top (r:R) (hr:rankSeven r) (P:Fin 84186 ↪ Index) :
    65536≤(Eliminate.basisSet (Branch.topMat (matrix r P))).card + 6 :=
  Dense.defect_le_six _ (hr ((Fin.castLEEmb (by decide:68090≤84186)).trans P))
def plan (M:Matrix) (hM:Function.Injective M) :=
  Eliminate.plan M hM (by decide:84186-65536≤2^20)
def pad {n:ℕ} (m:Fin 47→Fin n→H) (l:Fin 75):Fin n→H :=
  if h:l.val < 47 then m ⟨l.val,h⟩ else 0
def samples (P:Fin 84186 ↪ Index) (y:Received) :=
  pad (fun l i => y l (P i))
theorem damaged (S G:Support) (hS:84186≤S.card)
    (he:(S \ G).card≤2) (r:R) (m:Msg) (y:Received)
    (hg : ∀ j∈G,∀ l,y l j=r j (m l)) :
    ∃ e:Finset (Fin 84186),e.card≤2 ∧
      ∀ l i,i∉e→samples (first S hS) y l i=matrix r (first S hS) (pad m l) i:=by
  let P:=first S hS
  refine ⟨univ.filter fun i => P i∉G,?_,?_⟩
  · refine le_trans (card_le_card_of_injOn P ?_ P.injective.injOn) he
    intro i hi
    exact mem_sdiff.mpr ⟨retained S hS i,(mem_filter.mp hi).2⟩
  intro l i hi
  have h:P i∈G:=by_contra fun hn => hi (mem_filter.mpr ⟨mem_univ _,hn⟩)
  unfold samples pad
  by_cases hl:l.val < 47
  · simp only [dite_eq_left hl]
    exact hg (P i) h ⟨l.val,hl⟩
  · simp only [dite_eq_right hl,map_zero]
def source (r:R) (P:Fin 84186 ↪ Index) (y:Received) (z:Points) (s:St) :=
  Dense.Source s.M (fun i j => r (P i) (Pi.single j 1)) (samples P y) (Dense.Probes.weights z)
theorem core (I:Array Word) (s:St) (r:R) (hr:distance r) (ht:rankSeven r)
    (P:Fin 84186 ↪ Index) (z:Points) (m:Msg) (y:Received)
    (hi:Inv s.M) (hsize:2^34≤s.M.size)
    (hz:Outer.separates (Dense.fixedChecks (matrix r P) (inj r hr P) z))
    (he : ∃ e:Finset (Fin 84186),e.card≤2 ∧
      ∀ l i,i∉e→samples P y l i=matrix r P (pad m l) i)
    (src:source r P y z s) :
    Dense.Result (semXIR I Dense.coreIR s).M (pad m) :=
  Dense.core_correct I s (matrix r P) (inj r hr P) z (pad m) (samples P y)
    hi hsize (top r ht P) hz he src
def recover (r:R) (hr:distance r) (P:Fin 84186 ↪ Index)
    (z:Points) (y:Received) (l:Fin 47) :=
  Repair.recover (plan (matrix r P) (inj r hr P)) split z lift.symm
    (samples P y) (Fin.castLE (by decide:47≤75) l)
theorem correct (r:R) (hr:distance r) (P:Fin 84186 ↪ Index)
    (z:Points) (m:Msg) (y:Received)
    (hz:Outer.separates (Dense.fixedChecks (matrix r P) (inj r hr P) z))
    (he : ∃ e:Finset (Fin 84186),e.card≤2 ∧
      ∀ l i,i∉e→samples P y l i=matrix r P (pad m l) i) (l:Fin 47) :
    recover r hr P z y l=some (m l):=by
  let B:=plan (matrix r P) (inj r hr P)
  let c:=Fin.castLE (by decide:47≤75) l
  obtain ⟨e,he,hg⟩:=he
  have h:=Outer.restore_outer _ hz lift.symm lift.symm.injective
    (fun l => B.enc (pad m l)) (samples P y)
    (fun l => Parity.check_code B split z (pad m l)) e he hg c
  unfold recover Repair.recover
  change (Outer.restore (Dense.fixedChecks (matrix r P) (inj r hr P) z) _ _ c).map (Parity.unpack B)=_
  rw [h,Option.map_some]
  apply congrArg some
  rw [show Parity.unpack B (B.enc (pad m c))=pad m c from B.left _]
  simp only [pad,c,Fin.val_castLE,dite_eq_left l.isLt]
def extras:Finset Support :=
  (range 3).biUnion fun j => (univ:Finset Index).powersetCard j
def candidates (C:Finset Support):Finset Support :=
  C.biUnion fun G => extras.image fun B => G∪B
theorem candidate_mem {C:Finset Support} {G S:Support}
    (hg:G∈C) (hs:G ⊆ S) (hd:(S \ G).card≤2):S∈candidates C:=by
  apply mem_biUnion.mpr
  refine ⟨G,hg,mem_image.mpr ⟨S \ G,?_,?_⟩⟩
  · exact mem_biUnion.mpr ⟨(S \ G).card,mem_range.mpr (by omega),
      mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩
  · ext i
    simp only [mem_union,mem_sdiff]
    exact ⟨fun h => h.elim (@hs i) And.left,fun h => or_iff_not_imp_left.mpr fun h' => ⟨h,h'⟩⟩
theorem candidates_count (C:Finset Support) (hc:C.card≤940) :
    (candidates C).card≤940 * ∑ i∈range 3,(2^22).choose i:=by
  have he:extras.card ≤ ∑ i∈range 3,(2^22).choose i:=by
    apply card_biUnion_le.trans
    simp [card_powersetCard]
  exact (card_biUnion_le_card_mul C _ extras.card (fun _ _ => card_image_le)).trans
    (Nat.mul_le_mul hc he)
def fails (r:R) (hr:distance r) (S:Support):Finset Points :=
  if h:84186≤S.card then
    let P:=first S h
    Compress.failures split (Parity.columns (plan (matrix r P) (inj r hr P)))
  else ∅
-- Transport the two field sizes before specializing the number of columns.
private theorem card_if {X : Type} (p : Prop) [Decidable p] (f : p → Finset X)
    (m b : Nat) (h : ∀ hp, (f hp).card * m ≤ b) :
    (if hp : p then f hp else ∅).card * m ≤ b := by
  split
  · exact h _
  · rw [card_empty, Nat.zero_mul]; exact Nat.zero_le _
private theorem counts_generic {n:Nat} [NeZero n] (A:Fin n→Probe.Table F 20)
    (h:Compress.faithful H A) :
    (Compress.failures split A).card * (2^128)^3 ≤
    Sparse.bound n (2^32) * (20^3 * Fintype.card (Probe.Triple F 20)) := by
  have hf := Compress.failures_count split split_injective A h
  rw [cardF,cardH] at hf
  exact hf
private theorem columns_bound (r:R) (hr:distance r) (P:Fin 84186 ↪ Index) :
    (Compress.failures split (Parity.columns (plan (matrix r P) (inj r hr P)))).card *
      (2^128)^3 ≤ (Sparse.bound 84186 (2^32) * (20^3 * Fintype.card (Probe.Triple F 20))) := by
  let B:=plan (matrix r P) (inj r hr P)
  have hd:Repair.distance B:=cap r hr P
  exact counts_generic (Parity.columns B) (Repair.separates_full B hd)
theorem fails_count (r:R) (hr:distance r) (S:Support) :
    (fails r hr S).card * (2^128)^3≤(Sparse.bound 84186 (2^32) * (20^3 * Fintype.card (Probe.Triple F 20))):=
  card_if (84186≤S.card) (fun h => Compress.failures split
      (Parity.columns (plan (matrix r (first S h)) (inj r hr (first S h)))))
    ((2^128)^3) (Sparse.bound 84186 (2^32) * (20^3 * Fintype.card (Probe.Triple F 20))) (fun h => columns_bound r hr (first S h))
def bad (r:R) (hr:distance r) (C:Finset Support) :=
  (candidates C).biUnion (fails r hr)
theorem count (r:R) (hr:distance r) (C:Finset Support) (hc:C.card≤940) :
    (bad r hr C).card * (2^128)^3≤(940 * ∑ i∈range 3,(2^22).choose i) * (Sparse.bound 84186 (2^32) * (20^3 * Fintype.card (Probe.Triple F 20))):=by
  exact (Lvm6.ProjectedCode.sum_bound _ _ _ _ (fun S _ => fails_count r hr S)).trans
    (Nat.mul_le_mul_right _ (candidates_count C hc))
theorem good {r:R} {hr:distance r} {C:Finset Support}
    {G S:Support} (hg:G∈C) (hs:G ⊆ S) (hd:(S \ G).card≤2)
    (hS:84186≤S.card) {z:Points} (hz:z∉bad r hr C) :
    Outer.separates (Dense.fixedChecks (matrix r (first S hS)) (inj r hr (first S hS)) z):=by
  by_contra h
  apply hz
  refine mem_biUnion.mpr ⟨S,candidate_mem hg hs hd,?_⟩
  rw [fails,dite_eq_left hS]
  exact (Compress.fails_iff _ _ _).mpr h
end
end ProjectedOuterRecovery
end

-- OuterBound.lean
section
namespace ProjectedOuterRecovery
set_option maxHeartbeats 220000
set_option maxRecDepth 8192
attribute [local irreducible] Fintype.card Finset.univ Finset.card Nat.choose
open Quad Quad.Tasks.Inner.Physical
theorem chance (r:R) (hr:distance r) (C:Finset Support) (hc:C.card≤940) :
    ProjectedScalar.fraction (bad r hr C)≤Lvm6.ProjectedLedger.parity :=
  fraction_bound (bad r hr C).card (Fintype.card (Probe.Triple F 20)) Fintype.card_pos (count r hr C hc)
end ProjectedOuterRecovery
end

-- OuterResult.lean
section
namespace ProjectedOuterRecovery
open RecursionFast Lvm.X Lvm6.Hybrid.Decoder.Walk
open Quad Quad.Tasks.Inner.Physical Finset
open Lvm6.ProjectedCode.Outer Lvm6.ProjectedLedger
open scoped Classical
noncomputable section
attribute [local instance] tower
local instance:Module H F:=tower.toModule
set_option maxHeartbeats 300000
set_option maxRecDepth 8192
attribute [local irreducible] Fintype.card Finset.univ
theorem outer (r:R) (hr:distance r) (ht:rankSeven r)
    (C:Finset Support) (hc:C.card≤940) :
    ∃ E:Finset (Fin 60→F),ProjectedScalar.fraction E≤parity ∧
    ∀ u∉E,∀ G∈C,∀ S:Support,G ⊆ S→(S \ G).card≤2 →
    ∀ hS:84186≤S.card,∀ (m:Msg) (y:Received),
    (∀ j∈G,∀ l,y l j=r j (m l)) →
    (∀ l,recover r hr (first S hS) (draws F u) y l=some (m l)) ∧
    ∀ (I:Array Word) (s:St),Inv s.M→2^34≤s.M.size →
    source r (first S hS) y (draws F u) s →
    Dense.Result (semXIR I Dense.coreIR s).M (pad m):=by
  refine ⟨(bad r hr C).map (draws F).symm.toEmbedding,?_,?_⟩
  · rw [transport]
    exact chance r hr C hc
  intro u hu G hg S hs hd hS m y h
  have hz:draws F u∉bad r hr C :=
    fun h' => hu (mem_map.mpr ⟨_,h',(draws F).symm_apply_apply u⟩)
  have sep:=good hg hs hd hS hz
  have he:=damaged S G hS hd r m y h
  exact ⟨correct r hr _ _ m y sep he,fun I s hi hsize => core I s r hr ht _ _ m y hi hsize sep he⟩
end
end ProjectedOuterRecovery
end

-- OuterPacked.lean
section
namespace ProjectedOuterRecovery
open RecursionFast Lvm.X Lvm6.Hybrid.Decoder.Walk
open Quad Quad.Tasks.Inner.Physical Finset
open Lvm6.ProjectedCode.Outer Lvm6.ProjectedLedger
open scoped Classical
noncomputable section
attribute [local instance] tower
local instance:Module H F:=tower.toModule
set_option maxHeartbeats 400000
set_option maxRecDepth 8192
attribute [local irreducible] Fintype.card Finset.univ
def Prepared (r:R) (hd:distance r) :=
  ∀ Y:Lvm6.ProjectedPack.Partial,(∀ j v,Y j=some v→Lvm6.ProjectedPack.admissible v) →
  ∃ E:Finset (Fin 60→F),ProjectedScalar.fraction E≤parity ∧
    ∀ u∉E,∀ x:Lvm6.ProjectedPack.Message,
    211977≤(Lanes.hits r Y x).card → ∀ S:Support,Lanes.hits r Y x ⊆ S →
    (S \ Lanes.hits r Y x).card≤2 → ∀ hS:84186≤S.card,
    Lanes.unpack (Lanes.message x)=x ∧
    (∀ l,recover r hd (first S hS) (draws F u) (Lanes.observed Y) l =
      some (Lanes.message x l)) ∧
    ∀ (I:Array Word) (s:St),Inv s.M→2^34≤s.M.size →
      source r (first S hS) (Lanes.observed Y) (draws F u) s →
      Dense.Result (semXIR I Dense.coreIR s).M (pad (Lanes.message x))
theorem packed (r:R) (hr:Lvm6.ProjectedCode.Scalar r 211977 940 84121)
    (ht:rankSeven r):Prepared r hr.zeros:=by
  intro Y hy
  obtain ⟨E,hE,h⟩:=outer r hr.zeros ht (Lanes.groups r Y) (Lanes.count hr Y)
  refine ⟨E,hE,?_⟩
  intro u hu x hx S hs hd hS
  obtain ⟨hm,hg⟩:=Lanes.align hr Y hy x hx
  exact ⟨hm,h u hu _ (Lanes.members hx) S hs hd hS _ _ hg⟩
end
end ProjectedOuterRecovery
end
