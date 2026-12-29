import ProjectedExecution
import ProjectedFrontRaw
import ProjectedRecodeFlags
namespace Lvm6.ProjectedWorker.Core
open RecursionFast Lvm.X Lvm6.X Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk
open SuffixCheckBridge.Matrix SuffixCheckBridge.Matrix.X
open ProjectedRow ProjectedRow.Recode ProjectedRow.Channels
open ProjectedRow.Delivery (bigMap midMap)
open ProjectedOuterRecovery hiding source
open ProjectedFront ProjectedActual ProjectedSetup
open ProjectedSwitch (First Second firstLog secondLog fullHeader DateAt)
set_option maxHeartbeats 900000
set_option maxRecDepth 1200
attribute [local irreducible] semXIR rd Fintype.card Finset.univ
def Retained (j:Stage) (k:ℕ):Prop :=
  2^27≤k∧k < 2^33+2^19 ∧
    (k < flags j∨flags j + Collect.length j≤k) ∧
    (k < folded j∨2^30≤k)
def Frame (j:Stage) (M N:Mem):Prop :=
  ∀ k,Retained j k→ rd N k=rd M k
def Cached {j:Stage} (d:Delivery.Map j) (Ω:Finset (Delivery.Domain j))
    (w:Delivery.Cache j) (M:Mem) :=
  ∀ i∈Ω,∀ k,k < Rhs.sourceWidth j →
    rd M (d.c+i.val*Rhs.sourceWidth j+k)=w i k
variable {j:Stage} {M N Q:Mem} {t:Both} {L:Log} {x:ProjectedFront.Input}
  {z:First} {y:Second} {k:ℕ}
theorem Retained.high (hl:2^30≤k) (hu:k < 2^33+2^19):Retained j k:=by
  refine ⟨by omega,hu,.inr ?_,.inr hl⟩
  exact le_trans (by cases j <;> decide:flags j + Collect.length j≤2^30) hl
theorem Retained.middle (h:Retained .first k):Retained .middle k:=by
  obtain ⟨lo,hi,_,r|r⟩:=h
  · change k < 2^27 + 40*2^22 at r
    exact ⟨lo,hi,.inl (show k < 2^29 by omega),.inl (show k < 2^29 + 42*2^21 by omega)⟩
  exact Retained.high r hi
theorem Frame.trans (h:Frame j M N) (g:Frame j N Q):Frame j M Q :=
  fun k hk => (g k hk).trans (h k hk)
theorem Frame.middle (h:Frame .middle M N):Frame .first M N :=
  fun k hk => h k hk.middle
theorem Frame.fold (h : ∀ k,256≤k→(k < folded j∨encoded j≤k) →
    rd N k=rd M k):Frame j M N:=by
  rintro k ⟨hl,_,_,h'⟩
  apply h k (by omega)
  exact h'.imp_right fun ht => le_trans (by cases j <;> decide:encoded j≤2^30) ht
theorem Frame.recode (h : ∀ k,2^27≤k→(k < flags j∨flags j + Collect.length j≤k) →
    (k < encoded j∨source j≤k)→ rd N k=rd M k):Frame j M N:=by
  rintro k ⟨hl,_,hf,h'⟩
  apply h k hl hf
  exact h'.imp (fun ht => lt_of_lt_of_le ht (by cases j <;> decide:folded j≤encoded j))
    (fun ht => le_trans (by cases j <;> decide:source j≤2^30) ht)
theorem Frame.deliver (h : ∀ k,2^27≤k→k < 2^33+2^19 →
    (k < midMap.a∨midMap.a+2^21≤k)→ rd N k=rd M k):Frame .first M N:=by
  rintro k ⟨hl,hu,_,h'⟩
  apply h k hl hu
  change k < 2^27 + 40*2^22∨2^30≤k at h'
  change k < 2^29+2^21∨2^29+2^21+2^21≤k
  omega
theorem Frame.transfer (h : ∀ k,2^27≤k →
    (k < source .first∨source .first + 4*65536≤k)→ rd N k=rd M k) :
    Frame .first M N:=by
  rintro k ⟨hl,_,_,h'⟩
  apply h k hl
  change k < 2^27 + 40*2^22∨2^30≤k at h'
  change k < 2^27 + 48*2^22+5*2^22∨2^27 + 48*2^22+5*2^22+4*65536≤k
  omega
theorem folded_seeds {v:Recode.Input j} (hs:Seeds j v M)
    (h : ∀ k,256≤k→(k < folded j∨encoded j≤k)→ rd N k=rd M k) :
    Seeds j v N:=by
  intro l i
  apply (hs l i).move
  have hl:encoded j≤sourceAt j l.val i.val :=
    (show encoded j≤source j by cases j <;> decide).trans
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  exact h _ ((show 256≤encoded j by cases j <;> decide).trans hl) (.inr hl)
theorem Frame.present {Ω:Finset (Fin (Collect.length j))} (h:Frame j M N)
    (hp:Present j Ω M):Present j Ω N:=by
  intro i
  have hr:rd N (root j)=rd M (root j) :=
    h _ (Retained.high (by cases j <;> decide) (by cases j <;> decide))
  have hi:i.val < 2^22:=lt_of_lt_of_le i.isLt (by cases j <;> decide)
  have ha:rd N (leaf j+i.val)=rd M (leaf j+i.val):=by
    have ht:2^30≤leaf j∧leaf j≤2^32:=by cases j <;> decide
    exact h _ (Retained.high (by omega) (by omega))
  have hb (k:ℕ) (hk:k < setupCount j):rd N (setupSlot j i.val k)=rd M (setupSlot j i.val k):=by
    have ht:2^30≤setupBase j∧setupBase j≤2^31:=by cases j <;> decide
    have hc:setupCount j≤3:=by cases j <;> decide
    have hu:=Nat.mul_le_mul_right i.val hc
    unfold setupSlot
    exact h _ (Retained.high (by omega) (by omega))
  rw [hp i,Recode.available,Recode.available,ha,hr]
  exact and_congr_right fun _ => forall_congr' fun k => forall_congr' fun hk => by rw [hb k hk]
theorem Frame.outer_cache (h:Frame .first M N)
    (hc:Cached bigMap (z.available L) (bigCache z.Y) M) :
    Cached bigMap (z.available L) (bigCache z.Y) N:=by
  intro i hi k hk
  refine (h _ ?_).trans (hc i hi _ hk)
  have hi':i.val < 2^22:=i.isLt
  change k < 24 at hk
  change Retained .first (2^27 + 14 * 2^22 + i.val * 24 + k)
  simp [Retained,folded,flags,Collect.length]
  omega
theorem Frame.middle_cache (h:Frame .middle M N)
    (hc:Cached midMap (y.available L) (midCache y.init.Y) M) :
    Cached midMap (y.available L) (midCache y.init.Y) N:=by
  intro i hi k hk
  refine (h _ ?_).trans (hc i hi _ hk)
  have hi':i.val < 2^21:=i.isLt
  change k < 32 at hk
  change Retained .middle (2^29 + 6 * 2^21 + i.val * 32 + k)
  simp [Retained,folded,flags,Collect.length]
  omega
theorem Frame.outer_setup (h:Frame .first M N)
    (hs:Delivery.outerSeeds bigMap (ProjectedSetup.outer t) (z.available L) M) :
    Delivery.outerSeeds bigMap (ProjectedSetup.outer t) (z.available L) N:=by
  intro i hi u k hk
  refine (h _ ?_).trans (hs i hi u k hk)
  have hi':i.val < 2^22:=i.isLt
  change Retained .first (2^27 + 2 * 2^22 + i.val * 12 + (u.val * 4 + k))
  simp [Retained,folded,flags,Collect.length]
  omega
theorem Frame.middle_setup (h:Frame .middle M N)
    (hs:Delivery.middleSeeds midMap (ProjectedSetup.middle t) (y.available L) M) :
    Delivery.middleSeeds midMap (ProjectedSetup.middle t) (y.available L) N:=by
  intro i hi k hk
  refine (h _ ?_).trans (hs i hi k hk)
  have hi':i.val < 2^21:=i.isLt
  change Retained .middle (2^29 + 2 * 2^21 + i.val * 4 + k)
  simp [Retained,folded,flags,Collect.length]
  omega
def Above (M N:Mem):Prop :=
  ∀ k,2^32≤k→k < 2^33+2^19→ rd N k=rd M k
theorem Frame.above (h:Frame j M N):Above M N :=
  fun k hl hu => h k (Retained.high (by omega) hu)
theorem Above.probes {d:Packet} (h:Above M N) (hb:prefixWords d M):prefixWords d N:=by
  intro i
  refine ⟨(h _ ?_ ?_).trans (hb i).1,(h _ ?_ ?_).trans (hb i).2⟩ <;>
    unfold Dense.Probes.src <;> omega
theorem Above.draws {q:ProjectedParser.Parsed} {a:ProjectedLedger.Stage}
    (h:Above M N) (hb:Tape.RawSlots q a M):Tape.RawSlots q a N:=by
  intro i
  refine ⟨(h _ ?_ ?_).trans (hb i).1,(h _ ?_ ?_).trans (hb i).2⟩ <;>
    cases a <;> simp only [Tape.rawAddr,Tape.rawBase] <;> omega
open scoped Classical
variable {U:ProjectedTerminal.Reading} {u:ProjectedSwitch.Row}
  {m:ProjectedPack.Message} {s:St}
structure OuterData (t:Both) (L:Log) (z:First) (x:ProjectedFront.Input) (M:Mem):Prop where
  present:Present .first (z.available L) M
  setup:Delivery.outerSeeds bigMap (ProjectedSetup.outer t) (z.available L) M
  cache:Cached bigMap (z.available L) (bigCache z.Y) M
  draws:Tape.RawSlots x.opening.core .outer M
  probes:prefixWords (first60 x.opening.core) M
structure MiddleData (t:Both) (L:Log) (y:Second) (x:ProjectedFront.Input) (M:Mem):Prop where
  present:Present .middle (y.available L) M
  setup:Delivery.middleSeeds midMap (ProjectedSetup.middle t) (y.available L) M
  cache:Cached midMap (y.available L) (midCache y.init.Y) M
  draws:Tape.RawSlots x.opening.core .middle M
theorem OuterData.move (h:OuterData t L z x M) (hf:Frame .first M N) :
    OuterData t L z x N :=
  ⟨hf.present h.present,hf.outer_setup h.setup,hf.outer_cache h.cache,
    hf.above.draws h.draws,hf.above.probes h.probes⟩
theorem MiddleData.move (h:MiddleData t L y x M) (hf:Frame .middle M N) :
    MiddleData t L y x N :=
  ⟨hf.present h.present,hf.middle_setup h.setup,hf.middle_cache h.cache,hf.above.draws h.draws⟩
private theorem scalar_subset {α K:Type} (Ω:Finset α) (f g:α→K) :
    ProjectedMatrix.Puncture.scalarAgree Ω f g ⊆ Ω :=
  Finset.filter_subset _ _
theorem MiddleData.solve (h:MiddleData t L y x s.M)
    (hv:recoversMiddle t L y U u) (I:Array Word)
    (hi:Inv s.M) (hr:2^34≤s.M.size)
    (hf:ProjectedRow.Filter.marks (middleSet t L y U) (flags .middle) s.M) :
    let N:=(semXIR I (Delivery.middle midMap) s).M
    Inv N∧Frame .first s.M N ∧
      ProjectedMiddleRecovery.Machine.unpack N=ProjectedSwitch.reshape u:=by
  have sub:middleSet t L y U ⊆ y.available L:=scalar_subset _ _ _
  obtain ⟨hi',hk,hu⟩:=hv I s midMap hi hr
    ⟨hf,fun i hh => h.cache i (sub hh)⟩ (fun i hh => h.setup i (sub hh))
  exact ⟨hi',Frame.deliver hk,hu⟩
theorem OuterData.solve (h:OuterData t L z x s.M)
    (hv:recoversOuter t L z x u m) (I:Array Word)
    (hi:Inv s.M) (hr:2^34≤s.M.size)
    (hf:ProjectedRow.Filter.marks (outerSet t L z u) (flags .first) s.M) :
    Dense.Result (semXIR I (Delivery.outer bigMap) s).M
      (ProjectedOuterRecovery.pad (Lanes.message m)):=by
  have sub:outerSet t L z u ⊆ z.available L:=scalar_subset _ _ _
  exact hv I s bigMap hi hr ⟨hf,fun i hh => h.cache i (sub hh)⟩
    (fun i hh => h.setup i (sub hh)) h.probes
end Lvm6.ProjectedWorker.Core
