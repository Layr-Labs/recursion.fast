import RhsDelivery
namespace ProjectedRow.Delivery
open RecursionFast Lvm.X Lvm6.X Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk
open SuffixCheckBridge.Matrix SuffixCheckBridge.Matrix.X
open ProjectedRow.Channels Lvm6.ProjectedCode.Outer
open Quad.Tasks Quad.Tasks.Inner Quad.Tasks.Inner.Physical FFT
open Lvm6.ProjectedCoins (expansion)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 8000
attribute [local irreducible] semXIR rd runPrims Machine.scalar Fintype.card Finset.univ
def outer (L:Map .first):XIR := .seq (dispatch L) (Collect.outer L.a L.b)
def middle (L:Map .middle):XIR := .seq (dispatch L) (Collect.middle L.a L.b)
theorem outer_cost (L:Map .first) :
    Fixed (outer L) (16+2^22*15+3172296866+1+(80778108467+5074277896544+1+222757742518743+1)+1)
      0 (32+1646+1+108974+1) :=
  (outer_price L).seq (Collect.outer_price _ _)
theorem middle_cost (L:Map .middle) :
    Fixed (middle L) (16+2^21*15+6350414+1+(30931952209+16200789710+1+2918782905365+1)+1)
      0 (32+75+1+45906+1) :=
  (middle_price L).seq (Collect.middle_price _ _)
theorem total (L:Map .middle) (L':Map .first) :
    Fixed (.seq (middle L) (outer L')) 230881987190199 0 156670 :=
  (middle_cost L).seq (outer_cost L')
section First
open ProjectedOuterRecovery
open Lvm6.ProjectedPack (WireWord partialWord partial_admissible)
attribute [local instance] tower
local instance:Module H F:=tower.toModule
def outerSeeds (L:Map .first) (ω:Raw) (S:Support) (M:Mem) :=
  ∀ j∈S,∀ u:Fin 3,∀ l,l < 4 →
     rd M (L.b+j.val*12+(u.val*4+l))=Tapping.limbAt (ω (j,u)) l
theorem outer_seed {L:Map .first} {ω:Raw} {Y:WireWord} {Q:Fin 84186 ↪ Index}
    {M N:Mem} (h:Done L (plan (bigCache Y) Q) M N) {S:Support} (hs:outerSeeds L ω S M) (hq : ∀ i,Q i∈S) :
    Collect.outerRaw ω Q L.a L.b N:=by
  refine ⟨h.indices,?_⟩
  intro j u l hl
  have hb:=L.matrix.bhi
  change L.b + 2^22 * 12≤2^32 at hb
  rw [h.setup L (by omega) (by omega),hs _ (hq j) _ _ hl]
theorem outer_probe {L:Map .first} {P:Rhs.Plan .first} {M N:Mem}
    (h:Done L P M N) {d:Packet} (hp:prefixWords d M):prefixWords d N:=by
  have hk (k:ℕ) (hl:2^33≤k) (hu:k < 2^33+2^19):rd N k=rd M k:=by
    have hb:=L.matrix.bhi
    have hc:=L.box
    apply h.keep k (by omega) hu (.inr (by omega))
    intro r hr
    right
    change r < 84186 at hr
    change 2^32 + 3*2^30 + Collect.pos r*48 + 38≤k
    unfold Collect.pos;split <;> omega
  intro i
  rw [hk _ (by unfold Dense.Probes.src;omega) (by unfold Dense.Probes.src;omega),
    hk (Dense.Probes.src+2*i.val+1) (by unfold Dense.Probes.src;omega)
      (by unfold Dense.Probes.src;omega)]
  exact hp i
theorem outer_values {L:Map .first} {Y:WireWord} {Q:Fin 84186 ↪ Index} {M N:Mem}
    (h:Done L (plan (bigCache Y) Q) M N) :
    Collect.bigRHS Q (Lanes.observed (partialWord Y)) N:=by
  intro l i
  have he:=h.cells i (l.val/2) (show l.val/2 < 38 by omega)
  have hx:Rhs.dst .first i.val=Dense.rhsBase + 48 * Dense.atRow i:=by
    rw [Nat.mul_comm];rfl
  rw [hx] at he
  have hm:rd N (Dense.rhsBase + 48 * Dense.atRow i + l.val/2) =
    both (bigCache Y (Q i) (l.val/2)):=by
    rw [he,Rhs.expected]
    split
    · rfl
    rename_i hi
    rw [bigCache,dite_eq_right hi,both_zero]
  unfold Dense.lane
  rw [hm]
  refine (big_eq Y (Q i) l).trans ?_
  unfold ProjectedOuterRecovery.samples pad
  split <;> rfl
theorem recover_outer {ω:Raw} (hr:Lvm6.ProjectedCode.Scalar (Collect.big ω) 211977 940 84121)
    (ht:rankSeven (Collect.big ω)) (Y:WireWord) :
    ∃ E:Finset (Fin 60→LeanVM.Parameters.E2),
    ProjectedScalar.fraction E≤Lvm6.ProjectedLedger.parity ∧
    ∀ d:Packet,(fun i => expansion (d i))∉E → ∀ x:Lvm6.ProjectedPack.Message,
    let G:=Lanes.hits (Collect.big ω) (partialWord Y) x
    211977≤G.card → ∀ S:Support,G ⊆ S→(S \ G).card≤2 →
    Lanes.unpack (Lanes.message x)=x ∧
    ∀ (I:Array Word) (s:St) (L:Map .first),Inv s.M→2^34≤s.M.size →
      ready L S (bigCache Y) s.M→ outerSeeds L ω S s.M→prefixWords d s.M →
      Dense.Result (semXIR I (outer L) s).M (pad (Lanes.message x)):=by
  obtain ⟨E,hE,h⟩:=Collect.recover_outer hr ht (partialWord Y) (partial_admissible Y)
  refine ⟨E,hE,?_⟩
  intro d hd x G hx S hs he
  have hS:84186≤S.card:=le_trans (by decide:84186≤211977)
    (hx.trans (Finset.card_le_card hs))
  obtain ⟨hu,hf⟩:=h d hd x hx S hs he hS
  refine ⟨hu,?_⟩
  intro I s L hv hn hw ha hp
  have hd':Done L (plan (bigCache Y) (first S hS)) s.M (semXIR I (dispatch L) s).M :=
      spec L I hv hn hS hw
  rw [outer,semXIR_seq]
  exact hf I _ _ _ hd'.ok (by rw [size_sem];exact hn) L.matrix (outer_seed hd' ha (ProjectedOuterRecovery.retained S hS))
    (outer_probe hd' hp) (outer_values hd')
end First
section Middle
open ProjectedMiddleRecovery.Machine ProjectedMatrix.Puncture
open Lvm6.ProjectedCode.Transport
def middleSeeds (L:Map .middle) (ω:MiddleSetup) (S:Support) (M:Mem) :=
  ∀ j∈S,∀ l,l < 4→ rd M (L.b+j.val*4+l)=Tapping.limbAt (ω j) l
theorem middle_seed_data {L:Map .middle} {ω:MiddleSetup} {y:Lvm6.ProjectedSwitch.Word}
    {Q:Fin 12096 ↪ Collect.Mid} {M N:Mem}
    (h:Done L (plan (midCache y) Q) M N) {S:Support} (hs:middleSeeds L ω S M) (hq : ∀ i,Q i∈S) :
    Collect.middleRaw ω Q L.a L.b N:=by
  refine ⟨h.indices,?_⟩
  intro j l hl
  have hb:=L.matrix.bhi
  change L.b + 2^21 * 4≤2^32 at hb
  rw [h.setup L (by omega) (by omega),hs _ (hq j) _ hl]
theorem middle_values {L:Map .middle} {y:Lvm6.ProjectedSwitch.Word}
    {S:Support} {hs:12096≤S.card} {M N:Mem}
    (h:Done L (plan (midCache y) (Collect.midOrder S hs)) M N) :
    Collect.midRHS S hs y N:=by
  intro i l
  have he:=h.cells i l.val l.isLt
  have hx:Rhs.dst .middle i.val =
      Accum.Control.source + i.val*4128 + 4096:=by
    change Accum.Control.source+4096 + Collect.pos i.val * 4128=_
    rw [Collect.pos,ite_eq_left (by omega)]
    omega
  rw [hx,Nat.add_assoc] at he
  exact (congrArg Machine.scalar he).trans (mid_eq y _ l)
theorem recover_middle {ω:MiddleSetup} (hw:middleGood ω)
    (x:Lvm6.ProjectedSwitch.Message)
    (y:Lvm6.ProjectedSwitch.Word) (Ω S:Support) (hS:12909≤S.card)
    (hd:(S \ agree Ω y (Lvm6.ProjectedSwitch.encoded (middleRows64 ω) x)).card≤4)
    (I:Array Word) (s:St) (L:Map .middle) (hi:Inv s.M) (hs:2^34≤s.M.size)
    (hw':ready L S (midCache y) s.M) (hm:middleSeeds L ω S s.M) :
    let M:=(semXIR I (middle L) s).M
    Inv M∧(∀ k,2^27≤k→k < 2^33+2^19→(k < L.a∨L.a+2^21≤k) →
      rd M k=rd s.M k)∧unpack M=x:=by
  have h₀:12096≤S.card:=le_trans (by decide:12096≤12909) hS
  have g:Done L (plan (midCache y) (Collect.midOrder S h₀)) s.M
      (semXIR I (dispatch L) s).M:=spec L I hi hs h₀ hw'
  have r:=Collect.recover_middle hw x y Ω S hS hd I _ _ _ g.ok (by rw [size_sem];exact hs)
    L.matrix (middle_seed_data g hm (fun i => S.orderEmbOfFin_mem rfl (Fin.castLE h₀ i))) (middle_values g)
  rw [middle,semXIR_seq]
  refine ⟨r.1,?_,r.2.2⟩
  intro k hlo hhi sep
  refine (r.2.1 k hlo hhi).trans (g.keep k hlo hhi sep ?_)
  intro i _
  left
  change k < 2^33+2^26+4096+Collect.pos i*4128
  omega
end Middle
end
end ProjectedRow.Delivery
