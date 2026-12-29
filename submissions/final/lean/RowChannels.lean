import MiddlePacked
import ProjectedTransport
import OuterPacked
import ProjectedCoins
import PackedProbes
import ProjectedTerminalWire
import RowDelivery
import ProjectedPackWire

-- MiddlePhysical.lean
section
open Lvm6.ProjectedCode.Transport Quad.Tasks.Inner
open RecursionFast Lvm.X Finset
open Lvm6.Hybrid.Decoder.Walk.Accum
open ProjectedMatrix.Puncture
namespace ProjectedMiddleRecovery.Machine
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
attribute [local irreducible] Fintype.card Finset.univ
abbrev exactRows (ω:MiddleSetup):=Lvm6.ProjectedCode.middleRows Physical.parameters ω
theorem physical {ω:MiddleSetup} (hw:middleGood ω)
    (x:Lvm6.ProjectedSwitch.Message)
    (y:Lvm6.ProjectedSwitch.Word) (Ω S:Support) (hS:12909≤S.card)
    (hd:(S \ agree Ω y (Lvm6.ProjectedSwitch.encoded (middleRows64 ω) x)).card≤4)
    (I:Array Word) (s:St) (hi:Inv s.M) (hs:2^34≤s.M.size)
    (hin:ready (exactRows ω) S (le_trans (by decide:12096≤12909) hS) y s.M) :
    let M:=(semXIR I solveMiddle s).M
    Inv M∧Control.Trials.Frame s.M M∧unpack M=x :=
  decode (exactRows ω) (middleRows64 ω) (converted ω) hw.1 x y Ω S hS hd I s hi hs hin
end
end ProjectedMiddleRecovery.Machine
end

-- OuterCoins.lean
section
namespace ProjectedOuterRecovery
open RecursionFast Lvm.X Lvm6.Hybrid.Decoder.Walk
open Quad Quad.Tasks.Inner.Physical Finset
open Lvm6.ProjectedCode.Outer Lvm6.ProjectedLedger
open LeanVM.Parameters (E2)
open Quad.Tasks.V15.Restore (fromWire invX)
open Lvm6.ProjectedCoins (expansion expansion_eq)
open Lvm.FS (chalOf)
open scoped Classical
noncomputable section
attribute [local instance] tower
local instance:Module H F:=tower.toModule
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
attribute [local irreducible] Fintype.card Finset.univ
def field:E2 ≃+* F:=Lvm.FE2.ringEquivE2.symm.trans SuffixCheckBridge.iso
theorem expansion_wire (d:Digest) :
    field (expansion d)=SuffixCheckBridge.iso
      (fromWire (Lvm.FK.ofBF64 ((chalOf d).limb 0)) (Lvm.FK.ofBF64 ((chalOf d).limb 1))):=by
  rw [expansion_eq]
  apply congrArg SuffixCheckBridge.iso
  apply Lvm.FE2.toE2_injective
  change (⟨(chalOf d).limb 0,(chalOf d).limb 1 * LeanVM.Parameters.K.ofBits 0x800000000000000d⟩:E2)=_
  unfold fromWire Lvm.FE2.toE2
  rw [Lvm.FK.toBF64_mul]
  rfl
def coins:(Fin 60→E2) ≃ (Fin 60→F) :=
  Equiv.piCongrRight (fun _ => field.toEquiv)
theorem coins_expansion (d:Fin 60→Digest) (i:Fin 60) :
    coins (fun j => expansion (d j)) i=SuffixCheckBridge.iso
      (fromWire (Lvm.FK.ofBF64 ((chalOf (d i)).limb 0)) (Lvm.FK.ofBF64 ((chalOf (d i)).limb 1))) :=
  expansion_wire (d i)
theorem first60 (r:R) (hr:Lvm6.ProjectedCode.Scalar r 211977 940 84121)
    (ht:rankSeven r) (Y:Lvm6.ProjectedPack.Partial)
    (hy : ∀ j v,Y j=some v→Lvm6.ProjectedPack.admissible v) :
    ∃ E:Finset (Fin 60→E2),ProjectedScalar.fraction E≤parity ∧
    ∀ u∉E,∀ x:Lvm6.ProjectedPack.Message,
    211977≤(Lanes.hits r Y x).card → ∀ S:Support,Lanes.hits r Y x ⊆ S →
    (S \ Lanes.hits r Y x).card≤2 → ∀ hS:84186≤S.card,
    Lanes.unpack (Lanes.message x)=x ∧
    (∀ l,recover r hr.zeros (first S hS) (draws F (coins u)) (Lanes.observed Y) l =
      some (Lanes.message x l)) ∧
    ∀ (I:Array Word) (s:St),Inv s.M→2^34≤s.M.size →
      source r (first S hS) (Lanes.observed Y) (draws F (coins u)) s →
      Dense.Result (semXIR I Dense.coreIR s).M (pad (Lanes.message x)):=by
  obtain ⟨E,hE,h⟩:=packed r hr ht Y hy
  refine ⟨E.map coins.symm.toEmbedding,(transport _ _).trans_le hE,?_⟩
  intro u hu
  exact h (coins u) (fun hm => hu (mem_map.mpr ⟨_,hm,coins.symm_apply_apply u⟩))
end
end ProjectedOuterRecovery
end

-- OuterPrepare.lean
section
namespace ProjectedOuterRecovery
open RecursionFast Lvm.X Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk
open Quad Quad.Tasks.Inner.Physical Finset
open Lvm6.ProjectedCode.Outer Lvm6.ProjectedParser Lvm6.ProjectedTerminalWire
open Lvm6.ProjectedCoins (expansion)
open Lvm.FS (chalOf)
open scoped Classical
noncomputable section
attribute [local instance] tower
local instance:Module H F:=tower.toModule
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
abbrev Packet:=Fin 60→Digest
def prefixWords (d:Packet) (M:Mem) :=
  ∀ i:Fin 60,rd M (Dense.Probes.src+2*i.val)=toWord (limb64 (d i) 0) ∧
    rd M (Dense.Probes.src+2*i.val+1)=toWord (limb64 (d i) 1)
theorem literal (d:Digest) (m:Fin 3) :
    toWord (limb64 d m.val)=(Lvm.FK.ofBF64 ((chalOf d).limb m)).val.toBitVec:=by
  rw [limb_eq]
  change BitVec.ofNat 64 ((chalOf d).limb m).toBitVec.toNat=((chalOf d).limb m).toBitVec
  have h (x:BitVec 64):BitVec.ofNat 64 x.toNat=x:=by simp
  exact h _
theorem readField {d:Packet} {M:Mem} (h:prefixWords d M) (i:Fin 60) :
    Machine.readPair M (Dense.Probes.src+2*i.val)=field (expansion (d i)):=by
  rw [Machine.readPair,(h i).1,(h i).2,expansion_wire,SuffixCheckBridge.iso_wire]
  rw [show toWord (limb64 (d i) 0)=_ from literal (d i) 0,
      show toWord (limb64 (d i) 1)=_ from literal (d i) 1]
  rfl
def points (d:Packet):=draws F (coins (fun j => expansion (d j)))
theorem reads {d:Packet} {M:Mem} (h:prefixWords d M) :
    Dense.Probes.Sources M (points d):=by
  constructor <;> intro i
  · exact readField h (i.castAdd 40)
  · have hi:Dense.Probes.src + 40 + 2*Dense.Probes.slot i.val =
        Dense.Probes.src+2*(Fin.natAdd 20 (i.castAdd 20)).val:=by
      simp only [Dense.Probes.slot,Fin.val_natAdd,Fin.val_castAdd]
      omega
    rw [hi]
    exact readField h _
  · have hi:Dense.Probes.src + 80 + 2*Dense.Probes.slot i.val =
        Dense.Probes.src+2*(Fin.natAdd 20 (Fin.natAdd 20 i)).val:=by
      simp only [Dense.Probes.slot,Fin.val_natAdd]
      omega
    rw [hi]
    exact readField h _
def data (r:R) (P:Fin 84186 ↪ Index) (y:Received) (M:Mem) :=
  (∀ i:Fin 84186,∀ j:Fin 65536,
    Dense.eval32 (Dense.lane M (Dense.matrixBase + 32768 * Dense.atRow i) j.val) =
      embed (r (P i) (Pi.single j 1))) ∧
  (∀ l:Fin 75,∀ i:Fin 84186,
    Dense.eval32 (Dense.lane M (Dense.rhsBase + 48 * Dense.atRow i) l.val) =
      embed (samples P y l i))
theorem keep {M N:Mem} (d:Packet) (h:Dense.Probes.Good M N (points d))
    (a j:Nat) (ha:255≤a) (hb:a+j/2 < Dense.Probes.dst) :
    Dense.lane N a j=Dense.lane M a j:=by
  unfold Dense.lane
  rw [h.2 _ (by omega) (Or.inl hb)]
theorem row_bound (i:Fin 84186):Dense.atRow i < 84192:=by
  unfold Dense.atRow
  split <;> omega
theorem prepare {r:R} {P:Fin 84186 ↪ Index} {y:Received} {d:Packet}
    (I:Array Word) {s:St} (hi:Inv s.M) (hs:2^34≤s.M.size)
    (hp:prefixWords d s.M) (hm:data r P y s.M) :
    source r P y (points d) (semXIR I Dense.Probes.ir s):=by
  have hg:Dense.Probes.Good s.M (semXIR I Dense.Probes.ir s).M (points d) :=
    Dense.Probes.spec hi hs (reads hp)
  refine ⟨?_,?_,hg.1⟩
  · intro i j
    have h:=row_bound i
    rw [keep d hg _ _ (by unfold Dense.matrixBase; omega)
      (by unfold Dense.matrixBase Dense.Probes.dst; omega)]
    exact hm.1 i j
  · intro l i
    have h:=row_bound i
    rw [keep d hg _ _ (by unfold Dense.rhsBase; omega)
      (by unfold Dense.rhsBase Dense.Probes.dst; omega)]
    exact hm.2 l i
def decoder:=XIR.seq Dense.Probes.ir Dense.coreIR
theorem fuel:Fixed decoder 222757742518743 0 106137 :=
  Dense.Probes.fixed.seq Dense.core_fixed
theorem first60_machine (r:R) (hr:Lvm6.ProjectedCode.Scalar r 211977 940 84121)
    (ht:rankSeven r) (Y:Lvm6.ProjectedPack.Partial)
    (hy : ∀ j v,Y j=some v→Lvm6.ProjectedPack.admissible v) :
    ∃ E:Finset (Fin 60→LeanVM.Parameters.E2),
    ProjectedScalar.fraction E≤Lvm6.ProjectedLedger.parity ∧
    ∀ d:Packet,(fun i => expansion (d i))∉E → ∀ x:Lvm6.ProjectedPack.Message,
    211977≤(Lanes.hits r Y x).card → ∀ S:Support,Lanes.hits r Y x ⊆ S →
    (S \ Lanes.hits r Y x).card≤2 → ∀ hS:84186≤S.card,
    Lanes.unpack (Lanes.message x)=x ∧
    ∀ (I:Array Word) (s:St),Inv s.M→2^34≤s.M.size →
      prefixWords d s.M→data r (first S hS) (Lanes.observed Y) s.M →
      Dense.Result (semXIR I decoder s).M (pad (Lanes.message x)):=by
  obtain ⟨E,hE,h⟩:=first60 r hr ht Y hy
  refine ⟨E,hE,?_⟩
  intro d hd x hx S hsub hdiff hS
  obtain ⟨hunpack,_,hcore⟩:=h _ hd x hx S hsub hdiff hS
  refine ⟨hunpack,?_⟩
  intro I s hi hs hp hm
  rw [decoder,semXIR_seq]
  exact hcore I _ (inv_sem I Dense.Probes.fixed.wf hi)
    (by rw [size_sem]; exact hs) (prepare I hi hs hp hm)
end
end ProjectedOuterRecovery
end

-- RowRecover.lean
section
namespace ProjectedRow.Collect
open RecursionFast Lvm.X Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk
open Quad.Tasks Quad.Tasks.Inner Quad.Tasks.Inner.Physical FFT
open SuffixCheckBridge.Matrix SuffixCheckBridge.Matrix.X
open Lvm6.ProjectedCode.Outer Branch Branch.Scan Tapping
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 8500
attribute [local irreducible] semXIR Machine.scalar rd runPrims
def outer (a b:ℕ):XIR := .seq (collect .first a b) ProjectedOuterRecovery.decoder
def middle (a b:ℕ):XIR := .seq (collect .middle a b) Accum.solveMiddle
theorem outer_price (a b:ℕ) :
    Fixed (outer a b) (80778108467+5074277896544+1+222757742518743+1) 0 108974 :=
  (outer_geo_fixed.seq (outer_fixed a b)).seq ProjectedOuterRecovery.fuel
theorem middle_price (a b:ℕ) :
    Fixed (middle a b) (30931952209+16200789710+1+2918782905365+1) 0 45906 :=
  (middle_geo_fixed.seq (middle_fixed a b)).seq ProjectedMiddleRecovery.Machine.cost
theorem total (a b c d:ℕ) :
    Fixed (.seq (middle a b) (outer c d)) 230878714171043 0 154881 :=
  (middle_price _ _).seq (outer_price _ _)
section First
open ProjectedOuterRecovery
open Lvm6.ProjectedCoins (expansion)
attribute [local instance] tower
local instance:Module H F:=tower.toModule
attribute [local irreducible] Fintype.card Finset.univ
abbrev big (ω:Raw):=rows parent.read (decode ω)
def bigRHS (P:Fin 84186 ↪ Index) (y:Received) (M:Mem) :=
  ∀ l:Fin 75,∀ i:Fin 84186,
    Dense.eval32 (Dense.lane M (Dense.rhsBase + 48 * Dense.atRow i) l.val) =
      embed (samples P y l i)
private theorem outer_data (r:Lvm6.ProjectedCode.Rows H (2^22) (2^16))
    (Q:Fin 84186 ↪ Index) (y:Received) (N:Mem)
    (lhs:∀ i:Fin 84186,∀ l:Fin 65536,
      Dense.eval32 (Dense.lane N (Dense.matrixBase + 32768 * Dense.atRow i) l.val) =
        embed (r (Q i) (Pi.single l 1))) (rhs:bigRHS Q y N) :
    data r Q y N:=⟨lhs,rhs⟩
theorem outer_ready {ω:Raw} {Q:Fin 84186 ↪ Index} {M N:Mem}
    (h:Done (outerPlan ω Q) M N) {y:Received} {d:Packet}
    (he:bigRHS Q y M) (hp:prefixWords d M) :
    prefixWords d N∧data (big ω) Q y N:=by
  have hk (k:ℕ) (hl:Dense.rhsBase≤k):rd N k=rd M k :=
    h.keep k ((by decide:2^27≤Dense.rhsBase).trans hl) (outer_keep hl)
  refine ⟨?_,outer_data (big ω) Q y N (outer_cell_eq h) ?_⟩
  · intro i
    rw [hk _ (by unfold Dense.Probes.src Dense.rhsBase;omega),
      hk (Dense.Probes.src+2*i.val+1) (by unfold Dense.Probes.src Dense.rhsBase;omega)]
    exact hp i
  intro l i
  rw [← he l i]
  unfold Dense.lane
  rw [hk _ (by omega)]
theorem recover_outer {ω:Raw} (hr:Lvm6.ProjectedCode.Scalar (big ω) 211977 940 84121)
    (ht:rankSeven (big ω)) (Y:Lvm6.ProjectedPack.Partial)
    (hy : ∀ j v,Y j=some v→Lvm6.ProjectedPack.admissible v) :
    ∃ E:Finset (Fin 60→LeanVM.Parameters.E2),
    ProjectedScalar.fraction E≤Lvm6.ProjectedLedger.parity ∧
    ∀ d:Packet,(fun i => expansion (d i))∉E → ∀ x:Lvm6.ProjectedPack.Message,
    211977≤(Lanes.hits (big ω) Y x).card → ∀ S:Support,Lanes.hits (big ω) Y x ⊆ S →
    (S \ Lanes.hits (big ω) Y x).card≤2 → ∀ hS:84186≤S.card,
    Lanes.unpack (Lanes.message x)=x ∧
    ∀ (I:Array Word) (s:St) (a b:ℕ),Inv s.M→2^34≤s.M.size →
      Window .first a b→ outerRaw ω (first S hS) a b s.M →
      prefixWords d s.M→bigRHS (first S hS) (Lanes.observed Y) s.M →
      Dense.Result (semXIR I (outer a b) s).M (pad (Lanes.message x)):=by
  obtain ⟨E,hE,h⟩:=first60_machine (big ω) hr ht Y hy
  refine ⟨E,hE,?_⟩
  intro d hd x hx S hsub he hS
  obtain ⟨hu,hf⟩:=h _ hd x hx S hsub he hS
  refine ⟨hu,?_⟩
  intro I s a b hv hs hw ha hp hy
  have hc:=collect_spec I hv hs hw (outer_supply hw ha)
  obtain ⟨hp',hy'⟩:=outer_ready hc hy hp
  rw [outer,semXIR_seq]
  exact hf I _ hc.ok (by rw [size_sem];exact hs) hp' hy'
end First
section Middle
open ProjectedMiddleRecovery.Machine
open Lvm6.ProjectedCode.Transport ProjectedMatrix.Puncture
attribute [local irreducible] Fintype.card Finset.univ
def midOrder (S:Support) (hS:12096≤S.card):Fin 12096 ↪ Mid :=
  (Fin.castLEEmb hS).trans (S.orderEmbOfFin rfl).toEmbedding
def midRHS (S:Support) (hS:12096≤S.card) (y:Lvm6.ProjectedSwitch.Word) (M:Mem) :=
  ∀ i:Fin 12096,∀ l:Fin 32,
    Machine.scalar (rd M (Accum.Control.source + i.val*4128 + (4096+l.val))) =
      ProjectedMiddleRecovery.Machine.lanes y l (midOrder S hS i)
def flat (s:Fin 7 × Fin 1728):Fin 12096:=finProdFinEquiv s
theorem flat_val (i:Fin 7 × Fin 1728):(flat i).val=i.1.val*1728+i.2.val:=by
  change i.2.val + 1728 * i.1.val=_
  omega
theorem order_flat (S:Support) (h:12096≤S.card) (i:Fin 7 × Fin 1728) :
    select S h (Quad.Recovery.Masks.point i)=midOrder S h (flat i):=by
  rw [select,dite_eq_left (show (Quad.Recovery.Masks.point i).2 < 1728 from i.2.isLt)]
  rfl
theorem middle_ready {ω:MidSetup} {S:Support} {hS:12096≤S.card}
    {M N:Mem} {y:Lvm6.ProjectedSwitch.Word}
    (h:Done (middlePlan ω (midOrder S hS)) M N) (hr:midRHS S hS y M) :
    ready (exactRows ω) S hS y N:=by
  constructor
  · intro i l
    have hm:=middle_cell_eq h (flat i) l
    rw [flat_val] at hm
    rw [table,order_flat]
    exact hm
  intro i l
  have he:=hr (flat i) l
  rw [flat_val] at he
  rw [obs,order_flat]
  exact (congrArg Machine.scalar (h.keep _ (by unfold Accum.Control.source;omega)
    (middle_keep (i:=i.1.val*1728+i.2.val) l.isLt))).trans he
theorem recover_middle {ω:MidSetup} (hw:middleGood ω)
    (x:Lvm6.ProjectedSwitch.Message)
    (y:Lvm6.ProjectedSwitch.Word) (Ω S:Support) (hS:12909≤S.card)
    (hd:(S \ agree Ω y (Lvm6.ProjectedSwitch.encoded (middleRows64 ω) x)).card≤4)
    (I:Array Word) (s:St) (a b:ℕ) (hi:Inv s.M) (hs:2^34≤s.M.size)
    (hl:Window .middle a b)
    (hin:middleRaw ω (midOrder S (le_trans (by decide:12096≤12909) hS)) a b s.M)
    (hr:midRHS S (le_trans (by decide:12096≤12909) hS) y s.M) :
    let M:=(semXIR I (middle a b) s).M
    Inv M∧(∀ k,2^27≤k→k < 2^33+2^19→ rd M k=rd s.M k)∧unpack M=x:=by
  have hc:=collect_spec I hi hs hl (middle_supply hl hin)
  have h:=physical hw x y Ω S hS hd I _ hc.ok (by rw [size_sem];exact hs) (middle_ready hc hr)
  rw [middle,semXIR_seq]
  refine ⟨h.1,?_,h.2.2⟩
  intro k hlo hhi
  refine (h.2.1 k ?_).trans (hc.keep k hlo ?_)
  · unfold Accum.Control.Trials.kept Accum.Control.result Accum.Control.errors
      Accum.Control.corrections Accum.Control.work
    omega
  intro r _
  left
  change k < 2^33+2^26+pos r*4128
  omega
end Middle
end
end ProjectedRow.Collect
end

-- RowChannels.lean
section
namespace ProjectedRow.Channels
open RecursionFast Lvm.X Lvm6.X Lvm6.Hybrid.Decoder Lvm6.Hybrid.Decoder.Walk
open Quad.Tasks Quad.Tasks.Inner Quad.Tasks.Inner.Physical
open SuffixCheckBridge.Matrix SuffixCheckBridge.Matrix.X
open Lvm6.ProjectedCode.Outer ProjectedOuterRecovery Lvm6.Hybrid
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
attribute [local instance] tower
local instance:Module H F:=tower.toModule
abbrev B:=LeanVM.Parameters.K
abbrev U:=Lvm6.ProjectedPack.Wire
def raw (v:B):Word:=(Lvm.FK.ofBF64 v).val.toBitVec
def both (u:Word):=mergeWord (Lut.component 0 u) (Lut.component 1 u)
theorem raw_eq (v:B):Machine.scalar (raw v)=Lanes.whole v:=by
  change _=SuffixCheckBridge.base (Lvm.FK.ofBF64 v)
  rw [SuffixCheckBridge.base_word,Machine.scalar_eq]
  rfl
theorem whole_g:Lanes.whole LeanVM.Parameters.g=Physical.x :=
  SuffixCheckBridge.base_x
theorem split_wide (v:B) :
    let z:=Physical.split (Physical.join (Machine.scalar (raw v)) 0)
    z 0=Lanes.convert (Lvm6.ProjectedPack.low v) ∧
    z 1=Lanes.convert (Lvm6.ProjectedPack.high v):=by
  intro z
  have hv:joinBase (z 0) (z 1)=Machine.scalar (raw v) :=
    (join_injective (combine_split (Physical.join (Machine.scalar (raw v)) 0))).1
  apply base_injective
  rw [hv,raw_eq]
  have he:=congrArg Lanes.whole (Lvm6.ProjectedPack.join_split v)
  rw [Lvm6.ProjectedPack.join,map_add,map_mul,whole_g] at he
  exact he.symm
theorem half_eq (v:B) (t:Fin 2) :
    Dense.eval32 (Dense.Work.half (both (raw v)) t.val) =
    embed (Lanes.convert (Lvm6.ProjectedPack.digit v t)):=by
  obtain ⟨h₁,h₂⟩:=split_wide v
  have h:=merged_halves (Lut.encode32_lt (Physical.split
    (Physical.join (Machine.scalar (raw v)) 0) 0))
    (Lut.encode32_lt (Physical.split (Physical.join (Machine.scalar (raw v)) 0) 1))
  unfold both Lut.component
  fin_cases t
  · change Dense.eval32 (Dense.Work.half _ 0)=_
    rw [h.1,Lut.eval32_encode,h₁]
    rfl
  · change Dense.eval32 (Dense.Work.half _ 1)=_
    rw [h.2,Lut.eval32_encode,h₂]
    rfl
theorem narrow_high (v:Fin (2^32)) :
    Lvm6.ProjectedPack.digit (Lvm6.Subfield32.point v.val) 1=0 :=
  (Lvm6.ProjectedPack.narrow _).mpr (Lvm6.ProjectedPack.point_H v)
theorem narrow_low (v:Fin (2^32)) :
    Lvm6.ProjectedPack.digit (Lvm6.Subfield32.point v.val) 0=Lvm6.ProjectedPack.short v:=by
  have h:=Lvm6.ProjectedPack.join_split (Lvm6.Subfield32.point v.val)
  have he:=(Lvm6.ProjectedPack.narrow _).mpr (Lvm6.ProjectedPack.point_H v)
  rw [Lvm6.ProjectedPack.join,he,Subfield.coe_zero,mul_zero,add_zero] at h
  exact Subtype.ext h
theorem wide (p:U) (l:Fin 47) :
    Lvm6.ProjectedPack.digit (p.payload ⟨l.val/2,by omega⟩) ⟨l.val%2,by omega⟩=p.compact l:=by
  by_cases he:l.val < 46
  · have h:=p.wide_scalars ⟨l.val/2,by omega⟩ ⟨l.val%2,by omega⟩
    rw [Lvm6.ProjectedPack.Wire.payload,dite_eq_left (show l.val/2 < 23 by omega),← h]
    congr 1
    exact Fin.ext (by dsimp;omega)
  have hx:l=46:=Fin.ext (by change _=46;omega)
  subst l
  rw [p.narrow_scalar]
  exact narrow_low _
theorem upper_zero (p:U):Dense.eval32 (Dense.Work.half (both (raw (p.payload 23))) 1)=0:=by
  refine (half_eq (p.payload 23) (1:Fin 2)).trans ?_
  change embed (Lanes.convert (Lvm6.ProjectedPack.digit (Lvm6.Subfield32.point p.narrow.val) 1))=0
  rw [narrow_high,map_zero,map_zero]
def bigCache (Y:Lvm6.ProjectedPack.WireWord) (p:Index) (i:ℕ):Word :=
  if h:i < 24 then
    match Y p with
    | some w => raw (w.payload ⟨i,h⟩)
    | none => 0
  else 0
theorem both_zero:both 0=0:=by
  have h (i:Fin 4):Lut.component i 0=0:=by
    simpa using Lut.component_add i 0 0
  rw [both,h,h]
  rfl
theorem big_eq (Y:Lvm6.ProjectedPack.WireWord) (p:Index) (l:Fin 75) :
    Dense.eval32 (Dense.Work.half (both (bigCache Y p (l.val/2))) (l.val%2)) =
    embed (if h:l.val < 47 then Lanes.observed (Lvm6.ProjectedPack.partialWord Y) ⟨l.val,h⟩ p
      else 0):=by
  by_cases hl:l.val < 47
  · rw [dite_eq_left hl,bigCache,dite_eq_left (by omega),Lanes.observed,Lvm6.ProjectedPack.partialWord]
    cases hw:Y p with
    | some w =>
      exact (half_eq _ ⟨l.val%2,by omega⟩).trans
        (congrArg (fun z => embed (Lanes.convert z)) (wide w ⟨l.val,hl⟩))
    | none =>
      simp only [Option.map_none,Option.getD_none,both_zero]
      have hc:Lvm6.ProjectedPack.compress 0=0:=by
        funext u
        simp [Lvm6.ProjectedPack.compress,Lvm6.ProjectedPack.coord,Lvm6.ProjectedPack.limb,
          Lvm6.ProjectedPack.convert,Lvm6.ProjectedPack.digit_zero]
      rw [hc,Pi.zero_apply,map_zero,map_zero]
      simp [Dense.Work.half,Dense.eval32,OuterSetup.Geometry.EC.Binary.word_zero]
  rw [dite_eq_right hl,map_zero]
  by_cases h:l.val=47
  · rw [h,bigCache,dite_eq_left (by decide)]
    cases Y p with
    | some w => exact upper_zero w
    | none =>
      dsimp only
      rw [both_zero]
      simp [Dense.Work.half,Dense.eval32,OuterSetup.Geometry.EC.Binary.word_zero]
  rw [bigCache,dite_eq_right (by omega),both_zero]
  simp [Dense.Work.half,Dense.eval32,OuterSetup.Geometry.EC.Binary.word_zero]
def midCache (y:Lvm6.ProjectedSwitch.Word) (p:Collect.Mid) (i:ℕ):Word :=
  if h:i < 32 then
    let t:=finProdFinEquiv.symm (show Fin (16*2) from ⟨i,h⟩)
    raw (Lvm6.ProjectedSwitch.coords (y t.1 p) t.2)
  else 0
theorem mid_eq (y:Lvm6.ProjectedSwitch.Word) (p:Collect.Mid) (l:Fin 32) :
    Machine.scalar (midCache y p l.val)=ProjectedMiddleRecovery.Machine.lanes y l p:=by
  rw [midCache,dite_eq_left l.isLt]
  exact raw_eq _
end
end ProjectedRow.Channels
end
