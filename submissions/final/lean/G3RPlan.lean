import G3PSchedule
import T24Node
import T24VN
import Lvm6PlaceSp
import Lvm6VQueries

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 0

namespace Lvm6.Node.T24

open Lvm Lvm.Typed Lvm.BitsTab Lvm.QSig Lvm6 Q QD Lvm6.Node.Mb Lvm6.Node.Dep

/-- The R10 construction and the audited R8 computation select the same child plan and openings. -/
theorem plan24_eq : P6T24 = R8T24.childPlan := rfl
theorem openings24_eq : opens24 = R8T24.childOpens := rfl
theorem schedule24_eq : sched6T24 P17T24 = R8T24.childSchedule := rfl

def blockCountOf (plan : List PE6) : ℕ := Lvm.KSponge.nBlk (hashedLen6 plan)

theorem lkB_eq : lkB = blockCountOf P6T24 := R8T24.blocks_P17T24.2.symm

def capRegionsOf (plan : List PE6) (openings : List Open6Q) : List (ℕ × ℕ) :=
  openings.map fun o ↦ (eLane6 plan o.ce + 1 + o.co / 8, o.h - o.path)

def seedBlocksOf (regions : List (ℕ × ℕ)) : List ℕ :=
  (regions.flatMap fun (base, depth) ↦
    (List.range ((base + 4 * 2 ^ depth - 1) / 2 ^ mbBlk6 + 1 - base / 2 ^ mbBlk6)).map
      fun i ↦ base / 2 ^ mbBlk6 + i).eraseDups

def readDepthsOf (openings : List Open6Q) : List ℕ :=
  openings.flatMap fun o ↦ (Lvm.QLink.pchunks o.t).flatMap fun c ↦ List.replicate 4 c.2

def seedArrayOf (streamOff : ℕ) (P : MbPar) (i q : ℕ) : Lvm.M3.InArr :=
  ⟨.K, mbBlk6, P.sb + 2 ^ mbBlk6 * q, 1, [(false, 2 ^ mbBlk6 * q + streamOff)], (false, fin6 P i), none⟩

def mbTablesOf (plan : List PE6) (openings : List Open6Q) (streamOff : ℕ)
    (P : MbPar) (wa wv : ℕ → ℕ) : List Lvm.M3.Tab :=
  (seedBlocksOf (capRegionsOf plan openings)).zipIdx.map (fun x ↦ (seedArrayOf streamOff P x.2 x.1).tab) ++
    (readDepthsOf openings).zipIdx.map fun x ↦
      Lvm.QTyped.readTab x.1 (alignW P x.1 (wa x.2)) (alignW P x.1 (wv x.2)) (cnt6 P x.2)

-- Regression checks against both implementations of the seed geometry.
theorem capRegs24_eq : capRegs24 = capRegionsOf P6T24 opens24 := rfl
theorem seedBlocks24_eq : seedBlocks24 = seedBlocksOf (capRegionsOf P6T24 opens24) := rfl
theorem capTaus24_eq : capTaus24 = readDepthsOf opens24 := rfl
theorem seedArr24_eq (P : MbPar) (i q : ℕ) : seedArr24 P i q = seedArrayOf recOff24 P i q := rfl
theorem seedArr6_eq (P : MbPar) (i q : ℕ) : seedArr6 P i q = seedArrayOf (33 * 2 ^ 18) P i q := rfl

theorem mbTOf24_eq (P : MbPar) (wa wv : ℕ → ℕ) :
    mbTOf24 P wa wv = mbTablesOf P6T24 opens24 recOff24 P wa wv := rfl

/-- Use the logical cap read enumeration, via the parent's fast-to-logical equality. -/
theorem mbTLF24_eq (P : MbPar) (prog : Lvm.Loop.Program) (lay : Lay) :
    mbTLF24 P prog lay =
      mbTablesOf P6T24 opens24 recOff24 P
        (fun k ↦ ((capWords6 P prog lay).getD k (0, 0)).1)
        (fun k ↦ ((capWords6 P prog lay).getD k (0, 0)).2) := by
  unfold mbTLF24
  rw [mbTOf24_eq, ← capWords6F_eq]
  rfl

def posDrawsOf (openings : List Open6Q) (k : ℕ) : ℕ :=
  let o := openings.getD k default
  (o.t + o.per - 1) / o.per

def posOutOf (openings : List Open6Q) (layout : Layout6) (k q n : ℕ) : ℕ :=
  let o := openings.getD k default
  let used := o.per * o.h
  if n < used then bitBase6 openings layout k + o.h * (q * o.per + n / o.h) + n % o.h
  else layout.bb + 6144 + 256 * k + q * (128 - used) + (n - used)

def posSpecOf (plan : List PE6) (openings : List Open6Q) (layout : Layout6) (streamBase k l : ℕ) : BSpec :=
  ⟨Nat.log2 (posDrawsOf openings k) + 1, posDrawsOf openings k, (List.range 64).map Lvm.Bits.BOut.bit, true,
    fun q ↦ streamBase + ansLane6 plan ((openings.getD k default).pd0 + q) + l,
    fun z q ↦ posOutOf openings layout k q (64 * l + z), noPl, 0, by intros; omega⟩

def bitsRowsOf (plan : List PE6) (openings : List Open6Q) (layout : Layout6) (streamBase : ℕ)
    (so : SigOut × WalkC) : List (BSpec × ℕ) :=
  let positions := (List.range openings.length).flatMap fun k ↦
    [posSpecOf plan openings layout streamBase k 0, posSpecOf plan openings layout streamBase k 1]
  let specs := (Lvm.SigBits.sigSpecs sigI so.1 (fun _ ↦ noPl) ++
    sigSpecsC sigIl sigIl.ys so.2.pa (fun _ ↦ noPl)) ++ positions
  specs.flatMap fun S ↦ (List.range S.n).map fun x ↦ (S, x)

theorem posSpec24_eq (k l : ℕ) : posSpec24 k l = posSpecOf P6T24 opens24 lay6 sbC k l := rfl
theorem posSpec6_eq (k l : ℕ) : posSpec6 k l = posSpecOf Lvm6.Node.P6 opensP17 lay6 sbC k l := rfl
theorem bitsRowsS24_eq (so : SigOut × WalkC) : bitsRowsS24 so = bitsRowsOf P6T24 opens24 lay6 sbC so := rfl

def ksTargetsOf (plan : List PE6) (yBase xBase yLog xLog split : ℕ) : KSP.KSTgt :=
  ⟨yBase, xBase, 2 ^ yLog, 2 ^ xLog, split, split + 2 ^ (xLog - 1), blockCountOf plan - 1⟩

theorem ksT24_eq : ksT24 = ksTargetsOf P6T24 (15 * 2 ^ 18) (17 * 2 ^ 18) 13 10 7168 := by
  unfold ksTargetsOf
  rw [← lkB_eq]
  rfl

theorem ksAliasBH24_eq (Ti : Ty.TInst6) : ksAliasBH24 Ti = ksAliasPB ksP24 Ti := by
  rw [ksAliasBH24, Lvm6.Node.Asm.cstOfA_eq, Lvm6.Node.Asm.wordKO_eq, Gsp.ksAliasPP_orig]

def placeRingOf {α : Type} (treeCols : ℕ) (rt rs : α) (st : List α) : List α :=
  st.take 1 ++ rt :: (st.drop 1).take treeCols ++ rs :: st.drop (treeCols + 1)

theorem placeC24_eq {α : Type} (rt rs : α) (st : List α) : placeC24 rt rs st = placeRingOf 12 rt rs st := rfl

theorem ringF24_eq (rt rs : V.FClaim) (st : List V.FClaim) :
    V.T24.placeRingF24 rt rs st = placeC24 rt rs st := rfl

theorem contRows24_eq : V.T24N.contRowsOf V.T24N.bT24 = QK.rowsBK2 (blockCountOf P6T24) lkK1 lkK2 := by
  rw [← lkB_eq]
  rfl

end Lvm6.Node.T24

namespace Lvm6.V.T24N

open RecursionFast Lvm.T

theorem nativeShape_eq : T24.shV24 = ⟨2 ^ R8T24.P17T24.logN, R8T24.P17T24.phiVars,
    R8T24.P17T24.levs, R8T24.childSchedule⟩ := rfl

theorem driverCount24 : 2 + qOf T24.shV24.levs T24.shV24.sched = 4575 := by decide +kernel

theorem nativeQueries24 (Ti : Ty.TInst6) (P : PT) (vk c : Digest) (π : RecursionFast.Proof)
    (H : ByteArray → Digest) : ((VSc24N Ti P vk c π).queries H).length ≤ Params17.qV := by
  have h := VS6_queries T24.shV24 (F24N (instN Ti) P T24.P17T24) vk c π H
  rw [driverCount24] at h
  exact h.trans (by decide)

end Lvm6.V.T24N
