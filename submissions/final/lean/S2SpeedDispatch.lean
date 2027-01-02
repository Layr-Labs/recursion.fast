import SpeedMatrix
import SpeedFront
import S2Verifier
import S2Prefix
import UnifiedDispatch

/-! ## S2SpeedDispatch: Fast-path 2-layer `S2` verifier (`quickVerify2L`, `quickDispatch2L`)
using `SpeedMatrix.fastMatrix` + `SpeedFront.fastCapture` + `S2ColumnProjection.fastProject2L`,
with exact semantic equivalence `quickVerify2L_eq` and `quickDispatch2L_eq`, plus fast forward
replay-prefix check (`fastReplayPrefix2L == logicalPrefix2L`) inside `layout2L`. -/
namespace Packed674.S2.Verifier2L
open RecursionFast Lvm Lvm.T Lvm.Bip Lvm6 Lvm6.V Lvm6.CompactB Lvm6.Subfield32.Fast
open Packed674 Packed674.Wire Packed674.Columns14.Internal
open Packed674.S2 Packed674.S2.Layer2L Packed674.S2.TrialReader2L Packed674.S2.Projection2L
open Packed674.S2.Prefix2L Packed674.Machine.Chain
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

def quickAfter2L (stmt : Digest) (front : ByteArray) (c : Cursor)
    (initial : Digest × Array Sample) : OProg Bool :=
  afterWith2L (Unified.Terminal.liveOk && checkedData.1 && V.flagB) (fastCapture fastMatrix stmt)
    (fun r e => (r.outputs (headerView front)).1 + e.target)
    (fun r e eq => r.sp.1.point.length == 15 && r.sp.2.point.length == 15 &&
      eq.alphas.size == 10 && decide (numBands ≤ eq.poly.size) &&
      fastProject2L r eq + extraProject2L e eq == eq.required)
    front c initial

def quickTrial2L (vk stmt : Digest) (packed : ByteArray) : OProg Bool :=
  if packed.size < pathStart2L then .ret false else
  if packed[packedSize - 1]! != 0 then .ret false else
  match expand packed with
  | some front =>
    let hdr := front.extract 0 120
    if Lvm.digestAt hdr 24 == stmt && Lvm.digestAt hdr 56 == Lvm.zeroDigest &&
        Lvm.digestAt hdr 88 == vk then
      .query q0Q fun a =>
      .query (Lvm.digestBytes a ++ hdr.extract 0 56) fun st =>
      let cursor : Cursor :=
        { pi := packed, st := st, k := frontPackedSize, path := pathStart2L }
      ((trialSeed2L .first).run.run cursor).bind fun r =>
        match r.1 with
        | some initial => quickAfter2L stmt front r.2 initial
        | none => .ret false
    else .ret false
  | none => .ret false

def quickVerify2L (vk stmt : Digest) (pi : Proof) : OProg Bool :=
  let packed := unpackHeader vk stmt pi
  if packed.size < pathStart2L then .ret false
  else limit qVlvm (quickTrial2L vk stmt packed)

theorem quickAfter2L_eq : quickAfter2L = afterSeed2L := by
  funext stmt front c initial
  have hm : fastMatrix = checkedMatrix := funext fun g => funext (fastMatrix_eq g)
  simp only [quickAfter2L, afterSeed2L, hm, fastCapture_eq]

theorem quickTrial2L_eq : quickTrial2L = trialVerify2L := by
  funext vk stmt packed
  simp only [quickTrial2L, trialVerify2L, quickAfter2L_eq]
  rfl

theorem quickVerify2L_eq : quickVerify2L = verify2L := by
  funext vk stmt pi
  simp only [quickVerify2L, verify2L, quickTrial2L_eq]

/-! ### Fast forward replay-prefix computation (`fastReplayPrefix2L`) and `logicalPrefix2L` -/

def appendSlot2L (pi : Proof) (acc : ByteArray) (s : Slot) : ByteArray :=
  if s.2 = 64 ∧ s.1 % 64 = 0 then
    pushU64LE acc (getLE64U64 pi (8 * (s.1 / 64)))
  else if s.2 < 64 ∧ s ≠ (55, 1) then
    pushU64LE acc (extractBitsU64 pi s.1 s.2)
  else acc ++ plan2L.read pi s

theorem appendSlot2L_eq (pi : Proof) :
    appendSlot2L pi = fun acc s => acc ++ plan2L.read pi s := by
  funext acc s
  unfold appendSlot2L
  split
  · rename_i h
    have ne : s ≠ (55, 1) := by rintro rfl; simp at h
    rw [pushU64LE_eq, getLE64U64_toNat, SharedPlan2L.read, ite_eq_right ne, inflateWord]
    simp only [h.1, show (64 : Nat) ≠ 65 by decide, ↓reduceIte, extractBitsNat,
      h.2, Nat.pow_zero, Nat.div_one, Nat.sub_zero, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (getLE64Nat_lt _ _)]
  · split
    · rename_i h
      rw [pushU64LE_eq, extractBitsU64_toNat _ _ _ h.1, SharedPlan2L.read, ite_eq_right h.2,
        inflateWord, ite_eq_right (by omega)]
    · rfl

def fastTape2L (pi : Proof) : ByteArray :=
  fields2L.foldl (appendSlot2L pi) ByteArray.empty

def fastReplayPrefix2L (c : Digest) (pi : Proof) : ByteArray :=
  let raw := fastTape2L pi
  raw.extract 0 24 ++ digestBytes c ++ raw.extract 56 raw.size

def logicalPrefix2L (packed front : Proof) : ByteArray :=
  front.extract 0 56 ++ ByteArray.mk (Array.replicate 64 0) ++ packed.extract 3864 4000 ++
    front.extract 120 4552 ++ packed.extract 4000 12368

/-- Layout guard for 2-layer `S2` terminal proofs (`Cert.isB pi = true`). -/
def layout2L (vk stmt : Digest) (pi : Proof) : Bool :=
  if 8 * outCap < pi.size then false
  else if pi.size < minPhysicalSize then false
  else
    let packed := unpackHeader vk stmt pi
    if packed[packedSize - 1]! != 0 then false
    else
      match expand packed with
      | none => false
      | some front => fastReplayPrefix2L stmt pi == logicalPrefix2L packed front

theorem layout2L_upper {vk stmt : Digest} {pi : Proof} (ok : layout2L vk stmt pi = true) :
    pi.size ≤ 8 * outCap := by
  by_contra! h
  simp [layout2L, h] at ok

theorem layout2L_spec {vk stmt : Digest} {pi front : Proof} (ok : layout2L vk stmt pi = true)
    (he : expand (unpackHeader vk stmt pi) = some front) :
    minPhysicalSize ≤ pi.size ∧ pi.size ≤ 8 * outCap ∧
    (unpackHeader vk stmt pi)[packedSize - 1]! = 0 ∧
    fastReplayPrefix2L stmt pi = logicalPrefix2L (unpackHeader vk stmt pi) front := by
  have hi := layout2L_upper ok
  by_cases hlo : pi.size < minPhysicalSize
  · simp [layout2L, Nat.not_lt.mpr hi, hlo] at ok
  · simp only [layout2L, Nat.not_lt.mpr hi, hlo, ↓reduceIte] at ok
    split at ok
    · cases ok
    · rename_i hflag
      simp only [he, beq_iff_eq] at ok
      simp only [bne_iff_ne, ne_eq, not_not] at hflag
      exact ⟨Nat.le_of_not_lt hlo, hi, hflag, ok⟩

def dispatch2L : SProg := fun vk c pi =>
  if Cert.isB pi then
    if V.flagB = true ∧ 0 < pi.size ∧ layout2L vk c pi = true then verify2L vk c pi
    else .ret false
  else Unified.dispatch vk c pi

def quickDispatch2L : SProg := fun vk c pi =>
  if Cert.isB pi then
    if V.flagB = true ∧ 0 < pi.size ∧ layout2L vk c pi = true then quickVerify2L vk c pi
    else .ret false
  else Unified.dispatch vk c pi

theorem quickDispatch2L_eq : quickDispatch2L = dispatch2L := by
  unfold quickDispatch2L dispatch2L
  rw [quickVerify2L_eq]

theorem unchanged2L (vk c : Digest) (pi : Proof) (h : Cert.isB pi = false) :
    dispatch2L vk c pi = Unified.dispatch vk c pi := by
  simp [dispatch2L, h]

theorem query_bound2L (vk : Digest) (H : ByteArray → Digest) (c : Digest) (pi : Proof) :
    ((Vwith dispatch2L vk c pi).queries H).length ≤ qVlvm := by
  refine V_queries_le dispatch2L H ?_ vk c pi
  intro k d p hs
  unfold dispatch2L
  split
  · split
    · exact verify2L_queries k d p H
    · exact Nat.zero_le _
  · have old := Unified.query_bound k H d p
    rw [V_S Unified.dispatch k d p hs] at old
    exact old

theorem terminal_accepted2L {vk c : Digest} {pi : Proof} {L : Log}
    (hb : Cert.isB pi = true) (ok : (dispatch2L vk c pi).runLog L = some true) :
    V.flagB = true ∧ 0 < pi.size ∧ layout2L vk c pi = true ∧
      (verify2L vk c pi).runLog L = some true := by
  unfold dispatch2L at ok
  rw [ite_eq_left hb] at ok
  split at ok
  · rename_i h
    exact ⟨h.1, h.2.1, h.2.2, ok⟩
  · cases ok

end Packed674.S2.Verifier2L
