import PrivateLoad
import PrefixRead

-- Adapted from the forward reader in SharedChain.
namespace Packed674.Columns14.PrivatePrefix
open RecursionFast Lvm Lvm.T Lvm6 Lvm6.CompactB Machine.Chain Machine.Chain.Private
set_option autoImplicit false

/-- Copy aligned words with the verified UInt64 reader. Keep the plan's
original operation for the split nonce, constants and irregular slots. -/
def appendSlot (pi : Proof) (acc : ByteArray) (s : Slot) : ByteArray :=
  if s.2 = 64 ∧ s.1 % 64 = 0 then
    pushU64LE acc (getLE64U64 pi (8 * (s.1 / 64)))
  else if s.2 < 64 ∧ s ≠ (55,1) then
    pushU64LE acc (extractBitsU64 pi s.1 s.2)
  else acc ++ (chosen pi).read pi s

theorem appendSlot_eq (pi : Proof) :
    appendSlot pi = fun acc s => acc ++ (chosen pi).read pi s := by
  funext acc s
  unfold appendSlot
  split
  · rename_i h
    have ne : s ≠ (55,1) := by rintro rfl; simp at h
    rw [pushU64LE_eq, getLE64U64_toNat, SharedPlan.read, ite_eq_right ne, inflateWord]
    simp only [h.1, show (64:Nat) ≠ 65 by decide, ↓reduceIte, extractBitsNat,
      h.2, Nat.pow_zero, Nat.div_one, Nat.sub_zero, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (getLE64Nat_lt _ _)]
  · split
    · rename_i h
      rw [pushU64LE_eq, extractBitsU64_toNat _ _ _ h.1, SharedPlan.read, ite_eq_right h.2,
        inflateWord, ite_eq_right (by omega)]
    · rfl

/-- Build the same prefix as the extractor in one forward pass. -/
def replayPrefix (pi : Proof) : ByteArray :=
  (decodedFields pi).foldl (appendSlot pi) ByteArray.empty

private theorem append_slots (pi : Proof) (xs : List Slot) (acc : ByteArray) :
    xs.foldl (fun a slot => a ++ (chosen pi).read pi slot) acc =
    acc ++ concatBytes (xs.map ((chosen pi).read pi)) := by
  induction xs generalizing acc with
  | nil => simp [concatBytes]
  | cons h t ih =>
    rw [List.foldl_cons,ih,ByteArray.append_assoc]
    rfl

theorem prefix_eq (pi : Proof) : replayPrefix pi = tape pi := by
  rw [replayPrefix,appendSlot_eq,append_slots,ByteArray.empty_append,tape]

end Packed674.Columns14.PrivatePrefix

namespace Packed674.Columns14.PrivateEntry
open RecursionFast Lvm Lvm.T Lvm.X Lvm6 Lvm6.Inner4Ary.XDesc
open Packed674.Machine Lvm.Bip Lvm6.CombinedCert Lvm6.CompactB Lvm.Nb
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 10000

-- The extractor receives the digest on its input tape and has no verification key.
def replayPrefix (c : Digest) (pi : Proof) :=
  let raw := PrivatePrefix.replayPrefix pi
  raw.extract 0 24 ++ digestBytes c ++ raw.extract 56 raw.size

def logicalPrefix (logical front : Proof) :=
  front.extract 0 56 ++ ByteArray.mk (Array.replicate 64 0) ++ logical.extract 3864 4000 ++
    front.extract 120 4552 ++ logical.extract 4000 14904

def slice (pi logical : Proof) (off n : Nat) : Bool :=
  pi.extract off (off+n) == logical.extract (off+96) (off+96+n)

/-- Compare all 64 bytes of the recovered first block, including the
two zero words. Ordinary forms retain their physical block. -/
def highSlice (pi : Proof) (k : Fin 3) : Proof :=
  let off := JointInput.highOffset k
  if k = 0 ∧ PrivatePrefix.literalFlag pi ≠ 0 then
    pi.extract off (off+48) ++ ByteArray.mk (Array.replicate 16 0)
  else pi.extract off (off+64)

def sameSlices (pi logical : Proof) : Bool :=
  (List.finRange 3).all fun k =>
    slice pi logical (JointInput.rootOffset k) 32 &&
    (k == 2 || highSlice pi k == logical.extract (JointInput.highOffset k+96) (JointInput.highOffset k+96+64))

def layout (vk c : Digest) (pi : Proof) : Bool :=
  if 8*outCap < pi.size then false else
  if pi.size < 19638 then false else
  match Internal.unpack vk c pi with
  | none => false
  | some logical =>
    match Internal.expand logical with
    | none => false
    | some front => (replayPrefix c pi == logicalPrefix logical front) && sameSlices pi logical

theorem layout_upper {vk c : Digest} {pi : Proof} (ok : layout vk c pi = true) :
    pi.size ≤ 8*outCap := by
  by_contra! h
  simp [layout,h] at ok

theorem layout_spec {vk c : Digest} {pi logical front : Proof} (ok : layout vk c pi = true)
    (u : Internal.unpack vk c pi = some logical) (f : Internal.expand logical = some front) :
    19638 ≤ pi.size ∧ replayPrefix c pi = logicalPrefix logical front ∧ sameSlices pi logical = true := by
  have bound := layout_upper ok
  simp [layout,u,f,Nat.not_lt.mpr bound] at ok
  exact ok

def dispatch : SProg := fun vk c pi =>
  if Cert.isB pi then
    if V.flagB = true ∧ 0 < pi.size ∧ layout vk c pi = true then Internal.verify vk c pi
    else .ret false
  else Unified.dispatch vk c pi

theorem unchanged (vk c : Digest) (pi : Proof) (h : Cert.isB pi = false) :
    dispatch vk c pi = Unified.dispatch vk c pi := by simp [dispatch,h]

theorem query_bound (vk : Digest) (H : ByteArray → Digest) (c : Digest) (pi : Proof) :
    ((Vwith dispatch vk c pi).queries H).length ≤ qVlvm := by
  refine V_queries_le dispatch H ?_ vk c pi
  intro k d p hs
  unfold dispatch
  split
  · split
    · exact Internal.verify_queries k d p H
    · exact Nat.zero_le _
  · have old := Unified.query_bound k H d p
    rw [V_S Unified.dispatch k d p hs] at old
    exact old

theorem terminal_accepted {vk c : Digest} {pi : Proof} {L : Log}
    (hb : Cert.isB pi = true) (ok : (dispatch vk c pi).runLog L = some true) :
    V.flagB = true ∧ 0 < pi.size ∧ layout vk c pi = true ∧ (Internal.verify vk c pi).runLog L = some true := by
  rw [dispatch,ite_eq_left hb] at ok
  split at ok
  next guard => exact ⟨guard.1,guard.2.1,guard.2.2,ok⟩
  · cases ok

end Packed674.Columns14.PrivateEntry
