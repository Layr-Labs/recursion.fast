import FocusKey
namespace Lvm6.FocusWire
open RecursionFast Lvm Lvm.T Lvm.FS Lvm.Bip FocusTail Frozen
open Lvm6.BipBridge (mode4 noMerkleFS_scheme4 mchgProgOK_scheme4 commitsTagOK0_scheme4 VBip4_off VBip4_leaf)
open Lvm6.Subfield32.Snd (P₂ ok₂ followsP₂)
open Lvm6.Cert (scheme4 isB VScU4 VScU4_other VScU4_isLeaf VScU4_isB VSc6_replays)
open Multiproof.SmallCaps (rawBytes)
open RecursionFast.WitnessSending (decode)
open scoped NNReal
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

def rawKey (π : Proof) := Lvm.digestAt ⟨(π.data.toList.take 824).toArray⟩ 88
theorem rawKey_ok (S : Scheme) (vk : Digest)
    (header : ∀ π x b, S.hdr π = some (x,b) → ∀ c, S.ok c x = true → rawKey π = vk)
    {c : Digest} {π : Proof} {L : Log} (ok : (S.V c π).runLog L = some true) : rawKey π = vk := by
  unfold Scheme.V at ok
  cases h : S.hdr π with
  | none => simp [h,OProg.runLog] at ok
  | some p =>
    rcases p with ⟨x,b⟩
    rw [h] at ok; dsimp only at ok
    split at ok
    · rename_i pre
      exact header π x b h c ((Bool.and_eq_true _ _).mp pre).1
    · cases ok

def legacyRaw (π : Proof) := if Lvm6.Leaf.isLeaf π then π else π.extract 0 rawBytes

theorem legacy_dispatch (hg : V.staticOk6 V.base6 = true) (vk c : Digest) (π : Proof) (L : Log)
    (hb : isB π = false) (hacc : (VScU4 verify vk c π).runLog L = some true) :
    rawKey (legacyRaw π) = vk ∧
    (VBip (scheme4 (V.Φ6 V.base6 hg) vk P₂ (ok₂ vk)) mode4 c (legacyRaw π)).runLog L = some true := by
  cases hlf : Lvm6.Leaf.isLeaf π
  · simp only [legacyRaw,hlf,Bool.false_eq_true,↓reduceIte]
    rw [VScU4_other verify vk c π hb hlf] at hacc
    obtain ⟨hszπ, haccP17⟩ := VSc6_replays hg vk c π L hacc
    let raw := π.extract 0 rawBytes
    have h7eq : raw.data.getD 7 0 = π.data.getD 7 0 := by
      have h7 : 7 < rawBytes := by decide
      have h7π : 7 < π.size := by rw [hszπ]; decide
      have h7ex : 7 < (π.data.extract 0 rawBytes).size := by
        rw [Array.size_extract]; change 7 < min rawBytes π.size - 0; omega
      rw [show raw.data = π.data.extract 0 rawBytes from ByteArray.data_extract,
        Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h7ex, Option.getD_some,
        Array.getElem_extract,
        Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h7π, Option.getD_some]
    have hbRaw : isB raw = false := (congrArg (fun x : UInt8 => x == 3) h7eq).trans hb
    have hlRaw : Lvm6.Leaf.isLeaf raw = false := (congrArg (fun x : UInt8 => x == 4) h7eq).trans hlf
    have hacc4 : (VBip (scheme4 (V.Φ6 V.base6 hg) vk P₂ (ok₂ vk)) mode4 c raw).runLog L = some true := by
      rw [VBip4_off (V.Φ6 V.base6 hg) (V.phasesFollow6 V.base6 hg) vk P₂ (ok₂ vk) c raw hbRaw hlRaw]
      exact haccP17
    refine ⟨rawKey_ok _ vk ?_ haccP17,hacc4⟩
    intro π x b e c ok
    have hx : (x : List UInt8) = π.data.toList.take 824 := Cert.hdr6_some e
    change V.hdrOkWith leafStmt nodeStmt (toV P17).nStar vk c ⟨x.toArray⟩ = true at ok
    simp only [V.hdrOkWith,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [rawKey,← hx]
    exact ok.1.1.1.1.2
  · rw [legacyRaw,ite_eq_left hlf,VBip4_leaf _ _ _ _ _ _ hlf]
    rw [VScU4_isLeaf verify vk c π hlf] at hacc
    have ha := Lvm6.Leaf.VLeaf_refines vk L c π hacc
    refine ⟨rawKey_ok _ vk ?_ ha,ha⟩
    intro π x b e c ok
    have hx : (x : List UInt8) = π.data.toList.take 824 := Cert.hdr6_some e
    change V.hdrOkWithM Lvm6.magicLeaf leafStmt nodeStmt (2^17) vk c ⟨x.toArray⟩ = true at ok
    simp only [V.hdrOkWithM,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [rawKey,← hx]
    exact ok.1.1.1.1.2
#print axioms legacy_dispatch
end Lvm6.FocusWire
