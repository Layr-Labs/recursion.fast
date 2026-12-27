import Lvm6CertExt
import Lvm6CertMA
import Lvm6CertOpen
import Lvm6XDom
import Lvm6VGuard6
import Lvm6WOnly
import Lvm6VS1F
import Lvm6VM2F
import Lvm6VS1W
import Lvm6VS1Drv
import Lvm6VPhiE8

set_option autoImplicit false

namespace Lvm6.Cert

open RecursionFast Lvm.T Lvm.X Lvm.FS LeanVM.Parameters
open RecursionFast.WitnessSending (decode)
open LeanVM.Protocol.Compile hiding Proof Bytes Word
open Lvm6.V (TyBase6 staticOk6 inst6 Φ6 PT base6 guard6)
open Lvm6.X (fillIR descX6 LvD FDep finX)
open Multiproof.SmallCaps
open scoped NNReal

/-- The extractor's descent at `P17`: the fill, then the 3 levels and the final opening. -/
abbrev DD : XIR := .seq fillIR (descX6 (LvD FDep) finX)

/-- **The verifier's shape at `P17`**, a top-level constant. -/
def shV6 : V.VShape := toV P17

def le8A (a : Array UInt8) (o : ℕ) : ℕ :=
  ((List.range 8).map fun t => (a.getD (o + t) 0).toNat * 2 ^ (8 * t)).sum

theorem le8A_toArray (l : List UInt8) (o : ℕ) : le8A l.toArray o = Q.le8 l o := by
  simp only [le8A, Q.le8, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getD_eq_getElem?_getD]

def pwOfA (Ti : Ty.TInst6) (a : Array UInt8) (y : ℕ) : Lvm.FK :=
  Lvm.QSig.w64 (le8A a (8 * (y - QD.pubBase Ti))).toUInt64

theorem pwOfA_toArray (Ti : Ty.TInst6) (H : List UInt8) : pwOfA Ti H.toArray = QD.pwOf Ti H := by
  funext y
  simp only [pwOfA, QD.pwOf, le8A_toArray]

def le8W (a : Array UInt8) (o : ℕ) : UInt64 :=
  (a.getD o 0).toUInt64 + (a.getD (o + 1) 0).toUInt64 * 0x100 + (a.getD (o + 2) 0).toUInt64 * 0x10000 +
    (a.getD (o + 3) 0).toUInt64 * 0x1000000 + (a.getD (o + 4) 0).toUInt64 * 0x100000000 +
    (a.getD (o + 5) 0).toUInt64 * 0x10000000000 + (a.getD (o + 6) 0).toUInt64 * 0x1000000000000 +
    (a.getD (o + 7) 0).toUInt64 * 0x100000000000000

theorem u8_toNat_ofNat64 (x : UInt8) : UInt64.ofNat x.toNat = x.toUInt64 :=
  UInt64.toNat_inj.mp (by
    rw [UInt64.toNat_ofNat', UInt8.toNat_toUInt64]
    exact Nat.mod_eq_of_lt (by have := x.toNat_lt; omega))

theorem le8W_eq (a : Array UInt8) (o : ℕ) : (le8A a o).toUInt64 = le8W a o := by
  simp only [le8A, le8W, List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons,
    List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.toUInt64_eq, UInt64.ofNat_add,
    UInt64.ofNat_mul, u8_toNat_ofNat64]
  simp only [Nat.reducePow, Nat.reduceMul]
  rw [show UInt64.ofNat 1 = 1 from rfl, UInt64.mul_one]
  rfl

def pwOfW (pb : ℕ) (a : Array UInt8) (y : ℕ) : Lvm.FK := Lvm.QSig.w64 (le8W a (8 * (y - pb)))

theorem pwOfW_eq (Ti : Ty.TInst6) (a : Array UInt8) : pwOfW (QD.pubBase Ti) a = pwOfA Ti a := by
  funext y
  simp only [pwOfW, pwOfA, le8W_eq]

def inst6F (B : TyBase6) (h : staticOk6 B = true) (x : Hdr) : Ty.TyInst6 :=
  let pb := QD.pubBase B.Ti
  { inst6 B h x with pw := pwOfW pb (Lvm6.hdrBytes x).toArray }

theorem inst6F_eq (B : TyBase6) (h : staticOk6 B = true) : inst6F B h = inst6 B h := by
  funext x
  simp only [inst6F, pwOfW_eq, pwOfA_toArray]
  rfl

/-- **The deployed `P17` `S`-branch**: pure answer-tape `fallbackVerifier` at `P17` behind `guard6`. -/
def VSc6 : SProg := fun vk c π =>
  if h : guard6 = true then
    fallbackVerifier shV6 (V.FB (inst6F base6 h) V.phiFast6 P17) vk c π
  else OProg.ret false

theorem VSc6_on (h : guard6 = true) : VSc6 = fallbackVS (Φ6 base6 h) := by
  funext vk c π
  unfold VSc6 fallbackVS fallbackVerifier
  rw [dif_pos h]
  split
  · dsimp only
    have ev : V.phiFast6 = base6.P.eval := V.phiFast6_eq
    have h' : staticOk6 base6 = true := h
    have hvs : V.VS6 shV6 (V.FB (inst6F base6 h') V.phiFast6 P17) vk c (π.extract 0 rawBytes) =
        V.VS6 (toV P17) (F6 (Φ6 base6 h') P17 vk) vk c (π.extract 0 rawBytes) := by
      change V.VS6 (toV P17) (V.FB (inst6F base6 h') V.phiFast6 P17) vk c (π.extract 0 rawBytes) = _
      rw [V.FB_eq, ev, V.FH_eq, inst6F_eq base6 h']
      have h1 : V.VSF6 base6 P17 vk c (π.extract 0 rawBytes) =
          V.VSspec6 base6 P17 vk c (π.extract 0 rawBytes) :=
        congrFun (congrFun (congrFun (V.VSF6_eqP17 base6) vk) c) (π.extract 0 rawBytes)
      simp only [V.VSF6, V.VSspec6, dif_pos h'] at h1
      have h2 : VSasm (V.phasesV (inst6 base6 h')) P17 vk c (π.extract 0 rawBytes) =
          VSasm (Φ6 base6 h') P17 vk c (π.extract 0 rawBytes) :=
        congrFun (congrFun (congrFun (V.VSasm_Φ6 base6 h') vk) c) (π.extract 0 rawBytes)
      exact h1.trans h2
    exact congrArg (fun p => match predict p (fallbackAnswerTape π) with
      | some (true, canonical) => compareAnswers (physicalOrder canonical)
      | _ => OProg.ret false) hvs
  · rfl

theorem VSc6_off (h : ¬ guard6 = true) : VSc6 = W.VSoff := by
  funext vk c π
  simp [VSc6, h, W.VSoff]

theorem queries_VSc6 (H : ByteArray → Digest) (vk c : Digest) (π : Proof) :
    ((VSc6 vk c π).queries H).length ≤ qVlvm := by
  unfold VSc6
  split
  · exact (fallback_cost _ _ _ _ _ _).trans (by decide)
  · simp [OProg.queries]

theorem VSc6_replays (h : guard6 = true) (vk c : Digest) (π : Proof) (L : Log)
    (hacc : (VSc6 vk c π).runLog L = some true) :
    π.size = answerFallbackBytes ∧
      ((schemeOf (prog6 (Φ6 base6 h)) P17 vk).V c (π.extract 0 rawBytes)).runLog L = some true := by
  rw [VSc6_on h] at hacc
  unfold fallbackVS at hacc
  have hsz : π.size = answerFallbackBytes := by
    by_contra hne
    simp [fallbackVerifier, hne, OProg.runLog] at hacc
  have hvs : (VSasm (Φ6 base6 h) P17 vk c (π.extract 0 rawBytes)).runLog L = some true :=
    fallback_replays (toV P17) (F6 (Φ6 base6 h) P17 vk) vk c π L hacc
  rw [VSasm, V.VS6_refines (toV P17) vk (fun x acc ↦ V.replay (prog6 (Φ6 base6 h) P17 vk x) acc.reverse)
    (F6 (Φ6 base6 h) P17 vk) (fun _ _ ↦ rfl)] at hvs
  exact ⟨hsz, V.replay_refines (toV P17) vk (prog6 (Φ6 base6 h) P17 vk) L c (π.extract 0 rawBytes) hvs⟩

end Lvm6.Cert
