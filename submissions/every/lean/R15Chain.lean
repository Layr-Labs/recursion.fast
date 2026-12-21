-- R15 H19 port of CryptoOps #140 G3R24Chain.
import R15Schedule
import Lvm6XChainRun

set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 3000000

namespace Lvm6.X

open RecursionFast Lvm Lvm.X Lvm.FS
open Lvm6.Node.R14 (P17T24 sched6T24)

def msgs24 : List (ℕ × ℕ) :=
  seedMsg6 P17T24 :: msgsAux P17T24.levs (sched6T24 P17T24) (hdrLen P17T24) 0

def msg24 (p : ℕ) : ℕ × ℕ := msgs24.getD (p - 1) (0, 0)

def nch24 : ℕ := msgs24.length + 1

def fsQ24 (π : Proof) (p : ℕ) (a : Digest) : ByteArray :=
  if p = 0 then Lvm.FS.toQ V.q06 else digestBytes a ++ π.extract (msg24 p).1 ((msg24 p).1 + (msg24 p).2)

theorem walkOK24 : walkOK P17T24.levs (sched6T24 P17T24) 0 0 0 = true := by
  decide +kernel

theorem chainStatic24 :
    msgs24.all (fun m ↦ m.1 % 8 == 0 && m.2 % 8 == 0 &&
      decide (m.1 + m.2 ≤ P17T24.piLen) && decide (32 + m.2 ≤ queryCap)) = true ∧
      nch24 < 2 ^ 11 ∧ P17T24.piLen < 2 ^ 32 := by
  decide +kernel

theorem firstAnswer24 (π : Proof) (L : Log) :
    fmAns (fsQ24 π) zeroDL L 0 = (L.find? fun e ↦ e.1 = Lvm.FS.toQ V.q06).map Prod.snd := by
  simp only [fmAns, fsQ24, if_pos]

theorem fsQ24_seed (π : Proof) (a : Digest) :
    fsQ24 π 1 a = Lvm.FS.toQ (a.toList ++ π.data.toList.take (hdrLen P17T24)) := by
  have hm : msg24 1 = (0, hdrLen P17T24) := rfl
  rw [fsQ24, if_neg (by decide), hm]
  apply ByteArray.ext
  simp only [ByteArray.data_append, ByteArray.data_extract, Lvm.FS.toQ, digestBytes]
  apply Array.ext'
  simp [Array.toList_append, Array.toList_extract, List.extract_eq_take_drop]
  rfl

end Lvm6.X

namespace Lvm6.Node.R14
def shV24 : V.VShape := ⟨2 ^ P17T24.logN, P17T24.phiVars, P17T24.levs, sched6T24 P17T24⟩
end Lvm6.Node.R14
#print axioms Lvm6.X.walkOK24
#print axioms Lvm6.X.chainStatic24
