import PrivateVerifier

namespace Packed674.Columns14.Internal
open RecursionFast Lvm Lvm.E2V Lvm6 Lvm6.V Lvm6.Tower32 Lvm6.Subfield32.Fast
set_option autoImplicit false
set_option maxHeartbeats 600000

-- Fix the high bits (page) and contract the four neighboring limbs
-- against the same low-coordinate tensor on every page.
private def face (w : Array FE2) (j : Nat) : FE2 :=
  let word := fun i => w.getD i 0 + m2B (FE2.ofK FK.x) (w.getD (i+1) 0)
  word (2*j) + m2B yUnit (word (2*(j+1)))

def faceBank (low : Chunk) :=
  Array.ofFn fun j : Fin 127 => face low.weights j.val

def readFace (low : Chunk) (pages bank : Array FE2) : Nat → FE2 :=
  fun a =>
    if low.radix = 256 ∧ a%128 < 127 then
      m2B (bank.getD (a%128) 0) (pages.getD (3072+a/128) 0)
    else
      -- Includes the carry into the next page, and short challenge lists.
      let limb := fun i => m2B (low.weights.getD (i%low.radix) 0) (pages.getD (i/256) 0)
      let word := fun t =>
        let i := 2*(393216+t)
        limb i + m2B (FE2.ofK FK.x) (limb (i+1))
      word a + m2B yUnit (word (a+1))

theorem readFace_eq (low : Chunk) (pages : Array FE2) (a : Nat) :
    readFace low pages (faceBank low) a =
      (let limb := fun i => low.weights.getD (i%low.radix) 0 * pages.getD (i/256) 0
       let word := fun t =>
         let i := 2*(393216+t)
         limb i + FE2.ofK FK.x * limb (i+1)
       word a + yUnit * word (a+1)) := by
  dsimp only [readFace,faceBank]
  split
  · rename_i h
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left h.2, Option.getD_some]
    simp only [face,m2B_mul,h.1,
      show 2*(393216+a)%256 = 2*(a%128) by omega,
      show (2*(393216+a)+1)%256 = 2*(a%128)+1 by omega,
      show 2*(393216+(a+1))%256 = 2*(a%128+1) by omega,
      show (2*(393216+(a+1))+1)%256 = 2*(a%128+1)+1 by omega,
      show 2*(393216+a)/256 = 3072+a/128 by omega,
      show (2*(393216+a)+1)/256 = 3072+a/128 by omega,
      show 2*(393216+(a+1))/256 = 3072+a/128 by omega,
      show (2*(393216+(a+1))+1)/256 = 3072+a/128 by omega]
    simp only [add_mul, mul_add, mul_assoc]
  · simp only [m2B_mul]

end Packed674.Columns14.Internal
