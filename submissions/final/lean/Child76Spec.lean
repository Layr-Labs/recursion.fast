import UnifiedFast
namespace Trial.Entry.Child76
open RecursionFast Lvm Lvm.X Lvm6 Lvm6.X Lvm.QLink Lvm.QSig Lvm.Wots
open Lvm6.Inner4Ary Lvm6.Inner4Ary.Out Lvm6.Inner4Ary.Link4
open Trial.Replay (plan)
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000
def spec76 : Plan4OutSpec where
  len0 := 984
  preBlks :=
    [(1, [(1,984),(4,544),(44,32),(1,104),(16,32),(1,168),(1,376),(4,32)]),
     (24, [(1,792),(14,72),(12,88)]),
     (1, [(8,72),(1,1064),(11,40),(1,440),(6,32),(1,88),(13,72),(12,88)]),
     (7, [(14,72),(12,88)]),
     (1, [(7,72),(1,88),(6,72),(1,1064),(16,40),(12,72),(1,136),(20,40),(21,72),
          (1,88),(22,72),(1,232),(2,40),(1,760),(1,32),(1,40),(32,32)]),
     (7, [(1,104),(1,32)]),
     (1, [(1,144),(4,544),(30,32),(1,72),(6,32),(1,40)])]
  midBlks := [(6, [(1,104),(1,32)]), (1, [(1,8320),(1,40),(3,32)])]
  postBlks := [(1, [(9,72)])]
  iOpen0 := 1159
  uOpen0 := 19303
  leafW0 := 97
  nLvls0 := 8
  pd0 := 1151
  a0Pd0 := 19235
  per0 := 5
  ht0 := 22
  nOpen0 := 31
  uMid := 27673
  iOpen1 := 1455
  uOpen1 := 28917
  leafW1 := 128
  nLvls1 := 7
  pd1 := 1451
  a0Pd1 := 28886
  per1 := 6
  ht1 := 20
  nOpen1 := 20
  uPost := 34517
  proofWords := 20234
  totalWords := 34643
theorem out_ok : plan4OutOk plan spec76 = true := by decide +kernel
theorem lengths : (plan.map Q.PE6.len == Replay.lengths76) = true := by decide +kernel
end Trial.Entry.Child76
