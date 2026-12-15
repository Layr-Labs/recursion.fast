-- Clean `M = 22` per-copy view of a shape-B stack as a P17-shaped stack (`viewB t q`) and `sGood6_view`.
-- Zero `comRuns`, zero `comDead`, zero mini-bus counts, zero segment remapping (`D = 3, S = 8` on both!).
import Lvm6PhBSp
import Lvm6VGuard6

/-!
# The view of copy `t` (`viewB`, `M = 22`)

`viewB t q` maps the five disjoint blocks of copy `t` from `placeB` to `place17`'s exact `M = 22` offsets:
* `SP` `[2^21, 2^21 + 200·2^12)`: word `x + 2^12·s` ← `q (x + 2^12·t + 2^13·s)` (half `t` of `SP`)
* `X` `[2^21 + 200·2^12, 2^21 + 200·2^12 + 17·2^10)`: word `i + 2^10·l` ← `q (i + 2^10·t + 2^11·(928 + l))`
* `STREAM` `[45·2^16, 46·2^16)`: word `n` ← `q (stB t n)` where `stB t n = n + 2^16·streamSlotB t`
* `Y` `[2^21 + 224·2^12, 2^21 + 224·2^12 + 25·2^12)`: word `x + 2^12·l` ← `q (x + 2^12·t + 2^13·(200 + l))`
* `com` `[3·2^20, 3·2^20 + 13·2^16)`: word `u` ← `q (comB t u)` using the common block permutation and two reserved gaps
* zero elsewhere (including `com` half-slots `13..15`, which `layQ6` never references).
-/

set_option autoImplicit false



set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
namespace Lvm6.BlockPermutation

-- Each table contains 1,664 eleven-bit entries, low index first.
def forwardTable : Nat := 0xcff9fb3ee7ccf79eb3ce78cef9db3ae74ce79cb38e70cdf9bb36e6ccd79ab34e68ccf99b32e64cc798b30e60cbf97b2ee5ccb796b2ce58caf95b2ae54ca794b28e50c9f93b26e4cc9792b24e48c8e9a133a664ca99131e46c8b91321e42c83722e3dc6c818ff1f63dc79716e25c3c778eb1ce38c6f8db1aa624c29812fa5e4bb8d12e25bc678cb18e30c5f8b92d2594b095d2b2554a894d29251c5b8b315e2ab85706e05bfc538a313dbeb7b6f2dddbab736e2dbdb6b6b6d2d9db2b636c2d7daeb5b6b2d5daab536a2d3da6b4b692d1da2b43682cfd9eb3b672cdd9ab33662cbd96b2b652c9d92b23642c7d8eb1b632c5d8ab13622c3d86b0b612c1d82b03602bfd7eafb5f2bdd7aaf35e2bbd76aeb5d2b9d72ae35c2b7d6eadb5b2b5d6aad35a2b3d66acb592b1d62ac3582afd5eabb572add5aab3562abd56aab552a9d52aa3542a7d4ea9b532a5d4aa93522a3d46a8b512a1d42a835029fd3ea7b4f29dd3aa734e29bd36a6b4d299d32a634c297d2ea5b4b295d2aa534a293d26a4b49291d22a434828fd1ea3b4728dd1aa334628bd16a2b45289d12a2344287d0ea1b43285d0aa1342283d06a0b41281d02a034027fcfe9fb3f27dcfa9f33e27bcf69eb3d279cf29e33c277cee9db3b275cea9d33a273ce69cb39271ce29c33826fcde9bb3726dcda9b33626bcd69ab35269cd29a334267cce99b33265cca99332263cc698b31261cc29833025fcbe97b2f25dcba9732e25bcb696b2d259cb29632c257cae95b2b255caa9532a253ca694b29251ca29432824fc9e93b2724dc9a9332624bc9692b25249c9292324247c8e91b23245c8a91322243c8690b21241c829032023fc7e8fb1f23dc7a8f31e23bc768eb1d239c728e31c237c6e8db1b235c6a8d31a233c668cb19231c628c31822fc5e8bb1722dc5a8b31622bc568ab15229c528a314227c4e89b13225c4a89312223c4688b11221c428831021fc3e87b0f21dc3ac4d8952824fc4988e1cc3886f0da1ac348670ca18c3085f0ba16c2c8570aa14c2884f09a12c2484708a10c2083f07a0ec1c650c9d93325648c8d91321640c7d8f31d638c6d8d319630c5d8b315628c4d89311620c3d8730d618c2d85309610c1d83305608c0d81301600bfd7f2fd5f8bed7d2f95f0bdd7b2f55e8bcd792f15e0bbd772ed5d8bad752e949c9352624b4949252424748c915222434849052023f47c8f51e23b4748e51c23746c8d51a2334648c51822f45c8b51622b4548a51422744c895122234448851021f43c8750e21b4348650c21742c8550a2134248450820f41c8350620b4148250420740c81502203404805001ff3fc7f4fe1fb3f47e4fc1f73ec7d4fa1f33e47c4f81ef3dc7b4f61eb3d47a4f41e73cc794f21e33c4784f01df3bc774ee1db3b4764ec1d73ac754ea1d33a4744e81cf39c734e61cb394724e41c738c714e21c3384704e01bf37c6f4de1bb3746e4dc1b736c6d4da622c43880d99b23626c0d79ae35a6b0d59aa3526a0d39a634a690d19a234387f0f61dc3986f0d1a033e678ce99c336668cc99832e658ca994326648c899031e638c698c316628c498830e618c2984306608c0980c338630be16c2b85309e12c225fcbf17d2f85ecbd1792f05dcbb1752e85ccb91712e184307e0e04e5bcb716d2d85acb51692d059cb31652c858cb11612c057caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412804fc9f13d2784ec9d1392704dc9b1352684cc991312604bc9712d2584ac9512925049c9312524848c9112124047c8f11d23846c8d11923045c8b11522844c8911122043c8710d21842c8510921041c8310520840c811012003fc7f0fd1f83ec7d0f91f03dc7b0f51e83cc790f11e03bc770ed1d83ac750e91d039c730e51c838c710e11c037c6f0dd1b836c6d0d91b035c6b0d51a834c690d11a033c670cd19832c650c919031c630c518830c610c11802fc5f0bd1782ec5d0b91702dc5b0b51682cc590b11602bc570ad1582ac550a915029c530a514828c510a114027c4f09d13826c4d09913025c4b09512824c4909112023c4708d11822c4508911021c4308510820c410811001fc3f07d0f81ec3d0790f01dc3b0750e81cc3907183706a0cc1882f05a0ac1482704a08c1081f03a06c0c81702a04c0880f01a02c0480700a00c007feff9febfc7f6fe9fcbf87eefd9fabf47e6fc9f8bf07defb9f6bec7d6fa9f4be87cef99f2be47c6f89f0be07bef79eebdc7b6f69ecbd87aef59eabd47a6f49e8bd079ef39e6bcc796f29e4bc878ef19e2bc4786f09e0bc077eef9debbc776ee9742e75ccb95722e35c4b85702df5bcb756e2db5b4b656c2d75acb556a2d35a4b45682cf59cb35662cb594b25642c758cb15622c3584b05602bf57caf55e2bb574ae55c2b756cad55a2b3564ac5582af55cab5562ab554aa5542a754ca95522a3544a855029f53ca754e29b534a654c29752ca554a293524a454828f51ca354628b514a254428750ca1542283504a054027f4fc9f53e27b4f49e53c2774ec9d53a2734e49c53826f4dc9b53626b4d49a5dcbb876eed9dabb4766ec9d8bb075eeb9d6bac756ea9d4ba874ee99d2ba4746e89d0ba073ee79ceb9c736e69ccb9872ee59cab94726e49c8b9071ee39c6b8c716e29c4b8870ee19c2b84706e09c0b806fedf9beb7c6f6de9bcb786eedd9bab746e6dc9b8b706dedb9b6b6c6d6da9b4b686ced99b2b646c6d89b0b606bed79aeb5c6b6d69acb586aed59aab546a6d49a8b5069ed39a6b4c696d29a4b4868ed19a2b44686d09a0b4067ecf99eb3c676ce99cb3866ecd99ab34666cc998b3065ecb996b2c656ca83806f04c094120230dc1b43660d0441ac350690d019f0660b0cc194320630c41843005f0bc1742e05bc1582704607c0c08702820c0807f0181ec05807005ffbfc0742d01c0b21602bb290ac1542a0530a41442804fbfb7f2fddfabf37e2fbdf6beb7d2f9df2be37c2f7dee09c1342604bbdb7b025049bd77a824047bd37a02304508979c21842bcc104205e507e0faf203d0780ec1d0390700dc1b0350680cc195e3063788185e105e0baf002d05977c1582abbc0a4145ddbb976eed5d9bb175eeb5d5ba974ee95d1ba173ee75cdb9972ee55c90360680c81802e0580a8140260480881001e0380680c0160280480800e0180280400600800800
def forward (i : Nat) : Nat := (forwardTable >>> (11 * i)) % 2048

def backwardTable : Nat := 0xcff9fb3ee7ccf79eb3ce78cef9db3ae74ce79cb38e70cdf9bb36e6ccd79ab34e68ccf99b32e64cc798b30e60cbf97b2ee5ccb796b2ce58caf95b2ae54ca794b28e50c9f93b26e4cc9792b24e48c8f9031fe3ec7b8f31de37c6d8d71a633c5f8bb16e2cc578ab14e22c3f87b0ee1cc3786b07e0ec1b83303e06c0b1fe3f47b8f4e01bfb7e6d4da5b43676ccd95a1b42682d019fb3e67acf19db2a652ca0560a514825c4b09512824c4888f11a22c4508911021c3b8760ea1d0398720e21c03786e0da1b03586a0d21a0318620be1782d85a0ac14c2804d0800f81e03906c0cc1802f05c0b41602b0540a41402704c094120230440841001f03c0740e63ac738e319631c6182f05609c1181301e02c03802ffdfebfb7f2fddfabf37e2fbdf6beb7d2f9df2be37c2f7deebdb7b2f5deabd37a2f3de6bcb792f1de2bc3782efddebbb772edddabb3762ebdd6bab752e9dd2ba3742e7dceb9b732e5dcab93722e3dc6b8b712e1dc2b83702dfdbeb7b6f2dddbab736e2dbdb6b6b6d2d9db2b636c2d7daeb5b6b2d5daab536a2d3da6b4b692d1da2b43682cfd9eb3b672cdd9ab33662cbd96b2b652c9d92b23642c7d8eb1b632c5d8ab13622c3d86b0b612c1d82b03602bfd7eafb5f2bdd7aaf35e2bbd76aeb5d2b9d72ae35c2b7d6eadb5b2b5d6aad35a2b3d66acb592b1d62ac3582afd5eabb572add5aab3562abd56aab552a9d52aa3542a7d4ea9b532a5d4aa93522a3d46a8b512a1d42a835029fd3ea7b4f29dd3aa734e29bd36a6b4d299d32a634c297d2ea5b4b295d2aa534a293d26a4b49291d22a434828fd1ea3b4728dd1aa334628bd16a2b45289d12a2344287d0ea1b43285d0aa1342283d06a0b41281d02a034027fcfe9fb3f27dcfa9f33e27bcf69eb3d279cf29e33c277cee9db3b275cea9d33a273ce69cb39271ce29c33826fcde9bb3726dcda9b33626bcd69ab35269cd29a334267cce99b33265cca99332263cc698b31261cc29833025fcbe97b2f25dcba9732e25bcb696b2d259cb29632c257cae95b2b255caa9532a253ca694b29251ca29432824fc9e93b2724dc9a9332624bc9692b25249c9292324247c8e91b23245c8a91322243c8690b21241c829032023cc788ef1da3ac748e71ca38c708df1ba36c6c8d71aa34c688cf19a32c648c718a30c608bf17a2ec5c44e89912a2444688910a2043e8790ea1c4368690ca1842e8590aa1442684908a1041e83906a0c41682904a0840e81902a0440680900a003fe7f8fe9fc3f67e8fc9f83ee7d8fa9f43e67c8f89f03de7b8f69ec3d67a8f49e83ce798f29e43c6788f09e03be778ee9dc3b6768ec9d83ae758ea9d43a6748e89d039e738e69cc396728e49c838e718a2944286508a094027e4f89e93c2764e89c93826e4d89a9342664c89893025e4b89692c2564a89492824e498929242464889092023e4788e91c2364688c91822e4588a9142264488891021e4388690c2164288490820e41882904206408809001fe3f87e8fc1f63e87c8f81ee3d87a8f41e63c8788f01de3b8768ec1d63a8748e81ce398728e41c6388708e01be3786e8dc1b63686c8d81ae3586a8d41a6348688d019e338668cc196328648c818e318628c4186308608c017e2f85e8bc1762e85c8b816e2d84045b8b51662c4578ad1562a4538a51462844f89d1362644b8951262444788d116224438851062043f87d0f61e43b8750e61c43786d0d61a4338650c61842f85d0b61642b8550a61442784d096124238450861041f83d0760e1c538870ce11c13806fcdf1bd3786ecdd1b93706dcdb1b53686ccd91b13606bcd71ad3586acd51a935069cd31a534868cd11a134067ccf19d33866ccd19933065ccb19532864cc919132063cc718d31862cc518931061cc318530860cc11813005fcbf17d2f85ecbd1792f05dcbb1752e85ccb91712e05bcb716d2d85acb51692d059cb31652c858cb11612c057caf15d2b856cad1592b055cab1552a854ca91512a053ca714d29852ca514929051ca3646c8b91321e42c838a313e26c4b89311e21c418670c617c2d8570a613c258470847d8f906e0d41983105e0b41582904e0941182103e0740d81902e0540981101e0340580900e01401800ffdff3fd7f8fedfd3f97f0fddfb3f57e8fcdf93f17e0fbdf73ed7d8fadf53e97d0f9df33e57c8f8df13e17c0f7def3dd7b8f6ded3d97b0f5deb3d57a8f4de93d17a0f3de73cd798f2de53c9790f1de33c5788f0de13c1780efddf3bd778eeddd3b9770edddb3b5768ecdd93b1760ebdd73ad758eadd53a9750e9dd33a5748e8dd13a1740e7dcf39d738e6dcd399730e5dcb395728e4dc9391720e3dc738d718e2dc5389710e1dc3385708e0dc13816fadf1bdb7a6f2de1bbb766eadd1b9b726e2dc1b7b6e6dadb1b5b646c6d89b0b606bed79aeb5c6b6d69acb586aed59aab546a6d49a8b5069ed39a6b4c696d29a4b4868ed19a2b44674ce59c33766ccd59a333664cc59832f65ccb59632b64cc9592323644c859031f63cc758e31b634c658c31762cc558a313624c458830f61cc358630b614c258430760cc1582303604c05802ff5fcbf57e2fb5f4be57c2f75ecbd57a2f35e4bc5782ef5dcbb5762eb5d4ba5742e75ccb95722e35c4b85702df5bcb756e2db5b4b656c2d75acb556a2d35a4b45682cf59cb35662cb594b25642c758cb15622c3584b05602bf57caf55e2bb574ae55c2b756cad55a2b3564ac5582af55cab5562ab554aa5542a754ca95522a3544a855029f53ca754e29b534a654c29752ca554a293524a454828f51ca354628b514a254428750ca1542283504a054027f4fc9f53e27b4f49e53c2774ec9d53a2734e49c53826f4dc9b53626b4d49a5342674cc995322634c49853025f4bc9752e25b4b49652c2574ac9552a2534a49452824f49c9352624b4949252424748c915222434849052023f47c8f51e23b4748e51c23746c8d51a2334648c51822f45c8b51622b4548a5140b51682bc570ad1542a4540a714c28c510a114027c4f09d13826c4d099130214418821021fc3f07d0f81ec3d0790f019c330650c81843005d0b81642c0570aa1502905109e1382604b0941242404708c114220430841041f83d0760e81c03706a0d01903164e2cc590b11602ac4909011c230430840360680c81802e0580a8140260480881001e0380680c0160280480800e0180280400600800800
def backward (i : Nat) : Nat := (backwardTable >>> (11 * i)) % 2048

theorem check : (List.range 1664).all (fun i =>
    decide (forward i < 1664 ∧ backward i < 1664 ∧
      backward (forward i) = i ∧ forward (backward i) = i)) = true := by
  decide +kernel

theorem block_inverse (i : Nat) (h : i < 1664) :
    forward i < 1664 ∧ backward i < 1664 ∧
    backward (forward i) = i ∧ forward (backward i) = i :=
  of_decide_eq_true ((List.all_eq_true.mp check) i (List.mem_range.mpr h))

def pack (i : Nat) := forward (i / 512) * 512 + i % 512
def unpack (i : Nat) := backward (i / 512) * 512 + i % 512

theorem word_inverse (i : Nat) (h : i < 851968) :
    pack i < 851968 ∧ unpack i < 851968 ∧
    unpack (pack i) = i ∧ pack (unpack i) = i := by
  have hb := block_inverse (i / 512) (by omega)
  have hp : pack i / 512 = forward (i / 512) := by unfold pack; omega
  have hu : unpack i / 512 = backward (i / 512) := by unfold unpack; omega
  unfold unpack at hu
  unfold pack at hp
  unfold pack unpack
  rw [hp, hu, hb.2.2.1, hb.2.2.2]
  omega
/-- Decode the permutation once for the verifier's region scan. -/
def decoded : Array Nat := Array.ofFn fun i : Fin 1664 => forward i.val

def cached (i : Nat) : Nat :=
  if h : i < decoded.size then decoded[i] else forward i

theorem cached_eq (i : Nat) : cached i = forward i := by
  unfold cached
  split
  · simp [decoded]
  · rfl
end Lvm6.BlockPermutation

namespace Lvm6.NodeB

open LeanVM.Parameters
open LeanVM.Protocol.KeccakGkr (inState)
open Lvm6.SP Lvm6.SPB Lvm6.KsH

/-- Copy `t`'s stream half-slot word (`streamSlotB t` = 30 or 31, full `2^16` window including `σ` at `31·2^11`). -/
def stB (t n : ℕ) : ℕ := n + 2 ^ 16 * streamSlotB t

/-- The first 112 blocks fit after Y, the next 60 after X. No stream word moves. -/
def address (b : ℕ) : ℕ :=
  if b < 112 then 3600 + b else if b < 172 then 3780 + (b - 112) else 4096 + (b - 172)

def sharedRank (a : ℕ) : Prop := a < 40 ∨ (617 ≤ a ∧ a < 809)

def slot (t a : ℕ) : ℕ :=
  if a < 40 then a else if a < 617 then 2 * a - 40 + t else
    if a < 809 then a + 577 else 2 * a - 232 + t

theorem slot_bound {t a : ℕ} (ht : t < 2) (ha : a < 1664) : slot t a < 3096 := by
  unfold slot
  split_ifs <;> omega

theorem slot_guard {t r a b : ℕ} (ht : t < 2) (hr : r < 2) (h : slot t a = slot r b) :
    a = b ∧ (t = r ∨ sharedRank a) := by
  unfold sharedRank
  unfold slot at h
  split_ifs at h <;> omega

def comB (t u : ℕ) : ℕ :=
  512 * address (slot t (BlockPermutation.cached (u / 512))) + u % 512

theorem address_disjoint {b : ℕ} (h : b < 3328) :
    (3600 ≤ address b ∧ address b < 3712) ∨
    (3780 ≤ address b ∧ address b < 3840) ∨
    (4096 ≤ address b ∧ address b < 7252) := by
  unfold address
  split_ifs <;> omega

theorem address_inj {a b : ℕ} (h : address a = address b) : a = b := by
  unfold address at h
  split_ifs at h <;> omega

theorem comB_guard {t r u v : ℕ} (ht : t < 2) (hr : r < 2) (hu : u < 851968) (hv : v < 851968)
    (h : comB t u = comB r v) : u = v ∧ (t = r ∨ sharedRank (BlockPermutation.forward (u / 512))) := by
  unfold comB at h
  simp only [BlockPermutation.cached_eq] at h
  have h' : address (slot t (BlockPermutation.forward (u / 512))) =
      address (slot r (BlockPermutation.forward (v / 512))) := by omega
  have he := slot_guard ht hr (address_inj h')
  have hf : BlockPermutation.forward (u / 512) = BlockPermutation.forward (v / 512) := by omega
  have hu' := (BlockPermutation.block_inverse (u / 512) (by omega)).2.2.1
  have hv' := (BlockPermutation.block_inverse (v / 512) (by omega)).2.2.1
  refine ⟨?_, he.2⟩
  rw [hf] at hu'
  omega

theorem comB_bound {t u : ℕ} (ht : t < 2) (hu : u < 851968) : comB t u < 58 * 2 ^ 16 := by
  have hu' := (BlockPermutation.block_inverse (u / 512) (by omega)).1
  have hslot := slot_bound ht hu'
  have hs := address_disjoint (b := slot t (BlockPermutation.forward (u / 512))) (by omega)
  unfold comB
  simp only [BlockPermutation.cached_eq]
  omega

/-- **Copy `t`'s P17-shaped view** of a shape-B stack `q`. -/
def viewB (t : ℕ) (q : Stack) (w : ℕ) : K :=
  if 2 ^ 21 ≤ w ∧ w < 2 ^ 21 + 200 * 2 ^ 12 then
    let u := w - 2 ^ 21
    q (u % 2 ^ 12 + 2 ^ 12 * t + 2 ^ 13 * (u / 2 ^ 12))
  else if 2 ^ 21 + 200 * 2 ^ 12 ≤ w ∧ w < 2 ^ 21 + 200 * 2 ^ 12 + 17 * 2 ^ 10 then
    let u := w - (2 ^ 21 + 200 * 2 ^ 12)
    q (u % 2 ^ 10 + 2 ^ 10 * t + 2 ^ 11 * (928 + u / 2 ^ 10))
  else if 45 * 2 ^ 16 ≤ w ∧ w < 46 * 2 ^ 16 then
    q (stB t (w - 45 * 2 ^ 16))
  else if 2 ^ 21 + 224 * 2 ^ 12 ≤ w ∧ w < 2 ^ 21 + 224 * 2 ^ 12 + 25 * 2 ^ 12 then
    let u := w - (2 ^ 21 + 224 * 2 ^ 12)
    q (u % 2 ^ 12 + 2 ^ 12 * t + 2 ^ 13 * (200 + u / 2 ^ 12))
  else if 3 * 2 ^ 20 ≤ w ∧ w < 3 * 2 ^ 20 + 13 * 2 ^ 16 then
    q (comB t (w - 3 * 2 ^ 20))
  else 0

/-! ## Sponge placements of the view -/

theorem spOf_view (t : ℕ) (q : Stack) {u : ℕ} (hu : u < 200 * 2 ^ 12) :
    spOf (viewB t q) u = ksHalf 12 t (spOfB q) u := by
  unfold spOf viewB ksHalf spOfB
  rw [if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel]

theorem spOf_view_in (t : ℕ) (q : Stack) {x l : ℕ} (hx : x < 2 ^ 12) (hl : l < 25) :
    spOf (viewB t q) (x + 2 ^ 12 * l) = ksHalf 12 t (spOfB q) (x + 2 ^ 12 * l) :=
  spOf_view t q (by omega)

theorem yOf_view (t : ℕ) (q : Stack) {l x : ℕ} (hl : l < 25) (hx : x < 2 ^ 12) :
    yOf (viewB t q) l x = yOfB q l (x + 2 ^ 12 * t) := by
  unfold yOf viewB yOfB
  have h1 : x + 2 ^ 12 * (736 + l) = (2 ^ 21 + 224 * 2 ^ 12) + (x + 2 ^ 12 * l) := by ring
  rw [h1, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos ⟨by omega, by omega⟩,
    Nat.add_sub_cancel_left]
  have hp : 0 < 2 ^ 12 := Nat.two_pow_pos 12
  dsimp only
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hx, zero_add]

theorem mOf_view (t : ℕ) (q : Stack) {x l : ℕ} (hx : x < 3072) (hl : l < 17) :
    mOf (viewB t q) x l = mOfB q t x l := by
  unfold mOf viewB mOfB stB
  have hlt : 17 * x + l < 2 ^ 16 := by omega
  rw [if_neg (by omega), if_neg (by omega), if_pos ⟨by omega, by omega⟩]
  exact congrArg q (by omega)

theorem xOf_view (t : ℕ) (q : Stack) {i l : ℕ} (hi : i < 2 ^ 10) (hl : l < 17) :
    xOf (viewB t q) i l = xHalf 10 t (xOfB q) i l := by
  unfold xOf viewB xHalf xOfB
  have h1 : i + 2 ^ 10 * (2848 + l) = (2 ^ 21 + 200 * 2 ^ 12) + (i + 2 ^ 10 * l) := by ring
  rw [h1, if_neg (by omega), if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]
  have hp : 0 < 2 ^ 10 := Nat.two_pow_pos 10
  dsimp only
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hi, zero_add]

theorem inState_congr {h : ℕ} {f g : ℕ → K} {m x : ℕ}
    (he : ∀ l < 25, f (x + 2 ^ h * (25 * m + l)) = g (x + 2 ^ h * (25 * m + l))) :
    inState h f m x = inState h g m x := by
  unfold inState
  congr 1
  funext l
  rw [he l.1 l.2]

theorem inState_half_seg (hh t m : ℕ) (col : ℕ → K) {x : ℕ} (hx : x < 2 ^ hh) :
    inState hh (ksHalf hh t col) m x = inState (hh + 1) col m (x + 2 ^ hh * t) := by
  unfold inState
  congr 1
  funext l
  unfold ksHalf
  have hp : 0 < 2 ^ hh := Nat.two_pow_pos hh
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.add_mul_div_left _ _ hp,
    Nat.div_eq_of_lt hx, zero_add]

theorem view_inState {t : ℕ} (q : Stack) {m x : ℕ} (hm : m < 8) (hx : x < 2 ^ 12) :
    inState 12 (spOf (viewB t q)) m x = inState 13 (spOfB q) m (x + 2 ^ 12 * t) := by
  have he : ∀ l < 25, spOf (viewB t q) (x + 2 ^ 12 * (25 * m + l)) =
      ksHalf 12 t (spOfB q) (x + 2 ^ 12 * (25 * m + l)) :=
    fun l hl ↦ spOf_view t q (by omega)
  rw [inState_congr he, inState_half_seg 12 t m (spOfB q) hx]

/-! ## `SGood6` of each copy's view -/

/-- **Each copy's view satisfies P17's multi-segment sponge relation** (`SGood6`). -/
theorem sGood6_view {q : Stack} (h : SGoodB q) {t : ℕ} (ht : t < 2) : SGood6 (viewB t q) := by
  obtain ⟨hv, ho, hl⟩ := h
  have hst : ∀ m < 8, ∀ x < 2 ^ 12,
      inState 12 (spOf (viewB t q)) m x = inState 13 (spOfB q) m (x + 2 ^ 12 * t) := by
    intro m hm x hx
    rw [inState_congr (fun l hl ↦ spOf_view t q (by omega)), inState_half_seg 12 t m (spOfB q) hx]
  refine ⟨?_, ?_, ?_⟩
  · -- `KB.RegionValidB 12 (spOf (viewB t q))`
    intro m hm x hx
    rw [hst (m + 1) (by omega) x hx, hst m (by omega) x hx]
    exact hv m hm (x + 2 ^ 12 * t) (by omega)
  · -- `OutRel 12 25 (spOf (viewB t q)) (yOf (viewB t q))`
    intro l hl' x hx
    rw [yOf_view t q hl' hx, hst 0 (by norm_num) x hx]
    exact ho l hl' (x + 2 ^ 12 * t) (by omega)
  · -- `LinkRel (viewB t q)`
    have hhalf := spongeLink_half 12 10 (by norm_num) contRows6 contRows6_bounds (spOfB q)
      (fun i l ↦ yOfB q l i) (mOfB q) (xOfB q) hl t ht
    intro i hi l hl'
    have e := hhalf i hi l hl'
    rw [spOf_view_in t q hi hl', e]
    refine congrArg₂ (· + ·) ?_ ?_
    · split_ifs with hm
      · exact (yOf_view t q hl' (by have := contRows6_bounds i hm; omega)).symm
      · rfl
    · split_ifs with h17
      · unfold Lvm.KG.ksMsg
        rw [ksSplit_eq]
        split_ifs with hs
        · exact (mOf_view t q hs h17).symm
        · exact (xOf_view t q (by omega) h17).symm
      · rfl

end Lvm6.NodeB
